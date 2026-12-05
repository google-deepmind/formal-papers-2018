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

public import Papers.arxiv_1803_10797.TwoParamFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonexistence for the Two-Parameter Diameter-3 Family (`arXiv:1803.10797v2`)

This module formalizes Lemma 2 (`lem:2param:333`) and Theorem 3 (`thm:2param:nonex`) from
Section 3 of Janoš Vidali, "Using symbolic computation to prove nonexistence of distance-regular
graphs" (`arXiv:1803.10797v2`):

- `tripleIntersectionCount_three_three_three_eq_one`: for any finite distance-regular graph with
  intersection array `twoParamArray r t` ($r, t \ge 1$) and vertices $u', v, w$ with
  $\mathrm{dist}(u', v) = 1$, $\mathrm{dist}(u', w) = 2$, and $\mathrm{dist}(v, w) = 3$, the
  triple intersection number $\begin{bmatrix} u' & v & w \\ 3 & 3 & 3 \end{bmatrix}$ equals $1$.
- `isDistanceRegular_twoParamArray_false` and `not_exists_isDistanceRegular_twoParamArray`:
  no finite distance-regular graph has intersection array `twoParamArray r t` for $r, t \ge 1$,
  since $\begin{bmatrix} u' & v & w \\ 1 & 1 & 3 \end{bmatrix} = 2t - \tfrac{1}{2}$ is
  non-integral.
-/

@[expose] public section

namespace Papers.arxiv_1803_10797

open SimpleGraph

section MutuallyDistThree

private lemma sum_range_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma twoParam_dist_three_tripleCount {V : Type*} [Fintype V] {G : SimpleGraph V} {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t))
    {u v w : V} (huv : G.dist u v = 3) (huw : G.dist u w = 3) (hvw : G.dist v w = 3) :
    G.tripleIntersectionCount u v w 1 3 3 = 0 ∧
    G.tripleIntersectionCount u v w 2 3 3 = 0 ∧
    G.tripleIntersectionCount u v w 3 3 1 = 0 ∧
    G.tripleIntersectionCount u v w 3 3 2 = 0 := by
  have hc := hG.connected
  have hvu : G.dist v u = 3 := (dist_comm (G := G)).trans huv
  have hwu : G.dist w u = 3 := (dist_comm (G := G)).trans huw
  have hwv : G.dist w v = 3 := (dist_comm (G := G)).trans hvw
  have h0_l : ∀ j h : ℕ, tripleCount G u v w 0 j h = if j = 3 ∧ h = 3 then 1 else 0 := by
    intro j h; rw [tripleCount_zero_left hc, huv, huw]; simp only [eq_comm]
  have h0_m : ∀ i h : ℕ, tripleCount G u v w i 0 h = if i = 3 ∧ h = 3 then 1 else 0 := by
    intro i h; rw [tripleCount_zero_mid hc, hvu, hvw]; simp only [eq_comm]
  have h0_r : ∀ i j : ℕ, tripleCount G u v w i j 0 = if i = 3 ∧ j = 3 then 1 else 0 := by
    intro i j; rw [tripleCount_zero_right hc, hwu, hwv]; simp only [eq_comm]
  have htri_lm : ∀ {i j : ℕ} (h : ℕ), i + j < 3 → tripleCount G u v w i j h = 0 := by
    intro i j h hlt
    exact tripleCount_eq_zero_of_not_triangle_left_mid hc u v w h (Or.inl (by omega))
  have htri_lr : ∀ {i h : ℕ} (j : ℕ), i + h < 3 → tripleCount G u v w i j h = 0 := by
    intro i h j hlt
    exact tripleCount_eq_zero_of_not_triangle_left_right hc u v w j (Or.inl (by omega))
  have htri_mr : ∀ {j h : ℕ} (i : ℕ), j + h < 3 → tripleCount G u v w i j h = 0 := by
    intro j h i hlt
    exact tripleCount_eq_zero_of_not_triangle_mid_right hc u v w i (Or.inl (by omega))
  set x331 := tripleCount G u v w 3 3 1
  set x313 := tripleCount G u v w 3 1 3
  set x133 := tripleCount G u v w 1 3 3
  set x332 := tripleCount G u v w 3 3 2
  set x323 := tripleCount G u v w 3 2 3
  set x233 := tripleCount G u v w 2 3 3
  set α := tripleCount G u v w 3 3 3
  have he_33 : 1 + x331 + x332 + α = 4 * (r : ℚ) := by
    have hsum := sum_tripleCount_right hG u v w (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
    rw [huv, twoParamArray_p3_33_rat hr ht, sum_range_four, h0_r] at hsum
    simpa [x331, x332, α] using hsum
  have he_33_m : 1 + x313 + x323 + α = 4 * (r : ℚ) := by
    have hsum := sum_tripleCount_mid hG u v w (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
    rw [huw, twoParamArray_p3_33_rat hr ht, sum_range_four, h0_m] at hsum
    simpa [x313, x323, α] using hsum
  have he_33_l : 1 + x133 + x233 + α = 4 * (r : ℚ) := by
    have hsum := sum_tripleCount_left hG u v w (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
    rw [hvw, twoParamArray_p3_33_rat hr ht, sum_range_four, h0_l] at hsum
    simpa [x133, x233, α] using hsum
  have he_31_r : tripleCount G u v w 3 1 2 + x313 = (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_right hG u v w (by omega : 3 ≤ 3) (by omega : 1 ≤ 3)
    rw [huv, twoParamArray_p3_31_rat hr ht, sum_range_four, h0_r, htri_mr 3 (by omega)] at hsum
    simpa [x313] using hsum
  have he_13_r : tripleCount G u v w 1 3 2 + x133 = (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_right hG u v w (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
    rw [huv, twoParamArray_p3_13_rat ht, sum_range_four, h0_r, htri_lr 3 (by omega)] at hsum
    simpa [x133] using hsum
  have he_31_m : tripleCount G u v w 3 2 1 + x331 = (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_mid hG u v w (by omega : 3 ≤ 3) (by omega : 1 ≤ 3)
    rw [huw, twoParamArray_p3_31_rat hr ht, sum_range_four, h0_m, htri_mr 3 (by omega)] at hsum
    simpa [x331] using hsum
  have he_13_m : tripleCount G u v w 1 2 3 + x133 = (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_mid hG u v w (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
    rw [huw, twoParamArray_p3_13_rat ht, sum_range_four, h0_m, htri_lm 3 (by omega)] at hsum
    simpa [x133] using hsum
  have he_31_l : tripleCount G u v w 2 3 1 + x331 = (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_left hG u v w (by omega : 3 ≤ 3) (by omega : 1 ≤ 3)
    rw [hvw, twoParamArray_p3_31_rat hr ht, sum_range_four, h0_l, htri_lr 3 (by omega)] at hsum
    simpa [x331] using hsum
  have he_13_l : tripleCount G u v w 2 1 3 + x313 = (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_left hG u v w (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
    rw [hvw, twoParamArray_p3_13_rat ht, sum_range_four, h0_l, htri_lm 3 (by omega)] at hsum
    simpa [x313] using hsum
  obtain ⟨hk113, hk131, hk311⟩ := twoParam_krein_triple_eqns hr ht hG u v w
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two] at hk113 hk131 hk311
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [hv3] at hk113 hk131 hk311
  have hz111 : tripleCount G u v w 1 1 1 = 0 := htri_lm 1 (by omega)
  have hz112 : tripleCount G u v w 1 1 2 = 0 := htri_lm 2 (by omega)
  have hz113 : tripleCount G u v w 1 1 3 = 0 := htri_lm 3 (by omega)
  have hz121 : tripleCount G u v w 1 2 1 = 0 := htri_lr 2 (by omega)
  have hz131 : tripleCount G u v w 1 3 1 = 0 := htri_lr 3 (by omega)
  have hz211 : tripleCount G u v w 2 1 1 = 0 := htri_mr 2 (by omega)
  have hz311 : tripleCount G u v w 3 1 1 = 0 := htri_mr 3 (by omega)
  simp only [h0_l, h0_m, h0_r, hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hk113 hk131 hk311
  norm_num at hk113 hk131 hk311
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  have ht_ne : (t : ℚ) ≠ 0 := by linarith
  have h4r_m1_pos : (0 : ℚ) < 4 * (r : ℚ) - 1 := by linarith
  have h4r_p1_pos : (0 : ℚ) < 4 * (r : ℚ) + 1 := by linarith
  have h8r_pos : (0 : ℚ) < 8 * (r : ℚ) := by linarith
  have h2r_p1_pos : (0 : ℚ) < 2 * (r : ℚ) + 1 := by linarith
  have hx_eq12 : x331 = x313 := by
    have hdiff : 4 * (t : ℚ) * (2 * (r : ℚ) + 1) * (x331 - x313) = 0 := by
      linear_combination hk131 - hk113 + ((r : ℚ) + (t : ℚ)) * (he_33 - he_33_m) +
        ((r : ℚ) + (t : ℚ)) * (he_13_m + he_31_m - he_13_r - he_31_r)
    have hne : 4 * (t : ℚ) * (2 * (r : ℚ) + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht_ne) h2r_p1_pos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hx_eq13 : x331 = x133 := by
    have hdiff : 4 * (t : ℚ) * (2 * (r : ℚ) + 1) * (x331 - x133) = 0 := by
      linear_combination hk311 - hk113 + ((r : ℚ) + (t : ℚ)) * (he_33 - he_33_l) +
        ((r : ℚ) + (t : ℚ)) * (he_31_l + he_13_l - he_13_r - he_31_r)
    have hne : 4 * (t : ℚ) * (2 * (r : ℚ) + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht_ne) h2r_p1_pos.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hx331_rel :
      (t : ℚ) * ((4 * (r : ℚ) - 1) * x331 - (α - 4 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1)) = 0 := by
    linear_combination hk113 - ((r : ℚ) + (t : ℚ)) * he_33 + ((r : ℚ) + (t : ℚ)) * he_13_r +
      ((r : ℚ) + (t : ℚ)) * he_31_r + (t : ℚ) * (4 * (r : ℚ) + 1) * hx_eq12 +
      (t : ℚ) * (4 * (r : ℚ) + 1) * hx_eq13
  have hx331_eq : (4 * (r : ℚ) - 1) * x331 = (α - 4 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hx331_rel).resolve_left ht_ne)
  have hx332_eq : (4 * (r : ℚ) - 1) * x332 = 8 * (r : ℚ) * (4 * (r : ℚ) - 1 - α) := by
    linear_combination (4 * (r : ℚ) - 1) * he_33 - hx331_eq
  have hx331_nn : 0 ≤ x331 := tripleCount_nonneg G u v w 3 3 1
  have hx332_nn : 0 ≤ x332 := tripleCount_nonneg G u v w 3 3 2
  have hα_ge : 4 * (r : ℚ) - 1 ≤ α := by
    have hprod : 0 ≤ (α - 4 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) := by
      rw [← hx331_eq]; exact mul_nonneg h4r_m1_pos.le hx331_nn
    have hsub : 0 ≤ α - 4 * (r : ℚ) + 1 := nonneg_of_mul_nonneg_left hprod h4r_p1_pos
    linarith
  have hα_le : α ≤ 4 * (r : ℚ) - 1 := by
    have hprod : 0 ≤ 8 * (r : ℚ) * (4 * (r : ℚ) - 1 - α) := by
      rw [← hx332_eq]; exact mul_nonneg h4r_m1_pos.le hx332_nn
    have hsub : 0 ≤ 4 * (r : ℚ) - 1 - α := nonneg_of_mul_nonneg_right hprod h8r_pos
    linarith
  have hα_eq : α = 4 * (r : ℚ) - 1 := le_antisymm hα_le hα_ge
  have hx331_zero : x331 = 0 := by
    have h0 : (4 * (r : ℚ) - 1) * x331 = 0 := by rw [hx331_eq, hα_eq]; ring
    exact (mul_eq_zero.mp h0).resolve_left h4r_m1_pos.ne'
  have hx332_zero : x332 = 0 := by
    have h0 : (4 * (r : ℚ) - 1) * x332 = 0 := by rw [hx332_eq, hα_eq]; ring
    exact (mul_eq_zero.mp h0).resolve_left h4r_m1_pos.ne'
  have hx133_zero : x133 = 0 := hx_eq13.symm.trans hx331_zero
  have hx233_zero : x233 = 0 := by linarith [he_33_l, hx133_zero, hα_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.cast_eq_zero.mp hx133_zero
  · exact Nat.cast_eq_zero.mp hx233_zero
  · exact Nat.cast_eq_zero.mp hx331_zero
  · exact Nat.cast_eq_zero.mp hx332_zero

end MutuallyDistThree

section LemmaTwo

private lemma finset_card_eq_one_of_le_one_of_sum_eq_card {α : Type*} (s : Finset α) (f : α → ℕ)
    (hle : ∀ x ∈ s, f x ≤ 1) (hsum : ∑ x ∈ s, f x = s.card) :
    ∀ x ∈ s, f x = 1 := by
  intro x hx
  by_contra hne
  have hlt : f x < 1 := Nat.lt_of_le_of_ne (hle x hx) hne
  have hsum_lt : ∑ y ∈ s, f y < ∑ _y ∈ s, (1 : ℕ) :=
    Finset.sum_lt_sum (fun y hy ↦ hle y hy) ⟨x, hx, hlt⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_lt
  omega

/-- For any finite distance-regular graph with intersection array `twoParamArray r t` ($r, t \ge 1$)
and any three vertices $u', v, w$ with $\mathrm{dist}(u', v) = 1$, $\mathrm{dist}(u', w) = 2$, and
$\mathrm{dist}(v, w) = 3$, the triple intersection number
$\begin{bmatrix} u' & v & w \\ 3 & 3 & 3 \end{bmatrix}$ equals $1$. -/
theorem tripleIntersectionCount_three_three_three_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t))
    {u' v w : V} (hu'v : G.dist u' v = 1) (hu'w : G.dist u' w = 2) (hvw : G.dist v w = 3) :
    G.tripleIntersectionCount u' v w 3 3 3 = 1 := by
  classical
  have hc := hG.connected
  let I33 : Finset V := G.distSphereFinset v 3 ∩ G.distSphereFinset w 3
  have hI33_card : I33.card = 4 * r := by
    have hq : (I33.card : ℚ) = 4 * (r : ℚ) := by
      have hcomm := hG.commonSphereCount_cast_eq hvw (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
      rw [twoParamArray_p3_33_rat hr ht] at hcomm
      have hcard_eq : (G.commonSphereCount v w 3 3 : ℚ) = (I33.card : ℚ) := by
        congr 1
        rw [commonSphereCount_def, ← coe_distSphereFinset, ← coe_distSphereFinset,
          ← Finset.coe_inter, Set.ncard_coe_finset]
      rwa [hcard_eq] at hcomm
    exact_mod_cast hq
  have hw_not_mem : w ∉ I33 := by
    intro hw
    have hw3 : w ∈ G.distSphereFinset w 3 := (Finset.mem_inter.mp hw).2
    rw [hc.mem_distSphereFinset_iff, dist_self] at hw3
    omega
  let S' : Finset V := insert w I33
  have hS'_card : S'.card = 4 * r + 1 := by
    rw [Finset.card_insert_of_notMem hw_not_mem, hI33_card]
  have hS'_dist_v : ∀ y ∈ S', G.dist v y = 3 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact hvw
    · exact hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hyI).1
  have hS'_pair_dist : ∀ y₁ ∈ S', ∀ y₂ ∈ S', y₁ ≠ y₂ → G.dist y₁ y₂ = 3 := by
    intro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_insert.mp hy₁ with rfl | hy₁I
    · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂I
      · exact (hne rfl).elim
      · exact hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hy₂I).2
    · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂I
      · rw [dist_comm]
        exact hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hy₁I).2
      · have hvy₁ : G.dist v y₁ = 3 := hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hy₁I).1
        have hvy₂ : G.dist v y₂ = 3 := hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hy₂I).1
        have hwy₁ : G.dist w y₁ = 3 := hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hy₁I).2
        have hwy₂ : G.dist w y₂ = 3 := hc.mem_distSphereFinset_iff.mp (Finset.mem_inter.mp hy₂I).2
        have hy₁v : G.dist y₁ v = 3 := dist_comm.trans hvy₁
        have hy₁w : G.dist y₁ w = 3 := dist_comm.trans hwy₁
        obtain ⟨h133, h233, _, _⟩ := twoParam_dist_three_tripleCount hr ht hG hy₁v hy₁w hvw
        have hd_le : G.dist y₁ y₂ ≤ 3 := by
          rw [← hG.diam_eq]; exact hc.dist_le_diam_of_finite y₁ y₂
        have hd_ne0 : G.dist y₁ y₂ ≠ 0 := by
          intro h0; exact hne (hc.dist_eq_zero_iff.mp h0)
        have hd_ne1 : G.dist y₁ y₂ ≠ 1 := by
          intro h1
          have hmem : y₂ ∈ (G.distSphere y₁ 1 ∩ G.distSphere v 3) ∩ G.distSphere w 3 :=
            ⟨⟨hc.mem_distSphere_iff.mpr h1, hc.mem_distSphere_iff.mpr hvy₂⟩,
              hc.mem_distSphere_iff.mpr hwy₂⟩
          have hpos : 0 < G.tripleIntersectionCount y₁ v w 1 3 3 :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨y₂, hmem⟩
          omega
        have hd_ne2 : G.dist y₁ y₂ ≠ 2 := by
          intro h2
          have hmem : y₂ ∈ (G.distSphere y₁ 2 ∩ G.distSphere v 3) ∩ G.distSphere w 3 :=
            ⟨⟨hc.mem_distSphere_iff.mpr h2, hc.mem_distSphere_iff.mpr hvy₂⟩,
              hc.mem_distSphere_iff.mpr hwy₂⟩
          have hpos : 0 < G.tripleIntersectionCount y₁ v w 2 3 3 :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨y₂, hmem⟩
          omega
        omega
  let Γ₁v : Finset V := G.distSphereFinset v 1
  let F : V → Finset V := fun x ↦ S'.filter fun y ↦ G.dist x y = 3
  have hF_le : ∀ x ∈ Γ₁v, (F x).card ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    simp only [F, Finset.mem_filter] at hy₁ hy₂
    have hy₁y₂ : G.dist y₁ y₂ = 3 := hS'_pair_dist y₁ hy₁.1 y₂ hy₂.1 hne
    obtain ⟨h133, _, _, _⟩ :=
      twoParam_dist_three_tripleCount hr ht hG (hS'_dist_v y₁ hy₁.1) (hS'_dist_v y₂ hy₂.1) hy₁y₂
    have hmem : x ∈ (G.distSphere v 1 ∩ G.distSphere y₁ 3) ∩ G.distSphere y₂ 3 :=
      ⟨⟨hc.mem_distSphere_iff.mpr (hc.mem_distSphereFinset_iff.mp hx),
        hc.mem_distSphere_iff.mpr (dist_comm.trans hy₁.2)⟩,
        hc.mem_distSphere_iff.mpr (dist_comm.trans hy₂.2)⟩
    have hpos : 0 < G.tripleIntersectionCount v y₁ y₂ 1 3 3 :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hmem⟩
    omega
  have hsum_F : ∑ x ∈ Γ₁v, (F x).card = Γ₁v.card := by
    have hswap : ∑ x ∈ Γ₁v, (F x).card =
        ∑ y ∈ S', (Γ₁v ∩ G.distSphereFinset y 3).card := by
      simp_rw [F, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxy : G.dist x y = 3
      · have hmem : x ∈ G.distSphereFinset y 3 :=
          hc.mem_distSphereFinset_iff.mpr (dist_comm.trans hxy)
        simp [hxy, hmem]
      · have hnmem : x ∉ G.distSphereFinset y 3 := by
          rw [hc.mem_distSphereFinset_iff, dist_comm]; exact hxy
        simp [hxy, hnmem]
    have hfiber : ∀ y ∈ S', (Γ₁v ∩ G.distSphereFinset y 3).card = (2 * r + 1) * (4 * t - 1) := by
      intro y hy
      have hq : ((Γ₁v ∩ G.distSphereFinset y 3).card : ℚ) =
          (((2 * r + 1) * (4 * t - 1) : ℕ) : ℚ) := by
        have hcomm :=
          hG.commonSphereCount_cast_eq (hS'_dist_v y hy) (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
        rw [twoParamArray_p3_13_rat ht] at hcomm
        have hcard_eq : (G.commonSphereCount v y 1 3 : ℚ) =
            ((Γ₁v ∩ G.distSphereFinset y 3).card : ℚ) := by
          congr 1
          rw [commonSphereCount_def, ← coe_distSphereFinset, ← coe_distSphereFinset,
            ← Finset.coe_inter, Set.ncard_coe_finset]
        have ha3_cast : (((2 * r + 1) * (4 * t - 1) : ℕ) : ℚ) =
            (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
          push_cast
          rw [nat_four_t_sub_one_cast ht]
        rw [← hcard_eq, hcomm, ha3_cast]
      exact_mod_cast hq
    have hΓ1_card : Γ₁v.card = (2 * r + 1) * (4 * r + 1) * (4 * t - 1) := by
      have hq : (Γ₁v.card : ℚ) = (((2 * r + 1) * (4 * r + 1) * (4 * t - 1) : ℕ) : ℚ) := by
        dsimp only [Γ₁v]
        have hcard1 := twoParam_sphereCard_rat hr ht hG v 1
        simp only [Fin.val_one, twoParamSphereRat_one] at hcard1
        rw [hcard1]
        push_cast
        rw [nat_four_t_sub_one_cast ht]
      exact_mod_cast hq
    rw [hswap, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hS'_card, hΓ1_card]
    ring
  have hu'_mem : u' ∈ Γ₁v := hc.mem_distSphereFinset_iff.mpr (dist_comm.trans hu'v)
  have hFu'_card : (F u').card = 1 :=
    finset_card_eq_one_of_le_one_of_sum_eq_card Γ₁v (fun x ↦ (F x).card) hF_le hsum_F u' hu'_mem
  have hFu'_eq : F u' = I33.filter fun y ↦ G.dist u' y = 3 := by
    ext y
    simp only [F, S', Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hyI, hdist⟩
      · omega
      · exact ⟨hyI, hdist⟩
    · rintro ⟨hyI, hdist⟩
      exact ⟨Or.inr hyI, hdist⟩
  have htriple_card : G.tripleIntersectionCount u' v w 3 3 3 =
      (I33.filter fun y ↦ G.dist u' y = 3).card := by
    rw [tripleIntersectionCount_def, ← coe_distSphereFinset, ← coe_distSphereFinset,
      ← coe_distSphereFinset, ← Finset.coe_inter, ← Finset.coe_inter, Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [I33, Finset.mem_inter, Finset.mem_filter, hc.mem_distSphereFinset_iff]
    tauto
  rw [htriple_card, ← hFu'_eq, hFu'_card]

end LemmaTwo

section Nonexistence

private lemma twoParamArray_c2_ne_zero {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) ≠ 0 := by
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  positivity

private lemma twoParamArray_four_t_sub_one_ne_zero {t : ℕ} (ht : 1 ≤ t) :
    4 * (t : ℚ) - 1 ≠ 0 := by
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  linarith

private lemma twoParamArray_b0_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).b 0 : ℚ) =
      (2 * (r : ℚ) + 1) * (4 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) :=
  twoParamArray_bVal_zero_rat ht

private lemma twoParamArray_b1_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).b 1 : ℚ) =
      8 * (r : ℚ) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) :=
  twoParamArray_bVal_one_rat ht

private lemma twoParamArray_b2_rat (r t : ℕ) :
    ((twoParamArray r t).b 2 : ℚ) = ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) :=
  twoParamArray_bVal_two_rat r t

private lemma twoParamArray_c1_rat (r t : ℕ) :
    ((twoParamArray r t).c 1 : ℚ) = ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) :=
  twoParamArray_cVal_two_rat r t

private lemma twoParamArray_c2_rat {r t : ℕ} (ht : 1 ≤ t) :
    ((twoParamArray r t).c 2 : ℚ) =
      4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) :=
  twoParamArray_cVal_three_rat ht

private lemma twoParamArray_p3_21_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 2 1 =
      4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
  have hne := twoParamArray_c2_ne_zero hr ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte]
  rw [twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht]
  norm_num
  rw [twoParamArray_c1_rat r t, twoParamArray_c2_rat ht]
  field_simp

private lemma twoParamArray_p3_22_mul_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ((r : ℚ) + (t : ℚ)) *
      (twoParamArray r t).intersectionNumberQ
        ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 2 2 =
      8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
        (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
        4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) * ((r : ℚ) + (t : ℚ)) -
        ((r : ℚ) + (t : ℚ)) *
          (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
            (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ) - 1) := by
  have hne := twoParamArray_c2_ne_zero hr ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_bVal_three, twoParamArray_bVal_four, twoParamArray_cVal_four]
  rw [twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht,
    twoParamArray_aVal_three_rat ht]
  norm_num
  rw [twoParamArray_c1_rat r t, twoParamArray_c2_rat ht]
  field_simp
  ring

private lemma twoParamArray_p3_23_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 2 3 =
      2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
        1 - (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ) := by
  have hne := twoParamArray_c2_ne_zero hr ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_bVal_three, twoParamArray_bVal_four, twoParamArray_cVal_four]
  rw [twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht,
    twoParamArray_aVal_three_rat ht]
  norm_num
  rw [twoParamArray_b0_rat ht, twoParamArray_b2_rat r t,
    twoParamArray_c1_rat r t, twoParamArray_c2_rat ht]
  field_simp
  ring

private lemma twoParamArray_p2_11_rat (r t : ℕ) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 1 1 =
      ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) := by
  dsimp only [IntersectionArray.intersectionNumberQ_one]
  rw [twoParamArray_cVal_two_rat r t]
  norm_num

private lemma twoParamArray_p2_12_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 1 2 =
      32 * (r : ℚ) ^ 2 * (t : ℚ) - 16 * (r : ℚ) ^ 2 + 16 * (r : ℚ) * (t : ℚ) -
        8 * (r : ℚ) + 2 * (t : ℚ) - 1 := by
  dsimp only [IntersectionArray.intersectionNumberQ_one]
  rw [twoParamArray_aVal_two_rat hr ht]
  norm_num

private lemma twoParamArray_p2_13_rat (r t : ℕ) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 1 3 =
      ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) := by
  dsimp only [IntersectionArray.intersectionNumberQ_one]
  rw [twoParamArray_bVal_two_rat r t]
  norm_num

private lemma twoParamArray_p2_21_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (twoParamArray r t).intersectionNumberQ
      ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 2 1 =
      32 * (r : ℚ) ^ 2 * (t : ℚ) - 16 * (r : ℚ) ^ 2 + 16 * (r : ℚ) * (t : ℚ) -
        8 * (r : ℚ) + 2 * (t : ℚ) - 1 := by
  have hne := twoParamArray_c2_ne_zero hr ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte]
  rw [twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht]
  norm_num
  rw [twoParamArray_c1_rat r t]
  field_simp
  ring

private lemma twoParamArray_p2_32_mul_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) * ((r : ℚ) + (t : ℚ)) *
      (twoParamArray r t).intersectionNumberQ
        ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 3 2 =
      ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) *
        (8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
          (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
          4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) * ((r : ℚ) + (t : ℚ)) -
          ((r : ℚ) + (t : ℚ)) *
            (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
              1 - (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ))) := by
  have hne := twoParamArray_c2_ne_zero hr ht
  have h4t1 := twoParamArray_four_t_sub_one_ne_zero ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_bVal_three, twoParamArray_bVal_four, twoParamArray_cVal_four,
    twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht,
    twoParamArray_aVal_three_rat ht]
  norm_num
  rw [twoParamArray_b0_rat ht, twoParamArray_b1_rat ht, twoParamArray_b2_rat r t,
    twoParamArray_c1_rat r t, twoParamArray_c2_rat ht]
  field_simp
  ring

private lemma twoParamArray_p2_33_mul_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) * ((r : ℚ) + (t : ℚ)) *
      (twoParamArray r t).intersectionNumberQ
        ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 2 3 3 =
      (4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) * ((r : ℚ) + (t : ℚ)) *
        (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
          ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1)) -
        ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) *
          (8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
            (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
            4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) * ((r : ℚ) + (t : ℚ)) -
            ((r : ℚ) + (t : ℚ)) *
              (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
                1 - (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ))) := by
  have hne := twoParamArray_c2_ne_zero hr ht
  have h4t1 := twoParamArray_four_t_sub_one_ne_zero ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_bVal_three, twoParamArray_bVal_four, twoParamArray_cVal_four,
    twoParamArray_aVal_one_rat hr ht, twoParamArray_aVal_two_rat hr ht,
    twoParamArray_aVal_three_rat ht]
  norm_num
  rw [twoParamArray_b0_rat ht, twoParamArray_b1_rat ht, twoParamArray_b2_rat r t,
    twoParamArray_c1_rat r t, twoParamArray_c2_rat ht]
  field_simp
  ring

private lemma twoParamArray_p1_22_mul_rat {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ((r : ℚ) + (t : ℚ)) *
      (twoParamArray r t).intersectionNumberQ
        ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 1 2 2 =
      8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
        (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
        2 * ((r : ℚ) + (t : ℚ)) *
          (8 * (r : ℚ) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ))) := by
  have hne := twoParamArray_c2_ne_zero hr ht
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, ↓reduceIte,
    twoParamArray_cVal_one, twoParamArray_aVal_zero]
  rw [twoParamArray_aVal_two_rat hr ht]
  norm_num
  rw [twoParamArray_b1_rat ht, twoParamArray_c1_rat r t]
  field_simp
  ring

private lemma twoParam_one_two_three_algebra (r t : ℚ)
    {x112 x113 x121 x122 x123 x212 x213 x221 x222 x223 x231 x232 x233 x321 x322 x323 x331 x332
      x333 : ℚ}
    (hL21 : x121 + x221 + x321 = 4 * r * (2 * r + 1) * (4 * t - 1))
    (hL22 : (r + t) * (x122 + x222 + x322) =
      8 * r * (2 * r + 1) * (4 * t - 1) * (4 * r * t - r + 2 * t) -
        4 * r * (2 * r + 1) * (4 * t - 1) * (r + t) -
        (r + t) *
          (2 * (4 * r + 1) * (4 * r * t - r + 2 * t) - (2 * r + 1) * (4 * t - 1) - 4 * r - 1))
    (hL23 : x123 + x223 + x323 =
      2 * (4 * r + 1) * (4 * r * t - r + 2 * t) - 1 - (2 * r + 1) * (4 * t - 1) - 4 * r)
    (hL31 : x231 + x331 = (2 * r + 1) * (4 * t - 1))
    (hM11 : x121 = (r + t) * (4 * r + 1))
    (hM12 : x112 + x122 =
      32 * r ^ 2 * t - 16 * r ^ 2 + 16 * r * t - 8 * r + 2 * t - 1)
    (hM13 : 1 + x113 + x123 = (r + t) * (4 * r + 1))
    (hM21 : x221 + x231 =
      32 * r ^ 2 * t - 16 * r ^ 2 + 16 * r * t - 8 * r + 2 * t - 1)
    (hM32 : (4 * r * (2 * r + 1) * (4 * t - 1)) * (r + t) * (x322 + x332) =
      (r + t) * (4 * r + 1) *
        (8 * r * (2 * r + 1) * (4 * t - 1) * (4 * r * t - r + 2 * t) -
          4 * r * (2 * r + 1) * (4 * t - 1) * (r + t) -
          (r + t) *
            (2 * (4 * r + 1) * (4 * r * t - r + 2 * t) -
              1 - (2 * r + 1) * (4 * t - 1) - 4 * r)))
    (hM33 : (4 * r * (2 * r + 1) * (4 * t - 1)) * (r + t) * (x323 + x333) =
      (4 * r * (2 * r + 1) * (4 * t - 1)) * (r + t) *
        (2 * (4 * r + 1) * (4 * r * t - r + 2 * t) - (r + t) * (4 * r + 1)) -
        (r + t) * (4 * r + 1) *
          (8 * r * (2 * r + 1) * (4 * t - 1) * (4 * r * t - r + 2 * t) -
            4 * r * (2 * r + 1) * (4 * t - 1) * (r + t) -
            (r + t) *
              (2 * (4 * r + 1) * (4 * r * t - r + 2 * t) -
                1 - (2 * r + 1) * (4 * t - 1) - 4 * r)))
    (hR22 : (r + t) * (x221 + x222 + x223) =
      8 * r * (2 * r + 1) * (4 * t - 1) * (4 * r * t - r + 2 * t) -
        2 * (r + t) * (8 * r * (4 * r * t - r + 2 * t)))
    (hk113 :
      (4 * r + 1) * (r + t) - (4 * r + 1) * (r * (4 * t - 1)) +
        (r + t) * x112 - r * (4 * t - 1) * x113 -
        (4 * r * t - r + 2 * t) * x331 + (r + t) * x332 -
        r * (4 * t - 1) * x333 = 0)
    (hk131 :
      -(4 * t - 1) * (4 * r * t - r + 2 * t) +
        (r + t) * x121 + (4 * r * t - r + 2 * t) * x113 - (r + t) * x123 -
        (r + t) * x321 + r * (4 * t - 1) * x331 +
        (r + t) * x323 - r * (4 * t - 1) * x333 = 0) :
    (4 * r * (2 * r + 1) * (4 * t - 1) * 8 * t * (2 * r + 1) * (r + t)) *
      (2 * x113 - (4 * r + 1) * x333 - 2 * (2 * t - 2 * r - 1)) = 0 := by
  have _ := (x212, x213, x232, x233)
  set D32 := 4 * r * (2 * r + 1) * (4 * t - 1)
  linear_combination
    D32 * 2 * (4 * r + 1) * (r + t) * hk113 +
    D32 * 2 * (4 * r + 3) * (r + t) * hk131 +
    D32 * 2 * (4 * r + 3) * (r + t) ^ 2 * hL21 +
    D32 * 2 * (4 * r + 1) * (r + t) * hL22 +
    D32 * 2 * (4 * r + 1) * (r + t) ^ 2 * hL23 +
    D32 * 4 * (r + t) ^ 2 * hL31 -
    D32 * 4 * (4 * r + 3) * (r + t) ^ 2 * hM11 -
    D32 * 2 * (4 * r + 1) * (r + t) ^ 2 * hM12 +
    D32 * 4 * (r + t) ^ 2 * hM13 -
    D32 * 4 * (r + t) ^ 2 * hM21 -
    2 * (4 * r + 1) * (r + t) * hM32 -
    8 * (2 * r + 1) * (r + t) * hM33 -
    D32 * 2 * (4 * r + 1) * (r + t) * hR22

/-- No finite distance-regular graph has diameter $3$ and intersection array `twoParamArray r t`
for $r, t \ge 1$. -/
theorem isDistanceRegular_twoParamArray_false {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hG : G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t)) :
    False := by
  classical
  set k := (2 * r + 1) * (4 * r + 1) * (4 * t - 1)
  have hc := hG.connected
  obtain ⟨u', v, hu'v⟩ :=
    hc.exists_dist_eq_of_le_diam (l := 1) (by rw [hG.diam_eq]; omega)
  have hcomm_pos : 0 < G.commonSphereCount u' v 2 3 := by
    have hq : (G.commonSphereCount u' v 2 3 : ℚ) =
        8 * (r : ℚ) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) := by
      have hc23 := hG.commonSphereCount_cast_eq hu'v (by omega : 2 ≤ 3) (by omega : 3 ≤ 3)
      rwa [twoParamArray_p1_23_rat hr ht] at hc23
    have hq_pos : (0 : ℚ) < (G.commonSphereCount u' v 2 3 : ℚ) := by
      rw [hq]
      have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
      have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
      have hrt2 : 0 < 4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ) := by nlinarith
      positivity
    exact Nat.cast_pos.mp hq_pos
  obtain ⟨w, hw_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hcomm_pos
  have hu'w : G.dist u' w = 2 := hc.mem_distSphere_iff.mp hw_mem.1
  have hvw : G.dist v w = 3 := hc.mem_distSphere_iff.mp hw_mem.2
  have hvu' : G.dist v u' = 1 := dist_comm.trans hu'v
  have hwu' : G.dist w u' = 2 := dist_comm.trans hu'w
  have hwv : G.dist w v = 3 := dist_comm.trans hvw
  have h333 : tripleCount G u' v w 3 3 3 = 1 := by
    rw [tripleCount_eq_cast,
      tripleIntersectionCount_three_three_three_eq_one hr ht hG hu'v hu'w hvw, Nat.cast_one]
  have h0_l : ∀ j h : ℕ, tripleCount G u' v w 0 j h = if j = 1 ∧ h = 2 then 1 else 0 := by
    intro j h; rw [tripleCount_zero_left hc, hu'v, hu'w]; simp only [eq_comm]
  have h0_m : ∀ i h : ℕ, tripleCount G u' v w i 0 h = if i = 1 ∧ h = 3 then 1 else 0 := by
    intro i h; rw [tripleCount_zero_mid hc, hvu', hvw]; simp only [eq_comm]
  have h0_r : ∀ i j : ℕ, tripleCount G u' v w i j 0 = if i = 2 ∧ j = 3 then 1 else 0 := by
    intro i j; rw [tripleCount_zero_right hc, hwu', hwv]; simp only [eq_comm]
  have htri_lm : ∀ {i j : ℕ} (h : ℕ),
      (i + j < 1 ∨ 1 + j < i ∨ 1 + i < j) → tripleCount G u' v w i j h = 0 := by
    intro i j h hcond
    exact tripleCount_eq_zero_of_not_triangle_left_mid hc u' v w h (by omega)
  have htri_lr : ∀ {i h : ℕ} (j : ℕ),
      (i + h < 2 ∨ 2 + h < i ∨ 2 + i < h) → tripleCount G u' v w i j h = 0 := by
    intro i h j hcond
    exact tripleCount_eq_zero_of_not_triangle_left_right hc u' v w j (by omega)
  have htri_mr : ∀ {j h : ℕ} (i : ℕ),
      (j + h < 3 ∨ 3 + h < j ∨ 3 + j < h) → tripleCount G u' v w i j h = 0 := by
    intro j h i hcond
    exact tripleCount_eq_zero_of_not_triangle_mid_right hc u' v w i (by omega)
  have hz131 : tripleCount G u' v w 1 3 1 = 0 := htri_lm 1 (by omega)
  have hz132 : tripleCount G u' v w 1 3 2 = 0 := htri_lm 2 (by omega)
  have hz133 : tripleCount G u' v w 1 3 3 = 0 := htri_lm 3 (by omega)
  have hz311 : tripleCount G u' v w 3 1 1 = 0 := htri_lm 1 (by omega)
  have hz312 : tripleCount G u' v w 3 1 2 = 0 := htri_lm 2 (by omega)
  have hz313 : tripleCount G u' v w 3 1 3 = 0 := htri_lm 3 (by omega)
  have hz111 : tripleCount G u' v w 1 1 1 = 0 := htri_mr 1 (by omega)
  have hz211 : tripleCount G u' v w 2 1 1 = 0 := htri_mr 2 (by omega)
  have hL21 : tripleCount G u' v w 1 2 1 + tripleCount G u' v w 2 2 1 +
      tripleCount G u' v w 3 2 1 =
      4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_left hG u' v w (by omega : 2 ≤ 3) (by omega : 1 ≤ 3)
    rw [hvw, twoParamArray_p3_21_rat hr ht, sum_range_four, h0_l] at hsum
    simpa using hsum
  have hL22 : ((r : ℚ) + (t : ℚ)) *
      (tripleCount G u' v w 1 2 2 + tripleCount G u' v w 2 2 2 +
        tripleCount G u' v w 3 2 2) =
      8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
        (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
        4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) * ((r : ℚ) + (t : ℚ)) -
        ((r : ℚ) + (t : ℚ)) *
          (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
            (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ) - 1) := by
    have hsum := sum_tripleCount_left hG u' v w (by omega : 2 ≤ 3) (by omega : 2 ≤ 3)
    rw [hvw, sum_range_four, h0_l] at hsum
    have hsum' : tripleCount G u' v w 1 2 2 + tripleCount G u' v w 2 2 2 +
        tripleCount G u' v w 3 2 2 =
        (twoParamArray r t).intersectionNumberQ k 3 2 2 := by
      simpa using hsum
    rw [hsum', twoParamArray_p3_22_mul_rat hr ht]
  have hL23 : tripleCount G u' v w 1 2 3 + tripleCount G u' v w 2 2 3 +
      tripleCount G u' v w 3 2 3 =
      2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
        1 - (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ) := by
    have hsum := sum_tripleCount_left hG u' v w (by omega : 2 ≤ 3) (by omega : 3 ≤ 3)
    rw [hvw, twoParamArray_p3_23_rat hr ht, sum_range_four, h0_l] at hsum
    simpa using hsum
  have hL31 : tripleCount G u' v w 2 3 1 + tripleCount G u' v w 3 3 1 =
      (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) := by
    have hsum := sum_tripleCount_left hG u' v w (by omega : 3 ≤ 3) (by omega : 1 ≤ 3)
    rw [hvw, twoParamArray_p3_31_rat hr ht, sum_range_four, h0_l, hz131] at hsum
    simpa using hsum
  have hM11 : tripleCount G u' v w 1 2 1 = ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) := by
    have hsum := sum_tripleCount_mid hG u' v w (by omega : 1 ≤ 3) (by omega : 1 ≤ 3)
    rw [hu'w, twoParamArray_p2_11_rat r t, sum_range_four, h0_m, hz111, hz131] at hsum
    simpa using hsum
  have hM12 : tripleCount G u' v w 1 1 2 + tripleCount G u' v w 1 2 2 =
      32 * (r : ℚ) ^ 2 * (t : ℚ) - 16 * (r : ℚ) ^ 2 + 16 * (r : ℚ) * (t : ℚ) -
        8 * (r : ℚ) + 2 * (t : ℚ) - 1 := by
    have hsum := sum_tripleCount_mid hG u' v w (by omega : 1 ≤ 3) (by omega : 2 ≤ 3)
    rw [hu'w, twoParamArray_p2_12_rat hr ht, sum_range_four, h0_m, hz132] at hsum
    simpa using hsum
  have hM13 : 1 + tripleCount G u' v w 1 1 3 + tripleCount G u' v w 1 2 3 =
      ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) := by
    have hsum := sum_tripleCount_mid hG u' v w (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
    rw [hu'w, twoParamArray_p2_13_rat r t, sum_range_four, h0_m, hz133] at hsum
    simpa using hsum
  have hM21 : tripleCount G u' v w 2 2 1 + tripleCount G u' v w 2 3 1 =
      32 * (r : ℚ) ^ 2 * (t : ℚ) - 16 * (r : ℚ) ^ 2 + 16 * (r : ℚ) * (t : ℚ) -
        8 * (r : ℚ) + 2 * (t : ℚ) - 1 := by
    have hsum := sum_tripleCount_mid hG u' v w (by omega : 2 ≤ 3) (by omega : 1 ≤ 3)
    rw [hu'w, twoParamArray_p2_21_rat hr ht, sum_range_four, h0_m, hz211] at hsum
    simpa using hsum
  have hM32 :
      (4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) * ((r : ℚ) + (t : ℚ)) *
        (tripleCount G u' v w 3 2 2 + tripleCount G u' v w 3 3 2) =
      ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) *
        (8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
          (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
          4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) * ((r : ℚ) + (t : ℚ)) -
          ((r : ℚ) + (t : ℚ)) *
            (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
              1 - (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ))) := by
    have hsum := sum_tripleCount_mid hG u' v w (by omega : 3 ≤ 3) (by omega : 2 ≤ 3)
    rw [hu'w, sum_range_four, h0_m, hz312] at hsum
    have hsum' : tripleCount G u' v w 3 2 2 + tripleCount G u' v w 3 3 2 =
        (twoParamArray r t).intersectionNumberQ k 2 3 2 := by
      simpa using hsum
    rw [hsum', twoParamArray_p2_32_mul_rat hr ht]
  have hM33 :
      (4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) * ((r : ℚ) + (t : ℚ)) *
        (tripleCount G u' v w 3 2 3 + tripleCount G u' v w 3 3 3) =
      (4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1)) * ((r : ℚ) + (t : ℚ)) *
        (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
          ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1)) -
        ((r : ℚ) + (t : ℚ)) * (4 * (r : ℚ) + 1) *
          (8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
            (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
            4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) * ((r : ℚ) + (t : ℚ)) -
            ((r : ℚ) + (t : ℚ)) *
              (2 * (4 * (r : ℚ) + 1) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
                1 - (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) - 4 * (r : ℚ))) := by
    have hsum := sum_tripleCount_mid hG u' v w (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
    rw [hu'w, sum_range_four, h0_m, hz313] at hsum
    have hsum' : tripleCount G u' v w 3 2 3 + tripleCount G u' v w 3 3 3 =
        (twoParamArray r t).intersectionNumberQ k 2 3 3 := by
      simpa using hsum
    rw [hsum', twoParamArray_p2_33_mul_rat hr ht]
  have hR22 : ((r : ℚ) + (t : ℚ)) *
      (tripleCount G u' v w 2 2 1 + tripleCount G u' v w 2 2 2 + tripleCount G u' v w 2 2 3) =
      8 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
        (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ)) -
        2 * ((r : ℚ) + (t : ℚ)) *
          (8 * (r : ℚ) * (4 * (r : ℚ) * (t : ℚ) - (r : ℚ) + 2 * (t : ℚ))) := by
    have hsum := sum_tripleCount_right hG u' v w (by omega : 2 ≤ 3) (by omega : 2 ≤ 3)
    rw [hu'v, sum_range_four, h0_r] at hsum
    have hsum' : tripleCount G u' v w 2 2 1 + tripleCount G u' v w 2 2 2 +
        tripleCount G u' v w 2 2 3 =
        (twoParamArray r t).intersectionNumberQ k 1 2 2 := by
      simpa using hsum
    rw [hsum', twoParamArray_p1_22_mul_rat hr ht]
  obtain ⟨hk113, hk131, _⟩ := twoParam_krein_triple_eqns hr ht hG u' v w
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two] at hk113 hk131
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [hv3] at hk113 hk131
  simp only [h0_l, h0_m, h0_r, hz131, hz132, hz133, hz311, hz312, hz313, hz111] at hk113 hk131
  norm_num at hk113 hk131
  have hrq : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
  have htq : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
  have h4t1_pos : 0 < 4 * (t : ℚ) - 1 := by linarith
  have hD_pos :
      0 < 4 * (r : ℚ) * (2 * (r : ℚ) + 1) * (4 * (t : ℚ) - 1) *
        8 * (t : ℚ) * (2 * (r : ℚ) + 1) * ((r : ℚ) + (t : ℚ)) := by
    positivity
  have hlin : 2 * tripleCount G u' v w 1 1 3 - (4 * (r : ℚ) + 1) * tripleCount G u' v w 3 3 3 -
      2 * (2 * (t : ℚ) - 2 * (r : ℚ) - 1) = 0 := by
    have hrel := twoParam_one_two_three_algebra (r : ℚ) (t : ℚ)
      (x212 := tripleCount G u' v w 2 1 2) (x213 := tripleCount G u' v w 2 1 3)
      (x232 := tripleCount G u' v w 2 3 2) (x233 := tripleCount G u' v w 2 3 3)
      hL21 hL22 hL23 hL31 hM11 hM12 hM13 hM21 hM32 hM33 hR22
      (by linarith [hk113]) (by linarith [hk131])
    exact (mul_eq_zero.mp hrel).resolve_left hD_pos.ne'
  rw [h333, tripleCount_eq_cast] at hlin
  have hnat : 2 * G.tripleIntersectionCount u' v w 1 1 3 + 1 = 4 * t := by
    exact_mod_cast (show (2 * (G.tripleIntersectionCount u' v w 1 1 3 : ℚ) + 1 =
      4 * (t : ℚ)) by linarith)
  omega

/-- For all integers $r, t \ge 1$, there exists no finite distance-regular simple graph of
diameter $3$ with intersection array `twoParamArray r t`. -/
theorem not_exists_isDistanceRegular_twoParamArray {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ¬ ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V),
      G.IsDistanceRegular ((2 * r + 1) * (4 * r + 1) * (4 * t - 1)) 3 (twoParamArray r t) := by
  rintro ⟨V, _, G, hG⟩
  exact isDistanceRegular_twoParamArray_false hr ht hG

end Nonexistence

end Papers.arxiv_1803_10797
