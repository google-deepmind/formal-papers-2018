/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Amir Yehudayoff, "An
   isoperimetric inequality for Hamming balls and local expansion in hypercubes",
   arXiv:1807.00626 (v3), https://arxiv.org/abs/1807.00626 (DOI: https://doi.org/10.37236/9860).
   Original paper copyright (c) 2018-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_00626.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Papers.arxiv_1807_00626.BinomialBounds
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry

/-!
# Sharpness Constructions for Hamming-Ball Isoperimetry and Local Expansion

Formalization of Section 4 of Zilin Jiang and Amir Yehudayoff,
*An isoperimetric inequality for Hamming balls and local expansion in hypercubes*
(`arXiv:1807.00626v3`, `iso_ball.tex`).

This module establishes:

1. **Hypergeometric middle-layer concentration**: explicit bound
   `(hypergeometricMeasure n (n / 2) r).real {k} ≤ √3 * √(n / (r * (n - r)))` on the interior
   domain `0 < r < n` where the denominator `r * (n - r)` is nonzero, together with the
   existential `O(√(n / (r * (n - r))))` formulation.
2. **Combinatorial counting bridge**: exact and real-valued identifications between fixed-size
   intersection slices `{X ∈ S_n(r) | #(X ∩ Y) = k}` and `hypergeometricMeasure n (n / 2) r`
   when `#Y = n / 2`.
3. **Sharpness of local expansion in hypercubes**: for `0 < ε < 1 / 2`, `n = r + s` with
   `r, s ≥ ε n`, and `α ∈ [0, 1]`, an explicit threshold subset `𝒞 ⊆ S_n(r)` of size
   `⌊α * n.choose r⌋₊` whose vertex boundary in $Q_n$ meets the normalized matching bound up to
   `O_ε(1 / √n) * n.choose r`.
4. **Sharpness of Hamming-ball vertex isoperimetry**: for `0 < ε < 1 / 2`, `ε n ≤ R ≤ n / 2`,
   and `α ∈ (ε, 1 - ε)`, an explicit half-space slice `ℳ ⊆ B_n(R)` of size
   `⌊α * #B_n(R)⌋₊` whose vertex boundary in `B_n(R)` has size at most
   `O_ε(1 / √n) * min #ℳ (#B_n(R) - #ℳ)`.

## Main declarations

* `Papers.arxiv_1807_00626.hypergeometricMeasure_half_singleton_le`,
  `Papers.arxiv_1807_00626.hypergeometricMeasure_half_singleton_bound`:
  hypergeometric middle-layer concentration bound on the interior domain `0 < r < n`.
* `Papers.arxiv_1807_00626.card_powersetCard_filter_card_inter_eq`,
  `Papers.arxiv_1807_00626.card_powersetCard_filter_card_inter_eq_zero`,
  `Papers.arxiv_1807_00626.card_powersetCard_filter_card_inter_eq_hypergeometric`:
  combinatorial counting bridge between `Finset.powersetCard` intersection slices and
  `TauCeti.Probability.hypergeometricMeasure`.
* `Papers.arxiv_1807_00626.exists_subset_card_floor_vertexBoundary_subsetHypercubeGraph_le`:
  sharpness of local expansion in `subsetHypercubeGraph n`.
* `Papers.arxiv_1807_00626.exists_subset_card_floor_vertexBoundary_hammingBallGraph_le`:
  sharpness of the Hamming-ball vertex isoperimetric inequality in `hammingBallGraph n R`.

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

- Proposition 9 (lines 712–725): `hypergeometricMeasure_half_singleton_le` and
  `hypergeometricMeasure_half_singleton_bound` (with the explicit interior domain guard
  `0 < r < n` keeping the denominator `r * (n - r)` nonzero).
- Section 4 counting bridge (lines 741, 780–783):
  `card_powersetCard_filter_card_inter_eq`,
  `card_powersetCard_filter_card_inter_eq_zero`, and
  `card_powersetCard_filter_card_inter_eq_hypergeometric`.
- Proposition 5 (lines 160–165, proof lines 759–792):
  `exists_subset_card_floor_vertexBoundary_subsetHypercubeGraph_le`.
- Proposition 2 (lines 91–96, proof lines 729–757):
  `exists_subset_card_floor_vertexBoundary_hammingBallGraph_le`.
-/

public section

namespace Papers.arxiv_1807_00626

/-! ### 1. Hypergeometric middle-layer concentration -/

section HypergeometricMiddle

open TauCeti.Probability

/-- Explicit hypergeometric middle-layer concentration bound (Proposition 9): on the interior
domain `0 < r < n` where `r * (n - r) > 0`, every singleton mass of
`hypergeometricMeasure n (n / 2) r` is at most `√3 * √(n / (r * (n - r)))`. -/
theorem hypergeometricMeasure_half_singleton_le {n r k : ℕ} (hr : 0 < r) (hrn : r < n) :
    (hypergeometricMeasure n (n / 2) r).real {k} ≤
      Real.sqrt 3 * Real.sqrt ((n : ℝ) / ((r : ℝ) * (n - r : ℕ))) := by
  rw [hypergeometricMeasure_comm, hypergeometricMeasure_real_singleton hrn.le k]
  split_ifs with hk
  · have hn2 : 2 ≤ n := by omega
    have hbound := choose_mul_choose_div_choose_half_le (k := k) hn2 hr hrn
    have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn.le
    have hsq : Real.sqrt (3 * (n : ℝ) / ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) =
        Real.sqrt 3 * Real.sqrt ((n : ℝ) / ((r : ℝ) * (n - r : ℕ))) := by
      rw [hsub, mul_div_assoc, Real.sqrt_mul (by norm_num)]
    exact hbound.trans_eq hsq
  · positivity

/-- Existential asymptotic form of the hypergeometric middle-layer bound (Proposition 9) on the
interior domain `0 < r < n`. -/
theorem hypergeometricMeasure_half_singleton_bound :
    ∃ C > 0, ∀ {n r k : ℕ}, 0 < r → r < n →
      (hypergeometricMeasure n (n / 2) r).real {k} ≤
        C * Real.sqrt ((n : ℝ) / ((r : ℝ) * (n - r : ℕ))) :=
  ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num),
    fun hr hrn ↦ hypergeometricMeasure_half_singleton_le hr hrn⟩

end HypergeometricMiddle

/-! ### 2. Combinatorial counting bridge and shared slicing helpers -/

section LocalExpansionSharpness

open Finset

/-- Exact cardinality of the intersection slice `{X ∈ powersetCard r univ | #(X ∩ Y) = k}` for
`k ≤ r` and any `Y : Finset (Fin n)`. -/
theorem card_powersetCard_filter_card_inter_eq {n r k : ℕ} (Y : Finset (Fin n)) (hkr : k ≤ r) :
    #((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ #(X ∩ Y) = k) =
      (#Y).choose k * (n - #Y).choose (r - k) := by
  have huniv_sdiff : #(univ \ Y) = n - #Y := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ, Fintype.card_fin]
  rw [← card_powersetCard, ← huniv_sdiff, ← card_powersetCard, ← card_product]
  refine card_bij (fun X _ ↦ (X ∩ Y, X \ Y)) ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hX
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hX.2⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ X) Subset.rfl, ?_⟩⟩
    dsimp only
    have hsplit := card_inter_add_card_sdiff X Y
    omega
  · intro X₁ _ X₂ _ heq
    have h1 : X₁ ∩ Y = X₂ ∩ Y := congrArg Prod.fst heq
    have h2 : X₁ \ Y = X₂ \ Y := congrArg Prod.snd heq
    ext x
    have h1' : x ∈ X₁ ∩ Y ↔ x ∈ X₂ ∩ Y := by rw [h1]
    have h2' : x ∈ X₁ \ Y ↔ x ∈ X₂ \ Y := by rw [h2]
    simp only [mem_inter, mem_sdiff] at h1' h2'
    tauto
  · rintro ⟨A, B⟩ hAB
    simp only [mem_product, mem_powersetCard] at hAB
    rcases hAB with ⟨⟨hAY, hAk⟩, ⟨hBY, hBrk⟩⟩
    have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono hAY hBY
    have hdisj_YB : Disjoint Y B := disjoint_sdiff_self_right.mono_right hBY
    have hAB_inter : (A ∪ B) ∩ Y = A := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hAY,
        disjoint_iff_inter_eq_empty.mp hdisj_YB.symm, union_empty]
    have hAB_sdiff : (A ∪ B) \ Y = B := by
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hAY, empty_union,
        Finset.sdiff_eq_self_iff_disjoint.mpr hdisj_YB.symm]
    refine ⟨A ∪ B, ?_, Prod.ext hAB_inter hAB_sdiff⟩
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [card_union_of_disjoint hdisj, hAB_inter]
    omega

/-- When `r < k`, the intersection slice `{X ∈ powersetCard r univ | #(X ∩ Y) = k}` is empty. -/
theorem card_powersetCard_filter_card_inter_eq_zero {n r k : ℕ} (Y : Finset (Fin n))
    (hrk : r < k) :
    #((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ #(X ∩ Y) = k) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro X hX hcard
  have hXr : #X = r := (mem_powersetCard_univ.mp hX)
  have hle : #(X ∩ Y) ≤ #X := card_le_card inter_subset_left
  omega

/-- Real-valued bridge expressing `#((powersetCard r univ).filter fun X ↦ #(X ∩ Y) = k)` in terms
of `TauCeti.Probability.hypergeometricMeasure n (n / 2) r` whenever `#Y = n / 2` and `r ≤ n`. -/
theorem card_powersetCard_filter_card_inter_eq_hypergeometric {n r k : ℕ}
    {Y : Finset (Fin n)} (hY : #Y = n / 2) (hr : r ≤ n) :
    (#((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ #(X ∩ Y) = k) : ℝ) =
      (TauCeti.Probability.hypergeometricMeasure n (n / 2) r).real {k} * (n.choose r : ℝ) := by
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (Nat.div_le_self n 2)]
  by_cases hkr : k ≤ r
  · simp only [hkr, ↓reduceIte]
    rw [card_powersetCard_filter_card_inter_eq Y hkr, hY]
    have hchoose_ne : (n.choose r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hr)
    push_cast
    rw [div_mul_cancel₀ _ hchoose_ne]
  · have hrk : r < k := lt_of_not_ge hkr
    simp only [hkr, ↓reduceIte, zero_mul]
    rw [card_powersetCard_filter_card_inter_eq_zero Y hrk]
    simp

private lemma card_filter_val_lt_div_two (n : ℕ) :
    #((univ : Finset (Fin n)).filter fun i : Fin n ↦ i.1 < n / 2) = n / 2 := by
  trans #(univ : Finset (Fin (n / 2)))
  · symm
    refine card_bij (fun (j : Fin (n / 2)) _ ↦ Fin.castLE (Nat.div_le_self n 2) j) ?_ ?_ ?_
    · intro j _
      simp [j.isLt]
    · intro j₁ _ j₂ _ h
      exact Fin.castLE_injective _ h
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, mem_univ _, Fin.ext rfl⟩
  · simp

private lemma exists_subset_filter_le_sandwiched {α : Type*} (𝒮 : Finset α)
    (f : α → ℤ) {a b : ℤ} (hab : a ≤ b) (ha : ∀ X ∈ 𝒮, a < f X) (hb : ∀ X ∈ 𝒮, f X ≤ b)
    {m : ℕ} (hm : m ≤ #𝒮) :
    ∃ (k : ℤ) (ℳ : Finset α),
      ℳ ⊆ 𝒮 ∧ #ℳ = m ∧ (𝒮.filter fun X ↦ f X ≤ k - 1) ⊆ ℳ ∧ ℳ ⊆ 𝒮.filter fun X ↦ f X ≤ k := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  let P : ℕ → Prop := fun t ↦ m ≤ #(𝒮.filter fun X ↦ f X ≤ a + (t : ℤ))
  have hPN : P N := by
    have hsub : 𝒮.filter (fun X ↦ f X ≤ a + (N : ℤ)) = 𝒮 := by
      ext X
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hX
      have hXb := hb X hX
      omega
    dsimp only [P]
    rwa [hsub]
  have hex : ∃ t, P t := ⟨N, hPN⟩
  let t₀ := Nat.find hex
  let k : ℤ := a + (t₀ : ℤ)
  let L : Finset α := 𝒮.filter fun X ↦ f X ≤ k - 1
  let U : Finset α := 𝒮.filter fun X ↦ f X ≤ k
  have hLU : L ⊆ U := fun _ hX ↦ by
    simp only [L, U, mem_filter] at hX ⊢
    exact ⟨hX.1, by omega⟩
  have hm_le_U : m ≤ #U := Nat.find_spec hex
  have hL_le : #L ≤ m := by
    by_cases ht0 : t₀ = 0
    · have hL_empty : L = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro X hX
        simp only [L, mem_filter] at hX
        have hXa := ha X hX.1
        have hk0 : k = a := by simp [k, ht0]
        omega
      rw [hL_empty, card_empty]
      exact Nat.zero_le m
    · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.zero_lt_one)
      have hL_eq : L = 𝒮.filter fun X ↦ f X ≤ a + ((t₀ - 1 : ℕ) : ℤ) := by
        ext X
        simp only [L, mem_filter]
        have ht1 : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by omega
        rw [ht1, show k - 1 = a + ((t₀ : ℤ) - 1) by omega]
      rw [hL_eq]
      exact Nat.le_of_not_le hprev
  have hm_sub : m - #L ≤ #(U \ L) := by
    rw [card_sdiff_of_subset hLU]
    omega
  obtain ⟨ℳ', hℳ'sub, hℳ'card⟩ := exists_subset_card_eq hm_sub
  refine ⟨k, L ∪ ℳ', (union_subset hLU (hℳ'sub.trans sdiff_subset)).trans (filter_subset _ _),
    ?_, subset_union_left, union_subset hLU (hℳ'sub.trans sdiff_subset)⟩
  have hdisj : Disjoint L ℳ' := disjoint_sdiff_self_right.mono_right hℳ'sub
  rw [card_union_of_disjoint hdisj, hℳ'card]
  omega

private lemma card_powersetCard_filter_card_inter_int_le {n r : ℕ} {Y : Finset (Fin n)}
    (hY : #Y = n / 2) (hr : 0 < r) (hrn : r < n) (z : ℤ) :
    (#((powersetCard r (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z) : ℝ) ≤
      Real.sqrt 3 * Real.sqrt ((n : ℝ) / ((r : ℝ) * (n - r : ℕ))) * (n.choose r : ℝ) := by
  cases z with
  | ofNat k =>
    have hfilt : ((powersetCard r (univ : Finset (Fin n))).filter fun X ↦
        (#(X ∩ Y) : ℤ) = (k : ℤ)) =
        (powersetCard r (univ : Finset (Fin n))).filter fun X ↦ #(X ∩ Y) = k := by
      ext X
      simp
    change (#((powersetCard r (univ : Finset (Fin n))).filter fun X ↦
      (#(X ∩ Y) : ℤ) = (k : ℤ)) : ℝ) ≤ _
    rw [hfilt, card_powersetCard_filter_card_inter_eq_hypergeometric hY hrn.le]
    exact mul_le_mul_of_nonneg_right
      (hypergeometricMeasure_half_singleton_le hr hrn) (Nat.cast_nonneg _)
  | negSucc j =>
    have hempty : ((powersetCard r (univ : Finset (Fin n))).filter fun X ↦
        (#(X ∩ Y) : ℤ) = Int.negSucc j) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro X hX
      simp only [mem_filter] at hX
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

private lemma sqrt_div_mul_sub_le {n t : ℕ} {c : ℝ} (hc : 0 < c) (hn : 1 ≤ n)
    (ht : c * (n : ℝ) ≤ (t : ℝ)) (hnt : c * (n : ℝ) ≤ ((n - t : ℕ) : ℝ)) :
    Real.sqrt ((n : ℝ) / ((t : ℝ) * ((n - t : ℕ) : ℝ))) ≤ (1 / c) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hprod_pos : 0 < (c * (n : ℝ)) * (c * (n : ℝ)) := by positivity
  have hprod_le : (c * (n : ℝ)) * (c * (n : ℝ)) ≤ (t : ℝ) * ((n - t : ℕ) : ℝ) :=
    mul_le_mul ht hnt (by positivity) (Nat.cast_nonneg _)
  have hdiv_le : (n : ℝ) / ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ (1 / c) ^ 2 / (n : ℝ) := by
    have heq : (n : ℝ) / ((c * (n : ℝ)) * (c * (n : ℝ))) = (1 / c) ^ 2 / (n : ℝ) := by
      field_simp
    exact (div_le_div_of_nonneg_left hn_pos.le hprod_pos hprod_le).trans_eq heq
  have hsqrt_eq : Real.sqrt ((1 / c) ^ 2 / (n : ℝ)) = (1 / c) / Real.sqrt n := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact (Real.sqrt_le_sqrt hdiv_le).trans_eq hsqrt_eq

private lemma card_inter_insert_le {n : ℕ} {Y X Z : Finset (Fin n)}
    (hadj : (subsetHypercubeGraph n).Adj Z X) (hcard : #X = #Z + 1) :
    #(X ∩ Y) ≤ #(Z ∩ Y) + 1 := by
  rw [subsetHypercubeGraph_adj_iff] at hadj
  rcases hadj with ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩
  · have hsub : insert x Z ∩ Y ⊆ insert x (Z ∩ Y) := by
      intro y hy
      simp only [mem_inter, mem_insert] at hy ⊢
      rcases hy with ⟨rfl | hyZ, hyY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyZ, hyY⟩
    exact (card_le_card hsub).trans (card_insert_le x (Z ∩ Y))
  · have hZ := card_erase_add_one hx
    omega

private lemma card_inter_erase_le {n : ℕ} {Y X Z : Finset (Fin n)}
    (hadj : (subsetHypercubeGraph n).Adj Z X) (hcard : #Z = #X + 1) :
    #(X ∩ Y) ≤ #(Z ∩ Y) := by
  rw [subsetHypercubeGraph_adj_iff] at hadj
  rcases hadj with ⟨x, hx, rfl⟩ | ⟨_, _, rfl⟩
  · have hX := card_insert_of_notMem hx
    omega
  · exact card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)

/-! ### 3. Sharpness of local expansion in hypercubes (Proposition 5) -/

private lemma le_inv_mul_of_mul_eq_mul_of_le {a b c d n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n)
    (heq : a * c = b * d) (hc : ε * (n : ℝ) ≤ (c : ℝ)) (hd : (d : ℝ) ≤ (n : ℝ)) :
    (a : ℝ) ≤ (1 / ε) * (b : ℝ) := by
  have hreal : (a : ℝ) * (c : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast heq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (a : ℝ) * (ε * (n : ℝ)) ≤ (b : ℝ) * (n : ℝ) := by
    calc
      (a : ℝ) * (ε * (n : ℝ)) ≤ (a : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = (b : ℝ) * (d : ℝ) := hreal
      _ ≤ (b : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  have h2 : (a : ℝ) * ε ≤ (b : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hn_pos
    linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
  exact h2

private lemma localExpansion_upperShadow_le {n r s m : ℕ} {ε : ℝ} {k : ℤ}
    {Y : Finset (Fin n)} {𝒞 : Finset (Finset (Fin n))} (hε : 0 < ε) (hn_eq : n = r + s)
    (hrε : ε * n ≤ r) (hsε : ε * n ≤ s) (hεn : 2 ≤ ε * n) (hY : #Y = n / 2)
    (h𝒞𝒮 : 𝒞 ⊆ powersetCard r (univ : Finset (Fin n))) (h𝒞m : #𝒞 = m)
    (hL𝒞 : (powersetCard r (univ : Finset (Fin n))).filter
      (fun X ↦ (#(X ∩ Y) : ℤ) - ((r / 2 : ℕ) : ℤ) ≤ k - 1) ⊆ 𝒞)
    (h𝒞U : 𝒞 ⊆ (powersetCard r (univ : Finset (Fin n))).filter
      (fun X ↦ (#(X ∩ Y) : ℤ) - ((r / 2 : ℕ) : ℤ) ≤ k)) :
    (#(cubeUpperShadow n r 𝒞) : ℝ) ≤
      ((s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) +
        (4 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by
  have hs2 : 2 ≤ s := by exact_mod_cast hεn.trans hsε
  have hn1 : 1 ≤ n := by omega
  let z₀ : ℤ := ((r / 2 : ℕ) : ℤ) + k
  let 𝒞p : Finset (Finset (Fin n)) :=
    (powersetCard (r + 1) univ).filter fun X ↦ (#(X ∩ Y) : ℤ) ≤ z₀ - 1
  have hlower_sub : cubeLowerShadow n (r + 1) 𝒞p ⊆ 𝒞 := by
    intro Z hZ
    rw [mem_cubeLowerShadow] at hZ
    rcases hZ with ⟨⟨X, hXp, hXZ⟩, _, hZr⟩
    have hXr : #X = r + 1 := mem_powersetCard_univ.mp (filter_subset _ _ hXp)
    have hZr' : #Z = r := by omega
    have hle : #(Z ∩ Y) ≤ #(X ∩ Y) :=
      card_inter_erase_le (subsetHypercubeGraph_adj.mpr hXZ) (by omega)
    have hXp_bound : (#(X ∩ Y) : ℤ) ≤ z₀ - 1 := (mem_filter.mp hXp).2
    exact hL𝒞 (mem_filter.mpr ⟨mem_powersetCard_univ.mpr hZr', by dsimp only [z₀] at *; omega⟩)
  have hCp_card : (#𝒞p : ℝ) ≤ ((s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) := by
    have hlym := (normalized_matching_hypercube (show n = (r + 1) + (s - 1) by omega)
      (filter_subset _ _ : 𝒞p ⊆ powersetCard (r + 1) univ)).1
    have hcard_le_r : (#(cubeLowerShadow n (r + 1) 𝒞p) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast h𝒞m ▸ card_le_card hlower_sub
    have hs_eq : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s)]
      ring
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    rw [Nat.cast_add, Nat.cast_one, hs_eq] at hlym
    have h1 : (((r : ℝ) + 1) / (s : ℝ)) * (#𝒞p : ℝ) ≤ (m : ℝ) := hlym.trans hcard_le_r
    rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm ((#𝒞p : ℝ)) ((r : ℝ) + 1)]
    linarith
  let F1 := (powersetCard (r + 1) (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z₀
  let F2 :=
    (powersetCard (r + 1) (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z₀ + 1
  have hup_sdiff : cubeUpperShadow n r 𝒞 \ 𝒞p ⊆ F1 ∪ F2 := by
    intro X hX
    simp only [mem_sdiff, mem_cubeUpperShadow, 𝒞p, mem_filter, mem_powersetCard_univ,
      not_and, not_le] at hX
    rcases hX with ⟨⟨⟨Z, hZ𝒞, hZX⟩, _, hXr⟩, hnot⟩
    have hZr : #Z = r := mem_powersetCard_univ.mp (h𝒞𝒮 hZ𝒞)
    have hle : #(X ∩ Y) ≤ #(Z ∩ Y) + 1 :=
      card_inter_insert_le (subsetHypercubeGraph_adj.mpr hZX) (by omega)
    have hZ_bound : (#(Z ∩ Y) : ℤ) ≤ z₀ := by
      have hZU := (mem_filter.mp (h𝒞U hZ𝒞)).2
      dsimp only [z₀]
      omega
    have hX_lb : z₀ ≤ (#(X ∩ Y) : ℤ) := by
      have := hnot hXr
      omega
    have hcases : (#(X ∩ Y) : ℤ) = z₀ ∨ (#(X ∩ Y) : ℤ) = z₀ + 1 := by omega
    simp only [mem_union, F1, F2, mem_filter, mem_powersetCard_univ]
    rcases hcases with h | h
    · exact Or.inl ⟨hXr, h⟩
    · exact Or.inr ⟨hXr, h⟩
  have hsqrt_p :
      Real.sqrt ((n : ℝ) / (((r + 1 : ℕ) : ℝ) * ((n - (r + 1) : ℕ) : ℝ))) ≤
        (2 / ε) / Real.sqrt n := by
    have h1 : (ε / 2) * (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      have : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
      linarith [mul_nonneg hε.le (Nat.cast_nonneg n)]
    have h2 : (ε / 2) * (n : ℝ) ≤ ((n - (r + 1) : ℕ) : ℝ) := by
      have hsubR : (s : ℝ) ≤ 2 * ((n - (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s ≤ 2 * (n - (r + 1)))
      linarith
    simpa only [one_div_div] using sqrt_div_mul_sub_le (div_pos hε zero_lt_two) hn1 h1 h2
  have hchoose_p : (n.choose (r + 1) : ℝ) ≤ (1 / ε) * (n.choose r : ℝ) :=
    le_inv_mul_of_mul_eq_mul_of_le hε hn1
      (by rw [Nat.choose_succ_right_eq, show n - r = s by omega])
      (by push_cast; linarith) (by exact_mod_cast (by omega : s ≤ n))
  have hFz : ∀ z : ℤ,
      (#((powersetCard (r + 1) (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z) : ℝ) ≤
        (2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := fun z ↦ by
    have hhg := card_powersetCard_filter_card_inter_int_le hY (Nat.succ_pos r)
      (by omega : r + 1 < n) z
    have hmul1 : Real.sqrt 3 * Real.sqrt ((n : ℝ) / (((r + 1 : ℕ) : ℝ) * ((n - (r + 1) : ℕ) : ℝ))) ≤
        Real.sqrt 3 * ((2 / ε) / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hsqrt_p (Real.sqrt_nonneg _)
    calc
      _ ≤ Real.sqrt 3 * Real.sqrt ((n : ℝ) / (((r + 1 : ℕ) : ℝ) * ((n - (r + 1) : ℕ) : ℝ))) *
            (n.choose (r + 1) : ℝ) := hhg
      _ ≤ (Real.sqrt 3 * ((2 / ε) / Real.sqrt n)) * ((1 / ε) * (n.choose r : ℝ)) :=
          mul_le_mul hmul1 hchoose_p (Nat.cast_nonneg _) (by positivity)
      _ = (2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by ring
  have hnat : #(cubeUpperShadow n r 𝒞) ≤ #𝒞p + (#F1 + #F2) :=
    (card_le_card_sdiff_add_card).trans
      (Nat.add_le_add_right ((card_le_card hup_sdiff).trans (card_union_le _ _)) _ |>.trans_eq
        (Nat.add_comm _ _))
  have hreal : (#(cubeUpperShadow n r 𝒞) : ℝ) ≤ (#𝒞p : ℝ) + ((#F1 : ℝ) + (#F2 : ℝ)) := by
    exact_mod_cast hnat
  calc
    (#(cubeUpperShadow n r 𝒞) : ℝ) ≤ (#𝒞p : ℝ) + ((#F1 : ℝ) + (#F2 : ℝ)) := hreal
    _ ≤ ((s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) +
        ((2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) +
          (2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ)) :=
        add_le_add hCp_card (add_le_add (hFz z₀) (hFz (z₀ + 1)))
    _ = ((s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) +
        (4 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by ring

private lemma localExpansion_lowerShadow_le {n r s m : ℕ} {ε : ℝ} {k : ℤ}
    {Y : Finset (Fin n)} {𝒞 : Finset (Finset (Fin n))} (hε : 0 < ε) (hn_eq : n = r + s)
    (hrε : ε * n ≤ r) (hsε : ε * n ≤ s) (hεn : 2 ≤ ε * n) (hY : #Y = n / 2)
    (h𝒞𝒮 : 𝒞 ⊆ powersetCard r (univ : Finset (Fin n))) (h𝒞m : #𝒞 = m)
    (hL𝒞 : (powersetCard r (univ : Finset (Fin n))).filter
      (fun X ↦ (#(X ∩ Y) : ℤ) - ((r / 2 : ℕ) : ℤ) ≤ k - 1) ⊆ 𝒞)
    (h𝒞U : 𝒞 ⊆ (powersetCard r (univ : Finset (Fin n))).filter
      (fun X ↦ (#(X ∩ Y) : ℤ) - ((r / 2 : ℕ) : ℤ) ≤ k)) :
    (#(cubeLowerShadow n r 𝒞) : ℝ) ≤
      ((r : ℝ) / ((s : ℝ) + 1)) * (m : ℝ) +
        (4 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by
  have hr2 : 2 ≤ r := by exact_mod_cast hεn.trans hrε
  have hs2 : 2 ≤ s := by exact_mod_cast hεn.trans hsε
  have hn1 : 1 ≤ n := by omega
  let z₀ : ℤ := ((r / 2 : ℕ) : ℤ) + k
  let 𝒞m : Finset (Finset (Fin n)) :=
    (powersetCard (r - 1) univ).filter fun X ↦ (#(X ∩ Y) : ℤ) ≤ z₀ - 2
  have hupper_sub : cubeUpperShadow n (r - 1) 𝒞m ⊆ 𝒞 := by
    intro Z hZ
    rw [mem_cubeUpperShadow] at hZ
    rcases hZ with ⟨⟨X, hXm, hXZ⟩, _, hZr⟩
    have hXr : #X = r - 1 := mem_powersetCard_univ.mp (filter_subset _ _ hXm)
    have hZr' : #Z = r := by omega
    have hle : #(Z ∩ Y) ≤ #(X ∩ Y) + 1 :=
      card_inter_insert_le (subsetHypercubeGraph_adj.mpr hXZ) (by omega)
    have hXm_bound : (#(X ∩ Y) : ℤ) ≤ z₀ - 2 := (mem_filter.mp hXm).2
    exact hL𝒞 (mem_filter.mpr ⟨mem_powersetCard_univ.mpr hZr', by dsimp only [z₀] at *; omega⟩)
  have hCm_card : (#𝒞m : ℝ) ≤ ((r : ℝ) / ((s : ℝ) + 1)) * (m : ℝ) := by
    have hlym := (normalized_matching_hypercube (show n = (r - 1) + (s + 1) by omega)
      (filter_subset _ _ : 𝒞m ⊆ powersetCard (r - 1) univ)).2
    have hcard_le_r : (#(cubeUpperShadow n (r - 1) 𝒞m) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast h𝒞m ▸ card_le_card hupper_sub
    have hr_eq : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      ring
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, hr_eq] at hlym
    have h1 : (((s : ℝ) + 1) / (r : ℝ)) * (#𝒞m : ℝ) ≤ (m : ℝ) := hlym.trans hcard_le_r
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos, mul_comm ((#𝒞m : ℝ)) ((s : ℝ) + 1)]
    linarith
  let F1 :=
    (powersetCard (r - 1) (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z₀ - 1
  let F2 := (powersetCard (r - 1) (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z₀
  have hlo_sdiff : cubeLowerShadow n r 𝒞 \ 𝒞m ⊆ F1 ∪ F2 := by
    intro X hX
    simp only [mem_sdiff, mem_cubeLowerShadow, 𝒞m, mem_filter, mem_powersetCard_univ,
      not_and, not_le] at hX
    rcases hX with ⟨⟨⟨Z, hZ𝒞, hZX⟩, _, hXr⟩, hnot⟩
    have hXr' : #X = r - 1 := by omega
    have hZr : #Z = r := mem_powersetCard_univ.mp (h𝒞𝒮 hZ𝒞)
    have hle : #(X ∩ Y) ≤ #(Z ∩ Y) :=
      card_inter_erase_le (subsetHypercubeGraph_adj.mpr hZX) (by omega)
    have hZ_bound : (#(Z ∩ Y) : ℤ) ≤ z₀ := by
      have hZU := (mem_filter.mp (h𝒞U hZ𝒞)).2
      dsimp only [z₀]
      omega
    have hX_lb : z₀ - 1 ≤ (#(X ∩ Y) : ℤ) := by
      have := hnot hXr'
      omega
    have hcases : (#(X ∩ Y) : ℤ) = z₀ - 1 ∨ (#(X ∩ Y) : ℤ) = z₀ := by omega
    simp only [mem_union, F1, F2, mem_filter, mem_powersetCard_univ]
    rcases hcases with h | h
    · exact Or.inl ⟨hXr', h⟩
    · exact Or.inr ⟨hXr', h⟩
  have hsqrt_m :
      Real.sqrt ((n : ℝ) / (((r - 1 : ℕ) : ℝ) * ((n - (r - 1) : ℕ) : ℝ))) ≤
        (2 / ε) / Real.sqrt n := by
    have h1 : (ε / 2) * (n : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      have hsubR : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r ≤ 2 * (r - 1))
      linarith
    have h2 : (ε / 2) * (n : ℝ) ≤ ((n - (r - 1) : ℕ) : ℝ) := by
      have hsubR : (s : ℝ) ≤ ((n - (r - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s ≤ n - (r - 1))
      linarith [mul_nonneg hε.le (Nat.cast_nonneg n)]
    simpa only [one_div_div] using sqrt_div_mul_sub_le (div_pos hε zero_lt_two) hn1 h1 h2
  have hchoose_m : (n.choose (r - 1) : ℝ) ≤ (1 / ε) * (n.choose r : ℝ) :=
    le_inv_mul_of_mul_eq_mul_of_le hε hn1
      (by
        have h := Nat.choose_succ_right_eq n (r - 1)
        rw [show r - 1 + 1 = r by omega, show n - (r - 1) = s + 1 by omega] at h
        exact h.symm)
      (by push_cast; linarith) (by exact_mod_cast (by omega : r ≤ n))
  have hFz : ∀ z : ℤ,
      (#((powersetCard (r - 1) (univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z) : ℝ) ≤
        (2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := fun z ↦ by
    have hhg := card_powersetCard_filter_card_inter_int_le hY (by omega : 0 < r - 1)
      (by omega : r - 1 < n) z
    have hmul1 : Real.sqrt 3 * Real.sqrt ((n : ℝ) / (((r - 1 : ℕ) : ℝ) * ((n - (r - 1) : ℕ) : ℝ))) ≤
        Real.sqrt 3 * ((2 / ε) / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hsqrt_m (Real.sqrt_nonneg _)
    calc
      _ ≤ Real.sqrt 3 * Real.sqrt ((n : ℝ) / (((r - 1 : ℕ) : ℝ) * ((n - (r - 1) : ℕ) : ℝ))) *
            (n.choose (r - 1) : ℝ) := hhg
      _ ≤ (Real.sqrt 3 * ((2 / ε) / Real.sqrt n)) * ((1 / ε) * (n.choose r : ℝ)) :=
          mul_le_mul hmul1 hchoose_m (Nat.cast_nonneg _) (by positivity)
      _ = (2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by ring
  have hnat : #(cubeLowerShadow n r 𝒞) ≤ #𝒞m + (#F1 + #F2) :=
    (card_le_card_sdiff_add_card).trans
      (Nat.add_le_add_right ((card_le_card hlo_sdiff).trans (card_union_le _ _)) _ |>.trans_eq
        (Nat.add_comm _ _))
  have hreal : (#(cubeLowerShadow n r 𝒞) : ℝ) ≤ (#𝒞m : ℝ) + ((#F1 : ℝ) + (#F2 : ℝ)) := by
    exact_mod_cast hnat
  calc
    (#(cubeLowerShadow n r 𝒞) : ℝ) ≤ (#𝒞m : ℝ) + ((#F1 : ℝ) + (#F2 : ℝ)) := hreal
    _ ≤ ((r : ℝ) / ((s : ℝ) + 1)) * (m : ℝ) +
        ((2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) +
          (2 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ)) :=
        add_le_add hCm_card (add_le_add (hFz (z₀ - 1)) (hFz z₀))
    _ = ((r : ℝ) / ((s : ℝ) + 1)) * (m : ℝ) +
        (4 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by ring

private lemma localExpansion_large_n_bound {n r s : ℕ} {ε : ℝ} (hε : 0 < ε) (hn_eq : n = r + s)
    (hrε : ε * n ≤ r) (hsε : ε * n ≤ s) (hεn : 2 ≤ ε * n)
    {m : ℕ} (hm_lt : m < n.choose r) :
    ∃ 𝒞 ⊆ powersetCard r (univ : Finset (Fin n)),
      #𝒞 = m ∧
      (((subsetHypercubeGraph n).extBoundarySet (𝒞 : Set (Finset (Fin n)))).ncard : ℝ) ≤
        ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) +
          (8 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by
  let Y : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < n / 2
  have hY : #Y = n / 2 := card_filter_val_lt_div_two n
  let 𝒮 := powersetCard r (univ : Finset (Fin n))
  let f : Finset (Fin n) → ℤ := fun X ↦ (#(X ∩ Y) : ℤ) - ((r / 2 : ℕ) : ℤ)
  have ha : ∀ X ∈ 𝒮, -(r : ℤ) - 1 < f X := fun X _ ↦ by
    dsimp only [f]
    have hX : 0 ≤ (#(X ∩ Y) : ℤ) := Int.natCast_nonneg _
    have hr_div : (r / 2 : ℕ) ≤ r := Nat.div_le_self r 2
    omega
  have hb : ∀ X ∈ 𝒮, f X ≤ (r : ℤ) := fun X hX ↦ by
    dsimp only [f]
    have hXr : #X = r := mem_powersetCard_univ.mp hX
    have hle : #(X ∩ Y) ≤ r := hXr ▸ card_le_card inter_subset_left
    omega
  have hm_le_𝒮 : m ≤ #𝒮 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact hm_lt.le
  obtain ⟨k, 𝒞, h𝒞𝒮, h𝒞m, hL𝒞, h𝒞U⟩ :=
    exists_subset_filter_le_sandwiched 𝒮 f (by omega : -(r : ℤ) - 1 ≤ (r : ℤ)) ha hb hm_le_𝒮
  have hup_card :=
    localExpansion_upperShadow_le hε hn_eq hrε hsε hεn hY h𝒞𝒮 h𝒞m hL𝒞 h𝒞U
  have hlo_card :=
    localExpansion_lowerShadow_le hε hn_eq hrε hsε hεn hY h𝒞𝒮 h𝒞m hL𝒞 h𝒞U
  refine ⟨𝒞, h𝒞𝒮, h𝒞m, ?_⟩
  rw [ncard_extBoundarySet_subsetHypercubeGraph_eq_add h𝒞𝒮, Nat.cast_add]
  calc
    (#(cubeLowerShadow n r 𝒞) : ℝ) + (#(cubeUpperShadow n r 𝒞) : ℝ)
      ≤ (((r : ℝ) / ((s : ℝ) + 1)) * (m : ℝ) +
          (4 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ)) +
        (((s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) +
          (4 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ)) :=
        add_le_add hlo_card hup_card
    _ = ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (m : ℝ) +
        (8 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) := by ring

private lemma vertexBoundary_powersetCard_ncard_le {n r s : ℕ} (hn_eq : n = r + s) :
    (((subsetHypercubeGraph n).extBoundarySet
        (powersetCard r (univ : Finset (Fin n)) : Set (Finset (Fin n)))).ncard : ℝ) ≤
      ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (n.choose r : ℝ) := by
  have hsub : powersetCard r (univ : Finset (Fin n)) ⊆ powersetCard r univ := Subset.rfl
  rw [ncard_extBoundarySet_subsetHypercubeGraph_eq_add hsub, Nat.cast_add]
  have hlo : (#(cubeLowerShadow n r (powersetCard r univ)) : ℝ) ≤
      ((r : ℝ) / ((s : ℝ) + 1)) * (n.choose r : ℝ) := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [cubeLowerShadow_zero, card_empty, Nat.cast_zero, zero_div, zero_mul, le_refl]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hsub_lo : cubeLowerShadow n r (powersetCard r univ) ⊆ powersetCard (r - 1) univ := by
        intro Y hY
        have hY' := mem_coe.mpr hY
        rw [cubeLowerShadow_eq_inter_powersetCard hr1] at hY'
        exact mem_coe.mp hY'.2
      have hcard_lo : #(cubeLowerShadow n r (powersetCard r univ)) ≤ n.choose (r - 1) := by
        simpa only [card_powersetCard, card_univ, Fintype.card_fin] using card_le_card hsub_lo
      have hnat : n.choose (r - 1) * (s + 1) = n.choose r * r := by
        have h := Nat.choose_succ_right_eq n (r - 1)
        rw [show r - 1 + 1 = r by omega, show n - (r - 1) = s + 1 by omega] at h
        exact h.symm
      have hreal : (n.choose (r - 1) : ℝ) * ((s : ℝ) + 1) = (n.choose r : ℝ) * (r : ℝ) := by
        exact_mod_cast hnat
      have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have hchoose_eq :
          (n.choose (r - 1) : ℝ) = ((r : ℝ) / ((s : ℝ) + 1)) * (n.choose r : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hs1_pos.ne', mul_comm ((r : ℝ)) ((n.choose r : ℝ)),
          hreal]
      exact (Nat.cast_le.mpr hcard_lo).trans_eq hchoose_eq
  have hup : (#(cubeUpperShadow n r (powersetCard r univ)) : ℝ) ≤
      ((s : ℝ) / ((r : ℝ) + 1)) * (n.choose r : ℝ) := by
    have hsub_up : cubeUpperShadow n r (powersetCard r univ) ⊆ powersetCard (r + 1) univ := by
      intro Y hY
      have hY' := mem_coe.mpr hY
      rw [cubeUpperShadow_eq_inter_powersetCard] at hY'
      exact mem_coe.mp hY'.2
    have hcard_up : #(cubeUpperShadow n r (powersetCard r univ)) ≤ n.choose (r + 1) := by
      simpa only [card_powersetCard, card_univ, Fintype.card_fin] using card_le_card hsub_up
    have hnat : n.choose (r + 1) * (r + 1) = n.choose r * s := by
      rw [Nat.choose_succ_right_eq, show n - r = s by omega]
    have hreal : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) = (n.choose r : ℝ) * (s : ℝ) := by
      exact_mod_cast hnat
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hchoose_eq :
        (n.choose (r + 1) : ℝ) = ((s : ℝ) / ((r : ℝ) + 1)) * (n.choose r : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hr1_pos.ne', mul_comm ((s : ℝ)) ((n.choose r : ℝ)),
        hreal]
    exact (Nat.cast_le.mpr hcard_up).trans_eq hchoose_eq
  linarith

/-- Sharpness of local expansion in the hypercube `subsetHypercubeGraph n`:
for `0 < ε < 1 / 2`, there exists `C > 0` depending only on `ε` such that for all `n = r + s`
with `r, s ≥ ε * n` and all `α ∈ [0, 1]`, there is `𝒞 ⊆ powersetCard r univ` of cardinality
`⌊α * n.choose r⌋₊` whose vertex boundary in `subsetHypercubeGraph n` has size at most
`(r / (s + 1) + s / (r + 1)) * #𝒞 + (C / √n) * n.choose r`. -/
theorem exists_subset_card_floor_vertexBoundary_subsetHypercubeGraph_le :
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → ∃ C > 0,
      ∀ {n r s : ℕ}, n = r + s → ε * n ≤ r → ε * n ≤ s →
        ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
          ∃ 𝒞 ⊆ powersetCard r (univ : Finset (Fin n)),
            #𝒞 = ⌊α * (n.choose r : ℝ)⌋₊ ∧
            (((subsetHypercubeGraph n).extBoundarySet
                (𝒞 : Set (Finset (Fin n)))).ncard : ℝ) ≤
              ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒞 : ℝ) +
                C / Real.sqrt n * (n.choose r : ℝ) := by
  intro ε hε hε_half
  let N₀ : ℕ := ⌈2 / ε⌉₊
  have hN₀_pos : 0 < N₀ := by
    have h4 : (4 : ℝ) < 2 / ε := (lt_div_iff₀ hε).mpr (by linarith [hε_half])
    have h4_le : (4 : ℝ) ≤ (N₀ : ℝ) := h4.le.trans (Nat.le_ceil _)
    exact_mod_cast (by linarith : (0 : ℝ) < (N₀ : ℝ))
  let C : ℝ := max ((2 : ℝ) ^ N₀ * Real.sqrt N₀) (8 * Real.sqrt 3 / ε ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n r s} hn_eq hrε hsε {α} hα0 hα1 ↦ ?_⟩
  set m : ℕ := ⌊α * (n.choose r : ℝ)⌋₊
  have hm_le : m ≤ n.choose r := by
    refine Nat.floor_le_of_le ?_
    calc
      α * (n.choose r : ℝ) ≤ 1 * (n.choose r : ℝ) :=
        mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg _)
      _ = (n.choose r : ℝ) := one_mul _
  by_cases hm0 : m = 0
  · refine ⟨∅, empty_subset _, by simp [hm0], ?_⟩
    have hempty : (subsetHypercubeGraph n).extBoundarySet
        ((∅ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) = ∅ := by
      ext X
      simp [SimpleGraph.mem_extBoundarySet_iff]
    rw [hempty, Set.ncard_empty, Nat.cast_zero, card_empty, Nat.cast_zero, mul_zero, zero_add]
    positivity
  · by_cases hm_top : m = n.choose r
    · refine ⟨powersetCard r univ, Subset.rfl, by simp [hm_top], ?_⟩
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      have hmain := vertexBoundary_powersetCard_ncard_le hn_eq
      have hC_nonneg : 0 ≤ C / Real.sqrt n * (n.choose r : ℝ) := by positivity
      linarith
    · have hm_lt : m < n.choose r := lt_of_le_of_ne hm_le hm_top
      have hn1 : 1 ≤ n := by
        by_contra hn0
        have hn_zero : n = 0 := by omega
        subst hn_zero
        have hr_zero : r = 0 := by omega
        subst hr_zero
        simp at hm_lt
        omega
      by_cases hn_small : n < N₀
      · have hm_card : m ≤ #(powersetCard r (univ : Finset (Fin n))) := by
          simpa only [card_powersetCard, card_univ, Fintype.card_fin] using hm_le
        obtain ⟨𝒞, h𝒞sub, h𝒞m⟩ := exists_subset_card_eq hm_card
        refine ⟨𝒞, h𝒞sub, h𝒞m, ?_⟩
        have hbd_le : ((subsetHypercubeGraph n).extBoundarySet
            (𝒞 : Set (Finset (Fin n)))).ncard ≤ 2 ^ n := by
          calc
            _ ≤ (Set.univ : Set (Finset (Fin n))).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = 2 ^ n := by
                rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
        have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N₀ := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) hn_small.le
        have hsqrt_le : Real.sqrt n ≤ Real.sqrt N₀ :=
          Real.sqrt_le_sqrt (by exact_mod_cast hn_small.le)
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
        have hchoose_ge : (1 : ℝ) ≤ (n.choose r : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
        have h1 : (2 : ℝ) ^ n ≤ C / Real.sqrt n * (n.choose r : ℝ) := by
          have hC1 : (2 : ℝ) ^ N₀ * Real.sqrt N₀ ≤ C := le_max_left _ _
          calc
            (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N₀ := hpow_le
            _ ≤ ((2 : ℝ) ^ N₀ * Real.sqrt N₀) / Real.sqrt n := by
                rw [le_div_iff₀ hsqrt_pos]
                exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
            _ ≤ C / Real.sqrt n := div_le_div_of_nonneg_right hC1 hsqrt_pos.le
            _ ≤ C / Real.sqrt n * (n.choose r : ℝ) :=
                le_mul_of_one_le_right (by positivity) hchoose_ge
        have hmain_nonneg :
            0 ≤ ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒞 : ℝ) := by
          positivity
        have hbd_real : (((subsetHypercubeGraph n).extBoundarySet
            (𝒞 : Set (Finset (Fin n)))).ncard : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast hbd_le
        linarith
      · have hN₀n : N₀ ≤ n := Nat.le_of_not_lt hn_small
        have hεn : 2 ≤ ε * (n : ℝ) := by
          have hceil : 2 / ε ≤ (N₀ : ℝ) := Nat.le_ceil _
          have hN_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀n
          have hdiv : 2 / ε ≤ (n : ℝ) := hceil.trans hN_le
          rw [mul_comm]
          exact (div_le_iff₀ hε).mp hdiv
        obtain ⟨𝒞, h𝒞sub, h𝒞m, hbound⟩ :=
          localExpansion_large_n_bound hε hn_eq hrε hsε hεn hm_lt
        refine ⟨𝒞, h𝒞sub, h𝒞m, ?_⟩
        rw [h𝒞m]
        have hC2 : 8 * Real.sqrt 3 / ε ^ 2 ≤ C := le_max_right _ _
        have hsqrt_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
        have herr : (8 * Real.sqrt 3 / ε ^ 2) / Real.sqrt n * (n.choose r : ℝ) ≤
            C / Real.sqrt n * (n.choose r : ℝ) := by
          gcongr
        linarith

end LocalExpansionSharpness

/-! ### 4. Sharpness of Hamming-ball vertex isoperimetry (Proposition 2) -/

section HammingBallSharpness

open Finset SimpleGraph

private lemma two_thirds_pow_le_div_sqrt {n R : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n)
    (hεn : ε * (n : ℝ) ≤ (R : ℝ)) :
    (2 / 3 : ℝ) ^ (R - R / 2) ≤ (4 / ε) / Real.sqrt n := by
  let k := R - R / 2
  have hk_nat : R ≤ 2 * k := by omega
  have hk_real : (R : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk_nat
  have hk_lb : (ε / 2) * (n : ℝ) ≤ (k : ℝ) := by linarith
  have hbern : 1 + (k : ℝ) * (1 / 2) ≤ (1 + (1 / 2 : ℝ)) ^ k :=
    one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) k
  have h32 : (1 + (1 / 2 : ℝ)) ^ k = (3 / 2 : ℝ) ^ k := by norm_num
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hpow_lb : (ε / 4) * Real.sqrt n ≤ (3 / 2 : ℝ) ^ k := by
    calc
      (ε / 4) * Real.sqrt n ≤ (ε / 4) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ ≤ (k : ℝ) * (1 / 2) := by linarith
      _ ≤ 1 + (k : ℝ) * (1 / 2) := by linarith
      _ ≤ (3 / 2 : ℝ) ^ k := h32 ▸ hbern
  have hpos : 0 < (ε / 4) * Real.sqrt n := by
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  have hinv := inv_anti₀ hpos hpow_lb
  have h23 : (2 / 3 : ℝ) ^ k = ((3 / 2 : ℝ) ^ k)⁻¹ := by
    rw [← inv_pow]
    norm_num
  have h4ε : ((ε / 4) * Real.sqrt n)⁻¹ = (4 / ε) / Real.sqrt n := by
    field_simp
  exact (h23 ▸ hinv).trans_eq h4ε

private lemma mul_card_le_min_floor {ε α : ℝ} {B m : ℕ} (hε : 0 < ε) (hα₁ : ε < α)
    (hα₂ : α < 1 - ε) (hm_eq : m = ⌊α * (B : ℝ)⌋₊) (hm_pos : 1 ≤ m) :
    (ε / 2) * (B : ℝ) ≤ min (m : ℝ) ((B : ℝ) - (m : ℝ)) := by
  refine le_min ?_ ?_
  · have hm_lt : α * (B : ℝ) < (m : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one _
    have hαB : ε * (B : ℝ) ≤ α * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hα₁.le (Nat.cast_nonneg B)
    by_cases hB : ε * (B : ℝ) ≤ 2
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith
    · linarith
  · have hm_le : (m : ℝ) ≤ α * (B : ℝ) :=
      hm_eq ▸ Nat.floor_le (mul_nonneg (hε.trans hα₁).le (Nat.cast_nonneg B))
    have hmul : α * (B : ℝ) ≤ (1 - ε) * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hα₂.le (Nat.cast_nonneg B)
    have hεB : 0 ≤ ε * (B : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg B)
    linarith

private lemma inter_card_sub_half_adj_le {n : ℕ} {Y X Z : Finset (Fin n)}
    (hadj : (subsetHypercubeGraph n).Adj Z X) :
    (#(X ∩ Y) : ℤ) - ((#X / 2 : ℕ) : ℤ) ≤ (#(Z ∩ Y) : ℤ) - ((#Z / 2 : ℕ) : ℤ) + 1 := by
  rw [subsetHypercubeGraph_adj_iff] at hadj
  rcases hadj with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hX : #(insert x Z) = #Z + 1 := Finset.card_insert_of_notMem hx
    have hXY : #(insert x Z ∩ Y) ≤ #(Z ∩ Y) + 1 :=
      card_inter_insert_le (subsetHypercubeGraph_adj_iff.mpr (Or.inl ⟨x, hx, rfl⟩)) hX
    have hdiv : #Z / 2 ≤ #(insert x Z) / 2 := Nat.div_le_div_right (by omega)
    omega
  · have hZ : #Z = #(Z.erase x) + 1 := (Finset.card_erase_add_one hx).symm
    have hXY : #(Z.erase x ∩ Y) ≤ #(Z ∩ Y) :=
      card_inter_erase_le (subsetHypercubeGraph_adj_iff.mpr (Or.inr ⟨x, hx, rfl⟩)) hZ
    have hdiv : #Z / 2 ≤ #(Z.erase x) / 2 + 1 := by omega
    omega

private lemma isoBall_tail_sum_le {n R : ℕ} {ε : ℝ} (hε : 0 < ε) (hn1 : 1 ≤ n)
    (hεR : ε * (n : ℝ) ≤ (R : ℝ)) (hRn : 2 * R ≤ n) (ℳ : Finset (Finset (Fin n))) :
    ∑ r ∈ Finset.range (R / 2),
      (((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
        (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
          Set (Finset (Fin n)))).ncard : ℝ) ≤
      ((4 / ε) / Real.sqrt n) *
        (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) := by
  let ℬ := Finset.powersetCardLe R (Finset.univ : Finset (Fin n))
  have hle_choose :
      ∑ r ∈ Finset.range (R / 2),
        (((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
            Set (Finset (Fin n)))).ncard : ℝ) ≤
        (#(Finset.powersetCardLe (R / 2) (Finset.univ : Finset (Fin n))) : ℝ) := by
    have hterm : ∀ r ∈ Finset.range (R / 2),
        (((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
            Set (Finset (Fin n)))).ncard : ℝ) ≤ (n.choose r : ℝ) := fun r _ ↦ by
      have hnc : ((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
            Set (Finset (Fin n)))).ncard ≤ n.choose r := by
        calc
          _ ≤ (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
              Set (Finset (Fin n))).ncard :=
            Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
          _ = n.choose r := by
            rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnc
    have hsum1 := Finset.sum_le_sum hterm
    have hsum2 : ∑ r ∈ Finset.range (R / 2), (n.choose r : ℝ) ≤
        ∑ r ∈ Finset.range (R / 2 + 1), (n.choose r : ℝ) := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hball : (#(Finset.powersetCardLe (R / 2) (Finset.univ : Finset (Fin n))) : ℝ) =
        ∑ r ∈ Finset.range (R / 2 + 1), (n.choose r : ℝ) := by
      rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin]
      push_cast
      rfl
    exact hsum1.trans (hsum2.trans_eq hball.symm)
  calc
    ∑ r ∈ Finset.range (R / 2), _
      ≤ (#(Finset.powersetCardLe (R / 2) (Finset.univ : Finset (Fin n))) : ℝ) := hle_choose
    _ ≤ (2 / 3 : ℝ) ^ (R - R / 2) * (#ℬ : ℝ) :=
        card_powersetCardLe_half_le_two_thirds_pow hRn
    _ ≤ ((4 / ε) / Real.sqrt n) * (#ℬ : ℝ) :=
        mul_le_mul_of_nonneg_right (two_thirds_pow_le_div_sqrt hε hn1 hεR) (Nat.cast_nonneg _)

private lemma isoBall_mid_sum_le {n R : ℕ} {ε : ℝ} {k : ℤ} {Y : Finset (Fin n)}
    {ℳ : Finset (Finset (Fin n))} (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (hεR : ε * (n : ℝ) ≤ (R : ℝ)) (hRn : 2 * R ≤ n) (hR3 : 3 ≤ R) (hY : #Y = n / 2)
    (hLℳ : (Finset.powersetCardLe R (Finset.univ : Finset (Fin n))).filter
      (fun X ↦ (#(X ∩ Y) : ℤ) - ((#X / 2 : ℕ) : ℤ) ≤ k - 1) ⊆ ℳ)
    (hℳU : ℳ ⊆ (Finset.powersetCardLe R (Finset.univ : Finset (Fin n))).filter
      (fun X ↦ (#(X ∩ Y) : ℤ) - ((#X / 2 : ℕ) : ℤ) ≤ k)) :
    ∑ r ∈ Finset.Ico (R / 2) (R + 1),
      (((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
        (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
          Set (Finset (Fin n)))).ncard : ℝ) ≤
      ((6 * Real.sqrt 3 / ε) / Real.sqrt n) *
        (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  let ℬ := Finset.powersetCardLe R (Finset.univ : Finset (Fin n))
  have hterm : ∀ r ∈ Finset.Ico (R / 2) (R + 1),
      (((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
        (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
          Set (Finset (Fin n)))).ncard : ℝ) ≤
        ((6 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    let z₀ : ℤ := ((r / 2 : ℕ) : ℤ) + k
    let F1 :=
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter fun X ↦ (#(X ∩ Y) : ℤ) = z₀
    let F2 := (Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter fun X ↦
      (#(X ∩ Y) : ℤ) = z₀ + 1
    have hslice_sub :
        (subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) ⊆
          ((F1 ∪ F2 : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      intro X hX
      rcases hX with ⟨hXbd, hXr_mem⟩
      have hXr : #X = r := Finset.mem_powersetCard_univ.mp (Finset.mem_coe.mp hXr_mem)
      have hXℬ : X ∈ ℬ := Finset.mem_powersetCardLe.mpr ⟨Finset.subset_univ _, by omega⟩
      rw [mem_extBoundarySet_iff] at hXbd
      rcases hXbd with ⟨⟨Z, hZℳ, hZX⟩, hXnotℳ⟩
      have hXnotL : X ∉ ℬ.filter fun W ↦ (#(W ∩ Y) : ℤ) - ((#W / 2 : ℕ) : ℤ) ≤ k - 1 :=
        fun hmem ↦ hXnotℳ (hLℳ hmem)
      simp only [Finset.mem_filter, hXℬ, true_and, not_le] at hXnotL
      have hZU := (Finset.mem_filter.mp (hℳU (Finset.mem_coe.mp hZℳ))).2
      have hadj_ineq := inter_card_sub_half_adj_le (Y := Y) hZX
      have hX_eq : (#(X ∩ Y) : ℤ) = z₀ ∨ (#(X ∩ Y) : ℤ) = z₀ + 1 := by
        dsimp only [z₀]
        rw [hXr] at hXnotL
        omega
      simp only [Finset.mem_coe, Finset.mem_union, F1, F2, Finset.mem_filter,
        Finset.mem_powersetCard_univ]
      rcases hX_eq with h | h
      · exact Or.inl ⟨hXr, h⟩
      · exact Or.inr ⟨hXr, h⟩
    have hnc_le :
        (((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
            Set (Finset (Fin n)))).ncard : ℝ) ≤ (#F1 : ℝ) + (#F2 : ℝ) := by
      have hnat :
          ((subsetHypercubeGraph n).extBoundarySet (ℳ : Set (Finset (Fin n))) ∩
            (Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
              Set (Finset (Fin n)))).ncard ≤ #F1 + #F2 := by
        calc
          _ ≤ ((F1 ∪ F2 : Finset (Finset (Fin n))) : Set (Finset (Fin n))).ncard :=
            Set.ncard_le_ncard hslice_sub (Set.toFinite _)
          _ = #(F1 ∪ F2) := Set.ncard_coe_finset _
          _ ≤ #F1 + #F2 := Finset.card_union_le _ _
      exact_mod_cast hnat
    have hsqrt_le : Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) ≤
        (3 / ε) / Real.sqrt n := by
      have h1 : (ε / 3) * (n : ℝ) ≤ (r : ℝ) := by
        have h3R : (R : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (by omega : R ≤ 3 * r)
        linarith
      have h2 : (ε / 3) * (n : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
        have hε3_le_half : ε / 3 ≤ 1 / 2 := by linarith [hε_half]
        have hsubR : (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - r))
        have hhalf : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - r : ℕ) : ℝ) := by linarith
        exact (mul_le_mul_of_nonneg_right hε3_le_half (Nat.cast_nonneg n)).trans hhalf
      simpa only [one_div_div] using
        sqrt_div_mul_sub_le (div_pos hε (by norm_num)) hn1 h1 h2
    have hFz : ∀ z : ℤ,
        (#((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter fun X ↦
          (#(X ∩ Y) : ℤ) = z) : ℝ) ≤
          ((3 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) := fun z ↦ by
      have hhg := card_powersetCard_filter_card_inter_int_le hY (by omega : 0 < r)
        (by omega : r < n) z
      have hmul : Real.sqrt 3 * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) ≤
          Real.sqrt 3 * ((3 / ε) / Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      calc
        _ ≤ Real.sqrt 3 * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
            (n.choose r : ℝ) := hhg
        _ ≤ (Real.sqrt 3 * ((3 / ε) / Real.sqrt n)) * (n.choose r : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
        _ = ((3 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) := by ring
    calc
      _ ≤ (#F1 : ℝ) + (#F2 : ℝ) := hnc_le
      _ ≤ ((3 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) +
          ((3 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) :=
          add_le_add (hFz z₀) (hFz (z₀ + 1))
      _ = ((6 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) := by ring
  have hsum2 :
      ∑ r ∈ Finset.Ico (R / 2) (R + 1),
        ((6 * Real.sqrt 3 / ε) / Real.sqrt n) * (n.choose r : ℝ) ≤
        ((6 * Real.sqrt 3 / ε) / Real.sqrt n) * (#ℬ : ℝ) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hico : ∑ r ∈ Finset.Ico (R / 2) (R + 1), (n.choose r : ℝ) ≤
        ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (show R / 2 ≤ R + 1 by omega)]
      linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range (R / 2)) ↦
        (Nat.cast_nonneg (n.choose r) : 0 ≤ (n.choose r : ℝ))]
    have hball : (#ℬ : ℝ) = ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) := by
      rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin]
      push_cast
      rfl
    exact hico.trans_eq hball.symm
  exact (Finset.sum_le_sum hterm).trans hsum2

private lemma isoBall_large_n_bound {n R : ℕ} {ε : ℝ} (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (hεR : ε * (n : ℝ) ≤ (R : ℝ)) (hRn : 2 * R ≤ n) (hεn : 3 ≤ ε * (n : ℝ))
    {m : ℕ} (hm_le : m ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n)))) :
    ∃ ℳ ⊆ Finset.powersetCardLe R (Finset.univ : Finset (Fin n)),
      #ℳ = m ∧
      (((hammingBallGraph n R).extBoundarySet
          (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin n))))).ncard : ℝ) ≤
        (4 / ε + 6 * Real.sqrt 3 / ε) / Real.sqrt n *
          (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) := by
  have hR3 : 3 ≤ R := by exact_mod_cast hεn.trans hεR
  have hn1 : 1 ≤ n := by omega
  let ℬ := Finset.powersetCardLe R (Finset.univ : Finset (Fin n))
  let Y : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
  have hY : #Y = n / 2 := card_filter_val_lt_div_two n
  let f : Finset (Fin n) → ℤ := fun X ↦ (#(X ∩ Y) : ℤ) - ((#X / 2 : ℕ) : ℤ)
  have ha : ∀ X ∈ ℬ, -(R : ℤ) - 1 < f X := fun X hX ↦ by
    dsimp only [f]
    have hXR : #X ≤ R := (Finset.mem_powersetCardLe.mp hX).2
    have h0 : 0 ≤ (#(X ∩ Y) : ℤ) := Int.natCast_nonneg _
    have hdiv : #X / 2 ≤ R := (Nat.div_le_self _ 2).trans hXR
    omega
  have hb : ∀ X ∈ ℬ, f X ≤ (R : ℤ) := fun X hX ↦ by
    dsimp only [f]
    have hXR : #X ≤ R := (Finset.mem_powersetCardLe.mp hX).2
    have hle : #(X ∩ Y) ≤ R := (Finset.card_le_card Finset.inter_subset_left).trans hXR
    omega
  obtain ⟨k, ℳ, hℳℬ, hℳm, hLℳ, hℳU⟩ :=
    exists_subset_filter_le_sandwiched ℬ f (by omega : -(R : ℤ) - 1 ≤ (R : ℤ)) ha hb hm_le
  refine ⟨ℳ, hℳℬ, hℳm, ?_⟩
  rw [ncard_extBoundarySet_hammingBallGraph_eq_sum hℳℬ, Nat.cast_sum,
    ← Finset.sum_range_add_sum_Ico _ (show R / 2 ≤ R + 1 by omega)]
  have htail := isoBall_tail_sum_le hε hn1 hεR hRn ℳ
  have hmid := isoBall_mid_sum_le hε hε_half hεR hRn hR3 hY hLℳ hℳU
  calc
    (∑ r ∈ Finset.range (R / 2), _) + ∑ r ∈ Finset.Ico (R / 2) (R + 1), _
      ≤ ((4 / ε) / Real.sqrt n) * (#ℬ : ℝ) + ((6 * Real.sqrt 3 / ε) / Real.sqrt n) * (#ℬ : ℝ) :=
        add_le_add htail hmid
    _ = (4 / ε + 6 * Real.sqrt 3 / ε) / Real.sqrt n * (#ℬ : ℝ) := by ring

/-- Sharpness of the Hamming-ball vertex isoperimetric inequality: for every `0 < ε < 1 / 2`,
there exists `C > 0` depending only on `ε` such that for all `n, R` with `ε * n ≤ R` and
`2 * R ≤ n`, and every `α ∈ (ε, 1 - ε)`, there exists a subset
`ℳ ⊆ Finset.powersetCardLe R Finset.univ` of cardinality `⌊α * #B_n(R)⌋₊` whose vertex boundary in
`hammingBallGraph n R` has size at most
`(C / √n) * min #ℳ (#B_n(R) - #ℳ)`. -/
theorem exists_subset_card_floor_vertexBoundary_hammingBallGraph_le :
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → ∃ C > 0,
      ∀ {n R : ℕ}, ε * n ≤ R → 2 * R ≤ n →
        ∀ {α : ℝ}, ε < α → α < 1 - ε →
          ∃ ℳ ⊆ Finset.powersetCardLe R (Finset.univ : Finset (Fin n)),
            #ℳ = ⌊α * (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ)⌋₊ ∧
            (((hammingBallGraph n R).extBoundarySet
                (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin n))))).ncard : ℝ) ≤
              C / Real.sqrt n * min (#ℳ : ℝ)
                ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #ℳ) := by
  intro ε hε hε_half
  let N₀ : ℕ := ⌈3 / ε⌉₊
  let C₀ : ℝ := max (Real.sqrt N₀ + 1) (4 / ε + 6 * Real.sqrt 3 / ε)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C : ℝ := (2 / ε) * C₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {n R} hεR hRn {α} hα₁ hα₂ ↦ ?_⟩
  set ℬ := Finset.powersetCardLe R (Finset.univ : Finset (Fin n))
  set m : ℕ := ⌊α * (#ℬ : ℝ)⌋₊
  have hm_le : m ≤ #ℬ := by
    refine Nat.floor_le_of_le ?_
    have hα_le_1 : α ≤ 1 := by linarith
    calc
      α * (#ℬ : ℝ) ≤ 1 * (#ℬ : ℝ) := mul_le_mul_of_nonneg_right hα_le_1 (Nat.cast_nonneg _)
      _ = (#ℬ : ℝ) := one_mul _
  by_cases hm0 : m = 0
  · refine ⟨∅, Finset.empty_subset _, by simp [hm0], ?_⟩
    have hempty : (hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' ((∅ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) = ∅ := by
      ext v
      simp [mem_extBoundarySet_iff]
    rw [hempty, Set.ncard_empty, Nat.cast_zero, Finset.card_empty, Nat.cast_zero, sub_zero,
      min_eq_left (Nat.cast_nonneg _), mul_zero]
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have hn_zero : n = 0 := by omega
      subst hn_zero
      have hR_zero : R = 0 := by omega
      subst hR_zero
      have hℬ1 : #ℬ = 1 := by simp [ℬ, Finset.powersetCardLe_zero]
      have hm_lt1 : α * (#ℬ : ℝ) < 1 := by
        rw [hℬ1, Nat.cast_one, mul_one]
        linarith
      have hm_zero : m = 0 := Nat.floor_eq_zero.mpr hm_lt1
      omega
    have hmin_lb : (ε / 2) * (#ℬ : ℝ) ≤ min (m : ℝ) ((#ℬ : ℝ) - (m : ℝ)) :=
      mul_card_le_min_floor hε hα₁ hα₂ rfl hm_pos
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hbound_B : ∃ ℳ ⊆ ℬ, #ℳ = m ∧
        (((hammingBallGraph n R).extBoundarySet
            (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin n))))).ncard : ℝ) ≤
          (C₀ / Real.sqrt n) * (#ℬ : ℝ) := by
      by_cases hn_small : n < N₀
      · obtain ⟨ℳ, hℳℬ, hℳm⟩ := Finset.exists_subset_card_eq hm_le
        refine ⟨ℳ, hℳℬ, hℳm, ?_⟩
        have hbd_le : ((hammingBallGraph n R).extBoundarySet
            (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin n))))).ncard ≤ #ℬ := by
          rw [ncard_extBoundarySet_hammingBallGraph_eq hℳℬ]
          calc
            _ ≤ (ℬ : Set (Finset (Fin n))).ncard :=
              Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
            _ = #ℬ := Set.ncard_coe_finset _
        have hsqrt_le : Real.sqrt n ≤ Real.sqrt N₀ :=
          Real.sqrt_le_sqrt (by exact_mod_cast hn_small.le)
        have hC₀1 : Real.sqrt N₀ ≤ C₀ := by
          linarith [le_max_left (Real.sqrt N₀ + 1) (4 / ε + 6 * Real.sqrt 3 / ε)]
        have hbd_real : (((hammingBallGraph n R).extBoundarySet
            (Subtype.val ⁻¹' (ℳ : Set (Finset (Fin n))))).ncard : ℝ) ≤ (#ℬ : ℝ) := by
          exact_mod_cast hbd_le
        have hratio : 1 ≤ C₀ / Real.sqrt n := by
          rw [le_div_iff₀ hsqrt_pos, one_mul]
          exact hsqrt_le.trans hC₀1
        exact hbd_real.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hratio)
      · have hN₀n : N₀ ≤ n := Nat.le_of_not_lt hn_small
        have hεn : 3 ≤ ε * (n : ℝ) := by
          have hceil : 3 / ε ≤ (N₀ : ℝ) := Nat.le_ceil _
          have hN_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀n
          rw [mul_comm]
          exact (div_le_iff₀ hε).mp (hceil.trans hN_le)
        obtain ⟨ℳ, hℳℬ, hℳm, hbound⟩ :=
          isoBall_large_n_bound hε hε_half hεR hRn hεn hm_le
        refine ⟨ℳ, hℳℬ, hℳm, ?_⟩
        have hC₀2 : 4 / ε + 6 * Real.sqrt 3 / ε ≤ C₀ := le_max_right _ _
        exact hbound.trans (by gcongr)
    obtain ⟨ℳ, hℳℬ, hℳm, hbd_B⟩ := hbound_B
    refine ⟨ℳ, hℳℬ, hℳm, ?_⟩
    have hscale : (C₀ / Real.sqrt n) * (#ℬ : ℝ) ≤
        C / Real.sqrt n * min (#ℳ : ℝ) ((#ℬ : ℝ) - #ℳ) := by
      rw [hℳm]
      have heq : (C₀ / Real.sqrt n) * (#ℬ : ℝ) = (C / Real.sqrt n) * ((ε / 2) * (#ℬ : ℝ)) := by
        dsimp only [C]
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmin_lb (by positivity)
    exact hbd_B.trans hscale

end HammingBallSharpness

end Papers.arxiv_1807_00626
