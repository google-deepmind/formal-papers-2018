module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Liu, Jan Vondrak, "Submodular
   Optimization in the MapReduce Model", arXiv:1810.01489, https://arxiv.org/abs/1810.01489.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_1810_01489.Algorithms
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimality of the Choice of Thresholds (Section 3)

This module formalizes Section 3 of Liu and Vondrak, *Submodular Optimization in the MapReduce
Model* (`arXiv:1810.01489`), proving that the `t`-threshold greedy algorithm cannot achieve an
approximation factor better than `1 - (1 - 1 / (t + 1))^t` for any choice of `t` thresholds.

Rather than ignoring integer rounding errors in the decoy block sizes `n_ℓ` (`main.tex:326`
footnote), we construct exact integer block sizes `n_ℓ` that strictly push the marginal value
of the optimal elements below each threshold `α_ℓ` while keeping total decoy weight `≤ k v*`,
yielding an explicit finite-`k` bound `(1 - (1 - 1 / (t + 1))^t + t / k) * OPT` for every
`k ≥ 1`, and hence the asymptotic tightness theorem for every `ε > 0`.

## Main definitions

* `Papers.arxiv_1810_01489.thresholdGreedyRounds`: sequential `t`-threshold greedy algorithm.
* `Papers.arxiv_1810_01489.advObj`: the monotone submodular adversarial objective function
  `f(S' ∪ O') = ∑_{i ∈ S'} v_i + (1 - (∑_{i ∈ S'} v_i) / (k v*)) |O'| v*` (`main.tex:323`).

## Main results

* `Papers.arxiv_1810_01489.advObj_monotone`, `Papers.arxiv_1810_01489.advObj_isSubmodular`,
  `Papers.arxiv_1810_01489.advObj_optVal`: verification of the adversarial instance.
* `Papers.arxiv_1810_01489.threshold_optimality_finite`: explicit finite-`k` upper bound
  `f G ≤ (1 - (1 - 1 / (t + 1))^t + t / k) * OPT`.
* `Papers.arxiv_1810_01489.threshold_optimality`: Theorem at `main.tex:311-335`.

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Section 3.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular

/-! ## Sequential `t`-threshold algorithm -/

/-- The `t`-threshold greedy algorithm: starts from `∅` and runs `ThresholdGreedy` over `order`
for each threshold in `thresholds` in sequence. -/
noncomputable def thresholdGreedyRounds {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (order : List α) (thresholds : List ℝ) : Finset α :=
  thresholds.foldl (fun G τ => thresholdGreedy f k order G τ) ∅

@[simp] theorem thresholdGreedyRounds_nil {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (order : List α) :
    thresholdGreedyRounds f k order [] = ∅ := by rfl

theorem thresholdGreedyRounds_append {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (order : List α) (ts₁ ts₂ : List ℝ) :
    thresholdGreedyRounds f k order (ts₁ ++ ts₂) =
      ts₂.foldl (fun G τ => thresholdGreedy f k order G τ)
        (thresholdGreedyRounds f k order ts₁) := by
  simp [thresholdGreedyRounds, List.foldl_append]

/-! ## Adversarial monotone submodular objective (`main.tex:322-324`) -/

/-- Weight of the decoy (`Sum.inr`) elements in `T`. -/
def advSVal {k M : ℕ} (v : Fin M → ℝ) (T : Finset (Fin k ⊕ Fin M)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M => Sum.inr i ∈ T), v i

/-- Cardinality of the optimal (`Sum.inl`) elements in `T`. -/
def advOCard {k M : ℕ} (T : Finset (Fin k ⊕ Fin M)) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => Sum.inl j ∈ T)).card

/-- Adversarial objective (`main.tex:323`):
`f(S' ∪ O') = ∑_{i ∈ S'} v_i + (1 - (∑_{i ∈ S'} v_i) / (k v*)) |O'| v*`. -/
noncomputable def advObj (k M : ℕ) (vstar : ℝ) (v : Fin M → ℝ)
    (T : Finset (Fin k ⊕ Fin M)) : ℝ :=
  advSVal v T + (1 - advSVal v T / ((k : ℝ) * vstar)) * ((advOCard T : ℝ) * vstar)

theorem advObj_empty (k M : ℕ) (vstar : ℝ) (v : Fin M → ℝ) :
    advObj k M vstar v ∅ = 0 := by
  simp [advObj, advSVal, advOCard]

private theorem advSVal_le_sum {k M : ℕ} {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i)
    (T : Finset (Fin k ⊕ Fin M)) :
    advSVal v T ≤ ∑ i : Fin M, v i :=
  Finset.sum_le_univ_sum_of_nonneg hv

private theorem advSVal_mono {k M : ℕ} {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i)
    {A B : Finset (Fin k ⊕ Fin M)} (hAB : A ⊆ B) :
    advSVal v A ≤ advSVal v B := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hv i)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hAB hi

private theorem advOCard_le {k M : ℕ} (T : Finset (Fin k ⊕ Fin M)) :
    advOCard T ≤ k := by
  calc advOCard T ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Fintype.card_fin k

private theorem advOCard_mono {k M : ℕ} {A B : Finset (Fin k ⊕ Fin M)} (hAB : A ⊆ B) :
    advOCard A ≤ advOCard B := by
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hAB hj

theorem advObj_marginalGain_inl {k M : ℕ} (vstar : ℝ)
    (v : Fin M → ℝ) {T : Finset (Fin k ⊕ Fin M)} {j : Fin k} (hj : Sum.inl j ∉ T) :
    marginalGain (advObj k M vstar v) T (Sum.inl j) =
      (1 - advSVal v T / ((k : ℝ) * vstar)) * vstar := by
  have hS : advSVal v (insert (Sum.inl j) T) = advSVal v T := by
    unfold advSVal; congr 1; ext i; simp
  have hO : advOCard (insert (Sum.inl j) T) = advOCard T + 1 := by
    unfold advOCard
    have hfilt : Finset.univ.filter (fun j' : Fin k => Sum.inl j' ∈ insert (Sum.inl j) T) =
        insert j (Finset.univ.filter (fun j' : Fin k => Sum.inl j' ∈ T)) := by
      ext j'; simp
    rw [hfilt, Finset.card_insert_of_notMem]; simp [hj]
  unfold marginalGain advObj
  rw [hS, hO]
  push_cast
  ring

theorem advObj_marginalGain_inr {k M : ℕ} (hk : 0 < k) {vstar : ℝ} (hvstar : 0 < vstar)
    (v : Fin M → ℝ) {T : Finset (Fin k ⊕ Fin M)} {i : Fin M} (hi : Sum.inr i ∉ T) :
    marginalGain (advObj k M vstar v) T (Sum.inr i) =
      v i * (1 - (advOCard T : ℝ) / (k : ℝ)) := by
  have hS : advSVal v (insert (Sum.inr i) T) = advSVal v T + v i := by
    unfold advSVal
    have hfilt : Finset.univ.filter (fun i' : Fin M => Sum.inr i' ∈ insert (Sum.inr i) T) =
        insert i (Finset.univ.filter (fun i' : Fin M => Sum.inr i' ∈ T)) := by
      ext i'; simp
    rw [hfilt, Finset.sum_insert (by simp [hi])]; ring
  have hO : advOCard (insert (Sum.inr i) T) = advOCard T := by
    unfold advOCard; congr 1; ext j; simp
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hv_ne : vstar ≠ 0 := hvstar.ne'
  unfold marginalGain advObj
  rw [hS, hO]
  field_simp [hk_ne, hv_ne]
  ring

theorem advObj_monotone {k M : ℕ} (hk : 0 < k) {vstar : ℝ} (hvstar : 0 < vstar)
    {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i : Fin M, v i ≤ (k : ℝ) * vstar) :
    Monotone (advObj k M vstar v) := by
  have hstep : ∀ (T : Finset (Fin k ⊕ Fin M)) (x : Fin k ⊕ Fin M),
      advObj k M vstar v T ≤ advObj k M vstar v (insert x T) := by
    intro T x
    by_cases hx : x ∈ T
    · rw [Finset.insert_eq_of_mem hx]
    · rw [← sub_nonneg]
      change 0 ≤ marginalGain (advObj k M vstar v) T x
      cases x with
      | inl j =>
        rw [advObj_marginalGain_inl vstar v hx]
        have hle : advSVal v T ≤ (k : ℝ) * vstar := (advSVal_le_sum hv T).trans hsum
        have hdiv : advSVal v T / ((k : ℝ) * vstar) ≤ 1 :=
          (div_le_one (by positivity)).mpr hle
        exact mul_nonneg (by linarith) hvstar.le
      | inr i =>
        rw [advObj_marginalGain_inr hk hvstar v hx]
        have hle : (advOCard T : ℝ) ≤ (k : ℝ) := by exact_mod_cast advOCard_le T
        have hdiv : (advOCard T : ℝ) / (k : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr hk)).mpr hle
        exact mul_nonneg (hv i) (by linarith)
  intro A B hAB
  rw [← Finset.union_sdiff_of_subset hAB]
  induction (B \ A) using Finset.induction with
  | empty => simp
  | insert x s _ ih => rw [Finset.union_insert]; exact ih.trans (hstep _ x)

theorem advObj_isSubmodular {k M : ℕ} (hk : 0 < k) {vstar : ℝ} (hvstar : 0 < vstar)
    {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsSubmodular (advObj k M vstar v) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B x hAB hxB
  have hxA : x ∉ A := fun h => hxB (hAB h)
  cases x with
  | inl j =>
    rw [advObj_marginalGain_inl vstar v hxB, advObj_marginalGain_inl vstar v hxA]
    have hS : advSVal v A ≤ advSVal v B := advSVal_mono hv hAB
    have hdiv : advSVal v A / ((k : ℝ) * vstar) ≤ advSVal v B / ((k : ℝ) * vstar) :=
      div_le_div_of_nonneg_right hS (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hvstar.le
  | inr i =>
    rw [advObj_marginalGain_inr hk hvstar v hxB, advObj_marginalGain_inr hk hvstar v hxA]
    have hO : (advOCard A : ℝ) ≤ (advOCard B : ℝ) := by exact_mod_cast advOCard_mono hAB
    have hdiv : (advOCard A : ℝ) / (k : ℝ) ≤ (advOCard B : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right hO (Nat.cast_nonneg k)
    exact mul_le_mul_of_nonneg_left (by linarith) (hv i)

theorem advObj_optVal {k M : ℕ} (hk : 0 < k) {vstar : ℝ} (hvstar : 0 < vstar)
    {v : Fin M → ℝ} (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i : Fin M, v i ≤ (k : ℝ) * vstar) :
    optVal (advObj k M vstar v) Finset.univ k = (k : ℝ) * vstar := by
  apply le_antisymm
  · refine optVal_le fun T _ _ => ?_
    unfold advObj
    have hS : advSVal v T ≤ (k : ℝ) * vstar := (advSVal_le_sum hv T).trans hsum
    have hden : (0 : ℝ) < (k : ℝ) * vstar := by positivity
    have hcoef : 0 ≤ 1 - advSVal v T / ((k : ℝ) * vstar) := by
      have hdiv : advSVal v T / ((k : ℝ) * vstar) ≤ 1 := (div_le_one hden).mpr hS
      linarith
    have hO : (advOCard T : ℝ) ≤ (k : ℝ) := by exact_mod_cast advOCard_le T
    calc advSVal v T + (1 - advSVal v T / ((k : ℝ) * vstar)) * ((advOCard T : ℝ) * vstar)
        ≤ advSVal v T + (1 - advSVal v T / ((k : ℝ) * vstar)) * ((k : ℝ) * vstar) := by gcongr
      _ = (k : ℝ) * vstar := by field_simp [hden.ne']; ring
  · let O : Finset (Fin k ⊕ Fin M) := Finset.univ.image Sum.inl
    have hO_card : O.card ≤ k := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hO_val : advObj k M vstar v O = (k : ℝ) * vstar := by
      have hS : advSVal v O = 0 := by
        unfold advSVal
        have hempty : Finset.univ.filter (fun i : Fin M => Sum.inr i ∈ O) = ∅ := by
          ext i; simp [O]
        rw [hempty, Finset.sum_empty]
      have hC : advOCard O = k := by
        unfold advOCard
        have hall : Finset.univ.filter (fun j : Fin k => Sum.inl j ∈ O) = Finset.univ := by
          ext j; simp [O]
        rw [hall, Finset.card_univ, Fintype.card_fin]
      unfold advObj
      rw [hS, hC]
      simp
    exact hO_val ▸ le_optVal (Finset.subset_univ O) hO_card

/-! ## Inductive decoy block counts and AM-GM bound (`main.tex:326-335`) -/

/-- Remaining optimal value `R_ℓ` after removing the first `ℓ` decoy blocks. -/
private noncomputable def blockRem {s : ℕ} (k : ℕ) (vstar : ℝ) (γ : Fin s → ℝ) : ℕ → ℝ
  | 0 => (k : ℝ) * vstar
  | ℓ + 1 =>
    if h : ℓ < s then
      let R := blockRem k vstar γ ℓ
      let a := γ ⟨ℓ, h⟩
      if R < (k : ℝ) * a then R
      else R - ((Nat.floor ((R - (k : ℝ) * a) / a) + 1 : ℕ) : ℝ) * a
    else blockRem k vstar γ ℓ

/-- Exact integer count `n_ℓ` of decoy elements of value `γ ℓ`. -/
private noncomputable def blockCount {s : ℕ} (k : ℕ) (vstar : ℝ) (γ : Fin s → ℝ)
    (ℓ : Fin s) : ℕ :=
  let R := blockRem k vstar γ ℓ.1
  let a := γ ℓ
  if R < (k : ℝ) * a then 0 else Nat.floor ((R - (k : ℝ) * a) / a) + 1

private theorem blockRem_succ {s : ℕ} (k : ℕ) (vstar : ℝ) (γ : Fin s → ℝ)
    {ℓ : ℕ} (hℓ : ℓ < s) :
    blockRem k vstar γ (ℓ + 1) =
      blockRem k vstar γ ℓ - (blockCount k vstar γ ⟨ℓ, hℓ⟩ : ℝ) * γ ⟨ℓ, hℓ⟩ := by
  conv_lhs => unfold blockRem
  unfold blockCount
  rw [dite_eq_left hℓ]
  dsimp only
  split_ifs <;> simp

private theorem blockRem_nonneg {s : ℕ} {k : ℕ} (hk : 0 < k) {vstar : ℝ} (hvstar : 0 < vstar)
    {γ : Fin s → ℝ} (hγ_pos : ∀ ℓ, 0 < γ ℓ) (ℓ : ℕ) :
    0 ≤ blockRem k vstar γ ℓ := by
  induction ℓ with
  | zero => unfold blockRem; positivity
  | succ ℓ ih =>
    by_cases hℓ : ℓ < s
    · rw [blockRem_succ k vstar γ hℓ]
      unfold blockCount; dsimp only
      split_ifs with hlt
      · simpa using ih
      · push Not at hlt
        set R := blockRem k vstar γ ℓ
        set a := γ ⟨ℓ, hℓ⟩
        have ha : 0 < a := hγ_pos ⟨ℓ, hℓ⟩
        have hfl : (Nat.floor ((R - (k : ℝ) * a) / a) : ℝ) ≤ (R - (k : ℝ) * a) / a :=
          Nat.floor_le (div_nonneg (by linarith) ha.le)
        have hmul : (Nat.floor ((R - (k : ℝ) * a) / a) : ℝ) * a ≤ R - (k : ℝ) * a := by
          have := mul_le_mul_of_nonneg_right hfl ha.le
          rwa [div_mul_cancel₀ _ ha.ne'] at this
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; nlinarith
    · conv_rhs => unfold blockRem
      rw [dite_eq_right hℓ]
      exact ih

private theorem blockRem_lt {s : ℕ} (k : ℕ) (vstar : ℝ) {γ : Fin s → ℝ}
    (hγ_pos : ∀ ℓ, 0 < γ ℓ) {ℓ : ℕ} (hℓ : ℓ < s) :
    blockRem k vstar γ (ℓ + 1) < (k : ℝ) * γ ⟨ℓ, hℓ⟩ := by
  rw [blockRem_succ k vstar γ hℓ]
  unfold blockCount; dsimp only
  split_ifs with hlt
  · simpa using hlt
  · push Not at hlt
    set R := blockRem k vstar γ ℓ
    set a := γ ⟨ℓ, hℓ⟩
    have ha : 0 < a := hγ_pos ⟨ℓ, hℓ⟩
    have hfl : (R - (k : ℝ) * a) / a < (Nat.floor ((R - (k : ℝ) * a) / a) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hmul : R - (k : ℝ) * a < ((Nat.floor ((R - (k : ℝ) * a) / a) : ℝ) + 1) * a := by
      have := mul_lt_mul_of_pos_right hfl ha
      rwa [div_mul_cancel₀ _ ha.ne'] at this
    push_cast; linarith

private theorem blockRem_antitone {s : ℕ} (k : ℕ) (vstar : ℝ) {γ : Fin s → ℝ}
    (hγ_pos : ∀ ℓ, 0 < γ ℓ) : Antitone (blockRem k vstar γ) := by
  refine antitone_nat_of_succ_le fun ℓ => ?_
  by_cases hℓ : ℓ < s
  · rw [blockRem_succ k vstar γ hℓ]
    have hnonneg : 0 ≤ (blockCount k vstar γ ⟨ℓ, hℓ⟩ : ℝ) * γ ⟨ℓ, hℓ⟩ :=
      mul_nonneg (Nat.cast_nonneg _) (hγ_pos ⟨ℓ, hℓ⟩).le
    linarith
  · conv_lhs => unfold blockRem
    rw [dite_eq_right hℓ]

private theorem blockRem_sum_eq {s : ℕ} (k : ℕ) (vstar : ℝ) (γ : Fin s → ℝ)
    {r : ℕ} (hr : r ≤ s) :
    blockRem k vstar γ r +
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < r),
        (blockCount k vstar γ ℓ : ℝ) * γ ℓ = (k : ℝ) * vstar := by
  induction r with
  | zero => simp [blockRem]
  | succ r ih =>
    have hrs : r < s := hr
    have hfilt : Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < r + 1) =
        insert ⟨r, hrs⟩ (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < r)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp), blockRem_succ k vstar γ hrs]
    linarith [ih hrs.le]

private theorem blockCount_le_ub {s : ℕ} {k : ℕ} (hk : 0 < k) {vstar : ℝ}
    {γ : Fin s → ℝ} (hγ_pos : ∀ ℓ, 0 < γ ℓ)
    (hγ_le : ∀ ℓ : Fin s,
      γ ℓ ≤ if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar)
    (ℓ : Fin s) :
    (blockCount k vstar γ ℓ : ℝ) ≤
      ((if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar) / γ ℓ - 1) * (k : ℝ) + 1 := by
  set prev := if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar
  have ha : 0 < γ ℓ := hγ_pos ℓ
  have hprev_ge : γ ℓ ≤ prev := hγ_le ℓ
  have hR_le : blockRem k vstar γ ℓ.1 ≤ (k : ℝ) * prev := by
    by_cases h0 : 0 < ℓ.1
    · rw [show prev = γ ⟨ℓ.1 - 1, by omega⟩ from dite_eq_left h0]
      have hℓ_eq : ℓ.1 = (ℓ.1 - 1) + 1 := by omega
      have hlt := blockRem_lt k vstar hγ_pos (ℓ := ℓ.1 - 1) (by omega)
      rw [← hℓ_eq] at hlt
      exact hlt.le
    · rw [show prev = vstar from dite_eq_right h0, show ℓ.1 = 0 by omega]
      rfl
  unfold blockCount; dsimp only
  split_ifs with hlt
  · rw [Nat.cast_zero]
    have hdiv : 1 ≤ prev / γ ℓ := (one_le_div ha).mpr hprev_ge
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · push Not at hlt
    have hfl : (Nat.floor ((blockRem k vstar γ ℓ.1 - (k : ℝ) * γ ℓ) / γ ℓ) : ℝ) ≤
        (blockRem k vstar γ ℓ.1 - (k : ℝ) * γ ℓ) / γ ℓ :=
      Nat.floor_le (div_nonneg (by linarith) ha.le)
    have hstep : (blockRem k vstar γ ℓ.1 - (k : ℝ) * γ ℓ) / γ ℓ ≤
        (prev / γ ℓ - 1) * (k : ℝ) := by
      have hsub : (blockRem k vstar γ ℓ.1 - (k : ℝ) * γ ℓ) / γ ℓ ≤
          ((k : ℝ) * prev - (k : ℝ) * γ ℓ) / γ ℓ :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      refine hsub.trans_eq ?_
      field_simp [ha.ne']
    push_cast; linarith

private theorem block_strict_threshold {s : ℕ} {k : ℕ} (hk : 0 < k) {vstar : ℝ}
    {γ : Fin s → ℝ} (hγ_pos : ∀ ℓ, 0 < γ ℓ) {ℓ j : Fin s} (hℓj : ℓ.1 < j.1)
    (hnj : 0 < blockCount k vstar γ j) :
    γ j < γ ℓ := by
  have hge : (k : ℝ) * γ j ≤ blockRem k vstar γ j.1 := by
    by_contra hlt
    push Not at hlt
    have h0 : blockCount k vstar γ j = 0 := by unfold blockCount; simp [hlt]
    omega
  have hanti : blockRem k vstar γ j.1 ≤ blockRem k vstar γ (ℓ.1 + 1) :=
    blockRem_antitone k vstar hγ_pos (Nat.succ_le_of_lt hℓj)
  have hlt := blockRem_lt k vstar hγ_pos ℓ.2
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact lt_of_mul_lt_mul_left (hge.trans_lt (hanti.trans_lt hlt)) hk0.le

/-- Algebraic AM-GM bound (`main.tex:330-335`). -/
private theorem amgm_threshold_bound {t s k : ℕ} (ht : 0 < t) (hst : s ≤ t) (hk : 0 < k)
    {vstar : ℝ} (hvstar : 0 < vstar) {γ : Fin s → ℝ}
    (hγ_pos : ∀ ℓ, 0 < γ ℓ)
    {m : Fin s → ℝ} (hm0 : ∀ ℓ, 0 ≤ m ℓ)
    (hm_ub : ∀ ℓ : Fin s,
      m ℓ ≤ ((if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar) / γ ℓ - 1) * (k : ℝ))
    (hm_sum : ∑ ℓ : Fin s, m ℓ ≤ (k : ℝ)) :
    ∑ ℓ : Fin s, m ℓ * γ ℓ ≤ (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t) * ((k : ℝ) * vstar) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let β : Fin t → ℝ := fun ℓ =>
    if h : ℓ.1 < s then 1 + m ⟨ℓ.1, h⟩ / (k : ℝ) else 1
  have hβ_pos : ∀ ℓ : Fin t, 0 < β ℓ := by
    intro ℓ; dsimp only [β]
    split_ifs with h
    · have := div_nonneg (hm0 ⟨ℓ.1, h⟩) hk0.le; linarith
    · exact zero_lt_one
  let c' : ℕ → ℝ := Nat.rec vstar (fun ℓ prev =>
    if h : ℓ < s then prev / (1 + m ⟨ℓ, h⟩ / (k : ℝ)) else prev)
  have hc'_ge : ∀ ℓ (hℓ : ℓ < s), γ ⟨ℓ, hℓ⟩ ≤ c' (ℓ + 1) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro h0
      change γ ⟨0, h0⟩ ≤ if h : 0 < s then vstar / (1 + m ⟨0, h⟩ / (k : ℝ)) else vstar
      rw [dite_eq_left h0]
      have hub := hm_ub ⟨0, h0⟩
      simp only [lt_self_iff_false, ↓reduceDIte] at hub
      have hden : 0 < 1 + m ⟨0, h0⟩ / (k : ℝ) := by
        have := div_nonneg (hm0 ⟨0, h0⟩) hk0.le; linarith
      rw [le_div_iff₀ hden]
      have h1 : m ⟨0, h0⟩ / (k : ℝ) ≤ vstar / γ ⟨0, h0⟩ - 1 := (div_le_iff₀ hk0).mpr hub
      have h2 : 1 + m ⟨0, h0⟩ / (k : ℝ) ≤ vstar / γ ⟨0, h0⟩ := by linarith
      exact (mul_le_mul_of_nonneg_left h2 (hγ_pos ⟨0, h0⟩).le).trans_eq
        (mul_div_cancel₀ vstar (hγ_pos ⟨0, h0⟩).ne')
    | succ ℓ ih =>
      intro hℓ1
      have hℓ : ℓ < s := Nat.lt_of_succ_lt hℓ1
      have hprev := ih hℓ
      change γ ⟨ℓ + 1, hℓ1⟩ ≤
        if h : ℓ + 1 < s then c' (ℓ + 1) / (1 + m ⟨ℓ + 1, h⟩ / (k : ℝ)) else c' (ℓ + 1)
      rw [dite_eq_left hℓ1]
      have hub := hm_ub ⟨ℓ + 1, hℓ1⟩
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hub
      have hden : 0 < 1 + m ⟨ℓ + 1, hℓ1⟩ / (k : ℝ) := by
        have := div_nonneg (hm0 ⟨ℓ + 1, hℓ1⟩) hk0.le; linarith
      rw [le_div_iff₀ hden]
      have hstep : γ ⟨ℓ + 1, hℓ1⟩ * (1 + m ⟨ℓ + 1, hℓ1⟩ / (k : ℝ)) ≤ γ ⟨ℓ, hℓ⟩ := by
        have h1 : m ⟨ℓ + 1, hℓ1⟩ / (k : ℝ) ≤ γ ⟨ℓ, hℓ⟩ / γ ⟨ℓ + 1, hℓ1⟩ - 1 :=
          (div_le_iff₀ hk0).mpr hub
        have h2 : 1 + m ⟨ℓ + 1, hℓ1⟩ / (k : ℝ) ≤ γ ⟨ℓ, hℓ⟩ / γ ⟨ℓ + 1, hℓ1⟩ := by linarith
        exact (mul_le_mul_of_nonneg_left h2 (hγ_pos ⟨ℓ + 1, hℓ1⟩).le).trans_eq
          (mul_div_cancel₀ _ (hγ_pos ⟨ℓ + 1, hℓ1⟩).ne')
      exact hstep.trans hprev
  have hterm : ∀ ℓ (hℓ : ℓ < s), m ⟨ℓ, hℓ⟩ * c' (ℓ + 1) = (k : ℝ) * (c' ℓ - c' (ℓ + 1)) := by
    intro ℓ hℓ
    have hdef : c' (ℓ + 1) = c' ℓ / (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ)) := by
      change (if h : ℓ < s then c' ℓ / (1 + m ⟨ℓ, h⟩ / (k : ℝ)) else c' ℓ) = _
      rw [dite_eq_left hℓ]
    have hden : 1 + m ⟨ℓ, hℓ⟩ / (k : ℝ) ≠ 0 := by
      have := div_nonneg (hm0 ⟨ℓ, hℓ⟩) hk0.le; linarith
    have hmul : c' (ℓ + 1) * (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ)) = c' ℓ := by
      rw [hdef, div_mul_cancel₀ _ hden]
    refine mul_right_cancel₀ hden ?_
    calc (m ⟨ℓ, hℓ⟩ * c' (ℓ + 1)) * (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ))
        = m ⟨ℓ, hℓ⟩ * (c' (ℓ + 1) * (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ))) := by ring
      _ = m ⟨ℓ, hℓ⟩ * c' ℓ := by rw [hmul]
      _ = (k : ℝ) * (c' ℓ * (m ⟨ℓ, hℓ⟩ / (k : ℝ))) := by field_simp [hk0.ne']
      _ = (k : ℝ) * (c' ℓ * (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ)) -
            c' (ℓ + 1) * (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ))) := by rw [hmul]; ring
      _ = ((k : ℝ) * (c' ℓ - c' (ℓ + 1))) * (1 + m ⟨ℓ, hℓ⟩ / (k : ℝ)) := by ring
  have htel : ∑ ℓ : Fin s, m ℓ * c' (ℓ.1 + 1) = (k : ℝ) * (vstar - c' s) := by
    have hrange : ∀ r ≤ s,
        ∑ ℓ ∈ Finset.range r, (if h : ℓ < s then m ⟨ℓ, h⟩ * c' (ℓ + 1) else 0) =
          (k : ℝ) * (vstar - c' r) := by
      intro r
      induction r with
      | zero => intro _; simp [c']
      | succ r ihr =>
        intro hr
        have hrs : r < s := hr
        rw [Finset.sum_range_succ, ihr hrs.le, dite_eq_left hrs, hterm r hrs]
        ring
    have hsum_eq : ∑ ℓ : Fin s, m ℓ * c' (ℓ.1 + 1) =
        ∑ ℓ ∈ Finset.range s, (if h : ℓ < s then m ⟨ℓ, h⟩ * c' (ℓ + 1) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun ℓ => if h : ℓ < s then m ⟨ℓ, h⟩ * c' (ℓ + 1) else 0) s]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp [ℓ.2]
    rw [hsum_eq, hrange s le_rfl]
  have hprod_eq : c' s = vstar / ∏ ℓ : Fin t, β ℓ := by
    have hprod_s : ∏ i ∈ Finset.range s, (if h : i < s then 1 + m ⟨i, h⟩ / (k : ℝ) else 1) =
        ∏ ℓ : Fin s, (1 + m ℓ / (k : ℝ)) := by
      rw [← Fin.prod_univ_eq_prod_range
        (fun i => if h : i < s then 1 + m ⟨i, h⟩ / (k : ℝ) else 1) s]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      simp [ℓ.2]
    have hprod_split : ∏ ℓ : Fin t, β ℓ = ∏ ℓ : Fin s, (1 + m ℓ / (k : ℝ)) := by
      rw [Fin.prod_univ_eq_prod_range
        (fun i => if h : i < s then 1 + m ⟨i, h⟩ / (k : ℝ) else 1) t]
      rw [← Finset.prod_subset (Finset.range_mono hst)]
      · exact hprod_s
      · intro i _ hnot
        have hge : s ≤ i := by rw [Finset.mem_range] at hnot; omega
        simp [not_lt.mpr hge]
    rw [hprod_split]
    have hrec : ∀ r ≤ s,
        c' r = vstar / ∏ i ∈ Finset.range r,
          (if h : i < s then 1 + m ⟨i, h⟩ / (k : ℝ) else 1) := by
      intro r
      induction r with
      | zero => intro _; simp [c']
      | succ r ihr =>
        intro hr
        have hrs : r < s := hr
        have hdef : c' (r + 1) = c' r / (1 + m ⟨r, hrs⟩ / (k : ℝ)) := by
          change (if h : r < s then c' r / (1 + m ⟨r, h⟩ / (k : ℝ)) else c' r) = _
          rw [dite_eq_left hrs]
        rw [hdef, ihr hrs.le, Finset.prod_range_succ, dite_eq_left hrs, div_div]
    rw [hrec s le_rfl, hprod_s]
  have hsum_β : ∑ ℓ : Fin t, β ℓ ≤ (t : ℝ) + 1 := by
    have hsplit : ∑ ℓ : Fin t, β ℓ = (t : ℝ) + (∑ ℓ : Fin s, m ℓ) / (k : ℝ) := by
      have h1 : ∑ ℓ : Fin t, β ℓ =
          ∑ ℓ : Fin t, (1 + if h : ℓ.1 < s then m ⟨ℓ.1, h⟩ / (k : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        dsimp only [β]; split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun i => if h : i < s then m ⟨i, h⟩ / (k : ℝ) else 0) t,
        ← Finset.sum_subset (Finset.range_mono hst)]
      · rw [← Fin.sum_univ_eq_sum_range
          (fun i => if h : i < s then m ⟨i, h⟩ / (k : ℝ) else 0) s]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        simp [ℓ.2]
      · intro i _ hnot
        have hge : s ≤ i := by rw [Finset.mem_range] at hnot; omega
        simp [not_lt.mpr hge]
    rw [hsplit]
    have hdiv : (∑ ℓ : Fin s, m ℓ) / (k : ℝ) ≤ 1 := (div_le_one hk0).mpr hm_sum
    linarith
  have hprod_le : ∏ ℓ : Fin t, β ℓ ≤ (((t : ℝ) + 1) / (t : ℝ)) ^ t := by
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin t => (1 : ℝ) / (t : ℝ)) β
      (fun _ _ => by positivity)
      (by simp [ht0.ne'])
      (fun ℓ _ => (hβ_pos ℓ).le)
    have hlhs : ∏ ℓ : Fin t, β ℓ ^ ((1 : ℝ) / (t : ℝ)) =
        (∏ ℓ : Fin t, β ℓ) ^ ((1 : ℝ) / (t : ℝ)) :=
      Real.finsetProd_rpow Finset.univ β (fun ℓ _ => (hβ_pos ℓ).le) ((1 : ℝ) / (t : ℝ))
    have hrhs : ∑ ℓ : Fin t, ((1 : ℝ) / (t : ℝ)) * β ℓ ≤ ((t : ℝ) + 1) / (t : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum_β ht0.le
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.prod_nonneg fun ℓ _ => (hβ_pos ℓ).le) _)
      ((hlhs ▸ hamgm).trans hrhs) (Nat.cast_nonneg t)
    rw [← Real.rpow_mul (Finset.prod_nonneg fun ℓ _ => (hβ_pos ℓ).le),
      one_div_mul_cancel ht0.ne', Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hprod_pos : 0 < ∏ ℓ : Fin t, β ℓ := Finset.prod_pos fun ℓ _ => hβ_pos ℓ
  have hinv_ge : (1 - 1 / ((t : ℝ) + 1)) ^ t ≤ (∏ ℓ : Fin t, β ℓ)⁻¹ := by
    have hbase : 1 - 1 / ((t : ℝ) + 1) = (((t : ℝ) + 1) / (t : ℝ))⁻¹ := by
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
      have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ht_ne, ht1_ne]
      ring
    rw [hbase, inv_pow]
    exact inv_anti₀ hprod_pos hprod_le
  calc ∑ ℓ : Fin s, m ℓ * γ ℓ
      ≤ ∑ ℓ : Fin s, m ℓ * c' (ℓ.1 + 1) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hc'_ge ℓ.1 ℓ.2) (hm0 ℓ)
    _ = (k : ℝ) * (vstar - vstar / ∏ ℓ : Fin t, β ℓ) := by rw [htel, hprod_eq]
    _ = (1 - (∏ ℓ : Fin t, β ℓ)⁻¹) * ((k : ℝ) * vstar) := by rw [div_eq_mul_inv]; ring
    _ ≤ (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t) * ((k : ℝ) * vstar) := by gcongr

/-! ## Execution trace helpers on the adversarial block instance -/

private theorem thresholdGreedy_eq_self_of_lt {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ)
    (hlt : ∀ e ∈ S, marginalGain f G e < τ) :
    thresholdGreedy f k S G τ = G := by
  induction S with
  | nil => exact thresholdGreedy_nil f k G τ
  | cons e rest ih =>
    rw [thresholdGreedy_cons]
    have hstep : thresholdGreedyStep f k τ G e = G :=
      thresholdGreedyStep_of_neg fun h => not_lt.mpr h.1 (hlt e (List.mem_cons_self ..))
    rw [hstep]
    exact ih fun x hx => hlt x (List.mem_cons_of_mem e hx)

private theorem thresholdGreedy_eq_self_of_mem {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ)
    (hmem : ∀ e ∈ S, e ∈ G) :
    thresholdGreedy f k S G τ = G := by
  induction S with
  | nil => exact thresholdGreedy_nil f k G τ
  | cons e rest ih =>
    rw [thresholdGreedy_cons]
    have hstep : thresholdGreedyStep f k τ G e = G := by
      by_cases h : τ ≤ marginalGain f G e ∧ G.card < k
      · rw [thresholdGreedyStep_of_pos h, Finset.insert_eq_of_mem (hmem e (List.mem_cons_self ..))]
      · rw [thresholdGreedyStep_of_neg h]
    rw [hstep]
    exact ih fun x hx => hmem x (List.mem_cons_of_mem e hx)

private theorem thresholdGreedy_foldl_eq_of_card_ge {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (order : List α) (ts : List ℝ)
    (G : Finset α) (hG : k ≤ G.card) :
    ts.foldl (fun G' τ => thresholdGreedy f k order G' τ) G = G := by
  induction ts with
  | nil => rfl
  | cons τ rs ihr =>
    rw [List.foldl_cons, thresholdGreedy_eq_of_card_ge f order hG τ]
    exact ihr

private theorem thresholdGreedy_insert_block {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {k : ℕ} {τ : ℝ} (S : List α) (G : Finset α)
    (hG_le : G.card ≤ k)
    (hmarg : ∀ G', G ⊆ G' → G' ⊆ G ∪ S.toFinset → ∀ e ∈ S, e ∉ G' → τ ≤ marginalGain f G' e) :
    let G' := thresholdGreedy f k S G τ
    G ⊆ G' ∧ G' ⊆ G ∪ S.toFinset ∧ G'.card ≤ k ∧
      (G'.card < k → ∀ e ∈ S, e ∈ G') := by
  induction S generalizing G with
  | nil => simp [hG_le]
  | cons e rest ih =>
    rw [thresholdGreedy_cons]
    by_cases hfull : G.card = k
    · have heq := thresholdGreedy_eq_of_card_ge f (e :: rest) hfull.ge τ
      rw [thresholdGreedy_cons] at heq
      rw [heq]
      refine ⟨Finset.Subset.refl G, Finset.subset_union_left, hG_le, fun hlt => by omega⟩
    · have hlt : G.card < k := lt_of_le_of_ne hG_le hfull
      by_cases heG : e ∈ G
      · have hstep : thresholdGreedyStep f k τ G e = G := by
          by_cases hc : τ ≤ marginalGain f G e ∧ G.card < k
          · rw [thresholdGreedyStep_of_pos hc, Finset.insert_eq_of_mem heG]
          · rw [thresholdGreedyStep_of_neg hc]
        rw [hstep]
        have hih := ih G hG_le fun G' h1 h2 x hx hxG =>
          hmarg G' h1 (h2.trans (Finset.union_subset_union_right (by intro y hy; simp_all)))
            x (List.mem_cons_of_mem e hx) hxG
        refine ⟨hih.1, hih.2.1.trans (Finset.union_subset_union_right (by intro y hy; simp_all)),
          hih.2.2.1, fun hlt' x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hih.1 heG
        · exact hih.2.2.2 hlt' x hx'
      · have hcond : τ ≤ marginalGain f G e ∧ G.card < k :=
          ⟨hmarg G (Finset.Subset.refl G) Finset.subset_union_left e (List.mem_cons_self ..) heG,
            hlt⟩
        rw [thresholdGreedyStep_of_pos hcond]
        have hcard1 : (insert e G).card ≤ k := by
          rw [Finset.card_insert_of_notMem heG]; omega
        have hsub_u : insert e G ∪ rest.toFinset = G ∪ (e :: rest).toFinset := by
          ext x; simp
        have hih := ih (insert e G) hcard1 fun G' h1 h2 x hx hxG =>
          hmarg G' ((Finset.subset_insert e G).trans h1) (hsub_u ▸ h2)
            x (List.mem_cons_of_mem e hx) hxG
        refine ⟨(Finset.subset_insert e G).trans hih.1, hsub_u ▸ hih.2.1, hih.2.2.1,
          fun hlt' x hx => ?_⟩
        rcases List.mem_cons.mp hx with hxe | hx'
        · rw [hxe]; exact hih.1 (Finset.mem_insert_self e G)
        · exact hih.2.2.2 hlt' x hx'

private theorem card_filter_fin_Ico {M a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    (Finset.univ.filter (fun i : Fin M => a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  have hbij : Finset.univ.filter (fun i : Fin M => a ≤ i.1 ∧ i.1 < b) =
      (Finset.range (b - a)).attach.image (fun j =>
        ⟨a + j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨i.1 - a, by omega, by omega⟩
    · rintro ⟨j, hj, hEq⟩; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro ⟨x, _⟩ ⟨y, _⟩ hxy
    simp only [Fin.mk.injEq] at hxy
    exact Subtype.ext (Nat.add_left_cancel hxy)

private theorem list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        apply le_antisymm
        · rcases List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..)) with rfl | hb
          · exact le_rfl
          · exact (h₁.1 b hb).le
        · rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..)) with rfl | ha
          · exact le_rfl
          · exact (h₂.1 a ha).le
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ?_
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact absurd rfl (h₁.1 x hx).ne'
        · exact hx'
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact absurd rfl (h₂.1 x hx).ne'
        · exact hx'

private theorem finRange_filter_split (n b : ℕ) :
    List.finRange n =
      (List.finRange n).filter (fun i => decide (i.1 < b)) ++
      (List.finRange n).filter (fun i => decide (b ≤ i.1)) := by
  have hpw_l : ((List.finRange n).filter (fun i => decide (i.1 < b))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).sublist List.filter_sublist
  have hpw_r : ((List.finRange n).filter (fun i => decide (b ≤ i.1))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).sublist List.filter_sublist
  have hpw : ((List.finRange n).filter (fun i => decide (i.1 < b)) ++
      (List.finRange n).filter (fun i => decide (b ≤ i.1))).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨hpw_l, hpw_r, fun x hx y hy => ?_⟩
    have hx' : x.1 < b := by simpa using (List.mem_filter.mp hx).2
    have hy' : b ≤ y.1 := by simpa using (List.mem_filter.mp hy).2
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hx' hy')
  refine list_eq_of_pairwise_lt_of_mem_iff (List.pairwise_lt_finRange n) hpw fun x => ?_
  simp only [List.mem_finRange, List.mem_append, List.mem_filter, true_and,
    decide_eq_true_eq, true_iff]
  omega

private theorem finRange_filter_ge_split (n a b : ℕ) (hab : a ≤ b) :
    (List.finRange n).filter (fun i => decide (a ≤ i.1)) =
      (List.finRange n).filter (fun i => decide (a ≤ i.1) && decide (i.1 < b)) ++
      (List.finRange n).filter (fun i => decide (b ≤ i.1)) := by
  have hpw_l : ((List.finRange n).filter (fun i =>
      decide (a ≤ i.1) && decide (i.1 < b))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).sublist List.filter_sublist
  have hpw_r : ((List.finRange n).filter (fun i => decide (b ≤ i.1))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).sublist List.filter_sublist
  have hpw : (((List.finRange n).filter (fun i => decide (a ≤ i.1) && decide (i.1 < b))) ++
      (List.finRange n).filter (fun i => decide (b ≤ i.1))).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨hpw_l, hpw_r, fun x hx y hy => ?_⟩
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx' hy'
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hx'.2 hy')
  refine list_eq_of_pairwise_lt_of_mem_iff
    ((List.pairwise_lt_finRange n).sublist List.filter_sublist) hpw fun x => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_append, Bool.and_eq_true]
  omega

/-- Prefix sum of decoy block sizes `∑_{j < ℓ} n_j`. -/
private noncomputable def blockOffset {s : ℕ} (counts : Fin s → ℕ) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => blockOffset counts ℓ + if h : ℓ < s then counts ⟨ℓ, h⟩ else 0

private theorem blockOffset_succ_eq {s : ℕ} (counts : Fin s → ℕ) {r : ℕ} (hr : r < s) :
    blockOffset counts (r + 1) = blockOffset counts r + counts ⟨r, hr⟩ := by
  conv_lhs => unfold blockOffset
  rw [dite_eq_left hr]

private theorem blockOffset_mono {s : ℕ} (counts : Fin s → ℕ) :
    Monotone (blockOffset counts) := by
  refine monotone_nat_of_le_succ fun ℓ => ?_
  conv_rhs => unfold blockOffset
  omega

/-- Decoy weights list: `n_ℓ` copies of `γ ℓ` for each `ℓ : Fin s`, followed by `k` zeros. -/
private noncomputable def decoyWeightsList {s : ℕ} (k : ℕ) (counts : Fin s → ℕ)
    (γ : Fin s → ℝ) : List ℝ :=
  ((List.finRange s).flatMap (fun ℓ => List.replicate (counts ℓ) (γ ℓ))) ++ List.replicate k 0

private theorem decoyWeights_prefix_len {s : ℕ} (counts : Fin s → ℕ) (γ : Fin s → ℝ) :
    ∀ r ≤ s,
      (((List.finRange s).take r).flatMap (fun ℓ => List.replicate (counts ℓ) (γ ℓ))).length =
        blockOffset counts r := by
  intro r
  induction r with
  | zero => intro _; simp [blockOffset]
  | succ r ih =>
    intro hr
    have hrs : r < s := hr
    have htake : (List.finRange s).take (r + 1) = (List.finRange s).take r ++ [⟨r, hrs⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hrs)]; simp
    rw [htake, List.flatMap_append, List.length_append, ih hrs.le, blockOffset_succ_eq counts hrs]
    simp

private theorem decoyWeightsList_length {s : ℕ} (k : ℕ) (counts : Fin s → ℕ) (γ : Fin s → ℝ) :
    (decoyWeightsList k counts γ).length = blockOffset counts s + k := by
  unfold decoyWeightsList
  rw [List.length_append, List.length_replicate]
  have htake : (List.finRange s).take s = List.finRange s := by simp
  rw [← htake, decoyWeights_prefix_len counts γ s le_rfl]

private theorem decoyWeightsList_getElem_block {s : ℕ} (k : ℕ) (counts : Fin s → ℕ)
    (γ : Fin s → ℝ) (ℓ : Fin s) (i : ℕ)
    (hlo : blockOffset counts ℓ.1 ≤ i) (hhi : i < blockOffset counts (ℓ.1 + 1)) :
    (decoyWeightsList k counts γ)[i]'(by
      rw [decoyWeightsList_length]
      have hmono := blockOffset_mono counts (show ℓ.1 + 1 ≤ s by omega)
      omega) = γ ℓ := by
  unfold decoyWeightsList
  have hlt_D : i <
      ((List.finRange s).flatMap (fun j => List.replicate (counts j) (γ j))).length := by
    have htake : (List.finRange s).take s = List.finRange s := by simp
    rw [← htake, decoyWeights_prefix_len counts γ s le_rfl]
    exact lt_of_lt_of_le hhi (blockOffset_mono counts (show ℓ.1 + 1 ≤ s by omega))
  rw [List.getElem_append_left hlt_D]
  have hsplit : List.finRange s =
      (List.finRange s).take ℓ.1 ++ [ℓ] ++ (List.finRange s).drop (ℓ.1 + 1) := by
    have h1 : (List.finRange s).take (ℓ.1 + 1) = (List.finRange s).take ℓ.1 ++ [ℓ] := by
      rw [List.take_succ_eq_append_getElem (by simp)]; simp
    rw [← h1, List.take_append_drop]
  set L1 := ((List.finRange s).take ℓ.1).flatMap (fun j => List.replicate (counts j) (γ j))
  set L2 := List.replicate (counts ℓ) (γ ℓ)
  set L3 := ((List.finRange s).drop (ℓ.1 + 1)).flatMap (fun j => List.replicate (counts j) (γ j))
  have hflat : (List.finRange s).flatMap (fun j => List.replicate (counts j) (γ j)) =
      L1 ++ L2 ++ L3 := by
    conv_lhs => rw [hsplit]
    simp [L1, L2, L3, List.flatMap_append]
  have hL1 : L1.length = blockOffset counts ℓ.1 := decoyWeights_prefix_len counts γ ℓ.1 ℓ.2.le
  have hL2 : L2.length = counts ℓ := List.length_replicate
  have h12 : (L1 ++ L2).length = blockOffset counts (ℓ.1 + 1) := by
    rw [List.length_append, hL1, hL2, blockOffset_succ_eq counts ℓ.2]
  have hget : ((List.finRange s).flatMap (fun j => List.replicate (counts j) (γ j)))[i]'hlt_D =
      (L1 ++ L2 ++ L3)[i]'(by rwa [← hflat]) := by congr 1
  rw [hget, List.getElem_append_left (by rw [h12]; exact hhi),
    List.getElem_append_right (by rw [hL1]; exact hlo)]
  exact List.getElem_replicate _

private theorem decoyWeightsList_getElem_zero {s : ℕ} (k : ℕ) (counts : Fin s → ℕ)
    (γ : Fin s → ℝ) (i : ℕ)
    (hlo : blockOffset counts s ≤ i) (hhi : i < blockOffset counts s + k) :
    (decoyWeightsList k counts γ)[i]'(by rw [decoyWeightsList_length]; exact hhi) = 0 := by
  unfold decoyWeightsList
  have hD : ((List.finRange s).flatMap (fun j => List.replicate (counts j) (γ j))).length =
      blockOffset counts s := by
    have htake : (List.finRange s).take s = List.finRange s := by simp
    rw [← htake, decoyWeights_prefix_len counts γ s le_rfl]
  rw [List.getElem_append_right (by rw [hD]; exact hlo)]
  exact List.getElem_replicate _

private theorem exists_block_of_lt_offset {s : ℕ} (counts : Fin s → ℕ) :
    ∀ r : ℕ, r ≤ s → ∀ i : ℕ, i < blockOffset counts r →
      ∃ ℓ : Fin s, ℓ.1 < r ∧ blockOffset counts ℓ.1 ≤ i ∧ i < blockOffset counts (ℓ.1 + 1) := by
  intro r
  induction r with
  | zero => intro _ i hi; simp [blockOffset] at hi
  | succ r ih =>
    intro hr i hi
    by_cases hlt : i < blockOffset counts r
    · obtain ⟨ℓ, hℓr, h1, h2⟩ := ih (Nat.le_of_succ_le hr) i hlt
      exact ⟨ℓ, Nat.lt_succ_of_lt hℓr, h1, h2⟩
    · push Not at hlt
      exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hlt, hi⟩

/-- **Explicit finite-`k` threshold optimality theorem** (`main.tex:311-335`):
For any `t ≥ 1`, any `vstar > 0`, any non-increasing threshold schedule `α : Fin t → ℝ`, and
any cardinality `k ≥ 1`, there exists a finite ground set `Fin k ⊕ Fin M` (with a fixed `Nodup`
ordering `order`) and a monotone submodular function `f` with `f ∅ = 0` and
`optVal f Finset.univ k = k * vstar` such that the `t`-threshold greedy algorithm achieves
at most `(1 - (1 - 1 / (t + 1))^t + t / k) * OPT`. -/
theorem threshold_optimality_finite {t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    {vstar : ℝ} (hvstar : 0 < vstar) {α : Fin t → ℝ} (hanti : Antitone α) :
    ∃ (M : ℕ) (v : Fin M → ℝ) (order : List (Fin k ⊕ Fin M)),
      order.Nodup ∧ order.toFinset = Finset.univ ∧
      IsSubmodular (advObj k M vstar v) ∧ Monotone (advObj k M vstar v) ∧
      advObj k M vstar v ∅ = 0 ∧
      optVal (advObj k M vstar v) Finset.univ k = (k : ℝ) * vstar ∧
      advObj k M vstar v (thresholdGreedyRounds (advObj k M vstar v) k order (List.ofFn α)) ≤
        (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t + (t : ℝ) / (k : ℝ)) *
          optVal (advObj k M vstar v) Finset.univ k := by
  -- Extract active thresholds `β` (`≤ vstar`) and positive active thresholds `γ` (`∈ (0, vstar]`).
  let raw : List ℝ := List.ofFn α
  let β : List ℝ := raw.filter (fun τ => @decide (τ ≤ vstar) (Classical.dec _))
  let pPos : ℝ → Bool := fun τ => @decide (0 < τ) (Classical.dec _)
  let γList : List ℝ := β.takeWhile pPos
  let s : ℕ := γList.length
  let γ : Fin s → ℝ := fun ℓ => γList[ℓ]
  have hraw_sorted : raw.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [raw, List.getElem_ofFn]
    exact hanti (Fin.mk_le_mk.mpr hij.le)
  have hβ_sorted : β.Pairwise (· ≥ ·) := hraw_sorted.sublist List.filter_sublist
  have hγ_sub_β : γList <+: β := List.takeWhile_prefix _
  have hγ_sorted : γList.Pairwise (· ≥ ·) := hβ_sorted.sublist hγ_sub_β.sublist
  have hs_le_t : s ≤ t := by
    calc s = γList.length := rfl
      _ ≤ β.length := hγ_sub_β.length_le
      _ ≤ raw.length := List.length_filter_le _ _
      _ = t := List.length_ofFn
  have hγ_pos : ∀ ℓ : Fin s, 0 < γ ℓ := by
    intro ℓ
    have hmem : γ ℓ ∈ γList := List.getElem_mem ℓ.2
    have := List.mem_takeWhile_imp hmem
    simpa [pPos] using this
  have hγ_le_vstar : ∀ ℓ : Fin s, γ ℓ ≤ vstar := by
    intro ℓ
    have hmem : γ ℓ ∈ β := hγ_sub_β.subset (List.getElem_mem ℓ.2)
    have := (List.mem_filter.mp hmem).2
    simpa using this
  have hγ_le_prev : ∀ ℓ : Fin s,
      γ ℓ ≤ if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar := by
    intro ℓ
    split_ifs with h0
    · rw [List.pairwise_iff_getElem] at hγ_sorted
      exact hγ_sorted (ℓ.1 - 1) ℓ.1 (by omega) ℓ.2 (by omega)
    · exact hγ_le_vstar ℓ
  -- Build decoy block counts, weights, and adversarial ordering.
  let counts : Fin s → ℕ := blockCount k vstar γ
  let wList : List ℝ := decoyWeightsList k counts γ
  let M : ℕ := wList.length
  let v : Fin M → ℝ := fun i => wList[i]
  let D : ℕ := blockOffset counts s
  have hM_eq : M = D + k := decoyWeightsList_length k counts γ
  have hv_nonneg : ∀ i : Fin M, 0 ≤ v i := by
    intro i
    by_cases hiD : i.1 < D
    · obtain ⟨ℓ, _, h1, h2⟩ := exists_block_of_lt_offset counts s le_rfl i.1 hiD
      rw [show v i = γ ℓ from decoyWeightsList_getElem_block k counts γ ℓ i.1 h1 h2]
      exact (hγ_pos ℓ).le
    · push Not at hiD
      rw [show v i = 0 from
        decoyWeightsList_getElem_zero k counts γ i.1 hiD (by rw [← hM_eq]; exact i.2)]
  have hv_le_vstar : ∀ i : Fin M, v i ≤ vstar := by
    intro i
    by_cases hiD : i.1 < D
    · obtain ⟨ℓ, _, h1, h2⟩ := exists_block_of_lt_offset counts s le_rfl i.1 hiD
      rw [show v i = γ ℓ from decoyWeightsList_getElem_block k counts γ ℓ i.1 h1 h2]
      exact hγ_le_vstar ℓ
    · push Not at hiD
      rw [show v i = 0 from
        decoyWeightsList_getElem_zero k counts γ i.1 hiD (by rw [← hM_eq]; exact i.2)]
      exact hvstar.le
  -- Sum of weights equals `∑ ℓ, counts ℓ * γ ℓ ≤ k * vstar`.
  have hsum_block : ∀ r ≤ s,
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < blockOffset counts r), v i =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < r), (counts ℓ : ℝ) * γ ℓ := by
    intro r
    induction r with
    | zero => intro _; simp [blockOffset]
    | succ r ih =>
      intro hr
      have hrs : r < s := hr
      have hstep_off : blockOffset counts (r + 1) = blockOffset counts r + counts ⟨r, hrs⟩ :=
        blockOffset_succ_eq counts hrs
      have hsplit_i : Finset.univ.filter (fun i : Fin M => i.1 < blockOffset counts (r + 1)) =
          Finset.univ.filter (fun i : Fin M => i.1 < blockOffset counts r) ∪
          Finset.univ.filter (fun i : Fin M =>
            blockOffset counts r ≤ i.1 ∧ i.1 < blockOffset counts (r + 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      have hdisj_i : Disjoint
          (Finset.univ.filter (fun i : Fin M => i.1 < blockOffset counts r))
          (Finset.univ.filter (fun i : Fin M =>
            blockOffset counts r ≤ i.1 ∧ i.1 < blockOffset counts (r + 1))) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hblk_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin M =>
            blockOffset counts r ≤ i.1 ∧ i.1 < blockOffset counts (r + 1)), v i =
          (counts ⟨r, hrs⟩ : ℝ) * γ ⟨r, hrs⟩ := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin M =>
              blockOffset counts r ≤ i.1 ∧ i.1 < blockOffset counts (r + 1)),
            v i = γ ⟨r, hrs⟩ := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact decoyWeightsList_getElem_block k counts γ ⟨r, hrs⟩ i.1 hi.1 hi.2
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hle_M : blockOffset counts (r + 1) ≤ M := by
          have := blockOffset_mono counts (show r + 1 ≤ s by omega); omega
        have hcard := card_filter_fin_Ico (M := M) (a := blockOffset counts r)
          (b := blockOffset counts (r + 1)) (by omega) hle_M
        have hdiff : blockOffset counts (r + 1) - blockOffset counts r = counts ⟨r, hrs⟩ := by
          omega
        rw [hcard, hdiff]
      have hsplit_ℓ : Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < r + 1) =
          insert ⟨r, hrs⟩ (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < r)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit_i, Finset.sum_union hdisj_i, ih hrs.le, hblk_sum, hsplit_ℓ,
        Finset.sum_insert (by simp)]
      ring
  have hv_sum_le : ∑ i : Fin M, v i ≤ (k : ℝ) * vstar := by
    have hsplit : ∑ i : Fin M, v i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < D), v i := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin M => i.1 < D) Finset.univ)]
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact decoyWeightsList_getElem_zero k counts γ i.1 hnot (by rw [← hM_eq]; exact i.2)
    rw [hsplit, hsum_block s le_rfl]
    have hrem := blockRem_sum_eq k vstar γ (r := s) le_rfl
    have hrem_nn := blockRem_nonneg hk hvstar hγ_pos s
    linarith
  let order : List (Fin k ⊕ Fin M) := (List.finRange M).map Sum.inr ++ (List.finRange k).map Sum.inl
  have horder_nodup : order.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange M).map Sum.inr_injective,
      (List.nodup_finRange k).map Sum.inl_injective, ?_⟩
    intro x hx y hy
    rw [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; simp
  have horder_univ : order.toFinset = Finset.univ := by
    ext x
    simp only [order, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_finRange, true_and, Finset.mem_univ, iff_true]
    cases x with
    | inl j => exact Or.inr ⟨j, rfl⟩
    | inr i => exact Or.inl ⟨i, rfl⟩
  let f := advObj k M vstar v
  have hf_subm : IsSubmodular f := advObj_isSubmodular hk hvstar hv_nonneg
  have hf_mono : Monotone f := advObj_monotone hk hvstar hv_nonneg hv_sum_le
  have hf_empty : f ∅ = 0 := advObj_empty k M vstar v
  have hf_opt : optVal f Finset.univ k = (k : ℝ) * vstar :=
    advObj_optVal hk hvstar hv_nonneg hv_sum_le
  refine ⟨M, v, order, horder_nodup, horder_univ, hf_subm, hf_mono, hf_empty, hf_opt, ?_⟩
  -- Step 1: Any threshold `τ > vstar` is a no-op on `f`.
  have hnoop_gt : ∀ (G : Finset (Fin k ⊕ Fin M)) {τ : ℝ}, vstar < τ →
      thresholdGreedy f k order G τ = G := by
    intro G τ hτ
    refine thresholdGreedy_eq_self_of_lt k order G τ fun e _ => ?_
    by_cases he : e ∈ G
    · rw [marginalGain_of_mem he]; linarith
    · cases e with
      | inl j =>
        rw [advObj_marginalGain_inl vstar v he]
        have hS0 : 0 ≤ advSVal v G := Finset.sum_nonneg fun i _ => hv_nonneg i
        have hdiv : 0 ≤ advSVal v G / ((k : ℝ) * vstar) := by positivity
        nlinarith
      | inr i =>
        rw [advObj_marginalGain_inr hk hvstar v he]
        have hO0 : 0 ≤ (advOCard G : ℝ) / (k : ℝ) := by positivity
        nlinarith [hv_nonneg i, hv_le_vstar i]
  have hfold_filter : ∀ (ts : List ℝ) (G : Finset (Fin k ⊕ Fin M)),
      ts.foldl (fun G' τ => thresholdGreedy f k order G' τ) G =
      (ts.filter (fun τ => @decide (τ ≤ vstar) (Classical.dec _))).foldl
        (fun G' τ => thresholdGreedy f k order G' τ) G := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons τ rest ih =>
      intro G
      rw [List.foldl_cons, List.filter_cons]
      by_cases hτ : τ ≤ vstar
      · simp only [decide_eq_true_eq, hτ, ↓reduceIte, List.foldl_cons]; exact ih _
      · push Not at hτ
        simp only [decide_eq_true_eq, not_le.mpr hτ, ↓reduceIte]
        rw [hnoop_gt G hτ]; exact ih G
  have hrounds_β : thresholdGreedyRounds f k order raw = thresholdGreedyRounds f k order β :=
    hfold_filter raw ∅
  -- Step 2: Trace `thresholdGreedyRounds` through `γList`.
  have hsplit_order : ∀ r ≤ s,
      order =
        ((List.finRange M).filter (fun i => decide (i.1 < blockOffset counts r))).map Sum.inr ++
        ((List.finRange M).filter (fun i => decide (blockOffset counts r ≤ i.1))).map Sum.inr ++
        (List.finRange k).map Sum.inl := by
    intro r _
    dsimp only [order]
    rw [← List.map_append, ← finRange_filter_split M (blockOffset counts r)]
  have hinv : ∀ r ≤ s,
      let G := thresholdGreedyRounds f k order (γList.take r)
      G.card ≤ k ∧
      (∀ x ∈ G, ∃ i : Fin M, x = Sum.inr i ∧ i.1 < blockOffset counts r) ∧
      (G.card < k → ∀ i : Fin M, i.1 < blockOffset counts r → Sum.inr i ∈ G) := by
    intro r
    induction r with
    | zero => intro _; simp [blockOffset]
    | succ r ih =>
      intro hr
      have hrs : r < s := hr
      obtain ⟨hG_card, hG_sub, hG_full⟩ := ih hrs.le
      set G := thresholdGreedyRounds f k order (γList.take r)
      have htake : γList.take (r + 1) = γList.take r ++ [γ ⟨r, hrs⟩] := by
        rw [List.take_succ_eq_append_getElem hrs]; rfl
      have hG_next : thresholdGreedyRounds f k order (γList.take (r + 1)) =
          thresholdGreedy f k order G (γ ⟨r, hrs⟩) := by
        rw [htake, thresholdGreedyRounds_append]; rfl
      rw [hG_next]
      let pref : List (Fin k ⊕ Fin M) :=
        ((List.finRange M).filter (fun i => decide (i.1 < blockOffset counts r))).map Sum.inr
      let blk : List (Fin k ⊕ Fin M) := ((List.finRange M).filter (fun i =>
        decide (blockOffset counts r ≤ i.1) &&
          decide (i.1 < blockOffset counts (r + 1)))).map Sum.inr
      let suf : List (Fin k ⊕ Fin M) := ((List.finRange M).filter (fun i =>
        decide (blockOffset counts (r + 1) ≤ i.1))).map Sum.inr
      let Olist : List (Fin k ⊕ Fin M) := (List.finRange k).map Sum.inl
      have hstep_off : blockOffset counts (r + 1) = blockOffset counts r + counts ⟨r, hrs⟩ :=
        blockOffset_succ_eq counts hrs
      have horder_4 : order = pref ++ blk ++ suf ++ Olist := by
        rw [hsplit_order r hrs.le,
          finRange_filter_ge_split M (blockOffset counts r) (blockOffset counts (r + 1)) (by omega),
          List.map_append]
        simp [pref, blk, suf, Olist, List.append_assoc]
      rw [horder_4, thresholdGreedy_append, thresholdGreedy_append, thresholdGreedy_append]
      have h1 : thresholdGreedy f k pref G (γ ⟨r, hrs⟩) = G := by
        rcases hG_card.eq_or_lt with hfull | hlt
        · exact thresholdGreedy_eq_of_card_ge f pref hfull.ge _
        · refine thresholdGreedy_eq_self_of_mem f k pref G _ fun x hx => ?_
          rw [List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
          exact hG_full hlt i (by simpa using (List.mem_filter.mp hi).2)
      rw [h1]
      have hblk_spec := thresholdGreedy_insert_block (f := f) (k := k) (τ := γ ⟨r, hrs⟩)
        blk G hG_card (fun G' _ hG'sub e he heG' => by
          rw [List.mem_map] at he; obtain ⟨i, hi, rfl⟩ := he
          have hi' : blockOffset counts r ≤ i.1 ∧ i.1 < blockOffset counts (r + 1) := by
            simpa using (List.mem_filter.mp hi).2
          have hnoO : advOCard G' = 0 := by
            unfold advOCard
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ hmem
            rcases Finset.mem_union.mp (hG'sub hmem) with h1 | h2
            · obtain ⟨_, hEq, _⟩ := hG_sub _ h1; cases hEq
            · have h2' := List.mem_toFinset.mp h2
              rw [List.mem_map] at h2'; obtain ⟨_, _, hEq⟩ := h2'; cases hEq
          rw [advObj_marginalGain_inr hk hvstar v heG', hnoO, Nat.cast_zero, zero_div, sub_zero,
            mul_one, show v i = γ ⟨r, hrs⟩ from
              decoyWeightsList_getElem_block k counts γ ⟨r, hrs⟩ i.1 hi'.1 hi'.2])
      set G₁ := thresholdGreedy f k blk G (γ ⟨r, hrs⟩)
      obtain ⟨hG_sub_G1, hG1_sub_u, hG1_card, hG1_blk_full⟩ := hblk_spec
      have hG1_sub : ∀ x ∈ G₁, ∃ i : Fin M, x = Sum.inr i ∧ i.1 < blockOffset counts (r + 1) := by
        intro x hx
        rcases Finset.mem_union.mp (hG1_sub_u hx) with h1 | h2
        · obtain ⟨i, rfl, hi⟩ := hG_sub x h1
          exact ⟨i, rfl, by omega⟩
        · have h2' := List.mem_toFinset.mp h2
          rw [List.mem_map] at h2'; obtain ⟨i, hi, rfl⟩ := h2'
          have hi' : blockOffset counts r ≤ i.1 ∧ i.1 < blockOffset counts (r + 1) := by
            simpa using (List.mem_filter.mp hi).2
          exact ⟨i, rfl, hi'.2⟩
      have hG1_noO : advOCard G₁ = 0 := by
        unfold advOCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hmem; obtain ⟨_, hEq, _⟩ := hG1_sub _ hmem; cases hEq
      have h2 : thresholdGreedy f k suf G₁ (γ ⟨r, hrs⟩) = G₁ := by
        rcases hG1_card.eq_or_lt with hfull | _
        · exact thresholdGreedy_eq_of_card_ge f suf hfull.ge _
        · refine thresholdGreedy_eq_self_of_lt k suf G₁ _ fun x hx => ?_
          rw [List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
          have hi' : blockOffset counts (r + 1) ≤ i.1 := by simpa using (List.mem_filter.mp hi).2
          have hi_not : Sum.inr i ∉ G₁ := fun hmem => by
            obtain ⟨i', hEq, hlt⟩ := hG1_sub _ hmem; cases hEq; omega
          rw [advObj_marginalGain_inr hk hvstar v hi_not, hG1_noO, Nat.cast_zero, zero_div,
            sub_zero, mul_one]
          by_cases hiD : i.1 < D
          · obtain ⟨j, _, hj1, hj2⟩ := exists_block_of_lt_offset counts s le_rfl i.1 hiD
            rw [show v i = γ j from decoyWeightsList_getElem_block k counts γ j i.1 hj1 hj2]
            have hrj : r < j.1 := by
              by_contra hle
              have hj_le : j.1 + 1 ≤ r + 1 := Nat.succ_le_succ (not_lt.mp hle)
              have hmono := blockOffset_mono counts hj_le
              omega
            have hcnt_pos : 0 < counts j := by
              have : blockOffset counts (j.1 + 1) = blockOffset counts j.1 + counts j :=
                blockOffset_succ_eq counts j.2
              omega
            exact block_strict_threshold hk hγ_pos (ℓ := ⟨r, hrs⟩) (j := j) hrj hcnt_pos
          · push Not at hiD
            rw [show v i = 0 from
              decoyWeightsList_getElem_zero k counts γ i.1 hiD (by rw [← hM_eq]; exact i.2)]
            exact hγ_pos ⟨r, hrs⟩
      rw [h2]
      have h3 : thresholdGreedy f k Olist G₁ (γ ⟨r, hrs⟩) = G₁ := by
        rcases hG1_card.eq_or_lt with hfull | hlt
        · exact thresholdGreedy_eq_of_card_ge f Olist hfull.ge _
        · have hG1_all_lt : ∀ i : Fin M, i.1 < blockOffset counts (r + 1) → Sum.inr i ∈ G₁ := by
            intro i hi
            by_cases hir : i.1 < blockOffset counts r
            · exact hG_sub_G1 (hG_full ((Finset.card_le_card hG_sub_G1).trans_lt hlt) i hir)
            · push Not at hir
              refine hG1_blk_full hlt (Sum.inr i) ?_
              rw [List.mem_map]
              exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hir, hi]⟩, rfl⟩
          have hSVal_eq : advSVal v G₁ = (k : ℝ) * vstar - blockRem k vstar γ (r + 1) := by
            have hfilt : Finset.univ.filter (fun i : Fin M => Sum.inr i ∈ G₁) =
                Finset.univ.filter (fun i : Fin M => i.1 < blockOffset counts (r + 1)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hm => by obtain ⟨i', hEq, hi'⟩ := hG1_sub _ hm; cases hEq; exact hi',
                hG1_all_lt i⟩
            unfold advSVal
            rw [hfilt, hsum_block (r + 1) hr]
            linarith [blockRem_sum_eq k vstar γ hr]
          refine thresholdGreedy_eq_self_of_lt k Olist G₁ _ fun x hx => ?_
          rw [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx
          have hj_not : Sum.inl j ∉ G₁ := fun hm => by obtain ⟨_, hEq, _⟩ := hG1_sub _ hm; cases hEq
          rw [advObj_marginalGain_inl vstar v hj_not, hSVal_eq]
          have hrem_lt := blockRem_lt k vstar hγ_pos hrs
          have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          have hcalc : (1 - ((k : ℝ) * vstar - blockRem k vstar γ (r + 1)) / ((k : ℝ) * vstar)) *
              vstar = blockRem k vstar γ (r + 1) / (k : ℝ) := by
            field_simp [hk0.ne', hvstar.ne']; ring
          rw [hcalc, div_lt_iff₀ hk0]
          linarith
      rw [h3]
      refine ⟨hG1_card, hG1_sub, fun hlt i hi => ?_⟩
      by_cases hir : i.1 < blockOffset counts r
      · exact hG_sub_G1 (hG_full ((Finset.card_le_card hG_sub_G1).trans_lt hlt) i hir)
      · push Not at hir
        refine hG1_blk_full hlt (Sum.inr i) ?_
        rw [List.mem_map]
        exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hir, hi]⟩, rfl⟩
  -- Step 3: After `γList`, any remaining thresholds `≤ 0` in `β` do not increase `f(G)`.
  obtain ⟨hGs_card, hGs_sub, hGs_full⟩ := hinv s le_rfl
  set Gs := thresholdGreedyRounds f k order γList
  have htake_s : γList.take s = γList := List.take_length
  rw [htake_s] at hGs_card hGs_sub hGs_full
  have hGs_noO : advOCard Gs = 0 := by
    unfold advOCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hmem; obtain ⟨_, hEq, _⟩ := hGs_sub _ hmem; cases hEq
  have hβ_split : β = γList ++ β.dropWhile pPos := (List.takeWhile_append_dropWhile ..).symm
  have hf_final_eq : f (thresholdGreedyRounds f k order β) = f Gs := by
    rw [hβ_split, thresholdGreedyRounds_append]
    cases hdw : β.dropWhile pPos with
    | nil => rfl
    | cons τ₀ rest =>
      have hτ0_le : τ₀ ≤ 0 := by
        have hlen_pos : 0 < (β.dropWhile pPos).length := by rw [hdw]; simp
        have hnot := List.dropWhile_get_zero_not (p := pPos) β hlen_pos
        have hget : (β.dropWhile pPos).get ⟨0, hlen_pos⟩ = τ₀ := by simp [hdw]
        rw [hget] at hnot
        simp only [pPos, decide_eq_true_eq, not_lt] at hnot
        exact hnot
      rw [List.foldl_cons]
      rcases hGs_card.eq_or_lt with hfull | hlt
      · rw [thresholdGreedy_eq_of_card_ge f order hfull.ge τ₀,
          thresholdGreedy_foldl_eq_of_card_ge f k order rest Gs hfull.ge]
      · let prefD : List (Fin k ⊕ Fin M) :=
          ((List.finRange M).filter (fun i => decide (i.1 < D))).map Sum.inr
        let zeros : List (Fin k ⊕ Fin M) :=
          ((List.finRange M).filter (fun i => decide (D ≤ i.1))).map Sum.inr
        let Olist : List (Fin k ⊕ Fin M) := (List.finRange k).map Sum.inl
        have hstep_τ0 : thresholdGreedy f k order Gs τ₀ =
            thresholdGreedy f k Olist
              (thresholdGreedy f k zeros (thresholdGreedy f k prefD Gs τ₀) τ₀) τ₀ := by
          have hord : order = prefD ++ zeros ++ Olist := hsplit_order s le_rfl
          rw [hord, thresholdGreedy_append, thresholdGreedy_append]
        change f (rest.foldl (fun G τ => thresholdGreedy f k order G τ)
          (thresholdGreedy f k order Gs τ₀)) = f Gs
        rw [hstep_τ0]
        have hprefD : thresholdGreedy f k prefD Gs τ₀ = Gs := by
          refine thresholdGreedy_eq_self_of_mem f k prefD Gs τ₀ fun x hx => ?_
          rw [List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
          exact hGs_full hlt i (by simpa [D] using (List.mem_filter.mp hi).2)
        rw [hprefD]
        have hzeros := thresholdGreedy_insert_block (f := f) (k := k) (τ := τ₀)
          zeros Gs hGs_card (fun G' _ _ x hx hxG' => by
            rw [List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
            have hiD : D ≤ i.1 := by simpa [D] using (List.mem_filter.mp hi).2
            rw [advObj_marginalGain_inr hk hvstar v hxG', show v i = 0 from
              decoyWeightsList_getElem_zero k counts γ i.1 hiD (by rw [← hM_eq]; exact i.2),
              zero_mul]
            exact hτ0_le)
        set Gz := thresholdGreedy f k zeros Gs τ₀
        obtain ⟨hGs_sub_Gz, hGz_sub_u, hGz_card_le, hGz_full⟩ := hzeros
        have hGz_card_eq : Gz.card = k := by
          by_contra hne
          have hlt' : Gz.card < k := lt_of_le_of_ne hGz_card_le hne
          have hzeros_card : zeros.toFinset.card = k := by
            have hnodup : zeros.Nodup :=
              ((List.nodup_finRange M).sublist List.filter_sublist).map Sum.inr_injective
            rw [List.toFinset_card_of_nodup hnodup, List.length_map]
            have hlen : ((List.finRange M).filter (fun i => decide (D ≤ i.1))).length =
                (Finset.univ.filter (fun i : Fin M => D ≤ i.1 ∧ i.1 < M)).card := by
              rw [← List.toFinset_card_of_nodup
                ((List.nodup_finRange M).sublist List.filter_sublist)]
              congr 1; ext i; simp
            rw [hlen, card_filter_fin_Ico (by omega) le_rfl]; omega
          have hsub_z : zeros.toFinset ⊆ Gz := fun x hx => hGz_full hlt' x (List.mem_toFinset.mp hx)
          have hle := Finset.card_le_card hsub_z
          omega
        rw [thresholdGreedy_eq_of_card_ge f Olist hGz_card_eq.ge τ₀,
          thresholdGreedy_foldl_eq_of_card_ge f k order rest Gz hGz_card_eq.ge]
        have hGz_noO : advOCard Gz = 0 := by
          unfold advOCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hmem
          rcases Finset.mem_union.mp (hGz_sub_u hmem) with h1 | h2
          · obtain ⟨_, hEq, _⟩ := hGs_sub _ h1; cases hEq
          · have h2' := List.mem_toFinset.mp h2
            rw [List.mem_map] at h2'; obtain ⟨_, _, hEq⟩ := h2'; cases hEq
        have hSVal_eq : advSVal v Gz = advSVal v Gs := by
          unfold advSVal
          have hsub_f : Finset.univ.filter (fun i : Fin M => Sum.inr i ∈ Gs) ⊆
              Finset.univ.filter (fun i : Fin M => Sum.inr i ∈ Gz) := fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hGs_sub_Gz hi
          rw [← Finset.sum_subset hsub_f]
          intro i hi hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
          rcases Finset.mem_union.mp (hGz_sub_u hi) with h1 | h2
          · exact absurd h1 hnot
          · have h2' := List.mem_toFinset.mp h2
            rw [List.mem_map] at h2'; obtain ⟨i', hi', hEq⟩ := h2'; cases hEq
            exact decoyWeightsList_getElem_zero k counts γ i.1
              (by simpa [D] using (List.mem_filter.mp hi').2) (by rw [← hM_eq]; exact i.2)
        dsimp only [f]; unfold advObj; rw [hGz_noO, hGs_noO, hSVal_eq]
  change f (thresholdGreedyRounds f k order raw) ≤
    (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t + (t : ℝ) / (k : ℝ)) * optVal f Finset.univ k
  rw [hrounds_β, hf_final_eq, hf_opt]
  -- Step 4: Bound `f Gs = ∑ ℓ, n'_ℓ * γ ℓ` using AM-GM (`amgm_threshold_bound`).
  have hfGs_eq : f Gs = advSVal v Gs := by dsimp only [f]; unfold advObj; rw [hGs_noO]; simp
  rw [hfGs_eq]
  let n' : Fin s → ℕ := fun ℓ =>
    (Finset.univ.filter (fun i : Fin M =>
      Sum.inr i ∈ Gs ∧ blockOffset counts ℓ.1 ≤ i.1 ∧ i.1 < blockOffset counts (ℓ.1 + 1))).card
  have hn'_le_counts : ∀ ℓ : Fin s, n' ℓ ≤ counts ℓ := by
    intro ℓ
    have hstep_off : blockOffset counts (ℓ.1 + 1) = blockOffset counts ℓ.1 + counts ℓ :=
      blockOffset_succ_eq counts ℓ.2
    have hle_M : blockOffset counts (ℓ.1 + 1) ≤ M := by
      have := blockOffset_mono counts (show ℓ.1 + 1 ≤ s by omega); omega
    calc n' ℓ ≤ (Finset.univ.filter (fun i : Fin M =>
            blockOffset counts ℓ.1 ≤ i.1 ∧ i.1 < blockOffset counts (ℓ.1 + 1))).card :=
          Finset.card_le_card fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      _ = counts ℓ := by
          rw [card_filter_fin_Ico (a := blockOffset counts ℓ.1)
            (b := blockOffset counts (ℓ.1 + 1)) (by omega) hle_M, hstep_off]
          omega
  have hdisj_blocks : ∀ ℓ₁ ∈ (Finset.univ : Finset (Fin s)),
      ∀ ℓ₂ ∈ (Finset.univ : Finset (Fin s)), ℓ₁ ≠ ℓ₂ → Disjoint
        (Finset.univ.filter (fun i : Fin M =>
          Sum.inr i ∈ Gs ∧ blockOffset counts ℓ₁.1 ≤ i.1 ∧ i.1 < blockOffset counts (ℓ₁.1 + 1)))
        (Finset.univ.filter (fun i : Fin M =>
          Sum.inr i ∈ Gs ∧ blockOffset counts ℓ₂.1 ≤ i.1 ∧
            i.1 < blockOffset counts (ℓ₂.1 + 1))) := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := blockOffset_mono counts (show ℓ₁.1 + 1 ≤ ℓ₂.1 by omega); omega
    · have := blockOffset_mono counts (show ℓ₂.1 + 1 ≤ ℓ₁.1 by omega); omega
  have hsum_n'_le_k : ∑ ℓ : Fin s, n' ℓ ≤ k := by
    rw [← Finset.card_biUnion hdisj_blocks]
    have hsub_Gs : (Finset.univ.biUnion fun ℓ : Fin s =>
        Finset.univ.filter (fun i : Fin M =>
          Sum.inr i ∈ Gs ∧ blockOffset counts ℓ.1 ≤ i.1 ∧
            i.1 < blockOffset counts (ℓ.1 + 1))).card ≤
        Gs.card := by
      rw [← Finset.card_image_of_injective _ (Sum.inr_injective (α := Fin k))]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ℓ, _, hℓ⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hℓ).2.1
    exact hsub_Gs.trans hGs_card
  have hSVal_blocks : advSVal v Gs = ∑ ℓ : Fin s, (n' ℓ : ℝ) * γ ℓ := by
    have hbi : Finset.univ.filter (fun i : Fin M => Sum.inr i ∈ Gs) =
        Finset.univ.biUnion (fun ℓ : Fin s =>
          Finset.univ.filter (fun i : Fin M =>
            Sum.inr i ∈ Gs ∧ blockOffset counts ℓ.1 ≤ i.1 ∧
              i.1 < blockOffset counts (ℓ.1 + 1))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hmem
        obtain ⟨i', hEq, hiD⟩ := hGs_sub _ hmem; cases hEq
        obtain ⟨ℓ, _, h1, h2⟩ := exists_block_of_lt_offset counts s le_rfl i.1 hiD
        exact ⟨ℓ, hmem, h1, h2⟩
      · rintro ⟨_, hmem, _, _⟩; exact hmem
    unfold advSVal
    rw [hbi, Finset.sum_biUnion hdisj_blocks]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin M =>
          Sum.inr i ∈ Gs ∧ blockOffset counts ℓ.1 ≤ i.1 ∧ i.1 < blockOffset counts (ℓ.1 + 1)),
        v i = γ ℓ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact decoyWeightsList_getElem_block k counts γ ℓ i.1 hi.2.1 hi.2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hSVal_blocks]
  let m : Fin s → ℝ := fun ℓ =>
    min (n' ℓ : ℝ) (((if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar) / γ ℓ - 1) * (k : ℝ))
  have hm0 : ∀ ℓ : Fin s, 0 ≤ m ℓ := by
    intro ℓ
    refine le_min (Nat.cast_nonneg _) ?_
    have hdiv : 1 ≤ (if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar) / γ ℓ :=
      (one_le_div (hγ_pos ℓ)).mpr (hγ_le_prev ℓ)
    exact mul_nonneg (by linarith) (Nat.cast_nonneg k)
  have hm_sum : ∑ ℓ : Fin s, m ℓ ≤ (k : ℝ) := by
    calc ∑ ℓ : Fin s, m ℓ ≤ ∑ ℓ : Fin s, (n' ℓ : ℝ) := Finset.sum_le_sum fun ℓ _ => min_le_left _ _
      _ ≤ (k : ℝ) := by exact_mod_cast hsum_n'_le_k
  have hn'_le_m_add : ∀ ℓ : Fin s, (n' ℓ : ℝ) ≤ m ℓ + 1 := by
    intro ℓ; dsimp only [m]
    rcases le_total (n' ℓ : ℝ)
        (((if h : 0 < ℓ.1 then γ ⟨ℓ.1 - 1, by omega⟩ else vstar) / γ ℓ - 1) * (k : ℝ)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      exact (by exact_mod_cast hn'_le_counts ℓ : (n' ℓ : ℝ) ≤ (counts ℓ : ℝ)).trans
        (blockCount_le_ub hk hγ_pos hγ_le_prev ℓ)
  have hamgm := amgm_threshold_bound ht hs_le_t hk hvstar hγ_pos hm0 (fun _ => min_le_right _ _)
    hm_sum
  have herr : ∑ ℓ : Fin s, γ ℓ ≤ (t : ℝ) * vstar := by
    calc ∑ ℓ : Fin s, γ ℓ ≤ ∑ _ℓ : Fin s, vstar := Finset.sum_le_sum fun ℓ _ => hγ_le_vstar ℓ
      _ = (s : ℝ) * vstar := by simp
      _ ≤ (t : ℝ) * vstar := mul_le_mul_of_nonneg_right (by exact_mod_cast hs_le_t) hvstar.le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  calc ∑ ℓ : Fin s, (n' ℓ : ℝ) * γ ℓ
      ≤ ∑ ℓ : Fin s, (m ℓ + 1) * γ ℓ :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_right (hn'_le_m_add ℓ) (hγ_pos ℓ).le
    _ = (∑ ℓ : Fin s, m ℓ * γ ℓ) + ∑ ℓ : Fin s, γ ℓ := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    _ ≤ (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t) * ((k : ℝ) * vstar) + (t : ℝ) * vstar :=
        add_le_add hamgm herr
    _ = (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t + (t : ℝ) / (k : ℝ)) * ((k : ℝ) * vstar) := by
        field_simp [hk_ne]

/-- **Theorem (Optimality of the choice of thresholds)** (`main.tex:311-335`):
For any `t ≥ 1`, any `vstar > 0`, any non-increasing threshold schedule `α : Fin t → ℝ`, and
any `ε > 0`, there exists a cardinality `k ≥ 1`, a finite ground set `Fin k ⊕ Fin M` (with
ordering `order`), and a monotone submodular function `f` with `f ∅ = 0` and `OPT > 0` such
that the `t`-threshold greedy algorithm achieves strictly less than
`(1 - (1 - 1 / (t + 1))^t + ε) * OPT`. -/
theorem threshold_optimality {t : ℕ} (ht : 0 < t) {vstar : ℝ} (hvstar : 0 < vstar)
    {α : Fin t → ℝ} (hanti : Antitone α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k M : ℕ) (v : Fin M → ℝ) (order : List (Fin k ⊕ Fin M)),
      0 < k ∧ order.Nodup ∧ order.toFinset = Finset.univ ∧
      IsSubmodular (advObj k M vstar v) ∧ Monotone (advObj k M vstar v) ∧
      advObj k M vstar v ∅ = 0 ∧
      0 < optVal (advObj k M vstar v) Finset.univ k ∧
      advObj k M vstar v (thresholdGreedyRounds (advObj k M vstar v) k order (List.ofFn α)) <
        (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t + ε) *
          optVal (advObj k M vstar v) Finset.univ k := by
  let k : ℕ := Nat.floor ((t : ℝ) / ε) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk_gt : (t : ℝ) / ε < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
  have htk_lt : (t : ℝ) / (k : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hk)]
    have := (div_lt_iff₀ hε).mp hk_gt
    linarith
  obtain ⟨M, v, order, hnodup, huniv, hsubm, hmono, hempty, hopt, hbound⟩ :=
    threshold_optimality_finite ht hk hvstar hanti
  have hopt_pos : 0 < optVal (advObj k M vstar v) Finset.univ k := by rw [hopt]; positivity
  refine ⟨k, M, v, order, hk, hnodup, huniv, hsubm, hmono, hempty, hopt_pos, ?_⟩
  exact hbound.trans_lt (mul_lt_mul_of_pos_right (by linarith) hopt_pos)

end Papers.arxiv_1810_01489
