/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization

import Mathlib.Data.Int.ModEq
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Space-Filling Tent Map Constructions for Increasing Noise Dimension (Section 2.1 & Appendix A.1)

This module formalizes the iterated tent-map constructions from Section 2.1 and Appendix A.1 of
`arXiv:1810.11158v1`:

- **Definition A.1** (`tentMap`): the `k`-piece tent map `t_k : [0, 1] → [0, 1]`, its ReLU
  representation `t_k(x) = σ(k x) + ∑_{i=1}^{k-1} 2 (-1)^i σ(k x - i)` (`tentMap_eq_relu_sum`),
  and the composition identity `t_j (t_k x) = t_{j * k} x` (`tentMap_comp`).
- **Lemma A.1** (`iteratedTentMap_wasserstein1_le`): the multi-frequency tent map
  `f : [0, 1]^n → [0, 1]^d` achieves `W(f # U([0, 1]^n), U([0, 1]^d)) ≤ √d / k`, proved via an
  explicit base-`k` Gray-code bijection between the `k^d` input and output subcubes.
- **Theorem 2.2** (`multidtentmapconstruction`) and **Theorem 2.1** (`onedtentmapconstruction`):
  explicit ReLU neural networks with `L` hidden layers and at most `N` hidden nodes realizing the
  iterated tent-map construction and achieving the Wasserstein-1 upper bounds of Equations (2.1)
  and Theorem 2.2.
-/

public section

noncomputable section

open MeasureTheory Set Finset Real Function
open scoped ENNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 1. Definition A.1: The `k`-Piece Tent Map -/

/-- **Definition A.1**: The `k`-piece tent map `t_k : ℝ → ℝ` (used on `[0, 1]`). -/
def tentMap (k : ℕ) (x : ℝ) : ℝ :=
  let m : ℤ := ⌊(k : ℝ) * x⌋
  if Even m then (k : ℝ) * x - (m : ℝ) else 1 - (k : ℝ) * x + (m : ℝ)

lemma tentMap_zero (x : ℝ) : tentMap 0 x = 0 := by
  simp [tentMap]

lemma tentMap_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tentMap 1 x = x := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · unfold tentMap
    have hodd : ¬ Even (1 : ℤ) := by decide
    simp [hodd]
  · have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, hlt⟩
    unfold tentMap
    simp [hfl]

lemma tentMap_mem_Icc (k : ℕ) (x : ℝ) : tentMap k x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tentMap
  dsimp only
  have hle : (⌊(k : ℝ) * x⌋ : ℝ) ≤ (k : ℝ) * x := Int.floor_le _
  have hlt : (k : ℝ) * x < (⌊(k : ℝ) * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  split_ifs <;> constructor <;> linarith

/-- ReLU linear-combination weight for the `j`-th neuron of the `k`-piece tent map (`1` at `j = 0`,
`2 * (-1)^j` for `1 ≤ j < k`). -/
def tentReadoutWeight (j : ℕ) : ℝ :=
  if j = 0 then 1 else 2 * (-1 : ℝ) ^ j

private lemma alternating_tent_sum :
    ∀ (m : ℕ) (u : ℝ),
      u + ∑ i ∈ Finset.Ico 1 (m + 1), 2 * (-1 : ℝ) ^ i * (u - (i : ℝ)) =
        if Even m then u - (m : ℝ) else 1 - u + (m : ℝ)
  | 0, u => by simp
  | m + 1, u => by
    have hico : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hico, Finset.sum_insert hnotmem]
    have ih := alternating_tent_sum m u
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
      have hpow : (-1 : ℝ) ^ (m + 1) = -1 := by
        obtain ⟨q, rfl⟩ := hm
        rw [pow_add, pow_one]
        have : (-1 : ℝ) ^ (q + q) = 1 := by
          rw [show q + q = 2 * q by ring, pow_mul]; norm_num
        rw [this]; ring
      simp only [hm, hm1, ↓reduceIte] at ih ⊢
      push_cast
      rw [hpow]
      linarith
    · have hm1 : Even (m + 1) := by rwa [Nat.even_add_one]
      have hpow : (-1 : ℝ) ^ (m + 1) = 1 := by
        obtain ⟨q, hq⟩ := hm1
        rw [hq, show q + q = 2 * q by ring, pow_mul]; norm_num
      simp only [hm, hm1, ↓reduceIte] at ih ⊢
      push_cast
      rw [hpow]
      linarith

/-- ReLU representation of the `k`-piece tent map (Appendix A.1, line 457):
`t_k(x) = σ(k x) + ∑_{i=1}^{k-1} 2 (-1)^i σ(k x - i)` for all `x ∈ [0, 1]` and `k ≥ 1`. -/
theorem tentMap_eq_relu_sum {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tentMap k x =
      ∑ j : Fin k, tentReadoutWeight j.val * NeuralNetwork.relu ((k : ℝ) * x - (j.val : ℝ)) := by
  have hkx0 : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx.1
  have hkxk : (k : ℝ) * x ≤ (k : ℝ) := by
    calc (k : ℝ) * x ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg k)
      _ = k := mul_one _
  have hfin : ∑ j : Fin k, tentReadoutWeight j.val *
        NeuralNetwork.relu ((k : ℝ) * x - (j.val : ℝ)) =
      (k : ℝ) * x +
        ∑ i ∈ Finset.Ico 1 k, 2 * (-1 : ℝ) ^ i * NeuralNetwork.relu ((k : ℝ) * x - (i : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ tentReadoutWeight j *
      NeuralNetwork.relu ((k : ℝ) * x - (j : ℝ))) k]
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [tentReadoutWeight, ↓reduceIte, one_mul, Nat.cast_zero, sub_zero,
      NeuralNetwork.relu, max_eq_left hkx0]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
    simp [hi0]
  rw [hfin]
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · -- `x = 1`: all terms `i ∈ [1, k - 1]` have `k - i > 0`
    have hfl : ⌊(k : ℝ) * 1⌋ = (k : ℤ) := by simp
    have hsum_eq : ∑ i ∈ Finset.Ico 1 k,
          2 * (-1 : ℝ) ^ i * NeuralNetwork.relu ((k : ℝ) * 1 - (i : ℝ)) =
        ∑ i ∈ Finset.Ico 1 ((k - 1) + 1), 2 * (-1 : ℝ) ^ i * ((k : ℝ) - (i : ℝ)) := by
      have hsub : (k - 1) + 1 = k := by omega
      rw [hsub]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := (Finset.mem_Ico.mp hi).2
      have hpos : (0 : ℝ) ≤ (k : ℝ) - (i : ℝ) := by
        have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik.le
        linarith
      simp [NeuralNetwork.relu, max_eq_left hpos]
    rw [mul_one] at hsum_eq ⊢
    rw [hsum_eq]
    have halt := alternating_tent_sum (k - 1) (k : ℝ)
    rw [halt]
    unfold tentMap
    rw [mul_one, Int.floor_natCast]
    have heven_iff : Even (k : ℤ) ↔ ¬ Even (k - 1) := by
      rw [Int.even_natCast]
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      exact Nat.even_add_one
    by_cases hk_even : Even (k : ℤ)
    · have hkm1 : ¬ Even (k - 1) := heven_iff.mp hk_even
      simp only [hk_even, hkm1, ↓reduceIte, Int.cast_natCast]
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hk
      linarith
    · have hkm1 : Even (k - 1) := by tauto
      simp only [hk_even, hkm1, ↓reduceIte, Int.cast_natCast]
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hk
      linarith
  · -- `0 ≤ x < 1`: let `m = ⌊k * x⌋ < k`
    set m : ℕ := Nat.floor ((k : ℝ) * x)
    have hm_lt : m < k := by
      rw [Nat.floor_lt hkx0]
      calc (k : ℝ) * x < (k : ℝ) * 1 := mul_lt_mul_of_pos_left hx_lt (Nat.cast_pos.mpr (by omega))
        _ = k := mul_one _
    have hm_int : ⌊(k : ℝ) * x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨by
      exact_mod_cast Nat.floor_le hkx0, by
      exact_mod_cast Nat.lt_floor_add_one ((k : ℝ) * x)⟩
    have hm_le : (m : ℝ) ≤ (k : ℝ) * x := Nat.floor_le hkx0
    have hlt_m1 : (k : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsum_split : ∑ i ∈ Finset.Ico 1 k,
          2 * (-1 : ℝ) ^ i * NeuralNetwork.relu ((k : ℝ) * x - (i : ℝ)) =
        ∑ i ∈ Finset.Ico 1 (m + 1), 2 * (-1 : ℝ) ^ i * ((k : ℝ) * x - (i : ℝ)) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico_right (by omega)) ?_ ?_
      · intro i hi
        rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hi
        have him : m + 1 ≤ i := by omega
        have hle0 : (k : ℝ) * x - (i : ℝ) ≤ 0 := by
          have : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast him
          linarith
        simp [NeuralNetwork.relu, max_eq_right hle0]
      · intro i hi
        have him : i ≤ m := by have := (Finset.mem_Ico.mp hi).2; omega
        have hge0 : (0 : ℝ) ≤ (k : ℝ) * x - (i : ℝ) := by
          have : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr him
          linarith
        simp [NeuralNetwork.relu, max_eq_left hge0]
    rw [hsum_split, alternating_tent_sum m ((k : ℝ) * x)]
    unfold tentMap
    dsimp only
    simp only [hm_int, Int.even_natCast, Int.cast_natCast]

/-- Product composition identity for tent maps (Appendix A.1, line 470; Telgarsky 2016):
`t_j (t_k x) = t_{j * k} x` for all `x ∈ [0, 1]`. -/
theorem tentMap_comp (j k : ℕ) {x : ℝ} :
    tentMap j (tentMap k x) = tentMap (j * k) x := by
  by_cases hj0 : j = 0
  · subst hj0; simp [tentMap]
  by_cases hk0 : k = 0
  · subst hk0; simp [tentMap]
  set m : ℤ := ⌊(k : ℝ) * x⌋
  set r : ℝ := (k : ℝ) * x - (m : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
  have hr1 : r < 1 := by
    have := Int.lt_floor_add_one ((k : ℝ) * x); linarith
  have hkx : (k : ℝ) * x = (m : ℝ) + r := by ring
  have hjkx : ((j * k : ℕ) : ℝ) * x = ((j : ℤ) * m : ℤ) + (j : ℝ) * r := by
    push_cast; linear_combination (j : ℝ) * hkx
  by_cases hm : Even m
  · have htk : tentMap k x = r := by simp [tentMap, m, hm, r]
    rw [htk]
    set s : ℤ := ⌊(j : ℝ) * r⌋
    have hfl_jk : ⌊((j * k : ℕ) : ℝ) * x⌋ = (j : ℤ) * m + s := by
      rw [hjkx, Int.floor_eq_iff]
      have hs1 : (s : ℝ) ≤ (j : ℝ) * r := Int.floor_le _
      have hs2 : (j : ℝ) * r < (s : ℝ) + 1 := Int.lt_floor_add_one _
      push_cast; constructor <;> linarith
    have hev : Even ((j : ℤ) * m + s) ↔ Even s := by
      have hjm : Even ((j : ℤ) * m) := hm.mul_left (j : ℤ)
      rw [Int.even_add]
      simp [hjm]
    unfold tentMap
    dsimp only
    rw [hfl_jk]
    simp only [s, hev, hjkx, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    split_ifs <;> ring
  · have htk : tentMap k x = 1 - r := by
      unfold tentMap
      dsimp only
      dsimp only [m] at hm
      simp only [hm, ↓reduceIte]
      dsimp only [m, r]
      ring
    rw [htk]
    by_cases hr_int : ∃ s : ℤ, (j : ℝ) * r = (s : ℝ)
    · obtain ⟨s, hs⟩ := hr_int
      have hfl_jk : ⌊((j * k : ℕ) : ℝ) * x⌋ = (j : ℤ) * m + s := by
        rw [hjkx, hs]
        have : (((j : ℤ) * m : ℤ) : ℝ) + (s : ℝ) = (((j : ℤ) * m + s : ℤ) : ℝ) := by push_cast; rfl
        rw [this, Int.floor_intCast]
      have hfl_j : ⌊(j : ℝ) * (1 - r)⌋ = (j : ℤ) - s := by
        have : (j : ℝ) * (1 - r) = (((j : ℤ) - s : ℤ) : ℝ) := by push_cast; linarith
        rw [this, Int.floor_intCast]
      have hpar : Even ((j : ℤ) - s) ↔ Even ((j : ℤ) * m + s) := by
        have hm_odd : Odd m := Int.not_even_iff_odd.mp hm
        obtain ⟨t, ht⟩ := hm_odd
        rw [ht, Int.even_sub, Int.even_add]
        have hev_jm : Even ((j : ℤ) * (2 * t + 1)) ↔ Even (j : ℤ) := by
          rw [mul_add, mul_one, Int.even_add]
          have h2 : Even ((j : ℤ) * (2 * t)) := ⟨(j : ℤ) * t, by ring⟩
          simp [h2]
        rw [hev_jm]
      unfold tentMap
      dsimp only
      rw [hfl_jk, hfl_j]
      simp only [hpar, hjkx, hs, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      split_ifs <;> linarith
    · set s : ℤ := ⌊(j : ℝ) * r⌋
      have hs_lt : (s : ℝ) < (j : ℝ) * r :=
        lt_of_le_of_ne (Int.floor_le _) fun h ↦ hr_int ⟨s, h.symm⟩
      have hs_gt : (j : ℝ) * r < (s : ℝ) + 1 := Int.lt_floor_add_one _
      have hfl_jk : ⌊((j * k : ℕ) : ℝ) * x⌋ = (j : ℤ) * m + s := by
        rw [hjkx, Int.floor_eq_iff]
        push_cast; constructor <;> linarith
      have hfl_j : ⌊(j : ℝ) * (1 - r)⌋ = (j : ℤ) - s - 1 := by
        rw [Int.floor_eq_iff]
        push_cast; constructor <;> linarith
      have hpar : Even ((j : ℤ) - s - 1) ↔ ¬ Even ((j : ℤ) * m + s) := by
        have hm_odd : Odd m := Int.not_even_iff_odd.mp hm
        obtain ⟨t, ht⟩ := hm_odd
        rw [ht, Int.even_sub, Int.even_sub, Int.even_add]
        have h1 : ¬ Even (1 : ℤ) := by decide
        have hev_jm : Even ((j : ℤ) * (2 * t + 1)) ↔ Even (j : ℤ) := by
          rw [mul_add, mul_one, Int.even_add]
          have h2 : Even ((j : ℤ) * (2 * t)) := ⟨(j : ℤ) * t, by ring⟩
          simp [h2]
        rw [hev_jm]
        tauto
      unfold tentMap
      dsimp only
      rw [hfl_jk, hfl_j]
      simp only [hpar, hjkx, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        Int.cast_one]
      split_ifs <;> ring

/-! ### 2. Lemma A.1: Space-Filling Tent Map Wasserstein Upper Bound -/

/-- The coordinate index equivalence splitting `Fin d` into `n` blocks of sizes `d_part i`. -/
def blockEquiv {n d : ℕ} (d_part : Fin n → ℕ) (hsum : ∑ i : Fin n, d_part i = d) :
    (Σ i : Fin n, Fin (d_part i)) ≃ Fin d :=
  finSigmaFinEquiv.trans (finCongr hsum)

/-- The multi-frequency iterated tent map `f : ℝ^n → ℝ^d` of Lemma A.1, assigning to output
coordinate `(i, e)` the value `t_{k^e}(x_i)`. -/
def iteratedTentMap {n d : ℕ} (k : ℕ) (d_part : Fin n → ℕ)
    (hsum : ∑ i : Fin n, d_part i = d)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun idx ↦
    let p := (blockEquiv d_part hsum).symm idx
    tentMap (k ^ p.2.val) (x p.1)

lemma measurable_tentMap (k : ℕ) : Measurable (tentMap k) := by
  unfold tentMap
  have hfl : Measurable (fun x : ℝ ↦ ⌊(k : ℝ) * x⌋) :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  have hpred : MeasurableSet {x : ℝ | Even ⌊(k : ℝ) * x⌋} :=
    (MeasurableSet.of_discrete (s := {m : ℤ | Even m})).preimage hfl
  exact Measurable.ite hpred
    ((measurable_const.mul measurable_id).sub (measurable_from_top.comp hfl))
    (((measurable_const.sub (measurable_const.mul measurable_id)).add
      (measurable_from_top.comp hfl)))

lemma measurable_iteratedTentMap {n d : ℕ} (k : ℕ) (d_part : Fin n → ℕ)
    (hsum : ∑ i : Fin n, d_part i = d) :
    Measurable (iteratedTentMap k d_part hsum) := by
  unfold iteratedTentMap
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun idx ↦ ?_
  exact (measurable_tentMap _).comp (EuclideanSpace.proj _).continuous.measurable

/-- Base-`k` Gray code mapping an input interval index `a ∈ {0, ..., k^m - 1}` to its `m` base-`k`
output interval indices under `(t_1, t_k, ..., t_{k^{m-1}})`. -/
def grayCode (k m : ℕ) (hk : 1 ≤ k) (a : Fin (k ^ m)) (e : Fin m) : Fin k :=
  let q := a.val / k ^ (m - e.val)
  let r := (a.val / k ^ (m - 1 - e.val)) % k
  if Even q then ⟨r, Nat.mod_lt _ (by omega)⟩
  else ⟨k - 1 - r, by have := Nat.mod_lt (a.val / k ^ (m - 1 - e.val)) (by omega : 0 < k); omega⟩

private lemma grayCode_injective (k m : ℕ) (hk : 1 ≤ k) :
    Function.Injective (grayCode k m hk) := by
  intro a b hab
  suffices hprefix : ∀ t ≤ m, a.val / k ^ (m - t) = b.val / k ^ (m - t) by
    have h0 := hprefix m le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at h0
    exact Fin.ext h0
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    let e : Fin m := ⟨t, by omega⟩
    have heq := congrFun hab e
    have hpow : k ^ (m - t) = k ^ (m - 1 - t) * k := by
      have hsub : m - t = (m - 1 - t) + 1 := by omega
      rw [hsub, pow_succ]
    have hdiv_a : a.val / k ^ (m - (t + 1)) =
        k * (a.val / k ^ (m - t)) + (a.val / k ^ (m - 1 - t)) % k := by
      have h1 : m - (t + 1) = m - 1 - t := by omega
      rw [h1, hpow, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ k).symm
    have hdiv_b : b.val / k ^ (m - (t + 1)) =
        k * (b.val / k ^ (m - t)) + (b.val / k ^ (m - 1 - t)) % k := by
      have h1 : m - (t + 1) = m - 1 - t := by omega
      rw [h1, hpow, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ k).symm
    have hmod_eq : (a.val / k ^ (m - 1 - t)) % k = (b.val / k ^ (m - 1 - t)) % k := by
      dsimp only [grayCode, e] at heq
      rw [hprev] at heq
      split_ifs at heq with hev
      · exact congrArg Fin.val heq
      · have hval := congrArg Fin.val heq
        dsimp only at hval
        have hlt_a := Nat.mod_lt (a.val / k ^ (m - 1 - t)) (by omega : 0 < k)
        have hlt_b := Nat.mod_lt (b.val / k ^ (m - 1 - t)) (by omega : 0 < k)
        omega
    rw [hdiv_a, hdiv_b, hprev, hmod_eq]

/-- Base-`k` Gray code is a bijection between `Fin (k ^ m)` and `Fin m → Fin k`. -/
def grayCodeEquiv (k m : ℕ) (hk : 1 ≤ k) : Fin (k ^ m) ≃ (Fin m → Fin k) :=
  Equiv.ofBijective (grayCode k m hk)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨grayCode_injective k m hk, by simp⟩)

/-- An open subinterval `I_a^m = (a / k^m, (a + 1) / k^m)` maps under `t_{k^e}` into the open
interval `(b / k, (b + 1) / k)` where `b = grayCode k m hk a e`. -/
private lemma tentMap_mem_grayCode_Ioo {k m : ℕ} (hk : 1 ≤ k) (a : Fin (k ^ m)) (e : Fin m)
    {x : ℝ} (hx1 : (a.val : ℝ) / (k : ℝ) ^ m < x)
    (hx2 : x < ((a.val : ℝ) + 1) / (k : ℝ) ^ m) :
    ((grayCode k m hk a e).val : ℝ) / (k : ℝ) < tentMap (k ^ e.val) x ∧
      tentMap (k ^ e.val) x < (((grayCode k m hk a e).val : ℝ) + 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm_pos : (0 : ℝ) < (k : ℝ) ^ m := pow_pos hk_pos m
  have hsub : m - e.val = (m - 1 - e.val) + 1 := by omega
  set q : ℕ := a.val / k ^ (m - e.val)
  set r : ℕ := (a.val / k ^ (m - 1 - e.val)) % k
  set rem : ℕ := a.val % k ^ (m - 1 - e.val)
  have hsplit1 : a.val = q * k ^ (m - e.val) + a.val % k ^ (m - e.val) := by
    rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hsplit2 : a.val / k ^ (m - 1 - e.val) = q * k + r := by
    have hpow : k ^ (m - e.val) = k ^ (m - 1 - e.val) * k := by rw [hsub, pow_succ]
    have hq_eq : q = (a.val / k ^ (m - 1 - e.val)) / k := by
      dsimp only [q]; rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [hq_eq, mul_comm]
    exact (Nat.div_add_mod _ k).symm
  have ha_eq : a.val = (q * k + r) * k ^ (m - 1 - e.val) + rem := by
    rw [← hsplit2, mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hrem_lt : rem < k ^ (m - 1 - e.val) := Nat.mod_lt _ (pow_pos (by omega) _)
  have hpow_m : (k : ℝ) ^ m = (k : ℝ) ^ e.val * (k : ℝ) ^ (m - e.val) := by
    rw [← pow_add, Nat.add_sub_of_le e.isLt.le]
  have hpow_me : (k : ℝ) ^ (m - e.val) = (k : ℝ) * (k : ℝ) ^ (m - 1 - e.val) := by
    rw [hsub, pow_succ']
  have hke_lo : ((q : ℝ) + (r : ℝ) / (k : ℝ)) < ((k ^ e.val : ℕ) : ℝ) * x := by
    have h1 : (a.val : ℝ) / (k : ℝ) ^ (m - e.val) < ((k ^ e.val : ℕ) : ℝ) * x := by
      push_cast
      rw [div_lt_iff₀ (pow_pos hk_pos _)]
      have hx1' : (a.val : ℝ) < (k : ℝ) ^ m * x := by
        have := (div_lt_iff₀ hkm_pos).mp hx1
        linarith
      rw [hpow_m] at hx1'
      linarith
    have h2 : (q : ℝ) + (r : ℝ) / (k : ℝ) ≤ (a.val : ℝ) / (k : ℝ) ^ (m - e.val) := by
      rw [le_div_iff₀ (pow_pos hk_pos _), hpow_me]
      have hcast : (a.val : ℝ) = ((q : ℝ) * (k : ℝ) + (r : ℝ)) * (k : ℝ) ^ (m - 1 - e.val) +
          (rem : ℝ) := by exact_mod_cast ha_eq
      rw [hcast]
      have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
      have hmul : ((q : ℝ) + (r : ℝ) / (k : ℝ)) * ((k : ℝ) * (k : ℝ) ^ (m - 1 - e.val)) =
          ((q : ℝ) * (k : ℝ) + (r : ℝ)) * (k : ℝ) ^ (m - 1 - e.val) := by field_simp
      linarith
    linarith
  have hke_hi : ((k ^ e.val : ℕ) : ℝ) * x < (q : ℝ) + ((r : ℝ) + 1) / (k : ℝ) := by
    have h1 : ((k ^ e.val : ℕ) : ℝ) * x < ((a.val : ℝ) + 1) / (k : ℝ) ^ (m - e.val) := by
      push_cast
      rw [lt_div_iff₀ (pow_pos hk_pos _)]
      have hx2' : (k : ℝ) ^ m * x < (a.val : ℝ) + 1 := by
        have := (lt_div_iff₀ hkm_pos).mp hx2
        linarith
      rw [hpow_m] at hx2'
      linarith
    have h2 : ((a.val : ℝ) + 1) / (k : ℝ) ^ (m - e.val) ≤ (q : ℝ) + ((r : ℝ) + 1) / (k : ℝ) := by
      rw [div_le_iff₀ (pow_pos hk_pos _), hpow_me]
      have hcast : (a.val : ℝ) = ((q : ℝ) * (k : ℝ) + (r : ℝ)) * (k : ℝ) ^ (m - 1 - e.val) +
          (rem : ℝ) := by exact_mod_cast ha_eq
      rw [hcast]
      have hrem_le : (rem : ℝ) + 1 ≤ (k : ℝ) ^ (m - 1 - e.val) := by
        exact_mod_cast hrem_lt
      have hmul : ((q : ℝ) + ((r : ℝ) + 1) / (k : ℝ)) * ((k : ℝ) * (k : ℝ) ^ (m - 1 - e.val)) =
          ((q : ℝ) * (k : ℝ) + (r : ℝ)) * (k : ℝ) ^ (m - 1 - e.val) +
            (k : ℝ) ^ (m - 1 - e.val) := by
        field_simp; ring
      linarith
    linarith
  have hr_lt : r < k := Nat.mod_lt _ (by omega)
  have hfl : ⌊((k ^ e.val : ℕ) : ℝ) * x⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
    have hr1 : ((r : ℝ) + 1) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast hr_lt
    simp only [Int.cast_natCast]
    constructor <;> linarith
  unfold tentMap grayCode
  dsimp only
  simp only [hfl, Int.even_natCast]
  dsimp only [q, r]
  by_cases hq : Even (a.val / k ^ (m - e.val))
  · simp only [hq, ↓reduceIte, Int.cast_natCast]
    constructor <;> linarith
  · simp only [hq, ↓reduceIte, Int.cast_natCast]
    have hsub_cast : ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
      have : r ≤ k - 1 := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hk]
      simp
    have hsub1 : ((k - 1 - r : ℕ) : ℝ) / (k : ℝ) = 1 - ((r : ℝ) + 1) / (k : ℝ) := by
      rw [hsub_cast]; field_simp; ring
    have hsub2 : (((k - 1 - r : ℕ) : ℝ) + 1) / (k : ℝ) = 1 - (r : ℝ) / (k : ℝ) := by
      rw [hsub_cast]; field_simp; ring
    rw [hsub1, hsub2]
    constructor <;> linarith

/-- **Lemma A.1**: The iterated tent map `f : [0, 1]^n → [0, 1]^d` with `k ≥ 1` and partition
`∑_{i=1}^n d_i = d` satisfies `W(f # U([0, 1]^n), U([0, 1]^d)) ≤ √d / k`. -/
theorem iteratedTentMap_wasserstein1_le {n d k : ℕ} (hk : 1 ≤ k)
    (d_part : Fin n → ℕ) (hsum : ∑ i : Fin n, d_part i = d) :
    wasserstein1 ((uniformCube n).map (iteratedTentMap k d_part hsum)) (uniformCube d) ≤
      ENNReal.ofReal (Real.sqrt d / (k : ℝ)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let f := iteratedTentMap k d_part hsum
  have hf_meas : Measurable f := measurable_iteratedTentMap k d_part hsum
  -- Index sets for the `k^d` input boxes and `k^d` output boxes
  let InIdx := ∀ i : Fin n, Fin (k ^ d_part i)
  let OutIdx := Fin d → Fin k
  -- Bijection `φ : InIdx ≃ OutIdx` via base-`k` Gray code on each block
  let φ : InIdx ≃ OutIdx :=
    (Equiv.piCongrRight fun i ↦ grayCodeEquiv k (d_part i) hk).trans
      ((Equiv.piCurry (fun _ _ ↦ Fin k)).symm.trans
        (Equiv.arrowCongr (blockEquiv d_part hsum) (Equiv.refl (Fin k))))
  -- Open input boxes `B a ⊆ [0, 1]^n` and open output boxes `C b ⊆ [0, 1]^d`
  let B : InIdx → Set (EuclideanSpace ℝ (Fin n)) := fun a ↦
    {x | ∀ i : Fin n,
      (a i).val / (k : ℝ) ^ d_part i < x i ∧ x i < ((a i).val + 1) / (k : ℝ) ^ d_part i}
  let C : OutIdx → Set (EuclideanSpace ℝ (Fin d)) := fun b ↦
    {y | ∀ j : Fin d, (b j).val / (k : ℝ) < y j ∧ y j < ((b j).val + 1) / (k : ℝ)}
  have hB_meas : ∀ a, MeasurableSet (B a) := fun a ↦ by
    have heq : B a = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Set.Ioo ((a i).val / (k : ℝ) ^ d_part i) (((a i).val + 1) / (k : ℝ) ^ d_part i) := by
      ext x; simp [B, Set.mem_Ioo]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioo.preimage (EuclideanSpace.proj i).continuous.measurable
  have hC_meas : ∀ b, MeasurableSet (C b) := fun b ↦ by
    have heq : C b = ⋂ j : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ⁻¹'
        Set.Ioo ((b j).val / (k : ℝ)) (((b j).val + 1) / (k : ℝ)) := by
      ext y; simp [C, Set.mem_Ioo]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Ioo.preimage (EuclideanSpace.proj j).continuous.measurable
  -- Volume of each input box `B a` is `k^{-d}`
  have hB_vol : ∀ a, volume (B a) = ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ := fun a ↦ by
    have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
    have hpre : (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun i : Fin n ↦
          Set.Ioo ((a i).val / (k : ℝ) ^ d_part i) (((a i).val + 1) / (k : ℝ) ^ d_part i)) =
        B a := by
      ext x; simp [B, Set.mem_Ioo]
    rw [← hpre, hpres.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    have hterm : ∀ i : Fin n,
        volume (Set.Ioo ((a i).val / (k : ℝ) ^ d_part i) (((a i).val + 1) / (k : ℝ) ^ d_part i)) =
          ENNReal.ofReal (((k : ℝ) ^ d_part i)⁻¹) := fun i ↦ by
      rw [Real.volume_Ioo]
      congr 1
      field_simp
      ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    congr 1
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  -- Volume of each output box `C b` is `k^{-d}`
  have hC_vol : ∀ b, volume (C b) = ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ := fun b ↦ by
    have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun j : Fin d ↦
          Set.Ioo ((b j).val / (k : ℝ)) (((b j).val + 1) / (k : ℝ))) = C b := by
      ext y; simp [C, Set.mem_Ioo]
    rw [← hpre, hpres.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    have hterm : ∀ j : Fin d,
        volume (Set.Ioo ((b j).val / (k : ℝ)) (((b j).val + 1) / (k : ℝ))) =
          ENNReal.ofReal ((k : ℝ)⁻¹) := fun j ↦ by
      rw [Real.volume_Ioo]
      congr 1
      field_simp
      ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    congr 1
    simp
  -- `B a ⊆ unitCube n` and pairwise disjoint
  have hB_sub : ∀ a, B a ⊆ unitCube n := fun a x hx ↦ by
    rw [mem_unitCube]
    intro i
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ d_part i := pow_pos hk_pos _
    have ⟨h1, h2⟩ := hx i
    constructor
    · exact le_trans (div_nonneg (Nat.cast_nonneg _) hpow_pos.le) h1.le
    · have ha1 : ((a i).val : ℝ) + 1 ≤ (k : ℝ) ^ d_part i := by
        exact_mod_cast (a i).isLt
      exact h2.le.trans ((div_le_one hpow_pos).mpr ha1)
  have hB_disj : Pairwise (Disjoint on B) := by
    intro a₁ a₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have ⟨l₁, u₁⟩ := hx₁ i
    have ⟨l₂, u₂⟩ := hx₂ i
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ d_part i := pow_pos hk_pos _
    have h12 : ((a₁ i).val : ℝ) < ((a₂ i).val : ℝ) + 1 := by
      have : (a₁ i).val / (k : ℝ) ^ d_part i < ((a₂ i).val + 1) / (k : ℝ) ^ d_part i :=
        l₁.trans u₂
      exact (div_lt_div_iff_of_pos_right hpow_pos).mp this
    have h21 : ((a₂ i).val : ℝ) < ((a₁ i).val : ℝ) + 1 := by
      have : (a₂ i).val / (k : ℝ) ^ d_part i < ((a₁ i).val + 1) / (k : ℝ) ^ d_part i :=
        l₂.trans u₁
      exact (div_lt_div_iff_of_pos_right hpow_pos).mp this
    have h12' : (a₁ i).val < (a₂ i).val + 1 := by exact_mod_cast h12
    have h21' : (a₂ i).val < (a₁ i).val + 1 := by exact_mod_cast h21
    exact Fin.ext (by omega)
  -- `C b ⊆ unitCube d` and pairwise disjoint
  have hC_sub : ∀ b, C b ⊆ unitCube d := fun b y hy ↦ by
    rw [mem_unitCube]
    intro j
    have ⟨h1, h2⟩ := hy j
    constructor
    · exact le_trans (div_nonneg (Nat.cast_nonneg _) hk_pos.le) h1.le
    · have hb1 : ((b j).val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (b j).isLt
      exact h2.le.trans ((div_le_one hk_pos).mpr hb1)
  have hC_disj : Pairwise (Disjoint on C) := by
    intro b₁ b₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    funext j
    have ⟨l₁, u₁⟩ := hy₁ j
    have ⟨l₂, u₂⟩ := hy₂ j
    have h12 : ((b₁ j).val : ℝ) < ((b₂ j).val : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hk_pos).mp (l₁.trans u₂)
    have h21 : ((b₂ j).val : ℝ) < ((b₁ j).val : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hk_pos).mp (l₂.trans u₁)
    have h12' : (b₁ j).val < (b₂ j).val + 1 := by exact_mod_cast h12
    have h21' : (b₂ j).val < (b₁ j).val + 1 := by exact_mod_cast h21
    exact Fin.ext (by omega)
  -- `⋃ a, B a` has full measure in `unitCube n`, and `⋃ b, C b` has full measure in `unitCube d`
  have hcard_In : Fintype.card InIdx = k ^ d := by
    simp [InIdx, Finset.prod_pow_eq_pow_sum, hsum]
  have hcard_Out : Fintype.card OutIdx = k ^ d := by
    simp [OutIdx]
  have hkd_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
  have hB_union_vol : volume (⋃ a : InIdx, B a) = 1 := by
    rw [measure_iUnion hB_disj hB_meas]
    simp_rw [hB_vol]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard_In, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hmul : ((k ^ d : ℕ) : ℝ) * ((k : ℝ) ^ d)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ hkd_pos.ne'
    rw [hmul, ENNReal.ofReal_one]
  have hC_union_vol : volume (⋃ b : OutIdx, C b) = 1 := by
    rw [measure_iUnion hC_disj hC_meas]
    simp_rw [hC_vol]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard_Out, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hmul : ((k ^ d : ℕ) : ℝ) * ((k : ℝ) ^ d)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ hkd_pos.ne'
    rw [hmul, ENNReal.ofReal_one]
  have hunif_n_eq : uniformCube n = Measure.sum (fun a : InIdx ↦ volume.restrict (B a)) := by
    have hcompl : volume (unitCube n \ ⋃ a : InIdx, B a) = 0 := by
      have hsub : (⋃ a : InIdx, B a) ⊆ unitCube n := Set.iUnion_subset hB_sub
      rw [measure_sdiff hsub (MeasurableSet.iUnion hB_meas).nullMeasurableSet
        (by rw [hB_union_vol]; exact ENNReal.one_ne_top), volume_unitCube, hB_union_vol, tsub_self]
    have hae : (⋃ a : InIdx, B a) =ᵐ[volume] unitCube n := by
      symm
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hcompl, ?_⟩
      have hemp : (⋃ a : InIdx, B a) \ unitCube n = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hx ↦ Set.iUnion_subset hB_sub hx
      rw [hemp, measure_empty]
    rw [uniformCube_def, ← Measure.restrict_congr_set hae, Measure.restrict_iUnion hB_disj hB_meas]
  have hunif_d_eq : uniformCube d = Measure.sum (fun b : OutIdx ↦ volume.restrict (C b)) := by
    have hcompl : volume (unitCube d \ ⋃ b : OutIdx, C b) = 0 := by
      have hsub : (⋃ b : OutIdx, C b) ⊆ unitCube d := Set.iUnion_subset hC_sub
      rw [measure_sdiff hsub (MeasurableSet.iUnion hC_meas).nullMeasurableSet
        (by rw [hC_union_vol]; exact ENNReal.one_ne_top), volume_unitCube, hC_union_vol, tsub_self]
    have hae : (⋃ b : OutIdx, C b) =ᵐ[volume] unitCube d := by
      symm
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hcompl, ?_⟩
      have hemp : (⋃ b : OutIdx, C b) \ unitCube d = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hx ↦ Set.iUnion_subset hC_sub hx
      rw [hemp, measure_empty]
    rw [uniformCube_def, ← Measure.restrict_congr_set hae, Measure.restrict_iUnion hC_disj hC_meas]
  -- `f` maps `B a` into `C (φ a)`
  have hf_maps : ∀ a, Set.MapsTo f (B a) (C (φ a)) := by
    intro a x hx j
    set p := (blockEquiv d_part hsum).symm j
    have hφj : φ a j = grayCode k (d_part p.1) hk (a p.1) p.2 := by
      rfl
    rw [hφj]
    have hfx : f x j = tentMap (k ^ p.2.val) (x p.1) := by
      simp [f, iteratedTentMap, p]
    rw [hfx]
    exact tentMap_mem_grayCode_Ioo hk (a p.1) p.2 (hx p.1).1 (hx p.1).2
  -- Define the explicit box-wise product coupling `γ`
  let μa : InIdx → Measure (EuclideanSpace ℝ (Fin d)) := fun a ↦ (volume.restrict (B a)).map f
  let νa : InIdx → Measure (EuclideanSpace ℝ (Fin d)) := fun a ↦ volume.restrict (C (φ a))
  have hμa_fin : ∀ a, IsFiniteMeasure (μa a) := fun a ↦ by
    have : IsFiniteMeasure (volume.restrict (B a)) :=
      ⟨by rw [Measure.restrict_apply_univ, hB_vol]; exact ENNReal.ofReal_lt_top⟩
    exact Measure.isFiniteMeasure_map _ _
  have hνa_fin : ∀ a, IsFiniteMeasure (νa a) := fun a ↦
    ⟨by rw [Measure.restrict_apply_univ, hC_vol]; exact ENNReal.ofReal_lt_top⟩
  have hμa_univ : ∀ a, μa a Set.univ = ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ := fun a ↦ by
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, hB_vol]
  have hνa_univ : ∀ a, νa a Set.univ = ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ := fun a ↦ by
    rw [Measure.restrict_apply_univ, hC_vol]
  let w : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) ^ d)
  have hw_mul : w * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hkd_pos.le, mul_inv_cancel₀ hkd_pos.ne', ENNReal.ofReal_one]
  let γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Measure.sum fun a : InIdx ↦ w • (μa a).prod (νa a)
  -- Verify `γ` is a coupling of `(uniformCube n).map f` and `uniformCube d`
  have hγ : TauCeti.IsCoupling γ ((uniformCube n).map f) (uniformCube d) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_sum measurable_fst.aemeasurable, hunif_n_eq,
        Measure.map_sum hf_meas.aemeasurable]
      congr 1
      funext a
      have := hμa_fin a; have := hνa_fin a
      rw [Measure.map_smul, Measure.map_fst_prod, hνa_univ, smul_smul, hw_mul, one_smul]
      exact measurable_fst.aemeasurable
    · rw [Measure.snd, Measure.map_sum measurable_snd.aemeasurable, hunif_d_eq]
      have hreidx : Measure.sum (fun b : OutIdx ↦ volume.restrict (C b)) =
          Measure.sum (fun a : InIdx ↦ νa a) := by
        ext s hs
        rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
        exact (Equiv.tsum_eq φ (fun b ↦ volume.restrict (C b) s)).symm
      rw [hreidx]
      congr 1
      funext a
      have := hμa_fin a; have := hνa_fin a
      rw [Measure.map_smul, Measure.map_snd_prod, hμa_univ, smul_smul, hw_mul, one_smul]
      exact measurable_snd.aemeasurable
  -- Bound the transport cost of `γ`
  calc wasserstein1 ((uniformCube n).map f) (uniformCube d)
      ≤ eLpNorm (fun z ↦ edist z.1 z.2) 1 γ := TauCeti.wassersteinEDist_le hγ 1
    _ = ∫⁻ z, edist z.1 z.2 ∂γ := eLpNorm_one_ennreal measurable_edist.aemeasurable
    _ = ∑' a : InIdx, w * ∫⁻ z, edist z.1 z.2 ∂((μa a).prod (νa a)) := by
        rw [lintegral_sum_measure]
        refine tsum_congr fun a ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∑' a : InIdx, w * (ENNReal.ofReal (Real.sqrt d / (k : ℝ)) *
          ((μa a).prod (νa a)) Set.univ) := by
        refine tsum_le_tsum fun a ↦ ?_
        gcongr
        have hbox_dist : ∀ y₁ ∈ C (φ a), ∀ y₂ ∈ C (φ a),
            edist y₁ y₂ ≤ ENNReal.ofReal (Real.sqrt d / (k : ℝ)) := by
          intro y₁ hy₁ y₂ hy₂
          rw [edist_dist, dist_eq_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [EuclideanSpace.norm_eq]
          have hcoord : ∀ j : Fin d, ‖y₁ j - y₂ j‖ ^ 2 ≤ ((k : ℝ)⁻¹) ^ 2 := fun j ↦ by
            have ⟨l₁, u₁⟩ := hy₁ j
            have ⟨l₂, u₂⟩ := hy₂ j
            rw [Real.norm_eq_abs, sq_abs]
            have hdiff : |y₁ j - y₂ j| ≤ (k : ℝ)⁻¹ := by
              rw [abs_le]
              constructor <;> linarith [show ((φ a j).val + 1) / (k : ℝ) - (φ a j).val / (k : ℝ) =
                (k : ℝ)⁻¹ by field_simp; ring]
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg (inv_nonneg.mpr hk_pos.le)])
          have hsum_sq : ∑ j : Fin d, ‖y₁ j - y₂ j‖ ^ 2 ≤ (d : ℝ) * ((k : ℝ)⁻¹) ^ 2 := by
            calc ∑ j : Fin d, ‖y₁ j - y₂ j‖ ^ 2
                ≤ ∑ _j : Fin d, ((k : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
              _ = (d : ℝ) * ((k : ℝ)⁻¹) ^ 2 := by simp
          calc √(∑ j : Fin d, ‖y₁ j - y₂ j‖ ^ 2)
              ≤ √((d : ℝ) * ((k : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsum_sq
            _ = √d * (k : ℝ)⁻¹ := by
                rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (inv_nonneg.mpr hk_pos.le)]
            _ = √d / (k : ℝ) := by rw [div_eq_mul_inv]
        have hμa_supp : ∀ᵐ y₁ ∂μa a, y₁ ∈ C (φ a) := by
          dsimp only [μa]
          have hC_m : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y ∈ C (φ a)} := hC_meas (φ a)
          rw [ae_map_iff hf_meas.aemeasurable hC_m]
          filter_upwards [ae_restrict_mem (hB_meas a)] with x hx
          exact hf_maps a hx
        have hνa_supp : ∀ᵐ y₂ ∂νa a, y₂ ∈ C (φ a) := ae_restrict_mem (hC_meas _)
        have hprod_supp : ∀ᵐ z ∂((μa a).prod (νa a)), z.1 ∈ C (φ a) ∧ z.2 ∈ C (φ a) := by
          have := hμa_fin a; have := hνa_fin a
          have h1 : ∀ᵐ z ∂((μa a).prod (νa a)), z.1 ∈ C (φ a) :=
            Measure.quasiMeasurePreserving_fst.ae hμa_supp
          have h2 : ∀ᵐ z ∂((μa a).prod (νa a)), z.2 ∈ C (φ a) :=
            Measure.quasiMeasurePreserving_snd.ae hνa_supp
          exact h1.and h2
        calc ∫⁻ z, edist z.1 z.2 ∂((μa a).prod (νa a))
            ≤ ∫⁻ _, ENNReal.ofReal (Real.sqrt d / (k : ℝ)) ∂((μa a).prod (νa a)) :=
              lintegral_mono_ae (hprod_supp.mono fun z ⟨h1, h2⟩ ↦ hbox_dist z.1 h1 z.2 h2)
          _ = ENNReal.ofReal (Real.sqrt d / (k : ℝ)) * ((μa a).prod (νa a)) Set.univ := by
              rw [lintegral_const]
    _ = ENNReal.ofReal (Real.sqrt d / (k : ℝ)) := by
        have hterm : ∀ a : InIdx,
            w * (ENNReal.ofReal (Real.sqrt d / (k : ℝ)) * ((μa a).prod (νa a)) Set.univ) =
              ENNReal.ofReal (Real.sqrt d / (k : ℝ)) * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ := fun a ↦ by
          rw [← Set.univ_prod_univ, Measure.prod_prod, hμa_univ, hνa_univ]
          calc w * (ENNReal.ofReal (Real.sqrt d / (k : ℝ)) *
                (ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹))
              = ENNReal.ofReal (Real.sqrt d / (k : ℝ)) *
                ((w * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹) * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹) := by
                ring
            _ = ENNReal.ofReal (Real.sqrt d / (k : ℝ)) * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ := by
                rw [hw_mul, one_mul]
        simp_rw [hterm]
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard_In, nsmul_eq_mul,
          ← mul_assoc, mul_comm ((k ^ d : ℕ) : ℝ≥0∞), mul_assoc]
        have hkd_eq : ((k ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((k : ℝ) ^ d)⁻¹ = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          have : ((k ^ d : ℕ) : ℝ) * ((k : ℝ) ^ d)⁻¹ = 1 := by
            push_cast; exact mul_inv_cancel₀ hkd_pos.ne'
          rw [this, ENNReal.ofReal_one]
        rw [hkd_eq, mul_one]

/-! ### 3. ReLU Network Realization: Theorems 2.2 and 2.1 -/

/-- Build a 1-input, `d_i`-output ReLU chain with `m` remaining hidden layers of width `d_i + w`
starting from an arbitrary hidden state `(carry : Fin d_i, space : Fin w)` at step `step`. -/
def tentTailChain (w r d_i : ℕ) :
    (step rem : ℕ) → NeuralNetwork.ANNChain (d_i + w) d_i
  | step, 0 =>
    -- Final output layer: read slot `s` from carry, or from the tent readout if `s * r = step + 1`
    let W : Matrix (Fin d_i) (Fin (d_i + w)) ℝ := Matrix.of fun s idx ↦
      match finSumFinEquiv.symm idx with
      | Sum.inl s' =>
          if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then 0
          else if s = s' then 1 else 0
      | Sum.inr j =>
          if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then tentReadoutWeight j.val else 0
    NeuralNetwork.ANNChain.single ⟨W, 0⟩
  | step, rem + 1 =>
    -- Transition from layer `step` to layer `step + 1`:
    -- carry slots keep previous carry or capture `u_{step+1}` when `s * r = step + 1`;
    -- space slots compute `w * u_{step+1} - j`.
    let W : Matrix (Fin (d_i + w)) (Fin (d_i + w)) ℝ := Matrix.of fun outIdx inIdx ↦
      match finSumFinEquiv.symm outIdx, finSumFinEquiv.symm inIdx with
      | Sum.inl s, Sum.inl s' =>
          if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then 0
          else if s = s' then 1 else 0
      | Sum.inl s, Sum.inr j =>
          if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then tentReadoutWeight j.val else 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr _, Sum.inr j => (w : ℝ) * tentReadoutWeight j.val
    let B : Fin (d_i + w) → ℝ := fun outIdx ↦
      match finSumFinEquiv.symm outIdx with
      | Sum.inl _ => 0
      | Sum.inr j => -(j.val : ℝ)
    NeuralNetwork.ANNChain.cons ⟨W, B⟩ (tentTailChain w r d_i (step + 1) rem)

private lemma length_tentTailChain (w r d_i : ℕ) :
    ∀ step rem, (tentTailChain w r d_i step rem).length = rem + 1
  | _, 0 => rfl
  | step, rem + 1 => by
      simp [tentTailChain, length_tentTailChain w r d_i (step + 1) rem]

private lemma dimAt_tentTailChain (w r d_i : ℕ) :
    ∀ step rem i, 1 ≤ i → i ≤ rem → (tentTailChain w r d_i step rem).dimAt i = d_i + w
  | _, 0, _, hi1, hi2 => by omega
  | step, rem + 1, 1, _, _ => rfl
  | step, rem + 1, i + 2, _, hi2 => by
      simpa [tentTailChain] using dimAt_tentTailChain w r d_i (step + 1) rem (i + 1) (by omega)
        (by omega)

/-- Correctness invariant for `tentTailChain`: if the input vector at layer `step` stores
`t_{w^{s * r}}(x)` in carry slots with `s * r ≤ step` (and `t_1(x)` when `r = 0`) and
`relu (w * t_{w^step}(x) - j)` in the `w` space-filling slots, then the tail chain outputs
`s ↦ t_{(w^r)^s}(x)` whenever `(d_i - 1) * r ≤ step + rem + 1`. -/
private lemma realize_tentTailChain (w r d_i : ℕ) (hw : 1 ≤ w) (x : ℝ)
    (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (step rem : ℕ) (_hbound : ∀ s : Fin d_i, s.val * r ≤ step + rem + 1)
      (state : Fin (d_i + w) → ℝ)
      (_hcarry : ∀ s : Fin d_i, (r = 0 ∨ s.val * r ≤ step) →
        state (finSumFinEquiv (Sum.inl s)) = tentMap ((w ^ r) ^ s.val) x)
      (_hspace : ∀ j : Fin w,
        state (finSumFinEquiv (Sum.inr j)) =
          NeuralNetwork.relu ((w : ℝ) * tentMap (w ^ step) x - (j.val : ℝ))),
      ∀ s : Fin d_i,
        (tentTailChain w r d_i step rem).realize NeuralNetwork.relu state s =
          tentMap ((w ^ r) ^ s.val) x := by
  intro step rem
  induction rem generalizing step with
  | zero =>
    intro hbound state hcarry hspace s
    simp only [tentTailChain, NeuralNetwork.ANNChain.realize, NeuralNetwork.AffineLayer.eval,
      Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    by_cases hcond : r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1
    · have hleft : ∑ s' : Fin d_i,
          (if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then (0 : ℝ)
            else if s = s' then 1 else 0) * state (finSumFinEquiv (Sum.inl s')) = 0 := by
        simp [hcond]
      rw [hleft, zero_add]
      have hright : ∑ j : Fin w,
          (if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then tentReadoutWeight j.val else 0) *
            state (finSumFinEquiv (Sum.inr j)) =
          tentMap w (tentMap (w ^ step) x) := by
        rw [tentMap_eq_relu_sum hw (tentMap_mem_Icc (w ^ step) x)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hcond, and_self, ↓reduceIte, hspace j]
      rw [hright, tentMap_comp, ← pow_succ', ← hcond.2.2, mul_comm s.val r, pow_mul]
    · have hright : ∑ j : Fin w,
          (if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then tentReadoutWeight j.val else 0) *
            state (finSumFinEquiv (Sum.inr j)) = 0 := by
        simp [hcond]
      rw [hright, add_zero]
      have hleft : ∑ s' : Fin d_i,
          (if r > 0 ∧ s.val > 0 ∧ s.val * r = step + 1 then (0 : ℝ)
            else if s = s' then 1 else 0) * state (finSumFinEquiv (Sum.inl s')) =
          state (finSumFinEquiv (Sum.inl s)) := by
        simp only [hcond, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hleft]
      have hle : r = 0 ∨ s.val * r ≤ step := by
        have hb := hbound s
        by_cases hr0 : r = 0
        · exact Or.inl hr0
        · right
          by_cases hs0 : s.val = 0
          · simp [hs0]
          · have hne : s.val * r ≠ step + 1 := fun heq ↦ hcond ⟨by omega, by omega, heq⟩
            omega
      exact hcarry s hle
  | succ rem ih =>
    intro hbound state hcarry hspace s
    simp only [tentTailChain, NeuralNetwork.ANNChain.realize]
    apply ih (step + 1) (fun s' ↦ by have := hbound s'; omega)
    · -- Carry invariant at `step + 1`
      intro s' hs'
      simp only [NeuralNetwork.multidimAct, NeuralNetwork.AffineLayer.eval, Pi.add_apply,
        Matrix.mulVec, dotProduct, Equiv.symm_apply_apply, add_zero]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply]
      by_cases hcond : r > 0 ∧ s'.val > 0 ∧ s'.val * r = step + 1
      · have hleft : ∑ s'' : Fin d_i,
            (if r > 0 ∧ s'.val > 0 ∧ s'.val * r = step + 1 then (0 : ℝ)
              else if s' = s'' then 1 else 0) * state (finSumFinEquiv (Sum.inl s'')) = 0 := by
          simp [hcond]
        rw [hleft, zero_add]
        have hright : ∑ j : Fin w,
            (if r > 0 ∧ s'.val > 0 ∧ s'.val * r = step + 1 then tentReadoutWeight j.val else 0) *
              state (finSumFinEquiv (Sum.inr j)) =
            tentMap w (tentMap (w ^ step) x) := by
          rw [tentMap_eq_relu_sum hw (tentMap_mem_Icc (w ^ step) x)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hcond, and_self, ↓reduceIte, hspace j]
        rw [hright, tentMap_comp, ← pow_succ', ← hcond.2.2, mul_comm s'.val r, pow_mul]
        exact max_eq_left (tentMap_mem_Icc ((w ^ r) ^ s'.val) x).1
      · have hright : ∑ j : Fin w,
            (if r > 0 ∧ s'.val > 0 ∧ s'.val * r = step + 1 then tentReadoutWeight j.val else 0) *
              state (finSumFinEquiv (Sum.inr j)) = 0 := by
          simp [hcond]
        rw [hright, add_zero]
        have hleft : ∑ s'' : Fin d_i,
            (if r > 0 ∧ s'.val > 0 ∧ s'.val * r = step + 1 then (0 : ℝ)
              else if s' = s'' then 1 else 0) * state (finSumFinEquiv (Sum.inl s'')) =
            state (finSumFinEquiv (Sum.inl s')) := by
          simp only [hcond, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        rw [hleft]
        have hle : r = 0 ∨ s'.val * r ≤ step := by
          rcases hs' with rfl | hle1
          · exact Or.inl rfl
          · right
            by_cases hr0 : r = 0
            · simp [hr0]
            · by_cases hs0 : s'.val = 0
              · simp [hs0]
              · have hne : s'.val * r ≠ step + 1 := fun heq ↦ hcond ⟨by omega, by omega, heq⟩
                omega
        rw [hcarry s' hle]
        exact max_eq_left (tentMap_mem_Icc ((w ^ r) ^ s'.val) x).1
    · -- Space-filling invariant at `step + 1`
      intro j
      simp only [NeuralNetwork.multidimAct, NeuralNetwork.AffineLayer.eval, Pi.add_apply,
        Matrix.mulVec, dotProduct, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add]
      have hread : ∑ j' : Fin w,
            (w : ℝ) * tentReadoutWeight j'.val * state (finSumFinEquiv (Sum.inr j')) =
          (w : ℝ) * tentMap (w ^ (step + 1)) x := by
        rw [pow_succ', ← tentMap_comp, tentMap_eq_relu_sum hw (tentMap_mem_Icc (w ^ step) x),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [hspace j', mul_assoc]
      rw [hread, ← sub_eq_add_neg]

/-- A 1-input, `d_i`-output ReLU network with `L ≥ 1` hidden layers (total length `L + 1`),
hidden width `d_i + w` in every hidden layer, realizing
`x ↦ (t_1(x), t_{w^r}(x), ..., t_{(w^r)^{d_i-1}}(x))` on `[0, 1]`. -/
def singleInputTentChain (w r d_i L : ℕ) (_hL : 1 ≤ L) :
    NeuralNetwork.ANNChain 1 d_i :=
  let W0 : Matrix (Fin (d_i + w)) (Fin 1) ℝ := Matrix.of fun outIdx _ ↦
    match finSumFinEquiv.symm outIdx with
    | Sum.inl s => if r = 0 ∨ s.val = 0 then 1 else 0
    | Sum.inr _ => (w : ℝ)
  let B0 : Fin (d_i + w) → ℝ := fun outIdx ↦
    match finSumFinEquiv.symm outIdx with
    | Sum.inl _ => 0
    | Sum.inr j => -(j.val : ℝ)
  NeuralNetwork.ANNChain.cons ⟨W0, B0⟩ (tentTailChain w r d_i 0 (L - 1))

private lemma length_singleInputTentChain (w r d_i L : ℕ) (hL : 1 ≤ L) :
    (singleInputTentChain w r d_i L hL).length = L + 1 := by
  simp only [singleInputTentChain, NeuralNetwork.ANNChain.length,
    length_tentTailChain]
  omega

private lemma dimAt_singleInputTentChain (w r d_i L : ℕ) (hL : 1 ≤ L)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ L) :
    (singleInputTentChain w r d_i L hL).dimAt i = d_i + w := by
  cases i with
  | zero => omega
  | succ i' =>
    cases i' with
    | zero => rfl
    | succ i'' =>
      simpa [singleInputTentChain] using
        dimAt_tentTailChain w r d_i 0 (L - 1) (i'' + 1) (by omega) (by omega)

private lemma realize_singleInputTentChain (w r d_i L : ℕ) (hL : 1 ≤ L) (hw : 1 ≤ w)
    (hbound : ∀ s : Fin d_i, s.val * r ≤ L) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin d_i) :
    (singleInputTentChain w r d_i L hL).realize NeuralNetwork.relu ![x] s =
      tentMap ((w ^ r) ^ s.val) x := by
  simp only [singleInputTentChain, NeuralNetwork.ANNChain.realize]
  apply realize_tentTailChain w r d_i hw x hx 0 (L - 1) (fun s' ↦ by have := hbound s'; omega)
  · intro s' hs'
    simp only [NeuralNetwork.multidimAct, NeuralNetwork.AffineLayer.eval, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Equiv.symm_apply_apply,
      Matrix.cons_val_zero, add_zero]
    have hcond : r = 0 ∨ s'.val = 0 := by
      rcases hs' with rfl | hle
      · exact Or.inl rfl
      · by_cases hr0 : r = 0
        · exact Or.inl hr0
        · right
          have h0 : s'.val * r = 0 := by omega
          exact (Nat.mul_eq_zero.mp h0).resolve_right hr0
    simp only [hcond, ↓reduceIte, one_mul]
    have hpow1 : (w ^ r) ^ s'.val = 1 := by
      rcases hcond with rfl | hs0
      · simp
      · simp [hs0]
    rw [hpow1, tentMap_one hx]
    exact max_eq_left hx.1
  · intro j
    simp only [NeuralNetwork.multidimAct, NeuralNetwork.AffineLayer.eval, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Equiv.symm_apply_apply,
      Matrix.cons_val_zero, pow_zero, tentMap_one hx, ← sub_eq_add_neg]

/-- Evenly partition `d` outputs among `n` inputs (`1 ≤ n ≤ d`): each input `i` receives
`d / n + (if i < d % n then 1 else 0)` outputs, which is at least `1` and at most
`1 + ⌈(d - n) / n⌉`. -/
def evenOutputSplit (n d : ℕ) (i : Fin n) : ℕ :=
  d / n + if i.val < d % n then 1 else 0

private lemma sum_evenOutputSplit {n d : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, evenOutputSplit n d i = d := by
  unfold evenOutputSplit
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmod_lt : d % n < n := Nat.mod_lt d (by omega)
  have hcount : ∑ i : Fin n, (if i.val < d % n then 1 else 0) = d % n := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < d % n then 1 else 0) n]
    have hfilt : ∑ i ∈ Finset.range n, (if i < d % n then 1 else 0) =
        ((Finset.range n).filter (· < d % n)).card := by
      simp [Finset.sum_boole]
    rw [hfilt]
    have hset : (Finset.range n).filter (· < d % n) = Finset.range (d % n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset, Finset.card_range]
  rw [hcount]
  exact Nat.div_add_mod d n

private lemma evenOutputSplit_sub_one_le {n d : ℕ} (hn : 1 ≤ n) (hnd : n < d) (i : Fin n) :
    evenOutputSplit n d i - 1 ≤ (d - n + n - 1) / n := by
  unfold evenOutputSplit
  have h1 : d = (d - n) + n := by omega
  have hdiv : d / n = (d - n) / n + 1 := by
    conv_lhs => rw [h1]
    rw [Nat.add_div_right _ (by omega)]
  have hmod : d % n = (d - n) % n := by
    conv_lhs => rw [h1]
    rw [Nat.add_mod_right]
  rw [hdiv, hmod]
  split_ifs with hlt
  · have hmod_pos : 0 < (d - n) % n := by omega
    have hceil : (d - n + n - 1) / n = (d - n) / n + 1 := by
      have hdm : n * ((d - n) / n) + (d - n) % n = d - n := Nat.div_add_mod (d - n) n
      have hrem_lo : n ≤ (d - n) % n + n - 1 := by omega
      have hrem_hi : (d - n) % n + n - 1 < 2 * n := by
        have := Nat.mod_lt (d - n) (by omega : 0 < n); omega
      have heq : d - n + n - 1 = (d - n) % n + n - 1 + n * ((d - n) / n) := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega)]
      have hq1 : ((d - n) % n + n - 1) / n = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hq1]; omega
    rw [hceil, Nat.add_sub_cancel]
  · have hle : (d - n) / n ≤ (d - n + n - 1) / n := Nat.div_le_div_right (by omega)
    simpa only [add_zero, Nat.add_sub_cancel] using hle

/-- **Theorem 2.2 (`multidtentmapconstruction`)**: Given input dimension `n ≥ 1`, output dimension
`d > n`, number of hidden layers `L ≥ 1`, and hidden node budget `N ≥ (d + n) * L` (so that
`w := ⌊(N - d L) / (n L)⌋ ≥ 1`), there exists a ReLU neural network `Φ : ℝ^n → ℝ^d` with `L`
hidden layers and at most `N` hidden nodes satisfying
`W(Φ # U([0, 1]^n), U([0, 1]^d)) ≤ √d * ⌊(N - d L) / (n L)⌋ ^ (- ⌊L / ⌈(d - n) / n⌉⌋)`. -/
theorem multidtentmapconstruction {n d N L : ℕ}
    (hn : 1 ≤ n) (hnd : n < d) (hL : 1 ≤ L) (hN : (d + n) * L ≤ N) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = n ∧ Φ.outDim = d ∧ Φ.hiddenLength = L ∧ hiddenNodes Φ ≤ N ∧
      ∀ (hin : Φ.inDim = n) (hout : Φ.outDim = d),
        let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
          fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
            (Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin n) ℝ x))
        wasserstein1 ((uniformCube n).map f) (uniformCube d) ≤
          ENNReal.ofReal
            (Real.sqrt d *
              (((N - d * L) / (n * L) : ℕ) : ℝ) ^
                (-((L / ((d - n + n - 1) / n) : ℕ) : ℤ))) := by
  set w : ℕ := (N - d * L) / (n * L)
  set q : ℕ := (d - n + n - 1) / n
  set r : ℕ := L / q
  have hw : 1 ≤ w := by
    have h1 : n * L ≤ N - d * L := by
      have : d * L + n * L = (d + n) * L := by ring
      omega
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (by simpa using h1)
  have hq_pos : 1 ≤ q := by
    have : n ≤ d - n + n - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using this)
  have hsum : ∑ i : Fin n, evenOutputSplit n d i = d := sum_evenOutputSplit hn
  -- Build the `n` parallel 1D-to-`d_i` tent-map networks, each of length `L + 1`
  let blocks : Fin n → NeuralNetwork.ANN := fun i ↦
    ⟨1, evenOutputSplit n d i, singleInputTentChain w r (evenOutputSplit n d i) L hL⟩
  have hlen_blocks : ∀ i : Fin n, (blocks i).length = L + 1 := fun i ↦
    length_singleInputTentChain w r (evenOutputSplit n d i) L hL
  let Φ_par : NeuralNetwork.ANN :=
    NeuralNetwork.ANN.parallelize (L + 1) blocks
  -- Cast input dimension `∑ i : Fin n, 1 = n` and output dimension `∑ i, evenOutputSplit n d i = d`
  have hin_par : Φ_par.inDim = n := by
    simp [Φ_par, blocks]
  have hout_par : Φ_par.outDim = d := by
    rw [NeuralNetwork.ANN.outDim_parallelize hlen_blocks]
    exact hsum
  have hlen_par : Φ_par.length = L + 1 :=
    NeuralNetwork.ANN.length_parallelize (by omega) blocks
  have hhid_len : Φ_par.hiddenLength = L := by
    rw [NeuralNetwork.ANN.hiddenLength_def, hlen_par]; omega
  -- Bound hidden nodes of `Φ_par` by `N`
  have hhid_nodes : hiddenNodes Φ_par ≤ N := by
    rw [hiddenNodes_def, hlen_par]
    have hdim_eq : ∀ j ∈ Finset.Ico 1 (L + 1), Φ_par.dimAt j = d + n * w := fun j hj ↦ by
      have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      rw [NeuralNetwork.ANN.dimAt_parallelize (by omega) blocks (by omega)]
      have hterm : ∀ i : Fin n, (blocks i).dimAt j = evenOutputSplit n d i + w := fun i ↦
        dimAt_singleInputTentChain w r (evenOutputSplit n d i) L hL hj1 (by omega)
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [Finset.sum_congr rfl hdim_eq, Finset.sum_const, Nat.card_Ico,
      show L + 1 - 1 = L by omega, smul_eq_mul]
    have hmul_le : n * L * w ≤ N - d * L := by
      rw [mul_comm (n * L) w]
      exact Nat.div_mul_le_self (N - d * L) (n * L)
    have hcalc : L * (d + n * w) = d * L + n * L * w := by ring
    have hdL_le : d * L ≤ N := by
      have : d * L ≤ (d + n) * L := Nat.mul_le_mul_right L (by omega)
      omega
    omega
  -- Build a dimension-exact wrapper with `inDim = n`, `outDim = d` using `ANNChain.cast`
  let Φ : NeuralNetwork.ANN :=
    ⟨n, d, Φ_par.chain.cast hin_par hout_par⟩
  have hΦ_in : Φ.inDim = n := rfl
  have hΦ_out : Φ.outDim = d := rfl
  have hΦ_len : Φ.length = Φ_par.length := by
    simp [Φ, NeuralNetwork.ANN.length]
  have hΦ_hlen : Φ.hiddenLength = L := by
    rw [NeuralNetwork.ANN.hiddenLength_def, hΦ_len, hlen_par]; omega
  have hΦ_hnodes : hiddenNodes Φ ≤ N := by
    have heq : hiddenNodes Φ = hiddenNodes Φ_par := by
      rw [hiddenNodes_def, hiddenNodes_def, hΦ_len]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Φ, NeuralNetwork.ANN.dimAt]
    rw [heq]; exact hhid_nodes
  refine ⟨Φ, hΦ_in, hΦ_out, hΦ_hlen, hΦ_hnodes, ?_⟩
  intro hin hout
  -- Show `f` agrees with `iteratedTentMap (w ^ r) (evenOutputSplit n d) hsum` on `unitCube n`
  have hf_eq : ∀ x ∈ unitCube n,
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin n) ℝ x)) =
      iteratedTentMap (w ^ r) (evenOutputSplit n d) hsum x := by
    intro x hx
    rw [mem_unitCube] at hx
    ext j
    simp only [iteratedTentMap,
      NeuralNetwork.ANN.realizeAt, Φ, NeuralNetwork.ANN.realize,
      NeuralNetwork.ANNChain.realize_cast]
    set p := (blockEquiv (evenOutputSplit n d) hsum).symm j
    let v : (i : Fin n) → Fin (blocks i).inDim → ℝ := fun i ↦ ![x i]
    have hvin : NeuralNetwork.castVec hin_par
          (NeuralNetwork.castVec hin (EuclideanSpace.equiv (Fin n) ℝ x)) =
        NeuralNetwork.sigmaConcatVec v := by
      funext idx
      rw [NeuralNetwork.castVec_apply, NeuralNetwork.castVec_apply]
      let idx' : Fin (∑ i, (blocks i).inDim) := idx
      set q := finSigmaFinEquiv.symm idx'
      have hidx : idx' = finSigmaFinEquiv q := (finSigmaFinEquiv.apply_symm_apply idx').symm
      have hq2 : q.2 = ⟨0, by dsimp [blocks]; omega⟩ := Fin.ext (by
        change q.2.val = 0
        have hlt : q.2.val < 1 := q.2.isLt
        omega)
      change x.ofLp ((idx.cast hin_par).cast hin) = NeuralNetwork.sigmaConcatVec v idx'
      rw [hidx, NeuralNetwork.sigmaConcatVec_apply]
      dsimp only [v]
      rw [hq2]
      change x.ofLp ((idx.cast hin_par).cast hin) = x.ofLp q.1
      refine congrArg x.ofLp (Fin.ext ?_)
      have hval : (finSigmaFinEquiv q).val = q.1.val := by
        simp [blocks, hq2]
      calc ((idx.cast hin_par).cast hin).val = idx'.val := rfl
        _ = (finSigmaFinEquiv q).val := congrArg Fin.val hidx
        _ = q.1.val := hval
    have hreal := NeuralNetwork.ANN.realize_parallelize hlen_blocks NeuralNetwork.relu v
    have hpar_eq : Φ_par.chain.realize NeuralNetwork.relu
          (NeuralNetwork.castVec hin_par
            (NeuralNetwork.castVec hin (EuclideanSpace.equiv (Fin n) ℝ x)))
          (j.cast hout.symm |>.cast hout_par.symm) =
        tentMap ((w ^ r) ^ p.2.val) (x p.1) := by
      rw [hvin]
      have hreal' : Φ_par.chain.realize NeuralNetwork.relu (NeuralNetwork.sigmaConcatVec v) =
          NeuralNetwork.castVec (NeuralNetwork.ANN.outDim_parallelize hlen_blocks)
            (NeuralNetwork.sigmaConcatVec fun i ↦ (blocks i).realize NeuralNetwork.relu (v i)) :=
        hreal
      rw [hreal', NeuralNetwork.castVec_apply]
      have hj_eq : ((j.cast hout.symm).cast hout_par.symm).cast
            (NeuralNetwork.ANN.outDim_parallelize hlen_blocks) = finSigmaFinEquiv p := by
        apply Fin.ext
        have hp := (blockEquiv (evenOutputSplit n d) hsum).apply_symm_apply j
        have hval := congrArg Fin.val hp
        simp [blockEquiv, p]
      rw [hj_eq, NeuralNetwork.sigmaConcatVec_apply]
      have hbound_p : ∀ s : Fin (evenOutputSplit n d p.1), s.val * r ≤ L := fun s ↦ by
        have hs_le : s.val ≤ evenOutputSplit n d p.1 - 1 := by omega
        have hsq : s.val ≤ q := hs_le.trans (evenOutputSplit_sub_one_le hn hnd p.1)
        calc s.val * r ≤ q * (L / q) := Nat.mul_le_mul_right r hsq
          _ ≤ L := Nat.mul_div_le L q
      exact realize_singleInputTentChain w r (evenOutputSplit n d p.1) L hL hw hbound_p
        (hx p.1) p.2
    simpa [NeuralNetwork.castVec_apply] using hpar_eq
  -- Since `f = iteratedTentMap ...` on `unitCube n`, their pushforwards of `uniformCube n` agree!
  have hmap_eq :
      (uniformCube n).map
        (fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
          (Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin n) ℝ x))) =
      (uniformCube n).map (iteratedTentMap (w ^ r) (evenOutputSplit n d) hsum) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_mem_unitCube n] with x hx
    exact hf_eq x hx
  dsimp only
  rw [hmap_eq]
  have hwr_pos : 1 ≤ w ^ r := one_le_pow₀ hw
  have hbound := iteratedTentMap_wasserstein1_le hwr_pos (evenOutputSplit n d) hsum
  have hrhs : Real.sqrt d / ((w ^ r : ℕ) : ℝ) =
      Real.sqrt d * ((w : ℝ) ^ (-(r : ℤ))) := by
    push_cast
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rwa [hrhs] at hbound

/-- **Theorem 2.1 (`onedtentmapconstruction`)**: Specialization of Theorem 2.2 to univariate input
`n = 1` and output dimension `d ≥ 2`: for `L ≥ 1` hidden layers and `N ≥ (d + 1) * L` hidden nodes,
there exists a ReLU neural network `Φ : ℝ → ℝ^d` achieving
`W(Φ # U([0, 1]), U([0, 1]^d)) ≤ √d * ⌊(N - d L) / L⌋ ^ (- ⌊L / (d - 1)⌋)`. -/
theorem onedtentmapconstruction {d N L : ℕ}
    (hd : 2 ≤ d) (hL : 1 ≤ L) (hN : (d + 1) * L ≤ N) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 1 ∧ Φ.outDim = d ∧ Φ.hiddenLength = L ∧ hiddenNodes Φ ≤ N ∧
      ∀ (hin : Φ.inDim = 1) (hout : Φ.outDim = d),
        let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d) :=
          fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
            (Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin 1) ℝ x))
        wasserstein1 ((uniformCube 1).map f) (uniformCube d) ≤
          ENNReal.ofReal
            (Real.sqrt d * (((N - d * L) / L : ℕ) : ℝ) ^ (-((L / (d - 1) : ℕ) : ℤ))) := by
  have h := multidtentmapconstruction (n := 1) (d := d) (N := N) (L := L)
    le_rfl (by omega) hL hN
  simpa [show d - 1 + 1 - 1 = d - 1 by omega] using h

end Papers.arxiv_1810_11158
