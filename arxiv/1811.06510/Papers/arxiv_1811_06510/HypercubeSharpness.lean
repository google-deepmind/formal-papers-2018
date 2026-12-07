module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v4 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.Hypercube

import Mathlib.Data.Nat.Choose.Central

/-!
# Sharpness and Non-Vacuity Witnesses for the Hypercube Theorem

This module formalizes the sharpness example accompanying Theorem 1 (lines 206–212) of
Rao and Yehudayoff, *"Anti-concentration in most directions"* (`arXiv:1811.06510v4`, `CC BY 4.0`),
together with a concrete intended-domain non-vacuity witness for `thm_main`:

1. **General block sharpness construction (`exists_zero_inner_sharpness_witness_split`)**: for any
   `a, b : ℕ`, in dimension `n = 2a + 2b` (modeling `(1 - β) n = 2a` and `β n = 2b`), constructs
   explicit subsets `A, B ⊆ {±1}^n` of sizes `(2a choose a) ≥ 2^{2a} / (2a + 1)` and
   `(2b choose b) ≥ 2^{2b} / (2b + 1)` satisfying `⟨x, y⟩ = 0` for all `x ∈ A` and `y ∈ B`.
2. **Balanced `4r` specialization (`exists_zero_inner_sharpness_witness`)**: sets `a = b = r` in
   dimension `n = 4r`, matching `|A| · |B| ≥ 2^n / (n / 2 + 1)^2` with zero anti-concentration.
3. **Intended-domain non-vacuity (`thm_main_nonvacuous_witness`)**: exhibits concrete `(β, δ, n, B)`
   with `B ⊂ pmOneFinset n` (`B ≠ pmOneFinset n`) jointly satisfying all hypotheses of `thm_main`
   and producing an explicit good direction `x ∈ pmOneFinset n`.

## Main declarations

* `Papers.arxiv_1811_06510.exists_zero_inner_sharpness_witness_split`:
  two-block sharpness construction for `(1 - β) n = 2a` and `β n = 2b` (lines 206–212).
* `Papers.arxiv_1811_06510.exists_zero_inner_sharpness_witness`:
  balanced `4r` sharpness witness (`⟨x, y⟩ = 0` on `A × B`).
* `Papers.arxiv_1811_06510.thm_main_nonvacuous_witness`:
  concrete intended-domain instantiation of `thm_main`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Sharpness example for Theorem 1 (lines 206–212):
    `exists_zero_inner_sharpness_witness_split`, `exists_zero_inner_sharpness_witness`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section HypercubeSharpness

private lemma sum_filter_lt_eq {a b : ℕ} (f : Fin (2 * a + 2 * b) → ℤ) :
    (∑ j : Fin (2 * a + 2 * b), if j.1 < 2 * a then f j else 0) =
      ∑ j : Fin (2 * a), f ⟨j.1, by omega⟩ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (j : Fin (2 * a)) _ ↦ (⟨j.1, by omega⟩ : Fin (2 * a + 2 * b)))
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro u _ v _ huv
    simpa [Fin.ext_iff] using huv
  · intro w hw
    exact ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro _ _
    rfl

private lemma sum_filter_ge_eq {a b : ℕ} (f : Fin (2 * a + 2 * b) → ℤ) :
    (∑ j : Fin (2 * a + 2 * b), if 2 * a ≤ j.1 then f j else 0) =
      ∑ j : Fin (2 * b), f ⟨2 * a + j.1, by omega⟩ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (j : Fin (2 * b)) _ ↦ (⟨2 * a + j.1, by omega⟩ : Fin (2 * a + 2 * b)))
    ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro u _ v _ huv
    have hval := congrArg Fin.val huv
    ext
    dsimp at hval
    omega
  · intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    refine ⟨⟨w.1 - 2 * a, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp
    omega
  · intro _ _
    rfl

private lemma sum_pmOne_eq_zero_iff_card {m : ℕ} {f : Fin (2 * m) → ℤ}
    (hf : ∀ j, f j = 1 ∨ f j = -1) :
    (∑ j : Fin (2 * m), f j) = 0 ↔ (Finset.univ.filter fun j ↦ f j = 1).card = m := by
  let S := Finset.univ.filter fun j : Fin (2 * m) ↦ f j = 1
  have hite : ∀ j : Fin (2 * m), f j = if f j = 1 then 1 else -1 := fun j ↦ by
    rcases hf j with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hle : S.card ≤ 2 * m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hsum : ∑ j : Fin (2 * m), f j = (S.card : ℤ) - ((2 * m : ℕ) - (S.card : ℤ)) := by
    calc
      ∑ j : Fin (2 * m), f j
        = ∑ j : Fin (2 * m), (if f j = 1 then (1 : ℤ) else -1) :=
            Finset.sum_congr rfl fun j _ ↦ hite j
      _ = ∑ j ∈ S, (1 : ℤ) + ∑ j ∈ Finset.univ \ S, (-1 : ℤ) := by
            rw [Finset.sum_ite]
            congr 1
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp [S]
      _ = (S.card : ℤ) - ((Finset.univ \ S).card : ℤ) := by simp [sub_eq_add_neg]
      _ = (S.card : ℤ) - ((2 * m - S.card : ℕ) : ℤ) := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      _ = (S.card : ℤ) - ((2 * m : ℕ) - (S.card : ℤ)) := by
            rw [Nat.cast_sub hle]
  rw [hsum]
  change (S.card : ℤ) - ((2 * m : ℕ) - (S.card : ℤ)) = 0 ↔ S.card = m
  omega

private lemma choose_two_mul_ge (m : ℕ) :
    (2 : ℝ) ^ (2 * m) / (2 * (m : ℝ) + 1) ≤ (((2 * m).choose m : ℕ) : ℝ) := by
  have hnat := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at hnat
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4] at hnat
  have hr' : ((2 ^ (2 * m) : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).choose m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_pow, Nat.cast_ofNat] at hr'
  rw [div_le_iff₀ (by positivity)]
  push_cast at hr' ⊢
  linarith

/-- **General two-block sharpness construction for Theorem 1 (lines 206–212)**:
for any `a, b : ℕ`, in dimension `n = 2a + 2b` (representing `(1 - β) n = 2a` and `β n = 2b`),
there exist sets `A, B ⊆ pmOneFinset (2 * a + 2 * b)` of cardinalities `(2 * a).choose a` and
`(2 * b).choose b` (at least `2^{2a} / (2a + 1)` and `2^{2b} / (2b + 1)`) such that `⟨x, y⟩ = 0`
for all `x ∈ A` and `y ∈ B`, hence `Pr_{Y ∈ B}[⟨x, Y⟩ = 0] = 1` for every `x ∈ A`. -/
theorem exists_zero_inner_sharpness_witness_split (a b : ℕ) :
    ∃ A B : Finset (Fin (2 * a + 2 * b) → ℤ),
      A ⊆ pmOneFinset (2 * a + 2 * b) ∧ B ⊆ pmOneFinset (2 * a + 2 * b) ∧
      A.card = (2 * a).choose a ∧ B.card = (2 * b).choose b ∧
      (2 : ℝ) ^ (2 * a) / (2 * (a : ℝ) + 1) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (2 * b) / (2 * (b : ℝ) + 1) ≤ (B.card : ℝ) ∧
      (∀ x ∈ A, ∀ y ∈ B, dotProduct x y = 0) ∧
      (∀ x ∈ A, ((B.filter fun y ↦ dotProduct x y = 0).card : ℝ) / (B.card : ℝ) = 1) := by
  classical
  let B : Finset (Fin (2 * a + 2 * b) → ℤ) := (pmOneFinset (2 * a + 2 * b)).filter fun y ↦
    (∀ j : Fin (2 * a + 2 * b), j.1 < 2 * a → y j = 1) ∧
      (∑ j : Fin (2 * a + 2 * b), if 2 * a ≤ j.1 then y j else 0) = 0
  let A : Finset (Fin (2 * a + 2 * b) → ℤ) := (pmOneFinset (2 * a + 2 * b)).filter fun x ↦
    (∀ j : Fin (2 * a + 2 * b), 2 * a ≤ j.1 → x j = 1) ∧
      (∑ j : Fin (2 * a + 2 * b), if j.1 < 2 * a then x j else 0) = 0
  let Pa := (Finset.univ : Finset (Fin (2 * a))).powersetCard a
  let Pb := (Finset.univ : Finset (Fin (2 * b))).powersetCard b
  have hPa_card : Pa.card = (2 * a).choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hPb_card : Pb.card = (2 * b).choose b := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hAcard : A.card = (2 * a).choose a := by
    rw [← hPa_card]
    refine Finset.card_bij
      (fun x _ ↦ Finset.univ.filter fun j : Fin (2 * a) ↦ x ⟨j.1, by omega⟩ = 1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_pmOneFinset_iff] at hx
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hsum : ∑ j : Fin (2 * a), x ⟨j.1, by omega⟩ = 0 :=
        (sum_filter_lt_eq x).symm.trans hx.2.2
      exact (sum_pmOne_eq_zero_iff_card fun j ↦ hx.1 ⟨j.1, by omega⟩).mp hsum
    · intro x₁ hx₁ x₂ hx₂ hS
      rw [Finset.mem_filter, mem_pmOneFinset_iff] at hx₁ hx₂
      ext j
      by_cases hj : j.1 < 2 * a
      · have hiff : x₁ j = 1 ↔ x₂ j = 1 := by
          have hj' := congrArg (⟨j.1, hj⟩ ∈ ·) hS
          simpa using hj'
        rcases hx₁.1 j with h1 | hm1 <;> rcases hx₂.1 j with h2 | hm2
        · exact h1.trans h2.symm
        · exact absurd (hiff.mp h1) (by omega)
        · exact absurd (hiff.mpr h2) (by omega)
        · exact hm1.trans hm2.symm
      · have hge : 2 * a ≤ j.1 := by omega
        exact (hx₁.2.1 j hge).trans (hx₂.2.1 j hge).symm
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      let x : Fin (2 * a + 2 * b) → ℤ := fun j ↦
        if h : j.1 < 2 * a then (if (⟨j.1, h⟩ : Fin (2 * a)) ∈ S then 1 else -1) else 1
      have hx_cube : x ∈ pmOneFinset (2 * a + 2 * b) := by
        rw [mem_pmOneFinset_iff]
        intro j
        dsimp [x]
        split_ifs <;> simp
      have hx_ge : ∀ j : Fin (2 * a + 2 * b), 2 * a ≤ j.1 → x j = 1 := fun j hj ↦ by
        dsimp [x]; split_ifs <;> omega
      have hx_filter :
          (Finset.univ.filter fun j : Fin (2 * a) ↦ x ⟨j.1, by omega⟩ = 1) = S := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [x]
        split_ifs with h1 h2
        · exact iff_of_true rfl h2
        · exact iff_of_false (by decide) h2
        · exact absurd j.2 h1
      have hx_sum : (∑ j : Fin (2 * a + 2 * b), if j.1 < 2 * a then x j else 0) = 0 := by
        rw [sum_filter_lt_eq]
        refine (sum_pmOne_eq_zero_iff_card fun j ↦ ?_).mpr ?_
        · dsimp [x]; split_ifs <;> simp
        · rw [hx_filter]
          exact hS.2
      exact ⟨x, Finset.mem_filter.mpr ⟨hx_cube, hx_ge, hx_sum⟩, hx_filter⟩
  have hBcard : B.card = (2 * b).choose b := by
    rw [← hPb_card]
    refine Finset.card_bij
      (fun y _ ↦ Finset.univ.filter fun j : Fin (2 * b) ↦ y ⟨2 * a + j.1, by omega⟩ = 1)
      ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter, mem_pmOneFinset_iff] at hy
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hsum : ∑ j : Fin (2 * b), y ⟨2 * a + j.1, by omega⟩ = 0 :=
        (sum_filter_ge_eq y).symm.trans hy.2.2
      exact (sum_pmOne_eq_zero_iff_card fun j ↦ hy.1 ⟨2 * a + j.1, by omega⟩).mp hsum
    · intro y₁ hy₁ y₂ hy₂ hS
      rw [Finset.mem_filter, mem_pmOneFinset_iff] at hy₁ hy₂
      ext j
      by_cases hj : j.1 < 2 * a
      · exact (hy₁.2.1 j hj).trans (hy₂.2.1 j hj).symm
      · have hjlt : j.1 - 2 * a < 2 * b := by omega
        have hidx : (⟨2 * a + (⟨j.1 - 2 * a, hjlt⟩ : Fin (2 * b)).1, by omega⟩ :
            Fin (2 * a + 2 * b)) = j := by
          ext; dsimp; omega
        have hiff : y₁ j = 1 ↔ y₂ j = 1 := by
          have hj' := congrArg (⟨j.1 - 2 * a, hjlt⟩ ∈ ·) hS
          simpa [hidx] using hj'
        rcases hy₁.1 j with h1 | hm1 <;> rcases hy₂.1 j with h2 | hm2
        · exact h1.trans h2.symm
        · exact absurd (hiff.mp h1) (by omega)
        · exact absurd (hiff.mpr h2) (by omega)
        · exact hm1.trans hm2.symm
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      let y : Fin (2 * a + 2 * b) → ℤ := fun j ↦
        if h : 2 * a ≤ j.1 then
          (if (⟨j.1 - 2 * a, by omega⟩ : Fin (2 * b)) ∈ S then 1 else -1)
        else 1
      have hy_cube : y ∈ pmOneFinset (2 * a + 2 * b) := by
        rw [mem_pmOneFinset_iff]
        intro j
        dsimp [y]
        split_ifs <;> simp
      have hy_lt : ∀ j : Fin (2 * a + 2 * b), j.1 < 2 * a → y j = 1 := fun j hj ↦ by
        dsimp [y]; split_ifs <;> omega
      have hy_filter :
          (Finset.univ.filter fun j : Fin (2 * b) ↦ y ⟨2 * a + j.1, by omega⟩ = 1) = S := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [y]
        split_ifs with h1 h2
        · have hidx : (⟨2 * a + j.1 - 2 * a, by omega⟩ : Fin (2 * b)) = j := by
            ext; dsimp; omega
          rw [hidx] at h2
          exact iff_of_true rfl h2
        · have hidx : (⟨2 * a + j.1 - 2 * a, by omega⟩ : Fin (2 * b)) = j := by
            ext; dsimp; omega
          rw [hidx] at h2
          exact iff_of_false (by decide) h2
        · omega
      have hy_sum : (∑ j : Fin (2 * a + 2 * b), if 2 * a ≤ j.1 then y j else 0) = 0 := by
        rw [sum_filter_ge_eq]
        refine (sum_pmOne_eq_zero_iff_card fun j ↦ ?_).mpr ?_
        · dsimp [y]; split_ifs <;> simp
        · rw [hy_filter]
          exact hS.2
      exact ⟨y, Finset.mem_filter.mpr ⟨hy_cube, hy_lt, hy_sum⟩, hy_filter⟩
  have hdot : ∀ x ∈ A, ∀ y ∈ B, dotProduct x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rw [dotProduct]
    have hpt : ∀ j : Fin (2 * a + 2 * b), x j * y j =
        (if j.1 < 2 * a then x j else 0) + (if 2 * a ≤ j.1 then y j else 0) := by
      intro j
      by_cases hj : j.1 < 2 * a
      · rw [hy.2.1 j hj, mul_one]
        simp only [hj, ↓reduceIte, show ¬ 2 * a ≤ j.1 by omega, add_zero]
      · have hge : 2 * a ≤ j.1 := by omega
        rw [hx.2.1 j hge, one_mul]
        simp only [hj, ↓reduceIte, hge, zero_add]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, hx.2.2, hy.2.2, add_zero]
  refine ⟨A, B, Finset.filter_subset _ _, Finset.filter_subset _ _, hAcard, hBcard,
    hAcard ▸ choose_two_mul_ge a, hBcard ▸ choose_two_mul_ge b, hdot, fun x hx ↦ ?_⟩
  have hfilt : B.filter (fun y ↦ dotProduct x y = 0) = B :=
    Finset.filter_eq_self.mpr fun y hy ↦ hdot x hx y hy
  have hBpos : (0 : ℝ) < B.card := by
    rw [hBcard]
    exact_mod_cast Nat.choose_pos (by omega : b ≤ 2 * b)
  rw [hfilt, div_self hBpos.ne']

/-- **Balanced `4r` sharpness witness for Theorem 1 (lines 206–212)**: specialization of
`exists_zero_inner_sharpness_witness_split` to `a = b = r`, giving `A, B ⊆ pmOneFinset (4 * r)` of
size `(2 * r).choose r ≥ 2^{2r} / (2r + 1)` with `⟨x, y⟩ = 0` on `A × B`. -/
theorem exists_zero_inner_sharpness_witness (r : ℕ) :
    ∃ A B : Finset (Fin (4 * r) → ℤ),
      A ⊆ pmOneFinset (4 * r) ∧ B ⊆ pmOneFinset (4 * r) ∧
      A.card = (2 * r).choose r ∧ B.card = (2 * r).choose r ∧
      (2 : ℝ) ^ (2 * r) / (2 * (r : ℝ) + 1) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (2 * r) / (2 * (r : ℝ) + 1) ≤ (B.card : ℝ) ∧
      (∀ x ∈ A, ∀ y ∈ B, dotProduct x y = 0) ∧
      (∀ x ∈ A, ((B.filter fun y ↦ dotProduct x y = 0).card : ℝ) / (B.card : ℝ) = 1) := by
  have h4 : 2 * r + 2 * r = 4 * r := by ring
  rw [← h4]
  exact exists_zero_inner_sharpness_witness_split r r

/-- **Intended-domain non-vacuity witness for `thm_main`**: for `β = 1 / 2`, `δ = 1 / 4`, `n = 8`,
and the half-cube `B = {y ∈ {±1}^8 | y 0 = 1}` of cardinality `2^7 = 128 ≥ 2^4`, `thm_main` yields
`C > 0` and at least one good direction `x ∈ {±1}^8` with `∀ k, Pr_{Y ∈ B}[⟨x, Y⟩ = k] ≤ C / √8`. -/
theorem thm_main_nonvacuous_witness :
    ∃ C : ℝ, 0 < C ∧ ∃ B : Finset (Fin 8 → ℤ),
      B ⊆ pmOneFinset 8 ∧ B.card = 128 ∧ (2 : ℝ) ^ ((1 / 2 : ℝ) * 8) ≤ (B.card : ℝ) ∧
      ∃ x ∈ pmOneFinset 8, ∀ k : ℤ,
        ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) ≤ C / Real.sqrt 8 := by
  classical
  obtain ⟨C, hC_pos, hmain⟩ := thm_main (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  let B : Finset (Fin 8 → ℤ) := (pmOneFinset 8).filter fun y ↦ y 0 = 1
  have hBsub : B ⊆ pmOneFinset 8 := Finset.filter_subset _ _
  have hBcard : B.card = 128 := by
    let e : (Fin 7 → ℤ) → (Fin 8 → ℤ) := fun z ↦ Fin.cons 1 z
    have hbij : B.card = (pmOneFinset 7).card := by
      refine (Finset.card_bij (fun z _ ↦ e z) ?_ ?_ ?_).symm
      · intro z hz
        rw [mem_pmOneFinset_iff] at hz
        rw [Finset.mem_filter, mem_pmOneFinset_iff]
        refine ⟨fun i ↦ Fin.cases (Or.inl rfl) hz i, rfl⟩
      · intro a _ b _ hab
        ext i
        simpa [e] using congrFun hab i.succ
      · intro y hy
        rw [Finset.mem_filter, mem_pmOneFinset_iff] at hy
        refine ⟨Fin.tail y, mem_pmOneFinset_iff.mpr fun j ↦ hy.1 j.succ, ?_⟩
        ext i
        refine Fin.cases hy.2.symm (fun _ ↦ rfl) i
    rw [hbij, card_pmOneFinset]
    norm_num
  have hBge : (2 : ℝ) ^ ((1 / 2 : ℝ) * 8) ≤ (B.card : ℝ) := by
    rw [hBcard]
    norm_num
  have hbad := hmain 8 (by norm_num) B hBsub hBge
  let BadSet : Set (Fin 8 → ℤ) := {x ∈ pmOneCube 8 | ∃ k : ℤ,
    C / Real.sqrt 8 < ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}
  let Bad : Finset (Fin 8 → ℤ) := (pmOneFinset 8).filter fun x ↦
    ∃ k : ℤ, C / Real.sqrt 8 < ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)
  have hBad_eq : BadSet = (Bad : Set (Fin 8 → ℤ)) := by
    ext x
    simp [BadSet, Bad]
  have hBad_lt : Bad.card < (pmOneFinset 8).card := by
    have hnc : (BadSet.ncard : ℝ) ≤ (2 : ℝ) ^ ((8 : ℕ) * (1 - 1 / 2 + 1 / 4 : ℝ)) := by
      simpa [BadSet] using hbad
    rw [hBad_eq, Set.ncard_coe_finset] at hnc
    have h2 : (2 : ℝ) ^ ((8 : ℕ) * (1 - 1 / 2 + 1 / 4 : ℝ)) = 64 := by norm_num
    have h3 : (Bad.card : ℝ) < (256 : ℝ) := by linarith
    have h4 : Bad.card < 256 := by exact_mod_cast h3
    rw [card_pmOneFinset]
    omega
  have hdiff : ((pmOneFinset 8) \ Bad).Nonempty :=
    Finset.nonempty_of_ne_empty fun hemp ↦ by
      have hsub : pmOneFinset 8 ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
  obtain ⟨x, hx⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx
  refine ⟨C, hC_pos, B, hBsub, hBcard, hBge, x, hx.1, fun k ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hx.2 ⟨hx.1, k, hlt⟩

end HypercubeSharpness

end Papers.arxiv_1811_06510
