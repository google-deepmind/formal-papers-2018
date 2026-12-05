module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.BfsBurning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-One Statistics and Uprooted Trees by Root Degree (Theorem 3.7)

This module formalizes Theorem 3.7 of Dochtermann and King (`arXiv:1806.04289v4`): for `n ≥ 2` and
`2 ≤ s ≤ n`, deleting the last degree-`1` entry of a spherical parking function
`x ∈ ∂(stan_n^{n-2})`, applying Algorithm 2 (`bfsBurnEquiv`), and relabeling `0 ↦ j`,
`t.succ ↦ j.succAbove t` gives a bijection `sphericalBfsUprootedEquiv` between
`sphericalParkingFunctions n` and uprooted trees on `Fin n` sending elements with `s` entries equal
to `1` to uprooted trees of root degree `s - 1`.

## Main declarations

- `degreeOneCount`, `rootSwapEquiv`, `isSphericalParkingFunction_iff_card_le`,
  `sphericalEquivLastOneParking`, `sphericalDegree_eq_sum_lastOneParking_add`:
  prime-parking deletion and root-relabeling infrastructure shared with `DfsBurning.lean`.
- `sphericalBfsUprootedEquiv`, `sphericalBfsUprootedEquiv_rootDegree`:
  BFS-burning bijection preserving root degree.
- `card_sphericalParkingFunctions_degreeOneCount_eq_uprooted`,
  `card_sphericalParkingFunctions_degreeOneCount`,
  `card_sphericalParkingFunctions_degreeOneCount_of_lt`,
  `card_sphericalParkingFunctions_degreeOneCount_cast_rat`: Theorem 3.7.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.2, Theorem 3.7: `degreeOneCount`, `sphericalBfsUprootedEquiv`,
    `card_sphericalParkingFunctions_degreeOneCount_eq_uprooted`,
    `card_sphericalParkingFunctions_degreeOneCount`,
    `card_sphericalParkingFunctions_degreeOneCount_of_lt`,
    `card_sphericalParkingFunctions_degreeOneCount_cast_rat`.
-/

public section

namespace Papers.arxiv_1806_04289

open Combinatorics SimpleGraph

/-! ### 2. Relabeling Bijection and Theorem 3.7 (`O(n, s)`) -/

section Theorem37

/-- Number of degree-`1` variables (coordinates equal to `1`) in `x : Fin n → Fin n`. -/
@[expose] def degreeOneCount {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (x i).1 = 1).card

/-- Definitional unfolding of `degreeOneCount`. -/
lemma degreeOneCount_def {n : ℕ} (x : Fin n → Fin n) :
    degreeOneCount x = (Finset.univ.filter fun i : Fin n ↦ (x i).1 = 1).card := by
  rfl

/-- Order-preserving root relabeling `Fin (m + 1) ≃ Fin (m + 1)` sending `0 ↦ j` and
`t.succ ↦ j.succAbove t` (matching `Parking.tex:539` and `589`). -/
@[expose] def rootSwapEquiv {m : ℕ} (j : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases j (fun t ↦ j.succAbove t)
  invFun v :=
    if h : v = j then 0
    else if hlt : v.1 < j.1 then (⟨v.1, by have := j.2; omega⟩ : Fin m).succ
    else (⟨v.1 - 1, by
      have hv := v.2
      have hne : v.1 ≠ j.1 := fun he ↦ h (Fin.ext he)
      omega⟩ : Fin m).succ
  left_inv x := by
    refine Fin.cases (by simp) (fun t ↦ ?_) x
    have hne : j.succAbove t ≠ j := Fin.succAbove_ne j t
    dsimp only
    rw [Fin.cases_succ, dite_eq_right hne]
    by_cases hlt : t.1 < j.1
    · have hval : (j.succAbove t).1 = t.1 := by
        rw [Fin.succAbove_of_castSucc_lt j t (Fin.mk_lt_mk.mpr hlt)]; rfl
      have hlt' : (j.succAbove t).1 < j.1 := by rw [hval]; exact hlt
      rw [dite_eq_left hlt']
      exact congrArg Fin.succ (Fin.ext hval)
    · have hval : (j.succAbove t).1 = t.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc j t (Fin.le_iff_val_le_val.mpr (not_lt.mp hlt))]; rfl
      have hnot : ¬ (j.succAbove t).1 < j.1 := by rw [hval]; omega
      rw [dite_eq_right hnot]
      exact congrArg Fin.succ (Fin.ext (by change (j.succAbove t).1 - 1 = t.1; omega))
  right_inv v := by
    dsimp only
    by_cases hv : v = j
    · subst hv; simp
    · rw [dite_eq_right hv]
      by_cases hlt : v.1 < j.1
      · rw [dite_eq_left hlt, Fin.cases_succ]
        apply Fin.ext
        rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr (by exact hlt))]
        rfl
      · rw [dite_eq_right hlt, Fin.cases_succ]
        have hne : v.1 ≠ j.1 := fun he ↦ hv (Fin.ext he)
        have hgt : j.1 < v.1 := by omega
        apply Fin.ext
        rw [Fin.succAbove_of_le_castSucc j _ (Fin.le_iff_val_le_val.mpr (by
          change j.1 ≤ v.1 - 1; omega))]
        change (v.1 - 1) + 1 = v.1
        omega

@[simp]
lemma rootSwapEquiv_zero {m : ℕ} (j : Fin (m + 1)) : rootSwapEquiv j 0 = j := by
  rfl

@[simp]
lemma rootSwapEquiv_succ {m : ℕ} (j : Fin (m + 1)) (t : Fin m) :
    rootSwapEquiv j t.succ = j.succAbove t := by
  rfl

/-- `rootSwapEquiv j` is strictly order-preserving on non-root vertices `t.succ`. -/
lemma rootSwapEquiv_succ_lt_iff {m : ℕ} (j : Fin (m + 1)) (t₁ t₂ : Fin m) :
    rootSwapEquiv j t₁.succ < rootSwapEquiv j t₂.succ ↔ t₁ < t₂ := by
  simp only [rootSwapEquiv_succ, Fin.succAbove_lt_succAbove_iff]

/-- Prefix-count characterization of `IsSphericalParkingFunction` for `n ≥ 2`:
`∀ i, 1 ≤ (x i).1` and `∀ t, 1 ≤ t → t ≤ n - 1 → t + 1 ≤ |{i | (x i).1 ≤ t}|`. -/
theorem isSphericalParkingFunction_iff_card_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin n) :
    IsSphericalParkingFunction x ↔
      (∀ i : Fin n, 1 ≤ (x i).1) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ n - 1 →
          t + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ t).card := by
  rw [isSphericalParkingFunction_iff_card hn x]
  have hcomp : ∀ t : ℕ,
      (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ t).card +
        (Finset.univ.filter fun i : Fin n ↦ t + 1 ≤ (x i).1).card = n := fun t ↦ by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ t)
        (Finset.univ.filter fun i : Fin n ↦ t + 1 ≤ (x i).1) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion :
        (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ t) ∪
          (Finset.univ.filter fun i : Fin n ↦ t + 1 ≤ (x i).1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨hpos, htail⟩
    refine ⟨hpos, fun t ht1 htn ↦ ?_⟩
    have hr := htail (n - t) (by omega) (by omega)
    have hsub : n - (n - t) + 1 = t + 1 := by omega
    rw [hsub] at hr
    have hc := hcomp t
    omega
  · rintro ⟨hpos, hpref⟩
    refine ⟨hpos, fun r hr1 hrn ↦ ?_⟩
    have ht := hpref (n - r) (by omega) (by omega)
    have hc := hcomp (n - r)
    omega

/-- Every spherical parking function of length `m + 1` (`1 ≤ m`) has at least two entries equal
to `1`. -/
theorem two_le_degreeOneCount_of_spherical {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → Fin (m + 1)} (hx : IsSphericalParkingFunction x) :
    2 ≤ degreeOneCount x := by
  have hcard := (isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x).mp hx
  have h1 := hcard.2 1 le_rfl (by omega)
  have hsub : (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i).1 ≤ 1) ⊆
      Finset.univ.filter fun i : Fin (m + 1) ↦ (x i).1 = 1 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hpos := hcard.1 i
    omega
  rw [degreeOneCount_def]
  exact le_trans h1 (Finset.card_le_card hsub)

/-- Deleting any `1`-entry from a spherical parking function of length `m + 1` (`1 ≤ m`) and
subtracting `1` from the remaining entries produces a parking function of length `m`. -/
theorem isParkingFunction_deleteOne {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → Fin (m + 1)} (hx : IsSphericalParkingFunction x)
    {j : Fin (m + 1)} (hj : (x j).1 = 1) :
    IsParkingFunction (fun t : Fin m ↦
      (⟨(x (j.succAbove t)).1 - 1, by
        have hlt := (x (j.succAbove t)).2
        have hpos := ((isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x).mp hx).1
          (j.succAbove t)
        omega⟩ : Fin m)) := by
  have hcard := (isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x).mp hx
  rw [isParkingFunction_iff]
  intro r
  have hr := hcard.2 (r.1 + 1) (by omega) (by omega)
  have hsplit : (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i).1 ≤ r.1 + 1).card =
      1 + (Finset.univ.filter fun t : Fin m ↦ (x (j.succAbove t)).1 ≤ r.1 + 1).card := by
    have hmem : j ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ (x i).1 ≤ r.1 + 1 := by
      simp [hj]
    rw [← Finset.card_erase_add_one hmem, add_comm]
    congr 1
    exact Eq.symm <| Finset.card_bij (fun (t : Fin m) _ ↦ j.succAbove t)
      (fun t ht ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun i hi ↦ by
        obtain ⟨hne, hi_f⟩ := Finset.mem_erase.mp hi
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi_f).2⟩, rfl⟩)
  have hfilt : (Finset.univ.filter fun t : Fin m ↦
      (⟨(x (j.succAbove t)).1 - 1, by
        have hlt := (x (j.succAbove t)).2
        have hpos := hcard.1 (j.succAbove t); omega⟩ : Fin m) ≤ r) =
      Finset.univ.filter fun t : Fin m ↦ (x (j.succAbove t)).1 ≤ r.1 + 1 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    have hpos := hcard.1 (j.succAbove t)
    omega
  rw [hfilt]
  omega

/-- Inserting `1` at position `j` and adding `1` to every entry of a parking function `p` of length
`m` (`1 ≤ m`) yields a spherical parking function of length `m + 1`. -/
theorem isSphericalParkingFunction_insertOne {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1))
    {p : Fin m → Fin m} (hp : IsParkingFunction p) :
    IsSphericalParkingFunction (fun v : Fin (m + 1) ↦
      Fin.cases ⟨1, by omega⟩ (fun t ↦ (p t).succ) ((rootSwapEquiv j).symm v)) := by
  set x : Fin (m + 1) → Fin (m + 1) :=
    fun v ↦ Fin.cases ⟨1, by omega⟩ (fun t ↦ (p t).succ) ((rootSwapEquiv j).symm v)
  rw [isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x]
  refine ⟨fun v ↦ ?_, fun r hr1 hrm ↦ ?_⟩
  · dsimp only [x]
    refine Fin.cases (by simp) (fun t ↦ by simp) ((rootSwapEquiv j).symm v)
  · rw [isParkingFunction_iff] at hp
    have hr := hp ⟨r - 1, by omega⟩
    have hcard : (Finset.univ.filter fun v : Fin (m + 1) ↦ (x v).1 ≤ r).card =
        1 + (Finset.univ.filter fun t : Fin m ↦ (p t).1 ≤ r - 1).card := by
      have hxj : (x j).1 = 1 := by
        have h0 : (rootSwapEquiv j).symm j = 0 := (rootSwapEquiv j).symm_apply_eq.mpr rfl
        simp [x, h0]
      have hmem : j ∈ Finset.univ.filter fun v : Fin (m + 1) ↦ (x v).1 ≤ r := by
        simp [hxj, hr1]
      rw [← Finset.card_erase_add_one hmem, add_comm]
      congr 1
      refine Eq.symm <| Finset.card_bij (fun (t : Fin m) _ ↦ j.succAbove t)
        (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun v hv ↦ ?_)
      · refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne j t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ?_⟩⟩
        have hsym : (rootSwapEquiv j).symm (j.succAbove t) = t.succ :=
          (rootSwapEquiv j).symm_apply_eq.mpr rfl
        have hpt := (Finset.mem_filter.mp ht).2
        simp only [x, hsym, Fin.cases_succ, Fin.val_succ]
        omega
      · obtain ⟨hne, hv_f⟩ := Finset.mem_erase.mp hv
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
        have hsym : (rootSwapEquiv j).symm (j.succAbove t) = t.succ :=
          (rootSwapEquiv j).symm_apply_eq.mpr rfl
        have hxv := (Finset.mem_filter.mp hv_f).2
        simp only [x, hsym, Fin.cases_succ, Fin.val_succ] at hxv
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    rw [hcard]
    have hfilt : (Finset.univ.filter fun t : Fin m ↦ p t ≤ ⟨r - 1, by omega⟩) =
        Finset.univ.filter fun t : Fin m ↦ (p t).1 ≤ r - 1 := by
      ext t; simp [Fin.le_iff_val_le_val]
    rw [hfilt] at hr
    dsimp only [Fin.val_mk] at hr
    omega

/-- The **prime-parking deletion bijection** used in both Theorem 3.7 (BFS) and Theorem 3.12 (DFS):
for `m ≥ 1`, `sphericalParkingFunctions (m + 1)` bijects with pairs `(j, p)` where `j : Fin (m + 1)`
and `p ∈ parkingFunctions m` satisfies `∀ t, j < j.succAbove t → 0 < (p t).1`. -/
noncomputable def sphericalEquivLastOneParking {m : ℕ} (hm : 1 ≤ m) :
    sphericalParkingFunctions (m + 1) ≃
      {q : Fin (m + 1) × parkingFunctions m //
        ∀ t : Fin m, q.1 < q.1.succAbove t → 0 < (q.2.1 t).1} where
  toFun x :=
    have hx := mem_sphericalParkingFunctions.mp x.2
    have hne : (Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1).Nonempty := by
      have h2 := two_le_degreeOneCount_of_spherical hm hx
      rw [degreeOneCount_def] at h2
      exact Finset.card_pos.mp (by omega)
    let j := (Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1).max' hne
    have hj_mem : j ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1 :=
      Finset.max'_mem _ hne
    have hj_eq : (x.1 j).1 = 1 := (Finset.mem_filter.mp hj_mem).2
    let p : Fin m → Fin m := fun t ↦
      ⟨(x.1 (j.succAbove t)).1 - 1, by
        have hlt := (x.1 (j.succAbove t)).2
        have hpos := ((isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x.1).mp hx).1
          (j.succAbove t)
        omega⟩
    have hp : p ∈ parkingFunctions m :=
      mem_parkingFunctions.mpr (isParkingFunction_deleteOne hm hx hj_eq)
    ⟨(j, ⟨p, hp⟩), fun t hgt ↦ by
      have hpos := ((isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x.1).mp hx).1
        (j.succAbove t)
      have hne1 : (x.1 (j.succAbove t)).1 ≠ 1 := by
        intro h1
        have hle := Finset.le_max' (Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1)
          (j.succAbove t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        exact not_le_of_gt hgt hle
      change 0 < (x.1 (j.succAbove t)).1 - 1
      omega⟩
  invFun q :=
    let j := q.1.1
    let p := q.1.2.1
    let x : Fin (m + 1) → Fin (m + 1) :=
      fun v ↦ Fin.cases (⟨1, by omega⟩ : Fin (m + 1)) (fun t ↦ (p t).succ)
        ((rootSwapEquiv j).symm v)
    ⟨x, mem_sphericalParkingFunctions.mpr
      (isSphericalParkingFunction_insertOne hm j (mem_parkingFunctions.mp q.1.2.2))⟩
  left_inv x := by
    apply Subtype.ext; funext v
    dsimp only
    set S := Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1
    have hne : S.Nonempty := by
      have h2 := two_le_degreeOneCount_of_spherical hm (mem_sphericalParkingFunctions.mp x.2)
      rw [degreeOneCount_def] at h2
      exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) h2)
    let j := S.max' hne
    by_cases hv : v = j
    · subst hv
      have h0 : (rootSwapEquiv j).symm j = 0 := (rootSwapEquiv j).symm_apply_eq.mpr rfl
      rw [h0]
      exact Fin.ext ((Finset.mem_filter.mp (Finset.max'_mem S hne)).2).symm
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hv
      have hsym : (rootSwapEquiv j).symm (j.succAbove t) = t.succ :=
        (rootSwapEquiv j).symm_apply_eq.mpr rfl
      rw [hsym]
      have hpos := ((isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x.1).mp
        (mem_sphericalParkingFunctions.mp x.2)).1 (j.succAbove t)
      apply Fin.ext
      change (x.1 (j.succAbove t)).1 - 1 + 1 = (x.1 (j.succAbove t)).1
      omega
  right_inv q := by
    rcases q with ⟨⟨j, ⟨p, hp⟩⟩, hgt⟩
    let x : Fin (m + 1) → Fin (m + 1) :=
      fun v ↦ Fin.cases (⟨1, by omega⟩ : Fin (m + 1)) (fun t ↦ (p t).succ)
        ((rootSwapEquiv j).symm v)
    have hxj : (x j).1 = 1 := by
      have h0 : (rootSwapEquiv j).symm j = 0 := (rootSwapEquiv j).symm_apply_eq.mpr rfl
      simp [x, h0]
    have hmax : (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i).1 = 1).max'
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩⟩ = j := by
      refine le_antisymm (Finset.max'_le _ _ _ fun i hi ↦ ?_)
        (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
      by_contra hlt
      push Not at hlt
      have hne : i ≠ j := ne_of_gt hlt
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
      have hsym : (rootSwapEquiv j).symm (j.succAbove t) = t.succ :=
        (rootSwapEquiv j).symm_apply_eq.mpr rfl
      have hi1 := (Finset.mem_filter.mp hi).2
      simp only [x, hsym, Fin.cases_succ, Fin.val_succ] at hi1
      have hpos : 0 < (p t).1 := hgt t hlt
      omega
    apply Subtype.ext
    dsimp only
    refine Prod.ext hmax (Subtype.ext (funext fun t ↦ Fin.ext ?_))
    have hsym : (rootSwapEquiv j).symm (j.succAbove t) = t.succ :=
      (rootSwapEquiv j).symm_apply_eq.mpr rfl
    change (x (Fin.succAbove _ t)).1 - 1 = (p t).1
    rw [hmax]
    simp only [x, hsym, Fin.cases_succ, Fin.val_succ]
    omega

/-- `sphericalEquivLastOneParking` maps degree-`1` count `s` to `s - 1` zeros in `p̂`. -/
theorem degreeOneCount_eq_card_zero_add_one {m : ℕ} (hm : 1 ≤ m)
    (x : sphericalParkingFunctions (m + 1)) :
    degreeOneCount x.1 =
      (Finset.univ.filter fun t : Fin m ↦
        ((sphericalEquivLastOneParking hm x).1.2.1 t).1 = 0).card + 1 := by
  have hx := mem_sphericalParkingFunctions.mp x.2
  set S := Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1
  have hne : S.Nonempty := by
    have h2 := two_le_degreeOneCount_of_spherical hm hx
    rw [degreeOneCount_def] at h2
    exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) h2)
  let j := S.max' hne
  have hj_mem : j ∈ S := Finset.max'_mem S hne
  rw [degreeOneCount_def, ← Finset.card_erase_add_one hj_mem]
  congr 1
  refine Finset.card_bij (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun t ht ↦ ?_)
  · exact (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1).choose
  · have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1).choose_spec
    have hi1 : (x.1 i).1 = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (x.1 (j.succAbove _)).1 - 1 = 0
    rw [hspec, hi1]
  · have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi₁).1).choose_spec
    have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi₂).1).choose_spec
    rw [← h1, ← h2, h]
  · refine ⟨j.succAbove t, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · have ht0 : (x.1 (j.succAbove t)).1 - 1 = 0 := (Finset.mem_filter.mp ht).2
      have hpos := ((isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x.1).mp hx).1
        (j.succAbove t)
      omega
    · exact Fin.succAbove_right_injective
        (Fin.exists_succAbove_eq (Fin.succAbove_ne j t)).choose_spec

/-- `sphericalEquivLastOneParking` shifts the sum of entries by `m + 1`. -/
theorem sphericalDegree_eq_sum_lastOneParking_add {m : ℕ} (hm : 1 ≤ m)
    (x : sphericalParkingFunctions (m + 1)) :
    sphericalDegree x.1 =
      (∑ t : Fin m, ((sphericalEquivLastOneParking hm x).1.2.1 t).1) + (m + 1) := by
  have hx := mem_sphericalParkingFunctions.mp x.2
  have hpos := ((isSphericalParkingFunction_iff_card_le (by omega : 2 ≤ m + 1) x.1).mp hx).1
  set S := Finset.univ.filter fun i : Fin (m + 1) ↦ (x.1 i).1 = 1
  have hne : S.Nonempty := by
    have h2 := two_le_degreeOneCount_of_spherical hm hx
    rw [degreeOneCount_def] at h2
    exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) h2)
  let j := S.max' hne
  have hj1 : (x.1 j).1 = 1 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  rw [sphericalDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj1]
  have hsum : ∑ i ∈ Finset.univ.erase j, (x.1 i).1 =
      ∑ t : Fin m, (((sphericalEquivLastOneParking hm x).1.2.1 t).1 + 1) := by
    refine Finset.sum_bij (fun i hi ↦ (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1).choose)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi₁).1).choose_spec
        have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi₂).1).choose_spec
        rw [← h1, ← h2, h])
      (fun t _ ↦ ⟨j.succAbove t, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j t, Finset.mem_univ _⟩,
        Fin.succAbove_right_injective
          (Fin.exists_succAbove_eq (Fin.succAbove_ne j t)).choose_spec⟩)
      (fun i hi ↦ by
        have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1).choose_spec
        have hpi := hpos i
        change (x.1 i).1 = (x.1 (j.succAbove _)).1 - 1 + 1
        rw [hspec]
        omega)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [smul_eq_mul, mul_one]
  omega

/-- **Theorem 3.7 (BFS-burning bijection)**: for `m ≥ 1`, `sphericalParkingFunctions (m + 1)` is in
bijection with uprooted trees `(T, r)` on `Fin (m + 1)`, via deleting the last `1`, running
Algorithm 2 (`bfsBurnEquiv`), and relabeling via `rootSwapEquiv`. -/
noncomputable def sphericalBfsUprootedEquiv {m : ℕ} (hm : 1 ≤ m) :
    sphericalParkingFunctions (m + 1) ≃
      {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) // IsUprootedTree p.1 p.2} := by
  let e1 := sphericalEquivLastOneParking hm
  let e2 : {q : Fin (m + 1) × parkingFunctions m //
        ∀ t : Fin m, q.1 < q.1.succAbove t → 0 < (q.2.1 t).1} ≃
      {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) // IsUprootedTree p.1 p.2} :=
    { toFun := fun ⟨⟨j, p⟩, hgt⟩ ↦
        let T₀ := bfsBurnEquiv m p
        let T : SimpleGraph (Fin (m + 1)) := T₀.1.map (rootSwapEquiv j).toEmbedding
        have hiso : T₀.1 ≃g T := SimpleGraph.Iso.map (rootSwapEquiv j) T₀.1
        have htree : T.IsTree := hiso.isTree_iff.mp T₀.2
        have hup : IsUprootedTree T j := by
          rw [isUprootedTree_iff]
          refine ⟨htree, fun v hadj ↦ ?_⟩
          have hne : v ≠ j := hadj.ne.symm
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
          have hadj0 : T₀.1.Adj 0 t.succ := by
            rw [SimpleGraph.map_adj] at hadj
            rcases hadj with ⟨a, b, hab, ha, hb⟩
            have ha0 : a = 0 := (rootSwapEquiv j).injective ha
            have hb0 : b = t.succ := (rootSwapEquiv j).injective hb
            rwa [ha0, hb0] at hab
          have hp_pf : IsNatParkingFunction (fun i ↦ (p.1 i).1) :=
            (isNatParkingFunction_iff_exists_fin _).mpr ⟨fun i ↦ (p.1 i).2, by
              convert mem_parkingFunctions.mp p.2 using 1⟩
          have hp0 : (p.1 t).1 = 0 :=
            (bfsBurnGraph_adj_zero_iff hp_pf t).mp (by rwa [← bfsBurnEquiv_apply])
          by_contra hnot
          have hgt' : j < j.succAbove t := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
          have hpos : 0 < (p.1 t).1 := hgt t hgt'
          omega
        ⟨(T, j), hup⟩
      invFun := fun ⟨⟨T, j⟩, hup⟩ ↦
        let T₀ : SimpleGraph (Fin (m + 1)) := T.map (rootSwapEquiv j).symm.toEmbedding
        have hiso : T ≃g T₀ := SimpleGraph.Iso.map (rootSwapEquiv j).symm T
        have htree0 : T₀.IsTree := hiso.isTree_iff.mp hup.1
        let p := (bfsBurnEquiv m).symm ⟨T₀, htree0⟩
        ⟨(j, p), fun t hgt ↦ by
          by_contra h0
          have hp0 : (p.1 t).1 = 0 := by
            change ¬ 0 < (p.1 t).1 at h0
            omega
          have hp_pf : IsNatParkingFunction (fun i ↦ (p.1 i).1) :=
            (isNatParkingFunction_iff_exists_fin _).mpr ⟨fun i ↦ (p.1 i).2, by
              convert mem_parkingFunctions.mp p.2 using 1⟩
          have hadj0 : (bfsBurnGraph (fun i ↦ (p.1 i).1)).Adj 0 t.succ :=
            (bfsBurnGraph_adj_zero_iff hp_pf t).mpr hp0
          have hT₀_eq : bfsBurnGraph (fun i ↦ (p.1 i).1) = T₀ := by
            rw [← bfsBurnEquiv_apply]
            exact congrArg Subtype.val ((bfsBurnEquiv m).apply_symm_apply ⟨T₀, htree0⟩)
          rw [hT₀_eq] at hadj0
          have hadjT : T.Adj j (j.succAbove t) := by
            rw [SimpleGraph.map_adj] at hadj0
            rcases hadj0 with ⟨a, b, hab, ha, hb⟩
            have ha' : a = j := (rootSwapEquiv j).symm.injective
              (ha.trans ((rootSwapEquiv j).symm_apply_eq.mpr rfl).symm)
            have hb' : b = j.succAbove t := (rootSwapEquiv j).symm.injective
              (hb.trans ((rootSwapEquiv j).symm_apply_eq.mpr rfl).symm)
            rwa [ha', hb'] at hab
          exact (not_lt_of_gt hgt) (hup.2 _ hadjT)⟩
      left_inv := fun ⟨⟨j, p⟩, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        refine Prod.ext rfl ?_
        dsimp only
        have hmap : ((bfsBurnEquiv m p).1.map (rootSwapEquiv j).toEmbedding).map
            (rootSwapEquiv j).symm.toEmbedding = (bfsBurnEquiv m p).1 := by
          ext u v
          simp
        have hsub : ∀ h, (⟨((bfsBurnEquiv m p).1.map (rootSwapEquiv j).toEmbedding).map
            (rootSwapEquiv j).symm.toEmbedding, h⟩ :
            {T : SimpleGraph (Fin (m + 1)) // T.IsTree}) = bfsBurnEquiv m p :=
          fun _ ↦ Subtype.ext hmap
        rw [hsub, (bfsBurnEquiv m).symm_apply_apply]
      right_inv := fun ⟨⟨T, j⟩, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        refine Prod.ext ?_ rfl
        dsimp only
        have h1 : ∀ h, (bfsBurnEquiv m ((bfsBurnEquiv m).symm
            ⟨T.map (rootSwapEquiv j).symm.toEmbedding, h⟩)).1 =
            T.map (rootSwapEquiv j).symm.toEmbedding :=
          fun h ↦ congrArg Subtype.val ((bfsBurnEquiv m).apply_symm_apply ⟨_, h⟩)
        rw [h1]
        ext u v
        simp }
  exact e1.trans e2

/-- `sphericalBfsUprootedEquiv` sends degree-`1` count `s` to root degree `s - 1`. -/
theorem sphericalBfsUprootedEquiv_rootDegree {m : ℕ} (hm : 1 ≤ m)
    (x : sphericalParkingFunctions (m + 1)) :
    ((sphericalBfsUprootedEquiv hm x).1.1.neighborSet
      (sphericalBfsUprootedEquiv hm x).1.2).ncard + 1 = degreeOneCount x.1 := by
  classical
  rw [degreeOneCount_eq_card_zero_add_one hm x]
  congr 1
  set q := sphericalEquivLastOneParking hm x
  set j := q.1.1
  set p := q.1.2
  have hp_pf : IsNatParkingFunction (fun i ↦ (p.1 i).1) :=
    (isNatParkingFunction_iff_exists_fin _).mpr ⟨fun i ↦ (p.1 i).2, by
      convert mem_parkingFunctions.mp p.2 using 1⟩
  have hT_adj : ∀ v : Fin (m + 1),
      (sphericalBfsUprootedEquiv hm x).1.1.Adj j v ↔
        ∃ t : Fin m, v = j.succAbove t ∧ (p.1 t).1 = 0 := by
    intro v
    change ((bfsBurnEquiv m p).1.map (rootSwapEquiv j).toEmbedding).Adj j v ↔ _
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have ha0 : a = 0 := (rootSwapEquiv j).injective ha
      subst ha0
      have hb0 : b ≠ 0 := hab.ne.symm
      obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hb0
      refine ⟨t, hb.symm, (bfsBurnGraph_adj_zero_iff hp_pf t).mp (by rwa [← bfsBurnEquiv_apply])⟩
    · rintro ⟨t, rfl, hp0⟩
      exact ⟨0, t.succ,
        by rw [bfsBurnEquiv_apply]; exact (bfsBurnGraph_adj_zero_iff hp_pf t).mpr hp0, rfl, rfl⟩
  rw [Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun v hv ↦ (Fin.exists_succAbove_eq
      ((SimpleGraph.mem_neighborSet _ _ _).mp (Set.mem_toFinset.mp hv)).ne.symm).choose)
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun t ht ↦ ?_)
  · have hadj : (sphericalBfsUprootedEquiv hm x).1.1.Adj j v :=
      (SimpleGraph.mem_neighborSet _ _ _).mp (Set.mem_toFinset.mp hv)
    obtain ⟨t, ht_eq, hp0⟩ := (hT_adj v).mp hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hteq : (Fin.exists_succAbove_eq
        ((SimpleGraph.mem_neighborSet _ _ _).mp (Set.mem_toFinset.mp hv)).ne.symm).choose = t :=
      Fin.succAbove_right_injective <|
        (Fin.exists_succAbove_eq
          ((SimpleGraph.mem_neighborSet _ _ _).mp
            (Set.mem_toFinset.mp hv)).ne.symm).choose_spec.trans ht_eq
    rw [hteq]
    exact hp0
  · have h1 := (Fin.exists_succAbove_eq
      ((SimpleGraph.mem_neighborSet _ _ _).mp (Set.mem_toFinset.mp hv₁)).ne.symm).choose_spec
    have h2 := (Fin.exists_succAbove_eq
      ((SimpleGraph.mem_neighborSet _ _ _).mp (Set.mem_toFinset.mp hv₂)).ne.symm).choose_spec
    rw [← h1, ← h2, h]
  · have hp0 : (p.1 t).1 = 0 := (Finset.mem_filter.mp ht).2
    have hadj : (sphericalBfsUprootedEquiv hm x).1.1.Adj j (j.succAbove t) :=
      (hT_adj (j.succAbove t)).mpr ⟨t, rfl, hp0⟩
    refine ⟨j.succAbove t, Set.mem_toFinset.mpr ((SimpleGraph.mem_neighborSet _ _ _).mpr hadj), ?_⟩
    exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hadj.ne.symm).choose_spec

/-- **Theorem 3.7 (bijective correspondence with uprooted trees by root degree)**: for `n ≥ 2` and
`2 ≤ s`, the number `O(n, s)` of elements in `∂(stan_n^{n-2})` with `s` variables of degree `1`
equals the number of uprooted trees on `Fin n` with root degree `s - 1`. -/
theorem card_sphericalParkingFunctions_degreeOneCount_eq_uprooted {n s : ℕ} (hn : 2 ≤ n)
    (hs1 : 2 ≤ s) :
    ((sphericalParkingFunctions n).filter fun x ↦ degreeOneCount x = s).card =
      Nat.card {p : SimpleGraph (Fin n) × Fin n //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = s - 1} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let e : ↥((sphericalParkingFunctions (m + 1)).filter fun x ↦ degreeOneCount x = s) ≃
      {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = s - 1} :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hdeg := sphericalBfsUprootedEquiv_rootDegree hm ⟨x, (Finset.mem_filter.mp hx).1⟩
        have hsx : degreeOneCount x = s := (Finset.mem_filter.mp hx).2
        ⟨(sphericalBfsUprootedEquiv hm ⟨x, (Finset.mem_filter.mp hx).1⟩).1,
          (sphericalBfsUprootedEquiv hm ⟨x, (Finset.mem_filter.mp hx).1⟩).2,
          by dsimp only at hdeg; omega⟩
      invFun := fun ⟨p, hup, hdeg⟩ ↦
        let x := (sphericalBfsUprootedEquiv hm).symm ⟨p, hup⟩
        have hdeg' := sphericalBfsUprootedEquiv_rootDegree hm x
        have heq := (sphericalBfsUprootedEquiv hm).apply_symm_apply ⟨p, hup⟩
        ⟨x.1, Finset.mem_filter.mpr ⟨x.2, by
          rw [heq] at hdeg'
          change (p.1.neighborSet p.2).ncard + 1 = degreeOneCount x.1 at hdeg'
          omega⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        simp
      right_inv := fun ⟨p, hup, _⟩ ↦ Subtype.ext <| by
        simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Theorem 3.7 (`ℕ` Takács-forest form)**: for `n ≥ 2` and `2 ≤ s ≤ n`,
`O(n, s) = n.choose s * takacsForestCount (n - 1) (s - 1)`. -/
theorem card_sphericalParkingFunctions_degreeOneCount {n s : ℕ} (hn : 2 ≤ n)
    (hs1 : 2 ≤ s) :
    ((sphericalParkingFunctions n).filter fun x ↦ degreeOneCount x = s).card =
      n.choose s * takacsForestCount (n - 1) (s - 1) := by
  rw [card_sphericalParkingFunctions_degreeOneCount_eq_uprooted hn hs1]
  have h1 := natCard_uprootedTrees_rootDegree (n := n) (s := s - 1) (by omega)
  have hadd : (s - 1) + 1 = s := by omega
  rw [hadd] at h1
  exact h1

/-- **Theorem 3.7 (strict interior closed form)**: for `n ≥ 2` and `2 ≤ s < n`,
`O(n, s) = n.choose s * (s - 1) * (n - 1) ^ (n - s - 1)`. -/
theorem card_sphericalParkingFunctions_degreeOneCount_of_lt {n s : ℕ} (hn : 2 ≤ n)
    (hs1 : 2 ≤ s) (hsn : s < n) :
    ((sphericalParkingFunctions n).filter fun x ↦ degreeOneCount x = s).card =
      n.choose s * (s - 1) * (n - 1) ^ (n - s - 1) := by
  rw [card_sphericalParkingFunctions_degreeOneCount hn hs1,
    takacsForestCount_of_lt (by omega) (by omega)]
  have hexp : n - 1 - (s - 1) - 1 = n - s - 1 := by omega
  rw [hexp, mul_assoc]

/-- **Theorem 3.7 (`ℚ` uniform closed form)**: for `n ≥ 2` and `2 ≤ s ≤ n`,
`(O(n, s) : ℚ) = (n.choose s : ℚ) * (s - 1 : ℚ) * (n - 1 : ℚ) ^ ((n : ℤ) - s - 1)`. -/
theorem card_sphericalParkingFunctions_degreeOneCount_cast_rat {n s : ℕ} (hn : 2 ≤ n)
    (hs1 : 2 ≤ s) (hsn : s ≤ n) :
    (((sphericalParkingFunctions n).filter fun x ↦ degreeOneCount x = s).card : ℚ) =
      (n.choose s : ℚ) * ((s : ℚ) - 1) * ((n : ℚ) - 1) ^ ((n : ℤ) - (s : ℤ) - 1) := by
  rw [card_sphericalParkingFunctions_degreeOneCount hn hs1]
  push_cast
  rw [takacsForestCount_cast_rat (by omega) (by omega)]
  have hs_cast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hn_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hexp : ((n - 1 : ℕ) : ℤ) - ((s - 1 : ℕ) : ℤ) - 1 = (n : ℤ) - (s : ℤ) - 1 := by omega
  rw [hs_cast, hn_cast, hexp]
  ring

end Theorem37

end Papers.arxiv_1806_04289
