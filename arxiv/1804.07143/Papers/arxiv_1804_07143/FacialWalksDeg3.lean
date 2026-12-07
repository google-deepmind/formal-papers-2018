module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Papers.arxiv_1804_07143.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Section 3 (Degree-3 Reduction): Special Degree-3 Node Constraints for Facial Walks

This module formalizes the special degree-3 node reduction of Section 3 of Markus Chimani,
Ivo Hedtke, and Tilo Wiedera, *"Exact Algorithms for the Maximum Planar Subgraph Problem: New
Models and Experiments"* (`arXiv:1804.07143`, `main.tex`,
lines 439–456):

* `FacialWalksDeg3At`: the 8 simplified inequalities using a single binary variable `p_v ∈ {0, 1}`
  for a degree-3 vertex `v` with neighbors enumerated by `u : Fin 3 → G.neighborSet v`.
* `facialWalks_deg3_iff`: exact equivalence between `FacialWalksDeg3At` and the general
  successor-matrix constraints `(1h)–(1l)` at `v`, assuming binary variables and `(1f)–(1g)`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

section FacialWalksDeg3

variable {V : Type*}

/-- Special degree-3 node constraints (`main.tex:439–456`) replacing the `p_{v,u,w}` variables at a
degree-3 vertex `v` (with neighbors `u 0, u 1, u 2` indexed cyclically in `Fin 3`) by a single
binary variable `pv ∈ {0, 1}`. -/
def FacialWalksDeg3At (G : SimpleGraph V) (fBar : ℕ) (s : G.edgeSet → ℤ)
    (c : Fin fBar → G.Dart → ℤ) (v : V) (u : Fin 3 → G.neighborSet v) (pv : ℤ) : Prop :=
  (pv = 0 ∨ pv = 1) ∧
  ∀ (i : Fin fBar) (j : Fin 3),
    let j1 : Fin 3 := j + 1
    let j2 : Fin 3 := j + 2
    let sv0 := s ⟨s(v, (u j).1), (u j).2⟩
    let sv1 := s ⟨s(v, (u j1).1), (u j1).2⟩
    let sv2 := s ⟨s(v, (u j2).1), (u j2).2⟩
    let cin0 := c i ⟨((u j).1, v), (u j).2.symm⟩
    let cin1 := c i ⟨((u j1).1, v), (u j1).2.symm⟩
    let cin2 := c i ⟨((u j2).1, v), (u j2).2.symm⟩
    let cout0 := c i ⟨(v, (u j).1), (u j).2⟩
    let cout1 := c i ⟨(v, (u j1).1), (u j1).2⟩
    let cout2 := c i ⟨(v, (u j2).1), (u j2).2⟩
    cin0 + (pv - 1) + (sv1 - 1) ≤ cout1 ∧
    cin0 + (pv - 1) + (sv2 - 1) - sv1 ≤ cout2 ∧
    cout1 + (pv - 1) + (sv0 - 1) ≤ cin0 ∧
    cout2 + (pv - 1) + (sv0 - 1) - sv1 ≤ cin0 ∧
    cin1 - pv + (sv0 - 1) ≤ cout0 ∧
    cin2 - pv + (sv0 - 1) - sv1 ≤ cout0 ∧
    cout0 - pv + (sv1 - 1) ≤ cin1 ∧
    cout0 - pv + (sv2 - 1) - sv1 ≤ cin2

theorem facialWalksDeg3At_iff (G : SimpleGraph V) (fBar : ℕ) (s : G.edgeSet → ℤ)
    (c : Fin fBar → G.Dart → ℤ) (v : V) (u : Fin 3 → G.neighborSet v) (pv : ℤ) :
    FacialWalksDeg3At G fBar s c v u pv ↔
      (pv = 0 ∨ pv = 1) ∧
      ∀ (i : Fin fBar) (j : Fin 3),
        let j1 : Fin 3 := j + 1
        let j2 : Fin 3 := j + 2
        let sv0 := s ⟨s(v, (u j).1), (u j).2⟩
        let sv1 := s ⟨s(v, (u j1).1), (u j1).2⟩
        let sv2 := s ⟨s(v, (u j2).1), (u j2).2⟩
        let cin0 := c i ⟨((u j).1, v), (u j).2.symm⟩
        let cin1 := c i ⟨((u j1).1, v), (u j1).2.symm⟩
        let cin2 := c i ⟨((u j2).1, v), (u j2).2.symm⟩
        let cout0 := c i ⟨(v, (u j).1), (u j).2⟩
        let cout1 := c i ⟨(v, (u j1).1), (u j1).2⟩
        let cout2 := c i ⟨(v, (u j2).1), (u j2).2⟩
        cin0 + (pv - 1) + (sv1 - 1) ≤ cout1 ∧
        cin0 + (pv - 1) + (sv2 - 1) - sv1 ≤ cout2 ∧
        cout1 + (pv - 1) + (sv0 - 1) ≤ cin0 ∧
        cout2 + (pv - 1) + (sv0 - 1) - sv1 ≤ cin0 ∧
        cin1 - pv + (sv0 - 1) ≤ cout0 ∧
        cin2 - pv + (sv0 - 1) - sv1 ≤ cout0 ∧
        cout0 - pv + (sv1 - 1) ≤ cin1 ∧
        cout0 - pv + (sv2 - 1) - sv1 ≤ cin2 :=
  Iff.rfl

private def deg3Mat (sv : Fin 3 → ℤ) (pv : ℤ) (a b : Fin 3) : ℤ :=
  if sv a = 1 ∧ sv b = 1 then
    if sv 0 + sv 1 + sv 2 = 3 then
      if (pv = 1 ∧ b = a + 1) ∨ (pv = 0 ∧ a = b + 1) then 1 else 0
    else if sv 0 + sv 1 + sv 2 = 2 then
      if a ≠ b then 1 else 0
    else
      if a = b then 1 else 0
  else 0

private lemma fin3_sum_rot (f : Fin 3 → ℤ) (j : Fin 3) :
    f 0 + f 1 + f 2 = f j + f (j + 1) + f (j + 2) := by
  fin_cases j
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0; omega
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; omega

private lemma deg3Mat_binary (sv : Fin 3 → ℤ) (pv : ℤ) (a b : Fin 3) :
    deg3Mat sv pv a b = 0 ∨ deg3Mat sv pv a b = 1 := by
  dsimp only [deg3Mat]; split_ifs <;> simp

private lemma deg3Mat_row_sum (sv : Fin 3 → ℤ) (pv : ℤ)
    (hsv : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1) (hpv : pv = 0 ∨ pv = 1) (a : Fin 3) :
    deg3Mat sv pv a 0 + deg3Mat sv pv a 1 + deg3Mat sv pv a 2 = sv a := by
  have hs0 := hsv 0; have hs1 := hsv 1; have hs2 := hsv 2
  dsimp only [deg3Mat]
  fin_cases a <;> rcases hpv with rfl | rfl <;>
    rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
    simp [h0, h1, h2]

private lemma deg3Mat_col_sum (sv : Fin 3 → ℤ) (pv : ℤ)
    (hsv : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1) (hpv : pv = 0 ∨ pv = 1) (b : Fin 3) :
    deg3Mat sv pv 0 b + deg3Mat sv pv 1 b + deg3Mat sv pv 2 b = sv b := by
  have hs0 := hsv 0; have hs1 := hsv 1; have hs2 := hsv 2
  dsimp only [deg3Mat]
  fin_cases b <;> rcases hpv with rfl | rfl <;>
    rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
    simp [h0, h1, h2]

private lemma deg3Mat_eq_one_of_sum3_one (sv : Fin 3 → ℤ) (a b : Fin 3)
    (h0 : sv 0 = 1) (h1 : sv 1 = 1) (h2 : sv 2 = 1) (hab : b = a + 1) :
    deg3Mat sv 1 a b = 1 := by
  subst hab
  fin_cases a <;> simp [deg3Mat, h0, h1, h2]

private lemma deg3Mat_eq_one_of_sum3_zero (sv : Fin 3 → ℤ) (a b : Fin 3)
    (h0 : sv 0 = 1) (h1 : sv 1 = 1) (h2 : sv 2 = 1) (hab : a = b + 1) :
    deg3Mat sv 0 a b = 1 := by
  subst hab
  fin_cases b <;> simp [deg3Mat, h0, h1, h2]

private lemma deg3Mat_eq_one_of_sum2 (sv : Fin 3 → ℤ) (pv : ℤ) (a b : Fin 3)
    (ha : sv a = 1) (hb : sv b = 1) (hsum : sv 0 + sv 1 + sv 2 = 2) (hne : a ≠ b) :
    deg3Mat sv pv a b = 1 := by
  simp [deg3Mat, ha, hb, hsum, hne]

private lemma deg3Mat_cut (sv : Fin 3 → ℤ) (pv : ℤ)
    (hsv : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1) (hpv : pv = 0 ∨ pv = 1)
    (P : Fin 3 → Bool) (j k : Fin 3) (hj : P j = true) (hk : P k = false) :
    sv j + sv k - 1 ≤
      ∑ x : Fin 3, ∑ y : Fin 3, if P x = true ∧ P y = false then deg3Mat sv pv x y else 0 := by
  have hnn : ∀ x y : Fin 3,
      0 ≤ if P x = true ∧ P y = false then deg3Mat sv pv x y else 0 := fun x y ↦ by
    split_ifs
    · rcases deg3Mat_binary sv pv x y with h | h <;> omega
    · omega
  by_cases hjk : sv j = 1 ∧ sv k = 1
  · have hne : j ≠ k := fun h ↦ by rw [h] at hj; rw [hj] at hk; cases hk
    have hge1 : ∃ x y : Fin 3, P x = true ∧ P y = false ∧ deg3Mat sv pv x y = 1 := by
      have hthird : ∃ m : Fin 3, m ≠ j ∧ m ≠ k := by
        fin_cases j <;> fin_cases k
        · exact (hne rfl).elim
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact (hne rfl).elim
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact (hne rfl).elim
      obtain ⟨m, hmj, hmk⟩ := hthird
      have hsum_eq : sv 0 + sv 1 + sv 2 = sv j + sv k + sv m := by
        fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all <;> omega
      rcases hsv m with hm0 | hm1
      · exact ⟨j, k, hj, hk, deg3Mat_eq_one_of_sum2 sv pv j k hjk.1 hjk.2 (by omega) hne⟩
      · have hs0 : sv 0 = 1 := by
          rcases hsv 0 with h | h <;> rcases hsv 1 with h' | h' <;>
            rcases hsv 2 with h'' | h'' <;> omega
        have hs1 : sv 1 = 1 := by
          rcases hsv 0 with h | h <;> rcases hsv 1 with h' | h' <;>
            rcases hsv 2 with h'' | h'' <;> omega
        have hs2 : sv 2 = 1 := by
          rcases hsv 0 with h | h <;> rcases hsv 1 with h' | h' <;>
            rcases hsv 2 with h'' | h'' <;> omega
        rcases hpv with rfl | rfl
        · by_cases h1 : P (j + 2) = false
          · exact ⟨j, j + 2, hj, h1,
              deg3Mat_eq_one_of_sum3_zero sv j (j + 2) hs0 hs1 hs2 (by fin_cases j <;> decide)⟩
          · have h1' : P (j + 2) = true := by cases h : P (j + 2) <;> simp_all
            have h2 : P (j + 1) = false := by
              have : k = j + 2 ∨ k = j + 1 := by fin_cases j <;> fin_cases k <;> simp_all
              rcases this with rfl | rfl
              · rw [h1'] at hk; cases hk
              · exact hk
            exact ⟨j + 2, j + 1, h1', h2,
              deg3Mat_eq_one_of_sum3_zero sv (j + 2) (j + 1) hs0 hs1 hs2
                (by fin_cases j <;> decide)⟩
        · by_cases h1 : P (j + 1) = false
          · exact ⟨j, j + 1, hj, h1, deg3Mat_eq_one_of_sum3_one sv j (j + 1) hs0 hs1 hs2 rfl⟩
          · have h1' : P (j + 1) = true := by cases h : P (j + 1) <;> simp_all
            have h2 : P (j + 2) = false := by
              have : k = j + 1 ∨ k = j + 2 := by fin_cases j <;> fin_cases k <;> simp_all
              rcases this with rfl | rfl
              · rw [h1'] at hk; cases hk
              · exact hk
            exact ⟨j + 1, j + 2, h1', h2,
              deg3Mat_eq_one_of_sum3_one sv (j + 1) (j + 2) hs0 hs1 hs2
                (by fin_cases j <;> decide)⟩
    obtain ⟨x₀, y₀, hx₀, hy₀, hmat⟩ := hge1
    have h1 : (1 : ℤ) ≤
        ∑ y : Fin 3, if P x₀ = true ∧ P y = false then deg3Mat sv pv x₀ y else 0 := by
      have hle := Finset.single_le_sum
        (f := fun y : Fin 3 ↦ if P x₀ = true ∧ P y = false then deg3Mat sv pv x₀ y else 0)
        (fun y _ ↦ hnn x₀ y) (Finset.mem_univ y₀)
      have hval : (if P x₀ = true ∧ P y₀ = false then deg3Mat sv pv x₀ y₀ else 0) = 1 := by
        simp [hx₀, hy₀, hmat]
      linarith
    have h2 : (∑ y : Fin 3, if P x₀ = true ∧ P y = false then deg3Mat sv pv x₀ y else 0) ≤
        ∑ x : Fin 3, ∑ y : Fin 3, if P x = true ∧ P y = false then deg3Mat sv pv x y else 0 :=
      Finset.single_le_sum
        (f := fun x : Fin 3 ↦
          ∑ y : Fin 3, if P x = true ∧ P y = false then deg3Mat sv pv x y else 0)
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y) (Finset.mem_univ x₀)
    omega
  · have hsum_nn : 0 ≤ ∑ x : Fin 3, ∑ y : Fin 3,
        if P x = true ∧ P y = false then deg3Mat sv pv x y else 0 :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y
    rcases hsv j with hj0 | hj1 <;> rcases hsv k with hk0 | hk1
    · omega
    · omega
    · omega
    · exact (hjk ⟨hj1, hk1⟩).elim

private lemma deg3_mp_ineq (sv ci co : Fin 3 → ℤ) (pv : ℤ)
    (hsv : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1)
    (hci : ∀ j : Fin 3, ci j = 0 ∨ ci j = 1)
    (hco : ∀ j : Fin 3, co j = 0 ∨ co j = 1)
    (hcil : ∀ j : Fin 3, ci j ≤ sv j) (hcol : ∀ j : Fin 3, co j ≤ sv j)
    (hio : ci 0 + ci 1 + ci 2 = co 0 + co 1 + co 2)
    (hpv : pv = 0 ∨ pv = 1)
    (h8 : ∀ j : Fin 3,
      let j1 := j + 1; let j2 := j + 2
      ci j + (pv - 1) + (sv j1 - 1) ≤ co j1 ∧
      ci j + (pv - 1) + (sv j2 - 1) - sv j1 ≤ co j2 ∧
      co j1 + (pv - 1) + (sv j - 1) ≤ ci j ∧
      co j2 + (pv - 1) + (sv j - 1) - sv j1 ≤ ci j ∧
      ci j1 - pv + (sv j - 1) ≤ co j ∧
      ci j2 - pv + (sv j - 1) - sv j1 ≤ co j ∧
      co j - pv + (sv j1 - 1) ≤ ci j1 ∧
      co j - pv + (sv j2 - 1) - sv j1 ≤ ci j2)
    (a b : Fin 3) :
    ci a + deg3Mat sv pv a b - 1 ≤ co b ∧ co b + deg3Mat sv pv a b - 1 ≤ ci a := by
  by_cases hm : deg3Mat sv pv a b = 1
  · rw [hm]
    suffices hEq : ci a = co b by omega
    have hmat := hm
    dsimp only [deg3Mat] at hmat
    by_cases h1 : sv a = 1 ∧ sv b = 1
    · simp only [h1, and_self, ↓reduceIte] at hmat
      by_cases h3 : sv 0 + sv 1 + sv 2 = 3
      · simp only [h3, ↓reduceIte] at hmat
        have h3p : (pv = 1 ∧ b = a + 1) ∨ (pv = 0 ∧ a = b + 1) := by
          by_contra hc; simp only [hc, ↓reduceIte] at hmat; omega
        rcases h3p with ⟨rfl, rfl⟩ | ⟨rfl, hab⟩
        · have hj := h8 a; have hs0 : sv a = 1 := h1.1; have hs1 : sv (a + 1) = 1 := h1.2; omega
        · subst hab; have hj := h8 b; have hs0 : sv b = 1 := h1.2; have hs1 : sv (b + 1) = 1 := h1.1
          omega
      · simp only [h3, ↓reduceIte] at hmat
        by_cases h2 : sv 0 + sv 1 + sv 2 = 2
        · simp only [h2, ↓reduceIte] at hmat
          have hne : a ≠ b := by
            intro hc; subst hc; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hmat; omega
          have ha1 : sv a = 1 := h1.1
          have hb1 : sv b = 1 := h1.2
          have hcases : b = a + 1 ∨ b = a + 2 := by fin_cases a <;> fin_cases b <;> simp_all
          rcases hcases with rfl | rfl
          · have hsr := fin3_sum_rot sv a
            have hs2 : sv (a + 2) = 0 := by omega
            rcases hpv with rfl | rfl
            · have hj := h8 (a + 1)
              have ha_eq : a + 1 + 2 = a := by fin_cases a <;> decide
              have hb_eq : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
              rw [ha_eq, hb_eq] at hj
              omega
            · have hj := h8 a; omega
          · have hsr := fin3_sum_rot sv a
            have hs1 : sv (a + 1) = 0 := by omega
            rcases hpv with rfl | rfl
            · have hj := h8 (a + 2)
              have h1e : a + 2 + 1 = a := by fin_cases a <;> decide
              rw [h1e] at hj
              omega
            · have hj := h8 a; omega
        · simp only [h2, ↓reduceIte] at hmat
          have hab : a = b := by by_contra hc; simp only [hc, ↓reduceIte] at hmat; omega
          subst hab
          have hsr := fin3_sum_rot sv a
          have ha1 : sv a = 1 := h1.1
          have hs10 : sv (a + 1) = 0 := by
            rcases hsv (a + 1) with h | h <;> rcases hsv (a + 2) with h' | h' <;> omega
          have hs20 : sv (a + 2) = 0 := by
            rcases hsv (a + 1) with h | h <;> rcases hsv (a + 2) with h' | h' <;> omega
          have hior : ci a + ci (a + 1) + ci (a + 2) = co a + co (a + 1) + co (a + 2) := by
            rw [← fin3_sum_rot ci a, ← fin3_sum_rot co a, hio]
          have hci1 := hcil (a + 1); have hci2 := hcil (a + 2)
          have hco1 := hcol (a + 1); have hco2 := hcol (a + 2)
          have h1a := hci (a + 1); have h2a := hci (a + 2)
          have h1b := hco (a + 1); have h2b := hco (a + 2)
          omega
    · simp only [h1, ↓reduceIte] at hmat; omega
  · have hm0 : deg3Mat sv pv a b = 0 := by
      rcases deg3Mat_binary sv pv a b with h | h
      · exact h
      · exact (hm h).elim
    rw [hm0]
    rcases hci a with h1 | h1 <;> rcases hco b with h2 | h2 <;> omega

private lemma deg3_mat_eq_of_constraints (sv : Fin 3 → ℤ) (m : Fin 3 → Fin 3 → ℤ)
    (hsv : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1)
    (hm_bin : ∀ a b, m a b = 0 ∨ m a b = 1)
    (hrow : ∀ a : Fin 3, m a 0 + m a 1 + m a 2 = sv a)
    (hcol : ∀ b : Fin 3, m 0 b + m 1 b + m 2 b = sv b)
    (hcut : ∀ a b : Fin 3, a ≠ b → sv a + sv b - 1 ≤ ∑ c : Fin 3, if c ≠ a then m a c else 0) :
    let pv : ℤ := if sv 0 = 1 ∧ sv 1 = 1 ∧ sv 2 = 1 then m 0 1 else 1
    (pv = 0 ∨ pv = 1) ∧ ∀ a b : Fin 3, m a b = deg3Mat sv pv a b := by
  intro pv
  have hpv : pv = 0 ∨ pv = 1 := by
    dsimp only [pv]; split_ifs
    · exact hm_bin 0 1
    · exact Or.inr rfl
  refine ⟨hpv, fun a b ↦ ?_⟩
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hrow_le : ∀ x y : Fin 3, m x y ≤ sv x := fun x y ↦ by
    have hr := hrow x
    have h0 : 0 ≤ m x 0 := by rcases hm_bin x 0 with h | h <;> omega
    have h1 : 0 ≤ m x 1 := by rcases hm_bin x 1 with h | h <;> omega
    have h2 : 0 ≤ m x 2 := by rcases hm_bin x 2 with h | h <;> omega
    rcases hfin3 y with rfl | rfl | rfl <;> omega
  have hcol_le : ∀ x y : Fin 3, m x y ≤ sv y := fun x y ↦ by
    have hc := hcol y
    have h0 : 0 ≤ m 0 y := by rcases hm_bin 0 y with h | h <;> omega
    have h1 : 0 ≤ m 1 y := by rcases hm_bin 1 y with h | h <;> omega
    have h2 : 0 ≤ m 2 y := by rcases hm_bin 2 y with h | h <;> omega
    rcases hfin3 x with rfl | rfl | rfl <;> omega
  by_cases hab : sv a = 1 ∧ sv b = 1
  · have hsum_rot : ∀ x : Fin 3, sv 0 + sv 1 + sv 2 = sv x + sv (x + 1) + sv (x + 2) :=
      fin3_sum_rot sv
    have hsum3_or : sv 0 + sv 1 + sv 2 = 3 ∨ sv 0 + sv 1 + sv 2 = 2 ∨ sv 0 + sv 1 + sv 2 = 1 := by
      have := hsum_rot a
      rcases hsv (a + 1) with h1 | h1 <;> rcases hsv (a + 2) with h2 | h2 <;> omega
    rcases hsum3_or with h3 | h2 | h1
    · have hs0 : sv 0 = 1 := by
        rcases hsv 0 with h | h <;> rcases hsv 1 with h' | h' <;>
          rcases hsv 2 with h'' | h'' <;> omega
      have hs1 : sv 1 = 1 := by
        rcases hsv 0 with h | h <;> rcases hsv 1 with h' | h' <;>
          rcases hsv 2 with h'' | h'' <;> omega
      have hs2 : sv 2 = 1 := by
        rcases hsv 0 with h | h <;> rcases hsv 1 with h' | h' <;>
          rcases hsv 2 with h'' | h'' <;> omega
      have hpv_eq : pv = m 0 1 := by dsimp only [pv]; simp [hs0, hs1, hs2]
      have hdiag : ∀ x : Fin 3, m x x = 0 := fun x ↦ by
        have hne : x ≠ x + 1 := by fin_cases x <;> decide
        have hc := hcut x (x + 1) hne
        have hr := hrow x
        have hm0 : 0 ≤ m x 0 ∧ m x 0 ≤ 1 := by rcases hm_bin x 0 with h | h <;> omega
        have hm1 : 0 ≤ m x 1 ∧ m x 1 ≤ 1 := by rcases hm_bin x 1 with h | h <;> omega
        have hm2 : 0 ≤ m x 2 ∧ m x 2 ≤ 1 := by rcases hm_bin x 2 with h | h <;> omega
        rcases hfin3 x with rfl | rfl | rfl
        · simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
            Fin.reduceEq, not_false_eq_true] at hc
          change sv 0 + sv 1 - 1 ≤ 0 + m 0 1 + m 0 2 at hc
          omega
        · simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
            Fin.reduceEq, not_false_eq_true] at hc
          change sv 1 + sv 2 - 1 ≤ m 1 0 + 0 + m 1 2 at hc
          omega
        · simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
            Fin.reduceEq, not_false_eq_true] at hc
          change sv 2 + sv 0 - 1 ≤ m 2 0 + m 2 1 + 0 at hc
          omega
      have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
      have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
      have h01 := hm_bin 0 1
      have h02 : 0 ≤ m 0 2 ∧ m 0 2 ≤ 1 := by rcases hm_bin 0 2 with h | h <;> omega
      have h10 : 0 ≤ m 1 0 ∧ m 1 0 ≤ 1 := by rcases hm_bin 1 0 with h | h <;> omega
      have h12 : 0 ≤ m 1 2 ∧ m 1 2 ≤ 1 := by rcases hm_bin 1 2 with h | h <;> omega
      have h20 : 0 ≤ m 2 0 ∧ m 2 0 ≤ 1 := by rcases hm_bin 2 0 with h | h <;> omega
      have h21 : 0 ≤ m 2 1 ∧ m 2 1 ≤ 1 := by rcases hm_bin 2 1 with h | h <;> omega
      dsimp only [deg3Mat]; rw [hpv_eq]
      rcases h01 with hm01 | hm01 <;> rcases hfin3 a with rfl | rfl | rfl <;>
        rcases hfin3 b with rfl | rfl | rfl <;> simp [hs0, hs1, hs2, hm01] <;> omega
    · dsimp only [deg3Mat]; simp only [hab, h2, ↓reduceIte]
      have hne3 : (2 : ℤ) ≠ 3 := by decide
      simp only [hne3, ↓reduceIte]
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hother : ∃ c : Fin 3, c ≠ a ∧ sv c = 1 := by
          have := hsum_rot a
          rcases hsv (a + 1) with h' | h'
          · exact ⟨a + 2, by fin_cases a <;> decide, by omega⟩
          · exact ⟨a + 1, by fin_cases a <;> decide, h'⟩
        obtain ⟨c, hca, hsc⟩ := hother
        have hc := hcut a c hca.symm
        have hr := hrow a
        have hm0 : 0 ≤ m a 0 ∧ m a 0 ≤ 1 := by rcases hm_bin a 0 with h | h <;> omega
        have hm1 : 0 ≤ m a 1 ∧ m a 1 ≤ 1 := by rcases hm_bin a 1 with h | h <;> omega
        have hm2 : 0 ≤ m a 2 ∧ m a 2 ≤ 1 := by rcases hm_bin a 2 with h | h <;> omega
        rcases hfin3 a with rfl | rfl | rfl
        · simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
            Fin.reduceEq, not_false_eq_true] at hc
          omega
        · simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
            Fin.reduceEq, not_false_eq_true] at hc
          omega
        · simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte,
            Fin.reduceEq, not_false_eq_true] at hc
          omega
      · simp only [ne_eq, hab_eq, not_false_eq_true, ↓reduceIte]
        have hthird : ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ sv c = 0 := by
          have := hsum_rot a
          by_cases hb1 : b = a + 1
          · subst hb1; exact ⟨a + 2, by fin_cases a <;> decide, by fin_cases a <;> decide, by omega⟩
          · have hb2 : b = a + 2 := by fin_cases a <;> fin_cases b <;> simp_all
            subst hb2; exact ⟨a + 1, by fin_cases a <;> decide, by fin_cases a <;> decide, by omega⟩
        obtain ⟨c, hca, hcb, hsc⟩ := hthird
        have hmc : m a c = 0 := by have := hcol_le a c; have := hm_bin a c; omega
        have hcut_ab := hcut a b hab_eq
        have hr := hrow a
        have hm0 : 0 ≤ m a 0 ∧ m a 0 ≤ 1 := by rcases hm_bin a 0 with h | h <;> omega
        have hm1 : 0 ≤ m a 1 ∧ m a 1 ≤ 1 := by rcases hm_bin a 1 with h | h <;> omega
        have hm2 : 0 ≤ m a 2 ∧ m a 2 ≤ 1 := by rcases hm_bin a 2 with h | h <;> omega
        rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
          rcases hfin3 c with rfl | rfl | rfl <;>
          simp only [Fin.sum_univ_three] at hcut_ab <;> simp_all <;> omega
    · have hab_eq : a = b := by
        by_contra hne
        have hsum := hsum_rot a
        have : b = a + 1 ∨ b = a + 2 := by fin_cases a <;> fin_cases b <;> simp_all
        rcases this with rfl | rfl <;>
          rcases hsv (a + 1) with h' | h' <;> rcases hsv (a + 2) with h'' | h'' <;> omega
      subst hab_eq
      have hne3 : sv 0 + sv 1 + sv 2 ≠ 3 := by omega
      have hne2 : sv 0 + sv 1 + sv 2 ≠ 2 := by omega
      have hdeg1 : deg3Mat sv pv a a = 1 := by simp [deg3Mat, hab, hne3, hne2]
      rw [hdeg1]
      have hsr := hsum_rot a
      have hs10 : sv (a + 1) = 0 := by
        rcases hsv (a + 1) with h' | h' <;> rcases hsv (a + 2) with h'' | h'' <;> omega
      have hs20 : sv (a + 2) = 0 := by
        rcases hsv (a + 1) with h' | h' <;> rcases hsv (a + 2) with h'' | h'' <;> omega
      have hm1 : m a (a + 1) = 0 := by have := hcol_le a (a + 1); have := hm_bin a (a + 1); omega
      have hm2 : m a (a + 2) = 0 := by have := hcol_le a (a + 2); have := hm_bin a (a + 2); omega
      have hr : m a a + m a (a + 1) + m a (a + 2) = sv a := by
        rw [← fin3_sum_rot (m a) a, hrow a]
      omega
  · dsimp only [deg3Mat]; simp only [hab, ↓reduceIte]
    have hma := hrow_le a b; have hmb := hcol_le a b
    have hbin : 0 ≤ m a b ∧ m a b ≤ 1 := by rcases hm_bin a b with h | h <;> omega
    rcases hsv a with ha | ha <;> rcases hsv b with hb | hb <;> simp_all <;> omega

private lemma deg3_mpr_eight (sv ci co : Fin 3 → ℤ) (pv : ℤ)
    (hsv : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1)
    (hci : ∀ j : Fin 3, ci j = 0 ∨ ci j = 1)
    (hco : ∀ j : Fin 3, co j = 0 ∨ co j = 1)
    (hcil : ∀ j : Fin 3, ci j ≤ sv j) (hcol : ∀ j : Fin 3, co j ≤ sv j)
    (hpv : pv = 0 ∨ pv = 1)
    (h1 : ∀ a b : Fin 3, ci a + deg3Mat sv pv a b - 1 ≤ co b)
    (h2 : ∀ a b : Fin 3, co b + deg3Mat sv pv a b - 1 ≤ ci a)
    (j : Fin 3) :
    let j1 := j + 1; let j2 := j + 2
    ci j + (pv - 1) + (sv j1 - 1) ≤ co j1 ∧
    ci j + (pv - 1) + (sv j2 - 1) - sv j1 ≤ co j2 ∧
    co j1 + (pv - 1) + (sv j - 1) ≤ ci j ∧
    co j2 + (pv - 1) + (sv j - 1) - sv j1 ≤ ci j ∧
    ci j1 - pv + (sv j - 1) ≤ co j ∧
    ci j2 - pv + (sv j - 1) - sv j1 ≤ co j ∧
    co j - pv + (sv j1 - 1) ≤ ci j1 ∧
    co j - pv + (sv j2 - 1) - sv j1 ≤ ci j2 := by
  have hsum_rot : sv 0 + sv 1 + sv 2 = sv j + sv (j + 1) + sv (j + 2) := fin3_sum_rot sv j
  have h01 := h1 j (j + 1); have h02 := h1 j (j + 2)
  have h10 := h1 (j + 1) j; have h20 := h1 (j + 2) j
  have g01 := h2 j (j + 1); have g02 := h2 j (j + 2)
  have g10 := h2 (j + 1) j; have g20 := h2 (j + 2) j
  have hs0 : 0 ≤ sv j ∧ sv j ≤ 1 := by rcases hsv j with h | h <;> omega
  have hs1 : 0 ≤ sv (j + 1) ∧ sv (j + 1) ≤ 1 := by rcases hsv (j + 1) with h | h <;> omega
  have hs2 : 0 ≤ sv (j + 2) ∧ sv (j + 2) ≤ 1 := by rcases hsv (j + 2) with h | h <;> omega
  have hi0 : 0 ≤ ci j ∧ ci j ≤ 1 := by rcases hci j with h | h <;> omega
  have hi1 : 0 ≤ ci (j + 1) ∧ ci (j + 1) ≤ 1 := by rcases hci (j + 1) with h | h <;> omega
  have hi2 : 0 ≤ ci (j + 2) ∧ ci (j + 2) ≤ 1 := by rcases hci (j + 2) with h | h <;> omega
  have ho0 : 0 ≤ co j ∧ co j ≤ 1 := by rcases hco j with h | h <;> omega
  have ho1 : 0 ≤ co (j + 1) ∧ co (j + 1) ≤ 1 := by rcases hco (j + 1) with h | h <;> omega
  have ho2 : 0 ≤ co (j + 2) ∧ co (j + 2) ≤ 1 := by rcases hco (j + 2) with h | h <;> omega
  have hpv_b : 0 ≤ pv ∧ pv ≤ 1 := by rcases hpv with h | h <;> omega
  have hl0 := hcil j; have hl1 := hcil (j + 1); have hl2 := hcil (j + 2)
  have gl0 := hcol j; have gl1 := hcol (j + 1); have gl2 := hcol (j + 2)
  have hj1_ne : j ≠ j + 1 := by fin_cases j <;> decide
  have hj2_ne : j ≠ j + 2 := by fin_cases j <;> decide
  have hall3 : sv 0 + sv 1 + sv 2 = 3 → sv 0 = 1 ∧ sv 1 = 1 ∧ sv 2 = 1 := fun h ↦ by
    rcases hsv 0 with a | a <;> rcases hsv 1 with b | b <;> rcases hsv 2 with c | c <;> omega
  have hm01 : sv j = 1 → sv (j + 1) = 1 → pv = 1 → deg3Mat sv pv j (j + 1) = 1 := by
    intro a b c; subst c
    rcases hsv (j + 2) with s2 | s2
    · exact deg3Mat_eq_one_of_sum2 sv 1 j (j + 1) a b (by omega) hj1_ne
    · obtain ⟨q0, q1, q2⟩ := hall3 (by omega)
      exact deg3Mat_eq_one_of_sum3_one sv j (j + 1) q0 q1 q2 rfl
  have hm02 : sv j = 1 → sv (j + 1) = 0 → sv (j + 2) = 1 → deg3Mat sv pv j (j + 2) = 1 :=
    fun a b c ↦ deg3Mat_eq_one_of_sum2 sv pv j (j + 2) a c (by omega) hj2_ne
  have hm10 : sv j = 1 → sv (j + 1) = 1 → pv = 0 → deg3Mat sv pv (j + 1) j = 1 := by
    intro a b c; subst c
    rcases hsv (j + 2) with s2 | s2
    · exact deg3Mat_eq_one_of_sum2 sv 0 (j + 1) j b a (by omega) hj1_ne.symm
    · obtain ⟨q0, q1, q2⟩ := hall3 (by omega)
      exact deg3Mat_eq_one_of_sum3_zero sv (j + 1) j q0 q1 q2 rfl
  have hm20 : sv j = 1 → sv (j + 1) = 0 → sv (j + 2) = 1 → deg3Mat sv pv (j + 2) j = 1 :=
    fun a b c ↦ deg3Mat_eq_one_of_sum2 sv pv (j + 2) j c a (by omega) hj2_ne.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 1 ∧ pv = 1
    · have := hm01 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 0 ∧ sv (j + 2) = 1
    · have := hm02 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 1 ∧ pv = 1
    · have := hm01 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 0 ∧ sv (j + 2) = 1
    · have := hm02 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 1 ∧ pv = 0
    · have := hm10 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 0 ∧ sv (j + 2) = 1
    · have := hm20 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 1 ∧ pv = 0
    · have := hm10 h.1 h.2.1 h.2.2; omega
    · omega
  · by_cases h : sv j = 1 ∧ sv (j + 1) = 0 ∧ sv (j + 2) = 1
    · have := hm20 h.1 h.2.1 h.2.2; omega
    · omega

private lemma sum_subtype_equiv_fin3 {α : Type*} [Fintype α]
    (u : Fin 3 ≃ α) (S : Set α) [DecidablePred (· ∈ S)] (f : α → ℤ) :
    (∑ x : S, f x.1) = ∑ i : Fin 3, if u i ∈ S then f (u i) else 0 := by
  classical
  let T : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ u i ∈ S
  let e : S ≃ T :=
    { toFun := fun x ↦ ⟨u.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.2]⟩⟩
      invFun := fun i ↦ ⟨u i.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun x ↦ Subtype.ext (u.apply_symm_apply x.1)
      right_inv := fun i ↦ Subtype.ext (u.symm_apply_apply i.1) }
  rw [Fintype.sum_equiv e (fun x : S ↦ f x.1) (fun i : T ↦ f (u i.1)) (fun x ↦ by simp [e])]
  rw [Finset.sum_coe_sort T (fun i ↦ f (u i)), Finset.sum_filter]

/-- **Equivalence of Special Degree-3 Node Constraints** (`main.tex:439–456`): at any vertex `v`
whose neighborhood `G.neighborSet v` is enumerated by `u : Fin 3 ≃ G.neighborSet v`, assuming
binary variables and constraints `(1f)`–`(1g)` at `v`, there exists a single binary variable
`pv ∈ {0, 1}` satisfying the 8 simplified inequalities (`FacialWalksDeg3At`) if and only if there
exist binary successor variables `pvMat : G.neighborSet v → G.neighborSet v → ℤ` satisfying
constraints `(1h)`–`(1l)` at `v`. -/
theorem facialWalks_deg3_iff [Finite V] {G : SimpleGraph V} {fBar : ℕ}
    {s : G.edgeSet → ℤ} {c : Fin fBar → G.Dart → ℤ}
    (hs : IsBinary s) (hc : ∀ i, IsBinary (c i))
    (hdart_face : ∀ a : G.Dart, (∑ i : Fin fBar, c i a) = s ⟨a.edge, a.edge_mem⟩)
    (hinout : ∀ i : Fin fBar, ∀ v : V,
      (∑ᶠ a : {a : G.Dart | a.snd = v}, c i a.1) =
        ∑ᶠ a : {a : G.Dart | a.fst = v}, c i a.1)
    (v : V) (u : Fin 3 ≃ G.neighborSet v) :
    (∃ pv : ℤ, FacialWalksDeg3At G fBar s c v u pv) ↔
    (∃ pvMat : G.neighborSet v → G.neighborSet v → ℤ,
      (∀ a, IsBinary (pvMat a)) ∧
      (∀ (i : Fin fBar) (a b : G.neighborSet v),
        c i ⟨(a.1, v), a.2.symm⟩ + pvMat a b - 1 ≤ c i ⟨(v, b.1), b.2⟩) ∧
      (∀ (i : Fin fBar) (a b : G.neighborSet v),
        c i ⟨(v, b.1), b.2⟩ + pvMat a b - 1 ≤ c i ⟨(a.1, v), a.2.symm⟩) ∧
      (∀ a : G.neighborSet v, (∑ᶠ b : G.neighborSet v, pvMat a b) = s ⟨s(v, a.1), a.2⟩) ∧
      (∀ b : G.neighborSet v, (∑ᶠ a : G.neighborSet v, pvMat a b) = s ⟨s(v, b.1), b.2⟩) ∧
      (∀ U : Set (G.neighborSet v), ∀ a ∈ U, ∀ b ∉ U,
        s ⟨s(v, a.1), a.2⟩ + s ⟨s(v, b.1), b.2⟩ - 1 ≤
          ∑ᶠ x : U, ∑ᶠ y : (Uᶜ : Set (G.neighborSet v)), pvMat x.1 y.1)) := by
  cases nonempty_fintype V
  classical
  let sv : Fin 3 → ℤ := fun j ↦ s ⟨s(v, (u j).1), (u j).2⟩
  let cin : Fin fBar → Fin 3 → ℤ := fun i j ↦ c i ⟨((u j).1, v), (u j).2.symm⟩
  let cout : Fin fBar → Fin 3 → ℤ := fun i j ↦ c i ⟨(v, (u j).1), (u j).2⟩
  have hsv_bin : ∀ j : Fin 3, sv j = 0 ∨ sv j = 1 := fun j ↦ hs.eq_zero_or_one _
  have hcin_le : ∀ i j, cin i j ≤ sv j := fun i j ↦ by
    have hsum := hdart_face ⟨((u j).1, v), (u j).2.symm⟩
    have hedge : (⟨(⟨((u j).1, v), (u j).2.symm⟩ : G.Dart).edge,
        (⟨((u j).1, v), (u j).2.symm⟩ : G.Dart).edge_mem⟩ : G.edgeSet) =
        ⟨s(v, (u j).1), (u j).2⟩ := Subtype.ext Sym2.eq_swap
    rw [hedge] at hsum
    have hle := Finset.single_le_sum (fun k _ ↦ (hc k).nonneg ⟨((u j).1, v), (u j).2.symm⟩)
      (Finset.mem_univ i)
    dsimp only [cin, sv]
    omega
  have hcout_le : ∀ i j, cout i j ≤ sv j := fun i j ↦ by
    have hsum := hdart_face ⟨(v, (u j).1), (u j).2⟩
    have hedge : (⟨(⟨(v, (u j).1), (u j).2⟩ : G.Dart).edge,
        (⟨(v, (u j).1), (u j).2⟩ : G.Dart).edge_mem⟩ : G.edgeSet) =
        ⟨s(v, (u j).1), (u j).2⟩ := rfl
    rw [hedge] at hsum
    have hle := Finset.single_le_sum (fun k _ ↦ (hc k).nonneg ⟨(v, (u j).1), (u j).2⟩)
      (Finset.mem_univ i)
    dsimp only [cout, sv]
    omega
  have hio : ∀ i : Fin fBar,
      cin i 0 + cin i 1 + cin i 2 = cout i 0 + cout i 1 + cout i 2 := fun i ↦ by
    have h := hinout i v
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
    let eIn : Fin 3 ≃ {a : G.Dart | a.snd = v} :=
      { toFun := fun j ↦ ⟨⟨((u j).1, v), (u j).2.symm⟩, rfl⟩
        invFun := fun a ↦ u.symm ⟨a.1.fst, by have ha := a.1.adj.symm; rw [a.2] at ha; exact ha⟩
        left_inv := fun j ↦ u.symm_apply_apply j
        right_inv := fun a ↦ by
          apply Subtype.ext; apply Dart.ext; apply Prod.ext
          · exact congrArg Subtype.val
              (u.apply_symm_apply ⟨a.1.fst, by have ha := a.1.adj.symm; rw [a.2] at ha; exact ha⟩)
          · exact a.2.symm }
    let eOut : Fin 3 ≃ {a : G.Dart | a.fst = v} :=
      { toFun := fun j ↦ ⟨⟨(v, (u j).1), (u j).2⟩, rfl⟩
        invFun := fun a ↦ u.symm ⟨a.1.snd, by have ha := a.1.adj; rw [a.2] at ha; exact ha⟩
        left_inv := fun j ↦ u.symm_apply_apply j
        right_inv := fun a ↦ by
          apply Subtype.ext; apply Dart.ext; apply Prod.ext
          · exact a.2.symm
          · exact congrArg Subtype.val
              (u.apply_symm_apply ⟨a.1.snd, by have ha := a.1.adj; rw [a.2] at ha; exact ha⟩) }
    rw [← Fintype.sum_equiv eIn (fun j ↦ cin i j) _ (fun _ ↦ rfl),
      ← Fintype.sum_equiv eOut (fun j ↦ cout i j) _ (fun _ ↦ rfl),
      Fin.sum_univ_three, Fin.sum_univ_three] at h
    exact h
  constructor
  · rintro ⟨pv, hpv_bin, h8⟩
    refine ⟨fun a b ↦ deg3Mat sv pv (u.symm a) (u.symm b), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; exact isBinary_iff.mpr fun b ↦ deg3Mat_binary sv pv (u.symm a) (u.symm b)
    · intro i a b
      obtain ⟨j, rfl⟩ := u.surjective a
      obtain ⟨k, rfl⟩ := u.surjective b
      simp only [Equiv.symm_apply_apply]
      exact (deg3_mp_ineq sv (cin i) (cout i) pv hsv_bin
        (fun t ↦ (hc i).eq_zero_or_one _) (fun t ↦ (hc i).eq_zero_or_one _)
        (hcin_le i) (hcout_le i) (hio i) hpv_bin (h8 i) j k).1
    · intro i a b
      obtain ⟨j, rfl⟩ := u.surjective a
      obtain ⟨k, rfl⟩ := u.surjective b
      simp only [Equiv.symm_apply_apply]
      exact (deg3_mp_ineq sv (cin i) (cout i) pv hsv_bin
        (fun t ↦ (hc i).eq_zero_or_one _) (fun t ↦ (hc i).eq_zero_or_one _)
        (hcin_le i) (hcout_le i) (hio i) hpv_bin (h8 i) j k).2
    · intro a
      obtain ⟨j, rfl⟩ := u.surjective a
      rw [finsum_eq_sum_of_fintype, ← Fintype.sum_equiv u (fun k ↦ deg3Mat sv pv j k) _
        (fun k ↦ by simp), Fin.sum_univ_three]
      exact deg3Mat_row_sum sv pv hsv_bin hpv_bin j
    · intro b
      obtain ⟨k, rfl⟩ := u.surjective b
      rw [finsum_eq_sum_of_fintype, ← Fintype.sum_equiv u (fun j ↦ deg3Mat sv pv j k) _
        (fun j ↦ by simp), Fin.sum_univ_three]
      exact deg3Mat_col_sum sv pv hsv_bin hpv_bin k
    · intro U a ha b hb
      obtain ⟨j, rfl⟩ := u.surjective a
      obtain ⟨k, rfl⟩ := u.surjective b
      rw [finsum_eq_sum_of_fintype]
      let P : Fin 3 → Bool := fun t ↦ decide (u t ∈ U)
      have hsum_eq : (∑ x : U, ∑ᶠ y : (Uᶜ : Set (G.neighborSet v)),
          deg3Mat sv pv (u.symm x.1) (u.symm y.1)) =
          ∑ x : Fin 3, ∑ y : Fin 3,
            if P x = true ∧ P y = false then deg3Mat sv pv x y else 0 := by
        have h1 : ∀ x : G.neighborSet v, (∑ᶠ y : (Uᶜ : Set (G.neighborSet v)),
            deg3Mat sv pv (u.symm x) (u.symm y.1)) =
            ∑ y : Fin 3, if P y = false then deg3Mat sv pv (u.symm x) y else 0 := fun x ↦ by
          rw [finsum_eq_sum_of_fintype,
            sum_subtype_equiv_fin3 u (Uᶜ : Set (G.neighborSet v))
              (fun w ↦ deg3Mat sv pv (u.symm x) (u.symm w))]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [Equiv.symm_apply_apply, Set.mem_compl_iff, P, decide_eq_false_iff_not]
        simp_rw [h1]
        rw [sum_subtype_equiv_fin3 u U
          (fun w ↦ ∑ y : Fin 3, if P y = false then deg3Mat sv pv (u.symm w) y else 0)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Equiv.symm_apply_apply]
        by_cases hx : u x ∈ U
        · simp only [hx, ↓reduceIte, P, decide_eq_true hx, true_and]
        · simp only [hx, ↓reduceIte, P, decide_eq_false hx, Bool.false_eq_true, false_and,
            Finset.sum_const_zero]
      rw [hsum_eq]
      exact deg3Mat_cut sv pv hsv_bin hpv_bin P j k (decide_eq_true ha) (decide_eq_false hb)
  · rintro ⟨pvMat, hbin, hs1, hs2, hex1, hex2, hcut⟩
    let m : Fin 3 → Fin 3 → ℤ := fun a b ↦ pvMat (u a) (u b)
    have hm_bin : ∀ a b, m a b = 0 ∨ m a b = 1 := fun a b ↦ (hbin (u a)).eq_zero_or_one (u b)
    have hrow : ∀ a : Fin 3, m a 0 + m a 1 + m a 2 = sv a := fun a ↦ by
      have h := hex1 (u a)
      rw [finsum_eq_sum_of_fintype, ← Fintype.sum_equiv u (fun b ↦ m a b) _ (fun _ ↦ rfl),
        Fin.sum_univ_three] at h
      exact h
    have hcol : ∀ b : Fin 3, m 0 b + m 1 b + m 2 b = sv b := fun b ↦ by
      have h := hex2 (u b)
      rw [finsum_eq_sum_of_fintype, ← Fintype.sum_equiv u (fun a ↦ m a b) _ (fun _ ↦ rfl),
        Fin.sum_univ_three] at h
      exact h
    have hcut_singleton : ∀ a b : Fin 3, a ≠ b →
        sv a + sv b - 1 ≤ ∑ c : Fin 3, if c ≠ a then m a c else 0 := fun a b hab ↦ by
      have hc' := hcut {u a} (u a) rfl (u b) (fun h ↦ hab (u.injective h).symm)
      rw [finsum_eq_sum_of_fintype] at hc'
      have hsingle : (∑ x : ({u a} : Set (G.neighborSet v)),
          ∑ᶠ y : (({u a} : Set (G.neighborSet v))ᶜ : Set (G.neighborSet v)),
            pvMat x.1 y.1) = ∑ c : Fin 3, if c ≠ a then m a c else 0 := by
        rw [Finset.sum_eq_single (⟨u a, rfl⟩ : ({u a} : Set (G.neighborSet v)))]
        · rw [finsum_eq_sum_of_fintype,
            sum_subtype_equiv_fin3 u (({u a} : Set (G.neighborSet v))ᶜ : Set (G.neighborSet v))
              (fun w ↦ pvMat (u a) w)]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u.injective.ne_iff, m]
        · intro x _ hx; exact (hx (Subtype.ext x.2)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle] at hc'
      exact hc'
    obtain ⟨hpv_bin, hm_eq⟩ :=
      deg3_mat_eq_of_constraints sv m hsv_bin hm_bin hrow hcol hcut_singleton
    let pv : ℤ := if sv 0 = 1 ∧ sv 1 = 1 ∧ sv 2 = 1 then m 0 1 else 1
    refine ⟨pv, hpv_bin, fun i j ↦ ?_⟩
    exact deg3_mpr_eight sv (cin i) (cout i) pv hsv_bin
      (fun t ↦ (hc i).eq_zero_or_one _) (fun t ↦ (hc i).eq_zero_or_one _)
      (hcin_le i) (hcout_le i) hpv_bin
      (fun a b ↦ by rw [← hm_eq a b]; exact hs1 i (u a) (u b))
      (fun a b ↦ by rw [← hm_eq a b]; exact hs2 i (u a) (u b)) j

end FacialWalksDeg3

end Papers.arxiv_1804_07143
