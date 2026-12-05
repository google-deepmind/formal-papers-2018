module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.Defs
public import Papers.arxiv_1810_02099.Periodic
public import Mathlib.Order.WithBot

import Mathlib.Tactic.FinCases

/-!
# Square-Free-Preserved Matching Statistics (`arXiv:1810.02099`, Section 2)

This module formalizes the combinatorial theory and correctness proofs of Section 2 of
`arXiv:1810.02099`:

* **Fact 1 (`fct:sqf`, `main.tex:198-201`)**: every factor of a square-free string is square-free
  (`IsSquareFree.of_isInfix`).
* **Observation 1 (`obs:sq`, `main.tex:172-176`)**: if `x[i..n-1]` contains no square then
  `L_x[i] = n - i`; otherwise `L_x[i] + 1` is the length of the shortest prefix `f` of `x[i..n-1]`
  containing a square, and every square occurring in `f` is a suffix of `f`
  (`longestSqFreeAt_eq_sub_of_squareFree`, `observation_sq`).
* **Arrays `C`, `S`, and `L_x` (`main.tex:181-193`)**: exact definitions (`arrayC`, `arrayS`,
  `arrayL`), equivalence of `arrayS` with the minimum `2 * run.p` over runs covering `i`
  (`arrayS_eq_min_runs`), and exact correctness `arrayL_eq_longestSqFreeAt`.
* **Query correctness (`main.tex:203-227`)**: `sqmsAt_eq_min_matchingStats` (for every position
  `j < |y|`, `SQMS_y[j] = min(ℓ_j, L_x[p_j])`), `sqms_eq_of_isMatchingStats`, and
  `longestCommonSqFreeLen_eq_max_sqms`.
* **Example 1 (`main.tex:231-246`)**: concrete verification for `x = aababaababb` and
  `y = babababbaaab`.
-/

public section

namespace Papers.arxiv_1810_02099

variable {α : Type*}

/-! ## Fact 1 and Observation 1 (`main.tex:172-176, 198-201`) -/

/-- **Fact 1 (`fct:sqf`, `main.tex:198-201`)**: every factor of a square-free string is
square-free. -/
theorem IsSquareFree.of_isInfix {w x : List α} (hx : IsSquareFree x) (hinf : w <:+: x) :
    IsSquareFree w :=
  ⟨fun u hu => hx.no_square_infix u (hu.trans hinf)⟩

/-- Any shorter prefix starting at `i` of a square-free extract is square-free. -/
theorem isSquareFree_extract_of_le {x : List α} {i k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hsf : IsSquareFree (x.extract i (i + k₂))) :
    IsSquareFree (x.extract i (i + k₁)) := by
  have hpref : x.extract i (i + k₁) <:+: x.extract i (i + k₂) := by
    have hsub : (x.extract i (i + k₂)).extract 0 k₁ = x.extract i (i + k₁) := by
      rw [List.extract_extract x (by omega), Nat.add_zero]
    rw [← hsub]
    exact List.extract_isInfix _ _ _
  exact hsf.of_isInfix hpref

/-- Exact characterization: `k ≤ longestSqFreeAt x i` iff `i + k ≤ x.length` and `x[i..i+k-1]`
is square-free. -/
theorem le_longestSqFreeAt_iff {x : List α} {i k : ℕ} (hi : i ≤ x.length) :
    k ≤ longestSqFreeAt x i ↔ i + k ≤ x.length ∧ IsSquareFree (x.extract i (i + k)) := by
  constructor
  · intro hle
    have hbound := add_longestSqFreeAt_le hi
    have hsf := isSquareFree_extract_longestSqFreeAt hi
    exact ⟨by omega, isSquareFree_extract_of_le hle hsf⟩
  · rintro ⟨hbound, hsf⟩
    exact le_longestSqFreeAt hbound hsf

/-- **Observation 1 (Part 2, `obs:sq`, `main.tex:175`)**: if `x[i..n-1]` contains no square, then
`L_x[i] = n - i`. -/
theorem longestSqFreeAt_eq_sub_of_squareFree {x : List α} {i : ℕ} (hi : i ≤ x.length)
    (hsf : IsSquareFree (x.drop i)) : longestSqFreeAt x i = x.length - i := by
  apply le_antisymm (longestSqFreeAt_le_sub hi)
  apply le_longestSqFreeAt (by omega)
  have heq : x.extract i (i + (x.length - i)) = x.drop i := by
    rw [List.extract_eq_take_drop, show i + (x.length - i) - i = x.length - i by omega,
      ← List.length_drop, List.take_length]
  rwa [heq]

/-- **Observation 1 (Part 1, `obs:sq`, `main.tex:172-174`)**: if `x[i..n-1]` contains a square,
then `L_x[i] + 1` is the length of the shortest prefix `f` of `x[i..n-1]` containing a square,
and every square occurring in `f` must end at the right endpoint of `f` (i.e. is a suffix of `f`).
-/
theorem observation_sq {x : List α} {i : ℕ} (hi : i < x.length)
    (hns : ¬ IsSquareFree (x.drop i)) :
    let m := longestSqFreeAt x i + 1
    i + m ≤ x.length ∧
      ¬ IsSquareFree (x.extract i (i + m)) ∧
      (∀ k < m, IsSquareFree (x.extract i (i + k))) ∧
      (∀ a b, i ≤ a → a ≤ b → b ≤ i + m → IsSquare (x.extract a b) → b = i + m) := by
  intro m
  have hle : longestSqFreeAt x i ≤ x.length - i := longestSqFreeAt_le_sub (le_of_lt hi)
  have hlt : longestSqFreeAt x i < x.length - i := by
    by_contra hge
    have heq : longestSqFreeAt x i = x.length - i := by omega
    have hsf := isSquareFree_extract_longestSqFreeAt (le_of_lt hi)
    rw [heq] at hsf
    have hdrop : x.extract i (i + (x.length - i)) = x.drop i := by
      rw [List.extract_eq_take_drop, show i + (x.length - i) - i = x.length - i by omega,
        ← List.length_drop, List.take_length]
    rw [hdrop] at hsf
    exact hns hsf
  have hbound : i + m ≤ x.length := by omega
  have hnot_sf : ¬ IsSquareFree (x.extract i (i + m)) := by
    intro hsf
    have := le_longestSqFreeAt hbound hsf
    omega
  refine ⟨hbound, hnot_sf, ?_, ?_⟩
  · intro k hk
    exact ((le_longestSqFreeAt_iff (le_of_lt hi)).mp (by omega)).2
  · intro a b hia hab hbm hsq
    by_contra hne
    have hblt : b ≤ i + longestSqFreeAt x i := by omega
    have hinf : x.extract a b <:+: x.extract i (i + longestSqFreeAt x i) := by
      have hsub : (x.extract i (i + longestSqFreeAt x i)).extract (a - i) (b - i) =
          x.extract a b := by
        rw [List.extract_extract x (by omega)]
        congr 1 <;> omega
      rw [← hsub]
      exact List.extract_isInfix _ _ _
    exact (isSquareFree_extract_longestSqFreeAt (le_of_lt hi)).no_square_infix _ hinf hsq

/-! ## Arrays `C`, `S`, and `L_x` (`main.tex:181-193`) -/

/-- `arrayC x i` (`C[i]` in `arXiv:1810.02099`, Section 2, Case 1): the minimum value of
`run.l + 2 * run.p - i` over all runs `run` of `x` starting strictly after `i` (`i < run.l`),
or `⊤` (`∞`) if no such run exists. -/
noncomputable def arrayC (x : List α) (i : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ m, ∃ run : Run, IsRun x run ∧ i < run.l ∧ run.l + 2 * run.p - i = m then
    (Nat.find h : WithTop ℕ)
  else ⊤

/-- `arrayS x i` (`S[i]` in `arXiv:1810.02099`, Section 2, Case 2): the length of the shortest
square starting at position `i` of `x`, or `⊤` (`∞`) if no square starts at `i`. -/
noncomputable def arrayS (x : List α) (i : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ m, i + m ≤ x.length ∧ IsSquare (x.extract i (i + m)) then
    (Nat.find h : WithTop ℕ)
  else ⊤

/-- `arrayL x i` (`L_x[i]` computed from `C[i]` and `S[i]` in `arXiv:1810.02099`, Section 2):
`x.length - i` if `C[i] = S[i] = ∞`, and `min(C[i], S[i]) - 1` otherwise. -/
noncomputable def arrayL (x : List α) (i : ℕ) : ℕ :=
  match min (arrayC x i) (arrayS x i) with
  | ⊤ => x.length - i
  | (m : ℕ) => m - 1

/-- When both `arrayC x i` and `arrayS x i` are `⊤`, `arrayL x i = x.length - i`. -/
theorem arrayL_eq_sub_of_min_top {x : List α} {i : ℕ}
    (h : min (arrayC x i) (arrayS x i) = ⊤) : arrayL x i = x.length - i := by
  unfold arrayL; rw [h]

/-- When `min (arrayC x i) (arrayS x i) = m` (finite), `arrayL x i = m - 1`. -/
theorem arrayL_eq_pred_of_min_coe {x : List α} {i m : ℕ}
    (h : min (arrayC x i) (arrayS x i) = (m : WithTop ℕ)) : arrayL x i = m - 1 := by
  unfold arrayL; rw [h]

/-- Any run starting strictly after `i` bounds `arrayC x i` from above. -/
theorem arrayC_le_of_isRun {x : List α} {i : ℕ} {run : Run} (hrun : IsRun x run)
    (hl : i < run.l) : arrayC x i ≤ (run.l + 2 * run.p - i : ℕ) := by
  classical
  unfold arrayC
  have hex : ∃ m, ∃ r : Run, IsRun x r ∧ i < r.l ∧ r.l + 2 * r.p - i = m :=
    ⟨run.l + 2 * run.p - i, run, hrun, hl, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' hex ⟨run, hrun, hl, rfl⟩)

/-- If `arrayC x i = m` (finite), there is a run starting strictly after `i` achieving `m`. -/
theorem exists_isRun_of_arrayC_eq {x : List α} {i m : ℕ} (h : arrayC x i = m) :
    ∃ run : Run, IsRun x run ∧ i < run.l ∧ run.l + 2 * run.p - i = m := by
  classical
  unfold arrayC at h
  split_ifs at h with hex
  · have hEq : Nat.find hex = m := WithTop.coe_inj.mp h
    rw [← hEq]
    exact Nat.find_spec hex
  · exact False.elim (WithTop.top_ne_coe h)

/-- Any square starting at `i` bounds `arrayS x i` from above. -/
theorem arrayS_le_of_isSquare {x : List α} {i m : ℕ} (hb : i + m ≤ x.length)
    (hsq : IsSquare (x.extract i (i + m))) : arrayS x i ≤ (m : WithTop ℕ) := by
  classical
  unfold arrayS
  have hex : ∃ k, i + k ≤ x.length ∧ IsSquare (x.extract i (i + k)) := ⟨m, hb, hsq⟩
  simp only [hex, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' hex ⟨hb, hsq⟩)

/-- If `arrayS x i = m` (finite), then `x[i..i+m-1]` is a square and no shorter square starts
at `i`. -/
theorem arrayS_eq_coe_spec {x : List α} {i m : ℕ} (h : arrayS x i = m) :
    i + m ≤ x.length ∧ IsSquare (x.extract i (i + m)) ∧
      ∀ k < m, i + k ≤ x.length → ¬ IsSquare (x.extract i (i + k)) := by
  classical
  unfold arrayS at h
  split_ifs at h with hex
  · have hEq : Nat.find hex = m := WithTop.coe_inj.mp h
    rw [← hEq]
    have hs := Nat.find_spec hex
    exact ⟨hs.1, hs.2, fun k hk hkb hsq => Nat.find_min hex hk ⟨hkb, hsq⟩⟩
  · exact False.elim (WithTop.top_ne_coe h)

/-- A square of minimal length starting at `a` (or contained in a minimal-length prefix containing
a square) is primitively rooted: its smallest period equals half its length. -/
theorem minPeriod_eq_half_of_minimal_square {x : List α} {a m : ℕ}
    (hb : a + m ≤ x.length) (hsq : IsSquare (x.extract a (a + m)))
    (hmin : ∀ k < m, a + k ≤ x.length → ¬ IsSquare (x.extract a (a + k))) :
    2 * minPeriod (x.extract a (a + m)) = m := by
  obtain ⟨u, hne, heq⟩ := hsq
  have hlen_u : 0 < u.length := List.length_pos_iff.mpr hne
  have hm_eq : m = 2 * u.length := by
    have h1 := congrArg List.length heq
    rw [length_extract_of_le x hb, List.length_append] at h1
    omega
  have hper_u : IsPeriod (x.extract a (a + m)) u.length := by
    rw [heq]
    refine ⟨hlen_u, fun t ht => ?_⟩
    rw [List.length_append] at ht
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel]
  have hle : minPeriod (x.extract a (a + m)) ≤ u.length := minPeriod_le hper_u
  set p := minPeriod (x.extract a (a + m))
  have hp_pos : 0 < p := minPeriod_pos _
  by_contra hne_2p
  have hlt : 2 * p < m := by omega
  have hsq_2p : IsSquare (x.extract a (a + 2 * p)) := by
    rw [isSquare_extract_iff hp_pos (by omega), extract_eq_extract_iff (by omega) (by omega)]
    refine ⟨by omega, fun t ht => ?_⟩
    have h1 := (isPeriod_minPeriod (x.extract a (a + m))).eq_shift t
      (by rw [length_extract_of_le x hb]; omega)
    rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
    convert h1 using 2; omega
  exact hmin (2 * p) hlt (by omega) hsq_2p

/-- **Runs upper bound for `arrayS x i`**: every run `run` covering `[i, i + 2 * run.p)` bounds
`arrayS x i` from above by `2 * run.p`. -/
theorem arrayS_le_of_isRun {x : List α} {i : ℕ} {run : Run} (hrun : IsRun x run)
    (hil : run.l ≤ i) (hir : i + 2 * run.p ≤ run.r + 1) :
    arrayS x i ≤ ((2 * run.p : ℕ) : WithTop ℕ) := by
  have hsq_run : IsSquare (x.extract i (i + 2 * run.p)) := hrun.isSquare_of_mem hil hir
  exact arrayS_le_of_isSquare (by have := hrun.r_lt_length; omega) hsq_run

/-- **Runs realization of `arrayS x i`**: whenever `arrayS x i = m`, there is a run `run` of `x`
with `run.l ≤ i`, `i + 2 * run.p ≤ run.r + 1`, and `2 * run.p = m` (so `S[i]` equals the minimum
of `2 * run.p` over all runs covering `[i, i + 2 * run.p)`). -/
theorem exists_isRun_of_arrayS_eq {x : List α} {i m : ℕ} (hS : arrayS x i = (m : WithTop ℕ)) :
    ∃ run : Run, IsRun x run ∧ run.l ≤ i ∧ i + 2 * run.p ≤ run.r + 1 ∧ 2 * run.p = m := by
  obtain ⟨hmb, hmsq, hmmin⟩ := arrayS_eq_coe_spec hS
  have h2_le_m : 2 ≤ m := by
    have := hmsq.two_le_length
    rw [length_extract_of_le x hmb] at this; omega
  have h2p_eq := minPeriod_eq_half_of_minimal_square hmb hmsq hmmin
  set p := minPeriod (x.extract i (i + m))
  have hex_m : x.extract i (i + m - 1 + 1) = x.extract i (i + m) := by
    congr 1; omega
  obtain ⟨run', hrun', hl', hr', hp'⟩ := exists_run_containing_extract
    (x := x) (a := i) (b := i + m - 1) (p := p)
    (by omega) (by omega) (by rw [hex_m]) (by omega)
  exact ⟨run', hrun', hl', by omega, by omega⟩

/-- **Correctness of `arrayL` (`main.tex:181-193, 214-216`)**: for every `0 ≤ i < |x|`,
`arrayL x i = longestSqFreeAt x i`. -/
theorem arrayL_eq_longestSqFreeAt {x : List α} {i : ℕ} (hi : i < x.length) :
    arrayL x i = longestSqFreeAt x i := by
  by_cases hsf : IsSquareFree (x.drop i)
  · have hC : arrayC x i = ⊤ := by
      cases h : arrayC x i with
      | top => rfl
      | coe m =>
        exfalso
        obtain ⟨run, hrun, hl, hm⟩ := exists_isRun_of_arrayC_eq h
        have hsq := hrun.isSquare_of_mem (le_refl run.l)
          (by have := hrun.two_mul_p_le; have := hrun.l_le_r; omega)
        have hinf : x.extract run.l (run.l + 2 * run.p) <:+: x.drop i := by
          have hsub : (x.drop i).extract (run.l - i) (run.l + 2 * run.p - i) =
              x.extract run.l (run.l + 2 * run.p) := by
            rw [List.extract_eq_take_drop, List.drop_drop, List.extract_eq_take_drop]
            congr 1
            · omega
            · congr 1; omega
          rw [← hsub]
          exact List.extract_isInfix _ _ _
        exact hsf.no_square_infix _ hinf hsq
    have hS : arrayS x i = ⊤ := by
      cases h : arrayS x i with
      | top => rfl
      | coe m =>
        exfalso
        obtain ⟨hmb, hmsq, _⟩ := arrayS_eq_coe_spec h
        have hinf : x.extract i (i + m) <:+: x.drop i := by
          have hsub : (x.drop i).extract 0 m = x.extract i (i + m) := by
            rw [List.extract_eq_take_drop, List.drop_zero, List.extract_eq_take_drop]
            congr 1; omega
          rw [← hsub]
          exact List.extract_isInfix _ _ _
        exact hsf.no_square_infix _ hinf hmsq
    unfold arrayL
    rw [hC, hS, min_self, longestSqFreeAt_eq_sub_of_squareFree (le_of_lt hi) hsf]
  · -- `x[i..n-1]` contains a square: let `m = L_x[i] + 1` be the shortest prefix length
    -- containing a square. We show `min (arrayC x i) (arrayS x i) = m`.
    set m := longestSqFreeAt x i + 1
    obtain ⟨hmb, hnot_sf, hshorter, hsuf⟩ := observation_sq hi hsf
    have hmin_ge : (m : WithTop ℕ) ≤ min (arrayC x i) (arrayS x i) := by
      rw [le_min_iff]
      constructor
      · cases hC : arrayC x i with
        | top => exact le_top
        | coe c =>
          obtain ⟨run, hrun, hl, hc⟩ := exists_isRun_of_arrayC_eq hC
          have hsq := hrun.isSquare_of_mem (le_refl run.l)
            (by have := hrun.two_mul_p_le; have := hrun.l_le_r; omega)
          have hc_ge : m ≤ c := by
            by_contra hlt
            have hsf_c := hshorter c (by omega)
            have hinf : x.extract run.l (run.l + 2 * run.p) <:+: x.extract i (i + c) := by
              have hsub : (x.extract i (i + c)).extract (run.l - i) (run.l + 2 * run.p - i) =
                  x.extract run.l (run.l + 2 * run.p) := by
                rw [List.extract_extract x (by omega)]
                congr 1 <;> omega
              rw [← hsub]
              exact List.extract_isInfix _ _ _
            exact hsf_c.no_square_infix _ hinf hsq
          exact WithTop.coe_le_coe.mpr hc_ge
      · cases hS : arrayS x i with
        | top => exact le_top
        | coe s =>
          obtain ⟨hsb, hssq, _⟩ := arrayS_eq_coe_spec hS
          have hs_ge : m ≤ s := by
            by_contra hlt
            exact (hshorter s (by omega)).no_square_infix _ (List.infix_refl _) hssq
          exact WithTop.coe_le_coe.mpr hs_ge
    have hmin_le : min (arrayC x i) (arrayS x i) ≤ (m : WithTop ℕ) := by
      -- Extract a square `x[a..i+m-1]` occurring inside `x[i..i+m-1]`.
      have hex_sq : ∃ w, w <:+: x.extract i (i + m) ∧ IsSquare w := by
        by_contra hno
        push Not at hno
        exact hnot_sf ⟨hno⟩
      obtain ⟨w, hw_inf, hw_sq⟩ := hex_sq
      obtain ⟨off, hoff_b, hoff_eq⟩ := isInfix_iff_exists_extract.mp hw_inf
      rw [length_extract_of_le x hmb] at hoff_b
      have hlen_w : 2 ≤ w.length := hw_sq.two_le_length
      set a := i + off
      have hw_ex : x.extract a (a + w.length) = w := by
        rw [List.extract_extract x (by omega)] at hoff_eq
        simpa [a, Nat.add_assoc] using hoff_eq
      have ha_end : a + w.length = i + m :=
        hsuf a (a + w.length) (by omega) (by omega) (by omega) (hw_ex.symm ▸ hw_sq)
      -- `x.extract a (a + w.length)` is a minimal square starting at `a`: any shorter square
      -- starting at `a` would end strictly before `i + m`, contradicting `hsuf`!
      have hmin_sq : ∀ k < w.length, a + k ≤ x.length → ¬ IsSquare (x.extract a (a + k)) := by
        intro k hk _ hsqk
        have := hsuf a (a + k) (by omega) (by omega) (by omega) hsqk
        omega
      have h2p_eq := minPeriod_eq_half_of_minimal_square (by omega) (hw_ex.symm ▸ hw_sq) hmin_sq
      set p := minPeriod (x.extract a (a + w.length))
      have hex_a : x.extract a (a + w.length - 1 + 1) = x.extract a (a + w.length) := by
        congr 1; omega
      obtain ⟨run, hrun, hl_le_a, hr_ge, hp_eq⟩ := exists_run_containing_extract
        (x := x) (a := a) (b := a + w.length - 1) (p := p)
        (by omega) (by omega) (by rw [hex_a]) (by omega)
      by_cases hcase : run.l ≤ i
      · -- Case 2: `i ∈ [run.l, run.r]` and `i + 2p ≤ run.r + 1`, so a square of length `2p ≤ m`
        -- starts at `i`!
        have hsq_i := hrun.isSquare_of_mem hcase (by omega)
        have hle_S := arrayS_le_of_isSquare (by omega) hsq_i
        exact le_trans (min_le_right _ _) (le_trans hle_S (WithTop.coe_le_coe.mpr (by omega)))
      · -- Case 1: `i < run.l`, so the leftmost square of `run` ends at
        -- `run.l + 2p - 1 ≤ a + 2p - 1`, giving `run.l + 2p - i ≤ m`.
        have hle_C := arrayC_le_of_isRun (i := i) hrun (by omega)
        exact le_trans (min_le_left _ _) (le_trans hle_C (WithTop.coe_le_coe.mpr (by omega)))
    have hmin_eq : min (arrayC x i) (arrayS x i) = (m : WithTop ℕ) :=
      le_antisymm hmin_le hmin_ge
    unfold arrayL
    rw [hmin_eq]
    change m - 1 = longestSqFreeAt x i
    omega

/-! ## Query Correctness (`main.tex:203-227`) -/

/-- **Theorem 1 (Query correctness at every position `j`, `main.tex:203, 217-226`)**: if
`MS_y[j] = (len, pos)` satisfies `IsMatchingStatsAt x y j len pos`, then
`SQMS_y[j] = min len (L_x[pos])` (equivalently `min len (arrayL x pos)` when `pos < |x|`). -/
theorem sqmsAt_eq_min_matchingStats {x y : List α} {j len pos : ℕ}
    (hms : IsMatchingStatsAt x y j len pos) :
    sqmsAt x y j = min len (longestSqFreeAt x pos) := by
  have hj_le : j ≤ y.length := by have := hms.j_add_le; omega
  have hpos_le : pos ≤ x.length := by have := hms.pos_add_le; omega
  apply le_antisymm
  · obtain ⟨hbound, hinf, hsf⟩ := sqmsAt_spec hj_le
    have hle_len : sqmsAt x y j ≤ len := hms.maximality (sqmsAt x y j) hbound hinf
    have heq_sub : x.extract pos (pos + sqmsAt x y j) = y.extract j (j + sqmsAt x y j) := by
      have hx_t := List.take_extract x (a := pos) (b := pos + sqmsAt x y j) (c := pos + len)
        (by omega) (by omega)
      have hy_t := List.take_extract y (a := j) (b := j + sqmsAt x y j) (c := j + len)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hx_t hy_t
      rw [← hx_t, ← hy_t, hms.extract_eq]
    have hle_L : sqmsAt x y j ≤ longestSqFreeAt x pos :=
      le_longestSqFreeAt (by have := hms.pos_add_le; omega) (heq_sub.symm ▸ hsf)
    exact le_min hle_len hle_L
  · set t := min len (longestSqFreeAt x pos)
    have ht_len : t ≤ len := min_le_left _ _
    have ht_L : t ≤ longestSqFreeAt x pos := min_le_right _ _
    have hsf_x : IsSquareFree (x.extract pos (pos + t)) :=
      ((le_longestSqFreeAt_iff hpos_le).mp ht_L).2
    have heq_sub : x.extract pos (pos + t) = y.extract j (j + t) := by
      have hx_t := List.take_extract x (a := pos) (b := pos + t) (c := pos + len)
        (by omega) (by omega)
      have hy_t := List.take_extract y (a := j) (b := j + t) (c := j + len)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hx_t hy_t
      rw [← hx_t, ← hy_t, hms.extract_eq]
    apply le_sqmsAt (by have := hms.j_add_le; omega)
    · rw [← heq_sub]; exact List.extract_isInfix _ _ _
    · rwa [← heq_sub]

/-- Full-array form of query correctness (`main.tex:203`): given matching statistics `ms` of `y`
w.r.t. `x`, `SQMS_y` is obtained pointwise by `min len (L_x[pos])`. -/
theorem sqms_eq_of_isMatchingStats {x y : List α} {ms : List (ℕ × ℕ)}
    (hms : IsMatchingStats x y ms) :
    sqms x y = ms.map (fun p => min p.1 (longestSqFreeAt x p.2)) := by
  apply List.ext_getElem
  · simp [hms.length_eq]
  · intro j h1 h2
    rw [getElem_sqms x y h1, List.getElem_map]
    exact sqmsAt_eq_min_matchingStats (hms.entry_spec j (by simpa using h2))

/-- The maximum element in `SQMS_y` equals `longestCommonSqFreeLen x y` (`main.tex:162`). -/
theorem longestCommonSqFreeLen_eq_max_sqms (x y : List α) :
    longestCommonSqFreeLen x y = (sqms x y).foldl max 0 := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (∀ v ∈ l, v ≤ l.foldl max init) ∧ init ≤ l.foldl max init ∧
      (l.foldl max init = init ∨ ∃ v ∈ l, v = l.foldl max init) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨by simp, le_refl _, Or.inl rfl⟩
    | cons a as ih =>
      intro init
      obtain ⟨h1, h2, h3⟩ := ih (max init a)
      refine ⟨fun v hv => ?_, le_trans (le_max_left _ _) h2, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hvas
        · exact le_trans (le_max_right _ _) h2
        · exact h1 v hvas
      · rcases h3 with heq | ⟨v, hv, hveq⟩
        · rcases le_total init a with hia | hai
          · right; exact ⟨a, by simp, by rw [List.foldl_cons, heq, max_eq_right hia]⟩
          · left; rw [List.foldl_cons, heq, max_eq_left hai]
        · right; exact ⟨v, List.mem_cons_of_mem a hv, hveq⟩
  obtain ⟨hmem_le, _, hach⟩ := hfold (sqms x y) 0
  apply le_antisymm
  · obtain ⟨w, hwlen, hx, hy, hsf⟩ := exists_longestCommonSqFree x y
    obtain ⟨j, hjb, hjex⟩ := isInfix_iff_exists_extract.mp hy
    by_cases hw0 : w.length = 0
    · rw [← hwlen, hw0]; exact Nat.zero_le _
    · have hj_lt : j < y.length := by omega
      have hle_j : w.length ≤ sqmsAt x y j :=
        le_sqmsAt hjb (hjex.symm ▸ hx) (hjex.symm ▸ hsf)
      have hmem : sqmsAt x y j ∈ sqms x y := by
        rw [← getElem_sqms x y (by simp [hj_lt])]
        exact List.getElem_mem _
      rw [← hwlen]
      exact le_trans hle_j (hmem_le _ hmem)
  · rcases hach with h0 | ⟨v, hv, hveq⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [← hveq]
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hv
      rw [getElem_sqms x y hj] at hget
      rw [length_sqms] at hj
      obtain ⟨hjb, hinf, hsf⟩ := sqmsAt_spec (le_of_lt hj)
      have hlen : (y.extract j (j + sqmsAt x y j)).length = v := by
        rw [length_extract_of_le y hjb, ← hget]; omega
      rw [← hlen]
      exact length_le_longestCommonSqFreeLen hinf (List.extract_isInfix _ _ _) hsf

/-! ## Example 1 (`main.tex:231-246`) -/

/-- **Example 1 (`main.tex:231-246`)**: for `x = aababaababb` and `y = babababbaaab`,
`L_x = [1, 3, 3, 3, 2, 1, 3, 3, 2, 1, 1]`, the paper's `MS_y` table is a valid matching statistics
array, `SQMS_y = [3, 3, 3, 3, 3, 2, 1, 2, 1, 1, 2, 1]`, and the length of a longest common
square-free factor is `3` (achieved by `bab` and `aba`). -/
theorem example1_sqms :
    let x : List Char := ['a', 'a', 'b', 'a', 'b', 'a', 'a', 'b', 'a', 'b', 'b']
    let y : List Char := ['b', 'a', 'b', 'a', 'b', 'a', 'b', 'b', 'a', 'a', 'a', 'b']
    let ms : List (ℕ × ℕ) :=
      [(4, 2), (5, 1), (4, 2), (5, 6), (4, 7), (3, 8),
       (2, 9), (3, 4), (2, 0), (3, 0), (2, 1), (1, 2)]
    (List.range x.length).map (longestSqFreeAt x) = [1, 3, 3, 3, 2, 1, 3, 3, 2, 1, 1] ∧
    IsMatchingStats x y ms ∧
    sqms x y = [3, 3, 3, 3, 3, 2, 1, 2, 1, 1, 2, 1] ∧
    longestCommonSqFreeLen x y = 3 := by
  intro x y ms
  let Lval : List ℕ := [1, 3, 3, 3, 2, 1, 3, 3, 2, 1, 1]
  have hL_ok : ∀ i : Fin 11,
      i.1 + Lval[i.1] ≤ x.length ∧ IsSquareFree (x.extract i.1 (i.1 + Lval[i.1])) := by decide
  have hL_bad : ∀ i : Fin 11,
      ¬ (i.1 + (Lval[i.1] + 1) ≤ x.length ∧
        IsSquareFree (x.extract i.1 (i.1 + (Lval[i.1] + 1)))) := by decide
  have hL_at : ∀ i : Fin 11, longestSqFreeAt x i.1 = Lval[i.1] := by
    intro i
    apply le_antisymm
    · by_contra hgt
      have hi_le : i.1 ≤ x.length := by have := i.2; dsimp [x]; omega
      exact hL_bad i ((le_longestSqFreeAt_iff hi_le).mp (by omega))
    · exact le_longestSqFreeAt (hL_ok i).1 (hL_ok i).2
  have hL_list : (List.range x.length).map (longestSqFreeAt x) = Lval := by
    apply List.ext_getElem
    · decide
    · intro i h1 _
      simp only [List.getElem_map, List.getElem_range]
      exact hL_at ⟨i, by simpa [x] using h1⟩
  have hms_all : ∀ j : Fin 12,
      j.1 + ms[j.1].1 ≤ y.length ∧
      ms[j.1].2 + ms[j.1].1 ≤ x.length ∧
      x.extract ms[j.1].2 (ms[j.1].2 + ms[j.1].1) = y.extract j.1 (j.1 + ms[j.1].1) ∧
      ¬ (j.1 + (ms[j.1].1 + 1) ≤ y.length ∧
        y.extract j.1 (j.1 + (ms[j.1].1 + 1)) <:+: x) := by decide
  have hms : IsMatchingStats x y ms := by
    refine ⟨by decide, fun j hj => ?_⟩
    have hj' : j < 12 := by simpa [ms] using hj
    obtain ⟨h1, h2, h3, h4⟩ := hms_all ⟨j, hj'⟩
    refine ⟨h1, h2, h3, fun k hkb hinf => ?_⟩
    by_contra hgt
    have hpref : y.extract j (j + (ms[j].1 + 1)) <:+: y.extract j (j + k) := by
      have hsub : (y.extract j (j + k)).extract 0 (ms[j].1 + 1) =
          y.extract j (j + (ms[j].1 + 1)) := by
        rw [List.extract_extract y (by omega), Nat.add_zero]
      rw [← hsub]
      exact List.extract_isInfix _ _ _
    dsimp only at h4
    exact h4 ⟨by omega, hpref.trans hinf⟩
  have hsqms : sqms x y = [3, 3, 3, 3, 3, 2, 1, 2, 1, 1, 2, 1] := by
    rw [sqms_eq_of_isMatchingStats hms]
    have hL0 := hL_at ⟨0, by decide⟩
    have hL1 := hL_at ⟨1, by decide⟩
    have hL2 := hL_at ⟨2, by decide⟩
    have hL4 := hL_at ⟨4, by decide⟩
    have hL6 := hL_at ⟨6, by decide⟩
    have hL7 := hL_at ⟨7, by decide⟩
    have hL8 := hL_at ⟨8, by decide⟩
    have hL9 := hL_at ⟨9, by decide⟩
    simp only [ms, List.map_cons, List.map_nil]
    rw [hL2, hL1, hL6, hL7, hL8, hL9, hL4, hL0]
    decide
  refine ⟨hL_list, hms, hsqms, ?_⟩
  rw [longestCommonSqFreeLen_eq_max_sqms, hsqms]
  decide

end Papers.arxiv_1810_02099
