module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Cruz, Margherita Maria Ferrari,
   Natasa Jonoska, Lukas Nabergall, Masahico Saito, "Insertions Yielding Equivalent Double
   Occurrence Words", arXiv:1811.11739, https://arxiv.org/abs/1811.11739. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_1811_11739.Defs
public import «Papers».arxiv_1811_11739.Background
public import «Papers».arxiv_1811_11739.InterleavingNested
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tangled Cords: Palindromes, Maximality, and Parameter Uniqueness (§3.2, part 2)

Formalizes the second half of Section 3.2 of Cruz, Ferrari, Jonoska, Nabergall, and Saito
(`arXiv:1811.11739`, `Submission.tex:736-836`):

- Corollary `cor_C-conv` (`Submission.tex:736-738`):
  `T_σ(ν, m, j) ⋆ I(ν, 1, m + 1) ~ T_σ(ν, m, j + 1)`.
- Proposition `prop_palind` (`Submission.tex:750-752`): every tangled cord `T_σ(ν, m, j)` is a
  palindrome DOW.
- Remark (`Submission.tex:773-774`): `12324143` is a palindrome DOW equivalent to a cyclic
  rotation of `T_ρ(1, 1, 3)` that is not equivalent to any tangled cord `T_σ(ν, m, j)`.
- Example (`Submission.tex:781-795`): maximal repeat words of `T_ρ(2, 3, 2)` (recording the
  correction that `33` and `4545` merge into the maximal repeat word `345345`, so the maximal
  repeat words are `1212`, `345345`, and `6767`) and maximal return words of `T_τ(2, 4, 1)`.
- Maximal-ending theorems (`Submission.tex:797-798`) and the Uniqueness Proposition
  (`Submission.tex:800-807`) for both `T_ρ` (`j₁ ≥ 2`) and `T_τ` (`j₁, j₂ ≥ 1`).
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Private Tangled-Cord Helpers -/

private lemma tc_flatMap_range' (h ν : ℕ) :
    (List.range h).flatMap (fun i => List.range' (i * ν) ν) = List.range (h * ν) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      List.range_eq_range', List.range_eq_range']
    simpa [Nat.zero_add, Nat.one_mul, Nat.add_mul] using
      (List.range'_append (s := 0) (m := h * ν) (n := ν) (step := 1))

private lemma tc_length (σ : InsertionKind) {ν m : ℕ} (hν : 1 ≤ ν)
    (hdiv : σ = .ret → ν ∣ m) (j : ℕ) :
    (tangledCord σ ν m j).length = 2 * m + 2 * j * ν := by
  induction j with
  | zero =>
    cases σ with
    | rep =>
      rw [tangledCord_zero_rep, repeatWordStd_length]; omega
    | ret =>
      rw [tangledCord_zero_ret, interleavingRetWord_length, Nat.div_mul_cancel (hdiv rfl)]; omega
  | succ j ih =>
    rw [tangledCord_succ, insertWord_length]
    · simp only [ih]; ring
    · simp only [insertion_validFor_iff, ih]
      exact ⟨hν, by omega, by omega, by omega⟩

private lemma tc_isDOW (σ : InsertionKind) {ν m : ℕ} (hν : 1 ≤ ν)
    (hdiv : σ = .ret → ν ∣ m) (j : ℕ) :
    IsDOW (tangledCord σ ν m j) := by
  induction j with
  | zero =>
    cases σ with
    | rep => rw [tangledCord_zero_rep]; exact repeatWordStd_isDOW m
    | ret => rw [tangledCord_zero_ret]; exact interleavingRetWord_isDOW (m / ν) ν
  | succ j ih =>
    rw [tangledCord_succ]
    apply insertWord_isDOW ih
    simp only [insertion_validFor_iff, tc_length σ hν hdiv j]
    exact ⟨hν, by omega, by omega, by omega⟩

private lemma tc_freshStart_eq_of_mem_le {w : List ℕ} {k : ℕ}
    (hlt : ∀ a ∈ w, a < k + 1) (hmem : k ∈ w) : freshStart w = k + 1 :=
  le_antisymm (freshStart_le_of_forall_lt hlt) (lt_freshStart_of_mem hmem)

/-- Prefix and suffix insertions of the same kind and length commute up to word equivalence
whenever `2 * m ≤ w.length`. -/
private lemma insertWord_comm_prefix_suffix (σ : InsertionKind) {w : List ℕ} {ν m : ℕ}
    (hν : 1 ≤ ν) (hlen : 2 * m ≤ w.length) :
    let w₁ := insertWord w ⟨σ, ν, w.length - m + 1, w.length + 1⟩
    let w₂ := insertWord w ⟨σ, ν, 1, m + 1⟩
    WordEquiv
      (insertWord w₁ ⟨σ, ν, 1, m + 1⟩)
      (insertWord w₂ ⟨σ, ν, w₂.length - m + 1, w₂.length + 1⟩) := by
  dsimp only
  set w₁ := insertWord w ⟨σ, ν, w.length - m + 1, w.length + 1⟩
  set w₂ := insertWord w ⟨σ, ν, 1, m + 1⟩
  set A := w.take m
  set B := (w.drop m).take (w.length - 2 * m)
  set C := w.drop (w.length - m)
  have hA_len : A.length = m := by simp [A]; omega
  have hB_len : B.length = w.length - 2 * m := by simp [B]; omega
  have hC_len : C.length = m := by simp [C]; omega
  have hw_abc : w = A ++ B ++ C := by
    have hsp := word_three_split w (k := m + 1) (l := w.length - m + 1) (by omega) (by omega)
    have h1 : (m + 1) - 1 = m := by omega
    have h2 : (w.length - m + 1) - (m + 1) = w.length - 2 * m := by omega
    have h3 : (w.length - m + 1) - 1 = w.length - m := by omega
    rw [h1, h2, h3] at hsp
    exact hsp.symm
  set u := freshSOW w ν
  have hu_len : u.length = ν := freshSOW_length w ν
  have hw₁_eq : w₁ = A ++ B ++ u ++ C ++ σ.applySecond u := by
    have hsp : w = (A ++ B) ++ C ++ [] := by simp [hw_abc]
    have h := insertWord_eq_of_split (I := ⟨σ, ν, w.length - m + 1, w.length + 1⟩)
      hsp (by simp) (by simp [hA_len, hB_len]; omega)
      (by simp [hA_len, hB_len, hC_len]; omega) (by simp)
    simpa [w₁, u, List.append_assoc] using h
  have hw₂_eq : w₂ = u ++ A ++ σ.applySecond u ++ B ++ C := by
    have hsp : w = [] ++ A ++ (B ++ C) := by simp [hw_abc, List.append_assoc]
    have h := insertWord_eq_of_split (I := ⟨σ, ν, 1, m + 1⟩)
      hsp (by simp) (by simp) (by simp [hA_len]) (by simp)
    simpa [w₂, u, List.append_assoc] using h
  set v₁ := freshSOW w₁ ν
  set v₂ := freshSOW w₂ ν
  have hv₁_len : v₁.length = ν := freshSOW_length w₁ ν
  have hv₂_len : v₂.length = ν := freshSOW_length w₂ ν
  have hLHS : insertWord w₁ ⟨σ, ν, 1, m + 1⟩ =
      v₁ ++ A ++ σ.applySecond v₁ ++ B ++ u ++ C ++ σ.applySecond u := by
    have hsp : w₁ = [] ++ A ++ (B ++ u ++ C ++ σ.applySecond u) := by
      simp [hw₁_eq, List.append_assoc]
    have h := insertWord_eq_of_split (I := ⟨σ, ν, 1, m + 1⟩)
      hsp (by simp) (by simp) (by simp [hA_len]) (by simp)
    simpa [v₁, List.append_assoc] using h
  have hw₂_len : w₂.length = w.length + 2 * ν := by
    rw [hw₂_eq]
    simp only [List.length_append, hu_len, applySecond_length, hA_len, hB_len, hC_len]
    omega
  have hRHS : insertWord w₂ ⟨σ, ν, w₂.length - m + 1, w₂.length + 1⟩ =
      u ++ A ++ σ.applySecond u ++ B ++ v₂ ++ C ++ σ.applySecond v₂ := by
    have hsp : w₂ = (u ++ A ++ σ.applySecond u ++ B) ++ C ++ [] := by
      simp [hw₂_eq, List.append_assoc]
    have h := insertWord_eq_of_split (I := ⟨σ, ν, w₂.length - m + 1, w₂.length + 1⟩)
      hsp (by simp)
      (by
        simp only [List.length_append, hu_len, applySecond_length, hA_len, hB_len, hw₂_len]
        omega)
      (by
        simp only [List.length_append, hu_len, applySecond_length, hA_len, hB_len, hC_len,
          hw₂_len]
        omega)
      (by simp)
    simpa [v₂, List.append_assoc] using h
  have hfs₁ : freshStart w + ν ≤ freshStart w₁ := by
    have hmem_u : freshStart w + (ν - 1) ∈ u :=
      (mem_freshSOW_iff w ν _).mpr ⟨by omega, by omega⟩
    have hmem_w1 : freshStart w + (ν - 1) ∈ w₁ := by rw [hw₁_eq]; simp [hmem_u]
    have hlt := lt_freshStart_of_mem hmem_w1
    omega
  have hfs₂ : freshStart w + ν ≤ freshStart w₂ := by
    have hmem_u : freshStart w + (ν - 1) ∈ u :=
      (mem_freshSOW_iff w ν _).mpr ⟨by omega, by omega⟩
    have hmem_w2 : freshStart w + (ν - 1) ∈ w₂ := by rw [hw₂_eq]; simp [hmem_u]
    have hlt := lt_freshStart_of_mem hmem_w2
    omega
  let g : ℕ → ℕ := fun a =>
    if freshStart w₁ ≤ a ∧ a < freshStart w₁ + ν then
      freshStart w + (a - freshStart w₁)
    else if freshStart w ≤ a ∧ a < freshStart w + ν then
      freshStart w₂ + (a - freshStart w)
    else a
  have hg_w : ∀ a ∈ w, g a = a := by
    intro a ha
    have hlt := lt_freshStart_of_mem ha
    have hc1 : ¬ (freshStart w₁ ≤ a ∧ a < freshStart w₁ + ν) := by omega
    have hc2 : ¬ (freshStart w ≤ a ∧ a < freshStart w + ν) := by omega
    simp [g, hc1, hc2]
  have hg_A : A.map g = A := by
    rw [List.map_congr_left (fun a ha => hg_w a (by rw [hw_abc]; simp [ha])), List.map_id']
  have hg_B : B.map g = B := by
    rw [List.map_congr_left (fun a ha => hg_w a (by rw [hw_abc]; simp [ha])), List.map_id']
  have hg_C : C.map g = C := by
    rw [List.map_congr_left (fun a ha => hg_w a (by rw [hw_abc]; simp [ha])), List.map_id']
  have hg_v₁ : v₁.map g = u := by
    apply List.ext_getElem (by simp [hv₁_len, hu_len])
    intro i hi1 hi2
    have hi : i < ν := by simpa [hv₁_len] using hi1
    simp only [List.getElem_map, v₁, u, freshSOW_def, List.getElem_range', Nat.one_mul, g]
    have hc1 : freshStart w₁ ≤ freshStart w₁ + i ∧ freshStart w₁ + i < freshStart w₁ + ν := by
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h)]
    omega
  have hg_u : u.map g = v₂ := by
    apply List.ext_getElem (by simp [hu_len, hv₂_len])
    intro i hi1 hi2
    have hi : i < ν := by simpa [hu_len] using hi1
    simp only [List.getElem_map, u, v₂, freshSOW_def, List.getElem_range', Nat.one_mul, g]
    have hc1 : ¬ (freshStart w₁ ≤ freshStart w + i ∧ freshStart w + i < freshStart w₁ + ν) := by
      omega
    have hc2 : freshStart w ≤ freshStart w + i ∧ freshStart w + i < freshStart w + ν := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc1),
      ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
    omega
  rw [hLHS, hRHS]
  apply wordEquiv_of_map_inj g
  · intro a ha b hb hgab
    have hmem : ∀ x, x ∈ v₁ ++ A ++ σ.applySecond v₁ ++ B ++ u ++ C ++ σ.applySecond u →
        x < freshStart w ∨
        (freshStart w ≤ x ∧ x < freshStart w + ν) ∨
        (freshStart w₁ ≤ x ∧ x < freshStart w₁ + ν) := by
      intro x hx
      simp only [List.mem_append, applySecond_mem] at hx
      rcases hx with (((((h | h) | h) | h) | h) | h) | h
      · exact Or.inr (Or.inr ((mem_freshSOW_iff w₁ ν x).mp h))
      · exact Or.inl (lt_freshStart_of_mem (by rw [hw_abc]; simp [h]))
      · exact Or.inr (Or.inr ((mem_freshSOW_iff w₁ ν x).mp h))
      · exact Or.inl (lt_freshStart_of_mem (by rw [hw_abc]; simp [h]))
      · exact Or.inr (Or.inl ((mem_freshSOW_iff w ν x).mp h))
      · exact Or.inl (lt_freshStart_of_mem (by rw [hw_abc]; simp [h]))
      · exact Or.inr (Or.inl ((mem_freshSOW_iff w ν x).mp h))
    have ha' := hmem a ha
    have hb' := hmem b hb
    simp only [g] at hgab
    rcases ha' with ha0 | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases hb' with hb0 | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      split_ifs at hgab <;> omega
  · simp only [List.map_append, applySecond_map, hg_v₁, hg_u, hg_A, hg_B, hg_C]

/-! ### Section 1: Corollary `cor_C-conv` and Proposition `prop_palind` -/

/-- Corollary `cor_C-conv` (`Submission.tex:736-738`):
for every tangled cord `T_σ(ν, m, j)` (with `ν ≥ 1`, and `ν ∣ m` when `σ = .ret`),
inserting at positions `(1, m + 1)` yields a word equivalent to `T_σ(ν, m, j + 1)`. -/
theorem cor_C_conv (σ : InsertionKind) {ν m j : ℕ}
    (hν : 1 ≤ ν) (hdiv : σ = .ret → ν ∣ m) :
    WordEquiv
      (insertWord (tangledCord σ ν m j) ⟨σ, ν, 1, m + 1⟩)
      (tangledCord σ ν m (j + 1)) := by
  induction j with
  | zero =>
    by_cases hm : m = 0
    · subst hm
      rw [tangledCord_succ]
      have hlen0 : (tangledCord σ ν 0 0).length = 0 := by simpa using tc_length σ hν hdiv 0
      rw [hlen0]
      exact wordEquiv_refl _
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
      cases σ with
      | rep =>
        rw [tangledCord_succ, tangledCord_zero_rep, repeatWordStd_length]
        have h1 : (⟨InsertionKind.rep, ν, 1, m + 1⟩ : Insertion) = Insertion.rho ν 1 (m + 1) := by
          simp
        have h2 : (⟨InsertionKind.rep, ν, 2 * m - m + 1, 2 * m + 1⟩ : Insertion) =
            Insertion.rho ν (m + 1) (2 * m + 1) := by
          simp only [insertion_rho_def]; congr 1; omega
        rw [h1, h2]
        exact (prop_AB_conv_repeat hν hm_pos).2.2.2.2
      | ret =>
        have hd : ν ∣ m := hdiv rfl
        have hh_pos : 1 ≤ m / ν := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hν
        have hhm : m / ν * ν = m := Nat.div_mul_cancel hd
        rw [tangledCord_succ, tangledCord_zero_ret, interleavingRetWord_length, hhm]
        have h1 : (⟨InsertionKind.ret, ν, 1, m + 1⟩ : Insertion) =
            Insertion.tau ν 1 (m / ν * ν + 1) := by
          simp [hhm]
        have h2 : (⟨InsertionKind.ret, ν, 2 * m - m + 1, 2 * m + 1⟩ : Insertion) =
            Insertion.tau ν (m / ν * ν + 1) (2 * (m / ν * ν) + 1) := by
          simp only [insertion_tau_def, hhm]; congr 1; omega
        rw [h1, h2]
        exact (prop_AB_conv_interleaving hν hh_pos).2.2.2.2
  | succ j ih =>
    set w := tangledCord σ ν m j
    have hw_len : w.length = 2 * m + 2 * j * ν := tc_length σ hν hdiv j
    have hcomm := insertWord_comm_prefix_suffix σ (w := w) (m := m) hν (by omega)
    dsimp only at hcomm
    have hsucc : tangledCord σ ν m (j + 1) =
        insertWord w ⟨σ, ν, w.length - m + 1, w.length + 1⟩ := tangledCord_succ σ ν m j
    have hstep : tangledCord σ ν m (j + 2) =
        insertWord (tangledCord σ ν m (j + 1))
          ⟨σ, ν, (tangledCord σ ν m (j + 1)).length - m + 1,
            (tangledCord σ ν m (j + 1)).length + 1⟩ := tangledCord_succ σ ν m (j + 1)
    set w₂ := insertWord w ⟨σ, ν, 1, m + 1⟩
    have hw₂_len : w₂.length = (tangledCord σ ν m (j + 1)).length := wordEquiv_length ih
    have hval : (⟨σ, ν, w₂.length - m + 1, w₂.length + 1⟩ : Insertion).ValidFor w₂ := by
      simp only [insertion_validFor_iff, hw₂_len, tc_length σ hν hdiv (j + 1)]
      exact ⟨hν, by omega, by omega, by omega⟩
    have hcongr := insertWord_congr_equiv hval ih
    rw [hsucc, hstep]
    refine wordEquiv_trans hcomm ?_
    simpa only [hw₂_len] using hcongr

/-- Proposition `prop_palind` (`Submission.tex:750-752`):
every tangled cord `T_σ(ν, m, j)` (with `ν ≥ 1`, and `ν ∣ m` when `σ = .ret`) is a palindrome
DOW. -/
theorem prop_palind (σ : InsertionKind) {ν m j : ℕ}
    (hν : 1 ≤ ν) (hdiv : σ = .ret → ν ∣ m) :
    IsPalindromeDOW (tangledCord σ ν m j) := by
  induction j with
  | zero =>
    cases σ with
    | rep => rw [tangledCord_zero_rep]; exact repeatWordStd_isPalindromeDOW m
    | ret => rw [tangledCord_zero_ret]; exact interleavingRetWord_isPalindromeDOW (m / ν) ν
  | succ j ih =>
    rw [isPalindromeDOW_iff] at ih ⊢
    set w := tangledCord σ ν m j
    have hw_len : w.length = 2 * m + 2 * j * ν := tc_length σ hν hdiv j
    have h1 : WordEquiv (tangledCord σ ν m (j + 1)) (insertWord w ⟨σ, ν, 1, m + 1⟩) :=
      wordEquiv_symm (cor_C_conv σ hν hdiv)
    have hval1 : (⟨σ, ν, 1, m + 1⟩ : Insertion).ValidFor w := by
      simp only [insertion_validFor_iff, hw_len]
      exact ⟨hν, by omega, by omega, by omega⟩
    have h2 : WordEquiv (insertWord w ⟨σ, ν, 1, m + 1⟩)
        (insertWord w.reverse ⟨σ, ν, 1, m + 1⟩) :=
      insertWord_congr_equiv hval1 ih
    have hval2 : (⟨σ, ν, w.length - m + 1, w.length + 1⟩ : Insertion).ValidFor w := by
      simp only [insertion_validFor_iff, hw_len]
      exact ⟨hν, by omega, by omega, by omega⟩
    have hrev := insertWord_reverse_equiv hval2
    have hins_eq : (⟨σ, ν, w.length + 2 - (w.length + 1),
        w.length + 2 - (w.length - m + 1)⟩ : Insertion) = ⟨σ, ν, 1, m + 1⟩ := by
      congr 1 <;> omega
    rw [hins_eq] at hrev
    have h3 : WordEquiv (insertWord w.reverse ⟨σ, ν, 1, m + 1⟩)
        (tangledCord σ ν m (j + 1)).reverse := by
      rw [tangledCord_succ]
      exact wordEquiv_symm hrev
    exact wordEquiv_trans h1 (wordEquiv_trans h2 h3)

/-! ### Private Maximality, Prefix-Nodup, and Suffix Invariants -/

/-- Shared 5-way occurrence characterization for `L ++ u₁ ++ M ++ u₂ ++ R`:
if `x` does not occur in `L, M, R`, occurs uniquely at index `d₁` in `u₁`, and uniquely at index
`d₂` in `u₂`, then `x` occurs in the concatenation at precisely `|L| + d₁` and
`|L| + |u₁| + |M| + d₂`. -/
private lemma five_split_getElem?_iff {α : Type*} {L u₁ M u₂ R : List α} {x : α} {d₁ d₂ : ℕ}
    (hL0 : x ∉ L) (hM0 : x ∉ M) (hR0 : x ∉ R)
    (hu1 : ∀ k, u₁[k]? = some x ↔ k = d₁) (hd1 : d₁ < u₁.length)
    (hu2 : ∀ k, u₂[k]? = some x ↔ k = d₂) (hd2 : d₂ < u₂.length) (i : ℕ) :
    (L ++ u₁ ++ M ++ u₂ ++ R)[i]? = some x ↔
      i = L.length + d₁ ∨ i = L.length + u₁.length + M.length + d₂ := by
  have hne : ∀ (l : List α) (k : ℕ), x ∉ l → l[k]? ≠ some x :=
    fun l k hnl hk => hnl (List.mem_of_getElem? hk)
  constructor
  · intro hi
    by_cases h1 : i < L.length
    · rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_left h1] at hi
      exact absurd hi (hne L i hL0)
    · by_cases h2 : i < L.length + u₁.length
      · rw [List.append_assoc, List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at hi
        have := (hu1 (i - L.length)).mp hi
        left; omega
      · by_cases h3 : i < L.length + u₁.length + M.length
        · rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega)] at hi
          exact absurd hi (hne M _ hM0)
        · by_cases h4 : i < L.length + u₁.length + M.length + u₂.length
          · rw [List.append_assoc,
              List.getElem?_append_right (by simp; omega),
              List.getElem?_append_left (by simp; omega)] at hi
            have hsub : i - (L ++ u₁ ++ M).length = i - (L.length + u₁.length + M.length) := by
              simp [List.length_append]; omega
            rw [hsub] at hi
            have := (hu2 _).mp hi
            right; omega
          · rw [List.getElem?_append_right (by simp; omega)] at hi
            exact absurd hi (hne R _ hR0)
  · rintro (rfl | rfl)
    · rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hd1]
      exact (hu1 d₁).mpr rfl
    · rw [List.append_assoc, List.getElem?_append_right (by simp [List.length_append]; omega),
        show L.length + u₁.length + M.length + d₂ - (L ++ u₁ ++ M).length = d₂ by
          simp [List.length_append]; omega,
        List.getElem?_append_left hd2]
      exact (hu2 d₂).mpr rfl

/-- Exact index alignment for a repeat word `v` extending `u` in a DOW `w`. -/
private lemma repeatWord_subword_split {α : Type*} [DecidableEq α]
    {w z₁ u z₂ z₃ v a b p₁ p₂ p₃ : List α}
    (hw : IsDOW w) (hu_ne : u ≠ []) (hu_nd : u.Nodup)
    (hw_u : w = z₁ ++ u ++ z₂ ++ u ++ z₃)
    (hv_nd : v.Nodup) (hv_eq : v = a ++ u ++ b)
    (hw_v : w = p₁ ++ v ++ p₂ ++ v ++ p₃) :
    z₁ = p₁ ++ a ∧ z₂ = b ++ p₂ ++ a ∧ z₃ = b ++ p₃ := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  let x : α := u[0]'hu_pos
  have hx_u : x ∈ u := List.getElem_mem hu_pos
  have hcx_w : w.count x = 2 :=
    (isDOW_iff_forall_mem.mp hw) x (by rw [hw_u]; simp [hx_u])
  have hcx_u : u.count x = 1 := List.count_eq_one_of_mem hu_nd hx_u
  have hcx_z : z₁.count x = 0 ∧ z₂.count x = 0 ∧ z₃.count x = 0 := by
    have h := congrArg (List.count x) hw_u
    simp only [List.count_append, hcx_w, hcx_u] at h
    omega
  have hcx_v : v.count x = 1 := List.count_eq_one_of_mem hv_nd (by rw [hv_eq]; simp [hx_u])
  have hcx_p : p₁.count x = 0 ∧ p₂.count x = 0 ∧ p₃.count x = 0 := by
    have h := congrArg (List.count x) hw_v
    simp only [List.count_append, hcx_w, hcx_v] at h
    omega
  have hcx_ab : a.count x = 0 ∧ b.count x = 0 := by
    have h := congrArg (List.count x) hv_eq
    simp only [List.count_append, hcx_v, hcx_u] at h
    omega
  have hw_v' : w = (p₁ ++ a) ++ u ++ (b ++ p₂ ++ a) ++ u ++ (b ++ p₃) := by
    rw [hw_v, hv_eq]; simp only [List.append_assoc]
  have hu_idx : ∀ k, u[k]? = some x ↔ k = 0 := by
    intro k
    constructor
    · intro hk
      have hlt : k < u.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hk; cases hk
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hk
      exact (List.Nodup.getElem_inj_iff hu_nd).mp hk
    · rintro rfl; rw [List.getElem?_eq_getElem hu_pos]
  have hiff1 : ∀ i, w[i]? = some x ↔ i = z₁.length + 0 ∨ i = z₁.length + u.length + z₂.length + 0 :=
    fun i => hw_u ▸ five_split_getElem?_iff
      (List.count_eq_zero.mp hcx_z.1) (List.count_eq_zero.mp hcx_z.2.1)
      (List.count_eq_zero.mp hcx_z.2.2) hu_idx hu_pos hu_idx hu_pos i
  have hiff2 : ∀ i, w[i]? = some x ↔
      i = (p₁ ++ a).length + 0 ∨ i = (p₁ ++ a).length + u.length + (b ++ p₂ ++ a).length + 0 :=
    fun i => hw_v' ▸ five_split_getElem?_iff
      (List.count_eq_zero.mp (by simp [hcx_p.1, hcx_ab.1]))
      (List.count_eq_zero.mp (by simp [hcx_ab.2, hcx_p.2.1, hcx_ab.1]))
      (List.count_eq_zero.mp (by simp [hcx_ab.2, hcx_p.2.2])) hu_idx hu_pos hu_idx hu_pos i
  have h1 : z₁.length = (p₁ ++ a).length := by
    have ha1 := (hiff2 (z₁.length + 0)).mp ((hiff1 (z₁.length + 0)).mpr (Or.inl rfl))
    have hb1 := (hiff1 ((p₁ ++ a).length + 0)).mp ((hiff2 ((p₁ ++ a).length + 0)).mpr (Or.inl rfl))
    omega
  have h2 : z₂.length = (b ++ p₂ ++ a).length := by
    have ha2 := (hiff2 (z₁.length + u.length + z₂.length + 0)).mp
      ((hiff1 (z₁.length + u.length + z₂.length + 0)).mpr (Or.inr rfl))
    have hb2 := (hiff1 ((p₁ ++ a).length + u.length + (b ++ p₂ ++ a).length + 0)).mp
      ((hiff2 ((p₁ ++ a).length + u.length + (b ++ p₂ ++ a).length + 0)).mpr (Or.inr rfl))
    omega
  have hEq : z₁ ++ (u ++ z₂ ++ u ++ z₃) =
      (p₁ ++ a) ++ (u ++ (b ++ p₂ ++ a) ++ u ++ (b ++ p₃)) := by
    simpa [List.append_assoc] using hw_u.symm.trans hw_v'
  have hz1_eq : z₁ = p₁ ++ a := List.append_inj_left hEq h1
  have htail1 : u ++ (z₂ ++ (u ++ z₃)) = u ++ ((b ++ p₂ ++ a) ++ (u ++ (b ++ p₃))) := by
    simpa [List.append_assoc] using List.append_inj_right hEq h1
  have htail2 : z₂ ++ (u ++ z₃) = (b ++ p₂ ++ a) ++ (u ++ (b ++ p₃)) :=
    List.append_cancel_left htail1
  have hz2_eq : z₂ = b ++ p₂ ++ a := List.append_inj_left htail2 h2
  have htail3 : u ++ z₃ = u ++ (b ++ p₃) := List.append_inj_right htail2 h2
  exact ⟨hz1_eq, hz2_eq, List.append_cancel_left htail3⟩

/-- Exact index alignment for a return word `v` extending `u` in a DOW `w`. -/
private lemma returnWord_subword_split {α : Type*} [DecidableEq α]
    {w z₁ u z₂ z₃ v a b p₁ p₂ p₃ : List α}
    (hw : IsDOW w) (hu_ne : u ≠ []) (hu_nd : u.Nodup)
    (hw_u : w = z₁ ++ u ++ z₂ ++ u.reverse ++ z₃)
    (hv_nd : v.Nodup) (hv_eq : v = a ++ u ++ b)
    (hw_v : w = p₁ ++ v ++ p₂ ++ v.reverse ++ p₃) :
    z₁ = p₁ ++ a ∧ z₂ = b ++ p₂ ++ b.reverse ∧ z₃ = a.reverse ++ p₃ := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  let x : α := u[0]'hu_pos
  have hx_u : x ∈ u := List.getElem_mem hu_pos
  have hcx_w : w.count x = 2 :=
    (isDOW_iff_forall_mem.mp hw) x (by rw [hw_u]; simp [hx_u])
  have hcx_u : u.count x = 1 := List.count_eq_one_of_mem hu_nd hx_u
  have hcx_z : z₁.count x = 0 ∧ z₂.count x = 0 ∧ z₃.count x = 0 := by
    have h := congrArg (List.count x) hw_u
    simp only [List.count_append, List.count_reverse, hcx_w, hcx_u] at h
    omega
  have hcx_v : v.count x = 1 := List.count_eq_one_of_mem hv_nd (by rw [hv_eq]; simp [hx_u])
  have hcx_p : p₁.count x = 0 ∧ p₂.count x = 0 ∧ p₃.count x = 0 := by
    have h := congrArg (List.count x) hw_v
    simp only [List.count_append, List.count_reverse, hcx_w, hcx_v] at h
    omega
  have hcx_ab : a.count x = 0 ∧ b.count x = 0 := by
    have h := congrArg (List.count x) hv_eq
    simp only [List.count_append, hcx_v, hcx_u] at h
    omega
  have hw_v' : w = (p₁ ++ a) ++ u ++ (b ++ p₂ ++ b.reverse) ++ u.reverse ++ (a.reverse ++ p₃) := by
    rw [hw_v, hv_eq]; simp only [List.reverse_append, List.append_assoc]
  have hu_idx : ∀ k, u[k]? = some x ↔ k = 0 := by
    intro k
    constructor
    · intro hk
      have hlt : k < u.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hk; cases hk
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hk
      exact (List.Nodup.getElem_inj_iff hu_nd).mp hk
    · rintro rfl; rw [List.getElem?_eq_getElem hu_pos]
  have hur_idx : ∀ k, u.reverse[k]? = some x ↔ k = u.length - 1 := by
    intro k
    constructor
    · intro hk
      have hlt : k < u.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse,
        Option.some.injEq] at hk
      have := (List.Nodup.getElem_inj_iff hu_nd).mp hk
      omega
    · rintro rfl
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
      simp [x]
  have hiff1 : ∀ i, w[i]? = some x ↔
      i = z₁.length + 0 ∨ i = z₁.length + u.length + z₂.length + (u.length - 1) :=
    fun i => hw_u ▸ five_split_getElem?_iff
      (List.count_eq_zero.mp hcx_z.1) (List.count_eq_zero.mp hcx_z.2.1)
      (List.count_eq_zero.mp hcx_z.2.2) hu_idx hu_pos hur_idx (by simp; omega) i
  have hiff2 : ∀ i, w[i]? = some x ↔
      i = (p₁ ++ a).length + 0 ∨
      i = (p₁ ++ a).length + u.length + (b ++ p₂ ++ b.reverse).length + (u.length - 1) :=
    fun i => hw_v' ▸ five_split_getElem?_iff
      (List.count_eq_zero.mp (by simp [hcx_p.1, hcx_ab.1]))
      (List.count_eq_zero.mp (by simp [hcx_ab.2, hcx_p.2.1]))
      (List.count_eq_zero.mp (by simp [hcx_ab.1, hcx_p.2.2]))
      hu_idx hu_pos hur_idx (by simp; omega) i
  have h1 : z₁.length = (p₁ ++ a).length := by
    have ha1 := (hiff2 (z₁.length + 0)).mp ((hiff1 (z₁.length + 0)).mpr (Or.inl rfl))
    have hb1 := (hiff1 ((p₁ ++ a).length + 0)).mp ((hiff2 ((p₁ ++ a).length + 0)).mpr (Or.inl rfl))
    omega
  have h2 : z₂.length = (b ++ p₂ ++ b.reverse).length := by
    have ha2 := (hiff2 (z₁.length + u.length + z₂.length + (u.length - 1))).mp
      ((hiff1 (z₁.length + u.length + z₂.length + (u.length - 1))).mpr (Or.inr rfl))
    have hb2 := (hiff1 ((p₁ ++ a).length + u.length + (b ++ p₂ ++ b.reverse).length +
        (u.length - 1))).mp
      ((hiff2 ((p₁ ++ a).length + u.length + (b ++ p₂ ++ b.reverse).length +
        (u.length - 1))).mpr (Or.inr rfl))
    omega
  have hEq : z₁ ++ (u ++ z₂ ++ u.reverse ++ z₃) =
      (p₁ ++ a) ++ (u ++ (b ++ p₂ ++ b.reverse) ++ u.reverse ++ (a.reverse ++ p₃)) := by
    simpa [List.append_assoc] using hw_u.symm.trans hw_v'
  have hz1_eq : z₁ = p₁ ++ a := List.append_inj_left hEq h1
  have htail1 : u ++ (z₂ ++ (u.reverse ++ z₃)) =
      u ++ ((b ++ p₂ ++ b.reverse) ++ (u.reverse ++ (a.reverse ++ p₃))) := by
    simpa [List.append_assoc] using List.append_inj_right hEq h1
  have htail2 : z₂ ++ (u.reverse ++ z₃) =
      (b ++ p₂ ++ b.reverse) ++ (u.reverse ++ (a.reverse ++ p₃)) :=
    List.append_cancel_left htail1
  have hz2_eq : z₂ = b ++ p₂ ++ b.reverse := List.append_inj_left htail2 h2
  have htail3 : u.reverse ++ z₃ = u.reverse ++ (a.reverse ++ p₃) :=
    List.append_inj_right htail2 h2
  exact ⟨hz1_eq, hz2_eq, List.append_cancel_left htail3⟩

/-- Boundary criterion for `IsMaximalRepeatIn`. -/
private lemma isMaximalRepeatIn_of_boundary {α : Type*} [DecidableEq α]
    {w z₁ u z₂ z₃ : List α}
    (hw : IsDOW w) (hu : IsSOW u) (hw_u : w = z₁ ++ u ++ z₂ ++ u ++ z₃)
    (hleft : z₁.getLast? = none ∨ z₁.getLast? ≠ z₂.getLast?)
    (hright : z₃.head? = none ∨ z₂.head? ≠ z₃.head?) :
    IsMaximalRepeatIn u w := by
  rw [isMaximalRepeatIn_iff]
  refine ⟨isRepeatWordIn_iff.mpr ⟨hu, z₁, z₂, z₃, hw_u⟩, ?_⟩
  intro v hv huv
  rcases isRepeatWordIn_iff.mp hv with ⟨hv_sow, p₁, p₂, p₃, hw_v⟩
  rcases huv with ⟨a, b, hv_eq⟩
  obtain ⟨hz1, hz2, hz3⟩ := repeatWord_subword_split hw (isSOW_iff.mp hu).1 (isSOW_iff.mp hu).2
    hw_u (isSOW_iff.mp hv_sow).2 hv_eq.symm hw_v
  have ha : a = [] := by
    by_contra hane
    have h1 : z₁.getLast? = a.getLast? := by rw [hz1, List.getLast?_append_of_ne_nil _ hane]
    have h2 : z₂.getLast? = a.getLast? := by rw [hz2, List.getLast?_append_of_ne_nil _ hane]
    have hne : a.getLast? ≠ none := by simp [hane]
    rcases hleft with hnone | hneq
    · exact hne (h1.symm.trans hnone)
    · exact hneq (h1.trans h2.symm)
  have hb : b = [] := by
    by_contra hbne
    have h2 : z₂.head? = b.head? := by
      rw [hz2, List.append_assoc, List.head?_append_of_ne_nil _ hbne]
    have h3 : z₃.head? = b.head? := by rw [hz3, List.head?_append_of_ne_nil _ hbne]
    have hne : b.head? ≠ none := by simp [hbne]
    rcases hright with hnone | hneq
    · exact hne (h3.symm.trans hnone)
    · exact hneq (h2.trans h3.symm)
  simp [← hv_eq, ha, hb]

/-- Boundary criterion for `IsMaximalReturnIn`. -/
private lemma isMaximalReturnIn_of_boundary {α : Type*} [DecidableEq α]
    {w z₁ u z₂ z₃ : List α}
    (hw : IsDOW w) (hu : IsSOW u) (hw_u : w = z₁ ++ u ++ z₂ ++ u.reverse ++ z₃)
    (hleft : z₁.getLast? = none ∨ z₃.head? = none ∨ z₁.getLast? ≠ z₃.head?)
    (hmid : z₂.length < 2 ∨ z₂.head? ≠ z₂.getLast?) :
    IsMaximalReturnIn u w := by
  rw [isMaximalReturnIn_iff]
  refine ⟨isReturnWordIn_iff.mpr ⟨hu, z₁, z₂, z₃, hw_u⟩, ?_⟩
  intro v hv huv
  rcases isReturnWordIn_iff.mp hv with ⟨hv_sow, p₁, p₂, p₃, hw_v⟩
  rcases huv with ⟨a, b, hv_eq⟩
  obtain ⟨hz1, hz2, hz3⟩ := returnWord_subword_split hw (isSOW_iff.mp hu).1 (isSOW_iff.mp hu).2
    hw_u (isSOW_iff.mp hv_sow).2 hv_eq.symm hw_v
  have ha : a = [] := by
    by_contra hane
    have har : a.reverse ≠ [] := by simpa using hane
    have h1 : z₁.getLast? = a.getLast? := by rw [hz1, List.getLast?_append_of_ne_nil _ hane]
    have h3 : z₃.head? = a.getLast? := by
      rw [hz3, List.head?_append_of_ne_nil _ har, List.head?_reverse]
    have hne : a.getLast? ≠ none := by simp [hane]
    rcases hleft with hnone1 | hnone3 | hneq
    · exact hne (h1.symm.trans hnone1)
    · exact hne (h3.symm.trans hnone3)
    · exact hneq (h1.trans h3.symm)
  have hb : b = [] := by
    by_contra hbne
    have hbr : b.reverse ≠ [] := by simpa using hbne
    have hblen : 1 ≤ b.length := List.length_pos_of_ne_nil hbne
    have hz2_len : 2 ≤ z₂.length := by rw [hz2]; simp; omega
    have hhead : z₂.head? = b.head? := by
      rw [hz2, List.append_assoc, List.head?_append_of_ne_nil _ hbne]
    have hlast : z₂.getLast? = b.head? := by
      rw [hz2, List.getLast?_append_of_ne_nil _ hbr, List.getLast?_reverse]
    rcases hmid with hlt | hneq
    · omega
    · exact hneq (hhead.trans hlast.symm)
  simp [← hv_eq, ha, hb]

/-- Single-step split of `tangledCord σ ν m (j + 1)` into `P ++ u ++ C ++ σ.applySecond u`. -/
private lemma tc_step_split (σ : InsertionKind) {ν m : ℕ} (hν : 1 ≤ ν)
    (hdiv : σ = .ret → ν ∣ m) (j : ℕ) :
    let prev := tangledCord σ ν m j
    tangledCord σ ν m (j + 1) =
      prev.take (prev.length - m) ++ freshSOW prev ν ++
      prev.drop (prev.length - m) ++ σ.applySecond (freshSOW prev ν) := by
  dsimp only
  set prev := tangledCord σ ν m j
  have hplen : prev.length = 2 * m + 2 * j * ν := tc_length σ hν hdiv j
  have hprev : prev = prev.take (prev.length - m) ++ prev.drop (prev.length - m) ++ [] := by
    simp [List.take_append_drop]
  rw [tangledCord_succ]
  have h := insertWord_eq_of_split (I := ⟨σ, ν, prev.length - m + 1, prev.length + 1⟩)
    hprev (by simp) (by simp) (by simp) (by simp)
  simpa [List.append_assoc] using h

/-- The suffix of length `m` of `tangledCord σ ν m j` is duplicate-free. -/
private lemma tc_suffix_nodup (σ : InsertionKind) {ν m : ℕ} (hν : 1 ≤ ν)
    (hdiv : σ = .ret → ν ∣ m) (j : ℕ) :
    ((tangledCord σ ν m j).drop ((tangledCord σ ν m j).length - m)).Nodup := by
  induction j with
  | zero =>
    cases σ with
    | rep =>
      rw [tangledCord_zero_rep, repeatWordStd_length, repeatWordStd_def]
      have h : (List.range m).length = 2 * m - m := by simp; omega
      rw [List.drop_left' h]
      exact List.nodup_range
    | ret =>
      have hd : ν ∣ m := hdiv rfl
      have hhm : m / ν * ν = m := Nat.div_mul_cancel hd
      rw [tangledCord_zero_ret, interleavingRetWord_length, interleavingRetWord_def, hhm,
        tc_flatMap_range', hhm]
      have hdrop : (List.range m).length = 2 * m - m := by simp; omega
      rw [List.drop_left' hdrop]
      have hcnt : ∀ a, ((List.range (m / ν)).flatMap
          (fun i => (List.range' (i * ν) ν).reverse)).count a = (List.range m).count a := by
        intro a
        conv_rhs => rw [← hhm, ← tc_flatMap_range' (m / ν) ν]
        have aux : ∀ l : List ℕ,
            (l.flatMap (fun i => (List.range' (i * ν) ν).reverse)).count a =
            (l.flatMap (fun i => List.range' (i * ν) ν)).count a := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]
        exact aux (List.range (m / ν))
      rw [List.nodup_iff_count_le_one]
      intro a
      rw [hcnt a]
      exact List.nodup_iff_count_le_one.mp List.nodup_range a
  | succ j ih =>
    set prev := tangledCord σ ν m j
    have hplen : prev.length = 2 * m + 2 * j * ν := tc_length σ hν hdiv j
    have hnext := tc_step_split σ hν hdiv j
    dsimp only at hnext
    have hnext_len : (tangledCord σ ν m (j + 1)).length = prev.length + 2 * ν := by
      rw [tc_length σ hν hdiv (j + 1), hplen]; ring
    have hCu_nd : (prev.drop (prev.length - m) ++ σ.applySecond (freshSOW prev ν)).Nodup := by
      refine List.nodup_append.mpr ⟨ih, ?_, ?_⟩
      · cases σ <;> simp [freshSOW_nodup]
      · intro a ha b hb hab
        rw [applySecond_mem] at hb
        exact freshSOW_disjoint prev ν hb (hab ▸ List.mem_of_mem_drop ha)
    have hdrop_eq : (tangledCord σ ν m (j + 1)).drop
        ((tangledCord σ ν m (j + 1)).length - m) =
        (prev.drop (prev.length - m) ++ σ.applySecond (freshSOW prev ν)).drop ν := by
      rw [hnext_len, hnext]
      have hrw : prev.take (prev.length - m) ++ freshSOW prev ν ++
          prev.drop (prev.length - m) ++ σ.applySecond (freshSOW prev ν) =
          (prev.take (prev.length - m) ++ freshSOW prev ν) ++
          (prev.drop (prev.length - m) ++ σ.applySecond (freshSOW prev ν)) := by
        simp [List.append_assoc]
      rw [hrw, List.drop_append]
      have h1 : prev.length + 2 * ν - m -
          (prev.take (prev.length - m) ++ freshSOW prev ν).length = ν := by
        simp only [List.length_append, List.length_take, freshSOW_length]; omega
      have h2 : (prev.take (prev.length - m) ++ freshSOW prev ν).length ≤
          prev.length + 2 * ν - m := by
        simp only [List.length_append, List.length_take, freshSOW_length]; omega
      rw [List.drop_eq_nil_of_le h2, List.nil_append, h1]
    rw [hdrop_eq]
    exact hCu_nd.sublist (List.drop_sublist _ _)

/-- Exact prefix-`Nodup` threshold for `tangledCord σ ν m j` (`j ≥ 1`):
the prefix of length `m + ν` is duplicate-free, while the prefix of length `m + ν + 1` is not. -/
private lemma tc_take_nodup_threshold (σ : InsertionKind) {ν m j : ℕ}
    (hν : 1 ≤ ν) (hdiv : σ = .ret → ν ∣ m) (hj : 1 ≤ j) :
    ((tangledCord σ ν m j).take (m + ν)).Nodup ∧
    ¬ ((tangledCord σ ν m j).take (m + ν + 1)).Nodup := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  induction k with
  | zero =>
    set t0 := tangledCord σ ν m 0
    have ht0_len : t0.length = 2 * m := by simpa using tc_length σ hν hdiv 0
    set z₁ := t0.take m
    set z₃ := t0.drop m
    have hz1_len : z₁.length = m := by simp [z₁, ht0_len]; omega
    have hz3_len : z₃.length = m := by simp [z₃, ht0_len]; omega
    have ht0_eq : t0 = z₁ ++ z₃ := (List.take_append_drop m t0).symm
    set u := freshSOW t0 ν
    have hu_len : u.length = ν := freshSOW_length t0 ν
    have ht1 : tangledCord σ ν m 1 = (z₁ ++ u) ++ (z₃ ++ σ.applySecond u) := by
      have hsp : t0 = z₁ ++ z₃ ++ [] := by simp [ht0_eq]
      rw [tangledCord_succ]
      have h := insertWord_eq_of_split (I := ⟨σ, ν, t0.length - m + 1, t0.length + 1⟩)
        hsp (by simp) (by simp [ht0_len, hz1_len]; omega)
        (by simp [ht0_len, hz1_len, hz3_len]; omega) (by simp)
      simpa [u, List.append_assoc] using h
    have hz1_eq : z₁ = List.range m := by
      cases σ with
      | rep =>
        simp only [z₁, t0, tangledCord_zero_rep, repeatWordStd_def]
        exact List.take_left' (List.length_range (n := m))
      | ret =>
        have hd : ν ∣ m := hdiv rfl
        have hhm : m / ν * ν = m := Nat.div_mul_cancel hd
        simp only [z₁, t0, tangledCord_zero_ret, interleavingRetWord_def, tc_flatMap_range', hhm]
        exact List.take_left' (List.length_range (n := m))
    have hz1u_nd : (z₁ ++ u).Nodup := by
      refine List.nodup_append.mpr ⟨by rw [hz1_eq]; exact List.nodup_range,
        freshSOW_nodup t0 ν, ?_⟩
      intro a ha b hb hab
      exact freshSOW_disjoint t0 ν hb (hab ▸ List.mem_of_mem_take ha)
    have htake1 : (tangledCord σ ν m 1).take (m + ν) = z₁ ++ u := by
      rw [ht1]
      exact List.take_left' (by simp [hz1_len, hu_len])
    refine ⟨htake1 ▸ hz1u_nd, ?_⟩
    have hpos : 0 < (z₃ ++ σ.applySecond u).length := by simp [hz3_len, hu_len]; omega
    let c : ℕ := (z₃ ++ σ.applySecond u)[0]'hpos
    have hc_mem : c ∈ z₁ ++ u := by
      have hc_in : c ∈ z₃ ++ σ.applySecond u := List.getElem_mem hpos
      rw [List.mem_append, applySecond_mem] at hc_in
      rcases hc_in with hc3 | hcu
      · apply List.mem_append_left
        rw [hz1_eq, List.mem_range]
        cases σ with
        | rep =>
          have hz3_eq : z₃ = List.range m := by
            simp only [z₃, t0, tangledCord_zero_rep, repeatWordStd_def]
            exact List.drop_left' (List.length_range (n := m))
          rw [hz3_eq, List.mem_range] at hc3; exact hc3
        | ret =>
          have hd : ν ∣ m := hdiv rfl
          have hhm : m / ν * ν = m := Nat.div_mul_cancel hd
          have hc_t0 : c ∈ t0 := List.mem_of_mem_drop hc3
          dsimp only [t0] at hc_t0
          rw [tangledCord_zero_ret, interleavingRetWord_def, List.mem_append] at hc_t0
          rcases hc_t0 with h | h <;> rw [List.mem_flatMap] at h
          · rcases h with ⟨i, hi, hmem⟩
            rw [List.mem_range] at hi
            rw [List.mem_range'] at hmem
            rcases hmem with ⟨r, hr, hc_eq⟩
            have : (i + 1) * ν ≤ m := by
              calc (i + 1) * ν ≤ (m / ν) * ν := Nat.mul_le_mul_right ν hi
                _ = m := hhm
            rw [Nat.add_mul, Nat.one_mul] at this
            rw [hc_eq]; omega
          · rcases h with ⟨i, hi, hmem⟩
            rw [List.mem_range] at hi
            rw [List.mem_reverse, List.mem_range'] at hmem
            rcases hmem with ⟨r, hr, hc_eq⟩
            have : (i + 1) * ν ≤ m := by
              calc (i + 1) * ν ≤ (m / ν) * ν := Nat.mul_le_mul_right ν hi
                _ = m := hhm
            rw [Nat.add_mul, Nat.one_mul] at this
            rw [hc_eq]; omega
      · exact List.mem_append_right _ hcu
    have htake2 : (tangledCord σ ν m 1).take (m + ν + 1) = (z₁ ++ u) ++ [c] := by
      rw [ht1, List.take_append]
      have hlen1 : (z₁ ++ u).length = m + ν := by simp [hz1_len, hu_len]
      rw [List.take_of_length_le (by omega), hlen1, Nat.add_sub_cancel_left]
      cases hls : z₃ ++ σ.applySecond u with
      | nil => simp [hls] at hpos
      | cons x xs =>
        have hcx : c = x := by simp [c, hls]
        simp [hcx]
    rw [htake2, List.nodup_append]
    intro ⟨_, _, hdisj⟩
    exact hdisj c hc_mem c (by simp) rfl
  | succ k ih =>
    set prev := tangledCord σ ν m (k + 1)
    have hplen : prev.length = 2 * m + 2 * (k + 1) * ν := tc_length σ hν hdiv (k + 1)
    have hstep : (tangledCord σ ν m (k + 2)).take (m + ν + 1) = prev.take (m + ν + 1) := by
      rw [tangledCord_succ, insertWord_split]
      have hge : m + ν + 1 ≤ prev.length - m := by
        have : 2 * ν ≤ 2 * (k + 1) * ν := by nlinarith
        omega
      have h1 : (prev.take (prev.length - m)).length = prev.length - m := by simp
      have hrw : prev.take (prev.length - m) ++ freshSOW prev ν ++
          (prev.drop (prev.length - m)).take (prev.length + 1 - (prev.length - m + 1)) ++
          σ.applySecond (freshSOW prev ν) ++ prev.drop (prev.length + 1 - 1) =
          prev.take (prev.length - m) ++ (freshSOW prev ν ++
          (prev.drop (prev.length - m)).take (prev.length + 1 - (prev.length - m + 1)) ++
          σ.applySecond (freshSOW prev ν) ++ prev.drop (prev.length + 1 - 1)) := by
        simp [List.append_assoc]
      rw [show (prev.length - m + 1) - 1 = prev.length - m by omega, hrw,
        List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hge]
    have hstep0 : (tangledCord σ ν m (k + 2)).take (m + ν) = prev.take (m + ν) := by
      have h := congrArg (List.take (m + ν)) hstep
      simpa [List.take_take] using h
    rw [hstep0, hstep]
    exact ih (Nat.succ_pos k)

/-- Two equivalent words have the same prefix-`Nodup` threshold. -/
private lemma eq_of_take_nodup_threshold {α : Type*} {w₁ w₂ : List α} {a b : ℕ}
    (heq : WordEquiv w₁ w₂)
    (h1 : (w₁.take a).Nodup) (hn1 : ¬ (w₁.take (a + 1)).Nodup)
    (h2 : (w₂.take b).Nodup) (hn2 : ¬ (w₂.take (b + 1)).Nodup) : a = b := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  have hiff : ∀ k, (w₁.take k).Nodup ↔ (w₂.take k).Nodup := by
    intro k
    have htk : (w₁.take k).map f = w₂.take k := by rw [← hf, List.map_take]
    rw [← htk, List.nodup_map_iff f.injective]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (w₁.take (a + 1)).Nodup := by
      rw [hiff]
      have heq_tk : w₂.take (a + 1) = (w₂.take b).take (a + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [heq_tk]
      exact h2.sublist (List.take_sublist _ _)
    exact hn1 hsub
  · have hsub : (w₂.take (b + 1)).Nodup := by
      rw [← hiff]
      have heq_tk : w₁.take (b + 1) = (w₁.take a).take (b + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [heq_tk]
      exact h1.sublist (List.take_sublist _ _)
    exact hn2 hsub

/-- `WordEquiv` preserves `IsRepeatWordIn`. -/
private lemma isRepeatWordIn_map_equiv {α : Type*} (f : Equiv.Perm α) {u w : List α} :
    IsRepeatWordIn (u.map f) (w.map f) ↔ IsRepeatWordIn u w := by
  simp only [isRepeatWordIn_iff, isSOW_map_equiv]
  constructor
  · rintro ⟨hu, z₁, z₂, z₃, hw⟩
    refine ⟨hu, z₁.map f.symm, z₂.map f.symm, z₃.map f.symm, ?_⟩
    have h := congrArg (List.map f.symm) hw
    simp only [List.map_append, List.map_map, Equiv.symm_comp_self, List.map_id] at h
    exact h
  · rintro ⟨hu, z₁, z₂, z₃, hw⟩
    exact ⟨hu, z₁.map f, z₂.map f, z₃.map f, by rw [hw]; simp [List.map_append]⟩

/-- `WordEquiv` preserves `IsReturnWordIn`. -/
private lemma isReturnWordIn_map_equiv {α : Type*} (f : Equiv.Perm α) {u w : List α} :
    IsReturnWordIn (u.map f) (w.map f) ↔ IsReturnWordIn u w := by
  simp only [isReturnWordIn_iff, isSOW_map_equiv]
  constructor
  · rintro ⟨hu, z₁, z₂, z₃, hw⟩
    refine ⟨hu, z₁.map f.symm, z₂.map f.symm, z₃.map f.symm, ?_⟩
    have h := congrArg (List.map f.symm) hw
    simp only [List.map_append, List.map_reverse, List.map_map, Equiv.symm_comp_self,
      List.map_id] at h
    exact h
  · rintro ⟨hu, z₁, z₂, z₃, hw⟩
    exact ⟨hu, z₁.map f, z₂.map f, z₃.map f, by rw [hw]; simp [List.map_append, List.map_reverse]⟩

/-- `WordEquiv` preserves `IsMaximalRepeatIn`. -/
private lemma isMaximalRepeatIn_map_equiv {α : Type*} (f : Equiv.Perm α) {u w : List α}
    (h : IsMaximalRepeatIn u w) : IsMaximalRepeatIn (u.map f) (w.map f) := by
  rw [isMaximalRepeatIn_iff] at h ⊢
  refine ⟨(isRepeatWordIn_map_equiv f).mpr h.1, ?_⟩
  intro v hv huv
  have hv' : IsRepeatWordIn (v.map f.symm) w := by
    have h1 : (v.map f.symm).map f = v := by simp [List.map_map, Equiv.self_comp_symm]
    exact (isRepeatWordIn_map_equiv f).mp (h1.symm ▸ hv)
  have huv' : u <:+: v.map f.symm := by
    rcases huv with ⟨a, b, hab⟩
    refine ⟨a.map f.symm, b.map f.symm, ?_⟩
    have h1 := congrArg (List.map f.symm) hab
    simp only [List.map_append, List.map_map, Equiv.symm_comp_self, List.map_id] at h1
    exact h1
  have heq := h.2 (v.map f.symm) hv' huv'
  have h1 := congrArg (List.map f) heq
  simpa [List.map_map, Equiv.self_comp_symm] using h1

/-- `WordEquiv` preserves `IsMaximalReturnIn`. -/
private lemma isMaximalReturnIn_map_equiv {α : Type*} (f : Equiv.Perm α) {u w : List α}
    (h : IsMaximalReturnIn u w) : IsMaximalReturnIn (u.map f) (w.map f) := by
  rw [isMaximalReturnIn_iff] at h ⊢
  refine ⟨(isReturnWordIn_map_equiv f).mpr h.1, ?_⟩
  intro v hv huv
  have hv' : IsReturnWordIn (v.map f.symm) w := by
    have h1 : (v.map f.symm).map f = v := by simp [List.map_map, Equiv.self_comp_symm]
    exact (isReturnWordIn_map_equiv f).mp (h1.symm ▸ hv)
  have huv' : u <:+: v.map f.symm := by
    rcases huv with ⟨a, b, hab⟩
    refine ⟨a.map f.symm, b.map f.symm, ?_⟩
    have h1 := congrArg (List.map f.symm) hab
    simp only [List.map_append, List.map_map, Equiv.symm_comp_self, List.map_id] at h1
    exact h1
  have heq := h.2 (v.map f.symm) hv' huv'
  have h1 := congrArg (List.map f) heq
  simpa [List.map_map, Equiv.self_comp_symm] using h1

/-- If `s₁` and `s₂` are both suffixes of the same word `w` and `s₁.length ≤ s₂.length`, then
`s₁ <:+ s₂`. -/
private lemma suffix_of_suffix_of_length_le {α : Type*} {s₁ s₂ w : List α}
    (h₁ : s₁ <:+ w) (h₂ : s₂ <:+ w) (hlen : s₁.length ≤ s₂.length) : s₁ <:+ s₂ := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  have hlen_p : p₂.length ≤ p₁.length := by
    have h1 := congrArg List.length hp₁
    have h2 := congrArg List.length hp₂
    simp only [List.length_append] at h1 h2
    omega
  have hEq : p₁ ++ s₁ = p₂ ++ s₂ := hp₁.trans hp₂.symm
  have hp1_split : p₁ = p₂ ++ p₁.drop p₂.length := by
    have ht := congrArg (List.take p₂.length) hEq
    rw [List.take_append_of_le_length hlen_p, List.take_left] at ht
    conv_lhs => rw [← List.take_append_drop p₂.length p₁, ht]
  refine ⟨p₁.drop p₂.length, ?_⟩
  rw [hp1_split, List.append_assoc] at hEq
  exact List.append_cancel_left hEq

/-! ### Section 2: Non-Tangled-Cord Palindrome Remark (`Submission.tex:773-774`) -/

/-- Remark (`Submission.tex:773-774`): the word `12324143` (`[0, 1, 2, 1, 3, 0, 3, 2]`) is a
palindrome DOW that is equivalent to a cyclic permutation of `T_ρ(1, 1, 3)`, yet is not
equivalent to any tangled cord `T_σ(ν, m, j)` (for any `σ`, `ν ≥ 1`, `m`, `j` with
`σ = .ret → ν ∣ m`). -/
theorem remark_palindrome_non_tangled :
    let w := [0, 1, 2, 1, 3, 0, 3, 2]
    IsDOW w ∧ IsPalindromeDOW w ∧
    (∃ a b : List ℕ, a ++ b = tangledCord .rep 1 1 3 ∧ WordEquiv w (b ++ a)) ∧
    (∀ (σ : InsertionKind) (ν m j : ℕ), 1 ≤ ν → (σ = .ret → ν ∣ m) →
      ¬ WordEquiv w (tangledCord σ ν m j)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isDOW_iff]
    intro a
    by_cases ha : a < 4
    · revert a; decide
    · left; rw [List.count_eq_zero]; simp; omega
  · rw [isPalindromeDOW_iff]
    exact wordEquiv_iff.mpr ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), by decide⟩
  · have ht0 : tangledCord .rep 1 1 0 = [0, 0] := by
      rw [tangledCord_zero_rep, repeatWordStd_def]; decide
    have ht1 : tangledCord .rep 1 1 1 = [0, 1, 0, 1] := by
      rw [tangledCord_succ, ht0, insertWord_split, freshSOW_def,
        tc_freshStart_eq_of_mem_le (k := 0) (by decide) (by decide)]
      simp only [applySecond_rep]; decide
    have ht2 : tangledCord .rep 1 1 2 = [0, 1, 0, 2, 1, 2] := by
      rw [tangledCord_succ, ht1, insertWord_split, freshSOW_def,
        tc_freshStart_eq_of_mem_le (k := 1) (by decide) (by decide)]
      simp only [applySecond_rep]; decide
    have ht3 : tangledCord .rep 1 1 3 = [0, 1, 0, 2, 1, 3, 2, 3] := by
      rw [tangledCord_succ, ht2, insertWord_split, freshSOW_def,
        tc_freshStart_eq_of_mem_le (k := 2) (by decide) (by decide)]
      simp only [applySecond_rep]; decide
    refine ⟨[0, 1, 0, 2], [1, 3, 2, 3], by rw [ht3]; rfl, ?_⟩
    let g : ℕ → ℕ
      | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0 | n => n
    exact wordEquiv_of_map_inj g (by decide) (by decide)
  · intro σ ν m j hν hdiv heq
    have hlen : 8 = 2 * m + 2 * j * ν := by
      have h := wordEquiv_length heq
      rw [tc_length σ hν hdiv j] at h
      simpa using h
    have hw_nd3 : (([0, 1, 2, 1, 3, 0, 3, 2] : List ℕ).take 3).Nodup := by decide
    have hw_nnd4 : ¬ (([0, 1, 2, 1, 3, 0, 3, 2] : List ℕ).take 4).Nodup := by decide
    cases j with
    | zero =>
      have hm4 : m = 4 := by omega
      subst hm4
      obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
      have h4_nd : ((tangledCord σ ν 4 0).take 4).Nodup := by
        cases σ with
        | rep =>
          rw [tangledCord_zero_rep, repeatWordStd_def,
            List.take_left' (List.length_range (n := 4))]
          exact List.nodup_range
        | ret =>
          have hhm : 4 / ν * ν = 4 := Nat.div_mul_cancel (hdiv rfl)
          rw [tangledCord_zero_ret, interleavingRetWord_def, tc_flatMap_range', hhm,
            List.take_left' (List.length_range (n := 4))]
          exact List.nodup_range
      have htk : (([0, 1, 2, 1, 3, 0, 3, 2] : List ℕ).take 4).map f =
          (tangledCord σ ν 4 0).take 4 := by rw [← hf, List.map_take]
      exact hw_nnd4 ((List.nodup_map_iff f.injective).mp (htk.symm ▸ h4_nd))
    | succ j' =>
      obtain ⟨hnd, hnnd⟩ := tc_take_nodup_threshold σ hν hdiv (Nat.succ_pos j')
      have hmn : 3 = m + ν := eq_of_take_nodup_threshold heq hw_nd3 hw_nnd4 hnd hnnd
      have hjv : j' * ν = 1 := by nlinarith
      have hν1 : ν = 1 := by
        have hle : ν ≤ 1 := by
          by_contra h
          have hj0 : 1 ≤ j' := by nlinarith
          nlinarith
        omega
      have hj'1 : j' = 1 := by rw [hν1, Nat.mul_one] at hjv; exact hjv
      have hm2 : m = 2 := by omega
      subst hν1; subst hj'1; subst hm2
      have htc_val : tangledCord σ 1 2 2 = [0, 1, 2, 0, 3, 1, 2, 3] := by
        have ht0 : tangledCord σ 1 2 0 = [0, 1, 0, 1] := by
          cases σ with
          | rep => rw [tangledCord_zero_rep, repeatWordStd_def]; decide
          | ret => rw [tangledCord_zero_ret, interleavingRetWord_def]; decide
        have ht1 : tangledCord σ 1 2 1 = [0, 1, 2, 0, 1, 2] := by
          rw [tangledCord_succ, ht0, insertWord_split, freshSOW_def,
            tc_freshStart_eq_of_mem_le (k := 1) (by decide) (by decide)]
          cases σ <;> simp only [applySecond_rep, applySecond_ret] <;> decide
        rw [tangledCord_succ, ht1, insertWord_split, freshSOW_def,
          tc_freshStart_eq_of_mem_le (k := 2) (by decide) (by decide)]
        cases σ <;> simp only [applySecond_rep, applySecond_ret] <;> decide
      obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
      rw [htc_val] at hf
      have h0 : f 0 = 0 := by have := congrArg (fun l => l[0]?) hf; simpa using this
      have h3 : f 1 = 0 := by have := congrArg (fun l => l[3]?) hf; simpa using this
      have : (0 : ℕ) = 1 := f.injective (h0.trans h3.symm)
      omega

/-! ### Section 3: Example of Maximal Repeat and Return Words (`Submission.tex:781-795`) -/

/-- Example (`Submission.tex:781-795`):
1. `T_ρ(2, 3, 2) = [0, 1, 2, 3, 4, 0, 1, 5, 6, 2, 3, 4, 5, 6]` has maximal repeat words
   `[0, 1]`, `[2, 3, 4]`, and `[5, 6]`. The paper's text (`Submission.tex:793`) lists `33` (`[2]`)
   and `4545` (`[3, 4]`) separately as maximal repeat words, whereas both are proper factors of
   the maximal repeat word `345345` (`[2, 3, 4]`), so neither `[2]` nor `[3, 4]` is maximal.
2. `T_τ(2, 4, 1) = [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4]` has maximal return words
   `[0, 1]`, `[2, 3]`, and `[4, 5]`. -/
theorem example_maximal_tangled :
    tangledCord .rep 2 3 2 = [0, 1, 2, 3, 4, 0, 1, 5, 6, 2, 3, 4, 5, 6] ∧
    IsMaximalRepeatIn [0, 1] (tangledCord .rep 2 3 2) ∧
    IsMaximalRepeatIn [2, 3, 4] (tangledCord .rep 2 3 2) ∧
    IsMaximalRepeatIn [5, 6] (tangledCord .rep 2 3 2) ∧
    ¬ IsMaximalRepeatIn [2] (tangledCord .rep 2 3 2) ∧
    ¬ IsMaximalRepeatIn [3, 4] (tangledCord .rep 2 3 2) ∧
    tangledCord .ret 2 4 1 = [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] ∧
    IsMaximalReturnIn [0, 1] (tangledCord .ret 2 4 1) ∧
    IsMaximalReturnIn [2, 3] (tangledCord .ret 2 4 1) ∧
    IsMaximalReturnIn [4, 5] (tangledCord .ret 2 4 1) := by
  have hs0 : tangledCord .rep 2 3 0 = [0, 1, 2, 0, 1, 2] := by
    rw [tangledCord_zero_rep, repeatWordStd_def]; decide
  have hs1 : tangledCord .rep 2 3 1 = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4] := by
    rw [tangledCord_succ, hs0, insertWord_split, freshSOW_def,
      tc_freshStart_eq_of_mem_le (k := 2) (by decide) (by decide)]
    simp only [applySecond_rep]; decide
  have hs2 : tangledCord .rep 2 3 2 = [0, 1, 2, 3, 4, 0, 1, 5, 6, 2, 3, 4, 5, 6] := by
    rw [tangledCord_succ, hs1, insertWord_split, freshSOW_def,
      tc_freshStart_eq_of_mem_le (k := 4) (by decide) (by decide)]
    simp only [applySecond_rep]; decide
  have ht0 : tangledCord .ret 2 4 0 = [0, 1, 2, 3, 1, 0, 3, 2] := by
    rw [tangledCord_zero_ret, interleavingRetWord_def]; decide
  have ht1 : tangledCord .ret 2 4 1 = [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] := by
    rw [tangledCord_succ, ht0, insertWord_split, freshSOW_def,
      tc_freshStart_eq_of_mem_le (k := 3) (by decide) (by decide)]
    simp only [applySecond_ret]; decide
  have hdow_s2 : IsDOW (tangledCord .rep 2 3 2) :=
    tc_isDOW .rep (by decide) (fun h => by cases h) 2
  have hdow_t1 : IsDOW (tangledCord .ret 2 4 1) :=
    tc_isDOW .ret (by decide) (fun _ => ⟨2, rfl⟩) 1
  have hmax234 : IsMaximalRepeatIn [2, 3, 4] (tangledCord .rep 2 3 2) :=
    isMaximalRepeatIn_of_boundary hdow_s2 (isSOW_iff.mpr ⟨by simp, by decide⟩)
      (z₁ := [0, 1]) (z₂ := [0, 1, 5, 6]) (z₃ := [5, 6]) (by rw [hs2]; rfl)
      (Or.inr (by decide)) (Or.inr (by decide))
  refine ⟨hs2, ?_, hmax234, ?_, ?_, ?_, ht1, ?_, ?_, ?_⟩
  · exact isMaximalRepeatIn_of_boundary hdow_s2 (isSOW_iff.mpr ⟨by simp, by decide⟩)
      (z₁ := []) (z₂ := [2, 3, 4]) (z₃ := [5, 6, 2, 3, 4, 5, 6]) (by rw [hs2]; rfl)
      (Or.inl rfl) (Or.inr (by decide))
  · exact isMaximalRepeatIn_of_boundary hdow_s2 (isSOW_iff.mpr ⟨by simp, by decide⟩)
      (z₁ := [0, 1, 2, 3, 4, 0, 1]) (z₂ := [2, 3, 4]) (z₃ := []) (by rw [hs2]; rfl)
      (Or.inr (by decide)) (Or.inl rfl)
  · intro h
    have h234 := (isMaximalRepeatIn_iff.mp h).2 [2, 3, 4]
      (isMaximalRepeatIn_iff.mp hmax234).1 ⟨[], [3, 4], rfl⟩
    simp at h234
  · intro h
    have h234 := (isMaximalRepeatIn_iff.mp h).2 [2, 3, 4]
      (isMaximalRepeatIn_iff.mp hmax234).1 ⟨[2], [], rfl⟩
    simp at h234
  · exact isMaximalReturnIn_of_boundary hdow_t1 (isSOW_iff.mpr ⟨by simp, by decide⟩)
      (z₁ := []) (z₂ := [2, 3, 4, 5]) (z₃ := [3, 2, 5, 4]) (by rw [ht1]; rfl)
      (Or.inl rfl) (Or.inr (by decide))
  · exact isMaximalReturnIn_of_boundary hdow_t1 (isSOW_iff.mpr ⟨by simp, by decide⟩)
      (z₁ := [0, 1]) (z₂ := [4, 5, 1, 0]) (z₃ := [5, 4]) (by rw [ht1]; rfl)
      (Or.inr (Or.inr (by decide))) (Or.inr (by decide))
  · exact isMaximalReturnIn_of_boundary hdow_t1 (isSOW_iff.mpr ⟨by simp, by decide⟩)
      (z₁ := [0, 1, 2, 3]) (z₂ := [1, 0, 3, 2]) (z₃ := []) (by rw [ht1]; rfl)
      (Or.inr (Or.inl rfl)) (Or.inr (by decide))

/-! ### Section 4: Maximal-Ending Theorems and Parameter Uniqueness (`Submission.tex:797-807`) -/

/-- Every `ρ`-tangled cord `T_ρ(ν, m, j)` with `j ≥ 2` ends with a maximal repeat word of size
`ν` (`Submission.tex:798`). -/
theorem tangledCord_rep_ends_maximal_repeat {ν m j : ℕ} (hν : 1 ≤ ν) (hj : 2 ≤ j) :
    ∃ P C u : List ℕ,
      tangledCord .rep ν m j = P ++ u ++ C ++ u ∧
      u.length = ν ∧
      IsMaximalRepeatIn u (tangledCord .rep ν m j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  set prev := tangledCord .rep ν m (k + 1)
  have hplen : prev.length = 2 * m + 2 * (k + 1) * ν :=
    tc_length .rep hν (fun h => by cases h) (k + 1)
  have hw_eq : tangledCord .rep ν m (k + 2) =
      prev.take (prev.length - m) ++ freshSOW prev ν ++
      prev.drop (prev.length - m) ++ freshSOW prev ν := by
    simpa [applySecond_rep] using tc_step_split .rep hν (fun h => by cases h) (k + 1)
  refine ⟨prev.take (prev.length - m), prev.drop (prev.length - m), freshSOW prev ν,
    hw_eq, freshSOW_length prev ν, ?_⟩
  have hdow : IsDOW (tangledCord .rep ν m (k + 2)) :=
    tc_isDOW .rep hν (fun h => by cases h) (k + 2)
  apply isMaximalRepeatIn_of_boundary hdow (freshSOW_isSOW prev hν)
    (z₁ := prev.take (prev.length - m)) (z₂ := prev.drop (prev.length - m)) (z₃ := [])
    (by simp [hw_eq]) _ (Or.inl rfl)
  right
  have hP_len : (prev.take (prev.length - m)).length = prev.length - m := by simp
  have hC_len : (prev.drop (prev.length - m)).length = m := by simp; omega
  have hP_pos : 0 < (prev.take (prev.length - m)).length := by
    have : 2 * ν ≤ 2 * (k + 1) * ν := by nlinarith
    omega
  by_cases hm : m = 0
  · have hC_nil : prev.drop (prev.length - m) = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hP_ne : prev.take (prev.length - m) ≠ [] := List.ne_nil_of_length_pos hP_pos
    rw [hC_nil, List.getLast?_nil]
    simp [hP_ne]
  · have hC_ne : prev.drop (prev.length - m) ≠ [] := List.ne_nil_of_length_pos (by omega)
    set prev0 := tangledCord .rep ν m k
    have hp0_len : prev0.length = 2 * m + 2 * k * ν :=
      tc_length .rep hν (fun h => by cases h) k
    have hP0_len : (prev0.take (prev0.length - m)).length = prev0.length - m := by simp
    have hC0_len : (prev0.drop (prev0.length - m)).length = m := by simp; omega
    set u0 := freshSOW prev0 ν
    have hu0_len : u0.length = ν := freshSOW_length prev0 ν
    have hprev_eq : prev = prev0.take (prev0.length - m) ++ u0 ++
        prev0.drop (prev0.length - m) ++ u0 := by
      simpa [prev, u0, applySecond_rep] using tc_step_split .rep hν (fun h => by cases h) k
    have hu0_pos : 0 < u0.length := by omega
    let lastSym : ℕ := u0[ν - 1]'(by omega)
    have hC_last : (prev.drop (prev.length - m)).getLast? = some lastSym := by
      have h1 : prev.getLast? = (prev.drop (prev.length - m)).getLast? := by
        conv_lhs => rw [← List.take_append_drop (prev.length - m) prev]
        exact List.getLast?_append_of_ne_nil _ hC_ne
      have h2 : prev.getLast? = u0.getLast? := by
        rw [hprev_eq, List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos hu0_pos)]
      rw [← h1, h2, List.getLast?_eq_getElem?, hu0_len, List.getElem?_eq_getElem (by omega)]
    set idx := prev.length - m - 1
    have hP_last : (prev.take (prev.length - m)).getLast? = prev[idx]? := by
      rw [List.getLast?_eq_getElem?, hP_len, List.getElem?_take]
      rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : idx < prev.length - m) h)]
    intro heq_last
    rw [hP_last, hC_last] at heq_last
    have hlast_u0 : lastSym ∈ u0 := List.getElem_mem (by omega)
    have hlast_disj : lastSym ∉ prev0 := freshSOW_disjoint prev0 ν hlast_u0
    have hC0_not : lastSym ∉ prev0.drop (prev0.length - m) := fun h =>
      hlast_disj (List.mem_of_mem_drop h)
    have hidx_val : idx + 1 = (prev0.take (prev0.length - m)).length + 2 * ν := by
      have h1 : 2 * (k + 1) * ν = 2 * k * ν + 2 * ν := by ring
      omega
    rw [hprev_eq] at heq_last
    have hne_mem : ∀ (l : List ℕ) (i : ℕ), lastSym ∉ l → l[i]? ≠ some lastSym :=
      fun l i hnl hi => hnl (List.mem_of_getElem? hi)
    by_cases hlt_C : idx < (prev0.take (prev0.length - m)).length + ν + m
    · rw [List.append_assoc, List.getElem?_append_right (by simp [hu0_len]; omega),
        List.getElem?_append_left (by simp [hu0_len, hC0_len]; omega)] at heq_last
      exact hne_mem _ _ hC0_not heq_last
    · rw [List.getElem?_append_right (by simp [hu0_len, hC0_len]; omega)] at heq_last
      have hlt_u : idx - (prev0.take (prev0.length - m) ++ u0 ++
          prev0.drop (prev0.length - m)).length < u0.length := by
        simp only [List.length_append, hu0_len, hC0_len]; omega
      rw [List.getElem?_eq_getElem hlt_u, Option.some.injEq] at heq_last
      have hinj := (List.Nodup.getElem_inj_iff (freshSOW_nodup prev0 ν)).mp heq_last
      simp only [List.length_append, hu0_len, hC0_len] at hinj
      omega

/-- Every `τ`-tangled cord `T_τ(ν, m, j)` with `j ≥ 1` ends with a maximal return word of size
`ν` (`Submission.tex:797`). -/
theorem tangledCord_ret_ends_maximal_return {ν m j : ℕ}
    (hν : 1 ≤ ν) (hdiv : ν ∣ m) (hj : 1 ≤ j) :
    ∃ P C u : List ℕ,
      tangledCord .ret ν m j = P ++ u ++ C ++ u.reverse ∧
      u.length = ν ∧
      IsMaximalReturnIn u (tangledCord .ret ν m j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  set prev := tangledCord .ret ν m k
  have hC_nd : (prev.drop (prev.length - m)).Nodup := tc_suffix_nodup .ret hν (fun _ => hdiv) k
  have hw_eq : tangledCord .ret ν m (k + 1) =
      prev.take (prev.length - m) ++ freshSOW prev ν ++
      prev.drop (prev.length - m) ++ (freshSOW prev ν).reverse := by
    simpa [applySecond_ret] using tc_step_split .ret hν (fun _ => hdiv) k
  refine ⟨prev.take (prev.length - m), prev.drop (prev.length - m), freshSOW prev ν,
    hw_eq, freshSOW_length prev ν, ?_⟩
  have hdow : IsDOW (tangledCord .ret ν m (k + 1)) :=
    tc_isDOW .ret hν (fun _ => hdiv) (k + 1)
  apply isMaximalReturnIn_of_boundary hdow (freshSOW_isSOW prev hν)
    (z₁ := prev.take (prev.length - m)) (z₂ := prev.drop (prev.length - m)) (z₃ := [])
    (by simp [hw_eq]) (Or.inr (Or.inl rfl))
  by_cases hlt : (prev.drop (prev.length - m)).length < 2
  · exact Or.inl hlt
  · right
    intro heq_hl
    have h0 : 0 < (prev.drop (prev.length - m)).length := by omega
    have hl : (prev.drop (prev.length - m)).length - 1 < (prev.drop (prev.length - m)).length := by
      omega
    rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem h0, List.getElem?_eq_getElem hl, Option.some.injEq] at heq_hl
    have hinj := (List.Nodup.getElem_inj_iff hC_nd).mp heq_hl
    omega

/-- Uniqueness Proposition, part (1) (`Submission.tex:804`):
if `T_ρ(ν₁, m₁, j₁) ~ T_ρ(ν₂, m₂, j₂)` with `j₁ ≥ 2` and `j₂ ≥ 1`, then
`(ν₁, m₁, j₁) = (ν₂, m₂, j₂)`. -/
theorem prop_tangledCord_unique_rep {ν₁ m₁ j₁ ν₂ m₂ j₂ : ℕ}
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hj₁ : 2 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (heq : WordEquiv (tangledCord .rep ν₁ m₁ j₁) (tangledCord .rep ν₂ m₂ j₂)) :
    ν₁ = ν₂ ∧ m₁ = m₂ ∧ j₁ = j₂ := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  have hlen : 2 * m₁ + 2 * j₁ * ν₁ = 2 * m₂ + 2 * j₂ * ν₂ := by
    have h := congrArg List.length hf
    rw [List.length_map, tc_length .rep hν₁ (fun h => by cases h) j₁,
      tc_length .rep hν₂ (fun h => by cases h) j₂] at h
    exact h
  obtain ⟨P₁, C₁, u₁, hw₁, hu₁_len, hmax₁⟩ := tangledCord_rep_ends_maximal_repeat (m := m₁) hν₁ hj₁
  have hmax₁' : IsMaximalRepeatIn (u₁.map f) (tangledCord .rep ν₂ m₂ j₂) :=
    hf ▸ isMaximalRepeatIn_map_equiv f hmax₁
  have hsuf₁ : u₁.map f <:+ tangledCord .rep ν₂ m₂ j₂ := by
    refine ⟨(P₁ ++ u₁ ++ C₁).map f, ?_⟩
    rw [← hf, hw₁]; simp [List.map_append]
  have hj₂_ge2 : 2 ≤ j₂ := by
    by_contra hlt
    have hj₂_eq : j₂ = 1 := by omega
    subst hj₂_eq
    set t0 := tangledCord .rep ν₂ m₂ 0
    have ht0_eq : t0 = List.range m₂ ++ List.range m₂ := by
      dsimp only [t0]; rw [tangledCord_zero_rep, repeatWordStd_def]
    set u0 := freshSOW t0 ν₂
    have ht1 : tangledCord .rep ν₂ m₂ 1 = (List.range m₂ ++ u0) ++ (List.range m₂ ++ u0) := by
      have hsp : t0 = List.range m₂ ++ List.range m₂ ++ [] := by simp [ht0_eq]
      rw [tangledCord_succ]
      have h := insertWord_eq_of_split (I := ⟨.rep, ν₂, t0.length - m₂ + 1, t0.length + 1⟩)
        hsp (by simp)
        (by rw [ht0_eq]; simp)
        (by rw [ht0_eq]; simp)
        (by simp)
      simpa [u0, List.append_assoc] using h
    set v := List.range m₂ ++ u0
    have hv_sow : IsSOW v := by
      rw [isSOW_iff]
      refine ⟨fun hnil => by have := congrArg List.length hnil; simp [v, u0] at this; omega, ?_⟩
      refine List.nodup_append.mpr ⟨List.nodup_range, freshSOW_nodup t0 ν₂, ?_⟩
      intro a ha b hb hab
      exact freshSOW_disjoint t0 ν₂ hb (hab ▸ by rw [ht0_eq]; simp [ha])
    have hv_rep : IsRepeatWordIn v (tangledCord .rep ν₂ m₂ 1) :=
      isRepeatWordIn_iff.mpr ⟨hv_sow, [], [], [], by simp [ht1, v]⟩
    have hv_suf : v <:+ tangledCord .rep ν₂ m₂ 1 := ⟨v, ht1.symm⟩
    have hv_len : v.length = m₂ + ν₂ := by simp [v, u0]
    have hlt_len : (u₁.map f).length < v.length := by
      rw [List.length_map, hu₁_len, hv_len]
      nlinarith
    have hsub : u₁.map f <:+: v :=
      (suffix_of_suffix_of_length_le hsuf₁ hv_suf (le_of_lt hlt_len)).isInfix
    have heqv := (isMaximalRepeatIn_iff.mp hmax₁').2 v hv_rep hsub
    have := congrArg List.length heqv
    omega
  obtain ⟨P₂, C₂, u₂, hw₂, hu₂_len, hmax₂⟩ :=
    tangledCord_rep_ends_maximal_repeat (m := m₂) hν₂ hj₂_ge2
  have hsuf₂ : u₂ <:+ tangledCord .rep ν₂ m₂ j₂ := ⟨P₂ ++ u₂ ++ C₂, hw₂.symm⟩
  have hν_eq : ν₁ = ν₂ := by
    rcases le_total (u₁.map f).length u₂.length with hle | hle
    · have hsub : u₁.map f <:+: u₂ := (suffix_of_suffix_of_length_le hsuf₁ hsuf₂ hle).isInfix
      have hequ := (isMaximalRepeatIn_iff.mp hmax₁').2 u₂ (isMaximalRepeatIn_iff.mp hmax₂).1 hsub
      have h := congrArg List.length hequ
      simpa [hu₁_len, hu₂_len] using h
    · have hsub : u₂ <:+: u₁.map f := (suffix_of_suffix_of_length_le hsuf₂ hsuf₁ hle).isInfix
      have hequ := (isMaximalRepeatIn_iff.mp hmax₂).2 (u₁.map f)
        (isMaximalRepeatIn_iff.mp hmax₁').1 hsub
      have h := congrArg List.length hequ
      simpa [hu₁_len, hu₂_len] using h.symm
  subst hν_eq
  obtain ⟨hnd₁, hnnd₁⟩ :=
    tc_take_nodup_threshold .rep hν₁ (fun h => by cases h) (by omega : 1 ≤ j₁)
  obtain ⟨hnd₂, hnnd₂⟩ := tc_take_nodup_threshold .rep hν₁ (fun h => by cases h) hj₂
  have hmν : m₁ + ν₁ = m₂ + ν₁ := eq_of_take_nodup_threshold heq hnd₁ hnnd₁ hnd₂ hnnd₂
  have hm_eq : m₁ = m₂ := by omega
  subst hm_eq
  have hj_eq : j₁ = j₂ := by nlinarith
  exact ⟨rfl, rfl, hj_eq⟩

/-- Uniqueness Proposition, part (2) (`Submission.tex:805`):
if `T_τ(ν₁, m₁, j₁) ~ T_τ(ν₂, m₂, j₂)` with `j₁, j₂ ≥ 1` and `ν₁ ∣ m₁`, `ν₂ ∣ m₂`, then
`(ν₁, m₁, j₁) = (ν₂, m₂, j₂)`. -/
theorem prop_tangledCord_unique_ret {ν₁ m₁ j₁ ν₂ m₂ j₂ : ℕ}
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hd₁ : ν₁ ∣ m₁) (hd₂ : ν₂ ∣ m₂)
    (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (heq : WordEquiv (tangledCord .ret ν₁ m₁ j₁) (tangledCord .ret ν₂ m₂ j₂)) :
    ν₁ = ν₂ ∧ m₁ = m₂ ∧ j₁ = j₂ := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  have hlen : 2 * m₁ + 2 * j₁ * ν₁ = 2 * m₂ + 2 * j₂ * ν₂ := by
    have h := congrArg List.length hf
    rw [List.length_map, tc_length .ret hν₁ (fun _ => hd₁) j₁,
      tc_length .ret hν₂ (fun _ => hd₂) j₂] at h
    exact h
  obtain ⟨P₁, C₁, u₁, hw₁, hu₁_len, hmax₁⟩ := tangledCord_ret_ends_maximal_return hν₁ hd₁ hj₁
  obtain ⟨P₂, C₂, u₂, hw₂, hu₂_len, hmax₂⟩ := tangledCord_ret_ends_maximal_return hν₂ hd₂ hj₂
  have hmax₁' : IsMaximalReturnIn (u₁.map f) (tangledCord .ret ν₂ m₂ j₂) :=
    hf ▸ isMaximalReturnIn_map_equiv f hmax₁
  have hsuf₁ : (u₁.map f).reverse <:+ tangledCord .ret ν₂ m₂ j₂ := by
    refine ⟨(P₁ ++ u₁ ++ C₁).map f, ?_⟩
    rw [← hf, hw₁]; simp [List.map_append, List.map_reverse]
  have hsuf₂ : u₂.reverse <:+ tangledCord .ret ν₂ m₂ j₂ := ⟨P₂ ++ u₂ ++ C₂, hw₂.symm⟩
  have hν_eq : ν₁ = ν₂ := by
    rcases le_total (u₁.map f).reverse.length u₂.reverse.length with hle | hle
    · have hsuf : (u₁.map f).reverse <:+ u₂.reverse :=
        suffix_of_suffix_of_length_le hsuf₁ hsuf₂ hle
      have hsub : u₁.map f <:+: u₂ := by
        rcases hsuf with ⟨r, hr⟩
        refine ⟨[], r.reverse, ?_⟩
        have h := congrArg List.reverse hr
        simpa using h
      have hequ := (isMaximalReturnIn_iff.mp hmax₁').2 u₂ (isMaximalReturnIn_iff.mp hmax₂).1 hsub
      have h := congrArg List.length hequ
      simpa [hu₁_len, hu₂_len] using h
    · have hsuf : u₂.reverse <:+ (u₁.map f).reverse :=
        suffix_of_suffix_of_length_le hsuf₂ hsuf₁ hle
      have hsub : u₂ <:+: u₁.map f := by
        rcases hsuf with ⟨r, hr⟩
        refine ⟨[], r.reverse, ?_⟩
        have h := congrArg List.reverse hr
        simpa using h
      have hequ := (isMaximalReturnIn_iff.mp hmax₂).2 (u₁.map f)
        (isMaximalReturnIn_iff.mp hmax₁').1 hsub
      have h := congrArg List.length hequ
      simpa [hu₁_len, hu₂_len] using h.symm
  subst hν_eq
  obtain ⟨hnd₁, hnnd₁⟩ := tc_take_nodup_threshold .ret hν₁ (fun _ => hd₁) hj₁
  obtain ⟨hnd₂, hnnd₂⟩ := tc_take_nodup_threshold .ret hν₁ (fun _ => hd₂) hj₂
  have hmν : m₁ + ν₁ = m₂ + ν₁ := eq_of_take_nodup_threshold heq hnd₁ hnnd₁ hnd₂ hnnd₂
  have hm_eq : m₁ = m₂ := by omega
  subst hm_eq
  have hj_eq : j₁ = j₂ := by nlinarith
  exact ⟨rfl, rfl, hj_eq⟩

end

end Papers.arxiv_1811_11739
