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

/-!
# Interleaving and Nested Insertions (§3.1)

Formalizes Section 3.1 of Cruz, Ferrari, Jonoska, Nabergall, and Saito (`arXiv:1811.11739`),
together with canonical family properties and palindrome remarks for `repeatWordStd`,
`returnWordStd`, `interleavingRetWord`, and `nestedRepWord`:

- Canonical family API: lengths, `ν = 1` specializations (`Submission.tex:279, 335`), DOW and
  palindrome proofs (`Submission.tex:744-748`), block-form characterizations, and half-split
  extension lemmas for `Int(h, ν)` and `Nes(h, ν)`.
- Proposition `prop_caseA` (`Submission.tex:285-293`) and Example `ex_a`
  (`Submission.tex:322-331`) for interleaving insertions.
- Proposition `prop_caseB` (`Submission.tex:337-345`) and Example `ex_b`
  (`Submission.tex:375-385`) for nested insertions.
- Proposition `prop_AB-conv` (`Submission.tex:387-415`) establishing the converse for all four
  canonical families.
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Private List & Block Helpers -/

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (ν : ℕ)
    (h : ∀ a ∈ l, (f a).length = ν) : (l.flatMap f).length = l.length * ν := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma flatMap_range'_eq_range (h ν : ℕ) :
    (List.range h).flatMap (fun i => List.range' (i * ν) ν) = List.range (h * ν) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      List.range_eq_range', List.range_eq_range']
    simpa [Nat.zero_add, Nat.one_mul, Nat.add_mul] using
      (List.range'_append (s := 0) (m := h * ν) (n := ν) (step := 1))

private lemma count_flatMap_eq_sum {α β : Type*} [DecidableEq β] (l : List α) (f : α → List β)
    (a : β) : (l.flatMap f).count a = (l.map (fun x => (f x).count a)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

private lemma count_flatMap_range'_rev (h ν a : ℕ) :
    ((List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)).count a =
      (List.range (h * ν)).count a := by
  rw [← flatMap_range'_eq_range h ν, count_flatMap_eq_sum, count_flatMap_eq_sum]
  congr 1
  apply List.map_congr_left
  intro i _
  exact List.count_reverse

private lemma count_reverse_flatMap_range' (h ν a : ℕ) :
    ((List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν)).count a =
      (List.range (h * ν)).count a := by
  rw [← flatMap_range'_eq_range h ν, count_flatMap_eq_sum, count_flatMap_eq_sum]
  rw [List.map_reverse, List.sum_reverse]

private lemma nodup_wordEquiv_of_length_eq {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hlen : l₁.length = l₂.length) :
    WordEquiv l₁ l₂ := by
  classical
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact wordEquiv_refl []
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b s =>
      rw [List.nodup_cons] at h₁ h₂
      obtain ⟨f, hf⟩ := wordEquiv_iff.mp (ih h₁.2 h₂.2 (by simpa using hlen))
      refine wordEquiv_iff.mpr ⟨f.trans (Equiv.swap (f a) b), ?_⟩
      simp only [List.map_cons, Equiv.trans_apply, Equiv.swap_apply_left, List.cons.injEq,
        true_and]
      rw [← hf]
      apply List.map_congr_left
      intro x hx
      rw [Equiv.trans_apply]
      have hne1 : f x ≠ f a := fun h => h₁.1 (f.injective h ▸ hx)
      have hne2 : f x ≠ b := by
        intro h
        have hfx_mem : f x ∈ s := by rw [← hf]; exact List.mem_map_of_mem hx
        exact h₂.1 (h ▸ hfx_mem)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private lemma eq_of_flatMap_id_eq_of_length {α : Type*} {A B : List (List α)} {ν : ℕ}
    (hA : ∀ x ∈ A, x.length = ν) (hB : ∀ y ∈ B, y.length = ν)
    (hAB : A.length = B.length) (hflat : A.flatMap id = B.flatMap id) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => simp at hAB
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.flatMap_cons, id_eq] at hflat
      have hab_len : a.length = b.length :=
        (hA a (by simp)).trans (hB b (by simp)).symm
      have hab : a = b := List.append_inj_left hflat hab_len
      have hrest : as.flatMap id = bs.flatMap id := List.append_inj_right hflat hab_len
      rw [hab, ih (fun x hx => hA x (by simp [hx])) (fun y hy => hB y (by simp [hy]))
        (by simpa using hAB) hrest]

private lemma exists_perm_map_blocks {xs : List (List ℕ)} {ν : ℕ}
    (hlen : ∀ x ∈ xs, x.length = ν) (hnd : (xs.flatMap id).Nodup) :
    ∃ f : Equiv.Perm ℕ, ∀ (i : ℕ) (hi : i < xs.length),
      (xs[i]'hi).map f = List.range' (i * ν) ν := by
  have hw_len : (xs.flatMap id).length = xs.length * ν :=
    length_flatMap_const xs id ν hlen
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp
    (nodup_wordEquiv_of_length_eq hnd List.nodup_range (by rw [hw_len, List.length_range]))
  refine ⟨f, ?_⟩
  let A : List (List ℕ) := xs.map (List.map f)
  let B : List (List ℕ) := (List.range xs.length).map (fun i => List.range' (i * ν) ν)
  have hA_len : ∀ x ∈ A, x.length = ν := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simp [hlen y hy]
  have hB_len : ∀ y ∈ B, y.length = ν := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨i, _, rfl⟩
    simp
  have hAB_len : A.length = B.length := by simp [A, B]
  have hflat : A.flatMap id = B.flatMap id := by
    have hA_flat : A.flatMap id = (xs.flatMap id).map f := by
      dsimp only [A]
      rw [List.flatMap_map, List.map_flatMap]
      rfl
    have hB_flat : B.flatMap id = List.range (xs.length * ν) := by
      dsimp only [B]
      rw [List.flatMap_map]
      exact flatMap_range'_eq_range xs.length ν
    rw [hA_flat, hB_flat, hf]
  have hAB : A = B := eq_of_flatMap_id_eq_of_length hA_len hB_len hAB_len hflat
  intro i hi
  have hiA : i < A.length := by simpa [A] using hi
  have hiB : i < B.length := by simpa [B] using hi
  have hget := congrArg (fun l => l[i]?) hAB
  rw [List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB, Option.some.injEq] at hget
  simpa [A, B] using hget

private lemma nodup_length_le_range {l : List ℕ} {n : ℕ}
    (hnd : l.Nodup) (hlt : ∀ a ∈ l, a < n) : l.length ≤ n := by
  have hsub : ∀ a ∈ l, a ∈ List.range n := fun a ha => List.mem_range.mpr (hlt a ha)
  have hlen : l.length ≤ (List.range n).length := by
    have aux : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intros; exact Nat.zero_le _
      | cons x xs ih =>
        intro l₂ hnd' hsub'
        rw [List.nodup_cons] at hnd'
        have hx : x ∈ l₂ := hsub' x (by simp)
        have hsub'' : ∀ a ∈ xs, a ∈ l₂.erase x := fun a ha =>
          (List.mem_erase_of_ne (fun h => hnd'.1 (by rwa [← h]))).mpr (hsub' a (by simp [ha]))
        have h1 := ih (l₂.erase x) hnd'.2 hsub''
        have h2 : (l₂.erase x).length + 1 = l₂.length := by
          rw [List.length_erase_of_mem hx]
          have := List.length_pos_of_mem hx; omega
        simp only [List.length_cons]; omega
    exact aux l (List.range n) hnd hsub
  simpa using hlen

private lemma freshStart_eq_of_mem_le {w : List ℕ} {k : ℕ}
    (hlt : ∀ a ∈ w, a < k + 1) (hmem : k ∈ w) : freshStart w = k + 1 :=
  le_antisymm (freshStart_le_of_forall_lt hlt) (lt_freshStart_of_mem hmem)

/-! ### Section 1: Canonical Family API (`repeatWordStd`, `returnWordStd`, `Int`, `Nes`) -/

/-- Length of the canonical repeat word `repeatWordStd m`. -/
@[simp]
theorem repeatWordStd_length (m : ℕ) : (repeatWordStd m).length = 2 * m := by
  rw [repeatWordStd_def, List.length_append, List.length_range]; omega

/-- Length of the canonical return word `returnWordStd m`. -/
@[simp]
theorem returnWordStd_length (m : ℕ) : (returnWordStd m).length = 2 * m := by
  rw [returnWordStd_def, List.length_append, List.length_reverse, List.length_range]; omega

/-- Length of the interleaving sequence of return words `Int(h, ν)`. -/
@[simp]
theorem interleavingRetWord_length (h ν : ℕ) :
    (interleavingRetWord h ν).length = 2 * (h * ν) := by
  rw [interleavingRetWord_def, List.length_append, flatMap_range'_eq_range, List.length_range]
  have h2 : ((List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)).length = h * ν := by
    rw [length_flatMap_const (List.range h) _ ν (fun _ _ => by simp), List.length_range]
  omega

/-- Length of the nested sequence of repeat words `Nes(h, ν)`. -/
@[simp]
theorem nestedRepWord_length (h ν : ℕ) :
    (nestedRepWord h ν).length = 2 * (h * ν) := by
  rw [nestedRepWord_def, List.length_append, flatMap_range'_eq_range, List.length_range]
  have h2 : ((List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν)).length = h * ν := by
    rw [length_flatMap_const (List.range h).reverse _ ν (fun _ _ => by simp),
      List.length_reverse, List.length_range]
  omega

/-- For `ν = 1`, `Int(h, 1)` is the canonical repeat word of size `h` (`Submission.tex:279`). -/
theorem interleavingRetWord_one_right (h : ℕ) :
    interleavingRetWord h 1 = repeatWordStd h := by
  rw [interleavingRetWord_def, repeatWordStd_def]
  have hrev : (fun i => (List.range' (i * 1) 1).reverse) = (fun i => List.range' (i * 1) 1) := by
    funext i; simp
  rw [hrev, flatMap_range'_eq_range, Nat.mul_one]

/-- For `ν = 1`, `Nes(h, 1)` is the canonical return word of size `h` (`Submission.tex:335`). -/
theorem nestedRepWord_one_right (h : ℕ) :
    nestedRepWord h 1 = returnWordStd h := by
  rw [nestedRepWord_def, returnWordStd_def, flatMap_range'_eq_range, Nat.mul_one]
  congr 1
  simp

/-- `repeatWordStd m` is a DOW. -/
theorem repeatWordStd_isDOW (m : ℕ) : IsDOW (repeatWordStd m) := by
  rw [isDOW_iff]
  intro a
  rw [repeatWordStd_def, List.count_append]
  by_cases ha : a < m
  · right
    have hc : (List.range m).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    omega
  · left
    have hc : (List.range m).count a = 0 :=
      List.count_eq_zero.mpr (by simpa [List.mem_range] using ha)
    omega

/-- `returnWordStd m` is a DOW. -/
theorem returnWordStd_isDOW (m : ℕ) : IsDOW (returnWordStd m) := by
  rw [isDOW_iff]
  intro a
  rw [returnWordStd_def, List.count_append, List.count_reverse]
  by_cases ha : a < m
  · right
    have hc : (List.range m).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    omega
  · left
    have hc : (List.range m).count a = 0 :=
      List.count_eq_zero.mpr (by simpa [List.mem_range] using ha)
    omega

/-- `interleavingRetWord h ν` is a DOW. -/
theorem interleavingRetWord_isDOW (h ν : ℕ) : IsDOW (interleavingRetWord h ν) := by
  rw [isDOW_iff]
  intro a
  rw [interleavingRetWord_def, List.count_append, flatMap_range'_eq_range,
    count_flatMap_range'_rev]
  by_cases ha : a < h * ν
  · right
    have hc : (List.range (h * ν)).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    omega
  · left
    have hc : (List.range (h * ν)).count a = 0 :=
      List.count_eq_zero.mpr (by simpa [List.mem_range] using ha)
    omega

/-- `nestedRepWord h ν` is a DOW. -/
theorem nestedRepWord_isDOW (h ν : ℕ) : IsDOW (nestedRepWord h ν) := by
  rw [isDOW_iff]
  intro a
  rw [nestedRepWord_def, List.count_append, flatMap_range'_eq_range,
    count_reverse_flatMap_range']
  by_cases ha : a < h * ν
  · right
    have hc : (List.range (h * ν)).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    omega
  · left
    have hc : (List.range (h * ν)).count a = 0 :=
      List.count_eq_zero.mpr (by simpa [List.mem_range] using ha)
    omega

/-- `repeatWordStd m` is a palindrome DOW (`Submission.tex:744`). -/
theorem repeatWordStd_isPalindromeDOW (m : ℕ) : IsPalindromeDOW (repeatWordStd m) := by
  rw [isPalindromeDOW_iff, repeatWordStd_def, List.reverse_append]
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp
    (nodup_wordEquiv_of_length_eq (List.nodup_range (n := m))
      (List.nodup_reverse.mpr (List.nodup_range (n := m))) (by simp))
  exact wordEquiv_iff.mpr ⟨f, by simp [List.map_append, hf]⟩

/-- `returnWordStd m` is a palindrome DOW (`Submission.tex:744`). -/
theorem returnWordStd_isPalindromeDOW (m : ℕ) : IsPalindromeDOW (returnWordStd m) := by
  rw [isPalindromeDOW_iff, returnWordStd_def, List.reverse_append, List.reverse_reverse]
  exact wordEquiv_refl _

/-- `Int(h, ν)` is a palindrome DOW (`Submission.tex:745-747`): reversing blocks
`f(x_i) = x_{h - i + 1}` maps `Int(h, ν)` to `Int(h, ν)^R`. -/
theorem interleavingRetWord_isPalindromeDOW (h ν : ℕ) :
    IsPalindromeDOW (interleavingRetWord h ν) := by
  rw [isPalindromeDOW_iff]
  by_cases hν : ν = 0
  · subst hν
    have hnil : interleavingRetWord h 0 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil, List.reverse_nil]
    exact wordEquiv_refl []
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero hν
  let g : ℕ → ℕ := fun a =>
    if a < h * ν then (h - 1 - a / ν) * ν + a % ν else a
  have hg_inv : ∀ a, g (g a) = a := by
    intro a
    by_cases ha : a < h * ν
    · set q := a / ν
      have hq_lt : q < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr_lt : a % ν < ν := Nat.mod_lt a hν_pos
      have hga_lt : (h - 1 - q) * ν + a % ν < h * ν := by
        have h1 : (h - 1 - q) + 1 ≤ h :=
          Nat.add_le_of_le_sub (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le q) hq_lt))
            (Nat.sub_le (h - 1) q)
        calc (h - 1 - q) * ν + a % ν
            < (h - 1 - q) * ν + ν := Nat.add_lt_add_left hr_lt _
          _ = ((h - 1 - q) + 1) * ν := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ h * ν := Nat.mul_le_mul_right ν h1
      have hga_div : ((h - 1 - q) * ν + a % ν) / ν = h - 1 - q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hν_pos, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hga_mod : ((h - 1 - q) * ν + a % ν) % ν = a % ν := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      simp only [g, ha, ↓reduceIte]
      change (if (h - 1 - q) * ν + a % ν < h * ν then
        (h - 1 - ((h - 1 - q) * ν + a % ν) / ν) * ν +
          ((h - 1 - q) * ν + a % ν) % ν else _) = a
      simp only [hga_lt, ↓reduceIte, hga_div, hga_mod]
      have hback : h - 1 - (h - 1 - q) = q := Nat.sub_sub_self (Nat.le_sub_one_of_lt hq_lt)
      rw [hback, Nat.mul_comm q ν, Nat.div_add_mod]
    · simp [g, ha]
  let f : Equiv.Perm ℕ := ⟨g, g, hg_inv, hg_inv⟩
  have hf_block : ∀ i < h,
      (List.range' (i * ν) ν).map f = List.range' ((h - 1 - i) * ν) ν := by
    intro i hi
    apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      have hr : r < ν := by simpa using hr2
      simp only [List.getElem_map, List.getElem_range', f, Equiv.coe_fn_mk, g]
      have hlt : i * ν + r < h * ν := by
        calc i * ν + r < i * ν + ν := Nat.add_lt_add_left hr _
          _ = (i + 1) * ν := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ h * ν := Nat.mul_le_mul_right ν hi
      have hdiv : (i * ν + r) / ν = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hν_pos, Nat.div_eq_of_lt hr, Nat.zero_add]
      have hmod : (i * ν + r) % ν = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      simp [hlt, hdiv, hmod]
  have hrange_rev : (List.range h).reverse = (List.range h).map (fun i => h - 1 - i) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]
  refine wordEquiv_iff.mpr ⟨f, ?_⟩
  rw [interleavingRetWord_def, List.map_append, List.reverse_append,
    List.reverse_flatMap, List.reverse_flatMap]
  congr 1
  · rw [List.map_flatMap, hrange_rev, List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    simp only [Function.comp_def, List.reverse_reverse]
    exact hf_block i (List.mem_range.mp hi)
  · rw [List.map_flatMap, hrange_rev, List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    simp only [Function.comp_def, List.map_reverse]
    rw [hf_block i (List.mem_range.mp hi)]

/-- `Nes(h, ν)` is a palindrome DOW (`Submission.tex:748`): reversing each block
`f(x_i) = x_i^R` maps `Nes(h, ν)` to `Nes(h, ν)^R`. -/
theorem nestedRepWord_isPalindromeDOW (h ν : ℕ) :
    IsPalindromeDOW (nestedRepWord h ν) := by
  rw [isPalindromeDOW_iff]
  by_cases hν : ν = 0
  · subst hν
    have hnil : nestedRepWord h 0 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil, List.reverse_nil]
    exact wordEquiv_refl []
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero hν
  let g : ℕ → ℕ := fun a =>
    if a < h * ν then (a / ν) * ν + (ν - 1 - a % ν) else a
  have hg_inv : ∀ a, g (g a) = a := by
    intro a
    by_cases ha : a < h * ν
    · have hq_lt : a / ν < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr_lt : a % ν < ν := Nat.mod_lt a hν_pos
      have hr'_lt : ν - 1 - a % ν < ν := by omega
      have hga_lt : (a / ν) * ν + (ν - 1 - a % ν) < h * ν := by
        calc (a / ν) * ν + (ν - 1 - a % ν)
            < (a / ν) * ν + ν := Nat.add_lt_add_left hr'_lt _
          _ = (a / ν + 1) * ν := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ h * ν := Nat.mul_le_mul_right ν hq_lt
      have hga_div : ((a / ν) * ν + (ν - 1 - a % ν)) / ν = a / ν := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hν_pos, Nat.div_eq_of_lt hr'_lt, Nat.zero_add]
      have hga_mod : ((a / ν) * ν + (ν - 1 - a % ν)) % ν = ν - 1 - a % ν := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt]
      simp only [g, ha, ↓reduceIte, hga_lt, hga_div, hga_mod]
      have hback : ν - 1 - (ν - 1 - a % ν) = a % ν := by omega
      rw [hback, Nat.mul_comm (a / ν) ν, Nat.div_add_mod]
    · simp [g, ha]
  let f : Equiv.Perm ℕ := ⟨g, g, hg_inv, hg_inv⟩
  have hf_block : ∀ i < h,
      (List.range' (i * ν) ν).map f = (List.range' (i * ν) ν).reverse := by
    intro i hi
    apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      have hr : r < ν := by simpa using hr2
      simp only [List.getElem_map, List.getElem_range', List.getElem_reverse,
        List.length_range', f, Equiv.coe_fn_mk, g]
      have hlt : i * ν + r < h * ν := by
        calc i * ν + r < i * ν + ν := Nat.add_lt_add_left hr _
          _ = (i + 1) * ν := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ h * ν := Nat.mul_le_mul_right ν hi
      have hdiv : (i * ν + r) / ν = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hν_pos, Nat.div_eq_of_lt hr, Nat.zero_add]
      have hmod : (i * ν + r) % ν = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      simp [hlt, hdiv, hmod]
  refine wordEquiv_iff.mpr ⟨f, ?_⟩
  rw [nestedRepWord_def, List.map_append, List.reverse_append,
    List.reverse_flatMap, List.reverse_flatMap, List.reverse_reverse]
  congr 1
  · rw [List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    exact hf_block i (List.mem_range.mp hi)
  · rw [List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    exact hf_block i (List.mem_range.mp (List.mem_reverse.mp hi))

/-- Block-form characterization of `Int(h, ν)`: if `xs` consists of `h` blocks of length `ν` whose
concatenation is duplicate-free, then `xs.flatMap id ++ xs.flatMap List.reverse ~ Int(h, ν)`. -/
theorem wordEquiv_interleavingRetWord_of_blocks {xs : List (List ℕ)} {h ν : ℕ}
    (hxs : xs.length = h) (hlen : ∀ x ∈ xs, x.length = ν) (hnd : (xs.flatMap id).Nodup) :
    WordEquiv (xs.flatMap id ++ xs.flatMap List.reverse) (interleavingRetWord h ν) := by
  subst hxs
  obtain ⟨f, hf⟩ := exists_perm_map_blocks hlen hnd
  refine wordEquiv_iff.mpr ⟨f, ?_⟩
  rw [interleavingRetWord_def, List.map_append]
  have h1 : (xs.flatMap id).map f =
      (List.range xs.length).flatMap (fun i => List.range' (i * ν) ν) := by
    have hA : xs.map (List.map f) =
        (List.range xs.length).map (fun i => List.range' (i * ν) ν) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simpa using hf i (by simpa using hi1)
    calc (xs.flatMap id).map f = (xs.map (List.map f)).flatMap id := by
          rw [List.map_flatMap, List.flatMap_map]; rfl
      _ = ((List.range xs.length).map (fun i => List.range' (i * ν) ν)).flatMap id := by rw [hA]
      _ = (List.range xs.length).flatMap (fun i => List.range' (i * ν) ν) := by
          rw [List.flatMap_map]; rfl
  have h2 : (xs.flatMap List.reverse).map f =
      (List.range xs.length).flatMap (fun i => (List.range' (i * ν) ν).reverse) := by
    have hA : xs.map (fun x => x.reverse.map f) =
        (List.range xs.length).map (fun i => (List.range' (i * ν) ν).reverse) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.map_reverse]
      rw [hf i (by simpa using hi1)]
    calc (xs.flatMap List.reverse).map f = (xs.map (fun x => x.reverse.map f)).flatMap id := by
          rw [List.map_flatMap, List.flatMap_map]; rfl
      _ = ((List.range xs.length).map (fun i => (List.range' (i * ν) ν).reverse)).flatMap id := by
          rw [hA]
      _ = (List.range xs.length).flatMap (fun i => (List.range' (i * ν) ν).reverse) := by
          rw [List.flatMap_map]; rfl
  rw [h1, h2]

/-- Chunkwise-reversal characterization of `Int(h, ν)`: if `z₁` is a SOW of length `h * ν` and
`z₃` is obtained by reversing each consecutive length-`ν` chunk of `z₁`, then
`z₁ ++ z₃ ~ Int(h, ν)`. -/
theorem wordEquiv_interleavingRetWord_of_chunks {z₁ : List ℕ} {h ν : ℕ}
    (hsow : IsSOW z₁) (hlen : z₁.length = h * ν) :
    WordEquiv (z₁ ++ (List.range h).flatMap (fun i => ((z₁.drop (i * ν)).take ν).reverse))
      (interleavingRetWord h ν) := by
  let xs : List (List ℕ) := (List.range h).map (fun i => (z₁.drop (i * ν)).take ν)
  have hxs_flat : xs.flatMap id = z₁ := by
    have hgen : ∀ k ≤ h,
        ((List.range k).map (fun i => (z₁.drop (i * ν)).take ν)).flatMap id = z₁.take (k * ν) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, id_eq]
        rw [Nat.add_mul, Nat.one_mul, List.take_add]
    rw [hgen h (le_refl h), ← hlen, List.take_length]
  have hxs_rev : xs.flatMap List.reverse =
      (List.range h).flatMap (fun i => ((z₁.drop (i * ν)).take ν).reverse) := by
    simp [xs, List.flatMap_map]
  have hxs_len : ∀ x ∈ xs, x.length = ν := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi' : i < h := List.mem_range.mp hi
    have hle : i * ν + ν ≤ h * ν := by
      calc i * ν + ν = (i + 1) * ν := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ h * ν := Nat.mul_le_mul_right ν hi'
    simp only [List.length_take, List.length_drop, hlen]
    omega
  rw [← hxs_rev, ← hxs_flat]
  exact wordEquiv_interleavingRetWord_of_blocks (by simp [xs]) hxs_len
    (hxs_flat.symm ▸ (isSOW_iff.mp hsow).2)

/-- Block-form characterization of `Nes(h, ν)`: if `xs` consists of `h` blocks of length `ν` whose
concatenation is duplicate-free, then `xs.flatMap id ++ xs.reverse.flatMap id ~ Nes(h, ν)`. -/
theorem wordEquiv_nestedRepWord_of_blocks {xs : List (List ℕ)} {h ν : ℕ}
    (hxs : xs.length = h) (hlen : ∀ x ∈ xs, x.length = ν) (hnd : (xs.flatMap id).Nodup) :
    WordEquiv (xs.flatMap id ++ xs.reverse.flatMap id) (nestedRepWord h ν) := by
  subst hxs
  obtain ⟨f, hf⟩ := exists_perm_map_blocks hlen hnd
  refine wordEquiv_iff.mpr ⟨f, ?_⟩
  rw [nestedRepWord_def, List.map_append]
  have hA : xs.map (List.map f) = (List.range xs.length).map (fun i => List.range' (i * ν) ν) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simpa using hf i (by simpa using hi1)
  have h1 : (xs.flatMap id).map f =
      (List.range xs.length).flatMap (fun i => List.range' (i * ν) ν) := by
    calc (xs.flatMap id).map f = (xs.map (List.map f)).flatMap id := by
          rw [List.map_flatMap, List.flatMap_map]; rfl
      _ = ((List.range xs.length).map (fun i => List.range' (i * ν) ν)).flatMap id := by rw [hA]
      _ = (List.range xs.length).flatMap (fun i => List.range' (i * ν) ν) := by
          rw [List.flatMap_map]; rfl
  have h2 : (xs.reverse.flatMap id).map f =
      (List.range xs.length).reverse.flatMap (fun i => List.range' (i * ν) ν) := by
    calc (xs.reverse.flatMap id).map f = (xs.reverse.map (List.map f)).flatMap id := by
          rw [List.map_flatMap, List.flatMap_map]; rfl
      _ = ((xs.map (List.map f)).reverse).flatMap id := by rw [List.map_reverse]
      _ = (((List.range xs.length).map (fun i => List.range' (i * ν) ν)).reverse).flatMap id := by
          rw [hA]
      _ = ((List.range xs.length).reverse.map (fun i => List.range' (i * ν) ν)).flatMap id := by
          rw [← List.map_reverse]
      _ = (List.range xs.length).reverse.flatMap (fun i => List.range' (i * ν) ν) := by
          rw [List.flatMap_map]; rfl
  rw [h1, h2]

/-- If `WordEquiv l₁ l₂` and `l₁, l₂` use the exact same alphabet of symbols, then there is a
symbol bijection mapping `l₁` to `l₂` that fixes every symbol outside `l₁`. -/
theorem wordEquiv_of_same_alphabet_fix {α : Type*} {l₁ l₂ : List α}
    (heq : WordEquiv l₁ l₂) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    ∃ f : Equiv.Perm α, l₁.map f = l₂ ∧ ∀ a, a ∉ l₁ → f a = a := by
  classical
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  have hf_mem : ∀ a, a ∈ l₁ ↔ f a ∈ l₁ := by
    intro a
    constructor
    · intro ha
      have hfa : f a ∈ l₂ := by rw [← hf]; exact List.mem_map_of_mem ha
      exact (hmem (f a)).mpr hfa
    · intro hfa
      have hfa2 : f a ∈ l₂ := (hmem (f a)).mp hfa
      rw [← hf, List.mem_map] at hfa2
      rcases hfa2 with ⟨b, hb, hba⟩
      exact f.injective hba ▸ hb
  have hfs_mem : ∀ a, a ∈ l₁ ↔ f.symm a ∈ l₁ := by
    intro a
    rw [hf_mem (f.symm a), Equiv.apply_symm_apply]
  let g : α → α := fun a => if a ∈ l₁ then f a else a
  let gInv : α → α := fun a => if a ∈ l₁ then f.symm a else a
  have hleft : ∀ a, gInv (g a) = a := by
    intro a
    by_cases ha : a ∈ l₁
    · have hfa : f a ∈ l₁ := (hf_mem a).mp ha
      simp [g, gInv, ha, hfa]
    · simp [g, gInv, ha]
  have hright : ∀ a, g (gInv a) = a := by
    intro a
    by_cases ha : a ∈ l₁
    · have hfa : f.symm a ∈ l₁ := (hfs_mem a).mp ha
      simp [g, gInv, ha, hfa]
    · simp [g, gInv, ha]
  refine ⟨⟨g, gInv, hleft, hright⟩, ?_, ?_⟩
  · rw [← hf]
    apply List.map_congr_left
    intro a ha
    simp [g, ha]
  · intro a ha
    simp [g, ha]

/-- Half-split and block-extension API for `Int(h, ν)`: if `z₁, z₃` are SOWs with
`z₁ ++ z₃ ~ Int(h, ν)` (`h, ν ≥ 1`), then `|z₁| = |z₃| = hν`, and for any SOW `u` of length `ν`
disjoint from `z₁ ++ z₃`, we have `z₁ ++ u ++ z₃ ++ u^R ~ Int(h + 1, ν)` and
`u ++ z₁ ++ u^R ++ z₃ ~ z₁ ++ u ++ z₃ ++ u^R`. -/
theorem interleavingRetWord_half_split {z₁ z₃ : List ℕ} {h ν : ℕ}
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃)
    (heq : WordEquiv (z₁ ++ z₃) (interleavingRetWord h ν)) :
    z₁.length = h * ν ∧ z₃.length = h * ν ∧
    ∀ u : List ℕ, IsSOW u → u.length = ν → (∀ a ∈ u, a ∉ z₁ ++ z₃) →
      WordEquiv (z₁ ++ u ++ z₃ ++ u.reverse) (interleavingRetWord (h + 1) ν) ∧
      WordEquiv (u ++ z₁ ++ u.reverse ++ z₃) (z₁ ++ u ++ z₃ ++ u.reverse) := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  have hlen_sum : z₁.length + z₃.length = 2 * (h * ν) := by
    have := congrArg List.length hf
    simp only [List.length_map, List.length_append, interleavingRetWord_length] at this
    exact this
  have hmem_int : ∀ a ∈ interleavingRetWord h ν, a < h * ν := by
    intro a ha
    rw [interleavingRetWord_def, List.mem_append, flatMap_range'_eq_range, List.mem_range] at ha
    rcases ha with hlt | hmem
    · exact hlt
    · have hpos : 0 < ((List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)).count a :=
        List.count_pos_iff.mpr hmem
      rw [count_flatMap_range'_rev] at hpos
      exact List.mem_range.mp (List.count_pos_iff.mp hpos)
  have hz1_le : z₁.length ≤ h * ν := by
    have hnd : (z₁.map f).Nodup := (List.nodup_map_iff f.injective).mpr (isSOW_iff.mp hs1).2
    have hlt : ∀ a ∈ z₁.map f, a < h * ν := fun a ha =>
      hmem_int a (by rw [← hf, List.map_append]; exact List.mem_append_left _ ha)
    simpa using nodup_length_le_range hnd hlt
  have hz3_le : z₃.length ≤ h * ν := by
    have hnd : (z₃.map f).Nodup := (List.nodup_map_iff f.injective).mpr (isSOW_iff.mp hs3).2
    have hlt : ∀ a ∈ z₃.map f, a < h * ν := fun a ha =>
      hmem_int a (by rw [← hf, List.map_append]; exact List.mem_append_right _ ha)
    simpa using nodup_length_le_range hnd hlt
  have hz1_len : z₁.length = h * ν := by omega
  have hz3_len : z₃.length = h * ν := by omega
  refine ⟨hz1_len, hz3_len, ?_⟩
  rw [List.map_append, interleavingRetWord_def] at hf
  have hleft_len : (z₁.map f).length =
      ((List.range h).flatMap (fun i => List.range' (i * ν) ν)).length := by
    rw [List.length_map, hz1_len, flatMap_range'_eq_range, List.length_range]
  have hf1 : z₁.map f = (List.range h).flatMap (fun i => List.range' (i * ν) ν) :=
    List.append_inj_left hf hleft_len
  have hf3 : z₃.map f = (List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse) :=
    List.append_inj_right hf hleft_len
  let xs : List (List ℕ) := (List.range h).map (fun i => (List.range' (i * ν) ν).map f.symm)
  have hxs_flat : xs.flatMap id = z₁ := by
    have h := congrArg (List.map f.symm) hf1
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at h
    rw [h]
    simp [xs, List.flatMap_map, List.map_flatMap]
  have hxs_rev : xs.flatMap List.reverse = z₃ := by
    have h := congrArg (List.map f.symm) hf3
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at h
    rw [h]
    simp [xs, List.flatMap_map, List.map_flatMap, List.map_reverse]
  have hxs_len : ∀ x ∈ xs, x.length = ν := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    simp
  intro u hu hu_len hu_disj
  have hnd_right : (z₁ ++ u).Nodup :=
    List.nodup_append.mpr ⟨(isSOW_iff.mp hs1).2, (isSOW_iff.mp hu).2,
      fun a ha1 b hb heq => hu_disj b hb (by simp [← heq, ha1])⟩
  have hnd_left : (u ++ z₁).Nodup :=
    List.nodup_append.mpr ⟨(isSOW_iff.mp hu).2, (isSOW_iff.mp hs1).2,
      fun a ha b hb1 heq => hu_disj a ha (by simp [heq, hb1])⟩
  have heq_right : WordEquiv (z₁ ++ u ++ z₃ ++ u.reverse) (interleavingRetWord (h + 1) ν) := by
    have hbl := wordEquiv_interleavingRetWord_of_blocks (xs := xs ++ [u]) (h := h + 1) (ν := ν)
      (by simp [xs])
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hxs_len x hx
        · exact hu_len)
      (by simpa [List.flatMap_append, hxs_flat] using hnd_right)
    simpa [List.flatMap_append, hxs_flat, hxs_rev, List.append_assoc] using hbl
  have heq_left : WordEquiv (u ++ z₁ ++ u.reverse ++ z₃) (interleavingRetWord (h + 1) ν) := by
    have hbl := wordEquiv_interleavingRetWord_of_blocks (xs := u :: xs) (h := h + 1) (ν := ν)
      (by simp [xs])
      (fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hu_len
        · exact hxs_len x hx)
      (by simpa [List.flatMap_cons, hxs_flat] using hnd_left)
    simpa [List.flatMap_cons, hxs_flat, hxs_rev, List.append_assoc] using hbl
  exact ⟨heq_right, wordEquiv_trans heq_left (wordEquiv_symm heq_right)⟩

/-- Half-split and block-extension API for `Nes(h, ν)`: if `z₁, z₃` are SOWs with
`z₁ ++ z₃ ~ Nes(h, ν)` (`h, ν ≥ 1`), then `|z₁| = |z₃| = hν`, and for any SOW `u` of length `ν`
disjoint from `z₁ ++ z₃`, we have `z₁ ++ u ++ u ++ z₃ ~ Nes(h + 1, ν)` and
`u ++ z₁ ++ z₃ ++ u ~ z₁ ++ u ++ u ++ z₃`. -/
theorem nestedRepWord_half_split {z₁ z₃ : List ℕ} {h ν : ℕ}
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃)
    (heq : WordEquiv (z₁ ++ z₃) (nestedRepWord h ν)) :
    z₁.length = h * ν ∧ z₃.length = h * ν ∧
    ∀ u : List ℕ, IsSOW u → u.length = ν → (∀ a ∈ u, a ∉ z₁ ++ z₃) →
      WordEquiv (z₁ ++ u ++ u ++ z₃) (nestedRepWord (h + 1) ν) ∧
      WordEquiv (u ++ z₁ ++ z₃ ++ u) (z₁ ++ u ++ u ++ z₃) := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  have hlen_sum : z₁.length + z₃.length = 2 * (h * ν) := by
    have := congrArg List.length hf
    simp only [List.length_map, List.length_append, nestedRepWord_length] at this
    exact this
  have hmem_nes : ∀ a ∈ nestedRepWord h ν, a < h * ν := by
    intro a ha
    rw [nestedRepWord_def, List.mem_append, flatMap_range'_eq_range, List.mem_range] at ha
    rcases ha with hlt | hmem
    · exact hlt
    · have hpos : 0 < ((List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν)).count a :=
        List.count_pos_iff.mpr hmem
      rw [count_reverse_flatMap_range'] at hpos
      exact List.mem_range.mp (List.count_pos_iff.mp hpos)
  have hz1_le : z₁.length ≤ h * ν := by
    have hnd : (z₁.map f).Nodup := (List.nodup_map_iff f.injective).mpr (isSOW_iff.mp hs1).2
    have hlt : ∀ a ∈ z₁.map f, a < h * ν := fun a ha =>
      hmem_nes a (by rw [← hf, List.map_append]; exact List.mem_append_left _ ha)
    simpa using nodup_length_le_range hnd hlt
  have hz3_le : z₃.length ≤ h * ν := by
    have hnd : (z₃.map f).Nodup := (List.nodup_map_iff f.injective).mpr (isSOW_iff.mp hs3).2
    have hlt : ∀ a ∈ z₃.map f, a < h * ν := fun a ha =>
      hmem_nes a (by rw [← hf, List.map_append]; exact List.mem_append_right _ ha)
    simpa using nodup_length_le_range hnd hlt
  have hz1_len : z₁.length = h * ν := by omega
  have hz3_len : z₃.length = h * ν := by omega
  refine ⟨hz1_len, hz3_len, ?_⟩
  rw [List.map_append, nestedRepWord_def] at hf
  have hleft_len : (z₁.map f).length =
      ((List.range h).flatMap (fun i => List.range' (i * ν) ν)).length := by
    rw [List.length_map, hz1_len, flatMap_range'_eq_range, List.length_range]
  have hf1 : z₁.map f = (List.range h).flatMap (fun i => List.range' (i * ν) ν) :=
    List.append_inj_left hf hleft_len
  have hf3 : z₃.map f = (List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν) :=
    List.append_inj_right hf hleft_len
  let xs : List (List ℕ) := (List.range h).map (fun i => (List.range' (i * ν) ν).map f.symm)
  have hxs_flat : xs.flatMap id = z₁ := by
    have h := congrArg (List.map f.symm) hf1
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at h
    rw [h]
    simp [xs, List.flatMap_map, List.map_flatMap]
  have hxs_rev : xs.reverse.flatMap id = z₃ := by
    have h := congrArg (List.map f.symm) hf3
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at h
    rw [h]
    simp only [xs, ← List.map_reverse, List.flatMap_map, List.map_flatMap, id_eq]
  have hxs_len : ∀ x ∈ xs, x.length = ν := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    simp
  intro u hu hu_len hu_disj
  have hnd_right : (z₁ ++ u).Nodup :=
    List.nodup_append.mpr ⟨(isSOW_iff.mp hs1).2, (isSOW_iff.mp hu).2,
      fun a ha1 b hb heq => hu_disj b hb (by simp [← heq, ha1])⟩
  have hnd_left : (u ++ z₁).Nodup :=
    List.nodup_append.mpr ⟨(isSOW_iff.mp hu).2, (isSOW_iff.mp hs1).2,
      fun a ha b hb1 heq => hu_disj a ha (by simp [heq, hb1])⟩
  have heq_right : WordEquiv (z₁ ++ u ++ u ++ z₃) (nestedRepWord (h + 1) ν) := by
    have hbl := wordEquiv_nestedRepWord_of_blocks (xs := xs ++ [u]) (h := h + 1) (ν := ν)
      (by simp [xs])
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hxs_len x hx
        · exact hu_len)
      (by simpa [List.flatMap_append, hxs_flat] using hnd_right)
    simpa [List.flatMap_append, List.reverse_append, hxs_flat, hxs_rev, List.append_assoc] using hbl
  have heq_left : WordEquiv (u ++ z₁ ++ z₃ ++ u) (nestedRepWord (h + 1) ν) := by
    have hbl := wordEquiv_nestedRepWord_of_blocks (xs := u :: xs) (h := h + 1) (ν := ν)
      (by simp [xs])
      (fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hu_len
        · exact hxs_len x hx)
      (by simpa [List.flatMap_cons, hxs_flat] using hnd_left)
    simpa [List.flatMap_cons, List.reverse_cons, List.flatMap_append, hxs_flat, hxs_rev,
      List.append_assoc] using hbl
  exact ⟨heq_right, wordEquiv_trans heq_left (wordEquiv_symm heq_right)⟩

/-! ### Section 2: Core Shift-Reversal Lemma and Proposition `prop_caseA` -/

/-- Core block-divisibility lemma shared by Propositions `prop_caseA` (2) and `prop_caseB` (2):
if `(u ++ z₁).map f = z₁ ++ u` and `(u^R ++ z₃).map f = z₃ ++ u^R` with `|z₁| = |z₃| > 0` and
`u` disjoint from `z₃`, then `|u|` divides `|z₁|`, `h = |z₁| / |u| ≥ 1`, and `z₁, z₃` decompose
into `h` consecutive `f`-iterate blocks of `u` and `u^R` respectively. -/
private lemma shift_equiv_rev_blocks {α : Type*} {u z₁ z₃ : List α} {f : Equiv.Perm α}
    (hu : u ≠ []) (hz₁ : z₁ ≠ []) (hlen : z₁.length = z₃.length)
    (hdisj : ∀ a ∈ u, a ∉ z₃)
    (h1 : (u ++ z₁).map f = z₁ ++ u)
    (h2 : (u.reverse ++ z₃).map f = z₃ ++ u.reverse) :
    u.length ∣ z₁.length ∧ 1 ≤ z₁.length / u.length ∧
    z₁ = (List.range' 1 (z₁.length / u.length)).flatMap (fun i => u.map (f^[i])) ∧
    z₃ = (List.range' 1 (z₁.length / u.length)).flatMap (fun i => (u.map (f^[i])).reverse) := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hz1_pos : 0 < z₁.length := List.length_pos_of_ne_nil hz₁
  have hz3_ne : z₃ ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen; exact hz₁ (List.eq_nil_of_length_eq_zero hlen)
  have hur_ne : u.reverse ≠ [] := by simpa using hu
  have hle_len : u.length ≤ z₁.length := by
    rcases lem_short hu hz3_ne hlen h1 (Or.inl h2) with hle | ⟨c, hcu, hcz3⟩
    · exact hle
    · exact absurd hcz3 (hdisj c hcu)
  obtain ⟨v₁, v₂, hu_split, hv1_ne, hv1_len, hz1_eq, hu_eq⟩ := lem_L_S hu hz₁ h1
  set h := (z₁.length + u.length - 1) / u.length
  have hh_pos : 1 ≤ h := Nat.div_pos (by omega) hu_pos
  obtain ⟨s₁, s₂, hur_split, hs1_ne, hs1_len, hz3_eq, _⟩ := lem_L_S hur_ne hz3_ne h2
  have hh_eq : (z₃.length + u.reverse.length - 1) / u.reverse.length = h := by
    simp [h, hlen]
  rw [hh_eq] at hs1_len hz3_eq
  have hv2_nil : v₂ = [] := by
    by_contra hv2_ne
    have hv2_pos : 0 < v₂.length := List.length_pos_of_ne_nil hv2_ne
    let c : α := u.reverse[0]'(by simp; omega)
    have hc_v2 : c ∈ v₂ := by
      have hur : u.reverse = v₂.reverse ++ v₁.reverse := by
        rw [hu_split, List.reverse_append]
      have h0 : 0 < v₂.reverse.length := by simpa using hv2_pos
      have hc_eq : c = v₂.reverse[0]'h0 := by
        have hget := congrArg (fun l => l[0]?) hur
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_append_left h0, List.getElem?_eq_getElem h0] at hget
        exact Option.some.inj hget
      exact List.mem_reverse.mp (hc_eq ▸ List.getElem_mem h0)
    have hfhc_u : f^[h] c ∈ u := by
      rw [hu_eq]
      exact List.mem_append_left _ (List.mem_map_of_mem hc_v2)
    have hprefix : u.reverse ++ (List.range' 1 (h - 1)).flatMap (fun i => u.reverse.map (f^[i])) =
        (List.range h).flatMap (fun i => u.reverse.map (f^[i])) := by
      have hr : List.range h = 0 :: List.range' 1 (h - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        rw [hk, List.range_eq_range', List.range'_succ]
        simp
      rw [hr, List.flatMap_cons]
      simp
    have hsplit_lhs : u.reverse ++ z₃ =
        (List.range (h - 1)).flatMap (fun i => u.reverse.map (f^[i])) ++
          (u.reverse.map (f^[h - 1]) ++ s₁.map (f^[h])) := by
      have hr : List.range h = List.range (h - 1) ++ [h - 1] := by
        obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, List.range_succ]
      calc u.reverse ++ z₃
          = (u.reverse ++ (List.range' 1 (h - 1)).flatMap (fun i => u.reverse.map (f^[i]))) ++
              s₁.map (f^[h]) := by rw [hz3_eq, List.append_assoc]
        _ = (List.range h).flatMap (fun i => u.reverse.map (f^[i])) ++ s₁.map (f^[h]) := by
              rw [hprefix]
        _ = ((List.range (h - 1)).flatMap (fun i => u.reverse.map (f^[i])) ++
              u.reverse.map (f^[h - 1])) ++ s₁.map (f^[h]) := by
              rw [hr, List.flatMap_append, List.flatMap_singleton]
        _ = _ := by rw [List.append_assoc]
    have hP_len : ((List.range (h - 1)).flatMap (fun i => u.reverse.map (f^[i]))).length =
        (h - 1) * u.length := by
      rw [length_flatMap_const (List.range (h - 1)) _ u.length (fun _ _ => by simp),
        List.length_range]
    have hlhs_get : (u.reverse ++ z₃)[(h - 1) * u.length]? = some (f^[h - 1] c) := by
      rw [hsplit_lhs, List.getElem?_append_right (by omega), hP_len, Nat.sub_self,
        List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]
      rfl
    have hz3_gt : (h - 1) * u.length < z₃.length := by
      have hs1_pos : 0 < s₁.length := List.length_pos_of_ne_nil hs1_ne
      have hz3_len_eq : z₃.length = (h - 1) * u.length + s₁.length := by
        rw [hz3_eq, List.length_append,
          length_flatMap_const (List.range' 1 (h - 1)) _ u.length (fun _ _ => by simp),
          List.length_range', List.length_map]
      omega
    have hget := congrArg (fun l => l[(h - 1) * u.length]?) h2
    rw [List.getElem?_map, hlhs_get, Option.map_some, List.getElem?_append_left hz3_gt] at hget
    have hiter : f (f^[h - 1] c) = f^[h] c := by
      obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, Function.iterate_succ_apply']
    rw [hiter] at hget
    exact hdisj (f^[h] c) hfhc_u (List.mem_of_getElem? hget.symm)
  have hv1_eq : v₁ = u := by simpa [hv2_nil] using hu_split.symm
  have hs1_eq : s₁ = u.reverse := by
    have hlen_s1 : s₁.length = u.reverse.length := by
      rw [hs1_len, ← hlen, List.length_reverse, ← hv1_len, hv1_eq]
    have hs2_nil : s₂ = [] := by
      have := congrArg List.length hur_split
      rw [List.length_append, hlen_s1] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simpa [hs2_nil] using hur_split.symm
  have hz1_mul : z₁.length = h * u.length := by
    rw [hz1_eq, hv1_eq, List.length_append,
      length_flatMap_const (List.range' 1 (h - 1)) _ u.length (fun _ _ => by simp),
      List.length_range', List.length_map]
    obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  have hdvd : u.length ∣ z₁.length := ⟨h, by rw [hz1_mul, Nat.mul_comm]⟩
  have hdiv : z₁.length / u.length = h := by
    rw [hz1_mul, Nat.mul_div_cancel _ hu_pos]
  have hrange1 : List.range' 1 h = List.range' 1 (h - 1) ++ [h] := by
    obtain ⟨k, hk⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, List.range'_concat]
    simp [Nat.add_comm]
  refine ⟨hdvd, by omega, ?_, ?_⟩
  · rw [hdiv, hrange1, List.flatMap_append, List.flatMap_singleton]
    rw [hv1_eq] at hz1_eq
    exact hz1_eq
  · rw [hdiv, hrange1, List.flatMap_append, List.flatMap_singleton]
    rw [hz3_eq, hs1_eq]
    simp only [List.map_reverse]

/-- Proposition `prop_caseA` (`Submission.tex:285-293`):
if `I₁` and `I₂` are interleaving insertions into a DOW `w` yielding equivalent words, then
`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` with `z₁, z₃` SOWs of equal length `k₂ - k₁ = ℓ₂ - ℓ₁` such that:
1. If `I₁, I₂ ∈ Rep`, then `z₁ = z₃` and `z₁ ++ z₁` is a repeat word in `w`.
2. If `I₁, I₂ ∈ Ret`, then `ν ∣ |z₁|`, `h = |z₁| / ν ≥ 1`, and `z₁ ++ z₃ ~ Int(h, ν)`. -/
theorem prop_caseA {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hint : I₁.Interleaving I₂)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₂.k - I₁.k ∧
      z₂.length = I₁.l - I₂.k ∧
      z₃.length = I₂.l - I₁.l ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      IsSOW z₁ ∧ IsSOW z₃ ∧ z₁.length = z₃.length ∧
      (I₁.kind = .rep → I₂.kind = .rep → z₁ = z₃ ∧ IsRepeatWordIn z₁ w) ∧
      (I₁.kind = .ret → I₂.kind = .ret →
        I₁.len ∣ z₁.length ∧ 1 ≤ z₁.length / I₁.len ∧
        WordEquiv (z₁ ++ z₃) (interleavingRetWord (z₁.length / I₁.len) I₁.len)) := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
      _, _, _, hfuz1, hfuz3, hsow1, hsow3, hlen13⟩ :=
    interleaving_five_split hw h₁ h₂ hint hf
  set u := freshSOW w I₁.len
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_ne : u ≠ [] := (isSOW_iff.mp (freshSOW_isSOW w hν)).1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hz1_ne : z₁ ≠ [] := (isSOW_iff.mp hsow1).1
  have hdisj3 : ∀ a ∈ u, a ∉ z₃ := fun a ha h3 =>
    freshSOW_disjoint w I₁.len ha (by rw [hw_eq]; simp [h3])
  refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hsow1, hsow3, hlen13, ?_, ?_⟩
  · intro hk1 hk2
    rw [hk1, hk2, applySecond_rep] at hfuz3
    have hz13 : z₁ = z₃ := (shift_equiv_unique hu_ne hfuz1 hfuz3 hlen13).1
    refine ⟨hz13, isRepeatWordIn_iff.mpr ⟨hsow1, z₀, z₂, z₄, ?_⟩⟩
    rw [hw_eq, hz13]
  · intro hk1 hk2
    rw [hk1, hk2, applySecond_ret] at hfuz3
    obtain ⟨hdvd, hh_pos, hz1_bl, hz3_bl⟩ :=
      shift_equiv_rev_blocks hu_ne hz1_ne hlen13 hdisj3 hfuz1 hfuz3
    rw [hu_len] at hdvd hh_pos hz1_bl hz3_bl
    refine ⟨hdvd, hh_pos, ?_⟩
    set h := z₁.length / I₁.len
    let xs : List (List ℕ) := (List.range' 1 h).map (fun i => u.map (f^[i]))
    have hxs_flat : xs.flatMap id = z₁ := by
      rw [hz1_bl]; simp [xs, List.flatMap_map]
    have hxs_rev : xs.flatMap List.reverse = z₃ := by
      rw [hz3_bl]; simp [xs, List.flatMap_map]
    have hxs_len : ∀ x ∈ xs, x.length = I₁.len := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      simp [hu_len]
    rw [← hxs_flat, ← hxs_rev]
    exact wordEquiv_interleavingRetWord_of_blocks (by simp [xs]) hxs_len
      (hxs_flat.symm ▸ (isSOW_iff.mp hsow1).2)

/-- Example `ex_a` (`Submission.tex:322-331`):
1. For `w = 12345677612345` with interleaving `Rep` insertions `ρ(2, 1, 10)` and `ρ(2, 6, 15)`,
   we have `w ⋆ ρ(2, 1, 10) ~ w ⋆ ρ(2, 6, 15)` with `z₁ = z₃ = 12345`.
2. For `w' = 123456652143` with interleaving `Ret` insertions `τ(2, 1, 9)` and `τ(2, 5, 13)`,
   we have `w' ⋆ τ(2, 1, 9) ~ w' ⋆ τ(2, 5, 13)` with `z₁ z₃ = 12342143 ~ Int(2, 2)`. -/
theorem example_ex_a :
    let w := [0, 1, 2, 3, 4, 5, 6, 6, 5, 0, 1, 2, 3, 4]
    let w' := [0, 1, 2, 3, 4, 5, 5, 4, 1, 0, 3, 2]
    WordEquiv (insertWord w (Insertion.rho 2 1 10)) (insertWord w (Insertion.rho 2 6 15)) ∧
    IsRepeatWordIn [0, 1, 2, 3, 4] w ∧
    WordEquiv (insertWord w' (Insertion.tau 2 1 9)) (insertWord w' (Insertion.tau 2 5 13)) ∧
    WordEquiv ([0, 1, 2, 3] ++ [1, 0, 3, 2]) (interleavingRetWord 2 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfs : freshStart [0, 1, 2, 3, 4, 5, 6, 6, 5, 0, 1, 2, 3, 4] = 7 :=
      freshStart_eq_of_mem_le (k := 6) (by decide) (by decide)
    have h1 : insertWord [0, 1, 2, 3, 4, 5, 6, 6, 5, 0, 1, 2, 3, 4] (Insertion.rho 2 1 10) =
        [7, 8, 0, 1, 2, 3, 4, 5, 6, 6, 5, 7, 8, 0, 1, 2, 3, 4] := by
      rw [insertWord_split, insertion_rho_def, freshSOW_def, hfs]
      simp only [applySecond_rep]; decide
    have h2 : insertWord [0, 1, 2, 3, 4, 5, 6, 6, 5, 0, 1, 2, 3, 4] (Insertion.rho 2 6 15) =
        [0, 1, 2, 3, 4, 7, 8, 5, 6, 6, 5, 0, 1, 2, 3, 4, 7, 8] := by
      rw [insertWord_split, insertion_rho_def, freshSOW_def, hfs]
      simp only [applySecond_rep]; decide
    rw [h1, h2]
    let g : ℕ → ℕ
      | 7 => 0 | 8 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 8 | n => n
    exact wordEquiv_of_map_inj g (by decide) (by decide)
  · rw [isRepeatWordIn_iff]
    exact ⟨isSOW_iff.mpr ⟨by simp, by decide⟩, [], [5, 6, 6, 5], [], rfl⟩
  · have hfs : freshStart [0, 1, 2, 3, 4, 5, 5, 4, 1, 0, 3, 2] = 6 :=
      freshStart_eq_of_mem_le (k := 5) (by decide) (by decide)
    have h1 : insertWord [0, 1, 2, 3, 4, 5, 5, 4, 1, 0, 3, 2] (Insertion.tau 2 1 9) =
        [6, 7, 0, 1, 2, 3, 4, 5, 5, 4, 7, 6, 1, 0, 3, 2] := by
      rw [insertWord_split, insertion_tau_def, freshSOW_def, hfs]
      simp only [applySecond_ret]; decide
    have h2 : insertWord [0, 1, 2, 3, 4, 5, 5, 4, 1, 0, 3, 2] (Insertion.tau 2 5 13) =
        [0, 1, 2, 3, 6, 7, 4, 5, 5, 4, 1, 0, 3, 2, 7, 6] := by
      rw [insertWord_split, insertion_tau_def, freshSOW_def, hfs]
      simp only [applySecond_ret]; decide
    rw [h1, h2]
    let g : ℕ → ℕ
      | 6 => 0 | 7 => 1 | 0 => 2 | 1 => 3 | 2 => 6 | 3 => 7 | n => n
    exact wordEquiv_of_map_inj g (by decide) (by decide)
  · have h : [0, 1, 2, 3] ++ [1, 0, 3, 2] = interleavingRetWord 2 2 := by
      rw [interleavingRetWord_def]; decide
    rw [h]; exact wordEquiv_refl _

/-! ### Section 3: Proposition `prop_caseB` and Example `ex_b` -/

/-- Proposition `prop_caseB` (`Submission.tex:337-345`):
if `I₁` and `I₂` are nested insertions into a DOW `w` yielding equivalent words, then
`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` with `z₁, z₃` SOWs of equal length `k₂ - k₁ = ℓ₁ - ℓ₂` such that:
1. If `I₁, I₂ ∈ Ret`, then `z₃ = z₁^R` and `z₁ ++ z₁^R` is a return word in `w`.
2. If `I₁, I₂ ∈ Rep`, then `ν ∣ |z₁|`, `h = |z₁| / ν ≥ 1`, and `z₁ ++ z₃ ~ Nes(h, ν)`. -/
theorem prop_caseB {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hnest : I₁.Nested I₂)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₂.k - I₁.k ∧
      z₂.length = I₂.l - I₂.k ∧
      z₃.length = I₁.l - I₂.l ∧
      z₄.length = w.length - (I₁.l - 1) ∧
      IsSOW z₁ ∧ IsSOW z₃ ∧ z₁.length = z₃.length ∧
      (I₁.kind = .ret → I₂.kind = .ret → z₃ = z₁.reverse ∧ IsReturnWordIn z₁ w) ∧
      (I₁.kind = .rep → I₂.kind = .rep →
        I₁.len ∣ z₁.length ∧ 1 ≤ z₁.length / I₁.len ∧
        WordEquiv (z₁ ++ z₃) (nestedRepWord (z₁.length / I₁.len) I₁.len)) := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
      _, _, _, hfuz1, hfz3u, hsow1, hsow3, hlen13⟩ :=
    nested_five_split hw h₁ h₂ hnest hf
  set u := freshSOW w I₁.len
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_ne : u ≠ [] := (isSOW_iff.mp (freshSOW_isSOW w hν)).1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hz1_ne : z₁ ≠ [] := (isSOW_iff.mp hsow1).1
  have hfz3r : ((I₁.kind.applySecond u).reverse ++ z₃.reverse).map f =
      z₃.reverse ++ (I₂.kind.applySecond u).reverse := by
    have h := congrArg List.reverse hfz3u
    simpa [List.map_reverse] using h
  have hdisj3r : ∀ a ∈ u, a ∉ z₃.reverse := fun a ha h3 =>
    freshSOW_disjoint w I₁.len ha (by rw [hw_eq]; simp [List.mem_reverse.mp h3])
  refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hsow1, hsow3, hlen13, ?_, ?_⟩
  · intro hk1 hk2
    rw [hk1, hk2, applySecond_ret, List.reverse_reverse] at hfz3r
    have hz13r : z₁ = z₃.reverse :=
      (shift_equiv_unique hu_ne hfuz1 hfz3r (by simpa using hlen13)).1
    have hz3_eq : z₃ = z₁.reverse := by rw [hz13r, List.reverse_reverse]
    refine ⟨hz3_eq, isReturnWordIn_iff.mpr ⟨hsow1, z₀, z₂, z₄, ?_⟩⟩
    rw [hw_eq, hz3_eq]
  · intro hk1 hk2
    rw [hk1, hk2, applySecond_rep] at hfz3r
    obtain ⟨hdvd, hh_pos, hz1_bl, hz3r_bl⟩ :=
      shift_equiv_rev_blocks hu_ne hz1_ne (by simpa using hlen13) hdisj3r hfuz1 hfz3r
    rw [hu_len] at hdvd hh_pos hz1_bl hz3r_bl
    refine ⟨hdvd, hh_pos, ?_⟩
    set h := z₁.length / I₁.len
    let xs : List (List ℕ) := (List.range' 1 h).map (fun i => u.map (f^[i]))
    have hxs_flat : xs.flatMap id = z₁ := by
      rw [hz1_bl]; simp [xs, List.flatMap_map]
    have hxs_rev : xs.reverse.flatMap id = z₃ := by
      have hz3_eq : z₃ = z₃.reverse.reverse := (List.reverse_reverse z₃).symm
      rw [hz3_eq, hz3r_bl, List.reverse_flatMap]
      simp only [xs, ← List.map_reverse, List.flatMap_map, Function.comp_def, id_eq,
        List.reverse_reverse]
    have hxs_len : ∀ x ∈ xs, x.length = I₁.len := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      simp [hu_len]
    rw [← hxs_flat, ← hxs_rev]
    exact wordEquiv_nestedRepWord_of_blocks (by simp [xs]) hxs_len
      (hxs_flat.symm ▸ (isSOW_iff.mp hsow1).2)

/-- Example `ex_b` (`Submission.tex:375-385`):
1. For `w = 123456653412` with nested `Rep` insertions `ρ(2, 1, 13)` and `ρ(2, 5, 9)`,
   we have `w ⋆ ρ(2, 1, 13) ~ w ⋆ ρ(2, 5, 9)` with `z₁ z₃ = 12343412 ~ Nes(2, 2)`.
2. For `w' = 12345677654321` with nested `Ret` insertions `τ(2, 1, 15)` and `τ(2, 6, 10)`,
   we have `w' ⋆ τ(2, 1, 15) ~ w' ⋆ τ(2, 6, 10)` with `z₁ = 12345` and `z₃ = z₁^R`. -/
theorem example_ex_b :
    let w := [0, 1, 2, 3, 4, 5, 5, 4, 2, 3, 0, 1]
    let w' := [0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0]
    WordEquiv (insertWord w (Insertion.rho 2 1 13)) (insertWord w (Insertion.rho 2 5 9)) ∧
    WordEquiv ([0, 1, 2, 3] ++ [2, 3, 0, 1]) (nestedRepWord 2 2) ∧
    WordEquiv (insertWord w' (Insertion.tau 2 1 15)) (insertWord w' (Insertion.tau 2 6 10)) ∧
    IsReturnWordIn [0, 1, 2, 3, 4] w' := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfs : freshStart [0, 1, 2, 3, 4, 5, 5, 4, 2, 3, 0, 1] = 6 :=
      freshStart_eq_of_mem_le (k := 5) (by decide) (by decide)
    have h1 : insertWord [0, 1, 2, 3, 4, 5, 5, 4, 2, 3, 0, 1] (Insertion.rho 2 1 13) =
        [6, 7, 0, 1, 2, 3, 4, 5, 5, 4, 2, 3, 0, 1, 6, 7] := by
      rw [insertWord_split, insertion_rho_def, freshSOW_def, hfs]
      simp only [applySecond_rep]; decide
    have h2 : insertWord [0, 1, 2, 3, 4, 5, 5, 4, 2, 3, 0, 1] (Insertion.rho 2 5 9) =
        [0, 1, 2, 3, 6, 7, 4, 5, 5, 4, 6, 7, 2, 3, 0, 1] := by
      rw [insertWord_split, insertion_rho_def, freshSOW_def, hfs]
      simp only [applySecond_rep]; decide
    rw [h1, h2]
    let g : ℕ → ℕ
      | 6 => 0 | 7 => 1 | 0 => 2 | 1 => 3 | 2 => 6 | 3 => 7 | n => n
    exact wordEquiv_of_map_inj g (by decide) (by decide)
  · have h : [0, 1, 2, 3] ++ [2, 3, 0, 1] = nestedRepWord 2 2 := by
      rw [nestedRepWord_def]; decide
    rw [h]; exact wordEquiv_refl _
  · have hfs : freshStart [0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0] = 7 :=
      freshStart_eq_of_mem_le (k := 6) (by decide) (by decide)
    have h1 : insertWord [0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0] (Insertion.tau 2 1 15) =
        [7, 8, 0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0, 8, 7] := by
      rw [insertWord_split, insertion_tau_def, freshSOW_def, hfs]
      simp only [applySecond_ret]; decide
    have h2 : insertWord [0, 1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0] (Insertion.tau 2 6 10) =
        [0, 1, 2, 3, 4, 7, 8, 5, 6, 6, 5, 8, 7, 4, 3, 2, 1, 0] := by
      rw [insertWord_split, insertion_tau_def, freshSOW_def, hfs]
      simp only [applySecond_ret]; decide
    rw [h1, h2]
    let g : ℕ → ℕ
      | 7 => 0 | 8 => 1 | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 8 | n => n
    exact wordEquiv_of_map_inj g (by decide) (by decide)
  · rw [isReturnWordIn_iff]
    exact ⟨isSOW_iff.mpr ⟨by simp, by decide⟩, [], [5, 6, 6, 5], [], rfl⟩

/-! ### Section 4: Proposition `prop_AB-conv` (`Submission.tex:387-415`) -/

/-- Proposition `prop_AB-conv`, case (1) (`Submission.tex:392, 408, 421, 429`):
for `t = repeatWordStd m` (`m ≥ 1`), the distinct interleaving `Rep` insertions
`ρ(ν, 1, m + 1)` and `ρ(ν, m + 1, 2m + 1)` yield equivalent words. -/
theorem prop_AB_conv_repeat {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 ≤ m) :
    let t := repeatWordStd m
    let I₁ := Insertion.rho ν 1 (m + 1)
    let I₂ := Insertion.rho ν (m + 1) (2 * m + 1)
    I₁.ValidFor t ∧ I₂.ValidFor t ∧ I₁ ≠ I₂ ∧
    I₁.Interleaving I₂ ∧
    WordEquiv (insertWord t I₁) (insertWord t I₂) := by
  dsimp only
  set t := repeatWordStd m
  set I₁ := Insertion.rho ν 1 (m + 1)
  set I₂ := Insertion.rho ν (m + 1) (2 * m + 1)
  have ht_len : t.length = 2 * m := repeatWordStd_length m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp [I₁, ht_len]; omega
  · rw [insertion_validFor_iff]; simp [I₂, ht_len]; omega
  · intro h; have := congrArg Insertion.k h; simp [I₁, I₂] at this; omega
  · rw [insertion_interleaving_iff]; simp [I₁, I₂]; omega
  · set u := freshSOW t ν
    have ht_split1 : t = [] ++ List.range m ++ List.range m := by
      simp [t, repeatWordStd_def]
    have ht_split2 : t = List.range m ++ List.range m ++ [] := by
      simp [t, repeatWordStd_def]
    have h1 : insertWord t I₁ = (u ++ List.range m) ++ (u ++ List.range m) := by
      rw [insertWord_eq_of_split ht_split1 (by simp [I₁]) (by simp [I₁]) (by simp [I₁])
        (by simp [I₁])]
      simp [I₁, u, List.append_assoc]
    have h2 : insertWord t I₂ = (List.range m ++ u) ++ (List.range m ++ u) := by
      rw [insertWord_eq_of_split ht_split2 (by simp [I₂]) (by simp [I₂])
        (by simp [I₂]; omega) (by simp [I₂]; omega)]
      simp [I₂, u, List.append_assoc]
    have hdisj : ∀ a ∈ u, a ∉ List.range m := fun a ha hrm =>
      freshSOW_disjoint t ν ha (by rw [ht_split1]; simp [hrm])
    have hnd1 : (u ++ List.range m).Nodup :=
      List.nodup_append.mpr ⟨freshSOW_nodup t ν, List.nodup_range,
        fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    have hnd2 : (List.range m ++ u).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_range, freshSOW_nodup t ν,
        fun a ha b hb heq => hdisj b hb (heq ▸ ha)⟩
    obtain ⟨f, hf⟩ := wordEquiv_iff.mp (nodup_wordEquiv_of_length_eq hnd1 hnd2 (by simp; omega))
    rw [h1, h2]
    exact wordEquiv_iff.mpr ⟨f, by rw [List.map_append, hf]⟩

/-- Proposition `prop_AB-conv`, case (2) (`Submission.tex:395, 409, 421, 430`):
for `t = Int(h, ν)` (`h, ν ≥ 1`), the distinct interleaving `Ret` insertions
`τ(ν, 1, hν + 1)` and `τ(ν, hν + 1, 2hν + 1)` yield equivalent words. -/
theorem prop_AB_conv_interleaving {ν h : ℕ} (hν : 1 ≤ ν) (hh : 1 ≤ h) :
    let t := interleavingRetWord h ν
    let I₁ := Insertion.tau ν 1 (h * ν + 1)
    let I₂ := Insertion.tau ν (h * ν + 1) (2 * (h * ν) + 1)
    I₁.ValidFor t ∧ I₂.ValidFor t ∧ I₁ ≠ I₂ ∧
    I₁.Interleaving I₂ ∧
    WordEquiv (insertWord t I₁) (insertWord t I₂) := by
  dsimp only
  set t := interleavingRetWord h ν
  set I₁ := Insertion.tau ν 1 (h * ν + 1)
  set I₂ := Insertion.tau ν (h * ν + 1) (2 * (h * ν) + 1)
  have ht_len : t.length = 2 * (h * ν) := interleavingRetWord_length h ν
  have hmul_pos : 1 ≤ h * ν := Nat.mul_pos hh hν
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp [I₁, ht_len]; omega
  · rw [insertion_validFor_iff]; simp [I₂, ht_len]; omega
  · intro h; have := congrArg Insertion.k h; simp [I₁, I₂] at this; omega
  · rw [insertion_interleaving_iff]; simp [I₁, I₂]; omega
  · set u := freshSOW t ν
    set z₁ := (List.range h).flatMap (fun i => List.range' (i * ν) ν)
    set z₃ := (List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)
    have hz1_len : z₁.length = h * ν := by
      simp [z₁, flatMap_range'_eq_range]
    have hz3_len : z₃.length = h * ν := by
      rw [length_flatMap_const (List.range h) _ ν (fun _ _ => by simp), List.length_range]
    have ht_eq : t = z₁ ++ z₃ := interleavingRetWord_def h ν
    have h1 : insertWord t I₁ = u ++ z₁ ++ u.reverse ++ z₃ := by
      have hsp : t = [] ++ z₁ ++ z₃ := by simp [ht_eq]
      rw [insertWord_eq_of_split hsp (by simp [I₁]) (by simp [I₁]) (by simp [I₁, hz1_len])
        (by simp [I₁])]
      simp [I₁, u, List.append_assoc]
    have h2 : insertWord t I₂ = z₁ ++ u ++ z₃ ++ u.reverse := by
      have hsp : t = z₁ ++ z₃ ++ [] := by simp [ht_eq]
      rw [insertWord_eq_of_split hsp (by simp [I₂]) (by simp [I₂, hz1_len])
        (by simp [I₂, hz1_len, hz3_len]; omega) (by simp [I₂]; omega)]
      simp [I₂, u, List.append_assoc]
    have hs1 : IsSOW z₁ := by
      rw [isSOW_iff]
      refine ⟨fun hnil => by have := congrArg List.length hnil; simp [hz1_len] at this; omega, ?_⟩
      simpa [z₁, flatMap_range'_eq_range] using List.nodup_range
    have hs3 : IsSOW z₃ := by
      rw [isSOW_iff]
      refine ⟨fun hnil => by have := congrArg List.length hnil; simp [hz3_len] at this; omega, ?_⟩
      rw [List.nodup_iff_count_le_one]
      intro a
      rw [count_flatMap_range'_rev]
      exact List.nodup_iff_count_le_one.mp List.nodup_range a
    have hsplit := (interleavingRetWord_half_split hs1 hs3
      (by rw [← ht_eq]; exact wordEquiv_refl t)).2.2 u (freshSOW_isSOW t hν)
      (freshSOW_length t ν) (fun a ha => ht_eq ▸ freshSOW_disjoint t ν ha)
    rw [h1, h2]
    exact hsplit.2

/-- Proposition `prop_AB-conv`, case (3) (`Submission.tex:393, 408, 422, 431`):
for `t = Nes(h, ν)` (`h, ν ≥ 1`), the distinct nested `Rep` insertions
`ρ(ν, 1, 2hν + 1)` and `ρ(ν, hν + 1, hν + 1)` yield equivalent words. -/
theorem prop_AB_conv_nested {ν h : ℕ} (hν : 1 ≤ ν) (hh : 1 ≤ h) :
    let t := nestedRepWord h ν
    let I₁ := Insertion.rho ν 1 (2 * (h * ν) + 1)
    let I₂ := Insertion.rho ν (h * ν + 1) (h * ν + 1)
    I₁.ValidFor t ∧ I₂.ValidFor t ∧ I₁ ≠ I₂ ∧
    I₁.Nested I₂ ∧
    WordEquiv (insertWord t I₁) (insertWord t I₂) := by
  dsimp only
  set t := nestedRepWord h ν
  set I₁ := Insertion.rho ν 1 (2 * (h * ν) + 1)
  set I₂ := Insertion.rho ν (h * ν + 1) (h * ν + 1)
  have ht_len : t.length = 2 * (h * ν) := nestedRepWord_length h ν
  have hmul_pos : 1 ≤ h * ν := Nat.mul_pos hh hν
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp [I₁, ht_len]; omega
  · rw [insertion_validFor_iff]; simp [I₂, ht_len]; omega
  · intro h; have := congrArg Insertion.k h; simp [I₁, I₂] at this; omega
  · rw [insertion_nested_iff]; simp [I₁, I₂]; omega
  · set u := freshSOW t ν
    set z₁ := (List.range h).flatMap (fun i => List.range' (i * ν) ν)
    set z₃ := (List.range h).reverse.flatMap (fun i => List.range' (i * ν) ν)
    have hz1_len : z₁.length = h * ν := by
      simp [z₁, flatMap_range'_eq_range]
    have hz3_len : z₃.length = h * ν := by
      rw [length_flatMap_const (List.range h).reverse _ ν (fun _ _ => by simp),
        List.length_reverse, List.length_range]
    have ht_eq : t = z₁ ++ z₃ := nestedRepWord_def h ν
    have h1 : insertWord t I₁ = u ++ z₁ ++ z₃ ++ u := by
      have hsp : t = [] ++ (z₁ ++ z₃) ++ [] := by simp [ht_eq]
      rw [insertWord_eq_of_split hsp (by simp [I₁]) (by simp [I₁])
        (by simp [I₁, hz1_len, hz3_len]; omega) (by simp [I₁])]
      simp [I₁, u, List.append_assoc]
    have h2 : insertWord t I₂ = z₁ ++ u ++ u ++ z₃ := by
      have hsp : t = z₁ ++ [] ++ z₃ := by simp [ht_eq]
      rw [insertWord_eq_of_split hsp (by simp [I₂]) (by simp [I₂, hz1_len])
        (by simp [I₂, hz1_len]) (by simp [I₂])]
      simp [I₂, u, List.append_assoc]
    have hs1 : IsSOW z₁ := by
      rw [isSOW_iff]
      refine ⟨fun hnil => by have := congrArg List.length hnil; simp [hz1_len] at this; omega, ?_⟩
      simpa [z₁, flatMap_range'_eq_range] using List.nodup_range
    have hs3 : IsSOW z₃ := by
      rw [isSOW_iff]
      refine ⟨fun hnil => by have := congrArg List.length hnil; simp [hz3_len] at this; omega, ?_⟩
      rw [List.nodup_iff_count_le_one]
      intro a
      rw [count_reverse_flatMap_range']
      exact List.nodup_iff_count_le_one.mp List.nodup_range a
    have hsplit := (nestedRepWord_half_split hs1 hs3
      (by rw [← ht_eq]; exact wordEquiv_refl t)).2.2 u (freshSOW_isSOW t hν)
      (freshSOW_length t ν) (fun a ha => ht_eq ▸ freshSOW_disjoint t ν ha)
    rw [h1, h2]
    exact hsplit.2

/-- Proposition `prop_AB-conv`, case (4) (`Submission.tex:396, 409, 422, 432`):
for `t = returnWordStd m` (`m ≥ 1`), the distinct nested `Ret` insertions
`τ(ν, 1, 2m + 1)` and `τ(ν, m + 1, m + 1)` yield equivalent words. -/
theorem prop_AB_conv_return {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 ≤ m) :
    let t := returnWordStd m
    let I₁ := Insertion.tau ν 1 (2 * m + 1)
    let I₂ := Insertion.tau ν (m + 1) (m + 1)
    I₁.ValidFor t ∧ I₂.ValidFor t ∧ I₁ ≠ I₂ ∧
    I₁.Nested I₂ ∧
    WordEquiv (insertWord t I₁) (insertWord t I₂) := by
  dsimp only
  set t := returnWordStd m
  set I₁ := Insertion.tau ν 1 (2 * m + 1)
  set I₂ := Insertion.tau ν (m + 1) (m + 1)
  have ht_len : t.length = 2 * m := returnWordStd_length m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp [I₁, ht_len]; omega
  · rw [insertion_validFor_iff]; simp [I₂, ht_len]; omega
  · intro h; have := congrArg Insertion.k h; simp [I₁, I₂] at this; omega
  · rw [insertion_nested_iff]; simp [I₁, I₂]; omega
  · set u := freshSOW t ν
    have ht_split1 : t = [] ++ (List.range m ++ (List.range m).reverse) ++ [] := by
      simp [t, returnWordStd_def]
    have ht_split2 : t = List.range m ++ [] ++ (List.range m).reverse := by
      simp [t, returnWordStd_def]
    have h1 : insertWord t I₁ = (u ++ List.range m) ++ (u ++ List.range m).reverse := by
      rw [insertWord_eq_of_split ht_split1 (by simp [I₁]) (by simp [I₁])
        (by simp [I₁]; omega) (by simp [I₁])]
      simp [I₁, u, List.append_assoc]
    have h2 : insertWord t I₂ = (List.range m ++ u) ++ (List.range m ++ u).reverse := by
      rw [insertWord_eq_of_split ht_split2 (by simp [I₂]) (by simp [I₂])
        (by simp [I₂]) (by simp [I₂])]
      simp [I₂, u, List.append_assoc]
    have hdisj : ∀ a ∈ u, a ∉ List.range m := fun a ha hrm =>
      freshSOW_disjoint t ν ha (by rw [ht_split1]; simp [hrm])
    have hnd1 : (u ++ List.range m).Nodup :=
      List.nodup_append.mpr ⟨freshSOW_nodup t ν, List.nodup_range,
        fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    have hnd2 : (List.range m ++ u).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_range, freshSOW_nodup t ν,
        fun a ha b hb heq => hdisj b hb (heq ▸ ha)⟩
    obtain ⟨f, hf⟩ := wordEquiv_iff.mp (nodup_wordEquiv_of_length_eq hnd1 hnd2 (by simp; omega))
    rw [h1, h2]
    exact wordEquiv_iff.mpr ⟨f, by rw [List.map_append, List.map_reverse, hf]⟩

/-- Proposition `prop_AB-conv` (`Submission.tex:387-415`):
for every insertion length `ν ≥ 1` and parameter `m ≥ 1` (or `h ≥ 1`), each of the four canonical
families (`repeatWordStd m`, `Int(h, ν)`, `Nes(h, ν)`, `returnWordStd m`) admits two distinct
valid insertions of length `ν` producing equivalent words, with the exact kind and interleaving or
nested classification of the proposition's table. -/
theorem prop_AB_conv {ν : ℕ} (hν : 1 ≤ ν) :
    (∀ m : ℕ, 1 ≤ m →
      ∃ I₁ I₂ : Insertion, I₁.ValidFor (repeatWordStd m) ∧ I₂.ValidFor (repeatWordStd m) ∧
        I₁ ≠ I₂ ∧ I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧
        I₁.Interleaving I₂ ∧
        WordEquiv (insertWord (repeatWordStd m) I₁) (insertWord (repeatWordStd m) I₂)) ∧
    (∀ h : ℕ, 1 ≤ h →
      ∃ I₁ I₂ : Insertion,
        I₁.ValidFor (interleavingRetWord h ν) ∧ I₂.ValidFor (interleavingRetWord h ν) ∧
        I₁ ≠ I₂ ∧ I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧
        I₁.Interleaving I₂ ∧
        WordEquiv (insertWord (interleavingRetWord h ν) I₁)
          (insertWord (interleavingRetWord h ν) I₂)) ∧
    (∀ h : ℕ, 1 ≤ h →
      ∃ I₁ I₂ : Insertion,
        I₁.ValidFor (nestedRepWord h ν) ∧ I₂.ValidFor (nestedRepWord h ν) ∧
        I₁ ≠ I₂ ∧ I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧
        I₁.Nested I₂ ∧
        WordEquiv (insertWord (nestedRepWord h ν) I₁)
          (insertWord (nestedRepWord h ν) I₂)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ I₁ I₂ : Insertion, I₁.ValidFor (returnWordStd m) ∧ I₂.ValidFor (returnWordStd m) ∧
        I₁ ≠ I₂ ∧ I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧
        I₁.Nested I₂ ∧
        WordEquiv (insertWord (returnWordStd m) I₁) (insertWord (returnWordStd m) I₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hv1, hv2, hne, hint, heq⟩ := prop_AB_conv_repeat hν hm
    exact ⟨Insertion.rho ν 1 (m + 1), Insertion.rho ν (m + 1) (2 * m + 1),
      hv1, hv2, hne, by simp, by simp, by simp, by simp, hint, heq⟩
  · intro h hh
    obtain ⟨hv1, hv2, hne, hint, heq⟩ := prop_AB_conv_interleaving hν hh
    exact ⟨Insertion.tau ν 1 (h * ν + 1), Insertion.tau ν (h * ν + 1) (2 * (h * ν) + 1),
      hv1, hv2, hne, by simp, by simp, by simp, by simp, hint, heq⟩
  · intro h hh
    obtain ⟨hv1, hv2, hne, hnest, heq⟩ := prop_AB_conv_nested hν hh
    exact ⟨Insertion.rho ν 1 (2 * (h * ν) + 1), Insertion.rho ν (h * ν + 1) (h * ν + 1),
      hv1, hv2, hne, by simp, by simp, by simp, by simp, hnest, heq⟩
  · intro m hm
    obtain ⟨hv1, hv2, hne, hnest, heq⟩ := prop_AB_conv_return hν hm
    exact ⟨Insertion.tau ν 1 (2 * m + 1), Insertion.tau ν (m + 1) (m + 1),
      hv1, hv2, hne, by simp, by simp, by simp, by simp, hnest, heq⟩

end

end Papers.arxiv_1811_11739
