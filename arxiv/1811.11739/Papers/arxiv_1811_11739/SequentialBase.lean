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
# Section 3.2 (Base): Tangled-Cord API, Lemma `lem_z3`, and Lemma `lem_caseC1`

Base module for Section 3.2 of Cruz, Ferrari, Jonoska, Nabergall, and Saito,
*Insertions Yielding Equivalent Double Occurrence Words* (`arXiv:1811.11739`), proved under
standard Lean axioms:

- Structural API for tangled cords `T_ρ(ν, m, j)` and `T_τ(ν, m, j)` (`Submission.tex:471-509`):
  `isSOW_map_iter`, `length_eq_one_of_nodup_reverse_eq`, `tangledCord_length`, `tangledCord_isDOW`,
  `tangledCord_step_equiv`, `tangledCord_zero_m_equiv`, and `tangledCord_one_eq`.
- Shift-conjugacy prefix agreement and disjoint-suffix uniqueness helpers (`shift_prefix_eq`,
  `shift_eq_of_disjoint_suffix`).
- Lemma `lem_z3` (`Submission.tex:440-442`): `I₁.len ≤ I₂.k - I₁.l`.
- Lemma `lem_caseC1` (`Submission.tex:515-518`) and block decomposition `sequential_caseC1_blocks`.
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Tangled-Cord Structural Helpers -/

private lemma flatMap_range'_eq_range (h ν : ℕ) :
    (List.range h).flatMap (fun i => List.range' (i * ν) ν) = List.range (h * ν) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul]
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_append]
    simp

private lemma interleavingRetWord_length (h ν : ℕ) :
    (interleavingRetWord h ν).length = 2 * (h * ν) := by
  rw [interleavingRetWord_def, List.length_append, flatMap_range'_eq_range, List.length_range]
  have h2 : ((List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)).length = h * ν := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        List.length_reverse, List.length_range', Nat.succ_mul]
  rw [h2]; omega

private lemma repeatWordStd_isDOW (m : ℕ) : IsDOW (repeatWordStd m) := by
  rw [isDOW_iff, repeatWordStd_def]
  intro a
  rw [List.count_append]
  by_cases ha : a < m
  · right
    have hc : (List.range m).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    omega
  · left
    have hc : (List.range m).count a = 0 :=
      List.count_eq_zero.mpr (by simpa [List.mem_range] using ha)
    omega

private lemma interleavingRetWord_isDOW (h ν : ℕ) : IsDOW (interleavingRetWord h ν) := by
  rw [isDOW_iff, interleavingRetWord_def]
  intro a
  rw [List.count_append]
  have hc_rev : ((List.range h).flatMap (fun i => (List.range' (i * ν) ν).reverse)).count a =
      ((List.range h).flatMap (fun i => List.range' (i * ν) ν)).count a := by
    induction h with
    | zero => simp
    | succ h ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append,
        List.count_reverse, ih]
  rw [hc_rev, flatMap_range'_eq_range]
  by_cases ha : a < h * ν
  · right
    have hc : (List.range (h * ν)).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    omega
  · left
    have hc : (List.range (h * ν)).count a = 0 :=
      List.count_eq_zero.mpr (by simpa [List.mem_range] using ha)
    omega

/-- Mapping a list by an iterate `f^[k]` of a permutation preserves the SOW property. -/
theorem isSOW_map_iter {α : Type*} (f : Equiv.Perm α) (k : ℕ) {u : List α} :
    IsSOW (u.map (f^[k])) ↔ IsSOW u := by
  simp [isSOW_iff, List.nodup_map_iff (f.injective.iterate k)]

/-- A nonempty duplicate-free word equal to its own reverse has length `1`. -/
theorem length_eq_one_of_nodup_reverse_eq {α : Type*} {u : List α}
    (hnd : u.Nodup) (hrev : u.reverse = u) (hne : u ≠ []) : u.length = 1 := by
  by_contra hne1
  have hlen2 : 2 ≤ u.length := by
    have := List.length_pos_of_ne_nil hne; omega
  have h0 : u[0]'(by omega) = u[u.length - 1]'(by omega) := by
    have := congrArg (fun l => l[0]?) hrev
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq, List.getElem_reverse] at this
    simpa using this.symm
  have := (List.Nodup.getElem_inj_iff hnd).mp h0
  omega

/-- Length of the `σ`-tangled cord `T_σ(ν, m, j)` (`Submission.tex:471-479`). -/
theorem tangledCord_length {σ : InsertionKind} {ν m j : ℕ}
    (hν : 1 ≤ ν) (hdvd : σ = .ret → ν ∣ m) :
    (tangledCord σ ν m j).length = 2 * m + 2 * j * ν := by
  induction j with
  | zero =>
    cases σ with
    | rep => simp [tangledCord_zero_rep, repeatWordStd_def]; omega
    | ret =>
      rw [tangledCord_zero_ret, interleavingRetWord_length, Nat.div_mul_cancel (hdvd rfl)]
      omega
  | succ j ih =>
    rw [tangledCord_succ]
    have hval : (⟨σ, ν, (tangledCord σ ν m j).length - m + 1,
        (tangledCord σ ν m j).length + 1⟩ : Insertion).ValidFor (tangledCord σ ν m j) := by
      rw [insertion_validFor_iff]
      dsimp only
      refine ⟨hν, by omega, by omega, by omega⟩
    rw [insertWord_length hval, ih]
    dsimp only
    have hmul : 2 * (j + 1) * ν = 2 * j * ν + 2 * ν := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega

/-- Every `σ`-tangled cord `T_σ(ν, m, j)` is a double occurrence word (`Submission.tex:471-479`). -/
theorem tangledCord_isDOW {σ : InsertionKind} {ν m j : ℕ}
    (hν : 1 ≤ ν) (hdvd : σ = .ret → ν ∣ m) :
    IsDOW (tangledCord σ ν m j) := by
  induction j with
  | zero =>
    cases σ with
    | rep => rw [tangledCord_zero_rep]; exact repeatWordStd_isDOW m
    | ret => rw [tangledCord_zero_ret]; exact interleavingRetWord_isDOW (m / ν) ν
  | succ j ih =>
    rw [tangledCord_succ]
    have hlen := tangledCord_length (σ := σ) (ν := ν) (m := m) (j := j) hν hdvd
    have hval : (⟨σ, ν, (tangledCord σ ν m j).length - m + 1,
        (tangledCord σ ν m j).length + 1⟩ : Insertion).ValidFor (tangledCord σ ν m j) := by
      rw [insertion_validFor_iff]
      dsimp only
      refine ⟨hν, by omega, by omega, by omega⟩
    exact insertWord_isDOW ih hval

/-- Inductive step equivalence for tangled cords (`Submission.tex:471-481`): if `A ++ B` is
equivalent to `T_σ(ν, m, j)` with `|B| = m` and `y` is a fresh SOW of length `ν`, then
`A ++ y ++ B ++ σ(y)` is equivalent to `T_σ(ν, m, j + 1)`. -/
theorem tangledCord_step_equiv {σ : InsertionKind} {ν m j : ℕ} {A B y : List ℕ}
    (hν : 1 ≤ ν) (hdvd : σ = .ret → ν ∣ m)
    (heq : WordEquiv (A ++ B) (tangledCord σ ν m j))
    (hB : B.length = m) (hy_sow : IsSOW y) (hy_len : y.length = ν)
    (hdisj : ∀ a ∈ y, a ∉ A ++ B) :
    WordEquiv (A ++ y ++ B ++ σ.applySecond y) (tangledCord σ ν m (j + 1)) := by
  set prev := tangledCord σ ν m j
  have hplen : prev.length = 2 * m + 2 * j * ν := tangledCord_length hν hdvd
  have hABlen : (A ++ B).length = prev.length := wordEquiv_length heq
  have hAlen : A.length = prev.length - m := by
    simp only [List.length_append, hB] at hABlen; omega
  let I : Insertion := ⟨σ, ν, prev.length - m + 1, prev.length + 1⟩
  have hval : I.ValidFor (A ++ B) := by
    rw [insertion_validFor_iff]
    dsimp only [I]
    refine ⟨hν, by omega, by omega, by omega⟩
  have hfresh := insertWord_equiv_of_fresh (w := A ++ B) (z₁ := A) (z₂ := B) (z₃ := []) (u := y)
    (I := I) (by simp) hval (by change prev.length - m + 1 - 1 = A.length; omega)
    (by change prev.length + 1 - 1 = (A ++ B).length; omega)
    (isSOW_iff.mp hy_sow).2 hy_len hdisj
  have hcongr := insertWord_congr_equiv hval heq
  rw [tangledCord_succ]
  exact wordEquiv_trans (wordEquiv_symm (by simpa [I] using hfresh)) hcongr

/-- Characterization of `T_σ(ν, 0, j)` (`Submission.tex:502-509`): any concatenation of `j`
pairwise-disjoint blocks `y ++ σ(y)` of SOWs of length `ν` is equivalent to `T_σ(ν, 0, j)`. -/
theorem tangledCord_zero_m_equiv {σ : InsertionKind} {ν : ℕ} {ys : List (List ℕ)}
    (hν : 1 ≤ ν)
    (hsow : ∀ y ∈ ys, IsSOW y ∧ y.length = ν)
    (hdisj : ys.Pairwise (fun y₁ y₂ => ∀ a ∈ y₁, a ∉ y₂)) :
    WordEquiv (ys.flatMap (fun y => y ++ σ.applySecond y))
      (tangledCord σ ν 0 ys.length) := by
  induction ys using List.reverseRecOn with
  | nil =>
    cases σ with
    | rep =>
      simp only [List.flatMap_nil, List.length_nil, tangledCord_zero_rep, repeatWordStd_def,
        List.range_zero, List.append_nil]
      exact wordEquiv_refl []
    | ret =>
      simp only [List.flatMap_nil, List.length_nil, tangledCord_zero_ret, Nat.zero_div,
        interleavingRetWord_def, List.range_zero, List.flatMap_nil, List.append_nil]
      exact wordEquiv_refl []
  | append_singleton l y ih =>
    have hl_sow : ∀ x ∈ l, IsSOW x ∧ x.length = ν := fun x hx => hsow x (by simp [hx])
    have hy_pair : IsSOW y ∧ y.length = ν := hsow y (by simp)
    have hpw := List.pairwise_append.mp hdisj
    have hih := ih hl_sow hpw.1
    have hdisj_y : ∀ a ∈ y, a ∉ l.flatMap (fun x => x ++ σ.applySecond x) ++ [] := by
      intro a hay hmem
      simp only [List.append_nil, List.mem_flatMap, List.mem_append, applySecond_mem] at hmem
      rcases hmem with ⟨x, hxl, hax | hax⟩
      · exact hpw.2.2 x hxl y (by simp) a hax hay
      · exact hpw.2.2 x hxl y (by simp) a hax hay
    have hstep := tangledCord_step_equiv (σ := σ) (ν := ν) (m := 0) (j := l.length)
      (A := l.flatMap (fun x => x ++ σ.applySecond x)) (B := []) (y := y)
      hν (fun _ => Nat.dvd_zero ν) (by simpa using hih) rfl hy_pair.1 hy_pair.2 hdisj_y
    simpa [List.flatMap_append, List.append_assoc] using hstep

/-- Remark (`Submission.tex:500-501`): for `ν = 1`, `ρ`- and `τ`-tangled cords coincide. -/
theorem tangledCord_one_eq (m j : ℕ) :
    tangledCord .rep 1 m j = tangledCord .ret 1 m j := by
  induction j with
  | zero =>
    rw [tangledCord_zero_rep, tangledCord_zero_ret, Nat.div_one, repeatWordStd_def,
      interleavingRetWord_def]
    have h1 : (List.range m).flatMap (fun i => List.range' (i * 1) 1) = List.range m := by
      have := flatMap_range'_eq_range m 1
      rw [Nat.mul_one] at this
      exact this
    have h2 : (List.range m).flatMap (fun i => (List.range' (i * 1) 1).reverse) = List.range m := by
      have hcongr : (List.range m).flatMap (fun i => (List.range' (i * 1) 1).reverse) =
          (List.range m).flatMap (fun i => List.range' (i * 1) 1) := by
        apply List.flatMap_congr
        intro i _
        simp [List.range'_succ]
      rw [hcongr, h1]
    rw [h1, h2]
  | succ j ih =>
    rw [tangledCord_succ, tangledCord_succ, ih]
    rw [insertWord_split, insertWord_split]
    have hrev : (freshSOW (tangledCord .ret 1 m j) 1).reverse =
        freshSOW (tangledCord .ret 1 m j) 1 := by
      rw [freshSOW_def, List.range'_succ, List.range'_zero]; rfl
    simp [applySecond_rep, applySecond_ret, hrev]

/-! ### Shift-Conjugacy Prefix Agreement and Suffix Uniqueness -/

/-- Prefix agreement for shift conjugacy: if `r ≠ []`, `(r ++ x₁).map f = x₁ ++ y₁`, and
`(r ++ x₂).map f = x₂ ++ y₂`, then `x₁` and `x₂` agree on their first `min |x₁| |x₂|` symbols. -/
theorem shift_prefix_eq {α : Type*} {r x₁ x₂ y₁ y₂ : List α} {f : Equiv.Perm α}
    (hr : r ≠ []) (h₁ : (r ++ x₁).map f = x₁ ++ y₁) (h₂ : (r ++ x₂).map f = x₂ ++ y₂) :
    x₁.take (min x₁.length x₂.length) = x₂.take (min x₁.length x₂.length) := by
  have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hr
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have h1 : i < x₁.length := by simp at hi1; omega
  have h2 : i < x₂.length := by simp at hi2; omega
  rw [List.getElem_take, List.getElem_take]
  suffices h : ∀ (k : ℕ) (hk1 : k < x₁.length) (hk2 : k < x₂.length), x₁[k]'hk1 = x₂[k]'hk2 from
    h i h1 h2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hk2
    have hget : ∀ (x y : List α) (h : (r ++ x).map f = x ++ y) (hk : k < x.length),
        x[k]'hk = f ((r ++ x)[k]'(by simp; omega)) := by
      intro x y h hk
      have := congrArg (fun l => l[k]?) h
      have hk_rx : k < (r ++ x).length := by simp; omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hk_rx,
        List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at this
      exact (Option.some.inj this).symm
    rw [hget x₁ y₁ h₁ hk1, hget x₂ y₂ h₂ hk2]
    congr 1
    by_cases hkr : k < r.length
    · rw [List.getElem_append_left hkr, List.getElem_append_left hkr]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      exact ih (k - r.length) (by omega) (by omega) (by omega)

/-- Disjoint-suffix uniqueness for shift conjugacy: if `r, y₁, y₂ ≠ []`,
`(r ++ x₁).map f = x₁ ++ y₁`, `(r ++ x₂).map f = x₂ ++ y₂`, `y₁` is disjoint from `x₂`, and `y₂`
is disjoint from `x₁`, then `x₁ = x₂` and `y₁ = y₂`. -/
theorem shift_eq_of_disjoint_suffix {α : Type*} {r x₁ x₂ y₁ y₂ : List α} {f : Equiv.Perm α}
    (hr : r ≠ []) (hy₁ : y₁ ≠ []) (hy₂ : y₂ ≠ [])
    (h₁ : (r ++ x₁).map f = x₁ ++ y₁) (h₂ : (r ++ x₂).map f = x₂ ++ y₂)
    (hd₁ : ∀ a ∈ y₁, a ∉ x₂) (hd₂ : ∀ a ∈ y₂, a ∉ x₁) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hr
  have hy1_pos : 0 < y₁.length := List.length_pos_of_ne_nil hy₁
  have hy2_pos : 0 < y₂.length := List.length_pos_of_ne_nil hy₂
  set m := min x₁.length x₂.length
  have hpref : x₁.take m = x₂.take m := shift_prefix_eq hr h₁ h₂
  have htake_eq : (x₁ ++ y₁).take (r.length + m) = (x₂ ++ y₂).take (r.length + m) := by
    have hr1 : (r ++ x₁).take (r.length + m) = r ++ x₁.take m := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp
    have hr2 : (r ++ x₂).take (r.length + m) = r ++ x₂.take m := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp
    rw [← h₁, ← h₂, ← List.map_take, ← List.map_take, hr1, hr2, hpref]
  have hm_eq : (x₁ ++ y₁)[m]? = (x₂ ++ y₂)[m]? := by
    have := congrArg (fun l => l[m]?) htake_eq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at this
    exact this
  have hlen : x₁.length = x₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm : m = x₁.length := Nat.min_eq_left (by omega)
      rw [hm, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_eq_getElem hy1_pos, List.getElem?_append_left hlt,
        List.getElem?_eq_getElem hlt] at hm_eq
      exact hd₁ _ (List.getElem_mem hy1_pos) (Option.some.inj hm_eq ▸ List.getElem_mem hlt)
    · have hm : m = x₂.length := Nat.min_eq_right (by omega)
      rw [hm, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
        List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_eq_getElem hy2_pos] at hm_eq
      exact hd₂ _ (List.getElem_mem hy2_pos) ((Option.some.inj hm_eq).symm ▸ List.getElem_mem hgt)
  exact shift_equiv_unique hr h₁ h₂ hlen

/-! ### Lemma `lem_z3` (`Submission.tex:440-442`) -/

/-- Lemma `lem_z3` (`Submission.tex:440-442`): for any two valid sequential equivalent insertions
`I₁` and `I₂` into a DOW `w`, the gap `k₂ - ℓ₁` between them is at least the inserted SOW length
`I₁.len`. -/
theorem lem_z3 {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.len ≤ I₂.k - I₁.l := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, _, _, hz2_len, _, _, _, _, hfmid, _⟩ :=
    sequential_five_split hw h₁ h₂ hseq hf
  set u := freshSOW w I₁.len
  set u₁' := I₁.kind.applySecond u
  set u₂' := I₂.kind.applySecond u
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hl1k2 : I₁.l < I₂.k := (insertion_sequential_iff.mp hseq).2.1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu1_len : u₁'.length = I₁.len := by simp [u₁', hu_len]
  have hu_nodup : u.Nodup := freshSOW_nodup w I₁.len
  have hz2_pos : 0 < z₂.length := by omega
  have hdisj : ∀ a ∈ u, a ∉ z₁ ++ z₂ := by
    intro a ha hmem
    apply freshSOW_disjoint w I₁.len ha
    rw [hw_eq]
    simp only [List.mem_append] at hmem ⊢
    tauto
  by_contra hlt
  have hz2_lt : z₂.length < u.length := by omega
  set L := u ++ z₁ ++ u₁' ++ z₂ ++ z₃
  set R := z₁ ++ z₂ ++ u ++ z₃ ++ u₂'
  have hidx_get : ∀ i : ℕ, L[i]?.map f = R[i]? := by
    intro i
    have := congrArg (fun l => l[i]?) hfmid
    simpa [List.getElem?_map] using this
  let idx := u.length + z₁.length
  have ha_mem_u1 : u₁'[0]'(by omega) ∈ u₁' := List.getElem_mem (by omega)
  have ha_mem_u : u₁'[0]'(by omega) ∈ u := (applySecond_mem _ _ _).mp ha_mem_u1
  set a := u₁'[0]'(by omega)
  have hL_idx : L[idx]? = some a := by
    have hrw : L = ((u ++ z₁) ++ u₁') ++ (z₂ ++ z₃) := by simp [L, List.append_assoc]
    rw [hrw, List.getElem?_append_left (by simp [hu1_len, idx]; omega),
      List.getElem?_append_right (by simp [idx])]
    have hsub : idx - (u ++ z₁).length = 0 := by simp [idx]
    rw [hsub, List.getElem?_eq_getElem (by omega)]
  have hR_idx : R[idx]? = some (u[u.length - z₂.length]'(by omega)) := by
    have hrw : R = ((z₁ ++ z₂) ++ u) ++ (z₃ ++ u₂') := by simp [R, List.append_assoc]
    rw [hrw, List.getElem?_append_left (by simp [idx]; omega),
      List.getElem?_append_right (by simp [idx]; omega)]
    have hsub : idx - (z₁ ++ z₂).length = u.length - z₂.length := by simp [idx]; omega
    rw [hsub, List.getElem?_eq_getElem (by omega)]
  have hfa : f a = u[u.length - z₂.length]'(by omega) := by
    have h := hidx_get idx
    rw [hL_idx, hR_idx] at h
    exact Option.some.inj h
  obtain ⟨j, hj, huj⟩ := List.getElem_of_mem ha_mem_u
  have hL_j : L[j]? = some a := by
    have hrw : L = u ++ (z₁ ++ u₁' ++ z₂ ++ z₃) := by simp [L, List.append_assoc]
    rw [hrw, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, huj]
  have hR_j : R[j]? = some (u[u.length - z₂.length]'(by omega)) := by
    have h := hidx_get j
    rw [hL_j] at h
    simpa [hfa] using h.symm
  by_cases hj12 : j < (z₁ ++ z₂).length
  · have hRj' : R[j]? = some ((z₁ ++ z₂)[j]'hj12) := by
      have hrw : R = (z₁ ++ z₂) ++ (u ++ z₃ ++ u₂') := by simp [R, List.append_assoc]
      rw [hrw, List.getElem?_append_left hj12, List.getElem?_eq_getElem hj12]
    have heq_el : (z₁ ++ z₂)[j]'hj12 = u[u.length - z₂.length]'(by omega) :=
      Option.some.inj (hRj'.symm.trans hR_j)
    exact hdisj _ (List.getElem_mem _) (heq_el ▸ List.getElem_mem hj12)
  · have hj_ge : z₁.length + z₂.length ≤ j := by simp only [List.length_append] at hj12; omega
    have hRj' : R[j]? = some (u[j - (z₁.length + z₂.length)]'(by omega)) := by
      have hrw : R = ((z₁ ++ z₂) ++ u) ++ (z₃ ++ u₂') := by simp [R, List.append_assoc]
      rw [hrw, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      have hsub : j - (z₁ ++ z₂).length = j - (z₁.length + z₂.length) := by simp
      rw [hsub, List.getElem?_eq_getElem (by omega)]
    have heq_el : u[j - (z₁.length + z₂.length)]'(by omega) =
        u[u.length - z₂.length]'(by omega) :=
      Option.some.inj (hRj'.symm.trans hR_j)
    have hidx_eq := (List.Nodup.getElem_inj_iff hu_nodup).mp heq_el
    omega

/-! ### Lemma `lem_caseC1` (`Submission.tex:515-518`) -/

/-- Block decomposition for sequential insertions with `k₁ = ℓ₁` (`Submission.tex:515-542`),
stated for arbitrary insertion kinds `I₁.kind` and `I₂.kind`. -/
theorem sequential_caseC1_blocks {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hk1l1 : I₁.k = I₁.l)
    (hf : (insertWord w I₁).map f = insertWord w I₂) :
    let u := freshSOW w I₁.len
    I₂.k = I₂.l ∧
    ∃ p : ℕ, 1 ≤ p ∧ I₂.k - I₁.l = 2 * p * I₁.len ∧
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧ z₁ = [] ∧
        z₂.length = I₂.k - I₁.l ∧ z₃ = [] ∧
        z₄.length = w.length - (I₂.l - 1) ∧
        IsDOW z₂ ∧
        z₂ = (List.range' 1 p).flatMap (fun i =>
          u.map (f^[i]) ++ (I₁.kind.applySecond u).map (f^[i])) ∧
        u.map (f^[p + 1]) = u ∧
        (I₁.kind.applySecond u).map (f^[p + 1]) = I₂.kind.applySecond u := by
  have heq : WordEquiv (insertWord w I₁) (insertWord w I₂) := wordEquiv_iff.mpr ⟨f, hf⟩
  have hz2_ge : I₁.len ≤ I₂.k - I₁.l := lem_z3 hw h₁ h₂ hseq heq
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, _, _, hfmid, hdow_mid⟩ :=
    sequential_five_split hw h₁ h₂ hseq hf
  have hz1_nil : z₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hz1_nil
  set u := freshSOW w I₁.len
  set u₁' := I₁.kind.applySecond u
  set u₂' := I₂.kind.applySecond u
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu1_len : u₁'.length = I₁.len := by simp [u₁', hu_len]
  have hu2_len : u₂'.length = I₁.len := by simp [u₂', hu_len]
  have hu_nodup : u.Nodup := freshSOW_nodup w I₁.len
  have hdisj : ∀ a ∈ u, a ∉ z₂ ++ z₃ := by
    intro a ha hmem
    apply freshSOW_disjoint w I₁.len ha
    rw [hw_eq]
    simp only [List.mem_append] at hmem ⊢
    tauto
  set s := u ++ u₁'
  set T := (u ++ z₃ ++ u₂').take (2 * I₁.len)
  have hs_len : s.length = 2 * I₁.len := by simp [s, hu_len, hu1_len]; omega
  have hs_ne : s ≠ [] := by intro h; simp [h] at hs_len; omega
  have hz2_ne : z₂ ≠ [] := by intro h; simp [h] at hz2; omega
  have hT_len : T.length = 2 * I₁.len := by
    simp [T, hu_len, hu2_len]; omega
  have hshift : (s ++ z₂).map f = z₂ ++ T := by
    have hmid' : (s ++ z₂ ++ z₃).map f = z₂ ++ (u ++ z₃ ++ u₂') := by
      simpa [s, List.append_assoc] using hfmid
    have h1 : (s ++ z₂).map f ++ z₃.map f =
        (z₂ ++ T) ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len) := by
      have htd : u ++ z₃ ++ u₂' = T ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len) :=
        (List.take_append_drop (2 * I₁.len) (u ++ z₃ ++ u₂')).symm
      calc (s ++ z₂).map f ++ z₃.map f
          = (s ++ z₂ ++ z₃).map f := (List.map_append).symm
        _ = z₂ ++ (u ++ z₃ ++ u₂') := hmid'
        _ = z₂ ++ (T ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len)) := congrArg (z₂ ++ ·) htd
        _ = (z₂ ++ T) ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len) := (List.append_assoc _ _ _).symm
    exact List.append_inj_left h1 (by simp [hs_len, hT_len]; omega)
  obtain ⟨s₁, s₂, hs_eq, hs1_ne, hs1_len, hz2_eq, hT_eq⟩ := lem_L_S hs_ne hz2_ne hshift
  set p := (z₂.length + s.length - 1) / s.length
  have hp_pos : 1 ≤ p := by
    have : s.length ≤ z₂.length + s.length - 1 := by omega
    exact Nat.div_pos this (by omega)
  have hs1_le : s₁.length ≤ 2 * I₁.len := by
    have := congrArg List.length hs_eq; simp [hs_len] at this; omega
  have hs1_pos : 1 ≤ s₁.length := List.length_pos_of_ne_nil hs1_ne
  have hs2_len : s₂.length = 2 * I₁.len - s₁.length := by
    have := congrArg List.length hs_eq; simp [hs_len] at this; omega
  have hu_pref_T : T.take I₁.len = u := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [List.append_assoc, ← hu_len, List.take_left]
  have hnot_lt : ¬ s₁.length < I₁.len := by
    intro hlt
    have hs1_take : s₁ = u.take s₁.length := by
      have h1 := congrArg (List.take s₁.length) hs_eq
      rw [List.take_left] at h1
      have h2 : s.take s₁.length = u.take s₁.length :=
        List.take_append_of_le_length (by omega)
      exact h1.symm.trans h2
    have hs2_drop : s₂ = u.drop s₁.length ++ u₁' := by
      have h1 := congrArg (List.drop s₁.length) hs_eq
      rw [List.drop_left] at h1
      have h2 : s.drop s₁.length = u.drop s₁.length ++ u₁' :=
        List.drop_append_of_le_length (by omega)
      exact h1.symm.trans h2
    have hpref_s2 : (s₂.take I₁.len).map (f^[p]) = u := by
      have := congrArg (List.take I₁.len) hT_eq
      rw [hu_pref_T, List.take_append_of_le_length (by simp; omega), ← List.map_take] at this
      exact this.symm
    have hs2_take : s₂.take I₁.len = u.drop s₁.length ++ u₁'.take s₁.length := by
      rw [hs2_drop, List.take_append]
      have hlen_d : (u.drop s₁.length).length = I₁.len - s₁.length := by simp [hu_len]
      have hsub : I₁.len - (I₁.len - s₁.length) = s₁.length := by omega
      rw [hlen_d, List.take_of_length_le (by simp [hu_len]), hsub]
    cases hk : I₁.kind with
    | rep =>
      have hu1_eq : u₁' = u := by simp [u₁', hk]
      have hsub_z2 : ∀ x ∈ s₁.map (f^[p]), x ∈ z₂ := by
        intro x hx
        have hmem : x ∈ (List.range' 1 (p - 1)).flatMap (fun i => s.map (f^[i])) ++
            s₁.map (f^[p]) := List.mem_append_right _ hx
        exact hz2_eq.symm ▸ hmem
      have ha : s₁[0]'(by omega) ∈ s₁ := List.getElem_mem _
      have ha_z2 : (f^[p]) (s₁[0]'(by omega)) ∈ z₂ := hsub_z2 _ (List.mem_map_of_mem ha)
      have ha_u : (f^[p]) (s₁[0]'(by omega)) ∈ u := by
        have hmem_s2 : s₁[0]'(by omega) ∈ s₂.take I₁.len := by
          rw [hs2_take, hu1_eq, ← hs1_take]
          exact List.mem_append_right _ ha
        rw [← hpref_s2]
        exact List.mem_map_of_mem hmem_s2
      exact hdisj _ ha_u (List.mem_append_left _ ha_z2)
    | ret =>
      have hu1_eq : u₁' = u.reverse := by simp [u₁', hk]
      have hnd_s2 : (s₂.take I₁.len).Nodup := by
        have hnd_map : ((s₂.take I₁.len).map (f^[p])).Nodup := by
          rw [hpref_s2]; exact hu_nodup
        exact (List.nodup_map_iff (f.injective.iterate p)).mp hnd_map
      rw [hs2_take, hu1_eq] at hnd_s2
      have hlast_in_drop : u[u.length - 1]'(by omega) ∈ u.drop s₁.length := by
        have hlt' : u.length - 1 - s₁.length < (u.drop s₁.length).length := by simp; omega
        have heq_g : (u.drop s₁.length)[u.length - 1 - s₁.length]'hlt' =
            u[u.length - 1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        exact heq_g ▸ List.getElem_mem hlt'
      have hlast_in_rev : u[u.length - 1]'(by omega) ∈ u.reverse.take s₁.length := by
        have hlt' : 0 < (u.reverse.take s₁.length).length := by simp [hu_len]; omega
        have heq_g : (u.reverse.take s₁.length)[0]'hlt' = u[u.length - 1]'(by omega) := by
          rw [List.getElem_take, List.getElem_reverse]; simp
        exact heq_g ▸ List.getElem_mem hlt'
      exact (List.nodup_append.mp hnd_s2).2.2 _ hlast_in_drop _ hlast_in_rev rfl
  have hnot_mid : ¬ s₁.length < 2 * I₁.len := by
    intro hlt
    have hs1_ge : I₁.len ≤ s₁.length := Nat.le_of_not_lt hnot_lt
    have hu_sub_s1 : ∀ a ∈ u, a ∈ s₁ := by
      intro a ha
      have h1 : s.take I₁.len = s₁.take I₁.len := by
        rw [hs_eq, List.take_append_of_le_length (by omega)]
      have h2 : s.take I₁.len = u := by
        simp only [s]; rw [← hu_len, List.take_left]
      have h3 : s₁.take I₁.len = u := h1.symm.trans h2
      rw [← h3] at ha
      exact List.mem_of_mem_take ha
    have hs2_pos : 0 < s₂.length := by omega
    set b := s₂[0]'hs2_pos
    have hb_s2 : b ∈ s₂ := List.getElem_mem hs2_pos
    have hb_u : b ∈ u := by
      have hb_s : b ∈ s := hs_eq.symm ▸ List.mem_append_right _ hb_s2
      rcases List.mem_append.mp hb_s with hbu | hbu1
      · exact hbu
      · exact (applySecond_mem _ _ _).mp hbu1
    have hfb_z2 : (f^[p]) b ∈ z₂ := by
      have hmem : (f^[p]) b ∈
          (List.range' 1 (p - 1)).flatMap (fun i => s.map (f^[i])) ++ s₁.map (f^[p]) :=
        List.mem_append_right _ (List.mem_map_of_mem (hu_sub_s1 b hb_u))
      exact hz2_eq.symm ▸ hmem
    have hfb_u : (f^[p]) b ∈ u := by
      have hT0 : T[0]? = some ((f^[p]) b) := by
        rw [hT_eq, List.getElem?_append_left (by simp; omega), List.getElem?_map,
          List.getElem?_eq_getElem hs2_pos]
        rfl
      have hu0 : u[0]? = some ((f^[p]) b) := by
        rw [← hu_pref_T, List.getElem?_take_of_lt (by omega), hT0]
      exact List.mem_of_getElem? hu0
    exact hdisj _ hfb_u (List.mem_append_left _ hfb_z2)
  have hs1_full : s₁.length = 2 * I₁.len := by omega
  have hs2_nil : s₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hs1_eq : s₁ = s := by simpa [hs2_nil] using hs_eq.symm
  have hz2_eq_len : z₂.length = 2 * p * I₁.len := by
    have hmul : (p - 1) * (2 * I₁.len) + 2 * I₁.len = 2 * p * I₁.len := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [hk, Nat.succ_sub_one, Nat.mul_comm k (2 * I₁.len), ← Nat.mul_succ,
        Nat.mul_assoc, Nat.mul_comm I₁.len (k + 1), ← Nat.mul_assoc]
    have hle_z2 : (p - 1) * (2 * I₁.len) ≤ z₂.length := by
      have := congrArg List.length hz2_eq
      rw [List.length_append, List.length_map, hs1_full] at this
      have hfm : ((List.range' 1 (p - 1)).flatMap (fun i => s.map (f^[i]))).length =
          (p - 1) * (2 * I₁.len) := by
        have hgen : ∀ a n, ((List.range' a n).flatMap (fun i => s.map (f^[i]))).length =
            n * (2 * I₁.len) := by
          intro a n
          induction n generalizing a with
          | zero => simp
          | succ n ih =>
            rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map,
              hs_len, ih, Nat.add_comm, ← Nat.succ_mul]
        exact hgen 1 (p - 1)
      omega
    rw [hs_len] at hs1_len
    omega
  have hT_full : T = u.map (f^[p + 1]) ++ u₁'.map (f^[p + 1]) := by
    rw [hT_eq, hs2_nil, hs1_eq]; simp [s]
  have hu_iter : u.map (f^[p + 1]) = u := by
    have := congrArg (List.take I₁.len) hT_full
    rw [hu_pref_T, List.take_append_of_le_length (by simp [hu_len]),
      List.take_of_length_le (by simp [hu_len])] at this
    exact this.symm
  have hdrop_T : (z₃ ++ u₂').take I₁.len = u₁'.map (f^[p + 1]) := by
    have h1 : T.drop I₁.len = u₁'.map (f^[p + 1]) := by
      rw [hT_full, List.drop_append_of_le_length (by simp [hu_len]),
        List.drop_of_length_le (by simp [hu_len]), List.nil_append]
    have h2 : T.drop I₁.len = (z₃ ++ u₂').take I₁.len := by
      simp only [T]
      rw [List.drop_take, List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append]
      congr 1; omega
    rw [← h2, h1]
  have hz3_nil : z₃ = [] := by
    by_contra hne
    have hz3_pos : 0 < z₃.length := List.length_pos_of_ne_nil hne
    have ha_in_T : z₃[0]'hz3_pos ∈ (z₃ ++ u₂').take I₁.len := by
      have hlt' : 0 < ((z₃ ++ u₂').take I₁.len).length := by simp [hu2_len]; omega
      have hg : ((z₃ ++ u₂').take I₁.len)[0]'hlt' = z₃[0]'hz3_pos := by
        rw [List.getElem_take, List.getElem_append_left hz3_pos]
      exact hg ▸ List.getElem_mem hlt'
    rw [hdrop_T, List.mem_map] at ha_in_T
    rcases ha_in_T with ⟨b, hb, hfb⟩
    have hbu : b ∈ u := (applySecond_mem _ _ _).mp hb
    have hfb_u : (f^[p + 1]) b ∈ u := by
      rw [← hu_iter]; exact List.mem_map_of_mem hbu
    rw [hfb] at hfb_u
    exact hdisj _ hfb_u (List.mem_append_right _ (List.getElem_mem hz3_pos))
  subst hz3_nil
  have hu2_iter : u₁'.map (f^[p + 1]) = u₂' := by
    have htake : u₂'.take I₁.len = u₂' := List.take_of_length_le (by omega)
    rw [List.nil_append, htake] at hdrop_T
    exact hdrop_T.symm
  have hz2_blocks : z₂ = (List.range' 1 p).flatMap (fun i => u.map (f^[i]) ++ u₁'.map (f^[i])) := by
    rw [hz2_eq, hs1_eq]
    have hr : List.range' 1 p = List.range' 1 (p - 1) ++ [p] := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [hk, Nat.succ_sub_one, List.range'_concat]; simp [Nat.add_comm]
    rw [hr, List.flatMap_append, List.flatMap_singleton]
    simp [s, List.map_append]
  have hk2l2 : I₂.k = I₂.l := by
    have := (insertion_sequential_iff.mp hseq).2.2
    simp at hz3; omega
  refine ⟨hk2l2, p, hp_pos, by omega, z₀, [], z₂, [], z₄, hw_eq, hz0, rfl, hz2, rfl, hz4,
    by simpa using hdow_mid, hz2_blocks, hu_iter, hu2_iter⟩

/-- Lemma `lem_caseC1` (`Submission.tex:515-518`): if `I₁` and `I₂` are sequential equivalent
insertions with `k₁ = ℓ₁`, then `k₂ = ℓ₂`, `k₂ - ℓ₁ = 2pν` for some `p ≥ 1`, and when both
insertions have the same kind `σ`, `z₁ ++ z₂ ++ z₃ ~ T_σ(ν, 0, p)`. -/
theorem lem_caseC1 {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hk1l1 : I₁.k = I₁.l)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₂.k = I₂.l ∧
    ∃ p : ℕ, 1 ≤ p ∧ I₂.k - I₁.l = 2 * p * I₁.len ∧
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧ z₁ = [] ∧
        z₂.length = I₂.k - I₁.l ∧ z₃ = [] ∧
        z₄.length = w.length - (I₂.l - 1) ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .rep I₁.len 0 p)) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .ret I₁.len 0 p)) := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  obtain ⟨hk2l2, p, hp, hgap, z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
    hdow_z2, hz2_blocks, _, _⟩ := sequential_caseC1_blocks hw h₁ h₂ hseq hk1l1 hf
  set u := freshSOW w I₁.len
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_sow : IsSOW u := freshSOW_isSOW w hν
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have htc : ∀ σ : InsertionKind, I₁.kind = σ →
      WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord σ I₁.len 0 p) := by
    intro σ hkind
    subst hz1 hz3
    simp only [List.nil_append, List.append_nil]
    let ys := (List.range' 1 p).map (fun i => u.map (f^[i]))
    have hys_len : ys.length = p := by simp [ys]
    have hys_flat : ys.flatMap (fun y => y ++ σ.applySecond y) = z₂ := by
      rw [hz2_blocks, List.flatMap_map, hkind]
      apply List.flatMap_congr
      intro i _
      rw [applySecond_map]
    have hys_sow : ∀ y ∈ ys, IsSOW y ∧ y.length = I₁.len := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      exact ⟨(isSOW_map_iter f i).mpr hu_sow, by simp [hu_len]⟩
    have hys_disj : ys.Pairwise (fun y₁ y₂ => ∀ a ∈ y₁, a ∉ y₂) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij a ha1 ha2
      have hsplit : ys = ys.take i ++ [ys[i]'hi] ++ (ys.drop (i + 1)).take (j - (i + 1)) ++
          [ys[j]'hj] ++ ys.drop (j + 1) := by
        have h1 : ys = ys.take j ++ [ys[j]'hj] ++ ys.drop (j + 1) := by
          have := List.take_append_drop j ys
          rw [List.drop_eq_getElem_cons hj, ← List.singleton_append, ← List.append_assoc] at this
          exact this.symm
        have hi_lt : i < (ys.take j).length := by simp; omega
        have h2 : ys.take j = (ys.take j).take i ++ [(ys.take j)[i]'hi_lt] ++
            (ys.take j).drop (i + 1) := by
          have := List.take_append_drop i (ys.take j)
          rw [List.drop_eq_getElem_cons hi_lt, ← List.singleton_append, ← List.append_assoc] at this
          exact this.symm
        have ht1 : (ys.take j).take i = ys.take i := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have ht2 : (ys.take j)[i]'hi_lt = ys[i]'hi := List.getElem_take
        have ht3 : (ys.take j).drop (i + 1) = (ys.drop (i + 1)).take (j - (i + 1)) := by
          rw [List.drop_take]
        rw [ht1, ht2, ht3] at h2
        conv_lhs => rw [h1, h2]
      have hc1 : (ys[i]'hi).count a = 1 :=
        isSOW_count_eq_one (hys_sow _ (List.getElem_mem hi)).1 ha1
      have hc2 : (ys[j]'hj).count a = 1 :=
        isSOW_count_eq_one (hys_sow _ (List.getElem_mem hj)).1 ha2
      have hcz2 : z₂.count a = 2 := by
        apply (isDOW_iff_forall_mem.mp hdow_z2) a
        rw [← hys_flat, List.mem_flatMap]
        exact ⟨ys[i]'hi, List.getElem_mem hi, by simp [ha1]⟩
      have hge4 : 4 ≤ z₂.count a := by
        rw [← hys_flat]
        conv_rhs => rw [hsplit]
        simp only [List.flatMap_append, List.flatMap_singleton, List.count_append,
          applySecond_count, hc1, hc2]
        omega
      omega
    rw [← hys_flat, ← hys_len]
    exact tangledCord_zero_m_equiv hν hys_sow hys_disj
  refine ⟨hk2l2, p, hp, hgap, z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
    fun h1 _ => htc .rep h1, fun h1 _ => htc .ret h1⟩

end

end Papers.arxiv_1811_11739
