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

public import Papers.arxiv_1811_11739.Defs
public import Papers.arxiv_1811_11739.Background
public import Papers.arxiv_1811_11739.InterleavingNested
public import Papers.arxiv_1811_11739.TangledCords

/-!
# Converse Characterization and Closing Remark (§4)

Formalizes Theorem `thm_conv` (`Submission.tex:971-989`) and the closing Remark
(`Submission.tex:991-1001`) of Cruz, Ferrari, Jonoska, Nabergall, and Saito (`arXiv:1811.11739`):

- Individual converse theorems `thm_conv_1` through `thm_conv_6` and the bundled theorem
  `thm_conv` (`Submission.tex:971-989`), embedding canonical equivalent-insertion pairs for repeat
  words, `Int(h, ν)`, `Nes(h, ν)`, return words, and tangled cords `T_ρ(ν, m, j)` / `T_τ(ν, m, j)`
  into an arbitrary ambient double occurrence word `w`.
- Closing Remark (`Submission.tex:991-1001`):
  - `remark_trivial_class_rep`: `Int(1, 1) = Nes(1, 1) = T_ρ(1, 0, 1) = T_τ(1, 0, 1) = [0, 0]`.
  - `remark_any_nonempty_dow`: every nonempty DOW admits distinct valid interleaving `Rep`
    insertions and distinct valid nested `Ret` insertions of any length `ν ≥ 1` yielding equivalent
    words.
  - `remark_adjacent_trivial`: every DOW containing an adjacent repeat `[a, a]` admits distinct
    valid sequential trivial (`len = 1`) insertions yielding equivalent words.
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Private Embedding and Structural Helpers -/

private lemma conv_nodup_wordEquiv_of_length_eq {α : Type*} {l₁ l₂ : List α}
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

private lemma conv_tc_length (σ : InsertionKind) {ν m : ℕ} (hν : 1 ≤ ν)
    (hdiv : σ = .ret → ν ∣ m) (j : ℕ) :
    (tangledCord σ ν m j).length = 2 * m + 2 * j * ν := by
  induction j with
  | zero =>
    cases σ with
    | rep => rw [tangledCord_zero_rep, repeatWordStd_length]; omega
    | ret =>
      rw [tangledCord_zero_ret, interleavingRetWord_length, Nat.div_mul_cancel (hdiv rfl)]; omega
  | succ j ih =>
    rw [tangledCord_succ, insertWord_length]
    · rw [ih, Nat.mul_succ, Nat.add_mul]
      dsimp only
      omega
    · rw [insertion_validFor_iff]
      simp only [ih]
      exact ⟨hν, by omega, by omega, by omega⟩

private lemma conv_tc_isDOW (σ : InsertionKind) {ν m : ℕ} (hν : 1 ≤ ν)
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
    rw [insertion_validFor_iff]
    have hlen := conv_tc_length σ hν hdiv j
    simp only [hlen]
    exact ⟨hν, by omega, by omega, by omega⟩

private lemma isDOW_append_self_of_isSOW {α : Type*} [DecidableEq α] {u : List α}
    (hu : IsSOW u) : IsDOW (u ++ u) := by
  rw [isDOW_iff]
  intro a
  rw [List.count_append]
  by_cases ha : a ∈ u
  · have hc : u.count a = 1 := isSOW_count_eq_one hu ha
    right; omega
  · have hc : u.count a = 0 := List.count_eq_zero.mpr ha
    left; omega

private lemma isDOW_append_reverse_of_isSOW {α : Type*} [DecidableEq α] {u : List α}
    (hu : IsSOW u) : IsDOW (u ++ u.reverse) := by
  rw [isDOW_iff]
  intro a
  rw [List.count_append, List.count_reverse]
  by_cases ha : a ∈ u
  · have hc : u.count a = 1 := isSOW_count_eq_one hu ha
    right; omega
  · have hc : u.count a = 0 := List.count_eq_zero.mpr ha
    left; omega

private lemma disjoint_of_isDOW_five_split {α : Type*} [DecidableEq α]
    {z₀ z₁ z₂ z₃ z₄ : List α}
    (hw : IsDOW (z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄)) (hdow : IsDOW (z₁ ++ z₃)) :
    ∀ a ∈ z₁ ++ z₃, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄ := by
  intro a ha
  have hc13 : (z₁ ++ z₃).count a = 2 := isDOW_iff_forall_mem.mp hdow a ha
  rw [List.count_append] at hc13
  have hcw := isDOW_iff.mp hw a
  simp only [List.count_append] at hcw
  have h0 : z₀.count a = 0 := by omega
  have h2 : z₂.count a = 0 := by omega
  have h4 : z₄.count a = 0 := by omega
  exact ⟨List.count_eq_zero.mp h0, List.count_eq_zero.mp h2, List.count_eq_zero.mp h4⟩

private lemma wordEquiv_five_embed {z₀ z₁ z₂ z₃ z₄ A₁ B₁ A₂ B₂ u : List ℕ}
    (hw : IsDOW (z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄))
    (hdow : IsDOW (z₁ ++ z₃))
    (hA_len : A₁.length = A₂.length)
    (heq : WordEquiv (A₁ ++ B₁) (A₂ ++ B₂))
    (hmem₁ : ∀ a, a ∈ A₁ ++ B₁ ↔ a ∈ z₁ ++ z₃ ∨ a ∈ u)
    (hmem₂ : ∀ a, a ∈ A₂ ++ B₂ ↔ a ∈ z₁ ++ z₃ ∨ a ∈ u)
    (hu_disj : ∀ a ∈ u, a ∉ z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄) :
    WordEquiv (z₀ ++ A₁ ++ z₂ ++ B₁ ++ z₄) (z₀ ++ A₂ ++ z₂ ++ B₂ ++ z₄) := by
  have hmem : ∀ a, a ∈ A₁ ++ B₁ ↔ a ∈ A₂ ++ B₂ := fun a => (hmem₁ a).trans (hmem₂ a).symm
  obtain ⟨f, hf_map, hf_fix⟩ := wordEquiv_of_same_alphabet_fix heq hmem
  rw [List.map_append] at hf_map
  have hA_map : A₁.map f = A₂ := List.append_inj_left hf_map (by simp [hA_len])
  have hB_map : B₁.map f = B₂ := List.append_inj_right hf_map (by simp [hA_len])
  have hdisj := disjoint_of_isDOW_five_split hw hdow
  have hz0 : z₀.map f = z₀ := by
    rw [List.map_congr_left (fun a ha => hf_fix a (by
      rw [hmem₁]; rintro (h | h)
      · exact (hdisj a h).1 ha
      · exact hu_disj a h (by simp [ha]))), List.map_id']
  have hz2 : z₂.map f = z₂ := by
    rw [List.map_congr_left (fun a ha => hf_fix a (by
      rw [hmem₁]; rintro (h | h)
      · exact (hdisj a h).2.1 ha
      · exact hu_disj a h (by simp [ha]))), List.map_id']
  have hz4 : z₄.map f = z₄ := by
    rw [List.map_congr_left (fun a ha => hf_fix a (by
      rw [hmem₁]; rintro (h | h)
      · exact (hdisj a h).2.2 ha
      · exact hu_disj a h (by simp [ha]))), List.map_id']
  exact wordEquiv_iff.mpr ⟨f, by simp only [List.map_append, hA_map, hB_map, hz0, hz2, hz4]⟩

private lemma wordEquiv_three_embed {z₀ v z₄ X₁ X₂ u : List ℕ}
    (hw : IsDOW (z₀ ++ v ++ z₄))
    (hdow : IsDOW v)
    (heq : WordEquiv X₁ X₂)
    (hmem₁ : ∀ a, a ∈ X₁ ↔ a ∈ v ∨ a ∈ u)
    (hmem₂ : ∀ a, a ∈ X₂ ↔ a ∈ v ∨ a ∈ u)
    (hu_disj : ∀ a ∈ u, a ∉ z₀ ++ v ++ z₄) :
    WordEquiv (z₀ ++ X₁ ++ z₄) (z₀ ++ X₂ ++ z₄) := by
  have h5 := wordEquiv_five_embed (z₀ := z₀) (z₁ := v) (z₂ := []) (z₃ := []) (z₄ := z₄)
    (A₁ := X₁) (B₁ := []) (A₂ := X₂) (B₂ := []) (u := u)
    (by simpa [List.append_assoc] using hw)
    (by simpa using hdow)
    (wordEquiv_length heq)
    (by simpa using heq)
    (by simpa using hmem₁)
    (by simpa using hmem₂)
    (by simpa [List.append_assoc] using hu_disj)
  simpa [List.append_assoc] using h5

private lemma thm_conv_tangled (σ : InsertionKind) {w z₀ v z₄ : List ℕ} {ν m j : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν) (hdiv : σ = .ret → ν ∣ m) (hj : 1 ≤ j)
    (hw_split : w = z₀ ++ v ++ z₄)
    (heq_tc : WordEquiv v (tangledCord σ ν m j)) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = σ ∧ I₂.kind = σ ∧
      I₁.Sequential I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) := by
  set t := tangledCord σ ν m j
  have ht_len : t.length = 2 * m + 2 * j * ν := conv_tc_length σ hν hdiv j
  have hv_len : v.length = 2 * m + 2 * j * ν := (wordEquiv_length heq_tc).trans ht_len
  have hjn_pos : 1 ≤ j * ν := Nat.mul_pos hj hν
  have hjn2 : 2 ≤ 2 * j * ν := by rw [Nat.mul_assoc]; omega
  have hv_dow : IsDOW v := (isDOW_of_wordEquiv heq_tc).mpr (conv_tc_isDOW σ hν hdiv j)
  let I₁ : Insertion := ⟨σ, ν, z₀.length + 1, z₀.length + m + 1⟩
  let I₂ : Insertion := ⟨σ, ν, z₀.length + (v.length - m) + 1, z₀.length + v.length + 1⟩
  have hw_len : w.length = z₀.length + v.length + z₄.length := by
    rw [hw_split]; simp [List.length_append]; omega
  refine ⟨I₁, I₂, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp only [I₁, hw_len]; omega
  · rw [insertion_validFor_iff]; simp only [I₂, hw_len]; omega
  · rw [insertion_equalFor_iff]; intro ⟨_, hkl⟩
    have hk : I₁.k = I₂.k := congrArg Prod.fst hkl
    simp only [I₁, I₂] at hk
    omega
  · rw [insertion_sequential_iff]; simp only [I₁, I₂]; omega
  · let J₁ : Insertion := ⟨σ, ν, 1, m + 1⟩
    let J₂ : Insertion := ⟨σ, ν, t.length - m + 1, t.length + 1⟩
    have hJ₁_t : J₁.ValidFor t := by rw [insertion_validFor_iff]; simp only [J₁, ht_len]; omega
    have hJ₂_t : J₂.ValidFor t := by rw [insertion_validFor_iff]; simp only [J₂, ht_len]; omega
    have ht_ins_eq : WordEquiv (insertWord t J₁) (insertWord t J₂) := by
      have hsucc : insertWord t J₂ = tangledCord σ ν m (j + 1) := (tangledCord_succ σ ν m j).symm
      rw [hsucc]
      exact cor_C_conv σ hν hdiv
    have hv_ins_eq : WordEquiv (insertWord v J₁) (insertWord v J₂) :=
      insertWord_equiv_of_wordEquiv hJ₁_t hJ₂_t heq_tc ht_ins_eq
    set u := freshSOW w ν
    have hu_nodup : u.Nodup := freshSOW_nodup w ν
    have hu_len : u.length = ν := freshSOW_length w ν
    have hu_disj_w : ∀ a ∈ u, a ∉ w := fun a ha => freshSOW_disjoint w ν ha
    have hu_disj_v : ∀ a ∈ u, a ∉ v := fun a ha hv =>
      hu_disj_w a ha (by rw [hw_split]; simp [hv])
    have hv_sp1 : v = [] ++ v.take m ++ v.drop m := by simp
    have hw_sp1 : w = z₀ ++ v.take m ++ (v.drop m ++ z₄) := by
      rw [hw_split]; conv_lhs => rw [← List.take_append_drop m v]
      simp only [List.append_assoc]
    have hI₁_eq : insertWord w I₁ =
        z₀ ++ (u ++ v.take m ++ σ.applySecond u ++ v.drop m) ++ z₄ := by
      have h := insertWord_eq_of_split (I := I₁) hw_sp1 (by simp [I₁]) (by simp [I₁])
        (by simp [I₁, List.length_take]; omega) (by simp [I₁])
      simpa [I₁, u, List.append_assoc] using h
    have hJ₁_v : J₁.ValidFor v := by rw [insertion_validFor_iff]; simp only [J₁, hv_len]; omega
    have hJ₁_eq : WordEquiv (insertWord v J₁) (u ++ v.take m ++ σ.applySecond u ++ v.drop m) := by
      have h := insertWord_equiv_of_fresh (I := J₁) hv_sp1 hJ₁_v (by simp [J₁])
        (by simp [J₁, List.length_take]; omega) hu_nodup (by simp [J₁, hu_len]) hu_disj_v
      simpa [J₁, List.append_assoc] using h
    have hv_sp2 : v = v.take (v.length - m) ++ v.drop (v.length - m) ++ [] := by simp
    have hw_sp2 : w = (z₀ ++ v.take (v.length - m)) ++ v.drop (v.length - m) ++ z₄ := by
      rw [hw_split]; conv_lhs => rw [← List.take_append_drop (v.length - m) v]
      simp only [List.append_assoc]
    have hI₂_eq : insertWord w I₂ =
        z₀ ++ (v.take (v.length - m) ++ u ++ v.drop (v.length - m) ++ σ.applySecond u) ++ z₄ := by
      have h := insertWord_eq_of_split (I := I₂) hw_sp2 (by simp [I₂])
        (by simp [I₂, List.length_take])
        (by simp [I₂])
        (by simp [I₂])
      simpa [I₂, u, List.append_assoc] using h
    have hJ₂_v : J₂.ValidFor v := by
      rw [insertion_validFor_iff]; simp only [J₂, ht_len, hv_len]; omega
    have hJ₂_eq : WordEquiv (insertWord v J₂)
        (v.take (v.length - m) ++ u ++ v.drop (v.length - m) ++ σ.applySecond u) := by
      have h := insertWord_equiv_of_fresh (I := J₂) hv_sp2 hJ₂_v
        (by simp [J₂, ht_len, hv_len, List.length_take])
        (by simp [J₂, ht_len, hv_len])
        hu_nodup (by simp [J₂, hu_len]) hu_disj_v
      simpa [J₂, List.append_assoc] using h
    have hX_eq : WordEquiv (u ++ v.take m ++ σ.applySecond u ++ v.drop m)
        (v.take (v.length - m) ++ u ++ v.drop (v.length - m) ++ σ.applySecond u) :=
      wordEquiv_trans (wordEquiv_symm hJ₁_eq) (wordEquiv_trans hv_ins_eq hJ₂_eq)
    have hmem_v1 : ∀ a, a ∈ v ↔ a ∈ v.take m ∨ a ∈ v.drop m := fun a => by
      conv_lhs => rw [← List.take_append_drop m v]
      exact List.mem_append
    have hmem_v2 : ∀ a, a ∈ v ↔ a ∈ v.take (v.length - m) ∨ a ∈ v.drop (v.length - m) := fun a => by
      conv_lhs => rw [← List.take_append_drop (v.length - m) v]
      exact List.mem_append
    rw [hI₁_eq, hI₂_eq]
    exact wordEquiv_three_embed (hw_split ▸ hw) hv_dow hX_eq
      (fun a => by simp [applySecond_mem, hmem_v1 a]; tauto)
      (fun a => by simp [applySecond_mem, hmem_v2 a]; tauto)
      (fun a ha => hw_split ▸ hu_disj_w a ha)

private lemma exists_split_of_count_eq_two {α : Type*} [DecidableEq α] {w : List α} {a : α}
    (hc : w.count a = 2) :
    ∃ z₀ z₂ z₄ : List α, w = z₀ ++ [a] ++ z₂ ++ [a] ++ z₄ := by
  have ha : a ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨z₀, r, rfl⟩ := List.append_of_mem ha
  by_cases ha0 : a ∈ z₀
  · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem ha0
    exact ⟨u₁, u₂, r, by simp [List.append_assoc]⟩
  · have hc0 : z₀.count a = 0 := List.count_eq_zero.mpr ha0
    have hcr : r.count a = 1 := by
      simp only [List.count_append, List.count_cons_self] at hc
      omega
    have har : a ∈ r := List.count_pos_iff.mp (by omega)
    obtain ⟨z₂, z₄, rfl⟩ := List.append_of_mem har
    exact ⟨z₀, z₂, z₄, by simp [List.append_assoc]⟩

/-! ### Section 1: Individual Converse Theorems (`Submission.tex:971-989`) -/

/-- Theorem `thm_conv`, clause (1) (`Submission.tex:977`):
if `w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` is a DOW with `z₁, z₃` SOWs and `z₁ = z₃` (so `z₁ z₃` is a
repeat word in `w`), then for every `ν ≥ 1` there exist two distinct valid interleaving `Rep`
insertions of length `ν` into `w` yielding equivalent words. -/
theorem thm_conv_1 {w z₀ z₁ z₂ z₃ z₄ : List ℕ} {ν : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν)
    (hw_split : w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄)
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃) (hrep : z₁ = z₃) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧
      I₁.Interleaving I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) := by
  subst hrep
  have hz1_pos : 0 < z₁.length := isSOW_length_pos hs1
  let I₁ := Insertion.rho ν (z₀.length + 1) (z₀.length + z₁.length + z₂.length + 1)
  let I₂ := Insertion.rho ν (z₀.length + z₁.length + 1)
    (z₀.length + z₁.length + z₂.length + z₁.length + 1)
  have hw_len : w.length = z₀.length + z₁.length + z₂.length + z₁.length + z₄.length := by
    rw [hw_split]; simp [List.length_append]; omega
  refine ⟨I₁, I₂, ?_, ?_, ?_, by simp [I₁], by simp [I₂], by simp [I₁], by simp [I₂], ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp only [I₁, insertion_rho_def, hw_len]; omega
  · rw [insertion_validFor_iff]; simp only [I₂, insertion_rho_def, hw_len]; omega
  · rw [insertion_equalFor_iff]; intro ⟨_, hkl⟩
    have hk : I₁.k = I₂.k := congrArg Prod.fst hkl
    simp only [I₁, I₂, insertion_rho_def] at hk
    omega
  · rw [insertion_interleaving_iff]; simp only [I₁, I₂, insertion_rho_def]; omega
  · set u := freshSOW w ν
    have hsp1 : w = z₀ ++ (z₁ ++ z₂) ++ (z₁ ++ z₄) := by rw [hw_split]; simp [List.append_assoc]
    have hsp2 : w = (z₀ ++ z₁) ++ (z₂ ++ z₁) ++ z₄ := by rw [hw_split]; simp [List.append_assoc]
    have h1 : insertWord w I₁ = z₀ ++ (u ++ z₁) ++ z₂ ++ (u ++ z₁) ++ z₄ := by
      have h := insertWord_eq_of_split (I := I₁) hsp1 (by simp [I₁]) (by simp [I₁])
        (by simp [I₁, List.length_append]; omega) (by simp [I₁]; omega)
      simpa [I₁, u, applySecond_rep, List.append_assoc] using h
    have h2 : insertWord w I₂ = z₀ ++ (z₁ ++ u) ++ z₂ ++ (z₁ ++ u) ++ z₄ := by
      have h := insertWord_eq_of_split (I := I₂) hsp2 (by simp [I₂])
        (by simp [I₂, List.length_append])
        (by simp [I₂, List.length_append]; omega)
        (by simp [I₂]; omega)
      simpa [I₂, u, applySecond_rep, List.append_assoc] using h
    have hu_disj_w : ∀ a ∈ u, a ∉ w := fun a ha => freshSOW_disjoint w ν ha
    have hu_disj_z1 : ∀ a ∈ u, a ∉ z₁ := fun a ha hz =>
      hu_disj_w a ha (by rw [hw_split]; simp [hz])
    have hnd1 : (u ++ z₁).Nodup :=
      List.nodup_append.mpr ⟨freshSOW_nodup w ν, (isSOW_iff.mp hs1).2,
        fun a ha b hb heq => hu_disj_z1 a ha (heq ▸ hb)⟩
    have hnd2 : (z₁ ++ u).Nodup :=
      List.nodup_append.mpr ⟨(isSOW_iff.mp hs1).2, freshSOW_nodup w ν,
        fun a ha b hb heq => hu_disj_z1 b hb (heq ▸ ha)⟩
    obtain ⟨f, hf⟩ := wordEquiv_iff.mp (conv_nodup_wordEquiv_of_length_eq hnd1 hnd2
      (by simp [Nat.add_comm]))
    have hAB_eq : WordEquiv ((u ++ z₁) ++ (u ++ z₁)) ((z₁ ++ u) ++ (z₁ ++ u)) :=
      wordEquiv_iff.mpr ⟨f, by rw [List.map_append, hf]⟩
    rw [h1, h2]
    exact wordEquiv_five_embed (hw_split ▸ hw) (isDOW_append_self_of_isSOW hs1)
      (by simp [Nat.add_comm]) hAB_eq
      (fun a => by simp; tauto) (fun a => by simp; tauto)
      (fun a ha => hw_split ▸ hu_disj_w a ha)

/-- Theorem `thm_conv`, clause (2) (`Submission.tex:978`):
if `w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` is a DOW with `z₁, z₃` SOWs and
`z₁ ++ z₃ ~ Int(h, ν)` (`h, ν ≥ 1`), then there exist two distinct valid interleaving `Ret`
insertions of length `ν` into `w` yielding equivalent words. -/
theorem thm_conv_2 {w z₀ z₁ z₂ z₃ z₄ : List ℕ} {h ν : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν) (_hh : 1 ≤ h)
    (hw_split : w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄)
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃)
    (hint : WordEquiv (z₁ ++ z₃) (interleavingRetWord h ν)) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧
      I₁.Interleaving I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) := by
  have hz1_pos : 0 < z₁.length := isSOW_length_pos hs1
  have hz3_pos : 0 < z₃.length := isSOW_length_pos hs3
  let I₁ := Insertion.tau ν (z₀.length + 1) (z₀.length + z₁.length + z₂.length + 1)
  let I₂ := Insertion.tau ν (z₀.length + z₁.length + 1)
    (z₀.length + z₁.length + z₂.length + z₃.length + 1)
  have hw_len : w.length = z₀.length + z₁.length + z₂.length + z₃.length + z₄.length := by
    rw [hw_split]; simp [List.length_append]; omega
  refine ⟨I₁, I₂, ?_, ?_, ?_, by simp [I₁], by simp [I₂], by simp [I₁], by simp [I₂], ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp only [I₁, insertion_tau_def, hw_len]; omega
  · rw [insertion_validFor_iff]; simp only [I₂, insertion_tau_def, hw_len]; omega
  · rw [insertion_equalFor_iff]; intro ⟨_, hkl⟩
    have hk : I₁.k = I₂.k := congrArg Prod.fst hkl
    simp only [I₁, I₂, insertion_tau_def] at hk
    omega
  · rw [insertion_interleaving_iff]; simp only [I₁, I₂, insertion_tau_def]; omega
  · set u := freshSOW w ν
    have hsp1 : w = z₀ ++ (z₁ ++ z₂) ++ (z₃ ++ z₄) := by rw [hw_split]; simp [List.append_assoc]
    have hsp2 : w = (z₀ ++ z₁) ++ (z₂ ++ z₃) ++ z₄ := by rw [hw_split]; simp [List.append_assoc]
    have h1 : insertWord w I₁ = z₀ ++ (u ++ z₁) ++ z₂ ++ (u.reverse ++ z₃) ++ z₄ := by
      have h' := insertWord_eq_of_split (I := I₁) hsp1 (by simp [I₁]) (by simp [I₁])
        (by simp [I₁, List.length_append]; omega) (by simp [I₁]; omega)
      simpa [I₁, u, applySecond_ret, List.append_assoc] using h'
    have h2 : insertWord w I₂ = z₀ ++ (z₁ ++ u) ++ z₂ ++ (z₃ ++ u.reverse) ++ z₄ := by
      have h' := insertWord_eq_of_split (I := I₂) hsp2 (by simp [I₂])
        (by simp [I₂, List.length_append])
        (by simp [I₂, List.length_append]; omega)
        (by simp [I₂]; omega)
      simpa [I₂, u, applySecond_ret, List.append_assoc] using h'
    have hu_disj_w : ∀ a ∈ u, a ∉ w := fun a ha => freshSOW_disjoint w ν ha
    have hu_disj_13 : ∀ a ∈ u, a ∉ z₁ ++ z₃ := fun a ha h13 => by
      apply hu_disj_w a ha
      rw [hw_split]
      simp only [List.mem_append] at h13 ⊢
      tauto
    have hhalf := (interleavingRetWord_half_split hs1 hs3 hint).2.2 u
      (freshSOW_isSOW w hν) (freshSOW_length w ν) hu_disj_13
    have hAB_eq : WordEquiv ((u ++ z₁) ++ (u.reverse ++ z₃)) ((z₁ ++ u) ++ (z₃ ++ u.reverse)) := by
      simpa [List.append_assoc] using hhalf.2
    have hdow13 : IsDOW (z₁ ++ z₃) :=
      (isDOW_of_wordEquiv hint).mpr (interleavingRetWord_isDOW h ν)
    rw [h1, h2]
    exact wordEquiv_five_embed (hw_split ▸ hw) hdow13
      (by simp [Nat.add_comm]) hAB_eq
      (fun a => by simp; tauto) (fun a => by simp; tauto)
      (fun a ha => hw_split ▸ hu_disj_w a ha)

/-- Theorem `thm_conv`, clause (3) (`Submission.tex:979`):
if `w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` is a DOW with `z₁, z₃` SOWs and
`z₁ ++ z₃ ~ Nes(h, ν)` (`h, ν ≥ 1`), then there exist two distinct valid nested `Rep`
insertions of length `ν` into `w` yielding equivalent words. -/
theorem thm_conv_3 {w z₀ z₁ z₂ z₃ z₄ : List ℕ} {h ν : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν) (_hh : 1 ≤ h)
    (hw_split : w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄)
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃)
    (hnes : WordEquiv (z₁ ++ z₃) (nestedRepWord h ν)) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧
      I₁.Nested I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) := by
  have hz1_pos : 0 < z₁.length := isSOW_length_pos hs1
  have hz3_pos : 0 < z₃.length := isSOW_length_pos hs3
  let I₁ := Insertion.rho ν (z₀.length + 1)
    (z₀.length + z₁.length + z₂.length + z₃.length + 1)
  let I₂ := Insertion.rho ν (z₀.length + z₁.length + 1)
    (z₀.length + z₁.length + z₂.length + 1)
  have hw_len : w.length = z₀.length + z₁.length + z₂.length + z₃.length + z₄.length := by
    rw [hw_split]; simp [List.length_append]; omega
  refine ⟨I₁, I₂, ?_, ?_, ?_, by simp [I₁], by simp [I₂], by simp [I₁], by simp [I₂], ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp only [I₁, insertion_rho_def, hw_len]; omega
  · rw [insertion_validFor_iff]; simp only [I₂, insertion_rho_def, hw_len]; omega
  · rw [insertion_equalFor_iff]; intro ⟨_, hkl⟩
    have hk : I₁.k = I₂.k := congrArg Prod.fst hkl
    simp only [I₁, I₂, insertion_rho_def] at hk
    omega
  · rw [insertion_nested_iff]; simp only [I₁, I₂, insertion_rho_def]; omega
  · set u := freshSOW w ν
    have hsp1 : w = z₀ ++ (z₁ ++ z₂ ++ z₃) ++ z₄ := by rw [hw_split]; simp [List.append_assoc]
    have hsp2 : w = (z₀ ++ z₁) ++ z₂ ++ (z₃ ++ z₄) := by rw [hw_split]; simp [List.append_assoc]
    have h1 : insertWord w I₁ = z₀ ++ (u ++ z₁) ++ z₂ ++ (z₃ ++ u) ++ z₄ := by
      have h' := insertWord_eq_of_split (I := I₁) hsp1 (by simp [I₁]) (by simp [I₁])
        (by simp [I₁, List.length_append]; omega) (by simp [I₁]; omega)
      simpa [I₁, u, applySecond_rep, List.append_assoc] using h'
    have h2 : insertWord w I₂ = z₀ ++ (z₁ ++ u) ++ z₂ ++ (u ++ z₃) ++ z₄ := by
      have h' := insertWord_eq_of_split (I := I₂) hsp2 (by simp [I₂])
        (by simp [I₂, List.length_append])
        (by simp [I₂, List.length_append]; omega) (by simp [I₂])
      simpa [I₂, u, applySecond_rep, List.append_assoc] using h'
    have hu_disj_w : ∀ a ∈ u, a ∉ w := fun a ha => freshSOW_disjoint w ν ha
    have hu_disj_13 : ∀ a ∈ u, a ∉ z₁ ++ z₃ := fun a ha h13 => by
      apply hu_disj_w a ha
      rw [hw_split]
      simp only [List.mem_append] at h13 ⊢
      tauto
    have hhalf := (nestedRepWord_half_split hs1 hs3 hnes).2.2 u
      (freshSOW_isSOW w hν) (freshSOW_length w ν) hu_disj_13
    have hAB_eq : WordEquiv ((u ++ z₁) ++ (z₃ ++ u)) ((z₁ ++ u) ++ (u ++ z₃)) := by
      simpa [List.append_assoc] using hhalf.2
    have hdow13 : IsDOW (z₁ ++ z₃) :=
      (isDOW_of_wordEquiv hnes).mpr (nestedRepWord_isDOW h ν)
    rw [h1, h2]
    exact wordEquiv_five_embed (hw_split ▸ hw) hdow13
      (by simp [Nat.add_comm]) hAB_eq
      (fun a => by simp; tauto) (fun a => by simp; tauto)
      (fun a ha => hw_split ▸ hu_disj_w a ha)

/-- Theorem `thm_conv`, clause (4) (`Submission.tex:980`):
if `w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` is a DOW with `z₁, z₃` SOWs and `z₃ = z₁.reverse` (so `z₁ z₃`
is a return word in `w`), then for every `ν ≥ 1` there exist two distinct valid nested `Ret`
insertions of length `ν` into `w` yielding equivalent words. -/
theorem thm_conv_4 {w z₀ z₁ z₂ z₃ z₄ : List ℕ} {ν : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν)
    (hw_split : w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄)
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃) (hret : z₃ = z₁.reverse) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧
      I₁.Nested I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) := by
  subst hret
  have hz1_pos : 0 < z₁.length := isSOW_length_pos hs1
  let I₁ := Insertion.tau ν (z₀.length + 1)
    (z₀.length + z₁.length + z₂.length + z₁.length + 1)
  let I₂ := Insertion.tau ν (z₀.length + z₁.length + 1)
    (z₀.length + z₁.length + z₂.length + 1)
  have hw_len : w.length = z₀.length + z₁.length + z₂.length + z₁.length + z₄.length := by
    rw [hw_split]; simp [List.length_append]; omega
  refine ⟨I₁, I₂, ?_, ?_, ?_, by simp [I₁], by simp [I₂], by simp [I₁], by simp [I₂], ?_, ?_⟩
  · rw [insertion_validFor_iff]; simp only [I₁, insertion_tau_def, hw_len]; omega
  · rw [insertion_validFor_iff]; simp only [I₂, insertion_tau_def, hw_len]; omega
  · rw [insertion_equalFor_iff]; intro ⟨_, hkl⟩
    have hk : I₁.k = I₂.k := congrArg Prod.fst hkl
    simp only [I₁, I₂, insertion_tau_def] at hk
    omega
  · rw [insertion_nested_iff]; simp only [I₁, I₂, insertion_tau_def]; omega
  · set u := freshSOW w ν
    have hsp1 : w = z₀ ++ (z₁ ++ z₂ ++ z₁.reverse) ++ z₄ := by
      rw [hw_split]; simp [List.append_assoc]
    have hsp2 : w = (z₀ ++ z₁) ++ z₂ ++ (z₁.reverse ++ z₄) := by
      rw [hw_split]; simp [List.append_assoc]
    have h1 : insertWord w I₁ = z₀ ++ (u ++ z₁) ++ z₂ ++ (z₁.reverse ++ u.reverse) ++ z₄ := by
      have h := insertWord_eq_of_split (I := I₁) hsp1 (by simp [I₁]) (by simp [I₁])
        (by simp [I₁, List.length_append]; omega) (by simp [I₁]; omega)
      simpa [I₁, u, applySecond_ret, List.append_assoc] using h
    have h2 : insertWord w I₂ = z₀ ++ (z₁ ++ u) ++ z₂ ++ (u.reverse ++ z₁.reverse) ++ z₄ := by
      have h := insertWord_eq_of_split (I := I₂) hsp2 (by simp [I₂])
        (by simp [I₂, List.length_append])
        (by simp [I₂, List.length_append]; omega) (by simp [I₂])
      simpa [I₂, u, applySecond_ret, List.append_assoc] using h
    have hu_disj_w : ∀ a ∈ u, a ∉ w := fun a ha => freshSOW_disjoint w ν ha
    have hu_disj_z1 : ∀ a ∈ u, a ∉ z₁ := fun a ha hz =>
      hu_disj_w a ha (by rw [hw_split]; simp [hz])
    have hnd1 : (u ++ z₁).Nodup :=
      List.nodup_append.mpr ⟨freshSOW_nodup w ν, (isSOW_iff.mp hs1).2,
        fun a ha b hb heq => hu_disj_z1 a ha (heq ▸ hb)⟩
    have hnd2 : (z₁ ++ u).Nodup :=
      List.nodup_append.mpr ⟨(isSOW_iff.mp hs1).2, freshSOW_nodup w ν,
        fun a ha b hb heq => hu_disj_z1 b hb (heq ▸ ha)⟩
    obtain ⟨f, hf⟩ := wordEquiv_iff.mp (conv_nodup_wordEquiv_of_length_eq hnd1 hnd2
      (by simp [Nat.add_comm]))
    have hAB_eq : WordEquiv ((u ++ z₁) ++ (z₁.reverse ++ u.reverse))
        ((z₁ ++ u) ++ (u.reverse ++ z₁.reverse)) := by
      refine wordEquiv_iff.mpr ⟨f, ?_⟩
      have hrev : (z₁.reverse ++ u.reverse).map f = u.reverse ++ z₁.reverse := by
        simpa [List.reverse_append, List.map_reverse] using congrArg List.reverse hf
      rw [List.map_append, hf, hrev]
    rw [h1, h2]
    exact wordEquiv_five_embed (hw_split ▸ hw) (isDOW_append_reverse_of_isSOW hs1)
      (by simp [Nat.add_comm]) hAB_eq
      (fun a => by simp; tauto) (fun a => by simp; tauto)
      (fun a ha => hw_split ▸ hu_disj_w a ha)

/-- Theorem `thm_conv`, clause (5) (`Submission.tex:981-983`):
if `w = z₀ ++ v ++ z₄` is a DOW and `v ~ T_ρ(ν, m, j)` (`ν ≥ 1`, `j ≥ 1`), then there exist two
distinct valid sequential `Rep` insertions of length `ν` into `w` yielding equivalent words. -/
theorem thm_conv_5 {w z₀ v z₄ : List ℕ} {ν m j : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν) (hj : 1 ≤ j)
    (hw_split : w = z₀ ++ v ++ z₄)
    (htc : WordEquiv v (tangledCord .rep ν m j)) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧
      I₁.Sequential I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) :=
  thm_conv_tangled .rep hw hν (fun h => nomatch h) hj hw_split htc

/-- Theorem `thm_conv`, clause (6) (`Submission.tex:984-986`):
if `w = z₀ ++ v ++ z₄` is a DOW and `v ~ T_τ(ν, m, j)` (`ν ≥ 1`, `ν ∣ m`, `j ≥ 1`), then there
exist two distinct valid sequential `Ret` insertions of length `ν` into `w` yielding equivalent
words. -/
theorem thm_conv_6 {w z₀ v z₄ : List ℕ} {ν m j : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν) (hdiv : ν ∣ m) (hj : 1 ≤ j)
    (hw_split : w = z₀ ++ v ++ z₄)
    (htc : WordEquiv v (tangledCord .ret ν m j)) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧
      I₁.Sequential I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂) :=
  thm_conv_tangled .ret hw hν (fun _ => hdiv) hj hw_split htc

/-! ### Section 2: Bundled Converse Theorem (`Submission.tex:971-989`) -/

/-- Theorem `thm_conv` (`Submission.tex:971-989`):
general converse of the structural characterization. Given a DOW `w`, insertion length `ν ≥ 1`, and
a factor `z₁ ++ z₂ ++ z₃` of `w` (`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄`) with `z₁, z₃` SOWs, if any of
the six structural conditions (1)–(6) holds, then there exist two distinct valid insertions
`I₁, I₂` of length `ν` into `w` yielding equivalent words with the matching kind and relative
position classification. -/
theorem thm_conv {w z₀ z₁ z₂ z₃ z₄ : List ℕ} {ν : ℕ}
    (hw : IsDOW w) (hν : 1 ≤ ν)
    (hw_split : w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄)
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃)
    (h :
      (z₁ = z₃) ∨
      (∃ h : ℕ, 1 ≤ h ∧ WordEquiv (z₁ ++ z₃) (interleavingRetWord h ν)) ∨
      (∃ h : ℕ, 1 ≤ h ∧ WordEquiv (z₁ ++ z₃) (nestedRepWord h ν)) ∨
      (z₃ = z₁.reverse) ∨
      (∃ m j : ℕ, 1 ≤ j ∧ WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .rep ν m j)) ∨
      (∃ m j : ℕ, ν ∣ m ∧ 1 ≤ j ∧ WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .ret ν m j))) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧
      WordEquiv (insertWord w I₁) (insertWord w I₂) ∧
      ((z₁ = z₃ ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧ I₁.Interleaving I₂) ∨
       ((∃ h : ℕ, 1 ≤ h ∧ WordEquiv (z₁ ++ z₃) (interleavingRetWord h ν)) ∧
         I₁.kind = .ret ∧ I₂.kind = .ret ∧ I₁.Interleaving I₂) ∨
       ((∃ h : ℕ, 1 ≤ h ∧ WordEquiv (z₁ ++ z₃) (nestedRepWord h ν)) ∧
         I₁.kind = .rep ∧ I₂.kind = .rep ∧ I₁.Nested I₂) ∨
       (z₃ = z₁.reverse ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧ I₁.Nested I₂) ∨
       ((∃ m j : ℕ, 1 ≤ j ∧ WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .rep ν m j)) ∧
         I₁.kind = .rep ∧ I₂.kind = .rep ∧ I₁.Sequential I₂) ∨
       ((∃ m j : ℕ, ν ∣ m ∧ 1 ≤ j ∧ WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .ret ν m j)) ∧
         I₁.kind = .ret ∧ I₂.kind = .ret ∧ I₁.Sequential I₂)) := by
  have hw_three : w = z₀ ++ (z₁ ++ z₂ ++ z₃) ++ z₄ := by
    rw [hw_split]; simp [List.append_assoc]
  rcases h with h1 | ⟨h, hh, h2⟩ | ⟨h, hh, h3⟩ | h4 | ⟨m, j, hj, h5⟩ | ⟨m, j, hdiv, hj, h6⟩
  · obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hk1, hk2, hint, heq⟩ :=
      thm_conv_1 hw hν hw_split hs1 hs3 h1
    exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, heq, Or.inl ⟨h1, hk1, hk2, hint⟩⟩
  · obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hk1, hk2, hint, heq⟩ :=
      thm_conv_2 hw hν hh hw_split hs1 hs3 h2
    exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, heq,
      Or.inr (Or.inl ⟨⟨h, hh, h2⟩, hk1, hk2, hint⟩)⟩
  · obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hk1, hk2, hnest, heq⟩ :=
      thm_conv_3 hw hν hh hw_split hs1 hs3 h3
    exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, heq,
      Or.inr (Or.inr (Or.inl ⟨⟨h, hh, h3⟩, hk1, hk2, hnest⟩))⟩
  · obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hk1, hk2, hnest, heq⟩ :=
      thm_conv_4 hw hν hw_split hs1 hs3 h4
    exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, heq,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hk1, hk2, hnest⟩)))⟩
  · obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hk1, hk2, hseq, heq⟩ :=
      thm_conv_5 hw hν hj hw_three h5
    exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, heq,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨m, j, hj, h5⟩, hk1, hk2, hseq⟩))))⟩
  · obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hk1, hk2, hseq, heq⟩ :=
      thm_conv_6 hw hν hdiv hj hw_three h6
    exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, heq,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨m, j, hdiv, hj, h6⟩, hk1, hk2, hseq⟩))))⟩

/-! ### Section 3: Closing Remark (`Submission.tex:991-1001`) -/

/-- Closing Remark, part 1 (`Submission.tex:992-995`):
the trivial class representative `[0, 0]` (`11` in 1-based notation) coincides with
`Int(1, 1)`, `Nes(1, 1)`, `T_ρ(1, 0, 1)`, and `T_τ(1, 0, 1)`. -/
theorem remark_trivial_class_rep :
    interleavingRetWord 1 1 = [0, 0] ∧
    nestedRepWord 1 1 = [0, 0] ∧
    tangledCord .rep 1 0 1 = [0, 0] ∧
    tangledCord .ret 1 0 1 = [0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [interleavingRetWord_def]; decide
  · rw [nestedRepWord_def]; decide
  · rw [tangledCord_succ, tangledCord_zero_rep, repeatWordStd_def]
    simp only [List.range_zero, List.append_nil, List.length_nil, Nat.sub_zero, Nat.zero_add]
    rw [insertWord_split, freshSOW_def, freshStart_nil]
    simp only [applySecond_rep]; decide
  · rw [tangledCord_succ, tangledCord_zero_ret, interleavingRetWord_def]
    simp only [Nat.zero_div, List.range_zero, List.flatMap_nil, List.append_nil,
      List.length_nil, Nat.sub_zero, Nat.zero_add]
    rw [insertWord_split, freshSOW_def, freshStart_nil]
    simp only [applySecond_ret]; decide

/-- Closing Remark, part 2 (`Submission.tex:996-999`):
for every nonempty DOW `w` and every `ν ≥ 1`, taking any symbol `a ∈ w` with `z₁ = z₃ = [a]`
yields both a pair of distinct valid interleaving `Rep` insertions of length `ν` into `w`
producing equivalent words, and a pair of distinct valid nested `Ret` insertions of length `ν`
into `w` producing equivalent words. -/
theorem remark_any_nonempty_dow {w : List ℕ} {ν : ℕ}
    (hw : IsDOW w) (hne : w ≠ []) (hν : 1 ≤ ν) :
    (∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .rep ∧ I₂.kind = .rep ∧
      I₁.Interleaving I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂)) ∧
    (∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = ν ∧ I₂.len = ν ∧ I₁.kind = .ret ∧ I₂.kind = .ret ∧
      I₁.Nested I₂ ∧ WordEquiv (insertWord w I₁) (insertWord w I₂)) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc : (a :: t).count a = 2 := isDOW_iff_forall_mem.mp hw a (by simp)
  obtain ⟨z₀, z₂, z₄, hsp⟩ := exists_split_of_count_eq_two hc
  have hs : IsSOW [a] := isSOW_iff.mpr ⟨by simp, List.nodup_singleton a⟩
  exact ⟨thm_conv_1 hw hν hsp hs hs rfl, thm_conv_4 hw hν hsp hs hs rfl⟩

/-- Closing Remark, part 3 (`Submission.tex:1000`):
if a DOW `w` contains an adjacent repeated symbol `[a, a]` as a contiguous factor, then there
exist two distinct valid sequential trivial (`len = 1`) insertions into `w` yielding equivalent
words. -/
theorem remark_adjacent_trivial {w : List ℕ} {a : ℕ}
    (hw : IsDOW w) (hsub : [a, a] <:+: w) :
    ∃ I₁ I₂ : Insertion,
      I₁.ValidFor w ∧ I₂.ValidFor w ∧ ¬ I₁.EqualFor w I₂ ∧
      I₁.len = 1 ∧ I₂.len = 1 ∧ I₁.Sequential I₂ ∧
      WordEquiv (insertWord w I₁) (insertWord w I₂) := by
  obtain ⟨z₀, z₄, hsp⟩ := hsub
  have heq : WordEquiv [a, a] (tangledCord .rep 1 0 1) := by
    rw [remark_trivial_class_rep.2.2.1]
    exact wordEquiv_iff.mpr ⟨Equiv.swap a 0, by simp⟩
  obtain ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, _, _, hseq, hins⟩ :=
    thm_conv_5 hw (le_refl 1) (le_refl 1) hsp.symm heq
  exact ⟨I₁, I₂, hv1, hv2, hne, hl1, hl2, hseq, hins⟩

end

end Papers.arxiv_1811_11739
