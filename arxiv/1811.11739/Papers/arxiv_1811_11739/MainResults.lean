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
public import «Papers».arxiv_1811_11739.SequentialBase
public import «Papers».arxiv_1811_11739.Sequential
public import «Papers».arxiv_1811_11739.TangledCords

/-!
# Repeat vs Return Insertions and Main Forward Classification (§3.3 and §4)

Formalizes Section 3.3 and the forward classification results of Section 4 of Cruz, Ferrari,
Jonoska, Nabergall, and Saito, *Insertions Yielding Equivalent Double Occurrence Words*
(`arXiv:1811.11739`, `Submission.tex:838-967`), proved under standard Lean axioms:

- Theorem `thm_repret` (`Submission.tex:843-847`): two distinct nontrivial insertions into a DOW
  yielding equivalent words must have the same kind (`Rep` or `Ret`).
- Theorem `thm_main` (`Submission.tex:927-948`): complete 6-cell structural classification of
  equivalent distinct insertions across interleaving, nested, and sequential regimes.
- Remark `rem_struc` (`Submission.tex:950-967`): complete 6-cell structure of the resulting words
  `w₁ = w ⋆ I₁` and `w₂ = w ⋆ I₂` after insertion.
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Position Trichotomy for Distinct Equivalent Insertions -/

private lemma eq_k_of_eq_l {w : List ℕ} {I₁ I₂ : Insertion}
    (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) (hl : I₁.l = I₂.l) :
    I₁.k = I₂.k := by
  rcases insertion_validFor_iff.mp h₁ with ⟨hν1, hk1, hkl1, hl1⟩
  rcases insertion_validFor_iff.mp h₂ with ⟨hν2, hk2, hkl2, hl2⟩
  let J₁ : Insertion := ⟨I₁.kind, I₁.len, w.length + 2 - I₁.l, w.length + 2 - I₁.k⟩
  let J₂ : Insertion := ⟨I₂.kind, I₂.len, w.length + 2 - I₂.l, w.length + 2 - I₂.k⟩
  have hJ₁ : J₁.ValidFor w.reverse := by
    rw [insertion_validFor_iff, List.length_reverse]
    exact ⟨hν1, by dsimp [J₁]; omega, by dsimp [J₁]; omega, by dsimp [J₁]; omega⟩
  have hJ₂ : J₂.ValidFor w.reverse := by
    rw [insertion_validFor_iff, List.length_reverse]
    exact ⟨hν2, by dsimp [J₂]; omega, by dsimp [J₂]; omega, by dsimp [J₂]; omega⟩
  have heq' : WordEquiv (insertWord w.reverse J₁) (insertWord w.reverse J₂) :=
    wordEquiv_trans (wordEquiv_symm (insertWord_reverse_equiv h₁))
      (wordEquiv_trans (wordEquiv_reverse heq) (insertWord_reverse_equiv h₂))
  have hJk : J₁.k = J₂.k := by dsimp [J₁, J₂]; omega
  have hJl := eq_l_of_eq_k hJ₁ hJ₂ heq' hJk
  dsimp [J₁, J₂] at hJl
  omega

private lemma insertion_trichotomy {w : List ℕ} {I₁ I₂ : Insertion}
    (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hne : ¬ I₁.EqualFor w I₂) (hk : I₁.k ≤ I₂.k)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.Interleaving I₂ ∨ I₁.Nested I₂ ∨ I₁.Sequential I₂ := by
  have hk_lt : I₁.k < I₂.k := by
    rcases eq_or_lt_of_le hk with hk_eq | hk_lt
    · exfalso
      have hl_eq := eq_l_of_eq_k h₁ h₂ heq hk_eq
      exact hne (insertion_equalFor_iff.mpr ⟨heq, Prod.ext hk_eq hl_eq⟩)
    · exact hk_lt
  have hl_ne : I₁.l ≠ I₂.l := by
    intro hl_eq
    have hk_eq := eq_k_of_eq_l h₁ h₂ heq hl_eq
    omega
  rcases insertion_validFor_iff.mp h₁ with ⟨_, _, hkl1, _⟩
  rcases insertion_validFor_iff.mp h₂ with ⟨_, _, hkl2, _⟩
  by_cases hlk : I₁.l < I₂.k
  · exact Or.inr (Or.inr (insertion_sequential_iff.mpr ⟨hkl1, hlk, hkl2⟩))
  · rcases Nat.lt_or_gt_of_ne hl_ne with hl_lt | hl_gt
    · exact Or.inl (insertion_interleaving_iff.mpr ⟨hk_lt, by omega, hl_lt⟩)
    · exact Or.inr (Or.inl (insertion_nested_iff.mpr ⟨hk_lt, hkl2, hl_gt⟩))

/-! ### Repeat vs Return Insertions (`Submission.tex:843-914`) -/

private lemma shift_rev_symm {α : Type*} {a b c d : List α} {f : Equiv.Perm α}
    (h : (a ++ b).map f = c ++ d) :
    (d.reverse ++ c.reverse).map f.symm = b.reverse ++ a.reverse := by
  have h1 := congrArg (List.map f.symm) h
  simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at h1
  have h2 := congrArg List.reverse h1.symm
  simpa [List.map_reverse, List.reverse_append] using h2

private lemma interleaving_same_kind_of_nontrivial {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hint : I₁.Interleaving I₂) (hnt₁ : I₁.Nontrivial)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.kind = I₂.kind := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  obtain ⟨_, z₁, _, z₃, _, _, _, _, _, _, _, _, _, _, hfuz1, hfuz3, _, _, hlen13⟩ :=
    interleaving_five_split hw h₁ h₂ hint hf
  set u := freshSOW w I₁.len
  have hν2 : 2 ≤ I₁.len := insertion_nontrivial_iff.mp hnt₁
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu_nd : u.Nodup := freshSOW_nodup w I₁.len
  have hu_ne : u ≠ [] := (isSOW_iff.mp (freshSOW_isSOW w (by omega))).1
  cases hk1 : I₁.kind <;> cases hk2 : I₂.kind
  · rfl
  · rw [hk1, hk2, applySecond_rep, applySecond_ret] at hfuz3
    have hrev : u.reverse = u := (shift_equiv_unique hu_ne hfuz1 hfuz3 hlen13).2.symm
    have h1 := length_eq_one_of_nodup_reverse_eq hu_nd hrev hu_ne
    omega
  · rw [hk1, hk2, applySecond_ret, applySecond_rep] at hfuz3
    have h1 := shift_rev_symm hfuz1
    have h2 := shift_rev_symm hfuz3
    have hur_ne : u.reverse ≠ [] := by simpa using hu_ne
    have hrev : u.reverse = u := by
      have := (shift_equiv_unique hur_ne h1 h2 (by simpa using hlen13)).2
      simpa using this
    have hlen1 := length_eq_one_of_nodup_reverse_eq hu_nd hrev hu_ne
    omega
  · rfl

private lemma nested_same_kind_of_nontrivial {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hnest : I₁.Nested I₂) (hnt₁ : I₁.Nontrivial)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.kind = I₂.kind := by
  obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
  obtain ⟨_, z₁, _, z₃, _, _, _, _, _, _, _, _, _, _, hfuz1, hfz3u, _, _, hlen13⟩ :=
    nested_five_split hw h₁ h₂ hnest hf
  set u := freshSOW w I₁.len
  have hν2 : 2 ≤ I₁.len := insertion_nontrivial_iff.mp hnt₁
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu_nd : u.Nodup := freshSOW_nodup w I₁.len
  have hu_ne : u ≠ [] := (isSOW_iff.mp (freshSOW_isSOW w (by omega))).1
  cases hk1 : I₁.kind <;> cases hk2 : I₂.kind
  · rfl
  · rw [hk1, hk2, applySecond_rep, applySecond_ret] at hfz3u
    have h1 := shift_rev_symm hfuz1
    have h2 : (u.reverse ++ z₃).map f.symm = z₃ ++ u := by
      have hm := congrArg (List.map f.symm) hfz3u
      simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at hm
      exact hm.symm
    have hur_ne : u.reverse ≠ [] := by simpa using hu_ne
    have hrev : u.reverse = u :=
      (shift_equiv_unique hur_ne h1 h2 (by simpa using hlen13)).2
    have hlen1 := length_eq_one_of_nodup_reverse_eq hu_nd hrev hu_ne
    omega
  · rw [hk1, hk2, applySecond_ret, applySecond_rep] at hfz3u
    have h2 : (u ++ z₃.reverse).map f = z₃.reverse ++ u.reverse := by
      have hr := congrArg List.reverse hfz3u
      simpa [List.map_reverse, List.reverse_append] using hr
    have hrev : u.reverse = u :=
      (shift_equiv_unique hu_ne hfuz1 h2 (by simpa using hlen13)).2.symm
    have hlen1 := length_eq_one_of_nodup_reverse_eq hu_nd hrev hu_ne
    omega
  · rfl

private lemma same_kind_of_le {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hnt₁ : I₁.Nontrivial) (hne : ¬ I₁.EqualFor w I₂) (hk : I₁.k ≤ I₂.k)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.kind = I₂.kind := by
  rcases insertion_trichotomy h₁ h₂ hne hk heq with hint | hnest | hseq
  · exact interleaving_same_kind_of_nontrivial hw h₁ h₂ hint hnt₁ heq
  · exact nested_same_kind_of_nontrivial hw h₁ h₂ hnest hnt₁ heq
  · exact sequential_same_kind_of_nontrivial hw h₁ h₂ hseq hnt₁ heq

/-- Theorem `thm_repret` (`Submission.tex:843-847`):
two distinct nontrivial insertions into a DOW `w` yielding equivalent words must both be repeat
insertions or both be return insertions. -/
theorem thm_repret {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hnt₁ : I₁.Nontrivial) (hnt₂ : I₂.Nontrivial)
    (hne : ¬ I₁.EqualFor w I₂)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.kind = I₂.kind := by
  by_cases hk : I₁.k ≤ I₂.k
  · exact same_kind_of_le hw h₁ h₂ hnt₁ hne hk heq
  · have hne' : ¬ I₂.EqualFor w I₁ := by
      intro heq_ins
      rw [insertion_equalFor_iff] at heq_ins
      exact hne (insertion_equalFor_iff.mpr ⟨wordEquiv_symm heq_ins.1, heq_ins.2.symm⟩)
    exact (same_kind_of_le hw h₂ h₁ hnt₂ hne' (by omega) (wordEquiv_symm heq)).symm

/-! ### Main Forward Classification (`Submission.tex:927-948`) -/

/-- Theorem `thm_main` (`Submission.tex:927-948`):
complete 6-cell classification of distinct insertions `I₁, I₂` (`k₁ ≤ k₂`) into a DOW `w`
yielding equivalent words `w ⋆ I₁ ~ w ⋆ I₂`. -/
theorem thm_main {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hne : ¬ I₁.EqualFor w I₂) (hk : I₁.k ≤ I₂.k)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.len = I₂.len ∧
    (I₁.Nontrivial → I₁.kind = I₂.kind) ∧
    (I₁.Interleaving I₂ ∨ I₁.Nested I₂ ∨ I₁.Sequential I₂) ∧
    (I₁.Interleaving I₂ →
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧
        z₁.length = I₂.k - I₁.k ∧
        z₂.length = I₁.l - I₂.k ∧
        z₃.length = I₂.l - I₁.l ∧
        z₄.length = w.length - (I₂.l - 1) ∧
        (I₁.kind = .rep → I₂.kind = .rep → z₁ = z₃ ∧ IsRepeatWordIn z₁ w) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          I₁.len ∣ z₁.length ∧ 1 ≤ z₁.length / I₁.len ∧
          WordEquiv (z₁ ++ z₃) (interleavingRetWord (z₁.length / I₁.len) I₁.len))) ∧
    (I₁.Nested I₂ →
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧
        z₁.length = I₂.k - I₁.k ∧
        z₂.length = I₂.l - I₂.k ∧
        z₃.length = I₁.l - I₂.l ∧
        z₄.length = w.length - (I₁.l - 1) ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          I₁.len ∣ z₁.length ∧ 1 ≤ z₁.length / I₁.len ∧
          WordEquiv (z₁ ++ z₃) (nestedRepWord (z₁.length / I₁.len) I₁.len)) ∧
        (I₁.kind = .ret → I₂.kind = .ret → z₃ = z₁.reverse ∧ IsReturnWordIn z₁ w)) ∧
    (I₁.Sequential I₂ →
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧
        z₁.length = I₁.l - I₁.k ∧
        z₂.length = I₂.k - I₁.l ∧
        z₃.length = I₂.l - I₂.k ∧
        z₄.length = w.length - (I₂.l - 1) ∧
        z₁.length = z₃.length ∧
        2 * I₁.len ∣ z₂.length ∧ 1 ≤ z₂.length / (2 * I₁.len) ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          WordEquiv (z₁ ++ z₂ ++ z₃)
            (tangledCord .rep I₁.len z₁.length (z₂.length / (2 * I₁.len)))) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          I₁.len ∣ z₁.length ∧
          WordEquiv (z₁ ++ z₂ ++ z₃)
            (tangledCord .ret I₁.len z₁.length (z₂.length / (2 * I₁.len))))) := by
  have hlen : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ heq
  refine ⟨hlen, ?_, insertion_trichotomy h₁ h₂ hne hk heq, ?_, ?_, ?_⟩
  · intro hnt₁
    have hnt₂ : I₂.Nontrivial := by
      rw [insertion_nontrivial_iff] at hnt₁ ⊢; omega
    exact thm_repret hw h₁ h₂ hnt₁ hnt₂ hne heq
  · intro hint
    obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, _, _, _, hrep, hret⟩ :=
      prop_caseA hw h₁ h₂ hint heq
    exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hrep, hret⟩
  · intro hnest
    obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, _, _, _, hret, hrep⟩ :=
      prop_caseB hw h₁ h₂ hnest heq
    exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hrep, hret⟩
  · intro hseq
    obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap, hrep, hret⟩ :=
      prop_caseC2 hw h₁ h₂ hseq heq
    have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
    have hz2_eq : z₂.length = p * (2 * I₁.len) := by
      rw [hz2, hgap]
      calc 2 * p * I₁.len = p * 2 * I₁.len := by rw [Nat.mul_comm 2 p]
        _ = p * (2 * I₁.len) := Nat.mul_assoc p 2 I₁.len
    have hdvd2 : 2 * I₁.len ∣ z₂.length := ⟨p, by rw [hz2_eq, Nat.mul_comm]⟩
    have hdiv_eq : z₂.length / (2 * I₁.len) = p := by
      rw [hz2_eq, Nat.mul_div_cancel p (by omega)]
    refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, hdvd2, ?_, ?_, ?_⟩
    · rw [hdiv_eq]; exact hp
    · rw [hdiv_eq]; exact hrep
    · rw [hdiv_eq]; exact hret

/-! ### Structure of Resulting Words (`Submission.tex:950-967`) -/

private lemma isSOW_append_fresh {w z : List ℕ} {ν : ℕ}
    (hz : IsSOW z) (hsub : ∀ a ∈ z, a ∈ w) :
    IsSOW (z ++ freshSOW w ν) := by
  rw [isSOW_iff] at hz ⊢
  refine ⟨by simp [hz.1], ?_⟩
  rw [List.nodup_append]
  refine ⟨hz.2, freshSOW_nodup w ν, ?_⟩
  intro a ha b hb hab
  exact freshSOW_disjoint w ν hb (hab ▸ hsub a ha)

/-- Remark `rem_struc` (`Submission.tex:950-967`):
for distinct insertions `I₁, I₂` (`k₁ ≤ k₂`) into a DOW `w` yielding equivalent words
`w₁ = w ⋆ I₁ ~ w ⋆ I₂ = w₂`, the resulting words have the 6-cell extended repeat, return,
interleaving, nested, and tangled-cord structure with `u = freshSOW w I₁.len`. -/
theorem rem_struc {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hne : ¬ I₁.EqualFor w I₂) (hk : I₁.k ≤ I₂.k)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    let u := freshSOW w I₁.len
    (I₁.Interleaving I₂ ∨ I₁.Nested I₂ ∨ I₁.Sequential I₂) ∧
    (I₁.Interleaving I₂ →
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧
        z₁.length = I₂.k - I₁.k ∧
        z₂.length = I₁.l - I₂.k ∧
        z₃.length = I₂.l - I₁.l ∧
        z₄.length = w.length - (I₂.l - 1) ∧
        insertWord w I₁ =
          z₀ ++ u ++ z₁ ++ z₂ ++ I₁.kind.applySecond u ++ z₃ ++ z₄ ∧
        insertWord w I₂ =
          z₀ ++ z₁ ++ u ++ z₂ ++ z₃ ++ I₂.kind.applySecond u ++ z₄ ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          z₁ ++ u = z₃ ++ u ∧ IsRepeatWordIn (z₁ ++ u) (insertWord w I₂)) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          WordEquiv (z₁ ++ u ++ z₃ ++ u.reverse)
            (interleavingRetWord (z₁.length / I₁.len + 1) I₁.len))) ∧
    (I₁.Nested I₂ →
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧
        z₁.length = I₂.k - I₁.k ∧
        z₂.length = I₂.l - I₂.k ∧
        z₃.length = I₁.l - I₂.l ∧
        z₄.length = w.length - (I₁.l - 1) ∧
        insertWord w I₁ =
          z₀ ++ u ++ z₁ ++ z₂ ++ z₃ ++ I₁.kind.applySecond u ++ z₄ ∧
        insertWord w I₂ =
          z₀ ++ z₁ ++ u ++ z₂ ++ I₂.kind.applySecond u ++ z₃ ++ z₄ ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          WordEquiv (z₁ ++ u ++ u ++ z₃)
            (nestedRepWord (z₁.length / I₁.len + 1) I₁.len)) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          u.reverse ++ z₃ = (z₁ ++ u).reverse ∧
          IsReturnWordIn (z₁ ++ u) (insertWord w I₂))) ∧
    (I₁.Sequential I₂ →
      ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
        w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
        z₀.length = I₁.k - 1 ∧
        z₁.length = I₁.l - I₁.k ∧
        z₂.length = I₂.k - I₁.l ∧
        z₃.length = I₂.l - I₂.k ∧
        z₄.length = w.length - (I₂.l - 1) ∧
        insertWord w I₁ =
          z₀ ++ u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃ ++ z₄ ∧
        insertWord w I₂ =
          z₀ ++ z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u ++ z₄ ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          WordEquiv (z₁ ++ z₂ ++ u ++ z₃ ++ u)
            (tangledCord .rep I₁.len z₁.length (z₂.length / (2 * I₁.len) + 1))) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          WordEquiv (z₁ ++ z₂ ++ u ++ z₃ ++ u.reverse)
            (tangledCord .ret I₁.len z₁.length (z₂.length / (2 * I₁.len) + 1)))) := by
  dsimp only
  set u := freshSOW w I₁.len
  have hlen : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ heq
  have hu2 : freshSOW w I₂.len = u := by simp [u, hlen]
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_sow : IsSOW u := freshSOW_isSOW w hν
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  rcases insertion_validFor_iff.mp h₁ with ⟨_, hk1, hkl1, hl1⟩
  rcases insertion_validFor_iff.mp h₂ with ⟨_, hk2, hkl2, hl2⟩
  refine ⟨insertion_trichotomy h₁ h₂ hne hk heq, ?_, ?_, ?_⟩
  · intro hint
    obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
        hsow1, hsow3, _, hrep, hret⟩ := prop_caseA hw h₁ h₂ hint heq
    rcases insertion_interleaving_iff.mp hint with ⟨hk12, hk2l1, hl12⟩
    have hw1 : insertWord w I₁ =
        z₀ ++ u ++ z₁ ++ z₂ ++ I₁.kind.applySecond u ++ z₃ ++ z₄ := by
      have hsp : w = z₀ ++ (z₁ ++ z₂) ++ (z₃ ++ z₄) := by simp [hw_eq, List.append_assoc]
      rw [insertWord_eq_of_split hsp hk1 hz0.symm (by simp [hz0, hz1, hz2]; omega) hkl1]
      simp [u, List.append_assoc]
    have hw2 : insertWord w I₂ =
        z₀ ++ z₁ ++ u ++ z₂ ++ z₃ ++ I₂.kind.applySecond u ++ z₄ := by
      have hsp : w = (z₀ ++ z₁) ++ (z₂ ++ z₃) ++ z₄ := by simp [hw_eq, List.append_assoc]
      rw [insertWord_eq_of_split hsp hk2 (by simp [hz0, hz1]; omega)
        (by simp [hz0, hz1, hz2, hz3]; omega) hkl2, hu2]
      simp [List.append_assoc]
    refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hw1, hw2, ?_, ?_⟩
    · intro h1k h2k
      obtain ⟨hz13, _⟩ := hrep h1k h2k
      refine ⟨by rw [hz13], ?_⟩
      rw [isRepeatWordIn_iff]
      refine ⟨isSOW_append_fresh hsow1 (fun a ha => by rw [hw_eq]; simp [ha]), z₀, z₂, z₄, ?_⟩
      rw [hw2, h2k, applySecond_rep, hz13]
      simp [List.append_assoc]
    · intro h1k h2k
      obtain ⟨_, _, hint_eq⟩ := hret h1k h2k
      have hdisj : ∀ a ∈ u, a ∉ z₁ ++ z₃ := fun a ha hmem => by
        rw [List.mem_append] at hmem
        exact freshSOW_disjoint w I₁.len ha (by rw [hw_eq]; rcases hmem with h | h <;> simp [h])
      exact ((interleavingRetWord_half_split hsow1 hsow3 hint_eq).2.2 u hu_sow hu_len hdisj).1
  · intro hnest
    obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
        hsow1, hsow3, _, hret, hrep⟩ := prop_caseB hw h₁ h₂ hnest heq
    rcases insertion_nested_iff.mp hnest with ⟨hk12, hk2l2, hl21⟩
    have hw1 : insertWord w I₁ =
        z₀ ++ u ++ z₁ ++ z₂ ++ z₃ ++ I₁.kind.applySecond u ++ z₄ := by
      have hsp : w = z₀ ++ (z₁ ++ z₂ ++ z₃) ++ z₄ := by simp [hw_eq, List.append_assoc]
      rw [insertWord_eq_of_split hsp hk1 hz0.symm (by simp [hz0, hz1, hz2, hz3]; omega) hkl1]
      simp [u, List.append_assoc]
    have hw2 : insertWord w I₂ =
        z₀ ++ z₁ ++ u ++ z₂ ++ I₂.kind.applySecond u ++ z₃ ++ z₄ := by
      have hsp : w = (z₀ ++ z₁) ++ z₂ ++ (z₃ ++ z₄) := by simp [hw_eq, List.append_assoc]
      rw [insertWord_eq_of_split hsp hk2 (by simp [hz0, hz1]; omega)
        (by simp [hz0, hz1, hz2]; omega) hkl2, hu2]
      simp [List.append_assoc]
    refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hw1, hw2, ?_, ?_⟩
    · intro h1k h2k
      obtain ⟨_, _, hnes_eq⟩ := hrep h1k h2k
      have hdisj : ∀ a ∈ u, a ∉ z₁ ++ z₃ := fun a ha hmem => by
        rw [List.mem_append] at hmem
        exact freshSOW_disjoint w I₁.len ha (by rw [hw_eq]; rcases hmem with h | h <;> simp [h])
      exact ((nestedRepWord_half_split hsow1 hsow3 hnes_eq).2.2 u hu_sow hu_len hdisj).1
    · intro h1k h2k
      obtain ⟨hz3_rev, _⟩ := hret h1k h2k
      have hrev_eq : u.reverse ++ z₃ = (z₁ ++ u).reverse := by
        rw [hz3_rev, List.reverse_append]
      refine ⟨hrev_eq, ?_⟩
      rw [isReturnWordIn_iff]
      refine ⟨isSOW_append_fresh hsow1 (fun a ha => by rw [hw_eq]; simp [ha]), z₀, z₂, z₄, ?_⟩
      rw [hw2, h2k, applySecond_ret, List.reverse_append, ← hz3_rev]
      simp [List.append_assoc]
  · intro hseq
    obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap, hrep, hret⟩ :=
      prop_caseC2 hw h₁ h₂ hseq heq
    rcases insertion_sequential_iff.mp hseq with ⟨_, hl1k2, _⟩
    have hw1 : insertWord w I₁ =
        z₀ ++ u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃ ++ z₄ := by
      have hsp : w = z₀ ++ z₁ ++ (z₂ ++ z₃ ++ z₄) := by simp [hw_eq, List.append_assoc]
      rw [insertWord_eq_of_split hsp hk1 hz0.symm (by simp [hz0, hz1]; omega) hkl1]
      simp [u, List.append_assoc]
    have hw2 : insertWord w I₂ =
        z₀ ++ z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u ++ z₄ := by
      have hsp : w = (z₀ ++ z₁ ++ z₂) ++ z₃ ++ z₄ := by simp [hw_eq, List.append_assoc]
      rw [insertWord_eq_of_split hsp hk2 (by simp [hz0, hz1, hz2]; omega)
        (by simp [hz0, hz1, hz2, hz3]; omega) hkl2, hu2]
    have hz2_eq : z₂.length = p * (2 * I₁.len) := by
      rw [hz2, hgap]
      calc 2 * p * I₁.len = p * 2 * I₁.len := by rw [Nat.mul_comm 2 p]
        _ = p * (2 * I₁.len) := Nat.mul_assoc p 2 I₁.len
    have hdiv_eq : z₂.length / (2 * I₁.len) = p := by
      rw [hz2_eq, Nat.mul_div_cancel p (by omega)]
    have hdisj : ∀ a ∈ u, a ∉ (z₁ ++ z₂) ++ z₃ := fun a ha hmem => by
      simp only [List.mem_append] at hmem
      exact freshSOW_disjoint w I₁.len ha (by
        rw [hw_eq]
        rcases hmem with (h | h) | h <;> simp [h])
    refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hw1, hw2, ?_, ?_⟩
    · intro h1k h2k
      rw [hdiv_eq]
      have htc := hrep h1k h2k
      have hstep := tangledCord_step_equiv (σ := .rep) (ν := I₁.len) (m := z₁.length) (j := p)
        (A := z₁ ++ z₂) (B := z₃) (y := u)
        hν (fun h => by cases h) htc hz13.symm hu_sow hu_len hdisj
      simpa [applySecond_rep, List.append_assoc] using hstep
    · intro h1k h2k
      rw [hdiv_eq]
      obtain ⟨hdvd, htc⟩ := hret h1k h2k
      have hstep := tangledCord_step_equiv (σ := .ret) (ν := I₁.len) (m := z₁.length) (j := p)
        (A := z₁ ++ z₂) (B := z₃) (y := u)
        hν (fun _ => hdvd) htc hz13.symm hu_sow hu_len hdisj
      simpa [applySecond_ret, List.append_assoc] using hstep

end

end Papers.arxiv_1811_11739
