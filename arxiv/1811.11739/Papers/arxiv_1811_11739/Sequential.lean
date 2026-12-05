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
public import «Papers».arxiv_1811_11739.SequentialBase

/-!
# Section 3.2 (Part 1): Sequential Insertions and Proposition `prop_caseC2`

Formalizes the remainder of Section 3.2 (lines 437–735) of Cruz, Ferrari, Jonoska, Nabergall,
and Saito, *Insertions Yielding Equivalent Double Occurrence Words* (`arXiv:1811.11739`), building
on `SequentialBase` under standard Lean axioms:

- Unified block decomposition for sequential insertions with `k₁ < ℓ₁` (`sequential_rep_structure`,
  `sequential_ret_structure`).
- Nontrivial kind-matching for sequential insertions (`sequential_same_kind_of_nontrivial`), used
  both in `prop_caseC2` and for the sequential case of Theorem `thm_repret`.
- Proposition `prop_caseC2` (`Submission.tex:545-548`): full characterization of sequential
  insertions yielding equivalent DOWs in terms of tangled cords `T_ρ(ν, q, p)` and `T_τ(ν, q, p)`.
- Concrete examples `ex_tc` (`Submission.tex:484-498`) and `ex_c` (`Submission.tex:723-734`).
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Auxiliary List and Iteration Helpers -/

private lemma map_iter_map {α : Type*} (f : Equiv.Perm α) (l : List α) (k : ℕ) :
    (l.map (f^[k])).map f = l.map (f^[k + 1]) := by
  rw [List.map_map]
  congr 1; funext a; exact (Function.iterate_succ_apply' f k a).symm

private lemma map_iter_map_iter {α : Type*} (f : Equiv.Perm α) (l : List α) (j k : ℕ) :
    (l.map (f^[j])).map (f^[k]) = l.map (f^[j + k]) := by
  rw [List.map_map]
  congr 1; funext a
  rw [Function.comp_apply, ← Function.iterate_add_apply, Nat.add_comm]

private lemma flatMap_iter_length {α : Type*} (f : Equiv.Perm α) (s : List α) (a n : ℕ) :
    ((List.range' a n).flatMap (fun i => s.map (f^[i]))).length = n * s.length := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map, ih,
      Nat.add_comm, ← Nat.succ_mul]

private lemma wordEquiv_repeatWordStd_of_nodup {u : List ℕ} (hnd : u.Nodup) :
    WordEquiv (u ++ u) (repeatWordStd u.length) := by
  rw [repeatWordStd_def]
  let g : ℕ → ℕ := fun a => u.idxOf a
  have hgu : u.map g = List.range u.length := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, g]
    exact List.Nodup.idxOf_getElem hnd i (by simpa using hi1)
  refine wordEquiv_of_map_inj g ?_ (by simp [List.map_append, hgu])
  intro a ha b hb hab
  have ha' : a ∈ u := by simpa using ha
  have hb' : b ∈ u := by simpa using hb
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha'
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb'
  have h1 : g u[ia] = ia := List.Nodup.idxOf_getElem hnd ia hia
  have h2 : g u[ib] = ib := List.Nodup.idxOf_getElem hnd ib hib
  have : ia = ib := by rw [← h1, ← h2]; exact hab
  subst this; rfl

private lemma wordEquiv_interleavingRetWord {f : Equiv.Perm ℕ} {u : List ℕ} {h : ℕ}
    (hnd : ((List.range' 1 h).flatMap (fun i => u.map (f^[i]))).Nodup) :
    WordEquiv
      ((List.range' 1 h).flatMap (fun i => u.map (f^[i])) ++
        (List.range' 1 h).flatMap (fun i => u.reverse.map (f^[i])))
      (interleavingRetWord h u.length) := by
  set L := (List.range' 1 h).flatMap (fun i => u.map (f^[i]))
  have hL_len : L.length = h * u.length := flatMap_iter_length f u 1 h
  let g : ℕ → ℕ := fun a => L.idxOf a
  have hblock : ∀ j < h, (u.map (f^[j + 1])).map g = List.range' (j * u.length) u.length := by
    intro j hj
    have hsplit : L = (List.range' 1 j).flatMap (fun i => u.map (f^[i])) ++
        u.map (f^[j + 1]) ++
        (List.range' (j + 2) (h - 1 - j)).flatMap (fun i => u.map (f^[i])) := by
      have hr : List.range' 1 h =
          List.range' 1 j ++ [j + 1] ++ List.range' (j + 2) (h - 1 - j) := by
        have h1 : List.range' 1 (j + 1) = List.range' 1 j ++ [j + 1] := by
          rw [List.range'_concat]; simp [Nat.add_comm]
        have h2 : List.range' 1 h =
            List.range' 1 (j + 1) ++ List.range' (j + 2) (h - 1 - j) := by
          have := List.range'_append (s := 1) (m := j + 1) (n := h - 1 - j) (step := 1)
          have heq1 : j + 1 + (h - 1 - j) = h := by omega
          have heq2 : 1 + 1 * (j + 1) = j + 2 := by omega
          rw [heq1, heq2] at this
          exact this.symm
        rw [h2, h1]
      simp only [L, hr, List.flatMap_append, List.flatMap_singleton]
    have hpref_len : ((List.range' 1 j).flatMap (fun i => u.map (f^[i]))).length = j * u.length :=
      flatMap_iter_length f u 1 j
    apply List.ext_getElem (by simp)
    intro r hr1 hr2
    simp only [List.getElem_map, List.getElem_range', g]
    have hr : r < u.length := by simpa using hr1
    have hidx_lt : j * u.length + r < L.length := by
      rw [hL_len]
      have : (j + 1) * u.length ≤ h * u.length := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    have hget : L[j * u.length + r]'hidx_lt = (u.map (f^[j + 1]))[r]'(by simp [hr]) := by
      have hopt : L[j * u.length + r]? = some ((u.map (f^[j + 1]))[r]'(by simp [hr])) := by
        conv_lhs => rw [hsplit]
        rw [List.append_assoc, List.getElem?_append_right (by omega), hpref_len]
        have hsub : j * u.length + r - j * u.length = r := by omega
        rw [hsub, List.getElem?_append_left (by simp [hr]), List.getElem?_eq_getElem (by simp [hr])]
      rw [List.getElem?_eq_getElem hidx_lt, Option.some.injEq] at hopt
      exact hopt
    have hidx := List.Nodup.idxOf_getElem hnd (j * u.length + r) hidx_lt
    rw [hget] at hidx
    simpa using hidx
  have hmap1 : L.map g = (List.range h).flatMap (fun i => List.range' (i * u.length) u.length) := by
    have hr : List.range' 1 h = (List.range h).map (· + 1) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp [Nat.add_comm]
    simp only [L, hr, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro j hj
    exact hblock j (List.mem_range.mp hj)
  have hmap2 : ((List.range' 1 h).flatMap (fun i => u.reverse.map (f^[i]))).map g =
      (List.range h).flatMap (fun i => (List.range' (i * u.length) u.length).reverse) := by
    have hr : List.range' 1 h = (List.range h).map (· + 1) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp [Nat.add_comm]
    simp only [hr, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro j hj
    rw [List.map_reverse, List.map_reverse, hblock j (List.mem_range.mp hj)]
  rw [interleavingRetWord_def]
  refine wordEquiv_of_map_inj g ?_ (by rw [List.map_append, hmap1, hmap2])
  intro a ha b hb hab
  have hmemL : ∀ x ∈ L ++ (List.range' 1 h).flatMap (fun i => u.reverse.map (f^[i])), x ∈ L := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact h1
    · rw [List.mem_flatMap] at h2 ⊢
      rcases h2 with ⟨i, hi, hxi⟩
      refine ⟨i, hi, ?_⟩
      rw [List.mem_map] at hxi ⊢
      rcases hxi with ⟨c, hc, rfl⟩
      exact ⟨c, List.mem_reverse.mp hc, rfl⟩
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem (hmemL a ha)
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem (hmemL b hb)
  have h1 : g L[ia] = ia := List.Nodup.idxOf_getElem hnd ia hia
  have h2 : g L[ib] = ib := List.Nodup.idxOf_getElem hnd ib hib
  have : ia = ib := by rw [← h1, ← h2]; exact hab
  subst this; rfl

/-! ### Unified Core Decomposition for Non-Empty `z₁` (`k₁ < ℓ₁`) -/

/-- Core block decomposition for sequential insertions with `k₁ < ℓ₁` (`z₁ ≠ []`), valid for all
combinations of insertion kinds `I₁.kind` and `I₂.kind`. -/
private lemma sequential_nonzero_core {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hk1l1 : I₁.k < I₁.l)
    (hf : (insertWord w I₁).map f = insertWord w I₂) :
    let u := freshSOW w I₁.len
    let u₁' := I₁.kind.applySecond u
    let u₂' := I₂.kind.applySecond u
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₁.l - I₁.k ∧
      z₂.length = I₂.k - I₁.l ∧
      z₃.length = I₂.l - I₂.k ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      IsDOW (z₁ ++ z₂ ++ z₃) ∧
      (∀ a ∈ u, a ∉ z₁ ++ z₂ ++ z₃) ∧
      ∃ (h p : ℕ) (v₁ v₂ y₁ : List ℕ),
        1 ≤ h ∧ 1 ≤ p ∧
        u = v₁ ++ v₂ ∧ v₁ ≠ [] ∧
        z₁.length = (h - 1) * I₁.len + v₁.length ∧
        z₂.length = 2 * p * I₁.len ∧
        (u ++ z₁).map f = z₁ ++ y₁ ∧
        z₁ = (List.range' 1 (h - 1)).flatMap (fun i => u.map (f^[i])) ++ v₁.map (f^[h]) ∧
        y₁ = v₂.map (f^[h]) ++ v₁.map (f^[h + 1]) ∧
        z₂ = (List.range p).flatMap (fun i => y₁.map (f^[i]) ++ u₁'.map (f^[i + 1])) ∧
        y₁.map (f^[p]) = u ∧
        (u₁'.map (f^[p]) ++ z₃).map f = z₃ ++ u₂' ∧
        (∀ a ∈ v₁, ∀ k, 1 ≤ k → k ≤ h + p → (f^[k]) a ∈ z₁ ++ z₂) ∧
        (∀ a ∈ v₂, ∀ k, 1 ≤ k → k ≤ h + p - 1 → (f^[k]) a ∈ z₁ ++ z₂) := by
  have heq : WordEquiv (insertWord w I₁) (insertWord w I₂) := wordEquiv_iff.mpr ⟨f, hf⟩
  have hz2_ge : I₁.len ≤ I₂.k - I₁.l := lem_z3 hw h₁ h₂ hseq heq
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, _, _, hfmid, hdow_mid⟩ :=
    sequential_five_split hw h₁ h₂ hseq hf
  set u := freshSOW w I₁.len
  set u₁' := I₁.kind.applySecond u
  set u₂' := I₂.kind.applySecond u
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu1_len : u₁'.length = I₁.len := by simp [u₁', hu_len]
  have hu2_len : u₂'.length = I₁.len := by simp [u₂', hu_len]
  have hu_nodup : u.Nodup := freshSOW_nodup w I₁.len
  have hu_ne : u ≠ [] := (isSOW_iff.mp (freshSOW_isSOW w hν)).1
  have hz1_ne : z₁ ≠ [] := by intro h; simp [h] at hz1; omega
  have hdisj : ∀ a ∈ u, a ∉ z₁ ++ z₂ ++ z₃ := by
    intro a ha hmem
    apply freshSOW_disjoint w I₁.len ha
    rw [hw_eq]
    simp only [List.mem_append] at hmem ⊢
    tauto
  -- Split `z₂ = y₁ ++ z₂'` with `|y₁| = I₁.len`.
  set y₁ := z₂.take I₁.len
  set z₂' := z₂.drop I₁.len
  have hz2_split : z₂ = y₁ ++ z₂' := (List.take_append_drop I₁.len z₂).symm
  have hy1_len : y₁.length = I₁.len := by simp [y₁]; omega
  have hsplit_mid : ((u ++ z₁) ++ (u₁' ++ y₁ ++ z₂' ++ z₃)).map f =
      (z₁ ++ y₁) ++ (z₂' ++ u ++ z₃ ++ u₂') := by
    have h1 : u ++ z₁ ++ u₁' ++ z₂ ++ z₃ = (u ++ z₁) ++ (u₁' ++ y₁ ++ z₂' ++ z₃) := by
      conv_lhs => rw [hz2_split]
      simp [List.append_assoc]
    have h2 : z₁ ++ z₂ ++ u ++ z₃ ++ u₂' = (z₁ ++ y₁) ++ (z₂' ++ u ++ z₃ ++ u₂') := by
      conv_lhs => rw [hz2_split]
      simp [List.append_assoc]
    rw [← h1, ← h2]; exact hfmid
  rw [List.map_append] at hsplit_mid
  have huz1 : (u ++ z₁).map f = z₁ ++ y₁ :=
    List.append_inj_left hsplit_mid (by simp [hu_len, hy1_len]; omega)
  have hrem_mid : (u₁' ++ y₁ ++ z₂' ++ z₃).map f = z₂' ++ u ++ z₃ ++ u₂' :=
    List.append_inj_right hsplit_mid (by simp [hu_len, hy1_len]; omega)
  -- Apply `lem_L_S` to `(u ++ z₁).map f = z₁ ++ y₁`.
  obtain ⟨v₁, v₂, hu_eq, hv1_ne, hv1_len, hz1_eq, hy1_eq⟩ := lem_L_S hu_ne hz1_ne huz1
  set h := (z₁.length + u.length - 1) / u.length
  have hh_pos : 1 ≤ h := by
    have : u.length ≤ z₁.length + u.length - 1 := by
      have := List.length_pos_of_ne_nil hz1_ne; omega
    exact Nat.div_pos this (by omega)
  have hz1_len_form : z₁.length = (h - 1) * I₁.len + v₁.length := by
    have := congrArg List.length hz1_eq
    rw [List.length_append, List.length_map, flatMap_iter_length, hu_len] at this
    exact this
  -- Show `z₂' ≠ []`.
  have hz2'_ne : z₂' ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil, List.nil_append] at hrem_mid
    have htake : (u₁' ++ y₁ ++ z₃).take I₁.len = u₁' := by
      rw [List.append_assoc, ← hu1_len, List.take_left]
    have hrhs : (u ++ z₃ ++ u₂').take I₁.len = u := by
      rw [List.append_assoc, ← hu_len, List.take_left]
    have hu1_map : u₁'.map f = u := by
      have := congrArg (List.take I₁.len) hrem_mid
      rw [← List.map_take, htake, hrhs] at this
      exact this
    have hu_pos : 0 < u.length := by omega
    set a := u[0]'hu_pos
    have ha_u : a ∈ u := List.getElem_mem hu_pos
    have hfa_z1y1 : f a ∈ z₁ ++ y₁ := by
      rw [← huz1]
      exact List.mem_map_of_mem (List.mem_append_left _ ha_u)
    have hfa_u : f a ∈ u := by
      rw [← hu1_map]
      exact List.mem_map_of_mem ((applySecond_mem _ _ _).mpr ha_u)
    have hfa_mid : f a ∈ z₁ ++ z₂ ++ z₃ := by
      rcases List.mem_append.mp hfa_z1y1 with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_left _
          (List.mem_append_right _ (hz2_split ▸ List.mem_append_left _ h2))
    exact hdisj _ hfa_u hfa_mid
  -- Apply `lem_L_S` to `S = u₁' ++ y₁` and `z₂'`.
  set S := u₁' ++ y₁
  set T := (u ++ z₃ ++ u₂').take (2 * I₁.len)
  have hS_len : S.length = 2 * I₁.len := by simp [S, hu1_len, hy1_len]; omega
  have hS_ne : S ≠ [] := by intro h0; simp [h0] at hS_len; omega
  have hT_len : T.length = 2 * I₁.len := by simp [T, hu_len, hu2_len]; omega
  have hshift2 : (S ++ z₂').map f = z₂' ++ T := by
    have hmid' : (S ++ z₂' ++ z₃).map f = z₂' ++ (u ++ z₃ ++ u₂') := by
      simpa [S, List.append_assoc] using hrem_mid
    have htd : u ++ z₃ ++ u₂' = T ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len) :=
      (List.take_append_drop (2 * I₁.len) (u ++ z₃ ++ u₂')).symm
    have h1 : (S ++ z₂').map f ++ z₃.map f =
        (z₂' ++ T) ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len) := by
      calc (S ++ z₂').map f ++ z₃.map f
          = (S ++ z₂' ++ z₃).map f := (List.map_append).symm
        _ = z₂' ++ (u ++ z₃ ++ u₂') := hmid'
        _ = z₂' ++ (T ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len)) := congrArg (z₂' ++ ·) htd
        _ = (z₂' ++ T) ++ (u ++ z₃ ++ u₂').drop (2 * I₁.len) := (List.append_assoc _ _ _).symm
    exact List.append_inj_left h1 (by simp [hS_len, hT_len]; omega)
  obtain ⟨s₁, s₂, hS_eq, hs1_ne, hs1_len, hz2'_eq, hT_eq⟩ := lem_L_S hS_ne hz2'_ne hshift2
  set p := (z₂'.length + S.length - 1) / S.length
  have hp_pos : 1 ≤ p := by
    have : S.length ≤ z₂'.length + S.length - 1 := by
      have := List.length_pos_of_ne_nil hz2'_ne; omega
    exact Nat.div_pos this (by omega)
  have hs1_pos : 1 ≤ s₁.length := List.length_pos_of_ne_nil hs1_ne
  have hs1_le : s₁.length ≤ 2 * I₁.len := by
    have := congrArg List.length hS_eq; simp [hS_len] at this; omega
  have hs2_len : s₂.length = 2 * I₁.len - s₁.length := by
    have := congrArg List.length hS_eq; simp [hS_len] at this; omega
  have hu_pref_T : T.take I₁.len = u := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [List.append_assoc, ← hu_len, List.take_left]
  -- Key `f`-iterate containment in `z₁ ++ z₂`.
  have hy1_iter_mem : ∀ j < p, ∀ x ∈ y₁, (f^[j]) x ∈ z₂ := by
    intro j hj x hx
    rw [hz2_split]
    cases j with
    | zero => exact List.mem_append_left _ hx
    | succ j' =>
      apply List.mem_append_right
      rw [hz2'_eq]
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨j' + 1, ?_, ?_⟩
      · rw [List.mem_range']; exact ⟨j', by omega, by omega⟩
      · exact List.mem_map_of_mem (List.mem_append_right _ hx)
  have hv1_iter : ∀ a ∈ v₁, ∀ k, 1 ≤ k → k ≤ h + p → (f^[k]) a ∈ z₁ ++ z₂ := by
    intro a hav1 k hk1 hk2
    by_cases hkh : k < h
    · apply List.mem_append_left
      rw [hz1_eq]
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨k, ?_, ?_⟩
      · rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩
      · exact List.mem_map_of_mem (hu_eq ▸ List.mem_append_left _ hav1)
    · by_cases hkeq : k = h
      · subst hkeq
        apply List.mem_append_left
        rw [hz1_eq]
        exact List.mem_append_right _ (List.mem_map_of_mem hav1)
      · apply List.mem_append_right
        have hmem_y1 : (f^[h + 1]) a ∈ y₁ := by
          rw [hy1_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hav1)
        have hfk : (f^[k]) a = (f^[k - (h + 1)]) ((f^[h + 1]) a) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hfk]
        exact hy1_iter_mem (k - (h + 1)) (by omega) _ hmem_y1
  have hv2_iter : ∀ a ∈ v₂, ∀ k, 1 ≤ k → k ≤ h + p - 1 → (f^[k]) a ∈ z₁ ++ z₂ := by
    intro a hav2 k hk1 hk2
    by_cases hkh : k < h
    · apply List.mem_append_left
      rw [hz1_eq]
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨k, ?_, ?_⟩
      · rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩
      · exact List.mem_map_of_mem (hu_eq ▸ List.mem_append_right _ hav2)
    · apply List.mem_append_right
      have hmem_y1 : (f^[h]) a ∈ y₁ := by
        rw [hy1_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hav2)
      have hfk : (f^[k]) a = (f^[k - h]) ((f^[h]) a) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [hfk]
      exact hy1_iter_mem (k - h) (by omega) _ hmem_y1
  have hu_iter_p : ∀ a ∈ u, ∀ k, 1 ≤ k → k ≤ p → (f^[k]) a ∈ z₁ ++ z₂ := by
    intro a hau k hk1 hk2
    rw [hu_eq] at hau
    rcases List.mem_append.mp hau with h1 | h2
    · exact hv1_iter a h1 k hk1 (by omega)
    · exact hv2_iter a h2 k hk1 (by omega)
  -- Rule out `s₁.length < I₁.len`.
  have hnot_lt : ¬ s₁.length < I₁.len := by
    intro hlt
    have hs2_drop : s₂ = u₁'.drop s₁.length ++ y₁ := by
      have h1 := congrArg (List.drop s₁.length) hS_eq
      rw [List.drop_left] at h1
      have h2 : S.drop s₁.length = u₁'.drop s₁.length ++ y₁ :=
        List.drop_append_of_le_length (by omega)
      exact h1.symm.trans h2
    have hdrop_pos : 0 < (u₁'.drop s₁.length).length := by simp [hu1_len]; omega
    set b := (u₁'.drop s₁.length)[0]'hdrop_pos
    have hb_u : b ∈ u :=
      (applySecond_mem _ _ _).mp (List.mem_of_mem_drop (List.getElem_mem hdrop_pos))
    have hfb_z12 : (f^[p]) b ∈ z₁ ++ z₂ := hu_iter_p b hb_u p hp_pos (le_refl p)
    have hfb_u : (f^[p]) b ∈ u := by
      have hs2_0 : s₂[0]? = some b := by
        rw [hs2_drop, List.getElem?_append_left hdrop_pos, List.getElem?_eq_getElem hdrop_pos]
      have hT0 : T[0]? = some ((f^[p]) b) := by
        rw [hT_eq, List.getElem?_append_left (by simp; omega), List.getElem?_map, hs2_0]; rfl
      have hu0 : u[0]? = some ((f^[p]) b) := by
        rw [← hu_pref_T, List.getElem?_take_of_lt (by omega), hT0]
      exact List.mem_of_getElem? hu0
    exact hdisj _ hfb_u (List.mem_append_left _ hfb_z12)
  -- Rule out `I₁.len < s₁.length`.
  have hnot_gt : ¬ I₁.len < s₁.length := by
    intro hgt
    set ya := y₁.take (s₁.length - I₁.len)
    set yb := y₁.drop (s₁.length - I₁.len)
    have hya_pos : 0 < ya.length := by simp [ya, hy1_len]; omega
    have hyb_lt : yb.length < I₁.len := by simp [yb, hy1_len]; omega
    have hs1_split : s₁ = u₁' ++ ya := by
      have h1 : S.take s₁.length = s₁ := by rw [hS_eq, List.take_left]
      have h2 : S.take s₁.length = u₁' ++ ya := by
        simp only [S]
        rw [List.take_append, hu1_len, List.take_of_length_le (by omega)]
      exact h1.symm.trans h2
    have hs2_eq : s₂ = yb := by
      have h1 : S.drop s₁.length = s₂ := by rw [hS_eq, List.drop_left]
      have h2 : S.drop s₁.length = yb := by
        simp only [S]
        rw [List.drop_append, hu1_len, List.drop_of_length_le (by omega), List.nil_append]
      exact h1.symm.trans h2
    have hu_form : u = yb.map (f^[p]) ++ (u₁'.take ya.length).map (f^[p + 1]) := by
      have h1 := congrArg (List.take I₁.len) hT_eq
      rw [hu_pref_T, hs2_eq, hs1_split, List.map_append, List.take_append] at h1
      have hlen_yb : (yb.map (f^[p])).length = I₁.len - ya.length := by
        simp [yb, ya, hy1_len]; omega
      rw [hlen_yb, List.take_of_length_le (by simp [yb, hy1_len])] at h1
      have hsub : I₁.len - (I₁.len - ya.length) = ya.length := by
        simp only [ya, List.length_take, hy1_len]; omega
      rw [hsub, List.take_append_of_le_length (by simp [hu1_len, ya, hy1_len]),
        ← List.map_take] at h1
      exact h1
    -- Any `a ∈ u₁'.take ya.length` has `f^[p + 1] a ∈ u`.
    have hmem_p1_u : ∀ a ∈ u₁'.take ya.length, (f^[p + 1]) a ∈ u := by
      intro a ha
      rw [hu_form]
      exact List.mem_append_right _ (List.mem_map_of_mem ha)
    by_cases hh2 : 2 ≤ h
    · set a := (u₁'.take ya.length)[0]'(by simp [hu1_len]; omega)
      have ha_take : a ∈ u₁'.take ya.length := List.getElem_mem _
      have ha_u : a ∈ u := (applySecond_mem _ _ _).mp (List.mem_of_mem_take ha_take)
      have hfa_u : (f^[p + 1]) a ∈ u := hmem_p1_u a ha_take
      have hfa_z12 : (f^[p + 1]) a ∈ z₁ ++ z₂ := by
        rw [hu_eq] at ha_u
        rcases List.mem_append.mp ha_u with h1 | h2
        · exact hv1_iter a h1 (p + 1) (by omega) (by omega)
        · exact hv2_iter a h2 (p + 1) (by omega) (by omega)
      exact hdisj _ hfa_u (List.mem_append_left _ hfa_z12)
    · have hh1 : h = 1 := by omega
      have hv1_pos : 0 < v₁.length := List.length_pos_of_ne_nil hv1_ne
      have hya_len : ya.length = s₁.length - I₁.len := by simp [ya, hy1_len]; omega
      cases hk_kind : I₁.kind with
      | rep =>
        have hu1_eq : u₁' = u := by simp [u₁', hk_kind]
        set a := v₁[0]'hv1_pos
        have ha_v1 : a ∈ v₁ := List.getElem_mem hv1_pos
        have ha_take : a ∈ u₁'.take ya.length := by
          have hlt' : 0 < (u₁'.take ya.length).length := by simp [hu1_len]; omega
          have hget : (u₁'.take ya.length)[0]'hlt' = a := by
            rw [List.getElem_take]
            have : u₁'[0]'(by omega) = v₁[0]'hv1_pos := by
              have ho : u₁'[0]? = some (v₁[0]'hv1_pos) := by
                rw [hu1_eq, hu_eq, List.getElem?_append_left hv1_pos,
                  List.getElem?_eq_getElem hv1_pos]
              rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ho
              exact ho
            exact this
          exact hget ▸ List.getElem_mem hlt'
        exact hdisj _ (hmem_p1_u a ha_take)
          (List.mem_append_left _ (hv1_iter a ha_v1 (p + 1) (by omega) (by omega)))
      | ret =>
        have hu1_eq : u₁' = u.reverse := by simp [u₁', hk_kind]
        have hu1_rev : u₁' = v₂.reverse ++ v₁.reverse := by
          rw [hu1_eq, hu_eq, List.reverse_append]
        by_cases hyav2 : v₂.length < ya.length
        · set a := v₁.reverse[0]'(by simp; omega)
          have ha_v1 : a ∈ v₁ := List.mem_reverse.mp (List.getElem_mem _)
          have ha_take : a ∈ u₁'.take ya.length := by
            rw [hu1_rev, List.take_append, List.take_of_length_le (by simp; omega)]
            apply List.mem_append_right
            have hlt' : 0 < (v₁.reverse.take (ya.length - v₂.reverse.length)).length := by
              simp; omega
            have hget : (v₁.reverse.take (ya.length - v₂.reverse.length))[0]'hlt' = a := by
              rw [List.getElem_take]
            exact hget ▸ List.getElem_mem hlt'
          exact hdisj _ (hmem_p1_u a ha_take)
            (List.mem_append_left _ (hv1_iter a ha_v1 (p + 1) (by omega) (by omega)))
        · have hyav2_le : ya.length ≤ v₂.length := Nat.le_of_not_lt hyav2
          have hv2_pos : 0 < v₂.length := by omega
          have hy1_h1 : y₁ = v₂.map f ++ v₁.map (f^[2]) := by
            simpa [hh1] using hy1_eq
          by_cases hlt_v2 : ya.length < v₂.length
          · -- The last element `b` of `v₂` appears in both `yb` (mapped by `f^[p]`) and
            -- `u₁'.take ya.length` (mapped by `f^[p + 1]`), contradicting `u.Nodup`.
            set b := v₂[v₂.length - 1]'(by omega)
            have hfb_in_left : (f^[p + 1]) b ∈ yb.map (f^[p]) := by
              have hyb_form : yb = (v₂.drop ya.length).map f ++ v₁.map (f^[2]) := by
                simp only [yb, ← hya_len]
                rw [hy1_h1, List.drop_append_of_le_length (by simp; omega), List.map_drop]
              have hfb_yb : f b ∈ yb := by
                rw [hyb_form]
                apply List.mem_append_left
                apply List.mem_map_of_mem
                have hlt' : v₂.length - 1 - ya.length < (v₂.drop ya.length).length := by
                  simp; omega
                have hget : (v₂.drop ya.length)[v₂.length - 1 - ya.length]'hlt' = b := by
                  rw [List.getElem_drop]; congr 1; omega
                exact hget ▸ List.getElem_mem hlt'
              have hiter : (f^[p + 1]) b = (f^[p]) (f b) := Function.iterate_succ_apply f p b
              rw [hiter]
              exact List.mem_map_of_mem hfb_yb
            have hfb_in_right : (f^[p + 1]) b ∈ (u₁'.take ya.length).map (f^[p + 1]) := by
              apply List.mem_map_of_mem
              rw [hu1_rev, List.take_append_of_le_length (by simp; omega)]
              have hlt' : 0 < (v₂.reverse.take ya.length).length := by simp; omega
              have hget : (v₂.reverse.take ya.length)[0]'hlt' = b := by
                rw [List.getElem_take, List.getElem_reverse]; simp [b]
              exact hget ▸ List.getElem_mem hlt'
            have hnd := hu_nodup
            rw [hu_form] at hnd
            exact (List.nodup_append.mp hnd).2.2 _ hfb_in_left _ hfb_in_right rfl
          · have hya_eq_v2 : ya.length = v₂.length := by omega
            set b := v₂[v₂.length - 1]'(by omega)
            have hya_eq : ya = v₂.map f := by
              have hlen_sub : s₁.length - I₁.len = v₂.length := by omega
              simp only [ya, hlen_sub]
              rw [hy1_h1, List.take_append_of_le_length (by simp),
                List.take_of_length_le (by simp)]
            have hfb_z2 : (f^[p + 1]) b ∈ z₂ := by
              rw [hz2_split]
              apply List.mem_append_right
              have hmem_s1 : f b ∈ s₁ := by
                rw [hs1_split, hya_eq]
                exact List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _))
              have hiter : (f^[p + 1]) b = (f^[p]) (f b) := Function.iterate_succ_apply f p b
              rw [hiter, hz2'_eq]
              exact List.mem_append_right _ (List.mem_map_of_mem hmem_s1)
            have hfb_u : (f^[p + 1]) b ∈ u := by
              apply hmem_p1_u b
              rw [hu1_rev, List.take_append_of_le_length (by simp; omega)]
              have hlt' : 0 < (v₂.reverse.take ya.length).length := by simp; omega
              have hget : (v₂.reverse.take ya.length)[0]'hlt' = b := by
                rw [List.getElem_take, List.getElem_reverse]; simp [b]
              exact hget ▸ List.getElem_mem hlt'
            exact hdisj _ hfb_u (List.mem_append_left _ (List.mem_append_right _ hfb_z2))
  -- Therefore `s₁.length = I₁.len`, so `s₁ = u₁'` and `s₂ = y₁`.
  have hs1_eq_len : s₁.length = I₁.len := by omega
  have hs1_eq : s₁ = u₁' := by
    have h1 : S.take I₁.len = s₁ := by
      rw [hS_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : S.take I₁.len = u₁' := by simp only [S]; rw [← hu1_len, List.take_left]
    exact h1.symm.trans h2
  have hs2_eq : s₂ = y₁ := by
    have h1 : S.drop I₁.len = s₂ := by
      rw [hS_eq, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    have h2 : S.drop I₁.len = y₁ := by simp only [S]; rw [← hu1_len, List.drop_left]
    exact h1.symm.trans h2
  have hz2_len_form : z₂.length = 2 * p * I₁.len := by
    have h1 := congrArg List.length hz2'_eq
    rw [List.length_append, List.length_map, flatMap_iter_length, hS_len, hs1_eq_len] at h1
    have h2 : z₂.length = I₁.len + z₂'.length := by
      rw [hz2_split, List.length_append, hy1_len]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hpk : p = k + 1 := hk
    rw [hpk, Nat.add_sub_cancel] at h1
    rw [hpk]
    have hmul : k * (2 * I₁.len) + 2 * I₁.len = 2 * (k + 1) * I₁.len := by
      rw [Nat.mul_comm k (2 * I₁.len), ← Nat.mul_succ, Nat.mul_assoc,
        Nat.mul_comm I₁.len (k + 1), ← Nat.mul_assoc]
    omega
  have hz2_form : z₂ = (List.range p).flatMap (fun i => y₁.map (f^[i]) ++ u₁'.map (f^[i + 1])) := by
    have hgen : ∀ n, y₁ ++ (List.range' 1 n).flatMap (fun i => (u₁' ++ y₁).map (f^[i])) ++
        u₁'.map (f^[n + 1]) =
        (List.range (n + 1)).flatMap (fun i => y₁.map (f^[i]) ++ u₁'.map (f^[i + 1])) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hr1 : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
          rw [List.range'_concat]; simp [Nat.add_comm]
        rw [hr1, List.flatMap_append, List.flatMap_singleton, List.map_append,
          List.range_succ, List.flatMap_append, List.flatMap_singleton, ← ih]
        simp [List.append_assoc]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [hz2_split, hz2'_eq, hs1_eq, hk, Nat.succ_sub_one]
    simpa [S, List.append_assoc] using hgen k
  have hT_full : T = y₁.map (f^[p]) ++ u₁'.map (f^[p + 1]) := by
    rw [hT_eq, hs2_eq, hs1_eq]
  have hy1_p : y₁.map (f^[p]) = u := by
    have := congrArg (List.take I₁.len) hT_full
    rw [hu_pref_T, List.take_append_of_le_length (by simp [hy1_len]),
      List.take_of_length_le (by simp [hy1_len])] at this
    exact this.symm
  have hz3_shift : (u₁'.map (f^[p]) ++ z₃).map f = z₃ ++ u₂' := by
    have hrem' : (S ++ z₂').map f ++ z₃.map f = z₂' ++ u ++ z₃ ++ u₂' := by
      simpa [S, List.map_append, List.append_assoc] using hrem_mid
    rw [hshift2, hT_full, hy1_p] at hrem'
    have h1 : (z₂' ++ u) ++ (u₁'.map (f^[p + 1]) ++ z₃.map f) =
        (z₂' ++ u) ++ (z₃ ++ u₂') := by
      simpa [List.append_assoc] using hrem'
    have h2 := List.append_cancel_left h1
    rw [List.map_append, map_iter_map]
    exact h2
  exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hdow_mid, hdisj,
    h, p, v₁, v₂, y₁, hh_pos, hp_pos, hu_eq, hv1_ne, hz1_len_form, hz2_len_form,
    huz1, hz1_eq, hy1_eq, hz2_form, hy1_p, hz3_shift, hv1_iter, hv2_iter⟩

/-! ### Repeat Structure (`I₁.kind = .rep`, Arbitrary `I₂.kind`) -/

/-- Structural characterization of sequential insertions with `k₁ < ℓ₁` and `I₁.kind = .rep`,
for arbitrary `I₂.kind`: proves `z₃ = z₁.map (f^[p])`, `I₂.kind.applySecond u = u`, and
`z₁ ++ z₂ ++ z₃ ~ T_ρ(ν, |z₁|, p)`. -/
theorem sequential_rep_structure {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hk1l1 : I₁.k < I₁.l) (hkind₁ : I₁.kind = .rep)
    (hf : (insertWord w I₁).map f = insertWord w I₂) :
    let u := freshSOW w I₁.len
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₁.l - I₁.k ∧
      z₂.length = I₂.k - I₁.l ∧
      z₃.length = I₂.l - I₂.k ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      z₁.length = z₃.length ∧
      ∃ p : ℕ, 1 ≤ p ∧ I₂.k - I₁.l = 2 * p * I₁.len ∧
        z₃ = z₁.map (f^[p]) ∧
        I₂.kind.applySecond u = u ∧
        WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .rep I₁.len z₁.length p) := by
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hdow_mid, hdisj,
    h, p, v₁, v₂, y₁, hh_pos, hp_pos, hu_eq, _, _, hz2_len, huz1, hz1_eq, _, hz2_form,
    hy1_p, hz3_shift, hv1_iter, hv2_iter⟩ := sequential_nonzero_core hw h₁ h₂ hseq hk1l1 hf
  set u := freshSOW w I₁.len
  set u₂' := I₂.kind.applySecond u
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu_sow : IsSOW u := freshSOW_isSOW w hν
  have hu_ne : u ≠ [] := (isSOW_iff.mp hu_sow).1
  have hu2_ne : u₂' ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [u₂', hu_len] at this; omega
  have hu1_eq : I₁.kind.applySecond u = u := by simp [hkind₁]
  rw [hu1_eq] at hz2_form hz3_shift
  -- Candidate shift equation for `z₁.map (f^[p])`:
  have hcand : (u.map (f^[p]) ++ z₁.map (f^[p])).map f = z₁.map (f^[p]) ++ u := by
    calc (u.map (f^[p]) ++ z₁.map (f^[p])).map f
        = ((u ++ z₁).map (f^[p])).map f := by rw [← List.map_append]
      _ = (u ++ z₁).map (f^[p + 1]) := map_iter_map f (u ++ z₁) p
      _ = ((u ++ z₁).map f).map (f^[p]) := by
            rw [List.map_map]; congr 1
      _ = (z₁ ++ y₁).map (f^[p]) := by rw [huz1]
      _ = z₁.map (f^[p]) ++ u := by rw [List.map_append, hy1_p]
  have hz1p_sub : ∀ a ∈ z₁.map (f^[p]), a ∈ z₁ ++ z₂ := by
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    rw [hz1_eq] at hb
    rcases List.mem_append.mp hb with h1 | h2
    · rw [List.mem_flatMap] at h1
      rcases h1 with ⟨i, hi, hbi⟩
      rw [List.mem_range'] at hi
      rcases hi with ⟨j, hj, rfl⟩
      rw [List.mem_map] at hbi
      rcases hbi with ⟨c, hc, rfl⟩
      rw [← Function.iterate_add_apply, Nat.one_mul]
      rw [hu_eq] at hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hv1_iter c hc1 (p + (1 + j)) (by omega) (by omega)
      · exact hv2_iter c hc2 (p + (1 + j)) (by omega) (by omega)
    · rw [List.mem_map] at h2
      rcases h2 with ⟨c, hc, rfl⟩
      rw [← Function.iterate_add_apply]
      exact hv1_iter c hc (p + h) (by omega) (by omega)
  have hdisj_u2 : ∀ a ∈ u₂', a ∉ z₁.map (f^[p]) := fun a ha hmem =>
    hdisj a ((applySecond_mem _ _ _).mp ha) (List.mem_append_left _ (hz1p_sub a hmem))
  have hdisj_u : ∀ a ∈ u, a ∉ z₃ := fun a ha h3 =>
    hdisj a ha (List.mem_append_right _ h3)
  have hr_ne : u.map (f^[p]) ≠ [] := by simpa using hu_ne
  obtain ⟨hz3_eq, hu2_eq⟩ := shift_eq_of_disjoint_suffix hr_ne hu2_ne hu_ne
    hz3_shift hcand hdisj_u2 hdisj_u
  -- Unified induction proving `z₁ ++ z₂ ++ z₃ ~ tangledCord .rep I₁.len z₁.length p`.
  let A : ℕ → List ℕ := fun k =>
    z₁ ++ (List.range k).flatMap (fun i => y₁.map (f^[i]) ++ u.map (f^[i + 1]))
  let B : ℕ → List ℕ := fun k => z₁.map (f^[k])
  let W : ℕ → List ℕ := fun k => A k ++ B k
  let L : ℕ → List ℕ := fun k => z₁ ++ (List.range k).flatMap (fun i => y₁.map (f^[i]))
  have hW_step : ∀ k, W (k + 1) = A k ++ y₁.map (f^[k]) ++ B k ++ y₁.map (f^[k]) := by
    intro k
    have hshift_k : B k ++ y₁.map (f^[k]) = u.map (f^[k + 1]) ++ B (k + 1) := by
      calc z₁.map (f^[k]) ++ y₁.map (f^[k])
          = (z₁ ++ y₁).map (f^[k]) := (List.map_append).symm
        _ = ((u ++ z₁).map f).map (f^[k]) := by rw [← huz1]
        _ = (u ++ z₁).map (f^[k + 1]) := by rw [List.map_map]; congr 1
        _ = u.map (f^[k + 1]) ++ z₁.map (f^[k + 1]) := List.map_append
    simp only [W, A, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
    rw [← hshift_k]
  have hW_count : ∀ k a, (W k).count a = 2 * (L k).count a := by
    intro k
    induction k with
    | zero =>
      intro a; simp [W, A, B, L, List.count_append]; omega
    | succ k ih =>
      intro a
      rw [hW_step k]
      simp only [List.count_append, L, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hWk : (A k).count a + (B k).count a = (W k).count a := by
        simp [W, List.count_append]
      have := ih a
      simp only [L, List.count_append] at this
      omega
  have hWp : W p = z₁ ++ z₂ ++ z₃ := by
    simp only [W, A, B, hz2_form, hz3_eq, List.append_assoc]
  have hLp_nodup : (L p).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    have hc := hW_count p a
    rw [hWp] at hc
    rcases (isDOW_iff.mp hdow_mid) a with h0 | h2 <;> omega
  have hy1_sow : IsSOW y₁ := (isSOW_map_iter f p).mp (hy1_p.symm ▸ hu_sow)
  have hy1_len : y₁.length = I₁.len := by
    have := congrArg List.length hy1_p; rw [List.length_map, hu_len] at this; exact this
  have hW_equiv : ∀ k ≤ p, WordEquiv (W k) (tangledCord .rep I₁.len z₁.length k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz1_nd : z₁.Nodup := by
        have : L p = z₁ ++ (List.range p).flatMap (fun i => y₁.map (f^[i])) := rfl
        rw [this] at hLp_nodup
        exact (List.nodup_append.mp hLp_nodup).1
      simpa [W, A, B, tangledCord_zero_rep] using wordEquiv_repeatWordStd_of_nodup hz1_nd
    | succ k ih =>
      intro hkp
      have hih := ih (by omega)
      have hLk1_nd : (L k ++ y₁.map (f^[k])).Nodup := by
        have hpref : L (k + 1) <+: L p := by
          refine ⟨(List.range' (k + 1) (p - (k + 1))).flatMap (fun i => y₁.map (f^[i])), ?_⟩
          have hr : List.range p = List.range (k + 1) ++ List.range' (k + 1) (p - (k + 1)) := by
            have := List.range'_append (s := 0) (m := k + 1) (n := p - (k + 1)) (step := 1)
            have h1 : k + 1 + (p - (k + 1)) = p := by omega
            rw [List.range_eq_range', List.range_eq_range']
            simpa [h1] using this.symm
          simp only [L, hr, List.flatMap_append, List.append_assoc]
        have hnd' : (L (k + 1)).Nodup := hLp_nodup.sublist hpref.sublist
        simpa [L, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc] using hnd'
      have hdisj_yk : ∀ a ∈ y₁.map (f^[k]), a ∉ A k ++ B k := by
        intro a ha hmem
        have hnotL : a ∉ L k := fun hL => (List.nodup_append.mp hLk1_nd).2.2 a hL a ha rfl
        have hc0 : (L k).count a = 0 := List.count_eq_zero.mpr hnotL
        have hcW : (W k).count a = 0 := by rw [hW_count k a, hc0]
        exact List.count_eq_zero.mp hcW hmem
      have hstep := tangledCord_step_equiv (σ := .rep) (ν := I₁.len) (m := z₁.length) (j := k)
        (A := A k) (B := B k) (y := y₁.map (f^[k])) hν (by simp) hih (by simp [B])
        ((isSOW_map_iter f k).mpr hy1_sow) (by simp [hy1_len]) hdisj_yk
      rw [hW_step k]
      simpa [applySecond_rep] using hstep
  have hz13 : z₁.length = z₃.length := by rw [hz3_eq, List.length_map]
  refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp_pos, by omega,
    hz3_eq, hu2_eq, hWp ▸ hW_equiv p (le_refl p)⟩

/-! ### Return Structure (`I₁.kind = .ret`, `I₂.kind = .ret`) -/

/-- Structural characterization of sequential return insertions with `k₁ < ℓ₁`: proves
`I₁.len ∣ z₁.length`, `z₁.length = z₃.length`, and `z₁ ++ z₂ ++ z₃ ~ T_τ(ν, |z₁|, p)`. -/
private lemma sequential_ret_structure {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hk1l1 : I₁.k < I₁.l)
    (hkind₁ : I₁.kind = .ret) (hkind₂ : I₂.kind = .ret)
    (hf : (insertWord w I₁).map f = insertWord w I₂) :
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₁.l - I₁.k ∧
      z₂.length = I₂.k - I₁.l ∧
      z₃.length = I₂.l - I₂.k ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      z₁.length = z₃.length ∧
      ∃ p : ℕ, 1 ≤ p ∧ I₂.k - I₁.l = 2 * p * I₁.len ∧
        I₁.len ∣ z₁.length ∧
        WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .ret I₁.len z₁.length p) := by
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hdow_mid, hdisj,
    h, p, v₁, v₂, y₁, hh_pos, hp_pos, hu_eq, hv1_ne, hz1_len_form, hz2_len, _, hz1_eq, hy1_eq,
    hz2_form, hy1_p, hz3_shift, hv1_iter, hv2_iter⟩ :=
    sequential_nonzero_core hw h₁ h₂ hseq hk1l1 hf
  set u := freshSOW w I₁.len
  have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
  have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
  have hu_sow : IsSOW u := freshSOW_isSOW w hν
  have hu_nodup : u.Nodup := freshSOW_nodup w I₁.len
  have hu_ne : u ≠ [] := (isSOW_iff.mp hu_sow).1
  have hu1_eq : I₁.kind.applySecond u = u.reverse := by simp [hkind₁]
  have hu2_eq : I₂.kind.applySecond u = u.reverse := by simp [hkind₂]
  rw [hu1_eq] at hz2_form hz3_shift
  rw [hu2_eq] at hz3_shift
  -- Build `P = u.reverse.map (f^[p + 1]) ++ ... ++ u.reverse.map (f^[p + h])`.
  set P := (List.range' 1 h).flatMap (fun i => u.reverse.map (f^[p + i]))
  have hP_len : P.length = h * I₁.len := by
    have hgen : ∀ a n, ((List.range' a n).flatMap (fun i => u.reverse.map (f^[p + i]))).length =
        n * I₁.len := by
      intro a n
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map,
          List.length_reverse, hu_len, ih, Nat.add_comm, ← Nat.succ_mul]
    exact hgen 1 h
  have hP_shift : (u.reverse.map (f^[p]) ++ P).map f = P ++ u.reverse.map (f^[p + h + 1]) := by
    rw [List.map_append, map_iter_map]
    have hPm : P.map f = (List.range' 2 h).flatMap (fun i => u.reverse.map (f^[p + i])) := by
      simp only [P, List.map_flatMap]
      have hr : List.range' 2 h = (List.range' 1 h).map (· + 1) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp; omega
      rw [hr, List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      rw [map_iter_map, Nat.add_assoc]
    have hr1 : List.range' 1 h = 1 :: List.range' 2 (h - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
      rw [hk, List.range'_succ, Nat.succ_sub_one]
    have hr2 : List.range' 2 h = List.range' 2 (h - 1) ++ [h + 1] := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
      rw [hk, Nat.succ_sub_one, List.range'_concat]; simp; omega
    rw [hPm, hr2, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    congr 1
    simp only [P, hr1, List.flatMap_cons]
  have hr_ne : u.reverse.map (f^[p]) ≠ [] := by simpa using hu_ne
  -- Step 1: Prove `v₂ = []` (`I₁.len ∣ z₁.length`).
  have hv2_nil : v₂ = [] := by
    by_contra hv2_ne
    have hv1_pos : 0 < v₁.length := List.length_pos_of_ne_nil hv1_ne
    have hv2_pos : 0 < v₂.length := List.length_pos_of_ne_nil hv2_ne
    have hm_le : (h - 1) * I₁.len ≤ z₃.length := by
      by_contra hlt
      have hz3_lt : z₃.length < (h - 1) * I₁.len := Nat.lt_of_not_ge hlt
      have hpref := shift_prefix_eq hr_ne hz3_shift hP_shift
      have hmin : min z₃.length P.length = z₃.length := by
        rw [hP_len]; apply Nat.min_eq_left
        have : (h - 1) * I₁.len ≤ h * I₁.len := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hmin, List.take_of_length_le (le_refl _)] at hpref
      have htake_eq : (z₃ ++ u.reverse).take (I₁.len + z₃.length) =
          (P ++ u.reverse.map (f^[p + h + 1])).take (I₁.len + z₃.length) := by
        have hlen_r : (u.reverse.map (f^[p])).length = I₁.len := by simp [hu_len]
        have hl1 : (u.reverse.map (f^[p]) ++ z₃).take (I₁.len + z₃.length) =
            u.reverse.map (f^[p]) ++ z₃ := by
          rw [List.take_of_length_le (by simp [hu_len])]
        have hl2 : (u.reverse.map (f^[p]) ++ P).take (I₁.len + z₃.length) =
            u.reverse.map (f^[p]) ++ P.take z₃.length := by
          rw [List.take_append, hlen_r, List.take_of_length_le (by omega)]
          simp
        rw [← hz3_shift, ← hP_shift, ← List.map_take, ← List.map_take, hl1, hl2]
        exact congrArg (List.map f) (congrArg (u.reverse.map (f^[p]) ++ ·) hpref)
      have hz3_lt_P : z₃.length < P.length := by
        rw [hP_len]
        have : (h - 1) * I₁.len ≤ h * I₁.len := Nat.mul_le_mul_right _ (by omega)
        omega
      have hat := congrArg (fun l => l[z₃.length]?) htake_eq
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_eq_getElem (by simp [hu_len]; omega),
        List.getElem?_append_left hz3_lt_P] at hat
      have hmemP : u.reverse[0]'(by simp [hu_len]; omega) ∈ P.take ((h - 1) * I₁.len) := by
        have hget : (P.take ((h - 1) * I₁.len))[z₃.length]? =
            some (u.reverse[0]'(by simp [hu_len]; omega)) := by
          rw [List.getElem?_take_of_lt hz3_lt]; exact hat.symm
        exact List.mem_of_getElem? hget
      have hPtake : P.take ((h - 1) * I₁.len) =
          (List.range' 1 (h - 1)).flatMap (fun i => u.reverse.map (f^[p + i])) := by
        have hr : List.range' 1 h = List.range' 1 (h - 1) ++ [h] := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          rw [hk, Nat.succ_sub_one, List.range'_concat]; simp [Nat.add_comm]
        have hlen' : ((List.range' 1 (h - 1)).flatMap (fun i => u.reverse.map (f^[p + i]))).length =
            (h - 1) * I₁.len := by
          have hgen : ∀ a n,
              ((List.range' a n).flatMap (fun i => u.reverse.map (f^[p + i]))).length =
              n * I₁.len := by
            intro a n
            induction n generalizing a with
            | zero => simp
            | succ n ih =>
              rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map,
                List.length_reverse, hu_len, ih, Nat.add_comm, ← Nat.succ_mul]
          exact hgen 1 (h - 1)
        simp only [P, hr, List.flatMap_append, List.flatMap_singleton]
        rw [← hlen', List.take_left]
      rw [hPtake, List.mem_flatMap] at hmemP
      rcases hmemP with ⟨i, hi, hxi⟩
      rw [List.mem_range'] at hi
      rcases hi with ⟨j, hj, rfl⟩
      rw [List.mem_map] at hxi
      rcases hxi with ⟨c, hc, hfc⟩
      rw [Nat.one_mul] at hfc
      have hcu : c ∈ u := List.mem_reverse.mp hc
      have hfc_z12 : (f^[p + (1 + j)]) c ∈ z₁ ++ z₂ := by
        rw [hu_eq] at hcu
        rcases List.mem_append.mp hcu with h1 | h2
        · exact hv1_iter c h1 (p + (1 + j)) (by omega) (by omega)
        · exact hv2_iter c h2 (p + (1 + j)) (by omega) (by omega)
      have hmem_u : u.reverse[0]'(by simp [hu_len]; omega) ∈ u :=
        List.mem_reverse.mp (List.getElem_mem _)
      exact hdisj _ hmem_u (List.mem_append_left _ (hfc ▸ hfc_z12))
    -- Now `(h - 1) * I₁.len ≤ z₃.length`, so `z₃` and `P` agree on `(h - 1) * I₁.len` elements.
    have hpref := shift_prefix_eq hr_ne hz3_shift hP_shift
    have htake_m : z₃.take ((h - 1) * I₁.len) = P.take ((h - 1) * I₁.len) := by
      have hm_le_min : (h - 1) * I₁.len ≤ min z₃.length P.length := by
        rw [Nat.le_min, hP_len]
        exact ⟨hm_le, Nat.mul_le_mul_right _ (by omega)⟩
      have := congrArg (List.take ((h - 1) * I₁.len)) hpref
      rw [List.take_take, List.take_take, Nat.min_eq_left hm_le_min] at this
      exact this
    have htake_hm : (z₃ ++ u.reverse).take (h * I₁.len) = P := by
      have hlen_r : (u.reverse.map (f^[p])).length = I₁.len := by simp [hu_len]
      have hadd : I₁.len + (h - 1) * I₁.len = h * I₁.len := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        rw [hk, Nat.succ_sub_one, Nat.succ_mul, Nat.add_comm]
      have hl1 : (u.reverse.map (f^[p]) ++ z₃).take (h * I₁.len) =
          u.reverse.map (f^[p]) ++ z₃.take ((h - 1) * I₁.len) := by
        rw [List.take_append, hlen_r, List.take_of_length_le (by omega)]
        congr 2; omega
      have hl2 : (u.reverse.map (f^[p]) ++ P).take (h * I₁.len) =
          u.reverse.map (f^[p]) ++ P.take ((h - 1) * I₁.len) := by
        rw [List.take_append, hlen_r, List.take_of_length_le (by omega)]
        congr 2; omega
      have hPeq : (P ++ u.reverse.map (f^[p + h + 1])).take (h * I₁.len) = P := by
        rw [← hP_len, List.take_left]
      rw [← hPeq, ← hz3_shift, ← hP_shift, ← List.map_take, ← List.map_take, hl1, hl2, htake_m]
    -- Look at index `(h - 1) * I₁.len`: in `P`, it is `(f^[p + h]) b` where `b` is last of `v₂`.
    set b := v₂[v₂.length - 1]'(by omega)
    have hP_at : P[(h - 1) * I₁.len]? = some ((f^[p + h]) b) := by
      have hr : List.range' 1 h = List.range' 1 (h - 1) ++ [h] := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        rw [hk, Nat.succ_sub_one, List.range'_concat]; simp [Nat.add_comm]
      have hlen' : ((List.range' 1 (h - 1)).flatMap (fun i => u.reverse.map (f^[p + i]))).length =
          (h - 1) * I₁.len := by
        have hgen : ∀ a n, ((List.range' a n).flatMap (fun i => u.reverse.map (f^[p + i]))).length =
            n * I₁.len := by
          intro a n
          induction n generalizing a with
          | zero => simp
          | succ n ih =>
            rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map,
              List.length_reverse, hu_len, ih, Nat.add_comm, ← Nat.succ_mul]
        exact hgen 1 (h - 1)
      simp only [P, hr, List.flatMap_append, List.flatMap_singleton]
      rw [List.getElem?_append_right (by omega), hlen', Nat.sub_self, List.getElem?_map,
        hu_eq, List.reverse_append, List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
      simp [b]
    have hidx_lt : (h - 1) * I₁.len < h * I₁.len := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
      rw [hk, Nat.succ_sub_one, Nat.succ_mul]; omega
    have hzu_at : (z₃ ++ u.reverse)[(h - 1) * I₁.len]? = some ((f^[p + h]) b) := by
      have := congrArg (fun l => l[(h - 1) * I₁.len]?) htake_hm
      rw [List.getElem?_take_of_lt hidx_lt, hP_at] at this
      exact this
    -- Meanwhile `u = v₂.map (f^[h + p]) ++ v₁.map (f^[h + p + 1])`, so `(f^[p + h]) b ∈ u`.
    have hu_iter_form : u = v₂.map (f^[h + p]) ++ v₁.map (f^[h + p + 1]) := by
      rw [← hy1_p, hy1_eq, List.map_append, map_iter_map_iter, map_iter_map_iter,
        show h + 1 + p = h + p + 1 by omega]
    have hfb_u : (f^[p + h]) b ∈ u := by
      rw [hu_iter_form, Nat.add_comm p h]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))
    by_cases hlt_z3 : (h - 1) * I₁.len < z₃.length
    · rw [List.getElem?_append_left hlt_z3] at hzu_at
      exact hdisj _ hfb_u (List.mem_append_right _ (List.mem_of_getElem? hzu_at))
    · have heq_z3 : z₃.length = (h - 1) * I₁.len := by omega
      rw [← heq_z3, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_eq_getElem (by simp [hu_len]; omega), Option.some.injEq] at hzu_at
      have hrev_form : u.reverse =
          v₁.reverse.map (f^[h + p + 1]) ++ v₂.reverse.map (f^[h + p]) := by
        rw [hu_iter_form, List.reverse_append, List.map_reverse, List.map_reverse]
      have hidx_v1 : u.reverse[v₁.length]? = some ((f^[p + h]) b) := by
        rw [hrev_form, List.getElem?_append_right (by simp), List.length_map, List.length_reverse,
          Nat.sub_self, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_reverse]
        simp [b, Nat.add_comm p h]
      have hlen_u : u.length = v₁.length + v₂.length := by
        rw [hu_eq, List.length_append]
      have hv1_lt_rev : v₁.length < u.reverse.length := by
        rw [List.length_reverse, hlen_u]; omega
      rw [List.getElem?_eq_getElem hv1_lt_rev, Option.some.injEq] at hidx_v1
      have hnd_rev : u.reverse.Nodup := List.nodup_reverse.mpr hu_nodup
      have h0_eq := (List.Nodup.getElem_inj_iff hnd_rev).mp (hzu_at.trans hidx_v1.symm)
      omega
  -- Step 2: Now `v₂ = []`, so `v₁ = u`, `z₁.length = h * I₁.len`, and `z₃ = P`.
  subst hv2_nil
  have hv1_eq : v₁ = u := by simpa using hu_eq.symm
  subst hv1_eq
  have hz1_dvd : I₁.len ∣ z₁.length := by
    refine ⟨h, ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    rw [hz1_len_form, hu_len, hk, Nat.succ_sub_one, Nat.mul_comm I₁.len (k + 1), Nat.succ_mul]
  have hz1_h : z₁.length = h * I₁.len := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    rw [hz1_len_form, hu_len, hk, Nat.succ_sub_one, Nat.succ_mul]
  have hz1_blocks : z₁ = (List.range' 1 h).flatMap (fun i => u.map (f^[i])) := by
    rw [hz1_eq]
    have hr : List.range' 1 h = List.range' 1 (h - 1) ++ [h] := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
      rw [hk, Nat.succ_sub_one, List.range'_concat]; simp [Nat.add_comm]
    rw [hr, List.flatMap_append, List.flatMap_singleton]
  have hy1_u : y₁ = u.map (f^[h + 1]) := by simpa using hy1_eq
  have hu_period : u.map (f^[h + p + 1]) = u := by
    have h1 := hy1_p
    rw [hy1_u, map_iter_map_iter, show h + 1 + p = h + p + 1 by omega] at h1
    exact h1
  have hP_shift' : (u.reverse.map (f^[p]) ++ P).map f = P ++ u.reverse := by
    rw [hP_shift, List.map_reverse, show p + h + 1 = h + p + 1 by omega, hu_period]
  have hdisj_P : ∀ a ∈ u.reverse, a ∉ P := by
    intro a ha hmemP
    have hau : a ∈ u := List.mem_reverse.mp ha
    simp only [P, List.mem_flatMap, List.mem_range', List.mem_map] at hmemP
    rcases hmemP with ⟨i, ⟨j, hj, rfl⟩, c, hc, hfc⟩
    rw [Nat.one_mul] at hfc
    have hcu : c ∈ u := List.mem_reverse.mp hc
    have hfc_z12 : (f^[p + (1 + j)]) c ∈ z₁ ++ z₂ :=
      hv1_iter c hcu (p + (1 + j)) (by omega) (by omega)
    exact hdisj a hau (List.mem_append_left _ (hfc ▸ hfc_z12))
  have hdisj_z3 : ∀ a ∈ u.reverse, a ∉ z₃ := fun a ha h3 =>
    hdisj a (List.mem_reverse.mp ha) (List.mem_append_right _ h3)
  have hur_ne : u.reverse ≠ [] := by simpa using hu_ne
  obtain ⟨hz3_eq, _⟩ := shift_eq_of_disjoint_suffix hr_ne hur_ne hur_ne
    hz3_shift hP_shift' hdisj_P hdisj_z3
  -- Step 3: Unified induction proving `z₁ ++ z₂ ++ z₃ ~ tangledCord .ret I₁.len (h * I₁.len) p`.
  let A : ℕ → List ℕ := fun k =>
    z₁ ++ (List.range k).flatMap (fun i => u.map (f^[h + 1 + i]) ++ u.reverse.map (f^[i + 1]))
  let B : ℕ → List ℕ := fun k =>
    (List.range' 1 h).flatMap (fun i => u.reverse.map (f^[k + i]))
  let W : ℕ → List ℕ := fun k => A k ++ B k
  let L : ℕ → List ℕ := fun k => (List.range' 1 (h + k)).flatMap (fun i => u.map (f^[i]))
  have hB_len : ∀ k, (B k).length = z₁.length := by
    intro k
    rw [hz1_h]
    have hgen : ∀ a n, ((List.range' a n).flatMap (fun i => u.reverse.map (f^[k + i]))).length =
        n * I₁.len := by
      intro a n
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_map,
          List.length_reverse, hu_len, ih, Nat.add_comm, ← Nat.succ_mul]
    exact hgen 1 h
  have hW_step : ∀ k, W (k + 1) =
      A k ++ u.map (f^[h + 1 + k]) ++ B k ++ (u.map (f^[h + 1 + k])).reverse := by
    intro k
    have hBk_shift : B k ++ (u.map (f^[h + 1 + k])).reverse =
        u.reverse.map (f^[k + 1]) ++ B (k + 1) := by
      rw [← List.map_reverse]
      have hr1 : List.range' 1 h = 1 :: List.range' 2 (h - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        rw [hm, List.range'_succ, Nat.succ_sub_one]
      have hr2 : List.range' 1 h = List.range' 1 (h - 1) ++ [h] := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        rw [hm, Nat.succ_sub_one, List.range'_concat]; simp [Nat.add_comm]
      have hmid : (List.range' 2 (h - 1)).flatMap (fun i => u.reverse.map (f^[k + i])) =
          (List.range' 1 (h - 1)).flatMap (fun i => u.reverse.map (f^[k + 1 + i])) := by
        have hrm : List.range' 2 (h - 1) = (List.range' 1 (h - 1)).map (· + 1) := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp; omega
        rw [hrm, List.flatMap_map]
        apply List.flatMap_congr
        intro i _; congr 2; omega
      simp only [B]
      conv_lhs => rw [hr1, List.flatMap_cons]
      conv_rhs => rw [hr2, List.flatMap_append, List.flatMap_singleton]
      rw [hmid, List.append_assoc, show h + 1 + k = k + 1 + h by omega]
    simp only [W, A, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
    rw [← hBk_shift]
  have hW_count : ∀ k a, (W k).count a = 2 * (L k).count a := by
    intro k
    induction k with
    | zero =>
      intro a
      have hB0 : (B 0).count a = (L 0).count a := by
        simp only [B, L, Nat.add_zero, Nat.zero_add]
        have hgen : ∀ s n, ((List.range' s n).flatMap (fun i => u.reverse.map (f^[i]))).count a =
            ((List.range' s n).flatMap (fun i => u.map (f^[i]))).count a := by
          intro s n
          induction n generalizing s with
          | zero => simp
          | succ n ih =>
            rw [List.range'_succ, List.flatMap_cons, List.flatMap_cons, List.count_append,
              List.count_append, ih, List.map_reverse, List.count_reverse]
        exact hgen 1 h
      simp only [W, A, List.range_zero, List.flatMap_nil, List.append_nil, List.count_append,
        hB0, hz1_blocks, L, Nat.add_zero]
      omega
    | succ k ih =>
      intro a
      rw [hW_step k]
      have hLsucc : L (k + 1) = L k ++ u.map (f^[h + 1 + k]) := by
        have hr : List.range' 1 (h + (k + 1)) = List.range' 1 (h + k) ++ [h + 1 + k] := by
          have : h + (k + 1) = (h + k) + 1 := by omega
          rw [this, List.range'_concat]; simp; omega
        simp only [L, hr, List.flatMap_append, List.flatMap_singleton]
      simp only [List.count_append, List.count_reverse, hLsucc]
      have hWk : (A k).count a + (B k).count a = (W k).count a := by
        simp [W, List.count_append]
      have := ih a
      omega
  have hWp : W p = z₁ ++ z₂ ++ z₃ := by
    have hz2_eq' : z₂ =
        (List.range p).flatMap (fun i => u.map (f^[h + 1 + i]) ++ u.reverse.map (f^[i + 1])) := by
      rw [hz2_form]
      apply List.flatMap_congr
      intro i _
      rw [hy1_u, map_iter_map_iter]
    simp only [W, A, B, hz2_eq', hz3_eq, P, List.append_assoc]
  have hLp_nodup : (L p).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    have hc := hW_count p a
    rw [hWp] at hc
    rcases (isDOW_iff.mp hdow_mid) a with h0 | h2 <;> omega
  have hW_equiv : ∀ k ≤ p, WordEquiv (W k) (tangledCord .ret I₁.len z₁.length k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hL0_nd : (L 0).Nodup := by
        have hpref : L 0 <+: L p := by
          refine ⟨(List.range' (h + 1) p).flatMap (fun i => u.map (f^[i])), ?_⟩
          have hr : List.range' 1 (h + p) = List.range' 1 h ++ List.range' (h + 1) p := by
            have := List.range'_append (s := 1) (m := h) (n := p) (step := 1)
            simpa [Nat.add_comm] using this.symm
          simp only [L, Nat.add_zero, hr, List.flatMap_append]
        exact hLp_nodup.sublist hpref.sublist
      rw [tangledCord_zero_ret, hz1_h, Nat.mul_div_cancel _ (by omega : 0 < I₁.len)]
      have hW0 : W 0 = (List.range' 1 h).flatMap (fun i => u.map (f^[i])) ++
          (List.range' 1 h).flatMap (fun i => u.reverse.map (f^[i])) := by
        simp [W, A, B, hz1_blocks]
      rw [hW0, ← hu_len]
      exact wordEquiv_interleavingRetWord (by simpa [L] using hL0_nd)
    | succ k ih =>
      intro hkp
      have hih := ih (by omega)
      have hLk1_nd : (L k ++ u.map (f^[h + 1 + k])).Nodup := by
        have hpref : L (k + 1) <+: L p := by
          refine ⟨(List.range' (h + k + 2) (p - (k + 1))).flatMap (fun i => u.map (f^[i])), ?_⟩
          have hr : List.range' 1 (h + p) =
              List.range' 1 (h + (k + 1)) ++ List.range' (h + k + 2) (p - (k + 1)) := by
            have := List.range'_append (s := 1) (m := h + (k + 1)) (n := p - (k + 1)) (step := 1)
            have h1 : h + (k + 1) + (p - (k + 1)) = h + p := by omega
            have h2 : 1 + 1 * (h + (k + 1)) = h + k + 2 := by omega
            rw [h1, h2] at this
            exact this.symm
          simp only [L, hr, List.flatMap_append]
        have hnd' : (L (k + 1)).Nodup := hLp_nodup.sublist hpref.sublist
        have hr : List.range' 1 (h + (k + 1)) = List.range' 1 (h + k) ++ [h + 1 + k] := by
          have : h + (k + 1) = (h + k) + 1 := by omega
          rw [this, List.range'_concat]; simp; omega
        simpa [L, hr, List.flatMap_append, List.flatMap_singleton] using hnd'
      have hdisj_yk : ∀ a ∈ u.map (f^[h + 1 + k]), a ∉ A k ++ B k := by
        intro a ha hmem
        have hnotL : a ∉ L k := fun hL => (List.nodup_append.mp hLk1_nd).2.2 a hL a ha rfl
        have hc0 : (L k).count a = 0 := List.count_eq_zero.mpr hnotL
        have hcW : (W k).count a = 0 := by rw [hW_count k a, hc0]
        exact List.count_eq_zero.mp hcW hmem
      have hstep := tangledCord_step_equiv (σ := .ret) (ν := I₁.len) (m := z₁.length) (j := k)
        (A := A k) (B := B k) (y := u.map (f^[h + 1 + k])) hν (fun _ => hz1_dvd) hih (hB_len k)
        ((isSOW_map_iter f (h + 1 + k)).mpr hu_sow) (by simp [hu_len]) hdisj_yk
      rw [hW_step k]
      simpa [applySecond_ret] using hstep
  have hz13 : z₁.length = z₃.length := by rw [hz1_h, hz3_eq, hP_len]
  refine ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp_pos, by omega,
    hz1_dvd, hWp ▸ hW_equiv p (le_refl p)⟩

/-! ### Nontrivial Kind-Matching and Proposition `prop_caseC2` -/

/-- Sequential case of Theorem `thm_repret` (`Submission.tex:878-914`): two nontrivial (`ν ≥ 2`)
sequential insertions into a DOW yielding equivalent words must have the same kind (`ρ` or `τ`). -/
theorem sequential_same_kind_of_nontrivial {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hnt : I₁.Nontrivial)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    I₁.kind = I₂.kind := by
  have hrep_case : ∀ {w' : List ℕ} {J₁ J₂ : Insertion},
      IsDOW w' → J₁.ValidFor w' → J₂.ValidFor w' → J₁.Sequential J₂ →
      J₁.Nontrivial → J₁.kind = .rep →
      WordEquiv (insertWord w' J₁) (insertWord w' J₂) → J₂.kind = .rep := by
    intro w' J₁ J₂ hw' hJ₁ hJ₂ hseq' hnt' hk1 heq'
    obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq'
    have hν2 : 2 ≤ J₁.len := insertion_nontrivial_iff.mp hnt'
    set u := freshSOW w' J₁.len
    have hu_len : u.length = J₁.len := freshSOW_length w' J₁.len
    have hu_nd : u.Nodup := freshSOW_nodup w' J₁.len
    have hu_ne : u ≠ [] := (isSOW_iff.mp (freshSOW_isSOW w' (by omega))).1
    have hu2_eq : J₂.kind.applySecond u = u := by
      have hkl := (insertion_sequential_iff.mp hseq').1
      rcases eq_or_lt_of_le hkl with heqk | hltk
      · obtain ⟨_, p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu_it, hu2_it⟩ :=
          sequential_caseC1_blocks hw' hJ₁ hJ₂ hseq' heqk hf
        rw [hk1, applySecond_rep] at hu2_it
        exact hu2_it.symm.trans hu_it
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu2, _⟩ :=
          sequential_rep_structure hw' hJ₁ hJ₂ hseq' hltk hk1 hf
        exact hu2
    cases hk2 : J₂.kind with
    | rep => rfl
    | ret =>
      rw [hk2, applySecond_ret] at hu2_eq
      have h1 := length_eq_one_of_nodup_reverse_eq hu_nd hu2_eq hu_ne
      omega
  cases hk1 : I₁.kind with
  | rep => exact (hrep_case hw h₁ h₂ hseq hnt hk1 heq).symm
  | ret =>
    cases hk2 : I₂.kind with
    | ret => rfl
    | rep =>
      -- Reversing `w` swaps `I₁` and `I₂` while preserving `Sequential` and each kind.
      have hlen_eq : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ heq
      rcases insertion_validFor_iff.mp h₁ with ⟨hν1, hk1_lo, hk1l1, hl1_hi⟩
      rcases insertion_validFor_iff.mp h₂ with ⟨hν2, hk2_lo, hk2l2, hl2_hi⟩
      rcases insertion_sequential_iff.mp hseq with ⟨_, hl1k2, _⟩
      let J₁ : Insertion := ⟨I₂.kind, I₂.len, w.length + 2 - I₂.l, w.length + 2 - I₂.k⟩
      let J₂ : Insertion := ⟨I₁.kind, I₁.len, w.length + 2 - I₁.l, w.length + 2 - I₁.k⟩
      have hJ₁ : J₁.ValidFor w.reverse := by
        rw [insertion_validFor_iff, List.length_reverse]
        dsimp only [J₁]
        exact ⟨hν2, by omega, by omega, by omega⟩
      have hJ₂ : J₂.ValidFor w.reverse := by
        rw [insertion_validFor_iff, List.length_reverse]
        dsimp only [J₂]
        exact ⟨hν1, by omega, by omega, by omega⟩
      have hseq' : J₁.Sequential J₂ := by
        rw [insertion_sequential_iff]
        dsimp only [J₁, J₂]
        exact ⟨by omega, by omega, by omega⟩
      have hnt' : J₁.Nontrivial := by
        rw [insertion_nontrivial_iff] at hnt ⊢
        change 2 ≤ I₂.len; omega
      have heq' : WordEquiv (insertWord w.reverse J₁) (insertWord w.reverse J₂) :=
        wordEquiv_trans (wordEquiv_symm (insertWord_reverse_equiv h₂))
          (wordEquiv_trans (wordEquiv_reverse (wordEquiv_symm heq)) (insertWord_reverse_equiv h₁))
      have := hrep_case (isDOW_reverse.mpr hw) hJ₁ hJ₂ hseq' hnt' hk2 heq'
      change I₁.kind = .rep at this
      rw [hk1] at this
      cases this

/-- Proposition `prop_caseC2` (`Submission.tex:545-548`): for any two valid sequential equivalent
insertions `I₁` and `I₂` into a DOW `w`, the five-factor decomposition satisfies `|z₁| = |z₃|` and
`k₂ - ℓ₁ = 2pν` for some `p ≥ 1`; moreover, `z₁ ++ z₂ ++ z₃ ~ T_ρ(ν, |z₁|, p)` when both are
repeat insertions, and `ν ∣ |z₁|` with `z₁ ++ z₂ ++ z₃ ~ T_τ(ν, |z₁|, p)` when both are return
insertions. -/
theorem prop_caseC2 {w : List ℕ} {I₁ I₂ : Insertion}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂)
    (heq : WordEquiv (insertWord w I₁) (insertWord w I₂)) :
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₁.l - I₁.k ∧
      z₂.length = I₂.k - I₁.l ∧
      z₃.length = I₂.l - I₂.k ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      z₁.length = z₃.length ∧
      ∃ p : ℕ, 1 ≤ p ∧ I₂.k - I₁.l = 2 * p * I₁.len ∧
        (I₁.kind = .rep → I₂.kind = .rep →
          WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .rep I₁.len z₁.length p)) ∧
        (I₁.kind = .ret → I₂.kind = .ret →
          I₁.len ∣ z₁.length ∧
          WordEquiv (z₁ ++ z₂ ++ z₃) (tangledCord .ret I₁.len z₁.length p)) := by
  rcases eq_or_lt_of_le (insertion_sequential_iff.mp hseq).1 with hk1l1 | hk1l1
  · obtain ⟨hk2l2, p, hp, hgap, z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hrep, hret⟩ :=
      lem_caseC1 hw h₁ h₂ hseq hk1l1 heq
    subst hz1 hz3
    refine ⟨z₀, [], z₂, [], z₄, hw_eq, hz0, by simp; omega, hz2, by simp; omega, hz4, rfl,
      p, hp, hgap, hrep, fun h1 h2 => ⟨Nat.dvd_zero _, hret h1 h2⟩⟩
  · obtain ⟨f, hf⟩ := wordEquiv_iff.mp heq
    cases hk1 : I₁.kind with
    | rep =>
      obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap, _, _, htc⟩ :=
        sequential_rep_structure hw h₁ h₂ hseq hk1l1 hk1 hf
      exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap,
        fun _ _ => htc, fun h1 _ => by cases h1⟩
    | ret =>
      cases hk2 : I₂.kind with
      | ret =>
        obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap, hdvd, htc⟩ :=
          sequential_ret_structure hw h₁ h₂ hseq hk1l1 hk1 hk2 hf
        exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap,
          (fun h1 _ => by cases h1), fun _ _ => ⟨hdvd, htc⟩⟩
      | rep =>
        -- Since `I₁.kind ≠ I₂.kind`, `I₁` must be trivial (`I₁.len = 1`), so replacing `I₁.kind`
        -- by `.rep` yields the exact same inserted word.
        have hlen1 : I₁.len = 1 := by
          have hν : 1 ≤ I₁.len := (insertion_validFor_iff.mp h₁).1
          by_contra hne1
          have hsame := sequential_same_kind_of_nontrivial hw h₁ h₂ hseq
            (insertion_nontrivial_iff.mpr (by omega)) heq
          rw [hk1, hk2] at hsame
          cases hsame
        let I₁' : Insertion := ⟨.rep, I₁.len, I₁.k, I₁.l⟩
        have hins_eq : insertWord w I₁' = insertWord w I₁ := by
          rw [insertWord_split, insertWord_split]
          dsimp only [I₁']
          rw [hk1, applySecond_rep, applySecond_ret]
          have hrev : (freshSOW w I₁.len).reverse = freshSOW w I₁.len := by
            rw [hlen1, freshSOW_def, List.range'_succ, List.range'_zero]; rfl
          rw [hrev]
        have h₁' : I₁'.ValidFor w := by
          rw [insertion_validFor_iff] at h₁ ⊢; exact h₁
        have hseq' : I₁'.Sequential I₂ := by
          rw [insertion_sequential_iff] at hseq ⊢; exact hseq
        have hf' : (insertWord w I₁').map f = insertWord w I₂ := by rw [hins_eq]; exact hf
        obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap, _, _, _⟩ :=
          sequential_rep_structure hw h₁' h₂ hseq' hk1l1 rfl hf'
        exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hz13, p, hp, hgap,
          (fun h1 _ => by cases h1), (fun _ h2 => by cases h2)⟩

/-! ### Examples `ex_tc` (`Submission.tex:484-498`) and `ex_c` (`Submission.tex:723-734`) -/

private lemma freshStart_eq_of_bounds {w : List ℕ} {k : ℕ}
    (hlt : ∀ a ∈ w, a < k) (hmem : k - 1 ∈ w) (hk : 1 ≤ k) : freshStart w = k := by
  have h1 := freshStart_le_of_forall_lt hlt
  have h2 := lt_freshStart_of_mem hmem
  omega

/-- Example `ex_tc` (`Submission.tex:484-498`): explicit level-0..3 `ρ`-tangled cords
`T_ρ(2, 1, j)` and level-0..2 `τ`-tangled cords `T_τ(2, 4, j)` in 0-based alphabet `0, 1, ...`. -/
theorem example_ex_tc :
    tangledCord .rep 2 1 0 = [0, 0] ∧
    tangledCord .rep 2 1 1 = [0, 1, 2, 0, 1, 2] ∧
    tangledCord .rep 2 1 2 = [0, 1, 2, 0, 1, 3, 4, 2, 3, 4] ∧
    tangledCord .rep 2 1 3 = [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] ∧
    tangledCord .ret 2 4 0 = [0, 1, 2, 3, 1, 0, 3, 2] ∧
    tangledCord .ret 2 4 1 = [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] ∧
    tangledCord .ret 2 4 2 = [0, 1, 2, 3, 4, 5, 1, 0, 6, 7, 3, 2, 5, 4, 7, 6] := by
  have hr0 : tangledCord .rep 2 1 0 = [0, 0] := by
    rw [tangledCord_zero_rep, repeatWordStd_def]; decide
  have hr1 : tangledCord .rep 2 1 1 = [0, 1, 2, 0, 1, 2] := by
    rw [tangledCord_succ, hr0, insertWord_split, freshSOW_def, applySecond_rep]
    have hfs : freshStart [0, 0] = 1 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    rw [hfs]; decide
  have hr2 : tangledCord .rep 2 1 2 = [0, 1, 2, 0, 1, 3, 4, 2, 3, 4] := by
    rw [tangledCord_succ, hr1, insertWord_split, freshSOW_def, applySecond_rep]
    have hfs : freshStart [0, 1, 2, 0, 1, 2] = 3 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    rw [hfs]; decide
  have hr3 : tangledCord .rep 2 1 3 = [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] := by
    rw [tangledCord_succ, hr2, insertWord_split, freshSOW_def, applySecond_rep]
    have hfs : freshStart [0, 1, 2, 0, 1, 3, 4, 2, 3, 4] = 5 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    rw [hfs]; decide
  have ht0 : tangledCord .ret 2 4 0 = [0, 1, 2, 3, 1, 0, 3, 2] := by
    rw [tangledCord_zero_ret, interleavingRetWord_def]; decide
  have ht1 : tangledCord .ret 2 4 1 = [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] := by
    rw [tangledCord_succ, ht0, insertWord_split, freshSOW_def, applySecond_ret]
    have hfs : freshStart [0, 1, 2, 3, 1, 0, 3, 2] = 4 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    rw [hfs]; decide
  have ht2 : tangledCord .ret 2 4 2 = [0, 1, 2, 3, 4, 5, 1, 0, 6, 7, 3, 2, 5, 4, 7, 6] := by
    rw [tangledCord_succ, ht1, insertWord_split, freshSOW_def, applySecond_ret]
    have hfs : freshStart [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] = 6 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    rw [hfs]; decide
  exact ⟨hr0, hr1, hr2, hr3, ht0, ht1, ht2⟩

/-- Example `ex_c` (`Submission.tex:723-734`): equivalent sequential insertions into
`T_ρ(2, 1, 3)` and `T_τ(2, 4, 1)`. -/
theorem example_ex_c :
    let w := tangledCord .rep 2 1 3
    let w' := tangledCord .ret 2 4 1
    WordEquiv (insertWord w (Insertion.rho 2 1 2)) (insertWord w (Insertion.rho 2 14 15)) ∧
    WordEquiv (insertWord w' (Insertion.tau 2 1 5)) (insertWord w' (Insertion.tau 2 9 13)) := by
  dsimp only
  have hw : tangledCord .rep 2 1 3 = [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] :=
    example_ex_tc.2.2.2.1
  have hw' : tangledCord .ret 2 4 1 = [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] :=
    example_ex_tc.2.2.2.2.2.1
  rw [hw, hw']
  constructor
  · have hfs : freshStart [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] = 7 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    have h1 : insertWord [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] (Insertion.rho 2 1 2) =
        [7, 8, 0, 7, 8, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] := by
      rw [insertWord_split, insertion_rho_def, freshSOW_def, applySecond_rep, hfs]; decide
    have h2 : insertWord [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6] (Insertion.rho 2 14 15) =
        [0, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 7, 8, 6, 7, 8] := by
      rw [insertWord_split, insertion_rho_def, freshSOW_def, applySecond_rep, hfs]; decide
    rw [h1, h2]
    refine wordEquiv_of_map_inj (fun a => if a < 9 then (a + 2) % 9 else a) ?_ (by decide)
    intro a ha b hb hab
    have hlt : ∀ x ∈ [7, 8, 0, 7, 8, 1, 2, 0, 1, 3, 4, 2, 3, 5, 6, 4, 5, 6], x < 9 := by decide
    have ha9 := hlt a ha
    have hb9 := hlt b hb
    simp only [ha9, hb9, ↓reduceIte] at hab
    omega
  · have hfs : freshStart [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] = 6 :=
      freshStart_eq_of_bounds (by decide) (by decide) (by omega)
    have h1 : insertWord [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] (Insertion.tau 2 1 5) =
        [6, 7, 0, 1, 2, 3, 7, 6, 4, 5, 1, 0, 3, 2, 5, 4] := by
      rw [insertWord_split, insertion_tau_def, freshSOW_def, applySecond_ret, hfs]; decide
    have h2 : insertWord [0, 1, 2, 3, 4, 5, 1, 0, 3, 2, 5, 4] (Insertion.tau 2 9 13) =
        [0, 1, 2, 3, 4, 5, 1, 0, 6, 7, 3, 2, 5, 4, 7, 6] := by
      rw [insertWord_split, insertion_tau_def, freshSOW_def, applySecond_ret, hfs]; decide
    rw [h1, h2]
    refine wordEquiv_of_map_inj (fun a => if a < 8 then (a + 2) % 8 else a) ?_ (by decide)
    intro a ha b hb hab
    have hlt : ∀ x ∈ [6, 7, 0, 1, 2, 3, 7, 6, 4, 5, 1, 0, 3, 2, 5, 4], x < 8 := by decide
    have ha8 := hlt a ha
    have hb8 := hlt b hb
    simp only [ha8, hb8, ↓reduceIte] at hab
    omega

end

end Papers.arxiv_1811_11739
