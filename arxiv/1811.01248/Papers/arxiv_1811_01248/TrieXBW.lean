module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Lex
import Mathlib.Order.Interval.Finset.Nat

/-!
# Aho–Corasick Trie, Belazzougui/XBW Numbering, and Transition Bit Arrays

This module builds on `Cslib.Algorithms.Lean.AhoCorasick` to formalize the trie
combinatorics, Belazzougui/XBW reversed-lexicographical vertex numbering, and transition
bit arrays `B_c` and `B` from Section 2 of Dmitry Kosolobov and Nikita Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.trieNodes`, `trieEdgeCount`: finite set of trie vertices
  matching `Cslib.Algorithms.Lean.AhoCorasick.IsNode` and the edge count `m`.
* `Papers.arxiv_1811_01248.istr`, `num`: Belazzougui/XBW reversed-lexicographical
  bijection between trie vertices and `Fin (m + 1)` (`main.tex:167`).
* `Papers.arxiv_1811_01248.bitArrayChar`, `bitArrayB`, `popcount`, `rank1`,
  `partialRank1`, `select1`: transition bit arrays `B_c`, concatenated bit array `B`,
  partial rank, and select (`main.tex:169`).

## Main results

* `Papers.arxiv_1811_01248.num_lt_iff_reverse_lt`: `num u < num v ↔ u^r < v^r`.
* `Papers.arxiv_1811_01248.partialRank1_bitArrayB_eq_num` and
  `select1_bitArrayB_eq_parent_edge`: Belazzougui's `next` and `parent_edge`
  identities (`main.tex:169, 295`).
-/
public section

namespace Papers.arxiv_1811_01248

open Finset
open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Reversed-lexicographical ordering on strings over `Fin σ` -/

/-- Strict lexicographical order on `List (Fin σ)`. -/
def listLt {σ : ℕ} (u v : List (Fin σ)) : Prop :=
  List.Lex (· < ·) u v

instance instDecidableListLt {σ : ℕ} : DecidableRel (@listLt σ) :=
  fun u v => inferInstanceAs (Decidable (List.Lex (· < ·) u v))

/-- Weak reversed-lexicographical order `u^r ≤ v^r` used by Belazzougui (`main.tex:167`). -/
def revLexLe {σ : ℕ} (u v : List (Fin σ)) : Prop :=
  u = v ∨ listLt u.reverse v.reverse

instance instDecidableRevLexLe {σ : ℕ} : DecidableRel (@revLexLe σ) :=
  fun u v => inferInstanceAs (Decidable (u = v ∨ listLt u.reverse v.reverse))

theorem listLt_irrefl {σ : ℕ} (u : List (Fin σ)) : ¬ listLt u u := by
  induction u with
  | nil => intro h; cases h
  | cons a u ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons h' => exact ih h'

theorem listLt_trans {σ : ℕ} {u v w : List (Fin σ)}
    (h₁ : listLt u v) (h₂ : listLt v w) : listLt u w := by
  induction h₁ generalizing w with
  | nil =>
    cases h₂ with
    | rel _ => exact .nil
    | cons _ => exact .nil
  | rel hlt =>
    cases h₂ with
    | rel hlt' => exact .rel (lt_trans hlt hlt')
    | cons _ => exact .rel hlt
  | cons _ ih =>
    cases h₂ with
    | rel hlt' => exact .rel hlt'
    | cons h₂' => exact .cons (ih h₂')

theorem listLt_trichotomy {σ : ℕ} (u v : List (Fin σ)) :
    listLt u v ∨ u = v ∨ listLt v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl .nil
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inr .nil)
    | cons b v =>
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl (.rel hlt)
      · rcases ih v with h1 | rfl | h2
        · exact Or.inl (.cons h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (.cons h2))
      · exact Or.inr (Or.inr (.rel hgt))

theorem listLt_of_prefix_ne {σ : ℕ} {u v : List (Fin σ)} (hpre : u <+: v) (hne : u ≠ v) :
    listLt u v := by
  rcases hpre with ⟨t, rfl⟩
  cases t with
  | nil => exact absurd (List.append_nil u).symm hne
  | cons c t =>
    induction u with
    | nil => exact .nil
    | cons a u ih =>
      exact .cons (ih (fun h => by have := congrArg List.length h; simp at this))

/-- Lexicographical sandwich lemma: if `p` is a prefix of `w` and `p ≤ x ≤ w`,
then `p` is a prefix of `x`. -/
theorem prefix_of_listLt_between {σ : ℕ} {p x w : List (Fin σ)}
    (hpw : p <+: w) (hpx : p = x ∨ listLt p x) (hxw : x = w ∨ listLt x w) :
    p <+: x := by
  induction p generalizing x w with
  | nil => exact List.nil_prefix
  | cons a p ih =>
    rcases hpw with ⟨t, rfl⟩
    cases x with
    | nil =>
      rcases hpx with h | h
      · exact absurd h (List.cons_ne_nil a p)
      · cases h
    | cons b x =>
      have hab : a = b := by
        have hle1 : a ≤ b := by
          rcases hpx with h | h
          · exact le_of_eq (List.cons.inj h).1
          · cases h with
            | rel hlt => exact le_of_lt hlt
            | cons _ => exact le_rfl
        have hle2 : b ≤ a := by
          rcases hxw with h | h
          · simp only [List.cons_append] at h
            exact le_of_eq (List.cons.inj h).1
          · simp only [List.cons_append] at h
            cases h with
            | rel hlt => exact le_of_lt hlt
            | cons _ => exact le_rfl
        exact le_antisymm hle1 hle2
      subst hab
      have hpx' : p = x ∨ listLt p x := by
        rcases hpx with h | h
        · exact Or.inl (List.cons.inj h).2
        · cases h with
          | rel hlt => exact absurd hlt (lt_irrefl a)
          | cons h' => exact Or.inr h'
      have hxw' : x = p ++ t ∨ listLt x (p ++ t) := by
        rcases hxw with h | h
        · simp only [List.cons_append] at h
          exact Or.inl (List.cons.inj h).2
        · simp only [List.cons_append] at h
          cases h with
          | rel hlt => exact absurd hlt (lt_irrefl a)
          | cons h' => exact Or.inr h'
      have hsub := ih ⟨t, rfl⟩ hpx' hxw'
      rcases hsub with ⟨s, rfl⟩
      exact ⟨s, rfl⟩

/-- Reversed-lexicographical sandwich: if `u` is a suffix of `w` and `u^r ≤ x^r ≤ w^r`,
then `u` is a suffix of `x`. -/
theorem suffix_of_revLex_between {σ : ℕ} {u x w : List (Fin σ)}
    (huw : u <:+ w) (hux : revLexLe u x) (hxw : revLexLe x w) :
    u <:+ x := by
  have hpre : u.reverse <+: w.reverse := List.reverse_prefix.mpr (by simpa using huw)
  have h1 : u.reverse = x.reverse ∨ listLt u.reverse x.reverse :=
    hux.imp (congrArg List.reverse) id
  have h2 : x.reverse = w.reverse ∨ listLt x.reverse w.reverse :=
    hxw.imp (congrArg List.reverse) id
  have hpx := prefix_of_listLt_between hpre h1 h2
  simpa using List.reverse_prefix.mp hpx

theorem revLexLe_refl {σ : ℕ} (u : List (Fin σ)) : revLexLe u u := Or.inl rfl

theorem revLexLe_trans {σ : ℕ} {u v w : List (Fin σ)}
    (h₁ : revLexLe u v) (h₂ : revLexLe v w) : revLexLe u w := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (listLt_trans h₁ h₂)

theorem revLexLe_antisymm {σ : ℕ} {u v : List (Fin σ)}
    (h₁ : revLexLe u v) (h₂ : revLexLe v u) : u = v := by
  rcases h₁ with rfl | h₁
  · rfl
  · rcases h₂ with rfl | h₂
    · rfl
    · exact absurd (listLt_trans h₁ h₂) (listLt_irrefl _)

theorem revLexLe_of_listLt {σ : ℕ} {u v : List (Fin σ)} (h : listLt u.reverse v.reverse) :
    revLexLe u v :=
  Or.inr h

theorem revLexLe_total {σ : ℕ} (u v : List (Fin σ)) : revLexLe u v ∨ revLexLe v u := by
  rcases listLt_trichotomy u.reverse v.reverse with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl (List.reverse_injective h))
  · exact Or.inr (Or.inr h)

/-! ## Finite trie nodes and Belazzougui/XBW numbering -/

section TrieXBW

variable {σ : ℕ}

/-- All prefixes of a string `p` as a `Finset`. -/
def stringPrefixes (p : List (Fin σ)) : Finset (List (Fin σ)) :=
  (Finset.range (p.length + 1)).image fun i => p.take i

theorem mem_stringPrefixes_iff {p u : List (Fin σ)} :
    u ∈ stringPrefixes p ↔ u <+: p := by
  simp only [stringPrefixes, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact List.take_prefix i p
  · intro h
    refine ⟨u.length, h.length_le, ?_⟩
    rcases h with ⟨t, rfl⟩
    simp

/-- The finite set of all vertices of the trie `T(D)`, matching
`Cslib.Algorithms.Lean.AhoCorasick.IsNode D`. -/
def trieNodes (D : List (List (Fin σ))) : Finset (List (Fin σ)) :=
  insert [] (D.toFinset.biUnion stringPrefixes)

theorem mem_trieNodes_iff {D : List (List (Fin σ))} {u : List (Fin σ)} :
    u ∈ trieNodes D ↔ IsNode D u := by
  simp only [trieNodes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    mem_stringPrefixes_iff, IsNode]

theorem nil_mem_trieNodes (D : List (List (Fin σ))) : [] ∈ trieNodes D :=
  mem_trieNodes_iff.mpr (isNode_nil D)

theorem card_trieNodes_pos (D : List (List (Fin σ))) : 0 < (trieNodes D).card :=
  Finset.card_pos.mpr ⟨[], nil_mem_trieNodes D⟩

/-- The number of edges `m` in the trie `T(D)`, equal to `|V(T(D))| - 1` (`main.tex:86, 165`). -/
def trieEdgeCount (D : List (List (Fin σ))) : ℕ :=
  (trieNodes D).card - 1

theorem card_trieNodes_eq_succ (D : List (List (Fin σ))) :
    (trieNodes D).card = trieEdgeCount D + 1 := by
  unfold trieEdgeCount
  have := card_trieNodes_pos D
  omega

instance instTotalRevLexLe : Std.Total (revLexLe (σ := σ)) :=
  ⟨revLexLe_total⟩

instance instTransRevLexLe : IsTrans (List (Fin σ)) (revLexLe (σ := σ)) :=
  ⟨fun _ _ _ => revLexLe_trans⟩

instance instAntisymmRevLexLe : Std.Antisymm (revLexLe (σ := σ)) :=
  ⟨fun _ _ => revLexLe_antisymm⟩

/-- The list of all trie vertices sorted in increasing reversed-lexicographical order
(`main.tex:167`). -/
def istrList (D : List (List (Fin σ))) : List (List (Fin σ)) :=
  (trieNodes D).sort (revLexLe (σ := σ))

theorem length_istrList (D : List (List (Fin σ))) :
    (istrList D).length = trieEdgeCount D + 1 := by
  rw [istrList, Finset.length_sort, card_trieNodes_eq_succ]

theorem nodup_istrList (D : List (List (Fin σ))) : (istrList D).Nodup :=
  Finset.sort_nodup _ _

theorem mem_istrList_iff {D : List (List (Fin σ))} {u : List (Fin σ)} :
    u ∈ istrList D ↔ IsNode D u := by
  rw [istrList, Finset.mem_sort, mem_trieNodes_iff]

theorem pairwise_istrList (D : List (List (Fin σ))) :
    (istrList D).Pairwise (fun u v => listLt u.reverse v.reverse) := by
  have hle : (istrList D).Pairwise revLexLe := Finset.pairwise_sort _ _
  have hnd : (istrList D).Pairwise (· ≠ ·) := nodup_istrList D
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => h1.resolve_left h2

/-- The vertex string `istr(i)` at Belazzougui/XBW index `i ∈ [0..m]` (`main.tex:201`). -/
def istr (D : List (List (Fin σ))) (i : Fin (trieEdgeCount D + 1)) : List (Fin σ) :=
  (istrList D)[i.val]'(by rw [length_istrList]; exact i.isLt)

theorem isNode_istr (D : List (List (Fin σ))) (i : Fin (trieEdgeCount D + 1)) :
    IsNode D (istr D i) :=
  mem_istrList_iff.mp (List.getElem_mem _)

theorem istr_strictMono (D : List (List (Fin σ))) {i j : Fin (trieEdgeCount D + 1)}
    (hij : i < j) : listLt (istr D i).reverse (istr D j).reverse :=
  List.pairwise_iff_getElem.mp (pairwise_istrList D) i.val j.val
    (by rw [length_istrList]; exact i.isLt) (by rw [length_istrList]; exact j.isLt) hij

theorem istr_injective (D : List (List (Fin σ))) : Function.Injective (istr D) := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hij ▸ istr_strictMono D h) (listLt_irrefl _)
  · exact h
  · exact absurd (hij ▸ istr_strictMono D h) (listLt_irrefl _)

theorem istr_lt_iff {D : List (List (Fin σ))} {i j : Fin (trieEdgeCount D + 1)} :
    i < j ↔ listLt (istr D i).reverse (istr D j).reverse := by
  constructor
  · exact istr_strictMono D
  · intro h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (listLt_irrefl _)
    · exact absurd (listLt_trans h (istr_strictMono D hgt)) (listLt_irrefl _)

theorem istr_zero (D : List (List (Fin σ))) : istr D 0 = [] := by
  by_contra hne
  have hmem : [] ∈ istrList D := mem_istrList_iff.mpr (isNode_nil D)
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hj' : j < trieEdgeCount D + 1 := by rwa [← length_istrList]
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact hne hget
  have hlt := istr_strictMono D (i := (0 : Fin (trieEdgeCount D + 1))) (j := ⟨j, hj'⟩) hj_pos
  have hrev : (istr D ⟨j, hj'⟩).reverse = [] := by
    change ((istrList D)[j]'hj).reverse = []
    rw [hget]; rfl
  rw [hrev] at hlt
  have hnil : ∀ u : List (Fin σ), ¬ listLt u [] := fun u hu => by cases hu
  exact hnil _ hlt

theorem exists_istr_eq (D : List (List (Fin σ))) {u : List (Fin σ)} (hu : IsNode D u) :
    ∃ i : Fin (trieEdgeCount D + 1), istr D i = u := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (mem_istrList_iff.mpr hu)
  exact ⟨⟨j, by rwa [← length_istrList]⟩, hget⟩

/-- The Belazzougui/XBW vertex number `num(u) ∈ [0..m]` of a trie vertex `u` (`main.tex:167`). -/
def num (D : List (List (Fin σ))) (u : List (Fin σ)) (hu : IsNode D u) :
    Fin (trieEdgeCount D + 1) :=
  ⟨(istrList D).idxOf u, by
    rw [← length_istrList]
    exact List.idxOf_lt_length_of_mem (mem_istrList_iff.mpr hu)⟩

theorem istr_num (D : List (List (Fin σ))) {u : List (Fin σ)} (hu : IsNode D u) :
    istr D (num D u hu) = u := by
  simp only [istr, num]
  exact List.getElem_idxOf _

theorem num_istr (D : List (List (Fin σ))) (i : Fin (trieEdgeCount D + 1)) :
    num D (istr D i) (isNode_istr D i) = i :=
  istr_injective D (istr_num D (isNode_istr D i))

/-- Belazzougui numbering order characterization (`main.tex:167`):
`num(u) < num(v) ↔ str(u)^r < str(v)^r` lexicographically. -/
theorem num_lt_iff_reverse_lt {D : List (List (Fin σ))} {u v : List (Fin σ)}
    (hu : IsNode D u) (hv : IsNode D v) :
    num D u hu < num D v hv ↔ listLt u.reverse v.reverse := by
  rw [istr_lt_iff, istr_num, istr_num]

theorem num_nil (D : List (List (Fin σ))) : num D [] (isNode_nil D) = 0 :=
  istr_injective D (by rw [istr_num, istr_zero])

/-! ## Rank, partial rank, select, and transition bit arrays `B_c` and `B` (`main.tex:169`) -/

/-- Number of `1`s in the entire bit array `f : Fin n → Bool`. -/
def popcount {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => f j = true).card

/-- 1-indexed inclusive rank: number of `1`s in `f[0..i]`. -/
def rank1 {n : ℕ} (f : Fin n → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val ≤ i ∧ f j = true).card

/-- Partial rank (`main.tex:169`): returns `none` (`nil`) if `f i = false`,
and `some (rank1 f i)` (the number of ones in `f[0..i]`) if `f i = true`. -/
def partialRank1 {n : ℕ} (f : Fin n → Bool) (i : Fin n) : Option ℕ :=
  if f i then some (rank1 f i.val) else none

/-- 1-indexed select (`main.tex:169`): returns the position of the `k`th one in `f`
(for `1 ≤ k ≤ popcount f`), or `none` if `k = 0` or `k > popcount f`. -/
def select1 {n : ℕ} (f : Fin n → Bool) (k : ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (f j = true ∧ rank1 f j.val = k)

theorem rank1_strictMono_on_ones {n : ℕ} (f : Fin n → Bool) {i j : Fin n}
    (hij : i < j) (hj : f j = true) : rank1 f i.val < rank1 f j.val := by
  unfold rank1
  refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨le_trans hx.1 (le_of_lt hij), hx.2⟩
  · intro hsub
    have hmem : j ∈ Finset.univ.filter (fun x : Fin n => x.val ≤ j.val ∧ f x = true) := by
      simp [hj]
    have := hsub hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact not_le_of_gt hij this.1

theorem rank1_pos_of_true {n : ℕ} (f : Fin n → Bool) {i : Fin n} (hi : f i = true) :
    0 < rank1 f i.val := by
  unfold rank1
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem rank1_le_popcount {n : ℕ} (f : Fin n → Bool) (i : ℕ) :
    rank1 f i ≤ popcount f := by
  unfold rank1 popcount
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2

theorem select1_rank1 {n : ℕ} (f : Fin n → Bool) {i : Fin n} (hi : f i = true) :
    select1 f (rank1 f i.val) = some i := by
  unfold select1
  have huniq : ∀ j : Fin n, (f j = true ∧ rank1 f j.val = rank1 f i.val) ↔ j = i := by
    intro j
    constructor
    · rintro ⟨hj, hr⟩
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact absurd hr (ne_of_lt (rank1_strictMono_on_ones f hlt hi))
      · rfl
      · exact absurd hr.symm (ne_of_lt (rank1_strictMono_on_ones f hgt hj))
    · rintro rfl; exact ⟨hi, rfl⟩
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp [hi], (List.finRange n).take i.val, (List.finRange n).drop (i.val + 1), ?_, ?_⟩
  · have hget : (List.finRange n)[i.val]'(by simp) = i := by simp
    have hsp := List.take_append_getElem (l := List.finRange n) (i := i.val) (by simp)
    rw [hget] at hsp
    have hrest := List.take_append_drop (i.val + 1) (List.finRange n)
    rw [← hsp] at hrest
    simpa [List.append_assoc] using hrest.symm
  · intro b hb
    have hlt : b.val < i.val := by
      have hidx := List.mem_iff_getElem.mp hb
      rcases hidx with ⟨t, ht, rfl⟩
      simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
      simp [List.getElem_take, ht.1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hc
    exact absurd ((huniq b).mp hc) (ne_of_lt hlt)

theorem select1_eq_some_iff {n : ℕ} (f : Fin n → Bool) (k : ℕ) (i : Fin n) :
    select1 f k = some i ↔ f i = true ∧ rank1 f i.val = k := by
  constructor
  · intro h
    have hp := List.find?_some h
    simpa only [decide_eq_true_eq] using hp
  · rintro ⟨hi, rfl⟩
    exact select1_rank1 f hi

/-- Character bit array `B_c[0..m]`: `B_c[i] = 1` iff `next(istr(i), c) ≠ nil` (`main.tex:169`). -/
def bitArrayChar (D : List (List (Fin σ))) (c : Fin σ) : Fin (trieEdgeCount D + 1) → Bool :=
  fun i => decide (IsNode D (istr D i ++ [c]))

private theorem exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ (p : List α) (c : α), l = p ++ [c] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨p, c, rfl⟩
  · exact absurd rfl hl
  · exact ⟨p, c, List.concat_eq_append⟩

/-- Concatenated transition bit array `B` of length `(m + 1) · σ` (`main.tex:169`):
`B[c * (m + 1) + i] = B_c[i]`. -/
def bitArrayB (D : List (List (Fin σ))) : Fin (σ * (trieEdgeCount D + 1)) → Bool :=
  fun idx =>
    let m1 := trieEdgeCount D + 1
    let c : Fin σ :=
      ⟨idx.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
    let i : Fin m1 := ⟨idx.val % m1, Nat.mod_lt _ (Nat.succ_pos _)⟩
    bitArrayChar D c i

theorem bitArrayB_apply (D : List (List (Fin σ))) (c : Fin σ)
    (i : Fin (trieEdgeCount D + 1)) :
    bitArrayB D ⟨c.val * (trieEdgeCount D + 1) + i.val, by
      have hc : c.val + 1 ≤ σ := c.isLt
      have h1 : (c.val + 1) * (trieEdgeCount D + 1) ≤ σ * (trieEdgeCount D + 1) :=
        Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩ = bitArrayChar D c i := by
  let m1 := trieEdgeCount D + 1
  have hm1 : 0 < m1 := Nat.succ_pos _
  have hdiv : (c.val * m1 + i.val) / m1 = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hmod : (c.val * m1 + i.val) % m1 = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  unfold bitArrayB
  dsimp only
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Belazzougui transition identity (`main.tex:169`): for every trie vertex `i` and letter `c`
with `next(istr(i), c) ≠ nil`, `partialRank1 B (c * (m + 1) + i) = some (num(istr(i) ++ [c]))`. -/
theorem partialRank1_bitArrayB_eq_num (D : List (List (Fin σ)))
    (i : Fin (trieEdgeCount D + 1)) (c : Fin σ)
    (hnext : IsNode D (istr D i ++ [c])) :
    let m1 := trieEdgeCount D + 1
    let idx : Fin (σ * m1) := ⟨c.val * m1 + i.val, by
      have hc : c.val + 1 ≤ σ := c.isLt
      have h1 : (c.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
    partialRank1 (bitArrayB D) idx = some (num D (istr D i ++ [c]) hnext).val := by
  dsimp only
  let m1 := trieEdgeCount D + 1
  have hm1 : 0 < m1 := Nat.succ_pos _
  let idx : Fin (σ * m1) := ⟨c.val * m1 + i.val, by
    have hc : c.val + 1 ≤ σ := c.isLt
    have h1 : (c.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
  have htrue : bitArrayB D idx = true := by
    rw [bitArrayB_apply D c i]
    simp [bitArrayChar, hnext]
  change partialRank1 (bitArrayB D) idx = some (num D (istr D i ++ [c]) hnext).val
  simp only [partialRank1, htrue, ↓reduceIte, Option.some.injEq]
  -- Count ones in B at positions ≤ idx vs vertices with num < num(istr i ++ [c]).
  let target : Fin m1 := num D (istr D i ++ [c]) hnext
  change rank1 (bitArrayB D) idx.val = target.val
  have htarget_nonroot : target.val =
      (Finset.univ.filter fun v : Fin m1 => 0 < v.val ∧ v.val ≤ target.val).card := by
    have hpos : 0 < target.val := by
      by_contra h0
      have ht0 : target = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hstr : istr D target = istr D i ++ [c] := istr_num D hnext
      rw [ht0, istr_zero] at hstr
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c []) hstr.symm
    have hset : Finset.univ.filter (fun v : Fin m1 => 0 < v.val ∧ v.val ≤ target.val) =
        (Finset.Icc 1 target.val).attach.image fun x =>
          ⟨x.val, lt_of_le_of_lt (Finset.mem_Icc.mp x.2).2 target.isLt⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.ext_iff]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨v.val, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_Icc.mp hx
    rw [hset, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Fin.val h; exact this)), Finset.card_attach, Nat.card_Icc]
    omega
  rw [htarget_nonroot]
  unfold rank1
  -- Bijection between {j ≤ idx | B[j] = 1} and {v | 0 < v ∧ v ≤ target}
  refine Finset.card_bij
    (fun (j : Fin (σ * m1)) (hj : j ∈ Finset.univ.filter fun j : Fin (σ * m1) =>
        j.val ≤ idx.val ∧ bitArrayB D j = true) =>
      let cj : Fin σ :=
        ⟨j.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
      let ij : Fin m1 := ⟨j.val % m1, Nat.mod_lt _ hm1⟩
      have hnode : IsNode D (istr D ij ++ [cj]) := by
        have hbt := (Finset.mem_filter.mp hj).2.2
        simpa [bitArrayB, bitArrayChar, m1, cj, ij] using hbt
      num D (istr D ij ++ [cj]) hnode) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    set cj : Fin σ := ⟨j.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
    set ij : Fin m1 := ⟨j.val % m1, Nat.mod_lt _ hm1⟩
    have hnode : IsNode D (istr D ij ++ [cj]) := by
      simpa [bitArrayB, bitArrayChar, m1, cj, ij] using hj.2
    constructor
    · by_contra h0
      change ¬ 0 < (num D (istr D ij ++ [cj]) hnode).val at h0
      have hnum0 : num D (istr D ij ++ [cj]) hnode = 0 :=
        Fin.ext (by simp only [Fin.val_zero]; omega)
      have hstr := istr_num D hnode
      rw [hnum0, istr_zero] at hstr
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil cj []) hstr.symm
    · have hj_le : cj.val * m1 + ij.val ≤ c.val * m1 + i.val := by
        have hdm : cj.val * m1 + ij.val = j.val := by
          dsimp [cj, ij]; rw [Nat.mul_comm]; exact Nat.div_add_mod j.val m1
        rw [hdm]; exact hj.1
      have hcle : cj.val ≤ c.val := by
        by_contra hgt
        have : (c.val + 1) * m1 ≤ cj.val * m1 := Nat.mul_le_mul_right m1 (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        have := i.isLt; omega
      rcases eq_or_lt_of_le hcle with hceq | hclt
      · have hce : cj = c := Fin.ext hceq
        have hile : ij.val ≤ i.val := by rw [hceq] at hj_le; omega
        rcases eq_or_lt_of_le hile with hieq | hilt
        · have hie : ij = i := Fin.ext hieq
          subst hce; subst hie; exact le_rfl
        · have hlt_rev : listLt (istr D ij ++ [cj]).reverse (istr D i ++ [c]).reverse := by
            simp only [hce, List.reverse_append, List.reverse_singleton, List.singleton_append]
            exact .cons (istr_strictMono D hilt)
          exact le_of_lt ((num_lt_iff_reverse_lt hnode hnext).mpr hlt_rev)
      · have hlt_rev : listLt (istr D ij ++ [cj]).reverse (istr D i ++ [c]).reverse := by
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact .rel hclt
        exact le_of_lt ((num_lt_iff_reverse_lt hnode hnext).mpr hlt_rev)
  · intro j₁ hj₁ j₂ hj₂ heq
    set c₁ : Fin σ :=
      ⟨j₁.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₁.isLt (Nat.mul_comm _ _))⟩
    set i₁ : Fin m1 := ⟨j₁.val % m1, Nat.mod_lt _ hm1⟩
    set c₂ : Fin σ :=
      ⟨j₂.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₂.isLt (Nat.mul_comm _ _))⟩
    set i₂ : Fin m1 := ⟨j₂.val % m1, Nat.mod_lt _ hm1⟩
    have hn₁ : IsNode D (istr D i₁ ++ [c₁]) := by
      have hbt := (Finset.mem_filter.mp hj₁).2.2
      simpa [bitArrayB, bitArrayChar, m1, c₁, i₁] using hbt
    have hn₂ : IsNode D (istr D i₂ ++ [c₂]) := by
      have hbt := (Finset.mem_filter.mp hj₂).2.2
      simpa [bitArrayB, bitArrayChar, m1, c₂, i₂] using hbt
    have hstr_eq : istr D i₁ ++ [c₁] = istr D i₂ ++ [c₂] := by
      have h := congrArg (istr D) heq
      rwa [istr_num D hn₁, istr_num D hn₂] at h
    have hrev_eq : c₁ :: (istr D i₁).reverse = c₂ :: (istr D i₂).reverse := by
      have := congrArg List.reverse hstr_eq
      simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using this
    have hc_eq : c₁ = c₂ := (List.cons.inj hrev_eq).1
    have hi_eq : i₁ = i₂ := istr_injective D (List.reverse_injective (List.cons.inj hrev_eq).2)
    apply Fin.ext
    have h1 : c₁.val * m1 + i₁.val = j₁.val := by
      dsimp [c₁, i₁]; rw [Nat.mul_comm]; exact Nat.div_add_mod j₁.val m1
    have h2 : c₂.val * m1 + i₂.val = j₂.val := by
      dsimp [c₂, i₂]; rw [Nat.mul_comm]; exact Nat.div_add_mod j₂.val m1
    rw [← h1, ← h2, hc_eq, hi_eq]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hv_ne : istr D v ≠ [] := by
      intro hnil
      have hv0 : v = 0 := istr_injective D (by rw [hnil, istr_zero])
      rw [hv0] at hv; exact lt_irrefl 0 hv.1
    obtain ⟨p, cv, hstr_v⟩ := exists_append_singleton_of_ne_nil hv_ne
    have hp_node : IsNode D p :=
      (isNode_istr D v).of_prefix (hstr_v ▸ List.prefix_append p [cv])
    set iv := num D p hp_node
    let jv : Fin (σ * m1) := ⟨cv.val * m1 + iv.val, by
      have hcv : cv.val + 1 ≤ σ := cv.isLt
      have h1 : (cv.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ hcv
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
    have hjv_node : IsNode D (istr D iv ++ [cv]) := by
      rw [istr_num, ← hstr_v]; exact isNode_istr D v
    have hjv_true : bitArrayB D jv = true := by
      rw [bitArrayB_apply D cv iv]
      simp [bitArrayChar, hjv_node]
    have hjv_le : jv.val ≤ idx.val := by
      have hv_le_rev : revLexLe (istr D v) (istr D i ++ [c]) := by
        rcases eq_or_lt_of_le hv.2 with heq | hlt
        · have hv_eq : v = target := Fin.ext heq
          exact Or.inl (by rw [hv_eq]; exact istr_num D hnext)
        · exact Or.inr (by
            have := istr_strictMono D (i := v) (j := target) hlt
            rwa [istr_num D hnext] at this)
      have hrev_v : (istr D v).reverse = cv :: p.reverse := by
        rw [hstr_v, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hrev_t : (istr D i ++ [c]).reverse = c :: (istr D i).reverse := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rcases hv_le_rev with heq | hlt
      · have heq' : cv :: p.reverse = c :: (istr D i).reverse := by
          rw [← hrev_v, ← hrev_t, heq]
        have ⟨hce, hpe⟩ := List.cons.inj heq'
        have hp_eq : p = istr D i := List.reverse_injective hpe
        have hiv : iv = i := istr_injective D (by rw [istr_num, hp_eq])
        change cv.val * m1 + iv.val ≤ c.val * m1 + i.val
        rw [hce, hiv]
      · rw [hrev_v, hrev_t] at hlt
        cases hlt with
        | rel hclt =>
          change cv.val * m1 + iv.val ≤ c.val * m1 + i.val
          have h1 : (cv.val + 1) * m1 ≤ c.val * m1 := Nat.mul_le_mul_right m1 hclt
          rw [Nat.add_mul, Nat.one_mul] at h1
          have := iv.isLt; omega
        | cons hplt =>
          have hilt : iv < i := by
            rw [istr_lt_iff, istr_num]; exact hplt
          change c.val * m1 + iv.val ≤ c.val * m1 + i.val
          exact Nat.add_le_add_left (le_of_lt hilt) _
    refine ⟨jv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv_le, hjv_true⟩, ?_⟩
    have hdiv : jv.val / m1 = cv.val := by
      change (cv.val * m1 + iv.val) / m1 = cv.val
      rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt iv.isLt, Nat.add_zero]
    have hmod : jv.val % m1 = iv.val := by
      change (cv.val * m1 + iv.val) % m1 = iv.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt iv.isLt]
    apply istr_injective D
    rw [istr_num]
    have hc_eq : (⟨jv.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq jv.isLt (Nat.mul_comm _ _))⟩ :
        Fin σ) = cv := Fin.ext hdiv
    have hi_eq : (⟨jv.val % m1, Nat.mod_lt _ hm1⟩ : Fin m1) = iv := Fin.ext hmod
    rw [hc_eq, hi_eq, istr_num, ← hstr_v]

/-- Total number of `1`s in `B` equals `m = trieEdgeCount D` (`main.tex:176`). -/
theorem popcount_bitArrayB (D : List (List (Fin σ))) :
    popcount (bitArrayB D) = trieEdgeCount D := by
  let m1 := trieEdgeCount D + 1
  have hm1 : 0 < m1 := Nat.succ_pos _
  unfold popcount
  have hnonroot : trieEdgeCount D =
      (Finset.univ.filter fun v : Fin m1 => 0 < v.val).card := by
    have hset : Finset.univ.filter (fun v : Fin m1 => 0 < v.val) =
        Finset.univ.erase (0 : Fin m1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  refine Eq.trans ?_ hnonroot.symm
  refine Finset.card_bij
    (fun (j : Fin (σ * m1)) (hj : j ∈ Finset.univ.filter fun j : Fin (σ * m1) =>
        bitArrayB D j = true) =>
      let cj : Fin σ :=
        ⟨j.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
      let ij : Fin m1 := ⟨j.val % m1, Nat.mod_lt _ hm1⟩
      have hnode : IsNode D (istr D ij ++ [cj]) := by
        have hbt := (Finset.mem_filter.mp hj).2
        simpa [bitArrayB, bitArrayChar, m1, cj, ij] using hbt
      num D (istr D ij ++ [cj]) hnode) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    set cj : Fin σ := ⟨j.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
    set ij : Fin m1 := ⟨j.val % m1, Nat.mod_lt _ hm1⟩
    have hnode : IsNode D (istr D ij ++ [cj]) := by
      simpa [bitArrayB, bitArrayChar, m1, cj, ij] using hj
    by_contra h0
    change ¬ 0 < (num D (istr D ij ++ [cj]) hnode).val at h0
    have hnum0 : num D (istr D ij ++ [cj]) hnode = 0 :=
      Fin.ext (by simp only [Fin.val_zero]; omega)
    have hstr := istr_num D hnode
    rw [hnum0, istr_zero] at hstr
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil cj []) hstr.symm
  · intro j₁ hj₁ j₂ hj₂ heq
    set c₁ : Fin σ :=
      ⟨j₁.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₁.isLt (Nat.mul_comm _ _))⟩
    set i₁ : Fin m1 := ⟨j₁.val % m1, Nat.mod_lt _ hm1⟩
    set c₂ : Fin σ :=
      ⟨j₂.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₂.isLt (Nat.mul_comm _ _))⟩
    set i₂ : Fin m1 := ⟨j₂.val % m1, Nat.mod_lt _ hm1⟩
    have hn₁ : IsNode D (istr D i₁ ++ [c₁]) := by
      simpa [bitArrayB, bitArrayChar, m1, c₁, i₁] using (Finset.mem_filter.mp hj₁).2
    have hn₂ : IsNode D (istr D i₂ ++ [c₂]) := by
      simpa [bitArrayB, bitArrayChar, m1, c₂, i₂] using (Finset.mem_filter.mp hj₂).2
    have hstr_eq : istr D i₁ ++ [c₁] = istr D i₂ ++ [c₂] := by
      have h := congrArg (istr D) heq
      rwa [istr_num D hn₁, istr_num D hn₂] at h
    have hrev_eq : c₁ :: (istr D i₁).reverse = c₂ :: (istr D i₂).reverse := by
      have := congrArg List.reverse hstr_eq
      simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using this
    have hc_eq : c₁ = c₂ := (List.cons.inj hrev_eq).1
    have hi_eq : i₁ = i₂ := istr_injective D (List.reverse_injective (List.cons.inj hrev_eq).2)
    apply Fin.ext
    have h1 : c₁.val * m1 + i₁.val = j₁.val := by
      dsimp [c₁, i₁]; rw [Nat.mul_comm]; exact Nat.div_add_mod j₁.val m1
    have h2 : c₂.val * m1 + i₂.val = j₂.val := by
      dsimp [c₂, i₂]; rw [Nat.mul_comm]; exact Nat.div_add_mod j₂.val m1
    rw [← h1, ← h2, hc_eq, hi_eq]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hv_ne : istr D v ≠ [] := by
      intro hnil
      have hv0 : v = 0 := istr_injective D (by rw [hnil, istr_zero])
      rw [hv0] at hv; exact lt_irrefl 0 hv
    obtain ⟨p, cv, hstr_v⟩ := exists_append_singleton_of_ne_nil hv_ne
    have hp_node : IsNode D p :=
      (isNode_istr D v).of_prefix (hstr_v ▸ List.prefix_append p [cv])
    set iv := num D p hp_node
    let jv : Fin (σ * m1) := ⟨cv.val * m1 + iv.val, by
      have hcv : cv.val + 1 ≤ σ := cv.isLt
      have h1 : (cv.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ hcv
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
    have hjv_node : IsNode D (istr D iv ++ [cv]) := by
      rw [istr_num, ← hstr_v]; exact isNode_istr D v
    have hjv_true : bitArrayB D jv = true := by
      rw [bitArrayB_apply D cv iv]
      simp [bitArrayChar, hjv_node]
    refine ⟨jv, by simp [hjv_true], ?_⟩
    have hdiv : jv.val / m1 = cv.val := by
      change (cv.val * m1 + iv.val) / m1 = cv.val
      rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt iv.isLt, Nat.add_zero]
    have hmod : jv.val % m1 = iv.val := by
      change (cv.val * m1 + iv.val) % m1 = iv.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt iv.isLt]
    apply istr_injective D
    rw [istr_num]
    have hc_eq : (⟨jv.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq jv.isLt (Nat.mul_comm _ _))⟩ :
        Fin σ) = cv := Fin.ext hdiv
    have hi_eq : (⟨jv.val % m1, Nat.mod_lt _ hm1⟩ : Fin m1) = iv := Fin.ext hmod
    rw [hc_eq, hi_eq, istr_num, ← hstr_v]

/-- Belazzougui `parent_edge` identity (`main.tex:295`): for any non-root vertex `v` with
`istr(v) = p ++ [c]`, `select1 B v.val = some x` where `x % (m + 1) = num(p)` and
`x / (m + 1) = c`. -/
theorem select1_bitArrayB_eq_parent_edge (D : List (List (Fin σ)))
    (p : List (Fin σ)) (hp : IsNode D p) (c : Fin σ) (hpc : IsNode D (p ++ [c])) :
    let m1 := trieEdgeCount D + 1
    ∃ x : Fin (σ * m1),
      select1 (bitArrayB D) (num D (p ++ [c]) hpc).val = some x ∧
      x.val % m1 = (num D p hp).val ∧
      x.val / m1 = c.val := by
  let m1 := trieEdgeCount D + 1
  have hm1 : 0 < m1 := Nat.succ_pos _
  let i := num D p hp
  have hnext : IsNode D (istr D i ++ [c]) := by rwa [istr_num]
  let idx : Fin (σ * m1) := ⟨c.val * m1 + i.val, by
    have hc : c.val + 1 ≤ σ := c.isLt
    have h1 : (c.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
  have hpr : partialRank1 (bitArrayB D) idx = some (num D (istr D i ++ [c]) hnext).val :=
    partialRank1_bitArrayB_eq_num D i c hnext
  have htrue : bitArrayB D idx = true := by
    rw [bitArrayB_apply D c i]; simp [bitArrayChar, hnext]
  simp only [partialRank1, htrue, ↓reduceIte, Option.some.injEq] at hpr
  have hnum_eq : num D (istr D i ++ [c]) hnext = num D (p ++ [c]) hpc := by
    apply istr_injective D; simp [istr_num, i]
  rw [hnum_eq] at hpr
  refine ⟨idx, ?_, ?_, ?_⟩
  · rw [← hpr]; exact select1_rank1 (bitArrayB D) htrue
  · change (c.val * m1 + i.val) % m1 = i.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  · change (c.val * m1 + i.val) / m1 = c.val
    rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt i.isLt, Nat.add_zero]

theorem popcount_eq_card_filter {n : ℕ} (f : Fin n → Bool) :
    popcount f = (Finset.univ.filter fun i : Fin n => f i = true).card := by
  rw [popcount]

theorem rank1_eq_card_filter {n : ℕ} (f : Fin n → Bool) (k : ℕ) :
    rank1 f k = (Finset.univ.filter fun i : Fin n => i.val ≤ k ∧ f i = true).card := by
  rw [rank1]

theorem partialRank1_apply {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    partialRank1 f i = if f i = true then some (rank1 f i.val) else none := by
  rw [partialRank1]

theorem trieEdgeCount_nil : trieEdgeCount ([] : List (List (Fin σ))) = 0 := by
  simp [trieEdgeCount, trieNodes]

theorem bitArrayChar_eq_true_iff (D : List (List (Fin σ))) (c : Fin σ)
    (i : Fin (trieEdgeCount D + 1)) :
    bitArrayChar D c i = true ↔ IsNode D (istr D i ++ [c]) := by
  simp [bitArrayChar]

theorem bitArrayB_eq_true_iff (D : List (List (Fin σ)))
    (j : Fin (σ * (trieEdgeCount D + 1))) :
    let m1 := trieEdgeCount D + 1
    let cj : Fin σ :=
      ⟨j.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
    let ij : Fin m1 := ⟨j.val % m1, Nat.mod_lt _ (Nat.succ_pos _)⟩
    bitArrayB D j = true ↔ bitArrayChar D cj ij = true := by
  simp [bitArrayB]

theorem num_eq_zero_of_eq_nil (D : List (List (Fin σ))) {u : List (Fin σ)} (hu : IsNode D u)
    (h : u = []) : num D u hu = 0 := by
  apply istr_injective D
  rw [istr_num, istr_zero, h]

theorem sum_card_bitArrayChar_eq_trieEdgeCount (D : List (List (Fin σ))) :
    ∑ c : Fin σ, (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
      bitArrayChar D c i = true).card = trieEdgeCount D := by
  refine Eq.trans ?_ (popcount_bitArrayB D)
  rw [popcount_eq_card_filter]
  let m1 := trieEdgeCount D + 1
  have hm1 : 0 < m1 := Nat.succ_pos _
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun (p : Σ _ : Fin σ, Fin m1) _ =>
      ⟨p.1.val * m1 + p.2.val, by
        have hc : p.1.val + 1 ≤ σ := p.1.isLt
        have h1 : (p.1.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ hc
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hp2 : p.2.val < m1 := p.2.isLt
        change p.1.val * m1 + p.2.val < σ * m1; omega⟩) ?_ ?_ ?_
  · intro ⟨c, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    rw [bitArrayB_apply D c i]; exact hp
  · intro ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ heq
    have hval : c₁.val * m1 + i₁.val = c₂.val * m1 + i₂.val := congrArg Fin.val heq
    have hc : c₁.val = c₂.val := by
      have h1 : (c₁.val * m1 + i₁.val) / m1 = c₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt i₁.isLt, Nat.add_zero]
      have h2 : (c₂.val * m1 + i₂.val) / m1 = c₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt i₂.isLt, Nat.add_zero]
      rw [← h1, ← h2, hval]
    have hi : i₁.val = i₂.val := by rw [hc] at hval; omega
    have hce : c₁ = c₂ := Fin.ext hc
    have hie : i₁ = i₂ := Fin.ext hi
    subst hce; subst hie; rfl
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let cj : Fin σ :=
      ⟨j.val / m1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
    let ij : Fin m1 := ⟨j.val % m1, Nat.mod_lt _ hm1⟩
    refine ⟨⟨cj, ij⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact (bitArrayB_eq_true_iff D j).mp hj
    · apply Fin.ext
      change (j.val / m1) * m1 + j.val % m1 = j.val
      rw [Nat.mul_comm]; exact Nat.div_add_mod j.val m1

end TrieXBW

end Papers.arxiv_1811_01248
