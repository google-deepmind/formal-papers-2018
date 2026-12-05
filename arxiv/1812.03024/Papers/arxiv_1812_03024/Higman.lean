module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erhard Aichinger, Florian Aichinger, "Dickson's Lemma, Higman's Theorem and Beyond: a survey of
some basic results in order theory", arXiv:1812.03024, https://arxiv.org/abs/1812.03024. Original
paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1812_03024.OrderBasics

import Mathlib.Basic.Finite.Set
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Nth

/-!
# Higman's Word-Embedding Ordering and Upward Closed Languages

This module formalizes the word-embedding ordering `≤_e` from Section 1 and Section 5 of
Erhard Aichinger and Florian Aichinger, *Dickson's Lemma, Higman's Theorem and Beyond: a survey of
some basic results in order theory* (`arXiv:1812.03024`):

1. **Recursive word-embedding order (`WordEmbed`, `EmbedWord A`)**: defines `u ≤_e v` by recursion
   on `u` (`[] ≤_e y`; `(a :: u) ≤_e y ↔ ∃ v w, y = v ++ a :: w ∧ u ≤_e w`), proves exact
   equivalence with Mathlib's scattered sublist `List.Sublist` (`u <+ v`), and equips `EmbedWord A`
   with the canonical `PartialOrder`.
2. **Higman's Theorem (`higman_no_desc_no_antichain`)**: Theorem 1.2(1), showing that for any
   finite alphabet `A`, `(EmbedWord A, ≤_e)` has no descending chain and no antichain, proved
   following the paper's Nash-Williams minimal bad sequence argument.
3. **Left quotients `a⁻¹ X` and starting letters of minimal elements `Som(X)`**: defines
   `leftQuotWord` and `som`, proving the three parts of Lemma 5.1: (1) `X ≤ a⁻¹ X`,
   (2) `a ∈ Som(X) → X < a⁻¹ X`, and (3) `X ≠ univ` with `∀ b ∈ Som(X), b⁻¹ X ≤ b⁻¹ Y` implies
   `X ≤ Y`.
4. **Nash-Williams / Ramsey proof for `(U(A*, ≤_e), ⊆)`
   (`higman_upwardClosed_no_asc_no_antichain`)**: Theorem 1.2(2), showing that for any finite
   alphabet `A`, `(UpwardClosed (EmbedWord A), ⊆)` has no ascending chain and no antichain, using
   maximal co-bad sequences, `Som(X)`, and `2`-subset Infinite Ramsey coloring.

## Main declarations

- `Papers.arxiv_1812_03024.WordEmbed`, `Papers.arxiv_1812_03024.wordEmbed_nil`,
  `Papers.arxiv_1812_03024.wordEmbed_cons`, `Papers.arxiv_1812_03024.wordEmbed_iff_sublist`:
  recursive word-embedding relation `≤_e` and equivalence with `List.Sublist`.
- `Papers.arxiv_1812_03024.EmbedWord`, `Papers.arxiv_1812_03024.EmbedWord.ofList`,
  `Papers.arxiv_1812_03024.EmbedWord.toList`, `Papers.arxiv_1812_03024.EmbedWord.instPartialOrder`,
  `Papers.arxiv_1812_03024.EmbedWord.le_iff_sublist`: canonical carrier `(A*, ≤_e)`.
- `Papers.arxiv_1812_03024.higman_no_desc_no_antichain`: Theorem 1.2(1).
- `Papers.arxiv_1812_03024.leftQuotWord`, `Papers.arxiv_1812_03024.mem_leftQuotWord_iff`,
  `Papers.arxiv_1812_03024.som`, `Papers.arxiv_1812_03024.mem_som_iff`: left quotient `a⁻¹ X` and
  starting letters of minimal elements `Som(X)`.
- `Papers.arxiv_1812_03024.le_leftQuotWord`,
  `Papers.arxiv_1812_03024.lt_leftQuotWord_of_mem_som`,
  `Papers.arxiv_1812_03024.le_of_forall_mem_som`: the three parts of Lemma 5.1.
- `Papers.arxiv_1812_03024.higman_upwardClosed_no_asc_no_antichain`,
  `Papers.arxiv_1812_03024.higman_thm`: Theorem 1.2(2) and the combined Theorem 1.2.
-/

public section

namespace Papers.arxiv_1812_03024

open scoped List

section WordEmbedding

variable {A : Type*}

/-- Recursive definition of the word-embedding order `u ≤_e v`: the empty word embeds into every
word, and `a :: u` embeds into `y` iff `y = v ++ a :: w` for some words `v, w` with `u ≤_e w`. -/
@[expose] def WordEmbed : List A → List A → Prop
  | [], _ => True
  | a :: u, y => ∃ v w : List A, y = v ++ a :: w ∧ WordEmbed u w

/-- The empty word embeds into every word under `WordEmbed`. -/
@[simp, grind =]
theorem wordEmbed_nil (y : List A) : WordEmbed [] y ↔ True :=
  Iff.rfl

/-- Cons characterization of `WordEmbed`. -/
@[grind =]
theorem wordEmbed_cons (a : A) (u y : List A) :
    WordEmbed (a :: u) y ↔ ∃ v w : List A, y = v ++ a :: w ∧ WordEmbed u w :=
  Iff.rfl

/-- The recursive word-embedding relation `WordEmbed u y` coincides with Mathlib's scattered
sublist relation `u <+ y`. -/
theorem wordEmbed_iff_sublist {u y : List A} : WordEmbed u y ↔ u <+ y := by
  induction u generalizing y with
  | nil =>
    simp only [wordEmbed_nil, List.nil_sublist]
  | cons a u ih =>
    rw [wordEmbed_cons]
    constructor
    · rintro ⟨v, w, rfl, huw⟩
      have hsub : u <+ w := ih.mp huw
      have hcons : a :: u <+ a :: w := List.Sublist.cons_cons a hsub
      exact hcons.trans (List.sublist_append_right v (a :: w))
    · intro hsub
      induction y with
      | nil => cases hsub
      | cons b y ihy =>
        cases hsub with
        | cons _ h =>
          obtain ⟨v, w, heq, huw⟩ := ihy h
          exact ⟨b :: v, w, by simp [heq], huw⟩
        | cons_cons _ h =>
          exact ⟨[], y, rfl, ih.mpr h⟩

/-- The partially ordered set `(A*, ≤_e)` of finite words over an alphabet `A` equipped with
Higman's word-embedding partial order `≤_e`. -/
@[ext]
structure EmbedWord (A : Type*) where
  /-- The underlying word in `List A`. -/
  toList : List A

namespace EmbedWord

/-- Wrap a `List A` as an element of `EmbedWord A`. -/
@[expose] def ofList (u : List A) : EmbedWord A :=
  ⟨u⟩

/-- Definitional formula for `EmbedWord.ofList`. -/
theorem ofList_def (u : List A) : ofList u = ⟨u⟩ :=
  rfl

/-- Projection of `EmbedWord.ofList`. -/
@[simp, grind =]
theorem toList_ofList (u : List A) : (ofList u).toList = u :=
  rfl

/-- Reconstruction from `EmbedWord.toList`. -/
@[simp, grind =]
theorem ofList_toList (u : EmbedWord A) : ofList u.toList = u :=
  rfl

/-- Canonical equivalence `EmbedWord A ≃ List A`. -/
@[expose] def equivList : EmbedWord A ≃ List A where
  toFun := toList
  invFun := ofList
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial order on `EmbedWord A` given by Higman's embedding relation `≤_e`. -/
instance instPartialOrder : PartialOrder (EmbedWord A) where
  le u v := WordEmbed u.toList v.toList
  le_refl u := wordEmbed_iff_sublist.mpr (List.Sublist.refl u.toList)
  le_trans u v w huv hvw :=
    wordEmbed_iff_sublist.mpr ((wordEmbed_iff_sublist.mp huv).trans (wordEmbed_iff_sublist.mp hvw))
  le_antisymm u v huv hvu := by
    apply EmbedWord.ext
    have h1 : u.toList <+ v.toList := wordEmbed_iff_sublist.mp huv
    have h2 : v.toList <+ u.toList := wordEmbed_iff_sublist.mp hvu
    exact List.Sublist.antisymm h1 h2

/-- Order characterization on `EmbedWord A` via `WordEmbed`. -/
theorem le_iff_wordEmbed {u v : EmbedWord A} : u ≤ v ↔ WordEmbed u.toList v.toList :=
  Iff.rfl

/-- Order characterization on `EmbedWord A` via `List.Sublist`. -/
@[simp, grind =]
theorem le_iff_sublist {u v : EmbedWord A} : u ≤ v ↔ u.toList <+ v.toList :=
  wordEmbed_iff_sublist

/-- Strict inequality `u < v` in `(A*, ≤_e)` implies strictly smaller word length. -/
theorem length_lt_of_lt {u v : EmbedWord A} (h : u < v) : u.toList.length < v.toList.length := by
  have hsub : u.toList <+ v.toList := le_iff_sublist.mp h.le
  have hle : u.toList.length ≤ v.toList.length := hsub.length_le
  refine lt_of_le_of_ne hle fun heq ↦ h.ne ?_
  exact EmbedWord.ext (hsub.eq_of_length heq)

/-- The empty word embeds into every word `u : EmbedWord A`. -/
theorem nil_le (u : EmbedWord A) : ofList [] ≤ u :=
  le_iff_sublist.mpr (List.nil_sublist u.toList)

/-- Prepending a letter strictly increases a word in `(A*, ≤_e)`. -/
theorem lt_cons (a : A) (u : EmbedWord A) : u < ofList (a :: u.toList) := by
  refine lt_of_le_of_ne (le_iff_sublist.mpr (List.sublist_cons_self a u.toList)) fun h ↦ ?_
  have hlen := congrArg (fun x : EmbedWord A ↦ x.toList.length) h
  simp only [toList_ofList, List.length_cons] at hlen
  omega

/-- `(A*, ≤_e)` has no infinite descending chain for any alphabet `A`. -/
theorem no_descendingChain : ¬ ∃ u : ℕ → EmbedWord A, IsDescendingChain u := by
  rintro ⟨u, hu⟩
  have hdesc : IsDescendingChain (fun i ↦ (u i).toList.length) :=
    fun i ↦ length_lt_of_lt (hu i)
  exact exists_no_desc_no_antichain_nat.1 ⟨_, hdesc⟩

end EmbedWord

/-- **Higman's Theorem** (Theorem 1.2(1)): for any finite alphabet `A`, `(EmbedWord A, ≤_e)` has no
descending chain and no antichain. -/
theorem higman_no_desc_no_antichain [Finite A] :
    (¬ ∃ u : ℕ → EmbedWord A, IsDescendingChain u) ∧
      (¬ ∃ u : ℕ → EmbedWord A, IsAntichainSeq u) := by
  refine ⟨EmbedWord.no_descendingChain, ?_⟩
  intro hant
  obtain ⟨u, hu_bad, hu_min⟩ := exists_isMinimalBadSeq EmbedWord.no_descendingChain hant
  have hne (i : ℕ) : (u i).toList ≠ [] := by
    intro hnil
    refine hu_bad (Nat.lt_succ_self i) ?_
    change u i ≤ u (i + 1)
    rw [EmbedWord.le_iff_sublist, hnil]
    exact List.nil_sublist _
  let a (i : ℕ) : A := (u i).toList.head (hne i)
  let v (i : ℕ) : EmbedWord A := EmbedWord.ofList (u i).toList.tail
  have hcons (i : ℕ) : a i :: (v i).toList = (u i).toList := List.cons_head_tail (hne i)
  obtain ⟨b, t, ht, htb⟩ : ∃ (b : A) (t : ℕ → ℕ), StrictMono t ∧ ∀ i : ℕ, a (t i) = b := by
    classical
    obtain ⟨b, hb_inf⟩ : ∃ b : A, {n : ℕ | a n = b}.Infinite := by
      by_contra hfin
      push Not at hfin
      have hunion : (Set.univ : Set ℕ) = ⋃ b : A, {n : ℕ | a n = b} := by
        ext n
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact ⟨a n, rfl⟩
      have huniv_fin : (Set.univ : Set ℕ).Finite := hunion ▸ Set.finite_iUnion hfin
      exact Set.infinite_univ huniv_fin
    refine ⟨b, Nat.nth (fun n ↦ a n = b), Nat.nth_strictMono hb_inf, fun i ↦ ?_⟩
    exact Nat.nth_mem_of_infinite hb_inf i
  let y (k : ℕ) : EmbedWord A := if k < t 0 then u k else v (t (k - t 0))
  have hv_lt : v (t 0) < u (t 0) := by
    have heq : EmbedWord.ofList (a (t 0) :: (v (t 0)).toList) = u (t 0) :=
      EmbedWord.ext (hcons (t 0))
    simpa only [heq] using EmbedWord.lt_cons (a (t 0)) (v (t 0))
  have hgood : IsGoodSeq y :=
    hu_min (t 0) (v (t 0)) hv_lt y
      (fun k hk ↦ by simp only [y, hk, ↓reduceIte])
      (by simp only [y, lt_irrefl, ↓reduceIte, Nat.sub_self])
  rcases hgood with ⟨i, j, hij, hle⟩
  by_cases hj : j < t 0
  · have hi : i < t 0 := lt_trans hij hj
    simp only [y, hi, hj, ↓reduceIte] at hle
    exact hu_bad hij hle
  · by_cases hi : i < t 0
    · simp only [y, hi, hj, ↓reduceIte] at hle
      have hvt : v (t (j - t 0)) ≤ u (t (j - t 0)) := by
        have heq : EmbedWord.ofList (a (t (j - t 0)) :: (v (t (j - t 0))).toList) =
            u (t (j - t 0)) := EmbedWord.ext (hcons (t (j - t 0)))
        simpa only [heq] using (EmbedWord.lt_cons (a (t (j - t 0))) (v (t (j - t 0)))).le
      have hij' : i < t (j - t 0) := lt_of_lt_of_le hi (ht.monotone (Nat.zero_le _))
      exact hu_bad hij' (hle.trans hvt)
    · simp only [y, hi, hj, ↓reduceIte] at hle
      have hm : i - t 0 < j - t 0 := by omega
      have hsub : (u (t (i - t 0))).toList <+ (u (t (j - t 0))).toList := by
        rw [← hcons (t (i - t 0)), ← hcons (t (j - t 0)), htb (i - t 0), htb (j - t 0)]
        exact List.Sublist.cons_cons b (EmbedWord.le_iff_sublist.mp hle)
      exact hu_bad (ht hm) (EmbedWord.le_iff_sublist.mpr hsub)

end WordEmbedding

section LeftQuotAndSom

variable {A : Type*}

/-- Left quotient `a⁻¹ X = {y ∈ A* | a :: y ∈ X}` of an upward closed subset `X` of `(A*, ≤_e)` by
a letter `a ∈ A`. -/
@[expose] def leftQuotWord (a : A) (X : UpwardClosed (EmbedWord A)) :
    UpwardClosed (EmbedWord A) where
  carrier := {y : EmbedWord A | EmbedWord.ofList (a :: y.toList) ∈ X}
  upper' := by
    intro u v huv hu
    have hsub : (a :: u.toList) <+ (a :: v.toList) :=
      List.Sublist.cons_cons a (EmbedWord.le_iff_sublist.mp huv)
    exact X.isUpperSet (EmbedWord.le_iff_sublist.mpr hsub) hu

/-- Definitional formula for `leftQuotWord`. -/
theorem leftQuotWord_def (a : A) (X : UpwardClosed (EmbedWord A)) :
    (leftQuotWord a X : Set (EmbedWord A)) =
      {y : EmbedWord A | EmbedWord.ofList (a :: y.toList) ∈ X} :=
  rfl

/-- Membership characterization for `leftQuotWord`: `y ∈ a⁻¹ X ↔ a :: y ∈ X`. -/
@[simp, grind =]
theorem mem_leftQuotWord_iff {a : A} {X : UpwardClosed (EmbedWord A)} {y : EmbedWord A} :
    y ∈ leftQuotWord a X ↔ EmbedWord.ofList (a :: y.toList) ∈ X :=
  Iff.rfl

/-- Starting letters of minimal elements of an upward closed subset `X` of `(A*, ≤_e)`:
`Som(X) = {a ∈ A | ∃ u ∈ A*, a :: u is minimal in X}`. -/
@[expose] def som (X : UpwardClosed (EmbedWord A)) : Set A :=
  {a : A | ∃ u : EmbedWord A, Minimal (· ∈ X) (EmbedWord.ofList (a :: u.toList))}

/-- Definitional formula for `som`. -/
theorem som_def (X : UpwardClosed (EmbedWord A)) :
    som X = {a : A | ∃ u : EmbedWord A, Minimal (· ∈ X) (EmbedWord.ofList (a :: u.toList))} :=
  rfl

/-- Membership characterization for `som`. -/
@[grind =]
theorem mem_som_iff {X : UpwardClosed (EmbedWord A)} {a : A} :
    a ∈ som X ↔ ∃ u : EmbedWord A, Minimal (· ∈ X) (EmbedWord.ofList (a :: u.toList)) :=
  Iff.rfl

/-- Lemma 5.1(1): for any upward closed subset `X` of `(A*, ≤_e)` and any letter `a : A`,
`X ⊆ a⁻¹ X`. -/
theorem le_leftQuotWord (a : A) (X : UpwardClosed (EmbedWord A)) :
    X ≤ leftQuotWord a X := by
  intro x hx
  exact mem_leftQuotWord_iff.mpr (X.isUpperSet (EmbedWord.lt_cons a x).le hx)

/-- Lemma 5.1(2): if `a ∈ som X`, then the inclusion `X ⊂ a⁻¹ X` is strict. -/
theorem lt_leftQuotWord_of_mem_som {a : A} {X : UpwardClosed (EmbedWord A)} (ha : a ∈ som X) :
    X < leftQuotWord a X := by
  refine lt_of_le_of_ne (le_leftQuotWord a X) fun heq ↦ ?_
  obtain ⟨y, hy_min⟩ := mem_som_iff.mp ha
  have hy_in : y ∈ leftQuotWord a X := mem_leftQuotWord_iff.mpr hy_min.1
  rw [← heq] at hy_in
  have hlt : y < EmbedWord.ofList (a :: y.toList) := EmbedWord.lt_cons a y
  exact hlt.not_ge (hy_min.2 hy_in hlt.le)

/-- Lemma 5.1(3): if `X ≠ UpwardClosed.univ` and `b⁻¹ X ⊆ b⁻¹ Y` for every `b ∈ som X`, then
`X ⊆ Y`. -/
theorem le_of_forall_mem_som {X Y : UpwardClosed (EmbedWord A)}
    (hX : X ≠ UpwardClosed.univ)
    (h : ∀ b ∈ som X, leftQuotWord b X ≤ leftQuotWord b Y) :
    X ≤ Y := by
  intro x hx
  have hwf : WellFoundedLT (EmbedWord A) :=
    not_exists_isDescendingChain_iff_wellFoundedLT.mp EmbedWord.no_descendingChain
  let S : Set (EmbedWord A) := {y : EmbedWord A | y ∈ X ∧ y ≤ x}
  obtain ⟨y, hyS, hy_min_S⟩ := exists_minimal_of_wellFoundedLT (· ∈ S) ⟨x, hx, le_rfl⟩
  have hy_min : Minimal (· ∈ X) y := by
    refine ⟨hyS.1, fun z hz hzy ↦ ?_⟩
    exact hy_min_S ⟨hz, hzy.trans hyS.2⟩ hzy
  cases hlist : y.toList with
  | nil =>
    exfalso
    apply hX
    apply UpwardClosed.ext
    ext w
    have hynil : EmbedWord.ofList [] = y := EmbedWord.ext hlist.symm
    exact ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ X.isUpperSet (hynil ▸ EmbedWord.nil_le w) hyS.1⟩
  | cons b z =>
    have hy_eq : EmbedWord.ofList (b :: z) = y := EmbedWord.ext hlist.symm
    have hb_som : b ∈ som X := by
      refine mem_som_iff.mpr ⟨EmbedWord.ofList z, ?_⟩
      simpa only [EmbedWord.toList_ofList, hy_eq] using hy_min
    have hz_in_X : EmbedWord.ofList z ∈ leftQuotWord b X := by
      rw [mem_leftQuotWord_iff]
      simpa only [EmbedWord.toList_ofList, hy_eq] using hyS.1
    have hz_in_Y : EmbedWord.ofList z ∈ leftQuotWord b Y := h b hb_som hz_in_X
    rw [mem_leftQuotWord_iff] at hz_in_Y
    have hy_in_Y : y ∈ Y := by
      simpa only [EmbedWord.toList_ofList, hy_eq] using hz_in_Y
    exact Y.isUpperSet hyS.2 hy_in_Y

/-- Theorem 1.2(2): for any finite alphabet `A`, `(UpwardClosed (EmbedWord A), ⊆)` has no ascending
chain and no antichain. -/
theorem higman_upwardClosed_no_asc_no_antichain [Finite A] :
    (¬ ∃ C : ℕ → UpwardClosed (EmbedWord A), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (EmbedWord A), IsAntichainSeq F) := by
  have hnasc : ¬ ∃ C : ℕ → UpwardClosed (EmbedWord A), IsAscendingChain C :=
    no_desc_and_no_antichain_iff_no_asc_upwardClosed.mp higman_no_desc_no_antichain
  refine ⟨hnasc, ?_⟩
  intro hant
  obtain ⟨X, hX_cobad, hX_max⟩ := exists_maximal_coBadSeq hnasc hant
  classical
  have : Fintype A := Fintype.ofFinite A
  have hfinSet : Finite (Set A) := inferInstance
  obtain ⟨B, t, ht, hsom_t⟩ :
      ∃ (B : Set A) (t : ℕ → ℕ), StrictMono t ∧ ∀ i : ℕ, som (X (t i)) = B := by
    obtain ⟨B, hB_inf⟩ : ∃ B : Set A, {n : ℕ | som (X n) = B}.Infinite := by
      by_contra hfin
      push Not at hfin
      have hunion : (Set.univ : Set ℕ) = ⋃ B : Set A, {n : ℕ | som (X n) = B} := by
        ext n
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact ⟨som (X n), rfl⟩
      exact Set.infinite_univ (hunion ▸ Set.finite_iUnion hfin)
    exact ⟨B, Nat.nth (fun n ↦ som (X n) = B), Nat.nth_strictMono hB_inf,
      fun i ↦ Nat.nth_mem_of_infinite hB_inf i⟩
  let color : (Fin 2 → ℕ) → (B → Bool) := fun v b ↦
    decide (leftQuotWord b.1 (X (t (v 1))) ≤ leftQuotWord b.1 (X (t (v 0))))
  obtain ⟨C, r, hr, hmono⟩ := exists_strictMono_tuple_color color
  let s : ℕ → ℕ := t ∘ r
  have hs : StrictMono s := ht.comp hr
  have hsom_s (i : ℕ) : som (X (s i)) = B := hsom_t (r i)
  have hpair {i j : ℕ} (hij : i < j) (b : B) :
      decide (leftQuotWord b.1 (X (s j)) ≤ leftQuotWord b.1 (X (s i))) = C b := by
    let v : Fin 2 → ℕ := fun k ↦ if k.1 = 0 then i else j
    have hv : StrictMono v := fun k l hkl ↦ by
      have hk : k.1 = 0 := by omega
      have hl : l.1 ≠ 0 := by omega
      simpa only [v, hk, hl, ↓reduceIte] using hij
    have heq := congrFun (hmono v hv) b
    simpa only [color, Function.comp_apply, s, v, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero] using heq
  have hCtrue : ∀ b : B, C b = true := by
    intro b
    by_contra hfalse
    have hCf : C b = false := Bool.eq_false_iff.mpr hfalse
    let Y (k : ℕ) : UpwardClosed (EmbedWord A) :=
      if k < s 0 then X k else leftQuotWord b.1 (X (s (k - s 0)))
    have hb_som : b.1 ∈ som (X (s 0)) := by
      rw [hsom_s 0]
      exact b.2
    have hlt : X (s 0) < leftQuotWord b.1 (X (s 0)) := lt_leftQuotWord_of_mem_som hb_som
    obtain ⟨i, j, hij, hle⟩ :=
      hX_max (s 0) (leftQuotWord b.1 (X (s 0))) hlt Y
        (fun k hk ↦ by simp only [Y, hk, ↓reduceIte])
        (by simp only [Y, lt_irrefl, ↓reduceIte, Nat.sub_self])
    by_cases hj : j < s 0
    · have hi : i < s 0 := lt_trans hij hj
      simp only [Y, hi, hj, ↓reduceIte] at hle
      exact hX_cobad hij hle
    · by_cases hi : i < s 0
      · simp only [Y, hi, hj, ↓reduceIte] at hle
        have hle' : X (s (j - s 0)) ≤ X i :=
          (le_leftQuotWord b.1 (X (s (j - s 0)))).trans hle
        have hij' : i < s (j - s 0) := lt_of_lt_of_le hi (hs.monotone (Nat.zero_le _))
        exact hX_cobad hij' hle'
      · simp only [Y, hi, hj, ↓reduceIte] at hle
        have hm : i - s 0 < j - s 0 := by omega
        have h := hpair hm b
        rw [hCf, decide_eq_false_iff_not] at h
        exact h hle
  have hX1_ne_univ : X (s 1) ≠ UpwardClosed.univ := by
    intro heq
    have hsub : X (s 2) ≤ X (s 1) := heq ▸ UpwardClosed.le_univ (X (s 2))
    exact hX_cobad (hs (by omega : 1 < 2)) hsub
  have hquot : ∀ b ∈ som (X (s 1)),
      leftQuotWord b (X (s 1)) ≤ leftQuotWord b (X (s 0)) := by
    intro b hb
    have hbB : b ∈ B := hsom_s 1 ▸ hb
    have h := hpair Nat.zero_lt_one ⟨b, hbB⟩
    rw [hCtrue ⟨b, hbB⟩, decide_eq_true_eq] at h
    exact h
  have h10 : X (s 1) ≤ X (s 0) := le_of_forall_mem_som hX1_ne_univ hquot
  exact hX_cobad (hs Nat.zero_lt_one) h10

/-- Combined **Higman's Theorem** for words and upward closed languages (Theorem 1.2): for any
finite alphabet `A`, `(EmbedWord A, ≤_e)` has no descending chain and no antichain, and
`(UpwardClosed (EmbedWord A), ⊆)` has no ascending chain and no antichain. -/
theorem higman_thm [Finite A] :
    ((¬ ∃ u : ℕ → EmbedWord A, IsDescendingChain u) ∧
      (¬ ∃ u : ℕ → EmbedWord A, IsAntichainSeq u)) ∧
    ((¬ ∃ C : ℕ → UpwardClosed (EmbedWord A), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (EmbedWord A), IsAntichainSeq F)) :=
  ⟨higman_no_desc_no_antichain, higman_upwardClosed_no_asc_no_antichain⟩

/-- Concrete non-degenerate intended-domain sanity check over `Bool`: for `X = ↑{[true, false]}`,
`true ∈ Som(X)` and `X < true⁻¹ X`. -/
example :
    let X : UpwardClosed (EmbedWord Bool) :=
      upwardClosure {EmbedWord.ofList [true, false]}
    true ∈ som X ∧ X < leftQuotWord true X := by
  intro X
  have hmin : Minimal (· ∈ X) (EmbedWord.ofList [true, false]) := by
    refine ⟨subset_upwardClosure _ rfl, fun z hz hle ↦ ?_⟩
    obtain ⟨_, rfl, hge⟩ := mem_upwardClosure.mp hz
    exact hge
  have hsom : true ∈ som X := mem_som_iff.mpr ⟨EmbedWord.ofList [false], hmin⟩
  exact ⟨hsom, lt_leftQuotWord_of_mem_som hsom⟩

end LeftQuotAndSom

end Papers.arxiv_1812_03024
