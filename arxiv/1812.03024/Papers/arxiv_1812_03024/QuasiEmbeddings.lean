module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erhard Aichinger, Florian Aichinger, "Dickson's Lemma, Higman's Theorem and Beyond: a survey of
some basic results in order theory", arXiv:1812.03024, https://arxiv.org/abs/1812.03024. Original
paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1812_03024.Higman

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Nth

/-!
# Quasi-Embeddings, Second Proof of Dickson's Theorem, and the Ordering `≤_E`

This module formalizes Section 6 (and the definition and statement of Theorem 1.3 from Section 1)
of Erhard Aichinger and Florian Aichinger, *Dickson's Lemma, Higman's Theorem and Beyond: a survey
of some basic results in order theory* (`arXiv:1812.03024`):

1. **Quasi-embeddings (`IsQuasiEmbedding`)**: Definition 6.1 (order-reflecting maps `f : A → B`,
   `∀ a₁ a₂, f a₁ ≤ f a₂ → a₁ ≤ a₂`), transfer of antichains and descending chains (Lemma 6.2),
   induced quasi-embedding `φ(X) = ↑(f '' X)` on upward closed subsets (Lemma 6.3), and the
   combined transfer corollary (Corollary 6.4).
2. **Second proof of Dickson's Theorem via Higman's ordering**: the quasi-embedding
   `f(x₁, ..., x_m) = 1^{x₁} 2^{x₂} ... m^{x_m}` from `(Fin m → ℕ, ≤)` into
   `(EmbedWord (Fin m), ≤_e)` (`natVecToEmbedWord`), deriving both parts of Theorem 1.1 from
   Theorem 1.2 and Corollary 6.4 (`dickson_thm_via_higman`).
3. **First-occurrence marked word ordering `≤_E` (`MarkedWord A`, `firstOccMark`, `letterSet`)**:
   defines the alphabet `B = A × Bool` (marking first occurrences by `false` for `0` and repeated
   occurrences by `true` for `1`), the letter-support set `S(u)`, and the partial order
   `u ≤_E v ↔ φ(u) ≤_e φ(v) ∧ S(u) = S(v)`.
4. **Theorem 1.3**: proves via the quasi-embedding `u ↦ (φ(u), S(u))` into the fibered product
   `FiberedWord A` (ordered by `(u, S) ≤ (v, T) ↔ u ≤_e v ∧ S = T`) and finite-product closure of
   upward closed sets that `(MarkedWord A, ≤_E)` has no descending chain and no antichain, and
   `(UpwardClosed (MarkedWord A), ⊆)` has no ascending chain and no antichain.

## Main declarations

- `Papers.arxiv_1812_03024.IsQuasiEmbedding`, `Papers.arxiv_1812_03024.isQuasiEmbedding_iff`:
  Definition 6.1.
- `Papers.arxiv_1812_03024.IsQuasiEmbedding.exists_antichain`,
  `Papers.arxiv_1812_03024.IsQuasiEmbedding.exists_antichain_or_desc`: Lemma 6.2.
- `Papers.arxiv_1812_03024.upwardClosedMap`,
  `Papers.arxiv_1812_03024.isQuasiEmbedding_upwardClosedMap`: Lemma 6.3.
- `Papers.arxiv_1812_03024.IsQuasiEmbedding.no_chains_and_antichains`: Corollary 6.4.
- `Papers.arxiv_1812_03024.natVecToEmbedWord`,
  `Papers.arxiv_1812_03024.isQuasiEmbedding_natVecToEmbedWord`,
  `Papers.arxiv_1812_03024.dickson_thm_via_higman`: second proof of Theorem 1.1 via Higman's
  Theorem.
- `Papers.arxiv_1812_03024.firstOccMarkAux`, `Papers.arxiv_1812_03024.firstOccMark`,
  `Papers.arxiv_1812_03024.letterSet`, `Papers.arxiv_1812_03024.MarkedWord`,
  `Papers.arxiv_1812_03024.FiberedWord`, `Papers.arxiv_1812_03024.markedWordToFibered`,
  `Papers.arxiv_1812_03024.isQuasiEmbedding_markedWordToFibered`: first-occurrence marking `φ`,
  letter set `S(u)`, partial order `(A*, ≤_E)`, and quasi-embedding into `B* × 𝒫(A)`.
- `Papers.arxiv_1812_03024.markedWord_no_desc_no_antichain`,
  `Papers.arxiv_1812_03024.markedWord_upwardClosed_no_asc_no_antichain`,
  `Papers.arxiv_1812_03024.markedWord_thm`: Theorem 1.3.
-/

public section

namespace Papers.arxiv_1812_03024

open scoped List

section QuasiEmbeddings

variable {A B : Type*}

/-- Definition 6.1: a map `f : A → B` between types equipped with `≤` is a *quasi-embedding* if
`f a₁ ≤ f a₂ → a₁ ≤ a₂` for all `a₁, a₂ : A`. -/
@[expose] def IsQuasiEmbedding [LE A] [LE B] (f : A → B) : Prop :=
  ∀ a₁ a₂ : A, f a₁ ≤ f a₂ → a₁ ≤ a₂

/-- Definitional characterization of `IsQuasiEmbedding`. -/
@[grind =]
theorem isQuasiEmbedding_iff [LE A] [LE B] {f : A → B} :
    IsQuasiEmbedding f ↔ ∀ a₁ a₂ : A, f a₁ ≤ f a₂ → a₁ ≤ a₂ :=
  Iff.rfl

/-- Lemma 6.2(1): if `f : A → B` is a quasi-embedding between partial orders and `A` has an
antichain, then `B` has an antichain. -/
theorem IsQuasiEmbedding.exists_antichain [PartialOrder A] [PartialOrder B] {f : A → B}
    (hf : IsQuasiEmbedding f) (hant : ∃ a : ℕ → A, IsAntichainSeq a) :
    ∃ b : ℕ → B, IsAntichainSeq b := by
  obtain ⟨a, ha⟩ := hant
  exact ⟨f ∘ a, fun i j hle ↦ ha i j (hf (a i) (a j) hle)⟩

/-- Lemma 6.2(2): if `f : A → B` is a quasi-embedding between partial orders and `A` has a
descending chain, then `B` has an antichain or a descending chain. -/
theorem IsQuasiEmbedding.exists_antichain_or_desc [PartialOrder A] [PartialOrder B] {f : A → B}
    (hf : IsQuasiEmbedding f) (hdesc : ∃ a : ℕ → A, IsDescendingChain a) :
    (∃ b : ℕ → B, IsAntichainSeq b) ∨ (∃ b : ℕ → B, IsDescendingChain b) := by
  obtain ⟨a, ha⟩ := hdesc
  have hsa : StrictAnti a := isDescendingChain_iff_strictAnti.mp ha
  obtain ⟨t, ht, hconst | hdescB | hascB | hantB⟩ :=
    exists_subseq_const_or_chain_or_antichain (f ∘ a)
  · exfalso
    have hle : f (a (t 0)) ≤ f (a (t 1)) := (hconst 0 1).le
    have hale : a (t 0) ≤ a (t 1) := hf _ _ hle
    exact (hsa (ht Nat.zero_lt_one)).not_ge hale
  · exact Or.inr ⟨(f ∘ a) ∘ t, hdescB⟩
  · exfalso
    have hle : f (a (t 0)) ≤ f (a (t 1)) := (hascB 0).le
    have hale : a (t 0) ≤ a (t 1) := hf _ _ hle
    exact (hsa (ht Nat.zero_lt_one)).not_ge hale
  · exact Or.inl ⟨(f ∘ a) ∘ t, hantB⟩

/-- Pushforward `φ(X) = ↑(f '' X)` from `UpwardClosed A` to `UpwardClosed B`. -/
@[expose] def upwardClosedMap [Preorder A] [Preorder B] (f : A → B) (X : UpwardClosed A) :
    UpwardClosed B :=
  upwardClosure (f '' (X : Set A))

/-- Definitional formula for `upwardClosedMap`. -/
theorem upwardClosedMap_def [Preorder A] [Preorder B] (f : A → B) (X : UpwardClosed A) :
    upwardClosedMap f X = upwardClosure (f '' (X : Set A)) :=
  rfl

/-- Membership characterization for `upwardClosedMap`. -/
@[grind =]
theorem mem_upwardClosedMap_iff [Preorder A] [Preorder B] {f : A → B} {X : UpwardClosed A}
    {b : B} :
    b ∈ upwardClosedMap f X ↔ ∃ x ∈ X, f x ≤ b := by
  simp only [upwardClosedMap, mem_upwardClosure, Set.mem_image, exists_exists_and_eq_and]
  rfl

/-- Lemma 6.3: if `f : A → B` is a quasi-embedding between partial orders, then `upwardClosedMap f`
is a quasi-embedding from `(UpwardClosed A, ⊆)` into `(UpwardClosed B, ⊆)`. -/
theorem isQuasiEmbedding_upwardClosedMap [PartialOrder A] [PartialOrder B] {f : A → B}
    (hf : IsQuasiEmbedding f) :
    IsQuasiEmbedding (upwardClosedMap f) := by
  intro X Y hXY x hxX
  have hfx : f x ∈ upwardClosedMap f X :=
    mem_upwardClosedMap_iff.mpr ⟨x, hxX, le_rfl⟩
  obtain ⟨y, hyY, hfy⟩ := mem_upwardClosedMap_iff.mp (hXY hfx)
  exact Y.isUpperSet (hf y x hfy) hyY

/-- Corollary 6.4: if `f : A → B` is a quasi-embedding, `(B, ≤)` has no descending chain and no
antichain, and `(UpwardClosed B, ⊆)` has no antichain, then `(A, ≤)` has no descending chain and no
antichain and `(UpwardClosed A, ⊆)` has no ascending chain and no antichain. -/
theorem IsQuasiEmbedding.no_chains_and_antichains [PartialOrder A] [PartialOrder B] {f : A → B}
    (hf : IsQuasiEmbedding f)
    (hB_ndesc : ¬ ∃ b : ℕ → B, IsDescendingChain b)
    (hB_nant : ¬ ∃ b : ℕ → B, IsAntichainSeq b)
    (hUB_nant : ¬ ∃ F : ℕ → UpwardClosed B, IsAntichainSeq F) :
    ((¬ ∃ a : ℕ → A, IsDescendingChain a) ∧ (¬ ∃ a : ℕ → A, IsAntichainSeq a)) ∧
    ((¬ ∃ C : ℕ → UpwardClosed A, IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed A, IsAntichainSeq F)) := by
  have hA_nant : ¬ ∃ a : ℕ → A, IsAntichainSeq a :=
    fun hant ↦ hB_nant (hf.exists_antichain hant)
  have hA_ndesc : ¬ ∃ a : ℕ → A, IsDescendingChain a := by
    intro hdesc
    rcases hf.exists_antichain_or_desc hdesc with hantB | hdescB
    · exact hB_nant hantB
    · exact hB_ndesc hdescB
  have hUA_nasc : ¬ ∃ C : ℕ → UpwardClosed A, IsAscendingChain C :=
    no_desc_and_no_antichain_iff_no_asc_upwardClosed.mp ⟨hA_ndesc, hA_nant⟩
  have hUA_nant : ¬ ∃ F : ℕ → UpwardClosed A, IsAntichainSeq F :=
    fun hant ↦ hUB_nant ((isQuasiEmbedding_upwardClosedMap hf).exists_antichain hant)
  exact ⟨⟨hA_ndesc, hA_nant⟩, ⟨hUA_nasc, hUA_nant⟩⟩

end QuasiEmbeddings

section DicksonViaHigman

/-- The word `1^{x₁} 2^{x₂} ... m^{x_m}` in `(Fin m)*` encoding a vector `x : Fin m → ℕ`. -/
@[expose] def natVecToEmbedWord {m : ℕ} (x : Fin m → ℕ) : EmbedWord (Fin m) :=
  EmbedWord.ofList ((List.finRange m).flatMap fun i ↦ List.replicate (x i) i)

/-- Definitional formula for `natVecToEmbedWord`. -/
theorem natVecToEmbedWord_def {m : ℕ} (x : Fin m → ℕ) :
    natVecToEmbedWord x =
      EmbedWord.ofList ((List.finRange m).flatMap fun i ↦ List.replicate (x i) i) :=
  rfl

private theorem count_flatMap_replicate_finRange {m : ℕ} (x : Fin m → ℕ) (k : Fin m) :
    ((List.finRange m).flatMap fun i ↦ List.replicate (x i) i).count k = x k := by
  have hcount : ∀ (l : List (Fin m)),
      (l.flatMap fun i ↦ List.replicate (x i) i).count k = l.count k * x k := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.count_append, ih, List.count_cons, List.count_replicate]
      by_cases h : a = k
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte, Nat.add_mul, one_mul, Nat.add_comm]
      · have hne : (a == k) = false := beq_false_of_ne h
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  rw [hcount, List.Nodup.count (List.nodup_finRange m)]
  simp only [List.mem_finRange, ↓reduceIte, one_mul]

/-- The map `x ↦ 1^{x₁} 2^{x₂} ... m^{x_m}` is a quasi-embedding from `(Fin m → ℕ, ≤)` into
`(EmbedWord (Fin m), ≤_e)`. -/
theorem isQuasiEmbedding_natVecToEmbedWord (m : ℕ) :
    IsQuasiEmbedding (natVecToEmbedWord (m := m)) := by
  intro x y hxy k
  have hsub : (natVecToEmbedWord x).toList <+ (natVecToEmbedWord y).toList :=
    EmbedWord.le_iff_sublist.mp hxy
  have hle : (natVecToEmbedWord x).toList.count k ≤ (natVecToEmbedWord y).toList.count k :=
    hsub.count_le k
  simpa only [natVecToEmbedWord, EmbedWord.toList_ofList,
    count_flatMap_replicate_finRange] using hle

/-- **Dickson's Lemma and Maclagan's Theorem via Higman's Theorem and Quasi-Embeddings** (second
proof of Theorem 1.1): for every `m : ℕ`, `(Fin m → ℕ, ≤)` has no descending chain and no
antichain, and `(UpwardClosed (Fin m → ℕ), ⊆)` has no ascending chain and no antichain. -/
theorem dickson_thm_via_higman (m : ℕ) :
    ((¬ ∃ a : ℕ → (Fin m → ℕ), IsDescendingChain a) ∧
      (¬ ∃ a : ℕ → (Fin m → ℕ), IsAntichainSeq a)) ∧
    ((¬ ∃ C : ℕ → UpwardClosed (Fin m → ℕ), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (Fin m → ℕ), IsAntichainSeq F)) :=
  (isQuasiEmbedding_natVecToEmbedWord m).no_chains_and_antichains
    higman_no_desc_no_antichain.1
    higman_no_desc_no_antichain.2
    higman_upwardClosed_no_asc_no_antichain.2

end DicksonViaHigman

section MarkedWordOrdering

variable {A : Type*}

/-- Recursive helper implementing the first-occurrence marking of a word `u` relative to a set
`seen` of letters that have already appeared. -/
@[expose] noncomputable def firstOccMarkAux (seen : Set A) : List A → List (A × Bool)
  | [] => []
  | a :: u => by
    classical
    exact (a, decide (a ∈ seen)) :: firstOccMarkAux (insert a seen) u

/-- Base equation of `firstOccMarkAux` on the empty word. -/
@[simp, grind =]
theorem firstOccMarkAux_nil (seen : Set A) : firstOccMarkAux seen [] = [] :=
  rfl

/-- Step equation of `firstOccMarkAux` on a cons word. -/
@[simp, grind =]
theorem firstOccMarkAux_cons (seen : Set A) (a : A) (u : List A) :
    firstOccMarkAux seen (a :: u) =
      (a, by classical exact decide (a ∈ seen)) :: firstOccMarkAux (insert a seen) u :=
  rfl

private theorem firstOccMarkAux_length (seen : Set A) (u : List A) :
    (firstOccMarkAux seen u).length = u.length := by
  induction u generalizing seen with
  | nil => rfl
  | cons a u ih =>
    simp only [firstOccMarkAux_cons, List.length_cons, ih]

private theorem map_fst_firstOccMarkAux (seen : Set A) (u : List A) :
    (firstOccMarkAux seen u).map Prod.fst = u := by
  induction u generalizing seen with
  | nil => rfl
  | cons a u ih =>
    simp only [firstOccMarkAux_cons, List.map_cons, ih]

private theorem firstOccMarkAux_getElem (seen : Set A) (u : List A) (i : ℕ) (hi : i < u.length) :
    (firstOccMarkAux seen u)[i]'(by rw [firstOccMarkAux_length]; exact hi) =
      (u[i], by
        classical
        exact decide (u[i] ∈ seen ∨ ∃ (j : ℕ) (hj : j < i), u[j]'(Nat.lt_trans hj hi) = u[i])) := by
  induction u generalizing seen i with
  | nil => cases hi
  | cons a u ih =>
    cases i with
    | zero =>
      classical
      simp only [firstOccMarkAux_cons, List.getElem_cons_zero, Prod.mk.injEq, true_and]
      congr 1
      simp only [Nat.not_lt_zero, IsEmpty.exists_iff, exists_false, or_false]
    | succ i =>
      classical
      simp only [firstOccMarkAux_cons, List.getElem_cons_succ]
      have hi' : i < u.length := Nat.lt_of_succ_lt_succ hi
      rw [ih (insert a seen) i hi']
      simp only [Prod.mk.injEq, true_and]
      congr 1
      apply propext
      constructor
      · rintro (h | ⟨j, hj, heq⟩)
        · rcases Set.mem_insert_iff.mp h with heq | hseen
          · exact Or.inr ⟨0, Nat.zero_lt_succ i, heq.symm⟩
          · exact Or.inl hseen
        · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, heq⟩
      · rintro (hseen | ⟨j, hj, heq⟩)
        · exact Or.inl (Set.mem_insert_of_mem a hseen)
        · cases j with
          | zero => exact Or.inl (Set.mem_insert_iff.mpr (Or.inl heq.symm))
          | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, heq⟩

/-- The first-occurrence marking map `φ : A* → (A × Bool)*`, labeling a letter `a_i` by
`(a_i, false)` at its first occurrence and `(a_i, true)` whenever `a_i` has already appeared
earlier in the word. -/
@[expose] noncomputable def firstOccMark (u : List A) : EmbedWord (A × Bool) :=
  EmbedWord.ofList (firstOccMarkAux ∅ u)

/-- Definitional formula for `firstOccMark`. -/
theorem firstOccMark_def (u : List A) :
    firstOccMark u = EmbedWord.ofList (firstOccMarkAux ∅ u) :=
  rfl

/-- `firstOccMark` preserves word length. -/
@[simp, grind =]
theorem firstOccMark_length (u : List A) : (firstOccMark u).toList.length = u.length :=
  firstOccMarkAux_length ∅ u

/-- Projecting the first coordinate of `firstOccMark u` recovers `u`. -/
@[simp, grind =]
theorem map_fst_firstOccMark (u : List A) : (firstOccMark u).toList.map Prod.fst = u :=
  map_fst_firstOccMarkAux ∅ u

/-- Positionwise characterization of `firstOccMark`: the `i`-th entry is `(u[i], false)` if
`u[i]` has not appeared at any earlier index `j < i` and `(u[i], true)` otherwise. -/
theorem firstOccMark_getElem (u : List A) (i : ℕ) (hi : i < u.length) :
    (firstOccMark u).toList[i]'(by rw [firstOccMark_length]; exact hi) =
      (u[i], by
        classical
        exact decide (∃ (j : ℕ) (hj : j < i), u[j]'(Nat.lt_trans hj hi) = u[i])) := by
  classical
  have h := firstOccMarkAux_getElem ∅ u i hi
  simpa only [firstOccMark, EmbedWord.toList_ofList, Set.mem_empty_iff_false, false_or] using h

/-- `firstOccMark` is injective. -/
theorem firstOccMark_injective : Function.Injective (firstOccMark (A := A)) := by
  intro u v h
  have hmap := congrArg (fun w : EmbedWord (A × Bool) ↦ w.toList.map Prod.fst) h
  simpa only [map_fst_firstOccMark] using hmap

/-- The set `S(u) = {a ∈ A | a occurs in u}` of letters occurring in a word `u : List A`. -/
@[expose] def letterSet (u : List A) : Set A :=
  {a : A | a ∈ u}

/-- Definitional formula for `letterSet`. -/
theorem letterSet_def (u : List A) : letterSet u = {a : A | a ∈ u} :=
  rfl

/-- Membership characterization for `letterSet`. -/
@[simp, grind =]
theorem mem_letterSet_iff {u : List A} {a : A} : a ∈ letterSet u ↔ a ∈ u :=
  Iff.rfl

/-- The partially ordered set `(A*, ≤_E)` of words ordered by
`u ≤_E v ↔ firstOccMark u ≤ firstOccMark v ∧ letterSet u = letterSet v`. -/
@[ext]
structure MarkedWord (A : Type*) where
  /-- The underlying word in `List A`. -/
  toList : List A

namespace MarkedWord

/-- Wrap a `List A` as an element of `MarkedWord A`. -/
@[expose] def ofList (u : List A) : MarkedWord A :=
  ⟨u⟩

/-- Definitional formula for `MarkedWord.ofList`. -/
theorem ofList_def (u : List A) : ofList u = ⟨u⟩ :=
  rfl

/-- Projection of `MarkedWord.ofList`. -/
@[simp, grind =]
theorem toList_ofList (u : List A) : (ofList u).toList = u :=
  rfl

/-- Reconstruction from `MarkedWord.toList`. -/
@[simp, grind =]
theorem ofList_toList (u : MarkedWord A) : ofList u.toList = u :=
  rfl

/-- Partial order `≤_E` on `MarkedWord A`: `u ≤_E v ↔ φ(u) ≤_e φ(v) ∧ S(u) = S(v)`. -/
instance instPartialOrder : PartialOrder (MarkedWord A) where
  le u v := firstOccMark u.toList ≤ firstOccMark v.toList ∧ letterSet u.toList = letterSet v.toList
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ huv hvw := ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩
  le_antisymm _ _ huv hvu :=
    MarkedWord.ext (firstOccMark_injective (le_antisymm huv.1 hvu.1))

/-- Order characterization on `MarkedWord A`. -/
@[grind =]
theorem le_iff {u v : MarkedWord A} :
    u ≤ v ↔ firstOccMark u.toList ≤ firstOccMark v.toList ∧
      letterSet u.toList = letterSet v.toList :=
  Iff.rfl

/-- Strict inequality `u <_E v` implies strictly smaller word length. -/
theorem length_lt_of_lt {u v : MarkedWord A} (h : u < v) : u.toList.length < v.toList.length := by
  have hle : firstOccMark u.toList ≤ firstOccMark v.toList := (le_iff.mp h.le).1
  have hne : firstOccMark u.toList ≠ firstOccMark v.toList :=
    fun heq ↦ h.ne (MarkedWord.ext (firstOccMark_injective heq))
  have hlt := EmbedWord.length_lt_of_lt (lt_of_le_of_ne hle hne)
  simpa only [firstOccMark_length] using hlt

/-- `(A*, ≤_E)` has no infinite descending chain for any alphabet `A`. -/
theorem no_descendingChain : ¬ ∃ u : ℕ → MarkedWord A, IsDescendingChain u := by
  rintro ⟨u, hu⟩
  exact exists_no_desc_no_antichain_nat.1
    ⟨fun i ↦ (u i).toList.length, fun i ↦ length_lt_of_lt (hu i)⟩

end MarkedWord

/-- The fibered poset `(A × Bool)* × 𝒫(A)` ordered by `(u, S) ≤ (v, T) ↔ u ≤_e v ∧ S = T`. -/
@[ext]
structure FiberedWord (A : Type*) where
  /-- The marked word coordinate in `(A × Bool)*`. -/
  word : EmbedWord (A × Bool)
  /-- The subset coordinate in `𝒫(A)`. -/
  support : Set A

namespace FiberedWord

/-- Partial order on `FiberedWord A` defined by `(u, S) ≤ (v, T) ↔ u ≤_e v ∧ S = T`. -/
instance instPartialOrder : PartialOrder (FiberedWord A) where
  le p q := p.word ≤ q.word ∧ p.support = q.support
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm _ _ hpq hqp := FiberedWord.ext (le_antisymm hpq.1 hqp.1) hpq.2

/-- Order characterization on `FiberedWord A`. -/
@[grind =]
theorem le_iff {p q : FiberedWord A} : p ≤ q ↔ p.word ≤ q.word ∧ p.support = q.support :=
  Iff.rfl

/-- Strict inequality in `FiberedWord A` implies strictly smaller word length. -/
theorem length_lt_of_lt {p q : FiberedWord A} (h : p < q) :
    p.word.toList.length < q.word.toList.length := by
  obtain ⟨hle, heq⟩ := le_iff.mp h.le
  have hne : p.word ≠ q.word := fun hw ↦ h.ne (FiberedWord.ext hw heq)
  exact EmbedWord.length_lt_of_lt (lt_of_le_of_ne hle hne)

/-- `FiberedWord A` has no infinite descending chain for any alphabet `A`. -/
theorem no_descendingChain : ¬ ∃ p : ℕ → FiberedWord A, IsDescendingChain p := by
  rintro ⟨p, hp⟩
  exact exists_no_desc_no_antichain_nat.1
    ⟨fun i ↦ (p i).word.toList.length, fun i ↦ length_lt_of_lt (hp i)⟩

/-- For a finite alphabet `A`, `FiberedWord A` has no antichain. -/
theorem no_antichain [Finite A] : ¬ ∃ p : ℕ → FiberedWord A, IsAntichainSeq p := by
  rintro ⟨p, hp⟩
  classical
  have : Fintype A := Fintype.ofFinite A
  have hfin : Finite (Set A) := inferInstance
  obtain ⟨S, t, ht, hS⟩ :
      ∃ (S : Set A) (t : ℕ → ℕ), StrictMono t ∧ ∀ i : ℕ, (p (t i)).support = S := by
    obtain ⟨S, hS_inf⟩ : ∃ S : Set A, {n : ℕ | (p n).support = S}.Infinite := by
      by_contra hfin'
      push Not at hfin'
      have hunion : (Set.univ : Set ℕ) = ⋃ S : Set A, {n : ℕ | (p n).support = S} := by
        ext n
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact ⟨(p n).support, rfl⟩
      exact Set.infinite_univ (hunion ▸ Set.finite_iUnion hfin')
    exact ⟨S, Nat.nth (fun n ↦ (p n).support = S), Nat.nth_strictMono hS_inf,
      fun i ↦ Nat.nth_mem_of_infinite hS_inf i⟩
  have hgood : IsGoodSeq (fun i ↦ (p (t i)).word) :=
    (forall_isGoodSeq_iff_no_desc_no_antichain.mpr higman_no_desc_no_antichain) _
  obtain ⟨i, j, hij, hle⟩ := hgood
  have hple : p (t i) ≤ p (t j) := le_iff.mpr ⟨hle, (hS i).trans (hS j).symm⟩
  exact (ht hij).ne (hp (t i) (t j) hple)

/-- For a finite index set `ι` and a poset `Q` with no ascending chain and no antichain, `ι → Q`
has no ascending chain and no antichain. -/
private theorem pi_no_asc_no_antichain {ι Q : Type*} [Finite ι] [PartialOrder Q]
    (hQ_nasc : ¬ ∃ c : ℕ → Q, IsAscendingChain c)
    (hQ_nant : ¬ ∃ c : ℕ → Q, IsAntichainSeq c) :
    (¬ ∃ c : ℕ → (ι → Q), IsAscendingChain c) ∧
      (¬ ∃ c : ℕ → (ι → Q), IsAntichainSeq c) := by
  have hQ_dual : (¬ ∃ c : ℕ → Qᵒᵈ, IsDescendingChain c) ∧
      (¬ ∃ c : ℕ → Qᵒᵈ, IsAntichainSeq c) := by
    refine ⟨fun ⟨c, hc⟩ ↦ hQ_nasc ⟨fun i ↦ OrderDual.ofDual (c i), hc⟩,
      fun ⟨c, hc⟩ ↦ hQ_nant ⟨fun i ↦ OrderDual.ofDual (c i), fun i j hle ↦ (hc j i hle).symm⟩⟩
  have hQ_wqo : WellQuasiOrderedLE Qᵒᵈ :=
    wellQuasiOrderedLE_iff_no_desc_no_antichain.mpr hQ_dual
  have hPi_wqo : WellQuasiOrderedLE (ι → Qᵒᵈ) := inferInstance
  have hPi_dual := wellQuasiOrderedLE_iff_no_desc_no_antichain.mp hPi_wqo
  refine ⟨fun ⟨c, hc⟩ ↦ hPi_dual.1 ⟨fun n i ↦ OrderDual.toDual (c n i), hc⟩,
    fun ⟨c, hc⟩ ↦ hPi_dual.2 ⟨fun n i ↦ OrderDual.toDual (c n i), fun m n hle ↦ (hc n m hle).symm⟩⟩

/-- Fiber slice `X(M, S) = {w ∈ B* | (w, S) ∈ M}` of an upward closed subset `M` of
`FiberedWord A`. -/
@[expose] def fiberSlice (M : UpwardClosed (FiberedWord A)) (S : Set A) :
    UpwardClosed (EmbedWord (A × Bool)) where
  carrier := {w : EmbedWord (A × Bool) | (⟨w, S⟩ : FiberedWord A) ∈ M}
  upper' := by
    intro u v huv hu
    exact M.isUpperSet (a := ⟨u, S⟩) (b := ⟨v, S⟩) (le_iff.mpr ⟨huv, rfl⟩) hu

/-- Membership characterization for `FiberedWord.fiberSlice`. -/
@[simp, grind =]
theorem mem_fiberSlice_iff {M : UpwardClosed (FiberedWord A)} {S : Set A}
    {w : EmbedWord (A × Bool)} :
    w ∈ fiberSlice M S ↔ (⟨w, S⟩ : FiberedWord A) ∈ M :=
  Iff.rfl

/-- For a finite alphabet `A`, `(UpwardClosed (FiberedWord A), ⊆)` has no antichain. -/
theorem upwardClosed_no_antichain [Finite A] :
    ¬ ∃ M : ℕ → UpwardClosed (FiberedWord A), IsAntichainSeq M := by
  rintro ⟨M, hM⟩
  classical
  have : Fintype A := Fintype.ofFinite A
  have hPi := pi_no_asc_no_antichain (ι := Set A) (Q := UpwardClosed (EmbedWord (A × Bool)))
    higman_upwardClosed_no_asc_no_antichain.1
    higman_upwardClosed_no_asc_no_antichain.2
  have hDual : (¬ ∃ c : ℕ → (Set A → UpwardClosed (EmbedWord (A × Bool)))ᵒᵈ, IsDescendingChain c) ∧
      (¬ ∃ c : ℕ → (Set A → UpwardClosed (EmbedWord (A × Bool)))ᵒᵈ, IsAntichainSeq c) :=
    ⟨fun ⟨c, hc⟩ ↦ hPi.1 ⟨fun i ↦ OrderDual.ofDual (c i), hc⟩,
      fun ⟨c, hc⟩ ↦ hPi.2 ⟨fun i ↦ OrderDual.ofDual (c i), fun i j hle ↦ (hc j i hle).symm⟩⟩
  have hgood :=
    (forall_isGoodSeq_iff_no_desc_no_antichain.mpr hDual)
      (fun i ↦ OrderDual.toDual (fun S : Set A ↦ fiberSlice (M i) S))
  obtain ⟨i, j, hij, hle⟩ := hgood
  have hMji : M j ≤ M i := by
    rintro ⟨w, S⟩ hw
    exact mem_fiberSlice_iff.mp (hle S (mem_fiberSlice_iff.mpr hw))
  exact hij.ne' (hM j i hMji)

end FiberedWord

/-- The quasi-embedding `f(u) = (φ(u), S(u))` from `(MarkedWord A, ≤_E)` into
`FiberedWord A`. -/
@[expose] noncomputable def markedWordToFibered (u : MarkedWord A) : FiberedWord A :=
  ⟨firstOccMark u.toList, letterSet u.toList⟩

/-- Definitional formula for `markedWordToFibered`. -/
theorem markedWordToFibered_def (u : MarkedWord A) :
    markedWordToFibered u = ⟨firstOccMark u.toList, letterSet u.toList⟩ :=
  rfl

/-- `markedWordToFibered` is a quasi-embedding from `(MarkedWord A, ≤_E)` into
`FiberedWord A`. -/
theorem isQuasiEmbedding_markedWordToFibered :
    IsQuasiEmbedding (markedWordToFibered (A := A)) :=
  fun _ _ h ↦ h

/-- Theorem 1.3(1): for any finite alphabet `A`, `(MarkedWord A, ≤_E)` has no descending chain and
no antichain. -/
theorem markedWord_no_desc_no_antichain [Finite A] :
    (¬ ∃ u : ℕ → MarkedWord A, IsDescendingChain u) ∧
      (¬ ∃ u : ℕ → MarkedWord A, IsAntichainSeq u) :=
  (isQuasiEmbedding_markedWordToFibered.no_chains_and_antichains
    FiberedWord.no_descendingChain
    FiberedWord.no_antichain
    FiberedWord.upwardClosed_no_antichain).1

/-- Theorem 1.3(2): for any finite alphabet `A`, `(UpwardClosed (MarkedWord A), ⊆)` has no
ascending chain and no antichain. -/
theorem markedWord_upwardClosed_no_asc_no_antichain [Finite A] :
    (¬ ∃ C : ℕ → UpwardClosed (MarkedWord A), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (MarkedWord A), IsAntichainSeq F) :=
  (isQuasiEmbedding_markedWordToFibered.no_chains_and_antichains
    FiberedWord.no_descendingChain
    FiberedWord.no_antichain
    FiberedWord.upwardClosed_no_antichain).2

/-- Combined chain and antichain conditions for the first-occurrence marked word ordering `≤_E`
(Theorem 1.3): for any finite alphabet `A`, `(MarkedWord A, ≤_E)` has no descending chain and no
antichain, and `(UpwardClosed (MarkedWord A), ⊆)` has no ascending chain and no antichain. -/
theorem markedWord_thm [Finite A] :
    ((¬ ∃ u : ℕ → MarkedWord A, IsDescendingChain u) ∧
      (¬ ∃ u : ℕ → MarkedWord A, IsAntichainSeq u)) ∧
    ((¬ ∃ C : ℕ → UpwardClosed (MarkedWord A), IsAscendingChain C) ∧
      (¬ ∃ F : ℕ → UpwardClosed (MarkedWord A), IsAntichainSeq F)) :=
  isQuasiEmbedding_markedWordToFibered.no_chains_and_antichains
    FiberedWord.no_descendingChain
    FiberedWord.no_antichain
    FiberedWord.upwardClosed_no_antichain

/-- Concrete non-degenerate intended-domain sanity check over `Bool` separating `≤_E` from `≤_e`:
`[false, true] ≤_E [false, false, true]` while `¬ ([false] ≤_E [false, true])`. -/
example :
    MarkedWord.ofList [false, true] ≤ MarkedWord.ofList [false, false, true] ∧
      ¬ MarkedWord.ofList [false] ≤ MarkedWord.ofList [false, true] := by
  constructor
  · rw [MarkedWord.le_iff]
    constructor
    · rw [EmbedWord.le_iff_sublist, MarkedWord.toList_ofList, MarkedWord.toList_ofList]
      have h1 : (firstOccMark [false, true]).toList = [(false, false), (true, false)] := by
        simp [firstOccMark, firstOccMarkAux]
      have h2 : (firstOccMark [false, false, true]).toList =
          [(false, false), (false, true), (true, false)] := by
        simp [firstOccMark, firstOccMarkAux]
      rw [h1, h2]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ .slnil))
    · ext x
      simp [letterSet]
  · intro hle
    have hset : letterSet [false] = letterSet [false, true] := (MarkedWord.le_iff.mp hle).2
    have hmem : true ∈ letterSet [false, true] := by simp [letterSet]
    rw [← hset] at hmem
    simp [letterSet] at hmem

end MarkedWordOrdering

end Papers.arxiv_1812_03024
