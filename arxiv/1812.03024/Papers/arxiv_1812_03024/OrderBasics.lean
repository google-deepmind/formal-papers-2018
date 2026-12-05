module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erhard Aichinger, Florian Aichinger, "Dickson's Lemma, Higman's Theorem and Beyond: a survey of
some basic results in order theory", arXiv:1812.03024, https://arxiv.org/abs/1812.03024. Original
paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases

/-!
# Order-Theoretic Preliminaries and Bad Sequences

This module formalizes the definitions and general order-theoretic lemmas from Sections 1–3 of
Erhard Aichinger and Florian Aichinger, *Dickson's Lemma, Higman's Theorem and Beyond: a survey of
some basic results in order theory* (`arXiv:1812.03024`):

1. **Chains, antichains, and upper sets**: incomparability `Incomp`, infinite descending chains
   `IsDescendingChain`, infinite ascending chains `IsAscendingChain`, infinite antichain sequences
   `IsAntichainSeq`, and the inclusion-ordered carrier of upward closed subsets `UpwardClosed A`
   (ordered by set inclusion `⊆`, order-isomorphic to `(UpperSet A)ᵒᵈ`), together with upward
   closure `upwardClosure` (`↑B`).
2. **Infinite Ramsey's theorem and four-way subsequence dichotomy**: tuple-form Infinite Ramsey's
   theorem on `ℕ` (`exists_strictMono_tuple_color`, recalled in Section 1 from Ramsey 1929) and
   Lemma 2.1 (`exists_subseq_const_or_chain_or_antichain`), showing that every sequence in a
   partial order admits a subsequence that is constant, strictly descending, strictly ascending, or
   an antichain.
3. **Good, bad, and minimal bad sequences**: Definition 3.1 (`IsGoodSeq`, `IsBadSeq`), Lemma 3.2
   (`forall_isGoodSeq_iff_no_desc_no_antichain` and bridge
   `wellQuasiOrderedLE_iff_no_desc_no_antichain`), Lemma 3.3 (`exists_isMinimalBadSeq`) and its
   order dual (`exists_maximal_coBadSeq`), and Lemma 3.4
   (`no_desc_and_no_antichain_iff_no_asc_upwardClosed`).

## Main declarations

- `Papers.arxiv_1812_03024.Incomp`, `Papers.arxiv_1812_03024.IsDescendingChain`,
  `Papers.arxiv_1812_03024.IsAscendingChain`, `Papers.arxiv_1812_03024.IsAntichainSeq`,
  `Papers.arxiv_1812_03024.IsSubseq`: chain, antichain, and subsequence predicates on `ℕ → A`.
- `Papers.arxiv_1812_03024.UpwardClosed`, `Papers.arxiv_1812_03024.upwardClosure`,
  `Papers.arxiv_1812_03024.UpwardClosed.orderIsoUpperSetDual`: inclusion-ordered upward closed
  subsets `U(A, ≤)` and upward closure `↑B`.
- `Papers.arxiv_1812_03024.exists_strictMono_tuple_color`: finite-color Infinite Ramsey's theorem
  for strictly increasing `n`-tuples in `ℕ`.
- `Papers.arxiv_1812_03024.exists_subseq_const_or_chain_or_antichain`: Lemma 2.1.
- `Papers.arxiv_1812_03024.IsGoodSeq`, `Papers.arxiv_1812_03024.IsBadSeq`,
  `Papers.arxiv_1812_03024.forall_isGoodSeq_iff_no_desc_no_antichain`,
  `Papers.arxiv_1812_03024.wellQuasiOrderedLE_iff_no_desc_no_antichain`: Definition 3.1 and
  Lemma 3.2.
- `Papers.arxiv_1812_03024.IsMinimalBadSeq`, `Papers.arxiv_1812_03024.exists_isMinimalBadSeq`,
  `Papers.arxiv_1812_03024.exists_maximal_coBadSeq`: Lemma 3.3 and its dual.
- `Papers.arxiv_1812_03024.no_desc_and_no_antichain_iff_no_asc_upwardClosed`: Lemma 3.4.
- `Papers.arxiv_1812_03024.no_descendingChain_iff_forall_nonempty_exists_minimal`,
  `Papers.arxiv_1812_03024.int_finite_nonempty_exists_minimal_and_exists_descendingChain`:
  Section 2 opening remark (see `README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1812_03024

section InfiniteRamsey

open Filter Set

private lemma inter_biInter_Ioi_mem_hyperfilter {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) :
    S F ∩ (⋂ x ∈ F, Ioi x) ∈ hyperfilter ℕ := by
  refine Filter.inter_mem (hS F) ?_
  rw [Ultrafilter.mem_coe]
  exact (Filter.biInter_mem F.finite_toSet).mpr fun x _ ↦
    Nat.hyperfilter_le_atTop (Filter.mem_atTop_sets.mpr ⟨x + 1, fun _ hy ↦ hy⟩)

private noncomputable def ramseyChooseNext {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) : ℕ :=
  (Filter.nonempty_of_mem (inter_biInter_Ioi_mem_hyperfilter hS F)).some

private lemma ramseyChooseNext_mem {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) :
    ramseyChooseNext hS F ∈ S F :=
  (Filter.nonempty_of_mem (inter_biInter_Ioi_mem_hyperfilter hS F)).some_mem.1

private lemma lt_ramseyChooseNext {S : Finset ℕ → Set ℕ}
    (hS : ∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) (F : Finset ℕ) {x : ℕ} (hx : x ∈ F) :
    x < ramseyChooseNext hS F := by
  have hmem := (Filter.nonempty_of_mem (inter_biInter_Ioi_mem_hyperfilter hS F)).some_mem.2
  rw [Set.mem_iInter₂] at hmem
  exact hmem x hx

private def ramseySeqFinset (step : Finset ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (step (ramseySeqFinset step n)) (ramseySeqFinset step n)

private def ramseyStepSeq (step : Finset ℕ → ℕ) (n : ℕ) : ℕ :=
  step (ramseySeqFinset step n)

private lemma ramseyStepSeq_mem_ramseySeqFinset (step : Finset ℕ → ℕ) {i n : ℕ} (h : i < n) :
    ramseyStepSeq step i ∈ ramseySeqFinset step n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    obtain rfl | hi := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih hi)

private lemma strictMono_ramseyStepSeq {step : Finset ℕ → ℕ}
    (hstep : ∀ F : Finset ℕ, ∀ x ∈ F, x < step F) : StrictMono (ramseyStepSeq step) :=
  fun _ _ h ↦ hstep _ _ (ramseyStepSeq_mem_ramseySeqFinset step h)

private lemma exists_eventually_snoc_eq {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (v : Fin n → ℕ) :
    ∃ a : α, ∀ᶠ x in hyperfilter ℕ, c (Fin.snoc v x) = a :=
  Ultrafilter.eventually_exists_iff.mp
    (Filter.Eventually.of_forall fun x ↦ ⟨c (Fin.snoc v x), rfl⟩)

private noncomputable def ramseyStepColoring {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (v : Fin n → ℕ) : α :=
  (exists_eventually_snoc_eq c v).choose

private lemma ramseyStepColoring_spec {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (v : Fin n → ℕ) :
    {x : ℕ | c (Fin.snoc v x) = ramseyStepColoring c v} ∈ hyperfilter ℕ :=
  (exists_eventually_snoc_eq c v).choose_spec

private noncomputable def ramseyStepSet {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) (S' : Finset ℕ → Set ℕ) (B : Finset ℕ) : Set ℕ :=
  S' B ∩ ⋂ w : Fin n → B,
    {x : ℕ | c (Fin.snoc (Subtype.val ∘ w) x) = ramseyStepColoring c (Subtype.val ∘ w)}

private lemma mem_ramseyStepSet {α : Type*} [Finite α] {n : ℕ} {c : (Fin (n + 1) → ℕ) → α}
    {S' : Finset ℕ → Set ℕ} {B : Finset ℕ} {x : ℕ} :
    x ∈ ramseyStepSet c S' B ↔
      x ∈ S' B ∧ ∀ w : Fin n → B,
        c (Fin.snoc (Subtype.val ∘ w) x) = ramseyStepColoring c (Subtype.val ∘ w) := by
  simp only [ramseyStepSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

private lemma ramseyStepSet_mem_hyperfilter {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) {S' : Finset ℕ → Set ℕ}
    (hS' : ∀ B : Finset ℕ, S' B ∈ hyperfilter ℕ) (B : Finset ℕ) :
    ramseyStepSet c S' B ∈ hyperfilter ℕ := by
  refine Filter.inter_mem (hS' B) ?_
  rw [Ultrafilter.mem_coe]
  exact Filter.iInter_mem.mpr fun w ↦ ramseyStepColoring_spec c (Subtype.val ∘ w)

private lemma apply_comp_eq_ramseyStepColoring {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin (n + 1) → ℕ) → α) {S' : Finset ℕ → Set ℕ} {g : ℕ → ℕ} {F : ℕ → Finset ℕ}
    (hgS : ∀ m : ℕ, g m ∈ ramseyStepSet c S' (F m))
    (hgF : ∀ ⦃i m : ℕ⦄, i < m → g i ∈ F m) {v : Fin (n + 1) → ℕ} (hv : StrictMono v) :
    c (g ∘ v) = ramseyStepColoring c (g ∘ Fin.init v) := by
  let m : ℕ := v (Fin.last n)
  let w : Fin n → F m := fun i ↦ ⟨g (v i.castSucc), hgF (hv (Fin.castSucc_lt_last i))⟩
  have hgm := (mem_ramseyStepSet.mp (hgS m)).2 w
  have hw : Subtype.val ∘ w = g ∘ Fin.init v := rfl
  have hsnoc : Fin.snoc (g ∘ Fin.init v) (g m) = g ∘ v := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [m]
    | cast j => simp [Fin.init]
  rwa [hw, hsnoc] at hgm

private lemma exists_hyperfilter_family_tuple {α : Type*} [Finite α] :
    ∀ (n : ℕ) (c : (Fin n → ℕ) → α), ∃ (a : α) (S : Finset ℕ → Set ℕ),
      (∀ B : Finset ℕ, S B ∈ hyperfilter ℕ) ∧
      ∀ (g : ℕ → ℕ) (F : ℕ → Finset ℕ),
        (∀ m : ℕ, g m ∈ S (F m)) → (∀ ⦃i m : ℕ⦄, i < m → g i ∈ F m) →
        ∀ v : Fin n → ℕ, StrictMono v → c (g ∘ v) = a
  | 0, c => ⟨c Fin.elim0, fun _ ↦ univ, fun _ ↦ Filter.univ_mem,
      fun g _ _ _ v _ ↦ by rw [Subsingleton.elim (g ∘ v) Fin.elim0]⟩
  | n + 1, c => by
    obtain ⟨a, S', hS', hmono⟩ := exists_hyperfilter_family_tuple n (ramseyStepColoring c)
    refine ⟨a, ramseyStepSet c S', ramseyStepSet_mem_hyperfilter c hS', fun g F hgS hgF v hv ↦ ?_⟩
    rw [apply_comp_eq_ramseyStepColoring c hgS hgF hv]
    exact hmono g F (fun m ↦ (mem_ramseyStepSet.mp (hgS m)).1) hgF (Fin.init v)
      fun i j hij ↦ hv (Fin.castSucc_lt_castSucc_iff.mpr hij)

/-- **Infinite Ramsey's Theorem (Tuple Form on `ℕ`)** (Ramsey 1929, recalled in Section 1):
for any finite color type `α` and any coloring `c : (Fin n → ℕ) → α`, there exist `a : α` and
strictly increasing `g : ℕ → ℕ` such that `c (g ∘ v) = a` for every strictly increasing
`v : Fin n → ℕ`. -/
theorem exists_strictMono_tuple_color {α : Type*} [Finite α] {n : ℕ}
    (c : (Fin n → ℕ) → α) :
    ∃ a : α, ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ v : Fin n → ℕ, StrictMono v → c (g ∘ v) = a := by
  obtain ⟨a, S, hS, hmono⟩ := exists_hyperfilter_family_tuple n c
  let step : Finset ℕ → ℕ := ramseyChooseNext hS
  exact ⟨a, ramseyStepSeq step,
    strictMono_ramseyStepSeq (fun B _ hx ↦ lt_ramseyChooseNext hS B hx),
    hmono (ramseyStepSeq step) (ramseySeqFinset step) (fun _ ↦ ramseyChooseNext_mem hS _)
      (fun _ _ h ↦ ramseyStepSeq_mem_ramseySeqFinset step h)⟩

end InfiniteRamsey

section BasicPredicates

variable {A : Type*}

/-- Two elements `a, b` of a type equipped with `≤` are *incomparable* (`a ⊥ b`) if `¬ a ≤ b` and
`¬ b ≤ a`. -/
@[expose] def Incomp [LE A] (a b : A) : Prop :=
  ¬ a ≤ b ∧ ¬ b ≤ a

/-- Definitional characterization of `Incomp`. -/
@[grind =]
theorem incomp_iff [LE A] {a b : A} : Incomp a b ↔ ¬ a ≤ b ∧ ¬ b ≤ a :=
  Iff.rfl

/-- `Incomp` is symmetric. -/
theorem Incomp.symm [LE A] {a b : A} (h : Incomp a b) : Incomp b a :=
  ⟨h.2, h.1⟩

/-- `Incomp` is irreflexive on preorders. -/
theorem Incomp.irrefl [Preorder A] (a : A) : ¬ Incomp a a :=
  fun h ↦ h.1 le_rfl

/-- An infinite sequence `a : ℕ → A` is a *descending chain* if `a (i + 1) < a i` for all
`i : ℕ`. -/
@[expose] def IsDescendingChain [LT A] (a : ℕ → A) : Prop :=
  ∀ i : ℕ, a (i + 1) < a i

/-- Definitional characterization of `IsDescendingChain`. -/
@[grind =]
theorem isDescendingChain_iff [LT A] {a : ℕ → A} :
    IsDescendingChain a ↔ ∀ i : ℕ, a (i + 1) < a i :=
  Iff.rfl

/-- An infinite sequence `a : ℕ → A` is an *ascending chain* if `a i < a (i + 1)` for all
`i : ℕ`. -/
@[expose] def IsAscendingChain [LT A] (a : ℕ → A) : Prop :=
  ∀ i : ℕ, a i < a (i + 1)

/-- Definitional characterization of `IsAscendingChain`. -/
@[grind =]
theorem isAscendingChain_iff [LT A] {a : ℕ → A} :
    IsAscendingChain a ↔ ∀ i : ℕ, a i < a (i + 1) :=
  Iff.rfl

/-- An infinite sequence `a : ℕ → A` is an *antichain* if `a i ≤ a j → i = j` for all
`i, j : ℕ`. -/
@[expose] def IsAntichainSeq [LE A] (a : ℕ → A) : Prop :=
  ∀ i j : ℕ, a i ≤ a j → i = j

/-- Definitional characterization of `IsAntichainSeq`. -/
@[grind =]
theorem isAntichainSeq_iff [LE A] {a : ℕ → A} :
    IsAntichainSeq a ↔ ∀ i j : ℕ, a i ≤ a j → i = j :=
  Iff.rfl

/-- A sequence `b : ℕ → A` is a *subsequence* of `a : ℕ → A` if `b = a ∘ t` for some strictly
increasing index map `t : ℕ → ℕ`. -/
@[expose] def IsSubseq (b a : ℕ → A) : Prop :=
  ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, b i = a (t i)

/-- Definitional characterization of `IsSubseq`. -/
@[grind =]
theorem isSubseq_iff {b a : ℕ → A} :
    IsSubseq b a ↔ ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, b i = a (t i) :=
  Iff.rfl

/-- Any composition `a ∘ t` with strictly monotone `t : ℕ → ℕ` is a subsequence of `a`. -/
theorem isSubseq_comp {a : ℕ → A} {t : ℕ → ℕ} (ht : StrictMono t) : IsSubseq (a ∘ t) a :=
  ⟨t, ht, fun _ ↦ rfl⟩

/-- Definition 3.1: a sequence `a : ℕ → A` is *good* if there exist `i < j` with `a i ≤ a j`. -/
@[expose] def IsGoodSeq [LE A] (a : ℕ → A) : Prop :=
  ∃ i j : ℕ, i < j ∧ a i ≤ a j

/-- Definitional characterization of `IsGoodSeq`. -/
@[grind =]
theorem isGoodSeq_iff [LE A] {a : ℕ → A} :
    IsGoodSeq a ↔ ∃ i j : ℕ, i < j ∧ a i ≤ a j :=
  Iff.rfl

/-- Definition 3.1 (general relation form): a sequence `a : ℕ → A` is *bad* for a binary relation
`r` if there are no `i < j` with `r (a i) (a j)`. -/
@[expose] def IsBadSeq (r : A → A → Prop) (a : ℕ → A) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < j → ¬ r (a i) (a j)

/-- Definitional characterization of `IsBadSeq`. -/
@[grind =]
theorem isBadSeq_iff {r : A → A → Prop} {a : ℕ → A} :
    IsBadSeq r a ↔ ∀ ⦃i j : ℕ⦄, i < j → ¬ r (a i) (a j) :=
  Iff.rfl

/-- A sequence is bad for `≤` if and only if it is not good. -/
theorem isBadSeq_le_iff_not_isGoodSeq [LE A] {a : ℕ → A} :
    IsBadSeq (· ≤ ·) a ↔ ¬ IsGoodSeq a := by
  simp only [IsBadSeq, IsGoodSeq, not_exists, not_and]

/-- `WellQuasiOrderedLE A` holds if and only if every sequence in `A` is good. -/
theorem wellQuasiOrderedLE_iff_forall_isGoodSeq [LE A] :
    WellQuasiOrderedLE A ↔ ∀ a : ℕ → A, IsGoodSeq a :=
  wellQuasiOrderedLE_def A

/-- In a preorder, `a : ℕ → A` is a descending chain if and only if `a` is strictly antitone. -/
theorem isDescendingChain_iff_strictAnti [Preorder A] {a : ℕ → A} :
    IsDescendingChain a ↔ StrictAnti a :=
  ⟨strictAnti_nat_of_succ_lt, fun h i ↦ h (Nat.lt_succ_self i)⟩

/-- In a preorder, `a : ℕ → A` is an ascending chain if and only if `a` is strictly monotone. -/
theorem isAscendingChain_iff_strictMono [Preorder A] {a : ℕ → A} :
    IsAscendingChain a ↔ StrictMono a :=
  ⟨strictMono_nat_of_lt_succ, fun h i ↦ h (Nat.lt_succ_self i)⟩

/-- In a preorder, `a : ℕ → A` is an antichain sequence if and only if `a i ⊥ a j` for all
`i < j`. -/
theorem isAntichainSeq_iff_forall_lt_incomp [Preorder A] {a : ℕ → A} :
    IsAntichainSeq a ↔ ∀ i j : ℕ, i < j → Incomp (a i) (a j) := by
  constructor
  · intro h i j hij
    exact ⟨fun hle ↦ hij.ne (h i j hle), fun hle ↦ hij.ne' (h j i hle)⟩
  · intro h i j hle
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hle (h i j hij).1
    · rfl
    · exact absurd hle (h j i hji).2

/-- Every descending chain is bad for `≤`. -/
theorem IsDescendingChain.isBadSeq [Preorder A] {a : ℕ → A} (ha : IsDescendingChain a) :
    IsBadSeq (· ≤ ·) a := by
  intro i j hij hle
  exact (isDescendingChain_iff_strictAnti.mp ha hij).not_ge hle

/-- Every antichain sequence is bad for `≤`. -/
theorem IsAntichainSeq.isBadSeq [LE A] {a : ℕ → A} (ha : IsAntichainSeq a) :
    IsBadSeq (· ≤ ·) a :=
  fun _ _ hij hle ↦ hij.ne (ha _ _ hle)

/-- A descending chain in `A` exists if and only if `¬ WellFoundedLT A`. -/
theorem not_exists_isDescendingChain_iff_wellFoundedLT [Preorder A] :
    (¬ ∃ a : ℕ → A, IsDescendingChain a) ↔ WellFoundedLT A := by
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  · intro h
    refine ⟨fun f ↦ h ⟨f, fun i ↦ f.map_rel_iff.mpr (Nat.lt_succ_self i)⟩⟩
  · rintro ⟨hempty⟩ ⟨a, ha⟩
    have hsa : StrictAnti a := isDescendingChain_iff_strictAnti.mp ha
    exact hempty ⟨⟨a, hsa.injective⟩, fun {_ _} ↦ hsa.lt_iff_gt⟩

/-- An ascending chain in `A` exists if and only if `¬ WellFoundedGT A`. -/
theorem not_exists_isAscendingChain_iff_wellFoundedGT [Preorder A] :
    (¬ ∃ a : ℕ → A, IsAscendingChain a) ↔ WellFoundedGT A := by
  have hdual : (∃ a : ℕ → A, IsAscendingChain a) ↔ ∃ a : ℕ → Aᵒᵈ, IsDescendingChain a := by
    constructor <;> rintro ⟨a, ha⟩
    · exact ⟨fun i ↦ OrderDual.toDual (a i), ha⟩
    · exact ⟨fun i ↦ OrderDual.ofDual (a i), ha⟩
  rw [hdual]
  exact not_exists_isDescendingChain_iff_wellFoundedLT (A := Aᵒᵈ)

/-- A partial order has no infinite descending chain if and only if every nonempty subset has a
minimal element. -/
theorem no_descendingChain_iff_forall_nonempty_exists_minimal [PartialOrder A] :
    (¬ ∃ a : ℕ → A, IsDescendingChain a) ↔
      ∀ X : Set A, X.Nonempty → ∃ m, Minimal (· ∈ X) m := by
  rw [not_exists_isDescendingChain_iff_wellFoundedLT]
  constructor
  · intro hwf X hX
    exact exists_minimal_of_wellFoundedLT (· ∈ X) hX
  · intro hmin
    refine ⟨fun x ↦ ?_⟩
    by_contra hnot
    let S : Set A := {y : A | ¬ Acc (· < ·) y}
    obtain ⟨m, hm⟩ := hmin S ⟨x, hnot⟩
    apply hm.1
    refine Acc.intro m fun y hy ↦ ?_
    by_contra hyS
    exact hy.ne (le_antisymm hy.le (hm.2 hyS hy.le))

/-- Counterexample showing that having a minimal element in every nonempty finite subset does not
preclude an infinite descending chain: in `(ℤ, ≤)`, every nonempty finite subset has a minimal
element while `i ↦ -(i : ℤ)` is a descending chain. -/
theorem int_finite_nonempty_exists_minimal_and_exists_descendingChain :
    (∀ X : Set ℤ, X.Finite → X.Nonempty → ∃ m, Minimal (· ∈ X) m) ∧
      ∃ a : ℕ → ℤ, IsDescendingChain a := by
  refine ⟨fun X hXfin hXne ↦ ?_, ⟨fun i ↦ -(i : ℤ), fun i ↦ by dsimp only; omega⟩⟩
  obtain ⟨m, hm⟩ := hXfin.exists_minimalFor id X hXne
  exact ⟨m, hm.1, fun y hy hle ↦ hm.2 hy hle⟩

/-- **Ramsey's Four-Way Subsequence Dichotomy** (Lemma 2.1): every sequence in a partial order has a
subsequence that is constant, strictly descending, strictly ascending, or an antichain. -/
theorem exists_subseq_const_or_chain_or_antichain [PartialOrder A] (a : ℕ → A) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      ((∀ i j : ℕ, a (t i) = a (t j)) ∨
        IsDescendingChain (a ∘ t) ∨
        IsAscendingChain (a ∘ t) ∨
        IsAntichainSeq (a ∘ t)) := by
  classical
  let color : (Fin 2 → ℕ) → Fin 4 := fun v ↦
    if a (v 0) = a (v 1) then 0
    else if a (v 0) < a (v 1) then 1
    else if a (v 1) < a (v 0) then 2
    else 3
  obtain ⟨c, t, ht, hmono⟩ := exists_strictMono_tuple_color color
  have hpair {i j : ℕ} (hij : i < j) :
      (if a (t i) = a (t j) then (0 : Fin 4)
        else if a (t i) < a (t j) then 1
        else if a (t j) < a (t i) then 2
        else 3) = c := by
    let v : Fin 2 → ℕ := fun k ↦ if k.1 = 0 then i else j
    have hv : StrictMono v := fun k l hkl ↦ by
      have hk : k.1 = 0 := by omega
      have hl : l.1 ≠ 0 := by omega
      simpa only [v, hk, hl, ↓reduceIte] using hij
    simpa only [color, Function.comp_apply, v, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero] using hmono v hv
  refine ⟨t, ht, ?_⟩
  fin_cases c
  · left
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h := hpair hij
      by_contra hne
      simp only [hne, ↓reduceIte] at h
      split_ifs at h <;> cases h
    · rfl
    · have h := hpair hji
      by_contra hne
      have hne' : a (t j) ≠ a (t i) := Ne.symm hne
      simp only [hne', ↓reduceIte] at h
      split_ifs at h <;> cases h
  · right; right; left
    intro i
    have h := hpair (Nat.lt_succ_self i)
    by_contra hnot
    split_ifs at h
    · cases h
    · exact hnot ‹_›
    · cases h
    · cases h
  · right; left
    intro i
    have h := hpair (Nat.lt_succ_self i)
    by_contra hnot
    split_ifs at h
    · cases h
    · cases h
    · exact hnot ‹_›
    · cases h
  · right; right; right
    rw [isAntichainSeq_iff_forall_lt_incomp]
    intro i j hij
    have h := hpair hij
    have hne : a (t i) ≠ a (t j) := by
      intro heq; simp only [heq, ↓reduceIte] at h; cases h
    have hlt1 : ¬ a (t i) < a (t j) := by
      intro hlt; simp only [hne, hlt, ↓reduceIte] at h; cases h
    have hlt2 : ¬ a (t j) < a (t i) := by
      intro hlt; simp only [hne, hlt1, hlt, ↓reduceIte] at h; cases h
    exact ⟨fun hle ↦ hlt1 (lt_of_le_of_ne hle hne),
      fun hle ↦ hlt2 (lt_of_le_of_ne hle (Ne.symm hne))⟩

end BasicPredicates

section UpwardClosedCarrier

variable {A : Type*}

/-- The poset `U(A, ≤)` of upward closed subsets of `(A, ≤)`, ordered by **set inclusion** `⊆`.
Note that Mathlib's `UpperSet A` is ordered by reverse inclusion `⊇`, so `UpwardClosed A` is
order-isomorphic to `(UpperSet A)ᵒᵈ`. -/
@[ext]
structure UpwardClosed (A : Type*) [LE A] where
  /-- The underlying subset of `A`. -/
  carrier : Set A
  /-- Upward closure property: `u ∈ carrier` and `u ≤ a` imply `a ∈ carrier`. -/
  upper' : IsUpperSet carrier

namespace UpwardClosed

variable [LE A]

/-- `SetLike` instance for `UpwardClosed A`. -/
instance instSetLike : SetLike (UpwardClosed A) A where
  coe U := U.carrier
  coe_injective _ _ h := UpwardClosed.ext h

/-- Partial order on `UpwardClosed A` given by set inclusion `⊆`. -/
instance instPartialOrder : PartialOrder (UpwardClosed A) :=
  PartialOrder.lift (fun U : UpwardClosed A ↦ (U : Set A)) SetLike.coe_injective

/-- Coercion of `UpwardClosed.mk` to `Set A`. -/
@[simp, norm_cast]
theorem coe_mk (s : Set A) (hs : IsUpperSet s) : ((⟨s, hs⟩ : UpwardClosed A) : Set A) = s :=
  rfl

/-- Membership in `UpwardClosed.mk`. -/
@[simp, grind =]
theorem mem_mk {s : Set A} {hs : IsUpperSet s} {a : A} :
    a ∈ (⟨s, hs⟩ : UpwardClosed A) ↔ a ∈ s :=
  Iff.rfl

/-- Every `U : UpwardClosed A` has an upward closed carrier. -/
theorem isUpperSet (U : UpwardClosed A) : IsUpperSet (U : Set A) :=
  U.upper'

/-- Order characterization on `UpwardClosed A`: `U ≤ V ↔ (U : Set A) ⊆ V`. -/
@[simp, grind =]
theorem le_iff_subset {U V : UpwardClosed A} : U ≤ V ↔ (U : Set A) ⊆ V :=
  Iff.rfl

/-- Strict order characterization on `UpwardClosed A`: `U < V ↔ (U : Set A) ⊂ V`. -/
@[simp, grind =]
theorem lt_iff_ssubset {U V : UpwardClosed A} : U < V ↔ (U : Set A) ⊂ V :=
  Iff.rfl

/-- The universal upward closed subset `A` of `UpwardClosed A`. -/
@[expose] def univ : UpwardClosed A :=
  ⟨Set.univ, isUpperSet_univ⟩

/-- Definitional formula for `UpwardClosed.univ`. -/
theorem univ_def : (univ : UpwardClosed A) = ⟨Set.univ, isUpperSet_univ⟩ :=
  rfl

/-- Coercion of `UpwardClosed.univ` to `Set A`. -/
@[simp, grind =]
theorem coe_univ : ((univ : UpwardClosed A) : Set A) = Set.univ :=
  rfl

/-- Every element belongs to `UpwardClosed.univ`. -/
@[simp]
theorem mem_univ (a : A) : a ∈ (univ : UpwardClosed A) :=
  Set.mem_univ a

/-- Every upward closed set is contained in `UpwardClosed.univ`. -/
theorem le_univ (U : UpwardClosed A) : U ≤ univ :=
  Set.subset_univ _

/-- The empty upward closed subset `∅` of `UpwardClosed A`. -/
@[expose] def empty : UpwardClosed A :=
  ⟨∅, isUpperSet_empty⟩

/-- Definitional formula for `UpwardClosed.empty`. -/
theorem empty_def : (empty : UpwardClosed A) = ⟨∅, isUpperSet_empty⟩ :=
  rfl

/-- Coercion of `UpwardClosed.empty` to `Set A`. -/
@[simp, grind =]
theorem coe_empty : ((empty : UpwardClosed A) : Set A) = ∅ :=
  rfl

/-- No element belongs to `UpwardClosed.empty`. -/
@[simp]
theorem not_mem_empty (a : A) : a ∉ (empty : UpwardClosed A) :=
  Set.notMem_empty a

/-- Canonical order isomorphism `UpwardClosed A ≃o (UpperSet A)ᵒᵈ`. -/
@[expose] def orderIsoUpperSetDual : UpwardClosed A ≃o (UpperSet A)ᵒᵈ where
  toFun U := OrderDual.toDual ⟨U.carrier, U.upper'⟩
  invFun U := ⟨(OrderDual.ofDual U : UpperSet A).carrier, (OrderDual.ofDual U : UpperSet A).upper⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `UpwardClosed.orderIsoUpperSetDual`. -/
theorem orderIsoUpperSetDual_def (U : UpwardClosed A) :
    orderIsoUpperSetDual U = OrderDual.toDual ⟨U.carrier, U.upper'⟩ :=
  rfl

/-- Coercion of `UpwardClosed.orderIsoUpperSetDual` agrees with the underlying set. -/
@[simp, grind =]
theorem coe_ofDual_orderIsoUpperSetDual (U : UpwardClosed A) :
    ((OrderDual.ofDual (orderIsoUpperSetDual U) : UpperSet A) : Set A) = U :=
  rfl

/-- Inverse evaluation of `UpwardClosed.orderIsoUpperSetDual`. -/
@[simp, grind =]
theorem coe_orderIsoUpperSetDual_symm (U : (UpperSet A)ᵒᵈ) :
    ((orderIsoUpperSetDual.symm U : UpwardClosed A) : Set A) =
      ((OrderDual.ofDual U : UpperSet A) : Set A) :=
  rfl

/-- In a linear order, `UpwardClosed A` is totally ordered by inclusion. -/
theorem le_total_of_linearOrder {L : Type*} [LinearOrder L] (U V : UpwardClosed L) :
    U ≤ V ∨ V ≤ U := by
  by_contra h
  push Not at h
  obtain ⟨u, huU, huV⟩ := Set.not_subset.mp h.1
  obtain ⟨v, hvV, hvU⟩ := Set.not_subset.mp h.2
  rcases le_total u v with huv | hvu
  · exact hvU (U.isUpperSet huv huU)
  · exact huV (V.isUpperSet hvu hvV)

/-- A linearly ordered type has no antichain sequence of upward closed subsets. -/
theorem not_exists_isAntichainSeq_of_linearOrder {L : Type*} [LinearOrder L] :
    ¬ ∃ F : ℕ → UpwardClosed L, IsAntichainSeq F := by
  rintro ⟨F, hF⟩
  rcases le_total_of_linearOrder (F 0) (F 1) with h01 | h10
  · exact Nat.zero_ne_one (hF 0 1 h01)
  · exact Nat.one_ne_zero (hF 1 0 h10)

end UpwardClosed

/-- The upward closed subset `↑B = {a ∈ A | ∃ b ∈ B, b ≤ a}` generated by a subset `B ⊆ A`. -/
@[expose] def upwardClosure [Preorder A] (B : Set A) : UpwardClosed A :=
  ⟨(upperClosure B : Set A), (upperClosure B).upper⟩

/-- Definitional formula for `upwardClosure`. -/
theorem upwardClosure_def [Preorder A] (B : Set A) :
    upwardClosure B = ⟨(upperClosure B : Set A), (upperClosure B).upper⟩ :=
  rfl

/-- Membership characterization for `upwardClosure`: `a ∈ ↑B ↔ ∃ b ∈ B, b ≤ a`. -/
@[grind =]
theorem mem_upwardClosure [Preorder A] {B : Set A} {a : A} :
    a ∈ upwardClosure B ↔ ∃ b ∈ B, b ≤ a :=
  Iff.rfl

/-- Every element of `B` lies in `upwardClosure B`. -/
theorem subset_upwardClosure [Preorder A] (B : Set A) : B ⊆ upwardClosure B :=
  subset_upperClosure

/-- Monotonicity of `upwardClosure` under subset inclusion. -/
theorem upwardClosure_mono [Preorder A] {B C : Set A} (h : B ⊆ C) :
    upwardClosure B ≤ upwardClosure C :=
  fun _ ⟨b, hb, hba⟩ ↦ ⟨b, h hb, hba⟩

end UpwardClosedCarrier

section BadSequencesAndACC

variable {A : Type*}

/-- Lemma 3.2: in a partial order `(A, ≤)`, every infinite sequence is good if and only if `(A, ≤)`
has no descending chain and no antichain. -/
theorem forall_isGoodSeq_iff_no_desc_no_antichain [PartialOrder A] :
    (∀ a : ℕ → A, IsGoodSeq a) ↔
      (¬ ∃ a : ℕ → A, IsDescendingChain a) ∧ (¬ ∃ a : ℕ → A, IsAntichainSeq a) := by
  constructor
  · intro hgood
    exact ⟨fun ⟨a, ha⟩ ↦ isBadSeq_le_iff_not_isGoodSeq.mp ha.isBadSeq (hgood a),
      fun ⟨a, ha⟩ ↦ isBadSeq_le_iff_not_isGoodSeq.mp ha.isBadSeq (hgood a)⟩
  · rintro ⟨hndesc, hnant⟩ a
    obtain ⟨t, ht, hconst | hdesc | hasc | hant⟩ := exists_subseq_const_or_chain_or_antichain a
    · exact ⟨t 0, t 1, ht Nat.zero_lt_one, (hconst 0 1).le⟩
    · exact absurd ⟨a ∘ t, hdesc⟩ hndesc
    · exact ⟨t 0, t 1, ht Nat.zero_lt_one, (hasc 0).le⟩
    · exact absurd ⟨a ∘ t, hant⟩ hnant

/-- Bridge between `WellQuasiOrderedLE A` and the absence of descending chains and antichains in a
partial order `(A, ≤)`. -/
theorem wellQuasiOrderedLE_iff_no_desc_no_antichain [PartialOrder A] :
    WellQuasiOrderedLE A ↔
      (¬ ∃ a : ℕ → A, IsDescendingChain a) ∧ (¬ ∃ a : ℕ → A, IsAntichainSeq a) :=
  wellQuasiOrderedLE_iff_forall_isGoodSeq.trans forall_isGoodSeq_iff_no_desc_no_antichain

/-- A sequence `a : ℕ → A` is a *minimal bad sequence* in `(A, ≤)` if it is bad and for every
`i : ℕ` and every `b < a i`, every sequence agreeing with `a` on indices `< i` and taking value
`b` at `i` is good. -/
@[expose] def IsMinimalBadSeq [PartialOrder A] (a : ℕ → A) : Prop :=
  IsBadSeq (· ≤ ·) a ∧
    ∀ (i : ℕ) (b : A), b < a i →
      ∀ y : ℕ → A, (∀ k < i, y k = a k) → y i = b → IsGoodSeq y

/-- Definitional characterization of `IsMinimalBadSeq`. -/
@[grind =]
theorem isMinimalBadSeq_iff [PartialOrder A] {a : ℕ → A} :
    IsMinimalBadSeq a ↔
      IsBadSeq (· ≤ ·) a ∧
        ∀ (i : ℕ) (b : A), b < a i →
          ∀ y : ℕ → A, (∀ k < i, y k = a k) → y i = b → IsGoodSeq y :=
  Iff.rfl

private theorem exists_minimal_isBadSeq_of_wf {s lt : A → A → Prop} (hwf : WellFounded lt)
    (hbad : ∃ f : ℕ → A, IsBadSeq s f) :
    ∃ f : ℕ → A, IsBadSeq s f ∧
      ∀ (n : ℕ) (h : ℕ → A), (∀ k < n, h k = f k) → lt (h n) (f n) → ¬ IsBadSeq s h := by
  let Bad := {g : ℕ → A // IsBadSeq s g}
  let cand (n : ℕ) (g : ℕ → A) : Set A :=
    {x : A | ∃ h : ℕ → A, IsBadSeq s h ∧ (∀ k < n, h k = g k) ∧ h n = x}
  have hcand (n : ℕ) (g : Bad) : (cand n g.1).Nonempty :=
    ⟨g.1 n, g.1, g.2, fun _ _ ↦ rfl, rfl⟩
  have hmin_mem (n : ℕ) (g : Bad) : hwf.min (cand n g.1) (hcand n g) ∈ cand n g.1 :=
    hwf.min_mem (cand n g.1) (hcand n g)
  let step (n : ℕ) (g : Bad) : Bad :=
    ⟨Classical.choose (hmin_mem n g), (Classical.choose_spec (hmin_mem n g)).1⟩
  have hstep_lt (n : ℕ) (g : Bad) {k : ℕ} (hk : k < n) : (step n g).1 k = g.1 k :=
    (Classical.choose_spec (hmin_mem n g)).2.1 k hk
  have hstep_eq (n : ℕ) (g : Bad) : (step n g).1 n = hwf.min (cand n g.1) (hcand n g) :=
    (Classical.choose_spec (hmin_mem n g)).2.2
  let g₀ : Bad := ⟨Classical.choose hbad, Classical.choose_spec hbad⟩
  let G : ℕ → Bad := Nat.rec g₀ step
  let f (n : ℕ) : A := (G (n + 1)).1 n
  have hG {k m : ℕ} (hkm : k < m) : (G m).1 k = f k := by
    induction m with
    | zero => exact absurd hkm (Nat.not_lt_zero k)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
      · exact (hstep_lt m (G m) hlt).trans (ih hlt)
      · rfl
  refine ⟨f, fun m n hmn hs ↦ ?_, fun n h hpre hlt hhbad ↦ ?_⟩
  · rw [← hG (Nat.lt_succ_of_lt hmn), ← hG (Nat.lt_succ_self n)] at hs
    exact (G (n + 1)).2 hmn hs
  · have hmem : h n ∈ cand n (G n).1 :=
      ⟨h, hhbad, fun k hk ↦ (hpre k hk).trans (hG hk).symm, rfl⟩
    have hfn : f n = hwf.min (cand n (G n).1) (hcand n (G n)) := hstep_eq n (G n)
    rw [hfn] at hlt
    exact hwf.notMem_of_lt_min hlt hmem

/-- Lemma 3.3: if a partial order `(A, ≤)` has no descending chain and has an antichain, then it
admits a minimal bad sequence. -/
theorem exists_isMinimalBadSeq [PartialOrder A]
    (hndesc : ¬ ∃ a : ℕ → A, IsDescendingChain a)
    (hant : ∃ a : ℕ → A, IsAntichainSeq a) :
    ∃ a : ℕ → A, IsMinimalBadSeq a := by
  have hwf : WellFoundedLT A := not_exists_isDescendingChain_iff_wellFoundedLT.mp hndesc
  have hbad : ∃ f : ℕ → A, IsBadSeq (· ≤ ·) f := by
    obtain ⟨f, hf⟩ := hant
    exact ⟨f, hf.isBadSeq⟩
  obtain ⟨a, ha_bad, ha_min⟩ := exists_minimal_isBadSeq_of_wf (wellFounded_lt (α := A)) hbad
  refine ⟨a, ha_bad, fun i b hb y hy_pre hy_i ↦ ?_⟩
  rw [← not_not (a := IsGoodSeq y), ← isBadSeq_le_iff_not_isGoodSeq]
  exact ha_min i y hy_pre (hy_i ▸ hb)

/-- **Dual Maximal Co-Bad Sequence Lemma**: If `(A, ≤)` has no ascending chain and has an
antichain, then `A` admits a sequence `X : ℕ → A` that is bad for `≥` (`∀ i < j, ¬ X j ≤ X i`) and
maximal after every finite prefix: for every `i : ℕ` and every `Y > X i`, every sequence agreeing
with `X` on `< i` and taking value `Y` at `i` admits `k < l` with `Z l ≤ Z k`. -/
theorem exists_maximal_coBadSeq [PartialOrder A]
    (hnasc : ¬ ∃ a : ℕ → A, IsAscendingChain a)
    (hant : ∃ a : ℕ → A, IsAntichainSeq a) :
    ∃ X : ℕ → A, IsBadSeq (· ≥ ·) X ∧
      ∀ (i : ℕ) (Y : A), X i < Y →
        ∀ Z : ℕ → A, (∀ k < i, Z k = X k) → Z i = Y → ∃ k l : ℕ, k < l ∧ Z l ≤ Z k := by
  have hndesc_dual : ¬ ∃ a : ℕ → Aᵒᵈ, IsDescendingChain a := by
    rintro ⟨a, ha⟩
    exact hnasc ⟨fun i ↦ OrderDual.ofDual (a i), ha⟩
  have hant_dual : ∃ a : ℕ → Aᵒᵈ, IsAntichainSeq a := by
    obtain ⟨a, ha⟩ := hant
    exact ⟨fun i ↦ OrderDual.toDual (a i), fun i j hle ↦ (ha j i hle).symm⟩
  obtain ⟨a, ha_bad, ha_min⟩ := exists_isMinimalBadSeq hndesc_dual hant_dual
  refine ⟨fun i ↦ OrderDual.ofDual (a i), ha_bad, fun i Y hY Z hZ_pre hZ_i ↦ ?_⟩
  obtain ⟨k, l, hkl, hle⟩ :=
    ha_min i (OrderDual.toDual Y) hY (fun n ↦ OrderDual.toDual (Z n))
      (fun k hk ↦ congrArg OrderDual.toDual (hZ_pre k hk)) (congrArg OrderDual.toDual hZ_i)
  exact ⟨k, l, hkl, hle⟩

/-- Lemma 3.4: a partial order `(A, ≤)` has no descending chain and no antichain if and only if
`(UpwardClosed A, ⊆)` has no ascending chain. -/
theorem no_desc_and_no_antichain_iff_no_asc_upwardClosed [PartialOrder A] :
    ((¬ ∃ a : ℕ → A, IsDescendingChain a) ∧ (¬ ∃ a : ℕ → A, IsAntichainSeq a)) ↔
      ¬ ∃ C : ℕ → UpwardClosed A, IsAscendingChain C := by
  constructor
  · rintro h ⟨C, hC⟩
    have hex (i : ℕ) : ∃ c : A, c ∈ C (i + 1) ∧ c ∉ C i := by
      have hss : (C i : Set A) ⊂ (C (i + 1) : Set A) := hC i
      exact Set.exists_of_ssubset hss
    choose c hc_in hc_notIn using hex
    have hbad : IsBadSeq (· ≤ ·) c := by
      intro i j hij hle
      have hinc : C (i + 1) ≤ C j := by
        have hmono : StrictMono C := isAscendingChain_iff_strictMono.mp hC
        exact hmono.monotone hij
      exact hc_notIn j (hinc ((C (i + 1)).isUpperSet hle (hc_in i)))
    have hgood : IsGoodSeq c := (forall_isGoodSeq_iff_no_desc_no_antichain.mpr h) c
    exact isBadSeq_le_iff_not_isGoodSeq.mp hbad hgood
  · intro hnasc
    have hbad_to_asc : ∀ a : ℕ → A, IsBadSeq (· ≤ ·) a →
        ∃ C : ℕ → UpwardClosed A, IsAscendingChain C := by
      intro a ha
      refine ⟨fun i ↦ upwardClosure {x : A | ∃ k < i, x = a k}, fun i ↦ ?_⟩
      refine Set.ssubset_iff_subset_ne.mpr ⟨upwardClosure_mono fun x ⟨k, hk, hx⟩ ↦
        ⟨k, Nat.lt_succ_of_lt hk, hx⟩, fun heq ↦ ?_⟩
      have hmem : a i ∈ (upwardClosure {x : A | ∃ k < i + 1, x = a k} : Set A) :=
        ⟨a i, ⟨i, Nat.lt_succ_self i, rfl⟩, le_rfl⟩
      have hmem' : a i ∈ upwardClosure {x : A | ∃ k < i, x = a k} := by
        dsimp only at heq
        change a i ∈ (upwardClosure {x : A | ∃ k < i, x = a k} : Set A)
        rwa [heq]
      obtain ⟨_, ⟨k, hk, rfl⟩, hle⟩ := mem_upwardClosure.mp hmem'
      exact ha hk hle
    exact ⟨fun ⟨a, ha⟩ ↦ hnasc (hbad_to_asc a ha.isBadSeq),
      fun ⟨a, ha⟩ ↦ hnasc (hbad_to_asc a ha.isBadSeq)⟩

/-- `(ℕ, ≤)` has no descending chain and no antichain. -/
theorem exists_no_desc_no_antichain_nat :
    (¬ ∃ a : ℕ → ℕ, IsDescendingChain a) ∧ (¬ ∃ a : ℕ → ℕ, IsAntichainSeq a) :=
  wellQuasiOrderedLE_iff_no_desc_no_antichain.mp inferInstance

end BadSequencesAndACC

end Papers.arxiv_1812_03024
