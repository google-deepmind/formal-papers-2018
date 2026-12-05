module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.PathLists
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Tree Consistency and Common Prefix/Suffix Agreement

This module formalizes connected intersection of simple routing paths (`PathsIntersectConnected`),
shared prefixes and suffixes (`commonPrefix`, `commonSuffix`), and the structural prefix/suffix
agreement lemmas underlying junction measurements and recursive DFS path transfer.

## Main declarations

- **Connected intersection**: `PathsIntersectConnected`, `PathsIntersectConnected.refl`,
  `PathsIntersectConnected.symm`, `PathsIntersectConnected.reverse_left`,
  `PathsIntersectConnected.reverse_right`, `PathsIntersectConnected.map`.
- **Shared prefix/suffix extraction and agreement**: `commonPrefix`, `commonSuffix`,
  `eq_prefix_of_same_head`, `eq_suffix_of_same_getLast`, `mem_commonPrefix_iff`,
  `mem_commonSuffix_iff`, `disjoint_tails_of_commonPrefix`, `disjoint_inits_of_commonSuffix`,
  `le_prefixLen_commonPrefix_iff`, `prefixLen_diverge_eq_commonPrefix`.

## Source correspondence

- `section2.tex` (`arXiv:1804.04574v2`, Section 2.1, Definition 1, Equations (2)--(5)): tree
  consistency, prefix/suffix equality up to shared vertices, and junction distance identities.

## Formalization notes

None. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section TreeConsistency

variable {V W : Type*}

/-- Two simple vertex lists `l₁` and `l₂` have connected intersection (either traversing their
common segment in the same direction or in opposite directions). -/
def PathsIntersectConnected (l₁ l₂ : List V) : Prop :=
  ∀ (p₁ m₁ s₁ : List V) (x y : V),
    l₁ = p₁ ++ x :: m₁ ++ y :: s₁ → x ∈ l₂ → y ∈ l₂ →
    (∃ p₂ s₂, l₂ = p₂ ++ x :: m₁ ++ y :: s₂) ∨
    (∃ p₂ s₂, l₂ = p₂ ++ y :: m₁.reverse ++ x :: s₂)
lemma pathsIntersectConnected_def (l₁ l₂ : List V) : PathsIntersectConnected l₁ l₂ =
    ∀ (p₁ m₁ s₁ : List V) (x y : V), l₁ = p₁ ++ x :: m₁ ++ y :: s₁ → x ∈ l₂ → y ∈ l₂ →
      (∃ p₂ s₂, l₂ = p₂ ++ x :: m₁ ++ y :: s₂) ∨
      (∃ p₂ s₂, l₂ = p₂ ++ y :: m₁.reverse ++ x :: s₂) := rfl

@[refl] theorem PathsIntersectConnected.refl (l : List V) : PathsIntersectConnected l l := by
  intro p₁ m₁ s₁ x y hl _ _; exact Or.inl ⟨p₁, s₁, hl⟩
private theorem exists_append_of_mem_mem_ne {x y : V} {l : List V}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    (∃ p m s, l = p ++ x :: m ++ y :: s) ∨ (∃ p m s, l = p ++ y :: m ++ x :: s) := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx; simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hyp | rfl | hys
  · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hyp
    exact Or.inr ⟨p₁, p₂, s, by simp [List.append_assoc]⟩
  · exact (hne rfl).elim
  · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hys
    exact Or.inl ⟨p, s₁, s₂, by simp [List.append_assoc]⟩
private theorem nodup_cons_append_eq {a : V} {p₁ t₁ p₂ t₂ : List V}
    (hnd : (p₁ ++ a :: t₁).Nodup) (ha₂ : a ∉ p₂) (heq : p₁ ++ a :: t₁ = p₂ ++ a :: t₂) :
    p₁ = p₂ ∧ t₁ = t₂ := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with
    | nil => simpa using heq
    | cons _ _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact (ha₂ (heq.1 ▸ List.mem_cons_self)).elim
  | cons b _ ih => cases p₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rw [List.cons_append, List.nodup_cons] at hnd; exact (hnd.1 (heq.1.symm ▸ by simp)).elim
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htail⟩
      rw [List.cons_append] at hnd
      obtain ⟨hp, ht⟩ := ih hnd.of_cons (fun h ↦ ha₂ (List.mem_cons_of_mem b h)) htail
      exact ⟨congrArg (b :: ·) hp, ht⟩
private theorem nodup_middle_eq {l : List V} (hnd : l.Nodup) {x y : V}
    {p₁ m₁ s₁ p₂ m₂ s₂ : List V}
    (h₁ : l = p₁ ++ x :: m₁ ++ y :: s₁) (h₂ : l = p₂ ++ x :: m₂ ++ y :: s₂) :
    p₁ = p₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  have hnd1 : (p₁ ++ x :: (m₁ ++ y :: s₁)).Nodup := by rw [h₁, List.append_assoc] at hnd; exact hnd
  have hnd2 : (p₂ ++ x :: (m₂ ++ y :: s₂)).Nodup := by rw [h₂, List.append_assoc] at hnd; exact hnd
  have hx₂ : x ∉ p₂ := fun hx ↦ (List.nodup_append.1 hnd2).2.2 x hx x List.mem_cons_self rfl
  obtain ⟨hp, htail⟩ := nodup_cons_append_eq hnd1 hx₂
    (by simpa [List.append_assoc] using h₁.symm.trans h₂)
  have hnd_tail := (List.nodup_cons.1 (List.nodup_append.1 hnd1).2.1).2
  have h2' := List.nodup_append.1 (List.nodup_cons.1 (List.nodup_append.1 hnd2).2.1).2
  obtain ⟨hm, hs⟩ := nodup_cons_append_eq hnd_tail
    (fun hy ↦ h2'.2.2 y hy y List.mem_cons_self rfl) htail
  exact ⟨hp, hm, hs⟩
private theorem not_both_orders_of_nodup {x y : V} {p₁ m₁ s₁ p₂ m₂ s₂ : List V}
    (hnd : (p₁ ++ x :: m₁ ++ y :: s₁).Nodup)
    (h : p₁ ++ x :: m₁ ++ y :: s₁ = p₂ ++ y :: m₂ ++ x :: s₂) : False := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [List.nil_append, List.cons_append, List.nodup_cons] at hnd; exact hnd.1 (h.1 ▸ by simp)
    | cons _ p₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [List.nil_append, List.cons_append, List.nodup_cons] at hnd
      exact hnd.1 (h.2 ▸ (by simp [List.append_assoc] : x ∈ p₂' ++ y :: m₂ ++ x :: s₂))
  | cons _ p₁' ih => cases p₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [List.cons_append, List.cons_append, List.nodup_cons] at hnd
      exact hnd.1 (h.1.symm ▸ (by simp [List.append_assoc] : y ∈ p₁' ++ x :: m₁ ++ y :: s₁))
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [List.cons_append, List.cons_append] at hnd; exact ih hnd.of_cons h.2
/-- Symmetry of `PathsIntersectConnected` on nodup vertex lists. -/
theorem PathsIntersectConnected.symm {l₁ l₂ : List V} (h₂ : l₂.Nodup)
    (h : PathsIntersectConnected l₁ l₂) : PathsIntersectConnected l₂ l₁ := by
  intro p₂ m₂ s₂ x y hl₂ hx hy
  have hne : x ≠ y := by
    rw [hl₂, List.nodup_append] at h₂; rintro rfl; exact h₂.2.2 x (by simp) x List.mem_cons_self rfl
  rcases exists_append_of_mem_mem_ne hx hy hne with ⟨p₁, m₁, s₁, hl₁⟩ | ⟨p₁, m₁, s₁, hl₁⟩
  · rcases h p₁ m₁ s₁ x y hl₁ (hl₂ ▸ by simp) (hl₂ ▸ by simp) with ⟨_, _, hl₂'⟩ | ⟨_, _, hl₂'⟩
    · exact Or.inl ⟨p₁, s₁, (nodup_middle_eq h₂ hl₂ hl₂').2.1 ▸ hl₁⟩
    · exact (not_both_orders_of_nodup (hl₂ ▸ h₂) (hl₂.symm.trans hl₂')).elim
  · rcases h p₁ m₁ s₁ y x hl₁ (hl₂ ▸ by simp) (hl₂ ▸ by simp) with ⟨_, _, hl₂'⟩ | ⟨_, _, hl₂'⟩
    · exact (not_both_orders_of_nodup (hl₂ ▸ h₂) (hl₂.symm.trans hl₂')).elim
    · have hm' : m₁ = m₂.reverse := by
        simpa using (congrArg List.reverse (nodup_middle_eq h₂ hl₂ hl₂').2.1).symm
      exact Or.inr ⟨p₁, s₁, hm' ▸ hl₁⟩
/-- Reversing the second list preserves `PathsIntersectConnected`. -/
theorem PathsIntersectConnected.reverse_right {l₁ l₂ : List V}
    (h : PathsIntersectConnected l₁ l₂) : PathsIntersectConnected l₁ l₂.reverse := by
  intro p₁ m₁ s₁ x y hl₁ hx hy
  rcases h p₁ m₁ s₁ x y hl₁ (List.mem_reverse.1 hx) (List.mem_reverse.1 hy) with
    ⟨p₂, s₂, hl₂⟩ | ⟨p₂, s₂, hl₂⟩
  · refine Or.inr ⟨s₂.reverse, p₂.reverse, ?_⟩
    simpa [List.append_assoc] using congrArg List.reverse hl₂
  · refine Or.inl ⟨s₂.reverse, p₂.reverse, ?_⟩
    simpa [List.append_assoc] using congrArg List.reverse hl₂
/-- Reversing the first list preserves `PathsIntersectConnected`. -/
theorem PathsIntersectConnected.reverse_left {l₁ l₂ : List V}
    (h : PathsIntersectConnected l₁ l₂) : PathsIntersectConnected l₁.reverse l₂ := by
  intro p₁ m₁ s₁ x y hl₁ hx hy
  have hl₁' : l₁ = s₁.reverse ++ y :: m₁.reverse ++ x :: p₁.reverse := by
    simpa [List.append_assoc] using congrArg List.reverse hl₁
  rcases h s₁.reverse m₁.reverse p₁.reverse y x hl₁' hy hx with ⟨p₂, s₂, hl₂⟩ | ⟨p₂, s₂, hl₂⟩
  · exact Or.inr ⟨p₂, s₂, hl₂⟩
  · exact Or.inl ⟨p₂, s₂, by simpa using hl₂⟩
/-- Mapping an injection over both lists preserves `PathsIntersectConnected`. -/
theorem PathsIntersectConnected.map {f : V → W} (hf : Function.Injective f)
    {l₁ l₂ : List V} (h : PathsIntersectConnected l₁ l₂) :
    PathsIntersectConnected (l₁.map f) (l₂.map f) := by
  intro p₁ m₁ s₁ x y hl₁ hx hy
  rw [List.append_assoc, List.map_eq_append_iff] at hl₁
  rcases hl₁ with ⟨p₀, _, rfl, rfl, hrest₀⟩; rw [List.cons_append, List.map_eq_cons_iff] at hrest₀
  rcases hrest₀ with ⟨v, _, rfl, rfl, hr₁⟩; rw [List.map_eq_append_iff] at hr₁
  rcases hr₁ with ⟨m₀, _, rfl, rfl, hr₂⟩; rw [List.map_eq_cons_iff] at hr₂
  rcases hr₂ with ⟨u, s₀, rfl, rfl, rfl⟩
  obtain ⟨v', hv', hfv⟩ := List.mem_map.1 hx; obtain ⟨u', hu', hfu⟩ := List.mem_map.1 hy
  rw [hf hfv] at hv'; rw [hf hfu] at hu'
  rcases h p₀ m₀ s₀ v u (by simp [List.append_assoc]) hv' hu' with ⟨p₂, s₂, hl₂⟩ | ⟨p₂, s₂, hl₂⟩
  · exact Or.inl ⟨p₂.map f, s₂.map f, by simpa [List.append_assoc] using congrArg (List.map f) hl₂⟩
  · exact Or.inr ⟨p₂.map f, s₂.map f,
      by simpa [List.append_assoc, List.map_reverse] using congrArg (List.map f) hl₂⟩
/-- If two nodup lists share head `b` and satisfy `PathsIntersectConnected`, prefixes up to any
common vertex `x` coincide. -/
theorem eq_prefix_of_same_head [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) {b x : V} (hh₁ : l₁.head? = some b) (hh₂ : l₂.head? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) :
    prefixTo l₁ x = prefixTo l₂ x := by
  by_cases hbx : b = x
  · subst hbx; rcases l₁ with _ | ⟨_, _⟩ <;> rcases l₂ with _ | ⟨_, _⟩
    · simp at hh₁
    · simp at hh₁
    · simp at hh₂
    · simp only [List.head?_cons, Option.some.injEq] at hh₁ hh₂; subst hh₁ hh₂; simp
  · have hb₂ : b ∈ l₂ := List.mem_of_head? hh₂
    rcases l₁ with _ | ⟨a₁, t₁⟩
    · simp at hh₁
    · simp only [List.head?_cons, Option.some.injEq] at hh₁; subst hh₁
      obtain ⟨m₁, s₁, rfl⟩ := List.append_of_mem
        ((List.mem_cons.1 hx₁).elim (fun h ↦ (hbx h.symm).elim) id)
      have hbad : ∀ {p' s' : List V} {u : V}, l₂ = u :: (p' ++ a₁ :: s') → False := by
        intro p' s' u hl; have hhead : a₁ = u := by simpa [hh₂] using congrArg List.head? hl
        subst hhead; exact (List.nodup_cons.1 (hl ▸ hnd₂)).1 (by simp)
      rcases hconn [] m₁ s₁ a₁ x rfl hb₂ hx₂ with ⟨p₂, s₂, hl₂⟩ | ⟨p₂, s₂, hl₂⟩
      · cases p₂ with
        | cons c p₂' => exact (hbad (p' := p₂') (s' := m₁ ++ x :: s₂)
            (by simpa [List.append_assoc] using hl₂)).elim
        | nil =>
          have hx_not : x ∉ a₁ :: m₁ := by
            rw [List.nodup_cons] at hnd₁; intro hx; rcases List.mem_cons.1 hx with rfl | hxm
            · exact hbx rfl
            · exact (List.nodup_append.1 hnd₁.2).2.2 x hxm x List.mem_cons_self rfl
          rw [hl₂, List.nil_append]
          simpa [List.cons_append] using (prefixTo_append_cons (p := a₁ :: m₁) (s := s₁)
            hx_not).trans (prefixTo_append_cons (p := a₁ :: m₁) (s := s₂) hx_not).symm
      · cases p₂ with
        | nil => exact (hbx (by simpa [hh₂] using congrArg List.head? hl₂)).elim
        | cons _ p₂' => exact (hbad (p' := p₂' ++ x :: m₁.reverse) (s' := s₂)
            (by simpa [List.append_assoc] using hl₂)).elim
/-- If two nodup lists share last vertex `b` and satisfy `PathsIntersectConnected`, suffixes from
any common vertex `x` coincide. -/
theorem eq_suffix_of_same_getLast [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) {b x : V} (hl₁ : l₁.getLast? = some b) (hl₂ : l₂.getLast? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) :
    suffixFrom l₁ x = suffixFrom l₂ x := by
  have hpre := eq_prefix_of_same_head (List.nodup_reverse.2 hnd₁) (List.nodup_reverse.2 hnd₂)
    (by simpa [List.head?_reverse] using hl₁) (by simpa [List.head?_reverse] using hl₂)
    hconn.reverse_left.reverse_right (List.mem_reverse.2 hx₁) (List.mem_reverse.2 hx₂)
  rw [← suffixFrom_reverse hnd₁ hx₁, ← suffixFrom_reverse hnd₂ hx₂] at hpre
  exact List.reverse_injective hpre

/-- Longest shared prefix of two vertex lists. -/
def commonPrefix [DecidableEq V] : List V → List V → List V
  | x :: xs, y :: ys => if x = y then x :: commonPrefix xs ys else [] | _, _ => []
lemma commonPrefix_def [DecidableEq V] (l₁ l₂ : List V) : commonPrefix l₁ l₂ = match l₁, l₂ with
    | x :: xs, y :: ys => if x = y then x :: commonPrefix xs ys else [] | _, _ => [] := by
  cases l₁ <;> cases l₂ <;> rfl
@[simp] theorem commonPrefix_nil_left [DecidableEq V] (l : List V) : commonPrefix [] l = [] := rfl
@[simp] theorem commonPrefix_nil_right [DecidableEq V] (l : List V) : commonPrefix l [] = [] := by
  cases l <;> rfl
@[simp] theorem commonPrefix_cons_cons [DecidableEq V] (x y : V) (xs ys : List V) :
    commonPrefix (x :: xs) (y :: ys) = if x = y then x :: commonPrefix xs ys else [] := rfl
@[simp] theorem commonPrefix_self [DecidableEq V] (l : List V) : commonPrefix l l = l := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]
@[simp] theorem commonPrefix_append_self [DecidableEq V] (p t₁ t₂ : List V) :
    commonPrefix (p ++ t₁) (p ++ t₂) = p ++ commonPrefix t₁ t₂ := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]
/-- Longest shared suffix of two vertex lists. -/
def commonSuffix [DecidableEq V] (l₁ l₂ : List V) : List V :=
  (commonPrefix l₁.reverse l₂.reverse).reverse
lemma commonSuffix_def [DecidableEq V] (l₁ l₂ : List V) :
    commonSuffix l₁ l₂ = (commonPrefix l₁.reverse l₂.reverse).reverse := rfl
@[simp] theorem commonSuffix_nil_left [DecidableEq V] (l : List V) : commonSuffix [] l = [] := by
  simp [commonSuffix_def]
@[simp] theorem commonSuffix_nil_right [DecidableEq V] (l : List V) : commonSuffix l [] = [] := by
  simp [commonSuffix_def]
@[simp] theorem commonSuffix_self [DecidableEq V] (l : List V) : commonSuffix l l = l := by
  simp [commonSuffix_def]
/-- Commutativity of `commonPrefix`. -/
theorem commonPrefix_comm [DecidableEq V] (l₁ l₂ : List V) :
    commonPrefix l₁ l₂ = commonPrefix l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x _ ih =>
    cases l₂ with | nil => simp | cons y _ => by_cases h : x = y <;> simp [h, Ne.symm, ih]
/-- Commutativity of `commonSuffix`. -/
theorem commonSuffix_comm [DecidableEq V] (l₁ l₂ : List V) :
    commonSuffix l₁ l₂ = commonSuffix l₂ l₁ := by simp [commonSuffix_def, commonPrefix_comm]
/-- Injectivity of `f` lets `commonPrefix` commute with `List.map`. -/
theorem commonPrefix_map [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (l₁ l₂ : List V) :
    commonPrefix (l₁.map f) (l₂.map f) = (commonPrefix l₁ l₂).map f := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x _ ih =>
    cases l₂ with | nil => simp | cons y _ => by_cases h : x = y <;> simp [h, hf.ne, ih]
/-- Injectivity of `f` lets `commonSuffix` commute with `List.map`. -/
theorem commonSuffix_map [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (l₁ l₂ : List V) :
    commonSuffix (l₁.map f) (l₂.map f) = (commonSuffix l₁ l₂).map f := by
  simp [commonSuffix_def, ← List.map_reverse, commonPrefix_map hf]
/-- `commonPrefix l₁ l₂` is a prefix of `l₁`. -/
theorem commonPrefix_isPrefix_left [DecidableEq V] (l₁ l₂ : List V) :
    commonPrefix l₁ l₂ <+: l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x _ ih =>
    cases l₂ with | nil => simp | cons y _ => by_cases h : x = y <;> simp [h, ih]
/-- `commonPrefix l₁ l₂` is a prefix of `l₂`. -/
theorem commonPrefix_isPrefix_right [DecidableEq V] (l₁ l₂ : List V) :
    commonPrefix l₁ l₂ <+: l₂ := by rw [commonPrefix_comm]; exact commonPrefix_isPrefix_left l₂ l₁
/-- `commonSuffix l₁ l₂` is a suffix of `l₁`. -/
theorem commonSuffix_isSuffix_left [DecidableEq V] (l₁ l₂ : List V) :
    commonSuffix l₁ l₂ <:+ l₁ := by
  rw [commonSuffix_def, ← List.reverse_prefix]
  simpa using commonPrefix_isPrefix_left l₁.reverse l₂.reverse
/-- `commonSuffix l₁ l₂` is a suffix of `l₂`. -/
theorem commonSuffix_isSuffix_right [DecidableEq V] (l₁ l₂ : List V) :
    commonSuffix l₁ l₂ <:+ l₂ := by rw [commonSuffix_comm]; exact commonSuffix_isSuffix_left l₂ l₁
/-- If two lists share a head `b`, `commonPrefix l₁ l₂` is nonempty with head `b`. -/
theorem commonPrefix_ne_nil_of_head? [DecidableEq V] {l₁ l₂ : List V} {b : V}
    (h₁ : l₁.head? = some b) (h₂ : l₂.head? = some b) :
    commonPrefix l₁ l₂ ≠ [] ∧ (commonPrefix l₁ l₂).head? = some b := by
  rcases l₁ with _ | ⟨_, _⟩ <;> rcases l₂ with _ | ⟨_, _⟩
  · simp at h₁
  · simp at h₁
  · simp at h₂
  · simp only [List.head?_cons, Option.some.injEq] at h₁ h₂; subst h₁ h₂; simp
/-- If two lists share a last vertex `b`, `commonSuffix l₁ l₂` is nonempty with last vertex `b`.
-/
theorem commonSuffix_ne_nil_of_getLast? [DecidableEq V] {l₁ l₂ : List V} {b : V}
    (h₁ : l₁.getLast? = some b) (h₂ : l₂.getLast? = some b) :
    commonSuffix l₁ l₂ ≠ [] ∧ (commonSuffix l₁ l₂).getLast? = some b := by
  rw [← List.head?_reverse] at h₁ h₂
  obtain ⟨hne, hhead⟩ := commonPrefix_ne_nil_of_head? h₁ h₂
  exact ⟨by simpa [commonSuffix_def] using hne,
    by simpa [commonSuffix_def, List.getLast?_reverse] using hhead⟩
/-- Under shared-head tree consistency, a vertex lies in `commonPrefix l₁ l₂` iff it belongs
to both `l₁` and `l₂`. -/
theorem mem_commonPrefix_iff [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) {b : V} (hh₁ : l₁.head? = some b) (hh₂ : l₂.head? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) (x : V) :
    x ∈ commonPrefix l₁ l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by
  refine ⟨fun hx ↦ ⟨(commonPrefix_isPrefix_left l₁ l₂).subset hx,
    (commonPrefix_isPrefix_right l₁ l₂).subset hx⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  have hpre := eq_prefix_of_same_head hnd₁ hnd₂ hh₁ hh₂ hconn hx₁ hx₂
  obtain ⟨t₁, ht₁⟩ := prefixTo_isPrefix l₁ x; obtain ⟨t₂, ht₂⟩ := prefixTo_isPrefix l₂ x
  have hcp : commonPrefix l₁ l₂ = prefixTo l₁ x ++ commonPrefix t₁ t₂ := by
    conv_lhs => rw [← ht₁, ← ht₂, hpre, commonPrefix_append_self]
    rw [hpre]
  rw [hcp, List.mem_append]; exact Or.inl (mem_prefixTo_self hx₁)
/-- Under shared-last tree consistency, a vertex lies in `commonSuffix l₁ l₂` iff it belongs
to both `l₁` and `l₂`. -/
theorem mem_commonSuffix_iff [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) {b : V} (hl₁ : l₁.getLast? = some b) (hl₂ : l₂.getLast? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) (x : V) :
    x ∈ commonSuffix l₁ l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by
  have h := mem_commonPrefix_iff (List.nodup_reverse.2 hnd₁) (List.nodup_reverse.2 hnd₂)
    (by simpa [List.head?_reverse] using hl₁) (by simpa [List.head?_reverse] using hl₂)
    hconn.reverse_left.reverse_right x
  simpa [commonSuffix_def] using h
/-- Structural decomposition of two shared-head tree-consistent paths: remaining tails are
disjoint. -/
theorem disjoint_tails_of_commonPrefix [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) {b : V} (hh₁ : l₁.head? = some b) (hh₂ : l₂.head? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) :
    ∃ t₁ t₂ : List V, l₁ = commonPrefix l₁ l₂ ++ t₁ ∧ l₂ = commonPrefix l₁ l₂ ++ t₂ ∧
      List.Disjoint t₁ t₂ := by
  obtain ⟨t₁, ht₁⟩ := commonPrefix_isPrefix_left l₁ l₂
  obtain ⟨t₂, ht₂⟩ := commonPrefix_isPrefix_right l₁ l₂
  refine ⟨t₁, t₂, ht₁.symm, ht₂.symm, List.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_⟩
  have hcp : z ∈ commonPrefix l₁ l₂ := (mem_commonPrefix_iff hnd₁ hnd₂ hh₁ hh₂ hconn z).2
    ⟨ht₁ ▸ List.mem_append_right _ hz₁, ht₂ ▸ List.mem_append_right _ hz₂⟩
  have hnd_cp : (commonPrefix l₁ l₂ ++ t₁).Nodup := by rwa [ht₁]
  exact (List.nodup_append.1 hnd_cp).2.2 z hcp z hz₁ rfl
/-- Structural decomposition of two shared-last tree-consistent paths: initial segments are
disjoint. -/
theorem disjoint_inits_of_commonSuffix [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) {b : V} (hl₁ : l₁.getLast? = some b) (hl₂ : l₂.getLast? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) :
    ∃ i₁ i₂ : List V, l₁ = i₁ ++ commonSuffix l₁ l₂ ∧ l₂ = i₂ ++ commonSuffix l₁ l₂ ∧
      List.Disjoint i₁ i₂ := by
  obtain ⟨t₁, t₂, h1, h2, hdisj⟩ := disjoint_tails_of_commonPrefix
    (List.nodup_reverse.2 hnd₁) (List.nodup_reverse.2 hnd₂)
    (by simpa [List.head?_reverse] using hl₁) (by simpa [List.head?_reverse] using hl₂)
    hconn.reverse_left.reverse_right
  exact ⟨t₁.reverse, t₂.reverse,
    by simpa [commonSuffix_def, List.reverse_append] using congrArg List.reverse h1,
    by simpa [commonSuffix_def, List.reverse_append] using congrArg List.reverse h2,
    by simpa using hdisj⟩
/-- `prefixTo l₁ j = commonPrefix l₁ l₂` when `j` is the last vertex of `commonPrefix l₁ l₂`. -/
theorem prefixTo_getLast_commonPrefix [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    {b : V} (hh₁ : l₁.head? = some b) (hh₂ : l₂.head? = some b) :
    let hne : commonPrefix l₁ l₂ ≠ [] := (commonPrefix_ne_nil_of_head? hh₁ hh₂).1
    prefixTo l₁ ((commonPrefix l₁ l₂).getLast hne) = commonPrefix l₁ l₂ := by
  intro hne; obtain ⟨t₁, ht₁⟩ := commonPrefix_isPrefix_left l₁ l₂
  have hsplit : commonPrefix l₁ l₂ =
      (commonPrefix l₁ l₂).dropLast ++ [(commonPrefix l₁ l₂).getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hnot : (commonPrefix l₁ l₂).getLast hne ∉ (commonPrefix l₁ l₂).dropLast := by
    have hnd_cp : (commonPrefix l₁ l₂).Nodup :=
      hnd₁.sublist (commonPrefix_isPrefix_left l₁ l₂).sublist
    rw [hsplit, List.nodup_append] at hnd_cp; exact fun h ↦ hnd_cp.2.2 _ h _ List.mem_cons_self rfl
  conv_lhs => arg 1; rw [← ht₁, hsplit, List.append_assoc, List.singleton_append]
  rw [prefixTo_append_cons hnot, ← hsplit]
/-- `suffixFrom l₁ j = commonSuffix l₁ l₂` when `j` is the head of `commonSuffix l₁ l₂`. -/
theorem suffixFrom_head_commonSuffix [DecidableEq V] {l₁ l₂ : List V} (hnd₁ : l₁.Nodup)
    {b : V} (hl₁ : l₁.getLast? = some b) (hl₂ : l₂.getLast? = some b) :
    let hne : commonSuffix l₁ l₂ ≠ [] := (commonSuffix_ne_nil_of_getLast? hl₁ hl₂).1
    suffixFrom l₁ ((commonSuffix l₁ l₂).head hne) = commonSuffix l₁ l₂ := by
  intro hne
  have hh₁ : l₁.reverse.head? = some b := by simpa [List.head?_reverse] using hl₁
  have hh₂ : l₂.reverse.head? = some b := by simpa [List.head?_reverse] using hl₂
  have hne_pre := (commonPrefix_ne_nil_of_head? hh₁ hh₂).1
  have hhead : (commonSuffix l₁ l₂).head hne =
      (commonPrefix l₁.reverse l₂.reverse).getLast hne_pre := by
    simp [commonSuffix_def, List.head_reverse]
  have hpre := prefixTo_getLast_commonPrefix (List.nodup_reverse.2 hnd₁) hh₁ hh₂
  have hmem : (commonPrefix l₁.reverse l₂.reverse).getLast hne_pre ∈ l₁ := by
    rw [← List.mem_reverse]
    exact (commonPrefix_isPrefix_left l₁.reverse l₂.reverse).subset (List.getLast_mem hne_pre)
  rw [hhead]
  simpa [commonSuffix_def] using congrArg List.reverse ((suffixFrom_reverse hnd₁ hmem).trans hpre)
/-- A vertex `x ∈ l₁` belongs to `l₂` iff its prefix distance along `l₁` does not exceed the
length of `commonPrefix l₁ l₂` (under shared-head tree consistency and positive weights). -/
theorem le_prefixLen_commonPrefix_iff [DecidableEq V] (w : V → V → ℝ) {l₁ l₂ : List V}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hw₁ : ∀ e ∈ pathArcs l₁, 0 < w e.1 e.2)
    {b x : V} (hh₁ : l₁.head? = some b) (hh₂ : l₂.head? = some b)
    (hconn : PathsIntersectConnected l₁ l₂) (hx : x ∈ l₁) :
    prefixLen w l₁ x ≤ pathLength w (commonPrefix l₁ l₂) ↔ x ∈ l₂ := by
  have hne := (commonPrefix_ne_nil_of_head? hh₁ hh₂).1; set j := (commonPrefix l₁ l₂).getLast hne
  have hlen_j : prefixLen w l₁ j = pathLength w (commonPrefix l₁ l₂) := by
    rw [prefixLen_def, prefixTo_getLast_commonPrefix hnd₁ hh₁ hh₂]
  have hsplit := (List.dropLast_append_getLast hne).symm
  obtain ⟨t₁, ht₁⟩ := commonPrefix_isPrefix_left l₁ l₂
  refine ⟨fun hle ↦ by_contra fun hx₂ ↦ ?_, fun hx₂ ↦ ?_⟩
  · have hx_cp : x ∉ commonPrefix l₁ l₂ :=
      fun hm ↦ hx₂ ((commonPrefix_isPrefix_right _ _).subset hm)
    obtain ⟨m, s, hts⟩ := List.append_of_mem ((List.mem_append.1 (ht₁ ▸ hx)).resolve_left hx_cp)
    have hlt := prefixLen_lt_of_before hnd₁ hw₁ (p := (commonPrefix l₁ l₂).dropLast)
      (m := m) (s := s) (x := j) (y := x) (by
        conv_lhs => rw [← ht₁, hts]; arg 1; rw [hsplit]
        simp only [j, List.append_assoc, List.cons_append, List.nil_append])
    linarith
  · have hx_cp := (mem_commonPrefix_iff hnd₁ hnd₂ hh₁ hh₂ hconn x).2 ⟨hx, hx₂⟩
    rw [hsplit, List.mem_append, List.mem_singleton] at hx_cp
    rcases hx_cp with hx_drop | rfl
    · obtain ⟨p, m, hdrop⟩ := List.append_of_mem hx_drop
      exact (prefixLen_lt_of_before hnd₁ hw₁ (p := p) (m := m) (s := t₁) (x := x) (y := j) (by
        conv_lhs => rw [← ht₁]; arg 1; rw [hsplit, hdrop]
        simp only [j, List.append_assoc, List.cons_append, List.nil_append])).le.trans hlen_j.le
    · exact hlen_j.le
/-- When two shared-head tree-consistent nodup paths diverge at `x`,
`pathLength w (commonPrefix l₁ l₂)` equals `prefixLen w l₁ x`. -/
theorem prefixLen_diverge_eq_commonPrefix [DecidableEq V] (w : V → V → ℝ) {l₁ l₂ : List V}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) {b x y₁ y₂ : V} (hh₁ : l₁.head? = some b)
    (hh₂ : l₂.head? = some b) (hconn : PathsIntersectConnected l₁ l₂) {p₁ s₁ p₂ s₂ : List V}
    (hl₁ : l₁ = p₁ ++ x :: y₁ :: s₁) (hl₂ : l₂ = p₂ ++ x :: y₂ :: s₂) (hne : y₁ ≠ y₂) :
    pathLength w (commonPrefix l₁ l₂) = prefixLen w l₁ x := by
  have hpre := eq_prefix_of_same_head hnd₁ hnd₂ hh₁ hh₂ hconn
    (hl₁ ▸ (by simp : x ∈ p₁ ++ x :: y₁ :: s₁)) (hl₂ ▸ (by simp : x ∈ p₂ ++ x :: y₂ :: s₂))
  have hx₁ : x ∉ p₁ := fun hx ↦ (List.nodup_append.1 (hl₁ ▸ hnd₁)).2.2 x hx x List.mem_cons_self rfl
  have hx₂ : x ∉ p₂ := fun hx ↦ (List.nodup_append.1 (hl₂ ▸ hnd₂)).2.2 x hx x List.mem_cons_self rfl
  have hp1 : prefixTo l₁ x = p₁ ++ [x] := by rw [hl₁]; exact prefixTo_append_cons hx₁
  have hp2 : prefixTo l₂ x = p₂ ++ [x] := by rw [hl₂]; exact prefixTo_append_cons hx₂
  rw [prefixLen_def, hp1, show l₁ = (p₁ ++ [x]) ++ y₁ :: s₁ by rw [hl₁]; simp [List.append_assoc],
    show l₂ = (p₁ ++ [x]) ++ y₂ :: s₂ by
      rw [hl₂, show p₂ ++ x :: y₂ :: s₂ = (p₂ ++ [x]) ++ y₂ :: s₂ by simp [List.append_assoc],
        ← hp2, ← hpre, hp1],
    commonPrefix_append_self, commonPrefix_cons_cons,
    ite_eq_right_iff.2 (fun h ↦ (hne h).elim), List.append_nil]

end TreeConsistency

end Papers.arxiv_1804_04574
