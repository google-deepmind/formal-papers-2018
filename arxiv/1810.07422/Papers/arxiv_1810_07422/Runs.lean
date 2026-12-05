module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.OrderDual
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Runs, Direction Sequences, and Gluing for $k$-Rollercoasters

This module defines monotone slices, maximal runs, $k$-rollercoasters, and step-direction
characterizations (`dirs`, `AllConstRunsGe`) for sequences in any linear order `[LinearOrder α]`,
along with splitting and gluing lemmas used across Sections 3–5 of Gawrychowski, Manea, and
Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

## Main definitions

* `Papers.arxiv_1810_07422.IsConstSlice`, `IsConstRun`, `AllConstRunsGe`: maximal constant
  contiguous runs of a boolean direction list.
* `Papers.arxiv_1810_07422.IsIncSlice`, `IsDecSlice`, `IsMonotoneSlice`, `IsRun`, `IsIncRun`,
  `IsDecRun`: monotone slices and maximal runs of a sequence.
* `Papers.arxiv_1810_07422.IsKRollercoaster`: sequences whose every run has length at least `k`.
* `Papers.arxiv_1810_07422.EndsInc`, `EndsDec`, `StartsInc`, `StartsDec`, `AdjDistinct`, `dirs`.

## Main results

* `Papers.arxiv_1810_07422.isKRollercoaster_iff_allConstRunsGe`: characterization of
  $k$-rollercoasters via maximal constant runs of `dirs l`.
* `Papers.arxiv_1810_07422.take_isKRollercoaster_of_isIncRun`,
  `Papers.arxiv_1810_07422.drop_isKRollercoaster_of_isIncRun`: splitting a $k$-rollercoaster
  at run endpoints.
* `Papers.arxiv_1810_07422.glue_shared_endsDec_startsInc`,
  `Papers.arxiv_1810_07422.glue_disjoint_endsDec_startsInc`, and order-dual companions:
  gluing $k$-rollercoasters across alternating run boundaries.
-/

public section

namespace Papers.arxiv_1810_07422

section ConstRuns

/-- A contiguous slice `bs[p..q]` of booleans is constant. -/
def IsConstSlice (bs : List Bool) (p q : ℕ) : Prop :=
  ∃ (_ : p ≤ q) (_ : q < bs.length), ∀ (t : ℕ) (ht : t < bs.length),
    p ≤ t → t ≤ q → bs[t]'ht = bs[p]'(by omega)

/-- A maximal constant contiguous slice of `bs`. -/
def IsConstRun (bs : List Bool) (p q : ℕ) : Prop :=
  IsConstSlice bs p q ∧
    ∀ p' q', p' ≤ p → q ≤ q' → IsConstSlice bs p' q' → p' = p ∧ q' = q

/-- Every maximal constant run of `bs` has length at least `m`. -/
def AllConstRunsGe (m : ℕ) (bs : List Bool) : Prop :=
  ∀ p q, IsConstRun bs p q → m ≤ q - p + 1

private theorem list_getElem_congr {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

theorem isConstRun_iff {bs : List Bool} {p q : ℕ} :
    IsConstRun bs p q ↔
      ∃ (hpq : p ≤ q) (hq : q < bs.length),
        (∀ (t : ℕ) (ht : t < bs.length), p ≤ t → t ≤ q → bs[t]'ht = bs[p]'(by omega)) ∧
        (∀ hp : 0 < p, bs[p - 1]'(by omega) ≠ bs[p]'(by omega)) ∧
        (∀ hq1 : q + 1 < bs.length, bs[q + 1]'hq1 ≠ bs[p]'(by omega)) := by
  constructor
  · rintro ⟨⟨hpq, hq, hconst⟩, hmax⟩
    refine ⟨hpq, hq, hconst, ?_, ?_⟩
    · intro hp heq
      have hslice : IsConstSlice bs (p - 1) q := by
        refine ⟨by omega, hq, fun t ht hpt htq => ?_⟩
        by_cases h1 : t = p - 1
        · exact list_getElem_congr ht _ h1
        · exact (hconst t ht (by omega) htq).trans heq.symm
      have := (hmax (p - 1) q (by omega) le_rfl hslice).1
      omega
    · intro hq1 heq
      have hslice : IsConstSlice bs p (q + 1) := by
        refine ⟨by omega, hq1, fun t ht hpt htq => ?_⟩
        by_cases h1 : t = q + 1
        · exact (list_getElem_congr ht hq1 h1).trans heq
        · exact hconst t ht hpt (by omega)
      have := (hmax p (q + 1) le_rfl (by omega) hslice).2
      omega
  · rintro ⟨hpq, hq, hconst, hleft, hright⟩
    refine ⟨⟨hpq, hq, hconst⟩, fun p' q' hp' hq' ⟨_, hq'l, hconst'⟩ => ?_⟩
    have hp_eq : bs[p]'(by omega) = bs[p']'(by omega) := hconst' p (by omega) hp' (by omega)
    constructor
    · by_contra hne
      have hp0 : 0 < p := by omega
      have h1 := hconst' (p - 1) (by omega) (by omega) (by omega)
      exact hleft hp0 (h1.trans hp_eq.symm)
    · by_contra hne
      have hq1 : q + 1 < bs.length := by omega
      have h1 := hconst' (q + 1) hq1 (by omega) (by omega)
      exact hright hq1 (h1.trans hp_eq.symm)

/-- Concatenation across a boundary with opposite boolean values preserves `AllConstRunsGe` in
both directions. -/
theorem allConstRunsGe_append_iff_of_ne {m : ℕ} {bs₁ bs₂ : List Bool}
    (h1 : 0 < bs₁.length) (h2 : 0 < bs₂.length)
    (hne : bs₁[bs₁.length - 1]'(by omega) ≠ bs₂[0]'h2) :
    AllConstRunsGe m (bs₁ ++ bs₂) ↔ AllConstRunsGe m bs₁ ∧ AllConstRunsGe m bs₂ := by
  set n₁ := bs₁.length
  have hlen : (bs₁ ++ bs₂).length = n₁ + bs₂.length := List.length_append
  have hL : ∀ (i : ℕ) (hi : i < n₁), (bs₁ ++ bs₂)[i]'(by omega) = bs₁[i]'hi := fun i hi =>
    List.getElem_append_left hi
  have hR : ∀ (i : ℕ) (hi1 : n₁ ≤ i) (hi2 : i < n₁ + bs₂.length),
      (bs₁ ++ bs₂)[i]'(by omega) = bs₂[i - n₁]'(by omega) := by
    intro i hi1 hi2
    exact List.getElem_append_right hi1
  have hbd : (bs₁ ++ bs₂)[n₁ - 1]'(by omega) ≠ (bs₁ ++ bs₂)[n₁]'(by omega) := by
    rw [hL (n₁ - 1) (by omega), hR n₁ le_rfl (by omega)]
    simpa [Nat.sub_self] using hne
  constructor
  · intro hall
    constructor
    · intro p q hrun
      obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hrun
      have hrun' : IsConstRun (bs₁ ++ bs₂) p q := by
        rw [isConstRun_iff]
        refine ⟨hpq, by omega, ?_, ?_, ?_⟩
        · intro t ht hpt htq
          rw [hL t (by omega), hL p (by omega)]
          exact hconst t (by omega) hpt htq
        · intro hp0
          rw [hL (p - 1) (by omega), hL p (by omega)]
          exact hleft hp0
        · intro hq1
          by_cases hqn : q + 1 < n₁
          · rw [hL (q + 1) hqn, hL p (by omega)]
            exact hright hqn
          · have hqeq : q + 1 = n₁ := by omega
            have h1' : (bs₁ ++ bs₂)[q + 1]'hq1 = (bs₁ ++ bs₂)[n₁]'(by omega) :=
              list_getElem_congr hq1 _ hqeq
            have h2' : (bs₁ ++ bs₂)[p]'(by omega) = (bs₁ ++ bs₂)[n₁ - 1]'(by omega) := by
              rw [hL p (by omega), hL (n₁ - 1) (by omega)]
              exact (hconst (n₁ - 1) (by omega) (by omega) (by omega)).symm
            rw [h1', h2']
            exact hbd.symm
      exact hall p q hrun'
    · intro p q hrun
      obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hrun
      have hrun' : IsConstRun (bs₁ ++ bs₂) (n₁ + p) (n₁ + q) := by
        rw [isConstRun_iff]
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · intro t ht hpt htq
          rw [hR t (by omega) (by omega), hR (n₁ + p) (by omega) (by omega)]
          have hsub : n₁ + p - n₁ = p := Nat.add_sub_cancel_left n₁ p
          rw [list_getElem_congr (by omega) (by omega) hsub]
          exact hconst (t - n₁) (by omega) (by omega) (by omega)
        · intro hp0
          by_cases hpz : p = 0
          · subst hpz
            have h1' : (bs₁ ++ bs₂)[n₁ + 0 - 1]'(by omega) = (bs₁ ++ bs₂)[n₁ - 1]'(by omega) :=
              list_getElem_congr _ _ (by omega)
            have h2' : (bs₁ ++ bs₂)[n₁ + 0]'(by omega) = (bs₁ ++ bs₂)[n₁]'(by omega) :=
              list_getElem_congr _ _ (by omega)
            rw [h1', h2']
            exact hbd
          · rw [hR (n₁ + p - 1) (by omega) (by omega), hR (n₁ + p) (by omega) (by omega)]
            rw [list_getElem_congr (by omega) (by omega) (show n₁ + p - 1 - n₁ = p - 1 by omega),
              list_getElem_congr (by omega) (by omega) (Nat.add_sub_cancel_left n₁ p)]
            exact hleft (by omega)
        · intro hq1
          rw [hR (n₁ + q + 1) (by omega) (by omega), hR (n₁ + p) (by omega) (by omega)]
          rw [list_getElem_congr (by omega) (by omega) (show n₁ + q + 1 - n₁ = q + 1 by omega),
            list_getElem_congr (by omega) (by omega) (Nat.add_sub_cancel_left n₁ p)]
          exact hright (by omega)
      have := hall (n₁ + p) (n₁ + q) hrun'
      omega
  · rintro ⟨hall₁, hall₂⟩ p q hrun
    obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hrun
    have hsplit : q < n₁ ∨ n₁ ≤ p := by
      by_contra hnot
      have h1' := hconst (n₁ - 1) (by omega) (by omega) (by omega)
      have h2' := hconst n₁ (by omega) (by omega) (by omega)
      exact hbd (h1'.trans h2'.symm)
    rcases hsplit with hlt | hge
    · have hrun₁ : IsConstRun bs₁ p q := by
        rw [isConstRun_iff]
        refine ⟨hpq, hlt, ?_, ?_, ?_⟩
        · intro t ht hpt htq
          have := hconst t (by omega) hpt htq
          rwa [hL t ht, hL p (by omega)] at this
        · intro hp0
          have := hleft hp0
          rwa [hL (p - 1) (by omega), hL p (by omega)] at this
        · intro hq1
          have := hright (by omega)
          rwa [hL (q + 1) hq1, hL p (by omega)] at this
      exact hall₁ p q hrun₁
    · have hrun₂ : IsConstRun bs₂ (p - n₁) (q - n₁) := by
        rw [isConstRun_iff]
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · intro t ht hpt htq
          have h1' := hconst (n₁ + t) (by omega) (by omega) (by omega)
          rw [hR (n₁ + t) (by omega) (by omega), hR p hge (by omega)] at h1'
          rwa [list_getElem_congr (by omega) ht (Nat.add_sub_cancel_left n₁ t)] at h1'
        · intro hp0
          have h1' := hleft (by omega)
          rw [hR (p - 1) (by omega) (by omega), hR p hge (by omega)] at h1'
          rwa [list_getElem_congr (by omega) (by omega) (show p - 1 - n₁ = p - n₁ - 1 by omega)]
            at h1'
        · intro hq1
          have h1' := hright (by omega)
          rw [hR (q + 1) (by omega) (by omega), hR p hge (by omega)] at h1'
          rwa [list_getElem_congr (by omega) hq1 (show q + 1 - n₁ = q - n₁ + 1 by omega)] at h1'
      have := hall₂ (p - n₁) (q - n₁) hrun₂
      omega

/-- Prepending a copy of the first element preserves `AllConstRunsGe`. -/
theorem allConstRunsGe_cons_same {m : ℕ} {x : Bool} {bs : List Bool}
    (hbs : 0 < bs.length) (hhead : bs[0]'hbs = x) (hall : AllConstRunsGe m bs) :
    AllConstRunsGe m (x :: bs) := by
  have hcons : ∀ (k : ℕ) (hk0 : 0 < k) (hkl : k < (x :: bs).length),
      (x :: bs)[k]'hkl = bs[k - 1]'(by simp at hkl; omega) := by
    intro k hk0 hkl
    cases k with
    | zero => omega
    | succ k' => exact List.getElem_cons_succ ..
  intro p q hrun
  obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hrun
  simp only [List.length_cons] at hq
  by_cases hp0 : p = 0
  · subst hp0
    have hq_pos : 0 < q := by
      by_contra hq0
      have hqeq : q = 0 := by omega
      subst hqeq
      have hne := hright (by simp; omega)
      simp only [Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero, hhead] at hne
      exact hne rfl
    have hrun' : IsConstRun bs 0 (q - 1) := by
      rw [isConstRun_iff]
      refine ⟨by omega, by omega, ?_, fun h0 => by omega, ?_⟩
      · intro t ht _ htq
        have h1 := hconst (t + 1) (by simp; omega) (by omega) (by omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [h1, hhead]
      · intro hq1
        have h1 := hright (by simp; omega)
        rw [hcons (q + 1) (by omega) (by simp; omega), List.getElem_cons_zero] at h1
        rw [list_getElem_congr (by omega) hq1 (show q + 1 - 1 = q - 1 + 1 by omega)] at h1
        rwa [hhead]
    have := hall 0 (q - 1) hrun'
    omega
  · have hrun' : IsConstRun bs (p - 1) (q - 1) := by
      rw [isConstRun_iff]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro t ht hpt htq
        have h1 := hconst (t + 1) (by simp; omega) (by omega) (by omega)
        rw [List.getElem_cons_succ, hcons p (by omega) (by simp; omega)] at h1
        exact h1
      · intro hp1
        have h1 := hleft (by omega)
        rw [hcons (p - 1) (by omega) (by simp; omega), hcons p (by omega) (by simp; omega)] at h1
        exact h1
      · intro hq1
        have h1 := hright (by simp; omega)
        rw [hcons (q + 1) (by omega) (by simp; omega), hcons p (by omega) (by simp; omega)] at h1
        rwa [list_getElem_congr (by omega) hq1 (show q + 1 - 1 = q - 1 + 1 by omega)] at h1
    have := hall (p - 1) (q - 1) hrun'
    omega

/-- Appending a copy of the last element preserves `AllConstRunsGe`. -/
theorem allConstRunsGe_append_same {m : ℕ} {x : Bool} {bs : List Bool}
    (hbs : 0 < bs.length) (hlast : bs[bs.length - 1]'(by omega) = x) (hall : AllConstRunsGe m bs) :
    AllConstRunsGe m (bs ++ [x]) := by
  intro p q hrun
  obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hrun
  simp only [List.length_append, List.length_singleton] at hq
  by_cases hql : q = bs.length
  · subst hql
    have hp_lt : p < bs.length := by
      by_contra hge
      have hpeq : p = bs.length := by omega
      subst hpeq
      have hne := hleft hbs
      rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl] at hne
      simp only [Nat.sub_self, List.getElem_singleton, hlast] at hne
      exact hne rfl
    have hrun' : IsConstRun bs p (bs.length - 1) := by
      rw [isConstRun_iff]
      refine ⟨by omega, by omega, ?_, ?_, fun h => by omega⟩
      · intro t ht hpt htq
        have h1 := hconst t (by simp; omega) hpt (by omega)
        rwa [List.getElem_append_left ht, List.getElem_append_left hp_lt] at h1
      · intro hp0
        have h1 := hleft hp0
        rwa [List.getElem_append_left (by omega), List.getElem_append_left hp_lt] at h1
    have := hall p (bs.length - 1) hrun'
    omega
  · have hrun' : IsConstRun bs p q := by
      rw [isConstRun_iff]
      refine ⟨hpq, by omega, ?_, ?_, ?_⟩
      · intro t ht hpt htq
        have h1 := hconst t (by simp; omega) hpt htq
        rwa [List.getElem_append_left ht, List.getElem_append_left (by omega)] at h1
      · intro hp0
        have h1 := hleft hp0
        rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h1
      · intro hq1
        have h1 := hright (by simp; omega)
        rwa [List.getElem_append_left hq1, List.getElem_append_left (by omega)] at h1
    exact hall p q hrun'

/-- Every index `t` of `bs` belongs to a maximal constant run of `bs`. -/
theorem exists_isConstRun_containing {bs : List Bool} {t : ℕ} (ht : t < bs.length) :
    ∃ p q, p ≤ t ∧ t ≤ q ∧ IsConstRun bs p q := by
  classical
  let SL := (Finset.range (t + 1)).filter fun p => IsConstSlice bs p t
  have hSL : SL.Nonempty := by
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self t),
      le_rfl, ht, fun u hu h1 h2 => list_getElem_congr hu ht (by omega)⟩⟩
  let p := SL.min' hSL
  have hp_mem := Finset.min'_mem SL hSL
  have hpt : p ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1)
  have hcs_pt : IsConstSlice bs p t := (Finset.mem_filter.mp hp_mem).2
  let SR := (Finset.range bs.length).filter fun q => IsConstSlice bs p q
  have hSR : SR.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hcs_pt⟩⟩
  let q := SR.max' hSR
  have hq_mem := Finset.max'_mem SR hSR
  have htq : t ≤ q :=
    Finset.le_max' SR t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hcs_pt⟩)
  obtain ⟨hpq, hql, hconst⟩ := (Finset.mem_filter.mp hq_mem).2
  refine ⟨p, q, hpt, htq, isConstRun_iff.mpr ⟨hpq, hql, hconst, ?_, ?_⟩⟩
  · intro hp0 heq
    have hmem' : p - 1 ∈ SL := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, ht, fun u hu hpu hut => ?_⟩
      by_cases h1 : u = p - 1
      · exact list_getElem_congr hu _ h1
      · exact (hconst u hu (by omega) (by omega)).trans heq.symm
    have := Finset.min'_le SL (p - 1) hmem'
    omega
  · intro hq1 heq
    have hmem' : q + 1 ∈ SR := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq1,
        by omega, hq1, fun u hu hpu huq => ?_⟩
      by_cases h1 : u = q + 1
      · exact (list_getElem_congr hu hq1 h1).trans heq
      · exact hconst u hu hpu (by omega)
    have := Finset.le_max' SR (q + 1) hmem'
    omega

theorem IsConstSlice.le {bs : List Bool} {p q : ℕ} (h : IsConstSlice bs p q) : p ≤ q := h.1

theorem IsConstSlice.lt_length {bs : List Bool} {p q : ℕ} (h : IsConstSlice bs p q) :
    q < bs.length := h.2.1

theorem IsConstSlice.getElem_eq {bs : List Bool} {p q : ℕ} (h : IsConstSlice bs p q)
    {t : ℕ} (ht : t < bs.length) (hp : p ≤ t) (hq : t ≤ q) :
    bs[t]'ht = bs[p]'(by have := h.1; have := h.2.1; omega) :=
  h.2.2 t ht hp hq

theorem IsConstRun.isConstSlice {bs : List Bool} {p q : ℕ} (h : IsConstRun bs p q) :
    IsConstSlice bs p q := h.1

end ConstRuns

section Runs

/-- Adjacent elements of `l` are distinct. -/
def AdjDistinct {α : Type*} (l : List α) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < l.length), l[i]'(by omega) ≠ l[i + 1]'hi

theorem AdjDistinct.of_nodup {α : Type*} {l : List α} (h : l.Nodup) : AdjDistinct l := by
  intro i hi heq
  have hinj := List.nodup_iff_injective_getElem.mp h
  have : (⟨i, by omega⟩ : Fin l.length) = ⟨i + 1, hi⟩ := hinj heq
  have := Fin.mk.inj this
  omega

variable {α : Type*} [LinearOrder α]

/-- A contiguous slice `l[a..b]` (inclusive, 0-indexed) is strictly increasing. -/
def IsIncSlice (l : List α) (a b : ℕ) : Prop :=
  ∃ (_ : a ≤ b) (_ : b < l.length),
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      a ≤ i → i < j → j ≤ b → l[i]'hi < l[j]'hj

/-- A contiguous slice `l[a..b]` (inclusive, 0-indexed) is strictly decreasing. -/
def IsDecSlice (l : List α) (a b : ℕ) : Prop :=
  ∃ (_ : a ≤ b) (_ : b < l.length),
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      a ≤ i → i < j → j ≤ b → l[j]'hj < l[i]'hi

/-- A contiguous slice `l[a..b]` is monotone (strictly increasing or strictly decreasing). -/
def IsMonotoneSlice (l : List α) (a b : ℕ) : Prop :=
  IsIncSlice l a b ∨ IsDecSlice l a b

/-- A run in `l` is an inclusion-maximal contiguous monotone slice `l[a..b]`. -/
def IsRun (l : List α) (a b : ℕ) : Prop :=
  IsMonotoneSlice l a b ∧
    ∀ a' b', a' ≤ a → b ≤ b' → IsMonotoneSlice l a' b' → a' = a ∧ b' = b

/-- An increasing run in `l`. -/
def IsIncRun (l : List α) (a b : ℕ) : Prop :=
  IsRun l a b ∧ IsIncSlice l a b

/-- A decreasing run in `l`. -/
def IsDecRun (l : List α) (a b : ℕ) : Prop :=
  IsRun l a b ∧ IsDecSlice l a b

/-- A sequence `l` is a `k`-rollercoaster if every run of `l` has length at least `k`. -/
def IsKRollercoaster (k : ℕ) (l : List α) : Prop :=
  ∀ a b, IsRun l a b → k ≤ b - a + 1

/-- `l` has length at least 2 and its last step is strictly increasing. -/
def EndsInc (l : List α) : Prop :=
  ∃ h : 2 ≤ l.length, l[l.length - 2]'(by omega) < l[l.length - 1]'(by omega)

/-- `l` has length at least 2 and its last step is strictly decreasing. -/
def EndsDec (l : List α) : Prop :=
  ∃ h : 2 ≤ l.length, l[l.length - 1]'(by omega) < l[l.length - 2]'(by omega)

/-- `l` has length at least 2 and its first step is strictly increasing. -/
def StartsInc (l : List α) : Prop :=
  ∃ h : 2 ≤ l.length, l[0]'(by omega) < l[1]'(by omega)

/-- `l` has length at least 2 and its first step is strictly decreasing. -/
def StartsDec (l : List α) : Prop :=
  ∃ h : 2 ≤ l.length, l[1]'(by omega) < l[0]'(by omega)

/-- Direction list of `l`: entry `t` (`t + 1 < l.length`) is `true` iff `l[t] < l[t + 1]`. -/
def dirs (l : List α) : List Bool :=
  List.ofFn fun t : Fin (l.length - 1) =>
    decide (l[t.val]'(by omega) < l[t.val + 1]'(by omega))

@[simp] theorem length_dirs (l : List α) : (dirs l).length = l.length - 1 := by
  simp [dirs]

theorem getElem_dirs (l : List α) (t : ℕ) (ht : t < (dirs l).length) :
    (dirs l)[t]'ht = decide (l[t]'(by simp at ht; omega) < l[t + 1]'(by simp at ht; omega)) := by
  simp [dirs]

theorem isIncSlice_iff_adj {l : List α} {a b : ℕ} :
    IsIncSlice l a b ↔
      ∃ (_ : a ≤ b) (_ : b < l.length),
        ∀ (t : ℕ) (ht : t + 1 < l.length), a ≤ t → t < b → l[t]'(by omega) < l[t + 1]'ht := by
  constructor
  · rintro ⟨hab, hb, h⟩
    exact ⟨hab, hb, fun t ht hat htb => h t (t + 1) (by omega) ht hat (by omega) (by omega)⟩
  · rintro ⟨hab, hb, h⟩
    refine ⟨hab, hb, fun i j hi hj hai hij hjb => ?_⟩
    have hstep : ∀ d, i + d ≤ b → 0 < d →
        ∀ (hid : i + d < l.length), l[i]'hi < l[i + d]'hid := by
      intro d
      induction d with
      | zero => intro _ hd; omega
      | succ d ih =>
        intro hle _ hid
        by_cases hd0 : d = 0
        · subst hd0; exact h i hid hai (by omega)
        · exact lt_trans (ih (by omega) (by omega) (by omega))
            (h (i + d) (by omega) (by omega) (by omega))
    simpa [Nat.add_sub_of_le hij.le] using hstep (j - i) (by omega) (by omega) (by omega)

theorem isDecSlice_iff_adj {l : List α} {a b : ℕ} :
    IsDecSlice l a b ↔
      ∃ (_ : a ≤ b) (_ : b < l.length),
        ∀ (t : ℕ) (ht : t + 1 < l.length), a ≤ t → t < b → l[t + 1]'ht < l[t]'(by omega) := by
  constructor
  · rintro ⟨hab, hb, h⟩
    exact ⟨hab, hb, fun t ht hat htb => h t (t + 1) (by omega) ht hat (by omega) (by omega)⟩
  · rintro ⟨hab, hb, h⟩
    refine ⟨hab, hb, fun i j hi hj hai hij hjb => ?_⟩
    have hstep : ∀ d, i + d ≤ b → 0 < d →
        ∀ (hid : i + d < l.length), l[i + d]'hid < l[i]'hi := by
      intro d
      induction d with
      | zero => intro _ hd; omega
      | succ d ih =>
        intro hle _ hid
        by_cases hd0 : d = 0
        · subst hd0; exact h i hid hai (by omega)
        · exact lt_trans (h (i + d) (by omega) (by omega) (by omega))
            (ih (by omega) (by omega) (by omega))
    simpa [Nat.add_sub_of_le hij.le] using hstep (j - i) (by omega) (by omega) (by omega)

theorem isIncSlice_pair {l : List α} {a : ℕ} (ha : a + 1 < l.length)
    (hlt : l[a]'(by omega) < l[a + 1]'ha) : IsIncSlice l a (a + 1) := by
  rw [isIncSlice_iff_adj]
  refine ⟨by omega, ha, fun t ht hat htb => ?_⟩
  have hteq : t = a := by omega
  subst hteq
  exact hlt

theorem isDecSlice_pair {l : List α} {a : ℕ} (ha : a + 1 < l.length)
    (hgt : l[a + 1]'ha < l[a]'(by omega)) : IsDecSlice l a (a + 1) := by
  rw [isDecSlice_iff_adj]
  refine ⟨by omega, ha, fun t ht hat htb => ?_⟩
  have hteq : t = a := by omega
  subst hteq
  exact hgt

theorem IsRun.lt_of_two_le {l : List α} (hadj : AdjDistinct l) (hlen : 2 ≤ l.length)
    {a b : ℕ} (hrun : IsRun l a b) : a < b := by
  have hab : a ≤ b := by rcases hrun.1 with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  have hb : b < l.length := by rcases hrun.1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  by_contra hnot
  have hEq : a = b := by omega
  subst hEq
  by_cases ha1 : a + 1 < l.length
  · rcases lt_or_gt_of_ne (hadj a ha1) with hlt | hgt
    · have := (hrun.2 a (a + 1) le_rfl (by omega) (.inl (isIncSlice_pair ha1 hlt))).2; omega
    · have := (hrun.2 a (a + 1) le_rfl (by omega) (.inr (isDecSlice_pair ha1 hgt))).2; omega
  · have ha0 : 0 < a := by omega
    have hlt_len : (a - 1) + 1 < l.length := by omega
    rcases lt_or_gt_of_ne (hadj (a - 1) hlt_len) with hlt | hgt
    · have hpair := isIncSlice_pair hlt_len hlt
      rw [Nat.sub_add_cancel ha0] at hpair
      have := (hrun.2 (a - 1) a (by omega) le_rfl (.inl hpair)).1; omega
    · have hpair := isDecSlice_pair hlt_len hgt
      rw [Nat.sub_add_cancel ha0] at hpair
      have := (hrun.2 (a - 1) a (by omega) le_rfl (.inr hpair)).1; omega

/-- For sequences with distinct adjacent elements and length `≥ 2`, a run `[a, b]` corresponds
bijectively to a maximal constant run `[a, b - 1]` of `dirs l`. -/
theorem isRun_iff_isConstRun_dirs {l : List α} (hadj : AdjDistinct l) (hlen : 2 ≤ l.length)
    {a b : ℕ} :
    IsRun l a b ↔ a < b ∧ IsConstRun (dirs l) a (b - 1) := by
  have hmono_iff : ∀ a' b', a' < b' →
      (IsMonotoneSlice l a' b' ↔ IsConstSlice (dirs l) a' (b' - 1)) := by
    intro a' b' hab'
    constructor
    · rintro (hinc | hdec)
      · obtain ⟨_, hb', h⟩ := isIncSlice_iff_adj.mp hinc
        refine ⟨by omega, by simp; omega, fun t ht hat htb => ?_⟩
        rw [getElem_dirs, getElem_dirs]
        have h1 := h t (by simp at ht; omega) hat (by omega)
        have h2 := h a' (by omega) le_rfl hab'
        simp [h1, h2]
      · obtain ⟨_, hb', h⟩ := isDecSlice_iff_adj.mp hdec
        refine ⟨by omega, by simp; omega, fun t ht hat htb => ?_⟩
        rw [getElem_dirs, getElem_dirs]
        have h1 := h t (by simp at ht; omega) hat (by omega)
        have h2 := h a' (by omega) le_rfl hab'
        simp [not_lt.mpr h1.le, not_lt.mpr h2.le]
    · rintro ⟨_, hb', hconst⟩
      simp only [length_dirs] at hb'
      by_cases hval : (dirs l)[a']'(by simp; omega) = true
      · left
        rw [isIncSlice_iff_adj]
        refine ⟨hab'.le, by omega, fun t ht hat htb => ?_⟩
        have h1 := (hconst t (by simp; omega) hat (by omega)).trans hval
        rw [getElem_dirs, decide_eq_true_eq] at h1
        exact h1
      · right
        rw [isDecSlice_iff_adj]
        refine ⟨hab'.le, by omega, fun t ht hat htb => ?_⟩
        have h1 := hconst t (by simp; omega) hat (by omega)
        have hfalse : (dirs l)[t]'(by simp; omega) = false := by
          cases h : (dirs l)[a']'(by simp; omega) with
          | true => exact absurd h hval
          | false => exact h1.trans h
        rw [getElem_dirs, decide_eq_false_iff_not] at hfalse
        exact lt_of_le_of_ne (not_lt.mp hfalse) (hadj t ht).symm
  constructor
  · intro hrun
    have hab : a < b := hrun.lt_of_two_le hadj hlen
    refine ⟨hab, (hmono_iff a b hab).mp hrun.1, fun p' q' hp' hq' hcs => ?_⟩
    have hpq' : p' ≤ q' := hcs.1
    have hm' : IsMonotoneSlice l p' (q' + 1) :=
      (hmono_iff p' (q' + 1) (by omega)).mpr (by simpa using hcs)
    have := hrun.2 p' (q' + 1) hp' (by omega) hm'
    omega
  · rintro ⟨hab, hcs, hmax⟩
    refine ⟨(hmono_iff a b hab).mpr hcs, fun a' b' ha' hb' hm' => ?_⟩
    have hcs' := (hmono_iff a' b' (by omega)).mp hm'
    have := hmax a' (b' - 1) ha' (by omega) hcs'
    omega

/-- Key characterization: for `AdjDistinct l` and `2 ≤ l.length`, `l` is a `k`-rollercoaster iff
every maximal constant run of `dirs l` has length at least `k - 1`. -/
theorem isKRollercoaster_iff_allConstRunsGe {k : ℕ} {l : List α} (hadj : AdjDistinct l)
    (hlen : 2 ≤ l.length) :
    IsKRollercoaster k l ↔ AllConstRunsGe (k - 1) (dirs l) := by
  constructor
  · intro hrc p q hcr
    have hqp : p ≤ q := hcr.1.1
    have hrun : IsRun l p (q + 1) :=
      (isRun_iff_isConstRun_dirs hadj hlen).mpr ⟨by omega, by simpa using hcr⟩
    have := hrc p (q + 1) hrun
    omega
  · intro hall a b hrun
    obtain ⟨hab, hcr⟩ := (isRun_iff_isConstRun_dirs hadj hlen).mp hrun
    have := hall a (b - 1) hcr
    omega

theorem isKRollercoaster_nil (k : ℕ) : IsKRollercoaster k ([] : List α) := by
  intro a b hrun
  rcases hrun.1 with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> simp at hb

theorem isKRollercoaster_of_strictInc {k : ℕ} {l : List α} (hinc : l.Pairwise (· < ·))
    (hlen : k ≤ l.length) : IsKRollercoaster k l := by
  intro a b hrun
  have hb : b < l.length := by rcases hrun.1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hfull : IsIncSlice l 0 (l.length - 1) :=
    ⟨Nat.zero_le _, by omega, fun i j hi hj _ hij _ =>
      List.pairwise_iff_getElem.mp hinc i j hi hj hij⟩
  have heq := hrun.2 0 (l.length - 1) (Nat.zero_le a) (by omega) (.inl hfull)
  omega

theorem isKRollercoaster_of_strictDec {k : ℕ} {l : List α} (hdec : l.Pairwise (· > ·))
    (hlen : k ≤ l.length) : IsKRollercoaster k l := by
  intro a b hrun
  have hb : b < l.length := by rcases hrun.1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hfull : IsDecSlice l 0 (l.length - 1) :=
    ⟨Nat.zero_le _, by omega, fun i j hi hj _ hij _ =>
      List.pairwise_iff_getElem.mp hdec i j hi hj hij⟩
  have heq := hrun.2 0 (l.length - 1) (Nat.zero_le a) (by omega) (.inr hfull)
  omega

theorem IsKRollercoaster.length_ge_of_ne_nil {k : ℕ} {l : List α} (hadj : AdjDistinct l)
    (hrc : IsKRollercoaster k l) (hne : l ≠ []) : k ≤ l.length := by
  have hlpos : 0 < l.length := List.length_pos_of_ne_nil hne
  by_cases hl1 : l.length = 1
  · have hrun : IsRun l 0 0 := by
      refine ⟨.inl ⟨le_rfl, hlpos, fun _ _ _ _ _ hij _ => by omega⟩, fun a' b' _ _ hm => ?_⟩
      rcases hm with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> omega
    have := hrc 0 0 hrun
    omega
  · have hlen : 2 ≤ l.length := by omega
    obtain ⟨p, q, _, _, hcr⟩ :=
      exists_isConstRun_containing (bs := dirs l) (t := 0) (by simp; omega)
    have hqp : p ≤ q := hcr.1.1
    have hrun : IsRun l p (q + 1) :=
      (isRun_iff_isConstRun_dirs hadj hlen).mpr ⟨by omega, by simpa using hcr⟩
    have h1 := hrc p (q + 1) hrun
    have h2 : q < (dirs l).length := hcr.1.2.1
    simp only [length_dirs] at h2
    omega

theorem IsKRollercoaster.endsInc_or_endsDec {k : ℕ} {l : List α} (hk : 2 ≤ k)
    (hadj : AdjDistinct l) (hrc : IsKRollercoaster k l) (hne : l ≠ []) :
    EndsInc l ∨ EndsDec l := by
  have hlen : 2 ≤ l.length := le_trans hk (hrc.length_ge_of_ne_nil hadj hne)
  have hne' : l[l.length - 2]'(by omega) ≠ l[l.length - 1]'(by omega) := by
    convert hadj (l.length - 2) (by omega) using 2; omega
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact .inl ⟨hlen, hlt⟩
  · exact .inr ⟨hlen, hgt⟩

theorem EndsInc.not_endsDec {l : List α} (h : EndsInc l) : ¬ EndsDec l := by
  rintro ⟨_, hdec⟩
  obtain ⟨_, hinc⟩ := h
  exact lt_asymm hinc hdec

theorem dirs_append_tail {A B : List α} (hA : 0 < A.length) (hB : 0 < B.length)
    (hjoin : A[A.length - 1]'(by omega) = B[0]'hB) :
    dirs (A ++ B.tail) = dirs A ++ dirs B := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hda : (dirs A).length = A.length - 1 := length_dirs A
    have hlenC : (A ++ B.tail).length = A.length + (B.length - 1) := by simp
    simp only [length_dirs, List.length_append, List.length_tail] at hi1 hi2
    by_cases h1 : i < A.length - 1
    · rw [getElem_dirs, List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega), getElem_dirs]
    · rw [List.getElem_append_right (by omega), getElem_dirs, getElem_dirs]
      have heq1 : (A ++ B.tail)[i]'(by omega) = B[i - (dirs A).length]'(by omega) := by
        by_cases hiz : i = A.length - 1
        · subst hiz
          rw [List.getElem_append_left (by omega)]
          exact hjoin.trans (list_getElem_congr hB _ (by omega))
        · rw [List.getElem_append_right (by omega), List.getElem_tail]
          exact list_getElem_congr (by omega) (by omega) (by omega)
      have heq2 : (A ++ B.tail)[i + 1]'(by omega) = B[i - (dirs A).length + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega), List.getElem_tail]
        exact list_getElem_congr (by omega) (by omega) (by omega)
      rw [heq1, heq2]

theorem dirs_append {A B : List α} (hA : 0 < A.length) (hB : 0 < B.length) :
    dirs (A ++ B) =
      dirs A ++ [decide (A[A.length - 1]'(by omega) < B[0]'hB)] ++ dirs B := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hda : (dirs A).length = A.length - 1 := length_dirs A
    have hlenAB : (A ++ B).length = A.length + B.length := List.length_append
    simp only [length_dirs, List.length_append, List.length_singleton] at hi1 hi2
    by_cases h1 : i < A.length - 1
    · rw [getElem_dirs, List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by simp [hda]; omega), List.getElem_append_left (by omega),
        getElem_dirs]
    · by_cases h2 : i = A.length - 1
      · subst h2
        rw [getElem_dirs, List.getElem_append_left (by omega),
          List.getElem_append_right (by omega),
          List.getElem_append_left (by simp [hda]),
          List.getElem_append_right (by omega)]
        rw [list_getElem_congr (by omega) (by omega)
          (show A.length - 1 + 1 - A.length = 0 by omega)]
        simp [hda]
      · rw [getElem_dirs, List.getElem_append_right (by omega),
          List.getElem_append_right (by omega),
          List.getElem_append_right (by simp [hda]; omega), getElem_dirs]
        set mid : Bool := decide (A[A.length - 1]'(by omega) < B[0]'hB)
        have hidx1 : i - A.length = i - (dirs A ++ [mid]).length := by simp [hda]; omega
        have hidx2 : i + 1 - A.length = i - (dirs A ++ [mid]).length + 1 := by simp [hda]; omega
        rw [list_getElem_congr (by omega) (by omega) hidx1,
          list_getElem_congr (by omega) (by omega) hidx2]

theorem dirs_take {l : List α} {m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l.length) :
    dirs (l.take m) = (dirs l).take (m - 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [getElem_dirs, List.getElem_take]

theorem dirs_drop {l : List α} {m : ℕ} (hml : m < l.length) :
    dirs (l.drop m) = (dirs l).drop m := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [getElem_dirs, List.getElem_drop]
    rw [list_getElem_congr (by simp at hi1; omega) (by simp at hi1; omega) (Nat.add_assoc m i 1)]

/-- Order-duality for `IsKRollercoaster`. -/
theorem isKRollercoaster_map_toDual_iff {k : ℕ} {l : List α} :
    IsKRollercoaster k (l.map OrderDual.toDual) ↔ IsKRollercoaster k l := by
  have hinc_iff : ∀ a b, IsIncSlice (l.map OrderDual.toDual) a b ↔ IsDecSlice l a b := by
    intro a b; simp [IsIncSlice, IsDecSlice]
  have hdec_iff : ∀ a b, IsDecSlice (l.map OrderDual.toDual) a b ↔ IsIncSlice l a b := by
    intro a b; simp [IsIncSlice, IsDecSlice]
  have hmono_iff : ∀ a b, IsMonotoneSlice (l.map OrderDual.toDual) a b ↔ IsMonotoneSlice l a b := by
    intro a b; simp only [IsMonotoneSlice, hinc_iff, hdec_iff, or_comm]
  have hrun_iff : ∀ a b, IsRun (l.map OrderDual.toDual) a b ↔ IsRun l a b := by
    intro a b; simp only [IsRun, hmono_iff]
  simp only [IsKRollercoaster, hrun_iff]

theorem endsInc_map_toDual_iff {l : List α} : EndsInc (l.map OrderDual.toDual) ↔ EndsDec l := by
  simp [EndsInc, EndsDec]

theorem endsDec_map_toDual_iff {l : List α} : EndsDec (l.map OrderDual.toDual) ↔ EndsInc l := by
  simp [EndsInc, EndsDec]

theorem startsInc_map_toDual_iff {l : List α} :
    StartsInc (l.map OrderDual.toDual) ↔ StartsDec l := by
  simp [StartsInc, StartsDec]

theorem startsDec_map_toDual_iff {l : List α} :
    StartsDec (l.map OrderDual.toDual) ↔ StartsInc l := by
  simp [StartsInc, StartsDec]

/-- Splitting a `k`-rollercoaster at the start `a` of an increasing run:
for `a > 0`, `l.take (a + 1)` is a `k`-rollercoaster ending with a decreasing run. -/
theorem take_isKRollercoaster_of_isIncRun {k : ℕ} {l : List α} (hadj : AdjDistinct l)
    (hlen : 2 ≤ l.length) (hrc : IsKRollercoaster k l) {a b : ℕ} (hrun : IsIncRun l a b)
    (ha : 0 < a) :
    IsKRollercoaster k (l.take (a + 1)) ∧ EndsDec (l.take (a + 1)) := by
  obtain ⟨hab, hcr⟩ := (isRun_iff_isConstRun_dirs hadj hlen).mp hrun.1
  obtain ⟨_, hql, hconst, hleft, _⟩ := isConstRun_iff.mp hcr
  simp only [length_dirs] at hql
  have hdir_a : (dirs l)[a]'(by simp; omega) = true := by
    rw [getElem_dirs, decide_eq_true_eq]
    exact hrun.2.2.2 a (a + 1) (by omega) (by omega) le_rfl (by omega) (by omega)
  have hdir_prev : (dirs l)[a - 1]'(by simp; omega) = false := by
    have hne := hleft ha
    rw [hdir_a] at hne
    cases h : (dirs l)[a - 1]'(by simp; omega) with
    | true => exact absurd h hne
    | false => rfl
  have hdec_step : l[a]'(by omega) < l[a - 1]'(by omega) := by
    rw [getElem_dirs, decide_eq_false_iff_not] at hdir_prev
    have hne : l[a - 1]'(by omega) ≠ l[a]'(by omega) := by
      have h1 := hadj (a - 1) (by omega)
      rwa [list_getElem_congr (by omega) (by omega) (Nat.sub_add_cancel ha)] at h1
    have hnot : ¬ l[a - 1]'(by omega) < l[a]'(by omega) := by
      rwa [list_getElem_congr (by omega) (by omega) (Nat.sub_add_cancel ha)] at hdir_prev
    exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hadj_take : AdjDistinct (l.take (a + 1)) := by
    intro i hi
    rw [List.getElem_take, List.getElem_take]
    exact hadj i (by simp at hi; omega)
  have hall := (isKRollercoaster_iff_allConstRunsGe hadj hlen).mp hrc
  have hsplit : dirs l = (dirs l).take a ++ (dirs l).drop a := (List.take_append_drop a _).symm
  rw [hsplit] at hall
  have htake_all := (allConstRunsGe_append_iff_of_ne (by simp; omega) (by simp; omega) (by
    rw [List.getElem_take, List.getElem_drop]
    have h1 : (List.take a (dirs l)).length - 1 = a - 1 := by simp; omega
    rw [list_getElem_congr (by simp; omega) (by simp; omega) h1,
      list_getElem_congr (by simp; omega) (by simp; omega) (Nat.add_zero a), hdir_prev, hdir_a]
    decide)).mp hall |>.1
  refine ⟨(isKRollercoaster_iff_allConstRunsGe hadj_take (by simp; omega)).mpr ?_, ?_⟩
  · rw [dirs_take (by omega) (by omega)]
    simpa using htake_all
  · refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_take, List.getElem_take]
    have hlenT : (l.take (a + 1)).length = a + 1 := by simp; omega
    rw [list_getElem_congr (by omega) (by omega) (show (l.take (a + 1)).length - 1 = a by omega),
      list_getElem_congr (by omega) (by omega)
        (show (l.take (a + 1)).length - 2 = a - 1 by omega)]
    exact hdec_step

/-- Splitting a `k`-rollercoaster at the end `b` of an increasing run:
for `b + 1 < l.length`, `l.drop b` is a `k`-rollercoaster starting with a decreasing run. -/
theorem drop_isKRollercoaster_of_isIncRun {k : ℕ} {l : List α} (hadj : AdjDistinct l)
    (hlen : 2 ≤ l.length) (hrc : IsKRollercoaster k l) {a b : ℕ} (hrun : IsIncRun l a b)
    (hb : b + 1 < l.length) :
    IsKRollercoaster k (l.drop b) ∧ StartsDec (l.drop b) := by
  obtain ⟨hab, hcr⟩ := (isRun_iff_isConstRun_dirs hadj hlen).mp hrun.1
  obtain ⟨_, hql, hconst, _, hright⟩ := isConstRun_iff.mp hcr
  simp only [length_dirs] at hql
  have hdir_a : (dirs l)[a]'(by simp; omega) = true := by
    rw [getElem_dirs, decide_eq_true_eq]
    exact hrun.2.2.2 a (a + 1) (by omega) (by omega) le_rfl (by omega) (by omega)
  have hdir_bm1 : (dirs l)[b - 1]'(by simp; omega) = true :=
    (hconst (b - 1) (by simp; omega) (by omega) le_rfl).trans hdir_a
  have hdir_b : (dirs l)[b]'(by simp; omega) = false := by
    have hne := hright (by simp; omega)
    rw [list_getElem_congr (by simp; omega) (by simp; omega) (show b - 1 + 1 = b by omega),
      hdir_a] at hne
    cases h : (dirs l)[b]'(by simp; omega) with
    | true => exact absurd h hne
    | false => rfl
  have hdec_step : l[b + 1]'hb < l[b]'(by omega) := by
    rw [getElem_dirs, decide_eq_false_iff_not] at hdir_b
    exact lt_of_le_of_ne (not_lt.mp hdir_b) (hadj b hb).symm
  have hadj_drop : AdjDistinct (l.drop b) := by
    intro i hi
    rw [List.getElem_drop, List.getElem_drop]
    have h1 := hadj (b + i) (by simp at hi; omega)
    rwa [list_getElem_congr (by simp at hi; omega) (by simp at hi; omega) (Nat.add_assoc b i 1)]
      at h1
  have hall := (isKRollercoaster_iff_allConstRunsGe hadj hlen).mp hrc
  have hsplit : dirs l = (dirs l).take b ++ (dirs l).drop b := (List.take_append_drop b _).symm
  rw [hsplit] at hall
  have hdrop_all := (allConstRunsGe_append_iff_of_ne (by simp; omega) (by simp; omega) (by
    rw [List.getElem_take, List.getElem_drop]
    have h1 : (List.take b (dirs l)).length - 1 = b - 1 := by simp; omega
    rw [list_getElem_congr (by simp; omega) (by simp; omega) h1,
      list_getElem_congr (by simp; omega) (by simp; omega) (Nat.add_zero b), hdir_bm1, hdir_b]
    decide)).mp hall |>.2
  refine ⟨(isKRollercoaster_iff_allConstRunsGe hadj_drop (by simp; omega)).mpr ?_, ?_⟩
  · rw [dirs_drop (by omega)]
    exact hdrop_all
  · refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_drop]
    simpa using hdec_step

/-- Gluing `A` (`EndsDec`) and `B` (`StartsInc`) sharing their boundary element `A.last = B[0]`. -/
theorem glue_shared_endsDec_startsInc {k : ℕ} {A B : List α}
    (hadjA : AdjDistinct A) (hadjB : AdjDistinct B)
    (hA : IsKRollercoaster k A) (hB : IsKRollercoaster k B)
    (hendA : EndsDec A) (hstartB : StartsInc B)
    (hjoin : A[A.length - 1]'(by obtain ⟨h, _⟩ := hendA; omega) =
      B[0]'(by obtain ⟨h, _⟩ := hstartB; omega)) :
    IsKRollercoaster k (A ++ B.tail) := by
  obtain ⟨hAlen, hAdec⟩ := hendA
  obtain ⟨hBlen, hBinc⟩ := hstartB
  have hadjC : AdjDistinct (A ++ B.tail) := by
    intro i hi
    simp only [List.length_append, List.length_tail] at hi
    by_cases h1 : i + 1 < A.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hadjA i h1
    · by_cases h2 : i = A.length - 1
      · subst h2
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_tail, hjoin]
        rw [list_getElem_congr (by omega) (by omega)
          (show A.length - 1 + 1 - A.length + 1 = 1 by omega)]
        exact hadjB 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_tail, List.getElem_tail]
        rw [list_getElem_congr (by omega) (by omega)
          (show i + 1 - A.length + 1 = (i - A.length + 1) + 1 by omega)]
        exact hadjB (i - A.length + 1) (by omega)
  rw [isKRollercoaster_iff_allConstRunsGe hadjC (by simp; omega),
    dirs_append_tail (by omega) (by omega) hjoin]
  refine (allConstRunsGe_append_iff_of_ne (by simp; omega) (by simp; omega) ?_).mpr
    ⟨(isKRollercoaster_iff_allConstRunsGe hadjA hAlen).mp hA,
     (isKRollercoaster_iff_allConstRunsGe hadjB hBlen).mp hB⟩
  rw [getElem_dirs, getElem_dirs]
  have h1 : ¬ A[(dirs A).length - 1]'(by simp; omega) <
      A[(dirs A).length - 1 + 1]'(by simp; omega) := by
    rw [list_getElem_congr (by simp; omega) (by omega)
        (show (dirs A).length - 1 = A.length - 2 by simp; omega),
      list_getElem_congr (by simp; omega) (by omega)
        (show (dirs A).length - 1 + 1 = A.length - 1 by simp; omega)]
    exact not_lt.mpr hAdec.le
  rw [decide_eq_false h1, decide_eq_true hBinc]
  decide

/-- Gluing disjoint `A` (`EndsDec`) and `B` (`StartsInc`) with `A.last ≠ B[0]`. -/
theorem glue_disjoint_endsDec_startsInc {k : ℕ} {A B : List α}
    (hadjA : AdjDistinct A) (hadjB : AdjDistinct B)
    (hA : IsKRollercoaster k A) (hB : IsKRollercoaster k B)
    (hendA : EndsDec A) (hstartB : StartsInc B)
    (hne : A[A.length - 1]'(by obtain ⟨h, _⟩ := hendA; omega) ≠
      B[0]'(by obtain ⟨h, _⟩ := hstartB; omega)) :
    IsKRollercoaster k (A ++ B) := by
  obtain ⟨hAlen, hAdec⟩ := hendA
  obtain ⟨hBlen, hBinc⟩ := hstartB
  have hadjC : AdjDistinct (A ++ B) := by
    intro i hi
    simp only [List.length_append] at hi
    by_cases h1 : i + 1 < A.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hadjA i h1
    · by_cases h2 : i = A.length - 1
      · subst h2
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        rw [list_getElem_congr (by omega) (by omega)
          (show A.length - 1 + 1 - A.length = 0 by omega)]
        exact hne
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        rw [list_getElem_congr (by omega) (by omega)
          (show i + 1 - A.length = (i - A.length) + 1 by omega)]
        exact hadjB (i - A.length) (by omega)
  have hallA := (isKRollercoaster_iff_allConstRunsGe hadjA hAlen).mp hA
  have hallB := (isKRollercoaster_iff_allConstRunsGe hadjB hBlen).mp hB
  have hAlast : (dirs A)[(dirs A).length - 1]'(by simp; omega) = false := by
    rw [getElem_dirs, decide_eq_false_iff_not]
    rw [list_getElem_congr (by simp; omega) (by omega)
        (show (dirs A).length - 1 = A.length - 2 by simp; omega),
      list_getElem_congr (by simp; omega) (by omega)
        (show (dirs A).length - 1 + 1 = A.length - 1 by simp; omega)]
    exact not_lt.mpr hAdec.le
  have hBfirst : (dirs B)[0]'(by simp; omega) = true := by
    rw [getElem_dirs, decide_eq_true_eq]
    exact hBinc
  rw [isKRollercoaster_iff_allConstRunsGe hadjC (by simp; omega),
    dirs_append (by omega) (by omega)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [decide_eq_true hlt, List.append_assoc, List.singleton_append]
    exact (allConstRunsGe_append_iff_of_ne (by simp; omega) (by simp) (by
      rw [hAlast, List.getElem_cons_zero]; decide)).mpr
      ⟨hallA, allConstRunsGe_cons_same (by simp; omega) hBfirst hallB⟩
  · rw [decide_eq_false (not_lt.mpr hgt.le)]
    exact (allConstRunsGe_append_iff_of_ne (by simp) (by simp; omega) (by
      have hlen1 : (dirs A ++ [false]).length - 1 = (dirs A).length := by simp
      rw [list_getElem_congr (by simp) (by simp) hlen1, List.getElem_append_right le_rfl,
        hBfirst]
      simp)).mpr
      ⟨allConstRunsGe_append_same (by simp; omega) hAlast hallA, hallB⟩

/-- Order-dual shared gluing: `EndsInc A` + `StartsDec B`. -/
theorem glue_shared_endsInc_startsDec {k : ℕ} {A B : List α}
    (hadjA : AdjDistinct A) (hadjB : AdjDistinct B)
    (hA : IsKRollercoaster k A) (hB : IsKRollercoaster k B)
    (hendA : EndsInc A) (hstartB : StartsDec B)
    (hjoin : A[A.length - 1]'(by obtain ⟨h, _⟩ := hendA; omega) =
      B[0]'(by obtain ⟨h, _⟩ := hstartB; omega)) :
    IsKRollercoaster k (A ++ B.tail) := by
  have h1 := glue_shared_endsDec_startsInc (α := αᵒᵈ)
    (A := A.map OrderDual.toDual) (B := B.map OrderDual.toDual)
    (fun i hi => by simpa using hadjA i (by simpa using hi))
    (fun i hi => by simpa using hadjB i (by simpa using hi))
    (isKRollercoaster_map_toDual_iff.mpr hA)
    (isKRollercoaster_map_toDual_iff.mpr hB)
    (endsDec_map_toDual_iff.mpr hendA)
    (startsInc_map_toDual_iff.mpr hstartB)
    (by simpa using congrArg OrderDual.toDual hjoin)
  have hmap : (A ++ B.tail).map OrderDual.toDual =
      A.map OrderDual.toDual ++ (B.map OrderDual.toDual).tail := by
    rw [List.map_append, List.map_tail]
  exact isKRollercoaster_map_toDual_iff.mp (hmap ▸ h1)

/-- Order-dual disjoint gluing: `EndsInc A` + `StartsDec B` with `A.last ≠ B[0]`. -/
theorem glue_disjoint_endsInc_startsDec {k : ℕ} {A B : List α}
    (hadjA : AdjDistinct A) (hadjB : AdjDistinct B)
    (hA : IsKRollercoaster k A) (hB : IsKRollercoaster k B)
    (hendA : EndsInc A) (hstartB : StartsDec B)
    (hne : A[A.length - 1]'(by obtain ⟨h, _⟩ := hendA; omega) ≠
      B[0]'(by obtain ⟨h, _⟩ := hstartB; omega)) :
    IsKRollercoaster k (A ++ B) := by
  have h1 := glue_disjoint_endsDec_startsInc (α := αᵒᵈ)
    (A := A.map OrderDual.toDual) (B := B.map OrderDual.toDual)
    (fun i hi => by simpa using hadjA i (by simpa using hi))
    (fun i hi => by simpa using hadjB i (by simpa using hi))
    (isKRollercoaster_map_toDual_iff.mpr hA)
    (isKRollercoaster_map_toDual_iff.mpr hB)
    (endsDec_map_toDual_iff.mpr hendA)
    (startsInc_map_toDual_iff.mpr hstartB)
    (by simpa using hne)
  rw [← List.map_append] at h1
  exact isKRollercoaster_map_toDual_iff.mp h1

theorem isIncRun_map_toDual_iff {l : List α} {a b : ℕ} :
    IsIncRun (l.map OrderDual.toDual) a b ↔ IsDecRun l a b := by
  have hinc_iff : ∀ p q, IsIncSlice (l.map OrderDual.toDual) p q ↔ IsDecSlice l p q := by
    intro p q; simp [IsIncSlice, IsDecSlice]
  have hdec_iff : ∀ p q, IsDecSlice (l.map OrderDual.toDual) p q ↔ IsIncSlice l p q := by
    intro p q; simp [IsIncSlice, IsDecSlice]
  have hmono_iff : ∀ p q, IsMonotoneSlice (l.map OrderDual.toDual) p q ↔ IsMonotoneSlice l p q := by
    intro p q; simp only [IsMonotoneSlice, hinc_iff, hdec_iff, or_comm]
  have hrun_iff : ∀ p q, IsRun (l.map OrderDual.toDual) p q ↔ IsRun l p q := by
    intro p q; simp only [IsRun, hmono_iff]
  simp only [IsIncRun, IsDecRun, hrun_iff, hinc_iff]

theorem endsInc_iff {l : List α} :
    EndsInc l ↔ ∃ h : 2 ≤ l.length, l[l.length - 2]'(by omega) < l[l.length - 1]'(by omega) :=
  Iff.rfl

theorem endsDec_iff {l : List α} :
    EndsDec l ↔ ∃ h : 2 ≤ l.length, l[l.length - 1]'(by omega) < l[l.length - 2]'(by omega) :=
  Iff.rfl

theorem startsInc_iff {l : List α} :
    StartsInc l ↔ ∃ h : 2 ≤ l.length, l[0]'(by omega) < l[1]'(by omega) :=
  Iff.rfl

theorem startsDec_iff {l : List α} :
    StartsDec l ↔ ∃ h : 2 ≤ l.length, l[1]'(by omega) < l[0]'(by omega) :=
  Iff.rfl

theorem isIncSlice_iff {l : List α} {a b : ℕ} :
    IsIncSlice l a b ↔ a ≤ b ∧ b < l.length ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), a ≤ i → i < j → j ≤ b → l[i]'hi < l[j]'hj :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isDecSlice_iff {l : List α} {a b : ℕ} :
    IsDecSlice l a b ↔ a ≤ b ∧ b < l.length ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), a ≤ i → i < j → j ≤ b → l[j]'hj < l[i]'hi :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isMonotoneSlice_iff {l : List α} {a b : ℕ} :
    IsMonotoneSlice l a b ↔ IsIncSlice l a b ∨ IsDecSlice l a b :=
  Iff.rfl

theorem isRun_iff {l : List α} {a b : ℕ} :
    IsRun l a b ↔ IsMonotoneSlice l a b ∧
      ∀ a' b', a' ≤ a → b ≤ b' → IsMonotoneSlice l a' b' → a' = a ∧ b' = b :=
  Iff.rfl

theorem isIncRun_iff {l : List α} {a b : ℕ} :
    IsIncRun l a b ↔ IsRun l a b ∧ IsIncSlice l a b :=
  Iff.rfl

theorem isDecRun_iff {l : List α} {a b : ℕ} :
    IsDecRun l a b ↔ IsRun l a b ∧ IsDecSlice l a b :=
  Iff.rfl

theorem IsIncRun.isRun {l : List α} {a b : ℕ} (h : IsIncRun l a b) : IsRun l a b := h.1

theorem IsIncRun.isIncSlice {l : List α} {a b : ℕ} (h : IsIncRun l a b) : IsIncSlice l a b := h.2

theorem IsDecRun.isRun {l : List α} {a b : ℕ} (h : IsDecRun l a b) : IsRun l a b := h.1

theorem IsDecRun.isDecSlice {l : List α} {a b : ℕ} (h : IsDecRun l a b) : IsDecSlice l a b := h.2

theorem IsIncSlice.le {l : List α} {a b : ℕ} (h : IsIncSlice l a b) : a ≤ b := h.1

theorem IsIncSlice.lt_length {l : List α} {a b : ℕ} (h : IsIncSlice l a b) : b < l.length := h.2.1

theorem IsIncSlice.lt_of_lt {l : List α} {a b : ℕ} (h : IsIncSlice l a b) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) :
    l[i]'hi < l[j]'hj :=
  h.2.2 i j hi hj hai hij hjb

theorem IsDecSlice.le {l : List α} {a b : ℕ} (h : IsDecSlice l a b) : a ≤ b := h.1

theorem IsDecSlice.lt_length {l : List α} {a b : ℕ} (h : IsDecSlice l a b) : b < l.length := h.2.1

theorem IsDecSlice.gt_of_lt {l : List α} {a b : ℕ} (h : IsDecSlice l a b) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) :
    l[j]'hj < l[i]'hi :=
  h.2.2 i j hi hj hai hij hjb

theorem IsRun.lt_length {l : List α} {a b : ℕ} (h : IsRun l a b) : b < l.length := by
  rcases h.1 with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> exact hb

theorem IsRun.le {l : List α} {a b : ℕ} (h : IsRun l a b) : a ≤ b := by
  rcases h.1 with ⟨hab, _, _⟩ | ⟨hab, _, _⟩ <;> exact hab

theorem IsKRollercoaster.run_len_ge {k : ℕ} {l : List α} (h : IsKRollercoaster k l)
    {a b : ℕ} (hr : IsRun l a b) : k ≤ b - a + 1 :=
  h a b hr

theorem isIncRun_mk {l : List α} {a b : ℕ} (hr : IsRun l a b) (hi : IsIncSlice l a b) :
    IsIncRun l a b :=
  ⟨hr, hi⟩

theorem isDecRun_mk {l : List α} {a b : ℕ} (hr : IsRun l a b) (hd : IsDecSlice l a b) :
    IsDecRun l a b :=
  ⟨hr, hd⟩

theorem allConstRunsGe_iff {m : ℕ} {bs : List Bool} :
    AllConstRunsGe m bs ↔ ∀ p q, IsConstRun bs p q → m ≤ q - p + 1 :=
  Iff.rfl

theorem adjDistinct_iff {β : Type*} {l : List β} :
    AdjDistinct l ↔ ∀ (i : ℕ) (hi : i + 1 < l.length), l[i]'(by omega) ≠ l[i + 1]'hi :=
  Iff.rfl

theorem isKRollercoaster_iff {k : ℕ} {l : List α} :
    IsKRollercoaster k l ↔ ∀ a b, IsRun l a b → k ≤ b - a + 1 :=
  Iff.rfl

end Runs

end Papers.arxiv_1810_07422
