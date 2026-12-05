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

public import Papers.arxiv_1810_07422.NK2SameDirSweep
public import Papers.arxiv_1810_07422.NK2OppSweep

/-!
# Core Definitions, Run Decomposition, and $O(n)$ Traceback for Algorithm 2

This module defines $(k, i)_+$- and $(k, i)_-$-rollercoasters (`IsKIRollercoaster`,
`IsKIRollercoasterSubseq`, `main.tex:270-276`), proves their single-element extension and maximal
run-decomposition lemmas, defines the Algorithm 2 DP state (`NK2State`) and backpointer validity
invariant (`DPTableValid`), and implements and verifies the $O(n)$-time Section 5 traceback
(`recoverRollercoasterNK2`, `main.tex:808-812`) for Gawrychowski, Manea, and Serafin,
"Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

## Main definitions

* `Papers.arxiv_1810_07422.IsKIRollercoaster`, `IsKIRollercoasterSubseq`: $(k, i)_+$ and
  $(k, i)_-$-rollercoasters (`dir = true` for `+`, `false` for `-`).
* `Papers.arxiv_1810_07422.NK2State`, `DPTableValid`: Algorithm 2 DP table and backpointer
  soundness invariant.
* `Papers.arxiv_1810_07422.recoverRollercoasterNK2`: Section 5 $O(n)$-time reconstruction of a
  $k$-rollercoaster from the completed Algorithm 2 DP table.

## Main results

* `Papers.arxiv_1810_07422.isKIRollercoaster_append_singleton`: appending a strictly monotone
  successor extends a $(k, i')_{\mathrm{dir}}$-rollercoaster to a
  $(k, \min(i' + 1, k))_{\mathrm{dir}}$-rollercoaster.
* `Papers.arxiv_1810_07422.exists_run_decomp`: maximal run decomposition of any non-empty
  $k$-rollercoaster.
* `Papers.arxiv_1810_07422.recoverRollercoasterNK2_spec`: soundness, length optimality against the
  DP table, and $O(n)$ time bound for Section 5 traceback.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section KIRollercoaster

variable {α : Type*} [LinearOrder α] {n : ℕ}

private theorem list_getElem_congr'' {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- A $(k, i)_+$-rollercoaster (`dir = true`) or $(k, i)_-$-rollercoaster (`dir = false`)
for $1 \le i \le k$ (`main.tex:270-276`):
- for $i = 1$: either a singleton list, or a $k$-rollercoaster ending in the opposite direction;
- for $2 \le i < k$: ends with a run in direction `dir` of length exactly $i$, while every earlier
  run has length at least $k$;
- for $i = k$: a $k$-rollercoaster ending in direction `dir`. -/
def IsKIRollercoaster (k i : ℕ) (dir : Bool) (l : List α) : Prop :=
  if i = 1 then
    l.length = 1 ∨ (IsKRollercoaster k l ∧ if dir then EndsDec l else EndsInc l)
  else if i < k then
    ∃ a, (if dir then IsIncRun l a (l.length - 1) else IsDecRun l a (l.length - 1)) ∧
      (l.length - 1) - a + 1 = i ∧
      ∀ p q, IsRun l p q → q < l.length - 1 → k ≤ q - p + 1
  else
    IsKRollercoaster k l ∧ (if dir then EndsInc l else EndsDec l)

/-- A subsequence of `S` that forms a $(k, i)_{\mathrm{dir}}$-rollercoaster. -/
def IsKIRollercoasterSubseq (k i : ℕ) (dir : Bool) (S : Fin n → α) (idx : List (Fin n)) : Prop :=
  IsSubseqIdx idx ∧ IsKIRollercoaster k i dir (idx.map S)

theorem isKIRollercoaster_map_toDual_iff {k i : ℕ} {dir : Bool} {l : List α} :
    IsKIRollercoaster k i (!dir) (l.map OrderDual.toDual) ↔ IsKIRollercoaster k i dir l := by
  have hinc : ∀ a b, IsIncSlice (l.map OrderDual.toDual) a b ↔ IsDecSlice l a b := fun a b => by
    simp [isIncSlice_iff, isDecSlice_iff]
  have hdec : ∀ a b, IsDecSlice (l.map OrderDual.toDual) a b ↔ IsIncSlice l a b := fun a b => by
    simp [isIncSlice_iff, isDecSlice_iff]
  have hmono : ∀ a b, IsMonotoneSlice (l.map OrderDual.toDual) a b ↔ IsMonotoneSlice l a b :=
    fun a b => by simp only [isMonotoneSlice_iff, hinc, hdec, or_comm]
  have hrun_iff : ∀ p q, IsRun (l.map OrderDual.toDual) p q ↔ IsRun l p q :=
    fun p q => by simp only [isRun_iff, hmono]
  have hdec_dual : ∀ a b, IsDecRun (l.map OrderDual.toDual) a b ↔ IsIncRun l a b :=
    fun a b => by simp only [isDecRun_iff, isIncRun_iff, hrun_iff, hdec]
  unfold IsKIRollercoaster
  cases dir <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
    List.length_map, isKRollercoaster_map_toDual_iff, endsInc_map_toDual_iff,
    endsDec_map_toDual_iff, isIncRun_map_toDual_iff, hdec_dual, hrun_iff]

/-- Helper characterizing constant runs of `bs ++ [b]` when the last element of `bs` is `b`. -/
private theorem isConstRun_append_singleton_same {bs : List Bool} {b : Bool}
    (hbs : 0 < bs.length) (hlast : bs[bs.length - 1]'(by omega) = b)
    {p q : ℕ} :
    IsConstRun (bs ++ [b]) p q ↔
      (q < bs.length ∧ IsConstRun bs p q ∧ q < bs.length - 1) ∨
      (q = bs.length ∧ IsConstRun bs p (bs.length - 1)) := by
  have hlen : (bs ++ [b]).length = bs.length + 1 := by simp
  have hL : ∀ t (ht : t < bs.length), (bs ++ [b])[t]'(by omega) = bs[t]'ht := fun t ht =>
    List.getElem_append_left ht
  have hR : (bs ++ [b])[bs.length]'(by omega) = b := by simp
  constructor
  · intro hcr
    obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hcr
    simp only [hlen] at hq
    by_cases hqeq : q = bs.length
    · right
      have hp_le : p ≤ bs.length - 1 := by
        by_contra hnot
        have hpeq : p = bs.length := by omega
        have hp_pos : 0 < p := by omega
        have h1 := hleft hp_pos
        rw [list_getElem_congr'' (by omega) (by omega) (show p - 1 = bs.length - 1 by omega),
          hL (bs.length - 1) (by omega), hlast,
          list_getElem_congr'' (by omega) (by omega) hpeq, hR] at h1
        exact h1 rfl
      refine ⟨hqeq, isConstRun_iff.mpr ⟨hp_le, by omega, ?_, ?_, fun h1 => by omega⟩⟩
      · intro t ht hpt htq
        have h1 := hconst t (by omega) hpt (by omega)
        rwa [hL t ht, hL p (by omega)] at h1
      · intro hp0
        have h1 := hleft hp0
        rwa [hL (p - 1) (by omega), hL p (by omega)] at h1
    · left
      have hqlt : q < bs.length := by omega
      have hne_end : q ≠ bs.length - 1 := by
        intro heq
        have h1 := hright (by omega)
        have h2 := hconst q (by omega) hpq le_rfl
        rw [list_getElem_congr'' (by omega) (by omega) (show q + 1 = bs.length by omega), hR] at h1
        rw [list_getElem_congr'' (by omega) (by omega) heq, hL (bs.length - 1) (by omega),
          hlast] at h2
        exact h1 h2
      refine ⟨hqlt, isConstRun_iff.mpr ⟨hpq, hqlt, ?_, ?_, ?_⟩, by omega⟩
      · intro t ht hpt htq
        have h1 := hconst t (by omega) hpt htq
        rwa [hL t ht, hL p (by omega)] at h1
      · intro hp0
        have h1 := hleft hp0
        rwa [hL (p - 1) (by omega), hL p (by omega)] at h1
      · intro hq1
        have h1 := hright (by omega)
        rwa [hL (q + 1) hq1, hL p (by omega)] at h1
  · rintro (⟨hqlt, hcr, hqend⟩ | ⟨rfl, hcr⟩)
    · obtain ⟨hpq, _, hconst, hleft, hright⟩ := isConstRun_iff.mp hcr
      refine isConstRun_iff.mpr ⟨hpq, by omega, ?_, ?_, ?_⟩
      · intro t ht hpt htq
        rw [hL t (by omega), hL p (by omega)]
        exact hconst t (by omega) hpt htq
      · intro hp0
        rw [hL (p - 1) (by omega), hL p (by omega)]
        exact hleft hp0
      · intro hq1
        rw [hL (q + 1) (by omega), hL p (by omega)]
        exact hright (by omega)
    · obtain ⟨hpq, _, hconst, hleft, _⟩ := isConstRun_iff.mp hcr
      have hpb : bs[p]'(by omega) = b := by
        have := hconst (bs.length - 1) (by omega) hpq le_rfl
        rw [hlast] at this
        exact this.symm
      refine isConstRun_iff.mpr ⟨by omega, by omega, ?_, ?_, fun h1 => by omega⟩
      · intro t ht hpt htq
        rw [hL p (by omega)]
        by_cases hteq : t = bs.length
        · rw [list_getElem_congr'' ht (by omega) hteq, hR, hpb]
        · rw [hL t (by omega)]
          exact hconst t (by omega) hpt (by omega)
      · intro hp0
        rw [hL (p - 1) (by omega), hL p (by omega)]
        exact hleft hp0

/-- Helper characterizing constant runs of `bs ++ [b]` when the last element of `bs` is `≠ b`. -/
private theorem isConstRun_append_singleton_ne {bs : List Bool} {b : Bool}
    (hbs : 0 < bs.length) (hlast : bs[bs.length - 1]'(by omega) ≠ b)
    {p q : ℕ} :
    IsConstRun (bs ++ [b]) p q ↔
      (q < bs.length ∧ IsConstRun bs p q) ∨ (p = bs.length ∧ q = bs.length) := by
  have hlen : (bs ++ [b]).length = bs.length + 1 := by simp
  have hL : ∀ t (ht : t < bs.length), (bs ++ [b])[t]'(by omega) = bs[t]'ht := fun t ht =>
    List.getElem_append_left ht
  have hR : (bs ++ [b])[bs.length]'(by omega) = b := by simp
  constructor
  · intro hcr
    obtain ⟨hpq, hq, hconst, hleft, hright⟩ := isConstRun_iff.mp hcr
    simp only [hlen] at hq
    by_cases hqeq : q = bs.length
    · right
      refine ⟨?_, hqeq⟩
      by_contra hne
      have h1 := hconst (bs.length - 1) (by omega) (by omega) (by omega)
      have h2 := hconst bs.length (by omega) (by omega) (by omega)
      rw [hL (bs.length - 1) (by omega)] at h1
      rw [hR] at h2
      exact hlast (h1.trans h2.symm)
    · left
      have hqlt : q < bs.length := by omega
      refine ⟨hqlt, isConstRun_iff.mpr ⟨hpq, hqlt, ?_, ?_, ?_⟩⟩
      · intro t ht hpt htq
        have h1 := hconst t (by omega) hpt htq
        rwa [hL t ht, hL p (by omega)] at h1
      · intro hp0
        have h1 := hleft hp0
        rwa [hL (p - 1) (by omega), hL p (by omega)] at h1
      · intro hq1
        have h1 := hright (by omega)
        rwa [hL (q + 1) hq1, hL p (by omega)] at h1
  · rintro (⟨hqlt, hcr⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨hpq, _, hconst, hleft, hright⟩ := isConstRun_iff.mp hcr
      refine isConstRun_iff.mpr ⟨hpq, by omega, ?_, ?_, ?_⟩
      · intro t ht hpt htq
        rw [hL t (by omega), hL p (by omega)]
        exact hconst t (by omega) hpt htq
      · intro hp0
        rw [hL (p - 1) (by omega), hL p (by omega)]
        exact hleft hp0
      · intro hq1
        by_cases hqe : q + 1 = bs.length
        · rw [list_getElem_congr'' hq1 (by omega) hqe, hR, hL p (by omega)]
          have h1 := hconst (bs.length - 1) (by omega) (by omega) (by omega)
          intro heq
          exact hlast (h1.trans heq.symm)
        · rw [hL (q + 1) (by omega), hL p (by omega)]
          exact hright (by omega)
    · refine isConstRun_iff.mpr ⟨le_rfl, by omega, ?_, ?_, fun h1 => by omega⟩
      · intro t ht h1 h2
        exact list_getElem_congr'' ht (by omega) (by omega)
      · intro _
        rw [hL (bs.length - 1) (by omega), hR]
        exact hlast

private theorem isKIRollercoaster_append_singleton_true {k i' : ℕ} {l : List α} {x : α}
    (hk : 3 ≤ k) (hi'1 : 1 ≤ i') (hi'k : i' ≤ k)
    (hl : 0 < l.length) (hadj : AdjDistinct l)
    (hlt : l[l.length - 1]'(by omega) < x)
    (hki : IsKIRollercoaster k i' true l) :
    IsKIRollercoaster k (min (i' + 1) k) true (l ++ [x]) := by
  have hadj' : AdjDistinct (l ++ [x]) := by
    rw [adjDistinct_iff]
    intro t ht
    simp only [List.length_append, List.length_singleton] at ht
    by_cases htl : t + 1 < l.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left htl]
      exact adjDistinct_iff.mp hadj t htl
    · have hteq : t = l.length - 1 := by omega
      rw [list_getElem_congr'' (by omega) (by omega) hteq,
        List.getElem_append_left (by omega),
        list_getElem_congr'' (by omega) (by omega) (show t + 1 = l.length by omega),
        List.getElem_append_right le_rfl]
      simpa [Nat.sub_self] using ne_of_lt hlt
  have hdirs : dirs (l ++ [x]) = dirs l ++ [true] := by
    have h1 := dirs_append hl (show 0 < ([x] : List α).length by simp)
    have h2 : dirs [x] = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [h2, List.append_nil] at h1
    simpa [hlt] using h1
  have hlen' : (l ++ [x]).length = l.length + 1 := by simp
  have hlen2 : 2 ≤ (l ++ [x]).length := by omega
  have hendInc' : EndsInc (l ++ [x]) := by
    refine endsInc_iff.mpr ⟨hlen2, ?_⟩
    rw [list_getElem_congr'' (by omega) (by omega)
        (show (l ++ [x]).length - 2 = l.length - 1 by omega),
      List.getElem_append_left (by omega),
      list_getElem_congr'' (by omega) (by omega)
        (show (l ++ [x]).length - 1 = l.length by omega),
      List.getElem_append_right le_rfl]
    simpa [Nat.sub_self] using hlt
  by_cases hi1 : i' = 1
  · subst hi1
    have hmin : min (1 + 1) k = 2 := by omega
    rw [hmin]
    unfold IsKIRollercoaster at hki ⊢
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) < k by omega] at hki ⊢
    rcases hki with hl1 | ⟨hrc, hendDec⟩
    · refine ⟨0, ?_, by omega, fun p q hrun hq => ?_⟩
      · have hinc : IsIncSlice (l ++ [x]) 0 ((l ++ [x]).length - 1) := by
          rw [isIncSlice_iff]
          refine ⟨Nat.zero_le _, by omega, fun i j hi hj _ hij hjb => ?_⟩
          have hi0 : i = 0 := by omega
          have hj1 : j = 1 := by omega
          rw [list_getElem_congr'' hi (by omega) hi0, list_getElem_congr'' hj (by omega) hj1]
          have h0_eq : (l ++ [x])[0]'(by omega) = l[l.length - 1]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
            exact list_getElem_congr'' (by omega) (by omega) (by omega)
          have h1_eq : (l ++ [x])[1]'(by omega) = x := by
            rw [List.getElem_append_right (by omega)]
            simp [hl1]
          rw [h0_eq, h1_eq]
          exact hlt
        have hrun0 : IsRun (l ++ [x]) 0 ((l ++ [x]).length - 1) := by
          rw [isRun_iff]
          refine ⟨isMonotoneSlice_iff.mpr (.inl hinc), fun a' b' ha' hb' hm => ?_⟩
          have hb'lt : b' < (l ++ [x]).length := by
            rcases isMonotoneSlice_iff.mp hm with h1 | h2
            · exact h1.lt_length
            · exact h2.lt_length
          omega
        exact isIncRun_mk hrun0 hinc
      · exfalso
        have hlt_ab := hrun.lt_of_two_le hadj' hlen2
        omega
    · obtain ⟨hl2, hdec_end⟩ := endsDec_iff.mp hendDec
      have hdl_pos : 0 < (dirs l).length := by simp; omega
      have hdl_last : (dirs l)[(dirs l).length - 1]'(by omega) ≠ true := by
        rw [getElem_dirs]
        have h1 : (dirs l).length - 1 = l.length - 2 := by simp; omega
        have h2 : (dirs l).length - 1 + 1 = l.length - 1 := by simp; omega
        rw [list_getElem_congr'' (by omega) (by omega) h1,
          list_getElem_congr'' (by omega) (by omega) h2]
        simp [not_lt_of_gt hdec_end]
      have hall := allConstRunsGe_iff.mp ((isKRollercoaster_iff_allConstRunsGe hadj hl2).mp hrc)
      refine ⟨l.length - 1, ?_, by omega, fun p q hrun hq => ?_⟩
      · have hcr : IsConstRun (dirs (l ++ [x])) (l.length - 1) (l.length - 1) := by
          rw [hdirs]
          exact (isConstRun_append_singleton_ne hdl_pos hdl_last).mpr
            (.inr ⟨by simp, by simp⟩)
        have hrun_end : IsRun (l ++ [x]) (l.length - 1) ((l ++ [x]).length - 1) :=
          (isRun_iff_isConstRun_dirs hadj' hlen2).mpr ⟨by omega, by
            simpa [hlen'] using hcr⟩
        have hinc_end : IsIncSlice (l ++ [x]) (l.length - 1) ((l ++ [x]).length - 1) := by
          rw [isIncSlice_iff]
          refine ⟨by omega, by omega, fun i j hi hj h1 hij h2 => ?_⟩
          have hieq : i = l.length - 1 := by omega
          have hjeq : j = l.length := by omega
          rw [list_getElem_congr'' hi (by omega) hieq, List.getElem_append_left (by omega),
            list_getElem_congr'' hj (by omega) hjeq, List.getElem_append_right le_rfl]
          simpa [Nat.sub_self] using hlt
        exact isIncRun_mk hrun_end hinc_end
      · obtain ⟨hpq, hcr⟩ := (isRun_iff_isConstRun_dirs hadj' hlen2).mp hrun
        rw [hdirs] at hcr
        rcases (isConstRun_append_singleton_ne hdl_pos hdl_last).mp hcr with
          ⟨_, hcr_l⟩ | ⟨_, hqe⟩
        · have := hall p (q - 1) hcr_l
          omega
        · simp at hqe; omega
  · by_cases hik : i' < k
    · unfold IsKIRollercoaster at hki
      simp only [hi1, hik, ↓reduceIte] at hki
      obtain ⟨a, hincRun, hlen_a, hprev⟩ := hki
      have hl2 : 2 ≤ l.length := by omega
      have hdl_pos : 0 < (dirs l).length := by simp; omega
      obtain ⟨ha_lt, hcr_a⟩ := (isRun_iff_isConstRun_dirs hadj hl2).mp hincRun.isRun
      have hdl_last : (dirs l)[(dirs l).length - 1]'(by omega) = true := by
        rw [getElem_dirs, decide_eq_true_eq]
        have h1 : (dirs l).length - 1 = l.length - 2 := by simp; omega
        have h2 : (dirs l).length - 1 + 1 = l.length - 1 := by simp; omega
        rw [list_getElem_congr'' (by omega) (by omega) h1,
          list_getElem_congr'' (by omega) (by omega) h2]
        exact hincRun.isIncSlice.lt_of_lt (by omega) (by omega) (by omega) (by omega) le_rfl
      have hcr_a' : IsConstRun (dirs l) a ((dirs l).length - 1) := by
        have hlen_sub : l.length - 1 - 1 = (dirs l).length - 1 := by simp
        rwa [hlen_sub] at hcr_a
      have hcr_ext : IsConstRun (dirs (l ++ [x])) a (dirs l).length := by
        rw [hdirs]
        exact (isConstRun_append_singleton_same hdl_pos hdl_last).mpr (.inr ⟨rfl, hcr_a'⟩)
      have hprev_cr : ∀ p q, IsConstRun (dirs l) p q → q < (dirs l).length - 1 →
          k - 1 ≤ q - p + 1 := by
        intro p q hcr hqlt
        have hpq : p ≤ q := hcr.isConstSlice.le
        have hrun_l : IsRun l p (q + 1) :=
          (isRun_iff_isConstRun_dirs hadj hl2).mpr ⟨by omega, by simpa using hcr⟩
        have h1 := hprev p (q + 1) hrun_l (by simp at hqlt; omega)
        omega
      by_cases hi1k : i' + 1 < k
      · have hmin : min (i' + 1) k = i' + 1 := by omega
        rw [hmin]
        unfold IsKIRollercoaster
        simp only [show i' + 1 ≠ 1 by omega, hi1k, ↓reduceIte]
        refine ⟨a, ?_, by omega, fun p q hrun hq => ?_⟩
        · have hrun_ext : IsRun (l ++ [x]) a ((l ++ [x]).length - 1) :=
            (isRun_iff_isConstRun_dirs hadj' hlen2).mpr ⟨by omega, by
              have hlen_sub : (l ++ [x]).length - 1 - 1 = (dirs l).length := by simp
              rwa [hlen_sub]⟩
          have hinc_ext : IsIncSlice (l ++ [x]) a ((l ++ [x]).length - 1) := by
            rw [isIncSlice_iff_adj]
            refine ⟨by omega, by omega, fun t ht hat htb => ?_⟩
            by_cases htl : t + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left htl]
              exact hincRun.isIncSlice.lt_of_lt (by omega) htl hat (by omega) (by omega)
            · have hteq : t = l.length - 1 := by omega
              rw [list_getElem_congr'' (by omega) (by omega) hteq,
                List.getElem_append_left (by omega),
                list_getElem_congr'' ht (by omega) (show t + 1 = l.length by omega),
                List.getElem_append_right le_rfl]
              simpa [Nat.sub_self] using hlt
          exact isIncRun_mk hrun_ext hinc_ext
        · obtain ⟨hpq, hcr⟩ := (isRun_iff_isConstRun_dirs hadj' hlen2).mp hrun
          rw [hdirs] at hcr
          rcases (isConstRun_append_singleton_same hdl_pos hdl_last).mp hcr with
            ⟨_, hcr_l, hqend⟩ | ⟨hqe, _⟩
          · have := hprev_cr p (q - 1) hcr_l hqend
            omega
          · simp at hqe; omega
      · have hmin : min (i' + 1) k = k := by omega
        rw [hmin]
        unfold IsKIRollercoaster
        simp only [show k ≠ 1 by omega, lt_irrefl, ↓reduceIte]
        refine ⟨(isKRollercoaster_iff_allConstRunsGe hadj' hlen2).mpr
          (allConstRunsGe_iff.mpr ?_), hendInc'⟩
        intro p q hcr
        rw [hdirs] at hcr
        rcases (isConstRun_append_singleton_same hdl_pos hdl_last).mp hcr with
          ⟨_, hcr_l, hqend⟩ | ⟨rfl, hcr_end⟩
        · exact hprev_cr p q hcr_l hqend
        · have hpa : p = a := by
            obtain ⟨hp_le, hql_end, hconst_end, hleft_end, _⟩ := isConstRun_iff.mp hcr_end
            obtain ⟨ha_le, _, hconst_a, hleft_a, _⟩ := isConstRun_iff.mp hcr_a'
            rcases lt_trichotomy p a with hlt_pa | rfl | hgt_pa
            · exfalso
              have h1 := hconst_end (a - 1) (by omega) (by omega) (by omega)
              have h2 := hconst_end a (by omega) (by omega) (by omega)
              exact hleft_a (by omega) (h1.trans h2.symm)
            · rfl
            · exfalso
              have h1 := hconst_a (p - 1) (by omega) (by omega) (by omega)
              have h2 := hconst_a p (by omega) (by omega) (by omega)
              exact hleft_end (by omega) (h1.trans h2.symm)
          subst hpa
          simp only [length_dirs]
          omega
    · have hi'eq : i' = k := by omega
      subst i'
      have hmin : min (k + 1) k = k := by omega
      rw [hmin]
      unfold IsKIRollercoaster at hki ⊢
      simp only [show k ≠ 1 by omega, lt_irrefl, ↓reduceIte] at hki ⊢
      obtain ⟨hrc, hendInc⟩ := hki
      obtain ⟨hl2, hinc_end⟩ := endsInc_iff.mp hendInc
      have hdl_pos : 0 < (dirs l).length := by simp; omega
      have hdl_last : (dirs l)[(dirs l).length - 1]'(by omega) = true := by
        rw [getElem_dirs, decide_eq_true_eq]
        have h1 : (dirs l).length - 1 = l.length - 2 := by simp; omega
        have h2 : (dirs l).length - 1 + 1 = l.length - 1 := by simp; omega
        rw [list_getElem_congr'' (by omega) (by omega) h1,
          list_getElem_congr'' (by omega) (by omega) h2]
        exact hinc_end
      have hall := (isKRollercoaster_iff_allConstRunsGe hadj hl2).mp hrc
      refine ⟨(isKRollercoaster_iff_allConstRunsGe hadj' hlen2).mpr ?_, hendInc'⟩
      rw [hdirs]
      exact allConstRunsGe_append_same hdl_pos hdl_last hall

/-- Extending a $(k, i')_{\mathrm{dir}}$-rollercoaster subsequence by a strictly monotone successor
`j` yields a $(k, \min(i' + 1, k))_{\mathrm{dir}}$-rollercoaster subsequence. -/
theorem isKIRollercoaster_append_singleton {k i' : ℕ} {dir : Bool} {S : Fin n → α}
    (hk : 3 ≤ k) (hS : Function.Injective S) (hi'1 : 1 ≤ i') (hi'k : i' ≤ k)
    {idx : List (Fin n)} (hne : idx ≠ []) {j : Fin n}
    (hj_gt : idx.getLast hne < j)
    (hval : if dir then S (idx.getLast hne) < S j else S j < S (idx.getLast hne))
    (hki : IsKIRollercoasterSubseq k i' dir S idx) :
    IsKIRollercoasterSubseq k (min (i' + 1) k) dir S (idx ++ [j]) := by
  have hlen_pos : 0 < idx.length := List.length_pos_of_ne_nil hne
  have hsub' : IsSubseqIdx (idx ++ [j]) := by
    rw [isSubseqIdx_iff, List.pairwise_append]
    refine ⟨isSubseqIdx_iff.mp hki.1, by simp, fun u hu v hv => ?_⟩
    simp only [List.mem_singleton] at hv
    subst hv
    rw [List.mem_iff_getElem] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hlast_eq : idx.getLast hne = idx[idx.length - 1]'(by omega) :=
      List.getLast_eq_getElem hne
    by_cases hteq : t = idx.length - 1
    · rw [list_getElem_congr'' ht (by omega) hteq, ← hlast_eq]
      exact hj_gt
    · have h1 : idx[t]'ht < idx[idx.length - 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hki.1)) t (idx.length - 1) ht
          (by omega) (by omega)
      exact lt_trans (hlast_eq ▸ h1) hj_gt
  have hl_pos : 0 < (idx.map S).length := by simp [hlen_pos]
  have hadj : AdjDistinct (idx.map S) := hki.1.adjDistinct_map hS
  have hlast_val : (idx.map S)[(idx.map S).length - 1]'(by omega) = S (idx.getLast hne) := by
    simp only [List.length_map, List.getElem_map]
    rw [List.getLast_eq_getElem hne]
  refine ⟨hsub', ?_⟩
  rw [List.map_append, List.map_singleton]
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hval
    have hki_dual : IsKIRollercoaster k i' true ((idx.map S).map OrderDual.toDual) :=
      isKIRollercoaster_map_toDual_iff.mpr hki.2
    have hadj_dual : AdjDistinct ((idx.map S).map OrderDual.toDual) := by
      rw [List.map_map]
      exact hki.1.adjDistinct_map (OrderDual.toDual.injective.comp hS)
    have hlt_dual :
        ((idx.map S).map OrderDual.toDual)[((idx.map S).map OrderDual.toDual).length - 1]'(by
          simp; omega) < OrderDual.toDual (S j) := by
      simp only [List.length_map, List.getElem_map]
      rw [← List.getLast_eq_getElem hne]
      exact hval
    have hres := isKIRollercoaster_append_singleton_true hk hi'1 hi'k (by simpa using hl_pos)
      hadj_dual hlt_dual hki_dual
    have hmap_eq : (idx.map S).map OrderDual.toDual ++ [OrderDual.toDual (S j)] =
        (idx.map S ++ [S j]).map OrderDual.toDual := by simp
    rw [hmap_eq] at hres
    exact isKIRollercoaster_map_toDual_iff.mp hres
  · simp only [↓reduceIte] at hval
    exact isKIRollercoaster_append_singleton_true hk hi'1 hi'k hl_pos hadj
      (hlast_val ▸ hval) hki.2

/-- Any $(k, k)_{\mathrm{dir}}$-rollercoaster is also a $(k, 1)_{!\mathrm{dir}}$-rollercoaster. -/
theorem isKIRollercoaster_one_of_k {k : ℕ} {dir : Bool} {l : List α} (hk : 2 ≤ k)
    (h : IsKIRollercoaster k k dir l) :
    IsKIRollercoaster k 1 (!dir) l := by
  unfold IsKIRollercoaster at h ⊢
  simp only [show k ≠ 1 by omega, lt_irrefl, ↓reduceIte] at h
  simp only [↓reduceIte]
  right
  cases dir <;> simpa using h

/-- Any singleton subsequence is a $(k, 1)_{\mathrm{dir}}$-rollercoaster. -/
theorem isKIRollercoasterSubseq_singleton {k : ℕ} {dir : Bool} {S : Fin n → α} (j : Fin n) :
    IsKIRollercoasterSubseq k 1 dir S [j] := by
  refine ⟨isSubseqIdx_iff.mpr (by simp), ?_⟩
  unfold IsKIRollercoaster
  simp

/-- Any $(k, k)_{\mathrm{dir}}$-rollercoaster subsequence is a $k$-rollercoaster subsequence. -/
theorem isKRollercoasterSubseq_of_k {k : ℕ} {dir : Bool} {S : Fin n → α} {idx : List (Fin n)}
    (hk : 2 ≤ k) (h : IsKIRollercoasterSubseq k k dir S idx) :
    IsKRollercoasterSubseq k S idx := by
  refine isKRollercoasterSubseq_iff.mpr ⟨h.1, ?_⟩
  have h2 := h.2
  unfold IsKIRollercoaster at h2
  simp only [show k ≠ 1 by omega, lt_irrefl, ↓reduceIte] at h2
  exact h2.1

end KIRollercoaster

section RunDecomp

variable {α : Type*} [LinearOrder α]

private theorem exists_constRun_chain (bs : List Bool) :
    ∀ (s : ℕ) (hs : s < bs.length),
      (0 < s → bs[s - 1]'(by omega) ≠ bs[s]'hs) →
      ∃ (rs : List ℕ) (ds : List Bool) (_hds : 0 < ds.length) (_hrs : rs.length = ds.length + 1),
        rs[0]'(by omega) = s ∧
        rs[ds.length]'(by omega) = bs.length ∧
        (∀ (m : ℕ) (hm : m < ds.length),
          rs[m]'(by omega) < rs[m + 1]'(by omega) ∧
          IsConstRun bs (rs[m]'(by omega)) (rs[m + 1]'(by omega) - 1) ∧
          ∃ (hrm : rs[m]'(by omega) < bs.length), bs[rs[m]'(by omega)]'hrm = ds[m]'hm) ∧
        (∀ (m : ℕ) (hm : m + 1 < ds.length), ds[m + 1]'hm = !(ds[m]'(by omega))) := by
  intro s
  induction hd : bs.length - s using Nat.strong_induction_on generalizing s with
  | _ d ih =>
    intro hs hbd
    obtain ⟨p, q, hps, hsq, hcr⟩ := exists_isConstRun_containing (bs := bs) (t := s) hs
    obtain ⟨hpq, hql, hconst, _, hright⟩ := isConstRun_iff.mp hcr
    have hps_eq : p = s := by
      by_contra hne
      have hs0 : 0 < s := by omega
      have h1 := hconst (s - 1) (by omega) (by omega) (by omega)
      have h2 := hconst s hs hps hsq
      exact hbd hs0 (h1.trans h2.symm)
    subst hps_eq
    by_cases hqend : q + 1 = bs.length
    · refine ⟨[p, bs.length], [bs[p]'hs], by simp, by simp, rfl, by simp, ?_, ?_⟩
      · intro m hm
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hqeq : bs.length - 1 = q := by omega
        exact ⟨by omega, hqeq.symm ▸ hcr, hs, trivial⟩
      · intro m hm; simp at hm
    · have hq1_lt : q + 1 < bs.length := by omega
      have hbd' : bs[q + 1 - 1]'(by omega) ≠ bs[q + 1]'hq1_lt := by
        have h1 := hright hq1_lt
        have h2 := hconst q (by omega) hpq le_rfl
        have h3 : bs[q + 1 - 1]'(by omega) = bs[q]'(by omega) :=
          list_getElem_congr'' (by omega) (by omega) (by omega)
        rw [h3, h2]
        exact h1.symm
      obtain ⟨rs', ds', hds'_pos, hrs'_len, hrs'_0, hrs'_end, hrun', hdir'⟩ :=
        ih (bs.length - (q + 1)) (by omega) (q + 1) rfl hq1_lt (fun _ => hbd')
      refine ⟨p :: rs', bs[p]'hs :: ds', by simp, by simp [hrs'_len], rfl, ?_, ?_, ?_⟩
      · simpa using hrs'_end
      · intro m hm
        cases m with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, hrs'_0]
          exact ⟨by omega, by simpa using hcr, hs, trivial⟩
        | succ m' =>
          have hm' : m' < ds'.length := by simp at hm; omega
          simpa using hrun' m' hm'
      · intro m hm
        cases m with
        | zero =>
          have h0_lt : 0 < ds'.length := hds'_pos
          obtain ⟨hrm0, h1⟩ := (hrun' 0 h0_lt).2.2
          simp only [hrs'_0] at h1
          have hne := hright hq1_lt
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [← h1]
          cases hbp : bs[p]'hs <;> cases hbq : bs[q + 1]'hq1_lt <;> simp_all
        | succ m' =>
          have hm' : m' + 1 < ds'.length := by simp at hm; omega
          simpa using hdir' m' hm'

/-- Maximal run decomposition of any non-empty `k`-rollercoaster (`k ≥ 2`) with distinct adjacent
elements: returns boundary indices `rs = [r₀, r₁, ..., r_M]` and alternating directions `ds`
(`ds[m] = true` for an increasing run, `false` for a decreasing run). -/
theorem exists_run_decomp {k : ℕ} {l : List α} (hk : 2 ≤ k) (hadj : AdjDistinct l)
    (hrc : IsKRollercoaster k l) (hne : l ≠ []) :
    ∃ (rs : List ℕ) (ds : List Bool) (_hds : 0 < ds.length) (_hrs : rs.length = ds.length + 1),
      rs[0]'(by omega) = 0 ∧
      rs[ds.length]'(by omega) = l.length - 1 ∧
      (∀ (m : ℕ) (hm : m < ds.length),
        k ≤ rs[m + 1]'(by omega) - rs[m]'(by omega) + 1 ∧
        (if ds[m]'hm then IsIncRun l (rs[m]'(by omega)) (rs[m + 1]'(by omega))
         else IsDecRun l (rs[m]'(by omega)) (rs[m + 1]'(by omega)))) ∧
      (∀ (m : ℕ) (hm : m + 1 < ds.length), ds[m + 1]'hm = !(ds[m]'(by omega))) := by
  have hlen : 2 ≤ l.length := le_trans hk (hrc.length_ge_of_ne_nil hadj hne)
  have hdl : 0 < (dirs l).length := by simp; omega
  obtain ⟨rs, ds, hds_pos, hrs_len, hrs_0, hrs_end, hruns, hdirs_alt⟩ :=
    exists_constRun_chain (dirs l) 0 hdl (fun h => by omega)
  refine ⟨rs, ds, hds_pos, hrs_len, hrs_0, by simpa [length_dirs] using hrs_end, ?_, hdirs_alt⟩
  intro m hm
  obtain ⟨hlt, hcr, hrm_lt, hdm⟩ := hruns m hm
  have hrun : IsRun l (rs[m]'(by omega)) (rs[m + 1]'(by omega)) :=
    (isRun_iff_isConstRun_dirs hadj hlen).mpr ⟨hlt, hcr⟩
  have hlen_ge : k ≤ rs[m + 1]'(by omega) - rs[m]'(by omega) + 1 := hrc.run_len_ge hrun
  refine ⟨hlen_ge, ?_⟩
  rcases isMonotoneSlice_iff.mp (isRun_iff.mp hrun).1 with hinc | hdec
  · have htrue : ds[m]'hm = true := by
      rw [← hdm, getElem_dirs, decide_eq_true_eq]
      exact hinc.lt_of_lt (by simp at hrm_lt; omega) (by simp at hrm_lt; omega)
        le_rfl (by omega) (by omega)
    rw [htrue]
    exact isIncRun_mk hrun hinc
  · have hfalse : ds[m]'hm = false := by
      rw [← hdm, getElem_dirs, decide_eq_false_iff_not]
      exact not_lt_of_gt (hdec.gt_of_lt (by simp at hrm_lt; omega) (by simp at hrm_lt; omega)
        le_rfl (by omega) (by omega))
    rw [hfalse]
    exact isDecRun_mk hrun hdec

end RunDecomp

section DPStateAndTraceback

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- DP table state for Algorithm 2: `inc[i]` and `dec[i]` (`1 ≤ i ≤ k`) are length-`n` arrays
storing `(L_+[j, i], M_+[j, i])` and `(L_-[j, i], M_-[j, i])`. Index `0` is unused. -/
structure NK2State (n : ℕ) where
  /-- Table for increasing runs `1 ≤ i ≤ k`. -/
  inc : Array (Array (DPEntry n))
  /-- Table for decreasing runs `1 ≤ i ≤ k`. -/
  dec : Array (Array (DPEntry n))

/-- Read cell `(dir, i, j)` from `NK2State` (`dir = true` for `inc`, `false` for `dec`). -/
def NK2State.getCell (st : NK2State n) (dir : Bool) (i : ℕ) (j : Fin n) : DPEntry n :=
  let table := if dir then st.inc else st.dec
  ((table[i]?.getD #[])[j.val]?.getD ⟨0, none⟩)

/-- Initial all-zero Algorithm 2 DP state (size `k + 1` × `n`). -/
def NK2State.empty (k n : ℕ) : NK2State n :=
  let row := Array.replicate n ⟨0, none⟩
  ⟨Array.replicate (k + 1) row, Array.replicate (k + 1) row⟩

/-- Update row `i` in direction `dir` of `NK2State`. -/
def NK2State.setRow (st : NK2State n) (dir : Bool) (i : ℕ) (row : Array (DPEntry n)) :
    NK2State n :=
  if dir then
    if hi : i < st.inc.size then { st with inc := st.inc.set i row hi } else st
  else
    if hi : i < st.dec.size then { st with dec := st.dec.set i row hi } else st

/-- Soundness invariant for Algorithm 2's DP table: every positive-length entry carries a valid
strictly-earlier backpointer `(j', dir', i')` with `j' < j` and `len ≤ predLen + 1`, or is a
singleton `(1, none)` at `i = 1`. -/
structure DPTableValid (k : ℕ) (S : Fin n → α) (st : NK2State n) : Prop where
  inc_size : st.inc.size = k + 1
  dec_size : st.dec.size = k + 1
  inc_row_size : ∀ (i : ℕ) (hi : i < k + 1), (st.inc[i]'(inc_size ▸ hi)).size = n
  dec_row_size : ∀ (i : ℕ) (hi : i < k + 1), (st.dec[i]'(dec_size ▸ hi)).size = n
  cell_valid : ∀ (dir : Bool) (i : ℕ), 1 ≤ i → i ≤ k → ∀ (j : Fin n),
    let e := st.getCell dir i j
    0 < e.len →
      (i = 1 →
        (e.len = 1 ∧ e.pred = none) ∨
        ∃ j' i', e.pred = some (j', !dir, i') ∧ j' < j ∧
          (if !dir then S j' < S j else S j < S j') ∧
          (i' = k - 1 ∨ i' = k) ∧
          0 < (st.getCell (!dir) i' j').len ∧ e.len ≤ (st.getCell (!dir) i' j').len + 1) ∧
      (2 ≤ i → i < k →
        ∃ j', e.pred = some (j', dir, i - 1) ∧ j' < j ∧
          (if dir then S j' < S j else S j < S j') ∧
          0 < (st.getCell dir (i - 1) j').len ∧ e.len ≤ (st.getCell dir (i - 1) j').len + 1) ∧
      (i = k →
        ∃ j' i', e.pred = some (j', dir, i') ∧ j' < j ∧
          (if dir then S j' < S j else S j < S j') ∧
          (i' = k - 1 ∨ i' = k) ∧
          0 < (st.getCell dir i' j').len ∧ e.len ≤ (st.getCell dir i' j').len + 1)

theorem NK2State.getCell_eq_inc {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) {i : ℕ} (hi : i < k + 1) (j : Fin n) :
    st.getCell true i j =
      (st.inc[i]'(hv.inc_size.symm ▸ hi))[j.val]'(by rw [hv.inc_row_size i hi]; exact j.isLt) := by
  have hi1 : i < st.inc.size := hv.inc_size.symm ▸ hi
  have hj1 : j.val < (st.inc[i]'hi1).size := by rw [hv.inc_row_size i hi]; exact j.isLt
  simp [NK2State.getCell, Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hj1]

theorem NK2State.getCell_eq_dec {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) {i : ℕ} (hi : i < k + 1) (j : Fin n) :
    st.getCell false i j =
      (st.dec[i]'(hv.dec_size.symm ▸ hi))[j.val]'(by rw [hv.dec_row_size i hi]; exact j.isLt) := by
  have hi1 : i < st.dec.size := hv.dec_size.symm ▸ hi
  have hj1 : j.val < (st.dec[i]'hi1).size := by rw [hv.dec_row_size i hi]; exact j.isLt
  simp [NK2State.getCell, Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hj1]

theorem NK2State.getCell_setRow_eq {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) {dir : Bool} {i : ℕ} (hi : i < k + 1)
    {row : Array (DPEntry n)} (hrow : row.size = n) (j : Fin n) :
    (st.setRow dir i row).getCell dir i j = row[j.val]'(hrow.symm ▸ j.isLt) := by
  have hj1 : j.val < row.size := hrow.symm ▸ j.isLt
  cases dir
  · have hi1 : i < st.dec.size := hv.dec_size.symm ▸ hi
    simp [NK2State.setRow, NK2State.getCell, hi1, Array.getElem_set_self,
      Array.getElem?_eq_getElem hj1]
  · have hi1 : i < st.inc.size := hv.inc_size.symm ▸ hi
    simp [NK2State.setRow, NK2State.getCell, hi1, Array.getElem_set_self,
      Array.getElem?_eq_getElem hj1]

theorem NK2State.getCell_setRow_ne {st : NK2State n} {dir dir' : Bool} {i i' : ℕ}
    {row : Array (DPEntry n)} (j : Fin n) (hne : dir' ≠ dir ∨ i' ≠ i) :
    (st.setRow dir i row).getCell dir' i' j = st.getCell dir' i' j := by
  cases dir <;> cases dir' <;> simp only [NK2State.setRow, NK2State.getCell,
    ↓reduceIte, Bool.false_eq_true]
  · split_ifs with hi
    · have hii' : i' ≠ i := by
        rcases hne with h | h
        · exact absurd rfl h
        · exact h
      by_cases hi' : i' < st.dec.size
      · rw [Array.getElem?_eq_getElem (show i' < (st.dec.set i row hi).size by simp [hi']),
          Array.getElem_set_ne hi hi' hii'.symm, Array.getElem?_eq_getElem hi']
      · rw [Array.getElem?_eq_none (show (st.dec.set i row hi).size ≤ i' by simp; omega),
          Array.getElem?_eq_none (show st.dec.size ≤ i' by omega)]
    · rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs with hi
    · have hii' : i' ≠ i := by
        rcases hne with h | h
        · exact absurd rfl h
        · exact h
      by_cases hi' : i' < st.inc.size
      · rw [Array.getElem?_eq_getElem (show i' < (st.inc.set i row hi).size by simp [hi']),
          Array.getElem_set_ne hi hi' hii'.symm, Array.getElem?_eq_getElem hi']
      · rw [Array.getElem?_eq_none (show (st.inc.set i row hi).size ≤ i' by simp; omega),
          Array.getElem?_eq_none (show st.inc.size ≤ i' by omega)]
    · rfl

theorem dpTableValid_empty (k : ℕ) (S : Fin n → α) :
    DPTableValid k S (NK2State.empty k n) where
  inc_size := by simp [NK2State.empty]
  dec_size := by simp [NK2State.empty]
  inc_row_size := fun i hi => by simp [NK2State.empty]
  dec_row_size := fun i hi => by simp [NK2State.empty]
  cell_valid := fun dir i _ hi j hpos => by
    exfalso
    have hi_lt :
        i < (Array.replicate (k + 1) (Array.replicate n (⟨0, none⟩ : DPEntry n))).size := by
      simp; omega
    cases dir <;>
      simp [NK2State.getCell, NK2State.empty, Array.getElem?_eq_getElem hi_lt] at hpos

/-- Generic preservation of `DPTableValid` under a monotonic single-row update `(dir, i)`. -/
theorem dpTableValid_setRow {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) {dir : Bool} {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    {row : Array (DPEntry n)} (hrow_sz : row.size = n)
    (hmono : ∀ j : Fin n, (st.getCell dir i j).len ≤ (row[j.val]'(hrow_sz.symm ▸ j.isLt)).len)
    (hnew : ∀ j : Fin n,
      let e := row[j.val]'(hrow_sz.symm ▸ j.isLt)
      e ≠ st.getCell dir i j → 0 < e.len →
        (i = 1 →
          (e.len = 1 ∧ e.pred = none) ∨
          ∃ j' i', e.pred = some (j', !dir, i') ∧ j' < j ∧
            (if !dir then S j' < S j else S j < S j') ∧
            (i' = k - 1 ∨ i' = k) ∧
            0 < ((st.setRow dir i row).getCell (!dir) i' j').len ∧
            e.len ≤ ((st.setRow dir i row).getCell (!dir) i' j').len + 1) ∧
        (2 ≤ i → i < k →
          ∃ j', e.pred = some (j', dir, i - 1) ∧ j' < j ∧
            (if dir then S j' < S j else S j < S j') ∧
            0 < ((st.setRow dir i row).getCell dir (i - 1) j').len ∧
            e.len ≤ ((st.setRow dir i row).getCell dir (i - 1) j').len + 1) ∧
        (i = k →
          ∃ j' i', e.pred = some (j', dir, i') ∧ j' < j ∧
            (if dir then S j' < S j else S j < S j') ∧
            (i' = k - 1 ∨ i' = k) ∧
            0 < ((st.setRow dir i row).getCell dir i' j').len ∧
            e.len ≤ ((st.setRow dir i row).getCell dir i' j').len + 1)) :
    DPTableValid k S (st.setRow dir i row) := by
  have hi_lt : i < k + 1 := by omega
  have hmono_all : ∀ (d' : Bool) (i' : ℕ) (j : Fin n),
      (st.getCell d' i' j).len ≤ ((st.setRow dir i row).getCell d' i' j).len := by
    intro d' i' j
    by_cases hsame : d' = dir ∧ i' = i
    · rcases hsame with ⟨hd, hi'⟩
      subst d'; subst i'
      rw [NK2State.getCell_setRow_eq hv hi_lt hrow_sz]
      exact hmono j
    · rw [NK2State.getCell_setRow_ne j (by
        by_cases hd : d' = dir
        · exact .inr (fun hi' => hsame ⟨hd, hi'⟩)
        · exact .inl hd)]
  refine
    { inc_size := by
        cases dir
        · simp only [NK2State.setRow, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> exact hv.inc_size
        · simp [NK2State.setRow, hv.inc_size, hi_lt]
      dec_size := by
        cases dir
        · simp [NK2State.setRow, hv.dec_size, hi_lt]
        · simp only [NK2State.setRow, ↓reduceIte]
          split_ifs <;> exact hv.dec_size
      inc_row_size := fun i' hi' => by
        cases dir
        · simp only [NK2State.setRow, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> exact hv.inc_row_size i' hi'
        · have hi_inc : i < st.inc.size := hv.inc_size.symm ▸ hi_lt
          simp only [NK2State.setRow, ↓reduceIte, hi_inc, ↓reduceDIte]
          by_cases heq : i' = i
          · subst heq; simpa using hrow_sz
          · rw [Array.getElem_set_ne hi_inc (hv.inc_size.symm ▸ hi') (Ne.symm heq)]
            exact hv.inc_row_size i' hi'
      dec_row_size := fun i' hi' => by
        cases dir
        · have hi_dec : i < st.dec.size := hv.dec_size.symm ▸ hi_lt
          simp only [NK2State.setRow, Bool.false_eq_true, ↓reduceIte, hi_dec, ↓reduceDIte]
          by_cases heq : i' = i
          · subst heq; simpa using hrow_sz
          · rw [Array.getElem_set_ne hi_dec (hv.dec_size.symm ▸ hi') (Ne.symm heq)]
            exact hv.dec_row_size i' hi'
        · simp only [NK2State.setRow, ↓reduceIte]
          split_ifs <;> exact hv.dec_row_size i' hi'
      cell_valid := fun d' i' hi'1 hi'k j hpos => ?_ }
  by_cases hsame : d' = dir ∧ i' = i
  · rcases hsame with ⟨hd, hi'⟩
    subst d'; subst i'
    rw [NK2State.getCell_setRow_eq hv hi_lt hrow_sz] at hpos ⊢
    by_cases heq : row[j.val]'(hrow_sz.symm ▸ j.isLt) = st.getCell dir i j
    · rw [heq] at hpos ⊢
      obtain ⟨h1, h2, h3⟩ := hv.cell_valid dir i hi1 hik j hpos
      refine ⟨fun hi_1 => ?_, fun h2i hik' => ?_, fun hi_k => ?_⟩
      · rcases h1 hi_1 with hsing | ⟨j', ip, hp, hlt, hval, hip, hpos', hle'⟩
        · exact .inl hsing
        · have hm := hmono_all (!dir) ip j'
          exact .inr ⟨j', ip, hp, hlt, hval, hip, by omega, by omega⟩
      · obtain ⟨j', hp, hlt, hval, hpos', hle'⟩ := h2 h2i hik'
        have hm := hmono_all dir (i - 1) j'
        exact ⟨j', hp, hlt, hval, by omega, by omega⟩
      · obtain ⟨j', ip, hp, hlt, hval, hip, hpos', hle'⟩ := h3 hi_k
        have hm := hmono_all dir ip j'
        exact ⟨j', ip, hp, hlt, hval, hip, by omega, by omega⟩
    · exact hnew j heq hpos
  · have hne : d' ≠ dir ∨ i' ≠ i := by
      by_cases hd : d' = dir
      · exact .inr (fun hi' => hsame ⟨hd, hi'⟩)
      · exact .inl hd
    rw [NK2State.getCell_setRow_ne j hne] at hpos ⊢
    obtain ⟨h1, h2, h3⟩ := hv.cell_valid d' i' hi'1 hi'k j hpos
    refine ⟨fun hi_1 => ?_, fun h2i hik' => ?_, fun hi_k => ?_⟩
    · rcases h1 hi_1 with hsing | ⟨j', ip, hp, hlt, hval, hip, hpos', hle'⟩
      · exact .inl hsing
      · have hm := hmono_all (!d') ip j'
        exact .inr ⟨j', ip, hp, hlt, hval, hip, by omega, by omega⟩
    · obtain ⟨j', hp, hlt, hval, hpos', hle'⟩ := h2 h2i hik'
      have hm := hmono_all d' (i' - 1) j'
      exact ⟨j', hp, hlt, hval, by omega, by omega⟩
    · obtain ⟨j', ip, hp, hlt, hval, hip, hpos', hle'⟩ := h3 hi_k
      have hm := hmono_all d' ip j'
      exact ⟨j', ip, hp, hlt, hval, hip, by omega, by omega⟩

/-- Fuel-bounded Section 5 backpointer traceback building the rollercoaster in reverse order. -/
def traceBackRev (st : NK2State n) :
    ℕ → Bool → ℕ → Fin n → TimeM ℕ (List (Fin n))
  | 0, _, _, _ => pure []
  | fuel + 1, dir, i, j => do
    TimeM.tick 1
    let e := st.getCell dir i j
    match e.pred with
    | none => return [j]
    | some (j', dir', i') =>
      let rest ← traceBackRev st fuel dir' i' j'
      return j :: rest

/-- Timed list reversal charging `1` tick per element. -/
private def reverseTimeM {β : Type*} : List β → List β → TimeM ℕ (List β)
  | [], acc => pure acc
  | x :: xs, acc => do
    TimeM.tick 1
    reverseTimeM xs (x :: acc)

private theorem reverseTimeM_spec {β : Type*} (xs acc : List β) :
    (reverseTimeM xs acc).ret = xs.reverse ++ acc ∧
      (reverseTimeM xs acc).time = xs.length := by
  induction xs generalizing acc with
  | nil => simp [reverseTimeM]
  | cons x xs ih =>
    have h := ih (x :: acc)
    simp [reverseTimeM, h.1, h.2, Nat.add_comm]

/-- Update an optional best endpoint `(len, j, dir)` with a new candidate. -/
private def updateBestEnd (best : Option (ℕ × Fin n × Bool)) (len : ℕ) (j : Fin n) (dir : Bool) :
    Option (ℕ × Fin n × Bool) :=
  if 0 < len then
    match best with
    | none => some (len, j, dir)
    | some (bl, bj, bd) => if bl < len then some (len, j, dir) else some (bl, bj, bd)
  else best

private theorem updateBestEnd_spec (P : ℕ × Fin n × Bool → Prop)
    (best : Option (ℕ × Fin n × Bool)) (len : ℕ) (j : Fin n) (dir : Bool)
    (hbest : ∀ t, best = some t → P t) (hcand : 0 < len → P (len, j, dir)) :
    (∀ t, updateBestEnd best len j dir = some t → P t) ∧
    (∀ bl bj bd, best = some (bl, bj, bd) →
      ∃ bl' bj' bd', updateBestEnd best len j dir = some (bl', bj', bd') ∧ bl ≤ bl') ∧
    (0 < len → ∃ bl' bj' bd', updateBestEnd best len j dir = some (bl', bj', bd') ∧ len ≤ bl') := by
  unfold updateBestEnd
  split_ifs with hpos
  · cases best with
    | none =>
      dsimp only
      exact ⟨fun t ht => by cases ht; exact hcand hpos,
        fun _ _ _ h => (by cases h), fun _ => ⟨len, j, dir, rfl, le_rfl⟩⟩
    | some p =>
      rcases p with ⟨bl, bj, bd⟩
      dsimp only
      split_ifs with hbl
      · exact ⟨fun t ht => by cases ht; exact hcand hpos,
          fun _ _ _ h => by cases h; exact ⟨len, j, dir, rfl, le_of_lt hbl⟩,
          fun _ => ⟨len, j, dir, rfl, le_rfl⟩⟩
      · exact ⟨fun t ht => by cases ht; exact hbest (bl, bj, bd) rfl,
          fun _ _ _ h => by cases h; exact ⟨bl, bj, bd, rfl, le_rfl⟩,
          fun _ => ⟨bl, bj, bd, rfl, by omega⟩⟩
  · exact ⟨hbest, fun bl bj bd h => ⟨bl, bj, bd, h, le_rfl⟩, fun h => absurd h hpos⟩

/-- Scan `j = cur..n-1` to find the maximum `(len, j, dir)` across `L_+[j, k]` and `L_-[j, k]`. -/
private def findBestEndLoop (st : NK2State n) (k : ℕ) (cur : ℕ)
    (best : Option (ℕ × Fin n × Bool)) : TimeM ℕ (Option (ℕ × Fin n × Bool)) :=
  if h : cur < n then do
    TimeM.tick 1
    let j : Fin n := ⟨cur, h⟩
    let best1 := updateBestEnd best (st.getCell true k j).len j true
    let best2 := updateBestEnd best1 (st.getCell false k j).len j false
    findBestEndLoop st k (cur + 1) best2
  else
    pure best
termination_by n - cur

/-- Section 5 $O(n)$-time reconstruction (`main.tex:808-812`) of a longest $k$-rollercoaster from
the DP table produced by Algorithm 2. -/
def recoverRollercoasterNK2 (k : ℕ) (st : NK2State n) : TimeM ℕ (List (Fin n)) := do
  let bestOpt ← findBestEndLoop st k 0 none
  match bestOpt with
  | none => return []
  | some (_, j, dir) =>
    let rev ← traceBackRev st (j.val + 1) dir k j
    reverseTimeM rev []

/-- Specification of `traceBackRev`: starting from any valid positive cell `(dir, i, j)`,
produces the reverse of a valid $(k, i)_{\mathrm{dir}}$-rollercoaster ending at `j`, of length
at least `(st.getCell dir i j).len`, in at most `j.val + 1` ticks. -/
theorem traceBackRev_spec {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hk : 3 ≤ k) (hS : Function.Injective S) (hv : DPTableValid k S st) :
    ∀ (m : ℕ) (fuel : ℕ) (dir : Bool) (i : ℕ) (j : Fin n),
      j.val = m → m < fuel → 1 ≤ i → i ≤ k → 0 < (st.getCell dir i j).len →
      let out := traceBackRev st fuel dir i j
      let idx := out.ret.reverse
      ∃ (hne : idx ≠ []),
        idx.getLast hne = j ∧
        IsKIRollercoasterSubseq k i dir S idx ∧
        (st.getCell dir i j).len ≤ idx.length ∧
        out.time = idx.length ∧
        out.time ≤ m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro fuel dir i j hjm hmfuel hi1 hik hpos
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hv.cell_valid dir i hi1 hik j hpos
    cases hpred : (st.getCell dir i j).pred with
    | none =>
      have hi_one : i = 1 := by
        by_contra hne
        by_cases hik' : i < k
        · obtain ⟨_, hp, _⟩ := h2 (by omega) hik'
          rw [hpred] at hp; cases hp
        · obtain ⟨_, _, hp, _⟩ := h3 (by omega)
          rw [hpred] at hp; cases hp
      subst i
      have hlen1 : (st.getCell dir 1 j).len = 1 := by
        rcases h1 rfl with ⟨hl, _⟩ | ⟨_, _, hp, _⟩
        · exact hl
        · rw [hpred] at hp; cases hp
      have hret : (traceBackRev st (fuel' + 1) dir 1 j).ret = [j] := by
        simp [traceBackRev, hpred]
      have htime : (traceBackRev st (fuel' + 1) dir 1 j).time = 1 := by
        simp [traceBackRev, hpred]
      dsimp only
      rw [hret, htime]
      refine ⟨by simp, by simp, isKIRollercoasterSubseq_singleton j, by simp [hlen1], by simp,
        by omega⟩
    | some triple =>
      rcases triple with ⟨j', dir', i'⟩
      have hstep_ret : (traceBackRev st (fuel' + 1) dir i j).ret =
          j :: (traceBackRev st fuel' dir' i' j').ret := by
        simp [traceBackRev, hpred]
      have hstep_time : (traceBackRev st (fuel' + 1) dir i j).time =
          1 + (traceBackRev st fuel' dir' i' j').time := by
        simp [traceBackRev, hpred]
      have hprops :
          j' < j ∧ 1 ≤ i' ∧ i' ≤ k ∧
          0 < (st.getCell dir' i' j').len ∧
          (st.getCell dir i j).len ≤ (st.getCell dir' i' j').len + 1 ∧
          (if dir' then S j' < S j else S j < S j') ∧
          ((i = 1 ∧ dir' = !dir ∧ (i' = k - 1 ∨ i' = k)) ∨
            (2 ≤ i ∧ i < k ∧ dir' = dir ∧ i' = i - 1) ∨
            (i = k ∧ dir' = dir ∧ (i' = k - 1 ∨ i' = k))) := by
        by_cases hi_1 : i = 1
        · subst i
          rcases h1 rfl with ⟨_, hp⟩ | ⟨j1, i1, hp, hlt, hval, hi1k, hpos1, hle1⟩
          · rw [hpred] at hp; cases hp
          · rw [hpred] at hp; cases hp
            exact ⟨hlt, by omega, by omega, hpos1, hle1, hval, .inl ⟨rfl, rfl, hi1k⟩⟩
        · by_cases hik' : i < k
          · obtain ⟨j1, hp, hlt, hval, hpos1, hle1⟩ := h2 (by omega) hik'
            rw [hpred] at hp; cases hp
            exact ⟨hlt, by omega, by omega, hpos1, hle1, hval,
              .inr (.inl ⟨by omega, hik', rfl, rfl⟩)⟩
          · have hi_k : i = k := by omega
            subst i
            obtain ⟨j1, i1, hp, hlt, hval, hi1k, hpos1, hle1⟩ := h3 rfl
            rw [hpred] at hp; cases hp
            exact ⟨hlt, by omega, by omega, hpos1, hle1, hval, .inr (.inr ⟨rfl, rfl, hi1k⟩)⟩
      obtain ⟨hlt, hi'1, hi'k, hpos', hle', hval', hcases⟩ := hprops
      have hj'm : j'.val < m := by have := Fin.lt_def.mp hlt; omega
      obtain ⟨hne', hlast', hki', hlen', hteq', htbound'⟩ :=
        ih j'.val hj'm fuel' dir' i' j' rfl (by omega) hi'1 hi'k hpos'
      set idx' := (traceBackRev st fuel' dir' i' j').ret.reverse
      have hidx_eq : (traceBackRev st (fuel' + 1) dir i j).ret.reverse = idx' ++ [j] := by
        rw [hstep_ret, List.reverse_cons]
      have hki_ext : IsKIRollercoasterSubseq k (min (i' + 1) k) dir' S (idx' ++ [j]) :=
        isKIRollercoaster_append_singleton hk hS hi'1 hi'k hne' (hlast' ▸ hlt)
          (by rw [hlast']; exact hval') hki'
      have hki_goal : IsKIRollercoasterSubseq k i dir S (idx' ++ [j]) := by
        clear h1 h2 h3
        rcases hcases with ⟨hi1', hdir', hi'c⟩ | ⟨h2i, hik', hdir', hi'e⟩ | ⟨hik', hdir', hi'c⟩
        · subst i; subst dir'
          have hmin : min (i' + 1) k = k := by omega
          rw [hmin] at hki_ext
          refine ⟨hki_ext.1, ?_⟩
          simpa using isKIRollercoaster_one_of_k (by omega) hki_ext.2
        · subst dir'; subst i'
          have hmin : min (i - 1 + 1) k = i := by omega
          rwa [hmin] at hki_ext
        · subst i; subst dir'
          have hmin : min (i' + 1) k = k := by omega
          rwa [hmin] at hki_ext
      clear h1 h2 h3
      dsimp only
      rw [hidx_eq, hstep_time]
      refine ⟨by simp, by simp, hki_goal, by simp; omega, by simp; omega, by omega⟩

private theorem findBestEndLoop_spec (st : NK2State n) (k : ℕ) :
    ∀ (cur : ℕ) (_hcur : cur ≤ n) (best : Option (ℕ × Fin n × Bool)),
      (∀ t, best = some t → 0 < t.1 ∧ t.1 = (st.getCell t.2.2 k t.2.1).len) →
      (∀ (j : Fin n), j.val < cur → ∀ (dir : Bool), 0 < (st.getCell dir k j).len →
        ∃ bl bj bd, best = some (bl, bj, bd) ∧ (st.getCell dir k j).len ≤ bl) →
      let out := findBestEndLoop st k cur best
      (∀ t, out.ret = some t → 0 < t.1 ∧ t.1 = (st.getCell t.2.2 k t.2.1).len) ∧
      (∀ (j : Fin n) (dir : Bool), 0 < (st.getCell dir k j).len →
        ∃ bl bj bd, out.ret = some (bl, bj, bd) ∧ (st.getCell dir k j).len ≤ bl) ∧
      out.time = n - cur := by
  let P : ℕ × Fin n × Bool → Prop := fun t => 0 < t.1 ∧ t.1 = (st.getCell t.2.2 k t.2.1).len
  intro cur
  induction hrem : n - cur generalizing cur with
  | zero =>
    intro hcur best hbok hbmax
    have hnot : ¬ cur < n := by omega
    have hret : (findBestEndLoop st k cur best).ret = best := by
      rw [findBestEndLoop]; simp [hnot]
    have htime : (findBestEndLoop st k cur best).time = 0 := by
      rw [findBestEndLoop]; simp [hnot]
    dsimp only
    rw [hret, htime]
    exact ⟨hbok, fun j dir hpos => hbmax j (by omega) dir hpos, rfl⟩
  | succ d ih =>
    intro hcur best hbok hbmax
    have hlt : cur < n := by omega
    let j : Fin n := ⟨cur, hlt⟩
    let best1 := updateBestEnd best (st.getCell true k j).len j true
    let best2 := updateBestEnd best1 (st.getCell false k j).len j false
    have hstep1 := updateBestEnd_spec P best (st.getCell true k j).len j true hbok
      (fun hpos => ⟨hpos, rfl⟩)
    have hstep2 := updateBestEnd_spec P best1 (st.getCell false k j).len j false hstep1.1
      (fun hpos => ⟨hpos, rfl⟩)
    have hbmax2 : ∀ (j' : Fin n), j'.val < cur + 1 → ∀ (dir : Bool),
        0 < (st.getCell dir k j').len →
        ∃ bl bj bd, best2 = some (bl, bj, bd) ∧ (st.getCell dir k j').len ≤ bl := by
      intro j' hj' dir hpos
      by_cases hlt' : j'.val < cur
      · obtain ⟨bl0, bj0, bd0, hb0, hle0⟩ := hbmax j' hlt' dir hpos
        obtain ⟨bl1, bj1, bd1, hb1, hle1⟩ := hstep1.2.1 bl0 bj0 bd0 hb0
        obtain ⟨bl2, bj2, bd2, hb2, hle2⟩ := hstep2.2.1 bl1 bj1 bd1 hb1
        exact ⟨bl2, bj2, bd2, hb2, le_trans hle0 (le_trans hle1 hle2)⟩
      · have hj'eq : j' = j := Fin.ext (show j'.val = cur by omega)
        subst hj'eq
        cases dir
        · exact hstep2.2.2 hpos
        · obtain ⟨bl1, bj1, bd1, hb1, hle1⟩ := hstep1.2.2 hpos
          obtain ⟨bl2, bj2, bd2, hb2, hle2⟩ := hstep2.2.1 bl1 bj1 bd1 hb1
          exact ⟨bl2, bj2, bd2, hb2, le_trans hle1 hle2⟩
    have hrem' : n - (cur + 1) = d := by rw [← Nat.sub_sub, hrem]; rfl
    have hrec := ih (cur + 1) hrem' hlt best2 hstep2.1 hbmax2
    have hret :
        (findBestEndLoop st k cur best).ret = (findBestEndLoop st k (cur + 1) best2).ret := by
      rw [findBestEndLoop]
      simp only [hlt, ↓reduceDIte, TimeM.ret_bind, j, best1, best2]
    have htime : (findBestEndLoop st k cur best).time =
        1 + (findBestEndLoop st k (cur + 1) best2).time := by
      rw [findBestEndLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, j, best1, best2]
    dsimp only
    rw [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by omega⟩

/-- **Section 5 Recovery Specification** (`main.tex:808-812`): given any valid Algorithm 2 DP table
`st`, `recoverRollercoasterNK2 k st` runs in at most `3 * n` ticks and returns a valid
$k$-rollercoaster subsequence `idx` of `S` whose length is at least `(st.getCell dir k j).len` for
every `j : Fin n` and `dir : Bool`. -/
theorem recoverRollercoasterNK2_spec {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hk : 3 ≤ k) (hS : Function.Injective S) (hv : DPTableValid k S st) :
    let out := recoverRollercoasterNK2 k st
    IsKRollercoasterSubseq k S out.ret ∧
      (∀ (j : Fin n) (dir : Bool), (st.getCell dir k j).len ≤ out.ret.length) ∧
      out.time ≤ 3 * n := by
  have hfind := findBestEndLoop_spec st k 0 (Nat.zero_le n) none (fun _ h => by cases h)
    (fun j hj => by omega)
  set fOut := findBestEndLoop st k 0 none
  cases hf : fOut.ret with
  | none =>
    have hout_ret : (recoverRollercoasterNK2 k st).ret = [] := by
      simp [recoverRollercoasterNK2, fOut, hf]
    have hout_time : (recoverRollercoasterNK2 k st).time = fOut.time := by
      simp [recoverRollercoasterNK2, fOut, hf]
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (by simp), isKRollercoaster_nil k⟩,
      fun j dir => ?_, by have := hfind.2.2; omega⟩
    by_contra hpos
    obtain ⟨bl, bj, bd, hsome, _⟩ := hfind.2.1 j dir (by omega)
    rw [hf] at hsome; cases hsome
  | some triple =>
    rcases triple with ⟨bl, j, dir⟩
    obtain ⟨hbl_pos, hbl_eq⟩ := hfind.1 (bl, j, dir) hf
    dsimp only at hbl_pos hbl_eq
    have hpos_j : 0 < (st.getCell dir k j).len := by omega
    obtain ⟨_, _, hki, hlen_j, htr_eq, htr_le⟩ :=
      traceBackRev_spec hk hS hv j.val (j.val + 1) dir k j rfl (by omega) (by omega) le_rfl hpos_j
    set trOut := traceBackRev st (j.val + 1) dir k j
    set revOut := reverseTimeM trOut.ret []
    have hrev := reverseTimeM_spec trOut.ret []
    have hout_ret : (recoverRollercoasterNK2 k st).ret = trOut.ret.reverse := by
      simp [recoverRollercoasterNK2, fOut, hf, trOut, hrev.1]
    have hout_time :
        (recoverRollercoasterNK2 k st).time = fOut.time + (trOut.time + revOut.time) := by
      simp [recoverRollercoasterNK2, fOut, hf, trOut, revOut]
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨isKRollercoasterSubseq_of_k (by omega) hki, fun j' dir' => ?_, ?_⟩
    · by_cases hpos' : 0 < (st.getCell dir' k j').len
      · obtain ⟨bl1, bj1, bd1, hsome, hle1⟩ := hfind.2.1 j' dir' hpos'
        rw [hf] at hsome; cases hsome
        omega
      · omega
    · have hf_t : fOut.time = n := by simpa using hfind.2.2
      have hrev_t : revOut.time = trOut.ret.length := hrev.2
      have htr_len : trOut.ret.length = trOut.ret.reverse.length := (List.length_reverse).symm
      have hj_lt : j.val < n := j.isLt
      omega

end DPStateAndTraceback

end Papers.arxiv_1810_07422
