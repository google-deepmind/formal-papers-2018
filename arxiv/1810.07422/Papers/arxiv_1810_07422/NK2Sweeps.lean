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


public import Papers.arxiv_1810_07422.AlternatingDecomp

/-!
# Shared DP Primitives and Cross-Part Sweep for Algorithm 2

This module defines the DP entry record (`DPEntry`), strict value comparator abstraction
(`StrictCmp`), pile-array conversion helper (`pilesToArrays`), and the linear-time cross-part
two-pointer sweep (`crossPartSweep`, `main.tex:355-372`) for Algorithm 2 of Gawrychowski, Manea,
and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

## Main definitions

* `Papers.arxiv_1810_07422.DPEntry`: DP table entry `(len, pred)` storing length and
  backpointer `(j', dir', i')` for Section 5 traceback.
* `Papers.arxiv_1810_07422.StrictCmp`: strict order laws for the unified direction comparator.
* `Papers.arxiv_1810_07422.crossPartSweep`: two-pointer sweep between sorted parts `P_{ℓ-d}` and
  `P_ℓ` in $O(|S_{\ell-d}| + |S_\ell|)$ time.

## Main results

* `Papers.arxiv_1810_07422.crossPartSweep_spec`: soundness, optimality, and $O(|P_1| + |P_2|)$
  time bound.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section Common

/-- DP cell storing the best length `len` (`0` if unreachable) and optional predecessor
`(predIdx, predDir, predRunLen)` for Section 5 traceback. -/
structure DPEntry (n : ℕ) where
  /-- Length of the rollercoaster ending at this index (`0` if unreachable). -/
  len : ℕ
  /-- Backpointer `(j', dir', i')` to the predecessor cell (`none` if singleton or unreachable). -/
  pred : Option (Fin n × Bool × ℕ)
  deriving Inhabited

/-- Read `len` at index `j` from an optional source array (or from `dst` when `srcOpt = none`). -/
def readDPLen {n : ℕ} (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (j : Fin n) : ℕ :=
  match srcOpt with
  | some s => (s[j.val]?.getD ⟨0, none⟩).len
  | none => (dst[j.val]?.getD ⟨0, none⟩).len

/-- Update `dst[j]` if `candLen > 0` and `candLen + 1 > dst[j].len`. -/
def relaxDP {n : ℕ} (dst : Array (DPEntry n)) (j : Fin n) (candLen : ℕ)
    (candPred : Fin n) (predTag : Bool × ℕ) : Array (DPEntry n) :=
  if hj : j.val < dst.size then
    if 0 < candLen ∧ dst[j.val].len < candLen + 1 then
      dst.set j.val ⟨candLen + 1, some (candPred, predTag.1, predTag.2)⟩ hj
    else dst
  else dst

theorem relaxDP_size {n : ℕ} (dst : Array (DPEntry n)) (j : Fin n) (candLen : ℕ)
    (candPred : Fin n) (predTag : Bool × ℕ) :
    (relaxDP dst j candLen candPred predTag).size = dst.size := by
  unfold relaxDP
  split_ifs <;> simp

theorem relaxDP_get_ne {n : ℕ} {dst : Array (DPEntry n)} {j : Fin n} {candLen : ℕ}
    {candPred : Fin n} {predTag : Bool × ℕ} {u : ℕ} (hu : u < dst.size) (hne : u ≠ j.val) :
    (relaxDP dst j candLen candPred predTag)[u]'(by rw [relaxDP_size]; exact hu) = dst[u]'hu := by
  unfold relaxDP
  split_ifs with hj hcond
  · exact Array.getElem_set_ne hj hu (Ne.symm hne)
  · rfl
  · rfl

theorem relaxDP_get_self {n : ℕ} {dst : Array (DPEntry n)} {j : Fin n} {candLen : ℕ}
    {candPred : Fin n} {predTag : Bool × ℕ} (hj : j.val < dst.size) :
    let dst' := relaxDP dst j candLen candPred predTag
    let e := dst'[j.val]'(by rw [relaxDP_size]; exact hj)
    dst[j.val].len ≤ e.len ∧
      (0 < candLen → candLen + 1 ≤ e.len) ∧
      (e = dst[j.val] ∨
        (0 < candLen ∧ e = ⟨candLen + 1, some (candPred, predTag.1, predTag.2)⟩)) := by
  dsimp only [relaxDP]
  simp only [hj, ↓reduceDIte]
  split_ifs with hcond
  · rw [Array.getElem_set_self]
    exact ⟨by dsimp; omega, fun _ => le_rfl, .inr ⟨hcond.1, rfl⟩⟩
  · refine ⟨le_rfl, fun hpos => ?_, .inl rfl⟩
    by_contra hlt
    exact hcond ⟨hpos, by omega⟩

theorem readDPLen_eq_of_size {n : ℕ} {srcOpt : Option (Array (DPEntry n))}
    {dst : Array (DPEntry n)} {j : Fin n} (hdst : dst.size = n)
    (hsrc : ∀ s, srcOpt = some s → s.size = n) :
    readDPLen srcOpt dst j =
      match srcOpt with
      | some s => (s[j.val]'(by have := hsrc s rfl; omega)).len
      | none => (dst[j.val]'(by omega)).len := by
  cases srcOpt with
  | none =>
    simp [readDPLen, Array.getElem?_eq_getElem (by omega : j.val < dst.size)]
  | some s =>
    have hs : s.size = n := hsrc s rfl
    simp [readDPLen, Array.getElem?_eq_getElem (by omega : j.val < s.size)]

/-- Strict order laws needed for value comparator `lt` (`<` for increasing, `>` for decreasing). -/
structure StrictCmp {α : Type*} (lt : α → α → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  total_of_ne : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

theorem strictCmp_lt {α : Type*} [LinearOrder α] :
    StrictCmp (fun a b : α => decide (a < b)) where
  irrefl := fun a => by simp
  trans := fun a b c h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2 ⊢; exact lt_trans h1 h2
  total_of_ne := fun a b hne => by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h]

theorem strictCmp_gt {α : Type*} [LinearOrder α] :
    StrictCmp (fun a b : α => decide (b < a)) where
  irrefl := fun a => by simp
  trans := fun a b c h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2 ⊢; exact lt_trans h2 h1
  total_of_ne := fun a b hne => by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h]

/-- A candidate `(bestLen, bestIdx)` updated with `(candLen, candIdx)`. -/
def bestPair {n : ℕ} (best : Option (ℕ × Fin n)) (candLen : ℕ) (candIdx : Fin n) :
    Option (ℕ × Fin n) :=
  if 0 < candLen then
    match best with
    | none => some (candLen, candIdx)
    | some (bl, bi) => if bl < candLen then some (candLen, candIdx) else some (bl, bi)
  else best

/-- Specification of `bestPair`: preserves predicates and tracks maximum positive candidate. -/
theorem bestPair_spec {n : ℕ} (P : ℕ × Fin n → Prop)
    (best : Option (ℕ × Fin n)) (candLen : ℕ) (candIdx : Fin n)
    (hbest : ∀ p, best = some p → 0 < p.1 ∧ P p)
    (hcand : 0 < candLen → P (candLen, candIdx)) :
    (∀ p, bestPair best candLen candIdx = some p → 0 < p.1 ∧ P p) ∧
    (∀ bl bi, best = some (bl, bi) →
      ∃ bl' bi', bestPair best candLen candIdx = some (bl', bi') ∧ bl ≤ bl') ∧
    (0 < candLen →
      ∃ bl' bi', bestPair best candLen candIdx = some (bl', bi') ∧ candLen ≤ bl') := by
  unfold bestPair
  split_ifs with hpos
  · cases best with
    | none =>
      refine ⟨fun p hp => by cases hp; exact ⟨hpos, hcand hpos⟩,
        (fun _ _ h => by cases h), fun _ => ⟨candLen, candIdx, rfl, le_rfl⟩⟩
    | some q =>
      rcases q with ⟨bl, bi⟩
      have hq := hbest (bl, bi) rfl
      dsimp only
      split_ifs with hlt
      · refine ⟨fun p hp => by cases hp; exact ⟨hpos, hcand hpos⟩,
          (fun bl0 bi0 h => by cases h; exact ⟨candLen, candIdx, rfl, le_of_lt hlt⟩),
          fun _ => ⟨candLen, candIdx, rfl, le_rfl⟩⟩
      · refine ⟨fun p hp => by cases hp; exact hq,
          (fun bl0 bi0 h => by cases h; exact ⟨bl, bi, rfl, le_rfl⟩),
          fun _ => ⟨bl, bi, rfl, not_lt.mp hlt⟩⟩
  · refine ⟨hbest, fun bl bi h => ⟨bl, bi, h, le_rfl⟩, fun h => absurd h hpos⟩


/-- Convert `Array (List (Fin n))` to `Array (Array (Fin n))`, charging `1` tick per element
plus `1` per pile. -/
private def pilesToArraysAux {n : ℕ} (piles : Array (List (Fin n))) (i : ℕ)
    (acc : Array (Array (Fin n))) : TimeM ℕ (Array (Array (Fin n))) :=
  if hi : i < piles.size then do
    TimeM.tick (piles[i].length + 1)
    pilesToArraysAux piles (i + 1) (acc.push piles[i].toArray)
  else
    pure acc
termination_by piles.size - i

/-- Convert `Array (List (Fin n))` to `Array (Array (Fin n))` in linear time. -/
def pilesToArrays {n : ℕ} (piles : Array (List (Fin n))) : TimeM ℕ (Array (Array (Fin n))) :=
  pilesToArraysAux piles 0 #[]

private theorem pilesToArraysAux_spec {n : ℕ} (piles : Array (List (Fin n))) :
    ∀ (i : ℕ) (acc : Array (Array (Fin n))),
      acc.toList = (piles.toList.take i).map List.toArray →
      let out := pilesToArraysAux piles i acc
      out.ret.toList = piles.toList.map List.toArray ∧
        out.time = (piles.toList.drop i).flatten.length + (piles.size - i) := by
  intro i
  induction hrem : piles.size - i generalizing i with
  | zero =>
    intro acc hacc
    have hnot : ¬ i < piles.size := by omega
    have hge : piles.size ≤ i := by omega
    rw [pilesToArraysAux]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨?_, ?_⟩
    · rw [hacc, List.take_of_length_le (by simp; omega)]
    · rw [List.drop_of_length_le (by simp; omega)]
      simp
  | succ d ih =>
    intro acc hacc
    have hi : i < piles.size := by omega
    rw [pilesToArraysAux]
    simp only [hi, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have htake : piles.toList.take (i + 1) = piles.toList.take i ++ [piles[i]'hi] := by
      have h1 := List.take_succ_eq_append_getElem (l := piles.toList) (i := i) (by simpa using hi)
      rwa [Array.getElem_toList] at h1
    have hacc' : (acc.push (piles[i]'hi).toArray).toList =
        (piles.toList.take (i + 1)).map List.toArray := by
      rw [Array.toList_push, hacc, htake, List.map_append, List.map_singleton]
    have hrec := ih (i + 1) (by omega) (acc.push (piles[i]'hi).toArray) hacc'
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2]
    have hdrop : piles.toList.drop i = piles[i]'hi :: piles.toList.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hi)]; simp
    rw [hdrop, List.flatten_cons, List.length_append]
    omega

/-- `pilesToArrays` preserves the number of piles. -/
theorem pilesToArrays_size {n : ℕ} (piles : Array (List (Fin n))) :
    (pilesToArrays piles).ret.size = piles.size := by
  have h := pilesToArraysAux_spec piles 0 #[] (by simp)
  have := congrArg List.length h.1
  simpa [pilesToArrays] using this

/-- Specification of `pilesToArrays`: exact contents and linear time bound. -/
theorem pilesToArrays_spec {n : ℕ} (piles : Array (List (Fin n))) :
    let out := pilesToArrays piles
    out.ret.size = piles.size ∧
      (∀ (p : ℕ) (hp : p < piles.size),
        (out.ret[p]'(by rw [pilesToArrays_size]; exact hp)).toList = piles[p]'hp) ∧
      out.time = piles.toList.flatten.length + piles.size := by
  have h := pilesToArraysAux_spec piles 0 #[] (by simp)
  have hsz : (pilesToArrays piles).ret.size = piles.size := pilesToArrays_size piles
  refine ⟨hsz, fun p hp => ?_, by simpa [pilesToArrays] using h.2⟩
  have hget : (pilesToArrays piles).ret.toList[p]'(by simp [hsz, hp]) =
      (piles.toList.map List.toArray)[p]'(by simp [hp]) := by
    simp [pilesToArrays, h.1]
  simp only [Array.getElem_toList, List.getElem_map] at hget
  rw [hget]


end Common

section CrossPartSweep

variable {α : Type*} {n : ℕ}

/-- Advance pointer along `srcList` while `lt (S h) (S j)` holds, updating running `best`. -/
private def advanceSrc (S : Fin n → α) (lt : α → α → Bool)
    (src : Array (DPEntry n)) (j : Fin n) :
    List (Fin n) → Option (ℕ × Fin n) → TimeM ℕ (List (Fin n) × Option (ℕ × Fin n))
  | [], best => pure ([], best)
  | h :: hs, best =>
    if lt (S h) (S j) then do
      TimeM.tick 1
      let hlen := (src[h.val]?.getD ⟨0, none⟩).len
      advanceSrc S lt src j hs (bestPair best hlen h)
    else
      pure (h :: hs, best)

private theorem advanceSrc_spec (S : Fin n → α) (lt : α → α → Bool)
    (src : Array (DPEntry n)) (hsrc : src.size = n) (j : Fin n)
    (xs : List (Fin n)) (best : Option (ℕ × Fin n))
    (hxs : xs.Pairwise (fun a b => lt (S a) (S b) = true))
    (hcmp : StrictCmp lt)
    (hbest : ∀ p, best = some p →
      0 < p.1 ∧ p.1 = (src[p.2.val]'(by omega)).len ∧ lt (S p.2) (S j) = true) :
    let out := advanceSrc S lt src j xs best
    let rem := out.ret.1
    let best' := out.ret.2
    ∃ taken : List (Fin n),
      xs = taken ++ rem ∧
      (∀ h ∈ taken, lt (S h) (S j) = true) ∧
      (∀ h ∈ rem, lt (S h) (S j) = false) ∧
      (∀ p, best' = some p →
        0 < p.1 ∧ p.1 = (src[p.2.val]'(by omega)).len ∧
          ((∃ q, best = some q ∧ p = q) ∨ p.2 ∈ taken)) ∧
      (∀ bl bi, best = some (bl, bi) → ∃ bl' bi', best' = some (bl', bi') ∧ bl ≤ bl') ∧
      (∀ h ∈ taken, 0 < (src[h.val]'(by omega)).len →
        ∃ bl' bi', best' = some (bl', bi') ∧ (src[h.val]'(by omega)).len ≤ bl') ∧
      out.time = taken.length := by
  induction xs generalizing best with
  | nil =>
    simp only [advanceSrc, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨[], rfl, by simp, by simp, fun p hp => ?_, fun bl bi h => ⟨bl, bi, h, le_rfl⟩,
      by simp, rfl⟩
    have := hbest p hp
    exact ⟨this.1, this.2.1, .inl ⟨p, hp, rfl⟩⟩
  | cons h hs ih =>
    rw [advanceSrc]
    cases hlt : lt (S h) (S j)
    · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      refine ⟨[], rfl, by simp, fun u hu => ?_, fun p hp => ?_,
        fun bl bi hb => ⟨bl, bi, hb, le_rfl⟩, by simp, rfl⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hlt
        · have hhu := (List.pairwise_cons.mp hxs).1 u hu'
          by_contra hnot
          have htrue : lt (S u) (S j) = true := Bool.eq_true_of_not_eq_false hnot
          have hcontra := hcmp.trans (S h) (S u) (S j) hhu htrue
          rw [hlt] at hcontra; exact Bool.false_ne_true hcontra
      · have := hbest p hp
        exact ⟨this.1, this.2.1, .inl ⟨p, hp, rfl⟩⟩
    · simp only [↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      set hlen := (src[h.val]?.getD ⟨0, none⟩).len
      have hlen_eq : hlen = (src[h.val]'(by omega)).len := by
        simp [hlen, Array.getElem?_eq_getElem (by omega : h.val < src.size)]
      have hbp := bestPair_spec
        (fun p => p.1 = (src[p.2.val]'(by omega)).len ∧ lt (S p.2) (S j) = true)
        best hlen h (fun p hp => ⟨(hbest p hp).1, (hbest p hp).2⟩)
        (fun _ => ⟨hlen_eq, hlt⟩)
      have hbp_mem : ∀ p, bestPair best hlen h = some p →
          (∃ q, best = some q ∧ p = q) ∨ p.2 = h := by
        intro p hp
        unfold bestPair at hp
        split_ifs at hp
        · cases best with
          | none => cases hp; exact .inr rfl
          | some q =>
            rcases q with ⟨bl, bi⟩
            dsimp only at hp
            split_ifs at hp <;> cases hp
            · exact .inr rfl
            · exact .inl ⟨(bl, bi), rfl, rfl⟩
        · exact .inl ⟨p, hp, rfl⟩
      have hrec := ih (bestPair best hlen h) (List.pairwise_cons.mp hxs).2 hbp.1
      obtain ⟨taken, heq, htk_lt, hrem_nlt, hrec_p, hrec_mono, hrec_tk, hrec_t⟩ := hrec
      refine ⟨h :: taken, by rw [List.cons_append, ← heq], fun u hu => ?_, hrem_nlt,
        fun p hp => ?_, fun bl bi hb => ?_, fun u hu hu_pos => ?_,
        by rw [hrec_t]; simp; omega⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hlt
        · exact htk_lt u hu'
      · obtain ⟨h1, h2, h3⟩ := hrec_p p hp
        refine ⟨h1, h2, ?_⟩
        rcases h3 with ⟨q, hq, hpq⟩ | hmem
        · subst hpq
          rcases hbp_mem p hq with ⟨q0, hq0, hpq0⟩ | hph
          · exact .inl ⟨q0, hq0, hpq0⟩
          · exact .inr (by simp [hph])
        · exact .inr (List.mem_cons_of_mem h hmem)
      · obtain ⟨bl1, bi1, h1, hle1⟩ := hbp.2.1 bl bi hb
        obtain ⟨bl2, bi2, h2, hle2⟩ := hrec_mono bl1 bi1 h1
        exact ⟨bl2, bi2, h2, le_trans hle1 hle2⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · rw [← hlen_eq] at hu_pos ⊢
          obtain ⟨bl1, bi1, h1, hle1⟩ := hbp.2.2 hu_pos
          obtain ⟨bl2, bi2, h2, hle2⟩ := hrec_mono bl1 bi1 h1
          exact ⟨bl2, bi2, h2, le_trans hle1 hle2⟩
        · exact hrec_tk u hu' hu_pos

/-- Loop sweeping `dstList` while advancing `srcList` and relaxing `dst`. -/
private def crossPartLoop (S : Fin n → α) (lt : α → α → Bool)
    (src : Array (DPEntry n)) (predTag : Bool × ℕ) :
    List (Fin n) → List (Fin n) → Option (ℕ × Fin n) → Array (DPEntry n) →
      TimeM ℕ (Array (DPEntry n))
  | [], _, _, dst => pure dst
  | j :: js, srcRem, best, dst => do
    TimeM.tick 1
    let (srcRem', best') ← advanceSrc S lt src j srcRem best
    let dst' := match best' with
      | some (bl, bi) => relaxDP dst j bl bi predTag
      | none => dst
    crossPartLoop S lt src predTag js srcRem' best' dst'

/-- Cross-part two-pointer sweep (`main.tex:355-372`): given value-sorted index lists `srcList`
(for `S_{ℓ-d}`) and `dstList` (for `S_ℓ`), updates `dst[j]` for every `j ∈ dstList` using the
best `h ∈ srcList` with `lt (S h) (S j)` in $O(|srcList| + |dstList|)$ time. -/
def crossPartSweep (S : Fin n → α) (lt : α → α → Bool)
    (srcList dstList : List (Fin n)) (src dst : Array (DPEntry n)) (predTag : Bool × ℕ) :
    TimeM ℕ (Array (DPEntry n)) :=
  crossPartLoop S lt src predTag dstList srcList none dst

private theorem crossPartLoop_size (S : Fin n → α) (lt : α → α → Bool)
    (src : Array (DPEntry n)) (predTag : Bool × ℕ) :
    ∀ (dstList srcRem : List (Fin n)) (best : Option (ℕ × Fin n)) (dst : Array (DPEntry n)),
      (crossPartLoop S lt src predTag dstList srcRem best dst).ret.size = dst.size
  | [], _, _, _ => rfl
  | j :: js, srcRem, best, dst => by
    simp only [crossPartLoop, TimeM.ret_bind]
    rw [crossPartLoop_size]
    cases (advanceSrc S lt src j srcRem best).ret.2 with
    | none => rfl
    | some p => exact relaxDP_size dst j p.1 p.2 predTag

/-- `crossPartSweep` preserves the size of `dst`. -/
theorem crossPartSweep_size (S : Fin n → α) (lt : α → α → Bool)
    (srcList dstList : List (Fin n)) (src dst : Array (DPEntry n)) (predTag : Bool × ℕ) :
    (crossPartSweep S lt srcList dstList src dst predTag).ret.size = dst.size :=
  crossPartLoop_size S lt src predTag dstList srcList none dst

private theorem crossPartLoop_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (src : Array (DPEntry n)) (hsrc : src.size = n) (predTag : Bool × ℕ)
    (allSrc : List (Fin n)) :
    ∀ (dstList srcRem : List (Fin n)) (best : Option (ℕ × Fin n)) (dst : Array (DPEntry n))
      (hdst : dst.size = n),
      dstList.Pairwise (fun a b => lt (S a) (S b) = true) →
      srcRem.Pairwise (fun a b => lt (S a) (S b) = true) →
      dstList.Nodup →
      (∃ pref, allSrc = pref ++ srcRem ∧
        (∀ j ∈ dstList, ∀ h ∈ pref, lt (S h) (S j) = true) ∧
        (∀ p, best = some p →
          0 < p.1 ∧ p.1 = (src[p.2.val]'(by omega)).len ∧ p.2 ∈ pref) ∧
        (∀ h ∈ pref, 0 < (src[h.val]'(by omega)).len →
          ∃ bl bi, best = some (bl, bi) ∧ (src[h.val]'(by omega)).len ≤ bl)) →
      let out := crossPartLoop S lt src predTag dstList srcRem best dst
      out.ret.size = n ∧
        (∀ u (hu : u < n), (∀ j ∈ dstList, j.val ≠ u) →
          out.ret[u]'(by rw [crossPartLoop_size]; omega) = dst[u]'(by omega)) ∧
        (∀ j : Fin n,
          (dst[j.val]'(by omega)).len ≤ (out.ret[j.val]'(by rw [crossPartLoop_size]; omega)).len) ∧
        (∀ j ∈ dstList,
          out.ret[j.val]'(by rw [crossPartLoop_size]; omega) = dst[j.val]'(by omega) ∨
          ∃ h ∈ allSrc, lt (S h) (S j) = true ∧ 0 < (src[h.val]'(by omega)).len ∧
            out.ret[j.val]'(by rw [crossPartLoop_size]; omega) =
              ⟨(src[h.val]'(by omega)).len + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ j ∈ dstList, ∀ h ∈ allSrc, lt (S h) (S j) = true →
          0 < (src[h.val]'(by omega)).len →
          (src[h.val]'(by omega)).len + 1 ≤
            (out.ret[j.val]'(by rw [crossPartLoop_size]; omega)).len) ∧
        out.time ≤ dstList.length + srcRem.length := by
  intro dstList
  induction dstList with
  | nil =>
    intro srcRem best dst hdst _ _ _ _
    dsimp only
    simp only [crossPartLoop, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hdst, fun _ _ _ => trivial, fun _ => le_rfl, (fun _ h => by cases h),
      (fun _ h => by cases h), Nat.zero_le _⟩
  | cons j js ih =>
    intro srcRem best dst hdst hdst_pw hsrc_pw hdst_nd ⟨pref, hall, hpref_lt, hbest_ok, hpref_max⟩
    have hj_not_js : j ∉ js := (List.nodup_cons.mp hdst_nd).1
    have hjs_nd : js.Nodup := (List.nodup_cons.mp hdst_nd).2
    have ⟨hj_js_lt, hjs_pw⟩ := List.pairwise_cons.mp hdst_pw
    have hbest_j : ∀ p, best = some p →
        0 < p.1 ∧ p.1 = (src[p.2.val]'(by omega)).len ∧ lt (S p.2) (S j) = true := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hbest_ok p hp
      exact ⟨h1, h2, hpref_lt j (by simp) p.2 h3⟩
    have hadv := advanceSrc_spec S lt src hsrc j srcRem best hsrc_pw hcmp hbest_j
    set advOut := advanceSrc S lt src j srcRem best
    set srcRem' := advOut.ret.1
    set best' := advOut.ret.2
    obtain ⟨taken, hsrc_eq, htk_lt, hrem_nlt, hbest'_ok, hbest'_mono, htk_max, hadv_t⟩ := hadv
    set dst1 := match best' with | some (bl, bi) => relaxDP dst j bl bi predTag | none => dst
    have hdst1_sz : dst1.size = n := by
      dsimp only [dst1]; cases best' with | none => exact hdst | some p => rw [relaxDP_size, hdst]
    have hdst1_ne : ∀ u (hu : u < n), u ≠ j.val →
        dst1[u]'(by omega) = dst[u]'(by omega) := by
      intro u hu hne
      cases hb' : best' with
      | none =>
        have hEq : dst1 = dst := by simp [dst1, hb']
        simp only [hEq]
      | some p =>
        have hEq : dst1 = relaxDP dst j p.1 p.2 predTag := by simp [dst1, hb']
        simp only [hEq]
        exact relaxDP_get_ne (by omega) hne
    have hdst1_j :
        (dst[j.val]'(by omega)).len ≤ (dst1[j.val]'(by omega)).len ∧
        (dst1[j.val]'(by omega) = dst[j.val]'(by omega) ∨
          ∃ h ∈ pref ++ taken, lt (S h) (S j) = true ∧ 0 < (src[h.val]'(by omega)).len ∧
            dst1[j.val]'(by omega) =
              ⟨(src[h.val]'(by omega)).len + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ h ∈ pref ++ taken, 0 < (src[h.val]'(by omega)).len →
          (src[h.val]'(by omega)).len + 1 ≤ (dst1[j.val]'(by omega)).len) := by
      cases hb' : advOut.ret.2 with
      | none =>
        have hEq : dst1 = dst := by simp [dst1, best', hb']
        simp only [hEq]
        refine ⟨le_rfl, .inl trivial, fun h hh hpos => ?_⟩
        exfalso
        rcases List.mem_append.mp hh with hp | ht
        · obtain ⟨bl, bi, hb0, _⟩ := hpref_max h hp hpos
          obtain ⟨bl', bi', hb1, _⟩ := hbest'_mono bl bi hb0
          rw [hb'] at hb1; cases hb1
        · obtain ⟨bl', bi', hb1, _⟩ := htk_max h ht hpos
          rw [hb'] at hb1; cases hb1
      | some p =>
        rcases p with ⟨bl, bi⟩
        have hEq : dst1 = relaxDP dst j bl bi predTag := by simp [dst1, best', hb']
        simp only [hEq]
        have hp_ok := hbest'_ok (bl, bi) hb'
        have hbl_eq : bl = (src[bi.val]'(by omega)).len := hp_ok.2.1
        have hbi_mem : bi ∈ pref ++ taken := by
          rcases hp_ok.2.2 with ⟨q, hq, heq⟩ | hmem
          · have hbi_q : bi = q.2 := by cases heq; rfl
            exact List.mem_append_left taken (hbi_q ▸ (hbest_ok q hq).2.2)
          · exact List.mem_append_right pref hmem
        have hbi_lt : lt (S bi) (S j) = true := by
          rcases List.mem_append.mp hbi_mem with hp | ht
          · exact hpref_lt j (by simp) bi hp
          · exact htk_lt bi ht
        have hrel := relaxDP_get_self (dst := dst) (j := j) (candLen := bl) (candPred := bi)
          (predTag := predTag) (by omega)
        refine ⟨hrel.1, ?_, fun h hh hpos => ?_⟩
        · rcases hrel.2.2 with hsame | ⟨hbl_pos, hnew⟩
          · exact .inl hsame
          · refine .inr ⟨bi, hbi_mem, hbi_lt, hbl_eq ▸ hbl_pos, ?_⟩
            rw [hnew, hbl_eq]
        · rcases List.mem_append.mp hh with hp | ht
          · obtain ⟨bl0, bi0, hb0, hle0⟩ := hpref_max h hp hpos
            obtain ⟨bl1, bi1, hb1, hle1⟩ := hbest'_mono bl0 bi0 hb0
            rw [hb'] at hb1; cases hb1
            have := hrel.2.1 (by omega)
            omega
          · obtain ⟨bl1, bi1, hb1, hle1⟩ := htk_max h ht hpos
            rw [hb'] at hb1; cases hb1
            have := hrel.2.1 (by omega)
            omega
    have hsrcRem'_pw : srcRem'.Pairwise (fun a b => lt (S a) (S b) = true) := by
      rw [hsrc_eq] at hsrc_pw
      exact (List.pairwise_append.mp hsrc_pw).2.1
    have hpref'_inv :
        ∃ pref', allSrc = pref' ++ srcRem' ∧
          (∀ j' ∈ js, ∀ h ∈ pref', lt (S h) (S j') = true) ∧
          (∀ p, best' = some p →
            0 < p.1 ∧ p.1 = (src[p.2.val]'(by omega)).len ∧ p.2 ∈ pref') ∧
          (∀ h ∈ pref', 0 < (src[h.val]'(by omega)).len →
            ∃ bl bi, best' = some (bl, bi) ∧ (src[h.val]'(by omega)).len ≤ bl) := by
      refine ⟨pref ++ taken, by rw [hall, hsrc_eq, List.append_assoc], fun j' hj' h hh => ?_,
        fun p hp => ?_, fun h hh hpos => ?_⟩
      · have hjj' : lt (S j) (S j') = true := hj_js_lt j' hj'
        rcases List.mem_append.mp hh with hp | ht
        · exact hpref_lt j' (List.mem_cons_of_mem j hj') h hp
        · exact hcmp.trans (S h) (S j) (S j') (htk_lt h ht) hjj'
      · obtain ⟨h1, h2, h3⟩ := hbest'_ok p hp
        refine ⟨h1, h2, ?_⟩
        rcases h3 with ⟨q, hq, hpq⟩ | ht
        · subst hpq; exact List.mem_append_left taken (hbest_ok p hq).2.2
        · exact List.mem_append_right pref ht
      · rcases List.mem_append.mp hh with hp | ht
        · obtain ⟨bl0, bi0, hb0, hle0⟩ := hpref_max h hp hpos
          obtain ⟨bl1, bi1, hb1, hle1⟩ := hbest'_mono bl0 bi0 hb0
          exact ⟨bl1, bi1, hb1, le_trans hle0 hle1⟩
        · exact htk_max h ht hpos
    have hrec := ih srcRem' best' dst1 hdst1_sz hjs_pw hsrcRem'_pw hjs_nd hpref'_inv
    set recOut := crossPartLoop S lt src predTag js srcRem' best' dst1
    have hout_ret :
        (crossPartLoop S lt src predTag (j :: js) srcRem best dst).ret = recOut.ret := by
      simp [crossPartLoop, advOut, srcRem', best', dst1, recOut]
    have hout_time : (crossPartLoop S lt src predTag (j :: js) srcRem best dst).time =
        1 + advOut.time + recOut.time := by
      simp [crossPartLoop, advOut, srcRem', best', dst1, recOut, Nat.add_assoc]
    dsimp only
    simp only [hout_ret, hout_time]
    have hj_unchanged : recOut.ret[j.val]'(by rw [crossPartLoop_size]; omega) =
        dst1[j.val]'(by omega) :=
      hrec.2.1 j.val j.isLt (fun j' hj' heq => hj_not_js (Fin.ext heq ▸ hj'))
    refine ⟨hrec.1, fun u hu hne => ?_, fun u => ?_, fun u hu => ?_,
      fun u hu h hh hlt hpos => ?_, ?_⟩
    · rw [hrec.2.1 u hu (fun j' hj' => hne j' (List.mem_cons_of_mem j hj')),
        hdst1_ne u hu (Ne.symm (hne j (by simp)))]
    · have hle2 := hrec.2.2.1 u
      by_cases huj : u.val = j.val
      · have : u = j := Fin.ext huj
        subst this
        exact le_trans hdst1_j.1 hle2
      · rw [hdst1_ne u.val u.isLt huj] at hle2
        exact hle2
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hj_unchanged]
        rcases hdst1_j.2.1 with hsame | ⟨h, hh, hlt, hpos, hnew⟩
        · exact .inl hsame
        · refine .inr ⟨h, ?_, hlt, hpos, hnew⟩
          rw [hall, hsrc_eq, ← List.append_assoc]
          exact List.mem_append_left srcRem' hh
      · have h1 := hrec.2.2.2.1 u hu'
        have hne : u.val ≠ j.val := fun heq => hj_not_js (Fin.ext heq ▸ hu')
        rw [hdst1_ne u.val u.isLt hne] at h1
        exact h1
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hj_unchanged]
        have hh_pref : h ∈ pref ++ taken := by
          rw [hall, hsrc_eq, ← List.append_assoc] at hh
          rcases List.mem_append.mp hh with h1 | h2
          · exact h1
          · have hf := hrem_nlt h h2
            rw [hlt] at hf; exact Bool.noConfusion hf
        exact hdst1_j.2.2 h hh_pref hpos
      · exact hrec.2.2.2.2.1 u hu' h hh hlt hpos
    · have hlen_src : srcRem.length = taken.length + srcRem'.length := by
        rw [hsrc_eq, List.length_append]
      have ht_rec : recOut.time ≤ js.length + srcRem'.length := hrec.2.2.2.2.2
      simp only [List.length_cons]
      omega

/-- Specification of `crossPartSweep` (`main.tex:355-372`): preserves array size `n` and entries
outside `dstList`, never decreases any entry, only relaxes `j ∈ dstList` using valid `h ∈ srcList`
with `lt (S h) (S j)` and `src[h].len > 0`, achieves `src[h].len + 1 ≤ dst'[j].len` for every such
pair, and runs in at most `dstList.length + srcList.length` ticks. -/
theorem crossPartSweep_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcList dstList : List (Fin n)) (src dst : Array (DPEntry n)) (predTag : Bool × ℕ)
    (hsrc : src.size = n) (hdst : dst.size = n)
    (hsrc_pw : srcList.Pairwise (fun a b => lt (S a) (S b) = true))
    (hdst_pw : dstList.Pairwise (fun a b => lt (S a) (S b) = true))
    (hdst_nd : dstList.Nodup) :
    let out := crossPartSweep S lt srcList dstList src dst predTag
    out.ret.size = n ∧
      (∀ u (hu : u < n), (∀ j ∈ dstList, j.val ≠ u) →
        out.ret[u]'(by rw [crossPartSweep_size]; omega) = dst[u]'(by omega)) ∧
      (∀ j : Fin n,
        (dst[j.val]'(by omega)).len ≤ (out.ret[j.val]'(by rw [crossPartSweep_size]; omega)).len) ∧
      (∀ j ∈ dstList,
        out.ret[j.val]'(by rw [crossPartSweep_size]; omega) = dst[j.val]'(by omega) ∨
        ∃ h ∈ srcList, lt (S h) (S j) = true ∧ 0 < (src[h.val]'(by omega)).len ∧
          out.ret[j.val]'(by rw [crossPartSweep_size]; omega) =
            ⟨(src[h.val]'(by omega)).len + 1, some (h, predTag.1, predTag.2)⟩) ∧
      (∀ j ∈ dstList, ∀ h ∈ srcList, lt (S h) (S j) = true →
        0 < (src[h.val]'(by omega)).len →
        (src[h.val]'(by omega)).len + 1 ≤
          (out.ret[j.val]'(by rw [crossPartSweep_size]; omega)).len) ∧
      out.time ≤ dstList.length + srcList.length :=
  crossPartLoop_spec S lt hcmp src hsrc predTag srcList dstList srcList none dst hdst
    hdst_pw hsrc_pw hdst_nd ⟨[], rfl, by simp, (fun _ h => by cases h), by simp⟩

end CrossPartSweep

end Papers.arxiv_1810_07422
