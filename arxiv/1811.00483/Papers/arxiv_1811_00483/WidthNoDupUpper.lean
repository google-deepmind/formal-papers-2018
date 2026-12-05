module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_00483.WidthExpTimeUpper

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# EXPTIME Upper Bounds for Non-Duplicating Pebble Width and Simulation

This module proves unconditional `EXP` membership for the non-duplicating pebble width and
multipebble simulation problems (`WidthNoDupProblem` and `KSimNoDupProblem`, Remark `rem:notdup`)
from Denis Kuperberg and Anirban Majumdar, *Computing the Width of Non-deterministic Automata*
(`arXiv:1811.00483`).

## Main definitions

* `validNoDupPebbles`, `bitsToPebbles`, `pebblesToBits`, `initPebbles`, `isValidNoDupMove`,
  `hasAcceptPebble`: bitvector encodings for non-duplicating pebble configurations.

## Main results

* `widthNoDup_mem_EXP`: `WidthNoDupProblem ∈ EXP (encPair encNFA encUnary)`.
* `ksimNoDup_mem_EXP`: `KSimNoDupProblem ∈ EXP (encPair (encPair encNFA encNFA) encUnary)`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Non-Duplicating Pebbles (`WidthNoDupProblem`, `KSimNoDupProblem`) in `EXP` -/

/-- Check that a length-`k * n` bitvector encodes `k` individual pebbles in `Option (Fin n)`
(each length-`n` block has at most one `true` bit). -/
def validNoDupPebbles (n k : ℕ) (P : List Bool) : Bool :=
  (List.range k).all fun i =>
    decide (((List.range n).countP fun q => bitAt P (i * n + q)) ≤ 1)

/-- Decode a valid length-`k * n` bitvector to `Fin k → Option (Fin n)`. -/
def bitsToPebbles (n k : ℕ) (P : List Bool) (i : Fin k) : Option (Fin n) :=
  (List.finRange n).find? fun q => bitAt P (i.val * n + q.val)

/-- Encode `f : Fin k → Option (Fin n)` as a length-`k * n` bitvector. -/
def pebblesToBits {n k : ℕ} (f : Fin k → Option (Fin n)) : List Bool :=
  (List.finRange k).flatMap fun i => (List.finRange n).map fun q => decide (f i = some q)

/-- Initial non-duplicating pebble tuple: all `k` pebbles at state `s`. -/
def initPebbles (n k s : ℕ) : List Bool :=
  (List.range k).flatMap fun _ => singletonBits n s

/-- Check whether `P'` is a valid non-duplicating `a`-move from `P` in `B`. -/
def isValidNoDupMove (B : EncNFA) (k a : ℕ) (P P' : List Bool) : Bool :=
  (List.range k).all fun i =>
    (List.range B.numStates).all fun q' =>
      !bitAt P' (i * B.numStates + q') ||
        (List.range B.numStates).any fun q =>
          bitAt P (i * B.numStates + q) && decide ((q, a, q') ∈ B.trans)

/-- Check whether any of the `k` pebbles in `P` sits on an accepting state of `B`. -/
def hasAcceptPebble (B : EncNFA) (k : ℕ) (P : List Bool) : Bool :=
  (List.range k).any fun i =>
    (List.range B.numStates).any fun q =>
      bitAt P (i * B.numStates + q) && decide (q ∈ B.accept)

private theorem length_pebblesToBits {n k : ℕ} (f : Fin k → Option (Fin n)) :
    (pebblesToBits f).length = k * n := by
  simp [pebblesToBits, List.length_flatMap]

private theorem bitAt_pebblesToBits {n k : ℕ} (f : Fin k → Option (Fin n))
    (i : Fin k) (q : Fin n) :
    bitAt (pebblesToBits f) (i.val * n + q.val) = decide (f i = some q) := by
  have hflat : ∀ (l : List (Fin k)) (g : Fin k → List Bool),
      (∀ x ∈ l, (g x).length = n) →
      ∀ (j : ℕ) (hj : j < l.length) (r : ℕ) (hr : r < n),
      (l.flatMap g)[j * n + r]? = (g l[j])[r]? := by
    intro l g hlen
    induction l with
    | nil => intro j hj; simp at hj
    | cons a l ih =>
      intro j hj r hr
      have ha : (g a).length = n := hlen a (List.mem_cons_self ..)
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem?_append_left (by omega)]
      | succ j =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem?_append_right (by rw [ha]; nlinarith)]
        have hidx : (j + 1) * n + r - (g a).length = j * n + r := by
          rw [ha, Nat.succ_mul]; omega
        rw [hidx]
        exact ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx)) j (by simpa using hj) r hr
  have hget := hflat (List.finRange k)
    (fun x => (List.finRange n).map fun y => decide (f x = some y))
    (fun _ _ => by simp) i.val (by simp) q.val q.isLt
  rw [bitAt_eq_getD, List.getD_eq_getElem?_getD, pebblesToBits, hget,
    List.getElem?_eq_getElem (by simp), List.getElem_map]
  simp [List.getElem_finRange]

private theorem validNoDupPebbles_pebblesToBits {n k : ℕ} (f : Fin k → Option (Fin n)) :
    validNoDupPebbles n k (pebblesToBits f) = true := by
  simp only [validNoDupPebbles, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have hcard : ((List.range n).countP fun q => bitAt (pebblesToBits f) (i * n + q)) ≤ 1 := by
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.range n).filter fun q => bitAt (pebblesToBits f) (i * n + q)).Nodup :=
      (List.nodup_range).filter _
    have hsub : ∀ q₁ q₂,
        q₁ ∈ (List.range n).filter (fun q => bitAt (pebblesToBits f) (i * n + q)) →
        q₂ ∈ (List.range n).filter (fun q => bitAt (pebblesToBits f) (i * n + q)) → q₁ = q₂ := by
      intro q₁ q₂ h1 h2
      obtain ⟨hq1, hb1⟩ := List.mem_filter.1 h1
      obtain ⟨hq2, hb2⟩ := List.mem_filter.1 h2
      have h1lt := List.mem_range.1 hq1
      have h2lt := List.mem_range.1 hq2
      rw [bitAt_pebblesToBits f ⟨i, hi⟩ ⟨q₁, h1lt⟩, decide_eq_true_eq] at hb1
      rw [bitAt_pebblesToBits f ⟨i, hi⟩ ⟨q₂, h2lt⟩, decide_eq_true_eq] at hb2
      have := Option.some.inj (hb1.symm.trans hb2)
      exact congrArg Fin.val this
    cases hflt : (List.range n).filter (fun q => bitAt (pebblesToBits f) (i * n + q)) with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t' =>
        have hab : a = b := hsub a b (hflt ▸ List.mem_cons_self ..)
          (hflt ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [hflt, List.nodup_cons] at hnodup
        exact absurd (hab ▸ List.mem_cons_self ..) hnodup.1
  exact hcard

private theorem bitsToPebbles_eq_some_iff {n k : ℕ} {P : List Bool}
    (hv : validNoDupPebbles n k P = true) (i : Fin k) (q : Fin n) :
    bitsToPebbles n k P i = some q ↔ bitAt P (i.val * n + q.val) = true := by
  simp only [validNoDupPebbles, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hv
  have hcnt := hv i.val i.isLt
  have huniq : ∀ q₁ q₂ : Fin n, bitAt P (i.val * n + q₁.val) = true →
      bitAt P (i.val * n + q₂.val) = true → q₁ = q₂ := by
    intro q₁ q₂ h1 h2
    by_contra hne
    have hvalne : q₁.val ≠ q₂.val := fun h => hne (Fin.ext h)
    have h1m : q₁.val ∈ (List.range n).filter (fun r => bitAt P (i.val * n + r)) :=
      List.mem_filter.2 ⟨List.mem_range.2 q₁.isLt, h1⟩
    have h2m : q₂.val ∈ (List.range n).filter (fun r => bitAt P (i.val * n + r)) :=
      List.mem_filter.2 ⟨List.mem_range.2 q₂.isLt, h2⟩
    have hle : 2 ≤ ((List.range n).filter (fun r => bitAt P (i.val * n + r))).length := by
      have hcard : ({q₁.val, q₂.val} : Finset ℕ).card ≤
          ((List.range n).filter (fun r => bitAt P (i.val * n + r))).toFinset.card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact List.mem_toFinset.2 ‹_›
      rw [Finset.card_pair hvalne] at hcard
      exact hcard.trans (List.toFinset_card_le _)
    rw [List.countP_eq_length_filter] at hcnt
    omega
  constructor
  · intro hfind
    exact List.find?_some (p := fun r : Fin n => bitAt P (i.val * n + r.val)) hfind
  · intro hbit
    unfold bitsToPebbles
    cases hf : (List.finRange n).find? (fun r => bitAt P (i.val * n + r.val)) with
    | none =>
      have := List.find?_eq_none.1 hf q (List.mem_finRange q)
      simp [hbit] at this
    | some r =>
      have hr := List.find?_some hf
      rw [huniq r q hr hbit]

private theorem bitsToPebbles_pebblesToBits {n k : ℕ} (f : Fin k → Option (Fin n)) :
    bitsToPebbles n k (pebblesToBits f) = f := by
  funext i
  cases hfi : f i with
  | none =>
    cases hf : bitsToPebbles n k (pebblesToBits f) i with
    | none => rfl
    | some q =>
      have hb := (bitsToPebbles_eq_some_iff (validNoDupPebbles_pebblesToBits f) i q).1 hf
      rw [bitAt_pebblesToBits, hfi] at hb
      simp at hb
  | some q =>
    exact (bitsToPebbles_eq_some_iff (validNoDupPebbles_pebblesToBits f) i q).2
      (by simp [bitAt_pebblesToBits, hfi])

private theorem initPebbles_eq_pebblesToBits {n k s : ℕ} (hs : s < n) :
    initPebbles n k s = pebblesToBits (fun _ : Fin k => some ⟨s, hs⟩) := by
  have hsing : singletonBits n s = (List.finRange n).map (fun q => decide ((⟨s, hs⟩ : Fin n) =
    q)) := by
    apply List.ext_getElem
    · simp [length_singletonBits]
    · intro i hi1 hi2
      have hi : i < n := by simpa [length_singletonBits] using hi1
      have h1 : bitAt (singletonBits n s) i = (singletonBits n s)[i] := by
        rw [bitAt_eq_getD, List.getD_eq_getElem _ _ hi1]
      have h2 : (singletonBits n s)[i] = true ↔ (⟨i, hi⟩ : Fin n) = ⟨s, hs⟩ := by
        rw [← h1, bitAt_eq_getD, ← mem_bitsToFinset_iff (i := ⟨i, hi⟩),
          bitsToFinset_singletonBits hs, Finset.mem_singleton]
      simp only [List.getElem_map, List.getElem_finRange]
      cases hb : (singletonBits n s)[i]
      · have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨s, hs⟩ := fun h => by
          have := h2.2 h; rw [hb] at this; exact Bool.false_ne_true this
        exact (decide_eq_false (Ne.symm hne)).symm
      · have heq := h2.1 hb
        exact (decide_eq_true heq.symm).symm
  simp only [initPebbles, pebblesToBits, hsing, Option.some.injEq]
  have hrange : ∀ m, (List.range m).flatMap (fun _ =>
      (List.finRange n).map (fun q => decide ((⟨s, hs⟩ : Fin n) = q))) =
      (List.finRange m).flatMap (fun _ =>
      (List.finRange n).map (fun q => decide ((⟨s, hs⟩ : Fin n) = q))) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
      congr 1
      rw [List.flatMap_map]
  exact hrange k

private theorem hasAcceptPebble_eq_true_iff {B : EncNFA} (hwf : B.WellFormed) {k : ℕ}
    {P : List Bool} (hv : validNoDupPebbles B.numStates k P = true) :
    hasAcceptPebble B k P = true ↔
      ∃ i : Fin k, ∃ q ∈ (B.toFinAutomaton hwf).accept, bitsToPebbles B.numStates k P i =
        some q := by
  simp only [hasAcceptPebble, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    EncNFA.mem_toFinAutomaton_accept]
  constructor
  · rintro ⟨i, hi, q, hq, hbit, hacc⟩
    exact ⟨⟨i, hi⟩, ⟨q, hq⟩, hacc, (bitsToPebbles_eq_some_iff hv ⟨i, hi⟩ ⟨q, hq⟩).2 hbit⟩
  · rintro ⟨i, q, hacc, hfind⟩
    exact ⟨i.val, i.isLt, q.val, q.isLt, (bitsToPebbles_eq_some_iff hv i q).1 hfind, hacc⟩

private theorem isValidNoDupMove_eq_true_iff {B : EncNFA} (hwf : B.WellFormed) {k : ℕ}
    (a : Fin B.numAlpha) {P P' : List Bool}
    (hv : validNoDupPebbles B.numStates k P = true)
    (hv' : validNoDupPebbles B.numStates k P' = true) :
    isValidNoDupMove B k a.val P P' = true ↔
      ∀ (i : Fin k) (q' : Fin B.numStates),
        bitsToPebbles B.numStates k P' i = some q' →
        ∃ q, bitsToPebbles B.numStates k P i = some q ∧ q' ∈ (B.toFinAutomaton hwf).step q a := by
  simp only [isValidNoDupMove, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, EncNFA.mem_toFinAutomaton_step]
  constructor
  · intro hall i q' hq'
    have hbit' := (bitsToPebbles_eq_some_iff hv' i q').1 hq'
    rcases hall i.val i.isLt q'.val q'.isLt with hf | ⟨q, hq, hbit, htr⟩
    · simp [hbit'] at hf
    · exact ⟨⟨q, hq⟩, (bitsToPebbles_eq_some_iff hv i ⟨q, hq⟩).2 hbit, htr⟩
  · intro hall i hi q' hq'
    cases hb : bitAt P' (i * B.numStates + q')
    · exact Or.inl rfl
    · obtain ⟨q, hqP, htr⟩ := hall ⟨i, hi⟩ ⟨q', hq'⟩
        ((bitsToPebbles_eq_some_iff hv' ⟨i, hi⟩ ⟨q', hq'⟩).2 hb)
      exact Or.inr ⟨q.val, q.isLt, (bitsToPebbles_eq_some_iff hv ⟨i, hi⟩ q).1 hqP, htr⟩

private theorem computableInPolyTime_validNoDupPebbles :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => validNoDupPebbles p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBool := by
  unfold validNoDupPebbles
  let encP := encPair (encPair encUnary encUnary) encBits
  let encP1 := encPair encP encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) encP encBits := .snd _ _
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hk) ?_
  have hcnt : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List Bool) × ℕ =>
        (List.range r.1.1.1).countP fun q => bitAt r.1.2 (r.2 * r.1.1.1 + q))
      encP1 encUnary := by
    refine ComputableInPolyTime.countPWithInput
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst encP encUnary))) ?_
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encP1 encUnary))
        ((hn.comp (ComputableInPolyTime.fst encP encUnary)).comp
          (ComputableInPolyTime.fst encP1 encUnary)))
      (ComputableInPolyTime.snd encP1 encUnary)
    exact computableInPolyTime_bitAt
      ((hP.comp (ComputableInPolyTime.fst encP encUnary)).comp
        (ComputableInPolyTime.fst encP1 encUnary)) hidx
  exact ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp hcnt) (.const 1)

private theorem computableInPolyTime_hasAcceptPebble :
    ComputableInPolyTime (fun p : (EncNFA × ℕ) × List Bool => hasAcceptPebble p.1.1 p.1.2 p.2)
      (encPair (encPair encNFA encUnary) encBits) encBool := by
  unfold hasAcceptPebble
  let encP := encPair (encPair encNFA encUnary) encBits
  let encP1 := encPair encP encUnary
  have hB : ComputableInPolyTime (fun p : (EncNFA × ℕ) × List Bool => p.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hk : ComputableInPolyTime (fun p : (EncNFA × ℕ) × List Bool => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hP : ComputableInPolyTime (fun p : (EncNFA × ℕ) × List Bool => p.2) encP encBits := .snd _ _
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hk) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp
      (computableInPolyTime_encNFANumStates.comp
        (hB.comp (ComputableInPolyTime.fst encP encUnary)))) ?_
  have hidx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encP1 encUnary))
      (computableInPolyTime_encNFANumStates.comp
        ((hB.comp (ComputableInPolyTime.fst encP encUnary)).comp
          (ComputableInPolyTime.fst encP1 encUnary))))
    (ComputableInPolyTime.snd encP1 encUnary)
  have hb := computableInPolyTime_bitAt
    ((hP.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encP1 encUnary)) hidx
  have ha := ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFAAccept.comp
      ((hB.comp (ComputableInPolyTime.fst encP encUnary)).comp
        (ComputableInPolyTime.fst encP1 encUnary)))
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP1 encUnary))
  exact ComputableInPolyTime.bool_and.comp (hb.prod ha)

private theorem computableInPolyTime_isValidNoDupMove :
    ComputableInPolyTime
      (fun p : ((EncNFA × ℕ) × ℕ) × (List Bool × List Bool) =>
        isValidNoDupMove p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNFA encUnary) encUnary) (encPair encBits encBits)) encBool := by
  unfold isValidNoDupMove
  let encP := encPair (encPair (encPair encNFA encUnary) encUnary) (encPair encBits encBits)
  let encP1 := encPair encP encUnary
  let encP2 := encPair encP1 encUnary
  have hB : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hk : ComputableInPolyTime (fun p : _ => p.1.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have ha : ComputableInPolyTime (fun p : _ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hPb : ComputableInPolyTime (fun p : _ => p.2.1) encP encBits :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hPb' : ComputableInPolyTime (fun p : _ => p.2.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hk) ?_
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp
      (computableInPolyTime_encNFANumStates.comp
        (hB.comp (ComputableInPolyTime.fst encP encUnary)))) ?_
  have hns2 := computableInPolyTime_encNFANumStates.comp
    ((hB.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encP1 encUnary))
  have hidx' := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encP1 encUnary))
      hns2)
    (ComputableInPolyTime.snd encP1 encUnary)
  have hnot := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_bitAt
      ((hPb'.comp (ComputableInPolyTime.fst encP encUnary)).comp
        (ComputableInPolyTime.fst encP1 encUnary)) hidx')
  have hany : ComputableInPolyTime
      (fun r : ((((EncNFA × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ =>
        (List.range r.1.1.1.1.1.numStates).any fun q =>
          bitAt r.1.1.2.1 (r.1.2 * r.1.1.1.1.1.numStates + q) &&
          decide ((q, r.1.1.1.2, r.2) ∈ r.1.1.1.1.1.trans))
      encP2 encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hns2) ?_
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (((ComputableInPolyTime.snd encP encUnary).comp
          (ComputableInPolyTime.fst encP1 encUnary)).comp
          (ComputableInPolyTime.fst encP2 encUnary))
        (hns2.comp (ComputableInPolyTime.fst encP2 encUnary)))
      (ComputableInPolyTime.snd encP2 encUnary)
    have hb := computableInPolyTime_bitAt
      (((hPb.comp (ComputableInPolyTime.fst encP encUnary)).comp
        (ComputableInPolyTime.fst encP1 encUnary)).comp
          (ComputableInPolyTime.fst encP2 encUnary)) hidx
    have htr :=
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP2 encUnary)).prod
        ((ComputableInPolyTime.unary_to_binary.comp
          (((ha.comp (ComputableInPolyTime.fst encP encUnary)).comp
            (ComputableInPolyTime.fst encP1 encUnary)).comp
              (ComputableInPolyTime.fst encP2 encUnary))).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encP1 encUnary).comp
              (ComputableInPolyTime.fst encP2 encUnary))))
    have hm := ComputableInPolyTime.decide_mem
      (computableInPolyTime_encNFATrans.comp
        (((hB.comp (ComputableInPolyTime.fst encP encUnary)).comp
          (ComputableInPolyTime.fst encP1 encUnary)).comp
            (ComputableInPolyTime.fst encP2 encUnary))) htr
    exact ComputableInPolyTime.bool_and.comp (hb.prod hm)
  exact ComputableInPolyTime.bool_or' hnot hany

private theorem computableInPolyTime_initPebbles {α : Type} {encIn : α ↪ List Bool}
    {n k s : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => initPebbles (n x) (k x) (s x)) encIn encBits := by
  unfold initPebbles
  exact ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hk)
    (computableInPolyTime_singletonBits
      (hn.comp (ComputableInPolyTime.fst encIn encUnary))
      (hs.comp (ComputableInPolyTime.fst encIn encUnary)))

private def widthNoDupGood (param : (EncNFA × ℕ) × List (List Bool))
    (M : List (List Bool × List Bool)) (pos : List Bool × List Bool) : Bool :=
  (hasAcceptBit param.1.1 pos.1 && !hasAcceptPebble param.1.1 param.1.2 pos.2) ||
    (List.range param.1.1.numAlpha).any fun a =>
      let R' := stepBits param.1.1 pos.1 a
      param.2.all fun P' =>
        !isValidNoDupMove param.1.1 param.1.2 a pos.2 P' || decide ((R', P') ∈ M)

private def widthNoDupDecidePadded (p : (EncNFA × ℕ) × ℕ) : Bool :=
  if !p.1.1.wellFormedBool then false
  else
    let allR := Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)
    let allP := (Cslib.BitString.enumList (cappedEnum (p.1.2 * p.1.1.numStates) p.2)).filter
      (validNoDupPebbles p.1.1.numStates p.1.2)
    let allPos := allR.flatMap fun R => allP.map fun P => (R, P)
    let bad := filterFixpoint widthNoDupGood (p.1, allP) allPos []
    !decide ((singletonBits p.1.1.numStates p.1.1.start,
      initPebbles p.1.1.numStates p.1.2 p.1.1.start) ∈ bad)

private theorem widthNoDupDecidePadded_two_pow_iff (A : EncNFA) (k : ℕ) :
    widthNoDupDecidePadded ((A, k), 2 ^ (A.numStates + k * A.numStates)) = true ↔
      (A, k) ∈ WidthNoDupProblem := by
  rw [mem_widthNoDupProblem_iff]
  unfold widthNoDupDecidePadded
  by_cases hwf : A.WellFormed
  · have hwfB := A.wellFormedBool_eq_true_iff.2 hwf
    have hle1 : 2 ^ A.numStates ≤ 2 ^ (A.numStates + k * A.numStates) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have hle2 : 2 ^ (k * A.numStates) ≤ 2 ^ (A.numStates + k * A.numStates) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    simp only [hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      cappedEnum_eq_of_le hle1, cappedEnum_eq_of_le hle2, Bool.not_eq_true',
      decide_eq_false_iff_not]
    set allR := Cslib.BitString.enumList A.numStates
    set allP := (Cslib.BitString.enumList (k * A.numStates)).filter
      (validNoDupPebbles A.numStates k)
    set allPos := allR.flatMap fun R => allP.map fun P => (R, P)
    set bad := filterFixpoint widthNoDupGood ((A, k), allP) allPos []
    set sR := singletonBits A.numStates A.start
    set sP := initPebbles A.numStates k A.start
    have hmono : ∀ M₁ M₂ pos, (∀ y ∈ M₁, y ∈ M₂) →
        widthNoDupGood ((A, k), allP) M₁ pos = true →
        widthNoDupGood ((A, k), allP) M₂ pos = true := by
      intro M₁ M₂ pos hsub hg
      simp only [widthNoDupGood, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hg ⊢
      rcases hg with h1 | ⟨a, ha, hall⟩
      · exact Or.inl h1
      · refine Or.inr ⟨a, ha, fun P' hP' => ?_⟩
        rcases hall P' hP' with hv | hm
        · exact Or.inl hv
        · exact Or.inr (hsub _ hm)
    have hfp := filterFixpoint_lfp_mem_iff (U := allPos) hmono
    have hmem_allP : ∀ P, P ∈ allP ↔
        P.length = k * A.numStates ∧ validNoDupPebbles A.numStates k P = true := by
      intro P; simp [allP]
    have hmem_allPos : ∀ R P, (R, P) ∈ allPos ↔
        R.length = A.numStates ∧ P.length = k * A.numStates ∧
          validNoDupPebbles A.numStates k P = true := by
      intro R P
      simp only [allPos, allR, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
        exists_eq_right_right, mem_enumList_iff_length, hmem_allP]
    have hsP_eq : sP = pebblesToBits (fun _ : Fin k => some ⟨A.start, hwf.start_lt⟩) :=
      initPebbles_eq_pebblesToBits hwf.start_lt
    have hstep_eval : ∀ (R : List Bool) (a : Fin A.numAlpha),
        (↑(bitsToFinset A.numStates (stepBits A R a.val)) : Set (Fin A.numStates)) =
          (A.toFinAutomaton hwf).stepSet (↑(bitsToFinset A.numStates R)) a :=
      coe_bitsToFinset_stepBits hwf
    constructor
    · intro hnot
      refine ⟨hwf, ?_⟩
      have hstep_good : ∀ R P, (R, P) ∈ allPos → (R, P) ∉ bad → ∀ a : Fin A.numAlpha,
          ∃ P', (stepBits A R a.val, P') ∈ allPos ∧ (stepBits A R a.val, P') ∉ bad ∧
            isValidNoDupMove A k a.val P P' = true := by
        intro R P hRP hnb a
        by_contra hno; push Not at hno
        refine hnb ((hfp (R, P)).2 ⟨hRP, ?_⟩)
        simp only [widthNoDupGood, Bool.or_eq_true, List.any_eq_true, List.mem_range,
          List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        refine Or.inr ⟨a.val, a.isLt, fun P' hP' => ?_⟩
        cases hv : isValidNoDupMove A k a.val P P'
        · exact Or.inl rfl
        · right
          have hmem' : (stepBits A R a.val, P') ∈ allPos := by
            rw [hmem_allPos]
            obtain ⟨hPl, hPv⟩ := (hmem_allP P').1 hP'
            exact ⟨length_stepBits _ _ _, hPl, hPv⟩
          by_contra hnb'; exact hno P' hmem' hnb' hv
      let chooseNext (p : List Bool × List Bool) (a : Fin A.numAlpha) : List Bool × List Bool :=
        if h : p ∈ allPos ∧ p ∉ bad then
          (stepBits A p.1 a.val, (hstep_good p.1 p.2 h.1 h.2 a).choose)
        else p
      let run (u : List (Fin A.numAlpha)) : List Bool × List Bool := u.foldl chooseNext (sR, sP)
      have hrun : ∀ u, run u ∈ allPos ∧ run u ∉ bad ∧
          (↑(bitsToFinset A.numStates (run u).1) : Set (Fin A.numStates)) =
            (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u := by
        intro u
        induction u using List.reverseRecOn with
        | nil =>
          refine ⟨(hmem_allPos sR sP).2 ⟨length_singletonBits _ _,
            by rw [hsP_eq]; exact length_pebblesToBits _,
            by rw [hsP_eq]; exact validNoDupPebbles_pebblesToBits _⟩, hnot, ?_⟩
          dsimp only [run, List.foldl_nil, sR]
          rw [bitsToFinset_singletonBits hwf.start_lt, PointedNA.evalFrom_nil,
            EncNFA.toFinAutomaton_start]; simp
        | append_singleton u a ih =>
          obtain ⟨hmem, hnb, hR⟩ := ih
          have hfold : run (u ++ [a]) = chooseNext (run u) a := by simp [run]
          have hch : chooseNext (run u) a =
              (stepBits A (run u).1 a.val, (hstep_good (run u).1 (run u).2 hmem hnb a).choose) := by
            dsimp only [chooseNext]; split_ifs with h
            · rfl
            · exact absurd ⟨hmem, hnb⟩ h
          rw [hfold, hch]
          have hspec := (hstep_good (run u).1 (run u).2 hmem hnb a).choose_spec
          refine ⟨hspec.1, hspec.2.1, ?_⟩
          dsimp only
          rw [hstep_eval, hR, PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
      refine FinAutomaton.widthNoDupLe_iff.2
        ⟨fun u => bitsToPebbles A.numStates k (run u).2,
          FinAutomaton.isWidthNoDupWinning_iff.2 ⟨?_, ?_, ?_⟩⟩
      · intro i
        simp only [run, List.foldl_nil, hsP_eq, bitsToPebbles_pebblesToBits,
          EncNFA.toFinAutomaton_start]
      · intro u a i q' hq'
        obtain ⟨hmem, hnb, _⟩ := hrun u
        have hfold : run (u ++ [a]) = chooseNext (run u) a := by simp [run]
        have hch : chooseNext (run u) a =
            (stepBits A (run u).1 a.val, (hstep_good (run u).1 (run u).2 hmem hnb a).choose) := by
          dsimp only [chooseNext]; split_ifs with h
          · rfl
          · exact absurd ⟨hmem, hnb⟩ h
        rw [hfold, hch] at hq'
        have hspec := (hstep_good (run u).1 (run u).2 hmem hnb a).choose_spec
        have hv1 := ((hmem_allPos _ _).1 hmem).2.2
        have hv2 := ((hmem_allPos _ _).1 hspec.1).2.2
        exact (isValidNoDupMove_eq_true_iff hwf a hv1 hv2).1 hspec.2.2 i q' hq'
      · intro u hu
        obtain ⟨hmem, hnb, hR⟩ := hrun u
        obtain ⟨q, hqF, hqReach⟩ := FinAutomaton.mem_language_iff.1 hu
        have hAccR : hasAcceptBit A (run u).1 = true :=
          (hasAcceptBit_eq_true_iff hwf).2 ⟨q, by rwa [← Finset.mem_coe, hR], hqF⟩
        have hAccP : hasAcceptPebble A k (run u).2 = true := by
          by_contra hf
          have hf' : hasAcceptPebble A k (run u).2 = false := by
            cases h : hasAcceptPebble A k (run u).2 <;> simp_all
          exact hnb ((hfp (run u)).2 ⟨hmem, by simp [widthNoDupGood, hAccR, hf']⟩)
        exact (hasAcceptPebble_eq_true_iff hwf ((hmem_allPos _ _).1 hmem).2.2).1 hAccP
    · rintro ⟨_, hW⟩ hmem
      obtain ⟨σ, hwin⟩ := FinAutomaton.widthNoDupLe_iff.1 hW
      obtain ⟨h0, hstep, hacc⟩ := FinAutomaton.isWidthNoDupWinning_iff.1 hwin
      let P (pos : List Bool × List Bool) : Prop :=
        ¬∃ u : List (Fin A.numAlpha),
          validNoDupPebbles A.numStates k pos.2 = true ∧
          (↑(bitsToFinset A.numStates pos.1) : Set (Fin A.numStates)) =
            (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u ∧
          bitsToPebbles A.numStates k pos.2 = σ u
      have hP : ∀ pos ∈ bad, P pos := by
        refine filterFixpoint_lfp_le fun M pos hM _ hgood ⟨u, hvP, hR, hPb⟩ => ?_
        simp only [widthNoDupGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq] at hgood
        rcases hgood with ⟨hAccR, hNoAccP⟩ | ⟨a, ha, hall⟩
        · obtain ⟨q, hqR, hqF⟩ := (hasAcceptBit_eq_true_iff hwf).1 hAccR
          have huL : u ∈ (A.toFinAutomaton hwf).language :=
            FinAutomaton.mem_language_iff.2 ⟨q, hqF, hR ▸ Finset.mem_coe.2 hqR⟩
          obtain ⟨i, q', hq'F, hq'σ⟩ := hacc u huL
          have : hasAcceptPebble A k pos.2 = true :=
            (hasAcceptPebble_eq_true_iff hwf hvP).2 ⟨i, q', hq'F, by rw [hPb, hq'σ]⟩
          simp [this] at hNoAccP
        · let a' : Fin A.numAlpha := ⟨a, ha⟩
          let P' := pebblesToBits (σ (u ++ [a']))
          have hP'mem : P' ∈ allP := (hmem_allP P').2
            ⟨length_pebblesToBits _, validNoDupPebbles_pebblesToBits _⟩
          rcases hall P' hP'mem with hv | hstepM
          · have hvalid : isValidNoDupMove A k a pos.2 P' = true :=
              (isValidNoDupMove_eq_true_iff hwf a' hvP (validNoDupPebbles_pebblesToBits _)).2
                fun i q' hq' => by
                  rw [bitsToPebbles_pebblesToBits] at hq'
                  obtain ⟨q, hq, hqq'⟩ := hstep u a' i q' hq'
                  exact ⟨q, by rw [hPb, hq], hqq'⟩
            simp [hvalid] at hv
          · exact hM _ hstepM ⟨u ++ [a'], validNoDupPebbles_pebblesToBits _, by
              rw [hstep_eval pos.1 a', hR, PointedNA.evalFrom_append, PointedNA.evalFrom_singleton],
              bitsToPebbles_pebblesToBits _⟩
      exact hP _ hmem ⟨[], by rw [hsP_eq]; exact validNoDupPebbles_pebblesToBits _,
        by rw [bitsToFinset_singletonBits hwf.start_lt, PointedNA.evalFrom_nil,
            EncNFA.toFinAutomaton_start]; simp,
        by funext i; rw [hsP_eq, bitsToPebbles_pebblesToBits, h0 i, EncNFA.toFinAutomaton_start]⟩
  · have hwfF : A.wellFormedBool = false := by
      cases h : A.wellFormedBool <;> [rfl; exact absurd (A.wellFormedBool_eq_true_iff.1 h) hwf]
    simp [hwfF, hwf]

/-- **EXPTIME upper bound for Non-Duplicating Pebble Width (`arXiv:1811.00483`, Remark
`rem:notdup`)**: `WidthNoDupProblem ∈ EXP (encPair encNFA encUnary)`. -/
theorem widthNoDup_mem_EXP : WidthNoDupProblem ∈ EXP (encPair encNFA encUnary) := by
  have hdec : ComputableInPolyTime widthNoDupDecidePadded
      (encPair (encPair encNFA encUnary) encUnary) encBool := by
    unfold widthNoDupDecidePadded
    let encIn := encPair (encPair encNFA encUnary) encUnary
    have hA : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.1) encIn encNFA :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hk : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.2) encIn encUnary :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hN : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.2) encIn encUnary := .snd _ _
    have hns := computableInPolyTime_encNFANumStates.comp hA
    have hNle : ∀ p : (EncNFA × ℕ) × ℕ, p.2 ≤ (encIn p).length := fun p => by
      simp only [encIn, encPair_apply, encUnary_apply, List.length_append, List.length_replicate]
      omega
    have hallR := computableInPolyTime_cappedEnumList hns hN hNle
    have hallP : ComputableInPolyTime
        (fun p : (EncNFA × ℕ) × ℕ =>
          (Cslib.BitString.enumList (cappedEnum (p.1.2 * p.1.1.numStates) p.2)).filter
            (validNoDupPebbles p.1.1.numStates p.1.2))
        encIn (encList encBits) := by
      refine ComputableInPolyTime.filterWithInput
        (computableInPolyTime_cappedEnumList (ComputableInPolyTime.unary_mul' hk hns) hN hNle) ?_
      exact computableInPolyTime_validNoDupPebbles.comp
        (((hns.comp (ComputableInPolyTime.fst encIn encBits)).prod
          (hk.comp (ComputableInPolyTime.fst encIn encBits))).prod
          (ComputableInPolyTime.snd encIn encBits))
    have hallPos : ComputableInPolyTime
        (fun p : (EncNFA × ℕ) × ℕ =>
          (Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).flatMap fun R =>
            ((Cslib.BitString.enumList (cappedEnum (p.1.2 * p.1.1.numStates) p.2)).filter
              (validNoDupPebbles p.1.1.numStates p.1.2)).map fun P => (R, P))
        encIn (encList (encPair encBits encBits)) := by
      refine ComputableInPolyTime.flatMapWithInput hallR ?_
      refine ComputableInPolyTime.mapWithInput
        (hallP.comp (ComputableInPolyTime.fst encIn encBits)) ?_
      exact ((ComputableInPolyTime.snd encIn encBits).comp
        (ComputableInPolyTime.fst (encPair encIn encBits) encBits)).prod
        (ComputableInPolyTime.snd (encPair encIn encBits) encBits)
    have hgood : ComputableInPolyTime
        (fun q : (((EncNFA × ℕ) × List (List Bool)) × List (List Bool × List Bool)) ×
            (List Bool × List Bool) => widthNoDupGood q.1.1 q.1.2 q.2)
        (encPair (encPair (encPair (encPair encNFA encUnary) (encList encBits))
          (encList (encPair encBits encBits))) (encPair encBits encBits)) encBool := by
      unfold widthNoDupGood
      let encQ := encPair (encPair (encPair (encPair encNFA encUnary) (encList encBits))
        (encList (encPair encBits encBits))) (encPair encBits encBits)
      let encQ1 := encPair encQ encUnary
      have hqA : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encNFA :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      have hqk : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ encUnary :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      have hqAllP : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ (encList encBits) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      have hqM : ComputableInPolyTime (fun q : _ => q.1.2)
          encQ (encList (encPair encBits encBits)) :=
        (ComputableInPolyTime.snd _ _).comp (.fst _ _)
      have hqR : ComputableInPolyTime (fun q : _ => q.2.1) encQ encBits :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      have hqP : ComputableInPolyTime (fun q : _ => q.2.2) encQ encBits :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have h1 := ComputableInPolyTime.bool_and.comp
        ((computableInPolyTime_hasAcceptBit.comp (hqA.prod hqR)).prod
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_hasAcceptPebble.comp ((hqA.prod hqk).prod hqP))))
      have h2 : ComputableInPolyTime
          (fun q : _ => (List.range q.1.1.1.1.numAlpha).any fun a =>
            q.1.1.2.all fun P' =>
              !isValidNoDupMove q.1.1.1.1 q.1.1.1.2 a q.2.2 P' ||
                decide ((stepBits q.1.1.1.1 q.2.1 a, P') ∈ q.1.2))
          encQ encBool := by
        refine ComputableInPolyTime.anyWithInput
          (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hqA)) ?_
        refine ComputableInPolyTime.allWithInput
          (hqAllP.comp (ComputableInPolyTime.fst encQ encUnary)) ?_
        have hv := ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_isValidNoDupMove.comp
            (((((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encBits)).prod
              ((hqk.comp (ComputableInPolyTime.fst encQ encUnary)).comp
                (ComputableInPolyTime.fst encQ1 encBits))).prod
              ((ComputableInPolyTime.snd encQ encUnary).comp
                (ComputableInPolyTime.fst encQ1 encBits))).prod
              (((hqP.comp (ComputableInPolyTime.fst encQ encUnary)).comp
                (ComputableInPolyTime.fst encQ1 encBits)).prod
                (ComputableInPolyTime.snd encQ1 encBits))))
        have hR' := computableInPolyTime_stepBits.comp
          ((((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encBits)).prod
            ((hqR.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encBits))).prod
            ((ComputableInPolyTime.snd encQ encUnary).comp
              (ComputableInPolyTime.fst encQ1 encBits)))
        have hm := ComputableInPolyTime.decide_mem
          ((hqM.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encBits))
          (hR'.prod (ComputableInPolyTime.snd encQ1 encBits))
        exact ComputableInPolyTime.bool_or' hv hm
      exact ComputableInPolyTime.bool_or' h1 h2
    have hbad := computableInPolyTime_filterFixpoint ((hA.prod hk).prod hallP) hallPos (.const [])
      (fun _ => List.nil_sublist _) hgood
    have hinit :=
      (computableInPolyTime_singletonBits hns (computableInPolyTime_encNFAStart.comp hA)).prod
        (computableInPolyTime_initPebbles hns hk (computableInPolyTime_encNFAStart.comp hA))
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp (computableInPolyTime_encNFAWellFormedBool.comp hA))
      (.const false)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hbad hinit))
  have hL : ComputableInPolyTime (fun p : EncNFA × ℕ => p.1.numStates + p.2 * p.1.numStates)
      (encPair encNFA encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (computableInPolyTime_encNFANumStates.comp (.fst _ _))
      (ComputableInPolyTime.unary_mul' (.snd _ _)
        (computableInPolyTime_encNFANumStates.comp (.fst _ _)))
  have hset : WidthNoDupProblem =
      {p | widthNoDupDecidePadded (p, 2 ^ (p.1.numStates + p.2 * p.1.numStates)) = true} := by
    ext ⟨A, k⟩
    exact (widthNoDupDecidePadded_two_pow_iff A k).symm
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad hdec hL

private def ksimNoDupGood (param : ((EncNFA × EncNFA) × ℕ) × List (List Bool))
    (M : List (ℕ × List Bool)) (pos : ℕ × List Bool) : Bool :=
  (decide (pos.1 ∈ param.1.1.1.accept) && !hasAcceptPebble param.1.1.2 param.1.2 pos.2) ||
    (List.range param.1.1.1.numAlpha).any fun a =>
      (List.range param.1.1.1.numStates).any fun p' =>
        decide ((pos.1, a, p') ∈ param.1.1.1.trans) &&
          param.2.all fun P' =>
            !isValidNoDupMove param.1.1.2 param.1.2 a pos.2 P' || decide ((p', P') ∈ M)

private def ksimNoDupDecidePadded (p : ((EncNFA × EncNFA) × ℕ) × ℕ) : Bool :=
  let A := p.1.1.1
  let B := p.1.1.2
  let k := p.1.2
  if !A.wellFormedBool || !B.wellFormedBool || !decide (A.numAlpha = B.numAlpha) then false
  else
    let allP := (Cslib.BitString.enumList (cappedEnum (k * B.numStates) p.2)).filter
      (validNoDupPebbles B.numStates k)
    let allPos := (List.range A.numStates).flatMap fun q => allP.map fun P => (q, P)
    let bad := filterFixpoint ksimNoDupGood (p.1, allP) allPos []
    !decide ((A.start, initPebbles B.numStates k B.start) ∈ bad)

private theorem ksimNoDupDecidePadded_two_pow_iff (A B : EncNFA) (k : ℕ) :
    ksimNoDupDecidePadded (((A, B), k), 2 ^ (k * B.numStates)) = true ↔
      ((A, B), k) ∈ KSimNoDupProblem := by
  rw [mem_kSimNoDupProblem_iff]
  unfold ksimNoDupDecidePadded
  by_cases hwfA : A.WellFormed
  · by_cases hwfB : B.WellFormed
    · by_cases hα : A.numAlpha = B.numAlpha
      · have hα_b : decide (A.numAlpha = B.numAlpha) = true := decide_eq_true hα
        simp only [A.wellFormedBool_eq_true_iff.2 hwfA, B.wellFormedBool_eq_true_iff.2 hwfB, hα_b,
          Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          cappedEnum_eq_of_le le_rfl, Bool.not_eq_true', decide_eq_false_iff_not]
        set allP := (Cslib.BitString.enumList (k * B.numStates)).filter
          (validNoDupPebbles B.numStates k)
        set allPos := (List.range A.numStates).flatMap fun q => allP.map fun P => (q, P)
        set bad := filterFixpoint ksimNoDupGood (((A, B), k), allP) allPos []
        set sP := initPebbles B.numStates k B.start
        have hmono : ∀ M₁ M₂ pos, (∀ y ∈ M₁, y ∈ M₂) →
            ksimNoDupGood (((A, B), k), allP) M₁ pos = true →
            ksimNoDupGood (((A, B), k), allP) M₂ pos = true := by
          intro M₁ M₂ pos hsub hg
          simp only [ksimNoDupGood, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq] at hg ⊢
          rcases hg with h1 | ⟨a, ha, p', hp', htr, hall⟩
          · exact Or.inl h1
          · refine Or.inr ⟨a, ha, p', hp', htr, fun P' hP' => ?_⟩
            rcases hall P' hP' with hv | hm
            · exact Or.inl hv
            · exact Or.inr (hsub _ hm)
        have hfp := filterFixpoint_lfp_mem_iff (U := allPos) hmono
        have hmem_allP : ∀ P, P ∈ allP ↔
            P.length = k * B.numStates ∧ validNoDupPebbles B.numStates k P = true := by
          intro P; simp [allP]
        have hmem_allPos : ∀ p P, (p, P) ∈ allPos ↔
            p < A.numStates ∧ P.length = k * B.numStates ∧
              validNoDupPebbles B.numStates k P = true := by
          intro p P
          simp only [allPos, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
            exists_eq_right_right, hmem_allP]
        have hsP_eq : sP = pebblesToBits (fun _ : Fin k => some ⟨B.start, hwfB.start_lt⟩) :=
          initPebbles_eq_pebblesToBits hwfB.start_lt
        constructor
        · intro hnot
          refine ⟨hwfA, hwfB, hα, ?_⟩
          have hstep_good : ∀ p P, (p, P) ∈ allPos → (p, P) ∉ bad →
              ∀ (a : Fin B.numAlpha) (p' : Fin A.numStates),
              (p, a.val, p'.val) ∈ A.trans →
              ∃ P', (p'.val, P') ∈ allPos ∧ (p'.val, P') ∉ bad ∧
                isValidNoDupMove B k a.val P P' = true := by
            intro p P hpP hnb a p' htr
            by_contra hno; push Not at hno
            refine hnb ((hfp (p, P)).2 ⟨hpP, ?_⟩)
            simp only [ksimNoDupGood, Bool.or_eq_true, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
            refine Or.inr ⟨a.val, by rw [hα]; exact a.isLt, p'.val, p'.isLt, htr, fun P' hP' => ?_⟩
            cases hv : isValidNoDupMove B k a.val P P'
            · exact Or.inl rfl
            · right
              have hmem' : (p'.val, P') ∈ allPos := by
                rw [hmem_allPos]
                obtain ⟨hPl, hPv⟩ := (hmem_allP P').1 hP'
                exact ⟨p'.isLt, hPl, hPv⟩
              by_contra hnb'; exact hno P' hmem' hnb' hv
          let chooseNext (pos : ℕ × List Bool) (step : Fin B.numAlpha × Fin A.numStates) :
              ℕ × List Bool :=
            if h : pos ∈ allPos ∧ pos ∉ bad ∧ (pos.1, step.1.val, step.2.val) ∈ A.trans then
              (step.2.val, (hstep_good pos.1 pos.2 h.1 h.2.1 step.1 step.2 h.2.2).choose)
            else pos
          let run (tr : List (Fin B.numAlpha × Fin A.numStates)) : ℕ × List Bool :=
            tr.foldl chooseNext (A.start, sP)
          have hrun : ∀ tr, (A.toFinAutomatonAt hwfA hα).IsTrace tr →
              run tr ∈ allPos ∧ run tr ∉ bad ∧
              (run tr).1 = ((A.toFinAutomatonAt hwfA hα).lastState tr).val := by
            intro tr htr
            induction htr with
            | nil =>
              refine ⟨(hmem_allPos _ _).2 ⟨hwfA.start_lt,
                by rw [hsP_eq]; exact length_pebblesToBits _,
                by rw [hsP_eq]; exact validNoDupPebbles_pebblesToBits _⟩, hnot,
                by simp [run, FinAutomaton.lastState_nil, EncNFA.toFinAutomatonAt_start]⟩
            | @snoc tr a p' htr hstep ih =>
              obtain ⟨hmem, hnb, hlast⟩ := ih
              have htr' : ((run tr).1, a.val, p'.val) ∈ A.trans := by
                rw [hlast]; exact (A.mem_toFinAutomatonAt_step hwfA hα _ _ _).1 hstep
              have hfold : run (tr ++ [(a, p')]) = chooseNext (run tr) (a, p') := by simp [run]
              have hch : chooseNext (run tr) (a, p') =
                  (p'.val, (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose) := by
                dsimp only [chooseNext]; split_ifs with h
                · rfl
                · exact absurd ⟨hmem, hnb, htr'⟩ h
              rw [hfold, hch]
              have hspec := (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose_spec
              exact ⟨hspec.1, hspec.2.1, by simp [FinAutomaton.lastState_append_singleton]⟩
          refine kSimNoDup_iff.2 ⟨fun tr => bitsToPebbles B.numStates k (run tr).2,
            kSimNoDupStrategy_iff.2 ⟨?_, ?_, ?_⟩⟩
          · intro i
            simp only [run, List.foldl_nil, hsP_eq, bitsToPebbles_pebblesToBits,
              EncNFA.toFinAutomaton_start]
          · intro tr a p' htr hstep i q' hq'
            obtain ⟨hmem, hnb, hlast⟩ := hrun tr htr
            have htr' : ((run tr).1, a.val, p'.val) ∈ A.trans := by
              rw [hlast]; exact (A.mem_toFinAutomatonAt_step hwfA hα _ _ _).1 hstep
            have hfold : run (tr ++ [(a, p')]) = chooseNext (run tr) (a, p') := by simp [run]
            have hch : chooseNext (run tr) (a, p') =
                (p'.val, (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose) := by
              dsimp only [chooseNext]; split_ifs with h
              · rfl
              · exact absurd ⟨hmem, hnb, htr'⟩ h
            rw [hfold, hch] at hq'
            have hspec := (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose_spec
            have hv1 := ((hmem_allPos _ _).1 hmem).2.2
            have hv2 := ((hmem_allPos _ _).1 hspec.1).2.2
            exact (isValidNoDupMove_eq_true_iff hwfB a hv1 hv2).1 hspec.2.2 i q' hq'
          · intro tr htr haccA
            obtain ⟨hmem, hnb, hlast⟩ := hrun tr htr
            have hacc1 : (run tr).1 ∈ A.accept := by
              rw [hlast]; exact (A.mem_toFinAutomatonAt_accept hwfA hα _).1 haccA
            have haccP : hasAcceptPebble B k (run tr).2 = true := by
              by_contra hf
              have hf' : hasAcceptPebble B k (run tr).2 = false := by
                cases h : hasAcceptPebble B k (run tr).2 <;> simp_all
              exact hnb ((hfp (run tr)).2 ⟨hmem, by simp [ksimNoDupGood, hacc1, hf']⟩)
            exact (hasAcceptPebble_eq_true_iff hwfB ((hmem_allPos _ _).1 hmem).2.2).1 haccP
        · rintro ⟨_, _, _, hks⟩ hmem
          obtain ⟨σ, hσ⟩ := kSimNoDup_iff.1 hks
          obtain ⟨h0, hstep, hacc⟩ := kSimNoDupStrategy_iff.1 hσ
          let P (pos : ℕ × List Bool) : Prop :=
            ¬∃ tr : List (Fin B.numAlpha × Fin A.numStates),
              validNoDupPebbles B.numStates k pos.2 = true ∧
              (A.toFinAutomatonAt hwfA hα).IsTrace tr ∧
              ((A.toFinAutomatonAt hwfA hα).lastState tr).val = pos.1 ∧
              bitsToPebbles B.numStates k pos.2 = σ tr
          have hP : ∀ pos ∈ bad, P pos := by
            refine filterFixpoint_lfp_le fun M pos hM _ hgood ⟨tr, hvP, htr, hlast, hPb⟩ => ?_
            simp only [ksimNoDupGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq] at hgood
            rcases hgood with ⟨hacc1, hnoB⟩ | ⟨a, ha, p', hp', htrA, hall⟩
            · have haccA : (A.toFinAutomatonAt hwfA hα).lastState tr ∈
                  (A.toFinAutomatonAt hwfA hα).accept :=
                (A.mem_toFinAutomatonAt_accept hwfA hα _).2 (hlast.symm ▸ hacc1)
              obtain ⟨i, q, hqB, hqi⟩ := hacc tr htr haccA
              have : hasAcceptPebble B k pos.2 = true :=
                (hasAcceptPebble_eq_true_iff hwfB hvP).2 ⟨i, q, hqB, by rw [hPb, hqi]⟩
              simp [this] at hnoB
            · let a' : Fin B.numAlpha := ⟨a, hα ▸ ha⟩
              let p'' : Fin A.numStates := ⟨p', hp'⟩
              have hstepA : p'' ∈ (A.toFinAutomatonAt hwfA hα).step
                  ((A.toFinAutomatonAt hwfA hα).lastState tr) a' :=
                (A.mem_toFinAutomatonAt_step hwfA hα _ _ _).2 (by simpa [hlast, a', p''] using htrA)
              let P' := pebblesToBits (σ (tr ++ [(a', p'')]))
              have hP'mem : P' ∈ allP := (hmem_allP P').2
                ⟨length_pebblesToBits _, validNoDupPebbles_pebblesToBits _⟩
              rcases hall P' hP'mem with hv | hstepM
              · have hvalid : isValidNoDupMove B k a pos.2 P' = true :=
                  (isValidNoDupMove_eq_true_iff hwfB a' hvP (validNoDupPebbles_pebblesToBits _)).2
                    fun i q' hq' => by
                      rw [bitsToPebbles_pebblesToBits] at hq'
                      obtain ⟨q, hq, hqq'⟩ := hstep tr a' p'' htr hstepA i q' hq'
                      exact ⟨q, by rw [hPb, hq], hqq'⟩
                simp [hvalid] at hv
              · exact hM _ hstepM ⟨tr ++ [(a', p'')], validNoDupPebbles_pebblesToBits _,
                  .snoc htr hstepA, by simp [FinAutomaton.lastState_append_singleton, p''],
                  bitsToPebbles_pebblesToBits _⟩
          exact hP _ hmem ⟨[], by rw [hsP_eq]; exact validNoDupPebbles_pebblesToBits _, .nil,
            by simp [FinAutomaton.lastState_nil, EncNFA.toFinAutomatonAt_start],
            by funext i
               rw [hsP_eq, bitsToPebbles_pebblesToBits, h0 i, EncNFA.toFinAutomaton_start]⟩
      · have hα_b : decide (A.numAlpha = B.numAlpha) = false := decide_eq_false hα
        simp only [A.wellFormedBool_eq_true_iff.2 hwfA, B.wellFormedBool_eq_true_iff.2 hwfB, hα_b,
          Bool.not_true, Bool.not_false, Bool.false_or, ↓reduceIte,
          Bool.false_eq_true, false_iff]
        rintro ⟨_, _, hα', _⟩; exact hα hα'
    · have hBF : B.wellFormedBool = false := by
        cases h : B.wellFormedBool <;> [rfl; exact absurd (B.wellFormedBool_eq_true_iff.1 h) hwfB]
      simp [hBF, hwfB]
  · have hAF : A.wellFormedBool = false := by
      cases h : A.wellFormedBool <;> [rfl; exact absurd (A.wellFormedBool_eq_true_iff.1 h) hwfA]
    simp [hAF, hwfA]

/-- **EXPTIME upper bound for Non-Duplicating Multipebble Simulation
(`arXiv:1811.00483`, Remark `rem:notdup`)**:
`KSimNoDupProblem ∈ EXP (encPair (encPair encNFA encNFA) encUnary)`. -/
theorem ksimNoDup_mem_EXP :
    KSimNoDupProblem ∈ EXP (encPair (encPair encNFA encNFA) encUnary) := by
  have hdec : ComputableInPolyTime ksimNoDupDecidePadded
      (encPair (encPair (encPair encNFA encNFA) encUnary) encUnary) encBool := by
    unfold ksimNoDupDecidePadded
    let encIn := encPair (encPair (encPair encNFA encNFA) encUnary) encUnary
    have hA : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.1.1) encIn encNFA :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hB : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.1.2) encIn encNFA :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hk : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.2) encIn encUnary :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hN : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.2) encIn encUnary :=
      .snd _ _
    have hnsB := computableInPolyTime_encNFANumStates.comp hB
    have hcond : ComputableInPolyTime
        (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
          !p.1.1.1.wellFormedBool || !p.1.1.2.wellFormedBool ||
            !decide (p.1.1.1.numAlpha = p.1.1.2.numAlpha))
        encIn encBool := by
      have c1 := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_encNFAWellFormedBool.comp hA)
      have c2 := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_encNFAWellFormedBool.comp hB)
      have c3 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq'
        (computableInPolyTime_encNFANumAlpha.comp hA) (computableInPolyTime_encNFANumAlpha.comp hB))
      exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' c1 c2) c3
    have hallP : ComputableInPolyTime
        (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
          (Cslib.BitString.enumList (cappedEnum (p.1.2 * p.1.1.2.numStates) p.2)).filter
            (validNoDupPebbles p.1.1.2.numStates p.1.2))
        encIn (encList encBits) := by
      refine ComputableInPolyTime.filterWithInput
        (computableInPolyTime_cappedEnumList
          (ComputableInPolyTime.unary_mul' hk hnsB) hN fun p => by
          simp only [encIn, encPair_apply, encUnary_apply, List.length_append,
            List.length_replicate]
          omega) ?_
      exact computableInPolyTime_validNoDupPebbles.comp
        (((hnsB.comp (ComputableInPolyTime.fst encIn encBits)).prod
          (hk.comp (ComputableInPolyTime.fst encIn encBits))).prod
          (ComputableInPolyTime.snd encIn encBits))
    have hallPos : ComputableInPolyTime
        (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
          (List.range p.1.1.1.numStates).flatMap fun q =>
            ((Cslib.BitString.enumList (cappedEnum (p.1.2 * p.1.1.2.numStates) p.2)).filter
              (validNoDupPebbles p.1.1.2.numStates p.1.2)).map fun P => (q, P))
        encIn (encList (encPair encNat encBits)) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hA)) ?_
      refine ComputableInPolyTime.mapWithInput
        (hallP.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
      exact (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encIn encUnary).comp
          (ComputableInPolyTime.fst (encPair encIn encUnary) encBits))).prod
        (ComputableInPolyTime.snd (encPair encIn encUnary) encBits)
    have hgood : ComputableInPolyTime
        (fun q : ((((EncNFA × EncNFA) × ℕ) × List (List Bool)) × List (ℕ × List Bool)) ×
            (ℕ × List Bool) => ksimNoDupGood q.1.1 q.1.2 q.2)
        (encPair (encPair (encPair (encPair (encPair encNFA encNFA) encUnary) (encList encBits))
          (encList (encPair encNat encBits))) (encPair encNat encBits)) encBool := by
      unfold ksimNoDupGood
      let encQ := encPair (encPair (encPair (encPair (encPair encNFA encNFA) encUnary)
        (encList encBits)) (encList (encPair encNat encBits))) (encPair encNat encBits)
      let encQ1 := encPair encQ encUnary
      let encQ2 := encPair encQ1 encUnary
      have hqA : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1) encQ encNFA :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
      have hqB : ComputableInPolyTime (fun q : _ => q.1.1.1.1.2) encQ encNFA :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
      have hqk : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      have hqAllP : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ (encList encBits) :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      have hqM : ComputableInPolyTime (fun q : _ => q.1.2)
          encQ (encList (encPair encNat encBits)) :=
        (ComputableInPolyTime.snd _ _).comp (.fst _ _)
      have hqp : ComputableInPolyTime (fun q : _ => q.2.1) encQ encNat :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      have hqP : ComputableInPolyTime (fun q : _ => q.2.2) encQ encBits :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have h1 := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_mem (computableInPolyTime_encNFAAccept.comp hqA) hqp).prod
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_hasAcceptPebble.comp ((hqB.prod hqk).prod hqP))))
      have h2 : ComputableInPolyTime
          (fun q : _ => (List.range q.1.1.1.1.1.numAlpha).any fun a =>
            (List.range q.1.1.1.1.1.numStates).any fun p' =>
              decide ((q.2.1, a, p') ∈ q.1.1.1.1.1.trans) &&
                q.1.1.2.all fun P' =>
                  !isValidNoDupMove q.1.1.1.1.2 q.1.1.1.2 a q.2.2 P' ||
                    decide ((p', P') ∈ q.1.2))
          encQ encBool := by
        refine ComputableInPolyTime.anyWithInput
          (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hqA)) ?_
        refine ComputableInPolyTime.anyWithInput
          (ComputableInPolyTime.range.comp
            (computableInPolyTime_encNFANumStates.comp
              (hqA.comp (ComputableInPolyTime.fst encQ encUnary)))) ?_
        have htr := ComputableInPolyTime.decide_mem
          (computableInPolyTime_encNFATrans.comp
            ((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encUnary)))
          (((hqp.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encUnary)).prod
            ((ComputableInPolyTime.unary_to_binary.comp
              ((ComputableInPolyTime.snd encQ encUnary).comp
                (ComputableInPolyTime.fst encQ1 encUnary))).prod
              (ComputableInPolyTime.unary_to_binary.comp
                (ComputableInPolyTime.snd encQ1 encUnary))))
        have hall : ComputableInPolyTime
            (fun z : (((((((EncNFA × EncNFA) × ℕ) × List (List Bool)) ×
                List (ℕ × List Bool)) × (ℕ × List Bool)) × ℕ) × ℕ) =>
              z.1.1.1.1.2.all fun P' =>
                !isValidNoDupMove z.1.1.1.1.1.1.2 z.1.1.1.1.1.2 z.1.2 z.1.1.2.2 P' ||
                  decide ((z.2, P') ∈ z.1.1.1.2))
            encQ2 encBool := by
          refine ComputableInPolyTime.allWithInput
            ((hqAllP.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encUnary)) ?_
          have hv := ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_isValidNoDupMove.comp
              ((((((hqB.comp (ComputableInPolyTime.fst encQ encUnary)).comp
                (ComputableInPolyTime.fst encQ1 encUnary)).comp
                  (ComputableInPolyTime.fst encQ2 encBits)).prod
                (((hqk.comp (ComputableInPolyTime.fst encQ encUnary)).comp
                  (ComputableInPolyTime.fst encQ1 encUnary)).comp
                    (ComputableInPolyTime.fst encQ2 encBits))).prod
                (((ComputableInPolyTime.snd encQ encUnary).comp
                  (ComputableInPolyTime.fst encQ1 encUnary)).comp
                    (ComputableInPolyTime.fst encQ2 encBits))).prod
                ((((hqP.comp (ComputableInPolyTime.fst encQ encUnary)).comp
                  (ComputableInPolyTime.fst encQ1 encUnary)).comp
                    (ComputableInPolyTime.fst encQ2 encBits)).prod
                  (ComputableInPolyTime.snd encQ2 encBits))))
          have hm := ComputableInPolyTime.decide_mem
            (((hqM.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encUnary)).comp
                (ComputableInPolyTime.fst encQ2 encBits))
            ((ComputableInPolyTime.unary_to_binary.comp
              ((ComputableInPolyTime.snd encQ1 encUnary).comp
                (ComputableInPolyTime.fst encQ2 encBits))).prod
              (ComputableInPolyTime.snd encQ2 encBits))
          exact ComputableInPolyTime.bool_or' hv hm
        exact ComputableInPolyTime.bool_and.comp (htr.prod hall)
      exact ComputableInPolyTime.bool_or' h1 h2
    have hbad := computableInPolyTime_filterFixpoint (((hA.prod hB).prod hk).prod hallP) hallPos
      (.const []) (fun _ => List.nil_sublist _) hgood
    have hinit := (computableInPolyTime_encNFAStart.comp hA).prod
      (computableInPolyTime_initPebbles hnsB hk (computableInPolyTime_encNFAStart.comp hB))
    exact ComputableInPolyTime.ite' hcond (.const false)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hbad hinit))
  have hL : ComputableInPolyTime (fun p : (EncNFA × EncNFA) × ℕ => p.2 * p.1.2.numStates)
      (encPair (encPair encNFA encNFA) encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (.snd _ _)
      (computableInPolyTime_encNFANumStates.comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
  have hset : KSimNoDupProblem =
      {p | ksimNoDupDecidePadded (p, 2 ^ (p.2 * p.1.2.numStates)) = true} := by
    ext ⟨⟨A, B⟩, k⟩
    exact (ksimNoDupDecidePadded_two_pow_iff A B k).symm
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad hdec hL

end Papers.arxiv_1811_00483
