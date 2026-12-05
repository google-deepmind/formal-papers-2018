module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landau–Vishkin Diagonal DP and $k$-Error Neighborhoods

This module formalizes the algorithmic primitives of Sections 3.2 and 3.3 of
Ayad–Charalampopoulos–Iliopoulos–Pissis (`arXiv:1801.04425`):

1. **Landau–Vishkin `2k + 1` diagonal dynamic programming (`main.tex:416`, Fig. 2)**:
   `lvTable` and `landauVishkinLcpEdit`, proved equal to `lcpEdit` (`landauVishkinLcpEdit_eq`)
   using at most `1 + k * (2 * k + 1) = O(k^2)` LCE queries and `2 * k + 1 = O(k)` array cells.
2. **Pruned `k`-substitution neighborhood (`main.tex:352-353`, Fig. 1) & self-match safety
   (`main.tex:383`)**: `hammingBall`, exact membership (`mem_hammingBall_iff`), duplicate-freedom
   (`hammingBall_nodup`), factorial cardinality bound (`hammingBall_length_factorial_le`), and
   `selfMatch_lcpLen_eq_firstDiff`.
3. **Edit-distance `k`-error neighborhood (`main.tex:413`) & length recovery**: `editBall`,
   soundness of `p + del - ins` length recovery (`editBall_recovery_sound`), completeness
   (`editBall_complete`), and factorial cardinality bound (`editBall_length_factorial_le`).
-/

public section

namespace Papers.arxiv_1801_04425

open Cslib.Algorithms.Lean.EditDistance

section EditScriptHelpers

/-- Count of deletion operations in an edit script. -/
def scriptDelCount {α : Type*} : EditScript α → ℕ
  | [] => 0
  | .del _ :: s => scriptDelCount s + 1
  | _ :: s => scriptDelCount s

/-- Count of insertion operations in an edit script. -/
def scriptInsCount {α : Type*} : EditScript α → ℕ
  | [] => 0
  | .ins _ :: s => scriptInsCount s + 1
  | _ :: s => scriptInsCount s

private theorem editScript_length_balance {α : Type*} (s : EditScript α) :
    (EditScript.tgt s).length + scriptDelCount s =
      (EditScript.src s).length + scriptInsCount s := by
  induction s with
  | nil => simp [EditScript.src_nil, EditScript.tgt_nil, scriptDelCount, scriptInsCount]
  | cons o s ih =>
    cases o <;>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
        scriptDelCount, scriptInsCount, List.length_append, List.length_singleton,
        List.length_nil] at ih ⊢ <;> omega

private theorem scriptDelCount_le_cost {α : Type*} [DecidableEq α] (s : EditScript α) :
    scriptDelCount s ≤ EditScript.cost Costs.unit s := by
  induction s with
  | nil => simp [scriptDelCount, EditScript.cost_nil]
  | cons o s ih =>
    cases o with
    | del a =>
      simp only [scriptDelCount, EditScript.cost_cons, EditOp.cost, Costs.unit_del]; omega
    | ins a =>
      simp only [scriptDelCount, EditScript.cost_cons, EditOp.cost, Costs.unit_ins]; omega
    | sub a b =>
      simp only [scriptDelCount, EditScript.cost_cons, EditOp.cost, Costs.unit_sub]; omega

private theorem scriptDelCount_le_src_length {α : Type*} (s : EditScript α) :
    scriptDelCount s ≤ (EditScript.src s).length := by
  induction s with
  | nil => simp [scriptDelCount, EditScript.src_nil]
  | cons o s ih =>
    cases o <;>
      simp only [scriptDelCount, EditScript.src_cons, EditOp.src, List.length_append,
        List.length_singleton, List.length_nil] <;> omega

private theorem scriptInsCount_le_cost {α : Type*} [DecidableEq α] (s : EditScript α) :
    scriptInsCount s ≤ EditScript.cost Costs.unit s := by
  induction s with
  | nil => simp [scriptInsCount, EditScript.cost_nil]
  | cons o s ih =>
    cases o with
    | del a =>
      simp only [scriptInsCount, EditScript.cost_cons, EditOp.cost, Costs.unit_del]; omega
    | ins a =>
      simp only [scriptInsCount, EditScript.cost_cons, EditOp.cost, Costs.unit_ins]; omega
    | sub a b =>
      simp only [scriptInsCount, EditScript.cost_cons, EditOp.cost, Costs.unit_sub]; omega

private theorem scriptDelCount_append {α : Type*} (s₁ s₂ : EditScript α) :
    scriptDelCount (s₁ ++ s₂) = scriptDelCount s₁ + scriptDelCount s₂ := by
  induction s₁ with
  | nil => simp [scriptDelCount]
  | cons o s₁ ih => cases o <;> simp [scriptDelCount, ih, Nat.add_right_comm]

private theorem scriptInsCount_append {α : Type*} (s₁ s₂ : EditScript α) :
    scriptInsCount (s₁ ++ s₂) = scriptInsCount s₁ + scriptInsCount s₂ := by
  induction s₁ with
  | nil => simp [scriptInsCount]
  | cons o s₁ ih => cases o <;> simp [scriptInsCount, ih, Nat.add_right_comm]

private theorem levenshteinDist_length_diff_le {α : Type*} [DecidableEq α] (x y : List α) :
    x.length ≤ y.length + levenshteinDist x y ∧ y.length ≤ x.length + levenshteinDist x y := by
  have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit x y
  set s := optScript Costs.unit x y
  have hbal := editScript_length_balance s
  have hdel := scriptDelCount_le_cost s
  have hins := scriptInsCount_le_cost s
  rw [hsrc, htgt] at hbal
  have hc : EditScript.cost Costs.unit s = levenshteinDist x y := hcost
  omega

private theorem editScript_cost_zero_src_eq_tgt {α : Type*} [DecidableEq α]
    {s : EditScript α} (h : EditScript.cost Costs.unit s = 0) :
    EditScript.src s = EditScript.tgt s := by
  induction s with
  | nil => simp [EditScript.src_nil, EditScript.tgt_nil]
  | cons o s ih =>
    rw [EditScript.cost_cons] at h
    cases o with
    | del a => simp [EditOp.cost, Costs.unit_del] at h
    | ins a => simp [EditOp.cost, Costs.unit_ins] at h
    | sub a b =>
      simp only [EditOp.cost, Costs.unit_sub] at h
      have hab : a = b := by by_contra hne; simp [hne] at h
      subst hab
      simp only [↓reduceIte, Nat.zero_add] at h
      simp [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt, ih h]

/-- Every positive-cost unit edit script splits at its last nonzero-cost operation. -/
private theorem editScript_split_last_edit {α : Type*} [DecidableEq α] {s : EditScript α}
    (hpos : 0 < EditScript.cost Costs.unit s) :
    ∃ (s₁ : EditScript α) (op : EditOp α) (s₂ : EditScript α),
      s = s₁ ++ [op] ++ s₂ ∧
      EditScript.cost Costs.unit [op] = 1 ∧
      EditScript.cost Costs.unit s₂ = 0 ∧
      EditScript.cost Costs.unit s₁ + 1 = EditScript.cost Costs.unit s := by
  induction s with
  | nil => simp [EditScript.cost_nil] at hpos
  | cons o rest ih =>
    rw [EditScript.cost_cons] at hpos
    by_cases hr : 0 < EditScript.cost Costs.unit rest
    · obtain ⟨s₁, op, s₂, hEq, hop, hs2, hcost⟩ := ih hr
      refine ⟨o :: s₁, op, s₂, by simp [hEq], hop, hs2, ?_⟩
      simp only [EditScript.cost_cons]; omega
    · have hr0 : EditScript.cost Costs.unit rest = 0 := by omega
      have ho1 : EditOp.cost Costs.unit o = 1 := by
        cases o with
        | del a => simp [EditOp.cost, Costs.unit_del]
        | ins a => simp [EditOp.cost, Costs.unit_ins]
        | sub a b =>
          simp only [EditOp.cost, Costs.unit_sub] at hpos ⊢
          by_cases hab : a = b
          · simp [hab, hr0] at hpos
          · simp [hab]
      refine ⟨[], o, rest, by simp, by simp [EditScript.cost_cons, EditScript.cost_nil, ho1], hr0,
        ?_⟩
      simp [EditScript.cost_cons, EditScript.cost_nil, ho1, hr0]

/-- Split an edit script `s` at any target prefix length `p ≤ (tgt s).length`. -/
private theorem editScript_split_at_tgt {α : Type*} (s : EditScript α) :
    ∀ p ≤ (EditScript.tgt s).length,
      ∃ s₁ s₂ : EditScript α,
        s = s₁ ++ s₂ ∧ (EditScript.tgt s₁).length = p := by
  induction s with
  | nil =>
    intro p hp
    have hp0 : p = 0 := by simp [EditScript.tgt_nil] at hp; omega
    subst hp0
    exact ⟨[], [], rfl, by simp [EditScript.tgt_nil]⟩
  | cons o rest ih =>
    intro p hp
    cases o with
    | del a =>
      have hp' : p ≤ (EditScript.tgt rest).length := by
        simpa [EditScript.tgt_cons, EditOp.tgt] using hp
      obtain ⟨s₁, s₂, hEq, hlen⟩ := ih p hp'
      exact ⟨.del a :: s₁, s₂, by simp [hEq],
        by simpa [EditScript.tgt_cons, EditOp.tgt] using hlen⟩
    | ins b =>
      cases p with
      | zero => exact ⟨[], .ins b :: rest, rfl, by simp [EditScript.tgt_nil]⟩
      | succ p' =>
        have hp' : p' ≤ (EditScript.tgt rest).length := by
          simp only [EditScript.tgt_cons, EditOp.tgt, List.length_append,
            List.length_singleton] at hp; omega
        obtain ⟨s₁, s₂, hEq, hlen⟩ := ih p' hp'
        exact ⟨.ins b :: s₁, s₂, by simp [hEq], by simp [EditScript.tgt_cons, EditOp.tgt, hlen]⟩
    | sub a b =>
      cases p with
      | zero => exact ⟨[], .sub a b :: rest, rfl, by simp [EditScript.tgt_nil]⟩
      | succ p' =>
        have hp' : p' ≤ (EditScript.tgt rest).length := by
          simp only [EditScript.tgt_cons, EditOp.tgt, List.length_append,
            List.length_singleton] at hp; omega
        obtain ⟨s₁, s₂, hEq, hlen⟩ := ih p' hp'
        exact ⟨.sub a b :: s₁, s₂, by simp [hEq], by simp [EditScript.tgt_cons, EditOp.tgt, hlen]⟩

/-- Construct a zero-cost match script for a word `w`. -/
private def matchScript {α : Type*} : List α → EditScript α
  | [] => []
  | a :: w => .sub a a :: matchScript w

private theorem matchScript_spec {α : Type*} [DecidableEq α] (w : List α) :
    EditScript.src (matchScript w) = w ∧
      EditScript.tgt (matchScript w) = w ∧
      EditScript.cost Costs.unit (matchScript w) = 0 ∧
      scriptDelCount (matchScript w) = 0 ∧
      scriptInsCount (matchScript w) = 0 := by
  induction w with
  | nil =>
    simp [matchScript, EditScript.src_nil, EditScript.tgt_nil, EditScript.cost_nil,
      scriptDelCount, scriptInsCount]
  | cons a w ih =>
    simp [matchScript, EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
      EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_sub, scriptDelCount, scriptInsCount, ih]

/-- Construct an all-deletion script for a word `w`. -/
private def delScript {α : Type*} : List α → EditScript α
  | [] => []
  | a :: w => .del a :: delScript w

private theorem delScript_spec {α : Type*} [DecidableEq α] (w : List α) :
    EditScript.src (delScript w) = w ∧
      EditScript.tgt (delScript w) = [] ∧
      EditScript.cost Costs.unit (delScript w) = w.length := by
  induction w with
  | nil => simp [delScript, EditScript.src_nil, EditScript.tgt_nil, EditScript.cost_nil]
  | cons a w ih =>
    simp only [delScript, EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
      EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_del, ih.1, ih.2.1, ih.2.2,
      List.singleton_append, List.nil_append, List.length_cons]
    exact ⟨trivial, trivial, Nat.add_comm 1 w.length⟩

private theorem levenshteinDist_eq_zero_iff {α : Type*} [DecidableEq α] (x y : List α) :
    levenshteinDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit x y
    have h0 : EditScript.cost Costs.unit (optScript Costs.unit x y) = 0 := hcost.trans h
    exact hsrc.symm.trans ((editScript_cost_zero_src_eq_tgt h0).trans htgt)
  · rintro rfl; exact levenshteinDist_self x

end EditScriptHelpers

section LandauVishkin

/-- Maximum of two `Option ℕ` diagonal positions (`none` is `-∞`). -/
def lvOptMax : Option ℕ → Option ℕ → Option ℕ
  | none, o => o
  | o, none => o
  | some a, some b => some (max a b)

/-- Extend a diagonal position `a` on shifted diagonal `idx` (representing `b - a = idx - k`)
by one LCE query `List.lcpLen (u.drop a) (v.drop (a + idx - k))`. -/
def lvExtend {α : Type*} [DecidableEq α] (u v : List α) (k idx : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some a =>
    if a ≤ u.length ∧ k ≤ a + idx ∧ a + idx - k ≤ v.length then
      some (a + List.lcpLen (u.drop a) (v.drop (a + idx - k)))
    else none

/-- Candidate pre-LCE position on shifted diagonal `idx` from previous DP row `prev`. -/
def lvCand {α : Type*} (u v : List α) (k idx : ℕ) (prev : Array (Option ℕ)) : Option ℕ :=
  let getPrev (j : ℕ) : Option ℕ := (prev[j]?).join
  let cStay := getPrev idx
  let cSub := match getPrev idx with
    | some a =>
      if a < u.length ∧ k ≤ a + idx ∧ a + idx - k < v.length then some (a + 1) else none
    | none => none
  let cDel := match getPrev (idx + 1) with
    | some a =>
      if a < u.length ∧ k ≤ a + (idx + 1) ∧ a + (idx + 1) - k ≤ v.length then some (a + 1)
      else none
    | none => none
  let cIns := if 0 < idx then
      match getPrev (idx - 1) with
      | some a =>
        if a ≤ u.length ∧ k ≤ a + (idx - 1) ∧ a + (idx - 1) - k < v.length then some a else none
      | none => none
    else none
  lvOptMax (lvOptMax cStay cSub) (lvOptMax cDel cIns)

/-- Base row (`e = 0`) of the Landau–Vishkin `2k + 1` diagonal DP table (`main.tex:416`, Fig. 2). -/
def lvInit {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) : Array (Option ℕ) :=
  Array.ofFn fun idx : Fin (2 * k + 1) =>
    if idx.val = k then some (List.lcpLen u v) else none

/-- Single edit-budget transition `e → e + 1` of the Landau–Vishkin `2k + 1` diagonal DP. -/
def lvStep {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) (prev : Array (Option ℕ)) :
    Array (Option ℕ) :=
  Array.ofFn fun idx : Fin (2 * k + 1) => lvExtend u v k idx.val (lvCand u v k idx.val prev)

/-- Row `e` of the Landau–Vishkin `2k + 1` diagonal DP table. -/
def lvTable {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) : ℕ → Array (Option ℕ)
  | 0 => lvInit k u v
  | e + 1 => lvStep k u v (lvTable k u v e)

/-- Landau–Vishkin computation of `lcpEdit k u v` in `O(k^2)` LCE queries (`main.tex:416`). -/
def landauVishkinLcpEdit {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) : ℕ :=
  (lvTable k u v k).foldl (fun acc o => max acc (o.getD 0)) 0

/-- Exact number of LCE queries performed by `landauVishkinLcpEdit k` (`O(k^2)`). -/
@[expose] def landauVishkinLceQueries (k : ℕ) : ℕ :=
  1 + k * (2 * k + 1)

/-- Working array cells used by `landauVishkinLcpEdit k` (`O(k)`). -/
@[expose] def landauVishkinSpace (k : ℕ) : ℕ :=
  2 * k + 1

/-- Monotone linear space bound `landauVishkinSpace k ≤ 2 * n + 1` for `k ≤ n`. -/
theorem landauVishkinSpace_le_of_le {k n : ℕ} (hk : k ≤ n) :
    landauVishkinSpace k ≤ 2 * n + 1 := by
  unfold landauVishkinSpace
  omega

/-- Quadratic LCE-query bound `landauVishkinLceQueries k ≤ 4 * n ^ 2` for `k ≤ n` and `4 ≤ n`. -/
theorem landauVishkinLceQueries_le_four_sq {k n : ℕ} (hk : k ≤ n) (hn : 4 ≤ n) :
    landauVishkinLceQueries k ≤ 4 * n ^ 2 := by
  unfold landauVishkinLceQueries
  have hmul : k * (2 * k + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hk (by omega)
  have hsq : n * (2 * n + 1) ≤ 3 * n ^ 2 := by
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have : n * (2 * n + 1) = 2 * n ^ 2 + n := by ring
    omega
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  omega

private theorem lvTable_size {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) (e : ℕ) :
    (lvTable k u v e).size = 2 * k + 1 := by
  cases e <;> simp [lvTable, lvInit, lvStep]

private theorem lvOptMax_mem {o₁ o₂ : Option ℕ} {a : ℕ} (h : lvOptMax o₁ o₂ = some a) :
    o₁ = some a ∨ o₂ = some a := by
  cases o₁ with
  | none => exact Or.inr h
  | some x =>
    cases o₂ with
    | none => exact Or.inl h
    | some y =>
      simp only [lvOptMax, Option.some.injEq] at h
      rcases max_choice x y with hm | hm
      · left; exact congrArg some (hm.symm.trans h)
      · right; exact congrArg some (hm.symm.trans h)

private theorem lvOptMax_ge_left {o₁ o₂ : Option ℕ} {a : ℕ} (h : o₁ = some a) :
    ∃ c, lvOptMax o₁ o₂ = some c ∧ a ≤ c := by
  subst h
  cases o₂ with
  | none => exact ⟨a, rfl, le_rfl⟩
  | some b => exact ⟨max a b, rfl, le_max_left a b⟩

private theorem lvOptMax_ge_right {o₁ o₂ : Option ℕ} {b : ℕ} (h : o₂ = some b) :
    ∃ c, lvOptMax o₁ o₂ = some c ∧ b ≤ c := by
  subst h
  cases o₁ with
  | none => exact ⟨b, rfl, le_rfl⟩
  | some a => exact ⟨max a b, rfl, le_max_right a b⟩

private theorem levenshteinDist_take_add_lcp {α : Type*} [DecidableEq α] (u v : List α)
    (a b : ℕ) :
    let t := List.lcpLen (u.drop a) (v.drop b)
    levenshteinDist (u.take (a + t)) (v.take (b + t)) ≤
      levenshteinDist (u.take a) (v.take b) := by
  intro t
  have hlcp := List.le_lcpLen_iff.mp (le_rfl : t ≤ List.lcpLen (u.drop a) (v.drop b))
  rw [List.take_add, List.take_add, hlcp.2.2]
  have h0 : levenshteinDist ((v.drop b).take t) ((v.drop b).take t) = 0 := levenshteinDist_self _
  have hadd := levenshteinDist_append_le (u.take a) ((v.drop b).take t)
    (v.take b) ((v.drop b).take t)
  omega

/-- Soundness of every entry of `lvTable k u v e`. -/
private theorem lvTable_sound {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) :
    ∀ e idx (hidx : idx < 2 * k + 1) a,
      (lvTable k u v e)[idx]'(by rw [lvTable_size]; exact hidx) = some a →
      a ≤ u.length ∧ k ≤ a + idx ∧ a + idx - k ≤ v.length ∧
        levenshteinDist (u.take a) (v.take (a + idx - k)) ≤ e := by
  intro e
  induction e with
  | zero =>
    intro idx hidx a ha
    simp only [lvTable, lvInit, Array.getElem_ofFn] at ha
    split_ifs at ha with hik
    · injection ha with ha'; subst ha'
      have hl1 := List.lcpLen_le_length_left u v
      have hl2 := List.lcpLen_le_length_right u v
      have htake := (List.le_lcpLen_iff.mp (le_rfl : List.lcpLen u v ≤ List.lcpLen u v)).2.2
      refine ⟨hl1, by omega, by omega, ?_⟩
      rw [hik, show List.lcpLen u v + k - k = List.lcpLen u v by omega, htake,
        levenshteinDist_self]
  | succ e ih =>
    intro idx hidx a ha
    have hgetPrev : ∀ j, ((lvTable k u v e)[j]?).join =
        if hj : j < 2 * k + 1 then (lvTable k u v e)[j]'(by rw [lvTable_size]; exact hj)
        else none := by
      intro j
      by_cases hj : j < 2 * k + 1
      · have hj' : j < (lvTable k u v e).size := by rw [lvTable_size]; exact hj
        simp [Array.getElem?_eq_getElem hj', hj]
      · have hj' : (lvTable k u v e).size ≤ j := by rw [lvTable_size]; omega
        simp [Array.getElem?_eq_none hj', hj]
    simp only [lvTable, lvStep, Array.getElem_ofFn] at ha
    cases hcand : lvCand u v k idx (lvTable k u v e) with
    | none => rw [hcand] at ha; simp [lvExtend] at ha
    | some a0 =>
      rw [hcand] at ha
      simp only [lvExtend] at ha
      split_ifs at ha with hbd
      · injection ha with ha'; subst ha'
        obtain ⟨ha0_u, ha0_k, ha0_v⟩ := hbd
        set t := List.lcpLen (u.drop a0) (v.drop (a0 + idx - k))
        have ht_u : t ≤ (u.drop a0).length := List.lcpLen_le_length_left _ _
        have ht_v : t ≤ (v.drop (a0 + idx - k)).length := List.lcpLen_le_length_right _ _
        simp only [List.length_drop] at ht_u ht_v
        have hdist_a0 : levenshteinDist (u.take a0) (v.take (a0 + idx - k)) ≤ e + 1 := by
          unfold lvCand at hcand
          dsimp only at hcand
          rcases lvOptMax_mem hcand with hL | hR
          · rcases lvOptMax_mem hL with hStay | hSub
            · rw [hgetPrev idx] at hStay
              simp only [hidx, ↓reduceDIte] at hStay
              exact (ih idx hidx a0 hStay).2.2.2.trans (Nat.le_succ e)
            · rw [hgetPrev idx] at hSub
              simp only [hidx, ↓reduceDIte] at hSub
              cases hprev : (lvTable k u v e)[idx]'(by rw [lvTable_size]; exact hidx) with
              | none => rw [hprev] at hSub; simp at hSub
              | some a' =>
                rw [hprev] at hSub; simp only at hSub
                split_ifs at hSub with hsb
                · injection hSub with ha0_eq; subst ha0_eq
                  have hpre := (ih idx hidx a' hprev).2.2.2
                  have hu_t : u.take (a' + 1) = u.take a' ++ [u[a']'hsb.1] :=
                    List.take_succ_eq_append_getElem hsb.1
                  have hv_t : v.take (a' + 1 + idx - k) =
                      v.take (a' + idx - k) ++ [v[a' + idx - k]'hsb.2.2] := by
                    rw [show a' + 1 + idx - k = (a' + idx - k) + 1 by omega]
                    exact List.take_succ_eq_append_getElem hsb.2.2
                  rw [hu_t, hv_t]
                  have h1 : levenshteinDist [u[a']'hsb.1] [v[a' + idx - k]'hsb.2.2] ≤ 1 := by
                    have hsub1 := editDist_le_cost Costs.unit
                      [EditOp.sub (u[a']'hsb.1) (v[a' + idx - k]'hsb.2.2)]
                    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.src_nil,
                      EditScript.tgt_nil, EditScript.cost_cons, EditScript.cost_nil,
                      EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_sub, List.append_nil,
                      Nat.add_zero] at hsub1
                    exact hsub1.trans (by split_ifs <;> omega)
                  exact (levenshteinDist_append_le _ _ _ _).trans (by omega)
          · rcases lvOptMax_mem hR with hDel | hIns
            · rw [hgetPrev (idx + 1)] at hDel
              split_ifs at hDel with hidx1
              · cases hprev : (lvTable k u v e)[idx + 1]'(by rw [lvTable_size]; exact hidx1) with
                | none => rw [hprev] at hDel; simp at hDel
                | some a' =>
                  rw [hprev] at hDel; simp only at hDel
                  split_ifs at hDel with hdb
                  · injection hDel with ha0_eq; subst ha0_eq
                    have hpre := (ih (idx + 1) hidx1 a' hprev).2.2.2
                    have hu_t : u.take (a' + 1) = u.take a' ++ [u[a']'hdb.1] :=
                      List.take_succ_eq_append_getElem hdb.1
                    have hv_eq : a' + 1 + idx - k = a' + (idx + 1) - k := by omega
                    rw [hu_t, hv_eq, ← List.append_nil (v.take (a' + (idx + 1) - k))]
                    have h1 : levenshteinDist [u[a']'hdb.1] [] ≤ 1 := by
                      simp [levenshteinDist_nil_right]
                    exact (levenshteinDist_append_le _ _ _ _).trans (by omega)
            · split_ifs at hIns with hidx0
              · rw [hgetPrev (idx - 1)] at hIns
                have hidxm : idx - 1 < 2 * k + 1 := by omega
                simp only [hidxm, ↓reduceDIte] at hIns
                cases hprev : (lvTable k u v e)[idx - 1]'(by rw [lvTable_size]; exact hidxm) with
                | none => rw [hprev] at hIns; simp at hIns
                | some a' =>
                  rw [hprev] at hIns; simp only at hIns
                  split_ifs at hIns with hib
                  · injection hIns with ha0_eq; subst ha0_eq
                    have hpre := (ih (idx - 1) hidxm a' hprev).2.2.2
                    have hv_t : v.take (a' + idx - k) =
                        v.take (a' + (idx - 1) - k) ++ [v[a' + (idx - 1) - k]'hib.2.2] := by
                      rw [show a' + idx - k = (a' + (idx - 1) - k) + 1 by omega]
                      exact List.take_succ_eq_append_getElem hib.2.2
                    rw [hv_t, ← List.append_nil (u.take a')]
                    have h1 : levenshteinDist [] [v[a' + (idx - 1) - k]'hib.2.2] ≤ 1 := by
                      simp [levenshteinDist_nil_left]
                    exact (levenshteinDist_append_le _ _ _ _).trans (by omega)
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [show a0 + t + idx - k = (a0 + idx - k) + t by omega]
        exact (levenshteinDist_take_add_lcp u v a0 (a0 + idx - k)).trans hdist_a0

/-- Bounds on any `some a0` returned by `lvCand` on a sound `lvTable` row. -/
private theorem lvCand_bounds {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α)
    (e idx : ℕ) (hidx : idx < 2 * k + 1) {a0 : ℕ}
    (hcand : lvCand u v k idx (lvTable k u v e) = some a0) :
    a0 ≤ u.length ∧ k ≤ a0 + idx ∧ a0 + idx - k ≤ v.length := by
  have hgetPrev : ∀ j, ((lvTable k u v e)[j]?).join =
      if hj : j < 2 * k + 1 then (lvTable k u v e)[j]'(by rw [lvTable_size]; exact hj)
      else none := by
    intro j
    by_cases hj : j < 2 * k + 1
    · have hj' : j < (lvTable k u v e).size := by rw [lvTable_size]; exact hj
      simp [Array.getElem?_eq_getElem hj', hj]
    · have hj' : (lvTable k u v e).size ≤ j := by rw [lvTable_size]; omega
      simp [Array.getElem?_eq_none hj', hj]
  unfold lvCand at hcand
  dsimp only at hcand
  rcases lvOptMax_mem hcand with hL | hR
  · rcases lvOptMax_mem hL with hStay | hSub
    · rw [hgetPrev idx] at hStay; simp only [hidx, ↓reduceDIte] at hStay
      have hs := lvTable_sound k u v e idx hidx a0 hStay; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    · rw [hgetPrev idx] at hSub; simp only [hidx, ↓reduceDIte] at hSub
      cases hprev : (lvTable k u v e)[idx]'(by rw [lvTable_size]; exact hidx) with
      | none => rw [hprev] at hSub; simp at hSub
      | some a' =>
        rw [hprev] at hSub; simp only at hSub
        split_ifs at hSub with hb
        · injection hSub with heq; subst heq; omega
  · rcases lvOptMax_mem hR with hDel | hIns
    · rw [hgetPrev (idx + 1)] at hDel
      split_ifs at hDel with hidx1
      · cases hprev : (lvTable k u v e)[idx + 1]'(by rw [lvTable_size]; exact hidx1) with
        | none => rw [hprev] at hDel; simp at hDel
        | some a' =>
          rw [hprev] at hDel; simp only at hDel
          split_ifs at hDel with hb
          · injection hDel with heq; subst heq; omega
    · split_ifs at hIns with hidx0
      · rw [hgetPrev (idx - 1)] at hIns
        have hidxm : idx - 1 < 2 * k + 1 := by omega
        simp only [hidxm, ↓reduceDIte] at hIns
        cases hprev : (lvTable k u v e)[idx - 1]'(by rw [lvTable_size]; exact hidxm) with
        | none => rw [hprev] at hIns; simp at hIns
        | some a' =>
          rw [hprev] at hIns; simp only at hIns
          split_ifs at hIns with hb
          · injection hIns with heq; subst heq; omega

/-- Monotonicity of `lvTable` across edit-budget steps (`cStay` preserves every entry). -/
private theorem lvTable_step_mono {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α)
    (e idx : ℕ) (hidx : idx < 2 * k + 1) {a : ℕ}
    (h : (lvTable k u v e)[idx]'(by rw [lvTable_size]; exact hidx) = some a) :
    ∃ a', (lvTable k u v (e + 1))[idx]'(by rw [lvTable_size]; exact hidx) = some a' ∧ a ≤ a' := by
  have hstay : ((lvTable k u v e)[idx]?).join = some a := by
    have hj : idx < (lvTable k u v e).size := by rw [lvTable_size]; exact hidx
    simp [Array.getElem?_eq_getElem hj, h]
  obtain ⟨c1, hc1, h1⟩ := lvOptMax_ge_left (o₂ := _) hstay
  obtain ⟨c2, hc2, h2⟩ := lvOptMax_ge_left (o₂ := _) hc1
  have hbd := lvCand_bounds k u v e idx hidx hc2
  refine ⟨c2 + List.lcpLen (u.drop c2) (v.drop (c2 + idx - k)), ?_, by omega⟩
  simp only [lvTable, lvStep, Array.getElem_ofFn]
  unfold lvCand
  dsimp only
  rw [hc2]
  simp [lvExtend, hbd]

/-- Three-case dominance predicate for Landau–Vishkin completeness: either diagonal `idx`
reaches `≥ a`, or some diagonal reached `u.length`, or some diagonal reached `v.length` with
surplus `a + (v.length - b) ≤ a'`. -/
private def LvDominates {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) (e a b : ℕ) : Prop :=
  (∃ (idx : ℕ) (hidx : idx < 2 * k + 1) (a' : ℕ),
    (lvTable k u v e)[idx]'(by rw [lvTable_size]; exact hidx) = some a' ∧
    b + k = a + idx ∧ a ≤ a') ∨
  (∃ (j : ℕ) (hj : j < 2 * k + 1),
    (lvTable k u v e)[j]'(by rw [lvTable_size]; exact hj) = some u.length) ∨
  (∃ (j : ℕ) (hj : j < 2 * k + 1) (a' : ℕ),
    (lvTable k u v e)[j]'(by rw [lvTable_size]; exact hj) = some a' ∧
    k ≤ a' + j ∧ a' + j - k = v.length ∧ a + (v.length - b) ≤ a')

private theorem lvDominates_step_preserve_end {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α)
    (e a b : ℕ) (h : LvDominates k u v e a b) : LvDominates k u v (e + 1) a b := by
  rcases h with ⟨idx, hidx, a', ha', hdiag, hle⟩ | ⟨j, hj, hju⟩ | ⟨j, hj, a', ha', hk, hv, hle⟩
  · obtain ⟨a'', ha'', hge⟩ := lvTable_step_mono k u v e idx hidx ha'
    exact Or.inl ⟨idx, hidx, a'', ha'', hdiag, hle.trans hge⟩
  · obtain ⟨a'', ha'', hge⟩ := lvTable_step_mono k u v e j hj hju
    have hle_u := (lvTable_sound k u v (e + 1) j hj a'' ha'').1
    have heq : a'' = u.length := le_antisymm hle_u hge
    exact Or.inr (Or.inl ⟨j, hj, heq ▸ ha''⟩)
  · obtain ⟨a'', ha'', hge⟩ := lvTable_step_mono k u v e j hj ha'
    have hs := lvTable_sound k u v (e + 1) j hj a'' ha''
    exact Or.inr (Or.inr ⟨j, hj, a'', ha'', hs.2.1, by omega, hle.trans hge⟩)

/-- Completeness of `lvTable` under `LvDominates` for all `e ≤ k`. -/
private theorem lvTable_complete {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) :
    ∀ e ≤ k, ∀ a b, a ≤ u.length → b ≤ v.length →
      levenshteinDist (u.take a) (v.take b) ≤ e → LvDominates k u v e a b := by
  intro e
  induction e with
  | zero =>
    intro _ a b ha hb hdist
    have heq : u.take a = v.take b :=
      (levenshteinDist_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hdist)
    have hlen : a = b := by
      have := congrArg List.length heq
      simp only [List.length_take, Nat.min_eq_left ha, Nat.min_eq_left hb] at this
      exact this
    subst hlen
    refine Or.inl ⟨k, by omega, List.lcpLen u v, by simp [lvTable, lvInit], rfl, ?_⟩
    exact List.le_lcpLen_iff.mpr ⟨ha, hb, heq⟩
  | succ e ih =>
    intro hek a b ha hb hdist
    by_cases hle : levenshteinDist (u.take a) (v.take b) ≤ e
    · exact lvDominates_step_preserve_end k u v e a b (ih (by omega) a b ha hb hle)
    · -- Split the optimal script of cost `e + 1` at its last edit operation.
      have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit (u.take a) (v.take b)
      set s := optScript Costs.unit (u.take a) (v.take b)
      have hcost_eq : EditScript.cost Costs.unit s = e + 1 := by
        have : EditScript.cost Costs.unit s = levenshteinDist (u.take a) (v.take b) := hcost
        omega
      obtain ⟨s₁, op, s₂, hsplit, _, hs2_cost, hs1_cost⟩ :=
        editScript_split_last_edit (by omega : 0 < EditScript.cost Costs.unit s)
      have hs1_c : EditScript.cost Costs.unit s₁ = e := by omega
      have hs2_eq : EditScript.src s₂ = EditScript.tgt s₂ :=
        editScript_cost_zero_src_eq_tgt hs2_cost
      have hsrc_split : u.take a = EditScript.src s₁ ++ op.src ++ EditScript.src s₂ := by
        rw [← hsrc, hsplit, EditScript.src_append, EditScript.src_append,
          EditScript.src_cons, EditScript.src_nil, List.append_nil]
      have htgt_split : v.take b = EditScript.tgt s₁ ++ op.tgt ++ EditScript.tgt s₂ := by
        rw [← htgt, hsplit, EditScript.tgt_append, EditScript.tgt_append,
          EditScript.tgt_cons, EditScript.tgt_nil, List.append_nil]
      set a₁ := (EditScript.src s₁).length
      set b₁ := (EditScript.tgt s₁).length
      have hlen_u := congrArg List.length hsrc_split
      have hlen_v := congrArg List.length htgt_split
      simp only [List.length_take, Nat.min_eq_left ha, Nat.min_eq_left hb,
        List.length_append] at hlen_u hlen_v
      have hs2_len : (EditScript.src s₂).length = (EditScript.tgt s₂).length :=
        congrArg List.length hs2_eq
      have hu1 : u.take a₁ = EditScript.src s₁ := by
        have := congrArg (List.take a₁) hsrc_split
        rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.take_left] at this
        exact this
      have hv1 : v.take b₁ = EditScript.tgt s₁ := by
        have := congrArg (List.take b₁) htgt_split
        rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.take_left] at this
        exact this
      have hdist1 : levenshteinDist (u.take a₁) (v.take b₁) ≤ e := by
        rw [hu1, hv1, ← hs1_c]; exact editDist_le_cost Costs.unit s₁
      have hih := ih (by omega) a₁ b₁ (by omega) (by omega) hdist1
      -- Helper to close diagonal `idx` via `lvExtend` given candidate `a0 ≥ c` and match `s₂`.
      have hfinish_diag : ∀ (idx : ℕ) (hidx : idx < 2 * k + 1) (c : ℕ),
          b + k = a + idx →
          (∃ a0, lvCand u v k idx (lvTable k u v e) = some a0 ∧ c ≤ a0) →
          c ≤ a → c = a₁ + op.src.length → c + idx - k = b₁ + op.tgt.length →
          LvDominates k u v (e + 1) a b := by
        intro idx hidx c hdiag ⟨a0, ha0_eq, hca0⟩ hca hc1 hc2
        have ha0_bd := lvCand_bounds k u v e idx hidx ha0_eq
        refine Or.inl ⟨idx, hidx, a0 + List.lcpLen (u.drop a0) (v.drop (a0 + idx - k)), ?_,
          hdiag, ?_⟩
        · simp only [lvTable, lvStep, Array.getElem_ofFn]; rw [ha0_eq]; simp [lvExtend, ha0_bd]
        · by_cases ha0a : a ≤ a0
          · omega
          · have hmatch : (u.drop c).take (a - c) = (v.drop (c + idx - k)).take (a - c) := by
              have hbu : (u.drop c).take (a - c) = EditScript.src s₂ := by
                have := congrArg (List.drop c) hsrc_split
                rw [List.drop_take, List.drop_left' (by simp; omega)] at this
                exact this
              have hbv : (v.drop (c + idx - k)).take (a - c) = EditScript.tgt s₂ := by
                have := congrArg (List.drop (c + idx - k)) htgt_split
                rw [List.drop_take, show b - (c + idx - k) = a - c by omega,
                  List.drop_left' (by simp; omega)] at this
                exact this
              rw [hbu, hbv, hs2_eq]
            have hlcp_ge : a - a0 ≤ List.lcpLen (u.drop a0) (v.drop (a0 + idx - k)) := by
              rw [List.le_lcpLen_iff]
              refine ⟨by simp; omega, by simp; omega, ?_⟩
              have hdu : (u.drop a0).take (a - a0) =
                  ((u.drop c).take (a - c)).drop (a0 - c) := by
                rw [List.drop_take, List.drop_drop, show c + (a0 - c) = a0 by omega,
                  show a - c - (a0 - c) = a - a0 by omega]
              have hdv : (v.drop (a0 + idx - k)).take (a - a0) =
                  ((v.drop (c + idx - k)).take (a - c)).drop (a0 - c) := by
                rw [List.drop_take, List.drop_drop,
                  show (c + idx - k) + (a0 - c) = a0 + idx - k by omega,
                  show a - c - (a0 - c) = a - a0 by omega]
              rw [hdu, hdv, hmatch]
            omega
      -- Dispatch on the 3 cases of `hih`.
      rcases hih with ⟨idx₁, hidx₁, a', ha', hdiag₁, ha1_le⟩ | ⟨j, hj, hju⟩ |
        ⟨j, hj, a', ha', hjk, hjv, hsurp⟩
      · -- IH Case 1: exact diagonal `idx₁` with `a₁ ≤ a'`.
        have hpre := lvTable_sound k u v e idx₁ hidx₁ a' ha'
        have hget1 : ((lvTable k u v e)[idx₁]?).join = some a' := by
          have hj : idx₁ < (lvTable k u v e).size := by rw [lvTable_size]; exact hidx₁
          simp [Array.getElem?_eq_getElem hj, ha']
        cases op with
        | sub x y =>
          simp only [EditOp.src, EditOp.tgt, List.length_singleton] at hlen_u hlen_v
          by_cases hau : a' = u.length
          · exact lvDominates_step_preserve_end k u v e a b
              (Or.inr (Or.inl ⟨idx₁, hidx₁, hau ▸ ha'⟩))
          · by_cases hav : a' + idx₁ - k = v.length
            · exact lvDominates_step_preserve_end k u v e a b
                (Or.inr (Or.inr ⟨idx₁, hidx₁, a', ha', hpre.2.1, hav, by omega⟩))
            · have hsub : (match ((lvTable k u v e)[idx₁]?).join with
                  | some a'' => if a'' < u.length ∧ k ≤ a'' + idx₁ ∧ a'' + idx₁ - k < v.length
                      then some (a'' + 1) else none
                  | none => none) = some (a' + 1) := by
                rw [hget1]; simp [show a' < u.length by omega, hpre.2.1,
                  show a' + idx₁ - k < v.length by omega]
              obtain ⟨c1, hc1, h1⟩ := lvOptMax_ge_right (o₁ := _) hsub
              obtain ⟨c2, hc2, h2⟩ := lvOptMax_ge_left (o₂ := _) hc1
              exact hfinish_diag idx₁ hidx₁ (a₁ + 1) (by omega)
                ⟨c2, hc2, by omega⟩ (by omega) rfl (by simp [EditOp.tgt]; omega)
        | del x =>
          simp only [EditOp.src, EditOp.tgt, List.length_singleton,
            List.length_nil] at hlen_u hlen_v
          by_cases hau : a' = u.length
          · exact lvDominates_step_preserve_end k u v e a b
              (Or.inr (Or.inl ⟨idx₁, hidx₁, hau ▸ ha'⟩))
          · have hdiff1 := levenshteinDist_length_diff_le (u.take a₁) (v.take b₁)
            simp only [List.length_take, Nat.min_eq_left (by omega : a₁ ≤ u.length),
              Nat.min_eq_left (by omega : b₁ ≤ v.length)] at hdiff1
            have hidx₁_pos : 0 < idx₁ := by omega
            set idx := idx₁ - 1
            have hidx_lt : idx < 2 * k + 1 := by omega
            have hdel : (match ((lvTable k u v e)[idx + 1]?).join with
                | some a'' =>
                  if a'' < u.length ∧ k ≤ a'' + (idx + 1) ∧ a'' + (idx + 1) - k ≤ v.length
                  then some (a'' + 1) else none
                | none => none) = some (a' + 1) := by
              rw [show idx + 1 = idx₁ by omega, hget1]
              simp [show a' < u.length by omega, hpre.2.1, hpre.2.2.1]
            obtain ⟨c1, hc1, h1⟩ := lvOptMax_ge_left (o₂ := _) hdel
            obtain ⟨c2, hc2, h2⟩ := lvOptMax_ge_right (o₁ := _) hc1
            exact hfinish_diag idx hidx_lt (a₁ + 1) (by omega)
              ⟨c2, hc2, by omega⟩ (by omega) rfl (by simp [EditOp.tgt]; omega)
        | ins y =>
          simp only [EditOp.src, EditOp.tgt, List.length_singleton,
            List.length_nil] at hlen_u hlen_v
          by_cases hav : a' + idx₁ - k = v.length
          · exact lvDominates_step_preserve_end k u v e a b
              (Or.inr (Or.inr ⟨idx₁, hidx₁, a', ha', hpre.2.1, hav, by omega⟩))
          · have hdiff1 := levenshteinDist_length_diff_le (u.take a₁) (v.take b₁)
            simp only [List.length_take, Nat.min_eq_left (by omega : a₁ ≤ u.length),
              Nat.min_eq_left (by omega : b₁ ≤ v.length)] at hdiff1
            set idx := idx₁ + 1
            have hidx_lt : idx < 2 * k + 1 := by omega
            have hins : (if 0 < idx then
                match ((lvTable k u v e)[idx - 1]?).join with
                | some a'' =>
                  if a'' ≤ u.length ∧ k ≤ a'' + (idx - 1) ∧ a'' + (idx - 1) - k < v.length
                  then some a'' else none
                | none => none
              else none) = some a' := by
              simp only [show 0 < idx by omega, ↓reduceIte, show idx - 1 = idx₁ by omega, hget1]
              simp [hpre.1, hpre.2.1, show a' + idx₁ - k < v.length by omega]
            obtain ⟨c1, hc1, h1⟩ := lvOptMax_ge_right (o₁ := _) hins
            obtain ⟨c2, hc2, h2⟩ := lvOptMax_ge_right (o₁ := _) hc1
            exact hfinish_diag idx hidx_lt a₁ (by omega)
              ⟨c2, hc2, by omega⟩ (by omega) (by simp [EditOp.src]) (by simp [EditOp.tgt]; omega)
      · -- IH Case 2: already reached `u.length`.
        exact lvDominates_step_preserve_end k u v e a b (Or.inr (Or.inl ⟨j, hj, hju⟩))
      · -- IH Case 3: already reached `v.length` with surplus `a₁ + (v.length - b₁) ≤ a'`.
        cases op with
        | sub x y =>
          simp only [EditOp.src, EditOp.tgt, List.length_singleton] at hlen_u hlen_v
          exact lvDominates_step_preserve_end k u v e a b
            (Or.inr (Or.inr ⟨j, hj, a', ha', hjk, hjv, by omega⟩))
        | ins y =>
          simp only [EditOp.src, EditOp.tgt, List.length_singleton,
            List.length_nil] at hlen_u hlen_v
          exact lvDominates_step_preserve_end k u v e a b
            (Or.inr (Or.inr ⟨j, hj, a', ha', hjk, hjv, by omega⟩))
        | del x =>
          simp only [EditOp.src, EditOp.tgt, List.length_singleton,
            List.length_nil] at hlen_u hlen_v
          have hpre := lvTable_sound k u v e j hj a' ha'
          by_cases hau : a' = u.length
          · exact lvDominates_step_preserve_end k u v e a b
              (Or.inr (Or.inl ⟨j, hj, hau ▸ ha'⟩))
          · -- Since `dist(u[:a'], v[:v.length]) ≤ e < k`, `a' - v.length = k - j ≤ e < k`,
            -- so `0 < j`.
            have hdiff := levenshteinDist_length_diff_le (u.take a') (v.take (a' + j - k))
            simp only [List.length_take, Nat.min_eq_left hpre.1,
              Nat.min_eq_left hpre.2.2.1] at hdiff
            have hj_pos : 0 < j := by omega
            set j' := j - 1
            have hj'_lt : j' < 2 * k + 1 := by omega
            have hgetj : ((lvTable k u v e)[j' + 1]?).join = some a' := by
              rw [show j' + 1 = j by omega]
              have hsz : j < (lvTable k u v e).size := by rw [lvTable_size]; exact hj
              simp [Array.getElem?_eq_getElem hsz, ha']
            have hdel : (match ((lvTable k u v e)[j' + 1]?).join with
                | some a'' => if a'' < u.length ∧ k ≤ a'' + (j' + 1) ∧ a'' + (j' + 1) - k ≤ v.length
                    then some (a'' + 1) else none
                | none => none) = some (a' + 1) := by
              rw [hgetj]; simp [show a' < u.length by omega, show k ≤ a' + (j' + 1) by omega,
                show a' + (j' + 1) - k ≤ v.length by omega]
            obtain ⟨c1, hc1, h1⟩ := lvOptMax_ge_left (o₂ := _) hdel
            obtain ⟨c2, hc2, h2⟩ := lvOptMax_ge_right (o₁ := _) hc1
            have hbd := lvCand_bounds k u v e j' hj'_lt hc2
            set a'' := c2 + List.lcpLen (u.drop c2) (v.drop (c2 + j' - k))
            have ha''_eq : (lvTable k u v (e + 1))[j']'(by rw [lvTable_size]; exact hj'_lt) =
                some a'' := by
              simp only [lvTable, lvStep, Array.getElem_ofFn]
              unfold lvCand; dsimp only; rw [hc2]; simp [lvExtend, hbd, a'']
            have hs'' := lvTable_sound k u v (e + 1) j' hj'_lt a'' ha''_eq
            exact Or.inr (Or.inr ⟨j', hj'_lt, a'', ha''_eq, hs''.2.1, by omega, by omega⟩)

/-- Helper connecting `Array.foldl max` to elementwise supremum. -/
private theorem foldl_max_opt_spec (arr : Array (Option ℕ)) :
    (∀ i (hi : i < arr.size) a, arr[i]'hi = some a →
      a ≤ arr.foldl (fun acc o => max acc (o.getD 0)) 0) ∧
    (∀ M, (∀ i (hi : i < arr.size) a, arr[i]'hi = some a → a ≤ M) →
      arr.foldl (fun acc o => max acc (o.getD 0)) 0 ≤ M) := by
  have hlist : ∀ (xs : List (Option ℕ)) (init : ℕ),
      init ≤ xs.foldl (fun acc o => max acc (o.getD 0)) init ∧
      (∀ o ∈ xs, ∀ a, o = some a → a ≤ xs.foldl (fun acc o => max acc (o.getD 0)) init) ∧
      (∀ M, init ≤ M → (∀ o ∈ xs, ∀ a, o = some a → a ≤ M) →
        xs.foldl (fun acc o => max acc (o.getD 0)) init ≤ M) := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_rfl, by simp, fun _ h _ => h⟩
    | cons o xs ih =>
      intro init
      have h1 := ih (max init (o.getD 0))
      refine ⟨(le_max_left _ _).trans h1.1, ?_, ?_⟩
      · intro x hx a hxa
        rcases List.mem_cons.mp hx with rfl | hx'
        · subst hxa; exact (le_max_right _ _).trans h1.1
        · exact h1.2.1 x hx' a hxa
      · intro M hM hall
        refine h1.2.2 M (max_le hM ?_) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        cases ho : o with
        | none => simp
        | some a => exact hall o List.mem_cons_self a ho
  have h := hlist arr.toList 0
  rw [← Array.foldl_toList]
  refine ⟨fun i hi a ha => h.2.1 arr[i] (Array.getElem_mem_toList hi) a ha, fun M hM => ?_⟩
  refine h.2.2 M (Nat.zero_le M) fun o ho a hoa => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  exact hM i (by simpa using hi) a hoa

/-- Exactness of the Landau–Vishkin `2k + 1` diagonal DP (`main.tex:416`, Fig. 2):
`landauVishkinLcpEdit k u v = lcpEdit k u v` for all strings `u, v` and error budget `k`,
using `1 + k * (2 * k + 1) = O(k^2)` LCE queries and `2 * k + 1 = O(k)` array cells. -/
theorem landauVishkinLcpEdit_eq {α : Type*} [DecidableEq α] (k : ℕ) (u v : List α) :
    landauVishkinLcpEdit k u v = lcpEdit k u v := by
  have hfold := foldl_max_opt_spec (lvTable k u v k)
  refine le_antisymm ?_ ?_
  · refine hfold.2 (lcpEdit k u v) fun i hi a ha => ?_
    have hi' : i < 2 * k + 1 := by rwa [lvTable_size] at hi
    have hs := lvTable_sound k u v k i hi' a ha
    exact le_lcpEdit_iff.mpr ⟨hs.1, a + i - k, hs.2.2.1, hs.2.2.2⟩
  · set m := lcpEdit k u v
    obtain ⟨hm_u, m', hm'_v, hdist⟩ := le_lcpEdit_iff.mp (le_rfl : m ≤ lcpEdit k u v)
    have hdom := lvTable_complete k u v k le_rfl m m' hm_u hm'_v hdist
    rcases hdom with ⟨idx, hidx, a', ha', _, hle⟩ | ⟨j, hj, hju⟩ | ⟨j, hj, a', ha', _, _, hle⟩
    · exact hle.trans (hfold.1 idx (by rw [lvTable_size]; exact hidx) a' ha')
    · exact hm_u.trans (hfold.1 j (by rw [lvTable_size]; exact hj) u.length hju)
    · exact (by omega : m ≤ a').trans (hfold.1 j (by rw [lvTable_size]; exact hj) a' ha')

end LandauVishkin

section HammingNeighborhood

/-- Pruned `k`-substitution neighborhood (`main.tex:352-353`, Fig. 1): generates every string `z`
of length `w.length` with `hammingListDist w z ≤ k`, never repeating a string. -/
def hammingBall {σ : ℕ} : ℕ → List (Fin σ) → List (List (Fin σ))
  | _, [] => [[]]
  | 0, w => [w]
  | k + 1, a :: w =>
    (hammingBall (k + 1) w).map (a :: ·) ++
    ((List.finRange σ).filter (· ≠ a)).flatMap fun c =>
      (hammingBall k w).map (c :: ·)

/-- Exact membership characterization of `hammingBall`: `z ∈ hammingBall k w` iff
`z.length = w.length ∧ hammingPrefixCount w z ≤ k`. -/
theorem mem_hammingBall_iff {σ : ℕ} (k : ℕ) (w z : List (Fin σ)) :
    z ∈ hammingBall k w ↔ z.length = w.length ∧ hammingPrefixCount w z ≤ k := by
  induction k generalizing w z with
  | zero =>
    cases w with
    | nil =>
      simp only [hammingBall, List.mem_singleton, List.length_nil]
      constructor
      · rintro rfl; simp
      · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
    | cons a w =>
      simp only [hammingBall, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, by simp⟩
      · rintro ⟨hl, hd⟩
        exact ((hammingPrefixCount_eq_zero_iff hl.symm).mp (Nat.eq_zero_of_le_zero hd)).symm
  | succ k ihk =>
    induction w generalizing z with
    | nil =>
      simp only [hammingBall, List.mem_singleton, List.length_nil]
      constructor
      · rintro rfl; simp
      · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
    | cons a w ihw =>
      simp only [hammingBall, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq]
      cases z with
      | nil => simp
      | cons b zs =>
        simp only [List.cons.injEq, List.length_cons, hammingPrefixCount_cons]
        constructor
        · rintro (⟨zs', hmem, rfl, rfl⟩ | ⟨c, hcne, zs', hmem, rfl, rfl⟩)
          · obtain ⟨hl, hd⟩ := (ihw zs').mp hmem
            exact ⟨by omega, by simpa using hd⟩
          · obtain ⟨hl, hd⟩ := (ihk w zs').mp hmem
            have hne : a ≠ c := Ne.symm hcne
            exact ⟨by omega, by simp only [hne, ↓reduceIte]; omega⟩
        · rintro ⟨hl, hd⟩
          by_cases hab : a = b
          · subst hab
            left
            simp only [↓reduceIte, Nat.zero_add] at hd
            exact ⟨zs, (ihw zs).mpr ⟨by omega, hd⟩, rfl, rfl⟩
          · right
            simp only [hab, ↓reduceIte] at hd
            exact ⟨b, Ne.symm hab, zs, (ihk w zs).mpr ⟨by omega, by omega⟩, rfl, rfl⟩

/-- Equivalent membership characterization in terms of `WithTop`-valued `hammingListDist`. -/
theorem mem_hammingBall_iff_dist {σ : ℕ} (k : ℕ) (w z : List (Fin σ)) :
    z ∈ hammingBall k w ↔ hammingListDist w z ≤ (k : ℕ) := by
  rw [mem_hammingBall_iff]
  by_cases hlen : w.length = z.length
  · rw [hammingListDist_eq_prefixCount hlen]
    exact ⟨fun ⟨_, hd⟩ => WithTop.coe_le_coe.mpr hd,
      fun hd => ⟨hlen.symm, WithTop.coe_le_coe.mp hd⟩⟩
  · have htop : hammingListDist w z = ⊤ := hammingListDist_of_ne_length hlen
    rw [htop]
    simp [Ne.symm hlen]

/-- `hammingBall k w` is duplicate-free (`main.tex:352-353`). -/
theorem hammingBall_nodup {σ : ℕ} (k : ℕ) (w : List (Fin σ)) :
    (hammingBall k w).Nodup := by
  induction k generalizing w with
  | zero => cases w <;> simp [hammingBall]
  | succ k ihk =>
    induction w with
    | nil => simp [hammingBall]
    | cons a w ihw =>
      simp only [hammingBall, List.nodup_append]
      refine ⟨ihw.map List.cons_injective, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun c _ => (ihk w).map List.cons_injective, ?_⟩
        refine ((List.nodup_finRange σ).filter _).imp_of_mem fun {c₁ c₂} _ _ hne => ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂
        exact hne (List.cons.inj heq).1.symm
      · intro x hx₁ y hy₂ heq
        subst heq
        obtain ⟨zs, _, h1⟩ := List.mem_map.mp hx₁
        obtain ⟨c, hc, hmem2⟩ := List.mem_flatMap.mp hy₂
        obtain ⟨zs', _, h2⟩ := List.mem_map.mp hmem2
        rw [← h1] at h2
        have hcne : c ≠ a := by simpa using (List.mem_filter.mp hc).2
        exact hcne (List.cons.inj h2).1

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

/-- Pascal-identity upper bound on `hammingBall` size valid for all `k, w` (`σ ≥ 1`). -/
theorem hammingBall_length_le {σ : ℕ} (hσ : 1 ≤ σ) (k : ℕ) (w : List (Fin σ)) :
    (hammingBall k w).length ≤ (2 * σ) ^ k * (w.length + k).choose k := by
  induction k generalizing w with
  | zero => cases w <;> simp [hammingBall]
  | succ k ihk =>
    induction w with
    | nil =>
      simp only [hammingBall, List.length_singleton, List.length_nil, Nat.zero_add,
        Nat.choose_self, Nat.mul_one]
      exact Nat.one_le_pow _ _ (by omega)
    | cons a w ihw =>
      simp only [hammingBall, List.length_append, List.length_map, List.length_flatMap,
        List.length_cons]
      have hfilt_le : ((List.finRange σ).filter (· ≠ a)).length ≤ σ :=
        (List.length_filter_le _ _).trans (by simp)
      rw [list_sum_map_const]
      have h2 := ihk w
      have hpascal : (w.length + 1 + (k + 1)).choose (k + 1) =
          (w.length + (k + 1)).choose (k + 1) + (w.length + (k + 1)).choose k := by
        rw [show w.length + 1 + (k + 1) = (w.length + (k + 1)) + 1 by omega, Nat.choose_succ_succ,
          Nat.add_comm]
      rw [hpascal, Nat.mul_add]
      have hterm2 : ((List.finRange σ).filter (· ≠ a)).length * (hammingBall k w).length ≤
          (2 * σ) ^ (k + 1) * (w.length + (k + 1)).choose k := by
        calc
          ((List.finRange σ).filter (· ≠ a)).length * (hammingBall k w).length
              ≤ σ * ((2 * σ) ^ k * (w.length + k).choose k) := Nat.mul_le_mul hfilt_le h2
          _ ≤ (2 * σ) * ((2 * σ) ^ k * (w.length + (k + 1)).choose k) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega)))
          _ = (2 * σ) ^ (k + 1) * (w.length + (k + 1)).choose k := by
              rw [pow_succ', ← Nat.mul_assoc]
      omega

/-- Factorial form of the `hammingBall` cardinality bound (`main.tex:352-353`):
`(hammingBall k w).length * k! ≤ (2 * σ * (w.length + k)) ^ k`. -/
theorem hammingBall_length_factorial_le {σ : ℕ} (hσ : 1 ≤ σ) (k : ℕ) (w : List (Fin σ)) :
    (hammingBall k w).length * k.factorial ≤ (2 * σ * (w.length + k)) ^ k := by
  have h1 := hammingBall_length_le hσ k w
  have hch : (w.length + k).choose k * k.factorial ≤ (w.length + k) ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (w.length + k) k
  calc
    (hammingBall k w).length * k.factorial
        ≤ ((2 * σ) ^ k * (w.length + k).choose k) * k.factorial :=
      Nat.mul_le_mul_right _ h1
    _ = (2 * σ) ^ k * ((w.length + k).choose k * k.factorial) := by ring
    _ ≤ (2 * σ) ^ k * (w.length + k) ^ k := Nat.mul_le_mul_left _ hch
    _ = (2 * σ * (w.length + k)) ^ k := by rw [← mul_pow]

/-- Self-match safety (`main.tex:383`): if a substituted string `z` disagrees with `w` at leftmost
position `p₀`, then `List.lcpLen z w = p₀`. -/
theorem selfMatch_lcpLen_eq_firstDiff {α : Type*} [DecidableEq α] {z w : List α} {p₀ : ℕ}
    (hz : p₀ < z.length) (hw : p₀ < w.length)
    (hpre : ∀ j (hj : j < p₀), z[j]'(by omega) = w[j]'(by omega))
    (hdiff : z[p₀]'hz ≠ w[p₀]'hw) :
    List.lcpLen z w = p₀ := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have h := List.le_lcpLen_iff.mp (Nat.succ_le_of_lt hgt)
    have h1 : (z.take (p₀ + 1))[p₀]'(by simp; omega) = z[p₀]'hz := List.getElem_take
    have h2 : (w.take (p₀ + 1))[p₀]'(by simp; omega) = w[p₀]'hw := List.getElem_take
    rw [← h1, ← h2] at hdiff
    exact hdiff (by simp [h.2.2])
  · rw [List.le_lcpLen_iff]
    refine ⟨by omega, by omega, List.ext_getElem (by simp; omega) fun j hj _ => ?_⟩
    have hj' : j < p₀ := by simp only [List.length_take] at hj; omega
    simp only [List.getElem_take]
    exact hpre j hj'

end HammingNeighborhood

section EditNeighborhood

/-- Element of the edit-distance `k`-error neighborhood (`main.tex:413`): transformed string `word`
together with its deletion count `del` and insertion count `ins`. -/
structure EditNeighbor (σ : ℕ) where
  /-- Transformed word `z`. -/
  word : List (Fin σ)
  /-- Number of deletions applied. -/
  del : ℕ
  /-- Number of insertions applied. -/
  ins : ℕ
  deriving DecidableEq

/-- Edit-distance `k`-error neighborhood (`main.tex:413`): generates `(z, del, ins)` for all edit
scripts of cost `≤ k` transforming `w` into `z`. -/
def editBall {σ : ℕ} : ℕ → List (Fin σ) → List (EditNeighbor σ)
  | 0, w => [⟨w, 0, 0⟩]
  | k + 1, [] =>
    ⟨[], 0, 0⟩ :: (List.finRange σ).flatMap fun c =>
      (editBall k []).map fun nb => ⟨c :: nb.word, nb.del, nb.ins + 1⟩
  | k + 1, a :: w =>
    (editBall (k + 1) w).map (fun nb => ⟨a :: nb.word, nb.del, nb.ins⟩) ++
    (editBall k w).map (fun nb => ⟨nb.word, nb.del + 1, nb.ins⟩) ++
    ((List.finRange σ).filter (· ≠ a)).flatMap (fun c =>
      (editBall k w).map fun nb => ⟨c :: nb.word, nb.del, nb.ins⟩) ++
    (List.finRange σ).flatMap (fun c =>
      (editBall k (a :: w)).map fun nb => ⟨c :: nb.word, nb.del, nb.ins + 1⟩)

/-- Every element of `editBall k u₀` is witnessed by an edit script of cost `≤ k` with matching
`src`, `tgt`, `del`, and `ins` counts. -/
theorem editBall_sound {σ : ℕ} (k : ℕ) (u₀ : List (Fin σ)) :
    ∀ nb ∈ editBall k u₀,
      ∃ s : EditScript (Fin σ),
        EditScript.src s = u₀ ∧
        EditScript.tgt s = nb.word ∧
        EditScript.cost Costs.unit s ≤ k ∧
        scriptDelCount s = nb.del ∧
        scriptInsCount s = nb.ins := by
  induction k generalizing u₀ with
  | zero =>
    intro nb hnb
    simp only [editBall, List.mem_singleton] at hnb; subst hnb
    have hm := matchScript_spec u₀
    exact ⟨matchScript u₀, hm.1, hm.2.1, hm.2.2.1.le, hm.2.2.2.1, hm.2.2.2.2⟩
  | succ k ihk =>
    induction u₀ with
    | nil =>
      intro nb hnb
      simp only [editBall, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hnb
      rcases hnb with rfl | ⟨c, nb', hmem, rfl⟩
      · exact ⟨[], EditScript.src_nil, EditScript.tgt_nil, by simp [EditScript.cost_nil], rfl, rfl⟩
      · obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := ihk [] nb' hmem
        refine ⟨.ins c :: s, ?_, ?_, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hsrc]
        · simp [EditScript.tgt_cons, EditOp.tgt, htgt]
        · simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins]; omega
        · simp [scriptDelCount, hdel]
        · simp [scriptInsCount, hins]
    | cons a w ihw =>
      intro nb hnb
      simp only [editBall, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hnb
      rcases hnb with (((⟨nb', hmem, rfl⟩ | ⟨nb', hmem, rfl⟩) | ⟨c, hcne, nb', hmem, rfl⟩) |
        ⟨c, nb', hmem, rfl⟩)
      · obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := ihw nb' hmem
        refine ⟨.sub a a :: s, ?_, ?_, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hsrc]
        · simp [EditScript.tgt_cons, EditOp.tgt, htgt]
        · simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub, ↓reduceIte]; omega
        · simp [scriptDelCount, hdel]
        · simp [scriptInsCount, hins]
      · obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := ihk w nb' hmem
        refine ⟨.del a :: s, ?_, ?_, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hsrc]
        · simp [EditScript.tgt_cons, EditOp.tgt, htgt]
        · simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del]; omega
        · simp [scriptDelCount, hdel]
        · simp [scriptInsCount, hins]
      · obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := ihk w nb' hmem
        refine ⟨.sub a c :: s, ?_, ?_, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hsrc]
        · simp [EditScript.tgt_cons, EditOp.tgt, htgt]
        · simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub]
          split_ifs <;> omega
        · simp [scriptDelCount, hdel]
        · simp [scriptInsCount, hins]
      · obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := ihk (a :: w) nb' hmem
        refine ⟨.ins c :: s, ?_, ?_, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hsrc]
        · simp [EditScript.tgt_cons, EditOp.tgt, htgt]
        · simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins]; omega
        · simp [scriptDelCount, hdel]
        · simp [scriptInsCount, hins]

/-- Length bound on words in `editBall k u₀`: every `nb.word` has length `≤ u₀.length + k`. -/
theorem editBall_word_length_le {σ : ℕ} {k : ℕ} {u₀ : List (Fin σ)} {nb : EditNeighbor σ}
    (hnb : nb ∈ editBall k u₀) : nb.word.length ≤ u₀.length + k := by
  obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := editBall_sound k u₀ nb hnb
  have hbal := editScript_length_balance s
  have hi := scriptInsCount_le_cost s
  rw [hsrc, htgt] at hbal
  omega

/-- Soundness of the paper's `p + del - ins` length-recovery formula (`main.tex:413`):
for EVERY `nb ∈ editBall k (x.take L)` (`L ≤ x.length`) and ANY target string `y` matching
`nb.word` on its `p`-prefix (`p ≤ nb.word.length`, `p ≤ y.length`, `nb.word.take p = y.take p`),
we have `p + nb.del - nb.ins ≤ lcpEdit k x y`! -/
theorem editBall_recovery_sound {σ : ℕ} {k L p : ℕ} {x y : List (Fin σ)} (hL : L ≤ x.length)
    {nb : EditNeighbor σ} (hnb : nb ∈ editBall k (x.take L))
    (hp1 : p ≤ nb.word.length) (hp2 : p ≤ y.length) (hpre : nb.word.take p = y.take p) :
    p + nb.del - nb.ins ≤ lcpEdit k x y := by
  obtain ⟨s, hsrc, htgt, hcost, hdel, hins⟩ := editBall_sound k (x.take L) nb hnb
  obtain ⟨s₁, s₂, hsplit, htgt1_len⟩ := editScript_split_at_tgt s p (by rw [htgt]; exact hp1)
  have hsrc_sp : x.take L = EditScript.src s₁ ++ EditScript.src s₂ := by
    rw [← hsrc, hsplit, EditScript.src_append]
  have htgt_sp : nb.word = EditScript.tgt s₁ ++ EditScript.tgt s₂ := by
    rw [← htgt, hsplit, EditScript.tgt_append]
  have hcost_sp : EditScript.cost Costs.unit s =
      EditScript.cost Costs.unit s₁ + EditScript.cost Costs.unit s₂ := by
    rw [hsplit, EditScript.cost_append]
  have hdel_sp : nb.del = scriptDelCount s₁ + scriptDelCount s₂ := by
    rw [← hdel, hsplit, scriptDelCount_append]
  have hins_sp : nb.ins = scriptInsCount s₁ + scriptInsCount s₂ := by
    rw [← hins, hsplit, scriptInsCount_append]
  set src₁ := (EditScript.src s₁).length
  set d₂ := scriptDelCount s₂
  have hbal1 := editScript_length_balance s₁
  have hd2_le_src2 : d₂ ≤ (EditScript.src s₂).length := scriptDelCount_le_src_length s₂
  have hd2_le_cost2 : d₂ ≤ EditScript.cost Costs.unit s₂ := scriptDelCount_le_cost s₂
  have hlen_xL : (x.take L).length = L := by simp [hL]
  have hlen_sp := congrArg List.length hsrc_sp
  rw [hlen_xL, List.length_append] at hlen_sp
  have hsrc1_d2_le : src₁ + d₂ ≤ x.length := by omega
  -- Build script `s₁ ++ delScript ((EditScript.src s₂).take d₂)` transforming
  -- `x.take (src₁ + d₂)` into `y.take p` with cost `≤ k`.
  have hs1_src : x.take src₁ = EditScript.src s₁ := by
    have := congrArg (List.take src₁) hsrc_sp
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_left] at this
    exact this
  have hs1_tgt : y.take p = EditScript.tgt s₁ := by
    have := congrArg (List.take p) htgt_sp
    rw [hpre] at this
    rw [this, ← htgt1_len, List.take_left]
  set tailDel := (EditScript.src s₂).take d₂
  have htail_len : tailDel.length = d₂ := by simp [tailDel, hd2_le_src2]
  have hxtake_eq : x.take (src₁ + d₂) = EditScript.src s₁ ++ tailDel := by
    have := congrArg (List.take (src₁ + d₂)) hsrc_sp
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_append,
      List.take_of_length_le (by omega : (EditScript.src s₁).length ≤ src₁ + d₂),
      show src₁ + d₂ - (EditScript.src s₁).length = d₂ by omega] at this
    exact this
  set s' : EditScript (Fin σ) := s₁ ++ delScript tailDel
  have hds := delScript_spec tailDel
  have hs'_src : EditScript.src s' = x.take (src₁ + d₂) := by
    rw [EditScript.src_append, hds.1, hxtake_eq]
  have hs'_tgt : EditScript.tgt s' = y.take p := by
    rw [EditScript.tgt_append, hds.2.1, List.append_nil, hs1_tgt]
  have hs'_cost : EditScript.cost Costs.unit s' ≤ k := by
    rw [EditScript.cost_append, hds.2.2, htail_len]; omega
  have hdist : levenshteinDist (x.take (src₁ + d₂)) (y.take p) ≤ k := by
    rw [← hs'_src, ← hs'_tgt]
    exact (editDist_le_cost Costs.unit s').trans hs'_cost
  have hle_lcp : src₁ + d₂ ≤ lcpEdit k x y :=
    le_lcpEdit_iff.mpr ⟨hsrc1_d2_le, p, hp2, hdist⟩
  -- Finally `p + nb.del - nb.ins ≤ src₁ + d₂` from `src₁ + ins₁ = p + del₁`.
  have hrec_le : p + nb.del - nb.ins ≤ src₁ + d₂ := by omega
  exact hrec_le.trans hle_lcp

/-- Every edit script of cost `≤ k` produces a triple in `editBall k (EditScript.src s)`. -/
private theorem editScript_mem_editBall {σ : ℕ} (s : EditScript (Fin σ)) :
    ∀ k, EditScript.cost Costs.unit s ≤ k →
      ⟨EditScript.tgt s, scriptDelCount s, scriptInsCount s⟩ ∈
        editBall k (EditScript.src s) := by
  induction s with
  | nil =>
    intro k _
    cases k <;> simp [editBall, EditScript.src_nil, EditScript.tgt_nil, scriptDelCount,
      scriptInsCount]
  | cons o s ih =>
    intro k hk
    cases o with
    | del a =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del] at hk
      cases k with
      | zero => omega
      | succ k' =>
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
          List.singleton_append, List.nil_append, scriptDelCount, scriptInsCount, editBall,
          List.mem_append, List.mem_map]
        left; left; right
        exact ⟨⟨EditScript.tgt s, scriptDelCount s, scriptInsCount s⟩, ih k' (by omega), rfl⟩
    | ins c =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins] at hk
      cases k with
      | zero => omega
      | succ k' =>
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
          List.singleton_append, List.nil_append, scriptDelCount, scriptInsCount]
        cases hs : EditScript.src s with
        | nil =>
          simp only [editBall, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange,
            true_and]
          right
          refine ⟨c, ⟨EditScript.tgt s, scriptDelCount s, scriptInsCount s⟩, ?_, rfl⟩
          have hmem := ih k' (by omega)
          rwa [hs] at hmem
        | cons a w =>
          simp only [editBall, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
            true_and]
          right
          refine ⟨c, ⟨EditScript.tgt s, scriptDelCount s, scriptInsCount s⟩, ?_, rfl⟩
          have hmem := ih k' (by omega)
          rwa [hs] at hmem
    | sub a b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub] at hk
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Nat.zero_add] at hk
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
          List.singleton_append, scriptDelCount, scriptInsCount]
        cases k with
        | zero =>
          have h0 : EditScript.cost Costs.unit s = 0 := Nat.eq_zero_of_le_zero hk
          have hsrc_tgt := editScript_cost_zero_src_eq_tgt h0
          have hd0 : scriptDelCount s = 0 :=
            Nat.eq_zero_of_le_zero ((scriptDelCount_le_cost s).trans_eq h0)
          have hi0 : scriptInsCount s = 0 :=
            Nat.eq_zero_of_le_zero ((scriptInsCount_le_cost s).trans_eq h0)
          simp [editBall, hsrc_tgt, hd0, hi0]
        | succ k' =>
          simp only [editBall, List.mem_append, List.mem_map]
          left; left; left
          exact ⟨⟨EditScript.tgt s, scriptDelCount s, scriptInsCount s⟩, ih (k' + 1) hk, rfl⟩
      · simp only [hab, ↓reduceIte] at hk
        cases k with
        | zero => omega
        | succ k' =>
          simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
            List.singleton_append, scriptDelCount, scriptInsCount, editBall, List.mem_append,
            List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
            List.mem_map]
          left; right
          exact ⟨b, Ne.symm hab, ⟨EditScript.tgt s, scriptDelCount s, scriptInsCount s⟩,
            ih k' (by omega), rfl⟩

/-- Completeness of `editBall` (`main.tex:413`): whenever `m ≤ L` and `m ≤ lcpEdit k x y`,
there exists `nb ∈ editBall k (x.take L)` whose recovered length `min (lcpLen nb.word y)
nb.word.length + nb.del - nb.ins` is at least `m`. -/
theorem editBall_complete {σ : ℕ} {k L m : ℕ} {x y : List (Fin σ)}
    (hmL : m ≤ L) (hm : m ≤ lcpEdit k x y) :
    ∃ nb ∈ editBall k (x.take L),
      m ≤ min (List.lcpLen nb.word y) nb.word.length + nb.del - nb.ins := by
  obtain ⟨_, m', hm'_y, hdist⟩ := le_lcpEdit_iff.mp hm
  have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit (x.take m) (y.take m')
  set s := optScript Costs.unit (x.take m) (y.take m')
  set tail := (x.take L).drop m
  set sFull := s ++ matchScript tail
  have hms := matchScript_spec tail
  have hfull_src : EditScript.src sFull = x.take L := by
    rw [EditScript.src_append, hsrc, hms.1]
    have : x.take m = (x.take L).take m := by rw [List.take_take, Nat.min_eq_left hmL]
    rw [this, List.take_append_drop]
  have hfull_tgt : EditScript.tgt sFull = y.take m' ++ tail := by
    rw [EditScript.tgt_append, htgt, hms.2.1]
  have hfull_cost : EditScript.cost Costs.unit sFull ≤ k := by
    rw [EditScript.cost_append, hms.2.2.1, Nat.add_zero]
    exact hcost.le.trans hdist
  have hmem := editScript_mem_editBall sFull k hfull_cost
  rw [hfull_src] at hmem
  refine ⟨⟨EditScript.tgt sFull, scriptDelCount sFull, scriptInsCount sFull⟩, hmem, ?_⟩
  have hm'_le_lcp : m' ≤ List.lcpLen (EditScript.tgt sFull) y := by
    rw [hfull_tgt, List.le_lcpLen_iff]
    refine ⟨by simp [hm'_y], hm'_y, ?_⟩
    rw [List.take_append_of_le_length (by simp [hm'_y]), List.take_take, Nat.min_self]
  have hm'_le_len : m' ≤ (EditScript.tgt sFull).length := by
    rw [hfull_tgt]; simp [hm'_y]
  have hbal := editScript_length_balance s
  simp only [hsrc, htgt, List.length_take, Nat.min_eq_left (by omega : m ≤ x.length),
    Nat.min_eq_left hm'_y] at hbal
  have hd_eq : scriptDelCount sFull = scriptDelCount s := by
    rw [scriptDelCount_append, hms.2.2.2.1, Nat.add_zero]
  have hi_eq : scriptInsCount sFull = scriptInsCount s := by
    rw [scriptInsCount_append, hms.2.2.2.2, Nat.add_zero]
  rw [hd_eq, hi_eq]
  have hmin_ge : m' ≤ min (List.lcpLen (EditScript.tgt sFull) y) (EditScript.tgt sFull).length :=
    le_min hm'_le_lcp hm'_le_len
  dsimp only
  omega

/-- Every word `w` lies in its own `editBall k w` with zero deletions and zero insertions. -/
theorem self_mem_editBall {σ : ℕ} (k : ℕ) (w : List (Fin σ)) :
    (⟨w, 0, 0⟩ : EditNeighbor σ) ∈ editBall k w := by
  have hms := matchScript_spec w
  have hcost : EditScript.cost Costs.unit (matchScript w) ≤ k := by
    rw [hms.2.2.1]; exact Nat.zero_le k
  have hmem := editScript_mem_editBall (matchScript w) k hcost
  simpa [hms.1, hms.2.1, hms.2.2.2.1, hms.2.2.2.2] using hmem

/-- Pascal-identity upper bound on `editBall` size valid for all `k, w` (`σ ≥ 1`). -/
theorem editBall_length_le {σ : ℕ} (hσ : 1 ≤ σ) (k : ℕ) (w : List (Fin σ)) :
    (editBall k w).length ≤ (3 * σ) ^ k * (w.length + k).choose k := by
  induction k generalizing w with
  | zero => simp [editBall]
  | succ k ihk =>
    induction w with
    | nil =>
      simp only [editBall, List.length_cons, List.length_flatMap, List.length_map,
        List.length_nil, Nat.zero_add, Nat.choose_self, Nat.mul_one]
      rw [list_sum_map_const, List.length_finRange]
      have h1 : (editBall (σ := σ) k []).length ≤ (3 * σ) ^ k := by simpa using ihk []
      have hpow_ge1 : 1 ≤ (3 * σ) ^ k := Nat.one_le_pow _ _ (by omega)
      calc
        σ * (editBall (σ := σ) k []).length + 1 ≤ σ * (3 * σ) ^ k + (3 * σ) ^ k := by
          nlinarith
        _ = (σ + 1) * (3 * σ) ^ k := by ring
        _ ≤ (3 * σ) * (3 * σ) ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = (3 * σ) ^ (k + 1) := (pow_succ' _ _).symm
    | cons a w ihw =>
      simp only [editBall, List.length_append, List.length_map, List.length_flatMap,
        List.length_cons]
      have hfilt_le : ((List.finRange σ).filter (· ≠ a)).length ≤ σ :=
        (List.length_filter_le _ _).trans (by simp)
      rw [list_sum_map_const, list_sum_map_const, List.length_finRange]
      have h2 := ihk w
      have h3 := ihk (a :: w)
      simp only [List.length_cons] at h3
      have hpascal : (w.length + 1 + (k + 1)).choose (k + 1) =
          (w.length + (k + 1)).choose (k + 1) + (w.length + (k + 1)).choose k := by
        rw [show w.length + 1 + (k + 1) = (w.length + (k + 1)) + 1 by omega, Nat.choose_succ_succ,
          Nat.add_comm]
      rw [hpascal, Nat.mul_add]
      have hch_mono : (w.length + k).choose k ≤ (w.length + (k + 1)).choose k :=
        Nat.choose_le_choose k (by omega)
      have hch_eq : (w.length + 1 + k).choose k = (w.length + (k + 1)).choose k := by
        congr 1; omega
      rw [hch_eq] at h3
      have hterm2 : (editBall k w).length +
          ((List.finRange σ).filter (· ≠ a)).length * (editBall k w).length +
          σ * (editBall k (a :: w)).length ≤
          (3 * σ) ^ (k + 1) * (w.length + (k + 1)).choose k := by
        have ha1 : (editBall k w).length ≤ σ * ((3 * σ) ^ k * (w.length + (k + 1)).choose k) := by
          have : (editBall k w).length ≤ (3 * σ) ^ k * (w.length + (k + 1)).choose k :=
            h2.trans (Nat.mul_le_mul_left _ hch_mono)
          exact this.trans (Nat.le_mul_of_pos_left _ hσ)
        have ha2 : ((List.finRange σ).filter (· ≠ a)).length * (editBall k w).length ≤
            σ * ((3 * σ) ^ k * (w.length + (k + 1)).choose k) :=
          Nat.mul_le_mul hfilt_le (h2.trans (Nat.mul_le_mul_left _ hch_mono))
        have ha3 : σ * (editBall k (a :: w)).length ≤
            σ * ((3 * σ) ^ k * (w.length + (k + 1)).choose k) :=
          Nat.mul_le_mul_left σ h3
        have htot : (3 * σ) ^ (k + 1) * (w.length + (k + 1)).choose k =
            3 * (σ * ((3 * σ) ^ k * (w.length + (k + 1)).choose k)) := by
          rw [pow_succ']; ring
        omega
      omega

/-- Factorial form of the `editBall` cardinality bound (`main.tex:413`):
`(editBall k w).length * k! ≤ (3 * σ * (w.length + k)) ^ k`. -/
theorem editBall_length_factorial_le {σ : ℕ} (hσ : 1 ≤ σ) (k : ℕ) (w : List (Fin σ)) :
    (editBall k w).length * k.factorial ≤ (3 * σ * (w.length + k)) ^ k := by
  have h1 := editBall_length_le hσ k w
  have hch : (w.length + k).choose k * k.factorial ≤ (w.length + k) ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (w.length + k) k
  calc
    (editBall k w).length * k.factorial
        ≤ ((3 * σ) ^ k * (w.length + k).choose k) * k.factorial :=
      Nat.mul_le_mul_right _ h1
    _ = (3 * σ) ^ k * ((w.length + k).choose k * k.factorial) := by ring
    _ ≤ (3 * σ) ^ k * (w.length + k) ^ k := Nat.mul_le_mul_left _ hch
    _ = (3 * σ * (w.length + k)) ^ k := by rw [← mul_pow]

end EditNeighborhood

end Papers.arxiv_1801_04425
