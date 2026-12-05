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

public import Papers.arxiv_1811_00483.PartialPowerset

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Illustrative Examples: Width vs. Powerset Construction (Section 3.4)

This module formalizes the two examples in Section 3.4 of Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`):

* Example `ex:width2` (Figure 1): a `(2m + 2)`-state NFA recognizing $\Sigma^* a \Sigma^{\ge m}$
  with width `2` whose 2-subset construction prunes to an `(m + 2)`-state DFA.
* Figure 2: an `(n + 2)`-state NFA whose full powerset construction has `3` nonempty reachable
  states while its `k`-subset construction $\mathcal{A}_k$ has $\binom{n}{k} + 2$ nonempty
  reachable states.

## Main definitions

* `ExWidth2State`, `exWidth2NFA`: the `(2m + 2)`-state NFA of Example `ex:width2` (Figure 1).
* `Fig2State`, `fig2NFA`: the `(n + 2)`-state NFA of Figure 2.

## Main results

* `card_exWidth2State`, `exWidth2NFA_language`, `exWidth2NFA_width_eq_two`: Example `ex:width2`
  has `2m + 2` states, recognizes $\Sigma^* a \Sigma^{\ge m}$, and has width `2`.
* `card_fig2State`, `fig2NFA_powerset_reachable_card`, `fig2NFA_partialPowerset_reachable_card`:
  Figure 2 has `n + 2` states, `3` nonempty reachable powerset states, and `n.choose k + 2`
  nonempty reachable states in $\mathcal{A}_k$.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset

/-! ### Example `ex:width2` (Figure 1, Section 3.4) -/

/-- States of the `(2m + 2)`-state NFA of Example `ex:width2` (Figure 1, `arXiv:1811.00483`):
initial `s`, top chain `p 0, ..., p (m - 1)`, bottom chain `q 0, ..., q (m - 1)`, accepting `t`. -/
inductive ExWidth2State (m : ℕ) where
  | s
  | p (i : Fin m)
  | q (i : Fin m)
  | t
  deriving DecidableEq

/-- Equivalence between `ExWidth2State m` and `Unit ⊕ Fin m ⊕ Fin m ⊕ Unit`. -/
def exWidth2StateEquiv (m : ℕ) : ExWidth2State m ≃ Unit ⊕ Fin m ⊕ Fin m ⊕ Unit where
  toFun
    | .s => .inl ()
    | .p i => .inr (.inl i)
    | .q i => .inr (.inr (.inl i))
    | .t => .inr (.inr (.inr ()))
  invFun
    | .inl () => .s
    | .inr (.inl i) => .p i
    | .inr (.inr (.inl i)) => .q i
    | .inr (.inr (.inr ())) => .t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | i | ⟨⟩ <;> rfl

instance instFintypeExWidth2State (m : ℕ) : Fintype (ExWidth2State m) :=
  Fintype.ofEquiv _ (exWidth2StateEquiv m).symm

/-- `ExWidth2State m` has exactly `2 * m + 2` states. -/
theorem card_exWidth2State (m : ℕ) : Fintype.card (ExWidth2State m) = 2 * m + 2 := by
  rw [Fintype.card_congr (exWidth2StateEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- The NFA of Example `ex:width2` (Figure 1, `arXiv:1811.00483`) over `Bool` (`false` = `a`,
`true` = `b`), for `m ≥ 1`. -/
def exWidth2NFA (m : ℕ) (hm : 1 ≤ m) : FinAutomaton (ExWidth2State m) Bool where
  start := .s
  step
    | .s, false => {.s, .p ⟨0, hm⟩, .q ⟨0, hm⟩}
    | .s, true => {.s}
    | .p i, c =>
      if h : i.val + 1 < m then {.p ⟨i.val + 1, h⟩}
      else if c then {.t} else {.p i}
    | .q i, c =>
      if h : i.val + 1 < m then {.q ⟨i.val + 1, h⟩}
      else if c then {.q i} else {.t}
    | .t, _ => {.t}
  accept := {.t}

private theorem exWidth2_t_self {m : ℕ} (hm : 1 ≤ m) (u : List Bool) :
    ExWidth2State.t ∈ (exWidth2NFA m hm).evalFrom {.t} u := by
  induction u with
  | nil => simp [PointedNA.evalFrom_nil]
  | cons d u ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    have hst : (exWidth2NFA m hm).step .t d = {.t} := rfl
    rw [hst]
    exact ih

/-- Reachability from `p i` on word `v` in `exWidth2NFA`: `t` is reachable iff `v` contains
`true` (`b`) at some index `j ≥ m - 1 - i`. -/
private theorem exWidth2_t_mem_evalFrom_p {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (v : List Bool) :
    ExWidth2State.t ∈ (exWidth2NFA m hm).evalFrom {.p i} v ↔
      ∃ j : Fin v.length, m - 1 - i.val ≤ j.val ∧ v[j] = true := by
  induction v generalizing i with
  | nil =>
    simp only [PointedNA.evalFrom_nil, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_exists]
    intro j; exact Fin.elim0 j
  | cons c v ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    by_cases hlt : i.val + 1 < m
    · have hst : (exWidth2NFA m hm).step (.p i) c = {.p ⟨i.val + 1, hlt⟩} := by
        simp [exWidth2NFA, hlt]
      rw [hst, ih ⟨i.val + 1, hlt⟩]
      constructor
      · rintro ⟨j, hge, hcj⟩
        exact ⟨j.succ, by dsimp only [Fin.val_succ] at hge ⊢; omega, by simpa using hcj⟩
      · rintro ⟨j, hge, hcj⟩
        refine Fin.cases ?_ (fun k => ?_) j hge hcj
        · intro hge0; dsimp only [Fin.val_zero] at hge0; omega
        · intro hgek hck
          exact ⟨k, by dsimp only [Fin.val_succ] at hgek ⊢; omega, by simpa using hck⟩
    · cases c with
      | true =>
        have hst : (exWidth2NFA m hm).step (.p i) true = {.t} := by simp [exWidth2NFA, hlt]
        rw [hst]
        refine ⟨fun _ => ⟨⟨0, by simp⟩, by dsimp only; omega, rfl⟩, fun _ => exWidth2_t_self hm v⟩
      | false =>
        have hst : (exWidth2NFA m hm).step (.p i) false = {.p i} := by simp [exWidth2NFA, hlt]
        rw [hst, ih i]
        constructor
        · rintro ⟨j, hge, hcj⟩
          exact ⟨j.succ, by dsimp only [Fin.val_succ]; omega, by simpa using hcj⟩
        · rintro ⟨j, hge, hcj⟩
          refine Fin.cases ?_ (fun k => ?_) j hge hcj
          · intro _ h0; simp at h0
          · intro hgek hck
            exact ⟨k, by dsimp only [Fin.val_succ] at hgek; omega, by simpa using hck⟩

/-- Reachability from `q i` on word `v` in `exWidth2NFA`: `t` is reachable iff `v` contains
`false` (`a`) at some index `j ≥ m - 1 - i`. -/
private theorem exWidth2_t_mem_evalFrom_q {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (v : List Bool) :
    ExWidth2State.t ∈ (exWidth2NFA m hm).evalFrom {.q i} v ↔
      ∃ j : Fin v.length, m - 1 - i.val ≤ j.val ∧ v[j] = false := by
  induction v generalizing i with
  | nil =>
    simp only [PointedNA.evalFrom_nil, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_exists]
    intro j; exact Fin.elim0 j
  | cons c v ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    by_cases hlt : i.val + 1 < m
    · have hst : (exWidth2NFA m hm).step (.q i) c = {.q ⟨i.val + 1, hlt⟩} := by
        simp [exWidth2NFA, hlt]
      rw [hst, ih ⟨i.val + 1, hlt⟩]
      constructor
      · rintro ⟨j, hge, hcj⟩
        exact ⟨j.succ, by dsimp only [Fin.val_succ] at hge ⊢; omega, by simpa using hcj⟩
      · rintro ⟨j, hge, hcj⟩
        refine Fin.cases ?_ (fun k => ?_) j hge hcj
        · intro hge0; dsimp only [Fin.val_zero] at hge0; omega
        · intro hgek hck
          exact ⟨k, by dsimp only [Fin.val_succ] at hgek ⊢; omega, by simpa using hck⟩
    · cases c with
      | true =>
        have hst : (exWidth2NFA m hm).step (.q i) true = {.q i} := by simp [exWidth2NFA, hlt]
        rw [hst, ih i]
        constructor
        · rintro ⟨j, hge, hcj⟩
          exact ⟨j.succ, by dsimp only [Fin.val_succ]; omega, by simpa using hcj⟩
        · rintro ⟨j, hge, hcj⟩
          refine Fin.cases ?_ (fun k => ?_) j hge hcj
          · intro _ h0; simp at h0
          · intro hgek hck
            exact ⟨k, by dsimp only [Fin.val_succ] at hgek; omega, by simpa using hck⟩
      | false =>
        have hst : (exWidth2NFA m hm).step (.q i) false = {.t} := by simp [exWidth2NFA, hlt]
        rw [hst]
        refine ⟨fun _ => ⟨⟨0, by simp⟩, by dsimp only; omega, rfl⟩, fun _ => exWidth2_t_self hm v⟩

/-- **Example `ex:width2`, Language (`arXiv:1811.00483`, Figure 1)**: `exWidth2NFA m hm`
recognizes $\Sigma^* a \Sigma^{\ge m}$ (`false` = `a`). -/
theorem exWidth2NFA_language {m : ℕ} (hm : 1 ≤ m) (w : List Bool) :
    w ∈ (exWidth2NFA m hm).language ↔
      ∃ i : Fin w.length, i.val + m < w.length ∧ w[i] = false := by
  rw [FinAutomaton.mem_language_iff]
  have ht_only : (∃ f ∈ (exWidth2NFA m hm).accept,
      f ∈ (exWidth2NFA m hm).evalFrom {(exWidth2NFA m hm).start} w) ↔
      ExWidth2State.t ∈ (exWidth2NFA m hm).evalFrom {.s} w := by
    simp [exWidth2NFA]
  rw [ht_only]
  clear ht_only
  induction w with
  | nil =>
    simp only [PointedNA.evalFrom_nil, Set.mem_singleton_iff, reduceCtorEq, false_iff, not_exists]
    intro i; exact Fin.elim0 i
  | cons c w ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    cases c with
    | true =>
      have hst : (exWidth2NFA m hm).step .s true = {.s} := rfl
      rw [hst]
      refine ih.trans ⟨?_, ?_⟩
      · rintro ⟨i, hi, hwi⟩
        exact ⟨i.succ, by simp; omega, by simpa using hwi⟩
      · rintro ⟨i, hi, hwi⟩
        refine Fin.cases ?_ (fun k => ?_) i hi hwi
        · intro _ h0; simp at h0
        · intro hk hwk
          exact ⟨k, by simp at hk; omega, by simpa using hwk⟩
    | false =>
      have hst : (exWidth2NFA m hm).step .s false = {.s, .p ⟨0, hm⟩, .q ⟨0, hm⟩} := rfl
      rw [hst, PointedNA.mem_evalFrom_iff_exists_mem]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
        ih, exWidth2_t_mem_evalFrom_p hm, exWidth2_t_mem_evalFrom_q hm, Nat.sub_zero]
      constructor
      · rintro (⟨i, hi, hwi⟩ | ⟨j, hge, _⟩ | ⟨j, hge, _⟩)
        · exact ⟨i.succ, by simp; omega, by simpa using hwi⟩
        · exact ⟨⟨0, by simp⟩, by simp; have := j.isLt; omega, rfl⟩
        · exact ⟨⟨0, by simp⟩, by simp; have := j.isLt; omega, rfl⟩
      · rintro ⟨i, hi, hwi⟩
        refine Fin.cases ?_ (fun k => ?_) i hi hwi
        · intro hi0 _
          have hmlen : m - 1 < w.length := by simp at hi0; omega
          cases hw : w[m - 1]'hmlen with
          | true => exact Or.inr (Or.inl ⟨⟨m - 1, hmlen⟩, le_rfl, hw⟩)
          | false => exact Or.inr (Or.inr ⟨⟨m - 1, hmlen⟩, le_rfl, hw⟩)
        · intro hk hwk
          exact Or.inl ⟨k, by simp at hk; omega, by simpa using hwk⟩

/-- The `(m + 2)`-state deterministic state-space of the pruned 2-subset automaton for
Example `ex:width2` (`arXiv:1811.00483`, L483). -/
private def exWidth2TrackState (m : ℕ) : ℕ → Finset (ExWidth2State m)
  | 0 => {.s}
  | k + 1 => if h : k < m then {.p ⟨k, h⟩, .q ⟨k, h⟩} else {.t}

/-- **Example `ex:width2`, Width (`arXiv:1811.00483`, Figure 1)**: for every `m ≥ 1`,
`exWidth2NFA m hm` has width `2`, witnessed by a deterministic strategy visiting only the
`m + 2` subsets `{s}`, `{p i, q i}` (`0 ≤ i < m`), and `{t}`. -/
theorem exWidth2NFA_width_eq_two {m : ℕ} (hm : 1 ≤ m) :
    (exWidth2NFA m hm).width = 2 := by
  classical
  let phaseStep : ℕ → Bool → ℕ := fun p c =>
    if p = 0 then if c then 0 else 1
    else if p ≤ m then p + 1
    else m + 1
  let phase (u : List Bool) : ℕ := u.foldl phaseStep 0
  have hphase_inv : ∀ u : List Bool,
      (phase u = 0 ∧ ∀ j : Fin u.length, u[j] = true) ∨
      (∃ i : Fin u.length, (∀ j : Fin u.length, j.val < i.val → u[j] = true) ∧
        u[i] = false ∧ u.length - 1 - i.val < m ∧ phase u = (u.length - 1 - i.val) + 1) ∨
      (phase u = m + 1 ∧ ∃ i : Fin u.length, i.val + m < u.length ∧ u[i] = false) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => exact Or.inl ⟨rfl, fun j => Fin.elim0 j⟩
    | append_singleton u c ih =>
      have hfold : phase (u ++ [c]) = phaseStep (phase u) c := by
        simp only [phase, List.foldl_concat]
      rw [hfold]
      rcases ih with ⟨hp0, hall⟩ | ⟨i, hpre, hui, hlt, hp⟩ | ⟨hpm, i, hi, hui⟩
      · rw [hp0]
        dsimp only [phaseStep]
        cases c with
        | true =>
          refine Or.inl ⟨rfl, fun j => ?_⟩
          by_cases hju : j.val < u.length
          · change (u ++ [true])[j.val] = true
            rw [List.getElem_append_left hju]; exact hall ⟨j.val, hju⟩
          · have hjeq : j.val = u.length := by have := j.isLt; simp at this; omega
            change (u ++ [true])[j.val] = true
            rw [List.getElem_append_right (by omega : u.length ≤ j.val)]
            simp [hjeq]
        | false =>
          refine Or.inr (Or.inl ⟨⟨u.length, by simp⟩, fun j hj => ?_, ?_, by simp; omega, ?_⟩)
          · dsimp only at hj
            change (u ++ [false])[j.val] = true
            rw [List.getElem_append_left hj]; exact hall ⟨j.val, hj⟩
          · simp
          · simp
      · rw [hp]
        dsimp only [phaseStep]
        have hne0 : (u.length - 1 - i.val) + 1 ≠ 0 := by omega
        have hlem : (u.length - 1 - i.val) + 1 ≤ m := by omega
        simp only [hne0, ↓reduceIte, hlem]
        by_cases hnext : u.length - 1 - i.val + 1 < m
        · refine Or.inr (Or.inl ⟨⟨i.val, by rw [List.length_append]; have := i.isLt; omega⟩,
            fun j hj => ?_, ?_, by simp; omega, by simp; omega⟩)
          · have hju : j.val < u.length := by have := i.isLt; dsimp only at hj; omega
            change (u ++ [c])[j.val] = true
            rw [List.getElem_append_left hju]
            exact hpre ⟨j.val, hju⟩ hj
          · change (u ++ [c])[i.val] = false
            rw [List.getElem_append_left i.isLt]; exact hui
        · refine Or.inr (Or.inr ⟨by omega,
            ⟨i.val, by rw [List.length_append]; have := i.isLt; omega⟩, by simp; omega, ?_⟩)
          change (u ++ [c])[i.val] = false
          rw [List.getElem_append_left i.isLt]; exact hui
      · rw [hpm]
        dsimp only [phaseStep]
        have hne0 : m + 1 ≠ 0 := by omega
        have hnotle : ¬ m + 1 ≤ m := by omega
        simp only [hne0, ↓reduceIte, hnotle]
        refine Or.inr (Or.inr ⟨trivial,
          ⟨i.val, by rw [List.length_append]; have := i.isLt; omega⟩, by simp; omega, ?_⟩)
        change (u ++ [c])[i.val] = false
        rw [List.getElem_append_left i.isLt]; exact hui
  let σ (u : List Bool) : Finset (ExWidth2State m) := exWidth2TrackState m (phase u)
  have hle2 : (exWidth2NFA m hm).width ≤ 2 := by
    rw [FinAutomaton.width_le_iff, FinAutomaton.widthLe_iff]
    refine ⟨σ, FinAutomaton.isWidthWinning_iff.mpr
      ⟨PointedNA.widthStrategy_iff.mpr ⟨rfl, ?_, ?_⟩, ?_⟩⟩
    · intro u
      dsimp only [σ]
      cases phase u with
      | zero => simp [exWidth2TrackState]
      | succ k =>
        dsimp only [exWidth2TrackState]
        split_ifs
        · exact Finset.card_le_two
        · simp
    · intro u c r hr
      have hfold : phase (u ++ [c]) = phaseStep (phase u) c := by
        simp only [phase, List.foldl_concat]
      dsimp only [σ] at hr ⊢
      rw [hfold] at hr
      cases hp : phase u with
      | zero =>
        rw [hp] at hr
        dsimp only [phaseStep] at hr
        cases c with
        | true =>
          simp only [↓reduceIte, exWidth2TrackState, Finset.mem_singleton] at hr
          exact ⟨.s, by simp [exWidth2TrackState], by simp [exWidth2NFA, hr]⟩
        | false =>
          have h0m : 0 < m := by omega
          simp only [↓reduceIte, Bool.false_eq_true, exWidth2TrackState, h0m, ↓reduceDIte,
            Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;>
            exact ⟨.s, by simp [exWidth2TrackState], by simp [exWidth2NFA]⟩
      | succ k =>
        rw [hp] at hr
        dsimp only [phaseStep] at hr
        have hne0 : k + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at hr
        by_cases hkm : k + 1 ≤ m
        · simp only [hkm, ↓reduceIte] at hr
          have hklt : k < m := by omega
          by_cases hnext : k + 1 < m
          · simp only [exWidth2TrackState, hnext, ↓reduceDIte, Finset.mem_insert,
              Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact ⟨.p ⟨k, hklt⟩, by simp [exWidth2TrackState, hklt], by simp [exWidth2NFA, hnext]⟩
            · exact ⟨.q ⟨k, hklt⟩, by simp [exWidth2TrackState, hklt], by simp [exWidth2NFA, hnext]⟩
          · simp only [exWidth2TrackState, hnext, ↓reduceDIte, Finset.mem_singleton] at hr
            subst hr
            cases c with
            | true =>
              exact ⟨.p ⟨k, hklt⟩, by simp [exWidth2TrackState, hklt], by simp [exWidth2NFA, hnext]⟩
            | false =>
              exact ⟨.q ⟨k, hklt⟩, by simp [exWidth2TrackState, hklt], by simp [exWidth2NFA, hnext]⟩
        · simp only [hkm, ↓reduceIte, exWidth2TrackState, lt_self_iff_false, ↓reduceDIte,
            Finset.mem_singleton] at hr
          subst hr
          have hnotk : ¬ k < m := by omega
          exact ⟨.t, by simp [exWidth2TrackState, hnotk], by simp [exWidth2NFA]⟩
    · intro u hu
      rw [exWidth2NFA_language hm] at hu
      obtain ⟨i, hi, hui⟩ := hu
      rcases hphase_inv u with ⟨_, hall⟩ | ⟨i₀, hpre, _, hlt, _⟩ | ⟨hpm, _⟩
      · have := hall i; rw [hui] at this; simp at this
      · by_cases hlti : i.val < i₀.val
        · have := hpre i hlti; rw [hui] at this; simp at this
        · omega
      · refine ⟨.t, ?_, rfl⟩
        simp [σ, hpm, exWidth2TrackState]
  -- Lower bound: `exWidth2NFA m hm` is NOT GFG.
  have hnot1 : ¬ (exWidth2NFA m hm).IsGFG := by
    intro hGFG
    obtain ⟨τ, hτ⟩ := FinAutomaton.isGFG_iff.mp hGFG
    have hrun := (FinAutomaton.isGFGStrategy_iff.mp hτ).1
    have hquot := (FinAutomaton.isGFGStrategy_iff_leftQuotient (exWidth2NFA m hm) hrun).mp hτ
    have h1 := hquot [false]
    have hmem_b : List.replicate m true ∈
        FinAutomaton.leftQuotient [false] (exWidth2NFA m hm).language := by
      rw [FinAutomaton.mem_leftQuotient_iff, exWidth2NFA_language hm]
      exact ⟨⟨0, by simp⟩, by simp, rfl⟩
    have hmem_a : List.replicate m false ∈
        FinAutomaton.leftQuotient [false] (exWidth2NFA m hm).language := by
      rw [FinAutomaton.mem_leftQuotient_iff, exWidth2NFA_language hm]
      exact ⟨⟨0, by simp⟩, by simp, rfl⟩
    cases hτ1 : τ [false] with
    | none =>
      rw [hτ1, FinAutomaton.languageOpt_none] at h1
      rw [← h1] at hmem_b
      exact hmem_b
    | some r =>
      have hreach := hrun.mem_evalFrom [false] hτ1
      rw [PointedNA.evalFrom_singleton, PointedNA.stepSet_singleton] at hreach
      change r ∈ ({.s, .p ⟨0, hm⟩, .q ⟨0, hm⟩} : Set (ExWidth2State m)) at hreach
      rw [hτ1, FinAutomaton.languageOpt_some] at h1
      rcases hreach with rfl | rfl | rfl
      · rw [← h1] at hmem_b
        have hstart : (exWidth2NFA m hm).start = .s := rfl
        rw [← hstart, FinAutomaton.languageFrom_start, exWidth2NFA_language hm] at hmem_b
        obtain ⟨i, hi, _⟩ := hmem_b
        simp at hi
      · rw [← h1, FinAutomaton.mem_languageFrom_iff] at hmem_a
        obtain ⟨f, hfF, hfmem⟩ := hmem_a
        have hfeq : f = .t := hfF
        rw [hfeq, exWidth2_t_mem_evalFrom_p hm] at hfmem
        obtain ⟨j, _, hget⟩ := hfmem
        simp at hget
      · rw [← h1, FinAutomaton.mem_languageFrom_iff] at hmem_b
        obtain ⟨f, hfF, hfmem⟩ := hmem_b
        have hfeq : f = .t := hfF
        rw [hfeq, exWidth2_t_mem_evalFrom_q hm] at hfmem
        obtain ⟨j, _, hget⟩ := hfmem
        simp at hget
  have hne1 : (exWidth2NFA m hm).width ≠ 1 :=
    fun h1 => hnot1 (FinAutomaton.isGFG_iff_width_eq_one.mpr h1)
  have hge1 := (exWidth2NFA m hm).one_le_width
  omega

/-! ### Figure 2: Powerset Construction vs. `k`-Subset Construction (Section 3.4) -/

/-- States of the `(n + 2)`-state NFA of Figure 2 (`arXiv:1811.00483`, Section 3.4). -/
inductive Fig2State (n : ℕ) where
  | s
  | p (i : Fin n)
  | t
  deriving DecidableEq

/-- Equivalence `Fig2State n ≃ Unit ⊕ Fin n ⊕ Unit`. -/
def fig2StateEquiv (n : ℕ) : Fig2State n ≃ Unit ⊕ Fin n ⊕ Unit where
  toFun
    | .s => .inl ()
    | .p i => .inr (.inl i)
    | .t => .inr (.inr ())
  invFun
    | .inl () => .s
    | .inr (.inl i) => .p i
    | .inr (.inr ()) => .t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | ⟨⟩ <;> rfl

instance instFintypeFig2State (n : ℕ) : Fintype (Fig2State n) :=
  Fintype.ofEquiv _ (fig2StateEquiv n).symm

/-- `Fig2State n` has `n + 2` states. -/
theorem card_fig2State (n : ℕ) : Fintype.card (Fig2State n) = n + 2 := by
  rw [Fintype.card_congr (fig2StateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- The NFA of Figure 2 (`arXiv:1811.00483`, Section 3.4) over alphabet `Fin n`. -/
def fig2NFA (n : ℕ) : FinAutomaton (Fig2State n) (Fin n) where
  start := .s
  step
    | .s, _ => Set.range Fig2State.p
    | .p i, a => if a = i then {.t} else ∅
    | .t, _ => ∅
  accept := {.t}

/-- **Figure 2, Powerset Size (`arXiv:1811.00483`, Section 3.4)**: the powerset automaton of
`fig2NFA n` (`n ≥ 1`) has exactly `3` nonempty reachable states (`{s}`, `{p₁, ..., pₙ}`, `{t}`).
-/
theorem fig2NFA_powerset_reachable_card {n : ℕ} (hn : 1 ≤ n) :
    (by
      classical
      exact (Finset.univ.filter fun X : Finset (Fig2State n) =>
        X.Nonempty ∧ ∃ w : List (Fin n), (X : Set (Fig2State n)) =
          (fig2NFA n).evalFrom {Fig2State.s} w).card) = 3 := by
  classical
  let sSet : Finset (Fig2State n) := {.s}
  let pSet : Finset (Fig2State n) := Finset.univ.image Fig2State.p
  let tSet : Finset (Fig2State n) := {.t}
  have h2 : ∀ a b : Fin n, (fig2NFA n).evalFrom {Fig2State.s} [a, b] = {.t} := by
    intro a b
    ext q
    simp only [PointedNA.evalFrom_cons, PointedNA.evalFrom_nil, PointedNA.stepSet_singleton,
      PointedNA.mem_stepSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, hxb⟩
      dsimp only [fig2NFA] at hxb
      split_ifs at hxb with hbi
      · exact Set.mem_singleton_iff.mp hxb
      · exact hxb.elim
    · rintro rfl
      exact ⟨.p b, ⟨b, rfl⟩, by simp [fig2NFA]⟩
  have hEq :
      (Finset.univ.filter fun X : Finset (Fig2State n) =>
        X.Nonempty ∧ ∃ w : List (Fin n), (X : Set (Fig2State n)) =
          (fig2NFA n).evalFrom {Fig2State.s} w) = {sSet, pSet, tSet} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, w, hXw⟩
      rcases w with _ | ⟨a, w'⟩
      · left
        ext q
        simp only [← Finset.mem_coe, hXw, PointedNA.evalFrom_nil, sSet, Finset.coe_singleton]
      · rcases w' with _ | ⟨b, w''⟩
        · right; left
          ext q
          simp only [← Finset.mem_coe, hXw, PointedNA.evalFrom_singleton,
            PointedNA.stepSet_singleton, pSet, Finset.coe_image, Finset.coe_univ, Set.image_univ]
          rfl
        · rcases w'' with _ | ⟨c, w'''⟩
          · right; right
            ext q
            simp only [← Finset.mem_coe, hXw, h2 a b, tSet, Finset.coe_singleton]
          · exfalso
            have hemp : (fig2NFA n).evalFrom {Fig2State.s} (a :: b :: c :: w''') = ∅ := by
              change (fig2NFA n).evalFrom {Fig2State.s} ([a, b] ++ (c :: w''')) = ∅
              rw [PointedNA.evalFrom_append, h2 a b, PointedNA.evalFrom_cons,
                PointedNA.stepSet_singleton]
              exact PointedNA.evalFrom_empty _ _
            rw [hemp] at hXw
            obtain ⟨q, hq⟩ := hne
            exact (hXw ▸ hq : q ∈ (∅ : Set (Fig2State n)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨Finset.singleton_nonempty _, [], by simp [sSet]⟩
      · refine ⟨⟨.p ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, [⟨0, hn⟩], ?_⟩
        ext q
        simp [pSet, PointedNA.stepSet_singleton, fig2NFA]
      · exact ⟨Finset.singleton_nonempty _, [⟨0, hn⟩, ⟨0, hn⟩], by simp [tSet, h2]⟩
  rw [hEq]
  have hsp : sSet ≠ pSet := fun h => by
    have : Fig2State.s ∈ pSet := h ▸ Finset.mem_singleton_self _; simp [pSet] at this
  have hst : sSet ≠ tSet := fun h => by
    have : Fig2State.s ∈ tSet := h ▸ Finset.mem_singleton_self _; simp [tSet] at this
  have hpt : pSet ≠ tSet := fun h => by
    have : Fig2State.p ⟨0, hn⟩ ∈ tSet := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [tSet] at this
  rw [Finset.card_insert_of_notMem (by simp [hsp, hst]),
    Finset.card_insert_of_notMem (by simp [hpt]), Finset.card_singleton]

/-- **Figure 2, `k`-Subset Size (`arXiv:1811.00483`, Section 3.4)**: for `1 ≤ k ≤ n`, the
`k`-subset construction `(fig2NFA n).partialPowerset k hk1` has exactly `n.choose k + 2`
nonempty reachable states. -/
theorem fig2NFA_partialPowerset_reachable_card {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (by
      classical
      exact (Finset.univ.filter fun X : BoundedSubsets (Fig2State n) k =>
        X.1.Nonempty ∧ ∃ w : List (Fin n),
          X ∈ ((fig2NFA n).partialPowerset k hk1).evalFrom
            {((fig2NFA n).partialPowerset k hk1).start} w).card) = n.choose k + 2 := by
  classical
  let A := (fig2NFA n).partialPowerset k hk1
  let sSt : BoundedSubsets (Fig2State n) k := ⟨{Fig2State.s}, by simpa using hk1⟩
  let tSt : BoundedSubsets (Fig2State n) k := ⟨{Fig2State.t}, by simpa using hk1⟩
  let pSet : Finset (Fig2State n) := Finset.univ.image Fig2State.p
  have hAstart : A.start = sSt := FinAutomaton.partialPowerset_start (fig2NFA n) hk1
  have hpCard : pSet.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Fig2State.p.inj h), Finset.card_univ,
      Fintype.card_fin]
  have hstep_s : ∀ a : Fin n, (fig2NFA n).toPointedNA.finStepSet {Fig2State.s} a = pSet := by
    intro a
    ext q
    simp only [PointedNA.mem_finStepSet, Finset.mem_singleton, exists_eq_left, pSet,
      Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  let kSubsets : Finset (BoundedSubsets (Fig2State n) k) :=
    Finset.univ.filter fun X : BoundedSubsets (Fig2State n) k => X.1 ⊆ pSet ∧ X.1.card = k
  have hEq :
      (Finset.univ.filter fun X : BoundedSubsets (Fig2State n) k =>
        X.1.Nonempty ∧ ∃ w : List (Fin n), X ∈ A.evalFrom {A.start} w) =
      insert sSt (insert tSt kSubsets) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kSubsets]
    constructor
    · rintro ⟨hne, w, hXw⟩
      rcases w with _ | ⟨a, w'⟩
      · left
        rw [PointedNA.evalFrom_nil, Set.mem_singleton_iff, hAstart] at hXw
        exact hXw
      · rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton] at hXw
        obtain ⟨Y, hYstep, hXY⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hXw
        have hY_in_k : Y.1 ⊆ pSet ∧ Y.1.card = k := by
          rw [hAstart, FinAutomaton.partialPowerset_step_eq] at hYstep
          dsimp only [sSt] at hYstep
          rw [hstep_s a] at hYstep
          split_ifs at hYstep with hle
          · have hkn_eq : n = k := by omega
            have hYeq : Y.1 = pSet := congrArg Subtype.val (Set.mem_singleton_iff.mp hYstep)
            exact ⟨hYeq ▸ Finset.Subset.rfl, hYeq ▸ hpCard.trans hkn_eq⟩
          · exact hYstep
        rcases w' with _ | ⟨b, w''⟩
        · right; right
          have hEqXY : X = Y := by simpa [PointedNA.evalFrom_nil] using hXY
          exact hEqXY ▸ hY_in_k
        · rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton] at hXY
          obtain ⟨Z, hZstep, hXZ⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hXY
          have hZ_sub : Z.1 ⊆ {Fig2State.t} := by
            intro r hr
            have hsub := FinAutomaton.partialPowerset_step_subset (fig2NFA n) hk1 hZstep hr
            obtain ⟨q, hqY, hqr⟩ := PointedNA.mem_finStepSet.mp hsub
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hY_in_k.1 hqY)
            dsimp only [fig2NFA] at hqr
            split_ifs at hqr with hbi
            · exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp hqr)
            · exact hqr.elim
          rcases w'' with _ | ⟨c, w'''⟩
          · have hEqXZ : X = Z := by simpa [PointedNA.evalFrom_nil] using hXZ
            right; left
            apply Subtype.ext
            rw [hEqXZ]
            ext r
            simp only [tSt, Finset.mem_singleton]
            refine ⟨fun hr => Finset.mem_singleton.mp (hZ_sub hr), fun hr => ?_⟩
            subst hr
            obtain ⟨r₀, hr₀⟩ := hEqXZ ▸ hne
            have hr₀t : r₀ = .t := Finset.mem_singleton.mp (hZ_sub hr₀)
            exact hr₀t ▸ hr₀
          · exfalso
            rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton] at hXZ
            obtain ⟨W, hWstep, hXW⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hXZ
            have hWempty : W.1 = ∅ := by
              ext r
              simp only [Finset.notMem_empty, iff_false]
              intro hr
              have hsub := FinAutomaton.partialPowerset_step_subset (fig2NFA n) hk1 hWstep hr
              obtain ⟨q, hqZ, hqr⟩ := PointedNA.mem_finStepSet.mp hsub
              have hqt : q = .t := Finset.mem_singleton.mp (hZ_sub hqZ)
              rw [hqt] at hqr
              exact hqr
            have hXempty : ∀ (u : List (Fin n)) (U V : BoundedSubsets (Fig2State n) k),
                U.1 = ∅ → V ∈ A.evalFrom {U} u → V.1 = ∅ := by
              intro u
              induction u with
              | nil =>
                intro U V hU hV
                exact (by simpa [PointedNA.evalFrom_nil] using hV : V = U) ▸ hU
              | cons d u ihu =>
                intro U V hU hV
                rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton] at hV
                obtain ⟨U', hU'step, hVU'⟩ := PointedNA.mem_evalFrom_iff_exists_mem.mp hV
                have hU'e : U'.1 = ∅ := by
                  ext r
                  simp only [Finset.notMem_empty, iff_false]
                  intro hr
                  have hsub := FinAutomaton.partialPowerset_step_subset (fig2NFA n) hk1 hU'step hr
                  obtain ⟨q, hqU, _⟩ := PointedNA.mem_finStepSet.mp hsub
                  rw [hU] at hqU
                  exact Finset.notMem_empty q hqU
                exact ihu U' V hU'e hVU'
            rw [hXempty w''' W X hWempty hXW] at hne
            exact Finset.not_nonempty_empty hne
    · rintro (rfl | rfl | ⟨hXsub, hXcard⟩)
      · exact ⟨Finset.singleton_nonempty _, [], by rw [hAstart, PointedNA.evalFrom_nil]; rfl⟩
      · have hexk : ∃ Y : Finset (Fig2State n), Y ⊆ pSet ∧ Y.card = k ∧
            Fig2State.p ⟨0, by omega⟩ ∈ Y := by
          have h0mem : Fig2State.p ⟨0, by omega⟩ ∈ pSet :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hrem : k - 1 ≤ (pSet.erase (Fig2State.p ⟨0, by omega⟩)).card := by
            rw [Finset.card_erase_of_mem h0mem, hpCard]; omega
          obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hrem
          have hnotmem : Fig2State.p ⟨0, by omega⟩ ∉ Z :=
            fun h => (Finset.notMem_erase _ _) (hZsub h)
          refine ⟨insert (Fig2State.p ⟨0, by omega⟩) Z, ?_, ?_, Finset.mem_insert_self _ _⟩
          · exact Finset.insert_subset h0mem (hZsub.trans (Finset.erase_subset _ _))
          · rw [Finset.card_insert_of_notMem hnotmem, hZcard]; omega
        obtain ⟨Y, hYsub, hYcard, h0Y⟩ := hexk
        refine ⟨Finset.singleton_nonempty _, [⟨0, by omega⟩, ⟨0, by omega⟩], ?_⟩
        rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton,
          PointedNA.evalFrom_singleton, PointedNA.mem_stepSet]
        refine ⟨⟨Y, hYcard.le⟩, ?_, ?_⟩
        · rw [hAstart, FinAutomaton.partialPowerset_step_eq]
          dsimp only [sSt]
          rw [hstep_s]
          split_ifs with hle
          · apply Set.mem_singleton_iff.mpr
            exact Subtype.ext (Finset.eq_of_subset_of_card_le hYsub (by rw [hpCard, hYcard]; omega))
          · exact ⟨hYsub, hYcard⟩
        · have hstepY : (fig2NFA n).toPointedNA.finStepSet Y ⟨0, by omega⟩ = {Fig2State.t} := by
            ext r
            simp only [PointedNA.mem_finStepSet, Finset.mem_singleton]
            constructor
            · rintro ⟨q, hqY, hqr⟩
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hYsub hqY)
              dsimp only [fig2NFA] at hqr
              split_ifs at hqr with hi
              · exact Set.mem_singleton_iff.mp hqr
              · exact hqr.elim
            · rintro rfl
              exact ⟨.p ⟨0, by omega⟩, h0Y, by simp [fig2NFA]⟩
          rw [FinAutomaton.partialPowerset_step_eq]
          dsimp only
          rw [hstepY]
          have hle1 : ({Fig2State.t} : Finset (Fig2State n)).card ≤ k := by simpa using hk1
          simp only [hle1, ↓reduceDIte]
          exact Set.mem_singleton _
      · refine ⟨Finset.card_pos.mp (by omega), [⟨0, by omega⟩], ?_⟩
        rw [PointedNA.evalFrom_singleton, PointedNA.stepSet_singleton, hAstart,
          FinAutomaton.partialPowerset_step_eq]
        dsimp only [sSt]
        rw [hstep_s]
        split_ifs with hle
        · apply Set.mem_singleton_iff.mpr
          exact Subtype.ext (Finset.eq_of_subset_of_card_le hXsub (by rw [hpCard, hXcard]; omega))
        · exact ⟨hXsub, hXcard⟩
  rw [hEq]
  have hs_not : sSt ∉ insert tSt kSubsets := by
    simp only [Finset.mem_insert, kSubsets, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨fun hEq => ?_, fun h => ?_⟩
    · have : Fig2State.s ∈ tSt.1 := congrArg Subtype.val hEq ▸ Finset.mem_singleton_self _
      simp [tSt] at this
    · have : Fig2State.s ∈ pSet := h.1 (Finset.mem_singleton_self _)
      simp [pSet] at this
  have ht_not : tSt ∉ kSubsets := by
    simp only [kSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have : Fig2State.t ∈ pSet := h.1 (Finset.mem_singleton_self _)
    simp [pSet] at this
  rw [Finset.card_insert_of_notMem hs_not, Finset.card_insert_of_notMem ht_not]
  have hkCard : kSubsets.card = n.choose k := by
    have hbij : kSubsets.card = (pSet.powersetCard k).card := by
      refine Finset.card_nbij (fun X => X.1) ?_ ?_ ?_
      · intro X hX
        simp only [Finset.mem_coe, kSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hX
        exact Finset.mem_powersetCard.mpr hX
      · intro X _ Y _ hXY; exact Subtype.ext hXY
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
        exact ⟨⟨S, hS.2.le⟩, by simp [kSubsets, hS], rfl⟩
    rw [hbij, Finset.card_powersetCard, hpCard]
  omega

end Papers.arxiv_1811_00483
