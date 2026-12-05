module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.Defs
public import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Decompositions, Multi-Cycles, and Cycle Merging

Formalizes path-to-simple-cycle decompositions (`Decomp(π)`, `main.tex:583-591`), the circulation /
multi-cycle equivalence (`lem:solution-is-multcycle`, `main.tex:629-634, 1201-1206`), and cycle
splicing and merging in strongly connected VASSs.

## Main definitions

* `Papers.arxiv_1804_10985.SimpleCycle`, `Papers.arxiv_1804_10985.MultiCycle`:
  simple cycles and multisets of simple cycles in a VASS.

## Main results

* `Papers.arxiv_1804_10985.exists_decomp_path`: decomposes any path into a multi-cycle and a
  vertex-simple remainder of length `< |Q|`.
* `Papers.arxiv_1804_10985.exists_multicycle_of_incidence_zero` and
  `Papers.arxiv_1804_10985.solution_is_multicycle_iff` (`lem:solution-is-multcycle`):
  exact equivalence between nonnegative integer circulations `F μ = 0` and multi-cycles.
* `Papers.arxiv_1804_10985.exists_spanning_cycle`,
  `Papers.arxiv_1804_10985.splice_multicycle_into_spanning_cycle`,
  `Papers.arxiv_1804_10985.merge_edge_covering_multicycle`:
  combining multi-cycles into single cycles in strongly connected VASSs.
-/

public section

namespace Papers.arxiv_1804_10985

open Finset Matrix

variable {d : ℕ} {Q : Type*}

/-! ### Simple Cycles and Multi-Cycles -/

/-- A simple cycle in a VASS `A`. -/
abbrev SimpleCycle (A : VASS d Q) := {π : VPath A // π.IsSimpleCycle}

/-- A multi-cycle in `A`: a multiset of simple cycles (`main.tex:580`). -/
abbrev MultiCycle (A : VASS d Q) := Multiset (SimpleCycle A)

/-- Total length of a multi-cycle (`main.tex:581`). -/
@[expose] def multiCycleLength {A : VASS d Q} (M : MultiCycle A) : ℕ :=
  (M.map fun c => c.1.length).sum

/-- Total effect `eff(M) ∈ ℤ^d` of a multi-cycle (`main.tex:572, 591`). -/
@[expose] def multiCycleEffect {A : VASS d Q} (M : MultiCycle A) : Fin d → ℤ :=
  fun i => (M.map fun c => c.1.effect i).sum

/-- Total number of occurrences of transition `t` across all cycles in `M`. -/
@[expose] def multiCycleCountTrans [DecidableEq Q] {A : VASS d Q} (M : MultiCycle A)
    (t : A.transitions) : ℕ :=
  (M.map fun c => c.1.countTrans t).sum

/-- Characterization of `multiCycleLength` as the sum of cycle lengths. -/
theorem multiCycleLength_eq_sum {A : VASS d Q} (M : MultiCycle A) :
    multiCycleLength M = (M.map fun c => c.1.length).sum := rfl

/-- Coordinate formula for `multiCycleEffect`. -/
theorem multiCycleEffect_eq_sum {A : VASS d Q} (M : MultiCycle A) (i : Fin d) :
    multiCycleEffect M i = (M.map fun c => c.1.effect i).sum := rfl

/-- Characterization of `multiCycleCountTrans` as the sum of cycle transition counts. -/
theorem multiCycleCountTrans_eq_sum [DecidableEq Q] {A : VASS d Q} (M : MultiCycle A)
    (t : A.transitions) :
    multiCycleCountTrans M t = (M.map fun c => c.1.countTrans t).sum := rfl

@[simp]
theorem multiCycleLength_zero {A : VASS d Q} : multiCycleLength (0 : MultiCycle A) = 0 := by
  simp [multiCycleLength]

@[simp]
theorem multiCycleLength_cons {A : VASS d Q} (c : SimpleCycle A) (M : MultiCycle A) :
    multiCycleLength (c ::ₘ M) = c.1.length + multiCycleLength M := by
  simp [multiCycleLength]

@[simp]
theorem multiCycleLength_add {A : VASS d Q} (M₁ M₂ : MultiCycle A) :
    multiCycleLength (M₁ + M₂) = multiCycleLength M₁ + multiCycleLength M₂ := by
  simp [multiCycleLength]

@[simp]
theorem multiCycleEffect_zero {A : VASS d Q} : multiCycleEffect (0 : MultiCycle A) = 0 := by
  funext i; simp [multiCycleEffect]

@[simp]
theorem multiCycleEffect_cons {A : VASS d Q} (c : SimpleCycle A) (M : MultiCycle A) :
    multiCycleEffect (c ::ₘ M) = c.1.effect + multiCycleEffect M := by
  funext i; simp [multiCycleEffect]

@[simp]
theorem multiCycleEffect_add {A : VASS d Q} (M₁ M₂ : MultiCycle A) :
    multiCycleEffect (M₁ + M₂) = multiCycleEffect M₁ + multiCycleEffect M₂ := by
  funext i; simp [multiCycleEffect]

@[simp]
theorem multiCycleCountTrans_zero [DecidableEq Q] {A : VASS d Q} (t : A.transitions) :
    multiCycleCountTrans (0 : MultiCycle A) t = 0 := by
  simp [multiCycleCountTrans]

@[simp]
theorem multiCycleCountTrans_cons [DecidableEq Q] {A : VASS d Q} (c : SimpleCycle A)
    (M : MultiCycle A) (t : A.transitions) :
    multiCycleCountTrans (c ::ₘ M) t = c.1.countTrans t + multiCycleCountTrans M t := by
  simp [multiCycleCountTrans]

@[simp]
theorem multiCycleCountTrans_add [DecidableEq Q] {A : VASS d Q} (M₁ M₂ : MultiCycle A)
    (t : A.transitions) :
    multiCycleCountTrans (M₁ + M₂) t =
      multiCycleCountTrans M₁ t + multiCycleCountTrans M₂ t := by
  simp [multiCycleCountTrans]

theorem sum_multiCycleCountTrans [DecidableEq Q] {A : VASS d Q} (M : MultiCycle A) :
    ∑ t : A.transitions, multiCycleCountTrans M t = multiCycleLength M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons c M ih =>
    simp only [multiCycleCountTrans_cons, multiCycleLength_cons, Finset.sum_add_distrib, ih,
      c.1.sum_countTrans]

theorem mulVec_updateMatrix_multiCycle [DecidableEq Q] {A : VASS d Q} (M : MultiCycle A) :
    A.updateMatrix *ᵥ (fun t => (multiCycleCountTrans M t : ℤ)) = multiCycleEffect M := by
  induction M using Multiset.induction_on with
  | empty =>
    funext i
    simp [Matrix.mulVec, dotProduct]
  | cons c M ih =>
    have hadd : (fun t : A.transitions => (multiCycleCountTrans (c ::ₘ M) t : ℤ)) =
        (fun t => (c.1.countTrans t : ℤ)) + (fun t => (multiCycleCountTrans M t : ℤ)) := by
      funext t
      simp
    rw [hadd, Matrix.mulVec_add, c.1.mulVec_updateMatrix_countTrans, ih, multiCycleEffect_cons]

theorem mulVec_incidenceMatrix_multiCycle [DecidableEq Q] {A : VASS d Q} (M : MultiCycle A) :
    A.incidenceMatrix *ᵥ (fun t => (multiCycleCountTrans M t : ℤ)) = 0 := by
  induction M using Multiset.induction_on with
  | empty =>
    funext p
    simp [Matrix.mulVec, dotProduct]
  | cons c M ih =>
    have hadd : (fun t : A.transitions => (multiCycleCountTrans (c ::ₘ M) t : ℤ)) =
        (fun t => (c.1.countTrans t : ℤ)) + (fun t => (multiCycleCountTrans M t : ℤ)) := by
      funext t
      simp
    rw [hadd, Matrix.mulVec_add, c.1.mulVec_incidenceMatrix_countTrans_of_isCycle c.2.1, ih,
      add_zero]

theorem multiCycleEffect_mem_cone {A : VASS d Q} (M : MultiCycle A) :
    (fun i => (multiCycleEffect M i : ℝ)) ∈ cone A.incRealSet := by
  induction M using Multiset.induction_on with
  | empty =>
    have h0 : (fun i : Fin d => (multiCycleEffect (0 : MultiCycle A) i : ℝ)) = 0 := by
      funext i; simp
    rw [h0]
    exact zero_mem_cone A.incRealSet
  | cons c M ih =>
    have hc : (fun i => (c.1.effect i : ℝ)) ∈ cone A.incRealSet :=
      subset_cone _ ⟨c.1.effect, ⟨c.1, c.2, rfl⟩, rfl⟩
    have hsum : (fun i => (multiCycleEffect (c ::ₘ M) i : ℝ)) =
        (fun i => (c.1.effect i : ℝ)) + (fun i => (multiCycleEffect M i : ℝ)) := by
      funext i
      simp
    rw [hsum]
    exact add_mem_cone hc ih

/-! ### Path Vertices and Simple Cycle Extraction -/

/-- The list of visited states `[p₀, p₁, …, pₙ]` of a path `π` of length `n`. -/
@[expose] def VPath.visitedStates {A : VASS d Q} (π : VPath A) : List Q :=
  π.start :: π.edges.map Transition.dst

/-- Characterization of `VPath.visitedStates` as starting state cons mapped destinations. -/
theorem VPath.visitedStates_eq {A : VASS d Q} (π : VPath A) :
    π.visitedStates = π.start :: π.edges.map Transition.dst := rfl

theorem VPath.length_visitedStates {A : VASS d Q} (π : VPath A) :
    π.visitedStates.length = π.length + 1 := by
  simp [visitedStates, length]

theorem VPath.visitedStates_mem_states {A : VASS d Q} (π : VPath A) :
    ∀ q ∈ π.visitedStates, q ∈ A.states := by
  intro q hq
  simp only [visitedStates, List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | ⟨t, ht, rfl⟩
  · exact π.start_mem
  · exact A.dst_mem t (π.edges_mem t ht)

theorem chainEnd_take_eq_getElem {q : Q} {l : List (Transition d Q)} (hc : IsChainFrom q l)
    {k : ℕ} (hk : k ≤ l.length) :
    chainEnd q (l.take k) = (q :: l.map Transition.dst)[k]'(by simp; omega) := by
  induction l generalizing q k with
  | nil =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rfl
  | cons t ts ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, chainEnd_cons, List.map_cons, List.getElem_cons_succ]
      exact ih hc.2 (by simpa using hk)

theorem VPath.visitedStates_getElem_eq_endState_take {A : VASS d Q} (π : VPath A) {k : ℕ}
    (hk : k ≤ π.length) :
    π.visitedStates[k]'(by rw [π.length_visitedStates]; omega) = (π.take k).endState :=
  (chainEnd_take_eq_getElem π.chain hk).symm

theorem src_eq_chainEnd_take {q : Q} {l : List (Transition d Q)} (hc : IsChainFrom q l)
    {k : ℕ} (hk : k < l.length) :
    (l[k]'hk).src = chainEnd q (l.take k) := by
  induction l generalizing q k with
  | nil => simp at hk
  | cons t ts ih =>
    cases k with
    | zero => exact hc.1
    | succ k =>
      simp only [List.getElem_cons_succ, List.take_succ_cons, chainEnd_cons]
      exact ih hc.2 (by simpa using hk)

/-- Subpath `π[i..j]` extracted from a path `π` for `i ≤ j ≤ π.length`. -/
@[expose] def VPath.slice {A : VASS d Q} (π : VPath A) (i j : ℕ) : VPath A :=
  (π.drop i).take (j - i)

theorem VPath.slice_start {A : VASS d Q} (π : VPath A) (i j : ℕ) :
    (π.slice i j).start = (π.take i).endState := rfl

theorem VPath.slice_edges {A : VASS d Q} (π : VPath A) (i j : ℕ) :
    (π.slice i j).edges = (π.edges.drop i).take (j - i) := rfl

theorem VPath.slice_length {A : VASS d Q} (π : VPath A) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ π.length) : (π.slice i j).length = j - i := by
  simp only [slice, take, drop, length, List.length_take, List.length_drop]
  have hj' : j ≤ π.edges.length := hj
  omega

theorem VPath.slice_endState {A : VASS d Q} (π : VPath A) {i j : ℕ} (hij : i ≤ j) :
    (π.slice i j).endState = (π.take j).endState := by
  have h1 : π.edges.take j = π.edges.take i ++ (π.edges.drop i).take (j - i) := by
    conv_lhs => rw [← List.take_append_drop i π.edges]
    rw [List.take_append]
    have htake : (π.edges.take i).take j = π.edges.take i := by
      rw [List.take_take, Nat.min_eq_right hij]
    have hlen : j - (π.edges.take i).length = j - min i π.edges.length := by
      simp only [List.length_take]
    rw [htake, hlen]
    by_cases hi : i ≤ π.edges.length
    · rw [Nat.min_eq_left hi]
    · have hdrop : π.edges.drop i = [] := List.drop_eq_nil_of_le (by omega)
      simp [hdrop]
  simp only [slice, take, drop, endState]
  rw [h1, chainEnd_append]

theorem VPath.map_src_eq_visitedStates_dropLast {A : VASS d Q} (π : VPath A) :
    π.edges.map Transition.src = π.visitedStates.dropLast := by
  apply List.ext_getElem
  · simp [visitedStates]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_dropLast]
    have hk : k < π.edges.length := by simpa using h1
    have hsrc := src_eq_chainEnd_take π.chain hk
    have hvis := π.visitedStates_getElem_eq_endState_take (k := k) hk.le
    rw [hvis]
    exact hsrc

theorem VPath.visitedStates_nodup_length_lt {A : VASS d Q} {π : VPath A}
    (hnd : π.visitedStates.Nodup) : π.length < A.states.card := by
  classical
  have hsub : π.visitedStates.toFinset ⊆ A.states := by
    intro q hq
    exact π.visitedStates_mem_states q (List.mem_toFinset.mp hq)
  have hcard : π.visitedStates.length = π.visitedStates.toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  have hle : π.length + 1 ≤ A.states.card := by
    rw [← π.length_visitedStates, hcard]
    exact Finset.card_le_card hsub
  omega

theorem VPath.drop_endState {A : VASS d Q} (π : VPath A) (k : ℕ) :
    (π.drop k).endState = π.endState := by
  simp only [VPath.endState_eq_chainEnd, VPath.drop_start, VPath.drop_edges, VPath.take_start,
    VPath.take_edges]
  rw [← chainEnd_append, List.take_append_drop]

/-- If a path has a repeated visited state, it contains a simple cycle whose removal leaves a
strictly shorter path with the same endpoints. -/
theorem exists_remove_simple_cycle {A : VASS d Q} (π : VPath A) (hdup : ¬ π.visitedStates.Nodup) :
    ∃ (γ : SimpleCycle A) (π' : VPath A),
      π'.start = π.start ∧ π'.endState = π.endState ∧
      π.length = γ.1.length + π'.length ∧
      π.effect = γ.1.effect + π'.effect ∧
      (∀ [DecidableEq Q] (t : A.transitions),
        π.countTrans t = γ.1.countTrans t + π'.countTrans t) := by
  classical
  have hex : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2 ≤ π.length ∧
      (π.take p.1).endState = (π.take p.2).endState := by
    have hnot : ¬ ∀ i j : Fin π.visitedStates.length,
        π.visitedStates[i] = π.visitedStates[j] → i = j := by
      intro hinj
      exact hdup (List.nodup_iff_injective_getElem.mpr fun i j h => hinj i j h)
    push Not at hnot
    rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    rw [π.length_visitedStates] at hi hj
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine ⟨(i, j), hlt, Nat.lt_succ_iff.mp hj, ?_⟩
      rw [← π.visitedStates_getElem_eq_endState_take (Nat.lt_succ_iff.mp hi),
        ← π.visitedStates_getElem_eq_endState_take (Nat.lt_succ_iff.mp hj)]
      exact heq
    · refine ⟨(j, i), hgt, Nat.lt_succ_iff.mp hi, ?_⟩
      rw [← π.visitedStates_getElem_eq_endState_take (Nat.lt_succ_iff.mp hj),
        ← π.visitedStates_getElem_eq_endState_take (Nat.lt_succ_iff.mp hi)]
      exact heq.symm
  let P : ℕ → Prop := fun len => 0 < len ∧ ∃ i, i + len ≤ π.length ∧
    (π.take i).endState = (π.take (i + len)).endState
  have hP : ∃ len, P len := by
    rcases hex with ⟨⟨i, j⟩, hij, hj, heq⟩
    refine ⟨j - i, Nat.sub_pos_of_lt hij, i, by omega, ?_⟩
    simpa [Nat.add_sub_cancel' hij.le] using heq
  let len := Nat.find hP
  have hlenSpec : P len := Nat.find_spec hP
  have hlenMin : ∀ len' < len, ¬ P len' := fun len' hlt => Nat.find_min hP hlt
  rcases hlenSpec with ⟨hlenPos, i, hijLen, hEndEq⟩
  let j := i + len
  have hij : i < j := by omega
  have hj : j ≤ π.length := hijLen
  let γ : VPath A := π.slice i j
  have hγLen : γ.length = len := by
    simpa [γ, j] using π.slice_length hij.le hj
  have hγCyc : γ.IsCycle := by
    refine ⟨by omega, ?_⟩
    rw [π.slice_endState hij.le, π.slice_start]
    exact hEndEq.symm
  have hγSimple : γ.IsSimpleCycle := by
    refine ⟨hγCyc, ?_⟩
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have hlenMap : (γ.edges.map Transition.src).length = len := by
      rw [List.length_map]
      exact hγLen
    have ha' : a < len := hlenMap ▸ ha
    have hb' : b < len := hlenMap ▸ hb
    apply Fin.ext
    dsimp only
    by_contra hne
    have hst : ∀ x (hx : x < len),
        (γ.edges.map Transition.src)[x]'(by omega) = (π.take (i + x)).endState := by
      intro x hx
      rw [List.getElem_map]
      have hx' : x < γ.edges.length := by
        change x < γ.length
        omega
      rw [src_eq_chainEnd_take γ.chain hx']
      change (γ.take x).endState = (π.take (i + x)).endState
      have htake : (γ.take x).edges = (π.edges.drop i).take x := by
        simp only [VPath.take_edges, γ, VPath.slice_edges, List.take_take]
        congr 1
        omega
      have hslice : γ.take x = π.slice i (i + x) := by
        ext
        · rfl
        · simp [htake, VPath.slice_edges]
      rw [hslice, π.slice_endState (Nat.le_add_right i x)]
    have heq' : (π.take (i + a)).endState = (π.take (i + b)).endState := by
      rw [← hst a ha', ← hst b hb']
      exact heq
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hlenMin (b - a) (by omega) ⟨by omega, i + a, by omega, by
        simpa [show i + a + (b - a) = i + b by omega] using heq'⟩
    · exact hlenMin (a - b) (by omega) ⟨by omega, i + b, by omega, by
        simpa [show i + b + (a - b) = i + a by omega] using heq'.symm⟩
  let π' : VPath A := (π.take i).append (π.drop j) hEndEq
  have hEdgesSplit : π.edges = (π.take i).edges ++ γ.edges ++ (π.drop j).edges := by
    simp only [VPath.take_edges, VPath.drop_edges, γ, VPath.slice_edges]
    conv_lhs => rw [← List.take_append_drop i π.edges]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop (j - i) (π.edges.drop i)]
    rw [List.drop_drop]
    congr 2
    omega
  refine ⟨⟨γ, hγSimple⟩, π', rfl, ?_, ?_, ?_, ?_⟩
  · exact (VPath.append_endState _ _ _).trans (π.drop_endState j)
  · have h1 : π'.length = (π.take i).length + (π.drop j).length := VPath.append_length _ _ _
    have hlen := congrArg List.length hEdgesSplit
    simp only [List.length_append] at hlen
    change π.edges.length = γ.edges.length + π'.length
    rw [h1]
    change π.edges.length = γ.edges.length + ((π.take i).edges.length + (π.drop j).edges.length)
    omega
  · funext coord
    have h1 : π'.effect coord = (π.take i).effect coord + (π.drop j).effect coord :=
      congrFun (VPath.append_effect _ _ _) coord
    have hmap := congrArg (fun l => (l.map fun t => t.update coord).sum) hEdgesSplit
    simp only [List.map_append, List.sum_append] at hmap
    simp only [Pi.add_apply]
    rw [h1]
    simp only [VPath.effect_eq_sum]
    linarith
  · intro _ t
    have hcnt := congrArg (fun l => l.count t.1) hEdgesSplit
    simp only [List.count_append] at hcnt
    have hπ' : π'.countTrans t = (π.take i).edges.count t.1 + (π.drop j).edges.count t.1 := by
      rw [VPath.countTrans_eq_count, show π'.edges = (π.take i).edges ++ (π.drop j).edges from rfl,
        List.count_append]
    simp only [VPath.countTrans_eq_count] at hπ' ⊢
    omega

/-- Path decomposition into simple cycles (`Decomp(π)`, `main.tex:583-591`): every path `π`
decomposes into a multi-cycle `M` and a vertex-simple remainder `π'` (`length < |Q|`) with the
same endpoints, matching lengths, effects, and transition multiplicities. -/
theorem exists_decomp_path {A : VASS d Q} (π : VPath A) :
    ∃ (M : MultiCycle A) (π' : VPath A),
      π'.start = π.start ∧ π'.endState = π.endState ∧
      π'.visitedStates.Nodup ∧ π'.length < A.states.card ∧
      π.length = multiCycleLength M + π'.length ∧
      π.effect = multiCycleEffect M + π'.effect ∧
      (∀ [DecidableEq Q] (t : A.transitions),
        π.countTrans t = multiCycleCountTrans M t + π'.countTrans t) := by
  classical
  suffices h : ∀ n (π : VPath A), π.length ≤ n →
      ∃ (M : MultiCycle A) (π' : VPath A),
        π'.start = π.start ∧ π'.endState = π.endState ∧
        π'.visitedStates.Nodup ∧ π'.length < A.states.card ∧
        π.length = multiCycleLength M + π'.length ∧
        π.effect = multiCycleEffect M + π'.effect ∧
        (∀ [DecidableEq Q] (t : A.transitions),
          π.countTrans t = multiCycleCountTrans M t + π'.countTrans t) from
    h π.length π le_rfl
  intro n
  induction n with
  | zero =>
    intro π hlen
    have h0 : π.length = 0 := Nat.eq_zero_of_le_zero hlen
    have hed : π.edges = [] := List.eq_nil_of_length_eq_zero h0
    have hnd : π.visitedStates.Nodup := by simp [VPath.visitedStates, hed]
    refine ⟨0, π, rfl, rfl, hnd, π.visitedStates_nodup_length_lt hnd, by simp, by simp, ?_⟩
    intro _ t; simp
  | succ n ih =>
    intro π hlen
    by_cases hnd : π.visitedStates.Nodup
    · refine ⟨0, π, rfl, rfl, hnd, π.visitedStates_nodup_length_lt hnd, by simp, by simp, ?_⟩
      intro _ t; simp
    · obtain ⟨γ, π₁, hs, he, hL, hE, hC⟩ := exists_remove_simple_cycle π hnd
      have hlen1 : π₁.length ≤ n := by
        have hγpos : 1 ≤ γ.1.length := γ.2.1.1
        omega
      obtain ⟨M, π', hs', he', hnd', hlt', hL', hE', hC'⟩ := ih π₁ hlen1
      refine ⟨γ ::ₘ M, π', hs'.trans hs, he'.trans he, hnd', hlt', ?_, ?_, ?_⟩
      · simp only [multiCycleLength_cons]
        omega
      · funext coord
        have h1 := congrFun hE coord
        have h2 := congrFun hE' coord
        simp only [multiCycleEffect_cons, Pi.add_apply] at h1 h2 ⊢
        linarith
      · intro _ t
        simp only [multiCycleCountTrans_cons]
        have h1 := hC t
        have h2 := hC' t
        omega

/-- Every cycle decomposes exactly into a multi-cycle (zero remainder). -/
theorem exists_multicycle_of_cycle {A : VASS d Q} {π : VPath A} (hcyc : π.IsCycle) :
    ∃ M : MultiCycle A,
      multiCycleLength M = π.length ∧
      multiCycleEffect M = π.effect ∧
      (∀ [DecidableEq Q] (t : A.transitions), multiCycleCountTrans M t = π.countTrans t) := by
  obtain ⟨M, π', hs, he, hnd, _, hL, hE, hC⟩ := exists_decomp_path π
  have hnil : π'.edges = [] := by
    by_contra hne
    have hhead : π'.start ∈ π'.edges.map Transition.dst := by
      have hlast : π'.endState ∈ π'.edges.map Transition.dst := by
        cases hrev : π'.edges.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
        | cons t ts =>
          have hmem : t ∈ π'.edges := List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
          have hend : π'.endState = t.dst := by
            have heq : π'.edges = ts.reverse ++ [t] := by
              rw [← List.reverse_cons, ← hrev, List.reverse_reverse]
            simp only [VPath.endState_eq_chainEnd, heq, chainEnd_append, chainEnd_cons,
              chainEnd_nil]
          rw [hend]
          exact List.mem_map.mpr ⟨t, hmem, rfl⟩
      rwa [he, hcyc.2, ← hs] at hlast
    rw [VPath.visitedStates, List.nodup_cons] at hnd
    exact hnd.1 hhead
  have hlen0 : π'.length = 0 := by simp [VPath.length_eq_edges_length, hnil]
  have heff0 : π'.effect = 0 := by funext i; simp [VPath.effect_eq_sum, hnil]
  refine ⟨M, by omega, ?_, ?_⟩
  · rw [hE, heff0, add_zero]
  · intro _ t
    have hc0 : π'.countTrans t = 0 := by simp [VPath.countTrans_eq_count, hnil]
    have hct := hC t
    omega

theorem cycle_effect_mem_cone {A : VASS d Q} {π : VPath A} (hcyc : π.IsCycle) :
    (fun i => (π.effect i : ℝ)) ∈ cone A.incRealSet := by
  obtain ⟨M, _, hE, _⟩ := exists_multicycle_of_cycle hcyc
  rw [← hE]
  exact multiCycleEffect_mem_cone M

/-- Shortening any path from `p` to `q` to a vertex-simple path of length `< |Q|`. -/
theorem exists_simple_path_of_path {A : VASS d Q} (π : VPath A) :
    ∃ π' : VPath A, π'.start = π.start ∧ π'.endState = π.endState ∧
      π'.visitedStates.Nodup ∧ π'.length < A.states.card := by
  obtain ⟨_, π', hs, he, hnd, hlt, _, _, _⟩ := exists_decomp_path π
  exact ⟨π', hs, he, hnd, hlt⟩

/-- In a strongly connected VASS, every transition lies on a simple cycle. -/
theorem exists_simple_cycle_through_transition {A : VASS d Q} (hSC : A.StronglyConnected)
    {t : Transition d Q} (ht : t ∈ A.transitions) :
    ∃ γ : SimpleCycle A, t ∈ γ.1.edges := by
  by_cases hloop : t.dst = t.src
  · let γ := VPath.single A t ht
    have hcyc : γ.IsCycle := ⟨le_rfl, hloop⟩
    have hsimp : γ.IsSimpleCycle := ⟨hcyc, by simp [γ, VPath.single_edges]⟩
    exact ⟨⟨γ, hsimp⟩, List.mem_singleton_self t⟩
  · obtain ⟨π₀, hs₀, he₀, _⟩ := hSC t.dst (A.dst_mem t ht) t.src (A.src_mem t ht)
    obtain ⟨π, hs, he, hnd, _⟩ := exists_simple_path_of_path π₀
    rw [hs₀] at hs
    rw [he₀] at he
    let γ := (VPath.single A t ht).append π (by simpa using hs.symm)
    have hcyc : γ.IsCycle := by
      refine ⟨by simp [γ], ?_⟩
      simpa [γ] using he
    have hsimp : γ.IsSimpleCycle := by
      refine ⟨hcyc, ?_⟩
      have hmap : γ.edges.map Transition.src = t.src :: π.edges.map Transition.src := rfl
      rw [hmap, List.nodup_cons]
      have hsrc : π.edges.map Transition.src = π.visitedStates.dropLast :=
        π.map_src_eq_visitedStates_dropLast
      rw [hsrc]
      refine ⟨?_, hnd.sublist (List.dropLast_sublist _)⟩
      intro hmem
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      have hkLt : k < π.length := by
        simp only [List.length_dropLast, π.length_visitedStates] at hk
        omega
      have hkVis : π.visitedStates[k]'(by rw [π.length_visitedStates]; omega) = t.src := by
        simpa [List.getElem_dropLast] using hget
      have hEndVis : π.visitedStates[π.length]'(by rw [π.length_visitedStates]; omega) = t.src := by
        rw [π.visitedStates_getElem_eq_endState_take le_rfl]
        have htakeAll : (π.take π.length).endState = π.endState := by
          rw [VPath.take_length_self]
        exact htakeAll.trans he
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have heqIdx : (⟨k, by rw [π.length_visitedStates]; omega⟩ : Fin π.visitedStates.length) =
          ⟨π.length, by rw [π.length_visitedStates]; omega⟩ :=
        hinj (hkVis.trans hEndVis.symm)
      have : k = π.length := congrArg Fin.val heqIdx
      omega
    exact ⟨⟨γ, hsimp⟩, List.mem_cons_self⟩

/-! ### Circulation Decomposition (`lem:solution-is-multcycle`) -/

/-- Follow positive-`μ` edges for `k + 1` steps starting at `t₀.src`, given `F μ = 0`. -/
private theorem exists_pos_path_of_incidence_zero [DecidableEq Q] {A : VASS d Q}
    {μ : A.transitions → ℕ}
    (hF : A.incidenceMatrix *ᵥ (fun t => (μ t : ℤ)) = 0)
    {t₀ : A.transitions} (ht₀ : 0 < μ t₀) (k : ℕ) :
    ∃ π : VPath A, π.start = t₀.1.src ∧ π.length = k + 1 ∧
      (∀ e ∈ π.edges, ∃ he : e ∈ A.transitions, 0 < μ ⟨e, he⟩) := by
  induction k with
  | zero =>
    refine ⟨VPath.single A t₀.1 t₀.2, rfl, rfl, ?_⟩
    intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨t₀.2, ht₀⟩
  | succ k ih =>
    obtain ⟨π, hs, hlen, hpos⟩ := ih
    have hne : π.edges ≠ [] := by
      intro hnil
      simp [VPath.length_eq_edges_length, hnil] at hlen
    cases hrev : π.edges.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
    | cons elast rest =>
      have helastMem : elast ∈ π.edges :=
        List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
      obtain ⟨heT, hμpos⟩ := hpos elast helastMem
      have hdst : elast.dst = π.endState := by
        have heq : π.edges = rest.reverse ++ [elast] := by
          rw [← List.reverse_cons, ← hrev, List.reverse_reverse]
        simp only [VPath.endState_eq_chainEnd, heq, chainEnd_append, chainEnd_cons, chainEnd_nil]
      have hpF := congrFun hF ⟨π.endState, π.endState_mem⟩
      have hmap : A.incidenceMatrix.map (Int.cast : ℤ → ℤ) = A.incidenceMatrix := by
        ext p t; simp
      rw [← hmap, A.mulVec_incidenceMatrix] at hpF
      simp only [Pi.zero_apply, sub_eq_zero] at hpF
      have hindeg : (0 : ℤ) < ∑ t : A.transitions,
          if t.1.dst = π.endState then (μ t : ℤ) else 0 := by
        refine lt_of_lt_of_le (by exact_mod_cast hμpos : (0 : ℤ) < (μ ⟨elast, heT⟩ : ℤ)) ?_
        have hle := Finset.single_le_sum
          (f := fun t : A.transitions => if t.1.dst = π.endState then (μ t : ℤ) else 0)
          (fun t _ => by split_ifs <;> positivity)
          (Finset.mem_univ ⟨elast, heT⟩)
        simpa [hdst] using hle
      have houtdeg : (0 : ℤ) < ∑ t : A.transitions,
          if t.1.src = π.endState then (μ t : ℤ) else 0 := hpF ▸ hindeg
      have hexOut : ∃ t : A.transitions, t.1.src = π.endState ∧ 0 < μ t := by
        by_contra hall
        push Not at hall
        have hzero : (∑ t : A.transitions,
            if t.1.src = π.endState then (μ t : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with hsrc
          · have h0 : μ t = 0 := Nat.eq_zero_of_le_zero (hall t hsrc)
            simp [h0]
          · rfl
        linarith
      obtain ⟨tnext, hsrcNext, hμNext⟩ := hexOut
      have hconn : π.endState = (VPath.single A tnext.1 tnext.2).start := hsrcNext.symm
      refine ⟨π.append (VPath.single A tnext.1 tnext.2) hconn, hs, ?_, ?_⟩
      · rw [VPath.append_length, VPath.single_length, hlen]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hpos e h1
        · rw [List.mem_singleton.mp h2]
          exact ⟨tnext.2, hμNext⟩

/-- Exact Eulerian cycle decomposition: every nonnegative integer circulation `μ : T → ℕ` with
`F μ = 0` decomposes into a multi-cycle `M` matching `μ` on every transition
(`main.tex:629-634`, `lem:solution-is-multcycle`). -/
theorem exists_multicycle_of_incidence_zero [DecidableEq Q] (A : VASS d Q)
    (μ : A.transitions → ℕ)
    (hF : A.incidenceMatrix *ᵥ (fun t => (μ t : ℤ)) = 0) :
    ∃ M : MultiCycle A,
      (∀ t, multiCycleCountTrans M t = μ t) ∧
      multiCycleEffect M = A.updateMatrix *ᵥ (fun t => (μ t : ℤ)) ∧
      multiCycleLength M = ∑ t : A.transitions, μ t := by
  suffices h : ∀ S (μ : A.transitions → ℕ),
      (∑ t : A.transitions, μ t) ≤ S →
      A.incidenceMatrix *ᵥ (fun t => (μ t : ℤ)) = 0 →
      ∃ M : MultiCycle A, ∀ t, multiCycleCountTrans M t = μ t by
    obtain ⟨M, hM⟩ := h (∑ t : A.transitions, μ t) μ le_rfl hF
    refine ⟨M, hM, ?_, ?_⟩
    · rw [← mulVec_updateMatrix_multiCycle M]
      congr 1
      funext t
      exact congrArg Int.ofNat (hM t)
    · rw [← sum_multiCycleCountTrans M]
      exact Finset.sum_congr rfl fun t _ => hM t
  intro S
  induction S with
  | zero =>
    intro μ hS hF
    refine ⟨0, fun t => ?_⟩
    have h0 : μ t = 0 := Nat.eq_zero_of_le_zero <|
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hS
    simp [h0]
  | succ S ih =>
    intro μ hS hF
    by_cases hzero : ∀ t, μ t = 0
    · exact ⟨0, fun t => by simp [hzero t]⟩
    · push Not at hzero
      obtain ⟨t₀, ht₀ne⟩ := hzero
      have ht₀ : 0 < μ t₀ := Nat.pos_of_ne_zero ht₀ne
      obtain ⟨π, _, hlen, hpos⟩ := exists_pos_path_of_incidence_zero hF ht₀ A.states.card
      have hdup : ¬ π.visitedStates.Nodup := fun hnd => by
        have := π.visitedStates_nodup_length_lt hnd
        omega
      obtain ⟨γ, _, _, _, _, _, hC⟩ := exists_remove_simple_cycle π hdup
      have hcountLe : ∀ t : A.transitions, γ.1.countTrans t ≤ μ t := by
        intro t
        by_cases hmem : t.1 ∈ γ.1.edges
        · have hndEdges : γ.1.edges.Nodup :=
            List.Nodup.of_map Transition.src γ.2.2
          have hle1 : γ.1.countTrans t ≤ 1 := by
            rw [VPath.countTrans_eq_count]
            exact List.nodup_iff_count_le_one.mp hndEdges t.1
          have hmemπ : t.1 ∈ π.edges := by
            have hc1 : 0 < γ.1.countTrans t := List.count_pos_iff.mpr hmem
            have hcπ : 0 < π.countTrans t := by have := hC t; omega
            exact List.count_pos_iff.mp hcπ
          obtain ⟨heT, hμp⟩ := hpos t.1 hmemπ
          have heq : (⟨t.1, heT⟩ : A.transitions) = t := Subtype.ext rfl
          rw [heq] at hμp
          omega
        · have h0 : γ.1.countTrans t = 0 := List.count_eq_zero.mpr hmem
          omega
      let μ' : A.transitions → ℕ := fun t => μ t - γ.1.countTrans t
      have hadd : (fun t => (μ t : ℤ)) =
          (fun t => (γ.1.countTrans t : ℤ)) + (fun t => (μ' t : ℤ)) := by
        funext t
        have hle := hcountLe t
        simp only [Pi.add_apply, μ']
        omega
      have hF' : A.incidenceMatrix *ᵥ (fun t => (μ' t : ℤ)) = 0 := by
        rw [hadd, Matrix.mulVec_add, γ.1.mulVec_incidenceMatrix_countTrans_of_isCycle γ.2.1,
          zero_add] at hF
        exact hF
      have hS' : ∑ t : A.transitions, μ' t ≤ S := by
        have hsum : ∑ t : A.transitions, μ t =
            (∑ t : A.transitions, γ.1.countTrans t) + ∑ t : A.transitions, μ' t := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hle := hcountLe t
          simp only [μ']
          omega
        rw [γ.1.sum_countTrans] at hsum
        have hγpos : 1 ≤ γ.1.length := γ.2.1.1
        omega
      obtain ⟨M, hM⟩ := ih μ' hS' hF'
      refine ⟨γ ::ₘ M, fun t => ?_⟩
      simp only [multiCycleCountTrans_cons, hM t, μ']
      have hle := hcountLe t
      omega

/-- **Lemma `lem:solution-is-multcycle`** (Kosaraju–Sullivan 1988, `main.tex:1201-1206`):
An integer vector `μ ∈ ℤ^T` solves `U μ ≥ 0, μ ≥ 0, F μ = 0` iff there is a nonnegative
multi-cycle `M` in `A` whose transition count vector equals `μ`. -/
theorem solution_is_multicycle_iff [DecidableEq Q] (A : VASS d Q) (μ : A.transitions → ℤ) :
    ((∀ i, 0 ≤ (A.updateMatrix *ᵥ μ) i) ∧ (∀ t, 0 ≤ μ t) ∧ A.incidenceMatrix *ᵥ μ = 0) ↔
      ∃ M : MultiCycle A, (∀ i, 0 ≤ multiCycleEffect M i) ∧
        ∀ t, (multiCycleCountTrans M t : ℤ) = μ t := by
  constructor
  · rintro ⟨hU, hnn, hF⟩
    let μN : A.transitions → ℕ := fun t => (μ t).toNat
    have hcast : (fun t => (μN t : ℤ)) = μ := funext fun t => Int.toNat_of_nonneg (hnn t)
    rw [← hcast] at hU hF
    obtain ⟨M, hM, hE, _⟩ := exists_multicycle_of_incidence_zero A μN hF
    refine ⟨M, fun i => by rw [hE]; exact hU i, fun t => ?_⟩
    rw [hM t]
    exact Int.toNat_of_nonneg (hnn t)
  · rintro ⟨M, hE, hM⟩
    have hcast : (fun t => (multiCycleCountTrans M t : ℤ)) = μ := funext hM
    refine ⟨fun i => ?_, fun t => ?_, ?_⟩
    · rw [← hcast, mulVec_updateMatrix_multiCycle M]
      exact hE i
    · rw [← hM t]
      exact Nat.cast_nonneg _
    · rw [← hcast]
      exact mulVec_incidenceMatrix_multiCycle M

theorem exists_solution_ge_iff_multicycle [DecidableEq Q] (A : VASS d Q)
    (μ₀ : A.transitions → ℕ) :
    (∃ μ : A.transitions → ℤ,
      (∀ t, (μ₀ t : ℤ) ≤ μ t) ∧ (∀ i, 0 ≤ (A.updateMatrix *ᵥ μ) i) ∧
        A.incidenceMatrix *ᵥ μ = 0) ↔
      ∃ M : MultiCycle A, (∀ i, 0 ≤ multiCycleEffect M i) ∧
        ∀ t, μ₀ t ≤ multiCycleCountTrans M t := by
  constructor
  · rintro ⟨μ, hge, hU, hF⟩
    have hnn : ∀ t, 0 ≤ μ t := fun t => le_trans (Nat.cast_nonneg _) (hge t)
    obtain ⟨M, hE, hM⟩ := (solution_is_multicycle_iff A μ).mp ⟨hU, hnn, hF⟩
    exact ⟨M, hE, fun t => by have := hge t; rw [← hM t] at this; exact_mod_cast this⟩
  · rintro ⟨M, hE, hge⟩
    refine ⟨fun t => (multiCycleCountTrans M t : ℤ), fun t => Int.ofNat_le.mpr (hge t), ?_, ?_⟩
    · rw [mulVec_updateMatrix_multiCycle M]; exact hE
    · exact mulVec_incidenceMatrix_multiCycle M

/-! ### Splicing and Merging Cycles in Strongly Connected VASSs -/

/-- Insert a cycle `γ` into a path `π` at a state `γ.start ∈ π.visitedStates`. -/
theorem splice_cycle_into_path {A : VASS d Q} (π γ : VPath A) (hcyc : γ.IsCycle)
    (hvis : γ.start ∈ π.visitedStates) :
    ∃ π' : VPath A,
      π'.start = π.start ∧ π'.endState = π.endState ∧
      π'.length = π.length + γ.length ∧
      π'.effect = π.effect + γ.effect ∧
      (∀ q ∈ π.visitedStates, q ∈ π'.visitedStates) ∧
      (∀ q ∈ γ.visitedStates, q ∈ π'.visitedStates) ∧
      (∀ [DecidableEq Q] (t : A.transitions),
        π'.countTrans t = π.countTrans t + γ.countTrans t) := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hvis
  have hkLe : k ≤ π.length := by
    rw [π.length_visitedStates] at hk
    omega
  have hmid : (π.take k).endState = γ.start := by
    rw [← π.visitedStates_getElem_eq_endState_take hkLe]
    exact hget
  let π₁ := (π.take k).append γ hmid
  have hmid₂ : π₁.endState = (π.drop k).start := by
    simp only [π₁, VPath.append_endState, hcyc.2, VPath.drop_start]
    exact hmid.symm
  let π' := π₁.append (π.drop k) hmid₂
  have hEdges : π'.edges = (π.take k).edges ++ γ.edges ++ (π.drop k).edges := rfl
  have hπEdges : π.edges = (π.take k).edges ++ (π.drop k).edges :=
    (List.take_append_drop k π.edges).symm
  refine ⟨π', rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (VPath.append_endState _ _ _).trans (π.drop_endState k)
  · simp only [VPath.length_eq_edges_length, hEdges, List.length_append]
    have hlen := congrArg List.length hπEdges
    simp only [List.length_append] at hlen
    omega
  · funext i
    simp only [VPath.effect_eq_sum, hEdges, Pi.add_apply, List.map_append, List.sum_append]
    have heff := congrArg (fun l => (l.map fun t => t.update i).sum) hπEdges
    simp only [List.map_append, List.sum_append] at heff
    linarith
  · intro q hq
    simp only [VPath.visitedStates, List.mem_cons, List.mem_map] at hq ⊢
    rcases hq with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · rw [hπEdges, List.mem_append] at ht
      right
      refine ⟨t, ?_, rfl⟩
      rw [hEdges, List.mem_append, List.mem_append]
      rcases ht with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
  · intro q hq
    simp only [VPath.visitedStates, List.mem_cons, List.mem_map] at hq ⊢
    rcases hq with rfl | ⟨t, ht, rfl⟩
    · simp only [VPath.visitedStates, List.mem_cons, List.mem_map] at hvis
      rcases hvis with hstart | ⟨t, ht, htdst⟩
      · exact Or.inl hstart
      · rw [hπEdges, List.mem_append] at ht
        right
        refine ⟨t, ?_, htdst⟩
        rw [hEdges, List.mem_append, List.mem_append]
        rcases ht with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
    · right
      refine ⟨t, ?_, rfl⟩
      rw [hEdges, List.mem_append, List.mem_append]
      exact Or.inl (Or.inr ht)
  · intro _ t
    simp only [VPath.countTrans_eq_count, hEdges, List.count_append]
    have hcnt := congrArg (fun l => l.count t.1) hπEdges
    simp only [List.count_append] at hcnt
    omega

/-- In a strongly connected VASS, for every state `p ∈ Q`, there exists a cycle starting and ending
at `p` that visits every state of `Q` (`main.tex:704, 786`). -/
theorem exists_spanning_cycle {A : VASS d Q} (hSC : A.StronglyConnected) {p : Q}
    (hp : p ∈ A.states) :
    ∃ C : VPath A, C.start = p ∧ C.IsCycle ∧ ∀ q ∈ A.states, q ∈ C.visitedStates := by
  classical
  suffices h : ∀ S : Finset Q, S ⊆ A.states →
      ∃ C : VPath A, C.start = p ∧ C.IsCycle ∧ ∀ q ∈ S, q ∈ C.visitedStates from
    h A.states Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨C, hs, he, hlen⟩ := hSC p hp p hp
    exact ⟨C, hs, ⟨hlen, he.trans hs.symm⟩, by simp⟩
  | @insert q S hqS ih =>
    intro hsub
    have hqA : q ∈ A.states := hsub (Finset.mem_insert_self q S)
    obtain ⟨C, hCs, hCcyc, hCvis⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    obtain ⟨α, hαs, hαe, hαlen⟩ := hSC p hp q hqA
    obtain ⟨β, hβs, hβe, _⟩ := hSC q hqA p hp
    let γ := α.append β (hαe.trans hβs.symm)
    have hγcyc : γ.IsCycle := by
      refine ⟨?_, ?_⟩
      · rw [VPath.append_length]; omega
      · rw [VPath.append_endState, VPath.append_start, hβe, hαs]
    have hqγ : q ∈ γ.visitedStates := by
      have hαne : α.edges ≠ [] := by
        intro hnil; simp [VPath.length_eq_edges_length, hnil] at hαlen
      cases hrev : α.edges.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hαne
      | cons t ts =>
        have htMem : t ∈ α.edges := List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
        have hdst : t.dst = q := by
          have heq : α.edges = ts.reverse ++ [t] := by
            rw [← List.reverse_cons, ← hrev, List.reverse_reverse]
          have h1 := hαe
          simp only [VPath.endState_eq_chainEnd, heq, chainEnd_append, chainEnd_cons,
            chainEnd_nil] at h1
          exact h1
        simp only [VPath.visitedStates, List.mem_cons, List.mem_map]
        right
        exact ⟨t, List.mem_append_left _ htMem, hdst⟩
    have hC'start : γ.start ∈ C.visitedStates := by
      rw [show γ.start = p from hαs, ← hCs]
      exact List.mem_cons_self
    obtain ⟨C', hC's, hC'e, hC'len, _, hvis1, hvis2, _⟩ :=
      splice_cycle_into_path C γ hγcyc hC'start
    refine ⟨C', hC's.trans hCs,
      ⟨by have := hCcyc.1; omega, hC'e.trans (hCcyc.2.trans hC's.symm)⟩, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hvis2 x hqγ
    · exact hvis1 x (hCvis x hxS)

/-- Splice all cycles of a multi-cycle `M` into a spanning cycle `C`. -/
theorem splice_multicycle_into_spanning_cycle {A : VASS d Q} {C : VPath A}
    (hCcyc : C.IsCycle) (hSpan : ∀ q ∈ A.states, q ∈ C.visitedStates) (M : MultiCycle A) :
    ∃ C' : VPath A,
      C'.start = C.start ∧ C'.IsCycle ∧
      C'.length = C.length + multiCycleLength M ∧
      C'.effect = C.effect + multiCycleEffect M ∧
      (∀ q ∈ A.states, q ∈ C'.visitedStates) := by
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨C, rfl, hCcyc, by simp, by simp, hSpan⟩
  | cons γ M ih =>
    obtain ⟨C₁, hC₁s, hC₁cyc, hC₁len, hC₁eff, hC₁span⟩ := ih
    obtain ⟨C', hC's, hC'e, hC'len, hC'eff, hvis1, _, _⟩ :=
      splice_cycle_into_path C₁ γ.1 γ.2.1 (hC₁span γ.1.start γ.1.start_mem)
    refine ⟨C', hC's.trans hC₁s,
      ⟨by have := hC₁cyc.1; omega, hC'e.trans (hC₁cyc.2.trans hC's.symm)⟩,
      ?_, ?_, fun q hq => hvis1 q (hC₁span q hq)⟩
    · simp only [multiCycleLength_cons]
      omega
    · funext i
      have h1 := congrFun hC'eff i
      have h2 := congrFun hC₁eff i
      simp only [multiCycleEffect_cons, Pi.add_apply] at h1 h2 ⊢
      linarith

/-- Rotate a cycle `c` to start at any visited state `q ∈ c.visitedStates`. -/
theorem rotate_cycle {A : VASS d Q} {c : VPath A} (hcyc : c.IsCycle) {q : Q}
    (hq : q ∈ c.visitedStates) :
    ∃ c' : VPath A, c'.start = q ∧ c'.IsCycle ∧
      c'.length = c.length ∧ c'.effect = c.effect ∧
      (∀ e, e ∈ c'.edges ↔ e ∈ c.edges) := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq
  have hkLe : k ≤ c.length := by rw [c.length_visitedStates] at hk; omega
  have hmid : (c.take k).endState = q := by
    rw [← c.visitedStates_getElem_eq_endState_take hkLe]; exact hget
  have hconn : (c.drop k).endState = (c.take k).start :=
    (c.drop_endState k).trans hcyc.2
  let cr := (c.drop k).append (c.take k) hconn
  have hSplit : c.edges = (c.take k).edges ++ (c.drop k).edges :=
    (List.take_append_drop k c.edges).symm
  have hcrEdges : cr.edges = (c.drop k).edges ++ (c.take k).edges := rfl
  have hcrLen : cr.length = c.length := by
    have hlen1 := congrArg List.length hSplit
    simp only [List.length_append] at hlen1
    simp only [VPath.length_eq_edges_length, hcrEdges, List.length_append]
    omega
  refine ⟨cr, hmid, ⟨hcrLen.symm ▸ hcyc.1, ?_⟩, hcrLen, ?_, ?_⟩
  · rw [VPath.append_endState, VPath.append_start]
    rfl
  · funext i
    have heff1 := congrArg (fun l => (l.map fun t => t.update i).sum) hSplit
    simp only [List.map_append, List.sum_append] at heff1
    simp only [VPath.effect_eq_sum, hcrEdges, List.map_append, List.sum_append]
    linarith
  · intro e
    rw [hcrEdges, List.mem_append, or_comm, ← List.mem_append, ← hSplit]

/-- Merge a nonempty list of cycles in a strongly connected VASS whose edges cover all transitions
into a single cycle with the exact sum of lengths and effects (used in `thm:nonterm`). -/
theorem merge_edge_covering_multicycle [DecidableEq Q] {A : VASS d Q} (hSC : A.StronglyConnected)
    (M : MultiCycle A) (hcov : ∀ t : A.transitions, 1 ≤ multiCycleCountTrans M t) :
    ∃ C : VPath A, C.IsCycle ∧
      C.length = multiCycleLength M ∧
      C.effect = multiCycleEffect M := by
  suffices h : ∀ (cs : List (VPath A)), cs ≠ [] →
      (∀ c ∈ cs, c.IsCycle) →
      (∀ t ∈ A.transitions, ∃ c ∈ cs, t ∈ c.edges) →
      ∃ C : VPath A, C.IsCycle ∧
        C.length = (cs.map VPath.length).sum ∧
        (∀ i, C.effect i = (cs.map fun c => c.effect i).sum) by
    have hMne : M ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := A.transitions_nonempty
      have := hcov ⟨t, ht⟩
      simp [h0] at this
    obtain ⟨l, hl⟩ := Quotient.exists_rep M
    have hlne : l ≠ [] := by
      intro hnil
      apply hMne
      rw [← hl, hnil]
      rfl
    obtain ⟨C, hCcyc, hClen, hCeff⟩ := h (l.map Subtype.val)
      (fun hnil => hlne (List.map_eq_nil_iff.mp hnil))
      (by intro c hc; rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact x.2.1)
      (by
        intro t ht
        have h1 := hcov ⟨t, ht⟩
        rw [← hl] at h1
        change 1 ≤ (l.map fun c : SimpleCycle A => c.1.countTrans ⟨t, ht⟩).sum at h1
        have hex : ∃ c ∈ l, 0 < c.1.countTrans ⟨t, ht⟩ := by
          by_contra hall
          push Not at hall
          have h0 : (l.map fun c : SimpleCycle A => c.1.countTrans ⟨t, ht⟩).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
            exact Nat.eq_zero_of_le_zero (hall c hc)
          omega
        rcases hex with ⟨c, hc, hpos⟩
        exact ⟨c.1, List.mem_map.mpr ⟨c, hc, rfl⟩, List.count_pos_iff.mp hpos⟩)
    refine ⟨C, hCcyc, ?_, funext fun i => ?_⟩
    · rw [hClen, ← hl]
      change ((l.map Subtype.val).map VPath.length).sum =
        (l.map fun c : SimpleCycle A => c.1.length).sum
      rw [List.map_map]; rfl
    · rw [hCeff i, ← hl]
      change ((l.map Subtype.val).map fun c => c.effect i).sum =
        (l.map fun c : SimpleCycle A => c.1.effect i).sum
      rw [List.map_map]; rfl
  intro cs
  suffices hind : ∀ n (cs : List (VPath A)), cs.length ≤ n → cs ≠ [] →
      (∀ c ∈ cs, c.IsCycle) →
      (∀ t ∈ A.transitions, ∃ c ∈ cs, t ∈ c.edges) →
      ∃ C : VPath A, C.IsCycle ∧
        C.length = (cs.map VPath.length).sum ∧
        (∀ i, C.effect i = (cs.map fun c => c.effect i).sum) from
    hind cs.length cs le_rfl
  intro n
  induction n with
  | zero =>
    intro cs hlen hne
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne
  | succ n ih =>
    intro cs hlen hne hcycs hcov
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      cases rest with
      | nil =>
        exact ⟨c, hcycs c List.mem_cons_self, by simp, fun i => by simp⟩
      | cons c₂ rest₂ =>
        have hexShare : ∃ c' ∈ (c₂ :: rest₂),
            ∃ q, q ∈ c.visitedStates ∧ q ∈ c'.visitedStates := by
          by_cases hall : ∀ s ∈ A.states, s ∈ c.visitedStates
          · exact ⟨c₂, List.mem_cons_self, c₂.start, hall c₂.start c₂.start_mem, List.mem_cons_self⟩
          · push Not at hall
            obtain ⟨sOut, hsOutA, hsOutNot⟩ := hall
            obtain ⟨π, hπs, hπe, hπl⟩ := hSC c.start c.start_mem sOut hsOutA
            have hexEdge : ∃ e ∈ π.edges, e.src ∈ c.visitedStates ∧ e.dst ∉ c.visitedStates := by
              have hstartIn : π.start ∈ c.visitedStates := hπs ▸ List.mem_cons_self
              have hendOut : π.endState ∉ c.visitedStates := hπe ▸ hsOutNot
              rcases π with ⟨q, hq, l, hl, hc⟩
              rw [VPath.endState_eq_chainEnd] at hendOut
              clear hπs hπe hπl
              induction l generalizing q with
              | nil => exact absurd hstartIn hendOut
              | cons e es ihL =>
                by_cases hdstIn : e.dst ∈ c.visitedStates
                · obtain ⟨e', he', hs', hd'⟩ := ihL e.dst (A.dst_mem e (hl e List.mem_cons_self))
                    (fun t ht => hl t (List.mem_cons_of_mem e ht)) hc.2 hdstIn hendOut
                  exact ⟨e', List.mem_cons_of_mem e he', hs', hd'⟩
                · exact ⟨e, List.mem_cons_self, hc.1 ▸ hstartIn, hdstIn⟩
            obtain ⟨e, heπ, hsrcIn, hdstOut⟩ := hexEdge
            obtain ⟨c', hc'mem, hec'⟩ := hcov e (π.edges_mem e heπ)
            have hc'ne : c' ≠ c := by
              intro heq
              subst heq
              exact hdstOut (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, hec', rfl⟩))
            have hc'rest : c' ∈ (c₂ :: rest₂) := by
              rcases List.mem_cons.mp hc'mem with rfl | hmem
              · exact absurd rfl hc'ne
              · exact hmem
            have hsrcInC' : e.src ∈ c'.visitedStates := by
              have hsrcMap : e.src ∈ c'.edges.map Transition.src :=
                List.mem_map.mpr ⟨e, hec', rfl⟩
              rw [c'.map_src_eq_visitedStates_dropLast] at hsrcMap
              exact (List.dropLast_sublist _).subset hsrcMap
            exact ⟨c', hc'rest, e.src, hsrcIn, hsrcInC'⟩
        obtain ⟨c', hc'mem, q, hqc, hqc'⟩ := hexShare
        obtain ⟨c'rot, hrotS, hrotCyc, hrotLen, hrotEff, hrotEdges⟩ :=
          rotate_cycle (hcycs c' (List.mem_cons_of_mem c hc'mem)) hqc'
        obtain ⟨cMerged, hMs, hMe, hMlen, hMeff, _, _, hMcnt⟩ :=
          splice_cycle_into_path c c'rot hrotCyc (hrotS.symm ▸ hqc)
        have hMcyc : cMerged.IsCycle := by
          have hcCyc := hcycs c List.mem_cons_self
          exact ⟨by have := hcCyc.1; omega, hMe.trans (hcCyc.2.trans hMs.symm)⟩
        obtain ⟨l₁, l₂, hlSplit⟩ := List.append_of_mem hc'mem
        let cs' : List (VPath A) := cMerged :: (l₁ ++ l₂)
        have hcs'Len : cs'.length ≤ n := by
          have hlenEq := congrArg List.length hlSplit
          simp only [List.length_cons, List.length_append] at hlen hlenEq
          simp only [cs', List.length_cons, List.length_append]
          omega
        have hcs'Cycs : ∀ x ∈ cs', x.IsCycle := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hMcyc
          · apply hcycs x
            right
            rw [hlSplit]
            rcases List.mem_append.mp hx' with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hcs'Cov : ∀ t ∈ A.transitions, ∃ x ∈ cs', t ∈ x.edges := by
          intro t ht
          obtain ⟨x, hxmem, htx⟩ := hcov t ht
          rcases List.mem_cons.mp hxmem with hxEq | hxrest
          · refine ⟨cMerged, List.mem_cons_self, ?_⟩
            have htc : t ∈ c.edges := hxEq ▸ htx
            have hc1 : 0 < c.countTrans ⟨t, ht⟩ := List.count_pos_iff.mpr htc
            have hcM : 0 < cMerged.countTrans ⟨t, ht⟩ := by have := hMcnt ⟨t, ht⟩; omega
            exact List.count_pos_iff.mp hcM
          · rw [hlSplit, List.mem_append, List.mem_cons] at hxrest
            rcases hxrest with h1 | hxEq | h2
            · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ h1), htx⟩
            · refine ⟨cMerged, List.mem_cons_self, ?_⟩
              have htrot : t ∈ c'rot.edges := (hrotEdges t).mpr (hxEq ▸ htx)
              have hc1 : 0 < c'rot.countTrans ⟨t, ht⟩ := List.count_pos_iff.mpr htrot
              have hcM : 0 < cMerged.countTrans ⟨t, ht⟩ := by have := hMcnt ⟨t, ht⟩; omega
              exact List.count_pos_iff.mp hcM
            · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ h2), htx⟩
        obtain ⟨C, hCcyc, hClen, hCeff⟩ := ih cs' hcs'Len (by simp [cs']) hcs'Cycs hcs'Cov
        refine ⟨C, hCcyc, ?_, fun i => ?_⟩
        · have hSumRest := congrArg (fun l => (l.map VPath.length).sum) hlSplit
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hSumRest
          rw [hClen]
          simp only [cs', List.map_cons, List.sum_cons, List.map_append, List.sum_append,
            hMlen, hrotLen]
          omega
        · have hSumRest := congrArg (fun l => (l.map fun x : VPath A => x.effect i).sum) hlSplit
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hSumRest
          rw [hCeff i]
          simp only [cs', List.map_cons, List.sum_cons, List.map_append, List.sum_append,
            hMeff, hrotEff, Pi.add_apply]
          linarith

end Papers.arxiv_1804_10985
