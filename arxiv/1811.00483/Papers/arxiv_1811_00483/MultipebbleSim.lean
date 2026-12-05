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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Multipebble Simulations and Width (Section 5 and Remark `rem:notdup`)

This module formalizes Section 5 (`sec:sim`, `sec:simul`) and the non-duplicating pebble
counterparts of Remark `rem:notdup` in Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`).

## Main definitions

* `FinAutomaton.IsTrace`, `FinAutomaton.lastState`: valid Spoiler transition traces in `A`.
* `KSimStrategy`, `KSim`: the `k`-pebble simulation relation $\mathcal{A} \sqsubseteq_k \mathcal{B}$
  (Etessami 2002; Section 5.1).
* `ksimInit`, `ksimStep`, `ksimLosing`: safety-game fixed-point solver on
  $Q_{\mathcal{A}} \times Q_{\mathcal{B}}^{\le k}$ (`thm:multiexp`).
* `trivNFA`: the 1-state trivial universal automaton $\mathcal{A}_{\mathrm{triv}}$ (`cor:univ`).
* `FinAutomaton.WidthNoDupLe`, `KSimNoDup`: non-duplicating pebble width and simulation
  (`rem:notdup`).

## Main results

* `ksim_mono`, `ksim_language_le`, `ksim_card_iff_language_le`: monotonicity chain
  $\mathcal{A} \sqsubseteq_1 \mathcal{B} \Rightarrow \dots \Rightarrow
  \mathcal{A} \sqsubseteq_{|\mathcal{B}|} \mathcal{B} \Leftrightarrow L(\mathcal{A}) \subseteq
  L(\mathcal{B})$ (Section 5.1).
* `ksim_iff_not_mem_ksimLosing`: exact decidability and $n^{O(k)}$ arena/iteration bound
  (`thm:multiexp`).
* `ksim_iff_language_le_of_width_le` (`lem:iNCAidth`): for $k = \mathrm{width}(\mathcal{B})$,
  $L(\mathcal{A}) \subseteq L(\mathcal{B}) \iff \mathcal{A} \sqsubseteq_k \mathcal{B}$.
* `width_le_iff_det_ksim` (`lem:wsim`): for deterministic $\mathcal{A}_{\mathrm{det}}$ with
  $L(\mathcal{A}_{\mathrm{det}}) = L(\mathcal{A})$ and $k \ge 1$,
  $\mathrm{width}(\mathcal{A}) \le k \iff \mathcal{A}_{\mathrm{det}} \sqsubseteq_k \mathcal{A}$.
* `univ_width_le_iff_triv_ksim` (`cor:univ`): for universal $\mathcal{A}$ and $k \ge 1$,
  $\mathrm{width}(\mathcal{A}) \le k \iff \mathcal{A}_{\mathrm{triv}} \sqsubseteq_k \mathcal{A}$.
* `ksimNoDup_iff_language_le_of_widthNoDupLe`, `widthNoDupLe_iff_det_ksimNoDup`,
  `univ_widthNoDupLe_iff_triv_ksimNoDup`: Section 5.2 results transferred to non-duplicating
  pebbles (`rem:notdup`).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset

universe u v w

/-! ### Transition Traces of Spoiler in `A` -/

namespace FinAutomaton

variable {Q : Type u} {α : Type v}

/-- The current state of `A` at the end of a transition trace `tr : List (α × Q)`. -/
def lastState (A : FinAutomaton Q α) (tr : List (α × Q)) : Q :=
  (tr.getLast?.map Prod.snd).getD A.start

@[simp]
theorem lastState_nil (A : FinAutomaton Q α) : A.lastState [] = A.start := by
  rfl

@[simp]
theorem lastState_append_singleton (A : FinAutomaton Q α) (tr : List (α × Q)) (a : α) (q : Q) :
    A.lastState (tr ++ [(a, q)]) = q := by
  simp [lastState]

/-- Predicate characterizing valid finite transition traces of `A` starting from `A.start`. -/
inductive IsTrace (A : FinAutomaton Q α) : List (α × Q) → Prop where
  | nil : A.IsTrace []
  | snoc {tr : List (α × Q)} {a : α} {q : Q} :
      A.IsTrace tr → q ∈ A.step (A.lastState tr) a → A.IsTrace (tr ++ [(a, q)])

/-- If `tr` is a valid trace of `A`, then `A.lastState tr ∈ A.evalFrom {A.start} (tr.map Prod.fst)`.
-/
theorem IsTrace.lastState_mem_evalFrom {A : FinAutomaton Q α} {tr : List (α × Q)}
    (htr : A.IsTrace tr) :
    A.lastState tr ∈ A.evalFrom {A.start} (tr.map Prod.fst) := by
  induction htr with
  | nil => simp [PointedNA.evalFrom_nil]
  | snoc _ hstep ih =>
    rw [List.map_append, List.map_singleton, lastState_append_singleton,
      PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
    exact PointedNA.mem_stepSet.mpr ⟨_, ih, hstep⟩

/-- Every state `q ∈ A.evalFrom {A.start} u` is the last state of some valid trace reading `u`. -/
theorem exists_isTrace_of_mem_evalFrom {A : FinAutomaton Q α} {u : List α} {q : Q}
    (hq : q ∈ A.evalFrom {A.start} u) :
    ∃ tr : List (α × Q), A.IsTrace tr ∧ tr.map Prod.fst = u ∧ A.lastState tr = q := by
  induction u using List.reverseRecOn generalizing q with
  | nil =>
    have hEq : q = A.start := by simpa [PointedNA.evalFrom_nil] using hq
    exact ⟨[], .nil, rfl, hEq.symm⟩
  | append_singleton u a ih =>
    rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton] at hq
    obtain ⟨p, hp, hpq⟩ := PointedNA.mem_stepSet.mp hq
    obtain ⟨tr, htr, hmap, hlast⟩ := ih hp
    refine ⟨tr ++ [(a, q)], .snoc htr (hlast.symm ▸ hpq), ?_, lastState_append_singleton A tr a q⟩
    simp [hmap]

/-- Splitting a non-empty trace `tr ++ [(a, q)]` yields a valid prefix trace and valid last step. -/
theorem isTrace_append_singleton_iff {A : FinAutomaton Q α} {tr : List (α × Q)} {a : α} {q : Q} :
    A.IsTrace (tr ++ [(a, q)]) ↔ A.IsTrace tr ∧ q ∈ A.step (A.lastState tr) a := by
  constructor
  · intro h
    generalize hL : tr ++ [(a, q)] = L at h
    cases h with
    | nil => simp at hL
    | @snoc tr' a' q' htr hstep =>
      have hsplit := List.append_inj_right' hL rfl
      have hpref := List.append_inj_left' hL rfl
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hsplit
      rcases hsplit with ⟨rfl, rfl⟩
      subst hpref
      exact ⟨htr, hstep⟩
  · rintro ⟨htr, hstep⟩
    exact .snoc htr hstep

/-- In a deterministic automaton, a valid trace is uniquely determined by its word
`tr.map Prod.fst`. -/
theorem IsTrace.eq_of_isDeterministic {A : FinAutomaton Q α}
    (hdet : A.toPointedNA.IsDeterministic) {tr₁ tr₂ : List (α × Q)}
    (h₁ : A.IsTrace tr₁) (h₂ : A.IsTrace tr₂) (hmap : tr₁.map Prod.fst = tr₂.map Prod.fst) :
    tr₁ = tr₂ := by
  have hdet' := PointedNA.isDeterministic_iff.mp hdet
  induction h₁ generalizing tr₂ with
  | nil =>
    cases tr₂ with
    | nil => rfl
    | cons _ _ => simp at hmap
  | @snoc tr₁ a q₁ htr₁ hstep₁ ih =>
    cases h₂ with
    | nil => simp at hmap
    | @snoc tr₂ b q₂ htr₂ hstep₂ =>
      simp only [List.map_append, List.map_singleton] at hmap
      have hab : a = b := by
        have := List.append_inj_right' hmap rfl
        simpa using this
      have hpref : tr₁.map Prod.fst = tr₂.map Prod.fst := List.append_inj_left' hmap rfl
      have htrEq : tr₁ = tr₂ := ih htr₂ hpref
      subst hab
      subst htrEq
      have hqEq : q₁ = q₂ := hdet' _ _ hstep₁ hstep₂
      subst hqEq
      rfl

end FinAutomaton

/-! ### Multipebble Simulation $\mathcal{A} \sqsubseteq_k \mathcal{B}$ (Section 5.1) -/

/-- A winning Duplicator strategy in the `k`-simulation game
$\mathcal{G}_k(\mathcal{A}, \mathcal{B})$ (`arXiv:1811.00483`, Section 5.1; Etessami 2002). -/
def KSimStrategy {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ)
    (σ : List (α × Q₁) → Finset Q₂) : Prop :=
  σ [] = {B.start} ∧
    (∀ tr, (σ tr).card ≤ k) ∧
    (∀ tr a p', A.IsTrace tr → p' ∈ A.step (A.lastState tr) a →
      ∀ q ∈ σ (tr ++ [(a, p')]), ∃ r ∈ σ tr, q ∈ B.step r a) ∧
    (∀ tr, A.IsTrace tr → A.lastState tr ∈ A.accept → ∃ q ∈ σ tr, q ∈ B.accept)

/-- Characterization of `KSimStrategy`. -/
theorem kSimStrategy_iff {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k : ℕ}
    {σ : List (α × Q₁) → Finset Q₂} :
    KSimStrategy A B k σ ↔
      σ [] = {B.start} ∧
        (∀ tr, (σ tr).card ≤ k) ∧
        (∀ tr a p', A.IsTrace tr → p' ∈ A.step (A.lastState tr) a →
          ∀ q ∈ σ (tr ++ [(a, p')]), ∃ r ∈ σ tr, q ∈ B.step r a) ∧
        (∀ tr, A.IsTrace tr → A.lastState tr ∈ A.accept → ∃ q ∈ σ tr, q ∈ B.accept) :=
  Iff.rfl

/-- The `k`-simulation relation $\mathcal{A} \sqsubseteq_k \mathcal{B}$ (`arXiv:1811.00483`,
Section 5.1 Definition): Duplicator wins $\mathcal{G}_k(\mathcal{A}, \mathcal{B})$. -/
def KSim {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ) : Prop :=
  ∃ σ, KSimStrategy A B k σ

/-- Characterization of `KSim`. -/
theorem kSim_iff {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k : ℕ} :
    KSim A B k ↔ ∃ σ, KSimStrategy A B k σ :=
  Iff.rfl

/-- `KSim` is monotone in the pebble count `k` (Section 5.1 chain, L704). -/
theorem KSim.mono {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k₁ k₂ : ℕ}
    (h : KSim A B k₁) (hk : k₁ ≤ k₂) : KSim A B k₂ := by
  obtain ⟨σ, h0, hcard, hstep, hacc⟩ := h
  exact ⟨σ, h0, fun tr => (hcard tr).trans hk, hstep, hacc⟩

/-- For any `k`, $\mathcal{A} \sqsubseteq_k \mathcal{B}$ implies
$L(\mathcal{A}) \subseteq L(\mathcal{B})$ (Section 5.1, L704 & L726). -/
theorem KSim.language_le {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k : ℕ}
    (h : KSim A B k) : A.language ≤ B.language := by
  obtain ⟨σ, h0, _, hstep, hacc⟩ := h
  have hsub : ∀ tr : List (α × Q₁), A.IsTrace tr →
      (σ tr : Set Q₂) ⊆ B.evalFrom {B.start} (tr.map Prod.fst) := by
    intro tr htr
    induction htr with
    | nil =>
      rw [h0]
      simp [PointedNA.evalFrom_nil]
    | @snoc tr a p' htr hp' ih =>
      intro q hq
      obtain ⟨r, hr, hrq⟩ := hstep tr a p' htr hp' q hq
      rw [List.map_append, List.map_singleton, PointedNA.evalFrom_append,
        PointedNA.evalFrom_singleton]
      exact PointedNA.mem_stepSet.mpr ⟨r, ih hr, hrq⟩
  intro w hw
  obtain ⟨f, hfA, hfmem⟩ := FinAutomaton.mem_language_iff.mp hw
  obtain ⟨tr, htr, hmap, hlast⟩ := FinAutomaton.exists_isTrace_of_mem_evalFrom hfmem
  obtain ⟨q, hqσ, hqB⟩ := hacc tr htr (hlast.symm ▸ hfA)
  exact FinAutomaton.mem_language_iff.mpr ⟨q, hqB, hmap ▸ hsub tr htr hqσ⟩

/-- **Section 5.1 (L704)**: with `k = |Q_B|` pebbles, `k`-simulation coincides with language
inclusion: $\mathcal{A} \sqsubseteq_{|\mathcal{B}|} \mathcal{B} \iff L(\mathcal{A}) \subseteq
L(\mathcal{B})$. -/
theorem kSim_card_iff_language_le {Q₁ : Type u} {Q₂ : Type w} {α : Type v} [Fintype Q₂]
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) :
    KSim A B (Fintype.card Q₂) ↔ A.language ≤ B.language := by
  classical
  refine ⟨KSim.language_le, fun hle => ?_⟩
  let σ (tr : List (α × Q₁)) : Finset Q₂ :=
    Finset.univ.filter fun q => q ∈ B.evalFrom {B.start} (tr.map Prod.fst)
  refine ⟨σ, ?_, fun tr => Finset.card_le_univ (σ tr), ?_, ?_⟩
  · ext q
    simp [σ, PointedNA.evalFrom_nil]
  · intro tr a p' _ _ q hq
    simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, List.map_append,
      List.map_singleton, PointedNA.evalFrom_append, PointedNA.evalFrom_singleton] at hq
    obtain ⟨r, hr, hrq⟩ := PointedNA.mem_stepSet.mp hq
    exact ⟨r, by simp [σ, hr], hrq⟩
  · intro tr htr hlast
    have hw : tr.map Prod.fst ∈ A.language :=
      FinAutomaton.mem_language_iff.mpr ⟨A.lastState tr, hlast, htr.lastState_mem_evalFrom⟩
    obtain ⟨q, hqB, hqmem⟩ := FinAutomaton.mem_language_iff.mp (hle hw)
    exact ⟨q, by simp [σ, hqmem], hqB⟩

/-! ### Safety-Game Solver for $\mathcal{G}_k(\mathcal{A}, \mathcal{B})$ (`thm:multiexp`) -/

/-- Initial Spoiler-winning positions of $\mathcal{G}_k(\mathcal{A}, \mathcal{B})$: pairs `(p, X)`
with `p ∈ F_A` and `X ∩ F_B = ∅`. -/
noncomputable def ksimInit {Q₁ : Type u} {Q₂ : Type w} {α : Type v} [Fintype Q₁] [Fintype Q₂]
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ) :
    Finset (Q₁ × BoundedSubsets Q₂ k) := by
  classical
  exact Finset.univ.filter fun pX => pX.1 ∈ A.accept ∧ ∀ q ∈ pX.2.1, q ∉ B.accept

/-- One backward-attractor step for Spoiler in $\mathcal{G}_k(\mathcal{A}, \mathcal{B})$. -/
noncomputable def ksimStep {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    [Fintype Q₁] [Fintype Q₂] [Fintype α]
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ)
    (L : Finset (Q₁ × BoundedSubsets Q₂ k)) : Finset (Q₁ × BoundedSubsets Q₂ k) := by
  classical
  exact L ∪ Finset.univ.filter fun pX =>
    ∃ a : α, ∃ p' ∈ A.step pX.1 a,
      ∀ Y : BoundedSubsets Q₂ k,
        (∀ q ∈ Y.1, ∃ r ∈ pX.2.1, q ∈ B.step r a) → (p', Y) ∈ L

/-- Fixed point of `ksimStep` reached in `|Q_A| · |Q_B^{\le k}| = n^{O(k)}` iterations. -/
noncomputable def ksimLosing {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    [Fintype Q₁] [Fintype Q₂] [Fintype α]
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ) :
    Finset (Q₁ × BoundedSubsets Q₂ k) := by
  classical
  exact (ksimStep A B k)^[Fintype.card (Q₁ × BoundedSubsets Q₂ k)] (ksimInit A B k)

/-- **Theorem `thm:multiexp` (`arXiv:1811.00483`, Etessami 2002)**: for finite NFAs `A, B` and
`k ≥ 1`, `KSim A B k` holds iff the initial position `(A.start, {B.start})` lies outside the
`|Q_A| · |Q_B^{\le k}|`-iteration fixed point `ksimLosing A B k`. -/
theorem kSim_iff_not_mem_ksimLosing {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    [Fintype Q₁] [Fintype Q₂] [Fintype α]
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) {k : ℕ} (hk : 1 ≤ k) :
    KSim A B k ↔ (A.start, (⟨{B.start}, by simpa using hk⟩ : BoundedSubsets Q₂ k)) ∉
      ksimLosing A B k := by
  classical
  have hinf : ∀ L, L ⊆ ksimStep A B k L := fun L x hx => by simp [ksimStep, hx]
  have hfix : ksimStep A B k (ksimLosing A B k) = ksimLosing A B k :=
    FinAutomaton.iterate_fixed_point_of_inflationary (ksimStep A B k) hinf (ksimInit A B k)
  have hinit_sub : ksimInit A B k ⊆ ksimLosing A B k := by
    have : ∀ n, ksimInit A B k ⊆ (ksimStep A B k)^[n] (ksimInit A B k) := by
      intro n
      induction n with
      | zero => exact Finset.Subset.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hinf _)
    exact this _
  constructor
  · rintro ⟨σ, h0, hcard, hstep, hacc⟩
    have hnot : ∀ n : ℕ, ∀ tr : List (α × Q₁), A.IsTrace tr →
        (A.lastState tr, (⟨σ tr, hcard tr⟩ : BoundedSubsets Q₂ k)) ∉
          (ksimStep A B k)^[n] (ksimInit A B k) := by
      intro n
      induction n with
      | zero =>
        intro tr htr hmem
        simp only [Function.iterate_zero, id_eq, ksimInit, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        obtain ⟨q, hqσ, hqB⟩ := hacc tr htr hmem.1
        exact hmem.2 q hqσ hqB
      | succ n ih =>
        intro tr htr hmem
        rw [Function.iterate_succ_apply'] at hmem
        simp only [ksimStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with hprev | ⟨a, p', hp', hfor⟩
        · exact ih tr htr hprev
        · have htr' : A.IsTrace (tr ++ [(a, p')]) := .snoc htr hp'
          have hYmem : (p', (⟨σ (tr ++ [(a, p')]), hcard _⟩ : BoundedSubsets Q₂ k)) ∈
              (ksimStep A B k)^[n] (ksimInit A B k) :=
            hfor ⟨σ (tr ++ [(a, p')]), hcard _⟩ (hstep tr a p' htr hp')
          have hlast' : A.lastState (tr ++ [(a, p')]) = p' :=
            FinAutomaton.lastState_append_singleton A tr a p'
          exact ih (tr ++ [(a, p')]) htr' (hlast'.symm ▸ hYmem)
    intro hmem
    have hbad := hnot (Fintype.card (Q₁ × BoundedSubsets Q₂ k)) [] .nil
    have hEq : (⟨σ [], hcard []⟩ : BoundedSubsets Q₂ k) = ⟨{B.start}, by simpa using hk⟩ :=
      Subtype.ext h0
    rw [hEq] at hbad
    exact hbad hmem
  · intro hsafe
    have hsafeStep : ∀ (p : Q₁) (X : BoundedSubsets Q₂ k), (p, X) ∉ ksimLosing A B k →
        ∀ a : α, ∀ p' ∈ A.step p a,
          ∃ Y : BoundedSubsets Q₂ k,
            (∀ q ∈ Y.1, ∃ r ∈ X.1, q ∈ B.step r a) ∧ (p', Y) ∉ ksimLosing A B k := by
      intro p X hnotL a p' hp'
      by_contra hno
      push Not at hno
      have hmem : (p, X) ∈ ksimStep A B k (ksimLosing A B k) := by
        simp only [ksimStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨a, p', hp', hno⟩
      rw [hfix] at hmem
      exact hnotL hmem
    let initPos : Q₁ × BoundedSubsets Q₂ k := (A.start, ⟨{B.start}, by simpa using hk⟩)
    let foldPos : (Q₁ × BoundedSubsets Q₂ k) → (α × Q₁) → (Q₁ × BoundedSubsets Q₂ k) :=
      fun ⟨p, X⟩ ⟨a, p'⟩ =>
        if h : ∃ Y : BoundedSubsets Q₂ k,
            (∀ q ∈ Y.1, ∃ r ∈ X.1, q ∈ B.step r a) ∧ (p', Y) ∉ ksimLosing A B k then
          (p', h.choose)
        else (p', ⟨∅, Nat.zero_le k⟩)
    let runPos (tr : List (α × Q₁)) : Q₁ × BoundedSubsets Q₂ k := tr.foldl foldPos initPos
    have hrun_inv : ∀ tr : List (α × Q₁), A.IsTrace tr →
        (runPos tr).1 = A.lastState tr ∧ runPos tr ∉ ksimLosing A B k := by
      intro tr htr
      induction htr with
      | nil => exact ⟨rfl, hsafe⟩
      | @snoc tr a p' htr hp' ih =>
        have hfold : runPos (tr ++ [(a, p')]) = foldPos (runPos tr) (a, p') := by
          simp only [runPos, List.foldl_concat]
        rw [hfold, FinAutomaton.lastState_append_singleton]
        have hex := hsafeStep (runPos tr).1 (runPos tr).2 ih.2 a p' (ih.1.symm ▸ hp')
        dsimp only [foldPos]
        simp only [hex, ↓reduceDIte]
        exact ⟨trivial, hex.choose_spec.2⟩
    refine ⟨fun tr => (runPos tr).2.1, rfl, fun tr => (runPos tr).2.2, ?_, ?_⟩
    · intro tr a p' htr hp' q hq
      have hfold : runPos (tr ++ [(a, p')]) = foldPos (runPos tr) (a, p') := by
        simp only [runPos, List.foldl_concat]
      dsimp only at hq
      rw [hfold] at hq
      have hinv := hrun_inv tr htr
      have hex := hsafeStep (runPos tr).1 (runPos tr).2 hinv.2 a p' (hinv.1.symm ▸ hp')
      dsimp only [foldPos] at hq
      simp only [hex, ↓reduceDIte] at hq
      exact hex.choose_spec.1 q hq
    · intro tr htr haccA
      have hinv := hrun_inv tr htr
      by_contra hno
      push Not at hno
      have hmem : runPos tr ∈ ksimInit A B k := by
        simp only [ksimInit, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hinv.1.symm ▸ haccA, hno⟩
      exact hinv.2 (hinit_sub hmem)

/-! ### Width versus `k`-Simulation (Section 5.2) -/

/-- **Lemma `lem:iNCAidth` (`arXiv:1811.00483`, Section 5.2)**: if `width(B) ≤ k` (in particular
for `k = width(B)`), then $L(\mathcal{A}) \subseteq L(\mathcal{B}) \iff
\mathcal{A} \sqsubseteq_k \mathcal{B}$. -/
theorem kSim_iff_language_le_of_width_le {Q₁ : Type u} {Q₂ : Type w} {α : Type v} [Fintype Q₂]
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) {k : ℕ} (hk : B.width ≤ k) :
    A.language ≤ B.language ↔ KSim A B k := by
  refine ⟨fun hle => ?_, KSim.language_le⟩
  obtain ⟨σ, hwinσ⟩ := FinAutomaton.widthLe_iff.mp (FinAutomaton.width_le_iff.mp hk)
  obtain ⟨hstrat, hwin⟩ := FinAutomaton.isWidthWinning_iff.mp hwinσ
  obtain ⟨h0, hcard, hstep⟩ := PointedNA.widthStrategy_iff.mp hstrat
  refine ⟨fun tr => σ (tr.map Prod.fst), h0, fun tr => hcard _, ?_, ?_⟩
  · intro tr a p' _ _ q hq
    simp only [List.map_append, List.map_singleton] at hq
    exact hstep (tr.map Prod.fst) a q hq
  · intro tr htr hlast
    have hw : tr.map Prod.fst ∈ A.language :=
      FinAutomaton.mem_language_iff.mpr ⟨A.lastState tr, hlast, htr.lastState_mem_evalFrom⟩
    exact hwin (tr.map Prod.fst) (hle hw)

/-- **Lemma `lem:wsim` (`arXiv:1811.00483`, Section 5.2)**: if `D` is deterministic with
`D.language = A.language`, then for every `k ≥ 1`, `A.WidthLe k ↔ KSim D A k`. -/
theorem widthLe_iff_det_kSim {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₂ α) (D : FinAutomaton Q₁ α)
    (hdet : D.toPointedNA.IsDeterministic) (hlang : D.language = A.language) (k : ℕ) :
    A.WidthLe k ↔ KSim D A k := by
  classical
  constructor
  · intro hW
    obtain ⟨σ, hwinσ⟩ := FinAutomaton.widthLe_iff.mp hW
    obtain ⟨hstrat, hwin⟩ := FinAutomaton.isWidthWinning_iff.mp hwinσ
    obtain ⟨h0, hcard, hstep⟩ := PointedNA.widthStrategy_iff.mp hstrat
    refine ⟨fun tr => σ (tr.map Prod.fst), h0, fun tr => hcard _, ?_, ?_⟩
    · intro tr a p' _ _ q hq
      simp only [List.map_append, List.map_singleton] at hq
      exact hstep (tr.map Prod.fst) a q hq
    · intro tr htr hlast
      have hw : tr.map Prod.fst ∈ A.language := by
        rw [← hlang]
        exact FinAutomaton.mem_language_iff.mpr ⟨D.lastState tr, hlast, htr.lastState_mem_evalFrom⟩
      exact hwin (tr.map Prod.fst) hw
  · rintro ⟨τ, h0, hcard, hstep, hacc⟩
    let hasTr (u : List α) : Prop := ∃ tr : List (α × Q₁), D.IsTrace tr ∧ tr.map Prod.fst = u
    let σ (u : List α) : Finset Q₂ :=
      if h : hasTr u then τ h.choose else ∅
    have hσ_eq : ∀ tr : List (α × Q₁), D.IsTrace tr → σ (tr.map Prod.fst) = τ tr := by
      intro tr htr
      have hex : hasTr (tr.map Prod.fst) := ⟨tr, htr, rfl⟩
      simp only [σ, hex, ↓reduceDIte]
      have hEq : hex.choose = tr :=
        FinAutomaton.IsTrace.eq_of_isDeterministic hdet hex.choose_spec.1 htr hex.choose_spec.2
      rw [hEq]
    refine FinAutomaton.widthLe_iff.mpr ⟨σ, FinAutomaton.isWidthWinning_iff.mpr
      ⟨PointedNA.widthStrategy_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · have := hσ_eq [] .nil
      simpa [h0] using this
    · intro u
      dsimp only [σ]
      split_ifs
      · exact hcard _
      · exact Nat.zero_le k
    · intro u a q hq
      dsimp only [σ] at hq
      split_ifs at hq with hex
      · have hspec := hex.choose_spec
        generalize hex.choose = tr' at hq hspec
        obtain ⟨htr', hmap'⟩ := hspec
        cases htr' with
        | nil => simp at hmap'
        | @snoc tr b p' htr hp' =>
          simp only [List.map_append, List.map_singleton] at hmap'
          have hab : b = a := by
            have := List.append_inj_right' hmap' rfl
            simpa using this
          have hmap : tr.map Prod.fst = u := List.append_inj_left' hmap' rfl
          subst hab
          rw [← hmap, hσ_eq tr htr]
          exact hstep tr b p' htr hp' q hq
      · exact (Finset.notMem_empty q hq).elim
    · intro u hu
      rw [← hlang] at hu
      obtain ⟨f, hfD, hfmem⟩ := FinAutomaton.mem_language_iff.mp hu
      obtain ⟨tr, htr, hmap, hlast⟩ := FinAutomaton.exists_isTrace_of_mem_evalFrom hfmem
      rw [← hmap, hσ_eq tr htr]
      exact hacc tr htr (hlast.symm ▸ hfD)

/-- Finite-state form of Lemma `lem:wsim`: `A.width ≤ k ↔ KSim D A k`. -/
theorem width_le_iff_det_kSim {Q₁ : Type u} {Q₂ : Type w} {α : Type v} [Fintype Q₂]
    (A : FinAutomaton Q₂ α) (D : FinAutomaton Q₁ α)
    (hdet : D.toPointedNA.IsDeterministic) (hlang : D.language = A.language) (k : ℕ) :
    A.width ≤ k ↔ KSim D A k :=
  FinAutomaton.width_le_iff.trans (widthLe_iff_det_kSim A D hdet hlang k)

/-- The trivial 1-state universal automaton $\mathcal{A}_{\mathrm{triv}}$ (`arXiv:1811.00483`,
Corollary `cor:univ`, L748). -/
def trivNFA (α : Type v) : FinAutomaton Unit α where
  start := ()
  step _ _ := {()}
  accept := Set.univ

/-- `trivNFA α` is deterministic and universal. -/
theorem trivNFA_det_and_universal (α : Type v) :
    (trivNFA α).toPointedNA.IsDeterministic ∧ (trivNFA α).IsUniversal := by
  refine ⟨PointedNA.isDeterministic_iff.mpr fun _ _ => Set.subsingleton_singleton, ?_⟩
  rw [FinAutomaton.isUniversal_iff]
  have hreach : ∀ w : List α, () ∈ (trivNFA α).evalFrom {()} w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [PointedNA.evalFrom_nil]
    | append_singleton w a ih =>
      rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
      exact PointedNA.mem_stepSet.mpr ⟨(), ih, Set.mem_singleton ()⟩
  ext w
  rw [FinAutomaton.mem_language_iff]
  exact ⟨fun _ => trivial, fun _ => ⟨(), trivial, hreach w⟩⟩

/-- **Corollary `cor:univ` (`arXiv:1811.00483`, Section 5.2)**: for any universal NFA `A` and
`k : ℕ`, `A.width ≤ k ↔ KSim (trivNFA α) A k`. -/
theorem univ_width_le_iff_triv_kSim {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (huniv : A.IsUniversal) (k : ℕ) :
    A.width ≤ k ↔ KSim (trivNFA α) A k := by
  have ⟨hdet, htriv⟩ := trivNFA_det_and_universal α
  have hlang : (trivNFA α).language = A.language :=
    (FinAutomaton.isUniversal_iff.mp htriv).trans (FinAutomaton.isUniversal_iff.mp huniv).symm
  exact width_le_iff_det_kSim A (trivNFA α) hdet hlang k

/-! ### Non-Duplicating Pebble Width and Simulation (Remark `rem:notdup`) -/

/-- A non-duplicating `k`-pebble width strategy (`arXiv:1811.00483`, Remark `rem:notdup`):
`k` individual pebbles all start at `A.start`, and on each letter `a` each pebble `i : Fin k`
moves independently to at most one `a`-successor without duplicating. -/
def FinAutomaton.IsWidthNoDupWinning {Q : Type u} {α : Type v} (A : FinAutomaton Q α) (k : ℕ)
    (σ : List α → Fin k → Option Q) : Prop :=
  (∀ i : Fin k, σ [] i = some A.start) ∧
    (∀ u a (i : Fin k) q', σ (u ++ [a]) i = some q' → ∃ q, σ u i = some q ∧ q' ∈ A.step q a) ∧
    (∀ u ∈ A.language, ∃ i : Fin k, ∃ q ∈ A.accept, σ u i = some q)

/-- Player 0 wins the non-duplicating `k`-pebble width game on `A` (`rem:notdup`). -/
def FinAutomaton.WidthNoDupLe {Q : Type u} {α : Type v} (A : FinAutomaton Q α) (k : ℕ) : Prop :=
  ∃ σ, A.IsWidthNoDupWinning k σ

/-- Characterization of `FinAutomaton.WidthNoDupLe`. -/
theorem FinAutomaton.widthNoDupLe_iff {Q : Type u} {α : Type v} {A : FinAutomaton Q α} {k : ℕ} :
    A.WidthNoDupLe k ↔ ∃ σ, A.IsWidthNoDupWinning k σ :=
  Iff.rfl

/-- Characterization of `FinAutomaton.IsWidthNoDupWinning`. -/
theorem FinAutomaton.isWidthNoDupWinning_iff {Q : Type u} {α : Type v} {A : FinAutomaton Q α}
    {k : ℕ} {σ : List α → Fin k → Option Q} :
    A.IsWidthNoDupWinning k σ ↔
      (∀ i : Fin k, σ [] i = some A.start) ∧
      (∀ u a (i : Fin k) q', σ (u ++ [a]) i = some q' → ∃ q, σ u i = some q ∧ q' ∈ A.step q a) ∧
      (∀ u ∈ A.language, ∃ i : Fin k, ∃ q ∈ A.accept, σ u i = some q) :=
  Iff.rfl

/-- Non-duplicating width implies standard (duplicating) width (`k ≥ 1`). -/
theorem FinAutomaton.WidthNoDupLe.widthLe {Q : Type u} {α : Type v} {A : FinAutomaton Q α}
    {k : ℕ} (hk : 1 ≤ k) (h : A.WidthNoDupLe k) : A.WidthLe k := by
  classical
  obtain ⟨σ, h0, hstep, hwin⟩ := h
  let τ (u : List α) : Finset Q := (Finset.univ : Finset (Fin k)).biUnion fun i =>
    match σ u i with
    | none => ∅
    | some q => {q}
  have hmem : ∀ u q, q ∈ τ u ↔ ∃ i : Fin k, σ u i = some q := by
    intro u q
    simp only [τ, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      cases hσ : σ u i with
      | none => simp [hσ] at hi
      | some r =>
        simp only [hσ, Finset.mem_singleton] at hi
        exact ⟨i, hi ▸ hσ⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by simp [hi]⟩
  refine FinAutomaton.widthLe_iff.mpr ⟨τ, FinAutomaton.isWidthWinning_iff.mpr
    ⟨PointedNA.widthStrategy_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · ext q
    rw [hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      rw [h0 i] at hi
      exact (Option.some.inj hi).symm
    · rintro rfl
      exact ⟨⟨0, hk⟩, h0 ⟨0, hk⟩⟩
  · intro u
    have hle : (τ u).card ≤ ∑ _i : Fin k, 1 := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
      cases σ u i <;> simp
    simpa using hle
  · intro u a q' hq'
    obtain ⟨i, hi⟩ := (hmem (u ++ [a]) q').mp hq'
    obtain ⟨q, hqu, hqq'⟩ := hstep u a i q' hi
    exact ⟨q, (hmem u q).mpr ⟨i, hqu⟩, hqq'⟩
  · intro u hu
    obtain ⟨i, q, hqF, hqu⟩ := hwin u hu
    exact ⟨q, (hmem u q).mpr ⟨i, hqu⟩, hqF⟩

/-- Non-duplicating `k`-pebble simulation $\mathcal{A} \sqsubseteq^{\mathrm{nd}}_k \mathcal{B}$
(`arXiv:1811.00483`, Remark `rem:notdup`). -/
def KSimNoDupStrategy {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ)
    (σ : List (α × Q₁) → Fin k → Option Q₂) : Prop :=
  (∀ i : Fin k, σ [] i = some B.start) ∧
    (∀ tr a p', A.IsTrace tr → p' ∈ A.step (A.lastState tr) a →
      ∀ (i : Fin k) q', σ (tr ++ [(a, p')]) i = some q' → ∃ q, σ tr i = some q ∧ q' ∈ B.step q a) ∧
    (∀ tr, A.IsTrace tr → A.lastState tr ∈ A.accept → ∃ i : Fin k, ∃ q ∈ B.accept, σ tr i = some q)

/-- Characterization of `KSimNoDupStrategy`. -/
theorem kSimNoDupStrategy_iff {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k : ℕ}
    {σ : List (α × Q₁) → Fin k → Option Q₂} :
    KSimNoDupStrategy A B k σ ↔
      (∀ i : Fin k, σ [] i = some B.start) ∧
      (∀ tr a p', A.IsTrace tr → p' ∈ A.step (A.lastState tr) a →
        ∀ (i : Fin k) q', σ (tr ++ [(a, p')]) i = some q' →
          ∃ q, σ tr i = some q ∧ q' ∈ B.step q a) ∧
      (∀ tr, A.IsTrace tr → A.lastState tr ∈ A.accept →
        ∃ i : Fin k, ∃ q ∈ B.accept, σ tr i = some q) :=
  Iff.rfl

/-- Non-duplicating `k`-pebble simulation relation (`rem:notdup`). -/
def KSimNoDup {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) (k : ℕ) : Prop :=
  ∃ σ, KSimNoDupStrategy A B k σ

/-- Characterization of `KSimNoDup`. -/
theorem kSimNoDup_iff {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k : ℕ} :
    KSimNoDup A B k ↔ ∃ σ, KSimNoDupStrategy A B k σ :=
  Iff.rfl

/-- Non-duplicating `k`-pebble simulation implies language inclusion (`rem:notdup`). -/
theorem KSimNoDup.language_le {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    {A : FinAutomaton Q₁ α} {B : FinAutomaton Q₂ α} {k : ℕ}
    (h : KSimNoDup A B k) : A.language ≤ B.language := by
  obtain ⟨σ, h0, hstep, hacc⟩ := h
  have hmem : ∀ tr : List (α × Q₁), A.IsTrace tr → ∀ (i : Fin k) (q : Q₂),
      σ tr i = some q → q ∈ B.evalFrom {B.start} (tr.map Prod.fst) := by
    intro tr htr
    induction htr with
    | nil =>
      intro i q hq
      rw [h0 i] at hq
      cases hq
      simp [PointedNA.evalFrom_nil]
    | @snoc tr a p' htr hp' ih =>
      intro i q hq
      obtain ⟨r, hr, hrq⟩ := hstep tr a p' htr hp' i q hq
      rw [List.map_append, List.map_singleton, PointedNA.evalFrom_append,
        PointedNA.evalFrom_singleton]
      exact PointedNA.mem_stepSet.mpr ⟨r, ih i r hr, hrq⟩
  intro w hw
  obtain ⟨f, hfA, hfmem⟩ := FinAutomaton.mem_language_iff.mp hw
  obtain ⟨tr, htr, hmap, hlast⟩ := FinAutomaton.exists_isTrace_of_mem_evalFrom hfmem
  obtain ⟨i, q, hqB, hqi⟩ := hacc tr htr (hlast.symm ▸ hfA)
  exact FinAutomaton.mem_language_iff.mpr ⟨q, hqB, hmap ▸ hmem tr htr i q hqi⟩

/-- **Remark `rem:notdup` — Lemma `lem:iNCAidth` transfer**: if `B.WidthNoDupLe k`, then
`A.language ≤ B.language ↔ KSimNoDup A B k`. -/
theorem kSimNoDup_iff_language_le_of_widthNoDupLe {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₁ α) (B : FinAutomaton Q₂ α) {k : ℕ} (hW : B.WidthNoDupLe k) :
    A.language ≤ B.language ↔ KSimNoDup A B k := by
  refine ⟨fun hle => ?_, KSimNoDup.language_le⟩
  obtain ⟨σ, h0, hstep, hwin⟩ := hW
  refine ⟨fun tr => σ (tr.map Prod.fst), h0, ?_, ?_⟩
  · intro tr a p' _ _ i q' hq'
    simp only [List.map_append, List.map_singleton] at hq'
    exact hstep (tr.map Prod.fst) a i q' hq'
  · intro tr htr hlast
    have hw : tr.map Prod.fst ∈ A.language :=
      FinAutomaton.mem_language_iff.mpr ⟨A.lastState tr, hlast, htr.lastState_mem_evalFrom⟩
    exact hwin (tr.map Prod.fst) (hle hw)

/-- **Remark `rem:notdup` — Lemma `lem:wsim` transfer**: for deterministic `D` with
`D.language = A.language`, `A.WidthNoDupLe k ↔ KSimNoDup D A k`. -/
theorem widthNoDupLe_iff_det_kSimNoDup {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (A : FinAutomaton Q₂ α) (D : FinAutomaton Q₁ α)
    (hdet : D.toPointedNA.IsDeterministic) (hlang : D.language = A.language) (k : ℕ) :
    A.WidthNoDupLe k ↔ KSimNoDup D A k := by
  classical
  constructor
  · intro hW
    exact (kSimNoDup_iff_language_le_of_widthNoDupLe D A hW).mp hlang.le
  · rintro ⟨τ, h0, hstep, hacc⟩
    let hasTr (u : List α) : Prop := ∃ tr : List (α × Q₁), D.IsTrace tr ∧ tr.map Prod.fst = u
    let σ (u : List α) (i : Fin k) : Option Q₂ :=
      if h : hasTr u then τ h.choose i else none
    have hσ_eq : ∀ tr : List (α × Q₁), D.IsTrace tr → ∀ i, σ (tr.map Prod.fst) i = τ tr i := by
      intro tr htr i
      have hex : hasTr (tr.map Prod.fst) := ⟨tr, htr, rfl⟩
      simp only [σ, hex, ↓reduceDIte]
      have hEq : hex.choose = tr :=
        FinAutomaton.IsTrace.eq_of_isDeterministic hdet hex.choose_spec.1 htr hex.choose_spec.2
      rw [hEq]
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro i
      have := hσ_eq [] .nil i
      simpa [h0 i] using this
    · intro u a i q' hq'
      dsimp only [σ] at hq'
      split_ifs at hq' with hex
      · have hspec := hex.choose_spec
        generalize hex.choose = tr' at hq' hspec
        obtain ⟨htr', hmap'⟩ := hspec
        cases htr' with
        | nil => simp at hmap'
        | @snoc tr b p' htr hp' =>
          simp only [List.map_append, List.map_singleton] at hmap'
          have hab : b = a := by
            have := List.append_inj_right' hmap' rfl
            simpa using this
          have hmap : tr.map Prod.fst = u := List.append_inj_left' hmap' rfl
          subst hab
          rw [← hmap, hσ_eq tr htr i]
          exact hstep tr b p' htr hp' i q' hq'
    · intro u hu
      rw [← hlang] at hu
      obtain ⟨f, hfD, hfmem⟩ := FinAutomaton.mem_language_iff.mp hu
      obtain ⟨tr, htr, hmap, hlast⟩ := FinAutomaton.exists_isTrace_of_mem_evalFrom hfmem
      obtain ⟨i, q, hqA, hqi⟩ := hacc tr htr (hlast.symm ▸ hfD)
      exact ⟨i, q, hqA, by rw [← hmap, hσ_eq tr htr i]; exact hqi⟩

/-- **Remark `rem:notdup` — Corollary `cor:univ` transfer**: for universal `A`,
`A.WidthNoDupLe k ↔ KSimNoDup (trivNFA α) A k`. -/
theorem univ_widthNoDupLe_iff_triv_kSimNoDup {Q : Type u} {α : Type v}
    (A : FinAutomaton Q α) (huniv : A.IsUniversal) (k : ℕ) :
    A.WidthNoDupLe k ↔ KSimNoDup (trivNFA α) A k := by
  have ⟨hdet, htriv⟩ := trivNFA_det_and_universal α
  have hlang : (trivNFA α).language = A.language :=
    (FinAutomaton.isUniversal_iff.mp htriv).trans (FinAutomaton.isUniversal_iff.mp huniv).symm
  exact widthNoDupLe_iff_det_kSimNoDup A (trivNFA α) hdet hlang k

end Papers.arxiv_1811_00483
