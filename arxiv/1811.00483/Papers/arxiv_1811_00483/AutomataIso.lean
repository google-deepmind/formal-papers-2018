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

public import Papers.arxiv_1811_00483.MultipebbleSim

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Automaton Isomorphisms and Finite-to-Infinite Safety Lifting

This module provides structural transport lemmas for automata isomorphisms and the finite-word
to $\omega$-word safety width lifting used in Remark `rem:omega` and Section 7.4 of Denis
Kuperberg and Anirban Majumdar, *Computing the Width of Non-deterministic Automata*
(`arXiv:1811.00483`).

## Main definitions

* `FinAutomaton.Iso`: isomorphism between two finite-word automata.

## Main results

* `FinAutomaton.Iso.widthLe_iff`, `FinAutomaton.Iso.widthNoDupLe_iff`,
  `FinAutomaton.Iso.isUniversal_iff`, `FinAutomaton.Iso.isSafety_iff`: invariance of width,
  non-duplicating width, universality, and safety under automaton isomorphism.
* `exists_isRunInf_in_widthStrategy`: König's lemma for finite-state run trees inside a width
  strategy.
* `widthLe_iff_widthInfLe_safety_of_universal`: Remark `rem:omega` equivalence between finite
  width and $\omega$-safety width (and Büchi, coBüchi, and parity specializations).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Set Cslib

universe u₁ u₂ v₁ v₂

/-! ### Automaton Isomorphisms -/

/-- An isomorphism between two finite-word automata `A₁` and `A₂`. -/
structure FinAutomaton.Iso {Q₁ : Type u₁} {α₁ : Type v₁} {Q₂ : Type u₂} {α₂ : Type v₂}
    (A₁ : FinAutomaton Q₁ α₁) (A₂ : FinAutomaton Q₂ α₂) where
  /-- Bijection on states. -/
  stateEquiv : Q₁ ≃ Q₂
  /-- Bijection on alphabet letters. -/
  alphaEquiv : α₁ ≃ α₂
  /-- Preservation of the initial state. -/
  map_start : stateEquiv A₁.start = A₂.start
  /-- Preservation of transitions. -/
  map_step : ∀ p a q, q ∈ A₁.step p a ↔ stateEquiv q ∈ A₂.step (stateEquiv p) (alphaEquiv a)
  /-- Preservation of accepting states. -/
  map_accept : ∀ q, q ∈ A₁.accept ↔ stateEquiv q ∈ A₂.accept

namespace FinAutomaton.Iso

variable {Q₁ : Type u₁} {α₁ : Type v₁} {Q₂ : Type u₂} {α₂ : Type v₂}
variable {A₁ : FinAutomaton Q₁ α₁} {A₂ : FinAutomaton Q₂ α₂}

/-- Inverse isomorphism. -/
def symm (e : A₁.Iso A₂) : A₂.Iso A₁ where
  stateEquiv := e.stateEquiv.symm
  alphaEquiv := e.alphaEquiv.symm
  map_start := by rw [← e.map_start, Equiv.symm_apply_apply]
  map_step p a q := by
    have h := e.map_step (e.stateEquiv.symm p) (e.alphaEquiv.symm a) (e.stateEquiv.symm q)
    simpa using h.symm
  map_accept q := by
    have h := e.map_accept (e.stateEquiv.symm q)
    simpa using h.symm

theorem evalFrom_iff (e : A₁.Iso A₂) (X : Set Q₁) (w : List α₁) (q : Q₁) :
    q ∈ A₁.evalFrom X w ↔
      e.stateEquiv q ∈ A₂.evalFrom (e.stateEquiv '' X) (w.map e.alphaEquiv) := by
  induction w generalizing X with
  | nil =>
    simp only [List.map_nil, PointedNA.evalFrom_nil, Set.mem_image]
    exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨r, hr, hEq⟩ => (e.stateEquiv.injective hEq) ▸ hr⟩
  | cons a w ih =>
    simp only [List.map_cons, PointedNA.evalFrom_cons]
    have hstep : e.stateEquiv '' A₁.stepSet X a =
        A₂.stepSet (e.stateEquiv '' X) (e.alphaEquiv a) := by
      ext y
      simp only [Set.mem_image, PointedNA.mem_stepSet]
      constructor
      · rintro ⟨q', ⟨p, hp, hpq'⟩, rfl⟩
        exact ⟨e.stateEquiv p, ⟨p, hp, rfl⟩, (e.map_step p a q').1 hpq'⟩
      · rintro ⟨p₂, ⟨p, hp, rfl⟩, hpy⟩
        refine ⟨e.stateEquiv.symm y, ⟨p, hp, (e.map_step p a _).2 (by simpa using hpy)⟩,
          by simp⟩
    rw [ih, hstep]

theorem mem_language_iff (e : A₁.Iso A₂) (w : List α₁) :
    w ∈ A₁.language ↔ w.map e.alphaEquiv ∈ A₂.language := by
  simp only [FinAutomaton.mem_language_iff]
  constructor
  · rintro ⟨f, hf, hmem⟩
    refine ⟨e.stateEquiv f, (e.map_accept f).1 hf, ?_⟩
    simpa [Set.image_singleton, e.map_start] using (e.evalFrom_iff {A₁.start} w f).1 hmem
  · rintro ⟨f₂, hf₂, hmem⟩
    refine ⟨e.stateEquiv.symm f₂, (e.map_accept _).2 (by simpa using hf₂), ?_⟩
    apply (e.evalFrom_iff {A₁.start} w _).2
    simpa [Set.image_singleton, e.map_start] using hmem

theorem isSafety_iff (e : A₁.Iso A₂) : A₁.IsSafety ↔ A₂.IsSafety := by
  simp only [FinAutomaton.isSafety_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h q => by simpa using (e.map_accept (e.stateEquiv.symm q)).1 (h _),
    fun h q => (e.map_accept q).2 (h _)⟩

theorem isUniversal_iff (e : A₁.Iso A₂) : A₁.IsUniversal ↔ A₂.IsUniversal := by
  simp only [FinAutomaton.isUniversal_iff]
  constructor
  · intro h
    ext w
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have h1 : w.map e.alphaEquiv.symm ∈ A₁.language := by rw [h]; trivial
    have h2 := (e.mem_language_iff (w.map e.alphaEquiv.symm)).1 h1
    simpa [List.map_map] using h2
  · intro h
    ext w
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    exact (e.mem_language_iff w).2 (by rw [h]; trivial)

private theorem widthLe_fwd {R₁ : Type u₁} {β₁ : Type v₁} {R₂ : Type u₂} {β₂ : Type v₂}
    {B₁ : FinAutomaton R₁ β₁} {B₂ : FinAutomaton R₂ β₂}
    (e : B₁.Iso B₂) {k : ℕ} (h : B₁.WidthLe k) : B₂.WidthLe k := by
  classical
  rw [FinAutomaton.widthLe_iff] at h ⊢
  obtain ⟨σ, hwin⟩ := h
  rw [FinAutomaton.isWidthWinning_iff, PointedNA.widthStrategy_iff] at hwin
  obtain ⟨⟨h0, hcard, hstep⟩, hacc⟩ := hwin
  let τ (u : List β₂) : Finset R₂ := (σ (u.map e.alphaEquiv.symm)).image e.stateEquiv
  refine ⟨τ, FinAutomaton.isWidthWinning_iff.2 ⟨PointedNA.widthStrategy_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · simp [τ, h0, e.map_start]
  · intro u; exact Finset.card_image_le.trans (hcard _)
  · intro u a q' hq'
    simp only [τ, List.map_append, List.map_singleton, Finset.mem_image] at hq'
    obtain ⟨r', hr', rfl⟩ := hq'
    obtain ⟨r, hr, hrr'⟩ := hstep (u.map e.alphaEquiv.symm) (e.alphaEquiv.symm a) r' hr'
    exact ⟨e.stateEquiv r, Finset.mem_image_of_mem _ hr,
      by simpa using (e.map_step r (e.alphaEquiv.symm a) r').1 hrr'⟩
  · intro u hu
    have hu' : u.map e.alphaEquiv.symm ∈ B₁.language := by
      rw [e.mem_language_iff]; simpa [List.map_map] using hu
    obtain ⟨r, hr, hracc⟩ := hacc _ hu'
    exact ⟨e.stateEquiv r, Finset.mem_image_of_mem _ hr, (e.map_accept r).1 hracc⟩

theorem widthLe_iff (e : A₁.Iso A₂) (k : ℕ) : A₁.WidthLe k ↔ A₂.WidthLe k :=
  ⟨widthLe_fwd e, widthLe_fwd e.symm⟩

private theorem widthNoDupLe_fwd {R₁ : Type u₁} {β₁ : Type v₁} {R₂ : Type u₂} {β₂ : Type v₂}
    {B₁ : FinAutomaton R₁ β₁} {B₂ : FinAutomaton R₂ β₂}
    (e : B₁.Iso B₂) {k : ℕ} (h : B₁.WidthNoDupLe k) : B₂.WidthNoDupLe k := by
  rw [FinAutomaton.widthNoDupLe_iff] at h ⊢
  obtain ⟨σ, hwin⟩ := h
  rw [FinAutomaton.isWidthNoDupWinning_iff] at hwin
  obtain ⟨h0, hstep, hacc⟩ := hwin
  let τ (u : List β₂) (i : Fin k) : Option R₂ :=
    (σ (u.map e.alphaEquiv.symm) i).map e.stateEquiv
  refine ⟨τ, FinAutomaton.isWidthNoDupWinning_iff.2 ⟨?_, ?_, ?_⟩⟩
  · intro i; simp [τ, h0 i, e.map_start]
  · intro u a i q' hq'
    simp only [τ, List.map_append, List.map_singleton, Option.map_eq_some_iff] at hq'
    obtain ⟨r', hr', rfl⟩ := hq'
    obtain ⟨r, hr, hrr'⟩ := hstep (u.map e.alphaEquiv.symm) (e.alphaEquiv.symm a) i r' hr'
    exact ⟨e.stateEquiv r, by simp [τ, hr],
      by simpa using (e.map_step r (e.alphaEquiv.symm a) r').1 hrr'⟩
  · intro u hu
    have hu' : u.map e.alphaEquiv.symm ∈ B₁.language := by
      rw [e.mem_language_iff]; simpa [List.map_map] using hu
    obtain ⟨i, r, hracc, hri⟩ := hacc _ hu'
    exact ⟨i, e.stateEquiv r, (e.map_accept r).1 hracc, by simp [τ, hri]⟩

theorem widthNoDupLe_iff (e : A₁.Iso A₂) (k : ℕ) : A₁.WidthNoDupLe k ↔ A₂.WidthNoDupLe k :=
  ⟨widthNoDupLe_fwd e, widthNoDupLe_fwd e.symm⟩

theorem omegaLanguage_safety_iff (e : A₁.Iso A₂) (w : ωSequence α₁) :
    w ∈ A₁.toPointedNA.omegaLanguage safetyCond ↔
      w.map e.alphaEquiv ∈ A₂.toPointedNA.omegaLanguage safetyCond := by
  simp only [PointedNA.mem_omegaLanguage_iff, PointedNA.isRunInf_iff, safetyCond_iff, and_true]
  constructor
  · rintro ⟨ρ, h0, htr⟩
    refine ⟨ρ.map e.stateEquiv, ?_, fun i => (e.map_step (ρ i) (w i) (ρ (i + 1))).1 (htr i)⟩
    simp [ωSequence.map, h0, e.map_start]
  · rintro ⟨ρ, h0, htr⟩
    refine ⟨ρ.map e.stateEquiv.symm, ?_,
      fun i => (e.map_step _ (w i) _).2 (by simpa [ωSequence.map] using htr i)⟩
    simp [ωSequence.map, h0, ← e.map_start]

end FinAutomaton.Iso

/-! ### Finite-Word to $\omega$-Word Safety Width Lifting (Remark `rem:omega`) -/

/-- **König's lemma for finite-state run trees**: if for every `n : ℕ` there is a finite run of
`A` on `w.take n` staying inside `σ (w.take i)`, then there is an infinite run of `A` on `w`
staying inside `σ (w.take i)`. -/
theorem exists_isRunInf_in_widthStrategy {Q : Type*} {α : Type*} [Finite Q]
    {A : PointedNA Q α} {k : ℕ} {σ : List α → Finset Q}
    (hσ : A.WidthStrategy k σ) (w : ωSequence α)
    (hne : ∀ n, (σ (w.take n)).Nonempty) :
    ∃ ρ : ωSequence Q, A.IsRunInf w ρ ∧ ∀ n, ρ n ∈ σ (w.take n) := by
  have : Fintype Q := Fintype.ofFinite Q
  classical
  have ⟨hσ0, _, hσstep⟩ := PointedNA.widthStrategy_iff.1 hσ
  let HasExt (n : ℕ) (q : Q) : Prop :=
    q ∈ σ (w.take n) ∧
      ∀ m : ℕ, ∃ r : Fin (m + 1) → Q,
        r 0 = q ∧
        (∀ i : Fin m, r i.succ ∈ A.step (r i.castSucc) (w (n + i.val))) ∧
        (∀ i : Fin (m + 1), r i ∈ σ (w.take (n + i.val)))
  have hbuild : ∀ l : ℕ, ∀ q ∈ σ (w.take l),
      ∃ r : Fin (l + 1) → Q,
        r 0 = A.start ∧
        (∀ i : Fin l, r i.succ ∈ A.step (r i.castSucc) (w i.val)) ∧
        (∀ i : Fin (l + 1), r i ∈ σ (w.take i.val)) ∧
        r (Fin.last l) = q := by
    intro l
    induction l with
    | zero =>
      intro q hq
      have hq' : q = A.start := by
        rw [show w.take 0 = [] from rfl, hσ0, Finset.mem_singleton] at hq
        exact hq
      subst hq'
      refine ⟨fun _ => A.start, rfl, fun i => Fin.elim0 i, fun i => ?_, rfl⟩
      have hi : i.val = 0 := by omega
      rw [hi, show w.take 0 = [] from rfl, hσ0]
      exact Finset.mem_singleton_self _
    | succ l ihl =>
      intro q hq
      rw [omegaSeq_take_succ] at hq
      obtain ⟨p, hp, hpq⟩ := hσstep (w.take l) (w l) q hq
      obtain ⟨r, hr0, hrstep, hrmem, hrlast⟩ := ihl p hp
      refine ⟨Fin.snoc r q, ?_, ?_, ?_, by simp⟩
      · simpa [Fin.snoc_zero] using hr0
      · intro i
        by_cases hi : i.val < l
        · have hc : i.castSucc = (⟨i.val, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          have hs : i.succ = (⟨i.val + 1, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hrstep ⟨i.val, hi⟩
        · have hi' : i.val = l := by omega
          have hc : i.castSucc = (Fin.last l).castSucc := Fin.ext (by simp [hi'])
          have hs : i.succ = Fin.last (l + 1) := Fin.ext (by simp [hi'])
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last, hrlast, hi']
          exact hpq
      · intro i
        by_cases hi : i.val ≤ l
        · have hc : i = (⟨i.val, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          rw [hc, Fin.snoc_castSucc]
          exact hrmem ⟨i.val, by omega⟩
        · have hl : i = Fin.last (l + 1) := Fin.ext (by simp; omega)
          rw [hl, Fin.snoc_last, Fin.val_last, omegaSeq_take_succ]
          exact hq
  have hstart : HasExt 0 A.start := by
    refine ⟨?_, fun m => ?_⟩
    · rw [show w.take 0 = [] from rfl, hσ0]; exact Finset.mem_singleton_self _
    obtain ⟨q, hq⟩ := hne m
    obtain ⟨r, hr0, hrstep, hrmem, _⟩ := hbuild m q hq
    exact ⟨r, hr0, fun i => by simpa using hrstep i, fun i => by simpa using hrmem i⟩
  have hstepExt : ∀ n q, HasExt n q → ∃ q', q' ∈ A.step q (w n) ∧ HasExt (n + 1) q' := by
    intro n q ⟨_, hExt⟩
    by_contra hnone
    push Not at hnone
    have hbad : ∀ q' ∈ A.step q (w n), ∃ m : ℕ,
        q' ∉ σ (w.take (n + 1)) ∨
        ¬ ∃ r : Fin (m + 1) → Q,
          r 0 = q' ∧
          (∀ i : Fin m, r i.succ ∈ A.step (r i.castSucc) (w (n + 1 + i.val))) ∧
          (∀ i : Fin (m + 1), r i ∈ σ (w.take (n + 1 + i.val))) := by
      intro q' hq'
      have hnot := hnone q' hq'
      by_cases hmem : q' ∈ σ (w.take (n + 1))
      · simp only [HasExt, hmem, true_and, not_forall] at hnot
        obtain ⟨m, hm⟩ := hnot
        exact ⟨m, Or.inr hm⟩
      · exact ⟨0, Or.inl hmem⟩
    let fM : Q → ℕ := fun q' => if h : q' ∈ A.step q (w n) then (hbad q' h).choose else 0
    let M : ℕ := (Finset.univ.filter fun q' => q' ∈ A.step q (w n)).sup fM
    obtain ⟨r, hr0, hrstep, hrmem⟩ := hExt (M + 1)
    have h1step : r 1 ∈ A.step q (w n) := by
      have h0 := hrstep ⟨0, Nat.zero_lt_succ M⟩
      simpa [hr0] using h0
    have h1mem : r 1 ∈ σ (w.take (n + 1)) := by
      have hm1 := hrmem ⟨1, by omega⟩
      simpa using hm1
    have hle : (hbad (r 1) h1step).choose ≤ M := by
      have hmemF : r 1 ∈ Finset.univ.filter fun q' => q' ∈ A.step q (w n) := by simp [h1step]
      have hle' : fM (r 1) ≤ M := Finset.le_sup (f := fM) hmemF
      simpa only [fM, h1step, ↓reduceDIte] using hle'
    rcases (hbad (r 1) h1step).choose_spec with hnotmem | hnotex
    · exact hnotmem h1mem
    · apply hnotex
      refine ⟨fun i => r ⟨i.val + 1, by omega⟩, rfl, ?_, ?_⟩
      · intro i
        have hstepi := hrstep ⟨i.val + 1, by omega⟩
        simpa [Nat.add_assoc, Nat.add_comm 1] using hstepi
      · intro i
        have hmemi := hrmem ⟨i.val + 1, by omega⟩
        simpa [Nat.add_assoc, Nat.add_comm 1] using hmemi
  let recSeq : ∀ n : ℕ, {q : Q // HasExt n q} :=
    Nat.rec ⟨A.start, hstart⟩ fun n p =>
      ⟨(hstepExt n p.1 p.2).choose, (hstepExt n p.1 p.2).choose_spec.2⟩
  refine ⟨fun n => (recSeq n).1, PointedNA.isRunInf_iff.2 ⟨rfl, fun n => ?_⟩,
    fun n => (recSeq n).2.1⟩
  exact (hstepExt n (recSeq n).1 (recSeq n).2).choose_spec.1

/-- **Remark `rem:omega` lifting lemma**: for a finite universal safety automaton whose
$\omega$-language under `safetyCond` is also universal (over a nonempty alphabet), finite-word
width `≤ k` is equivalent to $\omega$-word width `≤ k` for `safetyCond`. -/
theorem widthLe_iff_widthInfLe_safety_of_universal {Q : Type*} {α : Type*} [Finite Q] [Nonempty α]
    (A : FinAutomaton Q α) (hsafe : A.IsSafety) (huniv : A.IsUniversal)
    (hunivInf : ∀ w : ωSequence α, w ∈ A.toPointedNA.omegaLanguage safetyCond) (k : ℕ) :
    A.WidthLe k ↔ A.toPointedNA.WidthInfLe safetyCond k := by
  rw [FinAutomaton.widthLe_iff, PointedNA.widthInfLe_iff]
  constructor
  · rintro ⟨σ, hwin⟩
    rw [FinAutomaton.isWidthWinning_iff] at hwin
    refine ⟨σ, PointedNA.isWidthInfWinning_iff.2 ⟨hwin.1, fun w _ => ?_⟩⟩
    have hne : ∀ n, (σ (w.take n)).Nonempty := fun n => by
      have hw : w.take n ∈ A.language := by
        rw [FinAutomaton.isUniversal_iff.1 huniv]; trivial
      obtain ⟨q, hq, _⟩ := hwin.2 (w.take n) hw
      exact ⟨q, hq⟩
    obtain ⟨ρ, hρ, hmem⟩ := exists_isRunInf_in_widthStrategy hwin.1 w hne
    exact ⟨ρ, hρ, hmem, safetyCond_iff.2 trivial⟩
  · rintro ⟨σ, hwin⟩
    rw [PointedNA.isWidthInfWinning_iff] at hwin
    refine ⟨σ, FinAutomaton.isWidthWinning_iff.2 ⟨hwin.1, fun u _ => ?_⟩⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let w : ωSequence α := fun n => if h : n < u.length then u[n] else a₀
    have htake : w.take u.length = u := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [omegaSeq_getElem_take w u.length i hi1]
        simp [w, hi2]
    obtain ⟨ρ, _, hmem, _⟩ := hwin.2 w (hunivInf w)
    have hq : ρ u.length ∈ σ u := by simpa [htake] using hmem u.length
    exact ⟨ρ u.length, hq, by rw [FinAutomaton.isSafety_iff.1 hsafe]; trivial⟩

/-- On `F = Set.univ`, `buchiCond Set.univ` agrees with `safetyCond`. -/
theorem widthInfLe_buchi_univ_iff_safety {Q : Type*} {α : Type*} (A : PointedNA Q α) (k : ℕ) :
    A.WidthInfLe (buchiCond Set.univ) k ↔ A.WidthInfLe safetyCond k := by
  have hcond : buchiCond (Set.univ : Set Q) = safetyCond := by
    funext ρ
    exact propext ⟨fun _ => safetyCond_iff.2 trivial,
      fun _ => buchiCond_iff.2 (Filter.Frequently.of_forall fun _ => trivial)⟩
  rw [hcond]

/-- On `F = Set.univ`, `coBuchiCond Set.univ` agrees with `safetyCond`. -/
theorem widthInfLe_coBuchi_univ_iff_safety {Q : Type*} {α : Type*} (A : PointedNA Q α) (k : ℕ) :
    A.WidthInfLe (coBuchiCond Set.univ) k ↔ A.WidthInfLe safetyCond k := by
  have hcond : coBuchiCond (Set.univ : Set Q) = safetyCond := by
    funext ρ
    exact propext ⟨fun _ => safetyCond_iff.2 trivial,
      fun _ => coBuchiCond_iff.2 (Filter.Eventually.of_forall fun _ => trivial)⟩
  rw [hcond]

/-- On constant rank `0`, `parityCond (fun _ => 0)` agrees with `safetyCond`. -/
theorem widthInfLe_parity_zero_iff_safety {Q : Type*} {α : Type*} (A : PointedNA Q α) (k : ℕ) :
    A.WidthInfLe (parityCond (fun _ => 0)) k ↔ A.WidthInfLe safetyCond k := by
  have hcond : parityCond (fun _ : Q => 0) = safetyCond := by
    funext ρ
    exact propext ⟨fun _ => safetyCond_iff.2 trivial, fun _ =>
      parityCond_iff.2 ⟨0, ⟨0, rfl⟩, Filter.Frequently.of_forall fun _ => rfl,
        Filter.Eventually.of_forall fun _ => le_rfl⟩⟩
  rw [hcond]

end Papers.arxiv_1811_00483
