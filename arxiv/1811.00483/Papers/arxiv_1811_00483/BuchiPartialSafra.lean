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

public import Papers.arxiv_1811_00483.BuchiSafraCorrect

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Incremental $k$-Safra Construction (Section 8.2)

This module formalizes Section 8.2 of Denis Kuperberg and Anirban Majumdar, *Computing the Width of
Non-deterministic Automata* (`arXiv:1811.00483`, `main.tex:1876–1927`): the nondeterministic Rabin
automaton $\mathcal{A}_k$ obtained by restricting the root state set of Safra trees to cardinality
at most $k$ (`main.tex:1884–1908`), and proves **Lemma (`main.tex:1911`)**:
$L(\mathcal{A}) = L(\mathcal{A}_k)$ and $\mathrm{w}(\mathcal{A}) \le k \iff \mathcal{A}_k$
is GFG.

## Main definitions

* `BoundedSafraTree`: valid Safra tree whose root state set has size `≤ k` (`main.tex:1889`).
* `partialSafraRabinPairs`, `partialSafraRabinCond`: Rabin acceptance condition on
  `BoundedSafraTree Q n k`.
* `partialSafra`: the $k$-Safra nondeterministic Rabin automaton $\mathcal{A}_k$
  (`main.tex:1884–1908`).

## Main results

* `finite_boundedSafraTree`: finiteness of the state space of $\mathcal{A}_k$.
* `omegaLanguage_partialSafra`: **Lemma (`main.tex:1911`, Part 1)**,
  $L(\mathcal{A}_k) = L(\mathcal{A})$.
* `widthInfLe_buchi_iff_partialSafra_isGFG`: **Lemma (`main.tex:1911`, Part 2)**,
  $\mathrm{w}(\mathcal{A}) \le k \iff \mathcal{A}_k$ is GFG.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib RawSafraTree

universe u v

/-- A $k$-bounded Safra tree (`arXiv:1811.00483`, Section 8.2, `main.tex:1884–1892`): a valid
Safra tree whose root state set has cardinality at most `k` (hence every node's state set has
cardinality at most `k`). -/
@[ext]
structure BoundedSafraTree (Q : Type u) [DecidableEq Q] (n k : ℕ) : Type u where
  /-- Underlying valid Safra tree. -/
  tree : SafraTree Q n
  /-- Root cardinality bound `|σ(v_r)| ≤ k`. -/
  card_le : tree.raw.rootStates.card ≤ k

/-- Finiteness of the $k$-Safra state space (`main.tex:1884`). -/
theorem finite_boundedSafraTree {Q : Type u} [Fintype Q] [DecidableEq Q]
    (hn : 1 ≤ Fintype.card Q) (k : ℕ) :
    Finite (BoundedSafraTree Q (Fintype.card Q) k) := by
  have := finite_safraTree (Q := Q) hn
  exact Finite.of_injective BoundedSafraTree.tree fun t₁ t₂ h => BoundedSafraTree.ext h

/-- Rabin acceptance pairs `{(Gᵢ, Bᵢ) | i ∈ Fin (2 * n)}` on $k$-bounded Safra trees
(`main.tex:1907`). -/
def partialSafraRabinPairs (Q : Type u) [DecidableEq Q] (n k : ℕ) :
    List (Set (BoundedSafraTree Q n k) × Set (BoundedSafraTree Q n k)) :=
  (List.finRange (2 * n)).map fun ℓ =>
    ({T | ∃ s, T.tree.raw.findNode ℓ = some s ∧ s.rootGreen = true},
     {T | ℓ ∉ T.tree.raw.ids})

/-- Rabin acceptance condition on $k$-bounded Safra trees (`main.tex:1907`). -/
def partialSafraRabinCond (Q : Type u) [DecidableEq Q] (n k : ℕ) :
    OmegaCond (BoundedSafraTree Q n k) :=
  rabinCond (partialSafraRabinPairs Q n k)

theorem partialSafraRabinCond_iff {Q : Type u} [DecidableEq Q] {n k : ℕ}
    {ρ : ωSequence (BoundedSafraTree Q n k)} :
    partialSafraRabinCond Q n k ρ ↔
      safraRabinCond Q n ⟨fun i => (ρ i).tree⟩ := by
  simp only [partialSafraRabinCond, rabinCond_iff, partialSafraRabinPairs, safraRabinCond_iff,
    List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and, Set.mem_ofPred_eq, not_not]
  rfl

/-- The $k$-Safra nondeterministic Rabin automaton $\mathcal{A}_k$
(`arXiv:1811.00483`, Section 8.2, `main.tex:1884–1908`) for any `k ≥ 1`. -/
noncomputable def partialSafra {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    PointedNA (BoundedSafraTree Q (Fintype.card Q) k) α where
  start := ⟨safraInit A, by rw [safraInit_rootStates]; simpa using hk⟩
  step s a :=
    let X' := stepFinset A.toPointedNA s.tree.raw.rootStates a
    {t | ∃ (hsub : t.tree.raw.rootStates ⊆ X'),
      (if X'.card ≤ k then t.tree.raw.rootStates = X' else t.tree.raw.rootStates.card = k) ∧
      t.tree = safraStepRestricted A s.tree a t.tree.raw.rootStates hsub}

theorem partialSafra_start_tree {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (partialSafra A hk).start.tree = safraInit A := by rfl

theorem partialSafra_mem_step_iff {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    (s t : BoundedSafraTree Q (Fintype.card Q) k) (a : α) :
    t ∈ (partialSafra A hk).step s a ↔
      ∃ (hsub : t.tree.raw.rootStates ⊆ stepFinset A.toPointedNA s.tree.raw.rootStates a),
        (if (stepFinset A.toPointedNA s.tree.raw.rootStates a).card ≤ k then
          t.tree.raw.rootStates = stepFinset A.toPointedNA s.tree.raw.rootStates a
        else t.tree.raw.rootStates.card = k) ∧
        t.tree = safraStepRestricted A s.tree a t.tree.raw.rootStates hsub := by
  rfl

/-- Helper: given any subset `T ⊆ Δ(σ(v_r), a)` with `|T| ≤ k`, pad `T` to a valid
`partialSafra A hk` successor whose root set contains `T`. -/
private theorem partialSafra_exists_step_superset {Q : Type u} {α : Type v}
    [Fintype Q] [DecidableEq Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k)
    (s : BoundedSafraTree Q (Fintype.card Q) k) (a : α) {T : Finset Q}
    (hsub : T ⊆ stepFinset A.toPointedNA s.tree.raw.rootStates a) (hcard : T.card ≤ k) :
    ∃ t ∈ (partialSafra A hk).step s a, T ⊆ t.tree.raw.rootStates := by
  classical
  let X' := stepFinset A.toPointedNA s.tree.raw.rootStates a
  by_cases hle : X'.card ≤ k
  · let tr := safraStepRestricted A s.tree a X' subset_rfl
    have htr_root : tr.raw.rootStates = X' := by
      rw [safraStepRestricted_raw]
      exact (rawSafraStep_isValid A s.tree.valid a subset_rfl).2.2
    refine ⟨⟨tr, htr_root ▸ hle⟩, ?_, by dsimp only; rw [htr_root]; exact hsub⟩
    rw [partialSafra_mem_step_iff]
    refine ⟨htr_root.subset, by simp [X', hle, htr_root], ?_⟩
    apply SafraTree.ext
    dsimp only
    exact (safraStepRestricted_raw A s.tree a X' subset_rfl).trans
      ((congrArg (rawSafraStep A s.tree.raw a) htr_root.symm).trans
        (safraStepRestricted_raw A s.tree a tr.raw.rootStates htr_root.subset).symm)
  · have hsdiff : k - T.card ≤ (X' \ T).card := by
      have hle' : k < X'.card := Nat.lt_of_not_ge hle
      rw [Finset.card_sdiff_of_subset hsub]
      dsimp only [X'] at hle' ⊢
      omega
    obtain ⟨D, hDXT, hDcard⟩ := Finset.exists_subset_card_eq hsdiff
    have hdisj : Disjoint T D := Finset.disjoint_of_subset_right hDXT disjoint_sdiff_self_right
    let R := T ∪ D
    have hTR : T ⊆ R := Finset.subset_union_left
    have hRX : R ⊆ X' := Finset.union_subset hsub (hDXT.trans Finset.sdiff_subset)
    have hRcard : R.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega
    let tr := safraStepRestricted A s.tree a R hRX
    have htr_root : tr.raw.rootStates = R := by
      rw [safraStepRestricted_raw]
      exact (rawSafraStep_isValid A s.tree.valid a hRX).2.2
    refine ⟨⟨tr, htr_root ▸ hRcard.le⟩, ?_, by dsimp only; rw [htr_root]; exact hTR⟩
    rw [partialSafra_mem_step_iff]
    refine ⟨by dsimp only; rw [htr_root]; exact hRX, by simp [X', hle, htr_root, hRcard], ?_⟩
    apply SafraTree.ext
    dsimp only
    exact (safraStepRestricted_raw A s.tree a R hRX).trans
      ((congrArg (rawSafraStep A s.tree.raw a) htr_root.symm).trans
        (safraStepRestricted_raw A s.tree a tr.raw.rootStates (by rw [htr_root]; exact hRX)).symm)

/-- Every run of `partialSafra A hk` induces a valid Safra-tree sequence whose Rabin acceptance is
equivalent to the existence of an accepting Büchi run of `A` inside its root state sets. -/
private theorem partialSafra_run_accepts_iff {Q : Type u} {α : Type v}
    [Fintype Q] [DecidableEq Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) (w : ωSequence α)
    {ρ : ωSequence (BoundedSafraTree Q (Fintype.card Q) k)}
    (hρ : (partialSafra A hk).IsRunInf w ρ) :
    partialSafraRabinCond Q (Fintype.card Q) k ρ ↔
      ∃ ρA : ωSequence Q, A.toPointedNA.IsRunInf w ρA ∧
        (∀ i, ρA i ∈ (ρ i).tree.raw.rootStates) ∧ buchiCond A.accept ρA := by
  rw [partialSafraRabinCond_iff]
  rw [PointedNA.isRunInf_iff] at hρ
  refine safra_run_accepts_iff_exists_buchi_run A w ⟨fun i => (ρ i).tree⟩
    (congrArg BoundedSafraTree.tree hρ.1) fun i => ?_
  obtain ⟨hsub, _, htr⟩ := (partialSafra_mem_step_iff A hk (ρ i) (ρ (i + 1)) (w i)).1 (hρ.2 i)
  exact ⟨hsub, htr⟩

/-- **Lemma (`arXiv:1811.00483`, Section 8.2, `main.tex:1911`, Part 1)**:
for any `k ≥ 1`, $L(\mathcal{A}_k) = L(\mathcal{A})$. -/
theorem omegaLanguage_partialSafra {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    (partialSafra A hk).omegaLanguage (partialSafraRabinCond Q (Fintype.card Q) k) =
      A.toPointedNA.omegaLanguage (buchiCond A.accept) := by
  classical
  ext w
  change w ∈ (partialSafra A hk).omegaLanguage (partialSafraRabinCond Q (Fintype.card Q) k) ↔
    w ∈ A.toPointedNA.omegaLanguage (buchiCond A.accept)
  rw [PointedNA.mem_omegaLanguage_iff, PointedNA.mem_omegaLanguage_iff]
  constructor
  · rintro ⟨ρ, hρ, hAcc⟩
    obtain ⟨ρA, hρA, _, hAccA⟩ := (partialSafra_run_accepts_iff A hk w hρ).1 hAcc
    exact ⟨ρA, hρA, hAccA⟩
  · rintro ⟨ρA, hρA, hAccA⟩
    have hρA' := PointedNA.isRunInf_iff.1 hρA
    let nextOf (i : ℕ)
        (p : {s : BoundedSafraTree Q (Fintype.card Q) k // ρA i ∈ s.tree.raw.rootStates}) :=
      partialSafra_exists_step_superset A hk p.1 (w i)
        (Finset.singleton_subset_iff.2 (mem_stepFinset_iff.2 ⟨ρA i, p.2, hρA'.2 i⟩))
        (by simpa using hk)
    let recSeq : ∀ i : ℕ,
        {s : BoundedSafraTree Q (Fintype.card Q) k // ρA i ∈ s.tree.raw.rootStates} :=
      Nat.rec ⟨(partialSafra A hk).start, by
          rw [partialSafra_start_tree, safraInit_rootStates]; simp [hρA'.1]⟩
        fun i p => ⟨(nextOf i p).choose, Finset.singleton_subset_iff.1 (nextOf i p).choose_spec.2⟩
    let ρ : ωSequence (BoundedSafraTree Q (Fintype.card Q) k) := ⟨fun i => (recSeq i).1⟩
    have hρrun : (partialSafra A hk).IsRunInf w ρ :=
      PointedNA.isRunInf_iff.2 ⟨rfl, fun i => (nextOf i (recSeq i)).choose_spec.1⟩
    exact ⟨ρ, hρrun,
      (partialSafra_run_accepts_iff A hk w hρrun).2 ⟨ρA, hρA, fun i => (recSeq i).2, hAccA⟩⟩

/-- **Lemma (`arXiv:1811.00483`, Section 8.2, `main.tex:1911`, Part 2)**:
for any `k ≥ 1`, `A` has Büchi width `≤ k` if and only if the $k$-Safra NRA $\mathcal{A}_k$
is good-for-games. -/
theorem widthInfLe_buchi_iff_partialSafra_isGFG {Q : Type u} {α : Type v}
    [Fintype Q] [DecidableEq Q] (A : FinAutomaton Q α) {k : ℕ} (hk : 1 ≤ k) :
    A.toPointedNA.WidthInfLe (buchiCond A.accept) k ↔
      (partialSafra A hk).IsGFGOmega (partialSafraRabinCond Q (Fintype.card Q) k) := by
  classical
  rw [PointedNA.widthInfLe_iff, PointedNA.isGFGOmega_iff]
  simp_rw [PointedNA.isWidthInfWinning_iff, PointedNA.widthStrategy_iff,
    PointedNA.isGFGOmegaStrategy_iff, PointedNA.isRunStrategy_iff]
  constructor
  · rintro ⟨σ, ⟨hσ0, hσcard, hσstep⟩, hσwin⟩
    let nextOf (u : List α) (a : α)
        (p : {s : BoundedSafraTree Q (Fintype.card Q) k // σ u ⊆ s.tree.raw.rootStates}) :=
      partialSafra_exists_step_superset A hk p.1 a
        (fun q hq => by
          obtain ⟨r, hr, hstep⟩ := hσstep u a q hq
          exact mem_stepFinset_iff.2 ⟨r, p.2 hr, hstep⟩)
        (hσcard (u ++ [a]))
    let recState : ∀ u : List α,
        {s : BoundedSafraTree Q (Fintype.card Q) k // σ u ⊆ s.tree.raw.rootStates} := fun u =>
      List.reverseRecOn u
        ⟨(partialSafra A hk).start, by
          rw [partialSafra_start_tree, safraInit_rootStates, hσ0]⟩
        fun u a p => ⟨(nextOf u a p).choose, (nextOf u a p).choose_spec.2⟩
    let τ : List α → Option (BoundedSafraTree Q (Fintype.card Q) k) := fun u => some (recState u).1
    have hτstep : ∀ u a t, τ (u ++ [a]) = some t →
        ∃ s, τ u = some s ∧ t ∈ (partialSafra A hk).step s a := by
      intro u a t ht
      simp only [τ, Option.some.injEq] at ht; subst ht
      refine ⟨(recState u).1, rfl, ?_⟩
      dsimp only [recState]; rw [List.reverseRecOn_concat]
      exact (nextOf u a (recState u)).choose_spec.1
    refine ⟨τ, ⟨by simp [τ, recState], hτstep⟩, fun w hw => ?_⟩
    rw [omegaLanguage_partialSafra A hk] at hw
    obtain ⟨ρA, hρA, hρAmem, hAccA⟩ := hσwin w hw
    let ρ : ωSequence (BoundedSafraTree Q (Fintype.card Q) k) := ⟨fun n => (recState (w.take n)).1⟩
    have hρrun : (partialSafra A hk).IsRunInf w ρ := by
      refine PointedNA.isRunInf_iff.2 ⟨by simp [ρ, recState], fun i => ?_⟩
      have htk : τ (w.take i ++ [w i]) = some (ρ (i + 1)) := by
        rw [← omegaSeq_take_succ]; rfl
      obtain ⟨s, hs, hstep⟩ := hτstep (w.take i) (w i) (ρ (i + 1)) htk
      simp only [τ, Option.some.injEq] at hs
      simpa [ρ, ← hs] using hstep
    exact ⟨ρ, fun _ => rfl,
      (partialSafra_run_accepts_iff A hk w hρrun).2
        ⟨ρA, hρA, fun i => (recState (w.take i)).2 (hρAmem i), hAccA⟩⟩
  · rintro ⟨τ, ⟨hτ0, hτstep⟩, hτacc⟩
    let σ : List α → Finset Q := fun u =>
      match τ u with
      | none => ∅
      | some s => s.tree.raw.rootStates
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun w hw => ?_⟩
    · simp only [σ, hτ0, partialSafra_start_tree, safraInit_rootStates]
    · intro u
      cases h : τ u with
      | none => simp [σ, h]
      | some s => simpa [σ, h] using s.card_le
    · intro u a q hq
      cases h : τ (u ++ [a]) with
      | none => simp [σ, h] at hq
      | some t =>
        simp only [σ, h] at hq
        obtain ⟨s, hs, hstep⟩ := hτstep u a t h
        obtain ⟨hsub, _, _⟩ := (partialSafra_mem_step_iff A hk s t a).1 hstep
        simp only [σ, hs]
        exact mem_stepFinset_iff.1 (hsub hq)
    · have hw' : w ∈ (partialSafra A hk).omegaLanguage
          (partialSafraRabinCond Q (Fintype.card Q) k) := by
        rwa [omegaLanguage_partialSafra A hk]
      obtain ⟨ρ, hρeq, hAcc⟩ := hτacc w hw'
      have hρrun := (PointedNA.isRunStrategy_iff.2 ⟨hτ0, hτstep⟩).isRunInf_of_eq hρeq
      obtain ⟨ρA, hρA, hmem, hAccA⟩ := (partialSafra_run_accepts_iff A hk w hρrun).1 hAcc
      exact ⟨ρA, hρA, fun n => by simpa [σ, hρeq n] using hmem n, hAccA⟩

end Papers.arxiv_1811_00483
