/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.LatentProjection
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# A marginalization algorithm

Algorithm 1 and Proposition 3.13 of arXiv:1802.10163v2. The algorithm repeatedly chooses a
noncolliding triroute through a node of `M` for which no endpoint-identical edge is present,
and adds that edge. We model one iteration as the relation `AlgStep`, a run of the algorithm as
its reflexive-transitive closure, and termination of the `while` loop as the absence of a
further step.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

/-- One iteration of Algorithm 1 for marginalizing over `M`. A triroute `α ∼ m ∼ β` consists of
two steps `s₁`, `s₂` with `m ≠ α` and `m ≠ β`; it is noncolliding if `m` is not a collider.
The iteration adds the edge between `α` and `β` that is endpoint-identical to the triroute,
provided that edge is not present. A noncolliding triroute has a head at `α` or at `β`. If it
has a tail at `α` (constructor `dir`) the new edge is `α → β`; if it has heads at both ends
(constructor `bi`) the new edge is `α ↔ β`. A triroute with a head at `α` and a tail at `β` is
the reverse of a triroute with a tail at its first node, and choosing either adds the same
edge, so this case is covered by the constructor `dir`. -/
inductive AlgStep (M : Set V) (G : DMG V) : DMG V → Prop
  /-- Adding `α → β`, endpoint-identical to a noncolliding triroute with a tail at `α`. -/
  | dir {α m β : V} (s₁ : G.Step α m) (s₂ : G.Step m β) (hm : m ∈ M) (hα : m ≠ α)
      (hβ : m ≠ β) (hnc : ¬ (s₁.HeadAtTarget ∧ s₂.HeadAtSource)) (h₁ : ¬ s₁.HeadAtSource)
      (h₂ : s₂.HeadAtTarget) (hnew : ¬ G.dir α β) : AlgStep M G (G.addDir α β)
  /-- Adding `α ↔ β`, endpoint-identical to a noncolliding triroute with heads at `α` and
  `β`. -/
  | bi {α m β : V} (s₁ : G.Step α m) (s₂ : G.Step m β) (hm : m ∈ M) (hα : m ≠ α)
      (hβ : m ≠ β) (hnc : ¬ (s₁.HeadAtTarget ∧ s₂.HeadAtSource)) (h₁ : s₁.HeadAtSource)
      (h₂ : s₂.HeadAtTarget) (hnew : ¬ G.bi α β) : AlgStep M G (G.addBi α β)

variable {G G' : DMG V} {M : Set V}

private theorem hnil {O : Set V} {b : V} {h : Prop} : (Walk.nil b : G.Walk b b).NoCollFrom O h :=
  Walk.noCollFrom_nil.2 trivial

/-- Edges of a subgraph are trivially endpoint-identical walks in the larger graph. -/
private theorem segments_of_le {O : Set V} (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) (a b : V) (T : G.Step a b) :
    ∃ (x : V) (s0 : G'.Step a x) (u : G'.Walk x b),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget) := by
  cases T with
  | fwd h => exact ⟨b, .fwd (hd _ _ h), .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
  | bwd h => exact ⟨b, .bwd (hd _ _ h), .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
  | bi h => exact ⟨b, .bi (hb _ _ h), .nil _, hnil, by simp, by simp [Walk.LastHead]⟩

/-- A noncolliding triroute through `m ∉ O`, as an endpoint-identical walk. -/
private theorem triroute_segment {O : Set V} {α m β : V} (s₁ : G.Step α m) (s₂ : G.Step m β)
    (hm : m ∉ O) (hnc : ¬ (s₁.HeadAtTarget ∧ s₂.HeadAtSource)) (p q : Prop)
    (hp : s₁.HeadAtSource ↔ p) (hq : s₂.HeadAtTarget ↔ q) :
    ∃ (x : V) (s0 : G.Step α x) (u : G.Walk x β),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ p) ∧
        (u.LastHead s0.HeadAtTarget ↔ q) :=
  ⟨m, s₁, .cons s₂ (.nil _), (Walk.noCollFrom_cons _ _).2 ⟨hm, hnc, hnil⟩, hp, hq⟩

/-- The reverse of a noncolliding triroute through `m ∉ O`, as an endpoint-identical walk. -/
private theorem triroute_segment_reverse {O : Set V} {α m β : V} (s₁ : G.Step α m)
    (s₂ : G.Step m β) (hm : m ∉ O) (hnc : ¬ (s₁.HeadAtTarget ∧ s₂.HeadAtSource)) (p q : Prop)
    (hp : s₂.HeadAtTarget ↔ p) (hq : s₁.HeadAtSource ↔ q) :
    ∃ (x : V) (s0 : G.Step β x) (u : G.Walk x α),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ p) ∧
        (u.LastHead s0.HeadAtTarget ↔ q) :=
  triroute_segment s₂.reverse s₁.reverse hm (by simpa [and_comm] using hnc) p q
    (by simpa using hp) (by simpa using hq)

/-- Every edge of the graph after an iteration is, in the graph before the iteration, an
endpoint-identical walk without colliders whose non-endpoint nodes are in `M`: an old edge is
itself such a walk, and the added edge is endpoint-identical to the chosen noncolliding
triroute. -/
private theorem exists_segment_of_algStep (h : AlgStep M G G') (a b : V) (T : G'.Step a b) :
    ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.NoCollFrom Mᶜ s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget) := by
  cases h with
  | @dir α m β s₁ s₂ hm hα hβ hnc h₁ h₂ hnew =>
    have hm' : m ∉ Mᶜ := fun hc => hc hm
    cases T with
    | fwd h =>
      rcases addDir_dir_iff.1 h with h | ⟨rfl, rfl⟩
      · exact ⟨b, .fwd h, .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
      · exact triroute_segment s₁ s₂ hm' hnc _ _ (by simp [h₁]) (by simp [h₂])
    | bwd h =>
      rcases addDir_dir_iff.1 h with h | ⟨rfl, rfl⟩
      · exact ⟨b, .bwd h, .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
      · exact triroute_segment_reverse s₁ s₂ hm' hnc _ _ (by simp [h₂]) (by simp [h₁])
    | bi h =>
      exact ⟨b, .bi (addDir_bi_iff.1 h), .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
  | @bi α m β s₁ s₂ hm hα hβ hnc h₁ h₂ hnew =>
    have hm' : m ∉ Mᶜ := fun hc => hc hm
    cases T with
    | fwd h =>
      exact ⟨b, .fwd (addBi_dir_iff.1 h), .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
    | bwd h =>
      exact ⟨b, .bwd (addBi_dir_iff.1 h), .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
    | bi h =>
      rcases addBi_bi_iff.1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨b, .bi h, .nil _, hnil, by simp, by simp [Walk.LastHead]⟩
      · exact triroute_segment s₁ s₂ hm' hnc _ _ (by simp [h₁]) (by simp [h₂])
      · exact triroute_segment_reverse s₁ s₂ hm' hnc _ _ (by simp [h₂]) (by simp [h₁])

/-- If every edge of `G'` is an endpoint-identical walk in `G` without colliders and with all
non-endpoint nodes outside `O`, then so is every such walk of `G'`. -/
private theorem exists_segment_of_segments {G G' : DMG V} {O : Set V}
    (hseg : ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget))
    {a x b : V} (s : G'.Step a x) (w : G'.Walk x b) (hw : w.NoCollFrom O s.HeadAtTarget) :
    ∃ (x' : V) (s0 : G.Step a x') (u : G.Walk x' b),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ s.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ w.LastHead s.HeadAtTarget) := by
  obtain ⟨x', s0, u, hu, hs0, hl0⟩ := hseg _ _ s
  obtain ⟨W', hW', hL'⟩ := exists_walk_of_segments hseg _ w hw
  refine ⟨x', s0, u.append W',
    Walk.noCollFrom_append_walk _ u W' hu (by rw [propext hl0]; exact hW'), hs0, ?_⟩
  rw [Walk.lastHead_append_walk, propext hl0]
  exact hL'

/-- The second inclusion in the proof of Proposition 3.13. An edge of a graph reached by the
algorithm that is not in the input graph `G` is endpoint-identical to a noncolliding triroute
through a node of `M` in the graph to which it was added. By repeatedly using this, every
edge of a graph reached by the algorithm is endpoint-identical to a walk in `G` without
colliders whose non-endpoint nodes are in `M`. -/
private theorem exists_segment_of_run (h : Relation.ReflTransGen (AlgStep M) G G') :
    ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.NoCollFrom Mᶜ s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget) := by
  induction h with
  | refl =>
    intro a b T
    exact ⟨b, T, .nil _, hnil, Iff.rfl, Iff.rfl⟩
  | tail _ hstep ih =>
    intro a b T
    obtain ⟨x, s0, u, hu, hs, hl⟩ := exists_segment_of_algStep hstep a b T
    obtain ⟨x', s0', u', hu', hs', hl'⟩ := exists_segment_of_segments ih s0 u hu
    exact ⟨x', s0', u', hu', hs'.trans hs, hl'.trans hl⟩

/-- The algorithm only adds edges: every graph reached is a supergraph of the input graph. -/
private theorem le_of_run (h : Relation.ReflTransGen (AlgStep M) G G') :
    (∀ a b : V, G.dir a b → G'.dir a b) ∧ (∀ a b : V, G.bi a b → G'.bi a b) := by
  induction h with
  | refl => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | tail _ hstep ih =>
    cases hstep with
    | dir =>
      exact ⟨fun a b hab => addDir_dir_iff.2 (.inl (ih.1 a b hab)),
        fun a b hab => addDir_bi_iff.2 (ih.2 a b hab)⟩
    | bi =>
      exact ⟨fun a b hab => addBi_dir_iff.2 (ih.1 a b hab),
        fun a b hab => addBi_bi_iff.2 (.inl (ih.2 a b hab))⟩

/-- When the algorithm has terminated, every noncolliding triroute through a node of `M` has
an endpoint-identical edge. -/
private theorem exists_step_of_terminal (hterm : ∀ G' : DMG V, ¬ AlgStep M G G') {α m β : V}
    (s₁ : G.Step α m) (s₂ : G.Step m β) (hm : m ∈ M) (hα : m ≠ α) (hβ : m ≠ β)
    (hnc : ¬ (s₁.HeadAtTarget ∧ s₂.HeadAtSource)) :
    ∃ T : G.Step α β, (T.HeadAtSource ↔ s₁.HeadAtSource) ∧
      (T.HeadAtTarget ↔ s₂.HeadAtTarget) := by
  by_cases h₁ : s₁.HeadAtSource
  · by_cases h₂ : s₂.HeadAtTarget
    · have hbi : G.bi α β := by
        by_contra hnew
        exact hterm _ (.bi s₁ s₂ hm hα hβ hnc h₁ h₂ hnew)
      exact ⟨.bi hbi, by simp [h₁], by simp [h₂]⟩
    · have hdir : G.dir β α := by
        by_contra hnew
        exact hterm _ (.dir s₂.reverse s₁.reverse hm hβ hα (by simpa [and_comm] using hnc)
          (by simpa using h₂) (by simpa using h₁) hnew)
      exact ⟨.bwd hdir, by simp [h₁], by simp [h₂]⟩
  · have h₂ : s₂.HeadAtTarget := s₂.headAtTarget_of_not_headAtSource fun hs =>
      hnc ⟨s₁.headAtTarget_of_not_headAtSource h₁, hs⟩
    have hdir : G.dir α β := by
      by_contra hnew
      exact hterm _ (.dir s₁ s₂ hm hα hβ hnc h₁ h₂ hnew)
    exact ⟨.fwd hdir, by simp [h₁], by simp [h₂]⟩

/-- The first inclusion in the proof of Proposition 3.13. When the algorithm has terminated,
every walk `α ∼ γ₁ ∼ ⋯ ∼ γₙ ∼ β` between nodes of `O = V \ M` without colliders and with
`γᵢ ∈ M` has an endpoint-identical edge: if the edge `eₗ` between `α` and `γₗ` that is
endpoint-identical to the subwalk from `α` to `γₗ` is present, then `α ∼ γₗ ∼ γₗ₊₁` is a
noncolliding triroute and `eₗ₊₁` is present.

The source applies this step for all `l`. It does not apply when `γₗ = γₗ₊₁`, that is, when
the walk has a loop at a node of `M`, since a triroute has a middle node different from its
endpoints. Such a loop is skipped here: removing it from the walk creates no collider and
does not change the marks at the endpoints. -/
private theorem exists_step_of_walk_of_terminal (hterm : ∀ G' : DMG V, ¬ AlgStep M G G')
    {α b : V} (hα : α ∈ Mᶜ) (hb : b ∈ Mᶜ) (n : ℕ) :
    ∀ {x : V} (s0 : G.Step α x) (u : G.Walk x b), u.length ≤ n →
      u.NoCollFrom Mᶜ s0.HeadAtTarget →
      ∃ T : G.Step α b, (T.HeadAtSource ↔ s0.HeadAtSource) ∧
        (T.HeadAtTarget ↔ u.LastHead s0.HeadAtTarget) := by
  induction n with
  | zero =>
    intro x s0 u hlen hu
    cases u with
    | nil => exact ⟨s0, Iff.rfl, Iff.rfl⟩
    | cons t u => simp at hlen
  | succ n ih =>
    intro x s0 u hlen hu
    cases u with
    | nil => exact ⟨s0, Iff.rfl, Iff.rfl⟩
    | @cons _ y _ t u =>
      rw [Walk.noCollFrom_cons] at hu
      obtain ⟨hx, hnc, hu'⟩ := hu
      have hxM : x ∈ M := by
        by_contra hxM
        exact hx hxM
      have hlen' : u.length ≤ n := by
        simp only [Walk.length_cons] at hlen
        omega
      by_cases hxy : x = y
      · subst hxy
        cases u with
        | nil => exact absurd hb hx
        | cons t₂ u₂ =>
          rw [Walk.noCollFrom_cons] at hu'
          have hu'' : (Walk.cons t₂ u₂).NoCollFrom Mᶜ s0.HeadAtTarget :=
            (Walk.noCollFrom_cons t₂ u₂).2 ⟨hu'.1, fun hh => hu'.2.1
              ⟨t.headAtTarget_of_not_headAtSource fun ht => hnc ⟨hh.1, ht⟩, hh.2⟩, hu'.2.2⟩
          exact ih s0 (.cons t₂ u₂) hlen' hu''
      · obtain ⟨T₁, hT₁s, hT₁t⟩ := exists_step_of_terminal hterm s0 t hxM
          (fun hxα => hx (hxα ▸ hα)) hxy hnc
        obtain ⟨T, hTs, hTt⟩ := ih T₁ u hlen' (by rw [propext hT₁t]; exact hu')
        rw [propext hT₁t] at hTt
        exact ⟨T, hTs.trans hT₁s, hTt⟩

/-- **Proposition 3.13** (correctness). If a run of Algorithm 1 started in `G` ends in a graph
`G'` in which no further iteration is possible, then the output `(G')_O`, the subgraph induced
by `O = V \ M`, is the latent projection of `G` on `O`.

As in the source, the two edge sets are shown to be equal by two inclusions. An edge of the
latent projection comes from a walk `α ∼ γ₁ ∼ ⋯ ∼ γₙ ∼ β` in `G` without colliders and with
`γᵢ ∈ M`; this is also a walk in `G'`, where the edge between `α` and `γₗ₊₁` is present
whenever the edge between `α` and `γₗ` is, because no further iteration is possible
(`exists_step_of_walk_of_terminal`). Conversely, an edge of the output is endpoint-identical
to such a walk in `G` by `exists_segment_of_run`. -/
theorem algStep_output (hrun : Relation.ReflTransGen (AlgStep M) G G')
    (hterm : ∀ G'' : DMG V, ¬ AlgStep M G' G'') :
    G'.induce Mᶜ = G.latentProjection Mᶜ := by
  have hle := le_of_run hrun
  ext a b
  · rw [induce_dir_iff, latentProjection_dir_iff]
    constructor
    · intro h
      obtain ⟨x, s0, u, hu, hs, hl⟩ := exists_segment_of_run hrun a.1 b.1 (.fwd h)
      exact ⟨x, s0, u, by simpa using hs, hu, by simpa using hl⟩
    · rintro ⟨x, s, w, hs, hw, hl⟩
      obtain ⟨x', s', w', hw', hs', hl'⟩ :=
        exists_segment_of_segments (segments_of_le hle.1 hle.2) s w hw
      obtain ⟨T, hTs, hTt⟩ := exists_step_of_walk_of_terminal hterm a.2 b.2 _ s' w' le_rfl hw'
      cases T with
      | fwd h => exact h
      | bwd h => simp [hl', hl] at hTt
      | bi h => simp [hs', hs] at hTs
  · rw [induce_bi_iff, latentProjection_bi_iff]
    constructor
    · intro h
      obtain ⟨x, s0, u, hu, hs, hl⟩ := exists_segment_of_run hrun a.1 b.1 (.bi h)
      exact ⟨x, s0, u, by simpa using hs, hu, by simpa using hl⟩
    · rintro ⟨x, s, w, hs, hw, hl⟩
      obtain ⟨x', s', w', hw', hs', hl'⟩ :=
        exists_segment_of_segments (segments_of_le hle.1 hle.2) s w hw
      obtain ⟨T, hTs, hTt⟩ := exists_step_of_walk_of_terminal hterm a.2 b.2 _ s' w' le_rfl hw'
      cases T with
      | fwd h => simp [hs', hs] at hTs
      | bwd h => simp [hl', hl] at hTt
      | bi h => exact h

/-- The edges of a graph, as a set, for the termination argument. -/
private def edgeSet (G : DMG V) : Set ((V × V) ⊕ (V × V)) :=
  {e | Sum.elim (fun p => G.dir p.1 p.2) (fun p => G.bi p.1 p.2) e}

private theorem edgeSet_ssubset_of_algStep (h : AlgStep M G G') : G.edgeSet ⊂ G'.edgeSet := by
  cases h with
  | @dir α m β s₁ s₂ hm hα hβ hnc h₁ h₂ hnew =>
    refine ⟨?_, fun hsub => hnew (hsub (a := .inl (α, β)) (addDir_dir_iff.2 (.inr ⟨rfl, rfl⟩)))⟩
    rintro (p | p) hp
    · exact addDir_dir_iff.2 (.inl hp)
    · exact addDir_bi_iff.2 hp
  | @bi α m β s₁ s₂ hm hα hβ hnc h₁ h₂ hnew =>
    refine ⟨?_, fun hsub =>
      hnew (hsub (a := .inr (α, β)) (addBi_bi_iff.2 (.inr (.inl ⟨rfl, rfl⟩))))⟩
    rintro (p | p) hp
    · exact addBi_dir_iff.2 hp
    · exact addBi_bi_iff.2 (.inl hp)

/-- **Proposition 3.13** (termination). On a finite node set, Algorithm 1 terminates: there is
no infinite sequence of iterations. -/
theorem algStep_wellFounded [Finite V] (M : Set V) :
    WellFounded fun G' G : DMG V => AlgStep M G G' := by
  refine Subrelation.wf (r := InvImage (· > ·) edgeSet) ?_ (InvImage.wf _ wellFounded_gt)
  intro G' G h
  exact edgeSet_ssubset_of_algStep h

end DMG

end

end Papers.arxiv_1802_10163
