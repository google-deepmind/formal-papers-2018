/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Route
public import Papers.arxiv_1802_10163.Supergraph

/-!
# Inducing paths

Inducing paths (Definition 4.4 of arXiv:1802.10163v2) and the fact that an inducing path from
`α` to `β` gives a `μ`-connecting path or cycle from `α` to `β` given any `C` not containing
`α` (Proposition 4.5 and Corollary 4.6). Bidirected and directed inducing paths allow adding the
corresponding edge without changing the independence model (Propositions 4.7 and 4.8). If there
is no inducing path from `α` to `β`, then `β` is separated from `α` by the set `D(α, β)`
(Definition 4.9 and Proposition 4.10).
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- The step traverses a bidirected edge. -/
def Step.IsBi {a b : V} : G.Step a b → Prop
  | .fwd _ => False
  | .bwd _ => False
  | .bi _ => True

theorem Step.isBi_bi {a b : V} (h : G.bi a b) : (Step.bi h : G.Step a b).IsBi := trivial

theorem Step.IsBi.headAtSource {a b : V} {s : G.Step a b} (h : s.IsBi) : s.HeadAtSource := by
  cases s <;> simp_all [Step.IsBi]

theorem Step.IsBi.headAtTarget {a b : V} {s : G.Step a b} (h : s.IsBi) : s.HeadAtTarget := by
  cases s <;> simp_all [Step.IsBi]

theorem Step.isBi_of_heads {a b : V} {s : G.Step a b} (h₁ : s.HeadAtSource)
    (h₂ : s.HeadAtTarget) : s.IsBi := by
  cases s <;> simp_all [Step.IsBi]

/-- Every edge on the walk is bidirected. -/
def Walk.AllBi : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s w => s.IsBi ∧ Walk.AllBi w

@[simp] theorem Walk.allBi_nil {a : V} : (Walk.nil a : G.Walk a a).AllBi ↔ True := Iff.rfl

theorem Walk.allBi_cons {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).AllBi ↔ s.IsBi ∧ w.AllBi := Iff.rfl

/-- A path: a walk on which no node is repeated (Section 2.3). -/
def Walk.IsPath {a b : V} (w : G.Walk a b) : Prop := w.support.Nodup

theorem Walk.isPath_iff {a b : V} (w : G.Walk a b) : w.IsPath ↔ w.support.Nodup := Iff.rfl

/-- A cycle: a loop, or a nontrivial path composed with an edge back to its first node
(Section 2.3). Equivalently, a nontrivial walk from a node to itself on which no node occurs
twice as the starting node of an edge. -/
def Walk.IsCycle {a b : V} (w : G.Walk a b) : Prop := a = b ∧ 0 < w.length ∧ w.sources.Nodup

/-- The first edge of a nontrivial walk has a head at the first node. -/
def Walk.HeadAtStart : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => False
  | _, _, .cons s _ => s.HeadAtSource

/-- The last edge of a nontrivial walk has a head at the last node. -/
def Walk.HeadAtEnd : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => False
  | _, _, .cons s w => w.LastHead s.HeadAtTarget

/-- Two (nontrivial) walks between the same nodes are endpoint-identical if their first edges
have the same mark at the first node and their last edges have the same mark at the last node
(Section 2.3). -/
def Walk.EndpointIdentical {a b : V} (w₁ w₂ : G.Walk a b) : Prop :=
  (w₁.HeadAtStart ↔ w₂.HeadAtStart) ∧ (w₁.HeadAtEnd ↔ w₂.HeadAtEnd)

/-- Auxiliary predicate: every node from the first node of `w` onwards, except the final one,
is a collider, where `h` records whether the edge entering the first node has a head there. -/
def Walk.CollFrom : {b c : V} → Prop → G.Walk b c → Prop
  | _, _, _, .nil _ => True
  | _, _, h, .cons t w => (h ∧ t.HeadAtSource) ∧ Walk.CollFrom t.HeadAtTarget w

/-- There are no noncolliders on the walk: every non-endpoint node is a collider. -/
def Walk.NoNoncolliders : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s w => w.CollFrom s.HeadAtTarget

theorem Walk.collFrom_nil {b : V} {h : Prop} :
    (Walk.nil b : G.Walk b b).CollFrom h ↔ True := Iff.rfl

theorem Walk.collFrom_cons {b c d : V} {h : Prop} (t : G.Step b c) (w : G.Walk c d) :
    (Walk.cons t w).CollFrom h ↔ (h ∧ t.HeadAtSource) ∧ w.CollFrom t.HeadAtTarget := Iff.rfl

theorem Walk.noNoncolliders_nil {a : V} :
    (Walk.nil a : G.Walk a a).NoNoncolliders ↔ True := Iff.rfl

theorem Walk.noNoncolliders_cons {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).NoNoncolliders ↔ w.CollFrom s.HeadAtTarget := Iff.rfl

/-- An inducing path from `α` to `β` (Definition 4.4): a nontrivial path or cycle from `α` to
`β` which has a head at `β`, on which there are no noncolliders, and such that every node is an
ancestor of `α` or `β`. -/
def Walk.IsInducing {α β : V} (w : G.Walk α β) : Prop :=
  0 < w.length ∧ (w.IsPath ∨ w.IsCycle) ∧ w.HeadAtEnd ∧ w.NoNoncolliders ∧
    ∀ v ∈ w.support, v ∈ G.An {α, β}

/-- A directed inducing path from `α` to `β` (Definition 4.4): an inducing path that is not
bidirected (it then has the form `α → β` or `α → γ₁ ↔ ⋯ ↔ γₙ ↔ β`) and such that every
non-endpoint node `γᵢ` is an ancestor of `β`. -/
def Walk.IsDirectedInducing {α β : V} (w : G.Walk α β) : Prop :=
  w.IsInducing ∧ ¬ w.AllBi ∧ ∀ v ∈ w.sources.tail, v ∈ G.An {β}

/-- A single edge from `α` to `β` with a head at `β` is an inducing path from `α` to `β`. -/
theorem Walk.isInducing_single {α β : V} (s : G.Step α β) (hs : s.HeadAtTarget) :
    (Walk.cons s (.nil β)).IsInducing := by
  refine ⟨by simp, ?_, hs, trivial, fun v hv => ?_⟩
  · by_cases h : α = β
    · exact .inr ⟨h, by simp, by simp⟩
    · exact .inl (by simp [Walk.IsPath, h])
  · rw [Walk.support_cons, Walk.support_nil] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact G.subset_An _ (Or.inl rfl)
    · exact G.subset_An _ (Or.inr rfl)

/-- A walk `y ∗→ α ↔ β` with `y ≠ α`, `α ≠ β` and `α ∈ An(y, β)` is an inducing path from `y`
to `β`. -/
theorem Walk.isInducing_two {y α β : V} (s : G.Step y α) (hs : s.HeadAtTarget)
    (t : G.Step α β) (ht : t.IsBi) (hyα : y ≠ α) (hαβ : α ≠ β) (hα : α ∈ G.An {y, β}) :
    (Walk.cons s (.cons t (.nil β))).IsInducing := by
  refine ⟨by simp, ?_, ht.headAtTarget, ⟨⟨hs, ht.headAtSource⟩, trivial⟩, fun v hv => ?_⟩
  · by_cases hyβ : y = β
    · exact .inr ⟨hyβ, by simp, by simp [hyα]⟩
    · exact .inl (by simp [Walk.IsPath, hyα, hyβ, hαβ])
  · rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact G.subset_An _ (Or.inl rfl)
    · exact hα
    · exact G.subset_An _ (Or.inr rfl)

theorem Walk.allBi_two {y α β : V} (h₁ : G.bi y α) (h₂ : G.bi α β) :
    (Walk.cons (.bi h₁) (.cons (.bi h₂) (.nil β))).AllBi :=
  ⟨trivial, trivial, trivial⟩

/-- The walk `y → α ↔ β`, where `α → β` is an edge, `y ≠ α` and `α ≠ β`, is a directed inducing
path from `y` to `β`. -/
theorem Walk.isDirectedInducing_two {y α β : V} (h₁ : G.dir y α) (h₂ : G.bi α β)
    (h₃ : G.dir α β) (hyα : y ≠ α) (hαβ : α ≠ β) :
    (Walk.cons (.fwd h₁) (.cons (.bi h₂) (.nil β))).IsDirectedInducing := by
  refine ⟨Walk.isInducing_two _ (by simp) _ trivial hyα hαβ
    (An_of_dir h₃ (G.subset_An _ (Or.inr rfl))), fun h => h.1, fun v hv => ?_⟩
  obtain rfl : v = α := by simpa using hv
  exact An_of_dir h₃ (G.subset_An _ rfl)

/-- Every step of the walk traverses a directed edge from tail to head. -/
private def Walk.AllFwd : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s w => ¬ s.HeadAtSource ∧ Walk.AllFwd w

/-- A directed walk starting in a node that is not an ancestor of `C` is open given `C`. -/
private theorem openFrom_of_allFwd {C : Set V} {x z : V} (π : G.Walk x z) (h : Prop)
    (hπ : π.AllFwd) (hx : x ∉ G.An C) (hh : h) : π.OpenFrom (G.An C) C h := by
  induction π generalizing h with
  | nil _ => exact Walk.openFrom_nil.2 hh
  | cons t π ih =>
    rw [Walk.openFrom_cons]
    exact ⟨fun hc => absurd hc.2 hπ.1, fun _ hxC => hx (G.subset_An C hxC),
      ih _ hπ.2 (fun hy => hx (An_of_dir (t.dir_of_not_headAtSource hπ.1) hy))
        (t.headAtTarget_of_not_headAtSource hπ.1)⟩

/-- From a node `γ ∉ {α, β}` with a directed path to `α` or `β`, there is a directed walk to
the first of `α` and `β` that is reached. -/
private theorem exists_fwd_to_first {α β γ z : V} (hz : z = α ∨ z = β)
    (h : Relation.ReflTransGen G.dir γ z) : γ ≠ α → γ ≠ β →
    ∃ (z' : V) (π : G.Walk γ z'), (z' = α ∨ z' = β) ∧ π.AllFwd ∧ α ∉ π.sources ∧
      β ∉ π.sources := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hα hβ
    rcases hz with rfl | rfl
    · exact absurd rfl hα
    · exact absurd rfl hβ
  | @head γ x hγx _ ih =>
    intro hα hβ
    by_cases hx : x = α ∨ x = β
    · exact ⟨x, .cons (.fwd hγx) (.nil _), hx, ⟨by simp, trivial⟩, by simpa using hα.symm,
        by simpa using hβ.symm⟩
    · rw [not_or] at hx
      obtain ⟨z', π, hz', hπ, hπα, hπβ⟩ := ih hx.1 hx.2
      exact ⟨z', .cons (.fwd hγx) π, hz', ⟨by simp, hπ⟩, by simpa using ⟨hα.symm, hπα⟩,
        by simpa using ⟨hβ.symm, hπβ⟩⟩

/-- From a node `x ≠ β` with a directed path to `β`, there is either a directed walk to `β`
avoiding `α`, or `α` is on the way and there is a directed walk from `α` to `β` on which `α`
occurs only at the start. In both cases `β` occurs only at the end. -/
private theorem exists_fwd_to_target {α β x : V} (h : Relation.ReflTransGen G.dir x β) :
    x ≠ β →
    (∃ π : G.Walk x β, π.AllFwd ∧ α ∉ π.sources ∧ β ∉ π.sources) ∨
    (∃ (y : V) (_ : G.dir α y) (π : G.Walk y β), Relation.ReflTransGen G.dir x α ∧
      π.AllFwd ∧ α ∉ π.sources ∧ β ∉ π.sources) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hβ => absurd rfl hβ
  | @head x x' hxx' _ ih =>
    intro hβ
    by_cases hx'β : x' = β
    · subst hx'β
      by_cases hxα : x = α
      · subst hxα
        exact .inr ⟨x', hxx', .nil _, .refl, trivial, by simp, by simp⟩
      · exact .inl ⟨.cons (.fwd hxx') (.nil _), ⟨by simp, trivial⟩,
          by simpa using Ne.symm hxα, by simpa using hβ.symm⟩
    · rcases ih hx'β with ⟨π, hπ, hπα, hπβ⟩ | ⟨y, hd, π, hx'α, hπ, hπα, hπβ⟩
      · by_cases hxα : x = α
        · subst hxα
          exact .inr ⟨x', hxx', π, .refl, hπ, hπα, hπβ⟩
        · exact .inl ⟨.cons (.fwd hxx') π, ⟨by simp, hπ⟩,
            by simpa using ⟨Ne.symm hxα, hπα⟩, by simpa using ⟨hβ.symm, hπβ⟩⟩
      · exact .inr ⟨y, hd, π, .head hxx' hx'α, hπ, hπα, hπβ⟩

/-- Traversing a directed walk from `x` to `α` backwards and continuing along `K`. -/
private theorem exists_bwd {C : Set V} {α β : V} :
    ∀ {x : V} (π : G.Walk x α), π.AllFwd → 0 < π.length → α ∉ π.sources → β ∉ π.sources →
      x ∉ G.An C → ∀ {e : V} (K : G.Walk x e), K.OpenFrom (G.An C) C False →
      α ∉ K.sources → β ∉ K.sources →
      ∃ (y : V) (s : G.Step α y) (W : G.Walk y e), s.HeadAtSource ∧
        W.OpenFrom (G.An C) C s.HeadAtTarget ∧ α ∉ W.sources ∧ β ∉ W.sources
  | _, .nil _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | x, .cons t (.nil _), hπ, _, _, _, _, _, K, hK, hKα, hKβ =>
    ⟨x, .bwd (t.dir_of_not_headAtSource hπ.1), K, by simp, by simpa using hK, hKα, hKβ⟩
  | x, .cons t (.cons t' π), hπ, _, hα, hβ, hx, _, K, hK, hKα, hKβ => by
    have hd := t.dir_of_not_headAtSource hπ.1
    simp only [Walk.sources_cons, List.mem_cons, not_or] at hα hβ
    have hx' := fun hy => hx (An_of_dir hd hy)
    refine exists_bwd (.cons t' π) hπ.2 (by simp) (by simpa using hα.2) (by simpa using hβ.2)
      hx' (.cons (.bwd hd) K) ?_ (by simpa using ⟨hα.2.1, hKα⟩) (by simpa using ⟨hβ.2.1, hKβ⟩)
    rw [Walk.openFrom_cons]
    exact ⟨fun hc => hc.1.elim, fun _ hC => hx' (G.subset_An C hC), by simpa using hK⟩

/-- The induction along an inducing path in the proof of Proposition 4.5. The data is an open
walk from `α` to the current node `γ` of the inducing path on which `α` occurs only at the
start and `β` does not occur, together with a constraint `mark` on the mark at `α` of its
first edge. -/
private theorem good_of_tail {C : Set V} {α β : V} (mark : Prop → Prop) :
    ∀ {γ : V} (r : G.Walk γ β), r.AllBi → (∀ v ∈ r.sources, v ∈ G.An {α, β}) →
      α ∉ r.sources → β ∉ r.sources →
      ((∀ p : Prop, p → mark p) ∨
        ((∀ p : Prop, ¬ p → mark p) ∧ ∀ v ∈ r.sources, v ∈ G.An {β})) →
      (∃ (y : V) (s : G.Step α y) (w : G.Walk y γ), w.OpenFrom (G.An C) C s.HeadAtTarget ∧
        α ∉ w.sources ∧ β ∉ w.sources ∧ mark s.HeadAtSource) →
      ∃ (y : V) (s : G.Step α y) (w : G.Walk y β), w.OpenFrom (G.An C) C s.HeadAtTarget ∧
        α ∉ w.sources ∧ β ∉ w.sources ∧ mark s.HeadAtSource
  | _, .nil _, _, _, _, _, _, hg => hg
  | γ, .cons t r, hbi, hAn, hα, hβ, hmark, ⟨y, s, w, hw, hwα, hwβ, hm⟩ => by
    simp only [Walk.sources_cons, List.mem_cons, not_or] at hα hβ
    have hγα : γ ≠ α := Ne.symm hα.1
    have hγβ : γ ≠ β := Ne.symm hβ.1
    have ih := good_of_tail (C := C) mark r hbi.2
      (fun v hv => hAn v (by simp [hv])) hα.2 hβ.2
      (hmark.imp id fun h => ⟨h.1, fun v hv => h.2 v (by simp [hv])⟩)
    by_cases hγC : γ ∈ G.An C
    · refine ih ⟨y, s, w.append (.cons t (.nil _)), ?_, ?_, ?_, hm⟩
      · rw [Walk.openFrom_append, Walk.openFrom_cons, Walk.openFrom_nil]
        exact ⟨hw.interiorFrom, fun _ => hγC,
          fun hn => absurd ⟨hw.lastHead, hbi.1.headAtSource⟩ hn, hbi.1.headAtTarget⟩
      · simpa using ⟨hwα, hα.1⟩
      · simpa using ⟨hwβ, hβ.1⟩
    · rcases hmark with hmk | ⟨hmk, hAnβ⟩
      · obtain ⟨z, hz, hγz⟩ := mem_An.1 (hAn γ (by simp))
        obtain ⟨z', π, hz', hπ, hπα, hπβ⟩ := exists_fwd_to_first hz hγz hγα hγβ
        by_cases hzβ : z' = β
        · subst hzβ
          refine ⟨y, s, w.append π, ?_, ?_, ?_, hm⟩
          · rw [Walk.openFrom_append]
            exact ⟨hw.interiorFrom, openFrom_of_allFwd π _ hπ hγC hw.lastHead⟩
          · simpa using ⟨hwα, hπα⟩
          · simpa using ⟨hwβ, hπβ⟩
        · have hzα : z' = α := hz'.resolve_right hzβ
          subst hzα
          have hlen : 0 < π.length := by
            cases π with
            | nil => exact absurd rfl hγα
            | cons => simp
          have hK : (Walk.cons t (.nil _)).OpenFrom (G.An C) C False := by
            rw [Walk.openFrom_cons, Walk.openFrom_nil]
            exact ⟨fun hc => hc.1.elim, fun _ hC => hγC (G.subset_An C hC),
              hbi.1.headAtTarget⟩
          obtain ⟨y', s', W, hs', hW, hWα, hWβ⟩ := exists_bwd π hπ hlen hπα hπβ hγC
            (.cons t (.nil _)) hK (by simpa using hα.1) (by simpa using hβ.1)
          exact ih ⟨y', s', W, hW, hWα, hWβ, hmk _ hs'⟩
      · obtain ⟨z, hz, hγz⟩ := mem_An.1 (hAnβ γ (by simp))
        obtain rfl : z = β := hz
        rcases exists_fwd_to_target (α := α) hγz hγβ with
          ⟨π, hπ, hπα, hπβ⟩ | ⟨y', hd, π, hγα', hπ, hπα, hπβ⟩
        · refine ⟨y, s, w.append π, ?_, ?_, ?_, hm⟩
          · rw [Walk.openFrom_append]
            exact ⟨hw.interiorFrom, openFrom_of_allFwd π _ hπ hγC hw.lastHead⟩
          · simpa using ⟨hwα, hπα⟩
          · simpa using ⟨hwβ, hπβ⟩
        · refine ⟨y', .fwd hd, π, ?_, hπα, hπβ, hmk _ (by simp)⟩
          exact openFrom_of_allFwd π _ hπ
            (fun hy => hγC (An_of_reflTransGen hγα' (An_of_dir hd hy))) (by simp)

private theorem allBi_of_collFrom {b c : V} (h : Prop) (r : G.Walk b c) (hr : r.CollFrom h)
    (hl : r.LastHead h) : r.AllBi ∧ h := by
  induction r generalizing h with
  | nil _ => exact ⟨trivial, hl⟩
  | cons t r ih =>
    obtain ⟨hbi, ht⟩ := ih _ hr.2 hl
    exact ⟨⟨Step.isBi_of_heads hr.1.2 ht, hbi⟩, hr.1.1⟩

/-- **Proposition 4.5.** Let `ν` be an inducing path from `α` to `β` and let `C ⊆ V \ {α}`. If
`α ≠ β` there is a `μ`-connecting path from `α` to `β` given `C`, and if `α = β` there is a
`μ`-connecting cycle from `α` to `β` given `C`. If `ν` is bidirected or directed, this
`ν`-induced open walk can be chosen endpoint-identical to `ν`. -/
theorem exists_muConnecting_of_isInducing {α β : V} (ν : G.Walk α β) (hν : ν.IsInducing)
    {C : Set V} (hC : α ∉ C) :
    ∃ ω : G.Walk α β, ω.MuConnecting C ∧ (α ≠ β → ω.IsPath) ∧ (α = β → ω.IsCycle) ∧
      (ν.AllBi ∨ ν.IsDirectedInducing → ω.EndpointIdentical ν) := by
  obtain ⟨hlen, hpc, hend, hnc, hAn⟩ := hν
  cases ν with
  | nil => simp at hlen
  | cons s₀ r =>
    obtain ⟨hrbi, hs₀⟩ := allBi_of_collFrom _ r hnc hend
    have hsrc : α ∉ r.sources ∧ β ∉ r.sources := by
      rcases hpc with hp | ⟨rfl, -, hcyc⟩
      · rw [Walk.IsPath, Walk.support_eq_sources_append, Walk.sources_cons, List.cons_append,
          List.nodup_cons] at hp
        refine ⟨fun h => hp.1 (List.mem_append_left _ h), fun h => ?_⟩
        exact (List.nodup_append.1 hp.2).2.2 β h β (by simp) rfl
      · rw [Walk.sources_cons, List.nodup_cons] at hcyc
        exact ⟨hcyc.1, hcyc.1⟩
    let mark : Prop → Prop := fun p =>
      ((Walk.cons s₀ r).AllBi → p) ∧ ((Walk.cons s₀ r).IsDirectedInducing → ¬ p)
    have hmark : (∀ p : Prop, p → mark p) ∨
        ((∀ p : Prop, ¬ p → mark p) ∧ ∀ v ∈ r.sources, v ∈ G.An {β}) := by
      by_cases hd : (Walk.cons s₀ r).IsDirectedInducing
      · exact .inr ⟨fun p hp => ⟨fun hb => absurd hb hd.2.1, fun _ => hp⟩,
          fun v hv => hd.2.2 v (by simpa using hv)⟩
      · exact .inl fun p hp => ⟨fun _ => hp, fun h => absurd h hd⟩
    have hns : ¬ (Walk.cons s₀ r).AllBi → ¬ s₀.HeadAtSource := fun hnb hs =>
      hnb ⟨Step.isBi_of_heads hs hs₀, hrbi⟩
    obtain ⟨y, s, w, hw, hwα, hwβ, hm⟩ := good_of_tail (C := C) mark r hrbi
      (fun v hv => hAn v (by
        rw [Walk.support_eq_sources_append, Walk.sources_cons]
        simp [hv]))
      hsrc.1 hsrc.2 hmark
      ⟨_, s₀, .nil _, Walk.openFrom_nil.2 hs₀, by simp, by simp,
        fun hb => hb.1.headAtSource, fun hd => hns hd.2.1⟩
    obtain ⟨w', h1, h2, h3, -⟩ := Walk.exists_nodup_openFrom _ w _ le_rfl hw
    have hα' : α ∉ w'.sources := fun h => hwα (h3 h)
    have hβ' : β ∉ w'.sources := fun h => hwβ (h3 h)
    refine ⟨.cons s w', (Walk.muConnecting_cons s w').2 ⟨hC, h1⟩, fun hne => ?_, ?_, ?_⟩
    · rw [Walk.IsPath, Walk.support_eq_sources_append, Walk.sources_cons, List.cons_append,
        List.nodup_cons]
      refine ⟨fun h => ?_, List.nodup_append.2 ⟨h2, List.nodup_singleton β, ?_⟩⟩
      · rcases List.mem_append.1 h with h | h
        · exact hα' h
        · exact hne (by simpa using h)
      · intro a ha b hb hab
        obtain rfl : b = β := by simpa using hb
        exact hβ' (hab ▸ ha)
    · rintro rfl
      exact ⟨rfl, by simp, by
        rw [Walk.sources_cons]
        exact List.nodup_cons.2 ⟨hα', h2⟩⟩
    · intro hcase
      refine ⟨?_, ?_⟩
      · change s.HeadAtSource ↔ s₀.HeadAtSource
        rcases hcase with hb | hd
        · exact ⟨fun _ => hb.1.headAtSource, fun _ => hm.1 hb⟩
        · exact ⟨fun hs => absurd hs (hm.2 hd), fun hs => absurd hs (hns hd.2.1)⟩
      · change w'.LastHead s.HeadAtTarget ↔ r.LastHead s₀.HeadAtTarget
        exact ⟨fun _ => hend, fun _ => h1.lastHead⟩

/-- **Corollary 4.6**, first form. If there is an inducing path from `α` to `β`, then `β` is
not `μ`-separated from `α` given `C` for any `C ⊆ V \ {α}`. -/
theorem not_muSep_of_isInducing {α β : V} (ν : G.Walk α β) (hν : ν.IsInducing) {C : Set V}
    (hC : α ∉ C) : ¬ G.MuSep {α} {β} C := by
  obtain ⟨ω, hω, -⟩ := exists_muConnecting_of_isInducing ν hν hC
  exact fun hsep => muSep_iff.1 hsep α rfl β rfl ω hω

/-- **Corollary 4.6.** If there is an inducing path from `α` to `β` in `G`, then
`α ∈ u(β, I(G))`. -/
theorem mem_u_of_isInducing {α β : V} (ν : G.Walk α β) (hν : ν.IsInducing) :
    α ∈ G.indepModel.u β := by
  rw [IndepModel.mem_u, IndepModel.separable_iff]
  rintro ⟨C, hC, hsep⟩
  exact not_muSep_of_isInducing ν hν hC (mem_indepModel.1 hsep)

/-- For a bidirected or directed inducing path `ν` from `α` to `β` and any `C`, there is an
endpoint-identical walk from `α` to `β` whose non-endpoint nodes satisfy the conditions of an
open walk given `C`. -/
private theorem exists_segment_of_isInducing {α β : V} (ν : G.Walk α β) (hν : ν.IsInducing)
    (hcase : ν.AllBi ∨ ν.IsDirectedInducing) (C : Set V) :
    ∃ (y : V) (s : G.Step α y) (w : G.Walk y β), w.InteriorFrom (G.An C) C s.HeadAtTarget ∧
      (s.HeadAtSource ↔ ν.HeadAtStart) ∧ w.LastHead s.HeadAtTarget := by
  obtain ⟨ω, hω, hp, hc, he⟩ :=
    exists_muConnecting_of_isInducing ν hν (C := C \ {α}) fun h => h.2 rfl
  have he := he hcase
  cases ω with
  | nil => exact (Walk.not_muConnecting_nil hω).elim
  | cons s w =>
    rw [Walk.muConnecting_cons] at hω
    have hα : α ∉ w.sources := by
      by_cases hαβ : α = β
      · have h := (hc hαβ).2.2
        rw [Walk.sources_cons, List.nodup_cons] at h
        exact h.1
      · have h := hp hαβ
        rw [Walk.IsPath, Walk.support_eq_sources_append, Walk.sources_cons, List.cons_append,
          List.nodup_cons] at h
        exact fun hmem => h.1 (List.mem_append_left _ hmem)
    exact ⟨_, s, w, Walk.interiorFrom_of_openFrom_diff hω.2 hα, he.1, hω.2.lastHead⟩

/-- **Proposition 4.7.** If there exists a bidirected inducing path from `α` to `β` in `G`,
then adding `α ↔ β` to `G` does not change the independence model. -/
theorem indepModel_addBi_of_isInducing {α β : V} (ν : G.Walk α β) (hν : ν.IsInducing)
    (hbi : ν.AllBi) : (G.addBi α β).indepModel = G.indepModel := by
  refine indepModel_eq_of_segments (fun a b h => addBi_dir_iff.2 h)
    (fun a b h => addBi_bi_iff.2 (.inl h)) (G.An_addBi α β) fun C a b T => ?_
  obtain ⟨y, s, w, hw, hs, hl⟩ := exists_segment_of_isInducing ν hν (.inl hbi) C
  have hstart : ν.HeadAtStart := by
    cases ν with
    | nil => exact absurd hν.1 (by simp)
    | cons s₀ r => exact hbi.1.headAtSource
  cases T with
  | fwd h =>
    exact ⟨b, .fwd (addBi_dir_iff.1 h), .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
      by simp [Walk.LastHead]⟩
  | bwd h =>
    exact ⟨b, .bwd (addBi_dir_iff.1 h), .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
      by simp [Walk.LastHead]⟩
  | bi h =>
    rcases addBi_bi_iff.1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b, .bi h, .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
        by simp [Walk.LastHead]⟩
    · exact ⟨y, s, w, hw, by simp [hs, hstart], by simp [hl]⟩
    · obtain ⟨x, r, K', h1, h2, h3⟩ := Walk.exists_reverse_interiorFrom s w (.nil _) hw
        (Walk.interiorFrom_nil.2 trivial)
      exact ⟨x, r, K', h1, by simp [h2, hl], by simp [h3, Walk.LastHead, hs, hstart]⟩

/-- A directed inducing path from `α` to `β` starts with a tail at `α`, and `α` is an ancestor
of `β`. -/
private theorem reflTransGen_of_isDirectedInducing {α β : V} (ν : G.Walk α β)
    (hν : ν.IsDirectedInducing) : Relation.ReflTransGen G.dir α β ∧ ¬ ν.HeadAtStart := by
  obtain ⟨⟨hlen, hpc, hend, hnc, hAn⟩, hnb, hAnβ⟩ := hν
  cases ν with
  | nil => simp at hlen
  | @cons _ γ₁ _ s₀ r =>
    obtain ⟨hrbi, hs₀⟩ := allBi_of_collFrom _ r hnc hend
    have hns : ¬ s₀.HeadAtSource := fun hs => hnb ⟨Step.isBi_of_heads hs hs₀, hrbi⟩
    refine ⟨?_, hns⟩
    have hd := s₀.dir_of_not_headAtSource hns
    cases r with
    | nil => exact .single hd
    | cons t r' =>
      obtain ⟨c, hc, hchain⟩ := mem_An.1 (hAnβ γ₁ (by simp))
      obtain rfl : c = β := hc
      exact .head hd hchain

/-- **Proposition 4.8.** If there exists a directed inducing path from `α` to `β` in `G`, then
adding `α → β` to `G` does not change the independence model. -/
theorem indepModel_addDir_of_isDirectedInducing {α β : V} (ν : G.Walk α β)
    (hν : ν.IsDirectedInducing) : (G.addDir α β).indepModel = G.indepModel := by
  obtain ⟨hchain, hstart⟩ := reflTransGen_of_isDirectedInducing ν hν
  refine indepModel_eq_of_segments (fun a b h => addDir_dir_iff.2 (.inl h))
    (fun a b h => addDir_bi_iff.2 h) (An_addDir_of_reflTransGen hchain) fun C a b T => ?_
  obtain ⟨y, s, w, hw, hs, hl⟩ := exists_segment_of_isInducing ν hν.1 (.inr hν) C
  cases T with
  | fwd h =>
    rcases addDir_dir_iff.1 h with h | ⟨rfl, rfl⟩
    · exact ⟨b, .fwd h, .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
        by simp [Walk.LastHead]⟩
    · exact ⟨y, s, w, hw, by simp [hs, hstart], by simp [hl]⟩
  | bwd h =>
    rcases addDir_dir_iff.1 h with h | ⟨rfl, rfl⟩
    · exact ⟨b, .bwd h, .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
        by simp [Walk.LastHead]⟩
    · obtain ⟨x, r, K', h1, h2, h3⟩ := Walk.exists_reverse_interiorFrom s w (.nil _) hw
        (Walk.interiorFrom_nil.2 trivial)
      exact ⟨x, r, K', h1, by simp [h2, hl], by simp [h3, Walk.LastHead, hs, hstart]⟩
  | bi h =>
    exact ⟨b, .bi (addDir_bi_iff.1 h), .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
      by simp [Walk.LastHead]⟩

/-- `γ` is directedly collider-connected to `β` (Section 4.1): there is a nontrivial walk
between `γ` and `β` on which every non-endpoint node is a collider and which has a head at
`β`. -/
def DirCollConn (G : DMG V) (γ β : V) : Prop :=
  ∃ w : G.Walk γ β, 0 < w.length ∧ w.NoNoncolliders ∧ w.HeadAtEnd

/-- The set `D(α, β)` of Definition 4.9: the nodes of `An(α, β)` that are directedly
collider-connected to `β`, except `α`. -/
def D (G : DMG V) (α β : V) : Set V := {γ | γ ∈ G.An {α, β} ∧ G.DirCollConn γ β} \ {α}

theorem mem_D {α β γ : V} :
    γ ∈ G.D α β ↔ (γ ∈ G.An {α, β} ∧ G.DirCollConn γ β) ∧ γ ≠ α := Iff.rfl

theorem Walk.allBi_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).AllBi ↔ p.AllBi ∧ q.AllBi := by
  induction p with
  | nil _ => simp [Walk.AllBi]
  | cons t p ih => simp [Walk.AllBi, ih, and_assoc]

private theorem collFrom_of_allBi {b c : V} (h : Prop) (r : G.Walk b c) (hr : r.AllBi)
    (hh : h) : r.CollFrom h ∧ r.LastHead h := by
  induction r generalizing h with
  | nil _ => exact ⟨trivial, hh⟩
  | cons t r ih =>
    obtain ⟨h1, h2⟩ := ih _ hr.2 hr.1.headAtTarget
    exact ⟨⟨⟨hh, hr.1.headAtSource⟩, h1⟩, h2⟩

/-- Splitting a walk at the first node `v` at which one of its edges starts. -/
private theorem exists_first_split {c e v : V} (w : G.Walk c e) (hv : v ∈ w.sources) :
    ∃ (p : G.Walk c v) (y : V) (t : G.Step v y) (q : G.Walk y e),
      w = p.append (.cons t q) ∧ v ∉ p.sources := by
  induction w with
  | nil _ => simp at hv
  | @cons c d e t w ih =>
    rw [Walk.sources_cons, List.mem_cons] at hv
    by_cases hvc : v = c
    · subst hvc
      exact ⟨.nil _, _, t, w, by simp, by simp⟩
    · obtain ⟨p, y, t', q, rfl, hp⟩ := ih (hv.resolve_left hvc)
      exact ⟨.cons t p, y, t', q, by simp, by simpa using ⟨hvc, hp⟩⟩

/-- Splitting a walk at the last node `v` at which one of its edges starts. -/
private theorem exists_last_split {c e v : V} (w : G.Walk c e) (hv : v ∈ w.sources) :
    ∃ (p : G.Walk c v) (y : V) (t : G.Step v y) (q : G.Walk y e),
      w = p.append (.cons t q) ∧ v ∉ q.sources := by
  induction w with
  | nil _ => simp at hv
  | @cons c d e t w ih =>
    by_cases hvw : v ∈ w.sources
    · obtain ⟨p, y, t', q, rfl, hq⟩ := ih hvw
      exact ⟨.cons t p, y, t', q, by simp, hq⟩
    · rw [Walk.sources_cons, List.mem_cons] at hv
      obtain rfl : v = c := hv.resolve_right hvw
      exact ⟨.nil _, _, t, w, by simp, hvw⟩

/-- A walk of bidirected edges can be shortened to one on which no node occurs twice as the
starting node of an edge. -/
private theorem exists_nodup_allBi (n : ℕ) :
    ∀ {x z : V} (r : G.Walk x z), r.length ≤ n → r.AllBi →
      ∃ r' : G.Walk x z, r'.AllBi ∧ r'.sources.Nodup ∧ r'.sources ⊆ r.sources := by
  induction n with
  | zero =>
    intro x z r hlen hr
    cases r with
    | nil => exact ⟨.nil _, trivial, by simp, by simp⟩
    | cons t r => simp at hlen
  | succ n ih =>
    intro x z r hlen hr
    cases r with
    | nil => exact ⟨.nil _, trivial, by simp, by simp⟩
    | cons t r =>
      by_cases hx : x ∈ r.sources
      · obtain ⟨p, y, t', q, rfl, -⟩ := exists_first_split r hx
        have hlen' : (Walk.cons t' q).length ≤ n := by
          simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
          omega
        obtain ⟨r', h1, h2, h3⟩ := ih (.cons t' q) hlen' ((Walk.allBi_append p _).1 hr.2).2
        refine ⟨r', h1, h2, List.Subset.trans h3 ?_⟩
        simp only [Walk.sources_cons, Walk.sources_append]
        exact List.subset_cons_of_subset _ (List.subset_append_right _ _)
      · have hlen' : r.length ≤ n := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨r', h1, h2, h3⟩ := ih r hlen' hr.2
        refine ⟨.cons t r', ⟨hr.1, h1⟩, ?_, ?_⟩
        · rw [Walk.sources_cons, List.nodup_cons]
          exact ⟨fun hm => hx (h3 hm), h2⟩
        · simp only [Walk.sources_cons]
          exact List.cons_subset_cons _ h3

private theorem nodup_support_cons {α β y : V} (s : G.Step α y) (r : G.Walk y β)
    (hαβ : α ≠ β) (hα : α ∉ r.sources) (hβ : β ∉ r.sources) (hr : r.sources.Nodup) :
    (Walk.cons s r).support.Nodup := by
  rw [Walk.support_eq_sources_append, Walk.sources_cons, List.cons_append, List.nodup_cons]
  refine ⟨fun h => ?_, List.nodup_append.2 ⟨hr, List.nodup_singleton β, ?_⟩⟩
  · rcases List.mem_append.1 h with h | h
    · exact hα h
    · exact hαβ (by simpa using h)
  · intro a ha b hb hab
    obtain rfl : b = β := by simpa using hb
    exact hβ (hab ▸ ha)

/-- A nontrivial walk from `α` to `β` with a head at `β`, without noncolliders and with all
nodes in `An(α, β)` can be shortened to an inducing path from `α` to `β`. -/
private theorem exists_isInducing_of_collider_walk {α β : V} (w : G.Walk α β)
    (hlen : 0 < w.length) (hnc : w.NoNoncolliders) (hend : w.HeadAtEnd)
    (hAn : ∀ v ∈ w.support, v ∈ G.An {α, β}) : ∃ ν : G.Walk α β, ν.IsInducing := by
  cases w with
  | nil => simp at hlen
  | cons s r =>
    obtain ⟨hrbi, hs⟩ := allBi_of_collFrom _ r hnc hend
    have hP : ∀ v ∈ r.sources, v ∈ G.An {α, β} := fun v hv => hAn v (by
      rw [Walk.support_eq_sources_append, Walk.sources_cons]
      simp [hv])
    -- cut at the first occurrence of `β`
    obtain ⟨y₁, s₁, r₁, hs₁, hb₁, hP₁, hβ₁⟩ : ∃ (y : V) (s₁ : G.Step α y) (r₁ : G.Walk y β),
        s₁.HeadAtTarget ∧ r₁.AllBi ∧ (∀ v ∈ r₁.sources, v ∈ G.An {α, β}) ∧
          β ∉ r₁.sources := by
      by_cases hβ : β ∈ r.sources
      · obtain ⟨p, y, t, q, rfl, hp⟩ := exists_first_split r hβ
        exact ⟨_, s, p, hs, ((Walk.allBi_append p _).1 hrbi).1,
          fun v hv => hP v (by simp [hv]), hp⟩
      · exact ⟨_, s, r, hs, hrbi, hP, hβ⟩
    -- start from the last occurrence of `α`
    obtain ⟨y₂, s₂, r₂, hs₂, hb₂, hP₂, hβ₂, hα₂⟩ : ∃ (y : V) (s₂ : G.Step α y)
        (r₂ : G.Walk y β), s₂.HeadAtTarget ∧ r₂.AllBi ∧
          (∀ v ∈ r₂.sources, v ∈ G.An {α, β}) ∧ β ∉ r₂.sources ∧ α ∉ r₂.sources := by
      by_cases hα : α ∈ r₁.sources
      · obtain ⟨p, y, t, q, rfl, hq⟩ := exists_last_split r₁ hα
        have hbq := ((Walk.allBi_append p _).1 hb₁).2
        exact ⟨_, t, q, hbq.1.headAtTarget, hbq.2, fun v hv => hP₁ v (by simp [hv]),
          fun h => hβ₁ (by simp [h]), hq⟩
      · exact ⟨_, s₁, r₁, hs₁, hb₁, hP₁, hβ₁, hα⟩
    -- remove the remaining repetitions
    obtain ⟨r₃, hb₃, hnd₃, hsub₃⟩ := exists_nodup_allBi _ r₂ le_rfl hb₂
    have hα₃ : α ∉ r₃.sources := fun h => hα₂ (hsub₃ h)
    have hβ₃ : β ∉ r₃.sources := fun h => hβ₂ (hsub₃ h)
    obtain ⟨hc₃, hl₃⟩ := collFrom_of_allBi _ r₃ hb₃ hs₂
    refine ⟨.cons s₂ r₃, by simp, ?_, hl₃, hc₃, fun v hv => ?_⟩
    · by_cases hαβ : α = β
      · exact .inr ⟨hαβ, by simp, by
          rw [Walk.sources_cons]
          exact List.nodup_cons.2 ⟨hα₃, hnd₃⟩⟩
      · exact .inl (nodup_support_cons s₂ r₃ hαβ hα₃ hβ₃ hnd₃)
    · rw [Walk.support_eq_sources_append, Walk.sources_cons] at hv
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | hv | rfl
      · exact G.subset_An _ (Or.inl rfl)
      · exact hP₂ v (hsub₃ hv)
      · exact G.subset_An _ (Or.inr rfl)

/-- Along a walk whose non-endpoint nodes satisfy the conditions of an open walk given `C`, a
node that is entered with a head is an ancestor of `C` or of the final node. -/
theorem mem_An_of_interiorFrom {C : Set V} {b c : V} (h : Prop) (w : G.Walk b c)
    (hw : w.InteriorFrom (G.An C) C h) (hh : h) : b ∈ G.An (C ∪ {c}) := by
  induction w generalizing h with
  | nil _ => exact G.subset_An _ (Or.inr rfl)
  | cons t w ih =>
    rw [Walk.interiorFrom_cons] at hw
    by_cases ht : t.HeadAtSource
    · exact G.An_mono Set.subset_union_left (hw.1 ⟨hh, ht⟩)
    · exact An_of_dir (t.dir_of_not_headAtSource ht)
        (ih _ hw.2.2 (t.headAtTarget_of_not_headAtSource ht))

/-- Every node of a walk whose non-endpoint nodes satisfy the conditions of an open walk given
`C` is an ancestor of `C` or of an endpoint. -/
theorem support_subset_An_of_interiorFrom {C : Set V} {a b c : V} (h : Prop)
    (w : G.Walk b c) (hw : w.InteriorFrom (G.An C) C h) (hb : b ∈ G.An (C ∪ {a, c})) :
    ∀ v ∈ w.support, v ∈ G.An (C ∪ {a, c}) := by
  induction w generalizing h with
  | nil _ =>
    intro v hv
    obtain rfl : v = _ := by simpa using hv
    exact hb
  | @cons b b' c t w ih =>
    intro v hv
    rw [Walk.interiorFrom_cons] at hw
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hb
    · refine ih _ hw.2.2 ?_ v hv
      by_cases ht : t.HeadAtTarget
      · exact G.An_mono (Set.union_subset_union_right C fun x hx => Or.inr hx)
          (mem_An_of_interiorFrom _ w hw.2.2 ht)
      · exact An_of_dir (t.dir_of_not_headAtTarget ht) hb

/-- The index `j` in the proof of Proposition 4.10. Let `γ_i ∼ ⋯ ∼ γ_m ∗→ β` be a final
segment of a walk `ω` with a head at `β`, given by its first edge `t` and the remainder `w`.
As `ω` has a head at `β`, the node `γ_i` is directedly collider-connected to `β` along `ω`
exactly when `γ_{i+1}, …, γ_m` are colliders. One of the following holds.

* Every node `γ_i, …, γ_m` is in `An(α, β)` and is directedly collider-connected to `β` along
  `ω`.
* The largest index `j ≥ i` for which this fails is `j = m`, and then `γ_m ∉ An(α, β)`, as
  `γ_m` is always directedly collider-connected to `β` along `ω`.
* The largest index `j ≥ i` for which this fails satisfies `j < m`: the segment is
  `γ_i ∼ ⋯ ∼ γ_j ∼ γ_{j+1} ∼ ⋯ ∗→ β` (the walk `P` from `γ_i` to `γ_j`, the edge `t'` and
  the final segment from `γ_{j+1}` given by `t''` and `w''`). -/
private theorem allGood_or_exists_last_bad {α β : V} :
    ∀ {x y : V} (t : G.Step x y) (w : G.Walk y β),
      ((∀ v ∈ (Walk.cons t w).support, v ∈ G.An {α, β}) ∧ w.CollFrom t.HeadAtTarget) ∨
      (∃ (x' : V) (P : G.Walk x x') (t' : G.Step x' β),
        Walk.cons t w = P.append (.cons t' (.nil β)) ∧ x' ∉ G.An {α, β}) ∨
      (∃ (x' y' z' : V) (P : G.Walk x x') (t' : G.Step x' y') (t'' : G.Step y' z')
        (w'' : G.Walk z' β), Walk.cons t w = P.append (.cons t' (.cons t'' w'')) ∧
          ¬ (x' ∈ G.An {α, β} ∧ (Walk.cons t'' w'').CollFrom t'.HeadAtTarget) ∧
          (∀ v ∈ (Walk.cons t'' w'').support, v ∈ G.An {α, β}) ∧
          w''.CollFrom t''.HeadAtTarget)
  | x, _, t, .nil _ => by
    by_cases hx : x ∈ G.An {α, β}
    · refine .inl ⟨fun v hv => ?_, Walk.collFrom_nil.2 trivial⟩
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with hv | hv
      · exact hv ▸ hx
      · obtain rfl : v = β := by simpa using hv
        exact G.subset_An _ (Or.inr rfl)
    · exact .inr (.inl ⟨x, .nil _, t, (Walk.nil_append _).symm, hx⟩)
  | x, y, t, .cons t'' w'' => by
    rcases allGood_or_exists_last_bad (α := α) t'' w'' with
      hgood | ⟨x', P, t', hP, hx'⟩ | ⟨x', y', z', P, t', t₂, w₂, hP, hbad, hsupp, hcoll⟩
    · by_cases hx : x ∈ G.An {α, β} ∧ (Walk.cons t'' w'').CollFrom t.HeadAtTarget
      · refine .inl ⟨fun v hv => ?_, hx.2⟩
        rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with hv | hv
        · exact hv ▸ hx.1
        · exact hgood.1 v hv
      · exact .inr (.inr ⟨x, y, _, .nil _, t, t'', w'', (Walk.nil_append _).symm, hx,
          hgood.1, hgood.2⟩)
    · exact .inr (.inl ⟨x', .cons t P, t', by rw [Walk.cons_append, hP], hx'⟩)
    · exact .inr (.inr ⟨x', y', z', .cons t P, t', t₂, w₂, by rw [Walk.cons_append, hP],
        hbad, hsupp, hcoll⟩)

/-- The second case in the proof of Proposition 4.10: if `γ_0 ∈ S` and `γ_j ∉ S`, where `S`
is a set containing the parents of its nodes (below `S = An(α, β)`), then there is some
`k ∈ {1, …, j}` such that `γ_k ∉ S` and `γ_k` is a collider, when the edge following `γ_j` has
a head at `γ_j`. This is found by following the walk backwards from `γ_j` as long as the edges
have a tail at the node `γ_k ∉ S` that is left, in which case `γ_{k-1} ∉ S`.

The statement is the contrapositive for the walk `P` from `γ_0` to `γ_j`: if every collider
among `γ_1, …, γ_{j-1}` is in `D ⊆ S`, then the last edge of `P` has a head at `γ_j`. -/
private theorem lastHead_of_notMem {S D C : Set V}
    (hS : ∀ u v : V, G.dir u v → v ∈ S → u ∈ S) (hD : D ⊆ S) :
    ∀ {a x : V} (P : G.Walk a x) (h : Prop), P.InteriorFrom D C h → (a ∈ S ∨ h) → x ∉ S →
      P.LastHead h
  | _, _, .nil _, _, _, ha, hx => ha.resolve_left hx
  | a, _, .cons t P, h, hP, ha, hx => by
    rw [Walk.interiorFrom_cons] at hP
    change P.LastHead t.HeadAtTarget
    refine lastHead_of_notMem hS hD P _ hP.2.2 ?_ hx
    by_cases ht : t.HeadAtTarget
    · exact .inr ht
    · have hts : t.HeadAtSource := by
        cases t with
        | fwd _ => simp at ht
        | bwd _ => simp
        | bi _ => simp
      have haS : a ∈ S := ha.elim id fun hh => hD (hP.1 ⟨hh, hts⟩)
      exact .inl (hS _ _ (t.dir_of_not_headAtTarget ht) haS)

/-- **Proposition 4.10.** If there is no inducing path from `α` to `β` in `G`, then `β` is
separated from `α` by `D(α, β)`.

The proof follows the source. Let `ω` be a walk `α = γ_0 ∼ γ_1 ∼ ⋯ ∼ γ_m ∗→ β` with a head at
`β`. If every `γ_i` is directedly collider-connected to `β` along `ω` and in `An(α, β)`, then
`ω` can be shortened to an inducing path from `α` to `β`
(`exists_isInducing_of_collider_walk`). Otherwise let `j` be the largest index for which this
fails (`allGood_or_exists_last_bad`). If `γ_j` is not directedly collider-connected to `β`
along `ω`, then `γ_{j+1}` is a noncollider and `ω` is closed in `γ_{j+1} ∈ D(α, β)`. If
`γ_j ∉ An(α, β)`, then `ω` is closed in a collider `γ_k ∉ An(α, β)` with `k ∈ {1, …, j}`
(`lastHead_of_notMem`). -/
theorem muSep_D_of_not_isInducing {α β : V} (h : ¬ ∃ ν : G.Walk α β, ν.IsInducing) :
    G.MuSep {α} {β} (G.D α β) := by
  rw [muSep_iff]
  intro a ha b hb ω hω
  obtain rfl : α = a := (ha : a = α).symm
  obtain rfl : β = b := (hb : b = β).symm
  cases ω with
  | nil => exact Walk.not_muConnecting_nil hω
  | @cons _ y _ s w =>
    rw [Walk.muConnecting_cons] at hω
    have hend : w.LastHead s.HeadAtTarget := hω.2.lastHead
    have hopen : (Walk.cons s w).OpenFrom (G.An (G.D α β)) (G.D α β) False :=
      (Walk.openFrom_cons s w).2 ⟨fun hh => hh.1.elim, fun _ => hω.1, hω.2⟩
    have hDS : G.An (G.D α β) ⊆ G.An {α, β} :=
      An_subset_An_of_subset_An fun v hv => (mem_D.1 hv).1.1
    -- the case `γ_j ∉ An(α, β)`, where `γ_{j+1} ∈ An(α, β)` or `j = m`
    have case2 : ∀ {x' y' : V} (P : G.Walk α x') (t' : G.Step x' y') (rest : G.Walk y' β),
        Walk.cons s w = P.append (.cons t' rest) → x' ∉ G.An {α, β} → y' ∈ G.An {α, β} →
        False := by
      intro x' y' P t' rest hsplit hx' hy'
      rw [hsplit, Walk.openFrom_append, Walk.openFrom_cons] at hopen
      have hts : t'.HeadAtSource := by
        by_contra hn
        exact hx' (An_of_dir (t'.dir_of_not_headAtSource hn) hy')
      have hl := lastHead_of_notMem (fun u v huv hv => An_of_dir huv hv) hDS P False hopen.1
        (.inl (G.subset_An _ (Or.inl rfl))) hx'
      exact hx' (hDS (hopen.2.1 ⟨hl, hts⟩))
    rcases allGood_or_exists_last_bad (α := α) s w with
      ⟨hsupp, hcoll⟩ | ⟨x', P, t', hsplit, hx'⟩ |
        ⟨x', y', z', P, t', t'', w'', hsplit, hbad, hsupp, hcoll⟩
    · -- there must exist an index `i` as in the source
      exact h (exists_isInducing_of_collider_walk (.cons s w) (by simp) hcoll hend hsupp)
    · -- `j = m`
      exact case2 P t' (.nil _) hsplit hx' (G.subset_An _ (Or.inr rfl))
    · have hy' : y' ∈ G.An {α, β} := hsupp y' (by
        rw [Walk.support_cons]
        exact List.mem_cons_self)
      by_cases hx' : x' ∈ G.An {α, β}
      · -- `γ_j` is not directedly collider-connected to `β` along `ω`
        have hend' : w''.LastHead t''.HeadAtTarget := by
          have hlast : (Walk.cons s w).LastHead False := hend
          rw [hsplit, Walk.lastHead_append_walk] at hlast
          exact hlast
        have hnc : ¬ (t'.HeadAtTarget ∧ t''.HeadAtSource) := fun hc =>
          hbad ⟨hx', (Walk.collFrom_cons t'' w'').2 ⟨hc, hcoll⟩⟩
        have hyα : y' ≠ α := by
          intro hyα
          subst hyα
          exact h (exists_isInducing_of_collider_walk (.cons t'' w'') (by simp) hcoll hend'
            hsupp)
        have hyD : y' ∈ G.D α β := mem_D.2 ⟨⟨hy', .cons t'' w'', by simp, hcoll, hend'⟩, hyα⟩
        rw [hsplit, Walk.openFrom_append, Walk.openFrom_cons, Walk.openFrom_cons] at hopen
        exact hopen.2.2.2.2.1 hnc hyD
      · exact case2 P t' (.cons t'' w'') hsplit hx' hy'

/-- A walk of bidirected edges can be transferred to any graph containing its edges. -/
theorem Walk.exists_map_allBi {G G' : DMG V} (hb : ∀ a b : V, G.bi a b → G'.bi a b) {x z : V}
    (r : G.Walk x z) (hr : r.AllBi) :
    ∃ r' : G'.Walk x z, r'.AllBi ∧ r'.sources = r.sources ∧ r'.length = r.length := by
  induction r with
  | nil _ => exact ⟨.nil _, trivial, by simp, by simp⟩
  | cons t r ih =>
    obtain ⟨r', h1, h2, h3⟩ := ih hr.2
    cases t with
    | fwd h => exact hr.1.elim
    | bwd h => exact hr.1.elim
    | bi h => exact ⟨.cons (.bi (hb _ _ h)) r', ⟨trivial, h1⟩, by simp [h2], by simp [h3]⟩

/-- A walk `α ∗→ γ₁ ↔ ⋯ ↔ β` on which no node is repeated, except that possibly `α = β`, and
whose non-endpoint nodes are in `An(α, β)`, is an inducing path from `α` to `β`. -/
theorem Walk.isInducing_cons_of_allBi {α β γ₁ : V} (s : G.Step α γ₁) (hs : s.HeadAtTarget)
    (r : G.Walk γ₁ β) (hr : r.AllBi) (hα : α ∉ r.sources) (hβ : β ∉ r.sources)
    (hnd : r.sources.Nodup) (hAn : ∀ v ∈ r.sources, v ∈ G.An {α, β}) :
    (Walk.cons s r).IsInducing := by
  obtain ⟨hc, hl⟩ := collFrom_of_allBi _ r hr hs
  refine ⟨by simp, ?_, hl, hc, fun v hv => ?_⟩
  · by_cases hαβ : α = β
    · exact .inr ⟨hαβ, by simp, by
        rw [Walk.sources_cons]
        exact List.nodup_cons.2 ⟨hα, hnd⟩⟩
    · exact .inl (nodup_support_cons s r hαβ hα hβ hnd)
  · rw [Walk.support_eq_sources_append, Walk.sources_cons] at hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact G.subset_An _ (Or.inl rfl)
    · exact hAn v hv
    · exact G.subset_An _ (Or.inr rfl)

/-- A walk `α → γ₁ ↔ ⋯ ↔ β` on which no node is repeated, except that possibly `α = β`, and
whose non-endpoint nodes are in `An(β)`, is a directed inducing path from `α` to `β`. -/
theorem Walk.isDirectedInducing_cons_of_allBi {α β γ₁ : V} (hd : G.dir α γ₁)
    (r : G.Walk γ₁ β) (hr : r.AllBi) (hα : α ∉ r.sources) (hβ : β ∉ r.sources)
    (hnd : r.sources.Nodup) (hAn : ∀ v ∈ r.sources, v ∈ G.An {β}) :
    (Walk.cons (.fwd hd) r).IsDirectedInducing :=
  ⟨Walk.isInducing_cons_of_allBi _ (by simp) r hr hα hβ hnd
      (fun v hv => G.An_mono (fun x hx => Or.inr hx) (hAn v hv)),
    fun h => h.1, fun v hv => hAn v (by simpa using hv)⟩

/-- An inducing path from `α` to `β` that is not bidirected has the form
`α → γ₁ ↔ ⋯ ↔ β`. -/
theorem Walk.exists_of_isInducing_of_not_allBi {α β : V} (ν : G.Walk α β)
    (hν : ν.IsInducing) (hnb : ¬ ν.AllBi) :
    ∃ (γ₁ : V) (hd : G.dir α γ₁) (r : G.Walk γ₁ β), ν = .cons (.fwd hd) r ∧ r.AllBi ∧
      α ∉ r.sources ∧ β ∉ r.sources ∧ r.sources.Nodup ∧
      ∀ v ∈ r.sources, v ∈ G.An {α, β} := by
  obtain ⟨hlen, hpc, hend, hnc, hAn⟩ := hν
  cases ν with
  | nil => simp at hlen
  | cons s₀ r =>
    obtain ⟨hrbi, hs₀⟩ := allBi_of_collFrom _ r hnc hend
    have hns : ¬ s₀.HeadAtSource := fun hs => hnb ⟨Step.isBi_of_heads hs hs₀, hrbi⟩
    have hsrc : α ∉ r.sources ∧ β ∉ r.sources ∧ r.sources.Nodup := by
      rcases hpc with hp | ⟨rfl, -, hcyc⟩
      · rw [Walk.IsPath, Walk.support_eq_sources_append, Walk.sources_cons, List.cons_append,
          List.nodup_cons] at hp
        have hnd := List.nodup_append.1 hp.2
        exact ⟨fun h => hp.1 (List.mem_append_left _ h),
          fun h => hnd.2.2 β h β (by simp) rfl, hnd.1⟩
      · rw [Walk.sources_cons, List.nodup_cons] at hcyc
        exact ⟨hcyc.1, hcyc.1, hcyc.2⟩
    cases s₀ with
    | fwd hd =>
      exact ⟨_, hd, r, rfl, hrbi, hsrc.1, hsrc.2.1, hsrc.2.2, fun v hv => hAn v (by
        rw [Walk.support_eq_sources_append, Walk.sources_cons]
        simp [hv])⟩
    | bwd hd => simp at hs₀
    | bi hb => exact absurd (by simp) hns

/-- A bidirected inducing path can be transferred to any supergraph. -/
theorem Walk.exists_isInducing_allBi_of_le {G G' : DMG V}
    (hd : ∀ a b : V, G.dir a b → G'.dir a b) (hb : ∀ a b : V, G.bi a b → G'.bi a b)
    {α β : V} (ν : G.Walk α β) (hν : ν.IsInducing) (hbi : ν.AllBi) :
    ∃ ν' : G'.Walk α β, ν'.IsInducing ∧ ν'.AllBi := by
  obtain ⟨ν', h1, h2, h3⟩ := Walk.exists_map_allBi hb ν hbi
  obtain ⟨hlen, hpc, -, -, hAn⟩ := hν
  have hsupp : ν'.support = ν.support := by
    rw [Walk.support_eq_sources_append, Walk.support_eq_sources_append, h2]
  have hne : ν'.HeadAtEnd ∧ ν'.NoNoncolliders := by
    cases ν' with
    | nil =>
      rw [Walk.length_nil] at h3
      omega
    | cons s r =>
      obtain ⟨hc, hl⟩ := collFrom_of_allBi _ r h1.2 h1.1.headAtTarget
      exact ⟨hl, hc⟩
  refine ⟨ν', ⟨by omega, ?_, hne.1, hne.2,
    fun v hv => An_subset_of_le hd _ (hAn v (hsupp ▸ hv))⟩, h1⟩
  rcases hpc with hp | ⟨h, hl, hs⟩
  · exact .inl (by
      rw [Walk.IsPath, hsupp]
      exact hp)
  · exact .inr ⟨h, by omega, by
      rw [h2]
      exact hs⟩

theorem Step.IsBi.reverse {a b : V} {s : G.Step a b} (h : s.IsBi) : s.reverse.IsBi := by
  cases s with
  | fwd _ => exact h.elim
  | bwd _ => exact h.elim
  | bi hb =>
    rw [Step.reverse_bi]
    trivial

private theorem exists_reverse_allBi_aux :
    ∀ {x z : V} (r : G.Walk x z), r.AllBi → ∀ {a : V} (K : G.Walk x a), K.AllBi →
      ∃ r' : G.Walk z a, r'.AllBi ∧ ∀ v, v ∈ r'.support ↔ (v ∈ r.support ∨ v ∈ K.support)
  | _, _, .nil _, _, _, K, hK =>
    ⟨K, hK, fun v => ⟨Or.inr, fun h => h.elim
      (fun hv => by
        obtain rfl : v = _ := by simpa using hv
        exact K.start_mem_support) id⟩⟩
  | x, _, .cons t r, hr, _, K, hK => by
    obtain ⟨r', h1, h2⟩ := exists_reverse_allBi_aux r hr.2 (.cons t.reverse K)
      ⟨hr.1.reverse, hK⟩
    refine ⟨r', h1, fun v => ?_⟩
    rw [h2, Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inr (h ▸ r.start_mem_support))
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inr (h ▸ K.start_mem_support))
      · exact .inl h
      · exact .inr (.inr h)

/-- A walk of bidirected edges can be reversed. -/
theorem Walk.exists_reverse_allBi {x z : V} (r : G.Walk x z) (hr : r.AllBi) :
    ∃ r' : G.Walk z x, r'.AllBi ∧ ∀ v, v ∈ r'.support ↔ v ∈ r.support := by
  obtain ⟨r', h1, h2⟩ := exists_reverse_allBi_aux r hr (.nil x) trivial
  refine ⟨r', h1, fun v => (h2 v).trans ⟨fun h => h.elim id fun hv => ?_, Or.inl⟩⟩
  obtain rfl : v = x := by simpa using hv
  exact r.start_mem_support

/-- A nontrivial walk of bidirected edges from `α` to `β` with all nodes in `An(α, β)` can be
shortened to a bidirected inducing path from `α` to `β`. -/
theorem Walk.exists_isInducing_allBi {α β : V} (w : G.Walk α β) (hlen : 0 < w.length)
    (hbi : w.AllBi) (hAn : ∀ v ∈ w.support, v ∈ G.An {α, β}) :
    ∃ ν : G.Walk α β, ν.IsInducing ∧ ν.AllBi := by
  cases w with
  | nil => simp at hlen
  | cons s r =>
    have hP : ∀ v ∈ r.sources, v ∈ G.An {α, β} := fun v hv => hAn v (by
      rw [Walk.support_eq_sources_append, Walk.sources_cons]
      simp [hv])
    obtain ⟨y₁, s₁, r₁, hs₁, hb₁, hP₁, hβ₁⟩ : ∃ (y : V) (s₁ : G.Step α y) (r₁ : G.Walk y β),
        s₁.IsBi ∧ r₁.AllBi ∧ (∀ v ∈ r₁.sources, v ∈ G.An {α, β}) ∧ β ∉ r₁.sources := by
      by_cases hβ : β ∈ r.sources
      · obtain ⟨p, y, t, q, rfl, hp⟩ := exists_first_split r hβ
        exact ⟨_, s, p, hbi.1, ((Walk.allBi_append p _).1 hbi.2).1,
          fun v hv => hP v (by simp [hv]), hp⟩
      · exact ⟨_, s, r, hbi.1, hbi.2, hP, hβ⟩
    obtain ⟨y₂, s₂, r₂, hs₂, hb₂, hP₂, hβ₂, hα₂⟩ : ∃ (y : V) (s₂ : G.Step α y)
        (r₂ : G.Walk y β), s₂.IsBi ∧ r₂.AllBi ∧
          (∀ v ∈ r₂.sources, v ∈ G.An {α, β}) ∧ β ∉ r₂.sources ∧ α ∉ r₂.sources := by
      by_cases hα : α ∈ r₁.sources
      · obtain ⟨p, y, t, q, rfl, hq⟩ := exists_last_split r₁ hα
        have hbq := ((Walk.allBi_append p _).1 hb₁).2
        exact ⟨_, t, q, hbq.1, hbq.2, fun v hv => hP₁ v (by simp [hv]),
          fun h => hβ₁ (by simp [h]), hq⟩
      · exact ⟨_, s₁, r₁, hs₁, hb₁, hP₁, hβ₁, hα⟩
    obtain ⟨r₃, hb₃, hnd₃, hsub₃⟩ := exists_nodup_allBi _ r₂ le_rfl hb₂
    exact ⟨.cons s₂ r₃, Walk.isInducing_cons_of_allBi s₂ hs₂.headAtTarget r₃ hb₃
      (fun h => hα₂ (hsub₃ h)) (fun h => hβ₂ (hsub₃ h)) hnd₃ (fun v hv => hP₂ v (hsub₃ hv)),
      ⟨hs₂, hb₃⟩⟩

/-- If `β` is inseparable from `α`, there is an inducing path from `α` to `β`
(Proposition 4.10). -/
theorem exists_isInducing_of_mem_u {α β : V} (hu : α ∈ G.indepModel.u β) :
    ∃ ν : G.Walk α β, ν.IsInducing := by
  by_contra hno
  refine IndepModel.mem_u.1 hu (IndepModel.separable_iff.2
    ⟨_, ?_, mem_indepModel.2 (muSep_D_of_not_isInducing hno)⟩)
  exact fun h => (mem_D.1 h).2 rfl

end DMG

end

end Papers.arxiv_1802_10163
