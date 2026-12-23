/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Basic
public import Mathlib.Data.List.Nodup

/-!
# `μ`-connecting routes

Proposition 3.5 of arXiv:1802.10163v2: a `μ`-connecting walk can be shortened to a
`μ`-connecting route using only edges of the walk.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- A walk is split at any node at which one of its edges starts. -/
theorem exists_split {c e b : V} (w : G.Walk c e) (hb : b ∈ w.sources) :
    ∃ (p : G.Walk c b) (y : V) (t : G.Step b y) (q : G.Walk y e),
      w = p.append (.cons t q) := by
  induction w with
  | nil _ => simp at hb
  | @cons c d e t w ih =>
    rw [Walk.sources_cons, List.mem_cons] at hb
    by_cases hbc : b = c
    · subst hbc
      exact ⟨.nil _, _, t, w, by simp⟩
    · obtain ⟨p, y, t', q, rfl⟩ := ih (hb.resolve_left hbc)
      exact ⟨.cons t p, y, t', q, by simp⟩

/-- Along a walk that is entered with a head at its first node and whose interior satisfies
the conditions of a `μ`-connecting walk, either all edges point forward, or the first node is
an ancestor of a collider and hence of `C`. -/
private theorem interior_forward_or_mem_An {C : Set V} {x d : V} (h : Prop) (u : G.Walk x d)
    (hh : h) (hu : u.InteriorFrom (G.An C) C h) :
    (Relation.ReflTransGen G.dir x d ∧ u.LastHead h) ∨ x ∈ G.An C := by
  induction u generalizing h with
  | nil _ => exact .inl ⟨.refl, hh⟩
  | cons t u ih =>
    rw [Walk.interiorFrom_cons] at hu
    by_cases ht : t.HeadAtSource
    · exact .inr (hu.1 ⟨hh, ht⟩)
    · rcases ih _ (t.headAtTarget_of_not_headAtSource ht) hu.2.2 with ⟨h1, h2⟩ | h1
      · exact .inl ⟨.head (t.dir_of_not_headAtSource ht) h1, h2⟩
      · exact .inr (An_of_dir (t.dir_of_not_headAtSource ht) h1)

/-- Removing a cycle from `b` to `b` at the beginning of a walk preserves the conditions of a
`μ`-connecting walk. -/
private theorem openFrom_shortcut {C : Set V} {b y y' e : V} (h : Prop) (t : G.Step b y)
    (p : G.Walk y b) (t' : G.Step b y') (q : G.Walk y' e)
    (hw : (Walk.cons t (p.append (.cons t' q))).OpenFrom (G.An C) C h) :
    (Walk.cons t' q).OpenFrom (G.An C) C h := by
  rw [Walk.openFrom_cons, Walk.openFrom_append, Walk.openFrom_cons] at hw
  obtain ⟨h1, h2, hp, h3, h4, h5⟩ := hw
  rw [Walk.openFrom_cons]
  refine ⟨fun hh => ?_, fun hn => ?_, h5⟩
  · by_cases ht : t.HeadAtSource
    · exact h1 ⟨hh.1, ht⟩
    · rcases interior_forward_or_mem_An _ p (t.headAtTarget_of_not_headAtSource ht) hp with
        ⟨-, hL⟩ | hy
      · exact h3 ⟨hL, hh.2⟩
      · exact An_of_dir (t.dir_of_not_headAtSource ht) hy
  · by_cases hh : h
    · exact h4 fun hc => hn ⟨hh, hc.2⟩
    · exact h2 fun hc => hh hc.1

/-- A walk satisfying the conditions of a `μ`-connecting walk can be shortened, using only its
own edges and nodes, to one on which no node occurs twice as the starting node of an edge. -/
theorem Walk.exists_nodup_openFrom {C : Set V} (n : ℕ) :
    ∀ {b c : V} (w : G.Walk b c) (h : Prop), w.length ≤ n → w.OpenFrom (G.An C) C h →
      ∃ w' : G.Walk b c, w'.OpenFrom (G.An C) C h ∧ w'.sources.Nodup ∧
        w'.sources ⊆ w.sources ∧ w'.edges ⊆ w.edges := by
  induction n with
  | zero =>
    intro b c w h hlen hw
    cases w with
    | nil => exact ⟨.nil _, hw, by simp, by simp, by simp⟩
    | cons t w => simp at hlen
  | succ n ih =>
    intro b c w h hlen hw
    cases w with
    | nil => exact ⟨.nil _, hw, by simp, by simp, by simp⟩
    | cons t w =>
      by_cases hb : b ∈ w.sources
      · obtain ⟨p, y, t', q, rfl⟩ := exists_split w hb
        have hq := openFrom_shortcut h t p t' q hw
        have hlen' : (Walk.cons t' q).length ≤ n := by
          simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
          omega
        obtain ⟨w', h1, h2, h3, h4⟩ := ih (.cons t' q) h hlen' hq
        refine ⟨w', h1, h2, List.Subset.trans h3 ?_, List.Subset.trans h4 ?_⟩
        · simp only [Walk.sources_cons, Walk.sources_append]
          exact List.subset_cons_of_subset _ (List.subset_append_right _ _)
        · simp only [Walk.edges_cons, Walk.edges_append]
          exact List.subset_cons_of_subset _ (List.subset_append_right _ _)
      · rw [Walk.openFrom_cons] at hw
        have hlen' : w.length ≤ n := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨w', h1, h2, h3, h4⟩ := ih w _ hlen' hw.2.2
        refine ⟨.cons t w', (Walk.openFrom_cons t w').2 ⟨hw.1, hw.2.1, h1⟩, ?_, ?_, ?_⟩
        · rw [Walk.sources_cons, List.nodup_cons]
          exact ⟨fun hm => hb (h3 hm), h2⟩
        · simp only [Walk.sources_cons]
          exact List.cons_subset_cons _ h3
        · simp only [Walk.edges_cons]
          exact List.cons_subset_cons _ h4

/-- Removing a cycle from `b` to `b` at the beginning of a walk preserves the conditions on
the non-endpoint nodes of an `m`-connecting walk. -/
private theorem interiorFrom_shortcut {C : Set V} {b y y' e : V} (h : Prop) (t : G.Step b y)
    (p : G.Walk y b) (t' : G.Step b y') (q : G.Walk y' e)
    (hw : (Walk.cons t (p.append (.cons t' q))).InteriorFrom (G.An C) C h) :
    (Walk.cons t' q).InteriorFrom (G.An C) C h := by
  rw [Walk.interiorFrom_cons, Walk.interiorFrom_append, Walk.interiorFrom_cons] at hw
  obtain ⟨h1, h2, hp, h3, h4, h5⟩ := hw
  rw [Walk.interiorFrom_cons]
  refine ⟨fun hh => ?_, fun hn => ?_, h5⟩
  · by_cases ht : t.HeadAtSource
    · exact h1 ⟨hh.1, ht⟩
    · rcases interior_forward_or_mem_An _ p (t.headAtTarget_of_not_headAtSource ht) hp with
        ⟨-, hL⟩ | hy
      · exact h3 ⟨hL, hh.2⟩
      · exact An_of_dir (t.dir_of_not_headAtSource ht) hy
  · by_cases hh : h
    · exact h4 fun hc => hn ⟨hh, hc.2⟩
    · exact h2 fun hc => hh hc.1

/-- A walk on which every collider is in `An(C)` and no noncollider is in `C`, with no
condition at its final node, can be shortened to one on which no node occurs twice as the
starting node of an edge. -/
theorem Walk.exists_nodup_interiorFrom {C : Set V} (n : ℕ) :
    ∀ {b c : V} (w : G.Walk b c) (h : Prop), w.length ≤ n → w.InteriorFrom (G.An C) C h →
      ∃ w' : G.Walk b c, w'.InteriorFrom (G.An C) C h ∧ w'.sources.Nodup ∧
        w'.sources ⊆ w.sources := by
  induction n with
  | zero =>
    intro b c w h hlen hw
    cases w with
    | nil => exact ⟨.nil _, hw, by simp, by simp⟩
    | cons t w => simp at hlen
  | succ n ih =>
    intro b c w h hlen hw
    cases w with
    | nil => exact ⟨.nil _, hw, by simp, by simp⟩
    | cons t w =>
      by_cases hb : b ∈ w.sources
      · obtain ⟨p, y, t', q, rfl⟩ := exists_split w hb
        have hq := interiorFrom_shortcut h t p t' q hw
        have hlen' : (Walk.cons t' q).length ≤ n := by
          simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
          omega
        obtain ⟨w', h1, h2, h3⟩ := ih (.cons t' q) h hlen' hq
        refine ⟨w', h1, h2, List.Subset.trans h3 ?_⟩
        simp only [Walk.sources_cons, Walk.sources_append]
        exact List.subset_cons_of_subset _ (List.subset_append_right _ _)
      · rw [Walk.interiorFrom_cons] at hw
        have hlen' : w.length ≤ n := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨w', h1, h2, h3⟩ := ih w _ hlen' hw.2.2
        refine ⟨.cons t w', (Walk.interiorFrom_cons t w').2 ⟨hw.1, hw.2.1, h1⟩, ?_, ?_⟩
        · rw [Walk.sources_cons, List.nodup_cons]
          exact ⟨fun hm => hb (h3 hm), h2⟩
        · simp only [Walk.sources_cons]
          exact List.cons_subset_cons _ h3

/-- A walk on which every collider is in `An(C)` and no noncollider is in `C`, with no
condition at its final node, can be trimmed down to a path with the same property. -/
theorem Walk.exists_nodup_support_interiorFrom {C : Set V} {b c : V} (w : G.Walk b c)
    (h : Prop) (hw : w.InteriorFrom (G.An C) C h) :
    ∃ w' : G.Walk b c, w'.InteriorFrom (G.An C) C h ∧ w'.support.Nodup := by
  obtain ⟨w₁, h1, h2, -⟩ := Walk.exists_nodup_interiorFrom _ w h le_rfl hw
  by_cases hc : c ∈ w₁.sources
  · -- cut the walk at the first occurrence of its final node
    obtain ⟨p, z, t, q, rfl⟩ := exists_split w₁ hc
    rw [Walk.interiorFrom_append] at h1
    rw [Walk.sources_append, Walk.sources_cons] at h2
    have h3 := List.nodup_append.1 h2
    refine ⟨p, h1.1, ?_⟩
    rw [Walk.support_eq_sources_append]
    refine List.nodup_append.2 ⟨h3.1, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    have hyc : y = c := by simpa using hy
    exact h3.2.2 x hx c (by simp) (hxy.trans hyc)
  · refine ⟨w₁, h1, ?_⟩
    rw [Walk.support_eq_sources_append]
    refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    have hyc : y = c := by simpa using hy
    exact hc ((hxy.trans hyc) ▸ hx)

/-- A walk on which no node occurs twice as the starting node of an edge is a route. -/
theorem Walk.isRoute_of_nodup_sources [DecidableEq V] {a b : V} (w : G.Walk a b)
    (hw : w.sources.Nodup) : w.IsRoute := by
  rw [Walk.isRoute_iff, Walk.support_eq_sources_append]
  have hcount := List.nodup_iff_count_le_one.1 hw
  refine ⟨fun v hv => ?_, ?_⟩
  · have hvb : v ∉ [b] := by simpa using hv
    rw [List.count_append, List.count_eq_zero_of_not_mem hvb, Nat.add_zero]
    exact hcount v
  · rw [List.count_append, List.count_singleton_self]
    have := hcount b
    omega

/-- **Proposition 3.5.** If `ω` is a `μ`-connecting walk from `α` to `β` given `C`, then there
is a `μ`-connecting route from `α` to `β` given `C` consisting of edges in `ω`. -/
theorem exists_muConnecting_route [DecidableEq V] {C : Set V} {α β : V} (ω : G.Walk α β)
    (hω : ω.MuConnecting C) :
    ∃ ρ : G.Walk α β, ρ.MuConnecting C ∧ ρ.IsRoute ∧ ∀ e ∈ ρ.edges, e ∈ ω.edges := by
  cases ω with
  | nil => exact (Walk.not_muConnecting_nil hω).elim
  | cons s w =>
    rw [Walk.muConnecting_cons] at hω
    have hopen : (Walk.cons s w).OpenFrom (G.An C) C False :=
      (Walk.openFrom_cons s w).2 ⟨fun hh => hh.1.elim, fun _ => hω.1, hω.2⟩
    obtain ⟨ρ, h1, h2, -, h4⟩ := Walk.exists_nodup_openFrom _ (.cons s w) False le_rfl hopen
    cases ρ with
    | nil => exact (Walk.openFrom_nil.1 h1).elim
    | cons s' w' =>
      rw [Walk.openFrom_cons] at h1
      exact ⟨.cons s' w', (Walk.muConnecting_cons s' w').2 ⟨h1.2.1 fun hh => hh.1, h1.2.2⟩,
        Walk.isRoute_of_nodup_sources _ h2, fun e he => h4 he⟩

end DMG

end

end Papers.arxiv_1802_10163
