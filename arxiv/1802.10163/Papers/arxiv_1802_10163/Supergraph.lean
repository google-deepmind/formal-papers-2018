/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Basic

/-!
# Adding edges without changing the independence model

Tools for showing that a supergraph `G'` of a DMG `G` is Markov equivalent to `G`: it suffices
that every edge of `G'` can be replaced, inside any `μ`-connecting walk, by an
endpoint-identical walk in `G` whose non-endpoint nodes satisfy the conditions of a
`μ`-connecting walk. This is the common core of the proofs of Propositions 4.7 and 4.8 and of
Lemmas 5.4 and 5.8 of arXiv:1802.10163v2.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G G' : DMG V}

theorem An_mono (G : DMG V) {C C' : Set V} (h : C ⊆ C') : G.An C ⊆ G.An C' := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
  exact mem_An.2 ⟨c, h hc, hxc⟩

private theorem reflTransGen_imp {r p : V → V → Prop} (h : ∀ a b : V, r a b → p a b)
    {x c : V} (hxc : Relation.ReflTransGen r x c) : Relation.ReflTransGen p x c := by
  induction hxc with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- Adding a bidirected edge does not change ancestry. -/
theorem An_addBi (G : DMG V) (α β : V) (C : Set V) : (G.addBi α β).An C = G.An C := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, reflTransGen_imp (fun a b h => addBi_dir_iff.1 h) hxc⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, reflTransGen_imp (fun a b h => addBi_dir_iff.2 h) hxc⟩

/-- Adding the directed edge `α → β` does not change ancestry if `α` is already an ancestor
of `β`. -/
theorem An_addDir_of_reflTransGen {α β : V} (h : Relation.ReflTransGen G.dir α β)
    (C : Set V) : (G.addDir α β).An C = G.An C := by
  have key : ∀ {x c : V}, Relation.ReflTransGen (G.addDir α β).dir x c →
      Relation.ReflTransGen G.dir x c := by
    intro x c hxc
    induction hxc with
    | refl => exact .refl
    | tail _ hbc ih =>
      rcases addDir_dir_iff.1 hbc with hbc | ⟨rfl, rfl⟩
      · exact ih.tail hbc
      · exact ih.trans h
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, key hxc⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc,
      reflTransGen_imp (fun a b h => addDir_dir_iff.2 (.inl h)) hxc⟩

/-- Reversing a walk whose non-endpoint nodes satisfy the conditions of a `μ`-connecting
walk. -/
theorem Walk.exists_reverse_interiorFrom {D C : Set V} {a b c : V} (s : G.Step a b)
    (w : G.Walk b c) {α : V} (K : G.Walk a α) (hw : w.InteriorFrom D C s.HeadAtTarget)
    (hK : K.InteriorFrom D C s.HeadAtSource) :
    ∃ (x : V) (r : G.Step c x) (K' : G.Walk x α), K'.InteriorFrom D C r.HeadAtTarget ∧
      (r.HeadAtSource ↔ w.LastHead s.HeadAtTarget) ∧
      (K'.LastHead r.HeadAtTarget ↔ K.LastHead s.HeadAtSource) := by
  induction w generalizing a with
  | nil _ =>
    refine ⟨_, s.reverse, K, ?_, ?_, ?_⟩
    · rw [Step.reverse_headAtTarget]
      exact hK
    · rw [Step.reverse_headAtSource]
      exact Iff.rfl
    · rw [Step.reverse_headAtTarget]
  | cons t w ih =>
    rw [Walk.interiorFrom_cons] at hw
    obtain ⟨x, r, K', h1, h2, h3⟩ := ih t (.cons s.reverse K) hw.2.2
      ((Walk.interiorFrom_cons _ _).2 ⟨fun hh => hw.1 ⟨by simpa using hh.2, hh.1⟩,
        fun hn => hw.2.1 fun hh => hn ⟨hh.2, by simpa using hh.1⟩, by
          rw [Step.reverse_headAtTarget]
          exact hK⟩)
    refine ⟨x, r, K', h1, h2, h3.trans ?_⟩
    change K.LastHead s.reverse.HeadAtTarget ↔ K.LastHead s.HeadAtSource
    rw [Step.reverse_headAtTarget]

/-- A walk that is open given `C \ {α}` and does not pass through `α` satisfies the interior
conditions of an open walk given `C`. -/
theorem Walk.interiorFrom_of_openFrom_diff {C : Set V} {α b c : V} {h : Prop}
    {w : G.Walk b c} (hw : w.OpenFrom (G.An (C \ {α})) (C \ {α}) h) (hα : α ∉ w.sources) :
    w.InteriorFrom (G.An C) C h := by
  induction w generalizing h with
  | nil _ => exact Walk.interiorFrom_nil.2 trivial
  | @cons b c' c t w ih =>
    rw [Walk.openFrom_cons] at hw
    rw [Walk.sources_cons, List.mem_cons, not_or] at hα
    rw [Walk.interiorFrom_cons]
    exact ⟨fun hh => G.An_mono Set.sdiff_subset (hw.1 hh),
      fun hn hb => hw.2.1 hn ⟨hb, fun hbα => hα.1 hbα.symm⟩, ih hw.2.2 hα.2⟩

/-- If every edge of `G'` can be replaced by an endpoint-identical walk in `G` whose
non-endpoint nodes satisfy the conditions of an open walk, then so can every open walk. -/
theorem exists_openFrom_of_segments {D C : Set V}
    (hseg : ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.InteriorFrom D C s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget))
    {b c : V} (h : Prop) (W : G'.Walk b c) (hW : W.OpenFrom D C h) :
    ∃ W' : G.Walk b c, W'.OpenFrom D C h := by
  induction W generalizing h with
  | nil _ => exact ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hW)⟩
  | cons T W ih =>
    rw [Walk.openFrom_cons] at hW
    obtain ⟨W2, hW2⟩ := ih _ hW.2.2
    obtain ⟨x, s0, u, hu, hs, hl⟩ := hseg _ _ T
    refine ⟨.cons s0 (u.append W2), (Walk.openFrom_cons _ _).2
      ⟨fun hh => hW.1 ⟨hh.1, hs.1 hh.2⟩, fun hn => hW.2.1 fun hh => hn ⟨hh.1, hs.2 hh.2⟩,
        (Walk.openFrom_append _ u W2).2 ⟨hu, ?_⟩⟩⟩
    rw [propext hl]
    exact hW2

/-- Under the hypothesis of `exists_openFrom_of_segments` and if ancestry of `C` agrees in the
two graphs, a `μ`-connecting walk in `G'` gives a `μ`-connecting walk in `G` between the same
nodes. -/
theorem exists_muConnecting_of_segments {C : Set V} (hAn : G'.An C = G.An C)
    (hseg : ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.InteriorFrom (G.An C) C s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget))
    {a b : V} (W : G'.Walk a b) (hW : W.MuConnecting C) :
    ∃ W' : G.Walk a b, W'.MuConnecting C := by
  cases W with
  | nil => exact (Walk.not_muConnecting_nil hW).elim
  | cons T W =>
    rw [Walk.muConnecting_cons, hAn] at hW
    obtain ⟨W2, hW2⟩ := exists_openFrom_of_segments hseg _ W hW.2
    obtain ⟨x, s0, u, hu, -, hl⟩ := hseg _ _ T
    refine ⟨.cons s0 (u.append W2), (Walk.muConnecting_cons _ _).2
      ⟨hW.1, (Walk.openFrom_append _ u W2).2 ⟨hu, ?_⟩⟩⟩
    rw [propext hl]
    exact hW2

/-- A supergraph `G'` of `G` with the same ancestry, in which every edge can be replaced by an
endpoint-identical walk in `G` whose non-endpoint nodes satisfy the conditions of an open
walk, induces the same independence model as `G`. -/
theorem indepModel_eq_of_segments (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) (hAn : ∀ C : Set V, G'.An C = G.An C)
    (hseg : ∀ (C : Set V) (a b : V) (T : G'.Step a b),
      ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
        u.InteriorFrom (G.An C) C s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
          (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget)) :
    G'.indepModel = G.indepModel := by
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro h α hα β hβ w hw
    have hseg' : ∀ (a b : V) (T : G.Step a b), ∃ (x : V) (s0 : G'.Step a x)
        (u : G'.Walk x b), u.InteriorFrom (G'.An C) C s0.HeadAtTarget ∧
          (s0.HeadAtSource ↔ T.HeadAtSource) ∧
          (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget) := by
      intro a b T
      cases T with
      | fwd h =>
        exact ⟨b, .fwd (hd _ _ h), .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
          by simp [Walk.LastHead]⟩
      | bwd h =>
        exact ⟨b, .bwd (hd _ _ h), .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
          by simp [Walk.LastHead]⟩
      | bi h =>
        exact ⟨b, .bi (hb _ _ h), .nil _, Walk.interiorFrom_nil.2 trivial, by simp,
          by simp [Walk.LastHead]⟩
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_segments (hAn C).symm hseg' w hw
    exact h α hα β hβ w' hw'
  · intro h α hα β hβ w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_segments (hAn C) (hseg C) w hw
    exact h α hα β hβ w' hw'

/-- Ancestry in a subgraph implies ancestry in a supergraph. -/
theorem An_subset_of_le (hd : ∀ a b : V, G.dir a b → G'.dir a b) (C : Set V) :
    G.An C ⊆ G'.An C := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
  exact mem_An.2 ⟨c, hc, reflTransGen_imp hd hxc⟩

/-- A `μ`-connecting walk in `G` gives a `μ`-connecting walk in any supergraph `G'`. -/
theorem exists_muConnecting_of_le (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {C : Set V} {a b : V} (w : G.Walk a b)
    (hw : w.MuConnecting C) : ∃ w' : G'.Walk a b, w'.MuConnecting C := by
  have hstep : ∀ {a b : V} (T : G.Step a b), ∃ T' : G'.Step a b,
      (T'.HeadAtSource ↔ T.HeadAtSource) ∧ (T'.HeadAtTarget ↔ T.HeadAtTarget) := by
    intro a b T
    cases T with
    | fwd h => exact ⟨.fwd (hd _ _ h), by simp, by simp⟩
    | bwd h => exact ⟨.bwd (hd _ _ h), by simp, by simp⟩
    | bi h => exact ⟨.bi (hb _ _ h), by simp, by simp⟩
  have key : ∀ {b c : V} (W : G.Walk b c) (h : Prop), W.OpenFrom (G.An C) C h →
      ∃ W' : G'.Walk b c, W'.OpenFrom (G.An C) C h := by
    intro b c W
    induction W with
    | nil _ => exact fun h hW => ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hW)⟩
    | cons T W ih =>
      intro h hW
      rw [Walk.openFrom_cons] at hW
      obtain ⟨T', hs, ht⟩ := hstep T
      obtain ⟨W', hW'⟩ := ih _ hW.2.2
      refine ⟨.cons T' W', (Walk.openFrom_cons _ _).2 ⟨fun hh => hW.1 ⟨hh.1, hs.1 hh.2⟩,
        fun hn => hW.2.1 fun hh => hn ⟨hh.1, hs.2 hh.2⟩, ?_⟩⟩
      rw [propext ht]
      exact hW'
  cases w with
  | nil => exact (Walk.not_muConnecting_nil hw).elim
  | cons s w =>
    rw [Walk.muConnecting_cons] at hw
    obtain ⟨T', -, ht⟩ := hstep s
    obtain ⟨W', hW'⟩ := key w _ hw.2
    refine ⟨.cons T' W', (Walk.muConnecting_cons _ _).2 ⟨hw.1, ?_⟩⟩
    rw [propext ht]
    exact hW'.mono (An_subset_of_le hd C)

/-- Extending an open walk from `γ` to `x` in `G` by one edge of `G`. The walk is recorded by
its interior conditions and by whether its last edge has a head at `x`. -/
theorem exists_prefix_extend {C : Set V} {γ x x' : V} (t : G.Step x x') (m : Prop)
    (hinv : ∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m))
    (h1 : m ∧ t.HeadAtSource → x ∈ G.An C) (h2 : ¬ (m ∧ t.HeadAtSource) → x ∉ C) :
    ∃ P : G.Walk γ x', P.InteriorFrom (G.An C) C False ∧
      (P.LastHead False ↔ t.HeadAtTarget) := by
  obtain ⟨P, hP, hPm⟩ := hinv
  refine ⟨P.append (.cons t (.nil _)), ?_, by rw [Walk.lastHead_append]⟩
  rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
  exact ⟨hP, fun hh => h1 ⟨hPm.1 hh.1, hh.2⟩, fun hn => h2 fun hh => hn ⟨hPm.2 hh.1, hh.2⟩,
    Walk.interiorFrom_nil.2 trivial⟩

/-- Extending an open walk from `γ` to `x` in `G` along an edge of `G'` that is also an edge
of `G` with the same marks. -/
theorem exists_prefix_extend_of_step {C : Set V} {γ x x' : V} (T : G'.Step x x')
    (t : G.Step x x') (hs : t.HeadAtSource ↔ T.HeadAtSource)
    (ht : t.HeadAtTarget ↔ T.HeadAtTarget) (m : Prop)
    (hinv : ∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m))
    (h1 : m ∧ T.HeadAtSource → x ∈ G.An C) (h2 : ¬ (m ∧ T.HeadAtSource) → x ∉ C) :
    ∃ P : G.Walk γ x', P.InteriorFrom (G.An C) C False ∧
      (P.LastHead False ↔ T.HeadAtTarget) := by
  obtain ⟨P, hP, hPl⟩ := exists_prefix_extend t m hinv (fun hh => h1 ⟨hh.1, hs.1 hh.2⟩)
    (fun hn => h2 fun hh => hn ⟨hh.1, hs.2 hh.2⟩)
  exact ⟨P, hP, hPl.trans ht⟩

/-- Extending an open walk from `γ` to `x` in `G` by a `μ`-connecting walk from `x`. -/
theorem exists_prefix_extend_walk {C : Set V} {γ x x' : V} (π : G.Walk x x')
    (hπ : π.MuConnecting C) (m : Prop)
    (hinv : ∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m))
    (h1 : m → x ∈ G.An C) :
    ∃ P : G.Walk γ x', P.InteriorFrom (G.An C) C False ∧ P.LastHead False := by
  obtain ⟨P, hP, hPm⟩ := hinv
  cases π with
  | nil => exact (Walk.not_muConnecting_nil hπ).elim
  | cons s π =>
    rw [Walk.muConnecting_cons, Walk.openFrom_iff_interiorFrom_lastHead] at hπ
    refine ⟨P.append (.cons s π), ?_, ?_⟩
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hP, fun hh => h1 (hPm.1 hh.1), fun _ => hπ.1, hπ.2.1⟩
    · rw [Walk.lastHead_append_walk]
      exact hπ.2.2

private theorem exists_muConnecting_of_extend_aux {C D' : Set V} {γ δ : V}
    (hstep : ∀ (x x' : V) (T : G'.Step x x') (m : Prop),
      (∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m)) →
      (m ∧ T.HeadAtSource → x ∈ D') → (¬ (m ∧ T.HeadAtSource) → x ∉ C) →
      ∃ P : G.Walk γ x', P.InteriorFrom (G.An C) C False ∧
        (P.LastHead False ↔ T.HeadAtTarget)) :
    ∀ {x : V} (W : G'.Walk x δ) (m : Prop),
      (∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m)) →
      W.OpenFrom D' C m → ∃ P : G.Walk γ δ, P.MuConnecting C
  | _, .nil _, m, ⟨P, hP, hPm⟩, hW =>
    ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPm.2 (Walk.openFrom_nil.1 hW)⟩⟩
  | _, .cons T W, m, hinv, hW => by
    rw [Walk.openFrom_cons] at hW
    exact exists_muConnecting_of_extend_aux hstep W _ (hstep _ _ T m hinv hW.1 hW.2.1) hW.2.2

/-- A scheme for transferring `μ`-connecting walks from `G'` to `G`: it suffices to be able to
extend an open walk in `G` from the start node `γ` along each edge of the walk in `G'`. -/
theorem exists_muConnecting_of_extend {C D' : Set V} {γ : V}
    (hstep : ∀ (x x' : V) (T : G'.Step x x') (m : Prop),
      (∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m)) →
      (m ∧ T.HeadAtSource → x ∈ D') → (¬ (m ∧ T.HeadAtSource) → x ∉ C) →
      ∃ P : G.Walk γ x', P.InteriorFrom (G.An C) C False ∧
        (P.LastHead False ↔ T.HeadAtTarget))
    {δ : V} (W : G'.Walk γ δ) (hW : W.OpenFrom D' C False) :
    ∃ P : G.Walk γ δ, P.MuConnecting C :=
  exists_muConnecting_of_extend_aux hstep W False
    ⟨.nil _, Walk.interiorFrom_nil.2 trivial, Iff.rfl⟩ hW

end DMG

end

end Papers.arxiv_1802_10163
