/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.InducingPath

/-!
# Walks in supergraphs and compositions of open walks

Auxiliary material for the proofs of Lemmas 5.4 and 5.8 and of the lemmas in Section F of
arXiv:1802.10163v2, which argue by taking a `μ`-connecting route in a graph with one more
edge `e`, splitting it at the occurrences of `e`, and composing the pieces with other open
walks. A walk in `G` is transferred to a supergraph by `DMG.Walk.map`, and
`DMG.Walk.muConnecting_append` and `DMG.Walk.MuConnecting.append_openFrom` compose open
walks.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G G' : DMG V}

/-- A step of `G` as a step of a supergraph `G'`. -/
@[expose] def Step.map (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) : {a b : V} → G.Step a b → G'.Step a b
  | _, _, .fwd h => .fwd (hd _ _ h)
  | _, _, .bwd h => .bwd (hd _ _ h)
  | _, _, .bi h => .bi (hb _ _ h)

@[simp] theorem Step.map_headAtSource (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b : V} (s : G.Step a b) :
    (s.map hd hb).HeadAtSource = s.HeadAtSource := by cases s <;> simp [Step.map]

@[simp] theorem Step.map_headAtTarget (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b : V} (s : G.Step a b) :
    (s.map hd hb).HeadAtTarget = s.HeadAtTarget := by cases s <;> simp [Step.map]

/-- A walk of `G` as a walk of a supergraph `G'`. -/
@[expose] def Walk.map (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) : {a b : V} → G.Walk a b → G'.Walk a b
  | _, _, .nil a => .nil a
  | _, _, .cons s w => .cons (s.map hd hb) (Walk.map hd hb w)

@[simp] theorem Walk.map_nil (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) (a : V) :
    (Walk.nil a : G.Walk a a).map hd hb = .nil a := by rfl

@[simp] theorem Walk.map_cons (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).map hd hb = .cons (s.map hd hb) (w.map hd hb) := by rfl

theorem Walk.map_append (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).map hd hb = (p.map hd hb).append (q.map hd hb) := by
  induction p with
  | nil _ => simp
  | cons s p ih => simp [ih]

@[simp] theorem Walk.map_sources (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b : V} (w : G.Walk a b) :
    (w.map hd hb).sources = w.sources := by
  induction w with
  | nil _ => simp
  | cons s w ih => simp [ih]

@[simp] theorem Walk.map_length (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b : V} (w : G.Walk a b) :
    (w.map hd hb).length = w.length := by
  induction w with
  | nil _ => simp
  | cons s w ih => simp [ih]

@[simp] theorem Walk.map_lastHead (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {a b : V} (w : G.Walk a b) (h : Prop) :
    (w.map hd hb).LastHead h = w.LastHead h := by
  induction w generalizing h with
  | nil _ => rfl
  | cons s w ih =>
    change (w.map hd hb).LastHead (s.map hd hb).HeadAtTarget = w.LastHead s.HeadAtTarget
    rw [Step.map_headAtTarget, ih]

theorem Walk.map_interiorFrom (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {D C : Set V} {a b : V} (w : G.Walk a b)
    (h : Prop) : (w.map hd hb).InteriorFrom D C h ↔ w.InteriorFrom D C h := by
  induction w generalizing h with
  | nil _ => simp
  | cons s w ih =>
    rw [Walk.map_cons, Walk.interiorFrom_cons, Walk.interiorFrom_cons, ih,
      Step.map_headAtSource, Step.map_headAtTarget]

theorem Walk.map_openFrom (hd : ∀ a b : V, G.dir a b → G'.dir a b)
    (hb : ∀ a b : V, G.bi a b → G'.bi a b) {D C : Set V} {a b : V} (w : G.Walk a b)
    (h : Prop) : (w.map hd hb).OpenFrom D C h ↔ w.OpenFrom D C h := by
  rw [Walk.openFrom_iff_interiorFrom_lastHead, Walk.openFrom_iff_interiorFrom_lastHead,
    Walk.map_interiorFrom, Walk.map_lastHead]

/-- A walk is `μ`-connecting given `C` if and only if it is open when read with no edge
entering its first node. -/
theorem Walk.muConnecting_iff_openFrom {C : Set V} {a b : V} {w : G.Walk a b} :
    w.MuConnecting C ↔ w.OpenFrom (G.An C) C False := by
  cases w with
  | nil =>
    exact ⟨fun h => (Walk.not_muConnecting_nil h).elim, fun h => (Walk.openFrom_nil.1 h).elim⟩
  | cons s w =>
    rw [Walk.muConnecting_cons, Walk.openFrom_cons]
    exact ⟨fun h => ⟨fun hh => hh.1.elim, fun _ => h.1, h.2⟩,
      fun h => ⟨h.2.1 fun hh => hh.1, h.2.2⟩⟩

/-- Composing a walk `P` from `γ` to `x`, whose nodes before `x` satisfy the conditions of an
open walk, with a `μ`-connecting walk `π` from `x`, where `x` is an ancestor of `C` if `P` has
a head at `x`. If `P` is trivial the composition is `π`. -/
theorem Walk.muConnecting_append {C : Set V} {γ x y : V} (P : G.Walk γ x) (π : G.Walk x y)
    (hP : P.InteriorFrom (G.An C) C False) (hπ : π.MuConnecting C)
    (hx : P.LastHead False → x ∈ G.An C) : (P.append π).MuConnecting C := by
  rw [Walk.muConnecting_iff_interiorFrom] at hπ ⊢
  rw [Walk.interiorFrom_append, Walk.lastHead_append_walk]
  refine ⟨⟨hP, ?_⟩, Walk.lastHead_of_false hπ.2⟩
  by_cases hl : P.LastHead False
  · exact hπ.1.of_false (hx hl)
  · rw [show P.LastHead False = False from propext ⟨hl, False.elim⟩]
    exact hπ.1

/-- Composing a `μ`-connecting walk `X` into `x` with a walk `Q` from `x` that is open when
entered with a head at `x`. -/
theorem Walk.MuConnecting.append_openFrom {C : Set V} {γ x y : V} {X : G.Walk γ x}
    (hX : X.MuConnecting C) (Q : G.Walk x y) (hQ : Q.OpenFrom (G.An C) C True) :
    (X.append Q).MuConnecting C := by
  rw [Walk.muConnecting_iff_interiorFrom] at hX ⊢
  have hl : X.LastHead False = True := propext ⟨fun _ => trivial, fun _ => hX.2⟩
  rw [Walk.interiorFrom_append, Walk.lastHead_append_walk, hl]
  rw [Walk.openFrom_iff_interiorFrom_lastHead] at hQ
  exact ⟨⟨hX.1, hQ.1⟩, hQ.2⟩

/-- On a route no node occurs twice as the starting node of an edge. -/
theorem Walk.IsRoute.nodup_sources [DecidableEq V] {a b : V} {w : G.Walk a b}
    (hw : w.IsRoute) : w.sources.Nodup := by
  rw [Walk.isRoute_iff, Walk.support_eq_sources_append] at hw
  rw [List.nodup_iff_count_le_one]
  intro v
  by_cases hv : v = b
  · subst hv
    have h := hw.2
    rw [List.count_append, List.count_singleton_self] at h
    omega
  · have h := hw.1 v hv
    rw [List.count_append] at h
    omega

theorem dir_addBi (α β : V) (a b : V) (h : G.dir a b) : (G.addBi α β).dir a b :=
  addBi_dir_iff.2 h

theorem bi_addBi (α β : V) (a b : V) (h : G.bi a b) : (G.addBi α β).bi a b :=
  addBi_bi_iff.2 (.inl h)

/-- Splitting a walk in `G + (α ↔ β)` at the first occurrence of the edge `α ↔ β`: either the
walk is a walk in `G`, or it is the composition of a walk `P` in `G`, the edge `α ↔ β`
traversed in one of its two directions, and a remaining walk `Q`. -/
theorem Walk.exists_split_addBi {α β : V} {b c : V} (W : (G.addBi α β).Walk b c) :
    (∃ W' : G.Walk b c, W = W'.map (dir_addBi α β) (bi_addBi α β)) ∨
    ∃ (x x' : V) (P : G.Walk b x) (hb : (G.addBi α β).bi x x') (Q : (G.addBi α β).Walk x' c),
      ((x = α ∧ x' = β) ∨ (x = β ∧ x' = α)) ∧
        W = (P.map (dir_addBi α β) (bi_addBi α β)).append (.cons (.bi hb) Q) := by
  induction W with
  | nil _ => exact .inl ⟨.nil _, rfl⟩
  | @cons a m c T W ih =>
    have old : ∀ t : G.Step a m, T = t.map (dir_addBi α β) (bi_addBi α β) →
        ((∃ W' : G.Walk a c, Walk.cons T W = W'.map (dir_addBi α β) (bi_addBi α β)) ∨
        ∃ (x x' : V) (P : G.Walk a x) (hb : (G.addBi α β).bi x x')
          (Q : (G.addBi α β).Walk x' c), ((x = α ∧ x' = β) ∨ (x = β ∧ x' = α)) ∧
            Walk.cons T W =
              (P.map (dir_addBi α β) (bi_addBi α β)).append (.cons (.bi hb) Q)) := by
      intro t ht
      rcases ih with ⟨W', rfl⟩ | ⟨x, x', P, hb, Q, hxx', rfl⟩
      · exact Or.inl ⟨.cons t W', by rw [ht]; rfl⟩
      · exact Or.inr ⟨x, x', .cons t P, hb, Q, hxx', by
          rw [ht, Walk.map_cons, Walk.cons_append]⟩
    cases T with
    | fwd h => exact old (.fwd (addBi_dir_iff.1 h)) rfl
    | bwd h => exact old (.bwd (addBi_dir_iff.1 h)) rfl
    | bi h =>
      rcases addBi_bi_iff.1 h with h' | hnew | hnew
      · exact old (.bi h') rfl
      · exact .inr ⟨_, _, .nil _, h, W, .inl hnew, by rw [Walk.map_nil, Walk.nil_append]⟩
      · exact .inr ⟨_, _, .nil _, h, W, .inr hnew, by rw [Walk.map_nil, Walk.nil_append]⟩

theorem dir_addDir (α β : V) (a b : V) (h : G.dir a b) : (G.addDir α β).dir a b :=
  addDir_dir_iff.2 (.inl h)

theorem bi_addDir (α β : V) (a b : V) (h : G.bi a b) : (G.addDir α β).bi a b :=
  addDir_bi_iff.2 h

/-- Splitting a walk in `G + (α → β)` at the first occurrence of the edge `e : α → β`: either
the walk is a walk in `G`, or it is the composition of a walk `P` in `G`, the edge `e`
traversed from `α` to `β` or from `β` to `α`, and a remaining walk `Q`. -/
theorem Walk.exists_split_addDir {α β : V} {b c : V} (W : (G.addDir α β).Walk b c) :
    (∃ W' : G.Walk b c, W = W'.map (dir_addDir α β) (bi_addDir α β)) ∨
    (∃ (P : G.Walk b α) (he : (G.addDir α β).dir α β) (Q : (G.addDir α β).Walk β c),
      W = (P.map (dir_addDir α β) (bi_addDir α β)).append (.cons (.fwd he) Q)) ∨
    (∃ (P : G.Walk b β) (he : (G.addDir α β).dir α β) (Q : (G.addDir α β).Walk α c),
      W = (P.map (dir_addDir α β) (bi_addDir α β)).append (.cons (.bwd he) Q)) := by
  induction W with
  | nil _ => exact .inl ⟨.nil _, rfl⟩
  | @cons a m c T W ih =>
    have old : ∀ t : G.Step a m, T = t.map (dir_addDir α β) (bi_addDir α β) →
        ((∃ W' : G.Walk a c, Walk.cons T W = W'.map (dir_addDir α β) (bi_addDir α β)) ∨
        (∃ (P : G.Walk a α) (he : (G.addDir α β).dir α β) (Q : (G.addDir α β).Walk β c),
          Walk.cons T W =
            (P.map (dir_addDir α β) (bi_addDir α β)).append (.cons (.fwd he) Q)) ∨
        (∃ (P : G.Walk a β) (he : (G.addDir α β).dir α β) (Q : (G.addDir α β).Walk α c),
          Walk.cons T W =
            (P.map (dir_addDir α β) (bi_addDir α β)).append (.cons (.bwd he) Q))) := by
      intro t ht
      rcases ih with ⟨W', rfl⟩ | ⟨P, he, Q, rfl⟩ | ⟨P, he, Q, rfl⟩
      · exact Or.inl ⟨.cons t W', by rw [ht]; rfl⟩
      · exact Or.inr (Or.inl ⟨.cons t P, he, Q, by rw [ht, Walk.map_cons, Walk.cons_append]⟩)
      · exact Or.inr (Or.inr ⟨.cons t P, he, Q, by rw [ht, Walk.map_cons, Walk.cons_append]⟩)
    cases T with
    | fwd h =>
      rcases addDir_dir_iff.1 h with h' | ⟨h1, h2⟩
      · exact old (.fwd h') rfl
      · subst h1 h2
        exact .inr (.inl ⟨.nil _, h, W, by rw [Walk.map_nil, Walk.nil_append]⟩)
    | bwd h =>
      rcases addDir_dir_iff.1 h with h' | ⟨h1, h2⟩
      · exact old (.bwd h') rfl
      · subst h1 h2
        exact .inr (.inr ⟨.nil _, h, W, by rw [Walk.map_nil, Walk.nil_append]⟩)
    | bi h => exact old (.bi (addDir_bi_iff.1 h)) rfl

/-- A walk on which its first node is not the starting node of an edge is trivial. -/
theorem Walk.eq_of_start_notMem_sources {a b : V} (w : G.Walk a b) (h : a ∉ w.sources) :
    a = b := by
  cases w with
  | nil => rfl
  | cons s w => exact absurd (by simp) h

/-- Splitting a walk at its first collider that is in `D'` but not in `D`: the nodes before
it satisfy the conditions of an open walk with respect to `D`. -/
theorem Walk.exists_first_collider_notMem {D D' C : Set V} {b c : V} (w : G.Walk b c)
    (h : Prop) (hw : w.InteriorFrom D' C h) :
    w.InteriorFrom D C h ∨
    ∃ (x y : V) (A : G.Walk b x) (t : G.Step x y) (B : G.Walk y c),
      w = A.append (.cons t B) ∧ A.InteriorFrom D C h ∧ A.LastHead h ∧ t.HeadAtSource ∧
        x ∈ D' ∧ x ∉ D ∧ B.InteriorFrom D' C t.HeadAtTarget := by
  induction w generalizing h with
  | nil _ => exact .inl (Walk.interiorFrom_nil.2 trivial)
  | @cons b m c t w ih =>
    rw [Walk.interiorFrom_cons] at hw
    by_cases hc : (h ∧ t.HeadAtSource) ∧ b ∉ D
    · exact .inr ⟨b, m, .nil _, t, w, by rw [Walk.nil_append], Walk.interiorFrom_nil.2 trivial,
        hc.1.1, hc.1.2, hw.1 hc.1, hc.2, hw.2.2⟩
    · have hb : h ∧ t.HeadAtSource → b ∈ D := fun hh => by
        by_contra hb
        exact hc ⟨hh, hb⟩
      rcases ih _ hw.2.2 with hw' | ⟨x, y, A, t', B, rfl, hA, hAl, ht', hx, hxD, hB⟩
      · exact .inl ((Walk.interiorFrom_cons t w).2 ⟨hb, hw.2.1, hw'⟩)
      · exact .inr ⟨x, y, .cons t A, t', B, by rw [Walk.cons_append],
          (Walk.interiorFrom_cons t A).2 ⟨hb, hw.2.1, hA⟩, hAl, ht', hx, hxD, hB⟩

/-- Splitting a walk at its last collider that is in `D'` but not in `D`: the nodes after it
satisfy the conditions of an open walk with respect to `D`. -/
theorem Walk.exists_last_collider_notMem {D D' C : Set V} {b c : V} (w : G.Walk b c)
    (h : Prop) (hw : w.InteriorFrom D' C h) :
    w.InteriorFrom D C h ∨
    ∃ (x y : V) (A : G.Walk b x) (t : G.Step x y) (B : G.Walk y c),
      w = A.append (.cons t B) ∧ A.InteriorFrom D' C h ∧ A.LastHead h ∧ t.HeadAtSource ∧
        x ∈ D' ∧ x ∉ D ∧ B.InteriorFrom D C t.HeadAtTarget := by
  induction w generalizing h with
  | nil _ => exact .inl (Walk.interiorFrom_nil.2 trivial)
  | @cons b m c t w ih =>
    rw [Walk.interiorFrom_cons] at hw
    rcases ih _ hw.2.2 with hw' | ⟨x, y, A, t', B, rfl, hA, hAl, ht', hx, hxD, hB⟩
    · by_cases hc : (h ∧ t.HeadAtSource) ∧ b ∉ D
      · exact .inr ⟨b, m, .nil _, t, w, by rw [Walk.nil_append],
          Walk.interiorFrom_nil.2 trivial, hc.1.1, hc.1.2, hw.1 hc.1, hc.2, hw'⟩
      · refine .inl ((Walk.interiorFrom_cons t w).2 ⟨fun hh => ?_, hw.2.1, hw'⟩)
        by_contra hb
        exact hc ⟨hh, hb⟩
    · exact .inr ⟨x, y, .cons t A, t', B, by rw [Walk.cons_append],
        (Walk.interiorFrom_cons t A).2 ⟨hw.1, hw.2.1, hA⟩, hAl, ht', hx, hxD, hB⟩

end DMG

end

end Papers.arxiv_1802_10163
