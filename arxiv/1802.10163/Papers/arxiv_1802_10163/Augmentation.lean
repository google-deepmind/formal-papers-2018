/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.InducingPath

/-!
# `m`-separation and the history version of a DMG

From the supplementary material of arXiv:1802.10163v2: `m`-separation (Definition C.1), the
`B`-history version `G(B)` of a DMG (Definition D.1), and Proposition D.2, which expresses
`μ`-separation in `G` as `m`-separation in `G(B)`.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- The conditions on the non-endpoint nodes of an `m`-connecting path given `C`: no noncollider
is in `C` and every collider is in `An(C)`. -/
def Walk.MInterior (C : Set V) : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s w => w.InteriorFrom (G.An C) C s.HeadAtTarget

/-- An `m`-connecting path given `C` (Definition C.1): a path on which no noncollider is in `C`
and every collider is in `An(C)`. -/
def Walk.MConnecting (C : Set V) {a b : V} (w : G.Walk a b) : Prop :=
  w.IsPath ∧ w.MInterior C

/-- `m`-separation (Definition C.1): `A` and `B` are `m`-separated by `C` if there is no
`m`-connecting path between any `α ∈ A` and any `β ∈ B`. In the source this is used for
disjoint sets `A`, `B`, `C`. -/
def MSep (G : DMG V) (A B C : Set V) : Prop :=
  ∀ α ∈ A, ∀ β ∈ B, ∀ w : G.Walk α β, ¬ w.MConnecting C

theorem mSep_iff {G : DMG V} {A B C : Set V} :
    G.MSep A B C ↔ ∀ α ∈ A, ∀ β ∈ B, ∀ w : G.Walk α β, ¬ w.MConnecting C := Iff.rfl

theorem Walk.mConnecting_iff {C : Set V} {a b : V} {w : G.Walk a b} :
    w.MConnecting C ↔ w.IsPath ∧ w.MInterior C := Iff.rfl

theorem Walk.mInterior_cons {C : Set V} {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).MInterior C ↔ w.InteriorFrom (G.An C) C s.HeadAtTarget := Iff.rfl

theorem Walk.mInterior_of_interiorFrom {C : Set V} {a b : V} {w : G.Walk a b}
    (hw : w.InteriorFrom (G.An C) C False) : w.MInterior C := by
  cases w with
  | nil => trivial
  | cons s w => exact ((Walk.interiorFrom_cons s w).1 hw).2.2

/-- The `B`-history version `G(B)` of `G` (Definition D.1). The node set is `V` together with
a copy `β^p` (`Sum.inr β`) of every `β ∈ B`; the subgraph induced by `V` is `G`, and
`α ↔ β^p`, respectively `α → β^p`, is an edge if and only if `α ↔ β`, respectively `α → β`,
is an edge of `G`. -/
def historyVersion (G : DMG V) (B : Set V) : DMG (V ⊕ B) :=
  ofRel
    (fun x y => Sum.elim (fun a => Sum.elim (fun b => G.dir a b) (fun b => G.dir a b.1) y)
      (fun _ => False) x)
    (fun x y => Sum.elim (fun a => Sum.elim (fun b => G.bi a b) (fun b => G.bi a b.1) y)
      (fun a => Sum.elim (fun b => G.bi b a.1) (fun _ => False) y) x)
    (by
      rintro (a | a) (b | b) h
      · exact G.bi_symm h
      · exact h
      · exact h
      · exact h)

/-- The node of `G` represented by a node of `G(B)`. -/
private def proj (B : Set V) : V ⊕ B → V := Sum.elim id Subtype.val

private theorem dir_proj {B : Set V} {x y : V ⊕ B} (h : (G.historyVersion B).dir x y) :
    G.dir (proj B x) (proj B y) := by
  rcases x with a | a <;> rcases y with b | b
  · exact h
  · exact h
  · exact h.elim
  · exact h.elim

private theorem bi_proj {B : Set V} {x y : V ⊕ B} (h : (G.historyVersion B).bi x y) :
    G.bi (proj B x) (proj B y) := by
  rcases x with a | a <;> rcases y with b | b
  · exact h
  · exact h
  · exact G.bi_symm h
  · exact h.elim

private theorem dir_lift {B : Set V} {a b : V} (h : G.dir a b) :
    (G.historyVersion B).dir (Sum.inl a) (Sum.inl b) := h

private theorem bi_lift {B : Set V} {a b : V} (h : G.bi a b) :
    (G.historyVersion B).bi (Sum.inl a) (Sum.inl b) := h

private theorem dir_lift_inr {B : Set V} {a : V} {b : B} (h : G.dir a b.1) :
    (G.historyVersion B).dir (Sum.inl a) (Sum.inr b) := h

private theorem bi_lift_inr {B : Set V} {a : V} {b : B} (h : G.bi a b.1) :
    (G.historyVersion B).bi (Sum.inl a) (Sum.inr b) := h

private theorem exists_step_proj {B : Set V} {x y : V ⊕ B}
    (t : (G.historyVersion B).Step x y) :
    ∃ t' : G.Step (proj B x) (proj B y),
      (t'.HeadAtSource ↔ t.HeadAtSource) ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => exact ⟨.fwd (dir_proj h), by simp, by simp⟩
  | bwd h => exact ⟨.bwd (dir_proj h), by simp, by simp⟩
  | bi h => exact ⟨.bi (bi_proj h), by simp, by simp⟩

private theorem headAtSource_of_inr {B : Set V} {b : B} {y : V ⊕ B}
    (t : (G.historyVersion B).Step (Sum.inr b) y) : t.HeadAtSource := by
  cases t with
  | fwd h => exact h.elim
  | bwd h => simp
  | bi h => simp

private theorem headAtTarget_of_inr {B : Set V} {b : B} {x : V ⊕ B}
    (t : (G.historyVersion B).Step x (Sum.inr b)) : t.HeadAtTarget := by
  cases t with
  | fwd h => simp
  | bwd h => exact h.elim
  | bi h => simp

private theorem proj_mem_An {B C : Set V} {x : V ⊕ B}
    (h : x ∈ (G.historyVersion B).An (Sum.inl '' C)) : proj B x ∈ G.An C := by
  obtain ⟨c, ⟨c', hc', rfl⟩, hch⟩ := mem_An.1 h
  refine mem_An.2 ⟨c', hc', ?_⟩
  have key : ∀ {x y : V ⊕ B}, Relation.ReflTransGen (G.historyVersion B).dir x y →
      Relation.ReflTransGen G.dir (proj B x) (proj B y) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (dir_proj hbc)
  exact key hch

private theorem not_mem_An_inr {B C : Set V} (b : B) :
    Sum.inr b ∉ (G.historyVersion B).An (Sum.inl '' C) := by
  intro h
  obtain ⟨c, ⟨c', -, rfl⟩, hch⟩ := mem_An.1 h
  rcases Relation.ReflTransGen.cases_head hch with heq | ⟨y, hy, -⟩
  · exact Sum.inr_ne_inl heq
  · exact hy.elim

/-- Projecting a walk in `G(B)` to `G`, when no non-endpoint node satisfying the interior
conditions can be a history node. -/
private theorem exists_walk_proj {B C : Set V} :
    ∀ {x y : V ⊕ B} (W : (G.historyVersion B).Walk x y) (h : Prop),
      (h ∨ ∃ a : V, x = Sum.inl a) →
      W.InteriorFrom ((G.historyVersion B).An (Sum.inl '' C)) (Sum.inl '' C) h →
      ∃ W' : G.Walk (proj B x) (proj B y),
        W'.InteriorFrom (G.An C) C h ∧ (W'.LastHead h ↔ W.LastHead h)
  | _, _, .nil _, _, _, _ => ⟨.nil _, Walk.interiorFrom_nil.2 trivial, Iff.rfl⟩
  | x, _, .cons (b := y) t W, h, hx, hW => by
    rw [Walk.interiorFrom_cons] at hW
    obtain ⟨t', hs, ht⟩ := exists_step_proj t
    have hy : t.HeadAtTarget ∨ ∃ a : V, y = Sum.inl a := by
      rcases y with a | b
      · exact .inr ⟨a, rfl⟩
      · exact .inl (headAtTarget_of_inr t)
    obtain ⟨W', hW', hl⟩ := exists_walk_proj W t.HeadAtTarget hy hW.2.2
    refine ⟨.cons t' W', (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => proj_mem_An (hW.1 ⟨hh.1, hs.1 hh.2⟩), fun hn hC => ?_, ?_⟩, ?_⟩
    · rcases x with a | b
      · exact hW.2.1 (fun hh => hn ⟨hh.1, hs.2 hh.2⟩) ⟨a, hC, rfl⟩
      · have hh : h := hx.elim id fun ⟨a, ha⟩ => absurd ha Sum.inr_ne_inl
        exact not_mem_An_inr b (hW.1 ⟨hh, headAtSource_of_inr t⟩)
    · rw [propext ht]
      exact hW'
    · change W'.LastHead t'.HeadAtTarget ↔ W.LastHead t.HeadAtTarget
      rw [propext ht]
      exact hl

private theorem lastHead_of_inr {B : Set V} {b : B} :
    ∀ {x : V ⊕ B} (W : (G.historyVersion B).Walk x (Sum.inr b)) (h : Prop),
      (0 < W.length ∨ h) → W.LastHead h
  | _, .nil _, _, hh => hh.elim (fun h0 => by simp at h0) id
  | _, .cons t (.nil _), _, _ => headAtTarget_of_inr t
  | _, .cons s (.cons t' W), _, _ =>
    lastHead_of_inr (.cons t' W) s.HeadAtTarget (Or.inl (by simp))

private theorem exists_step_lift {B : Set V} {a b : V} (t : G.Step a b) :
    ∃ t' : (G.historyVersion B).Step (Sum.inl a) (Sum.inl b),
      (t'.HeadAtSource ↔ t.HeadAtSource) ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => exact ⟨.fwd (dir_lift h), by simp, by simp⟩
  | bwd h => exact ⟨.bwd (dir_lift h), by simp, by simp⟩
  | bi h => exact ⟨.bi (bi_lift h), by simp, by simp⟩

private theorem mem_An_lift {B C : Set V} {a : V} (h : a ∈ G.An C) :
    Sum.inl a ∈ (G.historyVersion B).An (Sum.inl '' C) := by
  have key : ∀ {a c : V}, Relation.ReflTransGen G.dir a c →
      Relation.ReflTransGen (G.historyVersion B).dir (Sum.inl a) (Sum.inl c) := by
    intro a c hac
    induction hac with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (dir_lift hbc)
  obtain ⟨c, hc, hac⟩ := mem_An.1 h
  exact mem_An.2 ⟨Sum.inl c, ⟨c, hc, rfl⟩, key hac⟩

private theorem exists_walk_lift {B C : Set V} {a b : V} (P : G.Walk a b) (h : Prop)
    (hP : P.InteriorFrom (G.An C) C h) :
    ∃ P' : (G.historyVersion B).Walk (Sum.inl a) (Sum.inl b),
      P'.InteriorFrom ((G.historyVersion B).An (Sum.inl '' C)) (Sum.inl '' C) h ∧
      (P'.LastHead h ↔ P.LastHead h) ∧ P'.sources = P.sources.map Sum.inl := by
  induction P generalizing h with
  | nil _ => exact ⟨.nil _, Walk.interiorFrom_nil.2 trivial, Iff.rfl, by simp⟩
  | @cons a c b t P ih =>
    rw [Walk.interiorFrom_cons] at hP
    obtain ⟨t', hs, ht⟩ := exists_step_lift (B := B) t
    obtain ⟨P', hP', hl, hsrc⟩ := ih _ hP.2.2
    refine ⟨.cons t' P', (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => mem_An_lift (hP.1 ⟨hh.1, hs.1 hh.2⟩), ?_, ?_⟩, ?_, by simp [hsrc]⟩
    · rintro hn ⟨c', hc', hca⟩
      exact hP.2.1 (fun hh => hn ⟨hh.1, hs.2 hh.2⟩) (Sum.inl.inj hca ▸ hc')
    · rw [propext ht]
      exact hP'
    · change P'.LastHead t'.HeadAtTarget ↔ P.LastHead t.HeadAtTarget
      rw [propext ht]
      exact hl

private theorem not_mInterior_of_forall {A B C : Set V}
    (hsep : ∀ α ∈ A, ∀ β ∈ B, ∀ w : G.Walk α β, ¬ w.MuConnecting C) {α : V} (hαA : α ∈ A)
    (hαC : α ∉ C) (b : B) (W : (G.historyVersion B).Walk (Sum.inl α) (Sum.inr b)) :
    ¬ W.MInterior (Sum.inl '' C) := by
  intro hint
  cases W with
  | @cons _ y _ s W₀ =>
    obtain ⟨s', -, ht⟩ : ∃ s' : G.Step α (proj B y),
        (s'.HeadAtSource ↔ s.HeadAtSource) ∧ (s'.HeadAtTarget ↔ s.HeadAtTarget) :=
      exists_step_proj s
    have hy : s.HeadAtTarget ∨ ∃ a : V, y = Sum.inl a := by
      rcases y with a | b'
      · exact .inr ⟨a, rfl⟩
      · exact .inl (headAtTarget_of_inr s)
    obtain ⟨W', hW', hl⟩ : ∃ W' : G.Walk (proj B y) b.1,
        W'.InteriorFrom (G.An C) C s.HeadAtTarget ∧
          (W'.LastHead s.HeadAtTarget ↔ W₀.LastHead s.HeadAtTarget) :=
      exists_walk_proj W₀ s.HeadAtTarget hy hint
    have hlast : W₀.LastHead s.HeadAtTarget := by
      cases W₀ with
      | nil => exact headAtTarget_of_inr s
      | cons t W₁ => exact lastHead_of_inr (.cons t W₁) _ (.inl (by simp))
    refine hsep α hαA b.1 b.2 (.cons s' W') ((Walk.muConnecting_cons _ _).2 ⟨hαC, ?_⟩)
    rw [Walk.openFrom_iff_interiorFrom_lastHead, propext ht]
    exact ⟨hW', hl.2 hlast⟩

/-- **Proposition D.2.** Let `G` be a DMG and `A, B, C ⊆ V`. Then `B` is `μ`-separated from
`A` given `C` in `G` if and only if `A \ C` and `B^p` are `m`-separated by `C` in the
`B`-history version `G(B)`. -/
theorem muSep_iff_mSep_historyVersion (G : DMG V) (A B C : Set V) :
    G.MuSep A B C ↔
      (G.historyVersion B).MSep (Sum.inl '' (A \ C)) (Set.range Sum.inr) (Sum.inl '' C) := by
  rw [muSep_iff, mSep_iff]
  constructor
  · rintro hsep _ ⟨α, ⟨hαA, hαC⟩, rfl⟩ _ ⟨b, rfl⟩ W ⟨-, hint⟩
    exact not_mInterior_of_forall hsep hαA hαC b W hint
  · intro hsep α hα β hβ w hw
    have hαC : α ∉ C := by
      cases w with
      | nil => exact (Walk.not_muConnecting_nil hw).elim
      | cons s w₀ => exact ((Walk.muConnecting_cons s w₀).1 hw).1
    rw [Walk.muConnecting_iff_interiorFrom] at hw
    obtain ⟨ρ, h1, h2, -, -⟩ := Walk.exists_nodup_openFrom _ w False le_rfl
      (Walk.openFrom_iff_interiorFrom_lastHead.2 hw)
    have hpos : 0 < ρ.length := by
      cases ρ with
      | nil => exact (Walk.openFrom_nil.1 h1).elim
      | cons s ρ₀ => simp
    obtain ⟨γ, P, t, rfl⟩ := ρ.exists_eq_append_step hpos
    rw [Walk.openFrom_iff_interiorFrom_lastHead, Walk.interiorFrom_append,
      Walk.lastHead_append, Walk.interiorFrom_cons] at h1
    obtain ⟨⟨hP, c1, c2, -⟩, htT⟩ := h1
    rw [Walk.sources_append, Walk.sources_cons, Walk.sources_nil] at h2
    obtain ⟨P', hP', hl', hs'⟩ := exists_walk_lift (B := B) P False hP
    obtain ⟨t', hts, htt⟩ : ∃ t' : (G.historyVersion B).Step (Sum.inl γ) (Sum.inr ⟨β, hβ⟩),
        (t'.HeadAtSource ↔ t.HeadAtSource) ∧ t'.HeadAtTarget := by
      cases t with
      | fwd h => exact ⟨.fwd (dir_lift_inr (b := ⟨β, hβ⟩) h), by simp, by simp⟩
      | bwd h => simp at htT
      | bi h => exact ⟨.bi (bi_lift_inr (b := ⟨β, hβ⟩) h), by simp, by simp⟩
    refine hsep (Sum.inl α) ⟨α, ⟨hα, hαC⟩, rfl⟩ (Sum.inr ⟨β, hβ⟩) ⟨_, rfl⟩
      (P'.append (.cons t' (.nil _))) ⟨?_, Walk.mInterior_of_interiorFrom ?_⟩
    · rw [Walk.isPath_iff, Walk.support_eq_sources_append, Walk.sources_append,
        Walk.sources_cons, Walk.sources_nil, hs', ← List.map_singleton (f := Sum.inl),
        ← List.map_append]
      refine List.nodup_append.2 ⟨h2.map Sum.inl_injective, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain rfl : y = _ := by simpa using hy
      exact Sum.inl_ne_inr hxy
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hP', fun hh => mem_An_lift (c1 ⟨hl'.1 hh.1, hts.1 hh.2⟩),
        fun hn ⟨c', hc', hcγ⟩ => c2 (fun hh => hn ⟨hl'.2 hh.1, hts.2 hh.2⟩)
          (Sum.inl.inj hcγ ▸ hc'), Walk.interiorFrom_nil.2 trivial⟩

/-- A version of Proposition D.2 for walks: `B` is `μ`-separated from `A` given `C` in `G` if
and only if there is no walk in `G(B)` between `A \ C` and `B^p` on which every collider is in
`An(C)` and no noncollider is in `C`. -/
theorem muSep_iff_forall_not_mInterior (G : DMG V) (A B C : Set V) :
    G.MuSep A B C ↔ ∀ x ∈ Sum.inl '' (A \ C), ∀ y ∈ Set.range (Sum.inr : B → V ⊕ B),
      ∀ W : (G.historyVersion B).Walk x y, ¬ W.MInterior (Sum.inl '' C) := by
  constructor
  · rw [muSep_iff]
    rintro hsep _ ⟨α, ⟨hαA, hαC⟩, rfl⟩ _ ⟨b, rfl⟩ W
    exact not_mInterior_of_forall hsep hαA hαC b W
  · intro h
    rw [muSep_iff_mSep_historyVersion, mSep_iff]
    exact fun x hx y hy W hW => h x hx y hy W hW.2

end DMG

end

end Papers.arxiv_1802_10163
