/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Basic
public import Mathlib.Data.Set.Image

/-!
# Latent projections and marginalization of DMGs

The latent projection of a DMG (Definition 3.8) and the main result of Section 3 of
arXiv:1802.10163v2: the latent projection represents the marginal independence model
(Theorem 3.12).
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- Auxiliary predicate for the latent projection. The proposition `h` records whether the edge
entering the first node `b` of `w` has a head at `b`. The predicate says that no node from `b`
onwards, except the final node, is in `O` or is a collider. -/
def Walk.NoCollFrom (O : Set V) : {b c : V} → Prop → G.Walk b c → Prop
  | _, _, _, .nil _ => True
  | b, _, h, .cons t w =>
    b ∉ O ∧ ¬ (h ∧ t.HeadAtSource) ∧ Walk.NoCollFrom O t.HeadAtTarget w

@[simp] theorem Walk.noCollFrom_nil {O : Set V} {b : V} {h : Prop} :
    (Walk.nil b : G.Walk b b).NoCollFrom O h ↔ True := Iff.rfl

theorem Walk.noCollFrom_cons {O : Set V} {b c d : V} {h : Prop} (t : G.Step b c)
    (w : G.Walk c d) :
    (Walk.cons t w).NoCollFrom O h ↔
      b ∉ O ∧ ¬ (h ∧ t.HeadAtSource) ∧ w.NoCollFrom O t.HeadAtTarget := Iff.rfl

theorem Walk.noCollFrom_append_walk {O : Set V} {b c d : V} (h : Prop) (u : G.Walk b c)
    (K : G.Walk c d) (hu : u.NoCollFrom O h) (hK : K.NoCollFrom O (u.LastHead h)) :
    (u.append K).NoCollFrom O h := by
  induction u generalizing h with
  | nil _ =>
    rw [Walk.nil_append]
    exact hK
  | cons t u ih =>
    rw [Walk.cons_append]
    exact ⟨hu.1, hu.2.1, ih _ K hu.2.2 hK⟩

theorem Walk.noCollFrom_append {O : Set V} {b c d : V} (h : Prop) (u : G.Walk b c)
    (t : G.Step c d) (hu : u.NoCollFrom O h) (hc : c ∉ O)
    (hn : ¬ (u.LastHead h ∧ t.HeadAtSource)) :
    (u.append (.cons t (.nil d))).NoCollFrom O h := by
  induction u generalizing h with
  | nil _ =>
    rw [Walk.nil_append]
    exact ⟨hc, hn, trivial⟩
  | cons t' u ih =>
    rw [Walk.cons_append]
    exact ⟨hu.1, hu.2.1, ih _ t hu.2.2 hc hn⟩

/-- A walk without colliders that starts with a tail ends with a head. -/
private theorem lastHead_of_noCollFrom {O : Set V} {b c : V} (h : Prop) (w : G.Walk b c)
    (hh : h) (hw : w.NoCollFrom O h) : w.LastHead h := by
  induction w generalizing h with
  | nil _ => exact hh
  | cons t w ih =>
    exact ih _ (t.headAtTarget_of_not_headAtSource fun ht => hw.2.1 ⟨hh, ht⟩) hw.2.2

/-- A walk without colliders that starts with a tail is a directed walk. -/
private theorem reflTransGen_of_noCollFrom {O : Set V} {b c : V} (h : Prop) (w : G.Walk b c)
    (hh : h) (hw : w.NoCollFrom O h) : Relation.ReflTransGen G.dir b c := by
  induction w generalizing h with
  | nil _ => exact .refl
  | cons t w ih =>
    have ht : ¬ t.HeadAtSource := fun ht => hw.2.1 ⟨hh, ht⟩
    exact .head (t.dir_of_not_headAtSource ht)
      (ih _ (t.headAtTarget_of_not_headAtSource ht) hw.2.2)

/-- Reversing a walk without colliders whose non-endpoint nodes are outside `O`. -/
private theorem exists_reverse {O : Set V} {a b c : V} (s : G.Step a b) (w : G.Walk b c)
    {α : V} (K : G.Walk a α) (hw : w.NoCollFrom O s.HeadAtTarget)
    (hK : K.NoCollFrom O s.HeadAtSource) :
    ∃ (x : V) (r : G.Step c x) (K' : G.Walk x α), K'.NoCollFrom O r.HeadAtTarget ∧
      (r.HeadAtSource ↔ w.LastHead s.HeadAtTarget) ∧
      (K'.LastHead r.HeadAtTarget ↔ K.LastHead s.HeadAtSource) := by
  induction w generalizing a with
  | nil _ =>
    refine ⟨_, s.reverse, K, ?_, ?_, ?_⟩
    · rw [Step.reverse_headAtTarget]; exact hK
    · rw [Step.reverse_headAtSource]; exact Iff.rfl
    · rw [Step.reverse_headAtTarget]
  | cons t w ih =>
    obtain ⟨x, r, K', h1, h2, h3⟩ := ih t (.cons s.reverse K) hw.2.2
      ⟨hw.1, fun hh => hw.2.1 ⟨by simpa using hh.2, hh.1⟩, by
        rw [Step.reverse_headAtTarget]; exact hK⟩
    refine ⟨x, r, K', h1, h2, h3.trans ?_⟩
    change K.LastHead s.reverse.HeadAtTarget ↔ K.LastHead s.HeadAtSource
    rw [Step.reverse_headAtTarget]

/-- The latent projection `m(G, O)` of `G` on `O` (Definition 3.8). There is an edge between
`α` and `β` in the latent projection if and only if there is an endpoint-identical nontrivial
walk between `α` and `β` in `G` with no colliders and such that every non-endpoint node is
outside `O`. -/
def latentProjection (G : DMG V) (O : Set V) : DMG O :=
  ofRel
    (fun α β : O => ∃ (x : V) (s : G.Step α x) (w : G.Walk x β),
      ¬ s.HeadAtSource ∧ w.NoCollFrom O s.HeadAtTarget ∧ w.LastHead s.HeadAtTarget)
    (fun α β : O => ∃ (x : V) (s : G.Step α x) (w : G.Walk x β),
      s.HeadAtSource ∧ w.NoCollFrom O s.HeadAtTarget ∧ w.LastHead s.HeadAtTarget)
    (by
      rintro α β ⟨x, s, w, hs, hw, hl⟩
      obtain ⟨y, r, K', h1, h2, h3⟩ := exists_reverse s w (.nil α.1) hw trivial
      exact ⟨y, r, K', h2.2 hl, h1, h3.2 hs⟩)

theorem latentProjection_dir_iff {O : Set V} {α β : O} :
    (G.latentProjection O).dir α β ↔ ∃ (x : V) (s : G.Step α x) (w : G.Walk x β),
      ¬ s.HeadAtSource ∧ w.NoCollFrom O s.HeadAtTarget ∧ w.LastHead s.HeadAtTarget := Iff.rfl

theorem latentProjection_bi_iff {O : Set V} {α β : O} :
    (G.latentProjection O).bi α β ↔ ∃ (x : V) (s : G.Step α x) (w : G.Walk x β),
      s.HeadAtSource ∧ w.NoCollFrom O s.HeadAtTarget ∧ w.LastHead s.HeadAtTarget := Iff.rfl

/-- A walk in `G` between nodes of `O` without colliders and with all non-endpoint nodes
outside `O` gives an endpoint-identical edge of the latent projection. -/
private theorem exists_step_of_segment (O : Set V) {δ b x : V} (hδ : δ ∈ O) (hb : b ∈ O)
    (s0 : G.Step δ x) (u : G.Walk x b) (hu : u.NoCollFrom O s0.HeadAtTarget) :
    ∃ T : (G.latentProjection O).Step ⟨δ, hδ⟩ ⟨b, hb⟩,
      (T.HeadAtSource ↔ s0.HeadAtSource) ∧ (T.HeadAtTarget ↔ u.LastHead s0.HeadAtTarget) := by
  by_cases hl : u.LastHead s0.HeadAtTarget
  · by_cases hs : s0.HeadAtSource
    · exact ⟨.bi (latentProjection_bi_iff.2 ⟨x, s0, u, hs, hu, hl⟩), by simp [hs], by simp [hl]⟩
    · exact ⟨.fwd (latentProjection_dir_iff.2 ⟨x, s0, u, hs, hu, hl⟩), by simp [hs], by simp [hl]⟩
  · have hs : s0.HeadAtSource := by
      by_contra hs
      exact hl (lastHead_of_noCollFrom _ u (s0.headAtTarget_of_not_headAtSource hs) hu)
    obtain ⟨y, r, K', h1, h2, h3⟩ := exists_reverse s0 u (.nil δ) hu trivial
    exact ⟨.bwd (latentProjection_dir_iff.2 ⟨y, r, K', fun hr => hl (h2.1 hr), h1, h3.2 hs⟩),
      by simp [hs], by simp [hl]⟩

/-- Every edge of the latent projection comes from an endpoint-identical walk in `G` without
colliders and with all non-endpoint nodes outside `O`. -/
private theorem exists_segment_of_step (O : Set V) {α β : O}
    (T : (G.latentProjection O).Step α β) :
    ∃ (x : V) (s0 : G.Step α.1 x) (u : G.Walk x β.1), u.NoCollFrom O s0.HeadAtTarget ∧
      (s0.HeadAtSource ↔ T.HeadAtSource) ∧ (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget) := by
  cases T with
  | fwd h =>
    obtain ⟨x, s, w, hs, hw, hl⟩ := latentProjection_dir_iff.1 h
    exact ⟨x, s, w, hw, by simp [hs], by simp [hl]⟩
  | bwd h =>
    obtain ⟨x, s, w, hs, hw, hl⟩ := latentProjection_dir_iff.1 h
    obtain ⟨y, r, K', h1, h2, h3⟩ := exists_reverse s w (.nil β.1) hw trivial
    refine ⟨y, r, K', h1, by simp [h2, hl], ?_⟩
    rw [h3, Step.headAtTarget_bwd]
    exact ⟨fun hh => hs hh, False.elim⟩
  | bi h =>
    obtain ⟨x, s, w, hs, hw, hl⟩ := latentProjection_bi_iff.1 h
    exact ⟨x, s, w, hw, by simp [hs], by simp [hl]⟩

private theorem openFrom_append_of_noCollFrom {O D C : Set V} (hC : C ⊆ O) {b c e : V}
    (h : Prop) (u : G.Walk b c) (K : G.Walk c e) (hu : u.NoCollFrom O h)
    (hK : K.OpenFrom D C (u.LastHead h)) : (u.append K).OpenFrom D C h := by
  induction u generalizing h with
  | nil _ =>
    rw [Walk.nil_append]
    exact hK
  | cons t u ih =>
    rw [Walk.cons_append, Walk.openFrom_cons]
    exact ⟨fun hh => absurd hh hu.2.1, fun _ hb => hu.1 (hC hb), ih _ K hu.2.2 hK⟩

private theorem image_val_subset {O : Set V} (C : Set O) : Subtype.val '' C ⊆ O := by
  rintro _ ⟨c, _, rfl⟩
  exact c.2

private theorem mem_image_val_iff {O : Set V} (C : Set O) (a : O) :
    a.1 ∈ Subtype.val '' C ↔ a ∈ C :=
  ⟨fun ⟨_, hc, hca⟩ => Subtype.ext hca ▸ hc, fun h => ⟨a, h, rfl⟩⟩

private theorem reflTransGen_of_latentProjection_dir {O : Set V} {α β : O}
    (h : (G.latentProjection O).dir α β) : Relation.ReflTransGen G.dir α.1 β.1 := by
  obtain ⟨x, s, w, hs, hw, _⟩ := latentProjection_dir_iff.1 h
  exact .head (s.dir_of_not_headAtSource hs)
    (reflTransGen_of_noCollFrom _ w (s.headAtTarget_of_not_headAtSource hs) hw)

private theorem reflTransGen_of_latentProjection {O : Set V} {a c : O}
    (h : Relation.ReflTransGen (G.latentProjection O).dir a c) :
    Relation.ReflTransGen G.dir a.1 c.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (reflTransGen_of_latentProjection_dir hbc)

/-- Ancestry in the latent projection implies ancestry in `G` (one direction of
Proposition 3.11, for sets). -/
theorem An_of_An_latentProjection {O : Set V} (C : Set O) {a : O}
    (ha : a ∈ (G.latentProjection O).An C) : a.1 ∈ G.An (Subtype.val '' C) := by
  obtain ⟨c, hc, hac⟩ := mem_An.1 ha
  exact mem_An.2 ⟨c.1, ⟨c, hc, rfl⟩, reflTransGen_of_latentProjection hac⟩

private theorem exists_walk_of_latentProjection {O : Set V} (C : Set O) {y z : O} (h : Prop)
    (W : (G.latentProjection O).Walk y z)
    (hW : W.OpenFrom ((G.latentProjection O).An C) C h) :
    ∃ W' : G.Walk y.1 z.1,
      W'.OpenFrom (G.An (Subtype.val '' C)) (Subtype.val '' C) h := by
  induction W generalizing h with
  | nil _ => exact ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hW)⟩
  | cons T W ih =>
    rename_i y y' z
    rw [Walk.openFrom_cons] at hW
    obtain ⟨W2, hW2⟩ := ih _ hW.2.2
    obtain ⟨x, s0, u, hu, hs, hl⟩ := exists_segment_of_step O T
    refine ⟨.cons s0 (u.append W2), ?_⟩
    rw [Walk.openFrom_cons]
    refine ⟨fun hh => An_of_An_latentProjection C (hW.1 ⟨hh.1, hs.1 hh.2⟩), fun hn hy => ?_,
      openFrom_append_of_noCollFrom (image_val_subset C) _ u W2 hu ?_⟩
    · exact hW.2.1 (fun hh => hn ⟨hh.1, hs.2 hh.2⟩) ((mem_image_val_iff C y).1 hy)
    · rw [propext hl]; exact hW2

private theorem exists_latentProjection_walk {O : Set V} (C : Set O) :
    ∀ {b c : V} (w : G.Walk b c) (hc : c ∈ O) {δ x : V} (hδ : δ ∈ O) (s0 : G.Step δ x)
      (u : G.Walk x b), u.NoCollFrom O s0.HeadAtTarget →
      w.OpenFrom (Subtype.val '' C) (Subtype.val '' C) (u.LastHead s0.HeadAtTarget) →
      ∃ (y : O) (T : (G.latentProjection O).Step ⟨δ, hδ⟩ y)
        (W : (G.latentProjection O).Walk y ⟨c, hc⟩),
        (T.HeadAtSource ↔ s0.HeadAtSource) ∧ W.OpenFrom C C T.HeadAtTarget
  | _, _, .nil _, hc, _, _, hδ, s0, u, hu, hw => by
    obtain ⟨T, hT1, hT2⟩ := exists_step_of_segment O hδ hc s0 u hu
    exact ⟨_, T, .nil _, hT1, Walk.openFrom_nil.2 (hT2.2 (Walk.openFrom_nil.1 hw))⟩
  | b, _, .cons t w, hc, _, _, hδ, s0, u, hu, hw => by
    rw [Walk.openFrom_cons] at hw
    by_cases hb : b ∈ O
    · obtain ⟨T1, hT1s, hT1t⟩ := exists_step_of_segment O hδ hb s0 u hu
      obtain ⟨y, T2, W2, hT2, hW2⟩ :=
        exists_latentProjection_walk C w hc hb t (.nil _) trivial hw.2.2
      refine ⟨_, T1, .cons T2 W2, hT1s, ?_⟩
      rw [Walk.openFrom_cons]
      refine ⟨fun hh => ?_, fun hn hmem => ?_, hW2⟩
      · exact (mem_image_val_iff C ⟨b, hb⟩).1 (hw.1 ⟨hT1t.1 hh.1, hT2.1 hh.2⟩)
      · exact hw.2.1 (fun hh => hn ⟨hT1t.2 hh.1, hT2.2 hh.2⟩)
          ((mem_image_val_iff C ⟨b, hb⟩).2 hmem)
    · have hncol : ¬ (u.LastHead s0.HeadAtTarget ∧ t.HeadAtSource) :=
        fun hh => hb (image_val_subset C (hw.1 hh))
      refine exists_latentProjection_walk C w hc hδ s0 (u.append (.cons t (.nil _)))
        (Walk.noCollFrom_append _ u t hu hb hncol) ?_
      rw [Walk.lastHead_append]
      exact hw.2.2

private theorem exists_muConnecting_latentProjection {O : Set V} (C : Set O) {α β : V}
    (hα : α ∈ O) (hβ : β ∈ O) (w : G.Walk α β) (hw : w.MuConnecting (Subtype.val '' C)) :
    ∃ W : (G.latentProjection O).Walk ⟨α, hα⟩ ⟨β, hβ⟩, W.MuConnecting C := by
  cases w with
  | nil => exact (Walk.not_muConnecting_nil hw).elim
  | cons s w =>
    rw [Walk.muConnecting_cons] at hw
    obtain ⟨w', hw'⟩ := Walk.exists_openFrom_colliders_mem _ w hw.2
    obtain ⟨y, T, W, -, hW⟩ := exists_latentProjection_walk C w' hβ hα s (.nil _) trivial hw'
    refine ⟨.cons T W, (Walk.muConnecting_cons T W).2 ⟨fun h => hw.1 ?_, hW.mono (subset_An _ C)⟩⟩
    exact (mem_image_val_iff C ⟨α, hα⟩).2 h

private theorem exists_muConnecting_of_latentProjection {O : Set V} (C : Set O) {a b : O}
    (W : (G.latentProjection O).Walk a b) (hW : W.MuConnecting C) :
    ∃ w : G.Walk a.1 b.1, w.MuConnecting (Subtype.val '' C) := by
  cases W with
  | nil => exact (Walk.not_muConnecting_nil hW).elim
  | cons T W =>
    rw [Walk.muConnecting_cons] at hW
    obtain ⟨x, s0, u, hu, -, hl⟩ := exists_segment_of_step O T
    obtain ⟨W', hW'⟩ := exists_walk_of_latentProjection C _ W hW.2
    refine ⟨.cons s0 (u.append W'), (Walk.muConnecting_cons _ _).2
      ⟨fun h => hW.1 ((mem_image_val_iff C a).1 h),
        openFrom_append_of_noCollFrom (image_val_subset C) _ u W' hu ?_⟩⟩
    rw [propext hl]
    exact hW'

/-- **Theorem 3.12.** Let `O ⊆ V` and let `M = m(G, O)` be the latent projection of `G` on
`O`. For `A, B, C ⊆ O`, `B` is `μ`-separated from `A` given `C` in `G` if and only if `B` is
`μ`-separated from `A` given `C` in `M`. -/
theorem muSep_latentProjection_iff (G : DMG V) (O : Set V) (A B C : Set O) :
    G.MuSep (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C) ↔
      (G.latentProjection O).MuSep A B C := by
  rw [muSep_iff, muSep_iff]
  constructor
  · intro hG a ha b hb W hW
    obtain ⟨w, hw⟩ := exists_muConnecting_of_latentProjection C W hW
    exact hG a.1 ⟨a, ha, rfl⟩ b.1 ⟨b, hb, rfl⟩ w hw
  · rintro hM _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ w hw
    obtain ⟨W, hW⟩ := exists_muConnecting_latentProjection C a.2 b.2 w hw
    exact hM a ha b hb W hW

/-- If every edge of `G'` can be replaced by an endpoint-identical walk in `G` without colliders
and with all non-endpoint nodes outside `O`, then the same holds for every walk in `G'` without
colliders and with all non-endpoint nodes outside `O`. -/
theorem exists_walk_of_segments {G G' : DMG V} {O : Set V}
    (hseg : ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget))
    {b c : V} (h : Prop) (W : G'.Walk b c) (hW : W.NoCollFrom O h) :
    ∃ W' : G.Walk b c, W'.NoCollFrom O h ∧ (W'.LastHead h ↔ W.LastHead h) := by
  induction W generalizing h with
  | nil _ => exact ⟨.nil _, trivial, Iff.rfl⟩
  | cons T W ih =>
    obtain ⟨W2, hW2, hL2⟩ := ih _ hW.2.2
    obtain ⟨x, s0, u, hu, hs, hl⟩ := hseg _ _ T
    refine ⟨.cons s0 (u.append W2), ⟨hW.1, fun hh => hW.2.1 ⟨hh.1, hs.1 hh.2⟩,
      Walk.noCollFrom_append_walk _ u W2 hu (by rw [propext hl]; exact hW2)⟩, ?_⟩
    change (u.append W2).LastHead s0.HeadAtTarget ↔ W.LastHead T.HeadAtTarget
    rw [Walk.lastHead_append_walk, propext hl]
    exact hL2

/-- Under the hypothesis of `exists_walk_of_segments`, every directed edge of the latent
projection of `G'` is in the latent projection of `G`. -/
theorem latentProjection_dir_of_segments {G G' : DMG V} {O : Set V}
    (hseg : ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget))
    {a b : O} (h : (G'.latentProjection O).dir a b) : (G.latentProjection O).dir a b := by
  obtain ⟨x, s, w, hs, hw, hl⟩ := latentProjection_dir_iff.1 h
  obtain ⟨x', s0, u, hu, hs0, hl0⟩ := hseg _ _ s
  obtain ⟨W', hW', hL'⟩ := exists_walk_of_segments hseg _ w hw
  refine latentProjection_dir_iff.2 ⟨x', s0, u.append W', fun hh => hs (hs0.1 hh),
    Walk.noCollFrom_append_walk _ u W' hu (by rw [propext hl0]; exact hW'), ?_⟩
  rw [Walk.lastHead_append_walk, propext hl0]
  exact hL'.2 hl

/-- Under the hypothesis of `exists_walk_of_segments`, every bidirected edge of the latent
projection of `G'` is in the latent projection of `G`. -/
theorem latentProjection_bi_of_segments {G G' : DMG V} {O : Set V}
    (hseg : ∀ (a b : V) (T : G'.Step a b), ∃ (x : V) (s0 : G.Step a x) (u : G.Walk x b),
      u.NoCollFrom O s0.HeadAtTarget ∧ (s0.HeadAtSource ↔ T.HeadAtSource) ∧
        (u.LastHead s0.HeadAtTarget ↔ T.HeadAtTarget))
    {a b : O} (h : (G'.latentProjection O).bi a b) : (G.latentProjection O).bi a b := by
  obtain ⟨x, s, w, hs, hw, hl⟩ := latentProjection_bi_iff.1 h
  obtain ⟨x', s0, u, hu, hs0, hl0⟩ := hseg _ _ s
  obtain ⟨W', hW', hL'⟩ := exists_walk_of_segments hseg _ w hw
  refine latentProjection_bi_iff.2 ⟨x', s0, u.append W', hs0.2 hs,
    Walk.noCollFrom_append_walk _ u W' hu (by rw [propext hl0]; exact hW'), ?_⟩
  rw [Walk.lastHead_append_walk, propext hl0]
  exact hL'.2 hl

/-- Equation (3.1) for the latent projection: `I(m(G, O)) = (I(G))^O`, where subsets of `O`
are identified with their images in `V`. -/
theorem mem_indepModel_latentProjection_iff (G : DMG V) (O : Set V) (A B C : Set O) :
    (A, B, C) ∈ (G.latentProjection O).indepModel ↔
      (Subtype.val '' A, Subtype.val '' B, Subtype.val '' C) ∈ G.indepModel.marginal O := by
  rw [mem_indepModel, IndepModel.mem_marginal, mem_indepModel, muSep_latentProjection_iff]
  exact ⟨fun h => ⟨h, image_val_subset A, image_val_subset B, image_val_subset C⟩, fun h => h.1⟩

/-- **Proposition 3.9.** The latent projection of a DMG is a DMG (this is part of the
definition `latentProjection`), and if `G` satisfies property (3.3) then so does its latent
projection. -/
theorem biLoopClosed_latentProjection (hG : G.BiLoopClosed) (O : Set V) :
    (G.latentProjection O).BiLoopClosed := by
  rw [biLoopClosed_iff]
  intro α β h
  obtain ⟨x, s, w, hs, hw, hl⟩ := latentProjection_bi_iff.1 h
  rw [latentProjection_bi_iff]
  cases s with
  | fwd _ => simp at hs
  | bwd hx =>
    cases w with
    | nil => simp [Walk.LastHead] at hl
    | cons t w =>
      exact ⟨x, .bwd hx, .cons (.fwd hx) (.nil _), by simp, ⟨hw.1, by simp, trivial⟩,
        by simp [Walk.LastHead]⟩
  | bi hx =>
    exact ⟨α.1, .bi (biLoopClosed_iff.1 hG hx), .nil _, by simp, trivial,
      by simp [Walk.LastHead]⟩

private theorem reflTransGen_latentProjection_of {O : Set V} {b c : V}
    (hbc : Relation.ReflTransGen G.dir b c) (hc : c ∈ O) :
    ∀ {δ x : V} (hδ : δ ∈ O) (s0 : G.Step δ x) (u : G.Walk x b), ¬ s0.HeadAtSource →
      u.NoCollFrom O s0.HeadAtTarget → u.LastHead s0.HeadAtTarget →
      Relation.ReflTransGen (G.latentProjection O).dir ⟨δ, hδ⟩ ⟨c, hc⟩ := by
  induction hbc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro δ x hδ s0 u hs hu hl
    exact .single (latentProjection_dir_iff.2 ⟨x, s0, u, hs, hu, hl⟩)
  | @head b y hby _ ih =>
    intro δ x hδ s0 u hs hu hl
    by_cases hb : b ∈ O
    · have hδb : (G.latentProjection O).dir ⟨δ, hδ⟩ ⟨b, hb⟩ :=
        latentProjection_dir_iff.2 ⟨x, s0, u, hs, hu, hl⟩
      exact .head hδb (ih hb (.fwd hby) (.nil _) (by simp) trivial (by simp [Walk.LastHead]))
    · refine ih hδ s0 (u.append (.cons (.fwd hby) (.nil _))) hs
        (Walk.noCollFrom_append _ u _ hu hb (by simp)) ?_
      rw [Walk.lastHead_append]
      simp

/-- **Proposition 3.11.** Let `O ⊆ V`, `M = m(G, O)` and `α, β ∈ O`. Then `α ∈ An_G(β)` if and
only if `α ∈ An_M(β)`. -/
theorem mem_An_latentProjection_iff {O : Set V} (α β : O) :
    α.1 ∈ G.An {β.1} ↔ α ∈ (G.latentProjection O).An {β} := by
  constructor
  · intro h
    obtain ⟨c, hc, hαc⟩ := mem_An.1 h
    obtain rfl : c = β.1 := hc
    refine mem_An.2 ⟨β, rfl, ?_⟩
    rcases Relation.ReflTransGen.cases_head hαc with heq | ⟨y, hαy, hyβ⟩
    · have hαβ : α = β := Subtype.ext heq
      rw [hαβ]
    · exact reflTransGen_latentProjection_of hyβ β.2 α.2 (.fwd hαy) (.nil _) (by simp) trivial
        (by simp [Walk.LastHead])
  · intro h
    have h' := An_of_An_latentProjection {β} h
    rwa [Set.image_singleton] at h'

end DMG

end

end Papers.arxiv_1802_10163
