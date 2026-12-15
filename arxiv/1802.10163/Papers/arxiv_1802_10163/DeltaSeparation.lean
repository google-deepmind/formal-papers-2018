/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.WalkMap

/-!
# Relation to `δ`-separation

Section A of the supplementary material of arXiv:1802.10163v2: the bereaved graph
(Definition A.1), `δ`-separation, the equivalence (A.1) between `δ`-separation given `C` and
`μ`-separation given `C ∪ B`, the remarks that for `δ`-separation walks can be replaced by
paths and that the condition of a head at the final node is obsolete, and the example showing
that `δ*`-separation can separate `{α, β}` from `{α}` in the graph `α → β`.

The source considers directed graphs. The definitions and results below are stated for DMGs;
the bereaved graph keeps all bidirected edges.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- The `B`-bereaved graph `G^B` (Definition A.1): the graph obtained from `G` by removing
every directed edge with a tail at a node in `B`, except loops. -/
def bereaved (G : DMG V) (B : Set V) : DMG V :=
  ofRel (fun a b => G.dir a b ∧ (a ∈ B → a = b)) G.bi G.bi_symm

theorem bereaved_dir_iff {B : Set V} {a b : V} :
    (G.bereaved B).dir a b ↔ G.dir a b ∧ (a ∈ B → a = b) := Iff.rfl

theorem bereaved_bi_iff {B : Set V} {a b : V} : (G.bereaved B).bi a b ↔ G.bi a b := Iff.rfl

/-- `δ`-separation (Section A): `B` is `δ`-separated from `A` by `C` if there is no
`μ`-connecting walk from `A` to `B` given `C` in the bereaved graph `G^B`. The source uses
this for disjoint sets `A`, `B`, `C`. The same condition for sets with `A ∩ C = ∅` is called
`δ*`-separation. -/
def DeltaSep (G : DMG V) (A B C : Set V) : Prop := (G.bereaved B).MuSep A B C

theorem deltaSep_iff {A B C : Set V} : G.DeltaSep A B C ↔ (G.bereaved B).MuSep A B C := Iff.rfl

/-- An edge of `G` between `x ∉ B` and `y` which, if `y ∈ B`, has a head at `y`, is an edge of
the bereaved graph `G^B`. -/
private theorem exists_step_bereaved {B : Set V} {x y : V} (t : G.Step x y) (hx : x ∉ B)
    (hy : y ∈ B → t.HeadAtTarget) :
    ∃ t' : (G.bereaved B).Step x y, (t'.HeadAtSource ↔ t.HeadAtSource) ∧
      (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd hd => exact ⟨.fwd (bereaved_dir_iff.2 ⟨hd, fun hxB => absurd hxB hx⟩), by simp, by simp⟩
  | bwd hd =>
    refine ⟨.bwd (bereaved_dir_iff.2 ⟨hd, fun hyB => ?_⟩), by simp, by simp⟩
    have := hy hyB
    simp at this
  | bi hb => exact ⟨.bi (bereaved_bi_iff.2 hb), by simp, by simp⟩

/-- An edge of the bereaved graph `G^B` from `x ∉ B` to `y ∈ B` has a head at `y`. -/
private theorem headAtTarget_of_bereaved {B : Set V} {x y : V} (t : (G.bereaved B).Step x y)
    (hx : x ∉ B) (hy : y ∈ B) : t.HeadAtTarget := by
  cases t with
  | fwd _ => simp
  | bwd hd => exact absurd ((bereaved_dir_iff.1 hd).2 hy ▸ hy) hx
  | bi _ => simp

/-- The first step in the proof of (A.1). The subwalk of a `δ`-connecting walk in `G^B` from
its first node to the first node in `B` is present in `G` and satisfies the conditions of a
`μ`-connecting walk given `C ∪ B`. -/
private theorem exists_openFrom_of_bereaved {B C : Set V} :
    ∀ {x β : V} (w : (G.bereaved B).Walk x β) (h : Prop), β ∈ B → x ∉ B →
      w.OpenFrom ((G.bereaved B).An C) C h →
      ∃ b ∈ B, ∃ w' : G.Walk x b, w'.OpenFrom (G.An (C ∪ B)) (C ∪ B) h := by
  intro x β w
  induction w with
  | nil _ => exact fun h hβ hx _ => absurd hβ hx
  | @cons x y β t w ih =>
    intro h hβ hx hw
    rw [Walk.openFrom_cons] at hw
    have hAn : (G.bereaved B).An C ⊆ G.An (C ∪ B) := fun v hv =>
      G.An_mono Set.subset_union_left
        (An_subset_of_le (fun a b hab => (bereaved_dir_iff.1 hab).1) C hv)
    have c1 : h ∧ t.HeadAtSource → x ∈ G.An (C ∪ B) := fun hh => hAn (hw.1 hh)
    have c2 : ¬ (h ∧ t.HeadAtSource) → x ∉ C ∪ B := fun hn hxCB =>
      hxCB.elim (hw.2.1 hn) hx
    by_cases hy : y ∈ B
    · refine ⟨y, hy, .cons (t.map (fun a b hab => (bereaved_dir_iff.1 hab).1)
        (fun a b hab => bereaved_bi_iff.1 hab)) (.nil _), ?_⟩
      rw [Walk.openFrom_cons, Step.map_headAtSource, Step.map_headAtTarget, Walk.openFrom_nil]
      exact ⟨c1, c2, headAtTarget_of_bereaved t hx hy⟩
    · obtain ⟨b, hb, w', hw'⟩ := ih _ hβ hy hw.2.2
      refine ⟨b, hb, .cons (t.map (fun a b hab => (bereaved_dir_iff.1 hab).1)
        (fun a b hab => bereaved_bi_iff.1 hab)) w', ?_⟩
      rw [Walk.openFrom_cons, Step.map_headAtSource, Step.map_headAtTarget]
      exact ⟨c1, c2, hw'⟩

/-- A directed path in `G` to a node of `C ∪ B`, cut at its first node in `C ∪ B`, is a
directed path in the bereaved graph `G^B`. -/
private theorem exists_reflTransGen_bereaved {B C : Set V} {x c : V}
    (h : Relation.ReflTransGen G.dir x c) (hc : c ∈ C ∪ B) :
    ∃ c' ∈ C ∪ B, Relation.ReflTransGen (G.bereaved B).dir x c' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨c, hc, .refl⟩
  | @head x x₁ hxx₁ _ ih =>
    by_cases hx : x ∈ C ∪ B
    · exact ⟨x, hx, .refl⟩
    · obtain ⟨c', hc', hpath⟩ := ih
      exact ⟨c', hc',
        .head (bereaved_dir_iff.2 ⟨hxx₁, fun hxB => absurd (Or.inr hxB) hx⟩) hpath⟩

/-- A nontrivial directed path starting in a node that is not an ancestor of `C` is open given
`C`, whatever edge enters its first node. -/
private theorem exists_openFrom_of_dir {H : DMG V} {C : Set V} {y c : V}
    (hyc : Relation.ReflTransGen H.dir y c) :
    ∀ {x : V}, x ∉ H.An C → H.dir x y → ∀ h : Prop,
      ∃ w : H.Walk x c, w.OpenFrom (H.An C) C h := by
  induction hyc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro x hx hxy h
    exact ⟨.cons (.fwd hxy) (.nil _), (Walk.openFrom_cons _ _).2
      ⟨fun hh => absurd hh.2 (by simp), fun _ hxC => hx (H.subset_An C hxC), by simp⟩⟩
  | @head y y₁ hyy₁ _ ih =>
    intro x hx hxy h
    obtain ⟨w, hw⟩ := ih (fun hy => hx (An_of_dir hxy hy)) hyy₁ True
    exact ⟨.cons (.fwd hxy) w, (Walk.openFrom_cons _ _).2
      ⟨fun hh => absurd hh.2 (by simp), fun _ hxC => hx (H.subset_An C hxC),
        by simpa using hw⟩⟩

/-- The second step in the proof of (A.1). Let `ω` be a `μ`-connecting walk in `G` given
`C ∪ B`. The first time `ω` enters `B` it has a head at the node in `B`, and the subwalk of
`ω` up to this node is present in the bereaved graph `G^B`.

The source concludes that this subwalk is `δ`-connecting. This need not be the case: a
collider on the subwalk is an ancestor of `C ∪ B` in `G`, but it need not be an ancestor of
`C` in `G^B`. If `x` is the first collider that is not an ancestor of `C` in `G^B`, then there
is a directed path in `G^B` from `x` to a node `b ∈ B`, none of whose nodes are in `C`, and
the subwalk of `ω` up to `x` composed with this directed path is `δ`-connecting. -/
private theorem exists_openFrom_bereaved {B C : Set V} :
    ∀ {x β : V} (w : G.Walk x β) (h : Prop), β ∈ B → x ∉ B →
      w.OpenFrom (G.An (C ∪ B)) (C ∪ B) h →
      ∃ b ∈ B, ∃ w' : (G.bereaved B).Walk x b, w'.OpenFrom ((G.bereaved B).An C) C h := by
  intro x β w
  induction w with
  | nil _ => exact fun h hβ hx _ => absurd hβ hx
  | @cons x y β t w ih =>
    intro h hβ hx hw
    rw [Walk.openFrom_cons] at hw
    -- the node `x` followed by an edge `t'` of `G^B` and an open walk in `G^B`
    have fin : ∀ {b : V} (t' : (G.bereaved B).Step x y) (w' : (G.bereaved B).Walk y b),
        b ∈ B → (t'.HeadAtSource ↔ t.HeadAtSource) →
        w'.OpenFrom ((G.bereaved B).An C) C t'.HeadAtTarget →
        ∃ b ∈ B, ∃ w'' : (G.bereaved B).Walk x b,
          w''.OpenFrom ((G.bereaved B).An C) C h := by
      intro b t' w' hb hs hw'
      by_cases hcol : h ∧ t.HeadAtSource
      · by_cases hxAn : x ∈ (G.bereaved B).An C
        · exact ⟨b, hb, .cons t' w', (Walk.openFrom_cons _ _).2
            ⟨fun _ => hxAn, fun hn => absurd ⟨hcol.1, hs.2 hcol.2⟩ hn, hw'⟩⟩
        · -- `x` is a collider that is not an ancestor of `C` in `G^B`
          obtain ⟨c, hc, hxc⟩ := mem_An.1 (hw.1 hcol)
          obtain ⟨c', hc', hpath⟩ := exists_reflTransGen_bereaved (B := B) hxc hc
          rcases hc' with hc' | hc'
          · exact absurd (mem_An.2 ⟨c', hc', hpath⟩) hxAn
          · rcases Relation.ReflTransGen.cases_head hpath with hxc' | ⟨y', hxy', hy'c⟩
            · exact absurd (hxc' ▸ hc') hx
            · obtain ⟨w'', hw''⟩ := exists_openFrom_of_dir hy'c hxAn hxy' h
              exact ⟨c', hc', w'', hw''⟩
      · exact ⟨b, hb, .cons t' w', (Walk.openFrom_cons _ _).2
          ⟨fun hh => absurd ⟨hh.1, hs.1 hh.2⟩ hcol, fun _ hxC => hw.2.1 hcol (Or.inl hxC),
            hw'⟩⟩
    by_cases hy : y ∈ B
    · -- the first time the walk enters `B` it has a head at the node in `B`
      have ht : t.HeadAtTarget := by
        by_contra hn
        cases w with
        | nil => exact hn (Walk.openFrom_nil.1 hw.2.2)
        | cons s w₂ =>
          exact ((Walk.openFrom_cons s w₂).1 hw.2.2).2.1 (fun hh => hn hh.1) (Or.inr hy)
      obtain ⟨t', hs, htg⟩ := exists_step_bereaved t hx fun _ => ht
      exact fin t' (.nil _) hy hs (Walk.openFrom_nil.2 (htg.2 ht))
    · obtain ⟨b, hb, w', hw'⟩ := ih _ hβ hy hw.2.2
      obtain ⟨t', hs, htg⟩ := exists_step_bereaved t hx fun hyB => absurd hyB hy
      exact fin t' w' hb hs (by rw [propext htg]; exact hw')

/-- **Equation (A.1).** Let `A` and `B` be disjoint. Then `B` is `μ`-separated from `A` given
`C ∪ B` in `G` if and only if `B` is `δ`-separated from `A` given `C` in `G`.

The source states this for a DG and disjoint sets `A`, `B`, `C`. -/
theorem muSep_union_iff_deltaSep (G : DMG V) {A B : Set V} (C : Set V) (hAB : Disjoint A B) :
    G.MuSep A B (C ∪ B) ↔ G.DeltaSep A B C := by
  rw [deltaSep_iff, muSep_iff, muSep_iff]
  constructor
  · intro h α hα β hβ ω hω
    rw [Walk.muConnecting_iff_openFrom] at hω
    obtain ⟨b, hb, w', hw'⟩ :=
      exists_openFrom_of_bereaved ω False hβ (Set.disjoint_left.1 hAB hα) hω
    exact h α hα b hb w' (Walk.muConnecting_iff_openFrom.2 hw')
  · intro h α hα β hβ ω hω
    rw [Walk.muConnecting_iff_openFrom] at hω
    obtain ⟨b, hb, w', hw'⟩ :=
      exists_openFrom_bereaved ω False hβ (Set.disjoint_left.1 hAB hα) hω
    exact h α hα b hb w' (Walk.muConnecting_iff_openFrom.2 hw')

/-- In the bereaved graph `G^B`, the subwalk of a walk from `x ∉ B` to a node of `B` up to
its first node in `B` has a head at its final node. -/
private theorem exists_openFrom_prefix {B C : Set V} :
    ∀ {x β : V} (w : (G.bereaved B).Walk x β) (h : Prop), β ∈ B → x ∉ B →
      w.InteriorFrom ((G.bereaved B).An C) C h →
      ∃ b ∈ B, ∃ w' : (G.bereaved B).Walk x b, w'.OpenFrom ((G.bereaved B).An C) C h ∧
        ∀ v ∈ w'.sources, v ∉ B := by
  intro x β w
  induction w with
  | nil _ => exact fun h hβ hx _ => absurd hβ hx
  | @cons x y β t w ih =>
    intro h hβ hx hw
    rw [Walk.interiorFrom_cons] at hw
    by_cases hy : y ∈ B
    · refine ⟨y, hy, .cons t (.nil _), ?_, ?_⟩
      · rw [Walk.openFrom_cons, Walk.openFrom_nil]
        exact ⟨hw.1, hw.2.1, headAtTarget_of_bereaved t hx hy⟩
      · intro v hv
        obtain rfl : v = x := by simpa using hv
        exact hx
    · obtain ⟨b, hb, w', hw', hsrc⟩ := ih _ hβ hy hw.2.2
      refine ⟨b, hb, .cons t w', (Walk.openFrom_cons _ _).2 ⟨hw.1, hw.2.1, hw'⟩, ?_⟩
      intro v hv
      rw [Walk.sources_cons, List.mem_cons] at hv
      rcases hv with hv | hv
      · exact hv ▸ hx
      · exact hsrc v hv

/-- For disjoint `A` and `B`, the condition that a connecting walk ends with a head at its
final node is obsolete for `δ`-separation (remark in Section A): `B` is `δ`-separated from `A`
by `C` if and only if there is no walk from `α ∈ A \ C` to `β ∈ B` in `G^B` on which every
collider is an ancestor of `C` and no noncollider is in `C`. -/
theorem deltaSep_iff_forall_not_interiorFrom (G : DMG V) {A B : Set V} (C : Set V)
    (hAB : Disjoint A B) :
    G.DeltaSep A B C ↔ ∀ α ∈ A, ∀ β ∈ B, ∀ w : (G.bereaved B).Walk α β, α ∉ C →
      ¬ w.InteriorFrom ((G.bereaved B).An C) C False := by
  rw [deltaSep_iff, muSep_iff]
  constructor
  · intro h α hα β hβ w hαC hw
    obtain ⟨b, hb, w', hw', -⟩ :=
      exists_openFrom_prefix w False hβ (Set.disjoint_left.1 hAB hα) hw
    exact h α hα b hb w' (Walk.muConnecting_iff_openFrom.2 hw')
  · intro h α hα β hβ w hw
    cases w with
    | nil => exact Walk.not_muConnecting_nil hw
    | cons s w₀ =>
      have hαC := ((Walk.muConnecting_cons s w₀).1 hw).1
      exact h α hα β hβ (.cons s w₀) hαC (Walk.muConnecting_iff_interiorFrom.1 hw).1

/-- For disjoint `A` and `B`, `δ`-separation can be defined using paths (remark in Section A):
`B` is `δ`-separated from `A` by `C` if and only if there is no `μ`-connecting path from `A`
to `B` given `C` in `G^B`. -/
theorem deltaSep_iff_forall_isPath (G : DMG V) {A B : Set V} (C : Set V)
    (hAB : Disjoint A B) :
    G.DeltaSep A B C ↔ ∀ α ∈ A, ∀ β ∈ B, ∀ w : (G.bereaved B).Walk α β, w.IsPath →
      ¬ w.MuConnecting C := by
  rw [deltaSep_iff, muSep_iff]
  constructor
  · exact fun h α hα β hβ w _ => h α hα β hβ w
  · intro h α hα β hβ w hw
    rw [Walk.muConnecting_iff_interiorFrom] at hw
    obtain ⟨b, hb, w', hw', hsrc⟩ :=
      exists_openFrom_prefix w False hβ (Set.disjoint_left.1 hAB hα) hw.1
    obtain ⟨ρ, h1, h2, h3, -⟩ := Walk.exists_nodup_openFrom _ w' False le_rfl hw'
    refine h α hα b hb ρ ?_ (Walk.muConnecting_iff_openFrom.2 h1)
    rw [Walk.isPath_iff, Walk.support_eq_sources_append]
    refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    have hyb : y = b := by simpa using hy
    exact hsrc x (h3 hx) ((hxy.trans hyb) ▸ hb)

/-- The directed graph with the single edge `α → β`. -/
def singleEdge (α β : V) : DMG V :=
  ofRel (fun a b => a = α ∧ b = β) (fun _ _ => False) (fun _ _ h => h)

/-- The example for `δ*`-separation in Section A. In the graph `α → β` with `α ≠ β`, the set
`B = {α, β}` is separated from `A = {α}` given `C = ∅` using `δ*`-separation, although `β` is
not `μ`-separated from `α` given `∅`. -/
theorem deltaSep_singleEdge {α β : V} (hαβ : α ≠ β) :
    (singleEdge α β).DeltaSep {α} {α, β} ∅ ∧ ¬ (singleEdge α β).MuSep {α} {α, β} ∅ := by
  constructor
  · rw [deltaSep_iff, muSep_iff]
    intro a ha b _ w hw
    obtain rfl : a = α := ha
    cases w with
    | nil => exact Walk.not_muConnecting_nil hw
    | cons t w₀ =>
      cases t with
      | fwd hd =>
        obtain ⟨hd', hloop⟩ := bereaved_dir_iff.1 hd
        exact hαβ ((hloop (Or.inl rfl)).trans hd'.2)
      | bwd hd => exact hαβ (bereaved_dir_iff.1 hd).1.2
      | bi hb => exact hb
  · intro h
    have hd : (singleEdge α β).dir α β := ⟨rfl, rfl⟩
    refine muSep_iff.1 h α rfl β (Or.inr rfl) (.cons (.fwd hd) (.nil _)) ?_
    rw [Walk.muConnecting_cons, Walk.openFrom_nil, Step.headAtTarget_fwd]
    exact ⟨fun hα => hα, trivial⟩

end DMG

end

end Papers.arxiv_1802_10163
