/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Augmentation
public import Papers.arxiv_1802_10163.WalkMap
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# The augmentation criterion

From Section D of the supplementary material of arXiv:1802.10163v2: the augmented graph of a
DMG (Definition D.3) and the augmentation criterion for `μ`-separation (Proposition D.4).

The source derives Proposition D.4 from Proposition D.2 and Theorem 1 of Richardson (2003),
after removing loops, and the proof of `muSep_iff_undirSep_augmented` follows these steps.
Theorem 1 of Richardson (2003) is not available in Mathlib and is proved here for DMGs, as
`mSep_iff_undirSep_augmented`.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

/-- `A` and `B` are separated by `C` in the undirected graph `U`: every walk between a node of
`A` and a node of `B` contains a node of `C`. -/
def UndirSep (U : SimpleGraph V) (A B C : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : U.Walk a b, ∃ c ∈ p.support, c ∈ C

theorem undirSep_iff {U : SimpleGraph V} {A B C : Set V} :
    UndirSep U A B C ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ p : U.Walk a b, ∃ c ∈ p.support, c ∈ C := Iff.rfl

private theorem exists_walk_of_reflTransGen {U : SimpleGraph V} {C : Set V} {x y : V}
    (h : Relation.ReflTransGen (fun u v => v ∉ C ∧ U.Adj u v) x y) (hx : x ∉ C) :
    ∃ p : U.Walk x y, ∀ c ∈ p.support, c ∉ C := by
  revert hx
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hx
    refine ⟨.nil, fun c hc => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
    exact hc ▸ hx
  | @head x z hxz _ ih =>
    intro hx
    obtain ⟨p, hp⟩ := ih hxz.1
    refine ⟨.cons hxz.2 p, fun c hc => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    exacts [hx, hp c hc]

private theorem reflTransGen_of_walk {U : SimpleGraph V} {C : Set V} {x y : V}
    (p : U.Walk x y) (hp : ∀ c ∈ p.support, c ∉ C) :
    Relation.ReflTransGen (fun u v => v ∉ C ∧ U.Adj u v) x y := by
  induction p with
  | nil => exact .refl
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.support_cons] at hp
    exact .head ⟨hp _ (List.mem_cons_of_mem _ p.start_mem_support), hadj⟩
      (ih fun c hc => hp c (List.mem_cons_of_mem _ hc))

namespace DMG

variable {G : DMG V}

/-- `a` and `b` are collider-connected (Section 4.1): there is a nontrivial walk between `a`
and `b` on which every non-endpoint node is a collider. -/
def CollConn (G : DMG V) (a b : V) : Prop :=
  ∃ w : G.Walk a b, 0 < w.length ∧ w.NoNoncolliders

theorem collConn_iff {a b : V} :
    G.CollConn a b ↔ ∃ w : G.Walk a b, 0 < w.length ∧ w.NoNoncolliders := Iff.rfl

private theorem collFrom_iff_interiorFrom {b c : V} (h : Prop) (w : G.Walk b c) :
    w.CollFrom h ↔ w.InteriorFrom Set.univ Set.univ h := by
  induction w generalizing h with
  | nil _ => rw [Walk.collFrom_nil, Walk.interiorFrom_nil]
  | cons t w ih =>
    rw [Walk.collFrom_cons, Walk.interiorFrom_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ => Set.mem_univ _, fun hn => absurd h1 hn, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨by by_contra hn; exact h1 hn (Set.mem_univ _), h2⟩

/-- Collider-connectedness is symmetric. -/
theorem CollConn.symm {a b : V} (h : G.CollConn a b) : G.CollConn b a := by
  obtain ⟨w, hlen, hw⟩ := h
  cases w with
  | nil => simp at hlen
  | cons s w =>
    rw [Walk.noNoncolliders_cons, collFrom_iff_interiorFrom] at hw
    obtain ⟨x, r, K', hK', -, -⟩ := Walk.exists_reverse_interiorFrom s w (.nil _) hw
      (Walk.interiorFrom_nil.2 trivial)
    exact ⟨.cons r K', by simp, (Walk.noNoncolliders_cons r K').2
      ((collFrom_iff_interiorFrom _ _).2 hK')⟩

/-- The augmented graph `G^a` of `G` (Definition D.3): the undirected graph without loops on
the node set of `G` in which two distinct nodes are adjacent if and only if they are
collider-connected in `G`. -/
def augmented (G : DMG V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ G.CollConn a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem augmented_adj {a b : V} : G.augmented.Adj a b ↔ a ≠ b ∧ G.CollConn a b := Iff.rfl

/-- Cutting a walk at its noncolliders: the walk starts with a section of colliders ending at
a node `z` outside `C`, and `z` is connected to the final node in the augmented graph outside
`C`. -/
private theorem exists_section {C : Set V} :
    ∀ {x y : V} (w : G.Walk x y) (h : Prop) (D : Set V), w.InteriorFrom D C h → y ∉ C →
      ∃ (z : V) (q : G.Walk x z), z ∉ C ∧ q.CollFrom h ∧
        Relation.ReflTransGen (fun u v => v ∉ C ∧ G.augmented.Adj u v) z y
  | _, _, .nil _, _, _, _, hy => ⟨_, .nil _, hy, Walk.collFrom_nil.2 trivial, .refl⟩
  | x, y, .cons s w, h, D, hw, hy => by
    rw [Walk.interiorFrom_cons] at hw
    obtain ⟨z, q, hz, hq, hch⟩ := exists_section w s.HeadAtTarget D hw.2.2 hy
    by_cases hc : h ∧ s.HeadAtSource
    · exact ⟨z, .cons s q, hz, (Walk.collFrom_cons _ _).2 ⟨hc, hq⟩, hch⟩
    · refine ⟨x, .nil _, hw.2.1 hc, Walk.collFrom_nil.2 trivial, ?_⟩
      by_cases hxz : x = z
      · rw [hxz]
        exact hch
      · exact .head ⟨hz, hxz, .cons s q, by simp, (Walk.noNoncolliders_cons s q).2 hq⟩ hch

private theorem interiorFrom_of_collFrom {C : Set V} {b c : V} (h : Prop) (w : G.Walk b c)
    (hw : w.CollFrom h) : w.InteriorFrom Set.univ C h := by
  induction w generalizing h with
  | nil _ => exact Walk.interiorFrom_nil.2 trivial
  | cons t w ih =>
    rw [Walk.collFrom_cons] at hw
    exact (Walk.interiorFrom_cons t w).2
      ⟨fun _ => Set.mem_univ _, fun hn => absurd hw.1 hn, ih _ hw.2⟩

/-- Concatenating collider sections along a walk in the augmented graph outside `C`. -/
private theorem exists_walk_of_chain {C : Set V} {x y : V}
    (hch : Relation.ReflTransGen (fun u v => v ∉ C ∧ G.augmented.Adj u v) x y) (hx : x ∉ C) :
    y ∉ C ∧ ∃ w : G.Walk x y, w.InteriorFrom Set.univ C False := by
  induction hch with
  | refl => exact ⟨hx, .nil _, Walk.interiorFrom_nil.2 trivial⟩
  | @tail z y _ hzy ih =>
    obtain ⟨hz, w, hw⟩ := ih
    have hy : y ∉ C := hzy.1
    obtain ⟨-, q, hlen, hq⟩ := augmented_adj.1 hzy.2
    refine ⟨hy, w.append q, (Walk.interiorFrom_append _ _ _).2 ⟨hw, ?_⟩⟩
    cases q with
    | nil => simp at hlen
    | cons s q =>
      rw [Walk.noNoncolliders_cons] at hq
      exact (Walk.interiorFrom_cons s q).2
        ⟨fun _ => Set.mem_univ _, fun _ => hz, interiorFrom_of_collFrom _ q hq⟩

private theorem exists_step_induce {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (t : G.Step x y) :
    ∃ t' : (G.induce S).Step ⟨x, hx⟩ ⟨y, hy⟩,
      (t'.HeadAtSource ↔ t.HeadAtSource) ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h =>
    exact ⟨.fwd (show (G.induce S).dir ⟨x, hx⟩ ⟨y, hy⟩ from induce_dir_iff.2 h), by simp, by simp⟩
  | bwd h =>
    exact ⟨.bwd (show (G.induce S).dir ⟨y, hy⟩ ⟨x, hx⟩ from induce_dir_iff.2 h), by simp, by simp⟩
  | bi h =>
    exact ⟨.bi (show (G.induce S).bi ⟨x, hx⟩ ⟨y, hy⟩ from induce_bi_iff.2 h), by simp, by simp⟩

private theorem exists_step_of_induce {S : Set V} {a b : S} (t : (G.induce S).Step a b) :
    ∃ t' : G.Step a.1 b.1,
      (t'.HeadAtSource ↔ t.HeadAtSource) ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => exact ⟨.fwd (induce_dir_iff.1 h), by simp, by simp⟩
  | bwd h => exact ⟨.bwd (induce_dir_iff.1 h), by simp, by simp⟩
  | bi h => exact ⟨.bi (induce_bi_iff.1 h), by simp, by simp⟩

private theorem exists_walk_of_induce {S D C : Set V} {D₁ C₁ : Set S}
    (hD : ∀ x : S, x ∈ D₁ → x.1 ∈ D) (hC : ∀ x : S, x.1 ∈ C → x ∈ C₁) :
    ∀ {a b : S} (w : (G.induce S).Walk a b) (h : Prop), w.InteriorFrom D₁ C₁ h →
      ∃ w' : G.Walk a.1 b.1, w'.InteriorFrom D C h
  | _, _, .nil _, _, _ => ⟨.nil _, Walk.interiorFrom_nil.2 trivial⟩
  | a, _, .cons t w, h, hw => by
    rw [Walk.interiorFrom_cons] at hw
    obtain ⟨t', hs, ht⟩ := exists_step_of_induce t
    obtain ⟨w', hw'⟩ := exists_walk_of_induce hD hC w t.HeadAtTarget hw.2.2
    refine ⟨.cons t' w', (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => hD a (hw.1 ⟨hh.1, hs.1 hh.2⟩),
        fun hn hc => hw.2.1 (fun hh => hn ⟨hh.1, hs.2 hh.2⟩) (hC a hc), ?_⟩⟩
    rw [propext ht]
    exact hw'

private theorem exists_walk_induce {S D C : Set V} {D₁ C₁ : Set S}
    (hD : ∀ x : S, x.1 ∈ D → x ∈ D₁) (hC : ∀ x : S, x ∈ C₁ → x.1 ∈ C) :
    ∀ {x y : V} (w : G.Walk x y) (h : Prop) (hx : x ∈ S) (hy : y ∈ S),
      (∀ v ∈ w.support, v ∈ S) → w.InteriorFrom D C h →
      ∃ w' : (G.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩, w'.InteriorFrom D₁ C₁ h
  | _, _, .nil _, _, _, _, _, _ => ⟨.nil _, Walk.interiorFrom_nil.2 trivial⟩
  | x, _, .cons (b := z) t w, h, hx, hy, hS, hw => by
    rw [Walk.interiorFrom_cons] at hw
    have hz : z ∈ S := hS z (by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ w.start_mem_support)
    obtain ⟨t', hs, ht⟩ := exists_step_induce hx hz t
    obtain ⟨w', hw'⟩ := exists_walk_induce hD hC w t.HeadAtTarget hz hy
      (fun v hv => hS v (by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ hv)) hw.2.2
    refine ⟨.cons t' w', (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => hD ⟨x, hx⟩ (hw.1 ⟨hh.1, hs.1 hh.2⟩),
        fun hn hc => hw.2.1 (fun hh => hn ⟨hh.1, hs.2 hh.2⟩) (hC ⟨x, hx⟩ hc), ?_⟩⟩
    rw [propext ht]
    exact hw'

/-- A directed path starting outside `An(C)` is open given `C`, whatever edge enters it. -/
private theorem exists_fwd_walk {C : Set V} {x t : V}
    (hxt : Relation.ReflTransGen G.dir x t) (hx : x ∉ G.An C) :
    ∃ w : G.Walk x t, ∀ h : Prop, w.InteriorFrom (G.An C) C h := by
  revert hx
  induction hxt using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => ⟨.nil _, fun _ => Walk.interiorFrom_nil.2 trivial⟩
  | @head x z hxz _ ih =>
    intro hx
    obtain ⟨w, hw⟩ := ih fun hz => hx (An_of_dir hxz hz)
    exact ⟨.cons (.fwd hxz) w, fun h => (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => absurd hh.2 (by simp), fun _ hc => hx (G.subset_An C hc), hw _⟩⟩

/-- A walk leaving `x ∉ An(C)` can be prolonged backwards along a directed path from `x`. -/
private theorem exists_bwd_walk {C : Set V} {x t y : V}
    (hxt : Relation.ReflTransGen G.dir x t) (hx : x ∉ G.An C) (u : G.Walk x y)
    (hu : u.InteriorFrom (G.An C) C False) :
    t ∉ G.An C ∧ ∃ u' : G.Walk t y, u'.InteriorFrom (G.An C) C False := by
  induction hxt with
  | refl => exact ⟨hx, u, hu⟩
  | @tail m t _ hmt ih =>
    obtain ⟨hm, u', hu'⟩ := ih
    have ht : t ∉ G.An C := fun ht => hm (An_of_dir hmt ht)
    refine ⟨ht, .cons (.bwd hmt) u', (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => hh.1.elim, fun _ hc => ht (G.subset_An C hc), ?_⟩⟩
    have hmark : (Step.bwd hmt : G.Step t m).HeadAtTarget ↔ False := by simp
    rw [propext hmark]
    exact hu'

/-- Rerouting colliders that are ancestors of `A` or `B`, but not of `C`: either the walk is
replaced by a walk from the same node to `B` whose colliders are in `An(C)`, or a walk from `A`
to `B` with this property is found. -/
private theorem exists_reroute {A B C : Set V} :
    ∀ {x y : V} (w : G.Walk x y) (h : Prop), y ∈ B →
      w.InteriorFrom (G.An (A ∪ B ∪ C)) C h →
      (∃ y' ∈ B, ∃ w' : G.Walk x y', w'.InteriorFrom (G.An C) C h) ∨
        ∃ a' ∈ A, ∃ y' ∈ B, ∃ w' : G.Walk a' y', w'.InteriorFrom (G.An C) C False
  | _, _, .nil _, _, hy, _ => .inl ⟨_, hy, .nil _, Walk.interiorFrom_nil.2 trivial⟩
  | x, _, .cons s w, h, hy, hw => by
    rw [Walk.interiorFrom_cons] at hw
    rcases exists_reroute w s.HeadAtTarget hy hw.2.2 with ⟨y', hy', w', hw'⟩ | hfin
    · by_cases hxC : (h ∧ s.HeadAtSource) → x ∈ G.An C
      · exact .inl ⟨y', hy', .cons s w', (Walk.interiorFrom_cons _ _).2 ⟨hxC, hw.2.1, hw'⟩⟩
      · rw [not_imp] at hxC
        obtain ⟨hcol, hxC⟩ := hxC
        obtain ⟨c, hc, hxc⟩ := mem_An.1 (hw.1 hcol)
        rcases hc with (hcA | hcB) | hcC
        · have hu : (Walk.cons s w').InteriorFrom (G.An C) C False :=
            (Walk.interiorFrom_cons _ _).2
              ⟨fun hh => hh.1.elim, fun _ hc' => hxC (G.subset_An C hc'), hw'⟩
          obtain ⟨-, u', hu'⟩ := exists_bwd_walk hxc hxC _ hu
          exact .inr ⟨c, hcA, y', hy', u', hu'⟩
        · obtain ⟨u, hu⟩ := exists_fwd_walk hxc hxC
          exact .inl ⟨c, hcB, u, hu h⟩
        · exact (hxC (mem_An.2 ⟨c, hcC, hxc⟩)).elim
    · exact .inr hfin

private theorem interiorFrom_of_mInterior {C : Set V} {a b : V} {w : G.Walk a b}
    (hw : w.MInterior C) (ha : a ∉ C) : w.InteriorFrom (G.An C) C False := by
  cases w with
  | nil => exact Walk.interiorFrom_nil.2 trivial
  | cons s w =>
    exact (Walk.interiorFrom_cons s w).2
      ⟨fun hh => hh.1.elim, fun _ => ha, (Walk.mInterior_cons s w).1 hw⟩

/-- The augmentation criterion in walk form, from which Theorem 1 of Richardson (2003) is
derived below (`mSep_iff_undirSep_augmented`). Let `A` and `B` be disjoint from `C`. Then `A`
and `B` are separated by `C` in the augmented graph of the subgraph induced by `An(A ∪ B ∪ C)`
if and only if there is no walk between `A` and `B` on which every collider is in `An(C)` and
no noncollider is in `C`. -/
theorem undirSep_augmented_iff (G : DMG V) {A B C : Set V} (hA : Disjoint A C)
    (hB : Disjoint B C) :
    UndirSep (G.induce (G.An (A ∪ B ∪ C))).augmented (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
        (Subtype.val ⁻¹' C) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ¬ w.MInterior C := by
  constructor
  · intro hsep a ha b hb w hw
    have haC : a ∉ C := Set.disjoint_left.1 hA ha
    have hbC : b ∉ C := Set.disjoint_left.1 hB hb
    have haS : a ∈ G.An (A ∪ B ∪ C) := G.subset_An _ (.inl (.inl ha))
    have hbS : b ∈ G.An (A ∪ B ∪ C) := G.subset_An _ (.inl (.inr hb))
    have hw' := interiorFrom_of_mInterior hw haC
    have hsub : C ∪ {a, b} ⊆ A ∪ B ∪ C := by
      intro x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (hx | rfl | rfl)
      · exact .inr hx
      · exact .inl (.inl ha)
      · exact .inl (.inr hb)
    have hsupp : ∀ v ∈ w.support, v ∈ G.An (A ∪ B ∪ C) := fun v hv =>
      G.An_mono hsub (support_subset_An_of_interiorFrom (a := a) False w hw'
        (G.subset_An _ (.inr (.inl rfl))) v hv)
    obtain ⟨w₁, hw₁⟩ := exists_walk_induce (D₁ := Set.univ) (C₁ := Subtype.val ⁻¹' C)
      (fun _ _ => trivial) (fun _ hx => hx) w False haS hbS hsupp hw'
    obtain ⟨z, q, -, hq, hch⟩ := exists_section w₁ False _ hw₁ hbC
    cases q with
    | nil =>
      obtain ⟨p, hp⟩ := exists_walk_of_reflTransGen hch haC
      obtain ⟨c, hc, hcC⟩ := hsep ⟨a, haS⟩ ha ⟨b, hbS⟩ hb p
      exact hp c hc hcC
    | cons t q => exact ((Walk.collFrom_cons t q).1 hq).1.1
  · intro hno a ha b hb p
    by_contra hcon
    have hp : ∀ c ∈ p.support, c ∉ Subtype.val ⁻¹' C := fun c hc hcC => hcon ⟨c, hc, hcC⟩
    obtain ⟨-, w, hw⟩ := exists_walk_of_chain (reflTransGen_of_walk p hp)
      (hp a p.start_mem_support)
    obtain ⟨w', hw'⟩ := exists_walk_of_induce (D := G.An (A ∪ B ∪ C)) (C := C)
      (fun x _ => x.2) (fun _ hx => hx) w False hw
    rcases exists_reroute w' False hb hw' with ⟨y', hy', w'', hw''⟩ | ⟨a', ha', y', hy', w'', hw''⟩
    · exact hno a.1 ha y' hy' w'' (Walk.mInterior_of_interiorFrom hw'')
    · exact hno a' ha' y' hy' w'' (Walk.mInterior_of_interiorFrom hw'')

/-- **Theorem 1 of Richardson (2003)**, for DMGs. Let `A` and `B` be disjoint from `C`. Then
`A` and `B` are `m`-separated by `C` in `G` if and only if `A` and `B` are separated by `C` in
the augmented graph of `G_{An(A ∪ B ∪ C)}`.

The source cites this theorem, which is stated for acyclic directed mixed graphs, and notes
that its proof does not use acyclicity. Here it is proved for an arbitrary DMG; the proof uses
neither acyclicity nor the absence of loops. It rests on the walk form of the criterion
(`undirSep_augmented_iff`) and on the fact that a walk on which every collider is in `An(C)`
and no noncollider is in `C` can be trimmed down to an `m`-connecting path
(`Walk.exists_nodup_support_interiorFrom`). -/
theorem mSep_iff_undirSep_augmented (G : DMG V) {A B C : Set V} (hA : Disjoint A C)
    (hB : Disjoint B C) :
    G.MSep A B C ↔
      UndirSep (G.induce (G.An (A ∪ B ∪ C))).augmented (Subtype.val ⁻¹' A)
        (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) := by
  rw [undirSep_augmented_iff G hA hB, mSep_iff]
  constructor
  · intro h a ha b hb w hw
    obtain ⟨p, hp, hpath⟩ := Walk.exists_nodup_support_interiorFrom w False
      (interiorFrom_of_mInterior hw (Set.disjoint_left.1 hA ha))
    exact h a ha b hb p (Walk.mConnecting_iff.2
      ⟨(Walk.isPath_iff p).2 hpath, Walk.mInterior_of_interiorFrom hp⟩)
  · intro h a ha b hb w hw
    exact h a ha b hb w (Walk.mConnecting_iff.1 hw).2

/-! ### Removing loops

The proof of Proposition D.4 in the source passes to the DMG obtained by removing all loops.
The auxiliary results are stated for a pair of graphs `H'`, `H` such that `H'` is `H` with its
loops removed, so that they apply to `G.removeLoops` and `G`, and to induced subgraphs of
these. -/

/-- The DMG obtained from `G` by removing all loops. -/
def removeLoops (G : DMG V) : DMG V :=
  ofRel (fun a b => G.dir a b ∧ a ≠ b) (fun a b => G.bi a b ∧ a ≠ b)
    (fun _ _ h => ⟨G.bi_symm h.1, h.2.symm⟩)

theorem removeLoops_dir_iff {a b : V} : G.removeLoops.dir a b ↔ G.dir a b ∧ a ≠ b := Iff.rfl

theorem removeLoops_bi_iff {a b : V} : G.removeLoops.bi a b ↔ G.bi a b ∧ a ≠ b := Iff.rfl

/-- Removing loops does not change ancestry. -/
private theorem An_eq_of_loops_removed {H H' : DMG V}
    (hd : ∀ a b : V, H'.dir a b ↔ H.dir a b ∧ a ≠ b) (C : Set V) : H'.An C = H.An C := by
  have up : ∀ {x c : V}, Relation.ReflTransGen H'.dir x c →
      Relation.ReflTransGen H.dir x c := by
    intro x c h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((hd _ _).1 hbc).1
  have down : ∀ {x c : V}, Relation.ReflTransGen H.dir x c →
      Relation.ReflTransGen H'.dir x c := by
    intro x c h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact ih.tail ((hd _ _).2 ⟨hbc, hne⟩)
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, up hxc⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, down hxc⟩

/-- An edge between distinct nodes is an edge of the graph with loops removed. -/
private theorem exists_step_of_ne {H H' : DMG V}
    (dd : ∀ a b : V, H.dir a b → a ≠ b → H'.dir a b)
    (db : ∀ a b : V, H.bi a b → a ≠ b → H'.bi a b) {a b : V} (t : H.Step a b) (hab : a ≠ b) :
    ∃ t' : H'.Step a b, (t'.HeadAtSource ↔ t.HeadAtSource) ∧
      (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => exact ⟨.fwd (dd _ _ h hab), by simp, by simp⟩
  | bwd h => exact ⟨.bwd (dd _ _ h hab.symm), by simp, by simp⟩
  | bi h => exact ⟨.bi (db _ _ h hab), by simp, by simp⟩

/-- A path has no loops, and is therefore a path in the graph with loops removed. -/
private theorem exists_map_eq_of_nodup {H H' : DMG V}
    (ud : ∀ a b : V, H'.dir a b → H.dir a b) (ub : ∀ a b : V, H'.bi a b → H.bi a b)
    (dd : ∀ a b : V, H.dir a b → a ≠ b → H'.dir a b)
    (db : ∀ a b : V, H.bi a b → a ≠ b → H'.bi a b) :
    ∀ {a b : V} (w : H.Walk a b), w.support.Nodup → ∃ w' : H'.Walk a b, w'.map ud ub = w := by
  intro a b w
  induction w with
  | nil _ => exact fun _ => ⟨.nil _, Walk.map_nil ud ub _⟩
  | @cons a y b t w ih =>
    intro hnd
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hay : a ≠ y := fun h => hnd.1 (h.symm ▸ w.start_mem_support)
    obtain ⟨w', hw'⟩ := ih hnd.2
    obtain ⟨t', ht'⟩ : ∃ t' : H'.Step a y, t'.map ud ub = t := by
      cases t with
      | fwd h => exact ⟨.fwd (dd _ _ h hay), rfl⟩
      | bwd h => exact ⟨.bwd (dd _ _ h hay.symm), rfl⟩
      | bi h => exact ⟨.bi (db _ _ h hay), rfl⟩
    exact ⟨.cons t' w', by rw [Walk.map_cons, ht', hw']⟩

private theorem map_support {H H' : DMG V} (ud : ∀ a b : V, H'.dir a b → H.dir a b)
    (ub : ∀ a b : V, H'.bi a b → H.bi a b) {a b : V} (w : H'.Walk a b) :
    (w.map ud ub).support = w.support := by
  rw [Walk.support_eq_sources_append, Walk.support_eq_sources_append, Walk.map_sources]

private theorem map_mInterior {H H' : DMG V} (ud : ∀ a b : V, H'.dir a b → H.dir a b)
    (ub : ∀ a b : V, H'.bi a b → H.bi a b) {C : Set V} (hAn : H'.An C = H.An C) {a b : V}
    (w : H'.Walk a b) : (w.map ud ub).MInterior C ↔ w.MInterior C := by
  cases w with
  | nil =>
    exact ⟨fun _ => Walk.mInterior_of_interiorFrom (Walk.interiorFrom_nil.2 trivial),
      fun _ => Walk.mInterior_of_interiorFrom (Walk.interiorFrom_nil.2 trivial)⟩
  | cons s w =>
    rw [Walk.map_cons, Walk.mInterior_cons, Walk.mInterior_cons, Walk.map_interiorFrom,
      Step.map_headAtTarget, hAn]

/-- Removing loops does not change `m`-separation. -/
private theorem mSep_iff_of_loops_removed {H H' : DMG V}
    (ud : ∀ a b : V, H'.dir a b → H.dir a b) (ub : ∀ a b : V, H'.bi a b → H.bi a b)
    (dd : ∀ a b : V, H.dir a b → a ≠ b → H'.dir a b)
    (db : ∀ a b : V, H.bi a b → a ≠ b → H'.bi a b) (hAn : ∀ C : Set V, H'.An C = H.An C)
    (A B C : Set V) : H'.MSep A B C ↔ H.MSep A B C := by
  rw [mSep_iff, mSep_iff]
  constructor
  · intro h a ha b hb w hw
    rw [Walk.mConnecting_iff] at hw
    obtain ⟨w', rfl⟩ := exists_map_eq_of_nodup ud ub dd db w ((Walk.isPath_iff w).1 hw.1)
    refine h a ha b hb w' (Walk.mConnecting_iff.2
      ⟨?_, (map_mInterior ud ub (hAn C) w').1 hw.2⟩)
    rw [Walk.isPath_iff, ← map_support ud ub w']
    exact (Walk.isPath_iff _).1 hw.1
  · intro h a ha b hb w hw
    rw [Walk.mConnecting_iff] at hw
    refine h a ha b hb (w.map ud ub) (Walk.mConnecting_iff.2
      ⟨?_, (map_mInterior ud ub (hAn C) w).2 hw.2⟩)
    rw [Walk.isPath_iff, map_support]
    exact (Walk.isPath_iff _).1 hw.1

private theorem collFrom_of_collFrom {H : DMG V} {a b : V} {m h : Prop} (w : H.Walk a b)
    (hw : w.CollFrom m) (hh : h) : w.CollFrom h := by
  cases w with
  | nil => exact Walk.collFrom_nil.2 trivial
  | cons t w =>
    rw [Walk.collFrom_cons] at hw ⊢
    exact ⟨⟨hh, hw.1.2⟩, hw.2⟩

/-- Loops can be removed from a walk on which every node except the final one is a
collider. -/
private theorem exists_collFrom_of_loops_removed {H H' : DMG V}
    (dd : ∀ a b : V, H.dir a b → a ≠ b → H'.dir a b)
    (db : ∀ a b : V, H.bi a b → a ≠ b → H'.bi a b) :
    ∀ {a b : V} (w : H.Walk a b) (h : Prop), w.CollFrom h →
      ∃ w' : H'.Walk a b, w'.CollFrom h := by
  intro a b w
  induction w with
  | nil _ => exact fun _ _ => ⟨.nil _, Walk.collFrom_nil.2 trivial⟩
  | @cons a y b t w ih =>
    intro h hw
    rw [Walk.collFrom_cons] at hw
    obtain ⟨w', hw'⟩ := ih _ hw.2
    by_cases hay : a = y
    · subst hay
      exact ⟨w', collFrom_of_collFrom w' hw' hw.1.1⟩
    · obtain ⟨t', hs, ht⟩ := exists_step_of_ne dd db t hay
      exact ⟨.cons t' w', (Walk.collFrom_cons t' w').2
        ⟨⟨hw.1.1, hs.2 hw.1.2⟩, by rw [propext ht]; exact hw'⟩⟩

/-- Loops can be removed from a walk between distinct nodes on which every non-endpoint node
is a collider. -/
private theorem exists_noNoncolliders_of_loops_removed {H H' : DMG V}
    (dd : ∀ a b : V, H.dir a b → a ≠ b → H'.dir a b)
    (db : ∀ a b : V, H.bi a b → a ≠ b → H'.bi a b) :
    ∀ {a b : V} (w : H.Walk a b), a ≠ b → w.NoNoncolliders →
      ∃ w' : H'.Walk a b, 0 < w'.length ∧ w'.NoNoncolliders := by
  intro a b w
  induction w with
  | nil _ => exact fun hab _ => absurd rfl hab
  | @cons a y b s w ih =>
    intro hab hw
    rw [Walk.noNoncolliders_cons] at hw
    by_cases hay : a = y
    · subst hay
      refine ih hab ?_
      cases w with
      | nil => exact Walk.noNoncolliders_nil.2 trivial
      | cons s₂ w₂ =>
        exact (Walk.noNoncolliders_cons s₂ w₂).2 ((Walk.collFrom_cons s₂ w₂).1 hw).2
    · obtain ⟨w', hw'⟩ := exists_collFrom_of_loops_removed (H' := H') dd db w _ hw
      obtain ⟨t', -, ht⟩ := exists_step_of_ne dd db s hay
      exact ⟨.cons t' w', by simp, (Walk.noNoncolliders_cons t' w').2
        (by rw [propext ht]; exact hw')⟩

/-- Removing loops does not change the augmented graph. -/
private theorem augmented_eq_of_loops_removed {H H' : DMG V}
    (ud : ∀ a b : V, H'.dir a b → H.dir a b) (ub : ∀ a b : V, H'.bi a b → H.bi a b)
    (dd : ∀ a b : V, H.dir a b → a ≠ b → H'.dir a b)
    (db : ∀ a b : V, H.bi a b → a ≠ b → H'.bi a b) : H'.augmented = H.augmented := by
  ext a b
  rw [augmented_adj, augmented_adj]
  constructor
  · rintro ⟨hne, w, hpos, hw⟩
    refine ⟨hne, w.map ud ub, by rw [Walk.map_length]; exact hpos, ?_⟩
    cases w with
    | nil => simp at hpos
    | cons s w₀ =>
      rw [Walk.map_cons, Walk.noNoncolliders_cons, Step.map_headAtTarget,
        collFrom_iff_interiorFrom, Walk.map_interiorFrom, ← collFrom_iff_interiorFrom]
      exact (Walk.noNoncolliders_cons s w₀).1 hw
  · rintro ⟨hne, w, -, hw⟩
    exact ⟨hne, exists_noNoncolliders_of_loops_removed dd db w hne hw⟩

/-- Removing all loops from `G` does not change ancestry. -/
theorem An_removeLoops (G : DMG V) (C : Set V) : G.removeLoops.An C = G.An C :=
  An_eq_of_loops_removed (fun _ _ => removeLoops_dir_iff) C

/-- Removing all loops from `G` does not change `m`-separation: an `m`-connecting path has no
loops, and ancestry is not changed. -/
theorem mSep_removeLoops (G : DMG V) (A B C : Set V) :
    G.removeLoops.MSep A B C ↔ G.MSep A B C :=
  mSep_iff_of_loops_removed (fun _ _ h => (removeLoops_dir_iff.1 h).1)
    (fun _ _ h => (removeLoops_bi_iff.1 h).1) (fun _ _ h hne => removeLoops_dir_iff.2 ⟨h, hne⟩)
    (fun _ _ h hne => removeLoops_bi_iff.2 ⟨h, hne⟩) (An_removeLoops G) A B C

/-- Removing all loops from `G` does not change the augmented graph of an induced subgraph:
distinct nodes are collider-connected in `(G')_S` if and only if they are collider-connected in
`G_S`, where `G'` is `G` with all loops removed. -/
theorem augmented_induce_removeLoops (G : DMG V) (S : Set V) :
    (G.removeLoops.induce S).augmented = (G.induce S).augmented :=
  augmented_eq_of_loops_removed
    (fun _ _ h => induce_dir_iff.2 (removeLoops_dir_iff.1 (induce_dir_iff.1 h)).1)
    (fun _ _ h => induce_bi_iff.2 (removeLoops_bi_iff.1 (induce_bi_iff.1 h)).1)
    (fun _ _ h hne => induce_dir_iff.2
      (removeLoops_dir_iff.2 ⟨induce_dir_iff.1 h, fun h' => hne (Subtype.ext h')⟩))
    (fun _ _ h hne => induce_bi_iff.2
      (removeLoops_bi_iff.2 ⟨induce_bi_iff.1 h, fun h' => hne (Subtype.ext h')⟩))

/-- **Proposition D.4.** Let `G` be a DMG and `A, B, C ⊆ V`. Then `B` is `μ`-separated from
`A` given `C` in `G` if and only if `A \ C` and `B^p` are separated by `C` in the augmented
graph of `G(B)_{An(A ∪ B^p ∪ C)}`.

The proof follows the source. By Proposition D.2, `μ`-separation in `G` is `m`-separation of
`A \ C` and `B^p` by `C` in `G(B)`. Let `G(B)'` be the DMG obtained from `G(B)` by removing all
loops; this does not change the `m`-separation (`mSep_removeLoops`). By Theorem 1 of
Richardson (2003), which is proved here as `mSep_iff_undirSep_augmented`, the `m`-separation in
`G(B)'` is separation in the augmented graph of the ancestral subgraph of `G(B)'`, which is
the augmented graph of the ancestral subgraph of `G(B)` (`An_removeLoops` and
`augmented_induce_removeLoops`). -/
theorem muSep_iff_undirSep_augmented (G : DMG V) (A B C : Set V) :
    G.MuSep A B C ↔
      UndirSep ((G.historyVersion B).induce
          ((G.historyVersion B).An (Sum.inl '' A ∪ Set.range Sum.inr ∪ Sum.inl '' C))).augmented
        (Subtype.val ⁻¹' (Sum.inl '' (A \ C))) (Subtype.val ⁻¹' Set.range Sum.inr)
        (Subtype.val ⁻¹' (Sum.inl '' C)) := by
  have hS : (Sum.inl '' A ∪ Set.range Sum.inr ∪ Sum.inl '' C : Set (V ⊕ B)) =
      Sum.inl '' (A \ C) ∪ Set.range Sum.inr ∪ Sum.inl '' C := by
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_sdiff]
    constructor
    · rintro ((⟨a, ha, rfl⟩ | h) | h)
      · by_cases hc : a ∈ C
        · exact .inr ⟨a, hc, rfl⟩
        · exact .inl (.inl ⟨a, ⟨ha, hc⟩, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((⟨a, ha, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨a, ha.1, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
  have hA : Disjoint (Sum.inl '' (A \ C) : Set (V ⊕ B)) (Sum.inl '' C) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨c, hc, hca⟩
    exact ha.2 (Sum.inl.inj hca ▸ hc)
  have hB : Disjoint (Set.range Sum.inr : Set (V ⊕ B)) (Sum.inl '' C) := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, rfl⟩ ⟨c, hc, hcb⟩
    exact Sum.inl_ne_inr hcb
  -- `An(A ∪ B^p ∪ C) = An((A \ C) ∪ B^p ∪ C)`
  rw [hS]
  -- Proposition D.2
  rw [muSep_iff_mSep_historyVersion]
  -- removing all loops from `G(B)` does not change `m`-separation
  rw [← mSep_removeLoops]
  -- Theorem 1 of Richardson (2003), applied to `G(B)'`
  rw [mSep_iff_undirSep_augmented _ hA hB]
  -- the augmented graphs of the ancestral subgraphs of `G(B)'` and `G(B)` are equal
  rw [An_removeLoops, augmented_induce_removeLoops]

end DMG

end

end Papers.arxiv_1802_10163
