/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Augmentation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Basic

/-!
# Unrolled graphs

From Section C of the supplementary material of arXiv:1802.10163v2: the unrolled version
`D_T(G)` of a directed graph (Definition C.2) and Lemma C.3, relating `μ`-separation in `G` to
`d`-separation (`m`-separation) in `D_T(G)`.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- The unrolled version `D_T(G)` of `G` (Definition C.2): the nodes are `x_t^α` for
`t ∈ {0, …, T}` and `α ∈ V`, and `x_s^α → x_t^β` is an edge if and only if `α → β` in `G` and
`s < t`. There are no bidirected edges. -/
def unrolled (G : DMG V) (T : ℕ) : DMG (Fin (T + 1) × V) :=
  ofRel (fun x y => G.dir x.2 y.2 ∧ x.1 < y.1) (fun _ _ => False) (fun _ _ h => h)

theorem unrolled_dir_iff {T : ℕ} {x y : Fin (T + 1) × V} :
    (G.unrolled T).dir x y ↔ G.dir x.2 y.2 ∧ x.1 < y.1 := Iff.rfl

theorem unrolled_bi_iff {T : ℕ} {x y : Fin (T + 1) × V} :
    (G.unrolled T).bi x y ↔ False := Iff.rfl

/-- The set `D_{0:(T-1)}` of Definition C.2: the nodes `x_t^α` with `α ∈ D` and `t < T`. -/
def slicesBelow (T : ℕ) (D : Set V) : Set (Fin (T + 1) × V) := {x | x.2 ∈ D ∧ (x.1 : ℕ) < T}

/-- The set `D_T` of Definition C.2: the nodes `x_T^α` with `α ∈ D`. -/
def sliceAt (T : ℕ) (D : Set V) : Set (Fin (T + 1) × V) := {x | x.2 ∈ D ∧ (x.1 : ℕ) = T}

theorem mem_slicesBelow {T : ℕ} {D : Set V} {x : Fin (T + 1) × V} :
    x ∈ slicesBelow T D ↔ x.2 ∈ D ∧ (x.1 : ℕ) < T := Iff.rfl

theorem mem_sliceAt {T : ℕ} {D : Set V} {x : Fin (T + 1) × V} :
    x ∈ sliceAt T D ↔ x.2 ∈ D ∧ (x.1 : ℕ) = T := Iff.rfl

private theorem dir_snd {T : ℕ} {x y : Fin (T + 1) × V} (h : (G.unrolled T).dir x y) :
    G.dir x.2 y.2 := h.1

private theorem exists_step_snd {T : ℕ} {x y : Fin (T + 1) × V}
    (t : (G.unrolled T).Step x y) :
    ∃ t' : G.Step x.2 y.2,
      (t'.HeadAtSource ↔ t.HeadAtSource) ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => exact ⟨.fwd (dir_snd h), by simp, by simp⟩
  | bwd h => exact ⟨.bwd (dir_snd h), by simp, by simp⟩
  | bi h => exact h.elim

private theorem not_dir_of_last {T : ℕ} {x y : Fin (T + 1) × V} (hx : (x.1 : ℕ) = T) :
    ¬ (G.unrolled T).dir x y := by
  rintro ⟨-, hlt⟩
  have h1 : (x.1 : ℕ) < (y.1 : ℕ) := hlt
  have h2 : (y.1 : ℕ) < T + 1 := y.1.isLt
  omega

private theorem headAtSource_of_last {T : ℕ} {x y : Fin (T + 1) × V}
    (t : (G.unrolled T).Step x y) (hx : (x.1 : ℕ) = T) : t.HeadAtSource := by
  cases t with
  | fwd h => exact (not_dir_of_last hx h).elim
  | bwd h => simp
  | bi h => exact h.elim

private theorem headAtTarget_of_last {T : ℕ} {x y : Fin (T + 1) × V}
    (t : (G.unrolled T).Step x y) (hy : (y.1 : ℕ) = T) : t.HeadAtTarget := by
  cases t with
  | fwd h => simp
  | bwd h => exact (not_dir_of_last hy h).elim
  | bi h => exact h.elim

private theorem snd_mem_An {T : ℕ} {C : Set V} {x : Fin (T + 1) × V}
    (h : x ∈ (G.unrolled T).An (slicesBelow T C)) : x.2 ∈ G.An C := by
  have key : ∀ {x y : Fin (T + 1) × V}, Relation.ReflTransGen (G.unrolled T).dir x y →
      Relation.ReflTransGen G.dir x.2 y.2 := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (dir_snd hbc)
  obtain ⟨c, hc, hxc⟩ := mem_An.1 h
  exact mem_An.2 ⟨c.2, hc.1, key hxc⟩

private theorem not_mem_An_of_last {T : ℕ} {C : Set V} {x : Fin (T + 1) × V}
    (hx : (x.1 : ℕ) = T) : x ∉ (G.unrolled T).An (slicesBelow T C) := by
  intro h
  obtain ⟨c, hc, hxc⟩ := mem_An.1 h
  rcases Relation.ReflTransGen.cases_head hxc with heq | ⟨y, hy, -⟩
  · have h1 : (c.1 : ℕ) < T := hc.2
    rw [← heq] at h1
    omega
  · exact not_dir_of_last hx hy

/-- Projecting a walk in the unrolled graph to `G`. A node at time `T` cannot be a
non-endpoint node satisfying the interior conditions. -/
private theorem exists_walk_snd {T : ℕ} {C : Set V} :
    ∀ {x y : Fin (T + 1) × V} (W : (G.unrolled T).Walk x y) (h : Prop),
      (h ∨ (x.1 : ℕ) < T) →
      W.InteriorFrom ((G.unrolled T).An (slicesBelow T C)) (slicesBelow T C) h →
      ∃ W' : G.Walk x.2 y.2, W'.InteriorFrom (G.An C) C h ∧ (W'.LastHead h ↔ W.LastHead h)
  | _, _, .nil _, _, _, _ => ⟨.nil _, Walk.interiorFrom_nil.2 trivial, Iff.rfl⟩
  | x, _, .cons (b := y) t W, h, hx, hW => by
    rw [Walk.interiorFrom_cons] at hW
    obtain ⟨t', hs, ht⟩ := exists_step_snd t
    have hy : t.HeadAtTarget ∨ (y.1 : ℕ) < T := by
      by_cases hyT : (y.1 : ℕ) = T
      · exact .inl (headAtTarget_of_last t hyT)
      · have := y.1.isLt
        exact .inr (by omega)
    obtain ⟨W', hW', hl⟩ := exists_walk_snd W t.HeadAtTarget hy hW.2.2
    refine ⟨.cons t' W', (Walk.interiorFrom_cons _ _).2
      ⟨fun hh => snd_mem_An (hW.1 ⟨hh.1, hs.1 hh.2⟩), fun hn hC => ?_, ?_⟩, ?_⟩
    · by_cases hxT : (x.1 : ℕ) = T
      · have hh : h := hx.elim id fun hlt => absurd hxT (by omega)
        exact not_mem_An_of_last hxT (hW.1 ⟨hh, headAtSource_of_last t hxT⟩)
      · have := x.1.isLt
        exact hW.2.1 (fun hh => hn ⟨hh.1, hs.2 hh.2⟩) ⟨hC, by omega⟩
    · rw [propext ht]
      exact hW'
    · change W'.LastHead t'.HeadAtTarget ↔ W.LastHead t.HeadAtTarget
      rw [propext ht]
      exact hl

private theorem lastHead_of_last {T : ℕ} :
    ∀ {x y : Fin (T + 1) × V} (W : (G.unrolled T).Walk x y) (h : Prop), (y.1 : ℕ) = T →
      (0 < W.length ∨ h) → W.LastHead h
  | _, _, .nil _, _, _, hh => hh.elim (fun h0 => by simp at h0) id
  | _, _, .cons t (.nil _), _, hy, _ => headAtTarget_of_last t hy
  | _, _, .cons s (.cons t' W), _, hy, _ =>
    lastHead_of_last (.cons t' W) s.HeadAtTarget hy (Or.inl (by simp))

/-- **Lemma C.3**, first claim. If `B` is `μ`-separated from `A` given `C` in `G`, then
`(A \ C)_{0:(T-1)}` and `B_T` are `d`-separated by `C_{0:(T-1)}` in the unrolled graph
`D_T(G)`. -/
theorem mSep_unrolled_of_muSep (G : DMG V) (T : ℕ) (A B C : Set V) (h : G.MuSep A B C) :
    (G.unrolled T).MSep (slicesBelow T (A \ C)) (sliceAt T B) (slicesBelow T C) := by
  rw [mSep_iff]
  rintro x ⟨⟨hxA, hxC⟩, hxT⟩ y ⟨hyB, hyT⟩ W hW
  cases W with
  | nil => omega
  | @cons _ y' _ s W₀ =>
    have hint := (Walk.mInterior_cons s W₀).1 (Walk.mConnecting_iff.1 hW).2
    obtain ⟨s', -, ht⟩ := exists_step_snd s
    have hy' : s.HeadAtTarget ∨ (y'.1 : ℕ) < T := by
      by_cases hyT' : (y'.1 : ℕ) = T
      · exact .inl (headAtTarget_of_last s hyT')
      · have := y'.1.isLt
        exact .inr (by omega)
    obtain ⟨W', hW', hl⟩ := exists_walk_snd W₀ s.HeadAtTarget hy' hint
    have hlast : W₀.LastHead s.HeadAtTarget := by
      cases W₀ with
      | nil => exact headAtTarget_of_last s hyT
      | cons t W₁ => exact lastHead_of_last (.cons t W₁) _ hyT (.inl (by simp))
    refine muSep_iff.1 h x.2 hxA y.2 hyB (.cons s' W') ((Walk.muConnecting_cons _ _).2 ⟨hxC, ?_⟩)
    rw [Walk.openFrom_iff_interiorFrom_lastHead, propext ht]
    exact ⟨hW', hl.2 hlast⟩

/-- A directed path in `G` is unrolled forward in time. -/
private theorem exists_chain_unrolled {b c : V} (hbc : Relation.ReflTransGen G.dir b c) :
    ∃ d : ℕ, ∀ (T t : ℕ) (ht : t + d ≤ T), ∃ k : Fin (T + 1), (k : ℕ) = t + d ∧
      Relation.ReflTransGen (G.unrolled T).dir (⟨t, by omega⟩, b) (k, c) := by
  induction hbc using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun T t ht => ⟨⟨t, by omega⟩, rfl, .refl⟩⟩
  | @head b b₁ hbb₁ _ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 1, fun T t ht => ?_⟩
    obtain ⟨k, hk, hch⟩ := hd T (t + 1) (by omega)
    refine ⟨k, by omega, .head ?_ hch⟩
    exact unrolled_dir_iff.2 ⟨hbb₁, Fin.mk_lt_mk.2 (Nat.lt_succ_self t)⟩

private theorem exists_mem_An_unrolled {C : Set V} {b : V} (hb : b ∈ G.An C) :
    ∃ d : ℕ, ∀ (T t : ℕ) (ht : t + d < T),
      ((⟨t, by omega⟩ : Fin (T + 1)), b) ∈ (G.unrolled T).An (slicesBelow T C) := by
  obtain ⟨c, hc, hbc⟩ := mem_An.1 hb
  obtain ⟨d, hd⟩ := exists_chain_unrolled hbc
  refine ⟨d, fun T t ht => ?_⟩
  obtain ⟨k, hk, hch⟩ := hd T t (by omega)
  exact mem_An.2 ⟨(k, c), ⟨hc, by
    change (k : ℕ) < T
    omega⟩, hch⟩

/-- Unrolling an open walk in a directed graph: the walk starts at time `t`, every edge
except the last moves one step forward or backward in time, and the last edge jumps to
time `T`. -/
private theorem exists_lift (hG : G.IsDG) {C : Set V} :
    ∀ {b c : V} (w : G.Walk b c) (h : Prop), 0 < w.length → w.OpenFrom (G.An C) C h →
      ∃ D : ℕ, ∀ (T t : ℕ) (_ : w.length ≤ t) (hhi : t + w.length + D < T),
        ∃ W : (G.unrolled T).Walk (⟨t, by omega⟩, b) (Fin.last T, c),
          W.OpenFrom ((G.unrolled T).An (slicesBelow T C)) (slicesBelow T C) h ∧
            ∀ x ∈ W.sources, (x.1 : ℕ) < T
  | _, _, .nil _, _, hpos, _ => by simp at hpos
  | b, c, .cons u (.nil _), h, _, hw => by
    rw [Walk.openFrom_cons, Walk.openFrom_nil] at hw
    cases u with
    | fwd hd =>
      refine ⟨0, fun T t hlo hhi => ?_⟩
      have hlt : (⟨t, by omega⟩ : Fin (T + 1)) < Fin.last T := by
        change t < T
        omega
      refine ⟨.cons (.fwd (unrolled_dir_iff.2 ⟨hd, hlt⟩)) (.nil _), ?_, ?_⟩
      · rw [Walk.openFrom_cons, Walk.openFrom_nil]
        exact ⟨fun hh => absurd hh.2 (by simp), fun _ hx => hw.2.1 (by simp) hx.1,
          by simp⟩
      · intro x hx
        obtain rfl : x = _ := by simpa using hx
        change t < T
        omega
    | bwd hd => simp at hw
    | bi hb => exact (isDG_iff.1 hG _ _ hb).elim
  | b, c, .cons (b := b') u (.cons u' w'), h, _, hw => by
    rw [Walk.openFrom_cons] at hw
    obtain ⟨D', hD'⟩ := exists_lift hG (.cons u' w') u.HeadAtTarget (by simp) hw.2.2
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (h ∧ u.HeadAtSource) → ∀ (T t : ℕ) (ht : t + d < T),
        ((⟨t, by omega⟩ : Fin (T + 1)), b) ∈ (G.unrolled T).An (slicesBelow T C) := by
      by_cases hcol : h ∧ u.HeadAtSource
      · obtain ⟨d, hd⟩ := exists_mem_An_unrolled (hw.1 hcol)
        exact ⟨d, fun _ => hd⟩
      · exact ⟨0, fun hh => absurd hh hcol⟩
    refine ⟨D' + d, fun T t hlo hhi => ?_⟩
    simp only [Walk.length_cons] at hlo hhi
    cases u with
    | fwd hdir =>
      obtain ⟨W', hW', hsrc⟩ := hD' T (t + 1) (by simp only [Walk.length_cons]; omega)
        (by simp only [Walk.length_cons]; omega)
      refine ⟨.cons (.fwd (unrolled_dir_iff.2 ⟨hdir, Fin.mk_lt_mk.2 (Nat.lt_succ_self t)⟩)) W',
        ?_, ?_⟩
      · rw [Walk.openFrom_cons]
        exact ⟨fun hh => absurd hh.2 (by simp), fun _ hx => hw.2.1 (by simp) hx.1,
          by simpa using hW'⟩
      · intro x hx
        rw [Walk.sources_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · change t < T
          omega
        · exact hsrc x hx
    | bwd hdir =>
      obtain ⟨W', hW', hsrc⟩ := hD' T (t - 1) (by simp only [Walk.length_cons]; omega)
        (by simp only [Walk.length_cons]; omega)
      have hlt : (⟨t - 1, by omega⟩ : Fin (T + 1)) < ⟨t, by omega⟩ :=
        Fin.mk_lt_mk.2 (Nat.sub_lt (by omega) Nat.one_pos)
      refine ⟨.cons (.bwd (unrolled_dir_iff.2 ⟨hdir, hlt⟩)) W', ?_, ?_⟩
      · rw [Walk.openFrom_cons]
        exact ⟨fun hh => hd ⟨hh.1, by simp⟩ T t (by omega),
          fun hn hx => hw.2.1 (fun hh => hn ⟨hh.1, by simp⟩) hx.1, by simpa using hW'⟩
      · intro x hx
        rw [Walk.sources_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · change t < T
          omega
        · exact hsrc x hx
    | bi hb => exact (isDG_iff.1 hG _ _ hb).elim

/-- A `μ`-connecting walk in a directed graph gives, for all large `T`, a `d`-connecting path
in the unrolled graph from a node before time `T` to the final node at time `T`. -/
private theorem exists_mConnecting_unrolled (hG : G.IsDG) {C : Set V} {α β : V}
    (w : G.Walk α β) (hw : w.MuConnecting C) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ (x : Fin (T + 1) × V), x.2 = α ∧ (x.1 : ℕ) < T ∧
      ∃ W : (G.unrolled T).Walk x (Fin.last T, β), W.MConnecting (slicesBelow T C) := by
  have hpos : 0 < w.length := by
    cases w with
    | nil => exact (Walk.not_muConnecting_nil hw).elim
    | cons s w => simp
  rw [Walk.muConnecting_iff_interiorFrom] at hw
  obtain ⟨D, hD⟩ := exists_lift hG w False hpos (Walk.openFrom_iff_interiorFrom_lastHead.2 hw)
  refine ⟨w.length + w.length + D + 1, fun T hT => ?_⟩
  obtain ⟨W, hW, hsrc⟩ := hD T w.length le_rfl (by omega)
  obtain ⟨ρ, h1, h2, h3, -⟩ := Walk.exists_nodup_openFrom _ W False le_rfl hW
  refine ⟨_, rfl, ?_, ρ, Walk.mConnecting_iff.2 ⟨?_, Walk.mInterior_of_interiorFrom
    (Walk.openFrom_iff_interiorFrom_lastHead.1 h1).1⟩⟩
  · change w.length < T
    omega
  · rw [Walk.isPath_iff, Walk.support_eq_sources_append]
    refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    obtain rfl : y = _ := by simpa using hy
    have hlt := hsrc x (h3 hx)
    rw [hxy] at hlt
    exact absurd hlt (by simp)

/-- **Lemma C.3**, second claim for fixed sets. Let `G` be a DG. For large enough `T`,
`d`-separation of `(A \ C)_{0:(T-1)}` and `B_T` by `C_{0:(T-1)}` in `D_T(G)` implies that `B`
is `μ`-separated from `A` given `C` in `G`. -/
theorem exists_forall_muSep_of_mSep_unrolled (hG : G.IsDG) (A B C : Set V) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      (G.unrolled T).MSep (slicesBelow T (A \ C)) (sliceAt T B) (slicesBelow T C) →
        G.MuSep A B C := by
  by_cases h : G.MuSep A B C
  · exact ⟨0, fun _ _ _ => h⟩
  · rw [muSep_iff] at h
    push Not at h
    obtain ⟨α, hα, β, hβ, w, hw⟩ := h
    have hαC : α ∉ C := by
      cases w with
      | nil => exact (Walk.not_muConnecting_nil hw).elim
      | cons s w₀ => exact ((Walk.muConnecting_cons s w₀).1 hw).1
    obtain ⟨T₀, hT₀⟩ := exists_mConnecting_unrolled hG w hw
    refine ⟨T₀, fun T hT hsep => ?_⟩
    obtain ⟨x, hxα, hxT, W, hW⟩ := hT₀ T hT
    exact (mSep_iff.1 hsep x ⟨⟨hxα ▸ hα, hxα ▸ hαC⟩, hxT⟩ (Fin.last T, β) ⟨hβ, rfl⟩ W hW).elim

/-- **Lemma C.3**, second claim. Let `G` be a DG on a finite node set. For large enough `T`,
the implication of the first claim can be reversed, for all `A, B, C ⊆ V`. -/
theorem exists_forall_muSep_iff_mSep_unrolled [Finite V] (hG : G.IsDG) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ A B C : Set V,
      G.MuSep A B C ↔
        (G.unrolled T).MSep (slicesBelow T (A \ C)) (sliceAt T B) (slicesBelow T C) := by
  choose f hf using fun p : Set V × Set V × Set V =>
    exists_forall_muSep_of_mSep_unrolled hG p.1 p.2.1 p.2.2
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  exact ⟨N, fun T hT A B C => ⟨mSep_unrolled_of_muSep G T A B C,
    hf (A, B, C) T (le_trans (hN (Set.mem_range_self _)) hT)⟩⟩

end DMG

end

end Papers.arxiv_1802_10163
