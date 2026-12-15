/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Augmentation
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Card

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

/-- A directed path in `G`, given by its nodes `f 0, …, f n`. -/
private theorem exists_dirPath {b c : V} (h : Relation.ReflTransGen G.dir b c) :
    ∃ (n : ℕ) (f : ℕ → V), f 0 = b ∧ f n = c ∧ ∀ i < n, G.dir (f i) (f (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => c, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @head b b₁ hbb₁ _ ih =>
    obtain ⟨n, f, h0, hn, hf⟩ := ih
    refine ⟨n + 1, fun k => if k = 0 then b else f (k - 1), by simp, by simpa using hn, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [h0] using hbb₁
    | succ j => simpa using hf j (by omega)

/-- In a finite graph, a directed path between two nodes can be chosen with at most `|E|`
edges: a directed path of minimal length does not use an edge twice. -/
private theorem exists_short_dirPath [Finite V] {b c : V}
    (h : Relation.ReflTransGen G.dir b c) :
    ∃ (n : ℕ) (f : ℕ → V), n ≤ G.dirSet.ncard ∧ f 0 = b ∧ f n = c ∧
      ∀ i < n, G.dir (f i) (f (i + 1)) := by
  classical
  have hex := exists_dirPath h
  obtain ⟨n, ⟨f, h0, hn, hf⟩, hmin⟩ : ∃ n : ℕ,
      (∃ f : ℕ → V, f 0 = b ∧ f n = c ∧ ∀ i < n, G.dir (f i) (f (i + 1))) ∧
      ∀ m < n, ¬ ∃ f : ℕ → V, f 0 = b ∧ f m = c ∧ ∀ i < m, G.dir (f i) (f (i + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨n, f, ?_, h0, hn, hf⟩
  by_contra hlt
  rw [not_le] at hlt
  -- if `f i = f j` with `i < j < n`, the path can be shortened
  have key : ∀ i j : ℕ, i < j → j < n → f i = f j → False := by
    intro i j hij hj hfij
    refine hmin (n - (j - i)) (by omega)
      ⟨fun k => if k ≤ i then f k else f (k + (j - i)), ?_, ?_, ?_⟩
    · dsimp only
      rw [ite_eq_left (Nat.zero_le i)]
      exact h0
    · dsimp only
      rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
      exact hn
    · intro k hk
      dsimp only
      by_cases hki : k + 1 ≤ i
      · rw [ite_eq_left (by omega), ite_eq_left hki]
        exact hf k (by omega)
      · by_cases hk' : k ≤ i
        · have hk_eq : k = i := by omega
          rw [ite_eq_left hk', ite_eq_right hki, hk_eq, hfij,
            show i + 1 + (j - i) = j + 1 by omega]
          exact hf j hj
        · rw [ite_eq_right hk', ite_eq_right hki, show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hf _ (by omega)
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to
    (s := ((Finset.range n : Finset ℕ) : Set ℕ)) (t := G.dirSet)
    (f := fun i => (f i, f (i + 1)))
    (by rw [Set.ncard_coe_finset, Finset.card_range]; exact hlt)
    (fun i hi => hf i (Finset.mem_range.1 (Finset.mem_coe.1 hi)))
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  have hfij : f i = f j := (Prod.mk.inj heq).1
  rcases Nat.lt_or_gt_of_ne hij with hlt' | hlt'
  · exact key i j hlt' hj' hfij
  · exact key j i hlt' hi' hfij.symm

/-- A directed path in `G` with nodes `f 0, …, f n` is unrolled forward in time, starting at
time `t`. -/
private theorem reflTransGen_unrolled {T : ℕ} (f : ℕ → V) :
    ∀ (n t : ℕ) (_ : ∀ i < n, G.dir (f i) (f (i + 1))) (ht : t + n ≤ T),
      Relation.ReflTransGen (G.unrolled T).dir
        ((⟨t, by omega⟩ : Fin (T + 1)), f 0) ((⟨t + n, by omega⟩ : Fin (T + 1)), f n)
  | 0, _, _, _ => .refl
  | n + 1, t, hf, ht =>
    (reflTransGen_unrolled f n t (fun i hi => hf i (by omega)) (by omega)).tail
      (unrolled_dir_iff.2 ⟨hf n (by omega), Fin.mk_lt_mk.2 (by omega)⟩)

/-- The nodes `b` of `G` such that `x_t^b` is an ancestor of `C_{0:(T-1)}` in `D_T(G)`
whenever `t + d < T`. -/
private def lateAn (G : DMG V) (C : Set V) (d : ℕ) : Set V :=
  {b | ∀ (T t : ℕ) (ht : t + d < T),
    ((⟨t, by omega⟩ : Fin (T + 1)), b) ∈ (G.unrolled T).An (slicesBelow T C)}

private theorem mem_lateAn {C : Set V} {d : ℕ} {b : V} :
    b ∈ G.lateAn C d ↔ ∀ (T t : ℕ) (ht : t + d < T),
      ((⟨t, by omega⟩ : Fin (T + 1)), b) ∈ (G.unrolled T).An (slicesBelow T C) := Iff.rfl

private theorem lateAn_mono {C : Set V} {d d' : ℕ} (h : d ≤ d') :
    G.lateAn C d ⊆ G.lateAn C d' :=
  fun _ hb => mem_lateAn.2 fun T t _ => mem_lateAn.1 hb T t (by omega)

private theorem mem_lateAn_of_dirPath {C : Set V} {b c : V} (hc : c ∈ C) (n : ℕ) (f : ℕ → V)
    (h0 : f 0 = b) (hn : f n = c) (hf : ∀ i < n, G.dir (f i) (f (i + 1))) :
    b ∈ G.lateAn C n := by
  refine mem_lateAn.2 fun T t ht => ?_
  have hch := reflTransGen_unrolled (T := T) f n t hf (by omega)
  rw [h0, hn] at hch
  exact mem_An.2 ⟨(⟨t + n, by omega⟩, c), ⟨hc, by
    change t + n < T
    omega⟩, hch⟩

/-- In a finite graph, an ancestor `b` of `C` has a directed path to `C` with at most `|E|`
edges, and so `x_t^b` is an ancestor of `C_{0:(T-1)}` in `D_T(G)` when `t + |E| < T`. -/
private theorem An_subset_lateAn [Finite V] (C : Set V) :
    G.An C ⊆ G.lateAn C G.dirSet.ncard := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := mem_An.1 hb
  obtain ⟨n, f, hn, h0, hfn, hf⟩ := exists_short_dirPath hbc
  exact lateAn_mono hn (mem_lateAn_of_dirPath hc n f h0 hfn hf)

/-- For a single open walk there is a `d` such that all its colliders `b` satisfy that `x_t^b`
is an ancestor of `C_{0:(T-1)}` in `D_T(G)` when `t + d < T`, without finiteness assumptions on
the graph. -/
private theorem exists_openFrom_lateAn {C : Set V} :
    ∀ {b c : V} (w : G.Walk b c) (h : Prop), w.OpenFrom (G.An C) C h →
      ∃ d : ℕ, w.OpenFrom (G.lateAn C d) C h
  | _, _, .nil _, _, hw => ⟨0, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hw)⟩
  | _, _, .cons t w, h, hw => by
    rw [Walk.openFrom_cons] at hw
    obtain ⟨d₁, hd₁⟩ := exists_openFrom_lateAn w _ hw.2.2
    by_cases hcol : h ∧ t.HeadAtSource
    · obtain ⟨c, hc, hbc⟩ := mem_An.1 (hw.1 hcol)
      obtain ⟨n, f, h0, hn, hf⟩ := exists_dirPath hbc
      exact ⟨d₁ + n, (Walk.openFrom_cons _ _).2
        ⟨fun _ => lateAn_mono (Nat.le_add_left _ _) (mem_lateAn_of_dirPath hc n f h0 hn hf),
          hw.2.1, hd₁.mono (lateAn_mono (Nat.le_add_right _ _))⟩⟩
    · exact ⟨d₁, (Walk.openFrom_cons _ _).2 ⟨fun hh => absurd hh hcol, hw.2.1, hd₁⟩⟩

/-- The construction in the proof of Lemma C.3. Let `w` be an open walk
`α_1 ∼ ⋯ ∼ α_{l-1} → α_l` in a directed graph. Starting from `x_T^{α_l}`, the edge between
`x_s^{α_{l-1}}` and `x_T^{α_l}` is chosen, and for the remaining edges `α_k ∼ α_{k+1}` the
edge `x_{s_k - 1}^{α_k} → x_{s_k}^{α_{k+1}}` is chosen if `α_k → α_{k+1}`, and
`x_{s_k}^{α_{k+1}} → x_{s_k + 1}^{α_k}` if `α_k ← α_{k+1}`, where `s_k` is determined by the
previous edge. The first node of the resulting walk is `x_t^{α_1}`, and every node but the
last is in a time slice between `s - (l - 2)` and `s + (l - 2)`. No noncollider is in
`C_{0:(T-1)}`, and every collider is in `An(C_{0:(T-1)})` when `s + l + d ≤ T`, where `d` is
such that `x_t^b ∈ An(C_{0:(T-1)})` for the colliders `b` of `w` when `t + d < T`. -/
private theorem exists_lift (hG : G.IsDG) {C : Set V} (d : ℕ) :
    ∀ {b c : V} (w : G.Walk b c) (h : Prop), 0 < w.length → w.OpenFrom (G.lateAn C d) C h →
      ∀ (T s : ℕ), w.length ≤ s + 1 → s + w.length + d ≤ T →
        ∃ (t : ℕ) (ht : t < T + 1), s + 1 ≤ t + w.length ∧ t + 1 ≤ s + w.length ∧
          ∃ W : (G.unrolled T).Walk (⟨t, ht⟩, b) (Fin.last T, c),
            W.OpenFrom ((G.unrolled T).An (slicesBelow T C)) (slicesBelow T C) h ∧
              ∀ x ∈ W.sources, (x.1 : ℕ) < T
  | _, _, .nil _, _, hpos, _ => by simp at hpos
  | b, c, .cons u (.nil _), h, _, hw => by
    intro T s hlo hhi
    rw [Walk.openFrom_cons, Walk.openFrom_nil] at hw
    simp only [Walk.length_cons, Walk.length_nil] at hlo hhi ⊢
    cases u with
    | fwd hd =>
      have hlt : (⟨s, by omega⟩ : Fin (T + 1)) < Fin.last T := by
        change s < T
        omega
      refine ⟨s, by omega, by omega, by omega,
        .cons (.fwd (unrolled_dir_iff.2 ⟨hd, hlt⟩)) (.nil _), ?_, ?_⟩
      · rw [Walk.openFrom_cons, Walk.openFrom_nil]
        exact ⟨fun hh => absurd hh.2 (by simp), fun _ hx => hw.2.1 (by simp) hx.1,
          by simp⟩
      · intro x hx
        obtain rfl : x = _ := by simpa using hx
        change s < T
        omega
    | bwd hd => simp at hw
    | bi hb => exact (isDG_iff.1 hG _ _ hb).elim
  | b, c, .cons (b := b') u (.cons u' w'), h, _, hw => by
    intro T s hlo hhi
    rw [Walk.openFrom_cons] at hw
    simp only [Walk.length_cons] at hlo hhi ⊢
    obtain ⟨t', ht', b1, b2, W', hW', hsrc⟩ := exists_lift hG d (.cons u' w') u.HeadAtTarget
      (by simp) hw.2.2 T s (by simp only [Walk.length_cons]; omega)
      (by simp only [Walk.length_cons]; omega)
    simp only [Walk.length_cons] at b1 b2
    cases u with
    | fwd hdir =>
      have hlt : (⟨t' - 1, by omega⟩ : Fin (T + 1)) < ⟨t', ht'⟩ := Fin.mk_lt_mk.2 (by omega)
      refine ⟨t' - 1, by omega, by omega, by omega,
        .cons (.fwd (unrolled_dir_iff.2 ⟨hdir, hlt⟩)) W', ?_, ?_⟩
      · rw [Walk.openFrom_cons]
        exact ⟨fun hh => absurd hh.2 (by simp), fun _ hx => hw.2.1 (by simp) hx.1,
          by simpa using hW'⟩
      · intro x hx
        rw [Walk.sources_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · change t' - 1 < T
          omega
        · exact hsrc x hx
    | bwd hdir =>
      have hlt : (⟨t', ht'⟩ : Fin (T + 1)) < ⟨t' + 1, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
      refine ⟨t' + 1, by omega, by omega, by omega,
        .cons (.bwd (unrolled_dir_iff.2 ⟨hdir, hlt⟩)) W', ?_, ?_⟩
      · rw [Walk.openFrom_cons]
        exact ⟨fun hh => mem_lateAn.1 (hw.1 ⟨hh.1, by simp⟩) T (t' + 1) (by omega),
          fun hn hx => hw.2.1 (fun hh => hn ⟨hh.1, by simp⟩) hx.1, by simpa using hW'⟩
      · intro x hx
        rw [Walk.sources_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · change t' + 1 < T
          omega
        · exact hsrc x hx
    | bi hb => exact (isDG_iff.1 hG _ _ hb).elim

/-- The `d`-connecting walk of `exists_lift` can be trimmed down to a `d`-connecting path in
the unrolled graph from a node before time `T` to the final node at time `T`. -/
private theorem exists_mConnecting_unrolled (hG : G.IsDG) {C : Set V} {α β : V} (d : ℕ)
    (w : G.Walk α β) (hpos : 0 < w.length) (hw : w.OpenFrom (G.lateAn C d) C False)
    {T s : ℕ} (hlo : w.length ≤ s + 1) (hhi : s + w.length + d ≤ T) :
    ∃ (x : Fin (T + 1) × V), x.2 = α ∧ (x.1 : ℕ) < T ∧
      ∃ W : (G.unrolled T).Walk x (Fin.last T, β), W.MConnecting (slicesBelow T C) := by
  obtain ⟨t, ht, -, b2, W, hW, hsrc⟩ := exists_lift hG d w False hpos hw T s hlo hhi
  obtain ⟨ρ, h1, h2, h3, -⟩ := Walk.exists_nodup_openFrom _ W False le_rfl hW
  refine ⟨_, rfl, ?_, ρ, Walk.mConnecting_iff.2 ⟨?_, Walk.mInterior_of_interiorFrom
    (Walk.openFrom_iff_interiorFrom_lastHead.1 h1).1⟩⟩
  · change t < T
    omega
  · rw [Walk.isPath_iff, Walk.support_eq_sources_append]
    refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    obtain rfl : y = _ := by simpa using hy
    have hlt := hsrc x (h3 hx)
    rw [hxy] at hlt
    exact absurd hlt (by simp)

/-- A walk in a finite directed graph on which no node occurs twice as the starting node of an
edge, in particular a route, has length at most `|E| + 1`: its edges are distinct, except that
the last edge can be equal to the edge before it. -/
private theorem length_le_of_nodup_sources [Finite V] (hG : G.IsDG) {a b : V} (w : G.Walk a b)
    (hnd : w.sources.Nodup) : w.length ≤ G.dirSet.ncard + 1 := by
  have key : ∀ {a b : V} (w : G.Walk a b), w.sources.Nodup →
      ∃ S : Set (V × V), S ⊆ G.dirSet ∧ (∀ e ∈ S, e.1 ∈ w.support ∧ e.2 ∈ w.support) ∧
        (b ∉ w.sources → w.length ≤ S.ncard) ∧ w.length ≤ S.ncard + 1 := by
    intro a b w
    induction w with
    | nil _ =>
      exact fun _ => ⟨∅, Set.empty_subset _, fun e he => absurd he (Set.notMem_empty e),
        fun _ => by simp, by simp⟩
    | @cons a b' b t w ih =>
      intro hnd
      rw [Walk.sources_cons, List.nodup_cons] at hnd
      obtain ⟨S, hS, hsupp, h1, h2⟩ := ih hnd.2
      obtain ⟨e, he, hea⟩ : ∃ e : V × V, e ∈ G.dirSet ∧
          ((e.1 = a ∧ e.2 = b') ∨ (e.1 = b' ∧ e.2 = a)) := by
        cases t with
        | fwd h => exact ⟨(a, b'), h, .inl ⟨rfl, rfl⟩⟩
        | bwd h => exact ⟨(b', a), h, .inr ⟨rfl, rfl⟩⟩
        | bi h => exact (isDG_iff.1 hG _ _ h).elim
      have hb' : b' ∈ w.support := w.start_mem_support
      have hnew : a ∉ w.support → e ∉ S := fun ha heS => by
        rcases hea with ⟨h, -⟩ | ⟨-, h⟩
        · exact ha (h ▸ (hsupp e heS).1)
        · exact ha (h ▸ (hsupp e heS).2)
      have hsup : a ≠ b → a ∉ w.support := fun hab ha => by
        rw [Walk.support_eq_sources_append, List.mem_append, List.mem_singleton] at ha
        exact ha.elim hnd.1 hab
      refine ⟨insert e S, Set.insert_subset he hS, ?_, ?_, ?_⟩
      · intro e' he'
        rw [Walk.support_cons]
        rcases Set.mem_insert_iff.1 he' with rfl | he'
        · rcases hea with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact ⟨by simp [h1'], by simp [h2', hb']⟩
          · exact ⟨by simp [h1', hb'], by simp [h2']⟩
        · exact ⟨List.mem_cons_of_mem _ (hsupp e' he').1,
            List.mem_cons_of_mem _ (hsupp e' he').2⟩
      · intro hb
        rw [Walk.sources_cons, List.mem_cons, not_or] at hb
        rw [Walk.length_cons, Set.ncard_insert_of_notMem (hnew (hsup (Ne.symm hb.1)))]
        exact Nat.succ_le_succ (h1 hb.2)
      · rw [Walk.length_cons]
        by_cases hb : b ∈ w.sources
        · have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
          rw [Set.ncard_insert_of_notMem (hnew (hsup hab))]
          omega
        · have h3 := Set.ncard_le_ncard_insert e S
          have h4 := h1 hb
          omega
  obtain ⟨S, hS, -, -, h2⟩ := key w hnd
  exact h2.trans (Nat.succ_le_succ (Set.ncard_le_ncard hS))

/-- **Lemma C.3**, second claim, with the bound from the proof in the source. Let `G` be a DG
on a finite node set with edge set `E`, and let `T ≥ 3(|E| + 1) + 1`. If `(A \ C)_{0:(T-1)}`
and `B_T` are `d`-separated by `C_{0:(T-1)}` in `D_T(G)`, then `B` is `μ`-separated from `A`
given `C` in `G`.

The proof follows the source. A `μ`-connecting walk `ω` from `A` to `B` given `C` can be
assumed to be a route (Proposition 3.5), which has length at most `|E| + 1`. A `d`-connecting
walk in `D_T(G)` is constructed from `ω` with its last edge from time `|E| + 1` to time `T`
(`exists_lift`). Its colliders are in time slices `0` to `2(|E| + 1)` and are therefore
ancestors of `C_{0:(T-1)}`. The walk is trimmed down to a `d`-connecting path. -/
theorem muSep_of_mSep_unrolled [Finite V] (hG : G.IsDG) {T : ℕ}
    (hT : 3 * (G.dirSet.ncard + 1) + 1 ≤ T) (A B C : Set V)
    (hsep : (G.unrolled T).MSep (slicesBelow T (A \ C)) (sliceAt T B) (slicesBelow T C)) :
    G.MuSep A B C := by
  rw [muSep_iff]
  intro α hα β hβ ω hω
  have hαC : α ∉ C := by
    cases ω with
    | nil => exact (Walk.not_muConnecting_nil hω).elim
    | cons s w₀ => exact ((Walk.muConnecting_cons s w₀).1 hω).1
  rw [Walk.muConnecting_iff_interiorFrom] at hω
  obtain ⟨ρ, h1, h2, -, -⟩ := Walk.exists_nodup_openFrom _ ω False le_rfl
    (Walk.openFrom_iff_interiorFrom_lastHead.2 hω)
  have hpos : 0 < ρ.length := by
    cases ρ with
    | nil => exact (Walk.openFrom_nil.1 h1).elim
    | cons s ρ₀ => simp
  have hlen := length_le_of_nodup_sources hG ρ h2
  obtain ⟨x, hxα, hxT, W, hW⟩ := exists_mConnecting_unrolled hG G.dirSet.ncard ρ hpos
    (h1.mono (An_subset_lateAn C)) (T := T) (s := G.dirSet.ncard + 1) (by omega) (by omega)
  exact mSep_iff.1 hsep x ⟨⟨hxα ▸ hα, hxα ▸ hαC⟩, hxT⟩ (Fin.last T, β) ⟨hβ, rfl⟩ W hW

/-- A version of the second claim of Lemma C.3 for fixed sets `A, B, C`, without finiteness
assumptions on `G`: for large enough `T`, `d`-separation of `(A \ C)_{0:(T-1)}` and `B_T` by
`C_{0:(T-1)}` in `D_T(G)` implies that `B` is `μ`-separated from `A` given `C` in `G`. Here
`T` is large relative to a `μ`-connecting walk and directed paths from its colliders to
`C`. This version is not in the source. -/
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
    have hpos : 0 < w.length := by
      cases w with
      | nil => exact (Walk.not_muConnecting_nil hw).elim
      | cons s w₀ => simp
    rw [Walk.muConnecting_iff_interiorFrom] at hw
    obtain ⟨d, hd⟩ := exists_openFrom_lateAn w False
      (Walk.openFrom_iff_interiorFrom_lastHead.2 hw)
    refine ⟨w.length + w.length + d, fun T hT hsep => ?_⟩
    obtain ⟨x, hxα, hxT, W, hW⟩ := exists_mConnecting_unrolled hG d w hpos hd (T := T)
      (s := w.length) (by omega) (by omega)
    exact (mSep_iff.1 hsep x ⟨⟨hxα ▸ hα, hxα ▸ hαC⟩, hxT⟩ (Fin.last T, β) ⟨hβ, rfl⟩ W hW).elim

/-- **Lemma C.3**, second claim. Let `G` be a DG on a finite node set. For large enough `T`,
namely `T ≥ 3(|E| + 1) + 1`, the implication of the first claim can be reversed, for all
`A, B, C ⊆ V`. -/
theorem exists_forall_muSep_iff_mSep_unrolled [Finite V] (hG : G.IsDG) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ A B C : Set V,
      G.MuSep A B C ↔
        (G.unrolled T).MSep (slicesBelow T (A \ C)) (sliceAt T B) (slicesBelow T C) :=
  ⟨3 * (G.dirSet.ncard + 1) + 1, fun T hT A B C =>
    ⟨mSep_unrolled_of_muSep G T A B C, muSep_of_mSep_unrolled hG hT A B C⟩⟩

end DMG

end

end Papers.arxiv_1802_10163
