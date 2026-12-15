/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Maximal

/-!
# Removing edges from a maximal DMG

Consequences of maximality used for constructing directed mixed equivalence graphs
(Section 5.5 and Section F of the supplementary material of arXiv:1802.10163v2), in
particular Lemma F.2: in a maximal DMG
containing `α → β` and `α ↔ β`, the edge `α → β` can be removed without changing the
independence model, and if `β → α` is also present then so can `α ↔ β`. Lemma F.1 and
Propositions 5.11 and 5.12 characterize when a directed or bidirected edge of a maximal DMG can
be removed.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G N : DMG V}

theorem IsMaximal.hasEdge_of_indepModel_eq (hN : N.IsMaximal) {e : Edge V}
    (h : (N.addEdge e).indepModel = N.indepModel) : N.HasEdge e := by
  by_contra he
  exact isMaximal_iff.1 hN e he h

/-- In a maximal DMG, every potential parent is a parent. -/
theorem IsMaximal.dir_of_potentialParent (hN : N.IsMaximal) {α β : V}
    (h : N.indepModel.PotentialParent α β) : N.dir α β :=
  hN.hasEdge_of_indepModel_eq (e := .inl (α, β)) (indepModel_addDir_of_potentialParent h).symm

/-- In a maximal DMG, potential siblings are siblings. -/
theorem IsMaximal.bi_of_potentialSiblings (hN : N.IsMaximal) {α β : V}
    (h : N.indepModel.PotentialSiblings α β) : N.bi α β :=
  hN.hasEdge_of_indepModel_eq (e := .inr (α, β)) (indepModel_addBi_of_potentialSiblings h).symm

/-- In a maximal DMG, a bidirected inducing path from `α` to `β` implies `α ↔ β`
(Proposition 4.7). -/
theorem IsMaximal.bi_of_isInducing (hN : N.IsMaximal) {α β : V} (ν : N.Walk α β)
    (hν : ν.IsInducing) (hbi : ν.AllBi) : N.bi α β :=
  hN.hasEdge_of_indepModel_eq (e := .inr (α, β)) (indepModel_addBi_of_isInducing ν hν hbi)

/-- In a maximal DMG, a directed inducing path from `α` to `β` implies `α → β`
(Proposition 4.8). -/
theorem IsMaximal.dir_of_isDirectedInducing (hN : N.IsMaximal) {α β : V} (ν : N.Walk α β)
    (hν : ν.IsDirectedInducing) : N.dir α β :=
  hN.hasEdge_of_indepModel_eq (e := .inl (α, β)) (indepModel_addDir_of_isDirectedInducing ν hν)

/-- In a maximal DMG, if `y → α`, `α ↔ β` and `α → β` are edges, then so is `y → β`. -/
theorem IsMaximal.dir_of_dir_of_bi_of_dir (hN : N.IsMaximal) {y α β : V} (h₁ : N.dir y α)
    (h₂ : N.bi α β) (h₃ : N.dir α β) : N.dir y β := by
  by_cases hαβ : α = β
  · exact hαβ ▸ h₁
  · by_cases hyα : y = α
    · exact hyα ▸ h₃
    · exact hN.dir_of_isDirectedInducing _ (Walk.isDirectedInducing_two h₁ h₂ h₃ hyα hαβ)

/-- In a maximal DMG, if `y ↔ α`, `α ↔ β` and `α → β` are edges, then so is `y ↔ β`. -/
theorem IsMaximal.bi_of_bi_of_bi_of_dir (hN : N.IsMaximal) {y α β : V} (h₁ : N.bi y α)
    (h₂ : N.bi α β) (h₃ : N.dir α β) : N.bi y β := by
  by_cases hαβ : α = β
  · exact hαβ ▸ h₁
  · by_cases hyα : y = α
    · exact hyα ▸ h₂
    · exact hN.bi_of_isInducing _
        (Walk.isInducing_two (.bi h₁) (by simp) (.bi h₂) (Step.isBi_bi h₂) hyα hαβ
          (An_of_dir h₃ (N.subset_An _ (Or.inr rfl))))
        (Walk.allBi_two h₁ h₂)

/-! ### Lemma F.2

The proof of the source substitutes edges on a `μ`-connecting walk `ω` in `N`. All
substitutions rest on the observation that if `γ ∗→ α`, `α ↔ β` and `α → β` are edges of a
maximal DMG then so is `γ ∗→ β` (`IsMaximal.dir_of_dir_of_bi_of_dir` and
`IsMaximal.bi_of_bi_of_bi_of_dir`). Below, this observation enters as the hypotheses `hcd`
and `hcb`. -/

/-- The observation of the source for an edge of a walk: an edge `x ∗→ α` can be substituted
by an edge `x ∗→ β` with the same mark at `x`. -/
private theorem exists_step_to_child {α β x : V} (hcd : ∀ y : V, G.dir y α → G.dir y β)
    (hcb : ∀ y : V, G.bi y α → G.bi y β) (t : G.Step x α) (ht : t.HeadAtTarget) :
    ∃ t' : G.Step x β, t'.HeadAtTarget ∧ (t'.HeadAtSource ↔ t.HeadAtSource) := by
  cases t with
  | fwd h => exact ⟨.fwd (hcd x h), by simp, by simp⟩
  | bwd h => simp at ht
  | bi h => exact ⟨.bi (hcb x h), by simp, by simp⟩

/-- The observation of the source for an edge of a walk: an edge `α ←∗ y` can be substituted
by an edge `β ←∗ y` with the same mark at `y`. -/
private theorem exists_step_from_child {α β y : V} (hcd : ∀ y : V, G.dir y α → G.dir y β)
    (hcb : ∀ y : V, G.bi y α → G.bi y β) (t : G.Step α y) (ht : t.HeadAtSource) :
    ∃ t' : G.Step β y, t'.HeadAtSource ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => simp at ht
  | bwd h => exact ⟨.bwd (hcd y h), by simp, by simp⟩
  | bi h => exact ⟨.bi (G.bi_symm (hcb y (G.bi_symm h))), by simp, by simp⟩

/-- If every parent of `α` different from `α` is a parent of `β`, then every ancestor of `α`
different from `α` is an ancestor of `β`. -/
private theorem reflTransGen_to_child {α β x : V}
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β) (h : Relation.ReflTransGen G.dir x α) :
    x ≠ α → Relation.ReflTransGen G.dir x β := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hx => absurd rfl hx
  | @head x x₁ hxx₁ _ ih =>
    intro hx
    by_cases hx₁ : x₁ = α
    · exact .single (hcd x hx (hx₁ ▸ hxx₁))
    · exact .head hxx₁ (ih hx₁)

/-- Every vertex that is a parent of `α` in `N` is also a parent of `β`, thus
`An_N(δ) \ {α} = An_{N - e₁}(δ) \ {α}` for all `δ`, where `e₁` is the edge `α → β`. -/
private theorem reflTransGen_delDir_of_ne {α β x c : V} (hcd : ∀ y : V, N.dir y α → N.dir y β)
    (h : Relation.ReflTransGen N.dir x c) (hx : x ≠ α) :
    Relation.ReflTransGen (N.delDir α β).dir x c := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    by_cases he : b = α ∧ c = β
    · rw [he.1] at ih
      rw [he.2]
      exact reflTransGen_to_child
        (fun y hy h => delDir_dir_iff.2 ⟨hcd y (delDir_dir_iff.1 h).1, fun hh => hy hh.1⟩) ih hx
    · exact ih.tail (delDir_dir_iff.2 ⟨hbc, he⟩)

/-- An ancestor of `C` in `N` different from `α` is an ancestor of `C` in `N - e₁`. -/
private theorem mem_An_delDir_of_ne {α β x : V} {C : Set V}
    (hcd : ∀ y : V, N.dir y α → N.dir y β) (hx : x ∈ N.An C) (hxα : x ≠ α) :
    x ∈ (N.delDir α β).An C := by
  obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
  exact mem_An.2 ⟨c, hc, reflTransGen_delDir_of_ne hcd hxc hxα⟩

/-- A directed path in `N` is a directed path in `N - e₁`, or its part after the last
occurrence of `e₁ : α → β` is a directed path from `β` in `N - e₁`. -/
private theorem reflTransGen_delDir_or {α β x c : V} (h : Relation.ReflTransGen N.dir x c) :
    Relation.ReflTransGen (N.delDir α β).dir x c ∨
      Relation.ReflTransGen (N.delDir α β).dir β c := by
  induction h with
  | refl => exact .inl .refl
  | @tail b c _ hbc ih =>
    by_cases he : b = α ∧ c = β
    · rw [he.2]
      exact .inr .refl
    · rcases ih with ih | ih
      · exact .inl (ih.tail (delDir_dir_iff.2 ⟨hbc, he⟩))
      · exact .inr (ih.tail (delDir_dir_iff.2 ⟨hbc, he⟩))

/-- An ancestor of `C` in `N` that is not an ancestor of `C` in `N - e₁` is an ancestor of
`β`, and `β` is an ancestor of `C` in `N - e₁`. -/
private theorem mem_An_delDir_or {α β x : V} {C : Set V} (hx : x ∈ N.An C) :
    x ∈ (N.delDir α β).An C ∨ β ∈ (N.delDir α β).An C := by
  obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
  rcases reflTransGen_delDir_or (α := α) (β := β) hxc with h | h
  · exact .inl (mem_An.2 ⟨c, hc, h⟩)
  · exact .inr (mem_An.2 ⟨c, hc, h⟩)

/-- The first step in the proof of Lemma F.2. Let `ω` be a `μ`-connecting walk in `N` given
`C`. Any collider different from `α` on `ω` is in `An_{N - e₁}(C)`. If `α ∉ An_{N - e₁}(C)`
is a collider, then the subwalk `γ₁ ∗→ α ←∗ γ₂` is substituted by `γ₁ ∗→ β ←∗ γ₂`. The result
is a walk in `N` on which every collider is in `An_{N - e₁}(C)` and no noncollider is in `C`.

The statement is for a final segment `w` of `ω`, where `h` records whether the edge entering
the first node `x` of `w` has a head at `x`: either all substitutions take place within `w`,
or `x = α` is a collider that is not in `An_{N - e₁}(C)`, in which case a walk from `β` is
returned and the edge entering `x` remains to be substituted. -/
private theorem exists_openFrom_An_delDir {α β δ : V} {C : Set V}
    (hcd : ∀ y : V, N.dir y α → N.dir y β) (hcb : ∀ y : V, N.bi y α → N.bi y β) :
    ∀ {x : V} (w : N.Walk x δ) (h : Prop), w.OpenFrom (N.An C) C h →
      (∃ w' : N.Walk x δ, w'.OpenFrom ((N.delDir α β).An C) C h) ∨
        (x = α ∧ h ∧ ∃ w'' : N.Walk β δ, w''.OpenFrom ((N.delDir α β).An C) C True) := by
  intro x w
  induction w with
  | nil _ =>
    exact fun h hw => .inl ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hw)⟩
  | @cons x y δ t w ih =>
    intro h hw
    rw [Walk.openFrom_cons] at hw
    obtain ⟨c1, c2, hw₁⟩ := hw
    -- the node `x` followed by an edge `t'` with the same mark at `x` as `t`
    have fin : ∀ {z : V} (t' : N.Step x z) (w' : N.Walk z δ),
        (t'.HeadAtSource ↔ t.HeadAtSource) →
        w'.OpenFrom ((N.delDir α β).An C) C t'.HeadAtTarget →
        (∃ w' : N.Walk x δ, w'.OpenFrom ((N.delDir α β).An C) C h) ∨
          (x = α ∧ h ∧ ∃ w'' : N.Walk β δ, w''.OpenFrom ((N.delDir α β).An C) C True) := by
      intro z t' w' hs hw'
      by_cases hcol : h ∧ t'.HeadAtSource
      · by_cases hxD : x ∈ (N.delDir α β).An C
        · exact .inl ⟨.cons t' w', (Walk.openFrom_cons _ _).2
            ⟨fun _ => hxD, fun hn => absurd hcol hn, hw'⟩⟩
        · have hxN : x ∈ N.An C := c1 ⟨hcol.1, hs.1 hcol.2⟩
          have hxα : x = α := by
            by_contra hne
            exact hxD (mem_An_delDir_of_ne hcd hxN hne)
          have hβ := (mem_An_delDir_or (α := α) (β := β) hxN).resolve_left hxD
          subst hxα
          obtain ⟨t'', h1, h2⟩ := exists_step_from_child hcd hcb t' hcol.2
          exact .inr ⟨rfl, hcol.1, .cons t'' w', (Walk.openFrom_cons _ _).2
            ⟨fun _ => hβ, fun hn => absurd ⟨trivial, h1⟩ hn, by rw [propext h2]; exact hw'⟩⟩
      · exact .inl ⟨.cons t' w', (Walk.openFrom_cons _ _).2
          ⟨fun hh => absurd hh hcol, fun _ => c2 fun hh => hcol ⟨hh.1, hs.2 hh.2⟩, hw'⟩⟩
    rcases ih _ hw₁ with ⟨w', hw'⟩ | ⟨hy, ht, w'', hw''⟩
    · exact fin t w' Iff.rfl hw'
    · subst hy
      obtain ⟨t', h1, h2⟩ := exists_step_to_child hcd hcb t ht
      exact fin t' w'' h2 (by rw [eq_true h1]; exact hw'')

/-- A step of `N` is a step of `N - e₁` with the same marks, unless it traverses the edge
`e₁ : α → β`. -/
private theorem exists_step_delDir {α β x y : V} (t : N.Step x y) :
    (∃ t' : (N.delDir α β).Step x y, (t'.HeadAtSource ↔ t.HeadAtSource) ∧
        (t'.HeadAtTarget ↔ t.HeadAtTarget)) ∨
      (x = α ∧ y = β ∧ ¬ t.HeadAtSource) ∨ (x = β ∧ y = α ∧ ¬ t.HeadAtTarget) := by
  cases t with
  | fwd h =>
    by_cases he : x = α ∧ y = β
    · exact .inr (.inl ⟨he.1, he.2, by simp⟩)
    · exact .inl ⟨.fwd (delDir_dir_iff.2 ⟨h, he⟩), by simp, by simp⟩
  | bwd h =>
    by_cases he : y = α ∧ x = β
    · exact .inr (.inr ⟨he.2, he.1, by simp⟩)
    · exact .inl ⟨.bwd (delDir_dir_iff.2 ⟨h, he⟩), by simp, by simp⟩
  | bi h => exact .inl ⟨.bi (delDir_bi_iff.2 h), by simp, by simp⟩

/-- An edge `x ∗→ α` of `N` can be substituted by an edge `x ∗→ β` of `N - e₁` with the same
mark at `x`, unless it is a directed loop at `α`. -/
private theorem exists_step_to_child_delDir {α β x : V}
    (hcd : ∀ y : V, N.dir y α → N.dir y β) (hcb : ∀ y : V, N.bi y α → N.bi y β)
    (t : N.Step x α) (ht : t.HeadAtTarget) :
    (∃ t' : (N.delDir α β).Step x β, t'.HeadAtTarget ∧ (t'.HeadAtSource ↔ t.HeadAtSource)) ∨
      (x = α ∧ ¬ t.HeadAtSource) := by
  cases t with
  | fwd h =>
    by_cases hx : x = α
    · exact .inr ⟨hx, by simp⟩
    · exact .inl ⟨.fwd (delDir_dir_iff.2 ⟨hcd x h, fun hh => hx hh.1⟩), by simp, by simp⟩
  | bwd h => simp at ht
  | bi h => exact .inl ⟨.bi (delDir_bi_iff.2 (hcb x h)), by simp, by simp⟩

/-- The case `β ← α ⋯` in the proof of Lemma F.2, where the walk `w` from `α` is a walk in
`N - e₁` and `α` is a noncollider. If `w` starts with `α ←∗ γ` then `β ← α ←∗ γ` is
substituted by `β ←∗ γ` when `γ ≠ α`, and when `γ = α` the loop is removed, and `e₁` is
substituted by `e₃ : α ↔ β` if `γ` was the final node. If `w` starts with `α → γ` then `e₁` is
substituted by `e₃`. In all cases the result is a walk from `β` in `N - e₁` that starts with
an edge with a head at `β`. -/
private theorem exists_walk_from_child {α β δ : V} {D C : Set V} (hbi : G.bi α β)
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, G.bi y α → G.bi y β) (n : ℕ) :
    ∀ w : G.Walk α δ, w.length ≤ n → w.OpenFrom D C False →
      ∃ (y : V) (t' : G.Step β y) (w' : G.Walk y δ), t'.HeadAtSource ∧
        w'.OpenFrom D C t'.HeadAtTarget := by
  induction n with
  | zero =>
    intro w hlen hw
    cases w with
    | nil => exact (Walk.openFrom_nil.1 hw).elim
    | cons t w => simp at hlen
  | succ n ih =>
    intro w hlen hw
    cases w with
    | nil => exact (Walk.openFrom_nil.1 hw).elim
    | @cons _ y _ t w =>
      rw [Walk.openFrom_cons] at hw
      have hαC : α ∉ C := hw.2.1 fun hh => hh.1
      have hlen' : w.length ≤ n := by
        simp only [Walk.length_cons] at hlen
        omega
      by_cases ht : t.HeadAtSource
      · by_cases hy : y = α
        · obtain rfl : α = y := hy.symm
          by_cases htt : t.HeadAtTarget
          · -- a bidirected loop at `α`
            cases w with
            | nil => exact ⟨_, .bi (G.bi_symm hbi), .nil _, by simp, by simp⟩
            | cons s w₂ =>
              refine ih (.cons s w₂) hlen' ?_
              have h2 := hw.2.2
              rw [Walk.openFrom_cons] at h2 ⊢
              exact ⟨fun hh => hh.1.elim, fun _ => hαC, h2.2.2⟩
          · -- a directed loop at `α`
            exact ih w hlen' (by simpa [htt] using hw.2.2)
        · cases t with
          | fwd h => simp at ht
          | bwd h =>
            exact ⟨y, .bwd (hcd y hy h), w, by simp, by simpa using hw.2.2⟩
          | bi h =>
            exact ⟨y, .bi (G.bi_symm (hcb y (G.bi_symm h))), w, by simp, by simpa using hw.2.2⟩
      · refine ⟨_, .bi (G.bi_symm hbi), .cons t w, by simp, ?_⟩
        rw [Step.headAtTarget_bi, Walk.openFrom_cons]
        exact ⟨fun hh => absurd hh.2 ht, fun _ => hαC, hw.2.2⟩

/-- The second step in the proof of Lemma F.2: the occurrences of `e₁ : α → β` are removed
from a walk in `N` on which every collider is in `D` and no noncollider is in `C`.

The statement is for a final segment `w` of the walk, where `h` records whether the edge
entering the first node `x` of `w` has a head at `x`. Either a walk in `N - e₁` between the
same nodes is returned, or `x = α`, `α ∉ C` and, after removal of directed loops at `α`, `w`
starts with `e₁`, in which case a walk `w''` from `β` is returned. In the latter case the
edge entering `x` determines what happens:

* if `α` is the first node of the entire walk, `e₁` is substituted by `e₃ : α ↔ β`;
* the subwalk `γ ∗→ α → β` is substituted by `γ ∗→ β` if `γ ≠ α`, and if `γ = α` the loop is
  removed;
* in the subwalk `γ ← α → β`, `e₁` is substituted by `e₃` if `γ ≠ β`, and `β ← α → β` is
  substituted by `β ↔ β`.

For the subwalks `β ← α ←∗ γ` and `β ← α → γ`, see `exists_walk_from_child`. -/
private theorem exists_openFrom_delDir {α β δ : V} {D C : Set V} (he₃ : N.bi α β)
    (hcd : ∀ y : V, N.dir y α → N.dir y β) (hcb : ∀ y : V, N.bi y α → N.bi y β) :
    ∀ {x : V} (w : N.Walk x δ) (h : Prop), w.OpenFrom D C h →
      (∃ w' : (N.delDir α β).Walk x δ, w'.OpenFrom D C h) ∨
        (x = α ∧ α ∉ C ∧ ∃ w'' : (N.delDir α β).Walk β δ, w''.OpenFrom D C True) := by
  intro x w
  induction w with
  | nil _ =>
    exact fun h hw => .inl ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hw)⟩
  | @cons x y δ t w ih =>
    intro h hw
    rw [Walk.openFrom_cons] at hw
    obtain ⟨c1, c2, hw₁⟩ := hw
    rcases ih _ hw₁ with ⟨w', hw'⟩ | ⟨hy, hαC, w'', hw''⟩
    · rcases exists_step_delDir (α := α) (β := β) t with
        ⟨t', hs, htg⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, htg⟩
      · -- `t` is not `e₁`
        exact .inl ⟨.cons t' w', (Walk.openFrom_cons _ _).2
          ⟨fun hh => c1 ⟨hh.1, hs.1 hh.2⟩, fun hn => c2 fun hh => hn ⟨hh.1, hs.2 hh.2⟩,
            by rw [propext htg]; exact hw'⟩⟩
      · -- `t` is `e₁` traversed from `α` to `β`
        rw [eq_true (t.headAtTarget_of_not_headAtSource hs)] at hw'
        subst hy
        exact .inr ⟨hx, hx ▸ c2 fun hh => hs hh.2, w', hw'⟩
      · -- `t` is `e₁` traversed from `β` to `α`
        rw [eq_false htg] at hw'
        have hts : t.HeadAtSource := by
          cases t with
          | fwd _ => simp at htg
          | bwd _ => simp
          | bi _ => simp
        subst hx hy
        obtain ⟨z, s', v', h1, h2⟩ := exists_walk_from_child (G := N.delDir _ _)
          (delDir_bi_iff.2 he₃)
          (fun y hy h => delDir_dir_iff.2 ⟨hcd y (delDir_dir_iff.1 h).1, fun hh => hy hh.1⟩)
          (fun y h => delDir_bi_iff.2 (hcb y (delDir_bi_iff.1 h))) _ w' le_rfl hw'
        exact .inl ⟨.cons s' v', (Walk.openFrom_cons _ _).2
          ⟨fun hh => c1 ⟨hh.1, hts⟩, fun hn => c2 fun hh => hn ⟨hh.1, h1⟩, h2⟩⟩
    · subst hy
      by_cases ht : t.HeadAtTarget
      · -- the subwalk `x ∗→ α → β`
        rcases exists_step_to_child_delDir hcd hcb t ht with ⟨t', h1, h2⟩ | ⟨hx, -⟩
        · exact .inl ⟨.cons t' w'', (Walk.openFrom_cons _ _).2
            ⟨fun hh => c1 ⟨hh.1, h2.1 hh.2⟩, fun hn => c2 fun hh => hn ⟨hh.1, h2.2 hh.2⟩,
              by rw [eq_true h1]; exact hw''⟩⟩
        · exact .inr ⟨hx, hαC, w'', hw''⟩
      · -- the subwalk `x ← α → β`
        have hd := t.dir_of_not_headAtTarget ht
        have hts : t.HeadAtSource := by
          cases t with
          | fwd _ => simp at ht
          | bwd _ => simp
          | bi _ => simp
        by_cases hxβ : x = β
        · subst hxβ
          exact .inl ⟨.cons (.bi (delDir_bi_iff.2 (hcb _ (N.bi_symm he₃)))) w'',
            (Walk.openFrom_cons _ _).2 ⟨fun hh => c1 ⟨hh.1, hts⟩,
              fun hn => c2 fun hh => hn ⟨hh.1, by simp⟩,
              by rw [Step.headAtTarget_bi]; exact hw''⟩⟩
        · refine .inl ⟨.cons (.bwd (delDir_dir_iff.2 ⟨hd, fun hh => hxβ hh.2⟩))
            (.cons (.bi (delDir_bi_iff.2 he₃)) w''), ?_⟩
          rw [Walk.openFrom_cons, Walk.openFrom_cons, Step.headAtSource_bwd,
            Step.headAtTarget_bwd, Step.headAtSource_bi, Step.headAtTarget_bi]
          exact ⟨fun hh => c1 ⟨hh.1, hts⟩, fun hn => c2 fun hh => hn ⟨hh.1, trivial⟩,
            fun hh => hh.1.elim, fun _ => hαC, hw''⟩

/-- **Lemma F.2**, first claim. In a maximal DMG `N` containing `e₁ : α → β` and
`e₃ : α ↔ β`, removing `e₁` gives a Markov equivalent graph.

The proof follows the source: on a `μ`-connecting walk in `N` given `C`, colliders `α` that
are not in `An_{N - e₁}(C)` are substituted by `β` (`exists_openFrom_An_delDir`), and then the
occurrences of `e₁` are removed (`exists_openFrom_delDir`). -/
theorem IsMaximal.markovEquiv_delDir (hN : N.IsMaximal) {α β : V} (h₁ : N.dir α β)
    (h₃ : N.bi α β) : (N.delDir α β).MarkovEquiv N := by
  have hcd : ∀ y : V, N.dir y α → N.dir y β := fun y h => hN.dir_of_dir_of_bi_of_dir h h₃ h₁
  have hcb : ∀ y : V, N.bi y α → N.bi y β := fun y h => hN.bi_of_bi_of_bi_of_dir h h₃ h₁
  rw [markovEquiv_iff]
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb ω hω
    rw [Walk.muConnecting_iff_openFrom] at hω
    rcases exists_openFrom_An_delDir hcd hcb ω False hω with ⟨ω₁, hω₁⟩ | ⟨-, hf, -⟩
    · rcases exists_openFrom_delDir h₃ hcd hcb ω₁ False hω₁ with
        ⟨ω₂, hω₂⟩ | ⟨ha', hαC, ω₂, hω₂⟩
      · exact hs a ha b hb ω₂ (Walk.muConnecting_iff_openFrom.2 hω₂)
      · -- `e₁` is the first edge and `α` the first node: substitute `e₁` by `e₃`
        subst ha'
        exact hs _ ha b hb (.cons (.bi (delDir_bi_iff.2 h₃)) ω₂)
          ((Walk.muConnecting_cons _ _).2 ⟨hαC, by rw [Step.headAtTarget_bi]; exact hω₂⟩)
    · exact hf
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := N)
      (fun a b h => (delDir_dir_iff.1 h).1) (fun a b h => delDir_bi_iff.1 h) w hw
    exact hs a ha b hb w' hw'

/-- Removing a bidirected edge does not change ancestry. -/
private theorem An_delBi (α β : V) (C : Set V) : (N.delBi α β).An C = N.An C := by
  have himp : ∀ {r p : V → V → Prop}, (∀ a b : V, r a b → p a b) → ∀ {x c : V},
      Relation.ReflTransGen r x c → Relation.ReflTransGen p x c := by
    intro r p h x c hxc
    induction hxc with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (h _ _ hbc)
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, himp (fun a b h => delBi_dir_iff.1 h) hxc⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
    exact mem_An.2 ⟨c, hc, himp (fun a b h => delBi_dir_iff.2 h) hxc⟩

/-- A step of `N` is a step of `N - e₃` with the same marks, unless it traverses the edge
`e₃ : α ↔ β`. -/
private theorem exists_step_delBi {α β x y : V} (t : N.Step x y) :
    (∃ t' : (N.delBi α β).Step x y, (t'.HeadAtSource ↔ t.HeadAtSource) ∧
        (t'.HeadAtTarget ↔ t.HeadAtTarget)) ∨
      (((x = α ∧ y = β) ∨ (x = β ∧ y = α)) ∧ t.HeadAtTarget) := by
  cases t with
  | fwd h => exact .inl ⟨.fwd (delBi_dir_iff.2 h), by simp, by simp⟩
  | bwd h => exact .inl ⟨.bwd (delBi_dir_iff.2 h), by simp, by simp⟩
  | bi h =>
    by_cases he : (x = α ∧ y = β) ∨ (x = β ∧ y = α)
    · exact .inr ⟨he, by simp⟩
    · exact .inl ⟨.bi (delBi_bi_iff.2 ⟨h, fun hh => he (.inl hh), fun hh => he (.inr hh)⟩),
        by simp, by simp⟩

/-- An edge `x ∗→ a` of `N`, where `a` is one of the nodes `α` and `β` and `b` is the other,
can be substituted by an edge `x ∗→ b` of `N - e₃` with the same mark at `x`, unless it is a
bidirected loop at `a`. -/
private theorem exists_step_to_other_delBi {α β a b x : V}
    (hE : (a = α ∧ b = β) ∨ (a = β ∧ b = α)) (hcd : ∀ y : V, N.dir y a → N.dir y b)
    (hcb : ∀ y : V, N.bi y a → N.bi y b) (t : N.Step x a) (ht : t.HeadAtTarget) :
    (∃ t' : (N.delBi α β).Step x b, t'.HeadAtTarget ∧ (t'.HeadAtSource ↔ t.HeadAtSource)) ∨
      x = a := by
  cases t with
  | fwd h => exact .inl ⟨.fwd (delBi_dir_iff.2 (hcd x h)), by simp, by simp⟩
  | bwd h => simp at ht
  | bi h =>
    by_cases hx : x = a
    · exact .inr hx
    · refine .inl ⟨.bi (delBi_bi_iff.2 ⟨hcb x h, ?_, ?_⟩), by simp, by simp⟩
      · rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact fun hh => hx (hh.1.trans ha.symm)
        · exact fun hh => hx (hh.1.trans (hb.symm.trans (hh.2.trans ha.symm)))
      · rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact fun hh => hx (hh.1.trans (hb.symm.trans (hh.2.trans ha.symm)))
        · exact fun hh => hx (hh.1.trans ha.symm)

/-- The removal of the occurrences of `e₃ : α ↔ β` from a walk in `N` on which every collider
is in `D` and no noncollider is in `C`, when `α → β` and `β → α` are edges of `N`. This is the
analogue for the second claim of Lemma F.2 of `exists_openFrom_delDir`; below `a` is one of
the nodes `α` and `β` and `b` is the other.

The statement is for a final segment `w` of the walk, where `h` records whether the edge
entering the first node `x` of `w` has a head at `x`. Either a walk in `N - e₃` between the
same nodes is returned, or the edge entering `x = a` has a head at `a` and, after removal of
bidirected loops at `a`, `w` starts with `a ↔ b`, in which case a walk `w''` from `b` is
returned: the subwalk `γ ∗→ a ↔ b` is then substituted by `γ ∗→ b`. If the edge entering `a`
has a tail at `a`, or `a` is the first node of the entire walk, `a ↔ b` is substituted by
`a → b`. -/
private theorem exists_openFrom_delBi {α β δ : V} {D C : Set V}
    (hobs : ∀ a b : V, (a = α ∧ b = β) ∨ (a = β ∧ b = α) →
      N.dir a b ∧ (∀ y : V, N.dir y a → N.dir y b) ∧ (∀ y : V, N.bi y a → N.bi y b)) :
    ∀ {x : V} (w : N.Walk x δ) (h : Prop), w.OpenFrom D C h →
      (∃ w' : (N.delBi α β).Walk x δ, w'.OpenFrom D C h) ∨
        (h ∧ ∃ b : V, ((x = α ∧ b = β) ∨ (x = β ∧ b = α)) ∧
          ∃ w'' : (N.delBi α β).Walk b δ, w''.OpenFrom D C True) := by
  intro x w
  induction w with
  | nil _ =>
    exact fun h hw => .inl ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hw)⟩
  | @cons x y δ t w ih =>
    intro h hw
    rw [Walk.openFrom_cons] at hw
    obtain ⟨c1, c2, hw₁⟩ := hw
    -- the node `x` followed by `x ↔ b` and a walk `w''` in `N - e₃`
    have fin : ∀ (b : V), ((x = α ∧ b = β) ∨ (x = β ∧ b = α)) → (¬ h → x ∉ C) →
        ∀ w'' : (N.delBi α β).Walk b δ, w''.OpenFrom D C True →
        (∃ w' : (N.delBi α β).Walk x δ, w'.OpenFrom D C h) ∨
          (h ∧ ∃ b : V, ((x = α ∧ b = β) ∨ (x = β ∧ b = α)) ∧
            ∃ w'' : (N.delBi α β).Walk b δ, w''.OpenFrom D C True) := by
      intro b hE hxC w'' hw''
      by_cases hh : h
      · exact .inr ⟨hh, b, hE, w'', hw''⟩
      · exact .inl ⟨.cons (.fwd (delBi_dir_iff.2 (hobs x b hE).1)) w'',
          (Walk.openFrom_cons _ _).2 ⟨fun h' => absurd h'.1 hh, fun _ => hxC hh,
            by rw [Step.headAtTarget_fwd]; exact hw''⟩⟩
    rcases ih _ hw₁ with ⟨w', hw'⟩ | ⟨ht, b, hE, w'', hw''⟩
    · rcases exists_step_delBi (α := α) (β := β) t with ⟨t', hs, htg⟩ | ⟨hE, htg⟩
      · exact .inl ⟨.cons t' w', (Walk.openFrom_cons _ _).2
          ⟨fun hh => c1 ⟨hh.1, hs.1 hh.2⟩, fun hn => c2 fun hh => hn ⟨hh.1, hs.2 hh.2⟩,
            by rw [propext htg]; exact hw'⟩⟩
      · rw [eq_true htg] at hw'
        exact fin y hE (fun hh => c2 fun h' => hh h'.1) w' hw'
    · obtain ⟨-, hcd, hcb⟩ := hobs y b hE
      rcases exists_step_to_other_delBi hE hcd hcb t ht with ⟨t', h1, h2⟩ | hxy
      · exact .inl ⟨.cons t' w'', (Walk.openFrom_cons _ _).2
          ⟨fun hh => c1 ⟨hh.1, h2.1 hh.2⟩, fun hn => c2 fun hh => hn ⟨hh.1, h2.2 hh.2⟩,
            by rw [eq_true h1]; exact hw''⟩⟩
      · subst hxy
        exact fin b hE (fun hh => c2 fun h' => hh h'.1) w'' hw''

/-- **Lemma F.2**, second claim. In a maximal DMG `N` containing `e₁ : α → β`, `e₂ : β → α`
and `e₃ : α ↔ β`, removing `e₃` gives a Markov equivalent graph.

The source states that the proof is similar to that of the first claim. Here ancestry is not
changed by the removal of `e₃`, and the occurrences of `e₃` are removed from a `μ`-connecting
walk in `N` by `exists_openFrom_delBi`. -/
theorem IsMaximal.markovEquiv_delBi (hN : N.IsMaximal) {α β : V} (h₁ : N.dir α β)
    (h₂ : N.dir β α) (h₃ : N.bi α β) : (N.delBi α β).MarkovEquiv N := by
  have hobs : ∀ a b : V, (a = α ∧ b = β) ∨ (a = β ∧ b = α) →
      N.dir a b ∧ (∀ y : V, N.dir y a → N.dir y b) ∧ (∀ y : V, N.bi y a → N.bi y b) := by
    intro a b hE
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact ⟨h₁, fun y h => hN.dir_of_dir_of_bi_of_dir h h₃ h₁,
        fun y h => hN.bi_of_bi_of_bi_of_dir h h₃ h₁⟩
    · rw [ha, hb]
      exact ⟨h₂, fun y h => hN.dir_of_dir_of_bi_of_dir h (N.bi_symm h₃) h₂,
        fun y h => hN.bi_of_bi_of_bi_of_dir h (N.bi_symm h₃) h₂⟩
  rw [markovEquiv_iff]
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb ω hω
    rw [Walk.muConnecting_iff_openFrom] at hω
    rcases exists_openFrom_delBi hobs ω False hω with ⟨ω', hω'⟩ | ⟨hf, -⟩
    · refine hs a ha b hb ω' (Walk.muConnecting_iff_openFrom.2 ?_)
      rw [An_delBi]
      exact hω'
    · exact hf
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := N)
      (fun a b h => delBi_dir_iff.1 h) (fun a b h => (delBi_bi_iff.1 h).1) w hw
    exact hs a ha b hb w' hw'

/-! ### Lemma F.1 -/

private theorem reflTransGen_of_imp {r p : V → V → Prop} (h : ∀ a b : V, r a b → p a b)
    {x c : V} (hxc : Relation.ReflTransGen r x c) : Relation.ReflTransGen p x c := by
  induction hxc with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- A directed path in `N` is a directed path in `N - (α → β)`, or it reaches `α` without
using the edge `α → β`. -/
private theorem reflTransGen_delDir {α β x c : V} (h : Relation.ReflTransGen N.dir x c) :
    Relation.ReflTransGen (N.delDir α β).dir x c ∨
      Relation.ReflTransGen (N.delDir α β).dir x α := by
  induction h with
  | refl => exact .inl .refl
  | @tail b c _ hbc ih =>
    by_cases he : b = α ∧ c = β
    · rcases ih with ih | ih
      · exact .inr (he.1 ▸ ih)
      · exact .inr ih
    · rcases ih with ih | ih
      · exact .inl (ih.tail (delDir_dir_iff.2 ⟨hbc, he⟩))
      · exact .inr ih

/-- A step of `G + e`, `e : γ → β`, is a step of `G` with the same marks, unless it traverses
the edge `e`. -/
private theorem exists_step_of_addDir {γ β x y : V} (t : (G.addDir γ β).Step x y) :
    (∃ t' : G.Step x y, (t'.HeadAtSource ↔ t.HeadAtSource) ∧
        (t'.HeadAtTarget ↔ t.HeadAtTarget)) ∨
      (x = γ ∧ y = β ∧ ¬ t.HeadAtSource) ∨ (x = β ∧ y = γ ∧ ¬ t.HeadAtTarget) := by
  cases t with
  | fwd h =>
    rcases addDir_dir_iff.1 h with h | h
    · exact .inl ⟨.fwd h, by simp, by simp⟩
    · exact .inr (.inl ⟨h.1, h.2, by simp⟩)
  | bwd h =>
    rcases addDir_dir_iff.1 h with h | h
    · exact .inl ⟨.bwd h, by simp, by simp⟩
    · exact .inr (.inr ⟨h.2, h.1, by simp⟩)
  | bi h => exact .inl ⟨.bi (addDir_bi_iff.1 h), by simp, by simp⟩

/-- Substituting an edge `x → b`, traversed from `x` to `b`, by a directed path
`x → α₁ → ⋯ → α_k → a → b`: if none of `α₁, …, α_k, a` is in `C`, the directed path followed
by an open walk from `b` is a walk from `x` that starts with a directed edge out of `x` and is
open from there on. Otherwise `x` is an ancestor of `C`. -/
private theorem exists_dir_openFrom_or_mem_An {D C : Set V} {x a δ : V}
    (hp : Relation.ReflTransGen G.dir x a)
    (hQ : ∃ z : V, G.dir a z ∧ ∃ v : G.Walk z δ, v.OpenFrom D C True) :
    (∃ z : V, G.dir x z ∧ ∃ v : G.Walk z δ, v.OpenFrom D C True) ∨ x ∈ G.An C := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl hQ
  | @head x x₁ hxx₁ _ ih =>
    rcases ih with ⟨z, s, v, hv⟩ | h
    · by_cases hx₁ : x₁ ∈ C
      · exact .inr (An_of_dir hxx₁ (G.subset_An C hx₁))
      · exact .inl ⟨x₁, hxx₁, .cons (.fwd s) v, (Walk.openFrom_cons _ _).2
          ⟨fun hh => absurd hh.2 (by simp), fun _ => hx₁,
            by rw [Step.headAtTarget_fwd]; exact hv⟩⟩
    · exact .inr (An_of_dir hxx₁ h)

/-- Substituting an edge `x → b`, traversed from `b` to `x`, by a directed path
`x → α₁ → ⋯ → α_k → a → b`: if none of `α₁, …, α_k, a` is in `C`, the inverse of the directed
path from `x` to `a` followed by a walk from `x` that is open when entered with a tail at `x`
is a walk from `a` that is open when entered with a tail at `a`. Otherwise `x` is an ancestor
of `C`. -/
private theorem exists_openFrom_false_or_mem_An {D C : Set V} {x a δ : V}
    (hp : Relation.ReflTransGen G.dir x a) (hR : ∃ v : G.Walk x δ, v.OpenFrom D C False) :
    (∃ v : G.Walk a δ, v.OpenFrom D C False) ∨ x ∈ G.An C := by
  induction hp with
  | refl => exact .inl hR
  | @tail b c hxb hbc ih =>
    rcases ih with ⟨v, hv⟩ | h
    · by_cases hc : c ∈ C
      · exact .inr (mem_An.2 ⟨c, hc, hxb.tail hbc⟩)
      · exact .inl ⟨.cons (.bwd hbc) v, (Walk.openFrom_cons _ _).2
          ⟨fun hh => hh.1.elim, fun _ => hc, by rw [Step.headAtTarget_bwd]; exact hv⟩⟩
    · exact .inr h

/-- The Markov equivalence in the proof of Lemma F.1. If `γ ↔ β`, a directed path from `γ` to
`α` and `α → β` are in `G`, and `G⁺` is obtained from `G` by adding `e : γ → β`, then
`I(G⁺) = I(G)`.

As in the source, the edge `e` does not change the ancestry of the graph, and on a
`μ`-connecting walk in `G⁺` given `C` the edge `e` is substituted by the directed path
`γ → α₁ → ⋯ → α_k → α → β` if `α₁, …, α_k, α ∉ C`, and by `γ ↔ β` otherwise. -/
theorem indepModel_addDir_of_bi_of_reflTransGen {α β γ : V} (hbi : G.bi γ β)
    (hch : Relation.ReflTransGen G.dir γ α) (he : G.dir α β) :
    (G.addDir γ β).indepModel = G.indepModel := by
  have hAn : ∀ C : Set V, (G.addDir γ β).An C = G.An C :=
    An_addDir_of_reflTransGen (hch.tail he)
  have core : ∀ (C : Set V) {δ x : V} (w : (G.addDir γ β).Walk x δ) (h : Prop),
      w.OpenFrom (G.An C) C h → ∃ w' : G.Walk x δ, w'.OpenFrom (G.An C) C h := by
    intro C δ x w
    induction w with
    | nil _ => exact fun h hw => ⟨.nil _, Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hw)⟩
    | @cons x y δ t w ih =>
      intro h hw
      rw [Walk.openFrom_cons] at hw
      obtain ⟨c1, c2, hw₁⟩ := hw
      obtain ⟨w', hw'⟩ := ih _ hw₁
      rcases exists_step_of_addDir t with ⟨t', hs, htg⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, htg⟩
      · -- `t` is not `e`
        exact ⟨.cons t' w', (Walk.openFrom_cons _ _).2
          ⟨fun hh => c1 ⟨hh.1, hs.1 hh.2⟩, fun hn => c2 fun hh => hn ⟨hh.1, hs.2 hh.2⟩,
            by rw [propext htg]; exact hw'⟩⟩
      · -- `t` is `e` traversed from `γ` to `β`
        rw [eq_true (t.headAtTarget_of_not_headAtSource hs)] at hw'
        have hxC : x ∉ C := c2 fun hh => hs hh.2
        subst hx hy
        rcases exists_dir_openFrom_or_mem_An hch ⟨_, he, w', hw'⟩ with ⟨z, s, v, hv⟩ | hγ
        · exact ⟨.cons (.fwd s) v, (Walk.openFrom_cons _ _).2
            ⟨fun hh => absurd hh.2 (by simp), fun _ => hxC,
              by rw [Step.headAtTarget_fwd]; exact hv⟩⟩
        · exact ⟨.cons (.bi hbi) w', (Walk.openFrom_cons _ _).2
            ⟨fun _ => hγ, fun _ => hxC, by rw [Step.headAtTarget_bi]; exact hw'⟩⟩
      · -- `t` is `e` traversed from `β` to `γ`
        rw [eq_false htg] at hw'
        have hts : t.HeadAtSource := by
          cases t with
          | fwd _ => simp at htg
          | bwd _ => simp
          | bi _ => simp
        subst hx hy
        rcases exists_openFrom_false_or_mem_An hch ⟨w', hw'⟩ with ⟨v, hv⟩ | hγ
        · exact ⟨.cons (.bwd he) v, (Walk.openFrom_cons _ _).2
            ⟨fun hh => c1 ⟨hh.1, hts⟩, fun hn => c2 fun hh => hn ⟨hh.1, by simp⟩,
              by rw [Step.headAtTarget_bwd]; exact hv⟩⟩
        · cases w' with
          | nil => exact (Walk.openFrom_nil.1 hw').elim
          | cons s u =>
            rw [Walk.openFrom_cons] at hw'
            exact ⟨.cons (.bi (G.bi_symm hbi)) (.cons s u), (Walk.openFrom_cons _ _).2
              ⟨fun hh => c1 ⟨hh.1, hts⟩, fun hn => c2 fun hh => hn ⟨hh.1, by simp⟩, by
                rw [Step.headAtTarget_bi, Walk.openFrom_cons]
                exact ⟨fun _ => hγ, fun _ => hw'.2.1 fun hh => hh.1, hw'.2.2⟩⟩⟩
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := G.addDir γ β)
      (fun a b h => addDir_dir_iff.2 (.inl h)) (fun a b h => addDir_bi_iff.2 h) w hw
    exact hs a ha b hb w' hw'
  · intro hs a ha b hb ω hω
    rw [Walk.muConnecting_iff_openFrom, hAn] at hω
    obtain ⟨ω', hω'⟩ := core C ω False hω
    exact hs a ha b hb ω' (Walk.muConnecting_iff_openFrom.2 hω')

/-- In a maximal DMG, if `γ ↔ β`, a directed path from `γ` to `α` and `α → β` are present,
then so is `γ → β`. -/
theorem IsMaximal.dir_of_bi_of_reflTransGen_of_dir (hN : N.IsMaximal) {α β γ : V}
    (hbi : N.bi γ β) (hch : Relation.ReflTransGen N.dir γ α) (he : N.dir α β) : N.dir γ β :=
  hN.hasEdge_of_indepModel_eq (e := .inl (γ, β))
    (indepModel_addDir_of_bi_of_reflTransGen hbi hch he)

/-- In a maximal DMG, every node on a bidirected walk into `β` without repeated nodes, all of
whose nodes are ancestors of `β`, is a sibling of `β`. -/
private theorem IsMaximal.bi_of_mem_sources (hN : N.IsMaximal) {β : V} :
    ∀ {x : V} (r : N.Walk x β), r.AllBi → r.sources.Nodup → β ∉ r.sources →
      (∀ v ∈ r.sources, v ∈ N.An {β}) → ∀ v ∈ r.sources, N.bi v β
  | _, .nil _, _, _, _, _, v, hv => by simp at hv
  | x, .cons t r', hr, hnd, hβ, hAn, v, hv => by
    rw [Walk.allBi_cons] at hr
    rw [Walk.sources_cons, List.nodup_cons] at hnd
    rw [Walk.sources_cons, List.mem_cons, not_or] at hβ
    rw [Walk.sources_cons, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]
      exact hN.bi_of_isInducing _
        (Walk.isInducing_cons_of_allBi t hr.1.headAtTarget r' hr.2 hnd.1 hβ.2 hnd.2
          (fun u hu => N.An_mono (fun y hy => Or.inr hy) (hAn u (by simp [hu]))))
        ((Walk.allBi_cons t r').2 hr)
    · exact IsMaximal.bi_of_mem_sources hN r' hr.2 hnd.2 hβ.2
        (fun u hu => hAn u (by simp [hu])) v hv

/-- The core of Lemma F.1, for a unidirected inducing path given by its first edge `α → γ₁`
and its bidirected remainder `r`.

As in the source, every non-endpoint node `γ_i` is in `An_N(β)`, and so either
`γ_i ∈ An_{N - e}(β)` or `γ_i ∈ An_N(α)`. In the latter case there is a bidirected inducing
path from `γ_i` to `β`, so `γ_i ↔ β` is in `N`, and adding `γ_i → β` gives a Markov equivalent
graph (`indepModel_addDir_of_bi_of_reflTransGen`); by maximality `γ_i → β` is in `N`, and thus
`γ_i ∈ An_{N - e}(β)`. -/
private theorem IsMaximal.exists_isDirectedInducing_delDir_aux (hN : N.IsMaximal)
    {α β γ₁ : V} (he : N.dir α β) (hd : N.dir α γ₁) (r : N.Walk γ₁ β) (hr : r.AllBi)
    (hpos : 0 < r.length) (hα : α ∉ r.sources) (hβ : β ∉ r.sources) (hnd : r.sources.Nodup)
    (hAn : ∀ v ∈ r.sources, v ∈ N.An {α, β}) :
    ∃ ν' : (N.delDir α β).Walk α β, ν'.IsDirectedInducing := by
  have hch : ∀ v ∈ r.sources, Relation.ReflTransGen N.dir v β := fun v hv => by
    obtain ⟨c, hc, hvc⟩ := mem_An.1 (hAn v hv)
    rcases hc with hc | hc
    · exact ((hc : c = α) ▸ hvc).tail he
    · exact (hc : c = β) ▸ hvc
  have hbi := hN.bi_of_mem_sources r hr hnd hβ fun v hv => mem_An.2 ⟨β, rfl, hch v hv⟩
  have hγ₁ : γ₁ ∈ r.sources := by
    cases r with
    | nil => simp at hpos
    | cons t r' => simp
  have hγβ : γ₁ ≠ β := fun h => hβ (h ▸ hγ₁)
  obtain ⟨r', hr', hs', -⟩ := Walk.exists_map_allBi (G' := N.delDir α β)
    (fun a b h => delDir_bi_iff.2 h) r hr
  refine ⟨.cons (.fwd (delDir_dir_iff.2 ⟨hd, fun hh => hγβ hh.2⟩)) r',
    Walk.isDirectedInducing_cons_of_allBi _ r' hr' (by rw [hs']; exact hα)
      (by rw [hs']; exact hβ) (by rw [hs']; exact hnd) fun v hv => ?_⟩
  rw [hs'] at hv
  -- either `v ∈ An_{N - e}(β)` or `v ∈ An_N(α)`
  rcases reflTransGen_delDir (α := α) (β := β) (hch v hv) with h | h
  · exact mem_An.2 ⟨β, rfl, h⟩
  · have hvβ : N.dir v β := hN.dir_of_bi_of_reflTransGen_of_dir (hbi v hv)
      (reflTransGen_of_imp (fun a b h => (delDir_dir_iff.1 h).1) h) he
    exact mem_An.2 ⟨β, rfl, .single (delDir_dir_iff.2 ⟨hvβ, fun hh => hα (hh.1 ▸ hv)⟩)⟩

/-- **Lemma F.1.** Let `N` be a maximal DMG. If there is a directed edge `e` from `α` to `β`
and a unidirected inducing path from `α` to `β` of length at least two in `N`, then there is a
directed inducing path from `α` to `β` in `N - e`. -/
theorem IsMaximal.exists_isDirectedInducing_delDir (hN : N.IsMaximal) {α β : V}
    (he : N.dir α β) (ν : N.Walk α β) (hν : ν.IsInducing) (hnb : ¬ ν.AllBi)
    (hlen : 2 ≤ ν.length) : ∃ ν' : (N.delDir α β).Walk α β, ν'.IsDirectedInducing := by
  obtain ⟨γ₁, hd, r, rfl, hr, hα, hβ, hnd, hAn⟩ :=
    Walk.exists_of_isInducing_of_not_allBi ν hν hnb
  refine hN.exists_isDirectedInducing_delDir_aux he hd r hr ?_ hα hβ hnd hAn
  simp only [Walk.length_cons] at hlen
  omega

/-- **Proposition 5.11.** Let `N` be a maximal DMG with an edge `e : α → β`. Then `N - e` is
Markov equivalent to `N` if and only if `α ∈ u(β, I(N - e))`. -/
theorem IsMaximal.markovEquiv_delDir_iff (hN : N.IsMaximal) {α β : V} (he : N.dir α β) :
    (N.delDir α β).MarkovEquiv N ↔ α ∈ (N.delDir α β).indepModel.u β := by
  constructor
  · intro h
    rw [markovEquiv_iff.1 h]
    exact mem_u_of_isInducing _ (Walk.isInducing_single (.fwd he) (by simp))
  · intro hu
    have hex : ∃ ν : (N.delDir α β).Walk α β, ν.IsInducing := by
      by_contra hno
      refine IndepModel.mem_u.1 hu (IndepModel.separable_iff.2
        ⟨_, ?_, mem_indepModel.2 (muSep_D_of_not_isInducing hno)⟩)
      exact fun h => (mem_D.1 h).2 rfl
    obtain ⟨ν, hν⟩ := hex
    by_cases hbi : ν.AllBi
    · obtain ⟨ν', hν', hbi'⟩ := Walk.exists_isInducing_allBi_of_le (G' := N)
        (fun a b h => (delDir_dir_iff.1 h).1) (fun a b h => delDir_bi_iff.1 h) ν hν hbi
      exact hN.markovEquiv_delDir he (hN.bi_of_isInducing ν' hν' hbi')
    · obtain ⟨γ₁, hd, r, rfl, hr, hα, hβ, hnd, hAn⟩ :=
        Walk.exists_of_isInducing_of_not_allBi ν hν hbi
      have hpos : 0 < r.length := by
        cases r with
        | nil => exact absurd ⟨rfl, rfl⟩ (delDir_dir_iff.1 hd).2
        | cons t r' => simp
      obtain ⟨r', hr', hs', hl'⟩ := Walk.exists_map_allBi (G' := N)
        (fun a b h => delDir_bi_iff.1 h) r hr
      obtain ⟨ν', hν'⟩ := hN.exists_isDirectedInducing_delDir_aux he (delDir_dir_iff.1 hd).1
        r' hr' (by omega) (by rw [hs']; exact hα) (by rw [hs']; exact hβ)
        (by rw [hs']; exact hnd) (fun v hv => An_subset_of_le
          (fun a b h => (delDir_dir_iff.1 h).1) _ (hAn v (by rw [← hs']; exact hv)))
      rw [markovEquiv_iff, ← indepModel_addDir_of_isDirectedInducing ν' hν', addDir_delDir he]

/-- The main case of Proposition 5.12: unidirected inducing paths `α → φ₁ ↔ ⋯ ↔ β` and
`β → γ₁ ↔ ⋯ ↔ α` in `N - (α ↔ β)`, not both single edges, give a bidirected inducing path
from `α` to `β` in `N - (α ↔ β)`. The remainders `r₁` and `r₂` of the two paths are joined by
the edge `γ₁ ↔ φ₁`, which is in `N` by maximality, and the resulting walk is shortened. -/
private theorem IsMaximal.exists_isInducing_allBi_delBi (hN : N.IsMaximal) {α β φ₁ γ₁ : V}
    (he : N.bi α β) (hd₁ : N.dir α φ₁) (hd₂ : N.dir β γ₁)
    (r₁ : (N.delBi α β).Walk φ₁ β) (r₂ : (N.delBi α β).Walk γ₁ α)
    (hr₁ : r₁.AllBi) (hr₂ : r₂.AllBi)
    (hα₁ : α ∉ r₁.sources) (hβ₁ : β ∉ r₁.sources) (hα₂ : α ∉ r₂.sources)
    (hβ₂ : β ∉ r₂.sources)
    (hAn₁ : ∀ v ∈ r₁.sources, v ∈ (N.delBi α β).An {α, β})
    (hAn₂ : ∀ v ∈ r₂.sources, v ∈ (N.delBi α β).An {α, β})
    (h0 : ¬ (r₁.length = 0 ∧ r₂.length = 0)) :
    ∃ ν : (N.delBi α β).Walk α β, ν.IsInducing ∧ ν.AllBi := by
  have hle : ∀ a b : V, (N.delBi α β).dir a b → N.dir a b := fun a b h => delBi_dir_iff.1 h
  have hS₁ : ∀ v ∈ r₁.support, v ∈ (N.delBi α β).An {α, β} := fun v hv => by
    rw [Walk.support_eq_sources_append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hAn₁ v hv
    · obtain rfl : v = β := by simpa using hv
      exact DMG.subset_An _ _ (Or.inr rfl)
  have hS₂ : ∀ v ∈ r₂.support, v ∈ (N.delBi α β).An {α, β} := fun v hv => by
    rw [Walk.support_eq_sources_append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hAn₂ v hv
    · obtain rfl : v = α := by simpa using hv
      exact DMG.subset_An _ _ (Or.inl rfl)
  -- the link `γ₁ ↔ φ₁` in `N`
  obtain ⟨r₁N, hr₁N, hs₁N, -⟩ := Walk.exists_map_allBi (G' := N)
    (fun a b h => (delBi_bi_iff.1 h).1) r₁ hr₁
  obtain ⟨r₂N, hr₂N, hs₂N, -⟩ := Walk.exists_map_allBi (G' := N)
    (fun a b h => (delBi_bi_iff.1 h).1) r₂ hr₂
  obtain ⟨r₁R, hr₁R, hsR⟩ := Walk.exists_reverse_allBi r₁N hr₁N
  have hAnN : N.An {α, β} ⊆ N.An {γ₁, φ₁} := An_subset_An_of_subset_An (by
    rintro x (hx | hx)
    · exact (hx : x = α) ▸ An_of_dir hd₁ (N.subset_An _ (Or.inr rfl))
    · exact (hx : x = β) ▸ An_of_dir hd₂ (N.subset_An _ (Or.inl rfl)))
  have hlink : N.bi γ₁ φ₁ := by
    obtain ⟨ν, hν, hbi⟩ := Walk.exists_isInducing_allBi
      (r₂N.append (.cons (.bi he) r₁R)) (by
        simp only [Walk.length_append, Walk.length_cons]
        omega)
      ((Walk.allBi_append _ _).2 ⟨hr₂N, (Walk.allBi_cons _ _).2 ⟨Step.isBi_bi he, hr₁R⟩⟩)
      (fun v hv => hAnN (by
        rw [Walk.support_append, List.mem_append, Walk.support_cons, List.mem_cons] at hv
        rcases hv with hv | hv | hv
        · exact An_subset_of_le hle _ (hAn₂ v (by rw [← hs₂N]; exact hv))
        · exact hv ▸ N.subset_An _ (Or.inl rfl)
        · rw [hsR, Walk.support_eq_sources_append, hs₁N, ← Walk.support_eq_sources_append] at hv
          exact An_subset_of_le hle _ (hS₁ v hv)))
    exact hN.bi_of_isInducing ν hν hbi
  -- the link is not the removed edge
  have hγα : γ₁ = α → r₂.length = 0 := fun h => by
    by_contra hpos
    exact hα₂ (h ▸ r₂.start_mem_sources (Nat.pos_of_ne_zero hpos))
  have hγβ : γ₁ = β → r₂.length = 0 := fun h => by
    by_contra hpos
    exact hβ₂ (h ▸ r₂.start_mem_sources (Nat.pos_of_ne_zero hpos))
  have hφα : φ₁ = α → r₁.length = 0 := fun h => by
    by_contra hpos
    exact hα₁ (h ▸ r₁.start_mem_sources (Nat.pos_of_ne_zero hpos))
  have hφβ : φ₁ = β → r₁.length = 0 := fun h => by
    by_contra hpos
    exact hβ₁ (h ▸ r₁.start_mem_sources (Nat.pos_of_ne_zero hpos))
  have hlink' : (N.delBi α β).bi γ₁ φ₁ := delBi_bi_iff.2
    ⟨hlink, fun hh => h0 ⟨hφβ hh.2, hγα hh.1⟩, fun hh => h0 ⟨hφα hh.2, hγβ hh.1⟩⟩
  -- the bidirected walk from `α` to `β` in `N - (α ↔ β)`
  obtain ⟨r₂R, hr₂R, hsR₂⟩ := Walk.exists_reverse_allBi r₂ hr₂
  refine Walk.exists_isInducing_allBi (r₂R.append (.cons (.bi hlink') r₁)) (by
      simp only [Walk.length_append, Walk.length_cons]
      omega)
    ((Walk.allBi_append _ _).2 ⟨hr₂R, (Walk.allBi_cons _ _).2 ⟨Step.isBi_bi hlink', hr₁⟩⟩)
    fun v hv => ?_
  rw [Walk.support_append, List.mem_append, Walk.support_cons, List.mem_cons] at hv
  rcases hv with hv | hv | hv
  · exact hS₂ v ((hsR₂ v).1 (Walk.mem_support_of_mem_sources hv))
  · exact hS₂ v (hv ▸ r₂.start_mem_support)
  · exact hS₁ v hv

/-- **Proposition 5.12.** Let `N` be a maximal DMG with an edge `e : α ↔ β`. Then `N - e` is
Markov equivalent to `N` if and only if `α ∈ u(β, I(N - e))` and `β ∈ u(α, I(N - e))`. -/
theorem IsMaximal.markovEquiv_delBi_iff (hN : N.IsMaximal) {α β : V} (he : N.bi α β) :
    (N.delBi α β).MarkovEquiv N ↔
      α ∈ (N.delBi α β).indepModel.u β ∧ β ∈ (N.delBi α β).indepModel.u α := by
  constructor
  · intro h
    rw [markovEquiv_iff.1 h]
    exact ⟨mem_u_of_isInducing _ (Walk.isInducing_single (.bi he) (by simp)),
      mem_u_of_isInducing _ (Walk.isInducing_single (.bi (N.bi_symm he)) (by simp))⟩
  · rintro ⟨hu₁, hu₂⟩
    obtain ⟨ν₁, hν₁⟩ := exists_isInducing_of_mem_u hu₁
    obtain ⟨ν₂, hν₂⟩ := exists_isInducing_of_mem_u hu₂
    have key : ∀ ν : (N.delBi α β).Walk α β, ν.IsInducing → ν.AllBi →
        (N.delBi α β).MarkovEquiv N := fun ν hν hbi => by
      rw [markovEquiv_iff, ← indepModel_addBi_of_isInducing ν hν hbi, addBi_delBi he]
    by_cases hbi₁ : ν₁.AllBi
    · exact key ν₁ hν₁ hbi₁
    · by_cases hbi₂ : ν₂.AllBi
      · rw [markovEquiv_iff, ← indepModel_addBi_of_isInducing ν₂ hν₂ hbi₂, ← addBi_comm,
          addBi_delBi he]
      · obtain ⟨φ₁, hd₁, r₁, rfl, hr₁, hα₁, hβ₁, -, hAn₁⟩ :=
          Walk.exists_of_isInducing_of_not_allBi ν₁ hν₁ hbi₁
        obtain ⟨γ₁, hd₂, r₂, rfl, hr₂, hβ₂, hα₂, -, hAn₂⟩ :=
          Walk.exists_of_isInducing_of_not_allBi ν₂ hν₂ hbi₂
        by_cases h0 : r₁.length = 0 ∧ r₂.length = 0
        · cases r₁ with
          | cons t r => exact absurd h0.1 (by simp)
          | nil =>
            cases r₂ with
            | cons t r => exact absurd h0.2 (by simp)
            | nil =>
              exact hN.markovEquiv_delBi (delBi_dir_iff.1 hd₁) (delBi_dir_iff.1 hd₂) he
        · obtain ⟨ν, hν, hbi⟩ := hN.exists_isInducing_allBi_delBi he (delBi_dir_iff.1 hd₁)
            (delBi_dir_iff.1 hd₂) r₁ r₂ hr₁ hr₂ hα₁ hβ₁ hα₂ hβ₂ hAn₁
            (fun v hv => DMG.An_mono _ (fun x hx => Or.symm hx) (hAn₂ v hv)) h0
          exact key ν hν hbi

end DMG

end

end Papers.arxiv_1802_10163
