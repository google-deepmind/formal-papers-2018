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

/-- In a maximal DMG, if `α ↔ β` and `α` is an ancestor of `β`, then `α → β`. -/
theorem IsMaximal.dir_of_bi_of_reflTransGen (hN : N.IsMaximal) {α β : V} (hbi : N.bi α β)
    (hch : Relation.ReflTransGen N.dir α β) : N.dir α β :=
  hN.dir_of_potentialParent (potentialParent_of_bi_of_reflTransGen hbi hch)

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

/-- Redirecting an edge out of `α` with a head at `α` to `β`. -/
private theorem exists_step_from_child {α β y : V}
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, y ≠ α → G.bi y α → G.bi y β) (t : G.Step α y) (hy : y ≠ α)
    (ht : t.HeadAtSource) :
    ∃ t' : G.Step β y, t'.HeadAtSource ∧ (t'.HeadAtTarget ↔ t.HeadAtTarget) := by
  cases t with
  | fwd h => simp at ht
  | bwd h => exact ⟨.bwd (hcd y hy h), by simp, by simp⟩
  | bi h => exact ⟨.bi (G.bi_symm (hcb y hy (G.bi_symm h))), by simp, by simp⟩

/-- Redirecting an edge into `α` with a head at `α` to `β`. -/
private theorem exists_step_to_child {α β x : V}
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, y ≠ α → G.bi y α → G.bi y β) (t : G.Step x α) (hx : x ≠ α)
    (ht : t.HeadAtTarget) :
    ∃ t' : G.Step x β, t'.HeadAtTarget ∧ (t'.HeadAtSource ↔ t.HeadAtSource) := by
  cases t with
  | fwd h => exact ⟨.fwd (hcd x hx h), by simp, by simp⟩
  | bwd h => simp at ht
  | bi h => exact ⟨.bi (hcb x hx h), by simp, by simp⟩

/-- From a walk out of `α` that is open given `C`, with `α ∉ C`, a walk out of `β` starting
with a head at `β` whose remainder is open given `C`. -/
private theorem exists_walk_from_child {α β δ : V} {C : Set V} (hbi : G.bi α β)
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, y ≠ α → G.bi y α → G.bi y β) (hαC : α ∉ C) (n : ℕ) :
    ∀ w : G.Walk α δ, w.length ≤ n → w.OpenFrom (G.An C) C False →
      ∃ (y : V) (t' : G.Step β y) (w' : G.Walk y δ), t'.HeadAtSource ∧
        w'.OpenFrom (G.An C) C t'.HeadAtTarget := by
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
      have hlen' : w.length ≤ n := by
        simp only [Walk.length_cons] at hlen
        omega
      by_cases ht : t.HeadAtSource
      · by_cases hy : y = α
        · obtain rfl : α = y := hy.symm
          by_cases htt : t.HeadAtTarget
          · exact ⟨_, .bi (G.bi_symm hbi), w, by simp, by simpa [htt] using hw.2.2⟩
          · exact ih w hlen' (by simpa [htt] using hw.2.2)
        · obtain ⟨t', h1, h2⟩ := exists_step_from_child hcd hcb t hy ht
          exact ⟨y, t', w, h1, by rw [propext h2]; exact hw.2.2⟩
      · refine ⟨_, .bi (G.bi_symm hbi), .cons t w, by simp, ?_⟩
        rw [Step.headAtTarget_bi, Walk.openFrom_cons]
        exact ⟨fun hh => absurd hh.2 ht, fun _ => hαC, hw.2.2⟩

/-- Property (gp2) when `α ↔ β` and every edge into `α` with a head at `α` has a counterpart
into `β`. -/
private theorem exists_muConnecting_to_child {α β γ : V} {C : Set V} (hbi : G.bi α β)
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, y ≠ α → G.bi y α → G.bi y β) (hαC : α ∉ C) (n : ℕ) :
    ∀ w : G.Walk γ α, w.length ≤ n → w.MuConnecting C →
      ∃ Q : G.Walk γ β, Q.MuConnecting C := by
  induction n with
  | zero =>
    intro w hlen hw
    cases w with
    | nil => exact (Walk.not_muConnecting_nil hw).elim
    | cons t w => simp at hlen
  | succ n ih =>
    intro w hlen hw
    have hpos : 0 < w.length := by
      cases w with
      | nil => exact (Walk.not_muConnecting_nil hw).elim
      | cons t w => simp
    obtain ⟨x, P, t, rfl⟩ := w.exists_eq_append_step hpos
    rw [Walk.muConnecting_iff_interiorFrom, Walk.interiorFrom_append, Walk.lastHead_append,
      Walk.interiorFrom_cons] at hw
    obtain ⟨⟨hP, h1, h2, -⟩, ht⟩ := hw
    have hlen' : P.length ≤ n := by
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hlen
      omega
    have fin : ∀ t' : G.Step x β, t'.HeadAtTarget →
        (P.LastHead False ∧ t'.HeadAtSource → x ∈ G.An C) →
        (¬ (P.LastHead False ∧ t'.HeadAtSource) → x ∉ C) →
        ∃ Q : G.Walk γ β, Q.MuConnecting C := fun t' ht' h1' h2' =>
      ⟨P.append (.cons t' (.nil _)), by
        rw [Walk.muConnecting_iff_interiorFrom, Walk.interiorFrom_append,
          Walk.lastHead_append, Walk.interiorFrom_cons]
        exact ⟨⟨hP, h1', h2', Walk.interiorFrom_nil.2 trivial⟩, ht'⟩⟩
    by_cases hx : x = α
    · obtain rfl : α = x := hx.symm
      by_cases hts : t.HeadAtSource
      · exact fin (.bi hbi) (by simp) (fun hh => h1 ⟨hh.1, hts⟩)
          (fun hn => h2 fun hh => hn ⟨hh.1, by simp⟩)
      · by_cases hL : P.LastHead False
        · exact ih P hlen' (Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hL⟩)
        · exact fin (.bi hbi) (by simp) (fun hh => absurd hh.1 hL) (fun _ => hαC)
    · obtain ⟨t', ht', hs'⟩ := exists_step_to_child hcd hcb t hx ht
      exact fin t' ht' (fun hh => h1 ⟨hh.1, hs'.1 hh.2⟩)
        (fun hn => h2 fun hh => hn ⟨hh.1, hs'.2 hh.2⟩)

/-- Redirecting a `μ`-connecting walk into `a ∈ C` to `b`, when every edge into `a` with a head
at `a` has a counterpart into `b`. -/
private theorem exists_muConnecting_redirect {a b γ : V} {C : Set V}
    (hcd : ∀ y : V, y ≠ a → G.dir y a → G.dir y b)
    (hcb : ∀ y : V, y ≠ a → G.bi y a → G.bi y b) (ha : a ∈ C) (n : ℕ) :
    ∀ w : G.Walk γ a, w.length ≤ n → w.MuConnecting C →
      ∃ Q : G.Walk γ b, Q.MuConnecting C := by
  induction n with
  | zero =>
    intro w hlen hw
    cases w with
    | nil => exact (Walk.not_muConnecting_nil hw).elim
    | cons t w => simp at hlen
  | succ n ih =>
    intro w hlen hw
    have hpos : 0 < w.length := by
      cases w with
      | nil => exact (Walk.not_muConnecting_nil hw).elim
      | cons t w => simp
    obtain ⟨x, P, t, rfl⟩ := w.exists_eq_append_step hpos
    rw [Walk.muConnecting_iff_interiorFrom, Walk.interiorFrom_append, Walk.lastHead_append,
      Walk.interiorFrom_cons] at hw
    obtain ⟨⟨hP, h1, h2, -⟩, ht⟩ := hw
    have hlen' : P.length ≤ n := by
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hlen
      omega
    by_cases hx : x = a
    · obtain rfl : a = x := hx.symm
      have hL : P.LastHead False := by
        by_contra hL
        exact h2 (fun hh => hL hh.1) ha
      exact ih P hlen' (Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hL⟩)
    · obtain ⟨t', ht', hs'⟩ := exists_step_to_child hcd hcb t hx ht
      refine ⟨P.append (.cons t' (.nil _)), ?_⟩
      rw [Walk.muConnecting_iff_interiorFrom, Walk.interiorFrom_append, Walk.lastHead_append,
        Walk.interiorFrom_cons]
      exact ⟨⟨hP, fun hh => h1 ⟨hh.1, hs'.1 hh.2⟩, fun hn => h2 fun hh => hn ⟨hh.1, hs'.2 hh.2⟩,
        Walk.interiorFrom_nil.2 trivial⟩, ht'⟩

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

/-- Property (gp4) under the closure hypotheses: the induction along the walk. -/
private theorem openFrom_or_exists_muConnecting_of_closure {α β γ : V} {C : Set V}
    (hbi : G.bi α β) (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, y ≠ α → G.bi y α → G.bi y β) (hαC : α ∉ C) (hβC : β ∉ C) {x : V}
    (w : G.Walk x γ) (h : Prop) (hw : w.OpenFrom (G.An (C ∪ {α})) (C ∪ {α}) h) :
    w.OpenFrom (G.An C) C h ∨ ∃ Q : G.Walk β γ, Q.MuConnecting C := by
  induction w generalizing h with
  | nil _ => exact .inl (Walk.openFrom_nil.2 (Walk.openFrom_nil.1 hw))
  | @cons x y _ t w ih =>
    rw [Walk.openFrom_cons] at hw
    rcases ih _ hw.2.2 with hw' | hQ
    · by_cases hcol : h ∧ t.HeadAtSource
      · by_cases hxC : x ∈ G.An C
        · exact .inl ((Walk.openFrom_cons t w).2 ⟨fun _ => hxC, fun hn => absurd hcol hn, hw'⟩)
        · obtain ⟨c, hc, hxc⟩ := mem_An.1 (hw.1 hcol)
          rcases hc with hc | hc
          · exact absurd (mem_An.2 ⟨c, hc, hxc⟩) hxC
          · have hxα : Relation.ReflTransGen G.dir x α := (hc : c = α) ▸ hxc
            have hopen : (Walk.cons t w).OpenFrom (G.An C) C False :=
              (Walk.openFrom_cons t w).2 ⟨fun hh => hh.1.elim,
                fun _ hC => hxC (G.subset_An C hC), hw'⟩
            by_cases hxa : x = α
            · obtain rfl : α = x := hxa.symm
              obtain ⟨y', t', w', h1, h2⟩ :=
                exists_walk_from_child hbi hcd hcb hαC _ (.cons t w) le_rfl hopen
              exact .inr ⟨.cons t' w', (Walk.muConnecting_cons _ _).2 ⟨hβC, h2⟩⟩
            · exact .inr (exists_muConnecting_of_reflTransGen
                (reflTransGen_to_child hcd hxα hxa) hxC (.cons t w) hopen)
      · exact .inl ((Walk.openFrom_cons t w).2 ⟨fun hh => absurd hh hcol,
          fun _ hxC => hw.2.1 hcol (Or.inl hxC), hw'⟩)
    · exact .inr hQ

/-- If `α ↔ β` is in `G` and every edge into `α` with a head at `α` from a node other than `α`
has a counterpart into `β`, then `α` is a potential parent of `β` in `I(G)`. -/
theorem potentialParent_of_closure {α β : V} (hbi : G.bi α β)
    (hcd : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcb : ∀ y : V, y ≠ α → G.bi y α → G.bi y β) : G.indepModel.PotentialParent α β := by
  rw [potentialParent_iff_graphical]
  refine ⟨mem_u_of_isInducing _ (Walk.isInducing_single (.bi hbi) (by simp)), ?_, ?_, ?_⟩
  · rintro γ C hα ⟨w, hw⟩
    exact exists_muConnecting_to_child hbi hcd hcb hα _ w le_rfl hw
  · rintro γ δ C hα hβ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    have hopen : w₂.OpenFrom (G.An C) C False :=
      Walk.openFrom_iff_interiorFrom_lastHead.2 (Walk.muConnecting_iff_interiorFrom.1 hw₂)
    obtain ⟨y, t', w', h1, h2⟩ := exists_walk_from_child hbi hcd hcb hα _ w₂ le_rfl hopen
    rw [Walk.muConnecting_iff_interiorFrom] at hw₁
    rw [Walk.openFrom_iff_interiorFrom_lastHead] at h2
    refine ⟨w₁.append (.cons t' w'), Walk.muConnecting_iff_interiorFrom.2 ⟨?_, ?_⟩⟩
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hw₁.1, fun _ => G.subset_An C hβ, fun hn => absurd ⟨hw₁.2, h1⟩ hn, h2.1⟩
    · rw [Walk.lastHead_append_walk]
      exact h2.2
  · rintro γ C hα ⟨w, hw⟩
    cases w with
    | nil => exact (Walk.not_muConnecting_nil hw).elim
    | cons s w =>
      rw [Walk.muConnecting_cons] at hw
      have hβC : β ∉ C := fun h => hw.1 (Or.inl h)
      rcases openFrom_or_exists_muConnecting_of_closure hbi hcd hcb hα hβC w _ hw.2 with
        hw' | hQ
      · exact ⟨.cons s w, (Walk.muConnecting_cons s w).2 ⟨hβC, hw'⟩⟩
      · exact hQ

/-- If `α → β` and `β → α` are in `G` and every edge into one of `α`, `β` with a head there,
from a node other than that one, has a counterpart into the other, then `α` and `β` are
potential siblings in `I(G)`. -/
theorem potentialSiblings_of_closure {α β : V} (h₁ : G.dir α β) (h₂ : G.dir β α)
    (hcdα : ∀ y : V, y ≠ α → G.dir y α → G.dir y β)
    (hcbα : ∀ y : V, y ≠ α → G.bi y α → G.bi y β)
    (hcdβ : ∀ y : V, y ≠ β → G.dir y β → G.dir y α)
    (hcbβ : ∀ y : V, y ≠ β → G.bi y β → G.bi y α) : G.indepModel.PotentialSiblings α β := by
  rw [potentialSiblings_iff_graphical]
  refine ⟨⟨mem_u_of_isInducing _ (Walk.isInducing_single (.fwd h₂) (by simp)),
    mem_u_of_isInducing _ (Walk.isInducing_single (.fwd h₁) (by simp))⟩, ?_, ?_⟩
  · rintro γ C hβ ⟨w, hw⟩
    exact exists_muConnecting_redirect hcdβ hcbβ hβ _ w le_rfl hw
  · rintro γ C hα ⟨w, hw⟩
    exact exists_muConnecting_redirect hcdα hcbα hα _ w le_rfl hw

/-- **Lemma F.2**, first claim. In a maximal DMG `N` containing `α → β` and `α ↔ β`, removing
`α → β` gives a Markov equivalent graph. -/
theorem IsMaximal.markovEquiv_delDir (hN : N.IsMaximal) {α β : V} (h₁ : N.dir α β)
    (h₃ : N.bi α β) : (N.delDir α β).MarkovEquiv N := by
  have hpp : (N.delDir α β).indepModel.PotentialParent α β :=
    potentialParent_of_closure (delDir_bi_iff.2 h₃)
      (fun y hy h => delDir_dir_iff.2
        ⟨hN.dir_of_dir_of_bi_of_dir (delDir_dir_iff.1 h).1 h₃ h₁, fun hh => hy hh.1⟩)
      (fun y _ h => delDir_bi_iff.2 (hN.bi_of_bi_of_bi_of_dir (delDir_bi_iff.1 h) h₃ h₁))
  rw [markovEquiv_iff, indepModel_addDir_of_potentialParent hpp, addDir_delDir h₁]

/-- **Lemma F.2**, second claim. In a maximal DMG `N` containing `α → β`, `β → α` and `α ↔ β`,
removing `α ↔ β` gives a Markov equivalent graph. -/
theorem IsMaximal.markovEquiv_delBi (hN : N.IsMaximal) {α β : V} (h₁ : N.dir α β)
    (h₂ : N.dir β α) (h₃ : N.bi α β) : (N.delBi α β).MarkovEquiv N := by
  have hps : (N.delBi α β).indepModel.PotentialSiblings α β :=
    potentialSiblings_of_closure (delBi_dir_iff.2 h₁) (delBi_dir_iff.2 h₂)
      (fun y _ h => delBi_dir_iff.2 (hN.dir_of_dir_of_bi_of_dir (delBi_dir_iff.1 h) h₃ h₁))
      (fun y hy h => delBi_bi_iff.2 ⟨hN.bi_of_bi_of_bi_of_dir (delBi_bi_iff.1 h).1 h₃ h₁,
        fun hh => hy hh.1, fun hh => hy (hh.1.trans hh.2)⟩)
      (fun y _ h => delBi_dir_iff.2
        (hN.dir_of_dir_of_bi_of_dir (delBi_dir_iff.1 h) (N.bi_symm h₃) h₂))
      (fun y hy h => delBi_bi_iff.2
        ⟨hN.bi_of_bi_of_bi_of_dir (delBi_bi_iff.1 h).1 (N.bi_symm h₃) h₂,
          fun hh => hy (hh.1.trans hh.2), fun hh => hy hh.1⟩)
  rw [markovEquiv_iff, indepModel_addBi_of_potentialSiblings hps, addBi_delBi h₃]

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
and its bidirected remainder `r`. -/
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
  have hvβ : N.dir v β := hN.dir_of_bi_of_reflTransGen (hbi v hv) (hch v hv)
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
