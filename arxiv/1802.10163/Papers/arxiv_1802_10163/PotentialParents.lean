/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.PotentialSiblings

/-!
# Potential parents

Section 5.2 of arXiv:1802.10163v2: potential parents in an independence model
(Definition 5.5), their graphical characterization (Proposition 5.6), parents are potential
parents (Proposition 5.7), and adding a directed edge from a potential parent does not change
the independence model (Lemma 5.8).
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace IndepModel

/-- `α` is a potential parent of `β` in the independence model `I` (Definition 5.5,
conditions (p1)--(p4)). -/
def PotentialParent (I : IndepModel V) (α β : V) : Prop :=
  α ∈ I.u β ∧
  (∀ (γ : V) (C : Set V), α ∉ C →
    (({γ} : Set V), ({β} : Set V), C) ∈ I → (({γ} : Set V), ({α} : Set V), C) ∈ I) ∧
  (∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (({γ} : Set V), ({δ} : Set V), C) ∈ I →
    (({γ} : Set V), ({β} : Set V), C) ∈ I ∨ (({α} : Set V), ({δ} : Set V), C) ∈ I) ∧
  (∀ (γ : V) (C : Set V), α ∉ C →
    (({β} : Set V), ({γ} : Set V), C) ∈ I → (({β} : Set V), ({γ} : Set V), C ∪ {α}) ∈ I)

theorem potentialParent_iff {I : IndepModel V} {α β : V} :
    I.PotentialParent α β ↔
      α ∈ I.u β ∧
      (∀ (γ : V) (C : Set V), α ∉ C →
        (({γ} : Set V), ({β} : Set V), C) ∈ I → (({γ} : Set V), ({α} : Set V), C) ∈ I) ∧
      (∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (({γ} : Set V), ({δ} : Set V), C) ∈ I →
        (({γ} : Set V), ({β} : Set V), C) ∈ I ∨ (({α} : Set V), ({δ} : Set V), C) ∈ I) ∧
      (∀ (γ : V) (C : Set V), α ∉ C →
        (({β} : Set V), ({γ} : Set V), C) ∈ I →
          (({β} : Set V), ({γ} : Set V), C ∪ {α}) ∈ I) :=
  Iff.rfl

end IndepModel

namespace DMG

variable {G : DMG V}

/-- **Proposition 5.6.** In the independence model induced by `G`, `α` is a potential parent
of `β` if and only if (gp1)--(gp4) hold. -/
theorem potentialParent_iff_graphical (α β : V) :
    G.indepModel.PotentialParent α β ↔
      α ∈ G.indepModel.u β ∧
      (∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk γ α, w.MuConnecting C) →
        ∃ w : G.Walk γ β, w.MuConnecting C) ∧
      (∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (∃ w : G.Walk γ β, w.MuConnecting C) →
        (∃ w : G.Walk α δ, w.MuConnecting C) → ∃ w : G.Walk γ δ, w.MuConnecting C) ∧
      (∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
        ∃ w : G.Walk β γ, w.MuConnecting C) := by
  rw [IndepModel.potentialParent_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun γ C hC hw => ?_, fun γ δ C hα hβ hw1 hw2 => ?_, fun γ C hC hw => ?_⟩
    · by_contra hn
      exact mem_indepModel_singleton_iff.1 (h2 γ C hC (mem_indepModel_singleton_iff.2 hn)) hw
    · by_contra hn
      rcases h3 γ δ C hα hβ (mem_indepModel_singleton_iff.2 hn) with h | h
      · exact mem_indepModel_singleton_iff.1 h hw1
      · exact mem_indepModel_singleton_iff.1 h hw2
    · by_contra hn
      exact mem_indepModel_singleton_iff.1 (h4 γ C hC (mem_indepModel_singleton_iff.2 hn)) hw
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1,
      fun γ C hC hI => mem_indepModel_singleton_iff.2 fun hw =>
        mem_indepModel_singleton_iff.1 hI (h2 γ C hC hw),
      fun γ δ C hα hβ hI => ?_,
      fun γ C hC hI => mem_indepModel_singleton_iff.2 fun hw =>
        mem_indepModel_singleton_iff.1 hI (h4 γ C hC hw)⟩
    by_contra hn
    rw [not_or] at hn
    have hw1 : ∃ w : G.Walk γ β, w.MuConnecting C :=
      not_not.1 fun h => hn.1 (mem_indepModel_singleton_iff.2 h)
    have hw2 : ∃ w : G.Walk α δ, w.MuConnecting C :=
      not_not.1 fun h => hn.2 (mem_indepModel_singleton_iff.2 h)
    exact mem_indepModel_singleton_iff.1 hI (h3 γ δ C hα hβ hw1 hw2)

/-- Traversing a directed path from `x` to `β` backwards and continuing along `K`, where `x`
is not an ancestor of `C`. -/
theorem exists_muConnecting_of_reflTransGen {C : Set V} {x β : V}
    (hx : Relation.ReflTransGen G.dir x β) :
    x ∉ G.An C → ∀ {e : V} (K : G.Walk x e), K.OpenFrom (G.An C) C False →
      ∃ Q : G.Walk β e, Q.MuConnecting C := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ e K hK
    exact ⟨K, Walk.muConnecting_iff_interiorFrom.2
      (Walk.openFrom_iff_interiorFrom_lastHead.1 hK)⟩
  | @head x x₁ hxx₁ _ ih =>
    intro hx e K hK
    refine ih (fun h₁ => hx (An_of_dir hxx₁ h₁)) (.cons (.bwd hxx₁) K) ?_
    rw [Walk.openFrom_cons]
    exact ⟨fun hh => hh.1.elim, fun _ hC => hx (An_of_dir hxx₁ (G.subset_An C hC)),
      by simpa using hK⟩

/-- The induction in the proof of (gp4): a walk that is open given `C ∪ {α}` is open given
`C`, or it has a collider that is an ancestor of `α` and not of `C`, from which a
`μ`-connecting walk from `β` given `C` is constructed. -/
private theorem openFrom_or_exists_muConnecting {C : Set V} {α β γ : V}
    (hαβ : Relation.ReflTransGen G.dir α β)
    {x : V} (w : G.Walk x γ) (h : Prop)
    (hw : w.OpenFrom (G.An (C ∪ {α})) (C ∪ {α}) h) :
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
            exact .inr (exists_muConnecting_of_reflTransGen (hxα.trans hαβ) hxC (.cons t w)
              ((Walk.openFrom_cons t w).2 ⟨fun hh => hh.1.elim,
                fun _ hC => hxC (G.subset_An C hC), hw'⟩))
      · exact .inl ((Walk.openFrom_cons t w).2 ⟨fun hh => absurd hh hcol,
          fun _ hxC => hw.2.1 hcol (Or.inl hxC), hw'⟩)
    · exact .inr hQ

/-- **Proposition 5.7.** If `α → β` is in `G`, then `α` is a potential parent of `β` in
`I(G)`. -/
theorem potentialParent_of_dir {α β : V} (h : G.dir α β) :
    G.indepModel.PotentialParent α β := by
  rw [potentialParent_iff_graphical]
  refine ⟨mem_u_of_isInducing _ (Walk.isInducing_single (.fwd h) (by simp)), ?_, ?_, ?_⟩
  · rintro γ C hα ⟨w, hw⟩
    exact ⟨_, hw.append_step (.fwd h) (by simp) (fun hs => absurd hs (by simp))
      (fun _ => hα)⟩
  · rintro γ δ C hα hβ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rw [Walk.muConnecting_iff_interiorFrom] at hw₁ hw₂
    refine ⟨w₁.append (.cons (.bwd h) w₂), Walk.muConnecting_iff_interiorFrom.2 ⟨?_, ?_⟩⟩
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hw₁.1, fun _ => G.subset_An C hβ, fun hn => absurd ⟨hw₁.2, by simp⟩ hn,
        by simpa using hw₂.1⟩
    · rw [Walk.lastHead_append_walk]
      simpa [Walk.LastHead] using hw₂.2
  · rintro γ C hα ⟨w, hw⟩
    cases w with
    | nil => exact (Walk.not_muConnecting_nil hw).elim
    | cons s w =>
      rw [Walk.muConnecting_cons] at hw
      rcases openFrom_or_exists_muConnecting (.single h) w _ hw.2 with hw' | hQ
      · exact ⟨.cons s w, (Walk.muConnecting_cons s w).2 ⟨fun hC => hw.1 (Or.inl hC), hw'⟩⟩
      · exact hQ

/-- A directed path in `G` with the edge `α → β` added is a directed path in `G`, or it passes
through the new edge. -/
private theorem reflTransGen_addDir {α β x c : V}
    (h : Relation.ReflTransGen (G.addDir α β).dir x c) :
    Relation.ReflTransGen G.dir x c ∨
      (Relation.ReflTransGen G.dir x α ∧ Relation.ReflTransGen G.dir β c) := by
  induction h with
  | refl => exact .inl .refl
  | tail _ hbc ih =>
    rcases addDir_dir_iff.1 hbc with hbc | ⟨hb, hc⟩
    · rcases ih with ih | ⟨ih1, ih2⟩
      · exact .inl (ih.tail hbc)
      · exact .inr ⟨ih1, ih2.tail hbc⟩
    · rcases ih with ih | ⟨ih1, -⟩
      · exact .inr ⟨hb ▸ ih, hc ▸ .refl⟩
      · exact .inr ⟨ih1, hc ▸ .refl⟩

/-- A node that is an ancestor of `C` after adding `α → β` but not before (a "newly closed"
node in the proof of Lemma 5.8) is an ancestor of `α`, and `β` is an ancestor of `C`. -/
private theorem newly_closed {α β x : V} {C : Set V} (hx : x ∈ (G.addDir α β).An C)
    (hx' : x ∉ G.An C) : Relation.ReflTransGen G.dir x α ∧ β ∈ G.An C := by
  obtain ⟨c, hc, hxc⟩ := mem_An.1 hx
  rcases reflTransGen_addDir hxc with h | ⟨h1, h2⟩
  · exact absurd (mem_An.2 ⟨c, hc, h⟩) hx'
  · exact ⟨h1, mem_An.2 ⟨c, hc, h2⟩⟩

private theorem mem_An_of_mem_An_addDir_target {α β : V} {C : Set V}
    (h : β ∈ (G.addDir α β).An C) : β ∈ G.An C := by
  obtain ⟨c, hc, hβc⟩ := mem_An.1 h
  rcases reflTransGen_addDir hβc with h | ⟨-, h2⟩
  · exact mem_An.2 ⟨c, hc, h⟩
  · exact mem_An.2 ⟨c, hc, h2⟩

/-- Extending an open walk ending with a head at `x` along a directed path from `x` to `α`,
where `x` is not an ancestor of `C`. -/
theorem exists_muConnecting_down {C : Set V} {x α : V}
    (hx : Relation.ReflTransGen G.dir x α) :
    x ∉ G.An C → ∀ {γ : V} (P : G.Walk γ x), P.InteriorFrom (G.An C) C False →
      P.LastHead False → ∃ Q : G.Walk γ α, Q.MuConnecting C := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ γ P hP hl => ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hl⟩⟩
  | @head x x₁ hxx₁ _ ih =>
    intro hx γ P hP hl
    refine ih (fun h₁ => hx (An_of_dir hxx₁ h₁)) (P.append (.cons (.fwd hxx₁) (.nil _))) ?_ ?_
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hP, fun hh => absurd hh.2 (by simp), fun _ hC => hx (G.subset_An C hC),
        Walk.interiorFrom_nil.2 trivial⟩
    · rw [Walk.lastHead_append]
      simp

/-- Composing a `μ`-connecting walk into `β` with one out of `β`, where `β ∈ An(C) \ C`: the
walk goes down a directed path from `β` to `C` and back in between. -/
private theorem exists_muConnecting_detour {C : Set V} {γ β δ : V} (Q : G.Walk γ β)
    (hQ : Q.MuConnecting C) (hβC : β ∉ C) (hβ : β ∈ G.An C) (K : G.Walk β δ)
    (hK : K.MuConnecting C) : ∃ R : G.Walk γ δ, R.MuConnecting C := by
  obtain ⟨c, hc, hβc⟩ := mem_An.1 hβ
  rw [Walk.muConnecting_iff_interiorFrom] at hQ hK
  obtain ⟨W, hW⟩ := Walk.exists_openFrom_detour (G.subset_An C) hβc hc hβC (Q.LastHead False) K
    (Walk.openFrom_iff_interiorFrom_lastHead.2 hK)
  rw [Walk.openFrom_iff_interiorFrom_lastHead] at hW
  refine ⟨Q.append W, Walk.muConnecting_iff_interiorFrom.2
    ⟨(Walk.interiorFrom_append _ Q W).2 ⟨hQ.1, hW.1⟩, ?_⟩⟩
  rw [Walk.lastHead_append_walk]
  exact hW.2

/-- A walk whose non-endpoint nodes satisfy the conditions of a `μ`-connecting walk given `C`
satisfies them given `C ∪ {α}` if no edge of the walk starts in `α`. -/
theorem interiorFrom_union_of_not_mem {C : Set V} {α b c : V} {h : Prop}
    {w : G.Walk b c} (hw : w.InteriorFrom (G.An C) C h) (hα : α ∉ w.sources) :
    w.InteriorFrom (G.An (C ∪ {α})) (C ∪ {α}) h := by
  induction w generalizing h with
  | nil _ => exact Walk.interiorFrom_nil.2 trivial
  | cons t w ih =>
    rw [Walk.interiorFrom_cons] at hw ⊢
    rw [Walk.sources_cons, List.mem_cons, not_or] at hα
    exact ⟨fun hh => G.An_mono Set.subset_union_left (hw.1 hh),
      fun hn hb => hb.elim (hw.2.1 hn) fun hbα => hα.1 (hbα : _ = α).symm, ih hw.2.2 hα.2⟩

/-- A `μ`-connecting walk from `α` can be shortened to one on which `α` occurs only at the
start as the starting node of an edge. -/
private theorem exists_route_from {C : Set V} {α δ : V} (S : G.Walk α δ)
    (hS : S.MuConnecting C) :
    ∃ (y : V) (s : G.Step α y) (ρ : G.Walk y δ), ρ.InteriorFrom (G.An C) C s.HeadAtTarget ∧
      ρ.LastHead s.HeadAtTarget ∧ α ∉ ρ.sources := by
  cases S with
  | nil => exact (Walk.not_muConnecting_nil hS).elim
  | cons s S₀ =>
    rw [Walk.muConnecting_cons] at hS
    have hopen : (Walk.cons s S₀).OpenFrom (G.An C) C False :=
      (Walk.openFrom_cons s S₀).2 ⟨fun hh => hh.1.elim, fun _ => hS.1, hS.2⟩
    obtain ⟨ρ, h1, h2, -, -⟩ := Walk.exists_nodup_openFrom _ (.cons s S₀) False le_rfl hopen
    cases ρ with
    | nil => exact (Walk.openFrom_nil.1 h1).elim
    | cons s' ρ₀ =>
      rw [Walk.openFrom_cons, Walk.openFrom_iff_interiorFrom_lastHead] at h1
      rw [Walk.sources_cons, List.nodup_cons] at h2
      exact ⟨_, s', ρ₀, h1.2.2.1, h1.2.2.2, h2.1⟩

/-- The last step of case (b) in the proof of Lemma 5.8. Let `ν` be an inducing path from `α`
to `β`, let `α, β ∉ C`, and let `S` be a `μ`-connecting walk from `α` to `δ` given `C`. Then
there is a `μ`-connecting walk from `β` to `δ` given `C`. With `π̄` the `ν`-induced open path
from `α` to `β` (Proposition 4.5) and `ρ̄` a `μ`-connecting route from `α` to `δ`
(Proposition 3.5): if there is a tail at `α` on `ρ̄` or on `π̄`, the composition of `π̄⁻¹` and
`ρ̄` is `μ`-connecting given `C`; otherwise it is `μ`-connecting given `C ∪ {α}`, as `α` does
not occur as a noncollider on it, and (gp4) applies. If `α = β` the walk `S` itself is used. -/
private theorem exists_muConnecting_from_child {C : Set V} {α β δ : V}
    (ν : G.Walk α β) (hν : ν.IsInducing)
    (hgp4 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
      ∃ w : G.Walk β γ, w.MuConnecting C)
    (hαC : α ∉ C) (hβC : β ∉ C) (S : G.Walk α δ) (hS : S.MuConnecting C) :
    ∃ K : G.Walk β δ, K.MuConnecting C := by
  by_cases hαβ : α = β
  · subst hαβ
    exact ⟨S, hS⟩
  · obtain ⟨π', hπ', hpath, -, -⟩ := exists_muConnecting_of_isInducing ν hν hαC
    obtain ⟨y₁, p, π, hπ, hπl, hπα⟩ : ∃ (y₁ : V) (p : G.Step α y₁) (π : G.Walk y₁ β),
        π.InteriorFrom (G.An C) C p.HeadAtTarget ∧ π.LastHead p.HeadAtTarget ∧
          α ∉ π.sources := by
      cases π' with
      | nil => exact (Walk.not_muConnecting_nil hπ').elim
      | cons p π =>
        have hp := hpath hαβ
        rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp
        rw [Walk.muConnecting_cons, Walk.openFrom_iff_interiorFrom_lastHead] at hπ'
        exact ⟨_, p, π, hπ'.2.1, hπ'.2.2, fun h => hp.1 (Walk.mem_support_of_mem_sources h)⟩
    obtain ⟨y₂, s, ρ, hρ, hρl, hρα⟩ := exists_route_from S hS
    by_cases hcol : p.HeadAtSource ∧ s.HeadAtSource
    · apply hgp4 δ C hαC
      obtain ⟨z, r, K', h1, h2, h3⟩ := Walk.exists_reverse_interiorFrom p π (.nil _)
        (interiorFrom_union_of_not_mem hπ hπα) (Walk.interiorFrom_nil.2 trivial)
      refine ⟨.cons r (K'.append (.cons s ρ)), (Walk.muConnecting_cons _ _).2 ⟨?_, ?_⟩⟩
      · rintro (h | h)
        · exact hβC h
        · exact hαβ (h : β = α).symm
      · rw [Walk.openFrom_iff_interiorFrom_lastHead, Walk.interiorFrom_append,
          Walk.interiorFrom_cons, Walk.lastHead_append_walk]
        exact ⟨⟨h1, fun _ => G.subset_An _ (Or.inr rfl),
          fun hn => absurd ⟨h3.2 hcol.1, hcol.2⟩ hn, interiorFrom_union_of_not_mem hρ hρα⟩,
          hρl⟩
    · obtain ⟨z, r, K', h1, h2, h3⟩ := Walk.exists_reverse_interiorFrom p π (.nil _) hπ
        (Walk.interiorFrom_nil.2 trivial)
      refine ⟨.cons r (K'.append (.cons s ρ)), (Walk.muConnecting_cons _ _).2 ⟨hβC, ?_⟩⟩
      rw [Walk.openFrom_iff_interiorFrom_lastHead, Walk.interiorFrom_append,
        Walk.interiorFrom_cons, Walk.lastHead_append_walk]
      exact ⟨⟨h1, fun hh => absurd ⟨h3.1 hh.1, hh.2⟩ hcol, fun _ => hαC, hρ⟩, hρl⟩

/-- Case (a) in the proof of Lemma 5.8: a walk of the form `γ ∼ ⋯ ∼ α → β ∼ ⋯ ∗→ δ` in `G⁺`
without newly closed colliders and with one occurrence of `e`. Here `ω₁` is the subwalk from
`γ` to `α` and `ω₂` the subwalk from `β` to `δ`, both walks in `G`. If there is a tail at `α`
on `ω₁`, or `γ = α`, the edge `e` is substituted by the `ν`-induced open walk
(Proposition 4.5). If there is a head at `α`, (gp2) gives a `μ`-connecting walk from `γ` to
`β`, which is composed with `ω₂`. -/
private theorem exists_muConnecting_caseA {C : Set V} {α β γ δ : V}
    (ν : G.Walk α β) (hν : ν.IsInducing)
    (hgp2 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk γ α, w.MuConnecting C) →
      ∃ w : G.Walk γ β, w.MuConnecting C)
    (ω₁ : G.Walk γ α) (h₁ : ω₁.InteriorFrom (G.An C) C False) (hαC : α ∉ C)
    (ω₂ : G.Walk β δ) (h₂ : ω₂.OpenFrom (G.An C) C True) :
    ∃ R : G.Walk γ δ, R.MuConnecting C := by
  by_cases hl : ω₁.LastHead False
  · obtain ⟨X, hX⟩ := hgp2 γ C hαC ⟨ω₁, Walk.muConnecting_iff_interiorFrom.2 ⟨h₁, hl⟩⟩
    exact ⟨X.append ω₂, hX.append_openFrom ω₂ h₂⟩
  · obtain ⟨π, hπ, -⟩ := exists_muConnecting_of_isInducing ν hν hαC
    exact ⟨(ω₁.append π).append ω₂,
      (Walk.muConnecting_append ω₁ π h₁ hπ fun h => absurd h hl).append_openFrom ω₂ h₂⟩

/-- Case (b) in the proof of Lemma 5.8: a walk of the form `γ ∼ ⋯ ∼ β ← α ∼ ⋯ ∗→ δ` in `G⁺`
without newly closed colliders and with one occurrence of `e`. Here `ω₁` is the subwalk from
`γ` to `β` and `ω₂` the subwalk from `α` to `δ`, both walks in `G`. If there is a head at `β`
on `ω₁`, then `β` is a collider: if `β ∈ C`, (gp3) applies directly, and if `β ∈ An(C) \ C`
the walk is prolonged down a directed path from `β` to `C` and back, which gives a tail at
`β`. With a tail at `β` (or `ω₁` trivial), `ω₁` is composed with the `μ`-connecting walk from
`β` to `δ` of `exists_muConnecting_from_child`. -/
private theorem exists_muConnecting_caseB {C : Set V} {α β γ δ : V}
    (ν : G.Walk α β) (hν : ν.IsInducing)
    (hgp3 : ∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (∃ w : G.Walk γ β, w.MuConnecting C) →
      (∃ w : G.Walk α δ, w.MuConnecting C) → ∃ w : G.Walk γ δ, w.MuConnecting C)
    (hgp4 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
      ∃ w : G.Walk β γ, w.MuConnecting C)
    (ω₁ : G.Walk γ β) (h₁ : ω₁.InteriorFrom (G.An C) C False)
    (hβ1 : ω₁.LastHead False → β ∈ G.An C) (hβ2 : ¬ ω₁.LastHead False → β ∉ C)
    (ω₂ : G.Walk α δ) (h₂ : ω₂.MuConnecting C) : ∃ R : G.Walk γ δ, R.MuConnecting C := by
  have hαC : α ∉ C := by
    cases ω₂ with
    | nil => exact (Walk.not_muConnecting_nil h₂).elim
    | cons s S₀ => exact ((Walk.muConnecting_cons s S₀).1 h₂).1
  by_cases hl : ω₁.LastHead False
  · have hω₁ : ω₁.MuConnecting C := Walk.muConnecting_iff_interiorFrom.2 ⟨h₁, hl⟩
    by_cases hβC : β ∈ C
    · exact hgp3 γ δ C hαC hβC ⟨ω₁, hω₁⟩ ⟨ω₂, h₂⟩
    · obtain ⟨K, hK⟩ := exists_muConnecting_from_child ν hν hgp4 hαC hβC ω₂ h₂
      exact exists_muConnecting_detour ω₁ hω₁ hβC (hβ1 hl) K hK
  · obtain ⟨K, hK⟩ := exists_muConnecting_from_child ν hν hgp4 hαC (hβ2 hl) ω₂ h₂
    exact ⟨ω₁.append K, Walk.muConnecting_append ω₁ K h₁ hK fun h => absurd h hl⟩

/-- A walk `P` from `γ` in `G` whose colliders are in `An_{G⁺}(C)` either has no newly closed
collider, or has a first one, `c₁`. In the latter case the subwalk from `γ` to `c₁` composed
with the directed path from `c₁` to `α` is a `μ`-connecting walk from `γ` to `α` given `C` in
`G`, and moreover `α ∉ C` and `β ∈ An_G(C)`. -/
private theorem interiorFrom_or_exists_muConnecting_to_parent {C : Set V} {α β γ x : V}
    (P : G.Walk γ x) (hP : P.InteriorFrom ((G.addDir α β).An C) C False) :
    P.InteriorFrom (G.An C) C False ∨
      ((∃ X : G.Walk γ α, X.MuConnecting C) ∧ α ∉ C ∧ β ∈ G.An C) := by
  rcases Walk.exists_first_collider_notMem (D := G.An C) P False hP with
    h | ⟨c₁, y, A, t, B, -, hA, hAl, -, hc, hc', -⟩
  · exact .inl h
  · obtain ⟨hcα, hβ⟩ := newly_closed hc hc'
    have hαAn : α ∉ G.An C := fun hα => hc' (An_of_reflTransGen hcα hα)
    exact .inr ⟨exists_muConnecting_down hcα hc' A hA hAl, fun h => hαAn (G.subset_An C h), hβ⟩

/-- A walk `Q` to `δ` in `G` whose colliders are in `An_{G⁺}(C)` either has no newly closed
collider, or has a last one, `c_k`. In the latter case the inverse of the directed path from
`c_k` to `α` composed with the subwalk from `c_k` to `δ` is a `μ`-connecting walk from `α` to
`δ` given `C` in `G`, and moreover `β ∈ An_G(C)`. -/
private theorem interiorFrom_or_exists_muConnecting_from_parent {C : Set V} {α β x δ : V}
    (Q : G.Walk x δ) (h : Prop) (hQ : Q.InteriorFrom ((G.addDir α β).An C) C h)
    (hQl : Q.LastHead h) :
    Q.InteriorFrom (G.An C) C h ∨ ((∃ R : G.Walk α δ, R.MuConnecting C) ∧ β ∈ G.An C) := by
  rcases Walk.exists_last_collider_notMem (D := G.An C) Q h hQ with
    h' | ⟨c, y, A, t, B, rfl, -, -, -, hc, hc', hB⟩
  · exact .inl h'
  · rw [Walk.lastHead_append_walk] at hQl
    obtain ⟨hcα, hβ⟩ := newly_closed hc hc'
    refine .inr ⟨exists_muConnecting_of_reflTransGen hcα hc' (.cons t B) ?_, hβ⟩
    rw [Walk.openFrom_cons, Walk.openFrom_iff_interiorFrom_lastHead]
    exact ⟨fun hh => hh.1.elim, fun _ hC => hc' (G.subset_An C hC), hB, hQl⟩

/-- The main part of the proof of Lemma 5.8. Let `ρ` be a `μ`-connecting route from `γ` to `δ`
given `C` in `G⁺ = G + e`, `e : α → β`, where `ν` is an inducing path from `α` to `β` in `G`
and (gp2)--(gp4) hold. Then there is a `μ`-connecting walk from `γ` to `δ` given `C` in `G`.

A collider of `ρ` that is in `An_{G⁺}(C)` but not in `An_G(C)` is called *newly closed*. The
route is split at the occurrences of `e`.

* If `e` occurs at most once and there are newly closed colliders `c₁, …, c_k`, then, as in
  cases (i)--(iii) of the source, the subwalk from `γ` to `c₁` composed with the directed
  path from `c₁` to `α` gives, by (gp2), a `μ`-connecting walk from `γ` to `β` in `G`, and
  the inverse of the directed path from `c_k` to `α` composed with the subwalk from `c_k` to
  `δ` is a `μ`-connecting walk from `α` to `δ` in `G`; these replace the parts of `ρ` before
  and after `e` that contain newly closed colliders.
* The resulting walk has no newly closed colliders, and cases (a) and (b) of the source
  apply (`exists_muConnecting_caseA`, `exists_muConnecting_caseB`).
* If `e` occurs twice then, `ρ` being a route with a head at `δ`, `ρ` ends with
  `β ← α → β` and `δ = β`. -/
private theorem exists_muConnecting_of_route_addDir {α β γ δ : V} {C : Set V}
    (ν : G.Walk α β) (hν : ν.IsInducing)
    (hgp2 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk γ α, w.MuConnecting C) →
      ∃ w : G.Walk γ β, w.MuConnecting C)
    (hgp3 : ∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (∃ w : G.Walk γ β, w.MuConnecting C) →
      (∃ w : G.Walk α δ, w.MuConnecting C) → ∃ w : G.Walk γ δ, w.MuConnecting C)
    (hgp4 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
      ∃ w : G.Walk β γ, w.MuConnecting C)
    (ρ : (G.addDir α β).Walk γ δ) (hρ : ρ.MuConnecting C) (hnd : ρ.sources.Nodup) :
    ∃ w : G.Walk γ δ, w.MuConnecting C := by
  rw [Walk.muConnecting_iff_interiorFrom] at hρ
  obtain ⟨hρi, hρl⟩ := hρ
  -- the walk `X` from `γ` to `β` and the walk `R` from `α` to `δ` replace the parts of `ρ`
  -- with newly closed colliders, and case (b) applies to `X`, `e` and `R`
  have caseB' : ∀ (X : G.Walk γ β), X.MuConnecting C → β ∈ G.An C → ∀ (R : G.Walk α δ),
      R.MuConnecting C → ∃ w : G.Walk γ δ, w.MuConnecting C := fun X hX hβ R hR => by
    have hX' := Walk.muConnecting_iff_interiorFrom.1 hX
    exact exists_muConnecting_caseB ν hν hgp3 hgp4 X hX'.1 (fun _ => hβ)
      (fun h => absurd hX'.2 h) R hR
  rcases Walk.exists_split_addDir ρ with ⟨ρ', rfl⟩ | ⟨P, he, Q, rfl⟩ | ⟨P, he, Q, rfl⟩
  · -- `e` is not on `ρ`
    rw [Walk.map_interiorFrom] at hρi
    rw [Walk.map_lastHead] at hρl
    rcases interiorFrom_or_exists_muConnecting_to_parent ρ' hρi with
      h | ⟨⟨X₀, hX₀⟩, hαC, hβ⟩
    · exact ⟨ρ', Walk.muConnecting_iff_interiorFrom.2 ⟨h, hρl⟩⟩
    · -- case (iii)
      obtain ⟨X, hX⟩ := hgp2 γ C hαC ⟨X₀, hX₀⟩
      rcases interiorFrom_or_exists_muConnecting_from_parent ρ' False hρi hρl with
        h | ⟨⟨R, hR⟩, -⟩
      · exact ⟨ρ', Walk.muConnecting_iff_interiorFrom.2 ⟨h, hρl⟩⟩
      · exact caseB' X hX hβ R hR
  · -- the first occurrence of `e` on `ρ` is `α → β`: `ρ` is `P`, `e`, `Q`
    rw [Walk.interiorFrom_append, Walk.interiorFrom_cons, Walk.map_interiorFrom,
      Walk.map_lastHead, Step.headAtSource_fwd, Step.headAtTarget_fwd] at hρi
    rw [Walk.lastHead_append_walk] at hρl
    change Q.LastHead (Step.fwd he).HeadAtTarget at hρl
    rw [Step.headAtTarget_fwd] at hρl
    obtain ⟨hP, -, hα, hQi⟩ := hρi
    have hαC : α ∉ C := hα fun hh => hh.2
    rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hnd
    have hnd' := (List.nodup_append.1 hnd).2.1
    rw [List.nodup_cons] at hnd'
    obtain ⟨hαQ, hQnd⟩ := hnd'
    rcases Walk.exists_split_addDir Q with ⟨Q', rfl⟩ | ⟨P₂, he₂, Q₂, rfl⟩ | ⟨P₂, he₂, Q₂, rfl⟩
    · -- `e` occurs once
      rw [Walk.map_interiorFrom] at hQi
      rw [Walk.map_lastHead] at hρl
      rcases interiorFrom_or_exists_muConnecting_from_parent Q' True hQi hρl with
        hQ' | ⟨⟨R, hR⟩, hβ⟩
      · have hQo : Q'.OpenFrom (G.An C) C True :=
          Walk.openFrom_iff_interiorFrom_lastHead.2 ⟨hQ', hρl⟩
        rcases interiorFrom_or_exists_muConnecting_to_parent P hP with
          hP' | ⟨⟨X₀, hX₀⟩, -, -⟩
        · -- no newly closed colliders: case (a)
          exact exists_muConnecting_caseA ν hν hgp2 P hP' hαC Q' hQo
        · -- case (ii): `e` is between `c_k` and `δ`
          obtain ⟨X, hX⟩ := hgp2 γ C hαC ⟨X₀, hX₀⟩
          exact ⟨X.append Q', hX.append_openFrom Q' hQo⟩
      · rcases interiorFrom_or_exists_muConnecting_to_parent P hP with
          hP' | ⟨⟨X₀, hX₀⟩, -, -⟩
        · -- case (i): `e` is between `γ` and `c₁`
          by_cases hl : P.LastHead False
          · obtain ⟨X, hX⟩ := hgp2 γ C hαC
              ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP', hl⟩⟩
            exact caseB' X hX hβ R hR
          · exact ⟨P.append R, Walk.muConnecting_append P R hP' hR fun h => absurd h hl⟩
        · -- case (iii): `e` is between `c₁` and `c_k`
          obtain ⟨X, hX⟩ := hgp2 γ C hαC ⟨X₀, hX₀⟩
          exact caseB' X hX hβ R hR
    · -- `e` cannot be traversed twice from `α` to `β` on a route
      rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hαQ
      exact absurd (by simp) hαQ
    · -- `ρ` cannot end with `α → β ← α`, as it has a head at its final node
      rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hαQ hQnd
      cases P₂ with
      | cons t p =>
        rw [Walk.sources_cons, List.cons_append, List.nodup_cons] at hQnd
        exact absurd (by simp) hQnd.1
      | nil =>
        have hαδ := Q₂.eq_of_start_notMem_sources fun h => hαQ (by simp [h])
        subst hαδ
        cases Q₂ with
        | cons t q => exact absurd (by simp) hαQ
        | nil =>
          rw [Walk.map_nil, Walk.nil_append] at hρl
          change (Step.bwd he₂).HeadAtTarget at hρl
          simp at hρl
  · -- the first occurrence of `e` on `ρ` is `β ← α`: `ρ` is `P`, `e`, `Q`
    rw [Walk.interiorFrom_append, Walk.interiorFrom_cons, Walk.map_interiorFrom,
      Walk.map_lastHead, Step.headAtSource_bwd, Step.headAtTarget_bwd] at hρi
    rw [Walk.lastHead_append_walk] at hρl
    change Q.LastHead (Step.bwd he).HeadAtTarget at hρl
    rw [Step.headAtTarget_bwd] at hρl
    obtain ⟨hP, hβ1, hβ2, hQi⟩ := hρi
    replace hβ1 : P.LastHead False → β ∈ G.An C := fun h =>
      mem_An_of_mem_An_addDir_target (hβ1 ⟨h, trivial⟩)
    replace hβ2 : ¬ P.LastHead False → β ∉ C := fun h => hβ2 fun hh => h hh.1
    rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hnd
    have hnd' := (List.nodup_append.1 hnd).2.1
    rw [List.nodup_cons] at hnd'
    obtain ⟨hβQ, hQnd⟩ := hnd'
    rcases Walk.exists_split_addDir Q with ⟨Q', rfl⟩ | ⟨P₂, he₂, Q₂, rfl⟩ | ⟨P₂, he₂, Q₂, rfl⟩
    · -- `e` occurs once
      rw [Walk.map_interiorFrom] at hQi
      rw [Walk.map_lastHead] at hρl
      rcases interiorFrom_or_exists_muConnecting_from_parent Q' False hQi hρl with
        hQ' | ⟨⟨R, hR⟩, hβ⟩
      · have hR : Q'.MuConnecting C := Walk.muConnecting_iff_interiorFrom.2 ⟨hQ', hρl⟩
        rcases interiorFrom_or_exists_muConnecting_to_parent P hP with
          hP' | ⟨⟨X₀, hX₀⟩, hαC, hβ⟩
        · -- no newly closed colliders: case (b)
          exact exists_muConnecting_caseB ν hν hgp3 hgp4 P hP' hβ1 hβ2 Q' hR
        · -- case (ii): `e` is between `c_k` and `δ`
          obtain ⟨X, hX⟩ := hgp2 γ C hαC ⟨X₀, hX₀⟩
          exact caseB' X hX hβ Q' hR
      · rcases interiorFrom_or_exists_muConnecting_to_parent P hP with
          hP' | ⟨⟨X₀, hX₀⟩, hαC, -⟩
        · -- case (i): `e` is between `γ` and `c₁`
          exact exists_muConnecting_caseB ν hν hgp3 hgp4 P hP' hβ1 hβ2 R hR
        · -- case (iii): `e` is between `c₁` and `c_k`
          obtain ⟨X, hX⟩ := hgp2 γ C hαC ⟨X₀, hX₀⟩
          exact caseB' X hX hβ R hR
    · -- `e` occurs twice: `ρ` ends with `β ← α → β` and `δ = β`
      rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hβQ hQnd
      cases P₂ with
      | cons t p =>
        rw [Walk.sources_cons, List.cons_append, List.nodup_cons] at hQnd
        exact absurd (by simp) hQnd.1
      | nil =>
        have hβδ := Q₂.eq_of_start_notMem_sources fun h => hβQ (by simp [h])
        subst hβδ
        cases Q₂ with
        | cons t q => exact absurd (by simp) hβQ
        | nil =>
          rw [Walk.map_nil, Walk.nil_append, Walk.interiorFrom_cons] at hQi
          have hαC : α ∉ C := hQi.2.1 fun hh => hh.1
          rcases interiorFrom_or_exists_muConnecting_to_parent P hP with
            hP' | ⟨⟨X₀, hX₀⟩, -, -⟩
          · -- no newly closed colliders: use the `ν`-induced open walk `π̄` and its inverse
            obtain ⟨π, hπ, -⟩ := exists_muConnecting_of_isInducing ν hν hαC
            cases π with
            | nil => exact (Walk.not_muConnecting_nil hπ).elim
            | cons p π₀ =>
              have hπ' := (Walk.muConnecting_cons p π₀).1 hπ
              rw [Walk.openFrom_iff_interiorFrom_lastHead] at hπ'
              obtain ⟨z, r, K', h1, h2, h3⟩ := Walk.exists_reverse_interiorFrom p π₀ (.nil _)
                hπ'.2.1 (Walk.interiorFrom_nil.2 trivial)
              have hrs : r.HeadAtSource := h2.2 hπ'.2.2
              have hinv : (P.append (.cons r K')).InteriorFrom (G.An C) C False := by
                rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
                exact ⟨hP', fun hh => hβ1 hh.1, fun hn => hβ2 fun hl => hn ⟨hl, hrs⟩, h1⟩
              have hlast : (P.append (.cons r K')).LastHead False ↔ p.HeadAtSource := by
                rw [Walk.lastHead_append_walk]
                exact h3
              by_cases hh : p.HeadAtSource
              · exact hgp2 _ C hαC
                  ⟨_, Walk.muConnecting_iff_interiorFrom.2 ⟨hinv, hlast.2 hh⟩⟩
              · exact ⟨(P.append (.cons r K')).append (.cons p π₀),
                  Walk.muConnecting_append _ _ hinv hπ fun h => absurd (hlast.1 h) hh⟩
          · -- the newly closed collider closest to `γ`
            exact hgp2 _ C hαC ⟨X₀, hX₀⟩
    · -- `e` cannot be traversed twice from `β` to `α` on a route
      rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hβQ
      exact absurd (by simp) hβQ

/-- **Lemma 5.8.** Assume that `α` is a potential parent of `β` in `I(G)` and let `G⁺` be the
DMG obtained from `G` by adding `α → β`. Then `I(G) = I(G⁺)`.

As in the source, the inclusion `I(G) ⊆ I(G⁺)` is proved by taking a `μ`-connecting route in
`G⁺` (Proposition 3.5) and the inducing path `ν` from `α` to `β` in `G` that exists by (gp1)
and Proposition 4.10; see `exists_muConnecting_of_route_addDir`. -/
theorem indepModel_addDir_of_potentialParent {α β : V}
    (h : G.indepModel.PotentialParent α β) :
    G.indepModel = (G.addDir α β).indepModel := by
  classical
  rw [potentialParent_iff_graphical] at h
  obtain ⟨hu, hgp2, hgp3, hgp4⟩ := h
  obtain ⟨ν, hν⟩ := exists_isInducing_of_mem_u hu
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb W hW
    obtain ⟨ρ, hρ, hroute, -⟩ := exists_muConnecting_route W hW
    obtain ⟨w, hw⟩ := exists_muConnecting_of_route_addDir ν hν hgp2 hgp3 hgp4 ρ hρ
      hroute.nodup_sources
    exact hs a ha b hb w hw
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := G.addDir α β)
      (fun a b h => addDir_dir_iff.2 (.inl h)) (fun a b h => addDir_bi_iff.2 h) w hw
    exact hs a ha b hb w' hw'

end DMG

end

end Papers.arxiv_1802_10163
