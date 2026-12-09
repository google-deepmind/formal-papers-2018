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

/-- If `α ↔ β` is in `G` and `α` is an ancestor of `β`, then `α` is a potential parent of `β`
in `I(G)`. This is used for maximal graphs in the proof of Lemma F.1 of the supplementary
material. -/
theorem potentialParent_of_bi_of_reflTransGen {α β : V} (hbi : G.bi α β)
    (hch : Relation.ReflTransGen G.dir α β) : G.indepModel.PotentialParent α β := by
  rw [potentialParent_iff_graphical]
  refine ⟨mem_u_of_isInducing _ (Walk.isInducing_single (.bi hbi) (by simp)), ?_, ?_, ?_⟩
  · rintro γ C hα ⟨w, hw⟩
    by_cases hαAn : α ∈ G.An C
    · exact ⟨_, hw.append_step (.bi hbi) (by simp) (fun _ => hαAn)
        (fun hn => absurd (by simp) hn)⟩
    · rw [Walk.muConnecting_iff_interiorFrom] at hw
      exact exists_muConnecting_down hch hαAn w hw.1 hw.2
  · rintro γ δ C hα hβ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rw [Walk.muConnecting_iff_interiorFrom] at hw₁ hw₂
    refine ⟨w₁.append (.cons (.bi (G.bi_symm hbi)) w₂),
      Walk.muConnecting_iff_interiorFrom.2 ⟨?_, ?_⟩⟩
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons, Step.headAtTarget_bi]
      exact ⟨hw₁.1, fun _ => G.subset_An C hβ, fun hn => absurd ⟨hw₁.2, by simp⟩ hn,
        hw₂.1.of_false (An_of_reflTransGen hch (G.subset_An C hβ))⟩
    · rw [Walk.lastHead_append_walk]
      change w₂.LastHead (Step.bi (G.bi_symm hbi)).HeadAtTarget
      exact Walk.lastHead_of_false hw₂.2
  · rintro γ C hα ⟨w, hw⟩
    cases w with
    | nil => exact (Walk.not_muConnecting_nil hw).elim
    | cons s w =>
      rw [Walk.muConnecting_cons] at hw
      rcases openFrom_or_exists_muConnecting hch w _ hw.2 with hw' | hQ
      · exact ⟨.cons s w, (Walk.muConnecting_cons s w).2 ⟨fun hC => hw.1 (Or.inl hC), hw'⟩⟩
      · exact hQ

/-- A directed path from `x` to `α` traversed backwards, as an open walk from `α` to `x`
ending with a tail at `x`, where `x` is not an ancestor of `C`. -/
private theorem exists_backward_prefix {C : Set V} {x α : V}
    (hx : Relation.ReflTransGen G.dir x α) :
    x ∉ G.An C → ∃ P : G.Walk α x, P.InteriorFrom (G.An C) C False ∧ ¬ P.LastHead False := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => ⟨.nil _, Walk.interiorFrom_nil.2 trivial, fun h => h⟩
  | @head x x₁ hxx₁ _ ih =>
    intro hx
    have hx₁ : x₁ ∉ G.An C := fun h₁ => hx (An_of_dir hxx₁ h₁)
    obtain ⟨P, hP, hl⟩ := ih hx₁
    refine ⟨P.append (.cons (.bwd hxx₁) (.nil _)), ?_, ?_⟩
    · rw [Walk.interiorFrom_append, Walk.interiorFrom_cons]
      exact ⟨hP, fun hh => absurd hh.1 hl, fun _ hC => hx₁ (G.subset_An C hC),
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

private theorem interiorFrom_union_of_not_mem {C : Set V} {α b c : V} {h : Prop}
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

/-- From a `μ`-connecting walk from `α` to `δ` given `C`, with `α, β ∉ C`, `β` inseparable
from `α` and (gp4), there is a `μ`-connecting walk from `β` to `δ` given `C`. -/
private theorem exists_muConnecting_from_child {C : Set V} {α β δ : V}
    (hu : α ∈ G.indepModel.u β)
    (hgp4 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
      ∃ w : G.Walk β γ, w.MuConnecting C)
    (hαC : α ∉ C) (hβC : β ∉ C) (S : G.Walk α δ) (hS : S.MuConnecting C) :
    ∃ K : G.Walk β δ, K.MuConnecting C := by
  by_cases hαβ : α = β
  · subst hαβ
    exact ⟨S, hS⟩
  · obtain ⟨π', hπ'⟩ := exists_muConnecting_of_mem_u hu hαC
    obtain ⟨y₁, p, π, hπ, hπl, hπα⟩ := exists_route_from π' hπ'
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

/-- Combining a `μ`-connecting walk from `γ` to `β` and one from `α` to `δ`, where `α ∉ C` and
`β ∈ An(C)`, using (gp3) when `β ∈ C` and (gp4) otherwise. -/
private theorem exists_muConnecting_through {C : Set V} {α β γ δ : V}
    (hu : α ∈ G.indepModel.u β)
    (hgp3 : ∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (∃ w : G.Walk γ β, w.MuConnecting C) →
      (∃ w : G.Walk α δ, w.MuConnecting C) → ∃ w : G.Walk γ δ, w.MuConnecting C)
    (hgp4 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
      ∃ w : G.Walk β γ, w.MuConnecting C)
    (hαC : α ∉ C) (hβ : β ∈ G.An C) (Q : G.Walk γ β) (hQ : Q.MuConnecting C)
    (S : G.Walk α δ) (hS : S.MuConnecting C) : ∃ R : G.Walk γ δ, R.MuConnecting C := by
  by_cases hβC : β ∈ C
  · exact hgp3 γ δ C hαC hβC ⟨Q, hQ⟩ ⟨S, hS⟩
  · obtain ⟨K, hK⟩ := exists_muConnecting_from_child hu hgp4 hαC hβC S hS
    exact exists_muConnecting_detour Q hQ hβC hβ K hK

/-- The induction in the proof of Lemma 5.8, along a walk in `G⁺ = G + (α → β)` from its last
node: every open walk in `G` from any node `γ` to the first node `x` of the remaining walk `W`
with the right mark at `x` can be completed to a `μ`-connecting walk in `G` from `γ` to the
final node. -/
private theorem exists_muConnecting_of_addDir {α β δ : V} {C : Set V}
    (hu : α ∈ G.indepModel.u β)
    (hgp2 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk γ α, w.MuConnecting C) →
      ∃ w : G.Walk γ β, w.MuConnecting C)
    (hgp3 : ∀ (γ δ : V) (C : Set V), α ∉ C → β ∈ C → (∃ w : G.Walk γ β, w.MuConnecting C) →
      (∃ w : G.Walk α δ, w.MuConnecting C) → ∃ w : G.Walk γ δ, w.MuConnecting C)
    (hgp4 : ∀ (γ : V) (C : Set V), α ∉ C → (∃ w : G.Walk β γ, w.MuConnecting (C ∪ {α})) →
      ∃ w : G.Walk β γ, w.MuConnecting C) :
    ∀ {x : V} (W : (G.addDir α β).Walk x δ) (h : Prop),
      W.OpenFrom ((G.addDir α β).An C) C h →
      ∀ {γ : V} (P : G.Walk γ x), P.InteriorFrom (G.An C) C False → (P.LastHead False ↔ h) →
      ∃ Q : G.Walk γ δ, Q.MuConnecting C
  | _, .nil _, h, hW, γ, P, hP, hPl =>
    ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPl.2 (Walk.openFrom_nil.1 hW)⟩⟩
  | x, .cons (b := x') T W, h, hW, γ, P, hP, hPl => by
    rw [Walk.openFrom_cons] at hW
    have ih : ∀ {γ : V} (P : G.Walk γ x'), P.InteriorFrom (G.An C) C False →
        (P.LastHead False ↔ T.HeadAtTarget) → ∃ Q : G.Walk γ δ, Q.MuConnecting C :=
      fun P hP hPl => exists_muConnecting_of_addDir hu hgp2 hgp3 hgp4 W T.HeadAtTarget
        hW.2.2 P hP hPl
    have old : ∀ t : G.Step x x', (t.HeadAtSource ↔ T.HeadAtSource) →
        (t.HeadAtTarget ↔ T.HeadAtTarget) → ∃ Q : G.Walk γ δ, Q.MuConnecting C := by
      intro t hs ht
      by_cases hB : (h ∧ t.HeadAtSource) ∧ x ∉ G.An C
      · obtain ⟨hxα, hβ⟩ := newly_closed (hW.1 ⟨hB.1.1, hs.1 hB.1.2⟩) hB.2
        have hαAn : α ∉ G.An C := fun hα => hB.2 (An_of_reflTransGen hxα hα)
        have hαC : α ∉ C := fun hα => hαAn (G.subset_An C hα)
        obtain ⟨Qα, hQα⟩ := exists_muConnecting_down hxα hB.2 P hP (hPl.2 hB.1.1)
        obtain ⟨Qβ, hQβ⟩ := hgp2 γ C hαC ⟨Qα, hQα⟩
        obtain ⟨P₀, hP₀, hl₀⟩ := exists_backward_prefix (C := C) hxα hB.2
        obtain ⟨P₁, hP₁, hl₁⟩ := exists_prefix_extend t False ⟨P₀, hP₀, iff_of_false hl₀ id⟩
          (fun hh => hh.1.elim) (fun _ hxC => hB.2 (G.subset_An C hxC))
        obtain ⟨S, hS⟩ := ih P₁ hP₁ (hl₁.trans ht)
        exact exists_muConnecting_through hu hgp3 hgp4 hαC hβ Qβ hQβ S hS
      · obtain ⟨P', hP', hl'⟩ := exists_prefix_extend t h ⟨P, hP, hPl⟩
          (fun hh => by
            by_contra hx
            exact hB ⟨hh, hx⟩)
          (fun hn => hW.2.1 fun hh => hn ⟨hh.1, hs.2 hh.2⟩)
        exact ih P' hP' (hl'.trans ht)
    cases T with
    | fwd hd =>
      rcases addDir_dir_iff.1 hd with hd' | ⟨hx, hx'⟩
      · exact old (.fwd hd') (by simp) (by simp)
      · obtain rfl : α = x := hx.symm
        obtain rfl : β = x' := hx'.symm
        have hαC : α ∉ C := hW.2.1 fun hh => by simp at hh
        by_cases hh : h
        · obtain ⟨Qβ, hQβ⟩ := hgp2 γ C hαC
            ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPl.2 hh⟩⟩
          rw [Walk.muConnecting_iff_interiorFrom] at hQβ
          exact ih Qβ hQβ.1 (by simp [hQβ.2])
        · obtain ⟨π, hπ⟩ := exists_muConnecting_of_mem_u hu hαC
          obtain ⟨P', hP', hl'⟩ := exists_prefix_extend_walk π hπ h ⟨P, hP, hPl⟩
            (fun hm => absurd hm hh)
          exact ih P' hP' (by simp [hl'])
    | bwd hd =>
      rcases addDir_dir_iff.1 hd with hd' | ⟨hx', hx⟩
      · exact old (.bwd hd') (by simp) (by simp)
      · obtain rfl : α = x' := hx'.symm
        obtain rfl : β = x := hx.symm
        obtain ⟨S, hS⟩ := ih (.nil _) (Walk.interiorFrom_nil.2 trivial) (by simp [Walk.LastHead])
        have hαC : α ∉ C := by
          cases S with
          | nil => exact (Walk.not_muConnecting_nil hS).elim
          | cons s S₀ => exact ((Walk.muConnecting_cons s S₀).1 hS).1
        by_cases hh : h
        · have hβ := mem_An_of_mem_An_addDir_target (hW.1 ⟨hh, by simp⟩)
          exact exists_muConnecting_through hu hgp3 hgp4 hαC hβ P
            (Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPl.2 hh⟩) S hS
        · have hβC : β ∉ C := hW.2.1 fun hc => hh hc.1
          obtain ⟨K, hK⟩ := exists_muConnecting_from_child hu hgp4 hαC hβC S hS
          obtain ⟨P', hP', hl'⟩ := exists_prefix_extend_walk K hK h ⟨P, hP, hPl⟩
            (fun hm => absurd hm hh)
          exact ⟨P', Walk.muConnecting_iff_interiorFrom.2 ⟨hP', hl'⟩⟩
    | bi hb => exact old (.bi (addDir_bi_iff.1 hb)) (by simp) (by simp)

/-- **Lemma 5.8.** Assume that `α` is a potential parent of `β` in `I(G)` and let `G⁺` be the
DMG obtained from `G` by adding `α → β`. Then `I(G) = I(G⁺)`. -/
theorem indepModel_addDir_of_potentialParent {α β : V}
    (h : G.indepModel.PotentialParent α β) :
    G.indepModel = (G.addDir α β).indepModel := by
  rw [potentialParent_iff_graphical] at h
  obtain ⟨hu, hgp2, hgp3, hgp4⟩ := h
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb W hW
    cases W with
    | nil => exact Walk.not_muConnecting_nil hW
    | cons T W =>
      rw [Walk.muConnecting_cons] at hW
      have hopen : (Walk.cons T W).OpenFrom ((G.addDir α β).An C) C False :=
        (Walk.openFrom_cons T W).2 ⟨fun hh => hh.1.elim, fun _ => hW.1, hW.2⟩
      obtain ⟨Q, hQ⟩ := exists_muConnecting_of_addDir hu hgp2 hgp3 hgp4 (.cons T W) False
        hopen (.nil _) (Walk.interiorFrom_nil.2 trivial) Iff.rfl
      exact hs a ha b hb Q hQ
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := G.addDir α β)
      (fun a b h => addDir_dir_iff.2 (.inl h)) (fun a b h => addDir_bi_iff.2 h) w hw
    exact hs a ha b hb w' hw'

end DMG

end

end Papers.arxiv_1802_10163
