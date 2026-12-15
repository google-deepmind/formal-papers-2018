/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.WalkMap

/-!
# Potential siblings

Section 5.1 of arXiv:1802.10163v2: potential siblings in an independence model
(Definition 5.1), their graphical characterization (Proposition 5.2), siblings are potential
siblings (Proposition 5.3), and adding a bidirected edge between potential siblings does not
change the independence model (Lemma 5.4).
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace IndepModel

/-- `α` and `β` are potential siblings in the independence model `I` (Definition 5.1,
conditions (s1)--(s3)). -/
def PotentialSiblings (I : IndepModel V) (α β : V) : Prop :=
  (β ∈ I.u α ∧ α ∈ I.u β) ∧
  (∀ (γ : V) (C : Set V), β ∈ C →
    (({γ} : Set V), ({α} : Set V), C) ∈ I → (({γ} : Set V), ({β} : Set V), C) ∈ I) ∧
  (∀ (γ : V) (C : Set V), α ∈ C →
    (({γ} : Set V), ({β} : Set V), C) ∈ I → (({γ} : Set V), ({α} : Set V), C) ∈ I)

theorem potentialSiblings_iff {I : IndepModel V} {α β : V} :
    I.PotentialSiblings α β ↔
      (β ∈ I.u α ∧ α ∈ I.u β) ∧
      (∀ (γ : V) (C : Set V), β ∈ C →
        (({γ} : Set V), ({α} : Set V), C) ∈ I → (({γ} : Set V), ({β} : Set V), C) ∈ I) ∧
      (∀ (γ : V) (C : Set V), α ∈ C →
        (({γ} : Set V), ({β} : Set V), C) ∈ I → (({γ} : Set V), ({α} : Set V), C) ∈ I) :=
  Iff.rfl

theorem PotentialSiblings.symm {I : IndepModel V} {α β : V} (h : I.PotentialSiblings α β) :
    I.PotentialSiblings β α :=
  ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩

end IndepModel

namespace DMG

variable {G : DMG V}

theorem mem_indepModel_singleton_iff {γ δ : V} {C : Set V} :
    (({γ} : Set V), ({δ} : Set V), C) ∈ G.indepModel ↔
      ¬ ∃ w : G.Walk γ δ, w.MuConnecting C := by
  rw [mem_indepModel, muSep_singleton_iff]

/-- **Proposition 5.2.** In the independence model induced by `G`, `α` and `β` are potential
siblings if and only if (gs1)--(gs3) hold. -/
theorem potentialSiblings_iff_graphical (α β : V) :
    G.indepModel.PotentialSiblings α β ↔
      (β ∈ G.indepModel.u α ∧ α ∈ G.indepModel.u β) ∧
      (∀ (γ : V) (C : Set V), β ∈ C → (∃ w : G.Walk γ β, w.MuConnecting C) →
        ∃ w : G.Walk γ α, w.MuConnecting C) ∧
      (∀ (γ : V) (C : Set V), α ∈ C → (∃ w : G.Walk γ α, w.MuConnecting C) →
        ∃ w : G.Walk γ β, w.MuConnecting C) := by
  rw [IndepModel.potentialSiblings_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun γ C hC hw => ?_, fun γ C hC hw => ?_⟩
    · by_contra hn
      exact mem_indepModel_singleton_iff.1 (h2 γ C hC (mem_indepModel_singleton_iff.2 hn)) hw
    · by_contra hn
      exact mem_indepModel_singleton_iff.1 (h3 γ C hC (mem_indepModel_singleton_iff.2 hn)) hw
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1,
      fun γ C hC hI => mem_indepModel_singleton_iff.2 fun hw =>
        mem_indepModel_singleton_iff.1 hI (h2 γ C hC hw),
      fun γ C hC hI => mem_indepModel_singleton_iff.2 fun hw =>
        mem_indepModel_singleton_iff.1 hI (h3 γ C hC hw)⟩

/-- **Proposition 5.3.** If `α ↔ β` is in `G`, then `α` and `β` are potential siblings in
`I(G)`. -/
theorem potentialSiblings_of_bi {α β : V} (h : G.bi α β) :
    G.indepModel.PotentialSiblings α β := by
  rw [potentialSiblings_iff_graphical]
  refine ⟨⟨mem_u_of_isInducing _ (Walk.isInducing_single (.bi (G.bi_symm h)) (by simp)),
    mem_u_of_isInducing _ (Walk.isInducing_single (.bi h) (by simp))⟩, ?_, ?_⟩
  · rintro γ C hβ ⟨w, hw⟩
    exact ⟨_, hw.append_step (.bi (G.bi_symm h)) (by simp) (fun _ => G.subset_An C hβ)
      (fun hn => absurd (by simp) hn)⟩
  · rintro γ C hα ⟨w, hw⟩
    exact ⟨_, hw.append_step (.bi h) (by simp) (fun _ => G.subset_An C hα)
      (fun hn => absurd (by simp) hn)⟩

/-- The case analysis in the proof of Lemma 5.4 for a `μ`-connecting route `ρ` in
`G⁺ = G + (α ↔ β)` on which the new edge `e` occurs. The route is the composition of `ρ₁ = P`
from `γ` to `x` in `G`, the edge `e` from `x` to `x'`, and `Q` from `x'` to `δ`, where `e` is
not on `ρ₁` and `(x, x')` is `(α, β)` or `(β, α)`. With `ν₁` an inducing path from `x` to `x'`
and `ν₂` one from `x'` to `x`, which exist by (gs1) and Proposition 4.10:

* if `e` occurs once, so that `Q = ρ₂` is a walk in `G`: if `x ∉ C` then `e` is replaced by the
  `ν₁`-induced open walk (Proposition 4.5), and if `x ∈ C` then `x` is a collider, `ρ₁` is
  `μ`-connecting from `γ` to `x`, and (gs3), respectively (gs2), gives a `μ`-connecting walk
  from `γ` to `x'` that is composed with `ρ₂`;
* if `e` occurs twice then, `ρ` being a route, `ρ` is `ρ₁` followed by `x ↔ x' ↔ x`, and
  `δ = x`. Either `ρ₁` has a head at `x` and is itself `μ`-connecting from `γ` to `δ`, or
  `x ∉ C` and `ρ₁` is composed with the `ν₁`-induced open walk; if `x' ∈ C` the result follows
  from (gs2), respectively (gs3), and if `x' ∉ C` the `ν₂`-induced open walk is appended. -/
private theorem exists_muConnecting_of_split_addBi {α β γ δ x x' : V} {C : Set V}
    (hxx' : (x = α ∧ x' = β) ∨ (x = β ∧ x' = α))
    (hu : x ∈ G.indepModel.u x') (hu' : x' ∈ G.indepModel.u x)
    (hgs : ∀ (γ : V) (C : Set V), x ∈ C → (∃ w : G.Walk γ x, w.MuConnecting C) →
      ∃ w : G.Walk γ x', w.MuConnecting C)
    (hgs' : ∀ (γ : V) (C : Set V), x' ∈ C → (∃ w : G.Walk γ x', w.MuConnecting C) →
      ∃ w : G.Walk γ x, w.MuConnecting C)
    (P : G.Walk γ x) (hb : (G.addBi α β).bi x x') (Q : (G.addBi α β).Walk x' δ)
    (hρ : ((P.map (dir_addBi α β) (bi_addBi α β)).append (.cons (.bi hb) Q)).MuConnecting C)
    (hnd : ((P.map (dir_addBi α β) (bi_addBi α β)).append
      (.cons (.bi hb) Q)).sources.Nodup) :
    ∃ w : G.Walk γ δ, w.MuConnecting C := by
  rw [Walk.muConnecting_iff_interiorFrom, An_addBi, Walk.interiorFrom_append,
    Walk.lastHead_append_walk, Walk.interiorFrom_cons, Walk.map_interiorFrom,
    Walk.map_lastHead] at hρ
  obtain ⟨⟨hP, hx1, hx2, hQi⟩, hQl⟩ := hρ
  replace hx1 : P.LastHead False → x ∈ G.An C := fun h => hx1 ⟨h, by simp⟩
  replace hx2 : ¬ P.LastHead False → x ∉ C := fun h => hx2 fun hh => h hh.1
  change Q.LastHead (Step.bi hb).HeadAtTarget at hQl
  rw [Step.headAtTarget_bi] at hQi hQl
  have hQ : Q.OpenFrom (G.An C) C True := Walk.openFrom_iff_interiorFrom_lastHead.2 ⟨hQi, hQl⟩
  rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hnd
  have hnd' := (List.nodup_append.1 hnd).2.1
  rw [List.nodup_cons] at hnd'
  obtain ⟨hxQ, hQnd⟩ := hnd'
  -- the inducing paths of (gs1)
  obtain ⟨ν₁, hν₁⟩ := exists_isInducing_of_mem_u hu
  obtain ⟨ν₂, hν₂⟩ := exists_isInducing_of_mem_u hu'
  rcases Walk.exists_split_addBi Q with ⟨ρ₂, rfl⟩ | ⟨y, y', P₂, hb₂, Q₂, hyy', rfl⟩
  · -- `e` occurs once on `ρ`
    rw [Walk.map_openFrom] at hQ
    by_cases hxC : x ∈ C
    · have hPl : P.LastHead False := by
        by_contra h
        exact hx2 h hxC
      obtain ⟨X, hX⟩ := hgs γ C hxC ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPl⟩⟩
      exact ⟨X.append ρ₂, hX.append_openFrom ρ₂ hQ⟩
    · obtain ⟨π, hπ, -⟩ := exists_muConnecting_of_isInducing ν₁ hν₁ hxC
      exact ⟨(P.append π).append ρ₂,
        (Walk.muConnecting_append P π hP hπ hx1).append_openFrom ρ₂ hQ⟩
  · -- `e` occurs twice on `ρ`
    rw [Walk.sources_append, Walk.sources_cons, Walk.map_sources] at hxQ hQnd
    have hyx : y ≠ x := fun h => hxQ (by simp [h])
    obtain ⟨hy, hy'⟩ : x' = y ∧ x = y' := by
      rcases hxx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hyy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd (h3.trans h1.symm) hyx
      · exact ⟨h2.trans h3.symm, h1.trans h4.symm⟩
      · exact ⟨h2.trans h3.symm, h1.trans h4.symm⟩
      · exact absurd (h3.trans h1.symm) hyx
    subst hy hy'
    cases P₂ with
    | cons t p =>
      rw [Walk.sources_cons, List.cons_append, List.nodup_cons] at hQnd
      exact absurd (by simp) hQnd.1
    | nil =>
      cases Q₂ with
      | cons t q => exact absurd (by simp) hxQ
      | nil =>
        rw [Walk.map_nil, Walk.nil_append, Walk.interiorFrom_cons] at hQi
        have hx'An : x' ∈ G.An C := hQi.1 ⟨trivial, by simp⟩
        by_cases hPl : P.LastHead False
        · exact ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPl⟩⟩
        · -- here `δ = x`
          have hxC : δ ∉ C := hx2 hPl
          obtain ⟨π₁, hπ₁, -⟩ := exists_muConnecting_of_isInducing ν₁ hν₁ hxC
          have h1 : (P.append π₁).MuConnecting C :=
            Walk.muConnecting_append P π₁ hP hπ₁ fun h => absurd h hPl
          by_cases hx'C : x' ∈ C
          · exact hgs' γ C hx'C ⟨_, h1⟩
          · obtain ⟨π₂, hπ₂, -⟩ := exists_muConnecting_of_isInducing ν₂ hν₂ hx'C
            exact ⟨(P.append π₁).append π₂, Walk.muConnecting_append _ π₂
              (Walk.muConnecting_iff_interiorFrom.1 h1).1 hπ₂ fun _ => hx'An⟩

/-- **Lemma 5.4.** Assume that `α` and `β` are potential siblings in `I(G)` and let `G⁺` be
the DMG obtained from `G` by adding `α ↔ β`. Then `I(G) = I(G⁺)`.

As in the source, the inclusion `I(G) ⊆ I(G⁺)` is proved by taking a `μ`-connecting route in
`G⁺` (Proposition 3.5) and distinguishing whether the new edge `e` occurs on it not at all,
once or twice (`exists_muConnecting_of_split_addBi`). -/
theorem indepModel_addBi_of_potentialSiblings {α β : V}
    (h : G.indepModel.PotentialSiblings α β) :
    G.indepModel = (G.addBi α β).indepModel := by
  classical
  rw [potentialSiblings_iff_graphical] at h
  obtain ⟨⟨hβα, hαβ⟩, hgs2, hgs3⟩ := h
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb W hW
    obtain ⟨ρ, hρ, hroute, -⟩ := exists_muConnecting_route W hW
    have hnd := hroute.nodup_sources
    rcases Walk.exists_split_addBi ρ with ⟨ρ', rfl⟩ | ⟨x, x', P, hbi, Q, hxx', rfl⟩
    · -- `e` is not on `ρ`, and `ρ` is a `μ`-connecting walk in `G`
      refine hs a ha b hb ρ' ?_
      rw [Walk.muConnecting_iff_interiorFrom, An_addBi, Walk.map_interiorFrom,
        Walk.map_lastHead] at hρ
      exact Walk.muConnecting_iff_interiorFrom.2 hρ
    · obtain ⟨w, hw⟩ : ∃ w : G.Walk a b, w.MuConnecting C := by
        rcases hxx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact exists_muConnecting_of_split_addBi (.inl ⟨rfl, rfl⟩) hαβ hβα hgs3 hgs2 P hbi Q
            hρ hnd
        · exact exists_muConnecting_of_split_addBi (.inr ⟨rfl, rfl⟩) hβα hαβ hgs2 hgs3 P hbi Q
            hρ hnd
      exact hs a ha b hb w hw
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := G.addBi α β)
      (fun a b h => addBi_dir_iff.2 h) (fun a b h => addBi_bi_iff.2 (.inl h)) w hw
    exact hs a ha b hb w' hw'

end DMG

end

end Papers.arxiv_1802_10163
