/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.InducingPath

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

/-- If `β` is inseparable from `α`, there is a `μ`-connecting walk from `α` to `β` given any
`C` not containing `α`. -/
theorem exists_muConnecting_of_mem_u {α β : V} (h : α ∈ G.indepModel.u β) {C : Set V}
    (hC : α ∉ C) : ∃ w : G.Walk α β, w.MuConnecting C := by
  by_contra hno
  exact IndepModel.mem_u.1 h
    (IndepModel.separable_iff.2 ⟨C, hC, mem_indepModel_singleton_iff.2 hno⟩)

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

/-- The step of the proof of Lemma 5.4 for the new edge: an open walk from `γ` to `x` is
extended across a new bidirected edge from `x` to `x'`, where `x'` is inseparable from `x` and
`μ`-connecting walks into `x` given a set containing `x` can be redirected to `x'`. -/
private theorem exists_prefix_extend_potentialSibling {C : Set V} {γ x x' : V} (m : Prop)
    (hu : x ∈ G.indepModel.u x')
    (hgs : ∀ (γ : V) (C : Set V), x ∈ C → (∃ w : G.Walk γ x, w.MuConnecting C) →
      ∃ w : G.Walk γ x', w.MuConnecting C)
    (hinv : ∃ P : G.Walk γ x, P.InteriorFrom (G.An C) C False ∧ (P.LastHead False ↔ m))
    (h1 : m → x ∈ G.An C) (h2 : ¬ m → x ∉ C) :
    ∃ P : G.Walk γ x', P.InteriorFrom (G.An C) C False ∧ P.LastHead False := by
  by_cases hxC : x ∈ C
  · have hm : m := by
      by_contra hm
      exact h2 hm hxC
    obtain ⟨P, hP, hPm⟩ := hinv
    obtain ⟨Q, hQ⟩ := hgs γ C hxC ⟨P, Walk.muConnecting_iff_interiorFrom.2 ⟨hP, hPm.2 hm⟩⟩
    exact ⟨Q, Walk.muConnecting_iff_interiorFrom.1 hQ⟩
  · obtain ⟨π, hπ⟩ := exists_muConnecting_of_mem_u hu hxC
    exact exists_prefix_extend_walk π hπ m hinv h1

/-- **Lemma 5.4.** Assume that `α` and `β` are potential siblings in `I(G)` and let `G⁺` be
the DMG obtained from `G` by adding `α ↔ β`. Then `I(G) = I(G⁺)`. -/
theorem indepModel_addBi_of_potentialSiblings {α β : V}
    (h : G.indepModel.PotentialSiblings α β) :
    G.indepModel = (G.addBi α β).indepModel := by
  rw [potentialSiblings_iff_graphical] at h
  obtain ⟨⟨hβα, hαβ⟩, hgs2, hgs3⟩ := h
  ext ⟨A, B, C⟩
  rw [mem_indepModel, mem_indepModel, muSep_iff, muSep_iff]
  constructor
  · intro hs a ha b hb W hW
    cases W with
    | nil => exact Walk.not_muConnecting_nil hW
    | cons T W =>
      rw [Walk.muConnecting_cons, G.An_addBi α β C] at hW
      have hopen : (Walk.cons T W).OpenFrom (G.An C) C False :=
        (Walk.openFrom_cons T W).2 ⟨fun hh => hh.1.elim, fun _ => hW.1, hW.2⟩
      obtain ⟨P, hP⟩ := exists_muConnecting_of_extend (G := G) (γ := a)
        (fun x x' T m hinv h1 h2 => by
        cases T with
        | fwd hd =>
          exact exists_prefix_extend_of_step (.fwd hd) (.fwd (addBi_dir_iff.1 hd)) (by simp)
            (by simp) m hinv h1 h2
        | bwd hd =>
          exact exists_prefix_extend_of_step (.bwd hd) (.bwd (addBi_dir_iff.1 hd)) (by simp)
            (by simp) m hinv h1 h2
        | bi hb' =>
          rcases addBi_bi_iff.1 hb' with hb'' | ⟨hx, hx'⟩ | ⟨hx, hx'⟩
          · exact exists_prefix_extend_of_step (.bi hb') (.bi hb'') (by simp) (by simp) m hinv
              h1 h2
          · obtain rfl : α = x := hx.symm
            obtain rfl : β = x' := hx'.symm
            obtain ⟨P, hP, hPl⟩ := exists_prefix_extend_potentialSibling m hαβ hgs3 hinv
              (fun hm => h1 ⟨hm, by simp⟩) (fun hm => h2 fun hh => hm hh.1)
            exact ⟨P, hP, by simpa using hPl⟩
          · obtain rfl : β = x := hx.symm
            obtain rfl : α = x' := hx'.symm
            obtain ⟨P, hP, hPl⟩ := exists_prefix_extend_potentialSibling m hβα hgs2 hinv
              (fun hm => h1 ⟨hm, by simp⟩) (fun hm => h2 fun hh => hm hh.1)
            exact ⟨P, hP, by simpa using hPl⟩) (.cons T W) hopen
      exact hs a ha b hb P hP
  · intro hs a ha b hb w hw
    obtain ⟨w', hw'⟩ := exists_muConnecting_of_le (G' := G.addBi α β)
      (fun a b h => addBi_dir_iff.2 h) (fun a b h => addBi_bi_iff.2 (.inl h)) w hw
    exact hs a ha b hb w' hw'

end DMG

end

end Papers.arxiv_1802_10163
