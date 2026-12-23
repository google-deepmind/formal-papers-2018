/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.Basic

/-!
# Separability in directed graphs and loops

Propositions 3.6 and 3.10 of arXiv:1802.10163v2.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G : DMG V}

/-- In a DG, a walk with at least two edges into `β` is blocked by the parents of `β`: the
last edge is `γ → β`, and `γ` is then a noncollider in the conditioning set. -/
private theorem not_openFrom_cons_parents (hG : G.IsDG) {β : V} (D : Set V) :
    ∀ {b c : V} (t : G.Step b c) (w : G.Walk c β) (h : Prop),
      ¬ (Walk.cons t w).OpenFrom D {γ | G.dir γ β} h
  | _, _, t, .nil _, h => by
    rw [Walk.openFrom_cons, Walk.openFrom_nil]
    rintro ⟨-, h2, h3⟩
    cases t with
    | fwd hb => exact h2 (by simp) hb
    | bwd _ => simp at h3
    | bi hb => exact isDG_iff.1 hG _ _ hb
  | _, _, t, .cons t' w, h => by
    rw [Walk.openFrom_cons]
    rintro ⟨-, -, h3⟩
    exact not_openFrom_cons_parents hG D t' w _ h3

/-- **Proposition 3.6.** In a DG `D`, the node `β` is `μ`-separable from `α` if and only if
there is no directed edge from `α` to `β`. -/
theorem separable_iff_not_dir (hG : G.IsDG) (α β : V) :
    G.indepModel.Separable α β ↔ ¬ G.dir α β := by
  rw [IndepModel.separable_iff]
  constructor
  · rintro ⟨C, hαC, hsep⟩ hαβ
    rw [mem_indepModel, muSep_iff] at hsep
    refine hsep α rfl β rfl (.cons (.fwd hαβ) (.nil β)) ?_
    rw [Walk.muConnecting_cons, Walk.openFrom_nil]
    exact ⟨hαC, by simp⟩
  · intro hαβ
    refine ⟨{γ | G.dir γ β}, hαβ, ?_⟩
    rw [mem_indepModel, muSep_iff]
    rintro _ rfl _ rfl w hw
    cases w with
    | nil => exact Walk.not_muConnecting_nil hw
    | cons s w =>
      rw [Walk.muConnecting_cons] at hw
      cases w with
      | nil =>
        have hs := Walk.openFrom_nil.1 hw.2
        cases s with
        | fwd h => exact hαβ h
        | bwd _ => simp at hs
        | bi h => exact isDG_iff.1 hG _ _ h
      | cons t w => exact not_openFrom_cons_parents hG _ t w _ hw.2

/-- If `α` has no loops and the graph satisfies property (3.3), then every walk with at least
two edges into `α` is blocked by `V \ {α}`. -/
private theorem not_openFrom_cons_compl (hG : G.BiLoopClosed) {α : V} (hd : ¬ G.dir α α)
    (hb : ¬ G.bi α α) (D : Set V) :
    ∀ {b c : V} (t : G.Step b c) (w : G.Walk c α) (h : Prop),
      ¬ (Walk.cons t w).OpenFrom D {α}ᶜ h
  | b, _, t, .nil _, h => by
    rw [Walk.openFrom_cons, Walk.openFrom_nil]
    rintro ⟨-, h2, h3⟩
    cases t with
    | fwd hbα =>
      have hbeq : b = α := by
        by_contra hne
        exact h2 (by simp) hne
      exact hd (hbeq ▸ hbα)
    | bwd _ => simp at h3
    | bi hbα => exact hb (biLoopClosed_iff.1 hG (G.bi_symm hbα))
  | _, _, t, .cons t' w, h => by
    rw [Walk.openFrom_cons]
    rintro ⟨-, -, h3⟩
    exact not_openFrom_cons_compl hG hd hb D t' w _ h3

/-- **Proposition 3.10.** Assume that `G` satisfies property (3.3) and let `α ∈ V`. Then `α`
has no loops if and only if `α` is `μ`-separated from `α` given `V \ {α}`. -/
theorem no_loops_iff_muSep_compl (hG : G.BiLoopClosed) (α : V) :
    (¬ G.dir α α ∧ ¬ G.bi α α) ↔ G.MuSep {α} {α} {α}ᶜ := by
  rw [muSep_iff]
  constructor
  · rintro ⟨hd, hb⟩ _ rfl _ rfl w hw
    cases w with
    | nil => exact Walk.not_muConnecting_nil hw
    | cons s w =>
      rw [Walk.muConnecting_cons] at hw
      cases w with
      | nil =>
        have hs := Walk.openFrom_nil.1 hw.2
        cases s with
        | fwd h => exact hd h
        | bwd _ => simp at hs
        | bi h => exact hb h
      | cons t w => exact not_openFrom_cons_compl hG hd hb _ t w _ hw.2
  · intro hsep
    refine ⟨fun hd => ?_, fun hb => ?_⟩
    · refine hsep α rfl α rfl (.cons (.fwd hd) (.nil α)) ?_
      rw [Walk.muConnecting_cons, Walk.openFrom_nil]
      exact ⟨fun h => h rfl, by simp⟩
    · refine hsep α rfl α rfl (.cons (.bi hb) (.nil α)) ?_
      rw [Walk.muConnecting_cons, Walk.openFrom_nil]
      exact ⟨fun h => h rfl, by simp⟩

end DMG

end

end Papers.arxiv_1802_10163
