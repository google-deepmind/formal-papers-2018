module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_00483.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Two-Player Arena Games and the Explicit Width Game $\mathcal{G}_w(\mathcal{A}, k)$

This module formalizes Section 2.2 (two-player infinite-duration games) and the explicit arena
realization of the width game $\mathcal{G}_w(\mathcal{A}, k)$ from Section 3.1 of
Denis Kuperberg and Anirban Majumdar, *Computing the Width of Non-deterministic Automata*
(`arXiv:1811.00483`).

## Main definitions

* `ArenaGame`: two-player infinite-duration games `(V₀, V₁, v_I, E, W)`.
* `WidthGamePos` / `FinAutomaton.widthArenaGame`: the explicit arena game
  $\mathcal{G}_w(\mathcal{A}, k)$.

## Main results

* `ArenaGame.not_both_win`: both players cannot simultaneously have winning strategies.
* `FinAutomaton.widthLe_iff_arenaGame_player0Wins`: Player 0 wins the arena width game
  `widthArenaGame A k hk` iff `A.WidthLe k`.
-/

public section

namespace Papers.arxiv_1811_00483

open Cslib

universe u v

/-! ### Two-Player Infinite-Duration Games (Section 2.2) -/

/-- A two-player infinite-duration game `(V₀, V₁, v_I, E, W)` (`arXiv:1811.00483`, Section 2.2).
`owner v = false` means `v ∈ V₀` (Player 0); `owner v = true` means `v ∈ V₁` (Player 1). -/
structure ArenaGame (V : Type u) where
  /-- Owner of each vertex: `false` for Player 0, `true` for Player 1. -/
  owner : V → Bool
  /-- Initial position `v_I ∈ V`. -/
  init : V
  /-- Edge relation `E ⊆ V × V`. -/
  edge : Set (V × V)
  /-- Winning condition `W ⊆ V^ω` for Player 0. -/
  win : Set (ωSequence V)

namespace ArenaGame

variable {V : Type u}

/-- A valid infinite play `v₀ v₁ v₂ ...` starting at `G.init` following `G.edge`. -/
def IsPlay (G : ArenaGame V) (π : ωSequence V) : Prop :=
  π 0 = G.init ∧ ∀ n, (π n, π (n + 1)) ∈ G.edge

/-- Characterization of `ArenaGame.IsPlay`. -/
theorem isPlay_iff {G : ArenaGame V} {π : ωSequence V} :
    G.IsPlay π ↔ π 0 = G.init ∧ ∀ n, (π n, π (n + 1)) ∈ G.edge :=
  Iff.rfl

/-- A strategy for player `p : Bool` (`false` = Player 0, `true` = Player 1) chooses a valid
successor from every position owned by `p` given the play prefix. -/
def IsStrategy (G : ArenaGame V) (p : Bool) (σ : List V → V → V) : Prop :=
  ∀ hist v, G.owner v = p → (v, σ hist v) ∈ G.edge

/-- Characterization of `ArenaGame.IsStrategy`. -/
theorem isStrategy_iff {G : ArenaGame V} {p : Bool} {σ : List V → V → V} :
    G.IsStrategy p σ ↔ ∀ hist v, G.owner v = p → (v, σ hist v) ∈ G.edge :=
  Iff.rfl

/-- A positional strategy depends only on the current position. -/
def IsPositionalStrategy (G : ArenaGame V) (p : Bool) (σ : V → V) : Prop :=
  ∀ v, G.owner v = p → (v, σ v) ∈ G.edge

/-- A play `π` is consistent with strategy `σ` of player `p`. -/
def Consistent (G : ArenaGame V) (p : Bool) (σ : List V → V → V) (π : ωSequence V) : Prop :=
  ∀ n, G.owner (π n) = p → π (n + 1) = σ (π.take n) (π n)

/-- Characterization of `ArenaGame.Consistent`. -/
theorem consistent_iff {G : ArenaGame V} {p : Bool} {σ : List V → V → V} {π : ωSequence V} :
    G.Consistent p σ π ↔ ∀ n, G.owner (π n) = p → π (n + 1) = σ (π.take n) (π n) :=
  Iff.rfl

/-- A strategy `σ` is winning for Player 0. -/
def IsWinning0 (G : ArenaGame V) (σ : List V → V → V) : Prop :=
  G.IsStrategy false σ ∧ ∀ π, G.IsPlay π → G.Consistent false σ π → π ∈ G.win

/-- Characterization of `ArenaGame.IsWinning0`. -/
theorem isWinning0_iff {G : ArenaGame V} {σ : List V → V → V} :
    G.IsWinning0 σ ↔ G.IsStrategy false σ ∧ ∀ π, G.IsPlay π → G.Consistent false σ π → π ∈ G.win :=
  Iff.rfl

/-- A strategy `σ` is winning for Player 1. -/
def IsWinning1 (G : ArenaGame V) (σ : List V → V → V) : Prop :=
  G.IsStrategy true σ ∧ ∀ π, G.IsPlay π → G.Consistent true σ π → π ∉ G.win

/-- Characterization of `ArenaGame.IsWinning1`. -/
theorem isWinning1_iff {G : ArenaGame V} {σ : List V → V → V} :
    G.IsWinning1 σ ↔ G.IsStrategy true σ ∧ ∀ π, G.IsPlay π → G.Consistent true σ π → π ∉ G.win :=
  Iff.rfl

/-- Player 0 wins the game `G`. -/
def Player0Wins (G : ArenaGame V) : Prop :=
  ∃ σ, G.IsWinning0 σ

/-- Characterization of `ArenaGame.Player0Wins`. -/
theorem player0Wins_iff {G : ArenaGame V} : G.Player0Wins ↔ ∃ σ, G.IsWinning0 σ :=
  Iff.rfl

/-- Player 1 wins the game `G`. -/
def Player1Wins (G : ArenaGame V) : Prop :=
  ∃ σ, G.IsWinning1 σ

/-- Characterization of `ArenaGame.Player1Wins`. -/
theorem player1Wins_iff {G : ArenaGame V} : G.Player1Wins ↔ ∃ σ, G.IsWinning1 σ :=
  Iff.rfl

/-- `G` is positionally determined if one of the players has a positional winning strategy. -/
def PositionallyDetermined (G : ArenaGame V) : Prop :=
  (∃ σ : V → V, G.IsWinning0 (fun _ v => σ v)) ∨
    (∃ σ : V → V, G.IsWinning1 (fun _ v => σ v))

/-- Both players cannot simultaneously have winning strategies in an arena game. -/
theorem not_both_win (G : ArenaGame V) : ¬ (G.Player0Wins ∧ G.Player1Wins) := by
  rintro ⟨⟨σ₀, hσ₀, hwin₀⟩, ⟨σ₁, hσ₁, hwin₁⟩⟩
  let playPair : ℕ → List V × V := Nat.rec ([], G.init) fun _ p =>
    (p.1 ++ [p.2], if G.owner p.2 = false then σ₀ p.1 p.2 else σ₁ p.1 p.2)
  let π : ωSequence V := fun n => (playPair n).2
  have htake : ∀ n, π.take n = (playPair n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [omegaSeq_take_succ, ih]
      rfl
  have hstep : ∀ n, π (n + 1) =
      if G.owner (π n) = false then σ₀ (π.take n) (π n) else σ₁ (π.take n) (π n) := by
    intro n
    rw [htake n]
    rfl
  have hplay : G.IsPlay π := by
    refine ⟨rfl, fun n => ?_⟩
    rw [hstep n]
    split_ifs with ho
    · exact hσ₀ _ _ ho
    · exact hσ₁ _ _ (Bool.eq_true_of_not_eq_false ho)
  have hc0 : G.Consistent false σ₀ π := by
    intro n ho
    rw [hstep n]
    simp [ho]
  have hc1 : G.Consistent true σ₁ π := by
    intro n ho
    rw [hstep n]
    simp [ho]
  exact hwin₁ π hplay hc1 (hwin₀ π hplay hc0)

end ArenaGame

/-! ### Explicit Arena Width Game $\mathcal{G}_w(\mathcal{A}, k)$ (Section 3.1) -/

namespace FinAutomaton

variable {Q : Type u} {α : Type v}

/-- Positions of the explicit arena width game $\mathcal{G}_w(\mathcal{A}, k)$
(`arXiv:1811.00483`, Section 3.1). -/
inductive WidthGamePos (Q : Type u) (α : Type v) (k : ℕ) where
  /-- Player 1's turn at prefix `u` and subset `X` of size `≤ k`. -/
  | p1 (u : List α) (X : {S : Finset Q // S.card ≤ k})
  /-- Player 0's turn after Player 1 chose letter `a`. -/
  | p0 (u : List α) (X : {S : Finset Q // S.card ≤ k}) (a : α)

instance instInhabitedWidthGamePos (Q : Type u) (α : Type v) (k : ℕ) :
    Inhabited (WidthGamePos Q α k) :=
  ⟨.p1 [] ⟨∅, Nat.zero_le k⟩⟩

/-- The explicit arena width game $\mathcal{G}_w(\mathcal{A}, k)$ as an `ArenaGame`
(`arXiv:1811.00483`, Section 3.1). -/
def widthArenaGame (A : FinAutomaton Q α) (k : ℕ) (hk : 1 ≤ k) :
    ArenaGame (WidthGamePos Q α k) where
  owner
    | .p1 _ _ => true
    | .p0 _ _ _ => false
  init := .p1 [] ⟨{A.start}, by simpa using hk⟩
  edge := {p |
    match p.1, p.2 with
    | .p1 u X, .p0 u' X' _ => u' = u ∧ X' = X
    | .p0 u X a, .p1 u' X' =>
      u' = u ++ [a] ∧ ∀ q ∈ X'.1, ∃ p ∈ X.1, q ∈ A.step p a
    | _, _ => False}
  win := {π | ∀ n u X, π n = .p1 u X → u ∈ A.language → ∃ q ∈ X.1, q ∈ A.accept}

/-- Player 0 wins the arena width game `widthArenaGame A k hk` iff `A.WidthLe k`. -/
theorem widthLe_iff_arenaGame_player0Wins [Nonempty α] {A : FinAutomaton Q α} {k : ℕ}
    (hk : 1 ≤ k) :
    A.WidthLe k ↔ (A.widthArenaGame k hk).Player0Wins := by
  classical
  rw [FinAutomaton.widthLe_iff]
  constructor
  · intro ⟨σ, hwinσ⟩
    obtain ⟨hstrat, hwin⟩ := FinAutomaton.isWidthWinning_iff.mp hwinσ
    obtain ⟨h0, hcard, hstep⟩ := PointedNA.widthStrategy_iff.mp hstrat
    let τ : List (WidthGamePos Q α k) → WidthGamePos Q α k → WidthGamePos Q α k := fun _ pos =>
      match pos with
      | .p0 u X a =>
        if X.1 = σ u then .p1 (u ++ [a]) ⟨σ (u ++ [a]), hcard (u ++ [a])⟩
        else .p1 (u ++ [a]) ⟨∅, by simp⟩
      | .p1 u X => .p0 u X (Classical.arbitrary α)
    refine ⟨τ, ?_, ?_⟩
    · intro _ pos hown
      cases pos with
      | p1 _ _ => simp [widthArenaGame] at hown
      | p0 u X a =>
        simp only [widthArenaGame, τ]
        split_ifs with hX
        · refine ⟨rfl, fun q hq => ?_⟩
          rw [hX]
          exact hstep u a q hq
        · exact ⟨rfl, fun q hq => (Finset.notMem_empty q hq).elim⟩
    · intro π ⟨hinit, hedge⟩ hcons
      have hinv : ∀ n, (∀ u X, π n = .p1 u X → X.1 = σ u) ∧
          (∀ u X a, π n = .p0 u X a → X.1 = σ u) := by
        intro n
        induction n with
        | zero =>
          rw [hinit]
          refine ⟨fun u X h => ?_, fun u X a h => by simp [widthArenaGame] at h⟩
          dsimp [widthArenaGame] at h
          cases h
          exact h0.symm
        | succ n ih =>
          have hed := hedge n
          cases hπn : π n with
          | p1 u X =>
            rw [hπn] at hed
            cases hπn1 : π (n + 1) with
            | p1 _ _ =>
              rw [hπn1] at hed
              simp [widthArenaGame] at hed
            | p0 u' X' a' =>
              rw [hπn1] at hed
              dsimp [widthArenaGame] at hed
              rcases hed with ⟨rfl, rfl⟩
              refine ⟨fun _ _ h => by simp at h, fun _ _ _ h => ?_⟩
              cases h
              exact ih.1 _ _ hπn
          | p0 u X a =>
            have hstep' := hcons n (by simp [widthArenaGame, hπn])
            have hX : X.1 = σ u := ih.2 u X a hπn
            rw [hπn] at hstep'
            simp only [τ, hX, ↓reduceIte] at hstep'
            rw [hstep']
            refine ⟨fun _ _ h => ?_, fun _ _ _ h => by simp at h⟩
            cases h
            rfl
      intro n u X hπn hu
      have hX := (hinv n).1 u X hπn
      rw [hX]
      exact hwin u hu
  · rintro ⟨τ, hτstrat, hτwin⟩
    let initPos : WidthGamePos Q α k := WidthGamePos.p1 [] ⟨{A.start}, by simpa using hk⟩
    let playStep : List (WidthGamePos Q α k) × WidthGamePos Q α k → α →
        List (WidthGamePos Q α k) × WidthGamePos Q α k := fun p a =>
      match p.2 with
      | WidthGamePos.p1 u X =>
        let pos0 : WidthGamePos Q α k := WidthGamePos.p0 u X a
        (p.1 ++ [p.2, pos0], τ (p.1 ++ [p.2]) pos0)
      | WidthGamePos.p0 u X b => (p.1 ++ [p.2], WidthGamePos.p0 u X b)
    let playOf (u : List α) := u.foldl playStep ([], initPos)
    have hplay_spec : ∀ u : List α,
        ∃ X : {S : Finset Q // S.card ≤ k},
          (playOf u).2 = WidthGamePos.p1 u X ∧
          (playOf u).1.length = 2 * u.length ∧
          (∀ n, (hn : n < (playOf u).1.length) →
            let v := (playOf u).1[n]
            let v' := if h : n + 1 < (playOf u).1.length then (playOf u).1[n + 1]
                      else (playOf u).2
            (v, v') ∈ (A.widthArenaGame k hk).edge ∧
            ((A.widthArenaGame k hk).owner v = false →
              v' = τ ((playOf u).1.take n) v)) ∧
          (u = [] → (playOf u).1 = []) ∧
          (u ≠ [] → (playOf u).1.head? = some initPos) := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        refine ⟨⟨{A.start}, by simpa using hk⟩, rfl, rfl,
          fun n hn => (Nat.not_lt_zero n hn).elim, fun _ => rfl, fun h => (h rfl).elim⟩
      | append_singleton u a ih =>
        obtain ⟨X, hpos, hlen, hed, hnil, hhead⟩ := ih
        let L := (playOf u).1
        let p1u : WidthGamePos Q α k := WidthGamePos.p1 u X
        let p0u : WidthGamePos Q α k := WidthGamePos.p0 u X a
        have hstepDef : playOf (u ++ [a]) = (L ++ [p1u, p0u], τ (L ++ [p1u]) p0u) := by
          simp only [playOf, List.foldl_concat, playStep, hpos, L, p1u, p0u]
        have hEdge0 := hτstrat (L ++ [p1u]) p0u rfl
        cases hτval : τ (L ++ [p1u]) p0u with
        | p0 _ _ _ =>
          rw [hτval] at hEdge0
          simp [widthArenaGame, p0u] at hEdge0
        | p1 u' X' =>
          rw [hτval] at hEdge0
          dsimp [widthArenaGame] at hEdge0
          obtain ⟨rfl, hsub⟩ := hEdge0
          refine ⟨X', ?_, ?_, ?_, fun h => by simp at h, ?_⟩
          · rw [hstepDef, hτval]
          · rw [hstepDef]
            simp only [List.length_append, List.length_cons, List.length_nil, L, hlen]
            omega
          · intro n hn
            have hfst : (playOf (u ++ [a])).1 = L ++ [p1u, p0u] := by rw [hstepDef]
            have hsnd : (playOf (u ++ [a])).2 = WidthGamePos.p1 (u ++ [a]) X' := by
              rw [hstepDef, hτval]
            simp only [hfst, hsnd] at hn ⊢
            have hlenApp : (L ++ [p1u, p0u]).length = L.length + 2 := by simp
            by_cases h1 : n + 1 < L.length
            · have hlt : n < L.length := by omega
              have hlt1 : n + 1 < (L ++ [p1u, p0u]).length := by omega
              simp only [hlt1, ↓reduceDIte, List.getElem_append_left hlt,
                List.getElem_append_left h1, List.take_append_of_le_length hlt.le]
              have := hed n hlt
              simpa only [L, h1, ↓reduceDIte] using this
            · by_cases h2 : n < L.length
              · have hlt1 : n + 1 < (L ++ [p1u, p0u]).length := by omega
                have hneq : n + 1 - L.length = 0 := by omega
                simp only [hlt1, ↓reduceDIte, List.getElem_append_left h2,
                  List.getElem_append_right (by omega : L.length ≤ n + 1), hneq,
                  List.getElem_cons_zero, List.take_append_of_le_length h2.le]
                have := hed n h2
                simpa only [L, h1, ↓reduceDIte, hpos, p1u] using this
              · by_cases h3 : n = L.length
                · subst h3
                  have hlt1 : L.length + 1 < (L ++ [p1u, p0u]).length := by omega
                  have hv : (L ++ [p1u, p0u])[L.length]'hn = p1u := by
                    rw [List.getElem_append_right le_rfl]; simp
                  have hv' : (L ++ [p1u, p0u])[L.length + 1]'hlt1 = p0u := by
                    rw [List.getElem_append_right (by omega)]; simp
                  simp only [hlt1, ↓reduceDIte, hv, hv']
                  exact ⟨⟨rfl, rfl⟩, fun h => by simp [p1u, widthArenaGame] at h⟩
                · have h4 : n = L.length + 1 := by omega
                  subst h4
                  have hnotlt : ¬ L.length + 1 + 1 < (L ++ [p1u, p0u]).length := by omega
                  have hv : (L ++ [p1u, p0u])[L.length + 1]'hn = p0u := by
                    rw [List.getElem_append_right (by omega)]; simp
                  have htake : (L ++ [p1u, p0u]).take (L.length + 1) = L ++ [p1u] := by
                    rw [List.take_append]; simp
                  simp only [hnotlt, ↓reduceDIte, hv, htake]
                  exact ⟨⟨rfl, hsub⟩, fun _ => hτval.symm⟩
          · intro _
            rw [hstepDef]
            by_cases hu : u = []
            · subst hu
              have hX0 : X = ⟨{A.start}, by simpa using hk⟩ := by
                change WidthGamePos.p1 [] ⟨{A.start}, _⟩ = WidthGamePos.p1 [] X at hpos
                cases hpos
                rfl
              simp [L, hnil rfl, p1u, hX0, initPos]
            · rw [List.head?_append_of_ne_nil]
              · exact hhead hu
              · intro hemp
                have := hhead hu
                simp [L, hemp] at this
    let σ (u : List α) : Finset Q := (hplay_spec u).choose.1
    have hσ_pos (u : List α) :
        (playOf u).2 = WidthGamePos.p1 u ⟨σ u, (hplay_spec u).choose.2⟩ :=
      (hplay_spec u).choose_spec.1
    refine ⟨σ, FinAutomaton.isWidthWinning_iff.mpr
      ⟨PointedNA.widthStrategy_iff.mpr ⟨?_, fun u => (hplay_spec u).choose.2, ?_⟩, ?_⟩⟩
    · have h0 := hσ_pos []
      simp only [playOf, List.foldl_nil, initPos, WidthGamePos.p1.injEq, true_and,
        Subtype.mk.injEq] at h0
      exact h0.symm
    · intro u a q hq
      have hEdge := hτstrat ((playOf u).1 ++ [WidthGamePos.p1 u ⟨σ u, (hplay_spec u).choose.2⟩])
        (WidthGamePos.p0 u ⟨σ u, (hplay_spec u).choose.2⟩ a) rfl
      have hstepDef : (playOf (u ++ [a])).2 =
          τ ((playOf u).1 ++ [WidthGamePos.p1 u ⟨σ u, (hplay_spec u).choose.2⟩])
            (WidthGamePos.p0 u ⟨σ u, (hplay_spec u).choose.2⟩ a) := by
        simp only [playOf, List.foldl_concat, playStep, hσ_pos u]
      rw [← hstepDef, hσ_pos (u ++ [a])] at hEdge
      dsimp [widthArenaGame] at hEdge
      exact hEdge.2 q hq
    · intro u hu
      let a₀ : α := Classical.arbitrary α
      let uExt (m : ℕ) : List α := u ++ List.replicate m a₀
      have hlen_ext : ∀ m, (playOf (uExt m)).1.length = 2 * (u.length + m) := by
        intro m
        have := (hplay_spec (uExt m)).choose_spec.2.1
        simpa [uExt] using this
      have hpref_ext : ∀ m : ℕ,
          (playOf (uExt m)).1 <+: (playOf (uExt (m + 1))).1 ∧
          (playOf (uExt m)).1 ++ [(playOf (uExt m)).2] <+: (playOf (uExt (m + 1))).1 := by
        intro m
        have hstepU : uExt (m + 1) = uExt m ++ [a₀] := by
          simp [uExt, List.replicate_succ', List.append_assoc]
        have heq : (playOf (uExt (m + 1))).1 =
            (playOf (uExt m)).1 ++ [(playOf (uExt m)).2,
              WidthGamePos.p0 (uExt m) ⟨σ (uExt m), (hplay_spec (uExt m)).choose.2⟩ a₀] := by
          rw [hstepU]
          simp only [playOf, List.foldl_concat, playStep, hσ_pos (uExt m)]
        rw [heq]
        exact ⟨⟨_, rfl⟩,
          ⟨[WidthGamePos.p0 (uExt m) ⟨σ (uExt m), (hplay_spec (uExt m)).choose.2⟩ a₀], by
            simp [List.append_assoc]⟩⟩
      have hpref_le : ∀ m₁ m₂, m₁ ≤ m₂ →
          (playOf (uExt m₁)).1 <+: (playOf (uExt m₂)).1 := by
        intro m₁ m₂ hle
        induction hle with
        | refl => exact List.prefix_refl _
        | step _ ih => exact ih.trans (hpref_ext _).1
      let π : ωSequence (WidthGamePos Q α k) := fun n =>
        (playOf (uExt (n + 1))).1[n]'(by rw [hlen_ext]; omega)
      have hπ_eq : ∀ n m (hnm : n < (playOf (uExt m)).1.length),
          π n = (playOf (uExt m)).1[n]'hnm := by
        intro n m hnm
        change (playOf (uExt (n + 1))).1[n]'(by rw [hlen_ext]; omega) = _
        by_cases hle : m ≤ n + 1
        · obtain ⟨rest, hrest⟩ := hpref_le m (n + 1) hle
          have h1 : (playOf (uExt (n + 1))).1[n]'(by rw [hlen_ext]; omega) =
              ((playOf (uExt m)).1 ++ rest)[n]'(by rw [hrest, hlen_ext]; omega) := by
            congr 1; exact hrest.symm
          rw [h1, List.getElem_append_left hnm]
        · obtain ⟨rest, hrest⟩ := hpref_le (n + 1) m (by omega)
          have hn1 : n < (playOf (uExt (n + 1))).1.length := by rw [hlen_ext]; omega
          have h1 : (playOf (uExt m)).1[n]'hnm =
              ((playOf (uExt (n + 1))).1 ++ rest)[n]'(by rw [hrest]; exact hnm) := by
            congr 1; exact hrest.symm
          rw [h1, List.getElem_append_left hn1]
      have htake_eq : ∀ n m, n ≤ (playOf (uExt m)).1.length →
          π.take n = (playOf (uExt m)).1.take n := by
        intro n m hnm
        apply List.ext_getElem
        · rw [omegaSeq_length_take, List.length_take_of_le hnm]
        · intro i hi₁ _
          have hi : i < n := by rwa [omegaSeq_length_take] at hi₁
          rw [omegaSeq_getElem_take π n i hi₁, List.getElem_take, hπ_eq i m (by omega)]
      have hplay : (A.widthArenaGame k hk).IsPlay π := by
        refine ⟨?_, ?_⟩
        · have hne : uExt 1 ≠ [] := by simp [uExt]
          have hhead := (hplay_spec (uExt 1)).choose_spec.2.2.2.2 hne
          have h0lt : 0 < (playOf (uExt 1)).1.length := by rw [hlen_ext]; omega
          have hget0 : (playOf (uExt 1)).1[0]'h0lt = initPos := by
            have := List.head?_eq_some_head (List.ne_nil_of_length_pos h0lt)
            rw [hhead, Option.some.injEq] at this
            rw [← List.head_eq_getElem_zero (List.ne_nil_of_length_pos h0lt)]
            exact this.symm
          exact hget0
        · intro n
          have hnm : n + 1 < (playOf (uExt (n + 2))).1.length := by rw [hlen_ext]; omega
          have hspec := (hplay_spec (uExt (n + 2))).choose_spec.2.2.1 n (by omega)
          simp only [hnm, ↓reduceDIte] at hspec
          rw [hπ_eq n (n + 2) (by omega), hπ_eq (n + 1) (n + 2) hnm]
          exact hspec.1
      have hcons : (A.widthArenaGame k hk).Consistent false τ π := by
        intro n hown
        have hnm : n + 1 < (playOf (uExt (n + 2))).1.length := by rw [hlen_ext]; omega
        have hspec := (hplay_spec (uExt (n + 2))).choose_spec.2.2.1 n (by omega)
        simp only [hnm, ↓reduceDIte] at hspec
        rw [hπ_eq n (n + 2) (by omega), hπ_eq (n + 1) (n + 2) hnm,
          htake_eq n (n + 2) (by omega)]
        rw [hπ_eq n (n + 2) (by omega)] at hown
        exact hspec.2 hown
      have hwinπ := hτwin π hplay hcons
      have hposU : π (2 * u.length) = WidthGamePos.p1 u ⟨σ u, (hplay_spec u).choose.2⟩ := by
        have hlen0 : (playOf (uExt 0)).1.length = 2 * u.length := by
          simpa using hlen_ext 0
        have hlen1 : 2 * u.length < (playOf (uExt 1)).1.length := by
          rw [hlen_ext]; omega
        rw [hπ_eq (2 * u.length) 1 hlen1]
        obtain ⟨rest, hrest⟩ := (hpref_ext 0).2
        have hget : (playOf (uExt 1)).1[2 * u.length]'hlen1 =
            ((playOf (uExt 0)).1 ++ [(playOf (uExt 0)).2] ++ rest)[2 * u.length]'(by
              rw [hrest]; exact hlen1) := by
          congr 1; exact hrest.symm
        rw [hget, List.getElem_append_left (by simp [hlen0]),
          List.getElem_append_right (by omega)]
        simp only [hlen0, Nat.sub_self, List.getElem_cons_zero]
        have hu0 : uExt 0 = u := by simp [uExt]
        rw [hu0]
        exact hσ_pos u
      exact hwinπ (2 * u.length) u ⟨σ u, (hplay_spec u).choose.2⟩ hposU hu

end FinAutomaton

end Papers.arxiv_1811_00483
