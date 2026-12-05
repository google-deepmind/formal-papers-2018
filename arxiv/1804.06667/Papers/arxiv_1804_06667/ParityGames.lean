module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Bartek Klin, "A
   non-regular language of infinite trees that is recognizable by a sort-wise finite algebra",
   arXiv:1804.06667, https://arxiv.org/abs/1804.06667, DOI:
   https://doi.org/10.23638/LMCS-15(4:11)2019. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family

/-!
# Parity Games and Positional Determinacy (Zielonka's Theorem)

Formalizes two-player parity games over arbitrary (possibly infinite) arenas `V : Type u` with
bounded natural-number priorities, transfinite attractors, positional and history-dependent
winning strategies, and Zielonka's positional (memoryless) determinacy theorem. Used to prove
Rabin's Basis Theorem for nondeterministic parity tree automata (`ParityAutomata.lean`) under
standard Lean axioms.

## Main definitions

* `Player` : the two players `.even` and `.odd`.
* `MaxInfOften`, `ParitySeqWins` : maximal priority seen infinitely often on an infinite play.
* `ParityGame` : two-player parity game arena `(owner, edge, prio)` on `V : Type u`.
* `ParityGame.IsPosWinningOn` : a positional strategy winning for player `p` on a closed region `W`.
* `ParityGame.IsHistWinningFrom` : a history-dependent strategy winning for player `p` from `v`.

## Main results

* `ParityGame.positional_determinacy` : every parity game with bounded priorities partitions its
  arena into positional winning regions `W_even` and `W_odd` with uniform positional winning
  strategies.
* `ParityGame.exists_posWinning_of_histWinning` : if player `p` has a history-dependent winning
  strategy from `v` in a bounded-priority parity game, then `p` has a positional winning strategy
  on a closed region containing `v`.
-/

public section

namespace Papers.arxiv_1804_06667

universe u

/-- The two players in a parity game: Even (maximizing even priorities) and Odd. -/
inductive Player : Type
  /-- Player Even (wins iff the maximal priority seen infinitely often is even). -/
  | even : Player
  /-- Player Odd (wins iff the maximal priority seen infinitely often is odd). -/
  | odd : Player
  deriving DecidableEq

namespace Player

/-- The opponent of a player. -/
def opp : Player → Player
  | .even => .odd
  | .odd => .even

/-- Opponent of Even is Odd. -/
@[simp]
theorem opp_even : opp .even = .odd := by
  unfold opp
  rfl

/-- Opponent of Odd is Even. -/
@[simp]
theorem opp_odd : opp .odd = .even := by
  unfold opp
  rfl

/-- `opp` is an involution. -/
@[simp]
theorem opp_opp (p : Player) : p.opp.opp = p := by
  cases p <;> simp

/-- No player equals its own opponent. -/
@[simp]
theorem opp_ne_self (p : Player) : p.opp ≠ p := by
  cases p <;> simp

/-- `q ≠ p` iff `q = p.opp`. -/
theorem ne_iff_eq_opp {p q : Player} : q ≠ p ↔ q = p.opp := by
  cases p <;> cases q <;> simp

/-- The player corresponding to the parity of a natural number `k`. -/
def ofParity (k : ℕ) : Player :=
  if Even k then .even else .odd

/-- `Player.ofParity k = .even` iff `Even k`. -/
theorem ofParity_eq_even_iff (k : ℕ) : Player.ofParity k = .even ↔ Even k := by
  unfold ofParity
  split_ifs with h <;> simp [h]

/-- `Player.ofParity k = .odd` iff `Odd k`. -/
theorem ofParity_eq_odd_iff (k : ℕ) : Player.ofParity k = .odd ↔ Odd k := by
  unfold ofParity
  split_ifs with h
  · simp [Nat.not_odd_iff_even.mpr h]
  · simp [Nat.not_even_iff_odd.mp h]

end Player

/-- `MaxInfOften f m` holds iff `m` appears infinitely often in `f` and every sufficiently late
term of `f` is `≤ m`. -/
def MaxInfOften (f : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ N : ℕ, ∃ k ≥ N, f k = m) ∧ (∃ N : ℕ, ∀ k ≥ N, f k ≤ m)

/-- Characterization of `MaxInfOften`. -/
theorem maxInfOften_iff (f : ℕ → ℕ) (m : ℕ) :
    MaxInfOften f m ↔ (∀ N : ℕ, ∃ k ≥ N, f k = m) ∧ (∃ N : ℕ, ∀ k ≥ N, f k ≤ m) :=
  Iff.rfl

/-- The maximal value seen infinitely often is unique. -/
theorem MaxInfOften.unique {f : ℕ → ℕ} {m₁ m₂ : ℕ}
    (h₁ : MaxInfOften f m₁) (h₂ : MaxInfOften f m₂) : m₁ = m₂ := by
  have hle₁ : m₁ ≤ m₂ := by
    rcases h₂.2 with ⟨N, hN⟩
    rcases h₁.1 N with ⟨k, hk, hfk⟩
    exact hfk ▸ hN k hk
  have hle₂ : m₂ ≤ m₁ := by
    rcases h₁.2 with ⟨N, hN⟩
    rcases h₂.1 N with ⟨k, hk, hfk⟩
    exact hfk ▸ hN k hk
  exact Nat.le_antisymm hle₁ hle₂

/-- `MaxInfOften` is invariant under shifting the sequence by any finite prefix `N₀`. -/
theorem maxInfOften_shift_iff (f : ℕ → ℕ) (N₀ m : ℕ) :
    MaxInfOften (fun k ↦ f (k + N₀)) m ↔ MaxInfOften f m := by
  constructor
  · rintro ⟨hinf, ⟨N, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨N + N₀, fun k hk ↦ ?_⟩⟩
    · rcases hinf M with ⟨k, hk, hfk⟩
      exact ⟨k + N₀, Nat.le_trans hk (Nat.le_add_right k N₀), hfk⟩
    · have hk' : k - N₀ + N₀ = k := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left N₀ N) hk)
      rw [← hk']
      exact hbd (k - N₀) (Nat.le_sub_of_add_le hk)
  · rintro ⟨hinf, ⟨N, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨N, fun k hk ↦ hbd (k + N₀) (Nat.le_trans hk (Nat.le_add_right k N₀))⟩⟩
    rcases hinf (M + N₀) with ⟨k, hk, hfk⟩
    refine ⟨k - N₀, Nat.le_sub_of_add_le hk, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left N₀ M) hk)]
    exact hfk

/-- Every bounded sequence `f : ℕ → ℕ` has a maximal value seen infinitely often. -/
theorem exists_maxInfOften_of_bdd {f : ℕ → ℕ} {B : ℕ} (hbd : ∀ k : ℕ, f k ≤ B) :
    ∃ m : ℕ, MaxInfOften f m := by
  induction B generalizing f with
  | zero =>
    refine ⟨0, fun N ↦ ⟨N, le_rfl, Nat.eq_zero_of_le_zero (hbd N)⟩, ⟨0, fun k _ ↦ hbd k⟩⟩
  | succ B ih =>
    by_cases htop : ∀ N : ℕ, ∃ k ≥ N, f k = B + 1
    · exact ⟨B + 1, htop, 0, fun k _ ↦ hbd k⟩
    · push Not at htop
      rcases htop with ⟨N₀, hN₀⟩
      have hbd' : ∀ k : ℕ, f (k + N₀) ≤ B := fun k ↦
        Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hbd (k + N₀)) (hN₀ (k + N₀) (Nat.le_add_left N₀ k)))
      rcases ih hbd' with ⟨m, hm⟩
      exact ⟨m, (maxInfOften_shift_iff f N₀ m).mp hm⟩

/-- Player `p` wins the infinite priority sequence `f` iff its maximal infinitely-often value
has parity matching `p`. -/
def ParitySeqWins (p : Player) (f : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, MaxInfOften f m ∧ Player.ofParity m = p

/-- Characterization of `ParitySeqWins`. -/
theorem paritySeqWins_iff (p : Player) (f : ℕ → ℕ) :
    ParitySeqWins p f ↔ ∃ m : ℕ, MaxInfOften f m ∧ Player.ofParity m = p :=
  Iff.rfl

/-- Both players cannot simultaneously win the same priority sequence. -/
theorem ParitySeqWins.not_opp {p : Player} {f : ℕ → ℕ} (h : ParitySeqWins p f) :
    ¬ ParitySeqWins p.opp f := by
  rintro ⟨m₂, hm₂, hp₂⟩
  rcases h with ⟨m₁, hm₁, hp₁⟩
  have heq : m₁ = m₂ := hm₁.unique hm₂
  subst heq
  rw [hp₁] at hp₂
  exact Player.opp_ne_self p hp₂.symm

/-- Every bounded priority sequence is won by either Even or Odd. -/
theorem paritySeqWins_even_or_odd_of_bdd {f : ℕ → ℕ} {B : ℕ} (hbd : ∀ k, f k ≤ B) :
    ParitySeqWins .even f ∨ ParitySeqWins .odd f := by
  rcases exists_maxInfOften_of_bdd hbd with ⟨m, hm⟩
  cases hp : Player.ofParity m with
  | even => exact Or.inl ⟨m, hm, hp⟩
  | odd => exact Or.inr ⟨m, hm, hp⟩

/-- `ParitySeqWins` is invariant under shifting by a finite prefix. -/
theorem paritySeqWins_shift_iff (p : Player) (f : ℕ → ℕ) (N₀ : ℕ) :
    ParitySeqWins p (fun k ↦ f (k + N₀)) ↔ ParitySeqWins p f := by
  simp only [paritySeqWins_iff, maxInfOften_shift_iff]

/-- A two-player parity game arena over a vertex type `V : Type u`. -/
structure ParityGame (V : Type u) : Type u where
  /-- Owner of each vertex. -/
  owner : V → Player
  /-- Directed edge relation. -/
  edge : V → V → Prop
  /-- Natural-number priority assigned to each vertex. -/
  prio : V → ℕ

namespace ParityGame

variable {V : Type u}

/-- Restriction of a parity game `G` to a subset `S : Set V`. -/
def restrict (G : ParityGame V) (S : Set V) : ParityGame S where
  owner v := G.owner v.1
  edge u v := G.edge u.1 v.1
  prio v := G.prio v.1

/-- Owner of a vertex in `G.restrict S`. -/
@[simp]
theorem restrict_owner (G : ParityGame V) (S : Set V) (v : S) :
    (G.restrict S).owner v = G.owner v.1 := by
  unfold restrict
  rfl

/-- Edge relation in `G.restrict S`. -/
@[simp]
theorem restrict_edge (G : ParityGame V) (S : Set V) (u v : S) :
    (G.restrict S).edge u v ↔ G.edge u.1 v.1 := by
  unfold restrict
  rfl

/-- Priority of a vertex in `G.restrict S`. -/
@[simp]
theorem restrict_prio (G : ParityGame V) (S : Set V) (v : S) :
    (G.restrict S).prio v = G.prio v.1 := by
  unfold restrict
  rfl

/-- A positional strategy `σ : V → V` is winning for player `p` on a closed region `W : Set V`
if `W` is closed under `σ`-moves (which are legal edges) at `p`-vertices and under all legal
edges at opponent vertices, and every infinite play starting in `W` conforming to `σ` satisfies
the parity condition for `p`. -/
def IsPosWinningOn (G : ParityGame V) (p : Player) (σ : V → V) (W : Set V) : Prop :=
  (∀ v ∈ W, G.owner v = p → G.edge v (σ v) ∧ σ v ∈ W) ∧
  (∀ v ∈ W, G.owner v ≠ p → ∀ w : V, G.edge v w → w ∈ W) ∧
  (∀ f : ℕ → V, f 0 ∈ W → (∀ n, G.edge (f n) (f (n + 1))) →
    (∀ n, G.owner (f n) = p → f (n + 1) = σ (f n)) →
    ParitySeqWins p (fun n ↦ G.prio (f n)))

/-- Characterization of `IsPosWinningOn`. -/
theorem isPosWinningOn_iff (G : ParityGame V) (p : Player) (σ : V → V) (W : Set V) :
    G.IsPosWinningOn p σ W ↔
      (∀ v ∈ W, G.owner v = p → G.edge v (σ v) ∧ σ v ∈ W) ∧
      (∀ v ∈ W, G.owner v ≠ p → ∀ w : V, G.edge v w → w ∈ W) ∧
      (∀ f : ℕ → V, f 0 ∈ W → (∀ n, G.edge (f n) (f (n + 1))) →
        (∀ n, G.owner (f n) = p → f (n + 1) = σ (f n)) →
        ParitySeqWins p (fun n ↦ G.prio (f n))) :=
  Iff.rfl

/-- Every vertex along a play starting in `W` conforming to a winning strategy stays in `W`. -/
theorem IsPosWinningOn.play_mem {G : ParityGame V} {p : Player} {σ : V → V} {W : Set V}
    (hW : G.IsPosWinningOn p σ W) {f : ℕ → V} (h0 : f 0 ∈ W)
    (hedge : ∀ n, G.edge (f n) (f (n + 1)))
    (hconf : ∀ n, G.owner (f n) = p → f (n + 1) = σ (f n)) :
    ∀ n : ℕ, f n ∈ W := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_cases ho : G.owner (f n) = p
    · rw [hconf n ho]
      exact (hW.1 (f n) ih ho).2
    · exact hW.2.1 (f n) ih ho (f (n + 1)) (hedge n)

/-- A history-dependent strategy `τ : List V → V` (given the nonempty history ending at the
current vertex) is winning for player `p` from `v₀` if every conforming finite prefix ending at a
`p`-vertex has a legal `τ`-move, and every conforming infinite play starting at `v₀` wins for `p`.
-/
def IsHistWinningFrom (G : ParityGame V) (p : Player) (τ : List V → V) (v₀ : V) : Prop :=
  (∀ (l : List V) (hne : l ≠ []),
    l.head hne = v₀ →
    (∀ (i : ℕ) (hi : i + 1 < l.length), G.edge l[i] l[i + 1]) →
    (∀ (i : ℕ) (hi : i + 1 < l.length),
      G.owner l[i] = p → l[i + 1] = τ (l.take (i + 1))) →
    G.owner (l.getLast hne) = p → G.edge (l.getLast hne) (τ l)) ∧
  (∀ f : ℕ → V, f 0 = v₀ → (∀ n, G.edge (f n) (f (n + 1))) →
    (∀ n, G.owner (f n) = p →
      f (n + 1) = τ (List.ofFn (fun i : Fin (n + 1) ↦ f i.1))) →
    ParitySeqWins p (fun n ↦ G.prio (f n)))

/-- Characterization of `IsHistWinningFrom`. -/
theorem isHistWinningFrom_iff (G : ParityGame V) (p : Player) (τ : List V → V) (v₀ : V) :
    G.IsHistWinningFrom p τ v₀ ↔
      (∀ (l : List V) (hne : l ≠ []),
        l.head hne = v₀ →
        (∀ (i : ℕ) (hi : i + 1 < l.length), G.edge l[i] l[i + 1]) →
        (∀ (i : ℕ) (hi : i + 1 < l.length),
          G.owner l[i] = p → l[i + 1] = τ (l.take (i + 1))) →
        G.owner (l.getLast hne) = p → G.edge (l.getLast hne) (τ l)) ∧
      (∀ f : ℕ → V, f 0 = v₀ → (∀ n, G.edge (f n) (f (n + 1))) →
        (∀ n, G.owner (f n) = p →
          f (n + 1) = τ (List.ofFn (fun i : Fin (n + 1) ↦ f i.1))) →
        ParitySeqWins p (fun n ↦ G.prio (f n))) :=
  Iff.rfl

/-- A player with a history-dependent winning strategy from `v₀` cannot face an opponent with a
positional winning strategy on a closed region containing `v₀`. -/
theorem not_posWinning_opp_of_histWinning {G : ParityGame V} {p : Player} {τ : List V → V}
    {σ : V → V} {W : Set V} {v₀ : V}
    (hτ : G.IsHistWinningFrom p τ v₀) (hσ : G.IsPosWinningOn p.opp σ W) (hv₀ : v₀ ∈ W) :
    False := by
  classical
  let step : List V → List V := fun l ↦
    match h : l.getLast? with
    | none => [v₀]
    | some u =>
      if G.owner u = p then l ++ [τ l] else l ++ [σ u]
  let hist : ℕ → List V := Nat.rec [v₀] (fun _ l ↦ step l)
  have hlen : ∀ n, (hist n).length = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (step (hist n)).length = n + 2
      dsimp only [step]
      have hne : hist n ≠ [] := by
        intro h
        rw [h] at ih
        simp at ih
      rw [List.getLast?_eq_some_getLast hne]
      dsimp only
      split_ifs <;> simp [ih]
  have hne : ∀ n, hist n ≠ [] := by
    intro n h
    have := hlen n
    rw [h] at this
    simp at this
  let f : ℕ → V := fun n ↦ (hist n).getLast (hne n)
  have hhist_succ : ∀ n, hist (n + 1) =
      hist n ++ [if G.owner (f n) = p then τ (hist n) else σ (f n)] := by
    intro n
    change step (hist n) = _
    dsimp only [step]
    rw [List.getLast?_eq_some_getLast (hne n)]
    dsimp only [f]
    split_ifs <;> rfl
  have hf_zero : f 0 = v₀ := rfl
  have hf_succ : ∀ n, f (n + 1) = if G.owner (f n) = p then τ (hist n) else σ (f n) := by
    intro n
    dsimp only [f]
    have hne' : hist n ++ [if G.owner (f n) = p then τ (hist n) else σ (f n)] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    calc
      (hist (n + 1)).getLast (hne (n + 1))
          = (hist n ++ [if G.owner (f n) = p then τ (hist n) else σ (f n)]).getLast hne' := by
            congr 1
            exact hhist_succ n
      _ = if G.owner (f n) = p then τ (hist n) else σ (f n) := by simp
  have hhist_ofFn : ∀ n, hist n = List.ofFn (fun i : Fin (n + 1) ↦ f i.1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hhist_succ n, ih]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi₁
        by_cases hlt : i < n + 1
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
        · have hi_eq : i = n + 1 := by omega
          subst i
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
          rw [← ih]
          exact (hf_succ n).symm
  have hinv : ∀ n,
      f n ∈ W ∧
      (hist n).head (hne n) = v₀ ∧
      (∀ (i : ℕ) (hi : i + 1 < (hist n).length), G.edge (hist n)[i] (hist n)[i + 1]) ∧
      (∀ (i : ℕ) (hi : i + 1 < (hist n).length),
        G.owner (hist n)[i] = p → (hist n)[i + 1] = τ ((hist n).take (i + 1))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hv₀, rfl, ?_, ?_⟩
      · intro i hi; simp [hist] at hi
      · intro i hi; simp [hist] at hi
    | succ n ih =>
      rcases ih with ⟨hmem, hhead, hchain, hconf⟩
      have hfn_eq : (hist n)[n]'(by rw [hlen n]; exact Nat.lt_succ_self n) = f n := by
        dsimp only [f]
        rw [List.getLast_eq_getElem]
        congr 1
        simp [hlen n]
      have hedge_step : G.edge (f n) (f (n + 1)) ∧ f (n + 1) ∈ W := by
        rw [hf_succ n]
        by_cases ho : G.owner (f n) = p
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ho))]
          have he : G.edge (f n) (τ (hist n)) := hτ.1 (hist n) (hne n) hhead hchain hconf ho
          have ho' : G.owner (f n) ≠ p.opp := by
            rw [ho]
            exact (Player.opp_ne_self p).symm
          exact ⟨he, hσ.2.1 (f n) hmem ho' (τ (hist n)) he⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ho h))]
          have ho' : G.owner (f n) = p.opp := Player.ne_iff_eq_opp.mp ho
          exact hσ.1 (f n) hmem ho'
      refine ⟨hedge_step.2, ?_, ?_, ?_⟩
      · simp [hhist_succ n, List.head_append_of_ne_nil (hne n), hhead]
      · intro i hi
        have hil : i + 1 < n + 2 := by simpa [hlen (n + 1)] using hi
        by_cases hlt : i + 1 < n + 1
        · have hi1 : i < (hist n).length := by rw [hlen n]; omega
          have hi2 : i + 1 < (hist n).length := by rw [hlen n]; omega
          simp only [hhist_succ n, List.getElem_append_left hi1, List.getElem_append_left hi2]
          exact hchain i hi2
        · have hi_eq : i = n := by omega
          subst i
          have hi1 : n < (hist n).length := by rw [hlen n]; exact Nat.lt_succ_self n
          simp only [hhist_succ n, List.getElem_append_left hi1,
            List.getElem_append_right (by rw [hlen n])]
          simp only [hlen n, Nat.sub_self, List.getElem_singleton]
          rw [hfn_eq, ← hf_succ n]
          exact hedge_step.1
      · intro i hi hoi
        have hil : i + 1 < n + 2 := by simpa [hlen (n + 1)] using hi
        by_cases hlt : i + 1 < n + 1
        · have hi1 : i < (hist n).length := by rw [hlen n]; omega
          have hi2 : i + 1 < (hist n).length := by rw [hlen n]; omega
          simp only [hhist_succ n, List.getElem_append_left hi1, List.getElem_append_left hi2]
            at hoi ⊢
          rw [List.take_append_of_le_length (Nat.le_of_lt hi2)]
          exact hconf i hi2 hoi
        · have hi_eq : i = n := by omega
          subst i
          have hi1 : n < (hist n).length := by rw [hlen n]; exact Nat.lt_succ_self n
          simp only [hhist_succ n, List.getElem_append_left hi1,
            List.getElem_append_right (by rw [hlen n])] at hoi ⊢
          simp only [hlen n, Nat.sub_self, List.getElem_singleton]
          rw [hfn_eq] at hoi
          rw [List.take_append_of_le_length (by rw [hlen n]),
            List.take_of_length_le (by rw [hlen n])]
          simp [hoi]
  have hedge_all : ∀ n, G.edge (f n) (f (n + 1)) := by
    intro n
    have hch := (hinv (n + 1)).2.2.1 n (by rw [hlen (n + 1)]; omega)
    have hn_lt : n < (hist n).length := by rw [hlen n]; omega
    have h1 : (hist (n + 1))[n]'(by rw [hlen (n + 1)]; omega) = f n := by
      simp only [hhist_succ n, List.getElem_append_left hn_lt]
      dsimp only [f]
      rw [List.getLast_eq_getElem]
      congr 1
      simp [hlen n]
    have h2 : (hist (n + 1))[n + 1]'(by rw [hlen (n + 1)]; omega) = f (n + 1) := by
      dsimp only [f]
      rw [List.getLast_eq_getElem]
      congr 1
      simp [hlen (n + 1)]
    rw [h1, h2] at hch
    exact hch
  have hwin_p : ParitySeqWins p (fun n ↦ G.prio (f n)) := by
    apply hτ.2 f hf_zero hedge_all
    intro n ho
    rw [hf_succ n, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ho)), hhist_ofFn n]
  have hwin_opp : ParitySeqWins p.opp (fun n ↦ G.prio (f n)) := by
    apply hσ.2.2 f (hf_zero ▸ hv₀) hedge_all
    intro n ho
    have hne_p : G.owner (f n) ≠ p := by
      rw [ho]
      exact Player.opp_ne_self p
    rw [hf_succ n, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_p h))]
  exact hwin_p.not_opp hwin_opp

/-! ### Transfinite Attractors -/

/-- Transfinite stage `α` of the `p`-attractor of `X` in `G`. -/
private noncomputable def attrStage (G : ParityGame V) (p : Player) (X : Set V) :
    Ordinal.{u} → Set V :=
  WellFoundedLT.fix fun α ih ↦
    X ∪ { v : V |
      (G.owner v = p ∧ ∃ (β : Ordinal.{u}) (h : β < α), ∃ w ∈ ih β h, G.edge v w) ∨
      (G.owner v ≠ p ∧ ∀ w : V, G.edge v w → ∃ (β : Ordinal.{u}) (h : β < α), w ∈ ih β h) }

private theorem attrStage_eq (G : ParityGame V) (p : Player) (X : Set V) (α : Ordinal.{u}) :
    attrStage G p X α =
      X ∪ { v : V |
        (G.owner v = p ∧ ∃ β < α, ∃ w ∈ attrStage G p X β, G.edge v w) ∨
        (G.owner v ≠ p ∧ ∀ w : V, G.edge v w → ∃ β < α, w ∈ attrStage G p X β) } := by
  unfold attrStage
  rw [WellFoundedLT.fix_eq]
  simp only [exists_prop]

/-- The `p`-attractor of `X` in `G` (union over all ordinals `α : Ordinal.{u}`). -/
private noncomputable def attr (G : ParityGame V) (p : Player) (X : Set V) : Set V :=
  ⋃ α : Ordinal.{u}, attrStage G p X α

private theorem subset_attr (G : ParityGame V) (p : Player) (X : Set V) :
    X ⊆ attr G p X := by
  intro v hv
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  rw [attrStage_eq]
  exact Or.inl hv

private theorem mem_attr_of_own {G : ParityGame V} {p : Player} {X : Set V} {v w : V}
    (ho : G.owner v = p) (he : G.edge v w) (hw : w ∈ attr G p X) : v ∈ attr G p X := by
  rcases Set.mem_iUnion.mp hw with ⟨β, hβ⟩
  refine Set.mem_iUnion.mpr ⟨β + 1, ?_⟩
  rw [attrStage_eq]
  exact Or.inr (Or.inl ⟨ho, β, Order.lt_succ β, w, hβ, he⟩)

private theorem mem_attr_of_opp {G : ParityGame V} {p : Player} {X : Set V} {v : V}
    (ho : G.owner v ≠ p) (hall : ∀ w : V, G.edge v w → w ∈ attr G p X) : v ∈ attr G p X := by
  classical
  let β : { w : V // G.edge v w } → Ordinal.{u} :=
    fun w ↦ Classical.choose (Set.mem_iUnion.mp (hall w.1 w.2))
  have hβ : ∀ w : { w : V // G.edge v w }, w.1 ∈ attrStage G p X (β w) :=
    fun w ↦ Classical.choose_spec (Set.mem_iUnion.mp (hall w.1 w.2))
  have hbdd : BddAbove (Set.range β) := Ordinal.bddAbove_of_small
  rcases hbdd with ⟨γ, hγ⟩
  refine Set.mem_iUnion.mpr ⟨γ + 1, ?_⟩
  rw [attrStage_eq]
  refine Or.inr (Or.inr ⟨ho, fun w hw ↦ ?_⟩)
  refine ⟨β ⟨w, hw⟩, lt_of_le_of_lt (hγ ⟨⟨w, hw⟩, rfl⟩) (Order.lt_succ γ), hβ ⟨w, hw⟩⟩

/-- Trap Property 1: `p`-vertices in `(attr G p X)ᶜ` have all edges staying in `(attr G p X)ᶜ`. -/
private theorem compl_attr_closed_own {G : ParityGame V} {p : Player} {X : Set V} {v w : V}
    (hv : v ∉ attr G p X) (ho : G.owner v = p) (he : G.edge v w) : w ∉ attr G p X :=
  fun hw ↦ hv (mem_attr_of_own ho he hw)

/-- Trap Property 2: opponent vertices in `(attr G p X)ᶜ` have an edge staying in
`(attr G p X)ᶜ`. -/
private theorem compl_attr_exists_opp {G : ParityGame V} {p : Player} {X : Set V} {v : V}
    (hv : v ∉ attr G p X) (ho : G.owner v ≠ p) : ∃ w, G.edge v w ∧ w ∉ attr G p X := by
  by_contra hall
  push Not at hall
  exact hv (mem_attr_of_opp ho hall)

/-- The least ordinal rank at which `v` enters `attr G p X`. -/
private noncomputable def attrRank (G : ParityGame V) (p : Player) (X : Set V)
    (v : V) (hv : v ∈ attr G p X) : Ordinal.{u} :=
  WellFounded.min Ordinal.lt_wf { α : Ordinal.{u} | v ∈ attrStage G p X α } (Set.mem_iUnion.mp hv)

private theorem mem_attrStage_attrRank {G : ParityGame V} {p : Player} {X : Set V}
    {v : V} (hv : v ∈ attr G p X) : v ∈ attrStage G p X (attrRank G p X v hv) :=
  WellFounded.min_mem Ordinal.lt_wf { α : Ordinal.{u} | v ∈ attrStage G p X α }
    (Set.mem_iUnion.mp hv)

private theorem attrRank_le {G : ParityGame V} {p : Player} {X : Set V}
    {v : V} (hv : v ∈ attr G p X) {β : Ordinal.{u}} (hβ : v ∈ attrStage G p X β) :
    attrRank G p X v hv ≤ β :=
  WellFoundedLT.min_le (s := { α : Ordinal.{u} | v ∈ attrStage G p X α }) hβ

/-- Existence of a strictly rank-decreasing legal move from an own vertex in `attr \ X`. -/
private theorem attr_own_step {G : ParityGame V} {p : Player} {X : Set V} {v : V}
    (hv : v ∈ attr G p X) (hnx : v ∉ X) (ho : G.owner v = p) :
    ∃ (w : V) (hw : w ∈ attr G p X), G.edge v w ∧ attrRank G p X w hw < attrRank G p X v hv := by
  have hmem := mem_attrStage_attrRank hv
  rw [attrStage_eq] at hmem
  rcases hmem with hx | (⟨_, β, hβα, w, hwβ, hedge⟩ | ⟨hne, _⟩)
  · exact False.elim (hnx hx)
  · have hw : w ∈ attr G p X := Set.mem_iUnion.mpr ⟨β, hwβ⟩
    exact ⟨w, hw, hedge, lt_of_le_of_lt (attrRank_le hw hwβ) hβα⟩
  · exact False.elim (hne ho)

/-- Every legal move from an opponent vertex in `attr \ X` stays in `attr` and strictly decreases
the attractor rank. -/
private theorem attr_opp_step {G : ParityGame V} {p : Player} {X : Set V} {v w : V}
    (hv : v ∈ attr G p X) (hnx : v ∉ X) (ho : G.owner v ≠ p) (he : G.edge v w) :
    ∃ hw : w ∈ attr G p X, attrRank G p X w hw < attrRank G p X v hv := by
  have hmem := mem_attrStage_attrRank hv
  rw [attrStage_eq] at hmem
  rcases hmem with hx | (⟨heq, _⟩ | ⟨_, hall⟩)
  · exact False.elim (hnx hx)
  · exact False.elim (ho heq)
  · rcases hall w he with ⟨β, hβα, hwβ⟩
    have hw : w ∈ attr G p X := Set.mem_iUnion.mpr ⟨β, hwβ⟩
    exact ⟨hw, lt_of_le_of_lt (attrRank_le hw hwβ) hβα⟩

/-- Positional attractor strategy on `attr G p X \ X`. -/
private noncomputable def attrStrat (G : ParityGame V) (p : Player) (X : Set V) : V → V := by
  classical
  exact fun v ↦
    if h : v ∈ attr G p X ∧ v ∉ X ∧ G.owner v = p then
      Classical.choose (attr_own_step h.1 h.2.1 h.2.2)
    else v

private theorem attrStrat_spec {G : ParityGame V} {p : Player} {X : Set V} {v : V}
    (hv : v ∈ attr G p X) (hnx : v ∉ X) (ho : G.owner v = p) :
    ∃ hw : attrStrat G p X v ∈ attr G p X,
      G.edge v (attrStrat G p X v) ∧
      attrRank G p X (attrStrat G p X v) hw < attrRank G p X v hv := by
  classical
  have hcond : v ∈ attr G p X ∧ v ∉ X ∧ G.owner v = p := ⟨hv, hnx, ho⟩
  have hspec := Classical.choose_spec (attr_own_step hv hnx ho)
  have heq : attrStrat G p X v = Classical.choose (attr_own_step hv hnx ho) := by
    unfold attrStrat
    split_ifs
    rfl
  rcases hspec with ⟨hw, he, hlt⟩
  exact ⟨heq ▸ hw, heq ▸ he, by simpa [heq] using hlt⟩

/-- No infinite play conforming to `attrStrat G p X` can remain forever inside `attr G p X \ X`. -/
private theorem attr_no_inf_stay {G : ParityGame V} {p : Player} {X : Set V}
    {f : ℕ → V} (hmem : ∀ n, f n ∈ attr G p X) (hnx : ∀ n, f n ∉ X)
    (hedge : ∀ n, G.edge (f n) (f (n + 1)))
    (hconf : ∀ n, G.owner (f n) = p → f (n + 1) = attrStrat G p X (f n)) : False := by
  have hdec : ∀ n, attrRank G p X (f (n + 1)) (hmem (n + 1)) < attrRank G p X (f n) (hmem n) := by
    intro n
    by_cases ho : G.owner (f n) = p
    · rcases attrStrat_spec (hmem n) (hnx n) ho with ⟨_, _, hlt⟩
      have hfn : f (n + 1) = attrStrat G p X (f n) := hconf n ho
      simpa [hfn] using hlt
    · rcases attr_opp_step (hmem n) (hnx n) ho (hedge n) with ⟨_, hlt⟩
      exact hlt
  let S : Set Ordinal.{u} := Set.range (fun n ↦ attrRank G p X (f n) (hmem n))
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  rcases WellFounded.min_mem Ordinal.lt_wf S hne with ⟨n, hn⟩
  dsimp only at hn
  have hmin : attrRank G p X (f n) (hmem n) ≤ attrRank G p X (f (n + 1)) (hmem (n + 1)) := by
    rw [hn]
    exact WellFoundedLT.min_le (s := S) ⟨n + 1, rfl⟩
  exact not_lt_of_ge hmin (hdec n)

/-- A non-increasing sequence of ordinals must eventually stabilize. -/
private theorem exists_const_tail_of_antitone {g : ℕ → Ordinal.{u}}
    (hanti : ∀ n, g (n + 1) ≤ g n) : ∃ N : ℕ, ∀ k ≥ N, g k = g N := by
  have hne : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
  let m := WellFounded.min Ordinal.lt_wf (Set.range g) hne
  have hm_mem : m ∈ Set.range g := WellFounded.min_mem Ordinal.lt_wf (Set.range g) hne
  rcases hm_mem with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle : g k ≤ g N := by
    induction hk with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (hanti _) ih
  have hge : g N ≤ g k := by
    rw [hN]
    exact WellFoundedLT.min_le (s := Set.range g) ⟨k, rfl⟩
  exact le_antisymm hle hge

/-! ### Transfinite Zielonka Induction -/

/-- The positional winning region of player `p` in `G`. -/
def WinningRegion (G : ParityGame V) (p : Player) : Set V :=
  { v : V | ∃ (W : Set V) (σ : V → V), G.IsPosWinningOn p σ W ∧ v ∈ W }

/-- Characterization of `WinningRegion`. -/
theorem mem_winningRegion_iff (G : ParityGame V) (p : Player) (v : V) :
    v ∈ G.WinningRegion p ↔ ∃ (W : Set V) (σ : V → V), G.IsPosWinningOn p σ W ∧ v ∈ W :=
  Iff.rfl

/-- `WinningRegion G .even` and `WinningRegion G .odd` are disjoint. -/
theorem winningRegion_disjoint (G : ParityGame V) (p : Player) (v : V)
    (hp : v ∈ G.WinningRegion p) (hopp : v ∈ G.WinningRegion p.opp) : False := by
  classical
  rcases hp with ⟨W₁, σ₁, h₁, hv₁⟩
  rcases hopp with ⟨W₂, σ₂, h₂, hv₂⟩
  let f : ℕ → V := Nat.rec v (fun _ u ↦ if G.owner u = p then σ₁ u else σ₂ u)
  have hinv : ∀ n, f n ∈ W₁ ∧ f n ∈ W₂ := by
    intro n
    induction n with
    | zero => exact ⟨hv₁, hv₂⟩
    | succ n ih =>
      change (if G.owner (f n) = p then σ₁ (f n) else σ₂ (f n)) ∈ W₁ ∧
        (if G.owner (f n) = p then σ₁ (f n) else σ₂ (f n)) ∈ W₂
      by_cases ho : G.owner (f n) = p
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ho))]
        have hstep := h₁.1 (f n) ih.1 ho
        have ho' : G.owner (f n) ≠ p.opp := by rw [ho]; exact (Player.opp_ne_self p).symm
        exact ⟨hstep.2, h₂.2.1 (f n) ih.2 ho' (σ₁ (f n)) hstep.1⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ho h))]
        have ho' : G.owner (f n) = p.opp := Player.ne_iff_eq_opp.mp ho
        have hstep := h₂.1 (f n) ih.2 ho'
        exact ⟨h₁.2.1 (f n) ih.1 ho (σ₂ (f n)) hstep.1, hstep.2⟩
  have hedge : ∀ n, G.edge (f n) (f (n + 1)) := by
    intro n
    change G.edge (f n) (if G.owner (f n) = p then σ₁ (f n) else σ₂ (f n))
    by_cases ho : G.owner (f n) = p
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ho))]
      exact (h₁.1 (f n) (hinv n).1 ho).1
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ho h))]
      exact (h₂.1 (f n) (hinv n).2 (Player.ne_iff_eq_opp.mp ho)).1
  have hwin₁ : ParitySeqWins p (fun n ↦ G.prio (f n)) := by
    apply h₁.2.2 f hv₁ hedge
    intro n ho
    change (if G.owner (f n) = p then σ₁ (f n) else σ₂ (f n)) = σ₁ (f n)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ho))]
  have hwin₂ : ParitySeqWins p.opp (fun n ↦ G.prio (f n)) := by
    apply h₂.2.2 f hv₂ hedge
    intro n ho
    have hne : G.owner (f n) ≠ p := by rw [ho]; exact Player.opp_ne_self p
    change (if G.owner (f n) = p then σ₁ (f n) else σ₂ (f n)) = σ₂ (f n)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  exact hwin₁.not_opp hwin₂

/-- Transfinite Zielonka hierarchy `Z α` for maximum priority `d` (with `p = Player.ofParity d`). -/
private noncomputable def zielonkaStage (G : ParityGame V) (d : ℕ) : Ordinal.{u} → Set V :=
  WellFoundedLT.fix fun α ih ↦
    let p := Player.ofParity d
    let Zlt : Set V := ⋃ (β : Ordinal.{u}) (h : β < α), ih β h
    let A : Set V := attr G p.opp Zlt
    let T : Set V := Aᶜ
    let D : Set T := { v : T | G.prio v.1 = d }
    let B : Set T := attr (G.restrict T) p D
    let H : Set V := { v : V | ∃ hv : v ∈ T, (⟨v, hv⟩ : T) ∉ B }
    let Wopp : Set V := { v : V | ∃ hv : v ∈ H, (⟨v, hv⟩ : H) ∈ (G.restrict H).WinningRegion p.opp }
    A ∪ Wopp

private theorem zielonkaStage_eq (G : ParityGame V) (d : ℕ) (α : Ordinal.{u}) :
    zielonkaStage G d α =
      let p := Player.ofParity d
      let Zlt : Set V := ⋃ β < α, zielonkaStage G d β
      let A : Set V := attr G p.opp Zlt
      let T : Set V := Aᶜ
      let D : Set T := { v : T | G.prio v.1 = d }
      let B : Set T := attr (G.restrict T) p D
      let H : Set V := { v : V | ∃ hv : v ∈ T, (⟨v, hv⟩ : T) ∉ B }
      let Wopp : Set V :=
        { v : V | ∃ hv : v ∈ H, (⟨v, hv⟩ : H) ∈ (G.restrict H).WinningRegion p.opp }
      A ∪ Wopp := by
  unfold zielonkaStage
  rw [WellFoundedLT.fix_eq]

private theorem zielonkaStage_mono_lt (G : ParityGame V) (d : ℕ) {β α : Ordinal.{u}} (h : β < α) :
    zielonkaStage G d β ⊆ zielonkaStage G d α := by
  intro v hv
  rw [zielonkaStage_eq]
  refine Or.inl (subset_attr G (Player.ofParity d).opp _ ?_)
  exact Set.mem_iUnion₂.mpr ⟨β, h, hv⟩

/-- Any ordinal-indexed monotone family of subsets of `V : Type u` stabilizes. -/
private theorem exists_zielonka_fixpoint (G : ParityGame V) (d : ℕ) :
    ∃ α : Ordinal.{u}, zielonkaStage G d α = ⋃ β < α, zielonkaStage G d β := by
  by_contra hall
  push Not at hall
  have hstrict : ∀ α : Ordinal.{u}, ∃ v : V,
      v ∈ zielonkaStage G d α ∧ v ∉ ⋃ β < α, zielonkaStage G d β := by
    intro α
    have hsub : (⋃ β < α, zielonkaStage G d β) ⊆ zielonkaStage G d α := by
      intro v hv
      rcases Set.mem_iUnion₂.mp hv with ⟨β, hβα, hmem⟩
      exact zielonkaStage_mono_lt G d hβα hmem
    by_contra hnone
    push Not at hnone
    exact hall α (Set.Subset.antisymm hnone hsub)
  let pick : Ordinal.{u} → V := fun α ↦ Classical.choose (hstrict α)
  have hpick : ∀ α, pick α ∈ zielonkaStage G d α ∧
      pick α ∉ ⋃ β < α, zielonkaStage G d β :=
    fun α ↦ Classical.choose_spec (hstrict α)
  have hinj : Function.Injective pick := by
    intro α₁ α₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : pick α₁ ∈ ⋃ β < α₂, zielonkaStage G d β :=
        Set.mem_iUnion₂.mpr ⟨α₁, hlt, (hpick α₁).1⟩
      rw [heq] at hmem
      exact (hpick α₂).2 hmem
    · have hmem : pick α₂ ∈ ⋃ β < α₁, zielonkaStage G d β :=
        Set.mem_iUnion₂.mpr ⟨α₂, hgt, (hpick α₂).1⟩
      rw [← heq] at hmem
      exact (hpick α₁).2 hmem
  have : Small.{u} Ordinal.{u} := small_of_injective hinj
  exact not_small_ordinal.{u, u} this

/-- **Zielonka's Positional Determinacy Theorem** for parity games over arbitrary arenas
`V : Type u` with bounded priorities `∀ v, G.prio v < n`. -/
theorem positional_determinacy :
    ∀ (n : ℕ) {V : Type u} (G : ParityGame V), (∀ v : V, G.prio v < n) →
      ∃ (W₀ W₁ : Set V) (σ₀ σ₁ : V → V),
        (∀ v : V, v ∈ W₀ ∨ v ∈ W₁) ∧
        G.IsPosWinningOn .even σ₀ W₀ ∧
        G.IsPosWinningOn .odd σ₁ W₁ := by
  intro n
  induction n with
  | zero =>
    intro V G hbd
    have hempty : ∀ v : V, False := fun v ↦ Nat.not_lt_zero (G.prio v) (hbd v)
    refine ⟨∅, ∅, id, id, fun v ↦ False.elim (hempty v), ?_, ?_⟩
    · exact ⟨fun v hv ↦ False.elim hv, fun v hv ↦ False.elim hv, fun f hf ↦ False.elim hf⟩
    · exact ⟨fun v hv ↦ False.elim hv, fun v hv ↦ False.elim hv, fun f hf ↦ False.elim hf⟩
  | succ d ih =>
    intro V G hbd
    classical
    let p := Player.ofParity d
    -- Helper: at any ordinal `β`, the subgame `G|_{H β}` has all priorities `< d`, so IH yields
    -- uniform positional winning strategies on `W_p` and `W_{p.opp}` partitioning `H β`.
    let Zlt : Ordinal.{u} → Set V := fun β ↦ ⋃ γ < β, zielonkaStage G d γ
    let A : Ordinal.{u} → Set V := fun β ↦ attr G p.opp (Zlt β)
    let T : Ordinal.{u} → Set V := fun β ↦ (A β)ᶜ
    let D : ∀ β : Ordinal.{u}, Set (T β) := fun β ↦ { v : T β | G.prio v.1 = d }
    let B : ∀ β : Ordinal.{u}, Set (T β) := fun β ↦ attr (G.restrict (T β)) p (D β)
    let H : Ordinal.{u} → Set V := fun β ↦ { v : V | ∃ hv : v ∈ T β, (⟨v, hv⟩ : T β) ∉ B β }
    have hH_lt : ∀ (β : Ordinal.{u}) (v : H β), (G.restrict (H β)).prio v < d := by
      intro β ⟨v, hvT, hvnotB⟩
      have hle : G.prio v ≤ d := Nat.lt_succ_iff.mp (hbd v)
      have hne : G.prio v ≠ d := by
        intro heq
        exact hvnotB (subset_attr (G.restrict (T β)) p (D β) heq)
      exact Nat.lt_of_le_of_ne hle hne
    -- Extract IH uniform decomposition on `G.restrict (H β)`, oriented to `(p, p.opp)`.
    have hIH_oriented : ∀ β : Ordinal.{u},
        ∃ (Wp Wopp : Set (H β)) (σp σopp : H β → H β),
          (∀ v : H β, v ∈ Wp ∨ v ∈ Wopp) ∧
          (G.restrict (H β)).IsPosWinningOn p σp Wp ∧
          (G.restrict (H β)).IsPosWinningOn p.opp σopp Wopp := by
      intro β
      rcases ih (G.restrict (H β)) (hH_lt β) with ⟨W₀, W₁, σ₀, σ₁, hcov, h0, h1⟩
      cases hp : p with
      | even =>
        refine ⟨W₀, W₁, σ₀, σ₁, hcov, h0, ?_⟩
        simpa [Player.opp_even] using h1
      | odd =>
        refine ⟨W₁, W₀, σ₁, σ₀, fun v ↦ (hcov v).symm, h1, ?_⟩
        simpa [Player.opp_odd] using h0
    let WpH : ∀ β : Ordinal.{u}, Set (H β) := fun β ↦ Classical.choose (hIH_oriented β)
    let WoppH : ∀ β : Ordinal.{u}, Set (H β) :=
      fun β ↦ Classical.choose (Classical.choose_spec (hIH_oriented β))
    let σpH : ∀ β : Ordinal.{u}, H β → H β :=
      fun β ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hIH_oriented β)))
    let σoppH : ∀ β : Ordinal.{u}, H β → H β := fun β ↦
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hIH_oriented β))))
    have hIH_spec : ∀ β : Ordinal.{u},
        (∀ v : H β, v ∈ WpH β ∨ v ∈ WoppH β) ∧
        (G.restrict (H β)).IsPosWinningOn p (σpH β) (WpH β) ∧
        (G.restrict (H β)).IsPosWinningOn p.opp (σoppH β) (WoppH β) := fun β ↦
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hIH_oriented β))))
    have hWoppH_eq_reg : ∀ (β : Ordinal.{u}) (v : H β),
        v ∈ WoppH β ↔ v ∈ (G.restrict (H β)).WinningRegion p.opp := by
      intro β v
      constructor
      · intro hv
        exact ⟨WoppH β, σoppH β, (hIH_spec β).2.2, hv⟩
      · intro hv
        rcases (hIH_spec β).1 v with hvp | hvopp
        · exact False.elim (winningRegion_disjoint (G.restrict (H β)) p v
            ⟨WpH β, σpH β, (hIH_spec β).2.1, hvp⟩ hv)
        · exact hvopp
    -- Stabilize the Zielonka sequence at `α*`.
    rcases exists_zielonka_fixpoint G d with ⟨αs, hαs⟩
    let Zstar : Set V := zielonkaStage G d αs
    have hZstar_eq_A : A αs = Zstar := by
      apply Set.Subset.antisymm
      · intro v hv
        change v ∈ zielonkaStage G d αs
        rw [zielonkaStage_eq]
        exact Or.inl hv
      · intro v hv
        change v ∈ zielonkaStage G d αs at hv
        rw [hαs] at hv
        exact subset_attr G p.opp (Zlt αs) hv
    have hWopp_empty : ∀ v : H αs, v ∉ WoppH αs := by
      intro ⟨v, hvT, hvnotB⟩ hvW
      have hvReg : (⟨v, hvT, hvnotB⟩ : H αs) ∈ (G.restrict (H αs)).WinningRegion p.opp :=
        (hWoppH_eq_reg αs ⟨v, hvT, hvnotB⟩).mp hvW
      have hvZ : v ∈ Zstar := by
        change v ∈ zielonkaStage G d αs
        rw [zielonkaStage_eq]
        exact Or.inr ⟨⟨hvT, hvnotB⟩, hvReg⟩
      have hvA : v ∈ A αs := hZstar_eq_A.symm ▸ hvZ
      exact hvT hvA
    have hWp_all : ∀ v : H αs, v ∈ WpH αs := fun v ↦
      (hIH_spec αs).1 v |>.elim id (fun h ↦ False.elim (hWopp_empty v h))
    -- Part 1: Build positional winning strategy `σp` for `p` on `T αs = Zstarᶜ`.
    let σp : V → V := fun v ↦
      if hvT : v ∈ T αs then
        if hvB : (⟨v, hvT⟩ : T αs) ∈ B αs then
          if hD : (⟨v, hvT⟩ : T αs) ∈ D αs then
            if ho : G.owner v = p then
              Classical.choose
                (compl_attr_exists_opp hvT (by rw [ho]; exact (Player.opp_ne_self p).symm))
            else v
          else
            (attrStrat (G.restrict (T αs)) p (D αs) ⟨v, hvT⟩).1
        else
          (σpH αs ⟨v, hvT, hvB⟩).1
      else v
    have hσp_win : G.IsPosWinningOn p σp (T αs) := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hvT ho
        by_cases hvB : (⟨v, hvT⟩ : T αs) ∈ B αs
        · by_cases hD : (⟨v, hvT⟩ : T αs) ∈ D αs
          · have heq : σp v = Classical.choose
                (compl_attr_exists_opp hvT (by rw [ho]; exact (Player.opp_ne_self p).symm)) := by
              dsimp only [σp]
              simp only [hvT, hvB, hD, ho, ↓reduceDIte]
            have hspec := Classical.choose_spec
              (compl_attr_exists_opp hvT (by rw [ho]; exact (Player.opp_ne_self p).symm))
            exact ⟨heq ▸ hspec.1, heq ▸ hspec.2⟩
          · have heq : σp v = (attrStrat (G.restrict (T αs)) p (D αs) ⟨v, hvT⟩).1 := by
              dsimp only [σp]
              simp only [hvT, hvB, hD, ↓reduceDIte]
            rcases attrStrat_spec (G := G.restrict (T αs)) (p := p) (X := D αs)
                hvB hD ho with ⟨_, hedge, _⟩
            exact ⟨heq ▸ hedge, heq ▸ (attrStrat (G.restrict (T αs)) p (D αs) ⟨v, hvT⟩).2⟩
        · have heq : σp v = (σpH αs ⟨v, hvT, hvB⟩).1 := by
            dsimp only [σp]
            simp only [hvT, hvB, ↓reduceDIte]
          have hstep := (hIH_spec αs).2.1.1 ⟨v, hvT, hvB⟩ (hWp_all ⟨v, hvT, hvB⟩) ho
          exact ⟨heq ▸ hstep.1, heq ▸ (σpH αs ⟨v, hvT, hvB⟩).2.1⟩
      · intro v hvT ho w hw
        have ho' : G.owner v = p.opp := Player.ne_iff_eq_opp.mp ho
        exact compl_attr_closed_own hvT ho' hw
      · intro f hf0 hedge hconf
        have hfT : ∀ k, f k ∈ T αs := by
          intro k
          induction k with
          | zero => exact hf0
          | succ k ihk =>
            by_cases ho : G.owner (f k) = p
            · rw [hconf k ho]
              by_cases hvB : (⟨f k, ihk⟩ : T αs) ∈ B αs
              · by_cases hD : (⟨f k, ihk⟩ : T αs) ∈ D αs
                · have heq : σp (f k) = Classical.choose
                      (compl_attr_exists_opp ihk
                        (by rw [ho]; exact (Player.opp_ne_self p).symm)) := by
                    dsimp only [σp]
                    simp only [ihk, hvB, hD, ho, ↓reduceDIte]
                  exact heq ▸ (Classical.choose_spec (compl_attr_exists_opp ihk
                    (by rw [ho]; exact (Player.opp_ne_self p).symm))).2
                · have heq : σp (f k) = (attrStrat (G.restrict (T αs)) p (D αs) ⟨f k, ihk⟩).1 := by
                    dsimp only [σp]
                    simp only [ihk, hvB, hD, ↓reduceDIte]
                  exact heq ▸ (attrStrat (G.restrict (T αs)) p (D αs) ⟨f k, ihk⟩).2
              · have heq : σp (f k) = (σpH αs ⟨f k, ihk, hvB⟩).1 := by
                  dsimp only [σp]
                  simp only [ihk, hvB, ↓reduceDIte]
                exact heq ▸ (σpH αs ⟨f k, ihk, hvB⟩).2.1
            · exact compl_attr_closed_own ihk (Player.ne_iff_eq_opp.mp ho) (hedge k)
        by_cases hinfD : ∀ N, ∃ k ≥ N, G.prio (f k) = d
        · exact ⟨d, ⟨hinfD, 0, fun k _ ↦ Nat.lt_succ_iff.mp (hbd (f k))⟩, rfl⟩
        · push Not at hinfD
          rcases hinfD with ⟨N₀, hN₀⟩
          have hnotB : ∀ k ≥ N₀, (⟨f k, hfT k⟩ : T αs) ∉ B αs := by
            intro k hk hkB
            let g : ℕ → T αs := fun m ↦ ⟨f (k + m), hfT (k + m)⟩
            have hgnotD : ∀ m, g m ∉ D αs := fun m hm ↦
              hN₀ (k + m) (Nat.le_trans hk (Nat.le_add_right k m)) hm
            have hgEdge : ∀ m, (G.restrict (T αs)).edge (g m) (g (m + 1)) := fun m ↦ by
              simpa [g, Nat.add_assoc] using hedge (k + m)
            have hgB : ∀ m, g m ∈ B αs := by
              intro m
              induction m with
              | zero => exact hkB
              | succ m ihm =>
                by_cases ho : (G.restrict (T αs)).owner (g m) = p
                · have hstep : f (k + (m + 1)) = σp (f (k + m)) := hconf (k + m) ho
                  have hσeq : σp (f (k + m)) =
                      (attrStrat (G.restrict (T αs)) p (D αs) (g m)).1 := by
                    dsimp only [σp]
                    split_ifs
                    · exact absurd ‹_› (hgnotD m)
                    · exact absurd ‹_› (hgnotD m)
                    · rfl
                    · exact absurd (hfT (k + m)) ‹_›
                  rcases attrStrat_spec (G := G.restrict (T αs)) (p := p) (X := D αs)
                      ihm (hgnotD m) ho with ⟨hw, _, _⟩
                  have hgeq : g (m + 1) = attrStrat (G.restrict (T αs)) p (D αs) (g m) := by
                    apply Subtype.ext
                    exact hstep.trans hσeq
                  exact hgeq ▸ hw
                · rcases attr_opp_step (G := G.restrict (T αs)) (p := p) (X := D αs)
                      ihm (hgnotD m) ho (hgEdge m) with ⟨hw, _⟩
                  exact hw
            have hgconf : ∀ m, (G.restrict (T αs)).owner (g m) = p →
                g (m + 1) = attrStrat (G.restrict (T αs)) p (D αs) (g m) := by
              intro m ho
              apply Subtype.ext
              have hstep : f (k + (m + 1)) = σp (f (k + m)) := hconf (k + m) ho
              have hσeq : σp (f (k + m)) =
                  (attrStrat (G.restrict (T αs)) p (D αs) (g m)).1 := by
                dsimp only [σp]
                split_ifs
                · exact absurd ‹_› (hgnotD m)
                · exact absurd ‹_› (hgnotD m)
                · rfl
                · exact absurd (hgB m) ‹_›
                · exact absurd (hfT (k + m)) ‹_›
              exact hstep.trans hσeq
            exact attr_no_inf_stay hgB hgnotD hgEdge hgconf
          let gH : ℕ → H αs :=
            fun m ↦ ⟨f (m + N₀), hfT (m + N₀), hnotB (m + N₀) (Nat.le_add_left N₀ m)⟩
          have hgH_edge : ∀ m, (G.restrict (H αs)).edge (gH m) (gH (m + 1)) := fun m ↦ by
            simpa [gH, Nat.add_right_comm] using hedge (m + N₀)
          have hgH_win : ParitySeqWins p (fun m ↦ (G.restrict (H αs)).prio (gH m)) := by
            apply (hIH_spec αs).2.1.2.2 gH (hWp_all (gH 0)) hgH_edge
            intro m ho
            apply Subtype.ext
            have hstep : f (m + 1 + N₀) = σp (f (m + N₀)) := by
              have hidx : m + 1 + N₀ = m + N₀ + 1 := by omega
              rw [hidx]
              exact hconf (m + N₀) ho
            have hσeq : σp (f (m + N₀)) = (σpH αs (gH m)).1 := by
              dsimp only [σp]
              split_ifs
              · exact absurd ‹_› (hnotB (m + N₀) (Nat.le_add_left N₀ m))
              · exact absurd ‹_› (hnotB (m + N₀) (Nat.le_add_left N₀ m))
              · exact absurd ‹_› (hnotB (m + N₀) (Nat.le_add_left N₀ m))
              · rfl
              · exact absurd (hfT (m + N₀)) ‹_›
            exact hstep.trans hσeq
          exact (paritySeqWins_shift_iff p (fun k ↦ G.prio (f k)) N₀).mp hgH_win
    -- Part 2: Build positional winning strategy `σopp` for `p.opp` on `Zstar = ⋃ β < αs, Z β`.
    have hZstar_mem_exists :
        ∀ v ∈ Zstar, ({ β : Ordinal.{u} | v ∈ zielonkaStage G d β }).Nonempty :=
      fun v hv ↦ ⟨αs, hv⟩
    let minStage : ∀ v ∈ Zstar, Ordinal.{u} :=
      fun v hv ↦ WellFounded.min Ordinal.lt_wf _ (hZstar_mem_exists v hv)
    have hmin_mem : ∀ (v : V) (hv : v ∈ Zstar), v ∈ zielonkaStage G d (minStage v hv) :=
      fun v hv ↦ WellFounded.min_mem Ordinal.lt_wf _ (hZstar_mem_exists v hv)
    have hmin_le : ∀ (v : V) (hv : v ∈ Zstar) (β : Ordinal.{u}),
        v ∈ zielonkaStage G d β → minStage v hv ≤ β :=
      fun v hv _ hβ ↦
        WellFoundedLT.min_le (s := { γ : Ordinal.{u} | v ∈ zielonkaStage G d γ }) hβ
    have hmin_not_lt : ∀ (v : V) (hv : v ∈ Zstar), v ∉ Zlt (minStage v hv) := by
      intro v hv hlt
      rcases Set.mem_iUnion₂.mp hlt with ⟨γ, hγ, hvγ⟩
      exact not_lt_of_ge (hmin_le v hv γ hvγ) hγ
    have hmin_decomp : ∀ (v : V) (hv : v ∈ Zstar),
        v ∈ A (minStage v hv) ∨
        ∃ (hvH : v ∈ H (minStage v hv)),
          (⟨v, hvH⟩ : H (minStage v hv)) ∈ WoppH (minStage v hv) := by
      intro v hv
      have hm := hmin_mem v hv
      rw [zielonkaStage_eq] at hm
      rcases hm with hA | ⟨hvH, hvReg⟩
      · exact Or.inl hA
      · exact Or.inr ⟨hvH, (hWoppH_eq_reg (minStage v hv) ⟨v, hvH⟩).mpr hvReg⟩
    have hmin_le_αs : ∀ (v : V) (hv : v ∈ Zstar), minStage v hv ≤ αs :=
      fun v hv ↦ hmin_le v hv αs hv
    have hZ_sub_Zstar : ∀ (β : Ordinal.{u}), β ≤ αs → zielonkaStage G d β ⊆ Zstar := by
      intro β hβ v hv
      rcases eq_or_lt_of_le hβ with rfl | hlt
      · exact hv
      · exact zielonkaStage_mono_lt G d hlt hv
    let σopp : V → V := fun v ↦
      if hv : v ∈ Zstar then
        let β := minStage v hv
        if hA : v ∈ A β then
          attrStrat G p.opp (Zlt β) v
        else
          if hvH : v ∈ H β then
            (σoppH β ⟨v, hvH⟩).1
          else v
      else v
    have hσopp_step_own : ∀ (v : V) (hv : v ∈ Zstar), G.owner v = p.opp →
        G.edge v (σopp v) ∧ ∃ hw : σopp v ∈ Zstar, minStage (σopp v) hw ≤ minStage v hv := by
      intro v hv ho
      let β := minStage v hv
      have hβle : β ≤ αs := hmin_le_αs v hv
      by_cases hA : v ∈ A β
      · have heq : σopp v = attrStrat G p.opp (Zlt β) v := by
          dsimp only [σopp]
          split_ifs
          rfl
        rcases attrStrat_spec hA (hmin_not_lt v hv) ho with ⟨hwA, hedge, _⟩
        have hwZβ : attrStrat G p.opp (Zlt β) v ∈ zielonkaStage G d β := by
          rw [zielonkaStage_eq]
          exact Or.inl hwA
        have hwZ : σopp v ∈ Zstar := heq ▸ hZ_sub_Zstar β hβle hwZβ
        exact ⟨heq ▸ hedge, hwZ, hmin_le _ hwZ β (heq ▸ hwZβ)⟩
      · rcases hmin_decomp v hv with hA' | ⟨hvH, hvW⟩
        · exact False.elim (hA hA')
        · have heq : σopp v = (σoppH β ⟨v, hvH⟩).1 := by
            dsimp only [σopp]
            split_ifs
            rfl
          have hstep := (hIH_spec β).2.2.1 ⟨v, hvH⟩ hvW ho
          have hwReg : σoppH β ⟨v, hvH⟩ ∈ (G.restrict (H β)).WinningRegion p.opp :=
            (hWoppH_eq_reg β _).mp hstep.2
          have hwZβ : (σoppH β ⟨v, hvH⟩).1 ∈ zielonkaStage G d β := by
            rw [zielonkaStage_eq]
            exact Or.inr ⟨(σoppH β ⟨v, hvH⟩).2, hwReg⟩
          have hwZ : σopp v ∈ Zstar := heq ▸ hZ_sub_Zstar β hβle hwZβ
          exact ⟨heq ▸ hstep.1, hwZ, hmin_le _ hwZ β (heq ▸ hwZβ)⟩
    have hσopp_step_opp : ∀ (v : V) (hv : v ∈ Zstar), G.owner v ≠ p.opp →
        ∀ w : V, G.edge v w → ∃ hw : w ∈ Zstar, minStage w hw ≤ minStage v hv := by
      intro v hv ho w hedge
      let β := minStage v hv
      have hβle : β ≤ αs := hmin_le_αs v hv
      have hop : G.owner v = p := by
        have := Player.ne_iff_eq_opp.mp ho
        simpa using this
      by_cases hA : v ∈ A β
      · rcases attr_opp_step hA (hmin_not_lt v hv) ho hedge with ⟨hwA, _⟩
        have hwZβ : w ∈ zielonkaStage G d β := by
          rw [zielonkaStage_eq]
          exact Or.inl hwA
        have hwZ : w ∈ Zstar := hZ_sub_Zstar β hβle hwZβ
        exact ⟨hwZ, hmin_le w hwZ β hwZβ⟩
      · rcases hmin_decomp v hv with hA' | ⟨hvH, hvW⟩
        · exact False.elim (hA hA')
        · by_cases hwA : w ∈ A β
          · have hwZβ : w ∈ zielonkaStage G d β := by
              rw [zielonkaStage_eq]
              exact Or.inl hwA
            have hwZ : w ∈ Zstar := hZ_sub_Zstar β hβle hwZβ
            exact ⟨hwZ, hmin_le w hwZ β hwZβ⟩
          · have hwT : w ∈ T β := hwA
            have hwnotB : (⟨w, hwT⟩ : T β) ∉ B β := by
              intro hwB
              have hvB : (⟨v, hvH.1⟩ : T β) ∈ B β :=
                mem_attr_of_own (G := G.restrict (T β)) (p := p) (X := D β) (w := ⟨w, hwT⟩)
                  hop ((restrict_edge G (T β) ⟨v, hvH.1⟩ ⟨w, hwT⟩).mpr hedge) hwB
              exact hvH.2 hvB
            have hwH : w ∈ H β := ⟨hwT, hwnotB⟩
            have hwW : (⟨w, hwH⟩ : H β) ∈ WoppH β :=
              (hIH_spec β).2.2.2.1 ⟨v, hvH⟩ hvW ho ⟨w, hwH⟩ hedge
            have hwReg : (⟨w, hwH⟩ : H β) ∈ (G.restrict (H β)).WinningRegion p.opp :=
              (hWoppH_eq_reg β ⟨w, hwH⟩).mp hwW
            have hwZβ : w ∈ zielonkaStage G d β := by
              rw [zielonkaStage_eq]
              exact Or.inr ⟨hwH, hwReg⟩
            have hwZ : w ∈ Zstar := hZ_sub_Zstar β hβle hwZβ
            exact ⟨hwZ, hmin_le w hwZ β hwZβ⟩
    have hσopp_win : G.IsPosWinningOn p.opp σopp Zstar := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hv ho
        rcases hσopp_step_own v hv ho with ⟨he, hw, _⟩
        exact ⟨he, hw⟩
      · intro v hv ho w hedge
        rcases hσopp_step_opp v hv ho w hedge with ⟨hw, _⟩
        exact hw
      · intro f hf0 hedge hconf
        have hfZ : ∀ k, f k ∈ Zstar := by
          intro k
          induction k with
          | zero => exact hf0
          | succ k ihk =>
            by_cases ho : G.owner (f k) = p.opp
            · rw [hconf k ho]
              exact (hσopp_step_own (f k) ihk ho).2.1
            · exact (hσopp_step_opp (f k) ihk ho (f (k + 1)) (hedge k)).1
        have hanti : ∀ k, minStage (f (k + 1)) (hfZ (k + 1)) ≤ minStage (f k) (hfZ k) := by
          intro k
          by_cases ho : G.owner (f k) = p.opp
          · have hstep := hconf k ho
            rcases hσopp_step_own (f k) (hfZ k) ho with ⟨_, hw, hle⟩
            simpa [hstep] using hle
          · exact (hσopp_step_opp (f k) (hfZ k) ho (f (k + 1)) (hedge k)).2
        rcases exists_const_tail_of_antitone hanti with ⟨N₀, hN₀⟩
        let βs := minStage (f N₀) (hfZ N₀)
        have hnotA : ∀ k ≥ N₀, f k ∉ A βs := by
          intro k hk hkA
          let g : ℕ → V := fun m ↦ f (k + m)
          have hgβ : ∀ m, minStage (g m) (hfZ (k + m)) = βs :=
            fun m ↦ hN₀ (k + m) (Nat.le_trans hk (Nat.le_add_right k m))
          have hgnotZlt : ∀ m, g m ∉ Zlt βs := by
            intro m hm
            have := hmin_not_lt (g m) (hfZ (k + m))
            rw [hgβ m] at this
            exact this hm
          have hgA : ∀ m, g m ∈ A βs := by
            intro m
            induction m with
            | zero => exact hkA
            | succ m ihm =>
              by_cases ho : G.owner (g m) = p.opp
              · have hstep : g (m + 1) = σopp (g m) := by
                  simpa [g, Nat.add_assoc] using hconf (k + m) ho
                have hσeq : σopp (g m) = attrStrat G p.opp (Zlt βs) (g m) := by
                  dsimp only [σopp]
                  split_ifs with h1 h2
                  · rw [hgβ m]
                  · exact absurd (hgβ m ▸ ihm) h2
                  · exact absurd (hgβ m ▸ ihm) h2
                  · exact absurd (hfZ (k + m)) h1
                rcases attrStrat_spec ihm (hgnotZlt m) ho with ⟨hw, _, _⟩
                have hgeq : g (m + 1) = attrStrat G p.opp (Zlt βs) (g m) := hstep.trans hσeq
                exact hgeq.symm ▸ hw
              · rcases attr_opp_step ihm (hgnotZlt m) ho (hedge (k + m)) with ⟨hw, _⟩
                exact hw
          have hgconf : ∀ m, G.owner (g m) = p.opp →
              g (m + 1) = attrStrat G p.opp (Zlt βs) (g m) := by
            intro m ho
            have hstep : g (m + 1) = σopp (g m) := by
              simpa [g, Nat.add_assoc] using hconf (k + m) ho
            have hσeq : σopp (g m) = attrStrat G p.opp (Zlt βs) (g m) := by
              dsimp only [σopp]
              split_ifs with h1 h2
              · rw [hgβ m]
              · exact absurd (hgβ m ▸ hgA m) h2
              · exact absurd (hgβ m ▸ hgA m) h2
              · exact absurd (hfZ (k + m)) h1
            exact hstep.trans hσeq
          exact attr_no_inf_stay hgA hgnotZlt (fun m ↦ hedge (k + m)) hgconf
        have htailH : ∀ m, ∃ hvH : f (m + N₀) ∈ H βs, (⟨f (m + N₀), hvH⟩ : H βs) ∈ WoppH βs := by
          intro m
          have hβm : minStage (f (m + N₀)) (hfZ (m + N₀)) = βs :=
            hN₀ (m + N₀) (Nat.le_add_left N₀ m)
          have hdec_m := hmin_decomp (f (m + N₀)) (hfZ (m + N₀))
          rw [hβm] at hdec_m
          rcases hdec_m with hA' | ⟨hvH, hvW⟩
          · exact False.elim (hnotA (m + N₀) (Nat.le_add_left N₀ m) hA')
          · exact ⟨hvH, hvW⟩
        have hσoppH_congr : ∀ {β₁ β₂ : Ordinal.{u}} (_ : β₁ = β₂) (v : V)
            (h₁ : v ∈ H β₁) (h₂ : v ∈ H β₂), (σoppH β₁ ⟨v, h₁⟩).1 = (σoppH β₂ ⟨v, h₂⟩).1 := by
          rintro β _ rfl v h₁ h₂
          rfl
        let gH : ℕ → H βs := fun m ↦ ⟨f (m + N₀), (htailH m).1⟩
        have hgH_edge : ∀ m, (G.restrict (H βs)).edge (gH m) (gH (m + 1)) := fun m ↦ by
          simpa [gH, Nat.add_right_comm] using hedge (m + N₀)
        have hgH_win : ParitySeqWins p.opp (fun m ↦ (G.restrict (H βs)).prio (gH m)) := by
          apply (hIH_spec βs).2.2.2.2 gH (htailH 0).2 hgH_edge
          intro m ho
          apply Subtype.ext
          have hstep : f (m + 1 + N₀) = σopp (f (m + N₀)) := by
            have hidx : m + 1 + N₀ = m + N₀ + 1 := by omega
            rw [hidx]
            exact hconf (m + N₀) ho
          have hβm : minStage (f (m + N₀)) (hfZ (m + N₀)) = βs :=
            hN₀ (m + N₀) (Nat.le_add_left N₀ m)
          have hσeq : σopp (f (m + N₀)) = (σoppH βs (gH m)).1 := by
            dsimp only [σopp]
            split_ifs with h1 h2 h3
            · rw [hβm] at h2
              exact absurd h2 (hnotA (m + N₀) (Nat.le_add_left N₀ m))
            · exact hσoppH_congr hβm (f (m + N₀)) h3 (htailH m).1
            · rw [hβm] at h3
              exact absurd (htailH m).1 h3
            · exact absurd (hfZ (m + N₀)) h1
          exact hstep.trans hσeq
        exact (paritySeqWins_shift_iff p.opp (fun k ↦ G.prio (f k)) N₀).mp hgH_win
    -- Combine `T αs` (won by `p`) and `Zstar` (won by `p.opp`) oriented to `(.even, .odd)`.
    have hcov : ∀ v : V, v ∈ T αs ∨ v ∈ Zstar := by
      intro v
      by_cases hv : v ∈ A αs
      · exact Or.inr (hZstar_eq_A ▸ hv)
      · exact Or.inl hv
    cases hp : p with
    | even =>
      refine ⟨T αs, Zstar, σp, σopp, hcov, ?_, ?_⟩
      · simpa [hp] using hσp_win
      · simpa [hp] using hσopp_win
    | odd =>
      refine ⟨Zstar, T αs, σopp, σp, fun v ↦ (hcov v).symm, ?_, ?_⟩
      · simpa [hp] using hσopp_win
      · simpa [hp] using hσp_win

/-- If player `p` has a history-dependent winning strategy from `v₀` in a bounded-priority parity
game, then `p` has a positional winning strategy on a closed region containing `v₀`. -/
theorem exists_posWinning_of_histWinning {G : ParityGame V} {n : ℕ} (hbd : ∀ v : V, G.prio v < n)
    {p : Player} {τ : List V → V} {v₀ : V} (hτ : G.IsHistWinningFrom p τ v₀) :
    ∃ (W : Set V) (σ : V → V), G.IsPosWinningOn p σ W ∧ v₀ ∈ W := by
  rcases positional_determinacy n G hbd with ⟨W₀, W₁, σ₀, σ₁, hcov, h0, h1⟩
  cases p with
  | even =>
    rcases hcov v₀ with hv | hv
    · exact ⟨W₀, σ₀, h0, hv⟩
    · exact False.elim (not_posWinning_opp_of_histWinning hτ h1 hv)
  | odd =>
    rcases hcov v₀ with hv | hv
    · exact False.elim (not_posWinning_opp_of_histWinning hτ h0 hv)
    · exact ⟨W₁, σ₁, h1, hv⟩

end ParityGame

end Papers.arxiv_1804_06667
