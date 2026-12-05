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

public import Papers.arxiv_1804_06667.ParityGames
public import Papers.arxiv_1804_06667.Trees
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Nondeterministic Parity Tree Automata and Rabin's Basis Theorem

Formalizes nondeterministic parity tree automata (Definition `def:npa`, Bojańczyk and Klin,
`arXiv:1804.06667`, Section 2), runs, the parity acceptance condition, regular tree languages,
and Rabin's Basis Theorem: every non-empty regular tree language contains a regular tree
(proved unconditionally under standard Lean axioms via the emptiness parity game and Zielonka's
positional determinacy theorem from `ParityGames.lean`).

## Main definitions

* `ParityTreeAutomaton` : nondeterministic parity tree automaton over a finite ranked alphabet
  (Definition `def:npa`).
* `ParityTreeAutomaton.Run`, `ParityTreeAutomaton.Run.IsParity` : automaton runs and the parity
  condition on all infinite branches.
* `ParityTreeAutomaton.Accepts`, `ParityTreeAutomaton.language` : acceptance and recognized tree
  language.
* `IsRegularTreeLanguage` : tree languages recognized by some `ParityTreeAutomaton`.

## Main results

* `regular_nonempty_contains_regular_tree` : Rabin's Basis Theorem — every non-empty regular tree
  language contains a regular tree (`RankedTree.IsRegularTree`).
-/

public section

namespace Papers.arxiv_1804_06667

universe u

/-- A nondeterministic parity tree automaton over a finite ranked alphabet `S`
(Definition `def:npa`, `main.tex:149-160`). -/
structure ParityTreeAutomaton (S : ℕ → Type u) : Type (u + 1) where
  /-- The input alphabet `S` is a finite ranked set. -/
  finite_alphabet : IsFiniteRanked S
  /-- The finite set of states `Q`. -/
  State : Type u
  /-- Finiteness of `State`. -/
  finite_state : Finite State
  /-- The chosen initial state `q₀ ∈ Q`. -/
  init : State
  /-- Parity value assigned to each state. -/
  prio : State → ℕ
  /-- For every letter `σ ∈ S_k`, the transition relation `δ_σ ⊆ Q × Q^k`. -/
  trans : ∀ {k : ℕ}, S k → State → (Fin k → State) → Prop

namespace ParityTreeAutomaton

variable {S : ℕ → Type u}

/-- A run of an automaton `A` on a tree `t : RankedTree S` labels every node by a state respecting
the transition relation at every node of `t`. -/
structure Run (A : ParityTreeAutomaton S) (t : RankedTree S) : Type u where
  /-- State assigned to each node path. -/
  state : List ℕ → A.State
  /-- Local transition validity at every node of `t`. -/
  valid : ∀ (u : List ℕ) (k : ℕ) (σ : S k),
    t.label u = some ⟨k, σ⟩ →
    A.trans σ (state u) (fun i : Fin k ↦ state (u ++ [i.1]))

/-- A run satisfies the parity condition if on every infinite branch of `t`, the maximal parity
value seen infinitely often is even. -/
def Run.IsParity {A : ParityTreeAutomaton S} {t : RankedTree S} (ρ : A.Run t) : Prop :=
  ∀ b : ℕ → ℕ, t.IsInfBranch b →
    ParitySeqWins .even (fun n ↦ A.prio (ρ.state (RankedTree.branchPrefix b n)))

/-- Characterization of `Run.IsParity`. -/
theorem Run.isParity_iff {A : ParityTreeAutomaton S} {t : RankedTree S} (ρ : A.Run t) :
    ρ.IsParity ↔
      ∀ b : ℕ → ℕ, t.IsInfBranch b →
        ParitySeqWins .even (fun n ↦ A.prio (ρ.state (RankedTree.branchPrefix b n))) :=
  Iff.rfl

/-- A tree `t` is accepted by `A` if there exists a parity run on `t` with initial state at the
root. -/
def Accepts (A : ParityTreeAutomaton S) (t : RankedTree S) : Prop :=
  ∃ ρ : A.Run t, ρ.state [] = A.init ∧ ρ.IsParity

/-- Characterization of `Accepts`. -/
theorem accepts_iff (A : ParityTreeAutomaton S) (t : RankedTree S) :
    A.Accepts t ↔ ∃ ρ : A.Run t, ρ.state [] = A.init ∧ ρ.IsParity :=
  Iff.rfl

/-- The tree language recognized by `A`. -/
def language (A : ParityTreeAutomaton S) : Set (RankedTree S) :=
  { t : RankedTree S | A.Accepts t }

/-- Membership in `A.language`. -/
theorem mem_language_iff (A : ParityTreeAutomaton S) (t : RankedTree S) :
    t ∈ A.language ↔ A.Accepts t :=
  Iff.rfl

/-- Priorities of states in a finite-state parity tree automaton are uniformly bounded. -/
theorem exists_prio_lt (A : ParityTreeAutomaton S) : ∃ N : ℕ, ∀ q : A.State, A.prio q < N := by
  classical
  have : Finite A.State := A.finite_state
  let _ : Fintype A.State := Fintype.ofFinite A.State
  refine ⟨(Finset.univ.image A.prio).sup id + 1, fun q ↦ ?_⟩
  have hle : A.prio q ≤ (Finset.univ.image A.prio).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem A.prio (Finset.mem_univ q))
  exact Nat.lt_succ_of_le hle

/-! ### Emptiness Parity Game and Rabin's Basis Theorem -/

/-- Vertices of the emptiness parity game for `A`: Even controls state vertices, Odd controls
transition vertices. -/
private inductive EmptinessVertex (A : ParityTreeAutomaton S) : Type u
  | state (q : A.State) : EmptinessVertex A
  | trans (k : ℕ) (σ : S k) (q : A.State) (qs : Fin k → A.State)
      (ht : A.trans σ q qs) : EmptinessVertex A

/-- The emptiness parity game for `A`. -/
private def emptinessGame (A : ParityTreeAutomaton S) : ParityGame (EmptinessVertex A) where
  owner
    | .state _ => .even
    | .trans _ _ _ _ _ => .odd
  edge u v :=
    match u, v with
    | .state q, .trans _ _ q' _ _ => q' = q
    | .trans k _ _ qs _, .state q'' => ∃ i : Fin k, qs i = q''
    | _, _ => False
  prio
    | .state q => A.prio q
    | .trans _ _ q _ _ => A.prio q

/-- Duplicating every term of a sequence (`n ↦ g (n / 2)`) preserves `MaxInfOften`. -/
private theorem maxInfOften_div_two_iff (g : ℕ → ℕ) (m : ℕ) :
    MaxInfOften (fun n ↦ g (n / 2)) m ↔ MaxInfOften g m := by
  rw [maxInfOften_iff, maxInfOften_iff]
  constructor
  · rintro ⟨hinf, ⟨N, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨N, fun k hk ↦ ?_⟩⟩
    · rcases hinf (2 * M) with ⟨n, hn, hfn⟩
      exact ⟨n / 2, by omega, hfn⟩
    · have h2 : 2 * k ≥ N := by omega
      simpa using hbd (2 * k) h2
  · rintro ⟨hinf, ⟨N, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨2 * N, fun n hn ↦ hbd (n / 2) (by omega)⟩⟩
    rcases hinf M with ⟨k, hk, hgk⟩
    exact ⟨2 * k, by omega, by simpa using hgk⟩

/-- Duplicating every term preserves `ParitySeqWins`. -/
private theorem paritySeqWins_div_two_iff (p : Player) (g : ℕ → ℕ) :
    ParitySeqWins p (fun n ↦ g (n / 2)) ↔ ParitySeqWins p g := by
  simp only [paritySeqWins_iff, maxInfOften_div_two_iff]

/-- Step function tracking a node of `t` from a history `l` via `List.foldl`. -/
private noncomputable def trackStep (A : ParityTreeAutomaton S) (t : RankedTree S) (ρ : A.Run t)
    (u : List ℕ) (v : EmptinessVertex A) : List ℕ := by
  classical
  exact match v with
    | .trans _ _ _ _ _ => u
    | .state q' =>
      match t.label u with
      | some ⟨k, _⟩ =>
        if h : ∃ i : Fin k, ρ.state (u ++ [i.1]) = q' then
          u ++ [(Classical.choose h).1]
        else u
      | none => u

private theorem trackStep_state_of_exists (A : ParityTreeAutomaton S) (t : RankedTree S)
    (ρ : A.Run t) (u : List ℕ) {k : ℕ} {σ : S k} {q' : A.State}
    (htu : t.label u = some ⟨k, σ⟩)
    (hex : ∃ i : Fin k, ρ.state (u ++ [i.1]) = q') :
    ∃ i : Fin k, trackStep A t ρ u (.state q') = u ++ [i.1] ∧
      ρ.state (u ++ [i.1]) = q' := by
  unfold trackStep
  rw [htu]
  dsimp only
  simp only [hex, ↓reduceDIte]
  exact ⟨Classical.choose hex, rfl, Classical.choose_spec hex⟩

private noncomputable def trackHist (A : ParityTreeAutomaton S) (t : RankedTree S) (ρ : A.Run t)
    (l : List (EmptinessVertex A)) : List ℕ :=
  match l with
  | [] => []
  | _ :: tail => tail.foldl (trackStep A t ρ) []

private theorem trackHist_take_append (A : ParityTreeAutomaton S) (t : RankedTree S) (ρ : A.Run t)
    (v₀ : EmptinessVertex A) (xs : List (EmptinessVertex A)) (y : EmptinessVertex A) :
    trackHist A t ρ ((v₀ :: xs) ++ [y]) = trackStep A t ρ (trackHist A t ρ (v₀ :: xs)) y := by
  simp [trackHist, List.foldl_append]

/-- From an accepting parity run `ρ` on `t`, Even has a history-dependent winning strategy in
`emptinessGame A` starting from `.state A.init`. -/
private theorem exists_histWinning_emptinessGame_of_accepts (A : ParityTreeAutomaton S)
    {t : RankedTree S} (hacc : A.Accepts t) :
    ∃ τ : List (EmptinessVertex A) → EmptinessVertex A,
      (emptinessGame A).IsHistWinningFrom .even τ (.state A.init) := by
  classical
  rcases hacc with ⟨ρ, hinit, hpar⟩
  let τ : List (EmptinessVertex A) → EmptinessVertex A := fun l ↦
    let u := trackHist A t ρ l
    match h : t.label u with
    | some ⟨k, σ⟩ =>
      .trans k σ (ρ.state u) (fun i : Fin k ↦ ρ.state (u ++ [i.1])) (ρ.valid u k σ h)
    | none => .state A.init
  refine ⟨τ, (ParityGame.isHistWinningFrom_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · -- Legal moves on every conforming finite prefix.
    intro l hne hhead hchain hconf howner
    -- Prove by induction on `l.length` that the tracked node `u = trackHist l` is a node of `t`
    -- and matches the last vertex of `l` (if `.state q`, `ρ.state u = q`; if `.trans`, `...`).
    have hinv : ∀ (m : ℕ) (hm : m < l.length),
        let pre := l.take (m + 1)
        let u := trackHist A t ρ pre
        t.IsNode u ∧
        match l[m] with
        | .state q => ρ.state u = q
        | .trans k σ q qs _ =>
          t.label u = some ⟨k, σ⟩ ∧ ρ.state u = q ∧ ∀ i : Fin k, qs i = ρ.state (u ++ [i.1]) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : l[0] = .state A.init := by
          rw [← List.head_eq_getElem_zero hne]
          exact hhead
        have hpre : l.take 1 = [l[0]] := by
          cases l with
          | nil => exact absurd rfl hne
          | cons a as => rfl
        dsimp only
        rw [hpre, h0]
        simp [trackHist, hinit]
      | succ m ihm =>
        intro hm
        have hm' : m < l.length := Nat.lt_of_succ_lt hm
        rcases ihm hm' with ⟨hu_node, hu_match⟩
        have htake_eq : l.take (m + 2) = l.take (m + 1) ++ [l[m + 1]] := by
          rw [List.take_succ_eq_append_getElem hm]
        have hne_pre : l.take (m + 1) ≠ [] := by simp [hne]
        cases hpre_eq : l.take (m + 1) with
        | nil => exact absurd hpre_eq hne_pre
        | cons v₀ xs =>
          have htrack : trackHist A t ρ (l.take (m + 2)) =
              trackStep A t ρ (trackHist A t ρ (l.take (m + 1))) l[m + 1] := by
            rw [htake_eq, hpre_eq, trackHist_take_append]
          have hedge := hchain m hm
          cases hlm : l[m] with
          | state q =>
            rw [hlm] at hu_match hedge
            have hstep : l[m + 1] = τ (l.take (m + 1)) := hconf m hm (by simp [emptinessGame, hlm])
            rcases (t.isNode_iff_exists _).mp hu_node with ⟨k, σ, htu⟩
            have hτval : τ (l.take (m + 1)) =
                .trans k σ (ρ.state (trackHist A t ρ (l.take (m + 1))))
                  (fun i : Fin k ↦ ρ.state (trackHist A t ρ (l.take (m + 1)) ++ [i.1]))
                  (ρ.valid _ k σ htu) := by
              dsimp only [τ]
              split
              · rename_i k' σ' h'
                rw [htu] at h'
                injection h' with hp
                cases hp
                rfl
              · rename_i h'
                rw [htu] at h'
                cases h'
            dsimp only
            rw [htrack, hstep, hτval]
            dsimp only [trackStep]
            exact ⟨hu_node, htu, rfl, fun _ ↦ rfl⟩
          | trans k σ q qs ht =>
            rw [hlm] at hu_match hedge
            rcases hu_match with ⟨htu, _, hqs⟩
            cases hlm1 : l[m + 1] with
            | trans _ _ _ _ _ =>
              rw [hlm1] at hedge
              exact False.elim hedge
            | state q' =>
              rw [hlm1] at hedge
              rcases hedge with ⟨i₀, hi₀⟩
              have hex : ∃ i : Fin k, ρ.state (trackHist A t ρ (l.take (m + 1)) ++ [i.1]) = q' :=
                ⟨i₀, (hqs i₀).symm.trans hi₀⟩
              rcases trackStep_state_of_exists A t ρ (trackHist A t ρ (l.take (m + 1))) htu hex with
                ⟨i₁, hts, hst⟩
              dsimp only
              rw [htrack, hlm1, hts]
              have hnode' : t.IsNode (trackHist A t ρ (l.take (m + 1)) ++ [i₁.1]) :=
                (t.isNode_append_singleton_iff _ _).mpr ⟨k, σ, htu, i₁.2⟩
              exact ⟨hnode', hst⟩
    have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hlast_idx : l.length - 1 < l.length := Nat.sub_lt hlen_pos Nat.zero_lt_one
    have hlast_take : l.take (l.length - 1 + 1) = l := by
      rw [Nat.sub_add_cancel hlen_pos, List.take_length]
    have hlast_eq : l[l.length - 1] = l.getLast hne := (List.getLast_eq_getElem hne).symm
    rcases hinv (l.length - 1) hlast_idx with ⟨hu_node, hu_match⟩
    rw [hlast_take] at hu_node hu_match
    rw [hlast_eq] at hu_match
    cases hlast : l.getLast hne with
    | trans _ _ _ _ _ =>
      rw [hlast] at howner
      simp [emptinessGame] at howner
    | state q =>
      rw [hlast] at hu_match
      rcases (t.isNode_iff_exists _).mp hu_node with ⟨k, σ, htu⟩
      have hτval : τ l =
          .trans k σ (ρ.state (trackHist A t ρ l))
            (fun i : Fin k ↦ ρ.state (trackHist A t ρ l ++ [i.1]))
            (ρ.valid _ k σ htu) := by
        dsimp only [τ]
        split
        · rename_i k' σ' h'
          rw [htu] at h'
          injection h' with hp
          cases hp
          rfl
        · rename_i h'
          rw [htu] at h'
          cases h'
      rw [hτval]
      simpa [emptinessGame] using hu_match
  · -- Every infinite conforming play satisfies the parity condition.
    intro f hf0 hedge hconf
    let hist : ℕ → List (EmptinessVertex A) := fun n ↦ List.ofFn (fun i : Fin (n + 1) ↦ f i.1)
    have hhist_succ : ∀ n, hist (n + 1) = hist n ++ [f (n + 1)] := by
      intro n
      apply List.ext_getElem
      · simp [hist]
      · intro i hi₁ hi₂
        simp only [hist, List.length_ofFn] at hi₁
        by_cases hlt : i < n + 1
        · rw [List.getElem_append_left (by simp [hist, hlt]),
            List.getElem_ofFn, List.getElem_ofFn]
        · have hi_eq : i = n + 1 := by omega
          subst i
          rw [List.getElem_append_right (by simp [hist]), List.getElem_ofFn]
          simp [hist]
    have htrack_succ : ∀ n,
        trackHist A t ρ (hist (n + 1)) =
          trackStep A t ρ (trackHist A t ρ (hist n)) (f (n + 1)) := by
      intro n
      have hne_h : hist n ≠ [] := by simp [hist]
      cases h : hist n with
      | nil => exact absurd h hne_h
      | cons v₀ xs =>
        rw [hhist_succ n, h, trackHist_take_append]
    -- Show by induction on `n` that `f (2*n) = .state q_n`, `f (2*n+1) = .trans ...`,
    -- `trackHist (hist (2*n))` grows by 1 direction `b n` at each step, and `ρ.state u_n = q_n`.
    have hinv_inf : ∀ n : ℕ,
        let u := trackHist A t ρ (hist n)
        t.IsNode u ∧
        match f n with
        | .state q => ρ.state u = q
        | .trans k σ q qs _ =>
          t.label u = some ⟨k, σ⟩ ∧ ρ.state u = q ∧ ∀ i : Fin k, qs i = ρ.state (u ++ [i.1]) := by
      intro n
      induction n with
      | zero =>
        dsimp only
        rw [hf0]
        simp [hist, trackHist, hinit]
      | succ n ihn =>
        rcases ihn with ⟨hu_node, hu_match⟩
        have he := hedge n
        cases hfn : f n with
        | state q =>
          rw [hfn] at hu_match he
          have hstep : f (n + 1) = τ (hist n) := hconf n (by simp [emptinessGame, hfn])
          rcases (t.isNode_iff_exists _).mp hu_node with ⟨k, σ, htu⟩
          have hτval : τ (hist n) =
              .trans k σ (ρ.state (trackHist A t ρ (hist n)))
                (fun i : Fin k ↦ ρ.state (trackHist A t ρ (hist n) ++ [i.1]))
                (ρ.valid _ k σ htu) := by
            dsimp only [τ]
            split
            · rename_i k' σ' h'
              rw [htu] at h'
              injection h' with hp
              cases hp
              rfl
            · rename_i h'
              rw [htu] at h'
              cases h'
          dsimp only
          rw [htrack_succ n, hstep, hτval]
          dsimp only [trackStep]
          exact ⟨hu_node, htu, rfl, fun _ ↦ rfl⟩
        | trans k σ q qs ht =>
          rw [hfn] at hu_match he
          rcases hu_match with ⟨htu, _, hqs⟩
          cases hfn1 : f (n + 1) with
          | trans _ _ _ _ _ =>
            rw [hfn1] at he
            exact False.elim he
          | state q' =>
            rw [hfn1] at he
            rcases he with ⟨i₀, hi₀⟩
            have hex : ∃ i : Fin k, ρ.state (trackHist A t ρ (hist n) ++ [i.1]) = q' :=
              ⟨i₀, (hqs i₀).symm.trans hi₀⟩
            rcases trackStep_state_of_exists A t ρ (trackHist A t ρ (hist n)) htu hex with
              ⟨i₁, hts, hst⟩
            dsimp only
            rw [htrack_succ n, hfn1, hts]
            have hnode' : t.IsNode (trackHist A t ρ (hist n) ++ [i₁.1]) :=
              (t.isNode_append_singleton_iff _ _).mpr ⟨k, σ, htu, i₁.2⟩
            exact ⟨hnode', hst⟩
    -- Show parity alternation: `f (2*n)` is always `.state`, `f (2*n+1)` is always `.trans`,
    -- and extract the branch direction `b n`.
    have halt : ∀ n : ℕ,
        (∃ q, f (2 * n) = .state q) ∧
        (∃ k σ q qs ht, f (2 * n + 1) = .trans k σ q qs ht ∧
          q = ρ.state (trackHist A t ρ (hist (2 * n)))) := by
      intro n
      induction n with
      | zero =>
        have h0 : f 0 = .state A.init := hf0
        have he0 := hedge 0
        rw [h0] at he0
        cases h1 : f 1 with
        | state _ =>
          rw [h1] at he0
          exact False.elim he0
        | trans k σ q qs ht =>
          rw [h1] at he0
          dsimp only [emptinessGame] at he0
          subst q
          exact ⟨⟨A.init, h0⟩, ⟨k, σ, A.init, qs, ht, rfl, by simp [hist, trackHist, hinit]⟩⟩
      | succ n ihn =>
        rcases ihn.2 with ⟨k, σ, q, qs, ht, h2n1, _⟩
        have he1 := hedge (2 * n + 1)
        rw [h2n1] at he1
        cases h2n2 : f (2 * (n + 1)) with
        | trans _ _ _ _ _ =>
          rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, h2n2] at he1
          exact False.elim he1
        | state q2 =>
          have hinv2 := (hinv_inf (2 * (n + 1))).2
          rw [h2n2] at hinv2
          have he2 := hedge (2 * (n + 1))
          rw [h2n2] at he2
          cases h2n3 : f (2 * (n + 1) + 1) with
          | state _ =>
            rw [h2n3] at he2
            exact False.elim he2
          | trans k' σ' q' qs' ht' =>
            rw [h2n3] at he2
            dsimp only [emptinessGame] at he2
            subst q'
            exact ⟨⟨q2, rfl⟩, ⟨k', σ', q2, qs', ht', rfl, hinv2.symm⟩⟩
    have hstep_branch : ∀ n : ℕ,
        ∃ d : ℕ, trackHist A t ρ (hist (2 * (n + 1))) = trackHist A t ρ (hist (2 * n)) ++ [d] := by
      intro n
      rcases (halt n).2 with ⟨k, σ, q, qs, ht, h2n1, _⟩
      rcases (halt (n + 1)).1 with ⟨q2, h2n2⟩
      have hmid : trackHist A t ρ (hist (2 * n + 1)) = trackHist A t ρ (hist (2 * n)) := by
        rw [htrack_succ (2 * n), h2n1]
        rfl
      have hinv1 := (hinv_inf (2 * n + 1)).2
      rw [h2n1, hmid] at hinv1
      rcases hinv1 with ⟨htu, _, hqs⟩
      have he := hedge (2 * n + 1)
      rw [h2n1, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, h2n2] at he
      rcases he with ⟨i₀, hi₀⟩
      have hex : ∃ i : Fin k, ρ.state (trackHist A t ρ (hist (2 * n)) ++ [i.1]) = q2 :=
        ⟨i₀, (hqs i₀).symm.trans hi₀⟩
      have h2eq : trackHist A t ρ (hist (2 * (n + 1))) =
          trackStep A t ρ (trackHist A t ρ (hist (2 * n))) (.state q2) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, htrack_succ (2 * n + 1), hmid,
          show 2 * n + 1 + 1 = 2 * (n + 1) by omega, h2n2]
      rcases trackStep_state_of_exists A t ρ (trackHist A t ρ (hist (2 * n))) htu hex with
        ⟨i₁, hts, _⟩
      exact ⟨i₁.1, h2eq.trans hts⟩
    let b : ℕ → ℕ := fun n ↦ Classical.choose (hstep_branch n)
    have hpref : ∀ n : ℕ, trackHist A t ρ (hist (2 * n)) = RankedTree.branchPrefix b n := by
      intro n
      induction n with
      | zero => simp [hist, trackHist]
      | succ n ihn =>
        rw [RankedTree.branchPrefix_succ, ← ihn]
        exact Classical.choose_spec (hstep_branch n)
    have hbranch : t.IsInfBranch b := (RankedTree.isInfBranch_iff t b).mpr fun n ↦ by
      rw [← hpref n]
      exact (hinv_inf (2 * n)).1
    have hprio_eq : ∀ m : ℕ,
        (emptinessGame A).prio (f m) = A.prio (ρ.state (RankedTree.branchPrefix b (m / 2))) := by
      intro m
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · have hdiv : 2 * n / 2 = n := by omega
        rw [hdiv, ← hpref n]
        rcases (halt n).1 with ⟨q, hq⟩
        have hinv2 := (hinv_inf (2 * n)).2
        rw [hq] at hinv2 ⊢
        simp [emptinessGame, hinv2]
      · have hdiv : (2 * n + 1) / 2 = n := by omega
        rw [hdiv, ← hpref n]
        rcases (halt n).2 with ⟨k, σ, q, qs, ht, h2n1, hqeq⟩
        rw [h2n1]
        simp [emptinessGame, hqeq]
    have hwin_b : ParitySeqWins .even (fun n ↦ A.prio (ρ.state (RankedTree.branchPrefix b n))) :=
      hpar b hbranch
    have hwin_div := (paritySeqWins_div_two_iff .even
      (fun n ↦ A.prio (ρ.state (RankedTree.branchPrefix b n)))).mpr hwin_b
    simpa [hprio_eq] using hwin_div

/-- Extract the transition chosen by a positional Even strategy `σ` at `.state q ∈ W`. -/
private theorem posWinning_state_trans {A : ParityTreeAutomaton S}
    {W : Set (EmptinessVertex A)} {σ : EmptinessVertex A → EmptinessVertex A}
    (hW : (emptinessGame A).IsPosWinningOn .even σ W) {q : A.State}
    (hq : .state q ∈ W) :
    ∃ (k : ℕ) (sym : S k) (qs : Fin k → A.State) (ht : A.trans sym q qs),
      σ (.state q) = .trans k sym q qs ht ∧
      ∀ i : Fin k, .state (qs i) ∈ W := by
  have hW' := (ParityGame.isPosWinningOn_iff _ _ _ _).mp hW
  rcases hW'.1 (.state q) hq rfl with ⟨hedge, hmem⟩
  cases hσ : σ (.state q) with
  | state _ =>
    rw [hσ] at hedge
    exact False.elim hedge
  | trans k sym q' qs ht =>
    rw [hσ] at hedge hmem
    change q' = q at hedge
    subst hedge
    refine ⟨k, sym, qs, ht, rfl, fun i ↦ ?_⟩
    exact hW'.2.1 (.trans k sym q' qs ht) hmem (by simp [emptinessGame]) (.state (qs i)) ⟨i, rfl⟩

/-- Walk a path `u : List ℕ` through the finite state graph induced by a positional winning
strategy `σ` on `W`. -/
private noncomputable def unfoldWalk (A : ParityTreeAutomaton S)
    (W : Set (EmptinessVertex A)) (σ : EmptinessVertex A → EmptinessVertex A) :
    List ℕ → A.State → Option A.State
  | [], q => some q
  | d :: ds, q =>
    match σ (.state q) with
    | .trans k _ _ qs _ =>
      if hd : d < k then unfoldWalk A W σ ds (qs ⟨d, hd⟩) else none
    | .state _ => none

private theorem unfoldWalk_append (A : ParityTreeAutomaton S)
    (W : Set (EmptinessVertex A)) (σ : EmptinessVertex A → EmptinessVertex A)
    (u w : List ℕ) (q : A.State) :
    unfoldWalk A W σ (u ++ w) q = (unfoldWalk A W σ u q).bind (unfoldWalk A W σ w) := by
  induction u generalizing q with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, unfoldWalk]
    cases σ (.state q) with
    | state _ => rfl
    | trans k _ _ qs _ =>
      dsimp only
      split_ifs with hd
      · exact ih (qs ⟨d, hd⟩)
      · rfl

private theorem unfoldWalk_mem_W {A : ParityTreeAutomaton S}
    {W : Set (EmptinessVertex A)} {σ : EmptinessVertex A → EmptinessVertex A}
    (hW : (emptinessGame A).IsPosWinningOn .even σ W) {u : List ℕ} {q q' : A.State}
    (hq : .state q ∈ W) (hw : unfoldWalk A W σ u q = some q') :
    .state q' ∈ W := by
  induction u generalizing q with
  | nil =>
    simp only [unfoldWalk, Option.some.injEq] at hw
    exact hw ▸ hq
  | cons d ds ih =>
    rcases posWinning_state_trans hW hq with ⟨k, sym, qs, ht, hσ, hchild⟩
    simp only [unfoldWalk, hσ] at hw
    split_ifs at hw with hd
    exact ih (hchild ⟨d, hd⟩) hw

/-- Unfold a positional winning strategy `σ` from any state `q` with `.state q ∈ W` into a tree. -/
private noncomputable def unfoldTree (A : ParityTreeAutomaton S)
    (W : Set (EmptinessVertex A)) (σ : EmptinessVertex A → EmptinessVertex A)
    (hW : (emptinessGame A).IsPosWinningOn .even σ W)
    (q : A.State) (hq : .state q ∈ W) : RankedTree S where
  label u :=
    match unfoldWalk A W σ u q with
    | none => none
    | some q' =>
      match σ (.state q') with
      | .trans k sym _ _ _ => some ⟨k, sym⟩
      | .state _ => none
  root_isSome := by
    rcases posWinning_state_trans hW hq with ⟨k, sym, qs, ht, hσ, _⟩
    simp [unfoldWalk, hσ]
  children_iff u i := by
    rw [unfoldWalk_append]
    cases hu : unfoldWalk A W σ u q with
    | none => simp
    | some q' =>
      have hq' : .state q' ∈ W := unfoldWalk_mem_W hW hq hu
      rcases posWinning_state_trans hW hq' with ⟨k, sym, qs, ht, hσ, hchild⟩
      simp only [Option.bind_some, unfoldWalk, hσ]
      constructor
      · intro h
        split_ifs at h with hi
        · exact ⟨k, sym, rfl, hi⟩
        · simp at h
      · rintro ⟨k', sym', heq, hi⟩
        injection heq with hp
        cases hp
        simp only [hi, ↓reduceDIte]
        rcases posWinning_state_trans hW (hchild ⟨i, hi⟩) with ⟨k₂, sym₂, qs₂, ht₂, hσ₂, _⟩
        simp [hσ₂]

/-- **Rabin's Basis Theorem** (Section 2, line 165): every non-empty regular tree language over a
finite ranked alphabet contains a regular tree. -/
theorem regular_nonempty_contains_regular_tree {S : ℕ → Type u}
    (A : ParityTreeAutomaton S) (hne : A.language.Nonempty) :
    ∃ t : RankedTree S, t ∈ A.language ∧ t.IsRegularTree := by
  classical
  rcases hne with ⟨t₀, ht₀⟩
  rcases exists_histWinning_emptinessGame_of_accepts A ht₀ with ⟨τ, hτ⟩
  rcases A.exists_prio_lt with ⟨N, hN⟩
  have hbd : ∀ v : EmptinessVertex A, (emptinessGame A).prio v < N := by
    intro v
    cases v with
    | state q => exact hN q
    | trans _ _ q _ _ => exact hN q
  rcases (emptinessGame A).exists_posWinning_of_histWinning hbd hτ with ⟨W, σ, hW, hinitW⟩
  let t : RankedTree S := unfoldTree A W σ hW A.init hinitW
  refine ⟨t, ?_, ?_⟩
  · -- Part 1: `t ∈ A.language`.
    let ρ : A.Run t :=
      { state := fun u ↦ (unfoldWalk A W σ u A.init).getD A.init
        valid := fun u k sym htu ↦ by
          dsimp only [t, unfoldTree] at htu
          cases hu : unfoldWalk A W σ u A.init with
          | none => simp [hu] at htu
          | some q' =>
            have hq' : .state q' ∈ W := unfoldWalk_mem_W hW hinitW hu
            rcases posWinning_state_trans hW hq' with ⟨k', sym', qs', ht', hσ', _⟩
            simp only [hu, hσ', Option.some.injEq] at htu
            injection htu with hk hsym
            subst hk
            have hsym_eq : sym' = sym := eq_of_heq hsym
            subst hsym_eq
            have hchild_state :
                (fun i : Fin k' ↦ (unfoldWalk A W σ (u ++ [i.1]) A.init).getD A.init) = qs' := by
              funext i
              rw [unfoldWalk_append, hu, Option.bind_some]
              simp [unfoldWalk, hσ', i.2]
            rw [hchild_state]
            exact ht' }
    refine ⟨ρ, rfl, (Run.isParity_iff ρ).mpr fun b hb ↦ ?_⟩
    have hW' := (ParityGame.isPosWinningOn_iff _ _ _ _).mp hW
    have hwalk : ∀ n : ℕ, ∃ q : A.State,
        unfoldWalk A W σ (RankedTree.branchPrefix b n) A.init = some q ∧ .state q ∈ W := by
      intro n
      have hnode := (RankedTree.isInfBranch_iff t b).mp hb n
      rw [RankedTree.isNode_iff_isSome] at hnode
      dsimp only [t, unfoldTree] at hnode
      cases hu : unfoldWalk A W σ (RankedTree.branchPrefix b n) A.init with
      | none => simp [hu] at hnode
      | some q => exact ⟨q, rfl, unfoldWalk_mem_W hW hinitW hu⟩
    let qSeq : ℕ → A.State := fun n ↦ Classical.choose (hwalk n)
    have hqSeq : ∀ n, unfoldWalk A W σ (RankedTree.branchPrefix b n) A.init = some (qSeq n) ∧
        .state (qSeq n) ∈ W := fun n ↦ Classical.choose_spec (hwalk n)
    let f : ℕ → EmptinessVertex A := fun m ↦
      if m % 2 = 0 then .state (qSeq (m / 2)) else σ (.state (qSeq (m / 2)))
    have hf0 : f 0 ∈ W := by
      have h0 : qSeq 0 = A.init := by
        have := (hqSeq 0).1
        simp [unfoldWalk] at this
        exact this.symm
      simpa [f, h0] using hinitW
    have hedge_f : ∀ m, (emptinessGame A).edge (f m) (f (m + 1)) := by
      intro m
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · have h1 : 2 * n % 2 = 0 := by omega
        have h2 : (2 * n + 1) % 2 ≠ 0 := by omega
        have h3 : 2 * n / 2 = n := by omega
        have h4 : (2 * n + 1) / 2 = n := by omega
        simp only [f, h1, ↓reduceIte, h2, h3, h4]
        exact (hW'.1 (.state (qSeq n)) (hqSeq n).2 rfl).1
      · have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * n + 1 + 1) % 2 = 0 := by omega
        have h3 : (2 * n + 1) / 2 = n := by omega
        have h4 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
        simp only [f, h1, ↓reduceIte, h2, h3, h4]
        rcases posWinning_state_trans hW (hqSeq n).2 with ⟨k, sym, qs, ht, hσ, _⟩
        rw [hσ]
        have hnext := (hqSeq (n + 1)).1
        rw [RankedTree.branchPrefix_succ, unfoldWalk_append, (hqSeq n).1, Option.bind_some] at hnext
        simp only [unfoldWalk, hσ] at hnext
        split_ifs at hnext with hbn
        simp only [Option.some.injEq] at hnext
        exact ⟨⟨b n, hbn⟩, hnext⟩
    have hconf_f : ∀ m, (emptinessGame A).owner (f m) = .even → f (m + 1) = σ (f m) := by
      intro m ho
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · have h1 : 2 * n % 2 = 0 := by omega
        have h2 : (2 * n + 1) % 2 ≠ 0 := by omega
        have h3 : 2 * n / 2 = n := by omega
        have h4 : (2 * n + 1) / 2 = n := by omega
        simp only [f, h1, ↓reduceIte, h2, h3, h4]
      · have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have h3 : (2 * n + 1) / 2 = n := by omega
        simp only [f, h1, ↓reduceIte, h3] at ho
        rcases posWinning_state_trans hW (hqSeq n).2 with ⟨k, sym, qs, ht, hσ, _⟩
        rw [hσ] at ho
        simp [emptinessGame] at ho
    have hwin_f : ParitySeqWins .even (fun m ↦ (emptinessGame A).prio (f m)) :=
      hW'.2.2 f hf0 hedge_f hconf_f
    have hprio_f : ∀ m, (emptinessGame A).prio (f m) =
        A.prio (ρ.state (RankedTree.branchPrefix b (m / 2))) := by
      intro m
      have hρm : ρ.state (RankedTree.branchPrefix b (m / 2)) = qSeq (m / 2) := by
        dsimp only [ρ]
        rw [(hqSeq (m / 2)).1]
        rfl
      rw [hρm]
      by_cases hm : m % 2 = 0
      · simp [f, hm, emptinessGame]
      · simp only [f, hm, ↓reduceIte]
        rcases posWinning_state_trans hW (hqSeq (m / 2)).2 with ⟨k, sym, qs, ht, hσ, _⟩
        rw [hσ]
        rfl
    rw [← paritySeqWins_div_two_iff]
    simpa [hprio_f] using hwin_f
  · -- Part 2: `t.IsRegularTree` (all subtrees lie in the finite image of `W`-states).
    rw [RankedTree.isRegularTree_iff]
    have : Finite A.State := A.finite_state
    let F : Set (RankedTree S) :=
      Set.range (fun x : { q : A.State // .state q ∈ W } ↦ unfoldTree A W σ hW x.1 x.2)
    have hF_fin : F.Finite := Set.finite_range _
    refine hF_fin.subset ?_
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    rw [RankedTree.isNode_iff_isSome] at hu
    dsimp only [t, unfoldTree] at hu
    cases hwalk : unfoldWalk A W σ u A.init with
    | none => simp [hwalk] at hu
    | some q' =>
      have hq' : .state q' ∈ W := unfoldWalk_mem_W hW hinitW hwalk
      refine ⟨⟨q', hq'⟩, ?_⟩
      apply RankedTree.ext
      funext w
      rw [RankedTree.subtree_label]
      dsimp only [t, unfoldTree]
      rw [unfoldWalk_append, hwalk, Option.bind_some]

end ParityTreeAutomaton

/-- A tree language `L : Set (RankedTree S)` is regular if it is recognized by some
nondeterministic parity tree automaton. -/
def IsRegularTreeLanguage {S : ℕ → Type u} (L : Set (RankedTree S)) : Prop :=
  ∃ A : ParityTreeAutomaton S, A.language = L

/-- Characterization of `IsRegularTreeLanguage`. -/
theorem isRegularTreeLanguage_iff {S : ℕ → Type u} (L : Set (RankedTree S)) :
    IsRegularTreeLanguage L ↔ ∃ A : ParityTreeAutomaton S, A.language = L :=
  Iff.rfl

/-- Every non-empty regular tree language contains a regular tree (Rabin's Basis Theorem). -/
theorem IsRegularTreeLanguage.exists_regularTree {S : ℕ → Type u} {L : Set (RankedTree S)}
    (hreg : IsRegularTreeLanguage L) (hne : L.Nonempty) :
    ∃ t ∈ L, t.IsRegularTree := by
  rcases hreg with ⟨A, rfl⟩
  exact A.regular_nonempty_contains_regular_tree hne

end Papers.arxiv_1804_06667
