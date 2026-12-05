module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# Context-Free Grammars, Rightmost Derivations, Augmentation, and Characteristic Strings

This module formalizes the grammar foundations of Section 2 (`sec:notation`) and the
characteristic-string definitions of Section 3 (`sec:caapt`, eq. `eq:forKnuthLong`) of Paola
Quaglia, *Briefly on Bottom-up* (`arXiv:1807.05555`), built directly on Mathlib's
`ContextFreeGrammar`, `ContextFreeRule`, and `Symbol`.

## Main definitions

* `Papers.arxiv_1807_05555.Lookahead`: endmarker `$` or terminal symbol `a ∈ T`.
* `Papers.arxiv_1807_05555.lfpFinset`: computable finite-lattice least fixed-point iterator.
* `Papers.arxiv_1807_05555.RightProduces`, `RightDerives`: rightmost derivations (`⇒`, `⇒*`).
* `Papers.arxiv_1807_05555.IsReduced`: reduced context-free grammars (no useless productions).
* `Papers.arxiv_1807_05555.augment`: the enriched grammar `𝒢'` with fresh start symbol `S'` and
  production `S' → S`.
* `Papers.arxiv_1807_05555.IsViablePrefix`, `IsCharacteristicString`, `characteristicStrings`:
  viable prefixes and Knuth's characteristic strings (eq. `eq:forKnuthLong`).

## Main results

* `Papers.arxiv_1807_05555.rightDerives_terminal_iff_derives`: rightmost derivations generate the
  same terminal strings as unrestricted derivations.
* `Papers.arxiv_1807_05555.augment_language_eq`: the enriched grammar `𝒢'` generates the exact
  same language as `𝒢`.
* `Papers.arxiv_1807_05555.IsReduced.augment`: augmenting preserves reducedness.
-/

public section

namespace Papers.arxiv_1807_05555

/-- A lookahead symbol in `T ∪ {$}`, where `eof` represents the endmarker `$ ∉ V`. -/
inductive Lookahead (T : Type*)
  | terminal (a : T)
  | eof
  deriving Repr

instance instDecidableEqLookahead {T : Type*} [DecidableEq T] :
    DecidableEq (Lookahead T)
  | .terminal a, .terminal b =>
    match decEq a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .terminal _, .eof => isFalse (by intro h; cases h)
  | .eof, .terminal _ => isFalse (by intro h; cases h)
  | .eof, .eof => isTrue rfl

/-! ### Generic finite least fixed-point iterator -/

section LfpFinset

variable {α : Type*} [DecidableEq α]

/-- Iterate `s ↦ s ∪ step s` at most `n` times, terminating early once a fixed point is reached. -/
@[expose] def lfpStep (step : Finset α → Finset α) : ℕ → Finset α → Finset α
  | 0, s => s
  | n + 1, s =>
    let s' := s ∪ step s
    if s' = s then s else lfpStep step n s'

/-- Zero-step evaluation of `lfpStep`. -/
theorem lfpStep_zero (step : Finset α → Finset α) (s : Finset α) :
    lfpStep step 0 s = s := rfl

/-- One-step recurrence of `lfpStep`. -/
theorem lfpStep_succ (step : Finset α → Finset α) (n : ℕ) (s : Finset α) :
    lfpStep step (n + 1) s =
      if s ∪ step s = s then s else lfpStep step n (s ∪ step s) := rfl

/-- Additivity of iteration budgets in `lfpStep`. -/
theorem lfpStep_add (step : Finset α → Finset α) (m n : ℕ) (s : Finset α) :
    lfpStep step (m + n) s = lfpStep step n (lfpStep step m s) := by
  induction m generalizing s with
  | zero => simp [lfpStep]
  | succ k ih =>
    rw [Nat.succ_add]
    dsimp only [lfpStep]
    split_ifs with h
    · clear ih
      induction n with
      | zero => rfl
      | succ j _ =>
        dsimp only [lfpStep]
        simp only [h, ↓reduceIte]
    · exact ih (s ∪ step s)

/-- `lfpStep` stabilizes immediately at any fixed point `s ∪ step s = s`. -/
theorem lfpStep_eq_of_fixed (step : Finset α → Finset α) {s : Finset α}
    (hfix : s ∪ step s = s) (n : ℕ) :
    lfpStep step n s = s := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [lfpStep]
    simp only [hfix, ↓reduceIte]

/-- Computable least fixed point of `step` above `init` inside a finite bounding set `U`. -/
@[expose] def lfpFinset (U : Finset α) (step : Finset α → Finset α) (init : Finset α) :
    Finset α :=
  lfpStep step U.card init

/-- `init` is contained in `lfpStep step n init`. -/
theorem subset_lfpStep (step : Finset α → Finset α) :
    ∀ n s, s ⊆ lfpStep step n s
  | 0, _ => Finset.Subset.refl _
  | n + 1, s => by
    dsimp only [lfpStep]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.subset_union_left.trans (subset_lfpStep step n (s ∪ step s))

/-- Any `step`-closed superset of `init` contains `lfpStep step n init`. -/
theorem lfpStep_subset_of_closed {step : Finset α → Finset α} {T : Finset α}
    (hstep : ∀ s ⊆ T, step s ⊆ T) :
    ∀ n {s}, s ⊆ T → lfpStep step n s ⊆ T
  | 0, _, hs => hs
  | n + 1, s, hs => by
    dsimp only [lfpStep]
    split_ifs
    · exact hs
    · exact lfpStep_subset_of_closed hstep n (Finset.union_subset hs (hstep s hs))

/-- When `n ≥ U.card - s.card` and `step` stays inside `U`, `lfpStep step n s` is `step`-closed. -/
theorem step_subset_lfpStep {U : Finset α} {step : Finset α → Finset α}
    (hU : ∀ s ⊆ U, step s ⊆ U) :
    ∀ n {s}, s ⊆ U → U.card - s.card ≤ n → step (lfpStep step n s) ⊆ lfpStep step n s
  | 0, s, hs, hcard => by
    have hle : U.card ≤ s.card := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hcard)
    have heq : s = U := Finset.eq_of_subset_of_card_le hs hle
    subst heq
    exact hU s Finset.Subset.rfl
  | n + 1, s, hs, hcard => by
    dsimp only [lfpStep]
    split_ifs with hfix
    · exact Finset.subset_union_right.trans (by rw [hfix])
    · have hs'U : s ∪ step s ⊆ U := Finset.union_subset hs (hU s hs)
      have hss : s ⊂ s ∪ step s :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, Ne.symm hfix⟩
      have hlt : s.card < (s ∪ step s).card := Finset.card_lt_card hss
      have hle : (s ∪ step s).card ≤ U.card := Finset.card_le_card hs'U
      exact step_subset_lfpStep hU n hs'U (by omega)

/-- `init ⊆ lfpFinset U step init`. -/
theorem subset_lfpFinset (U : Finset α) (step : Finset α → Finset α) (init : Finset α) :
    init ⊆ lfpFinset U step init :=
  subset_lfpStep step U.card init

/-- `lfpFinset U step init` is closed under `step` when `init ⊆ U` and `step` preserves `⊆ U`. -/
theorem step_subset_lfpFinset {U : Finset α} {step : Finset α → Finset α} {init : Finset α}
    (hU : ∀ s ⊆ U, step s ⊆ U) (hinit : init ⊆ U) :
    step (lfpFinset U step init) ⊆ lfpFinset U step init :=
  step_subset_lfpStep hU U.card hinit (Nat.sub_le _ _)

/-- `lfpFinset U step init` is the least `step`-closed superset of `init`. -/
theorem lfpFinset_subset_of_closed {U : Finset α} {step : Finset α → Finset α}
    {init T : Finset α} (hT : ∀ s ⊆ T, step s ⊆ T) (hinit : init ⊆ T) :
    lfpFinset U step init ⊆ T :=
  lfpStep_subset_of_closed hT U.card hinit

end LfpFinset

/-! ### Step-indexed derivations, rightmost derivations, and reduced grammars -/

section Derivations

variable {T : Type*}

/-- `n`-step unrestricted derivation in a context-free grammar `g`. -/
inductive ProducesN (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | zero (u : List (Symbol T g.NT)) : ProducesN g 0 u u
  | succ {n : ℕ} {u v w : List (Symbol T g.NT)} :
      g.Produces u v → ProducesN g n v w → ProducesN g (n + 1) u w

theorem ProducesN.tail {g : ContextFreeGrammar T} {n : ℕ} {u v w : List (Symbol T g.NT)}
    (huv : ProducesN g n u v) (hvw : g.Produces v w) : ProducesN g (n + 1) u w := by
  induction huv with
  | zero _ => exact ProducesN.succ hvw (ProducesN.zero _)
  | succ hstep _ ih => exact ProducesN.succ hstep (ih hvw)

theorem ProducesN.toDerives {g : ContextFreeGrammar T} {n : ℕ} {u v : List (Symbol T g.NT)}
    (h : ProducesN g n u v) : g.Derives u v := by
  induction h with
  | zero _ => exact .refl _
  | succ hstep _ ih => exact hstep.trans_derives ih

theorem derives_iff_exists_producesN {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    g.Derives u v ↔ ∃ n, ProducesN g n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, ProducesN.zero _⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, hn.tail hstep⟩
  · rintro ⟨_, hn⟩
    exact hn.toDerives

/-- Decomposition of an `n`-step derivation starting from a concatenation `u₁ ++ u₂`. -/
theorem producesN_append {g : ContextFreeGrammar T} :
    ∀ {n : ℕ} {u₁ u₂ v : List (Symbol T g.NT)},
      ProducesN g n (u₁ ++ u₂) v →
      ∃ n₁ n₂ v₁ v₂, n₁ + n₂ = n ∧ v = v₁ ++ v₂ ∧
        ProducesN g n₁ u₁ v₁ ∧ ProducesN g n₂ u₂ v₂ := by
  intro n
  induction n with
  | zero =>
    intro u₁ u₂ v h
    cases h
    exact ⟨0, 0, u₁, u₂, rfl, rfl, ProducesN.zero _, ProducesN.zero _⟩
  | succ m ih =>
    intro u₁ u₂ v h
    cases h with
    | succ hstep hrest =>
      rcases hstep with ⟨r, hr, hrew⟩
      rw [ContextFreeRule.rewrites_iff] at hrew
      rcases hrew with ⟨p, q, heq, rfl⟩
      rw [List.append_assoc] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
      · have hrest' : ProducesN g m (u₁ ++ (s ++ r.output ++ q)) v := by
          rw [hs1] at hrest
          simpa [List.append_assoc] using hrest
        rcases ih hrest' with ⟨n₁, n₂, v₁, v₂, hsum, rfl, h₁, h₂⟩
        refine ⟨n₁, n₂ + 1, v₁, v₂, by omega, rfl, h₁, ?_⟩
        refine ProducesN.succ ⟨r, hr, ?_⟩ h₂
        rw [hs2]
        simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r s q
      · cases s with
        | nil =>
          simp only [List.append_nil] at hs1
          simp only [List.nil_append] at hs2
          have hrest' : ProducesN g m (u₁ ++ (r.output ++ q)) v := by
            rw [hs1]
            simpa [List.append_assoc] using hrest
          rcases ih hrest' with ⟨n₁, n₂, v₁, v₂, hsum, rfl, h₁, h₂⟩
          refine ⟨n₁, n₂ + 1, v₁, v₂, by omega, rfl, h₁, ?_⟩
          refine ProducesN.succ ⟨r, hr, ?_⟩ h₂
          rw [← hs2]
          exact ContextFreeRule.rewrites_of_exists_parts r [] q
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hs2
          rcases hs2 with ⟨rfl, rfl⟩
          have hrest' : ProducesN g m ((p ++ r.output ++ xs) ++ u₂) v := by
            simpa [List.append_assoc] using hrest
          rcases ih hrest' with ⟨n₁, n₂, v₁, v₂, hsum, rfl, h₁, h₂⟩
          refine ⟨n₁ + 1, n₂, v₁, v₂, by omega, rfl, ?_, h₂⟩
          refine ProducesN.succ ⟨r, hr, ?_⟩ h₁
          rw [hs1]
          simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p xs

/-- One-step rightmost derivation `u ⇒ v`: rule `r ∈ g.rules` rewrites the rightmost nonterminal
in `u`, i.e. the suffix after `r.input` consists purely of terminals. -/
def RightProduces (g : ContextFreeGrammar T) (u v : List (Symbol T g.NT)) : Prop :=
  ∃ r ∈ g.rules, ∃ (α : List (Symbol T g.NT)) (w : List T),
    u = α ++ [Symbol.nonterminal r.input] ++ w.map Symbol.terminal ∧
    v = α ++ r.output ++ w.map Symbol.terminal

/-- Reflexive-transitive closure `⇒*` of one-step rightmost derivation. -/
abbrev RightDerives (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → Prop :=
  Relation.ReflTransGen (RightProduces g)

/-- Semantic characterization of one-step rightmost derivation `RightProduces`. -/
theorem rightProduces_iff {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    RightProduces g u v ↔
      ∃ r ∈ g.rules, ∃ (α : List (Symbol T g.NT)) (w : List T),
        u = α ++ [Symbol.nonterminal r.input] ++ w.map Symbol.terminal ∧
        v = α ++ r.output ++ w.map Symbol.terminal :=
  Iff.rfl

/-- Every one-step rightmost derivation is an unrestricted one-step production. -/
theorem RightProduces.toProduces {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : RightProduces g u v) : g.Produces u v := by
  rcases h with ⟨r, hr, α, w, rfl, rfl⟩
  exact ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r α (w.map Symbol.terminal)⟩

/-- Every rightmost derivation is an unrestricted derivation. -/
theorem RightDerives.toDerives {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : RightDerives g u v) : g.Derives u v := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans_produces step.toProduces

/-- Prepending any prefix preserves one-step rightmost derivations. -/
theorem RightProduces.append_left {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : RightProduces g u v) (p : List (Symbol T g.NT)) :
    RightProduces g (p ++ u) (p ++ v) := by
  rcases h with ⟨r, hr, α, w, rfl, rfl⟩
  refine ⟨r, hr, p ++ α, w, ?_, ?_⟩ <;> simp [List.append_assoc]

/-- Appending a terminal string preserves one-step rightmost derivations. -/
theorem RightProduces.append_right_terminal {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : RightProduces g u v) (w₂ : List T) :
    RightProduces g (u ++ w₂.map Symbol.terminal) (v ++ w₂.map Symbol.terminal) := by
  rcases h with ⟨r, hr, α, w₁, rfl, rfl⟩
  refine ⟨r, hr, α, w₁ ++ w₂, ?_, ?_⟩ <;> simp [List.append_assoc]

/-- Prepending any prefix preserves multi-step rightmost derivations. -/
theorem RightDerives.append_left {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : RightDerives g u v) (p : List (Symbol T g.NT)) :
    RightDerives g (p ++ u) (p ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.append_left p)

/-- Appending a terminal string preserves multi-step rightmost derivations. -/
theorem RightDerives.append_right_terminal {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : RightDerives g u v) (w : List T) :
    RightDerives g (u ++ w.map Symbol.terminal) (v ++ w.map Symbol.terminal) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.append_right_terminal w)

/-- Concatenation of two rightmost derivations whose right-hand target is purely terminal. -/
theorem RightDerives.append_of_terminal {g : ContextFreeGrammar T}
    {u₁ u₂ v₁ : List (Symbol T g.NT)} {w₂ : List T}
    (h₁ : RightDerives g u₁ v₁) (h₂ : RightDerives g u₂ (w₂.map Symbol.terminal)) :
    RightDerives g (u₁ ++ u₂) (v₁ ++ w₂.map Symbol.terminal) :=
  (h₂.append_left u₁).trans (h₁.append_right_terminal w₂)

/-- A terminal symbol cannot be rewritten by any production. -/
theorem derives_terminal_eq {g : ContextFreeGrammar T} {a : T} {s : List (Symbol T g.NT)}
    (h : g.Derives [Symbol.terminal a] s) : s = [Symbol.terminal a] := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    obtain ⟨r, _, hmem⟩ := hstep.exists_nonterminal_input_mem
    simp at hmem

/-- A string of terminals cannot be rewritten by any production. -/
theorem derives_map_terminal_eq {g : ContextFreeGrammar T} {w : List T}
    {s : List (Symbol T g.NT)} (h : g.Derives (w.map Symbol.terminal) s) :
    s = w.map Symbol.terminal := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ =>
    obtain ⟨r, _, hmem⟩ := hstep.exists_nonterminal_input_mem
    simp at hmem

/-- Decomposition of a derivation starting from a concatenation `u₁ ++ u₂`. -/
theorem derives_append_iff {g : ContextFreeGrammar T} {u₁ u₂ v : List (Symbol T g.NT)} :
    g.Derives (u₁ ++ u₂) v ↔
      ∃ v₁ v₂, v = v₁ ++ v₂ ∧ g.Derives u₁ v₁ ∧ g.Derives u₂ v₂ := by
  constructor
  · intro h
    rcases derives_iff_exists_producesN.mp h with ⟨n, hn⟩
    rcases producesN_append hn with ⟨n₁, n₂, v₁, v₂, _, rfl, h₁, h₂⟩
    exact ⟨v₁, v₂, rfl, h₁.toDerives, h₂.toDerives⟩
  · rintro ⟨v₁, v₂, rfl, h₁, h₂⟩
    exact (h₁.append_right u₂).trans (h₂.append_left v₁)

/-- Splitting a list equal to `w.map Symbol.terminal` into terminal subwords. -/
theorem split_map_terminal {N : Type*} {v₁ v₂ : List (Symbol T N)} {w : List T}
    (heq : w.map Symbol.terminal = v₁ ++ v₂) :
    ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
      v₁ = w₁.map Symbol.terminal ∧ v₂ = w₂.map Symbol.terminal := by
  refine ⟨w.take v₁.length, w.drop v₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have := congrArg (List.take v₁.length) heq
    simpa [List.take_left, List.map_take] using this.symm
  · have := congrArg (List.drop v₁.length) heq
    simpa [List.drop_left, List.map_drop] using this.symm

/-- Decomposition of a derivation from `u₁ ++ u₂` to a terminal string. -/
theorem derives_append_terminal_iff {g : ContextFreeGrammar T}
    {u₁ u₂ : List (Symbol T g.NT)} {w : List T} :
    g.Derives (u₁ ++ u₂) (w.map Symbol.terminal) ↔
      ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
        g.Derives u₁ (w₁.map Symbol.terminal) ∧ g.Derives u₂ (w₂.map Symbol.terminal) := by
  rw [derives_append_iff]
  constructor
  · rintro ⟨v₁, v₂, heq, h₁, h₂⟩
    rcases split_map_terminal heq with ⟨w₁, w₂, rfl, rfl, rfl⟩
    exact ⟨w₁, w₂, rfl, h₁, h₂⟩
  · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
    exact ⟨w₁.map Symbol.terminal, w₂.map Symbol.terminal, by simp, h₁, h₂⟩

private theorem rightDerives_of_producesN_terminal {g : ContextFreeGrammar T} :
    ∀ n {u : List (Symbol T g.NT)} {w : List T},
      ProducesN g n u (w.map Symbol.terminal) →
      RightDerives g u (w.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hn
    cases hn with
    | zero => exact .refl
    | @succ m _ mid _ hstep hrest =>
      rcases hstep with ⟨r, hr, hrew⟩
      rw [ContextFreeRule.rewrites_iff] at hrew
      rcases hrew with ⟨p, q, rfl, rfl⟩
      rw [List.append_assoc] at hrest
      rcases producesN_append hrest with ⟨n₁, n₂₃, v₁, v₂₃, hsum1, heq1, hp, h₂₃⟩
      rcases split_map_terminal heq1 with ⟨w₁, w₂₃, rfl, rfl, hv₂₃⟩
      rw [hv₂₃] at h₂₃
      rcases producesN_append h₂₃ with ⟨n₂, n₃, v₂, v₃, hsum2, heq2, hbody, hq⟩
      rcases split_map_terminal heq2 with ⟨w₂, w₃, rfl, rfl, rfl⟩
      have hp_rm : RightDerives g p (w₁.map Symbol.terminal) := ih n₁ (by omega) hp
      have hbody_rm : RightDerives g r.output (w₂.map Symbol.terminal) := ih n₂ (by omega) hbody
      have hq_rm : RightDerives g q (w₃.map Symbol.terminal) := ih n₃ (by omega) hq
      have step1 : RightDerives g (p ++ [Symbol.nonterminal r.input] ++ q)
          (p ++ [Symbol.nonterminal r.input] ++ w₃.map Symbol.terminal) := by
        exact hq_rm.append_left (p ++ [Symbol.nonterminal r.input])
      have step2 : RightProduces g (p ++ [Symbol.nonterminal r.input] ++ w₃.map Symbol.terminal)
          (p ++ r.output ++ w₃.map Symbol.terminal) :=
        ⟨r, hr, p, w₃, rfl, rfl⟩
      have step3 : RightDerives g (p ++ r.output ++ w₃.map Symbol.terminal)
          (p ++ w₂.map Symbol.terminal ++ w₃.map Symbol.terminal) := by
        simpa [List.append_assoc] using (hbody_rm.append_right_terminal w₃).append_left p
      have step4 : RightDerives g (p ++ w₂.map Symbol.terminal ++ w₃.map Symbol.terminal)
          ((w₁ ++ (w₂ ++ w₃)).map Symbol.terminal) := by
        simpa [List.append_assoc, List.map_append] using hp_rm.append_right_terminal (w₂ ++ w₃)
      exact ((step1.tail step2).trans step3).trans step4

/-- A multi-step derivation of a terminal string can be normalized to a rightmost derivation. -/
theorem rightDerives_terminal_iff_derives {g : ContextFreeGrammar T}
    {u : List (Symbol T g.NT)} {w : List T} :
    RightDerives g u (w.map Symbol.terminal) ↔ g.Derives u (w.map Symbol.terminal) := by
  refine ⟨RightDerives.toDerives, fun h ↦ ?_⟩
  rcases derives_iff_exists_producesN.mp h with ⟨n, hn⟩
  exact rightDerives_of_producesN_terminal n hn

/-- A word belongs to `g.language` iff it has a rightmost derivation from `g.initial`. -/
theorem mem_language_iff_rightDerives {g : ContextFreeGrammar T} {w : List T} :
    w ∈ g.language ↔ RightDerives g [Symbol.nonterminal g.initial] (w.map Symbol.terminal) := by
  rw [ContextFreeGrammar.mem_language_iff, rightDerives_terminal_iff_derives]

/-- A context-free grammar is *reduced* (Section 2, `sec:notation`) if every production is used
in the derivation of at least one terminal string from the start symbol `S`, and the start symbol
itself derives at least one terminal string. -/
def IsReduced (g : ContextFreeGrammar T) : Prop :=
  (∃ w : List T, g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal)) ∧
  ∀ r ∈ g.rules, ∃ (α β : List (Symbol T g.NT)) (w : List T),
    g.Derives [Symbol.nonterminal g.initial] (α ++ [Symbol.nonterminal r.input] ++ β) ∧
    g.Derives (α ++ r.output ++ β) (w.map Symbol.terminal)

/-- Semantic characterization of `IsReduced`. -/
theorem isReduced_iff {g : ContextFreeGrammar T} :
    IsReduced g ↔
      (∃ w : List T, g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal)) ∧
      ∀ r ∈ g.rules, ∃ (α β : List (Symbol T g.NT)) (w : List T),
        g.Derives [Symbol.nonterminal g.initial] (α ++ [Symbol.nonterminal r.input] ++ β) ∧
        g.Derives (α ++ r.output ++ β) (w.map Symbol.terminal) :=
  Iff.rfl

/-- Every symbol appearing in a sentential string that derives a terminal word derives a terminal
word itself. -/
theorem derives_terminal_of_mem_of_derives {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} {w : List T} (h : g.Derives s (w.map Symbol.terminal))
    {X : Symbol T g.NT} (hX : X ∈ s) :
    ∃ u : List T, g.Derives [X] (u.map Symbol.terminal) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hX
  rw [derives_append_terminal_iff] at h
  rcases h with ⟨_, w₂₃, _, _, h₂₃⟩
  rw [← List.singleton_append, derives_append_terminal_iff] at h₂₃
  rcases h₂₃ with ⟨u, _, _, hu, _⟩
  exact ⟨u, hu⟩

/-- In a reduced grammar, every symbol appearing on the right-hand side of any production derives
some terminal string. -/
theorem IsReduced.derives_terminal_of_mem_output {g : ContextFreeGrammar T}
    (hg : IsReduced g) {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {X : Symbol T g.NT} (hX : X ∈ r.output) :
    ∃ w : List T, g.Derives [X] (w.map Symbol.terminal) := by
  rcases hg.2 r hr with ⟨α, β, w, _, hder⟩
  exact derives_terminal_of_mem_of_derives hder (by simp [hX])

/-- In a reduced grammar, every rule's left-hand side is reachable from `g.initial` in a sentential
form whose surrounding prefix and suffix both derive terminal strings. -/
theorem IsReduced.reachable_of_mem_rules {g : ContextFreeGrammar T}
    (hg : IsReduced g) {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    ∃ (α β : List (Symbol T g.NT)) (w₁ w₂ : List T),
      g.Derives [Symbol.nonterminal g.initial] (α ++ [Symbol.nonterminal r.input] ++ β) ∧
      g.Derives α (w₁.map Symbol.terminal) ∧ g.Derives β (w₂.map Symbol.terminal) := by
  rcases hg.2 r hr with ⟨α, β, w, hreach, hterm⟩
  rw [List.append_assoc, derives_append_terminal_iff] at hterm
  rcases hterm with ⟨w₁, w₂₃, _, hα, h₂₃⟩
  rw [derives_append_terminal_iff] at h₂₃
  rcases h₂₃ with ⟨_, w₂, _, _, hβ⟩
  exact ⟨α, β, w₁, w₂, hreach, hα, hβ⟩

/-- Any list of productive symbols derives some terminal string. -/
theorem derives_terminal_of_forall_mem {g : ContextFreeGrammar T} {s : List (Symbol T g.NT)}
    (hs : ∀ X ∈ s, ∃ w : List T, g.Derives [X] (w.map Symbol.terminal)) :
    ∃ w : List T, g.Derives s (w.map Symbol.terminal) := by
  induction s with
  | nil => exact ⟨[], .refl _⟩
  | cons X xs ih =>
    obtain ⟨w₁, hw₁⟩ := hs X List.mem_cons_self
    obtain ⟨w₂, hw₂⟩ := ih (fun Y hY ↦ hs Y (List.mem_cons_of_mem X hY))
    refine ⟨w₁ ++ w₂, ?_⟩
    rw [← List.singleton_append, derives_append_terminal_iff]
    exact ⟨w₁, w₂, rfl, hw₁, hw₂⟩

end Derivations

/-! ### Enriched (augmented) grammar `𝒢'` -/

section Augment

variable {T : Type*}

/-- Lift a symbol of `𝒢` into the vocabulary of the enriched grammar `𝒢'` (`none` is `S'`). -/
@[expose] def liftSymbol {N : Type*} : Symbol T N → Symbol T (Option N)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some A)

/-- Lifting a terminal symbol preserves it. -/
theorem liftSymbol_terminal {N : Type*} (a : T) :
    liftSymbol (N := N) (Symbol.terminal a) = Symbol.terminal a := rfl

/-- Lifting a nonterminal symbol wraps it in `some`. -/
theorem liftSymbol_nonterminal {N : Type*} (A : N) :
    liftSymbol (T := T) (Symbol.nonterminal A) = Symbol.nonterminal (some A) := rfl

/-- Lift a production of `𝒢` into `𝒢'`. -/
@[expose] def liftRule {N : Type*} (r : ContextFreeRule T N) : ContextFreeRule T (Option N) :=
  ⟨some r.input, r.output.map liftSymbol⟩

/-- Left-hand nonterminal of a lifted production. -/
theorem liftRule_input {N : Type*} (r : ContextFreeRule T N) :
    (liftRule r).input = some r.input := rfl

/-- Right-hand symbol string of a lifted production. -/
theorem liftRule_output {N : Type*} (r : ContextFreeRule T N) :
    (liftRule r).output = r.output.map liftSymbol := rfl

theorem liftSymbol_injective {N : Type*} : Function.Injective (@liftSymbol T N) := by
  rintro (a | A) (b | B) h <;> cases h <;> rfl

theorem liftRule_injective {N : Type*} : Function.Injective (@liftRule T N) := by
  rintro ⟨A₁, β₁⟩ ⟨A₂, β₂⟩ h
  simp only [liftRule, ContextFreeRule.mk.injEq, Option.some.injEq] at h
  rcases h with ⟨rfl, hβ⟩
  congr
  exact List.map_injective_iff.mpr liftSymbol_injective hβ

/-- The distinguished production `S' → S` of the enriched grammar `𝒢'`. -/
@[expose] def startRule (g : ContextFreeGrammar T) : ContextFreeRule T (Option g.NT) :=
  ⟨none, [Symbol.nonterminal (some g.initial)]⟩

/-- Left-hand nonterminal of `startRule g` is `none` (`S'`). -/
theorem startRule_input (g : ContextFreeGrammar T) :
    (startRule g).input = none := rfl

/-- Right-hand symbol string of `startRule g` is `[S]`. -/
theorem startRule_output (g : ContextFreeGrammar T) :
    (startRule g).output = [Symbol.nonterminal (some g.initial)] := rfl

/-- The enriched grammar `𝒢' = (V', T, S', 𝒫')` (Section 2, `sec:notation`), obtained by adjoining
a fresh start nonterminal `S' = none` and the single production `S' → S`. -/
abbrev augment [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    ContextFreeGrammar T :=
  ⟨Option g.NT, none, insert (startRule g) (g.rules.map ⟨liftRule, liftRule_injective⟩)⟩

/-- Characterization of productions in the enriched grammar `𝒢'`. -/
theorem mem_augment_rules_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {r : ContextFreeRule T (Option g.NT)} :
    r ∈ (augment g).rules ↔ r = startRule g ∨ ∃ r₀ ∈ g.rules, liftRule r₀ = r := by
  change r ∈ insert (startRule g) (g.rules.map ⟨liftRule, liftRule_injective⟩) ↔ _
  simp

/-- `S'` never occurs on the right-hand side of any production in `𝒢'`. -/
theorem augment_start_not_mem_output [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {r : ContextFreeRule T (Option g.NT)} (hr : r ∈ (augment g).rules) :
    Symbol.nonterminal none ∉ r.output := by
  rcases (mem_augment_rules_iff g).mp hr with rfl | ⟨r₀, _, rfl⟩
  · simp [startRule]
  · simp only [liftRule, List.mem_map, not_exists, not_and]
    rintro (a | A) _ h <;> cases h

/-- The unique production of `𝒢'` with driver `S'` is `S' → S`. -/
theorem augment_rule_lhs_none_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {r : ContextFreeRule T (Option g.NT)} (hr : r ∈ (augment g).rules) :
    r.input = none ↔ r = startRule g := by
  rcases (mem_augment_rules_iff g).mp hr with rfl | ⟨r₀, _, rfl⟩
  · simp [startRule]
  · simp [liftRule, startRule]

/-- Lifting preserves one-step productions from `𝒢` to `𝒢'`. -/
theorem augment_produces_of_produces [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {u v : List (Symbol T g.NT)} (h : g.Produces u v) :
    (augment g).Produces (u.map liftSymbol) (v.map liftSymbol) := by
  rcases h with ⟨r, hr, hrew⟩
  rw [ContextFreeRule.rewrites_iff] at hrew
  rcases hrew with ⟨p, q, rfl, rfl⟩
  refine ⟨liftRule r, (mem_augment_rules_iff g).mpr (Or.inr ⟨r, hr, rfl⟩), ?_⟩
  rw [ContextFreeRule.rewrites_iff]
  refine ⟨p.map liftSymbol, q.map liftSymbol, ?_, ?_⟩ <;> simp [liftRule, liftSymbol]

/-- Lifting preserves derivations from `𝒢` to `𝒢'`. -/
theorem augment_derives_of_derives [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    (augment g).Derives (u.map liftSymbol) (v.map liftSymbol) := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans_produces (augment_produces_of_produces g step)

/-- Lifting preserves one-step rightmost derivations from `𝒢` to `𝒢'`. -/
theorem augment_rightProduces_of_rightProduces [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u v : List (Symbol T g.NT)} (h : RightProduces g u v) :
    RightProduces (augment g) (u.map liftSymbol) (v.map liftSymbol) := by
  rcases h with ⟨r, hr, α, w, rfl, rfl⟩
  refine ⟨liftRule r, (mem_augment_rules_iff g).mpr (Or.inr ⟨r, hr, rfl⟩),
    α.map liftSymbol, w, ?_, ?_⟩
  · simp [liftRule, liftSymbol, List.map_map, Function.comp_def]
  · simp [liftRule, liftSymbol, List.map_map, Function.comp_def]

/-- Lifting preserves rightmost derivations from `𝒢` to `𝒢'`. -/
theorem augment_rightDerives_of_rightDerives [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u v : List (Symbol T g.NT)} (h : RightDerives g u v) :
    RightDerives (augment g) (u.map liftSymbol) (v.map liftSymbol) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (augment_rightProduces_of_rightProduces g step)

/-- A one-step production in `𝒢'` on a lifted string comes from a production in `𝒢`. -/
theorem produces_of_augment_produces_lift [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u : List (Symbol T g.NT)} {v' : List (Symbol T (Option g.NT))}
    (h : (augment g).Produces (u.map liftSymbol) v') :
    ∃ v : List (Symbol T g.NT), v' = v.map liftSymbol ∧ g.Produces u v := by
  rcases h with ⟨r, hr, hrew⟩
  have hmem := hrew.nonterminal_input_mem
  have hne : r.input ≠ none := by
    intro hnone
    rw [hnone] at hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨a | A, _, heq⟩ <;> cases heq
  rcases (mem_augment_rules_iff g).mp hr with rfl | ⟨r₀, hr₀, rfl⟩
  · exact absurd rfl hne
  · rw [ContextFreeRule.rewrites_iff] at hrew
    rcases hrew with ⟨p', q', heq, rfl⟩
    have hsplit : ∃ p q : List (Symbol T g.NT),
        u = p ++ [Symbol.nonterminal r₀.input] ++ q ∧
        p' = p.map liftSymbol ∧ q' = q.map liftSymbol := by
      have hlen : p'.length + 1 + q'.length = u.length := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        omega
      refine ⟨u.take p'.length, u.drop (p'.length + 1), ?_, ?_, ?_⟩
      · have hmid : u[p'.length]'(by omega) = Symbol.nonterminal r₀.input := by
          have := congrArg (fun l ↦ l[p'.length]?) heq
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
          simp only [List.append_assoc, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq] at this
          exact liftSymbol_injective this
        have hdrop : u.drop p'.length =
            Symbol.nonterminal r₀.input :: u.drop (p'.length + 1) := by
          rw [List.drop_eq_getElem_cons (by omega), hmid]
        have := (List.take_append_drop p'.length u).symm
        rw [hdrop] at this
        simpa [List.append_assoc] using this
      · have := congrArg (List.take p'.length) heq
        simpa [List.take_left, List.map_take, List.append_assoc] using this.symm
      · have := congrArg (List.drop (p'.length + 1)) heq
        simpa [List.map_drop, List.append_assoc] using this.symm
    rcases hsplit with ⟨p, q, rfl, rfl, rfl⟩
    refine ⟨p ++ r₀.output ++ q, ?_, r₀, hr₀, ContextFreeRule.rewrites_of_exists_parts r₀ p q⟩
    simp [liftRule]

/-- A derivation in `𝒢'` starting from a lifted string stays in lifted strings and comes from
a derivation in `𝒢`. -/
theorem derives_of_augment_derives_lift [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u : List (Symbol T g.NT)} {v' : List (Symbol T (Option g.NT))}
    (h : (augment g).Derives (u.map liftSymbol) v') :
    ∃ v : List (Symbol T g.NT), v' = v.map liftSymbol ∧ g.Derives u v := by
  suffices ∀ {x y : List (Symbol T (Option g.NT))}, (augment g).Derives x y →
      ∀ u : List (Symbol T g.NT), x = u.map liftSymbol →
      ∃ v : List (Symbol T g.NT), y = v.map liftSymbol ∧ g.Derives u v from
    this h u rfl
  intro x y hder
  induction hder with
  | refl => intro u hu; exact ⟨u, hu, .refl _⟩
  | tail _ step ih =>
    intro u hu
    rcases ih u hu with ⟨mid, rfl, hmid⟩
    rcases produces_of_augment_produces_lift g step with ⟨v, rfl, hv⟩
    exact ⟨v, rfl, hmid.trans_produces hv⟩

/-- A derivation in `𝒢'` between lifted strings is equivalent to a derivation in `𝒢`. -/
theorem augment_derives_lift_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {u v : List (Symbol T g.NT)} :
    (augment g).Derives (u.map liftSymbol) (v.map liftSymbol) ↔ g.Derives u v := by
  refine ⟨fun h ↦ ?_, augment_derives_of_derives g⟩
  rcases derives_of_augment_derives_lift g h with ⟨v', hv', hder⟩
  have heq : v = v' := List.map_injective_iff.mpr liftSymbol_injective hv'
  rwa [heq]

/-- A one-step rightmost derivation in `𝒢'` on a lifted string comes from `𝒢`. -/
theorem rightProduces_of_augment_lift [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u : List (Symbol T g.NT)} {v' : List (Symbol T (Option g.NT))}
    (h : RightProduces (augment g) (u.map liftSymbol) v') :
    ∃ v : List (Symbol T g.NT), v' = v.map liftSymbol ∧ RightProduces g u v := by
  rcases h with ⟨r, hr, α', w, heq, rfl⟩
  have hne : r.input ≠ none := by
    intro hnone
    have hmem : Symbol.nonterminal none ∈ u.map liftSymbol := by
      rw [heq, hnone]; simp
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨a | A, _, h'⟩ <;> cases h'
  rcases (mem_augment_rules_iff g).mp hr with rfl | ⟨r₀, hr₀, rfl⟩
  · exact absurd rfl hne
  · have hlen : α'.length + 1 + w.length = u.length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_map, List.length_singleton] at this
      omega
    have hα : α' = (u.take α'.length).map liftSymbol := by
      have := congrArg (List.take α'.length) heq
      simpa [List.take_left, List.map_take, List.append_assoc] using this.symm
    have hmid : u[α'.length]'(by omega) = Symbol.nonterminal r₀.input := by
      have := congrArg (fun l ↦ l[α'.length]?) heq
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
      simp only [List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at this
      exact liftSymbol_injective this
    have hw : w.map Symbol.terminal = (u.drop (α'.length + 1)).map liftSymbol := by
      have := congrArg (List.drop (α'.length + 1)) heq
      simpa [List.map_drop, List.append_assoc] using this.symm
    have hdropw : u.drop (α'.length + 1) = w.map Symbol.terminal := by
      apply List.map_injective_iff.mpr liftSymbol_injective
      rw [← hw, List.map_map]
      simp [Function.comp_def, liftSymbol]
    have hu : u = u.take α'.length ++ [Symbol.nonterminal r₀.input] ++ w.map Symbol.terminal := by
      have h1 := (List.take_append_drop α'.length u).symm
      rw [List.drop_eq_getElem_cons (by omega), hmid, hdropw] at h1
      simpa [List.append_assoc] using h1
    refine ⟨u.take α'.length ++ r₀.output ++ w.map Symbol.terminal, ?_,
      r₀, hr₀, u.take α'.length, w, hu, rfl⟩
    rw [hα]
    simp [liftRule, liftSymbol, List.map_map, Function.comp_def]

/-- A rightmost derivation in `𝒢'` starting from a lifted string comes from `𝒢`. -/
theorem rightDerives_of_augment_lift [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u : List (Symbol T g.NT)} {v' : List (Symbol T (Option g.NT))}
    (h : RightDerives (augment g) (u.map liftSymbol) v') :
    ∃ v : List (Symbol T g.NT), v' = v.map liftSymbol ∧ RightDerives g u v := by
  suffices ∀ {x y : List (Symbol T (Option g.NT))}, RightDerives (augment g) x y →
      ∀ u : List (Symbol T g.NT), x = u.map liftSymbol →
      ∃ v : List (Symbol T g.NT), y = v.map liftSymbol ∧ RightDerives g u v from
    this h u rfl
  intro x y hder
  induction hder with
  | refl => intro u hu; exact ⟨u, hu, .refl⟩
  | tail _ step ih =>
    intro u hu
    rcases ih u hu with ⟨mid, rfl, hmid⟩
    rcases rightProduces_of_augment_lift g step with ⟨v, rfl, hv⟩
    exact ⟨v, rfl, hmid.tail hv⟩

/-- The enriched grammar `𝒢'` is reduced whenever `𝒢` is reduced. -/
theorem IsReduced.toAugment [DecidableEq T] {g : ContextFreeGrammar T}
    (hg : IsReduced g) [DecidableEq g.NT] : IsReduced (augment g) := by
  have hstep0 : (augment g).Produces [Symbol.nonterminal none]
      [Symbol.nonterminal (some g.initial)] := by
    refine ⟨startRule g, (mem_augment_rules_iff g).mpr (Or.inl rfl), ?_⟩
    simpa [startRule] using ContextFreeRule.rewrites_of_exists_parts (startRule g) [] []
  refine ⟨?_, ?_⟩
  · rcases hg.1 with ⟨w, hw⟩
    refine ⟨w, hstep0.trans_derives ?_⟩
    have hder := augment_derives_of_derives g hw
    have hmap : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, liftSymbol]
    rwa [hmap] at hder
  · intro r hr
    rcases (mem_augment_rules_iff g).mp hr with rfl | ⟨r₀, hr₀, rfl⟩
    · rcases hg.1 with ⟨w, hw⟩
      refine ⟨[], [], w, .refl _, ?_⟩
      have hder := augment_derives_of_derives g hw
      have hmap : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
        simp [List.map_map, Function.comp_def, liftSymbol]
      simpa [startRule, liftSymbol, hmap] using hder
    · rcases hg.2 r₀ hr₀ with ⟨α, β, w, hreach, hterm⟩
      refine ⟨α.map liftSymbol, β.map liftSymbol, w, ?_, ?_⟩
      · have hder := augment_derives_of_derives g hreach
        exact hstep0.trans_derives (by simpa [liftSymbol, liftRule] using hder)
      · have hder := augment_derives_of_derives g hterm
        have hmap : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
          simp [List.map_map, Function.comp_def, liftSymbol]
        simpa [liftRule, hmap] using hder

/-- The enriched grammar `𝒢'` generates the exact same language as `𝒢`. -/
theorem augment_language_eq [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (augment g).language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with heq | ⟨mid, hstep, hrest⟩
    · exfalso
      cases w <;> simp at heq
    · rcases hstep with ⟨r, hr, hrew⟩
      have hmem := hrew.nonterminal_input_mem
      simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hmem
      have hrstart : r = startRule g := (augment_rule_lhs_none_iff g hr).mp hmem
      subst hrstart
      rw [ContextFreeRule.rewrites_iff] at hrew
      rcases hrew with ⟨p, q, hpq, rfl⟩
      cases p with
      | nil =>
        cases q with
        | nil =>
          simp only [List.nil_append, List.append_nil, startRule] at hrest
          have hmap : w.map (Symbol.terminal : T → Symbol T (Option g.NT)) =
              (w.map Symbol.terminal).map liftSymbol := by
            simp [List.map_map, Function.comp_def, liftSymbol]
          have hinit : [Symbol.nonterminal (some g.initial)] =
              ([Symbol.nonterminal g.initial] : List (Symbol T g.NT)).map liftSymbol := rfl
          rw [hmap, hinit] at hrest
          exact (augment_derives_lift_iff g).mp hrest
        | cons _ _ => simp [startRule] at hpq
      | cons _ _ => simp [startRule] at hpq
  · intro h
    have hstep : (augment g).Produces [Symbol.nonterminal none]
        [Symbol.nonterminal (some g.initial)] := by
      refine ⟨startRule g, (mem_augment_rules_iff g).mpr (Or.inl rfl), ?_⟩
      simpa [startRule] using ContextFreeRule.rewrites_of_exists_parts (startRule g) [] []
    have hder := augment_derives_of_derives g h
    have hmap : (w.map Symbol.terminal).map (@liftSymbol T g.NT) =
        w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, liftSymbol]
    rw [hmap] at hder
    exact hstep.trans_derives hder

end Augment

/-! ### Viable prefixes and Knuth's characteristic strings (eq. `eq:forKnuthLong`) -/

section CharacteristicStrings

variable {T : Type*}

/-- A string `γ ∈ V*` is a *viable prefix* of `g` if it is a prefix of `α β` in some rightmost
derivation `S ⇒* α A w₁ ⇒ α β w₁` (`main.tex` eq. `eq:forKnuthLong`). -/
def IsViablePrefix (g : ContextFreeGrammar T) (γ : List (Symbol T g.NT)) : Prop :=
  ∃ r ∈ g.rules, ∃ (α β₁ β₂ : List (Symbol T g.NT)) (w₁ : List T),
    r.output = β₁ ++ β₂ ∧
    γ = α ++ β₁ ∧
    RightDerives g [Symbol.nonterminal g.initial]
      (α ++ [Symbol.nonterminal r.input] ++ w₁.map Symbol.terminal)

/-- A string `γ ∈ V*` is a *characteristic string* of `g` (`main.tex` lines 414–422,
eq. `eq:forKnuthLong`) if `γ = α β` for some rightmost derivation
`S ⇒* α A w₁ ⇒ α β w₁` with `A → β ∈ 𝒫` and `w₁ ∈ T*`. -/
def IsCharacteristicString (g : ContextFreeGrammar T) (γ : List (Symbol T g.NT)) : Prop :=
  ∃ r ∈ g.rules, ∃ (α : List (Symbol T g.NT)) (w₁ : List T),
    γ = α ++ r.output ∧
    RightDerives g [Symbol.nonterminal g.initial]
      (α ++ [Symbol.nonterminal r.input] ++ w₁.map Symbol.terminal)

/-- The language of characteristic strings of `g` over the vocabulary `Symbol T g.NT`. -/
def characteristicStrings (g : ContextFreeGrammar T) : Language (Symbol T g.NT) :=
  { γ | IsCharacteristicString g γ }

/-- Membership characterization of `characteristicStrings g`. -/
theorem mem_characteristicStrings_iff {g : ContextFreeGrammar T} {γ : List (Symbol T g.NT)} :
    γ ∈ characteristicStrings g ↔
      ∃ r ∈ g.rules, ∃ (α : List (Symbol T g.NT)) (w₁ : List T),
        γ = α ++ r.output ∧
        RightDerives g [Symbol.nonterminal g.initial]
          (α ++ [Symbol.nonterminal r.input] ++ w₁.map Symbol.terminal) :=
  Iff.rfl

end CharacteristicStrings

end Papers.arxiv_1807_05555
