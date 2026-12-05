module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_1807_05555.Automata
import Mathlib.Data.Fintype.Option

/-!
# Viable Prefixes, Knuth's Regularity Theorem, and `SLR(1) ⊆ LALR(1)`

This module proves the core semantic theorems connecting bottom-up characteristic automata to
rightmost derivations in Paola Quaglia's *Briefly on Bottom-up* (`arXiv:1807.05555`):

## Main definitions

- `characteristicDFA`: finite deterministic automaton over `Symbol T g.NT` derived from the
  LR(0)-automaton `lr0Automaton g`, accepting `characteristicStrings g`.
- `headLookahead`: lookahead symbol `$` or `a` extracted from the head of a terminal suffix `w`.

## Main results

- `mem_lr0_eval_iff_viable_prefix`: fundamental LR(0)-item characterization of viable prefixes for
  reduced grammars (§2 & §4, `main.tex` lines 405–422 & 691–704).
- `characteristicDFA_accepts` and `isRegular_characteristicStrings`: **Knuth's Regularity Theorem**
  (`main.tex` lines 414–422, eq. `eq:forKnuthLong`) — the set of characteristic strings of a reduced
  context-free grammar is a regular language.
- `mem_lr1_eval_iff_viable_prefix`: fundamental LR(1)-item characterization of viable prefixes with
  1-symbol lookahead (§5, `main.tex` lines 900–916).
- `lr1_lookahead_subset_follow`, `lrm1_lookahead_subset_follow`, and `isLALR1_of_isSLR1`: every
  LR(1) and LRm(1) lookahead set is contained in `follow`, hence `SLR(1) ⊆ LALR(1)` (§3,
  `main.tex` line 603).
-/

public section

namespace Papers.arxiv_1807_05555

/-! ### List splitting helper -/

private theorem split_three_list {α : Type*} {p m q a b : List α} {x : α}
    (heq : p ++ m ++ q = a ++ [x] ++ b) :
    (∃ p₂, p = a ++ [x] ++ p₂ ∧ b = p₂ ++ m ++ q) ∨
    (∃ m₁ m₂, m = m₁ ++ [x] ++ m₂ ∧ a = p ++ m₁ ∧ b = m₂ ++ q) ∨
    (∃ q₁, q = q₁ ++ [x] ++ b ∧ a = p ++ m ++ q₁) := by
  have hlen : a.length < (p ++ m ++ q).length := by
    rw [heq]; simp
  have hget : (p ++ m ++ q)[a.length]'hlen = x := by
    simp [heq]
  by_cases h1 : a.length < p.length
  · refine Or.inl ⟨p.drop (a.length + 1), ?_, ?_⟩
    · have hp_a : a = p.take a.length := by
        have := congrArg (List.take a.length) heq
        simpa [List.take_append_of_le_length (Nat.le_of_lt h1), List.take_left,
          List.append_assoc] using this.symm
      have hpx : p[a.length]'h1 = x := by
        simpa [List.getElem_append_left h1, List.append_assoc] using hget
      have := (List.take_append_drop a.length p).symm
      rw [List.drop_eq_getElem_cons h1, hpx, ← hp_a] at this
      simpa [List.append_assoc] using this
    · have := congrArg (List.drop (a.length + 1)) heq
      have hle : a.length + 1 ≤ p.length := h1
      simpa [List.drop_append_of_le_length hle, List.append_assoc] using this.symm
  · push Not at h1
    by_cases h2 : a.length < p.length + m.length
    · set k := a.length - p.length
      have hk : k < m.length := by omega
      refine Or.inr (Or.inl ⟨m.take k, m.drop (k + 1), ?_, ?_, ?_⟩)
      · have hmx : m[k]'hk = x := by
          have hget' : ((p ++ m) ++ q)[a.length]'hlen = x := hget
          rw [List.getElem_append_left (by simp [List.length_append]; omega),
            List.getElem_append_right h1] at hget'
          exact hget'
        have := (List.take_append_drop k m).symm
        rw [List.drop_eq_getElem_cons hk, hmx] at this
        simpa [List.append_assoc] using this
      · have := congrArg (List.take a.length) heq
        have hpm : a.length ≤ (p ++ m).length := by simp [List.length_append]; omega
        rw [List.take_append_of_le_length hpm, List.take_append,
          List.take_of_length_le h1] at this
        simpa [k, List.take_left, List.append_assoc] using this.symm
      · have := congrArg (List.drop (a.length + 1)) heq
        have hpm : a.length + 1 ≤ (p ++ m).length := by simp [List.length_append]; omega
        rw [List.drop_append_of_le_length hpm, List.drop_append,
          List.drop_of_length_le (by omega)] at this
        have hsub : a.length + 1 - p.length = k + 1 := by omega
        rw [hsub] at this
        simpa [List.append_assoc] using this.symm
    · push Not at h2
      set k := a.length - (p.length + m.length)
      have hlen' : a.length < p.length + m.length + q.length := by
        simp only [List.length_append] at hlen; omega
      have hk : k < q.length := by omega
      refine Or.inr (Or.inr ⟨q.take k, ?_, ?_⟩)
      · have hqx : q[k]'hk = x := by
          have hget' : ((p ++ m) ++ q)[a.length]'hlen = x := hget
          rw [List.getElem_append_right (by simp [List.length_append]; omega)] at hget'
          simpa [k, List.length_append] using hget'
        have hb : b = q.drop (k + 1) := by
          have := congrArg (List.drop (a.length + 1)) heq
          rw [List.drop_append,
            List.drop_of_length_le (by simp [List.length_append]; omega)] at this
          have hsub : a.length + 1 - (p ++ m).length = k + 1 := by
            simp [List.length_append]; omega
          rw [hsub] at this
          simpa [List.append_assoc] using this.symm
        have := (List.take_append_drop k q).symm
        rw [List.drop_eq_getElem_cons hk, hqx, ← hb] at this
        simpa [List.append_assoc] using this
      · have := congrArg (List.take a.length) heq
        rw [List.take_append, List.take_of_length_le (by simp [List.length_append]; omega)] at this
        have hsub : a.length - (p ++ m).length = k := by simp [List.length_append, k]
        rw [hsub] at this
        simpa [List.take_left, List.append_assoc] using this.symm

/-! ### Fundamental Theorem of LR(0)-items (§2 & §4) -/

section LR0ViablePrefix

variable {T : Type*} [DecidableEq T]

/-- Advancing an LR(0)-automaton state along a prefix `μ₂` of an item's suffix. -/
theorem lr0_eval_advance (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {γ μ₁ μ₂ ν : List (Symbol T (Option g.NT))} {A : Option g.NT}
    {P : Finset (LR0Item T (Option g.NT))}
    (heval : (lr0Automaton g).eval γ = some P)
    (hit : (⟨A, μ₁, μ₂ ++ ν⟩ : LR0Item T (Option g.NT)) ∈ P) :
    ∃ Q, (lr0Automaton g).eval (γ ++ μ₂) = some Q ∧
      (⟨A, μ₁ ++ μ₂, ν⟩ : LR0Item T (Option g.NT)) ∈ Q := by
  induction μ₂ generalizing γ μ₁ P with
  | nil => exact ⟨P, by simpa using heval, by simpa using hit⟩
  | cons Y μ₂' ih =>
    have hmem_gk : (⟨A, μ₁ ++ [Y], μ₂' ++ ν⟩ : LR0Item T (Option g.NT)) ∈ gotoKernel0 P Y :=
      mem_gotoKernel0_iff.mpr ⟨μ₁, hit, rfl⟩
    have hne : (gotoKernel0 P Y).Nonempty := ⟨_, hmem_gk⟩
    have hstep : (lr0Automaton g).eval (γ ++ [Y]) =
        some (closure0 (augment g) (gotoKernel0 P Y)) := by
      rw [CharacteristicAutomaton.eval_append_singleton, heval, Option.bind_some,
        lr0Automaton_step, lr0Step_eq]
      simp [hne]
    have hit' : (⟨A, μ₁ ++ [Y], μ₂' ++ ν⟩ : LR0Item T (Option g.NT)) ∈
        closure0 (augment g) (gotoKernel0 P Y) :=
      subset_closure0 (augment g) (gotoKernel0 P Y) hmem_gk
    rcases ih hstep hit' with ⟨Q, hQ, hmemQ⟩
    exact ⟨Q, by simpa [List.append_assoc] using hQ, by simpa [List.append_assoc] using hmemQ⟩

/-- Backward LR(0) invariant: every nonterminal appearing in a rightmost sentential form of `𝒢'`
has all its initial items in the LR(0)-state reached by the prefix to its left. -/
private theorem lr0_eval_of_rightDerives (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {s : List (Symbol T (Option g.NT))}
    (hder : RightDerives (augment g) [Symbol.nonterminal none] s) :
    ∀ {α δ : List (Symbol T (Option g.NT))} {A : Option g.NT},
      s = α ++ [Symbol.nonterminal A] ++ δ →
      ∃ P, (lr0Automaton g).eval α = some P ∧
        ∀ r ∈ (augment g).rules, r.input = A →
          (⟨A, [], r.output⟩ : LR0Item T (Option g.NT)) ∈ P := by
  induction hder with
  | refl =>
    intro α δ A heq
    cases α with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      refine ⟨lr0Init g, rfl, fun r hr hA ↦ ?_⟩
      have hrstart : r = startRule g := (augment_rule_lhs_none_iff g hr).mp hA
      subst hrstart
      exact subset_closure0 (augment g) {initialItem0 g} (Finset.mem_singleton_self _)
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      cases xs <;> simp at heq
  | tail _ step ih =>
    intro α δ A heq
    rcases rightProduces_iff.mp step with ⟨r', hr', p, w', rfl, rfl⟩
    rcases split_three_list heq with
      ⟨p₂, rfl, rfl⟩ | ⟨μ₁, β, hrout, rfl, rfl⟩ | ⟨q₁, hq, _⟩
    · exact ih (α := α) (δ := p₂ ++ [Symbol.nonterminal r'.input] ++ w'.map Symbol.terminal)
        (by simp [List.append_assoc])
    · rcases ih (α := p) (δ := w'.map Symbol.terminal) rfl with ⟨P₁, hP₁, hmem₁⟩
      have hit₁ : (⟨r'.input, [], μ₁ ++ (Symbol.nonterminal A :: β)⟩ :
          LR0Item T (Option g.NT)) ∈ P₁ := by
        have := hmem₁ r' hr' rfl
        simpa [hrout] using this
      rcases lr0_eval_advance g hP₁ hit₁ with ⟨P, hP, hitP⟩
      refine ⟨P, hP, fun r hr hA ↦ ?_⟩
      have hPstate : P ∈ (lr0Automaton g).states := (mem_lr0Automaton_states_iff g).mpr ⟨_, hP⟩
      rw [lr0Automaton_eq_closure0_kernel g hPstate]
      apply closure0Step_subset_closure0 (augment g)
      rw [← lr0Automaton_eq_closure0_kernel g hPstate]
      refine (mem_closure0Step_iff (augment g)).mpr ⟨rfl, ?_, _, hitP, β, rfl⟩
      subst hA; exact hr
    · exfalso
      have hmem : (Symbol.nonterminal A : Symbol T (Option g.NT)) ∈ w'.map Symbol.terminal := by
        rw [hq]; simp
      simp at hmem

/-- Forward closure preservation of the viable-prefix invariant on reduced grammars. -/
private theorem lr0_viable_of_closure0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) (γ : List (Symbol T (Option g.NT)))
    {K : Finset (LR0Item T (Option g.NT))}
    (hK : ∀ it ∈ K, it.toRule ∈ (augment g).rules ∧
      ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
        γ = α ++ it.before ∧
        RightDerives (augment g) [Symbol.nonterminal none]
          (α ++ [Symbol.nonterminal it.lhs] ++ w.map Symbol.terminal)) :
    ∀ it ∈ closure0 (augment g) K, it.toRule ∈ (augment g).rules ∧
      ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
        γ = α ++ it.before ∧
        RightDerives (augment g) [Symbol.nonterminal none]
          (α ++ [Symbol.nonterminal it.lhs] ++ w.map Symbol.terminal) := by
  classical
  have hg' : IsReduced (augment g) := hg.toAugment
  let Q : Finset (LR0Item T (Option g.NT)) :=
    (allLR0Items (augment g)).filter fun it ↦
      ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
        γ = α ++ it.before ∧
        RightDerives (augment g) [Symbol.nonterminal none]
          (α ++ [Symbol.nonterminal it.lhs] ++ w.map Symbol.terminal)
  have hsub : closure0 (augment g) K ⊆ Q := by
    apply closure0_minimal (augment g)
    · intro it hit
      rcases hK it hit with ⟨hr, hex⟩
      exact Finset.mem_filter.mpr ⟨(mem_allLR0Items_iff (augment g)).mpr hr, hex⟩
    · intro it hit
      rcases (mem_closure0Step_iff (augment g)).mp hit with ⟨hbef, hr, it', hit', β, ha⟩
      rcases Finset.mem_filter.mp hit' with ⟨hit'all, α, w, hγ, hder⟩
      have hit'rule : it'.toRule ∈ (augment g).rules :=
        (mem_allLR0Items_iff (augment g)).mp hit'all
      have hβ_der : ∃ wβ : List T, (augment g).Derives β (wβ.map Symbol.terminal) := by
        apply derives_terminal_of_forall_mem
        intro X hX
        apply hg'.derives_terminal_of_mem_output hit'rule
        rw [LR0Item.toRule_output, ha]; simp [hX]
      rcases hβ_der with ⟨wβ, hwβ⟩
      have hwβ_rm : RightDerives (augment g) β (wβ.map Symbol.terminal) :=
        rightDerives_terminal_iff_derives.mpr hwβ
      have hstep : RightProduces (augment g)
          (α ++ [Symbol.nonterminal it'.lhs] ++ w.map Symbol.terminal)
          (α ++ (it'.before ++ [Symbol.nonterminal it.lhs] ++ β) ++ w.map Symbol.terminal) := by
        refine rightProduces_iff.mpr ⟨it'.toRule, hit'rule, α, w, rfl, ?_⟩
        rw [LR0Item.toRule_output, ha]; simp [List.append_assoc]
      have hmid : RightDerives (augment g) [Symbol.nonterminal none]
          ((γ ++ [Symbol.nonterminal it.lhs]) ++ β ++ w.map Symbol.terminal) := by
        have := hder.tail hstep
        simpa [hγ, List.append_assoc] using this
      have htail : RightDerives (augment g)
          ((γ ++ [Symbol.nonterminal it.lhs]) ++ β ++ w.map Symbol.terminal)
          ((γ ++ [Symbol.nonterminal it.lhs]) ++
            wβ.map Symbol.terminal ++ w.map Symbol.terminal) := by
        rw [List.append_assoc (γ ++ [Symbol.nonterminal it.lhs]),
          List.append_assoc (γ ++ [Symbol.nonterminal it.lhs])]
        exact (hwβ_rm.append_right_terminal w).append_left (γ ++ [Symbol.nonterminal it.lhs])
      have hfinal : RightDerives (augment g) [Symbol.nonterminal none]
          (γ ++ [Symbol.nonterminal it.lhs] ++ (wβ ++ w).map Symbol.terminal) := by
        simpa [List.append_assoc, List.map_append] using hmid.trans htail
      refine Finset.mem_filter.mpr ⟨(mem_allLR0Items_iff (augment g)).mpr ?_,
        γ, wβ ++ w, by simp [hbef], hfinal⟩
      rcases it with ⟨ilhs, ibef, iaft⟩
      simp only at hbef hr ⊢
      subst hbef
      simpa [LR0Item.toRule_mk] using hr
  intro it hit
  rcases Finset.mem_filter.mp (hsub hit) with ⟨hall, hex⟩
  exact ⟨(mem_allLR0Items_iff (augment g)).mp hall, hex⟩

/-- Fundamental Theorem of LR(0)-items (§2 & §4, `main.tex` lines 405–422 & 691–704):
for a reduced grammar `𝒢`, an LR(0)-item `A → β₁ · β₂` belongs to the LR(0)-automaton state
reached on string `γ` if and only if `A → β₁ β₂ ∈ 𝒫'` and `γ = α β₁` for some rightmost derivation
`S' ⇒*_R α A w` with `w ∈ T*`. -/
theorem mem_lr0_eval_iff_viable_prefix (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) (γ : List (Symbol T (Option g.NT))) (it : LR0Item T (Option g.NT)) :
    (∃ P, (lr0Automaton g).eval γ = some P ∧ it ∈ P) ↔
      it.toRule ∈ (augment g).rules ∧
        ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
          γ = α ++ it.before ∧
          RightDerives (augment g) [Symbol.nonterminal none]
            (α ++ [Symbol.nonterminal it.lhs] ++ w.map Symbol.terminal) := by
  constructor
  · rintro ⟨P, hP, hit⟩
    suffices ∀ γ' Q, (lr0Automaton g).eval γ' = some Q →
        ∀ j ∈ Q, j.toRule ∈ (augment g).rules ∧
          ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
            γ' = α ++ j.before ∧
            RightDerives (augment g) [Symbol.nonterminal none]
              (α ++ [Symbol.nonterminal j.lhs] ++ w.map Symbol.terminal) from
      this γ P hP it hit
    intro γ'
    induction γ' using List.reverseRecOn with
    | nil =>
      intro Q hQ
      rw [CharacteristicAutomaton.eval_nil, lr0Automaton_initial, Option.some.injEq] at hQ
      subst hQ
      apply lr0_viable_of_closure0 g hg []
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      refine ⟨(mem_augment_rules_iff g).mpr (Or.inl rfl), [], [], rfl, ?_⟩
      simpa [initialItem0_eq] using (Relation.ReflTransGen.refl :
        RightDerives (augment g) [Symbol.nonterminal none] [Symbol.nonterminal none])
    | append_singleton γ₁ Y ih =>
      intro Q hQ
      rw [CharacteristicAutomaton.eval_append_singleton, lr0Automaton_step] at hQ
      cases hmid : (lr0Automaton g).eval γ₁ with
      | none => simp [hmid] at hQ
      | some P₁ =>
        simp only [hmid, Option.bind_some, lr0Step_eq] at hQ
        split_ifs at hQ with hne
        simp only [Option.some.injEq] at hQ
        subst hQ
        apply lr0_viable_of_closure0 g hg (γ₁ ++ [Y])
        intro j hj
        rcases mem_gotoKernel0_iff.mp hj with ⟨μ, hmem, hbef⟩
        rcases ih P₁ hmid ⟨j.lhs, μ, Y :: j.after⟩ hmem with ⟨hrule, α, w, hγ₁, hder⟩
        refine ⟨?_, α, w, ?_, hder⟩
        · rcases j with ⟨jlhs, jbef, jaft⟩
          simp only at hbef hrule ⊢
          subst hbef
          simpa [LR0Item.toRule_mk, List.append_assoc] using hrule
        · simp [hγ₁, hbef, List.append_assoc]
  · rintro ⟨hrule, α, w, rfl, hder⟩
    rcases lr0_eval_of_rightDerives g hder rfl with ⟨P₁, hP₁, hmem₁⟩
    have hit₁ : (⟨it.lhs, [], it.before ++ it.after⟩ : LR0Item T (Option g.NT)) ∈ P₁ :=
      hmem₁ it.toRule hrule rfl
    rcases lr0_eval_advance g hP₁ hit₁ with ⟨P, hP, hitP⟩
    exact ⟨P, hP, by simpa using hitP⟩

end LR0ViablePrefix

/-! ### Knuth's Regularity Theorem (`main.tex` lines 414–422, eq. `eq:forKnuthLong`) -/

section KnuthRegularity

variable {T : Type*} [DecidableEq T]

/-- Lifting a rightmost derivation in `𝒢` into `𝒢'`. -/
private theorem rightDerives_augment_of_rightDerives (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {u v : List (Symbol T g.NT)} (h : RightDerives g u v) :
    RightDerives (augment g) (u.map liftSymbol) (v.map liftSymbol) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    rcases rightProduces_iff.mp step with ⟨r, hr, p, w, rfl, rfl⟩
    refine ih.tail (rightProduces_iff.mpr ⟨liftRule r,
      (mem_augment_rules_iff g).mpr (Or.inr ⟨r, hr, rfl⟩), p.map liftSymbol, w, ?_, ?_⟩)
    · have hmap : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
        simp [List.map_map, Function.comp_def, liftSymbol_terminal]
      simp [List.map_append, liftSymbol_nonterminal, liftRule_input, hmap]
    · have hmap : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
        simp [List.map_map, Function.comp_def, liftSymbol_terminal]
      simp [List.map_append, liftRule_output, hmap]

/-- Characterization of `characteristicStrings g` (eq. `eq:forKnuthLong`) via reducing items
reached in the LR(0)-automaton `lr0Automaton g`. -/
theorem mem_characteristicStrings_iff_lr0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) (γ : List (Symbol T g.NT)) :
    γ ∈ characteristicStrings g ↔
      ∃ P, (lr0Automaton g).eval (γ.map liftSymbol) = some P ∧
        ∃ r ∈ g.rules, reducingItemOfRule r ∈ P := by
  rw [mem_characteristicStrings_iff]
  constructor
  · rintro ⟨r, hr, α, w, rfl, hder⟩
    have hstep0 : RightProduces (augment g) [Symbol.nonterminal none]
        [Symbol.nonterminal (some g.initial)] := by
      refine rightProduces_iff.mpr ⟨startRule g, (mem_augment_rules_iff g).mpr (Or.inl rfl),
        [], [], rfl, by simp [startRule_output]⟩
    have hlift := rightDerives_augment_of_rightDerives g hder
    have hmap_w : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, liftSymbol_terminal]
    have hder' : RightDerives (augment g) [Symbol.nonterminal none]
        (α.map liftSymbol ++ [Symbol.nonterminal (some r.input)] ++ w.map Symbol.terminal) := by
      have h0 := Relation.ReflTransGen.head hstep0 hlift
      simpa [List.map_append, liftSymbol_nonterminal, hmap_w] using h0
    have hrule' : (reducingItemOfRule r).toRule ∈ (augment g).rules := by
      have hEq : (reducingItemOfRule r).toRule = liftRule r := by
        rw [reducingItemOfRule_eq, LR0Item.toRule_mk, List.append_nil]
        exact ContextFreeRule.ext (liftRule_input r).symm (liftRule_output r).symm
      rw [hEq]
      exact (mem_augment_rules_iff g).mpr (Or.inr ⟨r, hr, rfl⟩)
    rcases (mem_lr0_eval_iff_viable_prefix g hg ((α ++ r.output).map liftSymbol)
        (reducingItemOfRule r)).mpr ⟨hrule', α.map liftSymbol, w, by
          simp [reducingItemOfRule_eq, List.map_append], hder'⟩ with ⟨P, hP, hitP⟩
    exact ⟨P, hP, r, hr, hitP⟩
  · rintro ⟨P, hP, r, hr, hitP⟩
    rcases (mem_lr0_eval_iff_viable_prefix g hg (γ.map liftSymbol)
        (reducingItemOfRule r)).mp ⟨P, hP, hitP⟩ with ⟨_, α', w, hγeq, hder'⟩
    simp only [reducingItemOfRule_eq] at hγeq hder'
    let α : List (Symbol T g.NT) := γ.take α'.length
    have hα_map : α.map liftSymbol = α' := by
      have := congrArg (List.take α'.length) hγeq
      simpa [α, List.map_take, List.take_left] using this
    have hγ_split : γ = α ++ r.output := by
      apply List.map_injective_iff.mpr liftSymbol_injective
      simpa [List.map_append, hα_map] using hγeq
    -- Strip the initial `S' → S` step from `hder'`
    have hmap_w : (w.map Symbol.terminal).map (@liftSymbol T g.NT) = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, liftSymbol_terminal]
    have htarget : α' ++ [Symbol.nonterminal (some r.input)] ++ w.map Symbol.terminal =
        (α ++ [Symbol.nonterminal r.input] ++ w.map Symbol.terminal).map liftSymbol := by
      simp [List.map_append, hα_map, liftSymbol_nonterminal, hmap_w]
    rw [htarget] at hder'
    rcases Relation.ReflTransGen.cases_head hder' with heq | ⟨mid, hstep, hrest⟩
    · exfalso
      have hmem : (Symbol.nonterminal none : Symbol T (Option g.NT)) ∈
          (α ++ [Symbol.nonterminal r.input] ++ w.map Symbol.terminal).map liftSymbol := by
        rw [← heq]; simp
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨x, _, hx⟩
      cases x with
      | terminal a => rw [liftSymbol_terminal] at hx; cases hx
      | nonterminal A => rw [liftSymbol_nonterminal] at hx; cases hx
    · rcases rightProduces_iff.mp hstep with ⟨r₀, hr₀, p₀, w₀, hp0, rfl⟩
      have hp0_nil : p₀ = [] ∧ w₀ = [] ∧ r₀.input = none := by
        cases p₀ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hp0
          rcases hp0 with ⟨hr0, hw0⟩
          have hw0_nil : w₀ = [] := by
            cases w₀ with
            | nil => rfl
            | cons _ _ => simp at hw0
          exact ⟨rfl, hw0_nil, hr0.symm⟩
        | cons _ ps =>
          simp only [List.cons_append, List.cons.injEq] at hp0
          cases ps <;> simp at hp0
      rcases hp0_nil with ⟨rfl, rfl, hr0_in⟩
      have hr0_eq : r₀ = startRule g := (augment_rule_lhs_none_iff g hr₀).mp hr0_in
      subst hr0_eq
      simp only [List.nil_append, List.map_nil, List.append_nil, startRule_output] at hrest
      have hinit : [Symbol.nonterminal (some g.initial)] =
          ([Symbol.nonterminal g.initial] : List (Symbol T g.NT)).map liftSymbol := rfl
      rw [hinit] at hrest
      rcases rightDerives_of_augment_lift g hrest with ⟨v, hveq, hvder⟩
      have hv : v = α ++ [Symbol.nonterminal r.input] ++ w.map Symbol.terminal :=
        (List.map_injective_iff.mpr liftSymbol_injective) hveq.symm
      exact ⟨r, hr, α, w, hγ_split, hv ▸ hvder⟩

/-- Finite deterministic automaton recognizing `characteristicStrings g` (with dead sink `none`),
constructed directly from `(lr0Automaton g)`. -/
@[expose] def characteristicDFA (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    DFA (Symbol T g.NT) (Option {P // P ∈ (lr0Automaton g).states}) where
  start := some ⟨(lr0Automaton g).initial, (lr0Automaton g).initial_mem⟩
  step
    | none, _ => none
    | some ⟨P, hP⟩, Y =>
      match h : (lr0Automaton g).step P (liftSymbol Y) with
      | none => none
      | some Q => some ⟨Q, (lr0Automaton g).step_mem P hP _ Q h⟩
  accept := {s | ∃ P hP, s = some ⟨P, hP⟩ ∧ ∃ r ∈ g.rules, reducingItemOfRule r ∈ P}

/-- Exact evaluation correspondence between `characteristicDFA g` and `(lr0Automaton g).eval`. -/
theorem characteristicDFA_eval (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (γ : List (Symbol T g.NT)) :
    ((characteristicDFA g).eval γ).map Subtype.val =
      (lr0Automaton g).eval (γ.map liftSymbol) := by
  induction γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton γ₁ Y ih =>
    rw [DFA.eval_append_singleton, List.map_append, List.map_singleton,
      CharacteristicAutomaton.eval_append_singleton]
    cases hdfa : (characteristicDFA g).eval γ₁ with
    | none =>
      have h0 : (lr0Automaton g).eval (γ₁.map liftSymbol) = none := by
        simpa [hdfa] using ih.symm
      simp [characteristicDFA, h0]
    | some s =>
      rcases s with ⟨P, hP⟩
      have h0 : (lr0Automaton g).eval (γ₁.map liftSymbol) = some P := by
        simpa [hdfa] using ih.symm
      rw [h0, Option.bind_some]
      dsimp only [characteristicDFA]
      split <;> rename_i heq <;> simp [heq]

/-- `characteristicDFA g` accepts precisely `characteristicStrings g` for every reduced grammar. -/
theorem characteristicDFA_accepts (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) :
    (characteristicDFA g).accepts = characteristicStrings g := by
  ext γ
  rw [DFA.mem_accepts, mem_characteristicStrings_iff_lr0 g hg γ]
  constructor
  · rintro ⟨P, hP, heq, r, hr, hit⟩
    have hev := characteristicDFA_eval g γ
    rw [heq, Option.map_some] at hev
    exact ⟨P, hev.symm, r, hr, hit⟩
  · rintro ⟨P, hev, r, hr, hit⟩
    have hdfa := characteristicDFA_eval g γ
    rw [hev] at hdfa
    cases hst : (characteristicDFA g).eval γ with
    | none => simp [hst] at hdfa
    | some s =>
      rcases s with ⟨P', hP'⟩
      simp only [hst, Option.map_some, Option.some.injEq] at hdfa
      subst hdfa
      exact ⟨P', hP', rfl, r, hr, hit⟩

/-- **Knuth's Regularity Theorem** (`main.tex` lines 414–422, eq. `eq:forKnuthLong`):
for every reduced context-free grammar `𝒢`, the language of characteristic strings
`characteristicStrings 𝒢` is regular. -/
theorem isRegular_characteristicStrings {T : Type*} (g : ContextFreeGrammar T)
    (hg : IsReduced g) :
    (characteristicStrings g).IsRegular := by
  classical
  rw [Language.isRegular_iff]
  exact ⟨Option {P // P ∈ (lr0Automaton g).states}, inferInstance,
    characteristicDFA g, characteristicDFA_accepts g hg⟩

end KnuthRegularity

/-! ### Fundamental Theorem of LR(1)-items (§5, `main.tex` lines 900–916) -/

section LR1ViablePrefix

variable {T : Type*} [DecidableEq T]

/-- Lookahead symbol determined by the first terminal of a terminal suffix `w` (`$` if `w = []`). -/
@[expose] def headLookahead : List T → Lookahead T
  | [] => Lookahead.eof
  | a :: _ => Lookahead.terminal a

/-- Advancing an LR(1)-automaton state along a prefix `μ₂` of an item's suffix preserves the
lookahead symbol `d`. -/
theorem lr1_eval_advance (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {γ μ₁ μ₂ ν : List (Symbol T (Option g.NT))} {A : Option g.NT} {d : Lookahead T}
    {L : Finset (LR1Item T (Option g.NT))}
    (heval : (lr1Automaton g).eval γ = some L)
    (hd : d ∈ lookaheadOf L ⟨A, μ₁, μ₂ ++ ν⟩) :
    ∃ L', (lr1Automaton g).eval (γ ++ μ₂) = some L' ∧
      d ∈ lookaheadOf L' ⟨A, μ₁ ++ μ₂, ν⟩ := by
  induction μ₂ generalizing γ μ₁ L with
  | nil => exact ⟨L, by simpa using heval, by simpa using hd⟩
  | cons Y μ₂' ih =>
    rcases mem_lookaheadOf_iff.mp hd with ⟨it, hit, hcore, hd_it⟩
    have hit_eq : it = ⟨⟨A, μ₁, Y :: (μ₂' ++ ν)⟩, it.lookahead⟩ :=
      LookaheadItem.ext hcore rfl
    have hmem_gk : (⟨⟨A, μ₁ ++ [Y], μ₂' ++ ν⟩, it.lookahead⟩ : LR1Item T (Option g.NT)) ∈
        gotoKernel L Y :=
      mem_gotoKernel_iff.mpr ⟨μ₁, hit_eq ▸ hit, rfl⟩
    have hne : (gotoKernel L Y).Nonempty := ⟨_, hmem_gk⟩
    have hstep : (lr1Automaton g).eval (γ ++ [Y]) =
        some (closure1 (augment g) Lookahead.terminal (gotoKernel L Y)) := by
      rw [CharacteristicAutomaton.eval_append_singleton, heval, Option.bind_some,
        lr1Automaton_step, lr1Step_eq]
      simp [hne]
    have hd' : d ∈ lookaheadOf (closure1 (augment g) Lookahead.terminal (gotoKernel L Y))
        ⟨A, μ₁ ++ [Y], μ₂' ++ ν⟩ := by
      rw [mem_lookaheadOf_closure1_iff (g := augment g)]
      apply itemsToPairs_subset_closure1Pairs (g := augment g)
      exact mem_itemsToPairs_iff.mpr ⟨_, hmem_gk, rfl, hd_it⟩
    rcases ih hstep hd' with ⟨L', hL', hdL'⟩
    exact ⟨L', by simpa [List.append_assoc] using hL', by simpa [List.append_assoc] using hdL'⟩

/-- Every reachable LR(1)-state is closed under `closure1` (equals `closure1` of its kernel). -/
theorem lr1_state_closure1_closed (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : L ∈ (lr1Automaton g).states)
    {core : LR0Item T (Option g.NT)} {d : Lookahead T}
    (hd : d ∈ lookaheadOf L core) {B : Option g.NT} {β : List (Symbol T (Option g.NT))}
    (ha : core.after = Symbol.nonterminal B :: β)
    {r : ContextFreeRule T (Option g.NT)} (hr : r ∈ (augment g).rules) (hB : r.input = B)
    {e : Lookahead T} (he : e ∈ firstWithLookahead (augment g) Lookahead.terminal β d) :
    e ∈ lookaheadOf L ⟨B, [], r.output⟩ := by
  have hstep_cl : ∀ {K : Finset (LR1Item T (Option g.NT))},
      prj K ⊆ allLR0Items (augment g) →
      d ∈ lookaheadOf (closure1 (augment g) Lookahead.terminal K) core →
      e ∈ lookaheadOf (closure1 (augment g) Lookahead.terminal K) ⟨B, [], r.output⟩ := by
    intro K hKval hdK
    rcases mem_lookaheadOf_iff.mp hdK with ⟨it, hit, hcore, hd_it⟩
    have hit_ha : it.core.after = Symbol.nonterminal B :: β := by rw [hcore, ha]
    rcases closure1_closed (g := augment g) Lookahead.terminal hKval hit hit_ha hr hB with
      ⟨Γ, hΓmem, hΓsub⟩
    refine mem_lookaheadOf_iff.mpr ⟨⟨⟨B, [], r.output⟩, Γ⟩, hΓmem, rfl, hΓsub ?_⟩
    exact Finset.mem_biUnion.mpr ⟨d, hd_it, he⟩
  rcases (mem_lr1Automaton_states_iff g).mp hL with ⟨γ, hγ⟩
  cases γ using List.reverseRecOn with
  | nil =>
    rw [CharacteristicAutomaton.eval_nil, lr1Automaton_initial, Option.some.injEq] at hγ
    subst hγ
    rw [lr1Init_eq] at hd ⊢
    refine hstep_cl ?_ hd
    intro c hc
    rcases mem_prj_iff.mp hc with ⟨_, hmem, rfl⟩
    simp only [Finset.mem_singleton] at hmem
    subst hmem
    exact (mem_allLR0Items_iff (augment g)).mpr ((mem_augment_rules_iff g).mpr (Or.inl rfl))
  | append_singleton γ₁ Y =>
    rw [CharacteristicAutomaton.eval_append_singleton, lr1Automaton_step] at hγ
    cases hmid : (lr1Automaton g).eval γ₁ with
    | none => simp [hmid] at hγ
    | some P₁ =>
      simp only [hmid, Option.bind_some, lr1Step_eq] at hγ
      split_ifs at hγ with hne
      simp only [Option.some.injEq] at hγ
      subst hγ
      have hP1 : P₁ ∈ (lr1Automaton g).states := (mem_lr1Automaton_states_iff g).mpr ⟨γ₁, hmid⟩
      have hP1prj : prj P₁ ⊆ allLR0Items (augment g) :=
        lr0Automaton_state_subset_all g (prj_mem_lr0_of_mem_lr1 g hP1)
      refine hstep_cl ?_ hd
      rw [prj_gotoKernel]
      exact gotoKernel0_subset_allLR0Items (augment g) hP1prj Y

/-- Backward LR(1) invariant generalizing the suffix to an arbitrary string `δ` deriving `w`. -/
private theorem lr1_eval_of_rightDerives (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {s : List (Symbol T (Option g.NT))}
    (hder : RightDerives (augment g) [Symbol.nonterminal none] s) :
    ∀ {α δ : List (Symbol T (Option g.NT))} {A : Option g.NT} {w : List T},
      s = α ++ [Symbol.nonterminal A] ++ δ →
      (augment g).Derives δ (w.map Symbol.terminal) →
      ∃ L, (lr1Automaton g).eval α = some L ∧
        ∀ r ∈ (augment g).rules, r.input = A →
          headLookahead w ∈ lookaheadOf L ⟨A, [], r.output⟩ := by
  induction hder with
  | refl =>
    intro α δ A w heq hδ
    cases α with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hw : w = [] := by
        have h0 : ([] : List (Symbol T (Option g.NT))) = ([] : List T).map Symbol.terminal := rfl
        rw [h0] at hδ
        have := derives_map_terminal_eq hδ
        cases w with
        | nil => rfl
        | cons _ _ => simp at this
      subst hw
      refine ⟨lr1Init g, rfl, fun r hr hA ↦ ?_⟩
      have hrstart : r = startRule g := (augment_rule_lhs_none_iff g hr).mp hA
      subst hrstart
      rw [lr1Init_eq, mem_lookaheadOf_closure1_iff (g := augment g)]
      apply itemsToPairs_subset_closure1Pairs
      rw [mem_itemsToPairs_iff]
      refine ⟨⟨initialItem0 g, {Lookahead.eof}⟩, Finset.mem_singleton_self _, ?_,
        Finset.mem_singleton_self _⟩
      rw [initialItem0_eq, startRule_output]
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      cases xs <;> simp at heq
  | tail _ step ih =>
    intro α δ A w heq hδ
    rcases rightProduces_iff.mp step with ⟨r', hr', p, w', rfl, rfl⟩
    rcases split_three_list heq with
      ⟨p₂, rfl, rfl⟩ | ⟨μ₁, β, hrout, rfl, rfl⟩ | ⟨q₁, hq, _⟩
    · have hstep' : (augment g).Produces
          (p₂ ++ [Symbol.nonterminal r'.input] ++ w'.map Symbol.terminal)
          (p₂ ++ r'.output ++ w'.map Symbol.terminal) :=
        ⟨r', hr', ContextFreeRule.rewrites_of_exists_parts r' p₂ (w'.map Symbol.terminal)⟩
      exact ih (α := α) (δ := p₂ ++ [Symbol.nonterminal r'.input] ++ w'.map Symbol.terminal)
        (by simp [List.append_assoc]) (hstep'.trans_derives hδ)
    · rcases derives_append_terminal_iff.mp hδ with ⟨wβ, w'', hw_eq, hwβ, hw''⟩
      have hw''_eq : w'' = w' := by
        have := derives_map_terminal_eq hw''
        exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) this
      subst w''
      rcases ih (α := p) (δ := w'.map Symbol.terminal) (w := w') rfl (.refl _) with
        ⟨L₁, hL₁, hmem₁⟩
      have hd₁ : headLookahead w' ∈
          lookaheadOf L₁ ⟨r'.input, [], μ₁ ++ (Symbol.nonterminal A :: β)⟩ := by
        have := hmem₁ r' hr' rfl
        simpa [hrout] using this
      rcases lr1_eval_advance g hL₁ hd₁ with ⟨L, hL, hdL⟩
      refine ⟨L, hL, fun r hr hA ↦ ?_⟩
      have hLstate : L ∈ (lr1Automaton g).states := (mem_lr1Automaton_states_iff g).mpr ⟨_, hL⟩
      refine lr1_state_closure1_closed g hLstate hdL rfl hr hA ?_
      cases wβ with
      | nil =>
        have hnull : isNullable (augment g) β = true :=
          (isNullable_eq_true_iff (augment g)).mpr
            ((nullable_iff (augment g) β).mpr (by simpa using hwβ))
        exact (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mpr
          (Or.inr ⟨hnull, by simp [hw_eq]⟩)
      | cons a wβ' =>
        have ha : a ∈ firstTerms (augment g) β :=
          (mem_firstTerms_iff (augment g)).mpr
            ((derivesHeadTerm_iff (augment g) β a).mpr
              ⟨wβ'.map Symbol.terminal, by simpa using hwβ⟩)
        exact (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mpr
          (Or.inl ⟨a, ha, by simp [hw_eq, headLookahead]⟩)
    · exfalso
      have hmem : (Symbol.nonterminal A : Symbol T (Option g.NT)) ∈ w'.map Symbol.terminal := by
        rw [hq]; simp
      simp at hmem

/-- Forward closure preservation of the LR(1) viable-prefix invariant on reduced grammars. -/
private theorem lr1_viable_of_closure1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) (γ : List (Symbol T (Option g.NT)))
    {K : Finset (LR1Item T (Option g.NT))}
    (hK : ∀ it ∈ K, it.core.toRule ∈ (augment g).rules ∧
      ∀ d ∈ it.lookahead, ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
        γ = α ++ it.core.before ∧
        RightDerives (augment g) [Symbol.nonterminal none]
          (α ++ [Symbol.nonterminal it.core.lhs] ++ w.map Symbol.terminal) ∧
        headLookahead w = d) :
    ∀ core d, d ∈ lookaheadOf (closure1 (augment g) Lookahead.terminal K) core →
      core.toRule ∈ (augment g).rules ∧
        ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
          γ = α ++ core.before ∧
          RightDerives (augment g) [Symbol.nonterminal none]
            (α ++ [Symbol.nonterminal core.lhs] ++ w.map Symbol.terminal) ∧
          headLookahead w = d := by
  have hg' : IsReduced (augment g) := hg.toAugment
  have hKval : prj K ⊆ allLR0Items (augment g) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨it, hit, rfl⟩
    exact (mem_allLR0Items_iff (augment g)).mpr (hK it hit).1
  -- Induct on `lfpStep` of `closure1Pairs`
  suffices ∀ n (S : Finset (LR0Item T (Option g.NT) × Lookahead T)),
      (∀ p ∈ S, p.1.toRule ∈ (augment g).rules ∧
        ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
          γ = α ++ p.1.before ∧
          RightDerives (augment g) [Symbol.nonterminal none]
            (α ++ [Symbol.nonterminal p.1.lhs] ++ w.map Symbol.terminal) ∧
          headLookahead w = p.2) →
      ∀ p ∈ lfpStep (closure1PairStep (augment g) Lookahead.terminal) n S,
        p.1.toRule ∈ (augment g).rules ∧
        ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
          γ = α ++ p.1.before ∧
          RightDerives (augment g) [Symbol.nonterminal none]
            (α ++ [Symbol.nonterminal p.1.lhs] ++ w.map Symbol.terminal) ∧
          headLookahead w = p.2 by
    intro core d hd
    rw [mem_lookaheadOf_closure1_iff (g := augment g)] at hd
    refine this _ (itemsToPairs K) ?_ (core, d) hd
    intro p hp
    rcases mem_itemsToPairs_iff.mp hp with ⟨it, hit, hcore, he⟩
    exact ⟨hcore ▸ (hK it hit).1, hcore ▸ (hK it hit).2 p.2 he⟩
  intro n
  induction n with
  | zero => intro S hS p hp; exact hS p hp
  | succ m ih =>
    intro S hS p hp
    rw [lfpStep_succ] at hp
    split_ifs at hp
    · exact hS p hp
    · refine ih (S ∪ closure1PairStep (augment g) Lookahead.terminal S) ?_ p hp
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hS q h1
      · rcases (mem_closure1PairStep_iff (augment g) Lookahead.terminal).mp h2 with
          ⟨hbef, hr, u, hu, β, ha, hfw⟩
        rcases hS u hu with ⟨hu_rule, α, w, hγ, hder, hhead⟩
        have hq_rule : q.1.toRule ∈ (augment g).rules := by
          rcases q with ⟨⟨qlhs, qbef, qaft⟩, _⟩
          simp only at hbef hr ⊢
          subst hbef
          simpa [LR0Item.toRule_mk] using hr
        have hstep : RightProduces (augment g)
            (α ++ [Symbol.nonterminal u.1.lhs] ++ w.map Symbol.terminal)
            (α ++ (u.1.before ++ [Symbol.nonterminal q.1.lhs] ++ β) ++ w.map Symbol.terminal) := by
          refine rightProduces_iff.mpr ⟨u.1.toRule, hu_rule, α, w, rfl, ?_⟩
          rw [LR0Item.toRule_output, ha]; simp [List.append_assoc]
        have hmid : RightDerives (augment g) [Symbol.nonterminal none]
            ((γ ++ [Symbol.nonterminal q.1.lhs]) ++ β ++ w.map Symbol.terminal) := by
          simpa [hγ, List.append_assoc] using hder.tail hstep
        have hβ_case : ∃ wβ : List T,
            (augment g).Derives β (wβ.map Symbol.terminal) ∧ headLookahead (wβ ++ w) = q.2 := by
          rcases (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mp hfw with
            ⟨a, ha_f, hqa⟩ | ⟨hnull, hqu⟩
          · have hβ_red : ∀ X ∈ β,
                ∃ w₀ : List T, (augment g).Derives [X] (w₀.map Symbol.terminal) :=
              fun X hX ↦ hg'.derives_terminal_of_mem_output hu_rule
                (by rw [LR0Item.toRule_output, ha]; simp [hX])
            rcases (firstTerm_iff).mp
                ((mem_firstTerms_iff_firstTerm (augment g) hg' hβ_red).mp ha_f) with
              ⟨w₁, hw₁⟩
            exact ⟨a :: w₁, by simpa using hw₁, by simp [headLookahead, hqa]⟩
          · refine ⟨[], ?_, by simpa [hqu] using hhead⟩
            exact (nullable_iff (augment g) β).mp ((isNullable_eq_true_iff (augment g)).mp hnull)
        rcases hβ_case with ⟨wβ, hwβ, hhead'⟩
        have hwβ_rm : RightDerives (augment g) β (wβ.map Symbol.terminal) :=
          rightDerives_terminal_iff_derives.mpr hwβ
        have htail : RightDerives (augment g)
            ((γ ++ [Symbol.nonterminal q.1.lhs]) ++ β ++ w.map Symbol.terminal)
            ((γ ++ [Symbol.nonterminal q.1.lhs]) ++ wβ.map Symbol.terminal ++
              w.map Symbol.terminal) := by
          rw [List.append_assoc (γ ++ [Symbol.nonterminal q.1.lhs]),
            List.append_assoc (γ ++ [Symbol.nonterminal q.1.lhs])]
          exact (hwβ_rm.append_right_terminal w).append_left (γ ++ [Symbol.nonterminal q.1.lhs])
        refine ⟨hq_rule, γ, wβ ++ w, by simp [hbef], ?_, hhead'⟩
        simpa [List.append_assoc, List.map_append] using hmid.trans htail

/-- Fundamental Theorem of LR(1)-items (§5, `main.tex` lines 900–916):
for a reduced grammar `𝒢`, a lookahead symbol `d` belongs to the lookahead set of item
`A → β₁ · β₂` in the LR(1)-automaton state reached on `γ` if and only if `A → β₁ β₂ ∈ 𝒫'` and
`γ = α β₁` for some rightmost derivation `S' ⇒*_R α A w` with `w ∈ T*` and `headLookahead w = d`. -/
theorem mem_lr1_eval_iff_viable_prefix (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) (γ : List (Symbol T (Option g.NT)))
    (core : LR0Item T (Option g.NT)) (d : Lookahead T) :
    (∃ L, (lr1Automaton g).eval γ = some L ∧ d ∈ lookaheadOf L core) ↔
      core.toRule ∈ (augment g).rules ∧
        ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
          γ = α ++ core.before ∧
          RightDerives (augment g) [Symbol.nonterminal none]
            (α ++ [Symbol.nonterminal core.lhs] ++ w.map Symbol.terminal) ∧
          headLookahead w = d := by
  constructor
  · rintro ⟨L, hL, hd⟩
    suffices ∀ γ' Q, (lr1Automaton g).eval γ' = some Q →
        ∀ c e, e ∈ lookaheadOf Q c →
          c.toRule ∈ (augment g).rules ∧
            ∃ (α : List (Symbol T (Option g.NT))) (w : List T),
              γ' = α ++ c.before ∧
              RightDerives (augment g) [Symbol.nonterminal none]
                (α ++ [Symbol.nonterminal c.lhs] ++ w.map Symbol.terminal) ∧
              headLookahead w = e from
      this γ L hL core d hd
    intro γ'
    induction γ' using List.reverseRecOn with
    | nil =>
      intro Q hQ
      rw [CharacteristicAutomaton.eval_nil, lr1Automaton_initial, Option.some.injEq] at hQ
      subst hQ
      apply lr1_viable_of_closure1 g hg []
      intro it hit
      simp only [Finset.mem_singleton] at hit
      subst hit
      refine ⟨(mem_augment_rules_iff g).mpr (Or.inl rfl), fun e he ↦ ?_⟩
      simp only [Finset.mem_singleton] at he
      subst he
      exact ⟨[], [], rfl, by simpa [initialItem0_eq] using (Relation.ReflTransGen.refl :
        RightDerives (augment g) [Symbol.nonterminal none] [Symbol.nonterminal none]), rfl⟩
    | append_singleton γ₁ Y ih =>
      intro Q hQ
      rw [CharacteristicAutomaton.eval_append_singleton, lr1Automaton_step] at hQ
      cases hmid : (lr1Automaton g).eval γ₁ with
      | none => simp [hmid] at hQ
      | some L₁ =>
        simp only [hmid, Option.bind_some, lr1Step_eq] at hQ
        split_ifs at hQ with hne
        simp only [Option.some.injEq] at hQ
        subst hQ
        apply lr1_viable_of_closure1 g hg (γ₁ ++ [Y])
        intro it hit
        rcases mem_gotoKernel_iff.mp hit with ⟨μ, hmem, hbef⟩
        have hrule : it.core.toRule ∈ (augment g).rules := by
          have hL1 := (mem_lr1Automaton_states_iff g).mpr ⟨γ₁, hmid⟩
          have hL1all := lr0Automaton_state_subset_all g (prj_mem_lr0_of_mem_lr1 g hL1)
          have := (mem_allLR0Items_iff (augment g)).mp (hL1all (Finset.mem_image_of_mem _ hmem))
          rcases it with ⟨⟨clhs, cbef, caft⟩, _⟩
          simp only at hbef this ⊢
          subst hbef
          simpa [LR0Item.toRule_mk, List.append_assoc] using this
        refine ⟨hrule, fun e he ↦ ?_⟩
        have he₁ : e ∈ lookaheadOf L₁ ⟨it.core.lhs, μ, Y :: it.core.after⟩ :=
          mem_lookaheadOf_iff.mpr ⟨_, hmem, rfl, he⟩
        rcases ih L₁ hmid _ e he₁ with ⟨_, α, w, hγ₁, hder, hhead⟩
        exact ⟨α, w, by simp [hγ₁, hbef, List.append_assoc], hder, hhead⟩
  · rintro ⟨hrule, α, w, rfl, hder, rfl⟩
    rcases lr1_eval_of_rightDerives g hder rfl (.refl _) with ⟨L₁, hL₁, hmem₁⟩
    have hd₁ : headLookahead w ∈ lookaheadOf L₁ ⟨core.lhs, [], core.before ++ core.after⟩ :=
      hmem₁ core.toRule hrule rfl
    rcases lr1_eval_advance g hL₁ hd₁ with ⟨L, hL, hdL⟩
    exact ⟨L, hL, by simpa using hdL⟩

/-- In a reduced grammar, every item in every state of the LR(1)-automaton has a nonempty
lookahead set. -/
theorem lr1Automaton_lookahead_nonempty (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) {L : Finset (LR1Item T (Option g.NT))} (hL : L ∈ (lr1Automaton g).states)
    {it : LR1Item T (Option g.NT)} (hit : it ∈ L) :
    it.lookahead.Nonempty := by
  rcases (mem_lr1Automaton_states_iff g).mp hL with ⟨γ, hγ⟩
  have hprj : (lr0Automaton g).eval γ = some (prj L) := by
    simpa [hγ] using (lr1_eval_prj g γ).symm
  rcases (mem_lr0_eval_iff_viable_prefix g hg γ it.core).mp
      ⟨prj L, hprj, Finset.mem_image_of_mem _ hit⟩ with ⟨hrule, α, w, hγeq, hder⟩
  rcases (mem_lr1_eval_iff_viable_prefix g hg γ it.core (headLookahead w)).mpr
      ⟨hrule, α, w, hγeq, hder, rfl⟩ with ⟨L', hL', hd⟩
  rw [hγ, Option.some.injEq] at hL'
  subst hL'
  rw [lookaheadOf_eq_of_coreUnique (lr1Automaton_state_coreUnique g hL) hit] at hd
  exact ⟨headLookahead w, hd⟩

end LR1ViablePrefix

/-! ### `SLR(1) ⊆ LALR(1)` (§3, `main.tex` line 603) -/

section SLRSubsetLALR

variable {T : Type*} [DecidableEq T]

/-- `isNullable` in `augment g` on a lifted string `β.map liftSymbol` coincides with `g`. -/
private theorem isNullable_augment_map_lift (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (β : List (Symbol T g.NT)) :
    isNullable (augment g) (β.map liftSymbol) = isNullable g β := by
  apply Bool.eq_iff_iff.mpr
  rw [isNullable_eq_true_iff, isNullable_eq_true_iff, nullable_iff, nullable_iff]
  have hnil : ([] : List (Symbol T (Option g.NT))) = ([] : List (Symbol T g.NT)).map liftSymbol :=
    rfl
  rw [hnil]
  exact augment_derives_lift_iff g

/-- `firstTerms` in `augment g` on a lifted string `β.map liftSymbol` coincides with `g`. -/
private theorem firstTerms_augment_map_lift (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (β : List (Symbol T g.NT)) :
    firstTerms (augment g) (β.map liftSymbol) = firstTerms g β := by
  ext a
  rw [mem_firstTerms_iff, mem_firstTerms_iff, derivesHeadTerm_iff, derivesHeadTerm_iff]
  constructor
  · rintro ⟨s, hs⟩
    have hns : ∀ X ∈ s, X ≠ Symbol.nonterminal none := by
      intro X hX hnone
      subst hnone
      have hmem : (Symbol.nonterminal none : Symbol T (Option g.NT)) ∈
          Symbol.terminal a :: s := List.mem_cons_of_mem _ hX
      -- `Symbol.nonterminal none` never enters a derivation from a lifted string
      have hpres : ∀ {u v : List (Symbol T (Option g.NT))}, (augment g).Derives u v →
          Symbol.nonterminal none ∉ u → Symbol.nonterminal none ∉ v := by
        intro u v hder
        induction hder with
        | refl => exact id
        | tail _ step ih =>
          intro hnu hnv
          rcases step with ⟨r, hr, hrew⟩
          rw [ContextFreeRule.rewrites_iff] at hrew
          rcases hrew with ⟨p, q, rfl, rfl⟩
          simp only [List.mem_append] at hnv
          rcases hnv with (hp | hrout) | hq
          · exact ih hnu (by simp [hp])
          · exact augment_start_not_mem_output g hr hrout
          · exact ih hnu (by simp [hq])
      apply hpres hs _ hmem
      simp only [List.mem_map, not_exists, not_and]
      intro x _ hx
      cases x with
      | terminal a => rw [liftSymbol_terminal] at hx; cases hx
      | nonterminal A => rw [liftSymbol_nonterminal] at hx; cases hx
    -- Lower `s` from `Option g.NT` to `g.NT`
    let lower : Symbol T (Option g.NT) → Symbol T g.NT
      | .terminal t => .terminal t
      | .nonterminal none => .nonterminal g.initial
      | .nonterminal (some B) => .nonterminal B
    have hs_lift : (s.map lower).map liftSymbol = s := by
      rw [List.map_map]
      have hcongr : s.map (liftSymbol ∘ lower) = s.map id := by
        apply List.map_congr_left
        intro X hX
        cases X with
        | terminal t => rfl
        | nonterminal o =>
          cases o with
          | none => exact absurd rfl (hns _ hX)
          | some B => rfl
      simpa using hcongr
    refine ⟨s.map lower, ?_⟩
    apply (augment_derives_lift_iff g).mp
    simpa [List.map_cons, liftSymbol_terminal, hs_lift] using hs
  · rintro ⟨s, hs⟩
    refine ⟨s.map liftSymbol, ?_⟩
    simpa [List.map_cons, liftSymbol_terminal] using (augment_derives_lift_iff g).mpr hs

/-- Lookahead soundness invariant for LR(1)-states: every lookahead symbol for `S'` is `$`, and
every lookahead symbol for `some A` belongs to `followSet g A`. -/
private def ValidLR1Lookahead (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (L : Finset (LR1Item T (Option g.NT))) : Prop :=
  ∀ it ∈ L, ∀ d ∈ it.lookahead,
    match it.core.lhs with
    | none => d = Lookahead.eof
    | some A => d ∈ followSet g A

/-- Pair-level lookahead validity invariant for `closure1Pairs`. -/
private def ValidLR1Pair (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (p : LR0Item T (Option g.NT) × Lookahead T) : Prop :=
  p.1 ∈ allLR0Items (augment g) ∧
    match p.1.lhs with
    | none => p.2 = Lookahead.eof
    | some A => p.2 ∈ followSet g A

/-- `closure1` preserves `ValidLR1Lookahead` unconditionally for any grammar `g`. -/
private theorem closure1_validLR1Lookahead (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {K : Finset (LR1Item T (Option g.NT))} (hKval : prj K ⊆ allLR0Items (augment g))
    (hK : ValidLR1Lookahead g K) :
    ValidLR1Lookahead g (closure1 (augment g) Lookahead.terminal K) := by
  suffices ∀ n (S : Finset (LR0Item T (Option g.NT) × Lookahead T)),
      (∀ p ∈ S, ValidLR1Pair g p) →
      ∀ p ∈ lfpStep (closure1PairStep (augment g) Lookahead.terminal) n S,
        ValidLR1Pair g p by
    intro it hit d hd
    have hmem : (it.core, d) ∈
        closure1Pairs (augment g) Lookahead.terminal K :=
      (mem_lookaheadOf_closure1_iff (g := augment g) Lookahead.terminal K).mp
        (mem_lookaheadOf_iff.mpr ⟨it, hit, rfl, hd⟩)
    exact (this _ (itemsToPairs K) (fun p hp ↦ by
      rcases mem_itemsToPairs_iff.mp hp with ⟨j, hj, hcore, he⟩
      exact ⟨hcore ▸ hKval (Finset.mem_image_of_mem _ hj), hcore ▸ hK j hj p.2 he⟩) (it.core, d)
      hmem).2
  intro n
  induction n with
  | zero => intro S hS p hp; exact hS p hp
  | succ m ih =>
    intro S hS p hp
    rw [lfpStep_succ] at hp
    split_ifs at hp
    · exact hS p hp
    · refine ih (S ∪ closure1PairStep (augment g) Lookahead.terminal S) ?_ p hp
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hS q h1
      · rcases (mem_closure1PairStep_iff (augment g) Lookahead.terminal).mp h2 with
          ⟨hbef, hr, u, hu, β, ha, hfw⟩
        rcases hS u hu with ⟨hu_all, hu_la⟩
        have hq_all : q.1 ∈ allLR0Items (augment g) := by
          rw [mem_allLR0Items_iff]
          rcases q with ⟨⟨qlhs, qbef, qaft⟩, _⟩
          simp only at hbef hr ⊢
          subst hbef
          simpa [LR0Item.toRule_mk] using hr
        refine ⟨hq_all, ?_⟩
        have hu_rule : u.1.toRule ∈ (augment g).rules :=
          (mem_allLR0Items_iff (augment g)).mp hu_all
        -- `q.1.lhs` cannot be `none` since `none` never appears in `u.1.toRule.output`
        cases hqlhs : q.1.lhs with
        | none =>
          exfalso
          apply augment_start_not_mem_output g hu_rule
          rw [LR0Item.toRule_output, ha, hqlhs]; simp
        | some B =>
          cases hulhs : u.1.lhs with
          | none =>
            rw [hulhs] at hu_la
            have hu_start : u.1.toRule = startRule g :=
              (augment_rule_lhs_none_iff g hu_rule).mp hulhs
            have hout : u.1.before ++ Symbol.nonterminal (some B) :: β =
                [Symbol.nonterminal (some g.initial)] := by
              have := congrArg ContextFreeRule.output hu_start
              rw [LR0Item.toRule_output, ha, hqlhs, startRule_output] at this
              exact this
            have hparts : B = g.initial ∧ β = [] := by
              cases hbef_u : u.1.before with
              | nil =>
                simp only [hbef_u, List.nil_append, List.cons.injEq, Symbol.nonterminal.injEq,
                  Option.some.injEq] at hout
                exact hout
              | cons _ bs =>
                simp only [hbef_u, List.cons_append, List.cons.injEq] at hout
                cases bs <;> simp at hout
            rcases hparts with ⟨rfl, rfl⟩
            have hq2 : q.2 = Lookahead.eof := by
              have hnull : isNullable (augment g) [] = true := rfl
              have hft : firstTerms (augment g) [] = ∅ := rfl
              rcases (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mp hfw with
                ⟨a, ha_empty, _⟩ | ⟨_, hqu⟩
              · rw [hft] at ha_empty; cases ha_empty
              · rw [hqu, hu_la]
            rw [hq2]
            exact eof_mem_followSet_initial g
          | some A =>
            rw [hulhs] at hu_la
            rcases (mem_augment_rules_iff g).mp hu_rule with hstart | ⟨r₀, hr₀, hlift⟩
            · have := congrArg ContextFreeRule.input hstart
              rw [LR0Item.toRule_input, hulhs, startRule_input] at this
              cases this
            · have hr0_in : r₀.input = A := by
                have := congrArg ContextFreeRule.input hlift
                rw [LR0Item.toRule_input, hulhs, liftRule_input] at this
                exact Option.some.inj this
              have hr0_out : r₀.output.map liftSymbol =
                  u.1.before ++ Symbol.nonterminal (some B) :: β := by
                have := congrArg ContextFreeRule.output hlift
                rw [LR0Item.toRule_output, ha, hqlhs, liftRule_output] at this
                exact this
              have hlen : u.1.before.length < r₀.output.length := by
                have := congrArg List.length hr0_out
                simp only [List.length_map, List.length_append, List.length_cons] at this
                omega
              let α₀ := r₀.output.take u.1.before.length
              let β₀ := r₀.output.drop (u.1.before.length + 1)
              have hget_B : r₀.output[u.1.before.length]'hlen = Symbol.nonterminal B := by
                have hget := congrArg (fun l ↦ l[u.1.before.length]?) hr0_out
                rw [List.getElem?_map, List.getElem?_eq_getElem hlen,
                  List.getElem?_append_right (Nat.le_refl _)] at hget
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some,
                  Option.some.injEq] at hget
                cases hx : r₀.output[u.1.before.length]'hlen with
                | terminal t => rw [hx, liftSymbol_terminal] at hget; cases hget
                | nonterminal C =>
                  rw [hx, liftSymbol_nonterminal] at hget
                  cases hget
                  rfl
              have hr0_split : r₀.output = α₀ ++ [Symbol.nonterminal B] ++ β₀ := by
                have h := (List.take_append_drop u.1.before.length r₀.output).symm
                rw [List.drop_eq_getElem_cons hlen, hget_B] at h
                simpa [α₀, β₀, List.append_assoc] using h
              have hβ_eq : β = β₀.map liftSymbol := by
                have hdrop := congrArg (List.drop (u.1.before.length + 1)) hr0_out
                have hlen_le : u.1.before.length + 1 ≤
                    (u.1.before ++ [Symbol.nonterminal (some B)]).length := by
                  simp
                have h1 : (u.1.before ++ Symbol.nonterminal (some B) :: β).drop
                    (u.1.before.length + 1) = β := by
                  have : u.1.before ++ Symbol.nonterminal (some B) :: β =
                      (u.1.before ++ [Symbol.nonterminal (some B)]) ++ β := by simp
                  rw [this, List.drop_append_of_le_length hlen_le]
                  simp
                rw [← List.map_drop, h1] at hdrop
                exact hdrop.symm
              rw [hβ_eq, firstWithLookahead_eq, isNullable_augment_map_lift,
                firstTerms_augment_map_lift] at hfw
              split_ifs at hfw with hnull
              · rcases Finset.mem_insert.mp hfw with hqu | himg
                · rw [hqu]
                  exact mem_followSet_of_nullable g hr₀ hr0_split hnull (hr0_in ▸ hu_la)
                · rcases Finset.mem_image.mp himg with ⟨a, ha_f, hqa⟩
                  rw [← hqa]
                  exact terminal_mem_followSet_of_firstTerms g hr₀ hr0_split ha_f
              · rcases Finset.mem_image.mp hfw with ⟨a, ha_f, hqa⟩
                rw [← hqa]
                exact terminal_mem_followSet_of_firstTerms g hr₀ hr0_split ha_f

/-- Every lookahead symbol in every state of the LR(1)-automaton for `A → α · β` belongs to
`followSet g A`. -/
theorem lr1_lookahead_subset_follow (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : L ∈ (lr1Automaton g).states)
    {A : g.NT} {α β : List (Symbol T (Option g.NT))} :
    lookaheadOf L ⟨some A, α, β⟩ ⊆ followSet g A := by
  have hvalid : ValidLR1Lookahead g L := by
    rcases (mem_lr1Automaton_states_iff g).mp hL with ⟨γ, hγ⟩
    suffices ∀ γ' R, (lr1Automaton g).eval γ' = some R → ValidLR1Lookahead g R from
      this γ L hγ
    intro γ'
    induction γ' using List.reverseRecOn with
    | nil =>
      intro R hR
      rw [CharacteristicAutomaton.eval_nil, lr1Automaton_initial, Option.some.injEq] at hR
      subst hR
      apply closure1_validLR1Lookahead g
      · intro c hc
        rcases mem_prj_iff.mp hc with ⟨_, hmem, rfl⟩
        simp only [Finset.mem_singleton] at hmem
        subst hmem
        exact (mem_allLR0Items_iff (augment g)).mpr ((mem_augment_rules_iff g).mpr (Or.inl rfl))
      · intro it hit d hd
        simp only [Finset.mem_singleton] at hit; subst hit
        simpa [initialItem0_eq] using hd
    | append_singleton γ₁ Y ih =>
      intro R hR
      rw [CharacteristicAutomaton.eval_append_singleton, lr1Automaton_step] at hR
      cases hmid : (lr1Automaton g).eval γ₁ with
      | none => simp [hmid] at hR
      | some P₁ =>
        simp only [hmid, Option.bind_some, lr1Step_eq] at hR
        split_ifs at hR with hne
        simp only [Option.some.injEq] at hR
        subst hR
        have hP1 : P₁ ∈ (lr1Automaton g).states := (mem_lr1Automaton_states_iff g).mpr ⟨γ₁, hmid⟩
        have hP1prj : prj P₁ ⊆ allLR0Items (augment g) :=
          lr0Automaton_state_subset_all g (prj_mem_lr0_of_mem_lr1 g hP1)
        apply closure1_validLR1Lookahead g
        · rw [prj_gotoKernel]; exact gotoKernel0_subset_allLR0Items (augment g) hP1prj Y
        · intro it hit d hd
          rcases mem_gotoKernel_iff.mp hit with ⟨μ, hmem, _⟩
          exact ih P₁ hmid ⟨⟨it.core.lhs, μ, Y :: it.core.after⟩, it.lookahead⟩ hmem d hd
  intro d hd
  rcases mem_lookaheadOf_iff.mp hd with ⟨it, hit, hcore, hd_it⟩
  have h := hvalid it hit d hd_it
  simpa [hcore] using h

/-- Every merged LRm(1) lookahead set for a production `r` is contained in `followSet g r.input`. -/
theorem lrm1_lookahead_subset_follow (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {R : Finset (LR0Item T (Option g.NT))} (r : ContextFreeRule T g.NT) :
    laLRm g (mergeClass g R) r ⊆ laSLR g R r := by
  rw [laLRm_apply, laSLR_apply, lookaheadOf_mergeClass]
  intro d hd
  rcases Finset.mem_biUnion.mp hd with ⟨L, hL, hdL⟩
  exact lr1_lookahead_subset_follow g (Finset.mem_filter.mp hL).1 hdL

/-- Section 3 inclusion (`main.tex` line 603): every SLR(1) grammar is LALR(1). -/
theorem isLALR1_of_isSLR1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (h : IsSLR1 g) : IsLALR1 g := by
  rw [isLALR1_iff]
  refine isConflictFree_of_map g prj ?_ ?_ ?_ ?_ ((isSLR1_iff g).mp h)
  · intro M hM
    rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
    rwa [prj_mergeClass g hR]
  · intro M _
    rfl
  · intro M hM Y M' hstep
    rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
    rw [lrm1Automaton_step, lrm1Step_eq, prj_mergeClass g hR] at hstep
    cases hs : lr0Step g R Y with
    | none => simp [hs] at hstep
    | some R' =>
      simp only [hs, Option.map_some, Option.some.injEq] at hstep
      subst hstep
      have hR' : R' ∈ (lr0Automaton g).states := (lr0Automaton g).step_mem R hR Y R' hs
      rw [lr0Automaton_step, prj_mergeClass g hR, prj_mergeClass g hR', hs]
  · intro M hM r _
    rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
    rw [prj_mergeClass g hR]
    exact lrm1_lookahead_subset_follow g r

end SLRSubsetLALR

end Papers.arxiv_1807_05555
