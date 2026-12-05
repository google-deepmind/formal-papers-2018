module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.ReducedSystem

/-!
# Concrete Grammars `𝒢₁`, `𝒢₂` and Strict Hierarchy `SLR(1) ⊂ LALR(1) ⊂ LR(1)`

This module instantiates the full theory on the paper's running grammar `𝒢₁` (`main.tex` lines
614–621) and a reduced separating grammar `𝒢₂`, verifying all concrete figures, tables, and
variable values from §§4–6 and establishing the strict inclusion hierarchy `SLR(1) ⊂ LALR(1) ⊂
LR(1)` (`main.tex` lines 602–604).

## Main definitions

- `G1Term`, `G1NT`, `grammarG1`: the running pointer/assignment grammar `𝒢₁` (`S → L = R | R`,
  `L → * R | id`, `R → L`, `main.tex` lines 614–621).
- `G2Term`, `G2NT`, `grammarG2`: reduced grammar `𝒢₂` (`S → a E c | a F d | b F c | b E d`,
  `E → e`, `F → e`) separating `LALR(1)` from `LR(1)`.

## Main results

- `grammarG1_isReduced`: joint non-vacuity witness that `𝒢₁` is reduced.
- `grammarG1_lr0_P0_card`, `grammarG1_lr0_states_card`, `grammarG1_lr0_final_states_card`: exact
  LR(0)-automaton counts for `𝒢₁` (6 items in `P₀`, 10 states, 6 final states; `main.tex`
  lines 735–812).
- `grammarG1_follow_R_eq` and `grammarG1_not_isSLR1`: shift/reduce conflict at `(P₂, =)` in the
  SLR(1) table of `𝒢₁` (`main.tex` lines 815–821).
- `grammarG1_lr1_states_card`, `grammarG1_lr1_final_states_card`, `grammarG1_isLR1`: exact
  LR(1)-automaton counts for `𝒢₁` (14 states, 9 final states; `main.tex` lines 1056–1094).
- `grammarG1_symbolic_spec` and `grammarG1_isLALR1`: exact verification of Fig. 3 and Steps 2–4
  on `𝒢₁` (10 states, 11 variables `x₀..x₁₀`, `Vars_b = [0, 1, 2, 5, 7]`, `RVars = [0, 5]`,
  `val(x₀) = {$}`, `val(x₅) = {=, $}`, and all expanded lookaheads, `main.tex` lines 1639–1727).
- `grammarG2_isReduced`, `grammarG2_isLR1`, `grammarG2_not_isLALR1`: `𝒢₂ ∈ LR(1) \ LALR(1)`.
- `slr1_ssubset_lalr1` and `lalr1_ssubset_lr1`: strict hierarchy `SLR(1) ⊂ LALR(1) ⊂ LR(1)`
  (`main.tex` lines 602–604).
-/

public section

namespace Papers.arxiv_1807_05555

/-! ### Running example `𝒢₁` (`main.tex` lines 614–621) -/

section GrammarG1

/-- Terminal alphabet `{=, *, id}` of running grammar `𝒢₁` (`main.tex` line 614). -/
inductive G1Term : Type
  | eq
  | star
  | id
  deriving DecidableEq, Repr

/-- Nonterminal alphabet `{S, L, R}` of running grammar `𝒢₁` (`main.tex` line 614). -/
inductive G1NT : Type
  | S
  | L
  | R
  deriving DecidableEq, Repr

/-- Production `S → L = R` of `𝒢₁`. -/
@[expose] def g1Rule_S_LeqR : ContextFreeRule G1Term G1NT :=
  ⟨.S, [.nonterminal .L, .terminal .eq, .nonterminal .R]⟩

/-- Production `S → R` of `𝒢₁`. -/
@[expose] def g1Rule_S_R : ContextFreeRule G1Term G1NT :=
  ⟨.S, [.nonterminal .R]⟩

/-- Production `L → * R` of `𝒢₁`. -/
@[expose] def g1Rule_L_starR : ContextFreeRule G1Term G1NT :=
  ⟨.L, [.terminal .star, .nonterminal .R]⟩

/-- Production `L → id` of `𝒢₁`. -/
@[expose] def g1Rule_L_id : ContextFreeRule G1Term G1NT :=
  ⟨.L, [.terminal .id]⟩

/-- Production `R → L` of `𝒢₁`. -/
@[expose] def g1Rule_R_L : ContextFreeRule G1Term G1NT :=
  ⟨.R, [.nonterminal .L]⟩

/-- Running example grammar `𝒢₁` (`main.tex` lines 614–621):
`S → L = R | R`, `L → * R | id`, `R → L`. -/
abbrev grammarG1 : ContextFreeGrammar G1Term where
  NT := G1NT
  initial := .S
  rules := {g1Rule_S_LeqR, g1Rule_S_R, g1Rule_L_starR, g1Rule_L_id, g1Rule_R_L}

private theorem g1_produces_of_rule (r : ContextFreeRule G1Term G1NT) (hr : r ∈ grammarG1.rules)
    (p q : List (Symbol G1Term G1NT)) :
    grammarG1.Produces (p ++ [Symbol.nonterminal r.input] ++ q) (p ++ r.output ++ q) :=
  ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p q⟩

private theorem g1_L_derives_id :
    grammarG1.Derives [Symbol.nonterminal G1NT.L] [Symbol.terminal G1Term.id] :=
  Relation.ReflTransGen.single (by
    simpa [g1Rule_L_id] using g1_produces_of_rule g1Rule_L_id (by simp [grammarG1]) [] [])

private theorem g1_R_derives_id :
    grammarG1.Derives [Symbol.nonterminal G1NT.R] [Symbol.terminal G1Term.id] := by
  have h1 : grammarG1.Produces [Symbol.nonterminal G1NT.R] [Symbol.nonterminal G1NT.L] := by
    simpa [g1Rule_R_L] using g1_produces_of_rule g1Rule_R_L (by simp [grammarG1]) [] []
  exact h1.trans_derives g1_L_derives_id

/-- Joint non-vacuity witness: the running grammar `𝒢₁` is reduced (`IsReduced grammarG1`). -/
theorem grammarG1_isReduced : IsReduced grammarG1 := by
  have hSR : grammarG1.Produces [Symbol.nonterminal G1NT.S] [Symbol.nonterminal G1NT.R] := by
    simpa [g1Rule_S_R] using g1_produces_of_rule g1Rule_S_R (by simp [grammarG1]) [] []
  have hS_id : grammarG1.Derives [Symbol.nonterminal G1NT.S] [Symbol.terminal G1Term.id] :=
    hSR.trans_derives g1_R_derives_id
  rw [isReduced_iff]
  refine ⟨⟨[.id], hS_id⟩, fun r hr ↦ ?_⟩
  simp only [grammarG1, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · -- `S → L = R`: `S ⇒ L = R ⇒* id = id`
    refine ⟨[], [], [.id, .eq, .id], .refl _, ?_⟩
    have h1 : grammarG1.Derives ([Symbol.nonterminal G1NT.L] ++
        [Symbol.terminal G1Term.eq, Symbol.nonterminal G1NT.R])
        ([Symbol.terminal G1Term.id] ++ [Symbol.terminal G1Term.eq, Symbol.nonterminal G1NT.R]) :=
      g1_L_derives_id.append_right _
    have h2 : grammarG1.Derives ([Symbol.terminal G1Term.id, Symbol.terminal G1Term.eq] ++
        [Symbol.nonterminal G1NT.R])
        ([Symbol.terminal G1Term.id, Symbol.terminal G1Term.eq] ++ [Symbol.terminal G1Term.id]) :=
      g1_R_derives_id.append_left _
    simpa [g1Rule_S_LeqR] using h1.trans h2
  · -- `S → R`: `S ⇒ R ⇒* id`
    exact ⟨[], [], [.id], .refl _, by simpa [g1Rule_S_R] using g1_R_derives_id⟩
  · -- `L → * R`: `S ⇒ R ⇒ L ⇒ * R ⇒* * id`
    have hRL : grammarG1.Produces [Symbol.nonterminal G1NT.R] [Symbol.nonterminal G1NT.L] := by
      simpa [g1Rule_R_L] using g1_produces_of_rule g1Rule_R_L (by simp [grammarG1]) [] []
    refine ⟨[], [], [.star, .id], hSR.trans_derives (Relation.ReflTransGen.single hRL), ?_⟩
    have h2 := g1_R_derives_id.append_left [Symbol.terminal G1Term.star]
    simpa [g1Rule_L_starR] using h2
  · -- `L → id`: `S ⇒ R ⇒ L ⇒ id`
    have hRL : grammarG1.Produces [Symbol.nonterminal G1NT.R] [Symbol.nonterminal G1NT.L] := by
      simpa [g1Rule_R_L] using g1_produces_of_rule g1Rule_R_L (by simp [grammarG1]) [] []
    exact ⟨[], [], [.id], hSR.trans_derives (Relation.ReflTransGen.single hRL),
      by simpa [g1Rule_L_id] using Relation.ReflTransGen.refl⟩
  · -- `R → L`: `S ⇒ R ⇒ L ⇒ id`
    exact ⟨[], [], [.id], Relation.ReflTransGen.single hSR,
      by simpa [g1Rule_R_L] using g1_L_derives_id⟩

/-- Small-fuel LR(0) state set of `𝒢₁` (converges in 5 BFS steps). -/
private def g1LR0StatesSmall : Finset (Finset (LR0Item G1Term (Option G1NT))) :=
  buildStates (lr0Step grammarG1) (activeSymbols grammarG1) 5 (lr0Init grammarG1)

private theorem g1LR0States_eq : (lr0Automaton grammarG1).states = g1LR0StatesSmall := by
  have hle : 5 ≤ lr0Bound grammarG1 := by
    have hcard : (allLR0Items (augment grammarG1)).card = 15 := by decide +kernel
    rw [lr0Bound_eq, hcard]; omega
  exact buildStates_eq_of_small_fuel (lr0Step grammarG1) (activeSymbols grammarG1)
    (lr0Init grammarG1) hle (by decide +kernel)

/-- Section 4 (`main.tex` lines 735–749): the initial state `P₀` of `𝒢₁` contains 6 items. -/
theorem grammarG1_lr0_P0_card : (lr0Init grammarG1).card = 6 := by decide +kernel

/-- Section 4 (`main.tex` lines 783–812): the LR(0)-automaton of `𝒢₁` has exactly 10 states. -/
theorem grammarG1_lr0_states_card : (lr0Automaton grammarG1).states.card = 10 := by
  rw [g1LR0States_eq]; decide +kernel

/-- Section 4 (`main.tex` lines 783–812): the LR(0)-automaton of `𝒢₁` has 6 final states. -/
theorem grammarG1_lr0_final_states_card : (lr0Automaton grammarG1).finalStates.card = 6 := by
  rw [CharacteristicAutomaton.finalStates_eq, g1LR0States_eq]
  decide +kernel

/-- Section 4 (`main.tex` line 818): `=` belongs to `follow(R)` in `𝒢₁`. -/
theorem grammarG1_follow_R_eq : Lookahead.terminal G1Term.eq ∈ followSet grammarG1 .R := by
  decide +kernel

/-- Section 4 (`main.tex` lines 815–821): `𝒢₁` is NOT SLR(1), due to a shift/reduce conflict
at state `P₂ = lr0Automaton.eval [L]` on lookahead `=`. -/
theorem grammarG1_not_isSLR1 : ¬ IsSLR1 grammarG1 := by
  rw [isSLR1_iff, isConflictFree_iff grammarG1]
  intro hcf
  -- Reach state `P₂` along `[Symbol.nonterminal (some .L)]`
  let P₂ : Finset (LR0Item G1Term (Option G1NT)) :=
    {⟨some .S, [.nonterminal (some .L)], [.terminal .eq, .nonterminal (some .R)]⟩,
     reducingItemOfRule g1Rule_R_L}
  have hP₂_eval : (lr0Automaton grammarG1).eval [Symbol.nonterminal (some .L)] = some P₂ := by
    decide +kernel
  have hP₂_mem : P₂ ∈ (lr0Automaton grammarG1).states :=
    (mem_lr0Automaton_states_iff grammarG1).mpr ⟨[Symbol.nonterminal (some .L)], hP₂_eval⟩
  have hcard : (parsingTable grammarG1 (lr0Automaton grammarG1) (laSLR grammarG1) P₂
      (.terminal .eq)).card ≤ 1 := hcf P₂ hP₂_mem (.terminal .eq)
  have htwo : 2 ≤ (parsingTable grammarG1 (lr0Automaton grammarG1) (laSLR grammarG1) P₂
      (.terminal .eq)).card := by
    decide +kernel
  omega

/-- Small-fuel LR(1) state set of `𝒢₁` (converges in 5 BFS steps). -/
private def g1LR1StatesSmall : Finset (Finset (LR1Item G1Term (Option G1NT))) :=
  buildStates (lr1Step grammarG1) (activeSymbols grammarG1) 5 (lr1Init grammarG1)

private theorem g1LR1States_eq : (lr1Automaton grammarG1).states = g1LR1StatesSmall := by
  have hle : 5 ≤ lr1Bound grammarG1 := by
    have hcard : (allLR0Items (augment grammarG1)).card = 15 := by decide +kernel
    have hact : (activeLookaheads grammarG1).card = 4 := by decide +kernel
    rw [lr1Bound_eq, hcard, hact]
    exact Nat.le_trans (by omega : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
  exact buildStates_eq_of_small_fuel (lr1Step grammarG1) (activeSymbols grammarG1)
    (lr1Init grammarG1) hle (by decide +kernel)

/-- Section 5 (`main.tex` lines 1056–1094): the LR(1)-automaton of `𝒢₁` has 14 states. -/
theorem grammarG1_lr1_states_card : (lr1Automaton grammarG1).states.card = 14 := by
  rw [g1LR1States_eq]; decide +kernel

/-- Section 5 (`main.tex` lines 1056–1094): the LR(1)-automaton of `𝒢₁` has 9 final states. -/
theorem grammarG1_lr1_final_states_card : (lr1Automaton grammarG1).finalStates.card = 9 := by
  rw [CharacteristicAutomaton.finalStates_eq, g1LR1States_eq]
  decide +kernel

/-- Symbol traversal order for `𝒢₁` matching Fig. 3 (`main.tex` lines 1346–1417). -/
@[expose] def g1SymOrder : List (Symbol G1Term (Option G1NT)) :=
  [.nonterminal (some .S), .nonterminal (some .L), .nonterminal (some .R),
   .terminal .star, .terminal .id, .terminal .eq]

/-- Duplicate-free item order for `𝒢₁` placing `S → L · = R` before `R → L ·` (Fig. 3). -/
@[expose] def g1ItemOrder : List (LR0Item G1Term (Option G1NT)) :=
  ([startRule grammarG1, liftRule g1Rule_S_LeqR, liftRule g1Rule_S_R,
    liftRule g1Rule_L_starR, liftRule g1Rule_L_id, liftRule g1Rule_R_L].flatMap fun r ↦
    (listSplits r.output).map fun p ↦ ⟨r.input, p.1, p.2⟩).dedup

private theorem g1SymOrder_cov : ∀ Y ∈ activeSymbols grammarG1, Y ∈ g1SymOrder := by
  decide +kernel

private theorem g1ItemOrder_nd : g1ItemOrder.Nodup := List.nodup_dedup _

private theorem g1ItemOrder_cov :
    ∀ it ∈ allLR0Items (augment grammarG1), it ∈ g1ItemOrder := by
  decide +kernel

/-- Small-fuel Algorithm 4 build for `𝒢₁` (terminates after 10 marked states). -/
private def g1SymSmall : SymBuildState G1Term (Option G1NT) :=
  symBuildLoop grammarG1 g1SymOrder g1ItemOrder 10 (initSymState grammarG1)

private theorem g1Sym_eq :
    buildSymbolic grammarG1 g1SymOrder g1ItemOrder = g1SymSmall := by
  have hle : 10 ≤ lr0Bound grammarG1 := by
    have hcard : (allLR0Items (augment grammarG1)).card = 15 := by decide +kernel
    rw [lr0Bound_eq, hcard]; omega
  exact buildSymbolic_eq_of_small_fuel grammarG1 g1SymOrder g1ItemOrder hle (by decide +kernel)

/-- Section 6 (`main.tex` Fig. 3 & lines 1639–1727): exact verification of Algorithm 4, Step 2,
Algorithm 5, Algorithm 6, and Step 4 on `𝒢₁`:
- 10 symbolic states and 11 variables `x₀..x₁₀`;
- `Vars_b = [0, 1, 2, 5, 7]` and `Vars_r = [3, 4, 6, 8, 9, 10]`;
- `RVars = [0, 5]` with `class = [0, 0, 0, 5, 0]` on `Vars_b`;
- `REqs`: `x₀ .= {$}` and `x₅ .= {=, x₀}`;
- Algorithm 6: `val(x₀) = {$}`, `val(x₅) = {=, $}`;
- Step 4 expanded values: `val(x_i) = {$}` for `i ∈ {1, 2, 3, 4, 7, 10}` and
  `val(x_i) = {=, $}` for `i ∈ {6, 8, 9}`. -/
theorem grammarG1_symbolic_spec :
    let st := buildSymbolic grammarG1 g1SymOrder g1ItemOrder
    let res := reduceSystem grammarG1 st
    let valR := reducedSystemVal grammarG1 st
    let val := lalr1PipelineVal grammarG1 st
    st.states.length = 10 ∧
    st.nextVar = 11 ∧
    varsBypassing grammarG1 st = [0, 1, 2, 5, 7] ∧
    varsReducing grammarG1 st = [3, 4, 6, 8, 9, 10] ∧
    res.rvars = [0, 5] ∧
    ([0, 1, 2, 5, 7].map res.classMap) = [0, 0, 0, 5, 0] ∧
    res.reqs 0 = {Sum.inl Lookahead.eof} ∧
    res.reqs 5 = {Sum.inl (Lookahead.terminal .eq), Sum.inr 0} ∧
    valR 0 = {Lookahead.eof} ∧
    valR 5 = {Lookahead.terminal .eq, Lookahead.eof} ∧
    ([0, 1, 2, 3, 4, 7, 10].all fun i ↦ decide (val i = {Lookahead.eof})) = true ∧
    ([5, 6, 8, 9].all fun i ↦
      decide (val i = {Lookahead.terminal .eq, Lookahead.eof})) = true := by
  dsimp only
  rw [g1Sym_eq]
  decide +kernel

/-- Section 6 (`main.tex` lines 603–604 & 1714–1727): `𝒢₁` is LALR(1), proved via the complete
computable symbolic pipeline (Algorithms 4 → 5 → 6 → Step 4). -/
theorem grammarG1_isLALR1 : IsLALR1 grammarG1 := by
  rw [← lalr1_pipeline_isConflictFree_iff_isLALR1 grammarG1 grammarG1_isReduced
    g1SymOrder_cov g1ItemOrder_nd g1ItemOrder_cov]
  rw [← checkConflictFree_eq_true_iff grammarG1]
  · let A₁ : CharacteristicAutomaton G1Term (Option G1NT)
        (Finset (SymbolicItem G1Term (Option G1NT) ℕ)) :=
      { states := g1SymSmall.states.toFinset
        initial := initSymP0 grammarG1
        step := symStep g1SymSmall
        proj := prj
        initial_mem := by
          rw [← g1Sym_eq, ← symAutomaton_states grammarG1 g1SymOrder_cov g1ItemOrder_nd
            g1ItemOrder_cov, ← symAutomaton_initial grammarG1 g1SymOrder_cov g1ItemOrder_nd
            g1ItemOrder_cov]
          exact (symAutomaton grammarG1 g1SymOrder_cov g1ItemOrder_nd g1ItemOrder_cov).initial_mem
        step_mem := by
          rw [← g1Sym_eq, ← symAutomaton_states grammarG1 g1SymOrder_cov g1ItemOrder_nd
            g1ItemOrder_cov, ← symAutomaton_step grammarG1 g1SymOrder_cov g1ItemOrder_nd
            g1ItemOrder_cov]
          exact (symAutomaton grammarG1 g1SymOrder_cov g1ItemOrder_nd g1ItemOrder_cov).step_mem }
    have hA : symAutomaton grammarG1 g1SymOrder_cov g1ItemOrder_nd g1ItemOrder_cov = A₁ := by
      ext1
      · exact (symAutomaton_states grammarG1 _ _ _).trans (by rw [g1Sym_eq])
      · exact symAutomaton_initial grammarG1 _ _ _
      · exact (symAutomaton_step grammarG1 _ _ _).trans (by rw [g1Sym_eq])
      · exact symAutomaton_proj grammarG1 _ _ _
    rw [hA, g1Sym_eq]
    decide +kernel
  · intro _ _ a _ _
    cases a <;> decide +kernel
  · intro _ _ _ _ l _
    cases l with
    | eof => decide +kernel
    | terminal a => cases a <;> decide +kernel

/-- Section 5 (`main.tex` lines 1056–1094): `𝒢₁` is LR(1). -/
theorem grammarG1_isLR1 : IsLR1 grammarG1 :=
  isLR1_of_isLALR1 grammarG1 grammarG1_isLALR1

end GrammarG1

/-! ### Separating grammar `𝒢₂ ∈ LR(1) \ LALR(1)` (`main.tex` line 604) -/

section GrammarG2

/-- Terminal alphabet `{a, b, c, d, e}` of the separating grammar `𝒢₂`. -/
inductive G2Term : Type
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

/-- Nonterminal alphabet `{S, E, F}` of the separating grammar `𝒢₂`. -/
inductive G2NT : Type
  | S
  | E
  | F
  deriving DecidableEq, Repr

/-- Production `S → a E c` of `𝒢₂`. -/
@[expose] def g2Rule_aEc : ContextFreeRule G2Term G2NT :=
  ⟨.S, [.terminal .a, .nonterminal .E, .terminal .c]⟩

/-- Production `S → a F d` of `𝒢₂`. -/
@[expose] def g2Rule_aFd : ContextFreeRule G2Term G2NT :=
  ⟨.S, [.terminal .a, .nonterminal .F, .terminal .d]⟩

/-- Production `S → b F c` of `𝒢₂`. -/
@[expose] def g2Rule_bFc : ContextFreeRule G2Term G2NT :=
  ⟨.S, [.terminal .b, .nonterminal .F, .terminal .c]⟩

/-- Production `S → b E d` of `𝒢₂`. -/
@[expose] def g2Rule_bEd : ContextFreeRule G2Term G2NT :=
  ⟨.S, [.terminal .b, .nonterminal .E, .terminal .d]⟩

/-- Production `E → e` of `𝒢₂`. -/
@[expose] def g2Rule_Ee : ContextFreeRule G2Term G2NT :=
  ⟨.E, [.terminal .e]⟩

/-- Production `F → e` of `𝒢₂`. -/
@[expose] def g2Rule_Fe : ContextFreeRule G2Term G2NT :=
  ⟨.F, [.terminal .e]⟩

/-- Standard reduced grammar `𝒢₂` separating `LALR(1)` from `LR(1)`:
`S → a E c | a F d | b F c | b E d`, `E → e`, `F → e`. -/
abbrev grammarG2 : ContextFreeGrammar G2Term where
  NT := G2NT
  initial := .S
  rules := {g2Rule_aEc, g2Rule_aFd, g2Rule_bFc, g2Rule_bEd, g2Rule_Ee, g2Rule_Fe}

private theorem g2_produces_of_rule (r : ContextFreeRule G2Term G2NT) (hr : r ∈ grammarG2.rules)
    (p q : List (Symbol G2Term G2NT)) :
    grammarG2.Produces (p ++ [Symbol.nonterminal r.input] ++ q) (p ++ r.output ++ q) :=
  ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p q⟩

private theorem g2_E_derives_e :
    grammarG2.Derives [Symbol.nonterminal G2NT.E] [Symbol.terminal G2Term.e] :=
  Relation.ReflTransGen.single (by
    simpa [g2Rule_Ee] using g2_produces_of_rule g2Rule_Ee (by simp [grammarG2]) [] [])

private theorem g2_F_derives_e :
    grammarG2.Derives [Symbol.nonterminal G2NT.F] [Symbol.terminal G2Term.e] :=
  Relation.ReflTransGen.single (by
    simpa [g2Rule_Fe] using g2_produces_of_rule g2Rule_Fe (by simp [grammarG2]) [] [])

/-- `𝒢₂` is a reduced context-free grammar (`IsReduced grammarG2`). -/
theorem grammarG2_isReduced : IsReduced grammarG2 := by
  have haEc : grammarG2.Produces [Symbol.nonterminal G2NT.S]
      [.terminal .a, .nonterminal .E, .terminal .c] := by
    simpa [g2Rule_aEc] using g2_produces_of_rule g2Rule_aEc (by simp [grammarG2]) [] []
  have haFd : grammarG2.Produces [Symbol.nonterminal G2NT.S]
      [.terminal .a, .nonterminal .F, .terminal .d] := by
    simpa [g2Rule_aFd] using g2_produces_of_rule g2Rule_aFd (by simp [grammarG2]) [] []
  have hE_ac : grammarG2.Derives [.terminal .a, .nonterminal .E, .terminal .c]
      ([G2Term.a, .e, .c].map Symbol.terminal) := by
    simpa using (g2_E_derives_e.append_right [.terminal .c]).append_left [.terminal .a]
  have hF_ad : grammarG2.Derives [.terminal .a, .nonterminal .F, .terminal .d]
      ([G2Term.a, .e, .d].map Symbol.terminal) := by
    simpa using (g2_F_derives_e.append_right [.terminal .d]).append_left [.terminal .a]
  rw [isReduced_iff]
  refine ⟨⟨[.a, .e, .c], haEc.trans_derives hE_ac⟩, fun r hr ↦ ?_⟩
  simp only [grammarG2, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], [], [.a, .e, .c], .refl _, by simpa [g2Rule_aEc] using hE_ac⟩
  · exact ⟨[], [], [.a, .e, .d], .refl _, by simpa [g2Rule_aFd] using hF_ad⟩
  · refine ⟨[], [], [.b, .e, .c], .refl _, ?_⟩
    simpa [g2Rule_bFc] using (g2_F_derives_e.append_right [.terminal .c]).append_left [.terminal .b]
  · refine ⟨[], [], [.b, .e, .d], .refl _, ?_⟩
    simpa [g2Rule_bEd] using (g2_E_derives_e.append_right [.terminal .d]).append_left [.terminal .b]
  · exact ⟨[.terminal .a], [.terminal .c], [.a, .e, .c], Relation.ReflTransGen.single haEc,
      by simpa [g2Rule_Ee] using Relation.ReflTransGen.refl⟩
  · exact ⟨[.terminal .a], [.terminal .d], [.a, .e, .d], Relation.ReflTransGen.single haFd,
      by simpa [g2Rule_Fe] using Relation.ReflTransGen.refl⟩

/-- Small-fuel LR(1) state set of `𝒢₂` (converges in 4 BFS steps). -/
private def g2LR1StatesSmall : Finset (Finset (LR1Item G2Term (Option G2NT))) :=
  buildStates (lr1Step grammarG2) (activeSymbols grammarG2) 4 (lr1Init grammarG2)

private theorem g2LR1States_eq : (lr1Automaton grammarG2).states = g2LR1StatesSmall := by
  have hle : 4 ≤ lr1Bound grammarG2 := by
    have hcard : (allLR0Items (augment grammarG2)).card = 22 := by decide +kernel
    have hact : (activeLookaheads grammarG2).card = 6 := by decide +kernel
    rw [lr1Bound_eq, hcard, hact]
    exact Nat.le_trans (by omega : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  exact buildStates_eq_of_small_fuel (lr1Step grammarG2) (activeSymbols grammarG2)
    (lr1Init grammarG2) hle (by decide +kernel)

/-- `𝒢₂` is LR(1). -/
theorem grammarG2_isLR1 : IsLR1 grammarG2 := by
  rw [isLR1_iff, ← checkConflictFree_eq_true_iff grammarG2]
  · rw [checkConflictFree_eq, g2LR1States_eq]
    decide +kernel
  · intro _ _ t _ _
    cases t <;> decide +kernel
  · intro _ _ _ _ l _
    cases l with
    | eof => decide +kernel
    | terminal t => cases t <;> decide +kernel

/-- `𝒢₂` is NOT LALR(1): merging the LR(1) states reached on `a e` and `b e` creates a
reduce/reduce conflict between `E → e` and `F → e` on terminal `c`. -/
theorem grammarG2_not_isLALR1 : ¬ IsLALR1 grammarG2 := by
  rw [isLALR1_iff]
  -- Reach the two LR(1) states `L₁` (on `[a, e]`) and `L₂` (on `[b, e]`) sharing projection `R`
  let path1 : List (Symbol G2Term (Option G2NT)) := [.terminal .a, .terminal .e]
  let path2 : List (Symbol G2Term (Option G2NT)) := [.terminal .b, .terminal .e]
  let L₁ : Finset (LR1Item G2Term (Option G2NT)) :=
    {⟨reducingItemOfRule g2Rule_Ee, {.terminal .c}⟩,
     ⟨reducingItemOfRule g2Rule_Fe, {.terminal .d}⟩}
  let L₂ : Finset (LR1Item G2Term (Option G2NT)) :=
    {⟨reducingItemOfRule g2Rule_Ee, {.terminal .d}⟩,
     ⟨reducingItemOfRule g2Rule_Fe, {.terminal .c}⟩}
  have hL₁_eval : (lr1Automaton grammarG2).eval path1 = some L₁ := by decide +kernel
  have hL₂_eval : (lr1Automaton grammarG2).eval path2 = some L₂ := by decide +kernel
  have hL₁_mem : L₁ ∈ (lr1Automaton grammarG2).states :=
    (mem_lr1Automaton_states_iff grammarG2).mpr ⟨path1, hL₁_eval⟩
  have hL₂_mem : L₂ ∈ (lr1Automaton grammarG2).states :=
    (mem_lr1Automaton_states_iff grammarG2).mpr ⟨path2, hL₂_eval⟩
  have hR_mem : prj L₁ ∈ (lr0Automaton grammarG2).states := prj_mem_lr0_of_mem_lr1 grammarG2 hL₁_mem
  have hprj_eq : prj L₂ = prj L₁ := by decide +kernel
  let M := mergeClass grammarG2 (prj L₁)
  have hM_mem : M ∈ (lrm1Automaton grammarG2).states := Finset.mem_image_of_mem _ hR_mem
  -- Both `ParseAction.reduce g2Rule_Ee` and `ParseAction.reduce g2Rule_Fe` lie in this cell!
  have hredE : ParseAction.reduce g2Rule_Ee ∈
      parsingTable grammarG2 (lrm1Automaton grammarG2) (laLRm grammarG2) M (.terminal .c) := by
    rw [reduce_mem_parsingTable_terminal_iff grammarG2]
    refine ⟨by simp, ?_, ?_⟩
    · rw [lrm1Automaton_proj, prj_mergeClass grammarG2 hR_mem]
      decide +kernel
    · rw [laLRm_apply, lookaheadOf_mergeClass grammarG2 (prj L₁)]
      refine Finset.mem_biUnion.mpr ⟨L₁, Finset.mem_filter.mpr ⟨hL₁_mem, rfl⟩, ?_⟩
      decide +kernel
  have hredF : ParseAction.reduce g2Rule_Fe ∈
      parsingTable grammarG2 (lrm1Automaton grammarG2) (laLRm grammarG2) M (.terminal .c) := by
    rw [reduce_mem_parsingTable_terminal_iff grammarG2]
    refine ⟨by simp, ?_, ?_⟩
    · rw [lrm1Automaton_proj, prj_mergeClass grammarG2 hR_mem]
      decide +kernel
    · rw [laLRm_apply, lookaheadOf_mergeClass grammarG2 (prj L₁)]
      refine Finset.mem_biUnion.mpr ⟨L₂, Finset.mem_filter.mpr ⟨hL₂_mem, hprj_eq⟩, ?_⟩
      decide +kernel
  have hne : g2Rule_Ee ≠ g2Rule_Fe := by decide +kernel
  exact not_isConflictFree_of_reduceReduce grammarG2 hM_mem
    ((hasReduceReduceConflict_iff grammarG2).mpr ⟨g2Rule_Ee, g2Rule_Fe, hne, hredE, hredF⟩)

end GrammarG2

/-! ### Strict grammar-class hierarchy `SLR(1) ⊂ LALR(1) ⊂ LR(1)` (§3, `main.tex` lines 602–604) -/

section Hierarchy

/-- Section 3 strict inclusion (`main.tex` lines 602–604): `SLR(1) ⊂ LALR(1)`, witnessed by the
reduced running grammar `𝒢₁`. -/
theorem slr1_ssubset_lalr1 :
    (∀ (T : Type) [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT],
      IsSLR1 g → IsLALR1 g) ∧
    ∃ (T : Type) (_ : DecidableEq T) (g : ContextFreeGrammar T) (_ : DecidableEq g.NT),
      IsReduced g ∧ IsLALR1 g ∧ ¬ IsSLR1 g :=
  ⟨fun _ _ g _ h ↦ isLALR1_of_isSLR1 g h,
    G1Term, inferInstance, grammarG1, inferInstance,
    grammarG1_isReduced, grammarG1_isLALR1, grammarG1_not_isSLR1⟩

/-- Section 3 strict inclusion (`main.tex` lines 602–604): `LALR(1) ⊂ LR(1)`, witnessed by the
reduced grammar `𝒢₂`. -/
theorem lalr1_ssubset_lr1 :
    (∀ (T : Type) [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT],
      IsLALR1 g → IsLR1 g) ∧
    ∃ (T : Type) (_ : DecidableEq T) (g : ContextFreeGrammar T) (_ : DecidableEq g.NT),
      IsReduced g ∧ IsLR1 g ∧ ¬ IsLALR1 g :=
  ⟨fun _ _ g _ h ↦ isLR1_of_isLALR1 g h,
    G2Term, inferInstance, grammarG2, inferInstance,
    grammarG2_isReduced, grammarG2_isLR1, grammarG2_not_isLALR1⟩

end Hierarchy

end Papers.arxiv_1807_05555
