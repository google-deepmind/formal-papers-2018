module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.ViablePrefix
public import Papers.arxiv_1807_05555.DeRemerPennello
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto

/-!
# Symbolic Characteristic Automaton (Algorithm 4)

This module formalizes **Algorithm 4** (`alg:automaton`, `main.tex` lines 1197–1271) and proves
its full structural invariants, termination, and projection bijection onto the LR(0)-automaton
`𝒜_0` (§6, `main.tex` lines 1197–1342). Semantic equivalence with the merged LRm(1)-automaton
`𝒜_m` is established in `SymbolicEquiv.lean`.

## Main definitions

- `SymBuildState`: computable worklist state of Algorithm 4 tracking discovered symbolic states,
  unmarked cursor `nextIdx`, fresh variable counter `nextVar`, defining equations `eqs`, variable
  ownership maps `varState`/`varCore`, and transitions.
- `buildSymbolic`: computable Algorithm 4 parameterized by any symbol traversal order `symOrder`
  and duplicate-free item order `itemOrder`.
- `symAutomaton`: `CharacteristicAutomaton` induced by the output of Algorithm 4.
- `IsSymSolution`: pre-fixed-point predicate for a symbolic lookahead equation system.
- `laLALR`: LALR(1) lookahead function `evalSym val Δ` (`main.tex` lines 1335–1337).

## Main results

- `buildSymbolic_spec`: complete invariant characterization of Algorithm 4 (bijection onto
  `lr0Automaton` via `prj`, unique singleton kernel variables, non-propagation of reducing-item
  variables, strict creation-order dependency for reduced grammars, and soundness/completeness of
  `eqs` and `transitions`).
- `symbolic_states_card_eq_lr0`: the symbolic automaton has the same number of states as `𝒜_0`.
-/

public section

namespace Papers.arxiv_1807_05555

section SymbolicAutomatonDef

/-- Computable state of Algorithm 4 (`alg:automaton`, `main.tex` lines 1197–1271). -/
@[ext]
structure SymBuildState (T N : Type*) [DecidableEq T] [DecidableEq N] where
  /-- Discovered symbolic states in creation (FIFO) order. -/
  states : List (Finset (SymbolicItem T N ℕ))
  /-- Number of already-marked states (`states[0..nextIdx)` are marked). -/
  nextIdx : ℕ
  /-- Next fresh variable index (`Vars = {0, ..., nextVar - 1}`). -/
  nextVar : ℕ
  /-- Defining equations `x .= eqs x` accumulated so far. -/
  eqs : ℕ → Finset (SymLookahead T ℕ)
  /-- LR(0)-projection of the state whose kernel owns variable `x`. -/
  varState : ℕ → Finset (LR0Item T N)
  /-- Kernel LR(0)-item owning variable `x`. -/
  varCore : ℕ → LR0Item T N
  /-- Recorded symbolic transitions `(P, Y, Q)`. -/
  transitions : List (Finset (SymbolicItem T N ℕ) × Symbol T N × Finset (SymbolicItem T N ℕ))

variable {T : Type*} [DecidableEq T]

/-- Initial symbolic state `P₀ = closure₁({[S' → · S, {x₀}]})` (`main.tex` line 1204). -/
@[expose] def initSymP0 (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (SymbolicItem T (Option g.NT) ℕ) :=
  closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) {⟨initialItem0 g, {Sum.inr 0}⟩}

/-- Formula for `initSymP0`. -/
theorem initSymP0_eq (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    initSymP0 g =
      closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) {⟨initialItem0 g, {Sum.inr 0}⟩} := rfl

/-- Initial Algorithm 4 build state (`main.tex` lines 1202–1207). -/
@[expose] def initSymState (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    SymBuildState T (Option g.NT) where
  states := [initSymP0 g]
  nextIdx := 0
  nextVar := 1
  eqs := fun x ↦ if x = 0 then {Sum.inl Lookahead.eof} else ∅
  varState := fun _ ↦ lr0Init g
  varCore := fun _ ↦ initialItem0 g
  transitions := []

/-- Inner body of Algorithm 4 (`main.tex` lines 1219–1264) for one state `P` and one symbol `Y`. -/
@[expose] def symProcessSymbol (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (itemOrder : List (LR0Item T (Option g.NT)))
    (P : Finset (SymbolicItem T (Option g.NT) ℕ)) (Y : Symbol T (Option g.NT))
    (st : SymBuildState T (Option g.NT)) : SymBuildState T (Option g.NT) :=
  let tmp := gotoKernel P Y
  if tmp.Nonempty then
    match st.states.find? fun Q ↦ decide (prj (kernel g Q) = prj tmp) with
    | some Q =>
      { st with
        eqs := fun x ↦
          if x < st.nextVar ∧ st.varState x = prj Q then
            st.eqs x ∪ lookaheadOf tmp (st.varCore x)
          else st.eqs x
        transitions := st.transitions ++ [(P, Y, Q)] }
    | none =>
      let cores := itemOrder.filter fun c ↦ decide (c ∈ prj tmp)
      let Q0 := closure0 (augment g) (prj tmp)
      let newK : Finset (SymbolicItem T (Option g.NT) ℕ) :=
        (cores.zipIdx.map fun p ↦ ⟨p.1, {Sum.inr (st.nextVar + p.2)}⟩).toFinset
      let Q := closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) newK
      { states := st.states ++ [Q]
        nextIdx := st.nextIdx
        nextVar := st.nextVar + cores.length
        eqs := fun x ↦
          if h : st.nextVar ≤ x ∧ x < st.nextVar + cores.length then
            lookaheadOf tmp (cores[x - st.nextVar]'(by omega))
          else st.eqs x
        varState := fun x ↦
          if st.nextVar ≤ x ∧ x < st.nextVar + cores.length then Q0 else st.varState x
        varCore := fun x ↦
          if h : st.nextVar ≤ x ∧ x < st.nextVar + cores.length then
            cores[x - st.nextVar]'(by omega)
          else st.varCore x
        transitions := st.transitions ++ [(P, Y, Q)] }
  else
    st

/-- Outer worklist loop of Algorithm 4 (`main.tex` lines 1209–1266), indexed by fuel `fuel`. -/
@[expose] def symBuildLoop (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (symOrder : List (Symbol T (Option g.NT)))
    (itemOrder : List (LR0Item T (Option g.NT))) :
    ℕ → SymBuildState T (Option g.NT) → SymBuildState T (Option g.NT)
  | 0, st => st
  | fuel + 1, st =>
    if h : st.nextIdx < st.states.length then
      let P := st.states[st.nextIdx]'h
      let st₁ := { st with nextIdx := st.nextIdx + 1 }
      let st₂ := symOrder.foldl (fun s Y ↦ symProcessSymbol g itemOrder P Y s) st₁
      symBuildLoop g symOrder itemOrder fuel st₂
    else
      st

/-- Complete Algorithm 4 (`alg:automaton`, `main.tex` lines 1197–1271) run to termination. -/
@[expose] def buildSymbolic (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (symOrder : List (Symbol T (Option g.NT)))
    (itemOrder : List (LR0Item T (Option g.NT))) : SymBuildState T (Option g.NT) :=
  symBuildLoop g symOrder itemOrder (lr0Bound g) (initSymState g)

/-- Additivity of fuel in `symBuildLoop`. -/
theorem symBuildLoop_add (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (symOrder : List (Symbol T (Option g.NT))) (itemOrder : List (LR0Item T (Option g.NT)))
    (m n : ℕ) (st : SymBuildState T (Option g.NT)) :
    symBuildLoop g symOrder itemOrder (m + n) st =
      symBuildLoop g symOrder itemOrder n (symBuildLoop g symOrder itemOrder m st) := by
  induction m generalizing st with
  | zero => simp [symBuildLoop]
  | succ k ih =>
    rw [Nat.succ_add]
    dsimp only [symBuildLoop]
    split_ifs with h
    · exact ih _
    · cases n with
      | zero => rfl
      | succ j =>
        dsimp only [symBuildLoop]
        simp only [h, ↓reduceDIte]

/-- `symBuildLoop` stops immediately once all discovered states are marked. -/
theorem symBuildLoop_eq_of_done (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (symOrder : List (Symbol T (Option g.NT))) (itemOrder : List (LR0Item T (Option g.NT)))
    {st : SymBuildState T (Option g.NT)} (hdone : ¬ st.nextIdx < st.states.length) (n : ℕ) :
    symBuildLoop g symOrder itemOrder n st = st := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [symBuildLoop]
    simp only [hdone, ↓reduceDIte]

/-- Early-convergence equality for `buildSymbolic` when `k ≤ lr0Bound g` steps already finish. -/
theorem buildSymbolic_eq_of_small_fuel (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (symOrder : List (Symbol T (Option g.NT))) (itemOrder : List (LR0Item T (Option g.NT)))
    {k : ℕ} (hle : k ≤ lr0Bound g)
    (hdone : let st := symBuildLoop g symOrder itemOrder k (initSymState g)
      st.nextIdx = st.states.length) :
    buildSymbolic g symOrder itemOrder =
      symBuildLoop g symOrder itemOrder k (initSymState g) := by
  have heq : lr0Bound g = k + (lr0Bound g - k) := (Nat.add_sub_of_le hle).symm
  rw [buildSymbolic, heq, symBuildLoop_add]
  exact symBuildLoop_eq_of_done g symOrder itemOrder (by omega) (lr0Bound g - k)

/-- Lookup transition function extracted from a finished `SymBuildState`. -/
@[expose] def symStep {N : Type*} [DecidableEq N] (st : SymBuildState T N)
    (P : Finset (SymbolicItem T N ℕ)) (Y : Symbol T N) :
    Option (Finset (SymbolicItem T N ℕ)) :=
  (st.transitions.find? fun t ↦ decide (t.1 = P ∧ t.2.1 = Y)).map fun t ↦ t.2.2

/-- A valuation `v : ℕ → Finset (Lookahead T)` is a solution (pre-fixed point) of the symbolic
equation system `(vars, eqs)` if `evalSym v (eqs x) ⊆ v x` for every `x ∈ vars`. -/
def IsSymSolution (vars : List ℕ) (eqs : ℕ → Finset (SymLookahead T ℕ))
    (v : ℕ → Finset (Lookahead T)) : Prop :=
  ∀ x ∈ vars, evalSym v (eqs x) ⊆ v x

/-- Unfolding characterization of `IsSymSolution`. -/
theorem isSymSolution_iff {vars : List ℕ} {eqs : ℕ → Finset (SymLookahead T ℕ)}
    {v : ℕ → Finset (Lookahead T)} :
    IsSymSolution vars eqs v ↔ ∀ x ∈ vars, evalSym v (eqs x) ⊆ v x :=
  Iff.rfl

/-- Dependency-graph adjacency list induced by `eqs` restricted to `vars`:
`adjOfEqs vars eqs x = [y ∈ vars | y ∈ varsOf (eqs x)]`. -/
@[expose] def adjOfEqs (vars : List ℕ) (eqs : ℕ → Finset (SymLookahead T ℕ)) (x : ℕ) : List ℕ :=
  vars.filter fun y ↦ decide (y ∈ varsOf (eqs x))

omit [DecidableEq T] in
/-- Membership characterization for `adjOfEqs`. -/
theorem mem_adjOfEqs_iff {vars : List ℕ} {eqs : ℕ → Finset (SymLookahead T ℕ)} {x y : ℕ} :
    y ∈ adjOfEqs vars eqs x ↔ y ∈ vars ∧ y ∈ varsOf (eqs x) := by
  simp [adjOfEqs]

/-- Dependency-graph initial value map `init(x) = ground(eqs x)` (`main.tex` line 1601). -/
@[expose] def initOfEqs (eqs : ℕ → Finset (SymLookahead T ℕ)) (x : ℕ) : Finset (Lookahead T) :=
  ground (eqs x)

/-- Least solution of the full symbolic equation system `(List.range st.nextVar, st.eqs)`,
computed via `reachInit` (equivalently `traverseDeRemer`). -/
noncomputable def symLeastSol {N : Type*} [DecidableEq N] (st : SymBuildState T N) :
    ℕ → Finset (Lookahead T) :=
  let vs := List.range st.nextVar
  reachInit vs (adjOfEqs vs st.eqs) (initOfEqs st.eqs)

/-- Pointwise characterization of `symLeastSol` as `reachInit` on `List.range st.nextVar`. -/
theorem symLeastSol_eq_reachInit {N : Type*} [DecidableEq N] (st : SymBuildState T N) (x : ℕ) :
    symLeastSol st x =
      reachInit (List.range st.nextVar) (adjOfEqs (List.range st.nextVar) st.eqs)
        (initOfEqs st.eqs) x := by
  rfl

/-- LALR(1) lookahead function computed from symbolic automaton states and a valuation `v`
(`main.tex` lines 1335–1337): `ℒ𝒜_LALR(P, A → β) = evalSym v Δ`. -/
@[expose] def laLALR (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (v : ℕ → Finset (Lookahead T))
    (P : Finset (SymbolicItem T (Option g.NT) ℕ)) (r : ContextFreeRule T g.NT) :
    Finset (Lookahead T) :=
  evalSym v (lookaheadOf P (reducingItemOfRule r))

/-- Evaluation of `laLALR`. -/
theorem laLALR_apply (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (v : ℕ → Finset (Lookahead T))
    (P : Finset (SymbolicItem T (Option g.NT) ℕ)) (r : ContextFreeRule T g.NT) :
    laLALR g v P r = evalSym v (lookaheadOf P (reducingItemOfRule r)) := rfl

end SymbolicAutomatonDef

/-! ### Invariants and correctness of Algorithm 4 -/

section SymbolicAutomatonProofs

variable {T : Type*} [DecidableEq T]

/-- Equivalence between `IsSymSolution` and `IsGraphSolution` for closed equation systems. -/
theorem isSymSolution_iff_isGraphSolution {vars : List ℕ}
    {eqs : ℕ → Finset (SymLookahead T ℕ)}
    (hclosed : ∀ x ∈ vars, ∀ y ∈ varsOf (eqs x), y ∈ vars)
    {v : ℕ → Finset (Lookahead T)} :
    IsSymSolution vars eqs v ↔
      IsGraphSolution vars (adjOfEqs vars eqs) (initOfEqs eqs) v := by
  rw [isSymSolution_iff, isGraphSolution_iff]
  constructor
  · intro hv x hx
    refine ⟨?_, ?_⟩
    · intro d hd
      exact hv x hx (mem_evalSym_iff.mpr (Or.inl (mem_ground_iff.mp hd)))
    · intro y hy d hd
      simp only [adjOfEqs, List.mem_filter, decide_eq_true_eq] at hy
      exact hv x hx (mem_evalSym_iff.mpr (Or.inr ⟨y, mem_varsOf_iff.mp hy.2, hd⟩))
  · intro hv x hx d hd
    rcases mem_evalSym_iff.mp hd with hground | ⟨y, hy, hdy⟩
    · exact (hv x hx).1 (mem_ground_iff.mpr hground)
    · have hy_vars : y ∈ vars := hclosed x hx y (mem_varsOf_iff.mpr hy)
      have hy_adj : y ∈ adjOfEqs vars eqs x := by
        simp only [adjOfEqs, List.mem_filter, decide_eq_true_eq]
        exact ⟨hy_vars, mem_varsOf_iff.mpr hy⟩
      exact (hv x hx).2 y hy_adj hdy

/-- Variables propagating inside `closure1 (augment g) (Sum.inl ∘ .terminal) K`:
any variable `y` appearing in a non-kernel (closure) item comes from a kernel item whose
`after ≠ []`, and every variable in `closure1` already occurred in `K`. -/
theorem vars_of_closure1_sym (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {K : Finset (SymbolicItem T (Option g.NT) ℕ)}
    {core : LR0Item T (Option g.NT)} {y : ℕ}
    (hy : Sum.inr y ∈ lookaheadOf (closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) K) core) :
    (∃ it ∈ K, it.core = core ∧ Sum.inr y ∈ it.lookahead) ∨
    (∃ it ∈ K, it.core.after ≠ [] ∧ Sum.inr y ∈ it.lookahead) := by
  rw [mem_lookaheadOf_closure1_iff (g := augment g)] at hy
  suffices ∀ n (S : Finset (LR0Item T (Option g.NT) × SymLookahead T ℕ)),
      (∀ p ∈ S, ∀ z : ℕ, p.2 = Sum.inr z →
        (∃ it ∈ K, it.core = p.1 ∧ Sum.inr z ∈ it.lookahead) ∨
        (∃ it ∈ K, it.core.after ≠ [] ∧ Sum.inr z ∈ it.lookahead)) →
      ∀ p ∈ lfpStep (closure1PairStep (augment g) (Sum.inl ∘ Lookahead.terminal)) n S,
        ∀ z : ℕ, p.2 = Sum.inr z →
        (∃ it ∈ K, it.core = p.1 ∧ Sum.inr z ∈ it.lookahead) ∨
        (∃ it ∈ K, it.core.after ≠ [] ∧ Sum.inr z ∈ it.lookahead) by
    refine this _ (itemsToPairs K) ?_ (core, Sum.inr y) hy y rfl
    intro p hp z hz
    rcases mem_itemsToPairs_iff.mp hp with ⟨it, hit, hcore, hs⟩
    exact Or.inl ⟨it, hit, hcore, hz ▸ hs⟩
  intro n
  induction n with
  | zero => intro S hS p hp z hz; exact hS p hp z hz
  | succ m ih =>
    intro S hS p hp z hz
    rw [lfpStep_succ] at hp
    split_ifs at hp
    · exact hS p hp z hz
    · refine ih (S ∪ closure1PairStep (augment g) (Sum.inl ∘ Lookahead.terminal) S) ?_ p hp z hz
      intro q hq w hw
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact hS q h1 w hw
      · rcases (mem_closure1PairStep_iff (augment g) (Sum.inl ∘ Lookahead.terminal)).mp h2 with
          ⟨_, _, u, hu, β, ha, hfw⟩
        have hu2 : u.2 = Sum.inr w := by
          rcases (mem_firstWithLookahead_iff (augment g) (Sum.inl ∘ Lookahead.terminal)).mp hfw with
            ⟨a, _, haeq⟩ | ⟨_, hqu⟩
          · rw [hw] at haeq; cases haeq
          · exact (hw.symm.trans hqu).symm
        rcases hS u hu w hu2 with ⟨it, hit, hcore, hmem⟩ | ⟨it, hit, ha_ne, hmem⟩
        · right
          refine ⟨it, hit, ?_, hmem⟩
          rw [hcore, ha]; exact List.cons_ne_nil _ _
        · exact Or.inr ⟨it, hit, ha_ne, hmem⟩

/-- Comprehensive structural invariant maintained by Algorithm 4 (`SymBuildState`). -/
structure SymInv (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : SymBuildState T (Option g.NT)) : Prop where
  /-- The marked-state cursor never exceeds the number of discovered states. -/
  nextIdx_le : st.nextIdx ≤ st.states.length
  /-- Every discovered symbolic state projects to a reachable LR(0)-state. -/
  states_lr0 : ∀ P ∈ st.states, prj P ∈ (lr0Automaton g).states
  /-- Discovered states have pairwise distinct LR(0)-projections. -/
  states_nodup : (st.states.map prj).Nodup
  /-- State `0` is always the initial symbolic state `initSymP0 g`. -/
  states_init : st.states[0]? = some (initSymP0 g)
  /-- Every discovered state is core-unique and equals `closure₁` of its kernel. -/
  states_closed : ∀ P ∈ st.states,
    CoreUnique P ∧ P = closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) (kernel g P)
  /-- Variable `0` is always allocated and represents `[S' → · S, {x₀}]` in `P₀`. -/
  var0_pos : 0 < st.nextVar
  /-- Equation `0` always contains `$`. -/
  var0_eof : Sum.inl Lookahead.eof ∈ st.eqs 0
  /-- Variable `0` belongs to `lr0Init g` and `initialItem0 g`. -/
  var0_owner : st.varState 0 = lr0Init g ∧ st.varCore 0 = initialItem0 g
  /-- Every allocated variable `x < nextVar` owns a unique kernel item of a discovered state. -/
  var_mem : ∀ x < st.nextVar, ∃ P ∈ st.states,
    prj P = st.varState x ∧ ⟨st.varCore x, {Sum.inr x}⟩ ∈ kernel g P
  /-- Every kernel item of a discovered state has a singleton variable `{x}` with `x < nextVar`. -/
  ker_var : ∀ P ∈ st.states, ∀ it ∈ kernel g P, ∃ x < st.nextVar,
    st.varState x = prj P ∧ st.varCore x = it.core ∧ it.lookahead = {Sum.inr x}
  /-- Variable ownership `(varState x, varCore x)` is injective on `x < nextVar`. -/
  var_inj : ∀ x < st.nextVar, ∀ y < st.nextVar,
    st.varState x = st.varState y → st.varCore x = st.varCore y → x = y
  /-- Every variable appearing on an equation RHS is `< nextVar` and belongs to a non-reducing
  item (`(varCore y).after ≠ []`). -/
  eqs_vars_spec : ∀ x < st.nextVar, ∀ y ∈ varsOf (st.eqs x),
    y < st.nextVar ∧ (st.varCore y).after ≠ []
  /-- Soundness of equation right-hand sides: every entry in `eqs x` is either `$` (for `x = 0`)
  or propagated across an LR(0) transition from a discovered state `P`. -/
  eqs_sound : ∀ x < st.nextVar, ∀ s ∈ st.eqs x,
    (x = 0 ∧ s = Sum.inl Lookahead.eof) ∨
    ∃ P ∈ st.states, ∃ Y α,
      lr0Step g (prj P) Y = some (st.varState x) ∧
      (st.varCore x).before = α ++ [Y] ∧
      s ∈ lookaheadOf P ⟨(st.varCore x).lhs, α, Y :: (st.varCore x).after⟩
  /-- For reduced grammars, every variable `x > 0` has a nonempty initial RHS slice containing
  only variables with strictly smaller index `< x`. -/
  eqs_prev : IsReduced g → ∀ x < st.nextVar, 0 < x →
    ∃ Δ₀, Δ₀ ⊆ st.eqs x ∧ Δ₀.Nonempty ∧ ∀ y ∈ varsOf Δ₀, y < x
  /-- Every recorded transition `(P, Y, Q)` connects discovered states along `lr0Step`. -/
  trans_sound : ∀ t ∈ st.transitions,
    t.1 ∈ st.states ∧ t.2.2 ∈ st.states ∧ lr0Step g (prj t.1) t.2.1 = some (prj t.2.2)

/-- Every item in a discovered symbolic state of a reduced grammar has nonempty lookahead. -/
private theorem sym_state_lookahead_nonempty (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)} (hP : P ∈ st.states)
    {it : SymbolicItem T (Option g.NT) ℕ} (hit : it ∈ P) :
    it.lookahead.Nonempty := by
  have hcl := (hinv.states_closed P hP).2
  have hKval : prj (kernel g P) ⊆ allLR0Items (augment g) := by
    rw [prj_kernel_eq]
    intro c hc
    exact lr0Automaton_state_subset_all g (hinv.states_lr0 P hP) (Finset.mem_filter.mp hc).1
  have hKne : ∀ k ∈ kernel g P, k.lookahead.Nonempty := by
    intro k hk
    rcases hinv.ker_var P hP k hk with ⟨x, _, _, _, hla⟩
    rw [hla]; exact Finset.singleton_nonempty _
  rw [hcl] at hit
  exact closure1_nonempty_of_reduced (augment g) hg.toAugment (Sum.inl ∘ Lookahead.terminal)
    hKval hKne hit

/-- Helper extracting a decidable predicate from `List.find?`. -/
private theorem find?_some_decide {α : Type*} (p : α → Prop) [DecidablePred p]
    {l : List α} {a : α} (h : l.find? (fun x ↦ decide (p x)) = some a) : p a :=
  of_decide_eq_true (@List.find?_some α (fun x ↦ decide (p x)) a l h)

/-- Helper: every variable occurring in `gotoKernel P Y` (for `P ∈ st.states`) is `< st.nextVar`
and belongs to a non-reducing item (`(st.varCore y).after ≠ []`). -/
private theorem vars_of_gotoKernel_sym (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)} (hP : P ∈ st.states)
    {Y : Symbol T (Option g.NT)} {core : LR0Item T (Option g.NT)} {y : ℕ}
    (hy : y ∈ varsOf (lookaheadOf (gotoKernel P Y) core)) :
    y < st.nextVar ∧ (st.varCore y).after ≠ [] := by
  have hy_mem : Sum.inr y ∈ lookaheadOf (gotoKernel P Y) core := mem_varsOf_iff.mp hy
  rcases mem_lookaheadOf_iff.mp hy_mem with ⟨it, hit, hcore, hy_la⟩
  rcases mem_gotoKernel_iff.mp hit with ⟨α, hmemP, _⟩
  have hy_P : Sum.inr y ∈ lookaheadOf P ⟨it.core.lhs, α, Y :: it.core.after⟩ :=
    mem_lookaheadOf_iff.mpr ⟨_, hmemP, rfl, hy_la⟩
  rw [(hinv.states_closed P hP).2] at hy_P
  rcases vars_of_closure1_sym g hy_P with ⟨k, hk, hkc, hyk⟩ | ⟨k, hk, hka, hyk⟩
  · rcases hinv.ker_var P hP k hk with ⟨x, hxlt, _, hxcore, hxla⟩
    rw [hxla, Finset.mem_singleton, Sum.inr.injEq] at hyk
    subst hyk
    refine ⟨hxlt, ?_⟩
    rw [hxcore, hkc]; exact List.cons_ne_nil _ _
  · rcases hinv.ker_var P hP k hk with ⟨x, hxlt, _, hxcore, hxla⟩
    rw [hxla, Finset.mem_singleton, Sum.inr.injEq] at hyk
    subst hyk
    exact ⟨hxlt, hxcore.symm ▸ hka⟩

/-- `st.states` contains at most one state with any given LR(0)-projection. -/
theorem eq_of_mem_states_prj_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {st : SymBuildState T (Option g.NT)} (hinv : SymInv g st)
    {P Q : Finset (SymbolicItem T (Option g.NT) ℕ)} (hP : P ∈ st.states) (hQ : Q ∈ st.states)
    (hprj : prj P = prj Q) : P = Q := by
  rcases List.getElem_of_mem hP with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hQ with ⟨j, hj, rfl⟩
  have hij : i = j := by
    have hnd := hinv.states_nodup
    have h1 : (st.states.map prj)[i]'(by simpa using hi) =
        (st.states.map prj)[j]'(by simpa using hj) := by
      simpa using hprj
    have hfin := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) h1
    exact congrArg Fin.val hfin
  subst hij; rfl

/-- Initial state `initSymState g` satisfies `SymInv g`. -/
private theorem symInv_init (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    SymInv g (initSymState g) := by
  have hprj0 : prj (initSymP0 g) = lr0Init g := by
    rw [initSymP0, prj_closure1 (g := augment g)]
    congr 1
  have hker0 : kernel g (initSymP0 g) = {⟨initialItem0 g, {Sum.inr 0}⟩} := by
    apply kernel_closure1_eq g
    · intro it hit
      simp only [Finset.mem_singleton] at hit; subst hit; exact Or.inl rfl
    · intro c hc
      rcases mem_prj_iff.mp hc with ⟨_, hmem, rfl⟩
      simp only [Finset.mem_singleton] at hmem
      subst hmem
      exact (mem_allLR0Items_iff (augment g)).mpr ((mem_augment_rules_iff g).mpr (Or.inl rfl))
    · rw [coreUnique_iff]
      intro a ha b hb _
      simp only [Finset.mem_singleton] at ha hb
      rw [ha, hb]
  refine ⟨by simp [initSymState], ?_, ?_, rfl, ?_, by simp [initSymState],
    by simp [initSymState], ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [initSymState, List.mem_singleton] at hP; subst hP
    rw [hprj0]; exact (lr0Automaton g).initial_mem
  · simp [initSymState]
  · intro P hP
    simp only [initSymState, List.mem_singleton] at hP; subst hP
    exact ⟨coreUnique_closure1 (augment g) _ _, by rw [hker0]; rfl⟩
  · intro x hx
    simp only [initSymState, Nat.lt_one_iff] at hx; subst hx
    exact ⟨initSymP0 g, List.mem_singleton_self _, hprj0,
      by rw [hker0]; exact Finset.mem_singleton_self _⟩
  · intro P hP it hit
    simp only [initSymState, List.mem_singleton] at hP; subst hP
    rw [hker0, Finset.mem_singleton] at hit; subst hit
    exact ⟨0, by simp [initSymState], hprj0.symm, rfl, rfl⟩
  · intro x hx y hy _ _
    simp only [initSymState, Nat.lt_one_iff] at hx hy; omega
  · intro x hx y hy
    simp only [initSymState, Nat.lt_one_iff] at hx; subst hx
    simp only [initSymState, ↓reduceIte, mem_varsOf_iff, Finset.mem_singleton] at hy
    cases hy
  · intro x hx s hs
    simp only [initSymState, Nat.lt_one_iff] at hx; subst hx
    simp only [initSymState, ↓reduceIte, Finset.mem_singleton] at hs
    exact Or.inl ⟨rfl, hs⟩
  · intro _ x hx hpos
    simp only [initSymState] at hx; omega
  · intro t ht; simp [initSymState] at ht

/-- Monotonicity + invariant preservation for a single `symProcessSymbol` step! -/
private theorem symProcessSymbol_spec (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder)
    {P : Finset (SymbolicItem T (Option g.NT) ℕ)}
    {Y : Symbol T (Option g.NT)} {st : SymBuildState T (Option g.NT)}
    (hinv : SymInv g st) (hP : P ∈ st.states) :
    let st' := symProcessSymbol g itemOrder P Y st
    SymInv g st' ∧
    st'.nextIdx = st.nextIdx ∧
    st.nextVar ≤ st'.nextVar ∧
    (∃ extra, st'.states = st.states ++ extra) ∧
    (∀ x < st.nextVar, st'.varState x = st.varState x ∧ st'.varCore x = st.varCore x ∧
      st.eqs x ⊆ st'.eqs x) ∧
    (∀ t ∈ st.transitions, t ∈ st'.transitions) ∧
    ((gotoKernel P Y).Nonempty →
      ∃ Q ∈ st'.states, (P, Y, Q) ∈ st'.transitions ∧
        prj Q = closure0 (augment g) (gotoKernel0 (prj P) Y) ∧
        ∀ x < st'.nextVar, st'.varState x = prj Q →
          lookaheadOf (gotoKernel P Y) (st'.varCore x) ⊆ st'.eqs x) := by
  dsimp only [symProcessSymbol]
  split_ifs with hne
  · set tmp := gotoKernel P Y
    have hP_lr0 : prj P ∈ (lr0Automaton g).states := hinv.states_lr0 P hP
    have hP_all : prj P ⊆ allLR0Items (augment g) := lr0Automaton_state_subset_all g hP_lr0
    have htmp_prj : prj tmp = gotoKernel0 (prj P) Y := prj_gotoKernel P Y
    have htmp_ne0 : (gotoKernel0 (prj P) Y).Nonempty := by
      rw [← htmp_prj]; exact Finset.image_nonempty.mpr hne
    have hQ0_step : lr0Step g (prj P) Y = some (closure0 (augment g) (prj tmp)) := by
      simp only [lr0Step_eq, htmp_ne0, ↓reduceIte, htmp_prj]
    have hQ0_lr0 : closure0 (augment g) (prj tmp) ∈ (lr0Automaton g).states :=
      (lr0Automaton g).step_mem (prj P) hP_lr0 Y _ hQ0_step
    have htmp_all : prj tmp ⊆ allLR0Items (augment g) := by
      rw [htmp_prj]; exact gotoKernel0_subset_allLR0Items (augment g) hP_all Y
    have hker_Q0 : kernel0 g (closure0 (augment g) (prj tmp)) = prj tmp :=
      kernel0_closure0_eq g (fun c hc ↦ gotoKernel0_all_kernel g (prj P) Y (htmp_prj ▸ hc)) htmp_all
    cases hfind : st.states.find? fun Q ↦ decide (prj (kernel g Q) = prj tmp) with
    | some Q =>
      have hQ_mem : Q ∈ st.states := List.mem_of_find?_eq_some hfind
      have hQ_ker : prj (kernel g Q) = prj tmp :=
        find?_some_decide (fun Q ↦ prj (kernel g Q) = prj tmp) hfind
      have hQ_prj : prj Q = closure0 (augment g) (prj tmp) := by
        have hQ_lr0 := hinv.states_lr0 Q hQ_mem
        rw [lr0Automaton_eq_closure0_kernel g hQ_lr0, ← prj_kernel_eq, hQ_ker]
      let st' : SymBuildState T (Option g.NT) :=
        { st with
          eqs := fun x ↦
            if x < st.nextVar ∧ st.varState x = prj Q then
              st.eqs x ∪ lookaheadOf tmp (st.varCore x)
            else st.eqs x
          transitions := st.transitions ++ [(P, Y, Q)] }
      have heqs_mono : ∀ x < st.nextVar, st.eqs x ⊆ st'.eqs x := by
        intro x hx
        dsimp only [st']
        split_ifs
        · exact Finset.subset_union_left
        · exact Finset.Subset.refl _
      have hinv' : SymInv g st' := by
        refine ⟨hinv.nextIdx_le, hinv.states_lr0, hinv.states_nodup, hinv.states_init,
          hinv.states_closed, hinv.var0_pos, heqs_mono 0 hinv.var0_pos hinv.var0_eof,
          hinv.var0_owner, hinv.var_mem, hinv.ker_var, hinv.var_inj, ?_, ?_, ?_, ?_⟩
        · intro x hx y hy
          dsimp only [st'] at hy
          split_ifs at hy with hc
          · rw [mem_varsOf_iff, Finset.mem_union] at hy
            rcases hy with h1 | h2
            · exact hinv.eqs_vars_spec x hx y (mem_varsOf_iff.mpr h1)
            · exact vars_of_gotoKernel_sym g hinv hP (mem_varsOf_iff.mpr h2)
          · exact hinv.eqs_vars_spec x hx y hy
        · intro x hx s hs
          dsimp only [st'] at hs
          split_ifs at hs with hc
          · rcases Finset.mem_union.mp hs with h1 | h2
            · exact hinv.eqs_sound x hx s h1
            · right
              rcases mem_lookaheadOf_iff.mp h2 with ⟨it, hit, hcore, hs_it⟩
              rcases mem_gotoKernel_iff.mp hit with ⟨α, hmemP, hbef⟩
              refine ⟨P, hP, Y, α, ?_, ?_, ?_⟩
              · rw [hc.2, hQ_prj]; exact hQ0_step
              · rw [← hcore]; exact hbef
              · refine mem_lookaheadOf_iff.mpr ⟨_, hmemP, ?_, hs_it⟩
                rw [← hcore]
          · exact hinv.eqs_sound x hx s hs
        · intro hg x hx hpos
          rcases hinv.eqs_prev hg x hx hpos with ⟨Δ₀, hsub, hne0, hlt⟩
          exact ⟨Δ₀, hsub.trans (heqs_mono x hx), hne0, hlt⟩
        · intro t ht
          simp only [st', List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact hinv.trans_sound t ht
          · exact ⟨hP, hQ_mem, hQ_prj ▸ hQ0_step⟩
      refine ⟨hinv', rfl, Nat.le_refl _, ⟨[], by simp⟩,
        fun x hx ↦ ⟨rfl, rfl, heqs_mono x hx⟩,
        fun t ht ↦ List.mem_append_left _ ht, fun _ ↦ ?_⟩
      refine ⟨Q, hQ_mem, List.mem_append_right _ List.mem_cons_self, htmp_prj ▸ hQ_prj, ?_⟩
      intro x hx hvs
      dsimp only [st'] at hvs ⊢
      simp only [hx, hvs, and_self, ↓reduceIte]
      exact Finset.subset_union_right
    | none =>
      -- New symbolic state `Q` with fresh variables `st.nextVar .. st.nextVar + cores.length - 1`
      let cores := itemOrder.filter fun c ↦ decide (c ∈ prj tmp)
      let Q0 := closure0 (augment g) (prj tmp)
      let newK : Finset (SymbolicItem T (Option g.NT) ℕ) :=
        (cores.zipIdx.map fun p ↦ ⟨p.1, {Sum.inr (st.nextVar + p.2)}⟩).toFinset
      let Q := closure1 (augment g) (Sum.inl ∘ Lookahead.terminal) newK
      have hcores_nd : cores.Nodup := hitem_nd.filter _
      have hmem_cores : ∀ c, c ∈ cores ↔ c ∈ prj tmp := by
        intro c
        simp only [cores, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hc ↦ hitem_cov c (htmp_all hc)
      have hQ0_fresh : Q0 ∉ st.states.map prj := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨R, hR, hRprj⟩
        have hRker : prj (kernel g R) = prj tmp := by
          rw [prj_kernel_eq, hRprj, hker_Q0]
        have := List.find?_eq_none.mp hfind R hR
        exact this (decide_eq_true hRker)
      have hnewK_prj : prj newK = prj tmp := by
        ext c
        constructor
        · intro hc
          rcases Finset.mem_image.mp hc with ⟨it, hit, rfl⟩
          simp only [newK, List.mem_toFinset, List.mem_map] at hit
          rcases hit with ⟨⟨c', i⟩, hmem, rfl⟩
          rcases List.mem_zipIdx hmem with ⟨_, hi, hget⟩
          exact (hmem_cores c').mp (by
            have hi' : i < cores.length := by omega
            have hget' : c' = cores[i]'hi' := by simpa using hget
            exact hget'.symm ▸ List.getElem_mem hi')
        · intro hc
          rcases List.getElem_of_mem ((hmem_cores c).mpr hc) with ⟨i, hi, rfl⟩
          refine Finset.mem_image.mpr ⟨⟨cores[i], {Sum.inr (st.nextVar + i)}⟩, ?_, rfl⟩
          simp only [newK, List.mem_toFinset, List.mem_map]
          exact ⟨(cores[i], i), List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩, rfl⟩
      have hnewK_cu : CoreUnique newK := by
        rw [coreUnique_iff]
        intro a ha b hb hcore
        simp only [newK, List.mem_toFinset, List.mem_map] at ha hb
        rcases ha with ⟨⟨ca, ia⟩, hmema, rfl⟩
        rcases hb with ⟨⟨cb, ib⟩, hmemb, rfl⟩
        rcases List.mem_zipIdx hmema with ⟨_, hia, hgeta⟩
        rcases List.mem_zipIdx hmemb with ⟨_, hib, hgetb⟩
        simp only at hcore
        subst hcore
        have hia' : ia < cores.length := by omega
        have hib' : ib < cores.length := by omega
        have heq_get : cores[ia]'hia' = cores[ib]'hib' := by
          have ha' : ca = cores[ia]'hia' := by simpa using hgeta
          have hb' : ca = cores[ib]'hib' := by simpa using hgetb
          rw [← ha', ← hb']
        have hi_eq : ia = ib := congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp hcores_nd
            (a₁ := ⟨ia, hia'⟩) (a₂ := ⟨ib, hib'⟩) heq_get)
        subst hi_eq; rfl
      have hQ_prj : prj Q = Q0 := by
        rw [prj_closure1 (g := augment g), hnewK_prj]
      have hQ_ker : kernel g Q = newK := by
        apply kernel_closure1_eq g
        · intro it hit
          have hc : it.core ∈ prj tmp := hnewK_prj ▸ Finset.mem_image_of_mem _ hit
          exact gotoKernel0_all_kernel g (prj P) Y (htmp_prj ▸ hc)
        · rw [hnewK_prj]; exact htmp_all
        · exact hnewK_cu
      let st' : SymBuildState T (Option g.NT) :=
        { states := st.states ++ [Q]
          nextIdx := st.nextIdx
          nextVar := st.nextVar + cores.length
          eqs := fun x ↦
            if h : st.nextVar ≤ x ∧ x < st.nextVar + cores.length then
              lookaheadOf tmp (cores[x - st.nextVar]'(by omega))
            else st.eqs x
          varState := fun x ↦
            if st.nextVar ≤ x ∧ x < st.nextVar + cores.length then Q0 else st.varState x
          varCore := fun x ↦
            if h : st.nextVar ≤ x ∧ x < st.nextVar + cores.length then
              cores[x - st.nextVar]'(by omega)
            else st.varCore x
          transitions := st.transitions ++ [(P, Y, Q)] }
      have hold_var : ∀ x < st.nextVar,
          st'.varState x = st.varState x ∧ st'.varCore x = st.varCore x ∧ st'.eqs x = st.eqs x := by
        intro x hx
        have hnot : ¬ (st.nextVar ≤ x ∧ x < st.nextVar + cores.length) := by omega
        simp only [st', hnot, ↓reduceDIte, ↓reduceIte, and_self]
      have hnew_var : ∀ x (hx : st.nextVar ≤ x ∧ x < st.nextVar + cores.length),
          st'.varState x = Q0 ∧
          st'.varCore x = cores[x - st.nextVar]'(by omega) ∧
          st'.eqs x = lookaheadOf tmp (cores[x - st.nextVar]'(by omega)) := by
        intro x hx
        refine ⟨?_, ?_, ?_⟩
        · simp only [st', hx, and_self, ↓reduceIte]
        · simp only [st', hx, and_self, ↓reduceDIte]
        · simp only [st', hx, and_self, ↓reduceDIte]
      have hinv' : SymInv g st' := by
        refine ⟨Nat.le_trans hinv.nextIdx_le (by simp [st']), ?_, ?_, ?_, ?_,
          Nat.lt_of_lt_of_le hinv.var0_pos (Nat.le_add_right _ _),
          by rw [(hold_var 0 hinv.var0_pos).2.2]; exact hinv.var0_eof,
          ⟨(hold_var 0 hinv.var0_pos).1.trans hinv.var0_owner.1,
            (hold_var 0 hinv.var0_pos).2.1.trans hinv.var0_owner.2⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro R hR
          simp only [st', List.mem_append, List.mem_singleton] at hR
          rcases hR with hR | rfl
          · exact hinv.states_lr0 R hR
          · rw [hQ_prj]; exact hQ0_lr0
        · simp only [st', List.map_append, List.map_singleton, List.nodup_append,
            List.nodup_singleton, List.mem_singleton, true_and]
          refine ⟨hinv.states_nodup, fun a ha b hb ↦ ?_⟩
          subst hb
          intro heq
          exact hQ0_fresh (by rw [← hQ_prj, ← heq]; exact ha)
        · have hpos_len : 0 < st.states.length := by
            cases hs0 : st.states with
            | nil => have := hinv.states_init; simp [hs0] at this
            | cons _ _ => simp
          dsimp only [st']
          rw [List.getElem?_append_left hpos_len]
          exact hinv.states_init
        · intro R hR
          simp only [st', List.mem_append, List.mem_singleton] at hR
          rcases hR with hR | rfl
          · exact hinv.states_closed R hR
          · exact ⟨coreUnique_closure1 (augment g) _ _, by rw [hQ_ker]⟩
        · intro x hx
          have hx' : x < st.nextVar + cores.length := hx
          by_cases hxold : x < st.nextVar
          · rcases hinv.var_mem x hxold with ⟨R, hR, hRprj, hRker⟩
            rcases hold_var x hxold with ⟨hvs, hvc, _⟩
            exact ⟨R, List.mem_append_left _ hR, hRprj.trans hvs.symm, hvc.symm ▸ hRker⟩
          · have hrange : st.nextVar ≤ x ∧ x < st.nextVar + cores.length := by omega
            rcases hnew_var x hrange with ⟨hvs, hvc, _⟩
            refine ⟨Q, List.mem_append_right _ List.mem_cons_self, hQ_prj.trans hvs.symm, ?_⟩
            rw [hvc, hQ_ker]
            simp only [newK, List.mem_toFinset, List.mem_map]
            refine ⟨(cores[x - st.nextVar]'(by omega), x - st.nextVar), ?_, ?_⟩
            · exact List.mem_iff_getElem.mpr ⟨x - st.nextVar, by simp; omega, by simp⟩
            · have hadd : st.nextVar + (x - st.nextVar) = x := by omega
              simp [hadd]
        · intro R hR it hit
          simp only [st', List.mem_append, List.mem_singleton] at hR
          rcases hR with hR | rfl
          · rcases hinv.ker_var R hR it hit with ⟨x, hxlt, hvs, hvc, hla⟩
            rcases hold_var x hxlt with ⟨hvs', hvc', _⟩
            exact ⟨x, Nat.lt_of_lt_of_le hxlt (Nat.le_add_right _ _),
              hvs'.trans hvs, hvc'.trans hvc, hla⟩
          · rw [hQ_ker] at hit
            simp only [newK, List.mem_toFinset, List.mem_map] at hit
            rcases hit with ⟨⟨c, i⟩, hmem, rfl⟩
            rcases List.mem_zipIdx hmem with ⟨_, hi, hget⟩
            have hi' : i < cores.length := by omega
            have hrange : st.nextVar ≤ st.nextVar + i ∧
                st.nextVar + i < st.nextVar + cores.length := by omega
            rcases hnew_var (st.nextVar + i) hrange with ⟨hvs, hvc, _⟩
            refine ⟨st.nextVar + i, hrange.2, hvs.trans hQ_prj.symm, ?_, rfl⟩
            rw [hvc]
            have hsub : st.nextVar + i - st.nextVar = i := Nat.add_sub_cancel_left _ _
            simpa [hsub] using hget.symm
        · intro x hx y hy hvs hvc
          have hx' : x < st.nextVar + cores.length := hx
          have hy' : y < st.nextVar + cores.length := hy
          by_cases hxold : x < st.nextVar
          · by_cases hyold : y < st.nextVar
            · rcases hold_var x hxold with ⟨hvsx, hvcx, _⟩
              rcases hold_var y hyold with ⟨hvsy, hvcy, _⟩
              exact hinv.var_inj x hxold y hyold (hvsx.symm.trans (hvs.trans hvsy))
                (hvcx.symm.trans (hvc.trans hvcy))
            · exfalso
              rcases hinv.var_mem x hxold with ⟨R, hR, hRprj, _⟩
              have hrx : st'.varState x = prj R := (hold_var x hxold).1.trans hRprj.symm
              have hry : st'.varState y = Q0 := (hnew_var y ⟨by omega, hy'⟩).1
              exact hQ0_fresh (List.mem_map.mpr ⟨R, hR, by rw [← hrx, hvs, hry]⟩)
          · by_cases hyold : y < st.nextVar
            · exfalso
              rcases hinv.var_mem y hyold with ⟨R, hR, hRprj, _⟩
              have hry : st'.varState y = prj R := (hold_var y hyold).1.trans hRprj.symm
              have hrx : st'.varState x = Q0 := (hnew_var x ⟨by omega, hx'⟩).1
              exact hQ0_fresh (List.mem_map.mpr ⟨R, hR, by rw [← hry, ← hvs, hrx]⟩)
            · have hvcx := (hnew_var x ⟨by omega, hx'⟩).2.1
              have hvcy := (hnew_var y ⟨by omega, hy'⟩).2.1
              rw [hvcx, hvcy] at hvc
              have hidx := congrArg Fin.val
                (List.nodup_iff_injective_getElem.mp hcores_nd
                  (a₁ := ⟨x - st.nextVar, by omega⟩) (a₂ := ⟨y - st.nextVar, by omega⟩) hvc)
              dsimp only at hidx
              omega
        · intro x hx y hy
          have hx' : x < st.nextVar + cores.length := hx
          by_cases hxold : x < st.nextVar
          · rw [(hold_var x hxold).2.2] at hy
            rcases hinv.eqs_vars_spec x hxold y hy with ⟨hylt, hyne⟩
            exact ⟨Nat.lt_of_lt_of_le hylt (Nat.le_add_right _ _),
              (hold_var y hylt).2.1.symm ▸ hyne⟩
          · rw [(hnew_var x ⟨by omega, hx'⟩).2.2] at hy
            rcases vars_of_gotoKernel_sym g hinv hP hy with ⟨hylt, hyne⟩
            exact ⟨Nat.lt_of_lt_of_le hylt (Nat.le_add_right _ _),
              (hold_var y hylt).2.1.symm ▸ hyne⟩
        · intro x hx s hs
          have hx' : x < st.nextVar + cores.length := hx
          by_cases hxold : x < st.nextVar
          · rw [(hold_var x hxold).2.2] at hs
            rcases hinv.eqs_sound x hxold s hs with h0 | ⟨R, hR, Z, α, hstep, hbef, hmem⟩
            · exact Or.inl h0
            · right
              rcases hold_var x hxold with ⟨hvs, hvc, _⟩
              exact ⟨R, List.mem_append_left _ hR, Z, α, hvs.symm ▸ hstep, hvc.symm ▸ hbef,
                hvc.symm ▸ hmem⟩
          · right
            rcases hnew_var x ⟨by omega, hx'⟩ with ⟨hvs, hvc, heqx⟩
            rw [heqx] at hs
            rcases mem_lookaheadOf_iff.mp hs with ⟨it, hit, hcore, hs_it⟩
            rcases mem_gotoKernel_iff.mp hit with ⟨α, hmemP, hbef⟩
            refine ⟨P, List.mem_append_left _ hP, Y, α, hvs.symm ▸ hQ0_step, ?_, ?_⟩
            · rw [hvc, ← hcore]; exact hbef
            · refine mem_lookaheadOf_iff.mpr ⟨_, hmemP, ?_, hs_it⟩
              rw [hvc, ← hcore]
        · intro hg x hx hpos
          have hx' : x < st.nextVar + cores.length := hx
          by_cases hxold : x < st.nextVar
          · rw [(hold_var x hxold).2.2]
            exact hinv.eqs_prev hg x hxold hpos
          · have heqx := (hnew_var x ⟨by omega, hx'⟩).2.2
            refine ⟨st'.eqs x, Finset.Subset.refl _, ?_, ?_⟩
            · rw [heqx]
              have hc_mem : cores[x - st.nextVar]'(by omega) ∈ prj tmp :=
                (hmem_cores _).mp (List.getElem_mem _)
              rcases Finset.mem_image.mp hc_mem with ⟨it, hit, hcore⟩
              rcases mem_gotoKernel_iff.mp hit with ⟨α, hmemP, _⟩
              have hne_la := sym_state_lookahead_nonempty g hg hinv hP hmemP
              rcases hne_la with ⟨s, hs⟩
              exact ⟨s, mem_lookaheadOf_iff.mpr ⟨it, hit, hcore, hs⟩⟩
            · intro y hy
              rw [heqx] at hy
              have hylt := (vars_of_gotoKernel_sym g hinv hP hy).1
              omega
        · intro t ht
          simp only [st', List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · rcases hinv.trans_sound t ht with ⟨h1, h2, h3⟩
            exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2, h3⟩
          · exact ⟨List.mem_append_left _ hP, List.mem_append_right _ List.mem_cons_self,
              hQ_prj.symm ▸ hQ0_step⟩
      refine ⟨hinv', rfl, Nat.le_add_right _ _, ⟨[Q], rfl⟩,
        fun x hx ↦ ⟨(hold_var x hx).1, (hold_var x hx).2.1,
          (hold_var x hx).2.2 ▸ Finset.Subset.refl _⟩,
        fun t ht ↦ List.mem_append_left _ ht, fun _ ↦ ?_⟩
      refine ⟨Q, List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ List.mem_cons_self, htmp_prj ▸ hQ_prj, ?_⟩
      intro x hx hvs
      have hx' : x < st.nextVar + cores.length := hx
      by_cases hxold : x < st.nextVar
      · exfalso
        rcases hinv.var_mem x hxold with ⟨R, hR, hRprj, _⟩
        have hrx : st'.varState x = prj R := (hold_var x hxold).1.trans hRprj.symm
        exact hQ0_fresh (List.mem_map.mpr ⟨R, hR, by rw [← hrx, hvs, hQ_prj]⟩)
      · rcases hnew_var x ⟨by omega, hx'⟩ with ⟨_, hvc, heqx⟩
        rw [hvc, heqx]
  · exact ⟨hinv, rfl, Nat.le_refl _, ⟨[], by simp⟩,
      fun _ _ ↦ ⟨rfl, rfl, Finset.Subset.refl _⟩, fun _ h ↦ h,
      fun h ↦ absurd h hne⟩

/-- Marked-state completeness predicate for Algorithm 4. -/
private def MarkedComplete (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (symOrder : List (Symbol T (Option g.NT)))
    (st : SymBuildState T (Option g.NT)) : Prop :=
  ∀ i, i < st.nextIdx → ∀ (hlt : i < st.states.length) Y, Y ∈ symOrder →
    (gotoKernel (st.states[i]'hlt) Y).Nonempty →
      ∃ Q ∈ st.states, (st.states[i]'hlt, Y, Q) ∈ st.transitions ∧
        prj Q = closure0 (augment g) (gotoKernel0 (prj (st.states[i]'hlt)) Y) ∧
        ∀ x < st.nextVar, st.varState x = prj Q →
          lookaheadOf (gotoKernel (st.states[i]'hlt) Y) (st.varCore x) ⊆ st.eqs x

/-- Folding `symProcessSymbol` over a list of symbols preserves `SymInv` and records all
transitions and equation updates for `P` over that symbol list. -/
private theorem symProcessSymbol_foldl_spec (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder)
    (P : Finset (SymbolicItem T (Option g.NT) ℕ)) :
    ∀ (syms : List (Symbol T (Option g.NT))) (st : SymBuildState T (Option g.NT)),
      SymInv g st → P ∈ st.states →
      let st' := syms.foldl (fun s Y ↦ symProcessSymbol g itemOrder P Y s) st
      SymInv g st' ∧
      st'.nextIdx = st.nextIdx ∧
      st.nextVar ≤ st'.nextVar ∧
      (∃ extra, st'.states = st.states ++ extra) ∧
      (∀ x < st.nextVar, st'.varState x = st.varState x ∧ st'.varCore x = st.varCore x ∧
        st.eqs x ⊆ st'.eqs x) ∧
      (∀ t ∈ st.transitions, t ∈ st'.transitions) ∧
      (∀ Y ∈ syms, (gotoKernel P Y).Nonempty →
        ∃ Q ∈ st'.states, (P, Y, Q) ∈ st'.transitions ∧
          prj Q = closure0 (augment g) (gotoKernel0 (prj P) Y) ∧
          ∀ x < st'.nextVar, st'.varState x = prj Q →
            lookaheadOf (gotoKernel P Y) (st'.varCore x) ⊆ st'.eqs x) := by
  intro syms
  induction syms with
  | nil =>
    intro st hinv _
    exact ⟨hinv, rfl, Nat.le_refl _, ⟨[], by simp⟩,
      fun _ _ ↦ ⟨rfl, rfl, Finset.Subset.refl _⟩, fun _ h ↦ h, fun _ h ↦ by cases h⟩
  | cons Y₀ rest ih =>
    intro st hinv hP
    dsimp only [List.foldl_cons]
    have h1 := symProcessSymbol_spec g hitem_nd hitem_cov (Y := Y₀) hinv hP
    set st₁ := symProcessSymbol g itemOrder P Y₀ st
    rcases h1 with ⟨hinv₁, hidx₁, hnv₁, ⟨ex₁, hex₁⟩, hvar₁, htr₁, hY₀⟩
    have hP₁ : P ∈ st₁.states := by rw [hex₁]; exact List.mem_append_left _ hP
    rcases ih st₁ hinv₁ hP₁ with ⟨hinv₂, hidx₂, hnv₂, ⟨ex₂, hex₂⟩, hvar₂, htr₂, hrest⟩
    set st₂ := rest.foldl (fun s Y ↦ symProcessSymbol g itemOrder P Y s) st₁
    refine ⟨hinv₂, hidx₂.trans hidx₁, Nat.le_trans hnv₁ hnv₂,
      ⟨ex₁ ++ ex₂, by rw [hex₂, hex₁, List.append_assoc]⟩,
      fun x hx ↦ ?_,
      fun t ht ↦ htr₂ t (htr₁ t ht),
      fun Y hY hne ↦ ?_⟩
    · rcases hvar₁ x hx with ⟨hvs1, hvc1, heq1⟩
      rcases hvar₂ x (Nat.lt_of_lt_of_le hx hnv₁) with ⟨hvs2, hvc2, heq2⟩
      exact ⟨hvs2.trans hvs1, hvc2.trans hvc1, heq1.trans heq2⟩
    · rcases List.mem_cons.mp hY with rfl | hYrest
      · rcases hY₀ hne with ⟨Q, hQ, htrQ, hprjQ, heqQ⟩
        refine ⟨Q, by rw [hex₂]; exact List.mem_append_left _ hQ, htr₂ _ htrQ, hprjQ, ?_⟩
        intro x hx hvs
        -- Show `x < st₁.nextVar` because `Q ∈ st₁.states` and `varState` of new vars is fresh
        have hx1 : x < st₁.nextVar := by
          by_contra hge
          push Not at hge
          rcases hinv₂.var_mem x hx with ⟨R, hR, hRprj, hRker⟩
          have hRQ : R = Q := eq_of_mem_states_prj_eq g hinv₂ hR
            (by rw [hex₂]; exact List.mem_append_left _ hQ) (hRprj.trans hvs)
          subst R
          rcases hinv₁.ker_var Q hQ _ hRker with ⟨x', hx'lt, _, _, hx'la⟩
          have heq_x : x = x' := by
            have hmem : Sum.inr x ∈ ({Sum.inr x'} : Finset (SymLookahead T ℕ)) := by
              rw [← hx'la]; exact Finset.mem_singleton_self _
            exact Sum.inr.inj (Finset.mem_singleton.mp hmem)
          omega
        rcases hvar₂ x hx1 with ⟨hvs2, hvc2, heq2⟩
        rw [hvc2]
        exact (heqQ x hx1 (hvs2.symm.trans hvs)).trans heq2
      · exact hrest Y hYrest hne

/-- Preservation of `SymInv` and `MarkedComplete` through `symBuildLoop`, plus guaranteed
exhaustion (`nextIdx = states.length`) when `st.states.length - st.nextIdx ≤ ...` — in fact
whenever `(lr0Automaton g).states.card ≤ st.nextIdx + fuel`. -/
private theorem symBuildLoop_spec (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    ∀ fuel (st : SymBuildState T (Option g.NT)),
      SymInv g st →
      MarkedComplete g symOrder st →
      (lr0Automaton g).states.card ≤ st.nextIdx + fuel →
      let st' := symBuildLoop g symOrder itemOrder fuel st
      SymInv g st' ∧ MarkedComplete g symOrder st' ∧ st'.nextIdx = st'.states.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hmc hbound
    dsimp only [symBuildLoop]
    have hcard_le : st.states.length ≤ (lr0Automaton g).states.card := by
      have hsub : (st.states.map prj).toFinset ⊆ (lr0Automaton g).states := by
        intro R hR
        rcases List.mem_map.mp (List.mem_toFinset.mp hR) with ⟨P, hP, rfl⟩
        exact hinv.states_lr0 P hP
      have hlen : (st.states.map prj).toFinset.card = st.states.length := by
        rw [List.toFinset_card_of_nodup hinv.states_nodup, List.length_map]
      exact hlen ▸ Finset.card_le_card hsub
    have := hinv.nextIdx_le
    exact ⟨hinv, hmc, by omega⟩
  | succ k ih =>
    intro st hinv hmc hbound
    dsimp only [symBuildLoop]
    by_cases hlt : st.nextIdx < st.states.length
    · simp only [hlt, ↓reduceDIte]
      let P := st.states[st.nextIdx]'hlt
      let st₁ := { st with nextIdx := st.nextIdx + 1 }
      have hinv₁ : SymInv g st₁ :=
        ⟨by dsimp only [st₁]; omega, hinv.states_lr0, hinv.states_nodup, hinv.states_init,
          hinv.states_closed, hinv.var0_pos, hinv.var0_eof, hinv.var0_owner, hinv.var_mem,
          hinv.ker_var, hinv.var_inj, hinv.eqs_vars_spec, hinv.eqs_sound, hinv.eqs_prev,
          hinv.trans_sound⟩
      have hP₁ : P ∈ st₁.states := List.getElem_mem hlt
      rcases symProcessSymbol_foldl_spec g hitem_nd hitem_cov P symOrder st₁ hinv₁ hP₁ with
        ⟨hinv₂, hidx₂, hnv₂, ⟨ex₂, hex₂⟩, hvar₂, htr₂, hPdone⟩
      set st₂ := symOrder.foldl (fun s Y ↦ symProcessSymbol g itemOrder P Y s) st₁
      have hmc₂ : MarkedComplete g symOrder st₂ := by
        intro i hi hlt2 Y hY hne
        have hi_le : i ≤ st.nextIdx := by
          have : st₂.nextIdx = st.nextIdx + 1 := hidx₂
          omega
        rcases Nat.lt_or_eq_of_le hi_le with hilt | rfl
        · have hi_old : i < st.states.length := Nat.lt_trans hilt hlt
          have hget : st₂.states[i]'hlt2 = st.states[i]'hi_old := by
            simp only [hex₂, st₁, List.getElem_append_left hi_old]
          rw [hget] at hne ⊢
          rcases hmc i hilt hi_old Y hY hne with ⟨Q, hQ, htrQ, hprjQ, heqQ⟩
          refine ⟨Q, by rw [hex₂]; exact List.mem_append_left _ hQ, htr₂ _ htrQ, hprjQ, ?_⟩
          intro x hx hvs
          have hx1 : x < st.nextVar := by
            by_contra hge; push Not at hge
            rcases hinv₂.var_mem x hx with ⟨R, hR, hRprj, hRker⟩
            have hRQ : R = Q := eq_of_mem_states_prj_eq g hinv₂ hR
              (by rw [hex₂]; exact List.mem_append_left _ hQ) (hRprj.trans hvs)
            subst R
            rcases hinv.ker_var Q hQ _ hRker with ⟨x', hx'lt, _, _, hx'la⟩
            have heq_x : x = x' := by
              have hmem : Sum.inr x ∈ ({Sum.inr x'} : Finset (SymLookahead T ℕ)) := by
                rw [← hx'la]; exact Finset.mem_singleton_self _
              exact Sum.inr.inj (Finset.mem_singleton.mp hmem)
            omega
          rcases hvar₂ x hx1 with ⟨hvs2, hvc2, heq2⟩
          rw [hvc2]
          exact (heqQ x hx1 (hvs2.symm.trans hvs)).trans heq2
        · have hget : st₂.states[st.nextIdx]'hlt2 = P := by
            simp only [hex₂, st₁, List.getElem_append_left hlt, P]
          rw [hget] at hne ⊢
          exact hPdone Y hY hne
      apply ih st₂ hinv₂ hmc₂
      have : st₂.nextIdx = st.nextIdx + 1 := hidx₂
      omega
    · simp only [hlt, ↓reduceDIte]
      have := hinv.nextIdx_le
      exact ⟨hinv, hmc, by omega⟩

/-- Main structural specification theorem for Algorithm 4 (`buildSymbolic`):
for any symbol list covering `activeSymbols g` and any duplicate-free item list covering
`allLR0Items (augment g)`, Algorithm 4 terminates with a `SymInv` state whose projections
biject onto `(lr0Automaton g).states`, whose transitions commute with `lr0Step`, and whose
equation system propagates all inter-state lookaheads. -/
theorem buildSymbolic_spec (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    let st := buildSymbolic g symOrder itemOrder
    SymInv g st ∧
    st.nextIdx = st.states.length ∧
    (st.states.map prj).toFinset = (lr0Automaton g).states ∧
    (∀ P ∈ st.states, ∀ Y, (symStep st P Y).map prj = lr0Step g (prj P) Y) ∧
    (∀ P ∈ st.states, ∀ Y Q, symStep st P Y = some Q →
      Q ∈ st.states ∧
      ∀ x < st.nextVar, st.varState x = prj Q →
        lookaheadOf (gotoKernel P Y) (st.varCore x) ⊆ st.eqs x) := by
  have hcard_bound : (lr0Automaton g).states.card ≤ lr0Bound g := by
    have hsub : (lr0Automaton g).states ⊆ (allLR0Items (augment g)).powerset := by
      intro R hR
      exact Finset.mem_powerset.mpr (lr0Automaton_state_subset_all g hR)
    rw [lr0Bound_eq]
    simpa using Finset.card_le_card hsub
  have hmc0 : MarkedComplete g symOrder (initSymState g) := by
    intro i hi; simp [initSymState] at hi
  rcases symBuildLoop_spec g hitem_nd hitem_cov (lr0Bound g) (initSymState g)
      (symInv_init g) hmc0 (by simpa [initSymState] using hcard_bound) with
    ⟨hinv, hmc, hdone⟩
  set st := buildSymbolic g symOrder itemOrder
  change SymInv g st at hinv
  change MarkedComplete g symOrder st at hmc
  change st.nextIdx = st.states.length at hdone
  -- Show `(st.states.map prj).toFinset = (lr0Automaton g).states`
  have hstates_eq : (st.states.map prj).toFinset = (lr0Automaton g).states := by
    ext R
    constructor
    · intro hR
      rcases List.mem_map.mp (List.mem_toFinset.mp hR) with ⟨P, hP, rfl⟩
      exact hinv.states_lr0 P hP
    · intro hR
      rcases (mem_lr0Automaton_states_iff g).mp hR with ⟨γ, hγ⟩
      suffices ∀ γ' R', (lr0Automaton g).eval γ' = some R' →
          ∃ P ∈ st.states, prj P = R' by
        rcases this γ R hγ with ⟨P, hP, rfl⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨P, hP, rfl⟩)
      intro γ'
      induction γ' using List.reverseRecOn with
      | nil =>
        intro R' hR'
        rw [CharacteristicAutomaton.eval_nil, lr0Automaton_initial, Option.some.injEq] at hR'
        subst hR'
        have hP0_mem : initSymP0 g ∈ st.states := by
          rcases List.getElem?_eq_some_iff.mp hinv.states_init with ⟨h0, hget⟩
          exact hget ▸ List.getElem_mem h0
        refine ⟨initSymP0 g, hP0_mem, ?_⟩
        rw [initSymP0, prj_closure1 (g := augment g)]
        congr 1
      | append_singleton γ₁ Y ih =>
        intro R' hR'
        rw [CharacteristicAutomaton.eval_append_singleton, lr0Automaton_step] at hR'
        cases hmid : (lr0Automaton g).eval γ₁ with
        | none => simp [hmid] at hR'
        | some R₁ =>
          simp only [hmid, Option.bind_some] at hR'
          rcases ih R₁ hmid with ⟨P₁, hP₁, hP₁prj⟩
          rcases List.getElem_of_mem hP₁ with ⟨i, hi, rfl⟩
          have hne0 : (gotoKernel0 (prj (st.states[i]'hi)) Y).Nonempty := by
            rw [hP₁prj]
            rw [lr0Step_eq] at hR'
            split_ifs at hR' with hne
            exact hne
          have hne : (gotoKernel (st.states[i]'hi) Y).Nonempty := by
            rw [← prj_gotoKernel] at hne0
            exact Finset.image_nonempty.mp hne0
          have hY : Y ∈ symOrder := by
            apply hsym_cov
            rcases hne0 with ⟨c, hc⟩
            rcases mem_gotoKernel0_iff.mp hc with ⟨α, hmem, _⟩
            have hall := lr0Automaton_state_subset_all g (hinv.states_lr0 _ (List.getElem_mem hi))
            exact mem_activeSymbols_of_item_after g (hall hmem) rfl
          rcases hmc i (hdone.symm ▸ hi) hi Y hY hne with ⟨Q, hQ, _, hQprj, _⟩
          refine ⟨Q, hQ, ?_⟩
          rw [hQprj, hP₁prj]
          rw [lr0Step_eq] at hR'
          split_ifs at hR' with hne'
          · simp only [Option.some.injEq] at hR'; exact hR'
  -- Transition soundness & completeness
  have hstep_prj : ∀ P ∈ st.states, ∀ Y, (symStep st P Y).map prj = lr0Step g (prj P) Y := by
    intro P hP Y
    simp only [symStep]
    cases hfind : st.transitions.find? fun t ↦ decide (t.1 = P ∧ t.2.1 = Y) with
    | some t =>
      have ht_mem : t ∈ st.transitions := List.mem_of_find?_eq_some hfind
      have ht_eq : t.1 = P ∧ t.2.1 = Y :=
        find?_some_decide (fun t : _ × _ × _ ↦ t.1 = P ∧ t.2.1 = Y) hfind
      have hts := (hinv.trans_sound t ht_mem).2.2
      rw [ht_eq.1, ht_eq.2] at hts
      simp [hts]
    | none =>
      simp only [Option.map_none]
      symm
      by_contra hne_step
      cases hs : lr0Step g (prj P) Y with
      | none => exact hne_step hs
      | some R' =>
        have hne0 : (gotoKernel0 (prj P) Y).Nonempty := by
          rw [lr0Step_eq] at hs
          split_ifs at hs with hne; exact hne
        have hne : (gotoKernel P Y).Nonempty := by
          rw [← prj_gotoKernel] at hne0
          exact Finset.image_nonempty.mp hne0
        have hY : Y ∈ symOrder := by
          apply hsym_cov
          rcases hne0 with ⟨c, hc⟩
          rcases mem_gotoKernel0_iff.mp hc with ⟨α, hmem, _⟩
          exact mem_activeSymbols_of_item_after g
            (lr0Automaton_state_subset_all g (hinv.states_lr0 P hP) hmem) rfl
        rcases List.getElem_of_mem hP with ⟨i, hi, rfl⟩
        rcases hmc i (hdone.symm ▸ hi) hi Y hY hne with ⟨Q, _, htrQ, _, _⟩
        exact (List.find?_eq_none.mp hfind _ htrQ) (decide_eq_true ⟨rfl, rfl⟩)
  have hstep_eqs : ∀ P ∈ st.states, ∀ Y Q, symStep st P Y = some Q →
      Q ∈ st.states ∧
      ∀ x < st.nextVar, st.varState x = prj Q →
        lookaheadOf (gotoKernel P Y) (st.varCore x) ⊆ st.eqs x := by
    intro P hP Y Q hstep
    simp only [symStep, Option.map_eq_some_iff] at hstep
    rcases hstep with ⟨t, hfind, rfl⟩
    have ht_mem : t ∈ st.transitions := List.mem_of_find?_eq_some hfind
    have ht_eq : t.1 = P ∧ t.2.1 = Y :=
      find?_some_decide (fun t : _ × _ × _ ↦ t.1 = P ∧ t.2.1 = Y) hfind
    rcases hinv.trans_sound t ht_mem with ⟨_, hQmem, htr0⟩
    rw [ht_eq.1, ht_eq.2] at htr0
    refine ⟨hQmem, ?_⟩
    have hne0 : (gotoKernel0 (prj P) Y).Nonempty := by
      rw [lr0Step_eq] at htr0
      split_ifs at htr0 with hne; exact hne
    have hne : (gotoKernel P Y).Nonempty := by
      rw [← prj_gotoKernel] at hne0; exact Finset.image_nonempty.mp hne0
    have hY : Y ∈ symOrder := by
      apply hsym_cov
      rcases hne0 with ⟨c, hc⟩
      rcases mem_gotoKernel0_iff.mp hc with ⟨α, hmem, _⟩
      exact mem_activeSymbols_of_item_after g
        (lr0Automaton_state_subset_all g (hinv.states_lr0 P hP) hmem) rfl
    rcases List.getElem_of_mem hP with ⟨i, hi, rfl⟩
    rcases hmc i (hdone.symm ▸ hi) hi Y hY hne with ⟨Q', hQ'mem, _, hQ'prj, hQ'eqs⟩
    have hQQ' : t.2.2 = Q' := by
      apply eq_of_mem_states_prj_eq g hinv hQmem hQ'mem
      rw [hQ'prj]
      simp only [lr0Step_eq, hne0, ↓reduceIte, Option.some.injEq] at htr0
      exact htr0.symm
    rw [hQQ']
    exact hQ'eqs
  exact ⟨hinv, hdone, hstates_eq, hstep_prj, hstep_eqs⟩

/-- The symbolic characteristic automaton `𝒜_s` built by Algorithm 4. -/
@[expose] def symAutomaton (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    CharacteristicAutomaton T (Option g.NT) (Finset (SymbolicItem T (Option g.NT) ℕ)) where
  states := (buildSymbolic g symOrder itemOrder).states.toFinset
  initial := initSymP0 g
  step := symStep (buildSymbolic g symOrder itemOrder)
  proj := prj
  initial_mem := by
    have hinv := (buildSymbolic_spec g hsym_cov hitem_nd hitem_cov).1
    rcases List.getElem?_eq_some_iff.mp hinv.states_init with ⟨h0, hget⟩
    exact List.mem_toFinset.mpr (hget ▸ List.getElem_mem h0)
  step_mem := by
    intro P hP Y Q hstep
    have hspec := (buildSymbolic_spec g hsym_cov hitem_nd hitem_cov).2.2.2.2
    exact List.mem_toFinset.mpr (hspec P (List.mem_toFinset.mp hP) Y Q hstep).1

/-- State set of `symAutomaton`. -/
theorem symAutomaton_states (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    (symAutomaton g hsym_cov hitem_nd hitem_cov).states =
      (buildSymbolic g symOrder itemOrder).states.toFinset := rfl

/-- Initial state of `symAutomaton`. -/
theorem symAutomaton_initial (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    (symAutomaton g hsym_cov hitem_nd hitem_cov).initial = initSymP0 g := rfl

/-- Step function of `symAutomaton`. -/
theorem symAutomaton_step (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    (symAutomaton g hsym_cov hitem_nd hitem_cov).step =
      symStep (buildSymbolic g symOrder itemOrder) := rfl

/-- Projection function of `symAutomaton`. -/
theorem symAutomaton_proj (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    (symAutomaton g hsym_cov hitem_nd hitem_cov).proj = prj := rfl

/-- The symbolic automaton has the exact same number of states as the LR(0)-automaton `𝒜_0`
(§6, `main.tex` lines 1277–1342). -/
theorem symbolic_states_card_eq_lr0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {symOrder : List (Symbol T (Option g.NT))}
    {itemOrder : List (LR0Item T (Option g.NT))}
    (hsym_cov : ∀ Y ∈ activeSymbols g, Y ∈ symOrder)
    (hitem_nd : itemOrder.Nodup)
    (hitem_cov : ∀ it ∈ allLR0Items (augment g), it ∈ itemOrder) :
    (buildSymbolic g symOrder itemOrder).states.toFinset.card = (lr0Automaton g).states.card := by
  rcases buildSymbolic_spec g hsym_cov hitem_nd hitem_cov with ⟨hinv, _, hstates_eq, _, _⟩
  rw [← hstates_eq]
  have hnodup_st : (buildSymbolic g symOrder itemOrder).states.Nodup :=
    List.Nodup.of_map prj hinv.states_nodup
  rw [List.toFinset_card_of_nodup hnodup_st, List.toFinset_card_of_nodup hinv.states_nodup,
    List.length_map]

end SymbolicAutomatonProofs

end Papers.arxiv_1807_05555
