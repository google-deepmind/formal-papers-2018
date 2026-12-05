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

public import Papers.arxiv_1811_00483.CombinatorialGame
public import CslibFrontier.Computability.Complexity.CookLevin.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Feature
public import CslibFrontier.Logics.Propositional.CNF.ThreeCNF

import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.Reduction
import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ping-Pong ATM Simulation Formulas for `Gc` (Section 6.1)

Constructs the 4-CNF simulation instance `GcSim.atmToGc` encoding an alternating
polynomial-space Turing machine (`Turing.MultiTapeATM`) inside the Stockmeyer–Chandra
combinatorial game `Gc`, together with variable bounds, well-formedness, and clause
semantics. Used by `CombinatorialGameHardness.lean` to prove `gcProblem_expComplete`.
-/

public section

namespace Papers.arxiv_1811_00483.GcSim

open Turing Turing.MultiTapeTM Turing.MultiTapeATM Cslib.Complexity Cslib.Complexity.CookLevin
open Cslib.Logic.PL

/-- Explicit polynomial upper bound on `featureIndex φ` for all features in window `[-S, S]`
and input length `n`. -/
@[expose] def featureBound (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) : ℕ :=
  let M := Fintype.card State + Fintype.card (Situation k State) + n + k + 2 * S + 10
  (8 + (k + (2 * S + 10) ^ 2 + 1) ^ 2 + M) ^ 2

/-- Explicit polynomial upper bound on the length of every clause in `phi0` and `phi1`. -/
@[expose] def clauseWidthBound (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) : ℕ :=
  Fintype.card State + n + 2 * S + k + 15

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- Simulation variables before Tseitin 3-CNF splitting: `Sum.inl (slot, φ)` encodes feature `φ`
in configuration copy `slot` (`false` = `C⁰` owned by Player 0, `true` = `C¹` owned by Player 1),
and `Sum.inr slot` encodes the coin bit `b_slot` owned by player `slot`. -/
abbrev SimVar (k : ℕ) (State : Type) : Type := (Bool × Feature k State) ⊕ Bool

/-- Unary-backed polynomial-time encoding of `SimVar k State`. -/
@[expose] noncomputable def encSimVar : SimVar k State ↪ List Bool :=
  encSum (encPair encBool encFeature) encBool

omit [DecidableEq State] in
theorem featureBound_eq (n S : ℕ) :
    featureBound k State n S =
      (8 + (k + (2 * S + 10) ^ 2 + 1) ^ 2 +
        (Fintype.card State + Fintype.card (Situation k State) + n + k + 2 * S + 10)) ^ 2 := by
  unfold featureBound; rfl

omit [DecidableEq State] in
theorem clauseWidthBound_eq (n S : ℕ) :
    clauseWidthBound k State n S = Fintype.card State + n + 2 * S + k + 15 := by
  unfold clauseWidthBound; rfl

private theorem nat_pair_lt_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

private theorem intEquivNat_le_of_abs_le {z : ℤ} {S : ℕ} (hz : |z| ≤ S) :
    Equiv.intEquivNat z ≤ 2 * S + 1 := by
  have hnat : z.natAbs ≤ S := by
    have : (z.natAbs : ℤ) ≤ S := by simpa only [Int.natCast_natAbs] using hz
    exact_mod_cast this
  cases z with
  | ofNat n =>
    change 2 * n ≤ 2 * S + 1
    change n ≤ S at hnat
    omega
  | negSucc n =>
    simp only [Int.natAbs_negSucc] at hnat
    change 2 * n + 1 ≤ 2 * S + 1
    omega

private theorem encode_optionBool_le (s : Option Bool) : Encodable.encode s ≤ 3 := by
  rcases s with _ | (_ | _) <;> decide

private theorem outView_index_le (o : OutView) : o.index ≤ 4 := by
  rcases o with _ | (_ | _) | _ <;> simp [OutView.index]

omit [DecidableEq State] in
theorem featureIndex_lt_bound_basic {n S : ℕ} {φ : Feature k State}
    (hφ : φ ∈ Feature.basic n S) :
    featureIndex φ < featureBound k State n S := by
  unfold featureBound
  set M := Fintype.card State + Fintype.card (Situation k State) + n + k + 2 * S + 10
  set B := (k + (2 * S + 10) ^ 2 + 1) ^ 2
  rcases Feature.mem_basic.1 hφ with
    ⟨q, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, z, hz, rfl⟩ | ⟨i, z, s, hz, rfl⟩ | ⟨o, rfl⟩
  · have hq : stateIndex q ≤ Fintype.card State := by
      cases q with
      | none => simp [stateIndex]
      | some q =>
        simp only [stateIndex, Option.elim_some]
        exact (Fintype.equivFin State q).isLt
    calc featureIndex (.state q) = Nat.pair 0 (stateIndex q) := rfl
      _ < (0 + stateIndex q + 1) ^ 2 := nat_pair_lt_sq _ _
      _ ≤ (8 + B + M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · calc featureIndex (.inPos j) = Nat.pair 1 j := rfl
      _ < (1 + j + 1) ^ 2 := nat_pair_lt_sq _ _
      _ ≤ (8 + B + M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · have hz' := intEquivNat_le_of_abs_le hz
    have hinner : Nat.pair i.val (Equiv.intEquivNat z) < B := by
      calc Nat.pair i.val (Equiv.intEquivNat z)
          < (i.val + Equiv.intEquivNat z + 1) ^ 2 := nat_pair_lt_sq _ _
        _ ≤ B := by
            have hi : i.val < k := i.isLt
            have hsq : 2 * S + 1 ≤ (2 * S + 10) ^ 2 := by nlinarith
            exact Nat.pow_le_pow_left (by omega) 2
    calc featureIndex (.head i z) = Nat.pair 2 (Nat.pair i.val (Equiv.intEquivNat z)) := rfl
      _ < (2 + Nat.pair i.val (Equiv.intEquivNat z) + 1) ^ 2 := nat_pair_lt_sq _ _
      _ ≤ (8 + B + M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · have hz' := intEquivNat_le_of_abs_le hz
    have hs := encode_optionBool_le s
    have h1 : Nat.pair (Equiv.intEquivNat z) (Encodable.encode s) < (2 * S + 10) ^ 2 := by
      calc Nat.pair (Equiv.intEquivNat z) (Encodable.encode s)
          < (Equiv.intEquivNat z + Encodable.encode s + 1) ^ 2 := nat_pair_lt_sq _ _
        _ ≤ (2 * S + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : Nat.pair i.val (Nat.pair (Equiv.intEquivNat z) (Encodable.encode s)) < B := by
      calc Nat.pair i.val _
          < (i.val + Nat.pair (Equiv.intEquivNat z) (Encodable.encode s) + 1) ^ 2 :=
            nat_pair_lt_sq _ _
        _ ≤ B := Nat.pow_le_pow_left (by have := i.isLt; omega) 2
    calc featureIndex (.cell i z s)
        = Nat.pair 3 (Nat.pair i.val (Nat.pair (Equiv.intEquivNat z) (Encodable.encode s))) := rfl
      _ < (3 + _ + 1) ^ 2 := nat_pair_lt_sq _ _
      _ ≤ (8 + B + M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · have ho := outView_index_le o
    calc featureIndex (.out o) = Nat.pair 4 o.index := rfl
      _ < (4 + o.index + 1) ^ 2 := nat_pair_lt_sq _ _
      _ ≤ (8 + B + M) ^ 2 := Nat.pow_le_pow_left (by omega) 2

omit [DecidableEq State] in
theorem featureIndex_lt_bound_read {n S : ℕ} (i : Fin k) (s : Option Bool) :
    featureIndex (State := State) (.read i s) < featureBound k State n S := by
  unfold featureBound
  have hs := encode_optionBool_le s
  have h1 : Nat.pair i.val (Encodable.encode s) < (k + (2 * S + 10) ^ 2 + 1) ^ 2 := by
    calc Nat.pair i.val (Encodable.encode s)
        < (i.val + Encodable.encode s + 1) ^ 2 := nat_pair_lt_sq _ _
      _ ≤ (k + (2 * S + 10) ^ 2 + 1) ^ 2 := by
          have hi : i.val < k := i.isLt
          have hsq : 3 ≤ (2 * S + 10) ^ 2 := by
            have : 10 * 10 ≤ (2 * S + 10) ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
            omega
          exact Nat.pow_le_pow_left (by omega) 2
  calc featureIndex (.read i s) = Nat.pair 5 (Nat.pair i.val (Encodable.encode s)) := rfl
    _ < (5 + Nat.pair i.val (Encodable.encode s) + 1) ^ 2 := nat_pair_lt_sq _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 2

omit [DecidableEq State] in
theorem featureIndex_lt_bound_inRead {n S : ℕ} (s : Option Bool) :
    featureIndex (k := k) (State := State) (.inRead s) < featureBound k State n S := by
  unfold featureBound
  have hs := encode_optionBool_le s
  calc featureIndex (.inRead s) = Nat.pair 6 (Encodable.encode s) := rfl
    _ < (6 + Encodable.encode s + 1) ^ 2 := nat_pair_lt_sq _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 2

omit [DecidableEq State] in
theorem featureIndex_lt_bound_sit {n S : ℕ} (y : Situation k State) :
    featureIndex (.sit y) < featureBound k State n S := by
  unfold featureBound
  have hy : (Fintype.equivFin (Situation k State) y).val <
      Fintype.card (Situation k State) := (Fintype.equivFin _ y).isLt
  calc featureIndex (.sit y) = Nat.pair 7 (Fintype.equivFin (Situation k State) y) := rfl
    _ < (7 + (Fintype.equivFin (Situation k State) y).val + 1) ^ 2 := nat_pair_lt_sq _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 2

/-! ### Slot clause families over `SimVar k State` -/

/-- One-hot clauses on basic features in configuration copy `slot`. -/
@[expose] noncomputable def oneHotSim (slot : Bool) (n S : ℕ) : CNF (SimVar k State) :=
  (Feature.groups n S).flatMap fun g => CNF.exactlyOne (g.map fun φ => .inl (slot, φ))

/-- Work-tape and input-tape head-read clauses in configuration copy `slot`. -/
@[expose] def readSim (slot : Bool) (u : List Bool) (S : ℕ) : CNF (SimVar k State) :=
  ((List.finRange k).flatMap fun i => (windowList S).flatMap fun z =>
      Feature.symbols.map fun s =>
        Clause.imp [.inl (slot, .head i z), .inl (slot, .cell i z s)]
          (.inl (slot, .read i s))) ++
    (List.range (u.length + 2)).map fun j =>
      Clause.imp [.inl (slot, .inPos j)] (.inl (slot, .inRead (inputAt u j)))

/-- Situation-implication clauses in configuration copy `slot`. -/
@[expose] noncomputable def sitSim (slot : Bool) : CNF (SimVar k State) :=
  Feature.situations.map fun y =>
    Clause.imp (.inl (slot, .state (some y.1)) :: .inl (slot, .inRead y.2.1) ::
      (List.finRange k).map fun i => .inl (slot, .read i (y.2.2 i))) (.inl (slot, .sit y))

/-- Uniqueness clauses for read/inRead/situation features in configuration copy `slot`. -/
@[expose] noncomputable def uniqueSim (slot : Bool) : CNF (SimVar k State) :=
  (List.finRange k).flatMap (fun i =>
      CNF.atMostOne (Feature.symbols.map fun s => .inl (slot, .read i s))) ++
    CNF.atMostOne (Feature.symbols.map fun s => .inl (slot, .inRead s)) ++
    Feature.situations.flatMap fun y =>
      Clause.imp [.inl (slot, .sit y)] (.inl (slot, .state (some y.1))) ::
        Clause.imp [.inl (slot, .sit y)] (.inl (slot, .inRead y.2.1)) ::
          (List.finRange k).map fun i =>
            Clause.imp [.inl (slot, .sit y)] (.inl (slot, .read i (y.2.2 i)))

/-- Copy clauses transferring basic features from `src` to `dst` when `src` has state `q`. -/
@[expose] noncomputable def copySim (src dst : Bool) (q : Option State) (n S : ℕ) :
    CNF (SimVar k State) :=
  (Feature.basic n S).map fun φ =>
    [(.inl (src, .state q), false), (.inl (src, φ), false), (.inl (dst, φ), true)]

/-- Conditional step clauses from `src` to `dst` under deterministic branch `tm` when `src` is in
state `some q` and player `dst`'s coin equals `coin`. -/
@[expose] noncomputable def stepSim (src dst : Bool) (tm : MultiTapeTM k Bool State)
    (q : State) (coin : Bool) (n S : ℕ) : CNF (SimVar k State) :=
  (Feature.basic n S).flatMap fun φ =>
    (Feature.stepTerms tm n S φ).map fun c =>
      (.inl (src, .state (some q)), false) :: (.inr dst, !coin) ::
        Clause.impLits (c.map fun l => (.inl (src, l.1), l.2)) (.inl (dst, φ))

/-- List of states of `atm` having universal flag `univ`. -/
@[expose] noncomputable def statesOfPolarity (atm : MultiTapeATM k Bool State) (univ : Bool) :
    List State :=
  (Finset.univ : Finset State).toList.filter fun q => atm.universal q == univ

/-- Transition formula `Φ₁` enforced on Player 1's turn (`t = true`). -/
@[expose] noncomputable def phi1 (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    CNF (SimVar k State) :=
  let tm0 := (atm.toPTM.withCoin false).toTM
  let tm1 := (atm.toPTM.withCoin true).toTM
  oneHotSim true u.length S ++
  readSim true u S ++
  sitSim true ++
  uniqueSim true ++
  [[(.inl (false, .state none), false), (.inl (false, .out (.one true)), false)]] ++
  copySim false true none u.length S ++
  (statesOfPolarity atm false).flatMap (fun q => copySim false true (some q) u.length S) ++
  (statesOfPolarity atm true).flatMap (fun q =>
    stepSim false true tm0 q false u.length S ++ stepSim false true tm1 q true u.length S)

/-- Transition formula `Φ₀` enforced on Player 0's turn (`t = false`). -/
@[expose] noncomputable def phi0 (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    CNF (SimVar k State) :=
  let tm0 := (atm.toPTM.withCoin false).toTM
  let tm1 := (atm.toPTM.withCoin true).toTM
  oneHotSim false u.length S ++
  readSim false u S ++
  sitSim false ++
  uniqueSim false ++
  [[(.inl (true, .state none), false), (.inl (true, .out (.one true)), true)]] ++
  copySim true false none u.length S ++
  (statesOfPolarity atm true).flatMap (fun q => copySim true false (some q) u.length S) ++
  (statesOfPolarity atm false).flatMap (fun q =>
    stepSim true false tm0 q false u.length S ++ stepSim true false tm1 q true u.length S)

/-- Pad a clause of length `≤ 3` into a 4-CNF clause with padding literal `pad`. -/
@[expose] def padTo4Clause (pad : GcLit) (c : List GcLit) : GcClause :=
  let l0 := c.headD pad
  let l1 := c.tail.headD pad
  let l2 := c.tail.tail.headD pad
  ((l0, l1), (l2, pad))

/-- Numbering of `SimVar k State ⊕ (ℕ × ℕ)` into `Gc` variable indices, placing auxiliary
variables `(i, j)` in `[auxBase, auxBase + len * W)`. -/
@[expose] noncomputable def simVarToGcNat (F numVars0 W auxBase : ℕ) :
    SimVar k State ⊕ (ℕ × ℕ) → ℕ
  | .inl (.inl (false, φ)) => featureIndex φ
  | .inl (.inr false) => F
  | .inl (.inl (true, φ)) => numVars0 + featureIndex φ
  | .inl (.inr true) => numVars0 + F
  | .inr (i, j) => auxBase + i * W + j

/-- The features holding in `atm.toPTM.toNTM.initCfg u` within window `[-S, S]`. -/
@[expose] def initFeatures (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    List (Feature k State) :=
  let q0 := atm.toPTM.initial
  [Feature.state (some q0), Feature.inPos 1, Feature.out .empty,
    Feature.inRead (inputAt u 1), Feature.sit (q0, inputAt u 1, fun _ => none)] ++
  (List.finRange k).flatMap fun i =>
    Feature.head i 0 :: Feature.read i none ::
      (windowList S).map fun z => Feature.cell i z none

/-- The complete `Gc` instance simulating `atm` on input `u` within space `S`. -/
noncomputable def atmToGc (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    GcInstance :=
  let F := featureBound k State u.length S
  let W := clauseWidthBound k State u.length S
  let p0 := phi0 atm u S
  let p1 := phi1 atm u S
  let numVars0 := F + 1 + p0.length * W
  let numVars1 := F + 1 + p1.length * W
  let turnIdx := numVars0 + numVars1
  let map0 := simVarToGcNat (k := k) (State := State) F numVars0 W (F + 1)
  let map1 := simVarToGcNat (k := k) (State := State) F numVars0 W (numVars0 + F + 1)
  let cs0 := (p0.to3CNF.relabel map0).map (padTo4Clause (turnIdx, true))
  let cs1 := (p1.to3CNF.relabel map1).map (padTo4Clause (turnIdx, false))
  let initIdxs := (initFeatures atm u S).map featureIndex
  let initBits := (List.range F).map (fun x => decide (x ∈ initIdxs)) ++
    List.replicate (numVars0 + numVars1 + 1 - F) false
  ⟨numVars0, numVars1, cs0 ++ cs1, initBits⟩

theorem atmToGc_numVars0 (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    (atmToGc atm u S).numVars0 =
      featureBound k State u.length S + 1 +
        (phi0 atm u S).length * clauseWidthBound k State u.length S := by
  unfold atmToGc; rfl

theorem atmToGc_numVars1 (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    (atmToGc atm u S).numVars1 =
      featureBound k State u.length S + 1 +
        (phi1 atm u S).length * clauseWidthBound k State u.length S := by
  unfold atmToGc; rfl

theorem atmToGc_clauses (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    (atmToGc atm u S).clauses =
      ((phi0 atm u S).to3CNF.relabel
        (simVarToGcNat (k := k) (State := State)
          (featureBound k State u.length S) (atmToGc atm u S).numVars0
          (clauseWidthBound k State u.length S) (featureBound k State u.length S + 1))).map
        (padTo4Clause ((atmToGc atm u S).numVars0 + (atmToGc atm u S).numVars1, true)) ++
      ((phi1 atm u S).to3CNF.relabel
        (simVarToGcNat (k := k) (State := State)
          (featureBound k State u.length S) (atmToGc atm u S).numVars0
          (clauseWidthBound k State u.length S)
          ((atmToGc atm u S).numVars0 + featureBound k State u.length S + 1))).map
        (padTo4Clause ((atmToGc atm u S).numVars0 + (atmToGc atm u S).numVars1, false)) := by
  unfold atmToGc; rfl

theorem atmToGc_initVal (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    (atmToGc atm u S).initVal =
      (List.range (featureBound k State u.length S)).map
        (fun x => decide (x ∈ (initFeatures atm u S).map featureIndex)) ++
      List.replicate ((atmToGc atm u S).numVars0 + (atmToGc atm u S).numVars1 + 1 -
        featureBound k State u.length S) false := by
  unfold atmToGc; rfl

theorem atmToGc_eq_mk (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    atmToGc atm u S =
      ⟨(atmToGc atm u S).numVars0, (atmToGc atm u S).numVars1,
        (atmToGc atm u S).clauses, (atmToGc atm u S).initVal⟩ := by
  cases atmToGc atm u S; rfl

/-! ### Variable and clause-width bounds -/

/-- A `SimVar` lies within the feature-index window `featureBound k State n S`. -/
@[expose] def SimVarInWindow (n S : ℕ) : SimVar k State → Prop
  | .inl (_, φ) => featureIndex φ < featureBound k State n S
  | .inr _ => True

private theorem mem_atMostOne_spec {V : Type*} [DecidableEq V] {xs : List V} {d : Clause V}
    (hd : d ∈ CNF.atMostOne xs) :
    d.length = 2 ∧ ∀ l ∈ d, l.1 ∈ xs := by
  unfold CNF.atMostOne at hd
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hd
  obtain ⟨x, hx, y, ⟨hy, _⟩, rfl⟩ := hd
  refine ⟨rfl, fun l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> assumption

private theorem mem_vars_of_mem_oneHotSim {slot : Bool} {n S : ℕ} {c : Clause (SimVar k State)}
    (hc : c ∈ oneHotSim (k := k) (State := State) slot n S) :
    c.length ≤ clauseWidthBound k State n S ∧
    ∀ l ∈ c, ∃ φ ∈ Feature.basic n S, l.1 = .inl (slot, φ) := by
  unfold oneHotSim at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨g, hg, hcg⟩ := hc
  have hglen : g.length ≤ clauseWidthBound k State n S := by
    unfold clauseWidthBound
    rcases Feature.mem_groups.1 hg with rfl | rfl | ⟨i, rfl⟩ | ⟨i, z, -, rfl⟩ | rfl
    · simp; omega
    · simp; omega
    · simp [length_windowList]; omega
    · simp
    · simp [OutView.length_all]
  unfold CNF.exactlyOne at hcg
  rw [List.mem_append] at hcg
  rcases hcg with h1 | h2
  · simp only [CNF.atLeastOne, List.mem_singleton] at h1
    subst h1
    refine ⟨by simpa using hglen, fun l hl => ?_⟩
    rw [List.mem_map] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    rw [List.mem_map] at hv
    obtain ⟨φ, hφ, rfl⟩ := hv
    exact ⟨φ, Feature.mem_basic_iff_exists_mem_groups.2 ⟨g, hg, hφ⟩, rfl⟩
  · have ⟨hlen2, hmem⟩ := mem_atMostOne_spec h2
    refine ⟨by unfold clauseWidthBound; omega, fun l hl => ?_⟩
    obtain ⟨φ, hφ, heq⟩ := List.mem_map.1 (hmem l hl)
    exact ⟨φ, Feature.mem_basic_iff_exists_mem_groups.2 ⟨g, hg, hφ⟩, heq.symm⟩

theorem clauses_bound_phi (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    (∀ c ∈ phi0 atm u S, c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1) ∧
    (∀ c ∈ phi1 atm u S, c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1) := by
  have hread : ∀ slot c, c ∈ readSim (k := k) (State := State) slot u S →
      c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1 := by
    intro slot c hc
    unfold readSim at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · simp only [List.mem_flatMap, List.mem_finRange, mem_windowList, List.mem_map,
        Feature.mem_symbols, true_and] at hc
      obtain ⟨i, z, hz, s, rfl⟩ := hc
      refine ⟨by simp [Clause.imp, Clause.impLits, clauseWidthBound], fun l hl => ?_⟩
      simp only [Clause.imp, Clause.impLits, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact featureIndex_lt_bound_basic (Feature.head_mem_basic i hz)
      · exact featureIndex_lt_bound_basic (Feature.cell_mem_basic i hz s)
      · exact featureIndex_lt_bound_read i s
    · rw [List.mem_map] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      rw [List.mem_range] at hj
      refine ⟨by simp [Clause.imp, Clause.impLits, clauseWidthBound], fun l hl => ?_⟩
      simp only [Clause.imp, Clause.impLits, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact featureIndex_lt_bound_basic (Feature.inPos_mem_basic hj)
      · exact featureIndex_lt_bound_inRead _
  have hsit : ∀ slot c, c ∈ sitSim (k := k) (State := State) slot →
      c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1 := by
    intro slot c hc
    unfold sitSim at hc
    rw [List.mem_map] at hc
    obtain ⟨y, _, rfl⟩ := hc
    refine ⟨by simp [Clause.imp, Clause.impLits, clauseWidthBound]; omega, fun l hl => ?_⟩
    simp only [Clause.imp, Clause.impLits, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with ⟨_, ⟨v, rfl | rfl | ⟨i, _, rfl⟩, rfl⟩, rfl⟩ | rfl
    · exact featureIndex_lt_bound_basic (Feature.state_mem_basic _)
    · exact featureIndex_lt_bound_inRead _
    · exact featureIndex_lt_bound_read i _
    · exact featureIndex_lt_bound_sit y
  have huniq : ∀ slot c, c ∈ uniqueSim (k := k) (State := State) slot →
      c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1 := by
    intro slot c hc
    unfold uniqueSim at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      Feature.mem_situations] at hc
    rcases hc with (⟨i, hc⟩ | hc) | ⟨y, hc⟩
    · have ⟨hlen2, hmem⟩ := mem_atMostOne_spec hc
      refine ⟨by unfold clauseWidthBound; omega, fun l hl => ?_⟩
      obtain ⟨s, _, heq⟩ := List.mem_map.1 (hmem l hl)
      rw [← heq]; exact featureIndex_lt_bound_read i s
    · have ⟨hlen2, hmem⟩ := mem_atMostOne_spec hc
      refine ⟨by unfold clauseWidthBound; omega, fun l hl => ?_⟩
      obtain ⟨s, _, heq⟩ := List.mem_map.1 (hmem l hl)
      rw [← heq]; exact featureIndex_lt_bound_inRead s
    · simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with rfl | rfl | ⟨i, rfl⟩
      · refine ⟨by simp [Clause.imp, Clause.impLits, clauseWidthBound], fun l hl => ?_⟩
        simp only [Clause.imp, Clause.impLits, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact featureIndex_lt_bound_sit y
        · exact featureIndex_lt_bound_basic (Feature.state_mem_basic _)
      · refine ⟨by simp [Clause.imp, Clause.impLits, clauseWidthBound], fun l hl => ?_⟩
        simp only [Clause.imp, Clause.impLits, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact featureIndex_lt_bound_sit y
        · exact featureIndex_lt_bound_inRead _
      · refine ⟨by simp [Clause.imp, Clause.impLits, clauseWidthBound], fun l hl => ?_⟩
        simp only [Clause.imp, Clause.impLits, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact featureIndex_lt_bound_sit y
        · exact featureIndex_lt_bound_read i _
  have hcopy : ∀ src dst q c, c ∈ copySim (k := k) (State := State) src dst q u.length S →
      c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1 := by
    intro src dst q c hc
    unfold copySim at hc
    rw [List.mem_map] at hc
    obtain ⟨φ, hφ, rfl⟩ := hc
    refine ⟨by simp [clauseWidthBound], fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact featureIndex_lt_bound_basic (Feature.state_mem_basic _)
    · exact featureIndex_lt_bound_basic hφ
    · exact featureIndex_lt_bound_basic hφ
  have hstep : ∀ src dst tm q coin c,
      c ∈ stepSim (k := k) (State := State) src dst tm q coin u.length S →
      c.length ≤ clauseWidthBound k State u.length S ∧
      ∀ l ∈ c, SimVarInWindow u.length S l.1 := by
    intro src dst tm q coin c hc
    unfold stepSim at hc
    simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨φ, hφ, t, ht, rfl⟩ := hc
    have htlen : t.length ≤ 3 := Feature.length_le_three_of_mem_stepTerms tm ht
    refine ⟨by simp [Clause.impLits, clauseWidthBound]; omega, fun l hl => ?_⟩
    simp only [Clause.impLits, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | ⟨_, ⟨y, hy, rfl⟩, rfl⟩ | rfl
    · exact featureIndex_lt_bound_basic (Feature.state_mem_basic _)
    · trivial
    · rcases Feature.mem_basic_of_mem_stepTerms tm hφ ht hy with hb | ⟨s, hEq⟩
      · exact featureIndex_lt_bound_basic hb
      · rw [hEq]; exact featureIndex_lt_bound_sit s
    · exact featureIndex_lt_bound_basic hφ
  constructor <;>
  · intro c hc
    simp only [phi0, phi1, List.mem_append, List.mem_singleton, List.mem_flatMap] at hc
    rcases hc with (((((((hc | hc) | hc) | hc) | rfl) | hc) | ⟨q, -, hc⟩) | ⟨q, -, hc | hc⟩)
    · have h := mem_vars_of_mem_oneHotSim hc
      exact ⟨h.1, fun l hl => by
        obtain ⟨φ, hφ, heq⟩ := h.2 l hl
        rw [heq]; exact featureIndex_lt_bound_basic hφ⟩
    · exact hread _ c hc
    · exact hsit _ c hc
    · exact huniq _ c hc
    · refine ⟨by simp [clauseWidthBound], fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact featureIndex_lt_bound_basic (Feature.state_mem_basic _)
      · exact featureIndex_lt_bound_basic (Feature.out_mem_basic _)
    · exact hcopy _ _ _ c hc
    · exact hcopy _ _ _ c hc
    · exact hstep _ _ _ _ _ c hc
    · exact hstep _ _ _ _ _ c hc

private theorem fresh_idx_lt_of_mem_splitAux {V : Type*} (i : ℕ) :
    ∀ (j : ℕ) (carry : Literal (V ⊕ (ℕ × ℕ))) (rest : Clause (V ⊕ (ℕ × ℕ))),
    (∀ l ∈ carry :: rest, match l.1 with | .inl _ => True | .inr p => p.1 = i ∧ p.2 < j) →
    ∀ d ∈ Clause.splitAux (fun k => Sum.inr (i, k)) j carry rest,
    ∀ l ∈ d, match l.1 with
      | .inl _ => True
      | .inr p => p.1 = i ∧ p.2 < j + rest.length := by
  intro j carry rest
  fun_induction Clause.splitAux (fun k => Sum.inr (i, k)) j carry rest with
  | case1 j carry b c d rest ih =>
    intro hpre e he l hl
    rcases List.mem_cons.1 he with rfl | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | hl | hl
      · rw [hl]
        have h := hpre carry (List.mem_cons_self ..)
        cases h1 : carry.1 with
        | inl _ => trivial
        | inr p => rw [h1] at h; exact ⟨h.1, by simp; omega⟩
      · rw [hl]
        have h := hpre b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        cases h1 : b.1 with
        | inl _ => trivial
        | inr p => rw [h1] at h; exact ⟨h.1, by simp; omega⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · have hnext : ∀ x ∈ (Sum.inr (i, j), false) :: c :: d :: rest,
          match x.1 with | .inl _ => True | .inr p => p.1 = i ∧ p.2 < j + 1 := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨rfl, by omega⟩
        · have h := hpre x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          cases h1 : x.1 with
          | inl _ => trivial
          | inr p => rw [h1] at h; exact ⟨h.1, by omega⟩
      have hr := ih hnext e he l hl
      cases h1 : l.1 with
      | inl _ => trivial
      | inr p => rw [h1] at hr; simp only [List.length_cons] at hr ⊢; exact ⟨hr.1, by omega⟩
  | case2 j carry rest _ =>
    intro hpre e he l hl
    obtain rfl := List.mem_singleton.1 he
    have h := hpre l hl
    cases h1 : l.1 with
    | inl _ => trivial
    | inr p => rw [h1] at h; exact ⟨h.1, by omega⟩

omit [DecidableEq State] in
theorem var_mem_to3CNF_bound {φ : CNF (SimVar k State)} {n S : ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ clauseWidthBound k State n S ∧
      ∀ l ∈ c, SimVarInWindow n S l.1)
    {d : Clause (SimVar k State ⊕ (ℕ × ℕ))} (hd : d ∈ φ.to3CNF)
    {l : Literal (SimVar k State ⊕ (ℕ × ℕ))} (hl : l ∈ d) :
    match l.1 with
    | .inl v => SimVarInWindow n S v
    | .inr (i, j) => i < φ.length ∧ j < clauseWidthBound k State n S := by
  unfold CNF.to3CNF at hd
  rw [List.mem_flatMap] at hd
  obtain ⟨⟨c, i⟩, hci, hd⟩ := hd
  rw [List.mem_zipIdx_iff_getElem?] at hci
  have hi : i < φ.length := by
    cases h : φ[i]? with
    | none => simp [h] at hci
    | some x => exact (List.getElem?_eq_some_iff.1 h).1
  have hcmem : c ∈ φ := List.mem_of_getElem? (by simpa using hci)
  have ⟨hclen, hcvars⟩ := hφ c hcmem
  cases c with
  | nil =>
    simp only [Clause.relabel, List.map_nil, Clause.split3, List.mem_singleton] at hd
    subst hd; simp at hl
  | cons a rest =>
    have hfresh := fresh_idx_lt_of_mem_splitAux i 0 (Prod.map Sum.inl id a)
      (Clause.relabel Sum.inl rest) (fun x hx => by
        have hx' : x ∈ Clause.relabel (Sum.inl (β := ℕ × ℕ)) (a :: rest) := by
          simpa [Clause.relabel] using hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx'
        trivial) d hd l hl
    cases hv : l.1 with
    | inl v =>
      have haux_inl : ∀ (j : ℕ) (carry : Literal (SimVar k State ⊕ (ℕ × ℕ)))
          (r : Clause (SimVar k State ⊕ (ℕ × ℕ))),
          (∀ x ∈ carry :: r, ∀ w, x.1 = .inl w → SimVarInWindow n S w) →
          ∀ e ∈ Clause.splitAux (fun m => Sum.inr (i, m)) j carry r,
          ∀ x ∈ e, ∀ w, x.1 = .inl w → SimVarInWindow n S w := by
        intro j carry r
        fun_induction Clause.splitAux (fun m => Sum.inr (i, m)) j carry r with
        | case1 j carry b c' d' r' ih =>
          intro hp e he x hx w hw
          rcases List.mem_cons.1 he with rfl | he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | hx | hx
            · rw [hx] at hw; exact hp carry (List.mem_cons_self ..) w hw
            · rw [hx] at hw; exact hp b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) w hw
            · rw [hx] at hw; simp at hw
          · refine ih (fun y hy u hu => ?_) e he x hx w hw
            rcases List.mem_cons.1 hy with rfl | hy
            · simp at hu
            · exact hp y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) u hu
        | case2 j carry r' _ =>
          intro hp e he x hx w hw
          obtain rfl := List.mem_singleton.1 he
          exact hp x hx w hw
      exact haux_inl 0 _ _ (fun x hx w hw => by
        have hx' : x ∈ (a :: rest).map (Prod.map (Sum.inl (β := ℕ × ℕ)) id) := by
          simpa [Clause.relabel] using hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
        have : y.1 = w := Sum.inl.inj hw
        exact this ▸ hcvars y hy) d hd l hl v hv
    | inr p =>
      rw [hv] at hfresh
      have hrest_len : (Clause.relabel (Sum.inl (β := ℕ × ℕ)) rest).length = rest.length := by
        simp [Clause.relabel]
      rw [hrest_len] at hfresh
      simp only [List.length_cons] at hclen
      exact ⟨hfresh.1 ▸ hi, by omega⟩

theorem atmToGc_wellFormed (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    (atmToGc atm u S).WellFormed := by
  have ⟨h0, h1⟩ := clauses_bound_phi atm u S
  set F := featureBound k State u.length S
  set W := clauseWidthBound k State u.length S
  set p0 := phi0 atm u S
  set p1 := phi1 atm u S
  set n0 := F + 1 + p0.length * W
  set n1 := F + 1 + p1.length * W
  set turnIdx := n0 + n1
  rw [GcInstance.wellFormed_iff]
  refine ⟨?_, ?_⟩
  · simp only [atmToGc, GcInstance.numVars_eq, List.length_append, List.length_map,
      List.length_range, List.length_replicate]
    omega
  · intro c hc
    have hpad : ∀ (pad : GcLit) (d : List GcLit), pad.1 < (atmToGc atm u S).numVars →
        (∀ l ∈ d, l.1 < (atmToGc atm u S).numVars) →
        (padTo4Clause pad d).1.1.1 < (atmToGc atm u S).numVars ∧
        (padTo4Clause pad d).1.2.1 < (atmToGc atm u S).numVars ∧
        (padTo4Clause pad d).2.1.1 < (atmToGc atm u S).numVars ∧
        (padTo4Clause pad d).2.2.1 < (atmToGc atm u S).numVars := by
      intro pad d hpad hd
      have hmem_headD : ∀ xs : List GcLit, (∀ l ∈ xs, l.1 < (atmToGc atm u S).numVars) →
          (xs.headD pad).1 < (atmToGc atm u S).numVars := by
        intro xs hxs
        cases xs with
        | nil => exact hpad
        | cons a _ => exact hxs a (List.mem_cons_self ..)
      have htail : ∀ xs : List GcLit, (∀ l ∈ xs, l.1 < (atmToGc atm u S).numVars) →
          ∀ l ∈ xs.tail, l.1 < (atmToGc atm u S).numVars := by
        intro xs hxs l hl
        cases xs with
        | nil => simp at hl
        | cons _ _ => exact hxs l (List.mem_cons_of_mem _ hl)
      exact ⟨hmem_headD d hd, hmem_headD d.tail (htail d hd),
        hmem_headD d.tail.tail (htail _ (htail d hd)), hpad⟩
    have hturnLt : turnIdx < (atmToGc atm u S).numVars := by
      simp [atmToGc, GcInstance.numVars_eq, turnIdx, n0, n1, p0, p1, F, W]
    have hnumVars : (atmToGc atm u S).numVars = n0 + n1 + 1 := by
      simp [atmToGc, GcInstance.numVars_eq, n0, n1, p0, p1, F, W]
    simp only [atmToGc, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · refine hpad _ _ hturnLt fun l hl => ?_
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      have hb := var_mem_to3CNF_bound h0 hd' hl'
      rw [hnumVars]
      simp only [Prod.map_fst]
      cases hlv : l'.1 with
      | inl v =>
        rw [hlv] at hb
        rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
          simp only [simVarToGcNat, SimVarInWindow, F, W, p0, p1, n0, n1] at hb ⊢ <;> omega
      | inr ij =>
        rcases ij with ⟨i, j⟩
        rw [hlv] at hb
        have hi : i + 1 ≤ p0.length := hb.1
        have hj : j < W := hb.2
        have hmul : i * W + j < p0.length * W := by nlinarith
        simp only [simVarToGcNat, F, W, p0, p1, n0, n1] at hmul ⊢
        omega
    · refine hpad _ _ hturnLt fun l hl => ?_
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      have hb := var_mem_to3CNF_bound h1 hd' hl'
      rw [hnumVars]
      simp only [Prod.map_fst]
      cases hlv : l'.1 with
      | inl v =>
        rw [hlv] at hb
        rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
          simp only [simVarToGcNat, SimVarInWindow, F, W, p0, p1, n0, n1] at hb ⊢ <;> omega
      | inr ij =>
        rcases ij with ⟨i, j⟩
        rw [hlv] at hb
        have hi : i + 1 ≤ p1.length := hb.1
        have hj : j < W := hb.2
        have hmul : i * W + j < p1.length * W := by nlinarith
        simp only [simVarToGcNat, F, W, p0, p1, n0, n1] at hmul ⊢
        omega

/-! ### Semantic extraction & slot agreement -/

theorem evalClause_padTo4 {I : GcInstance} {α : Fin I.numVars → Bool}
    {pad : GcLit} {c : List GcLit} (hclen : c.length ≤ 3) :
    I.evalClause α (padTo4Clause pad c) = true ↔
      I.evalLit α pad = true ∨ ∃ l ∈ c, I.evalLit α l = true := by
  rw [GcInstance.evalClause_eq_true_iff]
  unfold padTo4Clause
  match c, hclen with
  | [], _ => simp
  | [a], _ => simp [or_comm]
  | [a, b], _ => simp; tauto
  | [a, b, d], _ => simp; tauto
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

/-- Valuation `α` of `atmToGc atm u S` encodes configuration `cfg` faithfully in slot `slot`
(`false` = `C⁰`, `true` = `C¹`) on all basic, read, input-read, and situation features. -/
@[expose] def AgreesSlot (atm : MultiTapeATM k Bool State) (slot : Bool) (u : List Bool) (S : ℕ)
    (α : Fin (atmToGc atm u S).numVars → Bool) (cfg : Cfg k Bool State u) : Prop :=
  let I := atmToGc atm u S
  let offset := if slot then I.numVars0 else 0
  (∀ φ ∈ Feature.basic u.length S,
    ∀ h : offset + featureIndex φ < I.numVars, α ⟨offset + featureIndex φ, h⟩ = true ↔
      φ.Holds cfg) ∧
  (∀ i s, ∀ h : offset + featureIndex (State := State) (.read i s) < I.numVars,
    α ⟨offset + featureIndex (.read i s), h⟩ = true ↔ (Feature.read i s).Holds cfg) ∧
  (∀ s, ∀ h : offset + featureIndex (k := k) (State := State) (.inRead s) < I.numVars,
    α ⟨offset + featureIndex (.inRead s), h⟩ = true ↔ (Feature.inRead s).Holds cfg) ∧
  (∀ y : Situation k State, ∀ h : offset + featureIndex (.sit y) < I.numVars,
    α ⟨offset + featureIndex (.sit y), h⟩ = true ↔ (Feature.sit y).Holds cfg)

/-- Extract the `SimVar` assignment from a `Gc` valuation `α` of `atmToGc atm u S`. -/
@[expose] noncomputable def gcToSimAssign (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ)
    (α : Fin (atmToGc atm u S).numVars → Bool) : SimVar k State → Bool
  | .inl (false, φ) =>
      if h : featureIndex φ < (atmToGc atm u S).numVars then α ⟨featureIndex φ, h⟩ else false
  | .inr false =>
      if h : featureBound k State u.length S < (atmToGc atm u S).numVars then
        α ⟨featureBound k State u.length S, h⟩
      else false
  | .inl (true, φ) =>
      if h : (atmToGc atm u S).numVars0 + featureIndex φ < (atmToGc atm u S).numVars then
        α ⟨(atmToGc atm u S).numVars0 + featureIndex φ, h⟩
      else false
  | .inr true =>
      if h : (atmToGc atm u S).numVars0 + featureBound k State u.length S <
          (atmToGc atm u S).numVars then
        α ⟨(atmToGc atm u S).numVars0 + featureBound k State u.length S, h⟩
      else false

theorem evalLit_turnVar_eq (I : GcInstance) (α : Fin I.numVars → Bool) (b : Bool) :
    I.evalLit α (I.numVars0 + I.numVars1, b) = true ↔ α I.turnVar = b := by
  have hlt : I.numVars0 + I.numVars1 < I.numVars := by
    simpa [GcInstance.turnVar_val] using I.turnVar.isLt
  rw [GcInstance.evalLit_eq_true_of_lt hlt]
  have hEq : (⟨I.numVars0 + I.numVars1, hlt⟩ : Fin I.numVars) = I.turnVar := Fin.ext (by simp)
  rw [hEq]

theorem evalFormula_turn_true_imp_phi1 (atm : MultiTapeATM k Bool State)
    (u : List Bool) (S : ℕ) (α : Fin (atmToGc atm u S).numVars → Bool)
    (hturn : α (atmToGc atm u S).turnVar = true)
    (hform : (atmToGc atm u S).evalFormula α = true) :
    (phi1 atm u S).eval (gcToSimAssign atm u S α) = true := by
  let I := atmToGc atm u S
  let F := featureBound k State u.length S
  let W := clauseWidthBound k State u.length S
  let p1 := phi1 atm u S
  let map1 := simVarToGcNat (k := k) (State := State) F I.numVars0 W (I.numVars0 + F + 1)
  let τ : SimVar k State ⊕ (ℕ × ℕ) → Bool := fun v =>
    if h : map1 v < I.numVars then α ⟨map1 v, h⟩ else false
  have hτ_inl : τ ∘ Sum.inl = gcToSimAssign atm u S α := by
    funext v
    rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
      rfl
  rw [← hτ_inl]
  apply CNF.eval_comp_inl_of_eval_to3CNF
  rw [CNF.eval_eq_true_iff]
  intro d hd
  have hmem : padTo4Clause (I.numVars0 + I.numVars1, false) (d.relabel map1) ∈ I.clauses := by
    simp only [I, atmToGc, List.mem_append, List.mem_map]
    exact Or.inr ⟨d.relabel map1, List.mem_map_of_mem hd, rfl⟩
  have hcl := (GcInstance.evalFormula_eq_true_iff I α).1 hform _ hmem
  have hdlen : (d.relabel map1).length ≤ 3 := by
    rw [Clause.length_relabel]
    exact CNF.length_le_three_of_mem_to3CNF hd
  rw [evalClause_padTo4 hdlen] at hcl
  have hpadFalse : I.evalLit α (I.numVars0 + I.numVars1, false) ≠ true := by
    intro h
    have := (evalLit_turnVar_eq I α false).1 h
    rw [hturn] at this
    cases this
  rcases hcl with hp | ⟨l, hl, hlev⟩
  · exact absurd hp hpadFalse
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rw [Clause.eval_eq_true_iff]
    refine ⟨l', hl', ?_⟩
    have hlt : map1 l'.1 < I.numVars := by
      have hb := var_mem_to3CNF_bound (clauses_bound_phi atm u S).2 hd hl'
      have hnumVars : I.numVars = I.numVars0 + I.numVars1 + 1 := I.numVars_eq
      rw [hnumVars]
      cases hlv : l'.1 with
      | inl v =>
        rw [hlv] at hb
        rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
          simp only [map1, simVarToGcNat, SimVarInWindow, I, atmToGc, F, W] at hb ⊢ <;> omega
      | inr ij =>
        rcases ij with ⟨i, j⟩
        rw [hlv] at hb
        have hi : i + 1 ≤ p1.length := hb.1
        have hj : j < W := hb.2
        have hmul : i * W + j < p1.length * W := by nlinarith
        simp only [map1, simVarToGcNat, I, atmToGc, F, W, p1] at hmul ⊢
        omega
    have hlev' := (GcInstance.evalLit_eq_true_of_lt (I := I) (l := Prod.map map1 id l') hlt).1 hlev
    simp only [Prod.map_fst, Prod.map_snd, id_eq] at hlev'
    simp [τ, hlt, hlev']

theorem evalFormula_turn_false_imp_phi0 (atm : MultiTapeATM k Bool State)
    (u : List Bool) (S : ℕ) (α : Fin (atmToGc atm u S).numVars → Bool)
    (hturn : α (atmToGc atm u S).turnVar = false)
    (hform : (atmToGc atm u S).evalFormula α = true) :
    (phi0 atm u S).eval (gcToSimAssign atm u S α) = true := by
  let I := atmToGc atm u S
  let F := featureBound k State u.length S
  let W := clauseWidthBound k State u.length S
  let p0 := phi0 atm u S
  let map0 := simVarToGcNat (k := k) (State := State) F I.numVars0 W (F + 1)
  let τ : SimVar k State ⊕ (ℕ × ℕ) → Bool := fun v =>
    if h : map0 v < I.numVars then α ⟨map0 v, h⟩ else false
  have hτ_inl : τ ∘ Sum.inl = gcToSimAssign atm u S α := by
    funext v
    rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
      rfl
  rw [← hτ_inl]
  apply CNF.eval_comp_inl_of_eval_to3CNF
  rw [CNF.eval_eq_true_iff]
  intro d hd
  have hmem : padTo4Clause (I.numVars0 + I.numVars1, true) (d.relabel map0) ∈ I.clauses := by
    simp only [I, atmToGc, List.mem_append, List.mem_map]
    exact Or.inl ⟨d.relabel map0, List.mem_map_of_mem hd, rfl⟩
  have hcl := (GcInstance.evalFormula_eq_true_iff I α).1 hform _ hmem
  have hdlen : (d.relabel map0).length ≤ 3 := by
    rw [Clause.length_relabel]
    exact CNF.length_le_three_of_mem_to3CNF hd
  rw [evalClause_padTo4 hdlen] at hcl
  have hpadFalse : I.evalLit α (I.numVars0 + I.numVars1, true) ≠ true := by
    intro h
    have := (evalLit_turnVar_eq I α true).1 h
    rw [hturn] at this
    exact Bool.false_ne_true this
  rcases hcl with hp | ⟨l, hl, hlev⟩
  · exact absurd hp hpadFalse
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rw [Clause.eval_eq_true_iff]
    refine ⟨l', hl', ?_⟩
    have hlt : map0 l'.1 < I.numVars := by
      have hb := var_mem_to3CNF_bound (clauses_bound_phi atm u S).1 hd hl'
      have hnumVars : I.numVars = I.numVars0 + I.numVars1 + 1 := I.numVars_eq
      rw [hnumVars]
      cases hlv : l'.1 with
      | inl v =>
        rw [hlv] at hb
        rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
          simp only [map0, simVarToGcNat, SimVarInWindow, I, atmToGc, F, W] at hb ⊢ <;> omega
      | inr ij =>
        rcases ij with ⟨i, j⟩
        rw [hlv] at hb
        have hi : i + 1 ≤ p0.length := hb.1
        have hj : j < W := hb.2
        have hmul : i * W + j < p0.length * W := by nlinarith
        simp only [map0, simVarToGcNat, I, atmToGc, F, W, p0] at hmul ⊢
        omega
    have hlev' := (GcInstance.evalLit_eq_true_of_lt (I := I) (l := Prod.map map0 id l') hlt).1 hlev
    simp only [Prod.map_fst, Prod.map_snd, id_eq] at hlev'
    simp [τ, hlt, hlev']

theorem agreesSlot_of_basic_and_wf (atm : MultiTapeATM k Bool State) (slot : Bool)
    (u : List Bool) (S : ℕ) (α : Fin (atmToGc atm u S).numVars → Bool)
    {cfg : Cfg k Bool State u} (hb : ∀ i, |cfg.workTapePos i| ≤ S)
    (hone : (oneHotSim slot u.length S).eval (gcToSimAssign atm u S α) = true)
    (hread : (readSim slot u S).eval (gcToSimAssign atm u S α) = true)
    (hsit : (sitSim slot).eval (gcToSimAssign atm u S α) = true)
    (huniq : (uniqueSim slot).eval (gcToSimAssign atm u S α) = true)
    (hbasic : ∀ φ ∈ Feature.basic u.length S,
      φ.Holds cfg → gcToSimAssign atm u S α (.inl (slot, φ)) = true) :
    AgreesSlot atm slot u S α cfg := by
  set σ := gcToSimAssign atm u S α
  have hslot_eq : ∀ φ (h : (if slot then (atmToGc atm u S).numVars0 else 0) +
      featureIndex φ < (atmToGc atm u S).numVars),
      σ (.inl (slot, φ)) = α ⟨(if slot then (atmToGc atm u S).numVars0 else 0) +
        featureIndex φ, h⟩ := by
    intro φ h
    cases slot with
    | false =>
      have h' : featureIndex φ < (atmToGc atm u S).numVars := by simpa using h
      simp only [σ, gcToSimAssign, h', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, zero_add]
    | true =>
      have h' : (atmToGc atm u S).numVars0 + featureIndex φ < (atmToGc atm u S).numVars := by
        simpa using h
      simp only [σ, gcToSimAssign, h', ↓reduceDIte, ↓reduceIte]
  have hAgBasic : ∀ φ ∈ Feature.basic u.length S, σ (.inl (slot, φ)) = true ↔ φ.Holds cfg := by
    intro φ hφ
    obtain ⟨g, hg, hφg⟩ := Feature.mem_basic_iff_exists_mem_groups.1 hφ
    obtain ⟨ψ, hψg, hψ⟩ := Feature.exists_holds_of_mem_groups rfl hb hg
    have hg1 : (CNF.exactlyOne (g.map fun x => (Sum.inl (slot, x) : SimVar k State))).eval σ =
        true :=
      (CNF.eval_flatMap_eq_true_iff ..).1 hone g hg
    have hinj : Function.Injective (fun x : Feature k State =>
        (Sum.inl (slot, x) : SimVar k State)) :=
      fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2
    rw [CNF.eq_true_iff_of_eval_exactlyOne_map hinj hg1 hψg
      (hbasic ψ (Feature.mem_basic_iff_exists_mem_groups.2 ⟨g, hg, hψg⟩) hψ) hφg]
    exact ⟨fun e => e ▸ hψ, fun hφ' => Feature.eq_of_holds_of_mem_groups hg hφg hψg hφ' hψ⟩
  have hread_imp : ∀ i s, (Feature.read i s).Holds cfg → σ (.inl (slot, .read i s)) = true := by
    intro i s hs
    have hrw := hread
    rw [readSim, CNF.eval_append, Bool.and_eq_true] at hrw
    have h1 := (CNF.eval_flatMap_eq_true_iff ..).1 hrw.1 i (List.mem_finRange i)
    have h2 := (CNF.eval_flatMap_eq_true_iff ..).1 h1 (cfg.workTapePos i) (mem_windowList.2 (hb i))
    have h3 := (CNF.eval_map_eq_true_iff ..).1 h2 s (Feature.mem_symbols s)
    rw [Clause.eval_imp] at h3
    apply h3
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hAgBasic _ (Feature.head_mem_basic i (hb i))).2 rfl
    · exact (hAgBasic _ (Feature.cell_mem_basic i (hb i) s)).2 hs
  have hinRead_imp : ∀ s, (Feature.inRead s).Holds cfg → σ (.inl (slot, .inRead s)) = true := by
    intro s hs
    have hrw := hread
    rw [readSim, CNF.eval_append, Bool.and_eq_true] at hrw
    have h2 := (CNF.eval_map_eq_true_iff ..).1 hrw.2
      cfg.inputPos.val (List.mem_range.2 cfg.inputPos.isLt)
    rw [Clause.eval_imp] at h2
    have hEq : inputAt u cfg.inputPos.val = s := by
      rw [← Cfg.inputSymbol_eq_inputAt]; exact hs
    rw [hEq] at h2
    exact h2 fun v hv => by
      obtain rfl := List.mem_singleton.1 hv
      exact (hAgBasic _ (Feature.inPos_mem_basic cfg.inputPos.isLt)).2 rfl
  have huniq_parts := huniq
  unfold uniqueSim at huniq_parts
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff, List.mem_finRange,
    true_implies, Feature.mem_situations, CNF.eval_atMostOne, List.forall_mem_map,
    Feature.mem_symbols, CNF.eval_cons, CNF.eval_map_eq_true_iff, Clause.eval_imp,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq] at huniq_parts
  have hAgRead : ∀ i s, σ (.inl (slot, .read i s)) = true ↔ (Feature.read i s).Holds cfg := by
    intro i s
    refine ⟨fun h => ?_, hread_imp i s⟩
    have h0 := hread_imp i (cfg.workTapeSymbols i) rfl
    have heq := huniq_parts.1.1 i s (cfg.workTapeSymbols i) h h0
    have hsEq : s = cfg.workTapeSymbols i := by
      injection heq with h1; injection h1 with _ h2; injection h2
    exact hsEq.symm
  have hAgInRead : ∀ s, σ (.inl (slot, .inRead s)) = true ↔ (Feature.inRead s).Holds cfg := by
    intro s
    refine ⟨fun h => ?_, hinRead_imp s⟩
    have h0 := hinRead_imp cfg.inputSymbol rfl
    have heq := huniq_parts.1.2 s cfg.inputSymbol h h0
    have hsEq : s = cfg.inputSymbol := by
      injection heq with h1; injection h1 with _ h2; injection h2
    exact hsEq.symm
  have hAgSit : ∀ y : Situation k State,
      σ (.inl (slot, .sit y)) = true ↔ (Feature.sit y).Holds cfg := by
    intro y
    rw [Feature.holds_sit_iff]
    constructor
    · intro hy
      have hu := huniq_parts.2 y
      exact ⟨(hAgBasic _ (Feature.state_mem_basic _)).1 (hu.1 hy),
        (hAgInRead _).1 (hu.2.1 hy),
        fun i => (hAgRead i _).1 (hu.2.2 i hy)⟩
    · rintro ⟨hs, hi, hr⟩
      have hsc := (CNF.eval_map_eq_true_iff ..).1 hsit y (Feature.mem_situations y)
      rw [Clause.eval_imp] at hsc
      apply hsc
      intro v hv
      simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hv
      rcases hv with rfl | rfl | ⟨i, rfl⟩
      · exact (hAgBasic _ (Feature.state_mem_basic _)).2 hs
      · exact (hAgInRead _).2 hi
      · exact (hAgRead i _).2 (hr i)
  refine ⟨fun φ hφ h => ?_, fun i s h => ?_, fun s h => ?_, fun y h => ?_⟩
  · rw [← hslot_eq φ h]; exact hAgBasic φ hφ
  · rw [← hslot_eq _ h]; exact hAgRead i s
  · rw [← hslot_eq _ h]; exact hAgInRead s
  · rw [← hslot_eq _ h]; exact hAgSit y

theorem eval_wf_of_holds (slot : Bool) (u : List Bool) (S : ℕ)
    {cfg : Cfg k Bool State u} (hb : ∀ i, |cfg.workTapePos i| ≤ S)
    {σ : SimVar k State → Bool}
    (hσ : ∀ φ, σ (.inl (slot, φ)) = true ↔ φ.Holds cfg) :
    (oneHotSim slot u.length S).eval σ = true ∧
    (readSim slot u S).eval σ = true ∧
    (sitSim slot).eval σ = true ∧
    (uniqueSim slot).eval σ = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [oneHotSim, CNF.eval_flatMap_eq_true_iff]
    intro g hg
    obtain ⟨ψ, hψg, hψ⟩ := Feature.exists_holds_of_mem_groups rfl hb hg
    rw [CNF.eval_exactlyOne]
    refine ⟨?_, ?_⟩
    · exact ⟨.inl (slot, ψ), List.mem_map_of_mem hψg, (hσ ψ).2 hψ⟩
    · intro a ha b hb' h1 h2
      obtain ⟨φ₁, hφ₁, rfl⟩ := List.mem_map.1 ha
      obtain ⟨φ₂, hφ₂, rfl⟩ := List.mem_map.1 hb'
      congr 2
      exact Feature.eq_of_holds_of_mem_groups hg hφ₁ hφ₂ ((hσ φ₁).1 h1) ((hσ φ₂).1 h2)
  · simp only [readSim, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_map_eq_true_iff, Clause.eval_imp, List.mem_finRange, mem_windowList,
      Feature.mem_symbols, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_implies]
    refine ⟨fun i z _ s ⟨hh, hc⟩ => ?_, fun j _ hj => ?_⟩
    · have hh' : cfg.workTapePos i = z := (hσ _).1 hh
      have hc' : cfg.workTapes i z = s := (hσ _).1 hc
      exact (hσ _).2 (by simp [Feature.Holds, Cfg.workTapeSymbols, hh', hc'])
    · have hj' : cfg.inputPos.val = j := (hσ _).1 hj
      exact (hσ _).2 (by simp [Feature.Holds, Cfg.inputSymbol_eq_inputAt, hj'])
  · simp only [sitSim, CNF.eval_map_eq_true_iff, Clause.eval_imp, Feature.mem_situations,
      true_implies]
    intro y h
    rw [hσ, Feature.holds_sit_iff]
    refine ⟨(hσ _).1 (h _ (List.mem_cons_self ..)),
      (hσ _).1 (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun i => ?_⟩
    exact (hσ _).1 (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_finRange i)))))
  · simp only [uniqueSim, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_atMostOne, List.forall_mem_map, List.mem_finRange, Feature.mem_symbols,
      Feature.mem_situations, CNF.eval_cons, CNF.eval_map_eq_true_iff, Clause.eval_imp,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq, true_implies]
    refine ⟨⟨fun i s₁ s₂ h1 h2 => ?_, fun s₁ s₂ h1 h2 => ?_⟩, fun y => ?_⟩
    · have h1' : cfg.workTapeSymbols i = s₁ := (hσ _).1 h1
      have h2' : cfg.workTapeSymbols i = s₂ := (hσ _).1 h2
      rw [← h1', h2']
    · have h1' : cfg.inputSymbol = s₁ := (hσ _).1 h1
      have h2' : cfg.inputSymbol = s₂ := (hσ _).1 h2
      rw [← h1', h2']
    · refine ⟨fun hy => ?_, fun hy => ?_, fun i hy => ?_⟩
      · exact (hσ _).2 ((Feature.holds_sit_iff y).1 ((hσ _).1 hy)).1
      · exact (hσ _).2 ((Feature.holds_sit_iff y).1 ((hσ _).1 hy)).2.1
      · exact (hσ _).2 (((Feature.holds_sit_iff y).1 ((hσ _).1 hy)).2.2 i)

end Papers.arxiv_1811_00483.GcSim
