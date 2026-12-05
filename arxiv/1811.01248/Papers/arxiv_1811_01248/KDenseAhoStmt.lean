module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.KDenseAhoSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming `t`-Dense Aho–Corasick Automaton Program and Inner-Loop Lemmas

This module defines the first-order `w`-bit Word-RAM program `kdenseAhoStmt` implementing
Algorithm 1 (`main.tex:275-292`, correcting the `main.tex:286` typo `parent_edge(v)` to
`parent_edge(p)`) together with the `O(√m log m)`-bit streaming window and circular checkpoint
deque (`main.tex:301-303`) of Lemma 7 (`lemma:kdense_aho`, `main.tex:252-304`) in Dmitry
Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

All oracle calls (`trans`, `parent_edge`, `v ∈ W`, `link`, `flag`, `report`) are pure `RamExpr`
expressions bundled in `KDenseOracle` and invoked lexically via `RamExpr.letIn`, so
`kdenseAhoStmt` only mutates state registers `237..252` and never overwrites caller configuration
registers outside `230..259`.

## Main definitions

* `Papers.arxiv_1811_01248.KDenseOracle`: syntax bundle of the 6 `O(1)` Word-RAM oracle
  expressions for Lemma 7.
* `Papers.arxiv_1811_01248.KDenseOracleSpec`: semantic correctness specification for a
  `KDenseOracle` on `(D, W)` (requiring `eLink` only for `v ∈ W`).
* `Papers.arxiv_1811_01248.kdenseAhoStmt`: complete streaming `w`-bit Word-RAM `RamStmt` for
  multiple pattern matching using `3 * max 1 (Nat.sqrt m) + 5` scratch words.

## Main results

* `Papers.arxiv_1811_01248.exec_ahoReportStmt`: exact output emission and step bound for the
  report-tree chain traversal.
* `Papers.arxiv_1811_01248.exec_ahoRestoreStmt`: exact restoration of `T[i..j)` from a
  checkpoint `v_j` in `O(j - i)` Word-RAM steps.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM Cslib.Algorithms.Lean.AhoCorasick

/-! ## Word-RAM register map (`230..254`, disjoint from query registers `0..225` and `≥ 260`) -/

/-- Oracle argument register 1 (vertex `v` / `p` / `r`). -/
@[expose] def regAhoArg1 : ℕ := 230
/-- Oracle argument register 2 (character `c`). -/
@[expose] def regAhoArg2 : ℕ := 231
/-- Read-only parameter register holding `m + 1 = trieEdgeCount D + 1`. -/
@[expose] def regAhoM1 : ℕ := 232
/-- Read-only parameter register holding `T.length`. -/
@[expose] def regAhoLenT : ℕ := 233
/-- Read-only parameter register holding `B = max 1 (Nat.sqrt m)`. -/
@[expose] def regAhoB : ℕ := 234
/-- Read-only parameter register holding `winCap = 2 * B + 1`. -/
@[expose] def regAhoWinCap : ℕ := 235
/-- Read-only parameter register holding `ckptCap = B + 4`. -/
@[expose] def regAhoCkptCap : ℕ := 236

/-- Automaton current vertex register `v` (final return value). -/
@[expose] def regAhoV : ℕ := 237
/-- Automaton current text index register `i`. -/
@[expose] def regAhoI : ℕ := 238
/-- Maximum reached text index register `i_max`. -/
@[expose] def regAhoImax : ℕ := 239
/-- Frontier vertex register `v_{i_max}`. -/
@[expose] def regAhoVmax : ℕ := 240
/-- Exclusive right endpoint `winEnd` of the cached text window `[i, winEnd)`. -/
@[expose] def regAhoWinEnd : ℕ := 241

/-- Temporary character register `ch = T[i]`. -/
@[expose] def regAhoCh : ℕ := 242
/-- Temporary transition target register `next = trans(v, ch)`. -/
@[expose] def regAhoNext : ℕ := 243
/-- Backtracking cursor register `p`. -/
@[expose] def regAhoP : ℕ := 244
/-- Packed `parent_edge` scratch register `pe`. -/
@[expose] def regAhoPE : ℕ := 245
/-- Report-chain cursor register `r`. -/
@[expose] def regAhoR : ℕ := 246
/-- Pattern-flag scratch register. -/
@[expose] def regAhoFlag : ℕ := 247
/-- Window-restore target index register `j`. -/
@[expose] def regAhoJ : ℕ := 248
/-- Window-restore trie cursor register `cur`. -/
@[expose] def regAhoCur : ℕ := 249
/-- Window-restore text cursor register `pos`. -/
@[expose] def regAhoPos : ℕ := 250
/-- Cached `v ∈ W` test register. -/
@[expose] def regAhoInW : ℕ := 251
private def regAhoMinA : ℕ := 253
private def regAhoMinB : ℕ := 254

/-- Streaming checkpoint block size `B = max 1 (Nat.sqrt m)`. -/
@[expose] def ahoBlockB (m : ℕ) : ℕ := max 1 (Nat.sqrt m)

/-- Circular text window capacity `2 * B + 1`. -/
@[expose] def ahoWinCap (m : ℕ) : ℕ := 2 * ahoBlockB m + 1

/-- Circular checkpoint deque capacity `B + 4`. -/
@[expose] def ahoCkptCap (m : ℕ) : ℕ := ahoBlockB m + 4

/-- Total scratch word budget `S_work = 3 * B + 5 = O(√m)` words (`main.tex:303`). -/
@[expose] def ahoScratchWords (m : ℕ) : ℕ := ahoWinCap m + ahoCkptCap m

theorem ahoWinCap_eq (m : ℕ) : ahoWinCap m = 2 * ahoBlockB m + 1 := rfl

theorem ahoCkptCap_eq (m : ℕ) : ahoCkptCap m = ahoBlockB m + 4 := rfl

theorem ahoBlockB_pos (m : ℕ) : 1 ≤ ahoBlockB m := le_max_left 1 _

theorem ahoBlockB_le_succ (m : ℕ) : ahoBlockB m ≤ m + 1 := by
  unfold ahoBlockB
  have h := Nat.sqrt_le_self m
  omega

theorem ahoBlockB_mul_bound (m : ℕ) : m ≤ ahoBlockB m * (ahoBlockB m + 2) := by
  have h1 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have h2 : Nat.sqrt m ≤ ahoBlockB m := le_max_right 1 _
  have h3 : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ (ahoBlockB m + 1) * (ahoBlockB m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (ahoBlockB m + 1) * (ahoBlockB m + 1) = ahoBlockB m * (ahoBlockB m + 2) + 1 := by
    ring
  omega

theorem ahoScratchWords_eq (m : ℕ) : ahoScratchWords m = 3 * ahoBlockB m + 5 := by
  unfold ahoScratchWords ahoWinCap ahoCkptCap; omega

/-! ## Oracle syntax bundle and semantic specification -/

/-- The 6 read-only `RamExpr` oracles required by Lemma 7 (`main.tex:252-304`), taking arguments
in `regAhoArg1` (and `regAhoArg2` for `eTrans`). -/
structure KDenseOracle where
  /-- `trans(v, c)`: returns `num(str(v)c)` if `str(v)c` is a trie node, else `0`. -/
  eTrans : RamExpr
  /-- `parent_edge(v)` (`v > 0`): returns `selPos (bitArrayB D) v = c * (m + 1) + p`. -/
  eParEdge : RamExpr
  /-- Membership test `v ∈ W`: returns `1` if `v ∈ W`, else `0`. -/
  eInW : RamExpr
  /-- Failure link `link(v)` (invoked ONLY for `v ∈ W`, `v > 0`):
  returns `((failureTree D).parent v).val`. -/
  eLink : RamExpr
  /-- Pattern flag `flag[v]`: returns `1` if `flagBit D v = true`, else `0`. -/
  eFlag : RamExpr
  /-- Report link `report(v)`: returns `((reportTree D).parent v).val`. -/
  eReport : RamExpr

/-- Semantic specification of a `KDenseOracle` on `(D, W)` relative to fixed outer registers
`env₀` (outside `230..259`). Notice `hLink` is required ONLY for vertices `v ∈ W`. -/
@[expose]
def KDenseOracleSpec (O : KDenseOracle) (w : ℕ) (enc : List Bool) (S_work : ℕ)
    (text : List ℕ) (env₀ : ℕ → ℕ) {σ : ℕ} (D : List (List (Fin σ)))
    (W : Finset (Fin (trieEdgeCount D + 1))) : Prop :=
  (∀ (scratch : ℕ → ℕ) (env : ℕ → ℕ),
    (∀ r, r < 230 ∨ 260 ≤ r → env r = env₀ r) →
    (∀ (v : Fin (trieEdgeCount D + 1)) (c : Fin σ),
      env regAhoArg1 = v.val → env regAhoArg2 = c.val →
      ∃ t, evalExpr w enc S_work scratch text env O.eTrans =
        some (partialRankVal (bitArrayB D) ⟨c.val * (trieEdgeCount D + 1) + v.val, by
          have h1 : (c.val + 1) * (trieEdgeCount D + 1) ≤ σ * (trieEdgeCount D + 1) :=
            Nat.mul_le_mul_right _ c.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩, t)) ∧
    (∀ (v : Fin (trieEdgeCount D + 1)), 0 < v.val → env regAhoArg1 = v.val →
      ∃ t, evalExpr w enc S_work scratch text env O.eParEdge =
        some (selPos (bitArrayB D) v.val, t)) ∧
    (∀ (v : Fin (trieEdgeCount D + 1)), env regAhoArg1 = v.val →
      ∃ t, evalExpr w enc S_work scratch text env O.eInW =
        some (if v ∈ W then 1 else 0, t)) ∧
    (∀ (v : Fin (trieEdgeCount D + 1)), v ∈ W → 0 < v.val → env regAhoArg1 = v.val →
      ∃ t, evalExpr w enc S_work scratch text env O.eLink =
        some (((failureTree D).parent v).val, t)) ∧
    (∀ (v : Fin (trieEdgeCount D + 1)), env regAhoArg1 = v.val →
      ∃ t, evalExpr w enc S_work scratch text env O.eFlag =
        some (if flagBit D v then 1 else 0, t)) ∧
    (∀ (v : Fin (trieEdgeCount D + 1)), env regAhoArg1 = v.val →
      ∃ t, evalExpr w enc S_work scratch text env O.eReport =
        some (((reportTree D).parent v).val, t)))

/-- Call a unary oracle expression lexically via `RamExpr.letIn` on `regAhoArg1`. -/
@[expose] def callAho1 (e arg : RamExpr) : RamExpr :=
  .letIn regAhoArg1 arg e

/-- Call a binary oracle expression lexically via `RamExpr.letIn` on `regAhoArg1`, `regAhoArg2`. -/
@[expose] def callAho2 (e a1 a2 : RamExpr) : RamExpr :=
  .letIn regAhoArg1 a1 (.letIn regAhoArg2 a2 e)

/-! ## Automaton `RamStmt` components -/

/-- Report loop traversing `reportTree D` from `v`, emitting `(i_max, r)` for every pattern
vertex along the chain (`main.tex:257, 277`). -/
def ahoReportStmt (O : KDenseOracle) : RamStmt :=
  .seq (.assign regAhoR (.var regAhoV))
    (.whileLoop (.lt (.const 0) (.var regAhoR))
      (.seq (.assign regAhoFlag (callAho1 O.eFlag (.var regAhoR)))
      (.seq (.ite (.var regAhoFlag) (.emit (.var regAhoImax) (.var regAhoR)) .skip)
        (.assign regAhoR (callAho1 O.eReport (.var regAhoR))))))

/-- Record checkpoint `v` into circular checkpoint deque when `i_max % B = 0` (`main.tex:301`). -/
def ahoCkptWriteStmt : RamStmt :=
  .ite (.eq (eMod (.var regAhoImax) (.var regAhoB)) (.const 0))
    (.writeScratch
      (eAdd (.var regAhoWinCap)
        (eMod (eDiv (.var regAhoImax) (.var regAhoB)) (.var regAhoCkptCap)))
      (.var regAhoV))
    .skip

/-- Update frontier `(i_max, v_max, winEnd)` on reaching a new text position, optionally running
the report loop (`main.tex:276-278, 301`). -/
@[expose] def ahoFrontierStmt (O : KDenseOracle) (withReport : Bool) : RamStmt :=
  .seq (.assign regAhoImax (.var regAhoI))
  (.seq (.assign regAhoVmax (.var regAhoV))
  (.seq (.assign regAhoWinEnd (.var regAhoI))
    (if withReport then .seq ahoCkptWriteStmt (ahoReportStmt O) else ahoCkptWriteStmt)))

/-- Restore cached text window `[i, j)` (`j = min i_max ((i / B + 1) * B)`) from checkpoint `v_j`
using `parent_edge` (`main.tex:301`). -/
def ahoRestoreStmt (O : KDenseOracle) : RamStmt :=
  .seq (.assign regAhoJ
    (eMin regAhoMinA regAhoMinB (.var regAhoImax)
      (eMul (eAdd (eDiv (.var regAhoI) (.var regAhoB)) (.const 1)) (.var regAhoB))))
  (.seq (.ite (.eq (.var regAhoJ) (.var regAhoImax))
    (.assign regAhoCur (.var regAhoVmax))
    (.assign regAhoCur
      (.readScratch (eAdd (.var regAhoWinCap)
        (eMod (eDiv (.var regAhoJ) (.var regAhoB)) (.var regAhoCkptCap))))))
  (.seq (.assign regAhoPos (.var regAhoJ))
  (.seq (.whileLoop (.lt (.var regAhoI) (.var regAhoPos))
    (.seq (.assign regAhoPos (eSub (.var regAhoPos) (.const 1)))
    (.seq (.assign regAhoPE (callAho1 O.eParEdge (.var regAhoCur)))
    (.seq (.writeScratch (eMod (.var regAhoPos) (.var regAhoWinCap))
            (eDiv (.var regAhoPE) (.var regAhoM1)))
      (.assign regAhoCur (eMod (.var regAhoPE) (.var regAhoM1)))))))
    (.assign regAhoWinEnd (.var regAhoJ)))))

/-- `t`-dense backtracking loop (`main.tex:285-287`, with `parent_edge(p)`): walks up from `v`
until reaching an ancestor `p ∈ W`, decrementing `i` and extending the cached text window to the
left while trimming `winEnd` to maintain `winEnd - i ≤ 2B` (`main.tex:301`). -/
@[expose] def ahoBacktrackStmt (O : KDenseOracle) : RamStmt :=
  .seq (.assign regAhoP (.var regAhoV))
  (.seq (.assign regAhoInW (callAho1 O.eInW (.var regAhoP)))
    (.whileLoop (.eq (.var regAhoInW) (.const 0))
      (.seq (.assign regAhoPE (callAho1 O.eParEdge (.var regAhoP)))
      (.seq (.assign regAhoP (eMod (.var regAhoPE) (.var regAhoM1)))
      (.seq (.assign regAhoI (eSub (.var regAhoI) (.const 1)))
      (.seq (.writeScratch (eMod (.var regAhoI) (.var regAhoWinCap))
              (eDiv (.var regAhoPE) (.var regAhoM1)))
      (.seq (.ite (.lt (eMul (.const 2) (.var regAhoB))
                    (eSub (.var regAhoWinEnd) (.var regAhoI)))
              (.assign regAhoWinEnd (eSub (.var regAhoWinEnd) (.const 1)))
              .skip)
        (.assign regAhoInW (callAho1 O.eInW (.var regAhoP))))))))))

/-- Single outer iteration of Algorithm 1 with streaming window restoration (`main.tex:275-303`). -/
@[expose] def kdenseAhoBody (O : KDenseOracle) : RamStmt :=
  .seq (.ite (.eq (.var regAhoI) (.var regAhoWinEnd))
    (.ite (.lt (.var regAhoI) (.var regAhoImax)) (ahoRestoreStmt O) .skip)
    .skip)
  (.seq (.ite (.lt (.var regAhoI) (.var regAhoImax))
    (.assign regAhoCh (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))))
    (.assign regAhoCh (.readText (.var regAhoI))))
  (.seq (.assign regAhoNext (callAho2 O.eTrans (.var regAhoV) (.var regAhoCh)))
    (.ite (.var regAhoNext)
      (.seq (.assign regAhoV (.var regAhoNext))
      (.seq (.assign regAhoI (eAdd (.var regAhoI) (.const 1)))
        (.ite (.lt (.var regAhoImax) (.var regAhoI)) (ahoFrontierStmt O true) .skip)))
      (.seq (ahoBacktrackStmt O)
        (.ite (.eq (.var regAhoP) (.const 0))
          (.seq (.assign regAhoV (.const 0))
          (.seq (.assign regAhoI (eAdd (.var regAhoI) (.const 1)))
            (.ite (.lt (.var regAhoImax) (.var regAhoI)) (ahoFrontierStmt O false) .skip)))
          (.assign regAhoV (callAho1 O.eLink (.var regAhoP))))))))

/-- Complete streaming `t`-dense Aho–Corasick automaton program (`main.tex:275-303`).
Expects `regAhoM1 = m + 1`, `regAhoLenT = T.length`, `regAhoB = B`, `regAhoWinCap = 2 * B + 1`,
and `regAhoCkptCap = B + 4` in the initial register environment. -/
@[expose] def kdenseAhoStmt (O : KDenseOracle) : RamStmt :=
  .seq (.assign regAhoV (.const 0))
  (.seq (.assign regAhoI (.const 0))
  (.seq (.assign regAhoImax (.const 0))
  (.seq (.assign regAhoVmax (.const 0))
  (.seq (.assign regAhoWinEnd (.const 0))
  (.seq (.writeScratch (.var regAhoWinCap) (.const 0))
    (.whileLoop (.lt (.var regAhoI) (.var regAhoLenT)) (kdenseAhoBody O)))))))

/-! ## Step-count bounds and report-chain step measure -/

/-- Exact number of `reportTree` parent hops until reaching root `0`. -/
def reportSteps {σ : ℕ} (D : List (List (Fin σ))) (v : Fin (trieEdgeCount D + 1)) : ℕ :=
  if _hv : 0 < v.val then 1 + reportSteps D ((reportTree D).parent v) else 0
termination_by v.val
decreasing_by exact (reportTree D).parent_lt v _hv

theorem reportSteps_zero {σ : ℕ} (D : List (List (Fin σ))) : reportSteps D 0 = 0 := by
  rw [reportSteps]; simp

theorem reportSteps_pos {σ : ℕ} (D : List (List (Fin σ))) {v : Fin (trieEdgeCount D + 1)}
    (hv : 0 < v.val) :
    reportSteps D v = 1 + reportSteps D ((reportTree D).parent v) := by
  rw [reportSteps]; simp [hv]

private theorem reportSteps_eq_of_zero_or_flag {σ : ℕ} (D : List (List (Fin σ)))
    (v : Fin (trieEdgeCount D + 1)) :
    (v.val = 0 ∨ flagBit D v = true) → reportSteps D v = (reportChain D v).length := by
  suffices ∀ n (v : Fin (trieEdgeCount D + 1)), v.val ≤ n →
      (v.val = 0 ∨ flagBit D v = true) → reportSteps D v = (reportChain D v).length from
    this v.val v le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv _
    have h0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst h0; rw [reportSteps_zero, reportChain_zero]; rfl
  | succ n ih =>
    intro v hv hvf
    by_cases hv0 : v.val = 0
    · have h0 : v = 0 := Fin.ext hv0
      subst h0; rw [reportSteps_zero, reportChain_zero]; rfl
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
      have hflag : flagBit D v = true := hvf.resolve_left hv0
      have hpar_lt := (reportTree D).parent_lt v hv_pos
      have hpar_cond : ((reportTree D).parent v).val = 0 ∨
          flagBit D ((reportTree D).parent v) = true := by
        by_cases hp0 : ((reportTree D).parent v).val = 0
        · exact Or.inl hp0
        · exact Or.inr (flagBit_reportTree_parent D v (Nat.pos_of_ne_zero hp0))
      rw [reportSteps_pos D hv_pos, reportChain_pos D hv_pos, hflag, ite_eq_left rfl,
        List.length_append, List.length_singleton, ih _ (by omega) hpar_cond]

/-- Report-loop iterations are bounded by `(reportChain D v).length + 1`. -/
theorem reportSteps_le_length_succ {σ : ℕ} (D : List (List (Fin σ)))
    (v : Fin (trieEdgeCount D + 1)) :
    reportSteps D v ≤ (reportChain D v).length + 1 := by
  by_cases hv0 : v.val = 0
  · have h0 : v = 0 := Fin.ext hv0
    subst h0; rw [reportSteps_zero, reportChain_zero]; omega
  · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
    have hpar_cond : ((reportTree D).parent v).val = 0 ∨
        flagBit D ((reportTree D).parent v) = true := by
      by_cases hp0 : ((reportTree D).parent v).val = 0
      · exact Or.inl hp0
      · exact Or.inr (flagBit_reportTree_parent D v (Nat.pos_of_ne_zero hp0))
    rw [reportSteps_pos D hv_pos, reportChain_pos D hv_pos, List.length_append,
      reportSteps_eq_of_zero_or_flag D _ hpar_cond]
    cases flagBit D v <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.length_singleton, List.length_nil] <;> omega

/-- Per-iteration step bound of `ahoReportStmt`. -/
@[expose] def ahoReportIterBound (O : KDenseOracle) : ℕ :=
  O.eFlag.stepBound + O.eReport.stepBound + 20

/-- Fixed overhead step bound of `ahoReportStmt`. -/
def ahoReportBaseBound : ℕ :=
  (RamExpr.lt (.const 0) (.var regAhoR)).stepBound + 10

/-- Per-iteration step bound of `ahoRestoreStmt`. -/
@[expose] def ahoRestoreIterBound (O : KDenseOracle) : ℕ :=
  O.eParEdge.stepBound + 30

/-- Fixed overhead step bound of `ahoRestoreStmt`. -/
def ahoRestoreBaseBound : ℕ :=
  (eMin regAhoMinA regAhoMinB (.var regAhoImax)
    (eMul (eAdd (eDiv (.var regAhoI) (.var regAhoB)) (.const 1)) (.var regAhoB))).stepBound +
  (RamExpr.lt (.var regAhoI) (.var regAhoPos)).stepBound + 30

/-- Per-iteration step bound of `ahoBacktrackStmt`. -/
@[expose] def ahoBacktrackIterBound (O : KDenseOracle) : ℕ :=
  O.eParEdge.stepBound + O.eInW.stepBound + 45

/-- Fixed overhead step bound of `ahoBacktrackStmt`. -/
@[expose] def ahoBacktrackBaseBound (O : KDenseOracle) : ℕ :=
  O.eInW.stepBound + 15

theorem ahoBacktrackIterBound_eq (O : KDenseOracle) :
    ahoBacktrackIterBound O = O.eParEdge.stepBound + O.eInW.stepBound + 45 := rfl

theorem ahoBacktrackBaseBound_eq (O : KDenseOracle) :
    ahoBacktrackBaseBound O = O.eInW.stepBound + 15 := rfl

/-- Fixed overhead step bound of `ahoCkptWriteStmt`. -/
@[expose] def ahoCkptWriteBound : ℕ := 25

/-! ## Helper lemmas for modular `RamExpr` evaluation and circular indexing -/

/-- Evaluate `.var r` given `env r = val < 2 ^ w`. -/
theorem eval_var_of_eq {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {r val : ℕ} (hr : env r = val) (hval : val < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.var r) = some (val, 1) := by
  have h := evalExpr_var (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) (env := env) (v := r) (hr ▸ hval)
  rwa [hr] at h

/-- Updating any register in `[230, 260)` preserves outer-register agreement with `env₀`. -/
theorem update_agree_outer {env env₀ : ℕ → ℕ} {r val : ℕ}
    (hagree : ∀ k, k < 230 ∨ 260 ≤ k → env k = env₀ k)
    (hr : 230 ≤ r ∧ r < 260) :
    ∀ k, k < 230 ∨ 260 ≤ k → Function.update env r val k = env₀ k := by
  intro k hk
  rw [Function.update_of_ne (by omega)]
  exact hagree k hk

/-- Two naturals `a < b` with `b - a < mod` have distinct remainders modulo `mod`. -/
theorem mod_ne_of_sub_lt {a b m : ℕ} (hab : a < b) (hdiff : b - a < m) : a % m ≠ b % m := by
  intro hmeq
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hba : b - a = m * (b / m - a / m) := by
    rw [Nat.mul_sub_left_distrib]; omega
  have hq : 1 ≤ b / m - a / m := by
    by_contra h0
    have hz : b / m - a / m = 0 := by omega
    rw [hz, Nat.mul_zero] at hba; omega
  have hle : m ≤ m * (b / m - a / m) := Nat.le_mul_of_pos_right m hq
  omega

/-! ## Inner-loop execution theorems -/

/-- Exact execution of `ahoReportStmt O`: appends `(reportChain D v).map (fun u => (i_max, u.val))`
to `s.output` in `≤ reportSteps D v * ahoReportIterBound O + ahoReportBaseBound` steps, modifying
only `regAhoR` and `regAhoFlag` and leaving `scratch` unchanged. -/
theorem exec_ahoReportStmt {O : KDenseOracle} {w : ℕ} {enc : List Bool} {S_work : ℕ}
    {text : List ℕ} {env₀ : ℕ → ℕ} {σ : ℕ} {D : List (List (Fin σ))}
    {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc S_work text env₀ D W)
    (hw1 : 1 ≤ w)
    {s : RamState}
    (hagree : ∀ r, r < 230 ∨ 260 ≤ r → s.env r = env₀ r)
    {v : Fin (trieEdgeCount D + 1)} (hv : s.env regAhoV = v.val)
    (hv_w : trieEdgeCount D + 1 < 2 ^ w)
    (him_w : s.env regAhoImax < 2 ^ w) :
    ∃ s' t, ExecStmt w enc S_work text s (ahoReportStmt O) s' t ∧
      s'.scratch = s.scratch ∧
      s'.output = s.output ++ (reportChain D v).map (fun u => (s.env regAhoImax, u.val)) ∧
      (∀ r, r ≠ regAhoR → r ≠ regAhoFlag → s'.env r = s.env r) ∧
      t ≤ reportSteps D v * ahoReportIterBound O + ahoReportBaseBound := by
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set i_max := s.env regAhoImax
  have hassign0 : ExecStmt w enc S_work text s (.assign regAhoR (.var regAhoV))
      { s with env := Function.update s.env regAhoR v.val } 2 :=
    .assign s regAhoR (.var regAhoV) v.val 1 (eval_var_of_eq hv (by omega))
  let s1 : RamState := { s with env := Function.update s.env regAhoR v.val }
  let Inv : RamState → Prop := fun st =>
    st.scratch = s.scratch ∧
    (∀ r, r ≠ regAhoR → r ≠ regAhoFlag → st.env r = s.env r) ∧
    ∃ u : Fin (trieEdgeCount D + 1), st.env regAhoR = u.val ∧
      st.output ++ (reportChain D u).map (fun x => (i_max, x.val)) =
        s.output ++ (reportChain D v).map (fun x => (i_max, x.val))
  let μ : RamState → ℕ := fun st =>
    if h : st.env regAhoR < trieEdgeCount D + 1 then
      reportSteps D ⟨st.env regAhoR, h⟩
    else 0
  have hInv1 : Inv s1 := by
    refine ⟨rfl, fun r hr _ => Function.update_of_ne hr _ _, v, by simp [s1], rfl⟩
  have hloop := ExecStmt.while_of_measure (w := w) (enc := enc) (S_work := S_work) (text := text)
    (c := .lt (.const 0) (.var regAhoR))
    (body := .seq (.assign regAhoFlag (callAho1 O.eFlag (.var regAhoR)))
      (.seq (.ite (.var regAhoFlag) (.emit (.var regAhoImax) (.var regAhoR)) .skip)
        (.assign regAhoR (callAho1 O.eReport (.var regAhoR)))))
    Inv μ (ahoReportIterBound O) (by
      intro st hst
      rcases hst with ⟨hscr, henv, u, hu_eq, hout⟩
      have hu_w : u.val < 2 ^ w := by omega
      have hguard : evalExpr w enc S_work st.scratch text st.env
          (.lt (.const 0) (.var regAhoR)) = some (if 0 < u.val then 1 else 0, 3) :=
        evalExpr_lt hw1 (evalExpr_const h0_w) (eval_var_of_eq hu_eq hu_w)
      refine ⟨if 0 < u.val then 1 else 0, 3, hguard, fun hne => ?_⟩
      have hu_pos : 0 < u.val := by
        by_contra h0; simp [h0] at hne
      have hst_agree : ∀ r, r < 230 ∨ 260 ≤ r → st.env r = env₀ r := fun r hr => by
        rw [henv r (by simp [regAhoR]; omega) (by simp [regAhoFlag]; omega)]; exact hagree r hr
      -- Step 1: evaluate `eFlag(u)`
      obtain ⟨tf, htf⟩ := (hSpec st.scratch (Function.update st.env regAhoArg1 u.val)
        (update_agree_outer hst_agree (by simp [regAhoArg1]))).2.2.2.2.1 u (by simp)
      have htf_le : tf ≤ O.eFlag.stepBound := evalExpr_steps_le htf
      have hcallF : evalExpr w enc S_work st.scratch text st.env
          (callAho1 O.eFlag (.var regAhoR)) =
          some (if flagBit D u then 1 else 0, 1 + tf + 1) :=
        evalExpr_letIn (eval_var_of_eq hu_eq hu_w) htf
      let st1 : RamState :=
        { st with env := Function.update st.env regAhoFlag (if flagBit D u then 1 else 0) }
      have hstep1 : ExecStmt w enc S_work text st
          (.assign regAhoFlag (callAho1 O.eFlag (.var regAhoR))) st1 (1 + tf + 1 + 1) :=
        .assign st regAhoFlag _ _ _ hcallF
      -- Step 2: conditional emit
      have hflag_w : (if flagBit D u then 1 else 0) < 2 ^ w := by split_ifs <;> omega
      have hevFlag : evalExpr w enc S_work st1.scratch text st1.env (.var regAhoFlag) =
          some (if flagBit D u then 1 else 0, 1) :=
        eval_var_of_eq (by simp [st1]) hflag_w
      have him_eq1 : st1.env regAhoImax = i_max := by
        simp only [st1, Function.update_of_ne (by decide : regAhoImax ≠ regAhoFlag)]
        exact henv regAhoImax (by decide) (by decide)
      have hu_eq1 : st1.env regAhoR = u.val := by
        simp only [st1, Function.update_of_ne (by decide : regAhoR ≠ regAhoFlag)]
        exact hu_eq
      let st2 : RamState :=
        { st1 with output := st1.output ++
            (if flagBit D u then [(i_max, u.val)] else []) }
      have hstep2 : ∃ t2 ≤ 5, ExecStmt w enc S_work text st1
          (.ite (.var regAhoFlag) (.emit (.var regAhoImax) (.var regAhoR)) .skip) st2 t2 := by
        cases hfb : flagBit D u
        · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hevFlag ⊢
          have hst2_eq : st2 = st1 := by simp [st2, hfb]
          rw [hst2_eq]
          exact ⟨1 + 1 + 1, by decide, .iteFalse hevFlag (.skip st1)⟩
        · simp only [hfb, ↓reduceIte] at hevFlag ⊢
          have hemit : ExecStmt w enc S_work text st1
              (.emit (.var regAhoImax) (.var regAhoR)) st2 (1 + 1 + 1) := by
            have h := ExecStmt.emit (w := w) (enc := enc) (S_work := S_work) (text := text)
              st1 (.var regAhoImax) (.var regAhoR) i_max u.val 1 1
              (eval_var_of_eq him_eq1 him_w) (eval_var_of_eq hu_eq1 hu_w)
            simpa only [st2, hfb, ↓reduceIte] using h
          exact ⟨1 + (1 + 1 + 1) + 1, by decide, .iteTrue hevFlag (by decide) hemit⟩
      obtain ⟨t2, ht2_le, hstep2⟩ := hstep2
      -- Step 3: evaluate `eReport(u)` and assign `regAhoR`
      have hst2_agree : ∀ r, r < 230 ∨ 260 ≤ r → st2.env r = env₀ r := fun r hr => by
        change Function.update st.env regAhoFlag _ r = env₀ r
        rw [Function.update_of_ne (by unfold regAhoFlag; omega)]
        exact hst_agree r hr
      set par := (reportTree D).parent u
      obtain ⟨tr, htr⟩ := (hSpec st2.scratch (Function.update st2.env regAhoArg1 u.val)
        (update_agree_outer hst2_agree (by simp [regAhoArg1]))).2.2.2.2.2 u (by simp)
      have htr_le : tr ≤ O.eReport.stepBound := evalExpr_steps_le htr
      have hcallR : evalExpr w enc S_work st2.scratch text st2.env
          (callAho1 O.eReport (.var regAhoR)) = some (par.val, 1 + tr + 1) :=
        evalExpr_letIn (eval_var_of_eq hu_eq1 hu_w) htr
      let st3 : RamState := { st2 with env := Function.update st2.env regAhoR par.val }
      have hstep3 : ExecStmt w enc S_work text st2
          (.assign regAhoR (callAho1 O.eReport (.var regAhoR))) st3 (1 + tr + 1 + 1) :=
        .assign st2 regAhoR _ _ _ hcallR
      have hInv3 : Inv st3 := by
        refine ⟨hscr, fun r hrR hrF => ?_, par, by simp [st3], ?_⟩
        · change Function.update (Function.update st.env regAhoFlag _) regAhoR par.val r = s.env r
          rw [Function.update_of_ne hrR, Function.update_of_ne hrF]
          exact henv r hrR hrF
        · have hrc := reportChain_pos D hu_pos
          have hout3 : st3.output = st.output ++
              ((if flagBit D u then [u] else []).map fun x => (i_max, x.val)) := by
            change st.output ++ (if flagBit D u then [(i_max, u.val)] else []) = _
            cases flagBit D u <;> simp
          rw [hout3, List.append_assoc, ← List.map_append, ← hrc]
          exact hout
      have hμ_lt : μ st3 < μ st := by
        have h1 : μ st = reportSteps D u := by
          dsimp only [μ]; simp only [hu_eq, u.isLt, ↓reduceDIte]
        have h2 : μ st3 = reportSteps D par := by
          have heq : st3.env regAhoR = par.val := by simp [st3]
          dsimp only [μ]; simp only [heq, par.isLt, ↓reduceDIte]
        rw [h1, h2, reportSteps_pos D hu_pos]; dsimp only [par]; omega
      refine ⟨st3, (1 + tf + 1 + 1) + (t2 + (1 + tr + 1 + 1)),
        .seq hstep1 (.seq hstep2 hstep3), hInv3, hμ_lt, ?_⟩
      unfold ahoReportIterBound; omega) s1 hInv1
  obtain ⟨s', tl, htl, hInv', htl_le, tc, htc⟩ := hloop
  rcases hInv' with ⟨hscr', henv', u', hu'_eq, hout'⟩
  have hu'_zero : u' = 0 := by
    have hguard' : evalExpr w enc S_work s'.scratch text s'.env
        (.lt (.const 0) (.var regAhoR)) = some (if 0 < u'.val then 1 else 0, 3) :=
      evalExpr_lt hw1 (evalExpr_const h0_w) (eval_var_of_eq hu'_eq (by omega))
    have heq := Option.some.inj (hguard'.symm.trans htc)
    have hval0 : (if 0 < u'.val then 1 else 0) = 0 := congrArg Prod.fst heq
    apply Fin.ext
    by_contra hne
    have hpos : 0 < u'.val := Nat.pos_of_ne_zero hne
    simp [hpos] at hval0
  subst hu'_zero
  rw [reportChain_zero, List.map_nil, List.append_nil] at hout'
  have hμ1 : μ s1 = reportSteps D v := by
    have heq : s1.env regAhoR = v.val := by simp [s1]
    dsimp only [μ]; simp only [heq, v.isLt, ↓reduceDIte]
  rw [hμ1] at htl_le
  refine ⟨s', 2 + tl, .seq hassign0 htl, hscr', hout', henv', ?_⟩
  unfold ahoReportBaseBound; omega

/-- Exact execution of `ahoCkptWriteStmt`: preserves the circular checkpoint invariant when
`i_max` increments from `i_max_old` to `i_max_old + 1` with `v = v_{i_max}`. -/
theorem exec_ahoCkptWriteStmt {w S_work : ℕ} {enc : List Bool} {text : List ℕ}
    {σ : ℕ} {D : List (List (Fin σ))} {T : List (Fin σ)}
    (hw1 : 1 ≤ w)
    {s : RamState}
    {i_max_old : ℕ} (hi_lt : i_max_old < T.length)
    (hS : S_work = ahoScratchWords (trieEdgeCount D))
    (hB : s.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hWin : s.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hCkpt : s.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    (hIm : s.env regAhoImax = i_max_old + 1)
    (hV : s.env regAhoV =
      (num D (longestNodeSuffix D (T.take (i_max_old + 1)))
        (isNode_longestNodeSuffix D _)).val)
    (hCkptInv : ∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max_old →
      i_max_old / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
      s.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
        (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
          (isNode_longestNodeSuffix D _)).val)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w) :
    ∃ s' t, ExecStmt w enc S_work text s ahoCkptWriteStmt s' t ∧
      s'.env = s.env ∧ s'.output = s.output ∧
      (∀ a, a < ahoWinCap (trieEdgeCount D) → s'.scratch a = s.scratch a) ∧
      (∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max_old + 1 →
        (i_max_old + 1) / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
        s'.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
          (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
            (isNode_longestNodeSuffix D _)).val) ∧
      t ≤ ahoCkptWriteBound := by
  set m := trieEdgeCount D
  set B := ahoBlockB m
  set winCap := ahoWinCap m
  set ckptCap := ahoCkptCap m
  have hB_pos : 1 ≤ B := ahoBlockB_pos m
  have hB_le : B ≤ m + 1 := ahoBlockB_le_succ m
  have hB_w : B < 2 ^ w := by omega
  have hWin_w : winCap < 2 ^ w := by unfold winCap ahoWinCap; omega
  have hCkpt_w : ckptCap < 2 ^ w := by unfold ckptCap ahoCkptCap; omega
  have hIm_w : i_max_old + 1 < 2 ^ w := by omega
  have hV_w : s.env regAhoV < 2 ^ w := by
    rw [hV]; have := (num D (longestNodeSuffix D (T.take (i_max_old + 1)))
      (isNode_longestNodeSuffix D _)).isLt; omega
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have hevCond : evalExpr w enc S_work s.scratch text s.env
      (.eq (eMod (.var regAhoImax) (.var regAhoB)) (.const 0)) =
      some (if (i_max_old + 1) % B = 0 then 1 else 0, 5) :=
    evalExpr_eq hw1 (evalExpr_eMod (eval_var_of_eq hIm hIm_w) (eval_var_of_eq hB hB_w))
      (evalExpr_const h0_w)
  by_cases hmod : (i_max_old + 1) % B = 0
  · simp only [hmod, ↓reduceIte] at hevCond
    set q_new := (i_max_old + 1) / B
    have hq_mul : q_new * B = i_max_old + 1 := by
      have hdm := Nat.div_add_mod (i_max_old + 1) B
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm
    have hq_pos : 1 ≤ q_new := by
      by_contra h0
      have hzero : q_new = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hzero, Nat.zero_mul] at hq_mul; omega
    have hdiv_old : i_max_old / B = q_new - 1 := by
      have h1 : i_max_old = B * (q_new - 1) + (B - 1) := by
        have h2 : B * (q_new - 1) + B = B * q_new := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : B ≤ B * q_new := Nat.le_mul_of_pos_right B hq_pos
          omega
        rw [Nat.mul_comm] at hq_mul; omega
      rw [h1, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by omega : B - 1 < B), Nat.add_zero]
    have hmod_lt : q_new % ckptCap < ckptCap := Nat.mod_lt _ (by unfold ckptCap ahoCkptCap; omega)
    have haddr_lt : winCap + q_new % ckptCap < S_work := by
      rw [hS]; unfold ahoScratchWords; omega
    have haddr_w : winCap + q_new % ckptCap < 2 ^ w := by
      have : S_work = 3 * B + 5 := by rw [hS]; exact ahoScratchWords_eq m
      omega
    have hevAddr : evalExpr w enc S_work s.scratch text s.env
        (eAdd (.var regAhoWinCap) (eMod (eDiv (.var regAhoImax) (.var regAhoB))
          (.var regAhoCkptCap))) = some (winCap + q_new % ckptCap, 7) :=
      evalExpr_eAdd (eval_var_of_eq hWin hWin_w)
        (evalExpr_eMod (evalExpr_eDiv (eval_var_of_eq hIm hIm_w) (eval_var_of_eq hB hB_w))
          (eval_var_of_eq hCkpt hCkpt_w)) haddr_w
    have hevVal := eval_var_of_eq (w := w) (enc := enc) (S_work := S_work) (scratch := s.scratch)
      (text := text) (r := regAhoV) (val := s.env regAhoV) rfl hV_w
    let s' : RamState :=
      { s with scratch := Function.update s.scratch (winCap + q_new % ckptCap) (s.env regAhoV) }
    have hwr : ExecStmt w enc S_work text s ahoCkptWriteStmt s' (5 + (7 + 1 + 1) + 1) :=
      .iteTrue hevCond (by decide) (.writeScratch s _ _ _ _ _ _ hevAddr hevVal haddr_lt)
    refine ⟨s', 5 + (7 + 1 + 1) + 1, hwr, rfl, rfl,
      fun a ha => Function.update_of_ne (by omega) _ _, fun q hq_le hq_win => ?_,
      by unfold ahoCkptWriteBound; decide⟩
    by_cases hqq : q = q_new
    · subst hqq
      simp only [s', Function.update_self, hV, hq_mul]
    · have hq_lt : q < q_new := by
        by_contra hge
        have : q_new + 1 ≤ q := by omega
        have hmul := Nat.mul_le_mul_right B this
        rw [Nat.add_mul, Nat.one_mul, hq_mul] at hmul; omega
      have hmod_ne : q % ckptCap ≠ q_new % ckptCap :=
        mod_ne_of_sub_lt hq_lt (by omega)
      have hne_addr : winCap + q % ckptCap ≠ winCap + q_new % ckptCap := by omega
      change Function.update s.scratch (winCap + q_new % ckptCap) (s.env regAhoV)
        (winCap + q % ckptCap) = _
      rw [Function.update_of_ne hne_addr]
      have hqB_old : q * B ≤ i_max_old := by
        have hmul := Nat.mul_le_mul_right B (show q ≤ q_new - 1 by omega)
        have h2 : (q_new - 1) * B + B = q_new * B := by
          rw [Nat.mul_comm (q_new - 1), Nat.mul_comm q_new, Nat.mul_sub_left_distrib, Nat.mul_one]
          have : B ≤ B * q_new := Nat.le_mul_of_pos_right B hq_pos
          omega
        omega
      exact hCkptInv q hqB_old (by rw [hdiv_old]; omega)
  · simp only [hmod, ↓reduceIte] at hevCond
    have hdiv_eq : (i_max_old + 1) / B = i_max_old / B := by
      have hdm := Nat.div_add_mod (i_max_old + 1) B
      have hmod_pos : 1 ≤ (i_max_old + 1) % B := Nat.pos_of_ne_zero hmod
      have hmod_lt : (i_max_old + 1) % B < B := Nat.mod_lt _ hB_pos
      have h1 : i_max_old = B * ((i_max_old + 1) / B) + ((i_max_old + 1) % B - 1) := by omega
      conv_rhs =>
        rw [h1, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by omega : (i_max_old + 1) % B - 1 < B),
          Nat.add_zero]
    refine ⟨s, 5 + 1 + 1, .iteFalse hevCond (.skip s), rfl, rfl, fun _ _ => rfl,
      fun q hq_le hq_win => ?_, by unfold ahoCkptWriteBound; decide⟩
    have hq_old : q * B ≤ i_max_old := by
      by_contra hgt
      have heq : q * B = i_max_old + 1 := by omega
      have : (i_max_old + 1) % B = 0 := by rw [← heq, Nat.mul_mod_left]
      exact hmod this
    exact hCkptInv q hq_old (by rw [← hdiv_eq]; exact hq_win)

/-- Exact execution of `ahoRestoreStmt O`: when `i = winEnd < i_max`, restores the cached window
`[i, j)` for `j = min i_max ((i / B + 1) * B)` (`1 ≤ j - i ≤ B`) from checkpoint `v_j`,
preserving all checkpoint slots and spending
`≤ (j - i) * ahoRestoreIterBound O + ahoRestoreBaseBound` steps. -/
theorem exec_ahoRestoreStmt {O : KDenseOracle} {w : ℕ} {enc : List Bool} {S_work : ℕ}
    {text : List ℕ} {env₀ : ℕ → ℕ} {σ : ℕ} {D : List (List (Fin σ))} {T : List (Fin σ)}
    {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc S_work text env₀ D W)
    (hw1 : 1 ≤ w)
    {s : RamState}
    (hagree : ∀ r, r < 230 ∨ 260 ≤ r → s.env r = env₀ r)
    (hS : S_work = ahoScratchWords (trieEdgeCount D))
    (hM1 : s.env regAhoM1 = trieEdgeCount D + 1)
    (hB : s.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hWin : s.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hCkpt : s.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    {i i_max : ℕ} (hi_eq : s.env regAhoI = i) (him_eq : s.env regAhoImax = i_max)
    (hi_lt_im : i < i_max) (him_le_T : i_max ≤ T.length)
    (hvmax : s.env regAhoVmax =
      (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val)
    (him_sub_le : i_max - i ≤ trieEdgeCount D)
    (hj_depth : ∀ j ≤ i_max, j - (longestNodeSuffix D (T.take j)).length ≤ i)
    (hCkptInv : ∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max →
      i_max / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
      s.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
        (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
          (isNode_longestNodeSuffix D _)).val)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (hw_σm : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w) :
    let j := min i_max ((i / ahoBlockB (trieEdgeCount D) + 1) * ahoBlockB (trieEdgeCount D))
    ∃ s' t, ExecStmt w enc S_work text s (ahoRestoreStmt O) s' t ∧
      i < j ∧ j ≤ i_max ∧ j - i ≤ ahoBlockB (trieEdgeCount D) ∧
      s'.output = s.output ∧
      s'.env regAhoWinEnd = j ∧
      (∀ r, r ≠ regAhoWinEnd → r ≠ regAhoJ → r ≠ regAhoCur → r ≠ regAhoPos →
        r ≠ regAhoPE → s'.env r = s.env r) ∧
      (∀ a, ahoWinCap (trieEdgeCount D) ≤ a → s'.scratch a = s.scratch a) ∧
      (∀ pos, i ≤ pos → (hpos : pos < j) →
        s'.scratch (pos % ahoWinCap (trieEdgeCount D)) =
          (T[pos]'(lt_of_lt_of_le hpos (le_trans (min_le_left _ _) him_le_T))).val) ∧
      t ≤ (j - i) * ahoRestoreIterBound O + ahoRestoreBaseBound := by
  intro j
  set m := trieEdgeCount D
  set m1 := m + 1
  set B := ahoBlockB m
  set winCap := ahoWinCap m
  set ckptCap := ahoCkptCap m
  have hj_def : j = min i_max ((i / B + 1) * B) := rfl
  have hB_pos : 1 ≤ B := ahoBlockB_pos m
  have hB_le : B ≤ m + 1 := ahoBlockB_le_succ m
  have hdm_i := Nat.div_add_mod i B
  have hmod_i : i % B < B := Nat.mod_lt i hB_pos
  have hnext_gt : i < (i / B + 1) * B := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i / B)]; omega
  have hnext_le : (i / B + 1) * B ≤ i + B := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (i / B)]; omega
  have hj_gt : i < j := lt_min hi_lt_im hnext_gt
  have hj_le_im : j ≤ i_max := min_le_left _ _
  have hj_sub_le : j - i ≤ B := by
    have : j ≤ (i / B + 1) * B := min_le_right _ _
    omega
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hB_w : B < 2 ^ w := by omega
  have hM1_w : m1 < 2 ^ w := by omega
  have hWin_w : winCap < 2 ^ w := by unfold winCap ahoWinCap; omega
  have hCkpt_w : ckptCap < 2 ^ w := by unfold ckptCap ahoCkptCap; omega
  have hi_w : i < 2 ^ w := by omega
  have him_w : i_max < 2 ^ w := by omega
  have hnext_w : (i / B + 1) * B < 2 ^ w := by omega
  -- Step 1: assign `regAhoJ := j`
  have hevMin : ∃ t, evalExpr w enc S_work s.scratch text s.env
      (eMin regAhoMinA regAhoMinB (.var regAhoImax)
        (eMul (eAdd (eDiv (.var regAhoI) (.var regAhoB)) (.const 1)) (.var regAhoB))) =
      some (j, t) := by
    have hi1 : Function.update s.env regAhoMinA i_max regAhoI = i := by
      rw [Function.update_of_ne (by decide)]; exact hi_eq
    have hB1 : Function.update s.env regAhoMinA i_max regAhoB = B := by
      rw [Function.update_of_ne (by decide)]; exact hB
    have hmul : ∃ t_mul,
        evalExpr w enc S_work s.scratch text (Function.update s.env regAhoMinA i_max)
        (eMul (eAdd (eDiv (.var regAhoI) (.var regAhoB)) (.const 1)) (.var regAhoB)) =
        some ((i / B + 1) * B, t_mul) :=
      ⟨_, evalExpr_eMul
        (evalExpr_eAdd (evalExpr_eDiv (eval_var_of_eq hi1 hi_w) (eval_var_of_eq hB1 hB_w))
          (evalExpr_const h1_w) (by have := Nat.div_le_self i B; omega))
        (eval_var_of_eq hB1 hB_w) hnext_w⟩
    obtain ⟨_, hmul'⟩ := hmul
    exact evalExpr_eMin hw1 (by decide) (eval_var_of_eq him_eq him_w) hmul'
  obtain ⟨t1, ht1⟩ := hevMin
  have ht1_le : t1 ≤ (eMin regAhoMinA regAhoMinB (.var regAhoImax)
      (eMul (eAdd (eDiv (.var regAhoI) (.var regAhoB)) (.const 1)) (.var regAhoB))).stepBound :=
    evalExpr_steps_le ht1
  let s1 : RamState := { s with env := Function.update s.env regAhoJ j }
  have hstep1 : ExecStmt w enc S_work text s
      (.assign regAhoJ
        (eMin regAhoMinA regAhoMinB (.var regAhoImax)
          (eMul (eAdd (eDiv (.var regAhoI) (.var regAhoB)) (.const 1)) (.var regAhoB))))
      s1 (t1 + 1) := .assign s regAhoJ _ j t1 ht1
  -- Step 2: load `regAhoCur := v_j`
  set vj := num D (longestNodeSuffix D (T.take j)) (isNode_longestNodeSuffix D _)
  have hvj_w : vj.val < 2 ^ w := by have := vj.isLt; omega
  have hj_w : j < 2 ^ w := by omega
  have hs1_im : s1.env regAhoImax = i_max := by
    simp only [s1, Function.update_of_ne (by decide : regAhoImax ≠ regAhoJ)]; exact him_eq
  have hevEqJ : evalExpr w enc S_work s1.scratch text s1.env
      (.eq (.var regAhoJ) (.var regAhoImax)) = some (if j = i_max then 1 else 0, 3) :=
    evalExpr_eq hw1 (eval_var_of_eq (by simp [s1]) hj_w) (eval_var_of_eq hs1_im him_w)
  let s2 : RamState := { s1 with env := Function.update s1.env regAhoCur vj.val }
  have hstep2 : ∃ t2 ≤ 15, ExecStmt w enc S_work text s1
      (.ite (.eq (.var regAhoJ) (.var regAhoImax))
        (.assign regAhoCur (.var regAhoVmax))
        (.assign regAhoCur
          (.readScratch (eAdd (.var regAhoWinCap)
            (eMod (eDiv (.var regAhoJ) (.var regAhoB)) (.var regAhoCkptCap))))))
      s2 t2 := by
    by_cases hjeq : j = i_max
    · simp only [hjeq, ↓reduceIte] at hevEqJ
      have hvmax1 : s1.env regAhoVmax = vj.val := by
        simp only [s1, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoJ), hvmax, vj, hjeq]
      have hass : ExecStmt w enc S_work text s1 (.assign regAhoCur (.var regAhoVmax)) s2 2 :=
        .assign s1 regAhoCur (.var regAhoVmax) vj.val 1 (eval_var_of_eq hvmax1 hvj_w)
      exact ⟨3 + 2 + 1, by decide, .iteTrue hevEqJ (by decide) hass⟩
    · simp only [hjeq, ↓reduceIte] at hevEqJ
      have hj_eq_mul : j = (i / B + 1) * B := by
        dsimp only [j] at hjeq ⊢
        rcases min_cases i_max ((i / B + 1) * B) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hjeq
        · exact h
      set q := j / B
      have hq_mul : q * B = j := by
        dsimp only [q]; rw [hj_eq_mul, Nat.mul_div_cancel _ hB_pos]
      have hq_win : i_max / B < q + ckptCap := by
        have hmul_bd : m ≤ B * (B + 2) := ahoBlockB_mul_bound m
        have hqmax_mul : (i_max / B) * B ≤ i_max := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le i_max B
        have hdiff : (i_max / B) * B - q * B ≤ B * (B + 2) := by omega
        have hsub : (i_max / B - q) * B ≤ (B + 2) * B := by
          rw [Nat.sub_mul, Nat.mul_comm (B + 2)]; exact hdiff
        have hle : i_max / B - q ≤ B + 2 := Nat.le_of_mul_le_mul_right hsub hB_pos
        unfold ckptCap ahoCkptCap; omega
      have hscr_vj : s1.scratch (winCap + q % ckptCap) = vj.val := by
        change s.scratch (winCap + q % ckptCap) = _
        have h := hCkptInv q (hq_mul.symm ▸ hj_le_im) hq_win
        simpa only [hq_mul] using h
      have haddr_lt : winCap + q % ckptCap < S_work := by
        rw [hS]; unfold ahoScratchWords
        have := Nat.mod_lt q (by unfold ckptCap ahoCkptCap; omega : 0 < ckptCap); omega
      have haddr_w : winCap + q % ckptCap < 2 ^ w := by
        have : S_work = 3 * B + 5 := by rw [hS]; exact ahoScratchWords_eq m
        omega
      have hs1_win : s1.env regAhoWinCap = winCap := by
        simp only [s1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoJ)]; exact hWin
      have hs1_B : s1.env regAhoB = B := by
        simp only [s1, Function.update_of_ne (by decide : regAhoB ≠ regAhoJ)]; exact hB
      have hs1_ck : s1.env regAhoCkptCap = ckptCap := by
        simp only [s1, Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoJ)]; exact hCkpt
      have hevAddr : evalExpr w enc S_work s1.scratch text s1.env
          (eAdd (.var regAhoWinCap) (eMod (eDiv (.var regAhoJ) (.var regAhoB))
            (.var regAhoCkptCap))) = some (winCap + q % ckptCap, 7) :=
        evalExpr_eAdd (eval_var_of_eq hs1_win hWin_w)
          (evalExpr_eMod (evalExpr_eDiv (eval_var_of_eq (by simp [s1]) hj_w)
            (eval_var_of_eq hs1_B hB_w)) (eval_var_of_eq hs1_ck hCkpt_w)) haddr_w
      have hevRd : evalExpr w enc S_work s1.scratch text s1.env
          (.readScratch (eAdd (.var regAhoWinCap) (eMod (eDiv (.var regAhoJ) (.var regAhoB))
            (.var regAhoCkptCap)))) = some (vj.val, 8) := by
        have h := evalExpr_readScratch hevAddr haddr_lt (hscr_vj ▸ hvj_w)
        rwa [hscr_vj] at h
      have hass : ExecStmt w enc S_work text s1 (.assign regAhoCur _) s2 9 :=
        .assign s1 regAhoCur _ vj.val 8 hevRd
      exact ⟨3 + 9 + 1, by decide, .iteFalse hevEqJ hass⟩
  obtain ⟨t2, ht2_le, hstep2⟩ := hstep2
  -- Step 3: `pos := j`
  have hs2_j : s2.env regAhoJ = j := by
    simp only [s2, s1, Function.update_of_ne (by decide : regAhoJ ≠ regAhoCur),
      Function.update_self]
  let s3 : RamState := { s2 with env := Function.update s2.env regAhoPos j }
  have hstep3 : ExecStmt w enc S_work text s2 (.assign regAhoPos (.var regAhoJ)) s3 2 :=
    .assign s2 regAhoPos (.var regAhoJ) j 1 (eval_var_of_eq hs2_j hj_w)
  -- Step 4: `while (i < pos)` restore loop
  have hj_len_ge : j - i ≤ (istr D vj).length := by
    rw [istr_num]
    have h := hj_depth j hj_le_im
    omega
  let Inv : RamState → Prop := fun st =>
    st.output = s.output ∧
    (∀ r, r ≠ regAhoJ → r ≠ regAhoCur → r ≠ regAhoPos → r ≠ regAhoPE → st.env r = s.env r) ∧
    st.env regAhoJ = j ∧
    (∀ a, winCap ≤ a → st.scratch a = s.scratch a) ∧
    ∃ (pos : ℕ) (cur : Fin m1),
      st.env regAhoPos = pos ∧ st.env regAhoCur = cur.val ∧
      i ≤ pos ∧ pos ≤ j ∧
      istr D cur <:+ T.take pos ∧
      (istr D cur).length + (j - pos) = (istr D vj).length ∧
      (∀ p, pos ≤ p → (hp : p < j) →
        st.scratch (p % winCap) = (T[p]'(lt_of_lt_of_le hp (hj_le_im.trans him_le_T))).val)
  let μ : RamState → ℕ := fun st => st.env regAhoPos - i
  have hInv3 : Inv s3 := by
    refine ⟨rfl, fun r hrJ hrC hrP _ => ?_, ?_, fun _ _ => rfl,
      j, vj, by simp [s3], ?_, hj_gt.le, le_rfl, ?_, by simp, fun p hp1 hp2 => by omega⟩
    · simp only [s3, s2, s1, Function.update_of_ne hrP, Function.update_of_ne hrC,
        Function.update_of_ne hrJ]
    · simp only [s3, Function.update_of_ne (by decide : regAhoJ ≠ regAhoPos)]; exact hs2_j
    · simp only [s3, s2, Function.update_of_ne (by decide : regAhoCur ≠ regAhoPos),
        Function.update_self]
    · rw [istr_num]; exact longestNodeSuffix_suffix D _
  have hloop := ExecStmt.while_of_measure (w := w) (enc := enc) (S_work := S_work) (text := text)
    (c := .lt (.var regAhoI) (.var regAhoPos))
    (body :=
      .seq (.assign regAhoPos (eSub (.var regAhoPos) (.const 1)))
      (.seq (.assign regAhoPE (callAho1 O.eParEdge (.var regAhoCur)))
      (.seq (.writeScratch (eMod (.var regAhoPos) (.var regAhoWinCap))
              (eDiv (.var regAhoPE) (.var regAhoM1)))
        (.assign regAhoCur (eMod (.var regAhoPE) (.var regAhoM1))))))
    Inv μ (ahoRestoreIterBound O) (by
      intro st hst
      rcases hst with ⟨hout, henv, hJ, hscr_hi, pos, cur, hpos_eq, hcur_eq, hi_pos, hpos_j,
        hcur_suf, hcur_len, hwin_ok⟩
      have hi_st : st.env regAhoI = i :=
        (henv regAhoI (by decide) (by decide) (by decide) (by decide)).trans hi_eq
      have hpos_w : pos < 2 ^ w := by omega
      have hguard : evalExpr w enc S_work st.scratch text st.env
          (.lt (.var regAhoI) (.var regAhoPos)) = some (if i < pos then 1 else 0, 3) :=
        evalExpr_lt hw1 (eval_var_of_eq hi_st hi_w) (eval_var_of_eq hpos_eq hpos_w)
      refine ⟨if i < pos then 1 else 0, 3, hguard, fun hne => ?_⟩
      have hi_lt_pos : i < pos := by by_contra h0; simp [h0] at hne
      have hcur_len_pos : 0 < (istr D cur).length := by omega
      have hcur_pos : 0 < cur.val := by
        by_contra h0
        have hc0 : cur = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hc0, istr_zero, List.length_nil] at hcur_len_pos
        exact lt_irrefl 0 hcur_len_pos
      -- Step a: `pos := pos - 1`
      have hevSub : evalExpr w enc S_work st.scratch text st.env
          (eSub (.var regAhoPos) (.const 1)) = some (pos - 1, 3) :=
        evalExpr_eSub (eval_var_of_eq hpos_eq hpos_w) (evalExpr_const h1_w)
      let st1 : RamState := { st with env := Function.update st.env regAhoPos (pos - 1) }
      have hst_a : ExecStmt w enc S_work text st
          (.assign regAhoPos (eSub (.var regAhoPos) (.const 1))) st1 4 :=
        .assign st regAhoPos _ (pos - 1) 3 hevSub
      -- Step b: `pe := eParEdge(cur)`
      have hst1_agree : ∀ r, r < 230 ∨ 260 ≤ r → st1.env r = env₀ r := fun r hr => by
        change Function.update st.env regAhoPos _ r = env₀ r
        rw [Function.update_of_ne (by unfold regAhoPos; omega),
          henv r (by unfold regAhoJ; omega) (by unfold regAhoCur; omega)
            (by unfold regAhoPos; omega) (by unfold regAhoPE; omega)]
        exact hagree r hr
      set pe := selPos (bitArrayB D) cur.val
      obtain ⟨hpe_lt, hp_lt, hc_lt, hcur_split⟩ := selPos_bitArrayB_parent_edge D hcur_pos
      have hpe_w : pe < 2 ^ w := by
        have hpe_lt' : pe < σ * m1 := hpe_lt
        omega
      have hcur_w : cur.val < 2 ^ w := by have := cur.isLt; omega
      have hst1_cur : st1.env regAhoCur = cur.val := by
        simp only [st1, Function.update_of_ne (by decide : regAhoCur ≠ regAhoPos)]; exact hcur_eq
      obtain ⟨tpe, htpe⟩ := (hSpec st1.scratch (Function.update st1.env regAhoArg1 cur.val)
        (update_agree_outer hst1_agree (by simp [regAhoArg1]))).2.1 cur hcur_pos (by simp)
      have htpe_le : tpe ≤ O.eParEdge.stepBound := evalExpr_steps_le htpe
      have hcallPE : evalExpr w enc S_work st1.scratch text st1.env
          (callAho1 O.eParEdge (.var regAhoCur)) = some (pe, 1 + tpe + 1) :=
        evalExpr_letIn (eval_var_of_eq hst1_cur hcur_w) htpe
      let st2 : RamState := { st1 with env := Function.update st1.env regAhoPE pe }
      have hst_b : ExecStmt w enc S_work text st1
          (.assign regAhoPE (callAho1 O.eParEdge (.var regAhoCur))) st2 (1 + tpe + 1 + 1) :=
        .assign st1 regAhoPE _ pe _ hcallPE
      -- Step c: write `scratch ((pos - 1) % winCap) := pe / m1`
      have hst2_pos : st2.env regAhoPos = pos - 1 := by
        simp only [st2, st1, Function.update_of_ne (by decide : regAhoPos ≠ regAhoPE),
          Function.update_self]
      have hst2_win : st2.env regAhoWinCap = winCap := by
        simp only [st2, st1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoPE),
          Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoPos)]
        exact (henv regAhoWinCap (by decide) (by decide) (by decide) (by decide)).trans hWin
      have hst2_m1 : st2.env regAhoM1 = m1 := by
        simp only [st2, st1, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoPE),
          Function.update_of_ne (by decide : regAhoM1 ≠ regAhoPos)]
        exact (henv regAhoM1 (by decide) (by decide) (by decide) (by decide)).trans hM1
      have hmod_lt_win : (pos - 1) % winCap < winCap :=
        Nat.mod_lt _ (by unfold winCap ahoWinCap; omega)
      have hmod_lt_S : (pos - 1) % winCap < S_work := by
        rw [hS]; unfold ahoScratchWords; omega
      have hevAddr : evalExpr w enc S_work st2.scratch text st2.env
          (eMod (.var regAhoPos) (.var regAhoWinCap)) = some ((pos - 1) % winCap, 3) :=
        evalExpr_eMod (eval_var_of_eq hst2_pos (by omega)) (eval_var_of_eq hst2_win hWin_w)
      have hevChar : evalExpr w enc S_work st2.scratch text st2.env
          (eDiv (.var regAhoPE) (.var regAhoM1)) = some (pe / m1, 3) :=
        evalExpr_eDiv (eval_var_of_eq (by simp [st2]) hpe_w) (eval_var_of_eq hst2_m1 hM1_w)
      let st3 : RamState :=
        { st2 with scratch := Function.update st2.scratch ((pos - 1) % winCap) (pe / m1) }
      have hst_c : ExecStmt w enc S_work text st2
          (.writeScratch (eMod (.var regAhoPos) (.var regAhoWinCap))
            (eDiv (.var regAhoPE) (.var regAhoM1))) st3 (3 + 3 + 1) :=
        .writeScratch st2 _ _ _ _ _ _ hevAddr hevChar hmod_lt_S
      -- Step d: `cur := pe % m1`
      have hevPar : evalExpr w enc S_work st3.scratch text st3.env
          (eMod (.var regAhoPE) (.var regAhoM1)) = some (pe % m1, 3) :=
        evalExpr_eMod (eval_var_of_eq (by simp [st3, st2]) hpe_w)
          (eval_var_of_eq (by exact hst2_m1) hM1_w)
      let par : Fin m1 := ⟨pe % m1, hp_lt⟩
      let st4 : RamState := { st3 with env := Function.update st3.env regAhoCur par.val }
      have hst_d : ExecStmt w enc S_work text st3
          (.assign regAhoCur (eMod (.var regAhoPE) (.var regAhoM1))) st4 4 :=
        .assign st3 regAhoCur _ par.val 3 hevPar
      -- Verify suffix + character match
      have htake_pos : T.take pos = T.take (pos - 1) ++ [T[pos - 1]'(by omega)] := by
        have h := List.take_succ_eq_append_getElem (l := T) (i := pos - 1) (by omega)
        rwa [show pos - 1 + 1 = pos by omega] at h
      have hpar_suf : istr D par <:+ T.take (pos - 1) ∧
          (⟨pe / m1, hc_lt⟩ : Fin σ) = T[pos - 1]'(by omega) := by
        have hpar_eq : (⟨selPos (bitArrayB D) cur.val % (trieEdgeCount D + 1), hp_lt⟩ : Fin m1) =
            par := rfl
        rw [hpar_eq] at hcur_split
        rw [hcur_split, htake_pos] at hcur_suf
        rcases hcur_suf with ⟨pre, hpre⟩
        rw [← List.append_assoc] at hpre
        have hlen_l : (pre ++ istr D par).length = (T.take (pos - 1)).length := by
          have := congrArg List.length hpre
          simp only [List.length_append, List.length_singleton] at this ⊢; omega
        have hpair := List.append_inj hpre hlen_l
        exact ⟨⟨pre, hpair.1⟩, List.singleton_inj.mp hpair.2⟩
      have hlen_split : (istr D cur).length = (istr D par).length + 1 := by
        rw [hcur_split, List.length_append, List.length_singleton]
      have hInv4 : Inv st4 := by
        refine ⟨hout, fun r hrJ hrC hrP hrPE => ?_, ?_, fun a ha => ?_,
          pos - 1, par, ?_, by simp [st4], by omega, by omega, hpar_suf.1, by omega, ?_⟩
        · simp only [st4, st3, st2, st1, Function.update_of_ne hrC, Function.update_of_ne hrPE,
            Function.update_of_ne hrP]
          exact henv r hrJ hrC hrP hrPE
        · simp only [st4, st3, st2, st1, Function.update_of_ne (by decide : regAhoJ ≠ regAhoCur),
            Function.update_of_ne (by decide : regAhoJ ≠ regAhoPE),
            Function.update_of_ne (by decide : regAhoJ ≠ regAhoPos)]
          exact hJ
        · change Function.update st.scratch ((pos - 1) % winCap) (pe / m1) a = s.scratch a
          rw [Function.update_of_ne (by omega)]
          exact hscr_hi a ha
        · simp only [st4, st3, Function.update_of_ne (by decide : regAhoPos ≠ regAhoCur)]
          exact hst2_pos
        · intro p hp1 hp2
          change Function.update st.scratch ((pos - 1) % winCap) (pe / m1) (p % winCap) = _
          by_cases hpeq : p = pos - 1
          · subst hpeq
            rw [Function.update_self]
            exact congrArg Fin.val hpar_suf.2
          · have hp_ge : pos ≤ p := by omega
            have hmod_ne : p % winCap ≠ (pos - 1) % winCap :=
              (mod_ne_of_sub_lt (by omega : pos - 1 < p) (by unfold winCap ahoWinCap; omega)).symm
            rw [Function.update_of_ne hmod_ne]
            exact hwin_ok p hp_ge hp2
      have hμ_lt : μ st4 < μ st := by
        have hp4 : st4.env regAhoPos = pos - 1 := by
          simp only [st4, st3, Function.update_of_ne (by decide : regAhoPos ≠ regAhoCur)]
          exact hst2_pos
        dsimp only [μ]; rw [hp4, hpos_eq]; omega
      refine ⟨st4, 4 + ((1 + tpe + 1 + 1) + (3 + 3 + 1 + 4)),
        .seq hst_a (.seq hst_b (.seq hst_c hst_d)), hInv4, hμ_lt, ?_⟩
      unfold ahoRestoreIterBound; omega) s3 hInv3
  obtain ⟨s4, tl, htl, hInv4, htl_le, _, htc⟩ := hloop
  rcases hInv4 with ⟨hout4, henv4, hJ4, hscr4_hi, pos4, _, hpos4_eq, _, hi_pos4, _, _, _, hwin4⟩
  have hpos4_i : pos4 = i := by
    have hi4 : s4.env regAhoI = i :=
      (henv4 regAhoI (by decide) (by decide) (by decide) (by decide)).trans hi_eq
    have hg : evalExpr w enc S_work s4.scratch text s4.env
        (.lt (.var regAhoI) (.var regAhoPos)) = some (if i < pos4 then 1 else 0, 3) :=
      evalExpr_lt hw1 (eval_var_of_eq hi4 hi_w) (eval_var_of_eq hpos4_eq (by omega))
    have hval0 : (if i < pos4 then 1 else 0) = 0 :=
      congrArg Prod.fst (Option.some.inj (hg.symm.trans htc))
    by_contra hne
    have hlt : i < pos4 := by omega
    simp [hlt] at hval0
  have hμ3 : μ s3 = j - i := by simp [μ, s3]
  rw [hμ3] at htl_le
  -- Step 5: `winEnd := j`
  let s5 : RamState := { s4 with env := Function.update s4.env regAhoWinEnd j }
  have hstep5 : ExecStmt w enc S_work text s4 (.assign regAhoWinEnd (.var regAhoJ)) s5 2 :=
    .assign s4 regAhoWinEnd (.var regAhoJ) j 1 (eval_var_of_eq hJ4 hj_w)
  refine ⟨s5, (t1 + 1) + (t2 + (2 + (tl + 2))),
    .seq hstep1 (.seq hstep2 (.seq hstep3 (.seq htl hstep5))),
    hj_gt, hj_le_im, hj_sub_le, hout4, by simp [s5],
    fun r hrW hrJ hrC hrP hrPE => by
      simp only [s5, Function.update_of_ne hrW]
      exact henv4 r hrJ hrC hrP hrPE,
    hscr4_hi, fun pos hp1 hp2 => hwin4 pos (hpos4_i ▸ hp1) hp2, ?_⟩
  unfold ahoRestoreBaseBound; omega

end Papers.arxiv_1811_01248
