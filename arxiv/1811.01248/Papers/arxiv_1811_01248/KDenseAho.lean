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

public import Papers.arxiv_1811_01248.KDenseAhoBacktrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming `t`-Dense Aho–Corasick Automaton: Correctness and `O(t|T| + occ)` Time (Lemma 7)

This module completes the proof of Lemma 7 (`lemma:kdense_aho`, `main.tex:252-304`) of Dmitry
Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`):

* `lemma_kdense_aho_explicit` & `lemma_kdense_aho`: using `ExecStmt.while_of_invariant` with
  a single linear potential
  `Φ(s) = A_K * (|T| - k) + A_I * (|T| - i) + A_B * (i_max - winEnd) + A_R * (occ - emitted) + C`,
  proves that `kdenseAhoStmt O` runs in `O(t|T| + occ + 1)` Word-RAM steps using
  `3 * max 1 (Nat.sqrt m) + 5 = O(√m)` scratch words, invokes `O.eLink` ONLY on `v ∈ W`,
  terminates at `v_T = num(longestNodeSuffix D T)`, and emits `occurrencesAsNums D T`
  (decoding losslessly to `Cslib.Algorithms.Lean.AhoCorasick.occurrences D T`).

## Main results

* `Papers.arxiv_1811_01248.lemma_kdense_aho_explicit`: explicit Word-RAM execution theorem for
  `kdenseAhoStmt O`.
* `Papers.arxiv_1811_01248.lemma_kdense_aho`: Lemma 7 (`lemma:kdense_aho`, `main.tex:252-304`).
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM Cslib.Algorithms.Lean.AhoCorasick

/-! ## Outer-loop invariant and linear potential -/

private def KDenseLoopInv {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    (env₀ : ℕ → ℕ) (st : RamState) : Prop :=
  let m := trieEdgeCount D
  let m1 := m + 1
  let B := ahoBlockB m
  let winCap := ahoWinCap m
  let ckptCap := ahoCkptCap m
  (∀ r, r < 230 ∨ 260 ≤ r → st.env r = env₀ r) ∧
  st.env regAhoM1 = m1 ∧ st.env regAhoLenT = T.length ∧
  st.env regAhoB = B ∧ st.env regAhoWinCap = winCap ∧ st.env regAhoCkptCap = ckptCap ∧
  ∃ (v : Fin m1) (i i_max winEnd : ℕ),
    st.env regAhoV = v.val ∧ st.env regAhoI = i ∧
    st.env regAhoImax = i_max ∧ st.env regAhoWinEnd = winEnd ∧
    st.env regAhoVmax =
      (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val ∧
    i ≤ winEnd ∧ winEnd ≤ i_max ∧ i_max ≤ T.length ∧ winEnd - i ≤ 2 * B ∧
    (i < T.length → i_max < T.length) ∧
    (i = T.length → i_max = T.length ∧ istr D v = longestNodeSuffix D T) ∧
    istr D v <:+ T.take i ∧
    (i_max < T.length →
      (longestNodeSuffix D (T.take (i_max + 1))).length ≤ i_max + 1 - (i - (istr D v).length)) ∧
    (∀ j ≤ i_max, j - (longestNodeSuffix D (T.take j)).length ≤ i - (istr D v).length) ∧
    st.output = occurrencesAsNums D (T.take i_max) ∧
    (∀ pos, i ≤ pos → pos < winEnd → ∀ (hpos : pos < T.length),
      st.scratch (pos % winCap) = (T[pos]'hpos).val) ∧
    (∀ q : ℕ, q * B ≤ i_max → i_max / B < q + ckptCap →
      st.scratch (winCap + q % ckptCap) =
        (num D (longestNodeSuffix D (T.take (q * B))) (isNode_longestNodeSuffix D _)).val)

private def kdensePotR (O : KDenseOracle) : ℕ := ahoReportIterBound O

private def kdensePotB (O : KDenseOracle) : ℕ := ahoRestoreBaseBound + ahoRestoreIterBound O + 1

private def kdensePotOuter (O : KDenseOracle) : ℕ :=
  O.eTrans.stepBound + O.eLink.stepBound + ahoCkptWriteBound +
    ahoReportBaseBound + ahoReportIterBound O + 90

private def kdensePotI (O : KDenseOracle) : ℕ := kdensePotOuter O + 1

private def kdensePotK (O : KDenseOracle) (t : ℕ) : ℕ :=
  kdensePotOuter O + ahoBacktrackBaseBound O +
    (t - 1) * (ahoBacktrackIterBound O + kdensePotI O + kdensePotB O) + 1

private def kdensePotExit : ℕ := (RamExpr.lt (.var regAhoI) (.var regAhoLenT)).stepBound + 10

private def kdensePot (O : KDenseOracle) (t : ℕ) {σ : ℕ}
    (D : List (List (Fin σ))) (T : List (Fin σ)) (st : RamState) : ℕ :=
  let vLen := if h : st.env regAhoV < trieEdgeCount D + 1 then
    (istr D ⟨st.env regAhoV, h⟩).length else 0
  kdensePotK O t * (T.length - (st.env regAhoI - vLen)) +
  kdensePotI O * (T.length - st.env regAhoI) +
  kdensePotB O * (st.env regAhoImax - st.env regAhoWinEnd) +
  kdensePotR O * ((occurrences D T).length - st.output.length) +
  kdensePotExit

private theorem kdensePot_eq (O : KDenseOracle) (t : ℕ) {σ : ℕ}
    (D : List (List (Fin σ))) (T : List (Fin σ)) (st : RamState)
    (v : Fin (trieEdgeCount D + 1)) (hv : st.env regAhoV = v.val) :
    kdensePot O t D T st =
      kdensePotK O t * (T.length - (st.env regAhoI - (istr D v).length)) +
      kdensePotI O * (T.length - st.env regAhoI) +
      kdensePotB O * (st.env regAhoImax - st.env regAhoWinEnd) +
      kdensePotR O * ((occurrences D T).length - st.output.length) +
      kdensePotExit := by
  unfold kdensePot
  simp only [hv, v.isLt, ↓reduceDIte, Fin.eta]

private theorem nat_sub_eq_add_sub {a b c d : ℕ} (h1 : a = b + c) (h2 : a ≤ d) :
    d - b = (d - a) + c := by omega

private theorem nat_sub_eq_of_add_eq {a b c : ℕ} (h : a = b + c) : a - b = c := by omega

private theorem pot_drop_trans_frontier {aK aI aB aR cE kT iT_new iT_old Δ o_new o_old repS repL
    tR tC tTr tF cTr cLk cCk cRB cRI rB rI : ℕ}
    (htR : tR ≤ 12 + Δ * (rB + rI)) (htC : tC ≤ 12) (htTr : tTr ≤ cTr)
    (htF : tF ≤ 6 + cCk + (repS * cRI + cRB))
    (hrep : repS * aR ≤ repL * aR + aR)
    (hB : Δ * (rB + rI) + Δ ≤ aB * Δ)
    (hO : aR * o_new + repL * aR = aR * o_old)
    (hI : aI * iT_new + aI = aI * iT_old)
    (haI : aI = cTr + cLk + cCk + cRB + cRI + 90 + 1) (haR : aR = cRI) :
    3 + (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (2 + (4 + (3 + tF + 1))) + 1)))) + 1 +
      (aK * kT + aI * iT_new + 0 + aR * o_new + cE) ≤
      aK * kT + aI * iT_old + aB * Δ + aR * o_old + cE := by subst haR; omega

private theorem pot_drop_trans_nonfrontier {aK aI aB aR cE kT iT_new iT_old w_new w_old Δ
    o tR tC tTr cTr cLk cCk cRB cRI rB rI : ℕ}
    (htR : tR ≤ 12 + Δ * (rB + rI)) (htC : tC ≤ 12) (htTr : tTr ≤ cTr)
    (hB : aB * w_new + Δ * (rB + rI) ≤ aB * w_old)
    (hI : aI * iT_new + aI = aI * iT_old)
    (haI : aI = cTr + cLk + cCk + cRB + cRI + 90 + 1) :
    3 + (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (2 + (4 + (3 + 1 + 1))) + 1)))) + 1 +
      (aK * kT + aI * iT_new + aB * w_new + aR * o + cE) ≤
      aK * kT + aI * iT_old + aB * w_old + aR * o + cE := by omega

private theorem pot_drop_root_frontier {aK aI aB aR cE k_new k_old i_new i_old Δ o
    tR tC tTr tBT tF cTr cLk cCk cRB cRI bBase bIter rB rI t1 : ℕ}
    (htR : tR ≤ 12 + Δ * (rB + rI)) (htC : tC ≤ 12) (htTr : tTr ≤ cTr)
    (htBT : tBT ≤ bBase) (htF : tF ≤ 6 + cCk)
    (hB : Δ * (rB + rI) + Δ ≤ aB * Δ)
    (hK : aK * k_new + aK = aK * k_old)
    (hI : aI * i_new ≤ aI * i_old)
    (haK : aK = (cTr + cLk + cCk + cRB + cRI + 90) + bBase + t1 * (bIter + aI + aB) + 1) :
    3 + (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
        (3 + (2 + (4 + (3 + tF + 1))) + 1)) + 1)))) + 1 +
      (aK * k_new + aI * i_new + 0 + aR * o + cE) ≤
      aK * k_old + aI * i_old + aB * Δ + aR * o + cE := by omega

private theorem pot_drop_root_nonfrontier {aK aI aB aR cE k_new k_old i_new i_old w_new w_old Δ d o
    tR tC tTr tBT cTr cLk cCk cRB cRI bBase bIter rB rI t1 : ℕ}
    (htR : tR ≤ 12 + Δ * (rB + rI)) (htC : tC ≤ 12) (htTr : tTr ≤ cTr)
    (htBT : tBT ≤ d * bIter + bBase)
    (hK : aK * k_new + aK = aK * k_old)
    (hI : aI * i_new ≤ aI * i_old + d * aI)
    (hB : aB * w_new + Δ * (rB + rI) ≤ aB * w_old + d * aB)
    (hd : d * bIter + d * aI + d * aB ≤ t1 * (bIter + aI + aB))
    (haK : aK = (cTr + cLk + cCk + cRB + cRI + 90) + bBase + t1 * (bIter + aI + aB) + 1) :
    3 + (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
        (3 + (2 + (4 + (3 + 1 + 1))) + 1)) + 1)))) + 1 +
      (aK * k_new + aI * i_new + aB * w_new + aR * o + cE) ≤
      aK * k_old + aI * i_old + aB * w_old + aR * o + cE := by omega

private theorem pot_drop_link {aK aI aB aR cE k_new k_old i_new i_old w_new w_old Δ d o
    tR tC tTr tBT tL cTr cLk cCk cRB cRI bBase bIter rB rI t1 : ℕ}
    (htR : tR ≤ 12 + Δ * (rB + rI)) (htC : tC ≤ 12) (htTr : tTr ≤ cTr)
    (htBT : tBT ≤ d * bIter + bBase) (htL : tL ≤ cLk)
    (hK : aK * k_new + aK ≤ aK * k_old)
    (hI : aI * i_new ≤ aI * i_old + d * aI)
    (hB : aB * w_new + Δ * (rB + rI) ≤ aB * w_old + d * aB)
    (hd : d * bIter + d * aI + d * aB ≤ t1 * (bIter + aI + aB))
    (haK : aK = (cTr + cLk + cCk + cRB + cRI + 90) + bBase + t1 * (bIter + aI + aB) + 1) :
    3 + (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
        (3 + (1 + tL + 1 + 1) + 1)) + 1)))) + 1 +
      (aK * k_new + aI * i_new + aB * w_new + aR * o + cE) ≤
      aK * k_old + aI * i_old + aB * w_old + aR * o + cE := by omega

/-! ## Factored outer-loop branches (`trans` succeeds vs. `t`-dense backtrack) -/

private theorem kdenseAho_step_trans {O : KDenseOracle} {w σ t : ℕ} {enc : List Bool}
    {env₀ : ℕ → ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D W)
    (hw1 : 1 ≤ w)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    {st sR sC sN : RamState} {tR tC tTr winEnd₁ Δ : ℕ}
    {v : Fin (trieEdgeCount D + 1)} {i i_max winEnd : ℕ}
    (hv_eq : st.env regAhoV = v.val) (hi_eq : st.env regAhoI = i)
    (him_eq : st.env regAhoImax = i_max) (hwe_eq : st.env regAhoWinEnd = winEnd)
    (hi_we : i ≤ winEnd) (hwe_im : winEnd ≤ i_max) (him_T : i_max ≤ T.length)
    (hi_lt_T : i < T.length) (him_lt_T : i_max < T.length)
    (hv_suf : istr D v <:+ T.take i)
    (hopt' : (longestNodeSuffix D (T.take (i_max + 1))).length ≤
      i_max + 1 - (i - (istr D v).length))
    (hj_depth : ∀ j ≤ i_max, j - (longestNodeSuffix D (T.take j)).length ≤ i - (istr D v).length)
    (hout : st.output = occurrencesAsNums D (T.take i_max))
    (hsR : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) st
      (.ite (.eq (.var regAhoI) (.var regAhoWinEnd))
        (.ite (.lt (.var regAhoI) (.var regAhoImax)) (ahoRestoreStmt O) .skip) .skip) sR tR)
    (hsC : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sR
      (.ite (.lt (.var regAhoI) (.var regAhoImax))
        (.assign regAhoCh (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))))
        (.assign regAhoCh (.readText (.var regAhoI)))) sC tC)
    (hsN : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sC
      (.assign regAhoNext (callAho2 O.eTrans (.var regAhoV) (.var regAhoCh)))
      sN (1 + (1 + tTr + 1) + 1 + 1))
    (htR_le : tR ≤ 12 + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O))
    (htC_le : tC ≤ 12) (htTr_le : tTr ≤ O.eTrans.stepBound)
    (hwe1_eq : winEnd₁ = winEnd + Δ) (hwe1_im : winEnd₁ ≤ i_max)
    (hi_lt_we1 : i < i_max → i < winEnd₁)
    (hwin1_wid : winEnd₁ - i ≤ 2 * ahoBlockB (trieEdgeCount D))
    (hwin1_ok : ∀ pos, i ≤ pos → pos < winEnd₁ → ∀ (hpos : pos < T.length),
      sR.scratch (pos % ahoWinCap (trieEdgeCount D)) = (T[pos]'hpos).val)
    (hckpt1_ok : ∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max →
      i_max / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
      sR.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
        (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
          (isNode_longestNodeSuffix D _)).val)
    (houtN : sN.output = st.output) (hscrN : sN.scratch = sR.scratch)
    (hsN_agree : ∀ r, r < 230 ∨ 260 ≤ r → sN.env r = env₀ r)
    (hsN_M1 : sN.env regAhoM1 = trieEdgeCount D + 1) (hsN_Len : sN.env regAhoLenT = T.length)
    (hsN_B : sN.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hsN_Win : sN.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hsN_Ck : sN.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    (hsN_I : sN.env regAhoI = i) (hsN_Im : sN.env regAhoImax = i_max)
    (hsN_WE : sN.env regAhoWinEnd = winEnd₁)
    (hsN_Vmax : sN.env regAhoVmax =
      (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val)
    (hnode : IsNode D (istr D v ++ [T[i]'hi_lt_T]))
    {nextVal : ℕ}
    (hevNext : evalExpr w enc (ahoScratchWords (trieEdgeCount D)) sN.scratch (T.map Fin.val)
      sN.env (.var regAhoNext) = some (nextVal, 1))
    (hnext_eq : nextVal = (num D (istr D v ++ [T[i]'hi_lt_T]) hnode).val)
    (hnext_pos : 0 < nextVal) :
    ∃ st' tStep,
      ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val)
        st (kdenseAhoBody O) st' tStep ∧
      KDenseLoopInv D T env₀ st' ∧
      kdensePot O t D T st' < kdensePot O t D T st ∧
      3 + tStep + 1 + kdensePot O t D T st' ≤ kdensePot O t D T st := by
  let S_work := ahoScratchWords (trieEdgeCount D)
  let text := T.map Fin.val
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hi_w : i < 2 ^ w := by omega
  let v' : Fin (trieEdgeCount D + 1) := num D (istr D v ++ [T[i]'hi_lt_T]) hnode
  have hnext_ne0 : nextVal ≠ 0 := by omega
  have hv'_str : istr D v' = istr D v ++ [T[i]'hi_lt_T] := istr_num D hnode
  have hv'_len : (istr D v').length = (istr D v).length + 1 := by
    rw [hv'_str, List.length_append, List.length_singleton]
  have hv'_suf : istr D v' <:+ T.take (i + 1) := by
    rw [hv'_str, List.take_succ_eq_append_getElem hi_lt_T]
    rcases hv_suf with ⟨pre, hpre⟩
    exact ⟨pre, by rw [← List.append_assoc, hpre]⟩
  have hT2_wrap : ∃ sT2 : RamState,
      (∀ (cont : RamStmt) (sEnd : RamState) (tc : ℕ),
        ExecStmt w enc S_work text sT2 cont sEnd tc →
        ExecStmt w enc S_work text sN
          (.seq (.assign regAhoV (.var regAhoNext))
          (.seq (.assign regAhoI (eAdd (.var regAhoI) (.const 1))) cont)) sEnd (2 + (4 + tc))) ∧
      sT2.env regAhoImax = i_max ∧ sT2.env regAhoI = i + 1 ∧ sT2.env regAhoV = v'.val ∧
      sT2.env regAhoM1 = trieEdgeCount D + 1 ∧ sT2.env regAhoLenT = T.length ∧
      sT2.env regAhoB = ahoBlockB (trieEdgeCount D) ∧
      sT2.env regAhoWinCap = ahoWinCap (trieEdgeCount D) ∧
      sT2.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D) ∧
      sT2.env regAhoWinEnd = winEnd₁ ∧
      sT2.env regAhoVmax =
        (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val ∧
      (∀ r, r < 230 ∨ 260 ≤ r → sT2.env r = env₀ r) ∧
      sT2.output = st.output ∧ sT2.scratch = sR.scratch := by
    let sT1 : RamState := { sN with env := Function.update sN.env regAhoV v'.val }
    have hstT1 : ExecStmt w enc S_work text sN (.assign regAhoV (.var regAhoNext)) sT1 2 := by
      have h := ExecStmt.assign (w := w) (enc := enc) (S_work := S_work) (text := text)
        sN regAhoV (.var regAhoNext) nextVal 1 hevNext
      simpa only [sT1, hnext_eq] using h
    let sT2 : RamState := { sT1 with env := Function.update sT1.env regAhoI (i + 1) }
    have hsT1_I : sT1.env regAhoI = i := by
      simp only [sT1, Function.update_of_ne (by decide : regAhoI ≠ regAhoV)]; exact hsN_I
    have hstT2 : ExecStmt w enc S_work text sT1
        (.assign regAhoI (eAdd (.var regAhoI) (.const 1))) sT2 4 :=
      .assign sT1 regAhoI _ (i + 1) 3
        (evalExpr_eAdd (eval_var_of_eq hsT1_I hi_w) (evalExpr_const h1_w) (by omega))
    refine ⟨sT2, fun cont sEnd tc hcont => .seq hstT1 (.seq hstT2 hcont),
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoImax ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoImax ≠ regAhoV)]; exact hsN_Im,
      by simp [sT2],
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoV ≠ regAhoI),
        Function.update_self],
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoV)]; exact hsN_M1,
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoLenT ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoV)]; exact hsN_Len,
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoB ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoV)]; exact hsN_B,
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoV)]; exact hsN_Win,
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoV)]; exact hsN_Ck,
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoV)]; exact hsN_WE,
      by simp only [sT2, sT1, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoVmax ≠ regAhoV)]; exact hsN_Vmax,
      update_agree_outer (update_agree_outer hsN_agree (by decide))
        (by decide), houtN, hscrN⟩
  obtain ⟨sT2, hstT12_assoc, hsT2_im, hsT2_I, hsT2_V, hsT2_M1, hsT2_Len, hsT2_B, hsT2_Win, hsT2_Ck,
    hsT2_WE, hsT2_Vmax, hsT2_agree, hsT2_out, hsT2_scr⟩ := hT2_wrap
  have hevFront : evalExpr w enc S_work sT2.scratch text sT2.env
      (.lt (.var regAhoImax) (.var regAhoI)) =
      some (if i_max < i + 1 then 1 else 0, 3) :=
    evalExpr_lt hw1 (eval_var_of_eq hsT2_im (by omega)) (eval_var_of_eq hsT2_I (by omega))
  by_cases hfr : i_max < i + 1
  · -- Frontier reached (`i = i_max`)
    have hi_eq_im : i = i_max := by omega
    simp only [hfr, ↓reduceIte] at hevFront
    have hv'_long : istr D v' = longestNodeSuffix D (T.take (i_max + 1)) :=
      kdense_reach_frontier_eq_longest D T him_lt_T (isNode_istr D v')
        (hi_eq_im ▸ hv'_suf) (by omega)
    obtain ⟨sF, tF, htF, hagreeF, hM1F, hLenF, hBF, hWinF, hCkF, hVF, hIF, hImF,
      hVmaxF, hWEF, houtF, hckF, htF_le⟩ :=
      exec_ahoFrontierStmt hSpec hw1 true hsT2_agree rfl hsT2_M1 hsT2_Len hsT2_B hsT2_Win hsT2_Ck
        him_lt_T (hi_eq_im ▸ hsT2_I) hsT2_V hv'_long (by intro h; cases h) (hsT2_out.trans hout)
        (hsT2_scr ▸ hckpt1_ok) hw_bd
    have hInvF : KDenseLoopInv D T env₀ sF := by
      refine ⟨hagreeF, hM1F, hLenF, hBF, hWinF, hCkF, v', i_max + 1, i_max + 1, i_max + 1,
        hVF, hIF, hImF, hWEF, ?_, le_rfl, le_rfl, him_lt_T, by omega, fun h => h, ?_,
        hi_eq_im ▸ hv'_suf, ?_, ?_, houtF, fun _ h1 h2 _ => by omega, hckF⟩
      · rw [hVmaxF]; exact congrArg Fin.val (istr_injective D (by rw [hv'_long, istr_num]))
      · intro hdone; exact ⟨hdone, by rw [hv'_long, hdone, List.take_length]⟩
      · intro hlt2
        have h1 := kdense_opt_at_frontier D T hlt2
        have hlen_le : (istr D v').length ≤ i_max + 1 := by
          have h2 := (hi_eq_im ▸ hv'_suf).length_le
          rw [List.length_take, min_eq_left (by omega)] at h2; exact h2
        rw [← hv'_long] at h1; omega
      · intro j hj
        by_cases hjeq : j = i_max + 1
        · subst hjeq; rw [← hv'_long]
        · have h1 := hj_depth j (by omega); omega
    have hocc_gain : sF.output.length = st.output.length + (reportChain D v').length := by
      rw [houtF, hout, List.take_succ_eq_append_getElem him_lt_T,
        occurrencesAsNums_append_singleton, List.length_append, List.length_map]
      have hv'_num : num D (longestNodeSuffix D (T.take i_max ++ [T[i_max]'him_lt_T]))
          (isNode_longestNodeSuffix D _) = v' := by
        apply istr_injective D
        rw [istr_num, ← List.take_succ_eq_append_getElem him_lt_T, hv'_long]
      rw [hv'_num]
    have hoccF_le : sF.output.length ≤ (occurrences D T).length := by
      rw [houtF]; exact occurrencesAsNums_take_length_le D T him_lt_T
    have hrep_le : reportSteps D v' ≤ (reportChain D v').length + 1 :=
      reportSteps_le_length_succ D v'
    have hstep_full : ExecStmt w enc S_work text st (kdenseAhoBody O) sF
        (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (2 + (4 + (3 + tF + 1))) + 1)))) :=
      .seq hsR (.seq hsC (.seq hsN (.iteTrue hevNext hnext_ne0
        (hstT12_assoc _ _ _ (.iteTrue hevFront (by decide) htF)))))
    have hpot_drop : 3 +
        (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (2 + (4 + (3 + tF + 1))) + 1)))) + 1 +
        kdensePot O t D T sF ≤ kdensePot O t D T st := by
      rw [kdensePot_eq O t D T sF v' hVF, kdensePot_eq O t D T st v hv_eq,
        hIF, hImF, hWEF, hi_eq, him_eq, hwe_eq]
      have hwe1_eq_im : winEnd₁ = i_max :=
        le_antisymm hwe1_im (le_trans (hi_eq_im ▸ hi_we) (hwe1_eq ▸ Nat.le_add_right _ _))
      have hΔ_eq : i_max - winEnd = Δ := nat_sub_eq_of_add_eq (hwe1_eq_im.symm.trans hwe1_eq)
      have hmul_rep : reportSteps D v' * kdensePotR O ≤
          (reportChain D v').length * kdensePotR O + kdensePotR O := by
        calc reportSteps D v' * kdensePotR O
            ≤ ((reportChain D v').length + 1) * kdensePotR O :=
              Nat.mul_le_mul_right _ hrep_le
          _ = (reportChain D v').length * kdensePotR O + kdensePotR O := by
              rw [Nat.add_mul, Nat.one_mul]
      have hk_eq : i_max + 1 - (istr D v').length = i - (istr D v).length := by
        rw [← hi_eq_im, hv'_len]; exact Nat.succ_sub_succ _ _
      rw [hk_eq, Nat.sub_self, Nat.mul_zero, hΔ_eq]
      simp only [↓reduceIte] at htF_le
      have hA_B : Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) + Δ ≤ kdensePotB O * Δ := by
        change Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) + Δ ≤
          (ahoRestoreBaseBound + ahoRestoreIterBound O + 1) * Δ
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Δ]
      have hmul_o : kdensePotR O * ((occurrences D T).length - sF.output.length) +
          (reportChain D v').length * kdensePotR O =
          kdensePotR O * ((occurrences D T).length - st.output.length) := by
        rw [nat_sub_eq_add_sub hocc_gain hoccF_le]; ring
      have hmul_i : kdensePotI O * (T.length - (i_max + 1)) + kdensePotI O =
          kdensePotI O * (T.length - i) := by
        rw [nat_sub_eq_add_sub (congrArg (· + 1) hi_eq_im.symm) him_lt_T, Nat.mul_add, Nat.mul_one]
      exact pot_drop_trans_frontier htR_le htC_le htTr_le htF_le hmul_rep hA_B hmul_o hmul_i rfl rfl
    exact ⟨sF, _, hstep_full, hInvF,
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) hpot_drop, hpot_drop⟩
  · -- Non-frontier transition (`i + 1 ≤ i_max`)
    simp only [hfr, ↓reduceIte] at hevFront
    have hi_lt_im : i < i_max := by omega
    have hi_lt_w1 : i < winEnd₁ := hi_lt_we1 hi_lt_im
    have hstep_full : ExecStmt w enc S_work text st (kdenseAhoBody O) sT2
        (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (2 + (4 + (3 + 1 + 1))) + 1)))) :=
      .seq hsR (.seq hsC (.seq hsN (.iteTrue hevNext hnext_ne0
        (hstT12_assoc _ _ _ (.iteFalse hevFront (.skip sT2))))))
    have hInvT2 : KDenseLoopInv D T env₀ sT2 :=
      ⟨hsT2_agree, hsT2_M1, hsT2_Len, hsT2_B, hsT2_Win, hsT2_Ck, v', i + 1, i_max, winEnd₁,
        hsT2_V, hsT2_I, hsT2_im, hsT2_WE, hsT2_Vmax, by omega, hwe1_im, him_T, by omega,
        fun _ => him_lt_T, fun h => by omega, hv'_suf, fun _ => by omega,
        fun j hj => by have := hj_depth j hj; omega, hsT2_out.trans hout,
        fun pos hp1 hp2 hT => hsT2_scr ▸ hwin1_ok pos (by omega) hp2 hT, hsT2_scr ▸ hckpt1_ok⟩
    have hpot_drop : 3 +
        (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (2 + (4 + (3 + 1 + 1))) + 1)))) + 1 +
        kdensePot O t D T sT2 ≤ kdensePot O t D T st := by
      rw [kdensePot_eq O t D T sT2 v' hsT2_V, kdensePot_eq O t D T st v hv_eq,
        hsT2_I, hsT2_im, hsT2_WE, hi_eq, him_eq, hwe_eq, hsT2_out]
      have hk_eq : i + 1 - (istr D v').length = i - (istr D v).length := by
        rw [hv'_len]; exact Nat.succ_sub_succ _ _
      rw [hk_eq]
      have hA_B : kdensePotB O * (i_max - winEnd₁) +
          Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤ kdensePotB O * (i_max - winEnd) := by
        have h1 : i_max - winEnd = (i_max - winEnd₁) + Δ := nat_sub_eq_add_sub hwe1_eq hwe1_im
        have h2 : Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤ kdensePotB O * Δ := by
          change Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤
            (ahoRestoreBaseBound + ahoRestoreIterBound O + 1) * Δ
          rw [Nat.mul_comm _ Δ]; exact Nat.mul_le_mul_left Δ (Nat.le_succ _)
        conv_rhs => rw [h1, Nat.mul_add]
        exact Nat.add_le_add_left h2 _
      have hmul_i : kdensePotI O * (T.length - (i + 1)) + kdensePotI O =
          kdensePotI O * (T.length - i) := by
        have hs := nat_sub_eq_add_sub (rfl : i + 1 = i + 1) hi_lt_T
        rw [hs, Nat.mul_add, Nat.mul_one]
      exact pot_drop_trans_nonfrontier htR_le htC_le htTr_le hA_B hmul_i rfl
    exact ⟨sT2, _, hstep_full, hInvT2,
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) hpot_drop, hpot_drop⟩

private theorem kdenseAho_step_link {O : KDenseOracle} {w σ t : ℕ} {enc : List Bool}
    {env₀ : ℕ → ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D W)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    {st sR sC sN sBT : RamState} {tR tC tTr tBT winEnd₁ Δ : ℕ}
    {v p : Fin (trieEdgeCount D + 1)} {i i_max winEnd i_p we_p d : ℕ}
    (hv_eq : st.env regAhoV = v.val) (hi_eq : st.env regAhoI = i)
    (him_eq : st.env regAhoImax = i_max) (hwe_eq : st.env regAhoWinEnd = winEnd)
    (hi_we : i ≤ winEnd) (hwe_im : winEnd ≤ i_max) (him_T : i_max ≤ T.length)
    (hi_lt_T : i < T.length) (him_lt_T : i_max < T.length)
    (hv_suf : istr D v <:+ T.take i)
    (hopt' : (longestNodeSuffix D (T.take (i_max + 1))).length ≤
      i_max + 1 - (i - (istr D v).length))
    (hj_depth : ∀ j ≤ i_max,
      j - (longestNodeSuffix D (T.take j)).length ≤ i - (istr D v).length)
    (hout : st.output = occurrencesAsNums D (T.take i_max))
    (hsR : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) st
      (.ite (.eq (.var regAhoI) (.var regAhoWinEnd))
        (.ite (.lt (.var regAhoI) (.var regAhoImax)) (ahoRestoreStmt O) .skip) .skip) sR tR)
    (hsC : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sR
      (.ite (.lt (.var regAhoI) (.var regAhoImax))
        (.assign regAhoCh (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))))
        (.assign regAhoCh (.readText (.var regAhoI)))) sC tC)
    (hsN : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sC
      (.assign regAhoNext (callAho2 O.eTrans (.var regAhoV) (.var regAhoCh))) sN
      (1 + (1 + tTr + 1) + 1 + 1))
    (hsBT : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sN
      (ahoBacktrackStmt O) sBT tBT)
    (htR_le : tR ≤ 12 + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O))
    (htC_le : tC ≤ 12) (htTr_le : tTr ≤ O.eTrans.stepBound)
    (htBT_le : tBT ≤ d * ahoBacktrackIterBound O + ahoBacktrackBaseBound O)
    (hwe1_im : winEnd₁ ≤ i_max) (hpW : p ∈ W) (hp_pre : istr D p <+: istr D v)
    (hd_eq : d = (istr D v).length - (istr D p).length)
    (hip_eq : i_p + d = i) (hip_we : i_p ≤ we_p) (hwep_le : we_p ≤ winEnd₁)
    (hwep_sub : winEnd₁ - we_p ≤ d) (hwep_wid : we_p - i_p ≤ 2 * ahoBlockB (trieEdgeCount D))
    (hp_suf : istr D p <:+ T.take i_p)
    (hP_BT : sBT.env regAhoP = p.val) (hI_BT : sBT.env regAhoI = i_p)
    (hWE_BT : sBT.env regAhoWinEnd = we_p)
    (hBT_agree : ∀ r, r < 230 ∨ 260 ≤ r → sBT.env r = env₀ r)
    (hBT_M1 : sBT.env regAhoM1 = trieEdgeCount D + 1)
    (hBT_Len : sBT.env regAhoLenT = T.length)
    (hBT_B : sBT.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hBT_Win : sBT.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hBT_Ck : sBT.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    (hBT_Im : sBT.env regAhoImax = i_max)
    (hBT_Vmax : sBT.env regAhoVmax =
      (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val)
    (hBT_out : sBT.output = st.output)
    (hwinBT : ∀ pos, i_p ≤ pos → pos < we_p → ∀ (hpos : pos < T.length),
      sBT.scratch (pos % ahoWinCap (trieEdgeCount D)) = (T[pos]'hpos).val)
    (hBT_ck : ∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max →
      i_max / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
      sBT.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
        (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
          (isNode_longestNodeSuffix D _)).val)
    (hnode : ¬ IsNode D (istr D v ++ [T[i]'hi_lt_T]))
    (hevNext : evalExpr w enc (ahoScratchWords (trieEdgeCount D)) sN.scratch (T.map Fin.val) sN.env
      (.var regAhoNext) = some (0, 1))
    (hp0 : p.val ≠ 0)
    (hevP0 : evalExpr w enc (ahoScratchWords (trieEdgeCount D)) sBT.scratch (T.map Fin.val) sBT.env
      (.eq (.var regAhoP) (.const 0)) = some (0, 3))
    (hk_p : i_p - (istr D p).length = i - (istr D v).length)
    (hA_B_full : ∀ (x : ℕ), x ≤ (i_max - winEnd₁) + d →
      kdensePotB O * x + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤
      kdensePotB O * (i_max - winEnd) + d * kdensePotB O)
    (hd_cost : d * ahoBacktrackIterBound O + d * kdensePotI O + d * kdensePotB O ≤
      (t - 1) * (ahoBacktrackIterBound O + kdensePotI O + kdensePotB O)) :
    ∃ st' tStep,
      ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) st
        (kdenseAhoBody O) st' tStep ∧
      KDenseLoopInv D T env₀ st' ∧
      kdensePot O t D T st' < kdensePot O t D T st ∧
      3 + tStep + 1 + kdensePot O t D T st' ≤ kdensePot O t D T st := by
  let m1 := trieEdgeCount D + 1
  let B := ahoBlockB (trieEdgeCount D)
  let winCap := ahoWinCap (trieEdgeCount D)
  let ckptCap := ahoCkptCap (trieEdgeCount D)
  let S_work := ahoScratchWords (trieEdgeCount D)
  let text := T.map Fin.val
  have hp_w : p.val < 2 ^ w := by have := p.isLt; omega
  have hp_pos : 0 < p.val := Nat.pos_of_ne_zero hp0
  have hp_str_ne : istr D p ≠ [] := fun hnil =>
    hp0 (congrArg Fin.val (istr_injective D (hnil.trans (istr_zero D).symm)))
  let f : Fin m1 := (failureTree D).parent p
  have hf_str : istr D f = failure D (istr D p) := by
    dsimp only [f]; rw [failureTree_parent, istr_num]
  have hf_lt : (istr D f).length < (istr D p).length := by
    rw [hf_str]; exact length_failure_lt D hp_str_ne
  have hf_suf : istr D f <:+ T.take i_p := by
    rw [hf_str]; exact (failure_suffix D (istr D p)).trans hp_suf
  obtain ⟨tL, htL⟩ := (hSpec sBT.scratch (Function.update sBT.env regAhoArg1 p.val)
    (update_agree_outer hBT_agree (by decide))).2.2.2.1 p hpW hp_pos (by simp)
  have htL_le : tL ≤ O.eLink.stepBound := evalExpr_steps_le htL
  have hcallL : evalExpr w enc S_work sBT.scratch text sBT.env
      (callAho1 O.eLink (.var regAhoP)) = some (f.val, 1 + tL + 1) :=
    evalExpr_letIn (eval_var_of_eq hP_BT hp_w) htL
  let sF : RamState := { sBT with env := Function.update sBT.env regAhoV f.val }
  have hsF : ExecStmt w enc S_work text sBT
      (.assign regAhoV (callAho1 O.eLink (.var regAhoP))) sF (1 + tL + 1 + 1) :=
    .assign sBT regAhoV _ f.val _ hcallL
  have hopt_f : (longestNodeSuffix D (T.take (i_max + 1))).length ≤
      i_max + 1 - (i_p - (istr D f).length) := by
    have h1 := kdense_step_failure_bound D T (hi_we.trans hwe_im) him_lt_T hv_suf
      hp_pre hp_str_ne hnode hopt'
    have hip_def : i_p = i - ((istr D v).length - (istr D p).length) := by omega
    rw [hf_str, hip_def]; exact h1
  have hsF_V : sF.env regAhoV = f.val := by simp [sF]
  have hsF_I : sF.env regAhoI = i_p := by
    simp only [sF, Function.update_of_ne (by decide : regAhoI ≠ regAhoV)]; exact hI_BT
  have hsF_Im : sF.env regAhoImax = i_max := by
    simp only [sF, Function.update_of_ne (by decide : regAhoImax ≠ regAhoV)]; exact hBT_Im
  have hsF_WE : sF.env regAhoWinEnd = we_p := by
    simp only [sF, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoV)]; exact hWE_BT
  have hp_len_ip : (istr D p).length ≤ i_p := by
    have := hp_suf.length_le; rw [List.length_take, min_eq_left (by omega)] at this; exact this
  have hInvF : KDenseLoopInv D T env₀ sF :=
    ⟨update_agree_outer hBT_agree (by decide),
      by simp only [sF, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoV)]; exact hBT_M1,
      by simp only [sF, Function.update_of_ne (by decide : regAhoLenT ≠ regAhoV)]; exact hBT_Len,
      by simp only [sF, Function.update_of_ne (by decide : regAhoB ≠ regAhoV)]; exact hBT_B,
      by simp only [sF, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoV)]; exact hBT_Win,
      by simp only [sF, Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoV)]; exact hBT_Ck,
      f, i_p, i_max, we_p, hsF_V, hsF_I, hsF_Im, hsF_WE,
      by simp only [sF, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoV)]; exact hBT_Vmax,
      hip_we, hwep_le.trans hwe1_im, him_T, hwep_wid, fun _ => him_lt_T, fun h => by omega,
      hf_suf, fun _ => hopt_f, fun j hj => by have := hj_depth j hj; omega,
      hBT_out.trans hout, hwinBT, hBT_ck⟩
  have hstep_full : ExecStmt w enc S_work text st (kdenseAhoBody O) sF
      (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
        (3 + (1 + tL + 1 + 1) + 1)) + 1)))) :=
    .seq hsR (.seq hsC (.seq hsN (.iteFalse hevNext (.seq hsBT (.iteFalse hevP0 hsF)))))
  have hpot_drop : 3 +
      (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
        (3 + (1 + tL + 1 + 1) + 1)) + 1)))) + 1 +
      kdensePot O t D T sF ≤ kdensePot O t D T st := by
    rw [kdensePot_eq O t D T sF f hsF_V, kdensePot_eq O t D T st v hv_eq,
      hsF_I, hsF_Im, hsF_WE, hi_eq, him_eq, hwe_eq]
    have houtF : sF.output = st.output := hBT_out
    rw [houtF]
    have hmul_k : kdensePotK O t * (T.length - (i_p - (istr D f).length)) + kdensePotK O t ≤
        kdensePotK O t * (T.length - (i - (istr D v).length)) := by
      have h1 : (T.length - (i_p - (istr D f).length)) + 1 ≤
          T.length - (i - (istr D v).length) := by omega
      calc kdensePotK O t * (T.length - (i_p - (istr D f).length)) + kdensePotK O t
          = kdensePotK O t * ((T.length - (i_p - (istr D f).length)) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
        _ ≤ kdensePotK O t * (T.length - (i - (istr D v).length)) := Nat.mul_le_mul_left _ h1
    have hmul_i : kdensePotI O * (T.length - i_p) ≤
        kdensePotI O * (T.length - i) + d * kdensePotI O := by
      rw [nat_sub_eq_add_sub hip_eq.symm hi_lt_T.le, Nat.mul_add, Nat.mul_comm _ d]
    have hsub_le : i_max - we_p ≤ (i_max - winEnd₁) + d := by
      have h2 : i_max - we_p = (i_max - winEnd₁) + (winEnd₁ - we_p) :=
        nat_sub_eq_add_sub (Nat.add_sub_of_le hwep_le).symm hwe1_im
      rw [h2]; exact Nat.add_le_add_left hwep_sub _
    have hmul_b := hA_B_full (i_max - we_p) hsub_le
    exact pot_drop_link htR_le htC_le htTr_le htBT_le htL_le hmul_k hmul_i hmul_b hd_cost rfl
  exact ⟨sF, _, hstep_full, hInvF,
    lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) hpot_drop, hpot_drop⟩

private theorem kdenseAho_step_backtrack {O : KDenseOracle} {w σ t : ℕ} {enc : List Bool}
    {env₀ : ℕ → ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {W : Finset (Fin (trieEdgeCount D + 1))} (ht : 1 ≤ t) (hW : IsTDense D t W)
    (hSpec : KDenseOracleSpec O w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D W)
    (hw1 : 1 ≤ w)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (hw_σm : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    {st sR sC sN : RamState} {tR tC tTr winEnd₁ Δ : ℕ}
    {v : Fin (trieEdgeCount D + 1)} {i i_max winEnd : ℕ}
    (hv_eq : st.env regAhoV = v.val) (hi_eq : st.env regAhoI = i)
    (him_eq : st.env regAhoImax = i_max) (hwe_eq : st.env regAhoWinEnd = winEnd)
    (hi_we : i ≤ winEnd) (hwe_im : winEnd ≤ i_max) (him_T : i_max ≤ T.length)
    (hi_lt_T : i < T.length) (him_lt_T : i_max < T.length)
    (hv_suf : istr D v <:+ T.take i)
    (hopt' : (longestNodeSuffix D (T.take (i_max + 1))).length ≤
      i_max + 1 - (i - (istr D v).length))
    (hj_depth : ∀ j ≤ i_max, j - (longestNodeSuffix D (T.take j)).length ≤ i - (istr D v).length)
    (hout : st.output = occurrencesAsNums D (T.take i_max))
    (hsR : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) st
      (.ite (.eq (.var regAhoI) (.var regAhoWinEnd))
        (.ite (.lt (.var regAhoI) (.var regAhoImax)) (ahoRestoreStmt O) .skip) .skip) sR tR)
    (hsC : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sR
      (.ite (.lt (.var regAhoI) (.var regAhoImax))
        (.assign regAhoCh (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))))
        (.assign regAhoCh (.readText (.var regAhoI)))) sC tC)
    (hsN : ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) sC
      (.assign regAhoNext (callAho2 O.eTrans (.var regAhoV) (.var regAhoCh)))
      sN (1 + (1 + tTr + 1) + 1 + 1))
    (htR_le : tR ≤ 12 + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O))
    (htC_le : tC ≤ 12) (htTr_le : tTr ≤ O.eTrans.stepBound)
    (hi_we1 : i ≤ winEnd₁) (hwe1_eq : winEnd₁ = winEnd + Δ) (hwe1_im : winEnd₁ ≤ i_max)
    (hi_lt_we1 : i < i_max → i < winEnd₁)
    (hwin1_wid : winEnd₁ - i ≤ 2 * ahoBlockB (trieEdgeCount D))
    (hwin1_ok : ∀ pos, i ≤ pos → pos < winEnd₁ → ∀ (hpos : pos < T.length),
      sR.scratch (pos % ahoWinCap (trieEdgeCount D)) = (T[pos]'hpos).val)
    (hckpt1_ok : ∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max →
      i_max / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
      sR.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
        (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
          (isNode_longestNodeSuffix D _)).val)
    (houtN : sN.output = st.output) (hscrN : sN.scratch = sR.scratch)
    (hsN_agree : ∀ r, r < 230 ∨ 260 ≤ r → sN.env r = env₀ r)
    (hsN_M1 : sN.env regAhoM1 = trieEdgeCount D + 1) (hsN_Len : sN.env regAhoLenT = T.length)
    (hsN_B : sN.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hsN_Win : sN.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hsN_Ck : sN.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    (hsN_V : sN.env regAhoV = v.val) (hsN_I : sN.env regAhoI = i)
    (hsN_Im : sN.env regAhoImax = i_max) (hsN_WE : sN.env regAhoWinEnd = winEnd₁)
    (hsN_Vmax : sN.env regAhoVmax =
      (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val)
    (hnode : ¬ IsNode D (istr D v ++ [T[i]'hi_lt_T]))
    (hevNext : evalExpr w enc (ahoScratchWords (trieEdgeCount D)) sN.scratch (T.map Fin.val)
      sN.env (.var regAhoNext) = some (0, 1)) :
    ∃ st' tStep,
      ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val)
        st (kdenseAhoBody O) st' tStep ∧
      KDenseLoopInv D T env₀ st' ∧
      kdensePot O t D T st' < kdensePot O t D T st ∧
      3 + tStep + 1 + kdensePot O t D T st' ≤ kdensePot O t D T st := by
  let m1 := trieEdgeCount D + 1
  let B := ahoBlockB (trieEdgeCount D)
  let winCap := ahoWinCap (trieEdgeCount D)
  let ckptCap := ahoCkptCap (trieEdgeCount D)
  let S_work := ahoScratchWords (trieEdgeCount D)
  let text := T.map Fin.val
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨sBT, tBT, p, i_p, we_p, d, hsBT, hpW, hp_pre, hd_eq, hd_le, hip_eq, hd_pos,
    hip_we, hwep_le, hwep_sub, hwep_wid, hp_suf, houtBT, hP_BT, hI_BT, hWE_BT, henvBT,
    hscrBT, hwinBT, htBT_le⟩ :=
    exec_ahoBacktrackStmt hSpec ht hW hw1 hsN_agree rfl hsN_M1 hsN_B hsN_Win
      hsN_V hsN_I hsN_WE hi_we1 hwe1_im him_T hwin1_wid hv_suf (hscrN ▸ hwin1_ok) hw_bd hw_σm
  have hBT_agree : ∀ r, r < 230 ∨ 260 ≤ r → sBT.env r = env₀ r := fun r hr => by
    rw [henvBT r (fun h => by subst h; revert hr; decide) (fun h => by subst h; revert hr; decide)
      (fun h => by subst h; revert hr; decide) (fun h => by subst h; revert hr; decide)
      (fun h => by subst h; revert hr; decide)]
    exact hsN_agree r hr
  have hBT_M1 : sBT.env regAhoM1 = m1 :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_M1
  have hBT_Len : sBT.env regAhoLenT = T.length :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_Len
  have hBT_B : sBT.env regAhoB = B :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_B
  have hBT_Win : sBT.env regAhoWinCap = winCap :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_Win
  have hBT_Ck : sBT.env regAhoCkptCap = ckptCap :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_Ck
  have hBT_Im : sBT.env regAhoImax = i_max :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_Im
  have hBT_Vmax : sBT.env regAhoVmax =
      (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val :=
    (henvBT _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsN_Vmax
  have hBT_out : sBT.output = st.output := houtBT.trans houtN
  have hBT_ck : ∀ q : ℕ, q * B ≤ i_max → i_max / B < q + ckptCap →
      sBT.scratch (winCap + q % ckptCap) =
        (num D (longestNodeSuffix D (T.take (q * B))) (isNode_longestNodeSuffix D _)).val :=
    fun q hq1 hq2 => by rw [hscrBT _ (Nat.le_add_right _ _), hscrN]; exact hckpt1_ok q hq1 hq2
  have hp_w : p.val < 2 ^ w := by have := p.isLt; omega
  have hevP0 : evalExpr w enc S_work sBT.scratch text sBT.env
      (.eq (.var regAhoP) (.const 0)) = some (if p.val = 0 then 1 else 0, 3) :=
    evalExpr_eq hw1 (eval_var_of_eq hP_BT hp_w) (evalExpr_const h0_w)
  have hstrict := kdense_strict_of_no_trans D T (hi_we.trans hwe_im) him_lt_T hv_suf hnode hopt'
  have hk_p : i_p - (istr D p).length = i - (istr D v).length := by
    have := hp_pre.length_le; omega
  have hA_B_full : ∀ (x : ℕ), x ≤ (i_max - winEnd₁) + d →
      kdensePotB O * x + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤
      kdensePotB O * (i_max - winEnd) + d * kdensePotB O := fun x hx => by
    have h2 : i_max - winEnd = (i_max - winEnd₁) + Δ := by omega
    have h3 : kdensePotB O * x ≤ kdensePotB O * (i_max - winEnd₁) + d * kdensePotB O := by
      calc kdensePotB O * x ≤ kdensePotB O * ((i_max - winEnd₁) + d) :=
            Nat.mul_le_mul_left _ hx
        _ = kdensePotB O * (i_max - winEnd₁) + d * kdensePotB O := by
            rw [Nat.mul_add, Nat.mul_comm _ d]
    have h4 : Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤ kdensePotB O * Δ := by
      change Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) ≤
        (ahoRestoreBaseBound + ahoRestoreIterBound O + 1) * Δ
      rw [Nat.mul_comm _ Δ]; exact Nat.mul_le_mul_left Δ (Nat.le_succ _)
    calc kdensePotB O * x + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O)
        ≤ (kdensePotB O * (i_max - winEnd₁) + d * kdensePotB O) + kdensePotB O * Δ :=
          Nat.add_le_add h3 h4
      _ = kdensePotB O * ((i_max - winEnd₁) + Δ) + d * kdensePotB O := by ring
      _ = kdensePotB O * (i_max - winEnd) + d * kdensePotB O := by rw [← h2]
  have hd_cost : d * ahoBacktrackIterBound O + d * kdensePotI O + d * kdensePotB O ≤
      (t - 1) * (ahoBacktrackIterBound O + kdensePotI O + kdensePotB O) := by
    have heq : d * ahoBacktrackIterBound O + d * kdensePotI O + d * kdensePotB O =
        d * (ahoBacktrackIterBound O + kdensePotI O + kdensePotB O) := by ring
    rw [heq]; exact Nat.mul_le_mul_right _ hd_le
  by_cases hp0 : p.val = 0
  · -- Root skip (`p = 0`)
    have hp_zero : p = 0 := Fin.ext hp0
    have hplen0 : (istr D p).length = 0 := by rw [hp_zero, istr_zero, List.length_nil]
    simp only [hp0, ↓reduceIte] at hevP0
    have hR2_wrap : ∃ sR2 : RamState,
        (∀ (cont : RamStmt) (sEnd : RamState) (tc : ℕ),
          ExecStmt w enc S_work text sR2 cont sEnd tc →
          ExecStmt w enc S_work text sBT
            (.seq (.assign regAhoV (.const 0))
            (.seq (.assign regAhoI (eAdd (.var regAhoI) (.const 1))) cont)) sEnd (2 + (4 + tc))) ∧
        sR2.env regAhoImax = i_max ∧ sR2.env regAhoI = i_p + 1 ∧ sR2.env regAhoV = 0 ∧
        sR2.env regAhoM1 = m1 ∧ sR2.env regAhoLenT = T.length ∧ sR2.env regAhoB = B ∧
        sR2.env regAhoWinCap = winCap ∧ sR2.env regAhoCkptCap = ckptCap ∧
        sR2.env regAhoWinEnd = we_p ∧
        sR2.env regAhoVmax =
          (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val ∧
        (∀ r, r < 230 ∨ 260 ≤ r → sR2.env r = env₀ r) ∧
        sR2.output = st.output ∧ sR2.scratch = sBT.scratch := by
      let sR1 : RamState := { sBT with env := Function.update sBT.env regAhoV 0 }
      have hsR1 : ExecStmt w enc S_work text sBT (.assign regAhoV (.const 0)) sR1 2 :=
        .assign sBT regAhoV (.const 0) 0 1 (evalExpr_const h0_w)
      have hsR1_I : sR1.env regAhoI = i_p := by
        simp only [sR1, Function.update_of_ne (by decide : regAhoI ≠ regAhoV)]; exact hI_BT
      let sR2 : RamState := { sR1 with env := Function.update sR1.env regAhoI (i_p + 1) }
      have hsR2 : ExecStmt w enc S_work text sR1
          (.assign regAhoI (eAdd (.var regAhoI) (.const 1))) sR2 4 :=
        .assign sR1 regAhoI _ (i_p + 1) 3
          (evalExpr_eAdd (eval_var_of_eq hsR1_I (by omega)) (evalExpr_const h1_w) (by omega))
      refine ⟨sR2, fun cont sEnd tc hcont => .seq hsR1 (.seq hsR2 hcont),
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoImax ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoImax ≠ regAhoV)]; exact hBT_Im,
        by simp [sR2],
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoV ≠ regAhoI),
          Function.update_self],
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoM1 ≠ regAhoV)]; exact hBT_M1,
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoLenT ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoLenT ≠ regAhoV)]; exact hBT_Len,
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoB ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoB ≠ regAhoV)]; exact hBT_B,
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoV)]; exact hBT_Win,
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoV)]; exact hBT_Ck,
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoV)]; exact hWE_BT,
        by simp only [sR2, sR1, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoI),
          Function.update_of_ne (by decide : regAhoVmax ≠ regAhoV)]; exact hBT_Vmax,
        update_agree_outer (update_agree_outer hBT_agree (by decide))
          (by decide), hBT_out, rfl⟩
    obtain ⟨sR2, hsR12_assoc, hsR2_im, hsR2_I, hsR2_V, hsR2_M1, hsR2_Len, hsR2_B, hsR2_Win, hsR2_Ck,
      hsR2_WE, hsR2_Vmax, hsR2_agree, hsR2_out, hsR2_scr⟩ := hR2_wrap
    have hevFrR : evalExpr w enc S_work sR2.scratch text sR2.env
        (.lt (.var regAhoImax) (.var regAhoI)) =
        some (if i_max < i_p + 1 then 1 else 0, 3) :=
      evalExpr_lt hw1 (eval_var_of_eq hsR2_im (by omega)) (eval_var_of_eq hsR2_I (by omega))
    by_cases hfr : i_max < i_p + 1
    · -- Frontier root skip (`d = 0`, `i_p = i = i_max`)
      have hd0 : d = 0 := by omega
      have hip_im : i_p = i_max := by omega
      simp only [hfr, ↓reduceIte] at hevFrR
      have hlong0 : istr D (0 : Fin m1) = longestNodeSuffix D (T.take (i_max + 1)) := by
        rw [istr_zero]
        have hlen_lt : (longestNodeSuffix D (T.take (i_max + 1))).length < 1 := by omega
        exact (List.eq_nil_of_length_eq_zero (by omega)).symm
      obtain ⟨sF, tF, htF, hagreeF, hM1F, hLenF, hBF, hWinF, hCkF, hVF, hIF, hImF,
        hVmaxF, hWEF, houtF, hckF, htF_le⟩ :=
        exec_ahoFrontierStmt hSpec hw1 false hsR2_agree rfl hsR2_M1 hsR2_Len hsR2_B hsR2_Win hsR2_Ck
          him_lt_T (hip_im ▸ hsR2_I) hsR2_V hlong0 (fun _ => rfl) (hsR2_out.trans hout)
          (hsR2_scr ▸ hBT_ck) hw_bd
      have hInvF : KDenseLoopInv D T env₀ sF := by
        refine ⟨hagreeF, hM1F, hLenF, hBF, hWinF, hCkF, 0, i_max + 1, i_max + 1, i_max + 1,
          hVF, hIF, hImF, hWEF, ?_, le_rfl, le_rfl, him_lt_T, by omega, fun h => h, ?_,
          by rw [istr_zero]; exact List.nil_suffix, ?_, ?_, houtF, fun _ h1 h2 _ => by omega, hckF⟩
        · rw [hVmaxF]; exact congrArg Fin.val (istr_injective D (by rw [hlong0, istr_num]))
        · intro hdone; exact ⟨hdone, by rw [hlong0, hdone, List.take_length]⟩
        · intro hlt2
          have h1 := kdense_opt_at_frontier D T hlt2
          rw [← hlong0, istr_zero, List.length_nil] at h1
          rw [istr_zero, List.length_nil]; omega
        · intro j hj
          by_cases hjeq : j = i_max + 1
          · subst hjeq; rw [← hlong0, istr_zero, List.length_nil]
          · have h1 := hj_depth j (Nat.le_of_lt_succ (lt_of_le_of_ne hj hjeq))
            rw [istr_zero, List.length_nil, Nat.sub_zero]
            exact h1.trans (Nat.le_succ_of_le (by rw [← hk_p, hplen0, Nat.sub_zero, hip_im]))
      have hstep_full : ExecStmt w enc S_work text st (kdenseAhoBody O) sF
          (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
            (3 + (2 + (4 + (3 + tF + 1))) + 1)) + 1)))) :=
        .seq hsR (.seq hsC (.seq hsN (.iteFalse hevNext (.seq hsBT
          (.iteTrue hevP0 (by decide)
            (hsR12_assoc _ _ _ (.iteTrue hevFrR (by decide) htF)))))))
      have hout_same : sF.output.length = st.output.length := by
        rw [houtF, hout, List.take_succ_eq_append_getElem him_lt_T,
          occurrencesAsNums_append_singleton, List.length_append, List.length_map]
        have h0_num : num D (longestNodeSuffix D (T.take i_max ++ [T[i_max]'him_lt_T]))
            (isNode_longestNodeSuffix D _) = 0 := by
          apply istr_injective D
          rw [istr_num, ← List.take_succ_eq_append_getElem him_lt_T, ← hlong0]
        rw [h0_num, reportChain_zero, List.length_nil, Nat.add_zero]
      have hpot_drop : 3 +
          (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
            (3 + (2 + (4 + (3 + tF + 1))) + 1)) + 1)))) + 1 +
          kdensePot O t D T sF ≤ kdensePot O t D T st := by
        rw [kdensePot_eq O t D T sF 0 hVF, kdensePot_eq O t D T st v hv_eq,
          hIF, hImF, hWEF, hi_eq, him_eq, hwe_eq, hout_same, istr_zero, List.length_nil,
          Nat.sub_zero, Nat.sub_self, Nat.mul_zero]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at htF_le
        have hi_eq_im : i = i_max := by rw [← hip_eq, hd0, Nat.add_zero, hip_im]
        have hwe1_eq_im : winEnd₁ = i_max :=
          le_antisymm hwe1_im (le_trans (hi_eq_im ▸ hi_we) (hwe1_eq ▸ Nat.le_add_right _ _))
        have hΔ_eq : i_max - winEnd = Δ := nat_sub_eq_of_add_eq (hwe1_eq_im.symm.trans hwe1_eq)
        rw [hΔ_eq]
        have hA_B : Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) + Δ ≤ kdensePotB O * Δ := by
          change Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) + Δ ≤
            (ahoRestoreBaseBound + ahoRestoreIterBound O + 1) * Δ
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Δ]
        have hkv_eq : i - (istr D v).length = i_max := by
          rw [← hk_p, hplen0, Nat.sub_zero, hip_im]
        have hmul_k : kdensePotK O t * (T.length - (i_max + 1)) + kdensePotK O t =
            kdensePotK O t * (T.length - (i - (istr D v).length)) := by
          have hs := nat_sub_eq_add_sub (rfl : i_max + 1 = i_max + 1) him_lt_T
          rw [hkv_eq, hs, Nat.mul_add, Nat.mul_one]
        have hmul_i : kdensePotI O * (T.length - (i_max + 1)) ≤ kdensePotI O * (T.length - i) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hi_eq_im ▸ Nat.le_succ i_max) _)
        rw [hd0, Nat.zero_mul, Nat.zero_add] at htBT_le
        exact pot_drop_root_frontier htR_le htC_le htTr_le htBT_le htF_le hA_B hmul_k hmul_i rfl
      exact ⟨sF, _, hstep_full, hInvF,
        lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) hpot_drop, hpot_drop⟩
    · -- Non-frontier root skip (`i_p + 1 ≤ i_max`)
      simp only [hfr, ↓reduceIte] at hevFrR
      have hip_lt_we : i_p < we_p := by
        by_cases hd0 : d = 0
        · have : we_p = winEnd₁ := by omega
          have : i < i_max := by omega
          have := hi_lt_we1 this; omega
        · exact hd_pos (Nat.pos_of_ne_zero hd0)
      have hInvR2 : KDenseLoopInv D T env₀ sR2 :=
        ⟨hsR2_agree, hsR2_M1, hsR2_Len, hsR2_B, hsR2_Win, hsR2_Ck, 0, i_p + 1, i_max, we_p,
          hsR2_V, hsR2_I, hsR2_im, hsR2_WE, hsR2_Vmax, by omega, hwep_le.trans hwe1_im, him_T,
          by omega, fun _ => him_lt_T, fun h => by omega, by rw [istr_zero]; exact List.nil_suffix,
          fun _ => by rw [istr_zero, List.length_nil]; omega,
          fun j hj => by have := hj_depth j hj; rw [istr_zero, List.length_nil]; omega,
          hsR2_out.trans hout, fun pos hp1 hp2 hT => hsR2_scr ▸ hwinBT pos (by omega) hp2 hT,
          hsR2_scr ▸ hBT_ck⟩
      have hstep_full : ExecStmt w enc S_work text st (kdenseAhoBody O) sR2
          (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
            (3 + (2 + (4 + (3 + 1 + 1))) + 1)) + 1)))) :=
        .seq hsR (.seq hsC (.seq hsN (.iteFalse hevNext (.seq hsBT
          (.iteTrue hevP0 (by decide)
            (hsR12_assoc _ _ _ (.iteFalse hevFrR (.skip sR2))))))))
      have hpot_drop : 3 +
          (tR + (tC + ((1 + (1 + tTr + 1) + 1 + 1) + (1 + (tBT +
            (3 + (2 + (4 + (3 + 1 + 1))) + 1)) + 1)))) + 1 +
          kdensePot O t D T sR2 ≤ kdensePot O t D T st := by
        rw [kdensePot_eq O t D T sR2 0 hsR2_V, kdensePot_eq O t D T st v hv_eq,
          hsR2_I, hsR2_im, hsR2_WE, hi_eq, him_eq, hwe_eq, hsR2_out, istr_zero, List.length_nil,
          Nat.sub_zero]
        have hkv_eq : i - (istr D v).length = i_p := by rw [← hk_p, hplen0, Nat.sub_zero]
        have hmul_k : kdensePotK O t * (T.length - (i_p + 1)) + kdensePotK O t =
            kdensePotK O t * (T.length - (i - (istr D v).length)) := by
          rw [hkv_eq, nat_sub_eq_add_sub rfl (by omega : i_p + 1 ≤ T.length),
            Nat.mul_add, Nat.mul_one]
        have hmul_i : kdensePotI O * (T.length - (i_p + 1)) ≤
            kdensePotI O * (T.length - i) + d * kdensePotI O := by
          have h1 : T.length - (i_p + 1) ≤ (T.length - i) + d := by
            have := nat_sub_eq_add_sub hip_eq.symm (hi_lt_T.le)
            exact (Nat.sub_le_sub_left (Nat.le_succ i_p) _).trans_eq this
          calc kdensePotI O * (T.length - (i_p + 1)) ≤ kdensePotI O * ((T.length - i) + d) :=
                Nat.mul_le_mul_left _ h1
            _ = kdensePotI O * (T.length - i) + d * kdensePotI O := by
                rw [Nat.mul_add, Nat.mul_comm _ d]
        have hsub_le : i_max - we_p ≤ (i_max - winEnd₁) + d := by
          have h2 : i_max - we_p = (i_max - winEnd₁) + (winEnd₁ - we_p) :=
            nat_sub_eq_add_sub (Nat.add_sub_of_le hwep_le).symm hwe1_im
          rw [h2]; exact Nat.add_le_add_left hwep_sub _
        have hmul_b := hA_B_full (i_max - we_p) hsub_le
        exact pot_drop_root_nonfrontier htR_le htC_le htTr_le htBT_le
          hmul_k hmul_i hmul_b hd_cost rfl
      exact ⟨sR2, _, hstep_full, hInvR2,
        lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) hpot_drop, hpot_drop⟩
  · -- Failure link jump (`p ≠ 0`, `p ∈ W`)
    simp only [hp0, ↓reduceIte] at hevP0
    exact kdenseAho_step_link D T hSpec hw_bd hv_eq hi_eq him_eq hwe_eq hi_we hwe_im him_T
      hi_lt_T him_lt_T hv_suf hopt' hj_depth hout hsR hsC hsN hsBT htR_le htC_le htTr_le htBT_le
      hwe1_im hpW hp_pre hd_eq hip_eq hip_we hwep_le hwep_sub hwep_wid hp_suf hP_BT hI_BT hWE_BT
      hBT_agree hBT_M1 hBT_Len hBT_B hBT_Win hBT_Ck hBT_Im hBT_Vmax hBT_out hwinBT hBT_ck hnode
      hevNext hp0 hevP0 hk_p hA_B_full hd_cost

private theorem kdenseAho_step {O : KDenseOracle} {w σ t : ℕ} {enc : List Bool}
    {env₀ : ℕ → ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {W : Finset (Fin (trieEdgeCount D + 1))} (ht : 1 ≤ t) (hW : IsTDense D t W)
    (hSpec : KDenseOracleSpec O w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D W)
    (hw1 : 1 ≤ w)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (hw_σm : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (st : RamState) (hst : KDenseLoopInv D T env₀ st) :
    ∃ condVal tCond,
      evalExpr w enc (ahoScratchWords (trieEdgeCount D)) st.scratch (T.map Fin.val) st.env
        (.lt (.var regAhoI) (.var regAhoLenT)) = some (condVal, tCond) ∧
      (condVal = 0 → tCond + 1 ≤ kdensePot O t D T st) ∧
      (condVal ≠ 0 → ∃ st' tStep,
        ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val)
          st (kdenseAhoBody O) st' tStep ∧
        KDenseLoopInv D T env₀ st' ∧
        kdensePot O t D T st' < kdensePot O t D T st ∧
        tCond + tStep + 1 + kdensePot O t D T st' ≤ kdensePot O t D T st) := by
  let m := trieEdgeCount D
  let m1 := m + 1
  let B := ahoBlockB m
  let winCap := ahoWinCap m
  let ckptCap := ahoCkptCap m
  let S_work := ahoScratchWords m
  let text := T.map Fin.val
  have hWin_w : winCap < 2 ^ w := by
    have := ahoBlockB_le_succ m; dsimp only [winCap]; rw [ahoWinCap_eq]; omega
  rcases hst with ⟨hagree, hM1, hLen, hB, hWin, hCk, v, i, i_max, winEnd,
    hv_eq, hi_eq, him_eq, hwe_eq, hvmax_eq, hi_we, hwe_im, him_T, hwin_wid,
    hi_lt_im_T, hi_done, hv_suf, hopt, hj_depth, hout, hwin_ok, hckpt_ok⟩
  have hi_w : i < 2 ^ w := by omega
  have hlen_w : T.length < 2 ^ w := by omega
  have hevCond : evalExpr w enc S_work st.scratch text st.env
      (.lt (.var regAhoI) (.var regAhoLenT)) = some (if i < T.length then 1 else 0, 3) :=
    evalExpr_lt hw1 (eval_var_of_eq hi_eq hi_w) (eval_var_of_eq hLen hlen_w)
  refine ⟨if i < T.length then 1 else 0, 3, hevCond, fun _ => ?_, fun hnz => ?_⟩
  · dsimp only [kdensePot, kdensePotExit]; omega
  · have hi_lt_T : i < T.length := by by_contra h; simp [h] at hnz
    have him_lt_T : i_max < T.length := hi_lt_im_T hi_lt_T
    have hopt' := hopt him_lt_T
    -- Phase 1: Restore window if `i = winEnd < i_max`
    have hevEqWE : evalExpr w enc S_work st.scratch text st.env
        (.eq (.var regAhoI) (.var regAhoWinEnd)) = some (if i = winEnd then 1 else 0, 3) :=
      evalExpr_eq hw1 (eval_var_of_eq hi_eq hi_w) (eval_var_of_eq hwe_eq (by omega))
    have hphase1 : ∃ sR tR winEnd₁ Δ,
        ExecStmt w enc S_work text st
          (.ite (.eq (.var regAhoI) (.var regAhoWinEnd))
            (.ite (.lt (.var regAhoI) (.var regAhoImax)) (ahoRestoreStmt O) .skip) .skip)
          sR tR ∧
        (∀ r, r < 230 ∨ 260 ≤ r → sR.env r = env₀ r) ∧
        sR.env regAhoM1 = m1 ∧ sR.env regAhoLenT = T.length ∧
        sR.env regAhoB = B ∧ sR.env regAhoWinCap = winCap ∧ sR.env regAhoCkptCap = ckptCap ∧
        sR.env regAhoV = v.val ∧ sR.env regAhoI = i ∧ sR.env regAhoImax = i_max ∧
        sR.env regAhoVmax =
          (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val ∧
        sR.env regAhoWinEnd = winEnd₁ ∧ sR.output = st.output ∧
        i ≤ winEnd₁ ∧ winEnd₁ ≤ i_max ∧ (i < i_max → i < winEnd₁) ∧ winEnd₁ - i ≤ 2 * B ∧
        winEnd₁ = winEnd + Δ ∧
        (∀ pos, i ≤ pos → pos < winEnd₁ → ∀ (hpos : pos < T.length),
          sR.scratch (pos % winCap) = (T[pos]'hpos).val) ∧
        (∀ q : ℕ, q * B ≤ i_max → i_max / B < q + ckptCap →
          sR.scratch (winCap + q % ckptCap) =
            (num D (longestNodeSuffix D (T.take (q * B))) (isNode_longestNodeSuffix D _)).val) ∧
        tR ≤ 12 + Δ * (ahoRestoreBaseBound + ahoRestoreIterBound O) := by
      by_cases hEq : i = winEnd
      · simp only [hEq, ↓reduceIte] at hevEqWE
        have hevLtIm : evalExpr w enc S_work st.scratch text st.env
            (.lt (.var regAhoI) (.var regAhoImax)) = some (if i < i_max then 1 else 0, 3) :=
          evalExpr_lt hw1 (eval_var_of_eq hi_eq hi_w) (eval_var_of_eq him_eq (by omega))
        by_cases hLt : i < i_max
        · simp only [hLt, ↓reduceIte] at hevLtIm
          have him_sub_m : i_max - i ≤ m := by
            have h1 := hj_depth i_max le_rfl
            have h2 := istr_length_le_trieEdgeCount D
              (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _))
            rw [istr_num] at h2; omega
          obtain ⟨sR, tRest, htRest, hj_gt, hj_le, hj_sub, houtR, hweR, henvR, hscrR,
            hwinR, htRest_le⟩ :=
            exec_ahoRestoreStmt hSpec hw1 hagree rfl hM1 hB hWin hCk hi_eq him_eq hLt him_T
              hvmax_eq him_sub_m (fun j hj => by have := hj_depth j hj; omega) hckpt_ok
              hw_bd hw_σm
          let j := min i_max
            ((i / ahoBlockB (trieEdgeCount D) + 1) * ahoBlockB (trieEdgeCount D))
          have hj_sub_B : j - i ≤ B := hj_sub
          refine ⟨sR, 3 + (3 + tRest + 1) + 1, j, j - i,
            .iteTrue hevEqWE (by decide) (.iteTrue hevLtIm (by decide) htRest),
            fun r hr => by
              rw [henvR r (fun h => by subst h; revert hr; decide)
                (fun h => by subst h; revert hr; decide)
                (fun h => by subst h; revert hr; decide) (fun h => by subst h; revert hr; decide)
                (fun h => by subst h; revert hr; decide)]
              exact hagree r hr,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM1,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLen,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hWin,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCk,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               exact hv_eq,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               exact hi_eq,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               exact him_eq,
            by rw [henvR _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               exact hvmax_eq,
            hweR, houtR, hj_gt.le, hj_le, fun _ => hj_gt, by omega, by omega,
            fun pos h1 h2 _ => hwinR pos h1 h2,
            fun q hq1 hq2 => by rw [hscrR _ (Nat.le_add_right _ _)]; exact hckpt_ok q hq1 hq2,
            ?_⟩
          have hΔ : 1 ≤ j - i := by omega
          have hbmul : ahoRestoreBaseBound ≤ (j - i) * ahoRestoreBaseBound :=
            Nat.le_mul_of_pos_left _ hΔ
          have htRest_le' : tRest ≤ (j - i) * ahoRestoreIterBound O + ahoRestoreBaseBound :=
            htRest_le
          rw [Nat.mul_add]; omega
        · simp only [hLt, ↓reduceIte] at hevLtIm
          refine ⟨st, 3 + (3 + 1 + 1) + 1, winEnd, 0,
            .iteTrue hevEqWE (by decide) (.iteFalse hevLtIm (.skip st)),
            hagree, hM1, hLen, hB, hWin, hCk, hv_eq, hi_eq, him_eq, hvmax_eq, hwe_eq, rfl,
            hi_we, hwe_im, fun h => absurd h hLt, hwin_wid, by omega, hwin_ok, hckpt_ok, by omega⟩
      · simp only [hEq, ↓reduceIte] at hevEqWE
        refine ⟨st, 3 + 1 + 1, winEnd, 0, .iteFalse hevEqWE (.skip st),
          hagree, hM1, hLen, hB, hWin, hCk, hv_eq, hi_eq, him_eq, hvmax_eq, hwe_eq, rfl,
          hi_we, hwe_im, fun _ => by omega, hwin_wid, by omega, hwin_ok, hckpt_ok, by omega⟩
    obtain ⟨sR, tR, winEnd₁, Δ, hsR, hagreeR, hM1R, hLenR, hBR, hWinR, hCkR, hvR, hiR, himR,
      hvmaxR, hweR, houtR, hi_we1, hwe1_im, hi_lt_we1, hwin1_wid, hwe1_eq, hwin1_ok,
      hckpt1_ok, htR_le⟩ := hphase1
    -- Phase 2: Read character `ch := T[i]`
    let ch : Fin σ := T[i]'hi_lt_T
    have hch_w : ch.val < 2 ^ w := by
      have hσ_le : σ ≤ σ * (trieEdgeCount D + 1) :=
        Nat.le_mul_of_pos_right σ (by omega : 0 < trieEdgeCount D + 1)
      exact lt_of_lt_of_le (lt_of_lt_of_le ch.isLt hσ_le) (by omega)
    have hevLtR : evalExpr w enc S_work sR.scratch text sR.env
        (.lt (.var regAhoI) (.var regAhoImax)) = some (if i < i_max then 1 else 0, 3) :=
      evalExpr_lt hw1 (eval_var_of_eq hiR hi_w) (eval_var_of_eq himR (by omega))
    let sC : RamState := { sR with env := Function.update sR.env regAhoCh ch.val }
    have hphase2 : ∃ tC ≤ 12, ExecStmt w enc S_work text sR
        (.ite (.lt (.var regAhoI) (.var regAhoImax))
          (.assign regAhoCh (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))))
          (.assign regAhoCh (.readText (.var regAhoI)))) sC tC := by
      by_cases hlt : i < i_max
      · simp only [hlt, ↓reduceIte] at hevLtR
        have hi_lt_w1 : i < winEnd₁ := hi_lt_we1 hlt
        have hscr_ch : sR.scratch (i % winCap) = ch.val := hwin1_ok i le_rfl hi_lt_w1 hi_lt_T
        have hmod_S : i % winCap < S_work := by
          have h1 := Nat.mod_lt i (by dsimp only [winCap]; rw [ahoWinCap_eq]; omega : 0 < winCap)
          have h2 : winCap < S_work := by
            dsimp only [winCap, S_work]; rw [ahoWinCap_eq, ahoScratchWords_eq]; omega
          omega
        have hevRd : evalExpr w enc S_work sR.scratch text sR.env
            (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))) = some (ch.val, 4) := by
          have h : evalExpr w enc S_work sR.scratch text sR.env
              (.readScratch (eMod (.var regAhoI) (.var regAhoWinCap))) =
              some (sR.scratch (i % winCap), 4) :=
            evalExpr_readScratch
              (evalExpr_eMod (eval_var_of_eq hiR hi_w) (eval_var_of_eq hWinR hWin_w))
              hmod_S (hscr_ch ▸ hch_w)
          rwa [hscr_ch] at h
        exact ⟨3 + 5 + 1, by decide, .iteTrue hevLtR (by decide)
          (.assign sR regAhoCh _ ch.val 4 hevRd)⟩
      · simp only [hlt, ↓reduceIte] at hevLtR
        have htext_len : i < text.length := by simp [text, hi_lt_T]
        have htext_get : text[i]'htext_len = ch.val := by simp [text, ch]
        have hevRd : evalExpr w enc S_work sR.scratch text sR.env
            (.readText (.var regAhoI)) = some (ch.val, 2) := by
          have h : evalExpr w enc S_work sR.scratch text sR.env
              (.readText (.var regAhoI)) = some (text[i]'htext_len, 2) :=
            evalExpr_readText (eval_var_of_eq hiR hi_w) htext_len (htext_get ▸ hch_w)
          rwa [htext_get] at h
        exact ⟨3 + 3 + 1, by decide, .iteFalse hevLtR (.assign sR regAhoCh _ ch.val 2 hevRd)⟩
    obtain ⟨tC, htC_le, hsC⟩ := hphase2
    -- Phase 3: Compute `next := trans(v, ch)`
    have hsC_agree : ∀ r, r < 230 ∨ 260 ≤ r → sC.env r = env₀ r :=
      update_agree_outer hagreeR (by decide)
    have hsC_v : sC.env regAhoV = v.val := by
      simp only [sC, Function.update_of_ne (by decide : regAhoV ≠ regAhoCh)]; exact hvR
    have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
    let nextIdx : Fin (σ * m1) := ⟨ch.val * m1 + v.val, by
      have h1 : (ch.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ ch.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; have := v.isLt; omega⟩
    let nextVal := partialRankVal (bitArrayB D) nextIdx
    obtain ⟨tTr, htTr⟩ := (hSpec sC.scratch
      (Function.update (Function.update sC.env regAhoArg1 v.val) regAhoArg2 ch.val)
      (update_agree_outer (update_agree_outer hsC_agree (by decide))
        (by decide))).1 v ch
      (by rw [Function.update_of_ne (by decide), Function.update_self]) (by simp)
    have htTr_le : tTr ≤ O.eTrans.stepBound := evalExpr_steps_le htTr
    have hcallTr : evalExpr w enc S_work sC.scratch text sC.env
        (callAho2 O.eTrans (.var regAhoV) (.var regAhoCh)) =
        some (nextVal, 1 + (1 + tTr + 1) + 1) :=
      evalExpr_letIn (eval_var_of_eq hsC_v hv_w)
        (evalExpr_letIn
          (eval_var_of_eq (by rw [Function.update_of_ne (by decide)]; simp [sC]) hch_w) htTr)
    let sN : RamState := { sC with env := Function.update sC.env regAhoNext nextVal }
    have hsN : ExecStmt w enc S_work text sC
        (.assign regAhoNext (callAho2 O.eTrans (.var regAhoV) (.var regAhoCh)))
        sN (1 + (1 + tTr + 1) + 1 + 1) :=
      .assign sC regAhoNext _ nextVal _ hcallTr
    have hnext_w : nextVal < 2 ^ w := evalExpr_val_lt hcallTr
    have hevNext : evalExpr w enc S_work sN.scratch text sN.env (.var regAhoNext) =
        some (nextVal, 1) := eval_var_of_eq (by simp [sN]) hnext_w
    have hpr_spec := partialRankVal_bitArrayB_trans D v ch
    have hsN_agree : ∀ r, r < 230 ∨ 260 ≤ r → sN.env r = env₀ r :=
      update_agree_outer hsC_agree (by decide)
    have hsN_M1 : sN.env regAhoM1 = m1 := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoCh)]; exact hM1R
    have hsN_Len : sN.env regAhoLenT = T.length := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoLenT ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoCh)]; exact hLenR
    have hsN_B : sN.env regAhoB = B := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoB ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoCh)]; exact hBR
    have hsN_Win : sN.env regAhoWinCap = winCap := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoCh)]; exact hWinR
    have hsN_Ck : sN.env regAhoCkptCap = ckptCap := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoCh)]; exact hCkR
    have hsN_I : sN.env regAhoI = i := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoI ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoI ≠ regAhoCh)]; exact hiR
    have hsN_Im : sN.env regAhoImax = i_max := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoImax ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoImax ≠ regAhoCh)]; exact himR
    have hsN_WE : sN.env regAhoWinEnd = winEnd₁ := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoCh)]; exact hweR
    have hsN_V : sN.env regAhoV = v.val := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoV ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoCh)]; exact hvR
    have hsN_Vmax : sN.env regAhoVmax =
        (num D (longestNodeSuffix D (T.take i_max)) (isNode_longestNodeSuffix D _)).val := by
      simp only [sN, sC, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoNext),
        Function.update_of_ne (by decide : regAhoVmax ≠ regAhoCh)]; exact hvmaxR
    by_cases hnode : IsNode D (istr D v ++ [ch])
    · obtain ⟨hnext_eq, hnext_pos⟩ := hpr_spec.1 hnode
      exact kdenseAho_step_trans D T hSpec hw1 hw_bd hv_eq hi_eq him_eq hwe_eq hi_we hwe_im him_T
        hi_lt_T him_lt_T hv_suf hopt' hj_depth hout hsR hsC hsN htR_le htC_le htTr_le hwe1_eq
        hwe1_im hi_lt_we1 hwin1_wid hwin1_ok hckpt1_ok houtR rfl hsN_agree hsN_M1 hsN_Len hsN_B
        hsN_Win hsN_Ck hsN_I hsN_Im hsN_WE hsN_Vmax hnode hevNext hnext_eq
        (by dsimp only [nextVal, nextIdx]; rw [hnext_eq]; exact hnext_pos)
    · have hnext0 : nextVal = 0 := hpr_spec.2 hnode
      rw [hnext0] at hevNext
      exact kdenseAho_step_backtrack D T ht hW hSpec hw1 hw_bd hw_σm hv_eq hi_eq him_eq hwe_eq
        hi_we hwe_im him_T hi_lt_T him_lt_T hv_suf hopt' hj_depth hout hsR hsC hsN htR_le htC_le
        htTr_le hi_we1 hwe1_eq hwe1_im hi_lt_we1 hwin1_wid hwin1_ok hckpt1_ok houtR rfl hsN_agree
        hsN_M1 hsN_Len hsN_B hsN_Win hsN_Ck hsN_V hsN_I hsN_Im hsN_WE hsN_Vmax hnode hevNext

/-! ## Main Lemma 7 execution theorems (`main.tex:252-304`) -/

/-- Explicit Word-RAM execution theorem for `kdenseAhoStmt O` (`main.tex:252-304`):
terminates at `v_T = num(longestNodeSuffix D T)`, emits `occurrencesAsNums D T`, uses
`3 * max 1 (Nat.sqrt m) + 5` scratch words, invokes `O.eLink` ONLY on `v ∈ W`, and runs in
`≤ ahoStepConst O * (t * T.length + (occurrences D T).length + 1)` Word-RAM steps. -/
theorem lemma_kdense_aho_explicit {O : KDenseOracle} {w : ℕ} {enc : List Bool}
    {env₀ : ℕ → ℕ} {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {t : ℕ} {W : Finset (Fin (trieEdgeCount D + 1))}
    (ht : 1 ≤ t) (hW : IsTDense D t W)
    (hSpec : KDenseOracleSpec O w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D W)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (hw_σm : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    {s₀ : RamState}
    (hagree₀ : ∀ r, r < 230 ∨ 260 ≤ r → s₀.env r = env₀ r)
    (hM1₀ : s₀.env regAhoM1 = trieEdgeCount D + 1)
    (hLen₀ : s₀.env regAhoLenT = T.length)
    (hB₀ : s₀.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hWin₀ : s₀.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hCkpt₀ : s₀.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    (hout₀ : s₀.output = []) :
    ∃ s' steps,
      ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val)
        s₀ (kdenseAhoStmt O) s' steps ∧
      s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
      s'.output = occurrencesAsNums D T ∧
      steps ≤ ahoStepConst O * (t * T.length + (occurrences D T).length + 1) := by
  let m := trieEdgeCount D
  let B := ahoBlockB m
  let winCap := ahoWinCap m
  let S_work := ahoScratchWords m
  let text := T.map Fin.val
  have hB_pos : 1 ≤ B := ahoBlockB_pos m
  have hB_le : B ≤ m + 1 := ahoBlockB_le_succ m
  have hw1 : 1 ≤ w := by
    by_contra h0
    have : w = 0 := by omega
    subst this; norm_num at hw_bd
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have hWin_w : winCap < 2 ^ w := by dsimp only [winCap]; rw [ahoWinCap_eq]; omega
  have hWin_S : winCap < S_work := by
    dsimp only [S_work, winCap]; rw [ahoScratchWords_eq, ahoWinCap_eq]; omega
  -- Initialization preamble (6 statements, 13 steps)
  let s1 : RamState := { s₀ with env := Function.update s₀.env regAhoV 0 }
  have hp1 : ExecStmt w enc S_work text s₀ (.assign regAhoV (.const 0)) s1 2 :=
    .assign s₀ regAhoV (.const 0) 0 1 (evalExpr_const h0_w)
  let s2 : RamState := { s1 with env := Function.update s1.env regAhoI 0 }
  have hp2 : ExecStmt w enc S_work text s1 (.assign regAhoI (.const 0)) s2 2 :=
    .assign s1 regAhoI (.const 0) 0 1 (evalExpr_const h0_w)
  let s3 : RamState := { s2 with env := Function.update s2.env regAhoImax 0 }
  have hp3 : ExecStmt w enc S_work text s2 (.assign regAhoImax (.const 0)) s3 2 :=
    .assign s2 regAhoImax (.const 0) 0 1 (evalExpr_const h0_w)
  let s4 : RamState := { s3 with env := Function.update s3.env regAhoVmax 0 }
  have hp4 : ExecStmt w enc S_work text s3 (.assign regAhoVmax (.const 0)) s4 2 :=
    .assign s3 regAhoVmax (.const 0) 0 1 (evalExpr_const h0_w)
  let s5 : RamState := { s4 with env := Function.update s4.env regAhoWinEnd 0 }
  have hp5 : ExecStmt w enc S_work text s4 (.assign regAhoWinEnd (.const 0)) s5 2 :=
    .assign s4 regAhoWinEnd (.const 0) 0 1 (evalExpr_const h0_w)
  have hs5_win : s5.env regAhoWinCap = winCap := by
    simp [s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoImax),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoI),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoV), hWin₀, winCap, m]
  let s6 : RamState := { s5 with scratch := Function.update s5.scratch winCap 0 }
  have hp6 : ExecStmt w enc S_work text s5 (.writeScratch (.var regAhoWinCap) (.const 0)) s6 3 :=
    .writeScratch s5 (.var regAhoWinCap) (.const 0) winCap 0 1 1
      (eval_var_of_eq hs5_win hWin_w) (evalExpr_const h0_w) hWin_S
  -- Initial invariant at `s6`
  have hInv6 : KDenseLoopInv D T env₀ s6 := by
    refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, 0, 0, 0, 0, ?_, ?_, ?_, by simp [s6, s5], ?_,
      le_rfl, le_rfl, Nat.zero_le _, by omega, fun h => h, ?_, ?_, ?_, ?_, ?_,
      fun _ h1 h2 _ => by omega, ?_⟩
    · change Function.update (Function.update (Function.update (Function.update
        (Function.update s₀.env regAhoV 0) regAhoI 0) regAhoImax 0) regAhoVmax 0)
        regAhoWinEnd 0 r = env₀ r
      rw [Function.update_of_ne (fun h => by subst h; revert hr; decide),
        Function.update_of_ne (fun h => by subst h; revert hr; decide),
        Function.update_of_ne (fun h => by subst h; revert hr; decide),
        Function.update_of_ne (fun h => by subst h; revert hr; decide),
        Function.update_of_ne (fun h => by subst h; revert hr; decide)]
      exact hagree₀ r hr
    · simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoImax),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoV), hM1₀]
    · simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoLenT ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoImax),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoV), hLen₀]
    · simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoB ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoImax),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoV), hB₀]
    · exact hs5_win
    · simp [s6, s5, s4, s3, s2, s1,
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoImax),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoI),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoV), hCkpt₀]
    · simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoV ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoImax),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoI)]
    · simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoI ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoI ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoI ≠ regAhoImax)]
    · simp [s6, s5, s4, s3, Function.update_of_ne (by decide : regAhoImax ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoImax ≠ regAhoVmax)]
    · have h0_num : num D (longestNodeSuffix D (T.take 0)) (isNode_longestNodeSuffix D _) = 0 := by
        apply istr_injective D
        rw [istr_num, istr_zero, List.take_zero]
        exact List.suffix_nil.mp (longestNodeSuffix_suffix D [])
      rw [h0_num]
      simp [s6, s5, s4, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoWinEnd)]
    · intro hlen0
      have hTnil : T = [] := List.eq_nil_of_length_eq_zero hlen0.symm
      subst hTnil
      exact ⟨rfl, by
        rw [istr_zero]; exact (List.suffix_nil.mp (longestNodeSuffix_suffix D [])).symm⟩
    · rw [istr_zero]; exact List.nil_suffix
    · intro hpos
      have h1 := kdense_opt_at_frontier D T hpos
      have hnil : longestNodeSuffix D (T.take 0) = [] := by
        rw [List.take_zero]; exact List.suffix_nil.mp (longestNodeSuffix_suffix D [])
      rw [hnil, List.length_nil] at h1; omega
    · intro j hj; omega
    · simp only [s6, s5, s4, s3, s2, s1, List.take_zero, occurrencesAsNums_nil]; exact hout₀
    · intro q hq _
      have hq' : q * B ≤ 0 := hq
      have hq0 : q = 0 := by
        by_contra hne
        have : 1 ≤ q := Nat.pos_of_ne_zero hne
        have : 1 * B ≤ q * B := Nat.mul_le_mul_right B this
        omega
      subst hq0
      have h0_num' :
          num D (longestNodeSuffix D (T.take (0 * ahoBlockB (trieEdgeCount D))))
            (isNode_longestNodeSuffix D _) = 0 := by
        apply istr_injective D
        rw [istr_num, istr_zero, Nat.zero_mul, List.take_zero]
        exact List.suffix_nil.mp (longestNodeSuffix_suffix D [])
      rw [h0_num']
      simp [s6, winCap, m]
  obtain ⟨s', tl, htl, hInv', htl_le, _, htc⟩ :=
    ExecStmt.while_of_invariant (w := w) (enc := enc) (S_work := S_work) (text := text)
      (c := .lt (.var regAhoI) (.var regAhoLenT)) (body := kdenseAhoBody O)
      (KDenseLoopInv D T env₀) (kdensePot O t D T)
      (kdenseAho_step D T ht hW hSpec hw1 hw_bd hw_σm) s6 hInv6
  rcases hInv' with ⟨_, _, hLen', _, _, _, v', i', im', _, hv', hi', _, _, _,
    _, _, him_T', _, _, hi_done', _, _, _, hout', _, _⟩
  have hi_eq_T : i' = T.length := by
    have hg : evalExpr w enc S_work s'.scratch text s'.env
        (.lt (.var regAhoI) (.var regAhoLenT)) = some (if i' < T.length then 1 else 0, 3) :=
      evalExpr_lt hw1 (eval_var_of_eq hi' (by omega)) (eval_var_of_eq hLen' (by omega))
    have hval0 : (if i' < T.length then 1 else 0) = 0 :=
      congrArg Prod.fst (Option.some.inj (hg.symm.trans htc))
    by_contra hne
    have hlt : i' < T.length := by omega
    simp [hlt] at hval0
  obtain ⟨him_eq_T, hv'_long⟩ := hi_done' hi_eq_T
  have hv'_num : v' = num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T) :=
    istr_injective D (by rw [hv'_long, istr_num])
  have hΦ6 : kdensePot O t D T s6 =
      (kdensePotK O t + kdensePotI O) * T.length +
      kdensePotR O * (occurrences D T).length + kdensePotExit := by
    have hs6_V : s6.env regAhoV = 0 := by
      simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoV ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoImax),
        Function.update_of_ne (by decide : regAhoV ≠ regAhoI)]
    have hs6_I : s6.env regAhoI = 0 := by
      simp [s6, s5, s4, s3, s2, s1, Function.update_of_ne (by decide : regAhoI ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoI ≠ regAhoVmax),
        Function.update_of_ne (by decide : regAhoI ≠ regAhoImax)]
    have hs6_Im : s6.env regAhoImax = 0 := by
      simp [s6, s5, s4, s3, Function.update_of_ne (by decide : regAhoImax ≠ regAhoWinEnd),
        Function.update_of_ne (by decide : regAhoImax ≠ regAhoVmax)]
    have hs6_WE : s6.env regAhoWinEnd = 0 := by simp [s6, s5]
    rw [kdensePot_eq O t D T s6 0 hs6_V, hs6_I, hs6_Im, hs6_WE, istr_zero, List.length_nil]
    have hs6_out : s6.output.length = 0 := by change s₀.output.length = 0; rw [hout₀]; rfl
    rw [hs6_out, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
    ring
  have hbound : 2 + (2 + (2 + (2 + (2 + (3 + tl))))) ≤
      ahoStepConst O * (t * T.length + (occurrences D T).length + 1) := by
    have hK_le : kdensePotK O t + kdensePotI O ≤ t * ahoStepConst O := by
      let cK := kdensePotOuter O + ahoBacktrackBaseBound O + ahoBacktrackIterBound O +
        kdensePotI O + kdensePotB O + 10
      have h1 : kdensePotK O t ≤ t * cK := by
        have htm : (t - 1) * (ahoBacktrackIterBound O + kdensePotI O + kdensePotB O) +
            (kdensePotOuter O + ahoBacktrackBaseBound O + 1) ≤ (t - 1) * cK + cK :=
          Nat.add_le_add (Nat.mul_le_mul_left (t - 1) (by omega)) (by omega)
        have hts : (t - 1) * cK + cK = t * cK := by
          have : t = (t - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
        unfold kdensePotK; omega
      have h2 : kdensePotI O ≤ t * kdensePotI O := Nat.le_mul_of_pos_left _ ht
      have h3 : cK + kdensePotI O ≤ ahoStepConst O := by
        rw [ahoStepConst_eq]; dsimp only [cK]
        unfold kdensePotI kdensePotOuter kdensePotB; omega
      calc kdensePotK O t + kdensePotI O ≤ t * cK + t * kdensePotI O := Nat.add_le_add h1 h2
        _ = t * (cK + kdensePotI O) := by rw [← Nat.mul_add]
        _ ≤ t * ahoStepConst O := Nat.mul_le_mul_left t h3
    have hR_le : kdensePotR O ≤ ahoStepConst O := by
      rw [ahoStepConst_eq]; unfold kdensePotR; dsimp only; omega
    have hC_le : 13 + kdensePotExit ≤ ahoStepConst O := by
      rw [ahoStepConst_eq]; unfold kdensePotExit; dsimp only; omega
    have h1 : (kdensePotK O t + kdensePotI O) * T.length ≤ ahoStepConst O * (t * T.length) := by
      calc (kdensePotK O t + kdensePotI O) * T.length
          ≤ (t * ahoStepConst O) * T.length := Nat.mul_le_mul_right _ hK_le
        _ = ahoStepConst O * (t * T.length) := by ring
    have h2 : kdensePotR O * (occurrences D T).length ≤
        ahoStepConst O * (occurrences D T).length := Nat.mul_le_mul_right _ hR_le
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  refine ⟨s', 2 + (2 + (2 + (2 + (2 + (3 + tl))))),
    .seq hp1 (.seq hp2 (.seq hp3 (.seq hp4 (.seq hp5 (.seq hp6 htl))))),
    by rw [hv', hv'_num], by rw [hout', him_eq_T, List.take_length], hbound⟩

/-- **Lemma 7 (`lemma:kdense_aho`, `main.tex:252-304`)**:
Given any constant-time oracle `O : KDenseOracle` computing `trans`, `parent_edge`, `v ∈ W`,
`flag`, `report`, and `link(v)` ONLY for `v ∈ W` on a `t`-dense subset `W` (`1 ≤ t`),
the streaming Word-RAM automaton `kdenseAhoStmt O` processes any text `T` in
`O(t * |T| + occ + 1)` Word-RAM steps using `3 * max 1 (Nat.sqrt m) + 5` scratch words
(`O(√m log m)` bits) and emits all pattern occurrences matching
`Cslib.Algorithms.Lean.AhoCorasick.occurrences D T`. -/
theorem lemma_kdense_aho (O : KDenseOracle) :
    ∃ C_aho : ℕ,
      ∀ {w σ t : ℕ} {enc : List Bool} {env₀ : ℕ → ℕ}
        (D : List (List (Fin σ))) (T : List (Fin σ))
        {W : Finset (Fin (trieEdgeCount D + 1))},
        1 ≤ t → IsTDense D t W →
        KDenseOracleSpec O w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D W →
        T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w →
        σ * (trieEdgeCount D + 1) + 16 < 2 ^ w →
        ∀ {s₀ : RamState},
          (∀ r, r < 230 ∨ 260 ≤ r → s₀.env r = env₀ r) →
          s₀.env regAhoM1 = trieEdgeCount D + 1 →
          s₀.env regAhoLenT = T.length →
          s₀.env regAhoB = ahoBlockB (trieEdgeCount D) →
          s₀.env regAhoWinCap = ahoWinCap (trieEdgeCount D) →
          s₀.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D) →
          s₀.output = [] →
          ∃ s' steps,
            ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val)
              s₀ (kdenseAhoStmt O) s' steps ∧
            s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
            s'.output.map (fun p =>
              (p.1, if h : p.2 < trieEdgeCount D + 1 then istr D ⟨p.2, h⟩ else [])) =
              occurrences D T ∧
            steps ≤ C_aho * (t * T.length + (occurrences D T).length + 1) := by
  refine ⟨ahoStepConst O, ?_⟩
  intro w σ t enc env₀ D T W ht hW hSpec hw_bd hw_σm s₀ hagree hM1 hLen hB hWin hCk hout
  obtain ⟨s', steps, hex, hv, ho, hst⟩ :=
    lemma_kdense_aho_explicit D T ht hW hSpec hw_bd hw_σm hagree hM1 hLen hB hWin hCk hout
  exact ⟨s', steps, hex, hv, ho ▸ occurrencesAsNums_decode D T, hst⟩

end Papers.arxiv_1811_01248
