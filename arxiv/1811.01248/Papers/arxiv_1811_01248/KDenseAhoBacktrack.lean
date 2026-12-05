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

public import Papers.arxiv_1811_01248.KDenseAhoStmt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming `t`-Dense Aho–Corasick Automaton: Backtracking and Frontier Subroutines

This module proves the two remaining subroutine theorems needed by `KDenseAho.lean` for Lemma 7
(`lemma:kdense_aho`, `main.tex:252-304`) of Dmitry Kosolobov and Nikita Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`):

* `exec_ahoBacktrackStmt`: proves that `ahoBacktrackStmt` locates the nearest ancestor `p ∈ W`
  in `d ≤ t - 1` steps while extending the `2B`-wide circular text window to the left and
  preserving all checkpoint slots.
* `exec_ahoFrontierStmt`: proves exact frontier advancement, checkpoint recording, and report-chain
  output emission when `i` surpasses `i_max`.

## Main definitions

* `Papers.arxiv_1811_01248.ahoStepConst`: explicit constant factor (depending only on the
  oracle `stepBound`s) in the `O(t|T| + occ + 1)` Word-RAM step bound.

## Main results

* `Papers.arxiv_1811_01248.exec_ahoBacktrackStmt`: exact execution and `< t` step bound of the
  `t`-dense backtracking loop.
* `Papers.arxiv_1811_01248.exec_ahoFrontierStmt`: exact frontier update, checkpoint recording,
  and report-chain emission.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM Cslib.Algorithms.Lean.AhoCorasick

/-! ## Backtracking loop theorem (`exec_ahoBacktrackStmt`) -/

private def BacktrackInv {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    (W : Finset (Fin (trieEdgeCount D + 1))) (s : RamState)
    (v p_anc : Fin (trieEdgeCount D + 1)) (i winEnd : ℕ) (st : RamState) : Prop :=
  let m := trieEdgeCount D
  let B := ahoBlockB m
  let winCap := ahoWinCap m
  st.output = s.output ∧
  (∀ r, r ≠ regAhoP → r ≠ regAhoI → r ≠ regAhoWinEnd → r ≠ regAhoPE → r ≠ regAhoInW →
    st.env r = s.env r) ∧
  (∀ a, winCap ≤ a → st.scratch a = s.scratch a) ∧
  ∃ (p : Fin (m + 1)) (i' winEnd' d : ℕ),
    st.env regAhoP = p.val ∧
    st.env regAhoInW = (if p ∈ W then 1 else 0) ∧
    st.env regAhoI = i' ∧
    st.env regAhoWinEnd = winEnd' ∧
    istr D p <+: istr D v ∧
    (istr D p_anc).length ≤ (istr D p).length ∧
    d = (istr D v).length - (istr D p).length ∧
    i' + d = i ∧ (0 < d → i' < winEnd') ∧
    i' ≤ winEnd' ∧ winEnd' ≤ winEnd ∧ winEnd - winEnd' ≤ d ∧
    winEnd' - i' ≤ 2 * B ∧
    istr D p <:+ T.take i' ∧
    (∀ pos, i' ≤ pos → pos < winEnd' → ∀ (hpos : pos < T.length),
      st.scratch (pos % winCap) = (T[pos]'hpos).val)

private theorem ahoBacktrack_step {O : KDenseOracle} {w : ℕ} {enc : List Bool} {S_work : ℕ}
    {text : List ℕ} {env₀ : ℕ → ℕ} {σ : ℕ} {D : List (List (Fin σ))} {T : List (Fin σ)}
    {t : ℕ} {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc S_work text env₀ D W)
    (hW : IsTDense D t W) (hw1 : 1 ≤ w)
    {s st : RamState}
    (hagree : ∀ r, r < 230 ∨ 260 ≤ r → s.env r = env₀ r)
    (hS : S_work = ahoScratchWords (trieEdgeCount D))
    (hM1 : s.env regAhoM1 = trieEdgeCount D + 1)
    (hB : s.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hWin : s.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    {v p_anc : Fin (trieEdgeCount D + 1)} {i winEnd i_max : ℕ}
    (hwe_le_im : winEnd ≤ i_max) (him_le_T : i_max ≤ T.length)
    (hpanc_W : p_anc ∈ W) (hpanc_pre : istr D p_anc <+: istr D v)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (hw_σm : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    {p : Fin (trieEdgeCount D + 1)} {i' we' d : ℕ}
    (hout : st.output = s.output)
    (henv : ∀ r, r ≠ regAhoP → r ≠ regAhoI → r ≠ regAhoWinEnd → r ≠ regAhoPE → r ≠ regAhoInW →
      st.env r = s.env r)
    (hscr : ∀ a, ahoWinCap (trieEdgeCount D) ≤ a → st.scratch a = s.scratch a)
    (hp_eq : st.env regAhoP = p.val) (hi'_eq : st.env regAhoI = i')
    (hwe'_eq : st.env regAhoWinEnd = we')
    (hp_pre : istr D p <+: istr D v) (hp_ge : (istr D p_anc).length ≤ (istr D p).length)
    (hd_eq : d = (istr D v).length - (istr D p).length) (hid : i' + d = i)
    (hi_we : i' ≤ we') (hwe_le : we' ≤ winEnd) (hwe_sub : winEnd - we' ≤ d)
    (hwe_wid : we' - i' ≤ 2 * ahoBlockB (trieEdgeCount D))
    (hp_suf : istr D p <:+ T.take i')
    (hwin_p : ∀ pos, i' ≤ pos → pos < we' → ∀ (hpos : pos < T.length),
      st.scratch (pos % ahoWinCap (trieEdgeCount D)) = (T[pos]'hpos).val)
    (hp_W : p ∉ W) :
    ∃ (stNext : RamState) (tbody : ℕ) (par : Fin (trieEdgeCount D + 1)),
      ExecStmt w enc S_work text st
        (.seq (.assign regAhoPE (callAho1 O.eParEdge (.var regAhoP)))
        (.seq (.assign regAhoP (eMod (.var regAhoPE) (.var regAhoM1)))
        (.seq (.assign regAhoI (eSub (.var regAhoI) (.const 1)))
        (.seq (.writeScratch (eMod (.var regAhoI) (.var regAhoWinCap))
                (eDiv (.var regAhoPE) (.var regAhoM1)))
        (.seq (.ite (.lt (eMul (.const 2) (.var regAhoB))
                      (eSub (.var regAhoWinEnd) (.var regAhoI)))
                (.assign regAhoWinEnd (eSub (.var regAhoWinEnd) (.const 1)))
                .skip)
          (.assign regAhoInW (callAho1 O.eInW (.var regAhoP)))))))) stNext tbody ∧
      BacktrackInv D T W s v p_anc i winEnd stNext ∧
      stNext.env regAhoP = par.val ∧ stNext.env regAhoI = i' - 1 ∧
      (istr D p).length = (istr D par).length + 1 ∧
      (istr D p_anc).length < (istr D p).length ∧
      0 < i' ∧ 3 + tbody + 1 ≤ ahoBacktrackIterBound O := by
  let m := trieEdgeCount D
  let m1 := m + 1
  let B := ahoBlockB m
  let winCap := ahoWinCap m
  have hB_pos : 1 ≤ B := ahoBlockB_pos m
  have hB_le : B ≤ m + 1 := ahoBlockB_le_succ m
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2_w : 2 < 2 ^ w := by omega
  have hB_w : B < 2 ^ w := by omega
  have h2B_w : 2 * B < 2 ^ w := by omega
  have hM1_w : m1 < 2 ^ w := by omega
  have hWin_w : winCap < 2 ^ w := by dsimp only [winCap]; rw [ahoWinCap_eq]; omega
  have hp_ne_anc : p ≠ p_anc := fun h => hp_W (h ▸ hpanc_W)
  have hp_len_gt : (istr D p_anc).length < (istr D p).length := by
    refine lt_of_le_of_ne hp_ge fun heq => hp_ne_anc ?_
    rcases hpanc_pre with ⟨t1, ht1⟩
    rcases hp_pre with ⟨t2, ht2⟩
    have h1 : (istr D v).take (istr D p_anc).length = istr D p_anc := by
      rw [← ht1, List.take_left]
    have h2 : (istr D v).take (istr D p).length = istr D p := by
      rw [← ht2, List.take_left]
    exact (istr_injective D (by rw [← h1, ← h2, heq])).symm
  have hp_pos : 0 < p.val := by
    by_contra h0
    have : p = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hp_W (this ▸ hW.zero_mem)
  have hi'_pos : 0 < i' := by
    have := hp_suf.length_le; rw [List.length_take, min_eq_left (by omega)] at this; omega
  have hst_agree : ∀ r, r < 230 ∨ 260 ≤ r → st.env r = env₀ r := fun r hr => by
    rw [henv r (fun h => by subst h; revert hr; decide) (fun h => by subst h; revert hr; decide)
      (fun h => by subst h; revert hr; decide) (fun h => by subst h; revert hr; decide)
      (fun h => by subst h; revert hr; decide)]
    exact hagree r hr
  let pe := selPos (bitArrayB D) p.val
  obtain ⟨hpe_lt, hpar_lt, hc_lt, hp_split⟩ := selPos_bitArrayB_parent_edge D hp_pos
  have hpe_w : pe < 2 ^ w := by
    have hpe_lt' : pe < σ * m1 := hpe_lt
    omega
  have hp_w : p.val < 2 ^ w := by have := p.isLt; omega
  obtain ⟨tpe, htpe⟩ := (hSpec st.scratch (Function.update st.env regAhoArg1 p.val)
    (update_agree_outer hst_agree (by decide))).2.1 p hp_pos (by simp)
  have htpe_le : tpe ≤ O.eParEdge.stepBound := evalExpr_steps_le htpe
  have hcallPE : evalExpr w enc S_work st.scratch text st.env
      (callAho1 O.eParEdge (.var regAhoP)) = some (pe, 1 + tpe + 1) :=
    evalExpr_letIn (eval_var_of_eq hp_eq hp_w) htpe
  let st1 : RamState := { st with env := Function.update st.env regAhoPE pe }
  have hb1 : ExecStmt w enc S_work text st
      (.assign regAhoPE (callAho1 O.eParEdge (.var regAhoP))) st1 (1 + tpe + 1 + 1) :=
    .assign st regAhoPE _ pe _ hcallPE
  let par : Fin m1 := ⟨pe % m1, hpar_lt⟩
  have hst1_m1 : st1.env regAhoM1 = m1 := by
    simp only [st1, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoPE)]
    exact (henv regAhoM1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM1
  have hevPar : evalExpr w enc S_work st1.scratch text st1.env
      (eMod (.var regAhoPE) (.var regAhoM1)) = some (par.val, 3) :=
    evalExpr_eMod (eval_var_of_eq (by simp [st1]) hpe_w) (eval_var_of_eq hst1_m1 hM1_w)
  let st2 : RamState := { st1 with env := Function.update st1.env regAhoP par.val }
  have hb2 : ExecStmt w enc S_work text st1
      (.assign regAhoP (eMod (.var regAhoPE) (.var regAhoM1))) st2 4 :=
    .assign st1 regAhoP _ par.val 3 hevPar
  have hst2_i : st2.env regAhoI = i' := by
    simp only [st2, st1, Function.update_of_ne (by decide : regAhoI ≠ regAhoP),
      Function.update_of_ne (by decide : regAhoI ≠ regAhoPE)]; exact hi'_eq
  have hevSubI : evalExpr w enc S_work st2.scratch text st2.env
      (eSub (.var regAhoI) (.const 1)) = some (i' - 1, 3) :=
    evalExpr_eSub (eval_var_of_eq hst2_i (by omega)) (evalExpr_const h1_w)
  let st3 : RamState := { st2 with env := Function.update st2.env regAhoI (i' - 1) }
  have hb3 : ExecStmt w enc S_work text st2
      (.assign regAhoI (eSub (.var regAhoI) (.const 1))) st3 4 :=
    .assign st2 regAhoI _ (i' - 1) 3 hevSubI
  have hst3_win : st3.env regAhoWinCap = winCap := by
    simp only [st3, st2, st1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoI),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoP),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoPE)]
    exact (henv regAhoWinCap (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWin
  have hst3_pe : st3.env regAhoPE = pe := by
    simp only [st3, st2, st1, Function.update_of_ne (by decide : regAhoPE ≠ regAhoI),
      Function.update_of_ne (by decide : regAhoPE ≠ regAhoP), Function.update_self]
  have hst3_m1 : st3.env regAhoM1 = m1 := by
    simp only [st3, st2, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoI),
      Function.update_of_ne (by decide : regAhoM1 ≠ regAhoP)]; exact hst1_m1
  have hmod_lt_win : (i' - 1) % winCap < winCap :=
    Nat.mod_lt _ (by dsimp only [winCap]; rw [ahoWinCap_eq]; omega)
  have hmod_lt_S : (i' - 1) % winCap < S_work := by
    rw [hS]; exact lt_of_lt_of_le hmod_lt_win (Nat.le_add_right _ _)
  have hevAddr : evalExpr w enc S_work st3.scratch text st3.env
      (eMod (.var regAhoI) (.var regAhoWinCap)) = some ((i' - 1) % winCap, 3) :=
    evalExpr_eMod (eval_var_of_eq (by simp [st3]) (by omega)) (eval_var_of_eq hst3_win hWin_w)
  have hevCh : evalExpr w enc S_work st3.scratch text st3.env
      (eDiv (.var regAhoPE) (.var regAhoM1)) = some (pe / m1, 3) :=
    evalExpr_eDiv (eval_var_of_eq hst3_pe hpe_w) (eval_var_of_eq hst3_m1 hM1_w)
  let st4 : RamState :=
    { st3 with scratch := Function.update st3.scratch ((i' - 1) % winCap) (pe / m1) }
  have hb4 : ExecStmt w enc S_work text st3
      (.writeScratch (eMod (.var regAhoI) (.var regAhoWinCap))
        (eDiv (.var regAhoPE) (.var regAhoM1))) st4 (3 + 3 + 1) :=
    .writeScratch st3 _ _ _ _ _ _ hevAddr hevCh hmod_lt_S
  have hst4_B : st4.env regAhoB = B := by
    simp only [st4, st3, st2, st1, Function.update_of_ne (by decide : regAhoB ≠ regAhoI),
      Function.update_of_ne (by decide : regAhoB ≠ regAhoP),
      Function.update_of_ne (by decide : regAhoB ≠ regAhoPE)]
    exact (henv regAhoB (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB
  have hst4_we : st4.env regAhoWinEnd = we' := by
    simp only [st4, st3, st2, st1, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoI),
      Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoP),
      Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoPE)]; exact hwe'_eq
  have hst4_i : st4.env regAhoI = i' - 1 := by simp [st4, st3]
  have hevTrim : evalExpr w enc S_work st4.scratch text st4.env
      (.lt (eMul (.const 2) (.var regAhoB)) (eSub (.var regAhoWinEnd) (.var regAhoI))) =
      some (if 2 * B < we' - (i' - 1) then 1 else 0, 7) :=
    evalExpr_lt hw1 (evalExpr_eMul (evalExpr_const h2_w) (eval_var_of_eq hst4_B hB_w) h2B_w)
      (evalExpr_eSub (eval_var_of_eq hst4_we (by omega)) (eval_var_of_eq hst4_i (by omega)))
  let we'' := if 2 * B < we' - (i' - 1) then we' - 1 else we'
  let st5 : RamState := { st4 with env := Function.update st4.env regAhoWinEnd we'' }
  have hb5 : ∃ t5 ≤ 15, ExecStmt w enc S_work text st4
      (.ite (.lt (eMul (.const 2) (.var regAhoB)) (eSub (.var regAhoWinEnd) (.var regAhoI)))
        (.assign regAhoWinEnd (eSub (.var regAhoWinEnd) (.const 1))) .skip) st5 t5 := by
    by_cases htr : 2 * B < we' - (i' - 1)
    · simp only [htr, ↓reduceIte] at hevTrim
      have hwe''_eq : we'' = we' - 1 := ite_eq_left htr
      have hass : ExecStmt w enc S_work text st4
          (.assign regAhoWinEnd (eSub (.var regAhoWinEnd) (.const 1))) st5 4 := by
        have h := ExecStmt.assign (w := w) (enc := enc) (S_work := S_work) (text := text)
          st4 regAhoWinEnd (eSub (.var regAhoWinEnd) (.const 1)) (we' - 1) 3
          (evalExpr_eSub (eval_var_of_eq hst4_we (by omega)) (evalExpr_const h1_w))
        simpa only [st5, hwe''_eq] using h
      exact ⟨7 + 4 + 1, by decide, .iteTrue hevTrim (by decide) hass⟩
    · simp only [htr, ↓reduceIte] at hevTrim
      have hwe''_eq : we'' = we' := ite_eq_right htr
      have hst5_eq : st5 = st4 := by
        ext r
        · by_cases h : r = regAhoWinEnd
          · subst h; simp [st5, hwe''_eq, hst4_we]
          · simp [st5, Function.update_of_ne h]
        · rfl
        · rfl
      rw [hst5_eq]
      exact ⟨7 + 1 + 1, by decide, .iteFalse hevTrim (.skip st4)⟩
  obtain ⟨t5, ht5_le, hb5⟩ := hb5
  have hst5_agree : ∀ r, r < 230 ∨ 260 ≤ r → st5.env r = env₀ r := fun r hr => by
    change Function.update (Function.update (Function.update
      (Function.update st.env regAhoPE pe) regAhoP par.val) regAhoI (i' - 1))
      regAhoWinEnd we'' r = env₀ r
    rw [Function.update_of_ne (fun h => by subst h; revert hr; decide),
      Function.update_of_ne (fun h => by subst h; revert hr; decide),
      Function.update_of_ne (fun h => by subst h; revert hr; decide),
      Function.update_of_ne (fun h => by subst h; revert hr; decide)]
    exact hst_agree r hr
  have hst5_p : st5.env regAhoP = par.val := by
    simp only [st5, st4, st3, st2,
      Function.update_of_ne (by decide : regAhoP ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoP ≠ regAhoI), Function.update_self]
  have hpar_w : par.val < 2 ^ w := by have := par.isLt; omega
  obtain ⟨tw, htw⟩ := (hSpec st5.scratch (Function.update st5.env regAhoArg1 par.val)
    (update_agree_outer hst5_agree (by decide))).2.2.1 par (by simp)
  have htw_le : tw ≤ O.eInW.stepBound := evalExpr_steps_le htw
  have hcallW : evalExpr w enc S_work st5.scratch text st5.env
      (callAho1 O.eInW (.var regAhoP)) = some (if par ∈ W then 1 else 0, 1 + tw + 1) :=
    evalExpr_letIn (eval_var_of_eq hst5_p hpar_w) htw
  let st6 : RamState :=
    { st5 with env := Function.update st5.env regAhoInW (if par ∈ W then 1 else 0) }
  have hb6 : ExecStmt w enc S_work text st5
      (.assign regAhoInW (callAho1 O.eInW (.var regAhoP))) st6 (1 + tw + 1 + 1) :=
    .assign st5 regAhoInW _ _ _ hcallW
  have htake_i : T.take i' = T.take (i' - 1) ++ [T[i' - 1]'(by omega)] := by
    have h := List.take_succ_eq_append_getElem (l := T) (i := i' - 1) (by omega)
    rwa [show i' - 1 + 1 = i' by omega] at h
  have hpar_suf : istr D par <:+ T.take (i' - 1) ∧
      (⟨pe / m1, hc_lt⟩ : Fin σ) = T[i' - 1]'(by omega) := by
    have hpar_eq : (⟨selPos (bitArrayB D) p.val % (trieEdgeCount D + 1), hpar_lt⟩ : Fin m1) =
        par := rfl
    rw [hpar_eq] at hp_split
    rw [hp_split, htake_i] at hp_suf
    rcases hp_suf with ⟨pre, hpre⟩
    rw [← List.append_assoc] at hpre
    have hlen_l : (pre ++ istr D par).length = (T.take (i' - 1)).length := by
      have := congrArg List.length hpre
      simp only [List.length_append, List.length_singleton] at this ⊢; omega
    have hpair := List.append_inj hpre hlen_l
    exact ⟨⟨pre, hpair.1⟩, List.singleton_inj.mp hpair.2⟩
  have hlen_split : (istr D p).length = (istr D par).length + 1 := by
    rw [hp_split, List.length_append, List.length_singleton]
  have hpar_pre : istr D par <+: istr D v :=
    (hp_split ▸ List.prefix_append (istr D par) _).trans hp_pre
  have hwe''_props : i' - 1 < we'' ∧ we'' ≤ we' ∧ we' - we'' ≤ 1 ∧
      we'' - (i' - 1) ≤ 2 * B := by
    have hwe_wid' : we' - i' ≤ 2 * B := hwe_wid
    dsimp only [we'']; split_ifs <;> omega
  have hst6_p : st6.env regAhoP = par.val := by
    simp only [st6, Function.update_of_ne (by decide : regAhoP ≠ regAhoInW)]; exact hst5_p
  have hst6_i : st6.env regAhoI = i' - 1 := by
    simp only [st6, st5, Function.update_of_ne (by decide : regAhoI ≠ regAhoInW),
      Function.update_of_ne (by decide : regAhoI ≠ regAhoWinEnd)]; exact hst4_i
  have hInv6 : BacktrackInv D T W s v p_anc i winEnd st6 := by
    refine ⟨hout, fun r hrP hrI hrW hrPE hrIn => ?_, fun a ha => ?_,
      par, i' - 1, we'', d + 1, hst6_p, by simp [st6], hst6_i, ?_, hpar_pre, by omega,
      by have := hp_pre.length_le; omega, by omega, fun _ => hwe''_props.1,
      hwe''_props.1.le, hwe''_props.2.1.trans hwe_le, by omega, hwe''_props.2.2.2,
      hpar_suf.1, ?_⟩
    · simp only [st6, st5, st4, st3, st2, st1, Function.update_of_ne hrIn,
        Function.update_of_ne hrW, Function.update_of_ne hrI,
        Function.update_of_ne hrP, Function.update_of_ne hrPE]
      exact henv r hrP hrI hrW hrPE hrIn
    · change Function.update st.scratch ((i' - 1) % winCap) (pe / m1) a = s.scratch a
      rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le hmod_lt_win ha))]
      exact hscr a ha
    · simp only [st6, st5, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoInW),
        Function.update_self]
    · intro pos hpos1 hpos2 hposT
      change Function.update st.scratch ((i' - 1) % winCap) (pe / m1) (pos % winCap) = _
      by_cases hpeq : pos = i' - 1
      · subst hpeq; rw [Function.update_self]; exact congrArg Fin.val hpar_suf.2
      · have hpos_ge : i' ≤ pos := by omega
        have hpos_lt : pos < we' := lt_of_lt_of_le hpos2 hwe''_props.2.1
        have hmod_ne : pos % winCap ≠ (i' - 1) % winCap :=
          (mod_ne_of_sub_lt (by omega : i' -
            1 < pos) (by dsimp only [winCap]; rw [ahoWinCap_eq]; omega)).symm
        rw [Function.update_of_ne hmod_ne]
        exact hwin_p pos hpos_ge hpos_lt hposT
  exact ⟨st6, _, par, .seq hb1 (.seq hb2 (.seq hb3 (.seq hb4 (.seq hb5 hb6)))),
    hInv6, hst6_p, hst6_i, hlen_split, hp_len_gt, hi'_pos, by rw [ahoBacktrackIterBound_eq]; omega⟩

/-- Exact execution of `ahoBacktrackStmt O` when `W` is `t`-dense (`1 ≤ t`): walks up from `v`
to the nearest ancestor `p ∈ W` in `d ≤ t - 1` steps, updating `i' = i - d` and `winEnd'` with
`winEnd - winEnd' ≤ d`, preserving both window and checkpoint scratch invariants. -/
theorem exec_ahoBacktrackStmt {O : KDenseOracle} {w : ℕ} {enc : List Bool} {S_work : ℕ}
    {text : List ℕ} {env₀ : ℕ → ℕ} {σ : ℕ} {D : List (List (Fin σ))} {T : List (Fin σ)}
    {t : ℕ} {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc S_work text env₀ D W)
    (ht : 1 ≤ t) (hW : IsTDense D t W) (hw1 : 1 ≤ w)
    {s : RamState}
    (hagree : ∀ r, r < 230 ∨ 260 ≤ r → s.env r = env₀ r)
    (hS : S_work = ahoScratchWords (trieEdgeCount D))
    (hM1 : s.env regAhoM1 = trieEdgeCount D + 1)
    (hB : s.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hWin : s.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    {v : Fin (trieEdgeCount D + 1)} {i winEnd i_max : ℕ}
    (hv_eq : s.env regAhoV = v.val)
    (hi_eq : s.env regAhoI = i)
    (hwe_eq : s.env regAhoWinEnd = winEnd)
    (hi_le_we : i ≤ winEnd) (hwe_le_im : winEnd ≤ i_max) (him_le_T : i_max ≤ T.length)
    (hwin_wid : winEnd - i ≤ 2 * ahoBlockB (trieEdgeCount D))
    (hv_suf : istr D v <:+ T.take i)
    (hwin_ok : ∀ pos, i ≤ pos → pos < winEnd → ∀ (hpos : pos < T.length),
      s.scratch (pos % ahoWinCap (trieEdgeCount D)) = (T[pos]'hpos).val)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    (hw_σm : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w) :
    ∃ (s' : RamState) (steps : ℕ) (p : Fin (trieEdgeCount D + 1)) (i' winEnd' d : ℕ),
      ExecStmt w enc S_work text s (ahoBacktrackStmt O) s' steps ∧
      p ∈ W ∧ istr D p <+: istr D v ∧
      d = (istr D v).length - (istr D p).length ∧ d ≤ t - 1 ∧
      i' + d = i ∧ (0 < d → i' < winEnd') ∧
      i' ≤ winEnd' ∧ winEnd' ≤ winEnd ∧ winEnd - winEnd' ≤ d ∧
      winEnd' - i' ≤ 2 * ahoBlockB (trieEdgeCount D) ∧
      istr D p <:+ T.take i' ∧
      s'.output = s.output ∧
      s'.env regAhoP = p.val ∧ s'.env regAhoI = i' ∧ s'.env regAhoWinEnd = winEnd' ∧
      (∀ r, r ≠ regAhoP → r ≠ regAhoI → r ≠ regAhoWinEnd → r ≠ regAhoPE →
        r ≠ regAhoInW → s'.env r = s.env r) ∧
      (∀ a, ahoWinCap (trieEdgeCount D) ≤ a → s'.scratch a = s.scratch a) ∧
      (∀ pos, i' ≤ pos → pos < winEnd' → ∀ (hpos : pos < T.length),
        s'.scratch (pos % ahoWinCap (trieEdgeCount D)) = (T[pos]'hpos).val) ∧
      steps ≤ d * ahoBacktrackIterBound O + ahoBacktrackBaseBound O := by
  let m := trieEdgeCount D
  let m1 := m + 1
  let B := ahoBlockB m
  let winCap := ahoWinCap m
  have h0_w : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
  have hanc : ∃ p_anc ∈ W, istr D p_anc <+: istr D v ∧
      (istr D v).length - (istr D p_anc).length < t := by
    by_cases hvW : v ∈ W
    · exact ⟨v, hvW, List.prefix_refl _, by omega⟩
    · exact hW v hvW
  obtain ⟨p_anc, hpanc_W, hpanc_pre, hpanc_dist⟩ := hanc
  let s1 : RamState := { s with env := Function.update s.env regAhoP v.val }
  have hstep1 : ExecStmt w enc S_work text s (.assign regAhoP (.var regAhoV)) s1 2 :=
    .assign s regAhoP (.var regAhoV) v.val 1 (eval_var_of_eq hv_eq hv_w)
  have hs1_agree : ∀ r, r < 230 ∨ 260 ≤ r → s1.env r = env₀ r :=
    update_agree_outer hagree (by decide)
  obtain ⟨tw0, htw0⟩ := (hSpec s1.scratch (Function.update s1.env regAhoArg1 v.val)
    (update_agree_outer hs1_agree (by decide))).2.2.1 v (by simp)
  have htw0_le : tw0 ≤ O.eInW.stepBound := evalExpr_steps_le htw0
  have hcallW0 : evalExpr w enc S_work s1.scratch text s1.env
      (callAho1 O.eInW (.var regAhoP)) = some (if v ∈ W then 1 else 0, 1 + tw0 + 1) :=
    evalExpr_letIn (eval_var_of_eq (by simp [s1]) hv_w) htw0
  let s2 : RamState :=
    { s1 with env := Function.update s1.env regAhoInW (if v ∈ W then 1 else 0) }
  have hstep2 : ExecStmt w enc S_work text s1 (.assign regAhoInW (callAho1 O.eInW (.var regAhoP)))
      s2 (1 + tw0 + 1 + 1) := .assign s1 regAhoInW _ _ _ hcallW0
  suffices hrec : ∀ n (st : RamState), BacktrackInv D T W s v p_anc i winEnd st →
      (∃ p : Fin m1, st.env regAhoP = p.val ∧ (istr D p).length - (istr D p_anc).length ≤ n) →
      ∃ (st' : RamState) (tl : ℕ) (p_f : Fin m1) (i_f we_f d_f : ℕ),
        ExecStmt w enc S_work text st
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
              (.assign regAhoInW (callAho1 O.eInW (.var regAhoP))))))))) st' tl ∧
        st'.output = s.output ∧
        (∀ r, r ≠ regAhoP → r ≠ regAhoI → r ≠ regAhoWinEnd → r ≠ regAhoPE → r ≠ regAhoInW →
          st'.env r = s.env r) ∧
        (∀ a, winCap ≤ a → st'.scratch a = s.scratch a) ∧
        p_f ∈ W ∧ istr D p_f <+: istr D v ∧ (istr D p_anc).length ≤ (istr D p_f).length ∧
        d_f = (istr D v).length - (istr D p_f).length ∧
        i_f + d_f = i ∧ (0 < d_f → i_f < we_f) ∧
        i_f ≤ we_f ∧ we_f ≤ winEnd ∧ winEnd - we_f ≤ d_f ∧
        we_f - i_f ≤ 2 * B ∧ istr D p_f <:+ T.take i_f ∧
        st'.env regAhoP = p_f.val ∧ st'.env regAhoI = i_f ∧ st'.env regAhoWinEnd = we_f ∧
        (∀ pos, i_f ≤ pos → pos < we_f → ∀ (hpos : pos < T.length),
          st'.scratch (pos % winCap) = (T[pos]'hpos).val) ∧
        i_f ≤ st.env regAhoI ∧
        (∀ d_cur, st.env regAhoI + d_cur = i →
          tl ≤ (d_f - d_cur) * ahoBacktrackIterBound O + 4) by
    have hInv2 : BacktrackInv D T W s v p_anc i winEnd s2 := by
      refine ⟨rfl, fun r hrP hrI hrW hrPE hrIn => ?_, fun _ _ => rfl,
        v, i, winEnd, 0, ?_, by simp [s2], ?_, ?_, List.prefix_refl _,
        hpanc_pre.length_le, by omega, by omega, fun h => by omega, hi_le_we, le_rfl,
        by omega, hwin_wid, hv_suf, hwin_ok⟩
      · simp only [s2, s1, Function.update_of_ne hrIn, Function.update_of_ne hrP]
      · simp only [s2, s1, Function.update_of_ne (by decide : regAhoP ≠ regAhoInW),
          Function.update_self]
      · simp only [s2, s1, Function.update_of_ne (by decide : regAhoI ≠ regAhoInW),
          Function.update_of_ne (by decide : regAhoI ≠ regAhoP)]; exact hi_eq
      · simp only [s2, s1, Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoInW),
          Function.update_of_ne (by decide : regAhoWinEnd ≠ regAhoP)]; exact hwe_eq
    obtain ⟨s', tl, p_f, i_f, we_f, d_f, htl, hout', henv', hscr', hp_W, hp_pre, hp_ge, hd_f,
      hi_f, hd_pos, hi_we, hwe_le, hwe_sub, hwe_wid, hp_suf, hP_eq, hI_eq, hWE_eq, hwin_f, _,
      htl_le⟩ :=
      hrec ((istr D v).length - (istr D p_anc).length) s2 hInv2 ⟨v, by
        simp only [s2, s1, Function.update_of_ne (by decide : regAhoP ≠ regAhoInW),
          Function.update_self], le_rfl⟩
    have htl_0 := htl_le 0 (by
      simp only [s2, s1, Function.update_of_ne (by decide : regAhoI ≠ regAhoInW),
        Function.update_of_ne (by decide : regAhoI ≠ regAhoP), Nat.add_zero]; exact hi_eq)
    rw [Nat.sub_zero] at htl_0
    refine ⟨s', 2 + ((1 + tw0 + 1 + 1) + tl), p_f, i_f, we_f, d_f,
      .seq hstep1 (.seq hstep2 htl), hp_W, hp_pre, hd_f, by omega, hi_f, hd_pos, hi_we, hwe_le,
      hwe_sub, hwe_wid, hp_suf, hout', hP_eq, hI_eq, hWE_eq, henv', hscr', hwin_f, ?_⟩
    rw [ahoBacktrackBaseBound_eq]; omega
  intro n
  induction n with
  | zero =>
    intro st hst ⟨p0, hp0_eq, hlen0⟩
    rcases hst with ⟨hout, henv, hscr, p, i', we', d, hp_eq, hinW_eq, hi'_eq, hwe'_eq,
      hp_pre, hp_ge, hd_eq, hid, hd_pos, hi_we, hwe_le, hwe_sub, hwe_wid, hp_suf, hwin_p⟩
    have hp_eq0 : p = p0 := Fin.ext (hp_eq.symm.trans hp0_eq)
    subst hp_eq0
    have hp_eq_anc : p = p_anc := by
      have hlen_eq : (istr D p_anc).length = (istr D p).length := by omega
      have hstr_eq : istr D p_anc = istr D p := by
        rcases hpanc_pre with ⟨t1, ht1⟩
        rcases hp_pre with ⟨t2, ht2⟩
        have h1 : (istr D v).take (istr D p_anc).length = istr D p_anc := by
          rw [← ht1, List.take_left]
        have h2 : (istr D v).take (istr D p).length = istr D p := by
          rw [← ht2, List.take_left]
        rw [← h1, ← h2, hlen_eq]
      exact (istr_injective D hstr_eq).symm
    have hp_W : p ∈ W := hp_eq_anc ▸ hpanc_W
    have hIn1 : st.env regAhoInW = 1 := by rw [hinW_eq, ite_eq_left hp_W]
    have hguard : evalExpr w enc S_work st.scratch text st.env
        (.eq (.var regAhoInW) (.const 0)) = some (0, 3) := by
      have h : evalExpr w enc S_work st.scratch text st.env
          (.eq (.var regAhoInW) (.const 0)) = some (if 1 = 0 then 1 else 0, 3) :=
        evalExpr_eq hw1 (eval_var_of_eq hIn1 h1_w) (evalExpr_const h0_w)
      simpa using h
    refine ⟨st, 4, p, i', we', d, .whileFalse st _ _ 3 hguard, hout, henv, hscr, hp_W, hp_pre,
      hp_ge, hd_eq, hid, hd_pos, hi_we, hwe_le, hwe_sub, hwe_wid, hp_suf, hp_eq, hi'_eq, hwe'_eq,
      hwin_p, hi'_eq.ge, fun _ _ => by omega⟩
  | succ n ih =>
    intro st hst ⟨p0, hp0_eq, hlen_le⟩
    rcases hst with ⟨hout, henv, hscr, p, i', we', d, hp_eq, hinW_eq, hi'_eq, hwe'_eq,
      hp_pre, hp_ge, hd_eq, hid, hd_pos, hi_we, hwe_le, hwe_sub, hwe_wid, hp_suf, hwin_p⟩
    have hp_eq0 : p = p0 := Fin.ext (hp_eq.symm.trans hp0_eq)
    subst hp_eq0
    by_cases hp_W : p ∈ W
    · have hIn1 : st.env regAhoInW = 1 := by rw [hinW_eq, ite_eq_left hp_W]
      have hguard : evalExpr w enc S_work st.scratch text st.env
          (.eq (.var regAhoInW) (.const 0)) = some (0, 3) := by
        have h : evalExpr w enc S_work st.scratch text st.env
            (.eq (.var regAhoInW) (.const 0)) = some (if 1 = 0 then 1 else 0, 3) :=
          evalExpr_eq hw1 (eval_var_of_eq hIn1 h1_w) (evalExpr_const h0_w)
        simpa using h
      refine ⟨st, 4, p, i', we', d, .whileFalse st _ _ 3 hguard, hout, henv, hscr, hp_W, hp_pre,
        hp_ge, hd_eq, hid, hd_pos, hi_we, hwe_le, hwe_sub, hwe_wid, hp_suf, hp_eq, hi'_eq,
        hwe'_eq, hwin_p, hi'_eq.ge, fun _ _ => by omega⟩
    · have hIn0 : st.env regAhoInW = 0 := by rw [hinW_eq, ite_eq_right hp_W]
      have hguard : evalExpr w enc S_work st.scratch text st.env
          (.eq (.var regAhoInW) (.const 0)) = some (1, 3) := by
        have h : evalExpr w enc S_work st.scratch text st.env
            (.eq (.var regAhoInW) (.const 0)) = some (if 0 = 0 then 1 else 0, 3) :=
          evalExpr_eq hw1 (eval_var_of_eq hIn0 h0_w) (evalExpr_const h0_w)
        simpa using h
      obtain ⟨stNext, tbody, par, hbody', hInvNext, hNext_p, hNext_i, hlen_split, hp_len_gt,
        hi'_pos, hiter_ok'⟩ :=
        ahoBacktrack_step hSpec hW hw1 hagree hS hM1 hB hWin hwe_le_im him_le_T hpanc_W hpanc_pre
          hw_bd hw_σm hout henv hscr hp_eq hi'_eq hwe'_eq hp_pre hp_ge hd_eq hid hi_we hwe_le
          hwe_sub hwe_wid hp_suf hwin_p hp_W
      obtain ⟨st', tr, p_f, i_f, we_f, d_f, htr, hout', henv', hscr', hp_Wf, hp_pref, hp_gef,
        hd_ff, hi_ff, hd_posf, hi_wef, hwe_lef, hwe_subf, hwe_widf, hp_suff, hP_f, hI_f, hWE_f,
        hwin_ff, hif_le, htr_le⟩ :=
        ih stNext hInvNext ⟨par, hNext_p, by omega⟩
      have htr_d := htr_le (d + 1) (by rw [hNext_i]; omega)
      have hd_f_ge : d + 1 ≤ d_f := by rw [hNext_i] at hif_le; omega
      refine ⟨st', 3 + tbody + tr + 1, p_f, i_f, we_f, d_f,
        .whileTrue hguard (by decide) hbody' htr,
        hout', henv', hscr', hp_Wf, hp_pref, hp_gef, hd_ff, hi_ff, hd_posf, hi_wef, hwe_lef,
        hwe_subf, hwe_widf, hp_suff, hP_f, hI_f, hWE_f, hwin_ff,
        by rw [hi'_eq]; rw [hNext_i] at hif_le; omega, fun d_cur hd_cur => ?_⟩
      have hd_eq_cur : d_cur = d := by omega
      rw [hd_eq_cur]
      have hstep_b : (d_f - (d + 1)) * ahoBacktrackIterBound O + ahoBacktrackIterBound O =
          (d_f - d) * ahoBacktrackIterBound O := by
        have h1 : d_f - d = (d_f - (d + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      omega

/-! ## Outer-loop invariant, linear potential, and Lemma 7 (`main.tex:252-304`) -/

/-- Monotonicity of `occurrencesAsNums` length on prefixes of `T`. -/
theorem occurrencesAsNums_take_length_le {σ : ℕ} (D : List (List (Fin σ)))
    (T : List (Fin σ)) {k : ℕ} (hk : k ≤ T.length) :
    (occurrencesAsNums D (T.take k)).length ≤ (occurrences D T).length := by
  rw [length_occurrencesAsNums]
  suffices ∀ d k, k + d = T.length →
      (occurrences D (T.take k)).length ≤ (occurrences D T).length from
    this (T.length - k) k (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk'
    have hkeq : k = T.length := by omega
    subst hkeq; rw [List.take_length]
  | succ d ih =>
    intro k hk'
    have hk_lt : k < T.length := by omega
    have htake : T.take (k + 1) = T.take k ++ [T[k]'hk_lt] := List.take_succ_eq_append_getElem hk_lt
    have h1 := ih (k + 1) (by omega)
    rw [htake, occurrences_append_singleton, List.length_append] at h1
    omega

/-- Explicit constant factor `ahoStepConst O` (depending solely on the `stepBound`s of the 6
oracle expressions in `O`) for Lemma 7's `O(t|T| + occ + 1)` Word-RAM time bound. -/
@[expose] def ahoStepConst (O : KDenseOracle) : ℕ :=
  let aR := ahoReportIterBound O
  let aB := ahoRestoreBaseBound + ahoRestoreIterBound O + 1
  let cOuter := O.eTrans.stepBound + O.eLink.stepBound + ahoCkptWriteBound +
    ahoReportBaseBound + ahoReportIterBound O + 90
  let aI := cOuter + 1
  let cK := cOuter + ahoBacktrackBaseBound O + ahoBacktrackIterBound O + aI + aB + 10
  cK + aI + aR + (RamExpr.lt (.var regAhoI) (.var regAhoLenT)).stepBound + 50

theorem ahoStepConst_eq (O : KDenseOracle) :
    ahoStepConst O =
      let aR := ahoReportIterBound O
      let aB := ahoRestoreBaseBound + ahoRestoreIterBound O + 1
      let cOuter := O.eTrans.stepBound + O.eLink.stepBound + ahoCkptWriteBound +
        ahoReportBaseBound + ahoReportIterBound O + 90
      let aI := cOuter + 1
      let cK := cOuter + ahoBacktrackBaseBound O + ahoBacktrackIterBound O + aI + aB + 10
      cK + aI + aR + (RamExpr.lt (.var regAhoI) (.var regAhoLenT)).stepBound + 50 := rfl

/-- Exact execution of `ahoFrontierStmt O withReport`: updates `(i_max, v_max, winEnd)`,
records the checkpoint when `(i_max_old + 1) % B = 0`, and emits pattern occurrences when
`withReport = true`. -/
theorem exec_ahoFrontierStmt {O : KDenseOracle} {w : ℕ} {enc : List Bool} {S_work : ℕ}
    {text : List ℕ} {env₀ : ℕ → ℕ} {σ : ℕ} {D : List (List (Fin σ))} {T : List (Fin σ)}
    {W : Finset (Fin (trieEdgeCount D + 1))}
    (hSpec : KDenseOracleSpec O w enc S_work text env₀ D W)
    (hw1 : 1 ≤ w) (withReport : Bool)
    {s : RamState}
    (hagree : ∀ r, r < 230 ∨ 260 ≤ r → s.env r = env₀ r)
    (hS : S_work = ahoScratchWords (trieEdgeCount D))
    (hM1 : s.env regAhoM1 = trieEdgeCount D + 1)
    (hLen : s.env regAhoLenT = T.length)
    (hB : s.env regAhoB = ahoBlockB (trieEdgeCount D))
    (hWin : s.env regAhoWinCap = ahoWinCap (trieEdgeCount D))
    (hCkpt : s.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D))
    {i_max_old : ℕ} (hi_lt : i_max_old < T.length)
    (hI : s.env regAhoI = i_max_old + 1)
    {v : Fin (trieEdgeCount D + 1)} (hV : s.env regAhoV = v.val)
    (hv_long : istr D v = longestNodeSuffix D (T.take (i_max_old + 1)))
    (hno_rep : withReport = false → v = 0)
    (hout : s.output = occurrencesAsNums D (T.take i_max_old))
    (hCkptInv : ∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max_old →
      i_max_old / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
      s.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
        (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
          (isNode_longestNodeSuffix D _)).val)
    (hw_bd : T.length + 4 * (trieEdgeCount D + 1) + 16 < 2 ^ w) :
    ∃ s' steps, ExecStmt w enc S_work text s (ahoFrontierStmt O withReport) s' steps ∧
      (∀ r, r < 230 ∨ 260 ≤ r → s'.env r = env₀ r) ∧
      s'.env regAhoM1 = trieEdgeCount D + 1 ∧ s'.env regAhoLenT = T.length ∧
      s'.env regAhoB = ahoBlockB (trieEdgeCount D) ∧
      s'.env regAhoWinCap = ahoWinCap (trieEdgeCount D) ∧
      s'.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D) ∧
      s'.env regAhoV = v.val ∧ s'.env regAhoI = i_max_old + 1 ∧
      s'.env regAhoImax = i_max_old + 1 ∧ s'.env regAhoVmax = v.val ∧
      s'.env regAhoWinEnd = i_max_old + 1 ∧
      s'.output = occurrencesAsNums D (T.take (i_max_old + 1)) ∧
      (∀ q : ℕ, q * ahoBlockB (trieEdgeCount D) ≤ i_max_old + 1 →
        (i_max_old + 1) / ahoBlockB (trieEdgeCount D) < q + ahoCkptCap (trieEdgeCount D) →
        s'.scratch (ahoWinCap (trieEdgeCount D) + q % ahoCkptCap (trieEdgeCount D)) =
          (num D (longestNodeSuffix D (T.take (q * ahoBlockB (trieEdgeCount D))))
            (isNode_longestNodeSuffix D _)).val) ∧
      steps ≤ 6 + ahoCkptWriteBound +
        (if withReport then
          reportSteps D v * ahoReportIterBound O + ahoReportBaseBound else 0) := by
  have hi_w : i_max_old + 1 < 2 ^ w := by omega
  have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
  have hv_num : v = num D (longestNodeSuffix D (T.take (i_max_old + 1)))
      (isNode_longestNodeSuffix D _) :=
    istr_injective D (by rw [hv_long, istr_num])
  let s1 : RamState := { s with env := Function.update s.env regAhoImax (i_max_old + 1) }
  have hs1 : ExecStmt w enc S_work text s (.assign regAhoImax (.var regAhoI)) s1 2 :=
    .assign s regAhoImax (.var regAhoI) (i_max_old + 1) 1 (eval_var_of_eq hI hi_w)
  let s2 : RamState := { s1 with env := Function.update s1.env regAhoVmax v.val }
  have hs2 : ExecStmt w enc S_work text s1 (.assign regAhoVmax (.var regAhoV)) s2 2 :=
    .assign s1 regAhoVmax (.var regAhoV) v.val 1
      (eval_var_of_eq (by simp [s1, Function.update_of_ne (by decide : regAhoV ≠ regAhoImax), hV])
        hv_w)
  let s3 : RamState := { s2 with env := Function.update s2.env regAhoWinEnd (i_max_old + 1) }
  have hs3 : ExecStmt w enc S_work text s2 (.assign regAhoWinEnd (.var regAhoI)) s3 2 :=
    .assign s2 regAhoWinEnd (.var regAhoI) (i_max_old + 1) 1
      (eval_var_of_eq (by
        simp [s2, s1, Function.update_of_ne (by decide : regAhoI ≠ regAhoVmax),
          Function.update_of_ne (by decide : regAhoI ≠ regAhoImax), hI]) hi_w)
  have hs3_B : s3.env regAhoB = ahoBlockB (trieEdgeCount D) := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoB ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoB ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoB ≠ regAhoImax), hB]
  have hs3_Win : s3.env regAhoWinCap = ahoWinCap (trieEdgeCount D) := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoImax), hWin]
  have hs3_Ck : s3.env regAhoCkptCap = ahoCkptCap (trieEdgeCount D) := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoCkptCap ≠ regAhoImax), hCkpt]
  have hs3_Im : s3.env regAhoImax = i_max_old + 1 := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoImax ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoImax ≠ regAhoVmax)]
  have hs3_V : s3.env regAhoV = v.val := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoV ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoV ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoV ≠ regAhoImax), hV]
  have hs3_M1 : s3.env regAhoM1 = trieEdgeCount D + 1 := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoM1 ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoM1 ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoM1 ≠ regAhoImax), hM1]
  have hs3_Len : s3.env regAhoLenT = T.length := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoLenT ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoLenT ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoLenT ≠ regAhoImax), hLen]
  have hs3_I : s3.env regAhoI = i_max_old + 1 := by
    simp [s3, s2, s1, Function.update_of_ne (by decide : regAhoI ≠ regAhoWinEnd),
      Function.update_of_ne (by decide : regAhoI ≠ regAhoVmax),
      Function.update_of_ne (by decide : regAhoI ≠ regAhoImax), hI]
  have hs3_Vmax : s3.env regAhoVmax = v.val := by
    simp [s3, s2, Function.update_of_ne (by decide : regAhoVmax ≠ regAhoWinEnd)]
  have hs3_WE : s3.env regAhoWinEnd = i_max_old + 1 := by simp [s3]
  have hs3_agree : ∀ r, r < 230 ∨ 260 ≤ r → s3.env r = env₀ r := fun r hr => by
    change Function.update (Function.update (Function.update s.env regAhoImax _)
      regAhoVmax _) regAhoWinEnd _ r = env₀ r
    rw [Function.update_of_ne (fun h => by subst h; revert hr; decide),
      Function.update_of_ne (fun h => by subst h; revert hr; decide),
      Function.update_of_ne (fun h => by subst h; revert hr; decide)]
    exact hagree r hr
  obtain ⟨s4, tck, htck, henv4, hout4, _, hck4, htck_le⟩ :=
    exec_ahoCkptWriteStmt hw1 hi_lt hS hs3_B hs3_Win hs3_Ck hs3_Im (by rw [hs3_V, hv_num])
      hCkptInv hw_bd
  have htake_succ : T.take (i_max_old + 1) = T.take i_max_old ++ [T[i_max_old]'hi_lt] :=
    List.take_succ_eq_append_getElem hi_lt
  have hocc_succ : occurrencesAsNums D (T.take (i_max_old + 1)) =
      occurrencesAsNums D (T.take i_max_old) ++
        (reportChain D v).map fun u => (i_max_old + 1, u.val) := by
    have h1 := occurrencesAsNums_append_singleton D (T.take i_max_old) (T[i_max_old]'hi_lt)
    rw [← htake_succ, List.length_take, min_eq_left hi_lt.le, ← hv_num] at h1
    exact h1
  cases withReport
  · have hv0 : v = 0 := hno_rep rfl
    have hout_eq : occurrencesAsNums D (T.take (i_max_old + 1)) =
        occurrencesAsNums D (T.take i_max_old) := by
      rw [hocc_succ, hv0, reportChain_zero, List.map_nil, List.append_nil]
    refine ⟨s4, 2 + (2 + (2 + tck)), .seq hs1 (.seq hs2 (.seq hs3 htck)),
      fun r hr => by rw [henv4]; exact hs3_agree r hr,
      by rw [henv4]; exact hs3_M1, by rw [henv4]; exact hs3_Len,
      by rw [henv4]; exact hs3_B, by rw [henv4]; exact hs3_Win,
      by rw [henv4]; exact hs3_Ck, by rw [henv4]; exact hs3_V,
      by rw [henv4]; exact hs3_I, by rw [henv4]; exact hs3_Im,
      by rw [henv4]; exact hs3_Vmax, by rw [henv4]; exact hs3_WE,
      by rw [hout4, hout_eq]; exact hout, hck4, by simp; omega⟩
  · obtain ⟨s5, trep, htrep, hscr5, hout5, henv5, htrep_le⟩ :=
      exec_ahoReportStmt hSpec hw1 (fun r hr => by rw [henv4]; exact hs3_agree r hr)
        (by rw [henv4]; exact hs3_V) (by omega) (by rw [henv4, hs3_Im]; omega)
    refine ⟨s5, 2 + (2 + (2 + (tck + trep))), .seq hs1 (.seq hs2 (.seq hs3 (.seq htck htrep))),
      fun r hr => by
        rw [henv5 r (fun h => by subst h; revert hr; decide)
          (fun h => by subst h; revert hr; decide), henv4]
        exact hs3_agree r hr,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_M1,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_Len,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_B,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_Win,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_Ck,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_V,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_I,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_Im,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_Vmax,
      by rw [henv5 _ (by decide) (by decide), henv4]; exact hs3_WE,
      by rw [hout5, hout4, henv4, hs3_Im, hocc_succ]; exact congrArg (· ++ _) hout,
      by rw [hscr5]; exact hck4, by simp; omega⟩


end Papers.arxiv_1811_01248
