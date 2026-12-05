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

public import Papers.arxiv_1811_01248.SuccinctTreeQueryCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height-1 Word-RAM Select Evaluator (`openPos T v`) for Succinct Trees (Lemma 3)

This module proves exact `O(1)` Word-RAM evaluation of `treeSelectVExpr` (`evalTreeSelectV`)
returning `openPos T v` across the L1-sparse, L2-sparse, and L2-dense branches of
`encodeTreeLarge`, supporting Lemma 3 (`lemma:succinct_tree`, `main.tex:180-183`) of Kosolobov and
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main results

* `Papers.arxiv_1811_01248.evalTreeSelectV`: exact `O(1)` evaluation of `openPos T v` from
  `regTrV = v.val`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## L2-dense and L2-sparse branch evaluators -/

private theorem treeSelect_pos_bounds {m L w : ℕ} (hL : 2 ^ 26 ≤ L)
    (hL_eq : L = Nat.log 2 (m + 1)) (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) :
    m + 1 < 2 ^ (L + 1) ∧ 2 * (m + 1) < 2 ^ treeWpos L ∧ 4 * (m + 1) < 2 ^ w := by
  obtain ⟨_, _, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  have hm_lt : m + 1 < 2 ^ (L + 1) := by rw [hL_eq]; exact lt_two_pow_log_succ (m + 1)
  have h2m_lt : 2 * (m + 1) < 2 ^ treeWpos L := by
    have h1 : 2 ^ treeWpos L = 4 * 2 ^ (L + 1) := by
      simp only [treeWpos_eq]; rw [show L + 3 = 2 + (L + 1) by omega, Nat.pow_add]
    omega
  have hN_w : 4 * (m + 1) < 2 ^ w := by
    have : 2 ^ (L + 4) ≤ 2 ^ (2 * L + 20) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by rw [show L + 4 = 3 + (L + 1) by omega, Nat.pow_add]
    omega
  exact ⟨hm_lt, h2m_lt, hN_w⟩

private theorem evalTreeSelectL2Dense {m L w S_work base payB : ℕ} {enc : List Bool}
    {T : RootedTreeDFS m} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {v : Fin (m + 1)}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hsp2 : s2IsSparse T L (v.val / treeG1 L) (v.val % treeG1 L / treeG2 L) = false)
    (hsPay : HasSlice enc payB (s2PayChunk T L (v.val / treeG1 L) (v.val % treeG1 L / treeG2 L)))
    (hePayB : env regTrPayB = payB)
    (heSt1 : env regTrSt1 = s1Start T L (v.val / treeG1 L))
    (heRel2 : env regTrRel2 =
      s2Start T L (v.val / treeG1 L) (v.val % treeG1 L / treeG2 L) - s1Start T L (v.val / treeG1 L))
    (heRem2 : env regTrRem2 = v.val % treeG1 L % treeG2 L)
    (heV : env regTrV = v.val) :
    ∃ t, evalExpr w enc S_work scratch text env
      (RamExpr.letIn regTrWord (.readBits (.var regTrPayB) (eTrHdr 8))
      (RamExpr.letIn regTrCStar
        (eReadArr (eTrBase 35)
          (eAdd (eMul (.var regTrWord) (eTrHdr 4)) (.var regTrRem2)) (eTrHdr 14))
      (RamExpr.letIn regTrMb
        (eAdd (eDiv (eAdd (.var regTrSt1) (.var regTrRel2)) (eTrHdr 0)) (.var regTrCStar))
      (RamExpr.letIn regTrCnt
        (eAdd (eReadArr (eTrBase 21) (eDiv (.var regTrMb) (eTrHdr 1)) (eTrHdr 5))
          (eReadArr (eTrBase 22) (.var regTrMb) (eTrHdr 7)))
      (RamExpr.letIn regTrPat (eReadArr (eTrBase 20) (.var regTrMb) (eTrHdr 0))
        (eAdd (eMul (.var regTrMb) (eTrHdr 0))
          (eReadArr (eTrBase 36)
            (eAdd (eMul (.var regTrPat) (eTrHdr 0))
              (eSub (.var regTrV) (.var regTrCnt)))
            (eTrHdr 14)))))))) = some (openPos T v, t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨_, h6Lw, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨hB2_w, hWpos_w, _, hWrm_w, hWsel_w, _, _, _, _, hWleaf_w⟩ :=
    treeLarge_bitwidth_bounds hL h6Lw
  have hG2_pos : 0 < treeG2 L := by simp only [treeG2_eq]; omega
  obtain ⟨hm_lt, h2m_lt, hN_w⟩ := treeSelect_pos_bounds hL hL_eq hw
  have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
  set g₁ := v.val / treeG1 L
  set g₂ := v.val % treeG1 L / treeG2 L
  set rem2 := v.val % treeG1 L % treeG2 L
  set st1 := s1Start T L g₁
  set rel2 := s2Start T L g₁ g₂ - st1
  have hrem2_eq : rem2 = v.val % treeG2 L := by
    dsimp only [rem2]
    have hG1_mul : treeG1 L = L ^ 2 * treeG2 L := by simp only [treeG1_eq, treeG2_eq]; ring
    rw [hG1_mul, Nat.mod_mul_left_mod]
  have hrem2_lt : rem2 < treeG2 L := Nat.mod_lt _ hG2_pos
  have hrem2_w : rem2 < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_le_of_lt (Nat.mod_le _ _) hv_w)
  have hspec := treeLarge_select_dense_spec hL T v hsp2
  have hpay_len : (s2PayChunk T L g₁ g₂).length = treeWselWord L := by
    simp [s2PayChunk_eq, hsp2, length_encodeArray, treeWselWord_eq]
  have hpayB_le : payB + treeWselWord L ≤ enc.length := by
    have := hsPay.le_length; rwa [hpay_len] at this
  obtain ⟨_, evWsel⟩ := evalTrHdrEq
    S_work scratch text lay hEnv hw henc 8 (by decide) (treeWselWord L) rfl
  have evWord := evalExpr_readBits (evalDenseVar hePayB (by omega)) evWsel hWsel_w hpayB_le
  have hword_rd := hasSlice_readBits hsPay
    (by omega : 0 + treeWselWord L ≤ (s2PayChunk T L g₁ g₂).length)
  rw [Nat.add_zero] at hword_rd
  rw [hword_rd] at evWord
  set word := readBits (s2PayChunk T L g₁ g₂) 0 (treeWselWord L)
  have hword_lt : word < 2 ^ treeWselWord L := readBits_lt_two_pow _ _ _
  have hword_w : word < 2 ^ w := evalExpr_val_lt evWord
  set e1 := Function.update env regTrWord word
  have hE1 := hEnv.update_outside regTrWord word (Or.inr (by decide))
  have heRem2_1 : e1 regTrRem2 = rem2 := by
    dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact heRem2
  have hsChild : HasSlice enc
      (base + (treeLargeHeader T L)[35]'(by rw [length_treeLargeHeader]; decide))
      (selChildTbl L) := lay.chunkSlice 15 (by decide)
  obtain ⟨_, evBaseCh1⟩ := evalTrBase S_work scratch text lay hE1 hw henc 35 (by decide) (by decide)
  obtain ⟨_, evG2_1⟩ := evalTrHdrEq S_work scratch text lay hE1 hw henc 4 (by decide) (treeG2 L) rfl
  obtain ⟨_, evWleaf1⟩ := evalTrHdrEq
    S_work scratch text lay hE1 hw henc 14 (by decide) (treeWleaf L) rfl
  have hch_idx_lt : word * treeG2 L + rem2 < 2 ^ treeWselWord L * treeG2 L := by
    have h1 := Nat.mul_le_mul_right (treeG2 L) (Nat.succ_le_of_lt hword_lt)
    rw [Nat.succ_mul] at h1; omega
  have hch_fit : (word * treeG2 L + rem2) * treeWleaf L + treeWleaf L ≤ (selChildTbl L).length := by
    rw [length_selChildTbl]
    have h1 := Nat.mul_le_mul_right (treeWleaf L) (Nat.succ_le_of_lt hch_idx_lt)
    rwa [Nat.succ_mul] at h1
  have hch_idx_w : word * treeG2 L + rem2 < 2 ^ w := by
    have h1 : 1 ≤ treeWleaf L := by simp only [treeWleaf_eq]; omega
    have h2 := Nat.mul_le_mul_left (word * treeG2 L + rem2) h1
    have h3 := hsChild.le_length; omega
  have evChIdx := evalExpr_eAdd
    (evalExpr_eMul (evalDenseVar (env := e1) (v := regTrWord) (val := word) (by simp [e1]) hword_w)
      evG2_1 (by omega))
    (evalDenseVar heRem2_1 hrem2_w) hch_idx_w
  obtain ⟨_, evCStar⟩ := evalExpr_eReadArr evBaseCh1 evChIdx evWleaf1 hWleaf_w
    (hasSlice_slot_le hsChild hch_fit)
    (by have := hsChild.le_length; omega)
  rw [selChildTbl_get hL hsChild hword_lt hrem2_lt] at evCStar
  set cStar := selChildVal (treeR L) (treeWcum L) word rem2
  have hcStar_w : cStar < 2 ^ w := evalExpr_val_lt evCStar
  set e2 := Function.update e1 regTrCStar cStar
  have hE2 := hE1.update_outside regTrCStar cStar (Or.inr (by decide))
  have heSt1_2 : e2 regTrSt1 = st1 := by
    dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heSt1
  have heRel2_2 : e2 regTrRel2 = rel2 := by
    dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heRel2
  have heV2 : e2 regTrV = v.val := by
    dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heV
  have hst1_le_st2 : st1 ≤ s2Start T L g₁ g₂ := treeOpenOrEnd_mono T (Nat.le_add_right _ _)
  have hst2_eq : st1 + rel2 = s2Start T L g₁ g₂ := by dsimp [rel2]; omega
  have hst2_w : st1 + rel2 < 2 ^ w := by
    rw [hst2_eq]; simp only [s2Start_eq, treeOpenOrEnd_eq]
    split_ifs with hlt
    · exact lt_trans (openPos_lt T ⟨_, hlt⟩) (by omega)
    · omega
  have hmb_lt : (st1 + rel2) / treeB2 L + cStar < (treeNMac m L + 1) * treeR L := by
    rw [hst2_eq]; simpa only [cStar, word, hrem2_eq] using hspec.2.1
  have hmb_w : (st1 + rel2) / treeB2 L + cStar < 2 ^ w := by
    have h1 : (st1 + rel2) / treeB2 L ≤ 2 * (m + 1) := by
      refine (Nat.div_le_self _ _).trans ?_
      rw [hst2_eq]; simp only [s2Start_eq, treeOpenOrEnd_eq]
      split_ifs with hlt
      · exact (openPos_lt T ⟨_, hlt⟩).le
      · exact le_rfl
    have h2 : cStar < treeR L := by simpa only [cStar, word, hrem2_eq] using hspec.1
    have h3 : treeR L ≤ L := Nat.sqrt_le_self L
    have h4 : L < 2 ^ L := Nat.lt_two_pow_self
    have h5 : 2 ^ L ≤ m + 1 := by rw [hL_eq]; exact two_pow_log_le (Nat.succ_pos m)
    omega
  obtain ⟨_, evB2_2⟩ := evalTrHdrEq S_work scratch text lay hE2 hw henc 0 (by decide) (treeB2 L) rfl
  have evMb := evalExpr_eAdd
    (evalExpr_eDiv (evalExpr_eAdd (evalDenseVar heSt1_2 (by omega))
      (evalDenseVar heRel2_2 (by omega)) hst2_w) evB2_2)
    (evalDenseVar (env := e2) (v := regTrCStar) (val := cStar) (by simp [e2]) hcStar_w)
    hmb_w
  set mb := (st1 + rel2) / treeB2 L + cStar
  set e3 := Function.update e2 regTrMb mb
  have hE3 := hE2.update_outside regTrMb mb (Or.inr (by decide))
  have heV3 : e3 regTrV = v.val := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heV2
  have hsRS : HasSlice enc
      (base + (treeLargeHeader T L)[21]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWpos L) (treeRankSuper T L)) := lay.chunkSlice 1 (by decide)
  have hsRM : HasSlice enc
      (base + (treeLargeHeader T L)[22]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWrm L) (treeRankMicro T L)) := lay.chunkSlice 2 (by decide)
  have hrs_len : (treeRankSuper T L).length = treeNMac m L + 1 := by simp [treeRankSuper_eq]
  have hrm_len : (treeRankMicro T L).length = (treeNMac m L + 1) * treeR L := by
    simp [treeRankMicro_eq]
  have hb_lt : mb / treeR L < treeNMac m L + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmb_lt)
  obtain ⟨_, evBaseRS3⟩ := evalTrBase S_work scratch text lay hE3 hw henc 21 (by decide) (by decide)
  obtain ⟨_, evR3⟩ := evalTrHdrEq S_work scratch text lay hE3 hw henc 1 (by decide) (treeR L) rfl
  obtain ⟨_, evWpos3⟩ := evalTrHdrEq
    S_work scratch text lay hE3 hw henc 5 (by decide) (treeWpos L) rfl
  have hrs_fit := encodeArray_slot_fit (W := treeWpos L) (b := mb / treeR L)
    (by rw [hrs_len]; exact hb_lt)
  obtain ⟨_, evRS3⟩ := evalExpr_eReadArr evBaseRS3
    (evalExpr_eDiv (evalDenseVar (env := e3) (v := regTrMb) (val := mb) (by simp [e3]) hmb_w) evR3)
    evWpos3 hWpos_w
    (hasSlice_slot_le hsRS hrs_fit)
    (by have := hsRS.le_length; omega)
  have hrs_vlt : (treeRankSuper T L)[mb / treeR L]'(by rw [hrs_len]; exact hb_lt) <
      2 ^ treeWpos L := by
    simp only [treeRankSuper_eq, List.getElem_map, List.getElem_range]
    have := treeBpPad_take_count_le (L := L) T (mb / treeR L * treeB1 L); omega
  rw [hasSlice_readBits_encodeArray hsRS (i := mb / treeR L)
    (by rw [hrs_len]; exact hb_lt) hrs_vlt] at evRS3
  obtain ⟨_, evBaseRM3⟩ := evalTrBase S_work scratch text lay hE3 hw henc 22 (by decide) (by decide)
  obtain ⟨_, evWrm3⟩ := evalTrHdrEq
    S_work scratch text lay hE3 hw henc 7 (by decide) (treeWrm L) rfl
  have hrm_fit := encodeArray_slot_fit (W := treeWrm L) (b := mb) (by rw [hrm_len]; exact hmb_lt)
  obtain ⟨_, evRM3⟩ := evalExpr_eReadArr evBaseRM3
    (evalDenseVar (env := e3) (v := regTrMb) (val := mb) (by simp [e3]) hmb_w) evWrm3 hWrm_w
    (hasSlice_slot_le hsRM hrm_fit)
    (by have := hsRM.le_length; omega)
  have hcnt_eq := treeRankSuper_add_rankMicro hL T hmb_lt
  have hcnt_le : ((treeBpPad T L).take (mb * treeB2 L)).count true ≤ m + 1 :=
    treeBpPad_take_count_le T _
  rw [hasSlice_readBits_encodeArray hsRM (i := mb) (by rw [hrm_len]; exact hmb_lt)
    (treeRankMicro_get_lt hL T hmb_lt)] at evRM3
  have evCnt := evalExpr_eAdd evRS3 evRM3 (by rw [hcnt_eq]; omega)
  rw [hcnt_eq] at evCnt
  set cnt := ((treeBpPad T L).take (mb * treeB2 L)).count true
  set e4 := Function.update e3 regTrCnt cnt
  have hE4 := hE3.update_outside regTrCnt cnt (Or.inr (by decide))
  have heMb4 : e4 regTrMb = mb := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
  have heV4 : e4 regTrV = v.val := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heV3
  have hsBp : HasSlice enc
      (base + (treeLargeHeader T L)[20]'(by rw [length_treeLargeHeader]; decide))
      (treeBpPad T L) := lay.chunkSlice 0 (by decide)
  have hfitBp : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
    rw [length_treeBpPad hL T]
    have h1 := Nat.mul_le_mul_right (treeB2 L) (Nat.succ_le_of_lt hmb_lt)
    have h2 : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [Nat.succ_mul, h2] at h1; exact h1
  obtain ⟨_, evBaseBp4⟩ := evalTrBase S_work scratch text lay hE4 hw henc 20 (by decide) (by decide)
  obtain ⟨_, evB2_4⟩ := evalTrHdrEq S_work scratch text lay hE4 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evPat4⟩ := evalExpr_eReadArr evBaseBp4 (evalDenseVar heMb4 hmb_w) evB2_4 hB2_w
    (hasSlice_slot_le hsBp hfitBp)
    (by have := hsBp.le_length; omega)
  rw [hasSlice_readBits hsBp hfitBp] at evPat4
  set pat := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
  have hpat_lt : pat < 2 ^ treeB2 L := readBits_lt_two_pow _ _ _
  have hpat_w : pat < 2 ^ w := evalExpr_val_lt evPat4
  set e5 := Function.update e4 regTrPat pat
  have hE5 := hE4.update_outside regTrPat pat (Or.inr (by decide))
  have heMb5 : e5 regTrMb = mb := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heMb4
  have heV5 : e5 regTrV = v.val := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heV4
  have heCnt5 : e5 regTrCnt = cnt := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; simp [e4]
  have hsLeaf : HasSlice enc
      (base + (treeLargeHeader T L)[36]'(by rw [length_treeLargeHeader]; decide))
      (selLeafTbl L) := lay.chunkSlice 16 (by decide)
  have hlrem_lt : v.val - cnt < treeB2 L := by
    simpa only [mb, hst2_eq, cStar, word, hrem2_eq, cnt] using hspec.2.2.1
  have hfinal_eq : mb * treeB2 L + selLeafVal (treeB2 L) pat (v.val - cnt) = openPos T v := by
    simpa only [mb, hst2_eq, cStar, word, hrem2_eq, cnt, pat] using hspec.2.2.2
  obtain ⟨_, evBaseLf5⟩ := evalTrBase S_work scratch text lay hE5 hw henc 36 (by decide) (by decide)
  obtain ⟨_, evB2_5a⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evB2_5b⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evWleaf5⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 14 (by decide) (treeWleaf L) rfl
  have hlf_idx_lt : pat * treeB2 L + (v.val - cnt) < 2 ^ treeB2 L * treeB2 L := by
    have h1 := Nat.mul_le_mul_right (treeB2 L) (Nat.succ_le_of_lt hpat_lt)
    rw [Nat.succ_mul] at h1; omega
  have hlf_fit : (pat * treeB2 L + (v.val - cnt)) * treeWleaf L + treeWleaf L ≤
      (selLeafTbl L).length := by
    rw [length_selLeafTbl]
    have h1 := Nat.mul_le_mul_right (treeWleaf L) (Nat.succ_le_of_lt hlf_idx_lt)
    rwa [Nat.succ_mul] at h1
  have hlf_idx_w : pat * treeB2 L + (v.val - cnt) < 2 ^ w := by
    have h1 : 1 ≤ treeWleaf L := by simp only [treeWleaf_eq]; omega
    have h2 := Nat.mul_le_mul_left (pat * treeB2 L + (v.val - cnt)) h1
    have h3 := hsLeaf.le_length; omega
  have evLfIdx := evalExpr_eAdd
    (evalExpr_eMul (evalDenseVar (env := e5) (v := regTrPat) (val := pat) (by simp [e5]) hpat_w)
      evB2_5b (by omega))
    (evalExpr_eSub (evalDenseVar heV5 hv_w) (evalDenseVar heCnt5 (by omega)))
    hlf_idx_w
  obtain ⟨_, evLeaf⟩ := evalExpr_eReadArr evBaseLf5 evLfIdx evWleaf5 hWleaf_w
    (hasSlice_slot_le hsLeaf hlf_fit)
    (by have := hsLeaf.le_length; omega)
  rw [selLeafTbl_get hL hsLeaf hpat_lt hlrem_lt] at evLeaf
  have hopen_w : openPos T v < 2 ^ w := lt_trans (openPos_lt T v) (by omega)
  have evRes := evalExpr_eAdd
    (evalExpr_eMul (evalDenseVar heMb5 hmb_w) evB2_5a (by omega)) evLeaf (by omega)
  rw [hfinal_eq] at evRes
  exact ⟨_, evalExpr_letIn evWord (evalExpr_letIn evCStar (evalExpr_letIn evMb
    (evalExpr_letIn evCnt (evalExpr_letIn evPat4 evRes))))⟩

private theorem s1Dense_rel_bound {m L g₁ u : ℕ} (_hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    (hsp1 : s1IsSparse T L g₁ = false)
    (_hu1 : g₁ * treeG1 L ≤ u) (hu2 : u < (g₁ + 1) * treeG1 L) :
    treeOpenOrEnd T u - s1Start T L g₁ < 2 ^ treeWrel1 L := by
  have hspan_lt : s1Span T L g₁ < L ^ 5 := by
    simp only [s1IsSparse_eq] at hsp1
    exact Nat.lt_of_not_ge (of_decide_eq_false hsp1)
  have hmono := treeOpenOrEnd_mono T (u := u) (v := (g₁ + 1) * treeG1 L) hu2.le
  have hL5_lt : L ^ 5 < 2 ^ treeWrel1 L := by
    have h1 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h2 := Nat.pow_lt_pow_left h1 (by decide : 5 ≠ 0)
    rw [← Nat.pow_mul, show (Nat.log 2 L + 1) * 5 = 5 * Nat.log 2 L + 5 by ring] at h2
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by simp only [treeWrel1_eq]; omega))
  simp only [s1Span_eq, s1Start_eq] at hspan_lt ⊢; omega

/-! ## L1-dense branch evaluator -/

private theorem evalTreeSelectL1Dense {m L w S_work base : ℕ} {enc : List Bool}
    {T : RootedTreeDFS m} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {v : Fin (m + 1)}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hsp1 : s1IsSparse T L (v.val / treeG1 L) = false)
    (hg₁_lt : v.val / treeG1 L < treeNG1 m L)
    (hrem1_lt_cnt : v.val % treeG1 L < s1Count m L (v.val / treeG1 L))
    (heG1 : env regTrG1 = v.val / treeG1 L)
    (heRem1 : env regTrRem1 = v.val % treeG1 L)
    (hePtr1 : env regTrPtr1 =
      (treeS1Ptr T L)[v.val / treeG1 L]'(by simp [treeS1Ptr_eq, hg₁_lt]))
    (heV : env regTrV = v.val) :
    ∃ t, evalExpr w enc S_work scratch text env
      (RamExpr.letIn regTrSt1 (eReadArr (eTrBase 23) (.var regTrG1) (eTrHdr 5))
      (RamExpr.letIn regTrPayPtr1 (eReadArr (eTrBase 26) (.var regTrG1) (eTrHdr 6))
      (RamExpr.letIn regTrG2 (eDiv (.var regTrRem1) (eTrHdr 4))
      (RamExpr.letIn regTrRem2 (eMod (.var regTrRem1) (eTrHdr 4))
      (RamExpr.letIn regTrRecB
        (eAdd (eAdd (eTrBase 28) (.var regTrPtr1)) (eMul (.var regTrG2) (eTrHdr 12)))
      (RamExpr.letIn regTrRel2 (.readBits (.var regTrRecB) (eTrHdr 10))
      (RamExpr.letIn regTrSp2
        (.readBits (eAdd (.var regTrRecB) (eTrHdr 10)) (.const 1))
      (RamExpr.letIn regTrLocOff
        (.readBits (eAdd (eAdd (.var regTrRecB) (eTrHdr 10)) (.const 1)) (eTrHdr 11))
      (RamExpr.letIn regTrPayB
        (eAdd (eAdd (eTrBase 29) (.var regTrPayPtr1)) (.var regTrLocOff))
        (.ite (.eq (.var regTrSp2) (.const 1))
          (eAdd (.var regTrSt1) (eReadArr (.var regTrPayB) (.var regTrRem2) (eTrHdr 10)))
          (RamExpr.letIn regTrWord (.readBits (.var regTrPayB) (eTrHdr 8))
          (RamExpr.letIn regTrCStar
            (eReadArr (eTrBase 35)
              (eAdd (eMul (.var regTrWord) (eTrHdr 4)) (.var regTrRem2)) (eTrHdr 14))
          (RamExpr.letIn regTrMb
            (eAdd (eDiv (eAdd (.var regTrSt1) (.var regTrRel2)) (eTrHdr 0)) (.var regTrCStar))
          (RamExpr.letIn regTrCnt
            (eAdd (eReadArr (eTrBase 21) (eDiv (.var regTrMb) (eTrHdr 1)) (eTrHdr 5))
              (eReadArr (eTrBase 22) (.var regTrMb) (eTrHdr 7)))
          (RamExpr.letIn regTrPat (eReadArr (eTrBase 20) (.var regTrMb) (eTrHdr 0))
            (eAdd (eMul (.var regTrMb) (eTrHdr 0))
              (eReadArr (eTrBase 36)
                (eAdd (eMul (.var regTrPat) (eTrHdr 0))
                  (eSub (.var regTrV) (.var regTrCnt)))
                (eTrHdr 14)))))))))))))))))) = some (openPos T v, t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨hw50, h6Lw, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨_, hWpos_w, hWptr_w, _, _, _, hWrel1_w, hWoff2_w, _, _⟩ :=
    treeLarge_bitwidth_bounds hL h6Lw
  have hw1 : 1 ≤ w := by omega
  have hG1_pos : 0 < treeG1 L := by simp only [treeG1_eq]; positivity
  have hG2_pos : 0 < treeG2 L := by simp only [treeG2_eq]; omega
  obtain ⟨hm_lt, h2m_lt, hN_w⟩ := treeSelect_pos_bounds hL hL_eq hw
  have hbnds := length_encodeTreeLarge_bounds T (hL_eq ▸ hL)
  rw [← hL_eq] at hbnds; dsimp only at hbnds
  set g₁ := v.val / treeG1 L
  set rem1 := v.val % treeG1 L
  set ptr1 := (treeS1Ptr T L)[g₁]'(by simp [treeS1Ptr_eq, hg₁_lt])
  have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
  have hg₁_w : g₁ < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hv_w
  have hrem1_w : rem1 < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hv_w
  have hptr1_eq : ptr1 = (((s1L2DirList T L).take g₁).map List.length).sum := by
    change (treeS1Ptr T L)[g₁]'(by simp [treeS1Ptr_eq, hg₁_lt]) = _
    simp only [treeS1Ptr_eq, List.getElem_map, List.getElem_range, hsp1, Bool.false_eq_true,
      ↓reduceIte]
  have hsDirAll : HasSlice enc
      (base + (treeLargeHeader T L)[28]'(by rw [length_treeLargeHeader]; decide))
      (s1L2DirList T L).flatten := lay.chunkSlice 8 (by decide)
  have hptr1_w : ptr1 < 2 ^ w := by
    have h1 := tree_list_sum_take_le (s1L2DirList T L) g₁ List.length
    rw [← List.length_flatten (L := s1L2DirList T L)] at h1
    have h2 := hsDirAll.le_length; rw [hptr1_eq]; omega
  have hsSt1 : HasSlice enc
      (base + (treeLargeHeader T L)[23]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWpos L) ((List.range (treeNG1 m L)).map (s1Start T L))) :=
    lay.chunkSlice 3 (by decide)
  obtain ⟨_, evBaseSt1⟩ := evalTrBase
    S_work scratch text lay hEnv hw henc 23 (by decide) (by decide)
  obtain ⟨_, evWpos⟩ := evalTrHdrEq
    S_work scratch text lay hEnv hw henc 5 (by decide) (treeWpos L) rfl
  have hst1_fit := encodeArray_slot_fit (W := treeWpos L) (b := g₁)
    (xs := (List.range (treeNG1 m L)).map (s1Start T L)) (by simp [hg₁_lt])
  obtain ⟨_, evSt1⟩ := evalExpr_eReadArr evBaseSt1 (evalDenseVar heG1 hg₁_w) evWpos hWpos_w
    (hasSlice_slot_le hsSt1 hst1_fit)
    (by have := hsSt1.le_length; omega)
  have hst1_lt : s1Start T L g₁ < 2 ^ treeWpos L := by
    simp only [s1Start_eq, treeOpenOrEnd_eq]
    split_ifs with hlt
    · exact lt_trans (openPos_lt T ⟨_, hlt⟩) h2m_lt
    · exact h2m_lt
  have hst1_rd := hasSlice_readBits_encodeArray hsSt1 (i := g₁) (by simp [hg₁_lt])
    (by simp only [List.getElem_map, List.getElem_range]; exact hst1_lt)
  simp only [List.getElem_map, List.getElem_range] at hst1_rd
  rw [hst1_rd] at evSt1
  set st1 := s1Start T L g₁
  have hst1_w : st1 < 2 ^ w := evalExpr_val_lt evSt1
  set e5 := Function.update env regTrSt1 st1
  have hE5 := hEnv.update_outside regTrSt1 st1 (Or.inr (by decide))
  have heG1_5 : e5 regTrG1 = g₁ := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heG1
  have heRem1_5 : e5 regTrRem1 = rem1 := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heRem1
  have hePtr1_5 : e5 regTrPtr1 = ptr1 := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact hePtr1
  have heV5 : e5 regTrV = v.val := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heV
  have hsPayPtr1 : HasSlice enc
      (base + (treeLargeHeader T L)[26]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWptr L) (treeS1PayPtr T L)) := lay.chunkSlice 6 (by decide)
  have hpp1_len : (treeS1PayPtr T L).length = treeNG1 m L := by simp [treeS1PayPtr_eq]
  obtain ⟨_, evBasePP1⟩ := evalTrBase S_work scratch text lay hE5 hw henc 26 (by decide) (by decide)
  obtain ⟨_, evWptr5⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 6 (by decide) (treeWptr L) rfl
  have hpp1_fit := encodeArray_slot_fit (W := treeWptr L) (b := g₁) (by rw [hpp1_len]; exact hg₁_lt)
  obtain ⟨_, evPP1⟩ := evalExpr_eReadArr evBasePP1 (evalDenseVar heG1_5 hg₁_w) evWptr5 hWptr_w
    (hasSlice_slot_le hsPayPtr1 hpp1_fit)
    (by have := hsPayPtr1.le_length; omega)
  have hpp1_lt : (treeS1PayPtr T L)[g₁]'(by rw [hpp1_len]; exact hg₁_lt) < 2 ^ treeWptr L := by
    simp only [treeS1PayPtr_eq, List.getElem_map, List.getElem_range]
    have h1 := tree_list_sum_take_le (s1L2PayListAll T L) g₁ List.length
    rw [← List.length_flatten (L := s1L2PayListAll T L)] at h1
    exact lt_of_le_of_lt h1 hbnds.2.2.2.2
  rw [hasSlice_readBits_encodeArray hsPayPtr1 (i := g₁)
    (by rw [hpp1_len]; exact hg₁_lt) hpp1_lt] at evPP1
  set payPtr1 := (treeS1PayPtr T L)[g₁]'(by rw [hpp1_len]; exact hg₁_lt)
  have hpp1_w : payPtr1 < 2 ^ w := evalExpr_val_lt evPP1
  set e6 := Function.update e5 regTrPayPtr1 payPtr1
  have hE6 := hE5.update_outside regTrPayPtr1 payPtr1 (Or.inr (by decide))
  have heRem1_6 : e6 regTrRem1 = rem1 := by
    dsimp only [e6]; rw [Function.update_of_ne (by decide)]; exact heRem1_5
  have hePtr1_6 : e6 regTrPtr1 = ptr1 := by
    dsimp only [e6]; rw [Function.update_of_ne (by decide)]; exact hePtr1_5
  have heSt1_6 : e6 regTrSt1 = st1 := by
    dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
  have heV6 : e6 regTrV = v.val := by
    dsimp only [e6]; rw [Function.update_of_ne (by decide)]; exact heV5
  set g₂ := rem1 / treeG2 L
  set rem2 := rem1 % treeG2 L
  have hg₂_lt : g₂ < s1NSub m L g₁ := by
    simp only [g₂, s1NSub_eq]
    rw [Nat.div_lt_iff_lt_mul hG2_pos]
    have hdm := Nat.div_add_mod (s1Count m L g₁ + treeG2 L - 1) (treeG2 L)
    have hmd := Nat.mod_lt (s1Count m L g₁ + treeG2 L - 1) hG2_pos
    rw [Nat.mul_comm] at hdm; omega
  have hg₂_w : g₂ < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hrem1_w
  have hrem2_w : rem2 < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hrem1_w
  obtain ⟨_, evG2_6⟩ := evalTrHdrEq S_work scratch text lay hE6 hw henc 4 (by decide) (treeG2 L) rfl
  have evG2 := evalExpr_eDiv (evalDenseVar heRem1_6 hrem1_w) evG2_6
  set e7 := Function.update e6 regTrG2 g₂
  have hE7 := hE6.update_outside regTrG2 g₂ (Or.inr (by decide))
  have heRem1_7 : e7 regTrRem1 = rem1 := by
    dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heRem1_6
  obtain ⟨_, evG2_7⟩ := evalTrHdrEq S_work scratch text lay hE7 hw henc 4 (by decide) (treeG2 L) rfl
  have evRem2 := evalExpr_eMod (evalDenseVar heRem1_7 hrem1_w) evG2_7
  set e8 := Function.update e7 regTrRem2 rem2
  have hE8 := hE7.update_outside regTrRem2 rem2 (Or.inr (by decide))
  have hePtr1_8 : e8 regTrPtr1 = ptr1 := by
    dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hePtr1_6
  have heG2_8 : e8 regTrG2 = g₂ := by
    dsimp only [e8]; rw [Function.update_of_ne (by decide)]; simp [e7]
  have hePayPtr1_8 : e8 regTrPayPtr1 = payPtr1 := by
    dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; simp [e6]
  have heSt1_8 : e8 regTrSt1 = st1 := by
    dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heSt1_6
  have heV8 : e8 regTrV = v.val := by
    dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heV6
  have hsDirG1 : HasSlice enc
      (base + (treeLargeHeader T L)[28]'(by rw [length_treeLargeHeader]; decide) + ptr1)
      (s1L2DirChunk T L g₁) := by
    rw [hptr1_eq]
    have h1 := hasSlice_flatten_get hsDirAll (i := g₁) (by simp [s1L2DirList_eq, hg₁_lt])
    simpa [s1L2DirList_eq] using h1
  have hdirChunk_eq : s1L2DirChunk T L g₁ =
      ((List.range (s1NSub m L g₁)).map (s2DirRecord T L g₁)).flatten := by
    simp [s1L2DirChunk_eq, hsp1]
  rw [hdirChunk_eq] at hsDirG1
  have hrecOff_eq : ((((List.range (s1NSub m L g₁)).map (s2DirRecord T L g₁)).take g₂).map
      List.length).sum = g₂ * treeWl2Rec L := by
    rw [← List.map_take, List.map_map]
    have hgen : ∀ k ≤ s1NSub m L g₁,
        (((List.range (s1NSub m L g₁)).take k).map
          (List.length ∘ s2DirRecord T L g₁)).sum = k * treeWl2Rec L := by
      intro k hk
      have htk : (List.range (s1NSub m L g₁)).take k = List.range k := by
        apply List.ext_getElem (by simp; omega); intro i _ _; simp
      rw [htk]; clear htk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Function.comp_apply, length_s2DirRecord, ih (by omega),
          Nat.add_mul, Nat.one_mul]
    exact hgen g₂ hg₂_lt.le
  set recB := base + (treeLargeHeader T L)[28]'(by rw [length_treeLargeHeader]; decide) +
    ptr1 + g₂ * treeWl2Rec L
  have hsRec : HasSlice enc recB (s2DirRecord T L g₁ g₂) := by
    have h1 := hasSlice_flatten_get hsDirG1 (i := g₂) (by simp [hg₂_lt])
    rw [hrecOff_eq] at h1; simpa [recB] using h1
  have hrecB_le : recB + treeWl2Rec L ≤ enc.length := by
    have := hsRec.le_length; rwa [length_s2DirRecord] at this
  obtain ⟨_, evBaseDir8⟩ := evalTrBase
    S_work scratch text lay hE8 hw henc 28 (by decide) (by decide)
  obtain ⟨_, evWl2Rec8⟩ := evalTrHdrEq
    S_work scratch text lay hE8 hw henc 12 (by decide) (treeWl2Rec L) rfl
  have evRecB := evalExpr_eAdd
    (evalExpr_eAdd evBaseDir8 (evalDenseVar hePtr1_8 hptr1_w) (by omega))
    (evalExpr_eMul (evalDenseVar heG2_8 hg₂_w) evWl2Rec8 (by omega)) (by omega)
  set e9 := Function.update e8 regTrRecB recB
  have hE9 := hE8.update_outside regTrRecB recB (Or.inr (by decide))
  have hrel2_lt : s2Start T L g₁ g₂ - st1 < 2 ^ treeWrel1 L := by
    simp only [s2Start_eq]
    refine s1Dense_rel_bound hL T hsp1 (Nat.le_add_right _ _) ?_
    have hsub_le : g₂ * treeG2 L < treeG1 L := by
      have hdm := Nat.div_add_mod rem1 (treeG2 L)
      have hlt := Nat.mod_lt v.val hG1_pos
      dsimp only [g₂, rem1] at hdm ⊢; rw [Nat.mul_comm] at hdm; omega
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hsRel2 : HasSlice enc recB (encodeNat (treeWrel1 L) (s2Start T L g₁ g₂ - st1)) :=
    hasSlice_left (hasSlice_left hsRec)
  have hsSp2 : HasSlice enc (recB + treeWrel1 L)
      (encodeNat 1 (if s2IsSparse T L g₁ g₂ then 1 else 0)) := by
    have h1 := hasSlice_right (hasSlice_left hsRec); rwa [length_encodeNat] at h1
  have hsLocOff : HasSlice enc (recB + treeWrel1 L + 1)
      (encodeNat (treeWoff2 L) (s2LocalOff T L g₁ g₂)) := by
    have h1 := hasSlice_right hsRec
    rwa [List.length_append, length_encodeNat, length_encodeNat, ← Nat.add_assoc] at h1
  obtain ⟨_, evWrel1_9⟩ := evalTrHdrEq
    S_work scratch text lay hE9 hw henc 10 (by decide) (treeWrel1 L) rfl
  have evRel2 := evalExpr_readBits
    (evalDenseVar (env := e9) (v := regTrRecB) (val := recB) (by simp [e9]) (by omega))
    evWrel1_9 hWrel1_w (by have := hsRel2.le_length; rwa [length_encodeNat] at this)
  rw [hasSlice_readBits_encodeNat hsRel2 hrel2_lt] at evRel2
  set rel2 := s2Start T L g₁ g₂ - st1
  set e10 := Function.update e9 regTrRel2 rel2
  have hE10 := hE9.update_outside regTrRel2 rel2 (Or.inr (by decide))
  have heRecB_10 : e10 regTrRecB = recB := by
    dsimp only [e10]; rw [Function.update_of_ne (by decide)]; simp [e9]
  obtain ⟨_, evWrel1_10⟩ := evalTrHdrEq
    S_work scratch text lay hE10 hw henc 10 (by decide) (treeWrel1 L) rfl
  have evSp2 := evalExpr_readBits
    (evalExpr_eAdd (evalDenseVar heRecB_10 (by omega)) evWrel1_10
      (by have := hsSp2.le_length; rw [length_encodeNat] at this; omega))
    (evalDenseConst
      (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e10 1
        (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
    (by have := hsSp2.le_length; rwa [length_encodeNat] at this)
  rw [hasSlice_readBits_encodeNat hsSp2 (by split_ifs <;> decide)] at evSp2
  set sp2 := if s2IsSparse T L g₁ g₂ = true then 1 else 0
  set e11 := Function.update e10 regTrSp2 sp2
  have hE11 := hE10.update_outside regTrSp2 sp2 (Or.inr (by decide))
  have heRecB_11 : e11 regTrRecB = recB := by
    dsimp only [e11]; rw [Function.update_of_ne (by decide)]; exact heRecB_10
  obtain ⟨_, evWrel1_11⟩ := evalTrHdrEq
    S_work scratch text lay hE11 hw henc 10 (by decide) (treeWrel1 L) rfl
  obtain ⟨_, evWoff2_11⟩ := evalTrHdrEq
    S_work scratch text lay hE11 hw henc 11 (by decide) (treeWoff2 L) rfl
  have evLocOff := evalExpr_readBits
    (evalExpr_eAdd
      (evalExpr_eAdd (evalDenseVar heRecB_11 (by omega)) evWrel1_11
        (by have := hsSp2.le_length; rw [length_encodeNat] at this; omega))
      (evalDenseConst
        (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e11 1
          (Nat.one_lt_two_pow (by omega : w ≠ 0)))
      (by have := hsLocOff.le_length; rw [length_encodeNat] at this; omega))
    evWoff2_11 hWoff2_w (by have := hsLocOff.le_length; rwa [length_encodeNat] at this)
  rw [hasSlice_readBits_encodeNat hsLocOff (s2LocalOff_lt hL T)] at evLocOff
  set locOff := s2LocalOff T L g₁ g₂
  have hlocOff_w : locOff < 2 ^ w := evalExpr_val_lt evLocOff
  set e12 := Function.update e11 regTrLocOff locOff
  have hE12 := hE11.update_outside regTrLocOff locOff (Or.inr (by decide))
  have hePayPtr1_12 : e12 regTrPayPtr1 = payPtr1 := by
    dsimp only [e12, e11, e10, e9]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hePayPtr1_8
  have hsPayAll : HasSlice enc
      (base + (treeLargeHeader T L)[29]'(by rw [length_treeLargeHeader]; decide))
      (s1L2PayListAll T L).flatten := lay.chunkSlice 9 (by decide)
  have hpp1_eq : payPtr1 = (((s1L2PayListAll T L).take g₁).map List.length).sum := by
    simp [payPtr1, treeS1PayPtr_eq]
  have hsPayG1 : HasSlice enc
      (base + (treeLargeHeader T L)[29]'(by rw [length_treeLargeHeader]; decide) + payPtr1)
      (s1L2PayList T L g₁).flatten := by
    rw [hpp1_eq]
    have h1 := hasSlice_flatten_get hsPayAll (i := g₁) (by simp [s1L2PayListAll_eq, hg₁_lt])
    simpa [s1L2PayListAll_eq, s1L2PayChunk_eq] using h1
  set payB := base + (treeLargeHeader T L)[29]'(by rw [length_treeLargeHeader]; decide) +
    payPtr1 + locOff
  have hsPay : HasSlice enc payB (s2PayChunk T L g₁ g₂) := by
    have h1 := hasSlice_flatten_get hsPayG1 (i := g₂) (by simp [s1L2PayList_eq, hsp1, hg₂_lt])
    simpa [s1L2PayList_eq, hsp1, payB, locOff, s2LocalOff_eq] using h1
  have hpayB_le : payB + (s2PayChunk T L g₁ g₂).length ≤ enc.length := hsPay.le_length
  obtain ⟨_, evBasePay12⟩ := evalTrBase
    S_work scratch text lay hE12 hw henc 29 (by decide) (by decide)
  have evPayB := evalExpr_eAdd
    (evalExpr_eAdd evBasePay12 (evalDenseVar hePayPtr1_12 hpp1_w) (by omega))
    (evalDenseVar (env := e12) (v := regTrLocOff) (val := locOff) (by simp [e12]) hlocOff_w)
    (by omega)
  set e13 := Function.update e12 regTrPayB payB
  have hE13 := hE12.update_outside regTrPayB payB (Or.inr (by decide))
  have heSp2_13 : e13 regTrSp2 = sp2 := by
    dsimp only [e13, e12]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; simp [e11]
  have heSt1_13 : e13 regTrSt1 = st1 := by
    dsimp only [e13, e12, e11, e10, e9]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
    exact heSt1_8
  have heRem2_13 : e13 regTrRem2 = rem2 := by
    dsimp only [e13, e12, e11, e10, e9]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
    simp [e8]
  have heRel2_13 : e13 regTrRel2 = rel2 := by
    dsimp only [e13, e12, e11]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; simp [e10]
  have heV13 : e13 regTrV = v.val := by
    dsimp only [e13, e12, e11, e10, e9]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
    exact heV8
  have evCmpSp2 := evalExpr_eq hw1 (evalDenseVar heSp2_13 (by dsimp [sp2]; split_ifs <;> omega))
    (evalDenseConst
      (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e13 1
        (Nat.one_lt_two_pow (by omega : w ≠ 0)))
  have hbody13 : ∃ t, evalExpr w enc S_work scratch text e13
      (.ite (.eq (.var regTrSp2) (.const 1))
        (eAdd (.var regTrSt1) (eReadArr (.var regTrPayB) (.var regTrRem2) (eTrHdr 10)))
        (RamExpr.letIn regTrWord (.readBits (.var regTrPayB) (eTrHdr 8))
        (RamExpr.letIn regTrCStar
          (eReadArr (eTrBase 35)
            (eAdd (eMul (.var regTrWord) (eTrHdr 4)) (.var regTrRem2)) (eTrHdr 14))
        (RamExpr.letIn regTrMb
          (eAdd (eDiv (eAdd (.var regTrSt1) (.var regTrRel2)) (eTrHdr 0)) (.var regTrCStar))
        (RamExpr.letIn regTrCnt
          (eAdd (eReadArr (eTrBase 21) (eDiv (.var regTrMb) (eTrHdr 1)) (eTrHdr 5))
            (eReadArr (eTrBase 22) (.var regTrMb) (eTrHdr 7)))
        (RamExpr.letIn regTrPat (eReadArr (eTrBase 20) (.var regTrMb) (eTrHdr 0))
          (eAdd (eMul (.var regTrMb) (eTrHdr 0))
            (eReadArr (eTrBase 36)
              (eAdd (eMul (.var regTrPat) (eTrHdr 0))
                (eSub (.var regTrV) (.var regTrCnt)))
              (eTrHdr 14))))))))) = some (openPos T v, t) := by
    cases hsp2 : s2IsSparse T L g₁ g₂
    · have hsp2_0 : sp2 = 0 := by simp [sp2, hsp2]
      simp only [hsp2_0, Nat.zero_ne_one, ↓reduceIte] at evCmpSp2
      obtain ⟨_, evD⟩ := evalTreeSelectL2Dense lay hE13 hw henc hsp2 hsPay (by simp)
        heSt1_13 heRel2_13 heRem2_13 heV13
      exact ⟨_, evalExpr_ite_false evCmpSp2 evD⟩
    · have hsp2_1 : sp2 = 1 := by simp [sp2, hsp2]
      simp only [hsp2_1, ↓reduceIte] at evCmpSp2
      have hrem1_dm2 : g₂ * treeG2 L + rem2 = rem1 := by
        dsimp only [g₂, rem2]; have := Nat.div_add_mod rem1 (treeG2 L); rwa [Nat.mul_comm] at this
      have hv_dm1 : g₁ * treeG1 L + rem1 = v.val := by
        dsimp only [g₁, rem1]; have := Nat.div_add_mod v.val (treeG1 L); rwa [Nat.mul_comm] at this
      have hv_dm2 : g₁ * treeG1 L + g₂ * treeG2 L + rem2 = v.val := by omega
      have hrem2_lt_cnt : rem2 < s2Count m L g₁ g₂ := by
        simp only [s2Count_eq]
        exact lt_min (Nat.mod_lt rem1 hG2_pos) (by have := v.isLt; omega)
      have hst1_le_open : st1 ≤ openPos T v := by
        have h1 := treeOpenOrEnd_mono T (u := g₁ * treeG1 L) (v := v.val) (by omega)
        simpa only [st1, s1Start_eq, treeOpenOrEnd_eq, v.isLt, ↓reduceDIte] using h1
      have hpay_eq : s2PayChunk T L g₁ g₂ =
          encodeArray (treeWrel1 L) ((List.range (s2Count m L g₁ g₂)).map fun i =>
            treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L + i) - st1) := by
        simp [s2PayChunk_eq, hsp2, st1]
      rw [hpay_eq] at hsPay
      obtain ⟨_, evWrel1_13⟩ := evalTrHdrEq
        S_work scratch text lay hE13 hw henc 10 (by decide) (treeWrel1 L) rfl
      have hfit2 := encodeArray_slot_fit (W := treeWrel1 L) (b := rem2)
        (xs := (List.range (s2Count m L g₁ g₂)).map fun i =>
          treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L + i) - st1) (by simp [hrem2_lt_cnt])
      obtain ⟨_, evOff2⟩ := evalExpr_eReadArr
        (evalDenseVar (env := e13) (v := regTrPayB) (val := payB) (by simp [e13]) (by omega))
        (evalDenseVar heRem2_13 hrem2_w) evWrel1_13 hWrel1_w
        (hasSlice_slot_le hsPay hfit2)
        (by have := hsPay.le_length; omega)
      have hrelV_lt : treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L + rem2) - st1 <
          2 ^ treeWrel1 L := by
        refine s1Dense_rel_bound hL T hsp1 (by omega) ?_
        have hlt := Nat.mod_lt v.val hG1_pos
        dsimp only [rem1] at hrem1_dm2; rw [Nat.add_mul, Nat.one_mul]; omega
      have hrd := hasSlice_readBits_encodeArray hsPay (i := rem2) (by simp [hrem2_lt_cnt])
        (by simp only [List.getElem_map, List.getElem_range]; exact hrelV_lt)
      simp only [List.getElem_map, List.getElem_range, hv_dm2, treeOpenOrEnd_eq, v.isLt,
        ↓reduceDIte, Fin.eta] at hrd
      rw [hrd] at evOff2
      have hopen_w : openPos T v < 2 ^ w := lt_trans (openPos_lt T v) (by omega)
      have evRes := evalExpr_eAdd (evalDenseVar heSt1_13 hst1_w) evOff2 (by omega)
      rw [show st1 + (openPos T v - st1) = openPos T v by omega] at evRes
      exact ⟨_, evalExpr_ite_true evCmpSp2 (by decide) evRes⟩
  obtain ⟨_, evB13⟩ := hbody13
  exact ⟨_, evalExpr_letIn evSt1 (evalExpr_letIn evPP1 (evalExpr_letIn evG2
    (evalExpr_letIn evRem2 (evalExpr_letIn evRecB (evalExpr_letIn evRel2
      (evalExpr_letIn evSp2 (evalExpr_letIn evLocOff (evalExpr_letIn evPayB evB13))))))))⟩

/-! ## Top-level `evalTreeSelectV` -/

/-- Exact `O(1)` Word-RAM evaluation of `treeSelectVExpr` returning `openPos T v`. -/
theorem evalTreeSelectV {m L w S_work base : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {v : Fin (m + 1)}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (heV : env regTrV = v.val) :
    ∃ t, evalExpr w enc S_work scratch text env treeSelectVExpr = some (openPos T v, t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨hw50, h6Lw, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨_, hWpos_w, hWptr_w, _, _, _, _, _, _, _⟩ := treeLarge_bitwidth_bounds hL h6Lw
  have hw1 : 1 ≤ w := by omega
  have hG1_pos : 0 < treeG1 L := by simp only [treeG1_eq]; positivity
  obtain ⟨hm_lt, h2m_lt, hN_w⟩ := treeSelect_pos_bounds hL hL_eq hw
  have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
  have hbnds := length_encodeTreeLarge_bounds T (hL_eq ▸ hL)
  rw [← hL_eq] at hbnds; dsimp only at hbnds
  set g₁ := v.val / treeG1 L
  set rem1 := v.val % treeG1 L
  have hg₁_lt : g₁ < treeNG1 m L := by
    simp only [g₁, treeNG1_eq]
    rw [Nat.div_lt_iff_lt_mul hG1_pos]
    have hdm := Nat.div_add_mod (m + 1 + treeG1 L - 1) (treeG1 L)
    have hmd := Nat.mod_lt (m + 1 + treeG1 L - 1) hG1_pos
    rw [Nat.mul_comm] at hdm; have := v.isLt; omega
  have hg₁_w : g₁ < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hv_w
  have hrem1_w : rem1 < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hv_w
  obtain ⟨_, evG1_0⟩ := evalTrHdrEq
    S_work scratch text lay hEnv hw henc 3 (by decide) (treeG1 L) rfl
  have evG1 := evalExpr_eDiv (evalDenseVar heV hv_w) evG1_0
  set e1 := Function.update env regTrG1 g₁
  have hE1 := hEnv.update_outside regTrG1 g₁ (Or.inr (by decide))
  have heV1 : e1 regTrV = v.val := by
    dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact heV
  obtain ⟨_, evG1_1⟩ := evalTrHdrEq S_work scratch text lay hE1 hw henc 3 (by decide) (treeG1 L) rfl
  have evRem1 := evalExpr_eMod (evalDenseVar heV1 hv_w) evG1_1
  set e2 := Function.update e1 regTrRem1 rem1
  have hE2 := hE1.update_outside regTrRem1 rem1 (Or.inr (by decide))
  have heG1_2 : e2 regTrG1 = g₁ := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
  have heV2 : e2 regTrV = v.val := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; exact heV1
  have hsSp1 : HasSlice enc
      (base + (treeLargeHeader T L)[24]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray 1 ((List.range (treeNG1 m L)).map fun g =>
        if s1IsSparse T L g then 1 else 0)) := lay.chunkSlice 4 (by decide)
  obtain ⟨_, evBaseSp1⟩ := evalTrBase S_work scratch text lay hE2 hw henc 24 (by decide) (by decide)
  have hsp1_fit := encodeArray_slot_fit (W := 1) (b := g₁)
    (xs := (List.range (treeNG1 m L)).map fun g => if s1IsSparse T L g then 1 else 0)
    (by simp [hg₁_lt])
  obtain ⟨_, evSp1⟩ := evalExpr_eReadArr evBaseSp1 (evalDenseVar heG1_2 hg₁_w)
    (evalDenseConst
      (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 1
        (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
    (hasSlice_slot_le hsSp1 hsp1_fit)
    (by have := hsSp1.le_length; omega)
  have hsp1_val := hasSlice_readBits_encodeArray hsSp1 (i := g₁) (by simp [hg₁_lt])
    (by simp only [List.getElem_map, List.getElem_range]; split_ifs <;> decide)
  simp only [List.getElem_map, List.getElem_range] at hsp1_val
  rw [hsp1_val] at evSp1
  set sp1 := if s1IsSparse T L g₁ = true then 1 else 0
  set e3 := Function.update e2 regTrSp1 sp1
  have hE3 := hE2.update_outside regTrSp1 sp1 (Or.inr (by decide))
  have heG1_3 : e3 regTrG1 = g₁ := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heG1_2
  have heRem1_3 : e3 regTrRem1 = rem1 := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
  have heV3 : e3 regTrV = v.val := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heV2
  have hsPtr1 : HasSlice enc
      (base + (treeLargeHeader T L)[25]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWptr L) (treeS1Ptr T L)) := lay.chunkSlice 5 (by decide)
  have hptr1_len : (treeS1Ptr T L).length = treeNG1 m L := by simp [treeS1Ptr_eq]
  obtain ⟨_, evBasePtr1⟩ := evalTrBase
    S_work scratch text lay hE3 hw henc 25 (by decide) (by decide)
  obtain ⟨_, evWptr3⟩ := evalTrHdrEq
    S_work scratch text lay hE3 hw henc 6 (by decide) (treeWptr L) rfl
  have hptr1_fit := encodeArray_slot_fit (W := treeWptr L) (b := g₁)
    (by rw [hptr1_len]; exact hg₁_lt)
  obtain ⟨_, evPtr1⟩ := evalExpr_eReadArr evBasePtr1 (evalDenseVar heG1_3 hg₁_w) evWptr3 hWptr_w
    (hasSlice_slot_le hsPtr1 hptr1_fit)
    (by have := hsPtr1.le_length; omega)
  have hptr1_lt : (treeS1Ptr T L)[g₁]'(by rw [hptr1_len]; exact hg₁_lt) < 2 ^ treeWptr L := by
    simp only [treeS1Ptr_eq, List.getElem_map, List.getElem_range]
    split_ifs
    · have h1 := tree_list_sum_take_le (s1SparseList T L) g₁ List.length
      rw [← List.length_flatten (L := s1SparseList T L)] at h1
      exact lt_of_le_of_lt h1 hbnds.2.2.1
    · have h1 := tree_list_sum_take_le (s1L2DirList T L) g₁ List.length
      rw [← List.length_flatten (L := s1L2DirList T L)] at h1
      exact lt_of_le_of_lt h1 hbnds.2.2.2.1
  rw [hasSlice_readBits_encodeArray hsPtr1 (i := g₁)
    (by rw [hptr1_len]; exact hg₁_lt) hptr1_lt] at evPtr1
  set ptr1 := (treeS1Ptr T L)[g₁]'(by rw [hptr1_len]; exact hg₁_lt)
  have hptr1_w : ptr1 < 2 ^ w := evalExpr_val_lt evPtr1
  set e4 := Function.update e3 regTrPtr1 ptr1
  have hE4 := hE3.update_outside regTrPtr1 ptr1 (Or.inr (by decide))
  have heSp1_4 : e4 regTrSp1 = sp1 := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
  have heG1_4 : e4 regTrG1 = g₁ := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heG1_3
  have heRem1_4 : e4 regTrRem1 = rem1 := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heRem1_3
  have heV4 : e4 regTrV = v.val := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heV3
  have evCmpSp1 := evalExpr_eq hw1 (evalDenseVar heSp1_4 (by dsimp [sp1]; split_ifs <;> omega))
    (evalDenseConst
      (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e4 1
        (Nat.one_lt_two_pow (by omega : w ≠ 0)))
  have hv_dm1 : g₁ * treeG1 L + rem1 = v.val := by
    dsimp only [g₁, rem1]; have := Nat.div_add_mod v.val (treeG1 L); rwa [Nat.mul_comm] at this
  have hrem1_lt_cnt : rem1 < s1Count m L g₁ := by
    simp only [s1Count_eq]
    exact lt_min (Nat.mod_lt v.val hG1_pos) (by have := v.isLt; omega)
  cases hsp1 : s1IsSparse T L g₁
  · have hsp1_0 : sp1 = 0 := by simp [sp1, hsp1]
    simp only [hsp1_0, Nat.zero_ne_one, ↓reduceIte] at evCmpSp1
    obtain ⟨_, evD⟩ := evalTreeSelectL1Dense lay hE4 hw henc hsp1 hg₁_lt hrem1_lt_cnt
      heG1_4 heRem1_4 (by simp only [Function.update_self]; rfl) heV4
    exact ⟨_, evalExpr_letIn evG1 (evalExpr_letIn evRem1 (evalExpr_letIn evSp1
      (evalExpr_letIn evPtr1 (evalExpr_ite_false evCmpSp1 evD))))⟩
  · have hsp1_1 : sp1 = 1 := by simp [sp1, hsp1]
    simp only [hsp1_1, ↓reduceIte] at evCmpSp1
    have hsSpAll : HasSlice enc
        (base + (treeLargeHeader T L)[27]'(by rw [length_treeLargeHeader]; decide))
        (s1SparseList T L).flatten := lay.chunkSlice 7 (by decide)
    have hptr1_eq : ptr1 = (((s1SparseList T L).take g₁).map List.length).sum := by
      change (treeS1Ptr T L)[g₁]'(by rw [hptr1_len]; exact hg₁_lt) = _
      simp only [treeS1Ptr_eq, List.getElem_map, List.getElem_range, hsp1, ↓reduceIte]
    have hsSpG1 : HasSlice enc
        (base + (treeLargeHeader T L)[27]'(by rw [length_treeLargeHeader]; decide) + ptr1)
        (encodeArray (treeWpos L) ((List.range (s1Count m L g₁)).map fun i =>
          treeOpenOrEnd T (g₁ * treeG1 L + i))) := by
      rw [hptr1_eq]
      have h1 := hasSlice_flatten_get hsSpAll (i := g₁) (by simp [s1SparseList_eq, hg₁_lt])
      simpa [s1SparseList_eq, s1SparseChunk_eq, hsp1] using h1
    obtain ⟨_, evBaseSp7⟩ := evalTrBase
      S_work scratch text lay hE4 hw henc 27 (by decide) (by decide)
    obtain ⟨_, evWpos4⟩ := evalTrHdrEq
      S_work scratch text lay hE4 hw henc 5 (by decide) (treeWpos L) rfl
    have hfit1 := encodeArray_slot_fit (W := treeWpos L) (b := rem1)
      (xs := (List.range (s1Count m L g₁)).map fun i => treeOpenOrEnd T (g₁ * treeG1 L + i))
      (by simp [hrem1_lt_cnt])
    obtain ⟨_, evRes⟩ := evalExpr_eReadArr
      (evalExpr_eAdd evBaseSp7 (evalDenseVar (env := e4) (v := regTrPtr1) (val := ptr1)
        (by simp [e4]) hptr1_w) (by have := hsSpG1.le_length; omega))
      (evalDenseVar heRem1_4 hrem1_w) evWpos4 hWpos_w
      (hasSlice_slot_le hsSpG1 hfit1)
      (by have := hsSpG1.le_length; omega)
    have hrd := hasSlice_readBits_encodeArray hsSpG1 (i := rem1) (by simp [hrem1_lt_cnt]) (by
      simp only [List.getElem_map, List.getElem_range, hv_dm1, treeOpenOrEnd_eq, v.isLt,
        ↓reduceDIte]
      exact lt_trans (openPos_lt T v) h2m_lt)
    simp only [List.getElem_map, List.getElem_range, hv_dm1, treeOpenOrEnd_eq, v.isLt,
      ↓reduceDIte] at hrd
    rw [hrd] at evRes
    exact ⟨_, evalExpr_letIn evG1 (evalExpr_letIn evRem1 (evalExpr_letIn evSp1
      (evalExpr_letIn evPtr1 (evalExpr_ite_true evCmpSp1 (by decide) evRes))))⟩

end Papers.arxiv_1811_01248
