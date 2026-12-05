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

public import Papers.arxiv_1811_01248.SuccinctBitVectorSparseQueryCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Popcount Sparse Regime: `partialRank` and Master Encoding Theorem (Lemma 2)

This module proves exact `O(1)` Word-RAM evaluation of `sparseLargePartialRankExpr` and assembles
the serialized large-popcount sparse bitvector theorem `exists_sparseLarge_encoding` for Lemma 2
(`lemma:rrr`, `main.tex:171-174`).

## Main results

* `Papers.arxiv_1811_01248.exists_sparseLarge_encoding`: existence of a serialized bitvector
  encoding occupying `log₂ C(n, m) + O(m (log₂ L)² / √L) + O(log log n) + O(1)` bits with exact
  `O(1)` Word-RAM `select` and `partialRank`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

private theorem evalExpr_sparseLargePartialRankExpr {n w S_work base B_hdr pos : ℕ}
    {enc : List Bool} {f : Fin n → Bool} {D : SparseLargeData n (popcount f)}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    (hV : SparseLargeValid f D) (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n)
    (hBhdr_w : B_hdr ≤ w) (hhb_w : denseHb n ≤ w) (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : SparseLargeLayout enc f D base B_hdr)
    (hpos : pos < n)
    (eBase : env regDenseBase = base) (eHb : env regDenseHb = denseHb n)
    (eArg : env regDenseArg = pos) :
    ∃ t ≤ sparseLargePartialRankExpr.stepBound,
      evalExpr w enc S_work scratch text env sparseLargePartialRankExpr =
        some (partialRankVal f ⟨pos, hpos⟩, t) := by
  let m := popcount f
  have hL : 2 ^ 26 ≤ D.L := by have h := hV.hL_large; rwa [denseThresholdL_eq] at h
  have hm_lt_n : m < n := by
    have h1 : 1 ≤ (Nat.log 2 m + 2) ^ 18 := Nat.one_le_pow 18 _ (by omega)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right m h1) hn_gt
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 2 ^ 44 * 16 ^ 6)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have h64_w : 64 < 2 ^ w := by
    have : 64 < 2 ^ 44 * 16 ^ 6 := by norm_num
    exact lt_of_lt_of_le this
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
  have hn_w : n + 16 < 2 ^ w := by
    have h1 : n + 16 ≤ (n + 16) ^ 6 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    omega
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    have hLe : D.L = Nat.log 2 0 := by simpa only [m, h0] using hV.hL_eq
    simp only [Nat.log_zero_right] at hLe; omega
  have hq_w : D.q < 2 ^ w := by
    have : D.q < 2 ^ D.q := Nat.lt_two_pow_self
    have h2q : 2 ^ D.q ≤ n := by
      have h1 : 1 ≤ m * (D.L + 2) ^ 17 :=
        Nat.mul_pos hm_pos (Nat.one_le_pow 17 _ (by omega))
      exact (Nat.le_mul_of_pos_left (2 ^ D.q) h1).trans hV.hmK2q_le
    omega
  have hL2_w : D.L ^ 2 < 2 ^ w := by
    have h1 : D.L < n := by
      have : D.L < 2 ^ D.L := Nat.lt_two_pow_self
      have : 2 ^ D.L ≤ m := by rw [hV.hL_eq]; exact two_pow_log_le hm_pos
      omega
    have h2 : D.L ^ 2 ≤ (n + 16) ^ 6 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have h3 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    omega
  suffices h : ∃ t, evalExpr w enc S_work scratch text env sparseLargePartialRankExpr =
      some (partialRankVal f ⟨pos, hpos⟩, t) by
    obtain ⟨t, ht⟩ := h; exact ⟨t, evalExpr_steps_le ht, ht⟩
  refine evalWithSLHeader lay hBhdr_w hhb_w hw henc eBase eHb eArg (by omega) ?_
  intro e0 hEnv0 heArg0
  set h := pos / 2 ^ D.q
  set l := pos % 2 ^ D.q
  have evHVal := evalExpr_eShr
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      heArg0 (by omega))
    (evalDenseVar hEnv0.eQ hq_w)
  set e1 := Function.update e0 regSLH h
  have hEnv1 := hEnv0.update_outside regSLH h (Or.inr (Or.inr (by decide)))
  have heArg1 : e1 regSLArg = pos := by
    dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact heArg0
  have hh_le : h ≤ pos := Nat.div_le_self pos (2 ^ D.q)
  have hdiv_mod : h * 2 ^ D.q + l = pos := by
    have := Nat.div_add_mod pos (2 ^ D.q); rwa [Nat.mul_comm] at this
  have evLowVal := evalExpr_eSub
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      heArg1 (by omega))
    (evalExpr_eShl (evalDenseVar (env := e1) (v := regSLH) (val := h) (by simp [e1]) (by omega))
      (evalDenseVar hEnv1.eQ hq_w) (by omega))
  rw [show pos - h * 2 ^ D.q = l by omega] at evLowVal
  set e2 := Function.update e1 regSLLow l
  have hEnv2 := hEnv1.update_outside regSLLow l (Or.inr (Or.inr (by decide)))
  obtain ⟨hh_lt_M, hpr0_spec, hpr_pos_spec⟩ := hV.hpartialRank pos hpos
  have hM_le_n : D.M ≤ n := by
    have h2q : 1 ≤ 2 ^ D.q := Nat.one_le_two_pow
    have hlt := hV.hM2q_lt
    have h2 : D.M ≤ (n + 2 ^ D.q - 1) / 2 ^ D.q := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have h3 : (n + 2 ^ D.q - 1) / 2 ^ D.q ≤ n := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : 1 * n ≤ 2 ^ D.q * n := Nat.mul_le_mul_right n h2q
      omega
    exact h2.trans h3
  have hw_H : 64 * (D.M + 16) ^ 4 ≤ 2 ^ w := hw_dense_of_le hM_le_n hw
  have hM_le18 : D.M ≤ m * (Nat.log 2 m + 2) ^ 18 := by rw [← hV.hL_eq]; exact hV.hM_le_18
  set r1 := partialRankVal D.H ⟨h, hh_lt_M⟩
  obtain ⟨_, evR1⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
    (N := D.M) (env := e2)
    (evalSLBase hEnv2 17 (by decide) (by decide) (by omega) hBhdr_w henc)
    (by
      obtain ⟨t, ht⟩ := evalSLHdr hEnv2.update_denseBase 9 (by decide) (by omega) hBhdr_w henc
      rw [lay.h9] at ht; exact ⟨t, ht⟩)
    ⟨_, by
      set eTmp := Function.update (Function.update e2 regDenseBase
        (base + lay.hdr[17]'(by rw [lay.hhdr_len]; decide)))
        regDenseHb (denseHb D.M)
      have hH' : eTmp regSLH = h := by
        dsimp only [eTmp, e2]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e1]
      exact evalDenseVar hH' (by omega)⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (M_ref := m) D.H (by rw [hV.hpopH]; exact hV.hm'_le)
        hV.hm_le_M hM_le18).2 hw_H henc lay.hH eB eH).2.1 h hh_lt_M eA)
  set e3 := Function.update e2 regSLR1 r1
  have hEnv3 := hEnv2.update_outside regSLR1 r1 (Or.inr (Or.inr (by decide)))
  have hr1_le_m : r1 ≤ m := by
    have : r1 ≤ popcount D.H := by
      rcases eq_or_ne r1 0 with h0 | hne
      · omega
      · have h1 := ((partialRankVal_eq_iff D.H ⟨h, hh_lt_M⟩ r1).1).mpr ⟨hne, rfl⟩
        rw [partialRank1_apply] at h1
        cases hHt : D.H ⟨h, hh_lt_M⟩
        · simp only [hHt, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
        · simp only [hHt, ↓reduceIte] at h1
          have heq := Option.some.inj h1; rw [← heq]; exact rank1_le_popcount D.H h
    rw [hV.hpopH] at this; exact this.trans hV.hm'_le
  have evCond0 := evalExpr_eq hw1
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      (env := e3) (v := regSLR1) (val := r1) (by simp [e3]) (by omega))
    (evalDenseConst e3 0 (Nat.two_pow_pos _))
  by_cases hr1_0 : r1 = 0
  · simp only [hr1_0, ↓reduceIte] at evCond0
    have hf_false : f ⟨pos, hpos⟩ = false := hpr0_spec hr1_0
    have hpr_zero : partialRankVal f ⟨pos, hpos⟩ = 0 := by
      have hpr : partialRank1 f ⟨pos, hpos⟩ = none := by rw [partialRank1_apply, hf_false]; simp
      exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp hpr
    rw [hpr_zero]
    exact ⟨_, evalExpr_letIn evHVal (evalExpr_letIn evLowVal (evalExpr_letIn evR1
      (evalExpr_ite_true evCond0 (by norm_num) (evalDenseConst e3 0 (Nat.two_pow_pos _)))))⟩
  · simp only [hr1_0, ↓reduceIte] at evCond0
    have hr1_1 : 1 ≤ r1 := Nat.pos_of_ne_zero hr1_0
    obtain ⟨hr1_le, hst_lt_en, hen_le_m, hbucket_div, htrue_ex, hsmall_mphf, hbig_mphf⟩ :=
      hpr_pos_spec r1 rfl hr1_1
    set st := selPos (listToFinBoolNE D.cExt) r1
    set en := selPos (listToFinBoolNE D.cExt) (r1 + 1)
    set cr := en - st
    have hcExt_max : max 1 D.cExt.length = m + 1 := by rw [hV.hcExt_len]; omega
    have hcExt_pop : popcount (listToFinBoolNE D.cExt) = D.m' + 1 := by
      rw [popcount_listToFinBoolNE, hV.hcExt_cnt]
    obtain ⟨hpop_c, _, hw_c⟩ := dense_small_ready (listToFinBoolNE D.cExt) (by omega) hw
    have hpop_c' : popcount (listToFinBoolNE D.cExt) ≤ m + 1 := by omega
    have hN_c' : max 1 D.cExt.length ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 := by
      rw [hcExt_max]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hhb_c : denseHb (max 1 D.cExt.length) = denseHb (m + 1) := by rw [hcExt_max]
    -- Compute `st`, `en`, `cr`
    obtain ⟨_, evSt⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
      (N := max 1 D.cExt.length) (env := e3)
      (evalSLBase hEnv3 18 (by decide) (by decide) (by omega) hBhdr_w henc)
      (by
        obtain ⟨t, ht⟩ := evalSLHdr hEnv3.update_denseBase 10 (by decide) (by omega) hBhdr_w henc
        rw [lay.h10, ← hhb_c] at ht; exact ⟨t, ht⟩)
      ⟨_, by
        set eTmp := Function.update (Function.update e3 regDenseBase
          (base + lay.hdr[18]'(by rw [lay.hhdr_len]; decide)))
          regDenseHb (denseHb (max 1 D.cExt.length))
        have hR1' : eTmp regSLR1 = r1 := by
          dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; simp [e3]
        exact evalDenseVar hR1' (by omega)⟩
      (fun env' eB eH eA =>
        ((dense_bitvector_exists (M_ref := m + 1) (listToFinBoolNE D.cExt) hpop_c' (by omega)
          hN_c').2 hw_c henc lay.hcExt eB eH).2.2 r1 hr1_1 (by rw [hcExt_pop]; omega) eA)
    set e4 := Function.update e3 regSLSt st
    have hEnv4 := hEnv3.update_outside regSLSt st (Or.inr (Or.inr (by decide)))
    obtain ⟨_, evEn⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
      (N := max 1 D.cExt.length) (env := e4)
      (evalSLBase hEnv4 18 (by decide) (by decide) (by omega) hBhdr_w henc)
      (by
        obtain ⟨t, ht⟩ := evalSLHdr hEnv4.update_denseBase 10 (by decide) (by omega) hBhdr_w henc
        rw [lay.h10, ← hhb_c] at ht; exact ⟨t, ht⟩)
      ⟨_, by
        set eTmp := Function.update (Function.update e4 regDenseBase
          (base + lay.hdr[18]'(by rw [lay.hhdr_len]; decide)))
          regDenseHb (denseHb (max 1 D.cExt.length))
        have hR1' : eTmp regSLR1 = r1 := by
          dsimp only [eTmp, e4]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e3]
        exact evalExpr_eAdd (evalDenseVar hR1' (by omega))
          (evalDenseConst eTmp 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)⟩
      (fun env' eB eH eA =>
        ((dense_bitvector_exists (M_ref := m + 1) (listToFinBoolNE D.cExt) hpop_c' (by omega)
          hN_c').2 hw_c henc lay.hcExt eB eH).2.2 (r1 + 1) (by omega) (by rw [hcExt_pop]; omega) eA)
    set e5 := Function.update e4 regSLEn en
    have hEnv5 := hEnv4.update_outside regSLEn en (Or.inr (Or.inr (by decide)))
    have evCr := evalExpr_eSub
      (evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        (env := e5) (v := regSLEn) (val := en) (by simp [e5]) (by omega))
      (evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        (env := e5) (v := regSLSt) (val := st)
        (by dsimp only [e5]; rw [Function.update_of_ne (by decide)]; simp [e4]) (by omega))
    set e6 := Function.update e5 regSLCr cr
    have hEnv6 := hEnv5.update_outside regSLCr cr (Or.inr (Or.inr (by decide)))
    have heArg6 : e6 regSLArg = pos := by
      dsimp only [e6, e5, e4, e3, e2]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact heArg1
    have heR1_6 : e6 regSLR1 = r1 := by
      dsimp only [e6, e5, e4]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; simp [e3]
    have heSt6 : e6 regSLSt = st := by
      dsimp only [e6, e5]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e4]
    have heLow6 : e6 regSLLow = l := by
      dsimp only [e6, e5, e4, e3]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e2]
    -- Evaluate candidate `δ_cand` (`0` if `cr = 1`, else MPHF lookup)
    have hcand : ∃ δ_cand t_cand,
        evalExpr w enc S_work scratch text e6
          (.ite (.eq (.var regSLCr) (.const 1)) (.const 0)
            (RamExpr.letIn regSLZ
              (eMod (eMod (eMul (eSLHdr 3) (eMod (.var regSLArg) (eSLHdr 2))) (eSLHdr 2))
                (eSLHdr 4))
              (RamExpr.letIn regSLT
                (.ite (.lt (.var regSLCr) (.var regSLL2)) (.const 0)
                  (callDense denseRankExpr (eSLBase 19) (eSLHdr 11)
                    (eSub (.var regSLR1) (.const 1))))
                callMphfFromSL))) = some (δ_cand, t_cand) ∧
        (∀ δ < cr, selPos f (st + δ + 1) = pos → δ_cand = δ) := by
      have evCr1 := evalExpr_eq hw1
        (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
          (env := e6) (v := regSLCr) (val := cr) (by simp [e6]) (by omega))
        (evalDenseConst e6 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
      by_cases hcr1 : cr = 1
      · simp only [hcr1, ↓reduceIte] at evCr1
        refine ⟨0, _, evalExpr_ite_true evCr1 (by norm_num)
          (evalDenseConst e6 0 (Nat.two_pow_pos _)), ?_⟩
        intro δ hδ _; omega
      · simp only [hcr1, ↓reduceIte] at evCr1
        have hcr2 : 2 ≤ cr := by omega
        -- Compute `z = ((a₀ * (pos % p)) % p) % U`
        set z := ((D.a₀ * (pos % D.p)) % D.p) % (m ^ 2 + 1)
        have hz_lt : z < m ^ 2 + 1 := Nat.mod_lt _ (by omega)
        obtain ⟨_, evA0⟩ := evalSLHdr (S_work := S_work) (scratch := scratch) (text := text)
          hEnv6 3 (by decide) (by omega) hBhdr_w henc
        rw [lay.h3] at evA0
        obtain ⟨_, evP1⟩ := evalSLHdr (S_work := S_work) (scratch := scratch) (text := text)
          hEnv6 2 (by decide) (by omega) hBhdr_w henc
        rw [lay.h2] at evP1
        obtain ⟨_, evP2⟩ := evalSLHdr (S_work := S_work) (scratch := scratch) (text := text)
          hEnv6 2 (by decide) (by omega) hBhdr_w henc
        rw [lay.h2] at evP2
        obtain ⟨_, evU⟩ := evalSLHdr (S_work := S_work) (scratch := scratch) (text := text)
          hEnv6 4 (by decide) (by omega) hBhdr_w henc
        rw [lay.h4] at evU
        have hp_sq_w : D.p * D.p < 2 ^ w := by
          have hlog_le : Nat.log 2 n + 1 ≤ n + 16 := by
            have := Nat.lt_two_pow_self (n := Nat.log 2 n)
            have : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
            omega
          have h1 : D.p ≤ 2 ^ 20 * (n + 16) ^ 3 := by
            have hp_le := hV.hp_le
            have hA : 2 ^ 20 ≤ 2 ^ 20 * (n + 16) ^ 3 :=
              Nat.le_mul_of_pos_right _ (by positivity)
            have hB : 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2) ≤ 2 ^ 20 * (n + 16) ^ 3 := by
              have hm2 : m ^ 2 ≤ (n + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have h3 : m ^ 2 * (Nat.log 2 n + 1) ≤ (n + 16) ^ 3 := by
                calc m ^ 2 * (Nat.log 2 n + 1) ≤ (n + 16) ^ 2 * (n + 16) :=
                      Nat.mul_le_mul hm2 hlog_le
                  _ = (n + 16) ^ 3 := by ring
              have hpos3 : 0 < (n + 16) ^ 3 := by positivity
              omega
            exact hp_le.trans (max_le hA hB)
          have h2 : D.p * D.p ≤ 2 ^ 40 * (n + 16) ^ 6 := by
            calc D.p * D.p ≤ (2 ^ 20 * (n + 16) ^ 3) * (2 ^ 20 * (n + 16) ^ 3) :=
                  Nat.mul_le_mul h1 h1
              _ = 2 ^ 40 * (n + 16) ^ 6 := by ring
          have h3 : 2 ^ 40 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
            have : 0 < (n + 16) ^ 6 := by positivity
            omega
          exact lt_of_le_of_lt h2 (lt_of_lt_of_le h3 hw)
        have ha0_mul_w : D.a₀ * (pos % D.p) < 2 ^ w := by
          have h1 : D.a₀ * (pos % D.p) < D.p * D.p :=
            Nat.mul_lt_mul'' hV.ha0_lt (Nat.mod_lt pos hV.hp_prime.pos)
          exact lt_trans h1 hp_sq_w
        have evZ := evalExpr_eMod (evalExpr_eMod (evalExpr_eMul evA0
          (evalExpr_eMod (evalDenseVar heArg6 (by omega)) evP1) ha0_mul_w) evP2) evU
        set e7 := Function.update e6 regSLZ z
        have hEnv7 := hEnv6.update_outside regSLZ z (Or.inr (Or.inr (by decide)))
        have heCr7 : e7 regSLCr = cr := by
          dsimp only [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]
        have heR1_7 : e7 regSLR1 = r1 := by
          dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heR1_6
        have evLtL2 := evalExpr_lt hw1
          (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
            heCr7 (by omega))
          (evalDenseVar hEnv7.eL2 hL2_w)
        by_cases hsm : cr < D.L ^ 2
        · simp only [hsm, ↓reduceIte] at evLtL2
          obtain ⟨ht0_sz, hspec0⟩ := hsmall_mphf hcr2 hsm
          have evT := evalExpr_ite_true
            (f := callDense denseRankExpr (eSLBase 19) (eSLHdr 11)
              (eSub (.var regSLR1) (.const 1)))
            evLtL2 (by norm_num) (evalDenseConst e7 0 (Nat.two_pow_pos _))
          set e8 := Function.update e7 regSLT 0
          have hEnv8 := hEnv7.update_outside regSLT 0 (Or.inr (Or.inr (by decide)))
          have heZ8 : e8 regSLZ = z := by
            dsimp only [e8]; rw [Function.update_of_ne (by decide)]; simp [e7]
          obtain ⟨res, _, evM, hM_spec⟩ := evalCallMphfFromSL hV hn_gt hBhdr_w hw henc lay hEnv8
            (t := 0) (by rw [hV.htables_len]; omega) ht0_sz hz_lt heZ8 (by simp)
          refine ⟨res, _, evalExpr_ite_false evCr1
            (evalExpr_letIn evZ (evalExpr_letIn evT evM)), ?_⟩
          intro δ hδ hpos_eq
          exact hM_spec δ (hspec0 δ hδ hpos_eq)
        · simp only [hsm, ↓reduceIte] at evLtL2
          obtain ⟨hrkB1, hu_lt, htu_sz, hspecu⟩ := hbig_mphf (by omega)
          have hisBig_le_n : max 1 D.isBig.length ≤ n := by
            have := hV.hisBig_len; have := hV.hm'_le; omega
          obtain ⟨hpop_ib, hN_ib, hw_ib⟩ :=
            dense_small_ready (listToFinBoolNE D.isBig) hisBig_le_n hw
          set t := rank1 (listToFinBoolNE D.isBig) (r1 - 1)
          obtain ⟨_, evRkB⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
            (text := text) (N := max 1 D.isBig.length) (env := e7)
            (evalSLBase hEnv7 19 (by decide) (by decide) (by omega) hBhdr_w henc)
            (by
              obtain ⟨t', ht'⟩ :=
                evalSLHdr hEnv7.update_denseBase 11 (by decide) (by omega) hBhdr_w henc
              rw [lay.h11] at ht'; exact ⟨t', ht'⟩)
            ⟨_, by
              set eTmp := Function.update (Function.update e7 regDenseBase
                (base + lay.hdr[19]'(by rw [lay.hhdr_len]; decide)))
                regDenseHb (denseHb (max 1 D.isBig.length))
              have hR1' : eTmp regSLR1 = r1 := by
                dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide)]; exact heR1_7
              exact evalExpr_eSub (evalDenseVar hR1' (by omega))
                (evalDenseConst eTmp 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))⟩
            (fun env' eB eH eA =>
              ((dense_bitvector_exists (listToFinBoolNE D.isBig) hpop_ib le_rfl hN_ib).2
                hw_ib henc lay.hisBig eB eH).1 (r1 - 1) (by have := hV.hisBig_len; omega) eA)
          have evT := evalExpr_ite_false (t := .const 0) evLtL2 evRkB
          set e8 := Function.update e7 regSLT t
          have hEnv8 := hEnv7.update_outside regSLT t (Or.inr (Or.inr (by decide)))
          have heZ8 : e8 regSLZ = z := by
            dsimp only [e8]; rw [Function.update_of_ne (by decide)]; simp [e7]
          have ht_eq : 1 + (rank1 (listToFinBoolNE D.isBig) (r1 - 1) - 1) = t := by
            dsimp only [t]; omega
          have ht_len : t < D.tables.length := by rw [hV.htables_len]; omega
          have ht_sz : 1 ≤ D.tables[t].size := by simpa only [ht_eq] using htu_sz
          obtain ⟨res, _, evM, hM_spec⟩ := evalCallMphfFromSL hV hn_gt hBhdr_w hw henc lay hEnv8
            ht_len ht_sz hz_lt heZ8 (by simp)
          refine ⟨res, _, evalExpr_ite_false evCr1
            (evalExpr_letIn evZ (evalExpr_letIn evT evM)), ?_⟩
          intro δ hδ hpos_eq
          have hmem := hspecu δ hδ hpos_eq
          exact hM_spec δ (by simpa only [ht_eq] using hmem)
    obtain ⟨δ_cand, _, evCand, hcand_spec⟩ := hcand
    have hδc_w : δ_cand < 2 ^ w := evalExpr_val_lt evCand
    set e7 := Function.update e6 regSLCandDelta δ_cand
    have hEnv7 := hEnv6.update_outside regSLCandDelta δ_cand (Or.inr (Or.inr (by decide)))
    have evLtCr := evalExpr_lt hw1
      (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
        (env := e7) (v := regSLCandDelta) (val := δ_cand) (by simp [e7]) hδc_w)
      (evalDenseVar (env := e7) (v := regSLCr) (val := cr)
        (by dsimp only [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]) (by omega))
    have hbody : ∃ t, evalExpr w enc S_work scratch text e7
        (.ite (.lt (.var regSLCandDelta) (.var regSLCr))
          (RamExpr.letIn regSLI (eAdd (.var regSLSt) (.var regSLCandDelta))
            (.ite (.eq sparseLargeRecoverLowExpr (.var regSLLow))
              (eAdd (.var regSLI) (.const 1)) (.const 0)))
          (.const 0)) = some (partialRankVal f ⟨pos, hpos⟩, t) := by
      by_cases hδ_lt : δ_cand < cr
      · simp only [hδ_lt, ↓reduceIte] at evLtCr
        set i := st + δ_cand
        have hi_lt : i < m := by omega
        have heSt7 : e7 regSLSt = st := by
          dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heSt6
        have evI := evalExpr_eAdd
          (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
            heSt7 (by omega))
          (evalDenseVar (env := e7) (v := regSLCandDelta) (val := δ_cand) (by simp [e7]) hδc_w)
          (by omega)
        set e8 := Function.update e7 regSLI i
        have hEnv8 := hEnv7.update_outside regSLI i (Or.inr (Or.inr (by decide)))
        have heR1_8 : e8 regSLR1 = r1 := by
          dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact heR1_6
        have heSt8 : e8 regSLSt = st := by
          dsimp only [e8]; rw [Function.update_of_ne (by decide)]; exact heSt7
        have heCr8 : e8 regSLCr = cr := by
          dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; simp [e6]
        have heLow8 : e8 regSLLow = l := by
          dsimp only [e8, e7]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact heLow6
        have hrk_cExt_i : rank1 (listToFinBoolNE D.cExt) i = r1 :=
          rank1_eq_of_selPos_le_lt (listToFinBoolNE D.cExt) hr1_1 (by rw [hcExt_pop]; omega)
            (by omega) (by omega)
        obtain ⟨_, evLow⟩ := evalExpr_sparseLargeRecoverLowExpr
          (S_work := S_work) (scratch := scratch) (text := text) (r1 := r1) (st := st) (cr := cr)
          hV hn_gt hBhdr_w hw henc lay hEnv8
          hi_lt hrk_cExt_i.symm rfl rfl (by simp) heR1_8 heSt8 heCr8
        have evEqLow := evalExpr_eq hw1 evLow (evalDenseVar heLow8 (by omega))
        have hdiv_i : selPos f (i + 1) / 2 ^ D.q = h := hbucket_div i (by omega) (by omega)
        by_cases hmatch : selPos f (i + 1) % 2 ^ D.q = l
        · simp only [hmatch, ↓reduceIte] at evEqLow
          have hpos_eq : selPos f (i + 1) = pos := by
            have h1 := Nat.div_add_mod (selPos f (i + 1)) (2 ^ D.q)
            have h2 := Nat.div_add_mod pos (2 ^ D.q)
            rw [hdiv_i, hmatch] at h1; dsimp only [h, l] at h1; omega
          have hpr_eq : partialRankVal f ⟨pos, hpos⟩ = i + 1 := by
            have hs := (select1_eq_some_iff f (i + 1)
              ⟨selPos f (i + 1), selPos_lt f (by omega) (by omega)⟩).mp
              (select1_eq_some_selPos f (by omega) (by omega))
            have hfin : (⟨selPos f (i + 1), selPos_lt f (by omega) (by omega)⟩ : Fin n) =
                ⟨pos, hpos⟩ := Fin.ext hpos_eq
            rw [hfin] at hs
            have hpr : partialRank1 f ⟨pos, hpos⟩ = some (i + 1) := by
              rw [partialRank1_apply, hs.1, hs.2]; simp
            exact (((partialRankVal_eq_iff f ⟨pos, hpos⟩ (i + 1)).1).mp hpr).2
          rw [hpr_eq]
          exact ⟨_, evalExpr_ite_true evLtCr (by norm_num) (evalExpr_letIn evI
            (evalExpr_ite_true evEqLow (by norm_num)
              (evalExpr_eAdd (evalDenseVar (env := e8) (v := regSLI) (val := i)
                (by simp [e8]) (by omega))
                (evalDenseConst e8 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega))))⟩
        · simp only [hmatch, ↓reduceIte] at evEqLow
          have hf_false : f ⟨pos, hpos⟩ = false := by
            by_contra hne
            have hft : f ⟨pos, hpos⟩ = true := by cases hv : f ⟨pos, hpos⟩ <;> simp_all
            obtain ⟨δs, hδs, hsels⟩ := htrue_ex hft
            have hceq := hcand_spec δs hδs hsels
            subst hceq
            have : selPos f (i + 1) % 2 ^ D.q = l := by dsimp only [i, l]; rw [hsels]
            exact hmatch this
          have hpr_zero : partialRankVal f ⟨pos, hpos⟩ = 0 := by
            have hpr : partialRank1 f ⟨pos, hpos⟩ = none := by
              rw [partialRank1_apply, hf_false]; simp
            exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp hpr
          rw [hpr_zero]
          exact ⟨_, evalExpr_ite_true evLtCr (by norm_num) (evalExpr_letIn evI
            (evalExpr_ite_false evEqLow (evalDenseConst e8 0 (Nat.two_pow_pos _))))⟩
      · simp only [hδ_lt, ↓reduceIte] at evLtCr
        have hf_false : f ⟨pos, hpos⟩ = false := by
          by_contra hne
          have hft : f ⟨pos, hpos⟩ = true := by cases hv : f ⟨pos, hpos⟩ <;> simp_all
          obtain ⟨δs, hδs, hsels⟩ := htrue_ex hft
          have hceq := hcand_spec δs hδs hsels
          omega
        have hpr_zero : partialRankVal f ⟨pos, hpos⟩ = 0 := by
          have hpr : partialRank1 f ⟨pos, hpos⟩ = none := by rw [partialRank1_apply, hf_false]; simp
          exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp hpr
        rw [hpr_zero]
        exact ⟨_, evalExpr_ite_false evLtCr (evalDenseConst e7 0 (Nat.two_pow_pos _))⟩
    obtain ⟨_, evBody⟩ := hbody
    exact ⟨_, evalExpr_letIn evHVal (evalExpr_letIn evLowVal (evalExpr_letIn evR1
      (evalExpr_ite_false evCond0 (evalExpr_letIn evSt (evalExpr_letIn evEn
        (evalExpr_letIn evCr (evalExpr_letIn evCand evBody)))))))⟩

/-! ## Master large-popcount sparse encoding theorem -/

private theorem sixtyfour_mul_pow4_le_five_L {N L : ℕ} (hL : 2 ^ 26 ≤ L)
    (hN : N ≤ 2 ^ (L + 1) * (L + 2) ^ 18) :
    64 * (N + 16) ^ 4 ≤ 2 ^ (5 * L) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by decide) hL
  have hlog26 : 26 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) hL_pos.ne').mpr hL
  have hL_ge : 1000 ≤ L := le_trans (by decide) hL
  clear hL
  have hlogL_le : 72 * (Nat.log 2 L + 2) + 20 ≤ L := by
    clear hN
    have h1 : 2 ^ Nat.log 2 L ≤ L := two_pow_log_le hL_pos
    have h2 : 2 ^ Nat.log 2 L = 256 * 2 ^ (Nat.log 2 L - 8) := by
      have h8 : 8 + (Nat.log 2 L - 8) = Nat.log 2 L := by omega
      calc 2 ^ Nat.log 2 L = 2 ^ (8 + (Nat.log 2 L - 8)) := by rw [h8]
        _ = 2 ^ 8 * 2 ^ (Nat.log 2 L - 8) := Nat.pow_add 2 8 _
        _ = 256 * 2 ^ (Nat.log 2 L - 8) := by norm_num
    have h3 : Nat.log 2 L - 8 < 2 ^ (Nat.log 2 L - 8) := Nat.lt_two_pow_self
    omega
  set E := L + 1 + 18 * (Nat.log 2 L + 2)
  have h18 : (L + 2) ^ 18 ≤ 2 ^ (18 * (Nat.log 2 L + 2)) := by
    clear hN
    have h1 : L + 2 ≤ 2 ^ (Nat.log 2 L + 2) := by
      have ha : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
      have hb : 2 ^ (Nat.log 2 L + 2) = 2 * 2 ^ (Nat.log 2 L + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    calc (L + 2) ^ 18 ≤ (2 ^ (Nat.log 2 L + 2)) ^ 18 := Nat.pow_le_pow_left h1 18
      _ = 2 ^ (18 * (Nat.log 2 L + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hN_le : N ≤ 2 ^ E := by
    have hmul : 2 ^ (L + 1) * (L + 2) ^ 18 ≤ 2 ^ E := by
      dsimp only [E]; rw [Nat.pow_add 2 (L + 1)]
      exact Nat.mul_le_mul_left (2 ^ (L + 1)) h18
    exact hN.trans hmul
  clear hN h18
  have hN16 : N + 16 ≤ 2 ^ (E + 1) := by
    have hpow2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge16 : 16 ≤ 2 ^ E :=
      le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega))
    omega
  calc 64 * (N + 16) ^ 4
      ≤ 64 * (2 ^ (E + 1)) ^ 4 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hN16 4)
    _ = 2 ^ 6 * 2 ^ (4 * (E + 1)) := by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_mul, Nat.mul_comm _ 4]
    _ = 2 ^ (6 + 4 * (E + 1)) := (Nat.pow_add 2 6 _).symm
    _ ≤ 2 ^ (5 * L) := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)

private theorem denseHb_lt_sparseBhdr {n L : ℕ} (h16 : 16 < n) (hL : 2 ^ 26 ≤ L) :
    denseHb n < 5 * L + Nat.log 2 (Nat.log 2 n + 16) + 30 := by
  have hL_ge : 1000 ≤ L := le_trans (by decide) hL
  clear hL
  rw [denseHb_eq]
  have hlog16 : Nat.log 2 (n + 16) ≤ Nat.log 2 n + 1 := by
    have ha : n + 16 < 2 ^ (Nat.log 2 n + 2) := by
      have hlt := lt_two_pow_log_succ n
      have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha)
  have hb : 4 * Nat.log 2 (n + 16) + 64 < 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 4) := by
    have hlt := lt_two_pow_log_succ (Nat.log 2 n + 16)
    have h8 : 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 4) =
        8 * 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 1) := by
      calc 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 4)
          = 2 ^ (3 + (Nat.log 2 (Nat.log 2 n + 16) + 1)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 3 * 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 1) := Nat.pow_add 2 3 _
        _ = 8 * 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 1) := rfl
    omega
  have hc : Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) ≤ Nat.log 2 (Nat.log 2 n + 16) + 3 :=
    Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb)
  omega

private theorem sparseLarge_pay_lt_Bhdr {n m L l_dense l_rest : ℕ}
    (h16 : 16 < n) (hL : 2 ^ 26 ≤ L) (hm_pos : 1 ≤ m) (hm_lt : m < 2 ^ (L + 1))
    (hdense : l_dense < 8 * 2 ^ (5 * L))
    (hrest : l_rest ≤ m * Nat.log 2 n + 100 * m * (L + 5) + 100 * (L + 5)) :
    denseHb n + 41 * (5 * L + Nat.log 2 (Nat.log 2 n + 16) + 30) + l_dense + l_rest <
      2 ^ (5 * L + Nat.log 2 (Nat.log 2 n + 16) + 30) := by
  have hhb : denseHb n < 5 * L + Nat.log 2 (Nat.log 2 n + 16) + 30 :=
    denseHb_lt_sparseBhdr h16 hL
  have hL_ge : 1000 ≤ L := le_trans (by decide) hL
  clear hL
  set B_hdr := 5 * L + Nat.log 2 (Nat.log 2 n + 16) + 30
  set K := 5 * L + Nat.log 2 (Nat.log 2 n + 16) + 20
  have hrest_lt : l_rest < 2 ^ K := by
    have h1 : m * Nat.log 2 n < 2 ^ (L + Nat.log 2 (Nat.log 2 n + 16) + 2) := by
      have hln : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 1) :=
        lt_of_le_of_lt (by omega : Nat.log 2 n ≤ Nat.log 2 n + 16) (lt_two_pow_log_succ _)
      have hm := Nat.mul_lt_mul'' hm_lt hln
      rwa [← Nat.pow_add, show L + 1 + (Nat.log 2 (Nat.log 2 n + 16) + 1) =
        L + Nat.log 2 (Nat.log 2 n + 16) + 2 by ring] at hm
    have h2 : 100 * m * (L + 5) + 100 * (L + 5) < 2 ^ (2 * L + 10) := by
      have hL5 : L + 5 < 2 ^ L := by
        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
          calc 2 ^ L = 2 ^ (1 + (L - 1)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ 1 * 2 ^ (L - 1) := Nat.pow_add 2 1 _
            _ = 2 * 2 ^ (L - 1) := by rw [pow_one]
        have := Nat.lt_two_pow_self (n := L - 1)
        omega
      have hm2 : 200 * m < 200 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hm_lt (by decide)
      have hmul : (200 * m) * (L + 5) < (200 * 2 ^ (L + 1)) * 2 ^ L := Nat.mul_lt_mul'' hm2 hL5
      have hpow : (200 * 2 ^ (L + 1)) * 2 ^ L ≤ 2 ^ (2 * L + 10) := by
        have hp1 : 2 ^ (2 * L + 10) = 512 * (2 ^ (L + 1) * 2 ^ L) := by
          calc 2 ^ (2 * L + 10) = 2 ^ (9 + ((L + 1) + L)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ 9 * 2 ^ ((L + 1) + L) := Nat.pow_add 2 9 _
            _ = 512 * (2 ^ (L + 1) * 2 ^ L) := by rw [Nat.pow_add]
        have hp2 : 0 < 2 ^ (L + 1) * 2 ^ L := by positivity
        nlinarith only [hp1, hp2]
      have h100 : 100 * (L + 5) ≤ 100 * m * (L + 5) := by nlinarith only [hm_pos]
      nlinarith only [hmul, hpow, h100]
    have hpowA : 2 ^ (L + Nat.log 2 (Nat.log 2 n + 16) + 2) ≤ 2 ^ (K - 1) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
    have hpowB : 2 ^ (2 * L + 10) ≤ 2 ^ (K - 1) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
    have hpow2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
      calc 2 ^ K = 2 ^ (1 + (K - 1)) := congrArg (2 ^ ·) (by dsimp [K]; omega)
        _ = 2 ^ 1 * 2 ^ (K - 1) := Nat.pow_add 2 1 _
        _ = 2 * 2 ^ (K - 1) := by rw [pow_one]
    omega
  have hoff0_lt : denseHb n + 41 * B_hdr < 2 ^ K := by
    have h1 : 2 ^ K = 64 * 2 ^ (K - 6) := by
      calc 2 ^ K = 2 ^ (6 + (K - 6)) := congrArg (2 ^ ·) (by dsimp [K]; omega)
        _ = 2 ^ 6 * 2 ^ (K - 6) := Nat.pow_add 2 6 _
        _ = 64 * 2 ^ (K - 6) := rfl
    have h2 : K - 6 < 2 ^ (K - 6) := Nat.lt_two_pow_self
    dsimp only [B_hdr, K] at hhb h1 h2 ⊢; omega
  have h8_le : 8 * 2 ^ (5 * L) ≤ 2 ^ K := by
    have : 8 * 2 ^ (5 * L) = 2 ^ (3 + 5 * L) := (Nat.pow_add 2 3 (5 * L)).symm
    rw [this]; exact Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
  have hbig : 3 * 2 ^ K < 2 ^ B_hdr := by
    have h1 : 2 ^ B_hdr = 1024 * 2 ^ K := by
      calc 2 ^ B_hdr = 2 ^ (10 + K) := congrArg (2 ^ ·) (by dsimp [B_hdr, K]; omega)
        _ = 2 ^ 10 * 2 ^ K := Nat.pow_add 2 10 K
        _ = 1024 * 2 ^ K := rfl
    have hpos : 0 < 2 ^ K := by positivity
    omega
  omega

/-- Existence of a serialized encoding for any large-popcount sparse bitvector
(`denseThresholdL ≤ Nat.log 2 (popcount f)` and `popcount f * (Nat.log 2 (popcount f) + 2)^18 < n`)
occupying at most
`log₂ C(n, m) + 7·10⁸ · m · (log₂(L + 4))² / √(L + 4) + 60 · log₂(log₂(n + 16) + 4) + 10·C₀` bits,
with exact `O(1)` Word-RAM `select` and `partialRank`. -/
theorem exists_sparseLarge_encoding {n : ℕ} (f : Fin n → Bool)
    (hm_large : denseThresholdL ≤ Nat.log 2 (popcount f))
    (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n) :
    ∃ payload : List Bool,
      ((payload.length : ℝ) ≤
        Real.logb 2 (Nat.choose n (popcount f) : ℝ) +
          700000000 * (popcount f : ℝ) *
            (Real.logb 2 ((Nat.log 2 (popcount f) : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 (popcount f) : ℝ) + 4) +
          60 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) +
          10 * (denseSmallConst : ℝ)) ∧
      (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
        2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w →
        enc.length + 16 < 2 ^ w →
        HasSlice enc base payload →
        (∀ env : ℕ → ℕ,
          env regDenseBase = base → env regDenseHb = denseHb n →
          (∀ k, 1 ≤ k → k ≤ popcount f → env regDenseArg = k →
            ∃ t ≤ sparseLargeSelectExpr.stepBound,
              evalExpr w enc S_work scratch text env sparseLargeSelectExpr =
                some (selPos f k, t)) ∧
          (∀ pos (hpos : pos < n), env regDenseArg = pos →
            ∃ t ≤ sparseLargePartialRankExpr.stepBound,
              evalExpr w enc S_work scratch text env sparseLargePartialRankExpr =
                some (partialRankVal f ⟨pos, hpos⟩, t)))) := by
  let m := popcount f
  set L := Nat.log 2 m
  obtain ⟨D, hV, hspace⟩ := exists_sparseLargeData f hm_large hn_gt
  have hL_eq : D.L = L := hV.hL_eq
  have hL : 2 ^ 26 ≤ L := by have h := hm_large; rwa [denseThresholdL_eq] at h
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    have : L = 0 := by simp [L, h0]
    omega
  have hm_lt_n : m < n := by
    have h1 : 1 ≤ (L + 2) ^ 18 := Nat.one_le_pow 18 _ (by omega)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right m h1) hn_gt
  have h16m_lt_n : 16 * m < n := by
    have h1 : 16 ≤ (L + 2) ^ 18 :=
      le_trans (by norm_num : 16 ≤ 2 ^ 18) (Nat.pow_le_pow_left (by omega) 18)
    have h2 : 16 * m ≤ m * (L + 2) ^ 18 := by
      rw [Nat.mul_comm 16 m]; exact Nat.mul_le_mul_left m h1
    exact lt_of_le_of_lt h2 hn_gt
  have hL_le_logn : L ≤ Nat.log 2 (n + 16) := Nat.log_mono_right (by omega)
  have h2L_le_m : 2 ^ L ≤ m := two_pow_log_le hm_pos
  have hm_lt_2L1 : m < 2 ^ (L + 1) := lt_two_pow_log_succ m
  set Mmphf := mkMultiMphfData D.tables
  set B_p2 := 2 * D.L + 4
  set B_dir := 2 * D.L + 5
  set seedW := mphfSeedW D.L
  set B_hdr := 5 * L + Nat.log 2 (Nat.log 2 n + 16) + 30
  have hBhdr_lt_hb : B_hdr < 2 ^ denseHb n := by
    rw [denseHb_eq]
    have h1 : 4 * Nat.log 2 (n + 16) + 64 < 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 1) :=
      lt_two_pow_log_succ _
    have h2 : 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 2) =
        2 * 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : Nat.log 2 (Nat.log 2 n + 16) ≤ Nat.log 2 (n + 16) :=
      Nat.log_mono_right (by have := Nat.log_le_self 2 n; omega)
    omega
  -- Define all 24 payload chunks
  set c0 := encodeDense m D.H
  set c1 := encodeDense (m + 1) (listToFinBoolNE D.cExt)
  set c2 := encodeDense (max 1 D.isBig.length) (listToFinBoolNE D.isBig)
  set c3 := encodeDense (max 1 D.uBig.length) (listToFinBoolNE D.uBig)
  set c4 := D.nonBigLow
  set c5 := D.bigLow
  set c6 := encodeArray B_dir D.bigPrefCount
  set c7 := encodeArray B_dir D.bigSaved
  set c8 := encodeArray B_dir D.bigUOff
  set c9 := encodeArray B_dir D.bigJ
  set c10 := encodeDense (max 1 Mmphf.offBits.length) (listToFinBoolNE Mmphf.offBits)
  set c11 := encodeDense (max 1 Mmphf.occBits.length) (listToFinBoolNE Mmphf.occBits)
  set c12 := encodeDense (max 1 Mmphf.hasPair.length) (listToFinBoolNE Mmphf.hasPair)
  set c13 := encodeDense (max 1 Mmphf.isHeavy.length) (listToFinBoolNE Mmphf.isHeavy)
  set c14 := encodeArray (2 * seedW) Mmphf.smallSeeds
  set c15 := encodeArray B_p2 Mmphf.heavySeeds
  set c16 := Mmphf.deltaAll
  set c17 := encodeArray B_dir Mmphf.dirSize
  set c18 := encodeArray B_dir Mmphf.dirMult
  set c19 := encodeArray B_dir Mmphf.dirOffOneBase
  set c20 := encodeArray B_dir Mmphf.dirOccRankBase
  set c21 := encodeArray B_dir Mmphf.dirBucketBase
  set c22 := encodeArray B_dir Mmphf.dirDeltaOff
  set c23 := encodeArray B_dir Mmphf.dirDeltaW
  set dataChunks : List (List Bool) :=
    [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23]
  set off0 := denseHb n + 41 * B_hdr
  let offAt : ℕ → ℕ := fun k => off0 + ((dataChunks.take k).map List.length).sum
  set hdr : List ℕ :=
    [D.q, D.L ^ 2, D.p, D.a₀, m ^ 2 + 1, D.p₂, seedW, B_p2, B_dir,
     denseHb D.M, denseHb (m + 1), denseHb (max 1 D.isBig.length), denseHb (max 1 D.uBig.length),
     denseHb (max 1 Mmphf.offBits.length), denseHb (max 1 Mmphf.occBits.length),
     denseHb (max 1 Mmphf.hasPair.length), denseHb (max 1 Mmphf.isHeavy.length),
     offAt 0, offAt 1, offAt 2, offAt 3, offAt 4, offAt 5, offAt 6, offAt 7, offAt 8, offAt 9,
     offAt 10, offAt 11, offAt 12, offAt 13, offAt 14, offAt 15, offAt 16, offAt 17, offAt 18,
     offAt 19, offAt 20, offAt 21, offAt 22, offAt 23]
  have hhdr_len : hdr.length = 41 := by simp [hdr]
  set payload : List Bool :=
    encodeNat (denseHb n) B_hdr ++ encodeArray B_hdr hdr ++ dataChunks.flatten
  have hdata_len : dataChunks.flatten.length = sparseLargePayloadBits D := by
    have hsp : sparseLargePayloadBits D =
        (encodeDense m D.H).length +
        (encodeDense (m + 1) (listToFinBoolNE D.cExt)).length +
        (encodeDense (max 1 D.isBig.length) (listToFinBoolNE D.isBig)).length +
        (encodeDense (max 1 D.uBig.length) (listToFinBoolNE D.uBig)).length +
        D.nonBigLow.length + D.bigLow.length +
        (D.bigPrefCount.length + D.bigSaved.length + D.bigUOff.length + D.bigJ.length) * B_dir +
        (encodeDense (max 1 Mmphf.offBits.length) (listToFinBoolNE Mmphf.offBits)).length +
        (encodeDense (max 1 Mmphf.occBits.length) (listToFinBoolNE Mmphf.occBits)).length +
        (encodeDense (max 1 Mmphf.hasPair.length) (listToFinBoolNE Mmphf.hasPair)).length +
        (encodeDense (max 1 Mmphf.isHeavy.length) (listToFinBoolNE Mmphf.isHeavy)).length +
        Mmphf.smallSeeds.length * (2 * mphfSeedW D.L) +
        Mmphf.heavySeeds.length * B_p2 + Mmphf.deltaAll.length +
        (Mmphf.dirSize.length + Mmphf.dirMult.length + Mmphf.dirOffOneBase.length +
          Mmphf.dirOccRankBase.length + Mmphf.dirBucketBase.length +
          Mmphf.dirDeltaOff.length + Mmphf.dirDeltaW.length) * B_dir := rfl
    rw [hsp]
    dsimp only [dataChunks, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
      c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, seedW]
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      length_encodeArray, Nat.add_zero]
    ring
  have hpay_len : payload.length = off0 + sparseLargePayloadBits D := by
    simp only [payload, List.length_append, length_encodeNat, length_encodeArray, hhdr_len,
      hdata_len, off0]
  -- Bound `payload.length < 2 ^ B_hdr` so all offsets fit in `B_hdr` bits
  have hbound_enc : ∀ {N M_ref : ℕ} (g : Fin N → Bool),
      popcount g ≤ M_ref → M_ref ≤ N → N ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18 →
      N ≤ 2 ^ (L + 1) * (L + 2) ^ 18 → (encodeDense M_ref g).length < 2 ^ (5 * L) := by
    intro N M_ref g hp1 hm1 hn1 hN
    have h1 := length_encodeDense_lt_two_pow_w g hp1 hm1 hn1 (sixtyfour_mul_pow4_le_five_L hL hN)
    omega
  have hc0_lt : c0.length < 2 ^ (5 * L) := by
    have hM18 : D.M ≤ m * (L + 2) ^ 18 := by rw [← hL_eq]; exact hV.hM_le_18
    refine hbound_enc D.H (by rw [hV.hpopH]; exact hV.hm'_le) hV.hm_le_M hM18 ?_
    exact hM18.trans (Nat.mul_le_mul_right _ hm_lt_2L1.le)
  have h16m_cap : ∀ N, N ≤ 16 * m + 1 → N ≤ 2 ^ (L + 1) * (L + 2) ^ 18 := fun N hN => by
    have h1 : 17 ≤ (L + 2) ^ 18 :=
      le_trans (by norm_num : 17 ≤ 2 ^ 18) (Nat.pow_le_pow_left (by omega) 18)
    have h2 : 16 * m + 1 ≤ m * 17 := by omega
    exact hN.trans (h2.trans (Nat.mul_le_mul hm_lt_2L1.le h1))
  have hcAux_lt : ∀ (bs : List Bool), bs.length ≤ 16 * m →
      (encodeDense (max 1 bs.length) (listToFinBoolNE bs)).length < 2 ^ (5 * L) := fun bs hbs => by
    refine hbound_enc (listToFinBoolNE bs) ?_ le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
      (h16m_cap _ (by omega))
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hc1_lt : c1.length < 2 ^ (5 * L) := by
    have hmax : max 1 D.cExt.length = m + 1 := by rw [hV.hcExt_len]; omega
    have h1 := hcAux_lt D.cExt (by rw [hV.hcExt_len]; omega)
    simpa only [c1, hmax] using h1
  have hc2_lt : c2.length < 2 ^ (5 * L) :=
    hcAux_lt D.isBig (by have := hV.hisBig_len; have := hV.hm'_le; omega)
  have hc3_lt : c3.length < 2 ^ (5 * L) := hcAux_lt D.uBig (by have := hV.huBig_len; omega)
  have hc10_lt : c10.length < 2 ^ (5 * L) := hcAux_lt Mmphf.offBits hV.hMoff_le
  have hc11_lt : c11.length < 2 ^ (5 * L) := hcAux_lt Mmphf.occBits hV.hMocc_le
  have hc12_lt : c12.length < 2 ^ (5 * L) := hcAux_lt Mmphf.hasPair hV.hMhp_le
  have hc13_lt : c13.length < 2 ^ (5 * L) := hcAux_lt Mmphf.isHeavy hV.hMih_le
  -- Bound the remaining non-`encodeDense` pieces directly from `hV`
  have hq_le_logn : D.q ≤ Nat.log 2 n := by
    have h2q : 2 ^ D.q ≤ n := by
      have h1 : 1 ≤ m * (D.L + 2) ^ 17 :=
        Nat.mul_pos hm_pos (Nat.one_le_pow 17 _ (by omega))
      exact (Nat.le_mul_of_pos_left (2 ^ D.q) h1).trans hV.hmK2q_le
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2q
  have hnBig_le_m : D.isBig.count true ≤ m :=
    List.count_le_length.trans (hV.hisBig_len.le.trans hV.hm'_le)
  have hss_len_le : Mmphf.smallSeeds.length ≤ 16 * m := by
    have h1 : Mmphf.smallSeeds.length ≤ Mmphf.hasPair.length := by
      dsimp only [Mmphf]
      rw [mkMultiMphfData_smallSeeds, mkMultiMphfData_hasPair]
      rw [List.length_flatten, List.length_flatten, List.map_map, List.map_map]
      have hgen : ∀ (l : List SingleMphfData),
          (∀ d ∈ l, d.smallSeeds.length ≤ d.hasPair.length) →
          (l.map fun d => d.smallSeeds.length).sum ≤ (l.map fun d => d.hasPair.length).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hl a (by simp)
          have htl := ih (fun d hd => hl d (by simp [hd]))
          omega
      refine hgen D.tables fun d hd => ?_
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
      have hvt := hV.htables_valid t ht
      have h1 := hvt.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : D.tables[t].hasPair.count true ≤ D.tables[t].hasPair.length := List.count_le_length
      omega
    exact h1.trans hV.hMhp_le
  have hhs_len_le : Mmphf.heavySeeds.length ≤ 16 * m := by
    have h1 : Mmphf.heavySeeds.length ≤ Mmphf.isHeavy.length := by
      dsimp only [Mmphf]
      rw [mkMultiMphfData_heavySeeds, mkMultiMphfData_isHeavy]
      rw [List.length_flatten, List.length_flatten, List.map_map, List.map_map]
      have hgen : ∀ (l : List SingleMphfData),
          (∀ d ∈ l, d.heavySeeds.length ≤ d.isHeavy.length) →
          (l.map fun d => d.heavySeeds.length).sum ≤ (l.map fun d => d.isHeavy.length).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hl a (by simp)
          have htl := ih (fun d hd => hl d (by simp [hd]))
          omega
      refine hgen D.tables fun d hd => ?_
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
      have hvt := hV.htables_valid t ht
      have h1 := hvt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : D.tables[t].isHeavy.count true ≤ D.tables[t].isHeavy.length := List.count_le_length
      omega
    exact h1.trans hV.hMih_le
  have hseedW_le : 2 * seedW ≤ 2 * L + 4 := by
    have h1 : Nat.log 2 L ≤ L / 4 := by
      have hlog26 : 26 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hL
      have hle := two_pow_log_le (by omega : 0 < L)
      have hpow4 : 4 * Nat.log 2 L < 2 ^ Nat.log 2 L := by
        have h8 : 2 ^ Nat.log 2 L = 8 * 2 ^ (Nat.log 2 L - 3) := by
          calc 2 ^ Nat.log 2 L = 2 ^ (3 + (Nat.log 2 L - 3)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ 3 * 2 ^ (Nat.log 2 L - 3) := Nat.pow_add 2 3 _
            _ = 8 * 2 ^ (Nat.log 2 L - 3) := rfl
        have := Nat.lt_two_pow_self (n := Nat.log 2 L - 3)
        omega
      omega
    dsimp only [seedW]; rw [mphfSeedW_eq, hL_eq]; omega
  have hpay_lt_Bhdr : payload.length < 2 ^ B_hdr := by
    have hlow := hV.hlow_len_le
    have hdir_sum : c6.length + c7.length + c8.length + c9.length +
        c17.length + c18.length + c19.length + c20.length + c21.length +
        c22.length + c23.length ≤ 11 * (m + 1) * (2 * L + 5) := by
      have hlen_dir : D.bigPrefCount.length + D.bigSaved.length + D.bigUOff.length +
          D.bigJ.length + Mmphf.dirSize.length + Mmphf.dirMult.length +
          Mmphf.dirOffOneBase.length + Mmphf.dirOccRankBase.length + Mmphf.dirBucketBase.length +
          Mmphf.dirDeltaOff.length + Mmphf.dirDeltaW.length ≤ 11 * (m + 1) := by
        have h1 := hV.hbigPref_len; have h2 := hV.hbigSaved_len
        have h3 := hV.hbigUOff_len; have h4 := hV.hbigJ_len; have h5 := hV.htables_len
        simp only [Mmphf, mkMultiMphfData_dirSize, mkMultiMphfData_dirMult,
          mkMultiMphfData_dirOffOneBase, mkMultiMphfData_dirOccRankBase,
          mkMultiMphfData_dirBucketBase, mkMultiMphfData_dirDeltaOff, mkMultiMphfData_dirDeltaW,
          List.length_map, List.length_range]
        omega
      have hmul : (D.bigPrefCount.length + D.bigSaved.length + D.bigUOff.length + D.bigJ.length +
          Mmphf.dirSize.length + Mmphf.dirMult.length + Mmphf.dirOffOneBase.length +
          Mmphf.dirOccRankBase.length + Mmphf.dirBucketBase.length + Mmphf.dirDeltaOff.length +
          Mmphf.dirDeltaW.length) * (2 * L + 5) ≤ 11 * (m + 1) * (2 * L + 5) :=
        Nat.mul_le_mul_right _ hlen_dir
      simp only [c6, c7, c8, c9, c17, c18, c19, c20, c21, c22, c23, length_encodeArray, B_dir,
        hL_eq]
      nlinarith only [hmul]
    have hss_c14 : c14.length ≤ 16 * m * (2 * L + 4) := by
      simp only [c14, length_encodeArray]
      exact Nat.mul_le_mul hss_len_le hseedW_le
    have hhs_c15 : c15.length ≤ 16 * m * (2 * L + 4) := by
      simp only [c15, length_encodeArray, B_p2, hL_eq]
      exact Nat.mul_le_mul_right _ hhs_len_le
    have hmq_le : m * D.q ≤ m * Nat.log 2 n := Nat.mul_le_mul_left m hq_le_logn
    have hdense : c0.length + c1.length + c2.length + c3.length +
        c10.length + c11.length + c12.length + c13.length < 8 * 2 ^ (5 * L) := by
      linarith only [hc0_lt, hc1_lt, hc2_lt, hc3_lt, hc10_lt, hc11_lt, hc12_lt, hc13_lt]
    have hrest : c4.length + c5.length + c6.length + c7.length + c8.length + c9.length +
        c14.length + c15.length + c16.length + c17.length + c18.length + c19.length +
        c20.length + c21.length + c22.length + c23.length ≤
        m * Nat.log 2 n + 100 * m * (L + 5) + 100 * (L + 5) := by
      dsimp only [c4, c5, c16]
      rw [hL_eq] at hlow
      nlinarith only [hlow, hmq_le, hdir_sum, hss_c14, hhs_c15]
    have hpay_sum : payload.length = off0 + (c0.length + c1.length + c2.length + c3.length +
        c10.length + c11.length + c12.length + c13.length) +
        (c4.length + c5.length + c6.length + c7.length + c8.length + c9.length +
          c14.length + c15.length + c16.length + c17.length + c18.length + c19.length +
          c20.length + c21.length + c22.length + c23.length) := by
      rw [hpay_len, ← hdata_len]
      simp only [dataChunks, List.length_flatten, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      ring
    rw [hpay_sum]
    exact sparseLarge_pay_lt_Bhdr (by omega : 16 < n) hL hm_pos hm_lt_2L1 hdense hrest
  -- Verify all 41 header entries are `< 2 ^ B_hdr`
  have hhdr_lt : ∀ x ∈ hdr, x < 2 ^ B_hdr := by
    have hoff_lt : ∀ k ≤ 23, offAt k < 2 ^ B_hdr := fun k hk => by
      have hle : ((dataChunks.take k).map List.length).sum ≤ dataChunks.flatten.length := by
        rw [List.length_flatten]; exact list_sum_take_le dataChunks k List.length
      have : offAt k ≤ payload.length := by dsimp only [offAt]; omega
      omega
    have h2B_ge_5L : 2 ^ (5 * L) ≤ 2 ^ B_hdr :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega)
    have hq_lt : D.q < 2 ^ B_hdr := by
      have h1 : D.q < 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 1) :=
        lt_of_le_of_lt (by omega : D.q ≤ Nat.log 2 n + 16) (lt_two_pow_log_succ _)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega))
    have hL2_lt : D.L ^ 2 < 2 ^ B_hdr := by
      have h1 : L < 2 ^ L := Nat.lt_two_pow_self
      have h2 : L ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      rw [← Nat.pow_mul, Nat.mul_comm] at h2
      rw [hL_eq]
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega))
    have hp_lt : D.p < 2 ^ B_hdr := by
      have h1 : 2 ^ 20 < 2 ^ B_hdr := Nat.pow_lt_pow_right (by norm_num) (by dsimp [B_hdr]; omega)
      have h2 : 2 * (m ^ 2 * (Nat.log 2 n + 1) + 2) < 2 ^ B_hdr := by
        have hm2 : m ^ 2 < 2 ^ (2 * L + 2) := by
          have := Nat.pow_lt_pow_left hm_lt_2L1 (by norm_num : 2 ≠ 0)
          rwa [← Nat.pow_mul, show (L + 1) * 2 = 2 * L + 2 by ring] at this
        have hln : Nat.log 2 n + 1 < 2 ^ (Nat.log 2 (Nat.log 2 n + 16) + 1) :=
          lt_of_le_of_lt (by omega) (lt_two_pow_log_succ _)
        have hmul := Nat.mul_lt_mul'' hm2 hln
        rw [← Nat.pow_add] at hmul
        have hpow : 2 ^ (2 * L + 2 + (Nat.log 2 (Nat.log 2 n + 16) + 1) + 2) ≤ 2 ^ B_hdr :=
          Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega)
        have h4 : 2 ^ (2 * L + 2 + (Nat.log 2 (Nat.log 2 n + 16) + 1) + 2) =
            4 * 2 ^ (2 * L + 2 + (Nat.log 2 (Nat.log 2 n + 16) + 1)) := by
          rw [Nat.pow_add]; ring
        have hpos : 1 ≤ 2 ^ (2 * L + 2 + (Nat.log 2 (Nat.log 2 n + 16) + 1)) := Nat.one_le_two_pow
        omega
      exact lt_of_le_of_lt hV.hp_le (max_lt h1 h2)
    have ha0_lt : D.a₀ < 2 ^ B_hdr := lt_trans hV.ha0_lt hp_lt
    have hU_lt : m ^ 2 + 1 < 2 ^ B_hdr := by
      have hm2 : m ^ 2 < 2 ^ (2 * L + 2) := by
        have := Nat.pow_lt_pow_left hm_lt_2L1 (by norm_num : 2 ≠ 0)
        rwa [← Nat.pow_mul, show (L + 1) * 2 = 2 * L + 2 by ring] at this
      have hpow : 2 ^ (2 * L + 3) ≤ 2 ^ B_hdr :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega)
      have h2 : 2 ^ (2 * L + 3) = 2 * 2 ^ (2 * L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
      have : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
      omega
    have hp2_lt : D.p₂ < 2 ^ B_hdr := by
      have h1 := hV.hp2_le
      have hm2 : popcount f ^ 2 < 2 ^ (2 * L + 2) := by
        have := Nat.pow_lt_pow_left hm_lt_2L1 (by norm_num : 2 ≠ 0)
        rwa [← Nat.pow_mul, show (L + 1) * 2 = 2 * L + 2 by ring] at this
      have hpow : 2 ^ (2 * L + 4) ≤ 2 ^ B_hdr :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega)
      have h4 : 2 ^ (2 * L + 4) = 4 * 2 ^ (2 * L + 2) := by rw [Nat.pow_add]; ring
      have : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
      omega
    have hhb_lt : ∀ N ≤ n, denseHb N < 2 ^ B_hdr := fun N hN => by
      have h1 : denseHb N ≤ denseHb n := denseHb_mono hN
      have h2 : denseHb n < B_hdr := denseHb_lt_sparseBhdr (by omega) hL
      exact lt_of_le_of_lt h1 (lt_trans h2 Nat.lt_two_pow_self)
    have hM_le_n : D.M ≤ n := by
      have h2q : 1 ≤ 2 ^ D.q := Nat.one_le_two_pow
      have hlt := hV.hM2q_lt
      have h2 : D.M ≤ (n + 2 ^ D.q - 1) / 2 ^ D.q := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      have h3 : (n + 2 ^ D.q - 1) / 2 ^ D.q ≤ n := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hnm : n * 1 ≤ 2 ^ D.q * n := by
          rw [Nat.mul_comm (2 ^ D.q) n]; exact Nat.mul_le_mul_left n h2q
        omega
      exact h2.trans h3
    have hsw_lt : seedW < 2 ^ B_hdr :=
      lt_of_le_of_lt (by omega : seedW ≤ 2 * L + 4)
        (lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega)))
    have hBp2_lt : B_p2 < 2 ^ B_hdr :=
      lt_of_lt_of_le (by dsimp [B_p2]; rw [hL_eq]; exact Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega))
    have hBdir_lt : B_dir < 2 ^ B_hdr :=
      lt_of_lt_of_le (by dsimp [B_dir]; rw [hL_eq]; exact Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by norm_num) (by dsimp [B_hdr]; omega))
    have hhdr_split : hdr =
        [D.q, D.L ^ 2, D.p, D.a₀, m ^ 2 + 1, D.p₂, seedW, B_p2, B_dir,
         denseHb D.M, denseHb (m + 1), denseHb (max 1 D.isBig.length),
         denseHb (max 1 D.uBig.length), denseHb (max 1 Mmphf.offBits.length),
         denseHb (max 1 Mmphf.occBits.length), denseHb (max 1 Mmphf.hasPair.length),
         denseHb (max 1 Mmphf.isHeavy.length)] ++ (List.range 24).map offAt := rfl
    intro x hx
    rw [hhdr_split, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq_lt
      · exact hL2_lt
      · exact hp_lt
      · exact ha0_lt
      · exact hU_lt
      · exact hp2_lt
      · exact hsw_lt
      · exact hBp2_lt
      · exact hBdir_lt
      · exact hhb_lt D.M hM_le_n
      · exact hhb_lt (m + 1) (by omega)
      · exact hhb_lt _ (by have := hV.hisBig_len; have := hV.hm'_le; omega)
      · exact hhb_lt _ (by have := hV.huBig_len; omega)
      · exact hhb_lt _ (by have := hV.hMoff_le; dsimp only [Mmphf]; omega)
      · exact hhb_lt _ (by have := hV.hMocc_le; dsimp only [Mmphf]; omega)
      · exact hhb_lt _ (by have := hV.hMhp_le; dsimp only [Mmphf]; omega)
      · exact hhb_lt _ (by have := hV.hMih_le; dsimp only [Mmphf]; omega)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx2
      exact hoff_lt k (by simp at hk; omega)
  refine ⟨payload, ?_, ?_⟩
  · -- Part 1: Space bound (`off0 ≤ 10⁸ * E + 60 * log₂(log₂(n + 16) + 4)`)
    set E := (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4)
    have hL26 : (2 ^ 26 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((L : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
    have hlog4_ge26 : (26 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
      have h2 : (2 : ℝ) ^ (26 : ℕ) ≤ (L : ℝ) + 4 := by linarith
      have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
      norm_num at h3; exact h3
    have hE_ge_L : (L : ℝ) ≤ E := by
      have hL2 : L ^ 2 ≤ m := by
        have hlt : L < 2 ^ (L / 2) := by
          have h2 : 2 ^ (L / 2) = 4 * 2 ^ (L / 2 - 2) := by
            calc 2 ^ (L / 2) = 2 ^ (2 + (L / 2 - 2)) := congrArg (2 ^ ·) (by omega)
              _ = 2 ^ 2 * 2 ^ (L / 2 - 2) := Nat.pow_add 2 2 _
              _ = 4 * 2 ^ (L / 2 - 2) := rfl
          have := Nat.lt_two_pow_self (n := L / 2 - 2)
          omega
        have hsq : L ^ 2 < 2 ^ L := by
          calc L ^ 2 < (2 ^ (L / 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
            _ = 2 ^ (2 * (L / 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact hsq.le.trans h2L_le_m
      have hL2R : (L : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hL2
      have hsqrt_le : Real.sqrt ((L : ℝ) + 4) ≤ (L : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg L)]; nlinarith only [hL26]
      have h1 : (L : ℝ) ≤ (m : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hL2R]
      have h2 : (m : ℝ) / (L : ℝ) ≤ (m : ℝ) / Real.sqrt ((L : ℝ) + 4) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) hsqrt_pos hsqrt_le
      have h3 : (m : ℝ) ≤ (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
        have : (1 : ℝ) ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by nlinarith only [hlog4_ge26]
        exact le_mul_of_one_le_right (Nat.cast_nonneg m) this
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right h3 hsqrt_pos.le))
    have hloglog : (Nat.log 2 (Nat.log 2 n + 16) : ℝ) ≤
        Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) + 3 := by
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 16) :=
        (nat_log_le_logb_two n (by omega)).trans
          (Real.logb_le_logb_of_le (by norm_num) hn_posR (by linarith))
      have h2 : ((Nat.log 2 n + 16 : ℕ) : ℝ) ≤ 4 * (Real.logb 2 ((n : ℝ) + 16) + 4) := by
        push_cast; linarith
      have h3 : (Nat.log 2 (Nat.log 2 n + 16) : ℝ) ≤ Real.logb 2 ((Nat.log 2 n + 16 : ℕ) : ℝ) :=
        nat_log_le_logb_two _ (by omega)
      have h4 : Real.logb 2 ((Nat.log 2 n + 16 : ℕ) : ℝ) ≤
          Real.logb 2 (4 * (Real.logb 2 ((n : ℝ) + 16) + 4)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      have hlogn_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 16) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [Real.logb_mul (by norm_num) (by positivity), hlog4] at h4
      linarith
    have hhb_bound : (denseHb n : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) + 10 := by
      rw [denseHb_eq]
      have h1 : (Nat.log 2 (n + 16) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 16) := by
        simpa [Nat.cast_add] using nat_log_le_logb_two (n + 16) (by omega)
      have h2 : ((4 * Nat.log 2 (n + 16) + 64 : ℕ) : ℝ) ≤
          16 * (Real.logb 2 ((n : ℝ) + 16) + 4) := by push_cast; linarith
      have h3 : (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) : ℝ) ≤
          Real.logb 2 ((4 * Nat.log 2 (n + 16) + 64 : ℕ) : ℝ) :=
        nat_log_le_logb_two _ (by omega)
      have h4 : Real.logb 2 ((4 * Nat.log 2 (n + 16) + 64 : ℕ) : ℝ) ≤
          Real.logb 2 (16 * (Real.logb 2 ((n : ℝ) + 16) + 4)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      have hlogn_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 16) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [Real.logb_mul (by norm_num) (by positivity), hlog16] at h4
      push_cast; linarith
    have hoff0_R : (off0 : ℝ) = (denseHb n : ℝ) + 41 * (5 * (L : ℝ) +
        (Nat.log 2 (Nat.log 2 n + 16) : ℝ) + 30) := by
      dsimp only [off0, B_hdr]; push_cast; ring
    have hpay_R : (payload.length : ℝ) = (off0 : ℝ) + (sparseLargePayloadBits D : ℝ) := by
      exact_mod_cast hpay_len
    have hE_mul : ∀ c : ℝ,
        c * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) = c * E :=
      fun c => by dsimp only [E]; ring
    have hspace' : (sparseLargePayloadBits D : ℝ) ≤
        Real.logb 2 (Nat.choose n m : ℝ) + 600000000 * E + 10 * (denseSmallConst : ℝ) := by
      simpa only [m, L, hE_mul] using hspace
    have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) := by
      have hlogn_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 16) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact Real.logb_nonneg (by norm_num) (by linarith)
    rw [hpay_R, hoff0_R, hE_mul 700000000]
    linarith
  · -- Part 2: `O(1)` Word-RAM queries via `SparseLargeLayout`
    intro w S_work base enc scratch text hw henc hs env eBase eHb
    have hBhdr_le_w : B_hdr ≤ w := by
      have hpow : 2 ^ (6 * Nat.log 2 (n + 16) + 44) ≤ 2 ^ w := by
        have h1 : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
        have h6 : (2 ^ Nat.log 2 (n + 16)) ^ 6 ≤ (n + 16) ^ 6 := Nat.pow_le_pow_left h1 6
        have heq : 2 ^ (6 * Nat.log 2 (n + 16) + 44) = 2 ^ 44 * (2 ^ Nat.log 2 (n + 16)) ^ 6 := by
          rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 6 _]; ring
        rw [heq]; exact (Nat.mul_le_mul_left _ h6).trans hw
      have h6w : 6 * Nat.log 2 (n + 16) + 44 ≤ w :=
        (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      have h3 : Nat.log 2 (Nat.log 2 n + 16) ≤ Nat.log 2 (n + 16) :=
        Nat.log_mono_right (by have := Nat.log_le_self 2 n; omega)
      dsimp only [B_hdr]; omega
    have hhb_le_w : denseHb n ≤ w := denseHb_le_w (hw_dense_of_le le_rfl hw)
    have hs_Bhdr : HasSlice enc base (encodeNat (denseHb n) B_hdr) :=
      hasSlice_left (hasSlice_left hs)
    have hs_hdr : HasSlice enc (base + denseHb n) (encodeArray B_hdr hdr) := by
      have h1 := hasSlice_right (hasSlice_left hs)
      rwa [length_encodeNat] at h1
    have hs_data : HasSlice enc (base + off0) dataChunks.flatten := by
      have h1 := hasSlice_right hs
      rwa [List.length_append, length_encodeNat, length_encodeArray, hhdr_len] at h1
    have hdc_len : dataChunks.length = 24 := rfl
    have hchunk : ∀ k (hk : k < 24),
        HasSlice enc (base + offAt k) (dataChunks[k]'(by rw [hdc_len]; exact hk)) := by
      intro k hk
      have h1 := hasSlice_flatten_get hs_data (i := k) (by rw [hdc_len]; exact hk)
      rwa [Nat.add_assoc] at h1
    let hm_lay : MultiMphfLayout enc Mmphf D.L B_p2 B_dir :=
      { offOff := base + offAt 10, offOcc := base + offAt 11, offHp := base + offAt 12,
        offIh := base + offAt 13, offSs := base + offAt 14, offHs := base + offAt 15,
        offDelta := base + offAt 16, offDirSize := base + offAt 17, offDirMult := base + offAt 18,
        offDirOffOne := base + offAt 19, offDirOccRk := base + offAt 20,
        offDirBkt := base + offAt 21, offDirDOff := base + offAt 22, offDirDW := base + offAt 23,
        hoff := hchunk 10 (by decide), hocc := hchunk 11 (by decide),
        hhp := hchunk 12 (by decide), hih := hchunk 13 (by decide),
        hss := hchunk 14 (by decide), hhs := hchunk 15 (by decide),
        hdelta := hchunk 16 (by decide), hdirSize := hchunk 17 (by decide),
        hdirMult := hchunk 18 (by decide), hdirOffOne := hchunk 19 (by decide),
        hdirOccRk := hchunk 20 (by decide), hdirBkt := hchunk 21 (by decide),
        hdirDOff := hchunk 22 (by decide), hdirDW := hchunk 23 (by decide) }
    have hhdr_split : hdr =
        [D.q, D.L ^ 2, D.p, D.a₀, m ^ 2 + 1, D.p₂, seedW, B_p2, B_dir,
         denseHb D.M, denseHb (m + 1), denseHb (max 1 D.isBig.length),
         denseHb (max 1 D.uBig.length), denseHb (max 1 Mmphf.offBits.length),
         denseHb (max 1 Mmphf.occBits.length), denseHb (max 1 Mmphf.hasPair.length),
         denseHb (max 1 Mmphf.isHeavy.length)] ++ (List.range 24).map offAt := rfl
    have hhdr_off : ∀ k (hk : k < 24),
        hdr[17 + k]'(by rw [hhdr_len]; omega) = offAt k := fun k hk => by
      have hlen17 : ([D.q, D.L ^ 2, D.p, D.a₀, m ^ 2 + 1, D.p₂, seedW, B_p2, B_dir,
          denseHb D.M, denseHb (m + 1), denseHb (max 1 D.isBig.length),
          denseHb (max 1 D.uBig.length), denseHb (max 1 Mmphf.offBits.length),
          denseHb (max 1 Mmphf.occBits.length), denseHb (max 1 Mmphf.hasPair.length),
          denseHb (max 1 Mmphf.isHeavy.length)] : List ℕ).length = 17 := rfl
      rw [List.getElem_of_eq hhdr_split, List.getElem_append_right (by rw [hlen17]; omega)]
      simp only [hlen17, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
    have lay : SparseLargeLayout enc f D base B_hdr :=
      { hdr := hdr, hhdr_len := hhdr_len, hBhdr_lt := hBhdr_lt_hb,
        hBhdr_slice := hs_Bhdr, hhdr_slice := hs_hdr, hhdr_lt := hhdr_lt,
        h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := rfl, h6 := rfl, h7 := rfl,
        h8 := rfl, h9 := rfl, h10 := rfl, h11 := rfl, h12 := rfl, h13 := rfl, h14 := rfl,
        h15 := rfl, h16 := rfl,
        hH := by rw [hhdr_off 0 (by decide)]; exact hchunk 0 (by decide),
        hcExt := by rw [hhdr_off 1 (by decide)]; exact hchunk 1 (by decide),
        hisBig := by rw [hhdr_off 2 (by decide)]; exact hchunk 2 (by decide),
        huBig := by rw [hhdr_off 3 (by decide)]; exact hchunk 3 (by decide),
        hnonBigLow := by rw [hhdr_off 4 (by decide)]; exact hchunk 4 (by decide),
        hbigLow := by rw [hhdr_off 5 (by decide)]; exact hchunk 5 (by decide),
        hbigPref := by rw [hhdr_off 6 (by decide)]; exact hchunk 6 (by decide),
        hbigSaved := by rw [hhdr_off 7 (by decide)]; exact hchunk 7 (by decide),
        hbigUOff := by rw [hhdr_off 8 (by decide)]; exact hchunk 8 (by decide),
        hbigJ := by rw [hhdr_off 9 (by decide)]; exact hchunk 9 (by decide),
        hmphf := hm_lay,
        hMoff := congrArg (base + ·) (hhdr_off 10 (by decide)).symm,
        hMocc := congrArg (base + ·) (hhdr_off 11 (by decide)).symm,
        hMhp := congrArg (base + ·) (hhdr_off 12 (by decide)).symm,
        hMih := congrArg (base + ·) (hhdr_off 13 (by decide)).symm,
        hMss := congrArg (base + ·) (hhdr_off 14 (by decide)).symm,
        hMhs := congrArg (base + ·) (hhdr_off 15 (by decide)).symm,
        hMdelta := congrArg (base + ·) (hhdr_off 16 (by decide)).symm,
        hMdirSize := congrArg (base + ·) (hhdr_off 17 (by decide)).symm,
        hMdirMult := congrArg (base + ·) (hhdr_off 18 (by decide)).symm,
        hMdirOffOne := congrArg (base + ·) (hhdr_off 19 (by decide)).symm,
        hMdirOccRk := congrArg (base + ·) (hhdr_off 20 (by decide)).symm,
        hMdirBkt := congrArg (base + ·) (hhdr_off 21 (by decide)).symm,
        hMdirDOff := congrArg (base + ·) (hhdr_off 22 (by decide)).symm,
        hMdirDW := congrArg (base + ·) (hhdr_off 23 (by decide)).symm,
        hOffs_le := fun idx hidx h17 => by
          have hs_le := hs.le_length
          have hk : idx - 17 < 24 := by omega
          have heq : hdr[idx]'hidx = offAt (idx - 17) := by
            have h1 := hhdr_off (idx - 17) hk
            simpa only [show 17 + (idx - 17) = idx by omega] using h1
          rw [heq]
          have hle : ((dataChunks.take (idx - 17)).map List.length).sum ≤
              dataChunks.flatten.length := by
            rw [List.length_flatten]; exact list_sum_take_le dataChunks (idx - 17) List.length
          have hsub : offAt (idx - 17) ≤ payload.length := by
            dsimp only [offAt]; omega
          exact (Nat.add_le_add_left hsub base).trans hs_le }
    exact ⟨fun k hk1 hk2 eArg =>
        evalExpr_sparseLargeSelectExpr hV hn_gt hBhdr_le_w hhb_le_w hw henc lay hk1 hk2 eBase
          eHb eArg,
      fun pos hpos eArg =>
        evalExpr_sparseLargePartialRankExpr hV hn_gt hBhdr_le_w hhb_le_w hw henc lay hpos eBase
          eHb eArg⟩

end Papers.arxiv_1811_01248
