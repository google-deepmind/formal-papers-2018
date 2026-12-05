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

public import Papers.arxiv_1811_01248.SuccinctBitVectorTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Time Word-RAM Tree Descent Queries for Dense Succinct Bitvectors

This module defines the fixed-depth Word-RAM expressions (`descendRankExpr`, `descendSelectExpr`)
traversing a superblock `r`-ary tree constructed in `SuccinctBitVectorTree.lean`, and proves their
exact `O(1)` Word-RAM evaluation correctness for `rank1` and `select1`.

## Main definitions

* `Papers.arxiv_1811_01248.DenseTreeEnv`: static environment invariant binding the Regime-1
  parameters and Four-Russians table offsets in registers `10..20`.
* `Papers.arxiv_1811_01248.descendRankExpr`: fixed-depth `RamExpr` computing `acc + rank1` on a
  subtree of height `d`.
* `Papers.arxiv_1811_01248.descendSelectExpr`: fixed-depth `RamExpr` computing the absolute
  position of the `k`-th `1`-bit in a subtree of height `d`.

## Main results

* `Papers.arxiv_1811_01248.evalExpr_descendRankExpr`: exact correctness of `descendRankExpr`.
* `Papers.arxiv_1811_01248.evalExpr_descendSelectExpr`: exact correctness of `descendSelectExpr`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Fixed register allocation for superblock tree traversal -/

/-- Register holding total bitvector length `n`. -/
@[expose] def regN : ℕ := 10
/-- Register holding branching factor `p.r`. -/
@[expose] def regR : ℕ := 11
/-- Register holding counter width `p.B_cnt`. -/
@[expose] def regBcnt : ℕ := 12
/-- Register holding relative offset width `p.B_off`. -/
@[expose] def regBoff : ℕ := 13
/-- Register holding leaf span threshold `p.b_max`. -/
@[expose] def regBmax : ℕ := 14
/-- Register holding leaf popcount threshold `p.c_max`. -/
@[expose] def regCmax : ℕ := 15
/-- Register holding superblock span `p.S_top`. -/
@[expose] def regStop : ℕ := 16
/-- Register holding `2 ^ (p.L / 5)`. -/
@[expose] def regPow5 : ℕ := 17
/-- Register holding arena bit-offset of `tablePred p`. -/
@[expose] def regTpred : ℕ := 18
/-- Register holding arena bit-offset of `tableRank p`. -/
@[expose] def regTrank : ℕ := 19
/-- Register holding arena bit-offset of `tableSel p`. -/
@[expose] def regTsel : ℕ := 20

/-- Dynamic register holding current slice start position in `f`. -/
@[expose] def regStart : ℕ := 22
/-- Dynamic register holding current slice span `p.r ^ d`. -/
@[expose] def regSpan : ℕ := 23
/-- Dynamic register holding bit-offset of `encodeSubtree` in `enc`. -/
@[expose] def regOff : ℕ := 24
/-- Dynamic register holding bit-length of `encodeSubtree`. -/
@[expose] def regLen : ℕ := 25
/-- Dynamic register holding slice popcount `c`. -/
@[expose] def regCnt : ℕ := 26
/-- Dynamic register holding query argument (`pos` for rank, `k` for select). -/
@[expose] def regArg : ℕ := 27
/-- Dynamic register holding running rank accumulator `acc`. -/
@[expose] def regAcc : ℕ := 28

private def regT0 : ℕ := 30
private def regT1 : ℕ := 31
private def regT2 : ℕ := 32
private def regT3 : ℕ := 33
private def regT4 : ℕ := 34
private def regT5 : ℕ := 35
private def regT6 : ℕ := 36
private def regT7 : ℕ := 37
private def regT8 : ℕ := 38
private def regT9 : ℕ := 39

/-! ## Static environment invariant `DenseTreeEnv` -/

/-- Static parameter and table-slice invariant for Word-RAM superblock tree traversal. -/
structure DenseTreeEnv (w n L : ℕ) (enc : List Bool) (offPred offRank offSel : ℕ)
    (env : ℕ → ℕ) : Prop where
  /-- Scale `L ≥ denseThresholdL = 2^26`. -/
  hL : denseThresholdL ≤ L
  /-- Word size dominates scale (`L ≤ w`). -/
  hLw : L ≤ w
  /-- Bitvector length fits strictly in a word. -/
  hn : n < 2 ^ w
  /-- Arena length plus headroom fits strictly in a word. -/
  henc : enc.length + 16 < 2 ^ w
  /-- `tablePred` is embedded at `offPred`. -/
  hpred : HasSlice enc offPred (tablePred (mkDenseParams L))
  /-- `tableRank` is embedded at `offRank`. -/
  hrank : HasSlice enc offRank (tableRank (mkDenseParams L))
  /-- `tableSel` is embedded at `offSel`. -/
  hsel : HasSlice enc offSel (tableSel (mkDenseParams L))
  /-- Register bindings `10..20`. -/
  eN : env regN = n
  /-- Binding for `p.r`. -/
  eR : env regR = (mkDenseParams L).r
  /-- Binding for `p.B_cnt`. -/
  eBcnt : env regBcnt = (mkDenseParams L).B_cnt
  /-- Binding for `p.B_off`. -/
  eBoff : env regBoff = (mkDenseParams L).B_off
  /-- Binding for `p.b_max`. -/
  eBmax : env regBmax = (mkDenseParams L).b_max
  /-- Binding for `p.c_max`. -/
  eCmax : env regCmax = (mkDenseParams L).c_max
  /-- Binding for `p.S_top`. -/
  eStop : env regStop = (mkDenseParams L).S_top
  /-- Binding for `2 ^ (L / 5)`. -/
  ePow5 : env regPow5 = 2 ^ (L / 5)
  /-- Binding for `offPred`. -/
  eTpred : env regTpred = offPred
  /-- Binding for `offRank`. -/
  eTrank : env regTrank = offRank
  /-- Binding for `offSel`. -/
  eTsel : env regTsel = offSel

/-- Updating any register `v ≥ 22` preserves `DenseTreeEnv`. -/
theorem DenseTreeEnv.update_ge {w n L : ℕ} {enc : List Bool} {offPred offRank offSel : ℕ}
    {env : ℕ → ℕ} (h : DenseTreeEnv w n L enc offPred offRank offSel env)
    {v val : ℕ} (hv : 22 ≤ v) :
    DenseTreeEnv w n L enc offPred offRank offSel (Function.update env v val) := by
  have hu : ∀ r, r < 22 → Function.update env v val r = env r := fun r hr =>
    Function.update_of_ne (by omega) val env
  exact ⟨h.hL, h.hLw, h.hn, h.henc, h.hpred, h.hrank, h.hsel,
    (hu regN (by decide)).trans h.eN, (hu regR (by decide)).trans h.eR,
    (hu regBcnt (by decide)).trans h.eBcnt, (hu regBoff (by decide)).trans h.eBoff,
    (hu regBmax (by decide)).trans h.eBmax, (hu regCmax (by decide)).trans h.eCmax,
    (hu regStop (by decide)).trans h.eStop, (hu regPow5 (by decide)).trans h.ePow5,
    (hu regTpred (by decide)).trans h.eTpred, (hu regTrank (by decide)).trans h.eTrank,
    (hu regTsel (by decide)).trans h.eTsel⟩

private theorem env_bounds {w n L : ℕ} {enc : List Bool} {offPred offRank offSel : ℕ}
    {env : ℕ → ℕ} (h : DenseTreeEnv w n L enc offPred offRank offSel env) :
    1 ≤ w ∧ (mkDenseParams L).B_cnt ≤ w ∧ (mkDenseParams L).B_off ≤ w ∧ L / 5 ≤ w ∧
      (mkDenseParams L).r * (mkDenseParams L).B_cnt ≤ w ∧
      (mkDenseParams L).S_top + 1 < 2 ^ w ∧ (mkDenseParams L).b_max + 1 < 2 ^ w ∧
      2 ^ (L / 5) < 2 ^ w ∧ (mkDenseParams L).B_cnt < 2 ^ w ∧ (mkDenseParams L).B_off < 2 ^ w ∧
      (mkDenseParams L).r < 2 ^ w ∧ (mkDenseParams L).c_max + 1 < 2 ^ w ∧
      offPred < 2 ^ w ∧ offRank < 2 ^ w ∧ offSel < 2 ^ w ∧
      (tableRank (mkDenseParams L)).length < 2 ^ w ∧
      (tableSel (mkDenseParams L)).length < 2 ^ w ∧
      (tablePred (mkDenseParams L)).length < 2 ^ w := by
  have hL26 : 2 ^ 26 ≤ L := by simpa [denseThresholdL_eq] using h.hL
  have hpred_bits := denseParams_pred_bits_le h.hL
  have hr_ge := denseParams_r_ge h.hL
  have hc_le_b := denseParams_c_max_le_b_max h.hL
  set p := mkDenseParams L
  have hw1 : 1 ≤ w := by have := h.hLw; omega
  have hBcnt_pos : 0 < p.B_cnt := by rw [mkDenseParams_B_cnt]; omega
  have hBcnt_le_w : p.B_cnt ≤ w := by
    have : p.B_cnt ≤ (p.r + 1) * p.B_cnt := Nat.le_mul_of_pos_left p.B_cnt (by omega)
    have := h.hLw; omega
  have hBoff_le_w : p.B_off ≤ w := by
    have h1 : p.B_off ≤ 2 * p.B_cnt := by rw [mkDenseParams_B_off, mkDenseParams_B_cnt]; omega
    have h2 : 2 * p.B_cnt ≤ (p.r + 1) * p.B_cnt := Nat.mul_le_mul_right _ (by omega)
    have := h.hLw; omega
  have hL5_le_w : L / 5 ≤ w := by have := h.hLw; omega
  have hrBcnt_le_w : p.r * p.B_cnt ≤ w := by
    have : p.r * p.B_cnt ≤ (p.r + 1) * p.B_cnt := Nat.mul_le_mul_right p.B_cnt (by omega)
    have := h.hLw; omega
  have htr_lt : (tableRank p).length < 2 ^ w := by
    have : offRank + (tableRank p).length ≤ enc.length := h.hrank.le_length; have := h.henc; omega
  have hts_lt : (tableSel p).length < 2 ^ w := by
    have : offSel + (tableSel p).length ≤ enc.length := h.hsel.le_length; have := h.henc; omega
  have htp_lt : (tablePred p).length < 2 ^ w := by
    have : offPred + (tablePred p).length ≤ enc.length := h.hpred.le_length; have := h.henc; omega
  have htr_eq := length_tableRank p
  have hS_lt : p.S_top + 1 < 2 ^ w := lt_of_le_of_lt (by
    rw [htr_eq]; have hpos : 0 < (p.b_max + 1) * 2 ^ (p.L / 5) * (p.S_top + 1) * p.B_cnt := by
      have := Nat.two_pow_pos (p.L / 5); positivity
    have := Nat.le_mul_of_pos_right (p.S_top + 1) hpos; linarith) htr_lt
  have hbmax_lt : p.b_max + 1 < 2 ^ w := lt_of_le_of_lt (by
    rw [htr_eq]; have hpos : 0 < (p.S_top + 1) * 2 ^ (p.L / 5) * (p.S_top + 1) * p.B_cnt := by
      have := Nat.two_pow_pos (p.L / 5); positivity
    have := Nat.le_mul_of_pos_right (p.b_max + 1) hpos; linarith) htr_lt
  have hpow5_lt : 2 ^ (L / 5) < 2 ^ w :=
    Nat.pow_lt_pow_right (by norm_num) (by have := h.hLw; omega)
  have hBcnt_lt : p.B_cnt < 2 ^ w := lt_of_le_of_lt hBcnt_le_w Nat.lt_two_pow_self
  have hBoff_lt : p.B_off < 2 ^ w := lt_of_le_of_lt hBoff_le_w Nat.lt_two_pow_self
  have hr_lt : p.r < 2 ^ w := by
    have h1 : p.r ≤ p.S_top := by
      rw [mkDenseParams_S_top, denseDepth_eq]; exact Nat.le_self_pow (by norm_num) _
    omega
  exact ⟨hw1, hBcnt_le_w, hBoff_le_w, hL5_le_w, hrBcnt_le_w, hS_lt, hbmax_lt, hpow5_lt,
    hBcnt_lt, hBoff_lt, hr_lt, by omega,
    by have := h.hpred.le_length; have := h.henc; omega,
    by have := h.hrank.le_length; have := h.henc; omega,
    by have := h.hsel.le_length; have := h.henc; omega, htr_lt, hts_lt, htp_lt⟩

/-! ## Leaf `rank1` and `select1` expressions -/

/-- Shared leaf prefix computing `regT2 := len`, `regT3 := code`, and executing `body`. -/
def leafSetupExpr (body : RamExpr) : RamExpr :=
  .letIn regT2 (eMin regT0 regT1 (.var regSpan) (eSub (.var regN) (.var regStart)))
    (.letIn regT3 (.readBits (.var regOff) (.var regLen)) body)

/-- Shared leaf key prefix `(len * (b_max + 1) + c) * 2^(L/5) + code`. -/
def leafKeyPrefixExpr : RamExpr :=
  eAdd
    (eMul
      (eAdd (eMul (.var regT2) (eAdd (.var regBmax) (.const 1))) (.var regCnt))
      (.var regPow5))
    (.var regT3)

/-- Leaf `rank1` expression computing `rank1 (bitSlice f start span) pos` via `tableRank`. -/
def leafRankExpr : RamExpr :=
  leafSetupExpr
    (.letIn regT4 (eAdd (eMul leafKeyPrefixExpr (eAdd (.var regStop) (.const 1))) (.var regArg))
      (eReadArr (.var regTrank) (.var regT4) (.var regBcnt)))

/-- Leaf `select1` expression computing `start + x.val` via `tableSel`. -/
def leafSelExpr : RamExpr :=
  leafSetupExpr
    (.letIn regT4 (eAdd (eMul leafKeyPrefixExpr (eAdd (.var regBmax) (.const 1))) (.var regArg))
      (eAdd (.var regStart) (eReadArr (.var regTsel) (.var regT4) (.var regBcnt))))

private theorem evalVar {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {v val : ℕ} (heq : env v = val) (hlt : val < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.var v) = some (val, 1) := by
  have h := evalExpr_var (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) (env := env) (v := v) (by rw [heq]; exact hlt)
  rwa [heq] at h

private theorem evalConst {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (env : ℕ → ℕ) (c : ℕ) (hc : c < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.const c) = some (c, 1) :=
  evalExpr_const hc

/-- Shared evaluation of `leafSetupExpr` + `leafKeyPrefixExpr` on any nonempty leaf. -/
private theorem evalLeafSetup {w n L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {offPred offRank offSel : ℕ} {env : ℕ → ℕ}
    (hEnv : DenseTreeEnv w n L enc offPred offRank offSel env)
    (f : Fin n → Bool) {d start nodeOff : ℕ}
    (hd : d ≤ denseDepth) (hstart : start ≤ n)
    (hleaf : isTreeLeaf (mkDenseParams L) f d start = true)
    (hc_pos : slicePopcount f start ((mkDenseParams L).r ^ d) ≠ 0)
    (hslice : HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f d start))
    (eStart : env regStart = start)
    (eSpan : env regSpan = (mkDenseParams L).r ^ d)
    (eOff : env regOff = nodeOff)
    (eLen : env regLen = (encodeSubtree (mkDenseParams L) f d start).length)
    (eCnt : env regCnt = slicePopcount f start ((mkDenseParams L).r ^ d))
    {body : RamExpr} {res : ℕ}
    (hbody : ∀ env2,
      DenseTreeEnv w n L enc offPred offRank offSel env2 →
      (∀ v, v < 32 → env2 v = env v) →
      min ((mkDenseParams L).r ^ d) (n - start) ≤ (mkDenseParams L).S_top →
      slicePopcount f start ((mkDenseParams L).r ^ d) ≤ (mkDenseParams L).b_max →
      (combCode (bitSlice f start ((mkDenseParams L).r ^ d))).val < 2 ^ (L / 5) →
      (∃ tP, evalExpr w enc S_work scratch text env2 leafKeyPrefixExpr =
        some (((min ((mkDenseParams L).r ^ d) (n - start) * ((mkDenseParams L).b_max + 1) +
          slicePopcount f start ((mkDenseParams L).r ^ d)) * 2 ^ (L / 5) +
          (combCode (bitSlice f start ((mkDenseParams L).r ^ d))).val), tP)) →
      ∃ t, evalExpr w enc S_work scratch text env2 body = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (leafSetupExpr body) = some (res, t) := by
  let evV := @evalVar w S_work enc scratch text
  let evC := @evalConst w S_work enc scratch text
  obtain ⟨hw1, _, _, hL5_le_w, _, hS_lt, hbmax_lt, hpow5_lt, _, _, _, _, _, _, _, htr_lt, _, _⟩ :=
    env_bounds hEnv
  have hr_pos := denseParams_r_pos hEnv.hL
  have hc_le_b_param := denseParams_c_max_le_b_max hEnv.hL
  set p := mkDenseParams L
  set span := p.r ^ d
  set len := min span (n - start)
  set c := slicePopcount f start span
  have hpL : p.L = L := mkDenseParams_L L
  have hspan_le : span ≤ p.S_top := by
    rw [mkDenseParams_S_top]; exact Nat.pow_le_pow_right hr_pos hd
  have hlen_le : len ≤ p.S_top := (min_le_left _ _).trans hspan_le
  have hc_pop : popcount (bitSlice f start span) = c :=
    (slicePopcount_eq_popcount f start span).symm
  have hleaf_or : c ≤ p.c_max ∨ len ≤ p.b_max := by
    have hiff := (isTreeLeaf_eq_true_iff p f d start).mp hleaf
    rcases hiff with rfl | hc' | hsp'
    · right
      have hb1 : 1 ≤ p.b_max := by
        rw [mkDenseParams_b_max]
        have : 2 ^ 26 ≤ L := by simpa [denseThresholdL_eq] using hEnv.hL
        omega
      exact (min_le_left _ _).trans (by simpa [span] using hb1)
    · exact Or.inl hc'
    · exact Or.inr ((min_le_left _ _).trans hsp')
  have hc_le_bmax : c ≤ p.b_max := by
    rcases hleaf_or with hc' | hlen'
    · exact hc'.trans hc_le_b_param
    · exact (slicePopcount_le_min f start span).trans hlen'
  have hch_lt : Nat.choose len c < 2 ^ (L / 5) :=
    denseParams_leaf_choose_lt hEnv.hL hlen_le hleaf_or
  have hcode_lt_ch : (combCode (bitSlice f start span)).val < Nat.choose len c := by
    have h1 := (combCode (bitSlice f start span)).isLt
    exact hc_pop ▸ h1
  have hcode_lt : (combCode (bitSlice f start span)).val < 2 ^ (L / 5) :=
    lt_trans hcode_lt_ch hch_lt
  have hclog_le : Nat.clog 2 (Nat.choose len c) ≤ L / 5 :=
    Nat.clog_le_of_le_pow (le_of_lt hch_lt)
  have henc_eq : encodeSubtree p f d start =
      encodeNat (Nat.clog 2 (Nat.choose len c)) (combCode (bitSlice f start span)).val := by
    cases d with
    | zero =>
      have hc1 : slicePopcount f start 1 ≠ 0 := by simpa [c, span] using hc_pos
      have h0 := encodeSubtree_zero_of_pos p f start hc1
      rw [h0]
      have hpop1 : popcount (bitSlice f start 1) = c := by simpa [span] using hc_pop
      simp only [len, span, Nat.pow_zero, hpop1]
    | succ d' =>
      have hs := encodeSubtree_succ_of_leaf p f d' start hc_pos hleaf
      rw [hs]
      simp only [len, span, hc_pop]
  have hlen_sub : (encodeSubtree p f d start).length = Nat.clog 2 (Nat.choose len c) := by
    rw [henc_eq, length_encodeNat]
  have hcode_read : readBits enc nodeOff (encodeSubtree p f d start).length =
      (combCode (bitSlice f start span)).val := by
    rw [henc_eq] at hslice
    have hr := hslice.readBits_eq (off := 0) (len := Nat.clog 2 (Nat.choose len c))
      (by rw [length_encodeNat]; omega)
    rw [Nat.add_zero] at hr
    rw [hlen_sub, hr]
    exact readBits_encodeNat (lt_of_lt_of_le hcode_lt_ch (Nat.le_pow_clog (by norm_num) _))
  have hspan_lt_w : span < 2 ^ w := by omega
  have evSpan := evV eSpan hspan_lt_w
  have evSub' : evalExpr w enc S_work scratch text (Function.update env regT0 span)
      (eSub (.var regN) (.var regStart)) = some (n - start, 3) := by
    have eN1 : Function.update env regT0 span regN = n := by
      rw [Function.update_of_ne (by decide)]; exact hEnv.eN
    have eS1 : Function.update env regT0 span regStart = start := by
      rw [Function.update_of_ne (by decide)]; exact eStart
    exact evalExpr_eSub (evV eN1 hEnv.hn) (evV eS1 (lt_of_le_of_lt hstart hEnv.hn))
  obtain ⟨tMin, evMin⟩ := evalExpr_eMin hw1 (by decide : regT0 ≠ regT1) evSpan evSub'
  set env1 := Function.update env regT2 len
  have hEnv1 := hEnv.update_ge (v := regT2) (val := len) (by decide)
  have evOff1 := evV (env := env1) (v := regOff) (val := nodeOff)
    (by dsimp only [env1]; rw [Function.update_of_ne (by decide)]; exact eOff)
    (by have := hslice.le_length; have := hEnv.henc; omega)
  have evLen1 := evV (env := env1) (v := regLen)
    (val := (encodeSubtree p f d start).length)
    (by dsimp only [env1]; rw [Function.update_of_ne (by decide)]; exact eLen)
    (by rw [hlen_sub]; exact lt_of_le_of_lt (hclog_le.trans hL5_le_w) Nat.lt_two_pow_self)
  have evCode1 := evalExpr_readBits evOff1 evLen1
    (by rw [hlen_sub]; exact hclog_le.trans hL5_le_w) hslice.le_length
  rw [hcode_read] at evCode1
  set code := (combCode (bitSlice f start span)).val
  set env2 := Function.update env1 regT3 code
  have hEnv2 := hEnv1.update_ge (v := regT3) (val := code) (by decide)
  have evPref : ∃ tP, evalExpr w enc S_work scratch text env2 leafKeyPrefixExpr =
      some (((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code), tP) := by
    have hBcnt_pos : 0 < p.B_cnt := by rw [mkDenseParams_B_cnt]; omega
    have h1 : len * (p.b_max + 1) + c < (p.S_top + 1) * (p.b_max + 1) := by
      calc len * (p.b_max + 1) + c < len * (p.b_max + 1) + (p.b_max + 1) := by omega
        _ = (len + 1) * (p.b_max + 1) := by ring
        _ ≤ (p.S_top + 1) * (p.b_max + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code <
        (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5) := by
      calc (len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code
          < (len * (p.b_max + 1) + c) * 2 ^ (L / 5) + 2 ^ (L / 5) := by omega
        _ = (len * (p.b_max + 1) + c + 1) * 2 ^ (L / 5) := by ring
        _ ≤ (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5) := Nat.mul_le_mul_right _ h1
    have htr_ge : (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5) ≤ (tableRank p).length := by
      rw [length_tableRank, hpL]
      have hpos : 0 < (p.S_top + 1) * p.B_cnt := by positivity
      calc (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5)
          ≤ (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5) * ((p.S_top + 1) * p.B_cnt) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = (p.S_top + 1) * (p.b_max + 1) * 2 ^ (L / 5) * (p.S_top + 1) * p.B_cnt := by ring
    have h2_lt : (len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code < 2 ^ w :=
      lt_trans h2 (lt_of_le_of_lt htr_ge htr_lt)
    have h1_lt : len * (p.b_max + 1) + c < 2 ^ w := by
      have : len * (p.b_max + 1) + c ≤ (len * (p.b_max + 1) + c) * 2 ^ (L / 5) :=
        Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      omega
    have evLen2 := evV (env := env2) (v := regT2) (val := len)
      (by dsimp only [env2, env1]; rw [Function.update_of_ne (by decide), Function.update_self])
      (by omega)
    have evMul1 := evalExpr_eMul evLen2
      (evalExpr_eAdd (evV (env := env2) (val := p.b_max) hEnv2.eBmax (by omega : p.b_max < 2 ^ w))
        (evC env2 1 (Nat.one_lt_two_pow (by omega))) hbmax_lt) (by omega)
    have evCnt2 := evV (env := env2) (v := regCnt) (val := c)
      (by trans env regCnt; · dsimp only [env2, env1]; simp [regCnt, regT3, regT2]
          exact eCnt) (by omega)
    have evMul2 := evalExpr_eMul (evalExpr_eAdd evMul1 evCnt2 h1_lt)
      (evV (env := env2) hEnv2.ePow5 hpow5_lt) (by omega)
    have evCode2 := evV (env := env2) (v := regT3) (val := code)
      (by simp [env2]) (lt_trans hcode_lt hpow5_lt)
    unfold leafKeyPrefixExpr
    exact ⟨_, evalExpr_eAdd evMul2 evCode2 h2_lt⟩
  have hpres : ∀ v, v < 32 → env2 v = env v := by
    intro v hv; dsimp only [env2, env1]
    rw [Function.update_of_ne (by dsimp [regT3]; omega),
      Function.update_of_ne (by dsimp [regT2]; omega)]
  obtain ⟨tB, evB⟩ := hbody env2 hEnv2 hpres hlen_le hc_le_bmax hcode_lt evPref
  unfold leafSetupExpr
  exact ⟨_, evalExpr_letIn evMin (evalExpr_letIn evCode1 evB)⟩

theorem evalExpr_leafRankExpr {w n L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {offPred offRank offSel : ℕ} {env : ℕ → ℕ}
    (hEnv : DenseTreeEnv w n L enc offPred offRank offSel env) (f : Fin n → Bool)
    {d start nodeOff pos : ℕ} (hd : d ≤ denseDepth) (hstart : start ≤ n)
    (hleaf : isTreeLeaf (mkDenseParams L) f d start = true)
    (hc_pos : slicePopcount f start ((mkDenseParams L).r ^ d) ≠ 0)
    (hpos : pos ≤ (mkDenseParams L).S_top)
    (hslice : HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f d start))
    (eStart : env regStart = start) (eSpan : env regSpan = (mkDenseParams L).r ^ d)
    (eOff : env regOff = nodeOff)
    (eLen : env regLen = (encodeSubtree (mkDenseParams L) f d start).length)
    (eCnt : env regCnt = slicePopcount f start ((mkDenseParams L).r ^ d))
    (eArg : env regArg = pos) :
    ∃ t, evalExpr w enc S_work scratch text env leafRankExpr =
      some (rank1 (bitSlice f start ((mkDenseParams L).r ^ d)) pos, t) := by
  let evV := @evalVar w S_work enc scratch text
  let evC := @evalConst w S_work enc scratch text
  obtain ⟨hw1, hBcnt_le_w, _, _, _, hS_lt, _, _, hBcnt_lt, _, _, _, _, hoffRank_lt, _, _, _, _⟩ :=
    env_bounds hEnv
  set p := mkDenseParams L
  have hpL : p.L = L := mkDenseParams_L L
  unfold leafRankExpr
  refine evalLeafSetup hEnv f hd hstart hleaf hc_pos hslice eStart eSpan eOff eLen eCnt ?_
  intro env2 hEnv2 hpres hlen_le hc_le_bmax hcode_lt evPref
  obtain ⟨tP, evPref⟩ := evPref
  set span := p.r ^ d
  let len := min span (n - start)
  set c := slicePopcount f start span
  set code := (combCode (bitSlice f start span)).val
  set key := leafRankKey p len c code pos
  have hkey_lt := leafRankKey_lt p hlen_le hc_le_bmax (by rw [hpL]; exact hcode_lt) hpos
  have haddr_le : offRank + key * p.B_cnt + p.B_cnt ≤ enc.length := by
    have h1 : (key + 1) * p.B_cnt ≤ (tableRank p).length := by
      rw [length_tableRank]; exact Nat.mul_le_mul_right _ hkey_lt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hle : offRank + (tableRank p).length ≤ enc.length := hEnv.hrank.le_length; omega
  have haddr_lt : offRank + key * p.B_cnt < 2 ^ w := by have := hEnv.henc; omega
  have hkey_lt_w : key < 2 ^ w := by
    have h1 : key ≤ key * p.B_cnt :=
      Nat.le_mul_of_pos_right _ (by rw [mkDenseParams_B_cnt]; omega)
    omega
  have hkey_eq : ((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code) * (p.S_top + 1) + pos = key := by
    dsimp only [key]; rw [leafRankKey_eq, hpL]
  have hmul_lt : ((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code) * (p.S_top + 1) < 2 ^ w := by
    omega
  have evPref' : evalExpr w enc S_work scratch text env2 leafKeyPrefixExpr =
      some (((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code), tP) := evPref
  have evMulKey := evalExpr_eMul evPref'
    (evalExpr_eAdd (evV (env := env2) (val := p.S_top) hEnv2.eStop (by omega : p.S_top < 2 ^ w))
      (evC env2 1 (Nat.one_lt_two_pow (by omega))) hS_lt) hmul_lt
  have evKey := evalExpr_eAdd evMulKey
    (evV (env := env2) (v := regArg) (val := pos)
      (by rw [hpres regArg (by decide)]; exact eArg) (by omega))
    (by rw [hkey_eq]; exact hkey_lt_w)
  rw [hkey_eq] at evKey
  set env3 := Function.update env2 regT4 key
  have hEnv3 := hEnv2.update_ge (v := regT4) (val := key) (by decide)
  obtain ⟨tArr, evArr⟩ := evalExpr_eReadArr
    (evV (env := env3) hEnv3.eTrank hoffRank_lt)
    (evV (env := env3) (v := regT4) (val := key) (by simp [env3]) hkey_lt_w)
    (evV (env := env3) (val := p.B_cnt) hEnv3.eBcnt hBcnt_lt)
    hBcnt_le_w haddr_le haddr_lt
  have hread_rank : readBits enc (offRank + key * p.B_cnt) p.B_cnt =
      rank1 (bitSlice f start span) pos := by
    have hbd : key * p.B_cnt + p.B_cnt ≤ (tableRank p).length := by
      rw [length_tableRank]
      have : (key + 1) * p.B_cnt ≤ _ := Nat.mul_le_mul_right _ hkey_lt
      rwa [Nat.add_mul, Nat.one_mul] at this
    rw [hEnv.hrank.readBits_eq hbd]
    have hc_pop : popcount (bitSlice f start span) = c :=
      (slicePopcount_eq_popcount f start span).symm
    have htr := readBits_tableRank hEnv.hL (bitSlice f start span) hlen_le
      (by rw [hc_pop]; exact hc_le_bmax) hcode_lt hpos
    simpa [p, key, len, c, code, hc_pop] using htr
  rw [hread_rank] at evArr
  exact ⟨_, evalExpr_letIn evKey evArr⟩

theorem evalExpr_leafSelExpr {w n L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {offPred offRank offSel : ℕ} {env : ℕ → ℕ}
    (hEnv : DenseTreeEnv w n L enc offPred offRank offSel env)
    (f : Fin n → Bool) {d start nodeOff k : ℕ}
    (hd : d ≤ denseDepth) (hstart : start ≤ n)
    (hleaf : isTreeLeaf (mkDenseParams L) f d start = true)
    (hk1 : 1 ≤ k) (hk2 : k ≤ slicePopcount f start ((mkDenseParams L).r ^ d))
    (hslice : HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f d start))
    (eStart : env regStart = start) (eSpan : env regSpan = (mkDenseParams L).r ^ d)
    (eOff : env regOff = nodeOff)
    (eLen : env regLen = (encodeSubtree (mkDenseParams L) f d start).length)
    (eCnt : env regCnt = slicePopcount f start ((mkDenseParams L).r ^ d)) (eArg : env regArg = k) :
    ∃ x : Fin (min ((mkDenseParams L).r ^ d) (n - start)),
      select1 (bitSlice f start ((mkDenseParams L).r ^ d)) k = some x ∧
      ∃ t, evalExpr w enc S_work scratch text env leafSelExpr = some (start + x.val, t) := by
  let evV := @evalVar w S_work enc scratch text
  let evC := @evalConst w S_work enc scratch text
  obtain ⟨hw1, hBcnt_le_w, _, _, _, _, hbmax_lt, _, hBcnt_lt, _, _, _, _, _, hoffSel_lt,
    _, _, _⟩ := env_bounds hEnv
  set p := mkDenseParams L
  set span := p.r ^ d
  have hpL : p.L = L := mkDenseParams_L L
  have hc_pos : slicePopcount f start span ≠ 0 := by omega
  obtain ⟨x, hx_sel, _⟩ := select1_bitSlice f start span k hk1 hk2
  refine ⟨x, hx_sel, ?_⟩
  unfold leafSelExpr
  refine evalLeafSetup hEnv f hd hstart hleaf hc_pos hslice eStart eSpan eOff eLen eCnt ?_
  intro env2 hEnv2 hpres hlen_le hc_le_bmax hcode_lt evPref
  obtain ⟨tP, evPref⟩ := evPref
  let len := min span (n - start)
  set c := slicePopcount f start span
  set code := (combCode (bitSlice f start span)).val
  have hk_le_bmax : k ≤ p.b_max := hk2.trans hc_le_bmax
  set key := leafSelKey p len c code k
  have hkey_lt := leafSelKey_lt p hlen_le hc_le_bmax (by rw [hpL]; exact hcode_lt) hk_le_bmax
  have haddr_le : offSel + key * p.B_cnt + p.B_cnt ≤ enc.length := by
    have h1 : (key + 1) * p.B_cnt ≤ (tableSel p).length := by
      rw [length_tableSel]; exact Nat.mul_le_mul_right _ hkey_lt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hle : offSel + (tableSel p).length ≤ enc.length := hEnv.hsel.le_length; omega
  have haddr_lt : offSel + key * p.B_cnt < 2 ^ w := by have := hEnv.henc; omega
  have hkey_lt_w : key < 2 ^ w := by
    have h1 : key ≤ key * p.B_cnt :=
      Nat.le_mul_of_pos_right _ (by rw [mkDenseParams_B_cnt]; omega)
    omega
  have hkey_eq : ((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code) * (p.b_max + 1) + k = key := by
    dsimp only [key]; rw [leafSelKey_eq, hpL]
  have hmul_lt : ((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code) * (p.b_max + 1) < 2 ^ w := by
    omega
  have evPref' : evalExpr w enc S_work scratch text env2 leafKeyPrefixExpr =
      some (((len * (p.b_max + 1) + c) * 2 ^ (L / 5) + code), tP) := evPref
  have evMulKey := evalExpr_eMul evPref'
    (evalExpr_eAdd (evV (env := env2) (val := p.b_max) hEnv2.eBmax (by omega : p.b_max < 2 ^ w))
      (evC env2 1 (Nat.one_lt_two_pow (by omega))) hbmax_lt) hmul_lt
  have evKey := evalExpr_eAdd evMulKey
    (evV (env := env2) (v := regArg) (val := k)
      (by rw [hpres regArg (by decide)]; exact eArg) (by omega))
    (by rw [hkey_eq]; exact hkey_lt_w)
  rw [hkey_eq] at evKey
  set env3 := Function.update env2 regT4 key
  have hEnv3 := hEnv2.update_ge (v := regT4) (val := key) (by decide)
  obtain ⟨tArr, evArr⟩ := evalExpr_eReadArr
    (evV (env := env3) hEnv3.eTsel hoffSel_lt)
    (evV (env := env3) (v := regT4) (val := key) (by simp [env3]) hkey_lt_w)
    (evV (env := env3) (val := p.B_cnt) hEnv3.eBcnt hBcnt_lt)
    hBcnt_le_w haddr_le haddr_lt
  have hread_sel : readBits enc (offSel + key * p.B_cnt) p.B_cnt = x.val := by
    have hbd : key * p.B_cnt + p.B_cnt ≤ (tableSel p).length := by
      rw [length_tableSel]
      have : (key + 1) * p.B_cnt ≤ _ := Nat.mul_le_mul_right _ hkey_lt
      rwa [Nat.add_mul, Nat.one_mul] at this
    rw [hEnv.hsel.readBits_eq hbd]
    have hc_pop : popcount (bitSlice f start span) = c :=
      (slicePopcount_eq_popcount f start span).symm
    have hts := readBits_tableSel hEnv.hL (bitSlice f start span) hlen_le
      (by rw [hc_pop]; exact hc_le_bmax) hcode_lt hk_le_bmax hx_sel
    dsimp only [key, len, c, code]; rw [slicePopcount_eq_popcount]; exact hts
  rw [hread_sel] at evArr
  have evStart3 := evV (env := env3) (v := regStart) (val := start)
    (by dsimp only [env3]; rw [Function.update_of_ne (by decide), hpres regStart (by decide)]
        exact eStart) (lt_of_le_of_lt hstart hEnv.hn)
  have hres_lt : start + x.val < 2 ^ w := by
    have hxlt : x.val < n - start := lt_of_lt_of_le x.isLt (min_le_right _ _)
    have := hEnv.hn; omega
  exact ⟨_, evalExpr_letIn evKey (evalExpr_eAdd evStart3 evArr hres_lt)⟩

/-! ## Shared internal-node decoding helper -/

/-- Shared Word-RAM step at an internal node once `regT0 = cspan` and `regT1 = j < p.r` are
computed: binds `regT3 = prev`, `regT4 = cur`, `regT5 = childCnt`, `regT6 = offsBase`,
`regT7 = offJ`, `regT8 = offJ1`, `regT9 = childOff`, and runs `body`. -/
def internalChildStep (body : RamExpr) : RamExpr :=
  .letIn regT3
    (.ite (.eq (.var regT1) (.const 0)) (.const 0)
      (eReadArr (.var regOff) (eSub (.var regT1) (.const 1)) (.var regBcnt)))
    (.letIn regT4 (eReadArr (.var regOff) (.var regT1) (.var regBcnt))
      (.letIn regT5 (eSub (.var regT4) (.var regT3))
        (.letIn regT6 (eAdd (.var regOff) (eMul (.var regR) (.var regBcnt)))
          (.letIn regT7 (eReadArr (.var regT6) (.var regT1) (.var regBoff))
            (.letIn regT8 (eReadArr (.var regT6) (eAdd (.var regT1) (.const 1)) (.var regBoff))
              (.letIn regT9
                (eAdd (eAdd (.var regT6) (eMul (eAdd (.var regR) (.const 1)) (.var regBoff)))
                  (.var regT7))
                body))))))

private theorem internalNode_slices {n L d start nodeOff : ℕ} {enc : List Bool}
    (hL : denseThresholdL ≤ L) (f : Fin n → Bool) (hd : d + 1 ≤ denseDepth)
    (hc : slicePopcount f start ((mkDenseParams L).r ^ (d + 1)) ≠ 0)
    (hleaf : isTreeLeaf (mkDenseParams L) f (d + 1) start = false)
    (hslice : HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f (d + 1) start)) :
    let p := mkDenseParams L
    let cspan := p.r ^ d
    let children := (List.range p.r).map fun j => encodeSubtree p f d (start + j * cspan)
    let prefs := (List.range p.r).map fun j => slicePopcount f start ((j + 1) * cspan)
    let offs := (List.range (p.r + 1)).map fun j => ((children.take j).map List.length).sum
    HasSlice enc nodeOff (encodeArray p.B_cnt prefs) ∧
      HasSlice enc (nodeOff + p.r * p.B_cnt) (encodeArray p.B_off offs) ∧
      HasSlice enc (nodeOff + p.r * p.B_cnt + (p.r + 1) * p.B_off) children.flatten ∧
      (∀ v ∈ prefs, v < 2 ^ p.B_cnt) ∧
      (∀ v ∈ offs, v < 2 ^ p.B_off) := by
  have hr_pos := denseParams_r_pos hL
  have hS_lt := denseParams_S_top_lt_two_pow_B_cnt hL
  have hlen_lt := length_encodeSubtree_lt_two_pow_B_off hL f hd start
  set p := mkDenseParams L
  set cspan := p.r ^ d
  set children := (List.range p.r).map fun j => encodeSubtree p f d (start + j * cspan)
  set prefs := (List.range p.r).map fun j => slicePopcount f start ((j + 1) * cspan)
  set offs := (List.range (p.r + 1)).map fun j => ((children.take j).map List.length).sum
  have heq := encodeSubtree_succ_of_internal p f d start hc hleaf
  have hslice' : HasSlice enc nodeOff
      (encodeArray p.B_cnt prefs ++ encodeArray p.B_off offs ++ children.flatten) := by
    rw [heq] at hslice
    exact hslice
  have h12 := hasSlice_left hslice'
  have h1 := hasSlice_left h12
  have h2 := hasSlice_right h12
  have hlen1 : (encodeArray p.B_cnt prefs).length = p.r * p.B_cnt := by
    rw [length_encodeArray]; simp [prefs]
  rw [hlen1] at h2
  have h3 := hasSlice_right hslice'
  have hlen12 : (encodeArray p.B_cnt prefs ++ encodeArray p.B_off offs).length =
      p.r * p.B_cnt + (p.r + 1) * p.B_off := by
    rw [List.length_append, hlen1, length_encodeArray]; simp [offs]
  rw [hlen12, ← Nat.add_assoc] at h3
  have hprefs_lt : ∀ v ∈ prefs, v < 2 ^ p.B_cnt := by
    intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
    have hjlt : j < p.r := List.mem_range.mp hj
    have hsp : (j + 1) * cspan ≤ p.S_top := by
      have h1' : (j + 1) * p.r ^ d ≤ p.r * p.r ^ d := Nat.mul_le_mul_right _ hjlt
      rw [← Nat.pow_succ'] at h1'; rw [mkDenseParams_S_top]
      exact h1'.trans (Nat.pow_le_pow_right hr_pos hd)
    exact lt_of_le_of_lt ((slicePopcount_le_min _ _ _).trans ((min_le_left _ _).trans hsp))
      (lt_trans (Nat.lt_succ_self _) hS_lt)
  have hoffs_lt : ∀ v ∈ offs, v < 2 ^ p.B_off := by
    intro v hv; rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
    have hsub : ((children.take j).map List.length).sum ≤ children.flatten.length := by
      rw [List.length_flatten]
      have hsum : (children.map List.length).sum =
          ((children.take j).map List.length).sum + ((children.drop j).map List.length).sum := by
        conv_lhs => rw [← List.take_append_drop j children]
        rw [List.map_append, List.sum_append]
      omega
    have hflat_le : children.flatten.length ≤ (encodeSubtree p f (d + 1) start).length := by
      rw [heq, List.length_append, List.length_append]; exact Nat.le_add_left _ _
    exact lt_of_le_of_lt (hsub.trans hflat_le) hlen_lt
  exact ⟨h1, h2, h3, hprefs_lt, hoffs_lt⟩

private theorem evalExpr_internalChildStep {w n L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {offPred offRank offSel : ℕ} {env : ℕ → ℕ}
    (hEnv : DenseTreeEnv w n L enc offPred offRank offSel env) (f : Fin n → Bool)
    {d start nodeOff j : ℕ} (hd : d + 1 ≤ denseDepth)
    (hc : slicePopcount f start ((mkDenseParams L).r ^ (d + 1)) ≠ 0)
    (hleaf : isTreeLeaf (mkDenseParams L) f (d + 1) start = false)
    (hslice : HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f (d + 1) start))
    (hj : j < (mkDenseParams L).r) (eOff : env regOff = nodeOff) (eJ : env regT1 = j)
    {body : RamExpr} {res : ℕ}
    (hbody : ∀ env',
      DenseTreeEnv w n L enc offPred offRank offSel env' → (∀ v, v < 33 → env' v = env v) →
      env' regT3 = slicePopcount f start (j * (mkDenseParams L).r ^ d) →
      env' regT5 = slicePopcount f (start + j * (mkDenseParams L).r ^ d) ((mkDenseParams L).r ^ d) →
      env' regT8 - env' regT7 =
        (encodeSubtree (mkDenseParams L) f d (start + j * (mkDenseParams L).r ^ d)).length →
      env' regT7 < 2 ^ w → env' regT8 < 2 ^ w → env' regT9 < 2 ^ w →
      HasSlice enc (env' regT9)
        (encodeSubtree (mkDenseParams L) f d (start + j * (mkDenseParams L).r ^ d)) →
      ∃ t, evalExpr w enc S_work scratch text env' body = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (internalChildStep body) = some (res, t) := by
  obtain ⟨h1, h2, h3, hprefs_lt, hoffs_lt⟩ := internalNode_slices hEnv.hL f hd hc hleaf hslice
  obtain ⟨hw1, hBcnt_le_w, hBoff_le_w, _, _, _, _, _, hBcnt_lt, hBoff_lt, hr_lt, _, _, _, _,
    _, _, _⟩ := env_bounds hEnv
  set p := mkDenseParams L
  set cspan := p.r ^ d
  set children := (List.range p.r).map fun i => encodeSubtree p f d (start + i * cspan)
  set prefs := (List.range p.r).map fun i => slicePopcount f start ((i + 1) * cspan)
  set offs := (List.range (p.r + 1)).map fun i => ((children.take i).map List.length).sum
  have hlen1 : (encodeArray p.B_cnt prefs).length = p.r * p.B_cnt := by
    rw [length_encodeArray]; simp [prefs]
  have hlen2 : (encodeArray p.B_off offs).length = (p.r + 1) * p.B_off := by
    rw [length_encodeArray]; simp [offs]
  have hnodeOff_lt : nodeOff < 2 ^ w := by have := hslice.le_length; have := hEnv.henc; omega
  have hj_lt_w : j < 2 ^ w := lt_trans hj hr_lt
  have h1_end : nodeOff + p.r * p.B_cnt ≤ enc.length := by have := h1.le_length; rwa [hlen1] at this
  have h2_end : nodeOff + p.r * p.B_cnt + (p.r + 1) * p.B_off ≤ enc.length := by
    have := h2.le_length; rwa [hlen2] at this
  let evV := @evalVar w S_work enc scratch text
  let evC := @evalConst w S_work enc scratch text
  -- Step 1: `prev = slicePopcount f start (j * cspan)`
  set prev := slicePopcount f start (j * cspan)
  have evPrev : ∃ t, evalExpr w enc S_work scratch text env
      (.ite (.eq (.var regT1) (.const 0)) (.const 0)
        (eReadArr (.var regOff) (eSub (.var regT1) (.const 1)) (.var regBcnt))) =
      some (prev, t) := by
    have evJ := evV eJ hj_lt_w
    have ev0 := evC env 0 (Nat.two_pow_pos w)
    have evEq := evalExpr_eq hw1 evJ ev0
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0] at evEq
      have hprev0 : prev = 0 := by
        dsimp only [prev]; rw [hj0, Nat.zero_mul]
        have hle := slicePopcount_le_min f start 0
        rw [min_eq_left (Nat.zero_le _)] at hle; omega
      rw [hprev0]; exact ⟨_, evalExpr_ite_true evEq (by norm_num) ev0⟩
    · rw [ite_eq_right hj0] at evEq
      have evSub := evalExpr_eSub evJ (evC env 1 (Nat.one_lt_two_pow (by omega)))
      have hpos_le : nodeOff + (j - 1) * p.B_cnt + p.B_cnt ≤ enc.length := by
        have hmul : (j - 1 + 1) * p.B_cnt ≤ p.r * p.B_cnt := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      obtain ⟨ta, evA⟩ := evalExpr_eReadArr (evV eOff hnodeOff_lt) evSub
        (evV (val := p.B_cnt) hEnv.eBcnt hBcnt_lt) hBcnt_le_w hpos_le (by have := hEnv.henc; omega)
      have hrb : readBits enc (nodeOff + (j - 1) * p.B_cnt) p.B_cnt = prev := by
        have hget := hasSlice_readBits_encodeArray h1 (i := j - 1) (by simp [prefs]; omega)
          (hprefs_lt _ (List.getElem_mem _))
        have hval : prefs[j - 1]'(by simp [prefs]; omega) = prev := by
          simp only [prefs, List.getElem_map, List.getElem_range]
          have : j - 1 + 1 = j := by omega
          rw [this]
        rw [hget, hval]
      rw [hrb] at evA; exact ⟨_, evalExpr_ite_false evEq evA⟩
  obtain ⟨tPrev, evPrev⟩ := evPrev
  set env3 := Function.update env regT3 prev
  have hEnv3 := hEnv.update_ge (v := regT3) (val := prev) (by decide)
  have hprev_lt : prev < 2 ^ w := evalExpr_val_lt evPrev
  set cur := slicePopcount f start ((j + 1) * cspan)
  have evCur : ∃ t, evalExpr w enc S_work scratch text env3
      (eReadArr (.var regOff) (.var regT1) (.var regBcnt)) = some (cur, t) := by
    have evOff3 := evV (env := env3) (v := regOff) (val := nodeOff)
      (by trans env regOff; · dsimp only [env3]; simp [regOff, regT3]
          exact eOff) hnodeOff_lt
    have evJ3 := evV (env := env3) (v := regT1) (val := j)
      (by trans env regT1; · dsimp only [env3]; simp [regT1, regT3]
          exact eJ) hj_lt_w
    have hpos_le : nodeOff + j * p.B_cnt + p.B_cnt ≤ enc.length := by
      have hmul : (j + 1) * p.B_cnt ≤ p.r * p.B_cnt := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    obtain ⟨ta, evA⟩ := evalExpr_eReadArr evOff3 evJ3
      (evV (env := env3) (val := p.B_cnt) hEnv3.eBcnt hBcnt_lt)
      hBcnt_le_w hpos_le (by have := hEnv.henc; omega)
    have hrb : readBits enc (nodeOff + j * p.B_cnt) p.B_cnt = cur := by
      have hget := hasSlice_readBits_encodeArray h1 (i := j) (by simp [prefs]; omega)
        (hprefs_lt _ (List.getElem_mem _))
      have hval : prefs[j]'(by simp [prefs]; omega) = cur := by simp [prefs, cur]
      rw [hget, hval]
    rw [hrb] at evA; exact ⟨_, evA⟩
  obtain ⟨tCur, evCur⟩ := evCur
  set env4 := Function.update env3 regT4 cur
  have hEnv4 := hEnv3.update_ge (v := regT4) (val := cur) (by decide)
  have hcur_lt : cur < 2 ^ w := evalExpr_val_lt evCur
  have hchildCnt_eq : cur - prev = slicePopcount f (start + j * cspan) cspan := by
    have hsp : cur = prev + slicePopcount f (start + j * cspan) cspan := by
      dsimp only [cur, prev]; rw [Nat.add_mul, Nat.one_mul, slicePopcount_split]
    omega
  have evChildCnt := evalExpr_eSub
    (evV (env := env4) (v := regT4) (val := cur) (by simp [env4]) hcur_lt)
    (evV (env := env4) (v := regT3) (val := prev)
      (by dsimp only [env4, env3]; simp [regT4, regT3]) hprev_lt)
  rw [hchildCnt_eq] at evChildCnt
  set childCnt := slicePopcount f (start + j * cspan) cspan
  set env5 := Function.update env4 regT5 childCnt
  have hEnv5 := hEnv4.update_ge (v := regT5) (val := childCnt) (by decide)
  set offsBase := nodeOff + p.r * p.B_cnt
  have hoffsBase_lt : offsBase < 2 ^ w := by have := hEnv.henc; omega
  have evOffsBase : evalExpr w enc S_work scratch text env5
      (eAdd (.var regOff) (eMul (.var regR) (.var regBcnt))) = some (offsBase, 5) := by
    have evOff5 := evV (env := env5) (v := regOff) (val := nodeOff)
      (by trans env regOff; · dsimp only [env5, env4, env3]; simp [regOff, regT5, regT4, regT3]
          exact eOff) hnodeOff_lt
    have evMul := evalExpr_eMul (evV (env := env5) (val := p.r) hEnv5.eR hr_lt)
      (evV (env := env5) (val := p.B_cnt) hEnv5.eBcnt hBcnt_lt) (by omega : p.r * p.B_cnt < 2 ^ w)
    exact evalExpr_eAdd evOff5 evMul hoffsBase_lt
  set env6 := Function.update env5 regT6 offsBase
  have hEnv6 := hEnv5.update_ge (v := regT6) (val := offsBase) (by decide)
  set offJ := ((children.take j).map List.length).sum
  have evOffJ : ∃ t, evalExpr w enc S_work scratch text env6
      (eReadArr (.var regT6) (.var regT1) (.var regBoff)) = some (offJ, t) := by
    have evOB6 := evV (env := env6) (v := regT6) (val := offsBase) (by simp [env6]) hoffsBase_lt
    have evJ6 := evV (env := env6) (v := regT1) (val := j)
      (by trans env regT1
          · dsimp only [env6, env5, env4, env3]; simp [regT1, regT6, regT5, regT4, regT3]
          exact eJ) hj_lt_w
    have hpos_le : offsBase + j * p.B_off + p.B_off ≤ enc.length := by
      have hmul : (j + 1) * p.B_off ≤ (p.r + 1) * p.B_off := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    obtain ⟨ta, evA⟩ := evalExpr_eReadArr evOB6 evJ6
      (evV (env := env6) (val := p.B_off) hEnv6.eBoff hBoff_lt)
      hBoff_le_w hpos_le (by have := hEnv.henc; omega)
    have hrb : readBits enc (offsBase + j * p.B_off) p.B_off = offJ := by
      have hget := hasSlice_readBits_encodeArray h2 (i := j) (by simp [offs]; omega)
        (hoffs_lt _ (List.getElem_mem _))
      have hval : offs[j]'(by simp [offs]; omega) = offJ := by simp [offs, offJ]
      rw [hget, hval]
    rw [hrb] at evA; exact ⟨_, evA⟩
  obtain ⟨tOffJ, evOffJ⟩ := evOffJ
  set env7 := Function.update env6 regT7 offJ
  have hEnv7 := hEnv6.update_ge (v := regT7) (val := offJ) (by decide)
  have hoffJ_lt : offJ < 2 ^ w := evalExpr_val_lt evOffJ
  set offJ1 := ((children.take (j + 1)).map List.length).sum
  have evOffJ1 : ∃ t, evalExpr w enc S_work scratch text env7
      (eReadArr (.var regT6) (eAdd (.var regT1) (.const 1)) (.var regBoff)) = some (offJ1, t) := by
    have evOB7 := evV (env := env7) (v := regT6) (val := offsBase)
      (by dsimp only [env7, env6]; simp [regT7, regT6]) hoffsBase_lt
    have evJ7 := evV (env := env7) (v := regT1) (val := j)
      (by trans env regT1
          · dsimp only [env7, env6, env5, env4, env3]
            simp [regT1, regT7, regT6, regT5, regT4, regT3]
          exact eJ) hj_lt_w
    have evJ17 := evalExpr_eAdd evJ7 (evC env7 1 (Nat.one_lt_two_pow (by omega)))
      (by omega : j + 1 < 2 ^ w)
    have hpos_le : offsBase + (j + 1) * p.B_off + p.B_off ≤ enc.length := by
      have h1' : (j + 1) * p.B_off + p.B_off = (j + 2) * p.B_off := by ring
      have hmul : (j + 2) * p.B_off ≤ (p.r + 1) * p.B_off := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨ta, evA⟩ := evalExpr_eReadArr evOB7 evJ17
      (evV (env := env7) (val := p.B_off) hEnv7.eBoff hBoff_lt)
      hBoff_le_w hpos_le (by have := hEnv.henc; omega)
    have hrb : readBits enc (offsBase + (j + 1) * p.B_off) p.B_off = offJ1 := by
      have hget := hasSlice_readBits_encodeArray h2 (i := j + 1) (by simp [offs]; omega)
        (hoffs_lt _ (List.getElem_mem _))
      have hval : offs[j + 1]'(by simp [offs]; omega) = offJ1 := by simp [offs, offJ1]
      rw [hget, hval]
    rw [hrb] at evA; exact ⟨_, evA⟩
  obtain ⟨tOffJ1, evOffJ1⟩ := evOffJ1
  set env8 := Function.update env7 regT8 offJ1
  have hEnv8 := hEnv7.update_ge (v := regT8) (val := offJ1) (by decide)
  have hoffJ1_lt : offJ1 < 2 ^ w := evalExpr_val_lt evOffJ1
  set childOff := offsBase + (p.r + 1) * p.B_off + offJ
  have hchild_slice : HasSlice enc childOff (encodeSubtree p f d (start + j * cspan)) := by
    have hget := hasSlice_flatten_get h3 (i := j) (by simp [children]; omega)
    have hch_eq : children[j]'(by simp [children]; omega) =
        encodeSubtree p f d (start + j * cspan) := by simp [children]
    rw [hch_eq] at hget; exact hget
  have hchildOff_lt : childOff < 2 ^ w := by
    have := hchild_slice.le_length; have := hEnv.henc; omega
  have evChildOff : evalExpr w enc S_work scratch text env8
      (eAdd (eAdd (.var regT6) (eMul (eAdd (.var regR) (.const 1)) (.var regBoff)))
        (.var regT7)) = some (childOff, 9) := by
    have evOB8 := evV (env := env8) (v := regT6) (val := offsBase)
      (by dsimp only [env8, env7, env6]; simp [regT8, regT7, regT6]) hoffsBase_lt
    have evR18 := evalExpr_eAdd (evV (env := env8) (val := p.r) hEnv8.eR hr_lt)
      (evC env8 1 (Nat.one_lt_two_pow (by omega))) (by
        have : p.r + 1 ≤ (p.r + 1) * p.B_off :=
          Nat.le_mul_of_pos_right _ (by rw [mkDenseParams_B_off]; omega)
        have := hEnv.henc; omega)
    have evMul8 := evalExpr_eMul evR18
      (evV (env := env8) (val := p.B_off) hEnv8.eBoff hBoff_lt) (by have := hEnv.henc; omega)
    have evAdd8 := evalExpr_eAdd evOB8 evMul8 (by have := hEnv.henc; omega)
    have evOffJ8 := evV (env := env8) (v := regT7) (val := offJ)
      (by dsimp only [env8, env7]; simp [regT8, regT7]) hoffJ_lt
    exact evalExpr_eAdd evAdd8 evOffJ8 hchildOff_lt
  set env9 := Function.update env8 regT9 childOff
  have hEnv9 := hEnv8.update_ge (v := regT9) (val := childOff) (by decide)
  have hoff_diff : offJ1 - offJ = (encodeSubtree p f d (start + j * cspan)).length := by
    have htake : children.take (j + 1) =
        children.take j ++ [children[j]'(by simp [children]; omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [children]; omega)]; rfl
    have hsum : offJ1 = offJ + (children[j]'(by simp [children]; omega)).length := by
      dsimp only [offJ1, offJ]
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hch : children[j]'(by simp [children]; omega) =
        encodeSubtree p f d (start + j * cspan) := by simp [children]
    rw [hch] at hsum; omega
  have hpres : ∀ v, v < 33 → env9 v = env v := by
    intro v hv
    simp only [env9, env8, env7, env6, env5, env4, env3, Function.update_apply,
      regT9, regT8, regT7, regT6, regT5, regT4, regT3]
    split_ifs <;> omega
  obtain ⟨tBody, evBody⟩ := hbody env9 hEnv9 hpres
    (by dsimp only [env9, env8, env7, env6, env5, env4, env3]
        simp [regT9, regT8, regT7, regT6, regT5, regT4, regT3])
    (by dsimp only [env9, env8, env7, env6, env5]; simp [regT9, regT8, regT7, regT6, regT5])
    (by dsimp only [env9, env8, env7]; simpa [regT9, regT8, regT7] using hoff_diff)
    (by dsimp only [env9, env8, env7]; simpa [regT9, regT8, regT7] using hoffJ_lt)
    (by dsimp only [env9, env8]; simpa [regT9, regT8] using hoffJ1_lt)
    (by simp [env9, hchildOff_lt]) (by simp [env9, hchild_slice])
  unfold internalChildStep
  exact ⟨_, evalExpr_letIn evPrev (evalExpr_letIn evCur (evalExpr_letIn evChildCnt
    (evalExpr_letIn evOffsBase (evalExpr_letIn evOffJ (evalExpr_letIn evOffJ1
      (evalExpr_letIn evChildOff evBody))))))⟩

/-! ## Recursive `descendRankExpr` and `descendSelectExpr` -/

/-- Fixed-depth `RamExpr` computing `env regAcc + rank1 (bitSlice f start (p.r^d)) pos`. -/
def descendRankExpr : ℕ → RamExpr
  | 0 =>
    .ite (.eq (.var regCnt) (.const 0))
      (.var regAcc)
      (eAdd (.var regAcc) leafRankExpr)
  | d + 1 =>
    .ite (.eq (.var regCnt) (.const 0))
      (.var regAcc)
      (.ite (.lt (.var regCnt) (eAdd (.var regCmax) (.const 1)))
        (eAdd (.var regAcc) leafRankExpr)
        (.ite (.lt (.var regSpan) (eAdd (.var regBmax) (.const 1)))
          (eAdd (.var regAcc) leafRankExpr)
          (.letIn regT0 (eDiv (.var regSpan) (.var regR))
            (.letIn regT1 (eDiv (.var regArg) (.var regT0))
              (.letIn regT2 (eMod (.var regArg) (.var regT0))
                (internalChildStep
                  (.letIn regAcc (eAdd (.var regAcc) (.var regT3))
                    (.letIn regStart (eAdd (.var regStart) (eMul (.var regT1) (.var regT0)))
                      (.letIn regSpan (.var regT0)
                        (.letIn regOff (.var regT9)
                          (.letIn regLen (eSub (.var regT8) (.var regT7))
                            (.letIn regCnt (.var regT5)
                              (.letIn regArg (.var regT2)
                                (descendRankExpr d))))))))))))))

/-- Fixed-depth `RamExpr` computing the absolute index `start + x.val` of the `k`-th `1`-bit
inside the height-`d` subtree rooted at `(start, p.r^d)`. -/
def descendSelectExpr : ℕ → RamExpr
  | 0 => leafSelExpr
  | d + 1 =>
    .ite (.lt (.var regCnt) (eAdd (.var regCmax) (.const 1)))
      leafSelExpr
      (.ite (.lt (.var regSpan) (eAdd (.var regBmax) (.const 1)))
        leafSelExpr
        (.letIn regT0 (eDiv (.var regSpan) (.var regR))
          (.letIn regT2 (.readBits (.var regOff) (eMul (.var regR) (.var regBcnt)))
            (.letIn regT1
              (eReadArr (.var regTpred)
                (eAdd (eShl (.var regT2) (.var regBcnt)) (.var regArg))
                (.var regBcnt))
              (internalChildStep
                (.letIn regStart (eAdd (.var regStart) (eMul (.var regT1) (.var regT0)))
                  (.letIn regSpan (.var regT0)
                    (.letIn regOff (.var regT9)
                      (.letIn regLen (eSub (.var regT8) (.var regT7))
                        (.letIn regCnt (.var regT5)
                          (.letIn regArg (eSub (.var regArg) (.var regT3))
                            (descendSelectExpr d))))))))))))

/-- Exact Word-RAM evaluation of `descendRankExpr d`. -/
theorem evalExpr_descendRankExpr {w n L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {offPred offRank offSel : ℕ} (f : Fin n → Bool) (d : ℕ) :
    ∀ {env : ℕ → ℕ} {start nodeOff pos acc : ℕ},
      DenseTreeEnv w n L enc offPred offRank offSel env → d ≤ denseDepth → start ≤ n →
      pos < min ((mkDenseParams L).r ^ d) (n - start) →
      acc + slicePopcount f start ((mkDenseParams L).r ^ d) ≤ n →
      HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f d start) →
      env regStart = start → env regSpan = (mkDenseParams L).r ^ d → env regOff = nodeOff →
      env regLen = (encodeSubtree (mkDenseParams L) f d start).length →
      env regCnt = slicePopcount f start ((mkDenseParams L).r ^ d) →
      env regArg = pos → env regAcc = acc →
      ∃ t, evalExpr w enc S_work scratch text env (descendRankExpr d) =
        some (acc + rank1 (bitSlice f start ((mkDenseParams L).r ^ d)) pos, t) := by
  let evV := @evalVar w S_work enc scratch text
  let evC := @evalConst w S_work enc scratch text
  induction d with
  | zero =>
    intro env start nodeOff pos acc hEnv hd hstart hpos hacc hslice
      eStart eSpan eOff eLen eCnt eArg eAcc
    obtain ⟨hw1, _, _, _, _, hS_lt, _, _, _, _, _, _, _, _, _, _, _, _⟩ := env_bounds hEnv
    have hr_pos := denseParams_r_pos hEnv.hL
    set p := mkDenseParams L
    have hacc_lt : acc < 2 ^ w := by have := hEnv.hn; omega
    have hc_le_S : slicePopcount f start (p.r ^ 0) ≤ p.S_top := by
      have h1 := slicePopcount_le_min f start (p.r ^ 0)
      have h2 : p.r ^ 0 ≤ p.S_top := by
        rw [mkDenseParams_S_top]; exact Nat.pow_le_pow_right hr_pos hd
      exact h1.trans ((min_le_left _ _).trans h2)
    have evCnt := evV eCnt (by omega : slicePopcount f start (p.r ^ 0) < 2 ^ w)
    have evEq := evalExpr_eq hw1 evCnt (evC env 0 (Nat.two_pow_pos w))
    unfold descendRankExpr
    by_cases hc0 : slicePopcount f start (p.r ^ 0) = 0
    · rw [ite_eq_left hc0] at evEq
      rw [slicePopcount_zero_rank1 f start (p.r ^ 0) pos hc0, Nat.add_zero]
      exact ⟨_, evalExpr_ite_true evEq (by norm_num) (evV eAcc hacc_lt)⟩
    · rw [ite_eq_right hc0] at evEq
      have hleaf : isTreeLeaf p f 0 start = true :=
        (isTreeLeaf_eq_true_iff p f 0 start).mpr (Or.inl rfl)
      have hpos_S : pos ≤ p.S_top := by
        have h1 : pos < p.r ^ 0 := lt_of_lt_of_le hpos (min_le_left _ _)
        have h2 : p.r ^ 0 ≤ p.S_top := by
          rw [mkDenseParams_S_top]; exact Nat.pow_le_pow_right hr_pos hd
        omega
      obtain ⟨tl, evLeaf⟩ := evalExpr_leafRankExpr hEnv f hd hstart hleaf hc0 hpos_S hslice
        eStart eSpan eOff eLen eCnt eArg
      have hres_lt : acc + rank1 (bitSlice f start (p.r ^ 0)) pos < 2 ^ w := by
        have hrk : rank1 (bitSlice f start (p.r ^ 0)) pos ≤ slicePopcount f start (p.r ^ 0) := by
          rw [rank1_eq_card_filter, slicePopcount_eq_popcount, popcount_eq_card_filter]
          exact Finset.card_le_card fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
        have := hEnv.hn; omega
      exact ⟨_, evalExpr_ite_false evEq (evalExpr_eAdd (evV eAcc hacc_lt) evLeaf hres_lt)⟩
  | succ d ih =>
    intro env start nodeOff pos acc hEnv hd hstart hpos hacc hslice
      eStart eSpan eOff eLen eCnt eArg eAcc
    obtain ⟨hw1, _, _, _, _, hS_lt, hbmax_lt, _, _, _, hr_lt, hcmax_lt, _, _, _, _, _, _⟩ :=
      env_bounds hEnv
    have hr_pos := denseParams_r_pos hEnv.hL
    set p := mkDenseParams L
    set span := p.r ^ (d + 1)
    set c := slicePopcount f start span
    have hacc_lt : acc < 2 ^ w := by have := hEnv.hn; omega
    have hspan_le : span ≤ p.S_top := by
      rw [mkDenseParams_S_top]; exact Nat.pow_le_pow_right hr_pos hd
    have hc_le : c ≤ p.S_top :=
      (slicePopcount_le_min f start span).trans ((min_le_left _ _).trans hspan_le)
    have hpos_S : pos ≤ p.S_top := le_of_lt (lt_of_lt_of_le hpos ((min_le_left _ _).trans hspan_le))
    have hres_lt : acc + rank1 (bitSlice f start span) pos < 2 ^ w := by
      have hrk : rank1 (bitSlice f start span) pos ≤ c := by
        dsimp only [c]
        rw [rank1_eq_card_filter, slicePopcount_eq_popcount, popcount_eq_card_filter]
        exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have := hEnv.hn; omega
    have evCnt := evV eCnt (by omega : c < 2 ^ w)
    have evEq := evalExpr_eq hw1 evCnt (evC env 0 (Nat.two_pow_pos w))
    rw [descendRankExpr]
    by_cases hc0 : c = 0
    · rw [ite_eq_left hc0] at evEq
      rw [slicePopcount_zero_rank1 f start span pos hc0, Nat.add_zero]
      exact ⟨_, evalExpr_ite_true evEq (by norm_num) (evV eAcc hacc_lt)⟩
    · rw [ite_eq_right hc0] at evEq
      have evOne := evC env 1 (Nat.one_lt_two_pow (by omega))
      have evLt1 := evalExpr_lt hw1 evCnt
        (evalExpr_eAdd (evV (val := p.c_max) hEnv.eCmax (by omega)) evOne hcmax_lt)
      by_cases hc_small : c < p.c_max + 1
      · rw [ite_eq_left hc_small] at evLt1
        have hleaf : isTreeLeaf p f (d + 1) start = true :=
          (isTreeLeaf_eq_true_iff p f (d + 1) start).mpr
            (Or.inr (Or.inl (by change c ≤ p.c_max; omega)))
        obtain ⟨tl, evLeaf⟩ := evalExpr_leafRankExpr hEnv f hd hstart hleaf hc0 hpos_S hslice
          eStart eSpan eOff eLen eCnt eArg
        exact ⟨_, evalExpr_ite_false evEq
          (evalExpr_ite_true evLt1 (by norm_num) (evalExpr_eAdd (evV eAcc hacc_lt) evLeaf hres_lt))⟩
      · rw [ite_eq_right hc_small] at evLt1
        have evSpan := evV eSpan (by omega : span < 2 ^ w)
        have evLt2 := evalExpr_lt hw1 evSpan
          (evalExpr_eAdd (evV (val := p.b_max) hEnv.eBmax (by omega)) evOne hbmax_lt)
        by_cases hsp_small : span < p.b_max + 1
        · rw [ite_eq_left hsp_small] at evLt2
          have hleaf : isTreeLeaf p f (d + 1) start = true :=
            (isTreeLeaf_eq_true_iff p f (d + 1) start).mpr
              (Or.inr (Or.inr (by change span ≤ p.b_max; omega)))
          obtain ⟨tl, evLeaf⟩ := evalExpr_leafRankExpr hEnv f hd hstart hleaf hc0 hpos_S hslice
            eStart eSpan eOff eLen eCnt eArg
          exact ⟨_, evalExpr_ite_false evEq (evalExpr_ite_false evLt1
            (evalExpr_ite_true evLt2 (by norm_num)
              (evalExpr_eAdd (evV eAcc hacc_lt) evLeaf hres_lt)))⟩
        · rw [ite_eq_right hsp_small] at evLt2
          have hleaf_false : isTreeLeaf p f (d + 1) start = false := by
            cases h : isTreeLeaf p f (d + 1) start with
            | false => rfl
            | true =>
              exfalso; have hiff := (isTreeLeaf_eq_true_iff p f (d + 1) start).mp h
              change d + 1 = 0 ∨ c ≤ p.c_max ∨ span ≤ p.b_max at hiff; omega
          set cspan := p.r ^ d
          have hcspan_pos : 0 < cspan := Nat.pos_of_ne_zero (pow_ne_zero d hr_pos.ne')
          have hdiv_span : span / p.r = cspan := by
            dsimp only [span, cspan]; rw [Nat.pow_succ, Nat.mul_div_cancel _ hr_pos]
          have evCspan := evalExpr_eDiv evSpan (evV (val := p.r) hEnv.eR hr_lt)
          rw [hdiv_span] at evCspan
          set envA := Function.update env regT0 cspan
          have hEnvA := hEnv.update_ge (v := regT0) (val := cspan) (by decide)
          have hcspan_lt : cspan < 2 ^ w := evalExpr_val_lt evCspan
          set j := pos / cspan
          set rem := pos % cspan
          have hj_lt : j < p.r := by
            have h1 : pos < p.r * cspan := by
              have hlt : pos < span := lt_of_lt_of_le hpos (min_le_left _ _)
              simpa [span, cspan, Nat.pow_succ'] using hlt
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h1)
          have evJ := evalExpr_eDiv
            (evV (env := envA) (v := regArg) (val := pos)
              (by trans env regArg; · dsimp only [envA]; simp [regArg, regT0]
                  exact eArg) (by omega))
            (evV (env := envA) (v := regT0) (val := cspan) (by simp [envA]) hcspan_lt)
          set envB := Function.update envA regT1 j
          have hEnvB := hEnvA.update_ge (v := regT1) (val := j) (by decide)
          have evRem := evalExpr_eMod
            (evV (env := envB) (v := regArg) (val := pos)
              (by trans env regArg; · dsimp only [envB, envA]; simp [regArg, regT1, regT0]
                  exact eArg) (by omega))
            (evV (env := envB) (v := regT0) (val := cspan)
              (by dsimp only [envB, envA]; simp [regT1, regT0]) hcspan_lt)
          set envC := Function.update envB regT2 rem
          have hEnvC := hEnvB.update_ge (v := regT2) (val := rem) (by decide)
          have hrem_lt : rem < 2 ^ w := evalExpr_val_lt evRem
          have hpos_eq : pos = j * cspan + rem := by
            have := Nat.div_add_mod pos cspan; dsimp only [j, rem]; rw [Nat.mul_comm]; omega
          have hstart_child_le : start + j * cspan ≤ n := by
            have : pos < n - start := lt_of_lt_of_le hpos (min_le_right _ _); omega
          have hrem_in : rem < min cspan (n - (start + j * cspan)) := by
            have h1 : rem < cspan := Nat.mod_lt pos hcspan_pos
            have h2 : pos < n - start := lt_of_lt_of_le hpos (min_le_right _ _)
            omega
          have hrank_split :
              acc + rank1 (bitSlice f start span) pos =
                (acc + slicePopcount f start (j * cspan)) +
                  rank1 (bitSlice f (start + j * cspan) cspan) rem := by
            have h1 := rank1_bitSlice f start span pos hpos
            have h2 := rank1_bitSlice f (start + j * cspan) cspan rem hrem_in
            have h3 : start + j * cspan + rem = start + pos := by omega
            rw [h3] at h2
            have h4 : slicePopcount f 0 (start + j * cspan) =
                slicePopcount f 0 start + slicePopcount f start (j * cspan) := by
              simpa using slicePopcount_split f 0 start (j * cspan)
            omega
          obtain ⟨tStep, evStep⟩ := evalExpr_internalChildStep hEnvC f hd hc0 hleaf_false hslice
            hj_lt
            (by trans env regOff; · simp [regOff, regT2, regT1, regT0]
                exact eOff)
            (by simp [regT2, regT1])
            (res := acc + rank1 (bitSlice f start span) pos)
            (fun env9 hEnv9 hpres eT3 eT5 hdiff hT7 hT8 hT9 hchild_slice => by
              set prev := slicePopcount f start (j * cspan)
              set childCnt := slicePopcount f (start + j * cspan) cspan
              set childOff := env9 regT9
              set childLen := env9 regT8 - env9 regT7
              have hprev_child_le : prev + childCnt ≤ c := by
                have hsp : slicePopcount f start ((j + 1) * cspan) = prev + childCnt := by
                  dsimp only [prev, childCnt]; rw [Nat.add_mul, Nat.one_mul, slicePopcount_split]
                have hle : slicePopcount f start ((j + 1) * cspan) ≤ c := by
                  have hsub : (j + 1) * cspan ≤ span := by
                    have h1 : (j + 1) * cspan ≤ p.r * cspan := Nat.mul_le_mul_right _ hj_lt
                    simpa [span, cspan, Nat.pow_succ'] using h1
                  dsimp only [c]; rw [slicePopcount_eq_card, slicePopcount_eq_card]
                  exact Finset.card_le_card fun i hi => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                    exact ⟨hi.1, by omega, hi.2.2⟩
                omega
              have hacc'_le : (acc + prev) + childCnt ≤ n := by omega
              have hacc'_lt : acc + prev < 2 ^ w := by have := hEnv.hn; omega
              have hchildStart_lt : start + j * cspan < 2 ^ w := by have := hEnv.hn; omega
              have evAcc1 := evalExpr_eAdd
                (evV (env := env9) (v := regAcc) (val := acc)
                  (by rw [hpres regAcc (by decide)]; trans env regAcc
                      · simp [regAcc, regT2, regT1, regT0]
                      · exact eAcc) hacc_lt)
                (evV (env := env9) eT3 (by omega : prev < 2 ^ w)) hacc'_lt
              set e1 := Function.update env9 regAcc (acc + prev)
              have hE1 := hEnv9.update_ge (v := regAcc) (val := acc + prev) (by decide)
              have evStart2 := evalExpr_eAdd
                (evV (env := e1) (v := regStart) (val := start)
                  (by trans env9 regStart; · dsimp only [e1]; simp [regStart, regAcc]
                      rw [hpres regStart (by decide)]; trans env regStart
                      · simp [regStart, regT2, regT1, regT0]
                      · exact eStart) (lt_of_le_of_lt hstart hEnv.hn))
                (evalExpr_eMul
                  (evV (env := e1) (v := regT1) (val := j)
                    (by trans env9 regT1; · dsimp only [e1]; simp [regT1, regAcc]
                        rw [hpres regT1 (by decide)]; simp [regT2, regT1])
                    (lt_trans hj_lt hr_lt))
                  (evV (env := e1) (v := regT0) (val := cspan)
                    (by trans env9 regT0; · dsimp only [e1]; simp [regT0, regAcc]
                        rw [hpres regT0 (by decide)]; simp [regT2, regT1, regT0]) hcspan_lt)
                  (by omega : j * cspan < 2 ^ w))
                hchildStart_lt
              set e2 := Function.update e1 regStart (start + j * cspan)
              have hE2 := hE1.update_ge (v := regStart) (val := start + j * cspan) (by decide)
              have evSpan3 := evV (env := e2) (v := regT0) (val := cspan)
                (by trans env9 regT0; · dsimp only [e2, e1]; simp [regT0, regStart, regAcc]
                    rw [hpres regT0 (by decide)]; simp [regT2, regT1, regT0]) hcspan_lt
              set e3 := Function.update e2 regSpan cspan
              have hE3 := hE2.update_ge (v := regSpan) (val := cspan) (by decide)
              have evOff4 := evV (env := e3) (v := regT9) (val := childOff)
                (by dsimp only [e3, e2, e1]; simp [regT9, regSpan, regStart, regAcc, childOff]) hT9
              set e4 := Function.update e3 regOff childOff
              have hE4 := hE3.update_ge (v := regOff) (val := childOff) (by decide)
              have evLen5 := evalExpr_eSub
                (evV (env := e4) (v := regT8) (val := env9 regT8)
                  (by dsimp only [e4, e3, e2, e1]; simp [regT8, regOff, regSpan, regStart, regAcc])
                  hT8)
                (evV (env := e4) (v := regT7) (val := env9 regT7)
                  (by dsimp only [e4, e3, e2, e1]; simp [regT7, regOff, regSpan, regStart, regAcc])
                  hT7)
              set e5 := Function.update e4 regLen childLen
              have hE5 := hE4.update_ge (v := regLen) (val := childLen) (by decide)
              have evCnt6 := evV (env := e5) (v := regT5) (val := childCnt)
                (by trans env9 regT5
                    · dsimp only [e5, e4, e3, e2, e1]
                      simp [regT5, regLen, regOff, regSpan, regStart, regAcc]
                    exact eT5) (by have := hEnv.hn; omega)
              set e6 := Function.update e5 regCnt childCnt
              have hE6 := hE5.update_ge (v := regCnt) (val := childCnt) (by decide)
              have evArg7 := evV (env := e6) (v := regT2) (val := rem)
                (by trans env9 regT2
                    · dsimp only [e6, e5, e4, e3, e2, e1]
                      simp [regT2, regCnt, regLen, regOff, regSpan, regStart, regAcc]
                    rw [hpres regT2 (by decide)]; simp) hrem_lt
              set e7 := Function.update e6 regArg rem
              have hE7 := hE6.update_ge (v := regArg) (val := rem) (by decide)
              obtain ⟨tRec, evRec⟩ :=
                ih hE7 (by omega) hstart_child_le hrem_in hacc'_le hchild_slice
                (by simp [regArg, regCnt, regLen, regOff, regSpan, regStart])
                (by simp [regArg, regCnt, regLen, regOff, regSpan])
                (by simp [regArg, regCnt, regLen, regOff])
                (by simpa [regArg, regCnt, regLen] using hdiff)
                (by simp [regArg, regCnt, childCnt]) (by simp)
                (by simp [regArg, regCnt, regLen, regOff, regSpan, regStart, regAcc])
              rw [← hrank_split] at evRec
              exact ⟨_, evalExpr_letIn evAcc1 (evalExpr_letIn evStart2 (evalExpr_letIn evSpan3
                (evalExpr_letIn evOff4 (evalExpr_letIn evLen5 (evalExpr_letIn evCnt6
                  (evalExpr_letIn evArg7 evRec))))))⟩)
          exact ⟨_, evalExpr_ite_false evEq (evalExpr_ite_false evLt1 (evalExpr_ite_false evLt2
            (evalExpr_letIn evCspan (evalExpr_letIn evJ (evalExpr_letIn evRem evStep)))))⟩

/-- Exact Word-RAM evaluation of `descendSelectExpr d`. -/
theorem evalExpr_descendSelectExpr {w n L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {offPred offRank offSel : ℕ} (f : Fin n → Bool) (d : ℕ) :
    ∀ {env : ℕ → ℕ} {start nodeOff k : ℕ},
      DenseTreeEnv w n L enc offPred offRank offSel env → d ≤ denseDepth → start ≤ n → 1 ≤ k →
      k ≤ slicePopcount f start ((mkDenseParams L).r ^ d) →
      HasSlice enc nodeOff (encodeSubtree (mkDenseParams L) f d start) →
      env regStart = start → env regSpan = (mkDenseParams L).r ^ d → env regOff = nodeOff →
      env regLen = (encodeSubtree (mkDenseParams L) f d start).length →
      env regCnt = slicePopcount f start ((mkDenseParams L).r ^ d) → env regArg = k →
      ∃ x : Fin (min ((mkDenseParams L).r ^ d) (n - start)),
        select1 (bitSlice f start ((mkDenseParams L).r ^ d)) k = some x ∧
        ∃ t, evalExpr w enc S_work scratch text env (descendSelectExpr d) =
          some (start + x.val, t) := by
  let evV := @evalVar w S_work enc scratch text
  let evC := @evalConst w S_work enc scratch text
  induction d with
  | zero =>
    intro env start nodeOff k hEnv hd hstart hk1 hk2 hslice eStart eSpan eOff eLen eCnt eArg
    have hleaf : isTreeLeaf (mkDenseParams L) f 0 start = true :=
      (isTreeLeaf_eq_true_iff _ f 0 start).mpr (Or.inl rfl)
    unfold descendSelectExpr
    exact evalExpr_leafSelExpr hEnv f hd hstart hleaf hk1 hk2 hslice
      eStart eSpan eOff eLen eCnt eArg
  | succ d ih =>
    intro env start nodeOff k hEnv hd hstart hk1 hk2 hslice eStart eSpan eOff eLen eCnt eArg
    obtain ⟨hw1, hBcnt_le_w, _, _, hrBcnt_le_w, hS_lt, hbmax_lt, _, hBcnt_lt, _, hr_lt, hcmax_lt,
      hoffPred_lt, _, _, _, _, _⟩ := env_bounds hEnv
    have hr_pos := denseParams_r_pos hEnv.hL
    have hS_lt_B := denseParams_S_top_lt_two_pow_B_cnt hEnv.hL
    set p := mkDenseParams L
    set span := p.r ^ (d + 1)
    set c := slicePopcount f start span
    have hspan_le : span ≤ p.S_top := by
      rw [mkDenseParams_S_top]; exact Nat.pow_le_pow_right hr_pos hd
    have hc_le : c ≤ p.S_top :=
      (slicePopcount_le_min f start span).trans ((min_le_left _ _).trans hspan_le)
    have hc0 : c ≠ 0 := by omega
    have evCnt := evV eCnt (by omega : c < 2 ^ w)
    have evOne := evC env 1 (Nat.one_lt_two_pow (by omega))
    have evLt1 := evalExpr_lt hw1 evCnt
      (evalExpr_eAdd (evV (val := p.c_max) hEnv.eCmax (by omega : p.c_max < 2 ^ w)) evOne hcmax_lt)
    rw [descendSelectExpr]
    by_cases hc_small : c < p.c_max + 1
    · rw [ite_eq_left hc_small] at evLt1
      have hleaf : isTreeLeaf p f (d + 1) start = true :=
        (isTreeLeaf_eq_true_iff p f (d + 1) start).mpr
          (Or.inr (Or.inl (by change c ≤ p.c_max; omega)))
      obtain ⟨x, hx, tl, evLeaf⟩ := evalExpr_leafSelExpr hEnv f hd hstart hleaf hk1 hk2 hslice
        eStart eSpan eOff eLen eCnt eArg
      exact ⟨x, hx, _, evalExpr_ite_true evLt1 (by norm_num) evLeaf⟩
    · rw [ite_eq_right hc_small] at evLt1
      have evSpan := evV eSpan (by omega : span < 2 ^ w)
      have evLt2 := evalExpr_lt hw1 evSpan
        (evalExpr_eAdd (evV (val := p.b_max) hEnv.eBmax (by omega)) evOne hbmax_lt)
      by_cases hsp_small : span < p.b_max + 1
      · rw [ite_eq_left hsp_small] at evLt2
        have hleaf : isTreeLeaf p f (d + 1) start = true :=
          (isTreeLeaf_eq_true_iff p f (d + 1) start).mpr
            (Or.inr (Or.inr (by change span ≤ p.b_max; omega)))
        obtain ⟨x, hx, tl, evLeaf⟩ := evalExpr_leafSelExpr hEnv f hd hstart hleaf hk1 hk2 hslice
          eStart eSpan eOff eLen eCnt eArg
        exact ⟨x, hx, _, evalExpr_ite_false evLt1 (evalExpr_ite_true evLt2 (by norm_num) evLeaf)⟩
      · rw [ite_eq_right hsp_small] at evLt2
        have hleaf_false : isTreeLeaf p f (d + 1) start = false := by
          cases h : isTreeLeaf p f (d + 1) start with
          | false => rfl
          | true =>
            exfalso
            have hiff := (isTreeLeaf_eq_true_iff p f (d + 1) start).mp h
            change d + 1 = 0 ∨ c ≤ p.c_max ∨ span ≤ p.b_max at hiff
            omega
        obtain ⟨xTop, hxTop, hxTop_full⟩ := select1_bitSlice f start span k hk1 hk2
        refine ⟨xTop, hxTop, ?_⟩
        set cspan := p.r ^ d
        have hdiv_span : span / p.r = cspan := by
          dsimp only [span, cspan]; rw [Nat.pow_succ, Nat.mul_div_cancel _ hr_pos]
        have evCspan := evalExpr_eDiv evSpan (evV (val := p.r) hEnv.eR hr_lt)
        rw [hdiv_span] at evCspan
        set envA := Function.update env regT0 cspan
        have hEnvA := hEnv.update_ge (v := regT0) (val := cspan) (by decide)
        have hcspan_lt : cspan < 2 ^ w := evalExpr_val_lt evCspan
        obtain ⟨h1, _, _, hprefs_lt, _⟩ := internalNode_slices hEnv.hL f hd hc0 hleaf_false hslice
        set prefs := (List.range p.r).map fun i => slicePopcount f start ((i + 1) * cspan)
        set P := packArray p.B_cnt prefs
        have hlen1 : (encodeArray p.B_cnt prefs).length = p.r * p.B_cnt := by
          rw [length_encodeArray]; simp [prefs]
        have hP_lt : P < 2 ^ (p.r * p.B_cnt) := by
          have h := packArray_lt p.B_cnt prefs hprefs_lt; simpa [prefs] using h
        have hreadP : readBits enc nodeOff (p.r * p.B_cnt) = P := by
          have h := h1.readBits_eq (off := 0) (len := p.r * p.B_cnt) (by rw [hlen1]; omega)
          rw [Nat.add_zero] at h; rw [h]
          have ha := readBits_encodeArray_all p.B_cnt prefs hprefs_lt; simpa [prefs] using ha
        have evP := evalExpr_readBits
          (evV (env := envA) (v := regOff) (val := nodeOff)
            (by trans env regOff; · dsimp only [envA]; simp [regOff, regT0]
                exact eOff) (by have := hslice.le_length; have := hEnv.henc; omega))
          (evalExpr_eMul (evV (env := envA) (val := p.r) hEnvA.eR hr_lt)
            (evV (env := envA) (val := p.B_cnt) hEnvA.eBcnt hBcnt_lt)
            (lt_of_le_of_lt hrBcnt_le_w Nat.lt_two_pow_self))
          hrBcnt_le_w (by have := h1.le_length; rwa [hlen1] at this)
        rw [hreadP] at evP
        set envB := Function.update envA regT2 P
        have hEnvB := hEnvA.update_ge (v := regT2) (val := P) (by decide)
        have hP_lt_w : P < 2 ^ w := evalExpr_val_lt evP
        have hex_j : ∃ j, j < p.r ∧ k ≤ slicePopcount f start ((j + 1) * cspan) := by
          refine ⟨p.r - 1, by omega, ?_⟩
          have heq : (p.r - 1 + 1) * cspan = span := by
            have : p.r - 1 + 1 = p.r := by omega
            rw [this]; dsimp only [span, cspan]; rw [Nat.pow_succ']
          rwa [heq]
        classical
        set j := Nat.find hex_j
        have hj_spec := Nat.find_spec hex_j
        have hj_lt : j < p.r := hj_spec.1
        have hj_ge : k ≤ slicePopcount f start ((j + 1) * cspan) := hj_spec.2
        have hj_min : ∀ i, i < j → slicePopcount f start ((i + 1) * cspan) < k := by
          intro i hi; have hnot := Nat.find_min hex_j hi; push Not at hnot
          exact hnot (lt_trans hi hj_lt)
        have hpred_eq : predSearch p.r p.B_cnt P k = j := by
          refine predSearch_packArray (by simp [prefs]) hprefs_lt ?_ hj_lt ?_ ?_
          · intro a b ha hb hab
            simp only [prefs, List.getElem_map, List.getElem_range]
            rw [slicePopcount_eq_card, slicePopcount_eq_card]
            exact Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have : (a + 1) * cspan ≤ (b + 1) * cspan := Nat.mul_le_mul_right _ (by omega)
              exact ⟨hi.1, by omega, hi.2.2⟩
          · intro i hi; simp only [prefs, List.getElem_map, List.getElem_range]; exact hj_min i hi
          · simp only [prefs, List.getElem_map, List.getElem_range]; exact hj_ge
        have hk_lt_B : k < 2 ^ p.B_cnt :=
          lt_of_le_of_lt (hk2.trans hc_le) (lt_trans (Nat.lt_succ_self _) hS_lt_B)
        have hpred_key_lt : P * 2 ^ p.B_cnt + k < 2 ^ ((p.r + 1) * p.B_cnt) := by
          have hpow : 2 ^ ((p.r + 1) * p.B_cnt) = 2 ^ (p.r * p.B_cnt) * 2 ^ p.B_cnt := by
            rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
          rw [hpow]
          have h1' : (P + 1) * 2 ^ p.B_cnt ≤ 2 ^ (p.r * p.B_cnt) * 2 ^ p.B_cnt :=
            Nat.mul_le_mul_right _ hP_lt
          rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        have hpred_addr_le : offPred + (P * 2 ^ p.B_cnt + k) * p.B_cnt + p.B_cnt ≤ enc.length := by
          have h1' : (P * 2 ^ p.B_cnt + k + 1) * p.B_cnt ≤ (tablePred p).length := by
            rw [length_tablePred]; exact Nat.mul_le_mul_right _ hpred_key_lt
          rw [Nat.add_mul, Nat.one_mul] at h1'
          have hle : offPred + (tablePred p).length ≤ enc.length := hEnv.hpred.le_length; omega
        have hpred_addr_lt : offPred + (P * 2 ^ p.B_cnt + k) * p.B_cnt < 2 ^ w := by
          have := hEnv.henc; omega
        have hpred_key_lt_w : P * 2 ^ p.B_cnt + k < 2 ^ w := by
          have : P * 2 ^ p.B_cnt + k ≤ (P * 2 ^ p.B_cnt + k) * p.B_cnt :=
            Nat.le_mul_of_pos_right _ (by rw [mkDenseParams_B_cnt]; omega)
          omega
        have evPredKey := evalExpr_eAdd
          (evalExpr_eShl (evV (env := envB) (v := regT2) (val := P) (by simp [envB]) hP_lt_w)
            (evV (env := envB) (val := p.B_cnt) hEnvB.eBcnt hBcnt_lt)
            (by omega : P * 2 ^ p.B_cnt < 2 ^ w))
          (evV (env := envB) (v := regArg) (val := k)
            (by trans env regArg; · dsimp only [envB, envA]; simp [regArg, regT2, regT0]
                exact eArg) (by omega))
          hpred_key_lt_w
        obtain ⟨tJ, evJ⟩ := evalExpr_eReadArr
          (evV (env := envB) hEnvB.eTpred hoffPred_lt) evPredKey
          (evV (env := envB) (val := p.B_cnt) hEnvB.eBcnt hBcnt_lt)
          hBcnt_le_w hpred_addr_le hpred_addr_lt
        have hreadJ : readBits enc (offPred + (P * 2 ^ p.B_cnt + k) * p.B_cnt) p.B_cnt = j := by
          have hbd : (P * 2 ^ p.B_cnt + k) * p.B_cnt + p.B_cnt ≤ (tablePred p).length := by
            rw [length_tablePred]
            have : (P * 2 ^ p.B_cnt + k + 1) * p.B_cnt ≤ _ := Nat.mul_le_mul_right _ hpred_key_lt
            rwa [Nat.add_mul, Nat.one_mul] at this
          rw [hEnv.hpred.readBits_eq hbd]
          have htp := readBits_tablePred hEnv.hL hP_lt hk_lt_B
          simpa [p, hpred_eq] using htp
        rw [hreadJ] at evJ
        set envC := Function.update envB regT1 j
        have hEnvC := hEnvB.update_ge (v := regT1) (val := j) (by decide)
        set prev := slicePopcount f start (j * cspan)
        set childCnt := slicePopcount f (start + j * cspan) cspan
        have hprev_lt_k : prev < k := by
          by_cases hj0 : j = 0
          · have h0 : prev = 0 := by
              dsimp only [prev]; rw [hj0, Nat.zero_mul]
              have hle := slicePopcount_le_min f start 0
              rw [min_eq_left (Nat.zero_le _)] at hle; omega
            omega
          · have hlt := hj_min (j - 1) (by omega)
            have : j - 1 + 1 = j := by omega
            simpa [prev, this] using hlt
        have hcur_eq : slicePopcount f start ((j + 1) * cspan) = prev + childCnt := by
          dsimp only [prev, childCnt]; rw [Nat.add_mul, Nat.one_mul, slicePopcount_split]
        have hk'_ge : 1 ≤ k - prev := by omega
        have hk'_le : k - prev ≤ childCnt := by omega
        have hstart_child_le : start + j * cspan ≤ n := by
          by_contra hgt
          have h0 : n - (start + j * cspan) = 0 := by omega
          have hle := slicePopcount_le_min f (start + j * cspan) cspan
          rw [h0, min_eq_right (Nat.zero_le _)] at hle; omega
        obtain ⟨tStep, evStep⟩ := evalExpr_internalChildStep hEnvC f hd hc0 hleaf_false hslice
          hj_lt
          (by trans env regOff; · simp [regOff, regT1, regT2, regT0]
              exact eOff)
          (by simp)
          (res := start + xTop.val)
          (fun env9 hEnv9 hpres eT3 eT5 hdiff hT7 hT8 hT9 hchild_slice => by
            set childOff := env9 regT9
            set childLen := env9 regT8 - env9 regT7
            have hchildStart_lt : start + j * cspan < 2 ^ w := by have := hEnv.hn; omega
            have evStart1 := evalExpr_eAdd
              (evV (env := env9) (v := regStart) (val := start)
                (by rw [hpres regStart (by decide)]; trans env regStart
                    · simp [regStart, regT1, regT2, regT0]
                    · exact eStart) (lt_of_le_of_lt hstart hEnv.hn))
              (evalExpr_eMul
                (evV (env := env9) (v := regT1) (val := j)
                  (by rw [hpres regT1 (by decide)]; simp) (lt_trans hj_lt hr_lt))
                (evV (env := env9) (v := regT0) (val := cspan)
                  (by rw [hpres regT0 (by decide)]; simp [regT1, regT2, regT0]) hcspan_lt)
                (by omega : j * cspan < 2 ^ w))
              hchildStart_lt
            set e1 := Function.update env9 regStart (start + j * cspan)
            have hE1 := hEnv9.update_ge (v := regStart) (val := start + j * cspan) (by decide)
            have evSpan2 := evV (env := e1) (v := regT0) (val := cspan)
              (by trans env9 regT0; · dsimp only [e1]; simp [regT0, regStart]
                  rw [hpres regT0 (by decide)]; simp [regT1, regT2, regT0]) hcspan_lt
            set e2 := Function.update e1 regSpan cspan
            have hE2 := hE1.update_ge (v := regSpan) (val := cspan) (by decide)
            have evOff3 := evV (env := e2) (v := regT9) (val := childOff)
              (by dsimp only [e2, e1]; simp [regT9, regSpan, regStart, childOff]) hT9
            set e3 := Function.update e2 regOff childOff
            have hE3 := hE2.update_ge (v := regOff) (val := childOff) (by decide)
            have evLen4 := evalExpr_eSub
              (evV (env := e3) (v := regT8) (val := env9 regT8)
                (by dsimp only [e3, e2, e1]; simp [regT8, regOff, regSpan, regStart]) hT8)
              (evV (env := e3) (v := regT7) (val := env9 regT7)
                (by dsimp only [e3, e2, e1]; simp [regT7, regOff, regSpan, regStart]) hT7)
            set e4 := Function.update e3 regLen childLen
            have hE4 := hE3.update_ge (v := regLen) (val := childLen) (by decide)
            have hchildCnt_lt : childCnt < 2 ^ w := by
              have hle := (slicePopcount_le_min f (start + j * cspan) cspan).trans (min_le_left _ _)
              omega
            have evCnt5 := evV (env := e4) (v := regT5) (val := childCnt)
              (by trans env9 regT5
                  · dsimp only [e4, e3, e2, e1]; simp [regT5, regLen, regOff, regSpan, regStart]
                  exact eT5) hchildCnt_lt
            set e5 := Function.update e4 regCnt childCnt
            have hE5 := hE4.update_ge (v := regCnt) (val := childCnt) (by decide)
            have evArg6 := evalExpr_eSub
              (evV (env := e5) (v := regArg) (val := k)
                (by trans env9 regArg
                    · dsimp only [e5, e4, e3, e2, e1]
                      simp [regArg, regCnt, regLen, regOff, regSpan, regStart]
                    rw [hpres regArg (by decide)]; trans env regArg
                    · simp [regArg, regT1, regT2, regT0]
                    · exact eArg) (by omega))
              (evV (env := e5) (v := regT3) (val := prev)
                (by trans env9 regT3
                    · dsimp only [e5, e4, e3, e2, e1]
                      simp [regT3, regCnt, regLen, regOff, regSpan, regStart]
                    exact eT3) (by omega))
            set e6 := Function.update e5 regArg (k - prev)
            have hE6 := hE5.update_ge (v := regArg) (val := k - prev) (by decide)
            obtain ⟨xChild, hxChild, tRec, evRec⟩ :=
              ih hE6 (by omega) hstart_child_le hk'_ge hk'_le hchild_slice
                (by simp [regArg, regCnt, regLen, regOff, regSpan, regStart])
                (by simp [regArg, regCnt, regLen, regOff, regSpan])
                (by simp [regArg, regCnt, regLen, regOff])
                (by simpa [regArg, regCnt, regLen] using hdiff)
                (by simp [regArg, regCnt, childCnt]) (by simp)
            have hchild_eq : start + j * cspan + xChild.val = start + xTop.val := by
              obtain ⟨xChild', hxChild', hxChild_full⟩ :=
                select1_bitSlice f (start + j * cspan) cspan (k - prev) hk'_ge hk'_le
              have hx_same : xChild' = xChild := Option.some.inj (hxChild'.symm.trans hxChild)
              subst hx_same
              have hsum_k : slicePopcount f 0 (start + j * cspan) + (k - prev) =
                  slicePopcount f 0 start + k := by
                have hsp : slicePopcount f 0 (start + j * cspan) =
                    slicePopcount f 0 start + prev := by
                  simpa [prev] using slicePopcount_split f 0 start (j * cspan)
                omega
              rw [hsum_k] at hxChild_full
              have heq_fin := Option.some.inj (hxChild_full.symm.trans hxTop_full)
              exact congrArg Fin.val heq_fin
            rw [hchild_eq] at evRec
            exact ⟨_, evalExpr_letIn evStart1 (evalExpr_letIn evSpan2 (evalExpr_letIn evOff3
              (evalExpr_letIn evLen4 (evalExpr_letIn evCnt5 (evalExpr_letIn evArg6 evRec)))))⟩)
        exact ⟨_, evalExpr_ite_false evLt1 (evalExpr_ite_false evLt2
          (evalExpr_letIn evCspan (evalExpr_letIn evP (evalExpr_letIn evJ evStep))))⟩

end Papers.arxiv_1811_01248
