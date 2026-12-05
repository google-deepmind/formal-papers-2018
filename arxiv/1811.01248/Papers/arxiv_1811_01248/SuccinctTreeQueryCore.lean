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

public import Papers.arxiv_1811_01248.SuccinctTreeBounds
public import Papers.arxiv_1811_01248.SuccinctBitVectorMphf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height-1 Word-RAM Query Expressions and Core Evaluators (Lemma 3)

This module defines the closed Word-RAM expressions for height-1 `rank1`, `select`, microblock
`bwd_search`, macro-chunk `bwd_search`, and `parent` queries on `encodeTreeLarge`, together with
the `TreeLargeLayout` / `TreeLargeEnv` invariants and exact evaluation theorems for header reads,
`rank1`, microblock `bwd_search`, and macro-chunk `bwd_search`, used to prove Lemma 3
(`lemma:succinct_tree`, `main.tex:180-183`) of Kosolobov and Sivukhin, *Compressed Multiple
Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.treeParentLargeExpr`, `Papers.arxiv_1811_01248.treeParentExpr`:
  fixed `O(1)` Word-RAM expressions answering `parent(v)` in a succinct DFS-numbered tree.
* `Papers.arxiv_1811_01248.TreeLargeLayout`, `Papers.arxiv_1811_01248.TreeLargeEnv`:
  bit-arena slice and register-frame invariants for `encodeTreeLarge`.

## Main results

* `Papers.arxiv_1811_01248.evalTreeRankAt`: exact `O(1)` evaluation of `rank1 (bpOfTree T) j`.
* `Papers.arxiv_1811_01248.evalTreeBwdMicro`: exact `O(1)` evaluation of microblock `bwd_search`.
* `Papers.arxiv_1811_01248.evalTreeBwdBlock`: exact `O(1)` evaluation of macro-chunk `bwd_search`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Disjoint Word-RAM registers (`150..186`) and query expressions -/

/-- Register `150`: small/large tag bit. -/
@[expose] def regTrTag : ℕ := 150
/-- Register `151`: large-tree body base bit-offset. -/
@[expose] def regTrBase : ℕ := 151
/-- Register `152`: header word bit-width `treeWhdr L`. -/
@[expose] def regTrWhdr : ℕ := 152
/-- Register `153`: header array bit-offset `base + denseHb (2 * (m + 1))`. -/
@[expose] def regTrHdr : ℕ := 153
/-- Register `154`: query vertex index `v`. -/
@[expose] def regTrV : ℕ := 154
/-- Register `155`: L1 select super-group index `g₁`. -/
@[expose] def regTrG1 : ℕ := 155
/-- Register `156`: within-L1 vertex offset `rem1`. -/
@[expose] def regTrRem1 : ℕ := 156
/-- Register `157`: L1 sparsity flag `sp1`. -/
@[expose] def regTrSp1 : ℕ := 157
/-- Register `158`: L1 arena pointer `ptr1`. -/
@[expose] def regTrPtr1 : ℕ := 158
/-- Register `159`: L1 group start position `st1`. -/
@[expose] def regTrSt1 : ℕ := 159
/-- Register `160`: L1 payload arena pointer `payPtr1`. -/
@[expose] def regTrPayPtr1 : ℕ := 160
/-- Register `161`: L2 select subgroup index `g₂`. -/
@[expose] def regTrG2 : ℕ := 161
/-- Register `162`: within-L2 vertex offset `rem2`. -/
@[expose] def regTrRem2 : ℕ := 162
/-- Register `163`: L2 directory record bit-offset `recB`. -/
@[expose] def regTrRecB : ℕ := 163
/-- Register `164`: L2 relative start offset `rel2`. -/
@[expose] def regTrRel2 : ℕ := 164
/-- Register `165`: L2 sparsity flag `sp2`. -/
@[expose] def regTrSp2 : ℕ := 165
/-- Register `166`: L2 local payload bit-offset `locOff`. -/
@[expose] def regTrLocOff : ℕ := 166
/-- Register `167`: L2 payload bit-offset `payB`. -/
@[expose] def regTrPayB : ℕ := 167
/-- Register `168`: packed lookup word. -/
@[expose] def regTrWord : ℕ := 168
/-- Register `169`: selected microblock offset `cStar`. -/
@[expose] def regTrCStar : ℕ := 169
/-- Register `170`: microblock index `mb`. -/
@[expose] def regTrMb : ℕ := 170
/-- Register `171`: prefix open-count `cnt`. -/
@[expose] def regTrCnt : ℕ := 171
/-- Register `172`: microblock bit pattern `pat`. -/
@[expose] def regTrPat : ℕ := 172
/-- Register `173`: within-microblock bit offset `off`. -/
@[expose] def regTrOff : ℕ := 173
/-- Register `174`: BP position `j`. -/
@[expose] def regTrJ : ℕ := 174
/-- Register `175`: vertex depth `d_v`. -/
@[expose] def regTrDv : ℕ := 175
/-- Register `176`: macro-chunk index `b`. -/
@[expose] def regTrB : ℕ := 176
/-- Register `177`: within-macro-chunk microblock index `c`. -/
@[expose] def regTrC : ℕ := 177
/-- Register `178`: microblock starting excess `excM`. -/
@[expose] def regTrExcM : ℕ := 178
/-- Register `179`: Step A microblock search result `resA`. -/
@[expose] def regTrResA : ℕ := 179
/-- Register `180`: macro-chunk starting excess `excB`. -/
@[expose] def regTrExcB : ℕ := 180
/-- Register `181`: macro-chunk search result `resB`. -/
@[expose] def regTrResB : ℕ := 181
/-- Register `182`: target microblock index `mbB`. -/
@[expose] def regTrMbB : ℕ := 182
/-- Register `183`: pioneer rank `pr`. -/
@[expose] def regTrPr : ℕ := 183
/-- Register `184`: pioneer target macro-chunk `bStar`. -/
@[expose] def regTrBStar : ℕ := 184
/-- Register `185`: parent open BP position `p`. -/
@[expose] def regTrP : ℕ := 185
/-- Register `186`: small-tree parent word width `wPar`. -/
@[expose] def regTrWpar : ℕ := 186

/-- Read word `idx` from the 39-word `treeLargeHeader`. -/
@[expose] def eTrHdr (idx : ℕ) : RamExpr :=
  eReadArr (.var regTrHdr) (.const idx) (.var regTrWhdr)

/-- Absolute bit-offset `base + hdr[idx]` of chunk `idx - 20`. -/
@[expose] def eTrBase (idx : ℕ) : RamExpr :=
  eAdd (.var regTrBase) (eTrHdr idx)

/-- Fixed Word-RAM expression computing `rank1 (bpOfTree T) j` for `j = eval(eJ) < 2(m + 1)`. -/
@[expose] def treeRankAtExpr (eJ : RamExpr) : RamExpr :=
  RamExpr.letIn regTrJ eJ
    (RamExpr.letIn regTrMb (eDiv (.var regTrJ) (eTrHdr 0))
      (RamExpr.letIn regTrOff (eMod (.var regTrJ) (eTrHdr 0))
        (RamExpr.letIn regTrPat (eReadArr (eTrBase 20) (.var regTrMb) (eTrHdr 0))
          (eAdd
            (eAdd (eReadArr (eTrBase 21) (eDiv (.var regTrMb) (eTrHdr 1)) (eTrHdr 5))
              (eReadArr (eTrBase 22) (.var regTrMb) (eTrHdr 7)))
            (eReadArr (eTrBase 34)
              (eAdd (eMul (.var regTrPat) (eTrHdr 0)) (.var regTrOff)) (eTrHdr 13))))))

/-- Fixed height-1 Word-RAM expression computing `openPos T v` from `regTrV = v < m + 1`. -/
@[expose] def treeSelectVExpr : RamExpr :=
  RamExpr.letIn regTrG1 (eDiv (.var regTrV) (eTrHdr 3))
  (RamExpr.letIn regTrRem1 (eMod (.var regTrV) (eTrHdr 3))
  (RamExpr.letIn regTrSp1 (eReadArr (eTrBase 24) (.var regTrG1) (.const 1))
  (RamExpr.letIn regTrPtr1 (eReadArr (eTrBase 25) (.var regTrG1) (eTrHdr 6))
    (.ite (.eq (.var regTrSp1) (.const 1))
      (eReadArr (eAdd (eTrBase 27) (.var regTrPtr1)) (.var regTrRem1) (eTrHdr 5))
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
                (eTrHdr 14))))))))))))))))))))))

/-- Fixed Word-RAM expression running `bwdLeafTbl` on microblock `eMb`, bound `eOff`, and depth
`regTrDv`. -/
@[expose] def treeBwdMicroExpr (eMb eOff : RamExpr) : RamExpr :=
  RamExpr.letIn regTrMb eMb
  (RamExpr.letIn regTrOff eOff
  (RamExpr.letIn regTrCnt
    (eAdd (eReadArr (eTrBase 21) (eDiv (.var regTrMb) (eTrHdr 1)) (eTrHdr 5))
      (eReadArr (eTrBase 22) (.var regTrMb) (eTrHdr 7)))
  (RamExpr.letIn regTrExcM
    (eSub (eMul (.const 2) (.var regTrCnt)) (eMul (.var regTrMb) (eTrHdr 0)))
  (RamExpr.letIn regTrPat (eReadArr (eTrBase 20) (.var regTrMb) (eTrHdr 0))
    (eReadArr (eTrBase 38)
      (eAdd
        (eMul (eAdd (eMul (.var regTrPat) (eTrHdr 18)) (.var regTrOff)) (eTrHdr 19))
        (eSub (eAdd (.var regTrDv) (eTrHdr 0)) (.var regTrExcM)))
      (eTrHdr 14))))))

/-- Fixed Word-RAM expression running `lastLtTbl` on macro-chunk `eBlk`, limit `eLim`, and depth
`regTrDv`. -/
@[expose] def treeBwdBlockExpr (eBlk eLim : RamExpr) : RamExpr :=
  RamExpr.letIn regTrExcB (eReadArr (eTrBase 30) eBlk (eTrHdr 5))
  (RamExpr.letIn regTrWord (eReadArr (eTrBase 31) eBlk (eTrHdr 9))
    (eReadArr (eTrBase 37)
      (eAdd
        (eMul
          (eAdd (eMul (.var regTrWord) (eTrHdr 16))
            (eSub (eAdd (.var regTrDv) (eTrHdr 2)) (.var regTrExcB)))
          (eTrHdr 17))
        eLim)
      (eTrHdr 14)))

/-- Fixed height-1 Word-RAM `parent(v)` expression for large trees (`regTrV = v`, `0 < v`). -/
@[expose] def treeParentLargeExpr : RamExpr :=
  RamExpr.letIn regTrJ treeSelectVExpr
  (RamExpr.letIn regTrDv (eSub (eMul (.const 2) (.var regTrV)) (.var regTrJ))
    (.ite (.eq (.var regTrDv) (.const 1)) (.const 0)
      (RamExpr.letIn regTrMb (eDiv (.var regTrJ) (eTrHdr 0))
      (RamExpr.letIn regTrOff (eMod (.var regTrJ) (eTrHdr 0))
      (RamExpr.letIn regTrB (eDiv (.var regTrMb) (eTrHdr 1))
      (RamExpr.letIn regTrC (eMod (.var regTrMb) (eTrHdr 1))
      (RamExpr.letIn regTrResA (treeBwdMicroExpr (.var regTrMb) (.var regTrOff))
      (RamExpr.letIn regTrP
        (.ite (.lt (.const 0) (.var regTrResA))
          (eAdd (eMul (.var regTrMb) (eTrHdr 0)) (.var regTrResA))
          (RamExpr.letIn regTrResB (treeBwdBlockExpr (.var regTrB) (.var regTrC))
            (.ite (.lt (.const 0) (.var regTrResB))
              (RamExpr.letIn regTrMbB
                (eAdd (eMul (.var regTrB) (eTrHdr 1)) (eSub (.var regTrResB) (.const 1)))
                (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
                  (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0))))
              (RamExpr.letIn regTrExcB (eReadArr (eTrBase 30) (.var regTrB) (eTrHdr 5))
                (.ite (.lt (.var regTrExcB) (.var regTrDv))
                  (eMul (.var regTrB) (eTrHdr 2))
                  (RamExpr.letIn regTrPr
                    (callDense denseRankExpr (eTrBase 32) (eTrHdr 15) (.var regTrJ))
                  (RamExpr.letIn regTrBStar
                    (eReadArr (eTrBase 33) (eSub (.var regTrPr) (.const 1)) (eTrHdr 5))
                  (RamExpr.letIn regTrResB (treeBwdBlockExpr (.var regTrBStar) (eTrHdr 1))
                    (.ite (.eq (.var regTrResB) (.const 0))
                      (eMul (.var regTrBStar) (eTrHdr 2))
                      (RamExpr.letIn regTrMbB
                        (eAdd (eMul (.var regTrBStar) (eTrHdr 1))
                          (eSub (.var regTrResB) (.const 1)))
                        (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
                          (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0)))))))))))))
        (eSub (treeRankAtExpr (.var regTrP)) (.const 1))))))))))

/-- Unified fixed Word-RAM `parent(v)` expression across small and large trees
(`regDenseBase = base`, `regDenseHb = denseHb (2 * (m + 1))`, `regDenseArg = v`). -/
@[expose] def treeParentExpr : RamExpr :=
  .ite (.eq (.var regDenseArg) (.const 0)) (.const 0)
    (RamExpr.letIn regTrTag (.readBits (.var regDenseBase) (.const 1))
    (RamExpr.letIn regTrBase (eAdd (.var regDenseBase) (.const 1))
      (.ite (.eq (.var regTrTag) (.const 0))
        (RamExpr.letIn regTrWpar (.readBits (.var regTrBase) (.const 27))
          (eReadArr (eAdd (.var regTrBase) (.const 27)) (.var regDenseArg) (.var regTrWpar)))
        (RamExpr.letIn regTrWhdr (.readBits (.var regTrBase) (.var regDenseHb))
        (RamExpr.letIn regTrHdr (eAdd (.var regTrBase) (.var regDenseHb))
        (RamExpr.letIn regTrV (.var regDenseArg) treeParentLargeExpr))))))

/-! ## `TreeLargeLayout`, `TreeLargeEnv`, and basic header/base evaluators -/

/-- Prefix sum of mapped lengths is at most the total mapped sum. -/
theorem tree_list_sum_take_le {α : Type*} (l : List α) (t : ℕ) (f : α → ℕ) :
    ((l.take t).map f).sum ≤ (l.map f).sum := by
  have h : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
  conv_rhs => rw [h]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- Bit-arena layout connecting an outer `enc : List Bool` at `base` to `encodeTreeLarge T L`. -/
structure TreeLargeLayout {m : ℕ} (enc : List Bool) (T : RootedTreeDFS m) (L base : ℕ) : Prop where
  /-- Slice linking `enc` at `base` to `encodeTreeLarge T L`. -/
  hs : HasSlice enc base (encodeTreeLarge T L)
  /-- Exact equality `L = Nat.log 2 (m + 1)`. -/
  hL_eq : L = Nat.log 2 (m + 1)
  /-- Large-tree threshold `2 ^ 26 ≤ L`. -/
  hL : 2 ^ 26 ≤ L

/-- Register invariant for the 3 fixed large-tree header registers `{151, 152, 153}`. -/
structure TreeLargeEnv {m : ℕ} (L base : ℕ) (env : ℕ → ℕ) : Prop where
  /-- Register `regTrBase` holds `base`. -/
  eBase : env regTrBase = base
  /-- Register `regTrWhdr` holds `treeWhdr L`. -/
  eWhdr : env regTrWhdr = treeWhdr L
  /-- Register `regTrHdr` holds `base + denseHb (2 * (m + 1))`. -/
  eHdr : env regTrHdr = base + denseHb (2 * (m + 1))

/-- Updating any register outside `{151, 152, 153}` preserves `TreeLargeEnv`. -/
theorem TreeLargeEnv.update_outside {m L base : ℕ} {env : ℕ → ℕ}
    (h : TreeLargeEnv (m := m) L base env) (r val : ℕ) (hr : r ≤ 150 ∨ 154 ≤ r) :
    TreeLargeEnv (m := m) L base (Function.update env r val) := by
  have hne : ∀ k, (k = 151 ∨ k = 152 ∨ k = 153) → k ≠ r := fun k hk => by omega
  exact
    { eBase := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eBase
      eWhdr := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eWhdr
      eHdr := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eHdr }

/-- Updating `regDenseBase` preserves `TreeLargeEnv`. -/
theorem TreeLargeEnv.update_denseBase {m L base val : ℕ} {env : ℕ → ℕ}
    (h : TreeLargeEnv (m := m) L base env) :
    TreeLargeEnv (m := m) L base (Function.update env regDenseBase val) :=
  h.update_outside regDenseBase val (Or.inl (by decide))

/-- Word-size consequences of `2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w` for `L = Nat.log 2 (m + 1) ≥ 2^26`. -/
theorem treeLarge_word_bounds {m L w : ℕ} (hL_eq : L = Nat.log 2 (m + 1)) (_hL : 2 ^ 26 ≤ L)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) :
    50 ≤ w ∧ 6 * L + 50 ≤ w ∧ treeWhdr L ≤ w ∧ denseHb (2 * (m + 1)) ≤ w ∧
    64 * (2 * (m + 1) + 16) ^ 4 ≤ 2 ^ w ∧
    2 ^ treeWhdr L ≤ 2 ^ w ∧
    2 ^ (2 * L + 20) ≤ 2 ^ w := by
  have h2L : 2 ^ L ≤ m + 1 := by rw [hL_eq]; exact two_pow_log_le (Nat.succ_pos m)
  have hpow50 : 2 ^ 50 ≤ 2 ^ w :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hw
  have hw50 : 50 ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow50
  have h6L : 2 ^ (6 * L + 50) ≤ 2 ^ w := by
    have h1 : 2 ^ L ≤ m + 16 := h2L.trans (by omega)
    have h2 : (2 ^ L) ^ 6 ≤ (m + 16) ^ 6 := Nat.pow_le_pow_left h1 6
    calc 2 ^ (6 * L + 50) = 2 ^ 50 * (2 ^ L) ^ 6 := by
            rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 6 L, Nat.mul_comm]
      _ ≤ 2 ^ 50 * (m + 16) ^ 6 := Nat.mul_le_mul_left _ h2
      _ ≤ 2 ^ w := hw
  have h6Lw : 6 * L + 50 ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h6L
  have hWhdr : treeWhdr L ≤ w := by simp only [treeWhdr_eq]; omega
  have hN_le : 2 * (m + 1) + 16 ≤ 2 * (m + 16) := by omega
  have h64 : 64 * (2 * (m + 1) + 16) ^ 4 ≤ 2 ^ w := by
    have h1 : (2 * (m + 1) + 16) ^ 4 ≤ (2 * (m + 16)) ^ 4 := Nat.pow_le_pow_left hN_le 4
    have h2 : (2 * (m + 16)) ^ 4 = 16 * (m + 16) ^ 4 := by ring
    have h3 : (m + 16) ^ 4 ≤ (m + 16) ^ 6 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have h4 : 64 * 16 ≤ 2 ^ 50 := by decide
    calc 64 * (2 * (m + 1) + 16) ^ 4 ≤ 64 * (16 * (m + 16) ^ 4) := by
            rw [← h2]; exact Nat.mul_le_mul_left 64 h1
      _ = (64 * 16) * (m + 16) ^ 4 := by ring
      _ ≤ 2 ^ 50 * (m + 16) ^ 6 := Nat.mul_le_mul h4 h3
      _ ≤ 2 ^ w := hw
  have hhb : denseHb (2 * (m + 1)) ≤ w := denseHb_le_w h64
  refine ⟨hw50, h6Lw, hWhdr, hhb, h64, Nat.pow_le_pow_right (by decide) hWhdr,
    Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- All large-tree field bit-widths are bounded by `w` under `6 * L + 50 ≤ w`. -/
theorem treeLarge_bitwidth_bounds {L w : ℕ} (hL : 2 ^ 26 ≤ L) (h6Lw : 6 * L + 50 ≤ w) :
    treeB2 L ≤ w ∧ treeWpos L ≤ w ∧ treeWptr L ≤ w ∧ treeWrm L ≤ w ∧
    treeWselWord L ≤ w ∧ treeWminWord L ≤ w ∧ treeWrel1 L ≤ w ∧ treeWoff2 L ≤ w ∧
    treeWpop L ≤ w ∧ treeWleaf L ≤ w := by
  have hB2_le : treeB2 L ≤ L := Nat.div_le_self L 8
  have hlog : Nat.log 2 L ≤ L := Nat.log_le_self 2 L
  have hsel : treeWselWord L ≤ treeB2 L := treeWselWord_le_B2 hL
  have hmin : treeWminWord L ≤ treeB2 L := treeWminWord_le_B2 hL
  refine ⟨by omega, by simp only [treeWpos_eq]; omega, by simp only [treeWptr_eq]; omega,
    by simp only [treeWrm_eq]; omega, by omega, by omega, by simp only [treeWrel1_eq]; omega,
    by simp only [treeWoff2_eq]; omega, by simp only [treeWpop_eq]; omega,
      by simp only [treeWleaf_eq]; omega⟩

/-- Every entry of `treeLargeHeader T L` fits strictly below `2 ^ treeWhdr L`. -/
theorem treeLargeHeader_lt {m L : ℕ} (T : RootedTreeDFS m) (hL_eq : L = Nat.log 2 (m + 1))
    (hL : 2 ^ 26 ≤ L) :
    ∀ x ∈ treeLargeHeader T L, x < 2 ^ treeWhdr L := by
  have hbnds := length_encodeTreeLarge_bounds T (hL_eq ▸ hL)
  rw [← hL_eq] at hbnds
  have hlen_lt : (encodeTreeLarge T L).length < 2 ^ treeWhdr L := hbnds.2.1
  have hB2_le : treeB2 L ≤ L := Nat.div_le_self L 8
  have hr_le : treeR L ≤ L := Nat.sqrt_le_self L
  have hlogL : Nat.log 2 L ≤ L := Nat.log_le_self 2 L
  have hL_pow : L ^ 3 < 2 ^ (treeWhdr L - 4) := by
    have h1 : L < 2 ^ (L / 2) := by
      have h2 : 2 ^ (L / 2) = 4 * 2 ^ (L / 2 - 2) := by
        calc 2 ^ (L / 2) = 2 ^ (2 + (L / 2 - 2)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ 2 * 2 ^ (L / 2 - 2) := Nat.pow_add 2 2 _
          _ = 4 * 2 ^ (L / 2 - 2) := rfl
      have := Nat.lt_two_pow_self (n := L / 2 - 2)
      omega
    have h3 : L ^ 3 < (2 ^ (L / 2)) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
    rw [← Nat.pow_mul] at h3
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by simp only [treeWhdr_eq]; omega))
  have hL3_lt : L ^ 3 < 2 ^ treeWhdr L :=
    lt_of_lt_of_le hL_pow (Nat.pow_le_pow_right (by decide) (by simp only [treeWhdr_eq]; omega))
  have hL2_lt : 2 * L ^ 2 + 2 < 2 ^ treeWhdr L := by
    have : 2 * L ^ 2 + 2 ≤ L ^ 3 := by
      have h2L' : 2 * L + 2 ≤ L * L := by nlinarith only [hL]
      calc 2 * L ^ 2 + 2 ≤ 2 * L ^ 2 + 2 * L := by omega
        _ = (2 * L + 2) * L := by ring
        _ ≤ (L * L) * L := Nat.mul_le_mul_right L h2L'
        _ = L ^ 3 := by ring
    omega
  have h12L_le : 12 * L + 20 ≤ L ^ 2 := by nlinarith only [hL]
  have hB1_le : treeB1 L ≤ L ^ 2 := by
    have := treeB1_le_sq hL; nlinarith only [this, hr_le]
  have hhb_lt : denseHb (2 * (m + 1)) < 2 ^ treeWhdr L := by
    have h1 : denseHb (2 * (m + 1)) ≤ (encodeTreeLarge T L).length := by
      simp only [encodeTreeLarge_eq]; simp [length_encodeNat]
    omega
  have hoff_le : ∀ k, denseHb (2 * (m + 1)) + 39 * treeWhdr L +
      (((treeLargeChunks T L).take k).map List.length).sum ≤ (encodeTreeLarge T L).length := by
    intro k
    simp only [encodeTreeLarge_eq]
    rw [List.length_append, List.length_append, length_encodeNat, length_encodeArray,
      length_treeLargeHeader, List.length_flatten]
    have htk := tree_list_sum_take_le (treeLargeChunks T L) k List.length
    omega
  have hsplit : treeLargeHeader T L =
      [ treeB2 L, treeR L, treeB1 L, treeG1 L, treeG2 L,
        treeWpos L, treeWptr L, treeWrm L, treeWselWord L, treeWminWord L,
        treeWrel1 L, treeWoff2 L, treeWl2Rec L, treeWpop L, treeWleaf L,
        denseHb (2 * (m + 1)),
        treeTgtSpan L, treeLimSpan L, treeOffSpan L, treeRelTSpan L ] ++
      (List.range 19).map (fun k => denseHb (2 * (m + 1)) + 39 * treeWhdr L +
        (((treeLargeChunks T L).take k).map List.length).sum) := rfl
  intro x hx
  rw [hsplit, List.mem_append] at hx
  rcases hx with hx1 | hx2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
    rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact hL3_lt
    · omega
    · simp only [treeWpos_eq]; omega
    · simp only [treeWptr_eq]; omega
    · simp only [treeWrm_eq]; omega
    · have := treeWselWord_le_B2 hL; omega
    · have := treeWminWord_le_B2 hL; omega
    · simp only [treeWrel1_eq]; omega
    · simp only [treeWoff2_eq]; omega
    · simp only [treeWl2Rec_eq, treeWrel1_eq, treeWoff2_eq]; omega
    · simp only [treeWpop_eq]; omega
    · simp only [treeWleaf_eq]; omega
    · exact hhb_lt
    · simp only [treeTgtSpan_eq]; omega
    · simp only [treeLimSpan_eq]; omega
    · simp only [treeOffSpan_eq]; omega
    · simp only [treeRelTSpan_eq]; omega
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx2
    exact lt_of_le_of_lt (hoff_le k) hlen_lt

/-- Exact header offset value at `20 + k` (`k < 19`) without unfolding `treeLargeChunks`. -/
theorem treeLargeHeader_off_eq {m L : ℕ} (T : RootedTreeDFS m) {k : ℕ} (hk : k < 19) :
    (treeLargeHeader T L)[20 + k]'(by rw [length_treeLargeHeader]; omega) =
      denseHb (2 * (m + 1)) + 39 * treeWhdr L +
        (((treeLargeChunks T L).take k).map List.length).sum := by
  have hsplit : treeLargeHeader T L =
      [ treeB2 L, treeR L, treeB1 L, treeG1 L, treeG2 L,
        treeWpos L, treeWptr L, treeWrm L, treeWselWord L, treeWminWord L,
        treeWrel1 L, treeWoff2 L, treeWl2Rec L, treeWpop L, treeWleaf L,
        denseHb (2 * (m + 1)),
        treeTgtSpan L, treeLimSpan L, treeOffSpan L, treeRelTSpan L ] ++
      (List.range 19).map (fun j => denseHb (2 * (m + 1)) + 39 * treeWhdr L +
        (((treeLargeChunks T L).take j).map List.length).sum) := rfl
  have hlen20 : ([ treeB2 L, treeR L, treeB1 L, treeG1 L, treeG2 L,
      treeWpos L, treeWptr L, treeWrm L, treeWselWord L, treeWminWord L,
      treeWrel1 L, treeWoff2 L, treeWl2Rec L, treeWpop L, treeWleaf L,
      denseHb (2 * (m + 1)),
      treeTgtSpan L, treeLimSpan L, treeOffSpan L, treeRelTSpan L ] : List ℕ).length = 20 := rfl
  rw [List.getElem_of_eq hsplit, List.getElem_append_right (by rw [hlen20]; omega)]
  simp only [hlen20, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]

/-- Extract a `HasSlice` for chunk `k < 19` from `TreeLargeLayout`. -/
theorem TreeLargeLayout.chunkSlice {m L base : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    (lay : TreeLargeLayout enc T L base) (k : ℕ) (hk : k < 19) :
    HasSlice enc
      (base + (treeLargeHeader T L)[20 + k]'(by rw [length_treeLargeHeader]; omega))
      ((treeLargeChunks T L)[k]'(by
        rw [show (treeLargeChunks T L).length = 19 from rfl]; exact hk)) := by
  have hs_data : HasSlice enc (base + (denseHb (2 * (m + 1)) + 39 * treeWhdr L))
      (treeLargeChunks T L).flatten := by
    have h1 := hasSlice_right lay.hs
    rwa [List.length_append, length_encodeNat, length_encodeArray, length_treeLargeHeader] at h1
  have hlen19 : (treeLargeChunks T L).length = 19 := rfl
  have hget := hasSlice_flatten_get hs_data (i := k) (by rw [hlen19]; exact hk)
  rw [treeLargeHeader_off_eq T hk, ← Nat.add_assoc]
  exact hget

/-- Evaluating `eTrHdr idx` returns `(treeLargeHeader T L)[idx]`. -/
theorem evalTrHdr {m L w base : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    {env : ℕ → ℕ} (S_work : ℕ) (scratch : ℕ → ℕ) (text : List ℕ)
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (idx : ℕ) (hidx : idx < 39) :
    ∃ t, evalExpr w enc S_work scratch text env (eTrHdr idx) =
      some ((treeLargeHeader T L)[idx]'(by rw [length_treeLargeHeader]; exact hidx), t) := by
  obtain ⟨hw50, _, hWhdr, _, _, _, _⟩ := treeLarge_word_bounds lay.hL_eq lay.hL hw
  have hs_hdr : HasSlice enc (base + denseHb (2 * (m + 1)))
      (encodeArray (treeWhdr L) (treeLargeHeader T L)) := by
    have h1 := hasSlice_right (hasSlice_left lay.hs)
    rwa [length_encodeNat] at h1
  have hhdr_le := hs_hdr.le_length
  rw [length_encodeArray, length_treeLargeHeader] at hhdr_le
  have h1 : (idx + 1) * treeWhdr L ≤ 39 * treeWhdr L := Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hwhdr_lt : treeWhdr L < 2 ^ w :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hWhdr)
  have hidx_lt : idx < 2 ^ w :=
    lt_trans hidx (lt_of_lt_of_le (by decide : 39 < 2 ^ 50)
      (Nat.pow_le_pow_right (by decide) hw50))
  obtain ⟨t, ht⟩ := evalExpr_eReadArr (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
    (text := text)
    (evalDenseVar hEnv.eHdr (by omega))
    (evalDenseConst (S_work := S_work) (scratch := scratch) (text := text) env idx hidx_lt)
    (evalDenseVar hEnv.eWhdr hwhdr_lt)
    hWhdr (by omega) (by omega)
  have hval := hasSlice_readBits_encodeArray hs_hdr (i := idx)
    (by rw [length_treeLargeHeader]; exact hidx)
    (treeLargeHeader_lt T lay.hL_eq lay.hL _ (List.getElem_mem _))
  rw [hval] at ht
  exact ⟨t, ht⟩

/-- Evaluating `eTrHdr idx` with an explicit definitional value `val` to keep goals normalized. -/
theorem evalTrHdrEq {m L w base : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    {env : ℕ → ℕ} (S_work : ℕ) (scratch : ℕ → ℕ) (text : List ℕ)
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (idx : ℕ) (hidx : idx < 39) (val : ℕ)
    (hval : (treeLargeHeader T L)[idx]'(by rw [length_treeLargeHeader]; exact hidx) = val) :
    ∃ t, evalExpr w enc S_work scratch text env (eTrHdr idx) = some (val, t) := by
  obtain ⟨t, ht⟩ := evalTrHdr S_work scratch text lay hEnv hw henc idx hidx
  exact ⟨t, hval ▸ ht⟩

/-- Evaluating `eTrBase idx` for `idx = 20 + k` (`k < 19`) returns `base + hdr[idx]`. -/
theorem evalTrBase {m L w base : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    {env : ℕ → ℕ} (S_work : ℕ) (scratch : ℕ → ℕ) (text : List ℕ)
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (idx : ℕ) (hlo : 20 ≤ idx) (hhi : idx < 39) :
    ∃ t, evalExpr w enc S_work scratch text env (eTrBase idx) =
      some (base + (treeLargeHeader T L)[idx]'(by rw [length_treeLargeHeader]; omega), t) := by
  obtain ⟨t, ht⟩ := evalTrHdr S_work scratch text lay hEnv hw henc idx hhi
  have hcs := lay.chunkSlice (idx - 20) (by omega)
  have hle : base + (treeLargeHeader T L)[idx]'(by rw [length_treeLargeHeader]; omega) ≤
      enc.length := by
    have h1 := le_trans (Nat.le_add_right _ _) hcs.le_length
    simpa only [show 20 + (idx - 20) = idx by omega] using h1
  exact ⟨_, evalExpr_eAdd (evalDenseVar hEnv.eBase (by omega)) ht (by omega)⟩

/-- Helper lemma proving `treeRankMicro[mb] < 2 ^ treeWrm L`. -/
theorem treeRankMicro_get_lt {m L mb : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    (hmb : mb < (treeNMac m L + 1) * treeR L) :
    (treeRankMicro T L)[mb]'(by
      rw [show (treeRankMicro T L).length = (treeNMac m L + 1) * treeR L by simp [treeRankMicro_eq]]
      exact hmb) < 2 ^ treeWrm L := by
  have hr_pos : 0 < treeR L := by have := treeR_ge hL; omega
  simp only [treeRankMicro_eq, List.getElem_map, List.getElem_range]
  have hle_pos : (mb / treeR L) * treeB1 L ≤ mb * treeB2 L := by
    simp only [treeB1_eq]
    calc mb / treeR L * (treeB2 L * treeR L) = mb / treeR L * treeR L * treeB2 L := by ring
      _ ≤ mb * treeB2 L := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hdiff_le : mb * treeB2 L - (mb / treeR L) * treeB1 L ≤ treeB1 L := by
    simp only [treeB1_eq]
    have h1 : mb < (mb / treeR L + 1) * treeR L := by
      have hdm := Nat.div_add_mod mb (treeR L)
      have hmd := Nat.mod_lt mb hr_pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (mb / treeR L)]
      omega
    have h2 := Nat.mul_le_mul_right (treeB2 L) h1.le
    have h3 : (mb / treeR L + 1) * treeR L * treeB2 L =
        mb / treeR L * (treeB2 L * treeR L) + treeB2 L * treeR L := by ring
    omega
  have htk : (treeBpPad T L).take (mb * treeB2 L) =
      (treeBpPad T L).take ((mb / treeR L) * treeB1 L) ++
        ((treeBpPad T L).drop ((mb / treeR L) * treeB1 L)).take
          (mb * treeB2 L - (mb / treeR L) * treeB1 L) := by
    rw [← List.take_add, show (mb / treeR L) * treeB1 L +
      (mb * treeB2 L - (mb / treeR L) * treeB1 L) = mb * treeB2 L by omega]
  have hcd : ((treeBpPad T L).take (mb * treeB2 L)).count true -
      ((treeBpPad T L).take ((mb / treeR L) * treeB1 L)).count true ≤ treeB1 L := by
    rw [htk, List.count_append, Nat.add_sub_cancel_left]
    exact (List.count_le_length.trans (List.length_take_le _ _)).trans hdiff_le
  have hB1_lt : treeB1 L < 2 ^ treeWrm L := by
    have h1 := treeB1_le_sq hL; have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 := lt_two_pow_log_succ L
    have h4 : L ^ 2 < 2 ^ (2 * Nat.log 2 L + 2) := by
      have := Nat.pow_lt_pow_left h3 (by decide : 2 ≠ 0)
      rwa [← Nat.pow_mul, show (Nat.log 2 L + 1) * 2 = 2 * Nat.log 2 L + 2 by ring] at this
    have h5 : 2 ^ (2 * Nat.log 2 L + 2) ≤ 2 ^ treeWrm L :=
      Nat.pow_le_pow_right (by decide) (by simp only [treeWrm_eq]; omega)
    nlinarith only [h1, h2, h4, h5]
  omega

/-- Helper lemma proving `b * W + W ≤ (encodeArray W xs).length` from `b < xs.length`. -/
theorem encodeArray_slot_fit {W b : ℕ} {xs : List ℕ} (hb : b < xs.length) :
    b * W + W ≤ (encodeArray W xs).length := by
  rw [length_encodeArray]
  have h1 := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hb)
  rwa [Nat.succ_mul] at h1

/-- Helper lemma converting `HasSlice enc base xs` and `off + W ≤ xs.length` into
`base + off + W ≤ enc.length`. -/
theorem hasSlice_slot_le {enc xs : List Bool} {base off W : ℕ}
    (hs : HasSlice enc base xs) (hfit : off + W ≤ xs.length) :
    base + off + W ≤ enc.length := by
  have := hs.le_length; omega

/-- Read bits from a slice `HasSlice enc base payload`. -/
theorem hasSlice_readBits {enc payload : List Bool} {base off len : ℕ}
    (h : HasSlice enc base payload) (hle : off + len ≤ payload.length) :
    readBits enc (base + off) len = readBits payload off len :=
  h.readBits_eq hle

/-! ## Component 1: `evalTreeRankAt` (`rank1 (bpOfTree T) j`) -/

/-- Exact `O(1)` Word-RAM evaluation of `treeRankAtExpr eJ` returning `rank1 (bpOfTree T) j`. -/
theorem evalTreeRankAt {m L w S_work base j tj : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {eJ : RamExpr}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hj : j < 2 * (m + 1))
    (evJ : evalExpr w enc S_work scratch text env eJ = some (j, tj)) :
    ∃ t, evalExpr w enc S_work scratch text env (treeRankAtExpr eJ) =
      some (rank1 (bpOfTree T) j, t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨_, h6Lw, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨hB2_w, hWpos_w, _, hWrm_w, _, _, _, _, hWpop_w, _⟩ :=
    treeLarge_bitwidth_bounds hL h6Lw
  have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hr_pos : 0 < treeR L := by have := treeR_ge hL; omega
  have hnm := treeNMac_mul_ge (m := m) hL
  have hmulB : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
    simp only [treeB1_eq]; ring
  set mb := j / treeB2 L
  set off := j % treeB2 L
  set b := mb / treeR L
  have hmb_lt : mb < (treeNMac m L + 1) * treeR L := by
    dsimp only [mb]; rw [Nat.div_lt_iff_lt_mul hB2, hmulB]
    have : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
    omega
  have hb_lt : b < treeNMac m L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmb_lt)
  have hoff_lt : off < treeB2 L := Nat.mod_lt j hB2
  have hj_w : j < 2 ^ w := evalExpr_val_lt evJ
  have hmb_w : mb < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hj_w
  have hoff_w : off < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hj_w
  set e1 := Function.update env regTrJ j
  have hE1 := hEnv.update_outside regTrJ j (Or.inr (by decide))
  obtain ⟨_, evB2_1⟩ := evalTrHdrEq S_work scratch text lay hE1 hw henc 0 (by decide) (treeB2 L) rfl
  have evMb := evalExpr_eDiv (evalDenseVar (env := e1) (v := regTrJ) (val := j)
    (by simp [e1]) hj_w) evB2_1
  set e2 := Function.update e1 regTrMb mb
  have hE2 := hE1.update_outside regTrMb mb (Or.inr (by decide))
  have heJ2 : e2 regTrJ = j := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
  obtain ⟨_, evB2_2⟩ := evalTrHdrEq S_work scratch text lay hE2 hw henc 0 (by decide) (treeB2 L) rfl
  have evOff := evalExpr_eMod (evalDenseVar heJ2 hj_w) evB2_2
  set e3 := Function.update e2 regTrOff off
  have hE3 := hE2.update_outside regTrOff off (Or.inr (by decide))
  have heMb3 : e3 regTrMb = mb := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
  have hsBp : HasSlice enc
      (base + (treeLargeHeader T L)[20]'(by rw [length_treeLargeHeader]; decide))
      (treeBpPad T L) := lay.chunkSlice 0 (by decide)
  have hfitBp : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
    rw [length_treeBpPad hL T]
    have h1 := Nat.mul_le_mul_right (treeB2 L) (Nat.succ_le_of_lt hmb_lt)
    rw [Nat.succ_mul, hmulB] at h1; exact h1
  obtain ⟨_, evBaseBp⟩ := evalTrBase S_work scratch text lay hE3 hw henc 20 (by decide) (by decide)
  obtain ⟨_, evB2_3⟩ := evalTrHdrEq S_work scratch text lay hE3 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evPatRaw⟩ := evalExpr_eReadArr evBaseBp (evalDenseVar heMb3 hmb_w) evB2_3 hB2_w
    (hasSlice_slot_le hsBp hfitBp)
    (by have := hsBp.le_length; omega)
  rw [hasSlice_readBits hsBp hfitBp] at evPatRaw
  set pat := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
  have hpat_lt : pat < 2 ^ treeB2 L := readBits_lt_two_pow _ _ _
  have hpat_w : pat < 2 ^ w := evalExpr_val_lt evPatRaw
  set e4 := Function.update e3 regTrPat pat
  have hE4 := hE3.update_outside regTrPat pat (Or.inr (by decide))
  have heMb4 : e4 regTrMb = mb := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heMb3
  have heOff4 : e4 regTrOff = off := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
  have hsRS : HasSlice enc
      (base + (treeLargeHeader T L)[21]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWpos L) (treeRankSuper T L)) := lay.chunkSlice 1 (by decide)
  have hsRM : HasSlice enc
      (base + (treeLargeHeader T L)[22]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWrm L) (treeRankMicro T L)) := lay.chunkSlice 2 (by decide)
  have hsPop : HasSlice enc
      (base + (treeLargeHeader T L)[34]'(by rw [length_treeLargeHeader]; decide))
      (popPrefixTbl L) := lay.chunkSlice 14 (by decide)
  have hrs_len : (treeRankSuper T L).length = treeNMac m L + 1 := by simp [treeRankSuper_eq]
  have hrm_len : (treeRankMicro T L).length = (treeNMac m L + 1) * treeR L := by
    simp [treeRankMicro_eq]
  obtain ⟨_, evBaseRS⟩ := evalTrBase S_work scratch text lay hE4 hw henc 21 (by decide) (by decide)
  obtain ⟨_, evR4⟩ := evalTrHdrEq S_work scratch text lay hE4 hw henc 1 (by decide) (treeR L) rfl
  obtain ⟨_, evWpos4⟩ := evalTrHdrEq
    S_work scratch text lay hE4 hw henc 5 (by decide) (treeWpos L) rfl
  have evB4 := evalExpr_eDiv (evalDenseVar heMb4 hmb_w) evR4
  have hrs_fit := encodeArray_slot_fit (W := treeWpos L) (b := b) (by rw [hrs_len]; exact hb_lt)
  obtain ⟨_, evRS⟩ := evalExpr_eReadArr evBaseRS evB4 evWpos4 hWpos_w
    (hasSlice_slot_le hsRS hrs_fit)
    (by have := hsRS.le_length; dsimp only [b] at hrs_fit; omega)
  have hrs_val_lt : (treeRankSuper T L)[b]'(by rw [hrs_len]; exact hb_lt) < 2 ^ treeWpos L := by
    simp only [treeRankSuper_eq, List.getElem_map, List.getElem_range]
    have h1 := treeBpPad_take_count_le (L := L) T (b * treeB1 L)
    have h2 : m + 1 < 2 ^ (L + 1) := by rw [hL_eq]; exact lt_two_pow_log_succ (m + 1)
    have h3 : 2 ^ (L + 1) ≤ 2 ^ treeWpos L :=
      Nat.pow_le_pow_right (by decide) (by simp only [treeWpos_eq]; omega)
    omega
  rw [hasSlice_readBits_encodeArray hsRS (i := b) (by rw [hrs_len]; exact hb_lt) hrs_val_lt] at evRS
  obtain ⟨_, evBaseRM⟩ := evalTrBase S_work scratch text lay hE4 hw henc 22 (by decide) (by decide)
  obtain ⟨_, evWrm4⟩ := evalTrHdrEq
    S_work scratch text lay hE4 hw henc 7 (by decide) (treeWrm L) rfl
  have hrm_fit := encodeArray_slot_fit (W := treeWrm L) (b := mb) (by rw [hrm_len]; exact hmb_lt)
  obtain ⟨_, evRM⟩ := evalExpr_eReadArr evBaseRM (evalDenseVar heMb4 hmb_w) evWrm4 hWrm_w
    (hasSlice_slot_le hsRM hrm_fit)
    (by have := hsRM.le_length; omega)
  rw [hasSlice_readBits_encodeArray hsRM (i := mb) (by rw [hrm_len]; exact hmb_lt)
    (treeRankMicro_get_lt hL T hmb_lt)] at evRM
  obtain ⟨_, evBasePop⟩ := evalTrBase S_work scratch text lay hE4 hw henc 34 (by decide) (by decide)
  obtain ⟨_, evB2_4⟩ := evalTrHdrEq S_work scratch text lay hE4 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evWpop4⟩ := evalTrHdrEq
    S_work scratch text lay hE4 hw henc 13 (by decide) (treeWpop L) rfl
  have hidx_pop_lt : pat * treeB2 L + off < 2 ^ treeB2 L * treeB2 L := by
    have h1 := Nat.mul_le_mul_right (treeB2 L) (Nat.succ_le_of_lt hpat_lt)
    rw [Nat.succ_mul] at h1; omega
  have hpop_fit : (pat * treeB2 L + off) * treeWpop L + treeWpop L ≤ (popPrefixTbl L).length := by
    rw [length_popPrefixTbl]
    have h1 := Nat.mul_le_mul_right (treeWpop L) (Nat.succ_le_of_lt hidx_pop_lt)
    rwa [Nat.succ_mul] at h1
  have hidx_pop_w : pat * treeB2 L + off < 2 ^ w := by
    have h1 : 1 ≤ treeWpop L := by simp only [treeWpop_eq]; omega
    have h2 : (pat * treeB2 L + off) * 1 ≤ (pat * treeB2 L + off) * treeWpop L :=
      Nat.mul_le_mul_left _ h1
    have h3 := hsPop.le_length; omega
  have evPopIdx := evalExpr_eAdd
    (evalExpr_eMul (evalDenseVar (env := e4) (v := regTrPat) (val := pat) (by simp [e4]) hpat_w)
      evB2_4 (by omega))
    (evalDenseVar heOff4 hoff_w) hidx_pop_w
  obtain ⟨_, evPop⟩ := evalExpr_eReadArr evBasePop evPopIdx evWpop4 hWpop_w
    (hasSlice_slot_le hsPop hpop_fit)
    (by have := hsPop.le_length; omega)
  rw [popPrefixTbl_get hL hsPop hpat_lt hoff_lt] at evPop
  have hspec := treeLarge_rank1_spec hL T hj
  have hrk_w : rank1 (bpOfTree T) j < 2 ^ w := by
    have h1 := rank1_le_popcount (bpOfTree T) j
    rw [popcount_bpOfTree] at h1
    have h2 : m + 1 < 2 ^ (L + 1) := by rw [hL_eq]; exact lt_two_pow_log_succ (m + 1)
    have h3 : 2 ^ (L + 1) ≤ 2 ^ (2 * L + 20) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hspec' : (treeRankSuper T L)[b]'(by rw [hrs_len]; exact hb_lt) +
      (treeRankMicro T L)[mb]'(by rw [hrm_len]; exact hmb_lt) +
      popPrefixVal pat off = rank1 (bpOfTree T) j := hspec
  have evSum1 := evalExpr_eAdd evRS evRM (by omega)
  have evSum2 := evalExpr_eAdd evSum1 evPop (by omega)
  rw [hspec'] at evSum2
  exact ⟨_, evalExpr_letIn evJ (evalExpr_letIn evMb (evalExpr_letIn evOff
    (evalExpr_letIn evPatRaw evSum2)))⟩

/-! ## Component 2: `evalTreeBwdMicro` (`bwdLeafTbl` lookup on microblock `mb`) -/

/-- Exact `O(1)` Word-RAM evaluation of `treeBwdMicroExpr eMb eOff`. -/
theorem evalTreeBwdMicro {m L w S_work base mb off d_v tMb tOff : ℕ} {enc : List Bool}
    {T : RootedTreeDFS m} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {eMb eOff : RamExpr}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (heDv : env regTrDv = d_v) (hdv_le : d_v ≤ m + 1)
    (hmb : mb < (treeNMac m L + 1) * treeR L) (hoff : off ≤ treeB2 L)
    (hexc_lo : 2 * ((treeBpPad T L).take (mb * treeB2 L)).count true - mb * treeB2 L ≤
      d_v + treeB2 L)
    (hexc_hi : d_v + treeB2 L -
      (2 * ((treeBpPad T L).take (mb * treeB2 L)).count true - mb * treeB2 L) < treeRelTSpan L)
    (evMb : evalExpr w enc S_work scratch text env eMb = some (mb, tMb))
    (evOff : evalExpr w enc S_work scratch text (Function.update env regTrMb mb) eOff =
      some (off, tOff)) :
    let excM := 2 * ((treeBpPad T L).take (mb * treeB2 L)).count true - mb * treeB2 L
    let pat := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
    ∃ t, evalExpr w enc S_work scratch text env (treeBwdMicroExpr eMb eOff) =
      some (bwdLeafVal (treeB2 L) pat off (d_v + treeB2 L - excM), t) := by
  intro excM pat
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨_, h6Lw, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨hB2_w, hWpos_w, _, hWrm_w, _, _, _, _, _, hWleaf_w⟩ :=
    treeLarge_bitwidth_bounds hL h6Lw
  have hm_lt : m + 1 < 2 ^ (L + 1) := by rw [hL_eq]; exact lt_two_pow_log_succ (m + 1)
  have h2m_lt : 2 * (m + 1) < 2 ^ treeWpos L := by
    have h1 : 2 ^ treeWpos L = 4 * 2 ^ (L + 1) := by
      simp only [treeWpos_eq]; rw [show L + 3 = 2 + (L + 1) by omega, Nat.pow_add]
    omega
  have hN_w : 4 * (m + 1) < 2 ^ w := by
    have : 2 ^ (L + 4) ≤ 2 ^ (2 * L + 20) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by rw [show L + 4 = 3 + (L + 1) by omega, Nat.pow_add]
    omega
  have hmb_w : mb < 2 ^ w := evalExpr_val_lt evMb
  have hoff_w : off < 2 ^ w := evalExpr_val_lt evOff
  set e1 := Function.update env regTrMb mb
  have hE1 := hEnv.update_outside regTrMb mb (Or.inr (by decide))
  set e2 := Function.update e1 regTrOff off
  have hE2 := hE1.update_outside regTrOff off (Or.inr (by decide))
  have heMb2 : e2 regTrMb = mb := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
  have heDv2 : e2 regTrDv = d_v := by
    dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heDv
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
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmb)
  obtain ⟨_, evBaseRS⟩ := evalTrBase S_work scratch text lay hE2 hw henc 21 (by decide) (by decide)
  obtain ⟨_, evR2⟩ := evalTrHdrEq S_work scratch text lay hE2 hw henc 1 (by decide) (treeR L) rfl
  obtain ⟨_, evWpos2⟩ := evalTrHdrEq
    S_work scratch text lay hE2 hw henc 5 (by decide) (treeWpos L) rfl
  have hrs_fit := encodeArray_slot_fit (W := treeWpos L) (b := mb / treeR L)
    (by rw [hrs_len]; exact hb_lt)
  obtain ⟨_, evRS⟩ := evalExpr_eReadArr evBaseRS
    (evalExpr_eDiv (evalDenseVar heMb2 hmb_w) evR2) evWpos2 hWpos_w
    (hasSlice_slot_le hsRS hrs_fit)
    (by have := hsRS.le_length; omega)
  have hrs_vlt : (treeRankSuper T L)[mb / treeR L]'(by rw [hrs_len]; exact hb_lt) <
      2 ^ treeWpos L := by
    simp only [treeRankSuper_eq, List.getElem_map, List.getElem_range]
    have := treeBpPad_take_count_le (L := L) T (mb / treeR L * treeB1 L); omega
  rw [hasSlice_readBits_encodeArray hsRS (i := mb / treeR L)
    (by rw [hrs_len]; exact hb_lt) hrs_vlt] at evRS
  obtain ⟨_, evBaseRM⟩ := evalTrBase S_work scratch text lay hE2 hw henc 22 (by decide) (by decide)
  obtain ⟨_, evWrm2⟩ := evalTrHdrEq
    S_work scratch text lay hE2 hw henc 7 (by decide) (treeWrm L) rfl
  have hrm_fit := encodeArray_slot_fit (W := treeWrm L) (b := mb) (by rw [hrm_len]; exact hmb)
  obtain ⟨_, evRM⟩ := evalExpr_eReadArr evBaseRM (evalDenseVar heMb2 hmb_w) evWrm2 hWrm_w
    (hasSlice_slot_le hsRM hrm_fit)
    (by have := hsRM.le_length; omega)
  have hcnt_eq := treeRankSuper_add_rankMicro hL T hmb
  have hcnt_le : ((treeBpPad T L).take (mb * treeB2 L)).count true ≤ m + 1 :=
    treeBpPad_take_count_le T _
  rw [hasSlice_readBits_encodeArray hsRM (i := mb) (by rw [hrm_len]; exact hmb)
    (treeRankMicro_get_lt hL T hmb)] at evRM
  have evCnt := evalExpr_eAdd evRS evRM (by rw [hcnt_eq]; omega)
  rw [hcnt_eq] at evCnt
  set cnt := ((treeBpPad T L).take (mb * treeB2 L)).count true
  set e3 := Function.update e2 regTrCnt cnt
  have hE3 := hE2.update_outside regTrCnt cnt (Or.inr (by decide))
  have heMb3 : e3 regTrMb = mb := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heMb2
  have heOff3 : e3 regTrOff = off := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
  have heDv3 : e3 regTrDv = d_v := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heDv2
  have hsBp : HasSlice enc
      (base + (treeLargeHeader T L)[20]'(by rw [length_treeLargeHeader]; decide))
      (treeBpPad T L) := lay.chunkSlice 0 (by decide)
  have hfitBp : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
    rw [length_treeBpPad hL T]
    have h1 := Nat.mul_le_mul_right (treeB2 L) (Nat.succ_le_of_lt hmb)
    have h2 : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [Nat.succ_mul, h2] at h1; exact h1
  have hmbB2_w : mb * treeB2 L < 2 ^ w := by have := hsBp.le_length; omega
  obtain ⟨_, evB2_3⟩ := evalTrHdrEq S_work scratch text lay hE3 hw henc 0 (by decide) (treeB2 L) rfl
  have evExcM := evalExpr_eSub
    (evalExpr_eMul (evalDenseConst
      (S_work := S_work) (scratch := scratch) (text := text) e3 2 (by omega))
      (evalDenseVar (env := e3) (v := regTrCnt) (val := cnt) (by simp [e3]) (by omega))
      (by omega))
    (evalExpr_eMul (evalDenseVar heMb3 hmb_w) evB2_3 hmbB2_w)
  set e4 := Function.update e3 regTrExcM excM
  have hE4 := hE3.update_outside regTrExcM excM (Or.inr (by decide))
  have heMb4 : e4 regTrMb = mb := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heMb3
  have heOff4 : e4 regTrOff = off := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heOff3
  have heDv4 : e4 regTrDv = d_v := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heDv3
  obtain ⟨_, evBaseBp4⟩ := evalTrBase S_work scratch text lay hE4 hw henc 20 (by decide) (by decide)
  obtain ⟨_, evB2_4⟩ := evalTrHdrEq S_work scratch text lay hE4 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evPat4⟩ := evalExpr_eReadArr evBaseBp4 (evalDenseVar heMb4 hmb_w) evB2_4 hB2_w
    (hasSlice_slot_le hsBp hfitBp)
    (by have := hsBp.le_length; omega)
  rw [hasSlice_readBits hsBp hfitBp] at evPat4
  have hpat_lt : pat < 2 ^ treeB2 L := readBits_lt_two_pow _ _ _
  have hpat_w : pat < 2 ^ w := evalExpr_val_lt evPat4
  set e5 := Function.update e4 regTrPat pat
  have hE5 := hE4.update_outside regTrPat pat (Or.inr (by decide))
  have heOff5 : e5 regTrOff = off := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heOff4
  have heDv5 : e5 regTrDv = d_v := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heDv4
  have heExcM5 : e5 regTrExcM = excM := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; simp [e4]
  have hsBwd : HasSlice enc
      (base + (treeLargeHeader T L)[38]'(by rw [length_treeLargeHeader]; decide))
      (bwdLeafTbl L) := lay.chunkSlice 18 (by decide)
  have hoff_span : off < treeOffSpan L := by simp only [treeOffSpan_eq]; omega
  set relT := d_v + treeB2 L - excM
  have hidx_lt : (pat * treeOffSpan L + off) * treeRelTSpan L + relT <
      2 ^ treeB2 L * (treeOffSpan L * treeRelTSpan L) := by
    have h1 : pat * treeOffSpan L + off < 2 ^ treeB2 L * treeOffSpan L := by
      have ha := Nat.mul_le_mul_right (treeOffSpan L) (Nat.succ_le_of_lt hpat_lt)
      rw [Nat.succ_mul] at ha; omega
    have h2 := Nat.mul_le_mul_right (treeRelTSpan L) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul, Nat.mul_assoc] at h2; omega
  have hbwd_fit : ((pat * treeOffSpan L + off) * treeRelTSpan L + relT) * treeWleaf L +
      treeWleaf L ≤ (bwdLeafTbl L).length := by
    rw [length_bwdLeafTbl]
    have h1 := Nat.mul_le_mul_right (treeWleaf L) (Nat.succ_le_of_lt hidx_lt)
    rwa [Nat.succ_mul] at h1
  have hidx_w : (pat * treeOffSpan L + off) * treeRelTSpan L + relT < 2 ^ w := by
    have h1 : 1 ≤ treeWleaf L := by simp only [treeWleaf_eq]; omega
    have h2 := Nat.mul_le_mul_left ((pat * treeOffSpan L + off) * treeRelTSpan L + relT) h1
    have h3 := hsBwd.le_length; omega
  have hrelSpan_pos : 1 ≤ treeRelTSpan L := by simp only [treeRelTSpan_eq]; omega
  have hpo_w : pat * treeOffSpan L + off < 2 ^ w := by
    have h1 := Nat.mul_le_mul_left (pat * treeOffSpan L + off) hrelSpan_pos; omega
  have hdvB2_w : d_v + treeB2 L < 2 ^ w := by
    have h1 : treeB2 L ≤ L := Nat.div_le_self L 8
    have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    have h3 : 2 ^ L ≤ m + 1 := by rw [hL_eq]; exact two_pow_log_le (Nat.succ_pos m)
    omega
  obtain ⟨_, evBaseBwd5⟩ := evalTrBase
    S_work scratch text lay hE5 hw henc 38 (by decide) (by decide)
  obtain ⟨_, evOffSp5⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 18 (by decide) (treeOffSpan L) rfl
  obtain ⟨_, evRelSp5⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 19 (by decide) (treeRelTSpan L) rfl
  obtain ⟨_, evB2_5⟩ := evalTrHdrEq S_work scratch text lay hE5 hw henc 0 (by decide) (treeB2 L) rfl
  obtain ⟨_, evWleaf5⟩ := evalTrHdrEq
    S_work scratch text lay hE5 hw henc 14 (by decide) (treeWleaf L) rfl
  have evIdx := evalExpr_eAdd
    (evalExpr_eMul
      (evalExpr_eAdd
        (evalExpr_eMul (evalDenseVar (env := e5) (v := regTrPat) (val := pat) (by simp [e5]) hpat_w)
          evOffSp5 (by omega))
        (evalDenseVar heOff5 hoff_w) hpo_w)
      evRelSp5 (by omega))
    (evalExpr_eSub
      (evalExpr_eAdd (evalDenseVar heDv5 (by omega)) evB2_5 hdvB2_w)
      (evalDenseVar heExcM5 (by omega)))
    hidx_w
  obtain ⟨_, evRes⟩ := evalExpr_eReadArr evBaseBwd5 evIdx evWleaf5 hWleaf_w
    (hasSlice_slot_le hsBwd hbwd_fit)
    (by have := hsBwd.le_length; dsimp only [relT] at hbwd_fit; omega)
  rw [bwdLeafTbl_get hL hsBwd hpat_lt hoff_span hexc_hi] at evRes
  exact ⟨_, evalExpr_letIn evMb (evalExpr_letIn evOff (evalExpr_letIn evCnt
    (evalExpr_letIn evExcM (evalExpr_letIn evPat4 evRes))))⟩

/-! ## Component 3: `evalTreeBwdBlock` (`lastLtTbl` lookup on macro-chunk `blk`) -/

/-- Exact `O(1)` Word-RAM evaluation of `treeBwdBlockExpr eBlk eLim`. -/
theorem evalTreeBwdBlock {m L w S_work base blk lim d_v tBlk1 tBlk2 tLim : ℕ}
    {enc : List Bool} {T : RootedTreeDFS m} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    {eBlk eLim : RamExpr}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (heDv : env regTrDv = d_v) (hdv_le : d_v ≤ m + 1)
    (hblk : blk < treeNMac m L) (hlim : lim ≤ treeR L)
    (hexc_lo : (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) ≤ d_v + treeB1 L)
    (hexc_hi : d_v + treeB1 L - (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) <
      treeTgtSpan L)
    (evBlk1 : evalExpr w enc S_work scratch text env eBlk = some (blk, tBlk1))
    (evBlk2 : evalExpr w enc S_work scratch text
      (Function.update env regTrExcB ((treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega)))
      eBlk = some (blk, tBlk2))
    (evLim : evalExpr w enc S_work scratch text
      (Function.update
        (Function.update env regTrExcB ((treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega)))
        regTrWord (readBits (treeMacroMinWords T L) (blk * treeWminWord L) (treeWminWord L)))
      eLim = some (lim, tLim)) :
    let excB := (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega)
    let word := readBits (treeMacroMinWords T L) (blk * treeWminWord L) (treeWminWord L)
    ∃ t, evalExpr w enc S_work scratch text env (treeBwdBlockExpr eBlk eLim) =
      some (lastLtVal (treeWexc L) word (d_v + treeB1 L - excB) lim, t) := by
  intro excB word
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨_, h6Lw, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨_, hWpos_w, _, _, _, hWmin_w, _, _, _, hWleaf_w⟩ :=
    treeLarge_bitwidth_bounds hL h6Lw
  have hm_lt : m + 1 < 2 ^ (L + 1) := by rw [hL_eq]; exact lt_two_pow_log_succ (m + 1)
  have h2m_lt : 2 * (m + 1) < 2 ^ treeWpos L := by
    have h1 : 2 ^ treeWpos L = 4 * 2 ^ (L + 1) := by
      simp only [treeWpos_eq]; rw [show L + 3 = 2 + (L + 1) by omega, Nat.pow_add]
    omega
  have hN_w : 4 * (m + 1) < 2 ^ w := by
    have : 2 ^ (L + 4) ≤ 2 ^ (2 * L + 20) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by rw [show L + 4 = 3 + (L + 1) by omega, Nat.pow_add]
    omega
  have hsExc : HasSlice enc
      (base + (treeLargeHeader T L)[30]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWpos L) (treeMacroExc T L)) := lay.chunkSlice 10 (by decide)
  have hexc_len : (treeMacroExc T L).length = treeNMac m L + 1 := by simp [treeMacroExc_eq]
  have hexc_fit := encodeArray_slot_fit (W := treeWpos L) (b := blk) (by rw [hexc_len]; omega)
  obtain ⟨_, evBaseExc⟩ := evalTrBase
    S_work scratch text lay hEnv hw henc 30 (by decide) (by decide)
  obtain ⟨_, evWpos⟩ := evalTrHdrEq
    S_work scratch text lay hEnv hw henc 5 (by decide) (treeWpos L) rfl
  obtain ⟨_, evExc⟩ := evalExpr_eReadArr evBaseExc evBlk1 evWpos hWpos_w
    (hasSlice_slot_le hsExc hexc_fit)
    (by have := hsExc.le_length; omega)
  have hexc_vlt : excB < 2 ^ treeWpos L := by
    have hget : (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) =
        if blk * treeB1 L ≤ 2 * (m + 1) then
          2 * ((treeBpPad T L).take (blk * treeB1 L)).count true - blk * treeB1 L else 0 := by
      simp only [treeMacroExc_eq, List.getElem_map, List.getElem_range]
    change (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) < 2 ^ treeWpos L
    rw [hget]
    split_ifs
    · have := treeBpPad_take_count_le (L := L) T (blk * treeB1 L); omega
    · exact Nat.two_pow_pos _
  rw [hasSlice_readBits_encodeArray hsExc (i := blk)
    (by rw [hexc_len]; omega) hexc_vlt] at evExc
  set e1 := Function.update env regTrExcB excB
  have hE1 := hEnv.update_outside regTrExcB excB (Or.inr (by decide))
  have hsMW : HasSlice enc
      (base + (treeLargeHeader T L)[31]'(by rw [length_treeLargeHeader]; decide))
      (treeMacroMinWords T L) := lay.chunkSlice 11 (by decide)
  have hmw_fit : blk * treeWminWord L + treeWminWord L ≤ (treeMacroMinWords T L).length := by
    rw [length_treeMacroMinWords]
    have h1 := Nat.mul_le_mul_right (treeWminWord L) (Nat.succ_le_of_lt hblk)
    rwa [Nat.succ_mul] at h1
  obtain ⟨_, evBaseMW⟩ := evalTrBase S_work scratch text lay hE1 hw henc 31 (by decide) (by decide)
  obtain ⟨_, evWmin⟩ := evalTrHdrEq
    S_work scratch text lay hE1 hw henc 9 (by decide) (treeWminWord L) rfl
  obtain ⟨_, evWord⟩ := evalExpr_eReadArr evBaseMW evBlk2 evWmin hWmin_w
    (hasSlice_slot_le hsMW hmw_fit)
    (by have := hsMW.le_length; omega)
  rw [hasSlice_readBits hsMW hmw_fit] at evWord
  have hword_lt : word < 2 ^ treeWminWord L := readBits_lt_two_pow _ _ _
  have hword_w : word < 2 ^ w := evalExpr_val_lt evWord
  set e2 := Function.update e1 regTrWord word
  have hE2 := hE1.update_outside regTrWord word (Or.inr (by decide))
  have heDv2 : e2 regTrDv = d_v := by
    dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact heDv
  have heExcB2 : e2 regTrExcB = excB := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
  have hsLL : HasSlice enc
      (base + (treeLargeHeader T L)[37]'(by rw [length_treeLargeHeader]; decide))
      (lastLtTbl L) := lay.chunkSlice 17 (by decide)
  have hlim_span : lim < treeLimSpan L := by simp only [treeLimSpan_eq]; omega
  let tgt := d_v + treeB1 L - excB
  have hidx_lt : (word * treeTgtSpan L + tgt) * treeLimSpan L + lim <
      2 ^ treeWminWord L * (treeTgtSpan L * treeLimSpan L) := by
    have h1 : word * treeTgtSpan L + tgt < 2 ^ treeWminWord L * treeTgtSpan L := by
      have ha := Nat.mul_le_mul_right (treeTgtSpan L) (Nat.succ_le_of_lt hword_lt)
      rw [Nat.succ_mul] at ha; omega
    have h2 := Nat.mul_le_mul_right (treeLimSpan L) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul, Nat.mul_assoc] at h2; omega
  have hll_fit : ((word * treeTgtSpan L + tgt) * treeLimSpan L + lim) * treeWleaf L +
      treeWleaf L ≤ (lastLtTbl L).length := by
    rw [length_lastLtTbl]
    have h1 := Nat.mul_le_mul_right (treeWleaf L) (Nat.succ_le_of_lt hidx_lt)
    rwa [Nat.succ_mul] at h1
  have hidx_w : (word * treeTgtSpan L + tgt) * treeLimSpan L + lim < 2 ^ w := by
    have h1 : 1 ≤ treeWleaf L := by simp only [treeWleaf_eq]; omega
    have h2 := Nat.mul_le_mul_left ((word * treeTgtSpan L + tgt) * treeLimSpan L + lim) h1
    have h3 := hsLL.le_length; omega
  have hlimSpan_pos : 1 ≤ treeLimSpan L := by simp only [treeLimSpan_eq]; omega
  have hwt_w : word * treeTgtSpan L + tgt < 2 ^ w := by
    have h1 := Nat.mul_le_mul_left (word * treeTgtSpan L + tgt) hlimSpan_pos; omega
  have hdvB1_w : d_v + treeB1 L < 2 ^ w := by
    have h1 : treeB1 L ≤ L ^ 2 := by
      have h1a := treeB1_le_sq hL; have h1b : treeR L ≤ L := Nat.sqrt_le_self L
      nlinarith only [h1a, h1b]
    have h2 : L ^ 2 ≤ m + 1 := by
      have hL_lt : L < 2 ^ (L / 2) := by
        have hpow : 2 ^ (L / 2) = 4 * 2 ^ (L / 2 - 2) := by
          calc 2 ^ (L / 2) = 2 ^ (2 + (L / 2 - 2)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ 2 * 2 ^ (L / 2 - 2) := Nat.pow_add 2 2 _
            _ = 4 * 2 ^ (L / 2 - 2) := rfl
        have := Nat.lt_two_pow_self (n := L / 2 - 2)
        omega
      have hsq : L ^ 2 < 2 ^ L := by
        calc L ^ 2 < (2 ^ (L / 2)) ^ 2 := Nat.pow_lt_pow_left hL_lt (by decide)
          _ = 2 ^ (2 * (L / 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      have h2L : 2 ^ L ≤ m + 1 := by rw [hL_eq]; exact two_pow_log_le (Nat.succ_pos m)
      exact hsq.le.trans h2L
    omega
  obtain ⟨_, evBaseLL2⟩ := evalTrBase S_work scratch text lay hE2 hw henc 37 (by decide) (by decide)
  obtain ⟨_, evTgtSp2⟩ := evalTrHdrEq
    S_work scratch text lay hE2 hw henc 16 (by decide) (treeTgtSpan L) rfl
  obtain ⟨_, evLimSp2⟩ := evalTrHdrEq
    S_work scratch text lay hE2 hw henc 17 (by decide) (treeLimSpan L) rfl
  obtain ⟨_, evB1_2⟩ := evalTrHdrEq S_work scratch text lay hE2 hw henc 2 (by decide) (treeB1 L) rfl
  obtain ⟨_, evWleaf2⟩ := evalTrHdrEq
    S_work scratch text lay hE2 hw henc 14 (by decide) (treeWleaf L) rfl
  have evIdx := evalExpr_eAdd
    (evalExpr_eMul
      (evalExpr_eAdd
        (evalExpr_eMul (evalDenseVar (env := e2) (v := regTrWord) (val := word)
          (by simp [e2]) hword_w) evTgtSp2 (by omega))
        (evalExpr_eSub
          (evalExpr_eAdd (evalDenseVar heDv2 (by omega)) evB1_2 hdvB1_w)
          (evalDenseVar heExcB2 (by omega)))
        hwt_w)
      evLimSp2 (by dsimp only [tgt] at hidx_w; omega))
    evLim hidx_w
  obtain ⟨_, evRes⟩ := evalExpr_eReadArr evBaseLL2 evIdx evWleaf2 hWleaf_w
    (hasSlice_slot_le hsLL hll_fit)
    (by have := hsLL.le_length; dsimp only [tgt] at hll_fit; omega)
  rw [lastLtTbl_get hL hsLL hword_lt hexc_hi hlim_span] at evRes
  exact ⟨_, evalExpr_letIn evExc (evalExpr_letIn evWord evRes)⟩

end Papers.arxiv_1811_01248
