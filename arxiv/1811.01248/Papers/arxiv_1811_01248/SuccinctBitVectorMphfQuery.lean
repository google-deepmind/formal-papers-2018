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

public import Papers.arxiv_1811_01248.SuccinctBitVectorMphf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Table 2-Level FKS Minimal Perfect Hash: `O(1)` Word-RAM Lookup

This module defines the fixed closed Word-RAM expression `mphfLookupExpr` and proves its exact
`O(1)` evaluation (`evalExpr_mphfLookupExpr`) against `MultiMphfData` / `MultiMphfLayout`.

## Main definitions

* `Papers.arxiv_1811_01248.regMphfZ` .. `regMphfDirDW`: calling convention registers (`70..93`).
* `Papers.arxiv_1811_01248.MphfEnv`: register-environment predicate for `mphfLookupExpr`.
* `Papers.arxiv_1811_01248.mphfLookupExpr`: fixed `RamExpr` answering multi-table MPHF
  lookups in universal constant Word-RAM steps.

## Main results

* `Papers.arxiv_1811_01248.evalExpr_mphfLookupExpr`: exact `O(1)` Word-RAM evaluation of
  `mphfLookupExpr` for any key `z < U` in any nonempty table `t`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Calling convention registers (`70..93`) and `mphfLookupExpr` -/

/-- Register `70`: query key `z < U`. -/
@[expose] def regMphfZ : ℕ := 70
/-- Register `71`: table index `t < tables.length`. -/
@[expose] def regMphfT : ℕ := 71
/-- Register `72`: global Bertrand prime `p₂`. -/
@[expose] def regMphfP2 : ℕ := 72
/-- Register `73`: small-seed half-width `mphfSeedW L`. -/
@[expose] def regMphfSeedW : ℕ := 73
/-- Register `74`: heavy-seed width `B_p2`. -/
@[expose] def regMphfBp2 : ℕ := 74
/-- Register `75`: directory entry width `B_dir`. -/
@[expose] def regMphfBdir : ℕ := 75
/-- Register `76`: base offset of `encodeDense _ offBits`. -/
@[expose] def regMphfOffBase : ℕ := 76
/-- Register `77`: `denseHb` of `offBits`. -/
@[expose] def regMphfOffHb : ℕ := 77
/-- Register `78`: base offset of `encodeDense _ occBits`. -/
@[expose] def regMphfOccBase : ℕ := 78
/-- Register `79`: `denseHb` of `occBits`. -/
@[expose] def regMphfOccHb : ℕ := 79
/-- Register `80`: base offset of `encodeDense _ hasPair`. -/
@[expose] def regMphfHpBase : ℕ := 80
/-- Register `81`: `denseHb` of `hasPair`. -/
@[expose] def regMphfHpHb : ℕ := 81
/-- Register `82`: base offset of `encodeDense _ isHeavy`. -/
@[expose] def regMphfIhBase : ℕ := 82
/-- Register `83`: `denseHb` of `isHeavy`. -/
@[expose] def regMphfIhHb : ℕ := 83
/-- Register `84`: base offset of `smallSeeds` array. -/
@[expose] def regMphfSsBase : ℕ := 84
/-- Register `85`: base offset of `heavySeeds` array. -/
@[expose] def regMphfHsBase : ℕ := 85
/-- Register `86`: base offset of `deltaAll`. -/
@[expose] def regMphfDeltaBase : ℕ := 86
/-- Register `87`: base offset of `dirSize`. -/
@[expose] def regMphfDirSize : ℕ := 87
/-- Register `88`: base offset of `dirMult`. -/
@[expose] def regMphfDirMult : ℕ := 88
/-- Register `89`: base offset of `dirOffOneBase`. -/
@[expose] def regMphfDirOffOne : ℕ := 89
/-- Register `90`: base offset of `dirOccRankBase`. -/
@[expose] def regMphfDirOccRk : ℕ := 90
/-- Register `91`: base offset of `dirBucketBase`. -/
@[expose] def regMphfDirBkt : ℕ := 91
/-- Register `92`: base offset of `dirDeltaOff`. -/
@[expose] def regMphfDirDOff : ℕ := 92
/-- Register `93`: base offset of `dirDeltaW`. -/
@[expose] def regMphfDirDW : ℕ := 93

private def regM0 : ℕ := 94
private def regM1 : ℕ := 95
private def regM2 : ℕ := 96
private def regM3 : ℕ := 97
private def regM4 : ℕ := 98
private def regM5 : ℕ := 99
private def regM6 : ℕ := 100
private def regM7 : ℕ := 101
private def regM8 : ℕ := 102
private def regM9 : ℕ := 103
private def regM10 : ℕ := 104
private def regM11 : ℕ := 105

/-- Level-2 slot sub-expression computing `j < sz` from `regM3 = u` and `regM7 = sz ≥ 1`. -/
private def mphfSlotExpr : RamExpr :=
  .ite (.eq (.var regM7) (.const 1)) (.const 0)
    (RamExpr.letIn regM9
      (eAdd (eReadArr (.var regMphfDirBkt) (.var regMphfT) (.var regMphfBdir)) (.var regM3))
      (RamExpr.letIn regM10
        (callDense densePartialRankExpr (.var regMphfHpBase) (.var regMphfHpHb) (.var regM9))
        (.ite (.eq (.var regM10) (.const 0))
          (RamExpr.letIn regM11
            (eReadArr (.var regMphfHsBase)
              (eSub (callDense densePartialRankExpr
                (.var regMphfIhBase) (.var regMphfIhHb) (.var regM9)) (.const 1))
              (.var regMphfBp2))
            (eMod (eMod (eMul (.var regM11) (.var regMphfZ)) (.var regMphfP2)) (.var regM7)))
          (RamExpr.letIn regM11
            (eReadArr (.var regMphfSsBase)
              (eSub (.var regM10) (.const 1))
              (eMul (.const 2) (.var regMphfSeedW)))
            (eMod
              (eMod
                (eMul (eMod (.var regM11) (eShl (.const 1) (.var regMphfSeedW)))
                  (eMod (.var regMphfZ)
                    (eDiv (.var regM11) (eShl (.const 1) (.var regMphfSeedW)))))
                (eDiv (.var regM11) (eShl (.const 1) (.var regMphfSeedW))))
              (.var regM7))))))

/-- Value read sub-expression reading `occBits` and `deltaAll` from `regM6 = globalSlotOff` and
`regM8 = j`. -/
private def mphfReadValExpr : RamExpr :=
  RamExpr.letIn regM9
    (callDense densePartialRankExpr (.var regMphfOccBase) (.var regMphfOccHb)
      (eAdd (.var regM6) (.var regM8)))
    (.ite (.eq (.var regM9) (.const 0)) (.const 0)
      (RamExpr.letIn regM10
        (eSub (eSub (.var regM9) (.const 1))
          (eReadArr (.var regMphfDirOccRk) (.var regMphfT) (.var regMphfBdir)))
        (RamExpr.letIn regM11
          (eReadArr (.var regMphfDirDW) (.var regMphfT) (.var regMphfBdir))
          (.readBits
            (eAdd
              (eAdd (.var regMphfDeltaBase)
                (eReadArr (.var regMphfDirDOff) (.var regMphfT) (.var regMphfBdir)))
              (eMul (.var regM10) (.var regM11)))
            (.var regM11)))))

/-- Fixed Word-RAM expression computing the MPHF value lookup for key `z` (`regMphfZ`) in table
`t` (`regMphfT`) of a `MultiMphfData`. -/
def mphfLookupExpr : RamExpr :=
  RamExpr.letIn regM0 (eReadArr (.var regMphfDirSize) (.var regMphfT) (.var regMphfBdir))
    (RamExpr.letIn regM1 (eReadArr (.var regMphfDirMult) (.var regMphfT) (.var regMphfBdir))
      (RamExpr.letIn regM2 (eReadArr (.var regMphfDirOffOne) (.var regMphfT) (.var regMphfBdir))
        (RamExpr.letIn regM3
          (eMod (eMod (eMul (.var regM1) (.var regMphfZ)) (.var regMphfP2))
            (eMul (.const 4) (.var regM0)))
          (RamExpr.letIn regM4
            (callDense denseSelectExpr (.var regMphfOffBase) (.var regMphfOffHb)
              (eAdd (eAdd (.var regM2) (.var regM3)) (.const 1)))
            (RamExpr.letIn regM5
              (callDense denseSelectExpr (.var regMphfOffBase) (.var regMphfOffHb)
                (eAdd (eAdd (.var regM2) (.var regM3)) (.const 2)))
              (RamExpr.letIn regM6 (eSub (.var regM4) (eAdd (.var regM2) (.var regM3)))
                (RamExpr.letIn regM7 (eSub (eSub (.var regM5) (.var regM4)) (.const 1))
                  (.ite (.eq (.var regM7) (.const 0)) (.const 0)
                    (RamExpr.letIn regM8 mphfSlotExpr mphfReadValExpr)))))))))

/-! ## Environment bundle `MphfEnv` -/

/-- Register-environment predicate holding all 24 input registers `70..93` of `mphfLookupExpr`. -/
structure MphfEnv (enc : List Bool) (M : MultiMphfData) (L p₂ B_p2 B_dir t z : ℕ)
    (lay : MultiMphfLayout enc M L B_p2 B_dir) (env : ℕ → ℕ) : Prop where
  eZ : env regMphfZ = z
  eT : env regMphfT = t
  eP2 : env regMphfP2 = p₂
  eSW : env regMphfSeedW = mphfSeedW L
  eBp2 : env regMphfBp2 = B_p2
  eBdir : env regMphfBdir = B_dir
  eOffB : env regMphfOffBase = lay.offOff
  eOffH : env regMphfOffHb = denseHb (max 1 M.offBits.length)
  eOccB : env regMphfOccBase = lay.offOcc
  eOccH : env regMphfOccHb = denseHb (max 1 M.occBits.length)
  eHpB : env regMphfHpBase = lay.offHp
  eHpH : env regMphfHpHb = denseHb (max 1 M.hasPair.length)
  eIhB : env regMphfIhBase = lay.offIh
  eIhH : env regMphfIhHb = denseHb (max 1 M.isHeavy.length)
  eSsB : env regMphfSsBase = lay.offSs
  eHsB : env regMphfHsBase = lay.offHs
  eDB : env regMphfDeltaBase = lay.offDelta
  eDSz : env regMphfDirSize = lay.offDirSize
  eDM : env regMphfDirMult = lay.offDirMult
  eDO1 : env regMphfDirOffOne = lay.offDirOffOne
  eDOR : env regMphfDirOccRk = lay.offDirOccRk
  eDBk : env regMphfDirBkt = lay.offDirBkt
  eDDO : env regMphfDirDOff = lay.offDirDOff
  eDDW : env regMphfDirDW = lay.offDirDW

theorem MphfEnv.update_outside {enc : List Bool} {M : MultiMphfData} {L p₂ B_p2 B_dir t z : ℕ}
    {lay : MultiMphfLayout enc M L B_p2 B_dir} {env : ℕ → ℕ}
    (h : MphfEnv enc M L p₂ B_p2 B_dir t z lay env) {v val : ℕ} (hv : v < 70 ∨ 94 ≤ v) :
    MphfEnv enc M L p₂ B_p2 B_dir t z lay (Function.update env v val) := by
  have hne : ∀ r, 70 ≤ r → r ≤ 93 → r ≠ v := fun r h1 h2 => by omega
  exact
    { eZ := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eZ
      eT := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eT
      eP2 := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eP2
      eSW := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eSW
      eBp2 := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eBp2
      eBdir := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eBdir
      eOffB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eOffB
      eOffH := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eOffH
      eOccB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eOccB
      eOccH := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eOccH
      eHpB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eHpB
      eHpH := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eHpH
      eIhB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eIhB
      eIhH := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eIhH
      eSsB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eSsB
      eHsB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eHsB
      eDB := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDB
      eDSz := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDSz
      eDM := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDM
      eDO1 := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDO1
      eDOR := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDOR
      eDBk := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDBk
      eDDO := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDDO
      eDDW := by rw [Function.update_of_ne (hne _ (by decide) (by decide))]; exact h.eDDW }

/-! ## Helper lemmas relating per-table indices to concatenated `MultiMphfData` -/

private theorem dense_aux_ready {N w : ℕ} (g : Fin N → Bool)
    (hw : 64 * (N + 16) ^ 4 ≤ 2 ^ w) :
    popcount g ≤ N ∧ N ≤ N * (Nat.log 2 N + 2) ^ 18 ∧
      denseHb N < 2 ^ w ∧ 1 ≤ w ∧ N < 2 ^ w := by
  have hpop : popcount g ≤ N := by
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hN_le : N ≤ N * (Nat.log 2 N + 2) ^ 18 := Nat.le_mul_of_pos_right N (by positivity)
  have hhb : denseHb N ≤ w := denseHb_le_w hw
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
      (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ N + 16) 4)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have hN_w : N < 2 ^ w := by
    have h1 : N + 16 ≤ (N + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  exact ⟨hpop, hN_le, lt_of_le_of_lt hhb Nat.lt_two_pow_self, hw1, hN_w⟩

private theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_take_map_sum_congr {α : Type*} (l : List α) (t : ℕ) (f g : α → ℕ)
    (h : ∀ i (hi : i < l.length), f l[i] = g l[i]) :
    ((l.take t).map f).sum = ((l.take t).map g).sum := by
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hx' : x ∈ l := List.mem_of_mem_take hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
  exact h i hi

private theorem list_sum_take_le {α : Type*} (l : List α) (t : ℕ) (f : α → ℕ) :
    ((l.take t).map f).sum ≤ (l.map f).sum := by
  have h : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
  conv_rhs => rw [h]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private theorem list_sum_take_add_le {α : Type*} (l : List α) {t : ℕ} (ht : t < l.length)
    (f : α → ℕ) :
    ((l.take t).map f).sum + f l[t] ≤ (l.map f).sum := by
  have h1 := List.take_append_getElem ht
  have h2 := List.take_append_drop (t + 1) l
  rw [← h1, List.append_assoc, List.singleton_append] at h2
  conv_rhs => rw [← h2]
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

private theorem evalExpr_mphfSlotExpr {w S_work U p₂ L B_p2 B_dir t z slotOff sz j : ℕ}
    {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    {ts : List SingleMphfData} {specs : List (MphfSpec U)}
    (hlen_eq : ts.length = specs.length)
    (hvalid : ∀ i (hi : i < ts.length), SingleMphfValid U p₂ L (specs[i]'(hlen_eq ▸ hi)) ts[i])
    (ht : t < ts.length) (ht_w : t < 2 ^ w)
    (hUp₂ : U < p₂)
    (hB_p2 : p₂ < 2 ^ B_p2) (hB_p2_w : B_p2 ≤ w)
    (hseedW_w : 2 * mphfSeedW L ≤ w) (hB_dir_w : B_dir ≤ w)
    (hdirBkt_lt : ∀ x ∈ (mkMultiMphfData ts).dirBucketBase, x < 2 ^ B_dir)
    (hz : z < U) (hsz1 : 1 ≤ sz)
    (hu_eq : env regM3 = ((ts[t].mult * z) % p₂) % (4 * ts[t].size))
    (hsz_eq : env regM7 = sz)
    (hslot_le : slotOff + sz ≤ ts[t].occBits.length)
    (hj1 : sz = 1 → j = 0)
    (hj2 : 2 ≤ sz →
      (∃ hu : ((ts[t].mult * z) % p₂) % (4 * ts[t].size) < ts[t].hasPair.length,
        ts[t].hasPair[((ts[t].mult * z) % p₂) % (4 * ts[t].size)]'hu = true ∧
        ∃ hlt : (ts[t].hasPair.take (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true <
            ts[t].smallSeeds.length,
          2 ≤ ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt /
              2 ^ mphfSeedW L ∧
          ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt /
              2 ^ mphfSeedW L < 2 ^ mphfSeedW L ∧
          1 ≤ ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt %
              2 ^ mphfSeedW L ∧
          ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt %
              2 ^ mphfSeedW L <
            ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt /
              2 ^ mphfSeedW L ∧
          j = (((ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt %
              2 ^ mphfSeedW L) *
            (z % (ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt /
              2 ^ mphfSeedW L))) %
            (ts[t].smallSeeds[(ts[t].hasPair.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt /
              2 ^ mphfSeedW L)) % sz) ∨
      (∃ hu1 : ((ts[t].mult * z) % p₂) % (4 * ts[t].size) < ts[t].hasPair.length,
        ∃ hu2 : ((ts[t].mult * z) % p₂) % (4 * ts[t].size) < ts[t].isHeavy.length,
        ts[t].hasPair[((ts[t].mult * z) % p₂) % (4 * ts[t].size)]'hu1 = false ∧
        ts[t].isHeavy[((ts[t].mult * z) % p₂) % (4 * ts[t].size)]'hu2 = true ∧
        ∃ hlt : (ts[t].isHeavy.take (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true <
            ts[t].heavySeeds.length,
          1 ≤ ts[t].heavySeeds[(ts[t].isHeavy.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt ∧
          ts[t].heavySeeds[(ts[t].isHeavy.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt < p₂ ∧
          j = ((ts[t].heavySeeds[(ts[t].isHeavy.take
              (((ts[t].mult * z) % p₂) % (4 * ts[t].size))).count true]'hlt * z) % p₂) % sz))
    (hw_p2 : p₂ * p₂ < 2 ^ w)
    (hw_hp : 64 * (max 1 (mkMultiMphfData ts).hasPair.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_ih : 64 * (max 1 (mkMultiMphfData ts).isHeavy.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_occ : 64 * (max 1 (mkMultiMphfData ts).occBits.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_seed : 2 ^ (2 * mphfSeedW L) < 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : MultiMphfLayout enc (mkMultiMphfData ts) L B_p2 B_dir)
    (hEnv : MphfEnv enc (mkMultiMphfData ts) L p₂ B_p2 B_dir t z lay env) :
    ∃ t_s, evalExpr w enc S_work scratch text env mphfSlotExpr = some (j, t_s) := by
  let M := mkMultiMphfData ts
  let d := ts[t]
  let u := ((d.mult * z) % p₂) % (4 * d.size)
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  have hvt := hvalid t ht
  obtain ⟨hpop_hp, hN_hp, hhb_hp_w, hw1, hhp_max_w⟩ :=
    dense_aux_ready (listToFinBoolNE M.hasPair) hw_hp
  obtain ⟨hpop_ih, hN_ih, hhb_ih_w, _, hih_max_w⟩ :=
    dense_aux_ready (listToFinBoolNE M.isHeavy) hw_ih
  obtain ⟨_, _, _, _, hocc_max_w⟩ := dense_aux_ready (listToFinBoolNE M.occBits) hw_occ
  have henc_w : enc.length < 2 ^ w := by omega
  have hsz_w : sz < 2 ^ w := by
    have hocc_le : d.occBits.length ≤ M.occBits.length := by
      have h1 := list_sum_take_add_le ts ht (fun x => x.occBits.length)
      have h2 : M.occBits.length = (ts.map fun x => x.occBits.length).sum := by
        simp [M, List.length_flatten, List.map_map]; rfl
      dsimp only [d]; omega
    have hmax := le_max_right 1 M.occBits.length
    dsimp only [d] at hocc_le; omega
  have evCond1 := evalExpr_eq hw1 (evV hsz_eq hsz_w)
    (evC env 1 (Nat.one_lt_two_pow (by omega)))
  unfold mphfSlotExpr
  by_cases hsz_one : sz = 1
  · simp only [hsz_one, ↓reduceIte] at evCond1
    rw [hj1 hsz_one]
    exact ⟨_, evalExpr_ite_true evCond1 (by norm_num) (evC env 0 (Nat.two_pow_pos _))⟩
  · have hsz2 : 2 ≤ sz := by omega
    simp only [hsz_one, ↓reduceIte] at evCond1
    have hBdir_lt : B_dir < 2 ^ w := lt_of_le_of_lt hB_dir_w Nat.lt_two_pow_self
    have hBp2_lt : B_p2 < 2 ^ w := lt_of_le_of_lt hB_p2_w Nat.lt_two_pow_self
    have h2sw_lt : 2 * mphfSeedW L < 2 ^ w := lt_of_le_of_lt hseedW_w Nat.lt_two_pow_self
    have hsw_lt : mphfSeedW L < 2 ^ w := by omega
    have hdirBkt_w : lay.offDirBkt < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirBkt.le_length henc_w)
    have hhpB_w : lay.offHp < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hhp.le_length henc_w)
    have hihB_w : lay.offIh < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hih.le_length henc_w)
    have hssB_w : lay.offSs < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hss.le_length henc_w)
    have hhsB_w : lay.offHs < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hhs.le_length henc_w)
    have h2_w : 2 < 2 ^ w := by
      have : 2 ^ 1 < 64 * 16 ^ 4 := by norm_num
      have h16 : 64 * 16 ^ 4 ≤ 2 ^ w := le_trans (Nat.mul_le_mul_left 64
        (Nat.pow_le_pow_left (by omega : 16 ≤ max 1 M.hasPair.length + 16) 4)) hw_hp
      omega
    have hp2_w : p₂ < 2 ^ w := by
      have : p₂ ≤ p₂ * p₂ := Nat.le_mul_self p₂; omega
    have hz_w : z < 2 ^ w := lt_trans (lt_trans hz hUp₂) hp2_w
    -- Read `bktBase = M.dirBucketBase[t]` and compute `gb = bktBase + u`
    let bktBase := ((ts.take t).map fun x => x.hasPair.length).sum
    have hbktBase_eq : M.dirBucketBase[t]'(by simp [M, ht]) = bktBase := by
      simp [M, bktBase]
    have hu_lt_hp : u < d.hasPair.length := by
      rcases hj2 hsz2 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu
    have hgb_lt_hp : bktBase + u < M.hasPair.length := by
      have h1 : M.hasPair.length = (ts.map fun x => x.hasPair.length).sum := by
        simp [M, List.length_flatten, List.map_map]; rfl
      have h2 := list_sum_take_add_le ts ht (fun x => x.hasPair.length)
      dsimp only [bktBase, d] at hu_lt_hp ⊢; omega
    have hgb_w' : bktBase + u < 2 ^ w := by
      have := le_max_right 1 M.hasPair.length; omega
    have hu_w : u < 2 ^ w := by omega
    obtain ⟨_, evBktBase⟩ := evalReadArrSlice (env := env)
      (evV hEnv.eDBk hdirBkt_w) (evV hEnv.eT ht_w) (evV hEnv.eBdir hBdir_lt) lay.hdirBkt
      (by simp [ht])
      (hdirBkt_lt _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
    rw [hbktBase_eq] at evBktBase
    have evGb := evalExpr_eAdd evBktBase (evV hu_eq hu_w) hgb_w'
    set e9 := Function.update env regM9 (bktBase + u)
    have hEnv9 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e9 :=
      hEnv.update_outside (Or.inr (by decide))
    -- Query `partialRankVal` on `M.hasPair` at `gb = bktBase + u`
    have hhp_idx_eq : (((ts.map SingleMphfData.hasPair).take t).map List.length).sum = bktBase := by
      rw [← List.map_take, List.map_map]; rfl
    have hhp_get : M.hasPair[bktBase + u]'hgb_lt_hp = d.hasPair[u]'hu_lt_hp := by
      have hg := flatten_getElem_at (ts.map SingleMphfData.hasPair) (t := t) (pos := u)
        (by simp [ht]) (by simpa only [List.getElem_map] using hu_lt_hp)
        (by rw [hhp_idx_eq]; exact hgb_lt_hp)
      simpa only [M, mkMultiMphfData_hasPair, hhp_idx_eq, List.getElem_map] using hg
    have hhp_take : (M.hasPair.take (bktBase + u)).count true =
        ((ts.take t).map fun x => x.hasPair.count true).sum + (d.hasPair.take u).count true := by
      have htk := flatten_take_at (ts.map SingleMphfData.hasPair) (t := t) (pos := u)
        (by simp [ht]) (by simpa only [List.getElem_map] using hu_lt_hp.le)
      rw [hhp_idx_eq, List.getElem_map, ← List.map_take] at htk
      have htk' : M.hasPair.take (bktBase + u) =
          ((ts.take t).map SingleMphfData.hasPair).flatten ++ d.hasPair.take u := htk
      rw [htk', List.count_append, count_flatten_eq_sum, List.map_map]
      rfl
    set prHp := partialRankVal (listToFinBoolNE M.hasPair)
      ⟨bktBase + u, lt_of_lt_of_le hgb_lt_hp (le_max_right _ _)⟩
    obtain ⟨_, evPrHp⟩ := evalDenseCall (N := max 1 M.hasPair.length) (env := e9)
      (evV hEnv9.eHpB hhpB_w)
      (evV (hEnv9.update_outside (Or.inl (by decide))).eHpH hhb_hp_w)
      ⟨_, evV (env := Function.update (Function.update e9 regDenseBase lay.offHp)
        regDenseHb (denseHb (max 1 M.hasPair.length))) (v := regM9) (val := bktBase + u)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e9])
        hgb_w'⟩
      (fun env' eB eH eA =>
        ((dense_bitvector_exists (listToFinBoolNE M.hasPair) hpop_hp le_rfl hN_hp).2
          hw_hp henc lay.hhp eB eH).2.1 (bktBase + u)
          (lt_of_lt_of_le hgb_lt_hp (le_max_right _ _)) eA)
    set e10 := Function.update e9 regM10 prHp
    have hEnv10 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e10 :=
      hEnv9.update_outside (Or.inr (by decide))
    have hprHp_val : prHp = if d.hasPair[u]'hu_lt_hp = true then
        ((ts.take t).map fun x => x.hasPair.count true).sum + (d.hasPair.take u).count true + 1
      else 0 := by
      dsimp only [prHp]
      rw [partialRankVal_listToFinBoolNE M.hasPair hgb_lt_hp, hhp_get, hhp_take]
    have hprHp_w : prHp < 2 ^ w := by
      have hcnt_le : (M.hasPair.take (bktBase + u)).count true ≤ bktBase + u :=
        (List.count_le_length).trans (by simp)
      dsimp only [prHp]
      rw [partialRankVal_listToFinBoolNE M.hasPair hgb_lt_hp]
      split_ifs <;> omega
    have evCondHp := evalExpr_eq hw1 (evV (env := e10) (v := regM10) (by simp [e10]) hprHp_w)
      (evC e10 0 (Nat.two_pow_pos _))
    have eSz10 : e10 regM7 = sz := by
      dsimp only [e10, e9]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hsz_eq
    rcases hj2 hsz2 with ⟨hu1, hhp_t, hrp_lt, hq2, hqW, hb1, hbq, hj_eq⟩ |
        ⟨hu1, hu2, hhp_f, hih_t, hrh_lt, hb1, hbp2, hj_eq⟩
    · -- Small colliding bucket (`hasPair[u] = true`, `prHp > 0`)
      have hpr_pos : prHp = ((ts.take t).map fun x => x.hasPair.count true).sum +
          (d.hasPair.take u).count true + 1 := by
        rw [hprHp_val, hhp_t]; simp
      have hpr_ne0 : prHp ≠ 0 := by omega
      simp only [hpr_ne0, ↓reduceIte] at evCondHp
      set globRp := ((ts.take t).map fun x => x.hasPair.count true).sum +
        (d.hasPair.take u).count true
      have hss_pre : ((ts.take t).map fun x => x.hasPair.count true).sum =
          (((ts.map SingleMphfData.smallSeeds).take t).map List.length).sum := by
        rw [← List.map_take, List.map_map]
        exact list_take_map_sum_congr ts t _ _
          (fun i hi => (hvalid i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
      have hglobRp_lt : globRp < M.smallSeeds.length := by
        have h1 : M.smallSeeds.length = (ts.map fun x => x.smallSeeds.length).sum := by
          simp [M, List.length_flatten, List.map_map]; rfl
        have h2 := list_sum_take_add_le ts ht (fun x => x.smallSeeds.length)
        have h3 : ((ts.take t).map fun x => x.hasPair.count true).sum =
            ((ts.take t).map fun x => x.smallSeeds.length).sum :=
          list_take_map_sum_congr ts t _ _
            (fun i hi => (hvalid i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
        dsimp only [globRp, d, u] at *; omega
      have hpacked_eq : M.smallSeeds[globRp]'hglobRp_lt =
          d.smallSeeds[(d.hasPair.take u).count true]'hrp_lt := by
        have hg := flatten_getElem_at (ts.map SingleMphfData.smallSeeds) (t := t)
          (pos := (d.hasPair.take u).count true) (by simp [ht])
          (by simpa only [List.getElem_map] using hrp_lt)
          (by rw [← hss_pre]; exact hglobRp_lt)
        simpa only [M, mkMultiMphfData_smallSeeds, ← hss_pre, List.getElem_map] using hg
      have hpacked_lt : M.smallSeeds[globRp]'hglobRp_lt < 2 ^ (2 * mphfSeedW L) := by
        rw [hpacked_eq]; exact hvt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hrp_lt)
      have evRpIdx : evalExpr w enc S_work scratch text e10 (eSub (.var regM10) (.const 1)) =
          some (globRp, 1 + 1 + 1) := by
        have h := evalExpr_eSub (evV (env := e10) (v := regM10) (by simp [e10]) hprHp_w)
          (evC e10 1 (Nat.one_lt_two_pow (by omega)))
        rwa [show prHp - 1 = globRp by omega] at h
      have ev2sw := evalExpr_eMul (evC e10 2 h2_w) (evV hEnv10.eSW hsw_lt) h2sw_lt
      obtain ⟨_, evPack⟩ := evalReadArrSlice (env := e10) (evV hEnv10.eSsB hssB_w) evRpIdx ev2sw
        lay.hss hglobRp_lt hpacked_lt hseedW_w henc
      rw [hpacked_eq] at evPack
      set packed := d.smallSeeds[(d.hasPair.take u).count true]'hrp_lt
      set e11 := Function.update e10 regM11 packed
      have hEnv11 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e11 :=
        hEnv10.update_outside (Or.inr (by decide))
      have hpack_w : packed < 2 ^ w := lt_trans (hpacked_eq ▸ hpacked_lt) hw_seed
      have h2powSW_w : 2 ^ mphfSeedW L < 2 ^ w := by
        have : 2 ^ mphfSeedW L ≤ 2 ^ (2 * mphfSeedW L) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have evShl : evalExpr w enc S_work scratch text e11 (eShl (.const 1) (.var regMphfSeedW)) =
          some (2 ^ mphfSeedW L, 1 + 1 + 1) := by
        have h := evalExpr_eShl (evC e11 1 (Nat.one_lt_two_pow (by omega)))
          (evV hEnv11.eSW hsw_lt) (by simpa only [Nat.one_mul] using h2powSW_w)
        simpa only [Nat.one_mul] using h
      have evB := evalExpr_eMod (evV (env := e11) (v := regM11) (by simp [e11]) hpack_w) evShl
      have evQ := evalExpr_eDiv (evV (env := e11) (v := regM11) (by simp [e11]) hpack_w) evShl
      have evZq := evalExpr_eMod (evV hEnv11.eZ hz_w) evQ
      have hbq_w : (packed % 2 ^ mphfSeedW L) * (z % (packed / 2 ^ mphfSeedW L)) < 2 ^ w := by
        set q := packed / 2 ^ mphfSeedW L
        set b := packed % 2 ^ mphfSeedW L
        have hzq : z % q < q := Nat.mod_lt z (by omega)
        have hmul : b * (z % q) < 2 ^ (2 * mphfSeedW L) := by
          rw [two_mul, Nat.pow_add]
          exact Nat.mul_lt_mul'' (lt_trans hbq hqW) (lt_trans hzq hqW)
        exact lt_trans hmul hw_seed
      have evMul := evalExpr_eMul evB evZq hbq_w
      have evModQ := evalExpr_eMod evMul evQ
      have evJ := evalExpr_eMod evModQ
        (evV (env := e11) (v := regM7)
          (by dsimp only [e11]; rw [Function.update_of_ne (by decide)]; exact eSz10) hsz_w)
      rw [← hj_eq] at evJ
      exact ⟨_, evalExpr_ite_false evCond1
        (evalExpr_letIn evGb (evalExpr_letIn evPrHp
          (evalExpr_ite_false evCondHp (evalExpr_letIn evPack evJ))))⟩
    · -- Heavy bucket (`hasPair[u] = false`, `isHeavy[u] = true`, `prHp = 0`)
      have hpr0 : prHp = 0 := by rw [hprHp_val, hhp_f]; simp
      simp only [hpr0, ↓reduceIte] at evCondHp
      have hih_idx_eq :
          (((ts.map SingleMphfData.isHeavy).take t).map List.length).sum = bktBase := by
        rw [← List.map_take, List.map_map]
        exact list_take_map_sum_congr ts t _ _ (fun i hi => by
          have hv := hvalid i hi
          exact hv.isHeavy_length.trans hv.hasPair_length.symm)
      have hgb_lt_ih : bktBase + u < M.isHeavy.length := by
        have h1 : M.isHeavy.length = (ts.map fun x => x.isHeavy.length).sum := by
          simp [M, List.length_flatten, List.map_map]; rfl
        have h2 := list_sum_take_add_le ts ht (fun x => x.isHeavy.length)
        have h3 : ((ts.take t).map fun x => x.isHeavy.length).sum = bktBase :=
          list_take_map_sum_congr ts t _ _ (fun i hi => by
            have hv := hvalid i hi
            exact hv.isHeavy_length.trans hv.hasPair_length.symm)
        dsimp only [bktBase, d, u] at *; omega
      have hih_get : M.isHeavy[bktBase + u]'hgb_lt_ih = true := by
        have hg := flatten_getElem_at (ts.map SingleMphfData.isHeavy) (t := t) (pos := u)
          (by simp [ht]) (by simpa only [List.getElem_map] using hu2)
          (by rw [hih_idx_eq]; exact hgb_lt_ih)
        simpa only [M, mkMultiMphfData_isHeavy, hih_idx_eq, List.getElem_map, u, d, hih_t] using hg
      have hih_take : (M.isHeavy.take (bktBase + u)).count true =
          ((ts.take t).map fun x => x.isHeavy.count true).sum + (d.isHeavy.take u).count true := by
        have htk := flatten_take_at (ts.map SingleMphfData.isHeavy) (t := t) (pos := u)
          (by simp [ht]) (by simpa only [List.getElem_map] using hu2.le)
        rw [hih_idx_eq, List.getElem_map, ← List.map_take] at htk
        have htk' : M.isHeavy.take (bktBase + u) =
            ((ts.take t).map SingleMphfData.isHeavy).flatten ++ d.isHeavy.take u := htk
        rw [htk', List.count_append, count_flatten_eq_sum, List.map_map]
        rfl
      set globRh := ((ts.take t).map fun x => x.isHeavy.count true).sum +
        (d.isHeavy.take u).count true
      have hprIh_eq : partialRankVal (listToFinBoolNE M.isHeavy)
          ⟨bktBase + u, lt_of_lt_of_le hgb_lt_ih (le_max_right _ _)⟩ = globRh + 1 := by
        rw [partialRankVal_listToFinBoolNE M.isHeavy hgb_lt_ih, hih_get, hih_take]; simp [globRh]
      obtain ⟨_, evPrIh⟩ := evalDenseCall (N := max 1 M.isHeavy.length) (env := e10)
        (evV hEnv10.eIhB hihB_w)
        (evV (hEnv10.update_outside (Or.inl (by decide))).eIhH hhb_ih_w)
        ⟨_, evV (env := Function.update (Function.update e10 regDenseBase lay.offIh)
          regDenseHb (denseHb (max 1 M.isHeavy.length))) (v := regM9) (val := bktBase + u)
          (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              dsimp only [e10]; rw [Function.update_of_ne (by decide)]; simp [e9])
          hgb_w'⟩
        (fun env' eB eH eA =>
          ((dense_bitvector_exists (listToFinBoolNE M.isHeavy) hpop_ih le_rfl hN_ih).2
            hw_ih henc lay.hih eB eH).2.1 (bktBase + u)
            (lt_of_lt_of_le hgb_lt_ih (le_max_right _ _)) eA)
      rw [hprIh_eq] at evPrIh
      have evRhIdx := evalExpr_eSub evPrIh (evC e10 1 (Nat.one_lt_two_pow (by omega)))
      rw [Nat.add_sub_cancel] at evRhIdx
      have hhs_pre : ((ts.take t).map fun x => x.isHeavy.count true).sum =
          (((ts.map SingleMphfData.heavySeeds).take t).map List.length).sum := by
        rw [← List.map_take, List.map_map]
        exact list_take_map_sum_congr ts t _ _
          (fun i hi => (hvalid i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
      have hglobRh_lt : globRh < M.heavySeeds.length := by
        have h1 : M.heavySeeds.length = (ts.map fun x => x.heavySeeds.length).sum := by
          simp [M, List.length_flatten, List.map_map]; rfl
        have h2 := list_sum_take_add_le ts ht (fun x => x.heavySeeds.length)
        have h3 : ((ts.take t).map fun x => x.isHeavy.count true).sum =
            ((ts.take t).map fun x => x.heavySeeds.length).sum :=
          list_take_map_sum_congr ts t _ _
            (fun i hi => (hvalid i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
        dsimp only [globRh, d, u] at *; omega
      have hb_eq : M.heavySeeds[globRh]'hglobRh_lt =
          d.heavySeeds[(d.isHeavy.take u).count true]'hrh_lt := by
        have hg := flatten_getElem_at (ts.map SingleMphfData.heavySeeds) (t := t)
          (pos := (d.isHeavy.take u).count true) (by simp [ht])
          (by simpa only [List.getElem_map] using hrh_lt)
          (by rw [← hhs_pre]; exact hglobRh_lt)
        simpa only [M, mkMultiMphfData_heavySeeds, ← hhs_pre, List.getElem_map] using hg
      have hb_lt_Bp2 : M.heavySeeds[globRh]'hglobRh_lt < 2 ^ B_p2 := by
        rw [hb_eq]; exact lt_trans hbp2 hB_p2
      obtain ⟨_, evB⟩ := evalReadArrSlice (env := e10) (evV hEnv10.eHsB hhsB_w) evRhIdx
        (evV hEnv10.eBp2 hBp2_lt) lay.hhs hglobRh_lt hb_lt_Bp2 hB_p2_w henc
      rw [hb_eq] at evB
      set b := d.heavySeeds[(d.isHeavy.take u).count true]'hrh_lt
      set e11 := Function.update e10 regM11 b
      have hEnv11 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e11 :=
        hEnv10.update_outside (Or.inr (by decide))
      have hb_w : b < 2 ^ w := lt_trans hbp2 hp2_w
      have hbz_w : b * z < 2 ^ w :=
        lt_trans (Nat.mul_lt_mul'' hbp2 (lt_trans hz hUp₂)) hw_p2
      have evMul := evalExpr_eMul (evV (env := e11) (v := regM11) (by simp [e11]) hb_w)
        (evV hEnv11.eZ hz_w) hbz_w
      have evModP := evalExpr_eMod evMul (evV hEnv11.eP2 hp2_w)
      have evJ := evalExpr_eMod evModP
        (evV (env := e11) (v := regM7)
          (by dsimp only [e11]; rw [Function.update_of_ne (by decide)]; exact eSz10) hsz_w)
      rw [← hj_eq] at evJ
      exact ⟨_, evalExpr_ite_false evCond1
        (evalExpr_letIn evGb (evalExpr_letIn evPrHp
          (evalExpr_ite_true evCondHp (by norm_num) (evalExpr_letIn evB evJ))))⟩

private theorem evalExpr_mphfReadValExpr {w S_work U p₂ L B_p2 B_dir t z slotOff j : ℕ}
    {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    {ts : List SingleMphfData} {specs : List (MphfSpec U)}
    (hlen_eq : ts.length = specs.length)
    (hvalid : ∀ i (hi : i < ts.length), SingleMphfValid U p₂ L (specs[i]'(hlen_eq ▸ hi)) ts[i])
    (ht : t < ts.length) (ht_w : t < 2 ^ w)
    (hB_dir_w : B_dir ≤ w) (ht_valW : ts[t].valW ≤ w)
    (hdirOccRk_lt : ∀ x ∈ (mkMultiMphfData ts).dirOccRankBase, x < 2 ^ B_dir)
    (hdirDOff_lt : ∀ x ∈ (mkMultiMphfData ts).dirDeltaOff, x < 2 ^ B_dir)
    (hdirDW_lt : ∀ x ∈ (mkMultiMphfData ts).dirDeltaW, x < 2 ^ B_dir)
    (hocc_lt : slotOff + j < ts[t].occBits.length)
    (hocc_idx_lt : ts[t].occBits[slotOff + j]'hocc_lt = true →
      (ts[t].occBits.take (slotOff + j)).count true < ts[t].size)
    (hval_spec : ∀ v, (z, v) ∈ (specs[t]'(hlen_eq ▸ ht)).pairs →
      ts[t].occBits[slotOff + j]'hocc_lt = true ∧
      readBits ts[t].deltaBits
        (((ts[t].occBits.take (slotOff + j)).count true) * ts[t].valW) ts[t].valW = v)
    (eSlotOff : env regM6 = ((ts.take t).map fun x => x.occBits.length).sum + slotOff)
    (eJ : env regM8 = j)
    (hw_occ : 64 * (max 1 (mkMultiMphfData ts).occBits.length + 16) ^ 4 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : MultiMphfLayout enc (mkMultiMphfData ts) L B_p2 B_dir)
    (hEnv : MphfEnv enc (mkMultiMphfData ts) L p₂ B_p2 B_dir t z lay env) :
    ∃ res t_s,
      evalExpr w enc S_work scratch text env mphfReadValExpr = some (res, t_s) ∧
      (∀ v, (z, v) ∈ (specs[t]'(hlen_eq ▸ ht)).pairs → res = v) := by
  let M := mkMultiMphfData ts
  let d := ts[t]
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  have hvt := hvalid t ht
  obtain ⟨hpop_occ, hN_occ, hhb_occ_w, hw1, hocc_max_w⟩ :=
    dense_aux_ready (listToFinBoolNE M.occBits) hw_occ
  have henc_w : enc.length < 2 ^ w := by omega
  have hBdir_lt : B_dir < 2 ^ w := lt_of_le_of_lt hB_dir_w Nat.lt_two_pow_self
  have hoccB_w : lay.offOcc < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hocc.le_length henc_w)
  let occBase := ((ts.take t).map fun x => x.occBits.length).sum
  let globPos := occBase + (slotOff + j)
  have hocc_idx_eq : (((ts.map SingleMphfData.occBits).take t).map List.length).sum = occBase := by
    rw [← List.map_take, List.map_map]; rfl
  have hglobPos_lt : globPos < M.occBits.length := by
    have h1 : M.occBits.length = (ts.map fun x => x.occBits.length).sum := by
      simp [M, List.length_flatten, List.map_map]; rfl
    have h2 := list_sum_take_add_le ts ht (fun x => x.occBits.length)
    omega
  have hglobPos_w : globPos < 2 ^ w := by
    have := le_max_right 1 M.occBits.length; omega
  have hadd_eq : occBase + slotOff + j = globPos := by omega
  set occRk := partialRankVal (listToFinBoolNE M.occBits)
    ⟨globPos, lt_of_lt_of_le hglobPos_lt (le_max_right _ _)⟩
  obtain ⟨_, evOccRk⟩ := evalDenseCall (N := max 1 M.occBits.length) (env := env)
    (evV hEnv.eOccB hoccB_w)
    (evV (hEnv.update_outside (Or.inl (by decide))).eOccH hhb_occ_w)
    ⟨_, by
      set eTmp := Function.update (Function.update env regDenseBase lay.offOcc)
        regDenseHb (denseHb (max 1 M.occBits.length))
      have h6 : eTmp regM6 = occBase + slotOff := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact eSlotOff
      have h8 : eTmp regM8 = j := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact eJ
      have hadd := evalExpr_eAdd (evV h6 (by omega)) (evV h8 (by omega)) (by omega)
      rwa [hadd_eq] at hadd⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (listToFinBoolNE M.occBits) hpop_occ le_rfl hN_occ).2
        hw_occ henc lay.hocc eB eH).2.1 globPos
        (lt_of_lt_of_le hglobPos_lt (le_max_right _ _)) eA)
  set e9 := Function.update env regM9 occRk
  have hEnv9 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e9 :=
    hEnv.update_outside (Or.inr (by decide))
  have hocc_get : M.occBits[globPos]'hglobPos_lt = d.occBits[slotOff + j]'hocc_lt := by
    have hg := flatten_getElem_at (ts.map SingleMphfData.occBits) (t := t) (pos := slotOff + j)
      (by simp [ht]) (by simpa only [List.getElem_map] using hocc_lt)
      (by rw [hocc_idx_eq]; exact hglobPos_lt)
    simpa only [M, mkMultiMphfData_occBits, globPos, hocc_idx_eq, List.getElem_map] using hg
  have hocc_take : (M.occBits.take globPos).count true =
      ((ts.take t).map fun x => x.occBits.count true).sum +
      (d.occBits.take (slotOff + j)).count true := by
    have htk := flatten_take_at (ts.map SingleMphfData.occBits) (t := t) (pos := slotOff + j)
      (by simp [ht]) (by simpa only [List.getElem_map] using hocc_lt.le)
    rw [hocc_idx_eq, List.getElem_map, ← List.map_take] at htk
    have htk' : M.occBits.take globPos =
        ((ts.take t).map SingleMphfData.occBits).flatten ++ d.occBits.take (slotOff + j) := htk
    rw [htk', List.count_append, count_flatten_eq_sum, List.map_map]; rfl
  have hoccRk_val : occRk = if d.occBits[slotOff + j]'hocc_lt = true then
      ((ts.take t).map fun x => x.occBits.count true).sum +
      (d.occBits.take (slotOff + j)).count true + 1
    else 0 := by
    dsimp only [occRk]
    rw [partialRankVal_listToFinBoolNE M.occBits hglobPos_lt, hocc_get, hocc_take]
  have hoccRk_w : occRk < 2 ^ w := by
    have hcnt_le : (M.occBits.take globPos).count true ≤ globPos :=
      (List.count_le_length).trans (by simp)
    dsimp only [occRk]
    rw [partialRankVal_listToFinBoolNE M.occBits hglobPos_lt]
    split_ifs <;> omega
  have evCond0 := evalExpr_eq hw1 (evV (env := e9) (v := regM9) (by simp [e9]) hoccRk_w)
    (evC e9 0 (Nat.two_pow_pos _))
  unfold mphfReadValExpr
  by_cases hocc_t : d.occBits[slotOff + j]'hocc_lt = true
  · have hoccRk_pos : occRk = ((ts.take t).map fun x => x.occBits.count true).sum +
        (d.occBits.take (slotOff + j)).count true + 1 := by
      rw [hoccRk_val, hocc_t]; simp
    have hoccRk_ne0 : occRk ≠ 0 := by omega
    simp only [hoccRk_ne0, ↓reduceIte] at evCond0
    set idx := (d.occBits.take (slotOff + j)).count true
    have hidx_lt : idx < d.size := hocc_idx_lt hocc_t
    have hdirOR_w : lay.offDirOccRk < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirOccRk.le_length henc_w)
    have hdirDW_w : lay.offDirDW < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirDW.le_length henc_w)
    have hdirDO_w : lay.offDirDOff < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirDOff.le_length henc_w)
    have hdeltaB_w : lay.offDelta < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdelta.le_length henc_w)
    obtain ⟨_, evOccBase⟩ := evalReadArrSlice (env := e9)
      (evV hEnv9.eDOR hdirOR_w) (evV hEnv9.eT ht_w) (evV hEnv9.eBdir hBdir_lt) lay.hdirOccRk
      (by simp [ht])
      (hdirOccRk_lt _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
    have evIdx := evalExpr_eSub
      (evalExpr_eSub (evV (env := e9) (v := regM9) (by simp [e9]) hoccRk_w)
        (evC e9 1 (Nat.one_lt_two_pow (by omega))))
      evOccBase
    have hsub : occRk - 1 - M.dirOccRankBase[t]'(by simp [M, ht]) = idx := by
      simp only [M, mkMultiMphfData_dirOccRankBase, List.getElem_map, List.getElem_range]
      omega
    rw [hsub] at evIdx
    set e10 := Function.update e9 regM10 idx
    have hEnv10 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e10 :=
      hEnv9.update_outside (Or.inr (by decide))
    obtain ⟨_, evDW⟩ := evalReadArrSlice (env := e10)
      (evV hEnv10.eDDW hdirDW_w) (evV hEnv10.eT ht_w) (evV hEnv10.eBdir hBdir_lt) lay.hdirDW
      (by simp [ht])
      (hdirDW_lt _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
    have hdw_eq : M.dirDeltaW[t]'(by simp [M, ht]) = d.valW := by
      simp [M, d]
    rw [hdw_eq] at evDW
    set e11 := Function.update e10 regM11 d.valW
    have hEnv11 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e11 :=
      hEnv10.update_outside (Or.inr (by decide))
    obtain ⟨_, evDOff⟩ := evalReadArrSlice (env := e11)
      (evV hEnv11.eDDO hdirDO_w) (evV hEnv11.eT ht_w) (evV hEnv11.eBdir hBdir_lt) lay.hdirDOff
      (by simp [ht])
      (hdirDOff_lt _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
    let dOff := ((ts.take t).map fun x => x.deltaBits.length).sum
    have hdoff_eq : M.dirDeltaOff[t]'(by simp [M, ht]) = dOff := by
      simp [M, dOff]
    rw [hdoff_eq] at evDOff
    have hd_sl : HasSlice enc (lay.offDelta + dOff) d.deltaBits := by
      have hg := hasSlice_flatten_get lay.hdelta (i := t) (by simp [ht])
      have hpre : (((ts.map SingleMphfData.deltaBits).take t).map List.length).sum = dOff := by
        rw [← List.map_take, List.map_map]; rfl
      simpa only [M, mkMultiMphfData_deltaAll, hpre, List.getElem_map] using hg
    have hd_len : d.deltaBits.length = d.size * d.valW := hvt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbit_end : idx * d.valW + d.valW ≤ d.deltaBits.length := by
      rw [hd_len]
      have h1 : (idx + 1) * d.valW ≤ d.size * d.valW := Nat.mul_le_mul_right _ hidx_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hbase_end : lay.offDelta + dOff + d.deltaBits.length ≤ enc.length := hd_sl.le_length
    have hidx_w : idx < 2 ^ w := by
      have := hocc_max_w; have h1 := hocc_lt; have h2 : idx ≤ slotOff + j :=
        (List.count_le_length).trans (by simp)
      have h3 := list_sum_take_add_le ts ht (fun x => x.occBits.length)
      have h4 : M.occBits.length = (ts.map fun x => x.occBits.length).sum := by
        simp [M, List.length_flatten, List.map_map]; rfl
      have h5 := le_max_right 1 M.occBits.length
      omega
    have hdw_w : d.valW < 2 ^ w := lt_of_le_of_lt ht_valW Nat.lt_two_pow_self
    have evBasePlusOff := evalExpr_eAdd (evV hEnv11.eDB hdeltaB_w) evDOff (by omega)
    have evMul := evalExpr_eMul
      (evV (env := e11) (v := regM10)
        (by dsimp only [e11]; rw [Function.update_of_ne (by decide)]; simp [e10]) hidx_w)
      (evV (env := e11) (v := regM11) (by simp [e11]) hdw_w) (by omega)
    have evAddr := evalExpr_eAdd evBasePlusOff evMul (by omega)
    have evRead := evalExpr_readBits evAddr
      (evV (env := e11) (v := regM11) (by simp [e11]) hdw_w) ht_valW (by omega)
    have hread_eq : readBits enc (lay.offDelta + dOff + idx * d.valW) d.valW =
        readBits d.deltaBits (idx * d.valW) d.valW := hd_sl.readBits_eq hbit_end
    rw [hread_eq] at evRead
    refine ⟨readBits d.deltaBits (idx * d.valW) d.valW, _,
      evalExpr_letIn evOccRk (evalExpr_ite_false evCond0
        (evalExpr_letIn evIdx (evalExpr_letIn evDW evRead))), ?_⟩
    intro v hzv
    exact (hval_spec v hzv).2
  · have hoccRk0 : occRk = 0 := by rw [hoccRk_val]; simp [hocc_t]
    simp only [hoccRk0, ↓reduceIte] at evCond0
    refine ⟨0, _, evalExpr_letIn evOccRk (evalExpr_ite_true evCond0 (by norm_num)
      (evC e9 0 (Nat.two_pow_pos _))), ?_⟩
    intro v hzv
    exact absurd (hval_spec v hzv).1 hocc_t

/-- Exact `O(1)` Word-RAM evaluation of `mphfLookupExpr` for any key `z < U` in any nonempty
table `t < specs.length`, returning `v` whenever `(z, v)` is stored in table `t`. -/
theorem evalExpr_mphfLookupExpr {w S_work U p₂ L B_p2 B_dir t z : ℕ}
    {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    {ts : List SingleMphfData} {specs : List (MphfSpec U)}
    (hlen_eq : ts.length = specs.length)
    (hvalid : ∀ i (hi : i < ts.length), SingleMphfValid U p₂ L (specs[i]'(hlen_eq ▸ hi)) ts[i])
    (ht : t < ts.length) (ht_w : t < 2 ^ w)
    (ht_size : 1 ≤ ts[t].size) (ht_valW : ts[t].valW ≤ w)
    (hUp₂ : U < p₂)
    (hB_p2 : p₂ < 2 ^ B_p2) (hB_p2_w : B_p2 ≤ w)
    (hseedW_w : 2 * mphfSeedW L ≤ w) (hB_dir_w : B_dir ≤ w)
    (hdir_lt :
      let M := mkMultiMphfData ts
      (∀ x ∈ M.dirSize, x < 2 ^ B_dir) ∧
      (∀ x ∈ M.dirMult, x < 2 ^ B_dir) ∧
      (∀ x ∈ M.dirOffOneBase, x < 2 ^ B_dir) ∧
      (∀ x ∈ M.dirOccRankBase, x < 2 ^ B_dir) ∧
      (∀ x ∈ M.dirBucketBase, x < 2 ^ B_dir) ∧
      (∀ x ∈ M.dirDeltaOff, x < 2 ^ B_dir) ∧
      (∀ x ∈ M.dirDeltaW, x < 2 ^ B_dir))
    (hz : z < U)
    (hw_p2 : p₂ * p₂ < 2 ^ w)
    (hw_off : 64 * (max 1 (mkMultiMphfData ts).offBits.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_occ : 64 * (max 1 (mkMultiMphfData ts).occBits.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_hp : 64 * (max 1 (mkMultiMphfData ts).hasPair.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_ih : 64 * (max 1 (mkMultiMphfData ts).isHeavy.length + 16) ^ 4 ≤ 2 ^ w)
    (hw_seed : 2 ^ (2 * mphfSeedW L) < 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : MultiMphfLayout enc (mkMultiMphfData ts) L B_p2 B_dir)
    (hEnv : MphfEnv enc (mkMultiMphfData ts) L p₂ B_p2 B_dir t z lay env) :
    ∃ res t_steps,
      evalExpr w enc S_work scratch text env mphfLookupExpr = some (res, t_steps) ∧
      (∀ v, (z, v) ∈ (specs[t]'(hlen_eq ▸ ht)).pairs → res = v) := by
  let M := mkMultiMphfData ts
  let d := ts[t]
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  have hvt := hvalid t ht
  obtain ⟨hpop_off, hN_off, hhb_off_w, hw1, hoff_max_w⟩ :=
    dense_aux_ready (listToFinBoolNE M.offBits) hw_off
  obtain ⟨_, _, _, _, hocc_max_w⟩ := dense_aux_ready (listToFinBoolNE M.occBits) hw_occ
  have henc_w : enc.length < 2 ^ w := by omega
  have hBdir_lt : B_dir < 2 ^ w := lt_of_le_of_lt hB_dir_w Nat.lt_two_pow_self
  have hp2_w : p₂ < 2 ^ w := by have : p₂ ≤ p₂ * p₂ := Nat.le_mul_self p₂; omega
  have hz_w : z < 2 ^ w := lt_trans (lt_trans hz hUp₂) hp2_w
  have h4_w : 4 < 2 ^ w := by
    have : 64 * 16 ^ 4 ≤ 2 ^ w := le_trans (Nat.mul_le_mul_left 64
      (Nat.pow_le_pow_left (by omega : 16 ≤ max 1 M.offBits.length + 16) 4)) hw_off
    omega
  have hdirSz_w : lay.offDirSize < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirSize.le_length henc_w)
  have hdirM_w : lay.offDirMult < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirMult.le_length henc_w)
  have hdirO1_w : lay.offDirOffOne < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdirOffOne.le_length henc_w)
  have hoffB_w : lay.offOff < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hoff.le_length henc_w)
  -- Step 1: load `s_t`, `a₁`, `offOneBase`, compute `u`
  have hd_size : 1 ≤ d.size := ht_size
  obtain ⟨_, evM0⟩ := evalReadArrSlice (env := env) (evV hEnv.eDSz hdirSz_w)
    (evV hEnv.eT ht_w) (evV hEnv.eBdir hBdir_lt) lay.hdirSize
    (by simp [ht])
    (hdir_lt.1 _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
  have hm0_eq : M.dirSize[t]'(by simp [M, ht]) = d.size := by
    simp [M, d]
  rw [hm0_eq] at evM0
  set e0 := Function.update env regM0 d.size
  have hEnv0 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e0 := hEnv.update_outside (Or.inr (by decide))
  obtain ⟨_, evM1⟩ := evalReadArrSlice (env := e0) (evV hEnv0.eDM hdirM_w)
    (evV hEnv0.eT ht_w) (evV hEnv0.eBdir hBdir_lt) lay.hdirMult
    (by simp [ht])
    (hdir_lt.2.1 _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
  have hm1_eq : M.dirMult[t]'(by simp [M, ht]) = d.mult := by
    simp [M, d]
  rw [hm1_eq] at evM1
  set e1 := Function.update e0 regM1 d.mult
  have hEnv1 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e1 := hEnv0.update_outside (Or.inr (by decide))
  obtain ⟨_, evM2⟩ := evalReadArrSlice (env := e1) (evV hEnv1.eDO1 hdirO1_w)
    (evV hEnv1.eT ht_w) (evV hEnv1.eBdir hBdir_lt) lay.hdirOffOne
    (by simp [ht])
    (hdir_lt.2.2.1 _ (List.getElem_mem (by simp [ht]))) hB_dir_w henc
  let offOneBase := ((ts.take t).map fun x => x.offBits.count true).sum
  have hm2_eq : M.dirOffOneBase[t]'(by simp [M, ht]) = offOneBase := by
    simp [M, offOneBase]
  rw [hm2_eq] at evM2
  set e2 := Function.update e1 regM2 offOneBase
  have hEnv2 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e2 := hEnv1.update_outside (Or.inr (by decide))
  have hmult_lt : d.mult < p₂ := hvt.2.2.2.1
  have hMoff_len : M.offBits.length = (ts.map fun x => x.offBits.length).sum := by
    simp [M, List.length_flatten, List.map_map]; rfl
  have h4s_lt : 4 * d.size < 2 ^ w := by
    have h1 : d.offBits.count true ≤ d.offBits.length := List.count_le_length
    have h2 : d.offBits.count true = 4 * d.size + 1 := by
      have hcnt : d.offBits.count true = if d.size = 0 then 0 else 4 * d.size + 1 :=
        hvt.2.2.2.2.2.2.1
      simp only [show d.size ≠ 0 by omega, ↓reduceIte] at hcnt; exact hcnt
    have h4 := list_sum_take_add_le ts ht (fun x => x.offBits.length)
    have h5 := le_max_right 1 M.offBits.length
    dsimp only [d] at h1 h2 ⊢
    omega
  have hmz_w : d.mult * z < 2 ^ w :=
    lt_trans (Nat.mul_lt_mul'' hmult_lt (lt_trans hz hUp₂)) hw_p2
  set u := ((d.mult * z) % p₂) % (4 * d.size)
  have hu_lt : u < 4 * d.size := Nat.mod_lt _ (by omega)
  have evM3 := evalExpr_eMod
    (evalExpr_eMod
      (evalExpr_eMul
        (evV (env := e2) (v := regM1)
          (by dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1])
          (lt_trans hmult_lt hp2_w))
        (evV hEnv2.eZ hz_w) hmz_w)
      (evV hEnv2.eP2 hp2_w))
    (evalExpr_eMul (evC e2 4 h4_w)
      (evV (env := e2) (v := regM0) (by dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; simp [e0]) (by omega))
      h4s_lt)
  set e3 := Function.update e2 regM3 u
  have hEnv3 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e3 := hEnv2.update_outside (Or.inr (by decide))
  -- Step 2: unpack `SingleMphfValid` lookup witness for `z`
  obtain ⟨slotOff, sz, hslot_le, ⟨h1_lt, h1_t, h1_cnt⟩, ⟨h2_lt, h2_t, h2_cnt⟩, hsz_pos_spec,
    hmem_sz⟩ := hvt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hd_size z hz
  -- Connect local `offBits` indices to global `M.offBits` indices
  let offStart := ((ts.take t).map fun x => x.offBits.length).sum
  let occBase := ((ts.take t).map fun x => x.occBits.length).sum
  have hoffStart_eq : offStart = offOneBase + occBase := by
    have hcongr := list_take_map_sum_congr ts t (fun x => x.offBits.length)
      (fun x => x.offBits.count true + x.occBits.length)
      (fun i hi => (hvalid i hi).2.2.2.2.1)
    dsimp only [offStart, offOneBase, occBase]
    rw [hcongr, sum_map_add]
  have hoff_idx_eq : (((ts.map SingleMphfData.offBits).take t).map List.length).sum = offStart := by
    rw [← List.map_take, List.map_map]; rfl
  let p0 := offStart + (u + slotOff)
  let p1 := offStart + (u + slotOff + 1 + sz)
  have hp0_lt : p0 < M.offBits.length := by
    have h2 := list_sum_take_add_le ts ht (fun x => x.offBits.length)
    dsimp only [p0, offStart, u, d] at *; omega
  have hp1_lt : p1 < M.offBits.length := by
    have h2 := list_sum_take_add_le ts ht (fun x => x.offBits.length)
    dsimp only [p1, offStart, u, d] at *; omega
  have hp0_bit : M.offBits[p0]'hp0_lt = true := by
    have hg := flatten_getElem_at (ts.map SingleMphfData.offBits) (t := t) (pos := u + slotOff)
      (by simp [ht]) (by simpa only [List.getElem_map, u, d] using h1_lt)
      (by rw [hoff_idx_eq]; exact hp0_lt)
    simpa only [M, mkMultiMphfData_offBits, p0, hoff_idx_eq, List.getElem_map, u, d, h1_t] using hg
  have hp1_bit : M.offBits[p1]'hp1_lt = true := by
    have hg := flatten_getElem_at (ts.map SingleMphfData.offBits) (t := t)
      (pos := u + slotOff + 1 + sz) (by simp [ht])
      (by simpa only [List.getElem_map, u, d] using h2_lt)
      (by rw [hoff_idx_eq]; exact hp1_lt)
    simpa only [M, mkMultiMphfData_offBits, p1, hoff_idx_eq, List.getElem_map, u, d, h2_t] using hg
  have hp0_cnt : (M.offBits.take p0).count true = offOneBase + u := by
    have htk := flatten_take_at (ts.map SingleMphfData.offBits) (t := t) (pos := u + slotOff)
      (by simp [ht]) (by simpa only [List.getElem_map, u, d] using h1_lt.le)
    rw [hoff_idx_eq, List.getElem_map, ← List.map_take] at htk
    have htk' : M.offBits.take p0 =
        ((ts.take t).map SingleMphfData.offBits).flatten ++ d.offBits.take (u + slotOff) := htk
    rw [htk', List.count_append, count_flatten_eq_sum, List.map_map]
    exact congrArg (offOneBase + ·) h1_cnt
  have hp1_cnt : (M.offBits.take p1).count true = offOneBase + u + 1 := by
    have htk := flatten_take_at (ts.map SingleMphfData.offBits) (t := t)
      (pos := u + slotOff + 1 + sz) (by simp [ht])
      (by simpa only [List.getElem_map, u, d] using h2_lt.le)
    rw [hoff_idx_eq, List.getElem_map, ← List.map_take] at htk
    have htk' : M.offBits.take p1 =
        ((ts.take t).map SingleMphfData.offBits).flatten ++
        d.offBits.take (u + slotOff + 1 + sz) := htk
    rw [htk', List.count_append, count_flatten_eq_sum, List.map_map]
    change offOneBase + (d.offBits.take (u + slotOff + 1 + sz)).count true = offOneBase + u + 1
    dsimp only [u, d]; rw [h2_cnt]; omega
  have hsel0 : selPos (listToFinBoolNE M.offBits) (offOneBase + u + 1) = p0 :=
    selPos_listToFinBoolNE M.offBits hp0_lt hp0_bit (by omega)
  have hsel1 : selPos (listToFinBoolNE M.offBits) (offOneBase + u + 2) = p1 :=
    selPos_listToFinBoolNE M.offBits hp1_lt hp1_bit (by omega)
  have hpop_off_ge : offOneBase + u + 2 ≤ popcount (listToFinBoolNE M.offBits) := by
    rw [popcount_listToFinBoolNE]
    have h1 : M.offBits = M.offBits.take p1 ++ M.offBits[p1]'hp1_lt :: M.offBits.drop (p1 + 1) := by
      have ha := List.take_append_getElem hp1_lt
      have hb := List.take_append_drop (p1 + 1) M.offBits
      rw [← ha, List.append_assoc, List.singleton_append] at hb; exact hb.symm
    conv_rhs => rw [h1]
    rw [List.count_append, List.count_cons, hp1_bit, hp1_cnt]; simp; omega
  have hmax_off := le_max_right 1 M.offBits.length
  have hoffOne_u_w : offOneBase + u + 2 < 2 ^ w := by
    have : popcount (listToFinBoolNE M.offBits) ≤ max 1 M.offBits.length := hpop_off
    omega
  have hp1_w : p1 < 2 ^ w := by omega
  obtain ⟨_, evM4⟩ := evalDenseCall (N := max 1 M.offBits.length) (env := e3)
    (evV hEnv3.eOffB hoffB_w)
    (evV (hEnv3.update_outside (Or.inl (by decide))).eOffH hhb_off_w)
    ⟨_, by
      set eTmp := Function.update (Function.update e3 regDenseBase lay.offOff)
        regDenseHb (denseHb (max 1 M.offBits.length))
      have h2v : eTmp regM2 = offOneBase := by
        dsimp only [eTmp, e3]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e2]
      have h3v : eTmp regM3 = u := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e3]
      exact evalExpr_eAdd (evalExpr_eAdd (evV h2v (by omega)) (evV h3v (by omega)) (by omega))
        (evC eTmp 1 (Nat.one_lt_two_pow (by omega))) (by omega)⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (listToFinBoolNE M.offBits) hpop_off le_rfl hN_off).2
        hw_off henc lay.hoff eB eH).2.2 (offOneBase + u + 1) (by omega) (by omega) eA)
  rw [hsel0] at evM4
  set e4 := Function.update e3 regM4 p0
  have hEnv4 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e4 := hEnv3.update_outside (Or.inr (by decide))
  obtain ⟨_, evM5⟩ := evalDenseCall (N := max 1 M.offBits.length) (env := e4)
    (evV hEnv4.eOffB hoffB_w)
    (evV (hEnv4.update_outside (Or.inl (by decide))).eOffH hhb_off_w)
    ⟨_, by
      set eTmp := Function.update (Function.update e4 regDenseBase lay.offOff)
        regDenseHb (denseHb (max 1 M.offBits.length))
      have h2v : eTmp regM2 = offOneBase := by
        dsimp only [eTmp, e4, e3]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e2]
      have h3v : eTmp regM3 = u := by
        dsimp only [eTmp, e4]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e3]
      exact evalExpr_eAdd (evalExpr_eAdd (evV h2v (by omega)) (evV h3v (by omega)) (by omega))
        (evC eTmp 2 (by omega)) hoffOne_u_w⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (listToFinBoolNE M.offBits) hpop_off le_rfl hN_off).2
        hw_off henc lay.hoff eB eH).2.2 (offOneBase + u + 2) (by omega) hpop_off_ge eA)
  rw [hsel1] at evM5
  set e5 := Function.update e4 regM5 p1
  have hEnv5 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e5 := hEnv4.update_outside (Or.inr (by decide))
  have evM6 := evalExpr_eSub
    (evV (env := e5) (v := regM4) (val := p0)
      (by dsimp only [e5]; rw [Function.update_of_ne (by decide)]; simp [e4]) (by omega))
    (evalExpr_eAdd
      (evV (env := e5) (v := regM2) (val := offOneBase)
        (by dsimp only [e5, e4, e3]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; simp [e2])
        (by omega))
      (evV (env := e5) (v := regM3) (val := u)
        (by dsimp only [e5, e4]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e3]) (by omega))
      (by omega))
  have hp0_sub : p0 - (offOneBase + u) = occBase + slotOff := by omega
  rw [hp0_sub] at evM6
  set e6 := Function.update e5 regM6 (occBase + slotOff)
  have hEnv6 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e6 := hEnv5.update_outside (Or.inr (by decide))
  have evM7 := evalExpr_eSub
    (evalExpr_eSub
      (evV (env := e6) (v := regM5) (val := p1)
        (by dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]) hp1_w)
      (evV (env := e6) (v := regM4) (val := p0)
        (by dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e4]) (by omega)))
    (evC e6 1 (Nat.one_lt_two_pow (by omega)))
  have hp1_sub : p1 - p0 - 1 = sz := by omega
  rw [hp1_sub] at evM7
  set e7 := Function.update e6 regM7 sz
  have hEnv7 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e7 := hEnv6.update_outside (Or.inr (by decide))
  have evCondSz := evalExpr_eq hw1
    (evV (env := e7) (v := regM7) (val := sz) (by simp [e7]) (by omega))
    (evC e7 0 (Nat.two_pow_pos _))
  unfold mphfLookupExpr
  by_cases hsz0 : sz = 0
  · simp only [hsz0, ↓reduceIte] at evCondSz
    refine ⟨0, _, evalExpr_letIn evM0 (evalExpr_letIn evM1 (evalExpr_letIn evM2
      (evalExpr_letIn evM3 (evalExpr_letIn evM4 (evalExpr_letIn evM5
        (evalExpr_letIn evM6 (evalExpr_letIn evM7
          (evalExpr_ite_true evCondSz (by norm_num) (evC e7 0 (Nat.two_pow_pos _)))))))))), ?_⟩
    intro v hzv
    have := hmem_sz v hzv; omega
  · have hsz1 : 1 ≤ sz := Nat.pos_of_ne_zero hsz0
    simp only [hsz0, ↓reduceIte] at evCondSz
    obtain ⟨j, _, hj1, hj2, ⟨hocc_lt, hocc_idx_lt, hval_spec⟩⟩ := hsz_pos_spec hsz1
    have hu_e7 : e7 regM3 = u := by
      dsimp only [e7, e6, e5, e4]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e3]
    obtain ⟨_, evSlot⟩ := evalExpr_mphfSlotExpr hlen_eq hvalid ht ht_w hUp₂ hB_p2 hB_p2_w
      hseedW_w hB_dir_w hdir_lt.2.2.2.2.1 hz hsz1 hu_e7 (by simp [e7]) hslot_le hj1
      (by intro h2; have h := hj2 h2; dsimp only at h; exact h)
      hw_p2 hw_hp hw_ih hw_occ hw_seed henc lay hEnv7
    set e8 := Function.update e7 regM8 j
    have hEnv8 : MphfEnv enc M L p₂ B_p2 B_dir t z lay e8 :=
      hEnv7.update_outside (Or.inr (by decide))
    have h6_e8 : e8 regM6 = occBase + slotOff := by
      dsimp only [e8, e7]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e6]
    obtain ⟨res, _, evRead, hres_spec⟩ := evalExpr_mphfReadValExpr hlen_eq hvalid ht ht_w
      hB_dir_w ht_valW hdir_lt.2.2.2.1 hdir_lt.2.2.2.2.2.1 hdir_lt.2.2.2.2.2.2
      hocc_lt hocc_idx_lt hval_spec h6_e8 (by simp [e8]) hw_occ henc lay hEnv8
    exact ⟨res, _, evalExpr_letIn evM0 (evalExpr_letIn evM1 (evalExpr_letIn evM2
      (evalExpr_letIn evM3 (evalExpr_letIn evM4 (evalExpr_letIn evM5
        (evalExpr_letIn evM6 (evalExpr_letIn evM7
          (evalExpr_ite_false evCondSz (evalExpr_letIn evSlot evRead))))))))), hres_spec⟩

end Papers.arxiv_1811_01248
