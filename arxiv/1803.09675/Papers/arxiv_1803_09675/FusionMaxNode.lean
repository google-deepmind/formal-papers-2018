module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.SidonBitGatherOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(1)` Word-RAM Dynamic `B`-Key Fusion Max-Finder Node

This module implements `FusionMaxNode B w`, a deterministic, table-free, zero-axiom `O(1)`
worst-case dynamic max-finder storing up to `B` distinct `(2 * w)`-bit keys on a `w`-bit Word RAM
(`2 ≤ B`, `4096 * B ^ 6 ≤ w`, `2 * w < 2 ^ sidonMod B`).

Every packed matrix (`care`, `dir`, `offBitMat`, `ltOffMat`) and the branching-bit vector
(`bitPosVec`) share the uniform `B`-row, width-`(M + 1)` layout (`M = sidonMod B`,
`B * (M + 1) < w`), enabling:
* `findMax`: `O(1)` unique zero-row lookup in `care ^^^ dir` via `packedNonzeroMask` + `widthMSB`.
* `locate`: `O(1)` longest-common-prefix leaf via `SidonGatherState.gather` + `packedNonzeroMask`.
* `insert`: `O(1)` compressed-trie split using `highestDiff`, `SidonGatherState.addBit` (`≤ 2`
  column relocations), and parallel `Packed.packedDifference` on `bitPosVec`.
* `delete`: `O(1)` parent-bit contraction using `ltOffMat` and `SidonGatherState.delBit`.

## Main definitions

* `highestDiff`: `O(1)` Word-RAM highest differing bit of two `(2 * w)`-bit keys via `MSB.widthMSB`.
* `FusionMaxNode`, `FusionMaxNode.empty`, `FusionMaxNode.Inv`: dynamic `B`-key fusion node.
* `FusionMaxNode.findMax`, `FusionMaxNode.locate`, `FusionMaxNode.insert`,
  `FusionMaxNode.delete`: `O(1)` Word-RAM operations.

## Main results

* `highestDiff_spec`, `highestDiff_ultrametric`, `card_branchingBits_lt`: exact properties of
  highest differing bits and the compressed-trie branching-bit count bound.
* `FusionMaxNode.inv_empty`, `FusionMaxNode.findMax_spec`, `FusionMaxNode.locate_spec`:
  correctness of the empty node, maximum-key query, and longest-common-prefix locator.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 1: `O(1)` Word-RAM `highestDiff` and Ultrametric Properties -/

/-- `O(1)` Word-RAM computation of the highest differing bit index `< 2 * w` of two `(2 * w)`-bit
keys `x` and `y`, using two calls to `MSB.widthMSB`. -/
@[expose] def highestDiff (w x y : ℕ) : ℕ :=
  let z := x ^^^ y
  let hi := z >>> w
  if hi ≠ 0 then w + MSB.widthMSB w hi
  else MSB.widthMSB w (z &&& (2 ^ w - 1))

theorem log2_testBit_true {z : ℕ} (hz : z ≠ 0) : z.testBit z.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlo : 2 ^ z.log2 ≤ z := Nat.log2_self_le hz
  have hhi : z < 2 ^ (z.log2 + 1) := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
  rw [pow_succ] at hhi
  have hdiv : z / 2 ^ z.log2 = 1 :=
    Nat.div_eq_of_lt_le (by rw [one_mul]; exact hlo)
      (by rw [show (1 + 1) * 2 ^ z.log2 = 2 ^ z.log2 * 2 by ring]; exact hhi)
  simp [hdiv]

theorem testBit_eq_false_of_gt_log2 {z k : ℕ} (hz : z ≠ 0) (hk : z.log2 < k) :
    z.testBit k = false := by
  have hlt : z < 2 ^ (z.log2 + 1) := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
  exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) hk))

private theorem xor_ne_zero_of_ne {x y : ℕ} (hne : x ≠ y) : x ^^^ y ≠ 0 := by
  intro h0; apply hne; refine Nat.eq_of_testBit_eq fun k => ?_
  have hk := congrArg (fun n => n.testBit k) h0
  rw [Nat.testBit_xor, Nat.zero_testBit] at hk
  cases hx' : x.testBit k <;> cases hy' : y.testBit k <;> simp_all

theorem highestDiff_eq_log2 {w x y : ℕ} (hx : x < 2 ^ (2 * w)) (hy : y < 2 ^ (2 * w))
    (hne : x ≠ y) : highestDiff w x y = (x ^^^ y).log2 := by
  unfold highestDiff
  dsimp only
  set z := x ^^^ y
  have hz_ne : z ≠ 0 := xor_ne_zero_of_ne hne
  have hz_lt : z < 2 ^ (2 * w) := Nat.xor_lt_two_pow hx hy
  have hhi_lt : z >>> w < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr
      (by rw [← pow_add, show w + w = 2 * w by omega]; exact hz_lt)
  split_ifs with hhi
  · rw [MSB.widthMSB_eq_log2 hhi_lt]
    have hge : 2 ^ w ≤ z := by
      rw [Nat.shiftRight_eq_div_pow] at hhi
      by_contra hlt; exact hhi (Nat.div_eq_of_lt (by omega))
    have hlog_ge : w ≤ z.log2 := (Nat.le_log2 hz_ne).mpr hge
    have hdiv_ge : 2 ^ (z.log2 - w) ≤ z >>> w := by
      rw [Nat.shiftRight_eq_div_pow]
      have h1 : 2 ^ (z.log2 - w) * 2 ^ w ≤ z := by
        rw [← pow_add, Nat.sub_add_cancel hlog_ge]; exact Nat.log2_self_le hz_ne
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).mpr h1
    have hdiv_lt : z >>> w < 2 ^ (z.log2 - w + 1) := by
      rw [Nat.shiftRight_eq_div_pow]
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr ?_
      rw [← pow_add, show z.log2 - w + 1 + w = z.log2 + 1 by omega]
      exact (Nat.log2_lt hz_ne).mp (Nat.lt_succ_self _)
    have hlog_hi : (z >>> w).log2 = z.log2 - w := by
      have h1 : z.log2 - w ≤ (z >>> w).log2 := (Nat.le_log2 hhi).mpr hdiv_ge
      have h2 : (z >>> w).log2 < z.log2 - w + 1 := (Nat.log2_lt hhi).mpr hdiv_lt
      omega
    omega
  · have hhi0 : z / 2 ^ w = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact Classical.not_not.mp hhi
    have hz_lt_w : z < 2 ^ w := by
      by_contra hge
      have : 1 ≤ z / 2 ^ w := (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).mpr (by omega)
      omega
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hz_lt_w, MSB.widthMSB_eq_log2 hz_lt_w]

theorem highestDiff_lt {w x y : ℕ} (hx : x < 2 ^ (2 * w)) (hy : y < 2 ^ (2 * w))
    (hne : x ≠ y) : highestDiff w x y < 2 * w := by
  rw [highestDiff_eq_log2 hx hy hne]
  exact (Nat.log2_lt (xor_ne_zero_of_ne hne)).mpr (Nat.xor_lt_two_pow hx hy)

theorem highestDiff_comm (w x y : ℕ) : highestDiff w x y = highestDiff w y x := by
  unfold highestDiff; rw [Nat.xor_comm]

theorem highestDiff_testBit_ne {w x y : ℕ} (hx : x < 2 ^ (2 * w)) (hy : y < 2 ^ (2 * w))
    (hne : x ≠ y) : x.testBit (highestDiff w x y) ≠ y.testBit (highestDiff w x y) := by
  rw [highestDiff_eq_log2 hx hy hne]
  have h1 := log2_testBit_true (xor_ne_zero_of_ne hne)
  rw [Nat.testBit_xor] at h1
  intro heq; rw [heq, Bool.xor_self] at h1; exact Bool.noConfusion h1

theorem highestDiff_testBit_eq_of_gt {w x y k : ℕ} (hx : x < 2 ^ (2 * w)) (hy : y < 2 ^ (2 * w))
    (hne : x ≠ y) (hk : highestDiff w x y < k) : x.testBit k = y.testBit k := by
  rw [highestDiff_eq_log2 hx hy hne] at hk
  have h0 := testBit_eq_false_of_gt_log2 (xor_ne_zero_of_ne hne) hk
  rw [Nat.testBit_xor] at h0
  cases hx' : x.testBit k <;> cases hy' : y.testBit k <;> simp_all

theorem highestDiff_eq_of_testBit_ne {w x y d : ℕ} (hx : x < 2 ^ (2 * w)) (hy : y < 2 ^ (2 * w))
    (hne_d : x.testBit d ≠ y.testBit d) (hgt : ∀ k, d < k → x.testBit k = y.testBit k) :
    highestDiff w x y = d := by
  have hne : x ≠ y := fun h => hne_d (by rw [h])
  have h1 := highestDiff_testBit_ne hx hy hne
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt'
  · exact hne_d (highestDiff_testBit_eq_of_gt hx hy hne hlt)
  · exact h1 (hgt _ hgt')

theorem highestDiff_ultrametric_gt {w a b c : ℕ} (ha : a < 2 ^ (2 * w)) (hb : b < 2 ^ (2 * w))
    (hc : c < 2 ^ (2 * w)) (hab : a ≠ b) (hbc : b ≠ c)
    (hgt : highestDiff w b c < highestDiff w a b) :
    highestDiff w a c = highestDiff w a b := by
  refine highestDiff_eq_of_testBit_ne ha hc ?_ ?_
  · rw [← highestDiff_testBit_eq_of_gt hb hc hbc hgt]
    exact highestDiff_testBit_ne ha hb hab
  · intro k hk
    rw [highestDiff_testBit_eq_of_gt ha hb hab hk,
      highestDiff_testBit_eq_of_gt hb hc hbc (hgt.trans hk)]

theorem lt_iff_testBit_highestDiff {w x y : ℕ} (hx : x < 2 ^ (2 * w)) (hy : y < 2 ^ (2 * w))
    (hne : x ≠ y) :
    x < y ↔ x.testBit (highestDiff w x y) = false ∧ y.testBit (highestDiff w x y) = true := by
  set d := highestDiff w x y
  have hne_d : x.testBit d ≠ y.testBit d := highestDiff_testBit_ne hx hy hne
  have hhi_eq : x / 2 ^ (d + 1) = y / 2 ^ (d + 1) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact highestDiff_testBit_eq_of_gt hx hy hne (by omega)
  have hdec : ∀ z : ℕ, z = 2 ^ (d + 1) * (z / 2 ^ (d + 1)) +
      (if z.testBit d = true then 2 ^ d else 0) + z % 2 ^ d := fun z => by
    have h1 := Nat.div_add_mod z (2 ^ (d + 1))
    have h2 : z % 2 ^ (d + 1) = (if z.testBit d = true then 2 ^ d else 0) + z % 2 ^ d := by
      have hmod := Nat.div_add_mod (z % 2 ^ (d + 1)) (2 ^ d)
      have hdiv : (z % 2 ^ (d + 1)) / 2 ^ d = if z.testBit d = true then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt2 : (z % 2 ^ (d + 1)) / 2 ^ d < 2 := by
          refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr ?_
          rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; ring]
          exact Nat.mod_lt z (Nat.two_pow_pos _)
        have heq_m : ((z % 2 ^ (d + 1)) / 2 ^ d) % 2 = (z / 2 ^ d) % 2 := by
          have hdm := Nat.div_add_mod z (2 ^ (d + 1))
          have hd : z / 2 ^ d = 2 * (z / 2 ^ (d + 1)) + (z % 2 ^ (d + 1)) / 2 ^ d := by
            conv_lhs => rw [← hdm]
            rw [show 2 ^ (d + 1) * (z / 2 ^ (d + 1)) = 2 ^ d * (2 * (z / 2 ^ (d + 1))) by
                rw [pow_succ]; ring,
              Nat.mul_add_div (Nat.two_pow_pos d)]
          rw [hd, Nat.mul_add_mod]
        rw [← heq_m, Nat.mod_eq_of_lt hlt2]
        by_cases h0 : (z % 2 ^ (d + 1)) / 2 ^ d = 1
        · simp [h0]
        · have h0' : (z % 2 ^ (d + 1)) / 2 ^ d = 0 :=
            Nat.lt_one_iff.mp (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt2) h0)
          simp [h0']
      have hrem : (z % 2 ^ (d + 1)) % 2 ^ d = z % 2 ^ d :=
        Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (Nat.le_succ d))
      rw [hdiv, hrem] at hmod
      by_cases hbz : z.testBit d = true <;> simp [hbz] at hmod ⊢ <;> omega
    omega
  have hx_dec := hdec x
  have hy_dec := hdec y
  rw [hhi_eq] at hx_dec
  have hxm := Nat.mod_lt x (Nat.two_pow_pos d)
  have hym := Nat.mod_lt y (Nat.two_pow_pos d)
  cases hbx : x.testBit d <;> cases hby : y.testBit d
  · exact absurd (hbx.trans hby.symm) hne_d
  · simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte, add_zero] at hx_dec hy_dec
    simp only [and_self, iff_true]; omega
  · simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte, add_zero] at hx_dec hy_dec
    simp only [Bool.true_eq_false, false_and, iff_false]; omega
  · exact absurd (hbx.trans hby.symm) hne_d

/-- Any nonempty finite set `S` of `(2 * w)`-bit keys has strictly fewer than `|S|` distinct
branching bit positions `{ highestDiff w a b | a, b ∈ S, a ≠ b }`. -/
theorem card_branchingBits_lt {w : ℕ} (S : Finset ℕ) (hS : S.Nonempty)
    (hbd : ∀ a ∈ S, a < 2 ^ (2 * w)) :
    (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => highestDiff w p.1 p.2).card < S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    set D := ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => highestDiff w p.1 p.2
    by_cases hD : D.Nonempty
    · let dmax := D.max' hD
      have hdmax_mem : dmax ∈ D := Finset.max'_mem D hD
      have hdmax_le : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → highestDiff w a b ≤ dmax := fun a ha b hb hne =>
        Finset.le_max' D _ (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩, rfl⟩)
      obtain ⟨⟨a0, b0⟩, hab0_mem, hab0_eq⟩ := Finset.mem_image.mp hdmax_mem
      simp only [Finset.mem_filter, Finset.mem_product] at hab0_mem
      have hne_bit := highestDiff_testBit_ne (hbd a0 hab0_mem.1.1) (hbd b0 hab0_mem.1.2) hab0_mem.2
      rw [hab0_eq] at hne_bit
      let S0 := S.filter fun a => a.testBit dmax = false
      let S1 := S.filter fun a => a.testBit dmax = true
      have hS0_ne : S0.Nonempty := by
        cases ha0 : a0.testBit dmax
        · exact ⟨a0, Finset.mem_filter.mpr ⟨hab0_mem.1.1, ha0⟩⟩
        · cases hb0 : b0.testBit dmax
          · exact ⟨b0, Finset.mem_filter.mpr ⟨hab0_mem.1.2, hb0⟩⟩
          · exact absurd (ha0.trans hb0.symm) hne_bit
      have hS1_ne : S1.Nonempty := by
        cases ha0 : a0.testBit dmax
        · cases hb0 : b0.testBit dmax
          · exact absurd (ha0.trans hb0.symm) hne_bit
          · exact ⟨b0, Finset.mem_filter.mpr ⟨hab0_mem.1.2, hb0⟩⟩
        · exact ⟨a0, Finset.mem_filter.mpr ⟨hab0_mem.1.1, ha0⟩⟩
      have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun a h0 h1 => by
        have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
        rw [h0'] at h1'; exact Bool.noConfusion h1'
      have hunion : S0 ∪ S1 = S := by
        ext a; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        cases a.testBit dmax <;> simp
      have hcard_sum : S0.card + S1.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hn]
      have h0_pos : 0 < S0.card := Finset.card_pos.mpr hS0_ne
      have h1_pos : 0 < S1.card := Finset.card_pos.mpr hS1_ne
      have hih0 := ih S0.card (by omega) S0 hS0_ne
        (fun a ha => hbd a (Finset.mem_filter.mp ha).1) rfl
      have hih1 := ih S1.card (by omega) S1 hS1_ne
        (fun a ha => hbd a (Finset.mem_filter.mp ha).1) rfl
      set D0 := ((S0 ×ˢ S0).filter fun p => p.1 ≠ p.2).image fun p => highestDiff w p.1 p.2
      set D1 := ((S1 ×ˢ S1).filter fun p => p.1 ≠ p.2).image fun p => highestDiff w p.1 p.2
      have hsub : D ⊆ insert dmax (D0 ∪ D1) := by
        intro d hd
        obtain ⟨⟨a, b⟩, hab_m, rfl⟩ := Finset.mem_image.mp hd
        simp only [Finset.mem_filter, Finset.mem_product] at hab_m
        by_cases hsame : a.testBit dmax = b.testBit dmax
        · apply Finset.mem_insert_of_mem
          cases ha_b : a.testBit dmax
          · apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hab_m.1.1, ha_b⟩,
                Finset.mem_filter.mpr ⟨hab_m.1.2, hsame.symm.trans ha_b⟩⟩, hab_m.2⟩, rfl⟩
          · apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hab_m.1.1, ha_b⟩,
                Finset.mem_filter.mpr ⟨hab_m.1.2, hsame.symm.trans ha_b⟩⟩, hab_m.2⟩, rfl⟩
        · have heq_dmax : highestDiff w a b = dmax := by
            refine highestDiff_eq_of_testBit_ne (hbd a hab_m.1.1) (hbd b hab_m.1.2) hsame ?_
            intro k hk
            exact highestDiff_testBit_eq_of_gt (hbd a hab_m.1.1) (hbd b hab_m.1.2) hab_m.2
              (lt_of_le_of_lt (hdmax_le a hab_m.1.1 b hab_m.1.2 hab_m.2) hk)
          rw [heq_dmax]; exact Finset.mem_insert_self _ _
      have hcard_D : D.card ≤ 1 + D0.card + D1.card := by
        calc D.card ≤ (insert dmax (D0 ∪ D1)).card := Finset.card_le_card hsub
          _ ≤ (D0 ∪ D1).card + 1 := Finset.card_insert_le _ _
          _ ≤ D0.card + D1.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ = 1 + D0.card + D1.card := by omega
      omega
    · have hemp : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      rw [hemp, Finset.card_empty, ← hn]
      exact Finset.card_pos.mpr hS

/-! ## Section 2: Uniform `B × M` Word-RAM Matrix Primitives -/

/-- Broadcast an `M`-bit row pattern `pat < 2 ^ M` to all `B` rows of stride `M + 1`. -/
@[expose] def broadcastRow (B M pat : ℕ) : ℕ := pat * queryMultiplier M B

/-- Extract row `i` (width `M`) from a `B × M` matrix of stride `M + 1`. -/
@[expose] def getRow (M mat i : ℕ) : ℕ := (mat >>> (i * (M + 1))) &&& (2 ^ M - 1)

/-- Formula for `getRow`. -/
theorem getRow_eq (M mat i : ℕ) : getRow M mat i = (mat >>> (i * (M + 1))) &&& (2 ^ M - 1) := rfl

/-- Convert a `B`-lane `0/1` row-flag word (`bit (M + 1) * i ∈ {0, 1}`) into all-ones `M`-bit
row masks (`(flags <<< M) - flags`). -/
@[expose] def expandRowFlags (M flags : ℕ) : ℕ := (flags <<< M) - flags

/-- Collapse a `B × M` matrix with at most one `1` bit per column into a single `M`-bit row
by multiplying with `queryMultiplier M B` and taking lane `B - 1`. -/
@[expose] def collapseDisjointRows (B M mat : ℕ) : ℕ :=
  ((mat * queryMultiplier M B) >>> ((B - 1) * (M + 1))) &&& (2 ^ M - 1)

/-- Find the highest-index row `< B` whose `M`-bit row in `mat` is zero among rows flagged in
`activeRows`, returning `none` if no such row exists. -/
@[expose] def findZeroRowIn (w B M activeRows mat : ℕ) : Option (Fin B) :=
  let nz := packedNonzeroMask B M mat
  let hits := activeRows &&& (activeRows ^^^ nz)
  if hits = 0 then none
  else
    let i := MSB.widthMSB w hits / (M + 1)
    if hi : i < B then some ⟨i, hi⟩ else none

/-- With zero active rows, `findZeroRowIn` returns `none`. -/
@[simp] theorem findZeroRowIn_zero (w B M mat : ℕ) : findZeroRowIn w B M 0 mat = none := by
  unfold findZeroRowIn; simp

/-- Find an inactive slot `u : Fin B` given `sidonRows` (packed `0/1` flags at stride `M + 1`). -/
@[expose] def findFreeSlot {B : ℕ} (w M sidonRows : ℕ) (fallback : Fin B) : Fin B :=
  let i := spacedFindZero w B M sidonRows
  if hi : i < B then ⟨i, hi⟩ else fallback

/-- Characterization of `findFreeSlot` when `spacedFindZero` lands below `B`. -/
theorem findFreeSlot_of_lt {B : ℕ} {w M sidonRows : ℕ} {fallback : Fin B}
    (h : spacedFindZero w B M sidonRows < B) :
    findFreeSlot w M sidonRows fallback = ⟨spacedFindZero w B M sidonRows, h⟩ := by
  unfold findFreeSlot; simp [h]

/-- Simultaneously compare all `B` lanes of `bitPosVec` (stride `M + 1`, each `< 2 ^ M`) against
threshold `d`, returning `(ltRows, eqRows, gtRows)` as `0/1` masks at stride `M + 1`. -/
@[expose] def compareBitPosVec (B M sidonRows bitPosVec d : ℕ) : ℕ × ℕ × ℕ :=
  let ones := queryMultiplier M B
  let guards := 2 ^ M * ones
  let guarded := bitPosVec ||| guards
  let geD := (((guarded - d * ones) &&& guards) >>> M) &&& sidonRows
  let gtD := (((guarded - (d + 1) * ones) &&& guards) >>> M) &&& sidonRows
  let ltD := sidonRows ^^^ geD
  let eqD := geD ^^^ gtD
  (ltD, eqD, gtD)

/-- Apply a list of `≤ 2` column relocations `(oldO, newO)` to a `B × M` matrix `mat` in `O(1)`:
extract and clear all source columns first, then OR into destination columns. -/
@[expose] def applyColMoves (B M mat : ℕ) (moves : List (Fin B × ℕ × ℕ)) : ℕ :=
  let ones := queryMultiplier M B
  let cleared := moves.foldl (fun acc m => acc &&& (acc ^^^ (ones <<< m.2.1))) mat
  moves.foldl (fun acc m =>
    let colFlags := (mat &&& (ones <<< m.2.1)) >>> m.2.1
    acc ||| (colFlags <<< m.2.2)) cleared

theorem rowMat_eq_packRadix (B M : ℕ) (r : ℕ → ℕ) :
    packRadix (2 ^ (M + 1)) B r = ∑ i ∈ Finset.range B, r i * 2 ^ (i * (M + 1)) := by
  unfold packRadix
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, Nat.mul_comm (M + 1) i]

theorem broadcastRow_eq {B M pat : ℕ} :
    broadcastRow B M pat = packRadix (2 ^ (M + 1)) B (fun _ => pat) := by
  simp [broadcastRow, queryMultiplier, packRadix, Finset.mul_sum]

theorem getRow_packRadix {B M i : ℕ} (r : ℕ → ℕ)
    (hr : ∀ j < B, r j < 2 ^ M) (hi : i < B) :
    getRow M (packRadix (2 ^ (M + 1)) B r) i = r i := by
  unfold getRow
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hf := packRadix_field (Nat.two_pow_pos (M + 1)) r
    (fun j hj => (hr j hj).trans (Nat.pow_lt_pow_right (by decide) (by omega))) hi
  rw [← pow_mul, Nat.mul_comm (M + 1) i] at hf
  have hmod : (packRadix (2 ^ (M + 1)) B r / 2 ^ (i * (M + 1))) % 2 ^ M =
      ((packRadix (2 ^ (M + 1)) B r / 2 ^ (i * (M + 1))) % 2 ^ (M + 1)) % 2 ^ M :=
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ M))).symm
  rw [hmod, hf, Nat.mod_eq_of_lt (hr i hi)]

theorem packRadix_bitOp {B M : ℕ} (r₁ r₂ : ℕ → ℕ)
    (h1 : ∀ i < B, r₁ i < 2 ^ M) (h2 : ∀ i < B, r₂ i < 2 ^ M) :
    (packRadix (2 ^ (M + 1)) B r₁ &&& packRadix (2 ^ (M + 1)) B r₂ =
      packRadix (2 ^ (M + 1)) B (fun i => r₁ i &&& r₂ i)) ∧
    (packRadix (2 ^ (M + 1)) B r₁ ||| packRadix (2 ^ (M + 1)) B r₂ =
      packRadix (2 ^ (M + 1)) B (fun i => r₁ i ||| r₂ i)) ∧
    (packRadix (2 ^ (M + 1)) B r₁ ^^^ packRadix (2 ^ (M + 1)) B r₂ =
      packRadix (2 ^ (M + 1)) B (fun i => r₁ i ^^^ r₂ i)) := by
  have hlt1 : ∀ i < B, r₁ i < 2 ^ (M + 1) := fun i hi =>
    (h1 i hi).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlt2 : ∀ i < B, r₂ i < 2 ^ (M + 1) := fun i hi =>
    (h2 i hi).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hP1 : packRadix (2 ^ (M + 1)) B r₁ < 2 ^ ((M + 1) * B) := by
    rw [pow_mul]; exact packRadix_lt _ hlt1
  have hP2 : packRadix (2 ^ (M + 1)) B r₂ < 2 ^ ((M + 1) * B) := by
    rw [pow_mul]; exact packRadix_lt _ hlt2
  have hgen : ∀ (op : ℕ → ℕ → ℕ) (opB : Bool → Bool → Bool),
      opB false false = false →
      (∀ a b k, (op a b).testBit k = opB (a.testBit k) (b.testBit k)) →
      (∀ i < B, op (r₁ i) (r₂ i) < 2 ^ (M + 1)) →
      op (packRadix (2 ^ (M + 1)) B r₁) (packRadix (2 ^ (M + 1)) B r₂) =
        packRadix (2 ^ (M + 1)) B (fun i => op (r₁ i) (r₂ i)) := by
    intro op opB hff htb hltO
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [htb]
    by_cases hk : k < (M + 1) * B
    · have hq : k / (M + 1) < B :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact hk)
      have hr : k % (M + 1) < M + 1 := Nat.mod_lt k (Nat.succ_pos M)
      have hdm : k % (M + 1) + (M + 1) * (k / (M + 1)) = k := by
        have := Nat.div_add_mod k (M + 1); omega
      conv_lhs => rw [← hdm]
      conv_rhs => rw [← hdm]
      rw [packRadix_testBit _ hlt1 hq hr, packRadix_testBit _ hlt2 hq hr,
        packRadix_testBit _ hltO hq hr, htb]
    · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show (M + 1) * B ≤ k by omega)
      have hPO : packRadix (2 ^ (M + 1)) B (fun i => op (r₁ i) (r₂ i)) < 2 ^ ((M + 1) * B) := by
        rw [pow_mul]; exact packRadix_lt _ hltO
      rw [Nat.testBit_lt_two_pow (hP1.trans_le hp), Nat.testBit_lt_two_pow (hP2.trans_le hp),
        Nat.testBit_lt_two_pow (hPO.trans_le hp), hff]
  exact ⟨hgen (· &&& ·) (· && ·) rfl Nat.testBit_and
      (fun i hi => Nat.and_le_left.trans_lt (hlt1 i hi)),
    hgen (· ||| ·) (· || ·) rfl Nat.testBit_or
      (fun i hi => Nat.or_lt_two_pow (hlt1 i hi) (hlt2 i hi)),
    hgen (· ^^^ ·) xor rfl Nat.testBit_xor
      (fun i hi => Nat.xor_lt_two_pow (hlt1 i hi) (hlt2 i hi))⟩

theorem expandRowFlags_eq {B M : ℕ} (f : ℕ → Bool) :
    expandRowFlags M (packMask B M f) =
      packRadix (2 ^ (M + 1)) B (fun i => if f i then 2 ^ M - 1 else 0) := by
  unfold expandRowFlags
  rw [packMask_eq_packRadix]
  have hsum : packRadix (2 ^ (M + 1)) B (fun i => if f i then 2 ^ M - 1 else 0) +
      packRadix (2 ^ (M + 1)) B (fun i => if f i then 1 else 0) =
      (packRadix (2 ^ (M + 1)) B (fun i => if f i then 1 else 0)) <<< M := by
    rw [packRadix_add_eq, Nat.shiftLeft_eq]
    unfold packRadix
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    by_cases hf : f i = true
    · simp only [hf, ↓reduceIte, one_mul, Nat.sub_add_cancel h1]; ring
    · simp [hf]
  omega

theorem collapseDisjointRows_eq {B M : ℕ} (hB : 1 ≤ B) (r : ℕ → ℕ)
    (hr : ∀ i < B, r i < 2 ^ M)
    (hdisj : ∀ i < B, ∀ j < B, i ≠ j → r i &&& r j = 0) :
    collapseDisjointRows B M (packRadix (2 ^ (M + 1)) B r) = ∑ i ∈ Finset.range B, r i := by
  -- First show `∑ i < B, r i < 2 ^ M` by induction on `k ≤ B`.
  have hsum_or : ∀ k ≤ B,
      (∑ i ∈ Finset.range k, r i < 2 ^ M) ∧
      (∀ t, (∑ i ∈ Finset.range k, r i).testBit t =
        decide (∃ i < k, (r i).testBit t = true)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨hlt_m, hbit_m⟩ := ih (by omega)
      have hand : (∑ i ∈ Finset.range m, r i) &&& r m = 0 := by
        refine Nat.eq_of_testBit_eq fun t => ?_
        rw [Nat.testBit_and, Nat.zero_testBit, hbit_m]
        by_cases hrm : (r m).testBit t = true
        · simp only [hrm, Bool.and_true, decide_eq_false_iff_not, not_exists, not_and]
          intro i hi hri
          have hz := congrArg (fun n => n.testBit t) (hdisj i (by omega) m (by omega) (by omega))
          rw [Nat.testBit_and, Nat.zero_testBit, hri, hrm] at hz
          exact Bool.noConfusion hz
        · simp [hrm]
      rw [Finset.sum_range_succ, add_eq_or_of_and_eq_zero hand]
      refine ⟨Nat.or_lt_two_pow hlt_m (hr m (by omega)), fun t => ?_⟩
      rw [Nat.testBit_or, hbit_m]
      by_cases hrm : (r m).testBit t = true
      · simp only [hrm, Bool.or_true]
        exact (decide_eq_true (p := ∃ i < m + 1, (r i).testBit t = true)
          ⟨m, Nat.lt_succ_self m, hrm⟩).symm
      · simp only [hrm, Bool.or_false]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, hi, h⟩ => by
          by_cases him : i = m
          · subst him; exact absurd h hrm
          · exact ⟨i, by omega, h⟩⟩
  have hsum_lt : ∑ i ∈ Finset.range B, r i < 2 ^ M := (hsum_or B le_rfl).1
  -- Compute `(packRadix (2^(M+1)) B r) * queryMultiplier M B` via radix expansion!
  let conv (s : ℕ) : ℕ :=
    ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, if i + j = s then r i else 0
  have hconv_le : ∀ s, conv s ≤ ∑ i ∈ Finset.range B, r i := fun s => by
    dsimp only [conv]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hs : i ≤ s ∧ s - i < B
    · rw [Finset.sum_eq_single (s - i)]
      · simp [show i + (s - i) = s by omega]
      · intro j _ hne; simp [show i + j ≠ s by omega]
      · intro h; exact absurd (Finset.mem_range.mpr hs.2) h
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro j hj; rw [Finset.mem_range] at hj; simp [show i + j ≠ s by omega]
  have hconv_B1 : conv (B - 1) = ∑ i ∈ Finset.range B, r i := by
    dsimp only [conv]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_single (B - 1 - i)]
    · simp [show i + (B - 1 - i) = B - 1 by omega]
    · intro j _ hne; simp [show i + j ≠ B - 1 by omega]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hprod : packRadix (2 ^ (M + 1)) B r * queryMultiplier M B =
      packRadix (2 ^ (M + 1)) (2 * B) conv := by
    unfold queryMultiplier packRadix
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    simp only [conv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    rw [Finset.sum_eq_single (i + j)]
    · simp [pow_add]; ring
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hf := packRadix_field (Nat.two_pow_pos (M + 1)) conv
    (fun s _ => (hconv_le s).trans_lt (hsum_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega))))
    (show B - 1 < 2 * B by omega)
  unfold collapseDisjointRows
  rw [hprod, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  rw [← pow_mul, Nat.mul_comm (M + 1) (B - 1)] at hf
  have hmod : (packRadix (2 ^ (M + 1)) (2 * B) conv / 2 ^ ((B - 1) * (M + 1))) % 2 ^ M =
      ((packRadix (2 ^ (M + 1)) (2 * B) conv / 2 ^ ((B - 1) * (M + 1))) % 2 ^ (M + 1)) % 2 ^ M :=
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ M))).symm
  rw [hmod, hf, hconv_B1, Nat.mod_eq_of_lt hsum_lt]

theorem findZeroRowIn_spec {w B M : ℕ} (hM : 1 ≤ M) (hfit : (M + 1) * B ≤ w)
    (act : ℕ → Bool) (r : ℕ → ℕ) (hr : ∀ i < B, r i < 2 ^ M) :
    match findZeroRowIn w B M (packMask B M act) (packRadix (2 ^ (M + 1)) B r) with
    | none => ∀ i : Fin B, act i.val = true → r i.val ≠ 0
    | some i₀ => act i₀.val = true ∧ r i₀.val = 0 := by
  unfold findZeroRowIn
  dsimp only
  rw [packedNonzeroMask_eq hM r hr]
  have hxor : packMask B M act &&& (packMask B M act ^^^
      packMask B M (fun i => decide (r i ≠ 0))) =
      packMask B M (fun i => act i && decide (r i = 0)) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, Nat.testBit_xor, packMask_testBit, packMask_testBit, packMask_testBit]
    by_cases hc : k < (M + 1) * B ∧ k % (M + 1) = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte]
      cases act (k / (M + 1)) <;> by_cases h0 : r (k / (M + 1)) = 0 <;> simp [h0]
    · simp [hc]
  rw [hxor]
  set hits := packMask B M (fun i => act i && decide (r i = 0))
  by_cases h0 : hits = 0
  · simp only [h0, ↓reduceIte]
    intro i hi hri
    have hb : hits.testBit ((M + 1) * i.val) = false := by rw [h0, Nat.zero_testBit]
    have hcond : (M + 1) * i.val < (M + 1) * B ∧ (M + 1) * i.val % (M + 1) = 0 :=
      ⟨Nat.mul_lt_mul_of_pos_left i.isLt (Nat.succ_pos M), Nat.mul_mod_right _ _⟩
    rw [show hits = packMask B M (fun j => act j && decide (r j = 0)) from rfl,
      packMask_testBit] at hb
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Nat.mul_div_right _ (Nat.succ_pos M), hi,
      hri, decide_true, Bool.and_true] at hb
    exact Bool.noConfusion hb
  · simp only [h0, ↓reduceIte]
    have hlt_w : hits < 2 ^ w :=
      (packMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit)
    rw [MSB.widthMSB_eq_log2 hlt_w]
    have hlog : (packMask B M (fun i => act i && decide (r i = 0))).testBit hits.log2 = true :=
      log2_testBit_true h0
    rw [packMask_testBit] at hlog
    by_cases hc : hits.log2 < (M + 1) * B ∧ hits.log2 % (M + 1) = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte] at hlog
      have hi : hits.log2 / (M + 1) < B :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact hc.1)
      simp only [hi, ↓reduceDIte]
      have hact : act (hits.log2 / (M + 1)) = true := (Bool.and_eq_true _ _ ▸ hlog).1
      have hrz : r (hits.log2 / (M + 1)) = 0 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hlog).2
      exact ⟨hact, hrz⟩
    · simp only [hc, ↓reduceIte] at hlog; exact Bool.noConfusion hlog

theorem compareBitPosVec_spec {B M d : ℕ} (hd : d + 1 < 2 ^ M)
    (sact : ℕ → Bool) (bp : ℕ → ℕ) (hbp : ∀ u < B, bp u < 2 ^ M) :
    compareBitPosVec B M (packMask B M sact) (packRadix (2 ^ (M + 1)) B bp) d =
      (packMask B M (fun u => sact u && decide (bp u < d)),
       packMask B M (fun u => sact u && decide (bp u = d)),
       packMask B M (fun u => sact u && decide (d < bp u))) := by
  have hge_eq : ∀ q < 2 ^ M,
      ((((packRadix (2 ^ (M + 1)) B bp ||| (2 ^ M * queryMultiplier M B)) -
        q * queryMultiplier M B) &&& (2 ^ M * queryMultiplier M B)) >>> M) &&&
        packMask B M sact = packMask B M (fun u => sact u && decide (q ≤ bp u)) := by
    intro q hq
    have hnode : packRadix (2 ^ (M + 1)) B bp ||| (2 ^ M * queryMultiplier M B) =
        packedNode M B bp := by
      have hsum : packedNode M B bp =
          packRadix (2 ^ (M + 1)) B bp + 2 ^ M * queryMultiplier M B := by
        simp only [packedNode, queryMultiplier, packRadix, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum]
      refine (add_eq_or_of_and_eq_zero ?_).symm
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [Nat.testBit_and, Nat.zero_testBit]
      have hq_eq : 2 ^ M * queryMultiplier M B = packRadix (2 ^ (M + 1)) B (fun _ => 2 ^ M) := by
        simp only [queryMultiplier, packRadix, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      by_cases hk : k < (M + 1) * B
      · have hqu : k / (M + 1) < B :=
          (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact hk)
        have hru : k % (M + 1) < M + 1 := Nat.mod_lt k (Nat.succ_pos M)
        have hdm : k % (M + 1) + (M + 1) * (k / (M + 1)) = k := by
          have := Nat.div_add_mod k (M + 1); omega
        have hb2 : (2 ^ M * queryMultiplier M B).testBit k = decide (k % (M + 1) = M) := by
          conv_lhs => rw [hq_eq, ← hdm]
          rw [packRadix_testBit _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)) hqu hru,
            Nat.testBit_two_pow]
          by_cases h : k % (M + 1) = M <;> [simp [h]; simp [h, Ne.symm h]]
        rw [hb2]
        by_cases hrem : k % (M + 1) = M
        · have hb1 : (packRadix (2 ^ (M + 1)) B bp).testBit k = false := by
            conv_lhs => rw [← hdm]
            rw [packRadix_testBit _ (fun j hj => (hbp j hj).trans
              (Nat.pow_lt_pow_right (by decide) (by omega))) hqu hru, hrem]
            exact Nat.testBit_lt_two_pow (hbp _ hqu)
          simp [hb1]
        · simp [hrem]
      · have hlt1 : packRadix (2 ^ (M + 1)) B bp < 2 ^ ((M + 1) * B) := by
          rw [pow_mul]
          exact packRadix_lt _ fun j hj =>
            (hbp j hj).trans (Nat.pow_lt_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow (hlt1.trans_le
          (Nat.pow_le_pow_right (by decide) (show (M + 1) * B ≤ k by omega)))]; rfl
    rw [hnode]
    have hpd : packedNode M B bp - q * queryMultiplier M B = packedDifference M B bp q := rfl
    rw [hpd]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and,
      packMask_testBit, packMask_testBit]
    by_cases hc : k < (M + 1) * B ∧ k % (M + 1) = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte]
      have hqu : k / (M + 1) < B :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact hc.1)
      have hdm : k = (M + 1) * (k / (M + 1)) := by
        have := Nat.div_add_mod k (M + 1); omega
      have hmk : M + k = M + (M + 1) * (k / (M + 1)) := by omega
      have hg_true :
          (2 ^ M * queryMultiplier M B).testBit (M + (M + 1) * (k / (M + 1))) = true := by
        have hq_eq : 2 ^ M * queryMultiplier M B = packRadix (2 ^ (M + 1)) B (fun _ => 2 ^ M) := by
          simp only [queryMultiplier, packRadix, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hq_eq, packRadix_testBit _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega))
          hqu (Nat.lt_succ_self M), Nat.testBit_two_pow]; simp
      rw [hmk, packedDifference_guard bp hbp hq hqu, hg_true, Bool.and_true, Bool.and_comm]
    · simp [hc]
  unfold compareBitPosVec; dsimp only
  rw [hge_eq d (by omega), hge_eq (d + 1) hd]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_xor, packMask_testBit, packMask_testBit, packMask_testBit]
    by_cases hc : k < (M + 1) * B ∧ k % (M + 1) = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte]
      cases sact (k / (M + 1)) <;> by_cases hlt : bp (k / (M + 1)) < d <;>
        simp [hlt, show d ≤ bp (k / (M + 1)) ↔ ¬ bp (k / (M + 1)) < d by omega]
    · simp [hc]
  · refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_xor, packMask_testBit, packMask_testBit, packMask_testBit]
    by_cases hc : k < (M + 1) * B ∧ k % (M + 1) = 0
    · simp only [hc.1, hc.2, and_self, ↓reduceIte]
      set v := bp (k / (M + 1))
      cases sact (k / (M + 1)) <;> by_cases hlt : d ≤ v <;> by_cases hgt : d + 1 ≤ v <;>
        simp [hlt, hgt, show v = d ↔ d ≤ v ∧ ¬ d + 1 ≤ v by omega]
      omega
    · simp [hc]

theorem shiftLeft_packMask_eq {B M c : ℕ} (f : ℕ → Bool) :
    (packMask B M f) <<< c = packRadix (2 ^ (M + 1)) B (fun i => if f i then 2 ^ c else 0) := by
  rw [packMask_eq_packRadix]
  unfold packRadix
  rw [Nat.shiftLeft_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hf : f i = true <;> simp [hf]; ring

theorem applyColMoves_eq {B M : ℕ} (r : ℕ → ℕ) (hr : ∀ i < B, r i < 2 ^ M)
    (moves : List (Fin B × ℕ × ℕ))
    (hm_lt : ∀ m ∈ moves, m.2.1 < M ∧ m.2.2 < M)
    (hm_nodup_dst : (moves.map (fun m => m.2.2)).Nodup)
    (hm_disj : ∀ m ∈ moves, ∀ i < B,
      (r i).testBit m.2.2 = true → m.2.2 ∈ moves.map (fun m => m.2.1)) :
    let mat' := applyColMoves B M (packRadix (2 ^ (M + 1)) B r) moves
    ∃ r' : ℕ → ℕ, (∀ i < B, r' i < 2 ^ M) ∧ mat' = packRadix (2 ^ (M + 1)) B r' ∧
      ∀ i < B, ∀ c < M,
        (r' i).testBit c =
          match moves.find? (fun m => decide (m.2.2 = c)) with
          | some m => (r i).testBit m.2.1
          | none =>
            if c ∈ moves.map (fun m => m.2.1) then false else (r i).testBit c := by
  let ones := queryMultiplier M B
  have hcol_shift : ∀ c < M, ones <<< c = packRadix (2 ^ (M + 1)) B (fun _ => 2 ^ c) :=
    fun c _ => by
      rw [show ones = packMask B M (fun _ => true) from queryMultiplier_eq_packMask B M,
        shiftLeft_packMask_eq]; simp
  have hcol_and : ∀ (f : ℕ → ℕ) (c : ℕ), (∀ i < B, f i < 2 ^ M) → c < M →
      (packRadix (2 ^ (M + 1)) B f &&& (ones <<< c)) >>> c =
        packMask B M (fun i => (f i).testBit c) := by
    intro f c hf hc
    rw [hcol_shift c hc, (packRadix_bitOp f (fun _ => 2 ^ c) hf
      (fun _ _ => Nat.pow_lt_pow_right (by decide) hc)).1]
    have hterm : ∀ i < B, f i &&& 2 ^ c = if (f i).testBit c then 2 ^ c else 0 := fun i _ => by
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hkc : c = k
      · subst hkc; cases (f i).testBit c <;> simp
      · cases (f i).testBit c <;> simp [hkc]
    have heq_p : packRadix (2 ^ (M + 1)) B (fun i => f i &&& 2 ^ c) =
        (packMask B M (fun i => (f i).testBit c)) <<< c := by
      rw [shiftLeft_packMask_eq]
      unfold packRadix
      refine Finset.sum_congr rfl fun i hi => by
        dsimp only; rw [hterm i (Finset.mem_range.mp hi)]
    rw [heq_p, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.mul_div_cancel _ (Nat.two_pow_pos c)]
  have hclear_step : ∀ (f : ℕ → ℕ) (c : ℕ), (∀ i < B, f i < 2 ^ M) → c < M →
      let g := fun i => f i &&& (f i ^^^ 2 ^ c)
      (∀ i < B, g i < 2 ^ M) ∧
      packRadix (2 ^ (M + 1)) B f &&& (packRadix (2 ^ (M + 1)) B f ^^^ (ones <<< c)) =
        packRadix (2 ^ (M + 1)) B g ∧
      ∀ i < B, ∀ k, (g i).testBit k = if k = c then false else (f i).testBit k := by
    intro f c hf hc
    refine ⟨fun i hi => Nat.and_le_left.trans_lt (hf i hi), ?_, ?_⟩
    · rw [hcol_shift c hc, (packRadix_bitOp f (fun _ => 2 ^ c) hf
        (fun _ _ => Nat.pow_lt_pow_right (by decide) hc)).2.2,
        (packRadix_bitOp f (fun i => f i ^^^ 2 ^ c) hf
          (fun i hi => Nat.xor_lt_two_pow (hf i hi) (Nat.pow_lt_pow_right (by decide) hc))).1]
    · intro i _ k
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hkc : k = c
      · subst hkc; cases (f i).testBit k <;> simp
      · simp [hkc, Ne.symm hkc]
  -- Prove the cleared foldl by induction on any list `L`.
  have hfold_clear : ∀ (L : List (Fin B × ℕ × ℕ)), (∀ m ∈ L, m.2.1 < M) →
      ∃ rc : ℕ → ℕ, (∀ i < B, rc i < 2 ^ M) ∧
        L.foldl (fun acc m => acc &&& (acc ^^^ (ones <<< m.2.1)))
          (packRadix (2 ^ (M + 1)) B r) = packRadix (2 ^ (M + 1)) B rc ∧
        ∀ i < B, ∀ k, (rc i).testBit k =
          if k ∈ L.map (fun m => m.2.1) then false else (r i).testBit k := by
    intro L hL
    induction L using List.reverseRecOn with
    | nil => exact ⟨r, hr, rfl, fun _ _ _ => by simp⟩
    | append_singleton xs m ih =>
      obtain ⟨rc, hrc_lt, hrc_eq, hrc_bit⟩ := ih fun x hx => hL x (List.mem_append_left _ hx)
      have hm1 : m.2.1 < M := hL m (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨hg_lt, hg_eq, hg_bit⟩ := hclear_step rc m.2.1 hrc_lt hm1
      refine ⟨fun i => rc i &&& (rc i ^^^ 2 ^ m.2.1), hg_lt, ?_, ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hrc_eq]; exact hg_eq
      · intro i hi k
        rw [hg_bit i hi k, hrc_bit i hi k]
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]
        by_cases h1 : k = m.2.1 <;> by_cases h2 : k ∈ xs.map (fun x => x.2.1) <;> simp [h1, h2]
  obtain ⟨rc, hrc_lt, hrc_eq, hrc_bit⟩ := hfold_clear moves (fun m hm => (hm_lt m hm).1)
  -- Now fold the OR insertion loop!
  have hfold_or : ∀ (L : List (Fin B × ℕ × ℕ)), (∀ m ∈ L, m.2.1 < M ∧ m.2.2 < M) →
      (L.map (fun m => m.2.2)).Nodup →
      (∀ m ∈ L, ∀ i < B, (rc i).testBit m.2.2 = false) →
      ∃ r' : ℕ → ℕ, (∀ i < B, r' i < 2 ^ M) ∧
        L.foldl (fun acc m =>
          let colFlags := (packRadix (2 ^ (M + 1)) B r &&& (ones <<< m.2.1)) >>> m.2.1
          acc ||| (colFlags <<< m.2.2)) (packRadix (2 ^ (M + 1)) B rc) =
          packRadix (2 ^ (M + 1)) B r' ∧
        ∀ i < B, ∀ c < M, (r' i).testBit c =
          match L.find? (fun m => decide (m.2.2 = c)) with
          | some m => (r i).testBit m.2.1
          | none => (rc i).testBit c := by
    intro L hL hnd hclr
    induction L using List.reverseRecOn with
    | nil => exact ⟨rc, hrc_lt, rfl, fun _ _ _ _ => rfl⟩
    | append_singleton xs m ih =>
      have hnd_xs : (xs.map (fun x => x.2.2)).Nodup := by
        rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
      have hm_not_xs : m.2.2 ∉ xs.map (fun x => x.2.2) := by
        rw [List.map_append, List.map_cons, List.map_nil] at hnd
        intro hmem; exact (List.nodup_append.mp hnd).2.2 _ hmem _ List.mem_cons_self rfl
      obtain ⟨r1, hr1_lt, hr1_eq, hr1_bit⟩ := ih (fun x hx => hL x (List.mem_append_left _ hx))
        hnd_xs (fun x hx => hclr x (List.mem_append_left _ hx))
      have hm_lt' := hL m (List.mem_append_right _ List.mem_cons_self)
      let r2 : ℕ → ℕ := fun i => r1 i ||| (if (r i).testBit m.2.1 then 2 ^ m.2.2 else 0)
      refine ⟨r2, fun i hi => Nat.or_lt_two_pow (hr1_lt i hi) (by
        split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) hm_lt'.2; exact Nat.two_pow_pos _]),
        ?_, ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hr1_eq]
        dsimp only
        rw [hcol_and r m.2.1 hr hm_lt'.1, shiftLeft_packMask_eq,
          (packRadix_bitOp r1 (fun i => if (r i).testBit m.2.1 then 2 ^ m.2.2 else 0) hr1_lt
            (fun _ _ => by split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) hm_lt'.2;
              exact Nat.two_pow_pos _])).2.1]
      · intro i hi c hc
        dsimp only [r2]
        rw [Nat.testBit_or, hr1_bit i hi c hc]
        rw [List.find?_append]
        cases hfind : xs.find? (fun x => decide (x.2.2 = c)) with
        | some x =>
          have hx_mem := List.mem_of_find?_eq_some hfind
          have hx_eq : x.2.2 = c := of_decide_eq_true
            (List.find?_some (p := fun y : Fin B × ℕ × ℕ => decide (y.2.2 = c)) hfind)
          have hcm : m.2.2 ≠ c := fun h =>
            hm_not_xs (List.mem_map.mpr ⟨x, hx_mem, hx_eq.trans h.symm⟩)
          have hb0 : (if (r i).testBit m.2.1 = true then 2 ^ m.2.2 else 0).testBit c = false := by
            split_ifs
            · rw [Nat.testBit_two_pow]; exact decide_eq_false hcm
            · exact Nat.zero_testBit c
          rw [hb0, Bool.or_false]; rfl
        | none =>
          dsimp only [Option.or_none, Option.none_or, List.find?_cons]
          by_cases hcm : m.2.2 = c
          · subst hcm
            have hrc0 : (rc i).testBit m.2.2 = false :=
              hclr m (List.mem_append_right _ List.mem_cons_self) i hi
            rw [hrc0, Bool.false_or, decide_eq_true rfl]
            dsimp only
            cases (r i).testBit m.2.1 <;> simp
          · rw [decide_eq_false hcm]
            have hb0 : (if (r i).testBit m.2.1 = true then 2 ^ m.2.2 else 0).testBit c = false := by
              split_ifs
              · rw [Nat.testBit_two_pow]; exact decide_eq_false hcm
              · exact Nat.zero_testBit c
            rw [hb0, Bool.or_false]; rfl
  have hclr_moves : ∀ m ∈ moves, ∀ i < B, (rc i).testBit m.2.2 = false := fun m hm i hi => by
    rw [hrc_bit i hi]
    by_cases hmem : m.2.2 ∈ moves.map (fun x => x.2.1)
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      cases hr_b : (r i).testBit m.2.2
      · rfl
      · exact absurd (hm_disj m hm i hi hr_b) hmem
  obtain ⟨r', hr'_lt, hr'_eq, hr'_bit⟩ := hfold_or moves hm_lt hm_nodup_dst hclr_moves
  refine ⟨r', hr'_lt, ?_, ?_⟩
  · unfold applyColMoves; dsimp only; rw [hrc_eq]; exact hr'_eq
  · intro i hi c hc
    rw [hr'_bit i hi c hc]
    cases moves.find? (fun m => decide (m.2.2 = c)) <;> [exact hrc_bit i hi c; rfl]

/-! ## Section 3: `FusionMaxNode` Structure, Invariant, and `O(1)` Operations -/

/-- Dynamic `O(1)` Word-RAM max-finder node storing up to `B` distinct `(2 * w)`-bit keys. -/
structure FusionMaxNode (B w : ℕ) where
  /-- Active slot indicator. -/ active : Fin B → Bool
  /-- `(2 * w)`-bit keys stored in slots. -/ keys : Fin B → ℕ
  /-- Row bitmask of active slots. -/ activeRows : ℕ
  /-- Dynamic Sidon bit-gathering state. -/ sidon : SidonGatherState B w
  /-- Row bitmask of Sidon-tracked slots. -/ sidonRows : ℕ
  /-- Packed vector of branching bit positions. -/ bitPosVec : ℕ
  /-- Packed care-bit matrix over trie paths. -/ care : ℕ
  /-- Packed branch-direction matrix over trie paths. -/ dir : ℕ
  /-- Offset-to-bit-position incidence matrix. -/ offBitMat : ℕ
  /-- Strict offset-order comparison matrix. -/ ltOffMat : ℕ

/-- Empty `FusionMaxNode B w`. -/
@[expose] def FusionMaxNode.empty (B w : ℕ) : FusionMaxNode B w :=
  ⟨fun _ => false, fun _ => 0, 0, SidonGatherState.empty B w, 0, 0, 0, 0, 0, 0⟩

/-- In the empty node, every slot is inactive. -/
@[simp] theorem FusionMaxNode.empty_active (B w : ℕ) (i : Fin B) :
    (FusionMaxNode.empty B w).active i = false := rfl

/-- In the empty node, every key is `0`. -/
@[simp] theorem FusionMaxNode.empty_keys (B w : ℕ) (i : Fin B) :
    (FusionMaxNode.empty B w).keys i = 0 := rfl

/-- In the empty node, `activeRows = 0`. -/
@[simp] theorem FusionMaxNode.empty_activeRows (B w : ℕ) :
    (FusionMaxNode.empty B w).activeRows = 0 := rfl

/-- Row `i` of `care` (an `M`-bit mask of offsets of branching bits on key `i`'s trie path). -/
@[expose] def expectedCareRow {B w : ℕ} (nd : FusionMaxNode B w) (i : ℕ) : ℕ :=
  if hi : i < B then
    if nd.active ⟨i, hi⟩ = true then
      ∑ u ∈ Finset.univ.filter (fun u : Fin B =>
        nd.sidon.active u = true ∧
          ∃ j : Fin B, nd.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
            highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys j) = nd.sidon.bitPos u),
        2 ^ nd.sidon.offset u
    else 0
  else 0

/-- Formula for `expectedCareRow`. -/
theorem expectedCareRow_eq {B w : ℕ} (nd : FusionMaxNode B w) (i : ℕ) :
    expectedCareRow nd i =
      if hi : i < B then
        if nd.active ⟨i, hi⟩ = true then
          ∑ u ∈ Finset.univ.filter (fun u : Fin B =>
            nd.sidon.active u = true ∧
              ∃ j : Fin B, nd.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
                highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys j) = nd.sidon.bitPos u),
            2 ^ nd.sidon.offset u
        else 0
      else 0 := rfl

/-- Row `i` of `dir` (`care[i]` intersected with bits where `keys i` is `1`). -/
@[expose] def expectedDirRow {B w : ℕ} (nd : FusionMaxNode B w) (i : ℕ) : ℕ :=
  if hi : i < B then
    if nd.active ⟨i, hi⟩ = true then
      ∑ u ∈ Finset.univ.filter (fun u : Fin B =>
        nd.sidon.active u = true ∧
          (nd.keys ⟨i, hi⟩).testBit (nd.sidon.bitPos u) = true ∧
          ∃ j : Fin B, nd.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
            highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys j) = nd.sidon.bitPos u),
        2 ^ nd.sidon.offset u
    else 0
  else 0

/-- Formula for `expectedDirRow`. -/
theorem expectedDirRow_eq {B w : ℕ} (nd : FusionMaxNode B w) (i : ℕ) :
    expectedDirRow nd i =
      if hi : i < B then
        if nd.active ⟨i, hi⟩ = true then
          ∑ u ∈ Finset.univ.filter (fun u : Fin B =>
            nd.sidon.active u = true ∧
              (nd.keys ⟨i, hi⟩).testBit (nd.sidon.bitPos u) = true ∧
              ∃ j : Fin B, nd.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
                highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys j) = nd.sidon.bitPos u),
            2 ^ nd.sidon.offset u
        else 0
      else 0 := rfl

/-- Row `u` of `offBitMat` (`2 ^ (sidon.offset u)` if `u` is active in `sidon`, else `0`). -/
@[expose] def expectedOffBitRow {B w : ℕ} (nd : FusionMaxNode B w) (u : ℕ) : ℕ :=
  if hu : u < B then
    if nd.sidon.active ⟨u, hu⟩ = true then 2 ^ nd.sidon.offset ⟨u, hu⟩ else 0
  else 0

/-- Formula for `expectedOffBitRow`. -/
theorem expectedOffBitRow_eq {B w : ℕ} (nd : FusionMaxNode B w) (u : ℕ) :
    expectedOffBitRow nd u =
      if hu : u < B then
        if nd.sidon.active ⟨u, hu⟩ = true then 2 ^ nd.sidon.offset ⟨u, hu⟩ else 0
      else 0 := rfl

/-- Row `u` of `ltOffMat` (offsets `off_v` of active branching bits `v` with `b_v < b_u`). -/
@[expose] def expectedLtOffRow {B w : ℕ} (nd : FusionMaxNode B w) (u : ℕ) : ℕ :=
  if hu : u < B then
    if nd.sidon.active ⟨u, hu⟩ = true then
      ∑ v ∈ Finset.univ.filter (fun v : Fin B =>
        nd.sidon.active v = true ∧ nd.sidon.bitPos v < nd.sidon.bitPos ⟨u, hu⟩),
        2 ^ nd.sidon.offset v
    else 0
  else 0

/-- Formula for `expectedLtOffRow`. -/
theorem expectedLtOffRow_eq {B w : ℕ} (nd : FusionMaxNode B w) (u : ℕ) :
    expectedLtOffRow nd u =
      if hu : u < B then
        if nd.sidon.active ⟨u, hu⟩ = true then
          ∑ v ∈ Finset.univ.filter (fun v : Fin B =>
            nd.sidon.active v = true ∧ nd.sidon.bitPos v < nd.sidon.bitPos ⟨u, hu⟩),
            2 ^ nd.sidon.offset v
        else 0
      else 0 := rfl

/-- Complete invariant of `FusionMaxNode B w`:
1. Active keys are strictly distinct and `< 2 ^ (2 * w)`.
2. `SidonInv nd.sidon` holds, and `nd.sidon`'s active bit positions are EXACTLY the set of
   pairwise `highestDiff` values among active keys.
3. All six packed words (`activeRows`, `sidonRows`, `bitPosVec`, `care`, `dir`, `offBitMat`,
   `ltOffMat`) match their exact `packRadix (2 ^ (M + 1)) B` representations. -/
@[expose] def FusionMaxNode.Inv {B w : ℕ} (nd : FusionMaxNode B w) : Prop :=
  let M := sidonMod B
  (∀ i : Fin B, nd.active i = true → nd.keys i < 2 ^ (2 * w)) ∧
  (∀ i j : Fin B, nd.active i = true → nd.active j = true → i ≠ j → nd.keys i ≠ nd.keys j) ∧
  SidonInv nd.sidon ∧
  (∀ b : ℕ, (∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.bitPos u = b) ↔
    (∃ i j : Fin B, nd.active i = true ∧ nd.active j = true ∧ i ≠ j ∧
      highestDiff w (nd.keys i) (nd.keys j) = b)) ∧
  nd.activeRows = packMask B M (fun i => if h : i < B then nd.active ⟨i, h⟩ else false) ∧
  nd.sidonRows = packMask B M (fun u => if h : u < B then nd.sidon.active ⟨u, h⟩ else false) ∧
  nd.bitPosVec = packRadix (2 ^ (M + 1)) B
    (fun u => if h : u < B then if nd.sidon.active ⟨u, h⟩ = true then nd.sidon.bitPos ⟨u, h⟩
      else 0 else 0) ∧
  nd.care = packRadix (2 ^ (M + 1)) B (expectedCareRow nd) ∧
  nd.dir = packRadix (2 ^ (M + 1)) B (expectedDirRow nd) ∧
  nd.offBitMat = packRadix (2 ^ (M + 1)) B (expectedOffBitRow nd) ∧
  nd.ltOffMat = packRadix (2 ^ (M + 1)) B (expectedLtOffRow nd)

/-- `O(1)` Word-RAM maximum-key slot query: returns the unique active slot with zero row in
`care ^^^ dir`. -/
@[expose] def FusionMaxNode.findMax {B w : ℕ} (nd : FusionMaxNode B w) : Option (Fin B) :=
  findZeroRowIn w B (sidonMod B) nd.activeRows (nd.care ^^^ nd.dir)

/-- The empty node has no maximum slot. -/
@[simp] theorem FusionMaxNode.findMax_empty (B w : ℕ) :
    (FusionMaxNode.empty B w).findMax = none := by
  unfold FusionMaxNode.findMax; simp

/-- `O(1)` Word-RAM longest-common-prefix leaf locator for key `x < 2 ^ (2 * w)`. -/
@[expose] def FusionMaxNode.locate {B w : ℕ} (nd : FusionMaxNode B w) (x : ℕ) : Option (Fin B) :=
  let M := sidonMod B
  let sketch := nd.sidon.gather x
  let mismatch := (broadcastRow B M sketch ^^^ nd.dir) &&& nd.care
  findZeroRowIn w B M nd.activeRows mismatch

/-- `O(1)` Word-RAM helper: computes the `M`-bit mask of active branching-bit offsets whose bit
position is strictly greater than `d`. -/
@[expose] def FusionMaxNode.gtBitMask {B w : ℕ} (nd : FusionMaxNode B w) (d : ℕ) : ℕ :=
  let M := sidonMod B
  let (_, _, gtRows) := compareBitPosVec B M nd.sidonRows nd.bitPosVec d
  collapseDisjointRows B M (expandRowFlags M gtRows &&& nd.offBitMat)

/-- Formula for `FusionMaxNode.gtBitMask`. -/
theorem FusionMaxNode.gtBitMask_eq {B w : ℕ} (nd : FusionMaxNode B w) (d : ℕ) :
    nd.gtBitMask d =
      let M := sidonMod B
      let (_, _, gtRows) := compareBitPosVec B M nd.sidonRows nd.bitPosVec d
      collapseDisjointRows B M (expandRowFlags M gtRows &&& nd.offBitMat) := rfl

/-- `O(1)` Word-RAM helper: computes the packed `0/1` row-flag word (stride `M + 1`) of all active
keys whose `(care, dir)` rows match `refCare, refDir` on the offset mask `mask`. -/
@[expose] def FusionMaxNode.subRowsMask {B w : ℕ} (nd : FusionMaxNode B w)
    (refCare refDir mask : ℕ) : ℕ :=
  let M := sidonMod B
  let bc := broadcastRow B M (refCare &&& mask)
  let bd := broadcastRow B M (refDir &&& mask)
  let bm := broadcastRow B M mask
  let diff := (((nd.care &&& bm) ^^^ bc) ||| ((nd.dir &&& bm) ^^^ bd))
  let nz := packedNonzeroMask B M diff
  nd.activeRows &&& (nd.activeRows ^^^ nz)

/-- Formula for `FusionMaxNode.subRowsMask`. -/
theorem FusionMaxNode.subRowsMask_eq {B w : ℕ} (nd : FusionMaxNode B w)
    (refCare refDir mask : ℕ) :
    nd.subRowsMask refCare refDir mask =
      let M := sidonMod B
      let bc := broadcastRow B M (refCare &&& mask)
      let bd := broadcastRow B M (refDir &&& mask)
      let bm := broadcastRow B M mask
      let diff := (((nd.care &&& bm) ^^^ bc) ||| ((nd.dir &&& bm) ^^^ bd))
      let nz := packedNonzeroMask B M diff
      nd.activeRows &&& (nd.activeRows ^^^ nz) := rfl

/-! ## Section 4: Correctness of `empty`, `findMax`, and `locate` -/

theorem FusionMaxNode.inv_empty (B w : ℕ) : (FusionMaxNode.empty B w).Inv := by
  unfold FusionMaxNode.Inv FusionMaxNode.empty
  refine ⟨by simp, by simp, sidonInv_empty B w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; simp
  · simp
  · simp
  · simp [packRadix]
  · simp [packRadix, expectedCareRow]
  · simp [packRadix, expectedDirRow]
  · simp [packRadix, expectedOffBitRow]
  · simp [packRadix, expectedLtOffRow]

theorem sidon_offset_inj {B w : ℕ} {st : SidonGatherState B w} (hinv : SidonInv st) :
    Set.InjOn st.offset
      ((Finset.univ.filter fun u : Fin B => st.active u = true) : Set (Fin B)) := by
  intro a ha b hb heq
  by_contra hne
  have h1 := (hinv.2.2.2.2.1 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne).1
  rw [heq, zmodDiff_self (sidonMod_pos B)] at h1; omega

theorem sum_two_pow_offset_lt {B w : ℕ} {st : SidonGatherState B w} (hinv : SidonInv st)
    (S : Finset (Fin B)) (hS : ∀ u ∈ S, st.active u = true) :
    ∑ u ∈ S, 2 ^ st.offset u < 2 ^ sidonMod B := by
  have hinj : Set.InjOn st.offset (S : Set (Fin B)) := fun a ha b hb heq =>
    sidon_offset_inj hinv (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hS a ha⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hS b hb⟩) heq
  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj]
  have hsub : S.image st.offset ⊆ Finset.range (sidonMod B) := fun e he => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_range.mpr (hinv.1 u (hS u hu)).2
  calc ∑ e ∈ S.image st.offset, 2 ^ e
      ≤ ∑ e ∈ Finset.range (sidonMod B), 2 ^ e := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ sidonMod B - 1 := geomSum_two _
    _ < 2 ^ sidonMod B := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

theorem expectedCareRow_lt {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv) (i : ℕ) :
    expectedCareRow nd i < 2 ^ sidonMod B := by
  unfold expectedCareRow
  split_ifs
  · exact sum_two_pow_offset_lt hinv.2.2.1 _ fun u hu => (Finset.mem_filter.mp hu).2.1
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem expectedDirRow_lt {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv) (i : ℕ) :
    expectedDirRow nd i < 2 ^ sidonMod B := by
  unfold expectedDirRow
  split_ifs
  · exact sum_two_pow_offset_lt hinv.2.2.1 _ fun u hu => (Finset.mem_filter.mp hu).2.1
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem expectedCareRow_testBit {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {i : Fin B} (hi : nd.active i = true) (c : ℕ) :
    (expectedCareRow nd i.val).testBit c =
      decide (∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
        ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
          highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) := by
  unfold expectedCareRow
  simp only [i.isLt, ↓reduceDIte, hi, ↓reduceIte]
  let S := Finset.univ.filter (fun u : Fin B =>
    nd.sidon.active u = true ∧
      ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
        highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u)
  have hinj : Set.InjOn nd.sidon.offset (S : Set (Fin B)) := fun a ha b hb heq =>
    sidon_offset_inj hinv.2.2.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) heq
  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, ⟨hu, hj⟩, heq⟩ => ⟨u, hu, heq, hj⟩, fun ⟨u, hu, heq, hj⟩ => ⟨u, ⟨hu, hj⟩, heq⟩⟩

theorem expectedDirRow_testBit {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {i : Fin B} (hi : nd.active i = true) (c : ℕ) :
    (expectedDirRow nd i.val).testBit c =
      decide (∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
        (nd.keys i).testBit (nd.sidon.bitPos u) = true ∧
        ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
          highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) := by
  unfold expectedDirRow
  simp only [i.isLt, ↓reduceDIte, hi, ↓reduceIte]
  let S := Finset.univ.filter (fun u : Fin B =>
    nd.sidon.active u = true ∧
      (nd.keys i).testBit (nd.sidon.bitPos u) = true ∧
      ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
        highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u)
  have hinj : Set.InjOn nd.sidon.offset (S : Set (Fin B)) := fun a ha b hb heq =>
    sidon_offset_inj hinv.2.2.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) heq
  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, ⟨hu, hbit, hj⟩, heq⟩ => ⟨u, hu, heq, hbit, hj⟩,
    fun ⟨u, hu, heq, hbit, hj⟩ => ⟨u, ⟨hu, hbit, hj⟩, heq⟩⟩

/-- Exact specification of `FusionMaxNode.findMax`: returns `none` iff no slot is active, and
otherwise returns the unique active slot maximizing `nd.keys`. -/
theorem FusionMaxNode.findMax_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {nd : FusionMaxNode B w} (hinv : nd.Inv) :
    match nd.findMax with
    | none => ∀ i : Fin B, nd.active i = false
    | some i₀ =>
      nd.active i₀ = true ∧ ∀ j : Fin B, nd.active j = true → nd.keys j ≤ nd.keys i₀ := by
  let M := sidonMod B
  have hM : 1 ≤ M := sidonMod_pos B
  have hfit : (M + 1) * B ≤ w := by
    dsimp only [M]; have := sidon_mat_fits hB hw; rw [Nat.mul_comm]; omega
  have ⟨hbd, hdist, hsid, hbits, hactR, _, _, hcare, hdir, _, _⟩ := hinv
  unfold FusionMaxNode.findMax
  rw [hactR, hcare, hdir, (packRadix_bitOp (expectedCareRow nd) (expectedDirRow nd)
    (fun i _ => expectedCareRow_lt hinv i) (fun i _ => expectedDirRow_lt hinv i)).2.2]
  have hspec := findZeroRowIn_spec hM hfit
    (fun i => if h : i < B then nd.active ⟨i, h⟩ else false)
    (fun i => expectedCareRow nd i ^^^ expectedDirRow nd i)
    (fun i _ => Nat.xor_lt_two_pow (expectedCareRow_lt hinv i) (expectedDirRow_lt hinv i))
  -- Characterize when row `i` of `care ^^^ dir` is zero!
  have hrow_zero : ∀ i : Fin B, nd.active i = true →
      (expectedCareRow nd i.val ^^^ expectedDirRow nd i.val = 0 ↔
        ∀ j : Fin B, nd.active j = true → nd.keys j ≤ nd.keys i) := by
    intro i hi
    constructor
    · intro h0 j hj
      by_cases hij : j = i
      · subst hij; exact le_rfl
      · have hne : nd.keys i ≠ nd.keys j := hdist i j hi hj (Ne.symm hij)
        obtain ⟨u, hu_act, hu_bp⟩ := (hbits (highestDiff w (nd.keys i) (nd.keys j))).mpr
          ⟨i, j, hi, hj, Ne.symm hij, rfl⟩
        have hb := congrArg (fun n => n.testBit (nd.sidon.offset u)) h0
        rw [Nat.testBit_xor, Nat.zero_testBit, expectedCareRow_testBit hinv hi,
          expectedDirRow_testBit hinv hi] at hb
        have hc_t : decide (∃ u', nd.sidon.active u' = true ∧
            nd.sidon.offset u' = nd.sidon.offset u ∧
            ∃ j', nd.active j' = true ∧ j' ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j') = nd.sidon.bitPos u') = true :=
          decide_eq_true ⟨u, hu_act, rfl, j, hj, hij, hu_bp.symm⟩
        rw [hc_t, Bool.true_xor, Bool.not_eq_false'] at hb
        obtain ⟨u', hu'_act, hu'_off, hu'_bit, _⟩ := of_decide_eq_true hb
        have hu'_eq : u' = u := sidon_offset_inj hsid
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'_act⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_act⟩) hu'_off
        subst hu'_eq
        rw [hu_bp] at hu'_bit
        have hlt_bit : (nd.keys j).testBit (highestDiff w (nd.keys j) (nd.keys i)) = false ∧
            (nd.keys i).testBit (highestDiff w (nd.keys j) (nd.keys i)) = true := by
          rw [highestDiff_comm w (nd.keys j) (nd.keys i)]
          have hne_b := highestDiff_testBit_ne (hbd i hi) (hbd j hj) hne
          refine ⟨?_, hu'_bit⟩
          cases hjb : (nd.keys j).testBit (highestDiff w (nd.keys i) (nd.keys j))
          · rfl
          · exact absurd (hu'_bit.trans hjb.symm) hne_b
        exact le_of_lt ((lt_iff_testBit_highestDiff (hbd j hj) (hbd i hi) hne.symm).mpr hlt_bit)
    · intro hmax
      refine Nat.eq_of_testBit_eq fun c => ?_
      rw [Nat.testBit_xor, Nat.zero_testBit, expectedCareRow_testBit hinv hi,
        expectedDirRow_testBit hinv hi]
      by_cases hex : ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
          ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
            highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u
      · obtain ⟨u, hu_act, hu_off, j, hj, hij, hbp⟩ := hex
        have hle := hmax j hj
        have hne : nd.keys j ≠ nd.keys i := hdist j i hj hi hij
        have hlt : nd.keys j < nd.keys i := lt_of_le_of_ne hle hne
        have hbit_i : (nd.keys i).testBit (nd.sidon.bitPos u) = true := by
          rw [← hbp, highestDiff_comm w (nd.keys i) (nd.keys j)]
          exact ((lt_iff_testBit_highestDiff (hbd j hj) (hbd i hi) hne).mp hlt).2
        have ht1 : decide (∃ u, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
            ∃ j, nd.active j = true ∧ j ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) = true :=
          decide_eq_true ⟨u, hu_act, hu_off, j, hj, hij, hbp⟩
        have ht2 : decide (∃ u, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
            (nd.keys i).testBit (nd.sidon.bitPos u) = true ∧
            ∃ j, nd.active j = true ∧ j ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) = true :=
          decide_eq_true ⟨u, hu_act, hu_off, hbit_i, j, hj, hij, hbp⟩
        rw [ht1, ht2]; rfl
      · have hf1 : decide (∃ u, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
            ∃ j, nd.active j = true ∧ j ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) = false :=
          decide_eq_false hex
        have hf2 : decide (∃ u, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
            (nd.keys i).testBit (nd.sidon.bitPos u) = true ∧
            ∃ j, nd.active j = true ∧ j ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) = false :=
          decide_eq_false fun ⟨u, hu, ho, _, hj⟩ => hex ⟨u, hu, ho, hj⟩
        rw [hf1, hf2]; rfl
  cases hres : findZeroRowIn w B M
      (packMask B M (fun i => if h : i < B then nd.active ⟨i, h⟩ else false))
      (packRadix (2 ^ (M + 1)) B (fun i => expectedCareRow nd i ^^^ expectedDirRow nd i)) with
  | none =>
    rw [hres] at hspec
    intro i
    by_contra hne
    have hi : nd.active i = true := Bool.eq_true_of_not_eq_false hne
    let A := Finset.univ.filter fun j : Fin B => nd.active j = true
    have hA_ne : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨m, hmA, hmax⟩ := Finset.exists_max_image A nd.keys hA_ne
    have hm_act : nd.active m = true := (Finset.mem_filter.mp hmA).2
    have hm_all : ∀ j : Fin B, nd.active j = true → nd.keys j ≤ nd.keys m := fun j hj =>
      hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have h0 := (hrow_zero m hm_act).mpr hm_all
    exact hspec m (by simp [m.isLt, hm_act]) h0
  | some i₀ =>
    rw [hres] at hspec
    have hi₀ : nd.active i₀ = true := by simpa [i₀.isLt] using hspec.1
    exact ⟨hi₀, (hrow_zero i₀ hi₀).mp hspec.2⟩

/-- Exact specification of `FusionMaxNode.locate`: returns `none` iff no slot is active;
otherwise returns the unique active leaf `iWalk` agreeing with `x` at every branching bit on
`iWalk`'s trie path (hence achieving the longest common prefix with `x`). -/
theorem FusionMaxNode.locate_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {nd : FusionMaxNode B w} (hinv : nd.Inv) {x : ℕ} (hx : x < 2 ^ (2 * w))
    (hfresh : ∀ i : Fin B, nd.active i = true → nd.keys i ≠ x) :
    match nd.locate x with
    | none => ∀ i : Fin B, nd.active i = false
    | some iWalk =>
      nd.active iWalk = true ∧
      (∀ u : Fin B, nd.sidon.active u = true →
        (∃ j : Fin B, nd.active j = true ∧ j ≠ iWalk ∧
          highestDiff w (nd.keys iWalk) (nd.keys j) = nd.sidon.bitPos u) →
        x.testBit (nd.sidon.bitPos u) = (nd.keys iWalk).testBit (nd.sidon.bitPos u)) ∧
      (∀ j : Fin B, nd.active j = true →
        highestDiff w x (nd.keys iWalk) ≤ highestDiff w x (nd.keys j)) := by
  let M := sidonMod B
  have hM : 1 ≤ M := sidonMod_pos B
  have hfit : (M + 1) * B ≤ w := by
    dsimp only [M]; have := sidon_mat_fits hB hw; rw [Nat.mul_comm]; omega
  have ⟨hbd, hdist, hsid, hbits, hactR, _, _, hcare, hdir, _, _⟩ := hinv
  have hsk_lt : nd.sidon.gather x < 2 ^ M := by
    rw [SidonGatherState.gather_eq]
    have hdiag_lt : nd.sidon.diagMask < 2 ^ M := by
      rw [hsid.2.2.2.2.2.2.2.2.1]
      exact sum_two_pow_offset_lt hsid _ fun u hu => (Finset.mem_filter.mp hu).2
    exact Nat.and_le_right.trans_lt hdiag_lt
  unfold FusionMaxNode.locate
  dsimp only
  rw [hactR, broadcastRow_eq, hcare, hdir,
    (packRadix_bitOp (fun _ => nd.sidon.gather x) (expectedDirRow nd)
      (fun _ _ => hsk_lt) (fun i _ => expectedDirRow_lt hinv i)).2.2,
    (packRadix_bitOp (fun i => nd.sidon.gather x ^^^ expectedDirRow nd i) (expectedCareRow nd)
      (fun i _ => Nat.xor_lt_two_pow hsk_lt (expectedDirRow_lt hinv i))
      (fun i _ => expectedCareRow_lt hinv i)).1]
  have hspec := findZeroRowIn_spec hM hfit
    (fun i => if h : i < B then nd.active ⟨i, h⟩ else false)
    (fun i => (nd.sidon.gather x ^^^ expectedDirRow nd i) &&& expectedCareRow nd i)
    (fun i _ => Nat.and_le_right.trans_lt (expectedCareRow_lt hinv i))
  have hrow_zero : ∀ i : Fin B, nd.active i = true →
      (((nd.sidon.gather x ^^^ expectedDirRow nd i.val) &&& expectedCareRow nd i.val = 0) ↔
        ∀ u : Fin B, nd.sidon.active u = true →
          (∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
            highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) →
          x.testBit (nd.sidon.bitPos u) = (nd.keys i).testBit (nd.sidon.bitPos u)) := by
    intro i hi
    constructor
    · intro h0 u hu hj
      have hb := congrArg (fun n => n.testBit (nd.sidon.offset u)) h0
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
        gather_testBit hB hsid hu x, expectedCareRow_testBit hinv hi,
        expectedDirRow_testBit hinv hi] at hb
      have hc_t : decide (∃ u', nd.sidon.active u' = true ∧
          nd.sidon.offset u' = nd.sidon.offset u ∧
          ∃ j', nd.active j' = true ∧ j' ≠ i ∧
            highestDiff w (nd.keys i) (nd.keys j') = nd.sidon.bitPos u') = true :=
        decide_eq_true ⟨u, hu, rfl, hj⟩
      have hd_eq : decide (∃ u', nd.sidon.active u' = true ∧
          nd.sidon.offset u' = nd.sidon.offset u ∧
          (nd.keys i).testBit (nd.sidon.bitPos u') = true ∧
          ∃ j', nd.active j' = true ∧ j' ≠ i ∧
            highestDiff w (nd.keys i) (nd.keys j') = nd.sidon.bitPos u') =
          (nd.keys i).testBit (nd.sidon.bitPos u) := by
        refine Bool.eq_iff_iff.mpr ?_
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨u', hu', hoff', hbit', _⟩
          have heq := sidon_offset_inj hsid
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hoff'
          subst heq; exact hbit'
        · intro hbit; exact ⟨u, hu, rfl, hbit, hj⟩
      rw [hc_t, hd_eq, Bool.and_true] at hb
      cases hx' : x.testBit (nd.sidon.bitPos u) <;>
        cases hk' : (nd.keys i).testBit (nd.sidon.bitPos u) <;> simp_all
    · intro hagree
      refine Nat.eq_of_testBit_eq fun c => ?_
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
        expectedCareRow_testBit hinv hi, expectedDirRow_testBit hinv hi]
      by_cases hex : ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
          ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
            highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u
      · obtain ⟨u, hu, rfl, hj⟩ := hex
        have hc_t : decide (∃ u', nd.sidon.active u' = true ∧
            nd.sidon.offset u' = nd.sidon.offset u ∧
            ∃ j', nd.active j' = true ∧ j' ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j') = nd.sidon.bitPos u') = true :=
          decide_eq_true ⟨u, hu, rfl, hj⟩
        have hd_eq : decide (∃ u', nd.sidon.active u' = true ∧
            nd.sidon.offset u' = nd.sidon.offset u ∧
            (nd.keys i).testBit (nd.sidon.bitPos u') = true ∧
            ∃ j', nd.active j' = true ∧ j' ≠ i ∧
              highestDiff w (nd.keys i) (nd.keys j') = nd.sidon.bitPos u') =
            (nd.keys i).testBit (nd.sidon.bitPos u) := by
          refine Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨u', hu', hoff', hbit', _⟩
            have heq := sidon_offset_inj hsid
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hoff'
            subst heq; exact hbit'
          · intro hbit; exact ⟨u, hu, rfl, hbit, hj⟩
        rw [gather_testBit hB hsid hu x, hc_t, hd_eq, hagree u hu hj, Bool.xor_self]; rfl
      · rw [decide_eq_false hex, Bool.and_false]
  -- Existence of an active leaf agreeing with `x` on every branching bit on its trie path.
  have hexists_walk : ∀ (S : Finset (Fin B)), S.Nonempty →
      (∀ i ∈ S, nd.active i = true) →
      ∃ i ∈ S, ∀ j ∈ S, j ≠ i →
        x.testBit (highestDiff w (nd.keys i) (nd.keys j)) =
          (nd.keys i).testBit (highestDiff w (nd.keys i) (nd.keys j)) := by
    intro S hS hSact
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      let D := ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image
        fun p => highestDiff w (nd.keys p.1) (nd.keys p.2)
      by_cases hD : D.Nonempty
      · set dmax := D.max' hD
        have hdmax_le : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
            highestDiff w (nd.keys a) (nd.keys b) ≤ dmax := fun a ha b hb hne =>
          Finset.le_max' D _ (Finset.mem_image.mpr
            ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩, rfl⟩)
        obtain ⟨⟨a0, b0⟩, hab0_m, hab0_eq⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
        simp only [Finset.mem_filter, Finset.mem_product] at hab0_m
        have hne_b0 := highestDiff_testBit_ne (hbd a0 (hSact a0 hab0_m.1.1))
          (hbd b0 (hSact b0 hab0_m.1.2)) (hdist a0 b0 (hSact a0 hab0_m.1.1)
            (hSact b0 hab0_m.1.2) hab0_m.2)
        rw [hab0_eq] at hne_b0
        change (nd.keys a0).testBit dmax ≠ (nd.keys b0).testBit dmax at hne_b0
        let bx := x.testBit dmax
        let Ssame := S.filter fun a => (nd.keys a).testBit dmax = bx
        let Sopp := S.filter fun a => (nd.keys a).testBit dmax ≠ bx
        have hSsame_ne : Ssame.Nonempty := by
          by_cases ha : (nd.keys a0).testBit dmax = bx
          · exact ⟨a0, Finset.mem_filter.mpr ⟨hab0_m.1.1, ha⟩⟩
          · refine ⟨b0, Finset.mem_filter.mpr ⟨hab0_m.1.2, ?_⟩⟩
            cases ha' : (nd.keys a0).testBit dmax <;> cases hb' : (nd.keys b0).testBit dmax <;>
              cases hbx : bx <;> simp_all
        have hSopp_ne : Sopp.Nonempty := by
          by_cases ha : (nd.keys a0).testBit dmax ≠ bx
          · exact ⟨a0, Finset.mem_filter.mpr ⟨hab0_m.1.1, ha⟩⟩
          · refine ⟨b0, Finset.mem_filter.mpr ⟨hab0_m.1.2, ?_⟩⟩
            cases ha' : (nd.keys a0).testBit dmax <;> cases hb' : (nd.keys b0).testBit dmax <;>
              cases hbx : bx <;> simp_all
        have hlt_card : Ssame.card < n := by
          obtain ⟨o, ho⟩ := hSopp_ne
          have hoS := (Finset.mem_filter.mp ho).1
          have hoNot : o ∉ Ssame := fun h => (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp h).2
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => hoNot (heq ▸ hoS)⟩)
        obtain ⟨i, hi_same, hi_ih⟩ := ih Ssame.card hlt_card Ssame hSsame_ne
          (fun a ha => hSact a (Finset.mem_filter.mp ha).1) rfl
        have hiS : i ∈ S := (Finset.mem_filter.mp hi_same).1
        have hi_bit : (nd.keys i).testBit dmax = bx := (Finset.mem_filter.mp hi_same).2
        refine ⟨i, hiS, fun j hj hji => ?_⟩
        by_cases hj_same : (nd.keys j).testBit dmax = bx
        · exact hi_ih j (Finset.mem_filter.mpr ⟨hj, hj_same⟩) hji
        · have hne_ij_b : (nd.keys i).testBit dmax ≠ (nd.keys j).testBit dmax := by
            rw [hi_bit]; exact Ne.symm hj_same
          have heq_dmax : highestDiff w (nd.keys i) (nd.keys j) = dmax := by
            refine highestDiff_eq_of_testBit_ne (hbd i (hSact i hiS)) (hbd j (hSact j hj))
              hne_ij_b fun k hk => ?_
            exact highestDiff_testBit_eq_of_gt (hbd i (hSact i hiS)) (hbd j (hSact j hj))
              (hdist i j (hSact i hiS) (hSact j hj) hji.symm)
              (lt_of_le_of_lt (hdmax_le i hiS j hj hji.symm) hk)
          rw [heq_dmax, hi_bit]
      · obtain ⟨i, hiS⟩ := hS
        refine ⟨i, hiS, fun j hj hji => ?_⟩
        exact absurd ⟨highestDiff w (nd.keys i) (nd.keys j), Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiS, hj⟩, hji.symm⟩, rfl⟩⟩ hD
  -- Every agreeing active leaf achieves the minimum `highestDiff` with `x` (LCP maximality).
  have hagree_lcp : ∀ i : Fin B, nd.active i = true →
      (∀ u : Fin B, nd.sidon.active u = true →
        (∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
          highestDiff w (nd.keys i) (nd.keys j) = nd.sidon.bitPos u) →
        x.testBit (nd.sidon.bitPos u) = (nd.keys i).testBit (nd.sidon.bitPos u)) →
      ∀ j : Fin B, nd.active j = true →
        highestDiff w x (nd.keys i) ≤ highestDiff w x (nd.keys j) := by
    intro i hi hagree j hj
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · set dij := highestDiff w (nd.keys i) (nd.keys j)
      set dxi := highestDiff w x (nd.keys i)
      obtain ⟨u, hu_act, hu_bp⟩ := (hbits dij).mpr ⟨i, j, hi, hj, Ne.symm hji, rfl⟩
      have hxeq_d : x.testBit dij = (nd.keys i).testBit dij := by
        rw [← hu_bp]; exact hagree u hu_act ⟨j, hj, hji, hu_bp.symm⟩
      have hne_ij_d := highestDiff_testBit_ne (hbd i hi) (hbd j hj) (hdist i j hi hj (Ne.symm hji))
      have hne_xj_d : x.testBit dij ≠ (nd.keys j).testBit dij := by
        rw [hxeq_d]; exact hne_ij_d
      have hne_xi_d := highestDiff_testBit_ne hx (hbd i hi) (hfresh i hi).symm
      have hd_ne : dxi ≠ dij := fun h => by
        rw [← h] at hxeq_d; exact hne_xi_d hxeq_d
      rcases lt_or_gt_of_ne hd_ne with hlt | hgt
      · have hle_xj : dij ≤ highestDiff w x (nd.keys j) := by
          by_contra hlt2
          exact hne_xj_d (highestDiff_testBit_eq_of_gt hx (hbd j hj) (hfresh j hj).symm (by omega))
        omega
      · have heq := highestDiff_ultrametric_gt hx (hbd i hi) (hbd j hj) (hfresh i hi).symm
          (hdist i j hi hj (Ne.symm hji)) hgt
        omega
  cases hres : findZeroRowIn w B M
      (packMask B M (fun i => if h : i < B then nd.active ⟨i, h⟩ else false))
      (packRadix (2 ^ (M + 1)) B
        (fun i => (nd.sidon.gather x ^^^ expectedDirRow nd i) &&& expectedCareRow nd i)) with
  | none =>
    rw [hres] at hspec
    intro i
    by_contra hne
    have hi : nd.active i = true := Bool.eq_true_of_not_eq_false hne
    let A := Finset.univ.filter fun j : Fin B => nd.active j = true
    obtain ⟨m, hmA, hm_walk⟩ := hexists_walk A
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ (fun a ha => (Finset.mem_filter.mp ha).2)
    have hm_act : nd.active m = true := (Finset.mem_filter.mp hmA).2
    have h0 : (nd.sidon.gather x ^^^ expectedDirRow nd m.val) &&& expectedCareRow nd m.val = 0 := by
      refine (hrow_zero m hm_act).mpr fun u _ ⟨j, hj, hjm, hbp⟩ => ?_
      rw [← hbp]
      exact hm_walk j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hjm
    exact hspec m (by simp [m.isLt, hm_act]) h0
  | some iWalk =>
    rw [hres] at hspec
    have hiW : nd.active iWalk = true := by simpa [iWalk.isLt] using hspec.1
    have hagree := (hrow_zero iWalk hiW).mp hspec.2
    exact ⟨hiW, hagree, hagree_lcp iWalk hiW hagree⟩

end Papers.arxiv_1803_09675
