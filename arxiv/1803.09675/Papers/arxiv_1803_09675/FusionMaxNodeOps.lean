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

public import Papers.arxiv_1803_09675.FusionMaxNodeInsert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of Dynamic `FusionMaxNode.delete` and Non-Vacuity Witness

This module proves exact operational semantics and full invariant preservation for `O(1)` Word-RAM
deletion from `FusionMaxNode B w`, together with a concrete non-degenerate instantiation witness
(`B = 2`, `w = 262144`).

## Main results

* `FusionMaxNode.delete_active`, `FusionMaxNode.delete_keys`, `FusionMaxNode.delete_inv`:
  full correctness and invariant preservation for `O(1)` dynamic deletion.
* `fusionMaxNode_nonvacuity_witness`: concrete non-degenerate witness exercising `insert`,
  `findMax`, and `delete` on `B = 2`, `w = 262144`.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 3: `FusionMaxNode.delete` and Invariant Preservation -/

/-- `O(1)` Word-RAM deletion of an active `slot : Fin B`. -/
@[expose] def FusionMaxNode.delete {B w : ℕ} (nd : FusionMaxNode B w)
    (slot : Fin B) : FusionMaxNode B w :=
  if nd.active slot = false then nd
  else
    let M := sidonMod B
    let act' := Function.update nd.active slot false
    let actRows' := nd.activeRows - (1 <<< (slot.val * (M + 1)))
    let slotCare := getRow M nd.care slot.val
    let slotDir := getRow M nd.dir slot.val
    let careNoSlot := nd.care - slotCare * 2 ^ (slot.val * (M + 1))
    let dirNoSlot := nd.dir - slotDir * 2 ^ (slot.val * (M + 1))
    if actRows' = 0 then FusionMaxNode.empty B w
    else
      -- Find active branching bits `u` on `slot`'s path (`care[slot, u] = 1`).
      let onPathMat := nd.offBitMat &&& broadcastRow B M slotCare
      let onPathRows := packedNonzeroMask B M onPathMat
      -- Unique parent `uP`: row in `onPathRows` with zero `ltOffMat &&& broadcastRow slotCare`!
      match findZeroRowIn w B M onPathRows (nd.ltOffMat &&& broadcastRow B M slotCare) with
      | none =>
        { nd with active := act', activeRows := actRows', care := careNoSlot, dir := dirNoSlot }
      | some uP =>
        let bp := nd.sidon.bitPos uP
        let op := nd.sidon.offset uP
        let gtM := nd.gtBitMask bp
        let sibRows := nd.subRowsMask slotCare slotDir gtM &&& actRows'
        let care' := careNoSlot &&& (careNoSlot ^^^ (sibRows <<< op))
        let dir' := dirNoSlot &&& (dirNoSlot ^^^ (sibRows <<< op))
        let colMask := queryMultiplier M B <<< op
        if (care' &&& colMask) = 0 then
          let sidon' := nd.sidon.delBit uP
          let sidonRows' := nd.sidonRows - (1 <<< (uP.val * (M + 1)))
          let bp' := nd.bitPosVec - bp * 2 ^ (uP.val * (M + 1))
          let offMat' := nd.offBitMat - 2 ^ op * 2 ^ (uP.val * (M + 1))
          let ltRowU := getRow M nd.ltOffMat uP.val
          let ltNoRow := nd.ltOffMat - ltRowU * 2 ^ (uP.val * (M + 1))
          let ltMat' := ltNoRow &&& (ltNoRow ^^^ colMask)
          { active := act'
            keys := nd.keys
            activeRows := actRows'
            sidon := sidon'
            sidonRows := sidonRows'
            bitPosVec := bp'
            care := care'
            dir := dir'
            offBitMat := offMat'
            ltOffMat := ltMat' }
        else
          { nd with active := act', activeRows := actRows', care := care', dir := dir' }

theorem FusionMaxNode.delete_active {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    (slot : Fin B) (i : Fin B) :
    (nd.delete slot).active i = if i = slot then false else nd.active i := by
  unfold FusionMaxNode.delete
  by_cases hact : nd.active slot = false
  · simp only [hact, ↓reduceIte]
    by_cases his : i = slot
    · subst his; simp [hact]
    · simp [his]
  · have hslot : nd.active slot = true := Bool.eq_true_of_not_eq_false hact
    rw [ite_eq_right_iff.mpr (fun h => absurd h hact)]
    dsimp only
    have hactR' : nd.activeRows - (1 <<< (slot.val * (sidonMod B + 1))) =
        packMask B (sidonMod B) (fun j => if h : j < B then
          Function.update nd.active slot false ⟨j, h⟩ else false) := by
      rw [hinv.2.2.2.2.1, packMask_sub_unit_row _ slot (by simp [slot.isLt, hslot])]
      refine packMask_congr fun j hj => ?_
      simp only [hj, ↓reduceDIte]
      by_cases hjs : j = slot.val
      · simp [hjs]
      · have hfin : (⟨j, hj⟩ : Fin B) ≠ slot := fun h => hjs (congrArg Fin.val h); simp [hjs, hfin]
    by_cases h0 : nd.activeRows - (1 <<< (slot.val * (sidonMod B + 1))) = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
      simp only [FusionMaxNode.empty_active]
      by_cases his : i = slot
      · simp [his]
      · simp only [his, ↓reduceIte]
        by_contra hne
        have hi : nd.active i = true := Bool.eq_true_of_not_eq_false (Ne.symm hne)
        have hb := congrArg (fun n => n.testBit ((sidonMod B + 1) * i.val)) (hactR'.symm.trans h0)
        rw [packMask_testBit, Nat.zero_testBit] at hb
        have hcond : (sidonMod B + 1) * i.val < (sidonMod B + 1) * B ∧
            (sidonMod B + 1) * i.val % (sidonMod B + 1) = 0 :=
          ⟨Nat.mul_lt_mul_of_pos_left i.isLt (Nat.succ_pos _), Nat.mul_mod_right _ _⟩
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte,
          Nat.mul_div_right _ (Nat.succ_pos _), i.isLt, ↓reduceDIte,
          Function.update_of_ne his, hi] at hb
        exact Bool.noConfusion hb
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
      cases findZeroRowIn w B (sidonMod B) _ _ with
      | none => by_cases his : i = slot <;> simp [his]
      | some uP => dsimp only; split <;> (by_cases his : i = slot <;> simp [his])

theorem FusionMaxNode.delete_keys {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    (slot : Fin B) {i : Fin B} (hi : (nd.delete slot).active i = true) :
    (nd.delete slot).keys i = nd.keys i := by
  have hact_eq := FusionMaxNode.delete_active hinv slot i
  rw [hi] at hact_eq
  have his : i ≠ slot := fun h => by subst h; simp at hact_eq
  have hi_old : nd.active i = true := by simpa [his] using hact_eq.symm
  unfold FusionMaxNode.delete
  by_cases hact : nd.active slot = false
  · simp [hact]
  · have hslot : nd.active slot = true := Bool.eq_true_of_not_eq_false hact
    rw [ite_eq_right_iff.mpr (fun h => absurd h hact)]
    dsimp only
    have hne0 : nd.activeRows - (1 <<< (slot.val * (sidonMod B + 1))) ≠ 0 := by
      intro h0
      have hactR' : nd.activeRows - (1 <<< (slot.val * (sidonMod B + 1))) =
          packMask B (sidonMod B) (fun j => if h : j < B then
            Function.update nd.active slot false ⟨j, h⟩ else false) := by
        rw [hinv.2.2.2.2.1, packMask_sub_unit_row _ slot (by simp [slot.isLt, hslot])]
        refine packMask_congr fun j hj => ?_
        simp only [hj, ↓reduceDIte]
        by_cases hjs : j = slot.val
        · simp [hjs]
        · have hfin : (⟨j, hj⟩ : Fin B) ≠ slot := fun h => hjs (congrArg Fin.val h)
          simp [hjs, hfin]
      have hb := congrArg (fun n => n.testBit ((sidonMod B + 1) * i.val)) (hactR'.symm.trans h0)
      rw [packMask_testBit, Nat.zero_testBit] at hb
      have hcond : (sidonMod B + 1) * i.val < (sidonMod B + 1) * B ∧
          (sidonMod B + 1) * i.val % (sidonMod B + 1) = 0 :=
        ⟨Nat.mul_lt_mul_of_pos_left i.isLt (Nat.succ_pos _), Nat.mul_mod_right _ _⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte,
        Nat.mul_div_right _ (Nat.succ_pos _), i.isLt, ↓reduceDIte,
        Function.update_of_ne his, hi_old] at hb
      exact Bool.noConfusion hb
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)]
    cases findZeroRowIn w B (sidonMod B) _ _ with
    | none => rfl
    | some uP => dsimp only; split_ifs <;> rfl

/-- Full invariant preservation for `O(1)` Word-RAM deletion from `FusionMaxNode B w`. -/
theorem FusionMaxNode.delete_inv {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (hbw : 2 * w < 2 ^ sidonMod B) {nd : FusionMaxNode B w} (hinv : nd.Inv) (slot : Fin B) :
    (nd.delete slot).Inv := by
  have ⟨hbd, hdist, hsid, hbits, hactR, hsR, hbpV, hcare, hdir, hoffM, hltM⟩ := hinv
  unfold FusionMaxNode.delete
  set M := sidonMod B
  have hM : 1 ≤ M := sidonMod_pos B
  have hfit : (M + 1) * B ≤ w := by
    have h1 := sidon_mat_fits hB hw; change B * (M + 1) < w at h1; rw [Nat.mul_comm]; omega
  by_cases hact : nd.active slot = false
  · simp only [hact, ↓reduceIte]; exact hinv
  · have hslot : nd.active slot = true := Bool.eq_true_of_not_eq_false hact
    rw [ite_eq_right_iff.mpr (fun h => absurd h hact)]
    have hactR' : nd.activeRows - (1 <<< (slot.val * (M + 1))) =
        packMask B M (fun j => if h : j < B then
          Function.update nd.active slot false ⟨j, h⟩ else false) := by
      rw [hactR, packMask_sub_unit_row _ slot (by simp [slot.isLt, hslot])]
      refine packMask_congr fun j hj => ?_
      simp only [hj, ↓reduceDIte]
      by_cases hjs : j = slot.val
      · simp [hjs]
      · have hfin : (⟨j, hj⟩ : Fin B) ≠ slot := fun h => hjs (congrArg Fin.val h); simp [hjs, hfin]
    have hslotC : getRow M nd.care slot.val = expectedCareRow nd slot.val := by
      rw [hcare]; exact getRow_packRadix _ (fun i _ => expectedCareRow_lt hinv i) slot.isLt
    have hslotD : getRow M nd.dir slot.val = expectedDirRow nd slot.val := by
      rw [hdir]; exact getRow_packRadix _ (fun i _ => expectedDirRow_lt hinv i) slot.isLt
    by_cases h0 : nd.activeRows - (1 <<< (slot.val * (M + 1))) = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; exact FusionMaxNode.inv_empty B w
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
      dsimp only
      -- Some active key `k₀ ≠ slot` remains!
      have hex_rem : ∃ k₀ : Fin B, nd.active k₀ = true ∧ k₀ ≠ slot := by
        by_contra hnone
        push Not at hnone
        apply h0
        rw [hactR']
        rw [packMask_eq_packRadix]; unfold packRadix
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjb : j < B := Finset.mem_range.mp hj
        simp only [hjb, ↓reduceDIte]
        by_cases hjs : (⟨j, hjb⟩ : Fin B) = slot
        · simp [hjs]
        · have hf : nd.active ⟨j, hjb⟩ = false := by
            cases hja : nd.active ⟨j, hjb⟩
            · rfl
            · exact absurd (hnone ⟨j, hjb⟩ hja) hjs
          simp [hjs, hf]
      -- Evaluate `onPathRows`!
      have honPath : packedNonzeroMask B M (nd.offBitMat &&& broadcastRow B M
          (getRow M nd.care slot.val)) =
          packMask B M (fun u => if hu : u < B then
            nd.sidon.active ⟨u, hu⟩ &&
              decide (∃ j : Fin B, nd.active j = true ∧ j ≠ slot ∧
                highestDiff w (nd.keys slot) (nd.keys j) = nd.sidon.bitPos ⟨u, hu⟩)
            else false) := by
        rw [hslotC, hoffM, broadcastRow_eq,
          (packRadix_bitOp _ _ (fun u _ => expectedOffBitRow_lt hinv u)
            (fun _ _ => expectedCareRow_lt hinv slot.val)).1,
          packedNonzeroMask_eq hM _ (fun u _ =>
            Nat.and_le_left.trans_lt (expectedOffBitRow_lt hinv u))]
        refine packMask_congr fun u hu => ?_
        simp only [hu, ↓reduceDIte]
        by_cases ha : nd.sidon.active ⟨u, hu⟩ = true
        · simp only [ha, Bool.true_and]
          have heq_and : expectedOffBitRow nd u &&& expectedCareRow nd slot.val =
              if (expectedCareRow nd slot.val).testBit (nd.sidon.offset ⟨u, hu⟩) = true then
                2 ^ nd.sidon.offset ⟨u, hu⟩ else 0 := by
            simp only [expectedOffBitRow_eq]; simp only [hu, ↓reduceDIte, ha, ↓reduceIte]
            refine Nat.eq_of_testBit_eq fun c => ?_
            rw [Nat.testBit_and, Nat.testBit_two_pow]
            by_cases hc : nd.sidon.offset ⟨u, hu⟩ = c
            · subst hc
              cases (expectedCareRow nd slot.val).testBit (nd.sidon.offset ⟨u, hu⟩) <;> simp
            · split_ifs <;> simp [hc]
          rw [heq_and, expectedCareRow_testBit hinv hslot]
          refine Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq]
          constructor
          · intro hne0
            split_ifs at hne0 with ht
            · obtain ⟨u', hu', hoff', hj⟩ := ht
              have heq := sidon_offset_inj hsid
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) hoff'
              subst heq; exact hj
            · exact absurd rfl hne0
          · intro hj
            have ht : ∃ u', nd.sidon.active u' = true ∧
                nd.sidon.offset u' = nd.sidon.offset ⟨u, hu⟩ ∧
                ∃ j, nd.active j = true ∧ j ≠ slot ∧
                  highestDiff w (nd.keys slot) (nd.keys j) = nd.sidon.bitPos u' :=
              ⟨⟨u, hu⟩, ha, rfl, hj⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
        · have hfa : nd.sidon.active ⟨u, hu⟩ = false := Bool.eq_false_iff.mpr ha
          simp only [expectedOffBitRow_eq]; simp [hu, hfa]
      -- Evaluate `findZeroRowIn` on `onPathRows` and `ltOffMat &&& broadcastRow slotCare`!
      have hlt_and : nd.ltOffMat &&& broadcastRow B M (getRow M nd.care slot.val) =
          packRadix (2 ^ (M + 1)) B
            (fun u => expectedLtOffRow nd u &&& expectedCareRow nd slot.val) := by
        rw [hslotC, hltM, broadcastRow_eq,
          (packRadix_bitOp _ _ (fun u _ => expectedLtOffRow_lt hinv u)
            (fun _ _ => expectedCareRow_lt hinv slot.val)).1]
      rw [honPath, hlt_and]
      have hfz := findZeroRowIn_spec hM hfit
        (fun u => if hu : u < B then nd.sidon.active ⟨u, hu⟩ &&
          decide (∃ j : Fin B, nd.active j = true ∧ j ≠ slot ∧
            highestDiff w (nd.keys slot) (nd.keys j) = nd.sidon.bitPos ⟨u, hu⟩) else false)
        (fun u => expectedLtOffRow nd u &&& expectedCareRow nd slot.val)
        (fun u _ => Nat.and_le_left.trans_lt (expectedLtOffRow_lt hinv u))
      cases hpar : findZeroRowIn w B M _ _ with
      | none =>
        -- Impossible! The minimum branching bit on `slot`'s path always has zero row!
        rw [hpar] at hfz
        exfalso
        let P := (Finset.univ.filter fun j : Fin B => nd.active j = true ∧ j ≠ slot).image
          fun j => highestDiff w (nd.keys slot) (nd.keys j)
        obtain ⟨k₀, hk₀, hk₀s⟩ := hex_rem
        have hP_ne : P.Nonempty :=
          ⟨highestDiff w (nd.keys slot) (nd.keys k₀), Finset.mem_image.mpr
            ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀, hk₀s⟩, rfl⟩⟩
        let bpMin := P.min' hP_ne
        obtain ⟨kMin, hkMin_m, hkMin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem P hP_ne)
        obtain ⟨hkMin_act, hkMin_ne⟩ := (Finset.mem_filter.mp hkMin_m).2
        obtain ⟨uMin, huMin_act, huMin_bp⟩ := (hbits bpMin).mpr
          ⟨slot, kMin, hslot, hkMin_act, hkMin_ne.symm, hkMin_eq⟩
        have hrow0 : expectedLtOffRow nd uMin.val &&& expectedCareRow nd slot.val = 0 := by
          refine Nat.eq_of_testBit_eq fun c => ?_
          rw [Nat.testBit_and, Nat.zero_testBit, expectedLtOffRow_testBit hinv huMin_act,
            expectedCareRow_testBit hinv hslot]
          by_cases h1 : ∃ v : Fin B, nd.sidon.active v = true ∧ nd.sidon.offset v = c ∧
              nd.sidon.bitPos v < nd.sidon.bitPos uMin
          · obtain ⟨v, hv_act, hv_off, hv_lt⟩ := h1
            have h2 : ¬ ∃ u' : Fin B, nd.sidon.active u' = true ∧ nd.sidon.offset u' = c ∧
                ∃ j : Fin B, nd.active j = true ∧ j ≠ slot ∧
                  highestDiff w (nd.keys slot) (nd.keys j) = nd.sidon.bitPos u' := by
              rintro ⟨u', hu', hu'_off, j, hj, hjs, hdiff⟩
              have heq := sidon_offset_inj hsid
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_act⟩) (hu'_off.trans hv_off.symm)
              subst heq
              have hle : bpMin ≤ nd.sidon.bitPos u' :=
                Finset.min'_le P _ (Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hjs⟩, hdiff⟩)
              omega
            rw [decide_eq_false h2, Bool.and_false]
          · rw [decide_eq_false h1, Bool.false_and]
        exact hfz uMin (by
          simp only [uMin.isLt, ↓reduceDIte, huMin_act, Bool.true_and, decide_eq_true_eq]
          exact ⟨kMin, hkMin_act, hkMin_ne, hkMin_eq.trans huMin_bp.symm⟩) hrow0
      | some uP =>
        rw [hpar] at hfz
        dsimp only
        have huP_act : nd.sidon.active uP = true := by
          have h1 := hfz.1; simp only [uP.isLt, ↓reduceDIte, Bool.and_eq_true] at h1; exact h1.1
        have huP_onPath : ∃ j : Fin B, nd.active j = true ∧ j ≠ slot ∧
            highestDiff w (nd.keys slot) (nd.keys j) = nd.sidon.bitPos uP := by
          have h1 := hfz.1
          simp only [uP.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2
        set bp := nd.sidon.bitPos uP
        set op := nd.sidon.offset uP
        have hbp_lt : bp < 2 * w := (hsid.1 uP huP_act).1
        have hop_lt : op < M := (hsid.1 uP huP_act).2
        -- Minimality of `bp` on `slot`'s path!
        have hbp_min : ∀ j : Fin B, nd.active j = true → j ≠ slot →
            bp ≤ highestDiff w (nd.keys slot) (nd.keys j) := fun j hj hjs => by
          by_contra hlt
          obtain ⟨v, hv_act, hv_bp⟩ := (hbits (highestDiff w (nd.keys slot) (nd.keys j))).mpr
            ⟨slot, j, hslot, hj, hjs.symm, rfl⟩
          have hb := congrArg (fun n => n.testBit (nd.sidon.offset v)) hfz.2
          rw [Nat.testBit_and, Nat.zero_testBit, expectedLtOffRow_testBit hinv huP_act,
            expectedCareRow_testBit hinv hslot] at hb
          have ht1 : decide (∃ v', nd.sidon.active v' = true ∧
              nd.sidon.offset v' = nd.sidon.offset v ∧
              nd.sidon.bitPos v' < bp) = true := decide_eq_true ⟨v, hv_act, rfl, by omega⟩
          have ht2 : decide (∃ u', nd.sidon.active u' = true ∧
              nd.sidon.offset u' = nd.sidon.offset v ∧
              ∃ m, nd.active m = true ∧ m ≠ slot ∧
                highestDiff w (nd.keys slot) (nd.keys m) = nd.sidon.bitPos u') = true :=
            decide_eq_true ⟨v, hv_act, rfl, j, hj, hjs, hv_bp.symm⟩
          rw [ht1, ht2] at hb; exact Bool.noConfusion hb
        -- Evaluate `sibRows`!
        have hgtM_spec := FusionMaxNode.gtBitMask_spec hB hbw hinv hbp_lt
        have hsibR : nd.subRowsMask (getRow M nd.care slot.val) (getRow M nd.dir slot.val)
            (nd.gtBitMask bp) &&& (nd.activeRows - 1 <<< (slot.val * (M + 1))) =
            packMask B M (fun k => if hk : k < B then
              Function.update nd.active slot false ⟨k, hk⟩ &&
                decide (highestDiff w (nd.keys slot) (nd.keys ⟨k, hk⟩) = bp) else false) := by
          rw [hslotC, hslotD, FusionMaxNode.subRowsMask_spec hinv (expectedCareRow_lt hinv _)
            (expectedDirRow_lt hinv _) hgtM_spec.1, hactR', show sidonMod B = M from rfl]
          refine Nat.eq_of_testBit_eq fun t => ?_
          rw [Nat.testBit_and, packMask_testBit, packMask_testBit, packMask_testBit]
          by_cases htc : t < (M + 1) * B ∧ t % (M + 1) = 0
          · simp only [htc.1, htc.2, and_self, ↓reduceIte]
            have hk : t / (M + 1) < B :=
              (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact htc.1)
            simp only [hk, ↓reduceDIte]
            by_cases hks : (⟨t / (M + 1), hk⟩ : Fin B) = slot
            · simp [hks]
            · simp only [Function.update_of_ne hks]
              cases hka : nd.active ⟨t / (M + 1), hk⟩
              · simp
              · simp only [Bool.true_and, Bool.and_true]
                refine Bool.eq_iff_iff.mpr ?_
                simp only [decide_eq_true_eq]
                refine (subtree_iff_mask_eq hinv hslot hgtM_spec.2 hka).symm.trans ?_
                have hmin := hbp_min ⟨t / (M + 1), hk⟩ hka hks
                constructor
                · rintro (h | hle)
                  · exact absurd h hks
                  · omega
                · intro heq; exact Or.inr (le_of_eq heq)
          · simp [htc]
        -- Binary-trie contraction lemma: exact branching bits after deleting `slot`!
        have hpath_del : ∀ k : Fin B, nd.active k = true → k ≠ slot → ∀ b,
            (∃ m : Fin B, Function.update nd.active slot false m = true ∧ m ≠ k ∧
              highestDiff w (nd.keys k) (nd.keys m) = b) ↔
            ((∃ m : Fin B, nd.active m = true ∧ m ≠ k ∧
              highestDiff w (nd.keys k) (nd.keys m) = b) ∧
              ¬ (highestDiff w (nd.keys slot) (nd.keys k) = bp ∧ b = bp)) := by
          intro k hk hks b
          constructor
          · rintro ⟨m, hm', hmk, hdiff⟩
            have hms : m ≠ slot := fun h => by subst h; simp at hm'
            have hm : nd.active m = true := by simpa [hms] using hm'
            refine ⟨⟨m, hm, hmk, hdiff⟩, ?_⟩
            rintro ⟨hks_bp, rfl⟩
            have hmin_m := hbp_min m hm hms
            rcases eq_or_lt_of_le hmin_m with hms_bp | hms_gt
            · -- Both `k` and `m` differ from `slot` at `bp` and agree above `bp`, so they agree!
              have hne_sk := highestDiff_testBit_ne (hbd slot hslot) (hbd k hk)
                (hdist slot k hslot hk hks.symm)
              have hne_sm := highestDiff_testBit_ne (hbd slot hslot) (hbd m hm)
                (hdist slot m hslot hm hms.symm)
              have hne_km := highestDiff_testBit_ne (hbd k hk) (hbd m hm)
                (hdist k m hk hm hmk.symm)
              rw [hks_bp] at hne_sk; rw [hms_bp.symm] at hne_sm; rw [hdiff] at hne_km
              cases hs' : (nd.keys slot).testBit bp <;> cases hk' : (nd.keys k).testBit bp <;>
                cases hm' : (nd.keys m).testBit bp <;> simp_all
            · have hult := highestDiff_ultrametric_gt (hbd m hm) (hbd slot hslot) (hbd k hk)
                (hdist m slot hm hslot hms) (hdist slot k hslot hk hks.symm)
                (by rw [highestDiff_comm w (nd.keys m) (nd.keys slot)]; omega)
              rw [highestDiff_comm w (nd.keys m) (nd.keys k), hdiff,
                highestDiff_comm w (nd.keys m) (nd.keys slot)] at hult
              omega
          · rintro ⟨⟨m, hm, hmk, hdiff⟩, hnot_rem⟩
            by_cases hms : m = slot
            · rw [hms] at hdiff
              have hks_gt : bp < highestDiff w (nd.keys slot) (nd.keys k) := by
                have hge := hbp_min k hk hks
                have hne : highestDiff w (nd.keys slot) (nd.keys k) ≠ bp := fun heq =>
                  hnot_rem ⟨heq, by rw [← hdiff, highestDiff_comm, heq]⟩
                omega
              obtain ⟨s₀, hs₀_act, hs₀_ne, hs₀_bp⟩ := huP_onPath
              have hs₀k : s₀ ≠ k := fun h => by subst h; omega
              refine ⟨s₀, by simp [hs₀_ne, hs₀_act], hs₀k, ?_⟩
              have hult := highestDiff_ultrametric_gt (hbd k hk) (hbd slot hslot) (hbd s₀ hs₀_act)
                (hdist k slot hk hslot hks) (hdist slot s₀ hslot hs₀_act hs₀_ne.symm)
                (by rw [highestDiff_comm w (nd.keys k) (nd.keys slot)]; omega)
              rw [hult]; exact hdiff
            · exact ⟨m, by simp [hms, hm], hmk, hdiff⟩
        -- Compute exact row representations of `care'` and `dir'`!
        set careNoSlot := nd.care - getRow M nd.care slot.val * 2 ^ (slot.val * (M + 1))
        set dirNoSlot := nd.dir - getRow M nd.dir slot.val * 2 ^ (slot.val * (M + 1))
        set sibRows := nd.subRowsMask (getRow M nd.care slot.val) (getRow M nd.dir slot.val)
          (nd.gtBitMask bp) &&& (nd.activeRows - 1 <<< (slot.val * (M + 1)))
        set care' := careNoSlot &&& (careNoSlot ^^^ (sibRows <<< op))
        set dir' := dirNoSlot &&& (dirNoSlot ^^^ (sibRows <<< op))
        have hcareNo : careNoSlot = packRadix (2 ^ (M + 1)) B
            (fun i => if i = slot.val then 0 else expectedCareRow nd i) := by
          dsimp only [careNoSlot]; rw [hslotC, hcare]; exact packRadix_sub_row _ slot
        have hdirNo : dirNoSlot = packRadix (2 ^ (M + 1)) B
            (fun i => if i = slot.val then 0 else expectedDirRow nd i) := by
          dsimp only [dirNoSlot]; rw [hslotD, hdir]; exact packRadix_sub_row _ slot
        have hclear_row : ∀ (r : ℕ → ℕ), (∀ i < B, r i < 2 ^ M) →
            packRadix (2 ^ (M + 1)) B r &&&
              (packRadix (2 ^ (M + 1)) B r ^^^ (sibRows <<< op)) =
            packRadix (2 ^ (M + 1)) B (fun i =>
              r i &&& (r i ^^^ (if (if hk : i < B then
                Function.update nd.active slot false ⟨i, hk⟩ &&
                  decide (highestDiff w (nd.keys slot) (nd.keys ⟨i, hk⟩) = bp) else false) = true
                then 2 ^ op else 0))) := fun r hr => by
          rw [show sibRows = packMask B M (fun k => if hk : k < B then
              Function.update nd.active slot false ⟨k, hk⟩ &&
                decide (highestDiff w (nd.keys slot) (nd.keys ⟨k, hk⟩) = bp) else false)
            from hsibR, shiftLeft_packMask_eq]
          have h2_lt : ∀ i < B, (if (if hk : i < B then
              Function.update nd.active slot false ⟨i, hk⟩ &&
                decide (highestDiff w (nd.keys slot) (nd.keys ⟨i, hk⟩) = bp) else false) = true
              then 2 ^ op else 0) < 2 ^ M := fun _ _ => by
            split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) hop_lt; exact Nat.two_pow_pos _]
          rw [(packRadix_bitOp r _ hr h2_lt).2.2,
            (packRadix_bitOp r _ hr (fun i hi => Nat.xor_lt_two_pow (hr i hi) (h2_lt i hi))).1]
        have hcare'_eq := hclear_row (fun i => if i = slot.val then 0 else expectedCareRow nd i)
          (fun i _ => by split_ifs <;> [exact Nat.two_pow_pos _; exact expectedCareRow_lt hinv i])
        have hdir'_eq := hclear_row (fun i => if i = slot.val then 0 else expectedDirRow nd i)
          (fun i _ => by split_ifs <;> [exact Nat.two_pow_pos _; exact expectedDirRow_lt hinv i])
        rw [← hcareNo] at hcare'_eq; rw [← hdirNo] at hdir'_eq
        -- Check whether `bp` still appears in `care'`!
        have hcol_zero_iff : (care' &&& (queryMultiplier M B <<< op) = 0) ↔
            ¬ ∃ i j : Fin B, Function.update nd.active slot false i = true ∧
              Function.update nd.active slot false j = true ∧ i ≠ j ∧
              highestDiff w (nd.keys i) (nd.keys j) = bp := by
          have hqm : queryMultiplier M B <<< op = packRadix (2 ^ (M + 1)) B (fun _ => 2 ^ op) := by
            rw [queryMultiplier_eq_packMask, shiftLeft_packMask_eq]; simp
          rw [show care' = packRadix (2 ^ (M + 1)) B _ from hcare'_eq, hqm,
            (packRadix_bitOp _ _ (fun i _ => Nat.and_le_left.trans_lt (by
              split_ifs <;> [exact Nat.two_pow_pos _; exact expectedCareRow_lt hinv i]))
              (fun _ _ => Nat.pow_lt_pow_right (by decide) hop_lt)).1]
          have hpack_zero : ∀ f : ℕ → ℕ, (∀ i < B, f i < 2 ^ M) →
              (packRadix (2 ^ (M + 1)) B f = 0 ↔ ∀ i < B, f i = 0) := fun f hf => by
            constructor
            · intro h0 i hi
              have := getRow_packRadix f hf hi
              rw [h0] at this; simpa [getRow_eq] using this.symm
            · intro hall; unfold packRadix
              exact Finset.sum_eq_zero fun i hi => by rw [hall i (Finset.mem_range.mp hi), zero_mul]
          rw [hpack_zero _ (fun i _ => Nat.and_le_right.trans_lt
            (Nat.pow_lt_pow_right (by decide) hop_lt))]
          constructor
          · rintro hall ⟨i, j, hi', hj', hij, hdiff⟩
            have his : i ≠ slot := fun h => by subst h; simp at hi'
            have hi : nd.active i = true := by simpa [his] using hi'
            have hrow0 := hall i.val i.isLt
            have hb := congrArg (fun n => n.testBit op) hrow0
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow,
              decide_eq_true rfl, Bool.and_true, Nat.zero_testBit,
              ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h) his),
              expectedCareRow_testBit hinv hi] at hb
            obtain ⟨hm_old, hnot_rem⟩ := (hpath_del i hi his bp).mp ⟨j, hj', hij.symm, hdiff⟩
            have hnot_sib : highestDiff w (nd.keys slot) (nd.keys i) ≠ bp := fun heq =>
              hnot_rem ⟨heq, rfl⟩
            have hc_t : decide (∃ u, nd.sidon.active u = true ∧ nd.sidon.offset u = op ∧
                ∃ m, nd.active m = true ∧ m ≠ i ∧
                  highestDiff w (nd.keys i) (nd.keys m) = nd.sidon.bitPos u) = true :=
              decide_eq_true ⟨uP, huP_act, rfl, hm_old⟩
            simp [i.isLt, his, hi, hnot_sib, hc_t] at hb
          · intro hno i hi
            by_cases his : i = slot.val
            · simp [his]
            · have hfin : (⟨i, hi⟩ : Fin B) ≠ slot := fun h => his (congrArg Fin.val h)
              by_cases ha : nd.active ⟨i, hi⟩ = true
              · refine Nat.eq_of_testBit_eq fun c => ?_
                rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases hc : op = c
                · subst hc
                  rw [decide_eq_true rfl, Bool.and_true, Nat.testBit_and, Nat.testBit_xor,
                    ite_eq_right_iff.mpr (fun h => absurd h his),
                    expectedCareRow_testBit hinv (i := ⟨i, hi⟩) ha]
                  by_cases hsib : highestDiff w (nd.keys slot) (nd.keys ⟨i, hi⟩) = bp
                  · simp only [hi, ↓reduceDIte, Function.update_of_ne hfin, ha, hsib,
                      decide_true, Bool.and_true, ↓reduceIte, Nat.testBit_two_pow,
                      Bool.xor_true, Bool.and_not_self]
                  · simp only [hi, ↓reduceDIte, Function.update_of_ne hfin, ha, hsib,
                      decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                      Nat.zero_testBit, Bool.xor_false, Bool.and_self]
                    refine decide_eq_false ?_
                    rintro ⟨u, hu, hu_off, m, hm, hmi, hdiff⟩
                    have heq := sidon_offset_inj hsid
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP_act⟩) hu_off
                    subst heq
                    obtain ⟨m', hm', hm'i, hdiff'⟩ :=
                      (hpath_del ⟨i, hi⟩ ha hfin bp).mpr ⟨⟨m, hm, hmi, hdiff⟩, fun h => hsib h.1⟩
                    exact hno ⟨⟨i, hi⟩, m', by simp [hfin, ha], hm', Ne.symm hm'i, hdiff'⟩
                · rw [decide_eq_false hc, Bool.and_false]
              · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
                simp only [expectedCareRow_eq]; simp [his, hi, hfa]
        have hbd' : ∀ i : Fin B, Function.update nd.active slot false i = true →
            nd.keys i < 2 ^ (2 * w) := fun i hi => by
          have his : i ≠ slot := fun h => by subst h; simp at hi
          rw [Function.update_of_ne his] at hi; exact hbd i hi
        have hdist' : ∀ i j : Fin B, Function.update nd.active slot false i = true →
            Function.update nd.active slot false j = true → i ≠ j →
            nd.keys i ≠ nd.keys j := fun i j hi hj hij => by
          have his : i ≠ slot := fun h => by subst h; simp at hi
          have hjs : j ≠ slot := fun h => by subst h; simp at hj
          rw [Function.update_of_ne his] at hi; rw [Function.update_of_ne hjs] at hj
          exact hdist i j hi hj hij
        -- Helper to match `care'` and `dir'` for BOTH branches (`delBit` vs keep `uP`)!
        have hcare_dir_match : ∀ (s' : SidonGatherState B w), SidonInv s' →
            (∀ u : Fin B, s'.active u = true → nd.sidon.active u = true ∧
              s'.bitPos u = nd.sidon.bitPos u ∧ s'.offset u = nd.sidon.offset u) →
            (∀ u : Fin B, nd.sidon.active u = true → u ≠ uP → s'.active u = true) →
            (s'.active uP = false → ¬ ∃ i j : Fin B,
              Function.update nd.active slot false i = true ∧
              Function.update nd.active slot false j = true ∧ i ≠ j ∧
              highestDiff w (nd.keys i) (nd.keys j) = bp) →
            ∀ (nd' : FusionMaxNode B w),
              nd'.active = Function.update nd.active slot false →
              nd'.keys = nd.keys → nd'.sidon = s' →
              care' = packRadix (2 ^ (M + 1)) B (expectedCareRow nd') ∧
              dir' = packRadix (2 ^ (M + 1)) B (expectedDirRow nd') := by
          intro s' hs'_inv hs'_sub hs'_keep hs'_uP nd' hna hnk hns
          have hbx : ∀ a b : Bool, (a && (a ^^ b)) = true ↔ a = true ∧ b = false := by
            intro a b; cases a <;> cases b <;> decide
          constructor
          · dsimp only [care']; rw [hcare'_eq]
            refine packRadix_congr fun i hi => ?_
            by_cases his : i = slot.val
            · simp only [expectedCareRow_eq]; simp [his, hna]
            · have hfin : (⟨i, hi⟩ : Fin B) ≠ slot := fun h => his (congrArg Fin.val h)
              by_cases ha : nd.active ⟨i, hi⟩ = true
              · have ha' : nd'.active ⟨i, hi⟩ = true := by
                  rw [hna, Function.update_of_ne hfin]; exact ha
                refine Nat.eq_of_testBit_eq fun c => ?_
                rw [Nat.testBit_and, Nat.testBit_xor, ite_eq_right_iff.mpr (fun h => absurd h his),
                  expectedCareRow_testBit hinv (i := ⟨i, hi⟩) ha]
                have hrb : (expectedCareRow nd' i).testBit c =
                    decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧
                      ∃ m : Fin B, Function.update nd.active slot false m = true ∧ m ≠ ⟨i, hi⟩ ∧
                        highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys m) = s'.bitPos u) := by
                  simp only [expectedCareRow_eq]
                  simp only [hi, ↓reduceDIte, ha', ↓reduceIte, hna, hnk, hns]
                  let S := Finset.univ.filter (fun u : Fin B => s'.active u = true ∧
                    ∃ m : Fin B, Function.update nd.active slot false m = true ∧ m ≠ ⟨i, hi⟩ ∧
                      highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys m) = s'.bitPos u)
                  have hinj : Set.InjOn s'.offset (S : Set (Fin B)) := fun a ha b hb heq =>
                    sidon_offset_inj hs'_inv
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩) heq
                  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
                  refine Bool.eq_iff_iff.mpr ?_
                  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨fun ⟨u, ⟨hu, hm⟩, heq⟩ => ⟨u, hu, heq, hm⟩,
                    fun ⟨u, hu, heq, hm⟩ => ⟨u, ⟨hu, hm⟩, heq⟩⟩
                rw [hrb]
                simp only [hi, ↓reduceDIte, Function.update_of_ne hfin, ha, Bool.true_and]
                refine Bool.eq_iff_iff.mpr ?_
                rw [hbx]
                simp only [decide_eq_true_eq]
                constructor
                · rintro ⟨⟨u, hu, hu_off, m, hm, hmi, hdiff⟩, hnot_clr⟩
                  have hnot_rem : ¬ (highestDiff w (nd.keys slot) (nd.keys ⟨i, hi⟩) = bp ∧
                      nd.sidon.bitPos u = bp) := by
                    rintro ⟨hsib, hbp_u⟩
                    have hu_eq : u = uP := by
                      by_contra hne; exact hsid.2.1 u uP hu huP_act hne hbp_u
                    rw [hu_eq] at hu_off
                    simp only [hsib, ↓reduceIte, Nat.testBit_two_pow,
                      decide_eq_false_iff_not] at hnot_clr
                    exact hnot_clr hu_off
                  obtain ⟨m', hm', hm'i, hdiff'⟩ :=
                    (hpath_del ⟨i, hi⟩ ha hfin _).mpr ⟨⟨m, hm, hmi, hdiff⟩, hnot_rem⟩
                  have hu' : s'.active u = true := by
                    by_cases huu : u = uP
                    · rw [huu]
                      cases ha_uP : s'.active uP
                      · rw [huu] at hdiff'
                        exact absurd ⟨⟨i, hi⟩, m', by simp [hfin, ha], hm', hm'i.symm, hdiff'⟩
                          (hs'_uP ha_uP)
                      · rfl
                    · exact hs'_keep u hu huu
                  obtain ⟨_, hbp', hoff'⟩ := hs'_sub u hu'
                  exact ⟨u, hu', hoff'.trans hu_off, m', hm', hm'i, hdiff'.trans hbp'.symm⟩
                · rintro ⟨u, hu', hu_off', m', hm', hm'i, hdiff'⟩
                  obtain ⟨hu, hbp', hoff'⟩ := hs'_sub u hu'
                  rw [hbp'] at hdiff'
                  obtain ⟨hm_old, hnot_rem⟩ :=
                    (hpath_del ⟨i, hi⟩ ha hfin _).mp ⟨m', hm', hm'i, hdiff'⟩
                  refine ⟨⟨u, hu, hoff'.symm.trans hu_off', hm_old⟩, ?_⟩
                  by_cases hsib : highestDiff w (nd.keys slot) (nd.keys ⟨i, hi⟩) = bp
                  · simp only [hsib, ↓reduceIte, Nat.testBit_two_pow,
                      decide_eq_false_iff_not]
                    intro hoc
                    have heq := sidon_offset_inj hsid
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP_act⟩)
                      ((hoff'.symm.trans hu_off').trans hoc.symm)
                    exact hnot_rem ⟨hsib, by rw [heq]⟩
                  · simp [hsib]
              · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
                simp only [expectedCareRow_eq]; simp [his, hi, hna, hfin, hfa]
          · dsimp only [dir']; rw [hdir'_eq]
            refine packRadix_congr fun i hi => ?_
            by_cases his : i = slot.val
            · simp only [expectedDirRow_eq]; simp [his, hna]
            · have hfin : (⟨i, hi⟩ : Fin B) ≠ slot := fun h => his (congrArg Fin.val h)
              by_cases ha : nd.active ⟨i, hi⟩ = true
              · have ha' : nd'.active ⟨i, hi⟩ = true := by
                  rw [hna, Function.update_of_ne hfin]; exact ha
                refine Nat.eq_of_testBit_eq fun c => ?_
                rw [Nat.testBit_and, Nat.testBit_xor, ite_eq_right_iff.mpr (fun h => absurd h his),
                  expectedDirRow_testBit hinv (i := ⟨i, hi⟩) ha]
                have hrb : (expectedDirRow nd' i).testBit c =
                    decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧
                      (nd.keys ⟨i, hi⟩).testBit (s'.bitPos u) = true ∧
                      ∃ m : Fin B, Function.update nd.active slot false m = true ∧ m ≠ ⟨i, hi⟩ ∧
                        highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys m) = s'.bitPos u) := by
                  simp only [expectedDirRow_eq]
                  simp only [hi, ↓reduceDIte, ha', ↓reduceIte, hna, hnk, hns]
                  let S := Finset.univ.filter (fun u : Fin B => s'.active u = true ∧
                    (nd.keys ⟨i, hi⟩).testBit (s'.bitPos u) = true ∧
                    ∃ m : Fin B, Function.update nd.active slot false m = true ∧ m ≠ ⟨i, hi⟩ ∧
                      highestDiff w (nd.keys ⟨i, hi⟩) (nd.keys m) = s'.bitPos u)
                  have hinj : Set.InjOn s'.offset (S : Set (Fin B)) := fun a ha b hb heq =>
                    sidon_offset_inj hs'_inv
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩) heq
                  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
                  refine Bool.eq_iff_iff.mpr ?_
                  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨fun ⟨u, ⟨hu, hb, hm⟩, heq⟩ => ⟨u, hu, heq, hb, hm⟩,
                    fun ⟨u, hu, heq, hb, hm⟩ => ⟨u, ⟨hu, hb, hm⟩, heq⟩⟩
                rw [hrb]
                simp only [hi, ↓reduceDIte, Function.update_of_ne hfin, ha, Bool.true_and]
                refine Bool.eq_iff_iff.mpr ?_
                rw [hbx]
                simp only [decide_eq_true_eq]
                constructor
                · rintro ⟨⟨u, hu, hu_off, hkb, m, hm, hmi, hdiff⟩, hnot_clr⟩
                  have hnot_rem : ¬ (highestDiff w (nd.keys slot) (nd.keys ⟨i, hi⟩) = bp ∧
                      nd.sidon.bitPos u = bp) := by
                    rintro ⟨hsib, hbp_u⟩
                    have hu_eq : u = uP := by
                      by_contra hne; exact hsid.2.1 u uP hu huP_act hne hbp_u
                    rw [hu_eq] at hu_off
                    simp only [hsib, ↓reduceIte, Nat.testBit_two_pow,
                      decide_eq_false_iff_not] at hnot_clr
                    exact hnot_clr hu_off
                  obtain ⟨m', hm', hm'i, hdiff'⟩ :=
                    (hpath_del ⟨i, hi⟩ ha hfin _).mpr ⟨⟨m, hm, hmi, hdiff⟩, hnot_rem⟩
                  have hu' : s'.active u = true := by
                    by_cases huu : u = uP
                    · rw [huu]
                      cases ha_uP : s'.active uP
                      · rw [huu] at hdiff'
                        exact absurd ⟨⟨i, hi⟩, m', by simp [hfin, ha], hm', hm'i.symm, hdiff'⟩
                          (hs'_uP ha_uP)
                      · rfl
                    · exact hs'_keep u hu huu
                  obtain ⟨_, hbp', hoff'⟩ := hs'_sub u hu'
                  exact ⟨u, hu', hoff'.trans hu_off, hbp'.symm ▸ hkb, m', hm', hm'i,
                    hdiff'.trans hbp'.symm⟩
                · rintro ⟨u, hu', hu_off', hkb, m', hm', hm'i, hdiff'⟩
                  obtain ⟨hu, hbp', hoff'⟩ := hs'_sub u hu'
                  rw [hbp'] at hkb hdiff'
                  obtain ⟨hm_old, hnot_rem⟩ :=
                    (hpath_del ⟨i, hi⟩ ha hfin _).mp ⟨m', hm', hm'i, hdiff'⟩
                  refine ⟨⟨u, hu, hoff'.symm.trans hu_off', hkb, hm_old⟩, ?_⟩
                  by_cases hsib : highestDiff w (nd.keys slot) (nd.keys ⟨i, hi⟩) = bp
                  · simp only [hsib, ↓reduceIte, Nat.testBit_two_pow,
                      decide_eq_false_iff_not]
                    intro hoc
                    have heq := sidon_offset_inj hsid
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP_act⟩)
                      ((hoff'.symm.trans hu_off').trans hoc.symm)
                    exact hnot_rem ⟨hsib, by rw [heq]⟩
                  · simp [hsib]
              · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
                simp only [expectedDirRow_eq]; simp [his, hi, hna, hfin, hfa]
        -- Split on whether `uP` is deleted from `sidon` or kept!
        by_cases hcol0 : care' &&& (queryMultiplier M B <<< op) = 0
        · simp only [hcol0, ↓reduceIte]
          have hno_bp := hcol_zero_iff.mp hcol0
          set s' := nd.sidon.delBit uP
          have hs'_inv : SidonInv s' := delBit_inv hsid uP
          have hs'_act : ∀ u : Fin B,
              s'.active u = if u = uP then false else nd.sidon.active u :=
            fun u => SidonGatherState.delBit_active nd.sidon uP u
          have hs'_bp : ∀ u : Fin B, s'.bitPos u = nd.sidon.bitPos u :=
            fun u => SidonGatherState.delBit_bitPos nd.sidon uP u
          have hs'_off : ∀ u : Fin B, s'.offset u = nd.sidon.offset u :=
            fun u => SidonGatherState.delBit_offset nd.sidon uP u
          have hs'_sub : ∀ u : Fin B, s'.active u = true →
              nd.sidon.active u = true ∧ s'.bitPos u = nd.sidon.bitPos u ∧
              s'.offset u = nd.sidon.offset u := fun u hu => by
            have hne : u ≠ uP := fun h => by subst h; simp [hs'_act] at hu
            rw [hs'_act] at hu; simp only [hne, ↓reduceIte] at hu
            exact ⟨hu, hs'_bp u, hs'_off u⟩
          have hbits' : ∀ b, (∃ u : Fin B, s'.active u = true ∧ s'.bitPos u = b) ↔
              (∃ i j : Fin B, Function.update nd.active slot false i = true ∧
                Function.update nd.active slot false j = true ∧ i ≠ j ∧
                highestDiff w (nd.keys i) (nd.keys j) = b) := by
            intro b; constructor
            · rintro ⟨u, hu', hbp_u⟩
              obtain ⟨hu, hbp_eq, _⟩ := hs'_sub u hu'
              have hne : u ≠ uP := fun h => by subst h; simp [hs'_act] at hu'
              rw [hbp_eq] at hbp_u
              obtain ⟨i, j, hi, hj, hij, hdiff⟩ := (hbits b).mp ⟨u, hu, hbp_u⟩
              have hb_ne_bp : b ≠ bp := fun heq =>
                hsid.2.1 u uP hu huP_act hne (hbp_u.trans heq)
              by_cases his : i = slot
              · subst his
                have hji : j ≠ i := hij.symm
                have hdiff' : highestDiff w (nd.keys j) (nd.keys i) = b := by
                  rw [highestDiff_comm]; exact hdiff
                obtain ⟨m, hm', hmj, hdm⟩ := (hpath_del j hj hji b).mpr
                  ⟨⟨i, hi, hji.symm, hdiff'⟩, fun h => hb_ne_bp h.2⟩
                exact ⟨j, m, by simp [hji, hj], hm', hmj.symm, hdm⟩
              · by_cases hjs : j = slot
                · subst hjs
                  obtain ⟨m, hm', hmi, hdm⟩ := (hpath_del i hi his b).mpr
                    ⟨⟨j, hj, hij.symm, hdiff⟩, fun h => hb_ne_bp h.2⟩
                  exact ⟨i, m, by simp [his, hi], hm', hmi.symm, hdm⟩
                · exact ⟨i, j, by simp [his, hi], by simp [hjs, hj], hij, hdiff⟩
            · rintro ⟨i, j, hi', hj', hij, hdiff⟩
              have his : i ≠ slot := fun h => by subst h; simp at hi'
              have hjs : j ≠ slot := fun h => by subst h; simp at hj'
              have hi : nd.active i = true := by simpa [his] using hi'
              have hj : nd.active j = true := by simpa [hjs] using hj'
              obtain ⟨u, hu, hbp_u⟩ := (hbits b).mpr ⟨i, j, hi, hj, hij, hdiff⟩
              have hne : u ≠ uP := fun h => by
                subst h; exact hno_bp ⟨i, j, hi', hj', hij, hdiff.trans hbp_u.symm⟩
              exact ⟨u, by rw [hs'_act]; simp only [hne, ↓reduceIte]; exact hu,
                (hs'_bp u).trans hbp_u⟩
          have hcd := hcare_dir_match s' hs'_inv hs'_sub
            (fun u hu hne => by rw [hs'_act]; simp only [hne, ↓reduceIte]; exact hu)
            (fun _ => hno_bp)
            { active := Function.update nd.active slot false, keys := nd.keys,
              activeRows := nd.activeRows - 1 <<< (slot.val * (M + 1)), sidon := s',
              sidonRows := nd.sidonRows - 1 <<< (uP.val * (M + 1)),
              bitPosVec := nd.bitPosVec - bp * 2 ^ (uP.val * (M + 1)),
              care := care', dir := dir',
              offBitMat := nd.offBitMat - 2 ^ op * 2 ^ (uP.val * (M + 1)),
              ltOffMat := (nd.ltOffMat - getRow M nd.ltOffMat uP.val * 2 ^ (uP.val * (M + 1))) &&&
                ((nd.ltOffMat - getRow M nd.ltOffMat uP.val * 2 ^ (uP.val * (M + 1))) ^^^
                  (queryMultiplier M B <<< op)) } rfl rfl rfl
          refine ⟨hbd', hdist', hs'_inv, hbits', hactR', ?_, ?_, hcd.1, hcd.2, ?_, ?_⟩
          · rw [hsR, packMask_sub_unit_row _ uP (by simp [uP.isLt, huP_act])]
            refine packMask_congr fun u hu => ?_
            simp only [hu, ↓reduceDIte, hs'_act]
            by_cases h : u = uP.val
            · simp [h]
            · have hfin : (⟨u, hu⟩ : Fin B) ≠ uP := fun h' => h (congrArg Fin.val h')
              simp [h, hfin]
          · rw [hbpV, show bp = (if h : uP.val < B then if nd.sidon.active ⟨uP.val, h⟩ = true then
                nd.sidon.bitPos ⟨uP.val, h⟩ else 0 else 0) by simp [uP.isLt, huP_act, bp],
              packRadix_sub_row _ uP]
            refine packRadix_congr fun u hu => ?_
            simp only [hu, ↓reduceDIte, hs'_act, hs'_bp]
            by_cases h : u = uP.val
            · simp [h]
            · have hfin : (⟨u, hu⟩ : Fin B) ≠ uP := fun h' => h (congrArg Fin.val h')
              simp [h, hfin]
          · rw [hoffM, show 2 ^ op = expectedOffBitRow nd uP.val by
                simp only [expectedOffBitRow_eq]; simp [uP.isLt, huP_act, op],
              packRadix_sub_row _ uP]
            refine packRadix_congr fun u hu => ?_
            simp only [expectedOffBitRow_eq]
            simp only [hu, ↓reduceDIte, hs'_act, hs'_off]
            by_cases h : u = uP.val
            · simp [h]
            · have hfin : (⟨u, hu⟩ : Fin B) ≠ uP := fun h' => h (congrArg Fin.val h')
              simp [h, hfin]
          · -- `ltOffMat` with row `uP` and column `op` cleared!
            have hltRowU : getRow M nd.ltOffMat uP.val = expectedLtOffRow nd uP.val := by
              rw [hltM]; exact getRow_packRadix _ (fun u _ => expectedLtOffRow_lt hinv u) uP.isLt
            have hqm : queryMultiplier M B <<< op =
                packRadix (2 ^ (M + 1)) B (fun _ => 2 ^ op) := by
              rw [queryMultiplier_eq_packMask, shiftLeft_packMask_eq]; simp
            have hrowLt : ∀ u < B, (if u = uP.val then 0 else expectedLtOffRow nd u) < 2 ^ M :=
              fun u _ => by
                split_ifs <;> [exact Nat.two_pow_pos _; exact expectedLtOffRow_lt hinv u]
            rw [hltRowU, hltM, packRadix_sub_row _ uP, hqm,
              (packRadix_bitOp _ _ hrowLt
                (fun _ _ => Nat.pow_lt_pow_right (by decide) hop_lt)).2.2,
              (packRadix_bitOp _ _ hrowLt
                (fun u hu => Nat.xor_lt_two_pow (hrowLt u hu)
                  (Nat.pow_lt_pow_right (by decide) hop_lt))).1]
            have hbx : ∀ a b : Bool, (a && (a ^^ b)) = true ↔ a = true ∧ b = false := by
              intro a b; cases a <;> cases b <;> decide
            refine packRadix_congr fun u hu => ?_
            by_cases h : u = uP.val
            · simp only [expectedLtOffRow_eq]; simp [h, hs'_act]
            · have hfin : (⟨u, hu⟩ : Fin B) ≠ uP := fun h' => h (congrArg Fin.val h')
              rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
              by_cases ha : nd.sidon.active ⟨u, hu⟩ = true
              · have ha' : s'.active ⟨u, hu⟩ = true := by
                  rw [hs'_act]; simp only [hfin, ↓reduceIte]; exact ha
                refine Nat.eq_of_testBit_eq fun c => ?_
                rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow,
                  expectedLtOffRow_testBit hinv (u := ⟨u, hu⟩) ha]
                have hrb : ∀ nd' : FusionMaxNode B w, nd'.sidon = s' →
                    (expectedLtOffRow nd' u).testBit c =
                    decide (∃ v : Fin B, s'.active v = true ∧ s'.offset v = c ∧
                      s'.bitPos v < s'.bitPos ⟨u, hu⟩) := fun nd' hns => by
                  simp only [expectedLtOffRow_eq]
                  rw [hns]
                  simp only [hu, ↓reduceDIte, ha', ↓reduceIte]
                  let S := Finset.univ.filter (fun v : Fin B =>
                    s'.active v = true ∧ s'.bitPos v < s'.bitPos ⟨u, hu⟩)
                  have hinj : Set.InjOn s'.offset (S : Set (Fin B)) := fun a ha b hb heq =>
                    sidon_offset_inj hs'_inv
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩) heq
                  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
                  refine Bool.eq_iff_iff.mpr ?_
                  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨fun ⟨v, ⟨hv, hlt⟩, heq⟩ => ⟨v, hv, heq, hlt⟩,
                    fun ⟨v, hv, heq, hlt⟩ => ⟨v, ⟨hv, hlt⟩, heq⟩⟩
                rw [hrb _ rfl]
                refine Bool.eq_iff_iff.mpr ?_
                rw [hbx]
                simp only [decide_eq_true_eq, decide_eq_false_iff_not]
                constructor
                · rintro ⟨⟨v, hv, hv_off, hv_lt⟩, hne_op⟩
                  have hvuP : v ≠ uP := fun h => by rw [h] at hv_off; exact hne_op hv_off
                  refine ⟨v, by rw [hs'_act]; simp only [hvuP, ↓reduceIte]; exact hv,
                    (hs'_off v).trans hv_off, ?_⟩
                  rw [hs'_bp, hs'_bp]; exact hv_lt
                · rintro ⟨v, hv', hv_off', hv_lt'⟩
                  obtain ⟨hv, hbp_v, hoff_v⟩ := hs'_sub v hv'
                  have hvuP : v ≠ uP := fun h => by subst h; simp [hs'_act] at hv'
                  have hne_op : op ≠ c := fun h => by
                    subst h
                    have heq := sidon_offset_inj hsid
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP_act⟩)
                      (hoff_v.symm.trans hv_off')
                    exact hvuP heq
                  rw [hbp_v, hs'_bp] at hv_lt'
                  exact ⟨⟨v, hv, hoff_v.symm.trans hv_off', hv_lt'⟩, hne_op⟩
              · have hfa : nd.sidon.active ⟨u, hu⟩ = false := Bool.eq_false_iff.mpr ha
                simp only [expectedLtOffRow_eq]; simp [hu, hs'_act, hfin, hfa]
        · -- Branch: `bp` STILL occurs among remaining keys; `nd.sidon` unchanged!
          simp only [hcol0, ↓reduceIte]
          have hex_bp : ∃ i j : Fin B, Function.update nd.active slot false i = true ∧
              Function.update nd.active slot false j = true ∧ i ≠ j ∧
              highestDiff w (nd.keys i) (nd.keys j) = bp := by
            by_contra hno; exact hcol0 (hcol_zero_iff.mpr hno)
          have hbits' : ∀ b, (∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.bitPos u = b) ↔
              (∃ i j : Fin B, Function.update nd.active slot false i = true ∧
                Function.update nd.active slot false j = true ∧ i ≠ j ∧
                highestDiff w (nd.keys i) (nd.keys j) = b) := by
            intro b; constructor
            · rintro ⟨u, hu, hbp_u⟩
              by_cases hb_bp : b = bp
              · subst hb_bp; exact hex_bp
              · obtain ⟨i, j, hi, hj, hij, hdiff⟩ := (hbits b).mp ⟨u, hu, hbp_u⟩
                by_cases his : i = slot
                · subst his
                  have hji : j ≠ i := hij.symm
                  obtain ⟨m, hm', hmj, hdm⟩ := (hpath_del j hj hji b).mpr
                    ⟨⟨i, hi, hji.symm, by rw [highestDiff_comm]; exact hdiff⟩, fun h => hb_bp h.2⟩
                  exact ⟨j, m, by simp [hji, hj], hm', hmj.symm, hdm⟩
                · by_cases hjs : j = slot
                  · subst hjs
                    obtain ⟨m, hm', hmi, hdm⟩ := (hpath_del i hi his b).mpr
                      ⟨⟨j, hj, hij.symm, hdiff⟩, fun h => hb_bp h.2⟩
                    exact ⟨i, m, by simp [his, hi], hm', hmi.symm, hdm⟩
                  · exact ⟨i, j, by simp [his, hi], by simp [hjs, hj], hij, hdiff⟩
            · rintro ⟨i, j, hi', hj', hij, hdiff⟩
              have his : i ≠ slot := fun h => by subst h; simp at hi'
              have hjs : j ≠ slot := fun h => by subst h; simp at hj'
              exact (hbits b).mpr ⟨i, j, by simpa [his] using hi', by simpa [hjs] using hj',
                hij, hdiff⟩
          have hcd := hcare_dir_match nd.sidon hsid (fun _ hu => ⟨hu, rfl, rfl⟩)
            (fun _ hu _ => hu) (fun h => by rw [huP_act] at h; exact Bool.noConfusion h)
            { active := Function.update nd.active slot false, keys := nd.keys,
              activeRows := nd.activeRows - 1 <<< (slot.val * (M + 1)), sidon := nd.sidon,
              sidonRows := nd.sidonRows, bitPosVec := nd.bitPosVec, care := care', dir := dir',
              offBitMat := nd.offBitMat, ltOffMat := nd.ltOffMat } rfl rfl rfl
          exact ⟨hbd', hdist', hsid, hbits', hactR', hsR, hbpV, hcd.1, hcd.2, hoffM, hltM⟩

/-! ## Section 4: Concrete Non-Degenerate Witness -/

private theorem fusionMaxNode_witness_aux (B w : ℕ) (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (hbw : 2 * w < 2 ^ sidonMod B) (s0 s1 : Fin B) (hne : s0 ≠ s1) :
    let nd0 := FusionMaxNode.empty B w
    let nd1 := nd0.insert s0 100
    let nd2 := nd1.insert s1 500
    let nd3 := nd2.delete s1
    nd2.Inv ∧ nd2.findMax = some s1 ∧ nd3.Inv ∧ nd3.findMax = some s0 := by
  have hw10 : 10 ≤ 2 * w := by
    have hB6 : 1 ≤ B ^ 6 := Nat.one_le_pow 6 B (by omega)
    omega
  have h100 : 100 < 2 ^ (2 * w) := by
    calc 100 < 2 ^ 10 := by decide
      _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) hw10
  have h500 : 500 < 2 ^ (2 * w) := by
    calc 500 < 2 ^ 10 := by decide
      _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) hw10
  have h0 : (FusionMaxNode.empty B w).Inv := FusionMaxNode.inv_empty B w
  have h1 : ((FusionMaxNode.empty B w).insert s0 100).Inv :=
    FusionMaxNode.insert_inv hB hw hbw h0 rfl h100
      (fun _ hi => by simp at hi)
  set nd1 := (FusionMaxNode.empty B w).insert s0 100
  have hact1 : nd1.active s1 = false := by
    rw [FusionMaxNode.insert_active, Function.update_of_ne hne.symm]; rfl
  have hfresh1 : ∀ i : Fin B, nd1.active i = true → nd1.keys i ≠ 500 := by
    intro i hi
    rw [FusionMaxNode.insert_active] at hi
    rw [FusionMaxNode.insert_keys]
    by_cases hi0 : i = s0
    · subst hi0; simp
    · rw [Function.update_of_ne hi0] at hi; simp at hi
  have h2 : (nd1.insert s1 500).Inv :=
    FusionMaxNode.insert_inv hB hw hbw h1 hact1 h500 hfresh1
  set nd2 := nd1.insert s1 500
  have hmax2 : nd2.findMax = some s1 := by
    have hfm := FusionMaxNode.findMax_spec hB hw h2
    cases hf : nd2.findMax with
    | none =>
      rw [hf] at hfm
      have h1a : nd2.active s1 = true := by rw [FusionMaxNode.insert_active]; simp
      rw [hfm s1] at h1a; exact Bool.noConfusion h1a
    | some i₀ =>
      rw [hf] at hfm
      refine congrArg some ?_
      have hle := hfm.2 s1 (by rw [FusionMaxNode.insert_active]; simp)
      by_cases hi1 : i₀ = s1
      · exact hi1
      · have hi0 : i₀ = s0 := by
          have ha2 := hfm.1
          rw [FusionMaxNode.insert_active, Function.update_of_ne hi1,
            FusionMaxNode.insert_active] at ha2
          by_contra hne0
          rw [Function.update_of_ne hne0] at ha2; simp at ha2
        rw [hi0] at hle
        have hk0 : nd2.keys s0 = 100 := by
          rw [FusionMaxNode.insert_keys, Function.update_of_ne hne,
            FusionMaxNode.insert_keys, Function.update_self]
        have hk1 : nd2.keys s1 = 500 := by
          rw [FusionMaxNode.insert_keys, Function.update_self]
        omega
  have h3 : (nd2.delete s1).Inv := FusionMaxNode.delete_inv hB hw hbw h2 s1
  set nd3 := nd2.delete s1
  have hmax3 : nd3.findMax = some s0 := by
    have hfm := FusionMaxNode.findMax_spec hB hw h3
    cases hf : nd3.findMax with
    | none =>
      rw [hf] at hfm
      have h0a : nd3.active s0 = true := by
        rw [FusionMaxNode.delete_active h2, ite_eq_right_iff.mpr (fun h => absurd h hne),
          FusionMaxNode.insert_active, Function.update_of_ne hne,
          FusionMaxNode.insert_active, Function.update_self]
      rw [hfm s0] at h0a; exact Bool.noConfusion h0a
    | some i₀ =>
      rw [hf] at hfm
      refine congrArg some ?_
      have ha3 := hfm.1
      rw [FusionMaxNode.delete_active h2] at ha3
      by_cases hi1 : i₀ = s1
      · simp [hi1] at ha3
      · simp only [hi1, ↓reduceIte] at ha3
        rw [FusionMaxNode.insert_active, Function.update_of_ne hi1,
          FusionMaxNode.insert_active] at ha3
        by_contra hne0
        rw [Function.update_of_ne hne0] at ha3; simp at ha3
  exact ⟨h2, hmax2, h3, hmax3⟩

/-- Non-degenerate witness instantiating `FusionMaxNode 2 262144`: inserts two distinct keys
`100` and `500`, verifies `findMax_spec` returns slot `1` (key `500`), deletes slot `1`, and
verifies `findMax_spec` returns slot `0` (key `100`). -/
theorem fusionMaxNode_nonvacuity_witness :
    let B := 2
    let w := 4096 * B ^ 6
    let nd0 := FusionMaxNode.empty B w
    let nd1 := nd0.insert ⟨0, by decide⟩ 100
    let nd2 := nd1.insert ⟨1, by decide⟩ 500
    let nd3 := nd2.delete ⟨1, by decide⟩
    nd2.Inv ∧ nd2.findMax = some ⟨1, by decide⟩ ∧
    nd3.Inv ∧ nd3.findMax = some ⟨0, by decide⟩ :=
  fusionMaxNode_witness_aux 2 (4096 * 2 ^ 6) le_rfl le_rfl
    (by
      have hge : 20 ≤ sidonMod 2 := by decide
      calc 2 * (4096 * 2 ^ 6) = 524288 := by decide
        _ < 2 ^ 20 := by decide
        _ ≤ 2 ^ sidonMod 2 := Nat.pow_le_pow_right (by decide) hge)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

end Papers.arxiv_1803_09675
