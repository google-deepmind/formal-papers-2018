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

public import Papers.arxiv_1803_09675.FusionMaxNodeHelpers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of Dynamic `FusionMaxNode.insert`

This module proves exact operational semantics and full invariant preservation for `O(1)` Word-RAM
insertion into `FusionMaxNode B w`.

## Main results

* `FusionMaxNode.insert_active`, `FusionMaxNode.insert_keys`, `FusionMaxNode.insert_inv`:
  full correctness and invariant preservation for `O(1)` dynamic insertion.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 2: `FusionMaxNode.insert` and Invariant Preservation -/

/-- `O(1)` Word-RAM insertion of a fresh key `x < 2 ^ (2 * w)` into inactive `slot : Fin B`. -/
@[expose] def FusionMaxNode.insert {B w : ℕ} (nd : FusionMaxNode B w)
    (slot : Fin B) (x : ℕ) : FusionMaxNode B w :=
  let M := sidonMod B
  let act' := Function.update nd.active slot true
  let keys' := Function.update nd.keys slot x
  let actRows' := nd.activeRows ||| (1 <<< (slot.val * (M + 1)))
  match nd.locate x with
  | none =>
    { nd with active := act', keys := keys', activeRows := actRows' }
  | some iWalk =>
    let dNew := highestDiff w x (nd.keys iWalk)
    let (ltRows, eqRows, gtRows) := compareBitPosVec B M nd.sidonRows nd.bitPosVec dNew
    let refCare := getRow M nd.care iWalk.val
    let refDir := getRow M nd.dir iWalk.val
    let gtM := collapseDisjointRows B M (expandRowFlags M gtRows &&& nd.offBitMat)
    let subRows := nd.subRowsMask refCare refDir gtM
    -- Either reuse existing slot `u_d` for `dNew` or add `dNew` to `sidon` (moving ≤ 2 columns).
    let (sidon', sidonRows', bitPosVec', care1, dir1, offMat1, ltMat1, offNew, gtM') :=
      if eqRows ≠ 0 then
        let uIdx := MSB.widthMSB w eqRows / (M + 1)
        let offExisting :=
          if hu : uIdx < B then nd.sidon.offset ⟨uIdx, hu⟩ else 0
        (nd.sidon, nd.sidonRows, nd.bitPosVec, nd.care, nd.dir, nd.offBitMat, nd.ltOffMat,
          offExisting, gtM)
      else
        let uNew := findFreeSlot w M nd.sidonRows slot
        let (s', offN, moves) := nd.sidon.addBit uNew dNew
        let sRows' := nd.sidonRows ||| (1 <<< (uNew.val * (M + 1)))
        let bp' := nd.bitPosVec + dNew * 2 ^ (uNew.val * (M + 1))
        let c1 := applyColMoves B M nd.care moves
        let d1 := applyColMoves B M nd.dir moves
        let o1 := applyColMoves B M nd.offBitMat moves ||| (2 ^ offN * 2 ^ (uNew.val * (M + 1)))
        let ltRowNew := collapseDisjointRows B M (expandRowFlags M ltRows &&& o1)
        let l1 := (applyColMoves B M nd.ltOffMat moves ||| (gtRows <<< offN)) |||
          (ltRowNew * 2 ^ (uNew.val * (M + 1)))
        let gtM_new := collapseDisjointRows B M (expandRowFlags M gtRows &&& o1)
        (s', sRows', bp', c1, d1, o1, l1, offN, gtM_new)
    let refCare' := getRow M care1 iWalk.val
    let refDir' := getRow M dir1 iWalk.val
    let slotCare := (refCare' &&& gtM') ||| (2 ^ offNew)
    let xBit := x.testBit dNew
    let slotDir := (refDir' &&& gtM') ||| (if xBit then 2 ^ offNew else 0)
    let care' := (care1 ||| (subRows <<< offNew)) ||| (slotCare * 2 ^ (slot.val * (M + 1)))
    let dir' := (dir1 ||| (if !xBit then subRows <<< offNew else 0)) |||
      (slotDir * 2 ^ (slot.val * (M + 1)))
    { active := act'
      keys := keys'
      activeRows := actRows'
      sidon := sidon'
      sidonRows := sidonRows'
      bitPosVec := bitPosVec'
      care := care'
      dir := dir'
      offBitMat := offMat1
      ltOffMat := ltMat1 }

theorem FusionMaxNode.insert_active {B w : ℕ} (nd : FusionMaxNode B w) (slot : Fin B) (x : ℕ) :
    (nd.insert slot x).active = Function.update nd.active slot true := by
  unfold FusionMaxNode.insert
  cases nd.locate x <;> rfl

theorem FusionMaxNode.insert_keys {B w : ℕ} (nd : FusionMaxNode B w) (slot : Fin B) (x : ℕ) :
    (nd.insert slot x).keys = Function.update nd.keys slot x := by
  unfold FusionMaxNode.insert
  cases nd.locate x <;> rfl

/-- Full invariant preservation for `O(1)` Word-RAM insertion into `FusionMaxNode B w`. -/
theorem FusionMaxNode.insert_inv {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    (hbw : 2 * w < 2 ^ sidonMod B) {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {slot : Fin B} (hslot : nd.active slot = false) {x : ℕ} (hx : x < 2 ^ (2 * w))
    (hfresh : ∀ i : Fin B, nd.active i = true → nd.keys i ≠ x) :
    (nd.insert slot x).Inv := by
  have ⟨hbd, hdist, hsid, hbits, hactR, hsR, hbpV, hcare, hdir, hoffM, hltM⟩ := hinv
  set M := sidonMod B
  have hM : 1 ≤ M := sidonMod_pos B
  have hfit : (M + 1) * B ≤ w := by
    have h1 := sidon_mat_fits hB hw
    change B * (M + 1) < w at h1
    rw [Nat.mul_comm]; omega
  have hloc := FusionMaxNode.locate_spec hB hw hinv hx hfresh
  have hactR' : nd.activeRows ||| (1 <<< (slot.val * (M + 1))) =
      packMask B M (fun i => if h : i < B then Function.update nd.active slot true ⟨i, h⟩
        else false) := by
    rw [hactR, packMask_or_unit_row _ slot (by simp [slot.isLt, hslot])]
    refine packMask_congr fun i hi => ?_
    simp only [hi, ↓reduceDIte]
    by_cases his : i = slot.val
    · have hfin : (⟨i, hi⟩ : Fin B) = slot := Fin.ext his
      simp [his]
    · have hfin : (⟨i, hi⟩ : Fin B) ≠ slot := fun h => his (congrArg Fin.val h)
      simp [his, hfin]
  have hbd' : ∀ i : Fin B, Function.update nd.active slot true i = true →
      Function.update nd.keys slot x i < 2 ^ (2 * w) := fun i hi => by
    by_cases his : i = slot
    · subst his; simp [hx]
    · simp only [Function.update_of_ne his] at hi ⊢; exact hbd i hi
  have hdist' : ∀ i j : Fin B, Function.update nd.active slot true i = true →
      Function.update nd.active slot true j = true → i ≠ j →
      Function.update nd.keys slot x i ≠ Function.update nd.keys slot x j := fun i j hi hj hij => by
    by_cases his : i = slot
    · subst his; have hjs : j ≠ i := hij.symm
      simp only [Function.update_self, Function.update_of_ne hjs] at hj ⊢
      exact (hfresh j hj).symm
    · by_cases hjs : j = slot
      · subst hjs
        simp only [Function.update_self, Function.update_of_ne his] at hi ⊢
        exact hfresh i hi
      · simp only [Function.update_of_ne his, Function.update_of_ne hjs] at hi hj ⊢
        exact hdist i j hi hj hij
  unfold FusionMaxNode.insert
  cases hloc_eq : nd.locate x with
  | none =>
    rw [hloc_eq] at hloc
    dsimp only
    refine ⟨hbd', hdist', hsid, ?_, hactR', hsR, hbpV, ?_, ?_, hoffM, hltM⟩
    · intro b
      rw [hbits b]
      constructor
      · rintro ⟨i, j, hi, _, _, _⟩; rw [hloc i] at hi; exact Bool.noConfusion hi
      · rintro ⟨i, j, hi, hj, hij, _⟩
        by_cases his : i = slot
        · subst his; have hjs : j ≠ i := hij.symm
          simp only [Function.update_of_ne hjs, hloc j] at hj; exact Bool.noConfusion hj
        · simp only [Function.update_of_ne his, hloc i] at hi; exact Bool.noConfusion hi
    · rw [hcare]; refine packRadix_congr fun i hi => ?_
      simp only [expectedCareRow_eq, hi, ↓reduceDIte]
      by_cases his : (⟨i, hi⟩ : Fin B) = slot
      · simp only [his, hslot, Function.update_self, Bool.false_eq_true, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun u hu => ?_
        obtain ⟨_, j, hj, hjs, _⟩ := (Finset.mem_filter.mp hu).2
        simp only [Function.update_of_ne hjs, hloc j] at hj; exact Bool.noConfusion hj
      · simp [Function.update_of_ne his, hloc ⟨i, hi⟩]
    · rw [hdir]; refine packRadix_congr fun i hi => ?_
      simp only [expectedDirRow_eq, hi, ↓reduceDIte]
      by_cases his : (⟨i, hi⟩ : Fin B) = slot
      · simp only [his, hslot, Function.update_self, Bool.false_eq_true, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun u hu => ?_
        obtain ⟨_, _, j, hj, hjs, _⟩ := (Finset.mem_filter.mp hu).2
        simp only [Function.update_of_ne hjs, hloc j] at hj; exact Bool.noConfusion hj
      · simp [Function.update_of_ne his, hloc ⟨i, hi⟩]
  | some iWalk =>
    rw [hloc_eq] at hloc
    obtain ⟨hiW, hwalk_agree, hwalk_lcp⟩ := hloc
    dsimp only
    set dNew := highestDiff w x (nd.keys iWalk)
    have hxiW : x ≠ nd.keys iWalk := (hfresh iWalk hiW).symm
    have hdNew_lt : dNew < 2 * w := highestDiff_lt hx (hbd iWalk hiW) hxiW
    have hdNew_lt_M : dNew + 1 < 2 ^ M := by omega
    have hiW_ne_slot : iWalk ≠ slot := fun h => by
      subst h; rw [hslot] at hiW; exact Bool.noConfusion hiW
    -- Strict dichotomy: no active key `j ≠ iWalk` has `highestDiff (keys iWalk) (keys j) = dNew`.
    have hdNew_not_iW : ∀ j : Fin B, nd.active j = true → j ≠ iWalk →
        highestDiff w (nd.keys iWalk) (nd.keys j) ≠ dNew := fun j hj hji heq => by
      obtain ⟨u, hu_act, hu_bp⟩ := (hbits dNew).mpr ⟨iWalk, j, hiW, hj, Ne.symm hji, heq⟩
      have hagr := hwalk_agree u hu_act ⟨j, hj, hji, heq.trans hu_bp.symm⟩
      rw [hu_bp] at hagr
      exact highestDiff_testBit_ne hx (hbd iWalk hiW) hxiW hagr
    -- Pairwise `highestDiff` between `x` and any active key `j`.
    have hdiff_x : ∀ j : Fin B, nd.active j = true →
        (j = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys j) < dNew →
          highestDiff w x (nd.keys j) = dNew) ∧
        (j ≠ iWalk ∧ dNew < highestDiff w (nd.keys iWalk) (nd.keys j) →
          highestDiff w x (nd.keys j) = highestDiff w (nd.keys iWalk) (nd.keys j)) := by
      intro j hj
      constructor
      · rintro (rfl | hlt)
        · rfl
        · by_cases hji' : j = iWalk
          · subst hji'; rfl
          · exact highestDiff_ultrametric_gt hx (hbd iWalk hiW) (hbd j hj) hxiW
              (hdist iWalk j hiW hj (Ne.symm hji')) hlt
      · rintro ⟨hji, hgt⟩
        have hult := highestDiff_ultrametric_gt (hbd j hj) (hbd iWalk hiW) hx
          (hdist j iWalk hj hiW hji) hxiW.symm
          (by rw [highestDiff_comm w (nd.keys iWalk) x,
            highestDiff_comm w (nd.keys j) (nd.keys iWalk)];
              exact hgt)
        rw [highestDiff_comm w x (nd.keys j), hult, highestDiff_comm]
    -- Evaluate `compareBitPosVec`, `refCare`, `refDir`, `gtM`, `subRows`.
    have hbp_lt : ∀ u < B, (if h : u < B then if nd.sidon.active ⟨u, h⟩ = true then
        nd.sidon.bitPos ⟨u, h⟩ else 0 else 0) < 2 ^ M := fun u hu => by
      simp only [hu, ↓reduceDIte]
      split_ifs with ha
      · exact (hsid.1 ⟨u, hu⟩ ha).1.trans hbw
      · exact Nat.two_pow_pos _
    have hcmp : compareBitPosVec B M nd.sidonRows nd.bitPosVec dNew =
        (packMask B M (fun u => if h : u < B then
            nd.sidon.active ⟨u, h⟩ && decide (nd.sidon.bitPos ⟨u, h⟩ < dNew) else false),
         packMask B M (fun u => if h : u < B then
            nd.sidon.active ⟨u, h⟩ && decide (nd.sidon.bitPos ⟨u, h⟩ = dNew) else false),
         packMask B M (fun u => if h : u < B then
            nd.sidon.active ⟨u, h⟩ && decide (dNew < nd.sidon.bitPos ⟨u, h⟩) else false)) := by
      rw [hsR, hbpV, compareBitPosVec_spec hdNew_lt_M _ _ hbp_lt]
      refine Prod.ext (packMask_congr fun u hu => ?_)
        (Prod.ext (packMask_congr fun u hu => ?_) (packMask_congr fun u hu => ?_))
      all_goals simp only [hu, ↓reduceDIte]; cases nd.sidon.active ⟨u, hu⟩ <;> simp
    set ltRows := packMask B M (fun u => if h : u < B then
      nd.sidon.active ⟨u, h⟩ && decide (nd.sidon.bitPos ⟨u, h⟩ < dNew) else false)
    set eqRows := packMask B M (fun u => if h : u < B then
      nd.sidon.active ⟨u, h⟩ && decide (nd.sidon.bitPos ⟨u, h⟩ = dNew) else false)
    set gtRows := packMask B M (fun u => if h : u < B then
      nd.sidon.active ⟨u, h⟩ && decide (dNew < nd.sidon.bitPos ⟨u, h⟩) else false)
    have hrefC : getRow M nd.care iWalk.val = expectedCareRow nd iWalk.val := by
      rw [hcare]; exact getRow_packRadix _ (fun i _ => expectedCareRow_lt hinv i) iWalk.isLt
    have hrefD : getRow M nd.dir iWalk.val = expectedDirRow nd iWalk.val := by
      rw [hdir]; exact getRow_packRadix _ (fun i _ => expectedDirRow_lt hinv i) iWalk.isLt
    have hgtM_eq : collapseDisjointRows B M (expandRowFlags M gtRows &&& nd.offBitMat) =
        nd.gtBitMask dNew := by
      rw [FusionMaxNode.gtBitMask_eq]; dsimp only; rw [hcmp]
    have hgtM_spec := FusionMaxNode.gtBitMask_spec hB hbw hinv hdNew_lt
    set gtM := nd.gtBitMask dNew
    have hsubR : nd.subRowsMask (expectedCareRow nd iWalk.val) (expectedDirRow nd iWalk.val) gtM =
        packMask B M (fun j => if h : j < B then
          nd.active ⟨j, h⟩ &&
            decide (⟨j, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨j, h⟩) < dNew)
          else false) := by
      rw [FusionMaxNode.subRowsMask_spec hinv (expectedCareRow_lt hinv _)
        (expectedDirRow_lt hinv _) hgtM_spec.1]
      refine packMask_congr fun j hj => ?_
      simp only [hj, ↓reduceDIte]
      cases hja : nd.active ⟨j, hj⟩
      · simp
      · simp only [Bool.true_and]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [decide_eq_true_eq]
        rw [← subtree_iff_mask_eq hinv hiW hgtM_spec.2 hja]
        constructor
        · rintro (rfl | hle)
          · exact Or.inl rfl
          · by_cases hji : (⟨j, hj⟩ : Fin B) = iWalk
            · exact Or.inl hji
            · exact Or.inr (lt_of_le_of_ne hle (hdNew_not_iW ⟨j, hj⟩ hja hji))
        · rintro (rfl | hlt)
          · exact Or.inl rfl
          · exact Or.inr (le_of_lt hlt)
    set subRows := packMask B M (fun j => if h : j < B then
      nd.active ⟨j, h⟩ &&
        decide (⟨j, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨j, h⟩) < dNew)
      else false)
    -- Rewrite the `compareBitPosVec`, `refCare`, `refDir`, `gtM`, `subRows` let-bindings!
    rw [hcmp, hrefC, hrefD, hgtM_eq, hsubR]
    dsimp only
    -- Unified specification of the 9-tuple produced by the `if eqRows ≠ 0` branch!
    set tup :=
      if eqRows ≠ 0 then
        let uIdx := MSB.widthMSB w eqRows / (M + 1)
        let offExisting := if hu : uIdx < B then nd.sidon.offset ⟨uIdx, hu⟩ else 0
        (nd.sidon, nd.sidonRows, nd.bitPosVec, nd.care, nd.dir, nd.offBitMat, nd.ltOffMat,
          offExisting, gtM)
      else
        let uNew := findFreeSlot w M nd.sidonRows slot
        let (s', offN, moves) := nd.sidon.addBit uNew dNew
        let sRows' := nd.sidonRows ||| (1 <<< (uNew.val * (M + 1)))
        let bp' := nd.bitPosVec + dNew * 2 ^ (uNew.val * (M + 1))
        let c1 := applyColMoves B M nd.care moves
        let d1 := applyColMoves B M nd.dir moves
        let o1 := applyColMoves B M nd.offBitMat moves ||| (2 ^ offN * 2 ^ (uNew.val * (M + 1)))
        let ltRowNew := collapseDisjointRows B M (expandRowFlags M ltRows &&& o1)
        let l1 := (applyColMoves B M nd.ltOffMat moves ||| (gtRows <<< offN)) |||
          (ltRowNew * 2 ^ (uNew.val * (M + 1)))
        let gtM_new := collapseDisjointRows B M (expandRowFlags M gtRows &&& o1)
        (s', sRows', bp', c1, d1, o1, l1, offN, gtM_new)
    have htup :
        let s' := tup.1
        let sR' := tup.2.1
        let bp' := tup.2.2.1
        let c1 := tup.2.2.2.1
        let d1 := tup.2.2.2.2.1
        let o1 := tup.2.2.2.2.2.1
        let l1 := tup.2.2.2.2.2.2.1
        let offNew := tup.2.2.2.2.2.2.2.1
        let gtM' := tup.2.2.2.2.2.2.2.2
        SidonInv s' ∧
        (∃ uD : Fin B, s'.active uD = true ∧ s'.bitPos uD = dNew ∧ s'.offset uD = offNew) ∧
        offNew < M ∧
        (∀ b, (∃ u : Fin B, s'.active u = true ∧ s'.bitPos u = b) ↔
          (b = dNew ∨ ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.bitPos u = b)) ∧
        sR' = packMask B M (fun u => if h : u < B then s'.active ⟨u, h⟩ else false) ∧
        bp' = packRadix (2 ^ (M + 1)) B (fun u => if h : u < B then
          if s'.active ⟨u, h⟩ = true then s'.bitPos ⟨u, h⟩ else 0 else 0) ∧
        o1 = packRadix (2 ^ (M + 1)) B (fun u => if hu : u < B then
          if s'.active ⟨u, hu⟩ = true then 2 ^ s'.offset ⟨u, hu⟩ else 0 else 0) ∧
        l1 = packRadix (2 ^ (M + 1)) B (fun u => if hu : u < B then
          if s'.active ⟨u, hu⟩ = true then
            ∑ v ∈ Finset.univ.filter (fun v : Fin B =>
              s'.active v = true ∧ s'.bitPos v < s'.bitPos ⟨u, hu⟩), 2 ^ s'.offset v
          else 0 else 0) ∧
        (∃ c1r : ℕ → ℕ, (∀ i < B, c1r i < 2 ^ M) ∧ c1 = packRadix (2 ^ (M + 1)) B c1r ∧
          (∀ i : Fin B, nd.active i = false → c1r i.val = 0) ∧
          (∀ i : Fin B, nd.active i = true → ∀ c < M, (c1r i.val).testBit c =
            decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧
              ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
                highestDiff w (nd.keys i) (nd.keys j) = s'.bitPos u))) ∧
        (∃ d1r : ℕ → ℕ, (∀ i < B, d1r i < 2 ^ M) ∧ d1 = packRadix (2 ^ (M + 1)) B d1r ∧
          (∀ i : Fin B, nd.active i = false → d1r i.val = 0) ∧
          (∀ i : Fin B, nd.active i = true → ∀ c < M, (d1r i.val).testBit c =
            decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧
              (nd.keys i).testBit (s'.bitPos u) = true ∧
              ∃ j : Fin B, nd.active j = true ∧ j ≠ i ∧
                highestDiff w (nd.keys i) (nd.keys j) = s'.bitPos u))) ∧
        gtM' < 2 ^ M ∧
        (∀ c < M, gtM'.testBit c =
          decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧ dNew < s'.bitPos u)) := by
      by_cases heq0 : eqRows ≠ 0
      · -- Branch A: `dNew` is already active in `nd.sidon`!
        have htup_eq : tup =
            (nd.sidon, nd.sidonRows, nd.bitPosVec, nd.care, nd.dir, nd.offBitMat, nd.ltOffMat,
              (if hu : MSB.widthMSB w eqRows / (M + 1) < B then
                nd.sidon.offset ⟨MSB.widthMSB w eqRows / (M + 1), hu⟩ else 0), gtM) := by
          dsimp only [tup]; rw [ite_eq_left_iff]; intro h; exact absurd heq0 h
        rw [htup_eq]; dsimp only
        have heq_lt_w : eqRows < 2 ^ w :=
          (packMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit)
        rw [MSB.widthMSB_eq_log2 heq_lt_w]
        have hlog : (packMask B M (fun u => if h : u < B then
            nd.sidon.active ⟨u, h⟩ && decide (nd.sidon.bitPos ⟨u, h⟩ = dNew) else false)).testBit
            eqRows.log2 = true := log2_testBit_true heq0
        rw [packMask_testBit] at hlog
        by_cases hc : eqRows.log2 < (M + 1) * B ∧ eqRows.log2 % (M + 1) = 0
        · simp only [hc.1, hc.2, and_self, ↓reduceIte] at hlog
          have hu_lt : eqRows.log2 / (M + 1) < B :=
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact hc.1)
          simp only [hu_lt, ↓reduceDIte] at hlog ⊢
          set uD : Fin B := ⟨eqRows.log2 / (M + 1), hu_lt⟩
          have huD_act : nd.sidon.active uD = true := (Bool.and_eq_true _ _ ▸ hlog).1
          have huD_bp : nd.sidon.bitPos uD = dNew :=
            of_decide_eq_true (Bool.and_eq_true _ _ ▸ hlog).2
          refine ⟨hsid, ⟨uD, huD_act, huD_bp, rfl⟩, (hsid.1 uD huD_act).2, ?_, hsR, hbpV,
            hoffM, hltM, ?_, ?_, hgtM_spec.1, fun c _ => hgtM_spec.2 c⟩
          · intro b; constructor
            · intro h; exact Or.inr h
            · rintro (rfl | h)
              · exact ⟨uD, huD_act, huD_bp⟩
              · exact h
          · exact ⟨expectedCareRow nd, fun i _ => expectedCareRow_lt hinv i, hcare,
              fun i hi => by rw [expectedCareRow_eq]; simp [i.isLt, hi],
              fun i hi c _ => expectedCareRow_testBit hinv hi c⟩
          · exact ⟨expectedDirRow nd, fun i _ => expectedDirRow_lt hinv i, hdir,
              fun i hi => by rw [expectedDirRow_eq]; simp [i.isLt, hi],
              fun i hi c _ => expectedDirRow_testBit hinv hi c⟩
        · simp only [hc, ↓reduceIte] at hlog; exact Bool.noConfusion hlog
      · -- Branch B: `dNew` is NOT in `nd.sidon`; allocate a free slot `uNew` and call `addBit`!
        have heq_zero : eqRows = 0 := Classical.not_not.mp heq0
        have hdNew_fresh : ∀ u : Fin B, nd.sidon.active u = true → nd.sidon.bitPos u ≠ dNew := by
          intro u hu hbp_eq
          have hb : eqRows.testBit ((M + 1) * u.val) = false := by rw [heq_zero, Nat.zero_testBit]
          have hcond : (M + 1) * u.val < (M + 1) * B ∧ (M + 1) * u.val % (M + 1) = 0 :=
            ⟨Nat.mul_lt_mul_of_pos_left u.isLt (Nat.succ_pos M), Nat.mul_mod_right _ _⟩
          rw [show eqRows = packMask B M (fun v => if h : v < B then
              nd.sidon.active ⟨v, h⟩ && decide (nd.sidon.bitPos ⟨v, h⟩ = dNew) else false)
            from rfl, packMask_testBit] at hb
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte,
            Nat.mul_div_right _ (Nat.succ_pos M), u.isLt, ↓reduceDIte, hu, hbp_eq,
            decide_true, Bool.and_true] at hb
          exact Bool.noConfusion hb
        -- Prove a free slot exists in `nd.sidon` via `card_branchingBits_lt`!
        have hex_free : ∃ u < B, (if h : u < B then nd.sidon.active ⟨u, h⟩ else false) = false := by
          let A_keys := (Finset.univ.filter fun i : Fin B => nd.active i = true).image nd.keys
          have hA_ne : A_keys.Nonempty :=
            ⟨nd.keys iWalk, Finset.mem_image.mpr
              ⟨iWalk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiW⟩, rfl⟩⟩
          have hA_bd : ∀ a ∈ A_keys, a < 2 ^ (2 * w) := fun a ha => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
            exact hbd i (Finset.mem_filter.mp hi).2
          have hA_card : A_keys.card < B := by
            have hsub : Finset.univ.filter (fun i : Fin B => nd.active i = true) ⊂ Finset.univ := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
              have hmem : slot ∈ Finset.univ.filter (fun i : Fin B => nd.active i = true) :=
                heq.symm ▸ Finset.mem_univ slot
              rw [(Finset.mem_filter.mp hmem).2] at hslot; exact Bool.noConfusion hslot
            calc A_keys.card ≤ (Finset.univ.filter fun i : Fin B => nd.active i = true).card :=
                  Finset.card_image_le
              _ < (Finset.univ : Finset (Fin B)).card := Finset.card_lt_card hsub
              _ = B := Fintype.card_fin B
          have hD_lt := card_branchingBits_lt A_keys hA_ne hA_bd
          let S_sid := Finset.univ.filter fun u : Fin B => nd.sidon.active u = true
          have hS_inj : Set.InjOn nd.sidon.bitPos (S_sid : Set (Fin B)) := fun a ha b hb heq => by
            by_contra hne
            exact hsid.2.1 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne heq
          have hS_sub : S_sid.image nd.sidon.bitPos ⊆
              ((A_keys ×ˢ A_keys).filter fun p => p.1 ≠ p.2).image
                fun p => highestDiff w p.1 p.2 := fun b hb => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨i, j, hi, hj, hij, hdiff⟩ := (hbits (nd.sidon.bitPos u)).mp
              ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩
            exact Finset.mem_image.mpr ⟨(nd.keys i, nd.keys j), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩,
                 Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩,
               hdist i j hi hj hij⟩, hdiff⟩
          have hS_lt : S_sid.card < B := by
            calc S_sid.card = (S_sid.image nd.sidon.bitPos).card :=
                  (Finset.card_image_of_injOn hS_inj).symm
              _ ≤ (((A_keys ×ˢ A_keys).filter fun p => p.1 ≠ p.2).image
                    fun p => highestDiff w p.1 p.2).card := Finset.card_le_card hS_sub
              _ < A_keys.card := hD_lt
              _ < B := hA_card
          by_contra hall
          push Not at hall
          have heq_u : S_sid = Finset.univ := by
            ext u; simp only [S_sid, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have h1 := hall u.val u.isLt
            simp only [u.isLt, ↓reduceDIte] at h1
            exact Bool.eq_true_of_not_eq_false h1
          rw [heq_u, Finset.card_univ, Fintype.card_fin] at hS_lt; omega
        have hfz := spacedFindZero_spec hfit
          (fun u => if h : u < B then nd.sidon.active ⟨u, h⟩ else false) hex_free
        set uNew := findFreeSlot w M nd.sidonRows slot
        have hfz_lt : spacedFindZero w B M nd.sidonRows < B := by rw [hsR]; exact hfz.1
        have huNew_eq : uNew.val = spacedFindZero w B M nd.sidonRows := by
          dsimp only [uNew]; rw [findFreeSlot_of_lt hfz_lt]
        have huNew_false : nd.sidon.active uNew = false := by
          have h2 := hfz.2
          simp only [hfz.1, ↓reduceDIte] at h2
          have hfin : (⟨spacedFindZero w B M (packMask B M fun u =>
              if h : u < B then nd.sidon.active ⟨u, h⟩ else false), hfz.1⟩ : Fin B) = uNew :=
            Fin.ext (by rw [huNew_eq, hsR])
          rw [← hfin]; exact h2
        -- Unpack `addBit_spec`!
        have hadd := addBit_spec hB hw hsid huNew_false hdNew_lt hdNew_fresh
        dsimp only at hadd
        set res := nd.sidon.addBit uNew dNew
        set s' := res.1
        set offN := res.2.1
        set moves := res.2.2
        obtain ⟨hs'_inv, hoffN_lt, hoffN_eq, hs'_act, hs'_bp, _, _, _, _⟩ := hadd
        have htup_eq : tup =
            (s', nd.sidonRows ||| (1 <<< (uNew.val * (M + 1))),
              nd.bitPosVec + dNew * 2 ^ (uNew.val * (M + 1)),
              applyColMoves B M nd.care moves, applyColMoves B M nd.dir moves,
              applyColMoves B M nd.offBitMat moves ||| (2 ^ offN * 2 ^ (uNew.val * (M + 1))),
              (applyColMoves B M nd.ltOffMat moves ||| (gtRows <<< offN)) |||
                (collapseDisjointRows B M (expandRowFlags M ltRows &&&
                  (applyColMoves B M nd.offBitMat moves |||
                    (2 ^ offN * 2 ^ (uNew.val * (M + 1))))) * 2 ^ (uNew.val * (M + 1))),
              offN,
              collapseDisjointRows B M (expandRowFlags M gtRows &&&
                (applyColMoves B M nd.offBitMat moves |||
                  (2 ^ offN * 2 ^ (uNew.val * (M + 1)))))) := by
          dsimp only [tup]; split_ifs; rfl
        rw [htup_eq]; dsimp only
        -- Apply `applyColMoves_addBit` to all 4 matrices!
        have hcare_supp : ∀ i < B, ∀ c, (expectedCareRow nd i).testBit c = true →
            ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c := fun i hi c hb => by
          by_cases ha : nd.active ⟨i, hi⟩ = true
          · rw [expectedCareRow_testBit hinv (i := ⟨i, hi⟩) ha c] at hb
            obtain ⟨u, hu, hoff, _⟩ := of_decide_eq_true hb
            exact ⟨u, hu, hoff⟩
          · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
            rw [expectedCareRow_eq] at hb; simp [hi, hfa] at hb
        have hdir_supp : ∀ i < B, ∀ c, (expectedDirRow nd i).testBit c = true →
            ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c := fun i hi c hb => by
          by_cases ha : nd.active ⟨i, hi⟩ = true
          · rw [expectedDirRow_testBit hinv (i := ⟨i, hi⟩) ha c] at hb
            obtain ⟨u, hu, hoff, _⟩ := of_decide_eq_true hb
            exact ⟨u, hu, hoff⟩
          · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
            rw [expectedDirRow_eq] at hb; simp [hi, hfa] at hb
        have hoff_supp : ∀ u < B, ∀ c, (expectedOffBitRow nd u).testBit c = true →
            ∃ v : Fin B, nd.sidon.active v = true ∧ nd.sidon.offset v = c := fun u hu c hb => by
          rw [expectedOffBitRow_eq] at hb; simp only [hu, ↓reduceDIte] at hb
          split_ifs at hb with ha
          · rw [Nat.testBit_two_pow] at hb
            exact ⟨⟨u, hu⟩, ha, of_decide_eq_true hb⟩
          · simp at hb
        have hlt_supp : ∀ u < B, ∀ c, (expectedLtOffRow nd u).testBit c = true →
            ∃ v : Fin B, nd.sidon.active v = true ∧ nd.sidon.offset v = c := fun u hu c hb => by
          by_cases ha : nd.sidon.active ⟨u, hu⟩ = true
          · rw [expectedLtOffRow_testBit hinv (u := ⟨u, hu⟩) ha c] at hb
            obtain ⟨v, hv, hoff, _⟩ := of_decide_eq_true hb
            exact ⟨v, hv, hoff⟩
          · have hfa : nd.sidon.active ⟨u, hu⟩ = false := Bool.eq_false_iff.mpr ha
            rw [expectedLtOffRow_eq] at hb; simp [hu, hfa] at hb
        obtain ⟨c1r, hc1r_lt, hc1_eq, hc1r_bit⟩ := applyColMoves_addBit hB hw hsid huNew_false
          hdNew_lt hdNew_fresh (expectedCareRow nd)
            (fun i _ => expectedCareRow_lt hinv i) hcare_supp
        obtain ⟨d1r, hd1r_lt, hd1_eq, hd1r_bit⟩ := applyColMoves_addBit hB hw hsid huNew_false
          hdNew_lt hdNew_fresh (expectedDirRow nd) (fun i _ => expectedDirRow_lt hinv i) hdir_supp
        obtain ⟨o1r, ho1r_lt, ho1_eq, ho1r_bit⟩ := applyColMoves_addBit hB hw hsid huNew_false
          hdNew_lt hdNew_fresh (expectedOffBitRow nd)
          (fun u _ => expectedOffBitRow_lt hinv u) hoff_supp
        obtain ⟨l1r, hl1r_lt, hl1_eq, hl1r_bit⟩ := applyColMoves_addBit hB hw hsid huNew_false
          hdNew_lt hdNew_fresh (expectedLtOffRow nd)
            (fun u _ => expectedLtOffRow_lt hinv u) hlt_supp
        -- Helper: exact `o1` matrix representation!
        have ho1r_uNew : o1r uNew.val = 0 := by
          refine Nat.eq_of_testBit_eq fun c => ?_
          rw [Nat.zero_testBit]
          by_cases hc : c < M
          · rw [ho1r_bit uNew.val uNew.isLt c hc]
            refine decide_eq_false ?_
            rintro ⟨v, _, _, hbit⟩
            rw [expectedOffBitRow_eq] at hbit; simp [uNew.isLt, huNew_false] at hbit
          · exact Nat.testBit_lt_two_pow ((ho1r_lt uNew.val uNew.isLt).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
        have ho1_final : applyColMoves B M nd.offBitMat moves |||
            (2 ^ offN * 2 ^ (uNew.val * (M + 1))) =
            packRadix (2 ^ (M + 1)) B (fun u => if hu : u < B then
              if s'.active ⟨u, hu⟩ = true then 2 ^ s'.offset ⟨u, hu⟩ else 0 else 0) := by
          rw [hoffM, ho1_eq, packRadix_or_row o1r uNew (2 ^ offN) ho1r_lt ho1r_uNew
            (Nat.pow_lt_pow_right (by decide) hoffN_lt)]
          refine packRadix_congr fun u hu => ?_
          simp only [hu, ↓reduceDIte]
          by_cases hu_eq : u = uNew.val
          · simp only [hu_eq, ↓reduceIte, hs'_act, hoffN_eq]
          · have hfin : (⟨u, hu⟩ : Fin B) ≠ uNew := fun h => hu_eq (congrArg Fin.val h)
            simp only [hu_eq, ↓reduceIte, hs'_act ⟨u, hu⟩, hfin]
            refine Nat.eq_of_testBit_eq fun c => ?_
            by_cases hc : c < M
            · rw [ho1r_bit u hu c hc]
              split_ifs with ha
              · rw [Nat.testBit_two_pow]
                refine Bool.eq_iff_iff.mpr ?_
                simp only [decide_eq_true_eq]
                constructor
                · rintro ⟨v, hv, hv_off', hbit⟩
                  rw [expectedOffBitRow_testBit (u := ⟨u, hu⟩) ha] at hbit
                  have hv_eq := sidon_offset_inj hsid
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) (of_decide_eq_true hbit)
                  rw [hv_eq]; exact hv_off'
                · intro hsc
                  refine ⟨⟨u, hu⟩, ha, hsc, ?_⟩
                  rw [expectedOffBitRow_testBit (u := ⟨u, hu⟩) ha]; simp
              · rw [Nat.zero_testBit]; refine decide_eq_false ?_
                rintro ⟨v, _, _, hbit⟩
                have hfa : nd.sidon.active ⟨u, hu⟩ = false := Bool.eq_false_iff.mpr ha
                rw [expectedOffBitRow_eq] at hbit; simp [hu, hfa] at hbit
            · have hlt_rhs : (if nd.sidon.active ⟨u, hu⟩ = true then
                  2 ^ s'.offset ⟨u, hu⟩ else 0) < 2 ^ M := by
                split_ifs with ha
                · have ha' : s'.active ⟨u, hu⟩ = true := by rw [hs'_act]; simp [hfin, ha]
                  exact Nat.pow_lt_pow_right (by decide) (hs'_inv.1 ⟨u, hu⟩ ha').2
                · exact Nat.two_pow_pos _
              rw [Nat.testBit_lt_two_pow ((ho1r_lt u hu).trans_le
                (Nat.pow_le_pow_right (by decide) (by omega))),
                Nat.testBit_lt_two_pow (hlt_rhs.trans_le
                (Nat.pow_le_pow_right (by decide) (by omega)))]
        -- Evaluate `ltRowNew` and `gtM_new` via `collapse_filter_offBit`!
        have hltNew_spec := collapse_filter_offBit (by omega) hs'_inv
          (fun u => if h : u < B then
            nd.sidon.active ⟨u, h⟩ && decide (nd.sidon.bitPos ⟨u, h⟩ < dNew) else false)
        have hgtNew_spec := collapse_filter_offBit (by omega) hs'_inv
          (fun u => if h : u < B then
            nd.sidon.active ⟨u, h⟩ && decide (dNew < nd.sidon.bitPos ⟨u, h⟩) else false)
        dsimp only at hltNew_spec hgtNew_spec
        -- Assemble all 12 conjuncts of `htup`!
        refine ⟨hs'_inv, ⟨uNew, by simp [hs'_act], by rw [hs'_bp uNew (by simp [hs'_act])]; simp,
            hoffN_eq⟩, hoffN_lt, ?_, ?_, ?_, ho1_final, ?_, ?_, ?_, ?_, ?_⟩
        · intro b; constructor
          · rintro ⟨u, hu, hbp_u⟩
            rw [hs'_bp u hu] at hbp_u
            by_cases h : u = uNew
            · left; simpa [h] using hbp_u.symm
            · right; rw [hs'_act] at hu; simp only [h, ↓reduceIte] at hu hbp_u
              exact ⟨u, hu, hbp_u⟩
          · rintro (rfl | ⟨u, hu, hbp_u⟩)
            · exact ⟨uNew, by simp [hs'_act], by rw [hs'_bp uNew (by simp [hs'_act])]; simp⟩
            · have hne : u ≠ uNew :=
              fun h => by subst h; rw [huNew_false] at hu; exact Bool.noConfusion hu
              have hu' : s'.active u = true := by rw [hs'_act]; simp [hne, hu]
              exact ⟨u, hu', by rw [hs'_bp u hu']; simp [hne, hbp_u]⟩
        · rw [hsR, packMask_or_unit_row _ uNew (by simp [uNew.isLt, huNew_false])]
          refine packMask_congr fun u hu => ?_
          simp only [hu, ↓reduceDIte, hs'_act ⟨u, hu⟩]
          by_cases h : u = uNew.val
          · simp [h]
          · have hfin : (⟨u, hu⟩ : Fin B) ≠ uNew :=
            fun h' => h (congrArg Fin.val h'); simp [h, hfin]
        · rw [hbpV, packRadix_add_row _ uNew dNew (by simp [uNew.isLt, huNew_false])]
          refine packRadix_congr fun u hu => ?_
          simp only [hu, ↓reduceDIte]
          by_cases h : u = uNew.val
          · have hfin : (⟨u, hu⟩ : Fin B) = uNew := Fin.ext h
            have ha' : s'.active uNew = true := by rw [hs'_act]; simp
            rw [hfin]; simp only [h, ↓reduceIte, ha', hs'_bp uNew ha']
          · have hfin : (⟨u, hu⟩ : Fin B) ≠ uNew := fun h' => h (congrArg Fin.val h')
            simp only [h, ↓reduceIte]
            by_cases ha : nd.sidon.active ⟨u, hu⟩ = true
            · have ha' : s'.active ⟨u, hu⟩ = true := by rw [hs'_act]; simp [hfin, ha]
              simp only [ha, ↓reduceIte, ha', hs'_bp _ ha', hfin]
            · have ha' : s'.active ⟨u, hu⟩ = false := by
                rw [hs'_act]; simp only [hfin, ↓reduceIte]; exact Bool.eq_false_iff.mpr ha
              simp [ha, ha']
        · -- `ltOffMat` update!
          rw [ho1_final, hltM, hl1_eq, shiftLeft_packMask_eq]
          have hgt_lt : ∀ u < B, (if (if h : u < B then
              nd.sidon.active ⟨u, h⟩ && decide (dNew < nd.sidon.bitPos ⟨u, h⟩) else false) = true
              then 2 ^ offN else 0) < 2 ^ M := fun _ _ => by
            split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) hoffN_lt; exact Nat.two_pow_pos _]
          rw [(packRadix_bitOp l1r _ hl1r_lt hgt_lt).2.1]
          have hl1r_uNew : l1r uNew.val = 0 := by
            refine Nat.eq_of_testBit_eq fun c => ?_
            rw [Nat.zero_testBit]
            by_cases hc : c < M
            · rw [hl1r_bit uNew.val uNew.isLt c hc]
              refine decide_eq_false ?_
              rintro ⟨_, _, _, hbit⟩
              rw [expectedLtOffRow_eq] at hbit; simp [uNew.isLt, huNew_false] at hbit
            · exact Nat.testBit_lt_two_pow ((hl1r_lt uNew.val uNew.isLt).trans_le
                (Nat.pow_le_pow_right (by decide) (by omega)))
          have hrow_uNew_0 : (l1r uNew.val ||| (if (if h : uNew.val < B then
              nd.sidon.active ⟨uNew.val, h⟩ && decide (dNew < nd.sidon.bitPos ⟨uNew.val, h⟩)
              else false) = true then 2 ^ offN else 0)) = 0 := by
            simp [hl1r_uNew, uNew.isLt, huNew_false]
          rw [packRadix_or_row _ uNew _ (fun u hu => Nat.or_lt_two_pow (hl1r_lt u hu) (hgt_lt u hu))
            hrow_uNew_0 hltNew_spec.1]
          refine packRadix_congr fun u hu => ?_
          simp only [hu, ↓reduceDIte]
          have hrhs_lt : (if s'.active ⟨u, hu⟩ = true then
              ∑ v ∈ Finset.univ.filter (fun v : Fin B =>
                s'.active v = true ∧ s'.bitPos v < s'.bitPos ⟨u, hu⟩), 2 ^ s'.offset v else 0) <
              2 ^ M := by
            split_ifs with ha'
            · exact sum_two_pow_offset_lt hs'_inv _ fun v hv => (Finset.mem_filter.mp hv).2.1
            · exact Nat.two_pow_pos _
          have hrhs_bit : ∀ ha' : s'.active ⟨u, hu⟩ = true, ∀ c,
              (∑ v ∈ Finset.univ.filter (fun v : Fin B =>
                s'.active v = true ∧ s'.bitPos v < s'.bitPos ⟨u, hu⟩),
                2 ^ s'.offset v).testBit c =
              decide (∃ v : Fin B, s'.active v = true ∧ s'.offset v = c ∧
                s'.bitPos v < s'.bitPos ⟨u, hu⟩) := fun _ c => by
            let S := Finset.univ.filter (fun v : Fin B =>
              s'.active v = true ∧ s'.bitPos v < s'.bitPos ⟨u, hu⟩)
            have hinj : Set.InjOn s'.offset (S : Set (Fin B)) := fun a ha b hb heq =>
              sidon_offset_inj hs'_inv
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩) heq
            rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨fun ⟨v, ⟨hv, hlt⟩, heq⟩ => ⟨v, hv, heq, hlt⟩,
              fun ⟨v, hv, heq, hlt⟩ => ⟨v, ⟨hv, hlt⟩, heq⟩⟩
          by_cases hu_eq : u = uNew.val
          · have hfin : (⟨u, hu⟩ : Fin B) = uNew := Fin.ext hu_eq
            have ha' : s'.active ⟨u, hu⟩ = true := by rw [hs'_act]; simp [hfin]
            have hbp_u' : s'.bitPos ⟨u, hu⟩ = dNew := by rw [hs'_bp _ ha']; simp [hfin]
            rw [ite_eq_left_iff.mpr (fun h => absurd hu_eq h),
              ite_eq_left_iff.mpr (fun h => absurd ha' h)]
            refine Nat.eq_of_testBit_eq fun c => ?_
            rw [hltNew_spec.2 c, hrhs_bit ha' c, hbp_u']
            refine Bool.eq_iff_iff.mpr ?_
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨v, hp, hv', hv_off⟩
              simp only [v.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp
              have hvu : v ≠ uNew := fun h => by
                subst h; rw [huNew_false] at hp; exact Bool.noConfusion hp.1
              exact ⟨v, hv', hv_off, by rw [hs'_bp v hv']; simp only [hvu, ↓reduceIte]; exact hp.2⟩
            · rintro ⟨v, hv', hv_off, hlt_v⟩
              have hvu : v ≠ uNew := fun h => by
                subst h; rw [hs'_bp uNew hv'] at hlt_v; simp only [↓reduceIte] at hlt_v; omega
              have hv_old : nd.sidon.active v = true := by
                rw [hs'_act] at hv'; simp only [hvu, ↓reduceIte] at hv'; exact hv'
              rw [hs'_bp v hv'] at hlt_v; simp only [hvu, ↓reduceIte] at hlt_v
              exact ⟨v, by simp [v.isLt, hv_old, hlt_v], hv', hv_off⟩
          · have hfin : (⟨u, hu⟩ : Fin B) ≠ uNew := fun h => hu_eq (congrArg Fin.val h)
            simp only [hu_eq, ↓reduceIte]
            refine Nat.eq_of_testBit_eq fun c => ?_
            by_cases hc : c < M
            · rw [Nat.testBit_or, hl1r_bit u hu c hc]
              by_cases ha : nd.sidon.active ⟨u, hu⟩ = true
              · have ha' : s'.active ⟨u, hu⟩ = true := by rw [hs'_act]; simp [hfin, ha]
                have hbp_u' : s'.bitPos ⟨u, hu⟩ = nd.sidon.bitPos ⟨u, hu⟩ := by
                  rw [hs'_bp _ ha']; simp only [hfin, ↓reduceIte]
                simp only [ha', ↓reduceIte]
                rw [hrhs_bit ha' c, hbp_u']
                simp only [ha, Bool.true_and]
                refine Bool.eq_iff_iff.mpr ?_
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                constructor
                · rintro (⟨v, hv, hv_off', hbit⟩ | hgt_c)
                  · rw [expectedLtOffRow_testBit hinv (u := ⟨u, hu⟩) ha] at hbit
                    obtain ⟨v', hv', hv'_off, hlt_v'⟩ := of_decide_eq_true hbit
                    have heq := sidon_offset_inj hsid
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hv'_off
                    subst heq
                    have hvu : v' ≠ uNew := fun h => by
                      subst h; rw [huNew_false] at hv; exact Bool.noConfusion hv
                    have hv'_act' : s'.active v' = true := by rw [hs'_act]; simp [hvu, hv]
                    exact ⟨v', hv'_act', hv_off',
                      by rw [hs'_bp v' hv'_act']; simp only [hvu, ↓reduceIte]; exact hlt_v'⟩
                  · by_cases hdlt : dNew < nd.sidon.bitPos ⟨u, hu⟩
                    · simp only [hdlt, ↓reduceIte, Nat.testBit_two_pow,
                        decide_eq_true_eq] at hgt_c
                      exact ⟨uNew, by simp [hs'_act], hoffN_eq.trans hgt_c,
                        by rw [hs'_bp uNew (by simp [hs'_act])]; simp [hdlt]⟩
                    · simp [hdlt] at hgt_c
                · rintro ⟨v, hv', hv_off', hlt_v⟩
                  by_cases hvu : v = uNew
                  · subst hvu
                    rw [hs'_bp uNew hv'] at hlt_v; simp only [↓reduceIte] at hlt_v
                    rw [hoffN_eq] at hv_off'
                    right; simp [hlt_v, hv_off']
                  · left
                    have hv_old : nd.sidon.active v = true := by
                      rw [hs'_act] at hv'; simp only [hvu, ↓reduceIte] at hv'; exact hv'
                    rw [hs'_bp v hv'] at hlt_v; simp only [hvu, ↓reduceIte] at hlt_v
                    refine ⟨v, hv_old, hv_off', ?_⟩
                    rw [expectedLtOffRow_testBit hinv (u := ⟨u, hu⟩) ha]
                    exact decide_eq_true ⟨v, hv_old, rfl, hlt_v⟩
              · have hfa : nd.sidon.active ⟨u, hu⟩ = false := Bool.eq_false_iff.mpr ha
                have hfa' : s'.active ⟨u, hu⟩ = false := by
                  rw [hs'_act]; simp only [hfin, ↓reduceIte]; exact hfa
                simp only [hfa', Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, hfa,
                  Bool.false_and, Bool.or_false]
                refine decide_eq_false ?_
                rintro ⟨_, _, _, hbit⟩
                rw [expectedLtOffRow_eq] at hbit; simp [hu, hfa] at hbit
            · have hlt_lhs : (l1r u ||| (if (nd.sidon.active ⟨u, hu⟩ &&
                  decide (dNew < nd.sidon.bitPos ⟨u, hu⟩)) = true
                  then 2 ^ offN else 0)) < 2 ^ M := by
                have h1 := hgt_lt u hu; simp only [hu, ↓reduceDIte] at h1
                exact Nat.or_lt_two_pow (hl1r_lt u hu) h1
              rw [Nat.testBit_lt_two_pow (hlt_lhs.trans_le
                (Nat.pow_le_pow_right (by decide) (by omega))),
                Nat.testBit_lt_two_pow (hrhs_lt.trans_le
                (Nat.pow_le_pow_right (by decide) (by omega)))]
        · -- `c1` (`care` after `moves`)
          refine ⟨c1r, hc1r_lt, by rw [hcare]; exact hc1_eq, fun i hi => ?_, fun i hi c hc => ?_⟩
          · refine Nat.eq_of_testBit_eq fun c => ?_
            rw [Nat.zero_testBit]
            by_cases hc : c < M
            · rw [hc1r_bit i.val i.isLt c hc]
              refine decide_eq_false ?_
              rintro ⟨_, _, _, hbit⟩
              rw [expectedCareRow_eq] at hbit; simp [i.isLt, hi] at hbit
            · exact Nat.testBit_lt_two_pow ((hc1r_lt i.val i.isLt).trans_le
                (Nat.pow_le_pow_right (by decide) (by omega)))
          · rw [hc1r_bit i.val i.isLt c hc]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨u, hu, hu_off', hbit⟩
              rw [expectedCareRow_testBit hinv hi] at hbit
              obtain ⟨u', hu', hu'_off, hj⟩ := of_decide_eq_true hbit
              have heq := sidon_offset_inj hsid
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) hu'_off
              subst heq
              have hne : u' ≠ uNew := fun h => by
                subst h; rw [huNew_false] at hu; exact Bool.noConfusion hu
              have hu'_act' : s'.active u' = true := by rw [hs'_act]; simp [hne, hu]
              exact ⟨u', hu'_act', hu_off',
                by rw [hs'_bp u' hu'_act']; simp only [hne, ↓reduceIte]; exact hj⟩
            · rintro ⟨u, hu', hu_off', j, hj, hji, hdiff⟩
              by_cases huu : u = uNew
              · subst huu
                rw [hs'_bp uNew hu'] at hdiff; simp only [↓reduceIte] at hdiff
                obtain ⟨v, hv_act, hv_bp⟩ := (hbits dNew).mpr ⟨i, j, hi, hj, Ne.symm hji, hdiff⟩
                exact absurd hv_bp (hdNew_fresh v hv_act)
              · have hu_old : nd.sidon.active u = true := by
                  rw [hs'_act] at hu'; simp only [huu, ↓reduceIte] at hu'; exact hu'
                rw [hs'_bp u hu'] at hdiff; simp only [huu, ↓reduceIte] at hdiff
                refine ⟨u, hu_old, hu_off', ?_⟩
                rw [expectedCareRow_testBit hinv hi]
                exact decide_eq_true ⟨u, hu_old, rfl, j, hj, hji, hdiff⟩
        · -- `d1` (`dir` after `moves`)
          refine ⟨d1r, hd1r_lt, by rw [hdir]; exact hd1_eq, fun i hi => ?_, fun i hi c hc => ?_⟩
          · refine Nat.eq_of_testBit_eq fun c => ?_
            rw [Nat.zero_testBit]
            by_cases hc : c < M
            · rw [hd1r_bit i.val i.isLt c hc]
              refine decide_eq_false ?_
              rintro ⟨_, _, _, hbit⟩
              rw [expectedDirRow_eq] at hbit; simp [i.isLt, hi] at hbit
            · exact Nat.testBit_lt_two_pow ((hd1r_lt i.val i.isLt).trans_le
                (Nat.pow_le_pow_right (by decide) (by omega)))
          · rw [hd1r_bit i.val i.isLt c hc]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨u, hu, hu_off', hbit⟩
              rw [expectedDirRow_testBit hinv hi] at hbit
              obtain ⟨u', hu', hu'_off, hkb, hj⟩ := of_decide_eq_true hbit
              have heq := sidon_offset_inj hsid
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) hu'_off
              subst heq
              have hne : u' ≠ uNew := fun h => by
                subst h; rw [huNew_false] at hu; exact Bool.noConfusion hu
              have hu'_act' : s'.active u' = true := by rw [hs'_act]; simp [hne, hu]
              exact ⟨u', hu'_act', hu_off',
                by rw [hs'_bp u' hu'_act']; simp only [hne, ↓reduceIte]; exact hkb,
                by rw [hs'_bp u' hu'_act']; simp only [hne, ↓reduceIte]; exact hj⟩
            · rintro ⟨u, hu', hu_off', hkb, j, hj, hji, hdiff⟩
              by_cases huu : u = uNew
              · subst huu
                rw [hs'_bp uNew hu'] at hdiff; simp only [↓reduceIte] at hdiff
                obtain ⟨v, hv_act, hv_bp⟩ := (hbits dNew).mpr ⟨i, j, hi, hj, Ne.symm hji, hdiff⟩
                exact absurd hv_bp (hdNew_fresh v hv_act)
              · have hu_old : nd.sidon.active u = true := by
                  rw [hs'_act] at hu'; simp only [huu, ↓reduceIte] at hu'; exact hu'
                rw [hs'_bp u hu'] at hkb hdiff; simp only [huu, ↓reduceIte] at hkb hdiff
                refine ⟨u, hu_old, hu_off', ?_⟩
                rw [expectedDirRow_testBit hinv hi]
                exact decide_eq_true ⟨u, hu_old, rfl, hkb, j, hj, hji, hdiff⟩
        · rw [ho1_final]; exact hgtNew_spec.1
        · intro c _
          rw [ho1_final, hgtNew_spec.2 c]
          refine Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨u, hp, hu', hu_off'⟩
            simp only [u.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hp
            have hne : u ≠ uNew := fun h => by
              subst h; rw [huNew_false] at hp; exact Bool.noConfusion hp.1
            exact ⟨u, hu', hu_off', by rw [hs'_bp u hu']; simp only [hne, ↓reduceIte]; exact hp.2⟩
          · rintro ⟨u, hu', hu_off', hgt_u⟩
            have hne : u ≠ uNew := fun h => by
              subst h; rw [hs'_bp uNew hu'] at hgt_u; simp only [↓reduceIte] at hgt_u; omega
            have hu_old : nd.sidon.active u = true := by
              rw [hs'_act] at hu'; simp only [hne, ↓reduceIte] at hu'; exact hu'
            rw [hs'_bp u hu'] at hgt_u; simp only [hne, ↓reduceIte] at hgt_u
            exact ⟨u, by simp [u.isLt, hu_old, hgt_u], hu', hu_off'⟩
    -- Final unified assembly of `care'`, `dir'`, `hbits'` from `htup`!
    obtain ⟨hs'_inv, ⟨uD, huD_act, huD_bp, huD_off⟩, hoffNew_lt, hs'_bits, hsR', hbpV', ho1', hl1',
      ⟨c1r, hc1r_lt, hc1_eq, hc1r_inact, hc1r_bit⟩,
      ⟨d1r, hd1r_lt, hd1_eq, hd1r_inact, hd1r_bit⟩, hgtM'_lt, hgtM'_bit⟩ := htup
    set s' := tup.1
    set offNew := tup.2.2.2.2.2.2.2.1
    set gtM' := tup.2.2.2.2.2.2.2.2
    -- Unpack `getRow M care1 iWalk.val` and `getRow M dir1 iWalk.val`.
    have hrc1 : getRow M tup.2.2.2.1 iWalk.val = c1r iWalk.val := by
      rw [hc1_eq]; exact getRow_packRadix c1r hc1r_lt iWalk.isLt
    have hrd1 : getRow M tup.2.2.2.2.1 iWalk.val = d1r iWalk.val := by
      rw [hd1_eq]; exact getRow_packRadix d1r hd1r_lt iWalk.isLt
    have hslotC_lt : ((c1r iWalk.val &&& gtM') ||| 2 ^ offNew) < 2 ^ M :=
      Nat.or_lt_two_pow (Nat.and_le_right.trans_lt hgtM'_lt)
        (Nat.pow_lt_pow_right (by decide) hoffNew_lt)
    have hslotD_lt : ((d1r iWalk.val &&& gtM') ||| if x.testBit dNew =
      true then 2 ^ offNew else 0) <
        2 ^ M := Nat.or_lt_two_pow (Nat.and_le_right.trans_lt hgtM'_lt)
      (by
        split_ifs <;>
          [exact Nat.pow_lt_pow_right (by decide) hoffNew_lt; exact Nat.two_pow_pos _])
    have hbits_final : ∀ b, (∃ u : Fin B, s'.active u = true ∧ s'.bitPos u = b) ↔
        (∃ i j : Fin B, Function.update nd.active slot true i = true ∧
          Function.update nd.active slot true j = true ∧ i ≠ j ∧
          highestDiff w (Function.update nd.keys slot x i) (Function.update nd.keys slot x j) =
            b) := by
      intro b; rw [hs'_bits b, hbits b]
      constructor
      · rintro (rfl | ⟨i, j, hi, hj, hij, hdiff⟩)
        · exact ⟨slot, iWalk, by simp, by simp [hiW_ne_slot, hiW], hiW_ne_slot.symm,
            by simp [hiW_ne_slot, dNew]⟩
        · have his : i ≠ slot := fun h => by subst h; rw [hslot] at hi; exact Bool.noConfusion hi
          have hjs : j ≠ slot := fun h => by subst h; rw [hslot] at hj; exact Bool.noConfusion hj
          exact ⟨i, j, by simp [his, hi], by simp [hjs, hj], hij, by simp [his, hjs, hdiff]⟩
      · rintro ⟨i, j, hi, hj, hij, hdiff⟩
        by_cases his : i = slot
        · subst his; have hjs : j ≠ i := hij.symm
          simp only [Function.update_self, Function.update_of_ne hjs] at hj hdiff
          by_cases hsub : j = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys j) < dNew
          · left; exact hdiff.symm.trans ((hdiff_x j hj).1 hsub)
          · right
            have hji : j ≠ iWalk := fun h => hsub (Or.inl h)
            have hgt : dNew < highestDiff w (nd.keys iWalk) (nd.keys j) := by
              have hne := hdNew_not_iW j hj hji
              have hge : dNew ≤ highestDiff w (nd.keys iWalk) (nd.keys j) := by
                by_contra hlt; exact hsub (Or.inr (Nat.lt_of_not_le hlt))
              omega
            exact ⟨iWalk, j, hiW, hj, Ne.symm hji, ((hdiff_x j hj).2 ⟨hji, hgt⟩).symm.trans hdiff⟩
        · by_cases hjs : j = slot
          · subst hjs
            simp only [Function.update_self, Function.update_of_ne his] at hi hdiff
            rw [highestDiff_comm] at hdiff
            by_cases hsub : i = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys i) < dNew
            · left; exact hdiff.symm.trans ((hdiff_x i hi).1 hsub)
            · right
              have hii : i ≠ iWalk := fun h => hsub (Or.inl h)
              have hgt : dNew < highestDiff w (nd.keys iWalk) (nd.keys i) := by
                have hne := hdNew_not_iW i hi hii
                have hge : dNew ≤ highestDiff w (nd.keys iWalk) (nd.keys i) := by
                  by_contra hlt; exact hsub (Or.inr (Nat.lt_of_not_le hlt))
                omega
              exact ⟨iWalk, i, hiW, hi, Ne.symm hii, ((hdiff_x i hi).2 ⟨hii, hgt⟩).symm.trans hdiff⟩
          · right
            simp only [Function.update_of_ne his, Function.update_of_ne hjs] at hi hj hdiff
            exact ⟨i, j, hi, hj, hij, hdiff⟩
    -- Prove the final `care'` and `dir'` equalities!
    set nd' : FusionMaxNode B w :=
      { active := Function.update nd.active slot true
        keys := Function.update nd.keys slot x
        activeRows := nd.activeRows ||| 1 <<< (slot.val * (M + 1))
        sidon := s'
        sidonRows := tup.2.1
        bitPosVec := tup.2.2.1
        care := (tup.2.2.2.1 ||| subRows <<< offNew) |||
          ((getRow M tup.2.2.2.1 iWalk.val &&& gtM') ||| 2 ^ offNew) * 2 ^ (slot.val * (M + 1))
        dir := (tup.2.2.2.2.1 ||| if !x.testBit dNew = true then subRows <<< offNew else 0) |||
          ((getRow M tup.2.2.2.2.1 iWalk.val &&& gtM') |||
            if x.testBit dNew = true then 2 ^ offNew else 0) * 2 ^ (slot.val * (M + 1))
        offBitMat := tup.2.2.2.2.2.1
        ltOffMat := tup.2.2.2.2.2.2.1 }
    have hsub_off_lt : ∀ i < B, (if (if h : i < B then nd.active ⟨i, h⟩ &&
        decide (⟨i, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, h⟩) < dNew)
        else false) = true then 2 ^ offNew else 0) < 2 ^ M := fun _ _ => by
      split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) hoffNew_lt; exact Nat.two_pow_pos _]
    have hcare_final : nd'.care = packRadix (2 ^ (M + 1)) B (expectedCareRow nd') := by
      change (tup.2.2.2.1 ||| subRows <<< offNew) |||
          ((getRow M tup.2.2.2.1 iWalk.val &&& gtM') ||| 2 ^ offNew) * 2 ^ (slot.val * (M + 1)) =
        packRadix (2 ^ (M + 1)) B (expectedCareRow nd')
      rw [hrc1, hc1_eq, shiftLeft_packMask_eq,
        (packRadix_bitOp c1r _ hc1r_lt hsub_off_lt).2.1,
        packRadix_or_row _ slot _
          (fun i hi => Nat.or_lt_two_pow (hc1r_lt i hi) (hsub_off_lt i hi))
          (by simp [hc1r_inact slot hslot, slot.isLt, hslot]) hslotC_lt]
      refine packRadix_congr fun i hi => ?_
      have hrhs_lt : expectedCareRow nd' i < 2 ^ M := by
        rw [expectedCareRow_eq]; simp only [hi, ↓reduceDIte]
        split_ifs
        · exact sum_two_pow_offset_lt hs'_inv _ fun u hu => (Finset.mem_filter.mp hu).2.1
        · exact Nat.two_pow_pos _
      have hrhs_bit : ∀ ha' : nd'.active ⟨i, hi⟩ = true, ∀ c,
          (expectedCareRow nd' i).testBit c =
          decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧
            ∃ j : Fin B, nd'.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
              highestDiff w (nd'.keys ⟨i, hi⟩) (nd'.keys j) = s'.bitPos u) := fun ha' c => by
        rw [expectedCareRow_eq]; simp only [hi, ↓reduceDIte, ha', ↓reduceIte]
        let S := Finset.univ.filter (fun u : Fin B => s'.active u = true ∧
          ∃ j : Fin B, nd'.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
            highestDiff w (nd'.keys ⟨i, hi⟩) (nd'.keys j) = s'.bitPos u)
        have hinj : Set.InjOn s'.offset (S : Set (Fin B)) := fun a ha b hb heq =>
          sidon_offset_inj hs'_inv
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩) heq
        rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨u, ⟨hu, hj⟩, heq⟩ => ⟨u, hu, heq, hj⟩, fun ⟨u, hu, heq, hj⟩ => ⟨u, ⟨hu, hj⟩,
          heq⟩⟩
      refine Nat.eq_of_testBit_eq fun c => ?_
      by_cases hc : c < M
      · by_cases his : i = slot.val
        · have hfin : (⟨i, hi⟩ : Fin B) = slot := Fin.ext his
          have ha' : nd'.active ⟨i, hi⟩ = true := by simp [nd', hfin]
          rw [hrhs_bit ha' c, ite_eq_left_iff.mpr (fun h => absurd his h),
            Nat.testBit_or, Nat.testBit_and,
            hc1r_bit iWalk hiW c hc, hgtM'_bit c hc, Nat.testBit_two_pow]
          refine Bool.eq_iff_iff.mpr ?_
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨⟨u, hu', hoff', j, hj, hji, hdiff⟩, ⟨u', hu'', hoff'', hgt'⟩⟩ | hoff_c)
            · have heq := sidon_offset_inj hs'_inv
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu''⟩) (hoff'.trans hoff''.symm)
              subst heq
              have hjs : j ≠ slot :=
                fun h => by subst h; rw [hslot] at hj; exact Bool.noConfusion hj
              refine ⟨u, hu', hoff', j, by simp [nd', hjs, hj], by rw [hfin]; exact hjs, ?_⟩
              simp only [nd', hfin, Function.update_self, Function.update_of_ne hjs]
              exact ((hdiff_x j hj).2 ⟨hji, hdiff ▸ hgt'⟩).trans hdiff
            · refine ⟨uD, huD_act, huD_off.trans hoff_c, iWalk, by simp [nd', hiW_ne_slot, hiW],
                by rw [hfin]; exact hiW_ne_slot, ?_⟩
              simp only [nd', hfin, Function.update_self, Function.update_of_ne hiW_ne_slot]
              exact huD_bp.symm
          · rintro ⟨u, hu', hoff', j, hj', hji', hdiff⟩
            rw [hfin] at hji'
            have hj : nd.active j = true := by simpa [nd', hji'] using hj'
            simp only [nd', hfin, Function.update_self, Function.update_of_ne hji'] at hdiff
            by_cases hsub : j = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys j) < dNew
            · right
              have hbp_eq : s'.bitPos u = dNew := hdiff.symm.trans ((hdiff_x j hj).1 hsub)
              have hu_eq : u = uD := by
                by_contra hne; exact hs'_inv.2.1 u uD hu' huD_act hne (hbp_eq.trans huD_bp.symm)
              subst hu_eq; exact huD_off.symm.trans hoff'
            · left
              have hji : j ≠ iWalk := fun h => hsub (Or.inl h)
              have hgt' : dNew < highestDiff w (nd.keys iWalk) (nd.keys j) := by
                have hne := hdNew_not_iW j hj hji
                have hge : dNew ≤ highestDiff w (nd.keys iWalk) (nd.keys j) := by
                  by_contra hlt; exact hsub (Or.inr (Nat.lt_of_not_le hlt))
                omega
              have hdiff_iW := ((hdiff_x j hj).2 ⟨hji, hgt'⟩).symm.trans hdiff
              exact ⟨⟨u, hu', hoff', j, hj, hji, hdiff_iW⟩, ⟨u, hu', hoff', hdiff_iW ▸ hgt'⟩⟩
        · have hfin : (⟨i, hi⟩ : Fin B) ≠ slot := fun h => his (congrArg Fin.val h)
          simp only [his, ↓reduceIte]
          by_cases ha : nd.active ⟨i, hi⟩ = true
          · have ha' : nd'.active ⟨i, hi⟩ = true := by simp [nd', hfin, ha]
            rw [hrhs_bit ha' c, Nat.testBit_or, hc1r_bit ⟨i, hi⟩ ha c hc]
            simp only [hi, ↓reduceDIte, ha, Bool.true_and]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨u, hu', hoff', j, hj, hji, hdiff⟩ | hsub_c)
              · have hjs : j ≠ slot := fun h => by
                  subst h; rw [hslot] at hj; exact Bool.noConfusion hj
                exact ⟨u, hu', hoff', j, by simp [nd', hjs, hj], hji, by simp [nd', hfin, hjs,
                  hdiff]⟩
              · split_ifs at hsub_c with hsub_d
                · rw [Nat.testBit_two_pow] at hsub_c
                  refine ⟨uD, huD_act, huD_off.trans (of_decide_eq_true hsub_c), slot,
                    by simp [nd'], hfin.symm, ?_⟩
                  simp only [nd', Function.update_of_ne hfin, Function.update_self]
                  rw [highestDiff_comm]
                  exact ((hdiff_x ⟨i, hi⟩ ha).1 hsub_d).trans huD_bp.symm
                · simp at hsub_c
            · rintro ⟨u, hu', hoff', j, hj', hji, hdiff⟩
              by_cases hjs : j = slot
              · subst hjs
                simp only [nd', Function.update_of_ne hfin, Function.update_self] at hdiff
                rw [highestDiff_comm] at hdiff
                by_cases hsub : (⟨i, hi⟩ : Fin B) = iWalk ∨
                    highestDiff w (nd.keys iWalk) (nd.keys ⟨i, hi⟩) < dNew
                · right
                  have hbp_eq : s'.bitPos u = dNew := hdiff.symm.trans ((hdiff_x ⟨i, hi⟩ ha).1 hsub)
                  have hu_eq : u = uD := by
                    by_contra hne; exact hs'_inv.2.1 u uD hu' huD_act hne (hbp_eq.trans huD_bp.symm)
                  subst hu_eq
                  simp [hsub, huD_off.symm.trans hoff']
                · left
                  have hii : (⟨i, hi⟩ : Fin B) ≠ iWalk := fun h => hsub (Or.inl h)
                  have hgt' : dNew < highestDiff w (nd.keys iWalk) (nd.keys ⟨i, hi⟩) := by
                    have hne := hdNew_not_iW ⟨i, hi⟩ ha hii
                    have hge : dNew ≤ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, hi⟩) := by
                      by_contra hlt; exact hsub (Or.inr (Nat.lt_of_not_le hlt))
                    omega
                  refine ⟨u, hu', hoff', iWalk, hiW, hii.symm, ?_⟩
                  rw [highestDiff_comm]
                  exact ((hdiff_x ⟨i, hi⟩ ha).2 ⟨hii, hgt'⟩).symm.trans hdiff
              · left
                have hj : nd.active j = true := by simpa [nd', hjs] using hj'
                simp only [nd', Function.update_of_ne hfin, Function.update_of_ne hjs] at hdiff
                exact ⟨u, hu', hoff', j, hj, hji, hdiff⟩
          · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
            have hfa' : nd'.active ⟨i, hi⟩ = false := by simp [nd', hfin, hfa]
            rw [expectedCareRow_eq]
            simp [hi, hfa', hfa, hc1r_inact ⟨i, hi⟩ hfa]
      · have hlt_lhs : (if i = slot.val then (c1r iWalk.val &&& gtM') ||| 2 ^ offNew
            else c1r i ||| if (if h : i < B then nd.active ⟨i, h⟩ &&
              decide (⟨i, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, h⟩) < dNew)
              else false) = true then 2 ^ offNew else 0) < 2 ^ M := by
          by_cases his : i = slot.val
          · simp only [his, ↓reduceIte]; exact hslotC_lt
          · simp only [his, ↓reduceIte]; exact Nat.or_lt_two_pow (hc1r_lt i hi) (hsub_off_lt i hi)
        rw [Nat.testBit_lt_two_pow (hlt_lhs.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (hrhs_lt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hdir_final : nd'.dir = packRadix (2 ^ (M + 1)) B (expectedDirRow nd') := by
      change (tup.2.2.2.2.1 ||| if !x.testBit dNew = true then subRows <<< offNew else 0) |||
          ((getRow M tup.2.2.2.2.1 iWalk.val &&& gtM') |||
            if x.testBit dNew = true then 2 ^ offNew else 0) * 2 ^ (slot.val * (M + 1)) =
        packRadix (2 ^ (M + 1)) B (expectedDirRow nd')
      have hdir_sub_eq : (if !x.testBit dNew = true then subRows <<< offNew else 0) =
          packRadix (2 ^ (M + 1)) B (fun i =>
            if !x.testBit dNew = true ∧ (if h : i < B then nd.active ⟨i, h⟩ &&
              decide (⟨i, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, h⟩) < dNew)
              else false) = true then 2 ^ offNew else 0) := by
        by_cases hxb : !x.testBit dNew = true
        · simp only [hxb, ↓reduceIte, true_and]
          rw [shiftLeft_packMask_eq]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hxb)]
          symm; unfold packRadix
          refine Finset.sum_eq_zero fun i _ => ?_
          dsimp only; rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hxb), zero_mul]
      have hdir_sub_lt : ∀ i < B, (if !x.testBit dNew = true ∧
        (if h : i < B then nd.active ⟨i, h⟩ &&
          decide (⟨i, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, h⟩) < dNew)
          else false) = true then 2 ^ offNew else 0) < 2 ^ M := fun _ _ => by
        split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) hoffNew_lt; exact Nat.two_pow_pos _]
      rw [hrd1, hd1_eq, hdir_sub_eq,
        (packRadix_bitOp d1r _ hd1r_lt hdir_sub_lt).2.1,
        packRadix_or_row _ slot _
          (fun i hi => Nat.or_lt_two_pow (hd1r_lt i hi) (hdir_sub_lt i hi))
          (by simp [hd1r_inact slot hslot, slot.isLt, hslot]) hslotD_lt]
      refine packRadix_congr fun i hi => ?_
      have hrhs_lt : expectedDirRow nd' i < 2 ^ M := by
        rw [expectedDirRow_eq]; simp only [hi, ↓reduceDIte]
        split_ifs
        · exact sum_two_pow_offset_lt hs'_inv _ fun u hu => (Finset.mem_filter.mp hu).2.1
        · exact Nat.two_pow_pos _
      have hrhs_bit : ∀ ha' : nd'.active ⟨i, hi⟩ = true, ∀ c,
          (expectedDirRow nd' i).testBit c =
          decide (∃ u : Fin B, s'.active u = true ∧ s'.offset u = c ∧
            (nd'.keys ⟨i, hi⟩).testBit (s'.bitPos u) = true ∧
            ∃ j : Fin B, nd'.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
              highestDiff w (nd'.keys ⟨i, hi⟩) (nd'.keys j) = s'.bitPos u) := fun ha' c => by
        rw [expectedDirRow_eq]; simp only [hi, ↓reduceDIte, ha', ↓reduceIte]
        let S := Finset.univ.filter (fun u : Fin B => s'.active u = true ∧
          (nd'.keys ⟨i, hi⟩).testBit (s'.bitPos u) = true ∧
          ∃ j : Fin B, nd'.active j = true ∧ j ≠ ⟨i, hi⟩ ∧
            highestDiff w (nd'.keys ⟨i, hi⟩) (nd'.keys j) = s'.bitPos u)
        have hinj : Set.InjOn s'.offset (S : Set (Fin B)) := fun a ha b hb heq =>
          sidon_offset_inj hs'_inv
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩) heq
        rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨u, ⟨hu, hb, hj⟩, heq⟩ => ⟨u, hu, heq, hb, hj⟩,
          fun ⟨u, hu, heq, hb, hj⟩ => ⟨u, ⟨hu, hb, hj⟩, heq⟩⟩
      refine Nat.eq_of_testBit_eq fun c => ?_
      by_cases hc : c < M
      · by_cases his : i = slot.val
        · have hfin : (⟨i, hi⟩ : Fin B) = slot := Fin.ext his
          have ha' : nd'.active ⟨i, hi⟩ = true := by simp [nd', hfin]
          rw [hrhs_bit ha' c, ite_eq_left_iff.mpr (fun h => absurd his h),
            Nat.testBit_or, Nat.testBit_and,
            hd1r_bit iWalk hiW c hc, hgtM'_bit c hc]
          refine Bool.eq_iff_iff.mpr ?_
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨⟨u, hu', hoff', hkb, j, hj, hji, hdiff⟩, ⟨u', hu'', hoff'', hgt'⟩⟩ | hxb_c)
            · have heq := sidon_offset_inj hs'_inv
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu''⟩) (hoff'.trans hoff''.symm)
              subst heq
              have hjs : j ≠ slot :=
                fun h => by subst h; rw [hslot] at hj; exact Bool.noConfusion hj
              have hxb_eq : x.testBit (s'.bitPos u) = (nd.keys iWalk).testBit (s'.bitPos u) :=
                highestDiff_testBit_eq_of_gt hx (hbd iWalk hiW) hxiW hgt'
              refine ⟨u, hu', hoff', ?_, j, by simp [nd', hjs, hj], by rw [hfin]; exact hjs, ?_⟩
              · simp only [nd', hfin, Function.update_self]; exact hxb_eq.trans hkb
              · simp only [nd', hfin, Function.update_self, Function.update_of_ne hjs]
                exact ((hdiff_x j hj).2 ⟨hji, hdiff ▸ hgt'⟩).trans hdiff
            · split_ifs at hxb_c with hxb
              · rw [Nat.testBit_two_pow] at hxb_c
                refine ⟨uD, huD_act, huD_off.trans (of_decide_eq_true hxb_c), ?_, iWalk,
                  by simp [nd', hiW_ne_slot, hiW], by rw [hfin]; exact hiW_ne_slot, ?_⟩
                · simp only [nd', hfin, Function.update_self]; rw [huD_bp]; exact hxb
                · simp only [nd', hfin, Function.update_self, Function.update_of_ne hiW_ne_slot]
                  exact huD_bp.symm
              · simp at hxb_c
          · rintro ⟨u, hu', hoff', hkb, j, hj', hji', hdiff⟩
            rw [hfin] at hji'
            have hj : nd.active j = true := by simpa [nd', hji'] using hj'
            simp only [nd', hfin, Function.update_self, Function.update_of_ne hji'] at hkb hdiff
            by_cases hsub : j = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys j) < dNew
            · right
              have hbp_eq : s'.bitPos u = dNew := hdiff.symm.trans ((hdiff_x j hj).1 hsub)
              have hu_eq : u = uD := by
                by_contra hne; exact hs'_inv.2.1 u uD hu' huD_act hne (hbp_eq.trans huD_bp.symm)
              subst hu_eq; rw [huD_bp] at hkb
              simp [hkb, huD_off.symm.trans hoff']
            · left
              have hji : j ≠ iWalk := fun h => hsub (Or.inl h)
              have hgt' : dNew < highestDiff w (nd.keys iWalk) (nd.keys j) := by
                have hne := hdNew_not_iW j hj hji
                have hge : dNew ≤ highestDiff w (nd.keys iWalk) (nd.keys j) := by
                  by_contra hlt; exact hsub (Or.inr (Nat.lt_of_not_le hlt))
                omega
              have hdiff_iW := ((hdiff_x j hj).2 ⟨hji, hgt'⟩).symm.trans hdiff
              have hkb_iW : (nd.keys iWalk).testBit (s'.bitPos u) = true := by
                rw [← highestDiff_testBit_eq_of_gt hx (hbd iWalk hiW) hxiW (hdiff_iW ▸ hgt')]
                exact hkb
              exact ⟨⟨u, hu', hoff', hkb_iW, j, hj, hji, hdiff_iW⟩, ⟨u, hu', hoff',
                hdiff_iW ▸ hgt'⟩⟩
        · have hfin : (⟨i, hi⟩ : Fin B) ≠ slot := fun h => his (congrArg Fin.val h)
          simp only [his, ↓reduceIte]
          by_cases ha : nd.active ⟨i, hi⟩ = true
          · have ha' : nd'.active ⟨i, hi⟩ = true := by simp [nd', hfin, ha]
            rw [hrhs_bit ha' c, Nat.testBit_or, hd1r_bit ⟨i, hi⟩ ha c hc]
            simp only [hi, ↓reduceDIte, ha, Bool.true_and]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨u, hu', hoff', hkb, j, hj, hji, hdiff⟩ | hsub_c)
              · have hjs : j ≠ slot := fun h => by
                  subst h; rw [hslot] at hj; exact Bool.noConfusion hj
                exact ⟨u, hu', hoff', by simp [nd', hfin, hkb], j, by simp [nd', hjs, hj], hji,
                  by simp [nd', hfin, hjs, hdiff]⟩
              · split_ifs at hsub_c with hsub_d
                · rw [Nat.testBit_two_pow] at hsub_c
                  have hki_d : (nd.keys ⟨i, hi⟩).testBit dNew = true := by
                    have hne_d := highestDiff_testBit_ne hx (hbd iWalk hiW) hxiW
                    have hkiW : (nd.keys iWalk).testBit dNew = true := by
                      have hxb : x.testBit dNew = false := by
                        have h1 := hsub_d.1
                        cases hx' : x.testBit dNew <;> simp [hx'] at h1 ⊢
                      cases hk' : (nd.keys iWalk).testBit dNew
                      · exact absurd (hxb.trans hk'.symm) hne_d
                      · rfl
                    by_cases hii : (⟨i, hi⟩ : Fin B) = iWalk
                    · rw [hii]; exact hkiW
                    · rcases hsub_d.2 with h | hlt
                      · exact absurd h hii
                      · rw [← highestDiff_testBit_eq_of_gt (hbd iWalk hiW) (hbd ⟨i, hi⟩ ha)
                          (hdist iWalk ⟨i, hi⟩ hiW ha (Ne.symm hii)) hlt]
                        exact hkiW
                  refine ⟨uD, huD_act, huD_off.trans (of_decide_eq_true hsub_c), ?_, slot,
                    by simp [nd'], hfin.symm, ?_⟩
                  · simp only [nd', Function.update_of_ne hfin]; rw [huD_bp]; exact hki_d
                  · simp only [nd', Function.update_of_ne hfin, Function.update_self]
                    rw [highestDiff_comm]
                    exact ((hdiff_x ⟨i, hi⟩ ha).1 hsub_d.2).trans huD_bp.symm
                · simp at hsub_c
            · rintro ⟨u, hu', hoff', hkb, j, hj', hji, hdiff⟩
              simp only [nd', Function.update_of_ne hfin] at hkb
              by_cases hjs : j = slot
              · subst hjs
                simp only [nd', Function.update_of_ne hfin, Function.update_self] at hdiff
                rw [highestDiff_comm] at hdiff
                by_cases hsub : (⟨i, hi⟩ : Fin B) = iWalk ∨
                    highestDiff w (nd.keys iWalk) (nd.keys ⟨i, hi⟩) < dNew
                · right
                  have hbp_eq : s'.bitPos u = dNew := hdiff.symm.trans ((hdiff_x ⟨i, hi⟩ ha).1 hsub)
                  have hu_eq : u = uD := by
                    by_contra hne; exact hs'_inv.2.1 u uD hu' huD_act hne (hbp_eq.trans huD_bp.symm)
                  subst hu_eq; rw [huD_bp] at hkb
                  have hxb_eq : x.testBit dNew = false := by
                    have hne_d := highestDiff_testBit_ne hx (hbd iWalk hiW) hxiW
                    have hkiW : (nd.keys iWalk).testBit dNew = true := by
                      by_cases hii : (⟨i, hi⟩ : Fin B) = iWalk
                      · rw [← hii]; exact hkb
                      · rcases hsub with h | hlt
                        · exact absurd h hii
                        · rw [highestDiff_testBit_eq_of_gt (hbd iWalk hiW) (hbd ⟨i, hi⟩ ha)
                            (hdist iWalk ⟨i, hi⟩ hiW ha (Ne.symm hii)) hlt]
                          exact hkb
                    cases hx' : x.testBit dNew
                    · rfl
                    · exact absurd (hx'.trans hkiW.symm) hne_d
                  simp [hxb_eq, hsub, huD_off.symm.trans hoff']
                · left
                  have hii : (⟨i, hi⟩ : Fin B) ≠ iWalk := fun h => hsub (Or.inl h)
                  have hgt' : dNew < highestDiff w (nd.keys iWalk) (nd.keys ⟨i, hi⟩) := by
                    have hne := hdNew_not_iW ⟨i, hi⟩ ha hii
                    have hge : dNew ≤ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, hi⟩) := by
                      by_contra hlt; exact hsub (Or.inr (Nat.lt_of_not_le hlt))
                    omega
                  refine ⟨u, hu', hoff', hkb, iWalk, hiW, hii.symm, ?_⟩
                  rw [highestDiff_comm]
                  exact ((hdiff_x ⟨i, hi⟩ ha).2 ⟨hii, hgt'⟩).symm.trans hdiff
              · left
                have hj : nd.active j = true := by simpa [nd', hjs] using hj'
                simp only [nd', Function.update_of_ne hfin, Function.update_of_ne hjs] at hdiff
                exact ⟨u, hu', hoff', hkb, j, hj, hji, hdiff⟩
          · have hfa : nd.active ⟨i, hi⟩ = false := Bool.eq_false_iff.mpr ha
            have hfa' : nd'.active ⟨i, hi⟩ = false := by simp [nd', hfin, hfa]
            rw [expectedDirRow_eq]
            simp [hi, hfa', hfa, hd1r_inact ⟨i, hi⟩ hfa]
      · have hlt_lhs : (if i = slot.val then (d1r iWalk.val &&& gtM') |||
              (if x.testBit dNew = true then 2 ^ offNew else 0)
            else d1r i ||| if !x.testBit dNew = true ∧ (if h : i < B then nd.active ⟨i, h⟩ &&
              decide (⟨i, h⟩ = iWalk ∨ highestDiff w (nd.keys iWalk) (nd.keys ⟨i, h⟩) < dNew)
              else false) = true then 2 ^ offNew else 0) < 2 ^ M := by
          by_cases his : i = slot.val
          · simp only [his, ↓reduceIte]; exact hslotD_lt
          · simp only [his, ↓reduceIte]; exact Nat.or_lt_two_pow (hd1r_lt i hi) (hdir_sub_lt i hi)
        rw [Nat.testBit_lt_two_pow (hlt_lhs.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (hrhs_lt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact ⟨hbd', hdist', hs'_inv, hbits_final, hactR', hsR', hbpV',
      hcare_final, hdir_final, ho1', hl1'⟩

end Papers.arxiv_1803_09675
