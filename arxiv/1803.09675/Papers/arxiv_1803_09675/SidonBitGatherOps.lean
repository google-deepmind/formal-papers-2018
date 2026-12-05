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

public import Papers.arxiv_1803_09675.SidonBitGatherSearch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(1)` Word-RAM Dynamic Updates for Carry-Horizon Sidon Bit Gathering

This module implements `O(1)` worst-case slot deletion (`delBit`), raw insertion (`insertRaw`),
and full dynamic insertion (`addBit`, relocating at most 2 offsets) for `SidonGatherState B w`.

## Main definitions

* `SidonGatherState.delBit`, `SidonGatherState.insertRaw`, `SidonGatherState.addBit`: `O(1)`
  dynamic update operations preserving `SidonInv`.

## Main results

* `delBit_inv`, `insertRaw_inv`, `addBit_spec`: exact invariant preservation and offset relocation
  tracking (`≤ 2` moved slots).
* `sidon_nonvacuity_witness`: concrete non-degenerate instantiation (`B = 2`, `w = 262144`)
  exercising `addBit`, `gather`, and `delBit`.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 3: `O(1)` Word-RAM `delBit`, `insertRaw`, and `addBit` -/

/-- Delete active slot `u` from `st` in `O(1)` Word-RAM operations (zero offset relocations). -/
@[expose] def SidonGatherState.delBit {B w : ℕ} (st : SidonGatherState B w) (u : Fin B) :
    SidonGatherState B w :=
  if st.active u = false then st
  else
    let M := sidonMod B
    let K := sidonSlotBits B
    let L := sidonCenterWidth B
    let bu := st.bitPos u
    let ou := st.offset u
    let bmu := zmodDiff M bu ou
    { active := Function.update st.active u false
      bitPos := st.bitPos
      offset := st.offset
      posMask := st.posMask - 2 ^ bu
      multWord := st.multWord - 2 ^ (2 * w + ou - bu)
      diagMask := st.diagMask - 2 ^ ou
      bCount := st.bCount - (1 <<< ((K + 1) * (bu % M)))
      bRevCount := st.bRevCount - (1 <<< ((K + 1) * ((M - bu % M) % M)))
      offMask := st.offMask - (1 <<< ((K + 1) * ou))
      offRevMask := st.offRevMask - (1 <<< ((K + 1) * ((M - ou % M) % M)))
      bmMask := st.bmMask - (1 <<< ((K + 1) * bmu))
      bmRevMask := st.bmRevMask - (1 <<< ((K + 1) * ((M - bmu) % M)))
      bmStrided := st.bmStrided - bmu * 2 ^ (u.val * B * L)
      offRow := st.offRow - ou * 2 ^ (u.val * L)
      actStrided := st.actStrided - 2 ^ (u.val * B * L)
      actRow := st.actRow - 2 ^ (u.val * L) }

/-- Deleting slot `u` clears `active u` and preserves all other slots' `active` flags. -/
theorem SidonGatherState.delBit_active {B w : ℕ} (st : SidonGatherState B w) (u v : Fin B) :
    (st.delBit u).active v = if v = u then false else st.active v := by
  by_cases h1 : st.active u = false <;> by_cases h2 : v = u <;>
    simp [SidonGatherState.delBit, h1, h2]

/-- Deleting slot `u` preserves `bitPos` on every slot. -/
theorem SidonGatherState.delBit_bitPos {B w : ℕ} (st : SidonGatherState B w) (u v : Fin B) :
    (st.delBit u).bitPos v = st.bitPos v := by
  unfold SidonGatherState.delBit; split_ifs <;> rfl

/-- Deleting slot `u` preserves `offset` on every slot. -/
theorem SidonGatherState.delBit_offset {B w : ℕ} (st : SidonGatherState B w) (u v : Fin B) :
    (st.delBit u).offset v = st.offset v := by
  unfold SidonGatherState.delBit; split_ifs <;> rfl

/-- Insert `(bNew, offNew)` into inactive slot `u` in `O(1)` Word-RAM operations. -/
@[expose] def SidonGatherState.insertRaw {B w : ℕ} (st : SidonGatherState B w)
    (u : Fin B) (bNew offNew : ℕ) : SidonGatherState B w :=
  let M := sidonMod B
  let K := sidonSlotBits B
  let L := sidonCenterWidth B
  let bm := zmodDiff M bNew offNew
  { active := Function.update st.active u true
    bitPos := Function.update st.bitPos u bNew
    offset := Function.update st.offset u offNew
    posMask := st.posMask + 2 ^ bNew
    multWord := st.multWord + 2 ^ (2 * w + offNew - bNew)
    diagMask := st.diagMask + 2 ^ offNew
    bCount := st.bCount + (1 <<< ((K + 1) * (bNew % M)))
    bRevCount := st.bRevCount + (1 <<< ((K + 1) * ((M - bNew % M) % M)))
    offMask := st.offMask + (1 <<< ((K + 1) * offNew))
    offRevMask := st.offRevMask + (1 <<< ((K + 1) * ((M - offNew % M) % M)))
    bmMask := st.bmMask + (1 <<< ((K + 1) * bm))
    bmRevMask := st.bmRevMask + (1 <<< ((K + 1) * ((M - bm) % M)))
    bmStrided := st.bmStrided + bm * 2 ^ (u.val * B * L)
    offRow := st.offRow + offNew * 2 ^ (u.val * L)
    actStrided := st.actStrided + 2 ^ (u.val * B * L)
    actRow := st.actRow + 2 ^ (u.val * L) }

/-- `O(1)` Word-RAM dynamic insertion of a fresh bit position `bNew < 2 * w` into an inactive
slot `u : Fin B`. Returns `(st', offNew, moves)` where `moves` records at most 2 relocated
`(slot, oldOffset, newOffset)` entries. -/
@[expose] def SidonGatherState.addBit {B w : ℕ} (st : SidonGatherState B w)
    (u : Fin B) (bNew : ℕ) : SidonGatherState B w × ℕ × List (Fin B × ℕ × ℕ) :=
  match findCollidingPair st bNew with
  | none =>
    let offNew := pickOffset st bNew none none
    (st.insertRaw u bNew offNew, offNew, [])
  | some (i₀, j₀) =>
    let bi₀ := st.bitPos i₀
    let oi₀ := st.offset i₀
    let bj₀ := st.bitPos j₀
    let oj₀ := st.offset j₀
    let st₁ := (st.delBit i₀).delBit j₀
    let offNew := pickOffset st₁ bNew (some bi₀) (some bj₀)
    let st₂ := st₁.insertRaw u bNew offNew
    let oi₀' := pickOffset st₂ bi₀ (some bj₀) none
    let st₃ := st₂.insertRaw i₀ bi₀ oi₀'
    let oj₀' := pickOffset st₃ bj₀ none none
    let st₄ := st₃.insertRaw j₀ bj₀ oj₀'
    (st₄, offNew, [(i₀, oi₀, oi₀'), (j₀, oj₀, oj₀')])

private theorem packRadix_sub_unit {M K idx : ℕ} (hidx : idx < M) (f g : ℕ → ℕ)
    (heq : ∀ t < M, f t = g t + if t = idx then 1 else 0) :
    packRadix (2 ^ (K + 1)) M f - (1 <<< ((K + 1) * idx)) = packRadix (2 ^ (K + 1)) M g := by
  have hadd : packRadix (2 ^ (K + 1)) M g + (1 <<< ((K + 1) * idx)) =
      packRadix (2 ^ (K + 1)) M f := by
    rw [packMask_single hidx]
    rw [packMask_eq_packRadix]
    rw [packRadix_add_eq]
    unfold packRadix
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [heq t (Finset.mem_range.mp ht)]
    by_cases h : t = idx <;> simp [h]
  omega

private theorem packRadix_add_unit {M K idx : ℕ} (hidx : idx < M) (f g : ℕ → ℕ)
    (heq : ∀ t < M, f t = g t + if t = idx then 1 else 0) :
    packRadix (2 ^ (K + 1)) M g + (1 <<< ((K + 1) * idx)) = packRadix (2 ^ (K + 1)) M f := by
  rw [packMask_single hidx]
  rw [packMask_eq_packRadix]
  rw [packRadix_add_eq]
  unfold packRadix
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [heq t (Finset.mem_range.mp ht)]
  by_cases h : t = idx <;> simp [h]

private theorem packMask_sub_unit {M K idx : ℕ} (hidx : idx < M) (f g : ℕ → Bool)
    (h1 : f idx = true) (h2 : g idx = false) (hne : ∀ t < M, t ≠ idx → f t = g t) :
    packMask M K f - (1 <<< ((K + 1) * idx)) = packMask M K g := by
  rw [packMask_eq_packRadix]
  refine packRadix_sub_unit hidx _ _ fun t ht => ?_
  by_cases h : t = idx
  · subst h; simp [h1, h2]
  · rw [hne t ht h]; simp [h]

private theorem packMask_add_unit {M K idx : ℕ} (hidx : idx < M) (f g : ℕ → Bool)
    (h1 : f idx = true) (h2 : g idx = false) (hne : ∀ t < M, t ≠ idx → f t = g t) :
    packMask M K g + (1 <<< ((K + 1) * idx)) = packMask M K f := by
  rw [packMask_eq_packRadix]
  refine packRadix_add_unit hidx _ _ fun t ht => ?_
  by_cases h : t = idx
  · subst h; simp [h1, h2]
  · rw [hne t ht h]; simp [h]

private theorem delBit_bitPos {B w : ℕ} (st : SidonGatherState B w) (u : Fin B) :
    (st.delBit u).bitPos = st.bitPos := by
  unfold SidonGatherState.delBit; split_ifs <;> rfl

private theorem delBit_offset {B w : ℕ} (st : SidonGatherState B w) (u : Fin B) :
    (st.delBit u).offset = st.offset := by
  unfold SidonGatherState.delBit; split_ifs <;> rfl

private theorem zmodDiff_neg_inj {M a b : ℕ} (ha : a < M) (hb : b < M)
    (heq : (M - a % M) % M = (M - b % M) % M) : a = b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · omega
  · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

/-- `delBit` preserves `SidonInv` unconditionally. -/
theorem delBit_inv {B w : ℕ} {st : SidonGatherState B w} (hinv : SidonInv st) (u : Fin B) :
    SidonInv (st.delBit u) := by
  unfold SidonGatherState.delBit
  by_cases hu : st.active u = false
  · simp only [hu, ↓reduceIte]; exact hinv
  · simp only [hu, Bool.true_eq_false, ↓reduceIte]
    have huT : st.active u = true := Bool.eq_true_of_not_eq_false hu
    obtain ⟨hbd, hdist, hI1, hI2, hI3, hI4, hpos, hmult, hdiag, hbC, hbRC,
      hoffM, hoffRM, hbmM, hbmRM, hbmS, hoffR, hactS, hactR⟩ := hinv
    let G := sidonGuard B
    let M := sidonMod B
    let K := sidonSlotBits B
    let L := sidonCenterWidth B
    have hM : 0 < M := sidonMod_pos B
    let A := Finset.univ.filter fun i : Fin B => st.active i = true
    let A' := Finset.univ.filter fun i : Fin B => Function.update st.active u false i = true
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huT⟩
    have hA'_eq : A' = A.erase u := by
      ext i; simp only [A', A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      by_cases hiu : i = u
      · subst hiu; simp
      · simp [hiu]
    have hact_imp : ∀ i, Function.update st.active u false i = true →
        i ≠ u ∧ st.active i = true := by
      intro i hi
      by_cases hiu : i = u
      · subst hiu; simp at hi
      · rw [Function.update_of_ne hiu] at hi; exact ⟨hiu, hi⟩
    have hsum_sub : ∀ f : Fin B → ℕ, (∑ i ∈ A, f i) - f u = ∑ i ∈ A', f i := fun f => by
      rw [hA'_eq, ← Finset.sum_erase_add A f huA, Nat.add_sub_cancel]
    have hou_lt : st.offset u < M := (hbd u huT).2
    have hbmu_lt : zmodDiff M (st.bitPos u) (st.offset u) < M := zmodDiff_lt hM
    -- Uniqueness of `offset u`, `neg offset u`, `bm u`, `neg bm u` in `A`.
    have hoff_uniq : ∀ i : Fin B, st.active i = true → st.offset i = st.offset u → i = u := by
      intro i hi heq; by_contra hne
      have h1 := (hI3 i u hi huT hne).1
      rw [heq, zmodDiff_self hM] at h1; omega
    have hbm_uniq : ∀ i : Fin B, st.active i = true →
        zmodDiff M (st.bitPos i) (st.offset i) = zmodDiff M (st.bitPos u) (st.offset u) →
        i = u := by
      intro i hi heq; by_contra hne
      have h1 := (hI4 i u hi huT hne).1
      rw [heq, zmodDiff_self hM] at h1; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact hbd i (hact_imp i hi).2
    · intro i j hi hj hne; exact hdist i j (hact_imp i hi).2 (hact_imp j hj).2 hne
    · intro i j k hi hj hk hne
      exact hI1 i j k (hact_imp i hi).2 (hact_imp j hj).2 (hact_imp k hk).2 hne
    · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact hI2 i₁ j₁ i₂ j₂ (hact_imp i₁ h1).2 (hact_imp j₁ h2).2
        (hact_imp i₂ h3).2 (hact_imp j₂ h4).2 h5 h6 h7 h8 h9 h10
    · intro i j hi hj hne; exact hI3 i j (hact_imp i hi).2 (hact_imp j hj).2 hne
    · intro i j hi hj hne; exact hI4 i j (hact_imp i hi).2 (hact_imp j hj).2 hne
    · rw [hpos]; exact hsum_sub _
    · rw [hmult]; exact hsum_sub _
    · rw [hdiag]; exact hsum_sub _
    · rw [hbC]
      refine packRadix_sub_unit (Nat.mod_lt _ hM) _ _ fun t _ => ?_
      change (A.filter (fun i => st.bitPos i % M = t)).card =
        (A'.filter (fun i => st.bitPos i % M = t)).card + if t = st.bitPos u % M then 1 else 0
      rw [hA'_eq]
      by_cases ht : t = st.bitPos u % M
      · subst ht
        have hmem : u ∈ A.filter (fun i => st.bitPos i % M = st.bitPos u % M) :=
          Finset.mem_filter.mpr ⟨huA, rfl⟩
        have hfilt : (A.erase u).filter (fun i => st.bitPos i % M = st.bitPos u % M) =
            (A.filter (fun i => st.bitPos i % M = st.bitPos u % M)).erase u := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        simp only [↓reduceIte, hfilt, Finset.card_erase_add_one hmem]
      · have hfilt : (A.erase u).filter (fun i => st.bitPos i % M = t) =
            A.filter (fun i => st.bitPos i % M = t) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hA⟩, h⟩ => ⟨hA, h⟩, fun ⟨hA, h⟩ => ⟨⟨fun he => ht (he ▸ h.symm), hA⟩, h⟩⟩
        simp only [ht, ↓reduceIte, add_zero, hfilt]
    · rw [hbRC]
      refine packRadix_sub_unit (Nat.mod_lt _ hM) _ _ fun t _ => ?_
      change (A.filter (fun i => (M - st.bitPos i % M) % M = t)).card =
        (A'.filter (fun i => (M - st.bitPos i % M) % M = t)).card +
          if t = (M - st.bitPos u % M) % M then 1 else 0
      rw [hA'_eq]
      by_cases ht : t = (M - st.bitPos u % M) % M
      · subst ht
        have hmem : u ∈ A.filter (fun i => (M - st.bitPos i % M) % M = (M - st.bitPos u % M) % M) :=
          Finset.mem_filter.mpr ⟨huA, rfl⟩
        have hfilt : (A.erase u).filter
            (fun i => (M - st.bitPos i % M) % M = (M - st.bitPos u % M) % M) =
            (A.filter
              (fun i => (M - st.bitPos i % M) % M = (M - st.bitPos u % M) % M)).erase u := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        simp only [↓reduceIte, hfilt, Finset.card_erase_add_one hmem]
      · have hfilt : (A.erase u).filter (fun i => (M - st.bitPos i % M) % M = t) =
            A.filter (fun i => (M - st.bitPos i % M) % M = t) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hA⟩, h⟩ => ⟨hA, h⟩, fun ⟨hA, h⟩ => ⟨⟨fun he => ht (he ▸ h.symm), hA⟩, h⟩⟩
        simp only [ht, ↓reduceIte, add_zero, hfilt]
    · rw [hoffM]
      refine packMask_sub_unit hou_lt _ _ (decide_eq_true ⟨u, huT, rfl⟩)
        (decide_eq_false fun ⟨i, hi, heq⟩ => (hact_imp i hi).1 (hoff_uniq i (hact_imp i hi).2 heq))
        fun t _ ht => Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          exact ⟨fun ⟨i, hi, heq⟩ =>
              ⟨i, by rw [Function.update_of_ne (fun h => by subst h; exact ht heq.symm)]; exact hi,
                heq⟩,
            fun ⟨i, hi, heq⟩ => ⟨i, (hact_imp i hi).2, heq⟩⟩)
    · rw [hoffRM]
      refine packMask_sub_unit (Nat.mod_lt _ hM) _ _ (decide_eq_true ⟨u, huT, rfl⟩)
        (decide_eq_false fun ⟨i, hi, heq⟩ =>
          (hact_imp i hi).1 (hoff_uniq i (hact_imp i hi).2
            (zmodDiff_neg_inj (hbd i (hact_imp i hi).2).2 hou_lt heq)))
        fun t _ ht => Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          exact ⟨fun ⟨i, hi, heq⟩ =>
              ⟨i, by rw [Function.update_of_ne (fun h => by subst h; exact ht heq.symm)]; exact hi,
                heq⟩,
            fun ⟨i, hi, heq⟩ => ⟨i, (hact_imp i hi).2, heq⟩⟩)
    · rw [hbmM]
      refine packMask_sub_unit hbmu_lt _ _ (decide_eq_true ⟨u, huT, rfl⟩)
        (decide_eq_false fun ⟨i, hi, heq⟩ => (hact_imp i hi).1 (hbm_uniq i (hact_imp i hi).2 heq))
        fun t _ ht => Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          exact ⟨fun ⟨i, hi, heq⟩ =>
              ⟨i, by rw [Function.update_of_ne (fun h => by subst h; exact ht heq.symm)]; exact hi,
                heq⟩,
            fun ⟨i, hi, heq⟩ => ⟨i, (hact_imp i hi).2, heq⟩⟩)
    · rw [hbmRM]
      refine packMask_sub_unit (Nat.mod_lt _ hM) _ _ (decide_eq_true ⟨u, huT, rfl⟩)
        (decide_eq_false fun ⟨i, hi, heq⟩ => by
          have hlti := zmodDiff_lt (M := M) (a := st.bitPos i) (b := st.offset i) hM
          exact (hact_imp i hi).1 (hbm_uniq i (hact_imp i hi).2
            (zmodDiff_neg_inj hlti hbmu_lt
              (by rwa [Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hbmu_lt]))))
        fun t _ ht => Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          exact ⟨fun ⟨i, hi, heq⟩ =>
              ⟨i, by rw [Function.update_of_ne (fun h => by subst h; exact ht heq.symm)]; exact hi,
                heq⟩,
            fun ⟨i, hi, heq⟩ => ⟨i, (hact_imp i hi).2, heq⟩⟩)
    · rw [hbmS]; exact hsum_sub _
    · rw [hoffR]; exact hsum_sub _
    · rw [hactS]; exact hsum_sub _
    · rw [hactR]; exact hsum_sub _

/-- `insertRaw` preserves `SidonInv` whenever `u` is inactive, `bNew` is fresh and collision-free
against existing pairs, and `offNew` is chosen by `pickOffset`. -/
theorem insertRaw_inv {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {st : SidonGatherState B w} (hinv : SidonInv st)
    {u : Fin B} (hu : st.active u = false) {bNew : ℕ} (hb_lt : bNew < 2 * w)
    (hb_fresh : ∀ i : Fin B, st.active i = true → st.bitPos i ≠ bNew)
    (hb_nocoll : ∀ i j : Fin B, st.active i = true → st.active j = true → i ≠ j →
      sidonGuard B <
        zmodDiff (sidonMod B) (sidonCenter (sidonMod B) (st.bitPos i) (st.offset i) (st.offset j))
          bNew)
    (res1 res2 : Option ℕ) :
    SidonInv (st.insertRaw u bNew (pickOffset st bNew res1 res2)) := by
  let offNew := pickOffset st bNew res1 res2
  obtain ⟨hoff_lt, hP1, hP2, hP3, hP4, hP5, hP6⟩ := pickOffset_spec hB hw hinv bNew res1 res2
  obtain ⟨hbd, hdist, hI1, hI2, hI3, hI4, hpos, hmult, hdiag, hbC, hbRC,
    hoffM, hoffRM, hbmM, hbmRM, hbmS, hoffR, hactS, hactR⟩ := hinv
  let G := sidonGuard B
  let M := sidonMod B
  let K := sidonSlotBits B
  let L := sidonCenterWidth B
  have hM : 0 < M := sidonMod_pos B
  let A := Finset.univ.filter fun i : Fin B => st.active i = true
  let A' := Finset.univ.filter fun i : Fin B => Function.update st.active u true i = true
  have huNotA : u ∉ A := by simp [A, hu]
  have hA'_eq : A' = insert u A := by
    ext i; simp only [A', A, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    by_cases hiu : i = u
    · subst hiu; simp
    · simp [hiu]
  have hact_cases : ∀ i, Function.update st.active u true i = true →
      i = u ∨ (i ≠ u ∧ st.active i = true) := fun i hi => by
    by_cases hiu : i = u
    · exact Or.inl hiu
    · rw [Function.update_of_ne hiu] at hi; exact Or.inr ⟨hiu, hi⟩
  have hsum_add : ∀ (f g : Fin B → ℕ), (∀ i ∈ A, f i = g i) →
      (∑ i ∈ A, g i) + f u = ∑ i ∈ A', f i := fun f g hfg => by
    rw [hA'_eq, Finset.sum_insert huNotA, Nat.add_comm]
    congr 1; exact Finset.sum_congr rfl fun i hi => (hfg i hi).symm
  have hbm_lt : zmodDiff M bNew offNew < M := zmodDiff_lt hM
  unfold SidonGatherState.insertRaw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases hact_cases i hi with rfl | ⟨hne, hia⟩
    · simp [hb_lt, hoff_lt]
    · simp only [Function.update_of_ne hne]; exact hbd i hia
  · intro i j hi hj hne
    rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · exact absurd rfl hne
      · simp only [Function.update_self, Function.update_of_ne hju]
        exact (hb_fresh j hja).symm
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · simp only [Function.update_self, Function.update_of_ne hiu]
        exact hb_fresh i hia
      · simp only [Function.update_of_ne hiu, Function.update_of_ne hju]
        exact hdist i j hia hja hne
  · intro i j k hi hj hk hij
    have hk_tr : isTrackedBit st bNew res1 res2 (Function.update st.bitPos u bNew k) := by
      rcases hact_cases k hk with rfl | ⟨hku, hka⟩
      · simp only [Function.update_self]; exact isTrackedBit_new st bNew res1 res2
      · simp only [Function.update_of_ne hku]; exact Or.inl ⟨k, hka, rfl⟩
    rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · exact absurd rfl hij
      · simp only [Function.update_self, Function.update_of_ne hju]
        exact hP1 j hja _ hk_tr
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · simp only [Function.update_self, Function.update_of_ne hiu]
        exact hP2 i hia _ hk_tr
      · simp only [Function.update_of_ne hiu, Function.update_of_ne hju]
        rcases hact_cases k hk with rfl | ⟨hku, hka⟩
        · simp only [Function.update_self]; exact hb_nocoll i j hia hja hij
        · simp only [Function.update_of_ne hku]; exact hI1 i j k hia hja hka hij
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h12 h34 h13 h14 h23 h24
    dsimp only at h1 h2 h3 h4
    rcases hact_cases i₁ h1 with rfl | ⟨hi1, ha1⟩
    · have hj1 : j₁ ≠ i₁ := h12.symm
      have hi2 : i₂ ≠ i₁ := h13.symm
      have hj2 : j₂ ≠ i₁ := h14.symm
      have ha2 : st.active j₁ = true := by rwa [Function.update_of_ne hj1] at h2
      have ha3 : st.active i₂ = true := by rwa [Function.update_of_ne hi2] at h3
      have ha4 : st.active j₂ = true := by rwa [Function.update_of_ne hj2] at h4
      simp only [Function.update_self, Function.update_of_ne hj1,
        Function.update_of_ne hi2, Function.update_of_ne hj2]
      exact hP3 j₁ i₂ j₂ ha2 ha3 ha4 h34
    · rcases hact_cases j₁ h2 with rfl | ⟨hj1, ha2⟩
      · have hi2 : i₂ ≠ j₁ := h23.symm
        have hj2 : j₂ ≠ j₁ := h24.symm
        have ha3 : st.active i₂ = true := by rwa [Function.update_of_ne hi2] at h3
        have ha4 : st.active j₂ = true := by rwa [Function.update_of_ne hj2] at h4
        simp only [Function.update_self, Function.update_of_ne hi1,
          Function.update_of_ne hi2, Function.update_of_ne hj2]
        exact hP4 i₁ i₂ j₂ ha1 ha3 ha4 h34
      · rcases hact_cases i₂ h3 with rfl | ⟨hi2, ha3⟩
        · have hj2 : j₂ ≠ i₂ := h34.symm
          have ha4 : st.active j₂ = true := by rwa [Function.update_of_ne hj2] at h4
          simp only [Function.update_self, Function.update_of_ne hi1,
            Function.update_of_ne hj1, Function.update_of_ne hj2]
          exact zmodFar_symm (hP3 j₂ i₁ j₁ ha4 ha1 ha2 h12)
        · rcases hact_cases j₂ h4 with rfl | ⟨hj2, ha4⟩
          · simp only [Function.update_self, Function.update_of_ne hi1,
              Function.update_of_ne hj1, Function.update_of_ne hi2]
            exact zmodFar_symm (hP4 i₂ i₁ j₁ ha3 ha1 ha2 h12)
          · simp only [Function.update_of_ne hi1, Function.update_of_ne hj1,
              Function.update_of_ne hi2, Function.update_of_ne hj2]
            exact hI2 i₁ j₁ i₂ j₂ ha1 ha2 ha3 ha4 h12 h34 h13 h14 h23 h24
  · intro i j hi hj hne
    rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · exact absurd rfl hne
      · simp only [Function.update_self, Function.update_of_ne hju]; exact hP5 j hja
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · simp only [Function.update_self, Function.update_of_ne hiu]; exact zmodFar_symm (hP5 i hia)
      · simp only [Function.update_of_ne hiu, Function.update_of_ne hju]; exact hI3 i j hia hja hne
  · intro i j hi hj hne
    rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · exact absurd rfl hne
      · simp only [Function.update_self, Function.update_of_ne hju]; exact hP6 j hja
    · rcases hact_cases j hj with rfl | ⟨hju, hja⟩
      · simp only [Function.update_self, Function.update_of_ne hiu]; exact zmodFar_symm (hP6 i hia)
      · simp only [Function.update_of_ne hiu, Function.update_of_ne hju]; exact hI4 i j hia hja hne
  · rw [hpos]
    have := hsum_add (fun i => 2 ^ Function.update st.bitPos u bNew i) (fun i => 2 ^ st.bitPos i)
      (fun i hi => by
        have hne : i ≠ u := fun h => huNotA (h ▸ hi)
        simp [Function.update_of_ne hne])
    simpa only [Function.update_self] using this
  · rw [hmult]
    have := hsum_add
      (fun i => 2 ^ (2 * w + Function.update st.offset u offNew i -
        Function.update st.bitPos u bNew i))
      (fun i => 2 ^ (2 * w + st.offset i - st.bitPos i))
      (fun i hi => by
        have hne : i ≠ u := fun h => huNotA (h ▸ hi)
        simp [Function.update_of_ne hne])
    simpa only [Function.update_self] using this
  · rw [hdiag]
    have := hsum_add (fun i => 2 ^ Function.update st.offset u offNew i) (fun i => 2 ^ st.offset i)
      (fun i hi => by
        have hne : i ≠ u := fun h => huNotA (h ▸ hi)
        simp [Function.update_of_ne hne])
    simpa only [Function.update_self] using this
  · rw [hbC]
    refine packRadix_add_unit (Nat.mod_lt bNew hM) _ _ fun t _ => ?_
    change (A'.filter (fun i => Function.update st.bitPos u bNew i % M = t)).card =
      (A.filter (fun i => st.bitPos i % M = t)).card + if t = bNew % M then 1 else 0
    rw [hA'_eq]
    have hfilt : (insert u A).filter (fun i => Function.update st.bitPos u bNew i % M = t) =
        (if bNew % M = t then insert u (A.filter (fun i => st.bitPos i % M = t))
         else A.filter (fun i => st.bitPos i % M = t)) := by
      ext i
      by_cases hiu : i = u
      · subst hiu
        by_cases ht : bNew % M = t <;> simp [ht, huNotA]
      · by_cases ht : bNew % M = t <;> simp [hiu, ht]
    rw [hfilt]
    by_cases ht : t = bNew % M
    · subst ht; simp only [↓reduceIte]
      exact Finset.card_insert_of_notMem (fun h => huNotA (Finset.mem_filter.mp h).1)
    · have ht' : ¬ bNew % M = t := Ne.symm ht
      simp only [ht', ht, ↓reduceIte, add_zero]
  · rw [hbRC]
    refine packRadix_add_unit (Nat.mod_lt _ hM) _ _ fun t _ => ?_
    change (A'.filter (fun i => (M - Function.update st.bitPos u bNew i % M) % M = t)).card =
      (A.filter (fun i => (M - st.bitPos i % M) % M = t)).card +
        if t = (M - bNew % M) % M then 1 else 0
    rw [hA'_eq]
    have hfilt : (insert u A).filter
        (fun i => (M - Function.update st.bitPos u bNew i % M) % M = t) =
        (if (M - bNew % M) % M = t then
          insert u (A.filter (fun i => (M - st.bitPos i % M) % M = t))
         else A.filter (fun i => (M - st.bitPos i % M) % M = t)) := by
      ext i
      by_cases hiu : i = u
      · subst hiu
        by_cases ht : (M - bNew % M) % M = t <;> simp [ht, huNotA]
      · by_cases ht : (M - bNew % M) % M = t <;> simp [hiu, ht]
    rw [hfilt]
    by_cases ht : t = (M - bNew % M) % M
    · subst ht; simp only [↓reduceIte]
      exact Finset.card_insert_of_notMem (fun h => huNotA (Finset.mem_filter.mp h).1)
    · have ht' : ¬ (M - bNew % M) % M = t := Ne.symm ht
      simp only [ht', ht, ↓reduceIte, add_zero]
  · rw [hoffM]
    refine packMask_add_unit hoff_lt _ _
      (decide_eq_true ⟨u, by simp, by simp⟩)
      (decide_eq_false fun ⟨i, hi, heq⟩ => by
        have hfar := (hP5 i hi).1; rw [heq, zmodDiff_self hM] at hfar; omega)
      fun t _ ht => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩
          rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
          · simp at heq; exact absurd heq.symm ht
          · rw [Function.update_of_ne hiu] at heq; exact ⟨i, hia, heq⟩
        · rintro ⟨i, hi, heq⟩
          have hiu : i ≠ u := fun h => by subst h; rw [hu] at hi; exact Bool.noConfusion hi
          exact ⟨i, by rw [Function.update_of_ne hiu]; exact hi,
            by rw [Function.update_of_ne hiu]; exact heq⟩)
  · rw [hoffRM]
    refine packMask_add_unit (Nat.mod_lt _ hM) _ _
      (decide_eq_true ⟨u, by simp, by simp; rfl⟩)
      (decide_eq_false fun ⟨i, hi, heq⟩ => by
        have heq' := zmodDiff_neg_inj (hbd i hi).2 hoff_lt heq
        have hfar := (hP5 i hi).1; rw [heq', zmodDiff_self hM] at hfar; omega)
      fun t _ ht => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩
          rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
          · simp at heq; exact absurd heq.symm ht
          · rw [Function.update_of_ne hiu] at heq; exact ⟨i, hia, heq⟩
        · rintro ⟨i, hi, heq⟩
          have hiu : i ≠ u := fun h => by subst h; rw [hu] at hi; exact Bool.noConfusion hi
          exact ⟨i, by rw [Function.update_of_ne hiu]; exact hi,
            by rw [Function.update_of_ne hiu]; exact heq⟩)
  · rw [hbmM]
    refine packMask_add_unit hbm_lt _ _
      (decide_eq_true ⟨u, by simp, by simp; rfl⟩)
      (decide_eq_false fun ⟨i, hi, heq⟩ => by
        have hfar := (hP6 i hi).1; rw [heq, zmodDiff_self hM] at hfar; omega)
      fun t _ ht => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩
          rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
          · simp at heq; exact absurd heq.symm ht
          · rw [Function.update_of_ne hiu, Function.update_of_ne hiu] at heq; exact ⟨i, hia, heq⟩
        · rintro ⟨i, hi, heq⟩
          have hiu : i ≠ u := fun h => by subst h; rw [hu] at hi; exact Bool.noConfusion hi
          exact ⟨i, by rw [Function.update_of_ne hiu]; exact hi,
            by rw [Function.update_of_ne hiu, Function.update_of_ne hiu]; exact heq⟩)
  · rw [hbmRM]
    refine packMask_add_unit (Nat.mod_lt _ hM) _ _
      (decide_eq_true ⟨u, by simp, by simp; rfl⟩)
      (decide_eq_false fun ⟨i, hi, heq⟩ => by
        have hlti := zmodDiff_lt (M := M) (a := st.bitPos i) (b := st.offset i) hM
        have heq' := zmodDiff_neg_inj hlti hbm_lt (by
          rwa [Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hbm_lt])
        have hfar := (hP6 i hi).1; rw [heq', zmodDiff_self hM] at hfar; omega)
      fun t _ ht => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩
          rcases hact_cases i hi with rfl | ⟨hiu, hia⟩
          · simp at heq; exact absurd heq.symm ht
          · rw [Function.update_of_ne hiu, Function.update_of_ne hiu] at heq; exact ⟨i, hia, heq⟩
        · rintro ⟨i, hi, heq⟩
          have hiu : i ≠ u := fun h => by subst h; rw [hu] at hi; exact Bool.noConfusion hi
          exact ⟨i, by rw [Function.update_of_ne hiu]; exact hi,
            by rw [Function.update_of_ne hiu, Function.update_of_ne hiu]; exact heq⟩)
  · rw [hbmS]
    have := hsum_add
      (fun i => zmodDiff M (Function.update st.bitPos u bNew i)
        (Function.update st.offset u offNew i) * 2 ^ (i.val * B * L))
      (fun i => zmodDiff M (st.bitPos i) (st.offset i) * 2 ^ (i.val * B * L))
      (fun i hi => by
        have hne : i ≠ u := fun h => huNotA (h ▸ hi)
        simp [Function.update_of_ne hne])
    simpa only [Function.update_self] using this
  · rw [hoffR]
    have := hsum_add
      (fun j => Function.update st.offset u offNew j * 2 ^ (j.val * L))
      (fun j => st.offset j * 2 ^ (j.val * L))
      (fun j hj => by
        have hne : j ≠ u := fun h => huNotA (h ▸ hj)
        simp [Function.update_of_ne hne])
    simpa only [Function.update_self] using this
  · rw [hactS]
    exact hsum_add (fun i => 2 ^ (i.val * B * L)) (fun i => 2 ^ (i.val * B * L)) (fun _ _ => rfl)
  · rw [hactR]
    exact hsum_add (fun j => 2 ^ (j.val * L)) (fun j => 2 ^ (j.val * L)) (fun _ _ => rfl)

/-- **Main Dynamic Sidon Insertion Theorem (`addBit_spec`)**:
Inserting any fresh `bNew < 2 * w` into an inactive slot `u : Fin B` preserves `SidonInv`,
installs `bNew` at slot `u` with offset `offNew < sidonMod B`, leaves all other `active`/`bitPos`
entries unchanged, and relocates at most `2` existing active slots (explicitly returned in
`moves` with distinct slot indices and exact `(oldOffset, newOffset)` pairs). -/
theorem addBit_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {st : SidonGatherState B w} (hinv : SidonInv st)
    {u : Fin B} (hu : st.active u = false) {bNew : ℕ} (hb_lt : bNew < 2 * w)
    (hb_fresh : ∀ i : Fin B, st.active i = true → st.bitPos i ≠ bNew) :
    let res := st.addBit u bNew
    let st' := res.1
    let offNew := res.2.1
    let moves := res.2.2
    SidonInv st' ∧
    offNew < sidonMod B ∧
    st'.offset u = offNew ∧
    (∀ k : Fin B, st'.active k = if k = u then true else st.active k) ∧
    (∀ k : Fin B, st'.active k = true →
      st'.bitPos k = if k = u then bNew else st.bitPos k) ∧
    moves.length ≤ 2 ∧
    (moves.map Prod.fst).Nodup ∧
    (∀ m ∈ moves, st.active m.1 = true ∧ m.1 ≠ u ∧
      m.2.1 = st.offset m.1 ∧ m.2.2 = st'.offset m.1 ∧
      m.2.1 < sidonMod B ∧ m.2.2 < sidonMod B) ∧
    (∀ k : Fin B, st.active k = true → k ∉ moves.map Prod.fst →
      st'.offset k = st.offset k) := by
  have hfind := findCollidingPair_spec hB hw hinv bNew
  unfold SidonGatherState.addBit
  cases hfp : findCollidingPair st bNew with
  | none =>
    rw [hfp] at hfind
    dsimp only
    have hinv' := insertRaw_inv hB hw hinv hu hb_lt hb_fresh hfind none none
    have hoff_lt := (pickOffset_spec hB hw hinv bNew none none).1
    refine ⟨hinv', hoff_lt, by simp [SidonGatherState.insertRaw], ?_, ?_, by simp, by simp,
      by simp, ?_⟩
    · intro k; by_cases hku : k = u <;> simp [SidonGatherState.insertRaw, hku]
    · intro k _; by_cases hku : k = u <;> simp [SidonGatherState.insertRaw, hku]
    · intro k hk _
      have hku : k ≠ u := fun h => by subst h; rw [hu] at hk; exact Bool.noConfusion hk
      simp [SidonGatherState.insertRaw, hku]
  | some p =>
    rcases p with ⟨i₀, j₀⟩
    rw [hfp] at hfind
    obtain ⟨hi₀, hj₀, hij₀, hcoll⟩ := hfind
    dsimp only
    let M := sidonMod B
    let G := sidonGuard B
    have hM : 0 < M := sidonMod_pos B
    have hGM2 : 2 * G < M := by have := sidonGuard_lt_mod hB; omega
    have hi₀u : i₀ ≠ u := fun h => by subst h; rw [hu] at hi₀; exact Bool.noConfusion hi₀
    have hj₀u : j₀ ≠ u := fun h => by subst h; rw [hu] at hj₀; exact Bool.noConfusion hj₀
    -- Step 1: Delete `i₀` and `j₀`.
    let st₁a := st.delBit i₀
    let st₁ := st₁a.delBit j₀
    have hinv₁a : SidonInv st₁a := delBit_inv hinv i₀
    have hinv₁ : SidonInv st₁ := delBit_inv hinv₁a j₀
    have hst₁a_act : ∀ k, st₁a.active k = if k = i₀ then false else st.active k := fun k => by
      dsimp only [st₁a, SidonGatherState.delBit]
      simp only [hi₀, Bool.true_eq_false, ↓reduceIte]
      by_cases hk : k = i₀ <;> simp [hk]
    have hj₀_1a : st₁a.active j₀ = true := by
      rw [hst₁a_act]; simp only [hij₀.symm, ↓reduceIte]; exact hj₀
    have hst₁_act : ∀ k, st₁.active k =
        if k = j₀ ∨ k = i₀ then false else st.active k := fun k => by
      dsimp only [st₁, SidonGatherState.delBit]
      simp only [hj₀_1a, Bool.true_eq_false, ↓reduceIte]
      by_cases hk1 : k = j₀
      · subst hk1; simp
      · by_cases hk2 : k = i₀
        · subst hk2; simp [hst₁a_act, hk1]
        · simp [hk1, hk2, hst₁a_act]
    have hst₁_bp : st₁.bitPos = st.bitPos :=
      (delBit_bitPos st₁a j₀).trans (delBit_bitPos st i₀)
    have hst₁_off : st₁.offset = st.offset :=
      (delBit_offset st₁a j₀).trans (delBit_offset st i₀)
    -- 2-Element Collision Elimination: `bNew` has ZERO collisions with pairs in `st₁`!
    have h1_active_imp : ∀ k, st₁.active k = true → k ≠ i₀ ∧ k ≠ j₀ ∧ st.active k = true := by
      intro k hk; rw [hst₁_act] at hk
      by_cases h1 : k = j₀ ∨ k = i₀
      · simp only [h1, ↓reduceIte] at hk; exact Bool.noConfusion hk
      · simp only [h1, ↓reduceIte] at hk
        exact ⟨fun h => h1 (Or.inr h), fun h => h1 (Or.inl h), hk⟩
    have hbNew_nocoll₁ : ∀ i j : Fin B, st₁.active i = true → st₁.active j = true → i ≠ j →
        G < zmodDiff M (sidonCenter M (st₁.bitPos i) (st₁.offset i) (st₁.offset j)) bNew := by
      intro i j hi hj hij
      obtain ⟨hii₀, hij₀', hia⟩ := h1_active_imp i hi
      obtain ⟨hji₀, hjj₀, hja⟩ := h1_active_imp j hj
      rw [hst₁_bp, hst₁_off]
      by_contra hle
      have hfar := hinv.2.2.2.1 i₀ j₀ i j hi₀ hj₀ hia hja hij₀ hij
        hii₀.symm hji₀.symm hij₀'.symm hjj₀.symm
      have hle' :
          zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) (st.offset j)) bNew ≤ G := by
        omega
      rcases zmodDiff_triangle_le hM hGM2 hcoll hle' with h1 | h2
      · have := hfar.1; dsimp only [M, G] at h1; omega
      · have := hfar.2; dsimp only [M, G] at h2; omega
    -- Step 2: Insert `(u, bNew)` into `st₁` with `res1 = some bi₀, res2 = some bj₀`.
    have hu₁ : st₁.active u = false := by
      rw [hst₁_act]; split_ifs <;> [rfl; exact hu]
    have hbfresh₁ : ∀ i, st₁.active i = true → st₁.bitPos i ≠ bNew := fun i hi => by
      rw [hst₁_bp]; exact hb_fresh i (h1_active_imp i hi).2.2
    let offNew := pickOffset st₁ bNew (some (st.bitPos i₀)) (some (st.bitPos j₀))
    let st₂ := st₁.insertRaw u bNew offNew
    have hinv₂ : SidonInv st₂ :=
      insertRaw_inv hB hw hinv₁ hu₁ hb_lt hbfresh₁ hbNew_nocoll₁
        (some (st.bitPos i₀)) (some (st.bitPos j₀))
    have hP₂ := pickOffset_spec hB hw hinv₁ bNew (some (st.bitPos i₀)) (some (st.bitPos j₀))
    -- Step 3: Insert `(i₀, st.bitPos i₀)` into `st₂` with `res1 = some bj₀, res2 = none`.
    have hi₀_2 : st₂.active i₀ = false := by
      dsimp only [st₂, SidonGatherState.insertRaw]
      rw [Function.update_of_ne hi₀u, hst₁_act]; simp
    have hbi₀_lt : st.bitPos i₀ < 2 * w := (hinv.1 i₀ hi₀).1
    have hbi₀_fresh₂ : ∀ i, st₂.active i = true → st₂.bitPos i ≠ st.bitPos i₀ := fun i hi => by
      dsimp only [st₂, SidonGatherState.insertRaw] at hi ⊢
      by_cases hiu : i = u
      · rw [hiu, Function.update_self]; exact (hb_fresh i₀ hi₀).symm
      · rw [Function.update_of_ne hiu] at hi ⊢
        obtain ⟨hii₀, _, hia⟩ := h1_active_imp i hi
        rw [hst₁_bp]; exact hinv.2.1 i i₀ hia hi₀ hii₀
    have hbi₀_nocoll₂ : ∀ i j : Fin B, st₂.active i = true → st₂.active j = true → i ≠ j →
        G < zmodDiff M (sidonCenter M (st₂.bitPos i) (st₂.offset i) (st₂.offset j))
          (st.bitPos i₀) := by
      intro i j hi hj hij
      dsimp only [st₂, SidonGatherState.insertRaw] at hi hj ⊢
      by_cases hiu : i = u
      · rw [hiu] at hij ⊢
        have hju : j ≠ u := hij.symm
        rw [Function.update_of_ne hju] at hj
        simp only [Function.update_self, Function.update_of_ne hju]
        exact hP₂.2.1 j hj (st.bitPos i₀) (Or.inr (Or.inr (Or.inl rfl)))
      · by_cases hju : j = u
        · rw [hju]
          rw [Function.update_of_ne hiu] at hi
          simp only [Function.update_self, Function.update_of_ne hiu]
          exact hP₂.2.2.1 i hi (st.bitPos i₀) (Or.inr (Or.inr (Or.inl rfl)))
        · rw [Function.update_of_ne hiu] at hi
          rw [Function.update_of_ne hju] at hj
          simp only [Function.update_of_ne hiu, Function.update_of_ne hju, hst₁_bp, hst₁_off]
          exact hinv.2.2.1 i j i₀ (h1_active_imp i hi).2.2 (h1_active_imp j hj).2.2 hi₀ hij
    let oi₀' := pickOffset st₂ (st.bitPos i₀) (some (st.bitPos j₀)) none
    let st₃ := st₂.insertRaw i₀ (st.bitPos i₀) oi₀'
    have hinv₃ : SidonInv st₃ :=
      insertRaw_inv hB hw hinv₂ hi₀_2 hbi₀_lt hbi₀_fresh₂ hbi₀_nocoll₂ (some (st.bitPos j₀)) none
    have hP₃ := pickOffset_spec hB hw hinv₂ (st.bitPos i₀) (some (st.bitPos j₀)) none
    -- Step 4: Insert `(j₀, st.bitPos j₀)` into `st₃` with `res1 = none, res2 = none`.
    have hj₀_3 : st₃.active j₀ = false := by
      dsimp only [st₃, st₂, SidonGatherState.insertRaw]
      rw [Function.update_of_ne hij₀.symm, Function.update_of_ne hj₀u, hst₁_act]; simp
    have hbj₀_lt : st.bitPos j₀ < 2 * w := (hinv.1 j₀ hj₀).1
    have hbj₀_fresh₃ : ∀ i, st₃.active i = true → st₃.bitPos i ≠ st.bitPos j₀ := fun i hi => by
      dsimp only [st₃, st₂, SidonGatherState.insertRaw] at hi ⊢
      by_cases hi1 : i = i₀
      · rw [hi1, Function.update_self]; exact hinv.2.1 i₀ j₀ hi₀ hj₀ hij₀
      · rw [Function.update_of_ne hi1] at hi ⊢
        by_cases hiu : i = u
        · rw [hiu, Function.update_self]; exact (hb_fresh j₀ hj₀).symm
        · rw [Function.update_of_ne hiu] at hi ⊢
          obtain ⟨_, hij₀', hia⟩ := h1_active_imp i hi
          rw [hst₁_bp]; exact hinv.2.1 i j₀ hia hj₀ hij₀'
    have hbj₀_nocoll₃ : ∀ i j : Fin B, st₃.active i = true → st₃.active j = true → i ≠ j →
        G < zmodDiff M (sidonCenter M (st₃.bitPos i) (st₃.offset i) (st₃.offset j))
          (st.bitPos j₀) := by
      intro i j hi hj hij
      dsimp only [st₃, SidonGatherState.insertRaw] at hi hj ⊢
      by_cases hi1 : i = i₀
      · rw [hi1] at hij ⊢
        have hj1 : j ≠ i₀ := hij.symm
        rw [Function.update_of_ne hj1] at hj
        simp only [Function.update_self, Function.update_of_ne hj1]
        exact hP₃.2.1 j hj (st.bitPos j₀) (Or.inr (Or.inr (Or.inl rfl)))
      · by_cases hj1 : j = i₀
        · rw [hj1]
          rw [Function.update_of_ne hi1] at hi
          simp only [Function.update_self, Function.update_of_ne hi1]
          exact hP₃.2.2.1 i hi (st.bitPos j₀) (Or.inr (Or.inr (Or.inl rfl)))
        · rw [Function.update_of_ne hi1] at hi
          rw [Function.update_of_ne hj1] at hj
          simp only [Function.update_of_ne hi1, Function.update_of_ne hj1]
          dsimp only [st₂, SidonGatherState.insertRaw] at hi hj ⊢
          by_cases hiu : i = u
          · rw [hiu] at hij ⊢
            have hju : j ≠ u := hij.symm
            rw [Function.update_of_ne hju] at hj
            simp only [Function.update_self, Function.update_of_ne hju]
            exact hP₂.2.1 j hj (st.bitPos j₀) (Or.inr (Or.inr (Or.inr rfl)))
          · by_cases hju : j = u
            · rw [hju]
              rw [Function.update_of_ne hiu] at hi
              simp only [Function.update_self, Function.update_of_ne hiu]
              exact hP₂.2.2.1 i hi (st.bitPos j₀) (Or.inr (Or.inr (Or.inr rfl)))
            · rw [Function.update_of_ne hiu] at hi
              rw [Function.update_of_ne hju] at hj
              simp only [Function.update_of_ne hiu, Function.update_of_ne hju, hst₁_bp, hst₁_off]
              exact hinv.2.2.1 i j j₀ (h1_active_imp i hi).2.2 (h1_active_imp j hj).2.2 hj₀ hij
    let oj₀' := pickOffset st₃ (st.bitPos j₀) none none
    let st₄ := st₃.insertRaw j₀ (st.bitPos j₀) oj₀'
    have hinv₄ : SidonInv st₄ :=
      insertRaw_inv hB hw hinv₃ hj₀_3 hbj₀_lt hbj₀_fresh₃ hbj₀_nocoll₃ none none
    have hP₄ := pickOffset_spec hB hw hinv₃ (st.bitPos j₀) none none
    -- Assemble all 9 clauses of `addBit_spec`!
    refine ⟨hinv₄, hP₂.1, ?_, ?_, ?_, by simp, by simp [hij₀], ?_, ?_⟩
    · dsimp only [st₄, st₃, st₂, SidonGatherState.insertRaw]
      rw [Function.update_of_ne hj₀u.symm, Function.update_of_ne hi₀u.symm, Function.update_self]
    · intro k
      dsimp only [st₄, st₃, st₂, SidonGatherState.insertRaw]
      by_cases hk1 : k = j₀
      · subst hk1; simp [hj₀u, hj₀]
      · rw [Function.update_of_ne hk1]
        by_cases hk2 : k = i₀
        · subst hk2; simp [hi₀u, hi₀]
        · rw [Function.update_of_ne hk2]
          by_cases hku : k = u
          · subst hku; simp
          · rw [Function.update_of_ne hku, hst₁_act]; simp [hk1, hk2, hku]
    · intro k _
      dsimp only [st₄, st₃, st₂, SidonGatherState.insertRaw]
      by_cases hk1 : k = j₀
      · subst hk1; simp [hj₀u]
      · rw [Function.update_of_ne hk1]
        by_cases hk2 : k = i₀
        · subst hk2; simp [hi₀u]
        · rw [Function.update_of_ne hk2]
          by_cases hku : k = u
          · subst hku; simp
          · rw [Function.update_of_ne hku, hst₁_bp]; simp [hku]
    · intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · refine ⟨hi₀, hi₀u, rfl, ?_, (hinv.1 i₀ hi₀).2, hP₃.1⟩
        dsimp only [st₄, st₃, SidonGatherState.insertRaw]
        rw [Function.update_of_ne hij₀, Function.update_self]
      · refine ⟨hj₀, hj₀u, rfl, ?_, (hinv.1 j₀ hj₀).2, hP₄.1⟩
        dsimp only [st₄, SidonGatherState.insertRaw]
        rw [Function.update_self]
    · intro k hk hnot
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hnot
      have hku : k ≠ u := fun h => by subst h; rw [hu] at hk; exact Bool.noConfusion hk
      dsimp only [st₄, st₃, st₂, SidonGatherState.insertRaw]
      rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1,
        Function.update_of_ne hku, hst₁_off]

/-! ## Section 4: Concrete Non-Degenerate Witness -/

/-- Non-degenerate witness instantiating `SidonGatherState` (`B = 2`, `w = 262144`) via
`addBit`, verifying exact `gather_testBit` extraction on two distinct bits and `delBit_inv`. -/
theorem sidon_nonvacuity_witness :
    let B := 2
    let w := 4096 * B ^ 6
    let st0 := SidonGatherState.empty B w
    let r1 := st0.addBit ⟨0, by decide⟩ 5
    let r2 := r1.1.addBit ⟨1, by decide⟩ 17
    SidonInv r2.1 ∧
    (r2.1.gather (2 ^ 5 + 2 ^ 17)).testBit (r2.1.offset ⟨0, by decide⟩) = true ∧
    (r2.1.gather (2 ^ 5)).testBit (r2.1.offset ⟨1, by decide⟩) = false ∧
    SidonInv (r2.1.delBit ⟨0, by decide⟩) := by
  have hB : 2 ≤ 2 := le_rfl
  have hw : 4096 * 2 ^ 6 ≤ 4096 * 2 ^ 6 := le_rfl
  have h0 : SidonInv (SidonGatherState.empty 2 (4096 * 2 ^ 6)) := sidonInv_empty _ _
  have h1 := addBit_spec hB hw h0 (u := ⟨0, by decide⟩) rfl (bNew := 5) (by omega)
    (fun _ hi => by simp at hi)
  have hu1 : ((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.active
      ⟨1, by decide⟩ = false := by
    rw [h1.2.2.2.1 ⟨1, by decide⟩]; simp
  have hf1 : ∀ i : Fin 2,
      ((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.active i = true →
      ((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.bitPos i ≠ 17 := by
    intro i hi
    have hact := h1.2.2.2.1 i
    rw [hi] at hact
    have hi0 : i = ⟨0, by decide⟩ := by
      by_contra hne
      simp only [hne, ↓reduceIte, SidonGatherState.empty_active] at hact
      exact Bool.noConfusion hact
    rw [h1.2.2.2.2.1 i hi]; simp only [hi0, ↓reduceIte]; decide
  have h2 := addBit_spec hB hw h1.1 hu1 (bNew := 17) (by omega) hf1
  have ha0 : (((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.addBit
      ⟨1, by decide⟩ 17).1.active ⟨0, by decide⟩ = true := by
    rw [h2.2.2.2.1 ⟨0, by decide⟩]; simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩
      by decide, ↓reduceIte, h1.2.2.2.1 ⟨0, by decide⟩]
  have ha1 : (((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.addBit
      ⟨1, by decide⟩ 17).1.active ⟨1, by decide⟩ = true := by
    rw [h2.2.2.2.1 ⟨1, by decide⟩]; simp
  have hb0 : (((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.addBit
      ⟨1, by decide⟩ 17).1.bitPos ⟨0, by decide⟩ = 5 := by
    rw [h2.2.2.2.2.1 ⟨0, by decide⟩ ha0]
    simp only [show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte,
      h1.2.2.2.2.1 ⟨0, by decide⟩ (by rw [h1.2.2.2.1 ⟨0, by decide⟩]; simp)]
  have hb1 : (((SidonGatherState.empty 2 (4096 * 2 ^ 6)).addBit ⟨0, by decide⟩ 5).1.addBit
      ⟨1, by decide⟩ 17).1.bitPos ⟨1, by decide⟩ = 17 := by
    rw [h2.2.2.2.2.1 ⟨1, by decide⟩ ha1]; simp
  refine ⟨h2.1, ?_, ?_, delBit_inv h2.1 ⟨0, by decide⟩⟩
  · rw [gather_testBit hB h2.1 ha0, hb0]; decide
  · rw [gather_testBit hB h2.1 ha1, hb1]; decide

end Papers.arxiv_1803_09675
