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

public import Papers.arxiv_1803_09675.FusionMaxNode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix, Subtree, and Column-Relocation Helpers for `FusionMaxNode`

This module proves row-update, compressed-trie subtree, and Sidon column-relocation lemmas used
to establish invariant preservation of `FusionMaxNode.insert` and `FusionMaxNode.delete`.

## Main results

* `FusionMaxNode.gtBitMask_spec`, `FusionMaxNode.subRowsMask_spec`: exact specifications of the
  branching-bit threshold mask and subtree row mask helpers.
* `subtree_iff_mask_eq`: unified compressed-trie subtree characterization.
* `applyColMoves_addBit`: exact specification of applying `SidonGatherState.addBit` column moves
  to any `B × M` matrix supported on active Sidon offsets.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 1: Row Lemmas, Packed Updates, and Compressed-Trie Mask Specs -/

theorem expectedOffBitRow_lt {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv) (u : ℕ) :
    expectedOffBitRow nd u < 2 ^ sidonMod B := by
  rw [expectedOffBitRow_eq]
  split_ifs with hu hact
  · exact Nat.pow_lt_pow_right (by decide) (hinv.2.2.1.1 ⟨u, hu⟩ hact).2
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem expectedOffBitRow_testBit {B w : ℕ} {nd : FusionMaxNode B w} {u : Fin B}
    (hu : nd.sidon.active u = true) (c : ℕ) :
    (expectedOffBitRow nd u.val).testBit c = decide (nd.sidon.offset u = c) := by
  rw [expectedOffBitRow_eq]
  simp only [u.isLt, ↓reduceDIte, hu, ↓reduceIte, Nat.testBit_two_pow]

theorem expectedOffBitRow_disjoint {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {u₁ u₂ : ℕ} (hu₁ : u₁ < B) (hu₂ : u₂ < B) (hne : u₁ ≠ u₂) :
    expectedOffBitRow nd u₁ &&& expectedOffBitRow nd u₂ = 0 := by
  refine Nat.eq_of_testBit_eq fun c => ?_
  rw [Nat.testBit_and, Nat.zero_testBit]
  simp only [expectedOffBitRow_eq, hu₁, hu₂, ↓reduceDIte]
  split_ifs with h1 h2
  · rw [Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hc : nd.sidon.offset ⟨u₁, hu₁⟩ = c
    · have hne_off : nd.sidon.offset ⟨u₂, hu₂⟩ ≠ c := by
        intro h2c
        have heq := sidon_offset_inj hinv.2.2.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) (hc.trans h2c.symm)
        exact hne (congrArg Fin.val heq)
      simp [hc, hne_off]
    · simp [hc]
  · simp
  · simp
  · simp

theorem expectedLtOffRow_lt {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv) (u : ℕ) :
    expectedLtOffRow nd u < 2 ^ sidonMod B := by
  rw [expectedLtOffRow_eq]
  split_ifs
  · exact sum_two_pow_offset_lt hinv.2.2.1 _ fun v hv => (Finset.mem_filter.mp hv).2.1
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem expectedLtOffRow_testBit {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {u : Fin B} (hu : nd.sidon.active u = true) (c : ℕ) :
    (expectedLtOffRow nd u.val).testBit c =
      decide (∃ v : Fin B, nd.sidon.active v = true ∧ nd.sidon.offset v = c ∧
        nd.sidon.bitPos v < nd.sidon.bitPos u) := by
  rw [expectedLtOffRow_eq]
  simp only [u.isLt, ↓reduceDIte, hu, ↓reduceIte]
  let S := Finset.univ.filter (fun v : Fin B =>
    nd.sidon.active v = true ∧ nd.sidon.bitPos v < nd.sidon.bitPos u)
  have hinj : Set.InjOn nd.sidon.offset (S : Set (Fin B)) := fun a ha b hb heq =>
    sidon_offset_inj hinv.2.2.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) heq
  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, ⟨hv, hlt⟩, heq⟩ => ⟨v, hv, heq, hlt⟩, fun ⟨v, hv, heq, hlt⟩ => ⟨v, ⟨hv, hlt⟩, heq⟩⟩

theorem packMask_or_unit_row {B M : ℕ} (f : ℕ → Bool) (slot : Fin B) (hf : f slot.val = false) :
    packMask B M f ||| (1 <<< (slot.val * (M + 1))) =
      packMask B M (fun i => if i = slot.val then true else f i) := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_or, packMask_testBit, packMask_testBit, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow]
  by_cases hc : k < (M + 1) * B ∧ k % (M + 1) = 0
  · simp only [hc.1, hc.2, and_self, ↓reduceIte]
    have hdm : k = (k / (M + 1)) * (M + 1) := by
      have := Nat.div_add_mod k (M + 1); rw [Nat.mul_comm] at this; omega
    by_cases hks : k / (M + 1) = slot.val
    · have heq : slot.val * (M + 1) = k := by rw [← hks, ← hdm]
      simp [hks, heq, hf]
    · have hne : slot.val * (M + 1) ≠ k := fun h =>
        hks (by rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos M)])
      simp [hks, hne]
  · simp only [hc, ↓reduceIte, Bool.false_or]
    refine decide_eq_false fun h => hc ?_
    subst h
    exact ⟨by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left slot.isLt (Nat.succ_pos M),
      Nat.mul_mod_left _ _⟩

theorem packMask_sub_unit_row {B M : ℕ} (f : ℕ → Bool) (slot : Fin B) (hf : f slot.val = true) :
    packMask B M f - (1 <<< (slot.val * (M + 1))) =
      packMask B M (fun i => if i = slot.val then false else f i) := by
  have hadd : packMask B M (fun i => if i = slot.val then false else f i) +
      (1 <<< (slot.val * (M + 1))) = packMask B M f := by
    have hunit : 1 <<< (slot.val * (M + 1)) =
        packRadix (2 ^ (M + 1)) B (fun i => if i = slot.val then 1 else 0) := by
      rw [rowMat_eq_packRadix, Finset.sum_eq_single slot.val]
      · simp [Nat.shiftLeft_eq]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr slot.isLt) h
    rw [packMask_eq_packRadix]
    rw [hunit, packRadix_add_eq]
    unfold packRadix
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = slot.val
    · subst hi; simp [hf]
    · simp [hi]
  omega

theorem packRadix_add_row {B M : ℕ} (r : ℕ → ℕ) (slot : Fin B) (val : ℕ) (h0 : r slot.val = 0) :
    packRadix (2 ^ (M + 1)) B r + val * 2 ^ (slot.val * (M + 1)) =
      packRadix (2 ^ (M + 1)) B (fun i => if i = slot.val then val else r i) := by
  have hsingle : val * 2 ^ (slot.val * (M + 1)) =
      packRadix (2 ^ (M + 1)) B (fun i => if i = slot.val then val else 0) := by
    rw [rowMat_eq_packRadix, Finset.sum_eq_single slot.val]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr slot.isLt) h
  rw [hsingle, packRadix_add_eq]
  unfold packRadix
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = slot.val
  · subst hi; simp [h0]
  · simp [hi]

theorem packRadix_or_row {B M : ℕ} (r : ℕ → ℕ) (slot : Fin B) (val : ℕ)
    (hr : ∀ i < B, r i < 2 ^ M) (h0 : r slot.val = 0) (hv : val < 2 ^ M) :
    packRadix (2 ^ (M + 1)) B r ||| (val * 2 ^ (slot.val * (M + 1))) =
      packRadix (2 ^ (M + 1)) B (fun i => if i = slot.val then val else r i) := by
  have hsingle : val * 2 ^ (slot.val * (M + 1)) =
      packRadix (2 ^ (M + 1)) B (fun i => if i = slot.val then val else 0) := by
    rw [rowMat_eq_packRadix, Finset.sum_eq_single slot.val]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr slot.isLt) h
  rw [hsingle, (packRadix_bitOp r _ hr
    (fun i _ => by split_ifs <;> [exact hv; exact Nat.two_pow_pos _])).2.1]
  unfold packRadix
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = slot.val
  · subst hi; simp [h0]
  · simp [hi]

theorem packRadix_sub_row {B M : ℕ} (r : ℕ → ℕ) (slot : Fin B) :
    packRadix (2 ^ (M + 1)) B r - r slot.val * 2 ^ (slot.val * (M + 1)) =
      packRadix (2 ^ (M + 1)) B (fun i => if i = slot.val then 0 else r i) := by
  have hadd := packRadix_add_row (B := B) (M := M)
    (fun i => if i = slot.val then 0 else r i) slot (r slot.val) (by simp)
  have heq : packRadix (2 ^ (M + 1)) B
      (fun i => if i = slot.val then r slot.val else if i = slot.val then 0 else r i) =
      packRadix (2 ^ (M + 1)) B r := by
    unfold packRadix
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = slot.val <;> simp [hi]
  rw [heq] at hadd; omega

theorem packRadix_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packRadix b n f = packRadix b n g := by
  unfold packRadix
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem collapse_filter_offBit {B w : ℕ} (hB : 1 ≤ B) {st : SidonGatherState B w}
    (hsid : SidonInv st) (p : ℕ → Bool) :
    let M := sidonMod B
    let offR : ℕ → ℕ := fun u =>
      if hu : u < B then if st.active ⟨u, hu⟩ = true then 2 ^ st.offset ⟨u, hu⟩ else 0 else 0
    let res := collapseDisjointRows B M
      (expandRowFlags M (packMask B M p) &&& packRadix (2 ^ (M + 1)) B offR)
    res < 2 ^ M ∧
    ∀ c, res.testBit c = decide (∃ u : Fin B, p u.val = true ∧ st.active u = true ∧
      st.offset u = c) := by
  let M := sidonMod B
  let offR : ℕ → ℕ := fun u =>
    if hu : u < B then if st.active ⟨u, hu⟩ = true then 2 ^ st.offset ⟨u, hu⟩ else 0 else 0
  have hoff_lt : ∀ u < B, offR u < 2 ^ M := fun u hu => by
    dsimp only [offR]; simp only [hu, ↓reduceDIte]
    split_ifs with hact
    · exact Nat.pow_lt_pow_right (by decide) (hsid.1 ⟨u, hu⟩ hact).2
    · exact Nat.two_pow_pos _
  have hexp_lt : ∀ u < B, (if p u then 2 ^ M - 1 else 0) < 2 ^ M := fun u _ => by
    split_ifs
    · exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    · exact Nat.two_pow_pos _
  have hrow_and : ∀ u < B,
      (if p u then 2 ^ M - 1 else 0) &&& offR u = if p u then offR u else 0 := fun u hu => by
    split_ifs with hp
    · rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hoff_lt u hu)]
    · simp
  have hdisj : ∀ u₁ < B, ∀ u₂ < B, u₁ ≠ u₂ →
      ((if p u₁ then 2 ^ M - 1 else 0) &&& offR u₁) &&&
      ((if p u₂ then 2 ^ M - 1 else 0) &&& offR u₂) = 0 := fun u₁ hu₁ u₂ hu₂ hne => by
    rw [hrow_and u₁ hu₁, hrow_and u₂ hu₂]
    refine Nat.eq_of_testBit_eq fun c => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    dsimp only [offR]
    simp only [hu₁, hu₂, ↓reduceDIte]
    split_ifs with hp1 h1 hp2 h2
    · rw [Nat.testBit_two_pow, Nat.testBit_two_pow]
      by_cases hc : st.offset ⟨u₁, hu₁⟩ = c
      · have hne_off : st.offset ⟨u₂, hu₂⟩ ≠ c := fun h2c =>
          hne (congrArg Fin.val (sidon_offset_inj hsid
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) (hc.trans h2c.symm)))
        simp [hc, hne_off]
      · simp [hc]
    all_goals simp
  have hcol : collapseDisjointRows B M
      (expandRowFlags M (packMask B M p) &&& packRadix (2 ^ (M + 1)) B offR) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin B => p u.val = true ∧ st.active u = true),
        2 ^ st.offset u := by
    rw [expandRowFlags_eq, (packRadix_bitOp _ _ hexp_lt hoff_lt).1,
      collapseDisjointRows_eq hB _
        (fun u hu => Nat.and_le_right.trans_lt (hoff_lt u hu)) hdisj]
    have hsum1 : ∑ u ∈ Finset.range B, ((if p u = true then 2 ^ M - 1 else 0) &&& offR u) =
        ∑ u : Fin B, if p u.val = true ∧ st.active u = true then 2 ^ st.offset u else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hrow_and u.val u.isLt]
      dsimp only [offR]; simp only [u.isLt, ↓reduceDIte]
      cases p u.val <;> cases st.active u <;> simp
    rw [hsum1, Finset.sum_filter]
  dsimp only
  rw [hcol]
  refine ⟨sum_two_pow_offset_lt hsid _ fun u hu => (Finset.mem_filter.mp hu).2.2, fun c => ?_⟩
  let S := Finset.univ.filter (fun u : Fin B => p u.val = true ∧ st.active u = true)
  have hinj : Set.InjOn st.offset (S : Set (Fin B)) := fun a ha b hb heq =>
    sidon_offset_inj hsid
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.2⟩) heq
  rw [← Finset.sum_image (f := fun e => 2 ^ e) hinj, testBit_sum_two_pow]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, ⟨hp, ha⟩, heq⟩ => ⟨u, hp, ha, heq⟩, fun ⟨u, hp, ha, heq⟩ => ⟨u, ⟨hp, ha⟩, heq⟩⟩

/-- Exact specification of `FusionMaxNode.gtBitMask`. -/
theorem FusionMaxNode.gtBitMask_spec {B w : ℕ} (hB : 2 ≤ B) (hbw : 2 * w < 2 ^ sidonMod B)
    {nd : FusionMaxNode B w} (hinv : nd.Inv) {d : ℕ} (hd : d < 2 * w) :
    nd.gtBitMask d < 2 ^ sidonMod B ∧
    ∀ c, (nd.gtBitMask d).testBit c =
      decide (∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
        d < nd.sidon.bitPos u) := by
  have ⟨_, _, hsid, _, _, hsR, hbpV, _, _, hoffM, _⟩ := hinv
  have hbp_lt : ∀ u < B, (if h : u < B then if nd.sidon.active ⟨u, h⟩ = true then
      nd.sidon.bitPos ⟨u, h⟩ else 0 else 0) < 2 ^ sidonMod B := fun u hu => by
    simp only [hu, ↓reduceDIte]
    split_ifs with hact
    · exact (hsid.1 ⟨u, hu⟩ hact).1.trans hbw
    · exact Nat.two_pow_pos _
  rw [FusionMaxNode.gtBitMask_eq]
  dsimp only
  rw [hsR, hbpV, hoffM, compareBitPosVec_spec (by omega) _ _ hbp_lt]
  dsimp only
  have hcol := collapse_filter_offBit (by omega) hsid
    (fun u => (if h : u < B then nd.sidon.active ⟨u, h⟩ else false) &&
      decide (d < if h : u < B then if nd.sidon.active ⟨u, h⟩ = true then
        nd.sidon.bitPos ⟨u, h⟩ else 0 else 0))
  dsimp only at hcol
  have hoff_unfold : expectedOffBitRow nd = (fun u => if hu : u < B then
      if nd.sidon.active ⟨u, hu⟩ = true then 2 ^ nd.sidon.offset ⟨u, hu⟩ else 0 else 0) := rfl
  rw [hoff_unfold]
  refine ⟨hcol.1, fun c => ?_⟩
  rw [hcol.2 c]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨u, hp, ha, hoff⟩
    simp only [u.isLt, ↓reduceDIte, ha, Bool.true_and, ↓reduceIte, decide_eq_true_eq] at hp
    exact ⟨u, ha, hoff, hp⟩
  · rintro ⟨u, ha, hoff, hlt⟩
    exact ⟨u, by simp [u.isLt, ha, hlt], ha, hoff⟩

/-- Exact specification of `FusionMaxNode.subRowsMask`. -/
theorem FusionMaxNode.subRowsMask_spec {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {refCare refDir mask : ℕ} (hc : refCare < 2 ^ sidonMod B) (hd : refDir < 2 ^ sidonMod B)
    (hm : mask < 2 ^ sidonMod B) :
    nd.subRowsMask refCare refDir mask =
      packMask B (sidonMod B) (fun i => if h : i < B then nd.active ⟨i, h⟩ &&
        decide ((expectedCareRow nd i &&& mask) = (refCare &&& mask) ∧
                (expectedDirRow nd i &&& mask) = (refDir &&& mask)) else false) := by
  have ⟨_, _, _, _, hactR, _, _, hcare, hdir, _, _⟩ := hinv
  set M := sidonMod B
  have hM : 1 ≤ M := sidonMod_pos B
  have hcm_lt : refCare &&& mask < 2 ^ M := Nat.and_le_left.trans_lt hc
  have hdm_lt : refDir &&& mask < 2 ^ M := Nat.and_le_left.trans_lt hd
  rw [FusionMaxNode.subRowsMask_eq]
  dsimp only
  rw [hactR, hcare, hdir, broadcastRow_eq, broadcastRow_eq, broadcastRow_eq,
    (packRadix_bitOp _ _ (fun i _ => expectedCareRow_lt hinv i) (fun _ _ => hm)).1,
    (packRadix_bitOp _ _ (fun i _ => Nat.and_le_right.trans_lt hm) (fun _ _ => hcm_lt)).2.2,
    (packRadix_bitOp _ _ (fun i _ => expectedDirRow_lt hinv i) (fun _ _ => hm)).1,
    (packRadix_bitOp _ _ (fun i _ => Nat.and_le_right.trans_lt hm) (fun _ _ => hdm_lt)).2.2,
    (packRadix_bitOp _ _
      (fun i _ => Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt hm) hcm_lt)
      (fun i _ => Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt hm) hdm_lt)).2.1,
    packedNonzeroMask_eq hM _ (fun i _ => Nat.or_lt_two_pow
      (Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt hm) hcm_lt)
      (Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt hm) hdm_lt))]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_and, Nat.testBit_xor, packMask_testBit, packMask_testBit, packMask_testBit]
  by_cases hkc : k < (M + 1) * B ∧ k % (M + 1) = 0
  · simp only [hkc.1, hkc.2, and_self, ↓reduceIte]
    have hi : k / (M + 1) < B :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr (by rw [Nat.mul_comm]; exact hkc.1)
    simp only [hi, ↓reduceDIte]
    have hor_zero : ∀ a b c d : ℕ, ((a ^^^ b) ||| (c ^^^ d) = 0) ↔ (a = b ∧ c = d) := by
      intro a b c d
      constructor
      · intro h0
        have heq : ∀ x y : ℕ, x ^^^ y = 0 → x = y := fun x y hxy => by
          refine Nat.eq_of_testBit_eq fun t => ?_
          have ht := congrArg (fun n => n.testBit t) hxy
          rw [Nat.testBit_xor, Nat.zero_testBit] at ht
          cases hx' : x.testBit t <;> cases hy' : y.testBit t <;> simp_all
        have h1 : a ^^^ b = 0 := Nat.eq_of_testBit_eq fun t => by
          have ht := congrArg (fun n => n.testBit t) h0
          rw [Nat.testBit_or, Nat.zero_testBit] at ht
          cases h1' : (a ^^^ b).testBit t <;> simp_all
        have h2 : c ^^^ d = 0 := Nat.eq_of_testBit_eq fun t => by
          have ht := congrArg (fun n => n.testBit t) h0
          rw [Nat.testBit_or, Nat.zero_testBit] at ht
          cases h2' : (c ^^^ d).testBit t <;> simp_all
        exact ⟨heq a b h1, heq c d h2⟩
      · rintro ⟨rfl, rfl⟩; simp
    cases nd.active ⟨k / (M + 1), hi⟩
    · simp
    · simp only [Bool.true_and, Bool.true_xor]
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq]
      exact hor_zero _ _ _ _
  · simp [hkc]

/-- Unified compressed-trie subtree characterization: for any active leaf `i₀` and any bit
threshold `d`, an active leaf `j` satisfies `j = i₀ ∨ highestDiff (keys i₀) (keys j) ≤ d` iff
its `(care, dir)` rows agree with `i₀` on all active branching bits `> d`. -/
theorem subtree_iff_mask_eq {B w : ℕ} {nd : FusionMaxNode B w} (hinv : nd.Inv)
    {i₀ : Fin B} (hi₀ : nd.active i₀ = true) {d gtM : ℕ}
    (hgtM : ∀ c, gtM.testBit c =
      decide (∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
        d < nd.sidon.bitPos u))
    {j : Fin B} (hj : nd.active j = true) :
    (j = i₀ ∨ highestDiff w (nd.keys i₀) (nd.keys j) ≤ d) ↔
      ((expectedCareRow nd j.val &&& gtM) = (expectedCareRow nd i₀.val &&& gtM) ∧
       (expectedDirRow nd j.val &&& gtM) = (expectedDirRow nd i₀.val &&& gtM)) := by
  have ⟨hbd, hdist, hsid, hbits, _, _, _, _, _, _, _⟩ := hinv
  constructor
  · intro hle
    rcases hle with rfl | hle
    · exact ⟨rfl, rfl⟩
    · by_cases hji : j = i₀
      · subst hji; exact ⟨rfl, rfl⟩
      · have hij_ne : nd.keys i₀ ≠ nd.keys j := hdist i₀ j hi₀ hj (Ne.symm hji)
        have hpath_iff : ∀ b, d < b →
            ((∃ k : Fin B, nd.active k = true ∧ k ≠ j ∧ highestDiff w (nd.keys j) (nd.keys k) = b) ↔
             (∃ k : Fin B, nd.active k = true ∧ k ≠ i₀ ∧
               highestDiff w (nd.keys i₀) (nd.keys k) = b)) := by
          intro b hb
          constructor
          · rintro ⟨k, hk, hkj, hjk_b⟩
            have hki : k ≠ i₀ := fun h => by
              subst h; rw [highestDiff_comm] at hjk_b; omega
            refine ⟨k, hk, hki, ?_⟩
            have hult := highestDiff_ultrametric_gt (hbd k hk) (hbd j hj) (hbd i₀ hi₀)
              (hdist k j hk hj hkj) hij_ne.symm (by rw [highestDiff_comm w (nd.keys j) (nd.keys i₀),
                highestDiff_comm w (nd.keys k) (nd.keys j)]; omega)
            rw [highestDiff_comm w (nd.keys i₀) (nd.keys k), hult, highestDiff_comm]
            exact hjk_b
          · rintro ⟨k, hk, hki, hik_b⟩
            have hkj : k ≠ j := fun h => by subst h; omega
            refine ⟨k, hk, hkj, ?_⟩
            have hult := highestDiff_ultrametric_gt (hbd k hk) (hbd i₀ hi₀) (hbd j hj)
              (hdist k i₀ hk hi₀ hki) hij_ne
              (by rw [highestDiff_comm w (nd.keys k) (nd.keys i₀)]; omega)
            rw [highestDiff_comm w (nd.keys j) (nd.keys k), hult, highestDiff_comm]
            exact hik_b
        constructor
        · refine Nat.eq_of_testBit_eq fun c => ?_
          rw [Nat.testBit_and, Nat.testBit_and, hgtM c]
          by_cases hex : ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
              d < nd.sidon.bitPos u
          · obtain ⟨u, hu, hoff, hgt_b⟩ := hex
            rw [decide_eq_true ⟨u, hu, hoff, hgt_b⟩, Bool.and_true, Bool.and_true,
              expectedCareRow_testBit hinv hj, expectedCareRow_testBit hinv hi₀]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [decide_eq_true_eq]
            constructor <;>
              (rintro ⟨u', hu', hoff', hk⟩
               have heq := sidon_offset_inj hsid
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) (hoff'.trans hoff.symm)
               subst heq)
            · exact ⟨u', hu', hoff', (hpath_iff _ hgt_b).mp hk⟩
            · exact ⟨u', hu', hoff', (hpath_iff _ hgt_b).mpr hk⟩
          · rw [decide_eq_false hex, Bool.and_false, Bool.and_false]
        · refine Nat.eq_of_testBit_eq fun c => ?_
          rw [Nat.testBit_and, Nat.testBit_and, hgtM c]
          by_cases hex : ∃ u : Fin B, nd.sidon.active u = true ∧ nd.sidon.offset u = c ∧
              d < nd.sidon.bitPos u
          · obtain ⟨u, hu, hoff, hgt_b⟩ := hex
            rw [decide_eq_true ⟨u, hu, hoff, hgt_b⟩, Bool.and_true, Bool.and_true,
              expectedDirRow_testBit hinv hj, expectedDirRow_testBit hinv hi₀]
            have hbit_eq : (nd.keys j).testBit (nd.sidon.bitPos u) =
                (nd.keys i₀).testBit (nd.sidon.bitPos u) :=
              (highestDiff_testBit_eq_of_gt (hbd i₀ hi₀) (hbd j hj) hij_ne (by omega)).symm
            refine Bool.eq_iff_iff.mpr ?_
            simp only [decide_eq_true_eq]
            constructor <;>
              (rintro ⟨u', hu', hoff', hbit, hk⟩
               have heq := sidon_offset_inj hsid
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
                 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) (hoff'.trans hoff.symm)
               subst heq)
            · exact ⟨u', hu', hoff', hbit_eq ▸ hbit, (hpath_iff _ hgt_b).mp hk⟩
            · exact ⟨u', hu', hoff', hbit_eq.symm ▸ hbit, (hpath_iff _ hgt_b).mpr hk⟩
          · rw [decide_eq_false hex, Bool.and_false, Bool.and_false]
  · rintro ⟨_, hdir_eq⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hji, hgt_d⟩ := hnot
    set b := highestDiff w (nd.keys i₀) (nd.keys j)
    obtain ⟨u, hu_act, hu_bp⟩ := (hbits b).mpr ⟨i₀, j, hi₀, hj, Ne.symm hji, rfl⟩
    have hbit_eq := congrArg (fun n => n.testBit (nd.sidon.offset u)) hdir_eq
    rw [Nat.testBit_and, Nat.testBit_and, hgtM,
      decide_eq_true ⟨u, hu_act, rfl, by omega⟩, Bool.and_true, Bool.and_true,
      expectedDirRow_testBit hinv hj, expectedDirRow_testBit hinv hi₀] at hbit_eq
    have hne_b := highestDiff_testBit_ne (hbd i₀ hi₀) (hbd j hj) (hdist i₀ j hi₀ hj (Ne.symm hji))
    have hdir_val : ∀ k : Fin B, nd.active k = true →
        (∃ m : Fin B, nd.active m = true ∧ m ≠ k ∧
          highestDiff w (nd.keys k) (nd.keys m) = nd.sidon.bitPos u) →
        decide (∃ u', nd.sidon.active u' = true ∧ nd.sidon.offset u' = nd.sidon.offset u ∧
          (nd.keys k).testBit (nd.sidon.bitPos u') = true ∧
          ∃ m, nd.active m = true ∧ m ≠ k ∧
            highestDiff w (nd.keys k) (nd.keys m) = nd.sidon.bitPos u') =
          (nd.keys k).testBit (nd.sidon.bitPos u) := fun k _ hm => by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨u', hu', hoff', hbk, _⟩ => by
          have heq := sidon_offset_inj hsid
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_act⟩) hoff'
          subst heq; exact hbk,
        fun hbk => ⟨u, hu_act, rfl, hbk, hm⟩⟩
    rw [hdir_val j hj ⟨i₀, hi₀, Ne.symm hji, by rw [highestDiff_comm]; exact hu_bp.symm⟩,
      hdir_val i₀ hi₀ ⟨j, hj, hji, hu_bp.symm⟩, hu_bp] at hbit_eq
    exact hne_b hbit_eq.symm

/-- Unified column-relocation specification for `SidonGatherState.addBit`: applying the returned
`moves` to any packed `B × M` matrix whose `1`-bits only occupy active offsets of `st` produces
a packed `B × M` matrix moving every active slot `u` from `st.offset u` to `st'.offset u`. -/
theorem applyColMoves_addBit {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {st : SidonGatherState B w} (hsid : SidonInv st)
    {uNew : Fin B} (huNew : st.active uNew = false) {bNew : ℕ} (hb_lt : bNew < 2 * w)
    (hb_fresh : ∀ i : Fin B, st.active i = true → st.bitPos i ≠ bNew)
    (r : ℕ → ℕ) (hr : ∀ i < B, r i < 2 ^ sidonMod B)
    (hsupp : ∀ i < B, ∀ c, (r i).testBit c = true →
      ∃ u : Fin B, st.active u = true ∧ st.offset u = c) :
    let res := st.addBit uNew bNew
    let st' := res.1
    let moves := res.2.2
    let M := sidonMod B
    ∃ r' : ℕ → ℕ, (∀ i < B, r' i < 2 ^ M) ∧
      applyColMoves B M (packRadix (2 ^ (M + 1)) B r) moves = packRadix (2 ^ (M + 1)) B r' ∧
      ∀ i < B, ∀ c < M,
        (r' i).testBit c =
          decide (∃ u : Fin B, st.active u = true ∧ st'.offset u = c ∧
            (r i).testBit (st.offset u) = true) := by
  have hspec := addBit_spec hB hw hsid huNew hb_lt hb_fresh
  dsimp only at hspec ⊢
  set res := st.addBit uNew bNew
  set st' := res.1
  set moves := res.2.2
  set M := sidonMod B
  obtain ⟨hsid', _, _, hact', _, _, hnodup_fst, hm_prop, hunmoved⟩ := hspec
  have hm_lt : ∀ m ∈ moves, m.2.1 < M ∧ m.2.2 < M := fun m hm =>
    ⟨(hm_prop m hm).2.2.2.2.1, (hm_prop m hm).2.2.2.2.2⟩
  have hm_nodup_dst : (moves.map (fun m => m.2.2)).Nodup := by
    have hinj : ∀ a ∈ moves, ∀ b ∈ moves, a.2.2 = b.2.2 → a.1 = b.1 := fun a ha b hb heq => by
      have haP := hm_prop a ha; have hbP := hm_prop b hb
      have ha' : st'.active a.1 = true := by rw [hact']; simp [haP.2.1, haP.1]
      have hb' : st'.active b.1 = true := by rw [hact']; simp [hbP.2.1, hbP.1]
      exact sidon_offset_inj hsid'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩)
        (haP.2.2.2.1.symm.trans (heq.trans hbP.2.2.2.1))
    have hnodup_map : ∀ L : List (Fin B × ℕ × ℕ), (L.map Prod.fst).Nodup →
        (∀ a ∈ L, ∀ b ∈ L, a.2.2 = b.2.2 → a.1 = b.1) → (L.map (fun m => m.2.2)).Nodup := by
      intro L hnd hiL
      induction L with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨fun hmem => ?_, ih hnd.2
          (fun a ha b hb => hiL a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
        obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hmem
        have heq1 := hiL hd List.mem_cons_self x (List.mem_cons_of_mem _ hx) hxeq.symm
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, heq1.symm⟩)
    exact hnodup_map moves hnodup_fst hinj
  have hm_disj : ∀ m ∈ moves, ∀ i < B, (r i).testBit m.2.2 = true →
      m.2.2 ∈ moves.map (fun m => m.2.1) := fun m hm i hi hbit => by
    obtain ⟨u, hu_act, hu_off⟩ := hsupp i hi m.2.2 hbit
    have hmP := hm_prop m hm
    have hm1_act' : st'.active m.1 = true := by rw [hact']; simp [hmP.2.1, hmP.1]
    have hu_ne : u ≠ uNew := fun h => by
      subst h; rw [huNew] at hu_act; exact Bool.noConfusion hu_act
    have hu_act' : st'.active u = true := by rw [hact']; simp [hu_ne, hu_act]
    by_cases hmem : u ∈ moves.map Prod.fst
    · obtain ⟨m', hm', hm'1⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨m', hm', (hm_prop m' hm').2.2.1.trans (hm'1.symm ▸ hu_off)⟩
    · have hoff_eq : st'.offset u = st'.offset m.1 := by
        rw [hunmoved u hu_act hmem, hu_off, ← hmP.2.2.2.1]
      have hu_eq := sidon_offset_inj hsid'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_act'⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1_act'⟩) hoff_eq
      subst hu_eq
      exact absurd (List.mem_map.mpr ⟨m, hm, rfl⟩) hmem
  obtain ⟨r', hr'_lt, hr'_eq, hr'_bit⟩ := applyColMoves_eq r hr moves hm_lt hm_nodup_dst hm_disj
  refine ⟨r', hr'_lt, hr'_eq, fun i hi c hc => ?_⟩
  rw [hr'_bit i hi c hc]
  cases hfind : moves.find? (fun m => decide (m.2.2 = c)) with
  | some m =>
    have hm_mem := List.mem_of_find?_eq_some hfind
    have hm_c : m.2.2 = c := of_decide_eq_true
      (List.find?_some (p := fun y : Fin B × ℕ × ℕ => decide (y.2.2 = c)) hfind)
    have hmP := hm_prop m hm_mem
    have hm1_act' : st'.active m.1 = true := by rw [hact']; simp [hmP.2.1, hmP.1]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq]
    constructor
    · intro hbit
      exact ⟨m.1, hmP.1, hmP.2.2.2.1.symm.trans hm_c, hmP.2.2.1 ▸ hbit⟩
    · rintro ⟨u, hu_act, hu_off', hbit⟩
      have hu_ne : u ≠ uNew := fun h => by
        subst h; rw [huNew] at hu_act; exact Bool.noConfusion hu_act
      have hu_act' : st'.active u = true := by rw [hact']; simp [hu_ne, hu_act]
      have heq := sidon_offset_inj hsid'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_act'⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1_act'⟩)
        (hu_off'.trans (hm_c.symm.trans hmP.2.2.2.1))
      subst heq; rw [hmP.2.2.1]; exact hbit
  | none =>
    have hno_dst : ∀ m ∈ moves, m.2.2 ≠ c := fun m hm heq => by
      have hne := List.find?_eq_none.mp hfind m hm
      simp [heq] at hne
    by_cases hsrc : c ∈ moves.map (fun m => m.2.1)
    · simp only [hsrc, ↓reduceIte]
      symm; refine decide_eq_false ?_
      rintro ⟨u, hu_act, hu_off', _⟩
      obtain ⟨m, hm, hm_src⟩ := List.mem_map.mp hsrc
      have hmP := hm_prop m hm
      by_cases hu_moved : u ∈ moves.map Prod.fst
      · obtain ⟨m', hm', hm'1⟩ := List.mem_map.mp hu_moved
        exact hno_dst m' hm' ((hm_prop m' hm').2.2.2.1.trans (hm'1.symm ▸ hu_off'))
      · have hoff_eq : st.offset u = st.offset m.1 := by
          rw [← hunmoved u hu_act hu_moved, hu_off', ← hm_src, hmP.2.2.1]
        have heq := sidon_offset_inj hsid
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_act⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmP.1⟩) hoff_eq
        subst heq
        exact hu_moved (List.mem_map.mpr ⟨m, hm, rfl⟩)
    · simp only [hsrc, ↓reduceIte]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq]
      constructor
      · intro hbit
        obtain ⟨u, hu_act, hu_off⟩ := hsupp i hi c hbit
        have hu_unm : u ∉ moves.map Prod.fst := fun hmem => by
          obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hmem
          exact hsrc (List.mem_map.mpr ⟨m, hm, (hm_prop m hm).2.2.1.trans (hm1.symm ▸ hu_off)⟩)
        exact ⟨u, hu_act, (hunmoved u hu_act hu_unm).trans hu_off, hu_off ▸ hbit⟩
      · rintro ⟨u, hu_act, hu_off', hbit⟩
        have hu_unm : u ∉ moves.map Prod.fst := fun hmem => by
          obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hmem
          exact hno_dst m hm ((hm_prop m hm).2.2.2.1.trans (hm1.symm ▸ hu_off'))
        have heq : st.offset u = c := (hunmoved u hu_act hu_unm).symm.trans hu_off'
        exact heq ▸ hbit

end Papers.arxiv_1803_09675
