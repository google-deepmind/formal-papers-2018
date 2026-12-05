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

public import Papers.arxiv_1803_09675.SidonBitGather
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(1)` Word-RAM Offset Selection and Pair-Collision Detection for Sidon Bit Gathering

This module implements the `O(1)` worst-case search primitives on `SidonGatherState B w`:
offset selection (`forbiddenOffsetMask`, `pickOffset`) via carry-free spaced circular convolution
and parallel `B × B` pair-collision detection (`findCollidingPair`) via `Packed.packedDifference`
and `MSB.widthMSB`.

## Main definitions

* `smearMask`, `forbiddenOffsetMask`, `pickOffset`: `O(1)` Word-RAM offset selection.
* `findCollidingPair`: `O(1)` Word-RAM detection of a colliding active pair `(i₀, j₀)`.

## Main results

* `pickOffset_spec`: `pickOffset` always returns a valid offset `< sidonMod B` avoiding all six
  forbidden residue families.
* `findCollidingPair_spec`: exact soundness and completeness of `O(1)` pair-collision detection.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 1: `O(1)` Word-RAM Offset Selection (`pickOffset`) -/

/-- Precomputed spaced smear mask for `[-G, G]` modulo `M` (for `G < M`). -/
@[expose] def smearMask (M K G : ℕ) : ℕ :=
  packMask M K (fun t => decide (t ≤ G ∨ M - G ≤ t))

/-- Insert `bNew` and up to two optional residues into a packed `M`-lane `0/1` mask. -/
@[expose] def addOptPts (M K mask bNew : ℕ) (res1 res2 : Option ℕ) : ℕ :=
  let m0 := mask ||| (1 <<< ((K + 1) * (bNew % M)))
  let m1 := match res1 with | none => m0 | some r => m0 ||| (1 <<< ((K + 1) * (r % M)))
  match res2 with | none => m1 | some r => m1 ||| (1 <<< ((K + 1) * (r % M)))

/-- Insert negated `bNew` and up to two optional negated residues into a packed `M`-lane mask. -/
@[expose] def addOptRevPts (M K mask bNew : ℕ) (res1 res2 : Option ℕ) : ℕ :=
  let m0 := mask ||| (1 <<< ((K + 1) * ((M - bNew % M) % M)))
  let m1 := match res1 with
    | none => m0 | some r => m0 ||| (1 <<< ((K + 1) * ((M - r % M) % M)))
  match res2 with
    | none => m1 | some r => m1 ||| (1 <<< ((K + 1) * ((M - r % M) % M)))

/-- Exact `O(1)` Word-RAM computation of the forbidden-offset mask modulo `M = sidonMod B` when
inserting `bNew` (with up to two reserved bit positions `res1, res2 : Option ℕ`) into `st`. -/
@[expose] def forbiddenOffsetMask {B w : ℕ} (st : SidonGatherState B w) (bNew : ℕ)
    (res1 res2 : Option ℕ) : ℕ :=
  let G := sidonGuard B
  let M := sidonMod B
  let K := sidonSlotBits B
  let sm := smearMask M K G
  let bAll := addOptPts M K (packedNonzeroMask M K st.bCount) bNew res1 res2
  let bRevAll := addOptRevPts M K (packedNonzeroMask M K st.bRevCount) bNew res1 res2
  let bNewPt := 1 <<< ((K + 1) * (bNew % M))
  let oldInt := spacedConv M K st.bmMask st.offMask
  let oldIntRev := spacedConv M K st.bmRevMask st.offRevMask
  let c1 := spacedConv M K (spacedConv M K st.offMask bRevAll) bNewPt
  let c2 := spacedConv M K bAll st.bmRevMask
  let c3 := spacedConv M K (spacedConv M K st.offMask oldIntRev) bNewPt
  let c4 := spacedConv M K oldInt st.bmRevMask
  let c5 := st.offMask
  let c6 := spacedConv M K st.bmRevMask bNewPt
  let centers := c1 ||| c2 ||| c3 ||| c4 ||| c5 ||| c6
  spacedConv M K centers sm

/-- Choose a collision-free offset `< sidonMod B` in `O(1)` Word-RAM ops via `MSB.widthMSB`. -/
@[expose] def pickOffset {B w : ℕ} (st : SidonGatherState B w) (bNew : ℕ)
    (res1 res2 : Option ℕ) : ℕ :=
  spacedFindZero w (sidonMod B) (sidonSlotBits B) (forbiddenOffsetMask st bNew res1 res2)

/-- Support of a `Bool`-valued predicate on `[0, M)`. -/
private def maskSupp (M : ℕ) (f : ℕ → Bool) : Finset ℕ :=
  (Finset.range M).filter fun t => f t = true

private theorem card_conv_filter_le_left {M : ℕ} (f g : ℕ → Bool) (t : ℕ) :
    ((Finset.range M).filter fun i => f i = true ∧ g ((t + M - i) % M) = true).card ≤
      (maskSupp M f).card :=
  Finset.card_le_card fun _ hi => by
    simp only [maskSupp, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩

private theorem card_conv_filter_le_right {M : ℕ} (hM : 0 < M) (f g : ℕ → Bool) (t : ℕ) :
    ((Finset.range M).filter fun i => f i = true ∧ g ((t + M - i) % M) = true).card ≤
      (maskSupp M g).card := by
  let S := (Finset.range M).filter fun i => f i = true ∧ g ((t + M - i) % M) = true
  let φ : ℕ → ℕ := fun i => (t + M - i) % M
  have hinj : Set.InjOn φ (S : Set ℕ) := fun a ha b hb heq => by
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ha hb
    have hmod : zmodDiff M t a = zmodDiff M t b := by
      have h1 : ∀ x < M, (t + M - x) % M = zmodDiff M t x := fun x hx => by
        rw [zmodDiff_eq]
        rw [Nat.mod_eq_of_lt hx]
        have hlt := Nat.mod_lt t hM
        have hEq : (t + M - x) % M = (t % M + M - x) % M := by
          have hadd : t = M * (t / M) + t % M := (Nat.div_add_mod t M).symm
          have hsub : t + M - x = M * (t / M) + (t % M + M - x) := by omega
          rw [hsub, Nat.mul_add_mod]
        exact hEq
      rw [← h1 a ha.1, ← h1 b hb.1]; exact heq
    have hd : zmodDiff M t a < M := zmodDiff_lt hM
    have ha' := (zmodDiff_eq_sub_iff hM hd).mp rfl
    have hb' := (zmodDiff_eq_sub_iff hM hd).mp hmod.symm
    have heq' : zmodDiff M (a + zmodDiff M t a) (b + zmodDiff M t a) = 0 := by
      rw [zmodDiff_eq_sub_iff hM hM, Nat.add_zero, hb', ha']
    rw [zmodDiff_add_cancel hM, zmodDiff_eq_sub_iff hM hM, Nat.add_zero,
      Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at heq'
    exact heq'.symm
  have hsub : S.image φ ⊆ maskSupp M g := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    simp only [S, Finset.mem_filter] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), hi.2.2⟩
  calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (maskSupp M g).card := Finset.card_le_card hsub

private theorem card_conv_supp_le {M : ℕ} (f g : ℕ → Bool) :
    (maskSupp M (fun t =>
      decide (∃ i < M, ∃ j < M, f i = true ∧ g j = true ∧ (i + j) % M = t))).card ≤
      (maskSupp M f).card * (maskSupp M g).card := by
  let S := maskSupp M (fun t =>
    decide (∃ i < M, ∃ j < M, f i = true ∧ g j = true ∧ (i + j) % M = t))
  have hsub : S ⊆ ((maskSupp M f) ×ˢ (maskSupp M g)).image (fun p => (p.1 + p.2) % M) := by
    intro t ht
    simp only [S, maskSupp, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at ht
    obtain ⟨_, i, hi, j, hj, hfi, hgj, rfl⟩ := ht
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hfi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hgj⟩⟩, rfl⟩
  calc S.card ≤ (((maskSupp M f) ×ˢ (maskSupp M g)).image (fun p => (p.1 + p.2) % M)).card :=
        Finset.card_le_card hsub
    _ ≤ ((maskSupp M f) ×ˢ (maskSupp M g)).card := Finset.card_image_le
    _ = (maskSupp M f).card * (maskSupp M g).card := Finset.card_product _ _

private theorem card_or_supp_le {M : ℕ} (f g : ℕ → Bool) :
    (maskSupp M (fun t => f t || g t)).card ≤ (maskSupp M f).card + (maskSupp M g).card := by
  have hsub : maskSupp M (fun t => f t || g t) ⊆ maskSupp M f ∪ maskSupp M g := fun t ht => by
    simp only [maskSupp, Finset.mem_filter, Finset.mem_union, Bool.or_eq_true] at ht ⊢
    rcases ht.2 with hf | hg
    · left; exact ⟨ht.1, hf⟩
    · right; exact ⟨ht.1, hg⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_single_supp {M idx : ℕ} (hidx : idx < M) :
    (maskSupp M (fun t => decide (t = idx))).card = 1 := by
  have heq : maskSupp M (fun t => decide (t = idx)) = {idx} := by
    ext t; simp only [maskSupp, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hidx, h⟩⟩
  rw [heq, Finset.card_singleton]

private theorem card_smear_supp {M G : ℕ} (hGM : 2 * G + 1 < M) :
    (maskSupp M (fun t => decide (t ≤ G ∨ M - G ≤ t))).card ≤ 2 * G + 1 := by
  let S1 := Finset.range (G + 1)
  let S2 := (Finset.range G).image (fun d => M - G + d)
  have hsub : maskSupp M (fun t => decide (t ≤ G ∨ M - G ≤ t)) ⊆ S1 ∪ S2 := fun t ht => by
    simp only [maskSupp, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq,
      Finset.mem_union, S1, S2, Finset.mem_image] at ht ⊢
    rcases ht.2 with h1 | h2
    · left; omega
    · right; exact ⟨t - (M - G), by omega, by omega⟩
  calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ (G + 1) + G := Nat.add_le_add (by simp [S1])
        (Finset.card_image_le.trans (by simp))
    _ = 2 * G + 1 := by omega

private theorem smear_iff_not_zmodFar {M G t c : ℕ} (hM : 0 < M) (hGM : 2 * G + 1 < M)
    (ht : t < M) (hc : c < M) :
    (∃ d < M, (d ≤ G ∨ M - G ≤ d) ∧ (c + d) % M = t) ↔ ¬ zmodFar M G t c := by
  constructor
  · rintro ⟨d, hd, hsm, hmod⟩ hfar
    have hdiff : zmodDiff M t c = d :=
      (zmodDiff_eq_sub_iff hM hd).mpr (by rw [hmod, Nat.mod_eq_of_lt ht])
    rcases hsm with h1 | h2
    · have := hfar.1; omega
    · have hrev : zmodDiff M c t = M - d := by
        have hlt : M - d < M := by omega
        rw [zmodDiff_eq_sub_iff hM hlt]
        have h1 : (t + (M - d)) % M = ((c + d) % M + (M - d)) % M := by rw [hmod]
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show c + d + (M - d) = c + M by omega, Nat.add_mod_right]
      have := hfar.2; omega
  · intro hnot
    rw [zmodFar_iff] at hnot
    by_cases h1 : zmodDiff M t c ≤ G
    · refine ⟨zmodDiff M t c, zmodDiff_lt hM, Or.inl h1, ?_⟩
      have := (zmodDiff_eq_sub_iff hM (zmodDiff_lt (M := M) (a := t) (b := c) hM)).mp rfl
      rwa [Nat.mod_eq_of_lt ht] at this
    · have h2 : zmodDiff M c t ≤ G := by omega
      by_cases h0 : zmodDiff M c t = 0
      · refine ⟨0, hM, Or.inl (Nat.zero_le G), ?_⟩
        have := (zmodDiff_eq_sub_iff hM hM).mp h0
        rw [Nat.add_zero, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt ht] at this
        rw [Nat.add_zero, ← this, Nat.mod_eq_of_lt ht]
      · refine ⟨M - zmodDiff M c t, by omega, Or.inr (by omega), ?_⟩
        have hct := (zmodDiff_eq_sub_iff hM (zmodDiff_lt (M := M) (a := c) (b := t) hM)).mp rfl
        have h1' : (c + (M - zmodDiff M c t)) % M =
            (c % M + (M - zmodDiff M c t)) % M := by simp [Nat.add_mod]
        rw [h1', ← hct, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show t + zmodDiff M c t + (M - zmodDiff M c t) = t + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private theorem zmodDiff_neg_neg {M a b : ℕ} (hM : 0 < M) :
    ((M - a % M) % M + (M - b % M) % M) % M = (M - (a + b) % M) % M := by
  have ha := Nat.mod_lt a hM
  have hb := Nat.mod_lt b hM
  have h1 : ((M - a % M) % M + (M - b % M) % M) % M = ((M - a % M) + (M - b % M)) % M := by
    simp [Nat.add_mod]
  rw [h1]
  have hab : (a + b) % M = (a % M + b % M) % M := Nat.add_mod a b M
  rw [hab]
  by_cases hlt : a % M + b % M < M
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : (M - a % M) + (M - b % M) = M + (M - (a % M + b % M)) := by omega
    rw [heq, Nat.add_mod_left]
  · have hmod : (a % M + b % M) % M = a % M + b % M - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    congr 1; omega

private theorem active_image_supp_card_le {B w M : ℕ} (st : SidonGatherState B w) (φ : Fin B → ℕ) :
    (maskSupp M (fun t => decide (∃ i : Fin B, st.active i = true ∧ φ i = t))).card ≤ B := by
  let A := Finset.univ.filter fun i : Fin B => st.active i = true
  have hsub : maskSupp M (fun t => decide (∃ i : Fin B, st.active i = true ∧ φ i = t)) ⊆
      A.image φ := fun t ht => by
    simp only [maskSupp, Finset.mem_filter, decide_eq_true_eq, Finset.mem_image, A,
      Finset.mem_univ, true_and] at ht ⊢
    exact ht.2
  calc _ ≤ (A.image φ).card := Finset.card_le_card hsub
    _ ≤ A.card := Finset.card_image_le
    _ ≤ B := (Finset.card_le_univ A).trans_eq (Fintype.card_fin B)

private theorem sidonCenter_eq_add_bm {M bi offi offj : ℕ} (hM : 0 < M) :
    sidonCenter M bi offi offj = (zmodDiff M bi offi + offj) % M := by
  rw [sidonCenter_eq]
  have hd := zmodDiff_lt (M := M) (a := bi) (b := offi) hM
  have h1 := (zmodDiff_eq_sub_iff hM hd).mp rfl
  rw [zmodDiff_eq_sub_iff hM (Nat.mod_lt _ hM)]
  calc (offi + (zmodDiff M bi offi + offj) % M) % M
      = (offi + (zmodDiff M bi offi + offj)) % M := by simp [Nat.add_mod]
    _ = ((offi + zmodDiff M bi offi) + offj) % M := by congr 1; omega
    _ = ((offi + zmodDiff M bi offi) % M + offj) % M := by simp [Nat.add_mod]
    _ = (bi % M + offj) % M := by rw [h1]
    _ = (bi + offj) % M := by simp [Nat.add_mod]

/-- Predicate capturing whether `b` belongs to the active set, `bNew`, or `res1`/`res2`. -/
@[expose] def isTrackedBit {B w : ℕ} (st : SidonGatherState B w) (bNew : ℕ)
    (res1 res2 : Option ℕ) (b : ℕ) : Prop :=
  (∃ i : Fin B, st.active i = true ∧ st.bitPos i = b) ∨
    b = bNew ∨ res1 = some b ∨ res2 = some b

/-- The newly inserted bit position `bNew` is always tracked. -/
theorem isTrackedBit_new {B w : ℕ} (st : SidonGatherState B w) (bNew : ℕ)
    (res1 res2 : Option ℕ) : isTrackedBit st bNew res1 res2 bNew :=
  Or.inr (Or.inl rfl)

/-- Exact specification of `pickOffset`: returns an offset `< sidonMod B` avoiding all six
forbidden residue families for `bNew` (and reserved bit positions `res1, res2`). -/
theorem pickOffset_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {st : SidonGatherState B w} (hinv : SidonInv st) (bNew : ℕ) (res1 res2 : Option ℕ) :
    let off := pickOffset st bNew res1 res2
    let G := sidonGuard B
    let M := sidonMod B
    off < M ∧
    (∀ j : Fin B, st.active j = true → ∀ b : ℕ, isTrackedBit st bNew res1 res2 b →
      G < zmodDiff M (sidonCenter M bNew off (st.offset j)) b) ∧
    (∀ i : Fin B, st.active i = true → ∀ b : ℕ, isTrackedBit st bNew res1 res2 b →
      G < zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) off) b) ∧
    (∀ j i₂ j₂ : Fin B,
      st.active j = true → st.active i₂ = true → st.active j₂ = true → i₂ ≠ j₂ →
      zmodFar M G (sidonCenter M bNew off (st.offset j))
        (sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂))) ∧
    (∀ i i₂ j₂ : Fin B,
      st.active i = true → st.active i₂ = true → st.active j₂ = true → i₂ ≠ j₂ →
      zmodFar M G (sidonCenter M (st.bitPos i) (st.offset i) off)
        (sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂))) ∧
    (∀ j : Fin B, st.active j = true → zmodFar M G off (st.offset j)) ∧
    (∀ i : Fin B, st.active i = true →
      zmodFar M G (zmodDiff M bNew off) (zmodDiff M (st.bitPos i) (st.offset i))) := by
  let G := sidonGuard B
  let M := sidonMod B
  let K := sidonSlotBits B
  have hM : 0 < M := sidonMod_pos B
  have hK : 1 ≤ K := by dsimp only [K]; rw [sidonSlotBits_eq]; omega
  have hGM : 2 * G + 1 < M := sidonGuard_lt_mod hB
  have hBK : B < 2 ^ K := by
    have h1 : B < 2 ^ B := Nat.lt_two_pow_self
    have hle : B < K := by dsimp only [K]; rw [sidonSlotBits_eq]; omega
    exact h1.trans (Nat.pow_lt_pow_right (by decide) hle)
  have hsmK : 2 * G + 1 < 2 ^ K := sidon_smear_lt_pow hB
  have hfit : (K + 1) * M ≤ w := by
    have h1 := sidon_conv_fits hB hw
    rw [sidonLaneWidth_eq] at h1
    nlinarith
  obtain ⟨hbd, _, _, _, _, _, _, _, _, hbC, hbRC, hoffM, hoffRM, hbmM, hbmRM, _, _, _, _⟩ := hinv
  let A := Finset.univ.filter fun i : Fin B => st.active i = true
  -- Express every intermediate mask in `forbiddenOffsetMask` as `packMask M K <fn>`.
  let fB0 : ℕ → Bool := fun t => decide (∃ i : Fin B, st.active i = true ∧ st.bitPos i % M = t)
  let fBR0 : ℕ → Bool := fun t =>
    decide (∃ i : Fin B, st.active i = true ∧ (M - st.bitPos i % M) % M = t)
  have hbMask0_eq : packedNonzeroMask M K st.bCount = packMask M K fB0 := by
    rw [hbC, packedNonzeroMask_eq hK _ (fun t _ => by
      calc (A.filter fun i => st.bitPos i % M = t).card ≤ A.card := Finset.card_filter_le _ _
        _ ≤ B := (Finset.card_le_univ A).trans_eq (Fintype.card_fin B)
        _ < 2 ^ K := hBK)]
    refine packMask_congr fun t _ => ?_
    simp only [fB0, Finset.card_ne_zero, Finset.filter_nonempty_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  have hbRevMask0_eq : packedNonzeroMask M K st.bRevCount = packMask M K fBR0 := by
    rw [hbRC, packedNonzeroMask_eq hK _ (fun t _ => by
      calc (A.filter fun i => (M - st.bitPos i % M) % M = t).card ≤ A.card :=
            Finset.card_filter_le _ _
        _ ≤ B := (Finset.card_le_univ A).trans_eq (Fintype.card_fin B)
        _ < 2 ^ K := hBK)]
    refine packMask_congr fun t _ => ?_
    simp only [fBR0, Finset.card_ne_zero, Finset.filter_nonempty_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  -- Define Boolean predicates for `bAll`, `bRevAll`, `off`, `offRev`, `bm`, `bmRev`.
  let optPt (res : Option ℕ) (t : ℕ) : Bool :=
    match res with | none => false | some r => decide (t = r % M)
  let optRevPt (res : Option ℕ) (t : ℕ) : Bool :=
    match res with | none => false | some r => decide (t = (M - r % M) % M)
  let fBAll : ℕ → Bool := fun t =>
    ((fB0 t || decide (t = bNew % M)) || optPt res1 t) || optPt res2 t
  let fBRAll : ℕ → Bool := fun t =>
    ((fBR0 t || decide (t = (M - bNew % M) % M)) || optRevPt res1 t) || optRevPt res2 t
  let fOff : ℕ → Bool := fun t => decide (∃ i : Fin B, st.active i = true ∧ st.offset i = t)
  let fOffR : ℕ → Bool := fun t =>
    decide (∃ i : Fin B, st.active i = true ∧ (M - st.offset i % M) % M = t)
  let fBM : ℕ → Bool := fun t =>
    decide (∃ i : Fin B, st.active i = true ∧ zmodDiff M (st.bitPos i) (st.offset i) = t)
  let fBMR : ℕ → Bool := fun t =>
    decide (∃ i : Fin B, st.active i = true ∧
      (M - zmodDiff M (st.bitPos i) (st.offset i)) % M = t)
  let fNew : ℕ → Bool := fun t => decide (t = bNew % M)
  have haddPt : ∀ (f : ℕ → Bool) (pt : ℕ),
      packMask M K f ||| (1 <<< ((K + 1) * (pt % M))) =
        packMask M K (fun t => f t || decide (t = pt % M)) := fun f pt => by
    rw [packMask_single (Nat.mod_lt pt hM), packMask_or]
  have haddRevPt : ∀ (f : ℕ → Bool) (pt : ℕ),
      packMask M K f ||| (1 <<< ((K + 1) * ((M - pt % M) % M))) =
        packMask M K (fun t => f t || decide (t = (M - pt % M) % M)) := fun f pt => by
    rw [packMask_single (Nat.mod_lt _ hM), packMask_or]
  have hBAll_eq : addOptPts M K (packedNonzeroMask M K st.bCount) bNew res1 res2 =
      packMask M K fBAll := by
    unfold addOptPts; dsimp only; rw [hbMask0_eq, haddPt]
    cases res1 <;> cases res2 <;> simp only [haddPt, fBAll, optPt, Bool.or_false]
  have hBRAll_eq : addOptRevPts M K (packedNonzeroMask M K st.bRevCount) bNew res1 res2 =
      packMask M K fBRAll := by
    unfold addOptRevPts; dsimp only; rw [hbRevMask0_eq, haddRevPt]
    cases res1 <;> cases res2 <;> simp only [haddRevPt, fBRAll, optRevPt, Bool.or_false]
  have hcard_off : (maskSupp M fOff).card ≤ B := active_image_supp_card_le st st.offset
  have hcard_offR : (maskSupp M fOffR).card ≤ B :=
    active_image_supp_card_le st (fun i => (M - st.offset i % M) % M)
  have hcard_bm : (maskSupp M fBM).card ≤ B :=
    active_image_supp_card_le st (fun i => zmodDiff M (st.bitPos i) (st.offset i))
  have hcard_bmR : (maskSupp M fBMR).card ≤ B :=
    active_image_supp_card_le st (fun i => (M - zmodDiff M (st.bitPos i) (st.offset i)) % M)
  have hcard_b0 : (maskSupp M fB0).card ≤ B :=
    active_image_supp_card_le st (fun i => st.bitPos i % M)
  have hcard_bR0 : (maskSupp M fBR0).card ≤ B :=
    active_image_supp_card_le st (fun i => (M - st.bitPos i % M) % M)
  have hcard_bAll : (maskSupp M fBAll).card ≤ B + 3 := by
    have h1 := card_or_supp_le (M := M) (fun t => (fB0 t || decide (t = bNew % M)) || optPt res1 t)
      (optPt res2)
    have h2 := card_or_supp_le (M := M) (fun t => fB0 t || decide (t = bNew % M)) (optPt res1)
    have h3 := card_or_supp_le (M := M) fB0 (fun t => decide (t = bNew % M))
    have hs0 : (maskSupp M (fun t => decide (t = bNew % M))).card = 1 :=
      card_single_supp (Nat.mod_lt bNew hM)
    have hs1 : (maskSupp M (optPt res1)).card ≤ 1 := by
      cases res1 with
      | none => simp [maskSupp, optPt]
      | some r => exact (card_single_supp (Nat.mod_lt r hM)).le
    have hs2 : (maskSupp M (optPt res2)).card ≤ 1 := by
      cases res2 with
      | none => simp [maskSupp, optPt]
      | some r => exact (card_single_supp (Nat.mod_lt r hM)).le
    dsimp only [fBAll]; omega
  have hcard_bRAll : (maskSupp M fBRAll).card ≤ B + 3 := by
    have h1 := card_or_supp_le (M := M)
      (fun t => (fBR0 t || decide (t = (M - bNew % M) % M)) || optRevPt res1 t) (optRevPt res2)
    have h2 := card_or_supp_le (M := M) (fun t => fBR0 t || decide (t = (M - bNew % M) % M))
      (optRevPt res1)
    have h3 := card_or_supp_le (M := M) fBR0 (fun t => decide (t = (M - bNew % M) % M))
    have hs0 : (maskSupp M (fun t => decide (t = (M - bNew % M) % M))).card = 1 :=
      card_single_supp (Nat.mod_lt _ hM)
    have hs1 : (maskSupp M (optRevPt res1)).card ≤ 1 := by
      cases res1 with
      | none => simp [maskSupp, optRevPt]
      | some r => exact (card_single_supp (Nat.mod_lt _ hM)).le
    have hs2 : (maskSupp M (optRevPt res2)).card ≤ 1 := by
      cases res2 with
      | none => simp [maskSupp, optRevPt]
      | some r => exact (card_single_supp (Nat.mod_lt _ hM)).le
    dsimp only [fBRAll]; omega
  -- Helper for convolution predicates.
  let convFn (f g : ℕ → Bool) : ℕ → Bool := fun t =>
    decide (∃ i < M, ∃ j < M, f i = true ∧ g j = true ∧ (i + j) % M = t)
  let fOld := convFn fBM fOff
  let fOldR := convFn fBMR fOffR
  let fC1 := convFn (convFn fOff fBRAll) fNew
  let fC2 := convFn fBAll fBMR
  let fC3 := convFn (convFn fOff fOldR) fNew
  let fC4 := convFn fOld fBMR
  let fC6 := convFn fBMR fNew
  let fCenters : ℕ → Bool := fun t => ((((fC1 t || fC2 t) || fC3 t) || fC4 t) || fOff t) || fC6 t
  let fSmear : ℕ → Bool := fun t => decide (t ≤ G ∨ M - G ≤ t)
  let fForbid := convFn fCenters fSmear
  have h1K : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  have hcard_fNew : (maskSupp M fNew).card = 1 := card_single_supp (Nat.mod_lt bNew hM)
  have hforb_eq : forbiddenOffsetMask st bNew res1 res2 = packMask M K fForbid := by
    unfold forbiddenOffsetMask smearMask
    dsimp only
    rw [hBAll_eq, hBRAll_eq, hoffM, hoffRM, hbmM, hbmRM,
      packMask_single (Nat.mod_lt bNew hM)]
    have hOld : spacedConv M K (packMask M K fBM) (packMask M K fOff) = packMask M K fOld :=
      spacedConv_eq hM hK fBM fOff fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_left fBM fOff t).trans hcard_bm) hBK
    have hOldR : spacedConv M K (packMask M K fBMR) (packMask M K fOffR) = packMask M K fOldR :=
      spacedConv_eq hM hK fBMR fOffR fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_left fBMR fOffR t).trans hcard_bmR) hBK
    have hC1a : spacedConv M K (packMask M K fOff) (packMask M K fBRAll) =
        packMask M K (convFn fOff fBRAll) :=
      spacedConv_eq hM hK fOff fBRAll fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_left fOff fBRAll t).trans hcard_off) hBK
    have hC1 : spacedConv M K (packMask M K (convFn fOff fBRAll)) (packMask M K fNew) =
        packMask M K fC1 :=
      spacedConv_eq hM hK _ fNew fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_right hM _ fNew t).trans hcard_fNew.le) h1K
    have hC2 : spacedConv M K (packMask M K fBAll) (packMask M K fBMR) = packMask M K fC2 :=
      spacedConv_eq hM hK fBAll fBMR fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_right hM fBAll fBMR t).trans hcard_bmR) hBK
    have hC3a : spacedConv M K (packMask M K fOff) (packMask M K fOldR) =
        packMask M K (convFn fOff fOldR) :=
      spacedConv_eq hM hK fOff fOldR fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_left fOff fOldR t).trans hcard_off) hBK
    have hC3 : spacedConv M K (packMask M K (convFn fOff fOldR)) (packMask M K fNew) =
        packMask M K fC3 :=
      spacedConv_eq hM hK _ fNew fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_right hM _ fNew t).trans hcard_fNew.le) h1K
    have hC4 : spacedConv M K (packMask M K fOld) (packMask M K fBMR) = packMask M K fC4 :=
      spacedConv_eq hM hK fOld fBMR fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_right hM fOld fBMR t).trans hcard_bmR) hBK
    have hC6 : spacedConv M K (packMask M K fBMR) (packMask M K fNew) = packMask M K fC6 :=
      spacedConv_eq hM hK fBMR fNew fun t _ =>
        lt_of_le_of_lt ((card_conv_filter_le_right hM fBMR fNew t).trans hcard_fNew.le) h1K
    rw [hOld, hOldR, hC1a, hC1, hC2, hC3a, hC3, hC4, hC6,
      packMask_or, packMask_or, packMask_or, packMask_or, packMask_or]
    exact spacedConv_eq hM hK fCenters fSmear fun t _ =>
      lt_of_le_of_lt ((card_conv_filter_le_right hM fCenters fSmear t).trans
        (card_smear_supp hGM)) hsmK
  -- Cardinality bound: `|maskSupp M fForbid| < M`, so a free offset exists!
  have hcard_forbid : (maskSupp M fForbid).card < M := by
    have hOld_c : (maskSupp M fOld).card ≤ B * B :=
      (card_conv_supp_le fBM fOff).trans (Nat.mul_le_mul hcard_bm hcard_off)
    have hOldR_c : (maskSupp M fOldR).card ≤ B * B :=
      (card_conv_supp_le fBMR fOffR).trans (Nat.mul_le_mul hcard_bmR hcard_offR)
    have hC1_c : (maskSupp M fC1).card ≤ B * (B + 3) := by
      calc _ ≤ (maskSupp M (convFn fOff fBRAll)).card * 1 := by
            rw [← hcard_fNew]; exact card_conv_supp_le _ fNew
        _ = (maskSupp M (convFn fOff fBRAll)).card := Nat.mul_one _
        _ ≤ B * (B + 3) :=
          (card_conv_supp_le fOff fBRAll).trans (Nat.mul_le_mul hcard_off hcard_bRAll)
    have hC2_c : (maskSupp M fC2).card ≤ (B + 3) * B :=
      (card_conv_supp_le fBAll fBMR).trans (Nat.mul_le_mul hcard_bAll hcard_bmR)
    have hC3_c : (maskSupp M fC3).card ≤ B * (B * B) := by
      calc _ ≤ (maskSupp M (convFn fOff fOldR)).card * 1 := by
            rw [← hcard_fNew]; exact card_conv_supp_le _ fNew
        _ = (maskSupp M (convFn fOff fOldR)).card := Nat.mul_one _
        _ ≤ B * (B * B) :=
          (card_conv_supp_le fOff fOldR).trans (Nat.mul_le_mul hcard_off hOldR_c)
    have hC4_c : (maskSupp M fC4).card ≤ B * B * B :=
      (card_conv_supp_le fOld fBMR).trans (Nat.mul_le_mul hOld_c hcard_bmR)
    have hC6_c : (maskSupp M fC6).card ≤ B := by
      calc _ ≤ (maskSupp M fBMR).card * 1 := by
            rw [← hcard_fNew]; exact card_conv_supp_le fBMR fNew
        _ ≤ B := by rw [Nat.mul_one]; exact hcard_bmR
    have hCenters_c : (maskSupp M fCenters).card ≤
        B * (B + 3) + (B + 3) * B + B * (B * B) + B * B * B + B + B := by
      have h1 := card_or_supp_le (M := M)
        (fun t => (((fC1 t || fC2 t) || fC3 t) || fC4 t) || fOff t) fC6
      have h2 := card_or_supp_le (M := M) (fun t => ((fC1 t || fC2 t) || fC3 t) || fC4 t) fOff
      have h3 := card_or_supp_le (M := M) (fun t => (fC1 t || fC2 t) || fC3 t) fC4
      have h4 := card_or_supp_le (M := M) (fun t => fC1 t || fC2 t) fC3
      have h5 := card_or_supp_le (M := M) fC1 fC2
      dsimp only [fCenters]; omega
    have hF_c : (maskSupp M fForbid).card ≤
        (B * (B + 3) + (B + 3) * B + B * (B * B) + B * B * B + B + B) * (2 * G + 1) :=
      (card_conv_supp_le fCenters fSmear).trans
        (Nat.mul_le_mul hCenters_c (card_smear_supp hGM))
    have hpoly : (B * (B + 3) + (B + 3) * B + B * (B * B) + B * B * B + B + B) *
        (2 * (3 * B + 4) + 1) < 96 * B ^ 4 + 1 := by
      have hexp : (B * (B + 3) + (B + 3) * B + B * (B * B) + B * B * B + B + B) *
          (2 * (3 * B + 4) + 1) = 12 * B ^ 4 + 30 * B ^ 3 + 66 * B ^ 2 + 72 * B := by ring
      have hB3 : 2 * B ^ 3 ≤ B ^ 4 := by
        calc 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ hB
          _ = B ^ 4 := by ring
      have hB2 : 4 * B ^ 2 ≤ B ^ 4 := by
        have : 2 * B ^ 2 ≤ B ^ 3 := by
          calc 2 * B ^ 2 ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hB
            _ = B ^ 3 := by ring
        omega
      have hB1 : 8 * B ≤ B ^ 4 := by
        have : 2 * B ≤ B ^ 2 := by
          calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB
            _ = B ^ 2 := by ring
        omega
      rw [hexp]; omega
    exact lt_of_le_of_lt hF_c hpoly
  have hex_free : ∃ t < M, fForbid t = false := by
    have hlt : (maskSupp M fForbid).card < (Finset.range M).card := by
      rw [Finset.card_range]; exact hcard_forbid
    obtain ⟨t, ht_r, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_range] at ht_r
    refine ⟨t, ht_r, ?_⟩
    cases hfv : fForbid t
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_r, hfv⟩) ht_not
  have hpick := spacedFindZero_spec hfit fForbid hex_free
  have hoff_eq : pickOffset st bNew res1 res2 = spacedFindZero w M K (packMask M K fForbid) := by
    unfold pickOffset; rw [hforb_eq]
  rw [hoff_eq]
  set off := spacedFindZero w M K (packMask M K fForbid)
  have hoff_lt : off < M := hpick.1
  have hoff_free : fForbid off = false := hpick.2
  -- Key consequence: `off` is `zmodFar M G` from every center in `fCenters`!
  have hfar_center : ∀ c < M, fCenters c = true → zmodFar M G off c := fun c hc hfc => by
    by_contra hnot
    obtain ⟨d, hd, hsm, hmod⟩ := (smear_iff_not_zmodFar hM hGM hoff_lt hc).mpr hnot
    have htrue : fForbid off = true :=
      decide_eq_true ⟨c, hc, d, hd, hfc, decide_eq_true hsm, hmod⟩
    rw [htrue] at hoff_free; exact Bool.noConfusion hoff_free
  -- Membership helpers into `fBAll`, `fBRAll`, `fOld`, `fOldR`.
  have hmem_bAll : ∀ b, isTrackedBit st bNew res1 res2 b → fBAll (b % M) = true := by
    intro b hb
    dsimp only [fBAll, optPt]
    rcases hb with ⟨i, hi, rfl⟩ | rfl | hr1 | hr2
    · have h0 : fB0 (st.bitPos i % M) = true := decide_eq_true ⟨i, hi, rfl⟩
      simp [h0]
    · simp
    · rw [hr1]; simp
    · rw [hr2]; simp
  have hmem_bRAll : ∀ b, isTrackedBit st bNew res1 res2 b →
      fBRAll ((M - b % M) % M) = true := by
    intro b hb
    dsimp only [fBRAll, optRevPt]
    rcases hb with ⟨i, hi, rfl⟩ | rfl | hr1 | hr2
    · have h0 : fBR0 ((M - st.bitPos i % M) % M) = true := decide_eq_true ⟨i, hi, rfl⟩
      simp [h0]
    · simp
    · rw [hr1]; simp
    · rw [hr2]; simp
  have hmem_old : ∀ i₂ j₂ : Fin B, st.active i₂ = true → st.active j₂ = true →
      fOld (sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂)) = true := by
    intro i₂ j₂ hi₂ hj₂
    rw [sidonCenter_eq_add_bm hM]
    refine decide_eq_true ⟨zmodDiff M (st.bitPos i₂) (st.offset i₂), zmodDiff_lt hM,
      st.offset j₂, (hbd j₂ hj₂).2, decide_eq_true ⟨i₂, hi₂, rfl⟩,
      decide_eq_true ⟨j₂, hj₂, rfl⟩, rfl⟩
  have hmem_oldR : ∀ i₂ j₂ : Fin B, st.active i₂ = true → st.active j₂ = true →
      fOldR ((M - sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂) % M) % M) = true := by
    intro i₂ j₂ hi₂ hj₂
    let bm := zmodDiff M (st.bitPos i₂) (st.offset i₂)
    have hbm_lt : bm < M := zmodDiff_lt hM
    have hoj_lt : st.offset j₂ < M := (hbd j₂ hj₂).2
    refine decide_eq_true ⟨(M - bm) % M, Nat.mod_lt _ hM,
      (M - st.offset j₂ % M) % M, Nat.mod_lt _ hM,
      decide_eq_true ⟨i₂, hi₂, rfl⟩, decide_eq_true ⟨j₂, hj₂, rfl⟩, ?_⟩
    rw [sidonCenter_eq_add_bm hM, Nat.mod_mod, ← Nat.mod_eq_of_lt hbm_lt]
    exact zmodDiff_neg_neg hM
  -- Now discharge all 7 conclusions directly from `hfar_center`!
  refine ⟨hoff_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `G < zmodDiff M (sidonCenter M bNew off (st.offset j)) b` via `fC1`.
    intro j hj b hb
    let c := zmodDiff M (bNew + st.offset j) b
    have hc_lt : c < M := zmodDiff_lt hM
    have hc_mem : fC1 c = true := by
      let u := (st.offset j + (M - b % M) % M) % M
      refine decide_eq_true ⟨u, Nat.mod_lt _ hM, bNew % M, Nat.mod_lt _ hM,
        decide_eq_true ⟨st.offset j, (hbd j hj).2, (M - b % M) % M, Nat.mod_lt _ hM,
          decide_eq_true ⟨j, hj, rfl⟩, hmem_bRAll b hb, rfl⟩,
        decide_eq_true rfl, ?_⟩
      dsimp only [u, c]
      calc ((st.offset j + (M - b % M) % M) % M + bNew % M) % M
          = ((st.offset j + (M - b % M) % M) + bNew) % M := by simp [Nat.add_mod]
        _ = ((bNew + st.offset j) + (M - b % M) % M) % M := by congr 1; omega
        _ = zmodDiff M (bNew + st.offset j) b := zmodDiff_neg_add hM
    have hfar := hfar_center c hc_lt (by simp [fCenters, hc_mem])
    have heq : zmodDiff M c off = zmodDiff M (sidonCenter M bNew off (st.offset j)) b := by
      dsimp only [c]; rw [sidonCenter_eq]
      rw [zmodDiff_shift_left hM, zmodDiff_shift_left hM, Nat.add_comm off b]
    rw [← heq]; exact hfar.2
  · -- (2) `G < zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) off) b` via `fC2`.
    intro i hi b hb
    let bm := zmodDiff M (st.bitPos i) (st.offset i)
    let c := zmodDiff M b bm
    have hc_lt : c < M := zmodDiff_lt hM
    have hc_mem : fC2 c = true :=
      decide_eq_true ⟨b % M, Nat.mod_lt _ hM, (M - bm) % M, Nat.mod_lt _ hM,
        hmem_bAll b hb, decide_eq_true ⟨i, hi, rfl⟩, by
          have hbm_lt : bm < M := zmodDiff_lt hM
          have h1 : (b % M + (M - bm) % M) % M = (b + (M - bm % M) % M) % M := by
            rw [Nat.mod_eq_of_lt hbm_lt]; simp [Nat.add_mod]
          rw [h1, zmodDiff_neg_add hM]⟩
    have hfar := hfar_center c hc_lt (by simp [fCenters, hc_mem])
    have heq : zmodDiff M off c =
        zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) off) b := by
      rw [sidonCenter_eq_add_bm hM, zmodDiff_mod_left, Nat.add_comm bm off,
        zmodDiff_add_sub_comm hM]
    rw [← heq]; exact hfar.1
  · -- (3) `zmodFar M G (sidonCenter M bNew off (st.offset j)) (sidonCenter M ...)` via `fC3`.
    intro j i₂ j₂ hj hi₂ hj₂ _
    let cold := sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂)
    let c := zmodDiff M (bNew + st.offset j) cold
    have hc_lt : c < M := zmodDiff_lt hM
    have hc_mem : fC3 c = true := by
      let u := (st.offset j + (M - cold % M) % M) % M
      refine decide_eq_true ⟨u, Nat.mod_lt _ hM, bNew % M, Nat.mod_lt _ hM,
        decide_eq_true ⟨st.offset j, (hbd j hj).2, (M - cold % M) % M, Nat.mod_lt _ hM,
          decide_eq_true ⟨j, hj, rfl⟩, hmem_oldR i₂ j₂ hi₂ hj₂, rfl⟩,
        decide_eq_true rfl, ?_⟩
      dsimp only [u, c]
      calc ((st.offset j + (M - cold % M) % M) % M + bNew % M) % M
          = ((st.offset j + (M - cold % M) % M) + bNew) % M := by simp [Nat.add_mod]
        _ = ((bNew + st.offset j) + (M - cold % M) % M) % M := by congr 1; omega
        _ = zmodDiff M (bNew + st.offset j) cold := zmodDiff_neg_add hM
    have hfar := hfar_center c hc_lt (by simp [fCenters, hc_mem])
    constructor
    · have heq : zmodDiff M c off = zmodDiff M (sidonCenter M bNew off (st.offset j)) cold := by
        dsimp only [c]; rw [sidonCenter_eq]
        rw [zmodDiff_shift_left hM, zmodDiff_shift_left hM, Nat.add_comm off cold]
      rw [← heq]; exact hfar.2
    · have heq : zmodDiff M off c = zmodDiff M cold (sidonCenter M bNew off (st.offset j)) := by
        dsimp only [c]; rw [sidonCenter_eq]
        rw [← zmodDiff_add_sub_comm hM, Nat.add_comm off cold, zmodDiff_add_sub_comm hM]
      rw [← heq]; exact hfar.1
  · -- (4) `zmodFar M G (sidonCenter M (st.bitPos i) (st.offset i) off) cold` via `fC4`.
    intro i i₂ j₂ hi hi₂ hj₂ _
    let bm := zmodDiff M (st.bitPos i) (st.offset i)
    let cold := sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂)
    let c := zmodDiff M cold bm
    have hc_lt : c < M := zmodDiff_lt hM
    have hc_mem : fC4 c = true :=
      decide_eq_true ⟨cold, zmodDiff_lt hM, (M - bm) % M, Nat.mod_lt _ hM,
        hmem_old i₂ j₂ hi₂ hj₂, decide_eq_true ⟨i, hi, rfl⟩, by
          have hbm_lt : bm < M := zmodDiff_lt hM
          have h1 : (cold + (M - bm) % M) % M = (cold + (M - bm % M) % M) % M := by
            rw [Nat.mod_eq_of_lt hbm_lt]
          rw [h1, zmodDiff_neg_add hM]⟩
    have hfar := hfar_center c hc_lt (by simp [fCenters, hc_mem])
    constructor
    · have heq : zmodDiff M off c =
          zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) off) cold := by
        rw [sidonCenter_eq_add_bm hM, zmodDiff_mod_left, Nat.add_comm bm off,
          zmodDiff_add_sub_comm hM]
      rw [← heq]; exact hfar.1
    · have heq : zmodDiff M c off =
          zmodDiff M cold (sidonCenter M (st.bitPos i) (st.offset i) off) := by
        rw [sidonCenter_eq_add_bm hM, zmodDiff_mod_right, Nat.add_comm bm off]
        dsimp only [c]
        rw [zmodDiff_shift_left hM, Nat.add_comm off bm]
      rw [← heq]; exact hfar.2
  · -- (5) `zmodFar M G off (st.offset j)` via `fC5 = fOff`.
    intro j hj
    have hoff_t : fOff (st.offset j) = true := decide_eq_true ⟨j, hj, rfl⟩
    exact hfar_center (st.offset j) (hbd j hj).2 (by simp [fCenters, hoff_t])
  · -- (6) `zmodFar M G (zmodDiff M bNew off) (zmodDiff M (st.bitPos i) (st.offset i))` via `fC6`.
    intro i hi
    let bm := zmodDiff M (st.bitPos i) (st.offset i)
    let c := zmodDiff M bNew bm
    have hc_lt : c < M := zmodDiff_lt hM
    have hc_mem : fC6 c = true :=
      decide_eq_true ⟨(M - bm) % M, Nat.mod_lt _ hM, bNew % M, Nat.mod_lt _ hM,
        decide_eq_true ⟨i, hi, rfl⟩, decide_eq_true rfl, by
          have hbm_lt : bm < M := zmodDiff_lt hM
          calc ((M - bm) % M + bNew % M) % M
              = ((M - bm) % M + bNew) % M := by simp [Nat.add_mod]
            _ = (bNew + (M - bm % M) % M) % M := by rw [Nat.mod_eq_of_lt hbm_lt, Nat.add_comm]
            _ = zmodDiff M bNew bm := zmodDiff_neg_add hM⟩
    have hfar := hfar_center c hc_lt (by simp [fCenters, hc_mem])
    constructor
    · have heq : zmodDiff M c off = zmodDiff M (zmodDiff M bNew off) bm := by
        dsimp only [c]; rw [zmodDiff_shift_left hM, zmodDiff_shift_left hM, Nat.add_comm off bm]
      rw [← heq]; exact hfar.2
    · have heq : zmodDiff M off c = zmodDiff M bm (zmodDiff M bNew off) := by
        dsimp only [c]
        rw [← zmodDiff_add_sub_comm hM, Nat.add_comm off bm, zmodDiff_add_sub_comm hM]
      rw [← heq]; exact hfar.1

/-! ## Section 2: `O(1)` Word-RAM Pair-Collision Detection (`findCollidingPair`) -/

/-- `O(1)` Word-RAM detection of an active off-diagonal pair `(i₀, j₀)` whose center
`sidonCenter M (b i₀) (off i₀) (off j₀)` lies in `[bNew, bNew + G]` modulo `M`. -/
@[expose] def findCollidingPair {B w : ℕ} (st : SidonGatherState B w) (bNew : ℕ) :
    Option (Fin B × Fin B) :=
  let G := sidonGuard B
  let M := sidonMod B
  let cw := sidonCenterBits B
  let L := sidonCenterWidth B
  let rowRep := queryMultiplier cw B
  let colRep := queryMultiplier (B * L - 1) B
  let ones := queryMultiplier cw (B * B)
  let allGuards := 2 ^ cw * ones
  let diagGuards := 2 ^ cw * queryMultiplier ((B + 1) * L - 1) B
  let nonDiagGuards := allGuards - diagGuards
  let sumMat := st.bmStrided * rowRep + st.offRow * colRep
  let guarded := sumMat ||| allGuards
  let validGuards := (((st.actStrided * rowRep) &&& (st.actRow * colRep)) <<< cw) &&& nonDiagGuards
  let rangeHit (lo hi : ℕ) : ℕ :=
    let geLo := guarded - lo * ones
    let gtHi := guarded - (hi + 1) * ones
    geLo &&& (allGuards ^^^ (gtHi &&& allGuards))
  let r := bNew % M
  let hit1 := rangeHit r (r + G)
  let hit2 := rangeHit (r + M) (r + M + G)
  let hit3 := if M ≤ r + G then rangeHit 0 (r + G - M) else 0
  let hits := (hit1 ||| hit2 ||| hit3) &&& validGuards
  if hits = 0 then none
  else
    let idx := MSB.widthMSB w hits / L
    if h : idx / B < B ∧ idx % B < B then
      some (⟨idx / B, h.1⟩, ⟨idx % B, h.2⟩)
    else none

private theorem zmodDiff_le_iff_three_ranges {M G s r : ℕ} (hM : 0 < M) (hGM : G < M)
    (hs : s < 2 * M) (hr : r < M) :
    zmodDiff M s r ≤ G ↔
      (r ≤ s ∧ s ≤ r + G) ∨ (r + M ≤ s ∧ s ≤ r + M + G) ∨
        (M ≤ r + G ∧ s ≤ r + G - M) := by
  rw [zmodDiff_eq]
  rw [Nat.mod_eq_of_lt hr]
  by_cases hlt : s < M
  · rw [Nat.mod_eq_of_lt hlt]
    by_cases hrs : r ≤ s
    · have hmd : (s + M - r) % M = s - r := by
        rw [show s + M - r = M + (s - r) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmd]; omega
    · have hmd : (s + M - r) % M = s + M - r := Nat.mod_eq_of_lt (by omega)
      rw [hmd]; omega
  · have hmod : s % M = s - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hrs : r ≤ s - M
    · have hmd : (s - M + M - r) % M = s - M - r := by
        rw [show s - M + M - r = M + (s - M - r) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmd]; omega
    · have hmd : (s - M + M - r) % M = s - r := by
        rw [show s - M + M - r = s - r by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmd]; omega

private theorem broadcast_mat_eq {B L : ℕ} (hB : 0 < B) (hL : 0 < L)
    (A : Finset (Fin B)) (f g : Fin B → ℕ) :
    (∑ i ∈ A, f i * 2 ^ (i.val * B * L)) * queryMultiplier (L - 1) B +
      (∑ j ∈ A, g j * 2 ^ (j.val * L)) * queryMultiplier (B * L - 1) B =
      packRadix (2 ^ L) (B * B) (fun idx =>
        (if h : idx / B < B then if ⟨idx / B, h⟩ ∈ A then f ⟨idx / B, h⟩ else 0 else 0) +
        (if h : idx % B < B then if ⟨idx % B, h⟩ ∈ A then g ⟨idx % B, h⟩ else 0 else 0)) := by
  have hL1 : L - 1 + 1 = L := by omega
  have hBL1 : B * L - 1 + 1 = B * L := by
    have : 1 ≤ B * L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hB.ne' hL.ne')
    omega
  rw [← packRadix_add_eq]
  congr 1
  · unfold queryMultiplier packRadix
    rw [hL1, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    trans (∑ i : Fin B, ∑ j : Fin B,
      (if i ∈ A then f i else 0) * (2 ^ L) ^ (i.val * B + j.val))
    · symm
      have hrew : ∀ i : Fin B,
          (∑ j : Fin B, (if i ∈ A then f i else 0) * (2 ^ L) ^ (i.val * B + j.val)) =
          if i ∈ A then ∑ j : Fin B, f i * (2 ^ L) ^ (i.val * B + j.val) else 0 := fun i => by
        by_cases hi : i ∈ A <;> simp [hi]
      simp_rw [hrew, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin B => i ∈ A) = A := by ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j => f i * (2 ^ L) ^ (i.val * B + j)) B]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mul, pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm L (i.val * B), Nat.mul_comm L j]
      ring
    · symm
      rw [← Fin.sum_univ_eq_sum_range _ (B * B)]
      let e : Fin B × Fin B ≃ Fin (B * B) := finProdFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hval : (e (i, j)).val = i.val * B + j.val := by
        simp [e, finProdFinEquiv]; ring
      have hdiv : (i.val * B + j.val) / B = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      simp only [hval, hdiv, i.isLt, ↓reduceDIte]
  · unfold queryMultiplier packRadix
    rw [hBL1, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    trans (∑ i : Fin B, ∑ j : Fin B,
      (if j ∈ A then g j else 0) * (2 ^ L) ^ (i.val * B + j.val))
    · rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range _ B]
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      have hrew : ∀ j : Fin B,
          (if j ∈ A then g j else 0) * (2 ^ L) ^ (i.val * B + j.val) =
          if j ∈ A then g j * (2 ^ L) ^ (i.val * B + j.val) else 0 := fun j => by
        by_cases hj : j ∈ A <;> simp [hj]
      simp_rw [hrew, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : Fin B => j ∈ A) = A := by ext j; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; ring
    · symm
      rw [← Fin.sum_univ_eq_sum_range _ (B * B)]
      let e : Fin B × Fin B ≃ Fin (B * B) := finProdFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hval : (e (i, j)).val = i.val * B + j.val := by
        simp [e, finProdFinEquiv]; ring
      have hmod : (i.val * B + j.val) % B = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      simp only [hval, hmod, j.isLt, ↓reduceDIte]

private theorem broadcast_single_eq {B L : ℕ} (hB : 0 < B) (hL : 0 < L)
    (A : Finset (Fin B)) :
    (∑ i ∈ A, 2 ^ (i.val * B * L)) * queryMultiplier (L - 1) B =
      packRadix (2 ^ L) (B * B) (fun idx =>
        if h : idx / B < B then if ⟨idx / B, h⟩ ∈ A then 1 else 0 else 0) ∧
    (∑ j ∈ A, 2 ^ (j.val * L)) * queryMultiplier (B * L - 1) B =
      packRadix (2 ^ L) (B * B) (fun idx =>
        if h : idx % B < B then if ⟨idx % B, h⟩ ∈ A then 1 else 0 else 0) := by
  have h1 := broadcast_mat_eq hB hL A (fun _ => 1) (fun _ => 0)
  have h2 := broadcast_mat_eq hB hL A (fun _ => 0) (fun _ => 1)
  simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    ite_self, dite_eq_ite] at h1 h2
  exact ⟨h1, h2⟩

/-- Exact soundness and completeness of `findCollidingPair`. -/
theorem findCollidingPair_spec {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w)
    {st : SidonGatherState B w} (hinv : SidonInv st) (bNew : ℕ) :
    match findCollidingPair st bNew with
    | none =>
      ∀ i j : Fin B, st.active i = true → st.active j = true → i ≠ j →
        sidonGuard B <
          zmodDiff (sidonMod B) (sidonCenter (sidonMod B) (st.bitPos i) (st.offset i) (st.offset j))
            bNew
    | some (i₀, j₀) =>
      st.active i₀ = true ∧ st.active j₀ = true ∧ i₀ ≠ j₀ ∧
        zmodDiff (sidonMod B)
          (sidonCenter (sidonMod B) (st.bitPos i₀) (st.offset i₀) (st.offset j₀)) bNew ≤
          sidonGuard B := by
  let G := sidonGuard B
  let M := sidonMod B
  let cw := sidonCenterBits B
  let L := sidonCenterWidth B
  have hM : 0 < M := sidonMod_pos B
  have hBpos : 0 < B := by omega
  have hLpos : 0 < L := by dsimp only [L]; rw [sidonCenterWidth_eq]; omega
  have hGM : G < M := by have := sidonGuard_lt_mod hB; omega
  have h3M : 3 * M < 2 ^ cw := sidon_center_lt_pow B
  have hfit : B * B * L < w := sidon_pairs_fit hB hw
  obtain ⟨hbd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbmS, hoffR, hactS, hactR⟩ := hinv
  let A := Finset.univ.filter fun i : Fin B => st.active i = true
  let sFn : ℕ → ℕ := fun idx =>
    (if h : idx / B < B then if ⟨idx / B, h⟩ ∈ A then
      zmodDiff M (st.bitPos ⟨idx / B, h⟩) (st.offset ⟨idx / B, h⟩) else 0 else 0) +
    (if h : idx % B < B then if ⟨idx % B, h⟩ ∈ A then
      st.offset ⟨idx % B, h⟩ else 0 else 0)
  have hs_lt_2M : ∀ idx < B * B, sFn idx < 2 * M := fun idx _ => by
    dsimp only [sFn]
    have h1 : (if h : idx / B < B then if ⟨idx / B, h⟩ ∈ A then
        zmodDiff M (st.bitPos ⟨idx / B, h⟩) (st.offset ⟨idx / B, h⟩) else 0 else 0) < M := by
      split_ifs <;> [exact zmodDiff_lt hM; exact hM; exact hM]
    have h2 : (if h : idx % B < B then if ⟨idx % B, h⟩ ∈ A then
        st.offset ⟨idx % B, h⟩ else 0 else 0) < M := by
      split_ifs with hlt hmem
      · exact (hbd ⟨idx % B, hlt⟩ (Finset.mem_filter.mp hmem).2).2
      · exact hM
      · exact hM
    omega
  have hs_lt_cw : ∀ idx < B * B, sFn idx < 2 ^ cw := fun idx hidx =>
    (hs_lt_2M idx hidx).trans (by omega)
  have hsumMat : st.bmStrided * queryMultiplier cw B +
      st.offRow * queryMultiplier (B * L - 1) B = packRadix (2 ^ (cw + 1)) (B * B) sFn := by
    rw [hbmS, hoffR]
    simpa only [L, sidonCenterWidth_eq, Nat.add_sub_cancel] using
      broadcast_mat_eq hBpos hLpos A
        (fun i => zmodDiff M (st.bitPos i) (st.offset i)) st.offset
  -- Characterize `allGuards`, `diagGuards`, `nonDiagGuards`, `validGuards`, and `rangeHit`.
  let ones := queryMultiplier cw (B * B)
  let allGuards := 2 ^ cw * ones
  let diagGuards := 2 ^ cw * queryMultiplier ((B + 1) * L - 1) B
  let nonDiagGuards := allGuards - diagGuards
  have hallG_eq : allGuards = packRadix (2 ^ (cw + 1)) (B * B) (fun _ => 2 ^ cw) := by
    simp only [allGuards, ones, queryMultiplier, packRadix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hallG_lt : allGuards < 2 ^ ((cw + 1) * (B * B)) := by
    rw [hallG_eq, pow_mul]
    exact packRadix_lt _ fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)
  have hallG_bit : ∀ k, allGuards.testBit k =
      decide (k < (cw + 1) * (B * B) ∧ k % (cw + 1) = cw) := fun k => by
    by_cases hk : k < (cw + 1) * (B * B)
    · have hq : k / (cw + 1) < B * B :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos cw)).mpr (by rw [Nat.mul_comm]; exact hk)
      have hr : k % (cw + 1) < cw + 1 := Nat.mod_lt k (Nat.succ_pos cw)
      have hdm : k % (cw + 1) + (cw + 1) * (k / (cw + 1)) = k := by
        have := Nat.div_add_mod k (cw + 1); omega
      conv_lhs => rw [hallG_eq, ← hdm]
      rw [packRadix_testBit _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)) hq hr,
        Nat.testBit_two_pow]
      by_cases hrem : k % (cw + 1) = cw
      · simp [hk, hrem]
      · simp [hk, hrem, Ne.symm hrem]
    · have h0 : allGuards.testBit k = false :=
        Nat.testBit_lt_two_pow (hallG_lt.trans_le
          (Nat.pow_le_pow_right (by decide) (show (cw + 1) * (B * B) ≤ k by omega)))
      simp [hk, h0]
  have hdiagG_eq : diagGuards = ∑ i ∈ Finset.range B, 2 ^ (cw + (cw + 1) * (i * B + i)) := by
    simp only [diagGuards, queryMultiplier, packRadix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (B + 1) * L - 1 + 1 = (B + 1) * (cw + 1) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hLpos.ne'))
    rw [h1, one_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have hnonDiag_eq : nonDiagGuards =
      packRadix (2 ^ (cw + 1)) (B * B) (fun idx => if idx / B ≠ idx % B then 2 ^ cw else 0) := by
    have hsum : packRadix (2 ^ (cw + 1)) (B * B)
          (fun idx => if idx / B ≠ idx % B then 2 ^ cw else 0) +
        diagGuards = allGuards := by
      have hdiag_pack : diagGuards =
          packRadix (2 ^ (cw + 1)) (B * B)
            (fun idx => if idx / B = idx % B then 2 ^ cw else 0) := by
        rw [hdiagG_eq]
        unfold packRadix
        symm
        have hrew : ∀ idx, (if idx / B = idx % B then 2 ^ cw else 0) * (2 ^ (cw + 1)) ^ idx =
            if idx / B = idx % B then 2 ^ cw * (2 ^ (cw + 1)) ^ idx else 0 := fun idx => by
          by_cases h : idx / B = idx % B <;> simp [h]
        simp_rw [hrew, ← Finset.sum_filter]
        refine (Finset.sum_bij (fun i _ => i * B + i) ?_ ?_ ?_ ?_).symm
        · intro i hi
          rw [Finset.mem_range] at hi
          simp only [Finset.mem_filter, Finset.mem_range]
          have hdiv : (i * B + i) / B = i := by
            rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hi, Nat.add_zero]
          have hmod : (i * B + i) % B = i := by
            rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi]
          have hlt : i * B + i < B * B := by
            calc i * B + i < i * B + B := Nat.add_lt_add_left hi _
              _ = (i + 1) * B := by ring
              _ ≤ B * B := Nat.mul_le_mul_right B hi
          exact ⟨hlt, by rw [hdiv, hmod]⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_range] at hi₁ hi₂
          have h1 : (i₁ * B + i₁) % B = i₁ := by
            rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi₁]
          have h2 : (i₂ * B + i₂) % B = i₂ := by
            rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi₂]
          rw [← h1, heq, h2]
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_range] at hidx
          refine ⟨idx / B, Finset.mem_range.mpr
            ((Nat.div_lt_iff_lt_mul hBpos).mpr (by rw [Nat.mul_comm]; exact hidx.1)), ?_⟩
          have hdm := Nat.div_add_mod idx B
          rw [Nat.mul_comm, ← hidx.2] at hdm
          exact hdm
        · intro i _
          rw [pow_add, pow_mul]
      rw [hdiag_pack, packRadix_add_eq, hallG_eq]
      unfold packRadix
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases h : idx / B = idx % B <;> simp [h]
    dsimp only [nonDiagGuards]; omega
  -- Characterize `validGuards` bits.
  let validGuards := (((st.actStrided * queryMultiplier cw B) &&&
    (st.actRow * queryMultiplier (B * L - 1) B)) <<< cw) &&& nonDiagGuards
  have hvalid_bit : ∀ k, validGuards.testBit k =
      decide (k < (cw + 1) * (B * B) ∧ k % (cw + 1) = cw ∧
        let idx := k / (cw + 1)
        (∃ h1 : idx / B < B, st.active ⟨idx / B, h1⟩ = true) ∧
        (∃ h2 : idx % B < B, st.active ⟨idx % B, h2⟩ = true) ∧
        idx / B ≠ idx % B) := by
    have ⟨ha1, ha2⟩ := broadcast_single_eq hBpos hLpos A
    have hact1 : st.actStrided * queryMultiplier cw B =
        packMask (B * B) cw (fun idx =>
          if h : idx / B < B then st.active ⟨idx / B, h⟩ else false) := by
      rw [hactS]
      have heq := ha1
      dsimp only [cw, L] at heq ⊢; rw [sidonCenterWidth_eq] at heq ⊢
      rw [Nat.add_sub_cancel] at heq
      rw [heq]; rw [packMask_eq_packRadix]; unfold packRadix
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp only [A]
      by_cases h : idx / B < B
      · simp only [h, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      · simp [h]
    have hact2 : st.actRow * queryMultiplier (B * L - 1) B =
        packMask (B * B) cw (fun idx =>
          if h : idx % B < B then st.active ⟨idx % B, h⟩ else false) := by
      rw [hactR]
      have heq := ha2
      dsimp only [cw, L] at heq ⊢; rw [sidonCenterWidth_eq] at heq ⊢
      rw [heq]; rw [packMask_eq_packRadix]; unfold packRadix
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp only [A]
      by_cases h : idx % B < B
      · simp only [h, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      · simp [h]
    intro k
    dsimp only [validGuards]
    rw [Nat.testBit_and, hact1, hact2, packMask_and, hnonDiag_eq]
    have hnd_lt : packRadix (2 ^ (cw + 1)) (B * B)
        (fun idx => if idx / B ≠ idx % B then 2 ^ cw else 0) < 2 ^ ((cw + 1) * (B * B)) := by
      rw [pow_mul]
      exact packRadix_lt _ fun _ _ => by
        split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) (by omega); exact Nat.two_pow_pos _]
    by_cases hk : k < (cw + 1) * (B * B)
    · have hq : k / (cw + 1) < B * B :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos cw)).mpr (by rw [Nat.mul_comm]; exact hk)
      have hr : k % (cw + 1) < cw + 1 := Nat.mod_lt k (Nat.succ_pos cw)
      have hdm : k % (cw + 1) + (cw + 1) * (k / (cw + 1)) = k := by
        have := Nat.div_add_mod k (cw + 1); omega
      have hnd_b : (packRadix (2 ^ (cw + 1)) (B * B)
          (fun idx => if idx / B ≠ idx % B then 2 ^ cw else 0)).testBit k =
          decide (k % (cw + 1) = cw ∧ k / (cw + 1) / B ≠ k / (cw + 1) % B) := by
        conv_lhs => rw [← hdm]
        rw [packRadix_testBit _ (fun _ _ => by
          split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) (by omega);
            exact Nat.two_pow_pos _]) hq hr]
        split_ifs with hne
        · rw [Nat.testBit_two_pow]
          by_cases hrem : k % (cw + 1) = cw
          · simp [hne, hrem]
          · simp [hne, hrem, Ne.symm hrem]
        · simp [hne]
      rw [hnd_b]
      by_cases hrem : k % (cw + 1) = cw
      · have hge : cw ≤ k := by omega
        have hsub : k - cw = (cw + 1) * (k / (cw + 1)) := by omega
        rw [Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and, hsub, packMask_testBit]
        have hlt_sub : (cw + 1) * (k / (cw + 1)) < (cw + 1) * (B * B) :=
          Nat.mul_lt_mul_of_pos_left hq (Nat.succ_pos cw)
        have hmod_sub : (cw + 1) * (k / (cw + 1)) % (cw + 1) = 0 := Nat.mul_mod_right _ _
        have hdiv_sub : (cw + 1) * (k / (cw + 1)) / (cw + 1) = k / (cw + 1) :=
          Nat.mul_div_right _ (Nat.succ_pos cw)
        simp only [hlt_sub, hmod_sub, and_self, ↓reduceIte, hdiv_sub, hrem, true_and, hk]
        have hdivB : k / (cw + 1) / B < B :=
          (Nat.div_lt_iff_lt_mul hBpos).mpr (by rw [Nat.mul_comm]; exact hq)
        have hmodB : k / (cw + 1) % B < B := Nat.mod_lt _ hBpos
        simp only [hdivB, hmodB, ↓reduceDIte]
        by_cases h1 : st.active ⟨k / (cw + 1) / B, hdivB⟩ = true <;>
          by_cases h2 : st.active ⟨k / (cw + 1) % B, hmodB⟩ = true <;>
          by_cases h3 : k / (cw + 1) / B ≠ k / (cw + 1) % B <;>
          simp [h1, h2, h3]
      · simp [hrem]
    · have h0 : (packRadix (2 ^ (cw + 1)) (B * B)
          (fun idx => if idx / B ≠ idx % B then 2 ^ cw else 0)).testBit k = false :=
        Nat.testBit_lt_two_pow (hnd_lt.trans_le
          (Nat.pow_le_pow_right (by decide) (show (cw + 1) * (B * B) ≤ k by omega)))
      rw [h0, Bool.and_false]
      simp [hk]
  -- Characterize `rangeHit` on guard bits!
  let guarded := (st.bmStrided * queryMultiplier cw B +
    st.offRow * queryMultiplier (B * L - 1) B) ||| allGuards
  have hguarded_eq : guarded = packedNode cw (B * B) sFn := by
    dsimp only [guarded, allGuards, ones]
    rw [hsumMat]
    have hsum : packedNode cw (B * B) sFn =
        packRadix (2 ^ (cw + 1)) (B * B) sFn + 2 ^ cw * queryMultiplier cw (B * B) := by
      simp only [packedNode, queryMultiplier, packRadix, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    refine (add_eq_or_of_and_eq_zero ?_).symm
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and, Nat.zero_testBit, hallG_bit]
    by_cases hc : k < (cw + 1) * (B * B) ∧ k % (cw + 1) = cw
    · have hq : k / (cw + 1) < B * B :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos cw)).mpr (by rw [Nat.mul_comm]; exact hc.1)
      have hr : k % (cw + 1) < cw + 1 := Nat.mod_lt k (Nat.succ_pos cw)
      have hdm : k % (cw + 1) + (cw + 1) * (k / (cw + 1)) = k := by
        have := Nat.div_add_mod k (cw + 1); omega
      have hb1 : (packRadix (2 ^ (cw + 1)) (B * B) sFn).testBit k = false := by
        conv_lhs => rw [← hdm]
        rw [packRadix_testBit _ (fun j hj => (hs_lt_cw j hj).trans
          (Nat.pow_lt_pow_right (by decide) (by omega))) hq hr, hc.2]
        exact Nat.testBit_lt_two_pow (hs_lt_cw _ hq)
      simp [hb1]
    · simp [hc]
  have hrange_bit : ∀ lo hi idx, lo ≤ hi → hi + 1 < 2 ^ cw → idx < B * B →
      (((guarded - lo * ones) &&&
        (allGuards ^^^ ((guarded - (hi + 1) * ones) &&& allGuards))).testBit
          (cw + (cw + 1) * idx)) = decide (lo ≤ sFn idx ∧ sFn idx ≤ hi) := by
    intro lo hi idx hlohi hhi hidx
    rw [hguarded_eq]
    have hlo_lt : lo < 2 ^ cw := by omega
    have hpd1 : packedNode cw (B * B) sFn - lo * ones = packedDifference cw (B * B) sFn lo := rfl
    have hpd2 : packedNode cw (B * B) sFn - (hi + 1) * ones =
        packedDifference cw (B * B) sFn (hi + 1) := rfl
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hpd1, hpd2,
      packedDifference_guard sFn hs_lt_cw hlo_lt hidx,
      packedDifference_guard sFn hs_lt_cw hhi hidx]
    have hlt_bit : cw + (cw + 1) * idx < (cw + 1) * (B * B) := by
      calc cw + (cw + 1) * idx < (cw + 1) + (cw + 1) * idx := by omega
        _ = (cw + 1) * (idx + 1) := by ring
        _ ≤ (cw + 1) * (B * B) := Nat.mul_le_mul_left _ hidx
    have hmod_bit : (cw + (cw + 1) * idx) % (cw + 1) = cw := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_self cw)]
    have hg1 : allGuards.testBit (cw + (cw + 1) * idx) = true := by
      rw [hallG_bit]; exact decide_eq_true ⟨hlt_bit, hmod_bit⟩
    rw [hg1, Bool.and_true]
    by_cases h1 : lo ≤ sFn idx <;> by_cases h2 : sFn idx ≤ hi
    · have hnot : ¬ hi + 1 ≤ sFn idx := by omega
      simp [h1, h2, hnot]
    · have hge : hi + 1 ≤ sFn idx := by omega
      simp [h1, h2, hge]
    · simp [h1]
    · simp [h1]
  -- Evaluate `hits` on any bit `k`!
  let r := bNew % M
  let rangeHit (lo hi : ℕ) : ℕ :=
    (guarded - lo * ones) &&& (allGuards ^^^ ((guarded - (hi + 1) * ones) &&& allGuards))
  let hit1 := rangeHit r (r + G)
  let hit2 := rangeHit (r + M) (r + M + G)
  let hit3 := if M ≤ r + G then rangeHit 0 (r + G - M) else 0
  let hits := (hit1 ||| hit2 ||| hit3) &&& validGuards
  have hhits_bit : ∀ idx < B * B,
      hits.testBit (cw + (cw + 1) * idx) =
        decide ((∃ h1 : idx / B < B, st.active ⟨idx / B, h1⟩ = true) ∧
          (∃ h2 : idx % B < B, st.active ⟨idx % B, h2⟩ = true) ∧
          idx / B ≠ idx % B ∧ zmodDiff M (sFn idx) r ≤ G) := by
    intro idx hidx
    dsimp only [hits]
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
    have hlt_bit : cw + (cw + 1) * idx < (cw + 1) * (B * B) := by
      calc cw + (cw + 1) * idx < (cw + 1) + (cw + 1) * idx := by omega
        _ = (cw + 1) * (idx + 1) := by ring
        _ ≤ (cw + 1) * (B * B) := Nat.mul_le_mul_left _ hidx
    have hmod_bit : (cw + (cw + 1) * idx) % (cw + 1) = cw := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_self cw)]
    have hdiv_bit : (cw + (cw + 1) * idx) / (cw + 1) = idx := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos cw), Nat.div_eq_of_lt (Nat.lt_succ_self cw),
        zero_add]
    rw [hvalid_bit, hdiv_bit]
    have hr_lt : r < M := Nat.mod_lt bNew hM
    have hb1 : hit1.testBit (cw + (cw + 1) * idx) = decide (r ≤ sFn idx ∧ sFn idx ≤ r + G) :=
      hrange_bit r (r + G) idx (by omega) (by omega) hidx
    have hb2 : hit2.testBit (cw + (cw + 1) * idx) =
        decide (r + M ≤ sFn idx ∧ sFn idx ≤ r + M + G) :=
      hrange_bit (r + M) (r + M + G) idx (by omega) (by omega) hidx
    have hb3 : hit3.testBit (cw + (cw + 1) * idx) = decide (M ≤ r + G ∧ sFn idx ≤ r + G - M) := by
      dsimp only [hit3]
      by_cases hwrap : M ≤ r + G
      · simp only [hwrap, ↓reduceIte]
        rw [hrange_bit 0 (r + G - M) idx (Nat.zero_le _) (by omega) hidx]
        simp
      · simp only [hwrap, ↓reduceIte, Nat.zero_testBit]; simp
    rw [hb1, hb2, hb3]
    have h3r := zmodDiff_le_iff_three_ranges hM hGM (hs_lt_2M idx hidx) hr_lt
    simp only [hlt_bit, hmod_bit, true_and]
    by_cases hz : zmodDiff M (sFn idx) r ≤ G
    · have hor : (r ≤ sFn idx ∧ sFn idx ≤ r + G) ∨ (r + M ≤ sFn idx ∧ sFn idx ≤ r + M + G) ∨
          (M ≤ r + G ∧ sFn idx ≤ r + G - M) := h3r.mp hz
      have hbool : ((decide (r ≤ sFn idx ∧ sFn idx ≤ r + G) ||
          decide (r + M ≤ sFn idx ∧ sFn idx ≤ r + M + G)) ||
          decide (M ≤ r + G ∧ sFn idx ≤ r + G - M)) = true := by
        rcases hor with h | h | h <;> simp [h]
      rw [hbool, Bool.true_and]
      simp [hz]
    · have hnot : ¬ ((r ≤ sFn idx ∧ sFn idx ≤ r + G) ∨ (r + M ≤ sFn idx ∧ sFn idx ≤ r + M + G) ∨
          (M ≤ r + G ∧ sFn idx ≤ r + G - M)) := mt h3r.mpr hz
      have hbool : ((decide (r ≤ sFn idx ∧ sFn idx ≤ r + G) ||
          decide (r + M ≤ sFn idx ∧ sFn idx ≤ r + M + G)) ||
          decide (M ≤ r + G ∧ sFn idx ≤ r + G - M)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h))⟩,
          fun h => hnot (Or.inr (Or.inr h))⟩
      rw [hbool, Bool.false_and]
      simp [hz]
  -- Connect `sFn (i.val * B + j.val)` to `sidonCenter`!
  have hsFn_eq : ∀ i j : Fin B, st.active i = true → st.active j = true →
      zmodDiff M (sFn (i.val * B + j.val)) r =
        zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) (st.offset j)) bNew := by
    intro i j hi hj
    have hdiv : (i.val * B + j.val) / B = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * B + j.val) % B = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hs : sFn (i.val * B + j.val) =
        zmodDiff M (st.bitPos i) (st.offset i) + st.offset j := by
      dsimp only [sFn]
      have hi' : (⟨i.val, i.isLt⟩ : Fin B) ∈ A := hiA
      have hj' : (⟨j.val, j.isLt⟩ : Fin B) ∈ A := hjA
      simp only [hdiv, hmod, i.isLt, j.isLt, ↓reduceDIte, hi', hj', ↓reduceIte]
    rw [hs, sidonCenter_eq_add_bm hM, zmodDiff_mod_left, zmodDiff_mod_right]
  -- Finish the two cases of `findCollidingPair`.
  have hgoal_eq : findCollidingPair st bNew =
      if hits = 0 then none
      else
        let idx := MSB.widthMSB w hits / L
        if h : idx / B < B ∧ idx % B < B then some (⟨idx / B, h.1⟩, ⟨idx % B, h.2⟩)
        else none := rfl
  rw [hgoal_eq]
  by_cases h0 : hits = 0
  · simp only [h0, ↓reduceIte]
    intro i j hi hj hne
    have hidx : i.val * B + j.val < B * B := by
      calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right B i.isLt
    have hdiv : (i.val * B + j.val) / B = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * B + j.val) % B = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hbit := congrArg (fun x => x.testBit (cw + (cw + 1) * (i.val * B + j.val))) h0
    rw [hhits_bit _ hidx, Nat.zero_testBit, hdiv, hmod] at hbit
    have hnot : ¬ zmodDiff M (sFn (i.val * B + j.val)) r ≤ G := by
      intro hle
      have ht : decide ((∃ h1 : i.val < B, st.active ⟨i.val, h1⟩ = true) ∧
          (∃ h2 : j.val < B, st.active ⟨j.val, h2⟩ = true) ∧
          i.val ≠ j.val ∧ zmodDiff M (sFn (i.val * B + j.val)) r ≤ G) = true :=
        decide_eq_true ⟨⟨i.isLt, hi⟩, ⟨j.isLt, hj⟩, Fin.val_ne_of_ne hne, hle⟩
      rw [ht] at hbit; exact Bool.noConfusion hbit
    rw [hsFn_eq i j hi hj] at hnot
    dsimp only [G, M] at hnot
    omega
  · simp only [h0, ↓reduceIte]
    have hhits_lt_w : hits < 2 ^ w := by
      have hle : hits ≤ validGuards := Nat.and_le_right
      have hle2 : validGuards ≤ nonDiagGuards := Nat.and_le_right
      have hle3 : nonDiagGuards ≤ allGuards := Nat.sub_le _ _
      have hlt : allGuards < 2 ^ w := hallG_lt.trans_le
        (Nat.pow_le_pow_right (by decide) (by
          have : (cw + 1) * (B * B) = B * B * L := by dsimp only [L]; rw [sidonCenterWidth_eq]; ring
          omega))
      exact lt_of_le_of_lt (hle.trans (hle2.trans hle3)) hlt
    rw [MSB.widthMSB_eq_log2 hhits_lt_w]
    have hlog_bit : hits.testBit hits.log2 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlo : 2 ^ hits.log2 ≤ hits := Nat.log2_self_le h0
      have hhi : hits < 2 ^ (hits.log2 + 1) := (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
      rw [pow_succ] at hhi
      have hdiv : hits / 2 ^ hits.log2 = 1 :=
        Nat.div_eq_of_lt_le (by rw [one_mul]; exact hlo)
          (by rw [show (1 + 1) * 2 ^ hits.log2 = 2 ^ hits.log2 * 2 by ring]; exact hhi)
      simp [hdiv]
    have hvalid_log : validGuards.testBit hits.log2 = true := by
      have h := hlog_bit; dsimp only [hits] at h; rw [Nat.testBit_and] at h
      exact (Bool.and_eq_true _ _ ▸ h).2
    rw [hvalid_bit] at hvalid_log
    simp only [decide_eq_true_eq] at hvalid_log
    obtain ⟨hlt_k, hrem_k, ⟨h1, hact1⟩, ⟨h2, hact2⟩, hne_k⟩ := hvalid_log
    set idx := hits.log2 / (cw + 1)
    have hidx_eq : hits.log2 / L = idx := rfl
    have hidx_lt : idx < B * B :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos cw)).mpr (by rw [Nat.mul_comm]; exact hlt_k)
    have hk_eq : hits.log2 = cw + (cw + 1) * idx := by
      have hdm := Nat.div_add_mod hits.log2 (cw + 1)
      change (cw + 1) * idx + hits.log2 % (cw + 1) = hits.log2 at hdm
      omega
    have hcond : idx / B < B ∧ idx % B < B := ⟨h1, h2⟩
    simp only [hidx_eq, hcond]
    rw [hk_eq, hhits_bit idx hidx_lt] at hlog_bit
    simp only [decide_eq_true_eq] at hlog_bit
    have hidx_decomp : (idx / B) * B + idx % B = idx := by
      have := Nat.div_add_mod idx B; rw [Nat.mul_comm]; exact this
    have hle := hlog_bit.2.2.2
    rw [← hidx_decomp] at hle
    have heq := hsFn_eq ⟨idx / B, h1⟩ ⟨idx % B, h2⟩ hact1 hact2
    dsimp only at heq
    rw [heq] at hle
    exact ⟨hact1, hact2, fun he => hne_k (congrArg Fin.val he), hle⟩


end Papers.arxiv_1803_09675
