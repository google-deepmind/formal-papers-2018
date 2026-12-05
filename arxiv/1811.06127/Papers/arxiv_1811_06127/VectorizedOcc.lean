module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Snytsar, "Vectorized Character
   Counting for Faster Pattern Matching", arXiv:1811.06127, https://arxiv.org/abs/1811.06127,
   DOI: https://doi.org/10.5220/0007258201490154. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_1811_06127.FMIndexDNA

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Vectorized Half-Byte Character Counting (Lookup, Extraction, and Masking)

This module formalizes Sections 3, 3.1, and 3.2 (`main.tex:140-189`) and Figure 2 (`fig:example`,
`main.tex:145-177`) of Roman Snytsar, *Vectorized Character Counting for Faster Pattern Matching*
(`arXiv:1811.06127`).

## Main definitions

- `DNA.toBitVec2`, `DNA.ofBitVec2`, `DNA.bitVec2Equiv`: 2-bit DNA encoding (`A=0, C=1, G=2, T=3`).
- `getByte64`, `ofBytes64`, `getLane64`, `ofLanes64`, `getByte256`: byte and 64-bit lane
  decomposition of `BitVec 64` and `BitVec 256` registers.
- `packBlock64`, `unpackBlock64`, `packBlock256`, `unpackBlock256`: 2-bit packing of 32-character
  (64-bit) and 128-character (256-bit) BWT blocks (`main.tex:128, 149-150`).
- `maskPrefix256`: trailing zero-masking for prefix index `k : Fin 128` (`main.tex:143`).
- `lutHi`, `lutLo`: 16-entry half-byte `VPSHUFB` register lookup tables (`main.tex:179-181`).
- `vpshufb64`, `vpshufb256`, `vpsrlvq256`, `vpsadbw64`, `vpsadbw256`: bit-exact AVX2 SIMD
  primitives on `BitVec 64` and `BitVec 256`.
- `extractPartialSums64`, `extractPartialSums256`, `horizSum256`, `correctionBase`:
  the Lookup → Extraction → `VPSADBW` → combined correction pipeline (`main.tex:179-189`).

## Main results

- `unpackBlock256_maskPrefix256`, `blockCount256_maskPrefix256`: zero-masking preserves positions
  `≤ k` and introduces exactly `127 - k` extra `A` characters (`main.tex:143`).
- `lutHi_extract_eq`, `lutLo_extract_eq`: exact 2-bit counter extraction for `OccHi` (`OccHi_X`)
  and pre-complemented `OccLo` (`255 - OccLo_X`) (`main.tex:181, 186`).
- `extractPartialSums64_eq`: 64-bit lane `VPSADBW` yields `2040 - laneCount64 w X`
  (`main.tex:187-188`).
- `extractPartialSums256_lane_eq`: 256-bit per-lane `VPSADBW` yields
  `2040 - laneCount64 (getLane64 w q) (chars q)` for arbitrary per-lane character targets.
- `horizSum256_singleChar_eq`, `vectorizedPrefixOccSingle_eq`: horizontal sum yields
  `8160 - Occ_X` and combined subtraction with `correctionBase k X` recovers `prefixCount256 w X k`
  (`main.tex:143, 188`).
- `figExample_verified`, `figExample_edgeLabel_swap_counterexample`: bit-for-bit verification of
  all 11 hex register values in Figure 2 (`fig:example`) and formalization note on the swapped
  `vpandnot`/`vpor` edge labels (`main.tex:169-170`).
-/

public section

namespace Papers.arxiv_1811_06127

namespace DNA

/-- Encode a DNA symbol as a 2-bit vector (`A ↦ 00`, `C ↦ 01`, `G ↦ 10`, `T ↦ 11`). -/
def toBitVec2 (d : DNA) : BitVec 2 :=
  BitVec.ofNat 2 d.toNat

/-- Decode a 2-bit vector to a DNA symbol. -/
def ofBitVec2 (b : BitVec 2) : DNA :=
  DNA.ofNatMod4 b.toNat

@[simp]
theorem ofBitVec2_toBitVec2 (d : DNA) : ofBitVec2 d.toBitVec2 = d := by
  cases d <;> rfl

@[simp]
theorem toBitVec2_ofBitVec2 (b : BitVec 2) : (ofBitVec2 b).toBitVec2 = b := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 4 := b.isLt
  unfold ofBitVec2 toBitVec2
  simp [DNA.toNat_ofNatMod4, Nat.mod_eq_of_lt hb]

/-- Equivalence between the four-letter DNA alphabet and `BitVec 2`. -/
def bitVec2Equiv : DNA ≃ BitVec 2 where
  toFun := toBitVec2
  invFun := ofBitVec2
  left_inv := ofBitVec2_toBitVec2
  right_inv := toBitVec2_ofBitVec2

/-- Right-shift amount `2 * code(X) ∈ {0, 2, 4, 6}` bringing `Occ_X` into bits `[1:0]`
(`main.tex:186`). -/
def shiftAmt (d : DNA) : ℕ :=
  2 * d.toNat

theorem shiftAmt_le_six (d : DNA) : d.shiftAmt ≤ 6 := by
  cases d <;> decide

end DNA

/-! ### Bytes, 64-Bit Lanes, and 2-Bit Character Packing -/

/-- Extract byte `j : Fin 8` (bits `[8*j+7 : 8*j]`) from a 64-bit word. -/
def getByte64 (w : BitVec 64) (j : Fin 8) : BitVec 8 :=
  (w >>> (8 * j.val)).setWidth 8

/-- Reassemble a 64-bit word from its 8 bytes (balanced `BitVec.append` tree). -/
def ofBytes64 (f : Fin 8 → BitVec 8) : BitVec 64 :=
  ((f 7 ++ f 6) ++ (f 5 ++ f 4)) ++ ((f 3 ++ f 2) ++ (f 1 ++ f 0))

theorem getByte64_ofBytes64 (f : Fin 8 → BitVec 8) (j : Fin 8) :
    getByte64 (ofBytes64 f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  unfold getByte64 ofBytes64
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hm, decide_true, Bool.true_and] <;>
    (split_ifs <;> first | omega | (congr 1; omega))

theorem ofBytes64_getByte64 (w : BitVec 64) :
    ofBytes64 (getByte64 w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold ofBytes64 getByte64
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  split_ifs <;>
    first
    | omega
    | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-- Extract 64-bit lane `q : Fin 4` (bits `[64*q+63 : 64*q]`) from a 256-bit SIMD register. -/
def getLane64 (w : BitVec 256) (q : Fin 4) : BitVec 64 :=
  (w >>> (64 * q.val)).setWidth 64

/-- Assemble a 256-bit SIMD register from four 64-bit lanes. -/
def ofLanes64 (f : Fin 4 → BitVec 64) : BitVec 256 :=
  (f 3 ++ f 2) ++ (f 1 ++ f 0)

@[simp]
theorem getLane64_ofLanes64 (f : Fin 4 → BitVec 64) (q : Fin 4) :
    getLane64 (ofLanes64 f) q = f q := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  unfold getLane64 ofLanes64
  fin_cases q
  · simp only [Fin.zero_eta, mul_zero, zero_add, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hm, decide_true, Bool.true_and]
    have h1 : m < 128 := by omega
    simp [h1, hm]
  · simp only [Fin.mk_one, mul_one, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hm, decide_true, Bool.true_and]
    have h1 : 64 + m < 128 := by omega
    have h2 : ¬ (64 + m < 64) := by omega
    have hsub : 64 + m - 64 = m := by omega
    simp [h1, h2, hsub]
  · simp only [Fin.reduceFinMk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hm, decide_true, Bool.true_and]
    have h1 : ¬ (64 * 2 + m < 128) := by omega
    have hsub : 64 * 2 + m - 128 = m := by omega
    simp [h1, hsub, hm]
  · simp only [Fin.reduceFinMk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hm, decide_true, Bool.true_and]
    have h1 : ¬ (64 * 3 + m < 128) := by omega
    have h2 : ¬ (64 * 3 + m - 128 < 64) := by omega
    have hsub : 64 * 3 + m - 128 - 64 = m := by omega
    simp [h1, h2, hsub]

@[simp]
theorem ofLanes64_getLane64 (w : BitVec 256) :
    ofLanes64 (getLane64 w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold ofLanes64 getLane64
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h128 : i < 128
  · simp only [Nat.reduceAdd, h128, ↓reduceIte]
    by_cases h64 : i < 64
    · simp [h64]
    · have hlt : i - 64 < 64 := by omega
      simp only [h64, ↓reduceIte, hlt, decide_true, Bool.true_and]
      congr 1; omega
  · simp only [Nat.reduceAdd, h128, ↓reduceIte]
    by_cases h64 : i - 128 < 64
    · simp only [h64, ↓reduceIte, decide_true, Bool.true_and]
      have h2 : 64 * (2 : Fin 4).val + (i - 128) = i := by
        change 64 * 2 + (i - 128) = i; omega
      rw [h2]
    · have hlt : i - 128 - 64 < 64 := by omega
      simp only [h64, ↓reduceIte, hlt, decide_true, Bool.true_and]
      have h3 : 64 * (3 : Fin 4).val + (i - 128 - 64) = i := by
        change 64 * 3 + (i - 128 - 64) = i; omega
      rw [h3]

theorem getLane64_zero (q : Fin 4) : getLane64 0#256 q = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp [getLane64, hm]

theorem getLsbD_getLane64 (w : BitVec 256) (q : Fin 4) {m : ℕ} (hm : m < 64) :
    (getLane64 w q).getLsbD m = w.getLsbD (64 * q.val + m) := by
  simp [getLane64, BitVec.getLsbD_ushiftRight, hm]

/-- Extract byte `j : Fin 32` from a 256-bit SIMD register. -/
def getByte256 (w : BitVec 256) (j : Fin 32) : BitVec 8 :=
  (w >>> (8 * j.val)).setWidth 8

theorem getByte256_eq_getByte64_getLane64 (w : BitVec 256) (q : Fin 4) (j : Fin 8) :
    getByte256 w ⟨8 * q.val + j.val, by omega⟩ = getByte64 (getLane64 w q) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [getByte256, getByte64, getLane64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hm, decide_true, Bool.true_and]
  have hlt : 8 * j.val + m < 64 := by omega
  have hadd : 64 * q.val + (8 * j.val + m) = 8 * (8 * q.val + j.val) + m := by omega
  simp [hlt, hadd]

/-- Pack four DNA characters into one byte (LSB-first: `c0` in `[1:0]`, ..., `c3` in `[7:6]`). -/
def packByte (c0 c1 c2 c3 : DNA) : BitVec 8 :=
  (c3.toBitVec2 ++ c2.toBitVec2) ++ (c1.toBitVec2 ++ c0.toBitVec2)

/-- Extract character `i : Fin 32` from a 2-bit-packed 64-bit BWT word. -/
def unpackBlock64 (w : BitVec 64) (i : Fin 32) : DNA :=
  DNA.ofBitVec2 ((w >>> (2 * i.val)).setWidth 2)

/-- Pack 32 DNA characters into a 64-bit word (LSB-first, matching Figure 2, `main.tex:149-150`). -/
def packBlock64 (s : Fin 32 → DNA) : BitVec 64 :=
  ofBytes64 fun j : Fin 8 ↦
    packByte
      (s ⟨4 * j.val, by omega⟩)
      (s ⟨4 * j.val + 1, by omega⟩)
      (s ⟨4 * j.val + 2, by omega⟩)
      (s ⟨4 * j.val + 3, by omega⟩)

theorem unpackBlock64_packBlock64 (s : Fin 32 → DNA) (i : Fin 32) :
    unpackBlock64 (packBlock64 s) i = s i := by
  let j : Fin 8 := ⟨i.val / 4, by omega⟩
  let r : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hij : 4 * j.val + r.val = i.val := by dsimp [j, r]; omega
  unfold unpackBlock64
  have hbyte : getByte64 (packBlock64 s) j =
      packByte
        (s ⟨4 * j.val, by omega⟩)
        (s ⟨4 * j.val + 1, by omega⟩)
        (s ⟨4 * j.val + 2, by omega⟩)
        (s ⟨4 * j.val + 3, by omega⟩) := by
    unfold packBlock64
    rw [getByte64_ofBytes64]
  have hstep : ((packBlock64 s) >>> (2 * i.val)).setWidth 2 =
      ((getByte64 (packBlock64 s) j) >>> (2 * r.val)).setWidth 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    simp only [getByte64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hm, decide_true, Bool.true_and]
    have hlt8 : 2 * r.val + m < 8 := by omega
    have hadd : 8 * j.val + (2 * r.val + m) = 2 * i.val + m := by omega
    simp [hlt8, hadd]
  rw [hstep, hbyte]
  have hpack :
      ((packByte
        (s ⟨4 * j.val, by omega⟩)
        (s ⟨4 * j.val + 1, by omega⟩)
        (s ⟨4 * j.val + 2, by omega⟩)
        (s ⟨4 * j.val + 3, by omega⟩) >>> (2 * r.val)).setWidth 2) = (s i).toBitVec2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    unfold packByte
    have hrval : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
    rcases hrval with h0 | h1 | h2 | h3
    · have hi0 : (⟨4 * j.val, by omega⟩ : Fin 32) = i := Fin.ext (by dsimp only [j, r] at *; omega)
      simp only [h0, mul_zero, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append, hm, decide_true, Bool.true_and, hi0]
      split_ifs <;> first | omega | (congr 1; omega)
    · have hi1 : (⟨4 * j.val + 1, by omega⟩ : Fin 32) = i :=
        Fin.ext (by dsimp only [j, r] at *; omega)
      simp only [h1, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append, hm, decide_true, Bool.true_and, hi1]
      split_ifs <;> first | omega | (congr 1; omega)
    · have hi2 : (⟨4 * j.val + 2, by omega⟩ : Fin 32) = i :=
        Fin.ext (by dsimp only [j, r] at *; omega)
      simp only [h2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append, hm, decide_true, Bool.true_and, hi2]
      split_ifs <;> first | omega | (congr 1; omega)
    · have hi3 : (⟨4 * j.val + 3, by omega⟩ : Fin 32) = i :=
        Fin.ext (by dsimp only [j, r] at *; omega)
      simp only [h3, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append, hm, decide_true, Bool.true_and, hi3]
      split_ifs <;> first | omega | (congr 1; omega)
  rw [hpack, DNA.ofBitVec2_toBitVec2]

theorem packBlock64_unpackBlock64 (w : BitVec 64) :
    packBlock64 (unpackBlock64 w) = w := by
  conv_rhs => rw [← ofBytes64_getByte64 w]
  unfold packBlock64
  congr 1
  funext j
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  unfold packByte unpackBlock64 getByte64
  simp only [DNA.toBitVec2_ofBitVec2, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hm, decide_true, Bool.true_and]
  split_ifs <;>
    first
    | omega
    | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-- Extract character `i : Fin 128` from a 2-bit-packed 256-bit BWT block (`main.tex:128`). -/
def unpackBlock256 (w : BitVec 256) (i : Fin 128) : DNA :=
  DNA.ofBitVec2 ((w >>> (2 * i.val)).setWidth 2)

/-- Pack 128 DNA characters into a 256-bit BWT block (`main.tex:128`). -/
def packBlock256 (s : Fin 128 → DNA) : BitVec 256 :=
  ofLanes64 fun q : Fin 4 ↦ packBlock64 fun i : Fin 32 ↦ s ⟨32 * q.val + i.val, by omega⟩

theorem unpackBlock256_eq_unpackBlock64_getLane64 (w : BitVec 256) (q : Fin 4) (i : Fin 32) :
    unpackBlock256 w ⟨32 * q.val + i.val, by omega⟩ = unpackBlock64 (getLane64 w q) i := by
  unfold unpackBlock256 unpackBlock64 getLane64
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hm, decide_true, Bool.true_and]
  have hlt : 2 * i.val + m < 64 := by omega
  have hadd : 64 * q.val + (2 * i.val + m) = 2 * (32 * q.val + i.val) + m := by omega
  simp [hlt, hadd]

theorem unpackBlock256_packBlock256 (s : Fin 128 → DNA) (i : Fin 128) :
    unpackBlock256 (packBlock256 s) i = s i := by
  let q : Fin 4 := ⟨i.val / 32, by omega⟩
  let r : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have hi : (⟨32 * q.val + r.val, by omega⟩ : Fin 128) = i := Fin.ext (by dsimp [q, r]; omega)
  rw [← hi, unpackBlock256_eq_unpackBlock64_getLane64]
  unfold packBlock256
  rw [getLane64_ofLanes64, unpackBlock64_packBlock64]

theorem packBlock256_unpackBlock256 (w : BitVec 256) :
    packBlock256 (unpackBlock256 w) = w := by
  conv_rhs => rw [← ofLanes64_getLane64 w]
  unfold packBlock256
  congr 1
  funext q
  have hfun : (fun i : Fin 32 ↦ unpackBlock256 w ⟨32 * q.val + i.val, by omega⟩) =
      unpackBlock64 (getLane64 w q) := by
    funext i
    exact unpackBlock256_eq_unpackBlock64_getLane64 w q i
  rw [hfun, packBlock64_unpackBlock64]

/-! ### Character Counts and Trailing Zero-Masking (`main.tex:143`) -/

/-- Number of occurrences of `X` in the 2 characters encoded by a 4-bit nibble `nib`. -/
def nibbleCount (nib : BitVec 4) (X : DNA) : ℕ :=
  (if DNA.ofBitVec2 (nib.setWidth 2) = X then 1 else 0) +
  (if DNA.ofBitVec2 ((nib >>> 2).setWidth 2) = X then 1 else 0)

theorem nibbleCount_le_two (nib : BitVec 4) (X : DNA) : nibbleCount nib X ≤ 2 := by
  unfold nibbleCount
  split_ifs <;> omega

/-- Number of occurrences of `X` in the 4 characters encoded by a byte `b : BitVec 8`. -/
def byteCount (b : BitVec 8) (X : DNA) : ℕ :=
  nibbleCount (b.setWidth 4) X + nibbleCount ((b >>> 4).setWidth 4) X

theorem byteCount_le_four (b : BitVec 8) (X : DNA) : byteCount b X ≤ 4 := by
  unfold byteCount
  have h1 := nibbleCount_le_two (b.setWidth 4) X
  have h2 := nibbleCount_le_two ((b >>> 4).setWidth 4) X
  omega

/-- Number of occurrences of `X` in the 32 characters packed in a 64-bit word. -/
def laneCount64 (w : BitVec 64) (X : DNA) : ℕ :=
  ((Finset.univ : Finset (Fin 32)).filter (fun i ↦ unpackBlock64 w i = X)).card

theorem laneCount64_le_32 (w : BitVec 64) (X : DNA) : laneCount64 w X ≤ 32 := by
  calc laneCount64 w X ≤ (Finset.univ : Finset (Fin 32)).card := Finset.card_filter_le _ _
    _ = 32 := by simp

private theorem unpackBlock64_byte_char (w : BitVec 64) (j : Fin 8) (r : Fin 4) :
    unpackBlock64 w ⟨4 * j.val + r.val, by omega⟩ =
      DNA.ofBitVec2 (((getByte64 w j) >>> (2 * r.val)).setWidth 2) := by
  unfold unpackBlock64 getByte64
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hm, decide_true, Bool.true_and]
  have hlt : 2 * r.val + m < 8 := by omega
  have hadd : 8 * j.val + (2 * r.val + m) = 2 * (4 * j.val + r.val) + m := by omega
  simp [hlt, hadd]

private theorem byteCount_eq_sum_four (b : BitVec 8) (X : DNA) :
    byteCount b X =
      ∑ r : Fin 4, if DNA.ofBitVec2 ((b >>> (2 * r.val)).setWidth 2) = X then 1 else 0 := by
  rw [Fin.sum_univ_four]
  unfold byteCount nibbleCount
  have h0 : (b.setWidth 4).setWidth 2 = (b >>> 0).setWidth 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    simp [hm]
  have h1 : ((b.setWidth 4) >>> 2).setWidth 2 = (b >>> 2).setWidth 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    have hlt : 2 + m < 4 := by omega
    simp [BitVec.getLsbD_ushiftRight, hm, hlt]
  have h2 : ((b >>> 4).setWidth 4).setWidth 2 = (b >>> 4).setWidth 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    simp [BitVec.getLsbD_ushiftRight, hm]
  have h3 : (((b >>> 4).setWidth 4) >>> 2).setWidth 2 = (b >>> 6).setWidth 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    have hlt : 2 + m < 4 := by omega
    have hadd : 4 + (2 + m) = 6 + m := by omega
    simp [BitVec.getLsbD_ushiftRight, hm, hlt, hadd]
  have hval2 : 2 * (2 : Fin 4).val = 4 := rfl
  have hval3 : 2 * (3 : Fin 4).val = 6 := rfl
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, hval2, hval3, h0, h1, h2, h3]
  omega

theorem laneCount64_eq_sum_byteCount (w : BitVec 64) (X : DNA) :
    laneCount64 w X = ∑ j : Fin 8, byteCount (getByte64 w j) X := by
  have hcard : laneCount64 w X =
      ∑ i : Fin 32, if unpackBlock64 w i = X then 1 else 0 := by
    unfold laneCount64
    rw [Finset.card_filter]
  rw [hcard]
  let e : Fin 8 × Fin 4 ≃ Fin 32 :=
    { toFun := fun p ↦ ⟨4 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩)
      left_inv := fun ⟨j, r⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [byteCount_eq_sum_four]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [unpackBlock64_byte_char]

/-- Number of occurrences of `X` in the 128 characters packed in a 256-bit block. -/
def blockCount256 (w : BitVec 256) (X : DNA) : ℕ :=
  ((Finset.univ : Finset (Fin 128)).filter (fun i ↦ unpackBlock256 w i = X)).card

theorem blockCount256_le_128 (w : BitVec 256) (X : DNA) : blockCount256 w X ≤ 128 := by
  calc blockCount256 w X ≤ (Finset.univ : Finset (Fin 128)).card := Finset.card_filter_le _ _
    _ = 128 := by simp

theorem blockCount256_eq_sum_laneCount64 (w : BitVec 256) (X : DNA) :
    blockCount256 w X = ∑ q : Fin 4, laneCount64 (getLane64 w q) X := by
  have hcard : blockCount256 w X =
      ∑ i : Fin 128, if unpackBlock256 w i = X then 1 else 0 := by
    unfold blockCount256
    rw [Finset.card_filter]
  rw [hcard]
  let e : Fin 4 × Fin 32 ≃ Fin 128 :=
    { toFun := fun p ↦ ⟨32 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 32, by omega⟩, ⟨i.val % 32, by omega⟩)
      left_inv := fun ⟨q, i⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  unfold laneCount64
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [unpackBlock256_eq_unpackBlock64_getLane64]

/-- Inclusive prefix occurrence count of `X` in positions `0, ..., k` of a 256-bit BWT block. -/
def prefixCount256 (w : BitVec 256) (X : DNA) (k : Fin 128) : ℕ :=
  ((Finset.univ : Finset (Fin 128)).filter (fun i ↦ i ≤ k ∧ unpackBlock256 w i = X)).card

theorem prefixCount256_eq_card_filter (w : BitVec 256) (X : DNA) (k : Fin 128) :
    prefixCount256 w X k =
      ((Finset.univ : Finset (Fin 128)).filter (fun i ↦ i ≤ k ∧ unpackBlock256 w i = X)).card := by
  rfl

theorem prefixCount256_le_128 (w : BitVec 256) (X : DNA) (k : Fin 128) :
    prefixCount256 w X k ≤ 128 := by
  calc prefixCount256 w X k ≤ (Finset.univ : Finset (Fin 128)).card := Finset.card_filter_le _ _
    _ = 128 := by simp

/-- Trailing zero-masking of a 256-bit BWT block at position `k : Fin 128` (`main.tex:143`):
preserves bits `[2*(k+1)-1 : 0]` (characters `0 .. k`) and clears bits `[255 : 2*(k+1)]`
(setting characters `k + 1 .. 127` to `00₂ = DNA.A`). -/
def maskPrefix256 (w : BitVec 256) (k : Fin 128) : BitVec 256 :=
  w &&& (BitVec.allOnes 256 >>> (2 * (127 - k.val)))

/-- Zero-masking preserves positions `i ≤ k` and replaces positions `i > k` with `DNA.A`
(`main.tex:143`). -/
theorem unpackBlock256_maskPrefix256 (w : BitVec 256) (k i : Fin 128) :
    unpackBlock256 (maskPrefix256 w k) i =
      if i ≤ k then unpackBlock256 w i else DNA.A := by
  split_ifs with hik
  · unfold unpackBlock256 maskPrefix256
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      BitVec.getLsbD_allOnes, hm, decide_true, Bool.true_and]
    have hlt : 2 * (127 - k.val) + (2 * i.val + m) < 256 := by omega
    simp [hlt]
  · unfold unpackBlock256 maskPrefix256
    have hzero :
        (((w &&& (BitVec.allOnes 256 >>> (2 * (127 - k.val)))) >>> (2 * i.val)).setWidth 2) =
        0#2 := by
      apply BitVec.eq_of_getLsbD_eq
      intro m hm
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
        BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hm, decide_true, Bool.true_and]
      have hge : ¬ (2 * (127 - k.val) + (2 * i.val + m) < 256) := by
        have : k.val < i.val := not_le.1 hik
        omega
      simp [hge]
    rw [hzero]
    rfl

private theorem card_fin128_gt (k : Fin 128) :
    (Finset.univ.filter (fun i : Fin 128 ↦ k < i)).card = 127 - k.val := by
  have h : (Finset.univ.filter (fun i : Fin 128 ↦ k < i)).card =
      (Finset.univ : Finset (Fin (127 - k.val))).card := by
    apply Finset.card_bij
      (fun i hi ↦ ⟨i.val - (k.val + 1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt : k.val < i.val := hi
        omega⟩)
    · intro _ _; simp
    · intro i₁ h1 i₂ h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have h1' : k.val < i₁.val := h1
      have h2' : k.val < i₂.val := h2
      have hval := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro y _
      refine ⟨⟨k.val + 1 + y.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.mk_lt_mk.2 (by omega)
      · apply Fin.ext; dsimp only; omega
  simpa using h

/-- Exact extra-`A` count formula (`main.tex:143`): masking a 256-bit block at `k : Fin 128`
preserves counts of `C, G, T` and adds exactly `127 - k` extra `A` characters. -/
theorem blockCount256_maskPrefix256 (w : BitVec 256) (X : DNA) (k : Fin 128) :
    blockCount256 (maskPrefix256 w k) X =
      prefixCount256 w X k + if X = DNA.A then 127 - k.val else 0 := by
  have hpart :
      (Finset.univ.filter (fun i : Fin 128 ↦ unpackBlock256 (maskPrefix256 w k) i = X)) =
      (Finset.univ.filter (fun i : Fin 128 ↦ i ≤ k ∧ unpackBlock256 w i = X)) ∪
      (Finset.univ.filter (fun i : Fin 128 ↦ k < i ∧ DNA.A = X)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      unpackBlock256_maskPrefix256]
    by_cases hik : i ≤ k
    · have hnot : ¬ (k < i) := not_lt.2 hik
      simp [hik, hnot]
    · have hlt : k < i := not_le.1 hik
      simp [hik, hlt]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin 128 ↦ i ≤ k ∧ unpackBlock256 w i = X))
      (Finset.univ.filter (fun i : Fin 128 ↦ k < i ∧ DNA.A = X)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact not_lt_of_ge h1.1 h2.1
  unfold blockCount256 prefixCount256
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hX : X = DNA.A
  · subst hX
    simp only [↓reduceIte, and_true]
    exact card_fin128_gt k
  · have hne : DNA.A ≠ X := Ne.symm hX
    simp [hX, hne]

/-! ### Phase 1: Half-Byte `VPSHUFB` Lookup Tables (`main.tex:179-181`) -/

/-- Packed 4×2-bit counter lookup table `OccHi` for a 4-bit nibble (`main.tex:180`):
bits `[1:0]` = count of `A`, `[3:2]` = count of `C`, `[5:4]` = count of `G`, `[7:6]` = count of
`T`. Each count lies in `{0, 1, 2}`, fitting in 2 bits without overflow. -/
def lutHi (nib : BitVec 4) : BitVec 8 :=
  BitVec.ofNat 8
    (nibbleCount nib DNA.A +
     4 * nibbleCount nib DNA.C +
     16 * nibbleCount nib DNA.G +
     64 * nibbleCount nib DNA.T)

/-- Pre-complemented lookup table `OccLo` (`main.tex:181`): bitwise NOT of `lutHi`. -/
def lutLo (nib : BitVec 4) : BitVec 8 :=
  ~~~ (lutHi nib)

/-- `OccHi` lookup extraction (`main.tex:186`): right-shifting `lutHi nib` by `2 * code(X)` and
zeroing the high 6 bits recovers `nibbleCount nib X`. -/
theorem lutHi_extract_eq (nib : BitVec 4) (X : DNA) :
    ((lutHi nib >>> X.shiftAmt) &&& 0x03#8).toNat = nibbleCount nib X := by
  cases X <;> revert nib <;> decide

/-- `OccLo` lookup extraction (`main.tex:181, 186`): right-shifting `lutLo nib` by `2 * code(X)`
and filling the high 6 bits with ones (`0xfc`) yields `255 - nibbleCount nib X`. -/
theorem lutLo_extract_eq (nib : BitVec 4) (X : DNA) :
    ((lutLo nib >>> X.shiftAmt) ||| 0xfc#8).toNat = 255 - nibbleCount nib X := by
  cases X <;> revert nib <;> decide

/-- Repeated byte mask `0x0f0f0f0f0f0f0f0f` (lower nibble per byte in 64-bit word). -/
def mask0F64 : BitVec 64 := 0x0f0f0f0f0f0f0f0f#64

/-- Repeated byte mask `0xfcfcfcfcfcfcfcfc` (high 6 bits per byte in 64-bit word). -/
def maskFC64 : BitVec 64 := 0xfcfcfcfcfcfcfcfc#64

/-- Bytewise 4-bit register table lookup (`VPSHUFB`) on a 64-bit word (`main.tex:180`). -/
def vpshufb64 (lut : BitVec 4 → BitVec 8) (idx : BitVec 64) : BitVec 64 :=
  ofBytes64 fun j ↦ lut ((getByte64 idx j).setWidth 4)

/-- Bytewise `VPSHUFB` applied across all four 64-bit lanes of a 256-bit SIMD register. -/
def vpshufb256 (lut : BitVec 4 → BitVec 8) (idx : BitVec 256) : BitVec 256 :=
  ofLanes64 fun q ↦ vpshufb64 lut (getLane64 idx q)

/-- Lower half-bytes of a 64-bit BWT word (`vpand w 0x0f...`, Figure 2 node `B`). -/
def splitLo64 (w : BitVec 64) : BitVec 64 :=
  w &&& mask0F64

/-- Upper half-bytes of a 64-bit BWT word (`(w >>> 4) &&& 0x0f...`, Figure 2 node `C`). -/
def splitHi64 (w : BitVec 64) : BitVec 64 :=
  (w >>> 4) &&& mask0F64

/-- `OccLo` lookup register for a 64-bit BWT word (Figure 2 node `D`). -/
def lookupLo64 (w : BitVec 64) : BitVec 64 :=
  vpshufb64 lutLo (splitLo64 w)

/-- `OccHi` lookup register for a 64-bit BWT word (Figure 2 node `E`). -/
def lookupHi64 (w : BitVec 64) : BitVec 64 :=
  vpshufb64 lutHi (splitHi64 w)

theorem getByte64_splitLo64 (w : BitVec 64) (j : Fin 8) :
    (getByte64 (splitLo64 w) j).setWidth 4 = (getByte64 w j).setWidth 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [getByte64, splitLo64, mask0F64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, hm, decide_true, Bool.true_and]
  have hm8 : m < 8 := by omega
  simp only [hm8, decide_true, Bool.true_and]
  have hmask : (0x0f0f0f0f0f0f0f0f#64).getLsbD (8 * j.val + m) = true := by
    interval_cases m <;> fin_cases j <;> decide
  simp [hmask]

theorem getByte64_splitHi64 (w : BitVec 64) (j : Fin 8) :
    (getByte64 (splitHi64 w) j).setWidth 4 = ((getByte64 w j) >>> 4).setWidth 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [getByte64, splitHi64, mask0F64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, hm, decide_true, Bool.true_and]
  have hm8 : m < 8 := by omega
  have hm4 : 4 + m < 8 := by omega
  have hadd : 4 + (8 * j.val + m) = 8 * j.val + (4 + m) := by omega
  have hmask : (0x0f0f0f0f0f0f0f0f#64).getLsbD (8 * j.val + m) = true := by
    interval_cases m <;> fin_cases j <;> decide
  simp [hm8, hm4, hadd, hmask]

/-! ### Phase 2: Extraction and `VPSADBW` Partial Sums (`main.tex:183-189`) -/

/-- `vpor (v >>> shiftAmt X) maskFC64`: fills the high 6 bits of every byte with `1`s (`OccLo`
extraction, `main.tex:186`, Figure 2 `D → F → H`). -/
def extractLo64 (w : BitVec 64) (X : DNA) : BitVec 64 :=
  (lookupLo64 w >>> X.shiftAmt) ||| maskFC64

/-- `vpandn maskFC64 (v >>> shiftAmt X)`: fills the high 6 bits of every byte with `0`s (`OccHi`
extraction, `main.tex:186`, Figure 2 `E → G → I`). -/
def extractHi64 (w : BitVec 64) (X : DNA) : BitVec 64 :=
  (~~~ maskFC64) &&& (lookupHi64 w >>> X.shiftAmt)

private theorem getByte64_shift_or_maskFC64 (v : BitVec 64) (X : DNA) (j : Fin 8) :
    getByte64 ((v >>> X.shiftAmt) ||| maskFC64) j =
      (getByte64 v j >>> X.shiftAmt) ||| 0xfc#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [getByte64, maskFC64, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, hm, decide_true, Bool.true_and]
  have hmask : (0xfcfcfcfcfcfcfcfc#64).getLsbD (8 * j.val + m) = (0xfc#8).getLsbD m := by
    interval_cases m <;> fin_cases j <;> decide
  rw [hmask]
  by_cases hm2 : m < 2
  · have hle : X.shiftAmt ≤ 6 := X.shiftAmt_le_six
    have hlt8 : X.shiftAmt + m < 8 := by omega
    have hadd : X.shiftAmt + (8 * j.val + m) = 8 * j.val + (X.shiftAmt + m) := by omega
    simp [hlt8, hadd]
  · have hfc : (0xfc#8).getLsbD m = true := by
      interval_cases m <;> first | omega | decide
    simp [hfc]

private theorem getByte64_shift_andnot_maskFC64 (v : BitVec 64) (X : DNA) (j : Fin 8) :
    getByte64 ((~~~ maskFC64) &&& (v >>> X.shiftAmt)) j =
      (getByte64 v j >>> X.shiftAmt) &&& 0x03#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp only [getByte64, maskFC64, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, hm, decide_true, Bool.true_and]
  have hmask : (!(0xfcfcfcfcfcfcfcfc#64).getLsbD (8 * j.val + m)) = (0x03#8).getLsbD m := by
    interval_cases m <;> fin_cases j <;> decide
  have hlt64 : 8 * j.val + m < 64 := by omega
  simp only [hlt64, decide_true, Bool.true_and, hmask]
  by_cases hm2 : m < 2
  · have hle : X.shiftAmt ≤ 6 := X.shiftAmt_le_six
    have hlt8 : X.shiftAmt + m < 8 := by omega
    have hadd : X.shiftAmt + (8 * j.val + m) = 8 * j.val + (X.shiftAmt + m) := by omega
    simp [hlt8, hadd, Bool.and_comm]
  · have h03 : (0x03#8).getLsbD m = false := by
      interval_cases m <;> first | omega | decide
    simp [h03]

/-- Bytewise specification of `extractLo64` (`main.tex:186`): each byte `j` of extracted `OccLo`
equals `255 - nibbleCount (loNibble (byte j)) X`. -/
theorem getByte64_extractLo64_toNat (w : BitVec 64) (X : DNA) (j : Fin 8) :
    (getByte64 (extractLo64 w X) j).toNat =
      255 - nibbleCount ((getByte64 w j).setWidth 4) X := by
  unfold extractLo64 lookupLo64
  rw [getByte64_shift_or_maskFC64, vpshufb64, getByte64_ofBytes64, getByte64_splitLo64]
  exact lutLo_extract_eq _ X

/-- Bytewise specification of `extractHi64` (`main.tex:186`): each byte `j` of extracted `OccHi`
equals `nibbleCount (hiNibble (byte j)) X`. -/
theorem getByte64_extractHi64_toNat (w : BitVec 64) (X : DNA) (j : Fin 8) :
    (getByte64 (extractHi64 w X) j).toNat =
      nibbleCount (((getByte64 w j) >>> 4).setWidth 4) X := by
  unfold extractHi64 lookupHi64
  rw [getByte64_shift_andnot_maskFC64, vpshufb64, getByte64_ofBytes64, getByte64_splitHi64]
  exact lutHi_extract_eq _ X

/-- Unsigned byte absolute difference `|a.toNat - b.toNat|` (`VPSADBW` inner operation). -/
def byteAbsDiff (a b : BitVec 8) : ℕ :=
  Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ))

/-- 64-bit `VPSADBW` instruction (`main.tex:187`): sums the unsigned absolute differences of the
eight consecutive bytes and stores the result as a 64-bit integer. -/
def vpsadbw64 (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (∑ j : Fin 8, byteAbsDiff (getByte64 x j) (getByte64 y j))

/-- 256-bit `VPSADBW` instruction: applies 8-byte `vpsadbw64` independently to each of the four
64-bit lanes (`main.tex:187`). -/
def vpsadbw256 (x y : BitVec 256) : BitVec 256 :=
  ofLanes64 fun q ↦ vpsadbw64 (getLane64 x q) (getLane64 y q)

/-- Full 64-bit lane extraction returning `VPSADBW(extractLo64 w X, extractHi64 w X)`
(Figure 2 node `J`, `main.tex:187-188`). -/
def extractPartialSums64 (w : BitVec 64) (X : DNA) : BitVec 64 :=
  vpsadbw64 (extractLo64 w X) (extractHi64 w X)

/-- Core 64-bit `VPSADBW` identity (`main.tex:187-188`): for every 64-bit BWT word `w` and
character `X : DNA`, `extractPartialSums64 w X = 2040 - laneCount64 w X`. -/
theorem extractPartialSums64_eq (w : BitVec 64) (X : DNA) :
    extractPartialSums64 w X = BitVec.ofNat 64 (2040 - laneCount64 w X) := by
  unfold extractPartialSums64 vpsadbw64
  congr 1
  have hterm : ∀ j : Fin 8,
      byteAbsDiff (getByte64 (extractLo64 w X) j) (getByte64 (extractHi64 w X) j) =
        255 - byteCount (getByte64 w j) X := by
    intro j
    unfold byteAbsDiff byteCount
    rw [getByte64_extractLo64_toNat, getByte64_extractHi64_toNat]
    have h1 := nibbleCount_le_two ((getByte64 w j).setWidth 4) X
    have h2 := nibbleCount_le_two (((getByte64 w j) >>> 4).setWidth 4) X
    omega
  simp_rw [hterm]
  rw [laneCount64_eq_sum_byteCount]
  have hsum : ∀ (s : Finset (Fin 8)),
      (∑ j ∈ s, (255 - byteCount (getByte64 w j) X)) + (∑ j ∈ s, byteCount (getByte64 w j) X) =
        s.card * 255 := by
    intro s
    rw [← Finset.sum_add_distrib]
    have hadd : ∀ j ∈ s,
        (255 - byteCount (getByte64 w j) X) + byteCount (getByte64 w j) X = 255 := by
      intro j _
      have hb := byteCount_le_four (getByte64 w j) X
      omega
    rw [Finset.sum_congr rfl hadd, Finset.sum_const, smul_eq_mul]
  have htot := hsum Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- 256-bit variable 64-bit-lane right shift (`VPSRLVQ`, Figure 2, `main.tex:167-168, 186`). -/
def vpsrlvq256 (v : BitVec 256) (shifts : Fin 4 → ℕ) : BitVec 256 :=
  ofLanes64 fun q ↦ getLane64 v q >>> shifts q

/-- 256-bit repeated byte mask `0x0f...` across all 32 bytes. -/
def mask0F256 : BitVec 256 := ofLanes64 fun _ ↦ mask0F64

/-- 256-bit repeated byte mask `0xfc...` across all 32 bytes. -/
def maskFC256 : BitVec 256 := ofLanes64 fun _ ↦ maskFC64

/-- 256-bit `OccLo` lookup register (`vpand 0x0f...` + `vpshufb lutLo`). -/
def lookupLo256 (w : BitVec 256) : BitVec 256 :=
  vpshufb256 lutLo (w &&& mask0F256)

/-- 256-bit `OccHi` lookup register (`vpsrlvq 4` + `vpand 0x0f...` + `vpshufb lutHi`). -/
def lookupHi256 (w : BitVec 256) : BitVec 256 :=
  vpshufb256 lutHi (vpsrlvq256 w (fun _ ↦ 4) &&& mask0F256)

/-- 256-bit extraction pass computing four 64-bit `VPSADBW` partial sums for per-lane target
characters `chars : Fin 4 → DNA` (`main.tex:186-191`). -/
def extractPartialSums256 (w : BitVec 256) (chars : Fin 4 → DNA) : BitVec 256 :=
  let loShifted := vpsrlvq256 (lookupLo256 w) (fun q ↦ (chars q).shiftAmt)
  let hiShifted := vpsrlvq256 (lookupHi256 w) (fun q ↦ (chars q).shiftAmt)
  vpsadbw256 (loShifted ||| maskFC256) ((~~~ maskFC256) &&& hiShifted)

private theorem getLane64_and (x y : BitVec 256) (q : Fin 4) :
    getLane64 (x &&& y) q = getLane64 x q &&& getLane64 y q := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp [getLane64, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hm]

private theorem getLane64_or (x y : BitVec 256) (q : Fin 4) :
    getLane64 (x ||| y) q = getLane64 x q ||| getLane64 y q := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  simp [getLane64, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, hm]

private theorem getLane64_not (x : BitVec 256) (q : Fin 4) :
    getLane64 (~~~ x) q = ~~~ (getLane64 x q) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  have hlt : 64 * q.val + m < 256 := by omega
  simp [getLane64, BitVec.getLsbD_ushiftRight, hm, hlt]

/-- Per-lane specification of 256-bit extraction (`main.tex:187-188`): for any 256-bit BWT block
`w` and any 4-lane character assignment `chars : Fin 4 → DNA`, lane `q` of
`extractPartialSums256 w chars` equals `2040 - laneCount64 (getLane64 w q) (chars q)`. -/
theorem extractPartialSums256_lane_eq (w : BitVec 256) (chars : Fin 4 → DNA) (q : Fin 4) :
    getLane64 (extractPartialSums256 w chars) q =
      BitVec.ofNat 64 (2040 - laneCount64 (getLane64 w q) (chars q)) := by
  unfold extractPartialSums256 vpsadbw256
  dsimp only
  rw [getLane64_ofLanes64, getLane64_or, getLane64_and, getLane64_not]
  unfold lookupLo256 lookupHi256 vpsrlvq256 vpshufb256 maskFC256 mask0F256
  simp only [getLane64_ofLanes64, getLane64_and]
  have h := extractPartialSums64_eq (getLane64 w q) (chars q)
  unfold extractPartialSums64 extractLo64 extractHi64 lookupLo64 lookupHi64 splitLo64 splitHi64 at h
  exact h

/-- Horizontal sum of the four 64-bit lanes of a 256-bit SIMD register (`main.tex:188`). -/
def horizSum256 (v : BitVec 256) : BitVec 64 :=
  getLane64 v 0 + getLane64 v 1 + getLane64 v 2 + getLane64 v 3

/-- Single-character horizontal sum identity (`main.tex:188`): summing the four lanes of
`extractPartialSums256 w (fun _ ↦ X)` yields `8160 - blockCount256 w X`. -/
theorem horizSum256_singleChar_eq (w : BitVec 256) (X : DNA) :
    horizSum256 (extractPartialSums256 w (fun _ ↦ X)) =
      BitVec.ofNat 64 (8160 - blockCount256 w X) := by
  unfold horizSum256
  simp only [extractPartialSums256_lane_eq, ← BitVec.ofNat_add]
  congr 1
  rw [blockCount256_eq_sum_laneCount64, Fin.sum_univ_four]
  have h0 := laneCount64_le_32 (getLane64 w 0) X
  have h1 := laneCount64_le_32 (getLane64 w 1) X
  have h2 := laneCount64_le_32 (getLane64 w 2) X
  have h3 := laneCount64_le_32 (getLane64 w 3) X
  omega

/-- Combined final-subtraction constant (`main.tex:143, 188`, Appendix line 344):
`8160 - (127 - k) = 8033 + k` for `A` (compensating for `127 - k` zero-masked `A`s) and
`8160` for `C, G, T`. -/
def correctionBase (k : Fin 128) (X : DNA) : ℕ :=
  if X = DNA.A then 8033 + k.val else 8160

theorem correctionBase_le (k : Fin 128) (X : DNA) : correctionBase k X ≤ 8160 := by
  unfold correctionBase
  have := k.isLt
  split_ifs <;> omega

theorem correctionBase_sub_masked (k : Fin 128) (X : DNA) {c : ℕ} (hc : c ≤ 128) :
    8160 - (c + if X = DNA.A then 127 - k.val else 0) ≤ correctionBase k X ∧
    correctionBase k X - (8160 - (c + if X = DNA.A then 127 - k.val else 0)) = c := by
  unfold correctionBase
  have := k.isLt
  split_ifs <;> omega

/-- Single-character vectorized prefix `Occ` on a 256-bit block (`main.tex:143, 188`). -/
def vectorizedPrefixOccSingle (w : BitVec 256) (X : DNA) (k : Fin 128) : BitVec 64 :=
  BitVec.ofNat 64 (correctionBase k X) -
    horizSum256 (extractPartialSums256 (maskPrefix256 w k) (fun _ ↦ X))

/-- Combined subtraction and extra-`A` correction theorem (`main.tex:143, 188`):
`vectorizedPrefixOccSingle w X k` recovers `prefixCount256 w X k` exactly for every `w`, `X`,
and `k : Fin 128`. -/
theorem vectorizedPrefixOccSingle_eq (w : BitVec 256) (X : DNA) (k : Fin 128) :
    vectorizedPrefixOccSingle w X k = BitVec.ofNat 64 (prefixCount256 w X k) := by
  unfold vectorizedPrefixOccSingle
  rw [horizSum256_singleChar_eq, blockCount256_maskPrefix256]
  have ⟨hle, hsub⟩ := correctionBase_sub_masked k X (prefixCount256_le_128 w X k)
  have hlt1 : correctionBase k X < 2 ^ 64 := lt_of_le_of_lt (correctionBase_le k X) (by decide)
  have hlt2 : 8160 - (prefixCount256 w X k + if X = DNA.A then 127 - k.val else 0) < 2 ^ 64 :=
    lt_of_le_of_lt hle hlt1
  have hbv : BitVec.ofNat 64 (correctionBase k X) -
      BitVec.ofNat 64 (8160 - (prefixCount256 w X k + if X = DNA.A then 127 - k.val else 0)) =
      BitVec.ofNat 64 (correctionBase k X -
        (8160 - (prefixCount256 w X k + if X = DNA.A then 127 - k.val else 0))) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt1)]
    have hwrap :
        2 ^ 64 - (8160 - (prefixCount256 w X k + if X = DNA.A then 127 - k.val else 0)) +
          correctionBase k X =
        2 ^ 64 + (correctionBase k X -
          (8160 - (prefixCount256 w X k + if X = DNA.A then 127 - k.val else 0))) := by omega
    rw [hwrap, Nat.add_mod_left, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt1)]
  rw [hbv, hsub]

/-! ### Bit-for-Bit Verification of Figure 2 (`fig:example`, `main.tex:145-177`) -/

/-- The 32-character BWT substring `"ccacttgcgaaatttacaaggtttattaggtt"` from Figure 2
(`main.tex:149`). -/
def figExampleString : Fin 32 → DNA :=
  let list : List DNA :=
    [DNA.C, DNA.C, DNA.A, DNA.C, DNA.T, DNA.T, DNA.G, DNA.C,
     DNA.G, DNA.A, DNA.A, DNA.A, DNA.T, DNA.T, DNA.T, DNA.A,
     DNA.C, DNA.A, DNA.A, DNA.G, DNA.G, DNA.T, DNA.T, DNA.T,
     DNA.A, DNA.T, DNA.T, DNA.A, DNA.G, DNA.G, DNA.T, DNA.T]
  fun i ↦ list.getD i.val DNA.A

/-- Bit-for-bit verification of all 11 register nodes `A` through `K` in Figure 2
(`fig:example`, `main.tex:149-160`) when counting `'g'` (`DNA.G`) in
`"ccacttgcgaaatttacaaggtttattaggtt"`. -/
theorem figExample_verified :
    let nodeA := packBlock64 figExampleString
    let nodeB := splitLo64 nodeA
    let nodeC := splitHi64 nodeA
    let nodeD := lookupLo64 nodeA
    let nodeE := lookupHi64 nodeA
    let nodeF := nodeD >>> DNA.G.shiftAmt
    let nodeG := nodeE >>> DNA.G.shiftAmt
    let nodeH := extractLo64 nodeA DNA.G
    let nodeI := extractHi64 nodeA DNA.G
    let nodeJ := extractPartialSums64 nodeA DNA.G
    let nodeK := BitVec.ofNat 64 2040 - nodeJ
    nodeA = 0xfa3cfe813f026f45#64 ∧
    nodeB = 0x0a0c0e010f020f05#64 ∧
    nodeC = 0x0f030f0803000604#64 ∧
    nodeD = 0xdfbeaffa7fee7ff7#64 ∧
    nodeE = 0x8041801141021405#64 ∧
    nodeF = 0x0dfbeaffa7fee7ff#64 ∧
    nodeG = 0x0804180114102140#64 ∧
    nodeH = 0xfdfffefffffeffff#64 ∧
    nodeI = 0x0000000100000100#64 ∧
    nodeJ = 0x00000000000007f2#64 ∧
    nodeK = 0x0000000000000006#64 ∧
    laneCount64 nodeA DNA.G = 6 := by
  decide

/-- Formalization Note counterexample for the swapped TikZ edge labels in Figure 2
(`main.tex:169-170`): Figure 2 labels `(F) → (H)` with `vpandnot` and `(G) → (I)` with `vpor`,
whereas the prose (`main.tex:186`), hex nodes `H = 0xfdfffefffffeffff` and
`I = 0x0000000100000100`, and Appendix assembly (`main.tex:334, 339`) apply `vpor` (`||| maskFC64`)
to `F` (`OccLo`) and `vpandnot` (`~~~maskFC64 &&& ·`) to `G` (`OccHi`). Literally applying
`vpandnot` to `F` or `vpor` to `G` disagrees with nodes `H` and `I`. -/
theorem figExample_edgeLabel_swap_counterexample :
    let nodeF : BitVec 64 := 0x0dfbeaffa7fee7ff#64
    let nodeG : BitVec 64 := 0x0804180114102140#64
    let nodeH : BitVec 64 := 0xfdfffefffffeffff#64
    let nodeI : BitVec 64 := 0x0000000100000100#64
    ((~~~ maskFC64) &&& nodeF ≠ nodeH) ∧
    (nodeG ||| maskFC64 ≠ nodeI) ∧
    (nodeF ||| maskFC64 = nodeH) ∧
    ((~~~ maskFC64) &&& nodeG = nodeI) := by
  decide

end Papers.arxiv_1811_06127
