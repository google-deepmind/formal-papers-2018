module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed M. Alani, "IoT Lotto: Utilizing
   IoT Devices in Brute-Force Attacks", arXiv:1812.03314, https://arxiv.org/abs/1812.03314.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Key Space Partitioning and Key Arbitration for IoT Lotto

Formalization of the key-space model, Key Distribution Arbiter (KDA) exclusive partitioning,
Key Arbitration Agent (KAA) sequential self-key-generation, concrete `u = 4, n = 4` example,
and memory/communication reduction from Sections 2, 4, 4.1, and 5 of Mohammed M. Alani,
*IoT Lotto: Utilizing IoT Devices in Brute-Force Attacks* (`arXiv:1812.03314`,
`main.tex`, lines 85–90, 100–127, 135).

## Main definitions

- `Papers.arxiv_1812_03314.keySpaceFinset`: the finite set of all `2 ^ u` bit-vector keys of
  length `u` (`main.tex:110`).
- `Papers.arxiv_1812_03314.KeyRange`: a nonempty contiguous range `[first, last]` of `u`-bit keys
  assigned by the KDA to an IoT device (`main.tex:119-120`).
- `Papers.arxiv_1812_03314.KeyRange.size`: number of keys in a range (`last - first + 1`).
- `Papers.arxiv_1812_03314.KeyRange.keyFinset`: the finite set of `u`-bit keys in the range.
- `Papers.arxiv_1812_03314.KeyRange.generateKeys`: iterative self-key-generation starting from
  `first` and repeatedly adding `1#u` until reaching `last` (`main.tex:120, 129`).
- `Papers.arxiv_1812_03314.ExclusivePartition`: pairwise disjointness and full coverage of all
  `2 ^ u` keys across `n` IoT devices (`main.tex:104, 110-111, 119`).
- `Papers.arxiv_1812_03314.balancedPartition`: canonical KDA range assignment for any
  `1 ≤ n ≤ 2 ^ u`, yielding exact sub-space size `2 ^ u / n` whenever `n ∣ 2 ^ u` and balanced
  sizes `{⌊2 ^ u / n⌋, ⌈2 ^ u / n⌉}` in general (`main.tex:111, 120, 136`).
- `Papers.arxiv_1812_03314.explicitTransferBits` and
  `Papers.arxiv_1812_03314.rangeTransferBits`: bit costs of explicit key-list transfer versus
  `(first, last)` range arbitration (`main.tex:120, 127, 135`).

## Main results

- `Papers.arxiv_1812_03314.keySpace_card_bitString` and `keySpace_card_bitVec`: a `u`-bit
  symmetric cipher has exact key-space cardinality `2 ^ u` (`main.tex:88, 110`).
- `Papers.arxiv_1812_03314.KeyRange.toFinset_generateKeys`, `KeyRange.nodup_generateKeys`,
  and `KeyRange.length_generateKeys`: incrementing by `1#u` from `first` to `last` enumerates
  every key in `keyFinset` without duplicates or wrap-around (`main.tex:120`).
- `Papers.arxiv_1812_03314.balancedPartition_exclusive`, `balancedPartition_size_eq_of_dvd`,
  and `balancedPartition_size_bounds`: `balancedPartition` gives an exclusive, exhaustive KDA
  partition of size `2 ^ u / n` (exact when `n ∣ 2 ^ u`, balanced in general).
- `Papers.arxiv_1812_03314.example_u4_n4_device0`, `example_u4_n4_device1`, and
  `example_u4_n4_sizes`: verification of the worked `u = 4, n = 4` example (`main.tex:120`).
- `Papers.arxiv_1812_03314.balancedPartition_memory_reduction`: transferring `(first, last)`
  strictly reduces KDA–KAA communication and device memory whenever `u > 0` and `3 * n ≤ 2 ^ u`
  (`main.tex:127, 135`).
-/

public section

namespace Papers.arxiv_1812_03314

open Cslib

/-- A `u`-bit symmetric key space modeled as `Cslib.BitString u` has exact cardinality `2 ^ u`
(`main.tex:88, 110`). -/
theorem keySpace_card_bitString (u : ℕ) : Fintype.card (BitString u) = 2 ^ u :=
  BitString.card

/-- The `BitVec u` representation of the `u`-bit key space has exact cardinality `2 ^ u`
(`main.tex:110, 120`). -/
theorem keySpace_card_bitVec (u : ℕ) : Nat.card (BitVec u) = 2 ^ u := by
  rw [← Nat.card_congr (BitString.equivBitVec (w := u)), Nat.card_eq_fintype_card, BitString.card]

/-- The finite set of all `u`-bit keys `BitVec u`, obtained from `Cslib.BitString u` via
`Cslib.BitString.equivBitVec`. -/
def keySpaceFinset (u : ℕ) : Finset (BitVec u) :=
  (Finset.univ : Finset (BitString u)).map BitString.equivBitVec.toEmbedding

/-- Every `u`-bit key belongs to `keySpaceFinset u`. -/
@[simp]
theorem mem_keySpaceFinset {u : ℕ} (k : BitVec u) : k ∈ keySpaceFinset u := by
  unfold keySpaceFinset
  rw [Finset.mem_map]
  exact ⟨BitString.equivBitVec.symm k, Finset.mem_univ _, BitString.equivBitVec.apply_symm_apply k⟩

/-- The finite set of all `u`-bit keys has cardinality `2 ^ u` (`main.tex:110`). -/
theorem card_keySpaceFinset (u : ℕ) : (keySpaceFinset u).card = 2 ^ u := by
  unfold keySpaceFinset
  rw [Finset.card_map, Finset.card_univ, BitString.card]

/-- A nonempty contiguous key range `[first, last]` of `u`-bit keys assigned by the Key
Distribution Arbiter (KDA) to a single IoT device (`main.tex:119-120`). -/
@[ext]
structure KeyRange (u : ℕ) where
  /-- The first (lowest-valued) key in the device's assigned search space. -/
  first : BitVec u
  /-- The last (highest-valued) key in the device's assigned search space. -/
  last : BitVec u
  /-- The starting key does not exceed the ending key in unsigned binary order. -/
  first_le_last : first.toNat ≤ last.toNat

namespace KeyRange

variable {u : ℕ}

/-- The number of keys contained in the contiguous range `[first, last]`. -/
def size (r : KeyRange u) : ℕ :=
  r.last.toNat - r.first.toNat + 1

/-- Formula for `r.size` in terms of the unsigned endpoints `r.first` and `r.last`. -/
theorem size_eq_sub_add_one (r : KeyRange u) :
    r.size = r.last.toNat - r.first.toNat + 1 := by
  rfl

/-- Every valid key range contains at least one key. -/
theorem size_pos (r : KeyRange u) : 0 < r.size := by
  unfold size
  omega

/-- Every key range has size at most `2 ^ u`. -/
theorem size_le_two_pow (r : KeyRange u) : r.size ≤ 2 ^ u := by
  unfold size
  have hlast : r.last.toNat < 2 ^ u := r.last.isLt
  omega

/-- The finite set of `u`-bit keys belonging to the contiguous range `[first, last]`. -/
def keyFinset (r : KeyRange u) : Finset (BitVec u) :=
  (Finset.Icc r.first.toNat r.last.toNat).image (BitVec.ofNat u)

/-- Characterization of membership in `r.keyFinset`. -/
theorem mem_keyFinset_iff (r : KeyRange u) (k : BitVec u) :
    k ∈ r.keyFinset ↔ r.first.toNat ≤ k.toNat ∧ k.toNat ≤ r.last.toNat := by
  unfold keyFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    have hlt : m < 2 ^ u := lt_of_le_of_lt hm.2 r.last.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hm
  · rintro ⟨h1, h2⟩
    refine ⟨k.toNat, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k.isLt]

/-- The first key belongs to `r.keyFinset`. -/
theorem first_mem_keyFinset (r : KeyRange u) : r.first ∈ r.keyFinset := by
  rw [mem_keyFinset_iff]
  exact ⟨le_rfl, r.first_le_last⟩

/-- The last key belongs to `r.keyFinset`. -/
theorem last_mem_keyFinset (r : KeyRange u) : r.last ∈ r.keyFinset := by
  rw [mem_keyFinset_iff]
  exact ⟨r.first_le_last, le_rfl⟩

/-- The cardinality of `r.keyFinset` equals `r.size = r.last.toNat - r.first.toNat + 1`. -/
theorem card_keyFinset (r : KeyRange u) : r.keyFinset.card = r.size := by
  unfold keyFinset
  have hinj : Set.InjOn (BitVec.ofNat u) (Finset.Icc r.first.toNat r.last.toNat) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hval := congrArg BitVec.toNat hab
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_le_of_lt ha.2 r.last.isLt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt hb.2 r.last.isLt)] at hval
    exact hval
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  unfold size
  have hle := r.first_le_last
  omega

/-- Sequential key generator starting at `curr` and stepping by `1#u` for `steps` increments
(`main.tex:120, 129`). -/
def generateFrom (curr : BitVec u) : ℕ → List (BitVec u)
  | 0 => [curr]
  | steps + 1 => curr :: generateFrom (curr + 1#u) steps

/-- Equation lemma for `generateFrom` at `0`. -/
@[simp]
theorem generateFrom_zero (curr : BitVec u) : generateFrom curr 0 = [curr] := by
  rfl

/-- Equation lemma for `generateFrom` at `steps + 1`. -/
@[simp]
theorem generateFrom_succ (curr : BitVec u) (steps : ℕ) :
    generateFrom curr (steps + 1) = curr :: generateFrom (curr + 1#u) steps := by
  rfl

/-- `generateFrom curr steps` always produces a list of length `steps + 1`. -/
@[simp]
theorem length_generateFrom (curr : BitVec u) (steps : ℕ) :
    (generateFrom curr steps).length = steps + 1 := by
  induction steps generalizing curr with
  | zero => rfl
  | succ s ih => simp [ih]

/-- Without overflow (`curr.toNat + steps < 2 ^ u`), the `j`-th key generated by `generateFrom`
has exact unsigned integer value `curr.toNat + j`. -/
theorem toNat_getElem_generateFrom {curr : BitVec u} {steps : ℕ}
    (hbound : curr.toNat + steps < 2 ^ u) (j : ℕ)
    (hj : j < (generateFrom curr steps).length) :
    ((generateFrom curr steps)[j]'hj).toNat = curr.toNat + j := by
  induction steps generalizing curr j with
  | zero =>
    have hj0 : j = 0 := by
      simp only [length_generateFrom] at hj
      omega
    subst hj0
    simp
  | succ s ih =>
    cases j with
    | zero => simp
    | succ j' =>
      have h1lt : 1 < 2 ^ u := by omega
      have hnext : (curr + 1#u).toNat = curr.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt (by omega)]
      have hbound' : (curr + 1#u).toNat + s < 2 ^ u := by omega
      have hj' : j' < (generateFrom (curr + 1#u) s).length := by
        simp only [length_generateFrom] at hj ⊢
        omega
      have hstep := ih hbound' j' hj'
      simp only [generateFrom_succ, List.getElem_cons_succ]
      omega

/-- Self-key-generation performed by the KAA: starting from `r.first`, repeatedly add `1#u`
until reaching `r.last` (`main.tex:120, 129`). -/
def generateKeys (r : KeyRange u) : List (BitVec u) :=
  generateFrom r.first (r.last.toNat - r.first.toNat)

/-- Expresses `r.generateKeys` directly via `generateFrom`. -/
theorem generateKeys_eq_generateFrom (r : KeyRange u) :
    r.generateKeys = generateFrom r.first (r.last.toNat - r.first.toNat) := by
  rfl

/-- `r.generateKeys` emits exactly `r.size` keys. -/
theorem length_generateKeys (r : KeyRange u) : r.generateKeys.length = r.size := by
  unfold generateKeys size
  exact length_generateFrom r.first (r.last.toNat - r.first.toNat)

/-- `r.generateKeys` is nonempty. -/
theorem generateKeys_ne_nil (r : KeyRange u) : r.generateKeys ≠ [] := by
  intro h
  have hlen := r.length_generateKeys
  rw [h, List.length_nil] at hlen
  have hpos := r.size_pos
  omega

/-- The `j`-th key produced by `r.generateKeys` has exact integer value `r.first.toNat + j`. -/
theorem toNat_getElem_generateKeys (r : KeyRange u) (j : ℕ)
    (hj : j < r.generateKeys.length) :
    (r.generateKeys[j]'hj).toNat = r.first.toNat + j := by
  have hbound : r.first.toNat + (r.last.toNat - r.first.toNat) < 2 ^ u := by
    have hle := r.first_le_last
    have hlt := r.last.isLt
    omega
  exact toNat_getElem_generateFrom hbound j hj

/-- The first generated key is `r.first`. -/
theorem head_generateKeys (r : KeyRange u) :
    r.generateKeys.head r.generateKeys_ne_nil = r.first := by
  apply BitVec.eq_of_toNat_eq
  rw [List.head_eq_getElem_zero]
  simpa using r.toNat_getElem_generateKeys 0 (by rw [r.length_generateKeys]; exact r.size_pos)

/-- The last generated key is `r.last`. -/
theorem getLast_generateKeys (r : KeyRange u) :
    r.generateKeys.getLast r.generateKeys_ne_nil = r.last := by
  apply BitVec.eq_of_toNat_eq
  rw [List.getLast_eq_getElem]
  have hval := r.toNat_getElem_generateKeys (r.generateKeys.length - 1) (by
    have hpos : 0 < r.generateKeys.length := by rw [r.length_generateKeys]; exact r.size_pos
    omega)
  rw [hval, r.length_generateKeys]
  unfold size
  have hle := r.first_le_last
  omega

/-- `r.generateKeys` contains no duplicate keys. -/
theorem nodup_generateKeys (r : KeyRange u) : r.generateKeys.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hval := congrArg BitVec.toNat hij
  rw [r.toNat_getElem_generateKeys i.val i.isLt,
    r.toNat_getElem_generateKeys j.val j.isLt] at hval
  exact Fin.ext (by omega)

/-- A key `k` appears in `r.generateKeys` if and only if it belongs to `r.keyFinset`. -/
theorem mem_generateKeys_iff (r : KeyRange u) (k : BitVec u) :
    k ∈ r.generateKeys ↔ k ∈ r.keyFinset := by
  rw [List.mem_iff_getElem, mem_keyFinset_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [r.toNat_getElem_generateKeys j hj]
    rw [r.length_generateKeys] at hj
    unfold size at hj
    have hle := r.first_le_last
    omega
  · rintro ⟨h1, h2⟩
    have hj : k.toNat - r.first.toNat < r.generateKeys.length := by
      rw [r.length_generateKeys]
      unfold size
      omega
    refine ⟨k.toNat - r.first.toNat, hj, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [r.toNat_getElem_generateKeys _ hj]
    omega

/-- The set of keys produced by self-key-generation equals `r.keyFinset` (`main.tex:120`). -/
theorem toFinset_generateKeys (r : KeyRange u) : r.generateKeys.toFinset = r.keyFinset := by
  ext k
  rw [List.mem_toFinset, mem_generateKeys_iff]

end KeyRange

/-- A KDA key-space assignment `P : Fin n → KeyRange u` is an exclusive partition if distinct IoT
devices receive disjoint key ranges and every `u`-bit key is assigned to some device
(`main.tex:104, 110-111, 119`). -/
structure ExclusivePartition (u n : ℕ) (P : Fin n → KeyRange u) : Prop where
  /-- Distinct IoT devices are assigned disjoint key ranges. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (P i).keyFinset (P j).keyFinset
  /-- Every `u`-bit key belongs to at least one device's assigned range. -/
  exhaustive : ∀ k : BitVec u, ∃ i : Fin n, k ∈ (P i).keyFinset

namespace ExclusivePartition

variable {u n : ℕ} {P : Fin n → KeyRange u}

/-- Any exclusive partition of the nonempty `2 ^ u` key space requires at least one IoT device. -/
theorem pos_devices (hP : ExclusivePartition u n P) : 0 < n := by
  obtain ⟨i, _⟩ := hP.exhaustive 0#u
  exact Nat.pos_of_ne_zero (Fin.pos i).ne'

/-- In an exclusive partition, every `u`-bit key belongs to a unique IoT device's range. -/
theorem existsUnique_owner (hP : ExclusivePartition u n P) (k : BitVec u) :
    ∃! i : Fin n, k ∈ (P i).keyFinset := by
  obtain ⟨i, hi⟩ := hP.exhaustive k
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Finset.disjoint_left.mp (hP.pairwise_disjoint hji) hj hi

/-- The union of all devices' key ranges in an exclusive partition is the full `2 ^ u` key space. -/
theorem biUnion_keyFinset (hP : ExclusivePartition u n P) :
    Finset.univ.biUnion (fun i ↦ (P i).keyFinset) = keySpaceFinset u := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_keySpaceFinset, iff_true]
  exact hP.exhaustive k

/-- The sizes of all devices' ranges in an exclusive partition sum to `2 ^ u` (`main.tex:110`). -/
theorem sum_size (hP : ExclusivePartition u n P) :
    ∑ i : Fin n, (P i).size = 2 ^ u := by
  have hcard : (Finset.univ.biUnion fun i ↦ (P i).keyFinset).card =
      ∑ i : Fin n, (P i).keyFinset.card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hP.pairwise_disjoint hij
  rw [hP.biUnion_keyFinset, card_keySpaceFinset] at hcard
  have hsizes : ∑ i : Fin n, (P i).keyFinset.card = ∑ i : Fin n, (P i).size :=
    Finset.sum_congr rfl fun i _ ↦ (P i).card_keyFinset
  omega

/-- The average per-device key-space size across the `n` devices in any exclusive partition is
exactly `2 ^ u / n` (`main.tex:111, 136`). -/
theorem avg_size (hP : ExclusivePartition u n P) :
    (∑ i : Fin n, ((P i).size : ℝ)) / (n : ℝ) = (2 ^ u : ℝ) / (n : ℝ) := by
  have hsum : (∑ i : Fin n, ((P i).size : ℝ)) = (2 ^ u : ℝ) := by
    exact_mod_cast hP.sum_size
  rw [hsum]

/-- If every device receives the same sub-space size `m`, then `n * m = 2 ^ u` and
`m = 2 ^ u / n` (`main.tex:111`). -/
theorem uniform_size_eq_div (hP : ExclusivePartition u n P) {m : ℕ}
    (hunif : ∀ i : Fin n, (P i).size = m) : m = 2 ^ u / n := by
  have hsum := hP.sum_size
  simp only [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hmul : n * m = 2 ^ u := hsum
  rw [← hmul, Nat.mul_div_cancel_left m hP.pos_devices]

end ExclusivePartition

/-- Starting key index of device `i` in the balanced KDA partition of `2 ^ u` keys across `n`
devices. -/
def balancedStart (u n i : ℕ) : ℕ :=
  i * (2 ^ u / n) + min i (2 ^ u % n)

/-- Minimum per-device sub-space size `⌊2 ^ u / n⌋` in the balanced KDA partition. -/
def balancedMinSize (u n : ℕ) : ℕ :=
  2 ^ u / n

/-- Formula for `balancedMinSize u n` as natural division `2 ^ u / n`. -/
theorem balancedMinSize_eq_div (u n : ℕ) : balancedMinSize u n = 2 ^ u / n := by
  rfl

/-- Maximum per-device sub-space size `⌈2 ^ u / n⌉ = (2 ^ u + n - 1) / n` in the balanced KDA
partition. -/
def balancedMaxSize (u n : ℕ) : ℕ :=
  (2 ^ u + n - 1) / n

/-- At index `0`, `balancedStart` begins at key `0`. -/
theorem balancedStart_zero (u n : ℕ) : balancedStart u n 0 = 0 := by
  simp [balancedStart]

/-- When `n ∣ 2 ^ u`, `balancedStart u n i` simplifies to `i * (2 ^ u / n)`. -/
theorem balancedStart_of_dvd {u n : ℕ} (hdvd : n ∣ 2 ^ u) (i : ℕ) :
    balancedStart u n i = i * (2 ^ u / n) := by
  unfold balancedStart
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- At index `n` (for `0 < n`), `balancedStart` reaches `2 ^ u`. -/
theorem balancedStart_self (u n : ℕ) (hn : 0 < n) : balancedStart u n n = 2 ^ u := by
  unfold balancedStart
  have hmod : 2 ^ u % n ≤ n := le_of_lt (Nat.mod_lt (2 ^ u) hn)
  rw [min_eq_right hmod, Nat.div_add_mod]

/-- Increment between consecutive balanced start indices. -/
theorem balancedStart_succ (u n i : ℕ) :
    balancedStart u n (i + 1) =
      balancedStart u n i + (2 ^ u / n) + if i < 2 ^ u % n then 1 else 0 := by
  unfold balancedStart
  split_ifs with h
  · have h1 : min (i + 1) (2 ^ u % n) = i + 1 := Nat.min_eq_left h
    have h2 : min i (2 ^ u % n) = i := Nat.min_eq_left (le_of_lt h)
    rw [h1, h2]
    ring
  · have h1 : min (i + 1) (2 ^ u % n) = 2 ^ u % n := Nat.min_eq_right (by omega)
    have h2 : min i (2 ^ u % n) = 2 ^ u % n := Nat.min_eq_right (by omega)
    rw [h1, h2]
    ring

/-- `balancedStart` is strictly increasing whenever `1 ≤ n ≤ 2 ^ u`. -/
theorem balancedStart_lt_succ {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : ℕ) :
    balancedStart u n i < balancedStart u n (i + 1) := by
  rw [balancedStart_succ]
  have hq : 1 ≤ 2 ^ u / n := Nat.div_pos hle hn
  omega

/-- `balancedStart` is monotone in `i`. -/
theorem balancedStart_mono {u n : ℕ} {i j : ℕ} (hij : i ≤ j) :
    balancedStart u n i ≤ balancedStart u n j := by
  unfold balancedStart
  have h1 : i * (2 ^ u / n) ≤ j * (2 ^ u / n) := Nat.mul_le_mul_right _ hij
  have h2 : min i (2 ^ u % n) ≤ min j (2 ^ u % n) := min_le_min_right _ hij
  omega

/-- For `i ≤ n`, `balancedStart u n i ≤ 2 ^ u`. -/
theorem balancedStart_le_two_pow {u n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    balancedStart u n i ≤ 2 ^ u := by
  calc
    balancedStart u n i ≤ balancedStart u n n := balancedStart_mono hi
    _ = 2 ^ u := balancedStart_self u n hn

/-- Canonical KDA balanced contiguous partition of the `u`-bit key space across `n` IoT devices
(`1 ≤ n ≤ 2 ^ u`) (`main.tex:110-111, 119-120, 136`). -/
def balancedPartition (u n : ℕ) (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : Fin n) : KeyRange u where
  first := BitVec.ofNat u (balancedStart u n i.val)
  last := BitVec.ofNat u (balancedStart u n (i.val + 1) - 1)
  first_le_last := by
    have hlt := balancedStart_lt_succ hn hle i.val
    have hle2 : balancedStart u n (i.val + 1) ≤ 2 ^ u :=
      balancedStart_le_two_pow hn i.isLt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Unsigned integer value of the first key assigned to device `i` in `balancedPartition`. -/
theorem toNat_first_balancedPartition {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : Fin n) :
    (balancedPartition u n hn hle i).first.toNat = balancedStart u n i.val := by
  have hlt := balancedStart_lt_succ hn hle i.val
  have hle2 : balancedStart u n (i.val + 1) ≤ 2 ^ u :=
    balancedStart_le_two_pow hn i.isLt
  simp only [balancedPartition, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Unsigned integer value of the last key assigned to device `i` in `balancedPartition`. -/
theorem toNat_last_balancedPartition {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : Fin n) :
    (balancedPartition u n hn hle i).last.toNat = balancedStart u n (i.val + 1) - 1 := by
  have hlt := balancedStart_lt_succ hn hle i.val
  have hle2 : balancedStart u n (i.val + 1) ≤ 2 ^ u :=
    balancedStart_le_two_pow hn i.isLt
  simp only [balancedPartition, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact size of device `i`'s range in `balancedPartition`. -/
theorem size_balancedPartition {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : Fin n) :
    (balancedPartition u n hn hle i).size =
      2 ^ u / n + if i.val < 2 ^ u % n then 1 else 0 := by
  unfold KeyRange.size
  rw [toNat_first_balancedPartition, toNat_last_balancedPartition, balancedStart_succ]
  have hq : 1 ≤ 2 ^ u / n := Nat.div_pos hle hn
  omega

/-- Relation between `balancedMaxSize` and `balancedMinSize` when `0 < n`. -/
theorem balancedMaxSize_eq {u n : ℕ} (hn : 0 < n) :
    balancedMaxSize u n = 2 ^ u / n + if 0 < 2 ^ u % n then 1 else 0 := by
  unfold balancedMaxSize
  have hdiv : 2 ^ u = n * (2 ^ u / n) + 2 ^ u % n := (Nat.div_add_mod (2 ^ u) n).symm
  have hmodlt : 2 ^ u % n < n := Nat.mod_lt (2 ^ u) hn
  split_ifs with h
  · have heq : 2 ^ u + n - 1 = n * (2 ^ u / n + 1) + (2 ^ u % n - 1) := by
      have hmul : n * (2 ^ u / n + 1) = n * (2 ^ u / n) + n := by ring
      omega
    have hzero : (2 ^ u % n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [heq, Nat.mul_add_div hn, hzero, Nat.add_zero]
  · have hmod0 : 2 ^ u % n = 0 := by omega
    have heq : 2 ^ u + n - 1 = n * (2 ^ u / n) + (n - 1) := by omega
    have hzero : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [heq, Nat.mul_add_div hn, hzero, Nat.add_zero]

/-- When `n ∣ 2 ^ u`, every IoT device in `balancedPartition` receives an exclusive search space of
exact size `2 ^ u / n` (`main.tex:111, 120`). -/
theorem balancedPartition_size_eq_of_dvd {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u)
    (hdvd : n ∣ 2 ^ u) (i : Fin n) :
    (balancedPartition u n hn hle i).size = 2 ^ u / n := by
  rw [size_balancedPartition, Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- When `n ∣ 2 ^ u`, `balancedMaxSize u n = balancedMinSize u n = 2 ^ u / n`. -/
theorem balancedMaxSize_eq_div_of_dvd {u n : ℕ} (hn : 0 < n) (hdvd : n ∣ 2 ^ u) :
    balancedMaxSize u n = 2 ^ u / n := by
  rw [balancedMaxSize_eq hn, Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- Every device's sub-space size in `balancedPartition` lies between `balancedMinSize u n` and
`balancedMaxSize u n`, which differ by at most `1` (`main.tex:111, 136`). -/
theorem balancedPartition_size_bounds {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : Fin n) :
    balancedMinSize u n ≤ (balancedPartition u n hn hle i).size ∧
      (balancedPartition u n hn hle i).size ≤ balancedMaxSize u n := by
  rw [size_balancedPartition, balancedMaxSize_eq hn]
  unfold balancedMinSize
  split_ifs <;> omega

/-- Device `0` attains the maximum per-device sub-space size `balancedMaxSize u n`. -/
theorem balancedPartition_zero_size {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) :
    (balancedPartition u n hn hle ⟨0, hn⟩).size = balancedMaxSize u n := by
  rw [size_balancedPartition, balancedMaxSize_eq hn]

/-- `balancedPartition` is an exclusive, exhaustive partition of the `u`-bit key space across all
`n` IoT devices (`main.tex:104, 110-111, 119`). -/
theorem balancedPartition_exclusive {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) :
    ExclusivePartition u n (balancedPartition u n hn hle) where
  pairwise_disjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition,
      toNat_last_balancedPartition] at hki hkj
    have hlti := balancedStart_lt_succ hn hle i.val
    have hltj := balancedStart_lt_succ hn hle j.val
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hm : balancedStart u n (i.val + 1) ≤ balancedStart u n j.val :=
        balancedStart_mono hlt
      omega
    · have hm : balancedStart u n (j.val + 1) ≤ balancedStart u n i.val :=
        balancedStart_mono hgt
      omega
  exhaustive := by
    intro k
    have hklt : k.toNat < balancedStart u n n := by
      rw [balancedStart_self u n hn]
      exact k.isLt
    have haux : ∀ t ≤ n, k.toNat < balancedStart u n t →
        ∃ m < t, balancedStart u n m ≤ k.toNat ∧
          k.toNat < balancedStart u n (m + 1) := by
      intro t
      induction t with
      | zero =>
        intro _ h0
        rw [balancedStart_zero] at h0
        omega
      | succ t' ih =>
        intro ht' hlt'
        by_cases hc : balancedStart u n t' ≤ k.toNat
        · exact ⟨t', Nat.lt_succ_self t', hc, hlt'⟩
        · obtain ⟨m, hmt, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨m, Nat.lt_succ_of_lt hmt, h1, h2⟩
    obtain ⟨m, hmlt, hlo, hhi⟩ := haux n le_rfl hklt
    refine ⟨⟨m, hmlt⟩, ?_⟩
    rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition, toNat_last_balancedPartition]
    have hltm := balancedStart_lt_succ hn hle m
    simp only
    omega

/-- Concrete worked example from Section 4.1 (`main.tex:120`): with `u = 4` and `n = 4`, the first
IoT device receives first key `0000` (`0#4`), last key `0011` (`3#4`), and generates the four keys
`[0#4, 1#4, 2#4, 3#4]`. -/
theorem example_u4_n4_device0 :
    let P := balancedPartition 4 4 (by decide) (by decide)
    (P ⟨0, by decide⟩).first = 0#4 ∧
      (P ⟨0, by decide⟩).last = 3#4 ∧
      (P ⟨0, by decide⟩).generateKeys = [0#4, 1#4, 2#4, 3#4] := by
  decide

/-- Concrete worked example from Section 4.1 (`main.tex:120`): with `u = 4` and `n = 4`, the
second IoT device receives first key `0100` (`4#4`), last key `0111` (`7#4`), and generates the
four keys `[4#4, 5#4, 6#4, 7#4]`. -/
theorem example_u4_n4_device1 :
    let P := balancedPartition 4 4 (by decide) (by decide)
    (P ⟨1, by decide⟩).first = 4#4 ∧
      (P ⟨1, by decide⟩).last = 7#4 ∧
      (P ⟨1, by decide⟩).generateKeys = [4#4, 5#4, 6#4, 7#4] := by
  decide

/-- Concrete worked example from Section 4.1 (`main.tex:120`): with `u = 4` and `n = 4`, all four
IoT devices receive exactly `2 ^ 4 / 4 = 4` keys covering all `16` keys. -/
theorem example_u4_n4_sizes :
    ∀ i : Fin 4, (balancedPartition 4 4 (by decide) (by decide) i).size = 4 := by
  intro i
  exact balancedPartition_size_eq_of_dvd (by decide) (by decide) (by decide) i

/-- Bit cost of transferring or storing `m` explicit `u`-bit keys (`main.tex:120, 127, 135`). -/
def explicitTransferBits (u m : ℕ) : ℕ :=
  m * u

/-- Bit cost of transferring or storing only the `(first, last)` endpoints of a `u`-bit key range
(`main.tex:120, 127, 135`). -/
def rangeTransferBits (u : ℕ) : ℕ :=
  2 * u

/-- Range arbitration strictly reduces KDA–KAA communication and device storage whenever `u > 0`
and the assigned range has more than `2` keys (`main.tex:127, 135`). -/
theorem rangeTransferBits_lt_explicitTransferBits {u m : ℕ} (hu : 0 < u) (hm : 2 < m) :
    rangeTransferBits u < explicitTransferBits u m := by
  unfold rangeTransferBits explicitTransferBits
  exact Nat.mul_lt_mul_of_pos_right hm hu

/-- Every IoT device in `balancedPartition` achieves strictly lower KDA–KAA transfer and key-list
storage cost via `(first, last)` range arbitration whenever `u > 0` and `3 * n ≤ 2 ^ u`
(`main.tex:127, 135`). -/
theorem balancedPartition_memory_reduction {u n : ℕ} (hu : 0 < u) (hn : 0 < n)
    (hcap : 3 * n ≤ 2 ^ u) (i : Fin n) :
    rangeTransferBits u <
      explicitTransferBits u (balancedPartition u n hn (by omega) i).size := by
  apply rangeTransferBits_lt_explicitTransferBits hu
  have hmin : balancedMinSize u n ≤ (balancedPartition u n hn (by omega) i).size :=
    (balancedPartition_size_bounds hn (by omega) i).1
  unfold balancedMinSize at hmin
  have h3 : 3 ≤ 2 ^ u / n := (Nat.le_div_iff_mul_le hn).mpr hcap
  omega

end Papers.arxiv_1812_03314
