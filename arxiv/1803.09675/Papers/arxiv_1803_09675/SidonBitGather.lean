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

public import CslibFrontier.DataStructure.FusionTree.WordRAM.MSB
public import CslibFrontier.DataStructure.FusionTree.WordRAM.Packed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Carry-Horizon Sidon Bit Gathering (`O(1)` Word-RAM)

This module defines the parameters, carry-free spaced circular convolution primitives, state
representation, invariant (`SidonInv`), and Carry-Horizon Pigeonhole extraction theorem
(`gather_testBit`) for deterministic, table-free, zero-axiom `O(1)` worst-case dynamic bit
extraction of up to `B` bit positions `< 2 * w` on a `w`-bit Word RAM (`2 ≤ B`,
`4096 * B ^ 6 ≤ w`).

## Main definitions

* `sidonGuard`, `sidonMod`, `sidonSlotBits`, `sidonLaneWidth`, `sidonCenterBits`,
  `sidonCenterWidth`: explicit `B`-dependent Word-RAM parameters.
* `zmodDiff`, `zmodFar`, `sidonCenter`: cyclic modular distance and cross-term centers.
* `packMask`, `packedNonzeroMask`, `spacedConv`, `spacedFindZero`: `O(1)` Word-RAM carry-free
  circular convolution and zero-lane search built on `Packed.packedDifference` and `MSB.widthMSB`.
* `SidonGatherState`, `SidonGatherState.empty`, `SidonGatherState.gather`, `SidonInv`: dynamic
  bit-gathering state and full Sidon separation invariant.

## Main results

* `packedNonzeroMask_eq`, `spacedConv_eq`, `spacedFindZero_spec`: exact specifications of the
  spaced Word-RAM convolution and zero-lane search primitives.
* `sidonInv_empty`: the empty state satisfies `SidonInv`.
* `gather_testBit`: Carry-Horizon Pigeonhole theorem proving exact bit extraction at every active
  offset without inter-bit carries.
* `packRadix_add_eq`, `packRadix_testBit`: shared radix-packed word addition and bit-access laws.
-/

public section

namespace Papers.arxiv_1803_09675

open scoped BigOperators
open Cslib.BitString
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 1: Parameters, Bitwise Helpers, and Modular Arithmetic -/

/-- Guard-band width `G = 3 * B + 4` strictly exceeding `B + ⌈log₂(B^2 + 1)⌉ + 2`. -/
@[expose] def sidonGuard (B : ℕ) : ℕ := 3 * B + 4

/-- Sidon modulus `M_0 = 96 * B ^ 4 + 1` providing strictly more slots than forbidden residues. -/
@[expose] def sidonMod (B : ℕ) : ℕ := 96 * B ^ 4 + 1

/-- Explicit formula for `sidonMod`. -/
theorem sidonMod_eq (B : ℕ) : sidonMod B = 96 * B ^ 4 + 1 := rfl

/-- Payload bit-width `K = B + 4` per convolution lane (zero carries across `M_0` lanes). -/
@[expose] def sidonSlotBits (B : ℕ) : ℕ := B + 4

/-- Explicit formula for `sidonSlotBits`. -/
theorem sidonSlotBits_eq (B : ℕ) : sidonSlotBits B = B + 4 := rfl

/-- Field width `F = B + 5` (payload + 1 guard bit) for carry-free circular convolution. -/
@[expose] def sidonLaneWidth (B : ℕ) : ℕ := sidonSlotBits B + 1

/-- Explicit formula for `sidonLaneWidth`. -/
theorem sidonLaneWidth_eq (B : ℕ) : sidonLaneWidth B = sidonSlotBits B + 1 := rfl

/-- Payload bit-width `cw = 4 * B + 12` per center-matrix lane (`3 * M_0 < 2 ^ cw`). -/
@[expose] def sidonCenterBits (B : ℕ) : ℕ := 4 * B + 12

/-- Field width `cw + 1 = 4 * B + 13` for the `B × B` parallel pair-collision matrix. -/
@[expose] def sidonCenterWidth (B : ℕ) : ℕ := sidonCenterBits B + 1

/-- Explicit formula for `sidonCenterWidth`. -/
theorem sidonCenterWidth_eq (B : ℕ) : sidonCenterWidth B = sidonCenterBits B + 1 := rfl

/-- Cyclic forward distance `(a - b) mod M` in `[0, M)`. -/
@[expose] def zmodDiff (M a b : ℕ) : ℕ := (a % M + M - b % M) % M

/-- Explicit formula for `zmodDiff`. -/
theorem zmodDiff_eq (M a b : ℕ) : zmodDiff M a b = (a % M + M - b % M) % M := rfl

/-- Cyclic symmetric distance `min ((a - b) mod M) ((b - a) mod M) > G`. -/
@[expose] def zmodFar (M G a b : ℕ) : Prop :=
  G < zmodDiff M a b ∧ G < zmodDiff M b a

/-- Characterization of `zmodFar`. -/
theorem zmodFar_iff (M G a b : ℕ) :
    zmodFar M G a b ↔ G < zmodDiff M a b ∧ G < zmodDiff M b a := Iff.rfl

/-- Guarded modular center `center(i, j) = (b_i + off_j - off_i) mod M`. -/
@[expose] def sidonCenter (M bi offi offj : ℕ) : ℕ :=
  zmodDiff M (bi + offj) offi

/-- Explicit formula for `sidonCenter`. -/
theorem sidonCenter_eq (M bi offi offj : ℕ) :
    sidonCenter M bi offi offj = zmodDiff M (bi + offj) offi := rfl

theorem sidonMod_pos (B : ℕ) : 0 < sidonMod B := by unfold sidonMod; omega

theorem sidonGuard_lt_mod {B : ℕ} (hB : 2 ≤ B) : 2 * sidonGuard B + 1 < sidonMod B := by
  unfold sidonGuard sidonMod
  have h1 : 16 ≤ B ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
  have h2 : B ≤ B ^ 4 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem sidon_conv_fits {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w) :
    2 * sidonMod B * sidonLaneWidth B < w := by
  unfold sidonMod sidonLaneWidth sidonSlotBits
  have hB2 : B ^ 4 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB5 : B ^ 5 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B (by omega)
  have hmul : 2 * (96 * B ^ 4 + 1) * (B + 5) = 192 * B ^ 5 + 960 * B ^ 4 + 2 * B + 10 := by ring
  have hB1 : B ≤ B ^ 4 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [hmul]; omega

theorem sidon_mat_fits {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w) :
    B * (sidonMod B + 1) < w := by
  unfold sidonMod
  have hB5 : B ^ 5 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB1 : B ≤ B ^ 6 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : B * (96 * B ^ 4 + 1 + 1) = 96 * B ^ 5 + 2 * B := by ring
  rw [hmul]; omega

theorem sidon_center_lt_pow (B : ℕ) :
    3 * sidonMod B < 2 ^ sidonCenterBits B := by
  unfold sidonMod sidonCenterBits
  have hB_lt : B < 2 ^ B := Nat.lt_two_pow_self
  have hB4 : B ^ 4 < 2 ^ (4 * B) := by
    calc B ^ 4 < (2 ^ B) ^ 4 := Nat.pow_lt_pow_left hB_lt (by decide)
      _ = 2 ^ (4 * B) := by rw [← pow_mul, Nat.mul_comm]
  have h1 : 1 ≤ 2 ^ (4 * B) := Nat.one_le_two_pow
  have hpow : 2 ^ (4 * B + 12) = 4096 * 2 ^ (4 * B) := by
    rw [pow_add]; norm_num; ring
  rw [hpow]; omega

theorem sidon_pairs_fit {B w : ℕ} (hB : 2 ≤ B) (hw : 4096 * B ^ 6 ≤ w) :
    B * B * sidonCenterWidth B < w := by
  unfold sidonCenterWidth sidonCenterBits
  have hB2 : B ^ 2 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB3 : B ^ 3 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 1 ≤ B ^ 6 := Nat.one_le_pow 6 B (by omega)
  have hmul : B * B * (4 * B + 12 + 1) = 4 * B ^ 3 + 13 * B ^ 2 := by ring
  rw [hmul]; omega

theorem sidon_smear_lt_pow {B : ℕ} (hB : 2 ≤ B) :
    2 * sidonGuard B + 1 < 2 ^ sidonSlotBits B := by
  unfold sidonGuard sidonSlotBits
  have hB_lt : B < 2 ^ B := Nat.lt_two_pow_self
  have hpow : 2 ^ (B + 4) = 16 * 2 ^ B := by rw [pow_add]; norm_num; ring
  have h1 : 4 ≤ 2 ^ B := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  rw [hpow]; omega

theorem geomSum_two (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases ha : a = 0
    · rw [← hsum, ha]; simp
    · by_cases hb : b = 0
      · rw [← hsum, hb]; simp
      · have hbit0 : a % 2 = 0 ∨ b % 2 = 0 := by
          have h0 := congrArg (fun x => x.testBit 0) h
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
          by_cases ha2 : a % 2 = 1 <;> by_cases hb2 : b % 2 = 1 <;> simp_all
        have hdiv : (a / 2) &&& (b / 2) = 0 := by
          refine Nat.eq_of_testBit_eq fun k => ?_
          have hk := congrArg (fun x => x.testBit (k + 1)) h
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
          rw [Nat.testBit_and, Nat.zero_testBit]; exact hk
        have hlt : a / 2 + b / 2 < n := by omega
        have hrec := ih (a / 2 + b / 2) hlt hdiv rfl
        have hlo : (a % 2) + (b % 2) = (a % 2) ||| (b % 2) := by
          rcases hbit0 with h0 | h0 <;> simp [h0]
        have hor : a ||| b = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
          refine Nat.eq_of_testBit_eq fun k => ?_
          cases k with
          | zero =>
            rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
            rcases hbit0 with h0 | h0 <;> simp [h0]
          | succ k =>
            have h1 : (a ||| b).testBit (k + 1) = ((a / 2) ||| (b / 2)).testBit k := by
              rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_or]
            have hlt2 : (a % 2) ||| (b % 2) < 2 := by
              rcases hbit0 with h0 | h0 <;> simp [h0] <;> omega
            have hdiv2 : (2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2))) / 2 =
                (a / 2) ||| (b / 2) := by omega
            rw [h1, Nat.testBit_succ, hdiv2]
        rw [← hsum, hor, ← hrec, ← hlo]; omega

theorem testBit_sum_two_pow (S : Finset ℕ) (t : ℕ) :
    (∑ e ∈ S, 2 ^ e).testBit t = decide (t ∈ S) := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hand : (2 ^ a) &&& (∑ e ∈ s, 2 ^ e) = 0 := by
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow, ih k]
      by_cases hka : a = k
      · subst hka; simp [ha]
      · simp [hka]
    rw [add_eq_or_of_and_eq_zero hand, Nat.testBit_or, Nat.testBit_two_pow, ih t]
    by_cases hta : t = a
    · subst hta; simp
    · have hat : a ≠ t := Ne.symm hta
      simp [hta, hat]

theorem zmodDiff_lt {M a b : ℕ} (hM : 0 < M) : zmodDiff M a b < M :=
  Nat.mod_lt _ hM

theorem zmodDiff_self {M a : ℕ} (hM : 0 < M) : zmodDiff M a a = 0 := by
  unfold zmodDiff
  have : a % M + M - a % M = M := by omega
  rw [this, Nat.mod_self]

theorem zmodDiff_mod_left {M a b : ℕ} : zmodDiff M (a % M) b = zmodDiff M a b := by
  unfold zmodDiff; rw [Nat.mod_mod]

theorem zmodDiff_mod_right {M a b : ℕ} : zmodDiff M a (b % M) = zmodDiff M a b := by
  unfold zmodDiff; rw [Nat.mod_mod]

theorem zmodFar_symm {M G a b : ℕ} (h : zmodFar M G a b) : zmodFar M G b a :=
  ⟨h.2, h.1⟩

private theorem add_mod_left_eq (a b M : ℕ) : (a % M + b) % M = (a + b) % M := by
  simp [Nat.add_mod]

private theorem add_mod_right_eq (a b M : ℕ) : (a + b % M) % M = (a + b) % M := by
  simp [Nat.add_mod]

theorem zmodDiff_eq_of_add_eq {M a b g : ℕ} (hg : g < M) (heq : b + g = a) :
    zmodDiff M a b = g := by
  have hM : 0 < M := by omega
  unfold zmodDiff
  have hmod : a % M = (b % M + g) % M := by rw [← heq, Nat.add_mod, Nat.mod_eq_of_lt hg]
  have hb := Nat.mod_lt b hM
  by_cases hsum : b % M + g < M
  · rw [hmod, Nat.mod_eq_of_lt hsum]
    have : b % M + g + M - b % M = M + g := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hg]
  · have hsub : (b % M + g) % M = b % M + g - M := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ b % M + g), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hsub, show b % M + g - M + M - b % M = g by omega, Nat.mod_eq_of_lt hg]

theorem zmodDiff_eq_sub_iff {M a b d : ℕ} (hM : 0 < M) (hd : d < M) :
    zmodDiff M a b = d ↔ (b + d) % M = a % M := by
  unfold zmodDiff
  have ha := Nat.mod_lt a hM; have hb := Nat.mod_lt b hM
  constructor
  · intro h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
    by_cases hle : b % M ≤ a % M
    · have : (a % M + M - b % M) % M = a % M - b % M := by
        rw [show a % M + M - b % M = M + (a % M - b % M) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [this] at h; rw [← h, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt ha]
    · have : (a % M + M - b % M) % M = a % M + M - b % M := Nat.mod_eq_of_lt (by omega)
      rw [this] at h
      rw [← h, show b % M + (a % M + M - b % M) = M + a % M by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · intro h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd] at h
    by_cases hsum : b % M + d < M
    · rw [Nat.mod_eq_of_lt hsum] at h
      rw [← h, show b % M + d + M - b % M = M + d by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hd]
    · rw [Nat.mod_eq_sub_mod (by omega : M ≤ b % M + d), Nat.mod_eq_of_lt (by omega)] at h
      rw [← h, show b % M + d - M + M - b % M = d by omega, Nat.mod_eq_of_lt hd]

theorem zmodDiff_triangle_le {M c1 c2 b G : ℕ} (hM : 0 < M) (hG : 2 * G < M)
    (h1 : zmodDiff M c1 b ≤ G) (h2 : zmodDiff M c2 b ≤ G) :
    zmodDiff M c1 c2 ≤ G ∨ zmodDiff M c2 c1 ≤ G := by
  set d1 := zmodDiff M c1 b
  set d2 := zmodDiff M c2 b
  have hd1 : d1 < M := zmodDiff_lt hM
  have hd2 : d2 < M := zmodDiff_lt hM
  have heq1 : (b + d1) % M = c1 % M := (zmodDiff_eq_sub_iff hM hd1).mp rfl
  have heq2 : (b + d2) % M = c2 % M := (zmodDiff_eq_sub_iff hM hd2).mp rfl
  by_cases hle : d2 ≤ d1
  · left
    have hdiff_lt : d1 - d2 < M := by omega
    have hsub : zmodDiff M c1 c2 = d1 - d2 := by
      rw [zmodDiff_eq_sub_iff hM hdiff_lt]
      rw [← add_mod_left_eq c2, ← heq2, add_mod_left_eq,
        show b + d2 + (d1 - d2) = b + d1 by omega, heq1]
    omega
  · right
    have hdiff_lt : d2 - d1 < M := by omega
    have hsub : zmodDiff M c2 c1 = d2 - d1 := by
      rw [zmodDiff_eq_sub_iff hM hdiff_lt]
      rw [← add_mod_left_eq c1, ← heq1, add_mod_left_eq,
        show b + d1 + (d2 - d1) = b + d2 by omega, heq2]
    omega

theorem zmodDiff_shift_left {M a b c : ℕ} (hM : 0 < M) :
    zmodDiff M (zmodDiff M a c) b = zmodDiff M a (b + c) := by
  have hd : zmodDiff M (zmodDiff M a c) b < M := zmodDiff_lt hM
  symm
  rw [zmodDiff_eq_sub_iff hM hd]
  have h1 := (zmodDiff_eq_sub_iff hM
    (zmodDiff_lt (M := M) (a := zmodDiff M a c) (b := b) hM)).mp rfl
  have h2 := (zmodDiff_eq_sub_iff hM (zmodDiff_lt (M := M) (a := a) (b := c) hM)).mp rfl
  calc (b + c + zmodDiff M (zmodDiff M a c) b) % M
      = ((b + zmodDiff M (zmodDiff M a c) b) + c) % M := by congr 1; omega
    _ = ((b + zmodDiff M (zmodDiff M a c) b) % M + c) % M := (add_mod_left_eq _ _ _).symm
    _ = (zmodDiff M a c % M + c) % M := by rw [h1]
    _ = (c + zmodDiff M a c) % M := by rw [add_mod_left_eq, Nat.add_comm]
    _ = a % M := h2

theorem zmodDiff_add_cancel {M a b c : ℕ} (hM : 0 < M) :
    zmodDiff M (a + c) (b + c) = zmodDiff M a b := by
  have hd : zmodDiff M a b < M := zmodDiff_lt hM
  rw [zmodDiff_eq_sub_iff hM hd]
  have h1 := (zmodDiff_eq_sub_iff hM hd).mp rfl
  calc (b + c + zmodDiff M a b) % M
      = ((b + zmodDiff M a b) + c) % M := by congr 1; omega
    _ = ((b + zmodDiff M a b) % M + c) % M := (add_mod_left_eq _ _ _).symm
    _ = (a % M + c) % M := by rw [h1]
    _ = (a + c) % M := add_mod_left_eq a c M

theorem zmodDiff_add_sub_comm {M a b c : ℕ} (hM : 0 < M) :
    zmodDiff M (a + b) c = zmodDiff M a (zmodDiff M c b) := by
  have hd : zmodDiff M (a + b) c < M := zmodDiff_lt hM
  symm
  rw [zmodDiff_eq_sub_iff hM hd]
  have h1 := (zmodDiff_eq_sub_iff hM hd).mp rfl
  have h2 := (zmodDiff_eq_sub_iff hM (zmodDiff_lt (M := M) (a := c) (b := b) hM)).mp rfl
  have hmod : (b + (zmodDiff M c b + zmodDiff M (a + b) c)) % M = (b + a) % M := by
    calc (b + (zmodDiff M c b + zmodDiff M (a + b) c)) % M
        = ((b + zmodDiff M c b) + zmodDiff M (a + b) c) % M := by congr 1; omega
      _ = ((b + zmodDiff M c b) % M + zmodDiff M (a + b) c) % M := (add_mod_left_eq _ _ _).symm
      _ = (c % M + zmodDiff M (a + b) c) % M := by rw [h2]
      _ = (c + zmodDiff M (a + b) c) % M := add_mod_left_eq _ _ _
      _ = (a + b) % M := h1
      _ = (b + a) % M := by rw [Nat.add_comm]
  have hdiff0 : zmodDiff M (b + (zmodDiff M c b + zmodDiff M (a + b) c)) (b + a) = 0 := by
    rw [zmodDiff_eq_sub_iff hM hM, Nat.add_zero, hmod]
  rw [Nat.add_comm b, Nat.add_comm b a, zmodDiff_add_cancel hM,
    zmodDiff_eq_sub_iff hM hM, Nat.add_zero] at hdiff0
  exact hdiff0.symm

theorem zmodDiff_neg_add {M a b : ℕ} (hM : 0 < M) :
    (a + (M - b % M) % M) % M = zmodDiff M a b := by
  have hb := Nat.mod_lt b hM
  rw [add_mod_right_eq, ← add_mod_left_eq]
  unfold zmodDiff
  congr 1; omega

/-! ## Section 2: Spaced Carry-Free Word-RAM Circular Convolution -/

/-- Pack an `M`-bit mask `f : ℕ → Bool` into `M` lanes of width `F = K + 1` (each lane holds
`0` or `1` with top guard bit `0`). -/
@[expose] def packMask (M K : ℕ) (f : ℕ → Bool) : ℕ :=
  packRadix (2 ^ (K + 1)) M (fun i => if f i then 1 else 0)

/-- Expansion of `packMask` into `packRadix`. -/
theorem packMask_eq_packRadix (M K : ℕ) (f : ℕ → Bool) :
    packMask M K f = packRadix (2 ^ (K + 1)) M (fun i => if f i then 1 else 0) := rfl

/-- All-false mask packs to `0`. -/
@[simp] theorem packMask_false (M K : ℕ) : packMask M K (fun _ => false) = 0 := by
  unfold packMask; simp [packRadix]

/-- Guarded nonzero-lane detector using `Cslib.DataStructure.FusionTree.WordRAM.packedDifference`:
bit `K + (K + 1) * i` is `1` iff lane `i` is nonzero (assuming every lane `< 2 ^ K`). -/
@[expose] def packedNonzeroMask (M K X : ℕ) : ℕ :=
  let ones := queryMultiplier K M
  let guards := 2 ^ K * ones
  (((X ||| guards) - ones) &&& guards) >>> K

/-- Exact Word-RAM carry-free circular convolution of two packed `M`-lane words
(`2 * M * (K + 1) < w`): computes `P = X * Y`, folds the high `M` lanes onto the low `M` lanes
by `+`, and detects nonzero lanes via `packedNonzeroMask` (`Packed.packedDifference`, `q = 1`). -/
@[expose] def spacedConv (M K X Y : ℕ) : ℕ :=
  let shift := M * (K + 1)
  let prod := X * Y
  let folded := (prod &&& (2 ^ shift - 1)) + (prod >>> shift)
  packedNonzeroMask M K folded

/-- Given a packed `M`-lane `0/1` mask `F` with at least one zero lane, locate a zero lane index
`< M` in `O(1)` Word-RAM ops via `MSB.widthMSB`. -/
@[expose] def spacedFindZero (w M K F : ℕ) : ℕ :=
  let ones := queryMultiplier K M
  let avail := ones ^^^ F
  MSB.widthMSB w avail / (K + 1)

theorem packRadix_add_eq {b n : ℕ} (f g : ℕ → ℕ) :
    packRadix b n f + packRadix b n g = packRadix b n (fun i => f i + g i) := by
  simp only [packRadix, ← Finset.sum_add_distrib, ← add_mul]

theorem packRadix_testBit {e n i j : ℕ} (a : ℕ → ℕ) (ha : ∀ k < n, a k < 2 ^ e)
    (hi : i < n) (hj : j < e) :
    (packRadix (2 ^ e) n a).testBit (j + e * i) = (a i).testBit j := by
  have hf := congrArg (fun x : ℕ => x.testBit j) (packRadix_field (Nat.two_pow_pos e) a ha hi)
  simpa only [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    decide_eq_true hj, Bool.true_and] using hf

theorem packMask_lt {M K : ℕ} (f : ℕ → Bool) :
    packMask M K f < 2 ^ ((K + 1) * M) := by
  unfold packMask
  rw [pow_mul]
  refine packRadix_lt _ fun _ _ => ?_
  split_ifs
  · exact Nat.one_lt_two_pow (by omega)
  · exact Nat.two_pow_pos _

theorem packMask_testBit {M K : ℕ} (f : ℕ → Bool) (k : ℕ) :
    (packMask M K f).testBit k =
      if k < (K + 1) * M ∧ k % (K + 1) = 0 then f (k / (K + 1)) else false := by
  by_cases hk : k < (K + 1) * M
  · have hq : k / (K + 1) < M :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (by rw [Nat.mul_comm]; exact hk)
    have hr : k % (K + 1) < K + 1 := Nat.mod_lt k (Nat.succ_pos K)
    have hdm : k % (K + 1) + (K + 1) * (k / (K + 1)) = k := by
      have := Nat.div_add_mod k (K + 1); omega
    rw [← hdm, packMask, packRadix_testBit _ (fun _ _ => by
      split_ifs <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos _]) hq hr, hdm]
    by_cases hz : k % (K + 1) = 0
    · simp only [hk, hz, and_self, ↓reduceIte]
      cases hfv : f (k / (K + 1)) <;> simp
    · simp only [hk, hz, and_false, ↓reduceIte]
      split_ifs
      · exact Nat.testBit_lt_two_pow (by
          calc 1 = 2 ^ 0 := rfl
            _ < 2 ^ (k % (K + 1)) := Nat.pow_lt_pow_right (by decide) (by omega))
      · simp
  · simp only [hk, false_and, ↓reduceIte]
    exact Nat.testBit_lt_two_pow ((packMask_lt f).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem packMask_or {M K : ℕ} (f g : ℕ → Bool) :
    packMask M K f ||| packMask M K g = packMask M K (fun i => f i || g i) := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_or, packMask_testBit, packMask_testBit, packMask_testBit]
  split_ifs <;> simp

theorem packMask_and {M K : ℕ} (f g : ℕ → Bool) :
    packMask M K f &&& packMask M K g = packMask M K (fun i => f i && g i) := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_and, packMask_testBit, packMask_testBit, packMask_testBit]
  split_ifs <;> simp

theorem queryMultiplier_eq_packMask (M K : ℕ) :
    queryMultiplier K M = packMask M K (fun _ => true) := by
  simp [queryMultiplier, packMask]

theorem packMask_xor_ones {M K : ℕ} (f : ℕ → Bool) :
    queryMultiplier K M ^^^ packMask M K f = packMask M K (fun i => !f i) := by
  rw [queryMultiplier_eq_packMask]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_xor, packMask_testBit, packMask_testBit, packMask_testBit]
  split_ifs <;> simp

theorem packMask_congr {M K : ℕ} {f g : ℕ → Bool} (h : ∀ i < M, f i = g i) :
    packMask M K f = packMask M K g := by
  unfold packMask packRadix
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [h i (Finset.mem_range.mp hi)]

theorem packMask_single {M K idx : ℕ} (hidx : idx < M) :
    (1 <<< ((K + 1) * idx)) = packMask M K (fun i => decide (i = idx)) := by
  rw [Nat.shiftLeft_eq, one_mul]
  unfold packMask packRadix
  rw [Finset.sum_eq_single idx]
  · simp [pow_mul]
  · intro i _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr hidx) h

private theorem packedNode_eq_or_guards {K M : ℕ} (s : ℕ → ℕ)
    (hs : ∀ i < M, s i < 2 ^ K) :
    packedNode K M s = packRadix (2 ^ (K + 1)) M s ||| (2 ^ K * queryMultiplier K M) := by
  have hsum : packedNode K M s =
      packRadix (2 ^ (K + 1)) M s + 2 ^ K * queryMultiplier K M := by
    simp only [packedNode, queryMultiplier, packRadix, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  refine add_eq_or_of_and_eq_zero ?_
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_and, Nat.zero_testBit]
  have h1 : packRadix (2 ^ (K + 1)) M s < 2 ^ ((K + 1) * M) := by
    rw [pow_mul]
    exact packRadix_lt _ fun i hi => (hs i hi).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hq_eq : 2 ^ K * queryMultiplier K M = packRadix (2 ^ (K + 1)) M (fun _ => 2 ^ K) := by
    simp only [queryMultiplier, packRadix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  by_cases hk : k < (K + 1) * M
  · have hq : k / (K + 1) < M :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (by rw [Nat.mul_comm]; exact hk)
    have hr : k % (K + 1) < K + 1 := Nat.mod_lt k (Nat.succ_pos K)
    have hdm : k % (K + 1) + (K + 1) * (k / (K + 1)) = k := by
      have := Nat.div_add_mod k (K + 1); omega
    have hbit1 : (packRadix (2 ^ (K + 1)) M s).testBit k =
        (s (k / (K + 1))).testBit (k % (K + 1)) := by
      conv_lhs => rw [← hdm]
      exact packRadix_testBit s
        (fun j hj => (hs j hj).trans (Nat.pow_lt_pow_right (by decide) (by omega))) hq hr
    have hbit2 : (2 ^ K * queryMultiplier K M).testBit k = decide (k % (K + 1) = K) := by
      conv_lhs => rw [hq_eq, ← hdm]
      rw [packRadix_testBit (fun _ => 2 ^ K)
        (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)) hq hr, Nat.testBit_two_pow]
      by_cases h : k % (K + 1) = K
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hbit1, hbit2]
    by_cases hrem : k % (K + 1) = K
    · rw [hrem, Nat.testBit_lt_two_pow (hs _ hq)]; simp
    · simp [hrem]
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega : (K + 1) * M ≤ k)
    rw [Nat.testBit_lt_two_pow (h1.trans_le hp)]; simp

/-- Exact specification of `packedNonzeroMask` via `Packed.packedDifference_guard` (`q = 1`). -/
theorem packedNonzeroMask_eq {M K : ℕ} (hK : 1 ≤ K) (s : ℕ → ℕ)
    (hs : ∀ i < M, s i < 2 ^ K) :
    packedNonzeroMask M K (packRadix (2 ^ (K + 1)) M s) =
      packMask M K (fun i => decide (s i ≠ 0)) := by
  unfold packedNonzeroMask
  dsimp only
  rw [← packedNode_eq_or_guards s hs]
  have h1lt : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  have hpd : packedNode K M s - queryMultiplier K M = packedDifference K M s 1 := by
    simp [packedDifference]
  rw [hpd]
  have hguards_eq : 2 ^ K * queryMultiplier K M = packRadix (2 ^ (K + 1)) M (fun _ => 2 ^ K) := by
    simp only [queryMultiplier, packRadix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hguards_lt : 2 ^ K * queryMultiplier K M < 2 ^ ((K + 1) * M) := by
    rw [hguards_eq, pow_mul]
    exact packRadix_lt _ fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_and, packMask_testBit]
  by_cases hk : k < (K + 1) * M
  · have hq : k / (K + 1) < M :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (by rw [Nat.mul_comm]; exact hk)
    have hr : k % (K + 1) < K + 1 := Nat.mod_lt k (Nat.succ_pos K)
    by_cases hz : k % (K + 1) = 0
    · simp only [hk, hz, and_self, ↓reduceIte]
      have hdm : k % (K + 1) + (K + 1) * (k / (K + 1)) = k := by
        have := Nat.div_add_mod k (K + 1); omega
      have hk_eq : K + k = K + (K + 1) * (k / (K + 1)) := by omega
      rw [hk_eq, packedDifference_guard s hs h1lt hq]
      have hg_true :
          (2 ^ K * queryMultiplier K M).testBit (K + (K + 1) * (k / (K + 1))) = true := by
        rw [hguards_eq, packRadix_testBit (fun _ => 2 ^ K)
          (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)) hq (Nat.lt_succ_self K),
          Nat.testBit_two_pow]
        simp
      rw [hg_true, Bool.and_true]
      by_cases hne : s (k / (K + 1)) ≠ 0 <;>
        simp [hne, show 1 ≤ s (k / (K + 1)) ↔ s (k / (K + 1)) ≠ 0 by omega]
    · simp only [hk, hz, and_false, ↓reduceIte]
      have hg_false : (2 ^ K * queryMultiplier K M).testBit (K + k) = false := by
        by_cases hkk : K + k < (K + 1) * M
        · have hq2 : (K + k) / (K + 1) < M :=
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (by rw [Nat.mul_comm]; exact hkk)
          have hr2 : (K + k) % (K + 1) < K + 1 := Nat.mod_lt _ (Nat.succ_pos K)
          have hdm2 : (K + k) % (K + 1) + (K + 1) * ((K + k) / (K + 1)) = K + k := by
            have := Nat.div_add_mod (K + k) (K + 1); omega
          rw [hguards_eq, ← hdm2, packRadix_testBit (fun _ => 2 ^ K)
            (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)) hq2 hr2, Nat.testBit_two_pow]
          have hne_K : K ≠ (K + k) % (K + 1) := by
            intro heq
            have h1 : (K + k) % (K + 1) = (K + k % (K + 1)) % (K + 1) :=
              (add_mod_right_eq K k (K + 1)).symm
            rw [h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
            omega
          simp [hne_K]
        · exact Nat.testBit_lt_two_pow
            (hguards_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hg_false, Bool.and_false]
  · simp only [hk, false_and, ↓reduceIte]
    have hg_false : (2 ^ K * queryMultiplier K M).testBit (K + k) = false :=
      Nat.testBit_lt_two_pow (hguards_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hg_false, Bool.and_false]

/-- Exact specification of `spacedConv` when every circular convolution count is `< 2 ^ K`. -/
theorem spacedConv_eq {M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) (f g : ℕ → Bool)
    (hcnt : ∀ t < M,
      ((Finset.range M).filter fun i =>
        f i = true ∧ g ((t + M - i) % M) = true).card < 2 ^ K) :
    spacedConv M K (packMask M K f) (packMask M K g) =
      packMask M K (fun t =>
        decide (∃ i < M, ∃ j < M, f i = true ∧ g j = true ∧ (i + j) % M = t)) := by
  let conv (s : ℕ) : ℕ :=
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if i + j = s ∧ f i = true ∧ g j = true then 1 else 0
  have hprod : packMask M K f * packMask M K g = packRadix (2 ^ (K + 1)) (2 * M) conv := by
    unfold packMask packRadix
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrew : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M,
        (if f i = true then 1 else 0) * (2 ^ (K + 1)) ^ i *
          ((if g j = true then 1 else 0) * (2 ^ (K + 1)) ^ j) =
        (if f i = true ∧ g j = true then 1 else 0) * (2 ^ (K + 1)) ^ (i + j) := by
      intro i _ j _; rw [pow_add]
      by_cases hf : f i = true <;> by_cases hg : g j = true <;> simp [hf, hg]
      ring
    trans (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      (if f i = true ∧ g j = true then 1 else 0) * (2 ^ (K + 1)) ^ (i + j))
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hrew i hi j hj
    · symm
      simp only [conv, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i + j ∈ Finset.range (2 * M) := by
        simp only [Finset.mem_range] at hi hj ⊢; omega
      rw [Finset.sum_eq_single (i + j)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro h; exact absurd hij h
  have hfold_val : ∀ t < M, conv t + conv (t + M) =
      ((Finset.range M).filter fun i => f i = true ∧ g ((t + M - i) % M) = true).card := by
    intro t ht
    rw [Finset.card_eq_sum_ones]
    have hsum_ij : conv t + conv (t + M) =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          if (i + j = t ∨ i + j = t + M) ∧ f i = true ∧ g j = true then 1 else 0 := by
      simp only [conv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i + j = t <;> by_cases h2 : i + j = t + M
      · omega
      · by_cases hfg : f i = true ∧ g j = true <;> simp [h1, hfg, hM.ne']
      · by_cases hfg : f i = true ∧ g j = true <;> simp [h2, hfg, hM.ne']
      · simp [h1, h2]
    rw [hsum_ij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    let j0 := (t + M - i) % M
    have hj0_lt : j0 < M := Nat.mod_lt _ hM
    have hj0_mem : j0 ∈ Finset.range M := Finset.mem_range.mpr hj0_lt
    have hj0_eq : i + j0 = t ∨ i + j0 = t + M := by
      dsimp only [j0]
      by_cases hit : i ≤ t
      · left; rw [show t + M - i = M + (t - i) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]; omega
      · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [Finset.sum_eq_single j0]
    · by_cases hfg : f i = true ∧ g ((t + M - i) % M) = true
      · simp [hj0_eq, j0, hfg]
      · simp [j0, hfg]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      have hnot : ¬ (i + j = t ∨ i + j = t + M) := by
        rintro (h | h)
        · apply hne; dsimp only [j0]
          rw [show t + M - i = M + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        · apply hne; dsimp only [j0]
          rw [show t + M - i = j by omega, Nat.mod_eq_of_lt hj]
      simp [hnot]
    · intro h; exact absurd hj0_mem h
  have hconv_lt : ∀ s < 2 * M, conv s < 2 ^ (K + 1) := fun s hs => by
    have hltK : conv s < 2 ^ K := by
      by_cases hsm : s < M
      · exact lt_of_le_of_lt (Nat.le_add_right _ _) ((hfold_val s hsm).symm ▸ hcnt s hsm)
      · have hsm' : s - M < M := by omega
        have heq : s - M + M = s := by omega
        have hle : conv s ≤ conv (s - M) + conv (s - M + M) := by
          rw [heq]; exact Nat.le_add_left _ _
        exact lt_of_le_of_lt hle ((hfold_val (s - M) hsm').symm ▸ hcnt (s - M) hsm')
    exact hltK.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hsplit : packRadix (2 ^ (K + 1)) (2 * M) conv =
      packRadix (2 ^ (K + 1)) M conv +
        2 ^ (M * (K + 1)) * packRadix (2 ^ (K + 1)) M (fun t => conv (t + M)) := by
    unfold packRadix
    rw [show 2 * M = M + M by omega, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.add_comm M t, pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm (K + 1) M]
    dsimp only; ring
  have hlo_lt : packRadix (2 ^ (K + 1)) M conv < 2 ^ (M * (K + 1)) := by
    rw [Nat.mul_comm M, pow_mul]
    exact packRadix_lt _ fun t ht => hconv_lt t (by omega)
  have hmask_lo : (packMask M K f * packMask M K g) &&& (2 ^ (M * (K + 1)) - 1) =
      packRadix (2 ^ (K + 1)) M conv := by
    rw [hprod, hsplit, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (2 ^ (M * (K + 1))),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  have hhi : (packMask M K f * packMask M K g) >>> (M * (K + 1)) =
      packRadix (2 ^ (K + 1)) M (fun t => conv (t + M)) := by
    rw [hprod, hsplit, Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ (M * (K + 1))),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, zero_add]
  unfold spacedConv
  dsimp only
  rw [hmask_lo, hhi, packRadix_add_eq]
  rw [packedNonzeroMask_eq hK _ (fun t ht => by rw [hfold_val t ht]; exact hcnt t ht)]
  refine packMask_congr fun t ht => ?_
  have hiff : conv t + conv (t + M) ≠ 0 ↔
      ∃ i < M, ∃ j < M, f i = true ∧ g j = true ∧ (i + j) % M = t := by
    rw [hfold_val t ht, Finset.card_ne_zero, Finset.filter_nonempty_iff]
    constructor
    · rintro ⟨i, hi, hfi, hgj⟩
      simp only [Finset.mem_range] at hi
      refine ⟨i, hi, (t + M - i) % M, Nat.mod_lt _ hM, hfi, hgj, ?_⟩
      by_cases hit : i ≤ t
      · have hmod_sub : (t + M - i) % M = t - i := by
          rw [show t + M - i = M + (t - i) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod_sub, Nat.add_sub_of_le hit, Nat.mod_eq_of_lt ht]
      · have hmod_sub : (t + M - i) % M = t + M - i := Nat.mod_eq_of_lt (by omega)
        rw [hmod_sub, show i + (t + M - i) = M + t by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt ht]
    · rintro ⟨i, hi, j, hj, hfi, hgj, hmod⟩
      refine ⟨i, Finset.mem_range.mpr hi, hfi, ?_⟩
      have heq : (t + M - i) % M = j := by
        by_cases hij : i + j < M
        · rw [Nat.mod_eq_of_lt hij] at hmod
          rw [← hmod, show i + j + M - i = M + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          rw [← hmod, show i + j - M + M - i = j by omega, Nat.mod_eq_of_lt hj]
      rw [heq]; exact hgj
  by_cases h : conv t + conv (t + M) ≠ 0
  · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
  · rw [decide_eq_false h, decide_eq_false (mt hiff.mpr h)]

/-- `spacedFindZero` locates a genuine zero lane `< M` in `O(1)` Word-RAM ops via `MSB.widthMSB`. -/
theorem spacedFindZero_spec {w M K : ℕ} (hfit : (K + 1) * M ≤ w) (f : ℕ → Bool)
    (hex : ∃ t < M, f t = false) :
    spacedFindZero w M K (packMask M K f) < M ∧
      f (spacedFindZero w M K (packMask M K f)) = false := by
  unfold spacedFindZero
  dsimp only
  rw [packMask_xor_ones]
  set avail := packMask M K (fun i => !f i)
  have havail_lt : avail < 2 ^ w :=
    (packMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  obtain ⟨t0, ht0_lt, ht0_f⟩ := hex
  have havail_ne : avail ≠ 0 := by
    intro h0
    have hb : (packMask M K (fun i => !f i)).testBit ((K + 1) * t0) =
        (0 : ℕ).testBit ((K + 1) * t0) :=
      congrArg (fun x => x.testBit ((K + 1) * t0)) h0
    have hlt_bit : (K + 1) * t0 < (K + 1) * M := Nat.mul_lt_mul_of_pos_left ht0_lt (Nat.succ_pos K)
    have hcond : (K + 1) * t0 < (K + 1) * M ∧ (K + 1) * t0 % (K + 1) = 0 :=
      ⟨hlt_bit, Nat.mul_mod_right (K + 1) t0⟩
    simp only [packMask_testBit, Nat.zero_testBit, hcond,
      Nat.mul_div_right _ (Nat.succ_pos K), ht0_f] at hb
    simp at hb
  rw [MSB.widthMSB_eq_log2 havail_lt]
  have hlog_bit : avail.testBit avail.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlo : 2 ^ avail.log2 ≤ avail := Nat.log2_self_le havail_ne
    have hhi : avail < 2 ^ (avail.log2 + 1) := (Nat.log2_lt havail_ne).mp (Nat.lt_succ_self _)
    rw [pow_succ] at hhi
    have hdiv : avail / 2 ^ avail.log2 = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hdiv]
  rw [packMask_testBit] at hlog_bit
  by_cases hc : avail.log2 < (K + 1) * M ∧ avail.log2 % (K + 1) = 0
  · simp only [hc] at hlog_bit
    refine ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (by rw [Nat.mul_comm]; exact hc.1), ?_⟩
    cases hfv : f (avail.log2 / (K + 1))
    · rfl
    · rw [hfv] at hlog_bit; simp at hlog_bit
  · simp only [hc] at hlog_bit; simp at hlog_bit

/-! ## Section 3: Carry-Horizon Lemma and `SidonGatherState` -/

/-- Dynamic Sidon bit-gathering state for at most `B` distinct bit positions in `[0, 2 * w)`.
All auxiliary words (`bCount`, `bRevCount`, `offMask`, `offRevMask`, `bmMask`, `bmRevMask`,
`bmStrided`, `offRow`, `actStrided`, `actRow`) update in `O(1)` Word-RAM operations. -/
structure SidonGatherState (B w : ℕ) where
  /-- Active bit-slot indicator for `j : Fin B`. -/
  active : Fin B → Bool
  /-- Tracked bit position `< 2 * w` for slot `j`. -/
  bitPos : Fin B → ℕ
  /-- Assigned Sidon gather offset `< sidonMod B` for slot `j`. -/
  offset : Fin B → ℕ
  /-- Bitmask of all active bit positions in `[0, 2 * w)`. -/
  posMask : ℕ
  /-- Sidon gather multiplier word shifting active bits to `2 * w + offset j`. -/
  multWord : ℕ
  /-- Bitmask of active gather target offsets in `[0, sidonMod B)`. -/
  diagMask : ℕ
  /-- Packed lane count of active bit positions modulo `sidonMod B`. -/
  bCount : ℕ
  /-- Reversed packed lane count of active bit positions modulo `sidonMod B`. -/
  bRevCount : ℕ
  /-- Packed lane indicator of active offsets. -/
  offMask : ℕ
  /-- Reversed packed lane indicator of active offsets. -/
  offRevMask : ℕ
  /-- Packed lane indicator of active `(offset - bitPos) mod sidonMod B` shifts. -/
  bmMask : ℕ
  /-- Reversed packed lane indicator of active `(offset - bitPos) mod sidonMod B` shifts. -/
  bmRevMask : ℕ
  /-- Strided bitmask of active `(offset - bitPos)` shifts for `O(1)` convolution updates. -/
  bmStrided : ℕ
  /-- Packed row mask of active offsets for `O(1)` forbidden-residue queries. -/
  offRow : ℕ
  /-- Strided bitmask of active slot indicators. -/
  actStrided : ℕ
  /-- Packed row mask of active slot indicators. -/
  actRow : ℕ

/-- Empty Sidon state (zero active bit positions). -/
@[expose] def SidonGatherState.empty (B w : ℕ) : SidonGatherState B w :=
  ⟨fun _ => false, fun _ => 0, fun _ => 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- In the empty Sidon state, every slot is inactive. -/
@[simp] theorem SidonGatherState.empty_active (B w : ℕ) (j : Fin B) :
    (SidonGatherState.empty B w).active j = false := rfl

/-- In the empty Sidon state, every bit position is `0`. -/
@[simp] theorem SidonGatherState.empty_bitPos (B w : ℕ) (j : Fin B) :
    (SidonGatherState.empty B w).bitPos j = 0 := rfl

/-- In the empty Sidon state, every offset is `0`. -/
@[simp] theorem SidonGatherState.empty_offset (B w : ℕ) (j : Fin B) :
    (SidonGatherState.empty B w).offset j = 0 := rfl

/-- Word-RAM `O(1)` bit gathering: extracts all active bits of `x < 2 ^ (2 * w)` simultaneously
into positions `st.offset j < sidonMod B` via one multiplication and shift. -/
@[expose] def SidonGatherState.gather {B w : ℕ} (st : SidonGatherState B w) (x : ℕ) : ℕ :=
  (((x &&& st.posMask) * st.multWord) >>> (2 * w)) &&& st.diagMask

/-- Formula for `SidonGatherState.gather`. -/
theorem SidonGatherState.gather_eq {B w : ℕ} (st : SidonGatherState B w) (x : ℕ) :
    st.gather x = (((x &&& st.posMask) * st.multWord) >>> (2 * w)) &&& st.diagMask := rfl

/-- Complete invariant of `SidonGatherState B w`:
- `(I0)` Active bit positions are distinct `< 2 * w`, offsets `< M_0`;
- `(I1)` Guard-band separation mod `M_0`: no cross-term center within `[0, G]` above any `b_k`;
- `(I2)` Disjoint-index center separation mod `M_0`: disjoint active pairs are `> G` apart;
- `(I3)` Distinct offsets `> G` apart mod `M_0`;
- `(I4)` Distinct `b_i - off_i` values `> G` apart mod `M_0`;
- All packed words (`posMask`, `multWord`, `diagMask`, multiplicity counts, masks, and `B × B`
  broadcast vectors) match the active set exactly. -/
@[expose] def SidonInv {B w : ℕ} (st : SidonGatherState B w) : Prop :=
  let G := sidonGuard B
  let M := sidonMod B
  let K := sidonSlotBits B
  let L := sidonCenterWidth B
  let A := Finset.univ.filter fun i : Fin B => st.active i = true
  (∀ i : Fin B, st.active i = true → st.bitPos i < 2 * w ∧ st.offset i < M) ∧
  (∀ i j : Fin B, st.active i = true → st.active j = true → i ≠ j →
    st.bitPos i ≠ st.bitPos j) ∧
  (∀ i j k : Fin B, st.active i = true → st.active j = true → st.active k = true → i ≠ j →
    G < zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) (st.offset j)) (st.bitPos k)) ∧
  (∀ i₁ j₁ i₂ j₂ : Fin B,
    st.active i₁ = true → st.active j₁ = true → st.active i₂ = true → st.active j₂ = true →
    i₁ ≠ j₁ → i₂ ≠ j₂ → i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
    zmodFar M G
      (sidonCenter M (st.bitPos i₁) (st.offset i₁) (st.offset j₁))
      (sidonCenter M (st.bitPos i₂) (st.offset i₂) (st.offset j₂))) ∧
  (∀ i j : Fin B, st.active i = true → st.active j = true → i ≠ j →
    zmodFar M G (st.offset i) (st.offset j)) ∧
  (∀ i j : Fin B, st.active i = true → st.active j = true → i ≠ j →
    zmodFar M G (zmodDiff M (st.bitPos i) (st.offset i))
      (zmodDiff M (st.bitPos j) (st.offset j))) ∧
  st.posMask = ∑ i ∈ A, 2 ^ st.bitPos i ∧
  st.multWord = ∑ i ∈ A, 2 ^ (2 * w + st.offset i - st.bitPos i) ∧
  st.diagMask = ∑ i ∈ A, 2 ^ st.offset i ∧
  st.bCount = packRadix (2 ^ (K + 1)) M (fun t =>
    (A.filter fun i => st.bitPos i % M = t).card) ∧
  st.bRevCount = packRadix (2 ^ (K + 1)) M (fun t =>
    (A.filter fun i => (M - st.bitPos i % M) % M = t).card) ∧
  st.offMask = packMask M K (fun t =>
    decide (∃ i : Fin B, st.active i = true ∧ st.offset i = t)) ∧
  st.offRevMask = packMask M K (fun t =>
    decide (∃ i : Fin B, st.active i = true ∧ (M - st.offset i % M) % M = t)) ∧
  st.bmMask = packMask M K (fun t =>
    decide (∃ i : Fin B, st.active i = true ∧
      zmodDiff M (st.bitPos i) (st.offset i) = t)) ∧
  st.bmRevMask = packMask M K (fun t =>
    decide (∃ i : Fin B, st.active i = true ∧
      (M - zmodDiff M (st.bitPos i) (st.offset i)) % M = t)) ∧
  st.bmStrided = ∑ i ∈ A, zmodDiff M (st.bitPos i) (st.offset i) * 2 ^ (i.val * B * L) ∧
  st.offRow = ∑ j ∈ A, st.offset j * 2 ^ (j.val * L) ∧
  st.actStrided = ∑ i ∈ A, 2 ^ (i.val * B * L) ∧
  st.actRow = ∑ j ∈ A, 2 ^ (j.val * L)

theorem sidonInv_empty (B w : ℕ) : SidonInv (SidonGatherState.empty B w) := by
  unfold SidonInv SidonGatherState.empty
  simp [packRadix, packMask]

/-- **Carry-Horizon Pigeonhole Lemma**: for any `j` active in `st` and any `x : ℕ`,
the bit of `st.gather x` at position `st.offset j` is EXACTLY `x.testBit (st.bitPos j)`. -/
theorem gather_testBit {B w : ℕ} (hB : 2 ≤ B) {st : SidonGatherState B w}
    (hinv : SidonInv st) {j : Fin B} (hj : st.active j = true) (x : ℕ) :
    (st.gather x).testBit (st.offset j) = x.testBit (st.bitPos j) := by
  obtain ⟨hbd, hdist_b, hI1, _, hI3, _, hpos, hmult, hdiag, _⟩ := hinv
  let A := Finset.univ.filter fun i : Fin B => st.active i = true
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  let G := sidonGuard B
  let M := sidonMod B
  have hM : 0 < M := sidonMod_pos B
  have hGM : G < M := by have := sidonGuard_lt_mod hB; omega
  let pj := 2 * w + st.offset j
  let mj (i : Fin B) := 2 * w + st.offset i - st.bitPos i
  have hoff_inj : Set.InjOn st.offset (A : Set (Fin B)) := fun a ha b hb heq => by
    by_contra hne
    have hfar := hI3 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne
    have h1 := hfar.1
    rw [heq, zmodDiff_self hM] at h1; omega
  have hdiag_bit : st.diagMask.testBit (st.offset j) = true := by
    rw [hdiag]
    have hmem : st.offset j ∈ A.image st.offset := Finset.mem_image_of_mem st.offset hjA
    rw [← Finset.sum_image (f := fun e => 2 ^ e) hoff_inj, testBit_sum_two_pow]
    exact decide_eq_true hmem
  have hb_inj : Set.InjOn st.bitPos (A : Set (Fin B)) := fun a ha b hb heq => by
    by_contra hne
    exact hdist_b a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne heq
  have hxmask : x &&& st.posMask =
      ∑ k ∈ A, if x.testBit (st.bitPos k) = true then 2 ^ st.bitPos k else 0 := by
    rw [hpos, ← Finset.sum_image (f := fun e => 2 ^ e) hb_inj]
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [Nat.testBit_and, testBit_sum_two_pow]
    have hfilt : (∑ k ∈ A, if x.testBit (st.bitPos k) = true then 2 ^ st.bitPos k else 0) =
        ∑ e ∈ (A.filter fun k => x.testBit (st.bitPos k) = true).image st.bitPos, 2 ^ e := by
      rw [← Finset.sum_filter, Finset.sum_image]
      intro a ha b hb heq
      exact hb_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 heq
    rw [hfilt, testBit_sum_two_pow]
    by_cases hmem : t ∈ A.image st.bitPos
    · obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hmem
      have hmem2 : st.bitPos k ∈ (A.filter fun k' => x.testBit (st.bitPos k') = true).image
          st.bitPos ↔ x.testBit (st.bitPos k) = true := by
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨k', ⟨_, hxk'⟩, heq⟩; rw [← heq]; exact hxk'
        · intro hxk; exact ⟨k, ⟨hkA, hxk⟩, rfl⟩
      by_cases hxk : x.testBit (st.bitPos k) = true <;> simp [hmem, hmem2, hxk]
    · have hnot : t ∉ (A.filter fun k => x.testBit (st.bitPos k) = true).image st.bitPos := by
        intro h; exact hmem (Finset.image_subset_image (Finset.filter_subset _ _) h)
      simp [hmem, hnot]
  have hprod_eq : (x &&& st.posMask) * st.multWord =
      ∑ p ∈ A ×ˢ A,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0 := by
    rw [hxmask, hmult, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxk : x.testBit (st.bitPos k) = true <;> simp [hxk, pow_add, mj]
  have hno_cross : ∀ k ∈ A, ∀ i ∈ A, i ≠ j →
      st.bitPos k + mj i < pj - G ∨ pj < st.bitPos k + mj i := by
    intro k hkA i hiA hij
    have hk := (Finset.mem_filter.mp hkA).2
    have hi := (Finset.mem_filter.mp hiA).2
    by_contra hnot
    have hlo : pj - G ≤ st.bitPos k + mj i := by omega
    have hhi : st.bitPos k + mj i ≤ pj := by omega
    let g := pj - (st.bitPos k + mj i)
    have hg_le : g ≤ G := by omega
    have hg_lt : g < M := lt_of_le_of_lt hg_le hGM
    have hbi_le : st.bitPos i < 2 * w := (hbd i hi).1
    have hsum_eq : st.bitPos k + st.offset i + g = st.bitPos i + st.offset j := by
      dsimp only [g, pj, mj] at hhi ⊢; omega
    have hdiff := zmodDiff_eq_of_add_eq hg_lt hsum_eq
    have hcent : zmodDiff M (sidonCenter M (st.bitPos i) (st.offset i) (st.offset j))
        (st.bitPos k) = g := by
      unfold sidonCenter
      rw [zmodDiff_shift_left hM]
      exact hdiff
    have hgt := hI1 i j k hi hj hk hij
    dsimp only [M, G] at hcent hg_le
    omega
  let P_lo := (A ×ˢ A).filter fun p => st.bitPos p.1 + mj p.2 < pj
  let P_eq := (A ×ˢ A).filter fun p => st.bitPos p.1 + mj p.2 = pj
  let P_hi := (A ×ˢ A).filter fun p => pj < st.bitPos p.1 + mj p.2
  have hP_eq : P_eq = {(j, j)} := by
    ext ⟨k, i⟩
    simp only [P_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hkA, hiA⟩, heq⟩
      by_cases hij : i = j
      · subst hij
        have hbj := (hbd i (Finset.mem_filter.mp hiA).2).1
        have hkb : st.bitPos k = st.bitPos i := by dsimp only [pj, mj] at heq; omega
        exact ⟨hb_inj hkA hiA hkb, rfl⟩
      · rcases hno_cross k hkA i hiA hij with hlt | hgt <;> omega
    · rintro ⟨hk_eq, hi_eq⟩
      rw [hk_eq, hi_eq]
      have hbj := (hbd j hj).1
      exact ⟨⟨hjA, hjA⟩, by dsimp only [pj, mj]; omega⟩
  have hlo_sum_lt : (∑ p ∈ P_lo,
      if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) < 2 ^ pj := by
    let S_same := P_lo.filter fun p => p.2 = j
    let S_cross := P_lo.filter fun p => p.2 ≠ j
    have hpart_lo : (∑ p ∈ P_lo,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) =
        (∑ p ∈ S_same,
          if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
        (∑ p ∈ S_cross,
          if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not P_lo (fun p : Fin B × Fin B => p.2 = j)]
    rw [hpart_lo]
    have hsame_lt : (∑ p ∈ S_same,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
        2 ^ (pj - B) ≤ 2 ^ pj := by
      have hbj_lt : st.bitPos j < 2 * w := (hbd j hj).1
      have hmj_add : st.bitPos j + mj j = pj := by dsimp only [pj, mj]; omega
      have hcard_A : (A.erase j).card < B := by
        have hle : A.card ≤ B := (Finset.card_le_univ A).trans_eq (Fintype.card_fin B)
        have hpos_A : 0 < A.card := Finset.card_pos.mpr ⟨j, hjA⟩
        rw [Finset.card_erase_of_mem hjA]; omega
      have hinj_S : Set.InjOn (fun p : Fin B × Fin B => st.bitPos p.1)
          (S_same : Set (Fin B × Fin B)) := fun p hp q hq heq => by
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hq1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        exact Prod.ext (hb_inj hp1 hq1 heq)
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
      have hgeom : ∑ e ∈ Finset.range (st.bitPos j), 2 ^ (e + mj j) = 2 ^ pj - 2 ^ mj j := by
        have hmul : ∑ e ∈ Finset.range (st.bitPos j), 2 ^ (e + mj j) =
            2 ^ mj j * ∑ e ∈ Finset.range (st.bitPos j), 2 ^ e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by rw [pow_add, Nat.mul_comm]
        rw [hmul, geomSum_two, Nat.mul_sub, Nat.mul_one, ← pow_add, Nat.add_comm (mj j), hmj_add]
      by_cases hbj_small : st.bitPos j < B
      · have hsum_le : (∑ p ∈ S_same,
            if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) ≤
            ∑ e ∈ Finset.range (st.bitPos j), 2 ^ (e + mj j) := by
          have h1 : (∑ p ∈ S_same,
              if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) ≤
              ∑ p ∈ S_same, 2 ^ (st.bitPos p.1 + mj j) :=
            Finset.sum_le_sum fun p hp => by
              have hp2 : p.2 = j := (Finset.mem_filter.mp hp).2
              rw [hp2]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
          refine h1.trans ?_
          rw [← Finset.sum_image (f := fun e => 2 ^ (e + mj j)) hinj_S]
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
          have hp2 : p.2 = j := (Finset.mem_filter.mp hp).2
          have hlt : st.bitPos p.1 + mj j < pj := by
            rw [← hp2]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact Finset.mem_range.mpr (by omega)
        have hpow_le : 2 ^ (pj - B) ≤ 2 ^ mj j := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow_le2 : 2 ^ mj j ≤ 2 ^ pj := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hB_le_bj : B ≤ st.bitPos j := by omega
        let targets := (Finset.range B).image fun d => st.bitPos j - (d + 1)
        have hcard_t : targets.card = B := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at heq
          omega
        have hlt_card : ((A.erase j).image st.bitPos).card < targets.card :=
          lt_of_le_of_lt Finset.card_image_le (by omega)
        obtain ⟨gap, hgap_t, hgap_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
        obtain ⟨d, hd_lt, hgap_eq⟩ := Finset.mem_image.mp hgap_t
        rw [Finset.mem_range] at hd_lt
        have hgap_lt_bj : gap < st.bitPos j := by omega
        have hsum_le : (∑ p ∈ S_same,
            if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) ≤
            ∑ e ∈ (Finset.range (st.bitPos j)).erase gap, 2 ^ (e + mj j) := by
          have h1 : (∑ p ∈ S_same,
              if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) ≤
              ∑ p ∈ S_same, 2 ^ (st.bitPos p.1 + mj j) :=
            Finset.sum_le_sum fun p hp => by
              have hp2 : p.2 = j := (Finset.mem_filter.mp hp).2
              rw [hp2]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
          refine h1.trans ?_
          rw [← Finset.sum_image (f := fun e => 2 ^ (e + mj j)) hinj_S]
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
          have hp1A :=
            (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
          have hp2 : p.2 = j := (Finset.mem_filter.mp hp).2
          have hlt : st.bitPos p.1 + mj j < pj := by
            rw [← hp2]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hne_j : p.1 ≠ j := fun h => by rw [h] at hlt; omega
          have hne_gap : st.bitPos p.1 ≠ gap := fun h =>
            hgap_not (Finset.mem_image.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hne_j, hp1A⟩, h⟩)
          exact Finset.mem_erase.mpr ⟨hne_gap, Finset.mem_range.mpr (by omega)⟩
        have herase : ∑ e ∈ (Finset.range (st.bitPos j)).erase gap, 2 ^ (e + mj j) +
            2 ^ (gap + mj j) = 2 ^ pj - 2 ^ mj j := by
          rw [← hgeom]; exact Finset.sum_erase_add _ _ (Finset.mem_range.mpr hgap_lt_bj)
        have htot : (∑ p ∈ S_same,
            if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
            2 ^ (gap + mj j) ≤ 2 ^ pj - 2 ^ mj j :=
          (Nat.add_le_add_right hsum_le _).trans herase.le
        have hgap_ge : pj - B ≤ gap + mj j := by omega
        have hpow1 : 2 ^ (pj - B) ≤ 2 ^ (gap + mj j) := Nat.pow_le_pow_right (by decide) hgap_ge
        calc (∑ p ∈ S_same,
              if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
              2 ^ (pj - B)
            ≤ (∑ p ∈ S_same,
              if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
              2 ^ (gap + mj j) := Nat.add_le_add_left hpow1 _
          _ ≤ 2 ^ pj - 2 ^ mj j := htot
          _ ≤ 2 ^ pj := Nat.sub_le _ _
    have hcross_lt : (∑ p ∈ S_cross,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) <
        2 ^ (pj - B) := by
      have hcard_c : S_cross.card ≤ B ^ 2 := by
        calc S_cross.card ≤ (A ×ˢ A).card := Finset.card_le_card
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          _ = A.card * A.card := Finset.card_product A A
          _ ≤ B * B := Nat.mul_le_mul ((Finset.card_le_univ A).trans_eq (Fintype.card_fin B))
              ((Finset.card_le_univ A).trans_eq (Fintype.card_fin B))
          _ = B ^ 2 := (sq B).symm
      have hB2_lt : B ^ 2 < 2 ^ (2 * B + 4) := by
        have h1 : B < 2 ^ B := Nat.lt_two_pow_self
        have h2 : B * B < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' h1 h1
        rw [← sq, ← pow_add] at h2
        exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hG_le : G ≤ pj
      · have hterm : ∀ p ∈ S_cross,
            (if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) ≤
              2 ^ (pj - G) := fun p hp => by
          have hp_lo := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          have hp_A := Finset.mem_product.mp hp_lo.1
          have hne : p.2 ≠ j := (Finset.mem_filter.mp hp).2
          have hlt : st.bitPos p.1 + mj p.2 < pj - G := by
            rcases hno_cross p.1 hp_A.1 p.2 hp_A.2 hne with h1 | h2
            · exact h1
            · exact absurd hp_lo.2 (by omega)
          split_ifs
          · exact Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
          · exact Nat.zero_le _
        have hsum_c : (∑ p ∈ S_cross,
            if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) ≤
            B ^ 2 * 2 ^ (pj - G) :=
          (Finset.sum_le_sum hterm).trans (by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard_c)
        have hGsub : (2 * B + 4) + (pj - G) = pj - B := by
          dsimp only [pj, G, sidonGuard] at hG_le ⊢; omega
        calc _ ≤ B ^ 2 * 2 ^ (pj - G) := hsum_c
          _ < 2 ^ (2 * B + 4) * 2 ^ (pj - G) :=
            Nat.mul_lt_mul_of_pos_right hB2_lt (Nat.two_pow_pos _)
          _ = 2 ^ (pj - B) := by rw [← pow_add, hGsub]
      · have hemp : S_cross = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hp_lo := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          have hp_A := Finset.mem_product.mp hp_lo.1
          have hne : p.2 ≠ j := (Finset.mem_filter.mp hp).2
          rcases hno_cross p.1 hp_A.1 p.2 hp_A.2 hne with h1 | h2 <;> omega
        rw [hemp, Finset.sum_empty]; exact Nat.two_pow_pos _
    omega
  have hpart_all : (x &&& st.posMask) * st.multWord =
      (∑ p ∈ P_lo, if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
      (if x.testBit (st.bitPos j) = true then 2 ^ pj else 0) +
      (∑ p ∈ P_hi,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) := by
    rw [hprod_eq]
    have h1 := (Finset.sum_filter_add_sum_filter_not (A ×ˢ A)
      (fun p : Fin B × Fin B => st.bitPos p.1 + mj p.2 < pj)
      (fun p => if x.testBit (st.bitPos p.1) = true then
        2 ^ (st.bitPos p.1 + mj p.2) else 0)).symm
    have hnot :
        (A ×ˢ A).filter (fun p : Fin B × Fin B => ¬ st.bitPos p.1 + mj p.2 < pj) =
        P_eq ∪ P_hi := by
      ext p; simp only [P_eq, P_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hge⟩; by_cases heq : st.bitPos p.1 + mj p.2 = pj
        · left; exact ⟨hp, heq⟩
        · right; exact ⟨hp, by omega⟩
      · rintro (⟨hp, heq⟩ | ⟨hp, hgt⟩) <;> exact ⟨hp, by omega⟩
    have hdisj : Disjoint P_eq P_hi := Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [h1, hnot, Finset.sum_union hdisj, hP_eq, Finset.sum_singleton, ← add_assoc]
    have hbj := (hbd j hj).1
    have hjj : st.bitPos j + mj j = pj := by dsimp only [pj, mj]; omega
    rw [hjj]
  have hhi_dvd : 2 ^ (pj + 1) ∣
      ∑ p ∈ P_hi,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0 := by
    refine Finset.dvd_sum fun p hp => ?_
    split_ifs
    · exact Nat.pow_dvd_pow 2 ((Finset.mem_filter.mp hp).2)
    · exact dvd_zero _
  obtain ⟨q_hi, hq_hi⟩ := hhi_dvd
  unfold SidonGatherState.gather
  rw [Nat.testBit_and, hdiag_bit, Bool.and_true, Nat.testBit_shiftRight]
  change ((x &&& st.posMask) * st.multWord).testBit pj = x.testBit (st.bitPos j)
  rw [hpart_all, hq_hi, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : ((∑ p ∈ P_lo,
        if x.testBit (st.bitPos p.1) = true then 2 ^ (st.bitPos p.1 + mj p.2) else 0) +
      (if x.testBit (st.bitPos j) = true then 2 ^ pj else 0) + 2 ^ (pj + 1) * q_hi) / 2 ^ pj =
      (if x.testBit (st.bitPos j) = true then 1 else 0) + 2 * q_hi := by
    have hmul : 2 ^ (pj + 1) * q_hi = (2 * q_hi) * 2 ^ pj := by rw [pow_succ]; ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos pj)]
    congr 1
    cases hxj : x.testBit (st.bitPos j)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlo_sum_lt]
    · simp only [↓reduceIte]
      rw [show (∑ p ∈ P_lo, _) + 2 ^ pj = (∑ p ∈ P_lo, _) + 1 * 2 ^ pj by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos pj), Nat.div_eq_of_lt hlo_sum_lt, zero_add]
  rw [hdiv]
  by_cases hxj : x.testBit (st.bitPos j) = true <;> simp [hxj]

end Papers.arxiv_1803_09675
