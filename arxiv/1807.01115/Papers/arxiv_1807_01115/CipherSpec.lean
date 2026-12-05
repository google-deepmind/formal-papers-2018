module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Ashouri, "Design of a New
   Stream Cipher: PALS", arXiv:1807.01115, https://arxiv.org/abs/1807.01115. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_01115.BooleanFunctions
public import Papers.arxiv_1807_01115.Combiner
public import Papers.arxiv_1807_01115.PrimitiveLFSR
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# PALS Stream Cipher Specification and Structural Properties

This module formalizes the complete architecture of the PALS stream cipher from Sections I, V, and
VI of Ashouri (2018), *"Design of a New Stream Cipher: PALS"*, built on canonical `Cslib`,
`CslibFrontier`, and `Mathlib` types:

* Section I: Vernam one-time pad perfect secrecy recalled from
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`, and bitwise XOR stream encryption
  involution.
* Section V.A & VI: Exact PALS bit-length parameters (`256`-bit main/session keys, `32`-bit
  message key, `1600`-bit IV, `320`-bit discard, `163` initialization windows, and the `8` prime
  LFSR lengths `(239, 163, 223, 181, 199, 173, 193, 229)` summing to `1600` with pairwise coprime
  periods `2 ^ L_i - 1`).
* Section V.C: The 5-round substitution-permutation scramble function `Scram-5` (`pboxApply`,
  `sboxLayer4`, `scramRound`, `scram5`) and 256-bit `sessionKeyGen`, with bijectivity and
  injectivity proofs.
* Section V.D: The 256-bit LFSR + four `8×8` S-box Initial Vector (IV) generator (`ivSBoxSelect`,
  `ivClock`, `ivGen`), producing `320` discarded bits (`40` clocks) followed by `1600` IV bits
  (`200` clocks).
* Section V.E: The 163-window + 1437-remainder keystream-generator initializer (`initWindowTarget`,
  `initPlacementInv`, `initBank`), proven to be an exact bijection `BitString 1600 → BankState`
  for every 256-bit session key, together with XOR resynchronization (`resyncBank`).
* Section VI: The irregular majority clock-control rule (`keystreamSBoxSelect`, `clockMask`),
  concrete 9-variable 2-resilient degree-6 filter witness (`palsFilterExample`), full keystream
  state transition (`PalsConfig`, `PalsState`, `palsStep`, `palsKeystream`, `palsEncrypt`,
  `palsDecrypt`), decryption correctness, and an unconditional non-degenerate configuration
  witness.

## Main definitions

* `Papers.arxiv_1807_01115.vernamOTP`: recall of `Cslib.Crypto.Protocols.PerfectSecrecy.otp`.
* `Papers.arxiv_1807_01115.lfsrLengths`: the eight PALS LFSR lengths
  `![239, 163, 223, 181, 199, 173, 193, 229]`.
* `Papers.arxiv_1807_01115.scram5`, `Papers.arxiv_1807_01115.sessionKeyGen`: Section V.C
  SPN session key generator.
* `Papers.arxiv_1807_01115.ivSBoxSelect`, `Papers.arxiv_1807_01115.ivGen`: Section V.D
  IV generator.
* `Papers.arxiv_1807_01115.BankState`, `Papers.arxiv_1807_01115.initBank`,
  `Papers.arxiv_1807_01115.resyncBank`: Section V.E LFSR bank initialization and resync.
* `Papers.arxiv_1807_01115.keystreamSBoxSelect`, `Papers.arxiv_1807_01115.clockMask`:
  Section VI irregular majority clock control.
* `Papers.arxiv_1807_01115.PalsConfig`, `Papers.arxiv_1807_01115.PalsState`,
  `Papers.arxiv_1807_01115.palsStep`, `Papers.arxiv_1807_01115.palsKeystream`,
  `Papers.arxiv_1807_01115.palsEncrypt`, `Papers.arxiv_1807_01115.palsDecrypt`: Section VI
  keystream generator and stream encryption/decryption.

## Main results

* `Papers.arxiv_1807_01115.vernamOTP_perfectlySecret`: perfect secrecy of the Vernam OTP.
* `Papers.arxiv_1807_01115.sum_lfsrLengths`, `Papers.arxiv_1807_01115.lfsrLengths_prime`,
  `Papers.arxiv_1807_01115.lfsrPeriods_pairwise_coprime`.
* `Papers.arxiv_1807_01115.scram5_bijective`,
  `Papers.arxiv_1807_01115.sessionKeyGen_bijective_mainKey`,
  `Papers.arxiv_1807_01115.sessionKeyGen_injective_msgKey`.
* `Papers.arxiv_1807_01115.initPlacementInv_bijective`,
  `Papers.arxiv_1807_01115.initBank_bijective`,
  `Papers.arxiv_1807_01115.initBank_first_window`.
* `Papers.arxiv_1807_01115.keystreamSBoxSelect_balanced`,
  `Papers.arxiv_1807_01115.five_le_card_clockMask`,
  `Papers.arxiv_1807_01115.clockMask_of_tie`,
  `Papers.arxiv_1807_01115.clockMask_not`,
  `Papers.arxiv_1807_01115.clockMask_paper_example`.
* `Papers.arxiv_1807_01115.palsFilterExample_isResilient` and
  `Papers.arxiv_1807_01115.palsFilterExample_algDegree`.
* `Papers.arxiv_1807_01115.palsDecrypt_palsEncrypt` and
  `Papers.arxiv_1807_01115.palsConfig_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_1807_01115

open Finset
open scoped BigOperators

/-! ### 1. Section I: Vernam One-Time Pad and Stream XOR Involution -/

/-- Recall of the Vernam one-time pad over `l`-bit vectors from `Cslib` (Section I). -/
noncomputable abbrev vernamOTP := Cslib.Crypto.Protocols.PerfectSecrecy.otp

/-- **Section I (Vernam One-Time Pad)**: XORing a plaintext with an independent uniform keystream
of the same length achieves Shannon perfect secrecy (recalled from `Cslib`). -/
theorem vernamOTP_perfectlySecret (l : ℕ) : (vernamOTP l).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret l

/-- Bitwise XOR stream encryption is its own inverse for any fixed keystream `k`. -/
theorem xor_stream_involution {n : ℕ} (k m : Cslib.BitString n) :
    (fun i ↦ (m i ^^ k i) ^^ k i) = m := by
  funext i
  cases m i <;> cases k i <;> rfl

/-! ### 2. Sections V & VI: PALS Parameters and LFSR Length Arithmetic -/

/-- Main key length of PALS in bits (Section V.A). -/
abbrev mainKeyLen : ℕ := 256

/-- Message key length of PALS in bits (Section V.B). -/
abbrev msgKeyLen : ℕ := 32

/-- Session key length of PALS in bits (Section V.C). -/
abbrev sessionKeyLen : ℕ := 256

/-- Initial vector (and total keystream LFSR bank) length in bits (Sections V.D, VI). -/
abbrev ivLen : ℕ := 1600

/-- Number of initial IV-generator clocks discarded for diffusion (Section V.D). -/
abbrev ivDiscardClocks : ℕ := 40

/-- Number of initial IV-generator output bits discarded (`40 * 8 = 320`, Section V.D). -/
abbrev ivDiscardBits : ℕ := 320

/-- Number of IV-generator clocks retained after discard (`200 * 8 = 1600`, Section V.D). -/
abbrev ivOutputClocks : ℕ := 200

/-- Number of 3-bit initialization windows extracted from the first 165 bits of the session key
(Section V.E). -/
abbrev initWindowCount : ℕ := 163

/-- Number of remaining IV bits placed sequentially into empty LFSR stages after the first `163`
bits (Section V.E). -/
abbrev initRemainderBits : ℕ := 1437

/-- The lengths of the eight LFSRs in the PALS keystream generator (Section VI):
`(239, 163, 223, 181, 199, 173, 193, 229)`. -/
@[expose] def lfsrLengths : Fin 8 → ℕ :=
  ![239, 163, 223, 181, 199, 173, 193, 229]

/-- Exact bit-count checks for Section V.D (`40 * 8 = 320`, `200 * 8 = 1600`) and Section V.E
(`163 + 1437 = 1600`). -/
theorem pals_bitcount_identities :
    ivDiscardClocks * 8 = ivDiscardBits ∧
    ivOutputClocks * 8 = ivLen ∧
    initWindowCount + initRemainderBits = ivLen := by
  decide

/-- The eight PALS LFSR lengths sum to the 1600-bit internal state size (Sections V.D, VI). -/
theorem sum_lfsrLengths : ∑ i : Fin 8, lfsrLengths i = ivLen := by
  decide

/-- Every PALS LFSR length is a prime number (Section VII). -/
theorem lfsrLengths_prime (i : Fin 8) : Nat.Prime (lfsrLengths i) := by
  fin_cases i <;> dsimp [lfsrLengths] <;> norm_num

/-- All eight PALS LFSR lengths are pairwise distinct. -/
theorem lfsrLengths_injective : Function.Injective lfsrLengths := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [lfsrLengths]

/-- The eight PALS LFSR lengths are pairwise coprime (Section VI). -/
theorem lfsrLengths_pairwise_coprime :
    Pairwise fun i j : Fin 8 ↦ Nat.Coprime (lfsrLengths i) (lfsrLengths j) := by
  intro i j hij
  exact (Nat.coprime_primes (lfsrLengths_prime i) (lfsrLengths_prime j)).mpr
    (fun h ↦ hij (lfsrLengths_injective h))

/-- Every PALS LFSR has length at least `initWindowCount = 163` (the minimum length is `L_1 = 163`),
which guarantees that the Section V.E 163-window initialization can never overflow any register. -/
theorem initWindowCount_le_lfsrLengths (i : Fin 8) : initWindowCount ≤ lfsrLengths i := by
  fin_cases i <;> decide

/-- Because the eight PALS LFSR lengths are pairwise coprime, their maximal LFSR periods
`2 ^ L_i - 1` are also pairwise coprime (via `gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ gcd a b - 1`). -/
theorem lfsrPeriods_pairwise_coprime :
    Pairwise fun i j : Fin 8 ↦ Nat.Coprime (2 ^ lfsrLengths i - 1) (2 ^ lfsrLengths j - 1) := by
  intro i j hij
  rw [Nat.Coprime, gcd_two_pow_sub_one, (lfsrLengths_pairwise_coprime hij).gcd_eq_one]
  decide

/-! ### 3. Section V.C: Session Key Generator (`Scram-5`) -/

/-- Bit-permutation layer (P-box) on a 32-bit string induced by `p : Equiv.Perm (Fin 32)`
(Section V.C). -/
def pboxApply (p : Equiv.Perm (Fin 32)) (x : Cslib.BitString 32) : Cslib.BitString 32 :=
  fun i ↦ x (p i)

/-- Parallel layer of eight `4 × 4` bijective S-boxes acting on the eight 4-bit nibbles of a
32-bit string (Section V.C). -/
def sboxLayer4 (s : Fin 8 → Equiv.Perm (Cslib.BitString 4)) (x : Cslib.BitString 32) :
    Cslib.BitString 32 :=
  fun i ↦
    let blk : Fin 8 := ⟨i.val / 4, by omega⟩
    let off : Fin 4 := ⟨i.val % 4, by omega⟩
    s blk (fun r : Fin 4 ↦ x ⟨4 * blk.val + r.val, by omega⟩) off

/-- One SPN round of `Scram-5`: apply the 32-bit P-box followed by eight `4 × 4` S-boxes
(Section V.C). -/
def scramRound (p : Equiv.Perm (Fin 32)) (s : Fin 8 → Equiv.Perm (Cslib.BitString 4))
    (x : Cslib.BitString 32) : Cslib.BitString 32 :=
  sboxLayer4 s (pboxApply p x)

/-- The `Scram-5` scramble function: 5 iterations of `scramRound` on a 32-bit block
(Section V.C, Fig. 4). -/
def scram5 (p : Equiv.Perm (Fin 32)) (s : Fin 8 → Equiv.Perm (Cslib.BitString 4))
    (x : Cslib.BitString 32) : Cslib.BitString 32 :=
  (scramRound p s)^[5] x

/-- Expansion of a 32-bit message key into 256 bits by applying `Scram-5` eight times in sequence
and concatenating the eight 32-bit outputs (Section V.C, Fig. 5). -/
def scramExpand (p : Equiv.Perm (Fin 32)) (s : Fin 8 → Equiv.Perm (Cslib.BitString 4))
    (msgKey : Cslib.BitString 32) : Cslib.BitString 256 :=
  fun i ↦ ((scram5 p s)^[i.val / 32 + 1] msgKey) ⟨i.val % 32, by omega⟩

/-- The PALS Session Key Generator (Section V.C, Fig. 5): bitwise XOR of the 256-bit main key
with the 256-bit output of eight sequential `Scram-5` evaluations on the 32-bit message key. -/
def sessionKeyGen (p : Equiv.Perm (Fin 32)) (s : Fin 8 → Equiv.Perm (Cslib.BitString 4))
    (mainKey : Cslib.BitString 256) (msgKey : Cslib.BitString 32) : Cslib.BitString 256 :=
  fun i ↦ mainKey i ^^ scramExpand p s msgKey i

/-- The 32-bit P-box layer is a bijection on `BitString 32`. -/
theorem pboxApply_bijective (p : Equiv.Perm (Fin 32)) : Function.Bijective (pboxApply p) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨fun i ↦ y (p.symm i), ?_⟩⟩
  · funext i
    have hi := congrFun h (p.symm i)
    simpa [pboxApply] using hi
  · funext i
    simp [pboxApply]

/-- The layer of eight `4 × 4` bijective S-boxes is a bijection on `BitString 32`. -/
theorem sboxLayer4_bijective (s : Fin 8 → Equiv.Perm (Cslib.BitString 4)) :
    Function.Bijective (sboxLayer4 s) := by
  let inv : Cslib.BitString 32 → Cslib.BitString 32 := fun y i ↦
    let blk : Fin 8 := ⟨i.val / 4, by omega⟩
    let off : Fin 4 := ⟨i.val % 4, by omega⟩
    (s blk).symm (fun r : Fin 4 ↦ y ⟨4 * blk.val + r.val, by omega⟩) off
  have hleft : Function.LeftInverse inv (sboxLayer4 s) := by
    intro x
    funext i
    dsimp only [inv, sboxLayer4]
    have hfun : (fun r : Fin 4 ↦
        (s ⟨(4 * (i.val / 4) + r.val) / 4, by omega⟩
          (fun r' : Fin 4 ↦ x ⟨4 * ((4 * (i.val / 4) + r.val) / 4) + r'.val, by omega⟩))
          ⟨(4 * (i.val / 4) + r.val) % 4, by omega⟩) =
        s ⟨i.val / 4, by omega⟩ (fun r' : Fin 4 ↦ x ⟨4 * (i.val / 4) + r'.val, by omega⟩) := by
      funext r
      have hdiv : (4 * (i.val / 4) + r.val) / 4 = i.val / 4 := by omega
      have hmod : (4 * (i.val / 4) + r.val) % 4 = r.val := by omega
      have hblk : (⟨(4 * (i.val / 4) + r.val) / 4, by omega⟩ : Fin 8) =
          ⟨i.val / 4, by omega⟩ := Fin.ext hdiv
      have hoff : (⟨(4 * (i.val / 4) + r.val) % 4, by omega⟩ : Fin 4) = r := Fin.ext hmod
      rw [hblk, hoff]
      exact congrFun (congrArg (s ⟨i.val / 4, by omega⟩)
        (funext fun r' ↦ congrArg x (Fin.ext (by dsimp only; omega)))) r
    rw [hfun, Equiv.symm_apply_apply]
    exact congrArg x (Fin.ext (by dsimp only; omega))
  have hright : Function.RightInverse inv (sboxLayer4 s) := by
    intro y
    funext i
    dsimp only [inv, sboxLayer4]
    have hfun : (fun r : Fin 4 ↦
        ((s ⟨(4 * (i.val / 4) + r.val) / 4, by omega⟩).symm
          (fun r' : Fin 4 ↦ y ⟨4 * ((4 * (i.val / 4) + r.val) / 4) + r'.val, by omega⟩))
          ⟨(4 * (i.val / 4) + r.val) % 4, by omega⟩) =
        (s ⟨i.val / 4, by omega⟩).symm
          (fun r' : Fin 4 ↦ y ⟨4 * (i.val / 4) + r'.val, by omega⟩) := by
      funext r
      have hdiv : (4 * (i.val / 4) + r.val) / 4 = i.val / 4 := by omega
      have hmod : (4 * (i.val / 4) + r.val) % 4 = r.val := by omega
      have hblk : (⟨(4 * (i.val / 4) + r.val) / 4, by omega⟩ : Fin 8) =
          ⟨i.val / 4, by omega⟩ := Fin.ext hdiv
      have hoff : (⟨(4 * (i.val / 4) + r.val) % 4, by omega⟩ : Fin 4) = r := Fin.ext hmod
      rw [hblk, hoff]
      exact congrFun (congrArg (s ⟨i.val / 4, by omega⟩).symm
        (funext fun r' ↦ congrArg y (Fin.ext (by dsimp only; omega)))) r
    rw [hfun, Equiv.apply_symm_apply]
    exact congrArg y (Fin.ext (by dsimp only; omega))
  exact ⟨hleft.injective, hright.surjective⟩

/-- One SPN round `scramRound` is bijective on `BitString 32`. -/
theorem scramRound_bijective (p : Equiv.Perm (Fin 32))
    (s : Fin 8 → Equiv.Perm (Cslib.BitString 4)) :
    Function.Bijective (scramRound p s) :=
  (sboxLayer4_bijective s).comp (pboxApply_bijective p)

/-- **Section V.C**: `Scram-5` is a bijection on `BitString 32`. -/
theorem scram5_bijective (p : Equiv.Perm (Fin 32))
    (s : Fin 8 → Equiv.Perm (Cslib.BitString 4)) :
    Function.Bijective (scram5 p s) :=
  (scramRound_bijective p s).iterate 5

/-- For any fixed message key, `sessionKeyGen` is an involution in the 256-bit main key. -/
theorem sessionKeyGen_invol_mainKey (p : Equiv.Perm (Fin 32))
    (s : Fin 8 → Equiv.Perm (Cslib.BitString 4))
    (mainKey : Cslib.BitString 256) (msgKey : Cslib.BitString 32) :
    sessionKeyGen p s (sessionKeyGen p s mainKey msgKey) msgKey = mainKey := by
  exact xor_stream_involution (scramExpand p s msgKey) mainKey

/-- For any fixed message key, `sessionKeyGen` is a bijection on the 256-bit main key space. -/
theorem sessionKeyGen_bijective_mainKey (p : Equiv.Perm (Fin 32))
    (s : Fin 8 → Equiv.Perm (Cslib.BitString 4)) (msgKey : Cslib.BitString 32) :
    Function.Bijective (fun mainKey ↦ sessionKeyGen p s mainKey msgKey) :=
  Function.Involutive.bijective (fun mk ↦ sessionKeyGen_invol_mainKey p s mk msgKey)

/-- For any fixed main key, distinct 32-bit message keys always produce distinct 256-bit session
keys (because the first 32-bit output block is `scram5 p s msgKey` XOR `mainKey[0..31]`). -/
theorem sessionKeyGen_injective_msgKey (p : Equiv.Perm (Fin 32))
    (s : Fin 8 → Equiv.Perm (Cslib.BitString 4)) (mainKey : Cslib.BitString 256) :
    Function.Injective (fun msgKey ↦ sessionKeyGen p s mainKey msgKey) := by
  intro m₁ m₂ h
  apply (scram5_bijective p s).1
  funext j
  have hj := congrFun h ⟨j.val, by omega⟩
  dsimp only [sessionKeyGen, scramExpand] at hj
  have hdiv : j.val / 32 = 0 := by omega
  have hmod : j.val % 32 = j.val := Nat.mod_eq_of_lt j.isLt
  have hfin : (⟨j.val % 32, by omega⟩ : Fin 32) = j := Fin.ext hmod
  rw [hdiv, hfin] at hj
  simp only [zero_add, Function.iterate_one] at hj
  cases hmk : mainKey ⟨j.val, by omega⟩ <;> simp_all

/-! ### 4. Section V.D: Initial Vector Generator -/

/-- Two-bit S-box selector mapping `(b0, b1)` to `{0, 1, 2, 3}` via `00 ↦ 0, 01 ↦ 1, 10 ↦ 2,
11 ↦ 3` (Sections V.D and VI). -/
def ivSBoxSelect (b0 b1 : Bool) : Fin 4 :=
  ⟨2 * b0.toNat + b1.toNat, by cases b0 <;> cases b1 <;> decide⟩

/-- The two-bit S-box selector `ivSBoxSelect` is a bijection `Bool × Bool → Fin 4`. -/
theorem ivSBoxSelect_bijective :
    Function.Bijective (fun p : Bool × Bool ↦ ivSBoxSelect p.1 p.2) := by
  constructor
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [ivSBoxSelect]
  · intro k
    fin_cases k
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(true, true), rfl⟩

/-- Convert a list of bits back to a `BitString n` (defaulting to `false` past the end). -/
private def ofListBits (n : ℕ) (l : List Bool) : Cslib.BitString n :=
  fun i ↦ l.getD i.val false

/-- One 8-bit clock of the Section V.D IV generator: stages 128 and 129 (0-based indices `127`
and `128`) select one of the four `8 × 8` S-boxes; the 256-bit LFSR steps 8 times via
`Cslib.Crypto.PRG.LFSR.step` to produce 8 bits, which pass through the selected S-box. -/
def ivClock (taps256 : Cslib.BitString 256)
    (sboxes8 : Fin 4 → Cslib.BitString 8 → Cslib.BitString 8)
    (st : Cslib.BitString 256) : Cslib.BitString 8 × Cslib.BitString 256 :=
  let idx := ivSBoxSelect (st ⟨127, by decide⟩) (st ⟨128, by decide⟩)
  let tList := List.ofFn taps256
  let sList := List.ofFn st
  let rawList := Cslib.Crypto.PRG.LFSR.output tList 8 sList
  let nextList := (Cslib.Crypto.PRG.LFSR.step tList)^[8] sList
  (sboxes8 idx (ofListBits 8 rawList), ofListBits 256 nextList)

/-- Advance the IV generator state by `k` clocks without recording output (used for the `40`-clock
/ `320`-bit warm-up discard in Section V.D). -/
def ivAdvance (taps256 : Cslib.BitString 256)
    (sboxes8 : Fin 4 → Cslib.BitString 8 → Cslib.BitString 8) :
    ℕ → Cslib.BitString 256 → Cslib.BitString 256
  | 0, st => st
  | k + 1, st => ivAdvance taps256 sboxes8 k (ivClock taps256 sboxes8 st).2

/-- The Section V.D 1600-bit Initial Vector generator: warm up the 256-bit LFSR from the session
key for `40` clocks (`320` discarded bits), then collect the next `200` clocks (`1600` bits). -/
def ivGen (taps256 : Cslib.BitString 256) (sboxes8 : Fin 4 → Cslib.BitString 8 → Cslib.BitString 8)
    (sessionKey : Cslib.BitString 256) : Cslib.BitString ivLen :=
  let warm := ivAdvance taps256 sboxes8 ivDiscardClocks sessionKey
  fun i ↦
    let blk : ℕ := i.val / 8
    let off : Fin 8 := ⟨i.val % 8, by omega⟩
    (ivClock taps256 sboxes8 (ivAdvance taps256 sboxes8 blk warm)).1 off

/-! ### 5. Section V.E: 163-Window Keystream Generator Initializer (Bijection Proof) -/

/-- The `k`-th 3-bit initialization window (`{k+1, k+2, k+3}` in 1-based numbering, `0 ≤ k < 163`)
extracted from the first `165` bits of the 256-bit session key, interpreted in `{0, …, 7}` to
select one of the 8 LFSRs (Section V.E). -/
def initWindowTarget (sk : Cslib.BitString 256) (k : Fin initWindowCount) : Fin 8 :=
  have hk : k.val < 163 := k.isLt
  ⟨4 * (sk ⟨k.val, by omega⟩).toNat + 2 * (sk ⟨k.val + 1, by omega⟩).toNat +
    (sk ⟨k.val + 2, by omega⟩).toNat, by
    cases sk ⟨k.val, by omega⟩ <;> cases sk ⟨k.val + 1, by omega⟩ <;>
      cases sk ⟨k.val + 2, by omega⟩ <;> decide⟩

/-- The set of window indices `k : Fin 163` targeting LFSR `i : Fin 8`. -/
def initWindowFiber (sk : Cslib.BitString 256) (i : Fin 8) : Finset (Fin initWindowCount) :=
  Finset.univ.filter fun k ↦ initWindowTarget sk k = i

/-- Number of the first `163` IV bits assigned to LFSR `i` by the 3-bit windows of `sk`. -/
def initUsedCount (sk : Cslib.BitString 256) (i : Fin 8) : ℕ :=
  #(initWindowFiber sk i)

/-- Number of remaining empty stages of LFSR `i` filled sequentially by the remaining `1437` IV
bits. -/
def initRemCount (sk : Cslib.BitString 256) (i : Fin 8) : ℕ :=
  lfsrLengths i - initUsedCount sk i

/-- Every LFSR receives at most `163` bits from the window phase, hence never overflows its length
`lfsrLengths i ≥ 163`. -/
theorem initUsedCount_le_lfsrLengths (sk : Cslib.BitString 256) (i : Fin 8) :
    initUsedCount sk i ≤ lfsrLengths i := by
  have h1 : initUsedCount sk i ≤ initWindowCount := by
    calc
      #(initWindowFiber sk i) ≤ #(Finset.univ : Finset (Fin initWindowCount)) :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = initWindowCount := by simp
  exact le_trans h1 (initWindowCount_le_lfsrLengths i)

/-- The counts of window-assigned bits across the 8 LFSRs sum to `163`. -/
theorem sum_initUsedCount (sk : Cslib.BitString 256) :
    ∑ i : Fin 8, initUsedCount sk i = initWindowCount := by
  unfold initUsedCount initWindowFiber
  have h := Finset.card_eq_sum_card_fiberwise (f := initWindowTarget sk)
    (s := (Finset.univ : Finset (Fin initWindowCount))) (t := (Finset.univ : Finset (Fin 8)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

/-- The counts of remaining empty LFSR stages across the 8 LFSRs sum to `1437`. -/
theorem sum_initRemCount (sk : Cslib.BitString 256) :
    ∑ i : Fin 8, initRemCount sk i = initRemainderBits := by
  unfold initRemCount
  have hsum : ∑ i : Fin 8, (lfsrLengths i - initUsedCount sk i) +
      ∑ i : Fin 8, initUsedCount sk i = ∑ i : Fin 8, lfsrLengths i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Nat.sub_add_cancel (initUsedCount_le_lfsrLengths sk i)
  rw [sum_initUsedCount, sum_lfsrLengths] at hsum
  have h1600 : initWindowCount + initRemainderBits = ivLen := pals_bitcount_identities.2.2
  omega

/-- Prefix sum of `m : Fin 8 → ℕ` strictly before index `i`. -/
private def prefixSum8 (m : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), m j

private theorem prefixSum8_add_le (m : Fin 8 → ℕ) (i : Fin 8) :
    prefixSum8 m i + m i ≤ ∑ j : Fin 8, m j := by
  unfold prefixSum8
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  rw [add_comm, ← Finset.sum_insert hnotmem]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem prefixSum8_add_le_of_lt (m : Fin 8 → ℕ) {i₁ i₂ : Fin 8} (h : i₁ < i₂) :
    prefixSum8 m i₁ + m i₁ ≤ prefixSum8 m i₂ := by
  unfold prefixSum8
  have hnotmem : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
  rw [add_comm, ← Finset.sum_insert hnotmem]
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | hxlt
  · exact h
  · exact lt_trans hxlt h

/-- Inverse placement map of Section V.E: maps each LFSR stage `⟨i, s⟩` in the 8-LFSR bank to the
exact index in `Fin 1600` of the IV bit loaded into that stage.
* Stages `s < initUsedCount sk i` receive the `s`-th window bit targeting LFSR `i`
  (indices `< 163`).
* Stages `s ≥ initUsedCount sk i` receive the remaining `1437` IV bits sequentially across LFSRs
  `0, 1, …, 7` (indices `163..1599`). -/
def initPlacementInv (sk : Cslib.BitString 256) (pos : Σ i : Fin 8, Fin (lfsrLengths i)) :
    Fin ivLen :=
  let i := pos.1
  let s := pos.2
  if hs : s.val < initUsedCount sk i then
    let k : Fin initWindowCount := (initWindowFiber sk i).orderEmbOfFin rfl ⟨s.val, hs⟩
    ⟨k.val, by
      have hk : k.val < 163 := k.isLt
      change k.val < 1600
      omega⟩
  else
    ⟨initWindowCount + prefixSum8 (initRemCount sk) i + (s.val - initUsedCount sk i), by
      have h1 : prefixSum8 (initRemCount sk) i + initRemCount sk i ≤ initRemainderBits := by
        rw [← sum_initRemCount sk]
        exact prefixSum8_add_le (initRemCount sk) i
      have h2 : s.val - initUsedCount sk i < initRemCount sk i := by
        have hs_lt : s.val < lfsrLengths i := s.isLt
        unfold initRemCount
        omega
      have h3 : initWindowCount + initRemainderBits = ivLen := pals_bitcount_identities.2.2
      omega⟩

/-- **Section V.E**: `initPlacementInv sk` is injective for every 256-bit session key `sk`. -/
theorem initPlacementInv_injective (sk : Cslib.BitString 256) :
    Function.Injective (initPlacementInv sk) := by
  intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
  have hval := congrArg Fin.val h
  unfold initPlacementInv at hval
  dsimp only at hval
  split_ifs at hval with h1 h2 h2
  · dsimp only at hval
    set k₁ : Fin initWindowCount := (initWindowFiber sk i₁).orderEmbOfFin rfl ⟨s₁.val, h1⟩
    set k₂ : Fin initWindowCount := (initWindowFiber sk i₂).orderEmbOfFin rfl ⟨s₂.val, h2⟩
    have hk : k₁ = k₂ := Fin.ext hval
    have hm1 : k₁ ∈ initWindowFiber sk i₁ := Finset.orderEmbOfFin_mem _ rfl ⟨s₁.val, h1⟩
    have hm2 : k₂ ∈ initWindowFiber sk i₂ := Finset.orderEmbOfFin_mem _ rfl ⟨s₂.val, h2⟩
    have hi : i₁ = i₂ := by
      have ht1 : initWindowTarget sk k₁ = i₁ := (Finset.mem_filter.mp hm1).2
      have ht2 : initWindowTarget sk k₂ = i₂ := (Finset.mem_filter.mp hm2).2
      rw [← ht1, hk, ht2]
    subst hi
    have hs : (⟨s₁.val, h1⟩ : Fin (initUsedCount sk i₁)) = ⟨s₂.val, h2⟩ :=
      ((initWindowFiber sk i₁).orderEmbOfFin rfl).injective hk
    have hsval : s₁.val = s₂.val := congrArg (Fin.val (n := initUsedCount sk i₁)) hs
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hsval))
  · dsimp only at hval
    have hlt : ((initWindowFiber sk i₁).orderEmbOfFin rfl ⟨s₁.val, h1⟩ : Fin initWindowCount).val <
        initWindowCount := Fin.isLt _
    omega
  · dsimp only at hval
    have hlt : ((initWindowFiber sk i₂).orderEmbOfFin rfl ⟨s₂.val, h2⟩ : Fin initWindowCount).val <
        initWindowCount := Fin.isLt _
    omega
  · dsimp only at hval
    have hi : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · have hle := prefixSum8_add_le_of_lt (initRemCount sk) hlt
        have hrem : s₁.val - initUsedCount sk i₁ < initRemCount sk i₁ := by
          have hs₁ : s₁.val < lfsrLengths i₁ := s₁.isLt
          unfold initRemCount; omega
        omega
      · exact heq
      · have hle := prefixSum8_add_le_of_lt (initRemCount sk) hgt
        have hrem : s₂.val - initUsedCount sk i₂ < initRemCount sk i₂ := by
          have hs₂ : s₂.val < lfsrLengths i₂ := s₂.isLt
          unfold initRemCount; omega
        omega
    subst hi
    have hs : s₁ = s₂ := Fin.ext (by omega)
    exact Sigma.ext rfl (heq_of_eq hs)

/-- **Section V.E Main Initialization Theorem**: for every 256-bit session key `sk`, the
163-window + 1437-remainder placement map is a bijection between the 1600 LFSR bank stages and
the 1600 IV bit positions (no collisions, no overflows, no uninitialized stages). -/
theorem initPlacementInv_bijective (sk : Cslib.BitString 256) :
    Function.Bijective (initPlacementInv sk) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨initPlacementInv_injective sk, ?_⟩
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_lfsrLengths

/-- State of the eight PALS keystream LFSRs (total `1600` bits). -/
abbrev BankState : Type := ∀ i : Fin 8, Cslib.BitString (lfsrLengths i)

/-- Initialize the 8-LFSR bank from a 256-bit session key `sk` and 1600-bit initial vector `iv`
according to Section V.E. -/
def initBank (sk : Cslib.BitString 256) (iv : Cslib.BitString ivLen) : BankState :=
  fun i s ↦ iv (initPlacementInv sk ⟨i, s⟩)

/-- **Section V.E**: for every fixed 256-bit session key `sk`, `initBank sk` is a bijection from
1600-bit IVs to `BankState`. -/
theorem initBank_bijective (sk : Cslib.BitString 256) : Function.Bijective (initBank sk) := by
  let e := Equiv.ofBijective (initPlacementInv sk) (initPlacementInv_bijective sk)
  refine ⟨fun iv₁ iv₂ h ↦ ?_, fun st ↦ ⟨fun p ↦ st (e.symm p).1 (e.symm p).2, ?_⟩⟩
  · funext p
    have hp := congrFun (congrFun h (e.symm p).1) (e.symm p).2
    have hinv : initPlacementInv sk (e.symm p) = p := e.apply_symm_apply p
    simpa [initBank, hinv] using hp
  · funext i s
    simp only [initBank]
    have hinv : e.symm (initPlacementInv sk ⟨i, s⟩) = ⟨i, s⟩ := e.symm_apply_apply ⟨i, s⟩
    change st (e.symm (initPlacementInv sk ⟨i, s⟩)).1 (e.symm (initPlacementInv sk ⟨i, s⟩)).2 =
      st i s
    rw [hinv]

/-- **Section V.E Worked Example**: for every session key `sk` and IV `iv`, the very first IV bit
(`iv 0`) is placed in the first stage (`stage 0`) of the LFSR selected by the first 3-bit window
`initWindowTarget sk 0` (e.g., if the first window is `5`, `iv 0` goes to stage `0` of LFSR 6). -/
theorem initBank_first_window (sk : Cslib.BitString 256) (iv : Cslib.BitString ivLen) :
    let i₀ := initWindowTarget sk 0
    initBank sk iv i₀ ⟨0, by
      have h163 : 163 ≤ lfsrLengths i₀ := initWindowCount_le_lfsrLengths i₀
      omega⟩ = iv 0 := by
  intro i₀
  have hmem0 : (0 : Fin initWindowCount) ∈ initWindowFiber sk i₀ := by
    simp [initWindowFiber, i₀]
  have hpos : 0 < initUsedCount sk i₀ := Finset.card_pos.mpr ⟨0, hmem0⟩
  have hmin : (initWindowFiber sk i₀).orderEmbOfFin rfl ⟨0, hpos⟩ = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    let e := (initWindowFiber sk i₀).orderIsoOfFin rfl
    let idx : Fin #(initWindowFiber sk i₀) := e.symm ⟨0, hmem0⟩
    have hle : (⟨0, hpos⟩ : Fin #(initWindowFiber sk i₀)) ≤ idx := Nat.zero_le idx.val
    have hmono := ((initWindowFiber sk i₀).orderEmbOfFin rfl).monotone hle
    have heval : (initWindowFiber sk i₀).orderEmbOfFin rfl idx = 0 := by
      change (e (e.symm ⟨0, hmem0⟩)).val = 0
      rw [e.apply_symm_apply]
    exact hmono.trans_eq heval
  unfold initBank initPlacementInv
  dsimp only
  simp only [hpos, ↓reduceDIte, hmin]
  rfl

/-- Section V.E resynchronization for subsequent message keys: bitwise XOR of the 1600-bit IV
sequentially across the stages of LFSRs `0, …, 7`. -/
def resyncBank (st : BankState) (iv : Cslib.BitString ivLen) : BankState :=
  fun i s ↦
    let idx : Fin ivLen := ⟨prefixSum8 lfsrLengths i + s.val, by
      have h := prefixSum8_add_le lfsrLengths i
      rw [sum_lfsrLengths] at h
      omega⟩
    st i s ^^ iv idx

/-- Resynchronization `resyncBank · iv` is an involution (and hence bijective) on `BankState`. -/
theorem resyncBank_invol (st : BankState) (iv : Cslib.BitString ivLen) :
    resyncBank (resyncBank st iv) iv = st := by
  funext i s
  unfold resyncBank
  dsimp only
  cases st i s <;> cases iv _ <;> rfl

/-- Resynchronization `resyncBank · iv` is a bijection on `BankState`. -/
theorem resyncBank_bijective (iv : Cslib.BitString ivLen) :
    Function.Bijective (fun st ↦ resyncBank st iv) :=
  Function.Involutive.bijective (fun st ↦ resyncBank_invol st iv)

/-! ### 6. Section VI: Irregular Majority Clock Control and Keystream Generator -/

/-- Section VI S-box selector for the keystream generator: XOR of outputs of LFSRs 1, 3, 5, 7
(0-based `0, 2, 4, 6`) forms the left (MSB) bit, and XOR of LFSRs 2, 4, 6, 8 (`1, 3, 5, 7`) forms
the right (LSB) bit, selecting one of the four `8 × 8` S-boxes. -/
def keystreamSBoxSelect (out : Cslib.BitString 8) : Fin 4 :=
  ivSBoxSelect (out 0 ^^ out 2 ^^ out 4 ^^ out 6) (out 1 ^^ out 3 ^^ out 5 ^^ out 7)

/-- **Section VI**: the keystream S-box selector is perfectly balanced — each of the 4 S-boxes is
chosen by exactly `64` of the `256` possible 8-bit LFSR output vectors. -/
theorem keystreamSBoxSelect_balanced (k : Fin 4) :
    #{out : Cslib.BitString 8 | keystreamSBoxSelect out = k} = 64 := by
  let b0 : Bool := decide (k.val / 2 = 1)
  let b1 : Bool := decide (k.val % 2 = 1)
  have hk_eq : k = ivSBoxSelect b0 b1 := by
    fin_cases k <;> decide
  have hbij : Fintype.card {out : Cslib.BitString 8 // keystreamSBoxSelect out = k} =
      Fintype.card (Cslib.BitString 6) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨out, _⟩ i ↦ out ⟨i.val + 2, by omega⟩
        invFun := fun r ↦
          ⟨fun j ↦
            if h0 : j.val = 0 then b0 ^^ r 0 ^^ r 2 ^^ r 4
            else if h1 : j.val = 1 then b1 ^^ r 1 ^^ r 3 ^^ r 5
            else r ⟨j.val - 2, by omega⟩, by
            rw [hk_eq]
            unfold keystreamSBoxSelect
            congr 1
            · change ((b0 ^^ r 0 ^^ r 2 ^^ r 4) ^^ r 0 ^^ r 2 ^^ r 4) = b0
              cases b0 <;> cases r 0 <;> cases r 2 <;> cases r 4 <;> rfl
            · change ((b1 ^^ r 1 ^^ r 3 ^^ r 5) ^^ r 1 ^^ r 3 ^^ r 5) = b1
              cases b1 <;> cases r 1 <;> cases r 3 <;> cases r 5 <;> rfl⟩
        left_inv := by
          intro ⟨out, hout⟩
          apply Subtype.ext
          funext j
          rw [hk_eq] at hout
          have hpair : (out 0 ^^ out 2 ^^ out 4 ^^ out 6, out 1 ^^ out 3 ^^ out 5 ^^ out 7) =
              (b0, b1) := ivSBoxSelect_bijective.1 hout
          have hL : (out 0 ^^ out 2 ^^ out 4 ^^ out 6) = b0 := congrArg Prod.fst hpair
          have hR : (out 1 ^^ out 3 ^^ out 5 ^^ out 7) = b1 := congrArg Prod.snd hpair
          fin_cases j
          · change (b0 ^^ out 2 ^^ out 4 ^^ out 6) = out 0
            rw [← hL]
            cases out 0 <;> cases out 2 <;> cases out 4 <;> cases out 6 <;> rfl
          · change (b1 ^^ out 3 ^^ out 5 ^^ out 7) = out 1
            rw [← hR]
            cases out 1 <;> cases out 3 <;> cases out 5 <;> cases out 7 <;> rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
        right_inv := by
          intro r
          funext i
          fin_cases i <;> rfl }
  rw [← Fintype.card_subtype]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  decide

/-- Section VI majority clock-control rule on the 8-bit S-box output `ctrl` (with `ctrl 0` = MSB
for LFSR 1 and `ctrl 7` = LSB for LFSR 8):
* if strictly more than 4 bits of `ctrl` are `true`, clock the LFSRs where `ctrl i = true`;
* if strictly fewer than 4 bits of `ctrl` are `true`, clock the LFSRs where `ctrl i = false`;
* on an exact 4-4 tie, clock all 8 LFSRs. -/
def clockMask (ctrl : Cslib.BitString 8) : Cslib.BitString 8 :=
  let ones := #{i : Fin 8 | ctrl i = true}
  if ones = 4 then fun _ ↦ true
  else if 4 < ones then ctrl
  else fun i ↦ !ctrl i

/-- **Section VI**: at least `5` of the `8` LFSRs are clocked on every step of PALS. -/
theorem five_le_card_clockMask (ctrl : Cslib.BitString 8) :
    5 ≤ #{i : Fin 8 | clockMask ctrl i = true} := by
  unfold clockMask
  set ones := #{i : Fin 8 | ctrl i = true}
  have hcomp : #{i : Fin 8 | (!ctrl i) = true} + ones = 8 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 8 ↦ (!ctrl i) = true)
        (Finset.univ.filter fun i : Fin 8 ↦ ctrl i = true) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi1 hi2
      rw [hi1] at hi2
      exact Bool.false_ne_true hi2
    have hunion : (Finset.univ.filter fun i : Fin 8 ↦ (!ctrl i) = true) ∪
        (Finset.univ.filter fun i : Fin 8 ↦ ctrl i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases ctrl i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  split_ifs with h4 hgt
  · simp
  · omega
  · change 5 ≤ #{i : Fin 8 | (!ctrl i) = true}
    omega

/-- **Section VI**: in the 4-4 equality tie case, all eight LFSRs are clocked. -/
theorem clockMask_of_tie {ctrl : Cslib.BitString 8}
    (h : #{i : Fin 8 | ctrl i = true} = 4) (i : Fin 8) :
    clockMask ctrl i = true := by
  unfold clockMask
  simp [h]

/-- The majority clock-control rule is invariant under complementing all 8 bits of `ctrl`. -/
theorem clockMask_not (ctrl : Cslib.BitString 8) :
    clockMask (fun i ↦ !ctrl i) = clockMask ctrl := by
  have hcomp : #{i : Fin 8 | (!ctrl i) = true} + #{i : Fin 8 | ctrl i = true} = 8 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 8 ↦ (!ctrl i) = true)
        (Finset.univ.filter fun i : Fin 8 ↦ ctrl i = true) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi1 hi2
      rw [hi1] at hi2
      exact Bool.false_ne_true hi2
    have hunion : (Finset.univ.filter fun i : Fin 8 ↦ (!ctrl i) = true) ∪
        (Finset.univ.filter fun i : Fin 8 ↦ ctrl i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases ctrl i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  have hcomp' : #{x : Fin 8 | (fun i ↦ !ctrl i) x = true} + #{i : Fin 8 | ctrl i = true} = 8 :=
    hcomp
  unfold clockMask
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6
  · rfl
  · omega
  · omega
  · omega
  · omega
  · funext i; simp
  · omega
  · funext i; simp
  · omega

/-- **Section VI Worked Example**: on the S-box output `10111001`, the majority rule clocks
LFSRs 1, 3, 4, 5, and 8 (0-based indices `0, 2, 3, 4, 7`) and holds LFSRs 2, 6, and 7 fixed. -/
theorem clockMask_paper_example :
    clockMask ![true, false, true, true, true, false, false, true] =
      ![true, false, true, true, true, false, false, true] := by
  decide

/-! ### 7. Concrete Witness of a 9-Variable 2-Resilient Degree-6 Filter Function -/

/-- Explicit 9-variable Boolean function `f(x) = x₀ ⊕ x₁ ⊕ x₂ ⊕ (x₃ ∧ x₄ ∧ x₅ ∧ x₆ ∧ x₇ ∧ x₈)`,
witnessing the Section VI filter-function parameters (9 input variables, correlation-immunity
order `2`, balanced / `2`-resilient, and algebraic degree `6`, meeting Siegenthaler's upper bound
`9 - 2 - 1 = 6`). -/
def palsFilterExample (x : Cslib.BitString 9) : Bool :=
  x 0 ^^ x 1 ^^ x 2 ^^ (x 3 && x 4 && x 5 && x 6 && x 7 && x 8)

/-- `palsFilterExample` is `2`-resilient (balanced and correlation-immune of order `2`). -/
theorem palsFilterExample_isResilient : IsResilient 2 palsFilterExample := by
  rw [isResilient_iff_fourierCoeff_eq_zero]
  intro S hS
  rw [fourierCoeff_signVal_eq_walshSum]
  have hzero : walshSum palsFilterExample S = 0 := by
    have hex : ∃ k : Fin 9, k.val < 3 ∧ k ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : ({0, 1, 2} : Finset (Fin 9)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hall 0 (by decide)
        · exact hall 1 (by decide)
        · exact hall 2 (by decide)
      have hcard : 3 ≤ #S := by
        calc
          3 = #({0, 1, 2} : Finset (Fin 9)) := by decide
          _ ≤ #S := Finset.card_le_card hsub
      omega
    obtain ⟨k, hk3, hkS⟩ := hex
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
      have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases this with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    let σ : Cslib.BitString 9 → Cslib.BitString 9 := fun x ↦ Function.update x k (!x k)
    have hinv : ∀ x, σ (σ x) = x := by
      intro x
      funext i
      by_cases hi : i = k
      · subst hi; simp [σ]
      · simp [σ, Function.update_of_ne hi]
    have hflip : ∀ x, palsFilterExample (σ x) = !palsFilterExample x := by
      intro x
      rcases hk_cases with rfl | rfl | rfl
      · unfold palsFilterExample σ
        simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne]
        cases x 0 <;> cases x 1 <;> cases x 2 <;>
          cases (x 3 && x 4 && x 5 && x 6 && x 7 && x 8) <;> rfl
      · unfold palsFilterExample σ
        simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne]
        cases x 0 <;> cases x 1 <;> cases x 2 <;>
          cases (x 3 && x 4 && x 5 && x 6 && x 7 && x 8) <;> rfl
      · unfold palsFilterExample σ
        simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne]
        cases x 0 <;> cases x 1 <;> cases x 2 <;>
          cases (x 3 && x 4 && x 5 && x 6 && x 7 && x 8) <;> rfl
    have hchi : ∀ x, Cslib.BitString.chi ℤ S (σ x) = Cslib.BitString.chi ℤ S x := by
      intro x
      simp only [Cslib.BitString.chi_eq_neg_one_pow_parityOn, Cslib.parityOn]
      have hfilt : S.filter (fun i ↦ σ x i = true) = S.filter (fun i ↦ x i = true) := by
        refine Finset.filter_congr fun i hi ↦ ?_
        have hne : i ≠ k := fun h ↦ hkS (h ▸ hi)
        simp [σ, Function.update_of_ne hne]
      rw [hfilt]
    have hneg : walshSum palsFilterExample S = -walshSum palsFilterExample S := by
      rw [walshSum_eq_sum]
      let e : Cslib.BitString 9 ≃ Cslib.BitString 9 := ⟨σ, σ, hinv, hinv⟩
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (if palsFilterExample (σ x) then (-1 : ℤ) else 1) *
          Cslib.BitString.chi ℤ S (σ x) =
        -((if palsFilterExample x then (-1 : ℤ) else 1) * Cslib.BitString.chi ℤ S x)
      rw [hflip x, hchi x]
      cases palsFilterExample x <;>
        (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring)
    omega
  simp [hzero]

/-- The exact ANF of `palsFilterExample` consists of `{0}`, `{1}`, `{2}`, and `{3,4,5,6,7,8}`. -/
theorem anfCoeff_palsFilterExample (S : Finset (Fin 9)) :
    anfCoeff palsFilterExample S =
      if S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3, 4, 5, 6, 7, 8} then (1 : ZMod 2) else 0 := by
  let c : Finset (Fin 9) → ZMod 2 :=
    fun T ↦ if T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3, 4, 5, 6, 7, 8} then 1 else 0
  have heq : ∀ x : Cslib.BitString 9,
      toZMod2 palsFilterExample x =
        ∑ T : Finset (Fin 9), c T * Cslib.BitString.monomial (ZMod 2) T x := by
    intro x
    let bv : Bool → ZMod 2 := Cslib.BitString.bitVal (ZMod 2)
    have hsum : (∑ T : Finset (Fin 9), c T * Cslib.BitString.monomial (ZMod 2) T x) =
        bv (x 0) + bv (x 1) + bv (x 2) +
          bv (x 3) * bv (x 4) * bv (x 5) * bv (x 6) * bv (x 7) * bv (x 8) := by
      let A : Finset (Finset (Fin 9)) := {{0}, {1}, {2}, {3, 4, 5, 6, 7, 8}}
      have hsub : (∑ T : Finset (Fin 9), c T * Cslib.BitString.monomial (ZMod 2) T x) =
          ∑ T ∈ A, c T * Cslib.BitString.monomial (ZMod 2) T x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ A) fun T _ hTA ↦ ?_
        have hc0 : c T = 0 := by
          simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at hTA
          simp [c, hTA.1, hTA.2.1, hTA.2.2.1, hTA.2.2.2]
        rw [hc0, zero_mul]
      rw [hsub]
      have hd1 : ({0} : Finset (Fin 9)) ∉
          ({{1}, {2}, {3, 4, 5, 6, 7, 8}} : Finset (Finset (Fin 9))) := by decide
      have hd2 : ({1} : Finset (Fin 9)) ∉
          ({{2}, {3, 4, 5, 6, 7, 8}} : Finset (Finset (Fin 9))) := by decide
      have hd3 : ({2} : Finset (Fin 9)) ∉
          ({{3, 4, 5, 6, 7, 8}} : Finset (Finset (Fin 9))) := by decide
      simp only [A, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
        Finset.sum_singleton, c, true_or, or_true, ↓reduceIte, one_mul,
        Cslib.BitString.monomial, Finset.prod_singleton]
      have hprod : (∏ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)), bv (x i)) =
          bv (x 3) * bv (x 4) * bv (x 5) * bv (x 6) * bv (x 7) * bv (x 8) := by
        simp [Finset.prod_insert, mul_assoc]
      change bv (x 0) + (bv (x 1) + (bv (x 2) +
        ∏ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)), bv (x i))) = _
      rw [hprod]
      ring
    rw [hsum]
    rw [toZMod2_apply]
    unfold palsFilterExample
    have hbv : ∀ b : Bool, (if b then (1 : ZMod 2) else 0) = bv b := fun b ↦ rfl
    have hxor : ∀ a b : Bool, bv (a ^^ b) = bv a + bv b := by
      intro a b; cases a <;> cases b <;> decide
    have hand : ∀ a b : Bool, bv (a && b) = bv a * bv b := by
      intro a b; cases a <;> cases b <;> decide
    rw [hbv]
    simp only [hxor, hand]
  exact congrFun (anf_unique palsFilterExample c heq).symm S

/-- `palsFilterExample` has exact algebraic degree `6`. -/
theorem palsFilterExample_algDegree : algDegree palsFilterExample = 6 := by
  apply le_antisymm
  · rw [algDegree_le_iff]
    intro S hS
    rw [anfCoeff_palsFilterExample]
    split_ifs with h
    · rcases h with rfl | rfl | rfl | rfl <;> simp at hS
    · rfl
  · by_contra hlt
    have hle5 : algDegree palsFilterExample ≤ 5 := by omega
    have hzero := (algDegree_le_iff palsFilterExample 5).mp hle5 {3, 4, 5, 6, 7, 8} (by decide)
    simp [anfCoeff_palsFilterExample] at hzero

/-! ### 8. Section VI: Full PALS Keystream Generator Configuration, Step, and Encryption -/

/-- Configuration parameters of the PALS keystream generator (Section VI):
* four `8 × 8` S-boxes `sboxes8`,
* feedback tap masks `lfsrTaps` for the eight LFSRs of lengths `lfsrLengths i`,
* tap positions `filterTaps` routing 8 bank bits into each of the 8 nonlinear filter functions,
* eight 9-variable nonlinear filter Boolean functions `filterFns` (`F₁, …, F₈`). -/
@[ext]
structure PalsConfig where
  /-- The four `8 × 8`-bit S-boxes shared between the IV and keystream generators. -/
  sboxes8 : Fin 4 → Cslib.BitString 8 → Cslib.BitString 8
  /-- Feedback tap masks for the eight keystream LFSRs (from primitive feedback polynomials). -/
  lfsrTaps : ∀ i : Fin 8, Cslib.BitString (lfsrLengths i)
  /-- Stage tap selectors routing 8 LFSR-bank bits to each of the 8 filter functions `F₁, …, F₈`. -/
  filterTaps : Fin 8 → Fin 8 → Σ i : Fin 8, Fin (lfsrLengths i)
  /-- The eight 9-variable nonlinear filter functions `F₁, …, F₈`. -/
  filterFns : Fin 8 → Cslib.BooleanFunction 9

/-- Dynamic internal state of the PALS keystream generator: the 1600-bit 8-LFSR bank and the
1-bit combiner memory `h_{i-1}` (Section VI). -/
@[ext]
structure PalsState where
  /-- Current 1600-bit state of the eight LFSRs. -/
  bank : BankState
  /-- Single-bit memory state `h_{i-1}` of the output combiner `(g, h)`. -/
  mem : Bool

/-- Single step of one LFSR in the bank using `Cslib.Crypto.PRG.LFSR.step`. -/
def stepOneLFSR (i : Fin 8) (taps : Cslib.BitString (lfsrLengths i))
    (reg : Cslib.BitString (lfsrLengths i)) : Cslib.BitString (lfsrLengths i) :=
  ofListBits (lfsrLengths i) (Cslib.Crypto.PRG.LFSR.step (List.ofFn taps) (List.ofFn reg))

/-- One keystream-generation step of PALS (Section VI, Fig. 7):
1. Read the 8 LFSR output bits (stage `0` of each LFSR) and select S-box index
   `idx := keystreamSBoxSelect out`.
2. Evaluate `ctrl := cfg.sboxes8 idx out` and compute `mask := clockMask ctrl`.
3. Clock every LFSR `i` with `mask i = true` and hold the others fixed.
4. Evaluate the eight 9-variable filter functions `F_j` on 8 tapped bits of the updated bank plus
   the 9th variable `ctrl (Fin.rev j)` (LSB to `F₁`, …, MSB to `F₈`).
5. Apply the combiner `(palsG, palsH)` with the 1-bit memory `st.mem` to produce the next
   keystream bit `z` and updated memory bit `mem'`. -/
def palsStep (cfg : PalsConfig) (st : PalsState) : Bool × PalsState :=
  let out : Cslib.BitString 8 := fun i ↦ st.bank i ⟨0, by
    have h163 : 163 ≤ lfsrLengths i := initWindowCount_le_lfsrLengths i
    omega⟩
  let idx := keystreamSBoxSelect out
  let ctrl := cfg.sboxes8 idx out
  let mask := clockMask ctrl
  let nextBank : BankState := fun i ↦
    if mask i then stepOneLFSR i (cfg.lfsrTaps i) (st.bank i) else st.bank i
  let fOut : Cslib.BitString 8 := fun j ↦
    let x8 : Cslib.BitString 8 := fun k ↦
      let tap := cfg.filterTaps j k
      nextBank tap.1 tap.2
    cfg.filterFns j (snocBit x8 (ctrl (Fin.rev j)))
  let (z, nextMem) := palsCombinerStep fOut st.mem
  (z, ⟨nextBank, nextMem⟩)

/-- Run `palsStep` `k` times and return the resulting state. -/
def palsAdvance (cfg : PalsConfig) : ℕ → PalsState → PalsState
  | 0, st => st
  | k + 1, st => palsAdvance cfg k (palsStep cfg st).2

/-- Generate an `n`-bit PALS keystream from configuration `cfg` and initial state `st`. -/
def palsKeystream (cfg : PalsConfig) (st : PalsState) (n : ℕ) : Cslib.BitString n :=
  fun i ↦ (palsStep cfg (palsAdvance cfg i.val st)).1

/-- PALS stream encryption: bitwise XOR of an `n`-bit plaintext `m` with `palsKeystream`. -/
def palsEncrypt (cfg : PalsConfig) (st : PalsState) {n : ℕ} (m : Cslib.BitString n) :
    Cslib.BitString n :=
  fun i ↦ m i ^^ palsKeystream cfg st n i

/-- PALS stream decryption: bitwise XOR of an `n`-bit ciphertext `c` with `palsKeystream`. -/
def palsDecrypt (cfg : PalsConfig) (st : PalsState) {n : ℕ} (c : Cslib.BitString n) :
    Cslib.BitString n :=
  fun i ↦ c i ^^ palsKeystream cfg st n i

/-- **Section VI Encryption/Decryption Correctness**: decrypting a PALS ciphertext with the same
configuration and initial state recovers the exact plaintext. -/
theorem palsDecrypt_palsEncrypt (cfg : PalsConfig) (st : PalsState) {n : ℕ}
    (m : Cslib.BitString n) :
    palsDecrypt cfg st (palsEncrypt cfg st m) = m :=
  xor_stream_involution (palsKeystream cfg st n) m

/-- Symmetrically, encrypting a decrypted ciphertext recovers the ciphertext. -/
theorem palsEncrypt_palsDecrypt (cfg : PalsConfig) (st : PalsState) {n : ℕ}
    (c : Cslib.BitString n) :
    palsEncrypt cfg st (palsDecrypt cfg st c) = c :=
  xor_stream_involution (palsKeystream cfg st n) c

/-- Unconditional non-degenerate witness inhabiting `PalsConfig` and `PalsState`: nontrivial
bijective S-boxes, dense taps, the concrete `2`-resilient degree-`6` filter `palsFilterExample`,
and a nonzero initial state initialized from a concrete session key and IV. -/
theorem palsConfig_nondegenerate_witness :
    ∃ (cfg : PalsConfig) (st : PalsState),
      (∀ idx, Function.Bijective (cfg.sboxes8 idx)) ∧
      (∀ j, IsResilient 2 (cfg.filterFns j) ∧ algDegree (cfg.filterFns j) = 6) ∧
      st.bank ≠ (fun _ _ ↦ false) := by
  let sbox : Fin 4 → Cslib.BitString 8 → Cslib.BitString 8 :=
    fun idx x i ↦ x i ^^ decide (i.val = idx.val)
  let cfg : PalsConfig :=
    { sboxes8 := sbox
      lfsrTaps := fun _ j ↦ decide (j.val % 2 = 0)
      filterTaps := fun j k ↦ ⟨k, ⟨j.val, by
        have h163 : 163 ≤ lfsrLengths k := initWindowCount_le_lfsrLengths k
        omega⟩⟩
      filterFns := fun _ ↦ palsFilterExample }
  let sk : Cslib.BitString 256 := fun i ↦ decide (i.val % 3 = 0)
  let iv : Cslib.BitString ivLen := fun i ↦ decide (i.val = 0)
  let st : PalsState := ⟨initBank sk iv, false⟩
  refine ⟨cfg, st, ?_, ?_, ?_⟩
  · intro idx
    exact Function.Involutive.bijective fun x ↦ by
      funext i
      dsimp only [cfg, sbox]
      cases x i <;> cases decide (i.val = idx.val) <;> rfl
  · intro _
    exact ⟨palsFilterExample_isResilient, palsFilterExample_algDegree⟩
  · intro hzero
    have h0 := initBank_first_window sk iv
    dsimp only at h0
    have hbank0 := congrFun (congrFun hzero (initWindowTarget sk 0))
      ⟨0, by
        have h163 : 163 ≤ lfsrLengths (initWindowTarget sk 0) :=
          initWindowCount_le_lfsrLengths (initWindowTarget sk 0)
        omega⟩
    dsimp only [st] at hbank0
    rw [h0] at hbank0
    have hiv0 : iv 0 = true := rfl
    rw [hiv0] at hbank0
    exact Bool.false_ne_true hbank0.symm

end Papers.arxiv_1807_01115
