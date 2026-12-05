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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1812_03314.KeyArbitration
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Key Search Process, Known-Plaintext Success Condition, and Distributed Attack Correctness

Formalization of the symmetric block-cipher brute-force model, known-plaintext success condition,
Key Arbitration Agent (KAA) sequential search and stop-sign mechanism, parallel distributed IoT
Lotto soundness/completeness/unique-recovery theorems, exact expected trial count under uniform
keys, and concrete non-degenerate block-cipher witnesses from Sections 2, 4, 4.2, and 4.3 of
Mohammed M. Alani, *IoT Lotto: Utilizing IoT Devices in Brute-Force Attacks* (`arXiv:1812.03314`,
`main.tex`, lines 85–90, 112, 128–131).

## Main definitions

- `Papers.arxiv_1812_03314.blockCipherScheme`: canonical embedding of a deterministic symmetric
  block cipher `E : BitString u → Equiv.Perm D` into
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- `Papers.arxiv_1812_03314.keyMatches`: known-plaintext decryption success predicate
  `(E k).symm c = p` for a symmetric block cipher `E : BitString u → Equiv.Perm D`
  (`main.tex:131`).
- `Papers.arxiv_1812_03314.kaaSearchLoop` and `Papers.arxiv_1812_03314.kaaSearch`: the KAA
  key-generation, decryption, and stop-sign loop scanning `[first, last]` by adding `1#u`
  (`main.tex:112, 128-129`).
- `Papers.arxiv_1812_03314.kaaStepsLoop` and `Papers.arxiv_1812_03314.kaaSteps`: exact number
  of decryption trials executed by a KAA before stopping.
- `Papers.arxiv_1812_03314.xorBlockCipher`: concrete XOR block cipher on `BitString u` using
  `Cslib.BitString` arithmetic.

## Main results

- `Papers.arxiv_1812_03314.keyMatches_iff_scheme_dec`: equivalence between `keyMatches` and
  decryption in `blockCipherScheme E`.
- `Papers.arxiv_1812_03314.kaaSearch_eq_find?`: equivalence between the iterative KAA loop and
  sequential scanning of `r.generateKeys`.
- `Papers.arxiv_1812_03314.kaaSearch_sound` and `kaaSearch_isSome_iff`: local soundness and
  completeness of each IoT device's KAA search (`main.tex:128-131`).
- `Papers.arxiv_1812_03314.iotLotto_complete` and `iotLotto_unique_recovery`: under any
  exclusive KDA partition, the distributed attack always finds a valid decryption key and recovers
  the unique target key on a unique device when `(p, c)` uniquely identifies `k₀`
  (`main.tex:104, 110-112, 128-131`).
- `Papers.arxiv_1812_03314.iotLotto_balanced_steps_le` and
  `iotLotto_balanced_avg_steps_of_dvd`: worst-case and exact uniform-key average trial counts per
  device across `n` parallel IoT devices.
- `Papers.arxiv_1812_03314.iotLotto_example_u4_n4`: concrete non-degenerate `u = 4, n = 4`
  execution recovering `0101` (`5#4`) on Device 1 in 2 trials.
-/

public section

namespace Papers.arxiv_1812_03314

open Cslib

section SuccessCondition

variable {u : ℕ} {D : Type*}

/-- Canonical `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` associated to a deterministic
symmetric block cipher `E : BitString u → Equiv.Perm D` and key distribution `gen`
(`main.tex:87-90`). -/
noncomputable def blockCipherScheme {D : Type} (gen : PMF (BitString u))
    (E : BitString u → Equiv.Perm D) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme D (BitString u) D :=
  .ofPure gen (fun k m ↦ E k m) (fun k c ↦ (E k).symm c) fun k m ↦ (E k).symm_apply_apply m

/-- Known-plaintext success condition (`main.tex:131`): a `u`-bit candidate key `k` succeeds on a
known plaintext-ciphertext pair `(p, c)` for block cipher `E` when decrypting `c` under `k` yields
the known plaintext `p`. -/
def keyMatches (E : BitString u → Equiv.Perm D) (p c : D) (k : BitVec u) : Prop :=
  (E (BitString.equivBitVec.symm k)).symm c = p

/-- Deciding `keyMatches` using `[DecidableEq D]`. -/
instance instDecidableKeyMatches [DecidableEq D] (E : BitString u → Equiv.Perm D)
    (p c : D) (k : BitVec u) : Decidable (keyMatches E p c k) :=
  inferInstanceAs (Decidable ((E (BitString.equivBitVec.symm k)).symm c = p))

/-- Decryption matches `p` if and only if encryption of `p` under `k` produces `c`. -/
theorem keyMatches_iff_encrypt (E : BitString u → Equiv.Perm D) (p c : D) (k : BitVec u) :
    keyMatches E p c k ↔ E (BitString.equivBitVec.symm k) p = c := by
  unfold keyMatches
  exact (E (BitString.equivBitVec.symm k)).symm_apply_eq.trans eq_comm

/-- The true encryption key `k₀` always satisfies the known-plaintext success condition on
`(p, E k₀ p)` (`main.tex:131`). -/
theorem keyMatches_of_encrypt (E : BitString u → Equiv.Perm D) (k₀ : BitString u) (p : D) :
    keyMatches E p (E k₀ p) (BitString.equivBitVec k₀) := by
  unfold keyMatches
  rw [BitString.equivBitVec.symm_apply_apply]
  exact (E k₀).symm_apply_apply p

/-- For any key distribution `gen`, `keyMatches` coincides with decryption in the upstream
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` associated to `E` (`main.tex:87, 131`). -/
theorem keyMatches_iff_scheme_dec {D : Type} (gen : PMF (BitString u))
    (E : BitString u → Equiv.Perm D) (p c : D) (k : BitVec u) :
    keyMatches E p c k ↔
      (blockCipherScheme gen E).dec (BitString.equivBitVec.symm k) c = p := by
  rfl

end SuccessCondition

section KaaSearch

variable {u : ℕ} {D : Type*} [DecidableEq D]

/-- Iterative KAA search loop (`main.tex:112, 128-129`): test `curr` against the known-plaintext
success condition; stop immediately upon match, otherwise add `1#u` until `steps` increments have
been exhausted. -/
def kaaSearchLoop (E : BitString u → Equiv.Perm D) (p c : D) (curr : BitVec u) :
    ℕ → Option (BitVec u)
  | 0 => if keyMatches E p c curr then some curr else none
  | steps + 1 =>
      if keyMatches E p c curr then some curr
      else kaaSearchLoop E p c (curr + 1#u) steps

/-- Number of decryption trials performed by `kaaSearchLoop` before stopping. -/
def kaaStepsLoop (E : BitString u → Equiv.Perm D) (p c : D) (curr : BitVec u) : ℕ → ℕ
  | 0 => 1
  | steps + 1 =>
      if keyMatches E p c curr then 1
      else kaaStepsLoop E p c (curr + 1#u) steps + 1

/-- Equation lemma for `kaaSearchLoop` at `0`. -/
@[simp]
theorem kaaSearchLoop_zero (E : BitString u → Equiv.Perm D) (p c : D) (curr : BitVec u) :
    kaaSearchLoop E p c curr 0 = if keyMatches E p c curr then some curr else none := by
  rfl

/-- Equation lemma for `kaaSearchLoop` at `steps + 1`. -/
@[simp]
theorem kaaSearchLoop_succ (E : BitString u → Equiv.Perm D) (p c : D) (curr : BitVec u)
    (steps : ℕ) :
    kaaSearchLoop E p c curr (steps + 1) =
      if keyMatches E p c curr then some curr
      else kaaSearchLoop E p c (curr + 1#u) steps := by
  rfl

/-- Equation lemma for `kaaStepsLoop` at `0`. -/
@[simp]
theorem kaaStepsLoop_zero (E : BitString u → Equiv.Perm D) (p c : D) (curr : BitVec u) :
    kaaStepsLoop E p c curr 0 = 1 := by
  rfl

/-- Equation lemma for `kaaStepsLoop` at `steps + 1`. -/
@[simp]
theorem kaaStepsLoop_succ (E : BitString u → Equiv.Perm D) (p c : D) (curr : BitVec u)
    (steps : ℕ) :
    kaaStepsLoop E p c curr (steps + 1) =
      if keyMatches E p c curr then 1
      else kaaStepsLoop E p c (curr + 1#u) steps + 1 := by
  rfl

/-- `kaaSearchLoop` agrees identically with scanning `KeyRange.generateFrom` via `List.find?`. -/
theorem kaaSearchLoop_eq_find? (E : BitString u → Equiv.Perm D) (p c : D)
    (curr : BitVec u) (steps : ℕ) :
    kaaSearchLoop E p c curr steps =
      (KeyRange.generateFrom curr steps).find? (fun k ↦ decide (keyMatches E p c k)) := by
  induction steps generalizing curr with
  | zero =>
    simp only [kaaSearchLoop_zero, KeyRange.generateFrom_zero, List.find?_cons, List.find?_nil]
    by_cases h : keyMatches E p c curr <;> simp [h]
  | succ s ih =>
    simp only [kaaSearchLoop_succ, KeyRange.generateFrom_succ, List.find?_cons]
    by_cases h : keyMatches E p c curr
    · simp [h]
    · simp [h, ih]

/-- `kaaStepsLoop` performs at least `1` decryption trial. -/
theorem kaaStepsLoop_pos (E : BitString u → Equiv.Perm D) (p c : D)
    (curr : BitVec u) (steps : ℕ) :
    1 ≤ kaaStepsLoop E p c curr steps := by
  cases steps with
  | zero => simp
  | succ s =>
    simp only [kaaStepsLoop_succ]
    split_ifs <;> omega

/-- `kaaStepsLoop` performs at most `steps + 1` decryption trials. -/
theorem kaaStepsLoop_le (E : BitString u → Equiv.Perm D) (p c : D)
    (curr : BitVec u) (steps : ℕ) :
    kaaStepsLoop E p c curr steps ≤ steps + 1 := by
  induction steps generalizing curr with
  | zero => simp
  | succ s ih =>
    simp only [kaaStepsLoop_succ]
    split_ifs
    · omega
    · have h := ih (curr + 1#u)
      omega

/-- When `kaaSearchLoop` exhausts its range without finding a match, it performs all `steps + 1`
decryption trials. -/
theorem kaaStepsLoop_eq_of_none (E : BitString u → Equiv.Perm D) (p c : D)
    (curr : BitVec u) (steps : ℕ) (hnone : kaaSearchLoop E p c curr steps = none) :
    kaaStepsLoop E p c curr steps = steps + 1 := by
  induction steps generalizing curr with
  | zero => simp
  | succ s ih =>
    simp only [kaaSearchLoop_succ] at hnone
    by_cases h : keyMatches E p c curr
    · simp [h] at hnone
    · simp only [h, ↓reduceIte] at hnone
      simp only [kaaStepsLoop_succ, h, ↓reduceIte]
      rw [ih (curr + 1#u) hnone]

/-- Complete specification of `kaaSearchLoop` when it succeeds without overflow. -/
theorem kaaSearchLoop_some_spec (E : BitString u → Equiv.Perm D) (p c : D)
    {curr k : BitVec u} {steps : ℕ} (hbound : curr.toNat + steps < 2 ^ u)
    (hsome : kaaSearchLoop E p c curr steps = some k) :
    curr.toNat ≤ k.toNat ∧ k.toNat ≤ curr.toNat + steps ∧ keyMatches E p c k ∧
      kaaStepsLoop E p c curr steps = k.toNat - curr.toNat + 1 ∧
      ∀ k' : BitVec u, curr.toNat ≤ k'.toNat → k'.toNat < k.toNat → ¬ keyMatches E p c k' := by
  induction steps generalizing curr with
  | zero =>
    simp only [kaaSearchLoop_zero] at hsome
    by_cases h : keyMatches E p c curr
    · simp only [h, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      refine ⟨le_rfl, by omega, h, by simp, ?_⟩
      intro k' h1 h2
      omega
    · simp [h] at hsome
  | succ s ih =>
    simp only [kaaSearchLoop_succ] at hsome
    by_cases h : keyMatches E p c curr
    · simp only [h, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      refine ⟨le_rfl, by omega, h, by simp [h], ?_⟩
      intro k' h1 h2
      omega
    · simp only [h, ↓reduceIte] at hsome
      have h1lt : 1 < 2 ^ u := by omega
      have hnext : (curr + 1#u).toNat = curr.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt (by omega)]
      have hbound' : (curr + 1#u).toNat + s < 2 ^ u := by omega
      obtain ⟨hlo, hhi, hmatch, hsteps, hmin⟩ := ih hbound' hsome
      refine ⟨by omega, by omega, hmatch, ?_, ?_⟩
      · simp only [kaaStepsLoop_succ, h, ↓reduceIte, hsteps]
        omega
      · intro k' h1 h2
        by_cases heq : k'.toNat = curr.toNat
        · have hk' : k' = curr := BitVec.eq_of_toNat_eq heq
          subst hk'
          exact h
        · exact hmin k' (by omega) h2

/-- Without overflow, `kaaSearchLoop` returns `none` if and only if no key in
`[curr, curr + steps]` satisfies the known-plaintext success condition. -/
theorem kaaSearchLoop_none_iff (E : BitString u → Equiv.Perm D) (p c : D)
    {curr : BitVec u} {steps : ℕ} (hbound : curr.toNat + steps < 2 ^ u) :
    kaaSearchLoop E p c curr steps = none ↔
      ∀ k : BitVec u, curr.toNat ≤ k.toNat → k.toNat ≤ curr.toNat + steps →
        ¬ keyMatches E p c k := by
  induction steps generalizing curr with
  | zero =>
    simp only [kaaSearchLoop_zero, Nat.add_zero]
    constructor
    · intro hnone k h1 h2
      have hkeq : k = curr := BitVec.eq_of_toNat_eq (by omega)
      subst hkeq
      intro hm
      simp [hm] at hnone
    · intro hall
      have hnot : ¬ keyMatches E p c curr := hall curr le_rfl le_rfl
      simp [hnot]
  | succ s ih =>
    have h1lt : 1 < 2 ^ u := by omega
    have hnext : (curr + 1#u).toNat = curr.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
        Nat.mod_eq_of_lt (by omega)]
    have hbound' : (curr + 1#u).toNat + s < 2 ^ u := by omega
    simp only [kaaSearchLoop_succ]
    constructor
    · intro hnone k h1 h2
      by_cases hcurr : keyMatches E p c curr
      · simp [hcurr] at hnone
      · simp only [hcurr, ↓reduceIte] at hnone
        by_cases heq : k.toNat = curr.toNat
        · have hk : k = curr := BitVec.eq_of_toNat_eq heq
          subst hk
          exact hcurr
        · exact (ih hbound').mp hnone k (by omega) (by omega)
    · intro hall
      have hnot : ¬ keyMatches E p c curr := hall curr le_rfl (by omega)
      simp only [hnot, ↓reduceIte]
      exact (ih hbound').mpr fun k h1 h2 ↦ hall k (by omega) (by omega)

/-- Key search performed by a single IoT device's KAA over its assigned range `r`
(`main.tex:128-131`). -/
def kaaSearch (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) : Option (BitVec u) :=
  kaaSearchLoop E p c r.first (r.last.toNat - r.first.toNat)

/-- Exact number of decryption trials performed by a single IoT device's KAA on range `r`. -/
def kaaSteps (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) : ℕ :=
  kaaStepsLoop E p c r.first (r.last.toNat - r.first.toNat)

/-- `kaaSearch` equals scanning `r.generateKeys` with the known-plaintext success condition. -/
theorem kaaSearch_eq_find? (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) :
    kaaSearch E p c r =
      r.generateKeys.find? (fun k ↦ decide (keyMatches E p c k)) := by
  rw [r.generateKeys_eq_generateFrom]
  exact kaaSearchLoop_eq_find? E p c r.first (r.last.toNat - r.first.toNat)

private theorem range_add_bound (r : KeyRange u) :
    r.first.toNat + (r.last.toNat - r.first.toNat) < 2 ^ u := by
  have hle := r.first_le_last
  have hlt := r.last.isLt
  omega

/-- Local soundness of KAA search: any key flagged by the stop-sign component belongs to the
device's assigned range and decrypts `c` to `p` (`main.tex:112, 128-131`). -/
theorem kaaSearch_sound (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u)
    {k : BitVec u} (hsome : kaaSearch E p c r = some k) :
    k ∈ r.keyFinset ∧ keyMatches E p c k := by
  obtain ⟨hlo, hhi, hmatch, _, _⟩ := kaaSearchLoop_some_spec E p c (range_add_bound r) hsome
  have hle := r.first_le_last
  exact ⟨(r.mem_keyFinset_iff k).mpr ⟨hlo, by omega⟩, hmatch⟩

/-- Minimality of KAA search: the flagged key is the smallest matching key in `r.keyFinset`. -/
theorem kaaSearch_minimal (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u)
    {k : BitVec u} (hsome : kaaSearch E p c r = some k) :
    ∀ k' ∈ r.keyFinset, keyMatches E p c k' → k.toNat ≤ k'.toNat := by
  obtain ⟨_, _, _, _, hmin⟩ := kaaSearchLoop_some_spec E p c (range_add_bound r) hsome
  intro k' hk' hmatch'
  rw [r.mem_keyFinset_iff] at hk'
  by_contra hlt
  exact hmin k' hk'.1 (by omega) hmatch'

/-- Local exhaustion characterization: `kaaSearch` returns `none` iff no key in `r.keyFinset`
matches `(p, c)`. -/
theorem kaaSearch_none_iff (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) :
    kaaSearch E p c r = none ↔ ∀ k ∈ r.keyFinset, ¬ keyMatches E p c k := by
  unfold kaaSearch
  rw [kaaSearchLoop_none_iff E p c (range_add_bound r)]
  have hle := r.first_le_last
  constructor
  · intro hall k hk
    rw [r.mem_keyFinset_iff] at hk
    exact hall k hk.1 (by omega)
  · intro hall k h1 h2
    exact hall k ((r.mem_keyFinset_iff k).mpr ⟨h1, by omega⟩)

/-- Local completeness of KAA search: a device succeeds if and only if its assigned key range
contains a key satisfying the known-plaintext success condition (`main.tex:129, 131`). -/
theorem kaaSearch_isSome_iff (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) :
    (kaaSearch E p c r).isSome = true ↔ ∃ k ∈ r.keyFinset, keyMatches E p c k := by
  cases h : kaaSearch E p c r with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    exact (kaaSearch_none_iff E p c r).mp h
  | some k =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨k, kaaSearch_sound E p c r h⟩

/-- Every KAA execution runs at least `1` decryption trial. -/
theorem kaaSteps_pos (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) :
    1 ≤ kaaSteps E p c r :=
  kaaStepsLoop_pos E p c r.first (r.last.toNat - r.first.toNat)

/-- Every KAA execution runs at most `r.size` decryption trials (`main.tex:129`). -/
theorem kaaSteps_le_size (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u) :
    kaaSteps E p c r ≤ r.size := by
  rw [r.size_eq_sub_add_one]
  exact kaaStepsLoop_le E p c r.first (r.last.toNat - r.first.toNat)

/-- When a device flags `some k`, it stopped after exactly `k.toNat - r.first.toNat + 1` trials. -/
theorem kaaSteps_eq_of_some (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u)
    {k : BitVec u} (hsome : kaaSearch E p c r = some k) :
    kaaSteps E p c r = k.toNat - r.first.toNat + 1 :=
  (kaaSearchLoop_some_spec E p c (range_add_bound r) hsome).2.2.2.1

/-- When a device exhausts its range without finding a key, it ran all `r.size` trials. -/
theorem kaaSteps_eq_size_of_none (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u)
    (hnone : kaaSearch E p c r = none) :
    kaaSteps E p c r = r.size := by
  rw [r.size_eq_sub_add_one]
  exact kaaStepsLoop_eq_of_none E p c r.first (r.last.toNat - r.first.toNat) hnone

/-- If key `k` in `r.keyFinset` matches `(p, c)`, then the device stops in at most
`k.toNat - r.first.toNat + 1` decryption trials. -/
theorem kaaSteps_le_of_match (E : BitString u → Equiv.Perm D) (p c : D) (r : KeyRange u)
    {k : BitVec u} (hk : k ∈ r.keyFinset) (hmatch : keyMatches E p c k) :
    kaaSteps E p c r ≤ k.toNat - r.first.toNat + 1 := by
  have hsome : (kaaSearch E p c r).isSome = true :=
    (kaaSearch_isSome_iff E p c r).mpr ⟨k, hk, hmatch⟩
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hsome
  have hmin := kaaSearch_minimal E p c r hk' k hk hmatch
  rw [kaaSteps_eq_of_some E p c r hk']
  omega

end KaaSearch

section DistributedAttack

variable {u n : ℕ} {D : Type*} [DecidableEq D]

/-- Distributed IoT Lotto soundness: every key flagged by any IoT device `i` belongs to device
`i`'s assigned range and satisfies the known-plaintext decryption success condition
(`main.tex:112, 128-131`). -/
theorem iotLotto_sound (E : BitString u → Equiv.Perm D) (p c : D)
    (P : Fin n → KeyRange u) (i : Fin n) {k : BitVec u}
    (hsome : kaaSearch E p c (P i) = some k) :
    k ∈ (P i).keyFinset ∧ keyMatches E p c k :=
  kaaSearch_sound E p c (P i) hsome

/-- Distributed IoT Lotto completeness (`main.tex:103-112, 128-131`): under any exclusive KDA
partition `P`, if `c = E k₀ p` for an unknown `u`-bit key `k₀`, then the unique device owning
`k₀` succeeds in finding a valid decryption key in at most `(P i).size` decryption trials. -/
theorem iotLotto_complete (E : BitString u → Equiv.Perm D)
    {P : Fin n → KeyRange u} (hP : ExclusivePartition u n P)
    (k₀ : BitString u) (p : D) :
    ∃ i : Fin n, ∃ k : BitVec u,
      kaaSearch E p (E k₀ p) (P i) = some k ∧
      k ∈ (P i).keyFinset ∧
      keyMatches E p (E k₀ p) k ∧
      kaaSteps E p (E k₀ p) (P i) ≤ (P i).size := by
  obtain ⟨i, hi⟩ := hP.exhaustive (BitString.equivBitVec k₀)
  have hmatch := keyMatches_of_encrypt E k₀ p
  have hsome : (kaaSearch E p (E k₀ p) (P i)).isSome = true :=
    (kaaSearch_isSome_iff E p (E k₀ p) (P i)).mpr ⟨BitString.equivBitVec k₀, hi, hmatch⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hkin, hkmatch⟩ := kaaSearch_sound E p (E k₀ p) (P i) hk
  exact ⟨i, k, hk, hkin, hkmatch, kaaSteps_le_size E p (E k₀ p) (P i)⟩

/-- Distributed IoT Lotto exact key recovery (`main.tex:104, 112, 131`): under any exclusive KDA
partition `P`, if the known plaintext-ciphertext pair `(p, E k₀ p)` uniquely determines `k₀`,
then a unique IoT device `i₀` flags `some (equivBitVec k₀)` while every other device returns
`none`. -/
theorem iotLotto_unique_recovery (E : BitString u → Equiv.Perm D)
    {P : Fin n → KeyRange u} (hP : ExclusivePartition u n P)
    (k₀ : BitString u) (p : D)
    (huniq : ∀ k' : BitString u, E k' p = E k₀ p → k' = k₀) :
    ∃! i₀ : Fin n,
      kaaSearch E p (E k₀ p) (P i₀) = some (BitString.equivBitVec k₀) ∧
      ∀ j : Fin n, j ≠ i₀ → kaaSearch E p (E k₀ p) (P j) = none := by
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := hP.existsUnique_owner (BitString.equivBitVec k₀)
  have hmatch_eq : ∀ k : BitVec u, keyMatches E p (E k₀ p) k → k = BitString.equivBitVec k₀ := by
    intro k hm
    rw [keyMatches_iff_encrypt] at hm
    have heq := huniq (BitString.equivBitVec.symm k) hm
    calc
      k = BitString.equivBitVec (BitString.equivBitVec.symm k) :=
        (BitString.equivBitVec.apply_symm_apply k).symm
      _ = BitString.equivBitVec k₀ := congrArg BitString.equivBitVec heq
  have hres_i₀ : kaaSearch E p (E k₀ p) (P i₀) = some (BitString.equivBitVec k₀) := by
    have hsome : (kaaSearch E p (E k₀ p) (P i₀)).isSome = true :=
      (kaaSearch_isSome_iff E p (E k₀ p) (P i₀)).mpr
        ⟨BitString.equivBitVec k₀, hi₀, keyMatches_of_encrypt E k₀ p⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    have hkeq := hmatch_eq k (kaaSearch_sound E p (E k₀ p) (P i₀) hk).2
    rwa [hkeq] at hk
  have hother : ∀ j : Fin n, j ≠ i₀ → kaaSearch E p (E k₀ p) (P j) = none := by
    intro j hji
    rw [kaaSearch_none_iff]
    intro k hkj hmk
    have hkeq := hmatch_eq k hmk
    rw [hkeq] at hkj
    exact hji (hi₀_uniq j hkj)
  refine ⟨i₀, ⟨hres_i₀, hother⟩, ?_⟩
  rintro j ⟨hj_some, _⟩
  by_contra hji
  rw [hother j hji] at hj_some
  cases hj_some

/-- Under `balancedPartition`, every IoT device performs at most `balancedMaxSize u n` decryption
trials (`main.tex:111, 129, 136`). -/
theorem iotLotto_balanced_steps_le (E : BitString u → Equiv.Perm D) (p c : D)
    (hn : 0 < n) (hle : n ≤ 2 ^ u) (i : Fin n) :
    kaaSteps E p c (balancedPartition u n hn hle i) ≤ balancedMaxSize u n :=
  le_trans (kaaSteps_le_size E p c _) (balancedPartition_size_bounds hn hle i).2

/-- When `n ∣ 2 ^ u`, every IoT device under `balancedPartition` performs at most `2 ^ u / n`
decryption trials (`main.tex:111, 120`). -/
theorem iotLotto_balanced_steps_le_of_dvd (E : BitString u → Equiv.Perm D) (p c : D)
    (hn : 0 < n) (hle : n ≤ 2 ^ u) (hdvd : n ∣ 2 ^ u) (i : Fin n) :
    kaaSteps E p c (balancedPartition u n hn hle i) ≤ 2 ^ u / n := by
  rw [← balancedPartition_size_eq_of_dvd hn hle hdvd i]
  exact kaaSteps_le_size E p c _

/-- The unique owning device index of a `u`-bit key in `balancedPartition` when `n ∣ 2 ^ u`. -/
def ownerDeviceOfDvd (u n : ℕ) (hn : 0 < n) (hle : n ≤ 2 ^ u) (hdvd : n ∣ 2 ^ u)
    (k : BitVec u) : Fin n :=
  ⟨k.toNat / (2 ^ u / n), by
    have hqpos : 0 < 2 ^ u / n := Nat.div_pos hle hn
    have hmul : n * (2 ^ u / n) = 2 ^ u := Nat.mul_div_cancel' hdvd
    have hlt : k.toNat < n * (2 ^ u / n) := by rw [hmul]; exact k.isLt
    exact (Nat.div_lt_iff_lt_mul hqpos).mpr hlt⟩

/-- When `n ∣ 2 ^ u`, `ownerDeviceOfDvd` assigns `k` to a range containing `k`, with exact
1-based offset `k.toNat % (2 ^ u / n) + 1`. -/
theorem ownerDeviceOfDvd_spec {u n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ u) (hdvd : n ∣ 2 ^ u)
    (k : BitVec u) :
    let i := ownerDeviceOfDvd u n hn hle hdvd k
    k ∈ (balancedPartition u n hn hle i).keyFinset ∧
      k.toNat - (balancedPartition u n hn hle i).first.toNat + 1 =
        k.toNat % (2 ^ u / n) + 1 := by
  intro i
  have hfirst : (balancedPartition u n hn hle i).first.toNat =
      (k.toNat / (2 ^ u / n)) * (2 ^ u / n) := by
    rw [toNat_first_balancedPartition, balancedStart_of_dvd hdvd]
    rfl
  have hlast : (balancedPartition u n hn hle i).last.toNat =
      (k.toNat / (2 ^ u / n) + 1) * (2 ^ u / n) - 1 := by
    rw [toNat_last_balancedPartition, balancedStart_of_dvd hdvd]
    rfl
  have hqpos : 0 < 2 ^ u / n := Nat.div_pos hle hn
  have hdivmod : (2 ^ u / n) * (k.toNat / (2 ^ u / n)) + k.toNat % (2 ^ u / n) = k.toNat :=
    Nat.div_add_mod k.toNat (2 ^ u / n)
  have hremlt : k.toNat % (2 ^ u / n) < 2 ^ u / n := Nat.mod_lt k.toNat hqpos
  have hmul1 : (k.toNat / (2 ^ u / n)) * (2 ^ u / n) =
      (2 ^ u / n) * (k.toNat / (2 ^ u / n)) := Nat.mul_comm _ _
  have hmul2 : (k.toNat / (2 ^ u / n) + 1) * (2 ^ u / n) =
      (k.toNat / (2 ^ u / n)) * (2 ^ u / n) + 2 ^ u / n := by ring
  constructor
  · rw [KeyRange.mem_keyFinset_iff, hfirst, hlast]
    omega
  · rw [hfirst]
    omega

private theorem two_mul_sum_fin_succ (q : ℕ) :
    2 * ∑ j : Fin q, (j.val + 1) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc, Nat.mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private def finMulEquiv (m q : ℕ) (hq : 0 < q) : Fin (m * q) ≃ Fin m × Fin q where
  toFun x :=
    (⟨x.val / q, (Nat.div_lt_iff_lt_mul hq).mpr x.isLt⟩,
     ⟨x.val % q, Nat.mod_lt x.val hq⟩)
  invFun p :=
    ⟨p.1.val * q + p.2.val, by
      have h1 : (p.1.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q p.1.isLt
      have h2 : p.1.val * q + q = (p.1.val + 1) * q := by ring
      have h3 := p.2.isLt
      omega⟩
  left_inv x := by
    apply Fin.ext
    have hdm := Nat.div_add_mod x.val q
    have hmc : x.val / q * q = q * (x.val / q) := Nat.mul_comm _ _
    simp only
    omega
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext
      have hqlt : p.2.val < q := p.2.isLt
      have hcomm : p.1.val * q + p.2.val = q * p.1.val + p.2.val := by ring
      simp only
      rw [hcomm, Nat.mul_add_div hq, Nat.div_eq_of_lt hqlt, Nat.add_zero]
    · apply Fin.ext
      have hqlt : p.2.val < q := p.2.isLt
      have hcomm : p.1.val * q + p.2.val = q * p.1.val + p.2.val := by ring
      simp only
      rw [hcomm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt]

/-- Average trial count across all `2 ^ u` target keys when `n ∣ 2 ^ u` and plaintext `p`
uniquely identifies the key: the exact expected number of trials on the discovering IoT device is
`((2 ^ u / n) + 1) / 2` (roughly half of the `2 ^ u / n` sub-space). -/
theorem iotLotto_balanced_avg_steps_of_dvd (E : BitString u → Equiv.Perm D) (p : D)
    (hn : 0 < n) (hle : n ≤ 2 ^ u) (hdvd : n ∣ 2 ^ u)
    (huniq : ∀ k₁ k₂ : BitString u, E k₁ p = E k₂ p → k₁ = k₂) :
    (∑ k₀ : BitString u,
      (kaaSteps E p (E k₀ p)
        (balancedPartition u n hn hle
          (ownerDeviceOfDvd u n hn hle hdvd (BitString.equivBitVec k₀))) : ℝ)) /
      (2 ^ u : ℝ) = ((2 ^ u / n : ℕ) + 1 : ℝ) / 2 := by
  set q := 2 ^ u / n
  have hqpos : 0 < q := Nat.div_pos hle hn
  have hmul : n * q = 2 ^ u := Nat.mul_div_cancel' hdvd
  have hstep_eq : ∀ k₀ : BitString u,
      kaaSteps E p (E k₀ p)
        (balancedPartition u n hn hle
          (ownerDeviceOfDvd u n hn hle hdvd (BitString.equivBitVec k₀))) =
        (BitString.equivBitVec k₀).toNat % q + 1 := by
    intro k₀
    set i := ownerDeviceOfDvd u n hn hle hdvd (BitString.equivBitVec k₀)
    obtain ⟨hmem, hoff⟩ := ownerDeviceOfDvd_spec hn hle hdvd (BitString.equivBitVec k₀)
    have hsome : (kaaSearch E p (E k₀ p) (balancedPartition u n hn hle i)).isSome = true :=
      (kaaSearch_isSome_iff E p (E k₀ p) _).mpr
        ⟨BitString.equivBitVec k₀, hmem, keyMatches_of_encrypt E k₀ p⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    have hmatch := (kaaSearch_sound E p (E k₀ p) _ hk).2
    rw [keyMatches_iff_encrypt] at hmatch
    have hkeq : k = BitString.equivBitVec k₀ := by
      have heq := huniq (BitString.equivBitVec.symm k) k₀ hmatch
      calc
        k = BitString.equivBitVec (BitString.equivBitVec.symm k) :=
          (BitString.equivBitVec.apply_symm_apply k).symm
        _ = BitString.equivBitVec k₀ := congrArg BitString.equivBitVec heq
    rw [hkeq] at hk
    rw [kaaSteps_eq_of_some E p (E k₀ p) _ hk]
    exact hoff
  have hnat_sum :
      ∑ k₀ : BitString u, ((BitString.equivBitVec k₀).toNat % q + 1) =
        n * ∑ j : Fin q, (j.val + 1) := by
    have h1 :
        ∑ k₀ : BitString u, ((BitString.equivBitVec k₀).toNat % q + 1) =
          ∑ x : Fin (2 ^ u), (x.val % q + 1) := by
      refine Fintype.sum_equiv (BitString.equivFin u) _ _ fun k₀ ↦ ?_
      rw [BitString.toNat_equivBitVec_eq_equivFin]
    have h2 :
        ∑ x : Fin (2 ^ u), (x.val % q + 1) =
          ∑ x : Fin (n * q), (x.val % q + 1) := by
      refine Fintype.sum_equiv (finCongr hmul.symm) _ _ fun x ↦ ?_
      simp
    have h3 :
        ∑ x : Fin (n * q), (x.val % q + 1) =
          ∑ y : Fin n × Fin q, (y.2.val + 1) := by
      refine Fintype.sum_equiv (finMulEquiv n q hqpos) _ _ fun x ↦ ?_
      rfl
    rw [h1, h2, h3, Fintype.sum_prod_type]
    simp [Finset.sum_const, smul_eq_mul]
  have htwo_sum :
      2 * ∑ k₀ : BitString u, ((BitString.equivBitVec k₀).toNat % q + 1) =
        2 ^ u * (q + 1) := by
    rw [hnat_sum, ← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc,
      two_mul_sum_fin_succ q, ← Nat.mul_assoc, hmul]
  have hreal_sum :
      ∑ k₀ : BitString u,
        (kaaSteps E p (E k₀ p)
          (balancedPartition u n hn hle
            (ownerDeviceOfDvd u n hn hle hdvd (BitString.equivBitVec k₀))) : ℝ) =
        ((∑ k₀ : BitString u, ((BitString.equivBitVec k₀).toNat % q + 1) : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun k₀ _ ↦ by exact_mod_cast hstep_eq k₀
  rw [hreal_sum]
  have htwo_real :
      (2 : ℝ) * ((∑ k₀ : BitString u, ((BitString.equivBitVec k₀).toNat % q + 1) : ℕ) : ℝ) =
        (2 ^ u : ℝ) * ((q : ℝ) + 1) := by
    exact_mod_cast htwo_sum
  have h2pow_ne : (2 ^ u : ℝ) ≠ 0 := by positivity
  field_simp [h2pow_ne]
  linarith

end DistributedAttack

section Witnesses

/-- Concrete symmetric XOR block cipher on `u`-bit keys and `u`-bit blocks, using bitwise addition
on `Cslib.BitString u`. -/
def xorBlockCipher (u : ℕ) (k : BitString u) : Equiv.Perm (BitString u) where
  toFun m := m + k
  invFun c := c + k
  left_inv m := BitString.add_cancel_right m k
  right_inv c := BitString.add_cancel_right c k

/-- Every plaintext-ciphertext pair uniquely determines the key in `xorBlockCipher`. -/
theorem xorBlockCipher_key_unique (u : ℕ) (p : BitString u) (k₁ k₂ : BitString u)
    (heq : xorBlockCipher u k₁ p = xorBlockCipher u k₂ p) : k₁ = k₂ := by
  have h : p + k₁ = p + k₂ := heq
  have h1 := congrArg (fun x ↦ p + x) h
  simpa [BitString.add_cancel_left] using h1

/-- Concrete non-degenerate `u = 4, n = 4` IoT Lotto execution witness (`main.tex:120, 128-131`):
with `xorBlockCipher 4`, plaintext `0`, and secret key `0101` (`5#4`), Device 1 (`0100..0111`)
recovers `5#4` in exactly `2` trials while Devices 0, 2, and 3 return `none` after `4` trials. -/
theorem iotLotto_example_u4_n4 :
    let P := balancedPartition 4 4 (by decide) (by decide)
    let p : BitString 4 := 0
    let k₀ : BitString 4 := BitString.equivBitVec.symm 5#4
    let c : BitString 4 := xorBlockCipher 4 k₀ p
    ExclusivePartition 4 4 P ∧
      kaaSearch (xorBlockCipher 4) p c (P ⟨0, by decide⟩) = none ∧
      kaaSteps (xorBlockCipher 4) p c (P ⟨0, by decide⟩) = 4 ∧
      kaaSearch (xorBlockCipher 4) p c (P ⟨1, by decide⟩) = some 5#4 ∧
      kaaSteps (xorBlockCipher 4) p c (P ⟨1, by decide⟩) = 2 ∧
      kaaSearch (xorBlockCipher 4) p c (P ⟨2, by decide⟩) = none ∧
      kaaSearch (xorBlockCipher 4) p c (P ⟨3, by decide⟩) = none := by
  intro P p k₀ c
  have hP : ExclusivePartition 4 4 P := balancedPartition_exclusive (by decide) (by decide)
  have h5_eq : BitString.equivBitVec k₀ = 5#4 := BitString.equivBitVec.apply_symm_apply 5#4
  have huniq : ∀ k' : BitString 4, xorBlockCipher 4 k' p = c → k' = k₀ :=
    fun k' hk' ↦ xorBlockCipher_key_unique 4 p k' k₀ hk'
  obtain ⟨i₀, ⟨hi₀_some, hi₀_other⟩, _⟩ := iotLotto_unique_recovery (xorBlockCipher 4) hP k₀ p huniq
  have h5_in_1 : (5#4 : BitVec 4) ∈ (P ⟨1, by decide⟩).keyFinset := by
    rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition, toNat_last_balancedPartition,
      balancedStart_of_dvd (by decide), balancedStart_of_dvd (by decide)]
    decide
  have h1_isSome : (kaaSearch (xorBlockCipher 4) p c (P ⟨1, by decide⟩)).isSome = true := by
    rw [kaaSearch_isSome_iff]
    refine ⟨5#4, h5_in_1, ?_⟩
    rw [← h5_eq]
    exact keyMatches_of_encrypt (xorBlockCipher 4) k₀ p
  have hi₀_eq : i₀ = ⟨1, by decide⟩ := by
    by_contra hne
    have hnone := hi₀_other ⟨1, by decide⟩ (Ne.symm hne)
    rw [hnone] at h1_isSome
    simp at h1_isSome
  subst hi₀_eq
  rw [h5_eq] at hi₀_some
  have h0_none : kaaSearch (xorBlockCipher 4) p c (P ⟨0, by decide⟩) = none :=
    hi₀_other ⟨0, by decide⟩ (by decide)
  have h2_none : kaaSearch (xorBlockCipher 4) p c (P ⟨2, by decide⟩) = none :=
    hi₀_other ⟨2, by decide⟩ (by decide)
  have h3_none : kaaSearch (xorBlockCipher 4) p c (P ⟨3, by decide⟩) = none :=
    hi₀_other ⟨3, by decide⟩ (by decide)
  have h0_steps : kaaSteps (xorBlockCipher 4) p c (P ⟨0, by decide⟩) = 4 := by
    rw [kaaSteps_eq_size_of_none _ _ _ _ h0_none]
    exact example_u4_n4_sizes ⟨0, by decide⟩
  have h1_steps : kaaSteps (xorBlockCipher 4) p c (P ⟨1, by decide⟩) = 2 := by
    rw [kaaSteps_eq_of_some _ _ _ _ hi₀_some, toNat_first_balancedPartition,
      balancedStart_of_dvd (by decide)]
    decide
  exact ⟨hP, h0_none, h0_steps, hi₀_some, h1_steps, h2_none, h3_none⟩

/-- Concrete 4-bit-key block cipher on 3-bit blocks using only the low 3 key bits (`fstBits`),
demonstrating a non-degenerate cipher where distinct keys can agree on a single known
plaintext-ciphertext pair while `iotLotto_complete` still recovers a valid matching key. -/
def truncatedXorBlockCipher (k : BitString 4) : Equiv.Perm (BitString 3) where
  toFun m := m + BitString.fstBits (a := 3) (b := 1) k
  invFun c := c + BitString.fstBits (a := 3) (b := 1) k
  left_inv m := BitString.add_cancel_right m (BitString.fstBits (a := 3) (b := 1) k)
  right_inv c := BitString.add_cancel_right c (BitString.fstBits (a := 3) (b := 1) k)

private theorem fin16_testBits_iff_mod_eight :
    ∀ n : Fin 16,
      (n.val.testBit 0 = true ∧ n.val.testBit 1 = false ∧ n.val.testBit 2 = false) ↔
        n.val % 8 = 1 := by
  decide

/-- Non-uniqueness witness for single-pair known-plaintext matching: for `truncatedXorBlockCipher`,
both `1#4` (on Device 0) and `9#4` (on Device 2) decrypt the same ciphertext to `0`. -/
theorem iotLotto_nonunique_key_witness :
    let P := balancedPartition 4 4 (by decide) (by decide)
    let p : BitString 3 := 0
    let k₀ : BitString 4 := BitString.equivBitVec.symm 9#4
    let c : BitString 3 := truncatedXorBlockCipher k₀ p
    kaaSearch truncatedXorBlockCipher p c (P ⟨0, by decide⟩) = some 1#4 ∧
      kaaSearch truncatedXorBlockCipher p c (P ⟨2, by decide⟩) = some 9#4 ∧
      keyMatches truncatedXorBlockCipher p c 1#4 ∧
      keyMatches truncatedXorBlockCipher p c 9#4 := by
  intro P p k₀ c
  have hmatch_iff : ∀ k : BitVec 4,
      keyMatches truncatedXorBlockCipher p c k ↔ k.toNat % 8 = 1 := by
    intro k
    rw [keyMatches_iff_encrypt]
    have hlhs : ∀ x : BitVec 4,
        truncatedXorBlockCipher (BitString.equivBitVec.symm x) 0 =
          BitString.fstBits (a := 3) (b := 1) (BitString.equivBitVec.symm x) := by
      intro x
      change (0 : BitString 3) + BitString.fstBits (a := 3) (b := 1) _ = _
      exact zero_add _
    change truncatedXorBlockCipher (BitString.equivBitVec.symm k) 0 =
      truncatedXorBlockCipher (BitString.equivBitVec.symm 9#4) 0 ↔ k.toNat % 8 = 1
    rw [hlhs k, hlhs 9#4]
    have hfin := fin16_testBits_iff_mod_eight ⟨k.toNat, k.isLt⟩
    constructor
    · intro heq
      have hbits : ∀ i : Fin 3, k[i.val] = (9#4 : BitVec 4)[i.val] := by
        intro i
        have hi := congrFun heq i
        simpa [BitString.fstBits_apply, BitString.equivBitVec_symm_apply] using hi
      have h0 := hbits ⟨0, by decide⟩
      have h1 := hbits ⟨1, by decide⟩
      have h2 := hbits ⟨2, by decide⟩
      simp only [BitVec.getElem_eq_testBit_toNat] at h0 h1 h2
      exact hfin.mp ⟨h0, h1, h2⟩
    · intro hmod
      obtain ⟨h0, h1, h2⟩ := hfin.mpr hmod
      funext i
      simp only [BitString.fstBits_apply, BitString.equivBitVec_symm_apply,
        BitVec.getElem_eq_testBit_toNat]
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  have hm1 : keyMatches truncatedXorBlockCipher p c 1#4 := (hmatch_iff 1#4).mpr (by decide)
  have hm9 : keyMatches truncatedXorBlockCipher p c 9#4 := (hmatch_iff 9#4).mpr (by decide)
  have hdev0 : kaaSearch truncatedXorBlockCipher p c (P ⟨0, by decide⟩) = some 1#4 := by
    have h1_in : (1#4 : BitVec 4) ∈ (P ⟨0, by decide⟩).keyFinset := by
      rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition, toNat_last_balancedPartition,
        balancedStart_of_dvd (by decide), balancedStart_of_dvd (by decide)]
      decide
    have hsome : (kaaSearch truncatedXorBlockCipher p c (P ⟨0, by decide⟩)).isSome = true :=
      (kaaSearch_isSome_iff _ _ _ _).mpr ⟨1#4, h1_in, hm1⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hkin, hkmatch⟩ := kaaSearch_sound _ _ _ _ hk
    rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition, toNat_last_balancedPartition,
      balancedStart_of_dvd (by decide), balancedStart_of_dvd (by decide)] at hkin
    have hkmod := (hmatch_iff k).mp hkmatch
    have hkeq : k = 1#4 := BitVec.eq_of_toNat_eq (by
      have h0 : 0 * (2 ^ 4 / 4) = 0 := by decide
      have h1 : (0 + 1) * (2 ^ 4 / 4) - 1 = 3 := by decide
      have h1val : (1#4 : BitVec 4).toNat = 1 := rfl
      simp only at hkin
      omega)
    rwa [hkeq] at hk
  have hdev2 : kaaSearch truncatedXorBlockCipher p c (P ⟨2, by decide⟩) = some 9#4 := by
    have h9_in : (9#4 : BitVec 4) ∈ (P ⟨2, by decide⟩).keyFinset := by
      rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition, toNat_last_balancedPartition,
        balancedStart_of_dvd (by decide), balancedStart_of_dvd (by decide)]
      decide
    have hsome : (kaaSearch truncatedXorBlockCipher p c (P ⟨2, by decide⟩)).isSome = true :=
      (kaaSearch_isSome_iff _ _ _ _).mpr ⟨9#4, h9_in, hm9⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hkin, hkmatch⟩ := kaaSearch_sound _ _ _ _ hk
    rw [KeyRange.mem_keyFinset_iff, toNat_first_balancedPartition, toNat_last_balancedPartition,
      balancedStart_of_dvd (by decide), balancedStart_of_dvd (by decide)] at hkin
    have hkmod := (hmatch_iff k).mp hkmatch
    have hkeq : k = 9#4 := BitVec.eq_of_toNat_eq (by
      have h0 : 2 * (2 ^ 4 / 4) = 8 := by decide
      have h1 : (2 + 1) * (2 ^ 4 / 4) - 1 = 11 := by decide
      have h9val : (9#4 : BitVec 4).toNat = 9 := rfl
      simp only at hkin
      omega)
    rwa [hkeq] at hk
  exact ⟨hdev0, hdev2, hm1, hm9⟩

end Witnesses

end Papers.arxiv_1812_03314
