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

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.FusionTree.WordRAM.MSB
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Version-Boundary Dictionary `M` (Section 4.2, Lemma 9 and Corollary 10)

This module formalizes Lemma 9 (`lem:dictionary`, `main.tex` L1400–1454) and Corollary 10
(`main.tex` L1456–1463) of Kammer and Sajenko (`arXiv:1803.09675`): a dynamic version-boundary
dictionary `M` supporting up to `c * w` versions (`O(w)` words on a `w`-bit Word RAM) with:
- `add(n)`: `O(1)` amortized time (appending boundary `n` and clamping all prior minimal
  boundaries to `min · n`);
- `minbound(ver)`: strict `O(1)` worst-case time;
- `remove(j)`: strict `O(1)` worst-case time (removing the `j` latest versions);
- `isValidChain(ver, blk)` (Corollary 10): strict `O(1)` worst-case time validity test
  `decide (blk ≤ minbound(ver))`.

The implementation uses a `c * w`-word table `T` and a `c`-word active-endpoint bitmask `R`,
computing word-level MSB/CTZ predecessor and successor queries via
`Cslib.DataStructure.FusionTree.WordRAM.MSB.widthMSB` (Fredman–Willard fusion arithmetic,
no lookup tables and zero extra axioms).

## Main definitions

* `VerDictOp`, `verDictSpec`: abstract specification of `M` on monotone boundary lists.
* `wordCTZ`, `succR`, `prevR`, `bitTruncateAndSet`: `O(c)` Word-RAM bitset operations via
  `MSB.widthMSB`.
* `VerDictState`, `verDictStep`, `VerDictExec`, `VerDictRep`: concrete `c * w + c + 1`-word
  implementation and representation invariant.

## Main results

* `lemma9_version_dict_impl`: `StateTransitionImpl` correctness certificate.
* `lemma9_version_dict_amortized`: `Cslib.DataStructure.Amortized` `O(1)` amortized bound with
  potential `(c + 3) * popcount(R)`.
* `lemma9_minbound_remove_worstCase`, `corollary10_valid_chain`: strict worst-case `O(1)` bounds
  for `minbound`, `remove`, and chain-validity checking.
* `versionDict_nonvacuity_witness`: concrete execution witness on `c = 2, w = 8`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.DataStructure
open Cslib.DataStructure.FusionTree.WordRAM

/-! ## Section 1: Abstract Specification of the Version-Boundary Dictionary `M` -/

/-- Operations of Lemma 9's version-boundary dictionary `M` plus Corollary 10's validity test. -/
inductive VerDictOp where
  | add (bound : ℕ)
  | minbound (ver : ℕ)
  | remove (count : ℕ)
  | isValidChain (ver blk : ℕ)
  deriving DecidableEq, Repr

/-- Result types of `VerDictOp`. -/
abbrev VerDictOp.Result : VerDictOp → Type
  | .add _ => Unit
  | .minbound _ => ℕ
  | .remove _ => Unit
  | .isValidChain _ _ => Bool

/-- Deterministic abstract transition function of `M` on the list `s` of minimal boundaries
`[n*_0, ..., n*_{v-1}]`. -/
@[expose] def verDictStepFn (s : List ℕ) : (o : VerDictOp) → List ℕ × o.Result
  | .add n => (s.map (min · n) ++ [n], ())
  | .minbound ver => (s, s.getD ver 0)
  | .remove j => (s.take (s.length - j), ())
  | .isValidChain ver blk => (s, decide (blk ≤ s.getD ver 0))

/-- Equation lemma for `verDictStepFn` on `.add`. -/
@[simp] theorem verDictStepFn_add (s : List ℕ) (n : ℕ) :
    verDictStepFn s (.add n) = (s.map (min · n) ++ [n], ()) := rfl

/-- Equation lemma for `verDictStepFn` on `.minbound`. -/
@[simp] theorem verDictStepFn_minbound (s : List ℕ) (ver : ℕ) :
    verDictStepFn s (.minbound ver) = (s, s.getD ver 0) := rfl

/-- Equation lemma for `verDictStepFn` on `.remove`. -/
@[simp] theorem verDictStepFn_remove (s : List ℕ) (j : ℕ) :
    verDictStepFn s (.remove j) = (s.take (s.length - j), ()) := rfl

/-- Equation lemma for `verDictStepFn` on `.isValidChain`. -/
@[simp] theorem verDictStepFn_isValidChain (s : List ℕ) (ver blk : ℕ) :
    verDictStepFn s (.isValidChain ver blk) = (s, decide (blk ≤ s.getD ver 0)) := rfl

/-- Preconditions for `M` holding at most `cap` versions (`cap = c * w`). -/
@[expose] def verDictValid (cap : ℕ) (s : List ℕ) : VerDictOp → Prop
  | .add _ => s.length < cap
  | .minbound ver => ver < s.length
  | .remove j => j ≤ s.length
  | .isValidChain ver _ => ver < s.length

/-- Equation lemma for `verDictValid` on `.add`. -/
@[simp] theorem verDictValid_add (cap : ℕ) (s : List ℕ) (n : ℕ) :
    verDictValid cap s (.add n) ↔ s.length < cap := Iff.rfl

/-- Equation lemma for `verDictValid` on `.minbound`. -/
@[simp] theorem verDictValid_minbound (cap : ℕ) (s : List ℕ) (ver : ℕ) :
    verDictValid cap s (.minbound ver) ↔ ver < s.length := Iff.rfl

/-- Equation lemma for `verDictValid` on `.remove`. -/
@[simp] theorem verDictValid_remove (cap : ℕ) (s : List ℕ) (j : ℕ) :
    verDictValid cap s (.remove j) ↔ j ≤ s.length := Iff.rfl

/-- Equation lemma for `verDictValid` on `.isValidChain`. -/
@[simp] theorem verDictValid_isValidChain (cap : ℕ) (s : List ℕ) (ver blk : ℕ) :
    verDictValid cap s (.isValidChain ver blk) ↔ ver < s.length := Iff.rfl

/-- Abstract `StateTransitionSpec` of Lemma 9's version-boundary dictionary `M`. -/
abbrev verDictSpec (cap : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn verDictStepFn (verDictValid cap)

/-! ## Section 2: Word-RAM `MSB.widthMSB` Predecessor/Successor on `c`-Word Bitsets -/

/-- Lowest set bit index of nonzero `x < 2 ^ w`, computed via `MSB.widthMSB` in `O(1)` Word-RAM
operations (`x - (x &&& (x - 1)) = 2 ^ ctz`). -/
@[expose] def wordCTZ (w x : ℕ) : ℕ :=
  MSB.widthMSB w (x - (x &&& (x - 1)))

private theorem testBit_log2_of_ne_zero {x : ℕ} (hx : x ≠ 0) : x.testBit x.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hx
  have h2 : x < 2 ^ (x.log2 + 1) := (Nat.log2_lt hx).mp (Nat.lt_succ_self _)
  have hdiv : x / 2 ^ x.log2 = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ] at h2; linarith)
  simp [hdiv]

private theorem testBit_gt_log2_false {x j : ℕ} (hx : x ≠ 0) (hj : x.log2 < j) :
    x.testBit j = false := by
  have hlt : x < 2 ^ j :=
    lt_of_lt_of_le ((Nat.log2_lt hx).mp (Nat.lt_succ_self _))
      (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; decide

/-- Exact specification of `MSB.widthMSB` as highest set bit for `0 < x < 2 ^ w`. -/
theorem wordMSB_spec {w x : ℕ} (hx0 : x ≠ 0) (hx : x < 2 ^ w) :
    MSB.widthMSB w x < w ∧
    x.testBit (MSB.widthMSB w x) = true ∧
    (∀ j, MSB.widthMSB w x < j → x.testBit j = false) := by
  rw [MSB.widthMSB_eq_log2 hx]
  exact ⟨(Nat.log2_lt hx0).mpr hx, testBit_log2_of_ne_zero hx0,
    fun j hj => testBit_gt_log2_false hx0 hj⟩

/-- Exact specification of `wordCTZ w x` as lowest set bit for `0 < x < 2 ^ w`. -/
theorem wordCTZ_spec {w x : ℕ} (hx0 : x ≠ 0) (hx : x < 2 ^ w) :
    wordCTZ w x < w ∧
    x.testBit (wordCTZ w x) = true ∧
    (∀ j < wordCTZ w x, x.testBit j = false) := by
  have hex : ∃ b, x.testBit b = true := ⟨x.log2, testBit_log2_of_ne_zero hx0⟩
  classical
  let b := Nat.find hex
  have hb_set : x.testBit b = true := Nat.find_spec hex
  have hb_min : ∀ j < b, x.testBit j = false := fun j hj => by
    cases h : x.testBit j
    · rfl
    · exact absurd h (by simpa using Nat.find_min hex hj)
  have hb_lt : b < w := by
    by_contra hge
    have hlt : x < 2 ^ b := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    have hfl : x.testBit b = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; decide
    rw [hb_set] at hfl; simp at hfl
  have hdiv : 2 ^ b ∣ x := by
    have hmod : x % 2 ^ b = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < b
      · simp [hj, hb_min j hj]
      · simp [hj]
    exact Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨q, hq⟩ := hdiv
  have hq_odd : q % 2 = 1 := by
    have := hb_set
    rw [hq, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)] at this
    simpa using this
  have hq_pos : 0 < q := by omega
  have hxm1 : x - 1 = 2 ^ b * (q - 1) + (2 ^ b - 1) := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ b ≤ 2 ^ b * q := Nat.le_mul_of_pos_right _ hq_pos
    have hmul : 2 ^ b * (q - 1) = 2 ^ b * q - 2 ^ b := by rw [Nat.mul_sub, Nat.mul_one]
    rw [hq, hmul]; omega
  have hand_eq : x &&& (x - 1) = 2 ^ b * (q - 1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and]
    by_cases hj : j < b
    · have hmod : (2 ^ b * (q - 1)) % 2 ^ b = 0 := Nat.mul_mod_right _ _
      have hm := congrArg (fun y : ℕ => y.testBit j) hmod
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.zero_testBit] at hm
      rw [hb_min j hj, Bool.false_and, hm]
    · have hj_ge : b ≤ j := by omega
      have hshift : ∀ y, y.testBit j = (y / 2 ^ b).testBit (j - b) := fun y => by
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hj_ge]
      have hd1 : x / 2 ^ b = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
      have hd2 : (x - 1) / 2 ^ b = q - 1 := by
        rw [hxm1, Nat.mul_add_div (Nat.two_pow_pos b),
          Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos), add_zero]
      have hd3 : (2 ^ b * (q - 1)) / 2 ^ b = q - 1 :=
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)
      rw [hshift x, hshift (x - 1), hshift (2 ^ b * (q - 1)), hd1, hd2, hd3]
      by_cases hjb : j = b
      · subst hjb; simp only [Nat.sub_self, Nat.testBit_zero]
        have : (q - 1) % 2 = 0 := by omega
        simp [this]
      · have hstep : ∀ y, y.testBit (j - b) = (y / 2).testBit (j - b - 1) := fun y => by
          rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.testBit_div_two_pow,
            show j - b - 1 + 1 = j - b by omega]
        have hq_even : (q - 1) / 2 = q / 2 := by omega
        rw [hstep q, hstep (q - 1), hq_even, Bool.and_self]
  have hdiff : x - (x &&& (x - 1)) = 2 ^ b := by
    rw [hand_eq, hq, ← Nat.mul_sub]
    have : q - (q - 1) = 1 := by omega
    rw [this, Nat.mul_one]
  have hctz : wordCTZ w x = b := by
    unfold wordCTZ
    rw [hdiff, MSB.widthMSB_eq_log2 (Nat.pow_lt_pow_right (by decide) hb_lt), Nat.log2_two_pow]
  rw [hctz]
  exact ⟨hb_lt, hb_set, hb_min⟩

/-- Test bit `u` in the `c`-word bitset `R : Fin c → ℕ` (width `w` bits per word). -/
@[expose] def bitTest {c : ℕ} (R : Fin c → ℕ) (w u : ℕ) : Bool :=
  if h : u / w < c then (R ⟨u / w, h⟩).testBit (u % w) else false

/-- Set bit `u` in `R`. -/
def bitSet {c : ℕ} (R : Fin c → ℕ) (w u : ℕ) : Fin c → ℕ :=
  if h : u / w < c then
    Function.update R ⟨u / w, h⟩ (R ⟨u / w, h⟩ ||| (1 <<< (u % w)))
  else R

/-- Clear bit `u` in `R`. -/
def bitClear {c : ℕ} (R : Fin c → ℕ) (w u : ℕ) : Fin c → ℕ :=
  if h : u / w < c then
    Function.update R ⟨u / w, h⟩ (R ⟨u / w, h⟩ &&& (R ⟨u / w, h⟩ ^^^ (1 <<< (u % w))))
  else R

/-- Keep all bits `< u`, set bit `u`, and clear all bits `> u` in `O(c)` word operations. -/
def bitTruncateAndSet {c : ℕ} (R : Fin c → ℕ) (w u : ℕ) : Fin c → ℕ := fun q =>
  if q.val < u / w then R q
  else if q.val = u / w then (R q &&& (2 ^ (u % w) - 1)) ||| (1 <<< (u % w))
  else 0

/-- Total number of set bits across the `c` words of `R` (each `< 2 ^ w`). -/
def bitsetPopcount {c : ℕ} (R : Fin c → ℕ) (w : ℕ) : ℕ :=
  ∑ q : Fin c, ((Finset.range w).filter fun o => (R q).testBit o).card

/-- Scan words `q, q + 1, ..., c - 1` for the first nonzero word and return its lowest set bit. -/
def scanSuccWord {c : ℕ} (R : Fin c → ℕ) (w : ℕ) : ℕ → Option ℕ
  | 0 => none
  | rem + 1 =>
    let q := c - (rem + 1)
    if h : q < c then
      let word := R ⟨q, h⟩
      if word ≠ 0 then some (q * w + wordCTZ w word) else scanSuccWord R w rem
    else none

/-- Smallest set bit `≥ ver` in `R`, computed in `O(c)` Word-RAM operations via `wordCTZ`. -/
def succR {c : ℕ} (R : Fin c → ℕ) (w ver : ℕ) : Option ℕ :=
  let q := ver / w
  let r := ver % w
  if h : q < c then
    let masked := (R ⟨q, h⟩ >>> r) <<< r
    if masked ≠ 0 then some (q * w + wordCTZ w masked)
    else scanSuccWord R w (c - (q + 1))
  else none

/-- Scan words `idx - 1` down to `0` for the highest nonzero word and return its highest set bit. -/
def scanPrevWord {c : ℕ} (R : Fin c → ℕ) (w : ℕ) : ℕ → Option ℕ
  | 0 => none
  | idx + 1 =>
    if h : idx < c then
      let word := R ⟨idx, h⟩
      if word ≠ 0 then some (idx * w + MSB.widthMSB w word) else scanPrevWord R w idx
    else scanPrevWord R w idx

/-- Largest set bit `< ver` in `R`, computed in `O(c)` Word-RAM operations via `MSB.widthMSB`. -/
def prevR {c : ℕ} (R : Fin c → ℕ) (w ver : ℕ) : Option ℕ :=
  let q := ver / w
  let r := ver % w
  if h : q < c then
    let masked := R ⟨q, h⟩ &&& (2 ^ r - 1)
    if masked ≠ 0 then some (q * w + MSB.widthMSB w masked)
    else scanPrevWord R w q
  else scanPrevWord R w c

private theorem bitTest_bitSet {c w u x : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hu : u < c * w) :
    bitTest (bitSet R w u) w x = if x = u then true else bitTest R w x := by
  have huq : u / w < c := (Nat.div_lt_iff_lt_mul hw).mpr hu
  unfold bitTest bitSet
  simp only [huq, ↓reduceDIte]
  by_cases hxq : x / w < c
  · simp only [hxq, ↓reduceDIte]
    by_cases hq : x / w = u / w
    · have hfin : (⟨x / w, hxq⟩ : Fin c) = ⟨u / w, huq⟩ := Fin.ext hq
      rw [hfin, Function.update_self, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow]
      by_cases hxu : x = u
      · subst hxu; simp
      · have hmod : u % w ≠ x % w := fun hm => hxu (by
          have d1 := Nat.div_add_mod x w; have d2 := Nat.div_add_mod u w
          rw [hq] at d1; omega)
        simp [hxu, hmod]
    · have hfin : (⟨x / w, hxq⟩ : Fin c) ≠ ⟨u / w, huq⟩ := fun e => hq (congrArg Fin.val e)
      have hxu : x ≠ u := fun e => hq (by subst e; rfl)
      rw [Function.update_of_ne hfin]; simp [hxu]
  · simp only [hxq, ↓reduceDIte]
    have hxu : x ≠ u := fun e => hxq (e ▸ huq)
    simp [hxu]

private theorem bitTest_bitClear {c w u x : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hu : u < c * w) :
    bitTest (bitClear R w u) w x = if x = u then false else bitTest R w x := by
  have huq : u / w < c := (Nat.div_lt_iff_lt_mul hw).mpr hu
  unfold bitTest bitClear
  simp only [huq, ↓reduceDIte]
  by_cases hxq : x / w < c
  · simp only [hxq, ↓reduceDIte]
    by_cases hq : x / w = u / w
    · have hfin : (⟨x / w, hxq⟩ : Fin c) = ⟨u / w, huq⟩ := Fin.ext hq
      rw [hfin, Function.update_self, Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow]
      by_cases hxu : x = u
      · subst hxu; cases (R ⟨x / w, huq⟩).testBit (x % w) <;> simp
      · have hmod : u % w ≠ x % w := fun hm => hxu (by
          have d1 := Nat.div_add_mod x w; have d2 := Nat.div_add_mod u w
          rw [hq] at d1; omega)
        simp [hxu, hmod]
    · have hfin : (⟨x / w, hxq⟩ : Fin c) ≠ ⟨u / w, huq⟩ := fun e => hq (congrArg Fin.val e)
      have hxu : x ≠ u := fun e => hq (by subst e; rfl)
      rw [Function.update_of_ne hfin]; simp [hxu]
  · simp only [hxq, ↓reduceDIte]
    have hxu : x ≠ u := fun e => hxq (e ▸ huq)
    simp [hxu]

private theorem bitTest_bitTruncateAndSet {c w u x : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hu : u < c * w) :
    bitTest (bitTruncateAndSet R w u) w x =
      if x < u then bitTest R w x else if x = u then true else false := by
  have huq : u / w < c := (Nat.div_lt_iff_lt_mul hw).mpr hu
  unfold bitTest bitTruncateAndSet
  by_cases hxq : x / w < c
  · simp only [hxq, ↓reduceDIte]
    by_cases hltq : x / w < u / w
    · have hxu : x < u := by
        have d1 := Nat.div_add_mod x w; have d2 := Nat.div_add_mod u w
        have m1 := Nat.mod_lt x hw
        have hmul : w * (x / w + 1) ≤ w * (u / w) := Nat.mul_le_mul_left w hltq
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      simp [hltq, hxu]
    · by_cases heqq : x / w = u / w
      · simp only [hltq, ↓reduceIte]
        simp only [heqq, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_two_pow_sub_one, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        have d1 := Nat.div_add_mod x w; have d2 := Nat.div_add_mod u w
        rw [heqq] at d1
        by_cases hxu : x < u
        · have hm : x % w < u % w := by omega
          have hne : u % w ≠ x % w := by omega
          simp [hxu, hm, hne]
        · by_cases hxe : x = u
          · subst hxe; simp
          · have hm : ¬ x % w < u % w := by omega
            have hne : u % w ≠ x % w := by omega
            simp [hxu, hxe, hm, hne]
      · have hgt : u < x := by
          have d1 := Nat.div_add_mod x w; have d2 := Nat.div_add_mod u w
          have m2 := Nat.mod_lt u hw
          have hmul : w * (u / w + 1) ≤ w * (x / w) := Nat.mul_le_mul_left w (by omega)
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega
        have h1 : ¬ x < u := by omega
        have h2 : x ≠ u := by omega
        simp [hltq, heqq, h1, h2]
  · simp only [hxq, ↓reduceDIte]
    have hge : c * w ≤ x := by
      by_contra hlt
      exact hxq ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
    have h1 : ¬ x < u := by omega
    have h2 : x ≠ u := by omega
    simp [h1, h2]

private theorem bitSet_lt {c w u : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) : ∀ q, bitSet R w u q < 2 ^ w := by
  intro q; unfold bitSet
  by_cases h : u / w < c
  · simp only [h, ↓reduceDIte]
    by_cases hq : q = ⟨u / w, h⟩
    · subst hq; rw [Function.update_self, Nat.shiftLeft_eq, one_mul]
      exact Nat.or_lt_two_pow (hR _) (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt u hw))
    · rw [Function.update_of_ne hq]; exact hR q
  · simp only [h, ↓reduceDIte]; exact hR q

private theorem bitClear_lt {c w u : ℕ} {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) : ∀ q, bitClear R w u q < 2 ^ w := by
  intro q; unfold bitClear
  by_cases h : u / w < c
  · simp only [h, ↓reduceDIte]
    by_cases hq : q = ⟨u / w, h⟩
    · subst hq; rw [Function.update_self]
      exact lt_of_le_of_lt Nat.and_le_left (hR _)
    · rw [Function.update_of_ne hq]; exact hR q
  · simp only [h, ↓reduceDIte]; exact hR q

private theorem bitTruncateAndSet_lt {c w u : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) : ∀ q, bitTruncateAndSet R w u q < 2 ^ w := by
  intro q; unfold bitTruncateAndSet
  split_ifs
  · exact hR q
  · rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_left (hR q))
      (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt u hw))
  · exact Nat.two_pow_pos w

private theorem bitsetPopcount_eq_card {c w : ℕ} (hw : 0 < w) {R : Fin c → ℕ} :
    bitsetPopcount R w =
      ((Finset.range (c * w)).filter (fun u => bitTest R w u)).card := by
  unfold bitsetPopcount
  let emb (q : Fin c) : ℕ ↪ ℕ :=
    ⟨fun o => q.val * w + o, fun _ _ h => Nat.add_left_cancel h⟩
  have hpart : (Finset.range (c * w)).filter (fun u => bitTest R w u) =
      Finset.univ.biUnion fun q : Fin c =>
        ((Finset.range w).filter fun o => (R q).testBit o).map (emb q) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨hu, hbit⟩
      have hq : u / w < c := (Nat.div_lt_iff_lt_mul hw).mpr hu
      refine ⟨⟨u / w, hq⟩, u % w, ⟨Nat.mod_lt u hw, ?_⟩, ?_⟩
      · unfold bitTest at hbit; simp only [hq, ↓reduceDIte] at hbit; exact hbit
      · change (u / w) * w + u % w = u
        have := Nat.div_add_mod u w; rw [Nat.mul_comm]; exact this
    · rintro ⟨q, o, ⟨ho, htb⟩, rfl⟩
      change q.val * w + o < c * w ∧ bitTest R w (q.val * w + o) = true
      have hlt : q.val * w + o < c * w := by
        have h1 : (q.val + 1) * w ≤ c * w := Nat.mul_le_mul_right w q.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      refine ⟨hlt, ?_⟩
      have hd : (q.val * w + o) / w = q.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt ho, add_zero]
      have hm : (q.val * w + o) % w = o := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]
      unfold bitTest
      have hq' : (q.val * w + o) / w < c := by rw [hd]; exact q.isLt
      simp only [hq', ↓reduceDIte]
      have hfin : (⟨(q.val * w + o) / w, hq'⟩ : Fin c) = q := Fin.ext hd
      rw [hfin, hm]; exact htb
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => (Finset.card_map _).symm
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    obtain ⟨o₁, ⟨ho₁, _⟩, rfl⟩ := hx₁
    obtain ⟨o₂, ⟨ho₂, _⟩, hEq⟩ := hx₂
    change q₂.val * w + o₂ = q₁.val * w + o₁ at hEq
    have hd1 : (q₁.val * w + o₁) / w = q₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt ho₁, add_zero]
    have hd2 : (q₂.val * w + o₂) / w = q₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt ho₂, add_zero]
    exact hne (Fin.ext (by rw [← hd1, ← hEq, hd2]))

private theorem bitsetPopcount_bitSet {c w u : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hu : u < c * w) (hf : bitTest R w u = false) :
    bitsetPopcount (bitSet R w u) w = bitsetPopcount R w + 1 := by
  rw [bitsetPopcount_eq_card hw, bitsetPopcount_eq_card hw]
  have heq : (Finset.range (c * w)).filter (fun x => bitTest (bitSet R w u) w x) =
      insert u ((Finset.range (c * w)).filter (fun x => bitTest R w x)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      bitTest_bitSet hw hu]
    by_cases h : x = u
    · subst h; simp [hu]
    · simp [h]
  rw [heq, Finset.card_insert_of_notMem (by simp [hf])]

private theorem bitsetPopcount_bitClear {c w u : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hu : u < c * w) (ht : bitTest R w u = true) :
    bitsetPopcount (bitClear R w u) w + 1 = bitsetPopcount R w := by
  rw [bitsetPopcount_eq_card hw, bitsetPopcount_eq_card hw]
  have heq : (Finset.range (c * w)).filter (fun x => bitTest (bitClear R w u) w x) =
      ((Finset.range (c * w)).filter (fun x => bitTest R w x)).erase u := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
      bitTest_bitClear hw hu]
    by_cases h : x = u
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_erase_add_one (by simp [hu, ht])]

private theorem bitsetPopcount_bitTruncateAndSet_le {c w u : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hu : u < c * w) (hex : ∃ z, u ≤ z ∧ z < c * w ∧ bitTest R w z = true) :
    bitsetPopcount (bitTruncateAndSet R w u) w ≤ bitsetPopcount R w := by
  obtain ⟨z, huz, hzcw, hzt⟩ := hex
  rw [bitsetPopcount_eq_card hw, bitsetPopcount_eq_card hw]
  let S := (Finset.range (c * w)).filter (fun x => bitTest R w x)
  let Slt := (Finset.range (c * w)).filter (fun x => x < u ∧ bitTest R w x)
  have hsub : (Finset.range (c * w)).filter (fun x => bitTest (bitTruncateAndSet R w u) w x) =
      insert u Slt := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Slt,
      bitTest_bitTruncateAndSet hw hu]
    by_cases hlt : x < u
    · have hne : x ≠ u := by omega
      simp [hlt, hne]
    · by_cases heq : x = u
      · subst heq; simp [hu]
      · simp [hlt, heq]
  have hsub2 : insert z Slt ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, S, Slt] at hx ⊢
    rcases hx with rfl | ⟨hxc, _, hbit⟩
    · exact ⟨hzcw, hzt⟩
    · exact ⟨hxc, hbit⟩
  have hz_not : z ∉ Slt := by simp [Slt]; omega
  have hu_not : u ∉ Slt := by simp [Slt]
  rw [hsub, Finset.card_insert_of_notMem hu_not]
  calc Slt.card + 1 = (insert z Slt).card := (Finset.card_insert_of_notMem hz_not).symm
    _ ≤ S.card := Finset.card_le_card hsub2

private theorem scanSuccWord_spec {c w : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) :
    ∀ rem ≤ c,
      (∀ u, scanSuccWord R w rem = some u →
        (c - rem) * w ≤ u ∧ u < c * w ∧ bitTest R w u = true ∧
        ∀ j, (c - rem) * w ≤ j → j < u → bitTest R w j = false) ∧
      (scanSuccWord R w rem = none →
        ∀ j, (c - rem) * w ≤ j → j < c * w → bitTest R w j = false) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    refine ⟨fun _ h => by simp [scanSuccWord] at h, fun _ j hj1 hj2 => by simp at hj1; omega⟩
  | succ rem ih =>
    intro hle
    have hq_lt : c - (rem + 1) < c := by omega
    unfold scanSuccWord
    dsimp only
    simp only [hq_lt, ↓reduceDIte]
    generalize hq_eq : c - (rem + 1) = q at hq_lt ⊢
    split_ifs with hnz
    · have ⟨hctz_lt, hctz_set, hctz_min⟩ := wordCTZ_spec hnz (hR ⟨q, hq_lt⟩)
      refine ⟨fun u hu => ?_, fun h => by simp at h⟩
      simp only [Option.some.injEq] at hu; subst hu
      have hu_lt : q * w + wordCTZ w (R ⟨q, hq_lt⟩) < c * w := by
        have h1 : (q + 1) * w ≤ c * w := Nat.mul_le_mul_right w hq_lt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hd : (q * w + wordCTZ w (R ⟨q, hq_lt⟩)) / w = q := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hctz_lt, add_zero]
      have hm : (q * w + wordCTZ w (R ⟨q, hq_lt⟩)) % w = wordCTZ w (R ⟨q, hq_lt⟩) := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hctz_lt]
      refine ⟨Nat.le_add_right _ _, hu_lt, ?_, fun j hj1 hj2 => ?_⟩
      · unfold bitTest
        have hq' : (q * w + wordCTZ w (R ⟨q, hq_lt⟩)) / w < c := by rw [hd]; exact hq_lt
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨(q * w + wordCTZ w (R ⟨q, hq_lt⟩)) / w, hq'⟩ : Fin c) =
            ⟨q, hq_lt⟩ := Fin.ext hd
        rw [hfin, hm]; exact hctz_set
      · have hqj : j / w = q := by
          have d := Nat.div_add_mod j w; have m := Nat.mod_lt j hw
          have h1 : q ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr hj1
          have h2 : j / w ≤ q := by
            by_contra hgt
            have : (q + 1) * w ≤ (j / w) * w := Nat.mul_le_mul_right w (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; rw [Nat.mul_comm] at d; omega
          omega
        have hmj : j % w < wordCTZ w (R ⟨q, hq_lt⟩) := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq_lt
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨q, hq_lt⟩ := Fin.ext hqj
        rw [hfin]; exact hctz_min _ hmj
    · have hRq0 : R ⟨q, hq_lt⟩ = 0 := Classical.not_not.mp hnz
      have ⟨ih_some, ih_none⟩ := ih (by omega)
      have hq1 : c - rem = q + 1 := by omega
      have hq_false : ∀ j, q * w ≤ j → j < (q + 1) * w → bitTest R w j = false :=
        fun j hj1 hj2 => by
        have hqj : j / w = q := by
          have d := Nat.div_add_mod j w; have m := Nat.mod_lt j hw
          have h1 : q ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr hj1
          have h2 : j / w < q + 1 := (Nat.div_lt_iff_lt_mul hw).mpr hj2
          omega
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq_lt
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨q, hq_lt⟩ := Fin.ext hqj
        rw [hfin, hRq0, Nat.zero_testBit]
      refine ⟨fun u hu => ?_, fun hn j hj1 hj2 => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih_some u hu
        rw [hq1] at h1 h4
        have hle1 : q * w ≤ (q + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ q)
        refine ⟨le_trans hle1 h1, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hjq : j < (q + 1) * w
        · exact hq_false j hj1 hjq
        · exact h4 j (by omega) hj2
      · by_cases hjq : j < (q + 1) * w
        · exact hq_false j hj1 hjq
        · exact ih_none hn j (by rw [hq1]; omega) hj2

/-- Exact specification of `succR`: returns the smallest `u ≥ ver` with `bitTest R w u = true`,
or `none` if no such `u < c * w` exists. -/
theorem succR_spec {c w ver : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) :
    (∀ u, succR R w ver = some u →
      ver ≤ u ∧ u < c * w ∧ bitTest R w u = true ∧
      ∀ j, ver ≤ j → j < u → bitTest R w j = false) ∧
    (succR R w ver = none → ∀ j, ver ≤ j → j < c * w → bitTest R w j = false) := by
  unfold succR
  dsimp only
  set q := ver / w
  set r := ver % w
  have hr_lt : r < w := Nat.mod_lt ver hw
  have hdm := Nat.div_add_mod ver w
  have hver_eq : q * w + r = ver := by rw [Nat.mul_comm]; exact hdm
  by_cases hq : q < c
  · simp only [hq, ↓reduceDIte]
    set masked := (R ⟨q, hq⟩ >>> r) <<< r
    have hmasked_bit : ∀ k, masked.testBit k = if r ≤ k then (R ⟨q, hq⟩).testBit k else false := by
      intro k
      simp only [masked, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hk : r ≤ k
      · simp [hk, Nat.add_sub_cancel' hk]
      · simp [hk]
    have hmasked_lt : masked < 2 ^ w := by
      have h1 : R ⟨q, hq⟩ >>> r < 2 ^ (w - r) := by
        rw [Nat.shiftRight_eq_div_pow]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hr_lt)]; exact hR ⟨q, hq⟩)
      unfold masked; rw [Nat.shiftLeft_eq]
      calc (R ⟨q, hq⟩ >>> r) * 2 ^ r < 2 ^ (w - r) * 2 ^ r :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos r)
        _ = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hr_lt)]
    split_ifs with hnz
    · have ⟨hctz_lt, hctz_set, hctz_min⟩ := wordCTZ_spec hnz hmasked_lt
      have hr_le_ctz : r ≤ wordCTZ w masked := by
        by_contra hlt
        rw [hmasked_bit] at hctz_set; simp [hlt] at hctz_set
      have hRq_set : (R ⟨q, hq⟩).testBit (wordCTZ w masked) = true := by
        rw [hmasked_bit] at hctz_set; simp only [hr_le_ctz, ↓reduceIte] at hctz_set; exact hctz_set
      refine ⟨fun u hu => ?_, fun h => by simp at h⟩
      simp only [Option.some.injEq] at hu; subst hu
      have hu_lt : q * w + wordCTZ w masked < c * w := by
        have h1 : (q + 1) * w ≤ c * w := Nat.mul_le_mul_right w hq
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hd : (q * w + wordCTZ w masked) / w = q := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hctz_lt, add_zero]
      have hm : (q * w + wordCTZ w masked) % w = wordCTZ w masked := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hctz_lt]
      refine ⟨by omega, hu_lt, ?_, fun j hj1 hj2 => ?_⟩
      · unfold bitTest
        have hq' : (q * w + wordCTZ w masked) / w < c := by rw [hd]; exact hq
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨(q * w + wordCTZ w masked) / w, hq'⟩ : Fin c) = ⟨q, hq⟩ := Fin.ext hd
        rw [hfin, hm]; exact hRq_set
      · have hqj : j / w = q := by
          have d := Nat.div_add_mod j w; have m := Nat.mod_lt j hw
          have h1 : q ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
          have h2 : j / w ≤ q := by
            by_contra hgt
            have : (q + 1) * w ≤ (j / w) * w := Nat.mul_le_mul_right w (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; rw [Nat.mul_comm] at d; omega
          omega
        have hmj1 : r ≤ j % w := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        have hmj2 : j % w < wordCTZ w masked := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        have hfl := hctz_min (j % w) hmj2
        rw [hmasked_bit] at hfl; simp only [hmj1, ↓reduceIte] at hfl
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨q, hq⟩ := Fin.ext hqj
        rw [hfin]; exact hfl
    · have hm0 : masked = 0 := Classical.not_not.mp hnz
      have htail_false : ∀ j, ver ≤ j → j < (q + 1) * w → bitTest R w j = false :=
        fun j hj1 hj2 => by
        have hqj : j / w = q := by
          have h1 : q ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
          have h2 : j / w < q + 1 := (Nat.div_lt_iff_lt_mul hw).mpr hj2
          omega
        have hmj : r ≤ j % w := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        have h0 := congrArg (fun y : ℕ => y.testBit (j % w)) hm0
        rw [hmasked_bit, Nat.zero_testBit] at h0; simp only [hmj, ↓reduceIte] at h0
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨q, hq⟩ := Fin.ext hqj
        rw [hfin]; exact h0
      have ⟨hs_some, hs_none⟩ := scanSuccWord_spec hw hR (c - (q + 1)) (Nat.sub_le c (q + 1))
      have hsub : c - (c - (q + 1)) = q + 1 := Nat.sub_sub_self (Nat.succ_le_of_lt hq)
      rw [hsub] at hs_some hs_none
      refine ⟨fun u hu => ?_, fun hn j hj1 hj2 => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hs_some u hu
        refine ⟨by rw [Nat.add_mul, Nat.one_mul] at h1; omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hjq : j < (q + 1) * w
        · exact htail_false j hj1 hjq
        · exact h4 j (by omega) hj2
      · by_cases hjq : j < (q + 1) * w
        · exact htail_false j hj1 hjq
        · exact hs_none hn j (by omega) hj2
  · simp only [hq, ↓reduceDIte]
    have hge : c * w ≤ ver := by
      by_contra hlt
      exact hq ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
    exact ⟨fun _ h => by simp at h, fun _ j hj1 hj2 => by omega⟩

private theorem scanPrevWord_spec {c w : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) :
    ∀ idx ≤ c,
      (∀ u, scanPrevWord R w idx = some u →
        u < idx * w ∧ bitTest R w u = true ∧
        ∀ j, u < j → j < idx * w → bitTest R w j = false) ∧
      (scanPrevWord R w idx = none → ∀ j < idx * w, bitTest R w j = false) := by
  intro idx
  induction idx with
  | zero => intro _; exact ⟨fun _ h => by simp [scanPrevWord] at h, fun _ j hj => by simp at hj⟩
  | succ idx ih =>
    intro hle
    have hq_lt : idx < c := by omega
    unfold scanPrevWord
    dsimp only
    simp only [hq_lt, ↓reduceDIte]
    split_ifs with hnz
    · have ⟨hmsb_lt, hmsb_set, hmsb_max⟩ := wordMSB_spec hnz (hR ⟨idx, hq_lt⟩)
      refine ⟨fun u hu => ?_, fun h => by simp at h⟩
      simp only [Option.some.injEq] at hu; subst hu
      have hu_lt : idx * w + MSB.widthMSB w (R ⟨idx, hq_lt⟩) < (idx + 1) * w := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hd : (idx * w + MSB.widthMSB w (R ⟨idx, hq_lt⟩)) / w = idx := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hmsb_lt, add_zero]
      have hm : (idx * w + MSB.widthMSB w (R ⟨idx, hq_lt⟩)) % w =
          MSB.widthMSB w (R ⟨idx, hq_lt⟩) := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmsb_lt]
      refine ⟨hu_lt, ?_, fun j hj1 hj2 => ?_⟩
      · unfold bitTest
        have hq' : (idx * w + MSB.widthMSB w (R ⟨idx, hq_lt⟩)) / w < c := by rw [hd]; exact hq_lt
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨(idx * w + MSB.widthMSB w (R ⟨idx, hq_lt⟩)) / w, hq'⟩ : Fin c) =
            ⟨idx, hq_lt⟩ := Fin.ext hd
        rw [hfin, hm]; exact hmsb_set
      · have hqj : j / w = idx := by
          have h1 : idx ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
          have h2 : j / w < idx + 1 := (Nat.div_lt_iff_lt_mul hw).mpr hj2
          omega
        have hmj : MSB.widthMSB w (R ⟨idx, hq_lt⟩) < j % w := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq_lt
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨idx, hq_lt⟩ := Fin.ext hqj
        rw [hfin]; exact hmsb_max _ hmj
    · have hRq0 : R ⟨idx, hq_lt⟩ = 0 := Classical.not_not.mp hnz
      have ⟨ih_some, ih_none⟩ := ih (by omega)
      have hq_false : ∀ j, idx * w ≤ j → j < (idx + 1) * w → bitTest R w j = false :=
        fun j hj1 hj2 => by
        have hqj : j / w = idx := by
          have h1 : idx ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr hj1
          have h2 : j / w < idx + 1 := (Nat.div_lt_iff_lt_mul hw).mpr hj2
          omega
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq_lt
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨idx, hq_lt⟩ := Fin.ext hqj
        rw [hfin, hRq0, Nat.zero_testBit]
      refine ⟨fun u hu => ?_, fun hn j hj => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := ih_some u hu
        have hle1 : idx * w ≤ (idx + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ idx)
        refine ⟨lt_of_lt_of_le h1 hle1, h2, fun j hj1 hj2 => ?_⟩
        by_cases hjq : j < idx * w
        · exact h3 j hj1 hjq
        · exact hq_false j (by omega) hj2
      · by_cases hjq : j < idx * w
        · exact ih_none hn j hjq
        · exact hq_false j (by omega) hj

/-- Exact specification of `prevR`: returns the largest `u < ver` with `bitTest R w u = true`,
or `none` if no such `u` exists (assuming `ver ≤ c * w`). -/
theorem prevR_spec {c w ver : ℕ} (hw : 0 < w) {R : Fin c → ℕ}
    (hR : ∀ q, R q < 2 ^ w) (hver : ver ≤ c * w) :
    (∀ u, prevR R w ver = some u →
      u < ver ∧ bitTest R w u = true ∧
      ∀ j, u < j → j < ver → bitTest R w j = false) ∧
    (prevR R w ver = none → ∀ j < ver, bitTest R w j = false) := by
  unfold prevR
  dsimp only
  set q := ver / w
  set r := ver % w
  have hr_lt : r < w := Nat.mod_lt ver hw
  have hver_eq : q * w + r = ver := by rw [Nat.mul_comm]; exact Nat.div_add_mod ver w
  by_cases hq : q < c
  · simp only [hq, ↓reduceDIte]
    set masked := R ⟨q, hq⟩ &&& (2 ^ r - 1)
    have hmasked_bit : ∀ k, masked.testBit k = if k < r then (R ⟨q, hq⟩).testBit k else false := by
      intro k
      simp only [masked, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < r <;> simp [hk]
    have hmasked_lt : masked < 2 ^ w := lt_of_le_of_lt Nat.and_le_left (hR ⟨q, hq⟩)
    split_ifs with hnz
    · have ⟨hmsb_lt, hmsb_set, hmsb_max⟩ := wordMSB_spec hnz hmasked_lt
      have hmsb_lt_r : MSB.widthMSB w masked < r := by
        by_contra hge
        rw [hmasked_bit] at hmsb_set; simp [hge] at hmsb_set
      have hRq_set : (R ⟨q, hq⟩).testBit (MSB.widthMSB w masked) = true := by
        rw [hmasked_bit] at hmsb_set; simp only [hmsb_lt_r, ↓reduceIte] at hmsb_set; exact hmsb_set
      refine ⟨fun u hu => ?_, fun h => by simp at h⟩
      simp only [Option.some.injEq] at hu; subst hu
      have hd : (q * w + MSB.widthMSB w masked) / w = q := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hmsb_lt, add_zero]
      have hm : (q * w + MSB.widthMSB w masked) % w = MSB.widthMSB w masked := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmsb_lt]
      refine ⟨by omega, ?_, fun j hj1 hj2 => ?_⟩
      · unfold bitTest
        have hq' : (q * w + MSB.widthMSB w masked) / w < c := by rw [hd]; exact hq
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨(q * w + MSB.widthMSB w masked) / w, hq'⟩ : Fin c) = ⟨q, hq⟩ :=
          Fin.ext hd
        rw [hfin, hm]; exact hRq_set
      · have hqj : j / w = q := by
          have h1 : q ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
          have h2 : j / w < q + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by
            rw [Nat.add_mul, Nat.one_mul]; omega)
          omega
        have hmj1 : MSB.widthMSB w masked < j % w := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        have hmj2 : j % w < r := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        have hfl := hmsb_max (j % w) hmj1
        rw [hmasked_bit] at hfl; simp only [hmj2, ↓reduceIte] at hfl
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨q, hq⟩ := Fin.ext hqj
        rw [hfin]; exact hfl
    · have hm0 : masked = 0 := Classical.not_not.mp hnz
      have hhead_false : ∀ j, q * w ≤ j → j < ver → bitTest R w j = false := fun j hj1 hj2 => by
        have hqj : j / w = q := by
          have h1 : q ≤ j / w := (Nat.le_div_iff_mul_le hw).mpr hj1
          have h2 : j / w < q + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by
            rw [Nat.add_mul, Nat.one_mul]; omega)
          omega
        have hmj : j % w < r := by
          have d := Nat.div_add_mod j w; rw [hqj, Nat.mul_comm] at d; omega
        have h0 := congrArg (fun y : ℕ => y.testBit (j % w)) hm0
        rw [hmasked_bit, Nat.zero_testBit] at h0; simp only [hmj, ↓reduceIte] at h0
        unfold bitTest
        have hq' : j / w < c := by rw [hqj]; exact hq
        simp only [hq', ↓reduceDIte]
        have hfin : (⟨j / w, hq'⟩ : Fin c) = ⟨q, hq⟩ := Fin.ext hqj
        rw [hfin]; exact h0
      have ⟨hp_some, hp_none⟩ := scanPrevWord_spec hw hR q (le_of_lt hq)
      refine ⟨fun u hu => ?_, fun hn j hj => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hp_some u hu
        refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
        by_cases hjq : j < q * w
        · exact h3 j hj1 hjq
        · exact hhead_false j (by omega) hj2
      · by_cases hjq : j < q * w
        · exact hp_none hn j hjq
        · exact hhead_false j (by omega) hj
  · simp only [hq, ↓reduceDIte]
    have hvc : ver = c * w := by
      have hge : c * w ≤ ver := by
        by_contra hlt
        exact hq ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
      omega
    rw [hvc]
    exact scanPrevWord_spec hw hR c le_rfl

/-! ## Section 3: Concrete `O(w)`-Word Implementation of `M` (Lemma 9 & Corollary 10) -/

/-- Concrete state of Lemma 9's version-boundary dictionary `M` with capacity `c * w` versions.
Total space is `c * w + c + 1` words (`O(w)` words for constant `c`). -/
@[ext]
structure VerDictState (c w : ℕ) where
  /-- Number of currently registered versions (`≤ c * w`). -/
  verCount : ℕ
  /-- Table storing the boundary value for each version index. -/
  T : Fin (c * w) → ℕ
  /-- `c`-word bitset `R` marking active right-endpoint versions of the suffix-minimum stack. -/
  R : Fin c → ℕ

/-- Word footprint of `VerDictState c w`: `c * w` words for `T`, `c` words for `R`, and `1` word
for `verCount`. -/
@[expose] def verDictWords (c w : ℕ) : ℕ := c * w + c + 1

/-- Empty version dictionary (`0` versions). -/
def VerDictState.empty (c w : ℕ) : VerDictState c w :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- Pop all active right-endpoints `< v` whose stored boundary is `≥ n`, returning
`(R', numPopped)`. Each popped bit decreases `bitsetPopcount R w` by `1`. -/
def addPopLoop {c : ℕ} (w : ℕ) (T : Fin (c * w) → ℕ) (n : ℕ) :
    ℕ → (Fin c → ℕ) → ℕ → (Fin c → ℕ) × ℕ
  | 0, R, _ => (R, 0)
  | fuel + 1, R, cursor =>
    match prevR R w cursor with
    | none => (R, 0)
    | some u =>
      if h : u < c * w then
        if n ≤ T ⟨u, h⟩ then
          let r := addPopLoop w T n fuel (bitClear R w u) u
          (r.1, r.2 + 1)
        else (R, 0)
      else (R, 0)

/-- Lookup `minbound(ver)` in `O(c)` worst-case time via `succR` (`MSB.widthMSB`). -/
def VerDictState.minbound {c w : ℕ} (st : VerDictState c w) (ver : ℕ) : ℕ :=
  match succR st.R w ver with
  | none => 0
  | some u => if h : u < c * w then st.T ⟨u, h⟩ else 0

/-- Corollary 10: constant-time chain validity test `decide (blk ≤ minbound(ver))`. -/
def VerDictState.isValidChain {c w : ℕ} (st : VerDictState c w) (ver blk : ℕ) : Bool :=
  decide (blk ≤ st.minbound ver)

/-- Concrete Word-RAM step function for Lemma 9 & Corollary 10, returning `(st', res, cost)`. -/
def verDictStep (c w : ℕ) (st : VerDictState c w) :
    (o : VerDictOp) → VerDictState c w × o.Result × ℕ
  | .add n =>
    let v := st.verCount
    let (R1, popped) := addPopLoop w st.T n v st.R v
    let T' := if h : v < c * w then Function.update st.T ⟨v, h⟩ n else st.T
    let R' := bitSet R1 w v
    ({ verCount := v + 1, T := T', R := R' }, (), (popped + 1) * (c + 3))
  | .minbound ver => (st, st.minbound ver, c + 2)
  | .remove j =>
    let v' := st.verCount - j
    if v' = 0 then
      (VerDictState.empty c w, (), c + 2)
    else
      let val := st.minbound (v' - 1)
      let T' := if h : v' - 1 < c * w then Function.update st.T ⟨v' - 1, h⟩ val else st.T
      let R' := bitTruncateAndSet st.R w (v' - 1)
      ({ verCount := v', T := T', R := R' }, (), 2 * c + 3)
  | .isValidChain ver blk => (st, st.isValidChain ver blk, c + 3)

/-- Execution relation for Lemma 9's version-boundary dictionary `M`. -/
def VerDictExec (c w : ℕ) : Execution (verDictSpec (c * w)) (VerDictState c w) ℕ :=
  fun st o res st' cost => verDictStep c w st o = (st', res, cost)

/-- Representation invariant linking `VerDictState c w` to a monotone boundary list `s`. -/
def VerDictRep (c w : ℕ) (s : List ℕ) (st : VerDictState c w) : Prop :=
  st.verCount = s.length ∧
  s.length ≤ c * w ∧
  (∀ i j (hi : i < s.length) (hj : j < s.length), i ≤ j → s[i]'hi ≤ s[j]'hj) ∧
  (∀ q : Fin c, st.R q < 2 ^ w) ∧
  (∀ u, s.length ≤ u → bitTest st.R w u = false) ∧
  (0 < s.length → bitTest st.R w (s.length - 1) = true) ∧
  (∀ u (hu : u < s.length) (hucw : u < c * w), bitTest st.R w u = true →
    st.T ⟨u, hucw⟩ = s[u]'hu) ∧
  (∀ u (hu : u + 1 < s.length), bitTest st.R w u = false →
    s[u]'(by omega) = s[u + 1]'hu)

/-- `VerDictState.empty` satisfies `VerDictRep` for `[]`. -/
theorem verDictRep_empty (c w : ℕ) : VerDictRep c w [] (VerDictState.empty c w) :=
  ⟨rfl, Nat.zero_le _, fun _ _ hi => by simp at hi, fun _ => Nat.two_pow_pos w,
   fun _ _ => by unfold bitTest VerDictState.empty; split_ifs <;> simp,
   fun h => by simp at h, fun _ hu _ => by simp at hu, fun _ hu => by simp at hu⟩

private theorem run_eq_of_false_between {c w : ℕ} {s : List ℕ} {st : VerDictState c w}
    (hstep : ∀ u (hu : u + 1 < s.length), bitTest st.R w u = false → s[u]'(by omega) = s[u + 1]'hu)
    {ver u : ℕ} (hvu : ver ≤ u) (hu : u < s.length)
    (hfalse : ∀ j, ver ≤ j → j < u → bitTest st.R w j = false) :
    s[ver]'(by omega) = s[u]'hu := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvu
  have hwalk : ∀ d (hd : ver + d < s.length),
      (∀ j, ver ≤ j → j < ver + d → bitTest st.R w j = false) →
      s[ver]'(by omega) = s[ver + d]'hd := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro hd hf
      have h1 := ih (by omega) (fun j hj1 hj2 => hf j hj1 (by omega))
      have h2 := hstep (ver + d) hd (hf (ver + d) (by omega) (by omega))
      exact h1.trans h2
  exact hwalk d hu hfalse

private theorem minbound_eq_getD {c w : ℕ} (hw : 0 < w) {s : List ℕ} {st : VerDictState c w}
    (hrep : VerDictRep c w s st) {ver : ℕ} (hver : ver < s.length) :
    st.minbound ver = s.getD ver 0 := by
  obtain ⟨_, hlen, _, hRlt, hzero, hlast, hT, hstep⟩ := hrep
  have hlast_t : bitTest st.R w (s.length - 1) = true := hlast (by omega)
  have ⟨hs_some, hs_none⟩ := succR_spec (ver := ver) hw hRlt
  unfold VerDictState.minbound
  cases hsu : succR st.R w ver with
  | none =>
    have hfl := hs_none hsu (s.length - 1) (by omega) (by omega)
    rw [hlast_t] at hfl; simp at hfl
  | some u =>
    obtain ⟨hvu, hucw, hut, hfalse⟩ := hs_some u hsu
    have hu_lt : u < s.length := by
      by_contra hge
      have hfl := hzero u (by omega)
      rw [hut] at hfl; simp at hfl
    simp only [hucw, ↓reduceDIte]
    have hTu : st.T ⟨u, hucw⟩ = s[u]'hu_lt := hT u hu_lt hucw hut
    have hrun := run_eq_of_false_between hstep hvu hu_lt hfalse
    rw [hTu, ← hrun]; simp [List.getD, hver]

private theorem addPopLoop_spec {c w : ℕ} (hw : 0 < w) {s : List ℕ}
    (hlen : s.length < c * w)
    (hmono : ∀ i j (hi : i < s.length) (hj : j < s.length), i ≤ j → s[i]'hi ≤ s[j]'hj)
    {T : Fin (c * w) → ℕ} {n : ℕ} :
    ∀ (fuel cursor : ℕ) (R : Fin c → ℕ),
      cursor ≤ fuel → cursor ≤ s.length →
      (cursor = s.length → 0 < s.length → bitTest R w (s.length - 1) = true) →
      (∀ q : Fin c, R q < 2 ^ w) →
      (∀ u, cursor ≤ u → bitTest R w u = false) →
      (∀ u (hu : u < s.length) (hucw : u < c * w), bitTest R w u = true → T ⟨u, hucw⟩ = s[u]'hu) →
      (∀ u, cursor ≤ u → (hu : u < s.length) → n ≤ s[u]'hu) →
      (∀ u (hu : u + 1 < s.length), bitTest R w u = false →
        s[u]'(by omega) = s[u + 1]'hu ∨ n ≤ s[u]'(by omega)) →
      let r := addPopLoop w T n fuel R cursor
      (∀ q : Fin c, r.1 q < 2 ^ w) ∧
      (∀ u, cursor ≤ u → bitTest r.1 w u = false) ∧
      (∀ u, bitTest r.1 w u = true → bitTest R w u = true) ∧
      (∀ u (hu : u < s.length), bitTest r.1 w u = true → s[u]'hu < n) ∧
      (∀ u (hu : u + 1 < s.length), bitTest r.1 w u = false →
        s[u]'(by omega) = s[u + 1]'hu ∨ n ≤ s[u]'(by omega)) ∧
      (∀ u (hu : u < s.length), (∀ j, u ≤ j → j < s.length → bitTest r.1 w j = false) →
        n ≤ s[u]'hu) ∧
      bitsetPopcount r.1 w + r.2 = bitsetPopcount R w := by
  intro fuel
  induction fuel with
  | zero =>
    intro cursor R hcf hcs _ hRlt hzero _ hge_n hstep
    have hc0 : cursor = 0 := by omega
    subst hc0
    dsimp only [addPopLoop]
    refine ⟨hRlt, hzero, fun _ h => h,
      fun u hu ht => absurd (hzero u (Nat.zero_le u)) (by rw [ht]; simp),
      hstep, fun u hu _ => hge_n u (Nat.zero_le u) hu, add_zero _⟩
  | succ fuel ih =>
    intro cursor R hcf hcs hnonempty hRlt hzero hT hge_n hstep
    unfold addPopLoop
    have ⟨hp_some, hp_none⟩ := prevR_spec (ver := cursor) hw hRlt (by omega)
    cases hpr : prevR R w cursor with
    | none =>
      dsimp only
      have hall_f : ∀ j, bitTest R w j = false := fun j => by
        by_cases hj : j < cursor
        · exact hp_none hpr j hj
        · exact hzero j (by omega)
      have hall_ge : ∀ u (hu : u < s.length), n ≤ s[u]'hu := fun u hu => by
        have hcur_lt : cursor < s.length := by
          by_contra hge
          have heq : cursor = s.length := by omega
          have ht := hnonempty heq (by omega)
          rw [hall_f (s.length - 1)] at ht; simp at ht
        by_cases hcu : cursor ≤ u
        · exact hge_n u hcu hu
        · have hwalk : ∀ d (hd : u + d ≤ cursor),
              s[u]'hu = s[u + d]'(by omega) ∨ n ≤ s[u]'hu := by
            intro d
            induction d with
            | zero => intro _; left; rfl
            | succ d ihd =>
              intro hd
              rcases ihd (by omega) with heq | hge
              · rcases hstep (u + d) (by omega) (hall_f (u + d)) with hnext | hgen
                · left; exact heq.trans hnext
                · right; rw [heq]; exact hgen
              · right; exact hge
          rcases hwalk (cursor - u) (by omega) with heq | hge
          · have hcur_eq : u + (cursor - u) = cursor := by omega
            have hle := hge_n cursor le_rfl hcur_lt
            have : s[u]'hu = s[cursor]'hcur_lt := by simpa [hcur_eq] using heq
            omega
          · exact hge
      refine ⟨hRlt, hzero, fun _ h => h,
        fun u hu ht => absurd (hall_f u) (by rw [ht]; simp), hstep,
        fun u hu _ => hall_ge u hu, add_zero _⟩
    | some u =>
      obtain ⟨huc, hut, hbetween⟩ := hp_some u hpr
      have hu_lt : u < s.length := lt_of_lt_of_le huc hcs
      have hucw : u < c * w := lt_trans hu_lt hlen
      dsimp only
      simp only [hucw, ↓reduceDIte]
      have hTu : T ⟨u, hucw⟩ = s[u]'hu_lt := hT u hu_lt hucw hut
      by_cases hnu : n ≤ T ⟨u, hucw⟩
      · simp only [hnu, ↓reduceIte]
        set R1 := bitClear R w u
        have hR1_lt : ∀ q, R1 q < 2 ^ w := bitClear_lt hRlt
        have hR1_zero : ∀ j, u ≤ j → bitTest R1 w j = false := fun j hj => by
          rw [bitTest_bitClear hw hucw]
          by_cases hju : j = u
          · simp [hju]
          · simp only [hju, ↓reduceIte]
            by_cases hjc : j < cursor
            · exact hbetween j (by omega) hjc
            · exact hzero j (by omega)
        have hR1_T : ∀ j (hj : j < s.length) (hjcw : j < c * w),
            bitTest R1 w j = true → T ⟨j, hjcw⟩ = s[j]'hj := by
          intro j hj hjcw hjt
          rw [bitTest_bitClear hw hucw] at hjt
          by_cases hju : j = u
          · simp [hju] at hjt
          · simp only [hju, ↓reduceIte] at hjt; exact hT j hj hjcw hjt
        have hR1_ge : ∀ j, u ≤ j → (hj : j < s.length) → n ≤ s[j]'hj := fun j hj1 hj2 =>
          le_trans (hTu ▸ hnu) (hmono u j hu_lt hj2 hj1)
        have hR1_step : ∀ j (hj : j + 1 < s.length), bitTest R1 w j = false →
            s[j]'(by omega) = s[j + 1]'hj ∨ n ≤ s[j]'(by omega) := fun j hj hjf => by
          rw [bitTest_bitClear hw hucw] at hjf
          by_cases hju : j = u
          · subst hju; right; rw [← hTu]; exact hnu
          · simp only [hju, ↓reduceIte] at hjf; exact hstep j hj hjf
        obtain ⟨h1, h2, h3, h4, h5, h6, hpop⟩ :=
          ih u R1 (by omega) (le_of_lt hu_lt) (fun heq => by omega)
            hR1_lt hR1_zero hR1_T hR1_ge hR1_step
        have hpop1 := bitsetPopcount_bitClear hw hucw hut
        refine ⟨h1, fun j hj => h2 j (by omega), fun j hj => ?_, h4, h5, h6,
          by rw [← hpop1, ← hpop]; omega⟩
        have h1' := h3 j hj
        rw [bitTest_bitClear hw hucw] at h1'
        by_cases hju : j = u
        · simp [hju] at h1'
        · simp only [hju, ↓reduceIte] at h1'; exact h1'
      · simp only [hnu, ↓reduceIte]
        have hsu_lt : s[u]'hu_lt < n := by omega
        refine ⟨hRlt, hzero, fun _ h => h, fun j hj hjt => ?_, hstep,
          fun j hj hall => ?_, add_zero _⟩
        · have hju : j ≤ u := by
            by_contra hgt
            by_cases hjc : j < cursor
            · exact absurd (hbetween j (by omega) hjc) (by rw [hjt]; simp)
            · exact absurd (hzero j (by omega)) (by rw [hjt]; simp)
          exact lt_of_le_of_lt (hmono j u hj hu_lt hju) hsu_lt
        · have hcur_lt : cursor < s.length := by
            by_contra hge
            have heq : cursor = s.length := by omega
            have ht := hnonempty heq (by omega)
            have hfl := hall (s.length - 1) (by omega) (by omega)
            rw [ht] at hfl; simp at hfl
          have hju : u < j := by
            by_contra hle
            have hfl := hall u (by omega) hu_lt
            rw [hut] at hfl; simp at hfl
          by_cases hjc : cursor ≤ j
          · exact hge_n j hjc hj
          · have hwalk : ∀ d (hd : j + d ≤ cursor),
                s[j]'hj = s[j + d]'(by omega) ∨ n ≤ s[j]'hj := by
              intro d
              induction d with
              | zero => intro _; left; rfl
              | succ d ihd =>
                intro hd
                rcases ihd (by omega) with heq | hge
                · rcases hstep (j + d) (by omega) (hbetween (j + d) (by omega) (by omega)) with
                      hnext | hgen
                  · left; exact heq.trans hnext
                  · right; rw [heq]; exact hgen
                · right; exact hge
            rcases hwalk (cursor - j) (by omega) with heq | hge
            · have hcur_eq : j + (cursor - j) = cursor := by omega
              have hle := hge_n cursor le_rfl hcur_lt
              have : s[j]'hj = s[cursor]'hcur_lt := by simpa [hcur_eq] using heq
              omega
            · exact hge

/-- **Lemma 9 (`StateTransitionImpl`)**: `verDictStep` faithfully implements `verDictSpec (c * w)`
for every `c ≥ 1, w ≥ 1`. -/
def lemma9_version_dict_impl (c w : ℕ) (hw : 0 < w) :
    StateTransitionImpl (verDictSpec (c * w)) (VerDictExec c w) where
  rep := VerDictRep c w
  total o _ _ :=
    ⟨(verDictStep c w _ o).2.1, (verDictStep c w _ o).1, (verDictStep c w _ o).2.2, rfl⟩
  correct {s st o res st' cost} hr hv he := by
    obtain ⟨hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩ := hr
    cases o with
    | minbound ver =>
      simp only [VerDictExec, verDictStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hmb := minbound_eq_getD hw ⟨hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩ hv
      exact ⟨s, Prod.ext rfl hmb, hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩
    | isValidChain ver blk =>
      simp only [VerDictExec, verDictStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hmb := minbound_eq_getD hw ⟨hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩ hv
      exact ⟨s, Prod.ext rfl (by simp only [verDictStepFn, VerDictState.isValidChain, hmb]),
        hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩
    | remove j =>
      cases res
      simp only [VerDictExec, verDictStep] at he
      set v' := st.verCount - j
      have hv'_eq : v' = s.length - j := by omega
      by_cases hv0 : v' = 0
      · simp only [hv0, ↓reduceIte] at he
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        have htake : s.take (s.length - j) = [] := by rw [← hv'_eq, hv0]; rfl
        refine ⟨[], Prod.ext htake.symm rfl, verDictRep_empty c w⟩
      · simp only [hv0, ↓reduceIte] at he
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        set s' := s.take (s.length - j)
        have hs'_len : s'.length = v' := by simp only [s', List.length_take]; omega
        have hv'1_lt_s : v' - 1 < s.length := by omega
        have hv'1_cw : v' - 1 < c * w := by omega
        have hmb := minbound_eq_getD hw ⟨hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩ hv'1_lt_s
        refine ⟨s', rfl, hs'_len.symm, by omega, ?_, bitTruncateAndSet_lt hw hRlt, ?_, ?_, ?_, ?_⟩
        · intro i₁ i₂ hi₁ hi₂ hle
          dsimp only [s']; rw [List.getElem_take, List.getElem_take]
          exact hmono i₁ i₂ (by omega) (by omega) hle
        · intro u hu
          rw [bitTest_bitTruncateAndSet hw hv'1_cw]
          have h1 : ¬ u < v' - 1 := by omega
          have h2 : u ≠ v' - 1 := by omega
          simp [h1, h2]
        · intro _
          rw [hs'_len, bitTest_bitTruncateAndSet hw hv'1_cw]; simp
        · intro u hu hucw hut
          simp only [hv'1_cw, ↓reduceDIte]
          rw [bitTest_bitTruncateAndSet hw hv'1_cw] at hut
          by_cases hlt : u < v' - 1
          · have hne : (⟨u, hucw⟩ : Fin (c * w)) ≠ ⟨v' - 1, hv'1_cw⟩ :=
              fun e => by
                have hv_eq : u = v' - 1 := congrArg Fin.val e
                omega
            rw [Function.update_of_ne hne]
            simp only [hlt, ↓reduceIte] at hut
            dsimp only [s']; rw [List.getElem_take]
            exact hT u (by omega) hucw hut
          · by_cases heq : u = v' - 1
            · subst heq; rw [Function.update_self, hmb]
              dsimp only [s']; rw [List.getElem_take]; simp [List.getD, hv'1_lt_s]
            · simp [hlt, heq] at hut
        · intro u hu huf
          rw [bitTest_bitTruncateAndSet hw hv'1_cw] at huf
          have hlt : u < v' - 1 := by omega
          simp only [hlt, ↓reduceIte] at huf
          dsimp only [s']; rw [List.getElem_take, List.getElem_take]
          exact hstep u (by omega) huf
    | add n =>
      cases res
      simp only [VerDictExec, verDictStep] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hv_lt : s.length < c * w := hv
      set R1 := (addPopLoop w st.T n st.verCount st.R st.verCount).1
      have hst_len : st.verCount = s.length := hvc
      have ⟨hR1_lt, hR1_zero, hR1_sub, hR1_ltn, hR1_step, hR1_ge, _⟩ :=
        addPopLoop_spec (n := n) hw hv_lt hmono st.verCount st.verCount st.R le_rfl
          (le_of_eq hst_len) (fun _ hpos => hlast hpos) hRlt (fun u hu => hzero u (by omega))
          (fun u hu hucw ht => hT u hu hucw ht)
          (fun u hu1 hu2 => by omega)
          (fun u hu hf => Or.inl (hstep u hu hf))
      set s' := s.map (min · n) ++ [n]
      have hs'_len : s'.length = s.length + 1 := by simp [s']
      have hs'_get : ∀ i (hi : i < s'.length),
          s'[i]'hi = if h : i < s.length then min (s[i]'h) n else n := fun i hi => by
        by_cases h : i < s.length
        · simp only [h, ↓reduceDIte, s']
          rw [List.getElem_append_left (by simp [h]), List.getElem_map]
        · have hi_eq : i = s.length := by omega
          subst hi_eq; simp [s']
      have hv_cw : st.verCount < c * w := by omega
      refine ⟨s', rfl, by rw [hs'_len, hvc], by rw [hs'_len]; omega,
        ?_, bitSet_lt hw hR1_lt, ?_, ?_, ?_, ?_⟩
      · intro i j hi hj hle
        rw [hs'_get i hi, hs'_get j hj]
        by_cases hi' : i < s.length <;> by_cases hj' : j < s.length
        · simp only [hi', hj', ↓reduceDIte]
          exact min_le_min_right n (hmono i j hi' hj' hle)
        · simp only [hi', hj', ↓reduceDIte]; exact min_le_right _ _
        · omega
        · simp [hi', hj']
      · intro u hu
        rw [bitTest_bitSet hw hv_cw]
        have hne : u ≠ st.verCount := by omega
        simp only [hne, ↓reduceIte]
        exact hR1_zero u (by omega)
      · intro _
        rw [hs'_len, Nat.add_sub_cancel, ← hvc, bitTest_bitSet hw hv_cw]; simp
      · intro u hu hucw hut
        simp only [hv_cw, ↓reduceDIte]
        rw [bitTest_bitSet hw hv_cw] at hut
        by_cases hvu : u = st.verCount
        · subst hvu; rw [Function.update_self, hs'_get st.verCount hu]
          have hnot : ¬ st.verCount < s.length := by omega
          simp [hnot]
        · have hne : (⟨u, hucw⟩ : Fin (c * w)) ≠ ⟨st.verCount, hv_cw⟩ :=
            fun e => hvu (congrArg Fin.val e)
          rw [Function.update_of_ne hne]
          simp only [hvu, ↓reduceIte] at hut
          have hu_s : u < s.length := by omega
          rw [hs'_get u hu]; simp only [hu_s, ↓reduceDIte]
          have hlt_n := hR1_ltn u hu_s hut
          rw [min_eq_left (le_of_lt hlt_n)]
          exact hT u hu_s hucw (hR1_sub u hut)
      · intro u hu huf
        rw [bitTest_bitSet hw hv_cw] at huf
        have hu_s : u < s.length := by omega
        have hne : u ≠ st.verCount := by omega
        simp only [hne, ↓reduceIte] at huf
        by_cases hu1 : u + 1 < s.length
        · rw [hs'_get u (by omega), hs'_get (u + 1) hu]
          simp only [hu_s, hu1, ↓reduceDIte]
          rcases hR1_step u hu1 huf with heq | hge
          · rw [heq]
          · have hge1 : n ≤ s[u + 1]'hu1 := le_trans hge (hmono u (u + 1) hu_s hu1 (Nat.le_succ u))
            rw [min_eq_right hge, min_eq_right hge1]
        · rw [hs'_get u (by omega), hs'_get (u + 1) hu]
          simp only [hu_s, hu1, ↓reduceDIte]
          have hge_u : n ≤ s[u]'hu_s := hR1_ge u hu_s fun j hj1 hj2 => by
            have hju : j = u := by omega
            subst hju; exact huf
          exact min_eq_right hge_u

/-- **Lemma 9 (`Amortized`)**: `verDictStep` achieves `O(1)` amortized cost (`≤ 2 * c + 6`) for
ALL operations (`add`, `minbound`, `remove`, `isValidChain`) with potential
`φ(st) = (c + 3) * bitsetPopcount st.R w ≤ (c + 3) * c * w`. -/
theorem lemma9_version_dict_amortized (c w : ℕ) (hw : 0 < w) :
    Amortized (lemma9_version_dict_impl c w hw) id
      (fun _ st => (c + 3) * bitsetPopcount st.R w)
      (fun _ _ => 2 * c + 6) := by
  refine Amortized.ofFn fun {s st o res st' cost} hr hv he => ?_
  obtain ⟨hvc, hlen, hmono, hRlt, hzero, hlast, hT, hstep⟩ := hr
  cases o with
  | minbound ver =>
    simp only [VerDictExec, verDictStep] at he
    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    dsimp only [id]; omega
  | isValidChain ver blk =>
    simp only [VerDictExec, verDictStep] at he
    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    dsimp only [id]; omega
  | remove j =>
    cases res
    simp only [VerDictExec, verDictStep] at he
    dsimp only [id]
    by_cases hv0 : st.verCount - j = 0
    · simp only [hv0, ↓reduceIte] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have h0 : bitsetPopcount (VerDictState.empty c w).R w = 0 := by
        unfold bitsetPopcount VerDictState.empty; simp
      rw [h0]; omega
    · simp only [hv0, ↓reduceIte] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hv'1_cw : st.verCount - j - 1 < c * w := by omega
      have hlast_t : bitTest st.R w (s.length - 1) = true := hlast (by omega)
      have hpop_le : bitsetPopcount (bitTruncateAndSet st.R w (st.verCount - j - 1)) w ≤
          bitsetPopcount st.R w :=
        bitsetPopcount_bitTruncateAndSet_le hw hv'1_cw
          ⟨s.length - 1, by omega, by omega, hlast_t⟩
      have hmul : (c + 3) * bitsetPopcount (bitTruncateAndSet st.R w (st.verCount - j - 1)) w ≤
          (c + 3) * bitsetPopcount st.R w := Nat.mul_le_mul_left (c + 3) hpop_le
      dsimp only; omega
  | add n =>
    cases res
    simp only [VerDictExec, verDictStep] at he
    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    dsimp only [id]
    have hv_lt : s.length < c * w := hv
    have hv_cw : st.verCount < c * w := by omega
    have ⟨_, hR1_zero, _, _, _, _, hpop⟩ :=
      addPopLoop_spec (n := n) hw hv_lt hmono st.verCount st.verCount st.R le_rfl (le_of_eq hvc)
        (fun _ hpos => hlast hpos) hRlt (fun u hu => hzero u (by omega))
        (fun u hu hucw ht => hT u hu hucw ht)
        (fun u hu1 hu2 => by omega) (fun u hu hf => Or.inl (hstep u hu hf))
    set r := addPopLoop w st.T n st.verCount st.R st.verCount
    have hpop_set := bitsetPopcount_bitSet hw hv_cw (hR1_zero st.verCount le_rfl)
    rw [hpop_set]
    have hmul : (r.2 + 1) * (c + 3) + (c + 3) * (bitsetPopcount r.1 w + 1) =
        2 * c + 6 + (c + 3) * (bitsetPopcount r.1 w + r.2) := by ring
    rw [hmul, hpop]

/-- **Lemma 9 & Corollary 10 (Strict Worst-Case Bounds)**: `minbound`, `remove`, and
`isValidChain` run in strict `O(c)` (`O(1)` for constant `c`) worst-case Word-RAM time, and
`isValidChain ver blk` decides `blk ≤ s[ver]` in `c + 3` steps. -/
theorem corollary10_valid_chain (c w : ℕ) (hw : 0 < w) {s : List ℕ} {st : VerDictState c w}
    (hrep : VerDictRep c w s st) :
    (∀ ver (hver : ver < s.length),
      (verDictStep c w st (.minbound ver)).2.1 = s[ver]'hver ∧
      (verDictStep c w st (.minbound ver)).2.2 = c + 2) ∧
    (∀ ver (hver : ver < s.length) (blk : ℕ),
      (verDictStep c w st (.isValidChain ver blk)).2.1 = decide (blk ≤ s[ver]'hver) ∧
      (verDictStep c w st (.isValidChain ver blk)).2.2 = c + 3) ∧
    (∀ j ≤ s.length, (verDictStep c w st (.remove j)).2.2 ≤ 2 * c + 3) := by
  refine ⟨fun ver hver => ?_, fun ver hver blk => ?_, fun j _ => ?_⟩
  · simp only [verDictStep, minbound_eq_getD hw hrep hver, List.getD, List.getElem?_eq_getElem hver,
      Option.getD_some, and_self]
  · simp only [verDictStep, VerDictState.isValidChain, minbound_eq_getD hw hrep hver,
      List.getD, List.getElem?_eq_getElem hver, Option.getD_some, and_self]
  · unfold verDictStep; dsimp only; split_ifs <;> dsimp only <;> omega

/-! ## Section 4: Concrete Non-Vacuity Witness -/

/-- The empty version dictionary has zero set bits in `R`. -/
theorem bitsetPopcount_empty (c w : ℕ) :
    bitsetPopcount (VerDictState.empty c w).R w = 0 := by
  unfold bitsetPopcount VerDictState.empty; simp

/-- Representation preservation for a single concrete step of `verDictStep`. -/
theorem verDictStep_rep (c w : ℕ) (hw : 0 < w) {s : List ℕ} {st : VerDictState c w}
    (hrep : VerDictRep c w s st) (o : VerDictOp) (hv : verDictValid (c * w) s o) :
    VerDictRep c w (verDictStepFn s o).1 (verDictStep c w st o).1 ∧
    (verDictStep c w st o).2.1 = (verDictStepFn s o).2 := by
  have h := (lemma9_version_dict_impl c w hw).correct hrep hv
    (rfl : VerDictExec c w st o (verDictStep c w st o).2.1 (verDictStep c w st o).1
      (verDictStep c w st o).2.2)
  obtain ⟨s', hs', hrep'⟩ := h
  have hs1 : s' = (verDictStepFn s o).1 := (Prod.mk.inj hs').1
  have hs2 : (verDictStep c w st o).2.1 = (verDictStepFn s o).2 := (Prod.mk.inj hs').2
  exact ⟨hs1 ▸ hrep', hs2⟩

/-- Single-step amortized cost inequality extracted from `lemma9_version_dict_amortized`. -/
theorem verDictStep_amortized (c w : ℕ) (hw : 0 < w) {s : List ℕ} {st : VerDictState c w}
    (hrep : VerDictRep c w s st) (o : VerDictOp) (hv : verDictValid (c * w) s o) :
    (verDictStep c w st o).2.2 + (c + 3) * bitsetPopcount (verDictStep c w st o).1.R w ≤
      2 * c + 6 + (c + 3) * bitsetPopcount st.R w := by
  obtain ⟨_, _, _, hle⟩ := (lemma9_version_dict_amortized c w hw).step hrep hv
    (rfl : VerDictExec c w st o (verDictStep c w st o).2.1 (verDictStep c w st o).1
      (verDictStep c w st o).2.2)
  exact hle

/-- Direct `minbound` lookup theorem for `VerDictState.minbound` under `VerDictRep`. -/
theorem verDictRep_minbound_eq {c w : ℕ} (hw : 0 < w) {s : List ℕ} {st : VerDictState c w}
    (hrep : VerDictRep c w s st) {ver : ℕ} (hver : ver < s.length) :
    st.minbound ver = s[ver]'hver := by
  simp only [minbound_eq_getD hw hrep hver, List.getD, List.getElem?_eq_getElem hver,
    Option.getD_some]

/-- Concrete non-vacuity witness for Lemma 9 & Corollary 10 on `c = 2, w = 8` (`16` versions),
exercising `add` (with boundary clamping), `minbound`, `remove`, and `isValidChain`. -/
theorem versionDict_nonvacuity_witness :
    let st0 := VerDictState.empty 2 8
    let st1 := (verDictStep 2 8 st0 (.add 10)).1
    let st2 := (verDictStep 2 8 st1 (.add 20)).1
    let st3 := (verDictStep 2 8 st2 (.add 15)).1
    let st4 := (verDictStep 2 8 st3 (.remove 1)).1
    st3.minbound 0 = 10 ∧
    st3.minbound 1 = 15 ∧
    st3.minbound 2 = 15 ∧
    st3.isValidChain 1 15 = true ∧
    st3.isValidChain 1 16 = false ∧
    st4.minbound 1 = 15 := by
  intro st0 st1 st2 st3 st4
  have hw : 0 < 8 := by decide
  have hrep0 : VerDictRep 2 8 [] st0 := verDictRep_empty 2 8
  have hrep1 : VerDictRep 2 8 [10] st1 :=
    (verDictStep_rep 2 8 hw hrep0 (.add 10) (by simp [verDictValid])).1
  have hrep2 : VerDictRep 2 8 [10, 20] st2 :=
    (verDictStep_rep 2 8 hw hrep1 (.add 20) (by simp [verDictValid])).1
  have hrep3 : VerDictRep 2 8 [10, 15, 15] st3 :=
    (verDictStep_rep 2 8 hw hrep2 (.add 15) (by simp [verDictValid])).1
  have hrep4 : VerDictRep 2 8 [10, 15] st4 :=
    (verDictStep_rep 2 8 hw hrep3 (.remove 1) (by simp [verDictValid])).1
  have hc3 := corollary10_valid_chain 2 8 hw hrep3
  have hc4 := corollary10_valid_chain 2 8 hw hrep4
  exact ⟨(hc3.1 0 (by decide)).1, (hc3.1 1 (by decide)).1, (hc3.1 2 (by decide)).1,
    (hc3.2.1 1 (by decide) 15).1, (hc3.2.1 1 (by decide) 16).1, (hc4.1 1 (by decide)).1⟩

end Papers.arxiv_1803_09675
