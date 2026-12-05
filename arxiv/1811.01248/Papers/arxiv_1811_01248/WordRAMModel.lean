module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Basis
public import Cslib.Foundations.Data.BitString
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Encoded Word-RAM Data Structure Model

This module defines a first-order, step-counted `w`-bit Word-RAM model over
bit-addressed read-only encodings (`List Bool`, equivalent to `Cslib.BitString B`)
and bounded word-addressed scratch memory, using the standard Word-RAM ALU basis
`Cslib.WordRAM.BinOp`.

Every elementary operation (constant load, variable read, `Cslib.WordRAM.BinOp`
arithmetic/bitwise operation, comparison, conditional, `let`-binding, bit-slice read
of width `≤ w`, scratch read/write, text read, output emission, and loop iteration)
checks `w`-bit word bounds (`< 2 ^ w`) and charges at least `1` unit of time.
Every bit of an encoded data structure—including headers, pointers, hash seeds, and
Four-Russians lookup tables—lives explicitly inside `enc : List Bool` and is charged
against the bit-space bound `enc.length`.

## Main definitions

* `Papers.arxiv_1811_01248.readBits`, `encodeNat`, `encodeArray`: little-endian
  bit-slice reading and fixed-width bit-packed serialization into `List Bool`.
* `Papers.arxiv_1811_01248.RamExpr`, `evalExpr`: first-order read-only `w`-bit
  Word-RAM query expressions with explicit step counts.
* `Papers.arxiv_1811_01248.RamStmt`, `RamState`, `ExecStmt`: first-order stateful
  `w`-bit Word-RAM programs with bounded scratch memory `S_work` and output stream.

## Main results

* `Papers.arxiv_1811_01248.readBits_encodeNat`, `readBits_encodeArray`:
  exact round-trip laws for bit-packed numbers and arrays.
* `Papers.arxiv_1811_01248.readBits_append_left`, `readBits_append_right`,
  `readBits_mid`: bit-arena framing lemmas for composing encodings.
* `Papers.arxiv_1811_01248.ExecStmt.while_of_invariant`: invariant and potential-based
  termination and step-count rule for `whileLoop`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Bitstring equivalence and little-endian bit-slice serialization -/

/-- Convert a bit-encoded `List Bool` of length `B` to `Cslib.BitString B`. -/
def listBoolToBitString (enc : List Bool) : Cslib.BitString enc.length :=
  fun i => enc[i.val]

/-- Convert `Cslib.BitString B` to a `List Bool` of length `B`. -/
def bitStringToListBool {B : ℕ} (bs : Cslib.BitString B) : List Bool :=
  List.ofFn bs

theorem length_bitStringToListBool {B : ℕ} (bs : Cslib.BitString B) :
    (bitStringToListBool bs).length = B :=
  List.length_ofFn

/-- Read `len` consecutive bits from `enc` starting at bit offset `pos` as a
little-endian natural number. -/
def readBits (enc : List Bool) (pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (if enc[pos]?.getD false then 1 else 0) + 2 * readBits enc (pos + 1) len

theorem readBits_zero (enc : List Bool) (pos : ℕ) : readBits enc pos 0 = 0 := by
  rw [readBits]

theorem readBits_succ (enc : List Bool) (pos len : ℕ) :
    readBits enc pos (len + 1) =
      (if enc[pos]?.getD false then 1 else 0) + 2 * readBits enc (pos + 1) len := by
  rw [readBits]

theorem readBits_one (enc : List Bool) (pos : ℕ) :
    readBits enc pos 1 = if enc[pos]?.getD false then 1 else 0 := by
  simp [readBits]

theorem readBits_lt_two_pow (enc : List Bool) (pos len : ℕ) :
    readBits enc pos len < 2 ^ len := by
  induction len generalizing pos with
  | zero => simp [readBits]
  | succ len ih =>
    rw [readBits_succ, Nat.pow_succ]
    have := ih (pos + 1)
    split_ifs <;> omega

theorem readBits_congr {enc₁ enc₂ : List Bool} {pos₁ pos₂ len : ℕ}
    (h : ∀ j < len, enc₁[pos₁ + j]? = enc₂[pos₂ + j]?) :
    readBits enc₁ pos₁ len = readBits enc₂ pos₂ len := by
  induction len generalizing pos₁ pos₂ with
  | zero => rfl
  | succ len ih =>
    rw [readBits_succ, readBits_succ]
    have h0 := h 0 (Nat.zero_lt_succ len)
    simp only [Nat.add_zero] at h0
    rw [h0]
    have hrest := ih (pos₁ := pos₁ + 1) (pos₂ := pos₂ + 1) fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [hrest]

theorem readBits_append_left {xs ys : List Bool} {pos len : ℕ} (h : pos + len ≤ xs.length) :
    readBits (xs ++ ys) pos len = readBits xs pos len := by
  refine readBits_congr fun j hj => ?_
  rw [List.getElem?_append_left (by omega)]

theorem readBits_append_right {xs ys : List Bool} {pos len : ℕ} (h : xs.length ≤ pos) :
    readBits (xs ++ ys) pos len = readBits ys (pos - xs.length) len := by
  refine readBits_congr fun j _ => ?_
  rw [List.getElem?_append_right (by omega)]
  congr 1; omega

theorem readBits_mid {xs ys zs : List Bool} {pos len : ℕ} (h : pos + len ≤ ys.length) :
    readBits (xs ++ ys ++ zs) (xs.length + pos) len = readBits ys pos len := by
  rw [List.append_assoc, readBits_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, readBits_append_left h]

/-- Little-endian `k`-bit encoding of a natural number `v`. -/
def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, v => (v % 2 == 1) :: encodeNat k (v / 2)

theorem length_encodeNat (k v : ℕ) : (encodeNat k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [encodeNat, ih]

theorem readBits_encodeNat {k v : ℕ} (hv : v < 2 ^ k) :
    readBits (encodeNat k v) 0 k = v := by
  induction k generalizing v with
  | zero =>
    simp only [Nat.pow_zero] at hv
    simp [readBits]; omega
  | succ k ih =>
    rw [encodeNat, readBits_succ]
    have hdiv : v / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hv; omega
    have htail : readBits ((v % 2 == 1) :: encodeNat k (v / 2)) 1 k =
        readBits (encodeNat k (v / 2)) 0 k := by
      refine readBits_congr fun j _ => ?_
      have : 1 + j = j + 1 := by omega
      rw [this, List.getElem?_cons_succ, Nat.zero_add]
    rw [htail, ih hdiv]
    simp only [List.getElem?_cons_zero, Option.getD_some, beq_iff_eq]
    split_ifs <;> omega

/-- Fixed-width bit-packed serialization of a list of natural numbers (`k` bits each). -/
def encodeArray (k : ℕ) (vals : List ℕ) : List Bool :=
  (vals.map (encodeNat k)).flatten

theorem encodeArray_nil (k : ℕ) : encodeArray k [] = [] := by
  simp [encodeArray]

theorem encodeArray_cons (k v : ℕ) (vs : List ℕ) :
    encodeArray k (v :: vs) = encodeNat k v ++ encodeArray k vs := by
  simp [encodeArray]

theorem length_encodeArray (k : ℕ) (vals : List ℕ) :
    (encodeArray k vals).length = vals.length * k := by
  induction vals with
  | nil => simp [encodeArray]
  | cons v vs ih =>
    simp only [encodeArray, List.map_cons, List.flatten_cons, List.length_append,
      length_encodeNat, List.length_cons] at ih ⊢
    rw [ih]; ring

theorem readBits_encodeArray {k : ℕ} {vals : List ℕ} {i : ℕ} (hi : i < vals.length)
    (hv : vals[i] < 2 ^ k) :
    readBits (encodeArray k vals) (i * k) k = vals[i] := by
  induction vals generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, encodeArray, List.map_cons, List.flatten_cons,
        List.getElem_cons_zero] at hv ⊢
      rw [readBits_append_left (by simp [length_encodeNat]), readBits_encodeNat hv]
    | succ j =>
      simp only [encodeArray, List.map_cons, List.flatten_cons, List.getElem_cons_succ,
        List.length_cons] at hi hv ⊢
      have hpos : (j + 1) * k = (encodeNat k v).length + j * k := by
        rw [length_encodeNat]; ring
      rw [hpos, readBits_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (by omega) hv

/-- Encode a single bit array `f : Fin n → Bool` as a `List Bool` of length `n`. -/
def encodeBoolFn {n : ℕ} (f : Fin n → Bool) : List Bool :=
  List.ofFn f

theorem length_encodeBoolFn {n : ℕ} (f : Fin n → Bool) :
    (encodeBoolFn f).length = n :=
  List.length_ofFn

theorem readBits_encodeBoolFn_one {n : ℕ} (f : Fin n → Bool) {i : ℕ} (hi : i < n) :
    readBits (encodeBoolFn f) i 1 = if f ⟨i, hi⟩ then 1 else 0 := by
  simp [readBits_one, encodeBoolFn, hi]

/-! ## First-order `w`-bit Word-RAM expressions and statements -/

/-- First-order `w`-bit Word-RAM expressions with `ℕ`-indexed local variables,
standard `Cslib.WordRAM.BinOp` operations, comparisons, conditionals, lexical `let`,
bit-slice reads from `enc`, bounded scratch reads, and read-only text reads. -/
inductive RamExpr where
  /-- Load a natural number constant. -/
  | const (c : ℕ)
  /-- Read local variable `v`. -/
  | var (v : ℕ)
  /-- Apply a `Cslib.WordRAM.BinOp` ALU operation. -/
  | bin (op : BinOp) (e₁ e₂ : RamExpr)
  /-- Strict less-than comparison (`1` if `<`, `0` otherwise). -/
  | lt (e₁ e₂ : RamExpr)
  /-- Equality comparison (`1` if `=`, `0` otherwise). -/
  | eq (e₁ e₂ : RamExpr)
  /-- Conditional expression (`t` if `c ≠ 0`, else `f`). -/
  | ite (c t f : RamExpr)
  /-- Lexical `let`-binding `let v := rhs; body`. -/
  | letIn (v : ℕ) (rhs body : RamExpr)
  /-- Read `len` bits (`len ≤ w`) from `enc` starting at bit offset `pos`. -/
  | readBits (pos len : RamExpr)
  /-- Read a `w`-bit word from scratch memory at `addr < S_work`. -/
  | readScratch (addr : RamExpr)
  /-- Read a character from the input text at `idx < text.length`. -/
  | readText (idx : RamExpr)
  deriving Repr

/-- Evaluate a `RamExpr` on a `w`-bit Word-RAM with read-only bitstring `enc`,
scratch space `S_work` words, scratch state `scratch`, read-only input `text`,
and local variable environment `env`. Returns `some (value, steps)` if every
intermediate value fits in `w` bits and every memory/bit/text access is in bounds,
or `none` otherwise. -/
def evalExpr (w : ℕ) (enc : List Bool) (S_work : ℕ) (scratch : ℕ → ℕ) (text : List ℕ)
    (env : ℕ → ℕ) : RamExpr → Option (ℕ × ℕ)
  | .const c =>
    if c < 2 ^ w then some (c, 1) else none
  | .var v =>
    let val := env v
    if val < 2 ^ w then some (val, 1) else none
  | .bin op e₁ e₂ => do
    let (v₁, t₁) ← evalExpr w enc S_work scratch text env e₁
    let (v₂, t₂) ← evalExpr w enc S_work scratch text env e₂
    let res := op.eval v₁ v₂
    if res < 2 ^ w then some (res, t₁ + t₂ + 1) else none
  | .lt e₁ e₂ => do
    let (v₁, t₁) ← evalExpr w enc S_work scratch text env e₁
    let (v₂, t₂) ← evalExpr w enc S_work scratch text env e₂
    let res := if v₁ < v₂ then 1 else 0
    if res < 2 ^ w then some (res, t₁ + t₂ + 1) else none
  | .eq e₁ e₂ => do
    let (v₁, t₁) ← evalExpr w enc S_work scratch text env e₁
    let (v₂, t₂) ← evalExpr w enc S_work scratch text env e₂
    let res := if v₁ = v₂ then 1 else 0
    if res < 2 ^ w then some (res, t₁ + t₂ + 1) else none
  | .ite c t f => do
    let (vc, tc) ← evalExpr w enc S_work scratch text env c
    if vc ≠ 0 then
      let (vt, tt) ← evalExpr w enc S_work scratch text env t
      some (vt, tc + tt + 1)
    else
      let (vf, tf) ← evalExpr w enc S_work scratch text env f
      some (vf, tc + tf + 1)
  | .letIn v rhs body => do
    let (vr, tr) ← evalExpr w enc S_work scratch text env rhs
    let (vb, tb) ← evalExpr w enc S_work scratch text (Function.update env v vr) body
    some (vb, tr + tb + 1)
  | .readBits pos len => do
    let (vp, tp) ← evalExpr w enc S_work scratch text env pos
    let (vl, tl) ← evalExpr w enc S_work scratch text env len
    if vl ≤ w ∧ vp + vl ≤ enc.length then
      let res := readBits enc vp vl
      if res < 2 ^ w then some (res, tp + tl + 1) else none
    else none
  | .readScratch addr => do
    let (va, ta) ← evalExpr w enc S_work scratch text env addr
    if va < S_work then
      let res := scratch va
      if res < 2 ^ w then some (res, ta + 1) else none
    else none
  | .readText idx => do
    let (vi, ti) ← evalExpr w enc S_work scratch text env idx
    if h : vi < text.length then
      let res := text[vi]
      if res < 2 ^ w then some (res, ti + 1) else none
    else none

/-- Every successfully evaluated `RamExpr` produces a value strictly below `2 ^ w`. -/
theorem evalExpr_val_lt {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {e : RamExpr} {val steps : ℕ}
    (h : evalExpr w enc S_work scratch text env e = some (val, steps)) :
    val < 2 ^ w := by
  induction e generalizing env val steps with
  | const c =>
    simp only [evalExpr] at h
    split_ifs at h with hc
    · cases h; exact hc
  | var v =>
    simp only [evalExpr] at h
    split_ifs at h with hv
    · cases h; exact hv
  | bin op e₁ e₂ _ _ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v₁, t₁⟩, _, ⟨v₂, t₂⟩, _, hres⟩
    split_ifs at hres with hlt
    · cases hres; exact hlt
  | lt e₁ e₂ _ _ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v₁, t₁⟩, _, ⟨v₂, t₂⟩, _, hres⟩
    by_cases hcmp : v₁ < v₂
    · simp only [hcmp, ↓reduceIte] at hres
      split_ifs at hres with hlt
      · cases hres; exact hlt
    · simp only [hcmp, ↓reduceIte] at hres
      split_ifs at hres with hlt
      · cases hres; exact hlt
  | eq e₁ e₂ _ _ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v₁, t₁⟩, _, ⟨v₂, t₂⟩, _, hres⟩
    by_cases hcmp : v₁ = v₂
    · simp only [hcmp, ↓reduceIte] at hres
      split_ifs at hres with hlt
      · cases hres; exact hlt
    · simp only [hcmp, ↓reduceIte] at hres
      split_ifs at hres with hlt
      · cases hres; exact hlt
  | ite c t f _ iht ihf =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vc, tc⟩, _, hbr⟩
    split_ifs at hbr with hvc
    · rcases Option.bind_eq_some_iff.mp hbr with ⟨⟨vt, tt⟩, ht, hres⟩
      cases hres; exact iht ht
    · rcases Option.bind_eq_some_iff.mp hbr with ⟨⟨vf, tf⟩, hf, hres⟩
      cases hres; exact ihf hf
  | letIn v rhs body _ ihb =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vr, tr⟩, _, ⟨vb, tb⟩, hb, hres⟩
    cases hres; exact ihb hb
  | readBits pos len _ _ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vp, tp⟩, _, ⟨vl, tl⟩, _, hres⟩
    split_ifs at hres with hbd hlt
    · cases hres; exact hlt
  | readScratch addr _ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨va, ta⟩, _, hres⟩
    split_ifs at hres with hbd hlt
    · cases hres; exact hlt
  | readText idx _ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vi, ti⟩, _, hres⟩
    split_ifs at hres with hbd hlt
    · cases hres; exact hlt

/-- Structural upper bound on the step count of a `RamExpr` (always finite and
independent of runtime values). -/
def RamExpr.stepBound : RamExpr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .bin _ e₁ e₂ => e₁.stepBound + e₂.stepBound + 1
  | .lt e₁ e₂ => e₁.stepBound + e₂.stepBound + 1
  | .eq e₁ e₂ => e₁.stepBound + e₂.stepBound + 1
  | .ite c t f => c.stepBound + max t.stepBound f.stepBound + 1
  | .letIn _ rhs body => rhs.stepBound + body.stepBound + 1
  | .readBits pos len => pos.stepBound + len.stepBound + 1
  | .readScratch addr => addr.stepBound + 1
  | .readText idx => idx.stepBound + 1

/-- Every successful evaluation of a `RamExpr` uses at most `e.stepBound` steps. -/
theorem evalExpr_steps_le {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {e : RamExpr} {val steps : ℕ}
    (h : evalExpr w enc S_work scratch text env e = some (val, steps)) :
    steps ≤ e.stepBound := by
  induction e generalizing env val steps with
  | const c =>
    simp only [evalExpr] at h
    split_ifs at h
    · cases h; simp [RamExpr.stepBound]
  | var v =>
    simp only [evalExpr] at h
    split_ifs at h
    · cases h; simp [RamExpr.stepBound]
  | bin op e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v₁, t₁⟩, h₁, ⟨v₂, t₂⟩, h₂, hres⟩
    split_ifs at hres
    · cases hres
      have := ih₁ h₁; have := ih₂ h₂
      simp only [RamExpr.stepBound]; omega
  | lt e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v₁, t₁⟩, h₁, ⟨v₂, t₂⟩, h₂, hres⟩
    split_ifs at hres
    · cases hres
      have := ih₁ h₁; have := ih₂ h₂
      simp only [RamExpr.stepBound]; omega
    · cases hres
      have := ih₁ h₁; have := ih₂ h₂
      simp only [RamExpr.stepBound]; omega
  | eq e₁ e₂ ih₁ ih₂ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨v₁, t₁⟩, h₁, ⟨v₂, t₂⟩, h₂, hres⟩
    split_ifs at hres
    · cases hres
      have := ih₁ h₁; have := ih₂ h₂
      simp only [RamExpr.stepBound]; omega
    · cases hres
      have := ih₁ h₁; have := ih₂ h₂
      simp only [RamExpr.stepBound]; omega
  | ite c t f ihc iht ihf =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vc, tc⟩, hc, hbr⟩
    have h1 := ihc hc
    split_ifs at hbr
    · rcases Option.bind_eq_some_iff.mp hbr with ⟨⟨vt, tt⟩, ht, hres⟩
      cases hres; have h2 := iht ht
      simp only [RamExpr.stepBound]; omega
    · rcases Option.bind_eq_some_iff.mp hbr with ⟨⟨vf, tf⟩, hf, hres⟩
      cases hres; have h2 := ihf hf
      simp only [RamExpr.stepBound]; omega
  | letIn v rhs body ihr ihb =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vr, tr⟩, hr, ⟨vb, tb⟩, hb, hres⟩
    cases hres
    have := ihr hr; have := ihb hb
    simp only [RamExpr.stepBound]; omega
  | readBits pos len ihp ihl =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vp, tp⟩, hp, ⟨vl, tl⟩, hl, hres⟩
    split_ifs at hres
    · cases hres
      have := ihp hp; have := ihl hl
      simp only [RamExpr.stepBound]; omega
  | readScratch addr iha =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨va, ta⟩, ha, hres⟩
    split_ifs at hres
    · cases hres
      have := iha ha
      simp only [RamExpr.stepBound]; omega
  | readText idx ihi =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨vi, ti⟩, hi, hres⟩
    split_ifs at hres
    · cases hres
      have := ihi hi
      simp only [RamExpr.stepBound]; omega

/-- First-order stateful `w`-bit Word-RAM statements supporting variable assignments,
bounded scratch writes, output emissions, sequencing, branching, and `while` loops. -/
inductive RamStmt where
  /-- No-op statement. -/
  | skip
  /-- Evaluate `e` and assign the result to local variable `v`. -/
  | assign (v : ℕ) (e : RamExpr)
  /-- Write `val` into scratch word `addr` (`addr < S_work`). -/
  | writeScratch (addr val : RamExpr)
  /-- Append `(endPos, patLen)` to the output stream. -/
  | emit (endPos patLen : RamExpr)
  /-- Sequential composition. -/
  | seq (s₁ s₂ : RamStmt)
  /-- Conditional branch. -/
  | ite (c : RamExpr) (s₁ s₂ : RamStmt)
  /-- While loop repeating `body` while `c` evaluates to a nonzero word. -/
  | whileLoop (c : RamExpr) (body : RamStmt)
  deriving Repr

/-- Runtime state of a stateful `w`-bit Word-RAM execution. -/
@[ext]
structure RamState where
  /-- Local register / variable environment. -/
  env : ℕ → ℕ
  /-- Bounded scratch memory (only indices `< S_work` may be accessed). -/
  scratch : ℕ → ℕ
  /-- Emitted output list of `(endPos, patLen)` occurrence pairs. -/
  output : List (ℕ × ℕ)

/-- Big-step operational semantics `ExecStmt w enc S_work text s stmt s' steps`
for `RamStmt`, charging exact step counts for every expression evaluation,
state update, and loop iteration. -/
inductive ExecStmt (w : ℕ) (enc : List Bool) (S_work : ℕ) (text : List ℕ) :
    RamState → RamStmt → RamState → ℕ → Prop where
  /-- `skip` takes `1` step and leaves the state unchanged. -/
  | skip (s : RamState) :
      ExecStmt w enc S_work text s .skip s 1
  /-- `assign v e` evaluates `e` and updates `s.env` at `v`. -/
  | assign (s : RamState) (v : ℕ) (e : RamExpr) (val t : ℕ)
      (he : evalExpr w enc S_work s.scratch text s.env e = some (val, t)) :
      ExecStmt w enc S_work text s (.assign v e)
        { s with env := Function.update s.env v val } (t + 1)
  /-- `writeScratch addr val` writes `val` to scratch word `addr < S_work`. -/
  | writeScratch (s : RamState) (ea ev : RamExpr) (a v ta tv : ℕ)
      (ha : evalExpr w enc S_work s.scratch text s.env ea = some (a, ta))
      (hv : evalExpr w enc S_work s.scratch text s.env ev = some (v, tv))
      (hbound : a < S_work) :
      ExecStmt w enc S_work text s (.writeScratch ea ev)
        { s with scratch := Function.update s.scratch a v } (ta + tv + 1)
  /-- `emit pos len` appends `(pos, len)` to the output stream. -/
  | emit (s : RamState) (ep el : RamExpr) (p l tp tl : ℕ)
      (hp : evalExpr w enc S_work s.scratch text s.env ep = some (p, tp))
      (hl : evalExpr w enc S_work s.scratch text s.env el = some (l, tl)) :
      ExecStmt w enc S_work text s (.emit ep el)
        { s with output := s.output ++ [(p, l)] } (tp + tl + 1)
  /-- `seq` composes executions and adds step counts. -/
  | seq {s₁ s₂ s₃ : RamState} {p₁ p₂ : RamStmt} {t₁ t₂ : ℕ}
      (h₁ : ExecStmt w enc S_work text s₁ p₁ s₂ t₁)
      (h₂ : ExecStmt w enc S_work text s₂ p₂ s₃ t₂) :
      ExecStmt w enc S_work text s₁ (.seq p₁ p₂) s₃ (t₁ + t₂)
  /-- `ite` true branch when condition evaluates to a nonzero word. -/
  | iteTrue {s s' : RamState} {c : RamExpr} {p₁ p₂ : RamStmt} {vc tc t₁ : ℕ}
      (hc : evalExpr w enc S_work s.scratch text s.env c = some (vc, tc))
      (hne : vc ≠ 0)
      (h₁ : ExecStmt w enc S_work text s p₁ s' t₁) :
      ExecStmt w enc S_work text s (.ite c p₁ p₂) s' (tc + t₁ + 1)
  /-- `ite` false branch when condition evaluates to `0`. -/
  | iteFalse {s s' : RamState} {c : RamExpr} {p₁ p₂ : RamStmt} {tc t₂ : ℕ}
      (hc : evalExpr w enc S_work s.scratch text s.env c = some (0, tc))
      (h₂ : ExecStmt w enc S_work text s p₂ s' t₂) :
      ExecStmt w enc S_work text s (.ite c p₁ p₂) s' (tc + t₂ + 1)
  /-- `whileLoop` exits when the guard evaluates to `0`. -/
  | whileFalse (s : RamState) (c : RamExpr) (body : RamStmt) (tc : ℕ)
      (hc : evalExpr w enc S_work s.scratch text s.env c = some (0, tc)) :
      ExecStmt w enc S_work text s (.whileLoop c body) s (tc + 1)
  /-- `whileLoop` executes `body` and repeats when the guard evaluates to a nonzero word. -/
  | whileTrue {s₁ s₂ s₃ : RamState} {c : RamExpr} {body : RamStmt} {vc tc tb tr : ℕ}
      (hc : evalExpr w enc S_work s₁.scratch text s₁.env c = some (vc, tc))
      (hne : vc ≠ 0)
      (hb : ExecStmt w enc S_work text s₁ body s₂ tb)
      (hr : ExecStmt w enc S_work text s₂ (.whileLoop c body) s₃ tr) :
      ExecStmt w enc S_work text s₁ (.whileLoop c body) s₃ (tc + tb + tr + 1)

/-- Potential-function termination and step-bound principle for `RamStmt.whileLoop`. -/
theorem ExecStmt.while_of_invariant {w : ℕ} {enc : List Bool} {S_work : ℕ} {text : List ℕ}
    {c : RamExpr} {body : RamStmt} (Inv : RamState → Prop) (Φ : RamState → ℕ)
    (hstep : ∀ s, Inv s → ∃ vc tc,
      evalExpr w enc S_work s.scratch text s.env c = some (vc, tc) ∧
      (vc = 0 → tc + 1 ≤ Φ s) ∧
      (vc ≠ 0 → ∃ s' tb, ExecStmt w enc S_work text s body s' tb ∧ Inv s' ∧
        Φ s' < Φ s ∧ tc + tb + 1 + Φ s' ≤ Φ s)) :
    ∀ s, Inv s → ∃ s' t, ExecStmt w enc S_work text s (.whileLoop c body) s' t ∧
      Inv s' ∧ t ≤ Φ s ∧
      ∃ tc, evalExpr w enc S_work s'.scratch text s'.env c = some (0, tc) := by
  intro s hs
  suffices ∀ n s, Φ s ≤ n → Inv s →
      ∃ s' t, ExecStmt w enc S_work text s (.whileLoop c body) s' t ∧
        Inv s' ∧ t ≤ Φ s ∧
        ∃ tc, evalExpr w enc S_work s'.scratch text s'.env c = some (0, tc) from
    this (Φ s) s le_rfl hs
  intro n
  induction n with
  | zero =>
    intro s hle hinv
    obtain ⟨vc, tc, hc, h0, hne⟩ := hstep s hinv
    by_cases hvc : vc = 0
    · subst hvc
      exact ⟨s, tc + 1, .whileFalse s c body tc hc, hinv, h0 rfl, tc, hc⟩
    · obtain ⟨s', tb, _, _, hlt, _⟩ := hne hvc
      omega
  | succ n ih =>
    intro s hle hinv
    obtain ⟨vc, tc, hc, h0, hne⟩ := hstep s hinv
    by_cases hvc : vc = 0
    · subst hvc
      exact ⟨s, tc + 1, .whileFalse s c body tc hc, hinv, h0 rfl, tc, hc⟩
    · obtain ⟨s₂, tb, hb, hinv₂, hlt, hpot⟩ := hne hvc
      obtain ⟨s₃, tr, hr, hinv₃, htr, tc₃, hc₃⟩ := ih s₂ (by omega) hinv₂
      refine ⟨s₃, tc + tb + tr + 1, .whileTrue hc hvc hb hr, hinv₃, ?_, tc₃, hc₃⟩
      omega

/-- Exact-iteration loop rule: if a `whileLoop` runs a known number of steps using a
measure `μ` decreasing by at least `1` each iteration, and each iteration takes at most
`C` steps (guard + body + 1), total time is at most `μ s * C + c.stepBound + 1`. -/
theorem ExecStmt.while_of_measure {w : ℕ} {enc : List Bool} {S_work : ℕ} {text : List ℕ}
    {c : RamExpr} {body : RamStmt} (Inv : RamState → Prop) (μ : RamState → ℕ) (C : ℕ)
    (hstep : ∀ s, Inv s → ∃ vc tc,
      evalExpr w enc S_work s.scratch text s.env c = some (vc, tc) ∧
      (vc ≠ 0 → ∃ s' tb, ExecStmt w enc S_work text s body s' tb ∧ Inv s' ∧
        μ s' < μ s ∧ tc + tb + 1 ≤ C)) :
    ∀ s, Inv s → ∃ s' t, ExecStmt w enc S_work text s (.whileLoop c body) s' t ∧
      Inv s' ∧ t ≤ μ s * C + c.stepBound + 1 ∧
      ∃ tc, evalExpr w enc S_work s'.scratch text s'.env c = some (0, tc) := by
  refine ExecStmt.while_of_invariant Inv (fun s => μ s * C + c.stepBound + 1) ?_
  intro s hs
  obtain ⟨vc, tc, hc, hne⟩ := hstep s hs
  have htc : tc ≤ c.stepBound := evalExpr_steps_le hc
  refine ⟨vc, tc, hc, fun _ => by omega, fun hvc => ?_⟩
  obtain ⟨s', tb, hb, hs', hlt, hC⟩ := hne hvc
  refine ⟨s', tb, hb, hs', ?_, ?_⟩
  · have hmul : (μ s' + 1) * C ≤ μ s * C := Nat.mul_le_mul_right C hlt
    have hCpos : 1 ≤ C := by omega
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul : (μ s' + 1) * C ≤ μ s * C := Nat.mul_le_mul_right C hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Convenient evaluation helper for a single `RamExpr` query on read-only `enc`
with no scratch memory and no input text, given an argument environment `env`. -/
def evalQuery (w : ℕ) (enc : List Bool) (env : ℕ → ℕ) (e : RamExpr) : Option (ℕ × ℕ) :=
  evalExpr w enc 0 (fun _ => 0) [] env e

/-- Convenient evaluation helper for a query `RamStmt` (allowing loops over `enc`
with zero scratch memory and zero input text) returning variable `outVar`. -/
def ExecQuery (w : ℕ) (enc : List Bool) (env : ℕ → ℕ) (stmt : RamStmt)
    (outVar val steps : ℕ) : Prop :=
  ∃ s', ExecStmt w enc 0 [] ⟨env, fun _ => 0, []⟩ stmt s' steps ∧ s'.env outVar = val

/-! ## Common `RamExpr` combinators -/

/-- Read `len` bits at `base + off`. -/
def RamExpr.readAt (base off len : RamExpr) : RamExpr :=
  .readBits (.bin .add base off) len

/-- Read entry `idx` of a `width`-bit packed array starting at bit offset `base`. -/
def RamExpr.readPacked (base width idx : RamExpr) : RamExpr :=
  .readBits (.bin .add base (.bin .mul idx width)) width

/-- Read single bit at `base + idx`. -/
def RamExpr.readBit (base idx : RamExpr) : RamExpr :=
  .readBits (.bin .add base idx) (.const 1)

/-! ## Compositional evaluation rules for `RamExpr` -/

theorem evalExpr_const {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {c : ℕ} (hc : c < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.const c) = some (c, 1) := by
  simp [evalExpr, hc]

theorem evalExpr_var {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {v : ℕ} (hv : env v < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.var v) = some (env v, 1) := by
  simp [evalExpr, hv]

theorem evalExpr_bin {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {op : BinOp} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂))
    (hres : op.eval v₁ v₂ < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.bin op e₁ e₂) =
      some (op.eval v₁ v₂, t₁ + t₂ + 1) := by
  simp only [evalExpr, h₁, h₂, Option.bind_eq_bind, Option.bind_some, hres, ↓reduceIte]

theorem evalExpr_lt {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (hw : 1 ≤ w)
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂)) :
    evalExpr w enc S_work scratch text env (.lt e₁ e₂) =
      some (if v₁ < v₂ then 1 else 0, t₁ + t₂ + 1) := by
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  simp only [evalExpr, h₁, h₂, Option.bind_eq_bind, Option.bind_some]
  split_ifs <;> simp_all

theorem evalExpr_eq {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (hw : 1 ≤ w)
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂)) :
    evalExpr w enc S_work scratch text env (.eq e₁ e₂) =
      some (if v₁ = v₂ then 1 else 0, t₁ + t₂ + 1) := by
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h0 : 0 < 2 ^ w := by omega
  simp only [evalExpr, h₁, h₂, Option.bind_eq_bind, Option.bind_some]
  split_ifs <;> simp_all

theorem evalExpr_ite_true {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {c t f : RamExpr} {vc tc vt tt : ℕ}
    (hc : evalExpr w enc S_work scratch text env c = some (vc, tc)) (hvc : vc ≠ 0)
    (ht : evalExpr w enc S_work scratch text env t = some (vt, tt)) :
    evalExpr w enc S_work scratch text env (.ite c t f) = some (vt, tc + tt + 1) := by
  simp [evalExpr, hc, hvc, ht]

theorem evalExpr_ite_false {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {c t f : RamExpr} {tc vf tf : ℕ}
    (hc : evalExpr w enc S_work scratch text env c = some (0, tc))
    (hf : evalExpr w enc S_work scratch text env f = some (vf, tf)) :
    evalExpr w enc S_work scratch text env (.ite c t f) = some (vf, tc + tf + 1) := by
  simp [evalExpr, hc, hf]

theorem evalExpr_letIn {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {v : ℕ} {rhs body : RamExpr} {vr tr vb tb : ℕ}
    (hr : evalExpr w enc S_work scratch text env rhs = some (vr, tr))
    (hb : evalExpr w enc S_work scratch text (Function.update env v vr) body = some (vb, tb)) :
    evalExpr w enc S_work scratch text env (.letIn v rhs body) = some (vb, tr + tb + 1) := by
  simp [evalExpr, hr, hb]

theorem evalExpr_readBits {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {pos len : RamExpr} {vp tp vl tl : ℕ}
    (hp : evalExpr w enc S_work scratch text env pos = some (vp, tp))
    (hl : evalExpr w enc S_work scratch text env len = some (vl, tl))
    (hvl : vl ≤ w) (hbd : vp + vl ≤ enc.length) :
    evalExpr w enc S_work scratch text env (.readBits pos len) =
      some (readBits enc vp vl, tp + tl + 1) := by
  have hlt : readBits enc vp vl < 2 ^ w :=
    (readBits_lt_two_pow enc vp vl).trans_le (Nat.pow_le_pow_right (by decide) hvl)
  simp [evalExpr, hp, hl, hvl, hbd, hlt]

theorem evalExpr_readScratch {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {addr : RamExpr} {va ta : ℕ}
    (ha : evalExpr w enc S_work scratch text env addr = some (va, ta))
    (hbd : va < S_work) (hfit : scratch va < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.readScratch addr) =
      some (scratch va, ta + 1) := by
  simp [evalExpr, ha, hbd, hfit]

theorem evalExpr_readText {w : ℕ} {enc : List Bool} {S_work : ℕ} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {idx : RamExpr} {vi ti : ℕ}
    (hi : evalExpr w enc S_work scratch text env idx = some (vi, ti))
    (hbd : vi < text.length) (hfit : text[vi] < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.readText idx) =
      some (text[vi], ti + 1) := by
  simp [evalExpr, hi, hbd, hfit]

end Papers.arxiv_1811_01248
