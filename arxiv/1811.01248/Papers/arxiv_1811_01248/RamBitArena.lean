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

public import Papers.arxiv_1811_01248.WordRAMModel
public import Papers.arxiv_1811_01248.TrieXBW
public import Papers.arxiv_1811_01248.Entropy
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compositional Bit-Arena Framing, `RamExpr` Combinators, and Combinatorial Coding

This module provides reusable building blocks for all succinct data structures in the
formalization of Dmitry Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching*
(`arXiv:1811.01248`):

* `HasSlice`: compositional bit-arena slice framing so sub-structures compose inside a single
  contiguous `enc : List Bool` without modifying child `RamExpr` programs.
* `packArray` / `readBits_encodeArray_all`: reading an entire `encodeArray k vals` slice as a
  single packed Word-RAM word (`base-2^k` packing) and decoding individual lanes.
* `RamExpr` arithmetic combinators (`eAdd`, `eSub`, `eMul`, `eDiv`, `eMod`, `eMin`, `eReadArr`)
  with one-line evaluation lemmas.
* `combCode` / `combDecode`: canonical bijection between length-`len` bitvectors of popcount
  `c` and `Fin (Nat.choose len c)` for Four-Russians leaf coding.
* `partialRankVal`: lossless `ℕ` encoding of `partialRank1` (`0` for `none`, `r ≥ 1` for
  `some r`).
* `lt_two_pow_log_succ` / `two_pow_log_le`: base-2 logarithm bracket lemmas reused across modules.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Compositional bit-arena slice framing (`HasSlice`) -/

/-- The bit-arena `enc` contains `payload` verbatim starting at bit offset `base`. -/
def HasSlice (enc : List Bool) (base : ℕ) (payload : List Bool) : Prop :=
  base + payload.length ≤ enc.length ∧
    ∀ off len, off + len ≤ payload.length →
      readBits enc (base + off) len = readBits payload off len

theorem HasSlice.le_length {enc : List Bool} {base : ℕ} {payload : List Bool}
    (h : HasSlice enc base payload) : base + payload.length ≤ enc.length := h.1

theorem HasSlice.readBits_eq {enc : List Bool} {base : ℕ} {payload : List Bool}
    (h : HasSlice enc base payload) {off len : ℕ} (hle : off + len ≤ payload.length) :
    readBits enc (base + off) len = readBits payload off len := h.2 off len hle

theorem hasSlice_refl (payload : List Bool) : HasSlice payload 0 payload := by
  refine ⟨by simp, fun off len _ => by simp⟩

theorem hasSlice_of_append (pre payload post : List Bool) :
    HasSlice (pre ++ payload ++ post) pre.length payload := by
  refine ⟨by simp, fun off len h => readBits_mid h⟩

theorem hasSlice_left {enc a b : List Bool} {base : ℕ} (h : HasSlice enc base (a ++ b)) :
    HasSlice enc base a := by
  refine ⟨by have := h.1; simp at this; omega, fun off len hle => ?_⟩
  rw [h.2 off len (by simp; omega), readBits_append_left hle]

theorem hasSlice_right {enc a b : List Bool} {base : ℕ} (h : HasSlice enc base (a ++ b)) :
    HasSlice enc (base + a.length) b := by
  refine ⟨by have := h.1; simp at this; omega, fun off len hle => ?_⟩
  have h1 := h.2 (a.length + off) len (by simp; omega)
  rw [← Nat.add_assoc] at h1
  rw [h1, readBits_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem hasSlice_trans {enc mid inner : List Bool} {b₁ b₂ : ℕ}
    (h₁ : HasSlice enc b₁ mid) (h₂ : HasSlice mid b₂ inner) :
    HasSlice enc (b₁ + b₂) inner := by
  refine ⟨by have := h₁.1; have := h₂.1; omega, fun off len hle => ?_⟩
  have ha := h₁.2 (b₂ + off) len (by have := h₂.1; omega)
  rw [← Nat.add_assoc] at ha
  rw [ha, h₂.2 off len hle]

theorem hasSlice_readBits_encodeArray {enc : List Bool} {base k : ℕ} {vals : List ℕ}
    (hs : HasSlice enc base (encodeArray k vals)) {i : ℕ} (hi : i < vals.length)
    (hv : vals[i] < 2 ^ k) :
    readBits enc (base + i * k) k = vals[i] := by
  have hle : i * k + k ≤ (encodeArray k vals).length := by
    rw [length_encodeArray]
    have h1 : (i + 1) * k ≤ vals.length * k := Nat.mul_le_mul_right k hi
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  rw [hs.2 (i * k) k hle, readBits_encodeArray hi hv]

theorem hasSlice_readBits_encodeNat {enc : List Bool} {base k v : ℕ}
    (hs : HasSlice enc base (encodeNat k v)) (hv : v < 2 ^ k) :
    readBits enc base k = v := by
  have h1 := hs.2 0 k (by simp [length_encodeNat])
  simp only [Nat.add_zero] at h1
  rw [h1, readBits_encodeNat hv]

theorem hasSlice_readBits_encodeBoolFn {enc : List Bool} {base n : ℕ} {f : Fin n → Bool}
    (hs : HasSlice enc base (encodeBoolFn f)) {i : ℕ} (hi : i < n) :
    readBits enc (base + i) 1 = if f ⟨i, hi⟩ then 1 else 0 := by
  have hle : i + 1 ≤ (encodeBoolFn f).length := by
    rw [length_encodeBoolFn]; exact hi
  rw [hs.2 i 1 hle, readBits_encodeBoolFn_one f hi]

theorem hasSlice_flatten_get {enc : List Bool} {base : ℕ} {chunks : List (List Bool)}
    (hs : HasSlice enc base chunks.flatten) {i : ℕ} (hi : i < chunks.length) :
    HasSlice enc (base + ((chunks.take i).map List.length).sum) chunks[i] := by
  have hsplit : chunks = chunks.take i ++ chunks[i] :: chunks.drop (i + 1) := by
    have h1 := List.take_append_getElem hi
    have h2 := List.take_append_drop (i + 1) chunks
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    exact h2.symm
  have hflat : chunks.flatten =
      (chunks.take i).flatten ++ (chunks[i] ++ (chunks.drop (i + 1)).flatten) := by
    have h := congrArg List.flatten hsplit
    simpa only [List.flatten_append, List.flatten_cons] using h
  rw [hflat] at hs
  have hr := hasSlice_left (hasSlice_right hs)
  have hlen : (chunks.take i).flatten.length = ((chunks.take i).map List.length).sum := by
    simp [List.length_flatten]
  rwa [hlen] at hr

/-! ## Packed base-`2^k` array reading (`packArray`) -/

/-- Pack a list of `k`-bit integers little-endian into a single natural number. -/
def packArray (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + 2 ^ k * packArray k vs

theorem packArray_lt (k : ℕ) (vals : List ℕ) (hb : ∀ v ∈ vals, v < 2 ^ k) :
    packArray k vals < 2 ^ (vals.length * k) := by
  induction vals with
  | nil => simp [packArray]
  | cons v vs ih =>
    simp only [packArray, List.length_cons]
    have hv : v < 2 ^ k := hb v List.mem_cons_self
    have hvs : packArray k vs < 2 ^ (vs.length * k) :=
      ih fun x hx => hb x (List.mem_cons_of_mem v hx)
    have hpow : 2 ^ ((vs.length + 1) * k) = 2 ^ k * 2 ^ (vs.length * k) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have h1 : 2 ^ k * (packArray k vs + 1) ≤ 2 ^ k * 2 ^ (vs.length * k) :=
      Nat.mul_le_mul_left _ hvs
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

theorem readBits_append_full (a b : List Bool) :
    readBits (a ++ b) 0 (a.length + b.length) =
      readBits a 0 a.length + 2 ^ a.length * readBits b 0 b.length := by
  have haux : ∀ (l₁ l₂ : List Bool) (pos : ℕ),
      readBits (l₁ ++ l₂) pos (l₁.length + l₂.length - pos) =
        if pos ≤ l₁.length then
          readBits l₁ pos (l₁.length - pos) +
            2 ^ (l₁.length - pos) * readBits l₂ 0 l₂.length
        else
          readBits l₂ (pos - l₁.length) (l₁.length + l₂.length - pos) := by
    intro l₁ l₂
    suffices ∀ m pos, l₁.length + l₂.length - pos = m →
        readBits (l₁ ++ l₂) pos m =
          if pos ≤ l₁.length then
            readBits l₁ pos (l₁.length - pos) +
              2 ^ (l₁.length - pos) * readBits l₂ 0 l₂.length
          else
            readBits l₂ (pos - l₁.length) m by
      intro pos; exact this _ pos rfl
    intro m
    induction m with
    | zero =>
      intro pos hm
      split_ifs with hle
      · have h1 : l₁.length - pos = 0 := by omega
        have h2 : l₂.length = 0 := by omega
        simp [readBits_zero, h1, h2]
      · rw [readBits_zero, readBits_zero]
    | succ m ih =>
      intro pos hm
      by_cases hlt : pos < l₁.length
      · have hle : pos ≤ l₁.length := le_of_lt hlt
        rw [ite_eq_left hle]
        have hsub : l₁.length - pos = (l₁.length - (pos + 1)) + 1 := by omega
        rw [readBits_succ, ih (pos + 1) (by omega), ite_eq_left (by omega : pos + 1 ≤ l₁.length)]
        have hget : (l₁ ++ l₂)[pos]?.getD false = l₁[pos]?.getD false := by
          rw [List.getElem?_append_left hlt]
        rw [hget]
        conv_rhs => rw [hsub]
        rw [readBits_succ, Nat.pow_succ]
        ring
      · by_cases heq : pos = l₁.length
        · subst heq
          rw [ite_eq_left le_rfl, Nat.sub_self, Nat.pow_zero, Nat.one_mul, readBits_zero,
            Nat.zero_add]
          have hlen2 : m + 1 = l₂.length := by omega
          rw [← hlen2]
          have hr := readBits_append_right (xs := l₁) (ys := l₂) (pos := l₁.length) (len := m + 1)
            le_rfl
          simpa using hr
        · have hgt : l₁.length < pos := by omega
          rw [ite_eq_right (by omega : ¬ pos ≤ l₁.length)]
          exact readBits_append_right (le_of_lt hgt)
  have h0 := haux a b 0
  simpa using h0

theorem readBits_encodeArray_all (k : ℕ) (vals : List ℕ) (hb : ∀ v ∈ vals, v < 2 ^ k) :
    readBits (encodeArray k vals) 0 (vals.length * k) = packArray k vals := by
  induction vals with
  | nil => simp [encodeArray_nil, packArray, readBits_zero]
  | cons v vs ih =>
    simp only [encodeArray_cons, List.length_cons, packArray]
    have hv : v < 2 ^ k := hb v List.mem_cons_self
    have hvs : ∀ x ∈ vs, x < 2 ^ k := fun x hx => hb x (List.mem_cons_of_mem v hx)
    have hlen1 : (encodeNat k v).length = k := length_encodeNat k v
    have hlen2 : (encodeArray k vs).length = vs.length * k := length_encodeArray k vs
    have htot : (vs.length + 1) * k = (encodeNat k v).length + (encodeArray k vs).length := by
      rw [hlen1, hlen2]; ring
    rw [htot, readBits_append_full, hlen1, readBits_encodeNat hv, hlen2, ih hvs]

theorem unpack_packArray {k : ℕ} {vals : List ℕ} (hb : ∀ v ∈ vals, v < 2 ^ k)
    {j : ℕ} (hj : j < vals.length) :
    (packArray k vals / 2 ^ (j * k)) % 2 ^ k = vals[j] := by
  induction vals generalizing j with
  | nil => simp at hj
  | cons v vs ih =>
    have hv : v < 2 ^ k := hb v List.mem_cons_self
    have hvs : ∀ x ∈ vs, x < 2 ^ k := fun x hx => hb x (List.mem_cons_of_mem v hx)
    cases j with
    | zero =>
      simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, packArray, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    | succ j =>
      simp only [packArray, List.getElem_cons_succ, List.length_cons] at hj ⊢
      have hpow : 2 ^ ((j + 1) * k) = 2 ^ k * 2 ^ (j * k) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hv, Nat.zero_add]
      exact ih hvs (by omega)

/-! ## `RamExpr` arithmetic combinators -/

/-- Addition combinator. -/
def eAdd (a b : RamExpr) : RamExpr := .bin .add a b

/-- Truncating subtraction combinator. -/
def eSub (a b : RamExpr) : RamExpr := .bin .sub a b

/-- Multiplication combinator. -/
def eMul (a b : RamExpr) : RamExpr := .bin .mul a b

/-- Euclidean division combinator. -/
def eDiv (a b : RamExpr) : RamExpr := .bin .div a b

/-- Euclidean remainder combinator. -/
def eMod (a b : RamExpr) : RamExpr := .bin .mod a b

/-- Left shift combinator. -/
def eShl (a b : RamExpr) : RamExpr := .bin .shiftLeft a b

/-- Right shift combinator. -/
def eShr (a b : RamExpr) : RamExpr := .bin .shiftRight a b

/-- Fixed-width array element read `arr[idx]` at base `baseExpr` with element width `kExpr`. -/
def eReadArr (baseExpr idxExpr kExpr : RamExpr) : RamExpr :=
  .readBits (eAdd baseExpr (eMul idxExpr kExpr)) kExpr

/-- Minimum of two expressions (binding fresh variable ids `va`, `vb`). -/
def eMin (va vb : ℕ) (a b : RamExpr) : RamExpr :=
  .letIn va a (.letIn vb b (.ite (.lt (.var va) (.var vb)) (.var va) (.var vb)))

theorem evalExpr_eAdd {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂))
    (hres : v₁ + v₂ < 2 ^ w) :
    evalExpr w enc S_work scratch text env (eAdd e₁ e₂) = some (v₁ + v₂, t₁ + t₂ + 1) :=
  evalExpr_bin h₁ h₂ hres

theorem evalExpr_eSub {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂)) :
    evalExpr w enc S_work scratch text env (eSub e₁ e₂) = some (v₁ - v₂, t₁ + t₂ + 1) :=
  evalExpr_bin h₁ h₂ (lt_of_le_of_lt (Nat.sub_le v₁ v₂) (evalExpr_val_lt h₁))

theorem evalExpr_eMul {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂))
    (hres : v₁ * v₂ < 2 ^ w) :
    evalExpr w enc S_work scratch text env (eMul e₁ e₂) = some (v₁ * v₂, t₁ + t₂ + 1) :=
  evalExpr_bin h₁ h₂ hres

theorem evalExpr_eDiv {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂)) :
    evalExpr w enc S_work scratch text env (eDiv e₁ e₂) = some (v₁ / v₂, t₁ + t₂ + 1) :=
  evalExpr_bin h₁ h₂ (lt_of_le_of_lt (Nat.div_le_self v₁ v₂) (evalExpr_val_lt h₁))

theorem evalExpr_eMod {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂)) :
    evalExpr w enc S_work scratch text env (eMod e₁ e₂) = some (v₁ % v₂, t₁ + t₂ + 1) :=
  evalExpr_bin h₁ h₂ (lt_of_le_of_lt (Nat.mod_le v₁ v₂) (evalExpr_val_lt h₁))

theorem evalExpr_eShl {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂))
    (hres : v₁ * 2 ^ v₂ < 2 ^ w) :
    evalExpr w enc S_work scratch text env (eShl e₁ e₂) = some (v₁ * 2 ^ v₂, t₁ + t₂ + 1) := by
  have hshl : BinOp.shiftLeft.eval v₁ v₂ = v₁ * 2 ^ v₂ := by
    simp [BinOp.eval, Nat.shiftLeft_eq]
  have h := evalExpr_bin (op := .shiftLeft) h₁ h₂ (by rw [hshl]; exact hres)
  rwa [hshl] at h

theorem evalExpr_eShr {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {e₁ e₂ : RamExpr} {v₁ t₁ v₂ t₂ : ℕ}
    (h₁ : evalExpr w enc S_work scratch text env e₁ = some (v₁, t₁))
    (h₂ : evalExpr w enc S_work scratch text env e₂ = some (v₂, t₂)) :
    evalExpr w enc S_work scratch text env (eShr e₁ e₂) = some (v₁ / 2 ^ v₂, t₁ + t₂ + 1) := by
  have hshr : BinOp.shiftRight.eval v₁ v₂ = v₁ / 2 ^ v₂ := by
    simp [BinOp.eval, Nat.shiftRight_eq_div_pow]
  have h := evalExpr_bin (op := .shiftRight) h₁ h₂
    (by rw [hshr]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (evalExpr_val_lt h₁))
  rwa [hshr] at h

theorem evalExpr_eReadArr {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {eb ei ek : RamExpr} {vb tb vi ti vk tk : ℕ}
    (hb : evalExpr w enc S_work scratch text env eb = some (vb, tb))
    (hi : evalExpr w enc S_work scratch text env ei = some (vi, ti))
    (hk : evalExpr w enc S_work scratch text env ek = some (vk, tk))
    (hkw : vk ≤ w) (hpos : vb + vi * vk + vk ≤ enc.length)
    (haddr : vb + vi * vk < 2 ^ w) :
    ∃ t, evalExpr w enc S_work scratch text env (eReadArr eb ei ek) =
      some (readBits enc (vb + vi * vk) vk, t) := by
  have hmul_lt : vi * vk < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) haddr
  have hmul := evalExpr_eMul hi hk hmul_lt
  have hadd := evalExpr_eAdd hb hmul haddr
  exact ⟨_, evalExpr_readBits hadd hk hkw hpos⟩

theorem evalExpr_eMin {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {va vb : ℕ} (hw : 1 ≤ w) (hne : va ≠ vb) {ea eb : RamExpr} {a ta b tb : ℕ}
    (ha : evalExpr w enc S_work scratch text env ea = some (a, ta))
    (hb : evalExpr w enc S_work scratch text (Function.update env va a) eb = some (b, tb)) :
    ∃ t, evalExpr w enc S_work scratch text env (eMin va vb ea eb) = some (min a b, t) := by
  have ha_lt : a < 2 ^ w := evalExpr_val_lt ha
  have hb_lt : b < 2 ^ w := evalExpr_val_lt hb
  unfold eMin
  let env1 := Function.update env va a
  let env2 := Function.update env1 vb b
  have hva : evalExpr w enc S_work scratch text env2 (.var va) = some (a, 1) := by
    have hupd : env2 va = a := by simp [env2, env1, Function.update_of_ne hne]
    have h := evalExpr_var (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
      (text := text) (env := env2) (v := va) (by rw [hupd]; exact ha_lt)
    rwa [hupd] at h
  have hvb : evalExpr w enc S_work scratch text env2 (.var vb) = some (b, 1) := by
    have hupd : env2 vb = b := by simp [env2]
    have h := evalExpr_var (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
      (text := text) (env := env2) (v := vb) (by rw [hupd]; exact hb_lt)
    rwa [hupd] at h
  have hlt := evalExpr_lt hw hva hvb
  by_cases hcmp : a < b
  · have hite := evalExpr_ite_true (f := .var vb)
      (by rw [ite_eq_left hcmp] at hlt; exact hlt) (by norm_num) hva
    have hlet2 := evalExpr_letIn hb hite
    have hlet1 := evalExpr_letIn ha hlet2
    rw [min_eq_left (le_of_lt hcmp)]
    exact ⟨_, hlet1⟩
  · have hite := evalExpr_ite_false (t := .var va)
      (by rw [ite_eq_right hcmp] at hlt; exact hlt) hvb
    have hlet2 := evalExpr_letIn hb hite
    have hlet1 := evalExpr_letIn ha hlet2
    rw [min_eq_right (le_of_not_gt hcmp)]
    exact ⟨_, hlet1⟩

/-! ## Lossless `ℕ` value for `partialRank1` -/

/-- Lossless `ℕ` encoding of `partialRank1 f i`: returns `0` when `f i = false` and
`rank1 f i.val ≥ 1` when `f i = true`. -/
def partialRankVal {n : ℕ} (f : Fin n → Bool) (i : Fin n) : ℕ :=
  (partialRank1 f i).getD 0

theorem partialRankVal_eq_iff {n : ℕ} (f : Fin n → Bool) (i : Fin n) (r : ℕ) :
    (partialRank1 f i = some r ↔ r ≠ 0 ∧ partialRankVal f i = r) ∧
      (partialRank1 f i = none ↔ partialRankVal f i = 0) := by
  unfold partialRankVal
  rw [partialRank1_apply]
  by_cases hi : f i = true
  · have hpos := rank1_pos_of_true f hi
    simp only [hi, ↓reduceIte, Option.some.injEq, Option.getD_some, reduceCtorEq, false_iff]
    constructor
    · constructor
      · rintro rfl; exact ⟨hpos.ne', rfl⟩
      · rintro ⟨_, rfl⟩; rfl
    · exact hpos.ne'
  · simp [hi, eq_comm]

/-! ## Combinatorial bijection `{g : Fin len → Bool // popcount g = c} ≃ Fin (len.choose c)` -/

/-- Support set `{i : Fin len | g i = true}` of a boolean function. -/
def boolSupport {len : ℕ} (g : Fin len → Bool) : Finset (Fin len) :=
  Finset.univ.filter fun i => g i = true

theorem card_boolSupport {len : ℕ} (g : Fin len → Bool) :
    (boolSupport g).card = popcount g := by
  rw [boolSupport, popcount_eq_card_filter]

/-- Canonical equivalence between `c`-element subsets of `Fin len` and `Fin (len.choose c)`. -/
noncomputable def powersetCardEquiv (len c : ℕ) :
    {s : Finset (Fin len) // s.card = c} ≃ Fin (Nat.choose len c) :=
  let e1 : {s : Finset (Fin len) // s.card = c} ≃
      {s // s ∈ (Finset.univ : Finset (Fin len)).powersetCard c} :=
    { toFun := fun x => ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  e1.trans (((Finset.univ : Finset (Fin len)).powersetCard c).equivFinOfCardEq (by simp))

/-- Combinatorial rank `combCode g < len.choose (popcount g)` of a bitvector `g`. -/
noncomputable def combCode {len : ℕ} (g : Fin len → Bool) : Fin (Nat.choose len (popcount g)) :=
  powersetCardEquiv len (popcount g) ⟨boolSupport g, card_boolSupport g⟩

/-- Inverse combinatorial decoder recovering a bitvector of length `len` and popcount `c`. -/
noncomputable def combDecode (len c : ℕ) (code : Fin (Nat.choose len c)) : Fin len → Bool :=
  fun i => decide (i ∈ ((powersetCardEquiv len c).symm code).1)

theorem combDecode_combCode {len : ℕ} (g : Fin len → Bool) :
    combDecode len (popcount g) (combCode g) = g := by
  funext i
  simp only [combDecode, combCode, Equiv.symm_apply_apply, boolSupport, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases g i <;> rfl

theorem popcount_combDecode (len c : ℕ) (code : Fin (Nat.choose len c)) :
    popcount (combDecode len c code) = c := by
  rw [popcount_eq_card_filter]
  have hset : Finset.univ.filter (fun i : Fin len => combDecode len c code i = true) =
      ((powersetCardEquiv len c).symm code).1 := by
    ext i
    simp [combDecode]
  rw [hset]
  exact ((powersetCardEquiv len c).symm code).2

/-- Bit-width `Nat.clog 2 (Nat.choose len c)` satisfies `code < 2 ^ bitWidth`. -/
theorem combCode_lt_two_pow_clog {len : ℕ} (g : Fin len → Bool) :
    (combCode g).val < 2 ^ Nat.clog 2 (Nat.choose len (popcount g)) := by
  have hpos : 0 < Nat.choose len (popcount g) :=
    Nat.choose_pos (by
      rw [popcount_eq_card_filter]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin len))
  exact lt_of_lt_of_le (combCode g).isLt (Nat.le_pow_clog (by norm_num) _)

/-- Upper bound `Nat.clog 2 m ≤ Real.logb 2 m + 1` for every `m ≥ 1`. -/
theorem clog_two_le_logb_add_one {m : ℕ} (hm : 0 < m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  cases h : Nat.clog 2 m with
  | zero =>
    simp only [Nat.cast_zero]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm1
    linarith
  | succ k =>
    have hlt : 2 ^ k < m := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by rw [h]; omega)
    have hltR : ((2 : ℝ) ^ k) < (m : ℝ) := by exact_mod_cast hlt
    have hlog : (k : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ k) ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hltR.le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    push_cast
    linarith

/-! ## Elementary `Nat.log` / `Nat.sqrt` / `Nat.pow` bounds for asymptotic thresholds -/

/-- Exact `Nat.log 2` characterization: `n < 2 ^ (Nat.log 2 n + 1)`. -/
theorem lt_two_pow_log_succ (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

/-- For `n ≥ 1`, `2 ^ Nat.log 2 n ≤ n`. -/
theorem two_pow_log_le {n : ℕ} (hn : 0 < n) : 2 ^ Nat.log 2 n ≤ n :=
  Nat.pow_log_le_self 2 hn.ne'

/-- For `a ≥ 1`, `a / 2 ≤ (Nat.sqrt a) ^ 2` holds whenever `a ≥ 4`. -/
theorem half_le_sqrt_sq {a : ℕ} (ha : 4 ≤ a) : a / 2 ≤ (Nat.sqrt a) ^ 2 := by
  have h1 : a < (Nat.sqrt a + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt a
    rw [sq]; exact this
  have h2 : 2 ≤ Nat.sqrt a := by
    rw [Nat.le_sqrt]; omega
  have h3 : a ≤ 2 * (Nat.sqrt a) ^ 2 := by nlinarith
  exact Nat.div_le_of_le_mul h3

/-- For every `k : ℕ`, `k + 1 ≤ 2 ^ k`. -/
theorem add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Linear-vs-exponential bound: `64 * (k + 2) ≤ 2 ^ (k / 2)` for all `k ≥ 24`. -/
theorem linear_le_two_pow_half {k : ℕ} (hk : 24 ≤ k) : 64 * (k + 2) ≤ 2 ^ (k / 2) := by
  -- Set `m = k / 2 ≥ 12`; then `k + 2 ≤ 2 m + 3`, and `64 * (2 m + 3) ≤ 2^m` for `m ≥ 12`.
  have hm : 12 ≤ k / 2 := by omega
  have haux : ∀ m, 12 ≤ m → 64 * (2 * m + 3) ≤ 2 ^ m := by
    intro m h12
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h12' : m = 11
      · subst h12'; norm_num
      · have hle : 12 ≤ m := by omega
        have hstep := ih hle
        rw [Nat.pow_succ]
        omega
  have h1 := haux (k / 2) hm
  have h2 : k + 2 ≤ 2 * (k / 2) + 3 := by omega
  exact le_trans (Nat.mul_le_mul_left 64 h2) h1

/-- Stronger linear-vs-exponential bound: `200 * (k + 2) ≤ 2 ^ (k / 2)` for all `k ≥ 26`. -/
theorem linear200_le_two_pow_half {k : ℕ} (hk : 26 ≤ k) : 200 * (k + 2) ≤ 2 ^ (k / 2) := by
  have hm : 13 ≤ k / 2 := by omega
  have haux : ∀ m, 13 ≤ m → 200 * (2 * m + 3) ≤ 2 ^ m := by
    intro m h13
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h13' : m = 12
      · subst h13'; norm_num
      · have hle : 13 ≤ m := by omega
        have hstep := ih hle
        rw [Nat.pow_succ]
        omega
  have h1 := haux (k / 2) hm
  have h2 : k + 2 ≤ 2 * (k / 2) + 3 := by omega
  exact le_trans (Nat.mul_le_mul_left 200 h2) h1

/-- For `L ≥ 2^26`, `200 * (Nat.log 2 L + 2) ≤ Nat.sqrt L`. -/
theorem linear200_log_le_sqrt {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    200 * (Nat.log 2 L + 2) ≤ Nat.sqrt L := by
  have hlog : 26 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hL
  have h1 := linear200_le_two_pow_half hlog
  have h2 : 2 ^ (Nat.log 2 L / 2) ≤ Nat.sqrt L := by
    rw [Nat.le_sqrt, ← Nat.pow_add]
    have hle : 2 * (Nat.log 2 L / 2) ≤ Nat.log 2 L := Nat.mul_div_le _ 2
    have hp : 2 ^ (Nat.log 2 L / 2 + Nat.log 2 L / 2) ≤ 2 ^ Nat.log 2 L :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hp.trans (two_pow_log_le (by omega))
  exact h1.trans h2

/-- For `L ≥ 2^26`, `1000 * (Nat.log 2 L + 2) ≤ L / 20`. -/
theorem linear1000_log_le_div20 {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    1000 * (Nat.log 2 L + 2) ≤ L / 20 := by
  have h1 := linear200_log_le_sqrt hL
  have hsq : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le L
  have hsqrt_ge : 2 ^ 13 ≤ Nat.sqrt L := by
    rw [Nat.le_sqrt]; exact le_trans (by norm_num) hL
  have hmul : 100 * Nat.sqrt L ≤ L := by
    have : 100 ≤ Nat.sqrt L := le_trans (by norm_num) hsqrt_ge
    exact le_trans (Nat.mul_le_mul_right _ this) hsq
  omega

/-- Sublinear-vs-linear bound for `M_ref`: for `L = Nat.log 2 M_ref ≥ 2^26`,
`L ^ 4 * 2 ^ (L / 4) ≤ M_ref / L`. -/
theorem poly_mul_quarter_pow_le {L M : ℕ} (hL : 2 ^ 26 ≤ L) (hML : 2 ^ L ≤ M) :
    L ^ 4 * 2 ^ (L / 4) ≤ M / L := by
  -- Show `L^5 * 2^(L/4) ≤ 2^L ≤ M`
  have hlogL : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
  have h5 : L ^ 5 ≤ 2 ^ (5 * (Nat.log 2 L + 1)) := by
    calc L ^ 5 ≤ (2 ^ (Nat.log 2 L + 1)) ^ 5 := Nat.pow_le_pow_left hlogL.le 5
      _ = 2 ^ ((Nat.log 2 L + 1) * 5) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (5 * (Nat.log 2 L + 1)) := by rw [Nat.mul_comm]
  have hexp : 5 * (Nat.log 2 L + 1) + L / 4 ≤ L := by
    have := linear1000_log_le_div20 hL
    omega
  have hprod : L ^ 4 * 2 ^ (L / 4) * L ≤ M := by
    calc L ^ 4 * 2 ^ (L / 4) * L
        = L ^ 5 * 2 ^ (L / 4) := by ring
      _ ≤ 2 ^ (5 * (Nat.log 2 L + 1)) * 2 ^ (L / 4) := Nat.mul_le_mul_right _ h5
      _ = 2 ^ (5 * (Nat.log 2 L + 1) + L / 4) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ M := hML
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hprod

/-- `Nat.choose len c ≤ len ^ c` for all `len, c`. -/
theorem choose_le_pow (len c : ℕ) : Nat.choose len c ≤ len ^ c := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose len c
  have h2 : len.descFactorial c ≤ len ^ c := Nat.descFactorial_le_pow len c
  have h3 : 1 ≤ c.factorial := Nat.factorial_pos c
  nlinarith

end Papers.arxiv_1811_01248
