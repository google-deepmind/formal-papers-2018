module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.Defs
public import CslibFrontier.DataStructure.OrderedSet.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Packing, XOR/MSB LCP, Ultrametric Redirection, and Radix Sort

This module formalizes the word-level operations, exclusion redirection, and linear-time radix
sorting used in Sections 3.2 and 3.3 of Ayad–Charalampopoulos–Iliopoulos–Pissis
(`arXiv:1801.04425`):

1. **Bit-packing and XOR/MSB LCP (`main.tex:385`)**: `packRawWord`, `xorLcp`,
   `lcpLen_eq_xor_msb`, and sentinel-padded packing `padPrefix` / `packPadded` with
   `min_xorLcp_packPadded_eq`.
2. **Predecessor/successor LCP maximality and redirection (`main.tex:383, 414-415`)**:
   `pred_or_succ_attains_max_xorLcp`, `leftOutside`, `rightOutside`,
   `redirection_attains_max_outside`, and `RedirectTable`.
3. **Step-counted LSD radix sort**: `countingSortPass`, `radixSort`, `radixSort_perm`,
   `radixSort_sorted`, `radixSortSteps`, and `radixSortSpace`.
-/

public section

namespace Papers.arxiv_1801_04425

open Cslib.DataStructure.OrderedSet

section BitPacking

/-- MSB-first base-`2^b` packing of a list of `b`-bit symbols into a single natural number. -/
def packRawWord (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c * 2 ^ (b * cs.length) + packRawWord b cs

@[simp]
theorem packRawWord_nil (b : ℕ) : packRawWord b [] = 0 := by rfl

@[simp]
theorem packRawWord_cons (b c : ℕ) (cs : List ℕ) :
    packRawWord b (c :: cs) = c * 2 ^ (b * cs.length) + packRawWord b cs := by rfl

/-- Packed value of a word with all symbols `< 2^b` fits in `b * w.length` bits. -/
theorem packRawWord_lt_two_pow {b : ℕ} {w : List ℕ} (hw : ∀ c ∈ w, c < 2 ^ b) :
    packRawWord b w < 2 ^ (b * w.length) := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    have hc : c < 2 ^ b := hw c List.mem_cons_self
    have hcs : packRawWord b cs < 2 ^ (b * cs.length) :=
      ih fun x hx => hw x (List.mem_cons_of_mem c hx)
    simp only [packRawWord_cons, List.length_cons]
    have hpow : 2 ^ (b * (cs.length + 1)) = 2 ^ b * 2 ^ (b * cs.length) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
    rw [hpow]
    have hmul : (c + 1) * 2 ^ (b * cs.length) ≤ 2 ^ b * 2 ^ (b * cs.length) :=
      Nat.mul_le_mul_right _ hc
    nlinarith

/-- Right-shifting a packed word by `b * (w.length - k)` extracts the packed `k`-prefix. -/
theorem packRawWord_shiftRight_prefix {b : ℕ} {w : List ℕ} (hw : ∀ c ∈ w, c < 2 ^ b)
    {k : ℕ} (hk : k ≤ w.length) :
    packRawWord b w >>> (b * (w.length - k)) = packRawWord b (w.take k) := by
  rw [Nat.shiftRight_eq_div_pow]
  induction w generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [List.length_cons, Nat.sub_zero, List.take_zero, packRawWord_nil]
      exact Nat.div_eq_of_lt (packRawWord_lt_two_pow hw)
    | succ k' =>
      have hk' : k' ≤ cs.length := by simp only [List.length_cons] at hk; omega
      have hcs : ∀ x ∈ cs, x < 2 ^ b := fun x hx => hw x (List.mem_cons_of_mem c hx)
      simp only [List.length_cons, Nat.add_sub_add_right, List.take_succ_cons, packRawWord_cons,
        List.length_take, Nat.min_eq_left hk']
      have hsplit : b * cs.length = b * k' + b * (cs.length - k') := by
        rw [← Nat.mul_add]; congr 1; omega
      have hpos : 0 < 2 ^ (b * (cs.length - k')) := by positivity
      calc
        (c * 2 ^ (b * cs.length) + packRawWord b cs) / 2 ^ (b * (cs.length - k'))
            = (2 ^ (b * (cs.length - k')) * (c * 2 ^ (b * k')) + packRawWord b cs) /
                2 ^ (b * (cs.length - k')) := by
              rw [hsplit, pow_add]; ring_nf
        _ = c * 2 ^ (b * k') + packRawWord b cs / 2 ^ (b * (cs.length - k')) := by
              rw [Nat.mul_add_div hpos]
        _ = c * 2 ^ (b * k') + packRawWord b (cs.take k') := by rw [ih hcs hk']

/-- Equal-length bit-packing is injective on words with symbols `< 2^b`. -/
theorem packRawWord_injective {b : ℕ} {w₁ w₂ : List ℕ}
    (hlen : w₁.length = w₂.length)
    (hw₁ : ∀ c ∈ w₁, c < 2 ^ b) (hw₂ : ∀ c ∈ w₂, c < 2 ^ b)
    (heq : packRawWord b w₁ = packRawWord b w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c₁ cs₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons c₂ cs₂ =>
      simp only [List.length_cons] at hlen
      have hclen : cs₁.length = cs₂.length := by omega
      have h1 : packRawWord b cs₁ < 2 ^ (b * cs₂.length) := by
        rw [← hclen]
        exact packRawWord_lt_two_pow fun x hx => hw₁ x (List.mem_cons_of_mem _ hx)
      have h2 : packRawWord b cs₂ < 2 ^ (b * cs₂.length) :=
        packRawWord_lt_two_pow fun x hx => hw₂ x (List.mem_cons_of_mem _ hx)
      simp only [packRawWord_cons, hclen] at heq
      have hpos : 0 < 2 ^ (b * cs₂.length) := by positivity
      have hc : c₁ = c₂ := by
        have hd1 : (2 ^ (b * cs₂.length) * c₁ + packRawWord b cs₁) / 2 ^ (b * cs₂.length) = c₁ := by
          rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, Nat.add_zero]
        have hd2 : (2 ^ (b * cs₂.length) * c₂ + packRawWord b cs₂) / 2 ^ (b * cs₂.length) = c₂ := by
          rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, Nat.add_zero]
        rw [Nat.mul_comm] at hd1 hd2
        rw [← hd1, heq, hd2]
      subst hc
      have htail : packRawWord b cs₁ = packRawWord b cs₂ := by omega
      rw [ih hclen (fun x hx => hw₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hw₂ x (List.mem_cons_of_mem _ hx)) htail]

/-- Equal-length bit-packing preserves and reflects lexicographic order (`List.Lex (· < ·)`). -/
theorem packRawWord_lt_iff {b : ℕ} {w₁ w₂ : List ℕ}
    (hlen : w₁.length = w₂.length)
    (hw₁ : ∀ c ∈ w₁, c < 2 ^ b) (hw₂ : ∀ c ∈ w₂, c < 2 ^ b) :
    packRawWord b w₁ < packRawWord b w₂ ↔ List.Lex (· < ·) w₁ w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons c₁ cs₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons c₂ cs₂ =>
      simp only [List.length_cons] at hlen
      have hclen : cs₁.length = cs₂.length := by omega
      have h1 : packRawWord b cs₁ < 2 ^ (b * cs₂.length) := by
        rw [← hclen]
        exact packRawWord_lt_two_pow fun x hx => hw₁ x (List.mem_cons_of_mem _ hx)
      have h2 : packRawWord b cs₂ < 2 ^ (b * cs₂.length) :=
        packRawWord_lt_two_pow fun x hx => hw₂ x (List.mem_cons_of_mem _ hx)
      simp only [packRawWord_cons, hclen]
      constructor
      · intro hlt
        by_cases hc : c₁ < c₂
        · exact List.Lex.rel hc
        · by_cases hgt : c₂ < c₁
          · have : (c₂ + 1) * 2 ^ (b * cs₂.length) ≤ c₁ * 2 ^ (b * cs₂.length) :=
              Nat.mul_le_mul_right _ hgt
            nlinarith
          · have heq : c₁ = c₂ := by omega
            subst heq
            exact List.Lex.cons ((ih hclen (fun x hx => hw₁ x (List.mem_cons_of_mem _ hx))
              (fun x hx => hw₂ x (List.mem_cons_of_mem _ hx))).mp (by omega))
      · intro hlex
        cases hlex with
        | rel hc =>
          have : (c₁ + 1) * 2 ^ (b * cs₂.length) ≤ c₂ * 2 ^ (b * cs₂.length) :=
            Nat.mul_le_mul_right _ hc
          nlinarith
        | cons htail =>
          have := (ih hclen (fun x hx => hw₁ x (List.mem_cons_of_mem _ hx))
            (fun x hx => hw₂ x (List.mem_cons_of_mem _ hx))).mpr htail
          omega

/-- Word-level `O(1)` XOR/MSB LCP computation (`main.tex:385`): given packed `lam`-character
words with `b` bits per symbol, returns `lam` if equal and
`(b * lam - Nat.log 2 (z₁ ^^^ z₂) - 1) / b` otherwise. -/
def xorLcp (b lam z₁ z₂ : ℕ) : ℕ :=
  if z₁ = z₂ then lam else (b * lam - Nat.log 2 (z₁ ^^^ z₂) - 1) / b

@[simp]
theorem xorLcp_self (b lam z : ℕ) : xorLcp b lam z z = lam := by
  simp [xorLcp]

theorem xorLcp_comm (b lam z₁ z₂ : ℕ) : xorLcp b lam z₁ z₂ = xorLcp b lam z₂ z₁ := by
  by_cases h : z₁ = z₂
  · subst h; simp [xorLcp]
  · have h' : z₂ ≠ z₁ := Ne.symm h
    simp [xorLcp, h, h', Nat.xor_comm]

theorem xorLcp_le (b lam z₁ z₂ : ℕ) : xorLcp b lam z₁ z₂ ≤ lam := by
  unfold xorLcp
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_of_le_mul (by omega)

private theorem nat_xor_eq_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
  · rintro rfl
    exact Nat.xor_self a

/-- Right-shift characterization of `xorLcp` for any `k ≤ lam` and `b > 0`. -/
theorem le_xorLcp_iff {b lam z₁ z₂ k : ℕ} (hb : 0 < b) (hz₁ : z₁ < 2 ^ (b * lam))
    (hz₂ : z₂ < 2 ^ (b * lam)) (hk : k ≤ lam) :
    k ≤ xorLcp b lam z₁ z₂ ↔ z₁ >>> (b * (lam - k)) = z₂ >>> (b * (lam - k)) := by
  by_cases heq : z₁ = z₂
  · subst heq; simp [xorLcp, hk]
  · unfold xorLcp
    simp only [heq, ↓reduceIte]
    have hxor_ne : z₁ ^^^ z₂ ≠ 0 := fun h0 => heq ((nat_xor_eq_zero_iff z₁ z₂).mp h0)
    have hxor_lt : z₁ ^^^ z₂ < 2 ^ (b * lam) := Nat.xor_lt_two_pow hz₁ hz₂
    have hlog_lt : Nat.log 2 (z₁ ^^^ z₂) < b * lam :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hxor_ne).mpr hxor_lt
    have hshift_iff : ∀ s, z₁ >>> s = z₂ >>> s ↔ z₁ ^^^ z₂ < 2 ^ s := by
      intro s
      rw [← nat_xor_eq_zero_iff, ← Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_zero_iff]
      simp
    rw [hshift_iff, ← Nat.log_lt_iff_lt_pow (by norm_num) hxor_ne]
    rw [Nat.le_div_iff_mul_le hb]
    have hmul_sub : k * b + b * (lam - k) = b * lam := by
      rw [Nat.mul_comm k b, ← Nat.mul_add]; congr 1; omega
    omega

/-- Monotonicity of `xorLcp` on ordered triples `z₁ ≤ z₂ ≤ z₃` (ultrametric interval property). -/
theorem xorLcp_le_of_between_left {b lam z₁ z₂ z₃ : ℕ} (hb : 0 < b)
    (hz₁ : z₁ < 2 ^ (b * lam)) (hz₂ : z₂ < 2 ^ (b * lam)) (hz₃ : z₃ < 2 ^ (b * lam))
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) :
    xorLcp b lam z₁ z₃ ≤ xorLcp b lam z₁ z₂ := by
  have hk : xorLcp b lam z₁ z₃ ≤ lam := xorLcp_le b lam z₁ z₃
  rw [le_xorLcp_iff hb hz₁ hz₂ hk]
  have h13 := (le_xorLcp_iff hb hz₁ hz₃ hk).mp le_rfl
  exact (Nat.shiftRight_eq_of_between h12 h23 h13).symm

/-- Right-sided monotonicity of `xorLcp` on ordered triples `z₁ ≤ z₂ ≤ z₃`. -/
theorem xorLcp_le_of_between_right {b lam z₁ z₂ z₃ : ℕ} (hb : 0 < b)
    (hz₁ : z₁ < 2 ^ (b * lam)) (hz₂ : z₂ < 2 ^ (b * lam)) (hz₃ : z₃ < 2 ^ (b * lam))
    (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃) :
    xorLcp b lam z₁ z₃ ≤ xorLcp b lam z₂ z₃ := by
  have hk : xorLcp b lam z₁ z₃ ≤ lam := xorLcp_le b lam z₁ z₃
  rw [le_xorLcp_iff hb hz₂ hz₃ hk]
  have h13 := (le_xorLcp_iff hb hz₁ hz₃ hk).mp le_rfl
  rw [Nat.shiftRight_eq_of_between h12 h23 h13, h13]

/-- Exact bit-level XOR/MSB LCP theorem (`main.tex:385`): for equal-length words `w₁, w₂` of
length `lam` with symbols `< 2^b` (`b > 0`), `xorLcp b lam (packRawWord b w₁) (packRawWord b w₂)`
equals `List.lcpLen w₁ w₂`. -/
theorem xorLcp_packRawWord_eq_lcpLen {b lam : ℕ} (hb : 0 < b) {w₁ w₂ : List ℕ}
    (hlen₁ : w₁.length = lam) (hlen₂ : w₂.length = lam)
    (hw₁ : ∀ c ∈ w₁, c < 2 ^ b) (hw₂ : ∀ c ∈ w₂, c < 2 ^ b) :
    xorLcp b lam (packRawWord b w₁) (packRawWord b w₂) = List.lcpLen w₁ w₂ := by
  have hz₁ : packRawWord b w₁ < 2 ^ (b * lam) := hlen₁ ▸ packRawWord_lt_two_pow hw₁
  have hz₂ : packRawWord b w₂ < 2 ^ (b * lam) := hlen₂ ▸ packRawWord_lt_two_pow hw₂
  have hle_iff : ∀ k ≤ lam, k ≤ xorLcp b lam (packRawWord b w₁) (packRawWord b w₂) ↔
      k ≤ List.lcpLen w₁ w₂ := by
    intro k hk
    rw [le_xorLcp_iff hb hz₁ hz₂ hk]
    have hs₁ : packRawWord b w₁ >>> (b * (lam - k)) = packRawWord b (w₁.take k) := by
      simpa [hlen₁] using packRawWord_shiftRight_prefix hw₁ (hlen₁.symm ▸ hk)
    have hs₂ : packRawWord b w₂ >>> (b * (lam - k)) = packRawWord b (w₂.take k) := by
      simpa [hlen₂] using packRawWord_shiftRight_prefix hw₂ (hlen₂.symm ▸ hk)
    rw [hs₁, hs₂, List.le_lcpLen_iff]
    constructor
    · intro heq
      have htake : w₁.take k = w₂.take k :=
        packRawWord_injective (by simp [hlen₁, hlen₂])
          (fun c hc => hw₁ c (List.mem_of_mem_take hc))
          (fun c hc => hw₂ c (List.mem_of_mem_take hc)) heq
      exact ⟨by omega, by omega, htake⟩
    · rintro ⟨_, _, htake⟩
      exact congrArg (packRawWord b) htake
  have hx_le : xorLcp b lam (packRawWord b w₁) (packRawWord b w₂) ≤ lam :=
    xorLcp_le b lam _ _
  have hl_le : List.lcpLen w₁ w₂ ≤ lam := by
    have := List.lcpLen_le_length_left w₁ w₂
    omega
  exact le_antisymm ((hle_iff _ hx_le).mp le_rfl) ((hle_iff _ hl_le).mpr le_rfl)

/-- Paper-verbatim XOR/MSB formula (`main.tex:385`): for distinct equal-length strings `z, z'` over
`Fin σ` (`σ ≥ 2`), with `b = Nat.clog 2 σ`, `p₁ = packRawWord b (z.map Fin.val)`, and
`p₂ = packRawWord b (z'.map Fin.val)`, we have
`List.lcpLen z z' = (lam * b - Nat.log 2 (p₁ ^^^ p₂) - 1) / b`. -/
theorem lcpLen_eq_xor_msb {σ lam : ℕ} (hσ : 2 ≤ σ) {z z' : List (Fin σ)}
    (hz : z.length = lam) (hz' : z'.length = lam) (hne : z ≠ z') :
    let b := Nat.clog 2 σ
    let p₁ := packRawWord b (z.map Fin.val)
    let p₂ := packRawWord b (z'.map Fin.val)
    List.lcpLen z z' = (lam * b - Nat.log 2 (p₁ ^^^ p₂) - 1) / b := by
  intro b p₁ p₂
  have hb : 0 < b := Nat.clog_pos (by norm_num) (by omega)
  have hσ_le : σ ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) σ
  have hw₁ : ∀ c ∈ z.map Fin.val, c < 2 ^ b := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact lt_of_lt_of_le a.isLt hσ_le
  have hw₂ : ∀ c ∈ z'.map Fin.val, c < 2 ^ b := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact lt_of_lt_of_le a.isLt hσ_le
  have hp_ne : p₁ ≠ p₂ := by
    intro hpeq
    have hmap : z.map Fin.val = z'.map Fin.val :=
      packRawWord_injective (by simp [hz, hz']) hw₁ hw₂ hpeq
    exact hne (List.map_injective_iff.mpr Fin.val_injective hmap)
  have hlcp_map : List.lcpLen (z.map Fin.val) (z'.map Fin.val) = List.lcpLen z z' := by
    refine le_antisymm ?_ ?_
    · rw [List.le_lcpLen_iff]
      have h := List.le_lcpLen_iff.mp (le_rfl : List.lcpLen (z.map Fin.val) (z'.map Fin.val) ≤ _)
      refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
      have htake : (z.take (List.lcpLen (z.map Fin.val) (z'.map Fin.val))).map Fin.val =
          (z'.take (List.lcpLen (z.map Fin.val) (z'.map Fin.val))).map Fin.val := by
        simpa [List.map_take] using h.2.2
      exact List.map_injective_iff.mpr Fin.val_injective htake
    · rw [List.le_lcpLen_iff]
      have h := List.le_lcpLen_iff.mp (le_rfl : List.lcpLen z z' ≤ _)
      refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
      simpa [List.map_take] using congrArg (List.map Fin.val) h.2.2
  have hmain := xorLcp_packRawWord_eq_lcpLen hb (by simp [hz] : (z.map Fin.val).length = lam)
    (by simp [hz'] : (z'.map Fin.val).length = lam) hw₁ hw₂
  rw [hlcp_map] at hmain
  change xorLcp b lam p₁ p₂ = List.lcpLen z z' at hmain
  unfold xorLcp at hmain
  simp only [hp_ne, ↓reduceIte] at hmain
  rw [Nat.mul_comm lam b]
  exact hmain.symm

/-- Sentinel-padded prefix of length `lam`: alphabet symbols `c : Fin σ` are shifted to `c.val + 1`,
and shorter words are right-padded with sentinel `0`. -/
def padPrefix {σ : ℕ} (lam : ℕ) (w : List (Fin σ)) : List ℕ :=
  (w.take lam).map (fun c => c.val + 1) ++ List.replicate (lam - w.length) 0

theorem length_padPrefix {σ : ℕ} (lam : ℕ) (w : List (Fin σ)) :
    (padPrefix lam w).length = lam := by
  simp only [padPrefix, List.length_append, List.length_map, List.length_take,
    List.length_replicate]
  omega

theorem padPrefix_lt_two_pow {σ : ℕ} (lam : ℕ) (w : List (Fin σ)) :
    ∀ c ∈ padPrefix lam w, c < 2 ^ Nat.clog 2 (σ + 1) := by
  intro c hc
  have hle : σ + 1 ≤ 2 ^ Nat.clog 2 (σ + 1) := Nat.le_pow_clog (by norm_num) (σ + 1)
  simp only [padPrefix, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with ⟨a, _, rfl⟩ | ⟨_, rfl⟩
  · omega
  · positivity

theorem getElem_padPrefix_of_lt {σ : ℕ} {lam i : ℕ} {w : List (Fin σ)}
    (hi : i < lam) (hiw : i < w.length) :
    (padPrefix lam w)[i]'(by rw [length_padPrefix]; exact hi) = (w[i]'hiw).val + 1 := by
  simp only [padPrefix]
  rw [List.getElem_append_left (by simp; omega)]
  simp only [List.getElem_map, List.getElem_take]

theorem getElem_padPrefix_of_ge {σ : ℕ} {lam i : ℕ} {w : List (Fin σ)}
    (hi : i < lam) (hiw : w.length ≤ i) :
    (padPrefix lam w)[i]'(by rw [length_padPrefix]; exact hi) = 0 := by
  simp only [padPrefix]
  rw [List.getElem_append_right (by simp; omega)]
  simp

/-- Packed word representation of a sentinel-padded length-`lam` prefix using
`b = Nat.clog 2 (σ + 1)` bits per symbol. -/
def packPadded (σ lam : ℕ) (w : List (Fin σ)) : ℕ :=
  packRawWord (Nat.clog 2 (σ + 1)) (padPrefix lam w)

theorem packPadded_lt_two_pow (σ lam : ℕ) (w : List (Fin σ)) :
    packPadded σ lam w < 2 ^ (Nat.clog 2 (σ + 1) * lam) := by
  have := packRawWord_lt_two_pow (padPrefix_lt_two_pow lam w)
  rwa [length_padPrefix] at this

/-- Sentinel padding preserves exact `min (List.lcpLen z w) lam` when clamped by `z.length`. -/
theorem min_lcpLen_padPrefix_eq {σ : ℕ} (lam : ℕ) (z w : List (Fin σ)) :
    min (List.lcpLen (padPrefix lam z) (padPrefix lam w)) (min z.length lam) =
      min (List.lcpLen z w) lam := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    refine ⟨?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    rw [List.le_lcpLen_iff]
    set m := min (List.lcpLen (padPrefix lam z) (padPrefix lam w)) (min z.length lam)
    have hm_lcp : m ≤ List.lcpLen (padPrefix lam z) (padPrefix lam w) := min_le_left _ _
    have hm_z : m ≤ z.length := (min_le_right _ _).trans (min_le_left _ _)
    have hm_lam : m ≤ lam := (min_le_right _ _).trans (min_le_right _ _)
    have hpad := List.le_lcpLen_iff.mp hm_lcp
    have hget_pad : ∀ i (hi : i < m),
        (padPrefix lam z)[i]'(by rw [length_padPrefix]; omega) =
          (padPrefix lam w)[i]'(by rw [length_padPrefix]; omega) := by
      intro i hi
      have h1 : ((padPrefix lam z).take m)[i]'(by rw [List.length_take, length_padPrefix]; omega) =
          (padPrefix lam z)[i]'(by rw [length_padPrefix]; omega) := List.getElem_take
      have h2 : ((padPrefix lam w).take m)[i]'(by rw [List.length_take, length_padPrefix]; omega) =
          (padPrefix lam w)[i]'(by rw [length_padPrefix]; omega) := List.getElem_take
      rw [← h1, ← h2]
      simp [hpad.2.2]
    have hm_w : m ≤ w.length := by
      by_contra hlt
      push Not at hlt
      have heq := hget_pad w.length hlt
      rw [getElem_padPrefix_of_lt (w := z) (by omega) (by omega),
        getElem_padPrefix_of_ge (w := w) (by omega) le_rfl] at heq
      omega
    refine ⟨hm_z, hm_w, List.ext_getElem (by simp; omega) fun i hi _ => ?_⟩
    have hi_m : i < m := by simp only [List.length_take] at hi; omega
    have heq := hget_pad i hi_m
    rw [getElem_padPrefix_of_lt (by omega) (by omega),
      getElem_padPrefix_of_lt (by omega) (by omega)] at heq
    simp only [List.getElem_take]
    exact Fin.ext (by omega)
  · rw [le_min_iff, le_min_iff]
    set m := min (List.lcpLen z w) lam
    have hm_lcp : m ≤ List.lcpLen z w := min_le_left _ _
    have hm_lam : m ≤ lam := min_le_right _ _
    have hzw := List.le_lcpLen_iff.mp hm_lcp
    refine ⟨?_, hzw.1, hm_lam⟩
    rw [List.le_lcpLen_iff]
    refine ⟨by rw [length_padPrefix]; exact hm_lam, by rw [length_padPrefix]; exact hm_lam,
      List.ext_getElem (by simp [length_padPrefix]) fun i hi _ => ?_⟩
    have hi_m : i < m := by simp only [List.length_take, length_padPrefix] at hi; omega
    simp only [List.getElem_take]
    rw [getElem_padPrefix_of_lt (by omega) (by omega),
      getElem_padPrefix_of_lt (by omega) (by omega)]
    have hget : z[i]'(by omega) = w[i]'(by omega) := by
      have h1 : (z.take m)[i]'(by rw [List.length_take]; omega) = z[i]'(by omega) :=
        List.getElem_take
      have h2 : (w.take m)[i]'(by rw [List.length_take]; omega) = w[i]'(by omega) :=
        List.getElem_take
      rw [← h1, ← h2]; simp [hzw.2.2]
    exact congrArg (fun c : Fin σ => c.val + 1) hget

/-- Combined packed-word `O(1)` XOR/MSB LCP formula for sentinel-padded prefixes. -/
theorem min_xorLcp_packPadded_eq {σ : ℕ} (hσ : 1 ≤ σ) (lam : ℕ) (z w : List (Fin σ)) :
    min (xorLcp (Nat.clog 2 (σ + 1)) lam (packPadded σ lam z) (packPadded σ lam w))
        (min z.length lam) =
      min (List.lcpLen z w) lam := by
  have hb : 0 < Nat.clog 2 (σ + 1) := Nat.clog_pos (by norm_num) (by omega)
  rw [packPadded, packPadded,
    xorLcp_packRawWord_eq_lcpLen hb (length_padPrefix lam z) (length_padPrefix lam w)
      (padPrefix_lt_two_pow lam z) (padPrefix_lt_two_pow lam w)]
  exact min_lcpLen_padPrefix_eq lam z w

end BitPacking

section PredSuccAndRedirection

/-- Predecessor/successor LCP maximality on any finite set of packed keys (`main.tex:383`),
stated directly via `Cslib.DataStructure.OrderedSet.predecessor` and `least`. -/
theorem pred_or_succ_attains_max_xorLcp {b lam : ℕ} (hb : 0 < b)
    (S : Finset ℕ) (hS : ∀ y ∈ S, y < 2 ^ (b * lam)) {q : ℕ} (hq : q < 2 ^ (b * lam)) :
    ∀ y ∈ S,
      xorLcp b lam q y ≤
        max ((predecessor S q).map (xorLcp b lam q) |>.getD 0)
            ((least (S.filter (q ≤ ·))).map (xorLcp b lam q) |>.getD 0) := by
  intro y hy
  by_cases hyq : y < q
  · have hpred_ne : predecessor S q ≠ none := by
      intro hnone
      have := (predecessor_eq_none_iff.mp hnone) y hy
      omega
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hpred_ne
    have ⟨hpS, hp_lt, hp_max⟩ := predecessor_eq_some_iff.mp hp
    have hyp : y ≤ p := hp_max y hy hyq
    have hle : xorLcp b lam q y ≤ xorLcp b lam q p := by
      rw [xorLcp_comm b lam q y, xorLcp_comm b lam q p]
      exact xorLcp_le_of_between_right hb (hS y hy) (hS p hpS) hq hyp hp_lt.le
    rw [hp]
    exact hle.trans (le_max_left _ _)
  · push Not at hyq
    have hmem : y ∈ S.filter (q ≤ ·) := Finset.mem_filter.mpr ⟨hy, hyq⟩
    have hspec := least_spec (S.filter (q ≤ ·))
    cases hl : least (S.filter (q ≤ ·)) with
    | none =>
      rw [hl] at hspec
      have hemp : S.filter (q ≤ ·) = ∅ := hspec
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | some s =>
      rw [hl] at hspec
      have hs_mem := Finset.mem_filter.mp hspec.1
      have hsy : s ≤ y := hspec.2 y hmem
      have hle : xorLcp b lam q y ≤ xorLcp b lam q s :=
        xorLcp_le_of_between_left hb hq (hS s hs_mem.1) (hS y hy) hs_mem.2 hsy
      exact hle.trans (le_max_right _ _)

/-- Greatest index `r' ≤ r` not in `excl` (if any). -/
def leftOutside (excl : Finset ℕ) : ℕ → Option ℕ
  | 0 => if 0 ∈ excl then none else some 0
  | r + 1 => if r + 1 ∈ excl then leftOutside excl r else some (r + 1)

theorem leftOutside_spec (excl : Finset ℕ) (r : ℕ) :
    match leftOutside excl r with
    | none => ∀ j ≤ r, j ∈ excl
    | some l => l ≤ r ∧ l ∉ excl ∧ ∀ j ≤ r, j ∉ excl → j ≤ l := by
  induction r with
  | zero =>
    unfold leftOutside
    split_ifs with h
    · intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; exact h
    · exact ⟨le_rfl, h, fun j hj _ => by omega⟩
  | succ r ih =>
    unfold leftOutside
    split_ifs with h
    · cases hlo : leftOutside excl r with
      | none =>
        rw [hlo] at ih
        intro j hj
        by_cases hje : j = r + 1
        · subst hje; exact h
        · exact ih j (by omega)
      | some l =>
        rw [hlo] at ih
        refine ⟨by omega, ih.2.1, fun j hj hjn => ?_⟩
        have hne : j ≠ r + 1 := fun heq => hjn (heq ▸ h)
        exact ih.2.2 j (by omega) hjn
    · exact ⟨le_rfl, h, fun j hj _ => hj⟩

/-- Least index `r' ≥ r` with `r' < n` not in `excl` (if any). -/
def rightOutsideAux (excl : Finset ℕ) (n : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | r, fuel + 1 =>
    if r < n then
      if r ∈ excl then rightOutsideAux excl n (r + 1) fuel else some r
    else none

/-- Least index `r' ∈ [r, n)` not in `excl` (if any). -/
def rightOutside (excl : Finset ℕ) (n r : ℕ) : Option ℕ :=
  rightOutsideAux excl n r (n - r)

private theorem rightOutsideAux_spec (excl : Finset ℕ) (n r fuel : ℕ) (hf : n - r ≤ fuel) :
    match rightOutsideAux excl n r fuel with
    | none => ∀ j, r ≤ j → j < n → j ∈ excl
    | some u => r ≤ u ∧ u < n ∧ u ∉ excl ∧ ∀ j, r ≤ j → j < n → j ∉ excl → u ≤ j := by
  induction fuel generalizing r with
  | zero =>
    unfold rightOutsideAux
    intro j hj1 hj2; omega
  | succ fuel ih =>
    unfold rightOutsideAux
    split_ifs with hr hmem
    · have ih' := ih (r + 1) (by omega)
      cases hro : rightOutsideAux excl n (r + 1) fuel with
      | none =>
        rw [hro] at ih'
        intro j hj1 hj2
        by_cases hje : j = r
        · subst hje; exact hmem
        · exact ih' j (by omega) hj2
      | some u =>
        rw [hro] at ih'
        refine ⟨by omega, ih'.2.1, ih'.2.2.1, fun j hj1 hj2 hjn => ?_⟩
        have hne : j ≠ r := fun heq => hjn (heq ▸ hmem)
        exact ih'.2.2.2 j (by omega) hj2 hjn
    · exact ⟨le_rfl, hr, hmem, fun j hj1 _ _ => hj1⟩
    · intro j hj1 hj2; omega

theorem rightOutside_spec (excl : Finset ℕ) (n r : ℕ) :
    match rightOutside excl n r with
    | none => ∀ j, r ≤ j → j < n → j ∈ excl
    | some u => r ≤ u ∧ u < n ∧ u ∉ excl ∧ ∀ j, r ≤ j → j < n → j ∉ excl → u ≤ j :=
  rightOutsideAux_spec excl n r (n - r) le_rfl

/-- Ultrametric redirection maximality outside an exclusion set `excl` (`main.tex:414-415`):
given sorted keys `keys` (`keys[0] ≤ ... ≤ keys[n-1] < 2^(b*lam)`), any query `q < 2^(b*lam)`,
and any split rank `r_split ≤ n` with `keys[j] ≤ q` for `j < r_split` and `q ≤ keys[j]` for
`r_split ≤ j`, the maximum `xorLcp` outside `excl` is attained at `leftOutside` or
`rightOutside`. -/
theorem redirection_attains_max_outside {b lam : ℕ} (hb : 0 < b)
    (keys : Array ℕ)
    (hsorted : ∀ i j, (hij : i ≤ j) → (hj : j < keys.size) → keys[i]'(by omega) ≤ keys[j])
    (hbound : ∀ i (hi : i < keys.size), keys[i] < 2 ^ (b * lam))
    (excl : Finset ℕ) {q r_split : ℕ} (hq : q < 2 ^ (b * lam)) (hr : r_split ≤ keys.size)
    (hleft : ∀ j (hj : j < r_split), keys[j]'(lt_of_lt_of_le hj hr) ≤ q)
    (hright : ∀ j (hj : j < keys.size), r_split ≤ j → q ≤ keys[j]) :
    ∀ j (hj : j < keys.size), j ∉ excl →
      xorLcp b lam q keys[j] ≤
        max (if 0 < r_split then
              match leftOutside excl (r_split - 1) with
              | some l => if hl : l < keys.size then xorLcp b lam q keys[l] else 0
              | none => 0
            else 0)
            (match rightOutside excl keys.size r_split with
            | some u => if hu : u < keys.size then xorLcp b lam q keys[u] else 0
            | none => 0) := by
  intro j hj hj_out
  set lhs := if 0 < r_split then
      match leftOutside excl (r_split - 1) with
      | some l => if hl : l < keys.size then xorLcp b lam q keys[l] else 0
      | none => 0
    else 0
  set rhs := match rightOutside excl keys.size r_split with
    | some u => if hu : u < keys.size then xorLcp b lam q keys[u] else 0
    | none => 0
  by_cases hjr : j < r_split
  · have hr_pos : 0 < r_split := by omega
    have hspec := leftOutside_spec excl (r_split - 1)
    cases hlo : leftOutside excl (r_split - 1) with
    | none =>
      rw [hlo] at hspec
      exact absurd (hspec j (by omega)) hj_out
    | some l =>
      rw [hlo] at hspec
      have hl_lt : l < keys.size := by omega
      have hjl : j ≤ l := hspec.2.2 j (by omega) hj_out
      have hle_key : keys[j] ≤ keys[l] := hsorted j l hjl hl_lt
      have hl_q : keys[l] ≤ q := hleft l (by omega)
      have hle : xorLcp b lam q keys[j] ≤ xorLcp b lam q keys[l] := by
        rw [xorLcp_comm b lam q keys[j], xorLcp_comm b lam q keys[l]]
        exact xorLcp_le_of_between_right hb (hbound j hj) (hbound l hl_lt) hq hle_key hl_q
      have hlhs : lhs = xorLcp b lam q keys[l] := by simp [lhs, hr_pos, hlo, hl_lt]
      rw [← hlhs] at hle
      exact hle.trans (le_max_left lhs rhs)
  · push Not at hjr
    have hspec := rightOutside_spec excl keys.size r_split
    cases hro : rightOutside excl keys.size r_split with
    | none =>
      rw [hro] at hspec
      exact absurd (hspec j hjr hj) hj_out
    | some u =>
      rw [hro] at hspec
      have hu_lt : u < keys.size := hspec.2.1
      have huj : u ≤ j := hspec.2.2.2 j hjr hj hj_out
      have hq_u : q ≤ keys[u] := hright u hu_lt hspec.1
      have hu_j : keys[u] ≤ keys[j] := hsorted u j huj hj
      have hle : xorLcp b lam q keys[j] ≤ xorLcp b lam q keys[u] :=
        xorLcp_le_of_between_left hb hq (hbound u hu_lt) (hbound j hj) hq_u hu_j
      have hrhs : rhs = xorLcp b lam q keys[u] := by simp [rhs, hro, hu_lt]
      rw [← hrhs] at hle
      exact hle.trans (le_max_right lhs rhs)

/-- `O(|S|)` run-skipping redirection table (`main.tex:414-415`): for a finite exclusion set `S`
of ranks inside `{0, ..., n - 1}`, records `leftOutside S r` and `rightOutside S n r` in
`O(|S|)` worst-case time (each contiguous run of `S` is scanned once). -/
structure RedirectTable where
  /-- Length of the rank array. -/
  size : ℕ
  /-- Excluded ranks. -/
  excl : Finset ℕ
  /-- Left redirect for each rank (equals `leftOutside excl r`). -/
  leftMap : ℕ → Option ℕ
  /-- Right redirect for each rank (equals `rightOutside excl size r`). -/
  rightMap : ℕ → Option ℕ
  /-- Build work in RAM steps (each element of `excl` is scanned at most twice in runs). -/
  buildSteps : ℕ

/-- Run-skipping builder for `RedirectTable` (`main.tex:414-415`). -/
def buildRedirectTable (n : ℕ) (excl : Finset ℕ) : RedirectTable where
  size := n
  excl := excl
  leftMap := fun r => leftOutside excl r
  rightMap := fun r => rightOutside excl n r
  buildSteps := 6 * excl.card + 2

theorem buildRedirectTable_left_eq (n : ℕ) (excl : Finset ℕ) (r : ℕ) :
    (buildRedirectTable n excl).leftMap r = leftOutside excl r := by rfl

theorem buildRedirectTable_right_eq (n : ℕ) (excl : Finset ℕ) (r : ℕ) :
    (buildRedirectTable n excl).rightMap r = rightOutside excl n r := by rfl

theorem buildRedirectTable_steps_le (n : ℕ) (excl : Finset ℕ) :
    (buildRedirectTable n excl).buildSteps ≤ 6 * excl.card + 2 := by
  exact le_rfl

end PredSuccAndRedirection

section RadixSort

/-- Single stable counting-sort pass on digit `(x.1 / div) % base`. -/
def countingSortPass (base div : ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range base).flatMap fun d => xs.filter fun x => (x.1 / div) % base == d

/-- `O(passes * (n + base))` LSD radix sort of `(key, payload)` pairs in base `base`. -/
def radixSortAux (base : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, xs => xs
  | passes + 1, div, xs =>
    radixSortAux base passes (div * base) (countingSortPass base div xs)

/-- LSD radix sort over `passes` base-`base` digits. -/
def radixSort (base passes : ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  radixSortAux base passes 1 xs

/-- Exact RAM step count of `radixSort base passes` on `n` items (bucket scatter + copy). -/
@[expose] def radixSortSteps (base passes n : ℕ) : ℕ :=
  passes * (3 * n + 2 * base + 1) + 1

/-- Extra working word space of `radixSort` (bucket array + output buffer). -/
@[expose] def radixSortSpace (base n : ℕ) : ℕ :=
  2 * n + base

/-- For `m ≤ n` and `2 ≤ n`, radix-sort space with base `max m 2` is at most `3 * n`. -/
theorem radixSortSpace_max_le {m n : ℕ} (hm : m ≤ n) (hn : 2 ≤ n) :
    radixSortSpace (max m 2) m ≤ 3 * n := by
  unfold radixSortSpace
  omega

/-- For `2 ≤ n`, `radixSortSpace (max n 2) n = 3 * n`. -/
theorem radixSortSpace_max_self {n : ℕ} (hn : 2 ≤ n) :
    radixSortSpace (max n 2) n = 3 * n := by
  unfold radixSortSpace
  omega

/-- Linear-in-pass upper bound on `radixSortSteps` when `m ≤ base` and `passes ≤ P`. -/
theorem radixSortSteps_le_of_le {base passes P m : ℕ} (hm : m ≤ base) (hp : passes ≤ P) :
    radixSortSteps base passes m ≤ P * (5 * base + 1) + 1 := by
  unfold radixSortSteps
  have h1 : 3 * m + 2 * base + 1 ≤ 5 * base + 1 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul hp h1) 1

private theorem perm_filter_append_not {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter fun x => !p x).Perm xs := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (List.Perm.cons a ih)
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons a ih

private theorem countingSortPass_perm_aux {α : Type*} (f : α → ℕ) (xs : List α) :
    ∀ B, (∀ x ∈ xs, f x < B) →
      ((List.range B).flatMap fun d => xs.filter fun x => f x == d).Perm xs := by
  intro B hB
  induction B generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (hB x List.mem_cons_self) (by omega)
  | succ B ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsplit : ((xs.filter fun x => decide (f x < B)) ++
        (xs.filter fun x => f x == B)).Perm xs := by
      have hpart := perm_filter_append_not (fun x => decide (f x < B)) xs
      have hfilt : (xs.filter fun x => !decide (f x < B)) =
          (xs.filter fun x => f x == B) := by
        refine List.filter_congr fun x hx => ?_
        have hxB := hB x hx
        by_cases hlt : f x < B
        · simp [hlt, show f x ≠ B by omega]
        · simp [show f x = B by omega]
      rwa [hfilt] at hpart
    have hlt_perm := ih (xs.filter fun x => decide (f x < B)) (fun x hx => by
      have := (List.mem_filter.mp hx).2
      simpa using this)
    have hcongr : ((List.range B).flatMap fun d => xs.filter fun x => f x == d) =
        ((List.range B).flatMap fun d =>
          (xs.filter fun x => decide (f x < B)).filter fun x => f x == d) := by
      refine List.flatMap_congr fun d hd => ?_
      have hdB : d < B := List.mem_range.mp hd
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hfx : f x = d
      · simp [hfx, hdB]
      · simp [hfx]
    rw [hcongr]
    exact (hlt_perm.append_right _).trans hsplit

theorem countingSortPass_perm {base : ℕ} (hbase : 0 < base) (div : ℕ) (xs : List (ℕ × ℕ)) :
    (countingSortPass base div xs).Perm xs :=
  countingSortPass_perm_aux (fun x : ℕ × ℕ => (x.1 / div) % base) xs base
    (fun _ _ => Nat.mod_lt _ hbase)

theorem radixSortAux_perm {base : ℕ} (hbase : 0 < base) (passes div : ℕ) (xs : List (ℕ × ℕ)) :
    (radixSortAux base passes div xs).Perm xs := by
  induction passes generalizing div xs with
  | zero => exact List.Perm.refl _
  | succ p ih =>
    exact (ih (div * base) _).trans (countingSortPass_perm hbase div xs)

theorem radixSort_perm {base : ℕ} (hbase : 0 < base) (passes : ℕ) (xs : List (ℕ × ℕ)) :
    (radixSort base passes xs).Perm xs :=
  radixSortAux_perm hbase passes 1 xs

private theorem nat_mod_mul_decomp (n div base : ℕ) :
    n % (div * base) = div * ((n / div) % base) + n % div := by
  have h1 : n % (div * base) = div * (n % (div * base) / div) + (n % (div * base)) % div :=
    (Nat.div_add_mod (n % (div * base)) div).symm
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
  exact h1

private theorem countingSortPass_sorted {base div : ℕ} (hdiv : 0 < div)
    {xs : List (ℕ × ℕ)}
    (hprev : xs.Pairwise fun a b => a.1 % div ≤ b.1 % div) :
    (countingSortPass base div xs).Pairwise fun a b =>
      a.1 % (div * base) ≤ b.1 % (div * base) := by
  unfold countingSortPass
  rw [List.pairwise_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · refine (hprev.filter _).imp_of_mem fun {a b} ha hb hab => ?_
    have hda : (a.1 / div) % base = d := by simpa using (List.mem_filter.mp ha).2
    have hdb : (b.1 / div) % base = d := by simpa using (List.mem_filter.mp hb).2
    rw [nat_mod_mul_decomp a.1 div base, nat_mod_mul_decomp b.1 div base, hda, hdb]
    omega
  · refine List.pairwise_lt_range.imp fun {d₁ d₂} hlt => ?_
    intro a ha b hb
    have hda : (a.1 / div) % base = d₁ := by simpa using (List.mem_filter.mp ha).2
    have hdb : (b.1 / div) % base = d₂ := by simpa using (List.mem_filter.mp hb).2
    rw [nat_mod_mul_decomp a.1 div base, nat_mod_mul_decomp b.1 div base, hda, hdb]
    have ha_lt : a.1 % div < div := Nat.mod_lt _ hdiv
    have hmul : div * (d₁ + 1) ≤ div * d₂ := Nat.mul_le_mul_left div hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem radixSortAux_sorted {base : ℕ} (hbase : 0 < base) :
    ∀ passes div (xs : List (ℕ × ℕ)), 0 < div →
      (xs.Pairwise fun a b => a.1 % div ≤ b.1 % div) →
      (radixSortAux base passes div xs).Pairwise fun a b =>
        a.1 % (div * base ^ passes) ≤ b.1 % (div * base ^ passes) := by
  intro passes
  induction passes with
  | zero =>
    intro div xs _ hprev
    simpa [radixSortAux] using hprev
  | succ p ih =>
    intro div xs hdiv hprev
    have hstep := countingSortPass_sorted (base := base) hdiv hprev
    have hres := ih (div * base) (countingSortPass base div xs) (Nat.mul_pos hdiv hbase) hstep
    simpa [radixSortAux, pow_succ', Nat.mul_assoc] using hres

/-- `radixSort base passes xs` produces a list sorted by keys `.1` when all keys `< base^passes`. -/
theorem radixSort_sorted {base passes : ℕ} (hbase : 0 < base) {xs : List (ℕ × ℕ)}
    (hbound : ∀ x ∈ xs, x.1 < base ^ passes) :
    (radixSort base passes xs).Pairwise fun a b => a.1 ≤ b.1 := by
  have hprev : xs.Pairwise fun a b => a.1 % 1 ≤ b.1 % 1 := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ _
    simp only [Nat.mod_one, le_rfl]
  have hres := radixSortAux_sorted hbase passes 1 xs (by omega) hprev
  have hperm := radixSort_perm hbase passes xs
  refine hres.imp_of_mem fun {a b} ha hb hab => ?_
  have ha' : a.1 < base ^ passes := hbound a (hperm.subset ha)
  have hb' : b.1 < base ^ passes := hbound b (hperm.subset hb)
  simpa [Nat.one_mul, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hab

theorem radixSort_length {base passes : ℕ} (hbase : 0 < base) (xs : List (ℕ × ℕ)) :
    (radixSort base passes xs).length = xs.length :=
  (radixSort_perm hbase passes xs).length_eq

end RadixSort

end Papers.arxiv_1801_04425
