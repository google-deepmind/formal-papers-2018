module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Dragomir Z. Djokovic, Ilias
   Kotsireas, Vijay Ganesh, "A SAT+CAS Approach to Finding Good Matrices: New Examples and
   Counterexamples", arXiv:1811.05094v1 (2018-11-13), https://arxiv.org/abs/1811.05094v1, DOI:
   https://doi.org/10.1609/aaai.v33i01.33011435. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_05094.PosIndicator

/-!
# Entry-Product Theorem and Parity Constraints for Good Matrices

This module formalizes the logarithmic parity homomorphism `{±1} → ℤ/2ℤ`, the entry-product
theorem for defining rows of circulant good matrices of odd order, and the parity constraints
from Section 2.2 and the Appendix of Bright, Đoković, Kotsireas, and Ganesh (`arXiv:1811.05094v1`).

## Main declarations

1. **Sign-to-parity homomorphism and group isomorphisms**:
   - `barZMod2`: `x ↦ (((1 - x) / 2 : ℤ) : ZMod 2)` sending `1 ↦ 0` and `-1 ↦ 1`, with
     `barZMod2_mul`, `barZMod2_neg`, and `barZMod2_eq_iff`.
   - `unitaryIntMulEquivZMod2` and `unitsZMod4MulEquivZMod2`: explicit group isomorphisms
     `unitary ℤ ≃* Multiplicative (ZMod 2)` and `(ZMod 4)ˣ ≃* Multiplicative (ZMod 2)`.
2. **Entry-product theorem for good defining rows**:
   - `IsGoodDefiningRows.entry_product_eq` and `IsGoodDefiningRows.entry_product_fin_eq`: for odd
     `n` and `1 ≤ k < n` (or nonzero `k : Fin n`), `a_k b_k c_k d_k = -a_{2k mod n} b_0 c_0 d_0`.
3. **Parity corollaries and exact `n = 3m` evaluation**:
   - `IsGoodDefiningRows.barZMod2_sum_eq_one` and `IsGoodDefiningRows.barZMod2_sum_mod_eq_one`:
     under `b_0 = c_0 = d_0 = 1`, `barZMod2 a_k + barZMod2 a_{2k mod n} + barZMod2 b_k +
     barZMod2 c_k + barZMod2 d_k = 1` in `ZMod 2` for `1 ≤ k < n`.
   - `IsGoodDefiningRows.mul_third_eq_one`, `IsGoodDefiningRows.barZMod2_sum_third_eq_zero`, and
     `IsGoodDefiningRows.barZMod2_sum_third_ne_one`: exact evaluation `b_m c_m d_m = 1` and
     `barZMod2 b_m + barZMod2 c_m + barZMod2 d_m = 0 ≠ 1` whenever `n = 3 * m` is odd.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Section 2 and Appendix:
  - Lines 385–388 and 1041–1067, Theorem 7:
    `IsGoodDefiningRows.entry_product_eq`, `IsGoodDefiningRows.entry_product_fin_eq`.
  - Lines 390–391 and 1069–1070 (`\bar{x} := (1 - x) / 2` and `ℤ_4^* = {±1} ≅ ℤ_2`):
    `barZMod2`, `barZMod2_mul`, `unitaryIntMulEquivZMod2`, `unitsZMod4MulEquivZMod2`.
  - Lines 394–401 and 1073–1088, Corollary 8:
    `IsGoodDefiningRows.barZMod2_sum_eq_one`, `IsGoodDefiningRows.barZMod2_sum_mod_eq_one`,
    `IsGoodDefiningRows.mul_third_eq_one`, `IsGoodDefiningRows.barZMod2_sum_third_eq_zero`,
    `IsGoodDefiningRows.barZMod2_sum_third_ne_one`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Note 1) for the `n = 3m` clause of Corollary 8
(`good.tex` lines 400 and 1079–1087): under odd `n = 3m` and `b_0 = c_0 = d_0 = 1`, `a_{2m} = -a_m`
gives `\bar{a}_{2m} = 1 + \bar{a}_m` in `ℤ_2`, yielding `\bar{b}_m + \bar{c}_m + \bar{d}_m = 0`
(`b_m c_m d_m = 1`). This module proves `IsGoodDefiningRows.barZMod2_sum_third_eq_zero`,
`IsGoodDefiningRows.mul_third_eq_one`, and `IsGoodDefiningRows.barZMod2_sum_third_ne_one`.
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix
open scoped BigOperators

/-! ### Logarithmic parity map `barZMod2` and group isomorphisms with `ZMod 2` -/

section BarZMod2

/-- The parity map `x ↦ (((1 - x) / 2 : ℤ) : ZMod 2)` sending `1 ↦ 0` and `-1 ↦ 1`. -/
@[expose] def barZMod2 (x : ℤ) : ZMod 2 :=
  (((1 - x) / 2 : ℤ) : ZMod 2)

theorem barZMod2_def (x : ℤ) :
    barZMod2 x = (((1 - x) / 2 : ℤ) : ZMod 2) := rfl

@[simp, grind =]
theorem barZMod2_one : barZMod2 1 = 0 := by decide

@[simp, grind =]
theorem barZMod2_neg_one : barZMod2 (-1) = 1 := by decide

/-- On `{1, -1}`, `barZMod2` converts integer multiplication into addition in `ZMod 2`. -/
theorem barZMod2_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    barZMod2 (x * y) = barZMod2 x + barZMod2 y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- On `{1, -1}`, negating the input adds `1` to `barZMod2` in `ZMod 2`. -/
theorem barZMod2_neg {x : ℤ} (hx : x = 1 ∨ x = -1) :
    barZMod2 (-x) = 1 + barZMod2 x := by
  rcases hx with rfl | rfl <;> decide

/-- On `{1, -1}`, `barZMod2` is injective. -/
theorem barZMod2_eq_iff {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    barZMod2 x = barZMod2 y ↔ x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- For any `{±1}`-value `x`, `(((x + 1) / 2 : ℤ) : ZMod 2) + barZMod2 x = 1` in `ZMod 2`. -/
theorem barZMod2_add_cast_half_add_one {x : ℤ} (hx : x = 1 ∨ x = -1) :
    (((x + 1) / 2 : ℤ) : ZMod 2) + barZMod2 x = 1 := by
  rcases hx with rfl | rfl <;> decide

/-- Explicit multiplicative group isomorphism `unitary ℤ ≃* Multiplicative (ZMod 2)` induced by
`x ↦ (1 - x) / 2`. -/
def unitaryIntMulEquivZMod2 : unitary ℤ ≃* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (barZMod2 u.1)
  invFun z := ⟨if z.toAdd = 0 then 1 else -1, by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    split_ifs <;> simp⟩
  left_inv u := by
    ext
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp u.2 with h1 | h1 <;> simp [h1]
  right_inv z := by
    have hstep : ∀ b : ZMod 2,
        Multiplicative.ofAdd (barZMod2 (if b = 0 then 1 else -1)) = Multiplicative.ofAdd b := by
      decide
    simpa only [ofAdd_toAdd] using hstep z.toAdd
  map_mul' u v := by
    have hu := Unitary.mem_iff_eq_one_or_eq_neg_one.mp u.2
    have hv := Unitary.mem_iff_eq_one_or_eq_neg_one.mp v.2
    change Multiplicative.ofAdd (barZMod2 (u.1 * v.1)) =
      Multiplicative.ofAdd (barZMod2 u.1) * Multiplicative.ofAdd (barZMod2 v.1)
    rw [barZMod2_mul hu hv, ofAdd_add]

@[simp, grind =]
theorem unitaryIntMulEquivZMod2_apply (u : unitary ℤ) :
    (unitaryIntMulEquivZMod2 u).toAdd = barZMod2 u.1 := by rfl

@[simp, grind =]
theorem unitaryIntMulEquivZMod2_symm_apply (z : Multiplicative (ZMod 2)) :
    (unitaryIntMulEquivZMod2.symm z : ℤ) = if z.toAdd = 0 then 1 else -1 := by rfl

/-- Explicit multiplicative group isomorphism `(ZMod 4)ˣ ≃* Multiplicative (ZMod 2)` realizing
`ℤ_4^* = {±1} ≅ ℤ_2`. -/
def unitsZMod4MulEquivZMod2 : (ZMod 4)ˣ ≃* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if (u : ZMod 4) = 1 then 0 else 1)
  invFun z := if z.toAdd = 0 then 1 else -1
  left_inv u := by
    fin_cases u <;> decide
  right_inv z := by
    have hstep : ∀ b : ZMod 2,
        Multiplicative.ofAdd
          (if ((if b = 0 then (1 : (ZMod 4)ˣ) else -1 : (ZMod 4)ˣ) : ZMod 4) = 1
            then (0 : ZMod 2) else 1) = Multiplicative.ofAdd b := by
      decide
    simpa only [ofAdd_toAdd] using hstep z.toAdd
  map_mul' u v := by
    fin_cases u <;> fin_cases v <;> decide

@[simp, grind =]
theorem unitsZMod4MulEquivZMod2_apply (u : (ZMod 4)ˣ) :
    (unitsZMod4MulEquivZMod2 u).toAdd = if (u : ZMod 4) = 1 then 0 else 1 := by rfl

@[simp, grind =]
theorem unitsZMod4MulEquivZMod2_symm_apply (z : Multiplicative (ZMod 2)) :
    unitsZMod4MulEquivZMod2.symm z = if z.toAdd = 0 then 1 else -1 := by rfl

end BarZMod2

/-! ### Entry-product theorem for circulant good defining rows -/

section ProductTheorem

private lemma entry_product_fin_eq_of_normalized {n : ℕ} [NeZero n] (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1)
    {k : Fin n} (hk : k ≠ 0) :
    a k * b k * c k * d k = -a (2 * k) := by
  have h2k_ne_zero : (2 * k : Fin n) ≠ 0 := by
    intro h0
    rcases eq_or_ne n 1 with rfl | hn1
    · exact hk (Subsingleton.elim k 0)
    · have hn2 : 2 < n := by obtain ⟨m, rfl⟩ := hn; omega
      have h2val : (2 : Fin n).val = 2 := by
        change 2 % n = 2
        exact Nat.mod_eq_of_lt hn2
      have hval := congrArg Fin.val h0
      rw [Fin.val_mul, Fin.val_zero, h2val] at hval
      have hdvd : n ∣ 2 * k.val := Nat.dvd_of_mod_eq_zero hval
      have hdvd_k : n ∣ k.val := hn.coprime_two_right.dvd_of_dvd_mul_left hdvd
      exact hk (Fin.ext (by rw [Fin.val_zero]; exact Nat.eq_zero_of_dvd_of_lt hdvd_k k.isLt))
  have hid := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ (M 0 (2 * k) : ZMod 2))
    (h.posIndicator_sq_identity hn)
  let qa : Fin n → ZMod 2 := fun j ↦ (posIndicatorSeq a j : ZMod 2)
  let qb : Fin n → ZMod 2 := fun j ↦ (posIndicatorSeq b j : ZMod 2)
  let qc : Fin n → ZMod 2 := fun j ↦ (posIndicatorSeq c j : ZMod 2)
  let qd : Fin n → ZMod 2 := fun j ↦ (posIndicatorSeq d j : ZMod 2)
  have hmap_sq : ∀ (x : Fin n → ℤ),
      (((rowCirculant (posIndicatorSeq x) ^ 2) 0 (2 * k) : ℤ) : ZMod 2) =
        (rowCirculant (fun j ↦ (posIndicatorSeq x j : ZMod 2)) ^ 2) 0 (2 * k) := fun x ↦ by
    have hm := Matrix.map_pow (rowCirculant (posIndicatorSeq x)) (Int.castRingHom (ZMod 2)) 2
    simpa [Matrix.map_apply, map_rowCirculant] using congrFun (congrFun hm 0) (2 * k)
  have hpb_odd : Odd (posEntryCount b) :=
    posEntryCount_odd_of_isSymmSeq hn h.isPmOneSeq_second h.isSymmSeq_second hb0
  have hpc_odd : Odd (posEntryCount c) :=
    posEntryCount_odd_of_isSymmSeq hn h.isPmOneSeq_third h.isSymmSeq_third hc0
  have hpd_odd : Odd (posEntryCount d) :=
    posEntryCount_odd_of_isSymmSeq hn h.isPmOneSeq_fourth h.isSymmSeq_fourth hd0
  have heven_coeff : (((n : ℤ) - posEntryCount b - posEntryCount c - posEntryCount d : ℤ) :
      ZMod 2) = 0 := by
    obtain ⟨mn, rfl⟩ := hn
    obtain ⟨mb, hmb⟩ := hpb_odd
    obtain ⟨mc, hmc⟩ := hpc_odd
    obtain ⟨md, hmd⟩ := hpd_odd
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
    have hrew : ((2 * mn + 1 : ℕ) : ℤ) - posEntryCount b - posEntryCount c - posEntryCount d =
        2 * ((mn : ℤ) - mb - mc - md - 1) := by omega
    rw [hrew, Int.cast_mul, h2, zero_mul]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, mul_one, Matrix.one_apply_ne h2k_ne_zero.symm, mul_zero, add_zero,
    Int.cast_add, Int.cast_neg, hmap_sq, rowCirculant_sq_zmod2_apply_zero_two_mul hn,
    rowCirculant_apply, sub_zero, heven_coeff, neg_zero] at hid
  have hneg_zmod2 : ∀ z : ZMod 2, -z = z := by decide
  rw [hneg_zmod2] at hid
  have hqa : qa k + barZMod2 (a k) = 1 := by
    simpa only [qa, posIndicatorSeq_apply] using
      barZMod2_add_cast_half_add_one (isPmOneSeq_iff.mp h.isPmOneSeq_first k)
  have hqa2 : qa (2 * k) + barZMod2 (a (2 * k)) = 1 := by
    simpa only [qa, posIndicatorSeq_apply] using
      barZMod2_add_cast_half_add_one (isPmOneSeq_iff.mp h.isPmOneSeq_first (2 * k))
  have hqb : qb k + barZMod2 (b k) = 1 := by
    simpa only [qb, posIndicatorSeq_apply] using
      barZMod2_add_cast_half_add_one (isPmOneSeq_iff.mp h.isPmOneSeq_second k)
  have hqc : qc k + barZMod2 (c k) = 1 := by
    simpa only [qc, posIndicatorSeq_apply] using
      barZMod2_add_cast_half_add_one (isPmOneSeq_iff.mp h.isPmOneSeq_third k)
  have hqd : qd k + barZMod2 (d k) = 1 := by
    simpa only [qd, posIndicatorSeq_apply] using
      barZMod2_add_cast_half_add_one (isPmOneSeq_iff.mp h.isPmOneSeq_fourth k)
  have hbar_sum :
      barZMod2 (a k) + barZMod2 (b k) + barZMod2 (c k) + barZMod2 (d k) =
        1 + barZMod2 (a (2 * k)) := by
    have h5 : (qa k + qa (2 * k) + qb k + qc k + qd k) +
        (barZMod2 (a k) + barZMod2 (a (2 * k)) + barZMod2 (b k) +
          barZMod2 (c k) + barZMod2 (d k)) = 1 := by
      calc
        (qa k + qa (2 * k) + qb k + qc k + qd k) +
            (barZMod2 (a k) + barZMod2 (a (2 * k)) + barZMod2 (b k) +
              barZMod2 (c k) + barZMod2 (d k))
          = (qa k + barZMod2 (a k)) + (qa (2 * k) + barZMod2 (a (2 * k))) +
              (qb k + barZMod2 (b k)) + (qc k + barZMod2 (c k)) +
              (qd k + barZMod2 (d k)) := by ring
        _ = 1 + 1 + 1 + 1 + 1 := by rw [hqa, hqa2, hqb, hqc, hqd]
        _ = 1 := by decide
    rw [hid, zero_add] at h5
    set z2k := barZMod2 (a (2 * k))
    have hadd_self : ∀ z : ZMod 2, z + z = 0 := by decide
    have hdup : z2k + z2k = 0 := hadd_self z2k
    calc
      barZMod2 (a k) + barZMod2 (b k) + barZMod2 (c k) + barZMod2 (d k)
        = barZMod2 (a k) + barZMod2 (b k) + barZMod2 (c k) + barZMod2 (d k) +
            (z2k + z2k) := by rw [hdup, add_zero]
      _ = (barZMod2 (a k) + z2k + barZMod2 (b k) +
            barZMod2 (c k) + barZMod2 (d k)) + z2k := by ring
      _ = 1 + z2k := by rw [h5]
  have hak := isPmOneSeq_iff.mp h.isPmOneSeq_first k
  have ha2k := isPmOneSeq_iff.mp h.isPmOneSeq_first (2 * k)
  have hbk := isPmOneSeq_iff.mp h.isPmOneSeq_second k
  have hck := isPmOneSeq_iff.mp h.isPmOneSeq_third k
  have hdk := isPmOneSeq_iff.mp h.isPmOneSeq_fourth k
  have hab : a k * b k = 1 ∨ a k * b k = -1 := by
    rcases hak with h1 | h1 <;> rcases hbk with h2 | h2 <;> simp [h1, h2]
  have habc : a k * b k * c k = 1 ∨ a k * b k * c k = -1 := by
    rcases hab with h1 | h1 <;> rcases hck with h2 | h2 <;> simp [h1, h2]
  have habcd : a k * b k * c k * d k = 1 ∨ a k * b k * c k * d k = -1 := by
    rcases habc with h1 | h1 <;> rcases hdk with h2 | h2 <;> simp [h1, h2]
  have hna2k : -a (2 * k) = 1 ∨ -a (2 * k) = -1 := by
    rcases ha2k with h1 | h1 <;> simp [h1]
  apply (barZMod2_eq_iff habcd hna2k).mp
  rw [barZMod2_mul habc hdk, barZMod2_mul hab hck, barZMod2_mul hak hbk, barZMod2_neg ha2k,
    hbar_sum]

/-- Entry-product identity indexed by `Fin n`: for any good defining rows `(a, b, c, d)` of odd
order `n` and nonzero `k : Fin n`, `a k * b k * c k * d k = -a (2 * k) * b 0 * c 0 * d 0`. -/
theorem IsGoodDefiningRows.entry_product_fin_eq {n : ℕ} [NeZero n] (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    {k : Fin n} (hk : k ≠ 0) :
    a k * b k * c k * d k = -a (2 * k) * b 0 * c 0 * d 0 := by
  let sb := b 0
  let sc := c 0
  let sd := d 0
  have hsb : sb = 1 ∨ sb = -1 := isPmOneSeq_iff.mp h.isPmOneSeq_second 0
  have hsc : sc = 1 ∨ sc = -1 := isPmOneSeq_iff.mp h.isPmOneSeq_third 0
  have hsd : sd = 1 ∨ sd = -1 := isPmOneSeq_iff.mp h.isPmOneSeq_fourth 0
  let b' : Fin n → ℤ := if sb = 1 then b else -b
  let c' : Fin n → ℤ := if sc = 1 then c else -c
  let d' : Fin n → ℤ := if sd = 1 then d else -d
  have hb'0 : b' ⟨0, hn.pos⟩ = 1 := by
    dsimp [b']; rcases hsb with h1 | h1 <;> simp [sb, h1]
  have hc'0 : c' ⟨0, hn.pos⟩ = 1 := by
    dsimp [c']; rcases hsc with h1 | h1 <;> simp [sc, h1]
  have hd'0 : d' ⟨0, hn.pos⟩ = 1 := by
    dsimp [d']; rcases hsd with h1 | h1 <;> simp [sd, h1]
  have hb'_eq : ∀ j : Fin n, b' j = sb * b j := fun j ↦ by
    dsimp [b']; rcases hsb with h1 | h1 <;> simp [h1]
  have hc'_eq : ∀ j : Fin n, c' j = sc * c j := fun j ↦ by
    dsimp [c']; rcases hsc with h1 | h1 <;> simp [h1]
  have hd'_eq : ∀ j : Fin n, d' j = sd * d j := fun j ↦ by
    dsimp [d']; rcases hsd with h1 | h1 <;> simp [h1]
  have hgood_b : IsGoodDefiningRows a b' c d := by
    dsimp [b']; split_ifs; exacts [h, h.neg_second]
  have hgood_bc : IsGoodDefiningRows a b' c' d := by
    dsimp [c']; split_ifs; exacts [hgood_b, hgood_b.neg_third]
  have hgood_bcd : IsGoodDefiningRows a b' c' d' := by
    dsimp [d']; split_ifs; exacts [hgood_bc, hgood_bc.neg_fourth]
  have hnorm := entry_product_fin_eq_of_normalized hn hgood_bcd hb'0 hc'0 hd'0 hk
  rw [hb'_eq k, hc'_eq k, hd'_eq k] at hnorm
  have hsb2 : sb * sb = 1 := by rcases hsb with h1 | h1 <;> simp [h1]
  have hsc2 : sc * sc = 1 := by rcases hsc with h1 | h1 <;> simp [h1]
  have hsd2 : sd * sd = 1 := by rcases hsd with h1 | h1 <;> simp [h1]
  calc
    a k * b k * c k * d k
      = (a k * (sb * b k) * (sc * c k) * (sd * d k)) * sb * sc * sd := by
          calc
            a k * b k * c k * d k
              = a k * b k * c k * d k * (sb * sb) * (sc * sc) * (sd * sd) := by
                  rw [hsb2, hsc2, hsd2]; ring
            _ = (a k * (sb * b k) * (sc * c k) * (sd * d k)) * sb * sc * sd := by ring
    _ = -a (2 * k) * b 0 * c 0 * d 0 := by rw [hnorm]

/-- Entry-product theorem for defining rows of circulant good matrices of odd order `n`:
for every `1 ≤ k < n`, `a_k b_k c_k d_k = -a_{2k mod n} b_0 c_0 d_0`. -/
theorem IsGoodDefiningRows.entry_product_eq {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    a ⟨k, hkn⟩ * b ⟨k, hkn⟩ * c ⟨k, hkn⟩ * d ⟨k, hkn⟩ =
      -a ⟨(2 * k) % n, Nat.mod_lt _ hn.pos⟩ * b ⟨0, hn.pos⟩ * c ⟨0, hn.pos⟩ * d ⟨0, hn.pos⟩ := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hk_ne : (⟨k, hkn⟩ : Fin n) ≠ 0 := fun h0 ↦ by
    have : k = 0 := congrArg Fin.val h0
    omega
  have hfin := h.entry_product_fin_eq hn hk_ne
  have hzero : (⟨0, hn.pos⟩ : Fin n) = 0 := rfl
  have h2k : (2 * (⟨k, hkn⟩ : Fin n) : Fin n) = ⟨(2 * k) % n, Nat.mod_lt _ hn.pos⟩ := by
    have hn2 : 2 < n := by obtain ⟨m, rfl⟩ := hn; omega
    ext
    rw [Fin.val_mul]
    have h2val : (2 : Fin n).val = 2 := by
      change 2 % n = 2
      exact Nat.mod_eq_of_lt hn2
    rw [h2val]
  simpa only [hzero, h2k] using hfin

end ProductTheorem

/-! ### Parity corollaries in `ZMod 2` and the `n = 3m` evaluation -/

section ParityCorollaries

/-- Modular parity identity in `ZMod 2`: for good defining rows of odd order `n` normalized by
`b 0 = c 0 = d 0 = 1`, every `1 ≤ k < n` satisfies
`barZMod2 a_k + barZMod2 a_{2k mod n} + barZMod2 b_k + barZMod2 c_k + barZMod2 d_k = 1`. -/
theorem IsGoodDefiningRows.barZMod2_sum_mod_eq_one {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    barZMod2 (a ⟨k, hkn⟩) + barZMod2 (a ⟨(2 * k) % n, Nat.mod_lt _ hn.pos⟩) +
        barZMod2 (b ⟨k, hkn⟩) + barZMod2 (c ⟨k, hkn⟩) + barZMod2 (d ⟨k, hkn⟩) = 1 := by
  have hprod := h.entry_product_eq hn hk1 hkn
  rw [hb0, hc0, hd0, mul_one, mul_one, mul_one] at hprod
  have hak := isPmOneSeq_iff.mp h.isPmOneSeq_first ⟨k, hkn⟩
  have ha2k := isPmOneSeq_iff.mp h.isPmOneSeq_first ⟨(2 * k) % n, Nat.mod_lt _ hn.pos⟩
  have hbk := isPmOneSeq_iff.mp h.isPmOneSeq_second ⟨k, hkn⟩
  have hck := isPmOneSeq_iff.mp h.isPmOneSeq_third ⟨k, hkn⟩
  have hdk := isPmOneSeq_iff.mp h.isPmOneSeq_fourth ⟨k, hkn⟩
  have hab : a ⟨k, hkn⟩ * b ⟨k, hkn⟩ = 1 ∨ a ⟨k, hkn⟩ * b ⟨k, hkn⟩ = -1 := by
    rcases hak with h1 | h1 <;> rcases hbk with h2 | h2 <;> simp [h1, h2]
  have habc : a ⟨k, hkn⟩ * b ⟨k, hkn⟩ * c ⟨k, hkn⟩ = 1 ∨
      a ⟨k, hkn⟩ * b ⟨k, hkn⟩ * c ⟨k, hkn⟩ = -1 := by
    rcases hab with h1 | h1 <;> rcases hck with h2 | h2 <;> simp [h1, h2]
  have hbar := congrArg barZMod2 hprod
  rw [barZMod2_mul habc hdk, barZMod2_mul hab hck, barZMod2_mul hak hbk,
    barZMod2_neg ha2k] at hbar
  set z2k := barZMod2 (a ⟨(2 * k) % n, Nat.mod_lt _ hn.pos⟩)
  have hadd_self : ∀ z : ZMod 2, z + z = 0 := by decide
  have hdup : z2k + z2k = 0 := hadd_self z2k
  calc
    barZMod2 (a ⟨k, hkn⟩) + z2k +
        barZMod2 (b ⟨k, hkn⟩) + barZMod2 (c ⟨k, hkn⟩) + barZMod2 (d ⟨k, hkn⟩)
      = (barZMod2 (a ⟨k, hkn⟩) + barZMod2 (b ⟨k, hkn⟩) + barZMod2 (c ⟨k, hkn⟩) +
          barZMod2 (d ⟨k, hkn⟩)) + z2k := by ring
    _ = (1 + z2k) + z2k := by rw [hbar]
    _ = 1 + (z2k + z2k) := by ring
    _ = 1 := by rw [hdup, add_zero]

/-- Half-range parity identity in `ZMod 2`: for good defining rows of odd order `n` normalized by
`b 0 = c 0 = d 0 = 1`, every `1 ≤ k` with `2 * k < n` satisfies
`barZMod2 a_k + barZMod2 a_{2k} + barZMod2 b_k + barZMod2 c_k + barZMod2 d_k = 1`. -/
theorem IsGoodDefiningRows.barZMod2_sum_eq_one {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    barZMod2 (a ⟨k, by omega⟩) + barZMod2 (a ⟨2 * k, hk2⟩) +
        barZMod2 (b ⟨k, by omega⟩) + barZMod2 (c ⟨k, by omega⟩) +
        barZMod2 (d ⟨k, by omega⟩) = 1 := by
  have hmod := h.barZMod2_sum_mod_eq_one hn hb0 hc0 hd0 hk1 (by omega)
  have h2k : (⟨(2 * k) % n, Nat.mod_lt _ hn.pos⟩ : Fin n) = ⟨2 * k, hk2⟩ := by
    ext; exact Nat.mod_eq_of_lt hk2
  simpa only [h2k] using hmod

/-- Multiplicative third-index identity: when `n = 3 * m` is odd and `b 0 = c 0 = d 0 = 1`,
every quadruple of good defining rows satisfies `b_m * c_m * d_m = 1`. -/
theorem IsGoodDefiningRows.mul_third_eq_one {n m : ℕ} (hn : Odd n) (hnm : n = 3 * m)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1) :
    b ⟨m, by have := hn.pos; omega⟩ * c ⟨m, by have := hn.pos; omega⟩ *
      d ⟨m, by have := hn.pos; omega⟩ = 1 := by
  have hm_pos : 1 ≤ m := by have := hn.pos; omega
  have hm_lt : m < n := by omega
  have hprod := h.entry_product_eq hn hm_pos hm_lt
  rw [hb0, hc0, hd0, mul_one, mul_one, mul_one] at hprod
  have h2m_idx : (⟨(2 * m) % n, Nat.mod_lt _ hn.pos⟩ : Fin n) = ⟨n - m, by omega⟩ := by
    ext
    dsimp
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hskew := (isSkewSeq_iff_half hn).mp h.isSkewSeq_first
  have ha_skew : a ⟨m, hm_lt⟩ = -a ⟨n - m, by omega⟩ :=
    hskew.2 m hm_lt hm_pos (by omega)
  have ha2m : -a ⟨(2 * m) % n, Nat.mod_lt _ hn.pos⟩ = a ⟨m, hm_lt⟩ := by
    rw [h2m_idx]
    linarith [ha_skew]
  rw [ha2m] at hprod
  have ham_sq : a ⟨m, hm_lt⟩ * a ⟨m, hm_lt⟩ = 1 :=
    h.isPmOneSeq_first.entry_mul_self ⟨m, hm_lt⟩
  calc
    b ⟨m, hm_lt⟩ * c ⟨m, hm_lt⟩ * d ⟨m, hm_lt⟩
      = (a ⟨m, hm_lt⟩ * a ⟨m, hm_lt⟩) *
          (b ⟨m, hm_lt⟩ * c ⟨m, hm_lt⟩ * d ⟨m, hm_lt⟩) := by rw [ham_sq, one_mul]
    _ = a ⟨m, hm_lt⟩ *
          (a ⟨m, hm_lt⟩ * b ⟨m, hm_lt⟩ * c ⟨m, hm_lt⟩ * d ⟨m, hm_lt⟩) := by ring
    _ = a ⟨m, hm_lt⟩ * a ⟨m, hm_lt⟩ := by rw [hprod]
    _ = 1 := ham_sq

/-- Exact third-index parity identity in `ZMod 2`: when `n = 3 * m` is odd and
`b 0 = c 0 = d 0 = 1`, every quadruple of good defining rows satisfies
`barZMod2 b_m + barZMod2 c_m + barZMod2 d_m = 0` (correcting the printed constant `1`). -/
theorem IsGoodDefiningRows.barZMod2_sum_third_eq_zero {n m : ℕ} (hn : Odd n) (hnm : n = 3 * m)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1) :
    barZMod2 (b ⟨m, by have := hn.pos; omega⟩) +
      barZMod2 (c ⟨m, by have := hn.pos; omega⟩) +
      barZMod2 (d ⟨m, by have := hn.pos; omega⟩) = 0 := by
  have hm_lt : m < n := by have := hn.pos; omega
  have hmul := h.mul_third_eq_one hn hnm hb0 hc0 hd0
  have hbm := isPmOneSeq_iff.mp h.isPmOneSeq_second ⟨m, hm_lt⟩
  have hcm := isPmOneSeq_iff.mp h.isPmOneSeq_third ⟨m, hm_lt⟩
  have hdm := isPmOneSeq_iff.mp h.isPmOneSeq_fourth ⟨m, hm_lt⟩
  have hbc : b ⟨m, hm_lt⟩ * c ⟨m, hm_lt⟩ = 1 ∨
      b ⟨m, hm_lt⟩ * c ⟨m, hm_lt⟩ = -1 := by
    rcases hbm with h1 | h1 <;> rcases hcm with h2 | h2 <;> simp [h1, h2]
  have hbar := congrArg barZMod2 hmul
  rwa [barZMod2_mul hbc hdm, barZMod2_mul hbm hcm, barZMod2_one] at hbar

/-- Universal negation of the printed `= 1` third-index parity claim: for every quadruple of
normalized good defining rows of odd order `n = 3 * m`,
`barZMod2 b_m + barZMod2 c_m + barZMod2 d_m ≠ 1`. -/
theorem IsGoodDefiningRows.barZMod2_sum_third_ne_one {n m : ℕ} (hn : Odd n) (hnm : n = 3 * m)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1) :
    barZMod2 (b ⟨m, by have := hn.pos; omega⟩) +
      barZMod2 (c ⟨m, by have := hn.pos; omega⟩) +
      barZMod2 (d ⟨m, by have := hn.pos; omega⟩) ≠ 1 := by
  rw [h.barZMod2_sum_third_eq_zero hn hnm hb0 hc0 hd0]
  decide

end ParityCorollaries

end Papers.arxiv_1811_05094
