module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_02599.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Character Sums and Diophantine Uniqueness for arXiv:1810.02599

Elementary quadratic character sums over finite fields of odd cardinality (including
`quadraticChar_pow_primitiveRoot`), SLCE coset counts, and pure-integer uniqueness theorems for
proper representations $p^m = x^2 + 4y^2$ and prime representations $p = a^2 + 3b^2$ and
$p = a^2 + b^2$ via Brahmagupta's identity.
-/

public section

namespace Papers.arxiv_1810_02599

open Finset

section QuadCharSums

/-- Number of indices `k < f` such that `slceSeq α (j + k * d) = 1`. -/
def cosetNegCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f j : ℕ) : ℕ :=
  ((Finset.range f).filter (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = -1)).card

/-- Explicit cardinality formula for `cosetNegCount` in terms of `slceSeq`. -/
theorem cosetNegCount_eq_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f j : ℕ) :
    cosetNegCount α d f j =
      ((Finset.range f).filter (fun k ↦ slceSeq α (j + k * d) = 1)).card := by
  simp only [cosetNegCount, slceSeq_eq_one_iff]

/-- The folded coefficient `∑ k ∈ range f, slceSeq α (j + k * d)` equals
`(cosetNegCount α d f j : ZMod 2)`. -/
theorem sum_slceSeq_eq_cosetNegCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f j : ℕ) :
    (∑ k ∈ Finset.range f, slceSeq α (j + k * d)) = (cosetNegCount α d f j : ZMod 2) := by
  simp only [slceSeq_apply, cosetNegCount, Finset.sum_boole]

private lemma quadraticChar_inv_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadraticChar F a⁻¹ = quadraticChar F a := by
  by_cases ha : a = 0
  · rw [ha, inv_zero]
  · have hmul : quadraticChar F a * quadraticChar F a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    rcases quadraticChar_dichotomy ha with h1 | hm1
    · rw [h1, one_mul] at hmul; rw [hmul, h1]
    · rw [hm1] at hmul; omega

/-- For an odd finite field, `ringChar F ≠ 2`. -/
theorem ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  obtain ⟨p, hcp, n, _, hcard⟩ := FiniteField.card' (K := F)
  have hp2 : p = 2 := by
    have heq := CharP.eq F hcp (ringChar.charP F)
    omega
  rw [hp2] at hcard
  have heven : Even (Fintype.card F) := by
    rw [hcard]
    have hn : 1 ≤ (n : ℕ) := n.pos
    rw [← Nat.sub_add_cancel hn, pow_succ]
    exact ⟨2 ^ ((n : ℕ) - 1), by ring⟩
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- A primitive element of an odd finite field is a non-square, so `quadraticChar F α = -1`. -/
theorem quadraticChar_primitiveRoot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hodd : Odd (Fintype.card F)) :
    quadraticChar F α = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare]
  rintro ⟨b, hb⟩
  have hα0 : α ≠ 0 := primitiveRoot_ne_zero hα
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb; exact hα0 hb
  have hpow : α ^ ((Fintype.card F - 1) / 2) = 1 := by
    have heven : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    calc α ^ ((Fintype.card F - 1) / 2)
        = (b ^ 2) ^ ((Fintype.card F - 1) / 2) := by rw [hb, sq]
      _ = b ^ (2 * ((Fintype.card F - 1) / 2)) := by rw [← pow_mul]
      _ = b ^ (Fintype.card F - 1) := by rw [heven]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one b hb0
  have hdvd : Fintype.card F - 1 ∣ (Fintype.card F - 1) / 2 := hα.dvd_of_pow_eq_one _ hpow
  have hpos : 0 < (Fintype.card F - 1) / 2 := by
    have h1 := Fintype.one_lt_card (α := F)
    obtain ⟨k, hk⟩ := hodd
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- `quadraticChar F (α ^ k) = (-1) ^ k` for a primitive root `α` of an odd finite field. -/
theorem quadraticChar_pow_primitiveRoot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hodd : Odd (Fintype.card F)) (k : ℕ) :
    quadraticChar F (α ^ k) = (-1) ^ k := by
  rw [map_pow, quadraticChar_primitiveRoot hα hodd]

/-- For an odd finite field, `∑ x : F, quadraticChar F x = 0`. -/
private lemma sum_quadraticChar_univ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) : ∑ x : F, quadraticChar F x = 0 :=
  MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one (ringChar_ne_two_of_odd_card hodd))

/-- For an odd finite field, `∑ u ∈ univ.erase 0, quadraticChar F (u + 1) = -1`. -/
theorem sum_quadraticChar_erase_zero_add_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u + 1) = -1 := by
  have hshift : ∑ u : F, quadraticChar F (u + 1) = ∑ v : F, quadraticChar F v :=
    Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ fun _ ↦ rfl
  have h0 : ∑ u : F, quadraticChar F (u + 1) =
      quadraticChar F (0 + 1) + ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u + 1) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))).symm
  rw [sum_quadraticChar_univ hodd] at hshift
  rw [hshift, zero_add, map_one] at h0
  linarith

/-- For an odd finite field, `∑ u ∈ univ.erase 0, quadraticChar F u * quadraticChar F (u + 1) = -1`.
-/
theorem sum_quadraticChar_mul_add_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) :
    ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F u * quadraticChar F (u + 1) = -1 := by
  have h1 : ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F u * quadraticChar F (u + 1) =
      ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u⁻¹ + 1) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have heq : u + 1 = u * (u⁻¹ + 1) := by rw [mul_add, mul_inv_cancel₀ hu0, mul_one, add_comm]
    rw [heq, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one hu0, one_mul]
  rw [h1]
  have h2 : ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u⁻¹ + 1) =
      ∑ v ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (v + 1) := by
    refine Finset.sum_bij (fun u _ ↦ u⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h; exact inv_injective h
    · intro v hv
      refine ⟨v⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hv).1,
        Finset.mem_univ _⟩, inv_inv v⟩
    · intro _ _; rfl
  rw [h2, sum_quadraticChar_erase_zero_add_one hodd]

/-- Key correlation identity: for `w ≠ 1` in an odd finite field,
`∑ v ∈ univ.erase 0, η(w * v + 1) * η(v + 1) = -η(w) - 1`. -/
theorem sum_quadraticChar_mul_linear {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {w : F} (hw1 : w ≠ 1) :
    ∑ v ∈ (Finset.univ : Finset F).erase 0,
      quadraticChar F (w * v + 1) * quadraticChar F (v + 1) = -quadraticChar F w - 1 := by
  have h1w : (1 : F) - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hfull : ∑ v : F, quadraticChar F (w * v + 1) * quadraticChar F (v + 1) =
      -quadraticChar F w := by
    have hsplit : ∑ v : F, quadraticChar F (w * v + 1) * quadraticChar F (v + 1) =
        ∑ v ∈ (Finset.univ : Finset F).erase (-1),
          quadraticChar F (w * v + 1) * quadraticChar F (v + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : F))]
      simp
    rw [hsplit]
    have hbij : ∑ v ∈ (Finset.univ : Finset F).erase (-1),
        quadraticChar F (w * v + 1) * quadraticChar F (v + 1) =
        ∑ t ∈ (Finset.univ : Finset F).erase w, quadraticChar F t := by
      refine Finset.sum_bij (fun v _ ↦ (w * v + 1) * (v + 1)⁻¹) ?_ ?_ ?_ ?_
      · intro v hv
        have hv1 : v + 1 ≠ 0 := by
          intro h0; exact (Finset.mem_erase.mp hv).1 (eq_neg_of_add_eq_zero_left h0)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have hmul := congrArg (· * (v + 1)) hEq
        rw [inv_mul_cancel_right₀ hv1] at hmul
        have : (1 : F) = w := by linear_combination hmul
        exact hw1 this.symm
      · intro v₁ hv₁ v₂ hv₂ hEq
        have hv1 : v₁ + 1 ≠ 0 := fun h0 ↦
          (Finset.mem_erase.mp hv₁).1 (eq_neg_of_add_eq_zero_left h0)
        have hv2 : v₂ + 1 ≠ 0 := fun h0 ↦
          (Finset.mem_erase.mp hv₂).1 (eq_neg_of_add_eq_zero_left h0)
        have h1 : (w * v₁ + 1) * (v₂ + 1) = (w * v₂ + 1) * (v₁ + 1) := by
          have := congrArg (fun x ↦ x * (v₁ + 1) * (v₂ + 1)) hEq
          simp only [inv_mul_cancel_right₀ hv1] at this
          calc (w * v₁ + 1) * (v₂ + 1)
              = (w * v₂ + 1) * (v₂ + 1)⁻¹ * (v₁ + 1) * (v₂ + 1) := this
            _ = (w * v₂ + 1) * ((v₂ + 1)⁻¹ * (v₂ + 1)) * (v₁ + 1) := by ring
            _ = (w * v₂ + 1) * (v₁ + 1) := by rw [inv_mul_cancel₀ hv2, mul_one]
        have hdiff : (1 - w) * (v₂ - v₁) = 0 := by linear_combination h1
        have hvdiff : v₂ - v₁ = 0 := (mul_eq_zero.mp hdiff).resolve_left h1w
        exact (sub_eq_zero.mp hvdiff).symm
      · intro t ht
        have htw : t - w ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
        refine ⟨(1 - w) * (t - w)⁻¹ - 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h0
          have : (1 - w) * (t - w)⁻¹ = 0 := by linear_combination h0
          exact mul_ne_zero h1w (inv_ne_zero htw) this
        · have hv : ((1 - w) * (t - w)⁻¹ - 1) + 1 = (1 - w) * (t - w)⁻¹ := by ring
          rw [hv]
          have hnum : w * ((1 - w) * (t - w)⁻¹ - 1) + 1 = t * (1 - w) * (t - w)⁻¹ := by
            have h1 : w * ((1 - w) * (t - w)⁻¹ - 1) + 1 =
                (1 - w) * (1 + w * (t - w)⁻¹) := by ring
            rw [h1]
            have h2 : 1 + w * (t - w)⁻¹ = t * (t - w)⁻¹ := by
              have : (t - w) * (t - w)⁻¹ = 1 := mul_inv_cancel₀ htw
              calc 1 + w * (t - w)⁻¹ = (t - w) * (t - w)⁻¹ + w * (t - w)⁻¹ := by rw [this]
                _ = t * (t - w)⁻¹ := by ring
            rw [h2]; ring
          rw [hnum, mul_inv, inv_inv]
          calc t * (1 - w) * (t - w)⁻¹ * ((1 - w)⁻¹ * (t - w))
              = t * ((1 - w) * (1 - w)⁻¹) * ((t - w)⁻¹ * (t - w)) := by ring
            _ = t := by rw [mul_inv_cancel₀ h1w, inv_mul_cancel₀ htw, mul_one, mul_one]
      · intro v _
        rw [map_mul, quadraticChar_inv_eq]
    rw [hbij]
    have hsum := Finset.add_sum_erase (Finset.univ : Finset F) (fun t ↦ quadraticChar F t)
      (Finset.mem_univ w)
    rw [sum_quadraticChar_univ hodd] at hsum
    linarith
  have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun v ↦ quadraticChar F (w * v + 1) * quadraticChar F (v + 1)) (Finset.mem_univ (0 : F))
  rw [mul_zero, zero_add, map_one, one_mul, hfull] at hsplit0
  linarith

/-- Total number of `1`s in one period of `slceSeq α` is `(q - 1) / 2`. -/
theorem card_slceSeq_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hodd : Odd (Fintype.card F)) :
    ((Finset.range (Fintype.card F - 1)).filter (fun i ↦ slceSeq α i = 1)).card =
      (Fintype.card F - 1) / 2 := by
  have hsum_all : ∑ i ∈ Finset.range (Fintype.card F - 1), quadraticChar F (α ^ i + 1) = -1 := by
    have hbij : ∑ i ∈ Finset.range (Fintype.card F - 1), quadraticChar F (α ^ i + 1) =
        ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u + 1) := by
      refine Finset.sum_bij (fun i _ ↦ α ^ i) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_erase.mpr ⟨pow_ne_zero i (primitiveRoot_ne_zero hα), Finset.mem_univ _⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        exact primitiveRoot_pow_inj hα (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) heq
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := primitiveRoot_exists_pow_eq hα (Finset.mem_erase.mp hu).1
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · intro _ _; rfl
    rw [hbij, sum_quadraticChar_erase_zero_add_one hodd]
  have hneg1 : ∃ i₀ < Fintype.card F - 1, α ^ i₀ + 1 = 0 := by
    have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    obtain ⟨i₀, hi₀, hpow⟩ := primitiveRoot_exists_pow_eq hα hm1
    exact ⟨i₀, hi₀, by rw [hpow, neg_add_cancel]⟩
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := hneg1
  let S := Finset.range (Fintype.card F - 1)
  let Sn := S.filter (fun i ↦ quadraticChar F (α ^ i + 1) = -1)
  let Sp := S.filter (fun i ↦ quadraticChar F (α ^ i + 1) = 1)
  let Sz := S.filter (fun i ↦ quadraticChar F (α ^ i + 1) = 0)
  have hSz : Sz = {i₀} := by
    ext i
    simp only [Sz, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      quadraticChar_eq_zero_iff]
    constructor
    · rintro ⟨hi, h0⟩
      have heq : α ^ i = α ^ i₀ := by linear_combination h0 - hi₀_eq
      exact primitiveRoot_pow_inj hα hi hi₀ heq
    · rintro rfl
      exact ⟨hi₀, hi₀_eq⟩
  have hdisj1 : Disjoint Sn Sp := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
  have hdisj2 : Disjoint (Sn ∪ Sp) Sz := by
    rw [Finset.disjoint_left]
    intro i hi hiz
    simp only [Sn, Sp, Sz, Finset.mem_union, Finset.mem_filter] at hi hiz
    rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hunion : Sn ∪ Sp ∪ Sz = S := by
    ext i
    simp only [Sn, Sp, Sz, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      by_cases h0 : α ^ i + 1 = 0
      · exact Or.inr ⟨hi, by rw [h0, quadraticChar_zero]⟩
      · rcases quadraticChar_dichotomy h0 with h1 | hm1
        · exact Or.inl (Or.inr ⟨hi, h1⟩)
        · exact Or.inl (Or.inl ⟨hi, hm1⟩)
  have hpart : Sn.card + Sp.card + Sz.card = Fintype.card F - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_range]
  have hsum_split : ∑ i ∈ S, quadraticChar F (α ^ i + 1) = (Sp.card : ℤ) - (Sn.card : ℤ) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hSn : ∑ i ∈ Sn, quadraticChar F (α ^ i + 1) = -(Sn.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    have hSp : ∑ i ∈ Sp, quadraticChar F (α ^ i + 1) = (Sp.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSz0 : ∑ i ∈ Sz, quadraticChar F (α ^ i + 1) = 0 := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_const_zero]
    rw [hSn, hSp, hSz0]; ring
  have hSn_eq : (S.filter (fun i ↦ slceSeq α i = 1)) = Sn := by
    ext i
    simp only [Sn, Finset.mem_filter, slceSeq_eq_one_iff]
  rw [hSn_eq]
  rw [hSz, Finset.card_singleton] at hpart
  rw [hsum_split] at hsum_all
  obtain ⟨k, hk⟩ := hodd
  omega

/-- For $q \equiv 1 \pmod 4$, the number of odd indices $i \in \{0, \dots, q-2\}$ with
$s_i = 1$ equals $(q - 1) / 4$. -/
theorem card_odd_slceSeq_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hq4 : Fintype.card F % 4 = 1) :
    ((Finset.range (Fintype.card F - 1)).filter (fun i ↦ Odd i ∧ slceSeq α i = 1)).card =
      (Fintype.card F - 1) / 4 := by
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  let A := (Finset.range (Fintype.card F - 1)).filter
    (fun i ↦ Odd i ∧ quadraticChar F (α ^ i + 1) = -1)
  let B := (Finset.range (Fintype.card F - 1)).filter
    (fun i ↦ Odd i ∧ quadraticChar F (α ^ i + 1) = 1)
  let OddIdx := (Finset.range (Fintype.card F - 1)).filter (fun i ↦ Odd i)
  have hneg1_even : ∀ i, Odd i → α ^ i + 1 ≠ 0 := by
    intro i hi h0
    have heq : α ^ i = -1 := eq_neg_of_add_eq_zero_left h0
    have hη := congrArg (quadraticChar F) heq
    rw [quadraticChar_pow_primitiveRoot hα hodd, hi.neg_one_pow] at hη
    have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
    have hηm1 : quadraticChar F (-1 : F) = 1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
    rw [hηm1] at hη
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; linarith [h1.2, h2.2]
  have hunion : A ∪ B = OddIdx := by
    ext i
    simp only [A, B, OddIdx, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, h1, _⟩ | ⟨hi, h1, _⟩) <;> exact ⟨hi, h1⟩
    · rintro ⟨hi, h1⟩
      rcases quadraticChar_dichotomy (hneg1_even i h1) with hp | hm
      · exact Or.inr ⟨hi, h1, hp⟩
      · exact Or.inl ⟨hi, h1, hm⟩
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun i _ ↦ (Fintype.card F - 1) - i) ?_ ?_ ?_
    · intro i hi
      simp only [A, B, Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hi0 : 0 < i := by obtain ⟨k, rfl⟩ := hi.2.1; omega
      have hodd' : Odd (Fintype.card F - 1 - i) := by
        obtain ⟨k, rfl⟩ := hi.2.1
        exact ⟨(Fintype.card F - 1) / 2 - k - 1, by omega⟩
      refine ⟨by omega, hodd', ?_⟩
      have hinv : α ^ (Fintype.card F - 1 - i) = (α ^ i)⁻¹ := by
        apply mul_right_cancel₀ (pow_ne_zero i (primitiveRoot_ne_zero hα))
        rw [← pow_add, Nat.sub_add_cancel (by omega), hα.pow_eq_one,
          inv_mul_cancel₀ (pow_ne_zero i (primitiveRoot_ne_zero hα))]
      rw [hinv]
      have heq : (α ^ i)⁻¹ + 1 = (α ^ i)⁻¹ * (α ^ i + 1) := by
        rw [mul_add, inv_mul_cancel₀ (pow_ne_zero i (primitiveRoot_ne_zero hα)), mul_one, add_comm]
      rw [heq, map_mul, quadraticChar_inv_eq, quadraticChar_pow_primitiveRoot hα hodd,
        hi.2.1.neg_one_pow, hi.2.2]
      decide
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      simp only [A, B, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hj0 : 0 < j := by obtain ⟨k, rfl⟩ := hj.2.1; omega
      have hodd' : Odd (Fintype.card F - 1 - j) := by
        obtain ⟨k, rfl⟩ := hj.2.1
        exact ⟨(Fintype.card F - 1) / 2 - k - 1, by omega⟩
      refine ⟨Fintype.card F - 1 - j, ⟨by omega, hodd', ?_⟩, by omega⟩
      have hinv : α ^ (Fintype.card F - 1 - j) = (α ^ j)⁻¹ := by
        apply mul_right_cancel₀ (pow_ne_zero j (primitiveRoot_ne_zero hα))
        rw [← pow_add, Nat.sub_add_cancel (by omega), hα.pow_eq_one,
          inv_mul_cancel₀ (pow_ne_zero j (primitiveRoot_ne_zero hα))]
      rw [hinv]
      have heq : (α ^ j)⁻¹ + 1 = (α ^ j)⁻¹ * (α ^ j + 1) := by
        rw [mul_add, inv_mul_cancel₀ (pow_ne_zero j (primitiveRoot_ne_zero hα)), mul_one, add_comm]
      rw [heq, map_mul, quadraticChar_inv_eq, quadraticChar_pow_primitiveRoot hα hodd,
        hj.2.1.neg_one_pow, hj.2.2]
      decide
  have hcardOdd : OddIdx.card = (Fintype.card F - 1) / 2 := by
    have himg : OddIdx = (Finset.range ((Fintype.card F - 1) / 2)).image (fun k ↦ 2 * k + 1) := by
      ext i
      simp only [OddIdx, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hi, k, rfl⟩; exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, ⟨k, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hA_eq :
      (Finset.range (Fintype.card F - 1)).filter (fun i ↦ Odd i ∧ slceSeq α i = 1) = A := by
    ext i
    simp only [A, Finset.mem_filter, slceSeq_eq_one_iff]
  rw [hA_eq]
  have hsum : A.card + B.card = OddIdx.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- Exact count relation on a single coset `C_j^d` when `q = d * f + 1` and `2 ∣ f`. -/
theorem coset_sum_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (hf : Even f) {j : ℕ} (hj : j < d) :
    ∑ k ∈ Finset.range f, quadraticChar F (α ^ (j + k * d) + 1) =
      (f : ℤ) - (if j = 0 then 1 else 0) - 2 * (cosetNegCount α d f j : ℤ) := by
  have hdpos : 0 < d := by omega
  obtain ⟨m, rfl⟩ := hf
  have hq_sub : Fintype.card F - 1 = 2 * (m * d) := by
    rw [hq, Nat.add_sub_cancel]; ring
  have hhalf : (Fintype.card F - 1) / 2 = m * d := by omega
  have hm_pos : 0 < m := by
    have h1 := Fintype.one_lt_card (α := F)
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul, mul_zero] at hq_sub
    omega
  have hpow_m1 : α ^ (m * d) = -1 := by
    have heq2 : (α ^ (m * d)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hq_sub, hα.pow_eq_one]
    have hne1 : α ^ (m * d) ≠ 1 := by
      intro h1
      have hdvd := hα.dvd_of_pow_eq_one _ h1
      have hpos : 0 < m * d := Nat.mul_pos hm_pos hdpos
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hfac : (α ^ (m * d) - 1) * (α ^ (m * d) + 1) = 0 := by linear_combination heq2
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact eq_neg_of_add_eq_zero_left h
  have hlt_exp : ∀ k < m + m, j + k * d < Fintype.card F - 1 := by
    intro k hk
    have hk1 : k + 1 ≤ m + m := hk
    calc j + k * d < d + k * d := Nat.add_lt_add_right hj _
      _ = (k + 1) * d := by ring
      _ ≤ (m + m) * d := Nat.mul_le_mul_right d hk1
      _ = Fintype.card F - 1 := by rw [hq, Nat.add_sub_cancel, mul_comm]
  have hmd_lt : m * d < Fintype.card F - 1 := by
    have : 0 < m * d := Nat.mul_pos hm_pos hdpos
    omega
  let S := Finset.range (m + m)
  let Sn := S.filter (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = -1)
  let Sp := S.filter (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = 1)
  let Sz := S.filter (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = 0)
  have hSz_card : Sz.card = if j = 0 then 1 else 0 := by
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0]
      subst hj0
      have hSz_eq : Sz = {m} := by
        ext k
        simp only [Sz, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
          quadraticChar_eq_zero_iff, zero_add]
        constructor
        · rintro ⟨hk, hz⟩
          have hpow : α ^ (k * d) = α ^ (m * d) := by
            rw [hpow_m1]; exact eq_neg_of_add_eq_zero_left hz
          have heq := primitiveRoot_pow_inj hα (by simpa using hlt_exp k hk) hmd_lt hpow
          exact Nat.eq_of_mul_eq_mul_right hdpos heq
        · rintro rfl
          exact ⟨by omega, by rw [hpow_m1, neg_add_cancel]⟩
      rw [hSz_eq, Finset.card_singleton]
    · rw [ite_eq_right hj0]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk hz
      rw [quadraticChar_eq_zero_iff] at hz
      have hpow : α ^ (j + k * d) = α ^ (m * d) := by
        rw [hpow_m1]; exact eq_neg_of_add_eq_zero_left hz
      have heq := primitiveRoot_pow_inj hα (hlt_exp k (Finset.mem_range.mp hk)) hmd_lt hpow
      have hmod : (j + k * d) % d = (m * d) % d := congrArg (· % d) heq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mul_mod_left] at hmod
      exact hj0 hmod
  have hdisj1 : Disjoint Sn Sp := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
  have hdisj2 : Disjoint (Sn ∪ Sp) Sz := by
    rw [Finset.disjoint_left]
    intro k hk hkz
    simp only [Sn, Sp, Sz, Finset.mem_union, Finset.mem_filter] at hk hkz
    rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hunion : Sn ∪ Sp ∪ Sz = S := by
    ext k
    simp only [Sn, Sp, Sz, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    · intro hk
      by_cases h0 : α ^ (j + k * d) + 1 = 0
      · exact Or.inr ⟨hk, by rw [h0, quadraticChar_zero]⟩
      · rcases quadraticChar_dichotomy h0 with h1 | hm1
        · exact Or.inl (Or.inr ⟨hk, h1⟩)
        · exact Or.inl (Or.inl ⟨hk, hm1⟩)
  have hcard_sum : Sn.card + Sp.card + Sz.card = m + m := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_range]
  have hsum : ∑ k ∈ S, quadraticChar F (α ^ (j + k * d) + 1) = (Sp.card : ℤ) - (Sn.card : ℤ) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hSn : ∑ k ∈ Sn, quadraticChar F (α ^ (j + k * d) + 1) = -(Sn.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    have hSp : ∑ k ∈ Sp, quadraticChar F (α ^ (j + k * d) + 1) = (Sp.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSz0 : ∑ k ∈ Sz, quadraticChar F (α ^ (j + k * d) + 1) = 0 := by
      rw [Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2),
        Finset.sum_const_zero]
    rw [hSn, hSp, hSz0]; ring
  rw [hsum]
  change (Sp.card : ℤ) - (Sn.card : ℤ) =
    ((m + m : ℕ) : ℤ) - (if j = 0 then 1 else 0) - 2 * (Sn.card : ℤ)
  have hSz_int : (Sz.card : ℤ) = if j = 0 then 1 else 0 := by
    rw [hSz_card]; split_ifs <;> rfl
  omega

/-- Inversion symmetry on coset sums: for $q = df + 1$ with $d$ even, $f$ even, and $j < d$,
$\sum_{k < f} \eta(\alpha^{j+kd} + 1) = (-1)^j \sum_{k < f} \eta(\alpha^{(d-j)+kd} + 1)$. -/
theorem coset_sum_quadraticChar_neg_index {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (hd : Even d) (hf : Even f)
    {j : ℕ} (hjd : j < d) :
    ∑ k ∈ Finset.range f, quadraticChar F (α ^ (j + k * d) + 1) =
      (-1) ^ j * ∑ k ∈ Finset.range f, quadraticChar F (α ^ ((d - j) + k * d) + 1) := by
  have hodd : Odd (Fintype.card F) := by
    obtain ⟨m, rfl⟩ := hf
    exact ⟨d * m, by rw [hq]; ring⟩
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ f - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro m hm; rw [Finset.mem_range] at hm
    exact ⟨f - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hexp : (j + k * d) + ((d - j) + (f - 1 - k) * d) = Fintype.card F - 1 := by
      have hf1 : 1 ≤ f := by omega
      have hsum : (d - j) + j = d := Nat.sub_add_cancel (by omega)
      have hksum : (f - 1 - k) + k = f - 1 := by omega
      calc (j + k * d) + ((d - j) + (f - 1 - k) * d)
          = ((d - j) + j) + ((f - 1 - k) + k) * d := by ring
        _ = d + (f - 1) * d := by rw [hsum, hksum]
        _ = (1 + (f - 1)) * d := by ring
        _ = f * d := by rw [Nat.add_sub_cancel' hf1]
        _ = Fintype.card F - 1 := by rw [hq, Nat.add_sub_cancel, mul_comm]
    have hinv : α ^ (j + k * d) * α ^ ((d - j) + (f - 1 - k) * d) = 1 := by
      rw [← pow_add, hexp, hα.pow_eq_one]
    have hadd : α ^ (j + k * d) + 1 =
        α ^ (j + k * d) * (α ^ ((d - j) + (f - 1 - k) * d) + 1) := by
      rw [mul_add, hinv, mul_one, add_comm]
    rw [hadd, map_mul, quadraticChar_pow_primitiveRoot hα hodd, pow_add]
    obtain ⟨d', rfl⟩ := hd
    have hkd : Even (k * (d' + d')) := ⟨k * d', by ring⟩
    rw [hkd.neg_one_pow, mul_one]

/-- Splitting a coset sum of modulus `d` into two cosets of modulus `2 * d`. -/
theorem coset_sum_split_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f j : ℕ) :
    ∑ k ∈ Finset.range (2 * f), quadraticChar F (α ^ (j + k * d) + 1) =
      (∑ k ∈ Finset.range f, quadraticChar F (α ^ (j + k * (2 * d)) + 1)) +
        ∑ k ∈ Finset.range f, quadraticChar F (α ^ ((j + d) + k * (2 * d)) + 1) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : j + 2 * f * d = j + f * (2 * d) := by ring
    have h2 : j + (2 * f + 1) * d = j + d + f * (2 * d) := by ring
    rw [h1, h2]
    ring

/-- Splitting `cosetNegCount` of modulus `d` into two cosets of modulus `2 * d`. -/
theorem cosetNegCount_split_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f j : ℕ) :
    cosetNegCount α d (2 * f) j =
      cosetNegCount α (2 * d) f j + cosetNegCount α (2 * d) f (j + d) := by
  induction f with
  | zero => simp [cosetNegCount]
  | succ f ih =>
    simp only [cosetNegCount] at ih ⊢
    rw [Nat.mul_succ, Finset.range_add_one, Finset.range_add_one, Finset.filter_insert,
      Finset.filter_insert, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hm1 : 2 * f ∉ (Finset.range (2 * f)).filter
        (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = -1) := by
      simp
    have hm2 : 2 * f + 1 ∉ insert (2 * f) ((Finset.range (2 * f)).filter
        (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = -1)) := by
      simp
    have hm3 : 2 * f + 1 ∉ (Finset.range (2 * f)).filter
        (fun k ↦ quadraticChar F (α ^ (j + k * d) + 1) = -1) := by
      simp
    have hm4 : f ∉ (Finset.range f).filter
        (fun k ↦ quadraticChar F (α ^ (j + k * (2 * d)) + 1) = -1) := by
      simp
    have hm5 : f ∉ (Finset.range f).filter
        (fun k ↦ quadraticChar F (α ^ (j + d + k * (2 * d)) + 1) = -1) := by
      simp
    have h1 : j + 2 * f * d = j + f * (2 * d) := by ring
    have h2 : j + (2 * f + 1) * d = j + d + f * (2 * d) := by ring
    rw [h1, h2]
    split_ifs <;> simp_all <;> omega

end QuadCharSums

/-! ### 2. Pure-integer Diophantine uniqueness via Brahmagupta's identity -/

section DiophantineUniqueness

/-- Uniqueness of the proper representation of a prime power $p^m = x^2 + 4y^2$:
$x$ is unique and $y$ is unique up to sign. -/
theorem isProperRep_unique_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {x₁ y₁ x₂ y₂ : ℤ} (h₁ : IsProperRep (p ^ m) x₁ y₁) (h₂ : IsProperRep (p ^ m) x₂ y₂) :
    x₁ = x₂ ∧ (y₁ = y₂ ∨ y₁ = -y₂) := by
  have hp4 : p % 4 = 1 := IsProperRep.prime_mod_four_eq_one h₁ hp hm rfl
  have hp2 : p ≠ 2 := by omega
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨heq1, hcop1, hx1_4⟩ := (isProperRep_iff _ _ _).mp h₁
  obtain ⟨heq2, hcop2, hx2_4⟩ := (isProperRep_iff _ _ _).mp h₂
  have hpdvd_pm : (p : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
  have hnot_px : ∀ x : ℤ, IsCoprime x ((p ^ m : ℕ) : ℤ) → ¬ (p : ℤ) ∣ x := by
    intro x hcop hpx
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hpx u) (dvd_mul_of_dvd_right hpdvd_pm v)
    have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h1)
    have := hp.two_le
    omega
  have hpx1 : ¬ (p : ℤ) ∣ x₁ := hnot_px x₁ hcop1
  have hpx2 : ¬ (p : ℤ) ∣ x₂ := hnot_px x₂ hcop2
  set b₁ : ℤ := 2 * y₁
  set b₂ : ℤ := 2 * y₂
  have hsq1 : x₁ ^ 2 + b₁ ^ 2 = (p : ℤ) ^ m := by
    push_cast at heq1; linarith [show b₁ ^ 2 = 4 * y₁ ^ 2 by ring]
  have hsq2 : x₂ ^ 2 + b₂ ^ 2 = (p : ℤ) ^ m := by
    push_cast at heq2; linarith [show b₂ ^ 2 = 4 * y₂ ^ 2 by ring]
  have hprod_dvd : (p : ℤ) ^ m ∣ (x₁ * b₂ - b₁ * x₂) * (x₁ * b₂ + b₁ * x₂) := by
    refine ⟨x₁ ^ 2 - x₂ ^ 2, ?_⟩
    have h1 : (x₁ * b₂ - b₁ * x₂) * (x₁ * b₂ + b₁ * x₂) = x₁ ^ 2 * b₂ ^ 2 - b₁ ^ 2 * x₂ ^ 2 := by
      ring
    have hb2 : b₂ ^ 2 = (p : ℤ) ^ m - x₂ ^ 2 := by linarith
    have hb1 : b₁ ^ 2 = (p : ℤ) ^ m - x₁ ^ 2 := by linarith
    rw [h1, hb1, hb2]
    ring
  have hnot_both : ¬ ((p : ℤ) ∣ (x₁ * b₂ - b₁ * x₂) ∧ (p : ℤ) ∣ (x₁ * b₂ + b₁ * x₂)) := by
    rintro ⟨hd1, hd2⟩
    have hsum : (p : ℤ) ∣ 2 * (x₁ * b₂) := by
      have : 2 * (x₁ * b₂) = (x₁ * b₂ - b₁ * x₂) + (x₁ * b₂ + b₁ * x₂) := by ring
      rw [this]; exact dvd_add hd1 hd2
    have hnot2 : ¬ (p : ℤ) ∣ 2 := by
      intro hd
      have hle : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hd)
      have := hp.two_le
      omega
    have hx1b2 : (p : ℤ) ∣ x₁ * b₂ := (hp_prime_int.dvd_or_dvd hsum).resolve_left hnot2
    have hpb2 : (p : ℤ) ∣ b₂ := (hp_prime_int.dvd_or_dvd hx1b2).resolve_left hpx1
    have hpx2_sq : (p : ℤ) ∣ x₂ ^ 2 := by
      have hpm : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self (p : ℤ) (by omega)
      have : x₂ ^ 2 = (p : ℤ) ^ m - b₂ * b₂ := by linarith
      rw [this]
      exact dvd_sub hpm (dvd_mul_of_dvd_left hpb2 b₂)
    exact hpx2 (hp_prime_int.dvd_of_dvd_pow hpx2_sq)
  have hor : (p : ℤ) ^ m ∣ (x₁ * b₂ - b₁ * x₂) ∨ (p : ℤ) ^ m ∣ (x₁ * b₂ + b₁ * x₂) := by
    by_cases h1 : (p : ℤ) ∣ (x₁ * b₂ - b₁ * x₂)
    · left
      have hnot2 : ¬ (p : ℤ) ∣ (x₁ * b₂ + b₁ * x₂) := fun h2 ↦ hnot_both ⟨h1, h2⟩
      have hcop : IsCoprime ((p : ℤ) ^ m) (x₁ * b₂ + b₁ * x₂) :=
        (hp_prime_int.coprime_iff_not_dvd.mpr hnot2).pow_left
      exact hcop.dvd_of_dvd_mul_right hprod_dvd
    · right
      have hcop : IsCoprime ((p : ℤ) ^ m) (x₁ * b₂ - b₁ * x₂) :=
        (hp_prime_int.coprime_iff_not_dvd.mpr h1).pow_left
      exact hcop.dvd_of_dvd_mul_left hprod_dvd
  have hcase : ∀ (a₁ c₁ a₂ c₂ : ℤ), a₁ ^ 2 + c₁ ^ 2 = (p : ℤ) ^ m →
      a₂ ^ 2 + c₂ ^ 2 = (p : ℤ) ^ m → a₁ % 4 = 1 → a₂ % 4 = 1 → Even c₂ →
      (p : ℤ) ^ m ∣ (a₁ * c₂ - c₁ * a₂) → a₁ = a₂ ∧ c₁ = c₂ := by
    intro a₁ c₁ a₂ c₂ hs1 hs2 ha1 ha2 hc2 ⟨k, hk⟩
    have hbrah : (a₁ * a₂ + c₁ * c₂) ^ 2 + (a₁ * c₂ - c₁ * a₂) ^ 2 = ((p : ℤ) ^ m) ^ 2 := by
      have : (a₁ * a₂ + c₁ * c₂) ^ 2 + (a₁ * c₂ - c₁ * a₂) ^ 2 =
          (a₁ ^ 2 + c₁ ^ 2) * (a₂ ^ 2 + c₂ ^ 2) := by ring
      rw [this, hs1, hs2, sq]
    rw [hk] at hbrah
    have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by have := hp.pos; omega) m
    have hpm2_pos : (0 : ℤ) < ((p : ℤ) ^ m) ^ 2 := sq_pos_of_pos hpm_pos
    have hk_le : k ^ 2 ≤ 1 := by
      have hmul : ((p : ℤ) ^ m) ^ 2 * k ^ 2 ≤ ((p : ℤ) ^ m) ^ 2 := by
        have : ((p : ℤ) ^ m * k) ^ 2 = ((p : ℤ) ^ m) ^ 2 * k ^ 2 := by ring
        nlinarith [sq_nonneg (a₁ * a₂ + c₁ * c₂)]
      nlinarith
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
      have hlo : -1 ≤ k := by nlinarith
      have hhi : k ≤ 1 := by nlinarith
      omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [mul_zero] at hk hbrah
      have hsq_eq : (a₁ * a₂ + c₁ * c₂) ^ 2 = ((p : ℤ) ^ m) ^ 2 := by linarith
      have hsign : a₁ * a₂ + c₁ * c₂ = (p : ℤ) ^ m ∨ a₁ * a₂ + c₁ * c₂ = -(p : ℤ) ^ m := by
        have hfac : (a₁ * a₂ + c₁ * c₂ - (p : ℤ) ^ m) * (a₁ * a₂ + c₁ * c₂ + (p : ℤ) ^ m) = 0 := by
          linarith
        rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
      have ha_id : a₁ * (p : ℤ) ^ m = a₂ * (a₁ * a₂ + c₁ * c₂) + c₂ * (a₁ * c₂ - c₁ * a₂) := by
        rw [← hs2]; ring
      rw [hk, mul_zero, add_zero] at ha_id
      rcases hsign with hpos | hneg
      · rw [hpos] at ha_id
        have haeq : a₁ = a₂ := mul_right_cancel₀ hpm_pos.ne' ha_id
        have ha1ne : a₁ ≠ 0 := by omega
        have hceq : c₁ = c₂ := by
          have : a₁ * (c₂ - c₁) = 0 := by rw [← haeq] at hk; linarith
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha1ne)).symm
        exact ⟨haeq, hceq⟩
      · rw [hneg] at ha_id
        have haeq : a₁ = -a₂ := by
          apply mul_right_cancel₀ hpm_pos.ne'
          linarith
        omega
    · exfalso
      have hzero : a₁ * a₂ + c₁ * c₂ = 0 := by nlinarith
      have ha_id : a₁ * (p : ℤ) ^ m = a₂ * (a₁ * a₂ + c₁ * c₂) + c₂ * (a₁ * c₂ - c₁ * a₂) := by
        rw [← hs2]; ring
      rw [hzero, mul_zero, zero_add, hk, mul_one] at ha_id
      have haeq : a₁ = c₂ := mul_right_cancel₀ hpm_pos.ne' ha_id
      obtain ⟨r, rfl⟩ := hc2
      omega
    · exfalso
      have hzero : a₁ * a₂ + c₁ * c₂ = 0 := by nlinarith
      have ha_id : a₁ * (p : ℤ) ^ m = a₂ * (a₁ * a₂ + c₁ * c₂) + c₂ * (a₁ * c₂ - c₁ * a₂) := by
        rw [← hs2]; ring
      rw [hzero, mul_zero, zero_add, hk] at ha_id
      have haeq : a₁ = -c₂ := by
        apply mul_right_cancel₀ hpm_pos.ne'
        linarith
      obtain ⟨r, rfl⟩ := hc2
      omega
  rcases hor with h1 | h2
  · obtain ⟨hx, hb⟩ := hcase x₁ b₁ x₂ b₂ hsq1 hsq2 hx1_4 hx2_4 ⟨y₂, by ring⟩ h1
    exact ⟨hx, Or.inl (by omega)⟩
  · have h2' : (p : ℤ) ^ m ∣ (x₁ * (-b₂) - b₁ * x₂) := by
      have : x₁ * (-b₂) - b₁ * x₂ = -(x₁ * b₂ + b₁ * x₂) := by ring
      rw [this]; exact dvd_neg.mpr h2
    obtain ⟨hx, hb⟩ := hcase x₁ b₁ x₂ (-b₂) hsq1 (by linarith) hx1_4 hx2_4 ⟨-y₂, by ring⟩ h2'
    exact ⟨hx, Or.inr (by omega)⟩

/-- Uniqueness of representation of a prime $p > 3$ as $p = a^2 + 3b^2$ up to signs. -/
theorem brahmagupta_three_unique {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : (p : ℤ) = a₁ ^ 2 + 3 * b₁ ^ 2)
    (h₂ : (p : ℤ) = a₂ ^ 2 + 3 * b₂ ^ 2) :
    |a₁| = |a₂| ∧ |b₁| = |b₂| := by
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ∣ (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) := by
    refine ⟨b₂ ^ 2 - b₁ ^ 2, ?_⟩
    have h1 : (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) = a₁ ^ 2 * b₂ ^ 2 - b₁ ^ 2 * a₂ ^ 2 := by
      ring
    have ha1 : a₁ ^ 2 = (p : ℤ) - 3 * b₁ ^ 2 := by linarith
    have ha2 : a₂ ^ 2 = (p : ℤ) - 3 * b₂ ^ 2 := by linarith
    rw [h1, ha1, ha2]; ring
  have hcase : ∀ (c₁ d₁ c₂ d₂ : ℤ), (p : ℤ) = c₁ ^ 2 + 3 * d₁ ^ 2 →
      (p : ℤ) = c₂ ^ 2 + 3 * d₂ ^ 2 → (p : ℤ) ∣ (c₁ * d₂ - d₁ * c₂) →
      |c₁| = |c₂| ∧ |d₁| = |d₂| := by
    intro c₁ d₁ c₂ d₂ hs1 hs2 ⟨k, hk⟩
    have hbrah : (c₁ * c₂ + 3 * d₁ * d₂) ^ 2 + 3 * (c₁ * d₂ - d₁ * c₂) ^ 2 = (p : ℤ) ^ 2 := by
      have : (c₁ * c₂ + 3 * d₁ * d₂) ^ 2 + 3 * (c₁ * d₂ - d₁ * c₂) ^ 2 =
          (c₁ ^ 2 + 3 * d₁ ^ 2) * (c₂ ^ 2 + 3 * d₂ ^ 2) := by ring
      rw [this, ← hs1, ← hs2, sq]
    rw [hk] at hbrah
    have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_pos
    have h3k2 : 3 * (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
      have : 3 * ((p : ℤ) * k) ^ 2 = 3 * (p : ℤ) ^ 2 * k ^ 2 := by ring
      nlinarith [sq_nonneg (c₁ * c₂ + 3 * d₁ * d₂)]
    have hk2 : 3 * k ^ 2 ≤ 1 := by nlinarith
    have hk0 : k = 0 := by nlinarith
    subst hk0
    simp only [mul_zero] at hk hbrah
    have hsign : c₁ * c₂ + 3 * d₁ * d₂ = (p : ℤ) ∨ c₁ * c₂ + 3 * d₁ * d₂ = -(p : ℤ) := by
      have hfac : (c₁ * c₂ + 3 * d₁ * d₂ - (p : ℤ)) * (c₁ * c₂ + 3 * d₁ * d₂ + (p : ℤ)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
    have hc_id : c₁ * (p : ℤ) = c₂ * (c₁ * c₂ + 3 * d₁ * d₂) + 3 * d₂ * (c₁ * d₂ - d₁ * c₂) := by
      rw [hs2]; ring
    have hd_id : d₁ * (p : ℤ) = d₂ * (c₁ * c₂ + 3 * d₁ * d₂) - c₂ * (c₁ * d₂ - d₁ * c₂) := by
      rw [hs2]; ring
    rw [hk, mul_zero, add_zero] at hc_id
    rw [hk, mul_zero, sub_zero] at hd_id
    rcases hsign with hpos | hneg
    · rw [hpos] at hc_id hd_id
      have hc : c₁ = c₂ := mul_right_cancel₀ hp_pos.ne' hc_id
      have hd : d₁ = d₂ := mul_right_cancel₀ hp_pos.ne' hd_id
      rw [hc, hd]; exact ⟨rfl, rfl⟩
    · rw [hneg] at hc_id hd_id
      have hc : c₁ = -c₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
      have hd : d₁ = -d₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
      rw [hc, hd, abs_neg, abs_neg]; exact ⟨rfl, rfl⟩
  rcases hp_prime_int.dvd_or_dvd hprod with h1 | h2
  · exact hcase a₁ b₁ a₂ b₂ h₁ h₂ h1
  · have h2' : (p : ℤ) ∣ (a₁ * (-b₂) - b₁ * a₂) := by
      have : a₁ * (-b₂) - b₁ * a₂ = -(a₁ * b₂ + b₁ * a₂) := by ring
      rw [this]; exact dvd_neg.mpr h2
    have ⟨ha, hb⟩ := hcase a₁ b₁ a₂ (-b₂) h₁ (by linarith) h2'
    rw [abs_neg] at hb
    exact ⟨ha, hb⟩

/-- Uniqueness of representation of a prime $p$ as a sum of two squares $p = a^2 + b^2$
up to signs and swapping. -/
theorem brahmagupta_one_unique {p : ℕ} (hp : p.Prime)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : (p : ℤ) = a₁ ^ 2 + b₁ ^ 2) (h₂ : (p : ℤ) = a₂ ^ 2 + b₂ ^ 2) :
    (|a₁| = |a₂| ∧ |b₁| = |b₂|) ∨ (|a₁| = |b₂| ∧ |b₁| = |a₂|) := by
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ∣ (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) := by
    refine ⟨b₂ ^ 2 - b₁ ^ 2, ?_⟩
    have h1 : (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) = a₁ ^ 2 * b₂ ^ 2 - b₁ ^ 2 * a₂ ^ 2 := by
      ring
    have ha1 : a₁ ^ 2 = (p : ℤ) - b₁ ^ 2 := by linarith
    have ha2 : a₂ ^ 2 = (p : ℤ) - b₂ ^ 2 := by linarith
    rw [h1, ha1, ha2]; ring
  have hcase : ∀ (c₁ d₁ c₂ d₂ : ℤ), (p : ℤ) = c₁ ^ 2 + d₁ ^ 2 →
      (p : ℤ) = c₂ ^ 2 + d₂ ^ 2 → (p : ℤ) ∣ (c₁ * d₂ - d₁ * c₂) →
      (|c₁| = |c₂| ∧ |d₁| = |d₂|) ∨ (|c₁| = |d₂| ∧ |d₁| = |c₂|) := by
    intro c₁ d₁ c₂ d₂ hs1 hs2 ⟨k, hk⟩
    have hbrah : (c₁ * c₂ + d₁ * d₂) ^ 2 + (c₁ * d₂ - d₁ * c₂) ^ 2 = (p : ℤ) ^ 2 := by
      have : (c₁ * c₂ + d₁ * d₂) ^ 2 + (c₁ * d₂ - d₁ * c₂) ^ 2 =
          (c₁ ^ 2 + d₁ ^ 2) * (c₂ ^ 2 + d₂ ^ 2) := by ring
      rw [this, ← hs1, ← hs2, sq]
    rw [hk] at hbrah
    have hp_pos : (0 : ℤ) < (p : ℤ) := by
      have := hp.pos; omega
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_pos
    have hk2_le : (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
      have : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
      nlinarith [sq_nonneg (c₁ * c₂ + d₁ * d₂)]
    have hk2 : k ^ 2 ≤ 1 := by nlinarith
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
      have hlo : -1 ≤ k := by nlinarith
      have hhi : k ≤ 1 := by nlinarith
      omega
    have hc_id : c₁ * (p : ℤ) = c₂ * (c₁ * c₂ + d₁ * d₂) + d₂ * (c₁ * d₂ - d₁ * c₂) := by
      rw [hs2]; ring
    have hd_id : d₁ * (p : ℤ) = d₂ * (c₁ * c₂ + d₁ * d₂) - c₂ * (c₁ * d₂ - d₁ * c₂) := by
      rw [hs2]; ring
    rcases hk_cases with rfl | rfl | rfl
    · left
      simp only [mul_zero] at hk hbrah
      rw [hk, mul_zero, add_zero] at hc_id
      rw [hk, mul_zero, sub_zero] at hd_id
      have hsign : c₁ * c₂ + d₁ * d₂ = (p : ℤ) ∨ c₁ * c₂ + d₁ * d₂ = -(p : ℤ) := by
        have hfac : (c₁ * c₂ + d₁ * d₂ - (p : ℤ)) * (c₁ * c₂ + d₁ * d₂ + (p : ℤ)) = 0 := by
          linarith
        rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith
      rcases hsign with hpos | hneg
      · rw [hpos] at hc_id hd_id
        rw [mul_right_cancel₀ hp_pos.ne' hc_id, mul_right_cancel₀ hp_pos.ne' hd_id]
        exact ⟨rfl, rfl⟩
      · rw [hneg] at hc_id hd_id
        have hc : c₁ = -c₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
        have hd : d₁ = -d₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
        rw [hc, hd, abs_neg, abs_neg]; exact ⟨rfl, rfl⟩
    · right
      have hz : c₁ * c₂ + d₁ * d₂ = 0 := by nlinarith
      rw [hz, mul_zero, zero_add, hk, mul_one] at hc_id
      rw [hz, mul_zero, zero_sub, hk, mul_one] at hd_id
      have hc : c₁ = d₂ := mul_right_cancel₀ hp_pos.ne' hc_id
      have hd : d₁ = -c₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
      rw [hc, hd, abs_neg]; exact ⟨rfl, rfl⟩
    · right
      have hz : c₁ * c₂ + d₁ * d₂ = 0 := by nlinarith
      rw [hz, mul_zero, zero_add, hk] at hc_id
      rw [hz, mul_zero, zero_sub, hk] at hd_id
      have hc : c₁ = -d₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
      have hd : d₁ = c₂ := mul_right_cancel₀ hp_pos.ne' (by linarith)
      rw [hc, hd, abs_neg]; exact ⟨rfl, rfl⟩
  rcases hp_prime_int.dvd_or_dvd hprod with h1 | h2
  · exact hcase a₁ b₁ a₂ b₂ h₁ h₂ h1
  · have h2' : (p : ℤ) ∣ (a₁ * (-b₂) - b₁ * a₂) := by
      have : a₁ * (-b₂) - b₁ * a₂ = -(a₁ * b₂ + b₁ * a₂) := by ring
      rw [this]; exact dvd_neg.mpr h2
    rcases hcase a₁ b₁ a₂ (-b₂) h₁ (by linarith) h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_neg] at hb; exact Or.inl ⟨ha, hb⟩
    · rw [abs_neg] at ha; exact Or.inr ⟨ha, hb⟩

end DiophantineUniqueness


end Papers.arxiv_1810_02599
