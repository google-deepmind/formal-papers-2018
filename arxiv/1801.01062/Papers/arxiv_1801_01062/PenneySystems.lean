module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1801_01062.CanonicalNumberSystems
public import Papers.arxiv_1801_01062.Defs

import Mathlib.Data.Set.Card
import Papers.arxiv_1801_01062.IntegerSystems

/-!
# Penney Numeration Systems, CNS `k`-Block Corollaries, and `k`-Block Unfolding

Penney base `β_P = -1 + i` Canonical Number System instantiation, `k`-block parallel-addition
corollaries on `{-1, 0, 1}` and `{0, 1, 2}`, `1`-block `9`-local integer conversion, complex Penney
alphabet properties and congruence covering modulo `β_P` and `β_P - 1`, `2`-block alphabet
cardinality, and the general `k`-block intra-block locality unfolding bridge from Jan Legerský and
Milena Svobodová, *Construction of Algorithms for Parallel Addition* (`arXiv:1801.01062v2`,
Sections 7.3.3 and 7.4), proved under standard Lean axioms.

## Main declarations

- **Penney base, CNS instantiation, and `k`-block parallel-addition corollaries**: `penneyBase`,
  `penneyBase_sq`, `penneyBase_pow_four`, `minpoly_int_penneyBase`,
  `one_sub_I_eval_penney_minpoly_ne_zero`, `minpoly_int_one_sub_I`, `isExpanding_penneyBase`,
  `natAbs_eval_zero_minpoly_penneyBase`, `natAbs_eval_one_minpoly_penneyBase`,
  `max_eval_minpoly_penneyBase`, `isCanonicalNumberSystem_penneyBase`,
  `penneyBase_exists_allowsKBlockParallelAddition_intIcc_symm`,
  `penneyBase_exists_allowsKBlockParallelAddition_symm`,
  `penneyBase_exists_allowsKBlockParallelAddition_intIcc_nonneg`,
  `penneyBase_exists_allowsKBlockParallelAddition_nonneg`.
- **Penney `1`-block and `2`-block systems**: `penneyIntWeight`, `penneyIntConversion`,
  `penneyIntConversion_isDigitSetConversion_and_local`, `penneyIntConversion_isPLocal`,
  `penneyInt_allowsParallelAdditionZeroAnticipation`, `penneyComplexAlphabet`,
  `card_penneyComplexAlphabet`, `neg_penneyComplexAlphabet`, `penneyComplexAlphabet_mul_self`,
  `coversMod_penneyComplexAlphabet`, `natCard_penneyTwoBlockAlphabet`.
- **`k`-block locality unfolding**: `exists_unfolded_conversion_of_kBlock`,
  `injOn_twoBlock_penneyBase`, `exists_unfolded_conversion_penneyTwoBlock`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 7.3.3 (Remark 7.1, Table 6)**: `isCanonicalNumberSystem_penneyBase`,
  `penneyBase_exists_allowsKBlockParallelAddition_intIcc_symm`,
  `penneyBase_exists_allowsKBlockParallelAddition_symm`,
  `penneyBase_exists_allowsKBlockParallelAddition_intIcc_nonneg`,
  `penneyBase_exists_allowsKBlockParallelAddition_nonneg`, and Table 6 disproofs
  `one_sub_I_eval_penney_minpoly_ne_zero`, `minpoly_int_one_sub_I`.
- **Section 7.4**: Penney base `-1 + i`, `9`-local integer conversion, complex alphabet
  (`#A_P = 5`, `coversMod_penneyComplexAlphabet`), `2`-block alphabet (`#\widetilde{A_{P_2}} = 9`),
  and `12`-local intra-block unfolding (`(10, 1)` on even indices and `(11, 0)` on odd indices).

## Formalization Notes

Table 6 (line 1094) of `arXiv:1801.01062v2` prints `β = 1 - i` alongside `m_β = X^2 + 2X + 2`,
whereas `(1 - i)^2 + 2(1 - i) + 2 = 4 - 4i ≠ 0` (`one_sub_I_eval_penney_minpoly_ne_zero`) and
`minpoly ℤ (1 - i) = X^2 - 2X + 2` (`minpoly_int_one_sub_I`); the Penney base throughout
Sections 7.3.3 and 7.4 is `penneyBase = -1 + i`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Pointwise

/-! ### Section 7.4: Penney Numeration Systems and Penney CNS -/

/-- The Penney complex base `β_P = -1 + i`. -/
noncomputable def penneyBase : ℂ := -1 + Complex.I
theorem penneyBase_def : penneyBase = -1 + Complex.I := rfl

/-- Square of the Penney base: `(-1 + i)^2 = -2i`. -/
theorem penneyBase_sq : penneyBase ^ 2 = -2 * Complex.I := by
  rw [penneyBase_def]; ring_nf; rw [Complex.I_sq]; ring

/-- Fourth power of the Penney base: `(-1 + i)^4 = -4`. -/
theorem penneyBase_pow_four : penneyBase ^ 4 = -4 := by
  calc penneyBase ^ 4 = (penneyBase ^ 2) ^ 2 := by ring
    _ = (-2 * Complex.I) ^ 2 := by rw [penneyBase_sq]
    _ = -4 := by ring_nf; rw [Complex.I_sq]; ring

private lemma penneyBase_quadratic_root : penneyBase ^ 2 + (2 : ℤ) * penneyBase + (2 : ℤ) = 0 := by
  rw [penneyBase_sq, penneyBase_def]; push_cast; ring

/-- The minimal polynomial of `penneyBase` over `ℤ` is `X^2 + 2X + 2`. -/
theorem minpoly_int_penneyBase : minpoly ℤ penneyBase = X ^ 2 + 2 * X + 2 := by
  simpa using (minpoly_int_and_isExpanding_of_quadratic_nonreal (by simp [penneyBase_def])
    penneyBase_quadratic_root).1

/-- Disproof for the Table 6 sign typo `β = 1 - i`: `(1 - i)^2 + 2(1 - i) + 2 = 4 - 4i ≠ 0`. -/
theorem one_sub_I_eval_penney_minpoly_ne_zero :
    (1 - Complex.I) ^ 2 + 2 * (1 - Complex.I) + 2 ≠ 0 := by
  intro h
  have heq : (4 : ℂ) - 4 * Complex.I = 0 := by
    calc (4 : ℂ) - 4 * Complex.I = (1 - Complex.I) ^ 2 + 2 * (1 - Complex.I) + 2 := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := h
  have hre := congrArg Complex.re heq
  simp at hre

/-- The integer minimal polynomial of `1 - i` is `X^2 - 2X + 2`, distinct from `X^2 + 2X + 2`. -/
theorem minpoly_int_one_sub_I : minpoly ℤ (1 - Complex.I) = X ^ 2 - 2 * X + 2 := by
  have hroot : (1 - Complex.I) ^ 2 + (-2 : ℤ) * (1 - Complex.I) + (2 : ℤ) = 0 := by
    ring_nf; rw [Complex.I_sq]; ring
  have h := (minpoly_int_and_isExpanding_of_quadratic_nonreal (by simp) hroot).1
  simpa [sub_eq_add_neg, add_assoc] using h

/-- The Penney base `-1 + i` is an expanding algebraic integer (`|-1 ± i| = √2 > 1`). -/
theorem isExpanding_penneyBase : IsExpanding penneyBase :=
  (minpoly_int_and_isExpanding_of_quadratic_nonreal (by simp [penneyBase_def])
    penneyBase_quadratic_root).2 le_rfl

/-- Absolute constant term `|(minpoly ℤ penneyBase)(0)| = 2` (algebraic norm of `penneyBase`). -/
theorem natAbs_eval_zero_minpoly_penneyBase : ((minpoly ℤ penneyBase).eval 0).natAbs = 2 := by
  rw [minpoly_int_penneyBase]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; decide

/-- Absolute evaluation `|(minpoly ℤ penneyBase)(1)| = 5`. -/
theorem natAbs_eval_one_minpoly_penneyBase : ((minpoly ℤ penneyBase).eval 1).natAbs = 5 := by
  rw [minpoly_int_penneyBase]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; decide

/-- Minimal `1`-block alphabet bound `max |m(0)| |m(1)| = 5` for `penneyBase`. -/
theorem max_eval_minpoly_penneyBase :
    max ((minpoly ℤ penneyBase).eval 0).natAbs ((minpoly ℤ penneyBase).eval 1).natAbs = 5 := by
  rw [natAbs_eval_zero_minpoly_penneyBase, natAbs_eval_one_minpoly_penneyBase]; decide

private def penneyStep (p : ℤ × ℤ) : ℤ × ℤ :=
  let d := (p.1 + p.2) % 2
  let q₂ := -((p.1 + p.2 - d) / 2)
  (p.2 + q₂, q₂)

private lemma penneyStep_box_terminates :
    ∀ a ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ b ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      penneyStep^[8] (a, b) = (0, 0) := by decide

private lemma mem_adjoin_penneyBase_iff (x : ℂ) :
    x ∈ Algebra.adjoin ℤ ({penneyBase} : Set ℂ) ↔
      ∃ a b : ℤ, (a : ℂ) + (b : ℂ) * Complex.I = x := by
  let emb : ℤ × ℤ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  constructor
  · intro hx
    let S : Subalgebra ℤ ℂ :=
      { carrier := {z | ∃ p : ℤ × ℤ, emb p = z}
        mul_mem' := by
          rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
          refine ⟨(a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂), ?_⟩
          dsimp only [emb]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        one_mem' := ⟨(1, 0), by simp [emb]⟩
        add_mem' := by
          rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
          exact ⟨(a₁ + a₂, b₁ + b₂), by dsimp only [emb]; push_cast; ring⟩
        zero_mem' := ⟨(0, 0), by simp [emb]⟩
        algebraMap_mem' := fun n ↦ ⟨(n, 0), by simp [emb]⟩ }
    obtain ⟨⟨a, b⟩, rfl⟩ := Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      (show penneyBase ∈ S from ⟨(-1, 1), by simp [emb, penneyBase_def]⟩)) hx
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    let R := Algebra.adjoin ℤ ({penneyBase} : Set ℂ)
    have hI : Complex.I ∈ R := by
      rw [show Complex.I = penneyBase + 1 by rw [penneyBase_def]; ring]
      exact R.add_mem (Algebra.self_mem_adjoin_singleton ℤ penneyBase) R.one_mem
    exact R.add_mem (R.intCast_mem a) (R.mul_mem (R.intCast_mem b) hI)

/-- The Penney base `β_P = -1 + i` forms a Canonical Number System on `{0, 1}`. -/
theorem isCanonicalNumberSystem_penneyBase : IsCanonicalNumberSystem penneyBase := by
  let emb : ℤ × ℤ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let digit : ℤ × ℤ → ℕ := fun p ↦ ((p.1 + p.2) % 2).toNat
  have hN := natAbs_eval_zero_minpoly_penneyBase
  have hsurj : ∀ x ∈ Algebra.adjoin ℤ ({penneyBase} : Set ℂ), ∃ p : ℤ × ℤ, emb p = x :=
    fun x hx ↦ let ⟨a, b, hab⟩ := (mem_adjoin_penneyBase_iff x).mp hx; ⟨(a, b), hab⟩
  have hdiv_coord : ∀ p : ℤ × ℤ,
      p.1 - ((p.1 + p.2) % 2) = -(penneyStep p).1 - (penneyStep p).2 ∧
        p.2 = (penneyStep p).1 - (penneyStep p).2 := fun p ↦ by dsimp only [penneyStep]; omega
  have hterm : ∀ p : ℤ × ℤ, ∃ m : ℕ, penneyStep^[m] p = (0, 0) := by
    let normP : ℤ × ℤ → ℕ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2).toNat
    suffices h : ∀ n : ℕ, ∀ p : ℤ × ℤ, normP p ≤ n → ∃ m : ℕ, penneyStep^[m] p = (0, 0) from
      fun p ↦ h (normP p) p le_rfl
    intro n; induction n with
    | zero =>
      intro p hp; refine ⟨0, ?_⟩; have h0 : p.1 ^ 2 + p.2 ^ 2 ≤ 0 := Int.toNat_le.mp hp
      dsimp only [Function.iterate_zero_apply]; exact Prod.ext (by nlinarith) (by nlinarith)
    | succ n ih =>
      intro p hp
      by_cases hbox : p.1 ^ 2 + p.2 ^ 2 ≤ 5
      · have ha : p.1 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
          have : -2 ≤ p.1 ∧ p.1 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hb : p.2 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
          have : -2 ≤ p.2 ∧ p.2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        exact ⟨8, penneyStep_box_terminates p.1 ha p.2 hb⟩
      · obtain ⟨hc1, hc2⟩ := hdiv_coord p
        let d := (p.1 + p.2) % 2
        have hd_cases : d = 0 ∨ d = 1 := by
          have := Int.emod_nonneg (p.1 + p.2) (by omega : (2 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos (p.1 + p.2) (by omega : (0 : ℤ) < 2)
          dsimp only [d]; omega
        have hsq : 2 * ((penneyStep p).1 ^ 2 + (penneyStep p).2 ^ 2) =
            (p.1 - d) ^ 2 + p.2 ^ 2 := by dsimp only [d] at hc1 ⊢; rw [hc1, hc2]; ring
        have hlt_int : (penneyStep p).1 ^ 2 + (penneyStep p).2 ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
          rcases hd_cases with hd0 | hd1
          · rw [hd0] at hsq; nlinarith
          · rw [hd1] at hsq
            have hbig : 3 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 := by
              by_contra hsmall
              have : -2 ≤ p.1 ∧ p.1 ≤ 0 := ⟨by nlinarith, by nlinarith⟩
              have : -1 ≤ p.2 ∧ p.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
              exact hbox (by nlinarith)
            nlinarith
        have hlt_nat : normP (penneyStep p) < normP p := by
          dsimp only [normP]
          have : 0 ≤ (penneyStep p).1 ^ 2 + (penneyStep p).2 ^ 2 := by positivity
          have : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
          omega
        obtain ⟨m, hm⟩ := ih (penneyStep p) (by omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  refine isCanonicalNumberSystem_of_radixStep emb (0, 0) digit penneyStep
    isExpanding_penneyBase.isIntegral isExpanding_penneyBase.ne_zero (by rw [hN]; omega)
    (by simp [emb]) (by decide) hsurj (fun p ↦ ?_) (fun p ↦ ?_)
    (fun {d₁ d₂ q₁ q₂} hd₁ hd₂ heq ↦ ?_) hterm
  · rw [hN, ← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_lt_of_pos _ (by omega)
  · obtain ⟨hc1, hc2⟩ := hdiv_coord p
    have hd_cast : ((digit p : ℕ) : ℂ) = (((p.1 + p.2) % 2 : ℤ) : ℂ) := by
      dsimp only [digit]; exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [hd_cast]; dsimp only [emb]; rw [penneyBase_def]
    have hc1C : (p.1 : ℂ) - (((p.1 + p.2) % 2 : ℤ) : ℂ) =
        -((penneyStep p).1 : ℂ) - ((penneyStep p).2 : ℂ) := by exact_mod_cast hc1
    have hc2C : (p.2 : ℂ) = ((penneyStep p).1 : ℂ) - ((penneyStep p).2 : ℂ) := by
      exact_mod_cast hc2
    linear_combination hc1C + Complex.I * hc2C - ((penneyStep p).2 : ℂ) * Complex.I_sq
  · rw [hN] at hd₁ hd₂
    have hre : (d₁ : ℤ) - q₁.1 - q₁.2 = (d₂ : ℤ) - q₂.1 - q₂.2 := by
      have h := congrArg Complex.re heq; simp [emb, penneyBase_def] at h
      exact_mod_cast (by linarith : (d₁ : ℝ) - q₁.1 - q₁.2 = (d₂ : ℝ) - q₂.1 - q₂.2)
    have him : q₁.1 - q₁.2 = q₂.1 - q₂.2 := by
      have h := congrArg Complex.im heq; simp [emb, penneyBase_def] at h
      exact_mod_cast (by linarith : (q₁.1 : ℝ) - q₁.2 = q₂.1 - q₂.2)
    omega

/-- Block parallel addition in `penneyBase` is possible on the symmetric consecutive integer
alphabet `Int.cast '' Set.Icc (-1) 1`. -/
theorem penneyBase_exists_allowsKBlockParallelAddition_intIcc_symm :
    ∃ k : ℕ, AllowsKBlockParallelAddition penneyBase (((↑) : ℤ → ℂ) '' Set.Icc (-1) 1) k := by
  have h := isCanonicalNumberSystem_penneyBase.exists_allowsKBlockParallelAddition.2
  have h1 : -(((minpoly ℤ penneyBase).eval 0).natAbs : ℤ) + 1 = -1 := by
    rw [natAbs_eval_zero_minpoly_penneyBase]; norm_num
  have h2 : (((minpoly ℤ penneyBase).eval 0).natAbs : ℤ) - 1 = 1 := by
    rw [natAbs_eval_zero_minpoly_penneyBase]; norm_num
  simpa only [h1, h2] using h

/-- Block parallel addition in `penneyBase` is possible on the `3`-digit symmetric alphabet
`{-1, 0, 1}`. -/
theorem penneyBase_exists_allowsKBlockParallelAddition_symm :
    ∃ k : ℕ, AllowsKBlockParallelAddition penneyBase {(-1 : ℂ), 0, 1} k := by
  have hset : (((↑) : ℤ → ℂ) '' Set.Icc (-1) 1) = {(-1 : ℂ), 0, 1} := by
    ext x; simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, ⟨hl, hu⟩, rfl⟩
      have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      rcases hz with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨-1, ⟨by omega, by omega⟩, by simp⟩
      · exact ⟨0, ⟨by omega, by omega⟩, by simp⟩
      · exact ⟨1, ⟨by omega, by omega⟩, by simp⟩
  rw [← hset]
  exact penneyBase_exists_allowsKBlockParallelAddition_intIcc_symm

/-- Block parallel addition in `penneyBase` is possible on the nonnegative consecutive integer
alphabet `Int.cast '' Set.Icc 0 2`. -/
theorem penneyBase_exists_allowsKBlockParallelAddition_intIcc_nonneg :
    ∃ k : ℕ, AllowsKBlockParallelAddition penneyBase (((↑) : ℤ → ℂ) '' Set.Icc 0 2) k := by
  have h := isCanonicalNumberSystem_penneyBase.exists_allowsKBlockParallelAddition.1
  have h1 : 2 * (((minpoly ℤ penneyBase).eval 0).natAbs : ℤ) - 2 = 2 := by
    rw [natAbs_eval_zero_minpoly_penneyBase]; norm_num
  simpa only [h1] using h

/-- Block parallel addition in `penneyBase` is possible on the `3`-digit nonnegative alphabet
`{0, 1, 2}`. -/
theorem penneyBase_exists_allowsKBlockParallelAddition_nonneg :
    ∃ k : ℕ, AllowsKBlockParallelAddition penneyBase {(0 : ℂ), 1, 2} k := by
  have hset : (((↑) : ℤ → ℂ) '' Set.Icc 0 2) = {(0 : ℂ), 1, 2} := by
    ext x; simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, ⟨hl, hu⟩, rfl⟩
      have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hz with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, ⟨by omega, by omega⟩, by simp⟩
      · exact ⟨1, ⟨by omega, by omega⟩, by simp⟩
      · exact ⟨2, ⟨by omega, by omega⟩, by simp⟩
  rw [← hset]
  exact penneyBase_exists_allowsKBlockParallelAddition_intIcc_nonneg

/-! ### Section 7.4.1 & 7.4.2: Penney `1`-Block Integer and Complex Alphabets -/

/-- Stride-`4` weight function for `1`-block parallel addition on `(penneyBase, {-2, -1, 0, 1, 2})`
derived from base `-4`. -/
noncomputable def penneyIntWeight (w₀ w₄ : ℂ) : ℂ :=
  if w₀.re ≤ -3 ∨ (w₀ = -2 ∧ 2 ≤ w₄.re) then 1
  else if 3 ≤ w₀.re ∨ (w₀ = 2 ∧ w₄.re ≤ -2) then -1 else 0
theorem penneyIntWeight_def (w₀ w₄ : ℂ) : penneyIntWeight w₀ w₄ =
    if w₀.re ≤ -3 ∨ (w₀ = -2 ∧ 2 ≤ w₄.re) then 1
    else if 3 ≤ w₀.re ∨ (w₀ = 2 ∧ w₄.re ≤ -2) then -1 else 0 := rfl

/-- Explicit `9`-local parallel conversion `z_j = w_j + q_{j-4} + 4 q_j` on
`(penneyBase, {-2, -1, 0, 1, 2})`. -/
noncomputable def penneyIntConversion (w : ℤ → ℂ) (j : ℤ) : ℂ :=
  w j + penneyIntWeight (w (j - 4)) (w (j - 8)) + 4 * penneyIntWeight (w j) (w (j - 4))
theorem penneyIntConversion_def (w : ℤ → ℂ) (j : ℤ) : penneyIntConversion w j =
    w j + penneyIntWeight (w (j - 4)) (w (j - 8)) + 4 * penneyIntWeight (w j) (w (j - 4)) := rfl
@[simp, grind =] theorem penneyIntConversion_apply (w : ℤ → ℂ) (j : ℤ) : penneyIntConversion w j =
    w j + penneyIntWeight (w (j - 4)) (w (j - 8)) + 4 * penneyIntWeight (w j) (w (j - 4)) := rfl

/-- `penneyIntConversion` is an `(8, 0)`-local (`9`-local) digit set conversion from `A + A` to `A`
on `(penneyBase, {-2, -1, 0, 1, 2})`. -/
theorem penneyIntConversion_isDigitSetConversion_and_local :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-2) 2
    IsDigitSetConversion penneyBase (A + A) A penneyIntConversion ∧
      IsLocalWith 8 0 (A + A) A penneyIntConversion := by
  intro A
  have h0A : (0 : ℂ) ∈ A := ⟨0, ⟨by omega, by omega⟩, by simp⟩
  have hwf : IsWeightFunction (penneyBase ^ 4) A (A + A) {-1, 0, 1} 2
      (negIntInteriorWeight 4 2) := by
    rw [penneyBase_pow_four]
    simpa [A] using
      (negIntInterior_isWeightFunction (b := 4) (d := 2) (by omega) (by omega) (by omega)).2
  obtain ⟨hconv, hloc⟩ := isDigitSetConversion_and_isLocalWith_strideConversion (by omega : 0 < 4)
    isExpanding_penneyBase.ne_zero h0A (by simpa using Set.add_mem_add h0A h0A) hwf
  have hmem_int : ∀ x ∈ A + A, ∃ k : ℤ, x = (k : ℂ) := by
    rintro _ ⟨_, ⟨k₁, _, rfl⟩, _, ⟨k₂, _, rfl⟩, rfl⟩; exact ⟨k₁ + k₂, by push_cast; rfl⟩
  have hq_eq : ∀ {x₀ x₄ : ℂ} (u : Fin 2 → ℂ), x₀ ∈ A + A → x₄ ∈ A + A → u 0 = x₀ → u 1 = x₄ →
      penneyIntWeight x₀ x₄ = negIntInteriorWeight 4 2 u := by
    intro x₀ x₄ u hx₀ hx₄ hu0 hu1
    obtain ⟨k₀, rfl⟩ := hmem_int x₀ hx₀; obtain ⟨k₄, rfl⟩ := hmem_int x₄ hx₄
    dsimp only [penneyIntWeight, negIntInteriorWeight_apply]; rw [hu0, hu1]
    simp only [Complex.intCast_re, Nat.cast_ofNat]; norm_num; norm_cast; split_ifs <;> omega
  have heq_on : ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) →
      penneyIntConversion w = strideConversion penneyBase 4 2 (negIntInteriorWeight 4 2) w :=
    fun w hw ↦ funext fun j ↦ by
      rw [penneyIntConversion_apply, strideConversion_apply, penneyBase_pow_four,
        hq_eq (fun i ↦ w (j - ((i.1 + 1) * 4 : ℕ))) (hw (j - 4)) (hw (j - 8)) rfl rfl,
        hq_eq (fun i ↦ w (j - (i.1 * 4 : ℕ))) (hw j) (hw (j - 4)) (congrArg w (sub_zero j)) rfl]
      ring
  obtain ⟨_, _, hmem_s, hconv_s⟩ := isDigitSetConversion_iff.mp hconv
  obtain ⟨φ_loc, hloc_mem, hloc_eq⟩ := isLocalWith_iff.mp hloc
  exact ⟨isDigitSetConversion_iff.mpr ⟨h0A, by simpa using Set.add_mem_add h0A h0A,
    fun w hw j ↦ heq_on w hw ▸ hmem_s w hw j,
    fun w hw hsupp ↦ heq_on w hw ▸ hconv_s w hw hsupp⟩,
    isLocalWith_iff.mpr ⟨φ_loc, hloc_mem, fun w hw j ↦ (congrFun (heq_on w hw) j).trans
      (hloc_eq w hw j)⟩⟩

/-- `penneyIntConversion` is `9`-local on `A + A → A` for `A = {-2, -1, 0, 1, 2}`. -/
theorem penneyIntConversion_isPLocal :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-2) 2
    IsPLocal 9 (A + A) A penneyIntConversion :=
  isPLocal_iff.mpr ⟨8, 0, rfl, penneyIntConversion_isDigitSetConversion_and_local.2⟩

/-- `(penneyBase, {-2, -1, 0, 1, 2})` allows zero-anticipation parallel addition. -/
theorem penneyInt_allowsParallelAdditionZeroAnticipation :
    AllowsParallelAdditionZeroAnticipation penneyBase (((↑) : ℤ → ℂ) '' Set.Icc (-2) 2) :=
  let ⟨hconv, hloc⟩ := penneyIntConversion_isDigitSetConversion_and_local
  allowsParallelAdditionZeroAnticipation_iff.mpr ⟨penneyIntConversion, 8, hconv, hloc⟩

/-- The `5`-element complex Penney alphabet `{0, 1, -1, i, -i}`. -/
noncomputable def penneyComplexAlphabet : Finset ℂ := {0, 1, -1, Complex.I, -Complex.I}
theorem penneyComplexAlphabet_def :
    penneyComplexAlphabet = {0, 1, -1, Complex.I, -Complex.I} := rfl

/-- `penneyComplexAlphabet` has cardinality `5`. -/
theorem card_penneyComplexAlphabet : penneyComplexAlphabet.card = 5 := by
  rw [penneyComplexAlphabet_def,
    Finset.card_insert_of_notMem (by simp [Complex.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Complex.ext_iff]; norm_num),
    Finset.card_insert_of_notMem (by simp [Complex.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Complex.ext_iff]; norm_num), Finset.card_singleton]

/-- `penneyComplexAlphabet` is centrally symmetric. -/
theorem neg_penneyComplexAlphabet :
    -(penneyComplexAlphabet : Set ℂ) = penneyComplexAlphabet := by
  have hcl : ∀ y ∈ (penneyComplexAlphabet : Set ℂ), -y ∈ (penneyComplexAlphabet : Set ℂ) := by
    simp only [penneyComplexAlphabet_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro y (rfl | rfl | rfl | rfl | rfl) <;> simp
  exact Set.Subset.antisymm (fun x hx ↦ by simpa using hcl (-x) hx) fun x hx ↦ hcl x hx

/-- `penneyComplexAlphabet` is closed under multiplication: `A_P * A_P = A_P`. -/
theorem penneyComplexAlphabet_mul_self :
    (penneyComplexAlphabet : Set ℂ) * (penneyComplexAlphabet : Set ℂ) =
      penneyComplexAlphabet := by
  refine Set.Subset.antisymm ?_ fun x hx ↦
    ⟨1, by simp [penneyComplexAlphabet_def], x, hx, one_mul x⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [penneyComplexAlphabet_def, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp

/-- `penneyComplexAlphabet = {0, 1, -1, i, -i}` covers all congruence classes modulo `penneyBase`
and modulo `penneyBase - 1` in `ℤ[penneyBase]`. -/
theorem coversMod_penneyComplexAlphabet :
    CoversMod penneyBase (Algebra.adjoin ℤ ({penneyBase} : Set ℂ)).toSubring
      (penneyComplexAlphabet : Set ℂ) ∧
    CoversMod (penneyBase - 1) (Algebra.adjoin ℤ ({penneyBase} : Set ℂ)).toSubring
      (penneyComplexAlphabet : Set ℂ) := by
  constructor
  · intro x hx
    obtain ⟨a, b, rfl⟩ := (mem_adjoin_penneyBase_iff x).mp hx
    let r : ℤ := (a + b) % 2
    let k : ℤ := (a + b) / 2
    have hr_cases : r = 0 ∨ r = 1 := by
      have := Int.emod_nonneg (a + b) (by omega : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (a + b) (by omega : (0 : ℤ) < 2)
      dsimp only [r]; omega
    have hr_mem : (r : ℂ) ∈ (penneyComplexAlphabet : Set ℂ) := by
      rcases hr_cases with hr | hr <;> simp [hr, penneyComplexAlphabet_def]
    let q : ℂ := ((b - k : ℤ) : ℂ) + ((-k : ℤ) : ℂ) * Complex.I
    refine ⟨(r : ℂ), hr_mem, q, (mem_adjoin_penneyBase_iff q).mpr ⟨b - k, -k, rfl⟩, ?_⟩
    have hreC : (a : ℂ) = (r : ℂ) - ((b - k : ℤ) : ℂ) - ((-k : ℤ) : ℂ) := by
      exact_mod_cast (show a = r - (b - k) - (-k) by dsimp only [r, k]; omega)
    have himC : (b : ℂ) = ((b - k : ℤ) : ℂ) - ((-k : ℤ) : ℂ) := by
      exact_mod_cast (show b = (b - k) - (-k) by omega)
    rw [penneyBase_def]; dsimp only [q]
    linear_combination hreC + Complex.I * himC - ((-k : ℤ) : ℂ) * Complex.I_sq
  · intro x hx
    obtain ⟨a, b, rfl⟩ := (mem_adjoin_penneyBase_iff x).mp hx
    let m : ℤ := (a + 2 * b) % 5
    let c : ℤ × ℤ :=
      if m = 0 then (0, 0) else if m = 1 then (1, 0) else if m = 2 then (0, 1)
      else if m = 3 then (0, -1) else (-1, 0)
    let d : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      have := Int.emod_nonneg (a + 2 * b) (by omega : (5 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (a + 2 * b) (by omega : (0 : ℤ) < 5)
      dsimp only [m]; omega
    have hd_mem : d ∈ (penneyComplexAlphabet : Set ℂ) := by
      rcases hm_cases with hm | hm | hm | hm | hm <;> simp [d, c, hm, penneyComplexAlphabet_def]
    let v : ℤ := -((a - c.1) + 2 * (b - c.2)) / 5
    let u : ℤ := (b - c.2) + 2 * v
    let q : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    refine ⟨d, hd_mem, q, (mem_adjoin_penneyBase_iff q).mpr ⟨u, v, rfl⟩, ?_⟩
    have hdiv5 : ((a - c.1) + 2 * (b - c.2)) % 5 = 0 := by
      dsimp only [c, m]; split_ifs <;> omega
    have hreC : (a : ℂ) = (c.1 : ℂ) - 2 * (u : ℂ) - (v : ℂ) := by
      exact_mod_cast (show a = c.1 - 2 * u - v by dsimp only [u, v]; omega)
    have himC : (b : ℂ) = (c.2 : ℂ) + (u : ℂ) - 2 * (v : ℂ) := by
      exact_mod_cast (show b = c.2 + u - 2 * v by dsimp only [u]; omega)
    rw [penneyBase_def]; dsimp only [d, q]
    linear_combination hreC + Complex.I * himC - (v : ℂ) * Complex.I_sq

/-- The `2`-block digit evaluation `(a₀, a₁) ↦ a₀ + a₁ * penneyBase` is injective on `{-1, 0, 1}^2`.
-/
theorem injOn_twoBlock_penneyBase :
    Set.InjOn (fun a : Fin 2 → ℂ ↦ ∑ m : Fin 2, a m * penneyBase ^ m.1)
      {a | ∀ m, a m ∈ ({(-1 : ℂ), 0, 1} : Set ℂ)} := by
  intro a ha b hb hab
  have him0 : ∀ x ∈ ({(-1 : ℂ), 0, 1} : Set ℂ), x.im = 0 := by
    rintro x (rfl | rfl | rfl) <;> simp
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at hab
  have him_eq := congrArg Complex.im hab
  simp only [penneyBase_def, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im,
    Complex.I_im, him0 (a 0) (ha 0), him0 (a 1) (ha 1), him0 (b 0) (hb 0),
    him0 (b 1) (hb 1)] at him_eq
  have h1 : a 1 = b 1 := Complex.ext (by linarith) (by rw [him0 (a 1) (ha 1), him0 (b 1) (hb 1)])
  have h0 : a 0 = b 0 := add_right_cancel (by rwa [h1] at hab)
  ext m; fin_cases m; exacts [h0, h1]

/-- The `2`-block Penney alphabet over `{-1, 0, 1}` has cardinality `9`. -/
theorem natCard_penneyTwoBlockAlphabet :
    Nat.card (kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2) = 9 := by
  let S : Finset ℂ := {-1, 0, 1}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  let f : (Fin 2 → ℂ) → ℂ := fun a ↦ ∑ m : Fin 2, a m * penneyBase ^ m.1
  let P : Finset (Fin 2 → ℂ) := Fintype.piFinset fun _ : Fin 2 ↦ S
  have hS_set : (S : Set ℂ) = {(-1 : ℂ), 0, 1} := by simp [S]
  have hinj : Set.InjOn f (P : Set (Fin 2 → ℂ)) := fun a ha b hb hab ↦
    injOn_twoBlock_penneyBase (fun m ↦ by rw [← hS_set]; exact Fintype.mem_piFinset.mp ha m)
      (fun m ↦ by rw [← hS_set]; exact Fintype.mem_piFinset.mp hb m) hab
  have hset : ((P.image f : Finset ℂ) : Set ℂ) =
      kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2 := by
    ext x; simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      mem_kBlockAlphabet_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun j ↦ if hj : j < 2 then a ⟨j, hj⟩ else 0, fun j hj ↦ ?_, ?_⟩
      · simp only [hj, ↓reduceDIte]; rw [← hS_set]; exact ha ⟨j, hj⟩
      · rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [m.2]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun m ↦ a m.1, fun m ↦ ?_, Fin.sum_univ_eq_sum_range (fun j ↦ a j * penneyBase ^ j) 2⟩
      rw [← Finset.mem_coe, hS_set]; exact ha m.1 m.2
  rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, hScard]; norm_num

/-! ### Section 7.4.3: `k`-Block Intra-Block Locality Unfolding Bridge -/

/-- Unfolding an `(r, 0)`-local `k`-block digit set conversion in base `β ^ k` (when `k`-digit
evaluation is injective on `A^k`) yields a digit set conversion `φ` in base `β` computed at each
intra-block residue `s : Fin k` by a window `ψ s` of length `k * (r + 1)` with memory `k * r + s`
and anticipation `k - 1 - s`. -/
theorem exists_unfolded_conversion_of_kBlock {β : ℂ} {A : Set ℂ} {k r : ℕ}
    (hk : 0 < k) (hβ : β ≠ 0) (h0A : (0 : ℂ) ∈ A)
    (hinj : Set.InjOn (fun a : Fin k → ℂ ↦ ∑ m : Fin k, a m * β ^ m.1) {a | ∀ m, a m ∈ A})
    {φ_tilde : (ℤ → ℂ) → (ℤ → ℂ)}
    (hconv : IsDigitSetConversion (β ^ k)
      (kBlockAlphabet β A k + kBlockAlphabet β A k) (kBlockAlphabet β A k) φ_tilde)
    (hloc : IsLocalWith r 0
      (kBlockAlphabet β A k + kBlockAlphabet β A k) (kBlockAlphabet β A k) φ_tilde) :
    ∃ (φ : (ℤ → ℂ) → (ℤ → ℂ)) (ψ : Fin k → (Fin (k * (r + 1)) → ℂ) → ℂ),
      IsDigitSetConversion β (A + A) A φ ∧
      (∀ (s : Fin k) (u : Fin (k * (r + 1)) → ℂ), (∀ i, u i ∈ A + A) → ψ s u ∈ A) ∧
      ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) → ∀ (q : ℤ) (s : Fin k),
        (k * r + s.1) + (k - 1 - s.1) + 1 = k * (r + 1) ∧
          φ w (q * (k : ℤ) + s.1) =
            ψ s (fun i ↦ w (q * (k : ℤ) + s.1 + ((k - 1 - s.1 : ℕ) : ℤ) - i.1)) := by
  classical
  let AK := kBlockAlphabet β A k
  have hkZ : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have hk0 : (k : ℤ) ≠ 0 := hkZ.ne'
  have hmem_AK : ∀ x : ℂ, x ∈ AK ↔ ∃ a : Fin k → ℂ, (∀ m, a m ∈ A) ∧
      x = ∑ m : Fin k, a m * β ^ m.1 := fun x ↦ by
    rw [mem_kBlockAlphabet_iff]; constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun m ↦ a m.1, fun m ↦ ha m.1 m.2,
        (Fin.sum_univ_eq_sum_range (fun j ↦ a j * β ^ j) k).symm⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun j ↦ if hj : j < k then a ⟨j, hj⟩ else 0,
        fun j hj ↦ by simp [hj, ha ⟨j, hj⟩], ?_⟩
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [m.2]
  have hsum_mem_AK2 : ∀ f : Fin k → ℂ, (∀ m, f m ∈ A + A) →
      (∑ m : Fin k, f m * β ^ m.1) ∈ AK + AK := fun f hf ↦ by
    choose x hx y hy hxy using hf
    refine ⟨∑ m : Fin k, x m * β ^ m.1, (hmem_AK _).mpr ⟨x, hx, rfl⟩,
      ∑ m : Fin k, y m * β ^ m.1, (hmem_AK _).mpr ⟨y, hy, rfl⟩, ?_⟩
    dsimp only at hxy ⊢; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← add_mul, hxy m]
  let decode : ℂ → Fin k → ℂ := fun x ↦
    if hx : x ∈ AK then Classical.choose ((hmem_AK x).mp hx) else 0
  have hdecode_mem : ∀ x ∈ AK, ∀ m : Fin k, decode x m ∈ A := fun x hx m ↦ by
    simp only [decode, hx, ↓reduceDIte]
    exact (Classical.choose_spec ((hmem_AK x).mp hx)).1 m
  have hdecode_sum : ∀ x ∈ AK, ∑ m : Fin k, decode x m * β ^ m.1 = x := fun x hx ↦ by
    simp only [decode, hx, ↓reduceDIte]
    exact (Classical.choose_spec ((hmem_AK x).mp hx)).2.symm
  have hdecode_zero : decode 0 = 0 := by
    have h0AK : (0 : ℂ) ∈ AK := zero_mem_kBlockAlphabet h0A k
    exact hinj (fun m ↦ hdecode_mem 0 h0AK m) (fun _ ↦ h0A) (by simp [hdecode_sum 0 h0AK])
  let rem : ℤ → Fin k := fun j ↦ ⟨(j % (k : ℤ)).toNat, by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg j hk0)]
    exact Int.emod_lt_of_pos j hkZ⟩
  let emb : ℤ × Fin k → ℤ := fun p ↦ p.1 * (k : ℤ) + p.2.1
  have hemb_div : ∀ (q : ℤ) (s : Fin k), emb (q, s) / (k : ℤ) = q := fun q s ↦ by
    have hs0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg s.1) (Nat.cast_lt.mpr s.2)
    simpa [emb, add_comm, hs0] using Int.add_mul_ediv_right (s.1 : ℤ) q hk0
  have hemb_rem : ∀ (q : ℤ) (s : Fin k), rem (emb (q, s)) = s := fun q s ↦ Fin.ext <| by
    dsimp only [rem]
    rw [show emb (q, s) = (s.1 : ℤ) + q * k by simp [emb, add_comm], Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Nat.cast_nonneg s.1) (Nat.cast_lt.mpr s.2), Int.toNat_natCast]
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦
    Prod.ext (by rw [← hemb_div p₁.1 p₁.2, h, hemb_div p₂.1 p₂.2])
      (by rw [← hemb_rem p₁.1 p₁.2, h, hemb_rem p₂.1 p₂.2])
  have hemb_surj : ∀ j : ℤ, emb (j / (k : ℤ), rem j) = j := fun j ↦ by
    simp only [emb, rem, Int.toNat_of_nonneg (Int.emod_nonneg j hk0)]
    exact Int.ediv_mul_add_emod j k
  let fold : (ℤ → ℂ) → (ℤ → ℂ) := fun u q ↦ ∑ m : Fin k, u (emb (q, m)) * β ^ m.1
  have heval_fold : ∀ u : ℤ → ℂ, (Function.support u).Finite →
      (Function.support (fold u)).Finite ∧ evalSeq β u = evalSeq (β ^ k) (fold u) := by
    intro u hu
    let S : Finset ℤ := hu.toFinset.image (· / (k : ℤ))
    let T : Finset ℤ := (S ×ˢ Finset.univ).image emb
    have huT : Function.support u ⊆ (T : Set ℤ) := fun j hj ↦ Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(j / (k : ℤ), rem j), Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨j, (Set.Finite.mem_toFinset hu).mpr hj, rfl⟩,
          Finset.mem_univ _⟩, hemb_surj j⟩)
    have hfoldS : Function.support (fold u) ⊆ (S : Set ℤ) := fun q hq ↦ by
      by_contra hnot
      refine hq (Finset.sum_eq_zero fun m _ ↦ ?_)
      have hu0 : u (emb (q, m)) = 0 := Function.notMem_support.mp fun hne ↦
        hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨emb (q, m), (Set.Finite.mem_toFinset hu).mpr hne, hemb_div q m⟩))
      simp [hu0]
    refine ⟨S.finite_toSet.subset hfoldS, ?_⟩
    rw [evalSeq_eq_sum_of_finite_support huT, evalSeq_eq_sum_of_finite_support hfoldS,
      Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [emb]
    rw [zpow_add₀ hβ, mul_comm q (k : ℤ), zpow_mul, zpow_natCast, zpow_natCast]; ring
  obtain ⟨_, _, hφt_mem, hφt_conv⟩ := isDigitSetConversion_iff.mp hconv
  obtain ⟨φ_loc, hloc_mem, hloc_eq⟩ := isLocalWith_iff.mp hloc
  let φ : (ℤ → ℂ) → (ℤ → ℂ) := fun w j ↦ decode (φ_tilde (fold w) (j / (k : ℤ))) (rem j)
  let ψ : Fin k → (Fin (k * (r + 1)) → ℂ) → ℂ := fun s u ↦
    decode (φ_loc (fun d : Fin (r + 0 + 1) ↦
      ∑ m : Fin k, u ⟨d.1 * k + (k - 1 - m.1), by
        have hd := d.2; have hm := m.2
        have h1 : k - 1 - m.1 < k := by omega
        have h2 : d.1 * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
        linarith [Nat.mul_comm r k, Nat.mul_succ k r]⟩ * β ^ m.1)) s
  have hfold_w_mem : ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) → ∀ q : ℤ, fold w q ∈ AK + AK :=
    fun w hw q ↦ hsum_mem_AK2 (fun m ↦ w (emb (q, m))) fun m ↦ hw _
  refine ⟨φ, ψ, isDigitSetConversion_iff.mpr ⟨h0A, by simpa using Set.add_mem_add h0A h0A,
    fun w hw j ↦ hdecode_mem _ (hφt_mem (fold w) (hfold_w_mem w hw) _) _,
    fun w hw hsupp ↦ ?_⟩, fun s u hu ↦ ?_, fun w hw q s ↦ ?_⟩
  · obtain ⟨hfold_supp, heval_w⟩ := heval_fold w hsupp
    obtain ⟨hW_supp, heval_W⟩ := hφt_conv (fold w) (hfold_w_mem w hw) hfold_supp
    let T' : Finset ℤ := (hW_supp.toFinset ×ˢ Finset.univ).image emb
    have hφ_sub : Function.support (φ w) ⊆ (T' : Set ℤ) := fun j hj ↦ by
      by_contra hnot
      have hW0 : φ_tilde (fold w) (j / (k : ℤ)) = 0 := Function.notMem_support.mp fun hne ↦
        hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(j / (k : ℤ), rem j),
          Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset hW_supp).mpr hne, Finset.mem_univ _⟩,
          hemb_surj j⟩))
      exact hj (by simp [φ, hW0, hdecode_zero])
    have hφ_supp : (Function.support (φ w)).Finite := T'.finite_toSet.subset hφ_sub
    obtain ⟨_, heval_φ⟩ := heval_fold (φ w) hφ_supp
    have hfold_φ : fold (φ w) = φ_tilde (fold w) := funext fun q ↦ by
      have hterms : ∀ m : Fin k, φ w (emb (q, m)) = decode (φ_tilde (fold w) q) m := fun m ↦ by
        simp only [φ, hemb_div, hemb_rem]
      dsimp only [fold]; simp only [hterms]
      exact hdecode_sum _ (hφt_mem (fold w) (hfold_w_mem w hw) q)
    exact ⟨hφ_supp, heval_w.trans (heval_W.trans (hfold_φ ▸ heval_φ.symm))⟩
  · exact hdecode_mem _ (hloc_mem _ fun d ↦ hsum_mem_AK2 _ fun m ↦ hu _) s
  · refine ⟨by have := s.2; have h1 : s.1 + (k - 1 - s.1) + 1 = k := by omega
               linarith [Nat.mul_succ k r], ?_⟩
    change φ w (emb (q, s)) = _
    simp only [φ, hemb_div, hemb_rem]
    rw [hloc_eq (fold w) (hfold_w_mem w hw) q]
    dsimp only [ψ]; congr 2; ext d; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2
    have hs_eq : (s.1 : ℤ) + ((k - 1 - s.1 : ℕ) : ℤ) = (k : ℤ) - 1 := by have := s.2; omega
    have hm_eq : ((k - 1 - m.1 : ℕ) : ℤ) = (k : ℤ) - 1 - m.1 := by have := m.2; omega
    dsimp only [emb]; push_cast; linear_combination -hs_eq + hm_eq

/-- Specialization of `exists_unfolded_conversion_of_kBlock` to `(penneyBase, {-1, 0, 1})` with
`k = 2` and `r = 5`: any `(5, 0)`-local `2`-block conversion unfolds to a `12`-local conversion in
base `penneyBase` with `(10, 1)` locality on even indices and `(11, 0)` locality on odd indices. -/
theorem exists_unfolded_conversion_penneyTwoBlock {φ_tilde : (ℤ → ℂ) → (ℤ → ℂ)}
    (hconv : IsDigitSetConversion (penneyBase ^ 2)
      (kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2 + kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2)
      (kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2) φ_tilde)
    (hloc : IsLocalWith 5 0
      (kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2 + kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2)
      (kBlockAlphabet penneyBase {(-1 : ℂ), 0, 1} 2) φ_tilde) :
    let A : Set ℂ := {(-1 : ℂ), 0, 1}
    ∃ (φ : (ℤ → ℂ) → (ℤ → ℂ)) (ψ₀ ψ₁ : (Fin 12 → ℂ) → ℂ),
      IsDigitSetConversion penneyBase (A + A) A φ ∧
      (∀ u : Fin 12 → ℂ, (∀ i, u i ∈ A + A) → ψ₀ u ∈ A) ∧
      (∀ u : Fin 12 → ℂ, (∀ i, u i ∈ A + A) → ψ₁ u ∈ A) ∧
      ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) → ∀ q : ℤ,
        φ w (2 * q) = ψ₀ (fun i : Fin (10 + 1 + 1) ↦ w (2 * q + (1 : ℕ) - i.1)) ∧
          φ w (2 * q + 1) = ψ₁ (fun i : Fin (11 + 0 + 1) ↦ w (2 * q + 1 + (0 : ℕ) - i.1)) := by
  intro A
  obtain ⟨φ, ψ, hφ_conv, hψ_mem, hψ_eq⟩ := exists_unfolded_conversion_of_kBlock (by omega : 0 < 2)
    isExpanding_penneyBase.ne_zero (by simp) injOn_twoBlock_penneyBase hconv hloc
  refine ⟨φ, ψ 0, ψ 1, hφ_conv, hψ_mem 0, hψ_mem 1, fun w hw q ↦ ⟨?_, ?_⟩⟩
  · simpa [mul_comm] using (hψ_eq w hw q 0).2
  · simpa [mul_comm] using (hψ_eq w hw q 1).2

end Papers.arxiv_1801_01062
