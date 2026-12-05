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

public import Papers.arxiv_1801_01062.Defs

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Integer and Root-of-Integer Parallel Addition Systems

Weight functions, boundary counterexamples, stride-`ℓ` local conversions, and base invariants for
integer and root-of-integer numeration systems (`arXiv:1801.01062v2`, Sections 7.1–7.3), proved
under standard Lean axioms.

## Main declarations

- **Integer bases**: `minpoly_int_intCast`, `isExpanding_intCast_of_two_le`, `avizienisWeight`,
  `avizienis_isWeightFunction`, `avizienis_allowsParallelAdditionZeroAnticipation`,
  `avizienis_allowsParallelAddition`, `parhamiInteriorWeight`, `parhamiInterior_isWeightFunction`,
  `chowRobertson_isWeightFunction`, `parhamiNonnegWeight`, `parhamiNonneg_isWeightFunction`,
  `parhami_isWeightFunction`, `parhami_allowsParallelAdditionZeroAnticipation`.
- **Negative integer bases**: `negIntInteriorWeight`, `negIntInterior_isWeightFunction`,
  `negIntNonnegWeight`, `negIntNonneg_isWeightFunction`, `negInt_isWeightFunction`,
  `negInt_allowsParallelAdditionZeroAnticipation`, `negIntNonneg_subset_of_isWeightCoeffSet`,
  `negIntNonneg_not_three_elem_isWeightCoeffSet`.
- **Quadratic bases & stride-`ℓ` conversions**: `minpoly_int_and_isExpanding_of_quadratic_nonreal`,
  `strideConversion`, `isDigitSetConversion_and_isLocalWith_strideConversion`,
  `rootOfPosInt_allowsParallelAdditionZeroAnticipation`,
  `rootOfNegInt_allowsParallelAdditionZeroAnticipation`, `minpoly_int_I_mul_sqrt_two`,
  `isExpanding_I_mul_sqrt_two`, `max_eval_minpoly_I_mul_sqrt_two`,
  `I_mul_sqrt_two_conversion_nonneg`, `I_mul_sqrt_two_conversion_symm`, `minpoly_int_two_mul_I`,
  `isExpanding_two_mul_I`, `max_eval_minpoly_two_mul_I`, `two_mul_I_conversion_nonneg`,
  `two_mul_I_conversion_symm`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 7.1 (Table 1)**: Avizienis, Chow & Robertson, Parhami, and negative integer bases
  `(-b, {-d, ..., b - d})`.
- **Sections 7.2.1 (Table 2), 7.3.1 & 7.3.2 (Table 5)**: stride-`ℓ` conversions for `β^ℓ = ±b`,
  base `i√2` (`X^2 + 2`, `#A = 3`, `p = 5`), and Knuth base `2i` (`X^2 + 4`, `#A = 5`).

## Formalization Notes

In `arXiv:1801.01062v2`, Section 7.1 (lines 792–796, including `(-2, {0, 1, 2})`) lists only
three-element weight sets `Q = {0, ±1}`, `{0, 1, 2}`, or `{-2, -1, 0}` for `(-b, {-d, ..., b - d})`
(`0 ≤ d ≤ b`), while Table 1 (lines 823, 828) writes `0 ≤ d < b`. At `d = 0` (`A = {0, ..., b}`),
every weight coefficients set `Q` on `A + A` satisfies `{-2, -1, 0, 1} ⊆ Q`
(`negIntNonneg_subset_of_isWeightCoeffSet`), excluding all three three-element sets
(`negIntNonneg_not_three_elem_isWeightCoeffSet`); the four-element sets `{-2, -1, 0, 1}` (`d = 0`)
and `{-1, 0, 1, 2}` (`d = b`) give `3`-local conversions (`negInt_isWeightFunction`). See
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Pointwise

/-- Every nonreal complex number `β` satisfying `β ^ 2 + c₁ * β + c₀ = 0` (`c₁, c₀ ∈ ℤ`) has
minimal polynomial `X ^ 2 + C c₁ * X + C c₀` over `ℤ`, and is expanding whenever `2 ≤ c₀`. -/
theorem minpoly_int_and_isExpanding_of_quadratic_nonreal {β : ℂ} (him : β.im ≠ 0) {c₁ c₀ : ℤ}
    (hroot : β ^ 2 + (c₁ : ℂ) * β + (c₀ : ℂ) = 0) :
    minpoly ℤ β = X ^ 2 + C c₁ * X + C c₀ ∧ (2 ≤ c₀ → IsExpanding β) := by
  let p : ℤ[X] := X ^ 2 + C c₁ * X + C c₀
  have hp_monic : p.Monic := by dsimp [p]; monicity!
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have haeval : aeval β p = 0 := by simp [p, hroot]
  have hint : IsIntegral ℤ β := ⟨p, hp_monic, haeval⟩
  have hintQ : IsIntegral ℚ β := hint.tower_top
  have hdvd : minpoly ℚ β ∣ p.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ β (by rw [aeval_map_algebraMap, haeval])
  have hdeg_ge : 2 ≤ (minpoly ℚ β).natDegree := by
    by_contra hlt; have hpos := minpoly.natDegree_pos hintQ
    have hq_eq := eq_X_add_C_of_natDegree_le_one (by omega : (minpoly ℚ β).natDegree ≤ 1)
    have hlead : (minpoly ℚ β).coeff 1 = 1 :=
      (by omega : (minpoly ℚ β).natDegree = 1) ▸ (minpoly.monic hintQ).leadingCoeff
    have h0 := minpoly.aeval ℚ β
    rw [hq_eq, hlead, map_one, one_mul, map_add, aeval_X, aeval_C] at h0
    have him0 := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
      Complex.ratCast_im, add_zero] at him0; exact him him0
  have hminQ : minpoly ℚ β = p.map (algebraMap ℤ ℚ) :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintQ) (hp_monic.map _) hdvd
      (by rw [hp_monic.natDegree_map, hp_deg]; exact hdeg_ge)).symm
  have hminZ : minpoly ℤ β = p := Polynomial.map_injective _
    (RingHom.injective_int (algebraMap ℤ ℚ))
    (by rw [← hminQ]; exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm)
  refine ⟨hminZ, fun hc₀ ↦ isExpanding_iff.mpr ⟨hint, fun γ hγ ↦ ?_⟩⟩
  rw [hminQ, (hp_monic.map (algebraMap ℤ ℚ)).mem_rootSet, aeval_map_algebraMap] at hγ
  have hγ_eq : γ ^ 2 + (c₁ : ℂ) * γ + (c₀ : ℂ) = 0 := by simpa [p] using hγ
  have him_root : (2 * β.re + c₁) * β.im = 0 := by
    have h := congrArg Complex.im hroot
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.zero_im] at h; linarith
  have hre_two : 2 * β.re = -(c₁ : ℝ) :=
    (mul_eq_zero.mp him_root).resolve_right him |> fun h ↦ by linarith
  have hsum : β + starRingEnd ℂ β = -(c₁ : ℂ) := Complex.ext
    (by simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.intCast_re]; linarith)
    (by simp [Complex.add_im, Complex.conj_im])
  have hprod : β * starRingEnd ℂ β = (c₀ : ℂ) := by
    rw [show starRingEnd ℂ β = -(c₁ : ℂ) - β by linear_combination hsum]; linear_combination -hroot
  have hfac : (γ - β) * (γ - starRingEnd ℂ β) = 0 := by linear_combination hγ_eq - γ * hsum + hprod
  have hnorm_sq : ‖β‖ ^ 2 = (c₀ : ℝ) := by
    have hm := hprod ▸ Complex.mul_conj β; rw [Complex.normSq_eq_norm_sq] at hm
    exact_mod_cast hm.symm
  have hγ_sq : ‖γ‖ ^ 2 = (c₀ : ℝ) := by
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, hnorm_sq]
    · rw [sub_eq_zero.mp h, RingHomIsometric.norm_map, hnorm_sq]
  nlinarith [norm_nonneg γ, show (2 : ℝ) ≤ (c₀ : ℝ) by exact_mod_cast hc₀]

private lemma mem_intIcc_iff {m M : ℤ} {z : ℂ} :
    z ∈ ((↑) : ℤ → ℂ) '' Set.Icc m M ↔ ∃ k : ℤ, m ≤ k ∧ k ≤ M ∧ z = (k : ℂ) :=
  ⟨fun ⟨k, ⟨hl, hu⟩, hk⟩ ↦ ⟨k, hl, hu, hk.symm⟩, fun ⟨k, hl, hu, hk⟩ ↦ ⟨k, ⟨hl, hu⟩, hk.symm⟩⟩
private lemma intIcc_add_self {m M : ℤ} (hmM : m ≤ M) :
    (((↑) : ℤ → ℂ) '' Set.Icc m M) + (((↑) : ℤ → ℂ) '' Set.Icc m M) =
      ((↑) : ℤ → ℂ) '' Set.Icc (2 * m) (2 * M) := by
  ext x; constructor
  · rintro ⟨_, ⟨z₁, ⟨h₁l, h₁u⟩, rfl⟩, _, ⟨z₂, ⟨h₂l, h₂u⟩, rfl⟩, rfl⟩
    exact ⟨z₁ + z₂, ⟨by omega, by omega⟩, by push_cast; rfl⟩
  · rintro ⟨z, ⟨hzl, hzu⟩, rfl⟩; let z₁ : ℤ := max m (z - M)
    exact ⟨(z₁ : ℂ), ⟨z₁, ⟨by omega, by omega⟩, rfl⟩,
      ((z - z₁ : ℤ) : ℂ), ⟨z - z₁, ⟨by omega, by omega⟩, rfl⟩, by push_cast; ring⟩
private lemma neg_intIcc (m M : ℤ) :
    -(((↑) : ℤ → ℂ) '' Set.Icc m M) = ((↑) : ℤ → ℂ) '' Set.Icc (-M) (-m) := by
  ext x; constructor
  · rintro ⟨z, ⟨hzl, hzu⟩, hz⟩
    exact ⟨-z, ⟨by omega, by omega⟩, by push_cast; linear_combination -hz⟩
  · rintro ⟨z, ⟨hzl, hzu⟩, rfl⟩; exact ⟨-z, ⟨by omega, by omega⟩, by push_cast; ring⟩
private lemma neg_add_self_eq {A : Set ℂ} : -(A + A) = (-A) + (-A) := by
  ext x; simp only [Set.mem_neg, Set.mem_add]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦
      ⟨-a, by simpa using ha, -b, by simpa using hb, by linear_combination -h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦
      ⟨-a, by simpa using ha, -b, by simpa using hb, by linear_combination -h⟩⟩
private lemma isWeightCoeffSet_and_isWeightFunction_neg {β : ℂ} {A B Q : Set ℂ} {r : ℕ}
    {q : (Fin r → ℂ) → ℂ} (hc : IsWeightCoeffSet β A B Q) (hq : IsWeightFunction β A B Q r q) :
    IsWeightCoeffSet β (-A) (-B) (-Q) ∧ IsWeightFunction β (-A) (-B) (-Q) r (fun u ↦ -q (-u)) := by
  rw [isWeightCoeffSet_iff] at hc ⊢; rw [isWeightFunction_iff] at hq ⊢
  obtain ⟨hfin, h0Q, hadj, hsub⟩ := hc; obtain ⟨hr, hqQ, hq0, hstep⟩ := hq
  refine ⟨⟨hfin.neg, by simpa using h0Q, fun x hx ↦ by simpa using Subalgebra.neg_mem _ (hadj _ hx),
    ?_⟩, hr, fun u hu ↦ by simpa using hqQ (-u) fun i ↦ hu i,
    by rw [show (-fun _ : Fin r ↦ (0 : ℂ)) = fun _ ↦ 0 by ext; simp, hq0, neg_zero], fun w hw ↦ ?_⟩
  · rintro _ ⟨b, hb, c, hc', rfl⟩
    obtain ⟨a, ha, _, ⟨q', hq', rfl⟩, heq⟩ := hsub (Set.add_mem_add hb hc')
    refine ⟨-a, by simpa using ha, -(β * q'), ⟨-q', by simpa using hq', by simp⟩, ?_⟩
    dsimp only [smul_eq_mul] at heq ⊢; linear_combination -heq
  · have heq : -(w 0 + -q (-fun i ↦ w i.succ) - β * -q (-fun i ↦ w i.castSucc)) =
        (-w) 0 + q (fun i ↦ (-w) i.succ) - β * q (fun i ↦ (-w) i.castSucc) := by
      change -(w 0 + -q (fun i ↦ (-w) i.succ) - β * -q (fun i ↦ (-w) i.castSucc)) = _
      dsimp only [Pi.neg_apply]; ring
    rw [Set.mem_neg, heq]; exact hstep (-w) fun i ↦ hw i
private lemma intWeight2_spec {βZ m M mB MB q₀ q₁ : ℤ} {Q : Set ℂ} (hQ_fin : Q.Finite)
    (hQ_iff : ∀ z : ℂ, z ∈ Q ↔ ∃ k : ℤ, q₀ ≤ k ∧ k ≤ q₁ ∧ z = (k : ℂ)) (hq0 : (0 : ℂ) ∈ Q)
    (hcover : ∀ x c : ℤ, mB ≤ x → x ≤ MB → q₀ ≤ c → c ≤ q₁ →
      ∃ q' : ℤ, q₀ ≤ q' ∧ q' ≤ q₁ ∧ m ≤ x + c - βZ * q' ∧ x + c - βZ * q' ≤ M)
    (fZ : ℤ → ℤ → ℤ) (hf0 : fZ 0 0 = 0)
    (hfstep : ∀ k₀ k₁ k₂, mB ≤ k₀ → k₀ ≤ MB → mB ≤ k₁ → k₁ ≤ MB → mB ≤ k₂ → k₂ ≤ MB →
      m ≤ k₀ + fZ k₁ k₂ - βZ * fZ k₀ k₁ ∧ k₀ + fZ k₁ k₂ - βZ * fZ k₀ k₁ ≤ M)
    (q : (Fin 2 → ℂ) → ℂ) (hq_mem : ∀ u, q u ∈ Q)
    (hq_cast : ∀ (k₀ k₁ : ℤ) (u : Fin 2 → ℂ), u 0 = (k₀ : ℂ) → u 1 = (k₁ : ℂ) →
      q u = (fZ k₀ k₁ : ℂ)) :
    IsWeightCoeffSet (βZ : ℂ) (((↑) : ℤ → ℂ) '' Set.Icc m M) (((↑) : ℤ → ℂ) '' Set.Icc mB MB) Q ∧
      IsWeightFunction (βZ : ℂ) (((↑) : ℤ → ℂ) '' Set.Icc m M)
        (((↑) : ℤ → ℂ) '' Set.Icc mB MB) Q 2 q := by
  refine ⟨isWeightCoeffSet_iff.mpr ⟨hQ_fin, hq0, fun z hz ↦ by
      obtain ⟨k, _, _, rfl⟩ := (hQ_iff z).mp hz; exact Subalgebra.intCast_mem _ k, ?_⟩,
    isWeightFunction_iff.mpr ⟨by omega, fun u _ ↦ hq_mem u,
      by rw [hq_cast 0 0 _ (by simp) (by simp), hf0, Int.cast_zero], ?_⟩⟩
  · rintro _ ⟨b, hb, c, hc, rfl⟩; obtain ⟨x, hxl, hxu, rfl⟩ := mem_intIcc_iff.mp hb
    obtain ⟨k, hkl, hku, rfl⟩ := (hQ_iff c).mp hc
    obtain ⟨q', hq'l, hq'u, hzl, hzu⟩ := hcover x k hxl hxu hkl hku
    exact ⟨((x + k - βZ * q' : ℤ) : ℂ), mem_intIcc_iff.mpr ⟨_, hzl, hzu, rfl⟩,
      (βZ : ℂ) * (q' : ℂ), ⟨(q' : ℂ), (hQ_iff _).mpr ⟨q', hq'l, hq'u, rfl⟩, rfl⟩,
      by push_cast; ring⟩
  · intro w hw; obtain ⟨k₀, hk₀l, hk₀u, hw0⟩ := mem_intIcc_iff.mp (hw 0)
    obtain ⟨k₁, hk₁l, hk₁u, hw1⟩ := mem_intIcc_iff.mp (hw 1)
    obtain ⟨k₂, hk₂l, hk₂u, hw2⟩ := mem_intIcc_iff.mp (hw 2)
    rw [hq_cast k₁ k₂ _ hw1 hw2, hq_cast k₀ k₁ _ hw0 hw1, hw0]
    obtain ⟨hzl, hzu⟩ := hfstep k₀ k₁ k₂ hk₀l hk₀u hk₁l hk₁u hk₂l hk₂u
    exact mem_intIcc_iff.mpr ⟨k₀ + fZ k₁ k₂ - βZ * fZ k₀ k₁, hzl, hzu, by push_cast; ring⟩
private lemma mem_three_int_iff {q₀ : ℤ} {z : ℂ} :
    z ∈ ({(q₀ : ℂ), ((q₀ + 1 : ℤ) : ℂ), ((q₀ + 2 : ℤ) : ℂ)} : Set ℂ) ↔
      ∃ k : ℤ, q₀ ≤ k ∧ k ≤ q₀ + 2 ∧ z = (k : ℂ) := by
  constructor
  · rintro (rfl | rfl | rfl); exacts [⟨q₀, le_rfl, by omega, rfl⟩,
      ⟨q₀ + 1, by omega, by omega, rfl⟩, ⟨q₀ + 2, by omega, le_rfl, rfl⟩]
  · rintro ⟨k, hkl, hku, rfl⟩
    rcases (by omega : k = q₀ ∨ k = q₀ + 1 ∨ k = q₀ + 2) with rfl | rfl | rfl <;> simp

/-! ### Section 7.1: Integer Bases (Avizienis, Chow & Robertson, Parhami, Negative Bases) -/

/-- The minimal polynomial over `ℤ` of an integer base `(b : ℂ)` is `X - C b`. -/
theorem minpoly_int_intCast (b : ℤ) : minpoly ℤ (b : ℂ) = X - C b := by
  have hint : IsIntegral ℤ (b : ℂ) := ⟨X - C b, monic_X_sub_C b, by simp⟩
  have hQ : minpoly ℚ (b : ℂ) = X - C (b : ℚ) := by simpa using minpoly.eq_X_sub_C ℂ (b : ℚ)
  apply Polynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ))
  simpa [hQ] using (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm

/-- Every integer base `b` with `2 ≤ |b|` is expanding. -/
theorem isExpanding_intCast_of_two_le {b : ℤ} (hb : 2 ≤ |b|) : IsExpanding (b : ℂ) := by
  refine isExpanding_iff.mpr ⟨⟨X - C b, monic_X_sub_C b, by simp⟩, fun γ hγ ↦ ?_⟩
  have hQ : minpoly ℚ (b : ℂ) = X - C (b : ℚ) := by simpa using minpoly.eq_X_sub_C ℂ (b : ℚ)
  rw [hQ, (monic_X_sub_C (b : ℚ)).mem_rootSet] at hγ
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
    Rat.cast_intCast, sub_eq_zero] at hγ
  rw [hγ, Complex.norm_intCast]; linarith [show (2 : ℝ) ≤ |(b : ℝ)| by exact_mod_cast hb]

/-- Avizienis length-`1` weight function on symmetric integer alphabets `{-a, ..., a}`. -/
noncomputable def avizienisWeight (a : ℤ) (u : Fin 1 → ℂ) : ℂ :=
  if (u 0).re ≤ -(a : ℝ) then -1 else if (a : ℝ) ≤ (u 0).re then 1 else 0
theorem avizienisWeight_def (a : ℤ) (u : Fin 1 → ℂ) : avizienisWeight a u =
    if (u 0).re ≤ -(a : ℝ) then -1 else if (a : ℝ) ≤ (u 0).re then 1 else 0 := rfl
@[simp, grind =] theorem avizienisWeight_apply (a : ℤ) (u : Fin 1 → ℂ) : avizienisWeight a u =
    if (u 0).re ≤ -(a : ℝ) then -1 else if (a : ℝ) ≤ (u 0).re then 1 else 0 := rfl

/-- For `3 ≤ b`, `b < 2 * a`, and `a ≤ b - 1`, `{-1, 0, 1}` is a weight coefficients set and
`avizienisWeight a` is a length-`1` weight function for `(b, {-a, ..., a})` on `A + A`. -/
theorem avizienis_isWeightFunction {b a : ℤ} (hb : 3 ≤ b) (ha_lo : b < 2 * a) (ha_hi : a ≤ b - 1) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-a) a
    let Q : Set ℂ := {-1, 0, 1}
    IsWeightCoeffSet (b : ℂ) A (A + A) Q ∧
      IsWeightFunction (b : ℂ) A (A + A) Q 1 (avizienisWeight a) := by
  intro A Q; have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hAA : A + A = ((↑) : ℤ → ℂ) '' Set.Icc (2 * -a) (2 * a) := intIcc_add_self (by omega)
  refine ⟨isWeightCoeffSet_iff.mpr ⟨by simp [Q], by simp [Q],
      by rintro q (rfl | rfl | rfl); exacts [Subalgebra.neg_mem _ (Subalgebra.one_mem _),
        Subalgebra.zero_mem _, Subalgebra.one_mem _], ?_⟩,
    isWeightFunction_iff.mpr ⟨Nat.zero_lt_one,
      fun u _ ↦ by dsimp only [avizienisWeight]; split_ifs <;> simp [Q],
      by dsimp only [avizienisWeight]; split_ifs <;> [linarith [Complex.zero_re];
        linarith [Complex.zero_re]; rfl], ?_⟩⟩
  · rintro _ ⟨u, hu, c, hc, rfl⟩; rw [hAA] at hu; obtain ⟨x, hxl, hxu, rfl⟩ := mem_intIcc_iff.mp hu
    obtain ⟨k, hkl, hku, rfl⟩ : ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ c = (k : ℂ) := by
      rcases hc with rfl | rfl | rfl; exacts [⟨-1, le_rfl, by omega, by simp⟩,
        ⟨0, by omega, by omega, by simp⟩, ⟨1, by omega, le_rfl, by simp⟩]
    let q' : ℤ := if a < x + k then 1 else if x + k < -a then -1 else 0
    exact ⟨((x + k - b * q' : ℤ) : ℂ), mem_intIcc_iff.mpr
      ⟨_, by dsimp [q']; split_ifs <;> omega, by dsimp [q']; split_ifs <;> omega, rfl⟩,
      (b : ℂ) * (q' : ℂ), ⟨(q' : ℂ), by dsimp [q']; split_ifs <;> simp [Q], rfl⟩,
      by push_cast; ring⟩
  · intro w hw; have hw0 := hw 0; have hw1 := hw 1; rw [hAA] at hw0 hw1
    obtain ⟨k₀, hk₀l, hk₀u, hw0_eq⟩ := mem_intIcc_iff.mp hw0
    obtain ⟨k₁, hk₁l, hk₁u, hw1_eq⟩ := mem_intIcc_iff.mp hw1
    have hq_cast : ∀ (k : ℤ) (u : Fin 1 → ℂ), u 0 = (k : ℂ) →
        avizienisWeight a u = ((if k ≤ -a then -1 else if a ≤ k then 1 else 0 : ℤ) : ℂ) := by
      intro k u hu; dsimp only [avizienisWeight]; rw [hu, Complex.intCast_re]
      simp only [← Int.cast_neg, Int.cast_le]; split_ifs <;> simp
    rw [hq_cast k₁ _ hw1_eq, hq_cast k₀ _ hw0_eq, hw0_eq]
    refine mem_intIcc_iff.mpr ⟨k₀ + (if k₁ ≤ -a then -1 else if a ≤ k₁ then 1 else 0) -
      b * (if k₀ ≤ -a then -1 else if a ≤ k₀ then 1 else 0), ?_, ?_, by push_cast; ring⟩ <;>
    · split_ifs <;> omega

/-- Avizienis numeration systems allow `2`-local zero-anticipation parallel addition. -/
theorem avizienis_allowsParallelAdditionZeroAnticipation {b a : ℤ} (hb : 3 ≤ b)
    (ha_lo : b < 2 * a) (ha_hi : a ≤ b - 1) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-a) a
    AllowsParallelAdditionZeroAnticipation (b : ℂ) A ∧
      IsPLocal 2 (A + A) A (localConversionOfWeight (b : ℂ) 1 (avizienisWeight a)) := by
  intro A; have hwf := (avizienis_isWeightFunction hb ha_lo ha_hi).2
  exact ⟨allowsParallelAdditionZeroAnticipation_of_weightFunction
      (by exact_mod_cast (by omega : b ≠ 0)) (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩)
      hwf, isPLocal_iff.mpr ⟨1, 0, rfl, isLocalWith_localConversionOfWeight hwf⟩⟩

/-- Avizienis numeration systems allow parallel addition. -/
theorem avizienis_allowsParallelAddition {b a : ℤ} (hb : 3 ≤ b) (ha_lo : b < 2 * a)
    (ha_hi : a ≤ b - 1) :
    AllowsParallelAddition (b : ℂ) (((↑) : ℤ → ℂ) '' Set.Icc (-a) a) :=
  (avizienis_allowsParallelAdditionZeroAnticipation hb ha_lo ha_hi).1.allowsParallelAddition

/-- Parhami length-`2` weight function on `{-d, ..., b - d}` for `1 ≤ d ≤ b - 1`. -/
noncomputable def parhamiInteriorWeight (b d : ℕ) (u : Fin 2 → ℂ) : ℂ :=
  if (b : ℝ) - d < (u 0).re then 1
  else if (u 0).re = (b : ℝ) - d then (if (b : ℝ) - d ≤ (u 1).re then 1 else 0)
  else if (u 0).re = -(d : ℝ) then (if (u 1).re ≤ -(d : ℝ) then -1 else 0)
  else if (u 0).re < -(d : ℝ) then -1 else 0
theorem parhamiInteriorWeight_def (b d : ℕ) (u : Fin 2 → ℂ) : parhamiInteriorWeight b d u =
    if (b : ℝ) - d < (u 0).re then 1 else if (u 0).re = (b : ℝ) - d then
      (if (b : ℝ) - d ≤ (u 1).re then 1 else 0) else if (u 0).re = -(d : ℝ) then
      (if (u 1).re ≤ -(d : ℝ) then -1 else 0) else if (u 0).re < -(d : ℝ) then -1 else 0 := rfl
@[simp, grind =] theorem parhamiInteriorWeight_apply (b d : ℕ) (u : Fin 2 → ℂ) :
    parhamiInteriorWeight b d u = if (b : ℝ) - d < (u 0).re then 1
      else if (u 0).re = (b : ℝ) - d then (if (b : ℝ) - d ≤ (u 1).re then 1 else 0)
      else if (u 0).re = -(d : ℝ) then (if (u 1).re ≤ -(d : ℝ) then -1 else 0)
      else if (u 0).re < -(d : ℝ) then -1 else 0 := rfl

/-- For `2 ≤ b` and `1 ≤ d ≤ b - 1`, `{-1, 0, 1}` is a weight coefficients set and
`parhamiInteriorWeight b d` is a length-`2` weight function (`3`-local conversion) for
`(b, {-d, ..., b - d})`. -/
theorem parhamiInterior_isWeightFunction {b d : ℕ} (hb : 2 ≤ b) (hd_lo : 1 ≤ d)
    (hd_hi : d ≤ b - 1) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)
    let Q : Set ℂ := {-1, 0, 1}
    IsWeightCoeffSet (b : ℂ) A (A + A) Q ∧
      IsWeightFunction (b : ℂ) A (A + A) Q 2 (parhamiInteriorWeight b d) := by
  intro A Q; rw [intIcc_add_self (by omega)]
  let fZ : ℤ → ℤ → ℤ := fun k₀ k₁ ↦
    if (b : ℤ) - d < k₀ then 1 else if k₀ = (b : ℤ) - d then (if (b : ℤ) - d ≤ k₁ then 1 else 0)
    else if k₀ = -(d : ℤ) then (if k₁ ≤ -(d : ℤ) then -1 else 0)
    else if k₀ < -(d : ℤ) then -1 else 0
  refine intWeight2_spec (βZ := b) (q₀ := -1) (q₁ := 1) (by simp [Q])
    (fun z ↦ by simpa [Q] using mem_three_int_iff (q₀ := -1) (z := z)) (by simp [Q])
    (fun x c _ _ _ _ ↦ ⟨if (b : ℤ) - d < x + c then 1 else if x + c < -(d : ℤ) then -1 else 0,
      by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega⟩)
    fZ (by dsimp [fZ]; split_ifs <;> omega)
    (fun k₀ k₁ k₂ _ _ _ _ _ _ ↦ by constructor <;> (dsimp [fZ]; split_ifs <;> omega))
    (parhamiInteriorWeight b d) (fun u ↦ by dsimp [parhamiInteriorWeight]; split_ifs <;> simp [Q])
    fun k₀ k₁ u hu0 hu1 ↦ by
      dsimp only [parhamiInteriorWeight, fZ]; rw [hu0, hu1, Complex.intCast_re, Complex.intCast_re]
      norm_cast

/-- Chow & Robertson numeration systems `(2a, {-a, ..., a})` (`a ≥ 1`) admit `{-1, 0, 1}` and
`parhamiInteriorWeight (2 * a) a` as a length-`2` weight function (`3`-local conversion). -/
theorem chowRobertson_isWeightFunction {a : ℕ} (ha : 1 ≤ a) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(a : ℤ)) (a : ℤ)
    let Q : Set ℂ := {-1, 0, 1}
    IsWeightCoeffSet ((2 * a : ℕ) : ℂ) A (A + A) Q ∧
      IsWeightFunction ((2 * a : ℕ) : ℂ) A (A + A) Q 2 (parhamiInteriorWeight (2 * a) a) := by
  simpa only [show ((2 * a : ℕ) : ℤ) - (a : ℤ) = (a : ℤ) by omega] using
    parhamiInterior_isWeightFunction (b := 2 * a) (d := a) (by omega) ha (by omega)

/-- Parhami length-`2` weight function on `{0, ..., b}` (`d = 0`) with `Q = {0, 1, 2}`. -/
noncomputable def parhamiNonnegWeight (b : ℕ) (u : Fin 2 → ℂ) : ℂ :=
  if 2 * (b : ℝ) ≤ (u 0).re then 2
  else if (u 0).re = 2 * (b : ℝ) - 1 then (if 2 * (b : ℝ) - 1 ≤ (u 1).re then 2 else 1)
  else if (b : ℝ) ≤ (u 0).re then 1
  else if (u 0).re = (b : ℝ) - 1 then (if (b : ℝ) ≤ (u 1).re then 1 else 0) else 0
theorem parhamiNonnegWeight_def (b : ℕ) (u : Fin 2 → ℂ) : parhamiNonnegWeight b u =
    if 2 * (b : ℝ) ≤ (u 0).re then 2 else if (u 0).re = 2 * (b : ℝ) - 1 then
      (if 2 * (b : ℝ) - 1 ≤ (u 1).re then 2 else 1) else if (b : ℝ) ≤ (u 0).re then 1
      else if (u 0).re = (b : ℝ) - 1 then (if (b : ℝ) ≤ (u 1).re then 1 else 0) else 0 := rfl
@[simp, grind =] theorem parhamiNonnegWeight_apply (b : ℕ) (u : Fin 2 → ℂ) :
    parhamiNonnegWeight b u = if 2 * (b : ℝ) ≤ (u 0).re then 2
      else if (u 0).re = 2 * (b : ℝ) - 1 then (if 2 * (b : ℝ) - 1 ≤ (u 1).re then 2 else 1)
      else if (b : ℝ) ≤ (u 0).re then 1
      else if (u 0).re = (b : ℝ) - 1 then (if (b : ℝ) ≤ (u 1).re then 1 else 0) else 0 := rfl

/-- For `2 ≤ b`, `{0, 1, 2}` is a weight coefficients set and `parhamiNonnegWeight b` is a
length-`2` weight function (`3`-local conversion) for `(b, {0, ..., b})`. -/
theorem parhamiNonneg_isWeightFunction {b : ℕ} (hb : 2 ≤ b) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)
    let Q : Set ℂ := {0, 1, 2}
    IsWeightCoeffSet (b : ℂ) A (A + A) Q ∧
      IsWeightFunction (b : ℂ) A (A + A) Q 2 (parhamiNonnegWeight b) := by
  intro A Q; rw [intIcc_add_self (by omega)]
  let fZ : ℤ → ℤ → ℤ := fun k₀ k₁ ↦
    if 2 * (b : ℤ) ≤ k₀ then 2
    else if k₀ = 2 * (b : ℤ) - 1 then (if 2 * (b : ℤ) - 1 ≤ k₁ then 2 else 1)
    else if (b : ℤ) ≤ k₀ then 1
    else if k₀ = (b : ℤ) - 1 then (if (b : ℤ) ≤ k₁ then 1 else 0) else 0
  refine intWeight2_spec (βZ := b) (q₀ := 0) (q₁ := 2) (by simp [Q])
    (fun z ↦ by simpa [Q] using mem_three_int_iff (q₀ := 0) (z := z)) (by simp [Q])
    (fun x c _ _ _ _ ↦ ⟨if 2 * (b : ℤ) ≤ x + c then 2 else if (b : ℤ) ≤ x + c then 1 else 0,
      by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega⟩)
    fZ (by dsimp [fZ]; split_ifs <;> omega)
    (fun k₀ k₁ k₂ _ _ _ _ _ _ ↦ by constructor <;> (dsimp [fZ]; split_ifs <;> omega))
    (parhamiNonnegWeight b) (fun u ↦ by dsimp [parhamiNonnegWeight]; split_ifs <;> simp [Q])
    fun k₀ k₁ u hu0 hu1 ↦ by
      dsimp only [parhamiNonnegWeight, fZ]; rw [hu0, hu1, Complex.intCast_re, Complex.intCast_re]
      norm_cast

/-- Every Parhami numeration system `(b, {-d, ..., b - d})` (`2 ≤ b`, `d ≤ b`) admits a weight
coefficients set `Q` among `{-1, 0, 1}`, `{0, 1, 2}`, or `{-2, -1, 0}` and a length-`2` weight
function (`3`-local conversion) on `A + A`. -/
theorem parhami_isWeightFunction {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ b) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)
    ∃ (Q : Set ℂ) (q : (Fin 2 → ℂ) → ℂ),
      (Q = {-1, 0, 1} ∨ Q = {0, 1, 2} ∨ Q = {-2, -1, 0}) ∧
        IsWeightCoeffSet (b : ℂ) A (A + A) Q ∧ IsWeightFunction (b : ℂ) A (A + A) Q 2 q := by
  intro A; rcases eq_or_ne d 0 with rfl | hd0
  · rw [show A = ((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ) by simp [A]]
    obtain ⟨hc, hq⟩ := parhamiNonneg_isWeightFunction hb
    exact ⟨{0, 1, 2}, parhamiNonnegWeight b, Or.inr (Or.inl rfl), hc, hq⟩
  · rcases eq_or_ne b d with rfl | hdb
    · obtain ⟨hc, hq⟩ := parhamiNonneg_isWeightFunction hb
      obtain ⟨hc_neg, hq_neg⟩ := isWeightCoeffSet_and_isWeightFunction_neg hc hq
      have hQ_neg : -({(0 : ℂ), 1, 2} : Set ℂ) = {-2, -1, 0} := by
        ext x; simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
        norm_num; tauto
      rw [neg_add_self_eq, show -(((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)) = A by simp [A, neg_intIcc],
        hQ_neg] at hc_neg hq_neg
      exact ⟨{-2, -1, 0}, fun u ↦ -parhamiNonnegWeight b (-u), Or.inr (Or.inr rfl), hc_neg, hq_neg⟩
    · obtain ⟨hc, hq⟩ := parhamiInterior_isWeightFunction (b := b) (d := d) hb (by omega) (by omega)
      exact ⟨{-1, 0, 1}, parhamiInteriorWeight b d, Or.inl rfl, hc, hq⟩

/-- Every Parhami numeration system `(b, {-d, ..., b - d})` (`2 ≤ b`, `d ≤ b`) allows
zero-anticipation parallel addition (`3`-local, `IsLocalWith 2 0`). -/
theorem parhami_allowsParallelAdditionZeroAnticipation {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ b) :
    AllowsParallelAdditionZeroAnticipation (b : ℂ)
      (((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)) := by
  obtain ⟨_, _, _, _, hq⟩ := parhami_isWeightFunction hb hd
  exact allowsParallelAdditionZeroAnticipation_of_weightFunction
    (by exact_mod_cast (by omega : b ≠ 0)) (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩) hq

/-- Length-`2` weight function for negative integer base `-b` on `{-d, ..., b - d}`
(`1 ≤ d ≤ b - 1`). -/
noncomputable def negIntInteriorWeight (b d : ℕ) (u : Fin 2 → ℂ) : ℂ :=
  if (b : ℝ) - d < (u 0).re then -1
  else if (u 0).re = (b : ℝ) - d then (if (u 1).re ≤ -(d : ℝ) then -1 else 0)
  else if (u 0).re = -(d : ℝ) then (if (b : ℝ) - d ≤ (u 1).re then 1 else 0)
  else if (u 0).re < -(d : ℝ) then 1 else 0
theorem negIntInteriorWeight_def (b d : ℕ) (u : Fin 2 → ℂ) : negIntInteriorWeight b d u =
    if (b : ℝ) - d < (u 0).re then -1 else if (u 0).re = (b : ℝ) - d then
      (if (u 1).re ≤ -(d : ℝ) then -1 else 0) else if (u 0).re = -(d : ℝ) then
      (if (b : ℝ) - d ≤ (u 1).re then 1 else 0) else if (u 0).re < -(d : ℝ) then 1 else 0 := rfl
@[simp, grind =] theorem negIntInteriorWeight_apply (b d : ℕ) (u : Fin 2 → ℂ) :
    negIntInteriorWeight b d u = if (b : ℝ) - d < (u 0).re then -1
      else if (u 0).re = (b : ℝ) - d then (if (u 1).re ≤ -(d : ℝ) then -1 else 0)
      else if (u 0).re = -(d : ℝ) then (if (b : ℝ) - d ≤ (u 1).re then 1 else 0)
      else if (u 0).re < -(d : ℝ) then 1 else 0 := rfl

/-- For `2 ≤ b` and `1 ≤ d ≤ b - 1`, `{-1, 0, 1}` is a weight coefficients set and
`negIntInteriorWeight b d` is a length-`2` weight function (`3`-local conversion) for negative
integer base `-b` on `{-d, ..., b - d}`. -/
theorem negIntInterior_isWeightFunction {b d : ℕ} (hb : 2 ≤ b) (hd_lo : 1 ≤ d)
    (hd_hi : d ≤ b - 1) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)
    let Q : Set ℂ := {-1, 0, 1}
    IsWeightCoeffSet (-(b : ℂ)) A (A + A) Q ∧
      IsWeightFunction (-(b : ℂ)) A (A + A) Q 2 (negIntInteriorWeight b d) := by
  intro A Q; rw [intIcc_add_self (by omega), show -(b : ℂ) = ((-(b : ℤ) : ℤ) : ℂ) by push_cast; rfl]
  let fZ : ℤ → ℤ → ℤ := fun k₀ k₁ ↦
    if (b : ℤ) - d < k₀ then -1 else if k₀ = (b : ℤ) - d then (if k₁ ≤ -(d : ℤ) then -1 else 0)
    else if k₀ = -(d : ℤ) then (if (b : ℤ) - d ≤ k₁ then 1 else 0)
    else if k₀ < -(d : ℤ) then 1 else 0
  refine intWeight2_spec (βZ := -(b : ℤ)) (q₀ := -1) (q₁ := 1) (by simp [Q])
    (fun z ↦ by simpa [Q] using mem_three_int_iff (q₀ := -1) (z := z)) (by simp [Q])
    (fun x c _ _ _ _ ↦ ⟨if (b : ℤ) - d < x + c then -1 else if x + c < -(d : ℤ) then 1 else 0,
      by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega⟩)
    fZ (by dsimp [fZ]; split_ifs <;> omega)
    (fun k₀ k₁ k₂ _ _ _ _ _ _ ↦ by constructor <;> (dsimp [fZ]; split_ifs <;> omega))
    (negIntInteriorWeight b d) (fun u ↦ by dsimp [negIntInteriorWeight]; split_ifs <;> simp [Q])
    fun k₀ k₁ u hu0 hu1 ↦ by
      dsimp only [negIntInteriorWeight, fZ]; rw [hu0, hu1, Complex.intCast_re, Complex.intCast_re]
      norm_cast

/-- Length-`2` boundary weight function for negative integer base `-b` on `{0, ..., b}` with weight
coefficients in `{-2, -1, 0, 1}`. -/
noncomputable def negIntNonnegWeight (b : ℕ) (u : Fin 2 → ℂ) : ℂ :=
  if 2 * (b : ℝ) ≤ (u 0).re then (if (u 1).re ≤ 1 then -2 else -1)
  else if (b : ℝ) + 2 ≤ (u 0).re then -1
  else if (u 0).re = (b : ℝ) + 1 then (if (u 1).re ≤ (b : ℝ) + 1 then -1 else 0)
  else if (u 0).re = (b : ℝ) then (if (u 1).re ≤ 1 then -1 else 0)
  else if (u 0).re = 1 then (if 2 * (b : ℝ) ≤ (u 1).re then 1 else 0)
  else if (u 0).re ≤ 0 then (if (b : ℝ) ≤ (u 1).re then 1 else 0) else 0
theorem negIntNonnegWeight_def (b : ℕ) (u : Fin 2 → ℂ) : negIntNonnegWeight b u =
    if 2 * (b : ℝ) ≤ (u 0).re then (if (u 1).re ≤ 1 then -2 else -1) else if (b : ℝ) + 2 ≤ (u 0).re
      then -1 else if (u 0).re = (b : ℝ) + 1 then (if (u 1).re ≤ (b : ℝ) + 1 then -1 else 0)
      else if (u 0).re = (b : ℝ) then (if (u 1).re ≤ 1 then -1 else 0) else if (u 0).re = 1 then
      (if 2 * (b : ℝ) ≤ (u 1).re then 1 else 0) else if (u 0).re ≤ 0 then
      (if (b : ℝ) ≤ (u 1).re then 1 else 0) else 0 := rfl
@[simp, grind =] theorem negIntNonnegWeight_apply (b : ℕ) (u : Fin 2 → ℂ) :
    negIntNonnegWeight b u = if 2 * (b : ℝ) ≤ (u 0).re then (if (u 1).re ≤ 1 then -2 else -1)
      else if (b : ℝ) + 2 ≤ (u 0).re then -1
      else if (u 0).re = (b : ℝ) + 1 then (if (u 1).re ≤ (b : ℝ) + 1 then -1 else 0)
      else if (u 0).re = (b : ℝ) then (if (u 1).re ≤ 1 then -1 else 0)
      else if (u 0).re = 1 then (if 2 * (b : ℝ) ≤ (u 1).re then 1 else 0)
      else if (u 0).re ≤ 0 then (if (b : ℝ) ≤ (u 1).re then 1 else 0) else 0 := rfl
private def negIntNonnegZ (b : ℕ) (k₀ k₁ : ℤ) : ℤ :=
  if 2 * (b : ℤ) ≤ k₀ then (if k₁ ≤ 1 then -2 else -1) else if (b : ℤ) + 2 ≤ k₀ then -1
  else if k₀ = (b : ℤ) + 1 then (if k₁ ≤ (b : ℤ) + 1 then -1 else 0)
  else if k₀ = (b : ℤ) then (if k₁ ≤ 1 then -1 else 0)
  else if k₀ = 1 then (if 2 * (b : ℤ) ≤ k₁ then 1 else 0)
  else if k₀ ≤ 0 then (if (b : ℤ) ≤ k₁ then 1 else 0) else 0
private lemma negIntNonnegZ_bounds {b : ℕ} (hb : 2 ≤ b) (k₁ k₂ : ℤ) :
    (-2 ≤ negIntNonnegZ b k₁ k₂ ∧ negIntNonnegZ b k₁ k₂ ≤ 1) ∧
    (k₁ ≤ 1 → 0 ≤ negIntNonnegZ b k₁ k₂) ∧ (2 ≤ k₁ → negIntNonnegZ b k₁ k₂ ≤ 0) ∧
    (k₁ < 2 * (b : ℤ) → -1 ≤ negIntNonnegZ b k₁ k₂) ∧
    ((b : ℤ) + 2 ≤ k₁ → negIntNonnegZ b k₁ k₂ ≤ -1) ∧
    (k₁ < (b : ℤ) → 0 ≤ negIntNonnegZ b k₁ k₂) ∧ ((b : ℤ) ≤ k₁ → negIntNonnegZ b k₁ k₂ ≤ 0) := by
  dsimp only [negIntNonnegZ]; split_ifs <;> refine ⟨⟨by omega, by omega⟩, fun _ ↦ by omega,
    fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- For `2 ≤ b`, `{-2, -1, 0, 1}` is a weight coefficients set and `negIntNonnegWeight b` is a
length-`2` weight function (`3`-local conversion) for `(-b, {0, ..., b})` on `A + A`. -/
theorem negIntNonneg_isWeightFunction {b : ℕ} (hb : 2 ≤ b) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)
    let Q : Set ℂ := {-2, -1, 0, 1}
    IsWeightCoeffSet (-(b : ℂ)) A (A + A) Q ∧
      IsWeightFunction (-(b : ℂ)) A (A + A) Q 2 (negIntNonnegWeight b) := by
  intro A Q; rw [intIcc_add_self (by omega), show -(b : ℂ) = ((-(b : ℤ) : ℤ) : ℂ) by push_cast; rfl]
  have hQ_iff : ∀ z : ℂ, z ∈ Q ↔ ∃ k : ℤ, -2 ≤ k ∧ k ≤ 1 ∧ z = (k : ℂ) := fun z ↦ by
    constructor
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨-2, le_rfl, by omega, by norm_num⟩,
        ⟨-1, by omega, by omega, by norm_num⟩, ⟨0, by omega, by omega, by norm_num⟩,
        ⟨1, by omega, le_rfl, by norm_num⟩]
    · rintro ⟨k, hkl, hku, rfl⟩
      rcases (by omega : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl | rfl <;> simp [Q]
  refine intWeight2_spec (βZ := -(b : ℤ)) (q₀ := -2) (q₁ := 1) (by simp [Q]) hQ_iff (by simp [Q])
    (fun x c _ _ _ _ ↦ ⟨if 2 * (b : ℤ) + 1 ≤ x + c then -2 else if (b : ℤ) + 1 ≤ x + c then -1
        else if x + c < 0 then 1 else 0,
      by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega⟩)
    (negIntNonnegZ b) (by dsimp [negIntNonnegZ]; split_ifs <;> omega)
    (fun k₀ k₁ k₂ _ _ _ _ _ _ ↦ by
      have hbds := negIntNonnegZ_bounds hb k₁ k₂
      conv => enter [1, 2, 2, 2]; unfold negIntNonnegZ
      conv => enter [2, 1, 2, 2]; unfold negIntNonnegZ
      constructor <;> (split_ifs <;> omega))
    (negIntNonnegWeight b) (fun u ↦ by dsimp [negIntNonnegWeight]; split_ifs <;> simp [Q])
    fun k₀ k₁ u hu0 hu1 ↦ by
      dsimp only [negIntNonnegWeight, negIntNonnegZ]
      rw [hu0, hu1, Complex.intCast_re, Complex.intCast_re]; norm_cast

/-- Every negative integer base system `(-b, {-d, ..., b - d})` (`2 ≤ b`, `d ≤ b`) admits a weight
coefficients set `Q` among `{-1, 0, 1}`, `{-2, -1, 0, 1}`, or `{-1, 0, 1, 2}` and a length-`2`
weight function (`3`-local conversion) on `A + A`. -/
theorem negInt_isWeightFunction {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ b) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)
    ∃ (Q : Set ℂ) (q : (Fin 2 → ℂ) → ℂ),
      (Q = {-1, 0, 1} ∨ Q = {-2, -1, 0, 1} ∨ Q = {-1, 0, 1, 2}) ∧
        IsWeightCoeffSet (-(b : ℂ)) A (A + A) Q ∧ IsWeightFunction (-(b : ℂ)) A (A + A) Q 2 q := by
  intro A; rcases eq_or_ne d 0 with rfl | hd0
  · rw [show A = ((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ) by simp [A]]
    obtain ⟨hc, hq⟩ := negIntNonneg_isWeightFunction hb
    exact ⟨{-2, -1, 0, 1}, negIntNonnegWeight b, Or.inr (Or.inl rfl), hc, hq⟩
  · rcases eq_or_ne b d with rfl | hdb
    · obtain ⟨hc, hq⟩ := negIntNonneg_isWeightFunction hb
      obtain ⟨hc_neg, hq_neg⟩ := isWeightCoeffSet_and_isWeightFunction_neg hc hq
      have hQ_neg : -({(-2 : ℂ), -1, 0, 1} : Set ℂ) = {-1, 0, 1, 2} := by
        ext x; simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
        norm_num; tauto
      rw [neg_add_self_eq, show -(((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)) = A by simp [A, neg_intIcc],
        hQ_neg] at hc_neg hq_neg
      exact ⟨{-1, 0, 1, 2}, fun u ↦ -negIntNonnegWeight b (-u),
        Or.inr (Or.inr rfl), hc_neg, hq_neg⟩
    · obtain ⟨hc, hq⟩ := negIntInterior_isWeightFunction (b := b) (d := d) hb (by omega) (by omega)
      exact ⟨{-1, 0, 1}, negIntInteriorWeight b d, Or.inl rfl, hc, hq⟩

/-- For every `2 ≤ b` and `0 ≤ d ≤ b`, the negative integer base system `(-b, {-d, ..., b - d})`
allows zero-anticipation parallel addition. -/
theorem negInt_allowsParallelAdditionZeroAnticipation {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ b) :
    AllowsParallelAdditionZeroAnticipation (-(b : ℂ))
      (((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)) := by
  obtain ⟨_, _, _, _, hq⟩ := negInt_isWeightFunction hb hd
  exact allowsParallelAdditionZeroAnticipation_of_weightFunction
    (neg_ne_zero.mpr (by exact_mod_cast (by omega : b ≠ 0)))
    (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩) hq

/-- Every weight coefficients set `Q` for `(-b, {0, ..., b})` (`2 ≤ b`) on `A + A` contains
`{-2, -1, 0, 1}`. -/
theorem negIntNonneg_subset_of_isWeightCoeffSet {b : ℕ} (hb : 2 ≤ b) {Q : Set ℂ}
    (hQ : IsWeightCoeffSet (-(b : ℂ)) (((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ))
      ((((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)) + (((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ))) Q) :
    {(-2 : ℂ), -1, 0, 1} ⊆ Q := by
  let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)
  have hAA : A + A = ((↑) : ℤ → ℂ) '' Set.Icc 0 (2 * (b : ℤ)) := by
    simpa using intIcc_add_self (m := 0) (M := (b : ℤ)) (by omega)
  obtain ⟨_, h0Q, hadj, hsub⟩ := isWeightCoeffSet_iff.mp hQ
  have hadj_int : ∀ q ∈ Q, ∃ n : ℤ, q = (n : ℂ) := fun q hq ↦ by
    have hbot : Algebra.adjoin ℤ ({-(b : ℂ)} : Set ℂ) ≤ ⊥ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨-(b : ℤ), by simp⟩)
    obtain ⟨n, hn⟩ := hbot (hadj q hq)
    exact ⟨n, by simpa [Algebra.algebraMap_eq_smul_one] using hn.symm⟩
  have hstep : ∀ (x c n₀ : ℤ), 0 ≤ x → x ≤ 2 * (b : ℤ) → (c : ℂ) ∈ Q →
      (∀ k n : ℤ, 0 ≤ k → k ≤ (b : ℤ) → x + c = k - (b : ℤ) * n → n = n₀) → (n₀ : ℂ) ∈ Q := by
    intro x c n₀ hxl hxu hcQ huniq
    have hxAA : (x : ℂ) ∈ A + A := by rw [hAA]; exact mem_intIcc_iff.mpr ⟨x, hxl, hxu, rfl⟩
    obtain ⟨a, ha, _, ⟨q', hq'Q, rfl⟩, heq⟩ := hsub (Set.add_mem_add hxAA hcQ)
    obtain ⟨k, hkl, hku, rfl⟩ := mem_intIcc_iff.mp ha; obtain ⟨n, rfl⟩ := hadj_int q' hq'Q
    have heqC : ((x + c : ℤ) : ℂ) = ((k - (b : ℤ) * n : ℤ) : ℂ) := by
      dsimp only [smul_eq_mul] at heq; push_cast; linear_combination -heq
    rwa [huniq k n hkl hku (Int.cast_injective heqC)] at hq'Q
  have hm1 : (-1 : ℂ) ∈ Q := by
    simpa using hstep (2 * (b : ℤ) - 1) 0 (-1) (by omega) (by omega) (by simpa using h0Q)
      fun _ _ _ _ _ ↦ by nlinarith
  have hp1 : (1 : ℂ) ∈ Q := by
    simpa using hstep 0 (-1) 1 le_rfl (by omega) (by simpa using hm1) fun _ _ _ _ _ ↦ by nlinarith
  have hm2 : (-2 : ℂ) ∈ Q := by
    simpa using hstep (2 * (b : ℤ)) 1 (-2) (by omega) le_rfl (by simpa using hp1)
      fun _ _ _ _ _ ↦ by nlinarith
  rintro z (rfl | rfl | rfl | rfl); exacts [hm2, hm1, h0Q, hp1]

/-- None of `{-1, 0, 1}`, `{0, 1, 2}`, or `{-2, -1, 0}` is a weight coefficients set for
`(-b, {0, ..., b})` (`2 ≤ b`) on `A + A`. -/
theorem negIntNonneg_not_three_elem_isWeightCoeffSet {b : ℕ} (hb : 2 ≤ b) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc 0 (b : ℤ)
    ¬ IsWeightCoeffSet (-(b : ℂ)) A (A + A) {-1, 0, 1} ∧
      ¬ IsWeightCoeffSet (-(b : ℂ)) A (A + A) {0, 1, 2} ∧
      ¬ IsWeightCoeffSet (-(b : ℂ)) A (A + A) {-2, -1, 0} :=
  ⟨fun h ↦ by have := negIntNonneg_subset_of_isWeightCoeffSet hb h (by simp : (-2 : ℂ) ∈ _)
              norm_num at this,
   fun h ↦ by have := negIntNonneg_subset_of_isWeightCoeffSet hb h (by simp : (-1 : ℂ) ∈ _)
              norm_num at this,
   fun h ↦ by have := negIntNonneg_subset_of_isWeightCoeffSet hb h (by simp : (1 : ℂ) ∈ _)
              norm_num at this⟩

/-! ### Sections 7.2.1 & 7.3.2: Stride-`ℓ` Conversions and Complex Roots of Integers -/

/-- Stride-`ℓ` local digit conversion in base `β` induced by a length-`r` weight function `q` for
base `β ^ ℓ`. -/
noncomputable def strideConversion (β : ℂ) (ℓ r : ℕ) (q : (Fin r → ℂ) → ℂ) (w : ℤ → ℂ)
    (j : ℤ) : ℂ :=
  w j + q (fun i ↦ w (j - ((i.1 + 1) * ℓ : ℕ))) - β ^ ℓ * q (fun i ↦ w (j - (i.1 * ℓ : ℕ)))
theorem strideConversion_def (β : ℂ) (ℓ r : ℕ) (q : (Fin r → ℂ) → ℂ) (w : ℤ → ℂ) (j : ℤ) :
    strideConversion β ℓ r q w j = w j + q (fun i ↦ w (j - ((i.1 + 1) * ℓ : ℕ))) -
      β ^ ℓ * q (fun i ↦ w (j - (i.1 * ℓ : ℕ))) := rfl
@[simp, grind =] theorem strideConversion_apply (β : ℂ) (ℓ r : ℕ) (q : (Fin r → ℂ) → ℂ) (w : ℤ → ℂ)
    (j : ℤ) : strideConversion β ℓ r q w j = w j + q (fun i ↦ w (j - ((i.1 + 1) * ℓ : ℕ))) -
      β ^ ℓ * q (fun i ↦ w (j - (i.1 * ℓ : ℕ))) := rfl

/-- A length-`r` weight function for `β ^ ℓ` (`0 < ℓ`, `β ≠ 0`) induces an `(r * ℓ, 0)`-local
digit set conversion from `B` to `A` in base `β`. -/
theorem isDigitSetConversion_and_isLocalWith_strideConversion {β : ℂ} {A B Q : Set ℂ} {ℓ r : ℕ}
    {q : (Fin r → ℂ) → ℂ} (hℓ : 0 < ℓ) (hβ : β ≠ 0) (h0A : (0 : ℂ) ∈ A) (h0B : (0 : ℂ) ∈ B)
    (hq : IsWeightFunction (β ^ ℓ) A B Q r q) :
    IsDigitSetConversion β B A (strideConversion β ℓ r q) ∧
      IsLocalWith (r * ℓ) 0 B A (strideConversion β ℓ r q) := by
  classical
  obtain ⟨_, _, hq0, hstep⟩ := isWeightFunction_iff.mp hq
  refine ⟨isDigitSetConversion_iff.mpr ⟨h0A, h0B, fun w hw j ↦ ?_, fun w _ hsupp ↦ ?_⟩,
    isLocalWith_iff.mpr ⟨fun u ↦ u 0 + q (fun i ↦ u ⟨(i.1 + 1) * ℓ, by have := i.2; nlinarith⟩) -
      β ^ ℓ * q (fun i ↦ u ⟨i.1 * ℓ, by have := i.2; nlinarith⟩),
      fun u hu ↦ by simpa using hstep (fun m : Fin (r + 1) ↦
        u ⟨m.1 * ℓ, by have := m.2; nlinarith⟩) (fun _ ↦ hu _),
      fun w _ j ↦ by simp [strideConversion_apply]⟩⟩
  · simpa [strideConversion_apply] using
      hstep (fun i : Fin (r + 1) ↦ w (j - (i.1 * ℓ : ℕ))) fun _ ↦ hw _
  · let S' : Finset ℤ := hsupp.toFinset.biUnion fun k ↦ Finset.Icc k (k + (r * ℓ : ℕ))
    let T : Finset ℤ := S' ∪ S'.image (· + (ℓ : ℤ))
    let c : ℤ → ℂ := fun j ↦ q (fun i : Fin r ↦ w (j - (i.1 * ℓ : ℕ)))
    have hc_eq : ∀ j, strideConversion β ℓ r q w j = w j + c (j - (ℓ : ℤ)) - β ^ ℓ * c j :=
      fun j ↦ by
        simp only [c, strideConversion_apply]; congr 2; congr 1; ext i; congr 1; push_cast; ring
    have hc_supp : Function.support c ⊆ (S' : Set ℤ) := fun j hj ↦ by
      by_contra hjS
      have hw0 : (fun i : Fin r ↦ w (j - (i.1 * ℓ : ℕ))) = fun _ ↦ 0 := funext fun i ↦
        Function.notMem_support.mp fun hne ↦ hjS (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨j - (i.1 * ℓ : ℕ), (Set.Finite.mem_toFinset hsupp).mpr hne, Finset.mem_Icc.mpr
            ⟨by omega,
             by have := i.2; have := Nat.mul_le_mul_right ℓ (by omega : i.1 ≤ r); omega⟩⟩))
      exact hj (by dsimp only [c]; rw [hw0, hq0])
    have hsT : Function.support w ⊆ (T : Set ℤ) := fun j hj ↦ Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, (Set.Finite.mem_toFinset hsupp).mpr hj, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩))
    have hzT : Function.support (strideConversion β ℓ r q w) ⊆ (T : Set ℤ) := fun j hj ↦ by
      by_contra hjT
      have hwj : w j = 0 := Function.notMem_support.mp fun h ↦ hjT (hsT h)
      have hcj : c j = 0 := Function.notMem_support.mp fun h ↦
        hjT (Finset.mem_coe.mpr (Finset.mem_union_left _ (hc_supp h)))
      have hcjℓ : c (j - (ℓ : ℤ)) = 0 := Function.notMem_support.mp fun h ↦
        hjT (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j - (ℓ : ℤ), hc_supp h, by omega⟩)))
      exact hj (by rw [hc_eq j, hwj, hcjℓ, hcj]; ring)
    refine ⟨T.finite_toSet.subset hzT, ?_⟩
    rw [evalSeq_eq_sum_of_finite_support hsT, evalSeq_eq_sum_of_finite_support hzT]
    have hterm : ∀ j ∈ T, strideConversion β ℓ r q w j * β ^ j =
        w j * β ^ j + (c (j - (ℓ : ℤ)) * β ^ j - c j * β ^ (j + (ℓ : ℤ))) := fun j _ ↦ by
      rw [hc_eq j, zpow_add₀ hβ j (ℓ : ℤ), zpow_natCast]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsh1 : ∑ j ∈ T, c (j - (ℓ : ℤ)) * β ^ j =
        ∑ j ∈ S'.image (· + (ℓ : ℤ)), c (j - (ℓ : ℤ)) * β ^ j :=
      (Finset.sum_subset Finset.subset_union_right fun j _ hj_not ↦ by
        simp [Function.notMem_support.mp fun h ↦
          hj_not (Finset.mem_image.mpr ⟨j - (ℓ : ℤ), hc_supp h, by omega⟩)]).symm
    have hsh2 : ∑ j ∈ T, c j * β ^ (j + (ℓ : ℤ)) = ∑ j ∈ S', c j * β ^ (j + (ℓ : ℤ)) :=
      (Finset.sum_subset Finset.subset_union_left fun j _ hj_not ↦ by
        simp [Function.notMem_support.mp fun h ↦ hj_not (hc_supp h)]).symm
    rw [hsh1, hsh2, Finset.sum_image fun _ _ _ _ hab ↦ by omega]
    simp only [add_sub_cancel_right, sub_self, add_zero]

private lemma stride_of_weight2 {β : ℂ} {A Q : Set ℂ} {ℓ : ℕ} {q : (Fin 2 → ℂ) → ℂ} (hℓ : 0 < ℓ)
    (hβ : β ≠ 0) (h0A : (0 : ℂ) ∈ A) (hq : IsWeightFunction (β ^ ℓ) A (A + A) Q 2 q) :
    IsDigitSetConversion β (A + A) A (strideConversion β ℓ 2 q) ∧
      IsLocalWith (2 * ℓ) 0 (A + A) A (strideConversion β ℓ 2 q) ∧
      IsPLocal (2 * ℓ + 1) (A + A) A (strideConversion β ℓ 2 q) := by
  obtain ⟨hc, hl⟩ := isDigitSetConversion_and_isLocalWith_strideConversion hℓ hβ h0A
    (by simpa using Set.add_mem_add h0A h0A) hq
  exact ⟨hc, hl, isPLocal_iff.mpr ⟨2 * ℓ, 0, rfl, hl⟩⟩

/-- Every `ℓ`-th root `β` of a positive integer `b ≥ 2` (`0 < ℓ`) admits `(2 * ℓ + 1)`-local
zero-anticipation parallel addition on `{-d, ..., b - d}` (`d ≤ b`). -/
theorem rootOfPosInt_allowsParallelAdditionZeroAnticipation {β : ℂ} {b d ℓ : ℕ}
    (hb : 2 ≤ b) (hd : d ≤ b) (hℓ : 0 < ℓ) (hβ : β ^ ℓ = (b : ℂ)) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)
    AllowsParallelAdditionZeroAnticipation β A ∧
      ∃ φ, IsDigitSetConversion β (A + A) A φ ∧ IsLocalWith (2 * ℓ) 0 (A + A) A φ ∧
        IsPLocal (2 * ℓ + 1) (A + A) A φ := by
  intro A; have hβ0 : β ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr (by omega : b ≠ 0) (by rw [h0, zero_pow hℓ.ne'] at hβ; exact hβ.symm)
  obtain ⟨_, q, _, _, hq⟩ := parhami_isWeightFunction hb hd; rw [← hβ] at hq
  obtain ⟨hc, hl, hp⟩ :=
    stride_of_weight2 hℓ hβ0 (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩) hq
  exact ⟨allowsParallelAdditionZeroAnticipation_iff.mpr ⟨_, 2 * ℓ, hc, hl⟩, _, hc, hl, hp⟩

/-- Every `ℓ`-th root `β` of a negative integer `-b` (`2 ≤ b`, `0 < ℓ`) admits `(2 * ℓ + 1)`-local
zero-anticipation parallel addition on `{-d, ..., b - d}` (`d ≤ b`). -/
theorem rootOfNegInt_allowsParallelAdditionZeroAnticipation {β : ℂ} {b d ℓ : ℕ}
    (hb : 2 ≤ b) (hd : d ≤ b) (hℓ : 0 < ℓ) (hβ : β ^ ℓ = -(b : ℂ)) :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(d : ℤ)) ((b : ℤ) - d)
    AllowsParallelAdditionZeroAnticipation β A ∧
      ∃ φ, IsDigitSetConversion β (A + A) A φ ∧ IsLocalWith (2 * ℓ) 0 (A + A) A φ ∧
        IsPLocal (2 * ℓ + 1) (A + A) A φ := by
  intro A; have hβ0 : β ≠ 0 := fun h0 ↦ neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
    (by rw [h0, zero_pow hℓ.ne'] at hβ; exact hβ.symm)
  obtain ⟨_, q, _, _, hq⟩ := negInt_isWeightFunction hb hd; rw [← hβ] at hq
  obtain ⟨hc, hl, hp⟩ :=
    stride_of_weight2 hℓ hβ0 (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩) hq
  exact ⟨allowsParallelAdditionZeroAnticipation_iff.mpr ⟨_, 2 * ℓ, hc, hl⟩, _, hc, hl, hp⟩

private lemma I_mul_sqrt_two_sq : (Complex.I * Real.sqrt 2) ^ 2 = -2 := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
private lemma I_mul_sqrt_two_im_ne_zero : (Complex.I * Real.sqrt 2).im ≠ 0 := by
  rw [show (Complex.I * Real.sqrt 2).im = Real.sqrt 2 by simp]; positivity

/-- The minimal polynomial of `i√2` over `ℤ` is `X ^ 2 + 2`. -/
theorem minpoly_int_I_mul_sqrt_two : minpoly ℤ (Complex.I * Real.sqrt 2) = X ^ 2 + 2 := by
  simpa using (minpoly_int_and_isExpanding_of_quadratic_nonreal I_mul_sqrt_two_im_ne_zero
    (c₁ := 0) (c₀ := 2) (by rw [I_mul_sqrt_two_sq]; norm_num)).1

/-- The complex root base `i√2` is an expanding algebraic integer. -/
theorem isExpanding_I_mul_sqrt_two : IsExpanding (Complex.I * Real.sqrt 2) :=
  (minpoly_int_and_isExpanding_of_quadratic_nonreal I_mul_sqrt_two_im_ne_zero
    (c₁ := 0) (c₀ := 2) (by rw [I_mul_sqrt_two_sq]; norm_num)).2 le_rfl

/-- Minimal alphabet bound `max |m(0)| |m(1)| = 3` for `i√2`. -/
theorem max_eval_minpoly_I_mul_sqrt_two :
    max ((minpoly ℤ (Complex.I * Real.sqrt 2)).eval 0).natAbs
      ((minpoly ℤ (Complex.I * Real.sqrt 2)).eval 1).natAbs = 3 := by
  rw [minpoly_int_I_mul_sqrt_two]; simp only [eval_add, eval_pow, eval_X, eval_ofNat]; decide

/-- Explicit `5`-local (`IsLocalWith 4 0`) parallel conversion for `(i√2, {0, 1, 2})`. -/
theorem I_mul_sqrt_two_conversion_nonneg :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc 0 2
    let φ := strideConversion (Complex.I * Real.sqrt 2) 2 2 (negIntNonnegWeight 2)
    IsDigitSetConversion (Complex.I * Real.sqrt 2) (A + A) A φ ∧
      IsLocalWith 4 0 (A + A) A φ ∧ IsPLocal 5 (A + A) A φ :=
  stride_of_weight2 (by omega) isExpanding_I_mul_sqrt_two.ne_zero (by simp)
    ((by simpa using I_mul_sqrt_two_sq : (Complex.I * Real.sqrt 2) ^ 2 = -(2 : ℂ)).symm ▸
      (negIntNonneg_isWeightFunction (b := 2) le_rfl).2)

/-- Explicit `5`-local (`IsLocalWith 4 0`) parallel conversion for `(i√2, {-1, 0, 1})`. -/
theorem I_mul_sqrt_two_conversion_symm :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-1) 1
    let φ := strideConversion (Complex.I * Real.sqrt 2) 2 2 (negIntInteriorWeight 2 1)
    IsDigitSetConversion (Complex.I * Real.sqrt 2) (A + A) A φ ∧
      IsLocalWith 4 0 (A + A) A φ ∧ IsPLocal 5 (A + A) A φ :=
  stride_of_weight2 (by omega) isExpanding_I_mul_sqrt_two.ne_zero
    (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩)
    ((by simpa using I_mul_sqrt_two_sq : (Complex.I * Real.sqrt 2) ^ 2 = -(2 : ℂ)).symm ▸
      (negIntInterior_isWeightFunction (b := 2) (d := 1) le_rfl le_rfl le_rfl).2)

private lemma two_mul_I_sq : (2 * Complex.I) ^ 2 = -4 := by ring_nf; rw [Complex.I_sq]; ring

/-- The minimal polynomial of the Knuth base `2i` over `ℤ` is `X ^ 2 + 4`. -/
theorem minpoly_int_two_mul_I : minpoly ℤ (2 * Complex.I) = X ^ 2 + 4 := by
  simpa using (minpoly_int_and_isExpanding_of_quadratic_nonreal (by simp)
    (c₁ := 0) (c₀ := 4) (by rw [two_mul_I_sq]; norm_num)).1

/-- The Knuth base `2i` is an expanding algebraic integer. -/
theorem isExpanding_two_mul_I : IsExpanding (2 * Complex.I) :=
  (minpoly_int_and_isExpanding_of_quadratic_nonreal (by simp)
    (c₁ := 0) (c₀ := 4) (by rw [two_mul_I_sq]; norm_num)).2 (by omega)

/-- Minimal alphabet bound `max |m(0)| |m(1)| = 5` for the Knuth base `2i`. -/
theorem max_eval_minpoly_two_mul_I :
    max ((minpoly ℤ (2 * Complex.I)).eval 0).natAbs
      ((minpoly ℤ (2 * Complex.I)).eval 1).natAbs = 5 := by
  rw [minpoly_int_two_mul_I]; simp only [eval_add, eval_pow, eval_X, eval_ofNat]; decide

/-- Explicit `5`-local (`IsLocalWith 4 0`) parallel conversion for `(2i, {0, ..., 4})`. -/
theorem two_mul_I_conversion_nonneg :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc 0 4
    let φ := strideConversion (2 * Complex.I) 2 2 (negIntNonnegWeight 4)
    IsDigitSetConversion (2 * Complex.I) (A + A) A φ ∧
      IsLocalWith 4 0 (A + A) A φ ∧ IsPLocal 5 (A + A) A φ :=
  stride_of_weight2 (by omega) isExpanding_two_mul_I.ne_zero (by simp)
    ((by simpa using two_mul_I_sq : (2 * Complex.I) ^ 2 = -(4 : ℂ)).symm ▸
      (negIntNonneg_isWeightFunction (b := 4) (by omega)).2)

/-- Explicit `5`-local (`IsLocalWith 4 0`) parallel conversion for `(2i, {-2, ..., 2})`. -/
theorem two_mul_I_conversion_symm :
    let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-2) 2
    let φ := strideConversion (2 * Complex.I) 2 2 (negIntInteriorWeight 4 2)
    IsDigitSetConversion (2 * Complex.I) (A + A) A φ ∧
      IsLocalWith 4 0 (A + A) A φ ∧ IsPLocal 5 (A + A) A φ :=
  stride_of_weight2 (by omega) isExpanding_two_mul_I.ne_zero
    (mem_intIcc_iff.mpr ⟨0, by omega, by omega, by simp⟩)
    ((by simpa using two_mul_I_sq : (2 * Complex.I) ^ 2 = -(4 : ℂ)).symm ▸
      (negIntInterior_isWeightFunction (b := 4) (d := 2) (by omega) (by omega) (by omega)).2)

end Papers.arxiv_1801_01062
