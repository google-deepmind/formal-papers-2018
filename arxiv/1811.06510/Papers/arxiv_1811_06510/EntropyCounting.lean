module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.Hamming

/-!
# Entropy Counting, Discrete Cube Carriers, and Harmonic Analysis Bound

This module formalizes the combinatorial, algebraic, and Fourier-analytic primitives shared by
both the hypercube and general two-cube sections of Rao and Yehudayoff,
*"Anti-concentration in most directions"* (`arXiv:1811.06510v2`, `CC BY 4.0`):

1. **Base-2 binary entropy counting (`sum_range_choose_le`, `card_finset_card_le`)**: bounds the
   number of subsets of `[n]` of cardinality at most `p * n` (`0 < p ≤ 1 / 2`) by
   `2 ^ (n * InformationTheory.binEntropyBase2 p)`, and proves existence of the parameters
   `0 < κ ≤ 1 / 4 < 1 / 2` and `0 < τ < 1 / 2 ≤ 1` solving
   `H₂(1 / log₂(1 / κ)) = τ + H₂(τ) = λ` for any `λ ∈ (0, 1]`.
2. **Cube carriers and Hamming distance (`twoCube`, `twoCubeFinset`, `pmOneCube`, `pmOneFinset`,
   `realTwoCube`, `intInner`, `zmod2ToPMOne`)**: models discrete two-cubes `A ⊆ ℤ^n`, real
   two-cubes, the `±1`-cube, and the Hamming-distance inner-product identity
   `⟨X, Y⟩ = n - 2 Δ(X, Y)` on `F₂^n`.
3. **Harmonic analysis reduction (`prob_dotProduct_eq_le_integral`,
   `prob_dotProduct_eq_le_integral_haarAddCircle`)**: proves the integral identity for `ℤ`-valued
   phases on `UnitAddCircle` and `[0, 1]` and deduces the pointwise concentration bound
   `max_{k ∈ ℤ} Pr_Y[⟨x, Y⟩ = k] ≤ ∫_0^1 |E_Y[exp(2 π i θ ⟨x, Y⟩)]| dθ`.
4. **Unique-decoding trigonometric claim (`one_good_choice`, `one_good_choice_sq`,
   `one_good_choice_unique`)**: shows
   `max {|sin(φ + η u)|, |sin(φ + η v)|} ≥ |sin(η (u - v))| / 2` for all `φ, η ∈ ℝ`, `u, v ∈ ℤ`.

## Main declarations

* `Papers.arxiv_1811_06510.sum_range_choose_le`,
  `Papers.arxiv_1811_06510.card_finset_card_le`,
  `Papers.arxiv_1811_06510.exists_kappa_tau_of_lambda`:
  binary-entropy binomial sum bound and parameter existence (`(1)`).
* `Papers.arxiv_1811_06510.twoCube`, `Papers.arxiv_1811_06510.twoCubeFinset`,
  `Papers.arxiv_1811_06510.twoCubeDiff`, `Papers.arxiv_1811_06510.pmOneCube`,
  `Papers.arxiv_1811_06510.pmOneFinset`, `Papers.arxiv_1811_06510.realTwoCube`,
  `Papers.arxiv_1811_06510.realTwoCubeFinset`, `Papers.arxiv_1811_06510.realTwoCubeDiff`,
  `Papers.arxiv_1811_06510.intInner`, `Papers.arxiv_1811_06510.zmod2ToPMOne`,
  `Papers.arxiv_1811_06510.intInner_zmod2ToPMOne_eq_sub_two_mul_hammingDist`:
  discrete/real two-cube carriers and Hamming-distance inner-product identity.
* `Papers.arxiv_1811_06510.prob_dotProduct_eq_le_integral_haarAddCircle`,
  `Papers.arxiv_1811_06510.prob_dotProduct_eq_le_integral`:
  harmonic analysis inequality (`(⋆)`).
* `Papers.arxiv_1811_06510.one_good_choice`,
  `Papers.arxiv_1811_06510.one_good_choice_sq`,
  `Papers.arxiv_1811_06510.one_good_choice_unique`:
  two-value sine lower bound (Claim 7).

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Two-cube definition (lines 226–230) and real two-cube remark (lines 423–426): `twoCube`,
    `twoCubeFinset`, `twoCubeDiff`, `realTwoCube`, `realTwoCubeFinset`, `realTwoCubeDiff`.
  * Additive combinatorics Hamming identity (lines 549–557):
    `intInner_zmod2ToPMOne_eq_sub_two_mul_hammingDist`.
  * Section 2 harmonic analysis `(⋆)` (lines 572–580): `prob_dotProduct_eq_le_integral`,
    `prob_dotProduct_eq_le_integral_haarAddCircle`.
  * Section 3.2 equation `(1)` and entropy counting (lines 790–795, 800, 844, 846):
    `exists_kappa_tau_of_lambda`, `sum_range_choose_le`, `card_finset_card_le`.
  * Claim 7 (lines 928–956): `one_good_choice`, `one_good_choice_sq`,
    `one_good_choice_unique`.
-/

@[expose] public section

open MeasureTheory PaperLib
open scoped BigOperators ComplexConjugate Real

namespace Papers.arxiv_1811_06510

section EntropyCounting

/-- Base-2 binary entropy bound on sums of binomial coefficients: for `0 < p ≤ 1 / 2`,
`∑ j ∈ range (⌊p * n⌋₊ + 1), (n choose j) ≤ 2 ^ (n * InformationTheory.binEntropyBase2 p)`. -/
theorem sum_range_choose_le (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    ((∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), n.choose j : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hp_lt1 : p < 1 := lt_of_le_of_lt hp1 (by norm_num)
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hratio_pos : 0 < p / (1 - p) := div_pos hp0 h1mp_pos
  have hratio_le1 : p / (1 - p) ≤ 1 := by
    rw [div_le_one h1mp_pos]
    linarith
  have h2rpow : (2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 p) =
      Real.exp ((n : ℝ) * Real.binEntropy p) := by
    rw [InformationTheory.binEntropyBase2_def, Real.rpow_def_of_pos (by norm_num)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    congr 1
    field_simp
  rw [h2rpow]
  have hexp_neg : Real.exp (-((n : ℝ) * Real.binEntropy p)) =
      (1 - p) ^ n * (p / (1 - p)) ^ ((n : ℝ) * p) := by
    have hbin : Real.binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog_def]
      ring
    rw [hbin, mul_neg, neg_neg]
    have hmul : (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) =
        (n : ℝ) * Real.log (1 - p) + Real.log (p / (1 - p)) * ((n : ℝ) * p) := by
      rw [Real.log_div hp0.ne' h1mp_pos.ne']
      ring
    rw [hmul, Real.exp_add, Real.exp_nat_mul, Real.exp_log h1mp_pos,
      ← Real.rpow_def_of_pos hratio_pos]
  have hpos_exp : 0 < Real.exp ((n : ℝ) * Real.binEntropy p) := Real.exp_pos _
  have hfloor_le : ⌊p * n⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    nlinarith
  have hterm : ∀ j ∈ Finset.range (⌊p * n⌋₊ + 1),
      Real.exp (-((n : ℝ) * Real.binEntropy p)) * (n.choose j : ℝ) ≤
        (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    intro j hj
    have hj_floor : j ≤ ⌊p * n⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjn : j ≤ n := le_trans hj_floor hfloor_le
    have hj_real : (j : ℝ) ≤ (n : ℝ) * p := by
      calc
        (j : ℝ) ≤ (⌊p * n⌋₊ : ℝ) := Nat.cast_le.mpr hj_floor
        _ ≤ p * n := Nat.floor_le (by positivity)
        _ = (n : ℝ) * p := mul_comm p n
    have hrpow : (p / (1 - p)) ^ ((n : ℝ) * p) ≤ (p / (1 - p)) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hj_real
    have hpow_eq : (1 - p) ^ n * (p / (1 - p)) ^ (j : ℝ) = p ^ j * (1 - p) ^ (n - j) := by
      rw [Real.rpow_natCast, div_pow]
      have hpow_sub : (1 - p) ^ n = (1 - p) ^ j * (1 - p) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      rw [hpow_sub]
      have h1j : (1 - p) ^ j ≠ 0 := pow_ne_zero j h1mp_pos.ne'
      field_simp
    have hmul_le : Real.exp (-((n : ℝ) * Real.binEntropy p)) ≤ p ^ j * (1 - p) ^ (n - j) := by
      rw [hexp_neg, ← hpow_eq]
      exact mul_le_mul_of_nonneg_left hrpow (pow_nonneg h1mp_pos.le n)
    calc
      Real.exp (-((n : ℝ) * Real.binEntropy p)) * (n.choose j : ℝ)
        ≤ (p ^ j * (1 - p) ^ (n - j)) * (n.choose j : ℝ) :=
          mul_le_mul_of_nonneg_right hmul_le (Nat.cast_nonneg _)
      _ = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by ring
  have hsum_le :
      Real.exp (-((n : ℝ) * Real.binEntropy p)) *
          ((∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), n.choose j : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsum_full :
      ∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hfloor_le 1)) ?_
    intro j _ _
    positivity
  have hbinom :
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
    have h := (add_pow p (1 - p) n).symm
    rw [add_sub_cancel, one_pow] at h
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    ring
  have hfin := hsum_le.trans (hsum_full.trans_eq hbinom)
  calc
    ((∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), n.choose j : ℕ) : ℝ)
      = Real.exp ((n : ℝ) * Real.binEntropy p) *
          (Real.exp (-((n : ℝ) * Real.binEntropy p)) *
            ((∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), n.choose j : ℕ) : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((n : ℝ) * Real.binEntropy p) * 1 :=
          mul_le_mul_of_nonneg_left hfin hpos_exp.le
    _ = Real.exp ((n : ℝ) * Real.binEntropy p) := mul_one _

/-- The number of subsets `S ⊆ Fin n` of size at most `p * n` (`0 < p ≤ 1 / 2`) is at most
`2 ^ (n * InformationTheory.binEntropyBase2 p)`. -/
theorem card_finset_card_le (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    ((Finset.univ.filter fun S : Finset (Fin n) ↦ (S.card : ℝ) ≤ p * n).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * InformationTheory.binEntropyBase2 p) := by
  classical
  let k : ℕ := ⌊p * n⌋₊
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) ↦ (S.card : ℝ) ≤ p * n) ⊆
      (Finset.range (k + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_biUnion]
    refine ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hS.2)), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
  have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
      fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
    intro i _ j _ hij S hSi hSj
    simp only [Finset.bot_eq_empty, Finset.subset_empty]
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hxi := Finset.mem_powersetCard.mp (hSi hx)
    have hxj := Finset.mem_powersetCard.mp (hSj hx)
    exact hij (hxi.2.symm.trans hxj.2)
  have hcard :
      (Finset.univ.filter fun S : Finset (Fin n) ↦ (S.card : ℝ) ≤ p * n).card ≤
        ∑ j ∈ Finset.range (k + 1), n.choose j := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_biUnion hdisj]
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcardR :
      ((Finset.univ.filter fun S : Finset (Fin n) ↦ (S.card : ℝ) ≤ p * n).card : ℝ) ≤
        ((∑ j ∈ Finset.range (k + 1), n.choose j : ℕ) : ℝ) := by
    exact_mod_cast hcard
  exact hcardR.trans (sum_range_choose_le n hp0 hp1)

/-- Existence of parameters `κ ∈ (0, 1 / 4]` and `τ ∈ (0, 1 / 2)` solving
`H₂(1 / log₂(1 / κ)) = τ + H₂(τ) = λ` for any `λ ∈ (0, 1]`. -/
theorem exists_kappa_tau_of_lambda {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ κ τ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ κ < 1 / 2 ∧ 0 < τ ∧ τ < 1 / 2 ∧ τ ≤ 1 ∧
      1 / Real.logb 2 (1 / κ) ≤ 1 / 2 ∧
      InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam ∧
      τ + InformationTheory.binEntropyBase2 τ = lam := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcontH : Continuous InformationTheory.binEntropyBase2 := by
    have : InformationTheory.binEntropyBase2 = fun t ↦ Real.binEntropy t / Real.log 2 :=
      funext InformationTheory.binEntropyBase2_def
    rw [this]
    exact Real.binEntropy_continuous.div_const _
  have hhalf_eq : InformationTheory.binEntropyBase2 (1 / 2) = 1 := by
    rw [InformationTheory.binEntropyBase2_def, one_div, Real.binEntropy_two_inv,
      div_self hlog2.ne']
  have hmem_lam : lam ∈ Set.Icc (InformationTheory.binEntropyBase2 0)
      (InformationTheory.binEntropyBase2 (1 / 2)) := by
    rw [InformationTheory.binEntropyBase2_zero, hhalf_eq]
    exact ⟨hlam0.le, hlam1⟩
  obtain ⟨p, ⟨hp0_le, hp1_le⟩, hp_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcontH.continuousOn hmem_lam
  have hp_pos : 0 < p := by
    rcases eq_or_lt_of_le hp0_le with rfl | hpos
    · rw [InformationTheory.binEntropyBase2_zero] at hp_eq
      linarith
    · exact hpos
  let κ : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hinv_le : 2 ≤ 1 / p := by
    rw [le_div_iff₀ hp_pos]
    linarith
  have hκ_le4 : κ ≤ 1 / 4 := by
    have hpow : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := by
      have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hrec : κ = ((2 : ℝ) ^ (1 / p))⁻¹ := by
      dsimp [κ]
      rw [Real.rpow_neg (by norm_num)]
    rw [hrec]
    simpa [one_div] using inv_anti₀ (by norm_num) h4
  have hlogκ : Real.logb 2 (1 / κ) = 1 / p := by
    have hinvκ : 1 / κ = (2 : ℝ) ^ (1 / p) := by
      dsimp [κ]
      rw [one_div, Real.rpow_neg (by norm_num), inv_inv]
    rw [hinvκ, Real.logb_rpow (by norm_num) (by norm_num)]
  have hinvlog : 1 / Real.logb 2 (1 / κ) = p := by
    rw [hlogκ, one_div_one_div]
  let g : ℝ → ℝ := fun t ↦ t + InformationTheory.binEntropyBase2 t
  have hcont_g : Continuous g := continuous_id.add hcontH
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : g (1 / 2) = 3 / 2 := by
    dsimp [g]
    rw [hhalf_eq]
    norm_num
  have hmem_g : lam ∈ Set.Icc (g 0) (g (1 / 2)) := by
    rw [hg0, hg_half]
    exact ⟨hlam0.le, by linarith⟩
  obtain ⟨τ, ⟨hτ0_le, hτ_le_half⟩, hτ_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont_g.continuousOn hmem_g
  have hτ_pos : 0 < τ := by
    rcases eq_or_lt_of_le hτ0_le with rfl | hpos
    · rw [hg0] at hτ_eq
      linarith
    · exact hpos
  have hτ_lt_half : τ < 1 / 2 := by
    rcases lt_or_eq_of_le hτ_le_half with hlt | rfl
    · exact hlt
    · rw [hg_half] at hτ_eq
      linarith
  refine ⟨κ, τ, hκ_pos, hκ_le4, by linarith, hτ_pos, hτ_lt_half, by linarith, ?_, ?_, hτ_eq⟩
  · rwa [hinvlog]
  · rwa [hinvlog]

end EntropyCounting

section CubeCarriers

/-- A discrete two-cube `A ⊆ ℤ^n` with coordinate endpoints `u, v : Fin n → ℤ`:
the Cartesian product `∏ j, {u j, v j}`. -/
def twoCube {n : ℕ} (u v : Fin n → ℤ) : Set (Fin n → ℤ) :=
  Set.pi Set.univ fun j ↦ ({u j, v j} : Set ℤ)

/-- Definitional unfolding of `twoCube`. -/
theorem twoCube_def {n : ℕ} (u v : Fin n → ℤ) :
    twoCube u v = Set.pi Set.univ fun j ↦ ({u j, v j} : Set ℤ) :=
  rfl

/-- Membership characterization for `twoCube`. -/
@[simp, grind =]
theorem mem_twoCube_iff {n : ℕ} {u v x : Fin n → ℤ} :
    x ∈ twoCube u v ↔ ∀ j : Fin n, x j = u j ∨ x j = v j := by
  simp [twoCube_def]

/-- Finite-set carrier of a discrete two-cube `A ⊆ ℤ^n`. -/
def twoCubeFinset {n : ℕ} (u v : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j ↦ ({u j, v j} : Finset ℤ)

/-- Definitional unfolding of `twoCubeFinset`. -/
theorem twoCubeFinset_def {n : ℕ} (u v : Fin n → ℤ) :
    twoCubeFinset u v = Fintype.piFinset fun j ↦ ({u j, v j} : Finset ℤ) :=
  rfl

/-- Membership characterization for `twoCubeFinset`. -/
@[simp, grind =]
theorem mem_twoCubeFinset_iff {n : ℕ} {u v x : Fin n → ℤ} :
    x ∈ twoCubeFinset u v ↔ ∀ j : Fin n, x j = u j ∨ x j = v j := by
  simp [twoCubeFinset_def]

/-- Coercion of `twoCubeFinset u v` to a set equals `twoCube u v`. -/
@[simp, grind =]
theorem coe_twoCubeFinset {n : ℕ} (u v : Fin n → ℤ) :
    (twoCubeFinset u v : Set (Fin n → ℤ)) = twoCube u v := by
  ext x
  simp

/-- A non-degenerate two-cube (`u j ≠ v j` for all `j`) has cardinality `2 ^ n`. -/
theorem card_twoCubeFinset_of_ne {n : ℕ} {u v : Fin n → ℤ} (h : ∀ j : Fin n, u j ≠ v j) :
    (twoCubeFinset u v).card = 2 ^ n := by
  rw [twoCubeFinset_def, Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, ({u j, v j} : Finset ℤ).card = 2 :=
    fun j ↦ Finset.card_pair (h j)
  simp [h2]

/-- Every two-cube `twoCubeFinset u v` has cardinality at most `2 ^ n`. -/
theorem card_twoCubeFinset_le {n : ℕ} (u v : Fin n → ℤ) :
    (twoCubeFinset u v).card ≤ 2 ^ n := by
  rw [twoCubeFinset_def, Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, ({u j, v j} : Finset ℤ).card ≤ 2 :=
    fun j ↦ Finset.card_le_two
  calc
    ∏ j : Fin n, ({u j, v j} : Finset ℤ).card ≤ ∏ _j : Fin n, 2 :=
      Finset.prod_le_prod fun j _ ↦ h2 j
    _ = 2 ^ n := by simp

/-- The coordinate differences `d_j = u_j - v_j` of a two-cube with endpoints `u, v`. -/
def twoCubeDiff {n : ℕ} (u v : Fin n → ℤ) (j : Fin n) : ℤ :=
  u j - v j

/-- Definitional unfolding of `twoCubeDiff`. -/
@[simp, grind =]
theorem twoCubeDiff_apply {n : ℕ} (u v : Fin n → ℤ) (j : Fin n) :
    twoCubeDiff u v j = u j - v j :=
  rfl

/-- The `±1` hypercube `{±1}^n ⊆ ℤ^n` as a `Set`. -/
def pmOneCube (n : ℕ) : Set (Fin n → ℤ) :=
  twoCube (fun _ ↦ 1) (fun _ ↦ -1)

/-- Definitional unfolding of `pmOneCube`. -/
theorem pmOneCube_def (n : ℕ) :
    pmOneCube n = twoCube (fun _ ↦ 1) (fun _ ↦ -1) :=
  rfl

/-- Membership characterization for `pmOneCube`. -/
@[simp, grind =]
theorem mem_pmOneCube_iff {n : ℕ} {y : Fin n → ℤ} :
    y ∈ pmOneCube n ↔ ∀ j : Fin n, y j = 1 ∨ y j = -1 := by
  simp [pmOneCube_def]

/-- The `±1` hypercube `{±1}^n ⊆ ℤ^n` as a `Finset`. -/
def pmOneFinset (n : ℕ) : Finset (Fin n → ℤ) :=
  twoCubeFinset (fun _ ↦ 1) (fun _ ↦ -1)

/-- Definitional unfolding of `pmOneFinset`. -/
theorem pmOneFinset_def (n : ℕ) :
    pmOneFinset n = twoCubeFinset (fun _ ↦ 1) (fun _ ↦ -1) :=
  rfl

/-- Membership characterization for `pmOneFinset`. -/
@[simp, grind =]
theorem mem_pmOneFinset_iff {n : ℕ} {y : Fin n → ℤ} :
    y ∈ pmOneFinset n ↔ ∀ j : Fin n, y j = 1 ∨ y j = -1 := by
  simp [pmOneFinset_def]

/-- Coercion of `pmOneFinset n` to a set equals `pmOneCube n`. -/
@[simp, grind =]
theorem coe_pmOneFinset (n : ℕ) :
    (pmOneFinset n : Set (Fin n → ℤ)) = pmOneCube n := by
  ext y
  simp

/-- The `±1` hypercube has cardinality `2 ^ n`. -/
@[simp, grind =]
theorem card_pmOneFinset (n : ℕ) : (pmOneFinset n).card = 2 ^ n :=
  card_twoCubeFinset_of_ne fun _ ↦ by decide

/-- A real two-cube `A ⊆ ℝ^n` with coordinate endpoints `u, v : Fin n → ℝ`. -/
def realTwoCube {n : ℕ} (u v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun j ↦ ({u j, v j} : Set ℝ)

/-- Membership characterization for `realTwoCube`. -/
@[simp, grind =]
theorem mem_realTwoCube_iff {n : ℕ} {u v x : Fin n → ℝ} :
    x ∈ realTwoCube u v ↔ ∀ j : Fin n, x j = u j ∨ x j = v j := by
  simp [realTwoCube]

/-- Finite-set carrier of a real two-cube `A ⊆ ℝ^n`. -/
noncomputable def realTwoCubeFinset {n : ℕ} (u v : Fin n → ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact Fintype.piFinset fun j ↦ ({u j, v j} : Finset ℝ)

/-- Membership characterization for `realTwoCubeFinset`. -/
@[simp, grind =]
theorem mem_realTwoCubeFinset_iff {n : ℕ} {u v x : Fin n → ℝ} :
    x ∈ realTwoCubeFinset u v ↔ ∀ j : Fin n, x j = u j ∨ x j = v j := by
  classical
  simp [realTwoCubeFinset]

/-- Coercion of `realTwoCubeFinset u v` to a set equals `realTwoCube u v`. -/
@[simp, grind =]
theorem coe_realTwoCubeFinset {n : ℕ} (u v : Fin n → ℝ) :
    (realTwoCubeFinset u v : Set (Fin n → ℝ)) = realTwoCube u v := by
  ext x
  simp

/-- A non-degenerate real two-cube has cardinality `2 ^ n`. -/
theorem card_realTwoCubeFinset_of_ne {n : ℕ} {u v : Fin n → ℝ} (h : ∀ j : Fin n, u j ≠ v j) :
    (realTwoCubeFinset u v).card = 2 ^ n := by
  classical
  dsimp [realTwoCubeFinset]
  rw [Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, ({u j, v j} : Finset ℝ).card = 2 :=
    fun j ↦ Finset.card_pair (h j)
  simp [h2]

/-- The coordinate differences `d_j = u_j - v_j` of a real two-cube. -/
def realTwoCubeDiff {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  u j - v j

/-- Definitional unfolding of `realTwoCubeDiff`. -/
@[simp, grind =]
theorem realTwoCubeDiff_apply {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) :
    realTwoCubeDiff u v j = u j - v j :=
  rfl

/-- Standard Euclidean inner product on `ℤ^n`, defined via `Matrix.dotProduct`. -/
def intInner {n : ℕ} (x y : Fin n → ℤ) : ℤ :=
  dotProduct x y

/-- Definitional unfolding of `intInner`. -/
theorem intInner_def {n : ℕ} (x y : Fin n → ℤ) :
    intInner x y = dotProduct x y :=
  rfl

/-- Coordinate sum formula for `intInner`. -/
theorem intInner_eq_sum {n : ℕ} (x y : Fin n → ℤ) :
    intInner x y = ∑ j : Fin n, x j * y j :=
  rfl

/-- Symmetry of `intInner`. -/
theorem intInner_comm {n : ℕ} (x y : Fin n → ℤ) :
    intInner x y = intInner y x :=
  dotProduct_comm x y

/-- Map a bit in `ZMod 2` to `{±1} ⊆ ℤ` via `0 ↦ 1`, `1 ↦ -1`. -/
def zmod2Sign (b : ZMod 2) : ℤ :=
  if b = 0 then 1 else -1

/-- Map a binary vector in `(ZMod 2)^n` coordinatewise into `{±1}^n ⊆ ℤ^n`. -/
def zmod2ToPMOne {n : ℕ} (x : Fin n → ZMod 2) : Fin n → ℤ :=
  fun j ↦ zmod2Sign (x j)

/-- Every image of `zmod2ToPMOne` lies in `pmOneCube n`. -/
theorem zmod2ToPMOne_mem {n : ℕ} (x : Fin n → ZMod 2) :
    zmod2ToPMOne x ∈ pmOneCube n := by
  rw [mem_pmOneCube_iff]
  intro j
  dsimp [zmod2ToPMOne, zmod2Sign]
  split_ifs <;> simp

/-- `zmod2ToPMOne` is injective. -/
theorem zmod2ToPMOne_injective {n : ℕ} : Function.Injective (zmod2ToPMOne (n := n)) := by
  intro x y hxy
  ext j
  have hj := congrFun hxy j
  dsimp [zmod2ToPMOne, zmod2Sign] at hj
  have hsub : ∀ a b : ZMod 2,
      ((if a = 0 then (1 : ℤ) else -1) = if b = 0 then 1 else -1) → a = b := by
    decide
  exact hsub (x j) (y j) hj

/-- Additive combinatorics identity linking inner product in `{±1}^n` and Hamming distance in
`(ZMod 2)^n`: `⟨(-1)^x, (-1)^y⟩ = n - 2 Δ(x, y)`. -/
theorem intInner_zmod2ToPMOne_eq_sub_two_mul_hammingDist {n : ℕ}
    (x y : Fin n → ZMod 2) :
    intInner (zmod2ToPMOne x) (zmod2ToPMOne y) =
      (n : ℤ) - 2 * (hammingDist x y : ℤ) := by
  rw [intInner_eq_sum]
  have hbit : ∀ a b : ZMod 2,
      (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then 1 else -1) =
        if a ≠ b then (-1 : ℤ) else 1 := by
    decide
  have hterm : ∀ j : Fin n, zmod2ToPMOne x j * zmod2ToPMOne y j =
      if x j ≠ y j then (-1 : ℤ) else 1 :=
    fun j ↦ hbit (x j) (y j)
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_neg_one, mul_one]
  have hcomp : (Finset.univ.filter fun j : Fin n ↦ ¬ x j ≠ y j).card =
      n - hammingDist x y := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j)
        (Finset.univ.filter fun j : Fin n ↦ ¬ x j ≠ y j) :=
      Finset.disjoint_filter.mpr fun _ _ h hnot ↦ hnot h
    have hunion : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) ∪
        (Finset.univ.filter fun j : Fin n ↦ ¬ x j ≠ y j) = Finset.univ := by
      ext j
      simp [ne_or_eq]
    have hsum : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j).card +
        (Finset.univ.filter fun j : Fin n ↦ ¬ x j ≠ y j).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hham : hammingDist x y = (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j).card := rfl
    omega
  have hle : hammingDist x y ≤ n := by
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
  have hham' : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j).card = hammingDist x y := rfl
  rw [hham', hcomp]
  omega

end CubeCarriers

section HarmonicAnalysisBound

/-- Orthogonality of exponential monomials on `UnitAddCircle`:
`∫ θ, fourier m θ ∂haarAddCircle = if m = 0 then 1 else 0`. -/
theorem integral_fourier_haarAddCircle (m : ℤ) :
    ∫ θ : UnitAddCircle, _root_.fourier m θ ∂AddCircle.haarAddCircle =
      if m = 0 then (1 : ℂ) else 0 := by
  have hcoeff := congrFun (_root_.fourierCoeff_fourier (T := (1 : ℝ)) m) 0
  rw [_root_.fourierCoeff, Pi.single_apply] at hcoeff
  have h0 : (fun t : UnitAddCircle ↦ _root_.fourier (-0 : ℤ) t • _root_.fourier m t) =
      fun t : UnitAddCircle ↦ _root_.fourier m t := by
    ext t
    rw [neg_zero, _root_.fourier_zero, smul_eq_mul, one_mul]
  rw [h0] at hcoeff
  rw [hcoeff]
  by_cases hm : m = 0 <;> simp [hm, eq_comm]

/-- Interval integral orthogonality on `[0, 1]`:
`∫ θ in 0..1, exp(2 π i θ m) = if m = 0 then 1 else 0`. -/
theorem intervalIntegral_exp_two_pi_I_mul_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℂ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  have hfun : (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℂ))) =
      fun θ : ℝ ↦ _root_.fourier (T := (1 : ℝ)) m (θ : UnitAddCircle) := by
    ext θ
    rw [_root_.fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    ring
  rw [hfun]
  have hint := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun z : UnitAddCircle ↦ _root_.fourier (T := (1 : ℝ)) m z)
  rw [zero_add] at hint
  have hhaar := (AddCircle.integral_haarAddCircle (T := (1 : ℝ))
    (f := fun b : UnitAddCircle ↦ _root_.fourier (T := (1 : ℝ)) m b)).symm
  rw [inv_one, one_smul] at hhaar
  rw [hint, hhaar, integral_fourier_haarAddCircle]

/-- Harmonic analysis reduction `(⋆)` over `UnitAddCircle`: for any finite set
`B ⊆ ℤ^n`, direction `x ∈ ℤ^n`, and target `k : ℤ`,
`Pr_{Y ∈ B}[⟨x, Y⟩ = k] ≤ ∫ θ, ‖E_{Y ∈ B}[fourier ⟨x, Y⟩ θ]‖ ∂haarAddCircle`. -/
theorem prob_dotProduct_eq_le_integral_haarAddCircle {n : ℕ} (B : Finset (Fin n → ℤ))
    (x : Fin n → ℤ) (k : ℤ) :
    ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) ≤
      ∫ θ : UnitAddCircle,
        ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖
          ∂AddCircle.haarAddCircle := by
  have hid : ((B.filter fun y ↦ dotProduct x y = k).card : ℂ) / (B.card : ℂ) =
      ∫ θ : UnitAddCircle,
        ((∑ y ∈ B, _root_.fourier (dotProduct x y - k) θ) / (B.card : ℂ))
          ∂AddCircle.haarAddCircle := by
    have hsum : (fun θ : UnitAddCircle ↦
        (∑ y ∈ B, _root_.fourier (dotProduct x y - k) θ) / (B.card : ℂ)) =
        fun θ : UnitAddCircle ↦ ∑ y ∈ B,
          _root_.fourier (dotProduct x y - k) θ / (B.card : ℂ) := by
      ext θ
      rw [Finset.sum_div]
    rw [hsum, integral_finsetSum]
    · simp_rw [integral_div, integral_fourier_haarAddCircle]
      rw [← Finset.sum_div, Finset.sum_boole]
      simp [sub_eq_zero]
    · intro y _
      exact ((_root_.fourier _).continuous.div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hnorm_eq :
      (fun θ : UnitAddCircle ↦
        ‖(∑ y ∈ B, _root_.fourier (dotProduct x y - k) θ) / (B.card : ℂ)‖) =
      (fun θ : UnitAddCircle ↦
        ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖) := by
    ext θ
    have hfac : (∑ y ∈ B, _root_.fourier (dotProduct x y - k) θ) =
        _root_.fourier (-k) θ * ∑ y ∈ B, _root_.fourier (dotProduct x y) θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← _root_.fourier_add, neg_add_eq_sub]
    rw [hfac, mul_div_assoc, norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul]
  have hnorm_ge : ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) =
      ‖((B.filter fun y ↦ dotProduct x y = k).card : ℂ) / (B.card : ℂ)‖ := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)
      = ‖∫ θ : UnitAddCircle,
          ((∑ y ∈ B, _root_.fourier (dotProduct x y - k) θ) / (B.card : ℂ))
            ∂AddCircle.haarAddCircle‖ := by rw [hnorm_ge, hid]
    _ ≤ ∫ θ : UnitAddCircle,
          ‖(∑ y ∈ B, _root_.fourier (dotProduct x y - k) θ) / (B.card : ℂ)‖
            ∂AddCircle.haarAddCircle :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ θ : UnitAddCircle,
          ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖
            ∂AddCircle.haarAddCircle := by rw [hnorm_eq]

/-- Harmonic analysis reduction `(⋆)` over `[0, 1]`: for any finite set `B ⊆ ℤ^n`,
direction `x ∈ ℤ^n`, and target `k : ℤ`,
`Pr_{Y ∈ B}[⟨x, Y⟩ = k] ≤ ∫ θ in 0..1, ‖E_{Y ∈ B}[exp(2 π i θ ⟨x, Y⟩)]‖ dθ`. -/
theorem prob_dotProduct_eq_le_integral {n : ℕ} (B : Finset (Fin n → ℤ))
    (x : Fin n → ℤ) (k : ℤ) :
    ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) ≤
      ∫ θ in (0 : ℝ)..1,
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) /
          (B.card : ℂ)‖ := by
  have h1 := prob_dotProduct_eq_le_integral_haarAddCircle B x k
  have hint := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun θ : UnitAddCircle ↦
      ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖)
  rw [zero_add] at hint
  have hcoe : ∫ θ in (0 : ℝ)..1,
      ‖(∑ y ∈ B, _root_.fourier (T := (1 : ℝ)) (dotProduct x y) (θ : UnitAddCircle)) /
        (B.card : ℂ)‖ =
      ∫ θ in (0 : ℝ)..1,
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) /
          (B.card : ℂ)‖ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [_root_.fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    ring
  have hhaar := (AddCircle.integral_haarAddCircle (T := (1 : ℝ))
    (f := fun θ : UnitAddCircle ↦
      ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖)).symm
  rw [inv_one, one_smul] at hhaar
  rw [← hcoe, hint, hhaar]
  exact h1

end HarmonicAnalysisBound

section OneGoodChoice

/-- For all `φ, η ∈ ℝ` and `u, v ∈ ℤ`,
`max {|sin(φ + η u)|, |sin(φ + η v)|} ≥ |sin(η (u - v))| / 2`. -/
theorem one_good_choice (φ η : ℝ) (u v : ℤ) :
    |Real.sin (η * (u - v))| / 2 ≤
      max |Real.sin (φ + η * u)| |Real.sin (φ + η * v)| := by
  have hdiff : η * ((u : ℝ) - (v : ℝ)) = (φ + η * u) - (φ + η * v) := by ring
  rw [hdiff, Real.sin_sub]
  have htri : |Real.sin (φ + η * u) * Real.cos (φ + η * v) -
      Real.cos (φ + η * u) * Real.sin (φ + η * v)| ≤
      |Real.sin (φ + η * u)| + |Real.sin (φ + η * v)| := by
    calc
      |Real.sin (φ + η * u) * Real.cos (φ + η * v) -
          Real.cos (φ + η * u) * Real.sin (φ + η * v)|
        ≤ |Real.sin (φ + η * u) * Real.cos (φ + η * v)| +
            |Real.cos (φ + η * u) * Real.sin (φ + η * v)| := abs_sub _ _
      _ = |Real.sin (φ + η * u)| * |Real.cos (φ + η * v)| +
            |Real.cos (φ + η * u)| * |Real.sin (φ + η * v)| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (φ + η * u)| * 1 + 1 * |Real.sin (φ + η * v)| :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = |Real.sin (φ + η * u)| + |Real.sin (φ + η * v)| := by ring
  have hmax : |Real.sin (φ + η * u)| + |Real.sin (φ + η * v)| ≤
      2 * max |Real.sin (φ + η * u)| |Real.sin (φ + η * v)| := by
    linarith [le_max_left |Real.sin (φ + η * u)| |Real.sin (φ + η * v)|,
      le_max_right |Real.sin (φ + η * u)| |Real.sin (φ + η * v)|]
  linarith

/-- Squared form of `one_good_choice`:
`sin(η (u - v)) ^ 2 / 4 ≤ max (sin(φ + η u) ^ 2) (sin(φ + η v) ^ 2)`. -/
theorem one_good_choice_sq (φ η : ℝ) (u v : ℤ) :
    Real.sin (η * (u - v)) ^ 2 / 4 ≤
      max (Real.sin (φ + η * u) ^ 2) (Real.sin (φ + η * v) ^ 2) := by
  have h := one_good_choice φ η u v
  have hsq : (|Real.sin (η * (u - v))| / 2) ^ 2 ≤
      (max |Real.sin (φ + η * u)| |Real.sin (φ + η * v)|) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (Real.sin (η * (u - v)))]) h
  have hmax : (max |Real.sin (φ + η * u)| |Real.sin (φ + η * v)|) ^ 2 =
      max (Real.sin (φ + η * u) ^ 2) (Real.sin (φ + η * v) ^ 2) := by
    rcases le_total |Real.sin (φ + η * u)| |Real.sin (φ + η * v)| with hle | hle
    · rw [max_eq_right hle]
      have hsq' : Real.sin (φ + η * u) ^ 2 ≤ Real.sin (φ + η * v) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin (φ + η * u))]) hle
      rw [max_eq_right hsq', sq_abs]
    · rw [max_eq_left hle]
      have hsq' : Real.sin (φ + η * v) ^ 2 ≤ Real.sin (φ + η * u) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin (φ + η * v))]) hle
      rw [max_eq_left hsq', sq_abs]
  have hlhs : (|Real.sin (η * (u - v))| / 2) ^ 2 = Real.sin (η * (u - v)) ^ 2 / 4 := by
    rw [div_pow, sq_abs]
    norm_num
  linarith

/-- Uniqueness form of `one_good_choice`: at most one of `u` and `v` can satisfy
`sin(φ + η w) ^ 2 < sin(η (u - v)) ^ 2 / 4`. -/
theorem one_good_choice_unique {φ η : ℝ} {u v : ℤ}
    (hu : Real.sin (φ + η * u) ^ 2 < Real.sin (η * (u - v)) ^ 2 / 4)
    (hv : Real.sin (φ + η * v) ^ 2 < Real.sin (η * (u - v)) ^ 2 / 4) : False := by
  have h := one_good_choice_sq φ η u v
  have hmax : max (Real.sin (φ + η * u) ^ 2) (Real.sin (φ + η * v) ^ 2) <
      Real.sin (η * (u - v)) ^ 2 / 4 := max_lt hu hv
  linarith

end OneGoodChoice

end Papers.arxiv_1811_06510
