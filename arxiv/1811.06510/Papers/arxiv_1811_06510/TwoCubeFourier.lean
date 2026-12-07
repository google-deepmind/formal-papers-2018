module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v4 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.HypercubeFourier
public import Papers.arxiv_1811_06510.StrictConvexity

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Single-Direction `L^{1+ν}` Two-Cube Fourier Bound

This module formalizes Lemma 10 (Section 4.1) from Rao and Yehudayoff,
*"Anti-concentration in most directions"* (`arXiv:1811.06510v4`, `CC BY 4.0`):

* For every `κ > 0`, there exists `c₀ ∈ (0, 1]` such that for every `ν ∈ (0, 1]`, `η : ℝ`,
  `x : Fin n → ℝ`, and `Y : PMF (Fin n → ℤ)` supported in `{±1}^n`,
  `‖E_Y[exp(i η ⟨x, Y⟩)]‖ ^ (1 + ν) ≤ E_Y[∏_{j ∈ J} (1 - c₀ ν sin^2(φ_j + x_j η))]`.

## Main declarations

* `Papers.arxiv_1811_06510.lemma_techU`:
  single-direction `L^{1+ν}` Fourier product bound over `goodJ` (Lemma 10).

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Lemma 10 (lines 1184–1341): `lemma_techU` (generalizes `x ∈ ℤ^n` to `Fin n → ℝ`).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_1811_06510

section SingleDirectionTwoCubeBound

private lemma norm_exp_I_mul_real_twoCube (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma complex_two_branch_norm_sq_exact (p1 pm1 θ φ : ℝ) (Z1 Zm1 : ℂ)
    (hp1 : 0 ≤ p1) (hpm1 : 0 ≤ pm1)
    (hphase : (0 < p1 ∧ 0 < pm1) →
      Z1 * starRingEnd ℂ Zm1 =
        ((‖Z1‖ * ‖Zm1‖ : ℝ) : ℂ) * Complex.exp ((2 * (φ : ℂ)) * Complex.I)) :
    ‖(p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 +
        (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1‖ ^ 2 =
      (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 -
        4 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.sin (φ + θ) ^ 2 := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1_pos
  · have hzero : ((0 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 +
        (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1 =
        (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1 := by
      simp only [Complex.ofReal_zero, zero_mul, zero_add]
    rw [hzero, norm_mul, norm_mul, Complex.norm_of_nonneg hpm1, norm_exp_I_mul_real_twoCube (-θ)]
    ring
  rcases eq_or_lt_of_le hpm1 with rfl | hpm1_pos
  · have hzero : (p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 +
        ((0 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1 =
        (p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [hzero, norm_mul, norm_mul, Complex.norm_of_nonneg hp1_pos.le, norm_exp_I_mul_real_twoCube θ]
    ring
  let A : ℂ := (p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1
  let B : ℂ := (pm1 : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * Zm1
  have hsqA : Complex.normSq A = p1 ^ 2 * ‖Z1‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    dsimp [A]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hp1_pos.le,
      norm_exp_I_mul_real_twoCube, mul_one]
    ring
  have hsqB : Complex.normSq B = pm1 ^ 2 * ‖Zm1‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    dsimp [B]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hpm1_pos.le,
      norm_exp_I_mul_real_twoCube, mul_one]
    ring
  have hAB : A * starRingEnd ℂ B =
      ((p1 * pm1 * (‖Z1‖ * ‖Zm1‖) : ℝ) : ℂ) *
        Complex.exp (((2 * φ + 2 * θ : ℝ) : ℂ) * Complex.I) := by
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [mul_comm]
    have hmul : A * starRingEnd ℂ B =
        (p1 * pm1 : ℂ) * (Z1 * starRingEnd ℂ Zm1) * Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
      dsimp [A, B]
      rw [map_mul, map_mul, Complex.conj_ofReal, hconj]
      have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc
        (p1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Z1 *
            ((pm1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * starRingEnd ℂ Zm1)
          = (p1 : ℂ) * (pm1 : ℂ) * (Z1 * starRingEnd ℂ Zm1) *
              (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
        _ = (p1 * pm1 : ℂ) * (Z1 * starRingEnd ℂ Zm1) *
              Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by rw [hexp]
    rw [hmul, hphase ⟨hp1_pos, hpm1_pos⟩]
    have hexp2 : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * φ + 2 * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp_eq1 : Complex.exp ((2 * (φ : ℂ)) * Complex.I) =
        Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    have hexp_eq2 : Complex.exp ((2 * (θ : ℂ)) * Complex.I) =
        Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    calc
      (p1 * pm1 : ℂ) * (((‖Z1‖ * ‖Zm1‖ : ℝ) : ℂ) * Complex.exp ((2 * (φ : ℂ)) * Complex.I)) *
          Complex.exp ((2 * (θ : ℂ)) * Complex.I)
        = ((p1 * pm1 * (‖Z1‖ * ‖Zm1‖) : ℝ) : ℂ) *
            (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) := by
            rw [hexp_eq1, hexp_eq2]
            push_cast
            ring
      _ = ((p1 * pm1 * (‖Z1‖ * ‖Zm1‖) : ℝ) : ℂ) *
            Complex.exp (((2 * φ + 2 * θ : ℝ) : ℂ) * Complex.I) := by rw [hexp2]
  have hAB_re : (A * starRingEnd ℂ B).re =
      p1 * pm1 * ‖Z1‖ * ‖Zm1‖ * Real.cos (2 * φ + 2 * θ) := by
    rw [hAB, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  have hcos : Real.cos (2 * φ + 2 * θ) = 1 - 2 * Real.sin (φ + θ) ^ 2 := by
    rw [show 2 * φ + 2 * θ = 2 * (φ + θ) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (φ + θ)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  change Complex.normSq A + Complex.normSq B + 2 * (A * starRingEnd ℂ B).re = _
  rw [hsqA, hsqB, hAB_re, hcos]
  ring

private lemma rpow_mean_two_le {p1 pm1 a b ν : ℝ} (hp1 : 0 ≤ p1) (hpm1 : 0 ≤ pm1)
    (hsum : p1 + pm1 = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) :
    (p1 * a + pm1 * b) ^ (1 + ν) ≤ p1 * a ^ (1 + ν) + pm1 * b ^ (1 + ν) := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![p1, pm1] ![a, b]
    (by rintro i _; fin_cases i <;> [exact hp1; exact hpm1])
    (by simp [Fin.sum_univ_two, hsum])
    (by rintro i _; fin_cases i <;> [exact ha; exact hb])
    (by linarith : (1 : ℝ) ≤ 1 + ν)
  simpa [Fin.sum_univ_two] using h

private lemma one_sub_two_mul_rpow_le {a s ν : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hν0 : 0 < ν) :
    (1 - 2 * a * s) ^ ((1 + ν) / 2) ≤ 1 - a * s := by
  have h01 : 0 ≤ 1 - 2 * a * s := by nlinarith
  have h1 : 1 - 2 * a * s ≤ 1 := by nlinarith
  have hpow : (1 - 2 * a * s) ^ ((1 + ν) / 2) ≤ (1 - 2 * a * s) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' h01 h1 (by norm_num) (by linarith)
  have hsqrt : (1 - 2 * a * s) ^ (1 / 2 : ℝ) ≤ 1 - a * s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (a * s)]
  exact hpow.trans hsqrt

private lemma prod_filter_succ_cons {n : ℕ} (Y : PMF (Fin (n + 1) → ℤ)) (κ η : ℝ)
    (x : Fin (n + 1) → ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hpos : 0 < prefixBranchMass Y 0 (fun _ ↦ 1) ε) (z : Fin n → ℤ) (c₀ ν : ℝ) :
    ∏ j ∈ goodJ (condTailPMF Y ε hpos) κ z,
        (1 - c₀ * ν * Real.sin (condPhase (condTailPMF Y ε hpos) η (Fin.tail x) j z +
          Fin.tail x j * η) ^ 2) =
      ∏ j ∈ (goodJ Y κ (Fin.cons ε z)).filter (0 < ·),
        (1 - c₀ * ν * Real.sin (condPhase Y η x j (Fin.cons ε z) + x j * η) ^ 2) := by
  classical
  let Yε := condTailPMF Y ε hpos
  let f : Fin (n + 1) → ℝ := fun j ↦
    1 - c₀ * ν * Real.sin (condPhase Y η x j (Fin.cons ε z) + x j * η) ^ 2
  refine (Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_)
  · intro j hj
    rw [Finset.mem_filter, mem_goodJ_iff]
    rw [mem_goodJ_iff, condMinProb_condTailPMF Y hε hpos j z] at hj
    exact ⟨hj, Fin.succ_pos j⟩
  · intro a _ b _ hab
    exact Fin.succ_inj.mp hab
  · intro w hw
    rw [Finset.mem_filter, mem_goodJ_iff] at hw
    cases w using Fin.cases with
    | zero => exact absurd hw.2 (lt_irrefl 0)
    | succ j =>
      refine ⟨j, ?_, rfl⟩
      rw [mem_goodJ_iff, condMinProb_condTailPMF Y hε hpos j z]
      exact hw.1
  · intro j _
    rw [condPhase_condTailPMF Y η x hε hpos j z]
    rfl

private lemma prod_goodJ_nonneg {n : ℕ} (Y : PMF (Fin n → ℤ)) (κ η : ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℤ) {c₀ ν : ℝ}
    (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) (_hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    0 ≤ ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hsin : Real.sin (condPhase Y η x j y + x j * η) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hprod : c₀ * ν ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (Real.sin (condPhase Y η x j y + x j * η))]

/-- **Single-direction `L^{1+ν}` Fourier bound (Lemma 10)**: for every `κ > 0`, there is
`c₀ ∈ (0, 1]` such that for every `0 < ν ≤ 1`, `η : ℝ`, `x : Fin n → ℝ`, and `Y : PMF (Fin n → ℤ)`
supported in `{±1}^n`,
`‖E_Y[exp(i η ⟨x, Y⟩)]‖ ^ (1 + ν) ≤ E_Y[∏_{j ∈ J} (1 - c₀ ν sin^2(φ_j + x_j η))]`. -/
theorem lemma_techU {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ (n : ℕ) (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (η : ℝ) (x : Fin n → ℝ) (Y : PMF (Fin n → ℤ)),
        Y.support ⊆ pmOneCube n →
        ‖∑ y ∈ pmOneFinset n, ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y)‖ ^ (1 + ν) ≤
          ∑ y ∈ pmOneFinset n, (Y y).toReal *
            ∏ j ∈ goodJ Y κ y,
              (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
  classical
  obtain ⟨c₁, hc₁_pos, hc₁_le, hminPhi⟩ := clm_minPhi_prob hκ
  let c₀ : ℝ := if h : κ ≤ 1 / 2 then min (min c₁ (κ * (1 - κ))) (1 / 2) else 1 / 2
  have hc₀_pos : 0 < c₀ := by
    by_cases hκ1 : κ ≤ 1 / 2
    · simp only [c₀, hκ1, ↓reduceDIte]
      refine lt_min (lt_min hc₁_pos ?_) (by norm_num)
      nlinarith
    · simp only [c₀, hκ1, ↓reduceDIte]; norm_num
  have hc₀_le1 : c₀ ≤ 1 := by
    by_cases hκ1 : κ ≤ 1 / 2
    · simp only [c₀, hκ1, ↓reduceDIte]
      exact (min_le_right _ _).trans (by norm_num)
    · simp only [c₀, hκ1, ↓reduceDIte]; norm_num
  refine ⟨c₀, hc₀_pos, hc₀_le1, ?_⟩
  intro n
  induction n with
  | zero =>
    intro ν hν0 _ η x Y hY
    have hsum1 : ∑ y ∈ pmOneFinset 0, (Y y).toReal = 1 := sum_pmOneFinset_toReal_eq_one hY
    have hL : ∑ y ∈ pmOneFinset 0, ((Y y).toReal : ℂ) *
        Complex.exp (Complex.I * η * realIntInner x y) = 1 := by
      have h0 : ∀ y : Fin 0 → ℤ, realIntInner x y = 0 := fun y ↦ by
        rw [realIntInner_def]; simp
      simp_rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sum,
        hsum1, Complex.ofReal_one]
    have hR : ∑ y ∈ pmOneFinset 0, (Y y).toReal *
        ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) = 1 := by
      have hsub : ∀ y : Fin 0 → ℤ, goodJ Y κ y = ∅ := fun y ↦ by ext j; exact j.elim0
      simp [hsub, hsum1]
    rw [hL, hR, norm_one, Real.one_rpow]
  | succ n ih =>
    intro ν hν0 hν1 η x Y hY
    let p1 := prefixBranchMass Y 0 (fun _ ↦ 1) 1
    let pm1 := prefixBranchMass Y 0 (fun _ ↦ 1) (-1)
    let Z1 := condTailExp Y η x 0 (fun _ ↦ 1) 1
    let Zm1 := condTailExp Y η x 0 (fun _ ↦ 1) (-1)
    have hp1_nonneg : 0 ≤ p1 := prefixBranchMass_nonneg Y 0 (fun _ ↦ 1) 1
    have hpm1_nonneg : 0 ≤ pm1 := prefixBranchMass_nonneg Y 0 (fun _ ↦ 1) (-1)
    have hsum_pm : p1 + pm1 = 1 := by
      change prefixMass Y 0 (fun _ ↦ 1) = 1
      rw [prefixMass_eq_sum]
      have hall : (pmOneFinset (n + 1)).filter
          (fun z ↦ ∀ i : Fin (n + 1), i < 0 → z i = 1) = pmOneFinset (n + 1) := by
        ext z; simp
      rw [hall]
      exact sum_pmOneFinset_toReal_eq_one hY
    have htail_dot : ∀ (ε : ℤ) (z : Fin n → ℤ),
        tailDotProduct x (Fin.cons ε z) 0 = realIntInner (Fin.tail x) z := by
      intro ε z
      rw [tailDotProduct_def, realIntInner_def, Fin.sum_univ_succ]
      simp [Fin.tail]
    have hfull_dot : ∀ (ε : ℤ) (z : Fin n → ℤ),
        realIntInner x (Fin.cons ε z) = x 0 * (ε : ℝ) + realIntInner (Fin.tail x) z := by
      intro ε z
      rw [realIntInner_def, realIntInner_def, Fin.sum_univ_succ]
      simp [Fin.tail]
    have hbranch_sum : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
        ∑ z ∈ pmOneFinset n, ((Y (Fin.cons ε z)).toReal : ℂ) *
          Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) =
        (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) * condTailExp Y η x 0 (fun _ ↦ 1) ε := by
      intro ε hε
      by_cases h0 : prefixBranchMass Y 0 (fun _ ↦ 1) ε = 0
      · have hall0 : ∀ z ∈ pmOneFinset n, (Y (Fin.cons ε z)).toReal = 0 := by
          have hs := (prefixBranchMass_zero_eq_sum Y (fun _ ↦ 1) hε).symm.trans h0
          exact fun z hz ↦ (Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs z hz
        rw [h0, Complex.ofReal_zero, zero_mul]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        rw [hall0 z hz, Complex.ofReal_zero, zero_mul]
      · have hC : (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) ≠ 0 := by exact_mod_cast h0
        rw [condTailExp_def, mul_div_cancel₀ _ hC]
        let consε : (Fin n → ℤ) → Fin (n + 1) → ℤ := fun z ↦ Fin.cons ε z
        refine Finset.sum_bij (fun z _ ↦ consε z) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter, mem_pmOneFinset_iff]
          rw [mem_pmOneFinset_iff] at hz
          exact ⟨fun i ↦ Fin.cases hε hz i, fun i hi ↦ absurd hi (Fin.not_lt_zero i), rfl⟩
        · intro a _ b _ hab
          ext i
          simpa [consε] using congrFun hab i.succ
        · intro w hw
          rw [Finset.mem_filter, mem_pmOneFinset_iff] at hw
          refine ⟨Fin.tail w, mem_pmOneFinset_iff.mpr fun j ↦ hw.1 j.succ, ?_⟩
          ext i
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact hw.2.2.symm
        · intro z _
          rw [htail_dot ε z]
    have hsplit_lhs :
        ∑ y ∈ pmOneFinset (n + 1), ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y) =
          (p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
            (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1 := by
      rw [sum_pmOneFinset_succ]
      have h1 : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x (Fin.cons 1 z)) =
          (p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 := by
        have hf : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
              Complex.exp (Complex.I * η * realIntInner x (Fin.cons 1 z)) =
            Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) *
              ∑ z ∈ pmOneFinset n, ((Y (Fin.cons 1 z)).toReal : ℂ) *
                Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [hfull_dot 1 z]
          have harg :
              Complex.I * (η : ℂ) * ((x 0 * (1 : ℤ) + realIntInner (Fin.tail x) z : ℝ) : ℂ) =
                Complex.I * ((x 0 * η : ℝ) : ℂ) +
                  Complex.I * (η : ℂ) * (realIntInner (Fin.tail x) z : ℂ) := by
            push_cast
            ring
          rw [harg, Complex.exp_add]
          ring
        rw [hf, hbranch_sum 1 (Or.inl rfl)]
        dsimp [p1, Z1]
        ring
      have hm1 : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x (Fin.cons (-1) z)) =
          (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1 := by
        have hf : ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
              Complex.exp (Complex.I * η * realIntInner x (Fin.cons (-1) z)) =
            Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) *
              ∑ z ∈ pmOneFinset n, ((Y (Fin.cons (-1) z)).toReal : ℂ) *
                Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [hfull_dot (-1) z]
          have harg : Complex.I * (η : ℂ) *
                ((x 0 * (-1 : ℤ) + realIntInner (Fin.tail x) z : ℝ) : ℂ) =
              Complex.I * ((-(x 0 * η) : ℝ) : ℂ) +
                Complex.I * (η : ℂ) * (realIntInner (Fin.tail x) z : ℂ) := by
            push_cast
            ring
          rw [harg, Complex.exp_add]
          ring
        rw [hf, hbranch_sum (-1) (Or.inr rfl)]
        dsimp [pm1, Zm1]
        ring
      rw [h1, hm1]
    have hγ0_const : ∀ y : Fin (n + 1) → ℤ, condMinProb Y 0 y = min p1 pm1 := by
      intro y
      have h0 : ∀ i : Fin (n + 1), i < 0 → y i = (1 : ℤ) :=
        fun i hi ↦ absurd hi (Fin.not_lt_zero i)
      rw [condMinProb_def,
        prefixBranchMass_eq_of_prefix Y (y₂ := fun _ ↦ 1) h0 1,
        prefixBranchMass_eq_of_prefix Y (y₂ := fun _ ↦ 1) h0 (-1),
        prefixMass_eq_of_prefix Y (y₂ := fun _ ↦ 1) h0]
      have hm1 : prefixMass Y 0 (fun _ ↦ 1) = 1 := by
        rw [prefixMass_def]
        exact hsum_pm
      dsimp [p1, pm1]
      rw [hm1, div_one, div_one]
    let φ₀ := condPhase Y η x 0 (fun _ ↦ 1)
    have hφ0_const : ∀ y : Fin (n + 1) → ℤ, condPhase Y η x 0 y = φ₀ := fun y ↦
      condPhase_eq_of_prefix_suffix Y η (fun _ _ ↦ rfl)
        (fun i hi ↦ absurd hi (Fin.not_lt_zero i))
    have hbranch_ih : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
        prefixBranchMass Y 0 (fun _ ↦ 1) ε *
            ‖condTailExp Y η x 0 (fun _ ↦ 1) ε‖ ^ (1 + ν) ≤
          ∑ z ∈ pmOneFinset n, (Y (Fin.cons ε z)).toReal *
            ∏ j ∈ (goodJ Y κ (Fin.cons ε z)).filter (0 < ·),
              (1 - c₀ * ν * Real.sin (condPhase Y η x j (Fin.cons ε z) + x j * η) ^ 2) := by
      intro ε hε
      rcases eq_or_lt_of_le (prefixBranchMass_nonneg Y 0 (fun _ ↦ 1) ε) with hp0 | hppos
      · have hall0 : ∀ z ∈ pmOneFinset n, (Y (Fin.cons ε z)).toReal = 0 := by
          have hs := (prefixBranchMass_zero_eq_sum Y (fun _ ↦ 1) hε).symm.trans hp0.symm
          exact fun z hz ↦ (Finset.sum_eq_zero_iff_of_nonneg
            (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs z hz
        rw [← hp0, zero_mul]
        exact Eq.le (Eq.symm (Finset.sum_eq_zero fun z hz ↦ by rw [hall0 z hz, zero_mul]))
      · let Yε := condTailPMF Y ε hppos
        have ihε := ih ν hν0 hν1 η (Fin.tail x) Yε (condTailPMF_support_subset Y hppos)
        have hZ_eq : condTailExp Y η x 0 (fun _ ↦ 1) ε =
            ∑ z ∈ pmOneFinset n, ((Yε z).toReal : ℂ) *
              Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
          have hb := hbranch_sum ε hε
          have hpC : (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) ≠ 0 := by exact_mod_cast hppos.ne'
          calc
            condTailExp Y η x 0 (fun _ ↦ 1) ε
              = (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ)⁻¹ *
                  ((prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ) *
                    condTailExp Y η x 0 (fun _ ↦ 1) ε) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
            _ = (prefixBranchMass Y 0 (fun _ ↦ 1) ε : ℂ)⁻¹ *
                  ∑ z ∈ pmOneFinset n, ((Y (Fin.cons ε z)).toReal : ℂ) *
                    Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
                  rw [← hb]
            _ = ∑ z ∈ pmOneFinset n, ((Yε z).toReal : ℂ) *
                  Complex.exp (Complex.I * η * realIntInner (Fin.tail x) z) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z hz ↦ ?_
                rw [condTailPMF_toReal Y hppos hz]
                push_cast
                ring
        rw [← hZ_eq] at ihε
        have hmul := mul_le_mul_of_nonneg_left ihε hppos.le
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [condTailPMF_toReal Y hppos hz, prod_filter_succ_cons Y κ η x hε hppos z c₀ ν,
          ← mul_assoc, mul_div_cancel₀ _ hppos.ne']
    have h1_ih := hbranch_ih 1 (Or.inl rfl)
    have hm1_ih := hbranch_ih (-1) (Or.inr rfl)
    rw [hsplit_lhs]
    by_cases h0J : κ ≤ min p1 pm1
    · have hκ_half : κ ≤ 1 / 2 := by
        linarith only [min_le_left p1 pm1, min_le_right p1 pm1, h0J, hsum_pm]
      have h0mem : ∀ y : Fin (n + 1) → ℤ, 0 ∈ goodJ Y κ y := fun y ↦ by
        rw [mem_goodJ_iff, hγ0_const]
        exact h0J
      have hprod_split : ∀ y : Fin (n + 1) → ℤ,
          ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) =
            (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) *
              ∏ j ∈ (goodJ Y κ y).filter (0 < ·),
                (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
        intro y
        have hpart : goodJ Y κ y = insert 0 ((goodJ Y κ y).filter (0 < ·)) := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro hj
            cases j using Fin.cases with
            | zero => exact Or.inl rfl
            | succ k => exact Or.inr ⟨hj, Fin.succ_pos k⟩
          · rintro (rfl | ⟨hj, _⟩)
            · exact h0mem y
            · exact hj
        have hnot : (0 : Fin (n + 1)) ∉ (goodJ Y κ y).filter (0 < ·) := by
          simp
        nth_rw 1 [hpart]
        rw [Finset.prod_insert hnot, hφ0_const y]
      have hrhs_eq :
          ∑ y ∈ pmOneFinset (n + 1), (Y y).toReal *
              ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) =
            (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) *
              ((∑ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal *
                  ∏ j ∈ (goodJ Y κ (Fin.cons 1 z)).filter (0 < ·),
                    (1 - c₀ * ν * Real.sin (condPhase Y η x j (Fin.cons 1 z) + x j * η) ^ 2)) +
                ∑ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal *
                  ∏ j ∈ (goodJ Y κ (Fin.cons (-1) z)).filter (0 < ·),
                    (1 - c₀ * ν *
                      Real.sin (condPhase Y η x j (Fin.cons (-1) z) + x j * η) ^ 2)) := by
        calc
          ∑ y ∈ pmOneFinset (n + 1), (Y y).toReal *
              ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2)
            = ∑ y ∈ pmOneFinset (n + 1), (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) *
                ((Y y).toReal * ∏ j ∈ (goodJ Y κ y).filter (0 < ·),
                  (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2)) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [hprod_split y, mul_left_comm]
          _ = (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) *
                ∑ y ∈ pmOneFinset (n + 1), (Y y).toReal *
                  ∏ j ∈ (goodJ Y κ y).filter (0 < ·),
                    (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
                rw [Finset.mul_sum]
          _ = _ := by rw [sum_pmOneFinset_succ]
      have hfactor_nonneg : 0 ≤ 1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2 := by
        have hsin := Real.sin_sq_le_one (φ₀ + x 0 * η)
        have hcν : c₀ * ν ≤ 1 := by
          calc c₀ * ν ≤ 1 * 1 := mul_le_mul hc₀_le1 hν1 hν0.le zero_le_one
          _ = 1 := one_mul 1
        have hprod : c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2 ≤ 1 * 1 :=
          mul_le_mul hcν hsin (sq_nonneg _) zero_le_one
        linarith only [hprod]
      have htri :
          ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
              (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ≤
            p1 * ‖Z1‖ + pm1 * ‖Zm1‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hp1_nonneg,
          Complex.norm_of_nonneg hpm1_nonneg, norm_exp_I_mul_real_twoCube,
          norm_exp_I_mul_real_twoCube, mul_one, mul_one]
      have hphase_eq : (0 < p1 ∧ 0 < pm1) →
          Z1 * starRingEnd ℂ Zm1 =
            ((‖Z1‖ * ‖Zm1‖ : ℝ) : ℂ) * Complex.exp ((2 * (φ₀ : ℂ)) * Complex.I) := by
        rintro ⟨hp1_pos, hpm1_pos⟩
        have hγ_pos : condMinProb Y 0 (fun _ ↦ 1) ≠ 0 := by
          rw [hγ0_const]
          exact (lt_min hp1_pos hpm1_pos).ne'
        have hφ_eq : 2 * φ₀ = Complex.arg (Z1 * starRingEnd ℂ Zm1) := by
          dsimp [φ₀]
          rw [condPhase_def]
          simp only [hγ_pos, ↓reduceIte]
          change 2 * (Complex.arg (Z1 * starRingEnd ℂ Zm1) / 2) = _
          ring
        have h2φ : (2 * (φ₀ : ℂ)) * Complex.I =
            ((Complex.arg (Z1 * starRingEnd ℂ Zm1) : ℝ) : ℂ) * Complex.I := by
          rw [← hφ_eq]
          push_cast
          ring
        rw [h2φ, ← Complex.norm_conj Zm1, ← Complex.norm_mul, Complex.norm_mul_exp_arg_mul_I]
      have hc₀_c₁ : c₀ ≤ c₁ := by
        simp only [c₀, hκ_half, ↓reduceDIte]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have hc₀_κ : c₀ ≤ κ * (1 - κ) := by
        simp only [c₀, hκ_half, ↓reduceDIte]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hstep :
          ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
              (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ (1 + ν) ≤
            (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) *
              (p1 * ‖Z1‖ ^ (1 + ν) + pm1 * ‖Zm1‖ ^ (1 + ν)) := by
        by_cases hcomp : max ‖Z1‖ ‖Zm1‖ ≤ 2 * min ‖Z1‖ ‖Zm1‖
        · have hexact := complex_two_branch_norm_sq_exact p1 pm1 (x 0 * η) φ₀ Z1 Zm1
            hp1_nonneg hpm1_nonneg hphase_eq
          have hprod_ge : (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 ≤ 2 * (‖Z1‖ * ‖Zm1‖) := by
            rcases le_total ‖Zm1‖ ‖Z1‖ with hle | hle
            · have h2 : ‖Z1‖ ≤ 2 * ‖Zm1‖ := by
                rwa [max_eq_left hle, min_eq_right hle] at hcomp
              have hlin : p1 * ‖Z1‖ + pm1 * ‖Zm1‖ ≤ ‖Z1‖ := by
                calc p1 * ‖Z1‖ + pm1 * ‖Zm1‖
                    ≤ p1 * ‖Z1‖ + pm1 * ‖Z1‖ :=
                        add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hpm1_nonneg)
                  _ = (p1 + pm1) * ‖Z1‖ := by ring
                  _ = ‖Z1‖ := by rw [hsum_pm, one_mul]
              calc
                (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 ≤ ‖Z1‖ ^ 2 :=
                    pow_le_pow_left₀ (add_nonneg (mul_nonneg hp1_nonneg (norm_nonneg Z1))
                      (mul_nonneg hpm1_nonneg (norm_nonneg Zm1))) hlin 2
                _ ≤ 2 * (‖Z1‖ * ‖Zm1‖) := by nlinarith only [h2, norm_nonneg Z1]
            · have h2 : ‖Zm1‖ ≤ 2 * ‖Z1‖ := by
                rwa [max_eq_right hle, min_eq_left hle] at hcomp
              have hlin : p1 * ‖Z1‖ + pm1 * ‖Zm1‖ ≤ ‖Zm1‖ := by
                calc p1 * ‖Z1‖ + pm1 * ‖Zm1‖
                    ≤ p1 * ‖Zm1‖ + pm1 * ‖Zm1‖ :=
                        add_le_add (mul_le_mul_of_nonneg_left hle hp1_nonneg) le_rfl
                  _ = (p1 + pm1) * ‖Zm1‖ := by ring
                  _ = ‖Zm1‖ := by rw [hsum_pm, one_mul]
              calc
                (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 ≤ ‖Zm1‖ ^ 2 :=
                    pow_le_pow_left₀ (add_nonneg (mul_nonneg hp1_nonneg (norm_nonneg Z1))
                      (mul_nonneg hpm1_nonneg (norm_nonneg Zm1))) hlin 2
                _ ≤ 2 * (‖Z1‖ * ‖Zm1‖) := by nlinarith only [h2, norm_nonneg Zm1]
          have hp_prod_ge : κ * (1 - κ) ≤ p1 * pm1 := by
            let m := min p1 pm1
            have hm_eq : p1 * pm1 = m * (1 - m) := by
              rcases le_total p1 pm1 with hle | hle
              · dsimp [m]; rw [min_eq_left hle, show 1 - p1 = pm1 by linarith only [hsum_pm]]
              · dsimp [m]; rw [min_eq_right hle, show 1 - pm1 = p1 by linarith only [hsum_pm]]; ring
            have hm_half : m ≤ 1 / 2 := by
              linarith only [min_le_left p1 pm1, min_le_right p1 pm1, hsum_pm]
            rw [hm_eq]
            nlinarith only [h0J, hm_half, hκ]
          have hsq_bd :
              ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                  (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ 2 ≤
                (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 *
                  (1 - 2 * (κ * (1 - κ)) * Real.sin (φ₀ + x 0 * η) ^ 2) := by
            rw [hexact]
            have hsin0 : 0 ≤ Real.sin (φ₀ + x 0 * η) ^ 2 := sq_nonneg _
            have h1 : 2 * (κ * (1 - κ)) * (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 ≤
                4 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ := by
              calc
                2 * (κ * (1 - κ)) * (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2
                  ≤ 2 * (p1 * pm1) * (2 * (‖Z1‖ * ‖Zm1‖)) :=
                      mul_le_mul (by linarith only [hp_prod_ge]) hprod_ge
                        (sq_nonneg _) (mul_nonneg zero_le_two (mul_nonneg hp1_nonneg hpm1_nonneg))
                _ = 4 * p1 * pm1 * ‖Z1‖ * ‖Zm1‖ := by ring
            have h2 := mul_le_mul_of_nonneg_right h1 hsin0
            linarith only [h2]
          have hrpow_bd :
              (‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                  (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ 2) ^
                ((1 + ν) / 2) ≤
                ((p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 *
                  (1 - 2 * (κ * (1 - κ)) * Real.sin (φ₀ + x 0 * η) ^ 2)) ^ ((1 + ν) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) hsq_bd (by linarith only [hν0])
          have hsq_exp :
              ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                  (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ (1 + ν) =
                (‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                    (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ 2) ^
                  ((1 + ν) / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; ring
          have hκprod0 : 0 ≤ κ * (1 - κ) := mul_nonneg hκ.le (by linarith only [hκ_half])
          have hκprod1 : κ * (1 - κ) ≤ 1 / 2 := by nlinarith only [sq_nonneg (κ - 1 / 2)]
          have hfac_bd :
              (1 - 2 * (κ * (1 - κ)) * Real.sin (φ₀ + x 0 * η) ^ 2) ^ ((1 + ν) / 2) ≤
                1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2 := by
            refine (one_sub_two_mul_rpow_le hκprod0 hκprod1 (sq_nonneg _)
              (Real.sin_sq_le_one _) hν0).trans ?_
            have h1 : c₀ * ν ≤ κ * (1 - κ) := by
              calc c₀ * ν ≤ (κ * (1 - κ)) * 1 :=
                  mul_le_mul hc₀_κ hν1 hν0.le hκprod0
              _ = κ * (1 - κ) := mul_one _
            nlinarith only [h1, sq_nonneg (Real.sin (φ₀ + x 0 * η))]
          have hbase_eq :
              ((p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2) ^ ((1 + ν) / 2) =
                (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ (1 + ν) := by
            have hsum_nn : 0 ≤ p1 * ‖Z1‖ + pm1 * ‖Zm1‖ :=
              add_nonneg (mul_nonneg hp1_nonneg (norm_nonneg Z1))
                (mul_nonneg hpm1_nonneg (norm_nonneg Zm1))
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn]
            congr 1; ring
          have hjensen := rpow_mean_two_le hp1_nonneg hpm1_nonneg hsum_pm
            (norm_nonneg Z1) (norm_nonneg Zm1) hν0
          have h1m2_nn : 0 ≤ 1 - 2 * (κ * (1 - κ)) * Real.sin (φ₀ + x 0 * η) ^ 2 := by
            nlinarith only [hκprod0, hκprod1, Real.sin_sq_le_one (φ₀ + x 0 * η),
              sq_nonneg (Real.sin (φ₀ + x 0 * η))]
          have hjensen_nn : 0 ≤ p1 * ‖Z1‖ ^ (1 + ν) + pm1 * ‖Zm1‖ ^ (1 + ν) :=
            add_nonneg (mul_nonneg hp1_nonneg (Real.rpow_nonneg (norm_nonneg Z1) _))
              (mul_nonneg hpm1_nonneg (Real.rpow_nonneg (norm_nonneg Zm1) _))
          calc
            ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ (1 + ν)
              = (‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                  (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ 2) ^
                  ((1 + ν) / 2) := hsq_exp
            _ ≤ ((p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ 2 *
                  (1 - 2 * (κ * (1 - κ)) * Real.sin (φ₀ + x 0 * η) ^ 2)) ^ ((1 + ν) / 2) := hrpow_bd
            _ = (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ (1 + ν) *
                  (1 - 2 * (κ * (1 - κ)) * Real.sin (φ₀ + x 0 * η) ^ 2) ^ ((1 + ν) / 2) := by
                  rw [Real.mul_rpow (sq_nonneg _) h1m2_nn, hbase_eq]
            _ ≤ (p1 * ‖Z1‖ ^ (1 + ν) + pm1 * ‖Zm1‖ ^ (1 + ν)) *
                  (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) :=
                  mul_le_mul hjensen hfac_bd (Real.rpow_nonneg h1m2_nn _) hjensen_nn
            _ = (1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2) *
                  (p1 * ‖Z1‖ ^ (1 + ν) + pm1 * ‖Zm1‖ ^ (1 + ν)) := by ring
        · have himb : 2 * ‖Zm1‖ < ‖Z1‖ ∨ 2 * ‖Z1‖ < ‖Zm1‖ := by
            rcases le_total ‖Zm1‖ ‖Z1‖ with hle | hle
            · left
              rw [max_eq_left hle, min_eq_right hle] at hcomp
              exact lt_of_not_ge hcomp
            · right
              rw [max_eq_right hle, min_eq_left hle] at hcomp
              exact lt_of_not_ge hcomp
          have htri_pow :
              ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
                  (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ (1 + ν) ≤
                (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ (1 + ν) :=
            Real.rpow_le_rpow (norm_nonneg _) htri (by linarith only [hν0])
          have hgap :
              (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ (1 + ν) ≤
                (1 - c₁ * ν) * (p1 * ‖Z1‖ ^ (1 + ν) + pm1 * ‖Zm1‖ ^ (1 + ν)) := by
            rcases himb with h1 | h2
            · exact hminPhi hp1_nonneg hpm1_nonneg hsum_pm h0J (norm_nonneg Zm1) h1.le hν0 hν1
            · rw [add_comm (p1 * ‖Z1‖) _, add_comm (p1 * ‖Z1‖ ^ (1 + ν)) _]
              exact hminPhi hpm1_nonneg hp1_nonneg (by linarith only [hsum_pm]) (by rwa [min_comm])
                (norm_nonneg Z1) h2.le hν0 hν1
          have hfac : 1 - c₁ * ν ≤ 1 - c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2 := by
            have h1 : c₀ * Real.sin (φ₀ + x 0 * η) ^ 2 ≤ c₁ * 1 :=
              mul_le_mul hc₀_c₁ (Real.sin_sq_le_one _) (sq_nonneg _) (le_trans hc₀_pos.le hc₀_c₁)
            have h2 : c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2 ≤ c₁ * ν := by
              calc c₀ * ν * Real.sin (φ₀ + x 0 * η) ^ 2
                  = ν * (c₀ * Real.sin (φ₀ + x 0 * η) ^ 2) := by ring
                _ ≤ ν * (c₁ * 1) := mul_le_mul_of_nonneg_left h1 hν0.le
                _ = c₁ * ν := by ring
            linarith only [h2]
          have hjensen_nn : 0 ≤ p1 * ‖Z1‖ ^ (1 + ν) + pm1 * ‖Zm1‖ ^ (1 + ν) :=
            add_nonneg (mul_nonneg hp1_nonneg (Real.rpow_nonneg (norm_nonneg Z1) _))
              (mul_nonneg hpm1_nonneg (Real.rpow_nonneg (norm_nonneg Zm1) _))
          exact htri_pow.trans (hgap.trans (mul_le_mul_of_nonneg_right hfac hjensen_nn))
      rw [hrhs_eq]
      exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add h1_ih hm1_ih) hfactor_nonneg)
    · have h0not : ∀ y : Fin (n + 1) → ℤ, 0 ∉ goodJ Y κ y := fun y hy ↦ by
        rw [mem_goodJ_iff, hγ0_const] at hy
        exact h0J hy
      have hprod_eq : ∀ y : Fin (n + 1) → ℤ,
          ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) =
            ∏ j ∈ (goodJ Y κ y).filter (0 < ·),
              (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) := by
        intro y
        congr 1
        ext j
        simp only [Finset.mem_filter, iff_self_and]
        intro hj
        exact Fin.pos_of_ne_zero fun h0 ↦ h0not y (h0 ▸ hj)
      have hrhs_eq :
          ∑ y ∈ pmOneFinset (n + 1), (Y y).toReal *
              ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η x j y + x j * η) ^ 2) =
            (∑ z ∈ pmOneFinset n, (Y (Fin.cons 1 z)).toReal *
                ∏ j ∈ (goodJ Y κ (Fin.cons 1 z)).filter (0 < ·),
                  (1 - c₀ * ν * Real.sin (condPhase Y η x j (Fin.cons 1 z) + x j * η) ^ 2)) +
              ∑ z ∈ pmOneFinset n, (Y (Fin.cons (-1) z)).toReal *
                ∏ j ∈ (goodJ Y κ (Fin.cons (-1) z)).filter (0 < ·),
                  (1 - c₀ * ν * Real.sin (condPhase Y η x j (Fin.cons (-1) z) + x j * η) ^ 2) := by
        simp_rw [hprod_eq, sum_pmOneFinset_succ]
      have htri :
          ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
              (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ≤
            p1 * ‖Z1‖ + pm1 * ‖Zm1‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hp1_nonneg,
          Complex.norm_of_nonneg hpm1_nonneg, norm_exp_I_mul_real_twoCube,
          norm_exp_I_mul_real_twoCube, mul_one, mul_one]
      have hpow :
          ‖(p1 : ℂ) * Complex.exp (Complex.I * ((x 0 * η : ℝ) : ℂ)) * Z1 +
              (pm1 : ℂ) * Complex.exp (Complex.I * ((-(x 0 * η) : ℝ) : ℂ)) * Zm1‖ ^ (1 + ν) ≤
            (p1 * ‖Z1‖ + pm1 * ‖Zm1‖) ^ (1 + ν) :=
        Real.rpow_le_rpow (norm_nonneg _) htri (by linarith only [hν0])
      have hjensen := rpow_mean_two_le hp1_nonneg hpm1_nonneg hsum_pm
        (norm_nonneg Z1) (norm_nonneg Zm1) hν0
      rw [hrhs_eq]
      exact (hpow.trans hjensen).trans (add_le_add h1_ih hm1_ih)

end SingleDirectionTwoCubeBound

end Papers.arxiv_1811_06510
