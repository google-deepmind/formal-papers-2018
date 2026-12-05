module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1805_08385.SuzukiOrder

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Randomized higher-order error bound (Theorem 2) and complexity comparisons (Section 5)

This module establishes **Theorem 2** (`thm:main`, Eq. (568)–(571)) of Childs–Ostrander–Su
(`arXiv:1805.08385`), together with its single-segment diamond-norm bound (`eq:oneseg`), spectral
norm bounds on individual and averaged permuted Suzuki formulas, the Section 5 deterministic
comparison and segment-count complexity corollaries (`sec:performance`), and concrete non-commuting
Pauli joint-hypothesis witnesses.

## Main results

* `Papers.arxiv_1805_08385.norm_idealEvolution_sub_permutedSuzuki_le`: spectral-norm error bound
  for an individual permuted `(2k)`th-order Suzuki formula (Eq. (595)–(596)).
* `Papers.arxiv_1805_08385.norm_idealEvolution_sub_avgSuzuki_le`: spectral-norm error bound for
  the permutation-averaged `(2k)`th-order Suzuki formula (Eq. (607)–(608)).
* `Papers.arxiv_1805_08385.randomized_higher_order_one_segment_bound`: single-segment diamond
  norm bound (`eq:oneseg`).
* `Papers.arxiv_1805_08385.randomized_higher_order_error_bound`: **Theorem 2** (`thm:main`).
* `Papers.arxiv_1805_08385.deterministic_higher_order_error_bound`: deterministic `(2k)`th-order
  diamond-norm error bound (Eq. (663)).
* `Papers.arxiv_1805_08385.first_order_segments_sufficient`,
  `higher_order_segments_sufficient`, `complexity_crossover_iff`: Section 2 and Section 5
  complexity scaling and crossover results.
* `Papers.arxiv_1805_08385.nonvacuity_witness_higher_order`: concrete non-commuting Pauli
  instantiation verifying joint satisfiability of all hypotheses.
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Higher-order spectral-norm bounds and Theorem 2 (`thm:main`) -/

section HigherOrderBounds

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Individual spectral-norm error bound for the permuted `(2k)`th-order Suzuki formula
(Eq. (595)–(596) in the proof of Theorem 2):
`‖V(λ) - S₂ₖ^σ(λ)‖ ≤ 2 * ((2 · 5^(k-1) Λ |λ| L)^(2k+1) / (2k+1)!) * exp(2 · 5^(k-1) Λ |λ| L)`. -/
theorem norm_idealEvolution_sub_permutedSuzuki_le {L k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    ‖idealEvolution H lam - permutedSuzuki k σ H lam‖ ≤
      2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)) ^ (2 * k + 1) /
        (Nat.factorial (2 * k + 1) : ℝ)) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)) := by
  rw [permutedSuzuki_eq_stageProduct hk]
  set C : ℝ := 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)
  have hC0 : 0 ≤ C := by
    have := maxOpNorm_nonneg H
    positivity
  have hMsum : Summable fun n : ℕ =>
      2 * (C ^ (2 * k + 1 + n) / (Nat.factorial (2 * k + 1 + n) : ℝ)) := by
    have h0 : Summable fun s : ℕ => C ^ s / (Nat.factorial s : ℝ) :=
      Real.summable_pow_div_factorial C
    exact (h0.comp_injective (add_right_injective (2 * k + 1))).mul_left 2
  have htail := norm_sub_le_tsum_tail (κ := 2 * k + 1)
    (hasSum_idealTaylorTerm H lam)
    (hasSum_stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam)
    (summable_norm_idealTaylorTerm H lam)
    (summable_norm_stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam)
    (fun s hs => (permutedSuzuki_taylorTerm_eq_ideal hk σ H lam (by omega)).symm)
    hMsum
    (fun n => by
      have hbd := stage_suzuki_fixed_order_error_bound hk σ H lam (2 * k + 1 + n)
      have hgt : ¬ (2 * k + 1 + n ≤ 2 * k) := by omega
      simp only [hgt, ↓reduceIte] at hbd
      simpa only [C, mul_div_assoc] using hbd)
  calc
    ‖idealEvolution H lam -
        stageProduct (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam‖
        ≤ ∑' n : ℕ, 2 * (C ^ (2 * k + 1 + n) / (Nat.factorial (2 * k + 1 + n) : ℝ)) := htail
    _ = 2 * ∑' n : ℕ, C ^ (2 * k + 1 + n) / (Nat.factorial (2 * k + 1 + n) : ℝ) := tsum_mul_left
    _ ≤ 2 * (C ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) * Real.exp C) :=
          mul_le_mul_of_nonneg_left (real_exp_tail_bound hC0 (2 * k + 1)) (by norm_num)
    _ = 2 * (C ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) * Real.exp C := by ring

/-- Average spectral-norm error bound for the permutation-averaged `(2k)`th-order Suzuki formula
(Eq. (607)–(608) in the proof of Theorem 2):
`‖V(λ) - (1/L!) ∑_σ S₂ₖ^σ(λ)‖ ≤ ((2 · 5^(k-1) Λ |λ|)^(2k+1) * L^(2k) / (2k-1)!) *
exp(2 · 5^(k-1) Λ |λ| L)`. -/
theorem norm_idealEvolution_sub_avgSuzuki_le {L k : ℕ} (hk : 1 ≤ k)
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    ‖idealEvolution H lam -
        ((Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L), permutedSuzuki k σ H lam)‖ ≤
      ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
        (Nat.factorial (2 * k - 1) : ℝ)) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)) := by
  have havg_eq :
      ((Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L), permutedSuzuki k σ H lam) =
        avgEvolution (suzukiStageWeights k) (suzukiStagePerms k L) H lam := by
    rw [avgEvolution_eq]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => permutedSuzuki_eq_stageProduct hk σ H lam
  rw [havg_eq]
  set A : ℝ := 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖
  set C : ℝ := A * (L : ℝ)
  have hA0 : 0 ≤ A := by
    have := maxOpNorm_nonneg H
    positivity
  have hC0 : 0 ≤ C := mul_nonneg hA0 (Nat.cast_nonneg L)
  have hAL0 : 0 ≤ A ^ 2 * (L : ℝ) := by positivity
  have hMsum : Summable fun n : ℕ =>
      (A ^ 2 * (L : ℝ)) * (C ^ (2 * k - 1 + n) / (Nat.factorial (2 * k - 1 + n) : ℝ)) := by
    have h0 : Summable fun s : ℕ => C ^ s / (Nat.factorial s : ℝ) :=
      Real.summable_pow_div_factorial C
    exact (h0.comp_injective (add_right_injective (2 * k - 1))).mul_left (A ^ 2 * (L : ℝ))
  have htail := norm_sub_le_tsum_tail (κ := 2 * k + 1)
    (hasSum_idealTaylorTerm H lam)
    (hasSum_avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam)
    (summable_norm_idealTaylorTerm H lam)
    (summable_norm_avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam)
    (fun s hs => by
      have havg_s :
          avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s =
            idealTaylorTerm H lam s := by
        rw [avgTaylorTerm_eq]
        have hterm : ∀ σ : Equiv.Perm (Fin L),
            stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s =
              idealTaylorTerm H lam s := fun σ =>
          permutedSuzuki_taylorTerm_eq_ideal hk σ H lam (by omega)
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)), one_smul]
      exact havg_s.symm)
    hMsum
    (fun n => by
      have hbd := avg_suzuki_fixed_order_error_bound hk H lam (2 * k + 1 + n)
      have hgt : ¬ (2 * k + 1 + n ≤ 2 * k) := by omega
      simp only [hgt, ↓reduceIte] at hbd
      have hsub2 : 2 * k + 1 + n - 2 = 2 * k - 1 + n := by omega
      have hsub1 : 2 * k + 1 + n - 1 = 1 + (2 * k - 1 + n) := by omega
      have hadd2 : 2 * k + 1 + n = 2 + (2 * k - 1 + n) := by omega
      refine hbd.trans_eq ?_
      rw [hsub2, hsub1, hadd2]
      simp only [C, mul_pow, pow_add, pow_one]
      ring)
  calc
    ‖idealEvolution H lam -
        avgEvolution (suzukiStageWeights k) (suzukiStagePerms k L) H lam‖
        ≤ ∑' n : ℕ, (A ^ 2 * (L : ℝ)) *
            (C ^ (2 * k - 1 + n) / (Nat.factorial (2 * k - 1 + n) : ℝ)) := htail
    _ = (A ^ 2 * (L : ℝ)) *
          ∑' n : ℕ, C ^ (2 * k - 1 + n) / (Nat.factorial (2 * k - 1 + n) : ℝ) := tsum_mul_left
    _ ≤ (A ^ 2 * (L : ℝ)) *
          (C ^ (2 * k - 1) / (Nat.factorial (2 * k - 1) : ℝ) * Real.exp C) :=
          mul_le_mul_of_nonneg_left (real_exp_tail_bound hC0 (2 * k - 1)) hAL0
    _ = (A ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) / (Nat.factorial (2 * k - 1) : ℝ)) *
          Real.exp C := by
          have hpowA : A ^ (2 * k + 1) = A ^ 2 * A ^ (2 * k - 1) := by
            rw [← pow_add]; congr 1; omega
          have hpowL : (L : ℝ) ^ (2 * k) = (L : ℝ) * (L : ℝ) ^ (2 * k - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpowA, hpowL]
          simp only [C, mul_pow]
          ring

/-- Single-segment diamond-norm error bound (`eq:oneseg`, lines 577–584 of `arXiv:1805.08385`):
for Hermitian matrices `{H_j}_{j=1}^L`, `k ≥ 1`, and `t ∈ ℝ`, the diamond-norm error of one segment
of the randomized `(2k)`th-order product formula at `λ = -it` satisfies `eq:oneseg`. -/
theorem randomized_higher_order_one_segment_bound {L k : ℕ} (hk : 1 ≤ k)
    {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
        ((Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L),
          unitaryChannel (permutedSuzuki k σ H (-Complex.I * (t : ℂ))))) ≤
      4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
        ((Nat.factorial (2 * k + 1) : ℝ) ^ 2)) *
        Real.exp (4 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) +
      2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
        (Nat.factorial (2 * k - 1) : ℝ)) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) := by
  let lam : ℂ := -Complex.I * (t : ℂ)
  have hlam_norm : ‖lam‖ = |t| := by
    simp only [lam, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  let p : Equiv.Perm (Fin L) → ℝ := fun _ => (Nat.factorial L : ℝ)⁻¹
  let U : Equiv.Perm (Fin L) → Matrix d d ℂ := fun σ => permutedSuzuki k σ H lam
  let V : Matrix d d ℂ := idealEvolution H lam
  have hV_unit : V ∈ Matrix.unitaryGroup d ℂ := idealEvolution_mem_unitaryGroup hH t
  have hp : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))), 0 ≤ p σ := fun _ _ => by
    simp only [p]; positivity
  have hpsum : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))), p σ = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  set A : ℝ := 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|
  set C : ℝ := A * (L : ℝ)
  let a : ℝ := 2 * (C ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) * Real.exp C
  let b : ℝ := (A ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) / (Nat.factorial (2 * k - 1) : ℝ)) * Real.exp C
  have ha : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))), ‖U σ - V‖ ≤ a := by
    intro σ _
    rw [norm_sub_rev]
    simpa only [U, V, a, C, A, hlam_norm] using norm_idealEvolution_sub_permutedSuzuki_le hk σ H lam
  have hb : ‖(∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))), (p σ : ℂ) • U σ) - V‖ ≤ b := by
    rw [norm_sub_rev]
    have hsum_eq :
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))), (p σ : ℂ) • U σ) =
          (Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L), permutedSuzuki k σ H lam := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [p, U]
    rw [hsum_eq]
    simpa only [V, b, C, A, hlam_norm] using norm_idealEvolution_sub_avgSuzuki_le hk H lam
  have hmix := mixing_lemma hV_unit hp hpsum ha hb
  have hch_eq :
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))), (p σ : ℂ) • unitaryChannel (U σ)) =
        (Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L),
          unitaryChannel (permutedSuzuki k σ H lam) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [p, U]
  rw [hch_eq, diamondNorm_sub_comm] at hmix
  refine hmix.trans_eq ?_
  have hexp2 : Real.exp C ^ 2 = Real.exp (2 * C) := by
    rw [sq, ← Real.exp_add, two_mul]
  have hpow2 : (C ^ (2 * k + 1)) ^ 2 = C ^ (4 * k + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have h2C : 2 * C = 4 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ) := by
    simp only [C, A]
    ring
  calc
    a ^ 2 + 2 * b
        = 4 * ((C ^ (2 * k + 1)) ^ 2 / (Nat.factorial (2 * k + 1) : ℝ) ^ 2) * Real.exp C ^ 2 +
            2 * b := by
          simp only [a]
          ring
    _ = 4 * (C ^ (4 * k + 2) / (Nat.factorial (2 * k + 1) : ℝ) ^ 2) * Real.exp (2 * C) +
          2 * b := by
          rw [hpow2, hexp2]
    _ = 4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
          ((Nat.factorial (2 * k + 1) : ℝ) ^ 2)) *
          Real.exp (4 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) +
        2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
          (Nat.factorial (2 * k - 1) : ℝ)) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) := by
          rw [h2C]
          simp only [b, C, A]
          ring

/-- **Theorem 2 (Randomized higher-order error bound, `thm:main`)** of Childs–Ostrander–Su
(`arXiv:1805.08385`): for Hermitian matrices `{H_j}_{j=1}^L`, `k ≥ 1`, positive integer `r > 0`,
time `t ∈ ℝ`, and `Λ = max_j ‖H_j‖`, the diamond-norm error of the `r`-segment randomized
`(2k)`th-order product formula satisfies Eq. (568)–(571):
```
‖𝒱(-it) - ((1/L!) ∑_σ 𝒮₂ₖ^σ(-it/r))^r‖_◇
  ≤ 4 (2·5^(k-1) Λ |t| L)^(4k+2) / (((2k+1)!)^2 r^(4k+1)) * exp(4·5^(k-1) Λ |t| L / r)
  + 2 (2·5^(k-1) Λ |t|)^(2k+1) L^(2k) / ((2k-1)! r^(2k)) * exp(2·5^(k-1) Λ |t| L / r).
```
-/
theorem randomized_higher_order_error_bound {L k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r)
    {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
        (((Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L),
          unitaryChannel (permutedSuzuki k σ H (-Complex.I * (t : ℂ) / (r : ℂ)))) ^ r)) ≤
      4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
        (((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (r : ℝ) ^ (4 * k + 1))) *
        Real.exp (4 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) +
      2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
        ((Nat.factorial (2 * k - 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) := by
  let lam : ℂ := -Complex.I * (t : ℂ) / (r : ℂ)
  have hlam_eq : lam = -Complex.I * ((t / (r : ℝ) : ℝ) : ℂ) := by
    simp only [lam]
    push_cast
    ring
  let ℰ₁ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
    (Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L),
      unitaryChannel (permutedSuzuki k σ H lam)
  let 𝒱₁ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := unitaryChannel (idealEvolution H lam)
  have h𝒱pow : 𝒱₁ ^ r = unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) :=
    unitaryChannel_idealEvolution_pow H (-Complex.I * (t : ℂ)) hr
  have hV_unit : idealEvolution H lam ∈ Matrix.unitaryGroup d ℂ := by
    rw [hlam_eq]
    exact idealEvolution_mem_unitaryGroup hH (t / (r : ℝ))
  have hU_unit : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))),
      permutedSuzuki k σ H lam ∈ Matrix.unitaryGroup d ℂ := by
    intro σ _
    rw [hlam_eq]
    exact permutedSuzuki_mem_unitaryGroup k σ hH (t / (r : ℝ))
  have hℰ₁_le : diamondNorm ℰ₁ ≤ 1 := by
    have hEq : ℰ₁ = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin L))),
        (((Nat.factorial L : ℝ)⁻¹ : ℝ) : ℂ) • unitaryChannel (permutedSuzuki k σ H lam) := by
      simp only [ℰ₁, Finset.smul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hEq]
    refine diamondNorm_convexComb_unitaryChannel_le_one hU_unit (fun _ _ => by positivity) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  have h𝒱₁_le : diamondNorm 𝒱₁ ≤ 1 := diamondNorm_unitaryChannel_le_one hV_unit
  have hseg : diamondNorm (𝒱₁ - ℰ₁) ≤
      4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)| * (L : ℝ)) ^ (4 * k + 2) /
        ((Nat.factorial (2 * k + 1) : ℝ) ^ 2)) *
        Real.exp (4 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)| * (L : ℝ)) +
      2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
        (Nat.factorial (2 * k - 1) : ℝ)) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)| * (L : ℝ)) := by
    simpa only [𝒱₁, ℰ₁, hlam_eq] using
      randomized_higher_order_one_segment_bound hk hH (t / (r : ℝ))
  have hsubadd : diamondNorm (𝒱₁ ^ r - ℰ₁ ^ r) ≤ (r : ℝ) * diamondNorm (𝒱₁ - ℰ₁) :=
    diamondNorm_pow_sub_pow_le h𝒱₁_le hℰ₁_le r
  rw [← h𝒱pow]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have habs_div : |t / (r : ℝ)| = |t| / (r : ℝ) := by
    rw [abs_div, abs_of_pos hr_pos]
  calc
    diamondNorm (𝒱₁ ^ r - ℰ₁ ^ r)
        ≤ (r : ℝ) * diamondNorm (𝒱₁ - ℰ₁) := hsubadd
    _ ≤ (r : ℝ) * (
          4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)| * (L : ℝ)) ^ (4 * k + 2) /
            ((Nat.factorial (2 * k + 1) : ℝ) ^ 2)) *
            Real.exp (4 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)| * (L : ℝ)) +
          2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)|) ^ (2 * k + 1) *
            (L : ℝ) ^ (2 * k) / (Nat.factorial (2 * k - 1) : ℝ)) *
            Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t / (r : ℝ)| * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hseg hr_pos.le
    _ = 4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
          (((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (r : ℝ) ^ (4 * k + 1))) *
          Real.exp (4 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) +
        2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
          ((Nat.factorial (2 * k - 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) := by
          rw [habs_div]
          have harg1 : (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * (|t| / (r : ℝ)) * (L : ℝ)) ^
                (4 * k + 2) =
              ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) / (r : ℝ)) ^ (4 * k + 2) := by
            congr 1; ring
          have harg2 : (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * (|t| / (r : ℝ))) ^ (2 * k + 1) =
              ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) / (r : ℝ)) ^ (2 * k + 1) := by
            congr 1; ring
          have hexp1 : 4 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * (|t| / (r : ℝ)) * (L : ℝ) =
              4 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ)) := by ring
          have hexp2 : 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * (|t| / (r : ℝ)) * (L : ℝ) =
              2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ)) := by ring
          rw [harg1, harg2, hexp1, hexp2, div_pow, div_pow]
          have hpow1 : (r : ℝ) ^ (4 * k + 2) = (r : ℝ) * (r : ℝ) ^ (4 * k + 1) := by
            rw [← pow_succ']
          have hpow2 : (r : ℝ) ^ (2 * k + 1) = (r : ℝ) * (r : ℝ) ^ (2 * k) := by
            rw [← pow_succ']
          rw [hpow1, hpow2]
          have hfac1 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfac2 : (Nat.factorial (2 * k - 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp

end HigherOrderBounds

/-! ### Section 5: deterministic comparison and complexity scaling (`sec:performance`) -/

section ComplexityComparisons

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Deterministic `(2k)`th-order diamond-norm error bound (Section 5, Eq. (663) of
`arXiv:1805.08385`), translating the spectral-norm bound via `diamondNorm_unitaryChannel_sub_le`
(Berry et al. Lemma 7) and subadditivity across `r` segments. -/
theorem deterministic_higher_order_error_bound {L k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r)
    (σ : Equiv.Perm (Fin L)) {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
        (unitaryChannel (permutedSuzuki k σ H (-Complex.I * (t : ℂ) / (r : ℂ)))) ^ r) ≤
      4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (2 * k + 1) /
        ((Nat.factorial (2 * k + 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) := by
  let lam : ℂ := -Complex.I * (t : ℂ) / (r : ℂ)
  have hlam_eq : lam = -Complex.I * ((t / (r : ℝ) : ℝ) : ℂ) := by
    simp only [lam]; push_cast; ring
  have hlam_norm : ‖lam‖ = |t| / (r : ℝ) := by
    rw [hlam_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, Nat.abs_cast]
  let 𝒱₁ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := unitaryChannel (idealEvolution H lam)
  let 𝒮₁ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := unitaryChannel (permutedSuzuki k σ H lam)
  have hV_unit : idealEvolution H lam ∈ Matrix.unitaryGroup d ℂ := by
    rw [hlam_eq]; exact idealEvolution_mem_unitaryGroup hH (t / (r : ℝ))
  have hS_unit : permutedSuzuki k σ H lam ∈ Matrix.unitaryGroup d ℂ := by
    rw [hlam_eq]; exact permutedSuzuki_mem_unitaryGroup k σ hH (t / (r : ℝ))
  have h𝒱pow : 𝒱₁ ^ r = unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) :=
    unitaryChannel_idealEvolution_pow H (-Complex.I * (t : ℂ)) hr
  have hseg : diamondNorm (𝒱₁ - 𝒮₁) ≤
      2 * ‖idealEvolution H lam - permutedSuzuki k σ H lam‖ :=
    diamondNorm_unitaryChannel_sub_le hV_unit hS_unit
  have hspec := norm_idealEvolution_sub_permutedSuzuki_le hk σ H lam
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  rw [← h𝒱pow]
  calc
    diamondNorm (𝒱₁ ^ r - 𝒮₁ ^ r)
        ≤ (r : ℝ) * diamondNorm (𝒱₁ - 𝒮₁) :=
          diamondNorm_pow_sub_pow_le (diamondNorm_unitaryChannel_le_one hV_unit)
            (diamondNorm_unitaryChannel_le_one hS_unit) r
    _ ≤ (r : ℝ) * (2 * ‖idealEvolution H lam - permutedSuzuki k σ H lam‖) :=
          mul_le_mul_of_nonneg_left hseg hr_pos.le
    _ ≤ (r : ℝ) * (2 * (2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)) ^
          (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
          exact mul_le_mul_of_nonneg_left hspec (by norm_num)
    _ = 4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (2 * k + 1) /
          ((Nat.factorial (2 * k + 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) := by
          rw [hlam_norm]
          have harg : (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * (|t| / (r : ℝ)) * (L : ℝ)) ^
                (2 * k + 1) =
              ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) / (r : ℝ)) ^ (2 * k + 1) := by
            congr 1; ring
          have hexp : 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * (|t| / (r : ℝ)) * (L : ℝ) =
              2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ)) := by ring
          rw [harg, hexp, div_pow]
          have hpow : (r : ℝ) ^ (2 * k + 1) = (r : ℝ) * (r : ℝ) ^ (2 * k) := by rw [← pow_succ']
          rw [hpow]
          have hfac : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp
          ring

/-- Sufficient segment count for the randomized first-order product formula (Section 2, line 317):
choosing `r ≥ max(Λ |t| L, (2 e² / ε)^(1/2) (Λ |t| L)^(3/2))` guarantees diamond-norm error at most
`ε`, establishing `r₁^rand = O((Λ |t| L)^(3/2) / ε^(1/2))`. -/
theorem first_order_segments_sufficient {L r : ℕ} (hr : 0 < r)
    {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) {t ε : ℝ} (hε : 0 < ε)
    (hr_lin : maxOpNorm H * |t| * (L : ℝ) ≤ (r : ℝ))
    (hr_eps : (2 * Real.exp 2 / ε) ^ ((1 : ℝ) / 2) *
      (maxOpNorm H * |t| * (L : ℝ)) ^ ((3 : ℝ) / 2) ≤ (r : ℝ)) :
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
        ((2 : ℂ) ^ r)⁻¹ •
          ((unitaryChannel (firstOrderFormula H (-Complex.I * (t : ℂ) / (r : ℂ))) +
            unitaryChannel (firstOrderRevFormula H (-Complex.I * (t : ℂ) / (r : ℂ)))) ^ r)) ≤
      ε := by
  have hmain := randomized_first_order_error_bound hr hH t
  set x : ℝ := maxOpNorm H * |t| * (L : ℝ)
  have hx0 : 0 ≤ x := by have := maxOpNorm_nonneg H; positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hxr_le : x / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hr_lin
  have hexp1 : Real.exp (x / (r : ℝ)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (2 * (x / (r : ℝ))) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have ht1 : x ^ 4 / (r : ℝ) ^ 3 * Real.exp (2 * (x / (r : ℝ))) ≤
      Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) := by
    have hsplit : x ^ 4 / (r : ℝ) ^ 3 = (x / (r : ℝ)) * (x ^ 3 / (r : ℝ) ^ 2) := by ring
    rw [hsplit]
    calc
      (x / (r : ℝ)) * (x ^ 3 / (r : ℝ) ^ 2) * Real.exp (2 * (x / (r : ℝ)))
          ≤ 1 * (x ^ 3 / (r : ℝ) ^ 2) * Real.exp 2 := by
            have h1 : (x / (r : ℝ)) * (x ^ 3 / (r : ℝ) ^ 2) ≤ 1 * (x ^ 3 / (r : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hxr_le (by positivity)
            exact mul_le_mul h1 hexp2 (Real.exp_pos _).le (by positivity)
      _ = Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) := by ring
  have ht2 : 2 * x ^ 3 / (3 * (r : ℝ) ^ 2) * Real.exp (x / (r : ℝ)) ≤
      Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) := by
    calc
      2 * x ^ 3 / (3 * (r : ℝ) ^ 2) * Real.exp (x / (r : ℝ))
          ≤ (2 / 3) * (x ^ 3 / (r : ℝ) ^ 2) * Real.exp 2 := by
            have heq : 2 * x ^ 3 / (3 * (r : ℝ) ^ 2) = (2 / 3) * (x ^ 3 / (r : ℝ) ^ 2) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ 1 * (x ^ 3 / (r : ℝ) ^ 2) * Real.exp 2 := by
            have : (2 / 3 : ℝ) * (x ^ 3 / (r : ℝ) ^ 2) ≤ 1 * (x ^ 3 / (r : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) := by ring
  have hsq : 2 * Real.exp 2 / ε * x ^ 3 ≤ (r : ℝ) ^ 2 := by
    have hpow := Real.rpow_le_rpow (by positivity) hr_eps (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hx0] at hpow
    have h1 : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
    have h3 : ((3 : ℝ) / 2) * 2 = 3 := by norm_num
    rw [h1, h3, Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact hpow
  have hfinal : 2 * Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) ≤ ε := by
    have hmul : 2 * Real.exp 2 * x ^ 3 ≤ ε * (r : ℝ) ^ 2 := by
      have := (div_le_iff₀ hε).mp (by
        calc
          2 * Real.exp 2 * x ^ 3 / ε = 2 * Real.exp 2 / ε * x ^ 3 := by ring
          _ ≤ (r : ℝ) ^ 2 := hsq)
      linarith
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hr_pos 2)]
    exact hmul
  calc
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
        ((2 : ℂ) ^ r)⁻¹ •
          ((unitaryChannel (firstOrderFormula H (-Complex.I * (t : ℂ) / (r : ℂ))) +
            unitaryChannel (firstOrderRevFormula H (-Complex.I * (t : ℂ) / (r : ℂ)))) ^ r))
        ≤ x ^ 4 / (r : ℝ) ^ 3 * Real.exp (2 * (x / (r : ℝ))) +
            2 * x ^ 3 / (3 * (r : ℝ) ^ 2) * Real.exp (x / (r : ℝ)) := hmain
    _ ≤ Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) + Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) :=
          add_le_add ht1 ht2
    _ = 2 * Real.exp 2 * (x ^ 3 / (r : ℝ) ^ 2) := by ring
    _ ≤ ε := hfinal

/-- Sufficient segment count for the randomized `(2k)`th-order product formula (Section 5,
Eq. (632)–(645)): in the regime `Λ |t| L ≤ r`, choosing
`r ≥ max((C₁ (Λ |t| L)^(4k+2) / ε)^(1/(4k+1)), (C₂ (Λ |t|)^(2k+1) L^(2k) / ε)^(1/(2k)))`
with explicit `k`-dependent constants `C₁, C₂` guarantees diamond-norm error at most `ε`. -/
theorem higher_order_segments_sufficient {L k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r)
    {H : Fin L → Matrix d d ℂ} (hH : ∀ j, (H j).IsHermitian) {t ε : ℝ} (hε : 0 < ε)
    (hr_lin : maxOpNorm H * |t| * (L : ℝ) ≤ (r : ℝ))
    (hr₁ :
      (8 * (2 * (5 : ℝ) ^ (k - 1)) ^ (4 * k + 2) * Real.exp (4 * (5 : ℝ) ^ (k - 1)) /
          ((Nat.factorial (2 * k + 1) : ℝ) ^ 2) *
          (maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) / ε) ^
        ((1 : ℝ) / (4 * k + 1 : ℝ)) ≤ (r : ℝ))
    (hr₂ :
      (4 * (2 * (5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) * Real.exp (2 * (5 : ℝ) ^ (k - 1)) /
          (Nat.factorial (2 * k - 1) : ℝ) *
          ((maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k)) / ε) ^
        ((1 : ℝ) / (2 * k : ℝ)) ≤ (r : ℝ)) :
    diamondNorm (unitaryChannel (idealEvolution H (-Complex.I * (t : ℂ))) -
        (((Nat.factorial L : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin L),
          unitaryChannel (permutedSuzuki k σ H (-Complex.I * (t : ℂ) / (r : ℂ)))) ^ r)) ≤
      ε := by
  have hmain := randomized_higher_order_error_bound hk hr hH t
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hxr_le : maxOpNorm H * |t| * (L : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hr_lin
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ (k - 1) := by positivity
  have hexp1 : Real.exp (4 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) ≤
      Real.exp (4 * (5 : ℝ) ^ (k - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 : Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) ≤
      Real.exp (2 * (5 : ℝ) ^ (k - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hΛ : 0 ≤ maxOpNorm H := maxOpNorm_nonneg H
  have hterm1 :
      4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
        (((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (r : ℝ) ^ (4 * k + 1))) *
        Real.exp (4 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) ≤ ε / 2 := by
    have h4k1_pos : (0 : ℝ) < (4 * k + 1 : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hr₁ h4k1_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h4k1_pos.ne', Real.rpow_one,
      show (4 * k + 1 : ℝ) = ((4 * k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hpow
    have hmul :
        8 * (2 * (5 : ℝ) ^ (k - 1)) ^ (4 * k + 2) * Real.exp (4 * (5 : ℝ) ^ (k - 1)) /
            ((Nat.factorial (2 * k + 1) : ℝ) ^ 2) *
            (maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) ≤ (r : ℝ) ^ (4 * k + 1) * ε :=
      (div_le_iff₀ hε).mp hpow
    have hstep1 :
        4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
          (((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (r : ℝ) ^ (4 * k + 1))) *
          Real.exp (4 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) ≤
        4 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
          (((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (r : ℝ) ^ (4 * k + 1))) *
          Real.exp (4 * (5 : ℝ) ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left hexp1 (by positivity)
    refine hstep1.trans ?_
    have hpow_split :
        (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) =
          (2 * (5 : ℝ) ^ (k - 1)) ^ (4 * k + 2) * (maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow_split]
    have hdiv :
        4 * ((2 * (5 : ℝ) ^ (k - 1)) ^ (4 * k + 2) * (maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2) /
          (((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (r : ℝ) ^ (4 * k + 1))) *
          Real.exp (4 * (5 : ℝ) ^ (k - 1)) =
        (8 * (2 * (5 : ℝ) ^ (k - 1)) ^ (4 * k + 2) * Real.exp (4 * (5 : ℝ) ^ (k - 1)) /
          ((Nat.factorial (2 * k + 1) : ℝ) ^ 2) * (maxOpNorm H * |t| * (L : ℝ)) ^ (4 * k + 2)) /
          (2 * (r : ℝ) ^ (4 * k + 1)) := by ring
    rw [hdiv, div_le_iff₀ (by positivity)]
    linarith
  have hterm2 :
      2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
        ((Nat.factorial (2 * k - 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
        Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) ≤ ε / 2 := by
    have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hr₂ h2k_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2k_pos.ne', Real.rpow_one,
      show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hpow
    have hmul :
        4 * (2 * (5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) * Real.exp (2 * (5 : ℝ) ^ (k - 1)) /
            (Nat.factorial (2 * k - 1) : ℝ) *
            ((maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k)) ≤ (r : ℝ) ^ (2 * k) * ε :=
      (div_le_iff₀ hε).mp hpow
    have hstep1 :
        2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
          ((Nat.factorial (2 * k - 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1) * (maxOpNorm H * |t| * (L : ℝ) / (r : ℝ))) ≤
        2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k) /
          ((Nat.factorial (2 * k - 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left hexp2 (by positivity)
    refine hstep1.trans ?_
    have hpow_split :
        (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * |t|) ^ (2 * k + 1) =
          (2 * (5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) * (maxOpNorm H * |t|) ^ (2 * k + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow_split]
    have hdiv :
        2 * ((2 * (5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) * (maxOpNorm H * |t|) ^ (2 * k + 1) *
          (L : ℝ) ^ (2 * k) / ((Nat.factorial (2 * k - 1) : ℝ) * (r : ℝ) ^ (2 * k))) *
          Real.exp (2 * (5 : ℝ) ^ (k - 1)) =
        (4 * (2 * (5 : ℝ) ^ (k - 1)) ^ (2 * k + 1) * Real.exp (2 * (5 : ℝ) ^ (k - 1)) /
          (Nat.factorial (2 * k - 1) : ℝ) *
          ((maxOpNorm H * |t|) ^ (2 * k + 1) * (L : ℝ) ^ (2 * k))) / (2 * (r : ℝ) ^ (2 * k)) := by
      ring
    rw [hdiv, div_le_iff₀ (by positivity)]
    linarith
  linarith

omit [Fintype d] [DecidableEq d] in
/-- Algebraic exponent identity for the first branch of Eq. (642)–(643):
`(t L)^((4k+2)/(4k+1)) / ε^(1/(4k+1)) = (t L) * (t L / ε)^(1/(4k+1))`. -/
theorem rand_segments_branch1_eq {k : ℕ} {t L ε : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hε : 0 < ε) :
    (t * L) ^ (((4 * k + 2 : ℝ) / (4 * k + 1 : ℝ))) / ε ^ ((1 : ℝ) / (4 * k + 1 : ℝ)) =
      (t * L) * (t * L / ε) ^ ((1 : ℝ) / (4 * k + 1 : ℝ)) := by
  have htL : 0 ≤ t * L := mul_nonneg ht hL
  have h4k1 : (4 * k + 1 : ℝ) ≠ 0 := by positivity
  have hexp : (4 * k + 2 : ℝ) / (4 * k + 1 : ℝ) = 1 + (1 : ℝ) / (4 * k + 1 : ℝ) := by
    field_simp; ring
  rw [hexp, Real.div_rpow htL hε.le, ← mul_div_assoc]
  congr 1
  by_cases h0 : t * L = 0
  · rw [h0, zero_mul, Real.zero_rpow (by positivity)]
  · rw [Real.rpow_add (lt_of_le_of_ne htL (Ne.symm h0)), Real.rpow_one]

omit [Fintype d] [DecidableEq d] in
/-- Algebraic exponent identity for the second branch of Eq. (642)–(643):
`t^((2k+1)/(2k)) * L / ε^(1/(2k)) = (t L) * (t / ε)^(1/(2k))`. -/
theorem rand_segments_branch2_eq {k : ℕ} (hk : 1 ≤ k) {t L ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) :
    t ^ (((2 * k + 1 : ℝ) / (2 * k : ℝ))) * L / ε ^ ((1 : ℝ) / (2 * k : ℝ)) =
      (t * L) * (t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) := by
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp : (2 * k + 1 : ℝ) / (2 * k : ℝ) = 1 + (1 : ℝ) / (2 * k : ℝ) := by
    field_simp
  rw [hexp, Real.div_rpow ht hε.le]
  by_cases h0 : t = 0
  · rw [h0, zero_mul, zero_mul, Real.zero_rpow (by positivity), zero_mul, zero_div]
  · rw [Real.rpow_add (lt_of_le_of_ne ht (Ne.symm h0)), Real.rpow_one]
    ring

omit [Fintype d] [DecidableEq d] in
/-- Exact crossover characterization between randomized and commutator product-formula complexity
(Section 5, Eq. (699)–(702)): for `k ≥ 1` and `t, ε, L > 0`,
`(t / ε)^(1/(2k)) ≤ (t L / ε)^(1/(2k+1))` holds if and only if `t / ε ≤ L^(2k)`. -/
theorem complexity_crossover_iff {k : ℕ} (hk : 1 ≤ k) {t L ε : ℝ}
    (ht : 0 < t) (hL : 0 < L) (hε : 0 < ε) :
    (t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤ (t * L / ε) ^ ((1 : ℝ) / (2 * k + 1 : ℝ)) ↔
      t / ε ≤ L ^ (2 * k) := by
  have hx : 0 < t / ε := div_pos ht hε
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hprod_pos : (0 : ℝ) < (2 * k : ℝ) * (2 * k + 1 : ℝ) := mul_pos h2k_pos h2k1_pos
  have hL_eq : t * L / ε = (t / ε) * L := by ring
  rw [hL_eq]
  have hiff_rpow :
      (t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤ ((t / ε) * L) ^ ((1 : ℝ) / (2 * k + 1 : ℝ)) ↔
        ((t / ε) ^ ((1 : ℝ) / (2 * k : ℝ))) ^ ((2 * k : ℝ) * (2 * k + 1 : ℝ)) ≤
          (((t / ε) * L) ^ ((1 : ℝ) / (2 * k + 1 : ℝ))) ^ ((2 * k : ℝ) * (2 * k + 1 : ℝ)) := by
    constructor
    · intro h
      exact Real.rpow_le_rpow (by positivity) h hprod_pos.le
    · intro h
      set a := (t / ε) ^ ((1 : ℝ) / (2 * k : ℝ))
      set b := ((t / ε) * L) ^ ((1 : ℝ) / (2 * k + 1 : ℝ))
      have ha0 : 0 ≤ a := by positivity
      have hb0 : 0 ≤ b := by positivity
      have hback := Real.rpow_le_rpow (by positivity) h (inv_nonneg.mpr hprod_pos.le)
      rw [← Real.rpow_mul ha0, ← Real.rpow_mul hb0, mul_inv_cancel₀ hprod_pos.ne',
        Real.rpow_one, Real.rpow_one] at hback
      exact hback
  rw [hiff_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_mul (mul_nonneg hx.le hL.le)]
  have he1 : (1 : ℝ) / (2 * k : ℝ) * ((2 * k : ℝ) * (2 * k + 1 : ℝ)) = ((2 * k + 1 : ℕ) : ℝ) := by
    field_simp; push_cast; ring
  have he2 : (1 : ℝ) / (2 * k + 1 : ℝ) * ((2 * k : ℝ) * (2 * k + 1 : ℝ)) = ((2 * k : ℕ) : ℝ) := by
    field_simp; push_cast; ring
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, mul_pow, pow_succ]
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using h) (pow_pos hx (2 * k))
  · intro h
    have := mul_le_mul_of_nonneg_left h (pow_nonneg hx.le (2 * k))
    linarith

omit [Fintype d] [DecidableEq d] in
/-- Strict exponent improvement of the randomized bound over both the commutator bound
(`1/(4k+1) < 1/(2k+1)`) and the deterministic bound (`1/(2k+1) < 1/(2k)`) for `k ≥ 1` and `x > 1`
(Section 5, lines 674 & 702). -/
theorem randomized_strictly_improves_exponent {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 < x) :
    x ^ ((1 : ℝ) / (4 * k + 1 : ℝ)) < x ^ ((1 : ℝ) / (2 * k + 1 : ℝ)) ∧
      x ^ ((1 : ℝ) / (2 * k + 1 : ℝ)) < x ^ ((1 : ℝ) / (2 * k : ℝ)) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  constructor
  · exact Real.rpow_lt_rpow_of_exponent_lt hx
      (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  · exact Real.rpow_lt_rpow_of_exponent_lt hx
      (one_div_lt_one_div_of_lt (by linarith) (by linarith))

end ComplexityComparisons

/-! ### Non-degenerate joint-hypothesis witnesses on non-commuting Pauli matrices -/

section NonVacuityWitnesses

/-- The `2 × 2` Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The `2 × 2` Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The two-term non-commuting Pauli Hamiltonian `H₀ = X`, `H₁ = Z`. -/
def pauliPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]

/-- `pauliX` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- `pauliZ` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- Every summand of `pauliPair` is Hermitian. -/
theorem pauliPair_isHermitian (j : Fin 2) : (pauliPair j).IsHermitian := by
  fin_cases j
  · exact pauliX_isHermitian
  · exact pauliZ_isHermitian

/-- `pauliX` and `pauliZ` do not commute (`X Z ≠ Z X`), witnessing genuine non-commutativity. -/
theorem pauliX_mul_pauliZ_ne : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- `pauliX` is unitary. -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliZ` is unitary. -/
theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete non-vacuity witness for **Lemma 1 (`mixing_lemma`)** on `pauliX` and `pauliZ`. -/
theorem nonvacuity_witness_mixing_lemma :
    diamondNorm ((∑ j : Fin 2, (((2 : ℝ)⁻¹ : ℝ) : ℂ) • unitaryChannel (pauliPair j)) -
        unitaryChannel (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤
      (2 : ℝ) ^ 2 + 2 * 2 := by
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simp)
  have ha : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ‖pauliPair j - (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
    intro j _
    have hj : ‖pauliPair j‖ ≤ 1 := by
      fin_cases j
      · exact l2_opNorm_unitary_le_one pauliX_mem_unitaryGroup
      · exact l2_opNorm_unitary_le_one pauliZ_mem_unitaryGroup
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one hV
    exact (norm_sub_le _ _).trans (by linarith)
  have hb :
      ‖(∑ j ∈ (Finset.univ : Finset (Fin 2)), (((2 : ℝ)⁻¹ : ℝ) : ℂ) • pauliPair j) -
          (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
    have havg :
        ‖∑ j ∈ (Finset.univ : Finset (Fin 2)), (((2 : ℝ)⁻¹ : ℝ) : ℂ) • pauliPair j‖ ≤ 1 := by
      calc
        ‖∑ j ∈ (Finset.univ : Finset (Fin 2)), (((2 : ℝ)⁻¹ : ℝ) : ℂ) • pauliPair j‖
            ≤ ∑ j ∈ (Finset.univ : Finset (Fin 2)),
                ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • pauliPair j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 2)), (2 : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
              have hj : ‖pauliPair j‖ ≤ 1 := by
                fin_cases j
                · exact l2_opNorm_unitary_le_one pauliX_mem_unitaryGroup
                · exact l2_opNorm_unitary_le_one pauliZ_mem_unitaryGroup
              nlinarith
        _ = 1 := by norm_num [Fin.sum_univ_two]
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one hV
    exact (norm_sub_le _ _).trans (by linarith)
  exact mixing_lemma hV (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_two]) ha hb

/-- Concrete non-vacuity witness for **Theorem 1 (`randomized_first_order_error_bound`)** on the
non-commuting Pauli Hamiltonian `H = X + Z` with `t = 1` and `r = 10`. -/
theorem nonvacuity_witness_first_order :
    diamondNorm (unitaryChannel (idealEvolution pauliPair (-Complex.I * ((1 : ℝ) : ℂ))) -
        ((2 : ℂ) ^ 10)⁻¹ •
          ((unitaryChannel (firstOrderFormula pauliPair
              (-Complex.I * ((1 : ℝ) : ℂ) / ((10 : ℕ) : ℂ))) +
            unitaryChannel (firstOrderRevFormula pauliPair
              (-Complex.I * ((1 : ℝ) : ℂ) / ((10 : ℕ) : ℂ)))) ^ 10)) ≤
      (maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ)) ^ 4 / ((10 : ℕ) : ℝ) ^ 3 *
        Real.exp (2 * (maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) +
      2 * (maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ)) ^ 3 / (3 * ((10 : ℕ) : ℝ) ^ 2) *
        Real.exp (maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) :=
  randomized_first_order_error_bound (L := 2) (r := 10) (by omega) pauliPair_isHermitian 1

/-- Concrete non-vacuity witness for **Theorem 2 (`randomized_higher_order_error_bound`)** on the
non-commuting Pauli Hamiltonian `H = X + Z` with `k = 2` (fourth-order Suzuki), `r = 10`,
`t = 1`. -/
theorem nonvacuity_witness_higher_order :
    diamondNorm (unitaryChannel (idealEvolution pauliPair (-Complex.I * ((1 : ℝ) : ℂ))) -
        (((Nat.factorial 2 : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin 2),
          unitaryChannel (permutedSuzuki 2 σ pauliPair
            (-Complex.I * ((1 : ℝ) : ℂ) / ((10 : ℕ) : ℂ)))) ^ 10)) ≤
      4 * ((2 * (5 : ℝ) ^ (2 - 1) * maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ)) ^
            (4 * 2 + 2) /
          (((Nat.factorial (2 * 2 + 1) : ℝ) ^ 2) * ((10 : ℕ) : ℝ) ^ (4 * 2 + 1))) *
        Real.exp (4 * (5 : ℝ) ^ (2 - 1) *
          (maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) +
      2 * ((2 * (5 : ℝ) ^ (2 - 1) * maxOpNorm pauliPair * |(1 : ℝ)|) ^ (2 * 2 + 1) *
          ((2 : ℕ) : ℝ) ^ (2 * 2) /
          ((Nat.factorial (2 * 2 - 1) : ℝ) * ((10 : ℕ) : ℝ) ^ (2 * 2))) *
        Real.exp (2 * (5 : ℝ) ^ (2 - 1) *
          (maxOpNorm pauliPair * |(1 : ℝ)| * ((2 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) :=
  randomized_higher_order_error_bound (L := 2) (k := 2) (r := 10)
    (by omega) (by omega) pauliPair_isHermitian 1

end NonVacuityWitnesses

end Papers.arxiv_1805_08385
