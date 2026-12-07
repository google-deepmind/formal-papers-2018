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

public import Papers.arxiv_1811_06510.Hypercube

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Source Discrepancy Counterexamples

This module constructs compiling Lean 4 counterexamples on genuine intended-domain carriers for the
three statement/proof discrepancies identified in `main.tex` (`arXiv:1811.06510v4`, `CC BY 4.0`):

1. **Theorem 3 inequality direction (`thm_tech_literal_counterexample`, line 608)**:
   the compiled statement writes strict `>` instead of `≤`. For `β = 1 / 2`, `δ = 1 / 4`, `n = 4`,
   `B ⊆ pmOneFinset 4` of exact cardinality `4 = 2^{β n}`, and both `θ = 0` and `θ = 1 / 4`,
   every `c > 0` fails the literal `>` claim on all `16 > 8 = 2^{n(1 - β + δ)}` directions.
2. **Appendix A Claim 9 derivative and minimizer (`clm_minPhi_proof_deriv_counterexample`,
   `clm_minPhi_proof_min_counterexample`, lines 2215–2224)**: line 2221 omits `-ν` when bounding
   `1 - ξ^{1+ν} - (1+ν)(1-ξ)`, and lines 2215–2224 assert `∂Φ/∂p > 0` and that `Φ` is minimized
   at `p = κ`. With `κ = 1 / 4` (satisfying `4^κ > exp(κ + κ^2)`), we exhibit `∂Φ/∂p < 0` at
   `(ξ, p, ν) = (1/2, 3/4, 1)` and `Φ(1/4, 3/4, 1/2) < Φ(1/4, 1/4, 1/2)`.
3. **Lemma 5 proof encoding set `S` (`lemma_encoding1_proof_S_counterexample`,
   lines 820, 825–826, 828–830)**: with the compiled definition `S = {j : γ_j(y) < κ}` (contra
   the decoding step on lines 836–839 requiring `condProb Y j y < κ`), a concrete `n = 24`,
   `β = 23 / 24`, `λ = 23 / 72` subset `B` of exact size `2^{23} = 2^{β n}` contains `y₀` with
   `|J(y₀)| = 0 ≤ n(β - 3λ)` and `|S| = 24`, violating both `|S| ≤ n / log₂(1 / κ)` and
   `κ^{|S|} ≥ 2^{-n}`.

## Main declarations

* `Papers.arxiv_1811_06510.thm_tech_literal_counterexample`:
  disproof of the literal `>` direction in Theorem 3 (line 608).
* `Papers.arxiv_1811_06510.clm_minPhi_proof_deriv_counterexample`:
  disproof of the omitted `-ν` step and `∂Φ/∂p > 0` in Appendix A (lines 2218–2223).
* `Papers.arxiv_1811_06510.clm_minPhi_proof_min_counterexample`:
  disproof of the `p = κ` minimizer claim in Appendix A (lines 2215–2224).
* `Papers.arxiv_1811_06510.lemma_encoding1_proof_S_counterexample`:
  disproof of lines 820 and 825–830 for `S = {j : γ_j(y) < κ}` in Lemma 5.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Theorem 3 (line 608): `thm_tech_literal_counterexample`.
  * Lemma 5 proof (lines 820, 825–830): `lemma_encoding1_proof_S_counterexample`.
  * Appendix A Proof of Claim 9 (lines 2215–2224): `clm_minPhi_proof_deriv_counterexample`,
    `clm_minPhi_proof_min_counterexample`.
-/

@[expose] public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_1811_06510

section ThmTechDiscrepancy

/-- Counterexample to the literal `>` inequality in Theorem 3 (`main.tex` line 608):
for `β = 1 / 2`, `δ = 1 / 4`, `n = 4`, there exists `B ⊆ pmOneFinset 4` of exact cardinality
`B.card = 4 = 2 ^ (β * 4)` such that for every `c > 0` and both `θ = 0` and `θ = 1 / 4`, all `16`
directions in `pmOneFinset 4` fail the literal `>` inequality, exceeding `2^{4(1 - β + δ)} = 8`. -/
theorem thm_tech_literal_counterexample :
    ∃ (β δ : ℝ) (n : ℕ) (B : Finset (Fin n → ℤ)),
      0 < β ∧ 0 < δ ∧ B ⊆ pmOneFinset n ∧ (B.card : ℝ) = (2 : ℝ) ^ (β * (n : ℝ)) ∧
      ∀ θ ∈ ({(0 : ℝ), 1 / 4} : Set ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ c : ℝ, 0 < c →
          (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) <
            (((pmOneFinset n).filter fun x ↦
              ¬ (2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
                ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
                  ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖)).card : ℝ) := by
  classical
  let B : Finset (Fin 4 → ℤ) := (pmOneFinset 4).filter fun y ↦ y 0 = 1 ∧ y 1 = 1
  have hBsub : B ⊆ pmOneFinset 4 := Finset.filter_subset _ _
  have hBcard : B.card = 4 := by
    have hbij : B.card = (pmOneFinset 2).card := by
      refine (Finset.card_bij (fun z _ ↦ Fin.cons (1 : ℤ) (Fin.cons (1 : ℤ) z)) ?_ ?_ ?_).symm
      · intro z hz
        rw [mem_pmOneFinset_iff] at hz
        rw [Finset.mem_filter, mem_pmOneFinset_iff]
        refine ⟨fun i ↦ Fin.cases (Or.inl rfl) (Fin.cases (Or.inl rfl) hz) i, rfl, rfl⟩
      · intro z₁ _ z₂ _ hz
        ext i
        simpa using congrFun hz i.succ.succ
      · intro y hy
        rw [Finset.mem_filter, mem_pmOneFinset_iff] at hy
        refine ⟨Fin.tail (Fin.tail y), mem_pmOneFinset_iff.mpr fun j ↦ hy.1 j.succ.succ, ?_⟩
        ext i
        refine Fin.cases hy.2.1.symm (Fin.cases hy.2.2.symm (fun _ ↦ rfl)) i
    rw [hbij, card_pmOneFinset]
    norm_num
  have hBpow : (B.card : ℝ) = (2 : ℝ) ^ ((1 / 2 : ℝ) * ((4 : ℕ) : ℝ)) := by
    rw [hBcard]
    norm_num
  refine ⟨1 / 2, 1 / 4, 4, B, by norm_num, by norm_num, hBsub, hBpow, fun θ hθ ↦ ?_⟩
  have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Set.mem_insert_iff.mp hθ with rfl | hq
    · norm_num
    · rw [Set.mem_singleton_iff.mp hq]
      norm_num
  refine ⟨hθ_Icc, fun c _ ↦ ?_⟩
  have hsin0 : Real.sin (4 * Real.pi * θ) = 0 := by
    rcases Set.mem_insert_iff.mp hθ with rfl | hq
    · simp
    · rw [Set.mem_singleton_iff.mp hq, show 4 * Real.pi * (1 / 4 : ℝ) = Real.pi by ring,
        Real.sin_pi]
  have hfilt_all : (pmOneFinset 4).filter (fun x ↦
      ¬ (2 * Real.exp (-c * (4 : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖)) = pmOneFinset 4 := by
    refine Finset.filter_eq_self.mpr fun x _ ↦ ?_
    rw [hsin0, sq, mul_zero, mul_zero, Real.exp_zero, mul_one, not_lt]
    have hnorm_le1 :
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ ≤ 1 := by
      have hBpos : (0 : ℝ) < B.card := by rw [hBcard]; norm_num
      rw [norm_div, Complex.norm_natCast, div_le_one hBpos]
      calc
        ‖∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))‖
          ≤ ∑ y ∈ B, ‖Complex.exp (2 * Real.pi * Complex.I * θ *
              ((dotProduct x y : ℤ) : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _y ∈ B, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have harg : 2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ) =
                ((2 * Real.pi * θ * ((dotProduct x y : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
        _ = B.card := by simp
    linarith
  simp only [Nat.cast_ofNat]
  rw [hfilt_all, card_pmOneFinset]
  norm_num

end ThmTechDiscrepancy

section AppendixAMinPhiDiscrepancies

/-- Objective `Φ(ξ, p, ν) = (p + (1 - p) ξ^{1 + ν}) - (p + (1 - p) ξ)^{1 + ν}` from
Appendix A (`main.tex` line 2208). -/
noncomputable def phiExpr (ξ p ν : ℝ) : ℝ :=
  (p + (1 - p) * ξ ^ (1 + ν)) - (p + (1 - p) * ξ) ^ (1 + ν)

private lemma four_rpow_quarter_gt_exp :
    Real.exp (1 / 4 + (1 / 4 : ℝ) ^ 2) < (4 : ℝ) ^ (1 / 4 : ℝ) := by
  have hexp : Real.exp (5 / 16 : ℝ) ≤ 1419 / 1024 := by
    have hb := Real.exp_bound' (x := 5 / 16) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
    norm_num at hb
    linarith
  have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have hsqrt : (1419 / 1024 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h516 : (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2 = 5 / 16 := by norm_num
  rw [h516, h4]
  exact hexp.trans_lt hsqrt

/-- Disproof of Appendix A lines 2218–2223 (`main.tex`): at `κ = 1 / 4` (satisfying line 2196's
`4^κ > exp(κ + κ^2)`), `ξ = 1 / 2 ∈ (0, 1 / 2]`, `p = 3 / 4 ∈ [κ, 1 - κ]`, and `ν = 1 ∈ (0, 1]`,
both the omitted `-ν` bound `1 - ξ^{1+ν} - (1+ν)(1-ξ) ≥ ξ(1 + ν - ξ^ν)` (line 2221) and the
monotonicity conclusion `∂Φ/∂p > 0` fail. -/
theorem clm_minPhi_proof_deriv_counterexample :
    let κ : ℝ := 1 / 4
    let ξ : ℝ := 1 / 2
    let p : ℝ := 3 / 4
    let ν : ℝ := 1
    Real.exp (κ + κ ^ 2) < (4 : ℝ) ^ κ ∧
      ξ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ p ∈ Set.Icc κ (1 - κ) ∧ ν ∈ Set.Ioc (0 : ℝ) 1 ∧
      1 - ξ ^ (1 + ν) - (1 + ν) * (1 - ξ) < ξ * (1 + ν - ξ ^ ν) ∧
      ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ phiExpr ξ t ν) d p ∧ d < 0 := by
  refine ⟨four_rpow_quarter_gt_exp, by norm_num, by norm_num, by norm_num, by norm_num, -1 / 8, ?_,
    by norm_num⟩
  have heq : (fun t : ℝ ↦ phiExpr (1 / 2) t 1) = fun t : ℝ ↦ (t - t ^ 2) / 4 := by
    ext t
    dsimp [phiExpr]
    norm_num
    ring
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2) / 4) ((1 - 2 * (3 / 4 : ℝ)) / 4) (3 / 4) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 (3 / 4 : ℝ) := hasDerivAt_id (3 / 4)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (3 / 4 : ℝ) ^ 1) (3 / 4 : ℝ) := by
      simpa using hasDerivAt_pow 2 (3 / 4 : ℝ)
    simpa [pow_one] using (h1.sub h2).div_const 4
  convert hd using 1
  norm_num

/-- Disproof of the `p = κ` minimizer claim in Appendix A lines 2215–2224 (`main.tex`): at
`κ = 1 / 4` (satisfying `4^κ > exp(κ + κ^2)`), `ξ = 1 / 4 ∈ (0, 1 / 2]`, `p = 1 - κ = 3 / 4`,
and `ν = 1 / 2 ∈ (0, 1]`, we have `Φ(ξ, 1 - κ, ν) < Φ(ξ, κ, ν)`. -/
theorem clm_minPhi_proof_min_counterexample :
    let κ : ℝ := 1 / 4
    let ξ : ℝ := 1 / 4
    let p : ℝ := 1 - κ
    let ν : ℝ := 1 / 2
    Real.exp (κ + κ ^ 2) < (4 : ℝ) ^ κ ∧
      ξ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ p ∈ Set.Icc κ (1 - κ) ∧ ν ∈ Set.Ioc (0 : ℝ) 1 ∧
      phiExpr ξ p ν < phiExpr ξ κ ν := by
  refine ⟨four_rpow_quarter_gt_exp, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp [phiExpr]
  have h14_32 : (1 / 4 : ℝ) ^ (1 + (1 / 2 : ℝ)) = 1 / 8 := by
    rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h7_32 : ((1 / 4 : ℝ) + (1 - 1 / 4) * (1 / 4)) ^ (1 + (1 / 2 : ℝ)) =
      7 * Real.sqrt 7 / 64 := by
    rw [show (1 / 4 : ℝ) + (1 - 1 / 4) * (1 / 4) = 7 / 16 by norm_num,
      show (1 + 1 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num),
      show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have h13_32 : ((1 - 1 / 4 : ℝ) + (1 - (1 - 1 / 4)) * (1 / 4)) ^ (1 + (1 / 2 : ℝ)) =
      13 * Real.sqrt 13 / 64 := by
    rw [show (1 - 1 / 4 : ℝ) + (1 - (1 - 1 / 4)) * (1 / 4) = 13 / 16 by norm_num,
      show (1 + 1 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num),
      show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [h14_32, h7_32, h13_32]
  have hs7 : Real.sqrt 7 < 53 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs13 : (721 / 200 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end AppendixAMinPhiDiscrepancies

section Encoding1ProofStepDiscrepancy

private noncomputable def encoding1HalfSet (n : ℕ) (hn : 0 < n) : Finset (Fin n → ℤ) :=
  (pmOneFinset n).filter fun y ↦ y ⟨0, hn⟩ = 1

private noncomputable def encoding1BadSet (n : ℕ) (hn : 0 < n) : Finset (Fin n → ℤ) :=
  insert (fun _ ↦ (-1 : ℤ)) ((encoding1HalfSet n hn).erase (fun _ ↦ (1 : ℤ)))

private lemma encoding1HalfSet_card (n : ℕ) (hn : 0 < n) :
    (encoding1HalfSet n hn).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hbij : (encoding1HalfSet (m + 1) hn).card = (pmOneFinset m).card := by
    refine (Finset.card_bij (fun z _ ↦ Fin.cons (1 : ℤ) z) ?_ ?_ ?_).symm
    · intro z hz
      rw [mem_pmOneFinset_iff] at hz
      rw [encoding1HalfSet, Finset.mem_filter, mem_pmOneFinset_iff]
      exact ⟨fun i ↦ Fin.cases (Or.inl rfl) hz i, rfl⟩
    · intro z₁ _ z₂ _ hz
      ext i
      simpa using congrFun hz i.succ
    · intro y hy
      rw [encoding1HalfSet, Finset.mem_filter, mem_pmOneFinset_iff] at hy
      refine ⟨Fin.tail y, mem_pmOneFinset_iff.mpr fun j ↦ hy.1 j.succ, ?_⟩
      ext i
      exact Fin.cases hy.2.symm (fun _ ↦ rfl) i
  rw [hbij, card_pmOneFinset, Nat.succ_sub_one]

private lemma ones_mem_encoding1HalfSet (n : ℕ) (hn : 0 < n) :
    (fun _ : Fin n ↦ (1 : ℤ)) ∈ encoding1HalfSet n hn := by
  rw [encoding1HalfSet, Finset.mem_filter, mem_pmOneFinset_iff]
  exact ⟨fun _ ↦ Or.inl rfl, rfl⟩

private lemma encoding1BadSet_card (n : ℕ) (hn : 0 < n) :
    (encoding1BadSet n hn).card = 2 ^ (n - 1) := by
  have hneg_not : (fun _ : Fin n ↦ (-1 : ℤ)) ∉
      (encoding1HalfSet n hn).erase (fun _ ↦ (1 : ℤ)) := by
    intro h
    have h0 : (-1 : ℤ) = 1 :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
    omega
  rw [encoding1BadSet, Finset.card_insert_of_notMem hneg_not,
    Finset.card_erase_of_mem (ones_mem_encoding1HalfSet n hn), encoding1HalfSet_card]
  have hpos : 0 < 2 ^ (n - 1) := pow_pos (by decide) (n - 1)
  omega

private lemma negOnes_mem_encoding1BadSet (n : ℕ) (hn : 0 < n) :
    (fun _ : Fin n ↦ (-1 : ℤ)) ∈ encoding1BadSet n hn :=
  Finset.mem_insert_self _ _

private lemma encoding1BadSet_nonempty (n : ℕ) (hn : 0 < n) :
    (encoding1BadSet n hn).Nonempty :=
  ⟨_, negOnes_mem_encoding1BadSet n hn⟩

private lemma encoding1BadSet_subset (n : ℕ) (hn : 0 < n) :
    encoding1BadSet n hn ⊆ pmOneFinset n := by
  intro z hz
  rw [encoding1BadSet, Finset.mem_insert] at hz
  rcases hz with rfl | hz1
  · rw [mem_pmOneFinset_iff]
    intro _
    exact Or.inr rfl
  · exact Finset.filter_subset _ _ (Finset.mem_of_mem_erase hz1)

private lemma mem_encoding1BadSet_zero_eq {n : ℕ} {hn : 0 < n} {z : Fin n → ℤ}
    (hz : z ∈ encoding1BadSet n hn) : z = (fun _ ↦ -1) ∨ z ⟨0, hn⟩ = 1 := by
  rw [encoding1BadSet, Finset.mem_insert] at hz
  rcases hz with rfl | hz1
  · exact Or.inl rfl
  · right
    rw [encoding1HalfSet] at hz1
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz1)).2

private lemma encoding1BadSet_condMinProb_zero (n : ℕ) (hn : 0 < n) :
    condMinProb (uniformFinsetPMF (encoding1BadSet n hn) (encoding1BadSet_nonempty n hn))
        ⟨0, hn⟩ (fun _ ↦ -1) ≤
      (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) := by
  let B := encoding1BadSet n hn
  let hBne := encoding1BadSet_nonempty n hn
  let Y := uniformFinsetPMF B hBne
  let y₀ : Fin n → ℤ := fun _ ↦ -1
  have hmass0 : prefixMass Y ⟨0, hn⟩ y₀ = 1 := by
    rw [prefixMass_eq_sum]
    have hfilt : (pmOneFinset n).filter
        (fun z ↦ ∀ i : Fin n, i < ⟨0, hn⟩ → z i = y₀ i) = pmOneFinset n := by
      ext z
      simp [Fin.lt_def]
    rw [hfilt]
    exact sum_pmOneFinset_toReal_eq_one
      (uniformFinsetPMF_support_subset hBne (encoding1BadSet_subset n hn))
  have hbr_m1 : prefixBranchMass Y ⟨0, hn⟩ y₀ (-1) = (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) := by
    rw [prefixBranchMass_def]
    have hfilt_eq : (pmOneFinset n).filter
        (fun z ↦ (∀ i : Fin n, i < ⟨0, hn⟩ → z i = y₀ i) ∧ z ⟨0, hn⟩ = -1) =
        ((pmOneFinset n).filter fun z ↦ z ⟨0, hn⟩ = -1) := by
      ext z
      simp [Fin.lt_def]
    have hsum_eq : ∑ z ∈ (pmOneFinset n).filter (fun z ↦ z ⟨0, hn⟩ = -1), (Y z).toReal =
        (Y y₀).toReal := by
      refine Finset.sum_eq_single y₀ (fun z hz hzne ↦ ?_) (fun hnot ↦ ?_)
      · have hz0 : z ⟨0, hn⟩ = -1 := (Finset.mem_filter.mp hz).2
        rw [uniformFinsetPMF_toReal hBne z]
        have hzB : z ∉ B := by
          intro hmem
          rcases mem_encoding1BadSet_zero_eq hmem with rfl | hz1
          · exact hzne rfl
          · omega
        exact by split_ifs with h <;> [exact absurd h hzB; rfl]
      · exfalso
        apply hnot
        rw [Finset.mem_filter, mem_pmOneFinset_iff]
        exact ⟨fun _ ↦ Or.inr rfl, rfl⟩
    rw [hfilt_eq, hsum_eq, uniformFinsetPMF_toReal hBne y₀,
      show (if y₀ ∈ B then (B.card : ℝ)⁻¹ else 0) = (B.card : ℝ)⁻¹ from
        by split_ifs with h <;> [rfl; exact absurd (negOnes_mem_encoding1BadSet n hn) h],
      encoding1BadSet_card n hn, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    push_cast
    rfl
  rw [condMinProb_def, hmass0, div_one, div_one]
  exact (min_le_right _ _).trans_eq hbr_m1

private lemma encoding1BadSet_condMinProb_pos (n : ℕ) (hn : 0 < n) (j : Fin n)
    (hj : ⟨0, hn⟩ < j) :
    condMinProb (uniformFinsetPMF (encoding1BadSet n hn) (encoding1BadSet_nonempty n hn))
      j (fun _ ↦ -1) = 0 := by
  let B := encoding1BadSet n hn
  let hBne := encoding1BadSet_nonempty n hn
  let Y := uniformFinsetPMF B hBne
  let y₀ : Fin n → ℤ := fun _ ↦ -1
  have hbr1 : prefixBranchMass Y j y₀ 1 = 0 := by
    rw [prefixBranchMass_def]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [Finset.mem_filter] at hz
    have hz0 : z ⟨0, hn⟩ = -1 := hz.2.1 ⟨0, hn⟩ hj
    rw [uniformFinsetPMF_toReal hBne z]
    have hzB : z ∉ B := by
      intro hmem
      rcases mem_encoding1BadSet_zero_eq hmem with rfl | hz1
      · have : y₀ j = 1 := hz.2.2
        have : (-1 : ℤ) = 1 := this
        omega
      · omega
    exact by split_ifs with h <;> [exact absurd h hzB; rfl]
  rw [condMinProb_def, hbr1, zero_div]
  exact min_eq_left (div_nonneg (prefixBranchMass_nonneg Y j y₀ (-1))
    (prefixMass_nonneg Y j y₀))

private lemma encoding1_counterexample_witness (n : ℕ) (hn : 0 < n) {κ : ℝ} (hκ0 : 0 < κ)
    (h2n : (2 : ℝ) ^ (-((n - 1 : ℕ) : ℝ)) < κ) :
    ∃ (B : Finset (Fin n → ℤ)) (hBne : B.Nonempty),
      B ⊆ pmOneFinset n ∧ B.card = 2 ^ (n - 1) ∧
      ∃ y₀ ∈ B,
        goodJ (uniformFinsetPMF B hBne) κ y₀ = ∅ ∧
        Finset.univ.filter (fun j : Fin n ↦
          condMinProb (uniformFinsetPMF B hBne) j y₀ < κ) = Finset.univ := by
  classical
  refine ⟨encoding1BadSet n hn, encoding1BadSet_nonempty n hn, encoding1BadSet_subset n hn,
    encoding1BadSet_card n hn, fun _ ↦ -1, negOnes_mem_encoding1BadSet n hn, ?_⟩
  have hcond_all : ∀ j : Fin n,
      condMinProb (uniformFinsetPMF (encoding1BadSet n hn) (encoding1BadSet_nonempty n hn))
        j (fun _ ↦ -1) < κ := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have h0 : (⟨0, hn⟩ : Fin n) = j := Fin.ext hj0.symm
      rw [← h0]
      exact (encoding1BadSet_condMinProb_zero n hn).trans_lt h2n
    · rw [encoding1BadSet_condMinProb_pos n hn j hjpos]
      exact hκ0
  refine ⟨?_, Finset.filter_eq_self.mpr fun j _ ↦ hcond_all j⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_goodJ_iff] at hj
  exact absurd hj (not_le.mpr (hcond_all j))

/-- Counterexample to the proof step `S = {j : γ_j(y) < κ}` in Lemma 5 (`main.tex`
lines 820 and 825–830): for `n = 24`, `β = 23 / 24`, `λ = 23 / 72` (`1 / n < λ ≤ 1`,
`3 λ = β`), and any `0 < κ < 1 / 2` solving `(1)` (`H₂(1 / log₂(1 / κ)) = λ`), there exist
`B ⊆ pmOneFinset 24` of exact cardinality `2^{β n} = 2^{23}` and `y₀ ∈ B` with
`|goodJ Y κ y₀| = 0 ≤ n(β - 3λ)`, yet `S = {j : condMinProb Y j y₀ < κ}` has `S.card = 24`,
violating both `|S| ≤ n / log₂(1 / κ)` (line 820) and `κ^{|S|} ≥ 2^{-n}` (line 830). -/
theorem lemma_encoding1_proof_S_counterexample :
    ∃ (n : ℕ) (β lam κ : ℝ) (B : Finset (Fin n → ℤ)) (hBne : B.Nonempty),
      1 / (n : ℝ) < lam ∧ lam ≤ 1 ∧ 3 * lam ≤ β ∧
      0 < κ ∧ κ < 1 / 2 ∧ 1 / Real.logb 2 (1 / κ) ≤ 1 / 2 ∧
      InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam ∧
      B ⊆ pmOneFinset n ∧ (B.card : ℝ) = (2 : ℝ) ^ (β * (n : ℝ)) ∧
      ∃ y₀ ∈ B,
        ((goodJ (uniformFinsetPMF B hBne) κ y₀).card : ℝ) ≤ (n : ℝ) * (β - 3 * lam) ∧
        let S := Finset.univ.filter fun j : Fin n ↦
          condMinProb (uniformFinsetPMF B hBne) j y₀ < κ
        (n : ℝ) / Real.logb 2 (1 / κ) < (S.card : ℝ) ∧
        κ ^ S.card < (2 : ℝ) ^ (-(n : ℝ)) := by
  classical
  let lam : ℝ := 23 / 72
  let β : ℝ := 23 / 24
  obtain ⟨κ, _, hκ0, hκ4, hκ_half, _, _, _, hp1, hHκ, _⟩ :=
    exists_kappa_tau_of_lambda (lam := lam) (by norm_num [lam]) (by norm_num [lam])
  let p : ℝ := 1 / Real.logb 2 (1 / κ)
  have hp_pos : 0 < p := by
    have hinv : 1 < 1 / κ := (one_lt_div hκ0).mpr (by linarith)
    have hlogκ_pos : 0 < Real.logb 2 (1 / κ) := Real.logb_pos (by norm_num) hinv
    exact div_pos one_pos hlogκ_pos
  have hp_gt : (1 / 22 : ℝ) < p := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : 2 / 3 < Real.log 2 := by
      have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
        have hb := Real.exp_bound' (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num) (n := 4)
          (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero] at hb
        norm_num at hb
        linarith
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hbin22 : InformationTheory.binEntropyBase2 (1 / 22) < lam := by
      rw [InformationTheory.binEntropyBase2_def,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog_def]
      have h22 : -(1 / 22 : ℝ) * Real.log (1 / 22) + -(1 - 1 / 22) * Real.log (1 - 1 / 22) =
          (1 / 22 : ℝ) * Real.log 22 + (21 / 22 : ℝ) * Real.log (22 / 21) := by
        have hl1 : Real.log (1 / 22 : ℝ) = -Real.log 22 := by
          rw [one_div, Real.log_inv]
        have hl2 : Real.log (1 - 1 / 22 : ℝ) = -Real.log (22 / 21) := by
          rw [show (1 - 1 / 22 : ℝ) = (22 / 21 : ℝ)⁻¹ by norm_num, Real.log_inv]
        rw [hl1, hl2]
        ring
      have hl22 : Real.log (22 : ℝ) < 5 * Real.log 2 := by
        have hlt : Real.log (22 : ℝ) < Real.log (32 : ℝ) :=
          Real.log_lt_log (by norm_num) (by norm_num)
        have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
          ring
        exact hlt.trans_eq h32
      have hl21 : Real.log (22 / 21 : ℝ) ≤ 1 / 21 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 21)
        linarith
      rw [h22, div_lt_iff₀ hlog2_pos]
      have hnum : (1 / 22 : ℝ) * Real.log 22 + (21 / 22 : ℝ) * Real.log (22 / 21) <
          (5 / 22 : ℝ) * Real.log 2 + 1 / 22 := by
        nlinarith
      have hrhs : (5 / 22 : ℝ) * Real.log 2 + 1 / 22 < lam * Real.log 2 := by
        dsimp [lam]
        nlinarith
      exact hnum.trans hrhs
    have hlt_bin : Real.binEntropy (1 / 22) < Real.binEntropy p := by
      have hHp : InformationTheory.binEntropyBase2 (1 / 22) < InformationTheory.binEntropyBase2 p :=
        hHκ.symm ▸ hbin22
      rw [InformationTheory.binEntropyBase2_def, InformationTheory.binEntropyBase2_def] at hHp
      exact (div_lt_div_iff_of_pos_right hlog2_pos).mp hHp
    by_contra hnot
    have hle : p ≤ 1 / 22 := le_of_not_gt hnot
    have hp_half : p ≤ 2⁻¹ := by
      dsimp [p]
      linarith [hp1]
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hp_pos.le, hp_half⟩ (by norm_num : (1 / 22 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹) hle
    linarith
  have hκ_gt : (2 : ℝ) ^ (-(22 : ℝ)) < κ := by
    have hlogκ_lt : Real.logb 2 (1 / κ) < 22 := by
      have h1 : 1 / p < 22 := (div_lt_iff₀ hp_pos).mpr (by linarith)
      simpa [p, one_div_one_div] using h1
    have hrpow := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hlogκ_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hκ0)] at hrpow
    have hinv := inv_strictAnti₀ (one_div_pos.mpr hκ0) hrpow
    rwa [← Real.rpow_neg (by norm_num), one_div, inv_inv] at hinv
  have h23_lt_κ : (2 : ℝ) ^ (-((24 - 1 : ℕ) : ℝ)) < κ := by
    have h23_22 : (2 : ℝ) ^ (-((24 - 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (-(22 : ℝ)) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by norm_num)
    exact h23_22.trans hκ_gt
  obtain ⟨B, hBne, hBsub, hBcard, y₀, hy₀_mem, hJ_empty, hS_univ⟩ :=
    encoding1_counterexample_witness 24 (by decide) hκ0 h23_lt_κ
  have hBpow : (B.card : ℝ) = (2 : ℝ) ^ (β * ((24 : ℕ) : ℝ)) := by
    rw [hBcard]
    have hexp : β * ((24 : ℕ) : ℝ) = (23 : ℝ) := by dsimp [β]; norm_num
    rw [hexp]
    norm_num
  refine ⟨24, β, lam, κ, B, hBne, by norm_num [lam], by norm_num [lam], by norm_num [β, lam],
    hκ0, hκ_half, hp1, hHκ, hBsub, hBpow, y₀, hy₀_mem, ?_, ?_, ?_⟩
  · rw [hJ_empty, Finset.card_empty, Nat.cast_zero]
    dsimp [β, lam]
    norm_num
  · rw [hS_univ, Finset.card_univ, Fintype.card_fin]
    have hlog_ge : 2 ≤ Real.logb 2 (1 / κ) := by
      have h1 : 1 / (1 / 2 : ℝ) ≤ 1 / p := by
        rw [one_div_one_div]
        exact (le_div_iff₀ hp_pos).mpr (by linarith)
      simpa [p, one_div_one_div] using h1
    have hdiv_le : (24 : ℝ) / Real.logb 2 (1 / κ) ≤ 12 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · rw [hS_univ, Finset.card_univ, Fintype.card_fin]
    have hpow_lt : κ ^ 24 < (1 / 2 : ℝ) ^ 24 :=
      pow_lt_pow_left₀ hκ_half hκ0.le (by norm_num)
    have h2eq : (1 / 2 : ℝ) ^ 24 = (2 : ℝ) ^ (-((24 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    exact hpow_lt.trans_eq h2eq

end Encoding1ProofStepDiscrepancy

end Papers.arxiv_1811_06510
