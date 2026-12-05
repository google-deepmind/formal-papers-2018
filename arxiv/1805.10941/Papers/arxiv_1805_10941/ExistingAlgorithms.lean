module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lemire, "Fast Random Integer
   Generation in an Interval", arXiv:1805.10941v1, https://arxiv.org/abs/1805.10941v1, DOI:
   https://doi.org/10.1145/3230636. Original paper copyright (c) 2018 Daniel Lemire, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.DDGTree.Rejection
public import Papers.arxiv_1805_10941.ModularCounting
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.UniformNat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existing Unbiased Interval Samplers: OpenBSD and Java Algorithms

This module formalizes Section 3 (`sec:existing`) and the corresponding Appendix A code samples
(`appendix:codesamples`) of Daniel Lemire, *Fast Random Integer Generation in an Interval*
(`arXiv:1805.10941`), built directly on `Cslib.Probability.BlockRejectionSpec` and
`Cslib.Probability.DDGTree` from `CslibFrontier`.

## Main definitions

- `Papers.arxiv_1805_10941.openbsdSpec`, `Papers.arxiv_1805_10941.openbsdRun`: the OpenBSD
  `arc4random_uniform` algorithm (Algorithm 3, `algo:arc4`, `main.tex:348-360`) as both a
  `BlockRejectionSpec (Fin s)` and an instrumented word-stream execution tracking remainder counts.
- `Papers.arxiv_1805_10941.openbsdUpperSpec`: upper-tail rejection variant (`main.tex:369-371`).
- `Papers.arxiv_1805_10941.javaSpec`, `Papers.arxiv_1805_10941.javaRun`: the Java `Random`
  algorithm (Algorithm 4, `algo:java`, `main.tex:428-441`).

## Main results

- `Papers.arxiv_1805_10941.blockRejectionSpec_singleLaw_eq_uniform_fin`,
  `Papers.arxiv_1805_10941.blockRejectionSpec_stopping_eq_geom`,
  `Papers.arxiv_1805_10941.blockRejectionSpec_expectedWords_eq`: shared word-level laws for
  `L`-bit block-rejection samplers.
- `Papers.arxiv_1805_10941.openbsdSpec_generates`,
  `Papers.arxiv_1805_10941.openbsdSpec_expectedWords_lt_two`,
  `Papers.arxiv_1805_10941.openbsdRun_remainders_eq_two`: unbiasedness, `< 2` expected words,
  and exact `2`-remainder cost of Algorithm 3 (`main.tex:321-345`, Table 1).
- `Papers.arxiv_1805_10941.java_comment_counterexample`,
  `Papers.arxiv_1805_10941.java_accept_iff`,
  `Papers.arxiv_1805_10941.java_reject_iff`,
  `Papers.arxiv_1805_10941.java_bitVec_reject_iff`: compiling counterexample to the reversed
  inequality in Algorithm 4's inline comment (`main.tex:433`), sharp repaired equivalence, and
  64-bit/general `L`-bit unsigned machine-word equivalence (`main.tex:729`).
- `Papers.arxiv_1805_10941.javaSpec_generates`,
  `Papers.arxiv_1805_10941.java_expectedRemainders_tendsto_one`,
  `Papers.arxiv_1805_10941.java_remainders_unbounded_of_not_dvd`: unbiasedness, geometric
  remainder count converging to `1` as `L → ∞`, and worst-case unboundedness when `¬ s ∣ 2^L`
  (`main.tex:443-444`, Table 1).
-/

public section

open scoped ENNReal
open Cslib.BitString Cslib.Probability Filter Topology

namespace Papers.arxiv_1805_10941

/-! ### Shared word-level lemmas for `L`-bit `BlockRejectionSpec` samplers -/

/-- When a `BlockRejectionSpec` reads `L` bits and decodes via `g ∘ binaryValue`, its single-trial
law is the pushforward of the uniform distribution on `Fin (2^L)` under `g ∘ Fin.val`. -/
theorem blockRejectionSpec_singleLaw_eq_uniform_fin {α : Type*} {L : ℕ}
    (spec : BlockRejectionSpec α) (g : ℕ → Option α)
    (hw : spec.width = L) (ha : ∀ w, spec.attempt w = g (binaryValue w)) :
    spec.singleLaw =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun x : Fin (2 ^ L) => g x.val) := by
  have hattempt : spec.attempt = g ∘ binaryValue := funext ha
  unfold BlockRejectionSpec.singleLaw
  rw [hw, hattempt, ← PMF.map_comp, uniformList_binaryValue, PMF.map_comp]
  rfl

/-- Rejection probability of an `L`-bit sampler with `acceptProb = acceptProbENNReal L s` equals
`ENNReal.ofReal (1 - acceptProbReal L s)`. -/
theorem blockRejectionSpec_rejectProb_eq_ofReal {α : Type*} {L s : ℕ}
    (spec : BlockRejectionSpec α) (hs : 0 < s) (hsle : s ≤ 2 ^ L)
    (hacc : spec.acceptProb = acceptProbENNReal L s) :
    spec.rejectProb = ENNReal.ofReal (1 - acceptProbReal L s) := by
  have h1 : spec.acceptProb + spec.rejectProb = 1 := spec.acceptProb_add_rejectProb
  have hacc_ne_top : spec.acceptProb ≠ ⊤ := by
    rw [hacc, acceptProbENNReal_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  have h1' : spec.rejectProb + spec.acceptProb = 1 := by rw [add_comm]; exact h1
  have hsub : spec.rejectProb = 1 - spec.acceptProb :=
    ENNReal.eq_sub_of_add_eq hacc_ne_top h1'
  rw [hsub, hacc, acceptProbENNReal_eq_ofReal]
  have hmem := acceptProbReal_mem_unitInterval hs hsle
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hmem.1]

/-- Any `L`-bit block-rejection sampler with acceptance probability `acceptProbENNReal L s` stops
on trial `k + 1` with probability matching the 1-based geometric distribution `geomOneBasedPMF`
(`main.tex:290, 336, 443, 539-540`). -/
theorem blockRejectionSpec_stopping_eq_geom {α : Type*} {L s : ℕ}
    (spec : BlockRejectionSpec α) (hs : 0 < s) (hsle : s ≤ 2 ^ L)
    (hacc : spec.acceptProb = acceptProbENNReal L s) (k : ℕ) :
    spec.runTrials k none - spec.runTrials (k + 1) none =
      geomOneBasedPMF (acceptProbUnit hs hsle) (k + 1) := by
  rw [spec.runTrials_none, spec.runTrials_none,
    geomOneBasedPMF_apply_succ _ (acceptProbUnit_ne_zero hs hsle) k, coe_acceptProbUnit]
  have hrej : spec.rejectProb = ENNReal.ofReal (1 - acceptProbReal L s) :=
    blockRejectionSpec_rejectProb_eq_ofReal spec hs hsle hacc
  have hmem := acceptProbReal_mem_unitInterval hs hsle
  have hq0 : 0 ≤ 1 - acceptProbReal L s := by linarith [hmem.2]
  rw [hrej, ← ENNReal.ofReal_pow hq0 k, ← ENNReal.ofReal_pow hq0 (k + 1),
    ← ENNReal.ofReal_sub _ (pow_nonneg hq0 (k + 1))]
  congr 1
  ring

/-- For an `L`-bit block-rejection sampler (`0 < L`) with acceptance probability
`acceptProbENNReal L s`, the expected number of `L`-bit random words (`expectedFlips / L`) equals
`(acceptProbENNReal L s)⁻¹ = 2^L / (2^L - (2^L mod s))` and is strictly less than `2`
(`main.tex:336, 443, 540`). -/
theorem blockRejectionSpec_expectedWords_eq {α : Type*} {L s : ℕ}
    (spec : BlockRejectionSpec α) (hL : 0 < L) (hw : spec.width = L)
    (hacc : spec.acceptProb = acceptProbENNReal L s) :
    spec.toDDGTree.expectedFlips / (L : ℝ≥0∞) = (acceptProbENNReal L s)⁻¹ := by
  rw [spec.expectedFlips_toDDGTree (hw ▸ hL), hw, hacc, div_eq_mul_inv, div_eq_mul_inv,
    mul_right_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L), one_mul]

/-- The expected number of `L`-bit words consumed is strictly less than `2` whenever
`0 < L` and `0 < s ≤ 2^L` (`main.tex:336`). -/
theorem blockRejectionSpec_expectedWords_lt_two {α : Type*} {L s : ℕ}
    (spec : BlockRejectionSpec α) (hL : 0 < L) (hw : spec.width = L)
    (hs : 0 < s) (hsle : s ≤ 2 ^ L) (hacc : spec.acceptProb = acceptProbENNReal L s) :
    spec.toDDGTree.expectedFlips / (L : ℝ≥0∞) < 2 := by
  rw [blockRejectionSpec_expectedWords_eq spec hL hw hacc]
  exact inv_acceptProbENNReal_lt_two hs hsle

/-! ### Helper for uniform single-trial laws from uniform fiber counts -/

/-- If `spec` accepts `2^L / s` words for every `y : Fin s`, then `spec.acceptProb` equals
`acceptProbENNReal L s` and `spec.singleLaw (some y) = spec.acceptProb * uniformOfFintype y`. -/
theorem acceptProb_and_singleLaw_of_uniform_fibers {L s : ℕ} [NeZero s]
    (spec : BlockRejectionSpec (Fin s))
    (hsingle : ∀ y : Fin s,
      spec.singleLaw (some y) = ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹) :
    spec.acceptProb = acceptProbENNReal L s ∧
      ∀ y : Fin s, spec.singleLaw (some y) = spec.acceptProb * PMF.uniformOfFintype (Fin s) y := by
  have hs : 0 < s := NeZero.pos s
  have hacc : spec.acceptProb = acceptProbENNReal L s := by
    rw [BlockRejectionSpec.acceptProb_eq_tsum_some, tsum_fintype]
    simp_rw [hsingle]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul, acceptProbENNReal_eq_div, div_eq_mul_inv]
    congr 2
    have hdm := Nat.div_add_mod (2 ^ L) s
    omega
  refine ⟨hacc, fun y => ?_⟩
  rw [hsingle y, hacc, acceptProbENNReal_eq_div, PMF.uniformOfFintype_apply, Fintype.card_fin,
    div_eq_mul_inv, mul_right_comm]
  have hmul : 2 ^ L - 2 ^ L % s = s * (2 ^ L / s) := by
    have hdm := Nat.div_add_mod (2 ^ L) s
    omega
  rw [hmul, Nat.cast_mul, mul_right_comm (s : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.ne') (ENNReal.natCast_ne_top s), one_mul]

/-- Reusable generator theorem from uniform fiber counts `2^L / s`. -/
theorem toDDGTree_generates_of_uniform_fibers {L s : ℕ} [NeZero s]
    (spec : BlockRejectionSpec (Fin s)) (hL : 0 < L) (hw : spec.width = L) (hsle : s ≤ 2 ^ L)
    (hsingle : ∀ y : Fin s,
      spec.singleLaw (some y) = ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹) :
    spec.toDDGTree.Generates (PMF.uniformOfFintype (Fin s)) := by
  obtain ⟨hacc, hlaw⟩ := acceptProb_and_singleLaw_of_uniform_fibers spec hsingle
  have hacc_ne0 : spec.acceptProb ≠ 0 := by
    rw [hacc, acceptProbENNReal_eq_ofReal]
    exact (ENNReal.ofReal_pos.mpr (acceptProbReal_pos (NeZero.pos s) hsle)).ne'
  exact BlockRejectionSpec.toDDGTree_generates (hw ▸ hL) hacc_ne0 hlaw

/-! ### Section 3.1: The OpenBSD Algorithm (Algorithm 3, `algo:arc4`) -/

/-- Algorithm 3 (`algo:arc4`, `main.tex:348-360`): the OpenBSD `arc4random_uniform` block
rejection specification. Each trial reads an `L`-bit word `x`, rejects if `x < (2^L - s) % s`,
and otherwise outputs `x % s`. -/
def openbsdSpec (L s : ℕ) (hs : 0 < s) : BlockRejectionSpec (Fin s) where
  width := L
  attempt w :=
    let x := binaryValue w
    let t := (2 ^ L - s) % s
    if x < t then none else some ⟨x % s, Nat.mod_lt x hs⟩

/-- The block width of `openbsdSpec L s hs` is `L`. -/
@[simp]
theorem openbsdSpec_width (L s : ℕ) (hs : 0 < s) : (openbsdSpec L s hs).width = L := by
  rfl

/-- Single-trial output mass of Algorithm 3 (`main.tex:321-329`): each `y : Fin s` is accepted
by exactly `2^L / s` words in `[0, 2^L)`. -/
theorem openbsdSpec_singleLaw_some {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) (y : Fin s) :
    (openbsdSpec L s hs).singleLaw (some y) =
      ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let g : ℕ → Option (Fin s) := fun x =>
    if x < (2 ^ L - s) % s then none else some ⟨x % s, Nat.mod_lt x hs⟩
  rw [blockRejectionSpec_singleLaw_eq_uniform_fin (openbsdSpec L s hs) g rfl (fun _ => rfl),
    PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_zero, add_zero]
  congr 1
  have ht : (2 ^ L - s) % s = 2 ^ L % s := two_pow_sub_mod_eq hsle
  have hcard :
      (Finset.univ.filter (fun x : Fin (2 ^ L) => some y = g x.val)).card =
        ((Finset.Ico (2 ^ L % s) (2 ^ L)).filter (fun x : ℕ => x % s = y.val)).card := by
    refine Finset.card_bij
      (fun x _ => x.val)
      (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun n hn => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, ht] at hx
      by_cases hlt : x.val < 2 ^ L % s
      · simp [hlt] at hx
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hx
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.le_of_not_lt hlt, x.isLt⟩, hx.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      refine ⟨⟨n, hn.1.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, ht,
        Nat.not_lt.mpr hn.1.1, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
      exact hn.2.symm
  have hdvd : s ∣ 2 ^ L - 2 ^ L % s :=
    ⟨2 ^ L / s, by have := Nat.div_add_mod (2 ^ L) s; omega⟩
  have hlem := card_mod_eq_Ico_nat (Nat.mod_le (2 ^ L) s) hs y.isLt hdvd
  have hdiv : (2 ^ L - 2 ^ L % s) / s = 2 ^ L / s := by
    have hdm := Nat.div_add_mod (2 ^ L) s
    have hmul : 2 ^ L - 2 ^ L % s = s * (2 ^ L / s) := by omega
    rw [hmul, Nat.mul_div_cancel_left _ hs]
  exact congrArg Nat.cast (hcard.trans (hlem.trans hdiv))

/-- Single-trial acceptance probability of Algorithm 3 is `1 - (2^L mod s) / 2^L`
(`main.tex:336`). -/
theorem openbsdSpec_acceptProb {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) :
    (openbsdSpec L s (NeZero.pos s)).acceptProb = acceptProbENNReal L s :=
  (acceptProb_and_singleLaw_of_uniform_fibers (openbsdSpec L s (NeZero.pos s))
    (openbsdSpec_singleLaw_some (NeZero.pos s) hsle)).1

/-- Unbiasedness of the OpenBSD algorithm (Algorithm 3, `algo:arc4`, `main.tex:321-329`):
for `0 < L` and `s ∈ [1, 2^L]`, Algorithm 3 generates the uniform distribution on `Fin s`. -/
theorem openbsdSpec_generates {L s : ℕ} [NeZero s] (hL : 0 < L) (hsle : s ≤ 2 ^ L) :
    (openbsdSpec L s (NeZero.pos s)).toDDGTree.Generates (PMF.uniformOfFintype (Fin s)) :=
  toDDGTree_generates_of_uniform_fibers (openbsdSpec L s (NeZero.pos s)) hL rfl hsle
    (openbsdSpec_singleLaw_some (NeZero.pos s) hsle)

/-- Stopping-trial distribution of Algorithm 3 is `geomOneBasedPMF` with success probability
`p = 1 - (2^L mod s) / 2^L` (`main.tex:336`). -/
theorem openbsdSpec_stopping_eq_geom {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) (k : ℕ) :
    (openbsdSpec L s (NeZero.pos s)).runTrials k none -
        (openbsdSpec L s (NeZero.pos s)).runTrials (k + 1) none =
      geomOneBasedPMF (acceptProbUnit (NeZero.pos s) hsle) (k + 1) :=
  blockRejectionSpec_stopping_eq_geom (openbsdSpec L s (NeZero.pos s)) (NeZero.pos s) hsle
    (openbsdSpec_acceptProb hsle) k

/-- Expected number of `L`-bit random words consumed by Algorithm 3 equals
`(acceptProbENNReal L s)⁻¹` and is strictly less than `2` (`main.tex:336`). -/
theorem openbsdSpec_expectedWords_lt_two {L s : ℕ} [NeZero s] (hL : 0 < L) (hsle : s ≤ 2 ^ L) :
    (openbsdSpec L s (NeZero.pos s)).toDDGTree.expectedFlips / (L : ℝ≥0∞) =
        (acceptProbENNReal L s)⁻¹ ∧
      (openbsdSpec L s (NeZero.pos s)).toDDGTree.expectedFlips / (L : ℝ≥0∞) < 2 :=
  ⟨blockRejectionSpec_expectedWords_eq _ hL rfl (openbsdSpec_acceptProb hsle),
    blockRejectionSpec_expectedWords_lt_two _ hL rfl (NeZero.pos s) hsle
      (openbsdSpec_acceptProb hsle)⟩

/-- Instrumented execution of Algorithm 3 (`algo:arc4`) on a stream of `L`-bit words, returning
`(output, remainderCount)`. Line 1 computes `t = (2^L - s) % s` (`1` remainder), the loop checks
`x < t` without remainders, and line 6 computes `x % s` (`1` remainder) upon acceptance. -/
def openbsdRun (L s : ℕ) (hs : 0 < s) (words : List ℕ) : Option (Fin s) × ℕ :=
  let t := (2 ^ L - s) % s
  let rec loop : List ℕ → Option (Fin s) × ℕ
    | [] => (none, 1)
    | x :: xs =>
      if x < t then loop xs
      else (some ⟨x % s, Nat.mod_lt x hs⟩, 2)
  loop words

/-- Every terminating execution of Algorithm 3 computes exactly `2` remainders
(`main.tex:344`, Table 1). -/
theorem openbsdRun_remainders_eq_two {L s : ℕ} (hs : 0 < s) {words : List ℕ} {y : Fin s}
    {rem : ℕ} (h : openbsdRun L s hs words = (some y, rem)) : rem = 2 := by
  unfold openbsdRun at h
  dsimp only at h
  induction words with
  | nil => simp [openbsdRun.loop] at h
  | cons x xs ih =>
    simp only [openbsdRun.loop] at h
    split_ifs at h with hlt
    · exact ih h
    · exact (Prod.mk.inj h).2.symm

/-! ### Upper-tail variation of OpenBSD (`main.tex:369-371`) -/

/-- Upper-tail rejection variant of Algorithm 3 (`main.tex:369-371`), rejecting `x` when it lies
in the last `2^L mod s` values `[2^L - (2^L mod s), 2^L)` and outputting `x % s` otherwise. -/
def openbsdUpperSpec (L s : ℕ) (hs : 0 < s) : BlockRejectionSpec (Fin s) where
  width := L
  attempt w :=
    let x := binaryValue w
    if 2 ^ L - 2 ^ L % s ≤ x then none else some ⟨x % s, Nat.mod_lt x hs⟩

/-- Single-trial output mass of the upper-tail OpenBSD variant: each `y : Fin s` is accepted by
exactly `2^L / s` words in `[0, 2^L)`. -/
theorem openbsdUpperSpec_singleLaw_some {L s : ℕ} (hs : 0 < s) (y : Fin s) :
    (openbsdUpperSpec L s hs).singleLaw (some y) =
      ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let g : ℕ → Option (Fin s) := fun x =>
    if 2 ^ L - 2 ^ L % s ≤ x then none else some ⟨x % s, Nat.mod_lt x hs⟩
  rw [blockRejectionSpec_singleLaw_eq_uniform_fin (openbsdUpperSpec L s hs) g rfl (fun _ => rfl),
    PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_zero, add_zero]
  congr 1
  have hcard :
      (Finset.univ.filter (fun x : Fin (2 ^ L) => some y = g x.val)).card =
        ((Finset.Ico 0 (2 ^ L - 2 ^ L % s)).filter (fun x : ℕ => x % s = y.val)).card := by
    refine Finset.card_bij
      (fun x _ => x.val)
      (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun n hn => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hx
      by_cases hge : 2 ^ L - 2 ^ L % s ≤ x.val
      · simp [hge] at hx
      · simp only [hge, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hx
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.zero_le _, Nat.lt_of_not_ge hge⟩, hx.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      have hlt2L : n < 2 ^ L := hn.1.2.trans_le (Nat.sub_le _ _)
      refine ⟨⟨n, hlt2L⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g,
        Nat.not_le.mpr hn.1.2, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
      exact hn.2.symm
  have hdvd : s ∣ 2 ^ L - 2 ^ L % s - 0 := by
    simp only [Nat.sub_zero]
    exact ⟨2 ^ L / s, by have := Nat.div_add_mod (2 ^ L) s; omega⟩
  have hlem := card_mod_eq_Ico_nat (Nat.zero_le _) hs y.isLt hdvd
  rw [Nat.sub_zero] at hlem
  have hdiv : (2 ^ L - 2 ^ L % s) / s = 2 ^ L / s := by
    have hdm := Nat.div_add_mod (2 ^ L) s
    have hmul : 2 ^ L - 2 ^ L % s = s * (2 ^ L / s) := by omega
    rw [hmul, Nat.mul_div_cancel_left _ hs]
  exact congrArg Nat.cast (hcard.trans (hlem.trans hdiv))

/-- Unbiasedness of the upper-tail OpenBSD variant (`main.tex:369-371`). -/
theorem openbsdUpperSpec_generates {L s : ℕ} [NeZero s] (hL : 0 < L) (hsle : s ≤ 2 ^ L) :
    (openbsdUpperSpec L s (NeZero.pos s)).toDDGTree.Generates (PMF.uniformOfFintype (Fin s)) :=
  toDDGTree_generates_of_uniform_fibers (openbsdUpperSpec L s (NeZero.pos s)) hL rfl hsle
    (openbsdUpperSpec_singleLaw_some (NeZero.pos s))

/-! ### Section 3.2: The Java Approach (Algorithm 4, `algo:java`) -/

/-- Counterexample to the reversed inequality in the inline comment on line 2 of Algorithm 4
(`main.tex:433`, `arXiv:1805.10941`), which literally writes
`x - r > 2^L - s ⇔ x ∈ [0, 2^L - (2^L mod s))`. At `L = 3`, `s = 3`, `x = 0` (satisfying all
standing and local hypotheses `0 < L`, `0 < s < 2^L`, `x < 2^L`), `x - x % s > 2^L - s` is false
(`0 > 5`) while `x < 2^L - 2^L % s` is true (`0 < 6`). -/
theorem java_comment_counterexample :
    ∃ L s x : ℕ, 0 < L ∧ 0 < s ∧ s < 2 ^ L ∧ x < 2 ^ L ∧
      ¬ (x - x % s > 2 ^ L - s ↔ x < 2 ^ L - 2 ^ L % s) :=
  ⟨3, 3, 0, by decide, by decide, by decide, by decide, by decide⟩

/-- Repaired acceptance characterization for Algorithm 4 (`main.tex:433-434`): for `0 < s ≤ 2^L`
and any `x : ℕ`, `x - (x % s) ≤ 2^L - s` holds if and only if `x < 2^L - (2^L % s)`. -/
theorem java_accept_iff {L s x : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    x - x % s ≤ 2 ^ L - s ↔ x < 2 ^ L - 2 ^ L % s := by
  have hmod_x := Nat.div_add_mod x s
  have hmod_2L := Nat.div_add_mod (2 ^ L) s
  have hrx : x % s < s := Nat.mod_lt x hs
  have hr2L : 2 ^ L % s < s := Nat.mod_lt (2 ^ L) hs
  have hx_sub : x - x % s = s * (x / s) := by omega
  have hM : 2 ^ L - 2 ^ L % s = s * (2 ^ L / s) := by omega
  rw [hx_sub, hM]
  constructor
  · intro hle
    have hq_lt : x / s < 2 ^ L / s := by
      by_contra hge
      push Not at hge
      have hmul_ge : s * (2 ^ L / s) ≤ s * (x / s) := Nat.mul_le_mul_left s hge
      omega
    have hmul_le : s * (x / s + 1) ≤ s * (2 ^ L / s) := Nat.mul_le_mul_left s hq_lt
    have : s * (x / s + 1) = s * (x / s) + s := Nat.mul_succ _ _
    omega
  · intro hlt
    have hq_lt : x / s < 2 ^ L / s := by
      by_contra hge
      push Not at hge
      have hmul_ge : s * (2 ^ L / s) ≤ s * (x / s) := Nat.mul_le_mul_left s hge
      omega
    have hmul_le : s * (x / s + 1) ≤ s * (2 ^ L / s) := Nat.mul_le_mul_left s hq_lt
    have : s * (x / s + 1) = s * (x / s) + s := Nat.mul_succ _ _
    omega

/-- Repaired rejection characterization for Algorithm 4 (`main.tex:434`): for `0 < s ≤ 2^L` and
any `x : ℕ`, `x - (x % s) > 2^L - s` holds if and only if `2^L - (2^L % s) ≤ x`. -/
theorem java_reject_iff {L s x : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    x - x % s > 2 ^ L - s ↔ 2 ^ L - 2 ^ L % s ≤ x := by
  have h := java_accept_iff (x := x) hs hsle
  omega

/-- Machine-word equivalence for the Java C implementation in Appendix A (`main.tex:729`):
for `L`-bit unsigned integers `x, s : BitVec L` with `0 < s.toNat`, the unsigned comparison
`x - x % s > (allOnes - s + 1)` coincides with `x.toNat - x.toNat % s.toNat > 2^L - s.toNat`. -/
theorem java_bitVec_reject_iff {L : ℕ} (x s : BitVec L) (hs : 0 < s.toNat) :
    BitVec.allOnes L - s + 1 < x - x % s ↔
      x.toNat - x.toNat % s.toNat > 2 ^ L - s.toNat := by
  have hmod_le : x.toNat % s.toNat ≤ x.toNat := Nat.mod_le _ _
  have hsub_lhs : (x - x % s).toNat = x.toNat - x.toNat % s.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_umod]
    have h1 : 2 ^ L - x.toNat % s.toNat + x.toNat =
        (x.toNat - x.toNat % s.toNat) + 2 ^ L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsub_rhs : (BitVec.allOnes L - s + 1).toNat = 2 ^ L - s.toNat := by
    have : s.toNat < 2 ^ L := s.isLt
    have h1 : (BitVec.allOnes L - s).toNat = 2 ^ L - 1 - s.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_allOnes]
      have heq : 2 ^ L - s.toNat + (2 ^ L - 1) = (2 ^ L - 1 - s.toNat) + 2 ^ L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h1_toNat : (1 : BitVec L).toNat = 1 % 2 ^ L := rfl
    rw [BitVec.toNat_add, h1, h1_toNat]
    have hpow : 1 < 2 ^ L := by omega
    rw [Nat.mod_eq_of_lt hpow]
    have heq2 : 2 ^ L - 1 - s.toNat + 1 = 2 ^ L - s.toNat := by omega
    rw [heq2, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.lt_def, hsub_lhs, hsub_rhs]

/-- Algorithm 4 (`algo:java`, `main.tex:428-441`): the Java `Random` block-rejection
specification. -/
def javaSpec (L s : ℕ) (hs : 0 < s) : BlockRejectionSpec (Fin s) where
  width := L
  attempt w :=
    let x := binaryValue w
    let r := x % s
    if x - r > 2 ^ L - s then none else some ⟨r, Nat.mod_lt x hs⟩

/-- The block width of `javaSpec L s hs` is `L`. -/
@[simp]
theorem javaSpec_width (L s : ℕ) (hs : 0 < s) : (javaSpec L s hs).width = L := by
  rfl

/-- On any bit string, Algorithm 4 accepts and outputs the exact same value as the upper-tail
OpenBSD algorithm (`main.tex:405-410`). -/
theorem javaSpec_attempt_eq_openbsdUpperSpec {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L)
    (w : List Bool) :
    (javaSpec L s hs).attempt w = (openbsdUpperSpec L s hs).attempt w := by
  simp only [javaSpec, openbsdUpperSpec]
  have hiff := java_reject_iff (x := binaryValue w) hs hsle
  by_cases h : binaryValue w - binaryValue w % s > 2 ^ L - s
  · simp [h, hiff.mp h]
  · simp [h, (not_iff_not.mpr hiff).mp h]

/-- Algorithm 4 has the exact same single-trial distribution as `openbsdUpperSpec`. -/
theorem javaSpec_singleLaw_eq {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    (javaSpec L s hs).singleLaw = (openbsdUpperSpec L s hs).singleLaw := by
  unfold BlockRejectionSpec.singleLaw
  exact congrArg (PMF.map · (uniformList L))
    (funext (javaSpec_attempt_eq_openbsdUpperSpec hs hsle))

/-- Single-trial acceptance probability of Algorithm 4 is `1 - (2^L mod s) / 2^L`
(`main.tex:443`). -/
theorem javaSpec_acceptProb {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) :
    (javaSpec L s (NeZero.pos s)).acceptProb = acceptProbENNReal L s := by
  have hsingle : ∀ y : Fin s,
      (javaSpec L s (NeZero.pos s)).singleLaw (some y) =
        ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := fun y => by
    rw [javaSpec_singleLaw_eq (NeZero.pos s) hsle]
    exact openbsdUpperSpec_singleLaw_some (NeZero.pos s) y
  exact (acceptProb_and_singleLaw_of_uniform_fibers _ hsingle).1

/-- Unbiasedness of the Java algorithm (Algorithm 4, `algo:java`, `main.tex:403-441`):
for `0 < L` and `s ∈ [1, 2^L]`, Algorithm 4 generates the uniform distribution on `Fin s`. -/
theorem javaSpec_generates {L s : ℕ} [NeZero s] (hL : 0 < L) (hsle : s ≤ 2 ^ L) :
    (javaSpec L s (NeZero.pos s)).toDDGTree.Generates (PMF.uniformOfFintype (Fin s)) := by
  have hsingle : ∀ y : Fin s,
      (javaSpec L s (NeZero.pos s)).singleLaw (some y) =
        ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := fun y => by
    rw [javaSpec_singleLaw_eq (NeZero.pos s) hsle]
    exact openbsdUpperSpec_singleLaw_some (NeZero.pos s) y
  exact toDDGTree_generates_of_uniform_fibers _ hL rfl hsle hsingle

/-- Stopping-trial distribution of Algorithm 4 is `geomOneBasedPMF` with success probability
`p = 1 - (2^L mod s) / 2^L` (`main.tex:443`). -/
theorem javaSpec_stopping_eq_geom {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) (k : ℕ) :
    (javaSpec L s (NeZero.pos s)).runTrials k none -
        (javaSpec L s (NeZero.pos s)).runTrials (k + 1) none =
      geomOneBasedPMF (acceptProbUnit (NeZero.pos s) hsle) (k + 1) :=
  blockRejectionSpec_stopping_eq_geom _ (NeZero.pos s) hsle (javaSpec_acceptProb hsle) k

/-- Expected number of `L`-bit random words (and remainders) consumed by Algorithm 4 equals
`(acceptProbENNReal L s)⁻¹ = 2^L / (2^L - (2^L mod s)) < 2` (`main.tex:443`, Table 1). -/
theorem javaSpec_expectedWords_lt_two {L s : ℕ} [NeZero s] (hL : 0 < L) (hsle : s ≤ 2 ^ L) :
    (javaSpec L s (NeZero.pos s)).toDDGTree.expectedFlips / (L : ℝ≥0∞) =
        (acceptProbENNReal L s)⁻¹ ∧
      (javaSpec L s (NeZero.pos s)).toDDGTree.expectedFlips / (L : ℝ≥0∞) < 2 :=
  ⟨blockRejectionSpec_expectedWords_eq _ hL rfl (javaSpec_acceptProb hsle),
    blockRejectionSpec_expectedWords_lt_two _ hL rfl (NeZero.pos s) hsle
      (javaSpec_acceptProb hsle)⟩

/-- Instrumented execution of Algorithm 4 (`algo:java`) on a stream of `L`-bit words, returning
`(output, remainderCount)`. Each word drawn incurs `1` remainder `r = x % s`. -/
def javaRun (L s : ℕ) (hs : 0 < s) : List ℕ → Option (Fin s) × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let r := x % s
    if x - r > 2 ^ L - s then
      let res := javaRun L s hs xs
      (res.1, res.2 + 1)
    else
      (some ⟨r, Nat.mod_lt x hs⟩, 1)

/-- In Algorithm 4, if all `k` words in `prefixWords` are rejected and `x` is accepted, then
`javaRun` outputs `some (x % s)` and performs `k + 1` remainders (one per random word). -/
theorem javaRun_remainders_eq_trials {L s : ℕ} (hs : 0 < s) {prefixWords : List ℕ} {x : ℕ}
    (hrej : ∀ w ∈ prefixWords, w - w % s > 2 ^ L - s)
    (hacc : ¬ (x - x % s > 2 ^ L - s)) :
    javaRun L s hs (prefixWords ++ [x]) =
      (some ⟨x % s, Nat.mod_lt x hs⟩, prefixWords.length + 1) := by
  induction prefixWords with
  | nil => simp [javaRun, hacc]
  | cons w ws ih =>
    have hw : w - w % s > 2 ^ L - s := hrej w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u - u % s > 2 ^ L - s := fun u hu => hrej u (List.mem_cons_of_mem _ hu)
    simp [javaRun, hw, ih hws]

/-- Worst-case unboundedness of Algorithm 4 (`main.tex:444`, Table 1): whenever `0 < s ≤ 2^L` and
`¬ s ∣ 2^L`, for every `k : ℕ` there exists a stream of valid `L`-bit words on which Algorithm 4
performs `k + 1` remainder computations, and the probability of needing more than `k` trials is
strictly positive. -/
theorem java_remainders_unbounded_of_not_dvd {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L)
    (hndvd : ¬ s ∣ 2 ^ L) (k : ℕ) :
    (∃ words : List ℕ, (∀ w ∈ words, w < 2 ^ L) ∧
        (javaRun L s (NeZero.pos s) words).1.isSome ∧
        (javaRun L s (NeZero.pos s) words).2 = k + 1) ∧
      0 < (javaSpec L s (NeZero.pos s)).runTrials k none := by
  have hs : 0 < s := NeZero.pos s
  have hmod_pos : 0 < 2 ^ L % s := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hndvd)
  have h2pos : 0 < 2 ^ L := by positivity
  have hrej_last : (2 ^ L - 1) - (2 ^ L - 1) % s > 2 ^ L - s := by
    rw [java_reject_iff hs hsle]
    omega
  have hacc_zero : ¬ ((0 : ℕ) - 0 % s > 2 ^ L - s) := by
    rw [java_reject_iff hs hsle]
    have hlt := two_mul_mod_two_pow_lt hs hsle
    omega
  constructor
  · refine ⟨List.replicate k (2 ^ L - 1) ++ [0], ?_, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hw
      rcases hw with ⟨_, rfl⟩ | rfl <;> omega
    · have hrun := javaRun_remainders_eq_trials hs
        (prefixWords := List.replicate k (2 ^ L - 1)) (x := 0)
        (fun w hw => by
          have hw' := (List.mem_replicate.mp hw).2
          simpa [hw'] using hrej_last)
        hacc_zero
      simp [hrun]
    · have hrun := javaRun_remainders_eq_trials hs
        (prefixWords := List.replicate k (2 ^ L - 1)) (x := 0)
        (fun w hw => by
          have hw' := (List.mem_replicate.mp hw).2
          simpa [hw'] using hrej_last)
        hacc_zero
      simp [hrun]
  · rw [BlockRejectionSpec.runTrials_none,
      blockRejectionSpec_rejectProb_eq_ofReal _ hs hsle (javaSpec_acceptProb hsle)]
    have hq_pos : 0 < 1 - acceptProbReal L s := by
      rw [acceptProbReal_eq_one_sub]
      have : (0 : ℝ) < ((2 ^ L % s : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ) := by positivity
      linarith
    exact pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.ofReal_pos.mpr hq_pos).ne')

/-- When `s ∣ 2^L`, Algorithm 4 terminates on the first word using exactly `1` remainder. -/
theorem java_remainders_one_of_dvd {L s x : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L)
    (hdvd : s ∣ 2 ^ L) (hx : x < 2 ^ L) :
    javaRun L s hs [x] = (some ⟨x % s, Nat.mod_lt x hs⟩, 1) := by
  have hmod0 : 2 ^ L % s = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hacc : ¬ (x - x % s > 2 ^ L - s) := by
    rw [java_reject_iff hs hsle, hmod0, Nat.sub_zero]
    omega
  simp [javaRun, hacc]

/-- Asymptotic small-interval behavior of Algorithm 4 (`main.tex:443`, Table 1): for any fixed
`s > 0`, as `L → ∞` (`s ≪ 2^L`), the expected number of words and remainders
`2^L / (2^L - (2^L mod s))` converges to `1`. -/
theorem java_expectedRemainders_tendsto_one (s : ℕ) (hs : 0 < s) :
    Tendsto (fun L : ℕ => (acceptProbReal L s)⁻¹) atTop (𝓝 1) := by
  have hprob_tendsto : Tendsto (fun L : ℕ => acceptProbReal L s) atTop (𝓝 1) := by
    have hzero : Tendsto (fun L : ℕ => ((2 ^ L % s : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero (g := fun L : ℕ => (s : ℝ) * (1 / 2 : ℝ) ^ L)
        (fun L => by positivity) (fun L => ?_) ?_
      · have hmod : ((2 ^ L % s : ℕ) : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Nat.mod_lt (2 ^ L) hs).le
        have hpow : (((2 ^ L : ℕ) : ℝ))⁻¹ = (1 / 2 : ℝ) ^ L := by
          rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
        rw [div_eq_mul_inv, hpow]
        exact mul_le_mul_of_nonneg_right hmod (by positivity)
      · have hhalf : Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using hhalf.const_mul (s : ℝ)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
    rw [sub_zero] at h1
    exact h1.congr fun L => (acceptProbReal_eq_one_sub L s).symm
  simpa using hprob_tendsto.inv₀ one_ne_zero

/-! ### Non-vacuity witness on intended 32-bit parameters -/

/-- Intended-domain joint non-vacuity witness for Algorithms 3 and 4 at 32-bit word size
`L = 32`, `s = 100`. -/
theorem existingAlgorithms_nonvacuity_32bit :
    (openbsdSpec 32 100 (by decide)).toDDGTree.Generates (PMF.uniformOfFintype (Fin 100)) ∧
      (javaSpec 32 100 (by decide)).toDDGTree.Generates (PMF.uniformOfFintype (Fin 100)) ∧
      (javaSpec 32 100 (by decide)).toDDGTree.expectedFlips / (32 : ℝ≥0∞) < 2 := by
  have hL : 0 < 32 := by decide
  have hsle : 100 ≤ 2 ^ 32 := by decide
  exact ⟨openbsdSpec_generates hL hsle, javaSpec_generates hL hsle,
    (javaSpec_expectedWords_lt_two hL hsle).2⟩

end Papers.arxiv_1805_10941
