module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.ModelLogMGFDeriv
public import Papers.arxiv_1804_09847.ModelSaddleCrit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

/-!
# Second and Third Derivative Estimates for the Model Log-MGF

This module proves the second- and third-derivative estimates (`Eq. (4.10)` of
`Proposition 4.2`) for both the upper-tail log-MGF `curlyLReal` ($\mathcal{L}(r)$)
and the lower-tail log-MGF `curlyLPsiReal` ($\mathcal{L}_{\Psi}(r)$):

1. **Degree-shell summation and PNT lower bound**: bridges $\sum_P h(\deg P)$ to
   $\sum_{d=1}^{\infty} \pi_q(d) h(d)$ and proves $\pi_q(d) \ge q^d / (4 d)$ for all $d \ge 1$.
2. **Second and third derivative estimates (`Eq. (4.10)`)**: proves the uniform
   two-sided bound $\mathcal{L}''(y) \asymp 1 / (|y| \ln |y|)$ and upper bound
   $\mathcal{L}'''(y) \ll 1 / (|y|^2 \ln |y|)$ for all real $y$ with $|y| \ge 3$ (and hence also for
   $\mathcal{L}_{\Psi}''$ and $\mathcal{L}_{\Psi}'''$), via the three-point tilted cumulant
   representation.

## Main declarations

* `Papers.arxiv_1804_09847.piPoly_ge_pow_div_four_mul`,
  `Papers.arxiv_1804_09847.sum_monicIrredUpTo_of_natDegree`,
  `Papers.arxiv_1804_09847.summable_and_tsum_nat_of_summable_monicIrred`,
  `Papers.arxiv_1804_09847.tsum_monicIrred_tail_pow_inv_sq_le`: degree-shell summation bridges.
* `Papers.arxiv_1804_09847.curlyLRealDeriv2_asymp`,
  `Papers.arxiv_1804_09847.curlyLRealDeriv3_isBigO`,
  `Papers.arxiv_1804_09847.curlyLPsiRealDeriv2_asymp`,
  `Papers.arxiv_1804_09847.curlyLPsiRealDeriv3_isBigO`: uniform estimates on $\mathcal{L}''$,
  $\mathcal{L}'''$, $\mathcal{L}_{\Psi}''$, and $\mathcal{L}_{\Psi}'''$ for $|y| \ge 3$.

## Source correspondence

* Section 4 (`Proposition 4.2`, `Eq. (4.10)`).

-/

public section

namespace Papers.arxiv_1804_09847

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

/-! ### 1. Degree-Shell Summation and PNT Lower Bound -/

section DegreeShells

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma card_fq_ge_two : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real

private lemma card_fq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [card_fq_ge_two (Fq := Fq)]

private lemma log_card_fq_pos' : 0 < Real.log (Nat.card Fq) :=
  Real.log_pos (by linarith [card_fq_ge_two (Fq := Fq)])

omit [Finite Fq] in
private lemma polyNorm_monicIrred_eq_pow (P : MonicIrred Fq) :
    (polyNorm P.1 : ℝ) = (Nat.card Fq : ℝ) ^ P.1.natDegree := by
  rw [polyNorm_of_ne_zero P.2.1.ne_zero, Nat.cast_pow]

/-- Explicit Polynomial PNT lower bound: `q^d / (4 d) ≤ π_q(d)` for all `d ≥ 1`. -/
theorem piPoly_ge_pow_div_four_mul {d : ℕ} (hd : 1 ≤ d) :
    (Nat.card Fq : ℝ) ^ d / (4 * (d : ℝ)) ≤ (piPoly Fq d : ℝ) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [piPoly_one, pow_one, Nat.cast_one, mul_one]; change q / 4 ≤ q; linarith
  · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd3
    · have hdiv := sum_divisors_mul_piPoly (F := Fq) (m := 2) (by decide)
      have hdivs : (2 : ℕ).divisors = {1, 2} := by decide
      rw [hdivs, Finset.sum_pair (by decide), one_mul, piPoly_one] at hdiv
      have hcast : (Nat.card Fq : ℝ) + 2 * (piPoly Fq 2 : ℝ) = (Nat.card Fq : ℝ) ^ 2 := by
        exact_mod_cast hdiv
      change q + 2 * (piPoly Fq 2 : ℝ) = q ^ 2 at hcast
      have hqsq : q ^ 2 / 2 ≤ q ^ 2 - q := by nlinarith [hq2]
      rw [Nat.cast_ofNat]; linarith
    · have hpnt := abs_piPoly_sub_pow_div_le (F := Fq) hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hq3 : (8 : ℝ) ≤ q ^ d := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ q ^ d := pow_le_pow_left₀ (by norm_num) hq2 d
      have hrpow_sq : (2 * q ^ ((d : ℝ) / 2)) ^ 2 ≤ ((3 / 4 : ℝ) * q ^ d) ^ 2 := by
        have hm : q ^ ((d : ℝ) / 2) * q ^ ((d : ℝ) / 2) = q ^ d := by
          rw [← Real.rpow_add (by linarith), add_halves, Real.rpow_natCast]
        calc (2 * q ^ ((d : ℝ) / 2)) ^ 2 = 4 * (q ^ ((d : ℝ) / 2) * q ^ ((d : ℝ) / 2)) := by ring
          _ = 4 * q ^ d := by rw [hm]
          _ ≤ (9 / 16 : ℝ) * q ^ d * q ^ d := by nlinarith [hq3]
          _ = ((3 / 4 : ℝ) * q ^ d) ^ 2 := by ring
      have herr : 2 * q ^ ((d : ℝ) / 2) ≤ (3 / 4 : ℝ) * q ^ d :=
        le_of_sq_le_sq hrpow_sq (by positivity)
      have hlow : q ^ d / (d : ℝ) - 2 * q ^ ((d : ℝ) / 2) / (d : ℝ) ≤ (piPoly Fq d : ℝ) := by
        linarith [(abs_sub_le_iff.mp hpnt).2]
      have hcalc : q ^ d / (4 * (d : ℝ)) ≤
          q ^ d / (d : ℝ) - 2 * q ^ ((d : ℝ) / 2) / (d : ℝ) := by
        have h1 : (2 * q ^ ((d : ℝ) / 2)) / (d : ℝ) ≤ ((3 / 4 : ℝ) * q ^ d) / (d : ℝ) :=
          div_le_div_of_nonneg_right herr hd_pos.le
        linarith [show q ^ d / (4 * (d : ℝ)) = ((1 / 4 : ℝ) * q ^ d) / (d : ℝ) by ring,
          show q ^ d / (d : ℝ) - 2 * q ^ ((d : ℝ) / 2) / (d : ℝ) =
            q ^ d / (d : ℝ) - (2 * q ^ ((d : ℝ) / 2)) / (d : ℝ) by ring,
          show q ^ d / (d : ℝ) - ((3 / 4 : ℝ) * q ^ d) / (d : ℝ) =
            ((1 / 4 : ℝ) * q ^ d) / (d : ℝ) by ring]
      linarith

/-- Degree-shell identity for `monicIrredUpTo Fq M`. -/
theorem sum_monicIrredUpTo_of_natDegree (M : ℕ) (h : ℕ → ℝ) :
    ∑ P ∈ monicIrredUpTo Fq M, h P.1.natDegree =
      ∑ d ∈ Finset.Icc 1 M, (piPoly Fq d : ℝ) * h d := by
  classical
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (monicIrredOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _)
  rw [monicIrredUpTo_def, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcon : ∑ P ∈ monicIrredOfNatDegree Fq d, h P.1.natDegree =
      ∑ _P ∈ monicIrredOfNatDegree Fq d, h d :=
    Finset.sum_congr rfl fun P hP => by rw [(mem_monicIrredOfNatDegree d).mp hP]
  rw [hcon, Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul]

/-- If `P ↦ h P.1.natDegree` is absolutely summable over `MonicIrred Fq`, then
`d ↦ (piPoly Fq d : ℝ) * h d` is summable on `ℕ` with identical sum. -/
theorem summable_and_tsum_nat_of_summable_monicIrred {h : ℕ → ℝ}
    (hs : Summable (fun P : MonicIrred Fq => |h P.1.natDegree|)) :
    Summable (fun d : ℕ => (piPoly Fq d : ℝ) * h d) ∧
      ∑' P : MonicIrred Fq, h P.1.natDegree = ∑' d : ℕ, (piPoly Fq d : ℝ) * h d := by
  classical
  have hs_abs : Summable (fun d : ℕ => (piPoly Fq d : ℝ) * |h d|) := by
    refine summable_of_sum_range_le (c := ∑' P : MonicIrred Fq, |h P.1.natDegree|)
      (fun d => by positivity) fun N => ?_
    have hsub : ∑ d ∈ Finset.range N, (piPoly Fq d : ℝ) * |h d| =
        ∑ P ∈ monicIrredUpTo Fq N, |h P.1.natDegree| -
          (if N = 0 then 0 else (piPoly Fq N : ℝ) * |h N|) := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · rw [ite_eq_right hN]
        have hIcc : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have hup := sum_monicIrredUpTo_of_natDegree (Fq := Fq) N (fun d => |h d|)
        have h0 : ∑ d ∈ Finset.range (N + 1), (piPoly Fq d : ℝ) * |h d| =
            ∑ d ∈ Finset.Icc 1 N, (piPoly Fq d : ℝ) * |h d| := by
          rw [hIcc, Finset.sum_insert (by simp), piPoly_zero, Nat.cast_zero, zero_mul, zero_add]
        rw [hup, ← h0, Finset.sum_range_succ, add_sub_cancel_right]
    have hle := hs.sum_le_tsum (monicIrredUpTo Fq N) fun P _ => abs_nonneg _
    have hnn : 0 ≤ (if N = 0 then 0 else (piPoly Fq N : ℝ) * |h N|) := by split_ifs <;> positivity
    linarith
  have hs_h : Summable (fun d : ℕ => (piPoly Fq d : ℝ) * h d) :=
    Summable.of_norm_bounded hs_abs fun d => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hs_P : Summable (fun P : MonicIrred Fq => h P.1.natDegree) := hs.of_abs
  have ht1 : Tendsto (fun M => ∑ P ∈ monicIrredUpTo Fq M, h P.1.natDegree)
      atTop (𝓝 (∑' P : MonicIrred Fq, h P.1.natDegree)) :=
    hs_P.hasSum.comp tendsto_monicIrredUpTo
  have ht2 : Tendsto (fun M => ∑ P ∈ monicIrredUpTo Fq M, h P.1.natDegree)
      atTop (𝓝 (∑' d : ℕ, (piPoly Fq d : ℝ) * h d)) := by
    have heq : ∀ M : ℕ, ∑ P ∈ monicIrredUpTo Fq M, h P.1.natDegree =
        ∑ d ∈ Finset.range (M + 1), (piPoly Fq d : ℝ) * h d := fun M => by
      have hIcc : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [sum_monicIrredUpTo_of_natDegree, hIcc, Finset.sum_insert (by simp),
        piPoly_zero, Nat.cast_zero, zero_mul, zero_add]
    simp_rw [heq]
    exact (hs_h.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact ⟨hs_h, tendsto_nhds_unique ht1 ht2⟩

/-- Bound on a geometric tail of `∑' P : MonicIrred Fq` above degree `M`. -/
theorem tsum_monicIrred_tail_pow_inv_sq_le (M : ℕ) :
    ∑' P : MonicIrred Fq,
        (if M < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) ≤
      2 * ((Nat.card Fq : ℝ) ^ M)⁻¹ := by
  let g : ℕ → ℝ := fun d => if M < d then ((Nat.card Fq : ℝ) ^ d)⁻¹ ^ 2 else 0
  have hg_nn : ∀ d, 0 ≤ g d := fun d => by dsimp only [g]; split_ifs <;> positivity
  have hs_abs : Summable (fun P : MonicIrred Fq => |g P.1.natDegree|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun P => ?_)
      (summable_polyNorm_inv_sq_monicIrred (Fq := Fq))
    rw [abs_of_nonneg (hg_nn _)]
    dsimp only [g]; split_ifs
    · rw [polyNorm_monicIrred_eq_pow]
    · positivity
  have hcast :
      (∑' P : MonicIrred Fq,
        (if M < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0)) =
      ∑' P : MonicIrred Fq, g P.1.natDegree :=
    tsum_congr fun P => by dsimp only [g]; split_ifs <;> simp [polyNorm_monicIrred_eq_pow]
  obtain ⟨hs_d, htsum⟩ := summable_and_tsum_nat_of_summable_monicIrred (Fq := Fq) hs_abs
  rw [hcast, htsum]
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := card_fq_ge_two
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := card_fq_pos
  have hqinv_lt : (Nat.card Fq : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable (fun k : ℕ =>
      (((Nat.card Fq : ℝ) ^ M)⁻¹ * (Nat.card Fq : ℝ)⁻¹) * ((Nat.card Fq : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hqinv_lt).mul_left _
  have hs_tail : Summable (fun k : ℕ => (piPoly Fq (k + M + 1) : ℝ) * g (k + M + 1)) :=
    hs_d.comp_injective fun a b h => Nat.add_right_cancel (Nat.add_right_cancel h)
  have hsplit_zero : ∑' d : ℕ, (piPoly Fq d : ℝ) * g d =
      ∑' k : ℕ, (piPoly Fq (k + M + 1) : ℝ) * g (k + M + 1) := by
    rw [← hs_d.sum_add_tsum_nat_add (M + 1)]
    have hzero : ∑ d ∈ Finset.range (M + 1), (piPoly Fq d : ℝ) * g d = 0 :=
      Finset.sum_eq_zero fun d hd => by
        dsimp only [g]; rw [ite_eq_right (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))),
          mul_zero]
    rw [hzero, zero_add]
    exact tsum_congr fun k => by rw [show k + (M + 1) = k + M + 1 by omega]
  have hshift : ∑' k : ℕ, (piPoly Fq (k + M + 1) : ℝ) * g (k + M + 1) ≤
      ∑' k : ℕ, (((Nat.card Fq : ℝ) ^ M)⁻¹ * (Nat.card Fq : ℝ)⁻¹) *
        ((Nat.card Fq : ℝ)⁻¹) ^ k := by
    refine hs_tail.tsum_le_tsum (fun k => ?_) hgeom
    dsimp only [g]; rw [ite_eq_left (by omega)]
    have h1 : (1 : ℕ) ≤ k + M + 1 := by omega
    have hpi : (piPoly Fq (k + M + 1) : ℝ) ≤ (Nat.card Fq : ℝ) ^ (k + M + 1) := by
      have := nat_mul_piPoly_le (F := Fq) h1
      have h2 : (piPoly Fq (k + M + 1) : ℝ) ≤
          ((k + M + 1 : ℕ) : ℝ) * (piPoly Fq (k + M + 1) : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h1)
      exact h2.trans (by exact_mod_cast this)
    have hne : (Nat.card Fq : ℝ) ^ (k + M + 1) ≠ 0 := by positivity
    calc (piPoly Fq (k + M + 1) : ℝ) * ((Nat.card Fq : ℝ) ^ (k + M + 1))⁻¹ ^ 2
        ≤ (Nat.card Fq : ℝ) ^ (k + M + 1) * ((Nat.card Fq : ℝ) ^ (k + M + 1))⁻¹ ^ 2 := by gcongr
      _ = ((Nat.card Fq : ℝ) ^ (k + M + 1))⁻¹ := by
          rw [sq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = (((Nat.card Fq : ℝ) ^ M)⁻¹ * (Nat.card Fq : ℝ)⁻¹) * ((Nat.card Fq : ℝ)⁻¹) ^ k := by
          rw [show k + M + 1 = M + 1 + k by omega, pow_add, pow_add, mul_inv, mul_inv, pow_one,
            inv_pow]
  have hgeom_val : ∑' k : ℕ, (((Nat.card Fq : ℝ) ^ M)⁻¹ * (Nat.card Fq : ℝ)⁻¹) *
      ((Nat.card Fq : ℝ)⁻¹) ^ k =
      ((Nat.card Fq : ℝ) ^ M)⁻¹ * ((Nat.card Fq : ℝ)⁻¹ * (1 - (Nat.card Fq : ℝ)⁻¹)⁻¹) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqinv_lt, mul_assoc]
  have hqinv : (Nat.card Fq : ℝ)⁻¹ * (1 - (Nat.card Fq : ℝ)⁻¹)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hqinv_lt)]
    have : (Nat.card Fq : ℝ)⁻¹ ≤ 1 / 2 := by simpa using inv_anti₀ (by norm_num) hq2
    linarith
  calc ∑' d : ℕ, (piPoly Fq d : ℝ) * g d
      = ∑' k : ℕ, (piPoly Fq (k + M + 1) : ℝ) * g (k + M + 1) := hsplit_zero
    _ ≤ ∑' k : ℕ, (((Nat.card Fq : ℝ) ^ M)⁻¹ * (Nat.card Fq : ℝ)⁻¹) *
          ((Nat.card Fq : ℝ)⁻¹) ^ k := hshift
    _ = ((Nat.card Fq : ℝ) ^ M)⁻¹ * ((Nat.card Fq : ℝ)⁻¹ * (1 - (Nat.card Fq : ℝ)⁻¹)⁻¹) :=
        hgeom_val
    _ ≤ ((Nat.card Fq : ℝ) ^ M)⁻¹ * 2 := mul_le_mul_of_nonneg_left hqinv (by positivity)
    _ = 2 * ((Nat.card Fq : ℝ) ^ M)⁻¹ := by ring

end DegreeShells

/-! ### 2. Second and Third Derivative Estimates (`Eq. (4.10)`) -/

section SecondAndThirdDeriv

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma tilted_cumulants_id {w0 w ea eb a b E : ℝ}
    (hE_eq : E = w0 + w * ea + w * eb) (hE : E ≠ 0) :
    let p0 := w0 / E
    let pp := (w * ea) / E
    let pm := (w * eb) / E
    let μ := (w * (a * ea + b * eb)) / E
    p0 + pp + pm = 1 ∧ μ = pp * a + pm * b ∧
      (w * (a ^ 2 * ea + b ^ 2 * eb) * E - (w * (a * ea + b * eb)) ^ 2) / E ^ 2 =
        p0 * (0 - μ) ^ 2 + pp * (a - μ) ^ 2 + pm * (b - μ) ^ 2 ∧
      (w * (a ^ 3 * ea + b ^ 3 * eb) * E ^ 2 -
          3 * (w * (a * ea + b * eb)) * (w * (a ^ 2 * ea + b ^ 2 * eb)) * E +
          2 * (w * (a * ea + b * eb)) ^ 3) / E ^ 3 =
        p0 * (0 - μ) ^ 3 + pp * (a - μ) ^ 3 + pm * (b - μ) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hE]; linarith
  · field_simp [hE]
  · field_simp [hE]; rw [hE_eq]; ring
  · field_simp [hE]; rw [hE_eq]; ring

private lemma logEPRealDeriv2_eq_tilted (r : ℝ) (P : MonicIrred Fq) :
    let p : ℝ := (polyNorm P.1 : ℝ)
    let w : ℝ := p / (2 * (p + 1))
    let a : ℝ := -Real.log (1 - p⁻¹)
    let b : ℝ := -Real.log (1 + p⁻¹)
    let p0 : ℝ := (1 / (p + 1)) / EPReal Fq r P
    let pp : ℝ := (w * (1 - p⁻¹) ^ (-r)) / EPReal Fq r P
    let pm : ℝ := (w * (1 + p⁻¹) ^ (-r)) / EPReal Fq r P
    let μ : ℝ := logEPRealDeriv1 Fq r P
    p0 + pp + pm = 1 ∧ μ = pp * a + pm * b ∧
      logEPRealDeriv2 Fq r P = p0 * (0 - μ) ^ 2 + pp * (a - μ) ^ 2 + pm * (b - μ) ^ 2 ∧
      logEPRealDeriv3 Fq r P = p0 * (0 - μ) ^ 3 + pp * (a - μ) ^ 3 + pm * (b - μ) ^ 3 := by
  intro p w a b p0 pp pm μ
  have hE : EPReal Fq r P ≠ 0 := (EPReal_pos r P).ne'
  have hE_eq : EPReal Fq r P = 1 / (p + 1) + w * (1 - p⁻¹) ^ (-r) + w * (1 + p⁻¹) ^ (-r) := by
    rw [EPReal_def]; change 1 / (p + 1) + w * ((1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r)) = _; ring
  have hid := tilted_cumulants_id (w0 := 1 / (p + 1)) (w := w)
    (ea := (1 - p⁻¹) ^ (-r)) (eb := (1 + p⁻¹) ^ (-r)) (a := a) (b := b) hE_eq hE
  have hmu_eq : μ = (w * (a * (1 - p⁻¹) ^ (-r) + b * (1 + p⁻¹) ^ (-r))) / EPReal Fq r P := by
    dsimp only [μ]; rw [logEPRealDeriv1_def, epRealDeriv1_def]
  refine ⟨hid.1, hmu_eq.symm ▸ hid.2.1, ?_, ?_⟩
  · rw [logEPRealDeriv2_def, epRealDeriv2_def, epRealDeriv1_def]
    simpa only [← hmu_eq] using hid.2.2.1
  · rw [logEPRealDeriv3_def, epRealDeriv3_def, epRealDeriv2_def, epRealDeriv1_def]
    simpa only [← hmu_eq] using hid.2.2.2

private lemma two_mul_inv_le_log_one_add_and_sub {p : ℝ} (hp : 2 ≤ p) :
    p⁻¹ / 2 ≤ Real.log (1 + p⁻¹) ∧ p⁻¹ ≤ -Real.log (1 - p⁻¹) ∧
      -Real.log (1 - p⁻¹) ≤ 2 * p⁻¹ ∧ Real.log (1 + p⁻¹) ≤ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p⁻¹ := by
    rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have h2p : 0 < 1 + p⁻¹ := by positivity
  have hp_inv : p⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hp_inv_nn : 0 ≤ p⁻¹ := (inv_pos.mpr hp0).le
  have hlog_add_lo : p⁻¹ / 2 ≤ Real.log (1 + p⁻¹) := by
    have h1 : (1 - p⁻¹ / 2)⁻¹ ≤ 1 + p⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hprod : 0 ≤ p⁻¹ * (1 - p⁻¹) := mul_nonneg hp_inv_nn (by linarith)
      nlinarith only [hprod]
    have h2 : p⁻¹ / 2 ≤ -Real.log (1 - p⁻¹ / 2) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - p⁻¹ / 2)]
    have h3 : -Real.log (1 - p⁻¹ / 2) ≤ Real.log (1 + p⁻¹) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr (by linarith)) h1
    exact h2.trans h3
  have hlog_sub : p⁻¹ ≤ -Real.log (1 - p⁻¹) := by
    linarith [Real.log_le_sub_one_of_pos h1p]
  have hlog_sub_up : -Real.log (1 - p⁻¹) ≤ 2 * p⁻¹ := by
    have hinv : (1 - p⁻¹)⁻¹ ≤ 1 + 2 * p⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ h1p]
      have hprod : 0 ≤ p⁻¹ * (1 - 2 * p⁻¹) := mul_nonneg hp_inv_nn (by linarith)
      nlinarith only [hprod]
    calc -Real.log (1 - p⁻¹) = Real.log (1 - p⁻¹)⁻¹ := (Real.log_inv _).symm
      _ ≤ Real.log (1 + 2 * p⁻¹) := Real.log_le_log (inv_pos.mpr h1p) hinv
      _ ≤ 2 * p⁻¹ := by simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * p⁻¹)
  have hlog_add_up : Real.log (1 + p⁻¹) ≤ p⁻¹ := by
    simpa using Real.log_le_sub_one_of_pos h2p
  exact ⟨hlog_add_lo, hlog_sub, hlog_sub_up, hlog_add_up⟩

private lemma logEPRealDeriv2_and_3_le_tilted_exp (r : ℝ) (P : MonicIrred Fq) :
    logEPRealDeriv2 Fq r P ≤
        112 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 * Real.exp (-|r| / (2 * (polyNorm P.1 : ℝ))) ∧
      |logEPRealDeriv3 Fq r P| ≤
        704 * (polyNorm P.1 : ℝ)⁻¹ ^ 3 * Real.exp (-|r| / (2 * (polyNorm P.1 : ℝ))) := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : 0 < p := by linarith
  have h1p := one_sub_inv_polyNorm_pos P
  have h2p := one_add_inv_polyNorm_pos P
  obtain ⟨hb_lo, ha_lo, ha_hi, hb_hi⟩ := two_mul_inv_le_log_one_add_and_sub hp2
  set w : ℝ := p / (2 * (p + 1))
  set a : ℝ := -Real.log (1 - p⁻¹)
  set b : ℝ := -Real.log (1 + p⁻¹)
  set p0 : ℝ := (1 / (p + 1)) / EPReal Fq r P
  set pp : ℝ := (w * (1 - p⁻¹) ^ (-r)) / EPReal Fq r P
  set pm : ℝ := (w * (1 + p⁻¹) ^ (-r)) / EPReal Fq r P
  set μ : ℝ := logEPRealDeriv1 Fq r P
  obtain ⟨hsum1, hmu, hd2, hd3⟩ := logEPRealDeriv2_eq_tilted r P
  have hE_pos : 0 < EPReal Fq r P := EPReal_pos r P
  have hp0_nn : 0 ≤ p0 := by dsimp only [p0]; positivity
  have hpp_nn : 0 ≤ pp := by
    dsimp only [pp]
    exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h1p.le _)) hE_pos.le
  have hpm_nn : 0 ≤ pm := by
    dsimp only [pm]
    exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h2p.le _)) hE_pos.le
  have hpp_le1 : pp ≤ 1 := by linarith
  have hpm_le1 : pm ≤ 1 := by linarith
  have hw_ge : (1 / 3 : ℝ) ≤ w := by
    dsimp only [w]; rw [le_div_iff₀ (by positivity)]; linarith
  have ha_abs : |a| ≤ 2 * p⁻¹ := by rw [abs_of_nonneg (by linarith)]; exact ha_hi
  have hb_abs : |b| ≤ 2 * p⁻¹ := by
    rw [show b = -Real.log (1 + p⁻¹) from rfl, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith [inv_pos.mpr hp0]))]
    linarith
  have hmu_abs : |μ| ≤ 2 * p⁻¹ := by
    dsimp only [μ]; rw [hmu]
    calc |pp * a + pm * b| ≤ |pp * a| + |pm * b| := abs_add_le _ _
      _ = pp * |a| + pm * |b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpp_nn, abs_of_nonneg hpm_nn]
      _ ≤ pp * (2 * p⁻¹) + pm * (2 * p⁻¹) := by gcongr
      _ = (pp + pm) * (2 * p⁻¹) := by ring
      _ ≤ 1 * (2 * p⁻¹) := by gcongr; linarith
      _ = 2 * p⁻¹ := one_mul _
  have h0mu : |0 - μ| ≤ 4 * p⁻¹ := by rw [zero_sub, abs_neg]; linarith
  have hamu : |a - μ| ≤ 4 * p⁻¹ := (abs_sub a μ).trans (by linarith)
  have hbmu : |b - μ| ≤ 4 * p⁻¹ := (abs_sub b μ).trans (by linarith)
  have hp0_bound : p0 ≤ 2 * Real.exp (-|r| / (2 * p)) := by
    have hE_lo : (1 / 3 : ℝ) * Real.exp (|r| / (2 * p)) ≤ EPReal Fq r P := by
      have hterm : Real.exp (|r| / (2 * p)) ≤ (1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r) := by
        by_cases hr0 : 0 ≤ r
        · rw [abs_of_nonneg hr0, Real.rpow_def_of_pos h1p]
          have hle : r / (2 * p) ≤ Real.log (1 - p⁻¹) * (-r) := by
            have h1 : r / (2 * p) ≤ r * p⁻¹ := by
              rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_assoc r 2⁻¹ p⁻¹]
              have hp_inv_nn : 0 ≤ p⁻¹ := (inv_pos.mpr hp0).le
              nlinarith only [hr0, hp_inv_nn]
            have h2 : r * p⁻¹ ≤ a * r := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right ha_lo hr0
            calc r / (2 * p) ≤ a * r := h1.trans h2
              _ = Real.log (1 - p⁻¹) * (-r) := by dsimp only [a]; ring
          exact (Real.exp_le_exp.mpr hle).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg h2p.le _))
        · have hr_neg : r < 0 := lt_of_not_ge hr0
          rw [abs_of_neg hr_neg, Real.rpow_def_of_pos h2p]
          have hle : -r / (2 * p) ≤ Real.log (1 + p⁻¹) * (-r) := by
            have h1 : -r / (2 * p) = (-r) * (p⁻¹ / 2) := by ring
            rw [h1, mul_comm (Real.log (1 + p⁻¹)) (-r)]
            exact mul_le_mul_of_nonneg_left hb_lo (by linarith only [hr_neg])
          exact (Real.exp_le_exp.mpr hle).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg h1p.le _))
      have hE_ge : w * ((1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r)) ≤ EPReal Fq r P := by
        rw [EPReal_def]; change w * _ ≤ 1 / (p + 1) + w * _
        linarith only [show (0 : ℝ) ≤ 1 / (p + 1) by positivity]
      calc (1 / 3 : ℝ) * Real.exp (|r| / (2 * p))
          ≤ w * Real.exp (|r| / (2 * p)) := mul_le_mul_of_nonneg_right hw_ge (Real.exp_pos _).le
        _ ≤ w * ((1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r)) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ ≤ EPReal Fq r P := hE_ge
    dsimp only [p0]
    calc (1 / (p + 1)) / EPReal Fq r P
        ≤ (1 / 3) / ((1 / 3) * Real.exp (|r| / (2 * p))) := by
          apply div_le_div₀ (by positivity)
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hp2]
          · positivity
          · exact hE_lo
      _ = Real.exp (-|r| / (2 * p)) := by
          rw [show -|r| / (2 * p) = -(|r| / (2 * p)) by ring, Real.exp_neg]; field_simp
      _ ≤ 2 * Real.exp (-|r| / (2 * p)) := by linarith only [Real.exp_pos (-|r| / (2 * p))]
  have hratio : ((1 - p⁻¹) / (1 + p⁻¹)) ≤ Real.exp (-(1 : ℝ) / p) := by
    have h1 : 1 - p⁻¹ ≤ Real.exp (-p⁻¹) := by linarith only [Real.add_one_le_exp (-p⁻¹)]
    have h2 : 1 ≤ (1 + p⁻¹) := by linarith only [inv_pos.mpr hp0]
    calc (1 - p⁻¹) / (1 + p⁻¹) ≤ (1 - p⁻¹) / 1 := div_le_div_of_nonneg_left h1p.le zero_lt_one h2
      _ = 1 - p⁻¹ := div_one _
      _ ≤ Real.exp (-p⁻¹) := h1
      _ = Real.exp (-(1 : ℝ) / p) := by ring_nf
  have hexp_le1 : Real.exp (-|r| / (2 * p)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
      (by positivity)
  have ht0_d2 : p0 * (0 - μ) ^ 2 ≤ 32 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by
    have hsq : (0 - μ) ^ 2 ≤ 16 * p⁻¹ ^ 2 := by
      rw [← sq_abs (0 - μ)]; exact (pow_le_pow_left₀ (abs_nonneg _) h0mu 2).trans_eq (by ring)
    calc p0 * (0 - μ) ^ 2 ≤ (2 * Real.exp (-|r| / (2 * p))) * (16 * p⁻¹ ^ 2) :=
          mul_le_mul hp0_bound hsq (sq_nonneg _) (by positivity)
      _ = 32 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by ring
  have ht0_d3 : p0 * |0 - μ| ^ 3 ≤ 128 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by
    have hcb : |0 - μ| ^ 3 ≤ 64 * p⁻¹ ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) h0mu 3).trans_eq (by ring)
    calc p0 * |0 - μ| ^ 3 ≤ (2 * Real.exp (-|r| / (2 * p))) * (64 * p⁻¹ ^ 3) :=
          mul_le_mul hp0_bound hcb (by positivity) (by positivity)
      _ = 128 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by ring
  by_cases hr0 : 0 ≤ r
  · have hpm_bound : pm ≤ Real.exp (-|r| / (2 * p)) := by
      have hmul : (1 + p⁻¹) ^ (-r) ≤ (1 - p⁻¹) ^ (-r) * Real.exp (-|r| / (2 * p)) := by
        have hpow : (1 + p⁻¹) ^ (-r) / (1 - p⁻¹) ^ (-r) = ((1 - p⁻¹) / (1 + p⁻¹)) ^ r := by
          rw [Real.div_rpow h1p.le h2p.le, Real.rpow_neg h1p.le, Real.rpow_neg h2p.le, inv_div_inv]
        rw [mul_comm ((1 - p⁻¹) ^ (-r)), ← div_le_iff₀ (Real.rpow_pos_of_pos h1p (-r)), hpow]
        calc ((1 - p⁻¹) / (1 + p⁻¹)) ^ r
            ≤ (Real.exp (-(1 : ℝ) / p)) ^ r :=
              Real.rpow_le_rpow (div_nonneg h1p.le h2p.le) hratio hr0
          _ = Real.exp (-r / p) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
          _ ≤ Real.exp (-|r| / (2 * p)) := Real.exp_le_exp.mpr (by
              rw [abs_of_nonneg hr0, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
              have hp_inv_nn : 0 ≤ p⁻¹ := (inv_pos.mpr hp0).le
              nlinarith only [hr0, hp_inv_nn])
      dsimp only [pm]
      have hle_pp : w * (1 + p⁻¹) ^ (-r) / EPReal Fq r P ≤ pp * Real.exp (-|r| / (2 * p)) := by
        dsimp only [pp]
        calc w * (1 + p⁻¹) ^ (-r) / EPReal Fq r P
            ≤ w * ((1 - p⁻¹) ^ (-r) * Real.exp (-|r| / (2 * p))) / EPReal Fq r P := by gcongr
          _ = w * (1 - p⁻¹) ^ (-r) / EPReal Fq r P * Real.exp (-|r| / (2 * p)) := by ring
      exact hle_pp.trans (mul_le_of_le_one_left (Real.exp_pos _).le hpp_le1)
    have hamu_e : |a - μ| ≤ 8 * p⁻¹ * Real.exp (-|r| / (2 * p)) := by
      have heq : a - μ = p0 * a + pm * (a - b) := by
        dsimp only [μ]; rw [hmu]
        calc a - (pp * a + pm * b) = (1 - pp) * a - pm * b := by ring
          _ = (p0 + pm) * a - pm * b := by rw [← hsum1]; ring
          _ = p0 * a + pm * (a - b) := by ring
      rw [heq]
      calc |p0 * a + pm * (a - b)| ≤ |p0 * a| + |pm * (a - b)| := abs_add_le _ _
        _ = p0 * |a| + pm * |a - b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp0_nn, abs_of_nonneg hpm_nn]
        _ ≤ (2 * Real.exp (-|r| / (2 * p))) * (2 * p⁻¹) +
              Real.exp (-|r| / (2 * p)) * (4 * p⁻¹) := by
            gcongr; exact (abs_sub a b).trans (by linarith only [ha_abs, hb_abs])
        _ = 8 * p⁻¹ * Real.exp (-|r| / (2 * p)) := by ring
    have htp : pp * (a - μ) ^ 2 ≤ 64 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by
      have hsq : (a - μ) ^ 2 ≤ 64 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) ^ 2 := by
        rw [← sq_abs (a - μ)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hamu_e 2).trans_eq (by ring)
      have he2 : Real.exp (-|r| / (2 * p)) ^ 2 ≤ Real.exp (-|r| / (2 * p)) := by
        have hepos := Real.exp_pos (-|r| / (2 * p))
        nlinarith only [hepos, hexp_le1]
      calc pp * (a - μ) ^ 2 ≤ 1 * (64 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) ^ 2) :=
            mul_le_mul hpp_le1 hsq (sq_nonneg _) zero_le_one
        _ ≤ 64 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left he2 (by positivity)
    have htm : pm * (b - μ) ^ 2 ≤ 16 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by
      have hsq : (b - μ) ^ 2 ≤ 16 * p⁻¹ ^ 2 := by
        rw [← sq_abs (b - μ)]; exact (pow_le_pow_left₀ (abs_nonneg _) hbmu 2).trans_eq (by ring)
      calc pm * (b - μ) ^ 2 ≤ Real.exp (-|r| / (2 * p)) * (16 * p⁻¹ ^ 2) :=
            mul_le_mul hpm_bound hsq (sq_nonneg _) (by positivity)
        _ = 16 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hd2]; linarith only [ht0_d2, htp, htm]
    · rw [hd3]
      have htp3 : pp * |a - μ| ^ 3 ≤ 512 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by
        have hcb : |a - μ| ^ 3 ≤ 512 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) ^ 3 :=
          (pow_le_pow_left₀ (abs_nonneg _) hamu_e 3).trans_eq (by ring)
        have he3 : Real.exp (-|r| / (2 * p)) ^ 3 ≤ Real.exp (-|r| / (2 * p)) := by
          have hepos := Real.exp_pos (-|r| / (2 * p))
          have he2 : Real.exp (-|r| / (2 * p)) ^ 2 ≤ Real.exp (-|r| / (2 * p)) := by
            nlinarith only [hepos, hexp_le1]
          calc Real.exp (-|r| / (2 * p)) ^ 3 = Real.exp (-|r| / (2 * p)) ^ 2 * Real.exp _ := by ring
            _ ≤ Real.exp (-|r| / (2 * p)) * 1 := mul_le_mul he2 hexp_le1 hepos.le hepos.le
            _ = Real.exp _ := mul_one _
        calc pp * |a - μ| ^ 3 ≤ 1 * (512 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) ^ 3) :=
              mul_le_mul hpp_le1 hcb (by positivity) zero_le_one
          _ ≤ 512 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left he3 (by positivity)
      have htm3 : pm * |b - μ| ^ 3 ≤ 64 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by
        have hcb : |b - μ| ^ 3 ≤ 64 * p⁻¹ ^ 3 :=
          (pow_le_pow_left₀ (abs_nonneg _) hbmu 3).trans_eq (by ring)
        calc pm * |b - μ| ^ 3 ≤ Real.exp (-|r| / (2 * p)) * (64 * p⁻¹ ^ 3) :=
              mul_le_mul hpm_bound hcb (by positivity) (by positivity)
          _ = 64 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by ring
      calc |p0 * (0 - μ) ^ 3 + pp * (a - μ) ^ 3 + pm * (b - μ) ^ 3|
          ≤ |p0 * (0 - μ) ^ 3| + |pp * (a - μ) ^ 3| + |pm * (b - μ) ^ 3| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = p0 * |0 - μ| ^ 3 + pp * |a - μ| ^ 3 + pm * |b - μ| ^ 3 := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
              abs_of_nonneg hp0_nn, abs_of_nonneg hpp_nn, abs_of_nonneg hpm_nn]
        _ ≤ 704 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by linarith only [ht0_d3, htp3, htm3]
  · have hr_neg : r < 0 := lt_of_not_ge hr0
    have hpp_bound : pp ≤ Real.exp (-|r| / (2 * p)) := by
      have hmul : (1 - p⁻¹) ^ (-r) ≤ (1 + p⁻¹) ^ (-r) * Real.exp (-|r| / (2 * p)) := by
        have hpow : (1 - p⁻¹) ^ (-r) / (1 + p⁻¹) ^ (-r) = ((1 - p⁻¹) / (1 + p⁻¹)) ^ (-r) :=
          (Real.div_rpow h1p.le h2p.le (-r)).symm
        rw [mul_comm ((1 + p⁻¹) ^ (-r)), ← div_le_iff₀ (Real.rpow_pos_of_pos h2p (-r)), hpow]
        calc ((1 - p⁻¹) / (1 + p⁻¹)) ^ (-r)
            ≤ (Real.exp (-(1 : ℝ) / p)) ^ (-r) :=
              Real.rpow_le_rpow (div_nonneg h1p.le h2p.le) hratio (by linarith only [hr_neg])
          _ = Real.exp (r / p) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
          _ ≤ Real.exp (-|r| / (2 * p)) := Real.exp_le_exp.mpr (by
              rw [abs_of_neg hr_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
              have hp_inv_nn : 0 ≤ p⁻¹ := (inv_pos.mpr hp0).le
              nlinarith only [hr_neg, hp_inv_nn])
      dsimp only [pp]
      have hle_pm : w * (1 - p⁻¹) ^ (-r) / EPReal Fq r P ≤ pm * Real.exp (-|r| / (2 * p)) := by
        dsimp only [pm]
        calc w * (1 - p⁻¹) ^ (-r) / EPReal Fq r P
            ≤ w * ((1 + p⁻¹) ^ (-r) * Real.exp (-|r| / (2 * p))) / EPReal Fq r P := by gcongr
          _ = w * (1 + p⁻¹) ^ (-r) / EPReal Fq r P * Real.exp (-|r| / (2 * p)) := by ring
      exact hle_pm.trans (mul_le_of_le_one_left (Real.exp_pos _).le hpm_le1)
    have hbmu_e : |b - μ| ≤ 8 * p⁻¹ * Real.exp (-|r| / (2 * p)) := by
      have heq : b - μ = p0 * b + pp * (b - a) := by
        dsimp only [μ]; rw [hmu]
        calc b - (pp * a + pm * b) = (1 - pm) * b - pp * a := by ring
          _ = (p0 + pp) * b - pp * a := by rw [← hsum1]; ring
          _ = p0 * b + pp * (b - a) := by ring
      rw [heq]
      calc |p0 * b + pp * (b - a)| ≤ |p0 * b| + |pp * (b - a)| := abs_add_le _ _
        _ = p0 * |b| + pp * |b - a| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp0_nn, abs_of_nonneg hpp_nn]
        _ ≤ (2 * Real.exp (-|r| / (2 * p))) * (2 * p⁻¹) +
              Real.exp (-|r| / (2 * p)) * (4 * p⁻¹) := by
            gcongr; exact (abs_sub b a).trans (by linarith only [ha_abs, hb_abs])
        _ = 8 * p⁻¹ * Real.exp (-|r| / (2 * p)) := by ring
    have htm : pm * (b - μ) ^ 2 ≤ 64 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by
      have hsq : (b - μ) ^ 2 ≤ 64 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) ^ 2 := by
        rw [← sq_abs (b - μ)]; exact (pow_le_pow_left₀ (abs_nonneg _) hbmu_e 2).trans_eq (by ring)
      have he2 : Real.exp (-|r| / (2 * p)) ^ 2 ≤ Real.exp (-|r| / (2 * p)) := by
        have := Real.exp_pos (-|r| / (2 * p)); nlinarith only [this, hexp_le1]
      exact (mul_le_mul hpm_le1 hsq (sq_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left he2 (by positivity) |>.trans_eq (by ring))
    have htp : pp * (a - μ) ^ 2 ≤ 16 * p⁻¹ ^ 2 * Real.exp (-|r| / (2 * p)) := by
      have hsq : (a - μ) ^ 2 ≤ 16 * p⁻¹ ^ 2 := by
        rw [← sq_abs (a - μ)]; exact (pow_le_pow_left₀ (abs_nonneg _) hamu 2).trans_eq (by ring)
      exact (mul_le_mul hpp_bound hsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    refine ⟨by rw [hd2]; linarith only [ht0_d2, htp, htm], ?_⟩
    rw [hd3]
    have htm3 : pm * |b - μ| ^ 3 ≤ 512 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by
      have hcb : |b - μ| ^ 3 ≤ 512 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg _) hbmu_e 3).trans_eq (by ring)
      have he3 : Real.exp (-|r| / (2 * p)) ^ 3 ≤ Real.exp (-|r| / (2 * p)) := by
        have hepos := Real.exp_pos (-|r| / (2 * p))
        have he2 : Real.exp (-|r| / (2 * p)) ^ 2 ≤ Real.exp (-|r| / (2 * p)) := by
          nlinarith only [hepos, hexp_le1]
        exact (mul_le_mul_of_nonneg_left hexp_le1 (sq_nonneg _)).trans_eq (mul_one _) |>.trans'
          (le_of_eq (by ring)) |>.trans he2
      exact (mul_le_mul hpm_le1 hcb (by positivity) zero_le_one).trans
        (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left he3 (by positivity)).trans_eq (by ring))
    have htp3 : pp * |a - μ| ^ 3 ≤ 64 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by
      have hcb : |a - μ| ^ 3 ≤ 64 * p⁻¹ ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg _) hamu 3).trans_eq (by ring)
      exact (mul_le_mul hpp_bound hcb (by positivity) (by positivity)).trans_eq (by ring)
    calc |p0 * (0 - μ) ^ 3 + pp * (a - μ) ^ 3 + pm * (b - μ) ^ 3|
        ≤ |p0 * (0 - μ) ^ 3| + |pp * (a - μ) ^ 3| + |pm * (b - μ) ^ 3| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = p0 * |0 - μ| ^ 3 + pp * |a - μ| ^ 3 + pm * |b - μ| ^ 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
            abs_of_nonneg hp0_nn, abs_of_nonneg hpp_nn, abs_of_nonneg hpm_nn]
      _ ≤ 704 * p⁻¹ ^ 3 * Real.exp (-|r| / (2 * p)) := by linarith only [ht0_d3, htp3, htm3]

private lemma exp_neg_le_cube_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 6 / u ^ 3 := by
  have h1 : u ^ 3 / 6 ≤ Real.exp u := by
    have hpow := Real.pow_div_factorial_le_exp u hu.le 3
    norm_num at hpow
    linarith
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hu 3), inv_mul_le_iff₀ (Real.exp_pos u)]
  linarith

private lemma exp_neg_div_two_geom_sum {q : ℝ} (hq : 2 ≤ q) {R : ℝ} (hR : 2 ≤ R)
    {α : ℕ} (hα : α = 1 ∨ α = 2) :
    ∑' n : ℕ, ((q ^ (n + 1 : ℕ))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1 : ℕ)))) ≤
      98 / R ^ α := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hR0 : 0 < R := by linarith
  let f : ℕ → ℝ := fun n => (q ^ (n + 1 : ℕ))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1 : ℕ)))
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by dsimp only [f]; positivity
  have hs_f : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hqinv).comp_injective Nat.succ_injective)
    dsimp only [f]
    have hpow : (q ^ (n + 1 : ℕ))⁻¹ ^ α ≤ (q⁻¹) ^ (n + 1) := by
      rw [inv_pow, ← pow_mul, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq1.le)
        (Nat.le_mul_of_pos_right (n + 1) (by rcases hα with rfl | rfl <;> omega))
    have hexp : Real.exp (-R / (2 * q ^ (n + 1 : ℕ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR0.le) (by positivity)
    exact mul_le_of_le_one_right (by positivity) hexp |>.trans hpow
  let hi : ℕ → ℝ := fun n => if R < q ^ (n + 1) then f n else 0
  let lo : ℕ → ℝ := fun n => if q ^ (n + 1) ≤ R then f n else 0
  have hs_hi : Summable hi := Summable.of_nonneg_of_le
    (fun n => by dsimp only [hi]; split_ifs <;> positivity)
    (fun n => by dsimp only [hi]; split_ifs <;> [exact le_rfl; exact hf_nn n]) hs_f
  have hs_lo : Summable lo := Summable.of_nonneg_of_le
    (fun n => by dsimp only [lo]; split_ifs <;> positivity)
    (fun n => by dsimp only [lo]; split_ifs <;> [exact le_rfl; exact hf_nn n]) hs_f
  have hsplit : ∑' n, f n = ∑' n, hi n + ∑' n, lo n := by
    rw [← hs_hi.tsum_add hs_lo]
    refine tsum_congr fun n => ?_
    dsimp only [hi, lo]
    split_ifs with h1 h2 h2 <;> [linarith; ring; ring; linarith]
  have hhi_le : ∑' n, hi n ≤ 2 / R ^ α := by
    have hex_n : ∃ n : ℕ, R < q ^ (n + 1) := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hq1
      exact ⟨n, hn.trans_le (pow_le_pow_right₀ hq1.le (Nat.le_succ n))⟩
    let n0 : ℕ := Nat.find hex_n
    have hn0_spec : R < q ^ (n0 + 1) := Nat.find_spec hex_n
    have hg : Summable (fun j : ℕ => (q ^ (n0 + 1))⁻¹ ^ α * (q⁻¹) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
    have hhi_shift : ∑' n, hi n ≤ ∑' j : ℕ, hi (n0 + j) := by
      rw [← hs_hi.sum_add_tsum_nat_add n0]
      have hzero : ∑ n ∈ Finset.range n0, hi n = 0 := Finset.sum_eq_zero fun n hn => by
        dsimp only [hi]
        have hlt := Nat.find_min hex_n (Finset.mem_range.mp hn)
        rw [ite_eq_right hlt]
      rw [hzero, zero_add]
      exact le_of_eq (tsum_congr fun j => by dsimp only [hi]; rw [add_comm j n0])
    have hsum_j : ∑' j : ℕ, hi (n0 + j) ≤ ∑' j : ℕ, (q ^ (n0 + 1))⁻¹ ^ α * (q⁻¹) ^ j := by
      refine (hs_hi.comp_injective (add_right_injective n0)).tsum_le_tsum (fun j => ?_) hg
      dsimp only [hi]
      split_ifs with hlt
      · dsimp only [f]
        have hexp : Real.exp (-R / (2 * q ^ (n0 + j + 1))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR0.le) (by positivity)
        have hpow : (q ^ (n0 + j + 1))⁻¹ ^ α ≤ (q ^ (n0 + 1))⁻¹ ^ α * (q⁻¹) ^ j := by
          rw [show n0 + j + 1 = (n0 + 1) + j by omega, pow_add, mul_inv, mul_pow]
          have hj_le : (q ^ j)⁻¹ ^ α ≤ (q⁻¹) ^ j := by
            rw [inv_pow, ← pow_mul, ← inv_pow]
            exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq1.le)
              (Nat.le_mul_of_pos_right j (by rcases hα with rfl | rfl <;> omega))
          exact mul_le_mul_of_nonneg_left hj_le (by positivity)
        exact (mul_le_of_le_one_right (by positivity) hexp).trans hpow
      · positivity
    have hg_val : ∑' j : ℕ, (q ^ (n0 + 1))⁻¹ ^ α * (q⁻¹) ^ j ≤ 2 / R ^ α := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqinv]
      have h1q : 1 / (1 - q⁻¹) ≤ 2 := by
        rw [div_le_iff₀ (sub_pos.mpr hqinv)]
        have : q⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
        linarith
      have hqR : (q ^ (n0 + 1))⁻¹ ^ α ≤ 1 / R ^ α := by
        rw [inv_pow, one_div]
        exact inv_anti₀ (pow_pos hR0 α) (pow_le_pow_left₀ hR0.le hn0_spec.le α)
      calc (q ^ (n0 + 1))⁻¹ ^ α * (1 - q⁻¹)⁻¹
          = (q ^ (n0 + 1))⁻¹ ^ α * (1 / (1 - q⁻¹)) := by rw [one_div]
        _ ≤ (1 / R ^ α) * 2 := mul_le_mul hqR h1q (by positivity) (by positivity)
        _ = 2 / R ^ α := by ring
    exact hhi_shift.trans (hsum_j.trans hg_val)
  have hlo_le : ∑' n, lo n ≤ 96 / R ^ α := by
    have hex_k : ∃ K : ℕ, ∀ n : ℕ, q ^ (n + 1) ≤ R → n < K := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hq1
      refine ⟨N, fun n hn => ?_⟩
      by_contra hle; push Not at hle
      have : R < q ^ (n + 1) := hN.trans_le (pow_le_pow_right₀ hq1.le (by omega))
      linarith
    obtain ⟨K, hK⟩ := hex_k
    have hlo_fin : ∑' n, lo n = ∑ n ∈ Finset.range K, lo n := by
      refine tsum_eq_sum fun n hn => ?_
      dsimp only [lo]
      have hnot : ¬ q ^ (n + 1) ≤ R := fun h => hn (Finset.mem_range.mpr (hK n h))
      rw [ite_eq_right hnot]
    rw [hlo_fin]
    let S := (Finset.range K).filter (fun n => q ^ (n + 1) ≤ R)
    have hsum_S : ∑ n ∈ Finset.range K, lo n = ∑ n ∈ S, f n := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun n => q ^ (n + 1) ≤ R) lo]
      have hzero : ∑ n ∈ (Finset.range K).filter (fun n => ¬ q ^ (n + 1) ≤ R), lo n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          dsimp only [lo]; rw [ite_eq_right (Finset.mem_filter.mp hn).2]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun n hn => by
        dsimp only [lo]; rw [ite_eq_left (Finset.mem_filter.mp hn).2]
    rw [hsum_S]
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_le : q ^ (m + 1) ≤ R := (Finset.mem_filter.mp hm_mem).2
      have hterm_le : ∀ n ∈ S,
          f n ≤ (48 / R ^ α) * (q⁻¹) ^ (m - n) := fun n hn => by
        have hn_le_m : n ≤ m := Finset.le_max' S n hn
        let j := m - n
        have hqm : q ^ (n + 1) * q ^ j = q ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        let u : ℝ := R / q ^ (n + 1)
        have hqj_le_u : q ^ j ≤ u := by
          dsimp only [u]; rw [le_div_iff₀ (by positivity), mul_comm, hqm]; exact hm_le
        have hu_pos : 0 < u := div_pos hR0 (by positivity)
        have hexp_u : Real.exp (-R / (2 * q ^ (n + 1))) ≤ 48 / u ^ 3 := by
          rw [show -R / (2 * q ^ (n + 1)) = -(u / 2) by dsimp only [u]; ring]
          calc Real.exp (-(u / 2)) ≤ 6 / (u / 2) ^ 3 := exp_neg_le_cube_inv (by positivity)
            _ = 48 / u ^ 3 := by ring
        have hq_u : (q ^ (n + 1))⁻¹ = u / R := by
          dsimp only [u]; field_simp [hR0.ne', (by positivity : q ^ (n + 1) ≠ 0)]
        have hu_pow : u ^ α / u ^ 3 ≤ (q ^ j) ^ α / (q ^ j) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rcases hα with rfl | rfl
          · calc u ^ 1 * (q ^ j) ^ 3 = u * q ^ j * (q ^ j) ^ 2 := by ring
              _ ≤ u * q ^ j * u ^ 2 := by gcongr
              _ = (q ^ j) ^ 1 * u ^ 3 := by ring
          · calc u ^ 2 * (q ^ j) ^ 3 = u ^ 2 * (q ^ j) ^ 2 * q ^ j := by ring
              _ ≤ u ^ 2 * (q ^ j) ^ 2 * u := by gcongr
              _ = (q ^ j) ^ 2 * u ^ 3 := by ring
        have hqj_pow : (q ^ j) ^ α / (q ^ j) ^ 3 ≤ (q⁻¹) ^ j := by
          have hqj_ne : q ^ j ≠ 0 := by positivity
          have hqj3 : (q ^ j) ^ 3 = q ^ j * (q ^ 2) ^ j := by
            rw [← pow_mul, ← pow_mul, mul_comm j 3, ← pow_add]; congr 1; omega
          rcases hα with rfl | rfl
          · calc (q ^ j) ^ 1 / (q ^ j) ^ 3 = 1 / (q ^ 2) ^ j := by
                  rw [pow_one, hqj3]; field_simp [hqj_ne, (by positivity : (q ^ 2) ^ j ≠ 0)]
              _ = (q ^ 2)⁻¹ ^ j := by rw [one_div, inv_pow]
              _ ≤ (q⁻¹) ^ j := pow_le_pow_left₀ (by positivity)
                  (inv_anti₀ hq0 (by nlinarith [hq])) j
          · have hqj2 : (q ^ j) ^ 3 = (q ^ j) ^ 2 * q ^ j := by ring
            calc (q ^ j) ^ 2 / (q ^ j) ^ 3 = 1 / q ^ j := by
                  rw [hqj2]; field_simp [hqj_ne]
              _ = (q⁻¹) ^ j := by rw [one_div, inv_pow]
              _ ≤ (q⁻¹) ^ j := le_rfl
        dsimp only [f]
        calc (q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1)))
            ≤ (u / R) ^ α * (48 / u ^ 3) := by
              rw [hq_u]; exact mul_le_mul_of_nonneg_left hexp_u (by positivity)
          _ = (48 / R ^ α) * (u ^ α / u ^ 3) := by rw [div_pow]; ring
          _ ≤ (48 / R ^ α) * ((q ^ j) ^ α / (q ^ j) ^ 3) :=
              mul_le_mul_of_nonneg_left hu_pow (by positivity)
          _ ≤ (48 / R ^ α) * (q⁻¹) ^ j := mul_le_mul_of_nonneg_left hqj_pow (by positivity)
      have hinj : Set.InjOn (fun n => m - n) S := fun n₁ hn₁ n₂ hn₂ heq => by
        dsimp only at heq
        have h1 := Finset.le_max' S n₁ hn₁
        have h2 := Finset.le_max' S n₂ hn₂
        omega
      have hsub : S.image (fun n => m - n) ⊆ Finset.range (m + 1) :=
        Finset.image_subset_iff.mpr fun n hn =>
          Finset.mem_range.mpr (by have := Finset.le_max' S n hn; omega)
      calc ∑ n ∈ S, f n ≤ ∑ n ∈ S, (48 / R ^ α) * (q⁻¹) ^ (m - n) := Finset.sum_le_sum hterm_le
        _ = (48 / R ^ α) * ∑ n ∈ S, (q⁻¹) ^ (m - n) := (Finset.mul_sum _ _ _).symm
        _ ≤ (48 / R ^ α) * ∑ j ∈ Finset.range (m + 1), (q⁻¹) ^ j := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (48 / R ^ α) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle := (summable_geometric_of_lt_one (by positivity) hqinv).sum_le_tsum
              (Finset.range (m + 1)) fun _ _ => by positivity
            rw [tsum_geometric_of_lt_one (by positivity) hqinv] at hle
            have h1q : (1 - q⁻¹)⁻¹ ≤ 2 := by
              rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hqinv)]
              have : q⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
              linarith
            exact hle.trans h1q
        _ = 96 / R ^ α := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      positivity
  calc ∑' n, f n = ∑' n, hi n + ∑' n, lo n := hsplit
    _ ≤ 2 / R ^ α + 96 / R ^ α := add_le_add hhi_le hlo_le
    _ = 98 / R ^ α := by ring

private lemma summable_polyNorm_inv_pow_mul_exp {R : ℝ} (hR : 0 ≤ R) {α : ℕ}
    (hα : 1 ≤ α) :
    Summable (fun P : MonicIrred Fq =>
      (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun P => ?_)
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq))
  have hinv := (inv_polyNorm_pos_and_le_half P)
  have h1 : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 := by linarith [hinv.2]
  have hpow : (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) ≤ (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one hinv.1.le h1 (by omega)
  have hexp : Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) hexp).trans hpow

private lemma tsum_polyNorm_inv_pow_mul_exp_small_le {R : ℝ} (hR : 8 ≤ R) {α : ℕ}
    (hα : α = 1 ∨ α = 2) :
    let M0 : ℕ := Nat.floor ((2 / 3 : ℝ) * (Real.log R / Real.log (Nat.card Fq)))
    ∑ P ∈ monicIrredUpTo Fq M0,
        (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) ≤
      (800000000 * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) := by
  intro M0
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hR_pos : 0 < R := by linarith
  have hlR : 0 < Real.log R := Real.log_pos (by linarith)
  have hα1 : 1 ≤ α := by rcases hα with rfl | rfl <;> omega
  have hsum_le :
      ∑ P ∈ monicIrredUpTo Fq M0,
          (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) ≤
        ∑ P ∈ monicIrredUpTo Fq M0,
          Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    refine Finset.sum_le_sum fun P hP => ?_
    have hdeg := (mem_monicIrredUpTo M0).mp hP
    have hp_le : (polyNorm P.1 : ℝ) ≤ R ^ ((2 : ℝ) / 3) := by
      rw [polyNorm_monicIrred_eq_pow, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by linarith : 0 < q), Real.rpow_def_of_pos hR_pos]
      apply Real.exp_le_exp.mpr
      have h1 : (P.1.natDegree : ℝ) ≤ (2 / 3 : ℝ) * (Real.log R / Real.log q) :=
        (by exact_mod_cast hdeg : (P.1.natDegree : ℝ) ≤ (M0 : ℝ)).trans
          (Nat.floor_le (by positivity))
      calc Real.log q * (P.1.natDegree : ℝ)
          ≤ Real.log q * ((2 / 3 : ℝ) * (Real.log R / Real.log q)) :=
            mul_le_mul_of_nonneg_left h1 hlq.le
        _ = Real.log R * (2 / 3 : ℝ) := by field_simp [hlq.ne']
    have hR13 : R ^ ((1 : ℝ) / 3) ≤ R / (polyNorm P.1 : ℝ) := by
      have hp0 : 0 < (polyNorm P.1 : ℝ) := by linarith [two_le_polyNorm_monicIrred_real P]
      rw [le_div_iff₀ hp0]
      calc R ^ ((1 : ℝ) / 3) * (polyNorm P.1 : ℝ)
          ≤ R ^ ((1 : ℝ) / 3) * R ^ ((2 : ℝ) / 3) := by gcongr
        _ = R ^ ((1 : ℝ) / 3 + (2 : ℝ) / 3) := (Real.rpow_add hR_pos _ _).symm
        _ = R := by norm_num
    have hexp : Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) ≤
        Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : R ^ ((1 : ℝ) / 3) / 2 ≤ R / (2 * (polyNorm P.1 : ℝ)) := by
        calc R ^ ((1 : ℝ) / 3) / 2 ≤ (R / (polyNorm P.1 : ℝ)) / 2 :=
              div_le_div_of_nonneg_right hR13 zero_le_two
          _ = R / (2 * (polyNorm P.1 : ℝ)) := by ring
      rw [show -R / (2 * (polyNorm P.1 : ℝ)) = -(R / (2 * (polyNorm P.1 : ℝ))) by ring,
        show -(R ^ ((1 : ℝ) / 3)) / 2 = -(R ^ ((1 : ℝ) / 3) / 2) by ring]
      exact neg_le_neg h1
    have hpow : (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) ≤ (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
      have hinv := inv_polyNorm_pos_and_le_half P
      exact pow_le_pow_of_le_one hinv.1.le (by linarith [hinv.2]) (by omega)
    calc (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ)))
        ≤ (polyNorm P.1 : ℝ)⁻¹ ^ 2 * Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
  rw [← Finset.mul_sum] at hsum_le
  have htsum_sq_le : (∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2) ≤ 2 := by
    have h0 := tsum_monicIrred_tail_pow_inv_sq_le (Fq := Fq) 0
    simp only [pow_zero, inv_one, mul_one] at h0
    exact (tsum_congr fun P => (ite_eq_left P.2.2.natDegree_pos).symm).trans_le h0
  have hsmall_le :
      ∑ P ∈ monicIrredUpTo Fq M0,
          (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) ≤
        Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) * 2 :=
    hsum_le.trans (mul_le_mul_of_nonneg_left
      (((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).sum_le_tsum (monicIrredUpTo Fq M0)
        fun _ _ => by positivity).trans htsum_sq_le) (Real.exp_pos _).le)
  have hexp_R : Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) ≤ 200000000 / R ^ 3 := by
    have hu : 0 ≤ R ^ ((1 : ℝ) / 3) / 2 := by positivity
    have hpow := Real.pow_div_factorial_le_exp (R ^ ((1 : ℝ) / 3) / 2) hu 9
    have hrc : (R ^ ((1 : ℝ) / 3)) ^ 9 = R ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
    have h9 : ((R ^ ((1 : ℝ) / 3) / 2) ^ 9 : ℝ) / (Nat.factorial 9 : ℝ) = R ^ 3 / 185794560 := by
      rw [div_pow, hrc, show (Nat.factorial 9 : ℝ) = 362880 by norm_num]; ring
    rw [h9] at hpow
    rw [show -(R ^ ((1 : ℝ) / 3)) / 2 = -(R ^ ((1 : ℝ) / 3) / 2) by ring, Real.exp_neg]
    calc (Real.exp (R ^ ((1 : ℝ) / 3) / 2))⁻¹ ≤ (R ^ 3 / 185794560)⁻¹ :=
          inv_anti₀ (by positivity) hpow
      _ = 185794560 / R ^ 3 := inv_div _ _
      _ ≤ 200000000 / R ^ 3 := by gcongr; norm_num
  have hlogq_ge : 1 / 2 ≤ Real.log q := by
    have : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
    linarith [Real.log_two_gt_d9]
  have hlR_le : R ^ α * Real.log R ≤ R ^ 3 := by
    have h1 : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR_pos]
    rcases hα with rfl | rfl
    · calc R ^ 1 * Real.log R ≤ R * R := by rw [pow_one]; gcongr
        _ ≤ R * R * R := by nlinarith
        _ = R ^ 3 := by ring
    · calc R ^ 2 * Real.log R ≤ R ^ 2 * R := by gcongr
        _ = R ^ 3 := by ring
  calc ∑ P ∈ monicIrredUpTo Fq M0,
          (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ)))
      ≤ Real.exp (-(R ^ ((1 : ℝ) / 3)) / 2) * 2 := hsmall_le
    _ ≤ (200000000 / R ^ 3) * 2 := by gcongr
    _ = 400000000 / R ^ 3 := by ring
    _ ≤ 400000000 / (R ^ α * Real.log R) := by gcongr
    _ ≤ (800000000 * Real.log q) / (R ^ α * Real.log R) := by gcongr; nlinarith

private lemma tsum_polyNorm_inv_pow_mul_exp_tail_le {R : ℝ} (hR : 8 ≤ R) {α : ℕ}
    (hα : α = 1 ∨ α = 2) :
    let M0 : ℕ := Nat.floor ((2 / 3 : ℝ) * (Real.log R / Real.log (Nat.card Fq)))
    ∑' P : MonicIrred Fq, (if M0 < P.1.natDegree then
        (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) else 0) ≤
      (200 * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) := by
  intro M0
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hR2 : 2 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hlR : 0 < Real.log R := Real.log_pos (by linarith)
  have hα1 : 1 ≤ α := by rcases hα with rfl | rfl <;> omega
  have hM0_add1 : (2 / 3 : ℝ) * (Real.log R / Real.log q) < (M0 + 1 : ℝ) :=
    Nat.lt_floor_add_one _
  let g : ℕ → ℝ := fun d => if M0 < d then (q ^ d)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * q ^ d)) else 0
  have hg_nn : ∀ d, 0 ≤ g d := fun d => by dsimp only [g]; split_ifs <;> positivity
  have hs_abs : Summable (fun P : MonicIrred Fq => |g P.1.natDegree|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun P => ?_)
      (summable_polyNorm_inv_pow_mul_exp (Fq := Fq) hR_pos.le hα1)
    rw [abs_of_nonneg (hg_nn _)]
    dsimp only [g]; split_ifs
    · rw [polyNorm_monicIrred_eq_pow]
    · positivity
  have hcast :
      (∑' P : MonicIrred Fq, if M0 < P.1.natDegree then
        (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) else 0) =
      ∑' P : MonicIrred Fq, g P.1.natDegree :=
    tsum_congr fun P => by dsimp only [g, q]; split_ifs <;> simp [polyNorm_monicIrred_eq_pow]
  obtain ⟨hs_d, htsum_d⟩ := summable_and_tsum_nat_of_summable_monicIrred (Fq := Fq) hs_abs
  rw [hcast, htsum_d]
  have hshift : ∑' d : ℕ, (piPoly Fq d : ℝ) * g d =
      ∑' n : ℕ, (piPoly Fq (n + 1) : ℝ) * g (n + 1) := by
    rw [← hs_d.sum_add_tsum_nat_add 1, Finset.sum_range_one, piPoly_zero, Nat.cast_zero,
      zero_mul, zero_add]
  have hs_shift : Summable (fun n : ℕ => (piPoly Fq (n + 1) : ℝ) * g (n + 1)) :=
    hs_d.comp_injective Nat.succ_injective
  have hs_geom_n : Summable (fun n : ℕ => ((3 / 2 : ℝ) * Real.log q / Real.log R) *
      ((q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1))))) := by
    refine (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < q))).comp_injective
          Nat.succ_injective)).mul_left _
    have hexp : Real.exp (-R / (2 * q ^ (n + 1))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR_pos.le) (by positivity))
    have hpow : (q ^ (n + 1))⁻¹ ^ α ≤ (q⁻¹) ^ (n + 1) := by
      rw [inv_pow, ← pow_mul, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
        (Nat.le_mul_of_pos_right (n + 1) hα1)
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hpow
  rw [hshift]
  have hle_n : ∑' n : ℕ, (piPoly Fq (n + 1) : ℝ) * g (n + 1) ≤
      ∑' n : ℕ, ((3 / 2 : ℝ) * Real.log q / Real.log R) *
        ((q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1)))) := by
    refine hs_shift.tsum_le_tsum (fun n => ?_) hs_geom_n
    dsimp only [g]; split_ifs with hn
    · have hd1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hpi : (piPoly Fq (n + 1) : ℝ) ≤ q ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        have hcast : ((n + 1 : ℕ) : ℝ) * (piPoly Fq (n + 1) : ℝ) ≤
            (Nat.card Fq : ℝ) ^ (n + 1) := by
          exact_mod_cast nat_mul_piPoly_le (F := Fq) hd1
        change ((n + 1 : ℕ) : ℝ) * (piPoly Fq (n + 1) : ℝ) ≤ q ^ (n + 1) at hcast
        rw [le_div_iff₀ (by positivity), mul_comm]; exact hcast
      have hdeg_inv : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log q / Real.log R := by
        have h1 : (2 / 3 : ℝ) * (Real.log R / Real.log q) < ((n + 1 : ℕ) : ℝ) :=
          hM0_add1.trans_le (by exact_mod_cast hn)
        rw [div_le_div_iff₀ (by positivity) hlR]
        have := mul_lt_mul_of_pos_right h1 hlq
        field_simp [hlq.ne'] at this; linarith
      have hqd_ne : q ^ (n + 1) ≠ 0 := by positivity
      calc (piPoly Fq (n + 1) : ℝ) *
            ((q ^ (n + 1))⁻¹ ^ (α + 1) * Real.exp (-R / (2 * q ^ (n + 1))))
          ≤ (q ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
              ((q ^ (n + 1))⁻¹ ^ (α + 1) * Real.exp (-R / (2 * q ^ (n + 1)))) := by gcongr
        _ = (1 / ((n + 1 : ℕ) : ℝ)) *
              ((q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1)))) := by
              rw [pow_succ' ((q ^ (n + 1))⁻¹) α]
              calc (q ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
                    (((q ^ (n + 1))⁻¹ * (q ^ (n + 1))⁻¹ ^ α) *
                      Real.exp (-R / (2 * q ^ (n + 1))))
                  = (q ^ (n + 1) * (q ^ (n + 1))⁻¹) * (1 / ((n + 1 : ℕ) : ℝ)) *
                      ((q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1)))) := by ring
                _ = (1 / ((n + 1 : ℕ) : ℝ)) *
                      ((q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1)))) := by
                      rw [mul_inv_cancel₀ hqd_ne, one_mul]
        _ ≤ ((3 / 2 : ℝ) * Real.log q / Real.log R) *
              ((q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1)))) := by gcongr
    · rw [mul_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hlq.le) hlR.le) (by positivity)
  calc ∑' n : ℕ, (piPoly Fq (n + 1) : ℝ) * g (n + 1)
      ≤ ((3 / 2 : ℝ) * Real.log q / Real.log R) * ∑' n : ℕ,
          (q ^ (n + 1))⁻¹ ^ α * Real.exp (-R / (2 * q ^ (n + 1))) := hle_n.trans_eq tsum_mul_left
    _ ≤ ((3 / 2 : ℝ) * Real.log q / Real.log R) * (98 / R ^ α) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_two_geom_sum hq2 hR2 hα) (by positivity)
    _ = (147 * Real.log q) / (R ^ α * Real.log R) := by ring
    _ ≤ (200 * Real.log q) / (R ^ α * Real.log R) := by gcongr; norm_num

private lemma tsum_polyNorm_inv_pow_mul_exp_le {R : ℝ} (hR : 8 ≤ R) {α : ℕ}
    (hα : α = 1 ∨ α = 2) :
    ∑' P : MonicIrred Fq,
        (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) ≤
      (1000000000 * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) := by
  classical
  have hR_pos : 0 < R := by linarith
  have hα1 : 1 ≤ α := by rcases hα with rfl | rfl <;> omega
  let M0 : ℕ := Nat.floor ((2 / 3 : ℝ) * (Real.log R / Real.log (Nat.card Fq)))
  have hs_main := summable_polyNorm_inv_pow_mul_exp (Fq := Fq) hR_pos.le hα1
  let front : MonicIrred Fq → ℝ := fun P =>
    if P.1.natDegree ≤ M0 then
      (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) else 0
  let tail : MonicIrred Fq → ℝ := fun P =>
    if M0 < P.1.natDegree then
      (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) else 0
  have hs_front : Summable front :=
    hs_main.of_nonneg_of_le (fun P => by dsimp only [front]; split_ifs <;> positivity)
      (fun P => by dsimp only [front]; split_ifs <;> [exact le_rfl; positivity])
  have hs_tail : Summable tail :=
    hs_main.of_nonneg_of_le (fun P => by dsimp only [tail]; split_ifs <;> positivity)
      (fun P => by dsimp only [tail]; split_ifs <;> [exact le_rfl; positivity])
  have hfront_eq : ∑' P : MonicIrred Fq, front P = ∑ P ∈ monicIrredUpTo Fq M0,
      (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) := by
    rw [tsum_eq_sum (s := monicIrredUpTo Fq M0) fun P hP => by
      dsimp only [front]; rw [mem_monicIrredUpTo, not_le] at hP
      exact ite_eq_right (not_le_of_gt hP)]
    exact Finset.sum_congr rfl fun P hP => by
      dsimp only [front]; exact ite_eq_left ((mem_monicIrredUpTo M0).mp hP)
  have hadd : ∀ P : MonicIrred Fq,
      (polyNorm P.1 : ℝ)⁻¹ ^ (α + 1) * Real.exp (-R / (2 * (polyNorm P.1 : ℝ))) =
        front P + tail P := fun P => by
    dsimp only [front, tail]; by_cases h : P.1.natDegree ≤ M0
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
  rw [tsum_congr hadd, hs_front.tsum_add hs_tail, hfront_eq]
  have hsm := tsum_polyNorm_inv_pow_mul_exp_small_le (Fq := Fq) hR hα
  have htl := tsum_polyNorm_inv_pow_mul_exp_tail_le (Fq := Fq) hR hα
  have hlq : 0 ≤ Real.log (Nat.card Fq) := log_card_fq_pos'.le
  have hlR : 0 ≤ Real.log R := (Real.log_pos (by linarith)).le
  calc _ ≤ (800000000 * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) +
        (200 * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) := add_le_add hsm htl
    _ = ((800000000 + 200) * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) := by ring
    _ ≤ (1000000000 * Real.log (Nat.card Fq)) / (R ^ α * Real.log R) := by gcongr; norm_num

private lemma curlyLRealDeriv2_upper_of_eight_le {y : ℝ} (hy : 8 ≤ |y|) :
    curlyLRealDeriv2 Fq y ≤
      (112 * 1000000000 * Real.log (Nat.card Fq)) / (|y| * Real.log |y|) := by
  have hs_dom : Summable (fun P : MonicIrred Fq =>
      112 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 * Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ)))) := by
    simpa [pow_succ, mul_assoc] using
      (summable_polyNorm_inv_pow_mul_exp (Fq := Fq) (abs_nonneg y) le_rfl).mul_left 112
  have hs := (summable_logEPRealDeriv2 (Fq := Fq) y).tsum_le_tsum
    (fun P => (logEPRealDeriv2_and_3_le_tilted_exp y P).1) hs_dom
  rw [curlyLRealDeriv2_def]
  have hle : ∑' P : MonicIrred Fq, 112 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 *
      Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ))) = 112 * ∑' P : MonicIrred Fq,
        (polyNorm P.1 : ℝ)⁻¹ ^ (1 + 1) * Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ))) := by
    rw [← tsum_mul_left]; exact tsum_congr fun P => by ring
  have hb := tsum_polyNorm_inv_pow_mul_exp_le (Fq := Fq) hy (Or.inl rfl)
  rw [pow_one] at hb
  exact (hs.trans_eq hle).trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

private lemma curlyLRealDeriv3_upper_of_eight_le {y : ℝ} (hy : 8 ≤ |y|) :
    |curlyLRealDeriv3 Fq y| ≤
      (704 * 1000000000 * Real.log (Nat.card Fq)) / (|y| ^ 2 * Real.log |y|) := by
  have hs_n : Summable (fun P : MonicIrred Fq => |logEPRealDeriv3 Fq y P|) := by
    simpa [Real.norm_eq_abs] using (summable_logEPRealDeriv3 (Fq := Fq) y).norm
  have hs_dom : Summable (fun P : MonicIrred Fq =>
      704 * (polyNorm P.1 : ℝ)⁻¹ ^ 3 * Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ)))) := by
    simpa [pow_succ, mul_assoc] using
      (summable_polyNorm_inv_pow_mul_exp (Fq := Fq) (abs_nonneg y) (by decide : 1 ≤ 2)).mul_left
        704
  have hs := hs_n.tsum_le_tsum (fun P => (logEPRealDeriv2_and_3_le_tilted_exp y P).2) hs_dom
  have htri : |curlyLRealDeriv3 Fq y| ≤ ∑' P : MonicIrred Fq, |logEPRealDeriv3 Fq y P| := by
    rw [curlyLRealDeriv3_def]
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (summable_logEPRealDeriv3 (Fq := Fq) y).norm
  have hle : ∑' P : MonicIrred Fq, 704 * (polyNorm P.1 : ℝ)⁻¹ ^ 3 *
      Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ))) = 704 * ∑' P : MonicIrred Fq,
        (polyNorm P.1 : ℝ)⁻¹ ^ (2 + 1) * Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ))) := by
    rw [← tsum_mul_left]; exact tsum_congr fun P => by ring
  have hb := tsum_polyNorm_inv_pow_mul_exp_le (Fq := Fq) hy (Or.inr rfl)
  exact ((htri.trans hs).trans_eq hle).trans
    ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

private lemma curlyLRealDeriv2_lower_of_ge_q {y : ℝ} (hy8 : 8 ≤ |y|)
    (hyq : (Nat.card Fq : ℝ) ≤ |y|) :
    (Real.log (Nat.card Fq) / (4 * 9 * 289 * 100 * (Nat.card Fq : ℝ) ^ 2)) /
        (|y| * Real.log |y|) ≤
      curlyLRealDeriv2 Fq y := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set R : ℝ := |y|
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := card_fq_pos
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hR_pos : 0 < R := by linarith
  have hlR : 0 < Real.log R := Real.log_pos (by linarith)
  let k : ℕ := Nat.log (Nat.card Fq) (Nat.floor R)
  have hq_le_fl : Nat.card Fq ≤ Nat.floor R := Nat.le_floor (by exact_mod_cast hyq)
  have hfl_ne : Nat.floor R ≠ 0 :=
    (lt_of_lt_of_le (Finite.one_lt_card (α := Fq)).bot_lt hq_le_fl).ne'
  have hk1 : 1 ≤ k :=
    Nat.le_log_of_pow_le (Finite.one_lt_card (α := Fq)) (by simpa only [pow_one] using hq_le_fl)
  let d : ℕ := k + 1
  have hd1 : 1 ≤ d := by omega
  have hqd_lo : R < q ^ d := by
    have h1 : Nat.floor R < Nat.card Fq ^ (k + 1) :=
      Nat.lt_pow_succ_log_self (Finite.one_lt_card (α := Fq)) (Nat.floor R)
    have h2 : R < (Nat.floor R : ℝ) + 1 := Nat.lt_floor_add_one R
    have h3 : (Nat.floor R : ℝ) + 1 ≤ (Nat.card Fq ^ (k + 1) : ℕ) := by exact_mod_cast h1
    calc R < (Nat.floor R : ℝ) + 1 := h2
      _ ≤ ((Nat.card Fq ^ d : ℕ) : ℝ) := h3
      _ = q ^ d := by push_cast; rfl
  have hqd_hi : q ^ d ≤ q * R := by
    have h1 : (Nat.card Fq ^ k : ℝ) ≤ (Nat.floor R : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self (Nat.card Fq) hfl_ne
    have h2 : q ^ k ≤ R := h1.trans (Nat.floor_le hR_pos.le)
    calc q ^ d = q * q ^ k := by dsimp only [d]; rw [pow_succ']
      _ ≤ q * R := mul_le_mul_of_nonneg_left h2 hq0.le
  have hd_le : (d : ℝ) ≤ 2 * (Real.log R / Real.log q) := by
    have hqk_le : (k : ℝ) ≤ Real.log R / Real.log q := by
      rw [le_div_iff₀ hlq]
      have h1_nat : (Nat.card Fq ^ k : ℝ) ≤ (Nat.floor R : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self (Nat.card Fq) hfl_ne
      have h1 : q ^ k ≤ R := h1_nat.trans (Nat.floor_le hR_pos.le)
      calc (k : ℝ) * Real.log q = Real.log (q ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log R := Real.log_le_log (by positivity) h1
    have h1k : (d : ℝ) ≤ 2 * (k : ℝ) := by
      have : k + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    linarith
  have hexp2_lt8 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hexp_neg4 : (1 / 100 : ℝ) ≤ Real.exp (-4) := by
    have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_pos 1]
    have he4 : Real.exp 4 = (Real.exp 1 ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h62 : Real.exp 4 ≤ 100 := by rw [he4]; nlinarith [sq_nonneg (Real.exp 1)]
    rw [show (-4 : ℝ) = -(4 : ℝ) by ring, Real.exp_neg]
    exact (inv_anti₀ (Real.exp_pos 4) h62).trans_eq' (by norm_num)
  have hsingle : ∀ P ∈ monicIrredOfNatDegree Fq d,
      (Real.exp (-4) / (9 * 289)) * (q ^ d)⁻¹ ^ 2 ≤ logEPRealDeriv2 Fq y P := fun P hP => by
    have hdeg := (mem_monicIrredOfNatDegree d).mp hP
    have hp_eq : (polyNorm P.1 : ℝ) = q ^ d := by rw [polyNorm_monicIrred_eq_pow, hdeg]
    set p : ℝ := (polyNorm P.1 : ℝ)
    have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
    have hp0 : 0 < p := by linarith
    have h1p := one_sub_inv_polyNorm_pos P
    have h2p := one_add_inv_polyNorm_pos P
    obtain ⟨hb_lo, ha_lo, ha_hi, hb_hi⟩ := two_mul_inv_le_log_one_add_and_sub hp2
    set w0 : ℝ := 1 / (p + 1)
    set w : ℝ := p / (2 * (p + 1))
    set a : ℝ := -Real.log (1 - p⁻¹)
    set b : ℝ := -Real.log (1 + p⁻¹)
    set ea : ℝ := (1 - p⁻¹) ^ (-y)
    set eb : ℝ := (1 + p⁻¹) ^ (-y)
    have hw_ge : (1 / 3 : ℝ) ≤ w := by dsimp only [w]; rw [le_div_iff₀ (by positivity)]; linarith
    have hw_le : w ≤ 1 := by dsimp only [w]; rw [div_le_one (by positivity)]; linarith
    have hw0_le : w0 ≤ 1 := by dsimp only [w0]; rw [div_le_one (by positivity)]; linarith
    have hpR : R < p := by rw [hp_eq]; exact hqd_lo
    have hRy_p : R * p⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp0]; exact hpR.le
    have ha_y_le : |Real.log (1 - p⁻¹) * (-y)| ≤ 2 := by
      rw [abs_mul, abs_neg, show |Real.log (1 - p⁻¹)| = a by
        dsimp only [a]; rw [← abs_neg (Real.log (1 - p⁻¹)), abs_of_nonneg (by linarith)]]
      calc a * R ≤ (2 * p⁻¹) * R := mul_le_mul_of_nonneg_right ha_hi hR_pos.le
        _ = 2 * (R * p⁻¹) := by ring
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := mul_one 2
    have hb_y_le : |Real.log (1 + p⁻¹) * (-y)| ≤ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [inv_pos.mpr hp0]))]
      calc Real.log (1 + p⁻¹) * R ≤ p⁻¹ * R := mul_le_mul_of_nonneg_right hb_hi hR_pos.le
        _ = R * p⁻¹ := mul_comm _ _
        _ ≤ 1 := hRy_p
        _ ≤ 2 := by norm_num
    have hea_lo : Real.exp (-2) ≤ ea := by
      dsimp only [ea]; rw [Real.rpow_def_of_pos h1p]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp ha_y_le).1])
    have hea_hi : ea ≤ Real.exp 2 := by
      dsimp only [ea]; rw [Real.rpow_def_of_pos h1p]
      exact Real.exp_le_exp.mpr (abs_le.mp ha_y_le).2
    have heb_lo : Real.exp (-2) ≤ eb := by
      dsimp only [eb]; rw [Real.rpow_def_of_pos h2p]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb_y_le).1])
    have heb_hi : eb ≤ Real.exp 2 := by
      dsimp only [eb]; rw [Real.rpow_def_of_pos h2p]
      exact Real.exp_le_exp.mpr (abs_le.mp hb_y_le).2
    have hE_hi : EPReal Fq y P ≤ 17 := by
      rw [EPReal_def]
      change w0 + w * (ea + eb) ≤ 17
      calc w0 + w * (ea + eb) ≤ 1 + 1 * (8 + 8) := by
            have : ea ≤ 8 := hea_hi.trans hexp2_lt8.le
            have : eb ≤ 8 := heb_hi.trans hexp2_lt8.le
            nlinarith [hw_le, hw0_le, Real.exp_pos (-2)]
        _ = 17 := by norm_num
    have hnum_ge : (1 / 9 : ℝ) * p⁻¹ ^ 2 * Real.exp (-4) ≤
        epRealDeriv2 Fq y P * EPReal Fq y P - epRealDeriv1 Fq y P ^ 2 := by
      have halg : epRealDeriv2 Fq y P * EPReal Fq y P - epRealDeriv1 Fq y P ^ 2 =
          w0 * w * (a ^ 2 * ea + b ^ 2 * eb) + w ^ 2 * (a - b) ^ 2 * (ea * eb) := by
        rw [epRealDeriv2_def, epRealDeriv1_def, EPReal_def]
        change (w * (a ^ 2 * ea + b ^ 2 * eb)) * (w0 + w * (ea + eb)) -
            (w * (a * ea + b * eb)) ^ 2 = _
        ring
      have hw0_pos : 0 ≤ w0 * w * (a ^ 2 * ea + b ^ 2 * eb) := by
        have : 0 < ea := Real.exp_pos (-2) |>.trans_le hea_lo
        have : 0 < eb := Real.exp_pos (-2) |>.trans_le heb_lo
        dsimp only [w0, w]; positivity
      have hab_ge : p⁻¹ ≤ a - b := by
        have hb_neg : b ≤ 0 := by
          dsimp only [b]; linarith [Real.log_nonneg (by linarith [inv_pos.mpr hp0] : 1 ≤ 1 + p⁻¹)]
        linarith
      have hab_sq : p⁻¹ ^ 2 ≤ (a - b) ^ 2 := pow_le_pow_left₀ (by positivity) hab_ge 2
      have heab : Real.exp (-4) ≤ ea * eb := by
        have he4 : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
          rw [← Real.exp_add]; norm_num
        rw [he4]; exact mul_le_mul hea_lo heb_lo (Real.exp_pos _).le (by positivity)
      have hw_sq : (1 / 9 : ℝ) ≤ w ^ 2 := by
        calc (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 := by norm_num
          _ ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hw_ge 2
      rw [halg]
      calc (1 / 9 : ℝ) * p⁻¹ ^ 2 * Real.exp (-4)
          ≤ w ^ 2 * (a - b) ^ 2 * (ea * eb) := by gcongr
        _ ≤ w0 * w * (a ^ 2 * ea + b ^ 2 * eb) + w ^ 2 * (a - b) ^ 2 * (ea * eb) := by
            linarith only [hw0_pos]
    rw [logEPRealDeriv2_def]
    have hp_inv_eq : p⁻¹ ^ 2 = (q ^ d)⁻¹ ^ 2 := by rw [hp_eq]
    have hnum_nn : 0 ≤ epRealDeriv2 Fq y P * EPReal Fq y P - epRealDeriv1 Fq y P ^ 2 :=
      le_trans (by positivity) hnum_ge
    calc (Real.exp (-4) / (9 * 289)) * (q ^ d)⁻¹ ^ 2
        = ((1 / 9 : ℝ) * p⁻¹ ^ 2 * Real.exp (-4)) / 289 := by rw [hp_inv_eq]; ring
      _ ≤ (epRealDeriv2 Fq y P * EPReal Fq y P - epRealDeriv1 Fq y P ^ 2) / 289 :=
          div_le_div_of_nonneg_right hnum_ge (by norm_num)
      _ ≤ (epRealDeriv2 Fq y P * EPReal Fq y P - epRealDeriv1 Fq y P ^ 2) / EPReal Fq y P ^ 2 :=
          div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos (EPReal_pos y P))
            (by nlinarith [hE_hi, (EPReal_pos y P)])
  have hsum_d := (summable_logEPRealDeriv2 (Fq := Fq) y).sum_le_tsum (monicIrredOfNatDegree Fq d)
    fun P _ => (logEPRealDeriv2_pos y P).le
  have hsum_ge : (piPoly Fq d : ℝ) * ((Real.exp (-4) / (9 * 289)) * (q ^ d)⁻¹ ^ 2) ≤
      ∑ P ∈ monicIrredOfNatDegree Fq d, logEPRealDeriv2 Fq y P := by
    have h1 := Finset.sum_le_sum hsingle
    rw [Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul] at h1
    exact h1
  have hpi_ge := piPoly_ge_pow_div_four_mul (Fq := Fq) hd1
  have hqd_ne : q ^ d ≠ 0 := by positivity
  have hnum_cmp : Real.log q / (4 * 9 * 289 * 100 * q ^ 2) ≤
      Real.exp (-4) * Real.log q / (4 * 9 * 289 * 2 * q) := by
    have hq_sq : 2 * q ≤ q ^ 2 := by nlinarith [hq2]
    have hden_cmp : 4 * 9 * 289 * (2 * q) ≤ 4 * 9 * 289 * q ^ 2 :=
      mul_le_mul_of_nonneg_left hq_sq (by norm_num)
    calc Real.log q / (4 * 9 * 289 * 100 * q ^ 2)
        = (1 / 100) * Real.log q / (4 * 9 * 289 * q ^ 2) := by ring
      _ ≤ Real.exp (-4) * Real.log q / (4 * 9 * 289 * q ^ 2) := by gcongr
      _ ≤ Real.exp (-4) * Real.log q / (4 * 9 * 289 * (2 * q)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_cmp
      _ = Real.exp (-4) * Real.log q / (4 * 9 * 289 * 2 * q) := by ring
  have hden_le : (d : ℝ) * q ^ d ≤ 2 * q * R * (Real.log R / Real.log q) := by
    calc (d : ℝ) * q ^ d ≤ (2 * (Real.log R / Real.log q)) * (q * R) :=
          mul_le_mul hd_le hqd_hi (by positivity) (by positivity)
      _ = 2 * q * R * (Real.log R / Real.log q) := by ring
  calc (Real.log q / (4 * 9 * 289 * 100 * q ^ 2)) / (R * Real.log R)
      ≤ (Real.exp (-4) * Real.log q / (4 * 9 * 289 * 2 * q)) / (R * Real.log R) :=
        div_le_div_of_nonneg_right hnum_cmp (by positivity)
    _ = (Real.exp (-4) / (4 * 9 * 289)) / (2 * q * R * (Real.log R / Real.log q)) := by
        field_simp [hlq.ne', hlR.ne', hq0.ne', hR_pos.ne']
    _ ≤ (Real.exp (-4) / (4 * 9 * 289)) / ((d : ℝ) * q ^ d) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ = (q ^ d / (4 * (d : ℝ))) * ((Real.exp (-4) / (9 * 289)) * (q ^ d)⁻¹ ^ 2) := by
        rw [inv_pow, sq]; field_simp [hqd_ne]
    _ ≤ (piPoly Fq d : ℝ) * ((Real.exp (-4) / (9 * 289)) * (q ^ d)⁻¹ ^ 2) := by gcongr
    _ ≤ ∑ P ∈ monicIrredOfNatDegree Fq d, logEPRealDeriv2 Fq y P := hsum_ge
    _ ≤ curlyLRealDeriv2 Fq y := by rw [curlyLRealDeriv2_def]; exact hsum_d

private lemma continuous_curlyLRealDeriv2 : Continuous (curlyLRealDeriv2 Fq) :=
  continuous_iff_continuousAt.mpr fun r =>
    (hasDerivAt_curlyLRealDeriv2 (Fq := Fq) r).continuousAt

private lemma tsum_polyNorm_inv_sq_le_two :
    (∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2) ≤ 2 := by
  have h0 := tsum_monicIrred_tail_pow_inv_sq_le (Fq := Fq) 0
  simp only [pow_zero, inv_one, mul_one] at h0
  exact (tsum_congr fun P => (ite_eq_left P.2.2.natDegree_pos).symm).trans_le h0

private lemma curlyLRealDeriv2_le_224 (y : ℝ) : curlyLRealDeriv2 Fq y ≤ 224 := by
  have hterm : ∀ P : MonicIrred Fq,
      logEPRealDeriv2 Fq y P ≤ 112 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := fun P => by
    have hexp : Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by positivity))
    exact (logEPRealDeriv2_and_3_le_tilted_exp y P).1.trans
      (mul_le_of_le_one_right (by positivity) hexp)
  have hs2 := (summable_logEPRealDeriv2 (Fq := Fq) y).tsum_le_tsum
    hterm ((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left 112)
  rw [curlyLRealDeriv2_def]
  calc ∑' P : MonicIrred Fq, logEPRealDeriv2 Fq y P
      ≤ 112 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := hs2.trans_eq tsum_mul_left
    _ ≤ 112 * 2 := mul_le_mul_of_nonneg_left tsum_polyNorm_inv_sq_le_two (by norm_num)
    _ = 224 := by norm_num

private lemma abs_curlyLRealDeriv3_le_1408 (y : ℝ) : |curlyLRealDeriv3 Fq y| ≤ 1408 := by
  have hs_n : Summable (fun P : MonicIrred Fq => |logEPRealDeriv3 Fq y P|) := by
    simpa [Real.norm_eq_abs] using (summable_logEPRealDeriv3 (Fq := Fq) y).norm
  have htri : |curlyLRealDeriv3 Fq y| ≤ ∑' P : MonicIrred Fq, |logEPRealDeriv3 Fq y P| := by
    rw [curlyLRealDeriv3_def]
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (summable_logEPRealDeriv3 (Fq := Fq) y).norm
  have hterm : ∀ P : MonicIrred Fq, |logEPRealDeriv3 Fq y P| ≤ 704 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
    fun P => by
      have hb := (logEPRealDeriv2_and_3_le_tilted_exp y P).2
      have hinv := inv_polyNorm_pos_and_le_half P
      have hp3 : (polyNorm P.1 : ℝ)⁻¹ ^ 3 ≤ (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
        (pow_le_pow_of_le_one hinv.1.le (by linarith [hinv.2]) (by decide : 2 ≤ 3))
      have hexp : Real.exp (-|y| / (2 * (polyNorm P.1 : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by positivity))
      exact hb.trans (mul_le_of_le_one_right (by positivity) hexp |>.trans (by gcongr))
  have hs := hs_n.tsum_le_tsum hterm
    ((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left 704)
  calc |curlyLRealDeriv3 Fq y|
      ≤ ∑' P : MonicIrred Fq, |logEPRealDeriv3 Fq y P| := htri
    _ ≤ 704 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := hs.trans_eq tsum_mul_left
    _ ≤ 704 * 2 := mul_le_mul_of_nonneg_left tsum_polyNorm_inv_sq_le_two (by norm_num)
    _ = 1408 := by norm_num

end SecondAndThirdDeriv

section AsymptoticBounds

/-- **`Proposition 4.2` (`Eq. (4.10)`, `\mathcal{L}''`)**:
there exist `0 < c₁ ≤ c₂` such that for all `y : ℝ` with `3 ≤ |y|`,
`c₁ / (|y| * Real.log |y|) ≤ curlyLRealDeriv2 Fq y ≤ c₂ / (|y| * Real.log |y|)`. -/
theorem curlyLRealDeriv2_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      c₁ / (|y| * Real.log |y|) ≤ curlyLRealDeriv2 Fq y ∧
        curlyLRealDeriv2 Fq y ≤ c₂ / (|y| * Real.log |y|) := by
  let R0 : ℝ := max 8 (Nat.card Fq : ℝ)
  let c₁_big : ℝ := Real.log (Nat.card Fq) / (4 * 9 * 289 * 100 * (Nat.card Fq : ℝ) ^ 2)
  let c₂_big : ℝ := 112 * 1000000000 * Real.log (Nat.card Fq)
  have hR0_8 : 8 ≤ R0 := le_max_left _ _
  have hR0_q : (Nat.card Fq : ℝ) ≤ R0 := le_max_right _ _
  have hc1_pos : 0 < c₁_big := by
    have := log_card_fq_pos' (Fq := Fq); have := card_fq_pos (Fq := Fq); positivity
  have hc2_pos : 0 < c₂_big := by have := log_card_fq_pos' (Fq := Fq); positivity
  let K : Set ℝ := Set.Icc (-R0) (-3) ∪ Set.Icc 3 R0
  have hK_cp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨3, Or.inr ⟨le_rfl, by linarith⟩⟩
  obtain ⟨y_min, _, hy_min⟩ := hK_cp.exists_isMinOn hK_ne
    (continuous_curlyLRealDeriv2 (Fq := Fq)).continuousOn
  have hmin_pos : 0 < curlyLRealDeriv2 Fq y_min := curlyLRealDeriv2_pos (Fq := Fq) y_min
  let m0 : ℝ := curlyLRealDeriv2 Fq y_min
  let c₁_small : ℝ := m0 * 3 * Real.log 3
  let c₂_small : ℝ := 224 * R0 * Real.log R0
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlR0 : 0 < Real.log R0 := Real.log_pos (by linarith)
  have hc1_sm_pos : 0 < c₁_small := by positivity
  refine ⟨min c₁_big c₁_small, max c₂_big (max c₂_small (min c₁_big c₁_small)),
    lt_min hc1_pos hc1_sm_pos, le_trans (le_max_right _ _) (le_max_right _ _), fun y hy => ?_⟩
  have hy_pos : 0 < |y| := by linarith
  have hly_pos : 0 < Real.log |y| := Real.log_pos (by linarith)
  by_cases hyR0 : R0 ≤ |y|
  · have hy8 : 8 ≤ |y| := hR0_8.trans hyR0
    have hyq : (Nat.card Fq : ℝ) ≤ |y| := hR0_q.trans hyR0
    refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (curlyLRealDeriv2_lower_of_ge_q hy8 hyq)
    · exact (curlyLRealDeriv2_upper_of_eight_le hy8).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hy_lt : |y| ≤ R0 := (lt_of_not_ge hyR0).le
    have hy_mem : y ∈ K := by
      rcases abs_le.mp hy_lt with ⟨hlo, hhi⟩
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy; exact Or.inr ⟨hy, hhi⟩
      · rw [abs_of_neg hy0] at hy; exact Or.inl ⟨hlo, by linarith⟩
    have hm0_le : m0 ≤ curlyLRealDeriv2 Fq y := hy_min hy_mem
    have hl3_le : Real.log 3 ≤ Real.log |y| := Real.log_le_log (by norm_num) hy
    have hly_le : Real.log |y| ≤ Real.log R0 := Real.log_le_log hy_pos hy_lt
    have h_small_prod : 3 * Real.log 3 ≤ |y| * Real.log |y| := by gcongr
    have h_big_prod : |y| * Real.log |y| ≤ R0 * Real.log R0 := by gcongr
    refine ⟨?_, ?_⟩
    · calc min c₁_big c₁_small / (|y| * Real.log |y|)
          ≤ c₁_small / (|y| * Real.log |y|) := by gcongr; exact min_le_right _ _
        _ ≤ (m0 * (|y| * Real.log |y|)) / (|y| * Real.log |y|) := by
            gcongr; dsimp only [c₁_small]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h_small_prod hmin_pos.le
        _ = m0 := mul_div_cancel_right₀ _ (mul_pos hy_pos hly_pos).ne'
        _ ≤ curlyLRealDeriv2 Fq y := hm0_le
    · calc curlyLRealDeriv2 Fq y ≤ 224 := curlyLRealDeriv2_le_224 y
        _ = (224 * (|y| * Real.log |y|)) / (|y| * Real.log |y|) :=
            (mul_div_cancel_right₀ _ (mul_pos hy_pos hly_pos).ne').symm
        _ ≤ c₂_small / (|y| * Real.log |y|) := by
            gcongr; dsimp only [c₂_small]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h_big_prod (by norm_num)
        _ ≤ max c₂_big (max c₂_small (min c₁_big c₁_small)) / (|y| * Real.log |y|) := by
            gcongr; exact (le_max_left _ _).trans (le_max_right _ _)

/-- **`Proposition 4.2` (`Eq. (4.10)`, `\mathcal{L}'''`)**:
there exists `0 < c₃` such that for all `y : ℝ` with `3 ≤ |y|`,
`|curlyLRealDeriv3 Fq y| ≤ c₃ / (|y| ^ 2 * Real.log |y|)`. -/
theorem curlyLRealDeriv3_isBigO (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ y : ℝ, 3 ≤ |y| →
      |curlyLRealDeriv3 Fq y| ≤ c₃ / (|y| ^ 2 * Real.log |y|) := by
  let c₃_big : ℝ := 704 * 1000000000 * Real.log (Nat.card Fq)
  let c₃_small : ℝ := 1408 * 64 * Real.log 8
  have hc3_big : 0 < c₃_big := by have := log_card_fq_pos' (Fq := Fq); positivity
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hc3_small : 0 < c₃_small := by dsimp only [c₃_small]; positivity
  refine ⟨max c₃_big c₃_small, lt_max_of_lt_left hc3_big, fun y hy => ?_⟩
  have hy_pos : 0 < |y| := by linarith
  have hly_pos : 0 < Real.log |y| := Real.log_pos (by linarith)
  by_cases hy8 : 8 ≤ |y|
  · exact (curlyLRealDeriv3_upper_of_eight_le hy8).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hy_lt : |y| ≤ 8 := (lt_of_not_ge hy8).le
    have hly_le : Real.log |y| ≤ Real.log 8 := Real.log_le_log hy_pos hy_lt
    have hsq_le : |y| ^ 2 ≤ 64 := by nlinarith
    have h_prod : |y| ^ 2 * Real.log |y| ≤ 64 * Real.log 8 := by gcongr
    calc |curlyLRealDeriv3 Fq y| ≤ 1408 := abs_curlyLRealDeriv3_le_1408 y
      _ = (1408 * (|y| ^ 2 * Real.log |y|)) / (|y| ^ 2 * Real.log |y|) :=
          (mul_div_cancel_right₀ _ (mul_pos (sq_pos_of_pos hy_pos) hly_pos).ne').symm
      _ ≤ c₃_small / (|y| ^ 2 * Real.log |y|) := by
          gcongr
          dsimp only [c₃_small]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h_prod (by norm_num)
      _ ≤ max c₃_big c₃_small / (|y| ^ 2 * Real.log |y|) := by gcongr; exact le_max_right _ _

/-- Lower-tail analogue of `curlyLRealDeriv2_asymp` for `\mathcal{L}_{\Psi}''(y)`. -/
theorem curlyLPsiRealDeriv2_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      c₁ / (|y| * Real.log |y|) ≤ curlyLPsiRealDeriv2 Fq y ∧
        curlyLPsiRealDeriv2 Fq y ≤ c₂ / (|y| * Real.log |y|) := by
  obtain ⟨c₁, c₂, hc1, hc12, h⟩ := curlyLRealDeriv2_asymp Fq
  refine ⟨c₁, c₂, hc1, hc12, fun y hy => ?_⟩
  rw [curlyLPsiRealDeriv2_def]
  simpa [abs_neg] using h (-y) (by simpa [abs_neg] using hy)

/-- Lower-tail analogue of `curlyLRealDeriv3_isBigO` for `\mathcal{L}_{\Psi}'''(y)`. -/
theorem curlyLPsiRealDeriv3_isBigO (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ y : ℝ, 3 ≤ |y| →
      |curlyLPsiRealDeriv3 Fq y| ≤ c₃ / (|y| ^ 2 * Real.log |y|) := by
  obtain ⟨c₃, hc3, h⟩ := curlyLRealDeriv3_isBigO Fq
  refine ⟨c₃, hc3, fun y hy => ?_⟩
  rw [curlyLPsiRealDeriv3_def, abs_neg]
  simpa [abs_neg] using h (-y) (by simpa [abs_neg] using hy)

end AsymptoticBounds

end Papers.arxiv_1804_09847
