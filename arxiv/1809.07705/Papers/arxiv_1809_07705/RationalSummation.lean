/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mabud Ali Sarkar, "On
   convergence and rational summation of power series in p-adic field", arXiv:1809.07705 (v9),
   https://arxiv.org/abs/1809.07705. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_1809_07705.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Rational Summation of Generalized Binomial and Hyperfactorial Series

This module formalizes Theorems 4.6, 4.7, and 4.8 of Absos Ali Shaikh and Mabud Ali Sarkar,
*On convergence and rational summation of power series in p-adic field* (`arXiv:1809.07705v9`,
Section 4).

## Main declarations

* `erratum_thm_4_6_counterexample`: counterexample ($p = 7, N = 3, u = 2, v = 1$) showing that the
  congruence $u^N \equiv v^N \pmod p$ in Theorem 4.6 ensures $p$-adic convergence of
  $B(1/N, p, (u/v)^N - 1)$ but does not force its sum to lie in $\mathbb{Q}$.
* `thm_4_6_padic`, `thm_4_6_real`: sharp repaired versions of Theorem 4.6 over $\mathbb{Q}_p$
  (under $u \equiv v \pmod p$) and over $\mathbb{R}$ (with exact sign handling for even vs. odd
  $N$).
* `padicBinomialEval`, `thm_4_7_rational_sum_transfer`: transfer of rational binomial values across
  primes $v', v$ under $|\pm c - 1|_v < 1$ (Theorem 4.7).
* `phiTerm`, `phiPolyTerm`, `thm_4_8_real`, `thm_4_8_padic`: everywhere convergence over
  $\mathbb{R}$ and $\mathbb{Q}_p$ of the hyperfactorial series
  $\phi_{\gamma, \delta}^{\epsilon, q}$ (Theorem 4.8).
-/

@[expose] public section

namespace Papers.arxiv_1809_07705

open scoped Topology
open Filter

/-! ### Helper lemmas for $p$-adic binomial evaluation and root uniqueness -/

private lemma padic_norm_add_eq_max_of_ne {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (h : ‖a‖ ≠ ‖b‖) : ‖a + b‖ = max ‖a‖ ‖b‖ := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [max_eq_right hlt.le]
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans_eq (max_eq_right hlt.le)) ?_
    have hb : ‖b‖ ≤ max ‖a + b‖ ‖-a‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (a + b) (-a)
    rw [norm_neg] at hb
    exact (le_max_iff.mp hb).resolve_right (not_le_of_gt hlt)
  · rw [max_eq_left hgt.le]
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans_eq (max_eq_left hgt.le)) ?_
    have ha : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rw [norm_neg] at ha
    exact (le_max_iff.mp ha).resolve_right (not_le_of_gt hgt)

private lemma norm_finset_sum_le_one_of_padicInt {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ_[p]) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma norm_tsum_le_one_of_padicInt {p : ℕ} [Fact p.Prime] {f : ℕ → ℚ_[p]}
    (hf_sum : Summable f) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑' n, f n‖ ≤ 1 := by
  refine le_of_tendsto' hf_sum.hasSum.tendsto_sum_nat.norm fun N ↦ ?_
  exact norm_finset_sum_le_one_of_padicInt _ _ fun n _ ↦ hf n

private lemma map_padicIntBinomialSeries {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) :
    (padicIntBinomialSeries p b).map (algebraMap ℤ_[p] ℚ_[p]) =
      genBinomialSeries ℚ_[p] (b : ℚ_[p]) := by
  ext n
  rw [PowerSeries.coeff_map]
  change ((padicIntBinomialSeries p b).coeff n : ℚ_[p]) =
    (genBinomialSeries ℚ_[p] (b : ℚ_[p])).coeff n
  rw [coe_coeff_padicIntBinomialSeries, genBinomialSeries_def, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one]

private lemma binomialSeries_onOpenDisc_of_padicInt {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) :
    (genBinomialSeries ℚ_[p] (b : ℚ_[p])).OnOpenDisc 1 := by
  rw [← map_padicIntBinomialSeries]
  exact lemma_4_1_onOpenDisc p (padicIntBinomialSeries p b)

private lemma binomialSeries_evalAt_pow_nat {p : ℕ} [Fact p.Prime] (b : ℤ_[p])
    {x : ℚ_[p]} (hx : ‖x‖ < 1) (m : ℕ) :
    ((genBinomialSeries ℚ_[p] (b : ℚ_[p])).evalAt x) ^ m =
      (genBinomialSeries ℚ_[p] (((m : ℤ_[p]) * b : ℤ_[p]) : ℚ_[p])).evalAt x := by
  induction m with
  | zero =>
    simp [genBinomialSeries_def, PowerSeries.binomialSeries_zero, PowerSeries.evalAt_one]
  | succ m ih =>
    rw [pow_succ, ih,
      ← (binomialSeries_onOpenDisc_of_padicInt ((m : ℤ_[p]) * b)).evalAt_mul
        (binomialSeries_onOpenDisc_of_padicInt b) hx]
    congr 1
    simp only [genBinomialSeries_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast, PowerSeries.binomialSeries_add]

private noncomputable def ratDivNatPadicInt {p : ℕ} [Fact p.Prime] (r : ℤ) {s : ℕ}
    (hps : ¬(p ∣ s)) : ℤ_[p] :=
  (r : ℤ_[p]) * (((PadicInt.isUnit_natCast_iff.mpr hps).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

private lemma coe_ratDivNatPadicInt {p : ℕ} [Fact p.Prime] (r : ℤ) {s : ℕ} (hps : ¬(p ∣ s)) :
    (ratDivNatPadicInt r hps : ℚ_[p]) = (r : ℚ_[p]) / (s : ℚ_[p]) := by
  have hu : ((PadicInt.isUnit_natCast_iff.mpr hps).unit : ℤ_[p]) = (s : ℤ_[p]) :=
    IsUnit.unit_spec _
  have hs_ne : (s : ℚ_[p]) ≠ 0 := by
    intro h0
    have h1 : (s : ℤ_[p]) = 0 := PadicInt.coe_eq_zero.mp (by simpa using h0)
    have hunit := PadicInt.isUnit_natCast_iff.mpr hps
    rw [h1] at hunit
    exact not_isUnit_zero hunit
  have hinv_mul : ((((PadicInt.isUnit_natCast_iff.mpr hps).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
      (s : ℚ_[p]) = 1 := by
    calc
      ((((PadicInt.isUnit_natCast_iff.mpr hps).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (s : ℚ_[p])
          = ((((PadicInt.isUnit_natCast_iff.mpr hps).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
              (((PadicInt.isUnit_natCast_iff.mpr hps).unit : ℤ_[p]) : ℚ_[p]) := by
                rw [hu, PadicInt.coe_natCast]
      _ = ((((PadicInt.isUnit_natCast_iff.mpr hps).unit⁻¹ *
              (PadicInt.isUnit_natCast_iff.mpr hps).unit : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
                rw [Units.val_mul, PadicInt.coe_mul]
      _ = 1 := by simp
  rw [eq_div_iff hs_ne, ratDivNatPadicInt, PadicInt.coe_mul, mul_assoc, hinv_mul,
    mul_one, PadicInt.coe_intCast]

private lemma binomialSeries_evalAt_int {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ < 1)
    (r : ℤ) :
    (genBinomialSeries ℚ_[p] (r : ℚ_[p])).evalAt x = (1 + x) ^ r := by
  have hnat : ∀ k : ℕ, (genBinomialSeries ℚ_[p] (k : ℚ_[p])).evalAt x = (1 + x) ^ k := by
    intro k
    have h1 : (genBinomialSeries ℚ_[p] (1 : ℚ_[p])).evalAt x = 1 + x := by
      have hs0 : HasSum (fun n ↦ (if n = 0 then (1 : ℚ_[p]) else 0)) 1 := by
        simpa using hasSum_single (0 : ℕ) (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn)
      have hs1 : HasSum (fun n ↦ (if n = 1 then x else 0)) x := by
        simpa using hasSum_single (1 : ℕ) (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn)
      have hterm : (fun n ↦ (genBinomialSeries ℚ_[p] (1 : ℚ_[p])).coeff n * x ^ n) =
          fun n ↦ (if n = 0 then (1 : ℚ_[p]) else 0) + (if n = 1 then x else 0) := by
        ext n
        rw [genBinomialSeries_def, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
        rcases n with _ | _ | n
        · simp
        · simp
        · have hch : Ring.choose (1 : ℚ_[p]) (n + 2) = 0 := by
            have hc := Ring.choose_natCast (R := ℚ_[p]) 1 (n + 2)
            simpa [Nat.choose_eq_zero_of_lt (by omega : 1 < n + 2)] using hc
          simp [hch]
      have hdisc1 : (genBinomialSeries ℚ_[p] (1 : ℚ_[p])).OnOpenDisc 1 := by
        simpa using binomialSeries_onOpenDisc_of_padicInt (1 : ℤ_[p])
      rw [← (hdisc1.hasSum_evalAt hx).tsum_eq]
      simpa [smul_eq_mul, hterm] using (hs0.add hs1).tsum_eq
    have hpow := binomialSeries_evalAt_pow_nat (1 : ℤ_[p]) hx k
    simp only [PadicInt.coe_one] at hpow
    rw [mul_one, PadicInt.coe_natCast] at hpow
    rw [← hpow, h1]
  rcases Int.eq_nat_or_neg r with ⟨k, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat k
  · simp only [Int.cast_neg, Int.cast_natCast]
    have hm : (genBinomialSeries ℚ_[p] (-(k : ℚ_[p]))).OnOpenDisc 1 := by
      convert binomialSeries_onOpenDisc_of_padicInt (-(k : ℤ_[p])) using 2
      simp
    have hp_disc : (genBinomialSeries ℚ_[p] (k : ℚ_[p])).OnOpenDisc 1 := by
      convert binomialSeries_onOpenDisc_of_padicInt (k : ℤ_[p]) using 2
      simp
    have hprod : (genBinomialSeries ℚ_[p] (-(k : ℚ_[p]))).evalAt x *
        (genBinomialSeries ℚ_[p] (k : ℚ_[p])).evalAt x = 1 := by
      rw [← hm.evalAt_mul hp_disc hx]
      simp only [genBinomialSeries_def, ← PowerSeries.binomialSeries_add, neg_add_cancel,
        PowerSeries.binomialSeries_zero]
      exact PowerSeries.evalAt_one x
    have hk_eq : (genBinomialSeries ℚ_[p] (k : ℚ_[p])).evalAt x = (1 + x) ^ k := hnat k
    rw [hk_eq] at hprod
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left hprod

private lemma binomialSeries_evalAt_pow_eq_one_add_zpow {p : ℕ} [Fact p.Prime]
    {r : ℤ} {s : ℕ} (hs : s ≠ 0) (hps : ¬(p ∣ s)) {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    ((genBinomialSeries ℚ_[p] ((r : ℚ_[p]) / (s : ℚ_[p]))).evalAt x) ^ s = (1 + x) ^ r := by
  rw [← coe_ratDivNatPadicInt r hps, binomialSeries_evalAt_pow_nat _ hx s,
    PadicInt.coe_mul, PadicInt.coe_natCast, coe_ratDivNatPadicInt]
  have hs_ne : (s : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hs
  rw [mul_div_cancel₀ _ hs_ne]
  exact binomialSeries_evalAt_int hx r

private lemma norm_binomialSeries_evalAt_sub_one_lt_one {p : ℕ} [Fact p.Prime] (b : ℤ_[p])
    {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    ‖(genBinomialSeries ℚ_[p] (b : ℚ_[p])).evalAt x - 1‖ < 1 := by
  have hsum : Summable (fun n ↦ Ring.choose (b : ℚ_[p]) n * x ^ n) := by
    simpa using lemma_4_1_summable_of_padicInt_powerSeries p (padicIntBinomialSeries p b) hx
  have htail_sum : Summable (fun n ↦ Ring.choose (b : ℚ_[p]) (n + 1) * x ^ n) := by
    have hshift := (summable_nat_add_iff 1).mpr hsum
    have hfac : (fun n ↦ Ring.choose (b : ℚ_[p]) (n + 1) * x ^ (n + 1)) =
        fun n ↦ x * (Ring.choose (b : ℚ_[p]) (n + 1) * x ^ n) := by
      ext n
      rw [pow_succ']
      ring
    rw [hfac] at hshift
    by_cases hx0 : x = 0
    · subst hx0
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp [Finset.mem_singleton.not.mp hn]
    · exact (summable_mul_left_iff hx0).mp hshift
  have heval : (genBinomialSeries ℚ_[p] (b : ℚ_[p])).evalAt x =
      1 + x * ∑' n, Ring.choose (b : ℚ_[p]) (n + 1) * x ^ n := by
    have hts := ((binomialSeries_onOpenDisc_of_padicInt b).hasSum_evalAt hx).tsum_eq
    simp only [smul_eq_mul, genBinomialSeries_def, PowerSeries.binomialSeries_coeff, mul_one] at hts
    change (PowerSeries.binomialSeries ℚ_[p] (b : ℚ_[p])).evalAt x = _
    rw [← hts, hsum.tsum_eq_zero_add]
    simp only [pow_zero, Ring.choose_zero_right, mul_one]
    congr 1
    have hshift : (fun n ↦ Ring.choose (b : ℚ_[p]) (n + 1) * x ^ (n + 1)) =
        fun n ↦ x * (Ring.choose (b : ℚ_[p]) (n + 1) * x ^ n) := by
      ext n
      rw [pow_succ']
      ring
    rw [hshift, htail_sum.tsum_mul_left]
  rw [heval, add_sub_cancel_left, norm_mul]
  have htail_le : ‖∑' n, Ring.choose (b : ℚ_[p]) (n + 1) * x ^ n‖ ≤ 1 := by
    refine norm_tsum_le_one_of_padicInt htail_sum fun n ↦ ?_
    rw [← coe_coeff_padicIntBinomialSeries p b (n + 1), norm_mul, norm_pow]
    have hc_le : ‖((padicIntBinomialSeries p b).coeff (n + 1) : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using
        PadicInt.norm_le_one ((padicIntBinomialSeries p b).coeff (n + 1))
    calc
      ‖((padicIntBinomialSeries p b).coeff (n + 1) : ℚ_[p])‖ * ‖x‖ ^ n
          ≤ 1 * 1 := mul_le_mul hc_le (pow_le_one₀ (norm_nonneg _) hx.le)
            (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ = 1 := one_mul 1
  calc
    ‖x‖ * ‖∑' n, Ring.choose (b : ℚ_[p]) (n + 1) * x ^ n‖
        ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)
    _ = ‖x‖ := mul_one _
    _ < 1 := hx

private lemma eq_of_pow_eq_of_norm_sub_one_lt_one {p : ℕ} [Fact p.Prime] {y z : ℚ_[p]}
    {m : ℕ} (hm : 0 < m) (hpm : ¬(p ∣ m)) (hyz : y ^ m = z ^ m)
    (hy : ‖y - 1‖ < 1) (hz : ‖z - 1‖ < 1) : y = z := by
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖(1 : ℚ_[p])‖ ≠ ‖z - 1‖ := by
      rw [norm_one]
      exact ne_of_gt hz
    have hsum := padic_norm_add_eq_max_of_ne h1
    rw [add_sub_cancel, norm_one, max_eq_left hz.le] at hsum
    exact hsum
  set h : ℚ_[p] := y - z
  have hh_norm : ‖h‖ < 1 := by
    have heq : h = (y - 1) + -(z - 1) := by dsimp [h]; ring
    rw [heq]
    have hneg : ‖-(z - 1)‖ < 1 := by rwa [norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy hneg)
  have hy_eq : y = z + h := by dsimp [h]; ring
  have hexp : y ^ m - z ^ m = 0 := sub_eq_zero.mpr hyz
  rw [hy_eq, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, add_sub_cancel_right] at hexp
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.sum_range_succ, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one,
    Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one] at hexp
  set S : ℚ_[p] := ∑ k ∈ Finset.range m',
    z ^ k * (h ^ (m' - 1 - k)) * ((m' + 1).choose k : ℚ_[p])
  have hfactor : h * (((m' + 1 : ℕ) : ℚ_[p]) * z ^ m' + h * S) = 0 := by
    have hsum_eq : ∑ k ∈ Finset.range m', z ^ k * h ^ (m' + 1 - k) * ((m' + 1).choose k : ℚ_[p]) =
        h * (h * S) := by
      dsimp [S]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp_k : m' + 1 - k = (m' - 1 - k) + 2 := by omega
      rw [hexp_k, pow_add, pow_two]
      ring
    calc
      h * (((m' + 1 : ℕ) : ℚ_[p]) * z ^ m' + h * S)
          = h * (h * S) + z ^ m' * h * (((m' : ℚ_[p]) + 1)) := by
              push_cast
              ring
      _ = (∑ k ∈ Finset.range m', z ^ k * h ^ (m' + 1 - k) * ((m' + 1).choose k : ℚ_[p])) +
            z ^ m' * h * ((m' : ℚ_[p]) + 1) := by rw [hsum_eq]
      _ = 0 := hexp
  have hm_norm : ‖((m' + 1 : ℕ) : ℚ_[p])‖ = 1 := by
    have hunit : IsUnit ((m' + 1 : ℕ) : ℤ_[p]) :=
      PadicInt.isUnit_natCast_iff.mpr hpm
    simpa [PadicInt.norm_def] using PadicInt.isUnit_iff.mp hunit
  have hS_norm : ‖S‖ ≤ 1 := by
    refine norm_finset_sum_le_one_of_padicInt _ _ fun k _ ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, hz_norm, one_pow, one_mul, norm_pow]
    have hchoose : ‖(((m' + 1).choose k : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using PadicInt.norm_le_one (((m' + 1).choose k : ℕ) : ℤ_[p])
    calc
      ‖h‖ ^ (m' - 1 - k) * ‖(((m' + 1).choose k : ℕ) : ℚ_[p])‖
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hh_norm.le) hchoose
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsecond_norm : ‖((m' + 1 : ℕ) : ℚ_[p]) * z ^ m' + h * S‖ = 1 := by
    have hlead : ‖((m' + 1 : ℕ) : ℚ_[p]) * z ^ m'‖ = 1 := by
      rw [norm_mul, hm_norm, norm_pow, hz_norm, one_pow, mul_one]
    have htail : ‖h * S‖ < 1 := by
      rw [norm_mul]
      calc
        ‖h‖ * ‖S‖ ≤ ‖h‖ * 1 := mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)
        _ = ‖h‖ := mul_one _
        _ < 1 := hh_norm
    have hne_norm : ‖((m' + 1 : ℕ) : ℚ_[p]) * z ^ m'‖ ≠ ‖h * S‖ := by
      rw [hlead]
      exact ne_of_gt htail
    rw [padic_norm_add_eq_max_of_ne hne_norm, hlead, max_eq_left htail.le]
  have hsecond_ne : ((m' + 1 : ℕ) : ℚ_[p]) * z ^ m' + h * S ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsecond_norm
    norm_num at hsecond_norm
  have hh0 : h = 0 := (mul_eq_zero.mp hfactor).resolve_right hsecond_ne
  exact sub_eq_zero.mp hh0

/-! ### Theorem 4.6: Counterexample and sharp rational summation -/

/-- Counterexample to the $p$-adic statement of Theorem 4.6 (`arXiv:1809.07705`, Section 4):
take $p = 7$, $N = 3$, $u = 2$, $v = 1$. Every hypothesis of Theorem 4.6 holds ($7 \nmid 3$,
$\gcd(2, 1) = 1$, $7 \nmid 1$, and $2^3 = 8 \equiv 1 = 1^3 \pmod 7$), so $B(1/3, 7, X)$ converges
at $X = (2/1)^3 - 1 = 7$ in $\mathbb{Q}_7$; however, its sum is the non-rational cube root of
$8$ in $1 + 7\mathbb{Z}_7$ rather than an element of $\mathbb{Q}$. -/
theorem erratum_thm_4_6_counterexample :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let x : ℚ_[7] := ((2 : ℚ_[7]) / (1 : ℚ_[7])) ^ (3 : ℤ) - 1
    ¬(7 ∣ (3 : ℤ)) ∧ Int.gcd 2 1 = 1 ∧ ¬(7 ∣ (1 : ℤ)) ∧
    ((2 : ℤ) ^ 3 ≡ (1 : ℤ) ^ 3 [ZMOD 7]) ∧ ‖x‖ < 1 ∧
    (genBinomialSeries ℚ_[7] (1 / (3 : ℚ_[7]))).evalAt x ∉ Set.range (algebraMap ℚ ℚ_[7]) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have hx : ((2 : ℚ_[7]) / (1 : ℚ_[7])) ^ (3 : ℤ) - 1 = (7 : ℚ_[7]) := by norm_num
  have hx_norm : ‖(7 : ℚ_[7])‖ < 1 := by
    rw [show (7 : ℚ_[7]) = ((7 : ℕ) : ℚ_[7]) by norm_num, Padic.norm_p]
    norm_num
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rwa [hx]
  · rw [hx]
    rintro ⟨q, hq⟩
    let b₀ : ℤ_[7] := ratDivNatPadicInt 1 (by decide : ¬(7 ∣ 3))
    have hb₀ : (b₀ : ℚ_[7]) = 1 / (3 : ℚ_[7]) := by
      simpa [b₀] using coe_ratDivNatPadicInt (p := 7) 1 (by decide : ¬(7 ∣ 3))
    have hy3 : ((genBinomialSeries ℚ_[7] (1 / (3 : ℚ_[7]))).evalAt (7 : ℚ_[7])) ^ 3 = 8 := by
      have hpow := binomialSeries_evalAt_pow_eq_one_add_zpow (p := 7) (r := 1) (s := 3)
        (by decide) (by decide) hx_norm
      simp only [Int.cast_one, zpow_one] at hpow
      norm_num at hpow
      exact hpow
    have hy1 : ‖(genBinomialSeries ℚ_[7] (1 / (3 : ℚ_[7]))).evalAt (7 : ℚ_[7]) - 1‖ < 1 := by
      rw [← hb₀]
      exact norm_binomialSeries_evalAt_sub_one_lt_one b₀ hx_norm
    have hq3 : q ^ 3 = 8 := by
      apply (algebraMap ℚ ℚ_[7]).injective
      rw [map_pow, hq, hy3]
      norm_num
    have hq_eq : q = 2 := by
      have hfac : (q - 2) * (q ^ 2 + 2 * q + 4) = 0 := by linear_combination hq3
      rcases mul_eq_zero.mp hfac with h0 | hquad
      · exact sub_eq_zero.mp h0
      · exfalso
        have hpos : 0 < q ^ 2 + 2 * q + 4 := by nlinarith [sq_nonneg (q + 1)]
        linarith
    rw [hq_eq, map_ofNat] at hq
    rw [← hq] at hy1
    norm_num at hy1

/-- Sharp repaired $p$-adic version of Theorem 4.6 (`arXiv:1809.07705`, Section 4): if $p$ is
prime, $N \neq 0$ with $p \nmid N$, $\gcd(u, v) = 1$, $p \nmid v$, and $u \equiv v \pmod p$, then
$B(1/N, p, (u/v)^N - 1)$ converges in $\mathbb{Q}_p$ to the rational number $u/v$. -/
theorem thm_4_6_padic {p : ℕ} [hp : Fact p.Prime] {u v N : ℤ}
    (hN0 : N ≠ 0) (hpN : ¬((p : ℤ) ∣ N)) (huv : Int.gcd u v = 1)
    (hpv : ¬((p : ℤ) ∣ v)) (hcongr : u ≡ v [ZMOD p]) :
    let x : ℚ_[p] := ((u : ℚ_[p]) / (v : ℚ_[p])) ^ N - 1
    Summable (fun n ↦ Ring.choose (1 / (N : ℚ_[p])) n * x ^ n) ∧
    (genBinomialSeries ℚ_[p] (1 / (N : ℚ_[p]))).evalAt x =
      algebraMap ℚ ℚ_[p] ((u : ℚ) / (v : ℚ)) ∧
    ((u : ℚ) / (v : ℚ)).den = v.natAbs := by
  dsimp only
  set x : ℚ_[p] := ((u : ℚ_[p]) / (v : ℚ_[p])) ^ N - 1
  have hpN_nat : ¬(p ∣ N.natAbs) := fun h ↦ hpN (Int.ofNat_dvd_left.mpr h)
  have hv_int_ne : v ≠ 0 := fun hv0 ↦ hpv (hv0 ▸ dvd_zero _)
  have hv_ne : (v : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hv_int_ne
  have hv_norm : ‖(v : ℚ_[p])‖ = 1 := by
    have hunit : IsUnit (v : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hpv
    simpa [PadicInt.norm_def] using PadicInt.isUnit_iff.mp hunit
  have hz_sub : ‖algebraMap ℚ ℚ_[p] ((u : ℚ) / (v : ℚ)) - 1‖ < 1 := by
    have hmap : algebraMap ℚ ℚ_[p] ((u : ℚ) / (v : ℚ)) - 1 =
        ((u - v : ℤ) : ℚ_[p]) / (v : ℚ_[p]) := by
      simp only [map_div₀, map_intCast]
      rw [div_sub_one hv_ne, ← Int.cast_sub]
    rw [hmap, norm_div, hv_norm, div_one]
    have hdvd : (p : ℤ) ∣ (u - v) := dvd_sub_comm.mp (Int.modEq_iff_dvd.mp hcongr)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p]
    have hk_le : ‖(k : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using PadicInt.norm_le_one (k : ℤ_[p])
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    calc
      (p : ℝ)⁻¹ * ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hx_norm : ‖x‖ < 1 := by
    have hcongr_pow : u ^ N.natAbs ≡ v ^ N.natAbs [ZMOD p] := hcongr.pow N.natAbs
    have h46 := (lemma_4_5_norm_pow_sub_one_lt_one_iff p hpv N.natAbs).mp hcongr_pow
    rcases Int.eq_nat_or_neg N with ⟨M, rfl | rfl⟩
    · simpa [x, Int.natAbs_natCast, zpow_natCast] using h46
    · set w : ℚ_[p] := ((u : ℚ_[p]) / (v : ℚ_[p])) ^ M
      have hw1_lt : ‖w - 1‖ < 1 := by
        simpa [w, Int.natAbs_neg, Int.natAbs_natCast] using h46
      have hw_norm : ‖w‖ = 1 := by
        have h1 : ‖(1 : ℚ_[p])‖ ≠ ‖w - 1‖ := by
          rw [norm_one]
          exact ne_of_gt hw1_lt
        have hsum := padic_norm_add_eq_max_of_ne h1
        rw [add_sub_cancel, norm_one, max_eq_left hw1_lt.le] at hsum
        exact hsum
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0, norm_zero] at hw_norm
        norm_num at hw_norm
      have hx_neg : x = -(w - 1) / w := by
        dsimp [x, w]
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_sub_one hw_ne]
        ring
      rw [hx_neg, norm_div, norm_neg, hw_norm, div_one]
      exact hw1_lt
  let b₀ : ℤ_[p] :=
    if hN_nonneg : 0 ≤ N then ratDivNatPadicInt 1 hpN_nat
    else ratDivNatPadicInt (-1) hpN_nat
  have hb₀ : (b₀ : ℚ_[p]) = 1 / (N : ℚ_[p]) := by
    dsimp [b₀]
    split_ifs with hN_nonneg
    · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hN_nonneg
      rw [coe_ratDivNatPadicInt]
      simp [Int.natAbs_natCast]
    · push Not at hN_nonneg
      obtain ⟨M, rfl⟩ := Int.eq_negSucc_of_lt_zero hN_nonneg
      rw [coe_ratDivNatPadicInt]
      simp only [Int.natAbs_negSucc, Int.cast_neg, Int.cast_one, Int.cast_negSucc]
      rw [neg_div, div_neg]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hb₀] using lemma_4_1_summable_of_padicInt_powerSeries p (padicIntBinomialSeries p b₀)
      hx_norm
  · set y : ℚ_[p] := (genBinomialSeries ℚ_[p] (1 / (N : ℚ_[p]))).evalAt x
    set z : ℚ_[p] := algebraMap ℚ ℚ_[p] ((u : ℚ) / (v : ℚ))
    have hy_sub : ‖y - 1‖ < 1 := by
      rw [show y = (genBinomialSeries ℚ_[p] (b₀ : ℚ_[p])).evalAt x by rw [hb₀]]
      exact norm_binomialSeries_evalAt_sub_one_lt_one b₀ hx_norm
    have hy_pow_abs : y ^ N.natAbs = z ^ N.natAbs := by
      rcases Int.eq_nat_or_neg N with ⟨M, rfl | rfl⟩
      · have hpow := binomialSeries_evalAt_pow_eq_one_add_zpow (p := p) (r := 1) (s := M)
          (by exact_mod_cast hN0) hpN_nat hx_norm
        simp only [Int.cast_one, zpow_one] at hpow
        have h1x : 1 + x = z ^ M := by
          simp [x, z, map_div₀, zpow_natCast]
        simpa [y, Int.natAbs_natCast, h1x] using hpow
      · have hM0 : M ≠ 0 := by omega
        have hpM : ¬(p ∣ M) := by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hpN_nat
        have hpow := binomialSeries_evalAt_pow_eq_one_add_zpow (p := p) (r := -1) (s := M)
          hM0 hpM hx_norm
        have hb_eq : ((-1 : ℤ) : ℚ_[p]) / (M : ℚ_[p]) = 1 / ((-(M : ℤ) : ℤ) : ℚ_[p]) := by
          push_cast
          ring
        rw [hb_eq] at hpow
        have h1x : 1 + x = z ^ (-(M : ℤ)) := by
          simp [x, z, map_div₀]
        rw [h1x, ← zpow_mul, show (-(M : ℤ)) * (-1 : ℤ) = (M : ℤ) by ring, zpow_natCast] at hpow
        simpa [y, Int.natAbs_neg, Int.natAbs_natCast] using hpow
    exact eq_of_pow_eq_of_norm_sub_one_lt_one (Int.natAbs_pos.mpr hN0) hpN_nat hy_pow_abs
      hy_sub hz_sub
  · set q : ℚ := (u : ℚ) / (v : ℚ)
    have hq_mul : (q.num : ℤ) * v = u * (q.den : ℤ) := by
      have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_int_ne
      have h1 : q * (v : ℚ) = (u : ℚ) := div_mul_cancel₀ _ hv_q
      rw [← Rat.num_div_den q, div_mul_eq_mul_div,
        div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)] at h1
      exact_mod_cast h1
    have hnat_eq : q.num.natAbs * v.natAbs = u.natAbs * q.den := by
      have h := congrArg Int.natAbs hq_mul
      simpa [Int.natAbs_mul] using h
    have hdvd1 : v.natAbs ∣ q.den := by
      have hcop : Nat.Coprime v.natAbs u.natAbs := Nat.Coprime.symm huv
      exact hcop.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
    have hdvd2 : q.den ∣ v.natAbs := by
      have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
      exact hcop.dvd_of_dvd_mul_left ⟨u.natAbs, by linarith⟩
    exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Sharp repaired real version of Theorem 4.6 (`arXiv:1809.07705`, Section 4): for
$u, v, N \in \mathbb{Z}$ with $N \neq 0$, $v \neq 0$, and $|(u/v)^N - 1| < 1$, the real generalized
$\sum_{n=0}^{\infty} \binom{1/N}{n} ((u/v)^N - 1)^n$ converges to $|u/v| \in \mathbb{Q}$ when $N$
is even and to $u/v \in \mathbb{Q}$ when $N$ is odd. -/
theorem thm_4_6_real {u v N : ℤ} (hN : N ≠ 0) (hv : v ≠ 0)
    (hx : |((u : ℝ) / (v : ℝ)) ^ N - 1| < 1) :
    let x : ℝ := ((u : ℝ) / (v : ℝ)) ^ N - 1
    Summable (fun n ↦ Ring.choose ((1 : ℝ) / (N : ℝ)) n * x ^ n) ∧
    (∑' n, Ring.choose ((1 : ℝ) / (N : ℝ)) n * x ^ n) =
      if Even N then algebraMap ℚ ℝ |(u : ℚ) / (v : ℚ)|
      else algebraMap ℚ ℝ ((u : ℚ) / (v : ℚ)) := by
  dsimp only
  set x : ℝ := ((u : ℝ) / (v : ℝ)) ^ N - 1
  have hfps := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 : ℝ) / (N : ℝ))
  have hx_mem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  have hhasSum : HasSum (fun n ↦ Ring.choose ((1 : ℝ) / (N : ℝ)) n * x ^ n)
      ((1 + x) ^ ((1 : ℝ) / (N : ℝ))) := by
    have hs := hfps.hasSum hx_mem
    rw [zero_add] at hs
    have hcongr : (fun n ↦ (binomialSeries ℝ ((1 : ℝ) / (N : ℝ))) n fun _ ↦ x) =
        fun n ↦ Ring.choose ((1 : ℝ) / (N : ℝ)) n * x ^ n := by
      ext n
      rw [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_fin,
        smul_eq_mul, mul_comm]
    rwa [hcongr] at hs
  refine ⟨hhasSum.summable, ?_⟩
  rw [hhasSum.tsum_eq]
  have h1x : 1 + x = ((u : ℝ) / (v : ℝ)) ^ N := add_sub_cancel 1 _
  rw [h1x]
  have hv_real : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hr_pos : 0 < ((u : ℝ) / (v : ℝ)) ^ N := by
    have := (abs_lt.mp hx).1
    linarith
  have hN_real : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  split_ifs with hEven
  · obtain ⟨k, rfl⟩ := hEven
    have hsq : ((u : ℝ) / (v : ℝ)) ^ (k + k) = |((u : ℝ) / (v : ℝ))| ^ (k + k) := by
      rw [← two_mul, zpow_mul, zpow_two, ← sq, ← sq_abs, sq, ← zpow_two, ← zpow_mul, two_mul]
    rw [hsq, ← Real.rpow_intCast, ← Real.rpow_mul (abs_nonneg _)]
    have hmul1 : ((k + k : ℤ) : ℝ) * ((1 : ℝ) / ((k + k : ℤ) : ℝ)) = 1 :=
      mul_one_div_cancel hN_real
    rw [hmul1, Real.rpow_one, eq_ratCast, Rat.cast_abs, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_intCast]
  · have hu_nonneg : 0 ≤ (u : ℝ) / (v : ℝ) := by
      by_contra! hlt
      have hnonpos : ((u : ℝ) / (v : ℝ)) ^ N ≤ 0 :=
        Odd.zpow_nonpos (Int.not_even_iff_odd.mp hEven) hlt.le
      linarith
    have hu_ne : (u : ℝ) ≠ 0 := fun hu0 ↦ by
      rw [hu0, zero_div, zero_zpow N hN] at hr_pos
      exact lt_irrefl 0 hr_pos
    have hu_pos : 0 < (u : ℝ) / (v : ℝ) :=
      lt_of_le_of_ne hu_nonneg (div_ne_zero hu_ne hv_real).symm
    rw [← Real.rpow_intCast, ← Real.rpow_mul hu_pos.le, mul_one_div_cancel hN_real,
      Real.rpow_one]
    simp [map_div₀]

/-! ### Theorem 4.7: Rationality transfer across primes -/

/-- Evaluation $F_v(x) = \sum_{n=0}^{\infty} \binom{b}{n} x^n \in \mathbb{Q}_v$ of the generalized
binomial series at a rational argument $x \in \mathbb{Q}$ (Theorem 4.7). -/
noncomputable def padicBinomialEval (v : ℕ) [Fact v.Prime] (b x : ℚ) : ℚ_[v] :=
  (genBinomialSeries ℚ_[v] (algebraMap ℚ ℚ_[v] b)).evalAt (algebraMap ℚ ℚ_[v] x)

/-- Theorem 4.7 (`arXiv:1809.07705`, Section 4): let $b = r/s \in \mathbb{Q}$ with $s \neq 0$, and
suppose $x \in \mathbb{Q}$ satisfies $|x|_{v'} < 1$ and $|x|_v < 1$ at two primes $v', v$ not
dividing $s$. If $F_{v'}(x) = c \in \mathbb{Q}$ and $|\pm c - 1|_v < 1$ (specifically
$|c - 1|_v < 1$, or $s$ is even and $|-c - 1|_v < 1$), then $F_v(x) \in \mathbb{Q}$ (and in the
first case $F_v(x) = c$). -/
theorem thm_4_7_rational_sum_transfer {v' v : ℕ} [Fact v'.Prime] [Fact v.Prime]
    {r : ℤ} {s : ℕ} (hs : s ≠ 0) (hv's : ¬(v' ∣ s)) (hvs : ¬(v ∣ s))
    {x c : ℚ} (hxv' : padicAbsRat v' x < 1) (hxv : padicAbsRat v x < 1)
    (heval' : padicBinomialEval v' ((r : ℚ) / (s : ℚ)) x = algebraMap ℚ ℚ_[v'] c)
    (hc : ‖algebraMap ℚ ℚ_[v] c - 1‖ < 1 ∨
      (Even s ∧ ‖algebraMap ℚ ℚ_[v] (-c) - 1‖ < 1)) :
    padicBinomialEval v ((r : ℚ) / (s : ℚ)) x ∈ Set.range (algebraMap ℚ ℚ_[v]) := by
  have hxv'_norm : ‖algebraMap ℚ ℚ_[v'] x‖ < 1 := by
    simpa [padicAbsRat_eq_norm_padic v' x] using hxv'
  have hxv_norm : ‖algebraMap ℚ ℚ_[v] x‖ < 1 := by
    simpa [padicAbsRat_eq_norm_padic v x] using hxv
  have hb'_eq : algebraMap ℚ ℚ_[v'] ((r : ℚ) / (s : ℚ)) =
      ((r : ℚ_[v']) / (s : ℚ_[v'])) := by simp
  have hb_eq : algebraMap ℚ ℚ_[v] ((r : ℚ) / (s : ℚ)) =
      ((r : ℚ_[v]) / (s : ℚ_[v])) := by simp
  have hpow' := binomialSeries_evalAt_pow_eq_one_add_zpow (p := v') (r := r) (s := s)
    hs hv's hxv'_norm
  rw [← hb'_eq] at hpow'
  change (padicBinomialEval v' ((r : ℚ) / (s : ℚ)) x) ^ s =
    (1 + algebraMap ℚ ℚ_[v'] x) ^ r at hpow'
  rw [heval'] at hpow'
  have hrat_pow : c ^ s = (1 + x) ^ r := by
    apply (algebraMap ℚ ℚ_[v']).injective
    simpa [map_pow, map_zpow₀, map_add] using hpow'
  have hpow := binomialSeries_evalAt_pow_eq_one_add_zpow (p := v) (r := r) (s := s)
    hs hvs hxv_norm
  rw [← hb_eq] at hpow
  change (padicBinomialEval v ((r : ℚ) / (s : ℚ)) x) ^ s =
    (1 + algebraMap ℚ ℚ_[v] x) ^ r at hpow
  have hy_sub : ‖padicBinomialEval v ((r : ℚ) / (s : ℚ)) x - 1‖ < 1 := by
    rw [padicBinomialEval, hb_eq, ← coe_ratDivNatPadicInt r hvs]
    exact norm_binomialSeries_evalAt_sub_one_lt_one (ratDivNatPadicInt r hvs) hxv_norm
  rcases hc with hc_pos | ⟨hEven_s, hc_neg⟩
  · refine ⟨c, ?_⟩
    have hyz : (padicBinomialEval v ((r : ℚ) / (s : ℚ)) x) ^ s =
        (algebraMap ℚ ℚ_[v] c) ^ s := by
      rw [hpow, ← map_pow, hrat_pow, map_zpow₀, map_add, map_one]
    exact (eq_of_pow_eq_of_norm_sub_one_lt_one (Nat.pos_of_ne_zero hs) hvs hyz hy_sub hc_pos).symm
  · refine ⟨-c, ?_⟩
    have hyz : (padicBinomialEval v ((r : ℚ) / (s : ℚ)) x) ^ s =
        (algebraMap ℚ ℚ_[v] (-c)) ^ s := by
      rw [hpow, ← map_pow, hEven_s.neg_pow, hrat_pow, map_zpow₀, map_add, map_one]
    exact (eq_of_pow_eq_of_norm_sub_one_lt_one (Nat.pos_of_ne_zero hs) hvs hyz hy_sub hc_neg).symm

/-! ### Theorem 4.8: Everywhere-convergent hyperfactorial series -/

/-- General $n$-th term of the power series $\phi_{\gamma, \delta}^{\epsilon, q}(x)$ in
Equation (3) of `arXiv:1809.07705` over a field $K$ (`ℝ` or `ℚ_[p]`). -/
noncomputable def phiTerm (K : Type*) [Field K] [CharZero K]
    (γ δ N : ℕ) (ε q : ℚ) (x : K) (n : ℕ) : K :=
  let m := γ * n + δ
  (algebraMap ℚ K (ε ^ n)) *
    (((Nat.factorial m : K) ^ m) / (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m))) *
    (x ^ m / (Nat.factorial m : K))

/-- Polynomial-exponent variant of `phiTerm` with $N$ replaced by $P(n)$ (Corollary 4.8.1). -/
noncomputable def phiPolyTerm (K : Type*) [Field K] [CharZero K]
    (γ δ : ℕ) (P : Polynomial ℕ) (ε q : ℚ) (x : K) (n : ℕ) : K :=
  phiTerm K γ δ (P.eval n) ε q x n

/-- Definitional unfolding lemma for `phiTerm`. -/
theorem phiTerm_def (K : Type*) [Field K] [CharZero K]
    (γ δ N : ℕ) (ε q : ℚ) (x : K) (n : ℕ) :
    phiTerm K γ δ N ε q x n =
      let m := γ * n + δ
      (algebraMap ℚ K (ε ^ n)) *
        (((Nat.factorial m : K) ^ m) / (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m))) *
        (x ^ m / (Nat.factorial m : K)) := rfl

/-- Definitional unfolding lemma for `phiPolyTerm`. -/
theorem phiPolyTerm_def (K : Type*) [Field K] [CharZero K]
    (γ δ : ℕ) (P : Polynomial ℕ) (ε q : ℚ) (x : K) (n : ℕ) :
    phiPolyTerm K γ δ P ε q x n = phiTerm K γ δ (P.eval n) ε q x n := rfl

/-- Theorem 4.8 (real case, `arXiv:1809.07705`, Section 4): for $\epsilon = \pm 1$, $q > 0$,
$\gamma \ge 1$, $\delta \ge 0$, and $N \ge 1$, the power series
$\phi_{\gamma, \delta}^{\epsilon, q}(x)$ converges for every $x \in \mathbb{R}$. -/
theorem thm_4_8_real {γ δ N : ℕ} (hγ : 0 < γ) (hN : 1 ≤ N)
    {ε q : ℚ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (x : ℝ) :
    Summable (phiTerm ℝ γ δ N ε q x) := by
  let R : ℝ := max |x| 1
  have hexp : Summable (fun k : ℕ ↦ R ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial R
  have hσ : StrictMono (fun n ↦ γ * n + δ) :=
    fun a b hab ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab hγ) δ
  refine Summable.of_norm_bounded (hexp.comp_injective hσ.injective) fun n ↦ ?_
  dsimp only [Function.comp_apply, phiTerm]
  set m := γ * n + δ
  have hε_abs : |algebraMap ℚ ℝ (ε ^ n)| = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hq_pos : (0 : ℝ) < algebraMap ℚ ℝ q := by
    rw [eq_ratCast]
    exact_mod_cast hq
  have hfac_ge_one : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hden_ge : (Nat.factorial m : ℝ) ^ m ≤
      algebraMap ℚ ℝ q + (Nat.factorial m : ℝ) ^ (N * m) := by
    have hpow_le : (Nat.factorial m : ℝ) ^ m ≤ (Nat.factorial m : ℝ) ^ (N * m) :=
      pow_le_pow_right₀ hfac_ge_one (Nat.le_mul_of_pos_left m (by omega))
    linarith
  have hcoeff_le :
      ((Nat.factorial m : ℝ) ^ m) / (algebraMap ℚ ℝ q + (Nat.factorial m : ℝ) ^ (N * m)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hden_ge
  rw [Real.norm_eq_abs, abs_mul, abs_mul, hε_abs, one_mul,
    abs_of_nonneg (by positivity), abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (Nat.factorial m) : (0 : ℝ) ≤ _)]
  calc
    ((Nat.factorial m : ℝ) ^ m / (algebraMap ℚ ℝ q + (Nat.factorial m : ℝ) ^ (N * m))) *
        (|x| ^ m / (Nat.factorial m : ℝ))
        ≤ 1 * (R ^ m / (Nat.factorial m : ℝ)) := by
          refine mul_le_mul hcoeff_le ?_ (by positivity) zero_le_one
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) m)
            (Nat.cast_nonneg (Nat.factorial m))
    _ = R ^ m / (Nat.factorial m : ℝ) := one_mul _

/-- Theorem 4.8 ($p$-adic case, `arXiv:1809.07705`, Section 4): for $\epsilon = \pm 1$, $q > 0$,
$\gamma \ge 1$, $\delta \ge 0$, and $N \ge 1$, the power series
$\phi_{\gamma, \delta}^{\epsilon, q}(x)$ converges for every $x \in \mathbb{Q}_p$ and every
prime $p$. -/
theorem thm_4_8_padic {p : ℕ} [Fact p.Prime] {γ δ N : ℕ} (hγ : 0 < γ) (hN : 1 ≤ N)
    {ε q : ℚ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (x : ℚ_[p]) :
    Summable (phiTerm ℚ_[p] γ δ N ε q x) := by
  have hq_ne : algebraMap ℚ ℚ_[p] q ≠ 0 := by
    rw [eq_ratCast]
    exact Rat.cast_ne_zero.mpr hq.ne'
  have hq_norm_pos : 0 < ‖algebraMap ℚ ℚ_[p] q‖ := norm_pos_iff.mpr hq_ne
  have hm_tendsto : Tendsto (fun n ↦ γ * n + δ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by nlinarith : ∀ n, n ≤ γ * n + δ) tendsto_id
  have hfac_tendsto : Tendsto (fun n ↦ (Nat.factorial (γ * n + δ) : ℚ_[p])) atTop (𝓝 0) :=
    (TauCeti.tendsto_padic_natCast_factorial p).comp hm_tendsto
  have hfac_norm_tendsto : Tendsto (fun n ↦ ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hfac_tendsto
  have hev_den : ∀ᶠ n in atTop,
      ‖algebraMap ℚ ℚ_[p] q + ((Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (N * (γ * n + δ)))‖ =
        ‖algebraMap ℚ ℚ_[p] q‖ := by
    have hev1 : ∀ᶠ n in atTop,
        ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ < min 1 ‖algebraMap ℚ ℚ_[p] q‖ :=
      (tendsto_order.mp hfac_norm_tendsto).2 _ (lt_min zero_lt_one hq_norm_pos)
    have hev2 : ∀ᶠ n in atTop, 1 ≤ N * (γ * n + δ) := by
      refine (tendsto_id.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
      have hn_le : n ≤ γ * n + δ := by nlinarith
      exact hn1.trans (hn_le.trans (Nat.le_mul_of_pos_left _ hN))
    filter_upwards [hev1, hev2] with n hn1 hn2
    have hpow_lt : ‖(Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (N * (γ * n + δ))‖ <
        ‖algebraMap ℚ ℚ_[p] q‖ := by
      rw [norm_pow]
      calc
        ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ ^ (N * (γ * n + δ))
            ≤ ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg _)
                (hn1.le.trans (min_le_left _ _)) hn2
        _ = ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ := pow_one _
        _ < ‖algebraMap ℚ ℚ_[p] q‖ := hn1.trans_le (min_le_right _ _)
    exact padic_norm_add_eq_max_of_ne (ne_of_gt hpow_lt) |>.trans
      (max_eq_left hpow_lt.le)
  have hev_num : ∀ᶠ n in atTop,
      ‖((Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (γ * n + δ)) *
        (x ^ (γ * n + δ) / (Nat.factorial (γ * n + δ) : ℚ_[p]))‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hev_m : ∀ᶠ n in atTop, 2 ≤ γ * n + δ := hm_tendsto.eventually_ge_atTop 2
    have hev_small : ∀ᶠ n in atTop,
        ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ * (‖x‖ + 1) ^ 2 ≤ 1 / 4 := by
      have hmul := hfac_norm_tendsto.mul_const ((‖x‖ + 1) ^ 2)
      rw [zero_mul] at hmul
      exact ((tendsto_order.mp hmul).2 (1 / 4) (by norm_num)).mono fun _ h ↦ h.le
    filter_upwards [hev_m, hev_small] with n hm2 hsm
    set m := γ * n + δ
    have hfac_ne : (Nat.factorial m : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_le_one : ‖(Nat.factorial m : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using PadicInt.norm_le_one (Nat.factorial m : ℤ_[p])
    have hsimp : ((Nat.factorial m : ℚ_[p]) ^ m) * (x ^ m / (Nat.factorial m : ℚ_[p])) =
        (Nat.factorial m : ℚ_[p]) ^ (m - 1) * x ^ m := by
      obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hm_eq, Nat.succ_sub_one, pow_succ, mul_assoc, mul_div_cancel₀ _ (by rwa [← hm_eq])]
    rw [hsimp, norm_mul, norm_pow, norm_pow]
    have hexp_ge : m ≤ 2 * (m - 1) := by omega
    have hfac_sq : ‖(Nat.factorial m : ℚ_[p])‖ ^ (2 * (m - 1)) ≤ ‖(Nat.factorial m : ℚ_[p])‖ ^ m :=
      pow_le_pow_of_le_one (norm_nonneg _) hfac_le_one hexp_ge
    have hprod_le : ‖(Nat.factorial m : ℚ_[p])‖ * ‖x‖ ^ 2 ≤ 1 / 4 := by
      have h1 : ‖x‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) 2
      calc
        ‖(Nat.factorial m : ℚ_[p])‖ * ‖x‖ ^ 2
            ≤ ‖(Nat.factorial m : ℚ_[p])‖ * (‖x‖ + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ 1 / 4 := hsm
    have hsq_le :
        (‖(Nat.factorial m : ℚ_[p])‖ ^ (m - 1) * ‖x‖ ^ m) ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by
      calc
        (‖(Nat.factorial m : ℚ_[p])‖ ^ (m - 1) * ‖x‖ ^ m) ^ 2
            = ‖(Nat.factorial m : ℚ_[p])‖ ^ (2 * (m - 1)) * (‖x‖ ^ 2) ^ m := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
                ring
        _ ≤ ‖(Nat.factorial m : ℚ_[p])‖ ^ m * (‖x‖ ^ 2) ^ m :=
              mul_le_mul_of_nonneg_right hfac_sq (by positivity)
        _ = (‖(Nat.factorial m : ℚ_[p])‖ * ‖x‖ ^ 2) ^ m := (mul_pow _ _ _).symm
        _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hprod_le m
        _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by
              rw [← pow_mul, mul_comm m 2, pow_mul]
              norm_num
    have hle_half_m : ‖(Nat.factorial m : ℚ_[p])‖ ^ (m - 1) * ‖x‖ ^ m ≤ (1 / 2 : ℝ) ^ m :=
      le_of_sq_le_sq hsq_le (by positivity)
    have hn_le_m : n ≤ m := by dsimp [m]; nlinarith
    exact hle_half_m.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hn_le_m)
  have hbound : ∀ᶠ n in atTop,
      ‖phiTerm ℚ_[p] γ δ N ε q x n‖ ≤ ‖algebraMap ℚ ℚ_[p] q‖⁻¹ * (1 / 2 : ℝ) ^ n := by
    filter_upwards [hev_den, hev_num] with n hden hnum
    dsimp only [phiTerm]
    have hε_norm : ‖algebraMap ℚ ℚ_[p] (ε ^ n)‖ = 1 := by
      rcases hε with rfl | rfl <;> simp
    rw [norm_mul, norm_mul, hε_norm, one_mul, norm_div, hden, div_eq_inv_mul, mul_assoc,
      ← norm_mul]
    exact mul_le_mul_of_nonneg_left hnum (by positivity)
  have hgeom : Summable (fun n ↦ ‖algebraMap ℚ ℚ_[p] q‖⁻¹ * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_norm_bounded_eventually hgeom (Nat.cofinite_eq_atTop ▸ hbound)

end Papers.arxiv_1809_07705
