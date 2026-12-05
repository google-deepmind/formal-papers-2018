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

public import Papers.arxiv_1804_09847.OmegaPrimes

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_1804_09847.ModelLogMGF

/-!
# Unconditional Optimal $\Omega$-Results for $L(1, \chi_Q)$ and Class Numbers

Completes Section 6 and `Theorem 1.6` (with Artin class-number specializations in
Section 1.1) of Lumley (arXiv:1804.09847), re-exporting `OmegaPrimes`:

1. **Unconditional optimal $\Omega$-results (`Theorem 1.6`, `Eq. (1.13)`,
   `Eq. (1.14)`)**: `omega_results`, proving that for every finite field `Fq` with
   `Nat.card Fq % 4 = 1`, for all sufficiently large degrees `N` there exist monic irreducible
   polynomials `Q₁, Q₂` of degree `N` attaining both extreme regimes of `L(1, χ_Q)`.
2. **Artin class-number $\Omega$-results (Section 1.1)**: `omega_quadClassNumber_ramified` (for
   `quadClassNumber` on `\mathcal{H}_{2g+1}`) and `omega_quadClassNumber_real` (for
   `quadClassNumber * quadRegulator` on `\mathcal{H}_{2g+2}`).
3. **Concrete non-vacuity witness over `\mathbb{F}_5`**: `omega_zmod_five_witness`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter Asymptotics Polynomial Complex
open scoped BigOperators Topology

/-! ### 1. Proof of `Theorem 1.6` and Class-Number Specializations -/

section OmegaMainTheorem

private lemma two_le_card_fq_res (Fq : Type*) [Field Fq] [Finite Fq] :
    (2 : ℝ) ≤ (Nat.card Fq : ℝ) :=
  Nat.ofNat_le_cast.mpr (Finite.one_lt_card (α := Fq))

private lemma five_le_card_of_mod_four_res {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : 5 ≤ Nat.card Fq := by
  have h2 := Finite.one_lt_card (α := Fq); omega

private lemma odd_card_of_mod_four_res {Fq : Type*} (hq : Nat.card Fq % 4 = 1) :
    ¬ 2 ∣ Nat.card Fq := by omega

private lemma mem_irredsUpTo_props_res {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {n : ℕ} {P : Fq[X]}
    (hP : P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)) :
    P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n := by
  obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨hPm, hPi, rfl⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
  exact ⟨hPm, hPi, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2⟩

private lemma log_card_fq_gt_one {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : 1 < Real.log (Nat.card Fq : ℝ) := by
  have hq5 : (5 : ℝ) ≤ (Nat.card Fq : ℝ) :=
    Nat.ofNat_le_cast.mpr (five_le_card_of_mod_four_res hq)
  simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by linarith))

private lemma rpow_logQ_eq {Fq : Type*} [Field Fq] [Finite Fq] {x : ℝ} (hx : 0 < x) :
    (Nat.card Fq : ℝ) ^ logQ Fq x = x := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_res Fq
  have hlq : Real.log q ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [logQ_def, Real.rpow_def_of_pos (by linarith : 0 < q), mul_div_cancel₀ _ hlq, Real.exp_log hx]

private lemma logQ_mono {Fq : Type*} [Field Fq] [Finite Fq] {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : logQ Fq x ≤ logQ Fq y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by linarith [two_le_card_fq_res Fq])).le

private lemma logQ_le_four_rpow_quarter {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {x : ℝ} (hx : 1 ≤ x) :
    logQ Fq x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hlq1 : 1 < Real.log (Nat.card Fq : ℝ) := log_card_fq_gt_one hq
  have hx0 : 0 < x := by linarith
  set u : ℝ := x ^ (1 / 4 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hlu : Real.log u ≤ u := by
    have h := Real.add_one_le_exp (Real.log u); rw [Real.exp_log hu0] at h; linarith
  have hlogx : Real.log x = 4 * Real.log u := by
    dsimp only [u]; rw [Real.log_rpow hx0]; ring
  calc logQ Fq x = Real.log x / Real.log (Nat.card Fq : ℝ) := rfl
    _ ≤ Real.log x / 1 := div_le_div_of_nonneg_left (Real.log_nonneg hx) zero_lt_one hlq1.le
    _ = 4 * Real.log u := by rw [div_one, hlogx]
    _ ≤ 4 * u := by linarith

private lemma PiPoly_le_two_mul_main_of_large {Fq : Type*} [Field Fq] [Finite Fq]
    {n : ℕ} (hn : 40000 ≤ n) :
    (PiPoly Fq n : ℝ) ≤ 2 * (zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ n / (n : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hnr : (40000 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  set s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hn0 _
  have hs200 : 200 ≤ s := by
    have h200 : ((200 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 200 := by
      rw [← Real.rpow_natCast 200 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have h400 : (200 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    rw [← h200]; exact Real.rpow_le_rpow (by norm_num) h400 (by norm_num)
  have hs_sq : s * s = (n : ℝ) := by dsimp only [s]; rw [← Real.rpow_add hn0]; norm_num
  have hlog_n : Real.log (n : ℝ) ≤ 2 * s := by
    have hls : Real.log s ≤ s := by
      have h := Real.add_one_le_exp (Real.log s); rw [Real.exp_log hs0] at h; linarith
    have hl : Real.log s = (1 / 2 : ℝ) * Real.log (n : ℝ) := Real.log_rpow hn0 _
    linarith
  have herr_le1 : 86 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
    calc 86 * (Real.log (n : ℝ) / (n : ℝ))
        ≤ 86 * ((2 * s) / (n : ℝ)) := by gcongr
      _ = 86 * ((2 * s) / (s * s)) := by rw [hs_sq]
      _ = 172 / s := by field_simp [hs0.ne']; ring
      _ ≤ 172 / 200 := by gcongr
      _ ≤ 1 := by norm_num
  have hmain_pos : 0 < zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ n / (n : ℝ) := by
    have hζ : 0 < zetaPolyAtTwo Fq := zero_lt_one.trans (one_lt_zetaPolyAtTwo Fq)
    have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [two_le_card_fq_res Fq]
    positivity
  have heff := (abs_sub_le_iff.mp (PiPoly_asymp_effective Fq hn2)).1
  have hdiv2 : (PiPoly Fq n : ℝ) / (zetaPolyAtTwo Fq * (Nat.card Fq : ℝ) ^ n / (n : ℝ)) ≤ 2 := by
    linarith
  rw [div_le_iff₀ hmain_pos] at hdiv2; linarith

private lemma one_le_zetaPolyAtTwo_mul_prod_one_sub_inv_sq (Fq : Type*) [Field Fq] [Finite Fq]
    [DecidableEq Fq] (n : ℕ) :
    1 ≤ zetaPolyAtTwo Fq *
      ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 - (polyNorm P : ℝ)⁻¹ ^ 2) := by
  have h1p : ∀ (N : ℕ), ∀ P ∈ (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq),
      1 ≤ (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ := fun N P hP => by
    obtain ⟨_, hPi, _, _⟩ := mem_irredsUpTo_props_res hP
    have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) :=
      Nat.ofNat_le_cast.mpr (two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos)
    have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hsq : (polyNorm P : ℝ)⁻¹ ^ 2 ≤ 1 / 4 := by
      nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ polyNorm P)]
    have hsub_pos : 0 < 1 - (polyNorm P : ℝ)⁻¹ ^ 2 := by linarith
    rw [le_inv_comm₀ zero_lt_one hsub_pos, inv_one]
    exact sub_le_self 1 (sq_nonneg _)
  have hmono : ∀ N : ℕ, n ≤ N →
      (∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹) ≤
        ∏ P ∈ (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq),
          (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ := fun N hnN => by
    have hsub : (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq) ⊆
        (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq) :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc_right hnN)
    let D := (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq) \
      (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
    have hD_sub : D ⊆ (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq) :=
      Finset.sdiff_subset
    have h1D : 1 ≤ ∏ P ∈ D, (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹ :=
      (Finset.prod_const_one (s := D)).symm.trans_le
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun P hP => h1p N P (hD_sub hP))
    rw [← Finset.prod_sdiff hsub]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun P hP => zero_le_one.trans (h1p n P hP)) h1D
  have hlim : Tendsto (fun N : ℕ =>
      ∏ P ∈ (Finset.Icc 1 N).biUnion (monicIrredPolysOfNatDegree Fq),
        (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹) atTop (𝓝 (zetaPolyAtTwo Fq)) := by
    have h0 : Tendsto (fun N : ℕ =>
        ∏ P ∈ monicIrredUpTo Fq N, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
        atTop (𝓝 (zetaPolyAtTwo Fq)) := by
      rw [← tprod_one_sub_inv_sq_eq_zetaPolyAtTwo (Fq := Fq)]
      exact (multipliable_inv_one_sub_inv_sq (Fq := Fq)).hasProd.comp tendsto_monicIrredUpTo
    refine h0.congr fun N => Finset.prod_bij (fun P _ => P.1)
      (fun P hP => Finset.mem_biUnion.mpr ⟨P.1.natDegree,
        Finset.mem_Icc.mpr ⟨P.2.2.natDegree_pos, (mem_monicIrredUpTo N).mp hP⟩,
        (mem_monicIrredPolysOfNatDegree _).mpr ⟨P.2.1, P.2.2, rfl⟩⟩)
      (fun P₁ _ P₂ _ h => Subtype.ext h)
      (fun P hP => by
        obtain ⟨hPm, hPi, _, hdN⟩ := mem_irredsUpTo_props_res hP
        exact ⟨⟨P, hPm, hPi⟩, (mem_monicIrredUpTo N).mpr hdN, rfl⟩)
      (fun _ _ => rfl)
  have hle_zeta : (∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
      (1 - (polyNorm P : ℝ)⁻¹ ^ 2)⁻¹) ≤ zetaPolyAtTwo Fq :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨n, hmono⟩)
  have hprod_pos : 0 < ∏ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq),
      (1 - (polyNorm P : ℝ)⁻¹ ^ 2) :=
    Finset.prod_pos fun P hP => by
      obtain ⟨_, hPi, _, _⟩ := mem_irredsUpTo_props_res hP
      have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) :=
        Nat.ofNat_le_cast.mpr (two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos)
      have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ polyNorm P)]
  rwa [Finset.prod_inv_distrib, inv_le_iff_one_le_mul₀ hprod_pos] at hle_zeta

private lemma mertens_plus_minus_bounds {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    {n : ℕ} (hn : 16 ≤ n) :
    let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
    Real.exp Real.eulerMascheroniConstant * (n : ℝ) ≤
        zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹) ∧
      zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹) ≤ 18 * (n : ℝ) ∧
      zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) ≤
        zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) := by
  intro S
  have hn1 : 1 ≤ n := by omega
  have hnr16 : (16 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmert := mertens_poly_effective Fq hn1
  have hrem_nn : 0 ≤ 1 / (2 * (n : ℝ)) - 8 / (n : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]; nlinarith
  have hrem_le1 : 1 / (2 * (n : ℝ)) + 8 / (n : ℝ) ^ 2 ≤ 1 := by
    have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 8 / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by norm_num)]; nlinarith
    linarith
  have hsum_lo : Real.log (n : ℝ) + Real.eulerMascheroniConstant ≤
      -∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹) := by
    linarith [(abs_sub_le_iff.mp hmert).2]
  have hsum_hi : -∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹) ≤
      Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 := by
    linarith [(abs_sub_le_iff.mp hmert).1]
  have hP_pos : ∀ P ∈ S, 0 < 1 - (polyNorm P : ℝ)⁻¹ := fun P hP => by
    obtain ⟨_, hPi, _, _⟩ := mem_irredsUpTo_props_res hP
    have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) :=
      Nat.ofNat_le_cast.mpr (two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos)
    have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have hP_sq_nn : ∀ P ∈ S, 0 ≤ 1 - (polyNorm P : ℝ)⁻¹ ^ 2 := fun P hP => by
    have h1 := hP_pos P hP
    have h2 : 0 ≤ 1 + (polyNorm P : ℝ)⁻¹ := by positivity
    nlinarith
  have hprod_inv_eq : ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)⁻¹ =
      Real.exp (-∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun P hP => by rw [Real.exp_neg, Real.exp_log (hP_pos P hP)]
  have hprod_minus_eq : ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) =
      Real.exp (∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun P hP => (Real.exp_log (hP_pos P hP)).symm
  have hplus_split : ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹) =
      (∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹ ^ 2)) * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hsq : 1 - (polyNorm P : ℝ)⁻¹ ^ 2 =
        (1 + (polyNorm P : ℝ)⁻¹) * (1 - (polyNorm P : ℝ)⁻¹) := by ring
    rw [hsq, mul_inv_cancel_right₀ (hP_pos P hP).ne']
  have hζ_pos : 0 < zetaPolyAtTwo Fq := zero_lt_one.trans (one_lt_zetaPolyAtTwo Fq)
  refine ⟨?_, ?_, ?_⟩
  · have hexp_lo : Real.exp Real.eulerMascheroniConstant * (n : ℝ) ≤
        ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)⁻¹ := by
      rw [hprod_inv_eq, ← Real.exp_log hn_pos, mul_comm, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hplus_split, ← mul_assoc]
    calc Real.exp Real.eulerMascheroniConstant * (n : ℝ)
        = 1 * (Real.exp Real.eulerMascheroniConstant * (n : ℝ)) := (one_mul _).symm
      _ ≤ (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹ ^ 2)) *
            (∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)⁻¹) :=
          mul_le_mul (one_le_zetaPolyAtTwo_mul_prod_one_sub_inv_sq Fq n) hexp_lo
            (by positivity) (zero_le_one.trans (one_le_zetaPolyAtTwo_mul_prod_one_sub_inv_sq Fq n))
  · have hsq_le1 : ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹ ^ 2) ≤ 1 :=
      (Finset.prod_le_prod₀ hP_sq_nn fun P _ => sub_le_self 1 (sq_nonneg _)).trans_eq
        Finset.prod_const_one
    have hexp_hi : ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)⁻¹ ≤ 9 * (n : ℝ) := by
      have hγ_lt : Real.eulerMascheroniConstant < 1 :=
        Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
      have he2_lt : Real.exp 2 < 9 := by
        have he1_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
      rw [hprod_inv_eq]
      calc Real.exp (-∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹))
          ≤ Real.exp (Real.log (n : ℝ) + 2) := Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) * Real.exp 2 := by rw [Real.exp_add, Real.exp_log hn_pos]
        _ ≤ 9 * (n : ℝ) := by linarith [mul_le_mul_of_nonneg_left he2_lt.le hn_pos.le]
    rw [hplus_split]
    calc zetaPolyAtTwo Fq *
            ((∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹ ^ 2)) * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)⁻¹)
        ≤ 2 * (1 * (9 * (n : ℝ))) :=
          mul_le_mul (zetaPolyAtTwo_le_two Fq)
            (mul_le_mul hsq_le1 hexp_hi (by rw [hprod_inv_eq]; positivity) zero_le_one)
            (mul_nonneg (Finset.prod_nonneg hP_sq_nn) (by rw [hprod_inv_eq]; positivity))
            (by norm_num)
      _ = 18 * (n : ℝ) := by ring
  · have hminus_hi : ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) ≤
        Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) := by
      rw [hprod_minus_eq]
      calc Real.exp (∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹))
          ≤ Real.exp (-Real.eulerMascheroniConstant - Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log (n : ℝ)),
              Real.exp_log hn_pos, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hminus_hi hζ_pos.le).trans_eq (mul_div_assoc _ _ _).symm

private lemma exists_mem_ge_and_le_of_nonempty {α : Type*} {T : Finset α} (hT : T.Nonempty)
    (f : α → ℝ) :
    (∃ x ∈ T, (∑ y ∈ T, f y) / (T.card : ℝ) ≤ f x) ∧
      (∃ x ∈ T, f x ≤ (∑ y ∈ T, f y) / (T.card : ℝ)) := by
  have hc : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hs := Finset.sum_lt_sum_of_nonempty hT fun x hx => hlt x hx
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at hs
    exact lt_irrefl _ hs
  · by_contra! hgt
    have hs := Finset.sum_lt_sum_of_nonempty hT fun x hx => hgt x hx
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at hs
    exact lt_irrefl _ hs

private lemma prescribedSign_avg_approx {Fq : Type*} [Field Fq] [Finite Fq] [DecidableEq Fq]
    (hq : Nat.card Fq % 4 = 1) {N n : ℕ} (hn4 : 40000 ≤ n)
    (hn_le : (n : ℝ) ≤ (N : ℝ) / 80)
    (hN_pow : (N : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 160))
    (h2Pi : (2 : ℝ) ^ PiPoly Fq n ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 5))
    {δ : Fq[X] → ℤ}
    (hδ : ∀ P ∈ (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq), δ P = 1 ∨ δ P = -1) :
    let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
    let T := prescribedSignIrreds Fq N n δ
    let main := zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + (δ P : ℝ) / (polyNorm P : ℝ))
    T.Nonempty ∧
      |(∑ Q ∈ T, L1ChiDReal Fq Q) / (T.card : ℝ) - main| ≤
        (Nat.card Fq : ℝ) ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (520 + 16 * main) := by
  intro S T main
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four_res hq
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq5 : (5 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (five_le_card_of_mod_four_res hq)
  have hq0 : 0 < q := by linarith
  have hnr : (40000 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
  have hNr : (3200000 : ℝ) ≤ (N : ℝ) := by linarith
  have hn1 : 1 ≤ n := by omega
  have hnN : n < N := by
    have : (n : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hN1 : 1 ≤ N := by omega
  set M_pi : ℝ := (piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n
  have hpi_lo : (1 / 2 : ℝ) * (q ^ N / (N : ℝ)) ≤ (piPoly Fq N : ℝ) := by
    have hpnt := (abs_sub_le_iff.mp (abs_piPoly_sub_pow_div_le (F := Fq) hN1)).2
    change q ^ N / (N : ℝ) - (piPoly Fq N : ℝ) ≤ 2 * q ^ ((N : ℝ) / 2) / (N : ℝ) at hpnt
    have hq_half : 4 * q ^ ((N : ℝ) / 2) ≤ q ^ N := by
      have h4 : (4 : ℝ) ≤ q ^ ((N : ℝ) / 2) := by
        calc (4 : ℝ) ≤ 5 ^ (1 : ℝ) := by norm_num
          _ ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hq5 zero_le_one
          _ ≤ q ^ ((N : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc 4 * q ^ ((N : ℝ) / 2)
          ≤ q ^ ((N : ℝ) / 2) * q ^ ((N : ℝ) / 2) := by gcongr
        _ = q ^ N := by rw [← Real.rpow_add hq0, add_halves, Real.rpow_natCast]
    have hdiv_le : 2 * q ^ ((N : ℝ) / 2) / (N : ℝ) ≤ (1 / 2 : ℝ) * (q ^ N / (N : ℝ)) := by
      rw [show (1 / 2 : ℝ) * (q ^ N / (N : ℝ)) = ((1 / 2 : ℝ) * q ^ N) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMpi_lo : (1 / 2 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)) ≤ M_pi := by
    have hden_le : (2 : ℝ) ^ PiPoly Fq n * (N : ℝ) ≤ q ^ ((1 / 4 : ℝ) * (N : ℝ)) := by
      calc (2 : ℝ) ^ PiPoly Fq n * (N : ℝ)
          ≤ q ^ ((N : ℝ) / 5) * q ^ ((N : ℝ) / 160) :=
            mul_le_mul h2Pi hN_pow (by positivity) (by positivity)
        _ = q ^ ((N : ℝ) / 5 + (N : ℝ) / 160) := (Real.rpow_add hq0 _ _).symm
        _ ≤ q ^ ((1 / 4 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hquot : q ^ ((3 / 4 : ℝ) * (N : ℝ)) ≤ q ^ N / ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc q ^ ((3 / 4 : ℝ) * (N : ℝ)) * ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ))
          ≤ q ^ ((3 / 4 : ℝ) * (N : ℝ)) * q ^ ((1 / 4 : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = q ^ N := by
            rw [← Real.rpow_add hq0,
              show (3 / 4 : ℝ) * (N : ℝ) + (1 / 4 : ℝ) * (N : ℝ) = (N : ℝ) by ring,
              Real.rpow_natCast]
    have h2ne : ((2 : ℝ) ^ PiPoly Fq n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hNe : (N : ℝ) ≠ 0 := by positivity
    dsimp only [M_pi]
    calc (1 / 2 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ))
        ≤ (1 / 2 : ℝ) * (q ^ N / ((2 : ℝ) ^ PiPoly Fq n * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hquot (by norm_num)
      _ = ((1 / 2 : ℝ) * (q ^ N / (N : ℝ))) / (2 : ℝ) ^ PiPoly Fq n := by
          field_simp [h2ne, hNe]
      _ ≤ (piPoly Fq N : ℝ) / (2 : ℝ) ^ PiPoly Fq n :=
          div_le_div_of_nonneg_right hpi_lo (by positivity)
  have hcard_diff : |(T.card : ℝ) - M_pi| ≤ 4 * q ^ ((N : ℝ) / 2 + (n : ℝ)) :=
    card_prescribedSignIrreds_sub_piPoly_le hq hnN hδ
  have hexp_card : q ^ ((N : ℝ) / 2 + (n : ℝ)) ≤ q ^ ((5 / 8 : ℝ) * (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hcard_err : |(T.card : ℝ) - M_pi| ≤ 4 * q ^ ((5 / 8 : ℝ) * (N : ℝ)) :=
    hcard_diff.trans (mul_le_mul_of_nonneg_left hexp_card (by norm_num))
  have h16_gap : 16 ≤ q ^ ((1 / 8 : ℝ) * (N : ℝ)) := by
    calc (16 : ℝ) ≤ 5 ^ (2 : ℝ) := by norm_num
      _ ≤ q ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq5 (by norm_num)
      _ ≤ q ^ ((1 / 8 : ℝ) * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hT_lo : (1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)) ≤ (T.card : ℝ) := by
    have hsub := (abs_sub_le_iff.mp hcard_err).2
    have h4_le : 4 * q ^ ((5 / 8 : ℝ) * (N : ℝ)) ≤
        (1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)) := by
      have hsplit_q : q ^ ((3 / 4 : ℝ) * (N : ℝ)) =
          q ^ ((1 / 8 : ℝ) * (N : ℝ)) * q ^ ((5 / 8 : ℝ) * (N : ℝ)) := by
        rw [← Real.rpow_add hq0]; congr 1; ring
      rw [hsplit_q]
      nlinarith [Real.rpow_pos_of_pos hq0 ((5 / 8 : ℝ) * (N : ℝ))]
    linarith
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hT_lo
  have hT_ne : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hT_pos)
  have homega := omega_sum_L1ChiD hq hn1 hnN hδ
  have hreal_omega : (∑ Q ∈ T, L1ChiD Fq Q) -
      (zetaPolyAtTwo Fq : ℂ) * ((piPoly Fq N : ℂ) / (2 : ℂ) ^ PiPoly Fq n) *
        ∏ P ∈ S, (1 + (δ P : ℂ) / (polyNorm P : ℂ)) =
      (((∑ Q ∈ T, L1ChiDReal Fq Q) - M_pi * main : ℝ) : ℂ) := by
    have hsum_real : ∑ Q ∈ T, L1ChiD Fq Q = ∑ Q ∈ T, (L1ChiDReal Fq Q : ℂ) :=
      Finset.sum_congr rfl fun Q hQ => by
        obtain ⟨hQm, hQi, hQd⟩ :=
          (mem_monicIrredPolysOfNatDegree N).mp (mem_prescribedSignIrreds.mp hQ).1
        exact L1ChiD_eq_ofReal hodd hN1 ((mem_Hn (Fq := Fq)).mpr ⟨hQm, hQi.squarefree, hQd⟩)
    rw [hsum_real]; dsimp only [M_pi, main]; push_cast; ring
  rw [hreal_omega, Complex.norm_real, Real.norm_eq_abs] at homega
  have homega_58 : |(∑ Q ∈ T, L1ChiDReal Fq Q) - M_pi * main| ≤
      130 * q ^ ((5 / 8 : ℝ) * (N : ℝ)) := by
    have hN2_pow : (N : ℝ) ^ 2 ≤ q ^ ((N : ℝ) / 80) := by
      calc (N : ℝ) ^ 2 ≤ (q ^ ((N : ℝ) / 160)) ^ 2 := pow_le_pow_left₀ (by positivity) hN_pow 2
        _ = q ^ ((N : ℝ) / 80) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]; congr 1; ring
    have hq_exp : q ^ ((N : ℝ) / 2 + 2 * (n : ℝ)) ≤
        q ^ ((N : ℝ) / 2 + 2 * ((N : ℝ) / 80)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine homega.trans ?_
    calc 130 * (N : ℝ) ^ 2 * q ^ ((N : ℝ) / 2 + 2 * (n : ℝ))
        ≤ 130 * q ^ ((N : ℝ) / 80) * q ^ ((N : ℝ) / 2 + 2 * ((N : ℝ) / 80)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN2_pow (by norm_num)) hq_exp
            (by positivity) (by positivity)
      _ = 130 * q ^ ((N : ℝ) / 80 + ((N : ℝ) / 2 + 2 * ((N : ℝ) / 80))) := by
          rw [mul_assoc, ← Real.rpow_add hq0]
      _ ≤ 130 * q ^ ((5 / 8 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
  have hmain_nn : 0 ≤ main := by
    dsimp only [main]
    refine mul_nonneg (zero_le_one.trans (one_lt_zetaPolyAtTwo Fq).le)
      (Finset.prod_nonneg fun P hP => ?_)
    obtain ⟨_, hPi, _, _⟩ := mem_irredsUpTo_props_res hP
    have hp2 : (2 : ℝ) ≤ (polyNorm P : ℝ) :=
      Nat.ofNat_le_cast.mpr (two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos)
    rcases hδ P hP with h1 | hm1
    · rw [h1]; positivity
    · rw [hm1]; push_cast
      have hinv : (polyNorm P : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [show (1 : ℝ) + (-1 : ℝ) / (polyNorm P : ℝ) = 1 - (polyNorm P : ℝ)⁻¹ by ring]
      linarith
  have hratio : q ^ ((5 / 8 : ℝ) * (N : ℝ)) / ((1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ))) =
      4 * q ^ (-(1 / 8 : ℝ) * (N : ℝ)) := by
    rw [div_mul_eq_div_div_swap, ← Real.rpow_sub hq0,
      show (5 / 8 : ℝ) * (N : ℝ) - (3 / 4 : ℝ) * (N : ℝ) = -(1 / 8 : ℝ) * (N : ℝ) by ring]
    ring
  refine ⟨hT_ne, ?_⟩
  have hdecomp_avg : (∑ Q ∈ T, L1ChiDReal Fq Q) / (T.card : ℝ) - main =
      ((∑ Q ∈ T, L1ChiDReal Fq Q) - M_pi * main) / (T.card : ℝ) +
        ((M_pi - (T.card : ℝ)) * main) / (T.card : ℝ) := by
    field_simp [hT_pos.ne']; ring
  rw [hdecomp_avg]
  calc |((∑ Q ∈ T, L1ChiDReal Fq Q) - M_pi * main) / (T.card : ℝ) +
          ((M_pi - (T.card : ℝ)) * main) / (T.card : ℝ)|
      ≤ (|(∑ Q ∈ T, L1ChiDReal Fq Q) - M_pi * main| +
          |M_pi - (T.card : ℝ)| * main) / (T.card : ℝ) := by
        rw [← add_div, abs_div, abs_of_pos hT_pos]
        refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hT_pos.le
        rw [abs_mul, abs_of_nonneg hmain_nn]
    _ ≤ (130 * q ^ ((5 / 8 : ℝ) * (N : ℝ)) +
          4 * q ^ ((5 / 8 : ℝ) * (N : ℝ)) * main) /
          ((1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ))) := by
        rw [abs_sub_comm] at hcard_err; gcongr
    _ = (130 + 4 * main) *
          (q ^ ((5 / 8 : ℝ) * (N : ℝ)) / ((1 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) * (N : ℝ)))) := by
        ring
    _ = q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (520 + 16 * main) := by rw [hratio]; ring

private lemma omega_exists_large_Q1 {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {N n : ℕ} {L_arg : ℝ} (hn4 : 40000 ≤ n)
    (hn_le : (n : ℝ) ≤ (N : ℝ) / 80)
    (hN_pow : (N : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 160))
    (h2Pi : (2 : ℝ) ^ PiPoly Fq n ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 5))
    (hn_L_lo : L_arg - 6 ≤ (n : ℝ))
    (hdecay_n2 : (Nat.card Fq : ℝ) ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (n : ℝ) ^ 2 ≤ 1 / 10000) :
    ∃ Q₁ ∈ monicIrredPolysOfNatDegree Fq N,
      Real.exp Real.eulerMascheroniConstant * L_arg - 30 ≤ L1ChiDReal Fq Q₁ := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq_res Fq]
  obtain ⟨hmert_lo, hmert_hi, _⟩ := mertens_plus_minus_bounds (Fq := Fq) (by omega : 16 ≤ n)
  obtain ⟨hT1_ne, havg1⟩ := prescribedSign_avg_approx hq hn4 hn_le hN_pow h2Pi
    (δ := fun _ => 1) (fun _ _ => Or.inl rfl)
  obtain ⟨Q₁, hQ₁_T, hQ₁_ge⟩ := (exists_mem_ge_and_le_of_nonempty hT1_ne (L1ChiDReal Fq)).1
  refine ⟨Q₁, (mem_prescribedSignIrreds.mp hQ₁_T).1, ?_⟩
  let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
  have hm1_eq : (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + ((1 : ℤ) : ℝ) / (polyNorm P : ℝ))) =
      zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹) := by
    congr 1; refine Finset.prod_congr rfl fun P _ => ?_; push_cast; rw [one_div]
  rw [hm1_eq] at havg1
  have herr1_le2 : q ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
      (520 + 16 * (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹))) ≤ 2 := by
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hfactor : 520 + 16 * (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹)) ≤
        808 * (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnr1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hnr1
      linarith
    calc q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * _
        ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (808 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = 808 * (q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (n : ℝ) ^ 2) := by ring
      _ ≤ 808 * (1 / 10000) := mul_le_mul_of_nonneg_left hdecay_n2 (by norm_num)
      _ ≤ 2 := by norm_num
  have havg1_lo : Real.exp Real.eulerMascheroniConstant * (n : ℝ) - 2 ≤
      (∑ Q ∈ prescribedSignIrreds Fq N n (fun _ => 1), L1ChiDReal Fq Q) /
        ((prescribedSignIrreds Fq N n (fun _ => 1)).card : ℝ) := by
    linarith [(abs_sub_le_iff.mp havg1).2]
  have heg_lt3 : Real.exp Real.eulerMascheroniConstant < 3 :=
    (Real.exp_lt_exp.mpr (Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num))).trans
      (Real.exp_one_lt_d9.trans (by norm_num))
  have h6 : Real.exp Real.eulerMascheroniConstant * L_arg - 30 ≤
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) - 2 := by
    nlinarith [Real.exp_pos Real.eulerMascheroniConstant]
  exact h6.trans (havg1_lo.trans hQ₁_ge)

private lemma omega_exists_small_Q2 {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {N n : ℕ} {L_arg : ℝ} (hn4 : 40000 ≤ n)
    (hn_le : (n : ℝ) ≤ (N : ℝ) / 80)
    (hN_pow : (N : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 160))
    (h2Pi : (2 : ℝ) ^ PiPoly Fq n ≤ (Nat.card Fq : ℝ) ^ ((N : ℝ) / 5))
    (hn_L_lo : L_arg - 6 ≤ (n : ℝ)) (hL_ge40 : 40000 ≤ L_arg)
    (hdecay_n2 : (Nat.card Fq : ℝ) ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (n : ℝ) ^ 2 ≤ 1 / 10000) :
    ∃ Q₂ ∈ monicIrredPolysOfNatDegree Fq N,
      L1ChiDReal Fq Q₂ ≤
        zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) * (L_arg - 30)⁻¹ := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hζ1 : 1 < zetaPolyAtTwo Fq := one_lt_zetaPolyAtTwo Fq
  have hζ2 : zetaPolyAtTwo Fq ≤ 2 := zetaPolyAtTwo_le_two Fq
  obtain ⟨_, _, hmert_minus⟩ := mertens_plus_minus_bounds (Fq := Fq) (by omega : 16 ≤ n)
  obtain ⟨hT2_ne, havg2⟩ := prescribedSign_avg_approx hq hn4 hn_le hN_pow h2Pi
    (δ := fun _ => -1) (fun _ _ => Or.inr rfl)
  obtain ⟨Q₂, hQ₂_T, hQ₂_le⟩ := (exists_mem_ge_and_le_of_nonempty hT2_ne (L1ChiDReal Fq)).2
  refine ⟨Q₂, (mem_prescribedSignIrreds.mp hQ₂_T).1, ?_⟩
  let S := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree Fq)
  have hm2_eq : (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 + ((-1 : ℤ) : ℝ) / (polyNorm P : ℝ))) =
      zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) := by
    congr 1; refine Finset.prod_congr rfl fun P _ => ?_; push_cast; ring
  rw [hm2_eq] at havg2
  have hnr4 : (40000 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm2_le2 : zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) ≤ 2 := by
    have h1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    calc zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)
        ≤ zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) := hmert_minus
      _ ≤ (2 * 1) / 1 := by gcongr; linarith
      _ = 2 := by norm_num
  have hζeg_lo : (1 / 3 : ℝ) ≤ zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) := by
    have hγ1 : Real.eulerMascheroniConstant < 1 :=
      Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
    have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1), one_div, inv_inv]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le
    nlinarith
  have herr2_le : q ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
      (520 + 16 * (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹))) ≤
      zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hnr_pos)]
    have hq_nn : 0 ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) :=
      Real.rpow_nonneg (by linarith [two_le_card_fq_res Fq]) _
    calc q ^ (-(1 / 8 : ℝ) * (N : ℝ)) *
            (520 + 16 * (zetaPolyAtTwo Fq * ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹))) * (n : ℝ) ^ 2
        ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (520 + 16 * 2) * (n : ℝ) ^ 2 := by gcongr
      _ = 552 * (q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (n : ℝ) ^ 2) := by ring
      _ ≤ 552 * (1 / 10000) := mul_le_mul_of_nonneg_left hdecay_n2 (by norm_num)
      _ ≤ zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) := by linarith
  have havg2_hi : (∑ Q ∈ prescribedSignIrreds Fq N n (fun _ => -1), L1ChiDReal Fq Q) /
        ((prescribedSignIrreds Fq N n (fun _ => -1)).card : ℝ) ≤
      zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) *
        (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    have h1 := (abs_sub_le_iff.mp havg2).1
    calc (∑ Q ∈ prescribedSignIrreds Fq N n (fun _ => -1), L1ChiDReal Fq Q) / _
        ≤ zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) +
            zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) / (n : ℝ) ^ 2 := by
          linarith
      _ = zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) *
            (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by ring
  have hinv_step : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ (L_arg - 30)⁻¹ := by
    have hn1_inv : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1)⁻¹ := by
      rw [← one_div ((n : ℝ) - 1), le_div_iff₀ (by linarith)]
      have hcomb : (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) * ((n : ℝ) - 1) =
          ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by field_simp [hnr_pos.ne']; ring
      rw [hcomb, div_le_one (sq_pos_of_pos hnr_pos)]; linarith
    exact hn1_inv.trans (inv_anti₀ (by linarith) (by linarith))
  refine hQ₂_le.trans (havg2_hi.trans ?_)
  exact mul_le_mul_of_nonneg_left hinv_step (by positivity)

/-- **Unconditional optimal $\Omega$-results for $L(1, \chi_Q)$ (`Theorem 1.6`,
`Eq. (1.13)`, `Eq. (1.14)`, L247–264)**:
for every finite field `Fq` with `|Fq| % 4 = 1`, there exist `N₀ : ℕ` and `C > 0` such that for
every degree `N ≥ N₀`, there exist monic irreducible polynomials `Q₁, Q₂` of degree `N` satisfying
`L(1, χ_{Q₁}) ≥ e^γ (log_2 |Q₁| + log_3 |Q₁|) - C` and
`0 < L(1, χ_{Q₂}) ≤ ζ_A(2) e^{-γ} (log_2 |Q₂| + log_3 |Q₂| - C)⁻¹`
(with `0 < log_2 |Q₂| + log_3 |Q₂| - C` and `|Q₁| = |Q₂| = |Fq| ^ N`). -/
theorem omega_results (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ Q₁ Q₂ : Fq[X],
        Q₁ ∈ monicIrredPolysOfNatDegree Fq N ∧
        Q₂ ∈ monicIrredPolysOfNatDegree Fq N ∧
        polyNorm Q₁ = Nat.card Fq ^ N ∧
        polyNorm Q₂ = Nat.card Fq ^ N ∧
        Real.exp Real.eulerMascheroniConstant *
            (logQ2 Fq (polyNorm Q₁ : ℝ) + logQ3 Fq (polyNorm Q₁ : ℝ)) - C ≤
          L1ChiDReal Fq Q₁ ∧
        0 < L1ChiDReal Fq Q₂ ∧
        0 < logQ2 Fq (polyNorm Q₂ : ℝ) + logQ3 Fq (polyNorm Q₂ : ℝ) - C ∧
        L1ChiDReal Fq Q₂ ≤
          zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) *
            (logQ2 Fq (polyNorm Q₂ : ℝ) + logQ3 Fq (polyNorm Q₂ : ℝ) - C)⁻¹ := by
  classical
  have hodd : ¬ 2 ∣ Nat.card Fq := odd_card_of_mod_four_res hq
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq5 : (5 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (five_le_card_of_mod_four_res hq)
  have hq0 : 0 < q := by linarith
  have hlq1 : 1 < Real.log q := log_card_fq_gt_one hq
  have hζ1 : 1 < zetaPolyAtTwo Fq := one_lt_zetaPolyAtTwo Fq
  have hζ2 : zetaPolyAtTwo Fq ≤ 2 := zetaPolyAtTwo_le_two Fq
  let K₀ : ℕ := max 40000 (20 * Nat.card Fq)
  refine ⟨Nat.card Fq ^ K₀, 30, by norm_num, fun N hN => ?_⟩
  have hK40 : 40000 ≤ K₀ := le_max_left _ _
  have hK20q : 20 * Nat.card Fq ≤ K₀ := le_max_right _ _
  have hqK_le : q ^ K₀ ≤ (N : ℝ) := by dsimp only [q]; exact_mod_cast hN
  have hN_ge_5pow : (5 : ℝ) ^ 16 ≤ (N : ℝ) := by
    calc (5 : ℝ) ^ 16 ≤ q ^ 16 := pow_le_pow_left₀ (by norm_num) hq5 16
      _ ≤ q ^ K₀ := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (N : ℝ) := hqK_le
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN_ge_5pow
  have hN1 : 1 ≤ N := by exact_mod_cast hN1_r
  have hlogQN_lo : (K₀ : ℝ) ≤ logQ Fq (N : ℝ) := by
    rw [← logQ_pow Fq K₀]; exact logQ_mono (by positivity) hqK_le
  have hlogQN_40 : (40000 : ℝ) ≤ logQ Fq (N : ℝ) := (Nat.ofNat_le_cast.mpr hK40).trans hlogQN_lo
  have hlogQN_20q : 20 * q ≤ logQ Fq (N : ℝ) := by
    have : (20 : ℝ) * q = ((20 * Nat.card Fq : ℕ) : ℝ) := by push_cast; rfl
    exact (this ▸ Nat.cast_le.mpr hK20q).trans hlogQN_lo
  have hlogQN_160 : logQ Fq (N : ℝ) ≤ (N : ℝ) / 160 := by
    have h34 : (640 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h5_34 : ((5 : ℝ) ^ 16) ^ (3 / 4 : ℝ) = (5 : ℝ) ^ 12 := by
        rw [← Real.rpow_natCast 5 16, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast 5 12]; congr 1; norm_num
      exact (by norm_num : (640 : ℝ) ≤ 5 ^ 12).trans
        (h5_34 ▸ Real.rpow_le_rpow (by positivity) hN_ge_5pow (by norm_num))
    have hqtr : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 640 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (N : ℝ) ^ (1 / 4 : ℝ) * 640
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left h34 (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    calc logQ Fq (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := logQ_le_four_rpow_quarter hq hN1_r
      _ ≤ 4 * ((N : ℝ) / 640) := by gcongr
      _ = (N : ℝ) / 160 := by ring
  have hN_pow : (N : ℝ) ≤ q ^ ((N : ℝ) / 160) := by
    conv_lhs => rw [← rpow_logQ_eq (Fq := Fq) (by linarith : (0 : ℝ) < N)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hlogQN_160
  set X_N : ℝ := (N : ℝ) * logQ Fq (N : ℝ) / (10 * zetaPolyAtTwo Fq)
  have hXN_lo : q * (N : ℝ) ≤ X_N := by
    dsimp only [X_N]; rw [le_div_iff₀ (by linarith)]
    calc q * (N : ℝ) * (10 * zetaPolyAtTwo Fq) ≤ q * (N : ℝ) * (10 * 2) := by gcongr
      _ = (N : ℝ) * (20 * q) := by ring
      _ ≤ (N : ℝ) * logQ Fq (N : ℝ) := mul_le_mul_of_nonneg_left hlogQN_20q (by positivity)
  have hXN_hi : X_N ≤ (N : ℝ) ^ 2 := by
    dsimp only [X_N]; rw [div_le_iff₀ (by linarith)]
    have : logQ Fq (N : ℝ) ≤ (N : ℝ) := by linarith
    nlinarith
  have hlogXN_lo : 1 + logQ Fq (N : ℝ) ≤ logQ Fq X_N := by
    have h1 : logQ Fq (q * (N : ℝ)) = 1 + logQ Fq (N : ℝ) := by
      rw [logQ_def, logQ_def, Real.log_mul hq0.ne' (by linarith), add_div, div_self (by linarith)]
    exact h1 ▸ logQ_mono (by positivity) hXN_lo
  set n : ℕ := Nat.floor (logQ Fq X_N)
  have hn_gt_logN : logQ Fq (N : ℝ) < (n : ℝ) := by
    linarith [Nat.lt_floor_add_one (logQ Fq X_N)]
  have hn4 : 40000 ≤ n := by
    have hlt : (40000 : ℝ) < (n : ℝ) := hlogQN_40.trans_lt hn_gt_logN
    exact_mod_cast hlt.le
  have hn_le_logXN : (n : ℝ) ≤ logQ Fq X_N := Nat.floor_le (by linarith)
  have hn_le : (n : ℝ) ≤ (N : ℝ) / 80 := by
    have hlogN2 : logQ Fq ((N : ℝ) ^ 2) = 2 * logQ Fq (N : ℝ) := by
      rw [logQ_def, logQ_def, Real.log_pow]; push_cast; ring
    calc (n : ℝ) ≤ logQ Fq X_N := hn_le_logXN
      _ ≤ logQ Fq ((N : ℝ) ^ 2) := logQ_mono (by positivity) hXN_hi
      _ = 2 * logQ Fq (N : ℝ) := hlogN2
      _ ≤ 2 * ((N : ℝ) / 160) := by gcongr
      _ = (N : ℝ) / 80 := by ring
  have h2Pi : (2 : ℝ) ^ PiPoly Fq n ≤ q ^ ((N : ℝ) / 5) := by
    have hqn_le : q ^ n ≤ X_N := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hn_le_logXN).trans_eq
        (rpow_logQ_eq (by positivity))
    have hmain_n : zetaPolyAtTwo Fq * q ^ n / (n : ℝ) ≤ (N : ℝ) / 10 := by
      calc zetaPolyAtTwo Fq * q ^ n / (n : ℝ)
          ≤ zetaPolyAtTwo Fq * X_N / logQ Fq (N : ℝ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqn_le (by linarith))
              (by linarith) hn_gt_logN.le
        _ = (N : ℝ) / 10 := by
            dsimp only [X_N]
            have h1 : (0 : ℝ) < zetaPolyAtTwo Fq := by linarith
            have h2 : (0 : ℝ) < logQ Fq (N : ℝ) := by linarith
            field_simp [h1.ne', h2.ne']
    have hPi_le : (PiPoly Fq n : ℝ) ≤ (N : ℝ) / 5 := by
      linarith [PiPoly_le_two_mul_main_of_large (Fq := Fq) hn4]
    calc (2 : ℝ) ^ PiPoly Fq n
        ≤ q ^ PiPoly Fq n := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = q ^ (PiPoly Fq n : ℝ) := (Real.rpow_natCast q _).symm
      _ ≤ q ^ ((N : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) hPi_le
  set L_arg : ℝ := logQ Fq (N : ℝ) + logQ Fq (logQ Fq (N : ℝ))
  have hL_eq_polyNorm : ∀ {Q : Fq[X]}, Q ∈ monicIrredPolysOfNatDegree Fq N →
      logQ2 Fq (polyNorm Q : ℝ) + logQ3 Fq (polyNorm Q : ℝ) = L_arg := fun {Q} hQ => by
    obtain ⟨hQm, _, hQd⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ
    rw [logQ3_def, logQ2_def, logQ_polyNorm Fq hQm.ne_zero, hQd]
  have hn_L_lo : L_arg - 6 ≤ (n : ℝ) := by
    have hlog10ζ : logQ Fq (10 * zetaPolyAtTwo Fq) ≤ 5 := by
      have h20 : 10 * zetaPolyAtTwo Fq ≤ Real.exp 5 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he5 : (32 : ℝ) ≤ Real.exp 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (32 : ℝ) = 2 ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        linarith
      have hlog_le : Real.log (10 * zetaPolyAtTwo Fq) ≤ 5 := by
        simpa using Real.log_le_log (by linarith) h20
      calc logQ Fq (10 * zetaPolyAtTwo Fq)
          = Real.log (10 * zetaPolyAtTwo Fq) / Real.log q := rfl
        _ ≤ Real.log (10 * zetaPolyAtTwo Fq) / 1 :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) zero_lt_one hlq1.le
        _ ≤ 5 := by linarith
    have hlogXN_id : logQ Fq X_N = L_arg - logQ Fq (10 * zetaPolyAtTwo Fq) := by
      dsimp only [X_N, L_arg]
      rw [logQ_def, Real.log_div (by positivity) (by linarith),
        Real.log_mul (by linarith) (by linarith), sub_div, add_div, ← logQ_def, ← logQ_def,
        ← logQ_def]
    linarith [Nat.lt_floor_add_one (logQ Fq X_N)]
  have hL_ge40 : 40000 ≤ L_arg := by
    dsimp only [L_arg]
    have : 0 ≤ logQ Fq (logQ Fq (N : ℝ)) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  have hdecay_n2 : q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (n : ℝ) ^ 2 ≤ 1 / 10000 := by
    have hn2_pow : (n : ℝ) ^ 2 ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) := by
      have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by linarith
      calc (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_N 2
        _ ≤ (q ^ ((N : ℝ) / 160)) ^ 2 := pow_le_pow_left₀ (by positivity) hN_pow 2
        _ = q ^ ((N : ℝ) / 80) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]; congr 1; ring
        _ ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hq_10000 : (10000 : ℝ) ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) := by
      calc (10000 : ℝ) ≤ 5 ^ (6 : ℝ) := by norm_num
        _ ≤ q ^ (6 : ℝ) := Real.rpow_le_rpow (by norm_num) hq5 (by norm_num)
        _ ≤ q ^ ((1 / 16 : ℝ) * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * (n : ℝ) ^ 2
        ≤ q ^ (-(1 / 8 : ℝ) * (N : ℝ)) * q ^ ((1 / 16 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hn2_pow (by positivity)
      _ = (q ^ ((1 / 16 : ℝ) * (N : ℝ)))⁻¹ := by
          rw [← Real.rpow_add hq0, ← Real.rpow_neg hq0.le]; congr 1; ring
      _ ≤ (10000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq_10000
      _ = 1 / 10000 := by norm_num
  obtain ⟨Q₁, hQ₁_mem, hQ₁_bd⟩ :=
    omega_exists_large_Q1 hq hn4 hn_le hN_pow h2Pi hn_L_lo hdecay_n2
  obtain ⟨Q₂, hQ₂_mem, hQ₂_bd⟩ :=
    omega_exists_small_Q2 hq hn4 hn_le hN_pow h2Pi hn_L_lo hL_ge40 hdecay_n2
  obtain ⟨hQ₁m, _, hQ₁d⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ₁_mem
  obtain ⟨hQ₂m, hQ₂i, hQ₂d⟩ := (mem_monicIrredPolysOfNatDegree N).mp hQ₂_mem
  have hQ₁_norm : polyNorm Q₁ = Nat.card Fq ^ N := by rw [hQ₁m.polyNorm, hQ₁d]
  have hQ₂_norm : polyNorm Q₂ = Nat.card Fq ^ N := by rw [hQ₂m.polyNorm, hQ₂d]
  have hQ₂_pos : 0 < L1ChiDReal Fq Q₂ :=
    L1ChiDReal_pos hodd hN1 ((mem_Hn (Fq := Fq)).mpr ⟨hQ₂m, hQ₂i.squarefree, hQ₂d⟩)
  exact ⟨Q₁, Q₂, hQ₁_mem, hQ₂_mem, hQ₁_norm, hQ₂_norm,
    (hL_eq_polyNorm hQ₁_mem).symm ▸ hQ₁_bd, hQ₂_pos,
    (hL_eq_polyNorm hQ₂_mem).symm ▸ (by linarith : 0 < L_arg - 30),
    (hL_eq_polyNorm hQ₂_mem).symm ▸ hQ₂_bd⟩

/-- **Artin class-number $\Omega$-results in the ramified / imaginary quadratic ensemble
`\mathcal{H}_{2g+1}` (Section 1.1, L320)**:
when `|Fq| % 4 = 1`, for all sufficiently large genera `g`, there exist monic irreducible
`Q₁, Q₂ ∈ Hn Fq (2 * g + 1)` attaining extreme large and small values of `quadClassNumber`. -/
theorem omega_quadClassNumber_ramified (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ (g₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ g : ℕ, g₀ ≤ g →
      ∃ Q₁ Q₂ : Fq[X],
        Q₁ ∈ Hn Fq (2 * g + 1) ∧ Irreducible Q₁ ∧
        Q₂ ∈ Hn Fq (2 * g + 1) ∧ Irreducible Q₂ ∧
        (Nat.card Fq : ℝ) ^ g *
            (Real.exp Real.eulerMascheroniConstant *
              (logQ Fq (2 * g + 1 : ℝ) + logQ2 Fq (2 * g + 1 : ℝ)) - C) ≤
          (quadClassNumber Fq Q₁ : ℝ) ∧
        0 < (quadClassNumber Fq Q₂ : ℝ) ∧
        0 < logQ Fq (2 * g + 1 : ℝ) + logQ2 Fq (2 * g + 1 : ℝ) - C ∧
        (quadClassNumber Fq Q₂ : ℝ) ≤
          (Nat.card Fq : ℝ) ^ g *
            (zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) *
              (logQ Fq (2 * g + 1 : ℝ) + logQ2 Fq (2 * g + 1 : ℝ) - C)⁻¹) := by
  obtain ⟨N₀, C, hC, homega⟩ := omega_results Fq hq
  refine ⟨N₀, C, hC, fun g hg => ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hlo, hpos, hden, hhi⟩ := homega (2 * g + 1) (by omega)
  obtain ⟨hQ₁m, hQ₁i, hQ₁d⟩ := (mem_monicIrredPolysOfNatDegree (2 * g + 1)).mp hQ₁
  obtain ⟨hQ₂m, hQ₂i, hQ₂d⟩ := (mem_monicIrredPolysOfNatDegree (2 * g + 1)).mp hQ₂
  have hQ₁H : Q₁ ∈ Hn Fq (2 * g + 1) := (mem_Hn (Fq := Fq)).mpr ⟨hQ₁m, hQ₁i.squarefree, hQ₁d⟩
  have hQ₂H : Q₂ ∈ Hn Fq (2 * g + 1) := (mem_Hn (Fq := Fq)).mpr ⟨hQ₂m, hQ₂i.squarefree, hQ₂d⟩
  have hl₁ : logQ2 Fq (polyNorm Q₁ : ℝ) + logQ3 Fq (polyNorm Q₁ : ℝ) =
      logQ Fq (2 * g + 1 : ℝ) + logQ2 Fq (2 * g + 1 : ℝ) := by
    rw [logQ3_def, logQ2_def, logQ2_def, logQ_polyNorm Fq hQ₁m.ne_zero, hQ₁d]; push_cast; rfl
  have hl₂ : logQ2 Fq (polyNorm Q₂ : ℝ) + logQ3 Fq (polyNorm Q₂ : ℝ) =
      logQ Fq (2 * g + 1 : ℝ) + logQ2 Fq (2 * g + 1 : ℝ) := by
    rw [logQ3_def, logQ2_def, logQ2_def, logQ_polyNorm Fq hQ₂m.ne_zero, hQ₂d]; push_cast; rfl
  rw [hl₁] at hlo; rw [hl₂] at hden hhi
  have hq_pow_pos : (0 : ℝ) < (Nat.card Fq : ℝ) ^ g :=
    pow_pos (by linarith [two_le_card_fq_res Fq]) g
  refine ⟨Q₁, Q₂, hQ₁H, hQ₁i, hQ₂H, hQ₂i, ?_, ?_, hden, ?_⟩
  · rw [quadClassNumber_eq_ramified hq hQ₁H]; exact mul_le_mul_of_nonneg_left hlo hq_pow_pos.le
  · rw [quadClassNumber_eq_ramified hq hQ₂H]; exact mul_pos hq_pow_pos hpos
  · rw [quadClassNumber_eq_ramified hq hQ₂H]; exact mul_le_mul_of_nonneg_left hhi hq_pow_pos.le

/-- **Artin class-number-regulator $\Omega$-results in the real quadratic ensemble
`\mathcal{H}_{2g+2}` (Section 1.1, L350)**:
when `|Fq| % 4 = 1`, for all sufficiently large `g`, there exist monic irreducible
`Q₁, Q₂ ∈ Hn Fq (2 * g + 2)` attaining extreme large and small values of `h_D R_D`. -/
theorem omega_quadClassNumber_real (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ (g₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ g : ℕ, g₀ ≤ g →
      ∃ Q₁ Q₂ : Fq[X],
        Q₁ ∈ Hn Fq (2 * g + 2) ∧ Irreducible Q₁ ∧
        Q₂ ∈ Hn Fq (2 * g + 2) ∧ Irreducible Q₂ ∧
        ((Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)) *
            (Real.exp Real.eulerMascheroniConstant *
              (logQ Fq (2 * g + 2 : ℝ) + logQ2 Fq (2 * g + 2 : ℝ)) - C) ≤
          (quadClassNumber Fq Q₁ : ℝ) * (quadRegulator Fq Q₁ : ℝ) ∧
        0 < (quadClassNumber Fq Q₂ : ℝ) * (quadRegulator Fq Q₂ : ℝ) ∧
        0 < logQ Fq (2 * g + 2 : ℝ) + logQ2 Fq (2 * g + 2 : ℝ) - C ∧
        (quadClassNumber Fq Q₂ : ℝ) * (quadRegulator Fq Q₂ : ℝ) ≤
          ((Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)) *
            (zetaPolyAtTwo Fq * Real.exp (-Real.eulerMascheroniConstant) *
              (logQ Fq (2 * g + 2 : ℝ) + logQ2 Fq (2 * g + 2 : ℝ) - C)⁻¹) := by
  obtain ⟨N₀, C, hC, homega⟩ := omega_results Fq hq
  refine ⟨N₀, C, hC, fun g hg => ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hlo, hpos, hden, hhi⟩ := homega (2 * g + 2) (by omega)
  obtain ⟨hQ₁m, hQ₁i, hQ₁d⟩ := (mem_monicIrredPolysOfNatDegree (2 * g + 2)).mp hQ₁
  obtain ⟨hQ₂m, hQ₂i, hQ₂d⟩ := (mem_monicIrredPolysOfNatDegree (2 * g + 2)).mp hQ₂
  have hQ₁H : Q₁ ∈ Hn Fq (2 * g + 2) := (mem_Hn (Fq := Fq)).mpr ⟨hQ₁m, hQ₁i.squarefree, hQ₁d⟩
  have hQ₂H : Q₂ ∈ Hn Fq (2 * g + 2) := (mem_Hn (Fq := Fq)).mpr ⟨hQ₂m, hQ₂i.squarefree, hQ₂d⟩
  have hl₁ : logQ2 Fq (polyNorm Q₁ : ℝ) + logQ3 Fq (polyNorm Q₁ : ℝ) =
      logQ Fq (2 * g + 2 : ℝ) + logQ2 Fq (2 * g + 2 : ℝ) := by
    rw [logQ3_def, logQ2_def, logQ2_def, logQ_polyNorm Fq hQ₁m.ne_zero, hQ₁d]; push_cast; rfl
  have hl₂ : logQ2 Fq (polyNorm Q₂ : ℝ) + logQ3 Fq (polyNorm Q₂ : ℝ) =
      logQ Fq (2 * g + 2 : ℝ) + logQ2 Fq (2 * g + 2 : ℝ) := by
    rw [logQ3_def, logQ2_def, logQ2_def, logQ_polyNorm Fq hQ₂m.ne_zero, hQ₂d]; push_cast; rfl
  rw [hl₁] at hlo; rw [hl₂] at hden hhi
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_res Fq
  have hfac_pos : 0 < (Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1) :=
    div_pos (pow_pos (by linarith) _) (by linarith)
  refine ⟨Q₁, Q₂, hQ₁H, hQ₁i, hQ₂H, hQ₂i, ?_, ?_, hden, ?_⟩
  · rw [quadClassNumber_mul_quadRegulator_eq_real hq hQ₁H]
    exact mul_le_mul_of_nonneg_left hlo hfac_pos.le
  · rw [quadClassNumber_mul_quadRegulator_eq_real hq hQ₂H]; exact mul_pos hfac_pos hpos
  · rw [quadClassNumber_mul_quadRegulator_eq_real hq hQ₂H]
    exact mul_le_mul_of_nonneg_left hhi hfac_pos.le

end OmegaMainTheorem

/-! ### 2. Concrete Non-Vacuity Witness over `\mathbb{F}_5` -/

section Witness

local instance instFactPrimeFiveOmega : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity witness over `\mathbb{F}_5` (`ZMod 5`): `\deg \mathcal{P}(1) = 5`,
`\mathcal{P}(1)` has `32` monic divisors, and `omega_results` produces genuine monic irreducible
witnesses `Q₁, Q₂` satisfying both `Eq. (1.13)` and `Eq. (1.14)`. -/
theorem omega_zmod_five_witness :
    (primorialPoly (ZMod 5) 1).natDegree = 5 ∧
      (monicDivisors (primorialPoly (ZMod 5) 1)).card = 32 ∧
      ∃ (N : ℕ) (C : ℝ) (Q₁ Q₂ : (ZMod 5)[X]),
        0 < C ∧ 1 ≤ N ∧
        Q₁ ∈ monicIrredPolysOfNatDegree (ZMod 5) N ∧
        Q₂ ∈ monicIrredPolysOfNatDegree (ZMod 5) N ∧
        Real.exp Real.eulerMascheroniConstant *
            (logQ2 (ZMod 5) (polyNorm Q₁ : ℝ) + logQ3 (ZMod 5) (polyNorm Q₁ : ℝ)) - C ≤
          L1ChiDReal (ZMod 5) Q₁ ∧
        0 < L1ChiDReal (ZMod 5) Q₂ ∧
        0 < logQ2 (ZMod 5) (polyNorm Q₂ : ℝ) + logQ3 (ZMod 5) (polyNorm Q₂ : ℝ) - C ∧
        L1ChiDReal (ZMod 5) Q₂ ≤
          zetaPolyAtTwo (ZMod 5) * Real.exp (-Real.eulerMascheroniConstant) *
            (logQ2 (ZMod 5) (polyNorm Q₂ : ℝ) + logQ3 (ZMod 5) (polyNorm Q₂ : ℝ) - C)⁻¹ := by
  have hq4 : Nat.card (ZMod 5) % 4 = 1 := by rw [Nat.card_zmod]
  have hdeg : (primorialPoly (ZMod 5) 1).natDegree = 5 := by
    rw [natDegree_primorialPoly, Finset.Icc_self, Finset.sum_singleton, one_mul, piPoly_one,
      Nat.card_zmod]
  have hdiv : (monicDivisors (primorialPoly (ZMod 5) 1)).card = 32 := by
    rw [card_monicDivisors_primorialPoly, PiPoly_one, Nat.card_zmod]; norm_num
  obtain ⟨N₀, C, hC, homega⟩ := omega_results (ZMod 5) hq4
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hlo, hpos, hden, hhi⟩ := homega (max 1 N₀) (le_max_right 1 N₀)
  exact ⟨hdeg, hdiv, max 1 N₀, C, Q₁, Q₂, hC, le_max_left 1 N₀, hQ₁, hQ₂, hlo, hpos, hden, hhi⟩

end Witness

end Papers.arxiv_1804_09847
