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

public import Papers.arxiv_1804_09847.ModelLogMGFScale

/-!
# PNT Shell Pipeline and Shared Degree-Shell Helpers for $\mathcal{L}(r)$

This module proves the shared PNT degree-shell reduction pipeline `approx_shell_pipeline` and
degree-scaling lemmas bridging sums over monic irreducibles $P$ to centered `Icc (-m) m` sums
around $k = \lfloor \log_q r \rfloor$.

## Main declarations

* `Papers.arxiv_1804_09847.approx_shell_pipeline`: unified PNT shell reduction for both
  $\mathcal{L}(r)$ and $\mathcal{L}'(r)$.
* `Papers.arxiv_1804_09847.scale_ratio_one_le`, `Papers.arxiv_1804_09847.scale_ratio_lt_one`,
  `Papers.arxiv_1804_09847.scale_shift_div_eq`: degree-window ratio identities and bounds.

## Source correspondence

* Section 4 (`Proposition 4.2`, proof L1066–1151).

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

/-! ### PNT Shell Pipeline and Shared Degree-Shell Helpers -/

section ShellPipeline

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma pnt_shell_sum_error {r L : ℝ} {k m M₀ : ℕ}
    (hM0_km : M₀ + 1 ≤ k - m) (hm_le_k : m ≤ k)
    (hL2_km : L / 2 ≤ ((k - m : ℕ) : ℝ)) (hL_pos : 0 < L)
    (hl2_ge1 : 1 ≤ logQ2 Fq r) (hm_le_l2 : (m : ℝ) ≤ logQ2 Fq r)
    {phi : ℕ → ℝ} {A B_mid B₁ B₃ : ℝ} (hA : 0 ≤ A) (_hBmid : 0 ≤ B_mid)
    (hphi_mid : ∀ n ∈ Finset.Icc (k - m) (k + m), (Nat.card Fq : ℝ) ^ n * |phi n| ≤ A)
    (hphi_small : ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1),
      (Nat.card Fq : ℝ) ^ n / (n : ℝ) * |phi n| ≤ B₁)
    (hs_tail_dom : Summable (fun j : ℕ =>
      (Nat.card Fq : ℝ) ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) *
        |phi (j + (k + m + 1))|))
    (hphi_large : ∑' j : ℕ,
      (Nat.card Fq : ℝ) ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) *
        |phi (j + (k + m + 1))| ≤ B₃)
    (hmid_sum : ∑ n ∈ Finset.Icc (k - m) (k + m), (Nat.card Fq : ℝ) ^ n * |phi n| ≤ B_mid)
    (hs_phi : Summable (fun n : ℕ => (piPoly Fq n : ℝ) * phi n)) :
    |(∑' n : ℕ, (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0)) -
        ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ((Nat.card Fq : ℝ) ^ (k - l).toNat / (k : ℝ)) * phi (k - l).toNat| ≤
      B₁ + B₃ + 4 * (B_mid * logQ2 Fq r / L ^ 2) +
        12 * A * ((Nat.card Fq : ℝ) ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs_tail : Summable (fun n : ℕ => if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0) :=
    Summable.of_norm_bounded hs_phi.abs fun n => by
      rw [Real.norm_eq_abs]; split_ifs with h
      · exact le_rfl
      · simpa using abs_nonneg ((piPoly Fq n : ℝ) * phi n)
  have ht_shift : ∑' n : ℕ, (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0) =
      ∑' j : ℕ, (piPoly Fq (j + (M₀ + 1)) : ℝ) * phi (j + (M₀ + 1)) := by
    rw [← hs_tail.sum_add_tsum_nat_add (M₀ + 1)]
    have hz : ∑ n ∈ Finset.range (M₀ + 1),
        (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => ite_eq_right (not_lt_of_ge (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hn)))
    rw [hz, zero_add]; exact tsum_congr fun j => by rw [ite_eq_left (by omega)]
  have hs_sh := (summable_nat_add_iff (M₀ + 1)).mpr hs_phi
  have hs_hi := (summable_nat_add_iff (k + m + 1)).mpr hs_phi
  have hsplit_main :
      (∑' j : ℕ, (piPoly Fq (j + (M₀ + 1)) : ℝ) * phi (j + (M₀ + 1))) =
        (∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), (piPoly Fq n : ℝ) * phi n) +
        (∑ n ∈ Finset.Icc (k - m) (k + m), (piPoly Fq n : ℝ) * phi n) +
        (∑' j : ℕ, (piPoly Fq (j + (k + m + 1)) : ℝ) * phi (j + (k + m + 1))) := by
    rw [← hs_sh.sum_add_tsum_nat_add (k + m + 1 - (M₀ + 1))]
    have hsum_rng : (∑ j ∈ Finset.range (k + m + 1 - (M₀ + 1)),
          (piPoly Fq (j + (M₀ + 1)) : ℝ) * phi (j + (M₀ + 1))) =
        ∑ n ∈ Finset.Icc (M₀ + 1) (k + m), (piPoly Fq n : ℝ) * phi n :=
      Finset.sum_bij (fun j _ => j + (M₀ + 1))
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => Nat.add_right_cancel h)
        (fun n hn => ⟨n - (M₀ + 1), Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hn; omega), by have := Finset.mem_Icc.mp hn; omega⟩)
        (fun _ _ => rfl)
    have hdisj : Disjoint (Finset.Icc (M₀ + 1) (k - m - 1)) (Finset.Icc (k - m) (k + m)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega
    have hun : Finset.Icc (M₀ + 1) (k + m) =
        Finset.Icc (M₀ + 1) (k - m - 1) ∪ Finset.Icc (k - m) (k + m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hsh_eq : (∑' j : ℕ, (piPoly Fq (j + (k + m + 1 - (M₀ + 1)) + (M₀ + 1)) : ℝ) *
          phi (j + (k + m + 1 - (M₀ + 1)) + (M₀ + 1))) =
        ∑' j : ℕ, (piPoly Fq (j + (k + m + 1)) : ℝ) * phi (j + (k + m + 1)) :=
      tsum_congr fun j => by
        rw [show j + (k + m + 1 - (M₀ + 1)) + (M₀ + 1) = j + (k + m + 1) by omega]
    rw [hsum_rng, hun, Finset.sum_union hdisj, hsh_eq]
  have hmid_bij : ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((q ^ (k - l).toNat / (k : ℝ)) * phi (k - l).toNat) =
      ∑ n ∈ Finset.Icc (k - m) (k + m), (q ^ n / (k : ℝ)) * phi n :=
    Finset.sum_bij (fun l _ => (k - l).toNat)
      (fun l hl => Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega))
      (fun a ha b hb _ => by rw [Finset.mem_Icc] at ha hb; omega)
      (fun n hn => ⟨(k : ℤ) - (n : ℤ), Finset.mem_Icc.mpr (by
        rw [Finset.mem_Icc] at hn; omega), by rw [Finset.mem_Icc] at hn; omega⟩)
      (fun _ _ => rfl)
  have hT1 : |∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), (piPoly Fq n : ℝ) * phi n| ≤ B₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans
      hphi_small)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (piPoly_le_pow_div (by have := (Finset.mem_Icc.mp hn).1; omega)) (abs_nonneg _)
  have hT3 : |∑' j : ℕ, (piPoly Fq (j + (k + m + 1)) : ℝ) * phi (j + (k + m + 1))| ≤ B₃ := by
    have habs : |∑' j : ℕ, (piPoly Fq (j + (k + m + 1)) : ℝ) * phi (j + (k + m + 1))| ≤
        ∑' j : ℕ, |(piPoly Fq (j + (k + m + 1)) : ℝ) * phi (j + (k + m + 1))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_hi.norm
    refine habs.trans ((hs_hi.abs.tsum_le_tsum (fun j => ?_) hs_tail_dom).trans hphi_large)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (piPoly_le_pow_div (by omega)) (abs_nonneg _)
  have hcard : ((Finset.Icc (k - m) (k + m)).card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k - m) (k + m)).card ≤ 2 * m + 1)
  have hT2 : |(∑ n ∈ Finset.Icc (k - m) (k + m), (piPoly Fq n : ℝ) * phi n) -
        ∑ n ∈ Finset.Icc (k - m) (k + m), (q ^ n / (k : ℝ)) * phi n| ≤
      4 * (B_mid * logQ2 Fq r / L ^ 2) +
        12 * A * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit_term : ∀ n ∈ Finset.Icc (k - m) (k + m),
        |((piPoly Fq n : ℝ) * phi n - (q ^ n / (k : ℝ)) * phi n)| ≤
          2 * (q ^ (-(n : ℝ) / 2) * A / (n : ℝ)) +
            |q ^ n / (n : ℝ) - q ^ n / (k : ℝ)| * |phi n| := fun n hn => by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have h2_err : |(piPoly Fq n : ℝ) - q ^ n / (n : ℝ)| ≤
          2 * (q ^ ((n : ℝ) / 2) / (n : ℝ)) :=
        (abs_piPoly_sub_pow_div_le_sharp (F := Fq) hn1).trans
          (mul_le_mul_of_nonneg_right (zetaPolyAtTwo_le_two (F := Fq)) (by positivity))
      have hqneg : q ^ ((n : ℝ) / 2) * |phi n| ≤ q ^ (-(n : ℝ) / 2) * A := by
        have hpow : q ^ ((n : ℝ) / 2) = q ^ (-(n : ℝ) / 2) * q ^ n := by
          rw [← Real.rpow_natCast q n, ← Real.rpow_add hq0]; congr 1; ring
        rw [hpow, mul_assoc]; exact mul_le_mul_of_nonneg_left (hphi_mid n hn) (by positivity)
      have htri : |((piPoly Fq n : ℝ) * phi n - (q ^ n / (k : ℝ)) * phi n)| ≤
          |(piPoly Fq n : ℝ) - q ^ n / (n : ℝ)| * |phi n| +
            |q ^ n / (n : ℝ) - q ^ n / (k : ℝ)| * |phi n| := by
        rw [← sub_mul, abs_mul,
          show (piPoly Fq n : ℝ) - q ^ n / (k : ℝ) =
            ((piPoly Fq n : ℝ) - q ^ n / (n : ℝ)) + (q ^ n / (n : ℝ) - q ^ n / (k : ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)).trans_eq
          (add_mul _ _ _)
      refine htri.trans (add_le_add ?_ le_rfl)
      calc |(piPoly Fq n : ℝ) - q ^ n / (n : ℝ)| * |phi n|
          ≤ (2 * (q ^ ((n : ℝ) / 2) / (n : ℝ))) * |phi n| :=
            mul_le_mul_of_nonneg_right h2_err (abs_nonneg _)
        _ = 2 * ((q ^ ((n : ℝ) / 2) * |phi n|) / (n : ℝ)) := by ring
        _ ≤ 2 * (q ^ (-(n : ℝ) / 2) * A / (n : ℝ)) := by gcongr
    have hsum_err : ∑ n ∈ Finset.Icc (k - m) (k + m), (2 * (q ^ (-(n : ℝ) / 2) * A / (n : ℝ))) ≤
        12 * A * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L) := by
      have hterm_bd : ∀ n ∈ Finset.Icc (k - m) (k + m),
          2 * (q ^ (-(n : ℝ) / 2) * A / (n : ℝ)) ≤ 4 * A * (q ^ (-(1 / 4 : ℝ) * L) / L) :=
        fun n hn => by
          have hn_lo : L / 2 ≤ (n : ℝ) := hL2_km.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
          have hqpow : q ^ (-(n : ℝ) / 2) ≤ q ^ (-(1 / 4 : ℝ) * L) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          calc 2 * (q ^ (-(n : ℝ) / 2) * A / (n : ℝ))
              = (2 * A * q ^ (-(n : ℝ) / 2)) / (n : ℝ) := by ring
            _ ≤ (2 * A * q ^ (-(1 / 4 : ℝ) * L)) / (L / 2) :=
                div_le_div₀ (by positivity) (by gcongr) (by positivity) hn_lo
            _ = 4 * A * (q ^ (-(1 / 4 : ℝ) * L) / L) := by ring
      calc ∑ n ∈ Finset.Icc (k - m) (k + m), _
          ≤ ((Finset.Icc (k - m) (k + m)).card : ℝ) *
              (4 * A * (q ^ (-(1 / 4 : ℝ) * L) / L)) :=
            (Finset.sum_le_sum hterm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (3 * logQ2 Fq r) * (4 * A * (q ^ (-(1 / 4 : ℝ) * L) / L)) :=
            mul_le_mul (hcard.trans (by linarith)) le_rfl (by positivity) (by positivity)
        _ = 12 * A * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L) := by ring
    have hsum_kn : ∑ n ∈ Finset.Icc (k - m) (k + m),
        |q ^ n / (n : ℝ) - q ^ n / (k : ℝ)| * |phi n| ≤ 4 * (B_mid * logQ2 Fq r / L ^ 2) := by
      have hterm_kn : ∀ n ∈ Finset.Icc (k - m) (k + m),
          |q ^ n / (n : ℝ) - q ^ n / (k : ℝ)| * |phi n| ≤
            (4 * logQ2 Fq r / L ^ 2) * (q ^ n * |phi n|) := fun n hn => by
        have hn1 : (k - m : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
        have hn2 : n ≤ k + m := (Finset.mem_Icc.mp hn).2
        have hn_lo : L / 2 ≤ (n : ℝ) := hL2_km.trans (Nat.cast_le.mpr hn1)
        have hk_lo : L / 2 ≤ (k : ℝ) := hL2_km.trans (Nat.cast_le.mpr (Nat.sub_le k m))
        have hkn_le : |(k : ℝ) - (n : ℝ)| ≤ (m : ℝ) := by
          have h1 : (k : ℝ) - (m : ℝ) ≤ (n : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr hn1; rwa [Nat.cast_sub hm_le_k] at this
          have h2 : (n : ℝ) ≤ (k : ℝ) + (m : ℝ) := by exact_mod_cast hn2
          rw [abs_le]; constructor <;> linarith
        have heq : q ^ n / (n : ℝ) - q ^ n / (k : ℝ) =
            q ^ n * ((k : ℝ) - (n : ℝ)) / ((n : ℝ) * (k : ℝ)) := by
          field_simp [(by linarith : (n : ℝ) ≠ 0), hk_pos.ne']
        rw [heq, abs_div, abs_mul, abs_of_nonneg (by positivity),
          abs_of_pos (mul_pos (by linarith) hk_pos)]
        have hden : L ^ 2 / 4 ≤ (n : ℝ) * (k : ℝ) := by nlinarith
        calc (q ^ n * |(k : ℝ) - (n : ℝ)| / ((n : ℝ) * (k : ℝ))) * |phi n|
            = (|(k : ℝ) - (n : ℝ)| / ((n : ℝ) * (k : ℝ))) * (q ^ n * |phi n|) := by ring
          _ ≤ (logQ2 Fq r / (L ^ 2 / 4)) * (q ^ n * |phi n|) := by
              gcongr; exact hkn_le.trans hm_le_l2
          _ = (4 * logQ2 Fq r / L ^ 2) * (q ^ n * |phi n|) := by ring
      calc ∑ n ∈ Finset.Icc (k - m) (k + m), |q ^ n / (n : ℝ) - q ^ n / (k : ℝ)| * |phi n|
          ≤ (4 * logQ2 Fq r / L ^ 2) * ∑ n ∈ Finset.Icc (k - m) (k + m), (q ^ n * |phi n|) :=
            (Finset.sum_le_sum hterm_kn).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * logQ2 Fq r / L ^ 2) * B_mid := by gcongr
        _ = 4 * (B_mid * logQ2 Fq r / L ^ 2) := by ring
    calc |∑ n ∈ Finset.Icc (k - m) (k + m), ((piPoly Fq n : ℝ) * phi n - (q ^ n / (k : ℝ)) * phi n)|
        ≤ ∑ n ∈ Finset.Icc (k - m) (k + m), _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ n ∈ Finset.Icc (k - m) (k + m), (2 * (q ^ (-(n : ℝ) / 2) * A / (n : ℝ)))) +
            (∑ n ∈ Finset.Icc (k - m) (k + m), |q ^ n / (n : ℝ) - q ^ n / (k : ℝ)| * |phi n|) :=
          (Finset.sum_le_sum hsplit_term).trans_eq Finset.sum_add_distrib
      _ ≤ _ := by linarith
  have hcomb : (∑' n : ℕ, (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0)) -
        ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ((q ^ (k - l).toNat / (k : ℝ)) * phi (k - l).toNat) =
      (∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), (piPoly Fq n : ℝ) * phi n) +
        ((∑ n ∈ Finset.Icc (k - m) (k + m), (piPoly Fq n : ℝ) * phi n) -
          ∑ n ∈ Finset.Icc (k - m) (k + m), (q ^ n / (k : ℝ)) * phi n) +
        (∑' j : ℕ, (piPoly Fq (j + (k + m + 1)) : ℝ) * phi (j + (k + m + 1))) := by
    rw [ht_shift, hsplit_main, hmid_bij]; ring
  rw [hcomb]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  dsimp only [q] at hT2 ⊢
  linarith

/-- Unified degree-shell reduction pipeline comparing `∑' P, f_orig P` against the truncated
Mertens sum up to `degK Fq r` plus the centered PNT window over `Finset.Icc (-m) m`. -/
lemma approx_shell_pipeline {r c err_loc A B_mid B₁ B₃ : ℝ} (hs : ScaleProps Fq r)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hBmid : 0 ≤ B_mid)
    {f_orig : MonicIrred Fq → ℝ} {phi : ℕ → ℝ} (hs_orig : Summable f_orig)
    (approx : MonicIrred Fq → ℝ) (hphi_zero : ∀ n : ℕ, n ≤ degM0 Fq r → phi n = 0)
    (happrox_decomp : ∀ P : MonicIrred Fq,
      approx P =
        (if P.1.natDegree ≤ degK Fq r then -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) else 0) +
          phi P.1.natDegree -
          (if degM0 Fq r < P.1.natDegree ∧ P.1.natDegree ≤ degK Fq r then
            -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0))
    (hs_diff : Summable (fun P => f_orig P - approx P))
    (hloc : |∑' P : MonicIrred Fq, (f_orig P - approx P)| ≤ err_loc)
    (hphi_mid : ∀ n ∈ Finset.Icc (degK Fq r - degM Fq r) (degK Fq r + degM Fq r),
      (Nat.card Fq : ℝ) ^ n * |phi n| ≤ A)
    (hphi_small : ∑ n ∈ Finset.Icc (degM0 Fq r + 1) (degK Fq r - degM Fq r - 1),
      (Nat.card Fq : ℝ) ^ n / (n : ℝ) * |phi n| ≤ B₁)
    (hs_tail_dom : Summable (fun j : ℕ =>
      (Nat.card Fq : ℝ) ^ (j + (degK Fq r + degM Fq r + 1)) /
        ((j + (degK Fq r + degM Fq r + 1) : ℕ) : ℝ) * |phi (j + (degK Fq r + degM Fq r + 1))|))
    (hphi_large : ∑' j : ℕ,
      (Nat.card Fq : ℝ) ^ (j + (degK Fq r + degM Fq r + 1)) /
        ((j + (degK Fq r + degM Fq r + 1) : ℕ) : ℝ) * |phi (j + (degK Fq r + degM Fq r + 1))| ≤
      B₃)
    (hmid_sum : ∑ n ∈ Finset.Icc (degK Fq r - degM Fq r) (degK Fq r + degM Fq r),
      (Nat.card Fq : ℝ) ^ n * |phi n| ≤ B_mid) :
    |(∑' P : MonicIrred Fq, f_orig P) -
        (-c * ∑ P ∈ monicIrredUpTo Fq (degK Fq r), Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) +
          ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
            (((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat / (degK Fq r : ℝ)) *
              phi (degK Fq r - l).toNat))| ≤
      err_loc + 4 * c * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) +
        (B₁ + B₃ + 4 * (B_mid * logQ2 Fq r / (logQ Fq r) ^ 2) +
          12 * A * ((Nat.card Fq : ℝ) ^ (-(1 / 4 : ℝ) * logQ Fq r) * logQ2 Fq r /
            logQ Fq r)) := by
  set k := degK Fq r; set M₀ := degM0 Fq r; set m := degM Fq r
  have hs_approx : Summable approx := (hs_orig.sub hs_diff).congr fun P => by ring
  have hs_mert_k : Summable (fun P : MonicIrred Fq =>
      if P.1.natDegree ≤ k then -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) else 0) :=
    summable_of_ne_finset_zero (s := monicIrredUpTo Fq k) fun P hP =>
      ite_eq_right (by simpa [mem_monicIrredUpTo] using hP)
  have hs_quad_Mk : Summable (fun P : MonicIrred Fq =>
      if M₀ < P.1.natDegree ∧ P.1.natDegree ≤ k then
        -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := monicIrredUpTo Fq k) fun P hP =>
      ite_eq_right (fun ⟨_, h⟩ => hP ((mem_monicIrredUpTo k).mpr h))
  have hs_phi_P : Summable (fun P : MonicIrred Fq => phi P.1.natDegree) :=
    ((hs_approx.sub hs_mert_k).add hs_quad_Mk).congr fun P => by rw [happrox_decomp P]; ring
  obtain ⟨hs_phi_nat, htsum_phi_nat⟩ :=
    summable_and_tsum_nat_of_summable_monicIrred hs_phi_P.abs
  have htsum_approx_decomp : ∑' P : MonicIrred Fq, approx P =
      (-c * ∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) +
        (∑' n : ℕ, (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0)) -
        ∑ P ∈ monicIrredUpTo Fq k,
          (if M₀ < P.1.natDegree then
            -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0) := by
    rw [show approx = fun P =>
        (if P.1.natDegree ≤ k then -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) else 0) +
          phi P.1.natDegree -
          (if M₀ < P.1.natDegree ∧ P.1.natDegree ≤ k then
            -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0) from
        funext happrox_decomp, (hs_mert_k.add hs_phi_P).tsum_sub hs_quad_Mk,
      hs_mert_k.tsum_add hs_phi_P]
    have h1 : ∑' P : MonicIrred Fq,
        (if P.1.natDegree ≤ k then -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) else 0) =
        -c * ∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) := by
      rw [tsum_eq_sum (s := monicIrredUpTo Fq k) fun P hP =>
        ite_eq_right (by simpa [mem_monicIrredUpTo] using hP), Finset.mul_sum]
      exact Finset.sum_congr rfl fun P hP => by rw [ite_eq_left ((mem_monicIrredUpTo k).mp hP)]
    have h2 : ∑' P : MonicIrred Fq, phi P.1.natDegree =
        ∑' n : ℕ, (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0) := by
      rw [htsum_phi_nat]; refine tsum_congr fun n => ?_
      by_cases hM : M₀ < n
      · rw [ite_eq_left hM]
      · rw [ite_eq_right hM, hphi_zero n (not_lt.mp hM), mul_zero]
    have h3 : ∑' P : MonicIrred Fq,
        (if M₀ < P.1.natDegree ∧ P.1.natDegree ≤ k then
          -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0) =
        ∑ P ∈ monicIrredUpTo Fq k,
          (if M₀ < P.1.natDegree then
            -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0) := by
      rw [tsum_eq_sum (s := monicIrredUpTo Fq k) fun P hP =>
        ite_eq_right (fun ⟨_, h⟩ => hP ((mem_monicIrredUpTo k).mpr h))]
      exact Finset.sum_congr rfl fun P hP => by
        have hkP := (mem_monicIrredUpTo k).mp hP
        by_cases hM : M₀ < P.1.natDegree
        · rw [ite_eq_left ⟨hM, hkP⟩, ite_eq_left hM]
        · rw [ite_eq_right (fun h => hM h.1), ite_eq_right hM]
    rw [h1, h2, h3]
  have hquad_Mk : |∑ P ∈ monicIrredUpTo Fq k,
      (if M₀ < P.1.natDegree then
        -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0)| ≤
      4 * c * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) := by
    have habs : |∑ P ∈ monicIrredUpTo Fq k,
        (if M₀ < P.1.natDegree then
          -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0)| ≤
        c * ∑ P ∈ monicIrredUpTo Fq k,
          (if M₀ < P.1.natDegree then
            |-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - (polyNorm P.1 : ℝ)⁻¹| else 0) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
      split_ifs with hM
      · rw [show -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) =
            c * (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - (polyNorm P.1 : ℝ)⁻¹) by
            rw [div_eq_mul_inv]; ring, abs_mul, abs_of_nonneg hc]
      · simp
    exact (habs.trans (mul_le_mul_of_nonneg_left (sum_quad_Mk_le hs) hc)).trans_eq (by ring)
  have hpnt := pnt_shell_sum_error (Fq := Fq) (r := r) hs.hM0_km hs.hm_le_k hs.hL2_km
    (by linarith [hs.hL216]) (by linarith [hs.hl2_ge2]) hs.hm_le_l2 (phi := phi) hA hBmid
    hphi_mid hphi_small hs_tail_dom hphi_large hmid_sum hs_phi_nat
  have hcomb : (∑' P : MonicIrred Fq, f_orig P) -
        (-c * ∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) +
          ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (((Nat.card Fq : ℝ) ^ (k - l).toNat / (k : ℝ)) * phi (k - l).toNat)) =
      (∑' P : MonicIrred Fq, (f_orig P - approx P)) +
        ((∑' n : ℕ, (if M₀ < n then (piPoly Fq n : ℝ) * phi n else 0)) -
          ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (((Nat.card Fq : ℝ) ^ (k - l).toNat / (k : ℝ)) * phi (k - l).toNat)) -
        ∑ P ∈ monicIrredUpTo Fq k,
          (if M₀ < P.1.natDegree then
            -c * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - c / (polyNorm P.1 : ℝ) else 0) := by
    rw [hs_orig.tsum_sub hs_approx, htsum_approx_decomp]; ring
  rw [hcomb]
  refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

/-- For `n ≤ degK Fq r`, `1 ≤ r / (Nat.card Fq : ℝ) ^ n`. -/
lemma scale_ratio_one_le {r : ℝ} (hs : ScaleProps Fq r) {n : ℕ}
    (hn : n ≤ degK Fq r) : 1 ≤ r / (Nat.card Fq : ℝ) ^ n := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [card_fq_ge_two (Fq := Fq)]
  rw [one_le_div (by positivity), hs.hr_eq]
  exact (pow_le_pow_right₀ (by linarith [card_fq_ge_two (Fq := Fq)]) hn).trans
    (le_mul_of_one_le_left (by positivity) hs.ht1)

/-- For `degK Fq r < n`, `r / (Nat.card Fq : ℝ) ^ n < 1`. -/
lemma scale_ratio_lt_one {r : ℝ} (hs : ScaleProps Fq r) {n : ℕ}
    (hn : degK Fq r < n) : r / (Nat.card Fq : ℝ) ^ n < 1 := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [card_fq_ge_two (Fq := Fq)]
  rw [div_lt_one (by positivity), hs.hr_eq]
  calc fracLogQ Fq r * (Nat.card Fq : ℝ) ^ degK Fq r
      < (Nat.card Fq : ℝ) * (Nat.card Fq : ℝ) ^ degK Fq r := by gcongr; exact hs.htq
    _ = (Nat.card Fq : ℝ) ^ (degK Fq r + 1) := by rw [pow_succ']
    _ ≤ (Nat.card Fq : ℝ) ^ n := pow_le_pow_right₀ (by linarith [card_fq_ge_two (Fq := Fq)]) hn

/-- Degree shift identity `r / q ^ (degK Fq r - l).toNat = fracLogQ Fq r * q ^ l` inside
`Finset.Icc (-degM Fq r) (degM Fq r)`. -/
lemma scale_shift_div_eq {r : ℝ} (hs : ScaleProps Fq r) {l : ℤ}
    (hl : l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ)) :
    degM0 Fq r < (degK Fq r - l).toNat ∧
      r / (Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat = fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [card_fq_ge_two (Fq := Fq)]
  have hm := hs.hm_le_k; have hM := hs.hM0_km
  rw [Finset.mem_Icc] at hl
  have hk_l : ((degK Fq r - l).toNat : ℤ) = (degK Fq r : ℤ) - l := by omega
  have hq_kl : (Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat =
      (Nat.card Fq : ℝ) ^ degK Fq r * (Nat.card Fq : ℝ) ^ (-l) := by
    rw [← zpow_natCast, hk_l, sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast]
  refine ⟨by omega, ?_⟩
  rw [hq_kl]; nth_rw 1 [hs.hr_eq]; rw [zpow_neg]
  field_simp [hq0.ne', (by positivity : (Nat.card Fq : ℝ) ^ degK Fq r ≠ 0),
    (by positivity : (Nat.card Fq : ℝ) ^ l ≠ 0)]

/-- Upper bound `q ^ (degK Fq r - degM Fq r - 1) ≤ 2 * q * r / logQ Fq r`. -/
lemma scale_q_pow_km_le {r : ℝ} (hs : ScaleProps Fq r) :
    (Nat.card Fq : ℝ) ^ (degK Fq r - degM Fq r - 1) ≤
      2 * (Nat.card Fq : ℝ) * r / logQ Fq r := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := by linarith
  have hExp2 := (error_terms_to_L_sq hs).2.1
  have hL_pos : 0 < logQ Fq r := by linarith [hs.hL216]
  have h1 : q ^ (degK Fq r - degM Fq r - 1) * q ^ degM Fq r ≤ q ^ degK Fq r := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by have := hs.hm_le_k; omega)
  have h2 : q ^ (degK Fq r - degM Fq r - 1) ≤ q ^ degK Fq r * (q ^ degM Fq r)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h1
  calc q ^ (degK Fq r - degM Fq r - 1) ≤ q ^ degK Fq r * (q * (logQ Fq r / 2)⁻¹) :=
        h2.trans (mul_le_mul_of_nonneg_left hExp2 (by positivity))
    _ ≤ r * (q * (logQ Fq r / 2)⁻¹) := by
        gcongr; nth_rw 2 [hs.hr_eq]; exact le_mul_of_one_le_left (by positivity) hs.ht1
    _ = 2 * q * r / logQ Fq r := by ring

/-- Tail shell bounds for `(q ^ (degK Fq r + degM Fq r + 1))⁻¹` and `r / q ^ degK Fq r`. -/
lemma scale_q_pow_kmp1_inv_le {r : ℝ} (hs : ScaleProps Fq r) :
    ((Nat.card Fq : ℝ) ^ (degK Fq r + degM Fq r + 1))⁻¹ ≤
        ((Nat.card Fq : ℝ) ^ degK Fq r)⁻¹ * ((Nat.card Fq : ℝ) ^ degM Fq r)⁻¹ ∧
      r / (Nat.card Fq : ℝ) ^ degK Fq r ≤ (Nat.card Fq : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := card_fq_ge_two
  refine ⟨?_, ?_⟩
  · rw [pow_add, pow_add, pow_one, mul_inv, mul_inv]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  · nth_rw 1 [hs.hr_eq]; rw [mul_div_cancel_right₀ _ (by positivity)]; exact hs.htq.le

/-- Centered window bound `∑ n ∈ Finset.Icc (k - m) (k + m), q ^ (-|k - n|) ≤ 4`. -/
lemma sum_Icc_zpow_neg_abs_le {r : ℝ} (hs : ScaleProps Fq r) :
    ∑ n ∈ Finset.Icc (degK Fq r - degM Fq r) (degK Fq r + degM Fq r),
      (Nat.card Fq : ℝ) ^ (-(|(degK Fq r : ℤ) - (n : ℤ)|)) ≤ 4 := by
  have hbij : ∑ n ∈ Finset.Icc (degK Fq r - degM Fq r) (degK Fq r + degM Fq r),
        (Nat.card Fq : ℝ) ^ (-(|(degK Fq r : ℤ) - (n : ℤ)|)) =
      ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ), (Nat.card Fq : ℝ) ^ (-|l|) :=
    Finset.sum_bij (fun n _ => (degK Fq r : ℤ) - (n : ℤ))
      (fun n hn => Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega))
      (fun _ _ _ _ h => by omega)
      (fun l hl => ⟨(degK Fq r - l).toNat,
        Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; have := hs.hm_le_k; omega),
        by rw [Finset.mem_Icc] at hl; have := hs.hm_le_k; omega⟩)
      (fun _ _ => rfl)
  rw [hbij]; exact sum_zpow_neg_abs_Icc_le card_fq_ge_two (degM Fq r)

end ShellPipeline

end Papers.arxiv_1804_09847
