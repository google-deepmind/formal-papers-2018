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

public import Papers.arxiv_1804_09847.ModelLogMGFExpansionShell

/-!
# Asymptotic Expansions of the Model Log-MGF and Its Derivative (Core)

This module proves the asymptotic expansions (`Eq. (4.6)` and `Eq. (4.8)` of
`Proposition 4.2`) for the upper-tail model log-MGF `curlyLReal` ($\mathcal{L}(r)$)
and its first derivative `curlyLRealDeriv1` ($\mathcal{L}'(r)$).

## Main declarations

* `Papers.arxiv_1804_09847.curlyLReal_asymp`,
  `Papers.arxiv_1804_09847.curlyLRealDeriv1_asymp`: `Proposition 4.2`
  (`Eq. (4.6)` and `Eq. (4.8)`).

## Source correspondence

* Section 4 (`Proposition 4.2`, `Eq. (4.6)`, `Eq. (4.8)`, L949–966,
  proof L1066–1151).

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

private lemma log_card_fq_pos' {Fq : Type*} [Field Fq] [Finite Fq] :
    0 < Real.log (Nat.card Fq) :=
  Real.log_pos (by linarith only [card_fq_ge_two (Fq := Fq)])

private lemma one_le_cosh' (x : ℝ) : 1 ≤ Real.cosh x := by
  linarith only [one_add_half_sq_le_cosh x, sq_nonneg x]

/-! ### Proof of `Proposition 4.2` (`Eq. (4.6)` and `Eq. (4.8)`) -/

section MainAsymp

private noncomputable def curlyLRealApprox (Fq : Type*) [Field Fq] (r : ℝ)
    (P : MonicIrred Fq) : ℝ :=
  if P.1.natDegree ≤ degM0 Fq r then -r * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)
  else if P.1.natDegree ≤ degK Fq r then modelF (r / (polyNorm P.1 : ℝ)) + r / (polyNorm P.1 : ℝ)
  else modelF (r / (polyNorm P.1 : ℝ))

private noncomputable def curlyLRealPhi (Fq : Type*) (r : ℝ) (n : ℕ) : ℝ :=
  if degM0 Fq r < n then modelF (r / (Nat.card Fq : ℝ) ^ n) else 0

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma curlyLReal_approx_loc {r : ℝ} (hs : ScaleProps Fq r) :
    Summable (fun P : MonicIrred Fq => Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P) ∧
      |∑' P : MonicIrred Fq, (Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P)| ≤
        30 * r ^ ((2 : ℝ) / 3) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set M₀ := degM0 Fq r
  have hr_pos : 0 < r := hs.hr0
  have hr1 : 1 ≤ r := by linarith only [hs.hr8]
  have happrox_eq : ∀ P : MonicIrred Fq,
      Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P =
        if P.1.natDegree ≤ M₀ then
          Real.log (EPReal Fq r P) - (-r * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))
        else Real.log (EPReal Fq r P) - Real.log (Real.cosh (r / (polyNorm P.1 : ℝ))) := fun P => by
    dsimp only [curlyLRealApprox]; split_ifs with h1 h2
    · rfl
    · rw [modelF_of_one_le (by rw [polyNorm_monicIrred_eq_pow]; exact scale_ratio_one_le hs h2),
        sub_add_cancel]
    · rw [modelF_of_lt_one (by
        rw [polyNorm_monicIrred_eq_pow]; exact scale_ratio_lt_one hs (lt_of_not_ge h2))]
  have hlocal_bd : ∀ P : MonicIrred Fq,
      |Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P| ≤
        (if P.1.natDegree ≤ M₀ then 3 else 12 * (r / (polyNorm P.1 : ℝ) ^ 2)) := fun P => by
    rw [happrox_eq]; split_ifs with h1
    · exact abs_log_EPReal_sub_of_le_rpow hs.hr8
        ((scale_degree_iff hr1 P).mpr (degM0_def Fq r ▸ h1))
    · exact abs_log_EPReal_sub_log_cosh_of_gt_rpow hs.hr8
        (lt_of_not_ge (mt (scale_degree_iff hr1 P).mp (degM0_def Fq r ▸ h1)))
  have hs2_sq := tsum_split_monicIrredUpTo (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)) M₀
  obtain ⟨hs_dom, hsplit_dom⟩ := tsum_monicIrred_ite_split (Fq := Fq) M₀
    (f := fun _ => (3 : ℝ)) (g := fun P => 12 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 2)
    ((hs2_sq.mul_left (12 * r)).congr fun P => by split_ifs <;> ring)
  have hs_dom' : Summable (fun P : MonicIrred Fq =>
      if P.1.natDegree ≤ M₀ then (3 : ℝ) else 12 * (r / (polyNorm P.1 : ℝ) ^ 2)) :=
    hs_dom.congr fun P => by split_ifs <;> ring
  have hs_diff : Summable (fun P : MonicIrred Fq =>
      Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P) :=
    Summable.of_norm_bounded hs_dom' fun P => by rw [Real.norm_eq_abs]; exact hlocal_bd P
  refine ⟨hs_diff, ?_⟩
  have hs_rhs : (∑' P : MonicIrred Fq,
      if P.1.natDegree ≤ M₀ then (3 : ℝ) else 12 * (r / (polyNorm P.1 : ℝ) ^ 2)) =
      (∑ P ∈ monicIrredUpTo Fq M₀, (3 : ℝ)) +
        ∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then 12 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) := by
    rw [show (fun P : MonicIrred Fq =>
        if P.1.natDegree ≤ M₀ then (3 : ℝ) else 12 * (r / (polyNorm P.1 : ℝ) ^ 2)) =
      fun P => if P.1.natDegree ≤ M₀ then (3 : ℝ) else 12 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 2
      from funext fun P => by split_ifs <;> ring]
    exact hsplit_dom
  have habs : |∑' P : MonicIrred Fq, (Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P)| ≤
      (∑ P ∈ monicIrredUpTo Fq M₀, (3 : ℝ)) +
        ∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then 12 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) := by
    have ht0 : |∑' P : MonicIrred Fq, (Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P)| ≤
        ∑' P : MonicIrred Fq, |Real.log (EPReal Fq r P) - curlyLRealApprox Fq r P| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
    exact ht0.trans ((hs_diff.abs.tsum_le_tsum hlocal_bd hs_dom').trans hs_rhs.le)
  have h1_le : ∑ P ∈ monicIrredUpTo Fq M₀, (3 : ℝ) ≤ 6 * r ^ ((2 : ℝ) / 3) := by
    have hc := card_monicIrredUpTo_le (Fq := Fq) M₀
    calc ∑ P ∈ monicIrredUpTo Fq M₀, (3 : ℝ)
        = ((monicIrredUpTo Fq M₀).card : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (q ^ M₀)) * 3 := by gcongr
      _ ≤ (2 * r ^ ((2 : ℝ) / 3)) * 3 := by gcongr; exact hs.hqM_le
      _ = 6 * r ^ ((2 : ℝ) / 3) := by ring
  have h2_le : ∑' P : MonicIrred Fq,
      (if M₀ < P.1.natDegree then 12 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) ≤
      24 * r ^ ((2 : ℝ) / 3) := by
    rw [show (fun P : MonicIrred Fq =>
        if M₀ < P.1.natDegree then 12 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) =
      fun P => 12 * r * (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) from
      funext fun P => by split_ifs <;> ring, tsum_mul_left]
    have hq_r : q * r ^ ((1 : ℝ) / 3) ≤ r ^ ((2 : ℝ) / 3) :=
      (mul_le_mul_of_nonneg_right hs.hr13_q (by positivity)).trans_eq
        (by rw [← Real.rpow_add hr_pos]; norm_num)
    have hr13 : r * r ^ (-((2 : ℝ) / 3)) = r ^ ((1 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr_pos]; norm_num
    calc 12 * r * ∑' P : MonicIrred Fq,
            (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0)
        ≤ 12 * r * (2 * (q ^ M₀)⁻¹) := mul_le_mul_of_nonneg_left
            (tsum_monicIrred_tail_pow_inv_sq_le M₀) (by positivity)
      _ ≤ 12 * r * (2 * (q * r ^ (-((2 : ℝ) / 3)))) := by gcongr; exact hs.hqM_inv
      _ = 24 * (q * (r * r ^ (-((2 : ℝ) / 3)))) := by ring
      _ = 24 * (q * r ^ ((1 : ℝ) / 3)) := by rw [hr13]
      _ ≤ 24 * r ^ ((2 : ℝ) / 3) := by gcongr
  exact (habs.trans (add_le_add h1_le h2_le)).trans_eq (by ring)

private lemma curlyLReal_phi_bounds {r : ℝ} (hs : ScaleProps Fq r) :
    (∀ n ∈ Finset.Icc (degK Fq r - degM Fq r) (degK Fq r + degM Fq r),
        (Nat.card Fq : ℝ) ^ n * |curlyLRealPhi Fq r n| ≤ r) ∧
      (∑ n ∈ Finset.Icc (degM0 Fq r + 1) (degK Fq r - degM Fq r - 1),
        (Nat.card Fq : ℝ) ^ n / (n : ℝ) * |curlyLRealPhi Fq r n| ≤
          8 * (Nat.card Fq : ℝ) * (r / (logQ Fq r) ^ 2)) ∧
      Summable (fun j : ℕ =>
        (Nat.card Fq : ℝ) ^ (j + (degK Fq r + degM Fq r + 1)) /
          ((j + (degK Fq r + degM Fq r + 1) : ℕ) : ℝ) *
          |curlyLRealPhi Fq r (j + (degK Fq r + degM Fq r + 1))|) ∧
      (∑' j : ℕ,
        (Nat.card Fq : ℝ) ^ (j + (degK Fq r + degM Fq r + 1)) /
          ((j + (degK Fq r + degM Fq r + 1) : ℕ) : ℝ) *
          |curlyLRealPhi Fq r (j + (degK Fq r + degM Fq r + 1))| ≤
        4 * (Nat.card Fq : ℝ) * (r / (logQ Fq r) ^ 2)) ∧
      (∑ n ∈ Finset.Icc (degK Fq r - degM Fq r) (degK Fq r + degM Fq r),
        (Nat.card Fq : ℝ) ^ n * |curlyLRealPhi Fq r n| ≤ 4 * (Nat.card Fq : ℝ) * r) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set L : ℝ := logQ Fq r
  set t : ℝ := fracLogQ Fq r
  set k := degK Fq r; set M₀ := degM0 Fq r; set m := degM Fq r
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := by linarith only [hq2]
  have hL_pos : 0 < L := by linarith only [hs.hL216]
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq2])
  have hr_pos : 0 < r := hs.hr0
  have ht_pos : 0 < fracLogQ Fq r := by linarith only [hs.ht1]
  obtain ⟨_, hExp2, _, _, _⟩ := error_terms_to_L_sq hs
  have hphi_mid : ∀ n ∈ Finset.Icc (k - m) (k + m), q ^ n * |curlyLRealPhi Fq r n| ≤ r := by
    intro n hn
    dsimp only [curlyLRealPhi]; rw [ite_eq_left (lt_of_lt_of_le hs.hM0_km (Finset.mem_Icc.mp hn).1)]
    rcases le_or_gt n k with hnk | hnk
    · calc q ^ n * |modelF (r / q ^ n)| ≤ q ^ k * 1 :=
          mul_le_mul (pow_le_pow_right₀ (by linarith only [hq2]) hnk)
            (abs_modelF_le_one (by positivity)) (abs_nonneg _) (by positivity)
        _ ≤ r := by rw [mul_one, hs.hr_eq]; exact le_mul_of_one_le_left (by positivity) hs.ht1
    · have hu_lt := scale_ratio_lt_one hs hnk
      rw [modelF_of_lt_one hu_lt, abs_of_nonneg (Real.log_nonneg (one_le_cosh' _))]
      calc q ^ n * Real.log (Real.cosh (r / q ^ n)) ≤ q ^ n * ((r / q ^ n) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (log_cosh_le_half_sq _) (by positivity)
        _ = (r / 2) * (r / q ^ n) := by field_simp [(by positivity : q ^ n ≠ 0)]
        _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hu_lt.le (by positivity)
        _ ≤ r := by linarith only [hr_pos]
  have hmid_sum : ∑ n ∈ Finset.Icc (k - m) (k + m), q ^ n * |curlyLRealPhi Fq r n| ≤ 4 * q * r := by
    have hterm : ∀ n ∈ Finset.Icc (k - m) (k + m),
        q ^ n * |curlyLRealPhi Fq r n| ≤ q * r * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := fun n hn => by
      dsimp only [curlyLRealPhi]
      rw [ite_eq_left (lt_of_lt_of_le hs.hM0_km (Finset.mem_Icc.mp hn).1)]
      rcases le_or_gt n k with hnk | hnk
      · have habs : -(|(k : ℤ) - (n : ℤ)|) = -((k - n : ℕ) : ℤ) := by
          rw [abs_of_nonneg (by omega)]; congr 1; omega
        have h1 : q ^ n * 1 = r * (t⁻¹ * q ^ (-(|(k : ℤ) - (n : ℤ)|))) := by
          rw [habs, zpow_neg, zpow_natCast, hs.hr_eq]
          dsimp only [q, t, k]
          rw [show (Nat.card Fq : ℝ) ^ degK Fq r =
              (Nat.card Fq : ℝ) ^ (degK Fq r - n) * (Nat.card Fq : ℝ) ^ n by
            rw [← pow_add, Nat.sub_add_cancel hnk]]
          field_simp [ht_pos.ne', (by positivity : (Nat.card Fq : ℝ) ^ (degK Fq r - n) ≠ 0)]
        have hinv_q : t⁻¹ ≤ q := (inv_le_one_of_one_le₀ hs.ht1).trans (by linarith only [hq2])
        calc q ^ n * |modelF (r / q ^ n)| ≤ q ^ n * 1 :=
              mul_le_mul_of_nonneg_left (abs_modelF_le_one (by positivity)) (by positivity)
          _ = r * (t⁻¹ * q ^ (-(|(k : ℤ) - (n : ℤ)|))) := h1
          _ ≤ r * (q * q ^ (-(|(k : ℤ) - (n : ℤ)|))) := by gcongr
          _ = q * r * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := by ring
      · have hu_lt := scale_ratio_lt_one hs hnk
        rw [modelF_of_lt_one hu_lt, abs_of_nonneg (Real.log_nonneg (one_le_cosh' _))]
        have habs : -(|(k : ℤ) - (n : ℤ)|) = -((n - k : ℕ) : ℤ) := by
          rw [abs_of_neg (by omega)]; congr 1; omega
        have halg : q ^ n * ((r / q ^ n) ^ 2 / 2) =
            r * (t / 2) * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := by
          rw [habs, zpow_neg, zpow_natCast, hs.hr_eq]
          dsimp only [q, t, k]
          rw [show (Nat.card Fq : ℝ) ^ n =
              (Nat.card Fq : ℝ) ^ degK Fq r * (Nat.card Fq : ℝ) ^ (n - degK Fq r) by
            rw [← pow_add, Nat.add_sub_cancel' hnk.le]]
          field_simp [(by positivity : (Nat.card Fq : ℝ) ^ degK Fq r ≠ 0),
            (by positivity : (Nat.card Fq : ℝ) ^ (n - degK Fq r) ≠ 0)]
        have ht2q : t / 2 ≤ q := by linarith only [hs.htq]
        calc q ^ n * Real.log (Real.cosh (r / q ^ n)) ≤ q ^ n * ((r / q ^ n) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (log_cosh_le_half_sq _) (by positivity)
          _ = r * (t / 2) * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := halg
          _ ≤ r * q * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := by gcongr
          _ = q * r * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := by ring
    calc ∑ n ∈ Finset.Icc (k - m) (k + m), q ^ n * |curlyLRealPhi Fq r n|
        ≤ (q * r) * ∑ n ∈ Finset.Icc (k - m) (k + m), q ^ (-(|(k : ℤ) - (n : ℤ)|)) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (q * r) * 4 := mul_le_mul_of_nonneg_left (sum_Icc_zpow_neg_abs_le hs) (by positivity)
      _ = 4 * q * r := by ring
  have hphi_small : ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1),
      q ^ n / (n : ℝ) * |curlyLRealPhi Fq r n| ≤ 8 * q * (r / L ^ 2) := by
    have hterm : ∀ n ∈ Finset.Icc (M₀ + 1) (k - m - 1),
        q ^ n / (n : ℝ) * |curlyLRealPhi Fq r n| ≤ (2 / L) * q ^ n := fun n hn => by
      have hn_lo : L / 2 ≤ (n : ℝ) := hs.hL2_M0.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      dsimp only [curlyLRealPhi]; rw [ite_eq_left (by have := (Finset.mem_Icc.mp hn).1; omega)]
      exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hn_lo)
        (abs_modelF_le_one (by positivity)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsub : Finset.Icc (M₀ + 1) (k - m - 1) ⊆ Finset.Icc 1 (k - m - 1) := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩
    have hsum_q : ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n ≤ 2 * q ^ (k - m - 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_pow_Icc_le_two_mul_pow hq2 (k - m - 1))
    calc ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n / (n : ℝ) * |curlyLRealPhi Fq r n|
        ≤ (2 / L) * ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / L) * (2 * q ^ (k - m - 1)) := by gcongr
      _ ≤ (2 / L) * (2 * (2 * q * r / L)) := by gcongr; exact scale_q_pow_km_le hs
      _ = 8 * q * (r / L ^ 2) := by ring
  have hgeom_dom : Summable (fun j : ℕ => ((r ^ 2 / L) * (q ^ (k + m + 1))⁻¹) * (q⁻¹) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
  have htail_bd : ∀ j : ℕ,
      q ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) *
        |curlyLRealPhi Fq r (j + (k + m + 1))| ≤
      ((r ^ 2 / L) * (q ^ (k + m + 1))⁻¹) * (q⁻¹) ^ j := fun j => by
    have hM_lt : M₀ < j + (k + m + 1) := by have := hs.hM0_km; have := hs.hm_le_k; omega
    have hj_lo : L ≤ ((j + (k + m + 1) : ℕ) : ℝ) := by
      have : (k + 1 : ℝ) ≤ ((j + (k + m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega :
        k + 1 ≤ j + (k + m + 1))
      linarith only [hs.hL_lt_k1, this]
    have hlt_one := scale_ratio_lt_one hs (by omega : k < j + (k + m + 1))
    dsimp only [curlyLRealPhi]; rw [ite_eq_left hM_lt, modelF_of_lt_one hlt_one,
      abs_of_nonneg (Real.log_nonneg (one_le_cosh' _))]
    have hlc := log_cosh_le_half_sq (r / q ^ (j + (k + m + 1)))
    have hpow_ne : q ^ (j + (k + m + 1)) ≠ 0 := by positivity
    calc q ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) *
          Real.log (Real.cosh (r / q ^ (j + (k + m + 1))))
        ≤ q ^ (j + (k + m + 1)) / L * ((r / q ^ (j + (k + m + 1))) ^ 2 / 2) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) hL_pos hj_lo) hlc
            (Real.log_nonneg (one_le_cosh' _)) (by positivity)
      _ = (1 / 2) * ((r ^ 2 / L) * (q ^ (j + (k + m + 1)))⁻¹) := by
          rw [div_pow]; field_simp [hL_pos.ne', hpow_ne]
      _ ≤ ((r ^ 2 / L) * (q ^ (j + (k + m + 1)))⁻¹) :=
          mul_le_of_le_one_left (by positivity) (by norm_num)
      _ = ((r ^ 2 / L) * (q ^ (k + m + 1))⁻¹) * (q⁻¹) ^ j := by
          rw [add_comm j (k + m + 1), pow_add, mul_inv, inv_pow]; ring
  have hs_tail_dom := Summable.of_nonneg_of_le (fun _ => by positivity) htail_bd hgeom_dom
  have hphi_large : ∑' j : ℕ,
      q ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) *
        |curlyLRealPhi Fq r (j + (k + m + 1))| ≤
      4 * q * (r / L ^ 2) := by
    obtain ⟨_, hr_div_qk⟩ := scale_q_pow_kmp1_inv_le hs
    have hqkm_eq : (q ^ (k + m + 1))⁻¹ = q⁻¹ * ((q ^ k)⁻¹ * (q ^ m)⁻¹) := by
      rw [pow_add, pow_add, pow_one]; field_simp [hq0.ne', (by positivity : q ^ k ≠ 0),
        (by positivity : q ^ m ≠ 0)]
    calc ∑' j : ℕ, _ ≤ ((r ^ 2 / L) * (q ^ (k + m + 1))⁻¹) * ∑' j : ℕ, (q⁻¹) ^ j :=
          (hs_tail_dom.tsum_le_tsum htail_bd hgeom_dom).trans_eq tsum_mul_left
      _ ≤ ((r ^ 2 / L) * (q⁻¹ * ((q ^ k)⁻¹ * (q ^ m)⁻¹))) * 2 := by
          rw [hqkm_eq]
          exact mul_le_mul_of_nonneg_left (geom_tsum_le_two hq2) (by positivity)
      _ ≤ ((r ^ 2 / L) * (q⁻¹ * ((q ^ k)⁻¹ * (q * (L / 2)⁻¹)))) * 2 := by gcongr
      _ = 4 * (r / q ^ k) * (r / L ^ 2) := by
          field_simp [hq0.ne', hL_pos.ne', (by positivity : q ^ k ≠ 0)]
          ring
      _ ≤ 4 * q * (r / L ^ 2) := by gcongr
  exact ⟨hphi_mid, hphi_small, hs_tail_dom, hphi_large, hmid_sum⟩

private lemma curlyLReal_approx_tail {r : ℝ} (hs : ScaleProps Fq r) :
    |curlyLReal Fq r -
        (-r * ∑ P ∈ monicIrredUpTo Fq (degK Fq r), Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) +
          r * ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
            (modelF (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) /
              (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l)) / (degK Fq r : ℝ))| ≤
      (34 * (9 / Real.log (Nat.card Fq : ℝ)) ^ 3 + 12 * (12 / Real.log (Nat.card Fq : ℝ)) ^ 3 +
        28 * (Nat.card Fq : ℝ)) * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith only [card_fq_ge_two (Fq := Fq)]
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := log_card_fq_pos'
  have hL_pos : 0 < logQ Fq r := by linarith only [hs.hL216]
  have hr_pos : 0 < r := hs.hr0
  obtain ⟨_, _, hExp23, _, hExp1_mul⟩ := error_terms_to_L_sq hs
  obtain ⟨hs_diff, hloc⟩ := curlyLReal_approx_loc hs
  obtain ⟨hphi_mid, hphi_small, hs_tail_dom, hphi_large, hmid_sum⟩ := curlyLReal_phi_bounds hs
  have happrox_decomp : ∀ P : MonicIrred Fq,
      curlyLRealApprox Fq r P =
        (if P.1.natDegree ≤ degK Fq r then -r * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) else 0) +
          curlyLRealPhi Fq r P.1.natDegree -
          (if degM0 Fq r < P.1.natDegree ∧ P.1.natDegree ≤ degK Fq r then
            -r * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - r / (polyNorm P.1 : ℝ) else 0) := fun P => by
    dsimp only [curlyLRealApprox, curlyLRealPhi]; rw [polyNorm_monicIrred_eq_pow]
    rcases le_or_gt P.1.natDegree (degM0 Fq r) with hM | hM
    · have hk : P.1.natDegree ≤ degK Fq r := hM.trans (by have := hs.hM0_km; omega)
      rw [ite_eq_left hM, ite_eq_left hk, ite_eq_right (not_lt_of_ge hM),
        ite_eq_right (fun h => not_lt_of_ge hM h.1)]; ring
    · rcases le_or_gt P.1.natDegree (degK Fq r) with hk | hk
      · rw [ite_eq_right (not_le_of_gt hM), ite_eq_left hk, ite_eq_left hk, ite_eq_left hM,
          ite_eq_left ⟨hM, hk⟩]; ring
      · rw [ite_eq_right (not_le_of_gt hM), ite_eq_right (not_le_of_gt hk),
          ite_eq_right (not_le_of_gt hk), ite_eq_left hM,
          ite_eq_right (fun h => not_le_of_gt hk h.2)]; ring
  have hpipe := approx_shell_pipeline hs hr_pos.le hr_pos.le (by positivity)
    (summable_log_EPReal (Fq := Fq) r) (curlyLRealApprox Fq r)
    (fun n hn => by dsimp only [curlyLRealPhi]; exact ite_eq_right (not_lt.mpr hn))
    happrox_decomp hs_diff hloc hphi_mid hphi_small hs_tail_dom hphi_large hmid_sum
  have hmid_eq : ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
        (((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat / (degK Fq r : ℝ)) *
          curlyLRealPhi Fq r (degK Fq r - l).toNat) =
      r * ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
        (modelF (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) /
          (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l)) / (degK Fq r : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hM_lt, hr_div⟩ := scale_shift_div_eq hs hl
    have hqk_pos : (0 : ℝ) < (Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat := by positivity
    have ht_pos : 0 < fracLogQ Fq r := by linarith only [hs.ht1]
    have hql_pos : 0 < (Nat.card Fq : ℝ) ^ l := by positivity
    dsimp only [curlyLRealPhi]; rw [ite_eq_left hM_lt, hr_div]
    calc (Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat / (degK Fq r : ℝ) *
          modelF (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l)
        = ((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat *
            (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l)) *
          (modelF (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) /
            (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l)) / (degK Fq r : ℝ) := by
          field_simp [ht_pos.ne', hql_pos.ne']
      _ = r * ((modelF (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) /
            (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l)) / (degK Fq r : ℝ)) := by
          rw [← hr_div, mul_div_cancel₀ _ hqk_pos.ne']; ring
  rw [← curlyLReal_def, hmid_eq] at hpipe
  have hrL_le : r / (logQ Fq r) ^ 2 ≤ r * logQ2 Fq r / (logQ Fq r) ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hr_pos.le (by linarith only [hs.hl2_ge2]))
      (sq_nonneg _)
  have h1_r : 4 * r * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) ≤ 4 * r ^ ((2 : ℝ) / 3) := by
    have hpow : r * r ^ (-((2 : ℝ) / 3)) = r ^ ((1 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr_pos]; norm_num
    calc 4 * r * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3))
        = 4 * ((Nat.card Fq : ℝ) * (r * r ^ (-((2 : ℝ) / 3)))) := by ring
      _ ≤ 4 * (r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)) := by rw [hpow]; gcongr; exact hs.hr13_q
      _ = 4 * r ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hr_pos]; norm_num
  have h2_e : 12 * r * ((Nat.card Fq : ℝ) ^ (-(1 / 4 : ℝ) * logQ Fq r) *
        logQ2 Fq r / logQ Fq r) ≤
      12 * (12 / Real.log (Nat.card Fq : ℝ)) ^ 3 * (r * logQ2 Fq r / (logQ Fq r) ^ 2) :=
    (mul_le_mul_of_nonneg_left hExp1_mul (by positivity)).trans_eq (by ring)
  have hq_rL : 8 * (Nat.card Fq : ℝ) * (r / (logQ Fq r) ^ 2) +
        4 * (Nat.card Fq : ℝ) * (r / (logQ Fq r) ^ 2) ≤
      12 * (Nat.card Fq : ℝ) * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hrL_le (by positivity : 0 ≤ 12 * (Nat.card Fq : ℝ))
    linarith only [this]
  have h34 : 34 * r ^ ((2 : ℝ) / 3) ≤
      34 * (r * (logQ2 Fq r / (logQ Fq r) ^ 2) * (9 / Real.log (Nat.card Fq : ℝ)) ^ 3) :=
    mul_le_mul_of_nonneg_left hExp23 (by norm_num)
  have hhead : 30 * r ^ ((2 : ℝ) / 3) + 4 * r * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) ≤
      34 * r ^ ((2 : ℝ) / 3) := by linarith only [h1_r]
  have htail_sum :
      8 * (Nat.card Fq : ℝ) * (r / (logQ Fq r) ^ 2) +
        4 * (Nat.card Fq : ℝ) * (r / (logQ Fq r) ^ 2) +
        4 * ((4 * (Nat.card Fq : ℝ) * r) * logQ2 Fq r / (logQ Fq r) ^ 2) +
        12 * r * ((Nat.card Fq : ℝ) ^ (-(1 / 4 : ℝ) * logQ Fq r) *
          logQ2 Fq r / logQ Fq r) ≤
      (28 * (Nat.card Fq : ℝ) + 12 * (12 / Real.log (Nat.card Fq : ℝ)) ^ 3) *
        (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
    have hmid_4 : 4 * ((4 * (Nat.card Fq : ℝ) * r) * logQ2 Fq r / (logQ Fq r) ^ 2) =
        16 * (Nat.card Fq : ℝ) * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by ring
    linarith only [hq_rL, hmid_4, h2_e]
  refine hpipe.trans ?_
  calc _ ≤ 34 * r ^ ((2 : ℝ) / 3) +
          (28 * (Nat.card Fq : ℝ) + 12 * (12 / Real.log (Nat.card Fq : ℝ)) ^ 3) *
            (r * logQ2 Fq r / (logQ Fq r) ^ 2) := add_le_add hhead htail_sum
    _ ≤ 34 * (r * (logQ2 Fq r / (logQ Fq r) ^ 2) * (9 / Real.log (Nat.card Fq : ℝ)) ^ 3) +
          (28 * (Nat.card Fq : ℝ) + 12 * (12 / Real.log (Nat.card Fq : ℝ)) ^ 3) *
            (r * logQ2 Fq r / (logQ Fq r) ^ 2) := add_le_add h34 le_rfl
    _ = _ := by ring

private lemma curlyLRealDeriv1_approx_tail {r : ℝ} (hs : ScaleProps Fq r) :
    |curlyLRealDeriv1 Fq r -
        ((-∑ P ∈ monicIrredUpTo Fq (degK Fq r), Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) +
          ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
            modelFDeriv (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) / (degK Fq r : ℝ))| ≤
      ((12 * (Nat.card Fq : ℝ) ^ 2 + 178) * (9 / Real.log (Nat.card Fq : ℝ)) ^ 3 +
        12 * (12 / Real.log (Nat.card Fq : ℝ)) ^ 3 + 4 * (Nat.card Fq : ℝ) ^ 2 +
        24 * (Nat.card Fq : ℝ) + 16) * (logQ2 Fq r / (logQ Fq r) ^ 2) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set L : ℝ := logQ Fq r
  set t : ℝ := fracLogQ Fq r
  set k := degK Fq r; set M₀ := degM0 Fq r; set m := degM Fq r
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hL_pos : 0 < L := by linarith [hs.hL216]
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hr_pos : 0 < r := hs.hr0
  obtain ⟨_, hExp2, _, hExp13, hExp1_mul⟩ := error_terms_to_L_sq hs
  let approxD : MonicIrred Fq → ℝ := fun P =>
    if P.1.natDegree ≤ M₀ then -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)
    else if P.1.natDegree ≤ k then
      (polyNorm P.1 : ℝ)⁻¹ * modelFDeriv (r / (polyNorm P.1 : ℝ)) + (polyNorm P.1 : ℝ)⁻¹
    else (polyNorm P.1 : ℝ)⁻¹ * modelFDeriv (r / (polyNorm P.1 : ℝ))
  let phi_D : ℕ → ℝ := fun n => if M₀ < n then (q ^ n)⁻¹ * modelFDeriv (r / q ^ n) else 0
  have happrox_eq : ∀ P : MonicIrred Fq,
      logEPRealDeriv1 Fq r P - approxD P =
        if P.1.natDegree ≤ M₀ then
          logEPRealDeriv1 Fq r P - (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))
        else logEPRealDeriv1 Fq r P - (polyNorm P.1 : ℝ)⁻¹ * Real.tanh (r / (polyNorm P.1 : ℝ)) :=
    fun P => by
      dsimp only [approxD]; split_ifs with h1 h2
      · rfl
      · rw [modelFDeriv_of_one_le (by
          rw [polyNorm_monicIrred_eq_pow]; exact scale_ratio_one_le hs h2)]; ring
      · rw [modelFDeriv_of_lt_one (by
          rw [polyNorm_monicIrred_eq_pow]; exact scale_ratio_lt_one hs (lt_of_not_ge h2))]
  have hlocal_bd : ∀ P : MonicIrred Fq,
      |logEPRealDeriv1 Fq r P - approxD P| ≤
        (if P.1.natDegree ≤ M₀ then
          6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))
        else 6 * ((polyNorm P.1 : ℝ)⁻¹ ^ 2 + r / (polyNorm P.1 : ℝ) ^ 3)) := fun P => by
    rw [happrox_eq]; split_ifs with h1
    · have h1b := abs_logEPRealDeriv1_sub_of_le_rpow hs.hr8
        ((scale_degree_iff (by linarith [hs.hr8]) P).mpr (degM0_def Fq r ▸ h1))
      have hlog := (abs_log_one_sub_inv_le P).2
      have hexp := (Real.exp_pos (-r ^ ((1 : ℝ) / 3))).le
      nlinarith
    · exact abs_logEPRealDeriv1_sub_tanh_of_gt_rpow hs.hr8
        (lt_of_not_ge (mt (scale_degree_iff (by linarith [hs.hr8]) P).mp (degM0_def Fq r ▸ h1)))
  have hs2_sq := tsum_split_monicIrredUpTo (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)) M₀
  have hs2_cb : Summable (fun P : MonicIrred Fq =>
      if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun P => by
      split_ifs
      · have h := inv_polyNorm_pos_and_le_half P; nlinarith [h.1, h.2]
      · exact le_rfl) hs2_sq
  obtain ⟨hs_dom, hsplit_dom⟩ := tsum_monicIrred_ite_split (Fq := Fq) M₀
    (f := fun P => 6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3)))
    (g := fun P => 6 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 + 6 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 3)
    (((hs2_sq.mul_left 6).add (hs2_cb.mul_left (6 * r))).congr fun P => by split_ifs <;> ring)
  have hs_dom' : Summable (fun P : MonicIrred Fq =>
      if P.1.natDegree ≤ M₀ then 6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))
      else 6 * ((polyNorm P.1 : ℝ)⁻¹ ^ 2 + r / (polyNorm P.1 : ℝ) ^ 3)) :=
    hs_dom.congr fun P => by split_ifs <;> ring
  have hs_diff : Summable (fun P : MonicIrred Fq => logEPRealDeriv1 Fq r P - approxD P) :=
    Summable.of_norm_bounded hs_dom' fun P => by rw [Real.norm_eq_abs]; exact hlocal_bd P
  have hcb_tail : ∑' P : MonicIrred Fq,
      (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0) ≤ 2 * (q ^ M₀)⁻¹ ^ 2 := by
    have hpt : ∀ P : MonicIrred Fq,
        (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0) ≤
        (q ^ M₀)⁻¹ * (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) := fun P => by
      split_ifs with hM
      · have hpinv : (polyNorm P.1 : ℝ)⁻¹ ≤ (q ^ M₀)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [polyNorm_monicIrred_eq_pow]; exact pow_le_pow_right₀ (by linarith) hM.le
        calc (polyNorm P.1 : ℝ)⁻¹ ^ 3 = (polyNorm P.1 : ℝ)⁻¹ * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
          _ ≤ (q ^ M₀)⁻¹ * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by gcongr
      · positivity
    calc ∑' P : MonicIrred Fq, _ ≤ (q ^ M₀)⁻¹ * ∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) :=
          (hs2_cb.tsum_le_tsum hpt (hs2_sq.mul_left _)).trans_eq tsum_mul_left
      _ ≤ (q ^ M₀)⁻¹ * (2 * (q ^ M₀)⁻¹) :=
          mul_le_mul_of_nonneg_left (tsum_monicIrred_tail_pow_inv_sq_le M₀) (by positivity)
      _ = 2 * (q ^ M₀)⁻¹ ^ 2 := by ring
  have hloc : |∑' P : MonicIrred Fq, (logEPRealDeriv1 Fq r P - approxD P)| ≤
      (12 * q ^ 2 + 174) * r ^ (-((1 : ℝ) / 3)) := by
    have hs_split2 : ∑' P : MonicIrred Fq,
        (if M₀ < P.1.natDegree then
          6 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 + 6 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0) =
        6 * (∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0)) +
        6 * r * (∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0)) := by
      rw [show (fun P : MonicIrred Fq => if M₀ < P.1.natDegree then
            6 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 + 6 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0) =
          fun P => 6 * (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) +
            6 * r * (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0) from
          funext fun P => by split_ifs <;> ring,
        (hs2_sq.mul_left 6).tsum_add (hs2_cb.mul_left (6 * r)), tsum_mul_left, tsum_mul_left]
    have hs_rhs : (∑' P : MonicIrred Fq,
        if P.1.natDegree ≤ M₀ then 6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))
        else 6 * ((polyNorm P.1 : ℝ)⁻¹ ^ 2 + r / (polyNorm P.1 : ℝ) ^ 3)) =
        (∑ P ∈ monicIrredUpTo Fq M₀,
          6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))) +
        6 * (∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0)) +
        6 * r * (∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0)) := by
      rw [show (fun P : MonicIrred Fq =>
          if P.1.natDegree ≤ M₀ then 6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))
          else 6 * ((polyNorm P.1 : ℝ)⁻¹ ^ 2 + r / (polyNorm P.1 : ℝ) ^ 3)) =
        fun P =>
          if P.1.natDegree ≤ M₀ then 6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))
          else 6 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 + 6 * r * (polyNorm P.1 : ℝ)⁻¹ ^ 3
        from funext fun P => by split_ifs <;> ring, hsplit_dom, hs_split2]
      ring
    have habs : |∑' P : MonicIrred Fq, (logEPRealDeriv1 Fq r P - approxD P)| ≤
        (∑ P ∈ monicIrredUpTo Fq M₀, 6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3))) +
        6 * (∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0)) +
        6 * r * (∑' P : MonicIrred Fq,
          (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0)) := by
      have ht0 : |∑' P : MonicIrred Fq, (logEPRealDeriv1 Fq r P - approxD P)| ≤
          ∑' P : MonicIrred Fq, |logEPRealDeriv1 Fq r P - approxD P| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
      exact ht0.trans ((hs_diff.abs.tsum_le_tsum hlocal_bd hs_dom').trans hs_rhs.le)
    have h1_le : ∑ P ∈ monicIrredUpTo Fq M₀,
        6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3)) ≤ 162 * r ^ (-((1 : ℝ) / 3)) := by
      have hexp_le : Real.exp (-r ^ ((1 : ℝ) / 3)) ≤ 27 * r⁻¹ := by
        have hcube := cube_div_27_le_exp (by positivity : 0 ≤ r ^ ((1 : ℝ) / 3))
        rw [show (r ^ ((1 : ℝ) / 3)) ^ 3 = r by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr_pos.le]; norm_num] at hcube
        rw [Real.exp_neg]
        exact (inv_anti₀ (by positivity) hcube).trans_eq (by rw [inv_div]; ring)
      have hterm_le : ∀ P ∈ monicIrredUpTo Fq M₀,
          6 * (polyNorm P.1 : ℝ)⁻¹ * Real.exp (-r ^ ((1 : ℝ) / 3)) ≤ 81 * r⁻¹ := fun P _ =>
        (mul_le_mul (mul_le_mul_of_nonneg_left (inv_polyNorm_pos_and_le_half P).2 (by norm_num))
          hexp_le (by positivity) (by positivity)).trans_eq (by ring)
      have hc := (card_monicIrredUpTo_le (Fq := Fq) M₀).trans
        (mul_le_mul_of_nonneg_left hs.hqM_le zero_le_two)
      have hprod : r ^ ((2 : ℝ) / 3) * r⁻¹ = r ^ (-((1 : ℝ) / 3)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; norm_num
      calc ∑ P ∈ monicIrredUpTo Fq M₀, _
          ≤ ((monicIrredUpTo Fq M₀).card : ℝ) * (81 * r⁻¹) :=
            (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (2 * r ^ ((2 : ℝ) / 3)) * (81 * r⁻¹) := by gcongr
        _ = 162 * r ^ (-((1 : ℝ) / 3)) := by rw [← hprod]; ring
    have h2_le : 6 * (∑' P : MonicIrred Fq,
        (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0)) ≤
        12 * r ^ (-((1 : ℝ) / 3)) := by
      have hqr : q * r ^ (-((2 : ℝ) / 3)) ≤ r ^ (-((1 : ℝ) / 3)) :=
        (mul_le_mul_of_nonneg_right hs.hr13_q (by positivity)).trans_eq
          (by rw [← Real.rpow_add hr_pos]; norm_num)
      calc 6 * ∑' P : MonicIrred Fq, _ ≤ 6 * (2 * (q ^ M₀)⁻¹) :=
            mul_le_mul_of_nonneg_left (tsum_monicIrred_tail_pow_inv_sq_le M₀) (by norm_num)
        _ ≤ 6 * (2 * (q * r ^ (-((2 : ℝ) / 3)))) := by gcongr; exact hs.hqM_inv
        _ ≤ 12 * r ^ (-((1 : ℝ) / 3)) := by linarith
    have h3_le : 6 * r * (∑' P : MonicIrred Fq,
        (if M₀ < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 3 else 0)) ≤
        12 * q ^ 2 * r ^ (-((1 : ℝ) / 3)) := by
      have hsq_r : (q * r ^ (-((2 : ℝ) / 3))) ^ 2 = q ^ 2 * r ^ (-((4 : ℝ) / 3)) := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ (-((2 : ℝ) / 3))) 2, ← Real.rpow_mul hr_pos.le]
        norm_num
      have hr43 : r * r ^ (-((4 : ℝ) / 3)) = r ^ (-((1 : ℝ) / 3)) := by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr_pos]; norm_num
      calc 6 * r * ∑' P : MonicIrred Fq, _ ≤ 6 * r * (2 * (q ^ M₀)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hcb_tail (by positivity)
        _ ≤ 6 * r * (2 * (q * r ^ (-((2 : ℝ) / 3))) ^ 2) := by gcongr; exact hs.hqM_inv
        _ = 12 * q ^ 2 * r ^ (-((1 : ℝ) / 3)) := by rw [hsq_r, ← hr43]; ring
    linarith
  have happrox_decomp : ∀ P : MonicIrred Fq,
      approxD P = (if P.1.natDegree ≤ k then -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) else 0) +
        phi_D P.1.natDegree -
        (if M₀ < P.1.natDegree ∧ P.1.natDegree ≤ k then
          -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - 1 / (polyNorm P.1 : ℝ) else 0) := fun P => by
    dsimp only [approxD, phi_D]; rw [polyNorm_monicIrred_eq_pow, one_div]
    rcases le_or_gt P.1.natDegree M₀ with hM | hM
    · have hk : P.1.natDegree ≤ k := hM.trans (by have := hs.hM0_km; omega)
      rw [ite_eq_left hM, ite_eq_left hk, ite_eq_right (not_lt_of_ge hM),
        ite_eq_right (fun h => not_lt_of_ge hM h.1)]; ring
    · rcases le_or_gt P.1.natDegree k with hk | hk
      · rw [ite_eq_right (not_le_of_gt hM), ite_eq_left hk, ite_eq_left hk, ite_eq_left hM,
          ite_eq_left ⟨hM, hk⟩]; ring
      · rw [ite_eq_right (not_le_of_gt hM), ite_eq_right (not_le_of_gt hk),
          ite_eq_right (not_le_of_gt hk), ite_eq_left hM,
          ite_eq_right (fun h => not_le_of_gt hk h.2)]; ring
  have hphi_mid : ∀ n ∈ Finset.Icc (k - m) (k + m), q ^ n * |phi_D n| ≤ 1 := fun n hn => by
    dsimp only [phi_D]
    rw [ite_eq_left (lt_of_lt_of_le hs.hM0_km (Finset.mem_Icc.mp hn).1), abs_mul,
      abs_of_pos (by positivity : 0 < (q ^ n)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact abs_modelFDeriv_le_one (by positivity)
  have hmid_sum : ∑ n ∈ Finset.Icc (k - m) (k + m), q ^ n * |phi_D n| ≤ 4 * q := by
    have hterm : ∀ n ∈ Finset.Icc (k - m) (k + m),
        q ^ n * |phi_D n| ≤ q * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := fun n hn => by
      dsimp only [phi_D]
      rw [ite_eq_left (lt_of_lt_of_le hs.hM0_km (Finset.mem_Icc.mp hn).1), abs_mul,
        abs_of_pos (by positivity : 0 < (q ^ n)⁻¹), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
      rcases le_or_gt n k with hnk | hnk
      · have habs : -(|(k : ℤ) - (n : ℤ)|) = -((k - n : ℕ) : ℤ) := by
          rw [abs_of_nonneg (by omega)]; congr 1; omega
        have hqkn : 1 / (r / q ^ n) ≤ q * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := by
          rw [habs, zpow_neg, zpow_natCast, hs.hr_eq,
            show q ^ k = q ^ (k - n) * q ^ n by rw [← pow_add, Nat.sub_add_cancel hnk]]
          have hinv : t⁻¹ ≤ q := (inv_le_one_of_one_le₀ hs.ht1).trans (by linarith)
          calc 1 / (t * (q ^ (k - n) * q ^ n) / q ^ n) = t⁻¹ * (q ^ (k - n))⁻¹ := by
                field_simp [(by positivity : q ^ n ≠ 0), (by positivity : q ^ (k - n) ≠ 0)]
            _ ≤ q * (q ^ (k - n))⁻¹ := by gcongr
        exact (abs_modelFDeriv_le_inv (scale_ratio_one_le hs hnk)).trans hqkn
      · have hu_lt := scale_ratio_lt_one hs hnk
        rw [modelFDeriv_of_lt_one hu_lt, abs_of_nonneg (tanh_nonneg_of_nonneg (by positivity))]
        have habs : -(|(k : ℤ) - (n : ℤ)|) = -((n - k : ℕ) : ℤ) := by
          rw [abs_of_neg (by omega)]; congr 1; omega
        calc Real.tanh (r / q ^ n) ≤ r / q ^ n := tanh_le_self (by positivity)
          _ = t * (q ^ (n - k))⁻¹ := by
              rw [hs.hr_eq, show q ^ n = q ^ k * q ^ (n - k) by
                rw [← pow_add, Nat.add_sub_cancel' hnk.le]]
              field_simp [(by positivity : q ^ k ≠ 0), (by positivity : q ^ (n - k) ≠ 0)]; ring
          _ ≤ q * q ^ (-(|(k : ℤ) - (n : ℤ)|)) := by
              rw [habs, zpow_neg, zpow_natCast]; gcongr; exact hs.htq.le
    calc ∑ n ∈ Finset.Icc (k - m) (k + m), q ^ n * |phi_D n|
        ≤ q * ∑ n ∈ Finset.Icc (k - m) (k + m), q ^ (-(|(k : ℤ) - (n : ℤ)|)) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ q * 4 := mul_le_mul_of_nonneg_left (sum_Icc_zpow_neg_abs_le hs) hq0.le
      _ = 4 * q := by ring
  have hphi_small : ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n / (n : ℝ) * |phi_D n| ≤
      8 * q / L ^ 2 := by
    have hterm : ∀ n ∈ Finset.Icc (M₀ + 1) (k - m - 1),
        q ^ n / (n : ℝ) * |phi_D n| ≤ (2 / L) * (q ^ n / r) := fun n hn => by
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnk : n ≤ k := by have := (Finset.mem_Icc.mp hn).2; have := hs.hm_le_k; omega
      have hn_lo : L / 2 ≤ (n : ℝ) := hs.hL2_M0.trans (Nat.cast_le.mpr hn1)
      dsimp only [phi_D]
      rw [ite_eq_left (by omega), abs_mul, abs_of_pos (by positivity : 0 < (q ^ n)⁻¹)]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc q ^ n / (n : ℝ) * ((q ^ n)⁻¹ * |modelFDeriv (r / q ^ n)|)
          = (1 / (n : ℝ)) * |modelFDeriv (r / q ^ n)| := by
            field_simp [hn_ne, (by positivity : q ^ n ≠ 0)]
        _ ≤ (1 / (L / 2)) * (1 / (r / q ^ n)) :=
            mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) hn_lo)
              (abs_modelFDeriv_le_inv (scale_ratio_one_le hs hnk)) (abs_nonneg _) (by positivity)
        _ = (2 / L) * (q ^ n / r) := by
            field_simp [hL_pos.ne', hr_pos.ne', (by positivity : q ^ n ≠ 0)]
    have hsub : Finset.Icc (M₀ + 1) (k - m - 1) ⊆ Finset.Icc 1 (k - m - 1) := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩
    have hsum_q : ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n ≤ 2 * q ^ (k - m - 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_pow_Icc_le_two_mul_pow hq2 (k - m - 1))
    calc ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n / (n : ℝ) * |phi_D n|
        ≤ (2 / (L * r)) * ∑ n ∈ Finset.Icc (M₀ + 1) (k - m - 1), q ^ n :=
          (Finset.sum_le_sum hterm).trans_eq (by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
      _ ≤ (2 / (L * r)) * (2 * q ^ (k - m - 1)) := by gcongr
      _ ≤ (2 / (L * r)) * (2 * (2 * q * r / L)) := by gcongr; exact scale_q_pow_km_le hs
      _ = 8 * q / L ^ 2 := by field_simp [hL_pos.ne', hr_pos.ne']; ring
  have hgeom_dom : Summable (fun j : ℕ => ((r / L) * (q ^ (k + m + 1))⁻¹) * (q⁻¹) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
  have htail_bd : ∀ j : ℕ,
      q ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) * |phi_D (j + (k + m + 1))| ≤
      ((r / L) * (q ^ (k + m + 1))⁻¹) * (q⁻¹) ^ j := fun j => by
    have hM_lt : M₀ < j + (k + m + 1) := by have := hs.hM0_km; have := hs.hm_le_k; omega
    have hj_lo : L ≤ ((j + (k + m + 1) : ℕ) : ℝ) := by
      have : (k + 1 : ℝ) ≤ ((j + (k + m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega :
        k + 1 ≤ j + (k + m + 1))
      linarith [hs.hL_lt_k1]
    have hlt_one := scale_ratio_lt_one hs (by omega : k < j + (k + m + 1))
    dsimp only [phi_D]
    rw [ite_eq_left hM_lt, abs_mul, abs_of_pos (by positivity : 0 < (q ^ (j + (k + m + 1)))⁻¹),
      modelFDeriv_of_lt_one hlt_one, abs_of_nonneg (tanh_nonneg_of_nonneg (by positivity))]
    have hpow_ne : q ^ (j + (k + m + 1)) ≠ 0 := by positivity
    calc q ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) *
          ((q ^ (j + (k + m + 1)))⁻¹ * Real.tanh (r / q ^ (j + (k + m + 1))))
        = (1 / ((j + (k + m + 1) : ℕ) : ℝ)) * Real.tanh (r / q ^ (j + (k + m + 1))) := by
          field_simp [hpow_ne]
      _ ≤ (1 / L) * (r / q ^ (j + (k + m + 1))) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one hL_pos hj_lo)
            (tanh_le_self (by positivity)) (tanh_nonneg_of_nonneg (by positivity)) (by positivity)
      _ = ((r / L) * (q ^ (k + m + 1))⁻¹) * (q⁻¹) ^ j := by
          rw [add_comm j (k + m + 1), pow_add, inv_pow]
          field_simp [hL_pos.ne', (by positivity : q ^ (k + m + 1) ≠ 0),
            (by positivity : q ≠ 0)]
  have hs_tail_dom := Summable.of_nonneg_of_le (fun _ => by positivity) htail_bd hgeom_dom
  have hphi_large : ∑' j : ℕ,
      q ^ (j + (k + m + 1)) / ((j + (k + m + 1) : ℕ) : ℝ) * |phi_D (j + (k + m + 1))| ≤
      4 * q ^ 2 / L ^ 2 := by
    obtain ⟨hqkm_inv, hr_div_qk⟩ := scale_q_pow_kmp1_inv_le hs
    calc ∑' j : ℕ, _ ≤ ((r / L) * (q ^ (k + m + 1))⁻¹) * ∑' j : ℕ, (q⁻¹) ^ j :=
          (hs_tail_dom.tsum_le_tsum htail_bd hgeom_dom).trans_eq tsum_mul_left
      _ ≤ ((r / L) * ((q ^ k)⁻¹ * (q ^ m)⁻¹)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqkm_inv (by positivity))
            (geom_tsum_le_two hq2) (tsum_nonneg fun _ => by positivity) (by positivity)
      _ ≤ ((r / L) * ((q ^ k)⁻¹ * (q * (L / 2)⁻¹))) * 2 := by gcongr
      _ = 4 * (r / q ^ k) * q / L ^ 2 := by
          field_simp [hL_pos.ne', (by positivity : q ^ k ≠ 0)]; ring
      _ ≤ 4 * q * q / L ^ 2 := by gcongr
      _ = 4 * q ^ 2 / L ^ 2 := by ring
  have hpipe := approx_shell_pipeline hs zero_le_one zero_le_one (by positivity)
    (summable_logEPRealDeriv1 (Fq := Fq) r) approxD
    (fun n hn => by dsimp only [phi_D]; exact ite_eq_right (not_lt.mpr hn))
    (fun P => by simpa [neg_one_mul] using happrox_decomp P)
    hs_diff hloc hphi_mid hphi_small hs_tail_dom hphi_large hmid_sum
  have hmid_eq : ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
        (((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat / (degK Fq r : ℝ)) *
          phi_D (degK Fq r - l).toNat) =
      ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ),
        modelFDeriv (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) / (degK Fq r : ℝ) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hM_lt, hr_div⟩ := scale_shift_div_eq hs hl
    have hqk_ne : (Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat ≠ 0 := by positivity
    dsimp only [phi_D, M₀, q]; rw [ite_eq_left hM_lt, hr_div]
    calc (Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat / (degK Fq r : ℝ) *
          (((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat)⁻¹ *
            modelFDeriv (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l))
        = ((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat *
            ((Nat.card Fq : ℝ) ^ (degK Fq r - l).toNat)⁻¹) *
          (modelFDeriv (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) / (degK Fq r : ℝ)) := by ring
      _ = modelFDeriv (fracLogQ Fq r * (Nat.card Fq : ℝ) ^ l) / (degK Fq r : ℝ) := by
          rw [mul_inv_cancel₀ hqk_ne, one_mul]
  rw [← curlyLRealDeriv1_def, neg_one_mul, hmid_eq] at hpipe
  have hL_le : 1 / L ^ 2 ≤ logQ2 Fq r / L ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [hs.hl2_ge2]) (sq_nonneg L)
  have hq23_le : 4 * 1 * q * r ^ (-((2 : ℝ) / 3)) ≤ 4 * r ^ (-((1 : ℝ) / 3)) := by
    have hpow : r ^ ((1 : ℝ) / 3) * r ^ (-((2 : ℝ) / 3)) = r ^ (-((1 : ℝ) / 3)) := by
      rw [← Real.rpow_add hr_pos]; norm_num
    calc 4 * 1 * q * r ^ (-((2 : ℝ) / 3))
        = 4 * (q * r ^ (-((2 : ℝ) / 3))) := by ring
      _ ≤ 4 * (r ^ ((1 : ℝ) / 3) * r ^ (-((2 : ℝ) / 3))) := by gcongr; exact hs.hr13_q
      _ = 4 * r ^ (-((1 : ℝ) / 3)) := by rw [hpow]
  have h1 : 8 * q / L ^ 2 ≤ 8 * q * (logQ2 Fq r / L ^ 2) :=
    (mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ 8 * q)).trans_eq' (by ring)
  have h2 : 4 * q ^ 2 / L ^ 2 ≤ 4 * q ^ 2 * (logQ2 Fq r / L ^ 2) :=
    (mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ 4 * q ^ 2)).trans_eq' (by ring)
  have h3 := mul_le_mul_of_nonneg_left hExp13 (by positivity : 0 ≤ 12 * q ^ 2 + 178)
  have h4 : 12 * 1 * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L) ≤
      12 * (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) := by
    calc 12 * 1 * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L)
        = 12 * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L) := by ring
      _ ≤ 12 * ((12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2)) :=
          mul_le_mul_of_nonneg_left hExp1_mul (by norm_num)
      _ = 12 * (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) := by ring
  refine hpipe.trans ?_
  calc (12 * q ^ 2 + 174) * r ^ (-((1 : ℝ) / 3)) + 4 * 1 * q * r ^ (-((2 : ℝ) / 3)) +
        (8 * q / L ^ 2 + 4 * q ^ 2 / L ^ 2 + 4 * (4 * q * logQ2 Fq r / L ^ 2) +
          12 * 1 * (q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L))
      ≤ (12 * q ^ 2 + 174) * r ^ (-((1 : ℝ) / 3)) + 4 * r ^ (-((1 : ℝ) / 3)) +
          (8 * q * (logQ2 Fq r / L ^ 2) + 4 * q ^ 2 * (logQ2 Fq r / L ^ 2) +
            4 * (4 * q * logQ2 Fq r / L ^ 2) +
            12 * (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2)) := by
          gcongr
    _ = (12 * q ^ 2 + 178) * r ^ (-((1 : ℝ) / 3)) +
          (4 * q ^ 2 + 24 * q) * (logQ2 Fq r / L ^ 2) +
          12 * (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) := by ring
    _ ≤ (12 * q ^ 2 + 178) * (logQ2 Fq r / L ^ 2 * (9 / Real.log q) ^ 3) +
          (4 * q ^ 2 + 24 * q) * (logQ2 Fq r / L ^ 2) +
          12 * (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) := by gcongr
    _ ≤ ((12 * q ^ 2 + 178) * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 +
          4 * q ^ 2 + 24 * q + 16) * (logQ2 Fq r / L ^ 2) := by
          have hnn : 0 ≤ 16 * (logQ2 Fq r / L ^ 2) :=
            mul_nonneg (by norm_num) (div_nonneg (by linarith [hs.hl2_ge2]) (sq_nonneg L))
          linarith only [hnn]

end MainAsymp

section MainTheorems

/-- **`Proposition 4.2` (`Eq. (4.6)`)**:
asymptotic expansion of `\mathcal{L}(r)` for large `r > 0`. -/
theorem curlyLReal_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |curlyLReal Fq r - (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
          (r / logQ Fq r) * G1 Fq (fracLogQ Fq r))| ≤
        C * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hK1 : 1 ≤ asympExp Fq := one_le_asympExp Fq
  let C_m : ℝ := 34 * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 + 40 * q + 43
  refine ⟨q ^ asympExp Fq, C_m,
    (pow_one q).symm.trans_le (pow_le_pow_right₀ (by linarith) hK1),
    by positivity, fun {r} hr => ?_⟩
  have hs := mkScaleProps (Fq := Fq) hr
  set L : ℝ := logQ Fq r; set t : ℝ := fracLogQ Fq r; set k := degK Fq r; set m := degM Fq r
  have hmert := mertens_shifted_to_logQ hs
  have hg1_bd := G1_G2_series_bounds (Fq := Fq) hs.ht1 hs.htq m
  have hseries := one_sub_k_inv_series_to_G hs hg1_bd.1 hg1_bd.2.1
  have htail := curlyLReal_approx_tail hs
  have hG1_eq : r * (Real.log L + Real.eulerMascheroniConstant) + (r / L) * G1 Fq t =
      r * (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - logQ Fq t) / L) +
        r * ((∑' l : ℤ, modelF (t * q ^ l) / (t * q ^ l)) / L) := by
    rw [G1_def, ← logQ_def]; ring
  have h1_le : r / L ^ 2 ≤ r * logQ2 Fq r / L ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hs.hr0.le (by linarith [hs.hl2_ge2]))
      (sq_nonneg L)
  have hmain_eq : curlyLReal Fq r -
        (r * (Real.log L + Real.eulerMascheroniConstant) + (r / L) * G1 Fq t) =
      (curlyLReal Fq r - (-r * ∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) +
        r * ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (modelF (t * q ^ l) / (t * q ^ l)) / (k : ℝ))) +
      r * ((-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
        (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - logQ Fq t) / L)) +
      r * ((∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (modelF (t * q ^ l) / (t * q ^ l)) / (k : ℝ)) -
        (∑' l : ℤ, modelF (t * q ^ l) / (t * q ^ l)) / L) := by
    rw [hG1_eq]; ring
  rw [hmain_eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos hs.hr0]
  have hm_mul : r * |-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) -
        (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - logQ Fq t) / L)| ≤
      35 * (r / L ^ 2) :=
    (mul_le_mul_of_nonneg_left hmert hs.hr0.le).trans_eq (by ring)
  have hs_mul : r * |∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (modelF (t * q ^ l) / (t * q ^ l)) / (k : ℝ) -
        (∑' l : ℤ, modelF (t * q ^ l) / (t * q ^ l)) / L| ≤
      (12 * q + 8) * (r / L ^ 2) :=
    (mul_le_mul_of_nonneg_left hseries hs.hr0.le).trans_eq (by ring)
  have h1m := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 12 * q + 43)
  calc _ ≤ (34 * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 + 28 * q) *
          (r * logQ2 Fq r / L ^ 2) + 35 * (r / L ^ 2) + (12 * q + 8) * (r / L ^ 2) := by
        exact add_le_add (add_le_add htail hm_mul) hs_mul
    _ = (34 * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 + 28 * q) *
          (r * logQ2 Fq r / L ^ 2) + (12 * q + 43) * (r / L ^ 2) := by ring
    _ ≤ (34 * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 + 28 * q) *
          (r * logQ2 Fq r / L ^ 2) + (12 * q + 43) * (r * logQ2 Fq r / L ^ 2) := by linarith
    _ = C_m * (r * logQ2 Fq r / L ^ 2) := by dsimp only [C_m]; ring

/-- **`Proposition 4.2` (`Eq. (4.8)`)**:
asymptotic expansion of `\mathcal{L}'(r)` for large `r > 0`. -/
theorem curlyLRealDeriv1_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |curlyLRealDeriv1 Fq r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))| ≤
        C * (logQ2 Fq r / (logQ Fq r) ^ 2) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hK1 : 1 ≤ asympExp Fq := one_le_asympExp Fq
  let C_d : ℝ := (12 * q ^ 2 + 178) * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 +
    4 * q ^ 2 + 36 * q + 59
  refine ⟨q ^ asympExp Fq, C_d,
    (pow_one q).symm.trans_le (pow_le_pow_right₀ (by linarith) hK1),
    by positivity, fun {r} hr => ?_⟩
  have hs := mkScaleProps (Fq := Fq) hr
  set L : ℝ := logQ Fq r; set t : ℝ := fracLogQ Fq r; set k := degK Fq r; set m := degM Fq r
  have hmert := mertens_shifted_to_logQ hs
  have hg2_bd := G1_G2_series_bounds (Fq := Fq) hs.ht1 hs.htq m
  have hseries := one_sub_k_inv_series_to_G hs hg2_bd.2.2.1 hg2_bd.2.2.2
  have htail := curlyLRealDeriv1_approx_tail hs
  have hG2_eq : Real.log L + Real.eulerMascheroniConstant + (1 / L) * G2 Fq t =
      (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - logQ Fq t) / L) +
        (∑' l : ℤ, modelFDeriv (t * q ^ l)) / L := by
    rw [G2_def, ← logQ_def]; ring
  have hmain_eq : curlyLRealDeriv1 Fq r -
        (Real.log L + Real.eulerMascheroniConstant + (1 / L) * G2 Fq t) =
      (curlyLRealDeriv1 Fq r -
        ((-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) +
          ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), modelFDeriv (t * q ^ l) / (k : ℝ))) +
      ((-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
        (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - logQ Fq t) / L)) +
      ((∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), modelFDeriv (t * q ^ l) / (k : ℝ)) -
        (∑' l : ℤ, modelFDeriv (t * q ^ l)) / L) := by
    rw [hG2_eq]; ring
  have h1_le : 1 / L ^ 2 ≤ logQ2 Fq r / L ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [hs.hl2_ge2]) (sq_nonneg L)
  rw [hmain_eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hmert' : |-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) -
        (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - logQ Fq t) / L)| ≤
      35 * (1 / L ^ 2) := hmert.trans_eq (by ring)
  have hseries' : |∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), modelFDeriv (t * q ^ l) / (k : ℝ) -
        (∑' l : ℤ, modelFDeriv (t * q ^ l)) / L| ≤
      (12 * q + 8) * (1 / L ^ 2) := hseries.trans_eq (by ring)
  have h1m := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 12 * q + 43)
  calc _ ≤ ((12 * q ^ 2 + 178) * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 +
          4 * q ^ 2 + 24 * q + 16) * (logQ2 Fq r / L ^ 2) +
          35 * (1 / L ^ 2) + (12 * q + 8) * (1 / L ^ 2) :=
        add_le_add (add_le_add htail hmert') hseries'
    _ = ((12 * q ^ 2 + 178) * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 +
          4 * q ^ 2 + 24 * q + 16) * (logQ2 Fq r / L ^ 2) +
          (12 * q + 43) * (1 / L ^ 2) := by ring
    _ ≤ ((12 * q ^ 2 + 178) * (9 / Real.log q) ^ 3 + 12 * (12 / Real.log q) ^ 3 +
          4 * q ^ 2 + 24 * q + 16) * (logQ2 Fq r / L ^ 2) +
          (12 * q + 43) * (logQ2 Fq r / L ^ 2) := by linarith
    _ = C_d * (logQ2 Fq r / L ^ 2) := by dsimp only [C_d]; ring

end MainTheorems

end Papers.arxiv_1804_09847
