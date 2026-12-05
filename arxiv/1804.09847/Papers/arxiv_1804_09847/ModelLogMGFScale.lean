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

public import Papers.arxiv_1804_09847.ModelLogMGFAsymp
public import Papers.arxiv_1804_09847.PrelimAndGRH

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scale Parameters, Mertens Shift, and Degree-Shell Helpers for $\mathcal{L}(r)$

This module packages the scale parameters `degK` ($\lfloor \log_q r \rfloor$), `degM0`, and `degM`
needed for the asymptotic expansions (`Proposition 4.2`) of `curlyLReal`
($\mathcal{L}(r)$) and `curlyLRealDeriv1` ($\mathcal{L}'(r)$), together with the shifted Mertens
estimate, $G_1$/$G_2$ tail bounds, and quadratic remainder bounds.

## Main declarations

* `Papers.arxiv_1804_09847.ScaleProps`, `Papers.arxiv_1804_09847.mkScaleProps`: scale
  threshold and inequalities for $r \ge q^{\max(216, q^2)}$.
* `Papers.arxiv_1804_09847.mertens_shifted_to_logQ`,
  `Papers.arxiv_1804_09847.G1_G2_series_bounds`: Mertens shift and $G_1$/$G_2$ truncation bounds.

## Source correspondence

* Section 4 (`Proposition 4.2`, proof L1066–1151).

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

/-! ### 1. Elementary Analytic and Tail Helpers -/

section PureHelpers

/-- Elementary cubic bound `u ^ 3 / 27 ≤ Real.exp u` for `0 ≤ u`. -/
lemma cube_div_27_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 27 ≤ Real.exp u := by
  have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
  have h3 : (Real.exp (u / 3)) ^ 3 = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf
  calc u ^ 3 / 27 = (u / 3) ^ 3 := by ring
    _ ≤ (Real.exp (u / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    _ = Real.exp u := h3

private lemma neg_log_one_sub_sub_self_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have hs : 0 < 1 - x := by linarith
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hs], ?_⟩
  rw [← Real.log_inv]
  have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  have h2 : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by field_simp [hs.ne']; ring
  have h3 : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ hs]; nlinarith [sq_nonneg x]
  linarith

/-- Decay bound `|modelFDeriv u| ≤ 1 / u` for `1 ≤ u`. -/
lemma abs_modelFDeriv_le_inv {u : ℝ} (hu : 1 ≤ u) : |modelFDeriv u| ≤ 1 / u := by
  have h1 : 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have h2 : Real.exp (-2 * u) ≤ (2 * u)⁻¹ := by
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]; exact inv_anti₀ (by positivity) h1
  calc |modelFDeriv u| ≤ 2 * Real.exp (-2 * u) := abs_modelFDeriv_le_two_exp hu
    _ ≤ 2 * (2 * u)⁻¹ := by gcongr
    _ = 1 / u := by field_simp [(by positivity : u ≠ 0)]

/-- Geometric prefix sum `∑ d ∈ Finset.Icc 1 M, q ^ d ≤ 2 * q ^ M` for `2 ≤ q`. -/
lemma sum_pow_Icc_le_two_mul_pow {q : ℝ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, q ^ d ≤ 2 * q ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hqM : 0 ≤ q ^ M := pow_nonneg (by linarith) M
    calc q ^ (M + 1) + ∑ d ∈ Finset.Icc 1 M, q ^ d ≤ q ^ (M + 1) + 2 * q ^ M := by linarith
      _ ≤ q ^ (M + 1) + q * q ^ M := by nlinarith
      _ = 2 * q ^ (M + 1) := by rw [pow_succ']; ring

/-- Geometric series bound `∑' j : ℕ, (q⁻¹) ^ j ≤ 2` for `2 ≤ q`. -/
lemma geom_tsum_le_two {q : ℝ} (hq : 2 ≤ q) : ∑' j : ℕ, (q⁻¹) ^ j ≤ 2 := by
  have hq0 : 0 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [tsum_geometric_of_lt_one (by positivity) hqinv, inv_le_iff_one_le_mul₀ (sub_pos.mpr hqinv)]
  have : q⁻¹ ≤ 1 / 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq
  linarith

/-- Symmetric `ℤ`-interval bound `∑ l ∈ Finset.Icc (-m) m, q ^ (-|l|) ≤ 4` for `2 ≤ q`. -/
lemma sum_zpow_neg_abs_Icc_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), q ^ (-|l|) ≤ 4 := by
  have hq0 : 0 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) =
      (Finset.Icc 0 (m : ℤ)) ∪ (Finset.Icc (-(m : ℤ)) (-1 : ℤ)) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) (m : ℤ)) (Finset.Icc (-(m : ℤ)) (-1 : ℤ)) :=
    Finset.disjoint_left.mpr fun l h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hp : ∑ l ∈ Finset.Icc (0 : ℤ) (m : ℤ), q ^ (-|l|) ≤ 2 := by
    have h1 : ∑ l ∈ Finset.Icc (0 : ℤ) (m : ℤ), q ^ (-|l|) =
        ∑ j ∈ Finset.range (m + 1), (q⁻¹) ^ j :=
      Finset.sum_bij (fun l _ => l.toNat)
        (fun l hl => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
        (fun a ha b hb _ => by rw [Finset.mem_Icc] at ha hb; omega)
        (fun j hj => ⟨(j : ℤ), Finset.mem_Icc.mpr (by
          have := Finset.mem_range.mp hj; omega), by simp⟩)
        (fun l hl => by
          have hl0 := (Finset.mem_Icc.mp hl).1
          rw [abs_of_nonneg hl0, zpow_neg, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg hl0])
    rw [h1]
    exact ((summable_geometric_of_lt_one (by positivity) hqinv).sum_le_tsum _
      fun _ _ => by positivity).trans (geom_tsum_le_two hq)
  have hn : ∑ l ∈ Finset.Icc (-(m : ℤ)) (-1 : ℤ), q ^ (-|l|) ≤ 2 := by
    have h1 : ∑ l ∈ Finset.Icc (-(m : ℤ)) (-1 : ℤ), q ^ (-|l|) =
        ∑ j ∈ Finset.Icc 1 m, (q⁻¹) ^ j :=
      Finset.sum_bij (fun l _ => (-l).toNat)
        (fun l hl => Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega))
        (fun a ha b hb _ => by rw [Finset.mem_Icc] at ha hb; omega)
        (fun j hj => ⟨-(j : ℤ), Finset.mem_Icc.mpr (by
          rw [Finset.mem_Icc] at hj; omega), by simp⟩)
        (fun l hl => by
          have hl0 := (Finset.mem_Icc.mp hl).2
          rw [abs_of_nonpos (by omega), zpow_neg, inv_pow, ← zpow_natCast,
            Int.toNat_of_nonneg (by omega)])
    rw [h1]
    have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun j hj =>
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (((summable_geometric_of_lt_one (by positivity) hqinv).sum_le_tsum _
        fun _ _ => by positivity).trans (geom_tsum_le_two hq))
  linarith

private lemma int_series_tail_geom {g : ℤ → ℝ} {q A B : ℝ} (hq : 2 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : Summable (fun l : ℤ => |g l|)) (n : ℕ)
    (hpos : ∀ j : ℕ, |g ((j + n + 1 : ℕ) : ℤ)| ≤ A * (q⁻¹) ^ j)
    (hneg : ∀ j : ℕ, |g (-((j + n + 1 : ℕ) : ℤ))| ≤ B * (q⁻¹) ^ j) :
    |(∑' l : ℤ, g l) - ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g l| ≤ 2 * (A + B) := by
  let S : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let g₁ : ℤ → ℝ := fun l => if l ∈ S then g l else 0
  let g₂ : ℤ → ℝ := fun l => if l ∉ S then g l else 0
  have hg₁ : Summable g₁ := summable_of_ne_finset_zero (s := S) fun l hl => ite_eq_right hl
  have hg₂_eq : g₂ = fun l => g l - g₁ l := funext fun l => by
    dsimp only [g₁, g₂]; by_cases h : l ∈ S <;> simp [h]
  have hg₂ : Summable g₂ := hg₂_eq ▸ hg.of_abs.sub hg₁
  have hsum₁ : ∑' l : ℤ, g₁ l = ∑ l ∈ S, g l :=
    (tsum_eq_sum (s := S) fun l hl => ite_eq_right hl).trans
      (Finset.sum_congr rfl fun l hl => ite_eq_left hl)
  have hdiff : (∑' l : ℤ, g l) - ∑ l ∈ S, g l = ∑' l : ℤ, g₂ l := by
    rw [← hsum₁, ← hg.of_abs.tsum_sub hg₁]; exact tsum_congr fun l => (congrFun hg₂_eq l).symm
  have habs_le : |∑' l : ℤ, g₂ l| ≤ ∑' l : ℤ, |g₂ l| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg₂.norm
  have h01 := summable_int_iff_summable_nat_and_neg.mp hg₂.abs
  have hneg_s : Summable (fun k : ℕ => |g₂ (-((k + 1 : ℕ) : ℤ))|) :=
    ((summable_nat_add_iff 1).mpr h01.2).congr fun _ => rfl
  have hz : ∑' l : ℤ, |g₂ l| = (∑' k : ℕ, |g₂ k|) + ∑' k : ℕ, |g₂ (-((k + 1 : ℕ) : ℤ))| :=
    tsum_of_nat_of_neg_add_one h01.1 hneg_s
  have hnat_eq : ∑' k : ℕ, |g₂ k| = ∑' j : ℕ, |g ((j + n + 1 : ℕ) : ℤ)| := by
    rw [← h01.1.sum_add_tsum_nat_add (n + 1)]
    have hz0 : ∑ k ∈ Finset.range (n + 1), |g₂ k| = 0 := Finset.sum_eq_zero fun k hk => by
      have hm : (k : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega,
        by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
      dsimp only [g₂]; simp [hm]
    rw [hz0, zero_add]
    exact tsum_congr fun j => by
      have hnot : ((j + (n + 1) : ℕ) : ℤ) ∉ S := by
        simp only [S, Finset.mem_Icc]; omega
      dsimp only [g₂]; rw [ite_eq_left hnot, Nat.add_assoc]
  have hneg_eq : ∑' k : ℕ, |g₂ (-((k + 1 : ℕ) : ℤ))| =
      ∑' j : ℕ, |g (-((j + n + 1 : ℕ) : ℤ))| := by
    rw [← hneg_s.sum_add_tsum_nat_add n]
    have hz0 : ∑ k ∈ Finset.range n, |g₂ (-((k + 1 : ℕ) : ℤ))| = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hm : (-((k + 1 : ℕ) : ℤ)) ∈ S := by
          have := Finset.mem_range.mp hk; simp only [S, Finset.mem_Icc]; omega
        dsimp only [g₂]; rw [ite_eq_right (not_not.mpr hm), abs_zero]
    rw [hz0, zero_add]
    exact tsum_congr fun j => by
      have hnot : (-((j + n + 1 : ℕ) : ℤ)) ∉ S := by simp only [S, Finset.mem_Icc]; omega
      dsimp only [g₂]
      rw [show (-(((j + n : ℕ) + 1 : ℕ) : ℤ)) = -((j + n + 1 : ℕ) : ℤ) from rfl,
        ite_eq_left hnot]
  have hq0 : 0 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg_pn := summable_int_iff_summable_nat_and_neg.mp hg
  have hs_p : Summable (fun j : ℕ => |g ((j + n + 1 : ℕ) : ℤ)|) :=
    ((summable_nat_add_iff (n + 1)).mpr hg_pn.1).congr fun j => by
      congr 2
  have hs_n : Summable (fun j : ℕ => |g (-((j + n + 1 : ℕ) : ℤ))|) :=
    ((summable_nat_add_iff (n + 1)).mpr hg_pn.2).congr fun j => by
      congr 2
  have hp_le : ∑' j : ℕ, |g ((j + n + 1 : ℕ) : ℤ)| ≤ 2 * A :=
    (hs_p.tsum_le_tsum hpos ((summable_geometric_of_lt_one (by positivity) hqinv).mul_left A)).trans
      (tsum_mul_left.trans_le ((mul_le_mul_of_nonneg_left (geom_tsum_le_two hq) hA).trans_eq
        (mul_comm A 2)))
  have hn_le : ∑' j : ℕ, |g (-((j + n + 1 : ℕ) : ℤ))| ≤ 2 * B :=
    (hs_n.tsum_le_tsum hneg ((summable_geometric_of_lt_one (by positivity) hqinv).mul_left B)).trans
      (tsum_mul_left.trans_le ((mul_le_mul_of_nonneg_left (geom_tsum_le_two hq) hB).trans_eq
        (mul_comm B 2)))
  rw [hdiff]; linarith

end PureHelpers

/-! ### 2. Finite-Field Prime Degree Helpers -/

section FieldHelpers

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Cardinality of a finite field is at least `2` in `ℝ`. -/
lemma card_fq_ge_two : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real

private lemma log_card_fq_pos' : 0 < Real.log (Nat.card Fq) :=
  Real.log_pos (by linarith [card_fq_ge_two (Fq := Fq)])

omit [Finite Fq] in
/-- Real polynomial norm of a monic irreducible equals `(Nat.card Fq : ℝ) ^ P.1.natDegree`. -/
lemma polyNorm_monicIrred_eq_pow (P : MonicIrred Fq) :
    (polyNorm P.1 : ℝ) = (Nat.card Fq : ℝ) ^ P.1.natDegree := by
  rw [polyNorm_of_ne_zero P.2.1.ne_zero, Nat.cast_pow]

private lemma logQ_cube_mul_rpow_le {r a : ℝ} (hr : 1 ≤ r) (ha : 0 < a) :
    (logQ Fq r) ^ 3 * r ^ (-a) ≤ (3 / (a * Real.log (Nat.card Fq))) ^ 3 := by
  have hlq : 0 < Real.log (Nat.card Fq) := log_card_fq_pos'
  have hr0 : 0 < r := by linarith
  set u : ℝ := a * Real.log (Nat.card Fq) * logQ Fq r
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg ha.le hlq.le)
    (div_nonneg (Real.log_nonneg hr) hlq.le)
  have hu_eq : u = a * Real.log r := by dsimp only [u]; rw [logQ_def]; field_simp [hlq.ne']
  have hcube : u ^ 3 / 27 ≤ r ^ a := by
    rw [Real.rpow_def_of_pos hr0, mul_comm, ← hu_eq]; exact cube_div_27_le_exp hu_nn
  have hprod : r ^ a * r ^ (-a) = 1 := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hcube (Real.rpow_nonneg hr0.le (-a))
  rw [hprod, show (u ^ 3 / 27) * r ^ (-a) =
    ((a * Real.log (Nat.card Fq) / 3) ^ 3) * ((logQ Fq r) ^ 3 * r ^ (-a)) by
      dsimp only [u]; ring] at hmul
  have hc_pos : 0 < (a * Real.log (Nat.card Fq) / 3) ^ 3 := by positivity
  rw [← le_div_iff₀' hc_pos] at hmul
  exact hmul.trans_eq (by field_simp [ha.ne', hlq.ne'])

/-- Upper bound `((monicIrredUpTo Fq M).card : ℝ) ≤ 2 * (Nat.card Fq : ℝ) ^ M`. -/
lemma card_monicIrredUpTo_le (M : ℕ) :
    ((monicIrredUpTo Fq M).card : ℝ) ≤ 2 * (Nat.card Fq : ℝ) ^ M := by
  have hsum : ((monicIrredUpTo Fq M).card : ℝ) =
      ∑ P ∈ monicIrredUpTo Fq M, (fun _ : ℕ => (1 : ℝ)) P.1.natDegree := by simp
  rw [hsum, sum_monicIrredUpTo_of_natDegree M (fun _ => (1 : ℝ))]
  calc ∑ d ∈ Finset.Icc 1 M, (piPoly Fq d : ℝ) * 1
      ≤ ∑ d ∈ Finset.Icc 1 M, (Nat.card Fq : ℝ) ^ d := Finset.sum_le_sum fun d hd => by
        rw [mul_one]
        exact (piPoly_le_pow_div (Finset.mem_Icc.mp hd).1).trans
          (div_le_self (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hd).1))
    _ ≤ 2 * (Nat.card Fq : ℝ) ^ M := sum_pow_Icc_le_two_mul_pow card_fq_ge_two M

omit [Finite Fq] in
/-- Cutoff summability above degree `M` over `MonicIrred Fq`. -/
lemma tsum_split_monicIrredUpTo {f : MonicIrred Fq → ℝ} (hf : Summable f) (M : ℕ) :
    Summable (fun P : MonicIrred Fq => if M < P.1.natDegree then f P else 0) :=
  Summable.of_norm_bounded hf.abs fun P => by
    rw [Real.norm_eq_abs]; by_cases h : M < P.1.natDegree <;> simp [h]

/-- Split a `tsum` over `MonicIrred Fq` at degree threshold `M`. -/
lemma tsum_monicIrred_ite_split (M : ℕ) {f g : MonicIrred Fq → ℝ}
    (hg : Summable (fun P : MonicIrred Fq => if M < P.1.natDegree then g P else 0)) :
    Summable (fun P : MonicIrred Fq => if P.1.natDegree ≤ M then f P else g P) ∧
      (∑' P : MonicIrred Fq, if P.1.natDegree ≤ M then f P else g P) =
        (∑ P ∈ monicIrredUpTo Fq M, f P) +
          ∑' P : MonicIrred Fq, if M < P.1.natDegree then g P else 0 := by
  let s1 : MonicIrred Fq → ℝ := fun P => if P.1.natDegree ≤ M then f P else 0
  let s2 : MonicIrred Fq → ℝ := fun P => if M < P.1.natDegree then g P else 0
  have hs1 : Summable s1 := summable_of_ne_finset_zero (s := monicIrredUpTo Fq M) fun P hP => by
    dsimp only [s1]; rw [ite_eq_right (by simpa [mem_monicIrredUpTo] using hP)]
  have heq : (fun P : MonicIrred Fq => if P.1.natDegree ≤ M then f P else g P) =
      fun P => s1 P + s2 P := funext fun P => by
    dsimp only [s1, s2]; rcases le_or_gt P.1.natDegree M with h | h
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_lt_of_ge h), add_zero]
    · rw [ite_eq_right (not_le_of_gt h), ite_eq_right (not_le_of_gt h), ite_eq_left h, zero_add]
  have hs1_eq : ∑' P : MonicIrred Fq, s1 P = ∑ P ∈ monicIrredUpTo Fq M, f P :=
    (tsum_eq_sum (s := monicIrredUpTo Fq M) fun P hP => by
      dsimp only [s1]; rw [ite_eq_right (by simpa [mem_monicIrredUpTo] using hP)]).trans
      (Finset.sum_congr rfl fun P hP => by
        dsimp only [s1]; exact ite_eq_left ((mem_monicIrredUpTo M).mp hP))
  rw [heq]
  exact ⟨hs1.add hg, (hs1.tsum_add hg).trans (congrArg (· + _) hs1_eq)⟩

private lemma mertens_monicIrredUpTo {M : ℕ} (hM : 1 ≤ M) :
    |(-∑ P ∈ monicIrredUpTo Fq M, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
        (Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (M : ℝ)))| ≤
      8 / (M : ℝ) ^ 2 := by
  let : DecidableEq Fq := Classical.decEq Fq
  have hbij : ∑ P ∈ monicIrredUpTo Fq M, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) =
      ∑ p ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq),
        Real.log (1 - (polyNorm p : ℝ)⁻¹) := by
    refine Finset.sum_bij (fun P _ => P.1) (fun P hP => ?_) (fun a _ b _ h => Subtype.ext h)
      (fun p hp => ?_) (fun _ _ => rfl)
    · exact Finset.mem_biUnion.mpr ⟨P.1.natDegree,
        Finset.mem_Icc.mpr ⟨P.2.2.natDegree_pos, (mem_monicIrredUpTo M).mp hP⟩,
        (mem_monicIrredPolysOfNatDegree _).mpr ⟨P.2.1, P.2.2, rfl⟩⟩
    · obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hm, hi, hdeg⟩ := (mem_monicIrredPolysOfNatDegree d).mp hpd
      exact ⟨⟨p, hm, hi⟩, (mem_monicIrredUpTo M).mpr (hdeg ▸ (Finset.mem_Icc.mp hd).2), rfl⟩
  rw [hbij]; exact mertens_poly_effective Fq hM

/-- Equivalence `(polyNorm P.1 : ℝ) ≤ r ^ (2 / 3)` iff `P.1.natDegree ≤ ⌊(2 / 3) * logQ Fq r⌋`. -/
lemma scale_degree_iff {r : ℝ} (hr : 1 ≤ r) (P : MonicIrred Fq) :
    (polyNorm P.1 : ℝ) ≤ r ^ ((2 : ℝ) / 3) ↔
      P.1.natDegree ≤ Nat.floor ((2 / 3 : ℝ) * logQ Fq r) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := card_fq_ge_two
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := log_card_fq_pos'
  have hr0 : 0 < r := by linarith
  have hL_nn : 0 ≤ (2 / 3 : ℝ) * logQ Fq r :=
    mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hr) hlq.le)
  have hrpow : r ^ ((2 : ℝ) / 3) = (Nat.card Fq : ℝ) ^ ((2 / 3 : ℝ) * logQ Fq r) := by
    rw [Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos (by linarith), logQ_def]
    congr 1; field_simp [hlq.ne']
  rw [polyNorm_monicIrred_eq_pow, ← Real.rpow_natCast (Nat.card Fq : ℝ) P.1.natDegree, hrpow,
    Real.rpow_le_rpow_left_iff (by linarith), Nat.le_floor_iff hL_nn]

private lemma q_pow_floor_two_thirds_bounds {r : ℝ} (hr : 1 ≤ r) :
    let M₀ := Nat.floor ((2 / 3 : ℝ) * logQ Fq r)
    (Nat.card Fq : ℝ) ^ M₀ ≤ r ^ ((2 : ℝ) / 3) ∧
      ((Nat.card Fq : ℝ) ^ M₀)⁻¹ ≤ (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := card_fq_ge_two
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := log_card_fq_pos'
  have hr0 : 0 < r := by linarith
  let M₀ : ℕ := Nat.floor ((2 / 3 : ℝ) * logQ Fq r)
  have hqr : (Nat.card Fq : ℝ) ^ ((2 / 3 : ℝ) * logQ Fq r) = r ^ ((2 : ℝ) / 3) := by
    rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hr0, logQ_def]
    congr 1; field_simp [hlq.ne']
  have hfl : (M₀ : ℝ) ≤ (2 / 3 : ℝ) * logQ Fq r :=
    Nat.floor_le (mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hr) hlq.le))
  have hlt : (2 / 3 : ℝ) * logQ Fq r - 1 < (M₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((2 / 3 : ℝ) * logQ Fq r)]
  refine ⟨?_, ?_⟩
  · calc (Nat.card Fq : ℝ) ^ M₀ = (Nat.card Fq : ℝ) ^ (M₀ : ℝ) := (Real.rpow_natCast _ M₀).symm
      _ ≤ (Nat.card Fq : ℝ) ^ ((2 / 3 : ℝ) * logQ Fq r) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hfl
      _ = r ^ ((2 : ℝ) / 3) := hqr
  · have h1 : (Nat.card Fq : ℝ) ^ ((2 / 3 : ℝ) * logQ Fq r - 1) ≤ (Nat.card Fq : ℝ) ^ (M₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hlt.le
    rw [Real.rpow_sub hq0, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, hqr] at h1
    calc ((Nat.card Fq : ℝ) ^ M₀)⁻¹ ≤ (r ^ ((2 : ℝ) / 3) * (Nat.card Fq : ℝ)⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) := by
          rw [mul_inv, inv_inv, mul_comm, Real.rpow_neg hr0.le]

end FieldHelpers

/-! ### 3. Asymptotic Scale Parameters, Mertens Shift, and `G1`/`G2` Tails -/

section ScaleDefs

/-- Exponent threshold `max 216 (Nat.card Fq ^ 2)` for the asymptotic expansion of `curlyLReal`. -/
noncomputable def asympExp (Fq : Type*) : ℕ := max 216 (Nat.card Fq ^ 2)

/-- Lower bound `1 ≤ asympExp Fq`. -/
lemma one_le_asympExp (Fq : Type*) : 1 ≤ asympExp Fq :=
  le_trans (by decide) (le_max_left 216 (Nat.card Fq ^ 2))

/-- Integer degree scale `k = ⌊logQ Fq r⌋`. -/
noncomputable def degK (Fq : Type*) (r : ℝ) : ℕ := Nat.floor (logQ Fq r)

lemma degK_def (Fq : Type*) (r : ℝ) : degK Fq r = Nat.floor (logQ Fq r) := by
  unfold degK; rfl

/-- Cutoff degree scale `M₀ = ⌊(2 / 3) * logQ Fq r⌋`. -/
noncomputable def degM0 (Fq : Type*) (r : ℝ) : ℕ :=
  Nat.floor ((2 / 3 : ℝ) * logQ Fq r)

lemma degM0_def (Fq : Type*) (r : ℝ) :
    degM0 Fq r = Nat.floor ((2 / 3 : ℝ) * logQ Fq r) := by
  unfold degM0; rfl

/-- Bandwidth degree scale `m = ⌊logQ Fq (degK Fq r)⌋`. -/
noncomputable def degM (Fq : Type*) (r : ℝ) : ℕ :=
  Nat.floor (logQ Fq (degK Fq r : ℝ))

lemma degM_def (Fq : Type*) (r : ℝ) :
    degM Fq r = Nat.floor (logQ Fq (degK Fq r : ℝ)) := by
  unfold degM; rfl

private lemma six_mul_le_two_pow_add (n : ℕ) : 6 * n ≤ 2 ^ n + 18 := by
  induction n with
  | zero => decide
  | succ n _ =>
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> decide
    · have h2 : 8 ≤ 2 ^ n := (by decide : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) hn)
      rw [Nat.pow_succ]; omega

/-- Bundled scale inequalities for `r ≥ (Nat.card Fq : ℝ) ^ asympExp Fq`. -/
structure ScaleProps (Fq : Type*) [Field Fq] (r : ℝ) : Prop where
  /-- `8 ≤ r`. -/
  hr8 : 8 ≤ r
  /-- `0 < r`. -/
  hr0 : 0 < r
  /-- `216 ≤ logQ Fq r`. -/
  hL216 : 216 ≤ logQ Fq r
  /-- `2 ≤ logQ2 Fq r`. -/
  hl2_ge2 : 2 ≤ logQ2 Fq r
  /-- `216 ≤ degK Fq r`. -/
  hk216 : 216 ≤ degK Fq r
  /-- `(degK Fq r : ℝ) ≤ logQ Fq r`. -/
  hk_le_L : (degK Fq r : ℝ) ≤ logQ Fq r
  /-- `logQ Fq r < (degK Fq r : ℝ) + 1`. -/
  hL_lt_k1 : logQ Fq r < (degK Fq r : ℝ) + 1
  /-- `1 ≤ fracLogQ Fq r`. -/
  ht1 : 1 ≤ fracLogQ Fq r
  /-- `fracLogQ Fq r < (Nat.card Fq : ℝ)`. -/
  htq : fracLogQ Fq r < (Nat.card Fq : ℝ)
  /-- Multiplicative decomposition `r = fracLogQ Fq r * (Nat.card Fq : ℝ) ^ degK Fq r`. -/
  hr_eq : r = fracLogQ Fq r * (Nat.card Fq : ℝ) ^ degK Fq r
  /-- Fractional base-`q` log identity `logQ Fq (fracLogQ Fq r) = logQ Fq r - (degK Fq r : ℝ)`. -/
  hlogQ_t : logQ Fq (fracLogQ Fq r) = logQ Fq r - (degK Fq r : ℝ)
  /-- `2 ≤ degM Fq r`. -/
  hm2 : 2 ≤ degM Fq r
  /-- `degM Fq r ≤ degK Fq r`. -/
  hm_le_k : degM Fq r ≤ degK Fq r
  /-- `(degM Fq r : ℝ) ≤ logQ2 Fq r`. -/
  hm_le_l2 : (degM Fq r : ℝ) ≤ logQ2 Fq r
  /-- `(Nat.card Fq : ℝ) ^ degM Fq r ≤ (degK Fq r : ℝ)`. -/
  hqm_le : (Nat.card Fq : ℝ) ^ degM Fq r ≤ (degK Fq r : ℝ)
  /-- `(degK Fq r : ℝ) < (Nat.card Fq : ℝ) * (Nat.card Fq : ℝ) ^ degM Fq r`. -/
  hk_lt_qm1 : (degK Fq r : ℝ) < (Nat.card Fq : ℝ) * (Nat.card Fq : ℝ) ^ degM Fq r
  /-- Shell separation `degM0 Fq r + 1 ≤ degK Fq r - degM Fq r`. -/
  hM0_km : degM0 Fq r + 1 ≤ degK Fq r - degM Fq r
  /-- Lower bound `logQ Fq r / 2 ≤ ((degM0 Fq r + 1 : ℕ) : ℝ)`. -/
  hL2_M0 : logQ Fq r / 2 ≤ ((degM0 Fq r + 1 : ℕ) : ℝ)
  /-- Lower bound `logQ Fq r / 2 ≤ ((degK Fq r - degM Fq r : ℕ) : ℝ)`. -/
  hL2_km : logQ Fq r / 2 ≤ ((degK Fq r - degM Fq r : ℕ) : ℝ)
  /-- `logQ Fq r ≤ 2 * (degK Fq r : ℝ)`. -/
  hL_le_2k : logQ Fq r ≤ 2 * (degK Fq r : ℝ)
  /-- `(Nat.card Fq : ℝ) ≤ r ^ (1 / 3)`. -/
  hr13_q : (Nat.card Fq : ℝ) ≤ r ^ ((1 : ℝ) / 3)
  /-- `(Nat.card Fq : ℝ) ^ degM0 Fq r ≤ r ^ (2 / 3)`. -/
  hqM_le : (Nat.card Fq : ℝ) ^ degM0 Fq r ≤ r ^ ((2 : ℝ) / 3)
  /-- `((Nat.card Fq : ℝ) ^ degM0 Fq r)⁻¹ ≤ (Nat.card Fq : ℝ) * r ^ (-(2 / 3))`. -/
  hqM_inv : ((Nat.card Fq : ℝ) ^ degM0 Fq r)⁻¹ ≤ (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3))

end ScaleDefs

section AsympExpansion

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Construct `ScaleProps Fq r` whenever `(Nat.card Fq : ℝ) ^ asympExp Fq ≤ r`. -/
lemma mkScaleProps {r : ℝ} (hr : (Nat.card Fq : ℝ) ^ asympExp Fq ≤ r) :
    ScaleProps Fq r := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set L : ℝ := logQ Fq r
  set k : ℕ := degK Fq r
  set t : ℝ := fracLogQ Fq r
  set M₀ : ℕ := degM0 Fq r
  set m : ℕ := degM Fq r
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hK_216 : 216 ≤ asympExp Fq := le_max_left _ _
  have hK_sq : Nat.card Fq ^ 2 ≤ asympExp Fq := le_max_right _ _
  have hr8 : 8 ≤ r := calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ (2 : ℝ) ^ asympExp Fq := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ q ^ asympExp Fq := pow_le_pow_left₀ (by norm_num) hq2 _
    _ ≤ r := hr
  have hr0 : 0 < r := by linarith
  have hL_ge_K : (asympExp Fq : ℝ) ≤ L := by
    dsimp only [L]; rw [← logQ_pow Fq (asympExp Fq)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hr) hlq.le
  have hL216 : 216 ≤ L := (by exact_mod_cast hK_216 : (216 : ℝ) ≤ asympExp Fq).trans hL_ge_K
  have hk_ge_K : asympExp Fq ≤ k := Nat.le_floor hL_ge_K
  have hk216 : 216 ≤ k := hK_216.trans hk_ge_K
  have hk_sq : Nat.card Fq ^ 2 ≤ k := hK_sq.trans hk_ge_K
  have hk_le_L : (k : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hL_lt_k1 : L < (k : ℝ) + 1 := Nat.lt_floor_add_one L
  have hl2_ge2 : 2 ≤ logQ2 Fq r := by
    have hq2_L : q ^ 2 ≤ L := by
      have h1 : ((Nat.card Fq ^ 2 : ℕ) : ℝ) ≤ L := (Nat.cast_le.mpr hK_sq).trans hL_ge_K
      rwa [Nat.cast_pow] at h1
    rw [logQ2_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← logQ_pow Fq 2]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hq2_L) hlq.le
  obtain ⟨ht1, htq⟩ := fracLogQ_mem_Ico (Fq := Fq) r
  have hfl_int : Int.floor L = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hk_le_L, by exact_mod_cast hL_lt_k1⟩
  have hfract : Int.fract L = L - (k : ℝ) := by rw [Int.fract, hfl_int]; push_cast; rfl
  have ht_pow : t = q ^ (L - (k : ℝ)) := by
    dsimp only [t, L]; rw [fracLogQ_def, ← logQ_def, hfract]
  have hlogQ_t : logQ Fq t = L - (k : ℝ) := by
    rw [ht_pow, logQ_def, Real.log_rpow hq0]; dsimp only [q]; rw [mul_div_cancel_right₀ _ hlq.ne']
  have hr_eq : r = t * q ^ k := by
    rw [ht_pow, ← Real.rpow_natCast q k, ← Real.rpow_add hq0, sub_add_cancel,
      Real.rpow_def_of_pos hq0, show L = Real.log r / Real.log q from rfl,
      mul_div_cancel₀ _ hlq.ne', Real.exp_log hr0]
  have hlk_ge2 : 2 ≤ logQ Fq (k : ℝ) := by
    have hq2_k : q ^ 2 ≤ (k : ℝ) := by
      have h1 : ((Nat.card Fq ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_sq
      rwa [Nat.cast_pow] at h1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← logQ_pow Fq 2]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hq2_k) hlq.le
  have hm2 : 2 ≤ m := Nat.le_floor hlk_ge2
  have hm_le_lk : (m : ℝ) ≤ logQ Fq (k : ℝ) := Nat.floor_le (by linarith)
  have hm_le_l2 : (m : ℝ) ≤ logQ2 Fq r :=
    hm_le_lk.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hk_le_L) hlq.le)
  have hqk_id : q ^ logQ Fq (k : ℝ) = (k : ℝ) := by
    rw [Real.rpow_def_of_pos hq0, logQ_def]; dsimp only [q]
    rw [mul_div_cancel₀ _ hlq.ne', Real.exp_log (by positivity)]
  have hqm_le : q ^ m ≤ (k : ℝ) :=
    (Real.rpow_natCast q m ▸ Real.rpow_le_rpow_of_exponent_le hq1.le hm_le_lk).trans_eq hqk_id
  have hk_lt_qm1 : (k : ℝ) < q * q ^ m := by
    calc (k : ℝ) = q ^ logQ Fq (k : ℝ) := hqk_id.symm
      _ < q ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt hq1 (Nat.lt_floor_add_one _)
      _ = q * q ^ m := by rw [Real.rpow_add hq0, Real.rpow_one, Real.rpow_natCast, mul_comm]
  have hm_small : m ≤ k / 5 := by
    have h2m : 2 ^ m ≤ k := (Nat.cast_le (α := ℝ)).mp (by
      rw [Nat.cast_pow]; exact (pow_le_pow_left₀ zero_le_two hq2 m).trans hqm_le)
    have := six_mul_le_two_pow_add m; omega
  have hM0_3 : 3 * M₀ ≤ 2 * k + 1 := by
    have hfl : (M₀ : ℝ) ≤ (2 / 3 : ℝ) * L := Nat.floor_le (by positivity)
    have h3 : (3 * M₀ : ℝ) < 2 * k + 2 := by linarith
    have h3n : 3 * M₀ < 2 * k + 2 := by exact_mod_cast h3
    omega
  have hM0_km : M₀ + 1 ≤ k - m := by omega
  have hm_le_k : m ≤ k := by omega
  have hL2_M0 : L / 2 ≤ ((M₀ + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((2 / 3 : ℝ) * L)
    change (2 / 3 : ℝ) * L < (M₀ : ℝ) + 1 at hfl
    push_cast; linarith
  have hL2_km : L / 2 ≤ ((k - m : ℕ) : ℝ) := by
    have : (k : ℝ) + 1 ≤ 2 * ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * (k - m))
    linarith
  have hL_le_2k : L ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hr13_q : q ≤ r ^ ((1 : ℝ) / 3) := by
    have h13 : (1 : ℝ) ≤ (1 / 3 : ℝ) * asympExp Fq := by
      have : (3 : ℝ) ≤ asympExp Fq := by exact_mod_cast (by omega : 3 ≤ asympExp Fq)
      linarith
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ ((1 / 3 : ℝ) * asympExp Fq) := Real.rpow_le_rpow_of_exponent_le hq1.le h13
      _ = (q ^ asympExp Fq) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast q (asympExp Fq), ← Real.rpow_mul hq0.le]; ring_nf
      _ ≤ r ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hr (by norm_num)
  obtain ⟨hqM_le, hqM_inv⟩ := q_pow_floor_two_thirds_bounds (Fq := Fq) (by linarith : 1 ≤ r)
  exact ⟨hr8, hr0, hL216, hl2_ge2, hk216, hk_le_L, hL_lt_k1, ht1, htq, hr_eq, hlogQ_t, hm2,
    hm_le_k, hm_le_l2, hqm_le, hk_lt_qm1, hM0_km, hL2_M0, hL2_km, hL_le_2k, hr13_q, hqM_le, hqM_inv⟩

/-- Shifted Mertens asymptotic around `logQ Fq r`. -/
lemma mertens_shifted_to_logQ {r : ℝ} (hs : ScaleProps Fq r) :
    |(-∑ P ∈ monicIrredUpTo Fq (degK Fq r), Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
        (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / 2 - logQ Fq (fracLogQ Fq r)) / logQ Fq r)| ≤ 35 / (logQ Fq r) ^ 2 := by
  set L : ℝ := logQ Fq r
  set k : ℕ := degK Fq r
  set u : ℝ := logQ Fq (fracLogQ Fq r)
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := card_fq_ge_two
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := log_card_fq_pos'
  have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg hs.ht1) hlq.le
  have hu1 : u < 1 := (div_lt_one hlq).mpr (Real.log_lt_log (by linarith [hs.ht1]) hs.htq)
  have hL_pos : 0 < L := by linarith [hs.hL216]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := hs.hk216; omega : 0 < k)
  have hmert := mertens_monicIrredUpTo (Fq := Fq) (M := k) (by have := hs.hk216; omega)
  have hmert_L : 8 / (k : ℝ) ^ 2 ≤ 32 / L ^ 2 := by
    have hk_sq : L ^ 2 / 4 ≤ (k : ℝ) ^ 2 := by nlinarith [hs.hL_le_2k]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hk_sq).trans_eq (by ring)
  have hlog_shift : |(Real.log (k : ℝ) - Real.log L) - (-u / L)| ≤ 2 / L ^ 2 := by
    have hdiv_eq : (k : ℝ) / L = 1 - u / L := by
      rw [show u = L - (k : ℝ) from hs.hlogQ_t]; field_simp [hL_pos.ne']; ring
    have hnl := neg_log_one_sub_sub_self_le (div_nonneg hu0 hL_pos.le)
      (by rw [div_le_iff₀ hL_pos]; linarith [hs.hL216])
    have hlog_eq : (Real.log (k : ℝ) - Real.log L) - (-u / L) =
        -(-Real.log (1 - u / L) - u / L) := by
      rw [← Real.log_div hk_pos.ne' hL_pos.ne', hdiv_eq]; ring
    rw [hlog_eq, abs_neg, abs_of_nonneg hnl.1]
    have hu_sq : (u / L) ^ 2 ≤ 1 / L ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
    exact hnl.2.trans ((mul_le_mul_of_nonneg_left hu_sq zero_le_two).trans_eq (by ring))
  have hinv_shift : |1 / (2 * (k : ℝ)) - 1 / (2 * L)| ≤ 1 / L ^ 2 := by
    have heq : 1 / (2 * (k : ℝ)) - 1 / (2 * L) = u / (2 * (k : ℝ) * L) := by
      rw [show u = L - (k : ℝ) from hs.hlogQ_t]; field_simp [hk_pos.ne', hL_pos.ne']
    rw [heq, abs_of_nonneg (by positivity)]
    exact div_le_div₀ zero_le_one hu1.le (sq_pos_of_pos hL_pos) (by nlinarith [hs.hL_le_2k])
  have hdecomp : (-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
      (Real.log L + Real.eulerMascheroniConstant + (1 / 2 - u) / L) =
      ((-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
        (Real.log (k : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (k : ℝ)))) +
      ((Real.log (k : ℝ) - Real.log L) - (-u / L)) + (1 / (2 * (k : ℝ)) - 1 / (2 * L)) := by
    field_simp [hL_pos.ne']; ring
  rw [hdecomp]
  calc _ ≤ |(-∑ P ∈ monicIrredUpTo Fq k, Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) -
          (Real.log (k : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (k : ℝ)))| +
        |(Real.log (k : ℝ) - Real.log L) - (-u / L)| + |1 / (2 * (k : ℝ)) - 1 / (2 * L)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 32 / L ^ 2 + 2 / L ^ 2 + 1 / L ^ 2 :=
        add_le_add (add_le_add (hmert.trans hmert_L) hlog_shift) hinv_shift
    _ = 35 / L ^ 2 := by ring

/-- Tail bounds for the `G1` and `G2` `ℤ`-series for `1 ≤ t < Nat.card Fq`. -/
lemma G1_G2_series_bounds {t : ℝ} (ht1 : 1 ≤ t) (htq : t < (Nat.card Fq : ℝ)) (m : ℕ) :
    let q : ℝ := (Nat.card Fq : ℝ)
    |∑' l : ℤ, modelF (t * q ^ l) / (t * q ^ l)| ≤ 4 ∧
      |(∑' l : ℤ, modelF (t * q ^ l) / (t * q ^ l)) -
          ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), modelF (t * q ^ l) / (t * q ^ l)| ≤
        3 * (q ^ m)⁻¹ ∧
      |∑' l : ℤ, modelFDeriv (t * q ^ l)| ≤ 4 ∧
      |(∑' l : ℤ, modelFDeriv (t * q ^ l)) -
          ∑ l ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), modelFDeriv (t * q ^ l)| ≤
        3 * (q ^ m)⁻¹ := by
  intro q
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hq_half : q⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq2
  let g₁ : ℤ → ℝ := fun l => modelF (t * q ^ l) / (t * q ^ l)
  let g₂ : ℤ → ℝ := fun l => modelFDeriv (t * q ^ l)
  have hg₁_sum : Summable (fun l : ℤ => |g₁ l|) :=
    (summable_norm_G1_series (Fq := Fq) ht0).congr fun l => Real.norm_eq_abs _
  have hg₂_sum : Summable (fun l : ℤ => |g₂ l|) :=
    (summable_norm_G2_series (Fq := Fq) ht0).congr fun l => Real.norm_eq_abs _
  have hu_lt : ∀ n j : ℕ, t * (q ^ (j + n + 1))⁻¹ < (q ^ n)⁻¹ * (q⁻¹) ^ j ∧
      t * (q ^ (j + n + 1))⁻¹ < 1 := fun n j => by
    have htq' : t < q := htq
    have hlt : t * (q ^ (j + n + 1))⁻¹ < (q ^ n)⁻¹ * (q⁻¹) ^ j :=
      (mul_lt_mul_of_pos_right htq' (by positivity)).trans_eq (by
        rw [show j + n + 1 = n + 1 + j by omega, pow_add, pow_add, pow_one, mul_inv, mul_inv,
          inv_pow]; field_simp [hq0.ne'])
    exact ⟨hlt, hlt.trans_le ((mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
      (pow_le_one₀ (by positivity) hqinv.le) (by positivity) zero_le_one).trans_eq (one_mul _))⟩
  have hpow_alg : ∀ n j : ℕ, 1 / (t * q ^ (j + n + 1)) ≤ ((q ^ n)⁻¹ * q⁻¹) * (q⁻¹) ^ j :=
    fun n j => (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right ht1 (by positivity))).trans_eq (by
        rw [one_mul, show j + n + 1 = n + 1 + j by omega, pow_add, pow_add, pow_one,
          one_div, mul_inv, mul_inv, inv_pow])
  have hb1 : ∀ n : ℕ, |(∑' l : ℤ, g₁ l) - ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g₁ l| ≤
      3 * (q ^ n)⁻¹ := fun n => by
    refine (int_series_tail_geom hq2 (A := (q ^ n)⁻¹ * q⁻¹) (B := (q ^ n)⁻¹ / 2)
      (by positivity) (by positivity) hg₁_sum n (fun j => ?_) (fun j => ?_)).trans (by
      have : 0 ≤ (q ^ n)⁻¹ := by positivity
      nlinarith)
    · dsimp only [g₁]; rw [zpow_natCast, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hq0 _))]
      exact (div_le_div_of_nonneg_right (abs_modelF_le_one (by positivity)) (by positivity)).trans
        (hpow_alg n j)
    · dsimp only [g₁]; rw [zpow_neg, zpow_natCast]
      have ⟨hlt, hu1⟩ := hu_lt n j
      have hu0 : 0 < t * (q ^ (j + n + 1))⁻¹ := by positivity
      rw [modelF_of_lt_one hu1, abs_div, abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _)),
        abs_of_pos hu0]
      refine (div_le_div_of_nonneg_right (log_cosh_le_half_sq _) hu0.le).trans ?_
      rw [show (t * (q ^ (j + n + 1))⁻¹) ^ 2 / 2 / (t * (q ^ (j + n + 1))⁻¹) =
        (t * (q ^ (j + n + 1))⁻¹) / 2 by field_simp [hu0.ne']]
      linarith
  have hb2 : ∀ n : ℕ, |(∑' l : ℤ, g₂ l) - ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g₂ l| ≤
      3 * (q ^ n)⁻¹ := fun n => by
    refine (int_series_tail_geom hq2 (A := (q ^ n)⁻¹ * q⁻¹) (B := (q ^ n)⁻¹)
      (by positivity) (by positivity) hg₂_sum n (fun j => ?_) (fun j => ?_)).trans (by
      have : 0 ≤ (q ^ n)⁻¹ := by positivity
      nlinarith)
    · dsimp only [g₂]; rw [zpow_natCast]
      exact (abs_modelFDeriv_le_inv (one_le_mul_of_one_le_of_one_le ht1
        (one_le_pow₀ (by linarith)))).trans (hpow_alg n j)
    · dsimp only [g₂]; rw [zpow_neg, zpow_natCast]
      have ⟨hlt, hu1⟩ := hu_lt n j
      rw [modelFDeriv_of_lt_one hu1, abs_of_nonneg (tanh_nonneg_of_nonneg (by positivity))]
      exact (tanh_le_self (by positivity)).trans hlt.le
  have hb1_0 := hb1 0; have hb2_0 := hb2 0
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero, inv_one,
    mul_one] at hb1_0 hb2_0
  have hg1_0 : |g₁ 0| ≤ 1 := by
    dsimp only [g₁]; rw [zpow_zero, mul_one, abs_div, abs_of_pos ht0]
    exact (div_le_one ht0).mpr ((abs_modelF_le_one ht0.le).trans ht1)
  have hg2_0 : |g₂ 0| ≤ 1 := by
    dsimp only [g₂]; rw [zpow_zero, mul_one]; exact abs_modelFDeriv_le_one ht0.le
  have htri₁ : |∑' l : ℤ, g₁ l| ≤ 4 := by
    have htri := abs_add_le ((∑' l : ℤ, g₁ l) - g₁ 0) (g₁ 0)
    rw [sub_add_cancel] at htri
    linarith
  have htri₂ : |∑' l : ℤ, g₂ l| ≤ 4 := by
    have htri := abs_add_le ((∑' l : ℤ, g₂ l) - g₂ 0) (g₂ 0)
    rw [sub_add_cancel] at htri
    linarith
  exact ⟨htri₁, hb1 m, htri₂, hb2 m⟩

/-- Conversion of secondary scale errors to multiples of `logQ2 Fq r / (logQ Fq r) ^ 2`. -/
lemma error_terms_to_L_sq {r : ℝ} (hs : ScaleProps Fq r) :
    (logQ Fq r) ^ 3 * (Nat.card Fq : ℝ) ^ (-(1 / 4 : ℝ) * logQ Fq r) ≤
        (12 / Real.log (Nat.card Fq : ℝ)) ^ 3 ∧
      ((Nat.card Fq : ℝ) ^ degM Fq r)⁻¹ ≤ (Nat.card Fq : ℝ) * (logQ Fq r / 2)⁻¹ ∧
      r ^ ((2 : ℝ) / 3) ≤ r * (logQ2 Fq r / (logQ Fq r) ^ 2) *
        (9 / Real.log (Nat.card Fq : ℝ)) ^ 3 ∧
      r ^ (-((1 : ℝ) / 3)) ≤ (logQ2 Fq r / (logQ Fq r) ^ 2) *
        (9 / Real.log (Nat.card Fq : ℝ)) ^ 3 ∧
      (Nat.card Fq : ℝ) ^ (-(1 / 4 : ℝ) * logQ Fq r) * logQ2 Fq r / logQ Fq r ≤
        (12 / Real.log (Nat.card Fq : ℝ)) ^ 3 * (logQ2 Fq r / (logQ Fq r) ^ 2) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set L : ℝ := logQ Fq r
  have hq2 : 2 ≤ q := card_fq_ge_two
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := log_card_fq_pos'
  have hL_pos : 0 < L := by linarith [hs.hL216]
  have hr_pos : 0 < r := hs.hr0
  have hL_ge : 1 ≤ logQ2 Fq r * L := by nlinarith [hs.hl2_ge2, hs.hL216]
  have hcube13 : L ^ 3 * r ^ (-((1 : ℝ) / 3)) ≤ (9 / Real.log q) ^ 3 :=
    (logQ_cube_mul_rpow_le (Fq := Fq) (by linarith [hs.hr8])
      (by norm_num : (0 : ℝ) < 1 / 3)).trans_eq (by congr 1; ring)
  have hr13_bd : r ^ (-((1 : ℝ) / 3)) ≤ (logQ2 Fq r / L ^ 2) * (9 / Real.log q) ^ 3 := by
    have h3 : r ^ (-((1 : ℝ) / 3)) ≤ (9 / Real.log q) ^ 3 / L ^ 3 :=
      (le_div_iff₀ (pow_pos hL_pos 3)).mpr (by linarith)
    calc r ^ (-((1 : ℝ) / 3)) ≤ (9 / Real.log q) ^ 3 / L ^ 3 := h3
      _ ≤ (logQ2 Fq r * L) * ((9 / Real.log q) ^ 3 / L ^ 3) :=
          le_mul_of_one_le_left (by positivity) hL_ge
      _ = (logQ2 Fq r / L ^ 2) * (9 / Real.log q) ^ 3 := by field_simp [hL_pos.ne']
  have hExp1 : L ^ 3 * q ^ (-(1 / 4 : ℝ) * L) ≤ (12 / Real.log q) ^ 3 := by
    set u : ℝ := (1 / 4 : ℝ) * Real.log q * L
    have hu_pos : 0 ≤ u := mul_nonneg (mul_nonneg (by positivity) hlq.le) hL_pos.le
    have hexp_u : Real.exp u = q ^ ((1 / 4 : ℝ) * L) := by
      rw [Real.rpow_def_of_pos hq0]; dsimp only [u]; congr 1; ring
    have hprod : q ^ ((1 / 4 : ℝ) * L) * q ^ (-(1 / 4 : ℝ) * L) = 1 := by
      rw [← Real.rpow_add hq0, show (1 / 4 : ℝ) * L + -(1 / 4 : ℝ) * L = 0 by ring, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_right ((cube_div_27_le_exp hu_pos).trans_eq hexp_u)
      (Real.rpow_nonneg hq0.le (-(1 / 4 : ℝ) * L))
    rw [hprod, show (u ^ 3 / 27) * q ^ (-(1 / 4 : ℝ) * L) =
      ((Real.log q / 12) ^ 3) * (L ^ 3 * q ^ (-(1 / 4 : ℝ) * L)) by dsimp only [u]; ring] at hmul
    have hc_pos : 0 < (Real.log q / 12) ^ 3 := pow_pos (div_pos hlq (by norm_num)) 3
    rw [← le_div_iff₀' hc_pos] at hmul
    exact hmul.trans_eq (by field_simp [hlq.ne'])
  have hExp2 : (q ^ degM Fq r)⁻¹ ≤ q * (L / 2)⁻¹ := by
    have hinv : (q * q ^ degM Fq r)⁻¹ ≤ (L / 2)⁻¹ :=
      inv_anti₀ (by positivity) ((by linarith [hs.hL_le_2k] : L / 2 ≤ (degK Fq r : ℝ)).trans
        hs.hk_lt_qm1.le)
    calc (q ^ degM Fq r)⁻¹ = q * (q * q ^ degM Fq r)⁻¹ := by field_simp [hq0.ne']
      _ ≤ q * (L / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hq0.le
  have hr23 : r ^ ((2 : ℝ) / 3) ≤ r * (logQ2 Fq r / L ^ 2) * (9 / Real.log q) ^ 3 := by
    have hpow : r ^ ((2 : ℝ) / 3) = r * r ^ (-((1 : ℝ) / 3)) := by
      rw [show (2 : ℝ) / 3 = 1 + -((1 : ℝ) / 3) by norm_num, Real.rpow_add hr_pos, Real.rpow_one]
    exact hpow ▸ (mul_le_mul_of_nonneg_left hr13_bd hr_pos.le).trans_eq (by ring)
  have hExp1_mul : q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L ≤
      (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) := by
    have h1 : q ^ (-(1 / 4 : ℝ) * L) ≤ (12 / Real.log q) ^ 3 / L ^ 3 :=
      (le_div_iff₀ (pow_pos hL_pos 3)).mpr (by linarith)
    have hl2_nn : 0 ≤ logQ2 Fq r := by linarith [hs.hl2_ge2]
    calc q ^ (-(1 / 4 : ℝ) * L) * logQ2 Fq r / L
        ≤ ((12 / Real.log q) ^ 3 / L ^ 3) * logQ2 Fq r / L := by gcongr
      _ = (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) / L ^ 2 := by
          field_simp [hL_pos.ne']
      _ ≤ (12 / Real.log q) ^ 3 * (logQ2 Fq r / L ^ 2) :=
          div_le_self (by positivity) (by nlinarith [hs.hL216])
  exact ⟨hExp1, hExp2, hr23, hr13_bd, hExp1_mul⟩

/-- Replacement error from `∑_{|l|≤m} g l / k` to `S / logQ Fq r`. -/
lemma one_sub_k_inv_series_to_G {r : ℝ} (hs : ScaleProps Fq r) {S : ℝ} {g : ℤ → ℝ}
    (hg_sum : |S| ≤ 4)
    (hg_tail : |S - ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ), g l| ≤
      3 * ((Nat.card Fq : ℝ) ^ degM Fq r)⁻¹) :
    |∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ), g l / (degK Fq r : ℝ) -
        S / logQ Fq r| ≤ (12 * (Nat.card Fq : ℝ) + 8) / (logQ Fq r) ^ 2 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set L : ℝ := logQ Fq r
  set k : ℕ := degK Fq r
  have hq0 : (0 : ℝ) < q := by linarith [card_fq_ge_two (Fq := Fq)]
  have hL_pos : 0 < L := by linarith [hs.hL216]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := hs.hk216; omega : 0 < k)
  have hExp2 := (error_terms_to_L_sq hs).2.1
  have hk_L2 : L / 2 ≤ (k : ℝ) := by linarith [hs.hL_le_2k]
  have h1 : |(∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ), g l) / (k : ℝ) - S / (k : ℝ)| ≤
      (12 * q) / L ^ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hk_pos, abs_sub_comm]
    calc |S - ∑ l ∈ Finset.Icc (-(degM Fq r : ℤ)) (degM Fq r : ℤ), g l| / (k : ℝ)
        ≤ (3 * (q ^ degM Fq r)⁻¹) / (L / 2) :=
          div_le_div₀ (by positivity) hg_tail (by positivity) hk_L2
      _ ≤ (3 * (q * (L / 2)⁻¹)) / (L / 2) := by
          have : 0 < L / 2 := by positivity
          dsimp only [q, L]; gcongr
      _ = (12 * q) / L ^ 2 := by field_simp [hL_pos.ne']; ring
  have h2 : |S / (k : ℝ) - S / L| ≤ 8 / L ^ 2 := by
    have heq : S / (k : ℝ) - S / L = S * ((L - (k : ℝ)) / ((k : ℝ) * L)) := by
      field_simp [hk_pos.ne', hL_pos.ne']
    rw [heq, abs_mul, abs_div, abs_of_nonneg (sub_nonneg.mpr hs.hk_le_L),
      abs_of_pos (mul_pos hk_pos hL_pos)]
    have hL_k1 : L - (k : ℝ) ≤ 1 := by linarith [hs.hL_lt_k1]
    have hden : L ^ 2 / 2 ≤ (k : ℝ) * L := by nlinarith [hs.hL_le_2k]
    exact (mul_le_mul hg_sum (div_le_div₀ zero_le_one hL_k1 (by positivity) hden)
      (div_nonneg (sub_nonneg.mpr hs.hk_le_L) (by positivity)) (by positivity)).trans_eq (by ring)
  rw [← Finset.sum_div]
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Quadratic remainder sum over `degM0 Fq r < deg P ≤ degK Fq r`. -/
lemma sum_quad_Mk_le {r : ℝ} (hs : ScaleProps Fq r) :
    ∑ P ∈ monicIrredUpTo Fq (degK Fq r),
      (if degM0 Fq r < P.1.natDegree then
        |-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - (polyNorm P.1 : ℝ)⁻¹| else 0) ≤
      4 * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [card_fq_ge_two (Fq := Fq)]
  have hle : ∀ P ∈ monicIrredUpTo Fq (degK Fq r),
      (if degM0 Fq r < P.1.natDegree then
        |-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) - (polyNorm P.1 : ℝ)⁻¹| else 0) ≤
      2 * (if degM0 Fq r < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) := fun P _ => by
    split_ifs with hM
    · have hpinv := inv_polyNorm_pos_and_le_half P
      have hnl := neg_log_one_sub_sub_self_le hpinv.1.le hpinv.2
      rw [abs_of_nonneg hnl.1]; exact hnl.2
    · simp
  calc ∑ P ∈ monicIrredUpTo Fq (degK Fq r), _
      ≤ 2 * ∑ P ∈ monicIrredUpTo Fq (degK Fq r),
          (if degM0 Fq r < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) :=
        (Finset.sum_le_sum hle).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑' P : MonicIrred Fq,
          (if degM0 Fq r < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) := by
        gcongr
        exact (tsum_split_monicIrredUpTo (summable_polyNorm_inv_sq_monicIrred (Fq := Fq))
          (degM0 Fq r)).sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
    _ ≤ 2 * (2 * ((Nat.card Fq : ℝ) ^ degM0 Fq r)⁻¹) := by
        gcongr; exact tsum_monicIrred_tail_pow_inv_sq_le (degM0 Fq r)
    _ ≤ 2 * (2 * ((Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)))) := by gcongr; exact hs.hqM_inv
    _ = 4 * (Nat.card Fq : ℝ) * r ^ (-((2 : ℝ) / 3)) := by ring

end AsympExpansion

end Papers.arxiv_1804_09847
