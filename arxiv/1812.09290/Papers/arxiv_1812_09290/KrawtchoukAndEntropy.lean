module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk
public import Papers.arxiv_1812_09290.BinaryEntropyBounds
public import Papers.arxiv_1812_09290.LovaszTheta
public import Papers.arxiv_1812_09290.QuantumProtocols

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.InformationTheory.Coding.CoveringRate
import PaperLib.InformationTheory.Coding.LinearProgrammingBound.TridiagonalPerron

/-!
# Krawtchouk Polynomials, Levenshtein's Theorem, and `H(n, d)` Spectrum (Section 3.2)

This module formalizes the coding-theoretic and spectral ingredients of Section 3.2 of Briët,
Buhrman, Leung, Piovesan, and Speelman, *Round elimination in exact communication complexity*
(`arXiv:1812.09290`):

## Main definitions

* `Papers.arxiv_1812_09290.binaryKrawtchoukPoly`: the binary Krawtchouk polynomial
  `K_d^n ∈ ℝ[X]` of degree `d` (`eq:Krawtchouk`).

## Main results

* `Papers.arxiv_1812_09290.krawtchouk_orthogonality` (`eq:kraw-orth`): binary Krawtchouk
  orthogonality relation.
* `Papers.arxiv_1812_09290.levenshtein_krawtchouk_roots` (`thm:lev`): `K_d^n` has `d` distinct
  real roots and its smallest root equals
  `n / 2 - max_{‖z‖ = 1} ∑_{i=0}^{d-2} z_i z_{i+1} √((i + 1)(n - i))`.
* `Papers.arxiv_1812_09290.krawtchouk_smallest_root_mem_Icc` (`cor:kraw-roughbound`): for
  `1 ≤ d < n / 2`, the smallest root of `K_d^n` lies in `[n / 2 - √((n - d) d), n / 2]`.
* `Papers.arxiv_1812_09290.hammingDistGraph_minAdjEigenvalue_bound` (`lem:small-eig`): upper
  bound on `|λ_min(H(n, d))|` for even `0 < d < n / 2`.
* `Papers.arxiv_1812_09290.orthogonalRank_hammingDistGraph_exp_lower` and
  `Papers.arxiv_1812_09290.oneRoundQuantumCC_hammingDistGraph_quarter_linear`
  (`thm:xi-smaller12`): exponential lower bound on `ξ(H(n, d))` and linear `Ω(n)` lower bound on
  the one-round quantum communication complexity of `PEQ-(n, n/4)`.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix Polynomial Real
open scoped BigOperators

/-- Helper: `log 2 ∈ (0.69, 0.70)`. -/
private theorem log_two_bounds : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.70 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-! ### 2. Binary Krawtchouk Polynomials, Orthogonality, and Levenshtein's Theorem -/

section KrawtchoukPolynomials

/-- Falling-factorial binomial polynomial `X * (X - 1) * ... * (X - j + 1) / j!` in `ℝ[X]`. -/
noncomputable def choosePoly (j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((j.factorial : ℝ)⁻¹) *
    ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

private theorem choosePoly_eval_natCast (j m : ℕ) :
    (choosePoly j).eval (m : ℝ) = (m.choose j : ℝ) := by
  simp only [choosePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  have hprod : (∏ i ∈ Finset.range j, ((m : ℝ) - (i : ℝ))) = (m.descFactorial j : ℝ) := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hkm : k ≤ m
      · rw [Nat.cast_mul, Nat.cast_sub hkm]; ring
      · have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h0' : m.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [Nat.descFactorial_succ] at h0'
        rw [h0]; simp
  rw [hprod, Nat.choose_eq_descFactorial_div_factorial]
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hdvd : j.factorial ∣ m.descFactorial j := Nat.factorial_dvd_descFactorial m j
  rw [Nat.cast_div hdvd hfac]
  field_simp [hfac]

private theorem choosePoly_natDegree (j : ℕ) : (choosePoly j).natDegree = j := by
  have hfac : ((j.factorial : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  have hdeg : (∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))).natDegree = j := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  rw [choosePoly, Polynomial.natDegree_C_mul hfac, hdeg]

private theorem choosePoly_leadingCoeff (j : ℕ) :
    (choosePoly j).leadingCoeff = (j.factorial : ℝ)⁻¹ := by
  have hmonic : (∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  rw [choosePoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff,
    mul_one]

private theorem natDegree_C_mul_X_add_C {a b : ℝ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have hlt : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]; exact Nat.zero_lt_one
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]

private theorem leadingCoeff_C_mul_X_add_C {a b : ℝ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have hlt : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]; exact Nat.zero_lt_one
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt),
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]

/-- The degree-`d` binary Krawtchouk polynomial `K_d^n ∈ ℝ[X]` (`eq:Krawtchouk`). -/
noncomputable def binaryKrawtchoukPoly (n d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j *
      (choosePoly (d - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)

/-- `binaryKrawtchoukPoly n d` agrees with `Real.krawtchoukEval 2 n d w` at all integers `w ≤ n`. -/
theorem binaryKrawtchoukPoly_eval_natCast {n d w : ℕ} (hw : w ≤ n) :
    (binaryKrawtchoukPoly n d).eval (w : ℝ) = Real.krawtchoukEval 2 n d w := by
  rw [binaryKrawtchoukPoly, ← Polynomial.coe_evalRingHom, map_sum, Real.krawtchoukEval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, choosePoly_eval_natCast]
  have hsub : (n : ℝ) - (w : ℝ) = ((n - w : ℕ) : ℝ) := (Nat.cast_sub hw).symm
  rw [hsub, choosePoly_eval_natCast]
  norm_num

/-- The degree-`d` binary Krawtchouk polynomial has `coeff d = (-2)^d / d!` and `natDegree = d`. -/
theorem binaryKrawtchoukPoly_coeff_top (n d : ℕ) :
    (binaryKrawtchoukPoly n d).coeff d = (-2 : ℝ) ^ d / (d.factorial : ℝ) := by
  rw [binaryKrawtchoukPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j *
        (choosePoly (d - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).coeff d =
      (-1 : ℝ) ^ d / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let Q := (choosePoly (d - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)
    have hlin : Polynomial.C (n : ℝ) - Polynomial.X =
        Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C (n : ℝ) := by
      simp only [map_neg, map_one]; ring
    have hdeg_lin : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree = 1 := by
      rw [hlin, natDegree_C_mul_X_add_C (by norm_num)]
    have hlc_lin : (Polynomial.C (n : ℝ) - Polynomial.X).leadingCoeff = -1 := by
      rw [hlin, leadingCoeff_C_mul_X_add_C (by norm_num)]
    have hdegQ : Q.natDegree = d - j := by
      dsimp [Q]
      rw [Polynomial.natDegree_comp, choosePoly_natDegree, hdeg_lin, mul_one]
    have hlcQ : Q.leadingCoeff = ((d - j).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (d - j) := by
      dsimp [Q]
      rw [Polynomial.leadingCoeff_comp (by rw [hdeg_lin]; omega), choosePoly_leadingCoeff,
        hlc_lin, choosePoly_natDegree]
    have hdegP : (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j).natDegree = j := by
      rw [Polynomial.natDegree_C_mul (pow_ne_zero j (by norm_num)), choosePoly_natDegree]
    have hlcP : (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j).leadingCoeff =
        (-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, choosePoly_leadingCoeff]
    have hP_ne : Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (by
        rw [hlcP]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num))
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
    have hQ_ne : Q ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (by
        rw [hlcQ]
        exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          (pow_ne_zero _ (by norm_num)))
    have hdeg_mul : (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j * Q).natDegree = d := by
      rw [Polynomial.natDegree_mul hP_ne hQ_ne, hdegP, hdegQ]; omega
    have hcoeff : (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j * Q).coeff d =
        (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j).leadingCoeff * Q.leadingCoeff := by
      rw [← hdeg_mul, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
    change (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j * Q).coeff d = _
    rw [hcoeff, hlcP, hlcQ]
    have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (d - j) = (-1 : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hjd]
    calc
      (-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ * (((d - j).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (d - j))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (d - j)) *
              ((j.factorial : ℝ)⁻¹ * ((d - j).factorial : ℝ)⁻¹) := by ring
      _ = (-1 : ℝ) ^ d / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
            rw [hpow, ← mul_inv, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hsum : (∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ)) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  calc
    ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ d / ((j.factorial : ℝ) * ((d - j).factorial : ℝ))
        = ((-1 : ℝ) ^ d / (d.factorial : ℝ)) * ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch := Nat.choose_mul_factorial_mul_factorial hjd
          have hchR : (d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ) =
              (d.factorial : ℝ) := by exact_mod_cast hch
          have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hdjf : ((d - j).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - j))
          rw [← hchR]
          have hch_ne : (d.choose j : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hjd).ne'
          field_simp [hch_ne, hjf, hdjf]
    _ = (-2 : ℝ) ^ d / (d.factorial : ℝ) := by
          rw [hsum, show (-2 : ℝ) ^ d = (-1 : ℝ) ^ d * (2 : ℝ) ^ d by rw [← mul_pow]; norm_num]
          ring

/-- `binaryKrawtchoukPoly n d` has degree `d` and is nonzero. -/
theorem binaryKrawtchoukPoly_natDegree (n d : ℕ) : (binaryKrawtchoukPoly n d).natDegree = d := by
  have hle : (binaryKrawtchoukPoly n d).natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg_lin : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree = 1 := by
      have : Polynomial.C (n : ℝ) - Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X +
          Polynomial.C (n : ℝ) := by simp only [map_neg, map_one]; ring
      rw [this, natDegree_C_mul_X_add_C (by norm_num)]
    calc
      (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j *
          (choosePoly (d - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree
          ≤ (Polynomial.C ((-1 : ℝ) ^ j) * choosePoly j).natDegree +
              ((choosePoly (d - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ j + (d - j) := by
            rw [Polynomial.natDegree_C_mul (pow_ne_zero j (by norm_num)), choosePoly_natDegree,
              Polynomial.natDegree_comp, choosePoly_natDegree, hdeg_lin, mul_one]
      _ = d := Nat.add_sub_of_le hjd
  have hne : (binaryKrawtchoukPoly n d).coeff d ≠ 0 := by
    rw [binaryKrawtchoukPoly_coeff_top]
    exact div_ne_zero (pow_ne_zero d (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

theorem binaryKrawtchoukPoly_ne_zero (n d : ℕ) : binaryKrawtchoukPoly n d ≠ 0 := by
  intro h0
  have := binaryKrawtchoukPoly_coeff_top n d
  rw [h0, Polynomial.coeff_zero] at this
  exact (div_ne_zero (pow_ne_zero d (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))) this.symm

/-- Polynomial three-term recurrence for `binaryKrawtchoukPoly` (`k < n`). -/
theorem binaryKrawtchoukPoly_three_term {n k : ℕ} (hk : k < n) :
    (Polynomial.C (n : ℝ) - Polynomial.C 2 * Polynomial.X) * binaryKrawtchoukPoly n k =
      Polynomial.C ((k : ℝ) + 1) * binaryKrawtchoukPoly n (k + 1) +
        if k = 0 then 0
        else Polynomial.C ((n - k + 1 : ℕ) : ℝ) * binaryKrawtchoukPoly n (k - 1) := by
  set L := (Polynomial.C (n : ℝ) - Polynomial.C 2 * Polynomial.X) * binaryKrawtchoukPoly n k
  set R := Polynomial.C ((k : ℝ) + 1) * binaryKrawtchoukPoly n (k + 1) +
    if k = 0 then 0 else Polynomial.C ((n - k + 1 : ℕ) : ℝ) * binaryKrawtchoukPoly n (k - 1)
  have hdegL : L.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.C (n : ℝ) - Polynomial.C 2 * Polynomial.X).natDegree ≤ 1 := by
      have : Polynomial.C (n : ℝ) - Polynomial.C 2 * Polynomial.X =
          Polynomial.C (-2 : ℝ) * Polynomial.X + Polynomial.C (n : ℝ) := by
        simp only [map_neg, map_ofNat]; ring
      rw [this, natDegree_C_mul_X_add_C (by norm_num)]
    rw [binaryKrawtchoukPoly_natDegree]
    omega
  have hdegR : R.natDegree ≤ k + 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C_mul (by positivity), binaryKrawtchoukPoly_natDegree]
    · split_ifs
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, binaryKrawtchoukPoly_natDegree]; omega)
  have heval : ∀ w ∈ Finset.range (n + 1), (L - R).eval (w : ℝ) = 0 := by
    intro w hw
    have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have h3 := Real.krawtchoukEval_three_term 2 hk.le hwn
    simp only [L, R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, binaryKrawtchoukPoly_eval_natCast hwn]
    split_ifs with hk0
    · subst hk0
      simp only [Nat.cast_zero, zero_add, Real.krawtchoukEval_zero_deg, mul_one,
        Polynomial.eval_zero, add_zero, ↓reduceIte] at h3 ⊢
      norm_num at h3
      linarith
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, binaryKrawtchoukPoly_eval_natCast hwn]
      simp only [hk0, ↓reduceIte] at h3
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      have h22 : (2 : ℝ) - 2 = 0 := by norm_num
      rw [h21, h22] at h3
      linarith
  by_contra hne
  have hsub_ne : L - R ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_sub : (L - R).natDegree ≤ k + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdegL hdegR)
  have hroots :
      ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)).card ≤ (L - R).roots.toFinset.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot]
    exact heval w hw
  have hcard_img : ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)).card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard_roots : (L - R).roots.toFinset.card ≤ (L - R).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  omega

/-- Symmetry of `binaryKrawtchoukPoly n d` around `n / 2` when `d` is even. -/
theorem binaryKrawtchoukPoly_eval_sub {n d : ℕ} (hd : Even d) (x : ℝ) :
    (binaryKrawtchoukPoly n d).eval ((n : ℝ) - x) = (binaryKrawtchoukPoly n d).eval x := by
  unfold binaryKrawtchoukPoly
  simp_rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
  have hsub : (n : ℝ) - ((n : ℝ) - x) = x := by ring
  simp_rw [hsub]
  rw [← Finset.sum_range_reflect (fun j ↦ (-1 : ℝ) ^ j * (choosePoly j).eval x *
    (choosePoly (d - j)).eval ((n : ℝ) - x)) (d + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : d + 1 - 1 - j = d - j := by omega
  have h2 : d - (d - j) = j := by omega
  rw [h1, h2]
  obtain ⟨m, rfl⟩ := hd
  have hsign : (-1 : ℝ) ^ (m + m - j) = (-1 : ℝ) ^ j := by
    have : (m + m - j) + j = 2 * m := by omega
    have hmul : (-1 : ℝ) ^ (m + m - j) * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, this, pow_mul]; norm_num
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] at hmul ⊢ <;> linarith
  rw [hsign]; ring

/-- Walsh–Hadamard character `χ_a(x) = (-1)^{a · x}` on `{0, 1}^n`. -/
def walshChar {n : ℕ} (a x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if a i && x i then -1 else 1

/-- Orthogonality of Walsh characters on `{0, 1}^n`. -/
theorem sum_walshChar_mul {n : ℕ} (a b : Fin n → Bool) :
    ∑ x : Fin n → Bool, walshChar a x * walshChar b x = if a = b then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ x : Fin n → Bool, walshChar a x * walshChar b x =
      ∏ i : Fin n, if (xor (a i) (b i)) && x i then (-1 : ℝ) else 1 := fun x ↦ by
    rw [walshChar, walshChar, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases a i <;> cases b i <;> cases x i <;> norm_num
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (bit : Bool) ↦
    if (xor (a i) (b i)) && bit then (-1 : ℝ) else 1]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    simp [Finset.prod_const]
  · simp only [hab, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ b i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases ha : a i₀ <;> cases hb : b i₀ <;> simp [ha, hb] at hi₀ ⊢

/-- The Walsh character `χ_a` is an eigenvector of the adjacency matrix of `H(n, d)` with
eigenvalue `K_d^n(wt(a))` (for `1 ≤ d ≤ n`). -/
theorem adjMatrix_hammingDistGraph_mulVec_walshChar {n d : ℕ} (hd : 1 ≤ d) (a : Fin n → Bool) :
    (hammingDistGraph n d).adjMatrix ℝ *ᵥ walshChar a =
      Real.krawtchoukEval 2 n d (Finset.univ.filter fun i : Fin n ↦ a i = true).card •
        walshChar a := by
  classical
  ext x
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Real.krawtchoukEval_eq_sum_powersetCard 2 d _ a rfl]
  have h1 : (∑ y : Fin n → Bool, (hammingDistGraph n d).adjMatrix ℝ x y * walshChar a y) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        walshChar a (fun i ↦ if i ∈ S then !x i else x i) := by
    have hfilt : (∑ y : Fin n → Bool, (hammingDistGraph n d).adjMatrix ℝ x y * walshChar a y) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ hammingDist x y = d), walshChar a y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : hammingDist x y = d
      · have hadj : (hammingDistGraph n d).Adj x y := (hammingDistGraph_adj_of_pos (by omega)).mpr h
        simp [SimpleGraph.adjMatrix_apply, hadj, h]
      · have hadj : ¬ (hammingDistGraph n d).Adj x y := fun ha ↦ h ha.2
        simp [SimpleGraph.adjMatrix_apply, hadj, h]
    rw [hfilt]
    refine Finset.sum_bij (fun y _ ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ y i)
      (fun y hy ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun y₁ _ y₂ _ h ↦ funext fun i ↦ by
        have hi : (x i ≠ y₁ i) ↔ (x i ≠ y₂ i) := by simpa using congrArg (i ∈ ·) h
        cases hx : x i <;> cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp [hx, hy1, hy2] at hi ⊢)
      (fun S hS ↦ ⟨fun i ↦ if i ∈ S then !x i else x i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hf : (Finset.univ.filter fun i : Fin n ↦ x i ≠ if i ∈ S then !x i else x i) = S := by
            ext i; by_cases hi : i ∈ S <;> cases x i <;> simp [hi]
          rw [hammingDist, hf, (Finset.mem_powersetCard.mp hS).2]⟩,
        by ext i; by_cases hi : i ∈ S <;> cases x i <;> simp [hi]⟩)
      (fun y _ ↦ by
        congr 1; funext i
        cases hx : x i <;> cases hy : y i <;> simp [hx, hy])
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [walshChar, walshChar]
  have hmul : (∏ i ∈ S, if a i then (-1 : ℝ) else 2 - 1) =
      ∏ i : Fin n, if i ∈ S then (if a i then (-1 : ℝ) else 1) else 1 := by
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
    refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]; cases a i <;> norm_num
  rw [hmul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> cases ha : a i <;> cases hx : x i <;> norm_num [hi, ha, hx]

/-- **Binary Krawtchouk orthogonality relation** (`eq:kraw-orth`):
`∑_{x=0}^n n.choose x * K_d^n(x) * K_{d'}^n(x) = δ_{d, d'} * n.choose d * 2 ^ n`. -/
theorem krawtchouk_orthogonality {n d d' : ℕ} :
    ∑ x ∈ Finset.range (n + 1),
      (n.choose x : ℝ) * Real.krawtchoukEval 2 n d x * Real.krawtchoukEval 2 n d' x =
    if d = d' then (n.choose d : ℝ) * (2 : ℝ) ^ n else 0 := by
  classical
  -- Express `∑_{a ∈ {0,1}^n} K_d^n(wt(a)) K_{d'}^n(wt(a))` in two ways via `powersetCard`.
  have hlhs : (∑ a : Fin n → Bool,
      Real.krawtchoukEval 2 n d (Finset.univ.filter fun i : Fin n ↦ a i = true).card *
      Real.krawtchoukEval 2 n d' (Finset.univ.filter fun i : Fin n ↦ a i = true).card) =
      ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * Real.krawtchoukEval 2 n d x * Real.krawtchoukEval 2 n d' x := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun a : Fin n → Bool ↦ (Finset.univ.filter fun i : Fin n ↦ a i = true).card)
      (t := Finset.range (n + 1)) (fun a _ ↦ Finset.mem_range.mpr (by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ a i = true)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hcard : (Finset.univ.filter fun a : Fin n → Bool ↦
        (Finset.univ.filter fun i : Fin n ↦ a i = true).card = x).card = n.choose x := by
      have hbij : (Finset.univ.filter fun a : Fin n → Bool ↦
          (Finset.univ.filter fun i : Fin n ↦ a i = true).card = x).card =
          ((Finset.univ : Finset (Fin n)).powersetCard x).card :=
        Finset.card_bij (fun a _ ↦ Finset.univ.filter fun i : Fin n ↦ a i = true)
          (fun a ha ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun a₁ _ a₂ _ h ↦ funext fun i ↦ by
            have hi : (a₁ i = true) ↔ (a₂ i = true) := by simpa using congrArg (i ∈ ·) h
            cases h1 : a₁ i <;> cases h2 : a₂ i <;> simp [h1, h2] at hi ⊢)
          (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hf : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
                ext i; simp
              rw [hf, (Finset.mem_powersetCard.mp hS).2]⟩, by ext i; simp⟩)
      simpa [Finset.card_powersetCard, Fintype.card_fin] using hbij
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦
        (Finset.univ.filter fun i : Fin n ↦ a i = true).card = x),
        Real.krawtchoukEval 2 n d (Finset.univ.filter fun i : Fin n ↦ a i = true).card *
        Real.krawtchoukEval 2 n d' (Finset.univ.filter fun i : Fin n ↦ a i = true).card =
        Real.krawtchoukEval 2 n d x * Real.krawtchoukEval 2 n d' x := fun a ha ↦ by
      rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
  rw [← hlhs]
  have hexp : ∀ a : Fin n → Bool,
      Real.krawtchoukEval 2 n d (Finset.univ.filter fun i : Fin n ↦ a i = true).card *
      Real.krawtchoukEval 2 n d' (Finset.univ.filter fun i : Fin n ↦ a i = true).card =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d',
          walshChar (fun i ↦ decide (i ∈ S)) a * walshChar (fun i ↦ decide (i ∈ T)) a := fun a ↦ by
    rw [Real.krawtchoukEval_eq_sum_powersetCard 2 d _ a rfl,
      Real.krawtchoukEval_eq_sum_powersetCard 2 d' _ a rfl, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    have hW : ∀ U : Finset (Fin n),
        (∏ i ∈ U, if a i then (-1 : ℝ) else 2 - 1) = walshChar (fun i ↦ decide (i ∈ U)) a :=
      fun U ↦ by
        rw [walshChar]
        have : (∏ i ∈ U, if a i then (-1 : ℝ) else 2 - 1) =
            ∏ i : Fin n, if i ∈ U then (if a i then (-1 : ℝ) else 1) else 1 := by
          rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.prod_congr rfl fun i _ ↦ by norm_num
        rw [this]
        refine Finset.prod_congr rfl fun i _ ↦ by
          by_cases hi : i ∈ U <;> cases a i <;> simp [hi]
    rw [hW S, hW T]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  trans ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d',
        ∑ a : Fin n → Bool,
          walshChar (fun i ↦ decide (i ∈ S)) a * walshChar (fun i ↦ decide (i ∈ T)) a
  · refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
  simp_rw [sum_walshChar_mul]
  have hdec : ∀ S T : Finset (Fin n),
      ((fun i ↦ decide (i ∈ S)) = (fun i ↦ decide (i ∈ T))) ↔ S = T := fun S T ↦ by
    constructor
    · intro h; ext i; simpa using congrFun h i
    · rintro rfl; rfl
  simp_rw [hdec]
  by_cases hdd : d = d'
  · subst hdd
    simp only [↓reduceIte]
    have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          if S = T then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n := fun S hS ↦ by
      rw [Finset.sum_eq_single S
        (fun T _ hT ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hT) (fun h ↦ absurd hS h)]
      simp only [↓reduceIte]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · simp only [hdd, ↓reduceIte]
    refine Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun T hT ↦ ?_
    have hne : S ≠ T := fun h ↦ by
      subst h
      exact hdd ((Finset.mem_powersetCard.mp hS).2.symm.trans (Finset.mem_powersetCard.mp hT).2)
    simp only [hne, ↓reduceIte]

/-- Every eigenvalue of `hammingDistGraph n d` (`1 ≤ d ≤ n`) equals `K_d^n(w)` for some `w ≤ n`. -/
theorem exists_krawtchouk_eq_minAdjEigenvalue {n d : ℕ} (hd1 : 1 ≤ d) :
    ∃ w ≤ n, minAdjEigenvalue (hammingDistGraph n d) = Real.krawtchoukEval 2 n d w := by
  classical
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_eigenvector_minAdjEigenvalue (hammingDistGraph n d)
  -- Since `{walshChar a}` spans `ℝ^{2^n}`, `v` has nonzero inner product with some `walshChar a`.
  have hex : ∃ a : Fin n → Bool, walshChar a ⬝ᵥ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hv0 : ∀ x : Fin n → Bool, v x = 0 := fun x ↦ by
      have hsum : ∑ a : Fin n → Bool, walshChar a x * (walshChar a ⬝ᵥ v) = (2 : ℝ) ^ n * v x := by
        simp only [dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : ∀ y : Fin n → Bool,
            ∑ a : Fin n → Bool, walshChar a x * (walshChar a y * v y) =
            (∑ a : Fin n → Bool, walshChar x a * walshChar y a) * v y := fun y ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hsym : ∀ u w : Fin n → Bool, walshChar u w = walshChar w u := fun u w ↦ by
            simp only [walshChar]; refine Finset.prod_congr rfl fun i _ ↦ by
              cases u i <;> cases w i <;> rfl
          rw [hsym a x, hsym a y]; ring
        simp_rw [hswap, sum_walshChar_mul]
        rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
        simp
      have h0 : ∑ a : Fin n → Bool, walshChar a x * (walshChar a ⬝ᵥ v) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hall a, mul_zero]
      have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
      exact (mul_eq_zero.mp (hsum.symm.trans h0)).resolve_left h2pos
    have hsq : ∑ x : Fin n → Bool, v x ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hv0 x]; norm_num
    linarith
  obtain ⟨a, ha⟩ := hex
  set w := (Finset.univ.filter fun i : Fin n ↦ a i = true).card
  have hw : w ≤ n := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ a i = true)
    simpa [Fintype.card_fin] using this
  refine ⟨w, hw, ?_⟩
  have h1 : walshChar a ⬝ᵥ ((hammingDistGraph n d).adjMatrix ℝ *ᵥ v) =
      minAdjEigenvalue (hammingDistGraph n d) * (walshChar a ⬝ᵥ v) := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul]
  have h2 : walshChar a ⬝ᵥ ((hammingDistGraph n d).adjMatrix ℝ *ᵥ v) =
      Real.krawtchoukEval 2 n d w * (walshChar a ⬝ᵥ v) := by
    have hsym : ((hammingDistGraph n d).adjMatrix ℝ)ᵀ = (hammingDistGraph n d).adjMatrix ℝ :=
      (hammingDistGraph n d).isSymm_adjMatrix
    have hswap : walshChar a ⬝ᵥ ((hammingDistGraph n d).adjMatrix ℝ *ᵥ v) =
        ((hammingDistGraph n d).adjMatrix ℝ *ᵥ walshChar a) ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
    rw [hswap, adjMatrix_hammingDistGraph_mulVec_walshChar hd1 a, smul_dotProduct, smul_eq_mul]
  exact mul_right_cancel₀ ha (h1.symm.trans h2)

/-- Orthonormalized polynomial `P_k(X) = K_k^n(X) / √(n.choose k)`. -/
private noncomputable def krawtchoukOrthoPoly (n k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Real.sqrt (n.choose k : ℝ))⁻¹) * binaryKrawtchoukPoly n k

private theorem krawtchoukOrthoPoly_three_term {n k : ℕ} (hk : k < n) (x : ℝ) :
    ((n : ℝ) - 2 * x) * (krawtchoukOrthoPoly n k).eval x =
      Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ)) * (krawtchoukOrthoPoly n (k + 1)).eval x +
      if k = 0 then 0
      else Real.sqrt ((((k - 1 : ℕ) : ℝ) + 1) * ((n - (k - 1) : ℕ) : ℝ)) *
        (krawtchoukOrthoPoly n (k - 1)).eval x := by
  have h3 := congrArg (Polynomial.eval x) (binaryKrawtchoukPoly_three_term hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, krawtchoukOrthoPoly] at h3 ⊢
  have hck : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  have hck1 : (0 : ℝ) < n.choose (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hsk : (0 : ℝ) < Real.sqrt (n.choose k : ℝ) := Real.sqrt_pos.mpr hck
  have hsk1 : (0 : ℝ) < Real.sqrt (n.choose (k + 1) : ℝ) := Real.sqrt_pos.mpr hck1
  have hratio_succ : ((k : ℝ) + 1) * Real.sqrt (n.choose (k + 1) : ℝ) /
      Real.sqrt (n.choose k : ℝ) = Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ)) := by
    have hch : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast (by linarith [Nat.choose_succ_right_eq n k] :
        (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
    have hsq : (((k : ℝ) + 1) * Real.sqrt (n.choose (k + 1) : ℝ) /
        Real.sqrt (n.choose k : ℝ)) ^ 2 = ((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hck1.le, Real.sq_sqrt hck.le, div_eq_iff hck.ne']
      linear_combination ((k : ℝ) + 1) * hch
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq]
    exact hsq.symm
  have hdiv := congrArg (· / Real.sqrt (n.choose k : ℝ)) h3
  have hlhs : ((n : ℝ) - 2 * x) * ((Real.sqrt (n.choose k : ℝ))⁻¹ *
      (binaryKrawtchoukPoly n k).eval x) =
      ((n : ℝ) - 2 * x) * (binaryKrawtchoukPoly n k).eval x / Real.sqrt (n.choose k : ℝ) := by
    field_simp [hsk.ne']
  rw [hlhs, hdiv]
  split_ifs with hk0
  · subst hk0
    simp only [Polynomial.eval_zero, add_zero] at hdiv ⊢
    rw [← hratio_succ]; field_simp [hsk.ne', hsk1.ne']
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hckp : (0 : ℝ) < n.choose (k - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hskp : (0 : ℝ) < Real.sqrt (n.choose (k - 1) : ℝ) := Real.sqrt_pos.mpr hckp
    have hratio_pred : ((n - k + 1 : ℕ) : ℝ) * Real.sqrt (n.choose (k - 1) : ℝ) /
        Real.sqrt (n.choose k : ℝ) =
        Real.sqrt ((((k - 1 : ℕ) : ℝ) + 1) * ((n - (k - 1) : ℕ) : ℝ)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hch : ((m : ℝ) + 1) * (n.choose (m + 1) : ℝ) =
          ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) := by
        exact_mod_cast (by linarith [Nat.choose_succ_right_eq n m] :
          (m + 1) * n.choose (m + 1) = (n - m) * n.choose m)
      have hsub1 : n - m.succ + 1 = n - m := by omega
      have hsub2 : m.succ - 1 = m := rfl
      rw [hsub2] at hckp
      rw [hsub1, hsub2]
      have hsq : (((n - m : ℕ) : ℝ) * Real.sqrt (n.choose m : ℝ) /
          Real.sqrt (n.choose (m + 1) : ℝ)) ^ 2 = ((m : ℝ) + 1) * ((n - m : ℕ) : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hckp.le, Real.sq_sqrt hck.le, div_eq_iff hck.ne']
        linear_combination -((n - m : ℕ) : ℝ) * hch
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq]
      exact hsq.symm
    simp only [Polynomial.eval_mul, Polynomial.eval_C, add_div]
    rw [← hratio_succ, ← hratio_pred]
    field_simp [hsk.ne', hsk1.ne', hskp.ne']

/-- **Levenshtein's Theorem** (`thm:lev`, Theorem 6.1 of Levenshtein 1995):
for `1 ≤ d ≤ n`, `K_d^n` has `d` distinct real roots, and its smallest root equals
`n / 2 - max_{‖z‖ = 1} ∑_{i=0}^{d-2} z_i z_{i+1} √((i + 1)(n - i))`. -/
theorem levenshtein_krawtchouk_roots {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ (roots : Finset ℝ),
      roots.card = d ∧
      (∀ r, (binaryKrawtchoukPoly n d).IsRoot r ↔ r ∈ roots) ∧
      ∃ rmin ∈ roots,
        (∀ r ∈ roots, rmin ≤ r) ∧
        (∃ z : Fin d → ℝ, (∑ i, z i ^ 2 = 1) ∧
          rmin = (n : ℝ) / 2 - ∑ i : Fin (d - 1),
            z ⟨i.val, by omega⟩ * z ⟨i.val + 1, by omega⟩ *
              Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ))) ∧
        (∀ z : Fin d → ℝ, (∑ i, z i ^ 2 = 1) →
          rmin ≤ (n : ℝ) / 2 - ∑ i : Fin (d - 1),
            z ⟨i.val, by omega⟩ * z ⟨i.val + 1, by omega⟩ *
              Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ))) := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd1)
  have htn : t < n := hdn
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := Real.krawtchoukTruncMatrix 2 n t
  have hMsymm : M.IsHermitian := by
    ext i j; simp [M, Real.krawtchoukTruncMatrix_symm]
  -- Quadratic form of `M` is `2 * ∑_{i=0}^{t-1} z_i z_{i+1} √((i+1)(n-i))`.
  have hquad : ∀ z : Fin (t + 1) → ℝ,
      z ⬝ᵥ (M *ᵥ z) =
        2 * ∑ i : Fin t,
          z ⟨i.val, by omega⟩ * z ⟨i.val + 1, by omega⟩ *
            Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) := fun z ↦ by
    have hM_entry : ∀ i j : Fin (t + 1), M i j =
        (if j.val = i.val + 1 then
          Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ))
        else 0) +
        (if i.val = j.val + 1 then
          Real.sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ))
        else 0) := fun i j ↦ by
      simp only [M, Real.krawtchoukTruncMatrix_def]
      by_cases h0 : i.val = j.val
      · simp only [h0, ↓reduceIte, show j.val ≠ j.val + 1 by omega]; ring
      · by_cases h1 : j.val = i.val + 1
        · simp only [h1, ↓reduceIte, show i.val ≠ i.val + 1 + 1 by omega]; norm_num
        · by_cases h2 : i.val = j.val + 1
          · simp only [h2, ↓reduceIte, show j.val ≠ j.val + 1 + 1 by omega]; norm_num
          · simp only [h0, h1, h2, ↓reduceIte, add_zero]
    rw [dotProduct]
    have hM_mul : ∀ i j : Fin (t + 1), z i * (M i j * z j) =
        z i * ((if j.val = i.val + 1 then
          Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) else 0) * z j) +
        z i * ((if i.val = j.val + 1 then
          Real.sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ)) else 0) * z j) := fun i j ↦ by
      rw [hM_entry i j]; ring
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, hM_mul, Finset.sum_add_distrib]
    have hA : (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        z i * ((if j.val = i.val + 1 then
          Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) else 0) * z j)) =
        ∑ i : Fin t, z ⟨i.val, by omega⟩ * z ⟨i.val + 1, by omega⟩ *
          Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (t + 1), z (Fin.last t) *
          ((if j.val = (Fin.last t).val + 1 then
            Real.sqrt ((((Fin.last t).val : ℝ) + 1) *
              ((n - (Fin.last t).val : ℕ) : ℝ)) else 0) *
            z j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp only [show j.val ≠ (Fin.last t).val + 1 by simp; omega, ↓reduceIte, zero_mul,
            mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i.succ (fun j _ hj ↦ by
        simp only [show j.val ≠ i.castSucc.val + 1 from fun h ↦ hj (Fin.ext (by simpa using h)),
          ↓reduceIte, zero_mul, mul_zero]) (by simp)]
      simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
      change z ⟨i.val, by omega⟩ * (Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) *
        z ⟨i.val + 1, by omega⟩) = _
      ring
    have hB : (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        z i * ((if i.val = j.val + 1 then
          Real.sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ)) else 0) * z j)) =
        ∑ i : Fin t, z ⟨i.val, by omega⟩ * z ⟨i.val + 1, by omega⟩ *
          Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) := by
      rw [Finset.sum_comm, Fin.sum_univ_castSucc]
      have hlast : (∑ i : Fin (t + 1), z i *
          ((if i.val = (Fin.last t).val + 1 then
            Real.sqrt ((((Fin.last t).val : ℝ) + 1) *
              ((n - (Fin.last t).val : ℕ) : ℝ)) else 0) *
            z (Fin.last t))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [show i.val ≠ (Fin.last t).val + 1 by simp; omega, ↓reduceIte, zero_mul,
            mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j.succ (fun i _ hi ↦ by
        simp only [show i.val ≠ j.castSucc.val + 1 from fun h ↦ hi (Fin.ext (by simpa using h)),
          ↓reduceIte, zero_mul, mul_zero]) (by simp)]
      simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
      change z ⟨j.val + 1, by omega⟩ * (Real.sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ)) *
        z ⟨j.val, by omega⟩) = _
      ring
    rw [hA, hB, ← two_mul, Finset.mul_sum]
  -- Every eigenvector `(v, μ)` of `M` satisfies `v k = v 0 * P_k((n - μ) / 2)` and
  -- `K_{t+1}^n((n - μ) / 2) = 0` when `v ≠ 0`.
  have heig_rec : ∀ (v : Fin (t + 1) → ℝ) (μ : ℝ),
      M *ᵥ v = μ • v →
      (∀ k : Fin (t + 1), v k = v 0 * (krawtchoukOrthoPoly n k.val).eval (((n : ℝ) - μ) / 2)) ∧
      v 0 * (krawtchoukOrthoPoly n (t + 1)).eval (((n : ℝ) - μ) / 2) = 0 := by
    intro v μ hv
    set x := ((n : ℝ) - μ) / 2
    have hx : (n : ℝ) - 2 * x = μ := by dsimp [x]; ring
    have hrow : ∀ k : Fin (t + 1),
        (if hlt : k.val < t then
          Real.sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ)) * v ⟨k.val + 1, by omega⟩
        else 0) +
        (if h0 : k.val = 0 then 0 else
          Real.sqrt ((((k.val - 1 : ℕ) : ℝ) + 1) * ((n - (k.val - 1) : ℕ) : ℝ)) *
            v ⟨k.val - 1, by omega⟩) = μ * v k := fun k ↦ by
      have hk := congrFun hv k
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hk
      rw [← hk]
      have hsplit : ∀ j : Fin (t + 1), M k j * v j =
          (if j.val = k.val + 1 then
            Real.sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ)) * v j else 0) +
          (if k.val = j.val + 1 then
            Real.sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ)) * v j else 0) := fun j ↦ by
        simp only [M, Real.krawtchoukTruncMatrix_def]
        by_cases h0 : k.val = j.val
        · simp only [h0, ↓reduceIte, show j.val ≠ j.val + 1 by omega]; ring
        · by_cases h1 : j.val = k.val + 1
          · simp only [h1, ↓reduceIte, show k.val ≠ k.val + 1 + 1 by omega]; norm_num
          · by_cases h2 : k.val = j.val + 1
            · simp only [h2, ↓reduceIte, show j.val ≠ j.val + 1 + 1 by omega]; norm_num
            · simp only [h0, h1, h2, ↓reduceIte]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · split_ifs with hlt
        · rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩
            (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj) (by simp)]
          simp only [↓reduceIte]
        · exact (Finset.sum_eq_zero fun (j : Fin (t + 1)) _ ↦
            ite_eq_right_iff.mpr fun h ↦ by have := j.isLt; omega).symm
      · split_ifs with h0
        · exact (Finset.sum_eq_zero fun (j : Fin (t + 1)) _ ↦
            ite_eq_right_iff.mpr fun h ↦ by omega).symm
        · rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩
            (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj)
            (by simp)]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h).symm
    have hvk : ∀ m : ℕ, (hm : m < t + 1) → v ⟨m, hm⟩ = v 0 * (krawtchoukOrthoPoly n m).eval x := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        rcases m with _ | m
        · have hP0 : (krawtchoukOrthoPoly n 0).eval x = 1 := by
            simp [krawtchoukOrthoPoly, binaryKrawtchoukPoly, choosePoly]
          rw [hP0, mul_one]; rfl
        · have hmt : m < t := by omega
          have hmn : m < n := hmt.trans htn
          have hr := hrow ⟨m, by omega⟩
          have h3 := krawtchoukOrthoPoly_three_term hmn x
          rw [hx] at h3
          have hb_pos : 0 < Real.sqrt (((m : ℝ) + 1) * ((n - m : ℕ) : ℝ)) := by
            refine Real.sqrt_pos.mpr (mul_pos (by positivity) ?_)
            exact_mod_cast Nat.sub_pos_of_lt hmn
          simp only [hmt, ↓reduceDIte] at hr
          have hm_eq := ih m (Nat.lt_succ_self m) (by omega)
          by_cases hm0 : m = 0
          · subst hm0
            simp only [↓reduceDIte, ↓reduceIte, add_zero] at hr h3
            have hmul : Real.sqrt ((((0 : ℕ) : ℝ) + 1) * ((n - 0 : ℕ) : ℝ)) * v ⟨0 + 1, hm⟩ =
                Real.sqrt ((((0 : ℕ) : ℝ) + 1) * ((n - 0 : ℕ) : ℝ)) *
                  (v 0 * (krawtchoukOrthoPoly n (0 + 1)).eval x) := by
              rw [hm_eq] at hr
              linear_combination hr + v 0 * h3
            exact mul_left_cancel₀ hb_pos.ne' hmul
          · simp only [hm0, ↓reduceDIte, ↓reduceIte] at hr h3
            have hmp := ih (m - 1) (by omega) (by omega)
            have hmul : Real.sqrt (((m : ℝ) + 1) * ((n - m : ℕ) : ℝ)) * v ⟨m + 1, hm⟩ =
                Real.sqrt (((m : ℝ) + 1) * ((n - m : ℕ) : ℝ)) *
                  (v 0 * (krawtchoukOrthoPoly n (m + 1)).eval x) := by
              rw [hmp, hm_eq] at hr
              linear_combination hr + v 0 * h3
            exact mul_left_cancel₀ hb_pos.ne' hmul
    refine ⟨fun k ↦ by simpa [Fin.eta] using hvk k.val k.isLt, ?_⟩
    have hr := hrow ⟨t, Nat.lt_succ_self t⟩
    have h3 := krawtchoukOrthoPoly_three_term htn x
    rw [hx] at h3
    have hb_pos : 0 < Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) := by
      refine Real.sqrt_pos.mpr (mul_pos (by positivity) ?_)
      exact_mod_cast Nat.sub_pos_of_lt htn
    simp only [lt_irrefl, ↓reduceDIte, zero_add] at hr
    have hvt := hvk t (Nat.lt_succ_self t)
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceDIte, ↓reduceIte, add_zero] at hr h3
      have hmul : Real.sqrt ((((0 : ℕ) : ℝ) + 1) * ((n - 0 : ℕ) : ℝ)) *
          (v 0 * (krawtchoukOrthoPoly n (0 + 1)).eval x) = 0 := by
        rw [hvt] at hr; linear_combination v 0 * h3.symm - hr
      exact (mul_eq_zero.mp hmul).resolve_left hb_pos.ne'
    · simp only [ht0, ↓reduceDIte, ↓reduceIte] at hr h3
      have hvtp := hvk (t - 1) (by omega)
      have hmul : Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) *
          (v 0 * (krawtchoukOrthoPoly n (t + 1)).eval x) = 0 := by
        rw [hvt, hvtp] at hr; linear_combination v 0 * h3.symm - hr
      exact (mul_eq_zero.mp hmul).resolve_left hb_pos.ne'
  -- The `t + 1` eigenvalues of `M` are pairwise distinct, and each yields a root `(n - μ) / 2`.
  have heig_inj : Function.Injective hMsymm.eigenvalues := by
    intro i j hij
    by_contra hne
    let vi : Fin (t + 1) → ℝ := (hMsymm.eigenvectorBasis i).ofLp
    let vj : Fin (t + 1) → ℝ := (hMsymm.eigenvectorBasis j).ofLp
    have hvi := (heig_rec vi (hMsymm.eigenvalues i) (hMsymm.mulVec_eigenvectorBasis i)).1
    have hvj := (heig_rec vj (hMsymm.eigenvalues j) (hMsymm.mulVec_eigenvectorBasis j)).1
    rw [hij] at hvi
    have hvi0 : vi 0 ≠ 0 := fun h0 ↦ by
      have hzero : hMsymm.eigenvectorBasis i = 0 :=
        WithLp.ofLp_injective 2 (funext fun k ↦ by change vi k = 0; rw [hvi k, h0, zero_mul])
      have hn := hMsymm.eigenvectorBasis.orthonormal.1 i
      rw [hzero, norm_zero] at hn; exact zero_ne_one hn
    have hvj0 : vj 0 ≠ 0 := fun h0 ↦ by
      have hzero : hMsymm.eigenvectorBasis j = 0 :=
        WithLp.ofLp_injective 2 (funext fun k ↦ by change vj k = 0; rw [hvj k, h0, zero_mul])
      have hn := hMsymm.eigenvectorBasis.orthonormal.1 j
      rw [hzero, norm_zero] at hn; exact zero_ne_one hn
    have horth : ∑ k : Fin (t + 1), vi k * vj k = 0 := by
      have h := orthonormal_iff_ite.mp hMsymm.eigenvectorBasis.orthonormal i j
      simp only [hne, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
      simpa [vi, vj, mul_comm] using h
    have hsq : ∑ k : Fin (t + 1), vi k * vj k =
        (vi 0 * vj 0) * ∑ k : Fin (t + 1),
          (krawtchoukOrthoPoly n k.val).eval (((n : ℝ) - hMsymm.eigenvalues j) / 2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hvi k, hvj k]; ring
    have hpos : 0 < ∑ k : Fin (t + 1),
        (krawtchoukOrthoPoly n k.val).eval (((n : ℝ) - hMsymm.eigenvalues j) / 2) ^ 2 := by
      have h0 : (krawtchoukOrthoPoly n 0).eval (((n : ℝ) - hMsymm.eigenvalues j) / 2) = 1 := by
        simp [krawtchoukOrthoPoly, binaryKrawtchoukPoly, choosePoly]
      have hge := Finset.single_le_sum (f := fun k : Fin (t + 1) ↦
        (krawtchoukOrthoPoly n k.val).eval (((n : ℝ) - hMsymm.eigenvalues j) / 2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (t + 1)))
      rw [Fin.val_zero, h0, one_pow] at hge
      linarith
    have hne' : (vi 0 * vj 0) * ∑ k : Fin (t + 1),
        (krawtchoukOrthoPoly n k.val).eval (((n : ℝ) - hMsymm.eigenvalues j) / 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hvi0 hvj0) hpos.ne'
    exact hne' (hsq.symm.trans horth)
  let rootOf : Fin (t + 1) → ℝ := fun i ↦ ((n : ℝ) - hMsymm.eigenvalues i) / 2
  have hrootOf_inj : Function.Injective rootOf := fun i j h ↦
    heig_inj (by dsimp [rootOf] at h; linarith)
  let roots : Finset ℝ := Finset.univ.image rootOf
  have hroots_card : roots.card = t + 1 := by
    rw [Finset.card_image_of_injective _ hrootOf_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_isRoot : ∀ r ∈ roots, (binaryKrawtchoukPoly n (t + 1)).IsRoot r := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    let vi : Fin (t + 1) → ℝ := (hMsymm.eigenvectorBasis i).ofLp
    have hrec := heig_rec vi (hMsymm.eigenvalues i) (hMsymm.mulVec_eigenvectorBasis i)
    have hvi0 : vi 0 ≠ 0 := fun h0 ↦ by
      have hzero : hMsymm.eigenvectorBasis i = 0 :=
        WithLp.ofLp_injective 2 (funext fun k ↦ by change vi k = 0; rw [hrec.1 k, h0, zero_mul])
      have hn := hMsymm.eigenvectorBasis.orthonormal.1 i
      rw [hzero, norm_zero] at hn; exact zero_ne_one hn
    have hP0 : (krawtchoukOrthoPoly n (t + 1)).eval (rootOf i) = 0 :=
      (mul_eq_zero.mp hrec.2).resolve_left hvi0
    simp only [krawtchoukOrthoPoly, Polynomial.eval_mul, Polynomial.eval_C] at hP0
    have hsc : (Real.sqrt (n.choose (t + 1) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos htn))).ne'
    exact (mul_eq_zero.mp hP0).resolve_left hsc
  have hiff : ∀ r, (binaryKrawtchoukPoly n (t + 1)).IsRoot r ↔ r ∈ roots := fun r ↦ by
    constructor
    · intro hr
      by_contra hnot
      have hsub : insert r roots ⊆ (binaryKrawtchoukPoly n (t + 1)).roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (binaryKrawtchoukPoly_ne_zero n (t + 1))]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hr
        · exact hmem_isRoot x hx'
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hroots_card] at hcard
      have hle : (binaryKrawtchoukPoly n (t + 1)).roots.toFinset.card ≤ t + 1 :=
        (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans_eq (binaryKrawtchoukPoly_natDegree n (t + 1)))
      omega
    · exact hmem_isRoot r
  -- Pick `i_max` maximizing `hMsymm.eigenvalues i`, so `rmin = rootOf i_max`.
  obtain ⟨imax, -, himax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (t + 1))) hMsymm.eigenvalues
      Finset.univ_nonempty
  let rmin := rootOf imax
  refine ⟨roots, hroots_card, hiff, rmin, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    have hle := himax i (Finset.mem_univ i)
    dsimp [rmin, rootOf]; linarith
  · let z : Fin (t + 1) → ℝ := (hMsymm.eigenvectorBasis imax).ofLp
    have hz_norm : ∑ i, z i ^ 2 = 1 := by
      have hn := hMsymm.eigenvectorBasis.orthonormal.1 imax
      have hsq := congrArg (· ^ 2) hn
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs, z] using hsq
    have hz_quad : z ⬝ᵥ (M *ᵥ z) = hMsymm.eigenvalues imax := by
      rw [hMsymm.mulVec_eigenvectorBasis imax, dotProduct_smul, smul_eq_mul]
      have hzz : z ⬝ᵥ z = 1 := by simpa [dotProduct, sq] using hz_norm
      rw [hzz, mul_one]
    refine ⟨z, hz_norm, ?_⟩
    have hq := hquad z
    rw [hz_quad] at hq
    dsimp [rmin, rootOf]
    linarith
  · intro z hz_norm
    let U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := hMsymm.eigenvectorUnitary
    let y : Fin (t + 1) → ℝ := Uᴴ *ᵥ z
    have hy_norm : ∑ k, y k ^ 2 = 1 := by
      have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMsymm.eigenvectorUnitary
      have h1 : y ⬝ᵥ y = z ⬝ᵥ z := by
        calc
          (Uᴴ *ᵥ z) ⬝ᵥ (Uᴴ *ᵥ z) = (z ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ z) := by
            congr 1; ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          _ = z ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ z)) := (Matrix.dotProduct_mulVec z U (Uᴴ *ᵥ z)).symm
          _ = z ⬝ᵥ ((U * Uᴴ) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
          _ = z ⬝ᵥ z := by rw [hUU, Matrix.one_mulVec]
      have hzz : z ⬝ᵥ z = 1 := by simpa [dotProduct, sq] using hz_norm
      simpa [dotProduct, sq] using h1.trans hzz
    have hz_quad : z ⬝ᵥ (M *ᵥ z) ≤ hMsymm.eigenvalues imax := by
      have hspec := hMsymm.spectral_theorem
      have hq' : z ⬝ᵥ (M *ᵥ z) = ∑ k : Fin (t + 1), hMsymm.eigenvalues k * y k ^ 2 := by
        have hM_mul : M *ᵥ z = U *ᵥ (Matrix.diagonal hMsymm.eigenvalues *ᵥ y) := by
          conv_lhs => rw [hspec]
          simp [U, y, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
            Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        rw [hM_mul]
        have h1 : z ⬝ᵥ (U *ᵥ (Matrix.diagonal hMsymm.eigenvalues *ᵥ y)) =
            y ⬝ᵥ (Matrix.diagonal hMsymm.eigenvalues *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec]
          congr 1; ext k
          simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [h1, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec_diagonal]; ring
      rw [hq']
      calc
        ∑ k : Fin (t + 1), hMsymm.eigenvalues k * y k ^ 2
            ≤ ∑ k : Fin (t + 1), hMsymm.eigenvalues imax * y k ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
                (himax k (Finset.mem_univ k)) (sq_nonneg _)
        _ = hMsymm.eigenvalues imax * ∑ k : Fin (t + 1), y k ^ 2 := (Finset.mul_sum ..).symm
        _ = hMsymm.eigenvalues imax := by rw [hy_norm, mul_one]
    have hq := hquad z
    dsimp [rmin, rootOf]
    linarith

/-- **Corollary (`cor:kraw-roughbound`)**: for positive integers `n, d` with `d < n / 2`, every
root `r` of `K_d^n` satisfies `n / 2 - √((n - d) * d) ≤ r`, and the smallest root lies in
`[n / 2 - √((n - d) * d), n / 2]`. -/
theorem krawtchouk_smallest_root_mem_Icc {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : 2 * d < n) :
    ∃ rmin : ℝ, (binaryKrawtchoukPoly n d).IsRoot rmin ∧
      (∀ r, (binaryKrawtchoukPoly n d).IsRoot r → rmin ≤ r) ∧
      (n : ℝ) / 2 - Real.sqrt (((n - d : ℕ) : ℝ) * d) ≤ rmin ∧
      rmin ≤ (n : ℝ) / 2 := by
  obtain ⟨roots, -, hiff, rmin, hrmin_mem, hrmin_le, ⟨z, hz_norm, hrmin_eq⟩, hmax⟩ :=
    levenshtein_krawtchouk_roots (n := n) (d := d) hd1 (by omega)
  refine ⟨rmin, (hiff rmin).mpr hrmin_mem, fun r hr ↦ hrmin_le r ((hiff r).mp hr), ?_, ?_⟩
  · -- Lower bound via Cauchy–Schwarz (exact proof from `RoundChromatic-arXiv.tex` L696–727).
    set S := ∑ i : Fin (d - 1),
      z ⟨i.val, by omega⟩ * z ⟨i.val + 1, by omega⟩ *
        Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ))
    have hS_sq : S ^ 2 ≤ ((n - d : ℕ) : ℝ) * d := by
      let a : Fin (d - 1) → ℝ := fun i ↦ z ⟨i.val, by omega⟩ * Real.sqrt ((n - i.val : ℕ) : ℝ)
      let b : Fin (d - 1) → ℝ := fun i ↦ z ⟨i.val + 1, by omega⟩ * Real.sqrt ((i.val : ℝ) + 1)
      have hSab : S = ∑ i : Fin (d - 1), a i * b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a, b]
        rw [Real.sqrt_mul (by positivity)]
        ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d - 1))) a b
      rw [← hSab] at hcs
      have ha_le : ∑ i : Fin (d - 1), a i ^ 2 ≤ ∑ i : Fin d, z i ^ 2 * ((n - i.val : ℕ) : ℝ) := by
        have h1 : ∀ i : Fin (d - 1), a i ^ 2 =
            z ⟨i.val, by omega⟩ ^ 2 * ((n - i.val : ℕ) : ℝ) := fun i ↦ by
          dsimp [a]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        simp_rw [h1]
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd1)
        rw [Fin.sum_univ_castSucc]
        change (∑ i : Fin t, z i.castSucc ^ 2 * ((n - i.castSucc.val : ℕ) : ℝ)) ≤ _
        have hnn : 0 ≤ z (Fin.last t) ^ 2 * ((n - (Fin.last t).val : ℕ) : ℝ) := by positivity
        linarith
      have hb_le : ∑ i : Fin (d - 1), b i ^ 2 ≤ ∑ j : Fin d, z j ^ 2 * (j.val : ℝ) := by
        have h1 : ∀ i : Fin (d - 1), b i ^ 2 =
            z ⟨i.val + 1, by omega⟩ ^ 2 * ((i.val : ℝ) + 1) := fun i ↦ by
          dsimp [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        simp_rw [h1]
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd1)
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Fin.val_succ, Nat.cast_add,
          Nat.cast_one]
        exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ rfl)
      set T := ∑ j : Fin d, z j ^ 2 * (j.val : ℝ)
      have ha_eq : ∑ i : Fin d, z i ^ 2 * ((n - i.val : ℕ) : ℝ) = (n : ℝ) - T := by
        have hterm : ∀ i : Fin d, z i ^ 2 * ((n - i.val : ℕ) : ℝ) =
            z i ^ 2 * (n : ℝ) - z i ^ 2 * (i.val : ℝ) := fun i ↦ by
          rw [Nat.cast_sub (by omega : i.val ≤ n)]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hz_norm, one_mul]
        rfl
      have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ by positivity
      have hT_le : T ≤ (d : ℝ) - 1 := by
        calc
          T ≤ ∑ j : Fin d, z j ^ 2 * ((d : ℝ) - 1) := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (by
                  have : (j.val : ℝ) + 1 ≤ d := by exact_mod_cast j.isLt
                  linarith) (sq_nonneg _)
          _ = (∑ j : Fin d, z j ^ 2) * ((d : ℝ) - 1) := (Finset.sum_mul ..).symm
          _ = (d : ℝ) - 1 := by rw [hz_norm, one_mul]
      have hquad_le : ((n : ℝ) - T) * T ≤ ((n - d : ℕ) : ℝ) * d := by
        rw [Nat.cast_sub (by omega : d ≤ n)]
        have hdnR : (2 : ℝ) * d < n := by exact_mod_cast hd2
        nlinarith
      calc
        S ^ 2 ≤ (∑ i : Fin (d - 1), a i ^ 2) * (∑ i : Fin (d - 1), b i ^ 2) := hcs
        _ ≤ ((n : ℝ) - T) * T := by
              rw [← ha_eq]
              exact mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ ≤ ((n - d : ℕ) : ℝ) * d := hquad_le
    have hS_le : S ≤ Real.sqrt (((n - d : ℕ) : ℝ) * d) := by
      have h1 := Real.sqrt_le_sqrt hS_sq
      rw [Real.sqrt_sq_eq_abs] at h1
      exact (le_abs_self S).trans h1
    linarith
  · -- Upper bound `rmin ≤ n / 2`: test the unit vector `z = e_0` (gives sum `0`).
    have hz0 := hmax (Pi.single ⟨0, by omega⟩ 1) (by
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (by simp)]
      simp)
    have h0 : (∑ i : Fin (d - 1),
        (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin d → ℝ) ⟨i.val, by omega⟩ *
        (Pi.single ⟨0, by omega⟩ (1 : ℝ) : Fin d → ℝ) ⟨i.val + 1, by omega⟩ *
        Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (⟨i.val + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [Pi.single_eq_of_ne hne]; ring
    rw [h0, sub_zero] at hz0
    exact hz0

end KrawtchoukPolynomials

/-! ### 3. Smallest Eigenvalue of `H(n, d)` (`lem:small-eig`) and `thm:xi-smaller12` -/

section SmallestEigenvalueAndLowerBound

/-- **Lemma (`lem:small-eig`)**: for even positive integer `d` with `d < n / 2`, the smallest
eigenvalue `λ_min` of `H(n, d)` is strictly negative and satisfies
`|λ_min| ≤ √(2^n * n.choose d / n.choose ⌈n/2 - √((n-d)d)⌉)`. -/
theorem hammingDistGraph_minAdjEigenvalue_bound {n d : ℕ} (hd : Even d)
    (hd1 : 1 ≤ d) (hd2 : 2 * d < n) :
    minAdjEigenvalue (hammingDistGraph n d) < 0 ∧
    |minAdjEigenvalue (hammingDistGraph n d)| ≤
      Real.sqrt ((2 : ℝ) ^ n * (n.choose d : ℝ) /
        (n.choose (Nat.ceil ((n : ℝ) / 2 - Real.sqrt (((n - d : ℕ) : ℝ) * d))) : ℝ)) := by
  have hdn : d ≤ n := by omega
  have hE : ∃ u v, (hammingDistGraph n d).Adj u v := by
    let u : Fin n → Bool := fun _ ↦ false
    let v : Fin n → Bool := fun i ↦ decide (i.val < d)
    have hdist : hammingDist u v = d := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i) =
          Finset.univ.filter fun i : Fin n ↦ i.val < d := by ext i; simp [u, v]
      rw [hammingDist, hfilt]
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < d).card = (Finset.range d).card :=
        Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hdn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact ⟨u, v, (hammingDistGraph_adj_of_pos (by omega)).mpr hdist⟩
  have hneg : minAdjEigenvalue (hammingDistGraph n d) < 0 := minAdjEigenvalue_neg_of_exists_adj hE
  refine ⟨hneg, ?_⟩
  obtain ⟨w, hwn, hw_eq⟩ := exists_krawtchouk_eq_minAdjEigenvalue (n := n) (d := d) hd1
  -- By symmetry `K_d^n(n - w) = K_d^n(w)`, replace `w` with `x⋆ = min w (n - w) ≤ n / 2`.
  let xstar : ℕ := min w (n - w)
  have hxstar_le : xstar ≤ n / 2 := by omega
  have hxstar_n : xstar ≤ n := by omega
  have hxstar_eq : Real.krawtchoukEval 2 n d xstar = minAdjEigenvalue (hammingDistGraph n d) := by
    rw [hw_eq, ← binaryKrawtchoukPoly_eval_natCast hxstar_n,
      ← binaryKrawtchoukPoly_eval_natCast hwn]
    dsimp [xstar]
    rcases le_total w (n - w) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, Nat.cast_sub hwn]
      exact binaryKrawtchoukPoly_eval_sub hd (w : ℝ)
  -- Since `K_d^n(0) > 0` and `K_d^n(xstar) < 0`, IVT yields a root in `(0, xstar)`,
  -- hence `rmin ≤ xstar`, so `⌈n/2 - √((n-d)d)⌉ ≤ xstar ≤ n / 2`.
  obtain ⟨rmin, hrmin_root, hrmin_le, hrmin_lo, _⟩ := krawtchouk_smallest_root_mem_Icc hd1 hd2
  have hxstar_ge_rmin : rmin ≤ (xstar : ℝ) := by
    have h0_pos : 0 < (binaryKrawtchoukPoly n d).eval 0 := by
      have := binaryKrawtchoukPoly_eval_natCast (n := n) (d := d) (w := 0) (Nat.zero_le n)
      simp only [Nat.cast_zero, Real.krawtchoukEval_zero_wt] at this
      rw [this]
      have hch : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hdn)
      positivity
    have hx_neg : (binaryKrawtchoukPoly n d).eval (xstar : ℝ) < 0 := by
      rw [binaryKrawtchoukPoly_eval_natCast hxstar_n, hxstar_eq]; exact hneg
    have hcont : ContinuousOn (fun t ↦ (binaryKrawtchoukPoly n d).eval t)
        (Set.Icc 0 (xstar : ℝ)) :=
      (binaryKrawtchoukPoly n d).continuous.continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc ((binaryKrawtchoukPoly n d).eval (xstar : ℝ))
        ((binaryKrawtchoukPoly n d).eval 0) := ⟨hx_neg.le, h0_pos.le⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (Nat.cast_nonneg xstar) hcont h0_mem
    exact (hrmin_le r hr_eq).trans hr_mem.2
  set k₀ := Nat.ceil ((n : ℝ) / 2 - Real.sqrt (((n - d : ℕ) : ℝ) * d))
  have hk₀_le : k₀ ≤ xstar := Nat.ceil_le.mpr (hrmin_lo.trans hxstar_ge_rmin)
  have hch_mono : n.choose k₀ ≤ n.choose xstar := by
    have hstep : ∀ t, k₀ + t ≤ xstar → n.choose k₀ ≤ n.choose (k₀ + t) := by
      intro t
      induction t with
      | zero => intro _; exact le_rfl
      | succ s ih =>
        intro hs
        have h1 := ih (by omega)
        have h2 : n.choose (k₀ + s) ≤ n.choose (k₀ + s + 1) := by
          have hrec := Nat.choose_succ_right_eq n (k₀ + s)
          have hle : k₀ + s + 1 ≤ n - (k₀ + s) := by omega
          nlinarith
        exact h1.trans h2
    simpa [Nat.add_sub_of_le hk₀_le] using hstep (xstar - k₀) (by omega)
  -- From Krawtchouk orthogonality: `n.choose xstar * K_d^n(xstar)^2 ≤ n.choose d * 2^n`.
  have horth := krawtchouk_orthogonality (n := n) (d := d) (d' := d)
  simp only [↓reduceIte] at horth
  have hsingle : (n.choose xstar : ℝ) * Real.krawtchoukEval 2 n d xstar ^ 2 ≤
      (n.choose d : ℝ) * (2 : ℝ) ^ n := by
    have hle := Finset.single_le_sum
      (f := fun x ↦ (n.choose x : ℝ) * Real.krawtchoukEval 2 n d x * Real.krawtchoukEval 2 n d x)
      (fun x _ ↦ by
        have : (n.choose x : ℝ) * Real.krawtchoukEval 2 n d x * Real.krawtchoukEval 2 n d x =
            (n.choose x : ℝ) * Real.krawtchoukEval 2 n d x ^ 2 := by ring
        rw [this]; positivity)
      (Finset.mem_range.mpr (by omega : xstar < n + 1))
    rw [horth] at hle
    linarith [show (n.choose xstar : ℝ) * Real.krawtchoukEval 2 n d xstar *
      Real.krawtchoukEval 2 n d xstar =
      (n.choose xstar : ℝ) * Real.krawtchoukEval 2 n d xstar ^ 2 by ring]
  have hch_k₀_pos : (0 : ℝ) < n.choose k₀ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_x_pos : (0 : ℝ) < n.choose xstar := Nat.cast_pos.mpr (Nat.choose_pos hxstar_n)
  have hsq : |minAdjEigenvalue (hammingDistGraph n d)| ^ 2 ≤
      (2 : ℝ) ^ n * (n.choose d : ℝ) / (n.choose k₀ : ℝ) := by
    rw [sq_abs, ← hxstar_eq, le_div_iff₀ hch_k₀_pos]
    have h1 : (n.choose k₀ : ℝ) * Real.krawtchoukEval 2 n d xstar ^ 2 ≤
        (n.choose xstar : ℝ) * Real.krawtchoukEval 2 n d xstar ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hch_mono) (sq_nonneg _)
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _)] at hsqrt

/-- Explicit lower bound on `n.choose k` in terms of binary entropy:
`2 ^ (n * H(k / n)) / (n + 1) ≤ n.choose k`. -/
theorem two_rpow_binEntropyBits_div_le_choose {n k : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((k : ℝ) / n)) / (n + 1 : ℝ) ≤ (n.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : k = 0 := Nat.le_zero.mp hk
    subst this; norm_num
  have hbase : Real.qaryEntropyBase 2 ((k : ℝ) / n) = binEntropyBits ((k : ℝ) / n) := by
    rw [Real.qaryEntropyBase_eq_logb, binEntropyBits_eq_logb]
    norm_num
  have hbound := TauCeti.rpow_qaryEntropyBase_div_le_hammingSphereVolume
    (q := 2) (by norm_num) hn_pos hk
  have hvol : (TauCeti.hammingSphereVolume 2 n k : ℝ) = (n.choose k : ℝ) := by
    rw [TauCeti.hammingSphereVolume_def]; norm_num
  rw [hvol, hbase] at hbound
  simpa using hbound

/-- Explicit lower bound on `log₂ ξ(H(n, d))` for even `0 < d < n / 2`, following eq. (4) of the
paper: `log₂ ξ(H(n, d)) ≥ (n / 2) * (H(d / n) + H(k₀ / n) - 1) - log₂ (n + 1)`. -/
theorem logb_orthogonalRank_hammingDistGraph_ge {n d : ℕ} (hd : Even d)
    (hd1 : 1 ≤ d) (hd2 : 2 * d < n) :
    let k₀ := Nat.ceil ((n : ℝ) / 2 - Real.sqrt (((n - d : ℕ) : ℝ) * d))
    (n : ℝ) / 2 * (binEntropyBits ((d : ℝ) / n) + binEntropyBits ((k₀ : ℝ) / n) - 1) -
        Real.logb 2 (n + 1 : ℝ) ≤
      Real.logb 2 (orthogonalRank (hammingDistGraph n d) : ℝ) := by
  intro k₀
  have hdn : d ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have htheta_le : lovaszThetaPrimal (hammingDistGraph n d)ᶜ ≤
      (orthogonalRank (hammingDistGraph n d) : ℝ) :=
    lovaszThetaPrimal_compl_le_orthogonalRank (hammingDistGraph n d)
  have htheta_eq := lovaszTheta_compl_hammingDistGraph hd1 hdn
  obtain ⟨hneg, habs⟩ := hammingDistGraph_minAdjEigenvalue_bound hd hd1 hd2
  have habs_eq : |minAdjEigenvalue (hammingDistGraph n d)| =
      -minAdjEigenvalue (hammingDistGraph n d) := abs_of_neg hneg
  have hpos_eig : 0 < -minAdjEigenvalue (hammingDistGraph n d) := neg_pos.mpr hneg
  have hk₀_le_n : k₀ ≤ n := by
    refine Nat.ceil_le.mpr ?_
    have : 0 ≤ Real.sqrt (((n - d : ℕ) : ℝ) * d) := Real.sqrt_nonneg _
    have : (n : ℝ) / 2 ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hch_d : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hch_k : (0 : ℝ) < n.choose k₀ := Nat.cast_pos.mpr (Nat.choose_pos hk₀_le_n)
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ n * (n.choose d : ℝ) / (n.choose k₀ : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hxi_ge : Real.sqrt ((n.choose d : ℝ) * (n.choose k₀ : ℝ) / (2 : ℝ) ^ n) ≤
      (orthogonalRank (hammingDistGraph n d) : ℝ) := by
    have hdiv : (n.choose d : ℝ) / Real.sqrt ((2 : ℝ) ^ n * (n.choose d : ℝ) / (n.choose k₀ : ℝ)) ≤
        (n.choose d : ℝ) / (-minAdjEigenvalue (hammingDistGraph n d)) :=
      div_le_div_of_nonneg_left hch_d.le hpos_eig (habs_eq ▸ habs)
    have hsimp :
        (n.choose d : ℝ) / Real.sqrt ((2 : ℝ) ^ n * (n.choose d : ℝ) / (n.choose k₀ : ℝ)) =
        Real.sqrt ((n.choose d : ℝ) * (n.choose k₀ : ℝ) / (2 : ℝ) ^ n) := by
      rw [eq_comm, eq_div_iff hsqrt_pos.ne', ← Real.sqrt_mul (by positivity)]
      have hprod : (n.choose d : ℝ) * (n.choose k₀ : ℝ) / (2 : ℝ) ^ n *
          ((2 : ℝ) ^ n * (n.choose d : ℝ) / (n.choose k₀ : ℝ)) = (n.choose d : ℝ) ^ 2 := by
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2n, hch_k.ne']
      rw [hprod, Real.sqrt_sq hch_d.le]
    have htheta_form : 1 - (n.choose d : ℝ) / minAdjEigenvalue (hammingDistGraph n d) =
        1 + (n.choose d : ℝ) / (-minAdjEigenvalue (hammingDistGraph n d)) := by
      rw [div_neg]; ring
    linarith
  -- Apply `two_rpow_binEntropyBits_div_le_choose` to both `n.choose d` and `n.choose k₀`.
  have hbd_d := two_rpow_binEntropyBits_div_le_choose hdn
  have hbd_k := two_rpow_binEntropyBits_div_le_choose hk₀_le_n
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set E := (n : ℝ) * (binEntropyBits ((d : ℝ) / n) + binEntropyBits ((k₀ : ℝ) / n) - 1)
  have hprod_ge : (2 : ℝ) ^ (E / 2) / (n + 1 : ℝ) ≤
      Real.sqrt ((n.choose d : ℝ) * (n.choose k₀ : ℝ) / (2 : ℝ) ^ n) := by
    have hnum : ((2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((d : ℝ) / n)) / (n + 1 : ℝ)) *
        ((2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((k₀ : ℝ) / n)) / (n + 1 : ℝ)) / (2 : ℝ) ^ n ≤
        (n.choose d : ℝ) * (n.choose k₀ : ℝ) / (2 : ℝ) ^ n := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul hbd_d hbd_k (by positivity) hch_d.le
    have hpow_eq : ((2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((d : ℝ) / n)) / (n + 1 : ℝ)) *
        ((2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((k₀ : ℝ) / n)) / (n + 1 : ℝ)) / (2 : ℝ) ^ n =
        ((2 : ℝ) ^ (E / 2) / (n + 1 : ℝ)) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (E / 2)) 2, ← Real.rpow_mul (by norm_num)]
      have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      rw [h2n, show E / 2 * (2 : ℕ) = E by push_cast; ring]
      have hrpow : (2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((d : ℝ) / n)) *
          (2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((k₀ : ℝ) / n)) / (2 : ℝ) ^ (n : ℝ) =
          (2 : ℝ) ^ E := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
        congr 1; dsimp [E]; ring
      field_simp [hn1.ne']
      rw [← hrpow]; field_simp [show (2 : ℝ) ^ (n : ℝ) ≠ 0 by positivity]
    rw [hpow_eq] at hnum
    have hs := Real.sqrt_le_sqrt hnum
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hle_final : (2 : ℝ) ^ (E / 2) / (n + 1 : ℝ) ≤ (orthogonalRank (hammingDistGraph n d) : ℝ) :=
    hprod_ge.trans hxi_ge
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle_final
  rw [Real.logb_div (by positivity) hn1.ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  have hE2 : E / 2 =
      (n : ℝ) / 2 * (binEntropyBits ((d : ℝ) / n) + binEntropyBits ((k₀ : ℝ) / n) - 1) := by
    dsimp [E]; ring
  linarith

/-- **Theorem (`thm:xi-smaller12`, general `α ∈ (0, 1/2)` and `α = 1/4`)**:
there exists an absolute constant `c > 0` such that for every positive integer `n` divisible by `8`,
`c * n ≤ Real.logb 2 (orthogonalRank (hammingDistGraph n (n / 4)))` and
`c * n ≤ oneRoundQuantumCC (promiseEqDomain (hammingDistGraph n (n / 4))) promiseEqFun`. -/
theorem oneRoundQuantumCC_hammingDistGraph_quarter_linear :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → 8 ∣ n →
      c * (n : ℝ) ≤ Real.logb 2 (orthogonalRank (hammingDistGraph n (n / 4)) : ℝ) ∧
      c * (n : ℝ) ≤ (Nat.clog 2 (orthogonalRank (hammingDistGraph n (n / 4))) : ℝ) := by
  -- Set `δ := H(1/4) + H(1/2 - √(3/16)) - 1 > 0` by `lem:entropy`.
  set δ : ℝ :=
    binEntropyBits (1 / 4) + binEntropyBits (1 / 2 - Real.sqrt ((1 - 1 / 4) * (1 / 4))) - 1
  have hδ : 0 < δ := binEntropyBits_add_gt_one (by norm_num) (by norm_num)
  -- For `n ≥ N₀` large enough, `log₂(n + 1) ≤ (δ / 4) * n` via `log₂(x) ≤ 4 * √x`.
  have hlog_le_sqrt : ∀ x : ℝ, 1 ≤ x → Real.logb 2 x ≤ 4 * Real.sqrt x := fun x hx ↦ by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := log_two_bounds.1
    have hln : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      rw [Real.log_sqrt (by linarith)] at h1
      linarith
    rw [Real.logb]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg x]
  -- Pick explicit threshold `N₀` with `4 * √(n + 1) ≤ (δ / 4) * n` for all `n ≥ N₀`.
  set N₀ : ℕ := Nat.ceil ((20 / δ) ^ 2) + 8
  set c : ℝ := min (δ / 4) (1 / (N₀ : ℝ))
  have hN₀_pos : (0 : ℝ) < N₀ := by positivity
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun n hn h8 ↦ ?_⟩
  obtain ⟨m, rfl⟩ := h8
  have hm_pos : 1 ≤ m := by omega
  have hdeven : Even ((8 * m) / 4) := ⟨m, by omega⟩
  have hd_eq : (8 * m) / 4 = 2 * m := by omega
  have hd1 : 1 ≤ (8 * m) / 4 := by omega
  have hd2 : 2 * ((8 * m) / 4) < 8 * m := by omega
  have hlog_ge_one :
      (1 : ℝ) ≤ Real.logb 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ) := by
    -- `H(8m, 2m)` has an edge, so `ξ ≥ ω ≥ 2`, hence `log₂ ξ ≥ 1`.
    let u : Fin (8 * m) → Bool := fun _ ↦ false
    let v : Fin (8 * m) → Bool := fun i ↦ decide (i.val < 2 * m)
    have hdist : hammingDist u v = 2 * m := by
      have hfilt : (Finset.univ.filter fun i : Fin (8 * m) ↦ u i ≠ v i) =
          Finset.univ.filter fun i : Fin (8 * m) ↦ i.val < 2 * m := by ext i; simp [u, v]
      rw [hammingDist, hfilt]
      have hbij : (Finset.univ.filter fun i : Fin (8 * m) ↦ i.val < 2 * m).card =
          (Finset.range (2 * m)).card :=
        Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hadj : (hammingDistGraph (8 * m) ((8 * m) / 4)).Adj u v :=
      (hammingDistGraph_adj_of_pos (by omega)).mpr (by omega)
    have hclq : (hammingDistGraph (8 * m) ((8 * m) / 4)).IsClique ({u, v} : Finset _) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab
    have h2 : 2 ≤ orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) := by
      have := card_le_orthogonalRank_of_isClique hclq
      rwa [Finset.card_pair hadj.ne] at this
    have h2R : (2 : ℝ) ≤ (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ) := by
      exact_mod_cast h2
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2R
  have hlog_le_clog : Real.logb 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ) ≤
      (Nat.clog 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4))) : ℝ) := by
    have hpos : (0 : ℝ) < orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) :=
      Nat.cast_pos.mpr (orthogonalRank_pos _)
    have hpow : (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ) ≤
        (2 : ℝ) ^ Nat.clog 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4))) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) _
    calc
      Real.logb 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ)
          ≤ Real.logb 2
              ((2 : ℝ) ^ Nat.clog 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)))) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hpow
      _ = (Nat.clog 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4))) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  suffices hmain : c * (8 * m : ℕ) ≤
      Real.logb 2 (orthogonalRank (hammingDistGraph (8 * m) ((8 * m) / 4)) : ℝ) by
    exact ⟨hmain, hmain.trans hlog_le_clog⟩
  by_cases hsmall : 8 * m ≤ N₀
  · have hc_le : c ≤ 1 / (N₀ : ℝ) := min_le_right _ _
    have h1 : c * ((8 * m : ℕ) : ℝ) ≤ (1 / (N₀ : ℝ)) * (N₀ : ℝ) :=
      mul_le_mul hc_le (by exact_mod_cast hsmall) (Nat.cast_nonneg _) (by positivity)
    rw [one_div_mul_cancel hN₀_pos.ne'] at h1
    linarith
  · push Not at hsmall
    have hbase := logb_orthogonalRank_hammingDistGraph_ge hdeven hd1 hd2
    set k₀ := Nat.ceil (((8 * m : ℕ) : ℝ) / 2 -
      Real.sqrt ((((8 * m - (8 * m) / 4 : ℕ) : ℝ)) * ((8 * m) / 4 : ℕ)))
    have hratio_d : (((8 * m) / 4 : ℕ) : ℝ) / ((8 * m : ℕ) : ℝ) = 1 / 4 := by
      rw [hd_eq]; push_cast
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmR]; ring
    have harg_ge : 1 / 2 - Real.sqrt ((1 - 1 / 4) * (1 / 4)) ≤ (k₀ : ℝ) / ((8 * m : ℕ) : ℝ) := by
      have hmR : (0 : ℝ) < (8 * m : ℕ) := by positivity
      rw [le_div_iff₀ hmR]
      have hceil : ((8 * m : ℕ) : ℝ) / 2 -
          Real.sqrt ((((8 * m - (8 * m) / 4 : ℕ) : ℝ)) * ((8 * m) / 4 : ℕ)) ≤ k₀ := Nat.le_ceil _
      have hsub_eq : (((8 * m - (8 * m) / 4 : ℕ) : ℝ)) * ((8 * m) / 4 : ℕ) =
          (1 - 1 / 4) * (1 / 4) * ((8 * m : ℕ) : ℝ) ^ 2 := by
        rw [show 8 * m - (8 * m) / 4 = 6 * m by omega, hd_eq]
        push_cast; ring
      rw [hsub_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hmR.le] at hceil
      linarith
    have harg_le_half : (k₀ : ℝ) / ((8 * m : ℕ) : ℝ) ≤ 1 / 2 := by
      have hmR : (0 : ℝ) < (8 * m : ℕ) := by positivity
      rw [div_le_iff₀ hmR]
      have hsqrt_nn : 0 ≤ Real.sqrt ((((8 * m - (8 * m) / 4 : ℕ) : ℝ)) * ((8 * m) / 4 : ℕ)) :=
        Real.sqrt_nonneg _
      have hk₀_le : k₀ ≤ 4 * m := by
        refine Nat.ceil_le.mpr ?_
        have : ((8 * m : ℕ) : ℝ) / 2 = ((4 * m : ℕ) : ℝ) := by push_cast; ring
        linarith
      have : (k₀ : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast hk₀_le
      push_cast at this ⊢; linarith
    have hH_mono : binEntropyBits (1 / 2 - Real.sqrt ((1 - 1 / 4) * (1 / 4))) ≤
        binEntropyBits ((k₀ : ℝ) / ((8 * m : ℕ) : ℝ)) := by
      have hlo : 0 ≤ 1 / 2 - Real.sqrt ((1 - 1 / 4) * (1 / 4)) := by
        have hlt : Real.sqrt ((1 - 1 / 4) * (1 / 4)) ≤ 1 / 2 := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        linarith
      exact binEntropyBits_strictMonoOn.monotoneOn
        ⟨hlo, by linarith [Real.sqrt_nonneg ((1 - 1 / 4) * (1 / 4))]⟩
        ⟨hlo.trans harg_ge, harg_le_half⟩ harg_ge
    have hlog_bd : Real.logb 2 (((8 * m : ℕ) : ℝ) + 1) ≤ (δ / 4) * ((8 * m : ℕ) : ℝ) := by
      have h1 := hlog_le_sqrt (((8 * m : ℕ) : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) (8 * m)])
      have hN₀_ge : (20 / δ) ^ 2 ≤ ((8 * m : ℕ) : ℝ) := by
        have hceil : (20 / δ) ^ 2 ≤ (Nat.ceil ((20 / δ) ^ 2) : ℝ) := Nat.le_ceil _
        have hlt : (N₀ : ℝ) < ((8 * m : ℕ) : ℝ) := by exact_mod_cast hsmall
        dsimp [N₀] at hlt; push_cast at hlt ⊢; linarith
      have hsqrt_le : Real.sqrt (((8 * m : ℕ) : ℝ) + 1) ≤ (δ / 16) * ((8 * m : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hnm : (8 : ℝ) ≤ ((8 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 8 * m)
        have h2 : (20 / δ) ^ 2 = 400 / δ ^ 2 := by rw [div_pow]; norm_num
        rw [h2] at hN₀_ge
        have hsq : 400 ≤ δ ^ 2 * ((8 * m : ℕ) : ℝ) := by
          rwa [div_le_iff₀ (sq_pos_of_pos hδ), mul_comm] at hN₀_ge
        have h16 : (δ / 16 * ((8 * m : ℕ) : ℝ)) ^ 2 =
            (δ ^ 2 * ((8 * m : ℕ) : ℝ)) * ((8 * m : ℕ) : ℝ) / 256 := by ring
        rw [h16]
        nlinarith
      linarith
    have hc_le : c ≤ δ / 4 := min_le_left _ _
    have hc_mul : c * ((8 * m : ℕ) : ℝ) ≤ (δ / 4) * ((8 * m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)
    rw [hratio_d] at hbase
    have hcomb : (δ / 2) * ((8 * m : ℕ) : ℝ) ≤
        ((8 * m : ℕ) : ℝ) / 2 *
          (binEntropyBits (1 / 4) + binEntropyBits ((k₀ : ℝ) / ((8 * m : ℕ) : ℝ)) - 1) := by
      have : δ ≤ binEntropyBits (1 / 4) + binEntropyBits ((k₀ : ℝ) / ((8 * m : ℕ) : ℝ)) - 1 := by
        dsimp [δ]; linarith
      nlinarith
    linarith

end SmallestEigenvalueAndLowerBound

end Papers.arxiv_1812_09290
