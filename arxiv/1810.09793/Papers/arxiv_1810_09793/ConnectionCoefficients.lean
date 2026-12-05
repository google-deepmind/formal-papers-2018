module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Papers.arxiv_1810_09793.UmbralExamples
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import Papers.arxiv_1810_09793.SJSeriesTransform
public import Papers.arxiv_1810_09793.HermiteConnection
public import Papers.arxiv_1810_09793.SJConnectionGen
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Sobolev-Jacobi Generating Function `B(λ, μ)` and Proposition 5

Final part of Section 5.6 (Eq. (98), Proposition 5 / Eq. (108)) and Appendix D of
*Operational Methods in the Study of Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`,
`umbral-SJ-BDDLP-arXivV2.tex`), proved under standard Lean axioms.

## Overview

- **Generating function `B(λ, μ)` and umbral series** (Section 5.6):
  `sjPolyMM_zero_eval_eq_umbralEval`, `norm_eval_sjPolyMM_zero_le`, `sjConnGenB`,
  `sjConnGenB_hasSum`, `norm_sjConnGenB_le`, `sjConnGenBUM`, `inUmbralPSDomain_sjConnGenBUM`,
  and `umbralEvalPS_sjConnGenBUM`.
- **Appendix D, Eq. (98), and Proposition 5 (Eq. (108))**:
  `inUmbralDomain_appD_aux`, `umbralEval_appD_aux_zero`, `umbralEval_appD_zero`,
  `appD_aux_neg_one_counterexample` (Note 8), `sum_sjConnCoeff_mul_eval_sjPolyMM_zero`,
  `X_pow_eq_sum_sjConnCoeff`, `integrable_planar_gaussian_sjConnGen`, and
  `planar_gaussian_sjConnGen_integral`.
-/

public section

namespace Papers.arxiv_1810_09793

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ### Sobolev-Jacobi Umbral Evaluation and Generating Function `B(λ, μ)` (L1251–1256) -/

private noncomputable def sjGammaCoeff (n m : ℕ) : ℂ :=
  (hermiteMatchingCoeff n m : ℂ) * (-(1 / 4 : ℂ)) ^ m *
    (Complex.Gamma (((n - m : ℕ) : ℂ) - 1 / 2) / Complex.Gamma ((n : ℂ) - 1 / 2))

private lemma sjConnB_umbral_term (mu : ℂ) {n m : ℕ} (hle : 2 * m ≤ n) :
    uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ)) *
        (((hermiteMatchingCoeff n m : ℕ) :
            AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) *
          (mu • (uVar () 1 * vVar () 1)) ^ (n - 2 * m) *
          ((-(1 / 4 : ℂ)) • (uVar () 1 * vVar () 2)) ^ m) =
      ((hermiteMatchingCoeff n m : ℂ) * mu ^ (n - 2 * m) * (-(1 / 4 : ℂ)) ^ m) •
        (uVar () (((n - m : ℕ) : ℂ) - 1 / 2) * vVar () ((n : ℂ) - 1 / 2)) := by
  rw [smul_pow, smul_pow, mul_pow, mul_pow, uVar_pow, uVar_pow, vVar_pow, vVar_pow,
    show ((hermiteMatchingCoeff n m : ℕ) : AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) =
      (hermiteMatchingCoeff n m : ℂ) • 1 by rw [← Algebra.algebraMap_eq_smul_one, map_natCast]]
  simp only [mul_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← mul_assoc]
  congr 1
  · ring
  · have hu : -(1 / 2 : ℂ) + ((n - 2 * m : ℕ) : ℂ) + (m : ℂ) = ((n - m : ℕ) : ℂ) - 1 / 2 := by
      rw [show n - m = n - 2 * m + m by omega]; push_cast; ring
    have hv : -(1 / 2 : ℂ) + ((n - 2 * m : ℕ) : ℂ) + (m : ℂ) * 2 = (n : ℂ) - 1 / 2 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    calc _ = (uVar () (-(1 / 2 : ℂ)) * uVar () (n - 2 * m : ℕ) * uVar () m) *
            (vVar () (-(1 / 2 : ℂ)) * vVar () (n - 2 * m : ℕ) * vVar () (m * 2)) := by ring
      _ = _ := by rw [uVar_mul_uVar, uVar_mul_uVar, vVar_mul_vVar, vVar_mul_vVar, hu, hv]

/-- Umbral evaluation of `\tilde{P}_n^{(-1, -1)}(μ)` (L1253–1255). -/
theorem sjPolyMM_zero_eval_eq_umbralEval (n : ℕ) (mu : ℂ) :
    (sjPolyMM ℂ 0 n).eval mu =
      umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (-(1 / 2 : ℂ)) *
        vVar () (-(1 / 2 : ℂ)) * bivHermite n (mu • (uVar () 1 * vVar () 1))
          ((-(1 / 4 : ℂ)) • (uVar () 1 * vVar () 2))) := by
  rw [sjPolyMM_zero_eq_sum_Gamma, ← Polynomial.coe_evalRingHom, map_sum,
    bivHermite_eq_sum_matchingCoeff, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [sjConnB_umbral_term mu (by omega), map_smul, smul_eq_mul,
    umbralEval_uVar_mul_vVar (isNotNonposInt_ne_zero (isNotNonposInt_nat_sub_half _))
      (isNotNonposInt_ne_zero (isNotNonposInt_nat_sub_half _))]; ring

/-- Sharp Vandermonde growth bound `‖\tilde{P}_n^{(-1, -1)}(β)‖ ≤ (‖β‖ + 1)^n`. -/
theorem norm_eval_sjPolyMM_zero_le (n : ℕ) (β : ℂ) :
    ‖(sjPolyMM ℂ 0 n).eval β‖ ≤ (‖β‖ + 1) ^ n := by
  rcases n with _ | _ | m
  · simp
  · rw [sjPolyMM_one, map_zero, add_zero, Polynomial.eval_X, pow_one]; linarith
  · rw [sjPolyMM_of_two_le ℂ 0 (by omega), Polynomial.eval_smul, ← Polynomial.coe_evalRingHom,
      map_sum, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * (m + 2) - 2) (m + 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul])
    calc ‖∑ k ∈ Icc 1 (m + 2 - 1), _‖
        ≤ ∑ k ∈ Icc 1 (m + 2 - 1),
            ((Nat.choose (m + 1) k * Nat.choose (m + 1) (m + 2 - k) : ℕ) : ℝ) *
              (‖β‖ + 1) ^ (m + 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk2 := (mem_Icc.mp hk).2
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one, norm_mul, norm_pow, Complex.norm_natCast,
            show m + 2 - 1 = m + 1 by omega]
          have h1 : ‖β - 1‖ ≤ ‖β‖ + 1 := (norm_sub_le β 1).trans_eq (by simp)
          have h2 : ‖β + 1‖ ≤ ‖β‖ + 1 := (norm_add_le β 1).trans_eq (by simp)
          calc _ ≤ ((Nat.choose (m + 1) k * Nat.choose (m + 1) (m + 2 - k) : ℕ) : ℝ) *
                  (‖β‖ + 1) ^ (m + 2 - k) * (‖β‖ + 1) ^ k := by gcongr
            _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ = (∑ k ∈ Icc 1 (m + 1),
            ((Nat.choose (m + 1) k * Nat.choose (m + 1) (m + 2 - k) : ℕ) : ℝ)) *
            (‖β‖ + 1) ^ (m + 2) := by rw [← Finset.sum_mul]; simp
      _ ≤ (Nat.choose (2 * (m + 2) - 2) (m + 2) : ℝ) * (‖β‖ + 1) ^ (m + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.sum_le_sum_of_subset (t := range (m + 3)) fun k hk ↦
            mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)).trans_eq
            (by rw [show 2 * (m + 2) - 2 = (m + 1) + (m + 1) by omega, Nat.add_choose_eq,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                fun i j ↦ (m + 1).choose i * (m + 1).choose j])

/-- Generating function `B(λ, μ) = ∑_{n ≥ 0} (λ^n / n!) \tilde{P}_n^{(-1, -1)}(μ)` (L1253). -/
noncomputable def sjConnGenB (lam mu : ℂ) : ℂ :=
  ∑' n : ℕ, (lam ^ n / (n.factorial : ℂ)) * (sjPolyMM ℂ 0 n).eval mu

theorem sjConnGenB_def (lam mu : ℂ) :
    sjConnGenB lam mu =
      ∑' n : ℕ, (lam ^ n / (n.factorial : ℂ)) * (sjPolyMM ℂ 0 n).eval mu := by rfl

private lemma sjConnGenB_term_norm_le (lam mu : ℂ) (n : ℕ) :
    ‖(lam ^ n / (n.factorial : ℂ)) * (sjPolyMM ℂ 0 n).eval mu‖ ≤
      (‖lam‖ * (‖mu‖ + 1)) ^ n / (n.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, mul_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_eval_sjPolyMM_zero_le n mu) (by positivity))
    (Nat.cast_nonneg _)

/-- Convergence of the defining series of `B(λ, μ)` for all `λ, μ ∈ ℂ` (L1253). -/
theorem sjConnGenB_hasSum (lam mu : ℂ) :
    HasSum (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℂ)) * (sjPolyMM ℂ 0 n).eval mu)
      (sjConnGenB lam mu) :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (sjConnGenB_term_norm_le lam mu)
    (NormedSpace.expSeries_div_hasSum_exp (‖lam‖ * (‖mu‖ + 1))).summable).of_norm.hasSum

/-- Exponential-order growth bound `‖B(λ, μ)‖ ≤ exp(‖λ‖ (‖μ‖ + 1))`. -/
theorem norm_sjConnGenB_le (lam mu : ℂ) :
    ‖sjConnGenB lam mu‖ ≤ Real.exp (‖lam‖ * (‖mu‖ + 1)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (‖lam‖ * (‖mu‖ + 1))
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (sjConnGenB_term_norm_le lam mu) hexp.summable
  rw [sjConnGenB_def]
  exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum
    (sjConnGenB_term_norm_le lam mu) hexp.summable).trans_eq
    (by rw [hexp.tsum_eq, Real.exp_eq_exp_ℝ]))

/-- Umbral formal power series `(uv)^{-1/2} e^{λ μ uv - λ^2 u v^2 / 4}` (L1253–1255). -/
noncomputable def sjConnGenBUM (mu : ℂ) :
    PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
  PowerSeries.mk fun n ↦
    ((n.factorial : ℂ)⁻¹) •
      (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ)) *
        bivHermite n (mu • (uVar () 1 * vVar () 1)) ((-(1 / 4 : ℂ)) • (uVar () 1 * vVar () 2)))

/-- Admissibility of `sjConnGenBUM` in `InUmbralPSDomain` (L1253–1255). -/
theorem inUmbralPSDomain_sjConnGenBUM (mu : ℂ) : InUmbralPSDomain (sjConnGenBUM mu) := by
  rw [inUmbralPSDomain_iff]; intro n
  simp only [sjConnGenBUM, PowerSeries.coeff_mk, bivHermite_eq_sum_matchingCoeff, Finset.mul_sum]
  refine inUmbralDomain_smul _ (inUmbralDomain_sum _ _ fun m hm ↦ ?_)
  rw [mem_range] at hm; rw [sjConnB_umbral_term mu (by omega)]
  exact inUmbralDomain_smul _ (inUmbralDomain_uVar_mul_vVar (isNotNonposInt_nat_sub_half _))

/-- Umbral power series identity `Î((uv)^{-1/2} e^{λ μ uv - λ^2 u v^2 / 4}) = B(λ, μ)`
(L1253–1255). -/
theorem umbralEvalPS_sjConnGenBUM (mu : ℂ) :
    umbralEvalPS (sjConnGenBUM mu) = egfOfSeq fun n ↦ (sjPolyMM ℂ 0 n).eval mu := by
  ext n
  rw [coeff_umbralEvalPS, coeff_egfOfSeq, sjConnGenBUM, PowerSeries.coeff_mk, map_smul,
    smul_eq_mul, smul_eq_mul, sjPolyMM_zero_eval_eq_umbralEval]

/-! ### Appendix D Auxiliary Umbral Identity (Eq. (A17)), Proposition 5, and Eq. (98) -/

private lemma isNotNonposInt_add_of_eq {N : ℂ} (hN : IsNotNonposInt N) (a : ℂ) (k : ℕ)
    (h : N + (k : ℂ) = a) : IsNotNonposInt a := h ▸ isNotNonposInt_add_nat hN k

private lemma one_sub_pow_eq_sum {A : Type*} [CommRing A] [Algebra ℂ A] (x : A) (p : ℕ) :
    (1 - x) ^ p = ∑ k ∈ range (p + 1), ((p.choose k : ℂ) * (-1 : ℂ) ^ k) • x ^ k := by
  rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, show (-x) ^ k = (-1 : A) ^ k * x ^ k by rw [neg_eq_neg_one_mul, mul_pow],
    Algebra.smul_def, map_mul, map_natCast, map_pow, map_neg, map_one]; ring

private lemma umbralEval_fin2_monomial {a0 b0 a1 b1 : ℂ}
    (ha0 : a0 ≠ 0) (hb0 : b0 ≠ 0) (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) :
    umbralEval (uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 a0 *
        vVar 0 b0 * uVar 1 a1 * vVar 1 b1) =
      Complex.Gamma a0 * (Complex.Gamma b0)⁻¹ * Complex.Gamma a1 * (Complex.Gamma b1)⁻¹ := by
  have hd : ∀ (x y : Fin 2 ⊕ Fin 2 ⊕ Empty), x ≠ y → ∀ c d : ℂ,
      Disjoint (Finsupp.single x c).support (Finsupp.single y d).support := fun x y hxy c d ↦ by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hxy ((mem_singleton.mp (Finsupp.support_single_subset hz1)).symm.trans
      (mem_singleton.mp (Finsupp.support_single_subset hz2)))
  let s0 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ := Finsupp.single (Sum.inl 0) a0
  let t0 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ := Finsupp.single (Sum.inr (Sum.inl 0)) b0
  let s1 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ := Finsupp.single (Sum.inl 1) a1
  let t1 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ := Finsupp.single (Sum.inr (Sum.inl 1)) b1
  have h01 : Disjoint s0.support t0.support := hd _ _ (by decide) _ _
  have h02 : Disjoint (s0 + t0).support s1.support := by
    rw [Finsupp.support_add_eq h01, Finset.disjoint_union_left]
    exact ⟨hd _ _ (by decide) _ _, hd _ _ (by decide) _ _⟩
  have h03 : Disjoint (s0 + t0 + s1).support t1.support := by
    rw [Finsupp.support_add_eq h02, Finsupp.support_add_eq h01, Finset.disjoint_union_left,
      Finset.disjoint_union_left]
    exact ⟨⟨hd _ _ (by decide) _ _, hd _ _ (by decide) _ _⟩, hd _ _ (by decide) _ _⟩
  rw [uVar_def, vVar_def, uVar_def, vVar_def, genVar_def, genVar_def, genVar_def, genVar_def,
    genMonomial_mul, genMonomial_mul, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint h03, umbralMonomialWeight_add_of_disjoint h02,
    umbralMonomialWeight_add_of_disjoint h01, umbralMonomialWeight_single_u,
    umbralMonomialWeight_single_v, umbralMonomialWeight_single_u, umbralMonomialWeight_single_v,
    ite_eq_right_iff.mpr fun h ↦ (ha0 h).elim, ite_eq_right_iff.mpr fun h ↦ (hb0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (ha1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hb1 h).elim]

private lemma appD_aux_expand (N : ℂ) (p : ℕ) :
    uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 (N + 1) * vVar 0 (N + 1) *
        uVar 1 N * vVar 1 N * vVar 0 (p : ℂ) *
        (1 - uVar 0 2 * vVar 0 1 * uVar 1 1 * vVar 1 2) ^ p =
      ∑ k ∈ range (p + 1), ((p.choose k : ℂ) * (-1 : ℂ) ^ k) •
        (uVar 0 (N + 2 * (k : ℂ) + 1) * vVar 0 (N + (k : ℂ) + (p : ℂ) + 1) *
          uVar 1 (N + (k : ℂ)) * vVar 1 (N + 2 * (k : ℂ))) := by
  rw [one_sub_pow_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, mul_pow, mul_pow, mul_pow, uVar_pow, vVar_pow, uVar_pow, vVar_pow]
  congr 1; simp only [mul_one]
  rw [show uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 (N + 1) * vVar 0 (N + 1) *
        uVar 1 N * vVar 1 N * vVar 0 (p : ℂ) *
        (uVar 0 ((k : ℂ) * 2) * vVar 0 (k : ℂ) * uVar 1 (k : ℂ) * vVar 1 ((k : ℂ) * 2)) =
      (uVar 0 (N + 1) * uVar 0 ((k : ℂ) * 2)) *
        (vVar 0 (N + 1) * vVar 0 (p : ℂ) * vVar 0 (k : ℂ)) *
        (uVar 1 N * uVar 1 (k : ℂ)) * (vVar 1 N * vVar 1 ((k : ℂ) * 2)) by ring,
    uVar_mul_uVar, vVar_mul_vVar, vVar_mul_vVar, uVar_mul_uVar, vVar_mul_vVar]
  simp only [show N + 1 + (k : ℂ) * 2 = N + 2 * (k : ℂ) + 1 by ring,
    show N + 1 + (p : ℂ) + (k : ℂ) = N + (k : ℂ) + (p : ℂ) + 1 by ring,
    show N + (k : ℂ) * 2 = N + 2 * (k : ℂ) by ring]

/-- Domain admissibility of the Appendix D auxiliary umbral expression (L1656–1659). -/
theorem inUmbralDomain_appD_aux {N : ℂ} (hN : IsNotNonposInt N) (p : ℕ) :
    InUmbralDomain (uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 (N + 1) * vVar 0 (N + 1) *
      uVar 1 N * vVar 1 N * vVar 0 (p : ℂ) *
      (1 - uVar 0 2 * vVar 0 1 * uVar 1 1 * vVar 1 2) ^ p) := by
  rw [appD_aux_expand]; refine inUmbralDomain_sum _ _ fun k _ ↦ inUmbralDomain_smul _ ?_
  rw [uVar_def, vVar_def, uVar_def, vVar_def, genVar_def, genVar_def, genVar_def, genVar_def,
    genMonomial_mul, genMonomial_mul, genMonomial_mul, genMonomial_def, inUmbralDomain_iff]
  intro α hα; rcases mem_singleton.mp (Finsupp.support_single_subset hα) with rfl
  rw [isAdmissibleExp_iff]; intro u _; fin_cases u
  · simpa using isNotNonposInt_add_of_eq hN _ (2 * k + 1) (by push_cast; ring)
  · simpa using isNotNonposInt_add_nat hN k

private lemma sum_choose_Gamma_div_eq_eulerBeta {α : ℂ} (hα : IsNotNonposInt α) (p q : ℕ) :
    ∑ k ∈ range (q + 1), (q.choose k : ℂ) * (-1 : ℂ) ^ k *
        (Complex.Gamma (α + (k : ℂ)) / Complex.Gamma (α + (k : ℂ) + (p : ℂ) + 1)) =
      (p.factorial : ℂ)⁻¹ * eulerBeta α (((p : ℂ) + 1) + (q : ℂ)) := by
  have hp1 := isNotNonposInt_nat_add_one p
  have hbeta := eulerBeta_umbral_sub_pow hα hp1
    (isNotNonposInt_add_of_eq hα _ (p + 1) (by push_cast; ring)) q
  rw [one_sub_pow_eq_sum, Finset.mul_sum, map_sum] at hbeta
  rw [hbeta, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, mul_pow, uVar_pow, vVar_pow, mul_one, map_smul, smul_eq_mul,
    show uVar (𝒰 := Fin 2) (𝒱 := Unit) (𝒳 := Empty) 0 α * uVar 1 ((p : ℂ) + 1) *
        vVar () (α + ((p : ℂ) + 1)) * (uVar 0 (k : ℂ) * vVar () (k : ℂ)) =
      (uVar 0 α * uVar 0 (k : ℂ)) * uVar 1 ((p : ℂ) + 1) *
        (vVar () (α + ((p : ℂ) + 1)) * vVar () (k : ℂ)) by ring,
    uVar_mul_uVar, vVar_mul_vVar,
    show α + ((p : ℂ) + 1) + (k : ℂ) = (α + (k : ℂ)) + ((p : ℂ) + 1) by ring,
    ← eulerBeta_eq_umbralEval (isNotNonposInt_add_nat hα k) hp1
      (isNotNonposInt_add_of_eq hα _ (k + p + 1) (by push_cast; ring)),
    eulerBeta_def, Complex.Gamma_nat_eq_factorial,
    show (α + (k : ℂ)) + ((p : ℂ) + 1) = α + (k : ℂ) + (p : ℂ) + 1 by ring]
  field_simp [Nat.cast_ne_zero.mpr p.factorial_ne_zero]

/-- Appendix D auxiliary umbral identity (L1653–1725): for all `N ∈ ℂ \ ℤ_{≤ 0}` and `p ≥ 1`,
`Î((u₁ v₁)^{N+1} (u₂ v₂)^N v₁^p (1 - u₁² v₁ u₂ v₂²)^p) = 0`. -/
theorem umbralEval_appD_aux_zero {N : ℂ} (hN : IsNotNonposInt N) {p : ℕ} (hp : 1 ≤ p) :
    umbralEval (uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 (N + 1) * vVar 0 (N + 1) *
      uVar 1 N * vVar 1 N * vVar 0 (p : ℂ) *
      (1 - uVar 0 2 * vVar 0 1 * uVar 1 1 * vVar 1 2) ^ p) = 0 := by
  let G : ℂ → ℕ → ℂ := fun α k ↦
    Complex.Gamma (α + (k : ℂ)) / Complex.Gamma (α + (k : ℂ) + (p : ℂ) + 1)
  rw [appD_aux_expand, map_sum]
  have hterm : ∀ k ∈ range (p + 1),
      umbralEval (((p.choose k : ℂ) * (-1 : ℂ) ^ k) •
          (uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 (N + 2 * (k : ℂ) + 1) *
            vVar 0 (N + (k : ℂ) + (p : ℂ) + 1) *
            uVar 1 (N + (k : ℂ)) * vVar 1 (N + 2 * (k : ℂ)))) =
        N * ((p.choose k : ℂ) * (-1 : ℂ) ^ k * G N k) +
          2 * ((p.choose k : ℂ) * (-1 : ℂ) ^ k * (k : ℂ) * G N k) := fun k _ ↦ by
    have hN2k := isNotNonposInt_add_of_eq hN (N + 2 * (k : ℂ)) (2 * k) (by push_cast; ring)
    have hN2k1 := isNotNonposInt_add_of_eq hN (N + 2 * (k : ℂ) + 1) (2 * k + 1) (by push_cast; ring)
    have hNkp :=
      isNotNonposInt_add_of_eq hN (N + (k : ℂ) + (p : ℂ) + 1) (k + p + 1) (by push_cast; ring)
    rw [map_smul, smul_eq_mul, umbralEval_fin2_monomial (isNotNonposInt_ne_zero hN2k1)
      (isNotNonposInt_ne_zero hNkp) (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hN k))
      (isNotNonposInt_ne_zero hN2k), Complex.Gamma_add_one _ (isNotNonposInt_ne_zero hN2k)]
    simp only [G]; field_simp [isNotNonposInt_Gamma_ne_zero hN2k]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum2 : ∑ k ∈ range (p + 1), (p.choose k : ℂ) * (-1 : ℂ) ^ k * (k : ℂ) * G N k =
      -(p : ℂ) * ∑ j ∈ range p, ((p - 1).choose j : ℂ) * (-1 : ℂ) ^ j * G (N + 1) j := by
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch : (p.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) = (p : ℂ) * ((p - 1).choose j : ℂ) := by
      have h := Nat.add_one_mul_choose_eq (p - 1) j; rw [Nat.sub_add_cancel hp] at h
      exact_mod_cast (by linarith : p.choose (j + 1) * (j + 1) = p * (p - 1).choose j)
    have hG : G N (j + 1) = G (N + 1) j := by
      simp only [G, show N + ((j + 1 : ℕ) : ℂ) = (N + 1) + (j : ℂ) by push_cast; ring]
    rw [pow_succ, hG]; linear_combination ((-1 : ℂ) ^ j * G (N + 1) j * (-1)) * hch
  rw [hsum2]; simp only [G]; rw [sum_choose_Gamma_div_eq_eulerBeta hN p p]
  have hsum2' := sum_choose_Gamma_div_eq_eulerBeta
    (by simpa using isNotNonposInt_add_nat hN 1) p (p - 1)
  rw [Nat.sub_add_cancel hp] at hsum2'
  rw [hsum2', show ((p : ℂ) + 1) + ((p - 1 : ℕ) : ℂ) = 2 * (p : ℂ) by
    rw [Nat.cast_sub hp]; push_cast; ring,
    show ((p : ℂ) + 1) + (p : ℂ) = 2 * (p : ℂ) + 1 by ring, eulerBeta_def, eulerBeta_def,
    show N + (2 * (p : ℂ) + 1) = N + 1 + 2 * (p : ℂ) by ring,
    Complex.Gamma_add_one N (isNotNonposInt_ne_zero hN),
    Complex.Gamma_add_one (2 * (p : ℂ)) (by exact_mod_cast (by omega : 2 * p ≠ 0))]
  ring

/-- Base case `p = 0` of Appendix D (L1728–1730):
`Î((u₁ v₁)^{N+1} (u₂ v₂)^N) = 1` for all `N ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem umbralEval_appD_zero {N : ℂ} (hN : IsNotNonposInt N) :
    umbralEval (uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0 (N + 1) * vVar 0 (N + 1) *
      uVar 1 N * vVar 1 N) = 1 := by
  have hN1 : IsNotNonposInt (N + 1) := by simpa using isNotNonposInt_add_nat hN 1
  rw [umbralEval_fin2_monomial (isNotNonposInt_ne_zero hN1) (isNotNonposInt_ne_zero hN1)
    (isNotNonposInt_ne_zero hN) (isNotNonposInt_ne_zero hN),
    mul_inv_cancel₀ (isNotNonposInt_Gamma_ne_zero hN1), one_mul,
    mul_inv_cancel₀ (isNotNonposInt_Gamma_ne_zero hN)]

/-- Formalization Note 8 witness (Appendix D, Eq. (A17) and preceding display): the auxiliary
identities are stated for `N ∈ ℝ \ {0}` and `p ∈ ℤ_{≥ 1}`, but require `N ∈ ℂ \ ℤ_{≤ 0}`
(`N = -1` lies outside `dom(Î)`, hits `Γ(-1)` poles, and gives totalized values `0 ≠ 1` at
`p = 0` and `-1 ≠ 0` at `p = 1`). -/
theorem appD_aux_neg_one_counterexample :
    let E0 : AddMonoidAlgebra ℂ ((Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
      uVar 0 ((-1 : ℂ) + 1) * vVar 0 ((-1 : ℂ) + 1) * uVar 1 (-1 : ℂ) * vVar 1 (-1 : ℂ)
    let E1 : AddMonoidAlgebra ℂ ((Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
      E0 * vVar 0 (1 : ℂ) * (1 - uVar 0 2 * vVar 0 1 * uVar 1 1 * vVar 1 2) ^ 1
    (-1 : ℝ) ≠ 0 ∧ ¬ InUmbralDomain E0 ∧ ¬ InUmbralDomain E1 ∧
      umbralEval E0 ≠ 1 ∧ umbralEval E1 ≠ 0 := by
  intro E0 E1
  let α0 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ :=
    Finsupp.single (Sum.inl 1) (-1) + Finsupp.single (Sum.inr (Sum.inl 1)) (-1)
  have hE0 : E0 = genMonomial α0 := by
    dsimp only [E0, α0]
    rw [neg_add_cancel, uVar_zero, vVar_zero, one_mul, one_mul, uVar_def, vVar_def,
      genVar_def, genVar_def, genMonomial_mul]
  let β0 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ :=
    Finsupp.single (Sum.inr (Sum.inl 0)) 1 + α0
  let β1 : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ :=
    Finsupp.single (Sum.inl 0) 2 + Finsupp.single (Sum.inr (Sum.inl 0)) 2 +
      Finsupp.single (Sum.inr (Sum.inl 1)) 1
  have hE1 : E1 = genMonomial β0 - genMonomial β1 := by
    dsimp only [E1]
    rw [hE0, pow_one, mul_one_sub]
    congr 1
    · dsimp only [β0, α0]
      rw [vVar_def, genVar_def, genMonomial_mul, add_comm]
    · dsimp only [β1, α0]
      simp only [uVar_def, vVar_def, genVar_def, genMonomial_mul]
      congr 1; ext i; rcases i with u | v | x
      · fin_cases u <;> simp
      · fin_cases v <;> simp <;> norm_num
      · exact Empty.elim x
  have hd : ∀ (x y : Fin 2 ⊕ Fin 2 ⊕ Empty), x ≠ y → ∀ c d : ℂ,
      Disjoint (Finsupp.single x c).support (Finsupp.single y d).support := fun x y hxy c d ↦ by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hxy ((mem_singleton.mp (Finsupp.support_single_subset hz1)).symm.trans
      (mem_singleton.mp (Finsupp.support_single_subset hz2)))
  have hα0_supp : α0 ∈ E0.coeff.support := by
    rw [hE0, genMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_eq_same]
    exact one_ne_zero
  have hnot0 : ¬ InUmbralDomain E0 := fun h ↦ by
    have hadm := (isAdmissibleExp_iff _).mp ((inUmbralDomain_iff _).mp h α0 hα0_supp) 1
      (by simp [α0])
    exact (isNotNonposInt_iff _).mp hadm 1 (by simp [α0])
  have hβ0_ne_β1 : β0 ≠ β1 := fun heq ↦ by
    have := congrArg (fun f : (Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ ↦ f (Sum.inl 1)) heq
    simp [β0, α0, β1] at this
  have hβ0_supp : β0 ∈ E1.coeff.support := by
    rw [hE1, AddMonoidAlgebra.coeff_sub, genMonomial_def, genMonomial_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hβ0_ne_β1, sub_zero]
    exact one_ne_zero
  have hnot1 : ¬ InUmbralDomain E1 := fun h ↦ by
    have hadm := (isAdmissibleExp_iff _).mp ((inUmbralDomain_iff _).mp h β0 hβ0_supp) 1
      (by simp [β0, α0])
    exact (isNotNonposInt_iff _).mp hadm 1 (by simp [β0, α0])
  have hGneg1 : Complex.Gamma (-1 : ℂ) = 0 := by
    simpa using Complex.Gamma_neg_nat_eq_zero 1
  have hval0 : umbralEval E0 = 0 := by
    rw [hE0, umbralEval_genMonomial]
    have hdisj : Disjoint (Finsupp.single (Sum.inl 1 : Fin 2 ⊕ Fin 2 ⊕ Empty) (-1 : ℂ)).support
        (Finsupp.single (Sum.inr (Sum.inl 1) : Fin 2 ⊕ Fin 2 ⊕ Empty) (-1 : ℂ)).support :=
      hd _ _ (by decide) _ _
    rw [umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_u,
      ite_eq_right (by norm_num), hGneg1, zero_mul]
  have hval1 : umbralEval E1 = -1 := by
    rw [hE1, map_sub, umbralEval_genMonomial, umbralEval_genMonomial]
    have hdisj0 : Disjoint
        (Finsupp.single (Sum.inr (Sum.inl 0) : Fin 2 ⊕ Fin 2 ⊕ Empty) (1 : ℂ)).support
        α0.support := by
      rw [Finsupp.support_add_eq (hd _ _ (by decide) _ _), Finset.disjoint_union_right]
      exact ⟨hd _ _ (by decide) _ _, hd _ _ (by decide) _ _⟩
    have hβ0w : umbralMonomialWeight β0 = 0 := by
      dsimp only [β0]
      rw [umbralMonomialWeight_add_of_disjoint hdisj0, show umbralMonomialWeight α0 = 0 by
        simpa [hE0, umbralEval_genMonomial] using hval0, mul_zero]
    have hdisj1a : Disjoint
        (Finsupp.single (Sum.inl 0 : Fin 2 ⊕ Fin 2 ⊕ Empty) (2 : ℂ)).support
        (Finsupp.single (Sum.inr (Sum.inl 0) : Fin 2 ⊕ Fin 2 ⊕ Empty) (2 : ℂ)).support :=
      hd _ _ (by decide) _ _
    have hdisj1b : Disjoint
        (Finsupp.single (Sum.inl 0 : Fin 2 ⊕ Fin 2 ⊕ Empty) (2 : ℂ) +
          Finsupp.single (Sum.inr (Sum.inl 0) : Fin 2 ⊕ Fin 2 ⊕ Empty) (2 : ℂ)).support
        (Finsupp.single (Sum.inr (Sum.inl 1) : Fin 2 ⊕ Fin 2 ⊕ Empty) (1 : ℂ)).support := by
      rw [Finsupp.support_add_eq hdisj1a, Finset.disjoint_union_left]
      exact ⟨hd _ _ (by decide) _ _, hd _ _ (by decide) _ _⟩
    have hβ1w : umbralMonomialWeight β1 = 1 := by
      dsimp only [β1]
      rw [umbralMonomialWeight_add_of_disjoint hdisj1b,
        umbralMonomialWeight_add_of_disjoint hdisj1a, umbralMonomialWeight_single_u,
        umbralMonomialWeight_single_v, umbralMonomialWeight_single_v,
        ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
        show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
        Complex.Gamma_one]
      norm_num
    rw [hβ0w, hβ1w]; norm_num
  exact ⟨by norm_num, hnot0, hnot1, by rw [hval0]; norm_num, by rw [hval1]; norm_num⟩

/-- Pointwise connection identity `∑_{n=0}^M A_{M, n} \tilde{P}_n^{(-1, -1)}(β) = β^M`,
proved via `umbralEval_appD_aux_zero` and `umbralEval_appD_zero` (L1151, L1642–1732). -/
theorem sum_sjConnCoeff_mul_eval_sjPolyMM_zero (M : ℕ) (β : ℂ) :
    ∑ n ∈ range (M + 1), sjConnCoeff ℂ M n * (sjPolyMM ℂ 0 n).eval β = β ^ M := by
  let c : ℕ → ℂ := fun p ↦
    (M.factorial : ℂ) / (((M - 2 * p).factorial : ℂ) * (p.factorial : ℂ)) *
      (4 : ℂ)⁻¹ ^ p * β ^ (M - 2 * p)
  let E : ℕ → AddMonoidAlgebra ℂ ((Fin 2 ⊕ Fin 2 ⊕ Empty) →₀ ℂ) := fun p ↦
    uVar 0 ((((M - 2 * p : ℕ) : ℂ) - 1 / 2) + 1) * vVar 0 ((((M - 2 * p : ℕ) : ℂ) - 1 / 2) + 1) *
      uVar 1 (((M - 2 * p : ℕ) : ℂ) - 1 / 2) * vVar 1 (((M - 2 * p : ℕ) : ℂ) - 1 / 2) *
      vVar 0 (p : ℂ) * (1 - uVar 0 2 * vVar 0 1 * uVar 1 1 * vVar 1 2) ^ p
  rw [sum_range_step_two M _ fun n _ hnd ↦ by
    rw [sjConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, zero_mul]]
  have hinner : ∑ k ∈ range (M / 2 + 1),
      sjConnCoeff ℂ M (M - 2 * k) * (sjPolyMM ℂ 0 (M - 2 * k)).eval β =
      ∑ p ∈ range (M / 2 + 1), c p * umbralEval (E p) := by
    have hlhs : ∑ k ∈ range (M / 2 + 1),
        sjConnCoeff ℂ M (M - 2 * k) * (sjPolyMM ℂ 0 (M - 2 * k)).eval β =
        ∑ a ∈ (range (M / 2 + 1)).sigma fun k ↦ range ((M - 2 * k) / 2 + 1),
          sjConnCoeff ℂ M (M - 2 * a.1) *
            (sjGammaCoeff (M - 2 * a.1) a.2 * β ^ (M - 2 * a.1 - 2 * a.2)) := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sjPolyMM_zero_eq_sum_Gamma, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, sjGammaCoeff]
    have hrhs : ∑ p ∈ range (M / 2 + 1), c p * umbralEval (E p) =
        ∑ b ∈ (range (M / 2 + 1)).sigma fun p ↦ range (p + 1), c b.1 *
          umbralEval (((b.1.choose b.2 : ℂ) * (-1 : ℂ) ^ b.2) •
            (uVar (𝒰 := Fin 2) (𝒱 := Fin 2) (𝒳 := Empty) 0
                ((((M - 2 * b.1 : ℕ) : ℂ) - 1 / 2) + 2 * (b.2 : ℂ) + 1) *
              vVar 0 ((((M - 2 * b.1 : ℕ) : ℂ) - 1 / 2) + (b.2 : ℂ) + (b.1 : ℂ) + 1) *
              uVar 1 ((((M - 2 * b.1 : ℕ) : ℂ) - 1 / 2) + (b.2 : ℂ)) *
              vVar 1 ((((M - 2 * b.1 : ℕ) : ℂ) - 1 / 2) + 2 * (b.2 : ℂ)))) := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [E]; rw [appD_aux_expand, map_sum, Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun a _ ↦ ⟨a.1 + a.2, a.2⟩)
      (fun ⟨k, j⟩ ha ↦ by
        rcases mem_sigma.mp ha with ⟨hk, hj⟩; dsimp only at hk hj ⊢; rw [mem_range] at hk hj
        exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩)
      (fun ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq ↦ by
        simp only [Sigma.mk.inj_iff] at heq; rcases heq with ⟨h1, h2⟩
        rcases eq_of_heq h2 with rfl; ext <;> dsimp <;> omega)
      (fun ⟨p, j⟩ hb ↦ by
        rcases mem_sigma.mp hb with ⟨hp, hj⟩; dsimp only at hp hj ⊢; rw [mem_range] at hp hj
        exact ⟨⟨p - j, j⟩, mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),
          mem_range.mpr (by dsimp; omega)⟩, by simp [Nat.sub_add_cancel (by omega : j ≤ p)]⟩)
      fun ⟨k, j⟩ ha ↦ ?_
    rcases mem_sigma.mp ha with ⟨hk, hj⟩; dsimp only at hk hj ⊢
    rw [mem_range] at hk hj; set p := k + j; set L := M - 2 * p
    have hN := isNotNonposInt_nat_sub_half L
    have hN2j :=
      isNotNonposInt_add_of_eq hN (((L : ℂ) - 1 / 2) + 2 * (j : ℂ)) (2 * j) (by push_cast; ring)
    have hN2j1 := isNotNonposInt_add_of_eq hN (((L : ℂ) - 1 / 2) + 2 * (j : ℂ) + 1) (2 * j + 1)
      (by push_cast; ring)
    have hNjp := isNotNonposInt_add_of_eq hN (((L : ℂ) - 1 / 2) + (j : ℂ) + (p : ℂ) + 1)
      (j + p + 1) (by push_cast; ring)
    simp only [c]
    rw [map_smul, smul_eq_mul, umbralEval_fin2_monomial (isNotNonposInt_ne_zero hN2j1)
      (isNotNonposInt_ne_zero hNjp) (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hN j))
      (isNotNonposInt_ne_zero hN2j), sjConnCoeff_eq_Gamma_ratio (by omega), sjGammaCoeff,
      hermiteMatchingCoeff_cast (K := ℂ) (by omega), show M - 2 * k - 2 * j = L by omega,
      show (((M - 2 * k : ℕ) : ℂ) + 1 / 2) = ((L : ℂ) - 1 / 2) + 2 * (j : ℂ) + 1 by
        rw [show M - 2 * k = L + 2 * j by omega]; push_cast; ring,
      show (((M - k : ℕ) : ℂ) + 1 / 2) = ((L : ℂ) - 1 / 2) + (j : ℂ) + (p : ℂ) + 1 by
        rw [show M - k = L + j + p by omega]; push_cast; ring,
      show (((M - 2 * k - j : ℕ) : ℂ) - 1 / 2) = ((L : ℂ) - 1 / 2) + (j : ℂ) by
        rw [show M - 2 * k - j = L + j by omega]; push_cast; ring,
      show (((M - 2 * k : ℕ) : ℂ) - 1 / 2) = ((L : ℂ) - 1 / 2) + 2 * (j : ℂ) by
        rw [show M - 2 * k = L + 2 * j by omega]; push_cast; ring,
      cast_choose_eq_div (show j ≤ p by omega), show p - j = k by omega,
      show (4 : ℂ)⁻¹ ^ p = (4 : ℂ)⁻¹ ^ k * (4 : ℂ)⁻¹ ^ j by rw [← pow_add],
      show -(1 / 4 : ℂ) = (-1 : ℂ) * (4 : ℂ)⁻¹ by ring, mul_pow, inv_pow, inv_pow]
    dsimp only [L] at hNjp hN2j ⊢
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0), pow_ne_zero j (by norm_num : (4 : ℂ) ≠ 0),
      isNotNonposInt_Gamma_ne_zero hNjp, isNotNonposInt_Gamma_ne_zero hN2j]
  rw [hinner, Finset.sum_eq_single 0]
  · simp only [c, E, mul_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_self (Nat.cast_ne_zero.mpr M.factorial_ne_zero : (M.factorial : ℂ) ≠ 0), pow_zero,
      Nat.cast_zero, vVar_zero]
    rw [one_mul, umbralEval_appD_zero (isNotNonposInt_nat_sub_half M), mul_one]
  · intro p _ hp0
    rw [show umbralEval (E p) = 0 from umbralEval_appD_aux_zero
      (isNotNonposInt_nat_sub_half (M - 2 * p)) (Nat.pos_of_ne_zero hp0), mul_zero]
  · intro h0; exact (h0 (mem_range.mpr (Nat.succ_pos _))).elim

private lemma map_sjPolyMM_zero (L : Type*) [Field L] [CharZero L] (n : ℕ) :
    (sjPolyMM ℚ 0 n).map (algebraMap ℚ L) = sjPolyMM L 0 n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [sjPolyMM_of_two_le ℚ 0 (by omega), sjPolyMM_of_two_le L 0 (by omega),
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sum]
    exact congrArg₂ (· * ·) (by simp) (Finset.sum_congr rfl fun _ _ ↦ by simp)

private lemma map_sjConnCoeff (L : Type*) [Field L] [CharZero L] (M n : ℕ) :
    algebraMap ℚ L (sjConnCoeff ℚ M n) = sjConnCoeff L M n := by
  simp only [sjConnCoeff_def]; split_ifs <;> simp

private lemma map_sjConn_sum (L : Type*) [Field L] [CharZero L] (M : ℕ) :
    (∑ n ∈ range (M + 1), Polynomial.C (sjConnCoeff ℚ M n) * sjPolyMM ℚ 0 n).map
        (algebraMap ℚ L) =
      ∑ n ∈ range (M + 1), Polynomial.C (sjConnCoeff L M n) * sjPolyMM L 0 n := by
  rw [Polynomial.map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_sjConnCoeff L M n, map_sjPolyMM_zero L n]

/-- Equation (98): `X^M = ∑_{n=0}^M A_{M, n} \tilde{P}_n^{(-1, -1)}(X)` over any
characteristic-zero field `K`. -/
theorem X_pow_eq_sum_sjConnCoeff (K : Type*) [Field K] [CharZero K] (M : ℕ) :
    (Polynomial.X : Polynomial K) ^ M =
      ∑ n ∈ range (M + 1), Polynomial.C (sjConnCoeff K M n) * sjPolyMM K 0 n := by
  have hQ : (Polynomial.X : Polynomial ℚ) ^ M =
      ∑ n ∈ range (M + 1), Polynomial.C (sjConnCoeff ℚ M n) * sjPolyMM ℚ 0 n := by
    apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [Polynomial.map_pow, Polynomial.map_X, map_sjConn_sum ℂ M]
    apply Polynomial.funext; intro β
    rw [Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    exact (sum_sjConnCoeff_mul_eval_sjPolyMM_zero M β).symm
  simpa [map_sjConn_sum K M] using congrArg (Polynomial.map (algebraMap ℚ K)) hQ

private lemma continuous_tsum_pow_of_exp_bound {a : ℕ → ℂ} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ha : ∀ r : ℕ, ‖a r‖ ≤ M * C ^ r / (r.factorial : ℝ)) :
    Continuous fun w : ℂ ↦ ∑' r : ℕ, a r * w ^ r := by
  rw [continuous_iff_continuousAt]; intro w₀
  set R := ‖w₀‖ + 1; have hR : 0 ≤ R := by positivity
  have hcont : ContinuousOn (fun w : ℂ ↦ ∑' r : ℕ, a r * w ^ r) (Metric.closedBall 0 R) := by
    refine continuousOn_tsum (u := fun r : ℕ ↦ M * ((C * R) ^ r / (r.factorial : ℝ)))
      (fun r ↦ (continuous_const.mul (continuous_pow r)).continuousOn)
      ((NormedSpace.expSeries_div_hasSum_exp (C * R)).summable.mul_left M) fun r w hw ↦ ?_
    rw [norm_mul, norm_pow, mul_pow]
    exact (mul_le_mul (ha r) (pow_le_pow_left₀ (norm_nonneg w)
      (by simpa [Metric.mem_closedBall] using hw) r) (by positivity) (by positivity)).trans_eq
      (by ring)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball, R]))

private lemma summable_norm_pow_and_tsum_le {a : ℕ → ℂ} {M C : ℝ}
    (ha : ∀ r : ℕ, ‖a r‖ ≤ M * C ^ r / (r.factorial : ℝ)) (z : ℂ) :
    (Summable fun r : ℕ ↦ ‖a r * z ^ r‖) ∧
      ∑' r : ℕ, ‖a r * z ^ r‖ ≤ M * Real.exp (C * ‖z‖) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (C * ‖z‖)
  have hle : ∀ r : ℕ, ‖a r * z ^ r‖ ≤ M * ((C * ‖z‖) ^ r / (r.factorial : ℝ)) := fun r ↦ by
    rw [norm_mul, norm_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_right (ha r) (by positivity)).trans_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hexp.summable.mul_left M)
  exact ⟨hs, (hs.tsum_le_tsum hle (hexp.summable.mul_left M)).trans_eq
    (by rw [tsum_mul_left, hexp.tsum_eq, Real.exp_eq_exp_ℝ])⟩

private lemma integral_tsum_pow_mul_conj_pow {a b : ℕ → ℂ} {M C D : ℝ} (hM : 0 ≤ M)
    (ha : ∀ r : ℕ, ‖a r‖ ≤ M * C ^ r / (r.factorial : ℝ))
    (hb : ∀ s : ℕ, ‖b s‖ ≤ D ^ s / (s.factorial : ℝ)) :
    ∫ w : ℂ, (∑' r : ℕ, a r * w ^ r) * (∑' s : ℕ, b s * (starRingEnd ℂ w) ^ s)
        ∂Complex.gaussianPlanarMeasure 1 =
      ∑' p : ℕ × ℕ, if p.1 = p.2 then (p.1.factorial : ℂ) * a p.1 * b p.1 else 0 := by
  let μ := Complex.gaussianPlanarMeasure 1
  let F : ℕ × ℕ → ℂ → ℂ := fun p w ↦ (a p.1 * w ^ p.1) * (b p.2 * (starRingEnd ℂ w) ^ p.2)
  have hcont : ∀ p : ℕ × ℕ, Continuous (F p) := fun p ↦
    (continuous_const.mul (continuous_pow p.1)).mul
      (continuous_const.mul (Complex.continuous_conj.pow p.2))
  have hA := fun w : ℂ ↦ summable_norm_pow_and_tsum_le ha w
  have hB := fun w : ℂ ↦
    summable_norm_pow_and_tsum_le (M := 1) (fun s ↦ by simpa using hb s) (starRingEnd ℂ w)
  have hfin : ∑' p : ℕ × ℕ, ∫⁻ w : ℂ, ‖F p w‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum fun p ↦ (hcont p).eNorm.aemeasurable]
    refine ne_top_of_le_ne_top
      ((integrable_exp_mul_norm_gaussianPlanarMeasure (C + D)).const_mul M).2.ne
      (lintegral_mono fun w ↦ ?_)
    have hfn : Summable fun r ↦ ‖‖a r * w ^ r‖‖ :=
      (hA w).1.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hgn : Summable fun s ↦ ‖‖b s * (starRingEnd ℂ w) ^ s‖‖ :=
      (hB w).1.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hFnorm : Summable fun p : ℕ × ℕ ↦ ‖F p w‖ :=
      (summable_mul_of_summable_norm hfn hgn).congr fun p ↦ (norm_mul _ _).symm
    have hsum_le : ∑' p : ℕ × ℕ, ‖F p w‖ ≤ M * Real.exp ((C + D) * ‖w‖) := by
      rw [show ∑' p : ℕ × ℕ, ‖F p w‖ =
          (∑' r, ‖a r * w ^ r‖) * ∑' s, ‖b s * (starRingEnd ℂ w) ^ s‖ by
        rw [tsum_mul_tsum_of_summable_norm hfn hgn]; congr 1; funext p
        exact norm_mul (a p.1 * w ^ p.1) (b p.2 * (starRingEnd ℂ w) ^ p.2)]
      exact (mul_le_mul (hA w).2 (hB w).2 (tsum_nonneg fun _ ↦ norm_nonneg _)
        (by positivity)).trans_eq (by
          rw [one_mul, Complex.norm_conj, mul_assoc, ← Real.exp_add]; congr 2; ring)
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hFnorm,
      Real.norm_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hsum_le
  rw [show (fun w : ℂ ↦ (∑' r, a r * w ^ r) * (∑' s, b s * (starRingEnd ℂ w) ^ s)) =
      fun w ↦ ∑' p : ℕ × ℕ, F p w from
        funext fun w ↦ tsum_mul_tsum_of_summable_norm (hA w).1 (hB w).1,
    integral_tsum (fun p ↦ (hcont p).aestronglyMeasurable) hfin]
  congr 1; funext p
  rw [show F p = fun w : ℂ ↦ (a p.1 * b p.2) * (w ^ p.1 * (starRingEnd ℂ w) ^ p.2) by
      ext w; simp only [F]; ring,
    integral_const_mul, integral_gaussianPlanarMeasure_one,
    planar_gaussian_monomial_integral p.1 p.2]
  split_ifs with h
  · rw [h]; ring
  · simp

private noncomputable def sjConnACoeff (α : ℂ) (r : ℕ) : ℂ :=
  (α ^ r / (r.factorial : ℂ)) *
    (Complex.Gamma ((r : ℂ) + 1 / 2) * Complex.regularizedHGFun 0 {(r : ℂ) + 1 / 2} (α ^ 2 / 4))

private lemma norm_sjConnACoeff_le (α : ℂ) (r : ℕ) :
    ‖sjConnACoeff α r‖ ≤ Real.exp (‖α‖ ^ 2 / 2) * ‖α‖ ^ r / (r.factorial : ℝ) := by
  have hhg := norm_regularizedHGFun_half_le r (α ^ 2); rw [norm_pow] at hhg
  rw [sjConnACoeff, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hhg (by positivity)).trans_eq (by ring)

private lemma sjConnGenA_eq_tsum (α w : ℂ) :
    sjConnGenA α w = ∑' r : ℕ, sjConnACoeff α r * w ^ r := by
  rw [← (sjConnGenA_hasSum_regularizedHGFun α w).tsum_eq]
  congr 1; funext r; simp only [sjConnACoeff, mul_pow]; ring

private lemma sjConnGenB_conj_eq_tsum (β w : ℂ) :
    sjConnGenB (starRingEnd ℂ w) β =
      ∑' n : ℕ, ((sjPolyMM ℂ 0 n).eval β / (n.factorial : ℂ)) * (starRingEnd ℂ w) ^ n := by
  rw [sjConnGenB_def]; congr 1; funext n; ring

private lemma norm_sjConnBCoeff_le (β : ℂ) (s : ℕ) :
    ‖(sjPolyMM ℂ 0 s).eval β / (s.factorial : ℂ)‖ ≤ (‖β‖ + 1) ^ s / (s.factorial : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_eval_sjPolyMM_zero_le s β) (Nat.cast_nonneg _)

/-- Unconditional integrability of the integrand in Proposition 5 (Eq. (108)) for all `α, β ∈ ℂ`
(L1261). -/
theorem integrable_planar_gaussian_sjConnGen (α β : ℂ) :
    Integrable (fun w : ℂ ↦
      Real.exp (-‖w‖ ^ 2) • (sjConnGenA α w * sjConnGenB (starRingEnd ℂ w) β)) volume := by
  rw [← integrable_gaussianPlanarMeasure_one_iff]
  have hcont : Continuous fun w : ℂ ↦ sjConnGenA α w * sjConnGenB (starRingEnd ℂ w) β := by
    simp_rw [sjConnGenA_eq_tsum, sjConnGenB_conj_eq_tsum]
    exact (continuous_tsum_pow_of_exp_bound (Real.exp_pos _).le (norm_nonneg α)
      (norm_sjConnACoeff_le α)).mul ((continuous_tsum_pow_of_exp_bound (C := ‖β‖ + 1)
        zero_le_one (by positivity) fun n ↦ by
          simpa using norm_sjConnBCoeff_le β n).comp Complex.continuous_conj)
  refine ((integrable_exp_mul_norm_gaussianPlanarMeasure (‖α‖ + ‖β‖ + 1)).const_mul
    (Real.exp (‖α‖ ^ 2 / 2))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul (norm_sjConnGenA_le α w) (norm_sjConnGenB_le _ β) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq
    (by rw [Complex.norm_conj, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)

/-- Proposition 5 (Eq. (108), Appendix D):
`(1/π) ∫ e^{-|w|^2} A(α, w) B(\bar{w}, β) d^2w = exp(α β)` for all `α, β ∈ ℂ`. -/
theorem planar_gaussian_sjConnGen_integral (α β : ℂ) :
    (Real.pi : ℂ)⁻¹ *
        ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) • (sjConnGenA α w * sjConnGenB (starRingEnd ℂ w) β) =
      Complex.exp (α * β) := by
  rw [← integral_gaussianPlanarMeasure_one]
  simp_rw [sjConnGenA_eq_tsum, sjConnGenB_conj_eq_tsum]
  rw [integral_tsum_pow_mul_conj_pow (Real.exp_pos _).le (norm_sjConnACoeff_le α)
    (norm_sjConnBCoeff_le β)]
  let T : ℕ × ℕ → ℂ := fun p ↦ sjConnATerm α 1 p.1 p.2 * (sjPolyMM ℂ 0 p.1).eval β
  have hT_sum : Summable T := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (summable_mul_of_summable_norm
        (summable_expSeries_norm (‖α‖ * (‖β‖ + 1)) (by positivity))
        (summable_expSeries_norm (‖α ^ 2‖ / 2) (by positivity)))).of_norm
    rw [show T p = sjConnATerm α 1 p.1 p.2 * (sjPolyMM ℂ 0 p.1).eval β from rfl, norm_mul]
    exact (mul_le_mul (norm_sjConnATerm_le α 1 p) (norm_eval_sjPolyMM_zero_le p.1 β)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_one, mul_pow]; ring)
  have hT_eq_exp : ∑' p : ℕ × ℕ, T p = Complex.exp (α * β) := by
    have hsig : Summable fun p : Σ M : ℕ, Fin (M / 2 + 1) ↦ T (p.1 - 2 * p.2.1, p.2.1) := by
      simpa only [Function.comp_def, sigmaHalfEquiv_apply] using
        sigmaHalfEquiv.summable_iff.mpr hT_sum
    rw [← sigmaHalfEquiv.tsum_eq T]
    simp_rw [sigmaHalfEquiv_apply]
    rw [hsig.tsum_sigma' fun M ↦ (hasSum_fintype _).summable]; simp_rw [tsum_fintype]
    have hM_eq : ∀ M : ℕ, ∑ k : Fin (M / 2 + 1), T (M - 2 * k.1, k.1) =
        (α * β) ^ M / (M.factorial : ℂ) := fun M ↦ by
      rw [Fin.sum_univ_eq_sum_range fun k ↦ T (M - 2 * k, k), mul_pow, mul_div_right_comm,
        ← sum_sjConnCoeff_mul_eval_sjPolyMM_zero M β,
        sum_range_step_two M _ fun n _ hnd ↦ by
          rw [sjConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, zero_mul],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
      have hle : 2 * k ≤ M := by omega
      simp only [T, sjConnATerm_def, mul_one]
      rw [hypergeomCoeff_nil_half, sjConnCoeff_eq_Gamma_ratio hle,
        show M - 2 * k + k = M - k by omega, div_pow, ← pow_mul,
        ← show α ^ (M - 2 * k) * α ^ (2 * k) = α ^ M by rw [← pow_add, Nat.sub_add_cancel hle]]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0),
        isNotNonposInt_Gamma_ne_zero (isNotNonposInt_nat_add_half (M - k))]
    simp_rw [hM_eq]
    simpa [Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (α * β)).tsum_eq
  have hsigT : Summable fun p : Σ _ : ℕ, ℕ ↦ T (p.1, p.2) :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hT_sum
  have hseries : HasSum (fun r : ℕ ↦
      (r.factorial : ℂ) * sjConnACoeff α r * ((sjPolyMM ℂ 0 r).eval β / (r.factorial : ℂ)))
      (Complex.exp (α * β)) := by
    rw [← hT_eq_exp, hT_sum.tsum_prod' fun r ↦ hT_sum.comp_injective (Prod.mk_right_injective r)]
    refine hsigT.sigma.hasSum.congr_fun fun r ↦ ?_
    have hinner := (((hasSum_hypergeomCoeff_nil_half r (α ^ 2 / 4)).mul_left
      (α ^ r / (r.factorial : ℂ))).mul_right ((sjPolyMM ℂ 0 r).eval β)).tsum_eq
    simp only [T, sjConnATerm_def, mul_one] at hinner ⊢
    rw [hinner]; simp only [sjConnACoeff]
    field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  have hdiag : Function.Injective (fun r : ℕ ↦ (r, r)) := fun _ _ h ↦ (Prod.mk.inj h).1
  exact ((Function.Injective.hasSum_iff hdiag fun p hp ↦ by
    simp only [Set.mem_range, not_exists] at hp
    exact ite_eq_right_iff.mpr fun h ↦ (hp p.1 (Prod.ext rfl h)).elim).mp
    (hseries.congr_fun fun r ↦ by simp)).tsum_eq

end Papers.arxiv_1810_09793
