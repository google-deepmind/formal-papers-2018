module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf, "Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach",
arXiv:1805.07273v1, https://arxiv.org/abs/1805.07273v1, Phys. Rev. E 98, 022136 (2018),
DOI: 10.1103/PhysRevE.98.022136. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1805_07273.Decomposition
public import Papers.arxiv_1805_07273.OptimizationMethod

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Monomial Basis Selection, Polynomial Degree Bounds, and 1D Lower-Bound Behavior

This module formalizes Section III.C (Sections III.C.1–III.C.2) of R. D. Brackston, A. Wynn,
and M. P. H. Stumpf, *Construction of quasi-potentials for stochastic dynamical systems: an
optimization approach* (`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136, 2018):

1. **Sub-orthogonal degree upper bound (Section III.C.1, Eq. (17))**: proves that if
   `polyCurlInner f U ≤ 0` everywhere (in particular, if `IsSubOrthogonal (polyVecEval f)
   (polyEval U)` holds), then `U.totalDegree ≤ sup_i (f i).totalDegree + 1`.
2. **Full monomial basis counts and 3D minimal basis (Section III.C & Section III.C.1,
   Eqs. (18)–(19))**: verifies the binomial monomial counts `35` for `(n, d) = (3, 4)` and `70`
   (rather than `40`) for `(n, d) = (4, 4)`, computes `∑ i, x_i f_i` for the 3D minimal-basis
   drift, and constructs explicit rational feasibility witnesses for both `IsSOSLyapunovFeasible`
   and `IsOrthProgramFeasible`.
3. **One-dimensional lower-bound analysis (Section III.C.2, Eqs. (20)–(21))**: analyzes
   `f(x) = x - x^3 + β` with exact potential `U(x) = (1 / 4) x^4 - (1 / 2) x^2 - β x + C_0`,
   proving sufficient-pressure failure at `q = 2` for every `β : ℝ`, infeasibility at `q = 6`,
   and the sharp quartic threshold `ε < 1 / 4` at `q = 4`.

## Main declarations

* `Papers.arxiv_1805_07273.totalDegree_le_max_drift_degree_add_one`,
  `Papers.arxiv_1805_07273.totalDegree_le_max_drift_degree_add_one_of_isSubOrthogonal`.
* `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_three_four`,
  `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_four_four`.
* `Papers.arxiv_1805_07273.minimalBasis3DDrift`,
  `Papers.arxiv_1805_07273.minimalBasis3DDrift_max_totalDegree`,
  `Papers.arxiv_1805_07273.minimalBasis3DDrift_sum_X_mul`,
  `Papers.arxiv_1805_07273.isSOSLyapunovFeasible_minimalBasis3DDrift`,
  `Papers.arxiv_1805_07273.isOrthProgramFeasible_minimalBasis3DDrift`.
* `Papers.arxiv_1805_07273.drift1D`, `Papers.arxiv_1805_07273.potential1D`,
  `Papers.arxiv_1805_07273.isOrthogonal_potential1D`,
  `Papers.arxiv_1805_07273.sufficient_pressure_failure_q2`,
  `Papers.arxiv_1805_07273.infeasible_q6`,
  `Papers.arxiv_1805_07273.valid_bound_q4`.

## Source correspondence

* Section III.C (Sections III.C.1–III.C.2, Eqs. (16)–(21)):
  `Papers.arxiv_1805_07273.totalDegree_le_max_drift_degree_add_one`,
  `Papers.arxiv_1805_07273.totalDegree_le_max_drift_degree_add_one_of_isSubOrthogonal`,
  `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_three_four`,
  `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_four_four`,
  `Papers.arxiv_1805_07273.minimalBasis3DDrift`,
  `Papers.arxiv_1805_07273.minimalBasis3DDrift_max_totalDegree`,
  `Papers.arxiv_1805_07273.minimalBasis3DDrift_sum_X_mul`,
  `Papers.arxiv_1805_07273.isSOSLyapunovFeasible_minimalBasis3DDrift`,
  `Papers.arxiv_1805_07273.isOrthProgramFeasible_minimalBasis3DDrift`,
  `Papers.arxiv_1805_07273.drift1D`, `Papers.arxiv_1805_07273.potential1D`,
  `Papers.arxiv_1805_07273.isOrthogonal_potential1D`,
  `Papers.arxiv_1805_07273.sufficient_pressure_failure_q2`,
  `Papers.arxiv_1805_07273.infeasible_q6`,
  `Papers.arxiv_1805_07273.valid_bound_q4`.

## Formalization notes

* Section III.C reports `40` monomials for `n = 4, d = 4`; the true binomial count is
  `(4 + 4).choose 4 = 70` (`Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_four_four`).
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_1805_07273

section MonomialBasisAndExamples

private lemma isHomogeneous_eval_smul {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (t : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i ↦ t * x i) p = t ^ k * MvPolynomial.eval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i : Fin n, d i = k := by
    have hm := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_one] using hm
  simp only [eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma totalDegree_pderiv_le {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hhom : (MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent k p)).IsHomogeneous
      (k - 1) := (MvPolynomial.homogeneousComponent_isHomogeneous k p).pderiv
  have hk_le : k ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact hhom.totalDegree_le.trans (Nat.sub_le_sub_right hk_le 1)

private lemma exists_eval_ne_zero_of_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    ∃ x : Fin n → ℝ, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simp [h x])

private lemma exists_pos_eval_of_poly_bound (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (hc : 0 < c)
    (a : ℕ → ℝ) :
    ∃ t : ℝ, 0 < c * t ^ N + ∑ k ∈ Finset.range N, a k * t ^ k := by
  let M : ℝ := ∑ k ∈ Finset.range N, |a k|
  let t : ℝ := max 1 ((M + 1) / c)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_mul : M + 1 ≤ c * t := by
    have h1 : (M + 1) / c ≤ t := le_max_right _ _
    exact (div_le_iff₀ hc).mp h1 |>.trans_eq (mul_comm t c)
  have hsum_abs : ∑ k ∈ Finset.range N, a k * t ^ k ≥ -(M * t ^ (N - 1)) := by
    have h1 : |∑ k ∈ Finset.range N, a k * t ^ k| ≤ M * t ^ (N - 1) := by
      calc |∑ k ∈ Finset.range N, a k * t ^ k|
          ≤ ∑ k ∈ Finset.range N, |a k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range N, |a k| * t ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
        _ ≤ ∑ k ∈ Finset.range N, |a k| * t ^ (N - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < N := Finset.mem_range.mp hk
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ ht1 (Nat.le_pred_of_lt hk_lt)) (abs_nonneg _)
        _ = M * t ^ (N - 1) := (Finset.sum_mul _ _ _).symm
    exact neg_le_of_abs_le h1
  have hlead : c * t ^ N = (c * t) * t ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    ring
  have hdiff : 0 < t ^ (N - 1) * (c * t - M) :=
    mul_pos (pow_pos ht_pos _) (by linarith)
  refine ⟨t, ?_⟩
  linarith [hlead, hsum_abs]

private lemma homogeneousComponent_polyCurlInner_top {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) (U : MvPolynomial (Fin n) ℝ)
    (hlt : (Finset.univ.sup fun i ↦ (f i).totalDegree) + 1 < U.totalDegree) :
    let d : ℕ := U.totalDegree
    let Ud : MvPolynomial (Fin n) ℝ := MvPolynomial.homogeneousComponent d U
    (polyCurlInner f U).totalDegree ≤ 2 * (d - 1) ∧
      MvPolynomial.homogeneousComponent (2 * (d - 1)) (polyCurlInner f U) =
        ∑ i : Fin n, MvPolynomial.pderiv i Ud ^ 2 := by
  intro d Ud
  let e : ℕ := Finset.univ.sup fun i ↦ (f i).totalDegree
  let N : ℕ := 2 * (d - 1)
  have hd2 : 2 ≤ d := by omega
  have hdeg_lt : (d - 1) + e < N := by omega
  have hUd_hom : Ud.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d U
  have hdrift_deg : (polyDriftInner f U).totalDegree < N := by
    have h1 : (polyDriftInner f U).totalDegree ≤ (d - 1) + e := by
      rw [polyDriftInner_def]
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
      refine Finset.sup_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hsup : (f i).totalDegree ≤ e := Finset.le_sup (f := fun j ↦ (f j).totalDegree)
        (Finset.mem_univ i)
      exact Nat.add_le_add (by simpa [polyGrad_apply] using totalDegree_pderiv_le i U) hsup
    exact h1.trans_lt hdeg_lt
  have hdrift_hom : MvPolynomial.homogeneousComponent N (polyDriftInner f U) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero _ _ hdrift_deg
  have hcurl_deg : (polyCurlInner f U).totalDegree ≤ N := by
    rw [polyCurlInner_def]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hdrift_deg.le ?_)
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    refine Finset.sup_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hle2 : 2 * (polyGrad U i).totalDegree ≤ N := by
      have hpd : (polyGrad U i).totalDegree ≤ d - 1 := by
        simpa [polyGrad_apply] using totalDegree_pderiv_le i U
      omega
    linarith [mul_comm (polyGrad U i).totalDegree 2]
  have hU_split : U = Ud + ∑ k ∈ Finset.range d, MvPolynomial.homogeneousComponent k U := by
    have hs := MvPolynomial.sum_homogeneousComponent U
    rw [Finset.sum_range_succ, add_comm] at hs
    exact hs.symm
  let Ulow : MvPolynomial (Fin n) ℝ := ∑ k ∈ Finset.range d, MvPolynomial.homogeneousComponent k U
  have hUlow_deg : ∀ i : Fin n, (MvPolynomial.pderiv i Ulow).totalDegree < d - 1 := by
    intro i
    rw [map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by change (0 : ℕ) < d - 1; omega)]
    intro k hk
    have hk_lt : k < d := Finset.mem_range.mp hk
    have hhom : (MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent k U)).IsHomogeneous
        (k - 1) := (MvPolynomial.homogeneousComponent_isHomogeneous k U).pderiv
    exact hhom.totalDegree_le.trans_lt (by omega)
  have hlead_hom : MvPolynomial.homogeneousComponent N (polyCurlInner f U) =
      ∑ i : Fin n, MvPolynomial.pderiv i Ud ^ 2 := by
    rw [polyCurlInner_def, map_add, hdrift_hom, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [polyGrad_apply, hU_split, map_add, add_sq, map_add, map_add]
    have h1 : MvPolynomial.homogeneousComponent N (MvPolynomial.pderiv i Ud ^ 2) =
        MvPolynomial.pderiv i Ud ^ 2 := by
      refine MvPolynomial.homogeneousComponent_eq_self ?_
      have hhom := hUd_hom.pderiv (i := i)
      simpa [N, mul_comm] using hhom.pow 2
    have h2 : MvPolynomial.homogeneousComponent N
        (2 * MvPolynomial.pderiv i Ud * MvPolynomial.pderiv i Ulow) = 0 := by
      refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      have hpd : (MvPolynomial.pderiv i Ud).totalDegree ≤ d - 1 := hUd_hom.pderiv.totalDegree_le
      calc (2 * MvPolynomial.pderiv i Ud * MvPolynomial.pderiv i Ulow).totalDegree
          ≤ (2 * MvPolynomial.pderiv i Ud).totalDegree + (MvPolynomial.pderiv i Ulow).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ (MvPolynomial.pderiv i Ud).totalDegree + (MvPolynomial.pderiv i Ulow).totalDegree := by
            gcongr
            rw [two_mul]
            exact (MvPolynomial.totalDegree_add _ _).trans_eq (max_self _)
        _ < (d - 1) + (d - 1) := Nat.add_lt_add_of_le_of_lt hpd (hUlow_deg i)
        _ = N := by omega
    have h3 : MvPolynomial.homogeneousComponent N (MvPolynomial.pderiv i Ulow ^ 2) = 0 := by
      refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      calc (MvPolynomial.pderiv i Ulow ^ 2).totalDegree
          ≤ 2 * (MvPolynomial.pderiv i Ulow).totalDegree :=
            (MvPolynomial.totalDegree_pow _ 2).trans (by rw [mul_comm])
        _ < 2 * (d - 1) := Nat.mul_lt_mul_of_pos_left (hUlow_deg i) (by decide)
    rw [h1, h2, h3, add_zero, add_zero]
  exact ⟨hcurl_deg, hlead_hom⟩

/-- **Polynomial degree bound**: if `polyCurlInner f U` evaluates to `≤ 0` everywhere on
`Fin n → ℝ`, then `U.totalDegree ≤ (Finset.univ.sup fun i ↦ (f i).totalDegree) + 1`. -/
theorem totalDegree_le_max_drift_degree_add_one {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {U : MvPolynomial (Fin n) ℝ}
    (hsub : ∀ x : Fin n → ℝ, MvPolynomial.eval x (polyCurlInner f U) ≤ 0) :
    U.totalDegree ≤ (Finset.univ.sup fun i ↦ (f i).totalDegree) + 1 := by
  by_contra hlt
  push Not at hlt
  set d : ℕ := U.totalDegree
  have hd2 : 2 ≤ d := by omega
  let Ud : MvPolynomial (Fin n) ℝ := MvPolynomial.homogeneousComponent d U
  have hUd_ne : Ud ≠ 0 := by
    intro h0
    have hlt_d : U.totalDegree < d := by
      have hsumU : U = ∑ k ∈ Finset.range d, MvPolynomial.homogeneousComponent k U := by
        have hs := MvPolynomial.sum_homogeneousComponent U
        rw [Finset.sum_range_succ] at hs
        change (∑ k ∈ Finset.range d, MvPolynomial.homogeneousComponent k U) + Ud = U at hs
        rw [h0, add_zero] at hs
        exact hs.symm
      conv_lhs => rw [hsumU]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by omega : 0 < d)]
      intro k hk
      have hkl : k < d := Finset.mem_range.mp hk
      exact (MvPolynomial.homogeneousComponent_isHomogeneous k U).totalDegree_le.trans_lt hkl
    omega
  have hUd_hom : Ud.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d U
  have hsum_ne : ∑ i : Fin n, X i * MvPolynomial.pderiv i Ud ≠ 0 := by
    rw [hUd_hom.sum_X_mul_pderiv]
    intro h0
    have hsm : ((d : ℝ) • Ud) = 0 := by simpa [nsmul_eq_mul] using h0
    rcases smul_eq_zero.mp hsm with hd0 | hUd0
    · have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact this hd0
    · exact hUd_ne hUd0
  have hex_i : ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ Ud ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hsum_ne (Finset.sum_eq_zero fun i _ ↦ by simp [hnone i])
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero_of_ne_zero hi₀
  let c : ℝ := ∑ i : Fin n, MvPolynomial.eval x₀ (MvPolynomial.pderiv i Ud) ^ 2
  have hc_pos : 0 < c := by
    have hterm : 0 < MvPolynomial.eval x₀ (MvPolynomial.pderiv i₀ Ud) ^ 2 := sq_pos_of_ne_zero hx₀
    have hle : MvPolynomial.eval x₀ (MvPolynomial.pderiv i₀ Ud) ^ 2 ≤ c :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (MvPolynomial.eval x₀ (MvPolynomial.pderiv i Ud)))
        (Finset.mem_univ i₀)
    linarith
  obtain ⟨hcurl_deg, hlead_hom⟩ := homogeneousComponent_polyCurlInner_top f U hlt
  let N : ℕ := 2 * (d - 1)
  have hN_pos : 1 ≤ N := by omega
  let a : ℕ → ℝ := fun k ↦ MvPolynomial.eval x₀
    (MvPolynomial.homogeneousComponent k (polyCurlInner f U))
  obtain ⟨t, ht_pos⟩ := exists_pos_eval_of_poly_bound N hN_pos c hc_pos a
  have heval_eq : MvPolynomial.eval (fun i ↦ t * x₀ i) (polyCurlInner f U) =
      c * t ^ N + ∑ k ∈ Finset.range N, a k * t ^ k := by
    have hdecomp : polyCurlInner f U =
        ∑ k ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent k (polyCurlInner f U) := by
      have hs := MvPolynomial.sum_homogeneousComponent (polyCurlInner f U)
      conv_lhs => rw [← hs]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hcurl_deg)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)
    conv_lhs => rw [hdecomp]
    rw [map_sum, Finset.sum_range_succ, hlead_hom]
    have htop : MvPolynomial.eval (fun i ↦ t * x₀ i)
        (∑ i : Fin n, MvPolynomial.pderiv i Ud ^ 2) = c * t ^ N := by
      have hhom : (∑ i : Fin n, MvPolynomial.pderiv i Ud ^ 2).IsHomogeneous N :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
          simpa [N, mul_comm] using (hUd_hom.pderiv (i := i)).pow 2
      rw [isHomogeneous_eval_smul hhom t x₀, mul_comm]
      simp only [map_sum, map_pow, c]
    rw [htop, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [isHomogeneous_eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous k _) t x₀,
      mul_comm]
  have hle := hsub (fun i ↦ t * x₀ i)
  linarith

/-- **Polynomial degree bound from `IsSubOrthogonal`**: if `polyVecEval f` and `polyEval U`
satisfy `IsSubOrthogonal`, then
`U.totalDegree ≤ (Finset.univ.sup fun i ↦ (f i).totalDegree) + 1`. -/
theorem totalDegree_le_max_drift_degree_add_one_of_isSubOrthogonal {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {U : MvPolynomial (Fin n) ℝ}
    (hsub : IsSubOrthogonal (polyVecEval f) (polyEval U)) :
    U.totalDegree ≤ (Finset.univ.sup fun i ↦ (f i).totalDegree) + 1 := by
  refine totalDegree_le_max_drift_degree_add_one fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  have hy := isSubOrthogonal_iff.mp hsub y
  rw [inner_gradient_curlComponent_polyVecEval] at hy
  simpa [y] using hy

/-- For `n = 3` and `d = 4`, the monomial basis cardinality
`Fintype.card (BoundedDegreeIndex (Fin 3) 4)` equals `35`. -/
theorem card_boundedDegreeIndex_fin_three_four :
    Fintype.card (BoundedDegreeIndex (Fin 3) 4) = 35 := by
  rw [card_boundedDegreeIndex, Fintype.card_fin]
  decide

/-- For `n = 4` and `d = 4`, `(4 + 4).choose 4 = 70` (not `40`) and the monomial basis
cardinality `Fintype.card (BoundedDegreeIndex (Fin 4) 4)` equals `70`. -/
theorem card_boundedDegreeIndex_fin_four_four :
    (4 + 4).choose 4 = 70 ∧ (4 + 4).choose 4 ≠ 40 ∧
      Fintype.card (BoundedDegreeIndex (Fin 4) 4) = 70 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [card_boundedDegreeIndex, Fintype.card_fin]
  decide

/-- Three-dimensional polynomial drift vector field `f(x) = (x₁ - x₁³, -x₂³, -x₃³)`. -/
def minimalBasis3DDrift : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![X 0 - X 0 ^ 3, -(X 1 ^ 3), -(X 2 ^ 3)]

/-- Definitional unfolding of `minimalBasis3DDrift`. -/
theorem minimalBasis3DDrift_def :
    minimalBasis3DDrift = ![X 0 - X 0 ^ 3, -(X 1 ^ 3), -(X 2 ^ 3)] := by rfl

/-- Component evaluation of `minimalBasis3DDrift`. -/
@[simp, grind =]
theorem minimalBasis3DDrift_apply (i : Fin 3) :
    minimalBasis3DDrift i = ![X 0 - X 0 ^ 3, -(X 1 ^ 3), -(X 2 ^ 3)] i := by rfl

/-- Maximum component total degree of `minimalBasis3DDrift` equals `3`. -/
theorem minimalBasis3DDrift_max_totalDegree :
    (Finset.univ.sup fun i : Fin 3 ↦ (minimalBasis3DDrift i).totalDegree) = 3 := by
  have hneg : ∀ j : Fin 3, (-(X j ^ 3 : MvPolynomial (Fin 3) ℝ)).totalDegree = 3 := fun j ↦ by
    rw [X_pow_eq_monomial, ← map_neg, totalDegree_monomial _ (by norm_num)]
    simp
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · fin_cases i
    · rw [minimalBasis3DDrift_apply]
      dsimp only [Matrix.cons_val_zero]
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (hneg 0).le
    · rw [minimalBasis3DDrift_apply]
      exact (hneg 1).le
    · rw [minimalBasis3DDrift_apply]
      exact (hneg 2).le
  · have h1 : (minimalBasis3DDrift 1).totalDegree = 3 := by
      rw [minimalBasis3DDrift_apply]
      exact hneg 1
    calc 3 = (minimalBasis3DDrift 1).totalDegree := h1.symm
      _ ≤ Finset.univ.sup fun i : Fin 3 ↦ (minimalBasis3DDrift i).totalDegree :=
        Finset.le_sup (f := fun i : Fin 3 ↦ (minimalBasis3DDrift i).totalDegree)
          (Finset.mem_univ 1)

/-- Polynomial identity `∑ i, x_i f_i = x₁² - x₁⁴ - x₂⁴ - x₃⁴` for `minimalBasis3DDrift`. -/
theorem minimalBasis3DDrift_sum_X_mul :
    ∑ i : Fin 3, X i * minimalBasis3DDrift i =
      X 0 ^ 2 - X 0 ^ 4 - X 1 ^ 4 - X 2 ^ 4 := by
  rw [Fin.sum_univ_three]
  have h0 : minimalBasis3DDrift 0 = X 0 - X 0 ^ 3 := by simp
  have h1 : minimalBasis3DDrift 1 = -(X 1 ^ 3) := by simp
  have h2 : minimalBasis3DDrift 2 = -(X 2 ^ 3) := by simp
  rw [h0, h1, h2, mul_sub, mul_neg, mul_neg]
  have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) * X 0 = X 0 ^ 2 := (pow_two _).symm
  have hx03 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) * X 0 ^ 3 = X 0 ^ 4 := by
    rw [← pow_succ']
  have hx13 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) * X 1 ^ 3 = X 1 ^ 4 := by
    rw [← pow_succ']
  have hx23 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) * X 2 ^ 3 = X 2 ^ 4 := by
    rw [← pow_succ']
  rw [hx0, hx03, hx13, hx23]
  abel

private lemma minimalBasis3D_U_eq (c₀ : ℝ) :
    let p : Fin 4 → MvPolynomial (Fin 3) ℝ := ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4, X 0 ^ 2]
    let c : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, -(1 / 2)]
    (C c₀ + ∑ j : Fin 4, C (c j) * p j : MvPolynomial (Fin 3) ℝ) =
      C c₀ + C (1 / 4 : ℝ) * X 0 ^ 4 + C (1 / 4 : ℝ) * X 1 ^ 4 +
        C (1 / 4 : ℝ) * X 2 ^ 4 - C (1 / 2 : ℝ) * X 0 ^ 2 := by
  intro p c
  rw [Fin.sum_univ_four]
  change C c₀ + (C (1 / 4 : ℝ) * X 0 ^ 4 + C (1 / 4 : ℝ) * X 1 ^ 4 +
      C (1 / 4 : ℝ) * X 2 ^ 4 + C (-(1 / 2 : ℝ)) * X 0 ^ 2) = _
  rw [map_neg]
  ring

private lemma minimalBasis3D_polyGrad_eq (c₀ : ℝ) :
    let p : Fin 4 → MvPolynomial (Fin 3) ℝ := ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4, X 0 ^ 2]
    let c : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, -(1 / 2)]
    let U : MvPolynomial (Fin 3) ℝ := C c₀ + ∑ j : Fin 4, C (c j) * p j
    polyGrad U 0 = X 0 ^ 3 - X 0 ∧ polyGrad U 1 = X 1 ^ 3 ∧ polyGrad U 2 = X 2 ^ 3 := by
  intro p c U
  have hU : U = C c₀ + C (1 / 4 : ℝ) * X 0 ^ 4 + C (1 / 4 : ℝ) * X 1 ^ 4 +
      C (1 / 4 : ℝ) * X 2 ^ 4 - C (1 / 2 : ℝ) * X 0 ^ 2 := minimalBasis3D_U_eq c₀
  have hc14 : C (1 / 4 : ℝ) * (4 : MvPolynomial (Fin 3) ℝ) = 1 := by
    rw [show (4 : MvPolynomial (Fin 3) ℝ) = C 4 from (map_ofNat _ 4).symm, ← map_mul]
    norm_num
  have hc12 : C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 3) ℝ) = 1 := by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [polyGrad_apply, hU]
    simp only [map_sub, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero, mul_one, add_zero]
    push_cast
    linear_combination (X 0 ^ 3) * hc14 - X 0 * hc12
  · rw [polyGrad_apply, hU]
    simp only [map_sub, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, mul_one, add_zero, sub_zero]
    push_cast
    linear_combination (X 1 ^ 3) * hc14
  · rw [polyGrad_apply, hU]
    simp only [map_sub, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, mul_one, add_zero, sub_zero]
    push_cast
    linear_combination (X 2 ^ 3) * hc14

private lemma minimalBasis3D_halfDeg_le (i : Fin 3) (a b : ℝ) :
    (C a * X i ^ 2 - C b : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
  rw [sub_eq_add_neg, show -(C b : MvPolynomial (Fin 3) ℝ) = C (-b) from (map_neg C b).symm]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · rw [MvPolynomial.totalDegree_C]
    decide

/-- Explicit rational feasibility witness showing `minimalBasis3DDrift` satisfies
`IsSOSLyapunovFeasible` at half-degree `d = 3` using the minimal basis
`[x₁⁴, x₂⁴, x₃⁴, x₁²]`. -/
theorem isSOSLyapunovFeasible_minimalBasis3DDrift :
    IsSOSLyapunovFeasible 3 minimalBasis3DDrift
      ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4, X 0 ^ 2]
      (1 / 4 : ℝ) (11 / 16 : ℝ) ![1 / 4, 1 / 4, 1 / 4, -(1 / 2)] := by
  rw [isSOSLyapunovFeasible_iff]
  dsimp only
  let p : Fin 4 → MvPolynomial (Fin 3) ℝ := ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4, X 0 ^ 2]
  let c : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, -(1 / 2)]
  let U : MvPolynomial (Fin 3) ℝ := C (11 / 16 : ℝ) + ∑ j : Fin 4, C (c j) * p j
  let h0 : MvPolynomial (Fin 3) ℝ := C (1 / 2 : ℝ) * X 0 ^ 2 - C (3 / 4 : ℝ)
  let h1 : MvPolynomial (Fin 3) ℝ := C (1 / 2 : ℝ) * X 1 ^ 2 - C (1 / 4 : ℝ)
  let h2 : MvPolynomial (Fin 3) ℝ := C (1 / 2 : ℝ) * X 2 ^ 2 - C (1 / 4 : ℝ)
  have hU_eq : U = C (11 / 16 : ℝ) + C (1 / 4 : ℝ) * X 0 ^ 4 + C (1 / 4 : ℝ) * X 1 ^ 4 +
      C (1 / 4 : ℝ) * X 2 ^ 4 - C (1 / 2 : ℝ) * X 0 ^ 2 :=
    minimalBasis3D_U_eq (11 / 16 : ℝ)
  have hU_bnd : U - C (1 / 4 : ℝ) * ∑ i : Fin 3, X i ^ 2 = h0 ^ 2 + h1 ^ 2 + h2 ^ 2 := by
    rw [hU_eq, Fin.sum_univ_three]
    dsimp only [h0, h1, h2]
    have hc14 : C (1 / 2 : ℝ) * C (1 / 2 : ℝ) = (C (1 / 4 : ℝ) : MvPolynomial (Fin 3) ℝ) := by
      rw [← map_mul]; norm_num
    have hc32 : (2 : MvPolynomial (Fin 3) ℝ) * C (1 / 2 : ℝ) * C (3 / 4 : ℝ) =
        C (1 / 2 : ℝ) + C (1 / 4 : ℝ) := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat _ 2).symm, ← map_mul, ← map_mul,
        ← map_add]
      norm_num
    have hc14' : (2 : MvPolynomial (Fin 3) ℝ) * C (1 / 2 : ℝ) * C (1 / 4 : ℝ) =
        C (1 / 4 : ℝ) := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat _ 2).symm, ← map_mul, ← map_mul]
      norm_num
    have hconst : (C (3 / 4 : ℝ) : MvPolynomial (Fin 3) ℝ) ^ 2 + C (1 / 4 : ℝ) ^ 2 +
        C (1 / 4 : ℝ) ^ 2 = C (11 / 16 : ℝ) := by
      simp only [← map_pow, ← map_add]; norm_num
    linear_combination -(X 0 ^ 4 * hc14) - (X 1 ^ 4 * hc14) - (X 2 ^ 4 * hc14) +
      X 0 ^ 2 * hc32 + X 1 ^ 2 * hc14' + X 2 ^ 2 * hc14' - hconst
  obtain ⟨hg0, hg1, hg2⟩ := minimalBasis3D_polyGrad_eq (11 / 16 : ℝ)
  have hdrift_eq : -polyDriftInner minimalBasis3DDrift U =
      (X 0 ^ 3 - X 0) ^ 2 + (X 1 ^ 3) ^ 2 + (X 2 ^ 3) ^ 2 := by
    rw [polyDriftInner_def, Fin.sum_univ_three, hg0, hg1, hg2]
    have hm0 : minimalBasis3DDrift 0 = X 0 - X 0 ^ 3 := by simp
    have hm1 : minimalBasis3DDrift 1 = -(X 1 ^ 3) := by simp
    have hm2 : minimalBasis3DDrift 2 = -(X 2 ^ 3) := by simp
    rw [hm0, hm1, hm2]
    ring
  refine ⟨by norm_num, ?_, ?_⟩
  · change IsBoundedDegreeSOS 3 (U - C (1 / 4 : ℝ) * ∑ i : Fin 3, X i ^ 2)
    rw [hU_bnd]
    exact ((isBoundedDegreeSOS_sq (minimalBasis3D_halfDeg_le 0 _ _)).add
      (isBoundedDegreeSOS_sq (minimalBasis3D_halfDeg_le 1 _ _))).add
      (isBoundedDegreeSOS_sq (minimalBasis3D_halfDeg_le 2 _ _))
  · change IsBoundedDegreeSOS 3 (-polyDriftInner minimalBasis3DDrift U)
    rw [hdrift_eq]
    have hd0 : (X (0 : Fin 3) ^ 3 - X 0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
      rw [sub_eq_add_neg,
        show -(X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) = C (-1 : ℝ) * X 0 by simp]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      decide
    exact ((isBoundedDegreeSOS_sq hd0).add (isBoundedDegreeSOS_sq (by simp))).add
      (isBoundedDegreeSOS_sq (by simp))

/-- Explicit rational feasibility witness showing `minimalBasis3DDrift` satisfies
`IsOrthProgramFeasible` at half-degree `d = 3` with minimal basis `[x₁⁴, x₂⁴, x₃⁴, x₁²]` and
quartic lower-bound monomials `[x₁⁴, x₂⁴, x₃⁴]`. -/
theorem isOrthProgramFeasible_minimalBasis3DDrift :
    IsOrthProgramFeasible 3 minimalBasis3DDrift
      ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4, X 0 ^ 2]
      ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4]
      (1 : ℝ) ![1 / 4, 1 / 4, 1 / 4, -(1 / 2)] ![3 / 16, 1 / 4, 1 / 4] := by
  rw [isOrthProgramFeasible_iff]
  dsimp only
  let p : Fin 4 → MvPolynomial (Fin 3) ℝ := ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4, X 0 ^ 2]
  let b : Fin 3 → MvPolynomial (Fin 3) ℝ := ![X 0 ^ 4, X 1 ^ 4, X 2 ^ 4]
  let c : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, -(1 / 2)]
  let ε : Fin 3 → ℝ := ![3 / 16, 1 / 4, 1 / 4]
  let U : MvPolynomial (Fin 3) ℝ := C (1 : ℝ) + ∑ j : Fin 4, C (c j) * p j
  let B : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, C (ε i) * b i
  have hU_eq : U = C (1 : ℝ) + C (1 / 4 : ℝ) * X 0 ^ 4 + C (1 / 4 : ℝ) * X 1 ^ 4 +
      C (1 / 4 : ℝ) * X 2 ^ 4 - C (1 / 2 : ℝ) * X 0 ^ 2 :=
    minimalBasis3D_U_eq (1 : ℝ)
  have hB_eq : B = C (3 / 16 : ℝ) * X 0 ^ 4 + C (1 / 4 : ℝ) * X 1 ^ 4 +
      C (1 / 4 : ℝ) * X 2 ^ 4 := by
    dsimp only [B, b, ε]
    rw [Fin.sum_univ_three]
    rfl
  have hsub_eq : U - B = (C (1 / 4 : ℝ) * X 0 ^ 2 - C (1 : ℝ)) ^ 2 := by
    rw [hU_eq, hB_eq]
    have hc16 : (C (1 / 4 : ℝ) - C (3 / 16 : ℝ) : MvPolynomial (Fin 3) ℝ) = C (1 / 4 : ℝ) ^ 2 := by
      rw [← map_sub, ← map_pow]; norm_num
    have hc12 : (2 : MvPolynomial (Fin 3) ℝ) * C (1 / 4 : ℝ) * C (1 : ℝ) = C (1 / 2 : ℝ) := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat _ 2).symm, ← map_mul, ← map_mul]
      norm_num
    have hc1sq : (C (1 : ℝ) : MvPolynomial (Fin 3) ℝ) ^ 2 = C (1 : ℝ) := by
      rw [← map_pow]; norm_num
    linear_combination X 0 ^ 4 * hc16 + X 0 ^ 2 * hc12 - hc1sq
  obtain ⟨hg0, hg1, hg2⟩ := minimalBasis3D_polyGrad_eq (1 : ℝ)
  have hcurl_eq : polyCurlInner minimalBasis3DDrift U = 0 := by
    rw [polyCurlInner_def, polyDriftInner_def, Fin.sum_univ_three, Fin.sum_univ_three,
      hg0, hg1, hg2]
    have hm0 : minimalBasis3DDrift 0 = X 0 - X 0 ^ 3 := by simp
    have hm1 : minimalBasis3DDrift 1 = -(X 1 ^ 3) := by simp
    have hm2 : minimalBasis3DDrift 2 = -(X 2 ^ 3) := by simp
    rw [hm0, hm1, hm2]
    ring
  refine ⟨?_, ?_⟩
  · change IsBoundedDegreeSOS 3 (U - B)
    rw [hsub_eq]
    exact isBoundedDegreeSOS_sq (minimalBasis3D_halfDeg_le 0 _ _)
  · change IsBoundedDegreeSOS 3 (-polyCurlInner minimalBasis3DDrift U)
    rw [hcurl_eq, neg_zero]
    exact isBoundedDegreeSOS_zero 3

/-- One-dimensional bistable drift `f(x) = x - x³ + β`. -/
def drift1D (β x : ℝ) : ℝ := x - x ^ 3 + β

/-- Definitional unfolding of `drift1D`. -/
theorem drift1D_def (β x : ℝ) : drift1D β x = x - x ^ 3 + β := by rfl

/-- Pointwise evaluation of `drift1D`. -/
@[simp, grind =]
theorem drift1D_apply (β x : ℝ) : drift1D β x = x - x ^ 3 + β := by rfl

/-- Exact 1D orthogonal potential `U(x) = (1 / 4) x⁴ - (1 / 2) x² - β x + C₀`
for `drift1D β`. -/
def potential1D (β C₀ x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2 - β * x + C₀

/-- Definitional unfolding of `potential1D`. -/
theorem potential1D_def (β C₀ x : ℝ) :
    potential1D β C₀ x = (1 / 4 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2 - β * x + C₀ := by rfl

/-- Pointwise evaluation of `potential1D`. -/
@[simp, grind =]
theorem potential1D_apply (β C₀ x : ℝ) :
    potential1D β C₀ x = (1 / 4 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2 - β * x + C₀ := by rfl

/-- The 1D potential `potential1D β C₀` gives an orthogonal decomposition for `drift1D β`. -/
theorem isOrthogonal_potential1D (β C₀ : ℝ) :
    IsOrthogonal (drift1D β) (potential1D β C₀) := by
  refine isOrthogonal_iff.mpr fun x ↦ ?_
  have hd : HasDerivAt (potential1D β C₀) (x ^ 3 - x - β) x := by
    have h4 := ((hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ))
    have h2 := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    have h1 := ((hasDerivAt_id x).const_mul β)
    refine (((h4.sub h2).sub h1).add_const C₀).congr_deriv ?_
    ring
  have hg : gradient (potential1D β C₀) x = x ^ 3 - x - β := by
    rw [gradient_eq_deriv', hd.deriv]
  have hc : curlComponent (drift1D β) (potential1D β C₀) x = 0 := by
    simp [curlComponent_apply, hg]
  rw [hc, inner_zero_right]

/-- **Sufficient-pressure failure for quadratic lower bounds (`q = 2`)**: for any `β : ℝ`,
arbitrarily small `δ ∈ (0, 1 / 4]`, and arbitrarily large `ε > 0`, choosing `c₀ > 0` sufficiently
large makes `U(x) = δ (x⁴ - 2 x² - 4 β x) + c₀` satisfy both `ε x² ≤ U x` and
`IsSubOrthogonal (drift1D β) U`. -/
theorem sufficient_pressure_failure_q2 (β : ℝ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      let U : ℝ → ℝ := fun x ↦ δ * (x ^ 4 - 2 * x ^ 2 - 4 * β * x) + c₀
      (∀ x : ℝ, ε * x ^ 2 ≤ U x) ∧ IsSubOrthogonal (drift1D β) U := by
  let c₀ : ℝ := (2 * δ + ε + 1) ^ 2 / (4 * δ) + 4 * δ ^ 2 * β ^ 2
  have hc₀ : 0 < c₀ := by
    have h1 : 0 < (2 * δ + ε + 1) ^ 2 / (4 * δ) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have h2 : 0 ≤ 4 * δ ^ 2 * β ^ 2 := by positivity
    linarith
  refine ⟨c₀, hc₀, ?_⟩
  intro U
  refine ⟨fun x ↦ ?_, isSubOrthogonal_iff.mpr fun x ↦ ?_⟩
  · have hsq1 : 0 ≤ (Real.sqrt δ * x ^ 2 - (2 * δ + ε + 1) / (2 * Real.sqrt δ)) ^ 2 :=
      sq_nonneg _
    have hsq2 : 0 ≤ (x - 2 * δ * β) ^ 2 := sq_nonneg _
    have hsd : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
    have hsq_eq :
        (Real.sqrt δ * x ^ 2 - (2 * δ + ε + 1) / (2 * Real.sqrt δ)) ^ 2 +
          (x - 2 * δ * β) ^ 2 = U x - ε * x ^ 2 := by
      have hrr : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
      dsimp only [U, c₀]
      field_simp [hsd]
      rw [hrr]
      ring
    linarith
  · have hd : HasDerivAt U (4 * δ * (x ^ 3 - x - β)) x := by
      have h1 := ((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 2)).sub
        ((hasDerivAt_id x).const_mul (4 * β))).const_mul δ).add_const c₀
      refine h1.congr_deriv ?_
      ring
    have hg : gradient U x = 4 * δ * (x ^ 3 - x - β) := by
      rw [gradient_eq_deriv', hd.deriv]
    rw [curlComponent_apply, hg, drift1D_apply, RCLike.inner_apply, conj_trivial]
    have hprod :
        (x - x ^ 3 + β + 4 * δ * (x ^ 3 - x - β)) * (4 * δ * (x ^ 3 - x - β)) =
          -(4 * δ * (1 - 4 * δ) * (x ^ 3 - x - β) ^ 2) := by ring
    rw [hprod]
    have h1 : 0 ≤ 4 * δ * (1 - 4 * δ) * (x ^ 3 - x - β) ^ 2 := by
      have h14 : 0 ≤ 1 - 4 * δ := by linarith
      positivity
    linarith

/-- **Infeasibility for sextic lower bounds (`q = 6`)**: when `0 < ε`, no quartic polynomial
`c₃ x⁴ + c₂ x² + c₁ x + c₀` can dominate `ε x⁶` on all of `ℝ`. -/
theorem infeasible_q6 (c₃ c₂ c₁ c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ x : ℝ, ε * x ^ 6 ≤ c₃ * x ^ 4 + c₂ * x ^ 2 + c₁ * x + c₀ := by
  intro h
  let a : ℕ → ℝ := fun k ↦
    if k = 4 then -c₃ else if k = 2 then -c₂ else if k = 1 then -c₁ else if k = 0 then -c₀ else 0
  obtain ⟨t, ht⟩ := exists_pos_eval_of_poly_bound 6 (by decide) ε hε a
  have hsum : (∑ k ∈ Finset.range 6, a k * t ^ k) = -(c₃ * t ^ 4 + c₂ * t ^ 2 + c₁ * t + c₀) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
    norm_num
    ring
  rw [hsum] at ht
  linarith [h t]

/-- **Sharp quartic lower-bound threshold (`q = 4`)**: for `potential1D β C₀`, any global bound
`ε x⁴ ≤ potential1D β C₀ x` forces `ε ≤ 1 / 4`, `ε = 1 / 4` is never globally achieved, and every
`ε < 1 / 4` is achieved for sufficiently large `C₀`. -/
theorem valid_bound_q4 (β : ℝ) :
    (∀ C₀ ε : ℝ, (∀ x : ℝ, ε * x ^ 4 ≤ potential1D β C₀ x) → ε ≤ 1 / 4) ∧
      (∀ C₀ : ℝ, ¬ ∀ x : ℝ, (1 / 4 : ℝ) * x ^ 4 ≤ potential1D β C₀ x) ∧
      ∀ ε : ℝ, ε < 1 / 4 → ∃ C₀ : ℝ, ∀ x : ℝ, ε * x ^ 4 ≤ potential1D β C₀ x := by
  refine ⟨?_, ?_, ?_⟩
  · intro C₀ ε h
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ε - 1 / 4 := by linarith
    let a : ℕ → ℝ := fun k ↦
      if k = 2 then (1 / 2 : ℝ) else if k = 1 then β else if k = 0 then -C₀ else 0
    obtain ⟨t, ht⟩ := exists_pos_eval_of_poly_bound 4 (by decide) (ε - 1 / 4) hpos a
    have hsum : (∑ k ∈ Finset.range 4, a k * t ^ k) = (1 / 2 : ℝ) * t ^ 2 + β * t - C₀ := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
      norm_num
      ring
    rw [hsum] at ht
    have hle := h t
    simp only [potential1D_apply] at hle
    linarith
  · intro C₀ h
    let a : ℕ → ℝ := fun k ↦ if k = 1 then β else if k = 0 then -C₀ else 0
    obtain ⟨t, ht⟩ := exists_pos_eval_of_poly_bound 2 (by decide) (1 / 2 : ℝ) (by norm_num) a
    have hsum : (∑ k ∈ Finset.range 2, a k * t ^ k) = β * t - C₀ := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
      norm_num
      ring
    rw [hsum] at ht
    have hle := h t
    simp only [potential1D_apply] at hle
    linarith
  · intro ε hε
    let δ : ℝ := 1 / 4 - ε
    have hδ : 0 < δ := sub_pos.mpr hε
    refine ⟨(1 / 2 + 1) ^ 2 / (4 * δ) + β ^ 2 / 4, fun x ↦ ?_⟩
    have h1 : 0 ≤ (Real.sqrt δ * x ^ 2 - (1 / 2 + 1) / (2 * Real.sqrt δ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x - β / 2) ^ 2 := sq_nonneg _
    have hsd : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have hsq1 : (Real.sqrt δ * x ^ 2 - (1 / 2 + 1) / (2 * Real.sqrt δ)) ^ 2 =
        δ * x ^ 4 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 + 1) ^ 2 / (4 * δ) := by
      have hrr : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      field_simp [hsd]
      rw [hrr]
      ring
    rw [hsq1] at h1
    have hid : (1 / 4 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2 - β * x +
        ((1 / 2 + 1) ^ 2 / (4 * δ) + β ^ 2 / 4) - ε * x ^ 4 =
        ((1 / 4 - ε) * x ^ 4 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 + 1) ^ 2 / (4 * δ)) +
          (x - β / 2) ^ 2 := by ring
    have hsum : 0 ≤ ((1 / 4 - ε) * x ^ 4 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 + 1) ^ 2 / (4 * δ)) +
        (x - β / 2) ^ 2 := add_nonneg h1 h2
    simp only [potential1D_apply]
    linarith

end MonomialBasisAndExamples

end Papers.arxiv_1805_07273
