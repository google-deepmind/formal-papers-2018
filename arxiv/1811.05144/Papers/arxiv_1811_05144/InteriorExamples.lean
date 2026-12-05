module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v1),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.InteriorPoints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interior Point Examples and Counterexamples (`arXiv:1811.05144v1`, Section 3)

Formalization of all four concrete interior-point examples from Section 3:

- **Example 3.1**: quadratic objective on a Euclidean ball with invertible symmetric Hessian
  (`InteriorSuffCond` holds and `S` has the Aubin property by Theorem 3.1(b)).
- **Example 3.2**: bilinear objective with polynomial constraint (eq. (15); `InteriorNecCond`
  fails and `S` is not locally Lipschitz-like by Theorem 3.1(a)).
- **Example 3.3**: cubic interior problem `f₀(x, w) = (1/3) x³ - w² x` where `(C1)` fails yet `S`
  still possesses the Aubin property (`S(w) = {|x| = |w|}` locally).
- **Example 3.4**: quartic interior problem `f₀(x, w) = (1/4) x⁴ - w² x` answering the referee's
  question (`InteriorNecCond` holds, `(C1)` fails, and `S(w) = {w^{2/3}}` lacks the Aubin
  property).

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v1`, Section 3): Example 3.1,
Example 3.2 (eq. (15)), Example 3.3, and Example 3.4.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_1811_05144

section Helpers

private lemma gradient_real_eq_of_hasDerivAt {g : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt g d x) :
    gradient g x = d := by
  have hg : HasGradientAt g d x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hd.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm])
  exact hg.gradient

private lemma hessianXX_real_eq_of_hasDerivAt {W : Type*}
    {φ : WithLp 2 (ℝ × W) → ℝ} {p : WithLp 2 (ℝ × W)} {a : ℝ}
    (hd : HasDerivAt (fun x : ℝ ↦ partialGradX φ (WithLp.toLp 2 (x, p.snd))) a p.fst) (v : ℝ) :
    hessianXX φ p v = a * v := by
  rw [hessianXX_apply, hd.hasFDerivAt.fderiv]
  simp [smul_eq_mul, mul_comm]

private lemma hessianWX_real_eq_of_hasDerivAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : WithLp 2 (X × ℝ) → ℝ} {p : WithLp 2 (X × ℝ)}
    {b : X} (hφ : ContDiffAt ℝ 2 φ p)
    (hd : HasDerivAt (fun w : ℝ ↦ partialGradX φ (WithLp.toLp 2 (p.fst, w))) b p.snd)
    (v : X) :
    hessianWX φ p v = ⟪b, v⟫_ℝ := by
  rw [← adjoint_hessianXW_eq hφ]
  have hadj : ⟪(1 : ℝ), (ContinuousLinearMap.adjoint (hessianXW φ p)) v⟫_ℝ = ⟪b, v⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, hessianXW_apply, hd.hasFDerivAt.fderiv]
    simp
  simpa using hadj

private lemma gradient_eucl_eq_of_hasFDerivAt {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hd : HasFDerivAt g (innerSL ℝ y) x) :
    gradient g x = y := by
  have hg : HasGradientAt g y x := by rwa [hasGradientAt_iff_hasFDerivAt]
  exact hg.gradient

private lemma contDiff_eucl_coord {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ x i) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff).of_le le_top

end Helpers

/-! ### Example 3.1: Quadratic Objective on a Euclidean Ball -/

section Example31

/-- Parameter space `W = (D, c, ρ)` for Example 3.1. -/
abbrev Ex31Param (n : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin n × Fin n) × WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))

/-- Objective `f₀(x, (D, c, ρ)) = (1/2) xᵀ D x + ⟨c, x⟩` in Example 3.1. -/
noncomputable def ex31Objective (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, p.snd.fst (i, j) * p.fst i * p.fst j +
    ⟪p.snd.snd.fst, p.fst⟫_ℝ

/-- Constraint `F(x, (D, c, ρ)) = ‖x‖² - ρ²` in Example 3.1. -/
noncomputable def ex31Constraint (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n)) : ℝ :=
  ‖p.fst‖ ^ 2 - p.snd.snd.snd ^ 2

private noncomputable def ex31LinOp {n : ℕ} (D : EuclideanSpace ℝ (Fin n × Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin (fun i j : Fin n ↦ D (i, j))).toContinuousLinearMap

private lemma ex31LinOp_apply {n : ℕ} (D : EuclideanSpace ℝ (Fin n × Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ex31LinOp D v i = ∑ j : Fin n, D (i, j) * v j := rfl

private lemma ex31_partialGradX_eq {n : ℕ} (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n))
    (hsym : ∀ i j : Fin n, p.snd.fst (i, j) = p.snd.fst (j, i)) :
    partialGradX (ex31Objective n) p = ex31LinOp p.snd.fst p.fst + p.snd.snd.fst := by
  rw [partialGradX_apply]
  refine gradient_eucl_eq_of_hasFDerivAt ?_
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, p.snd.fst (i, j) * x i * x j)
      (innerSL ℝ (ex31LinOp p.snd.fst p.fst)) p.fst := by
    have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, p.snd.fst (i, j) * x i * x j)
        (∑ i : Fin n, ∑ j : Fin n,
          p.snd.fst (i, j) • (p.fst i • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
            p.fst j • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) p.fst := by
      refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p.fst :=
        ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      have hj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x j)
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p.fst :=
        ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      convert (hi.mul hj).const_mul (p.snd.fst (i, j)) using 1
      ext x; dsimp; ring
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, sum_apply, add_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ex31LinOp_apply,
      smul_eq_mul]
    change (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        p.snd.fst (i, j) * (p.fst i * v j + p.fst j * v i) =
      ∑ i : Fin n, v i * ∑ j : Fin n, p.snd.fst (i, j) * p.fst j
    have hswap : ∑ i : Fin n, ∑ j : Fin n, p.snd.fst (i, j) * (p.fst j * v i) =
        ∑ i : Fin n, ∑ j : Fin n, p.snd.fst (i, j) * (p.fst i * v j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym j i]
    simp only [Finset.mul_sum, mul_add]
    simp_rw [Finset.sum_add_distrib]
    have hfactor : ∑ i : Fin n, ∑ j : Fin n,
        1 / 2 * (p.snd.fst (i, j) * (p.fst j * v i)) =
        1 / 2 * ∑ i : Fin n, ∑ j : Fin n, p.snd.fst (i, j) * (p.fst j * v i) := by
      simp only [Finset.mul_sum]
    rw [hfactor, hswap]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]
    ring
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪p.snd.snd.fst, x⟫_ℝ)
      (innerSL ℝ p.snd.snd.fst) p.fst :=
    (innerSL ℝ p.snd.snd.fst).hasFDerivAt
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

/-- **Example 3.1**: when `D̄` is symmetric and nonsingular (`ker D̄ = {0}`) and `‖x̄‖ < ρ̄`,
`InteriorSuffCond` holds and `S` is locally Lipschitz-like around `(w̄, x̄)` by Theorem 3.1(b). -/
theorem ex31_interiorSuffCond_and_hasAubinPropertyAt {n : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} {wBar : Ex31Param n}
    (hsym : ∀ i j : Fin n, wBar.fst (i, j) = wBar.fst (j, i))
    (hker : ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, ∑ j : Fin n, wBar.fst (i, j) * v j = 0) → v = 0)
    (hball : ‖xBar‖ < wBar.snd.snd)
    (hstat : xBar ∈ stationarySet (ex31Objective n) (ex31Constraint n) wBar) :
    InteriorSuffCond (ex31Objective n) (WithLp.toLp 2 (xBar, wBar)) ∧
      VariationalAnalysis.HasAubinPropertyAt
        (stationarySet (ex31Objective n) (ex31Constraint n)) wBar xBar := by
  let p : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) := WithLp.toLp 2 (xBar, wBar)
  let fstP : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (Ex31Param n)
  let sndP : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) →L[ℝ] Ex31Param n :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (Ex31Param n)
  let fstD : Ex31Param n →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n × Fin n))
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
  let sndCR : Ex31Param n →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n × Fin n))
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
  let fstC : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let sndR : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hF_c2 : ContDiff ℝ 2 (ex31Constraint n) := by
    have h1 : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
        ‖fstP q‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (fstP.contDiff.of_le le_top)
    have h2 : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
        (sndR (sndCR (sndP q))) ^ 2) :=
      (sndR.comp (sndCR.comp sndP)).contDiff.pow 2
    exact h1.sub h2
  have hf₀_c2 : ContDiff ℝ 2 (ex31Objective n) := by
    have hsum : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (fstD (sndP q)) (i, j) * (fstP q) i * (fstP q) j) := by
      refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
      have hd : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
          (fstD (sndP q)) (i, j)) :=
        (contDiff_eucl_coord (i, j)).comp ((fstD.comp sndP).contDiff.of_le le_top)
      have hxi : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
          (fstP q) i) :=
        (contDiff_eucl_coord i).comp (fstP.contDiff.of_le le_top)
      have hxj : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
          (fstP q) j) :=
        (contDiff_eucl_coord j).comp (fstP.contDiff.of_le le_top)
      exact (hd.mul hxi).mul hxj
    have hlin : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × Ex31Param n) ↦
        ⟪fstC (sndCR (sndP q)), fstP q⟫_ℝ) :=
      contDiff_inner.comp
        (((fstC.comp (sndCR.comp sndP)).contDiff.of_le le_top).prodMk
          (fstP.contDiff.of_le le_top))
    exact (contDiff_const.mul hsum).add hlin
  have hlt : ex31Constraint n p < 0 := by
    change ‖xBar‖ ^ 2 - wBar.snd.snd ^ 2 < 0
    have hr : 0 < wBar.snd.snd := (norm_nonneg xBar).trans_lt hball
    nlinarith [norm_nonneg xBar]
  have hsuff : InteriorSuffCond (ex31Objective n) p := by
    rw [interiorSuffCond_iff, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hessianXX_apply] at hv
    have heq_fn : (fun x : EuclideanSpace ℝ (Fin n) ↦
        partialGradX (ex31Objective n) (WithLp.toLp 2 (x, wBar))) =
        fun x ↦ ex31LinOp wBar.fst x + wBar.snd.fst := by
      ext x i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
        (ex31_partialGradX_eq (WithLp.toLp 2 (x, wBar)) hsym)
    have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
        partialGradX (ex31Objective n) (WithLp.toLp 2 (x, wBar)))
        (ex31LinOp wBar.fst) xBar := by
      rw [heq_fn]
      exact (ex31LinOp wBar.fst).hasFDerivAt.add_const wBar.snd.fst
    change fderiv ℝ (fun x ↦ partialGradX (ex31Objective n) (WithLp.toLp 2 (x, wBar))) xBar v = 0
      at hv
    rw [hfd.fderiv] at hv
    refine hker v fun i ↦ ?_
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hv
    simpa [ex31LinOp_apply] using hi
  exact ⟨hsuff, hasAubinPropertyAt_stationarySet_of_interiorSuffCond_of_lt
    hf₀_c2.contDiffAt (Eventually.of_forall fun _ ↦ hF_c2.contDiffAt) hlt hstat hsuff⟩

end Example31

/-! ### Example 3.2: Bilinear Objective with Polynomial Constraint (eq. (15)) -/

section Example32

/-- Objective `f₀(x, w) = ⟨x, w⟩` in Example 3.2. -/
noncomputable def ex32Objective (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  ⟪p.fst, p.snd⟫_ℝ

/-- Constraint `F(x, w) = ∑ i, (1 - w_i²) x_i² - 1` in Example 3.2. -/
noncomputable def ex32Constraint (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (∑ i : Fin n, (1 - p.snd i ^ 2) * p.fst i ^ 2) - 1

/-- **Example 3.2 (eq. (15))**: for `w̄ = 0` and `‖x̄‖ < 1`, `x̄ ∈ S(w̄)` is an
interior point where `InteriorNecCond` fails, so `S` is not locally Lipschitz-like around `(w̄, x̄)`
by Theorem 3.1(a). -/
theorem ex32_not_interiorNecCond_and_not_hasAubinPropertyAt {n : ℕ} [NeZero n]
    {xBar : EuclideanSpace ℝ (Fin n)} (hball : ‖xBar‖ < 1) :
    xBar ∈ stationarySet (ex32Objective n) (ex32Constraint n) 0 ∧
      ¬ InteriorNecCond (ex32Objective n) (WithLp.toLp 2 (xBar, (0 : EuclideanSpace ℝ (Fin n)))) ∧
      ¬ VariationalAnalysis.HasAubinPropertyAt
        (stationarySet (ex32Objective n) (ex32Constraint n)) 0 xBar := by
  let p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 (xBar, (0 : EuclideanSpace ℝ (Fin n)))
  let fstX : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndW : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hf₀_c2 : ContDiff ℝ 2 (ex32Objective n) :=
    contDiff_inner.comp ((fstX.contDiff.of_le le_top).prodMk (sndW.contDiff.of_le le_top))
  have hF_c2 : ContDiff ℝ 2 (ex32Constraint n) := by
    have hsum : ContDiff ℝ 2
        (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          ∑ i : Fin n, (1 - (sndW q) i ^ 2) * (fstX q) i ^ 2) := by
      refine ContDiff.sum fun i _ ↦ ?_
      have hwi : ContDiff ℝ 2
          (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            (sndW q) i) :=
        (contDiff_eucl_coord i).comp (sndW.contDiff.of_le le_top)
      have hxi : ContDiff ℝ 2
          (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            (fstX q) i) :=
        (contDiff_eucl_coord i).comp (fstX.contDiff.of_le le_top)
      exact (contDiff_const.sub (hwi.pow 2)).mul (hxi.pow 2)
    exact hsum.sub contDiff_const
  have hgradX : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      partialGradX (ex32Objective n) q = q.snd := by
    intro q
    rw [partialGradX_apply]
    refine gradient_eucl_eq_of_hasFDerivAt ?_
    have hfd : HasFDerivAt (fun x ↦ ex32Objective n (WithLp.toLp 2 (x, q.snd)))
        (innerSL ℝ q.snd) q.fst := by
      change HasFDerivAt (fun x ↦ ⟪x, q.snd⟫_ℝ) (innerSL ℝ q.snd) q.fst
      rw [hasFDerivAt_iff_tendsto]
      simpa [real_inner_comm] using (hasFDerivAt_iff_tendsto.1 ((innerSL ℝ q.snd).hasFDerivAt))
    exact hfd
  have hlt : ex32Constraint n p < 0 := by
    change (∑ i : Fin n, (1 - (0 : EuclideanSpace ℝ (Fin n)) i ^ 2) * xBar i ^ 2) - 1 < 0
    have hsum_norm : (∑ i : Fin n, xBar i ^ 2) = ‖xBar‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, one_mul, hsum_norm]
    nlinarith [norm_nonneg xBar]
  have hstat : xBar ∈ stationarySet (ex32Objective n) (ex32Constraint n) 0 := by
    rw [mem_stationarySet_iff_partialGradX_eq_zero_of_lt hF_c2.contDiffAt.continuousAt hlt,
      hgradX]
    rfl
  have hxx : hessianXX (ex32Objective n) p = 0 := by
    ext v i
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        partialGradX (ex32Objective n) (WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin n))))) =
        fun _ ↦ 0 := by
      ext x j; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) (hgradX _)
    rw [hessianXX_apply]
    change (fderiv ℝ (fun x ↦ partialGradX (ex32Objective n)
      (WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin n))))) xBar v) i = 0
    rw [heq]; simp
  have hwx : hessianWX (ex32Objective n) p = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦
        partialGradX (ex32Objective n) (WithLp.toLp 2 (xBar, w))) = id := by
      ext w i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (hgradX _)
    rw [← adjoint_hessianXW_eq hf₀_c2.contDiffAt, ContinuousLinearMap.adjoint_inner_right,
      hessianXW_apply]
    change ⟪(fderiv ℝ (fun w ↦
      partialGradX (ex32Objective n) (WithLp.toLp 2 (xBar, w))) 0) u, v⟫_ℝ = ⟪u, v⟫_ℝ
    rw [heq, fderiv_id, ContinuousLinearMap.id_apply]
  have hnot_nec : ¬ InteriorNecCond (ex32Objective n) p := by
    rw [interiorNecCond_iff, hxx, hwx]
    intro hle
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
    have hmem : e0 ∈ LinearMap.ker (0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).toLinearMap := by simp
    have h0 := hle hmem
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply] at h0
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, NeZero.pos n⟩) h0
    simp [e0] at h1
  exact ⟨hstat, hnot_nec, fun haub ↦ hnot_nec
    (interiorNecCond_of_hasAubinPropertyAt_stationarySet_of_lt
      hf₀_c2.contDiffAt hF_c2.contDiffAt hlt haub)⟩

end Example32

/-! ### Examples 3.3 and 3.4: Interior Counterexamples Where `(C1)` Fails -/

section Examples33And34

/-- Objective `f₀(x, w) = (1/3) x³ - w² x` in Example 3.3. -/
noncomputable def ex33Objective (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (1 / 3 : ℝ) * p.fst ^ 3 - p.snd ^ 2 * p.fst

/-- Constraint `F(x, w) = x² + w² - 1` in Example 3.3. -/
noncomputable def ex33Constraint (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  p.fst ^ 2 + p.snd ^ 2 - 1

/-- **Example 3.3**: at `(x̄, w̄) = (0, 0)`, `(C1)` (`InteriorCQ`) fails yet `S` is locally
Lipschitz-like around `(0, 0)`. -/
theorem ex33_not_interiorCQ_and_hasAubinPropertyAt :
    (0 : ℝ) ∈ stationarySet ex33Objective ex33Constraint 0 ∧
      ¬ InteriorCQ ex33Objective (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∧
      VariationalAnalysis.HasAubinPropertyAt
        (stationarySet ex33Objective ex33Constraint) 0 0 := by
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
  have hF_cont : Continuous ex33Constraint :=
    (((WithLp.fstL 2 ℝ ℝ ℝ).continuous.pow 2).add ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.pow 2)).sub
      continuous_const
  have hf₀_c2 : ContDiff ℝ 2 ex33Objective :=
    (contDiff_const.mul ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.pow 3)).sub
      (((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.pow 2).mul (WithLp.fstL 2 ℝ ℝ ℝ).contDiff)
  have hgradX : ∀ x w : ℝ, partialGradX ex33Objective (WithLp.toLp 2 (x, w)) = x ^ 2 - w ^ 2 := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3 - w ^ 2 * t)
        ((1 / 3 : ℝ) * (3 * x ^ 2) - w ^ 2 * 1) x :=
      ((hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ)).sub ((hasDerivAt_id x).const_mul (w ^ 2))
    exact hd.congr_deriv (by ring)
  have hlt : ex33Constraint p < 0 := by simp [ex33Constraint, p]
  have hstat : (0 : ℝ) ∈ stationarySet ex33Objective ex33Constraint 0 := by
    rw [mem_stationarySet_iff_partialGradX_eq_zero_of_lt hF_cont.continuousAt hlt, hgradX]
    ring
  have hnot_cq : ¬ InteriorCQ ex33Objective p := by
    rw [interiorCQ_iff, Submodule.eq_bot_iff]
    intro hbot
    have h1 : (1 : ℝ) ∈ LinearMap.ker (hessianXX ex33Objective p).toLinearMap ⊓
        LinearMap.ker (hessianWX ex33Objective p).toLinearMap := by
      rw [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hxx : hessianXX ex33Objective p 1 = 0 := by
        have hd : HasDerivAt (fun x : ℝ ↦ partialGradX ex33Objective (WithLp.toLp 2 (x, (0 : ℝ))))
            (2 * (0 : ℝ)) 0 := by
          have heq : (fun x : ℝ ↦ partialGradX ex33Objective (WithLp.toLp 2 (x, (0 : ℝ)))) =
              fun x ↦ x ^ 2 - 0 ^ 2 := by ext x; exact hgradX x 0
          rw [heq]; simpa using (hasDerivAt_pow 2 (0 : ℝ)).sub_const ((0 : ℝ) ^ 2)
        rw [hessianXX_real_eq_of_hasDerivAt hd]; ring
      have hwx : hessianWX ex33Objective p 1 = 0 := by
        have hd : HasDerivAt (fun w : ℝ ↦ partialGradX ex33Objective (WithLp.toLp 2 ((0 : ℝ), w)))
            (-(2 * (0 : ℝ))) 0 := by
          have heq : (fun w : ℝ ↦ partialGradX ex33Objective (WithLp.toLp 2 ((0 : ℝ), w))) =
              fun w ↦ (0 : ℝ) ^ 2 - w ^ 2 := by ext w; exact hgradX 0 w
          rw [heq]
          exact ((hasDerivAt_pow 2 (0 : ℝ)).const_sub ((0 : ℝ) ^ 2)).congr_deriv (by ring)
        rw [hessianWX_real_eq_of_hasDerivAt (p := p) hf₀_c2.contDiffAt hd]; simp
      exact ⟨hxx, hwx⟩
    exact one_ne_zero (hbot 1 h1)
  have hW : Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 (by norm_num))
      (Metric.ball_mem_nhds 0 (by norm_num))
  have hgraph_eq : SetValuedMap.graph (stationarySet ex33Objective ex33Constraint) ∩
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (0 : ℝ) (1 / 2)) =
      SetValuedMap.graph (fun w : ℝ ↦ {x : ℝ | |x| = |w|}) ∩
        (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (0 : ℝ) (1 / 2)) := by
    ext ⟨w, x⟩
    simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs, mem_ofPred_eq]
    refine and_congr_left fun ⟨hw, hx⟩ ↦ ?_
    have hlt_wx : ex33Constraint (WithLp.toLp 2 (x, w)) < 0 := by
      change x ^ 2 + w ^ 2 - 1 < 0
      nlinarith [sq_abs x, sq_abs w, abs_nonneg x, abs_nonneg w]
    rw [mem_stationarySet_iff_partialGradX_eq_zero_of_lt hF_cont.continuousAt hlt_wx, hgradX,
      sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]
  have haub : VariationalAnalysis.HasAubinPropertyAt
      (stationarySet ex33Objective ex33Constraint) 0 0 :=
    (VariationalAnalysis.hasAubinPropertyAt_congr_graph_nhds hW hgraph_eq).2
      VariationalAnalysis.hasAubinPropertyAt_abs_branch_real.1
  exact ⟨hstat, hnot_cq, haub⟩

/-- Objective `f₀(x, w) = (1/4) x⁴ - w² x` in Example 3.4. -/
noncomputable def ex34Objective (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (1 / 4 : ℝ) * p.fst ^ 4 - p.snd ^ 2 * p.fst

/-- Constraint `F(x, w) = x - w - 1` in Example 3.4. -/
noncomputable def ex34Constraint (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  p.fst - p.snd - 1

/-- **Example 3.4**: at `(x̄, w̄) = (0, 0)`, `InteriorNecCond` holds while `(C1)` (`InteriorCQ`)
fails, and `S` is not locally Lipschitz-like around `(0, 0)`. -/
theorem ex34_interiorNecCond_and_not_hasAubinPropertyAt :
    (0 : ℝ) ∈ stationarySet ex34Objective ex34Constraint 0 ∧
      ¬ InteriorCQ ex34Objective (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∧
      InteriorNecCond ex34Objective (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ∧
      ¬ VariationalAnalysis.HasAubinPropertyAt
        (stationarySet ex34Objective ex34Constraint) 0 0 := by
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
  have hF_cont : Continuous ex34Constraint :=
    ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.sub (WithLp.sndL 2 ℝ ℝ ℝ).continuous).sub continuous_const
  have hf₀_c2 : ContDiff ℝ 2 ex34Objective :=
    (contDiff_const.mul ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.pow 4)).sub
      (((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.pow 2).mul (WithLp.fstL 2 ℝ ℝ ℝ).contDiff)
  have hgradX : ∀ x w : ℝ, partialGradX ex34Objective (WithLp.toLp 2 (x, w)) = x ^ 3 - w ^ 2 := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4 - w ^ 2 * t)
        ((1 / 4 : ℝ) * (4 * x ^ 3) - w ^ 2 * 1) x :=
      ((hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ)).sub ((hasDerivAt_id x).const_mul (w ^ 2))
    exact hd.congr_deriv (by ring)
  have hlt : ex34Constraint p < 0 := by simp [ex34Constraint, p]
  have hstat : (0 : ℝ) ∈ stationarySet ex34Objective ex34Constraint 0 := by
    rw [mem_stationarySet_iff_partialGradX_eq_zero_of_lt hF_cont.continuousAt hlt, hgradX]
    ring
  have hwx_zero : hessianWX ex34Objective p = 0 := by
    ext
    have hd : HasDerivAt (fun w : ℝ ↦ partialGradX ex34Objective (WithLp.toLp 2 ((0 : ℝ), w)))
        (-(2 * (0 : ℝ))) 0 := by
      have heq : (fun w : ℝ ↦ partialGradX ex34Objective (WithLp.toLp 2 ((0 : ℝ), w))) =
          fun w ↦ (0 : ℝ) ^ 3 - w ^ 2 := by ext w; exact hgradX 0 w
      rw [heq]
      exact ((hasDerivAt_pow 2 (0 : ℝ)).const_sub ((0 : ℝ) ^ 3)).congr_deriv (by ring)
    rw [hessianWX_real_eq_of_hasDerivAt (p := p) hf₀_c2.contDiffAt hd]; simp
  have hnec : InteriorNecCond ex34Objective p := by
    rw [interiorNecCond_iff, hwx_zero]; simp
  have hnot_cq : ¬ InteriorCQ ex34Objective p := by
    rw [interiorCQ_iff, Submodule.eq_bot_iff]
    intro hbot
    have h1 : (1 : ℝ) ∈ LinearMap.ker (hessianXX ex34Objective p).toLinearMap ⊓
        LinearMap.ker (hessianWX ex34Objective p).toLinearMap := by
      rw [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hxx : hessianXX ex34Objective p 1 = 0 := by
        have hd : HasDerivAt (fun x : ℝ ↦ partialGradX ex34Objective (WithLp.toLp 2 (x, (0 : ℝ))))
            (3 * (0 : ℝ) ^ 2) 0 := by
          have heq : (fun x : ℝ ↦ partialGradX ex34Objective (WithLp.toLp 2 (x, (0 : ℝ)))) =
              fun x ↦ x ^ 3 - 0 ^ 2 := by ext x; exact hgradX x 0
          rw [heq]; simpa using (hasDerivAt_pow 3 (0 : ℝ)).sub_const ((0 : ℝ) ^ 2)
        rw [hessianXX_real_eq_of_hasDerivAt hd]; ring
      exact ⟨hxx, by simp [hwx_zero]⟩
    exact one_ne_zero (hbot 1 h1)
  have hW : Metric.ball (0 : ℝ) (1 / 4) ×ˢ Metric.ball (0 : ℝ) (1 / 4) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 (by norm_num))
      (Metric.ball_mem_nhds 0 (by norm_num))
  have hgraph_eq : SetValuedMap.graph (stationarySet ex34Objective ex34Constraint) ∩
      (Metric.ball (0 : ℝ) (1 / 4) ×ˢ Metric.ball (0 : ℝ) (1 / 4)) =
      SetValuedMap.graph (fun w : ℝ ↦ {x : ℝ | x ^ 3 = w ^ 2}) ∩
        (Metric.ball (0 : ℝ) (1 / 4) ×ˢ Metric.ball (0 : ℝ) (1 / 4)) := by
    ext ⟨w, x⟩
    simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs, mem_ofPred_eq]
    refine and_congr_left fun ⟨hw, hx⟩ ↦ ?_
    have hlt_wx : ex34Constraint (WithLp.toLp 2 (x, w)) < 0 := by
      change x - w - 1 < 0
      linarith [(abs_lt.1 hx).2, (abs_lt.1 hw).1]
    rw [mem_stationarySet_iff_partialGradX_eq_zero_of_lt hF_cont.continuousAt hlt_wx, hgradX,
      sub_eq_zero]
  have hnot_aub : ¬ VariationalAnalysis.HasAubinPropertyAt
      (stationarySet ex34Objective ex34Constraint) 0 0 := fun haub ↦
    VariationalAnalysis.not_hasAubinPropertyAt_cube_sq_real.1
      ((VariationalAnalysis.hasAubinPropertyAt_congr_graph_nhds hW hgraph_eq).1 haub)
  exact ⟨hstat, hnot_cq, hnec, hnot_aub⟩

end Examples33And34

end Papers.arxiv_1811_05144
