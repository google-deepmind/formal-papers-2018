module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v2),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.NondegenerateBoundary
public import Papers.arxiv_1811_05144.DegenerateBoundary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Boundary Point Examples and Counterexamples (`arXiv:1811.05144v2`, Section 4)

Formalization of all three concrete boundary-point examples from Section 4:

- **Example 4.1**: nondegenerate boundary problem (`λ = 1 > 0`, `NondegSuffCond` holds, and `S`
  is locally Lipschitz-like around `(1, 1)` by Remark 4.1).
- **Example 4.2**: two-variable polynomial boundary problem (`λ = 1 > 0`) answering the referee's
  question (`NondegNecCond` holds, `(C1)` fails, and `S` is not locally Lipschitz-like).
- **Example 4.3 and Remark 4.3**: boundary problem with `∇_w F(x̄, w̄) = 0` (`λ = 2 > 0`,
  `NondegSuffCond` holds, and `S` is locally Lipschitz-like even though previous results requiring
  `∇_w F(x̄, w̄) ≠ 0` do not apply), plus a companion degenerate (`λ = 0`, `∇_w F(x̄, w̄) = 0`)
  variant satisfying `DegSuffCond`. See `README.md` (`## Formalization Notes`) regarding the
  multiplier value `λ = 2 > 0` in Example 4.3.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`, Section 4): Example 4.1,
Example 4.2, Example 4.3 (lines 926–944), and Remark 4.3 (lines 946–948).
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

/-! ### Example 4.1: Nondegenerate Boundary Point (`λ = 1 > 0`) -/

section Example41

/-- Objective `f₀(x, w) = -x² + (w - 1) x` in Example 4.1. -/
noncomputable def ex41Objective (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  -p.fst ^ 2 + (p.snd - 1) * p.fst

/-- Constraint `F(x, w) = x² + w² - 2` in Example 4.1. -/
noncomputable def ex41Constraint (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  p.fst ^ 2 + p.snd ^ 2 - 2

/-- **Example 4.1**: at `(x̄, w̄) = (1, 1)` with `λ = 1 > 0`, `NondegSuffCond` holds and `S` is
locally Lipschitz-like around `(1, 1)` by Remark 4.1. -/
theorem ex41_nondegSuffCond_and_hasAubinPropertyAt :
    IsLagrangeMultiplierAt ex41Objective ex41Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) 1 ∧
      NondegSuffCond ex41Objective ex41Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) 1 ∧
      VariationalAnalysis.HasAubinPropertyAt
        (stationarySet ex41Objective ex41Constraint) 1 1 := by
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
  let fstX : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let sndW : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
  have hf₀_c2 : ContDiff ℝ 2 ex41Objective :=
    (fstX.contDiff.pow 2).neg.add ((sndW.contDiff.sub contDiff_const).mul fstX.contDiff)
  have hF_c2 : ContDiff ℝ 2 ex41Constraint :=
    ((fstX.contDiff.pow 2).add (sndW.contDiff.pow 2)).sub contDiff_const
  have hgradX_f₀ : ∀ x w : ℝ,
      partialGradX ex41Objective (WithLp.toLp 2 (x, w)) = -2 * x + (w - 1) := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    exact ((hasDerivAt_pow 2 x).neg.add ((hasDerivAt_id x).const_mul (w - 1))).congr_deriv
      (by ring)
  have hgradX_F : ∀ x w : ℝ, partialGradX ex41Constraint (WithLp.toLp 2 (x, w)) = 2 * x := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    have hd : HasDerivAt (fun t : ℝ ↦ ex41Constraint (WithLp.toLp 2 (t, w))) (2 * x) x := by
      change HasDerivAt (fun t : ℝ ↦ t ^ 2 + w ^ 2 - 2) (2 * x) x
      simpa using ((hasDerivAt_pow 2 x).add_const (w ^ 2)).sub_const 2
    exact hd
  have hp0 : ex41Constraint p = 0 := by norm_num [ex41Constraint, p]
  have hmfcq : HasMFCQAt ex41Constraint p := fun _ ↦ by
    change partialGradX ex41Constraint (WithLp.toLp 2 (1, 1)) ≠ 0
    rw [hgradX_F]; norm_num
  have hmult : IsLagrangeMultiplierAt ex41Objective ex41Constraint p 1 := by
    rw [isLagrangeMultiplierAt_iff_kkt]
    refine ⟨hp0.le, zero_le_one, by simp [hp0], ?_⟩
    change partialGradX ex41Objective (WithLp.toLp 2 (1, 1)) +
      (1 : ℝ) • partialGradX ex41Constraint (WithLp.toLp 2 (1, 1)) = 0
    rw [hgradX_f₀, hgradX_F]; norm_num
  have hsuff : NondegSuffCond ex41Objective ex41Constraint p 1 := by
    rw [nondegSuffCond_iff, Submodule.eq_bot_iff]
    intro q hq
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      nondegMatA1_apply, mem_tangentGradXSubspace_iff] at hq
    have htan : q.fst = 0 := by
      have h1 : ⟪partialGradX ex41Constraint p, q.fst⟫_ℝ = 0 := hq.2
      change ⟪partialGradX ex41Constraint (WithLp.toLp 2 (1, 1)), q.fst⟫_ℝ = 0 at h1
      rw [hgradX_F] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      linarith
    have hγ : q.snd = 0 := by
      have h1 := hq.1
      rw [htan, map_zero, zero_add] at h1
      change q.snd • partialGradX ex41Constraint (WithLp.toLp 2 (1, 1)) = 0 at h1
      rw [hgradX_F] at h1
      simp only [smul_eq_mul] at h1
      linarith
    exact WithLp.ofLp_injective 2 (Prod.ext htan hγ)
  exact ⟨hmult, hsuff, hasAubinPropertyAt_stationarySet_of_nondegSuffCond
    hf₀_c2.contDiffAt (Eventually.of_forall fun _ ↦ hF_c2.contDiffAt)
    hp0 hmfcq hmult zero_lt_one hsuff⟩

end Example41

/-! ### Example 4.2: Nondegenerate Boundary Counterexample Where `(C1)` Fails -/

section Example42

/-- Objective `f₀((x₁, x₂), w) = (1/4) w x₁⁴ - w x₁ - x₂` in Example 4.2. -/
noncomputable def ex42Objective (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  (1 / 4 : ℝ) * p.snd * p.fst 0 ^ 4 - p.snd * p.fst 0 - p.fst 1

/-- Constraint `F((x₁, x₂), w) = w x₁ + x₂ - w` in Example 4.2. -/
noncomputable def ex42Constraint (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  p.snd * p.fst 0 + p.fst 1 - p.snd

/-- **Example 4.2**: at `x̄ = (0, 0)`, `w̄ = 0`, `λ = 1 > 0`, `NondegNecCond` holds while `(C1)`
(`NondegCQ`) fails, and `S` is not locally Lipschitz-like around `(0, (0, 0))`. -/
theorem ex42_nondegNecCond_and_not_hasAubinPropertyAt :
    IsLagrangeMultiplierAt ex42Objective ex42Constraint
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))) 1 ∧
      NondegNecCond ex42Objective ex42Constraint
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))) 1 ∧
      ¬ NondegCQ ex42Objective ex42Constraint
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))) 1 ∧
      ¬ VariationalAnalysis.HasAubinPropertyAt
        (stationarySet ex42Objective ex42Constraint) 0 (0 : EuclideanSpace ℝ (Fin 2)) := by
  let p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))
  let fstX : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let sndW : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hf₀_c2 : ContDiff ℝ 2 ex42Objective := by
    have hx0 : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ (fstX q) 0) :=
      (contDiff_eucl_coord 0).comp (fstX.contDiff.of_le le_top)
    have hx1 : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ (fstX q) 1) :=
      (contDiff_eucl_coord 1).comp (fstX.contDiff.of_le le_top)
    have hw : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ sndW q) :=
      sndW.contDiff.of_le le_top
    exact (((contDiff_const.mul hw).mul (hx0.pow 4)).sub (hw.mul hx0)).sub hx1
  have hF_c2 : ContDiff ℝ 2 ex42Constraint := by
    have hx0 : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ (fstX q) 0) :=
      (contDiff_eucl_coord 0).comp (fstX.contDiff.of_le le_top)
    have hx1 : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ (fstX q) 1) :=
      (contDiff_eucl_coord 1).comp (fstX.contDiff.of_le le_top)
    have hw : ContDiff ℝ 2 (fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ sndW q) :=
      sndW.contDiff.of_le le_top
    exact ((hw.mul hx0).add hx1).sub hw
  have hgradX_f₀ : ∀ (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ),
      partialGradX ex42Objective (WithLp.toLp 2 (x, w)) =
        WithLp.toLp 2 ![w * x 0 ^ 3 - w, -1] := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_eucl_eq_of_hasFDerivAt ?_
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * w * z 0 ^ 4)
        (((1 / 4 : ℝ) * w * (4 * x 0 ^ 3)) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      have hp := ((ContinuousLinearMap.hasFDerivAt
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
        HasFDerivAt _ _ x).pow 4).const_mul ((1 / 4 : ℝ) * w)
      simpa [smul_smul] using hp
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ w * z 0)
        (w • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
      (ContinuousLinearMap.hasFDerivAt
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).const_mul w
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    refine ((h0.sub h1).sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    change ((1 / 4 : ℝ) * w * (4 * x 0 ^ 3)) * v 0 - w * v 0 - v 1 =
      v 0 * (w * x 0 ^ 3 - w) + v 1 * (-1)
    ring
  have hgradX_F : ∀ (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ),
      partialGradX ex42Constraint (WithLp.toLp 2 (x, w)) =
        WithLp.toLp 2 ![w, 1] := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_eucl_eq_of_hasFDerivAt ?_
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ w * z 0)
        (w • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
      (ContinuousLinearMap.hasFDerivAt
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).const_mul w
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    refine ((h0.add h1).sub_const w).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    change w * v 0 + v 1 = v 0 * w + v 1 * 1
    ring
  have hp0 : ex42Constraint p = 0 := by simp [ex42Constraint, p]
  have hmfcq : ∀ (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ),
      HasMFCQAt ex42Constraint (WithLp.toLp 2 (x, w)) := fun x w _ h0 ↦ by
    change partialGradX ex42Constraint (WithLp.toLp 2 (x, w)) = 0 at h0
    rw [hgradX_F] at h0
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    simp at h1
  have hmult : IsLagrangeMultiplierAt ex42Objective ex42Constraint p 1 := by
    rw [isLagrangeMultiplierAt_iff_kkt]
    refine ⟨hp0.le, zero_le_one, by simp [hp0], ?_⟩
    change partialGradX ex42Objective (WithLp.toLp 2 (0, 0)) +
      (1 : ℝ) • partialGradX ex42Constraint (WithLp.toLp 2 (0, 0)) = 0
    rw [hgradX_f₀, hgradX_F]
    ext i; fin_cases i <;> simp
  have hxx_sum : hessianXX ex42Objective p + (1 : ℝ) • hessianXX ex42Constraint p = 0 := by
    ext v i
    have heq1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        partialGradX ex42Objective (WithLp.toLp 2 (x, (0 : ℝ)))) =
        fun _ ↦ WithLp.toLp 2 ![0, -1] := by
      ext x j; rw [hgradX_f₀]; fin_cases j <;> simp
    have heq2 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        partialGradX ex42Constraint (WithLp.toLp 2 (x, (0 : ℝ)))) =
        fun _ ↦ WithLp.toLp 2 ![0, 1] := by
      ext x j; rw [hgradX_F]
    simp only [add_apply, one_smul, hessianXX_apply, PiLp.add_apply]
    change (fderiv ℝ (fun x ↦ partialGradX ex42Objective (WithLp.toLp 2 (x, (0 : ℝ)))) 0 v) i +
      (fderiv ℝ (fun x ↦ partialGradX ex42Constraint (WithLp.toLp 2 (x, (0 : ℝ)))) 0 v) i = 0
    rw [heq1, heq2]; simp
  have hwx_sum : hessianWX ex42Objective p + (1 : ℝ) • hessianWX ex42Constraint p = 0 := by
    ext v
    have hd1 : HasDerivAt (fun w : ℝ ↦
        partialGradX ex42Objective (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), w)))
        (WithLp.toLp 2 ![-1, 0]) 0 := by
      have heq : (fun w : ℝ ↦
          partialGradX ex42Objective (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), w))) =
          fun w ↦ w • (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) +
            (WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2)) := by
        ext w j; rw [hgradX_f₀]; fin_cases j <;> simp
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))).add_const
        (WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2))
    have hd2 : HasDerivAt (fun w : ℝ ↦
        partialGradX ex42Constraint (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), w)))
        (WithLp.toLp 2 ![1, 0]) 0 := by
      have heq : (fun w : ℝ ↦
          partialGradX ex42Constraint (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), w))) =
          fun w ↦ w • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
            (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
        ext w j; rw [hgradX_F]; fin_cases j <;> simp
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add_const
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))
    simp only [add_apply, one_smul, zero_apply]
    rw [hessianWX_real_eq_of_hasDerivAt (p := p) hf₀_c2.contDiffAt hd1,
      hessianWX_real_eq_of_hasDerivAt (p := p) hF_c2.contDiffAt hd2, ← inner_add_left]
    have hsum0 : (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![1, 0] = 0 := by
      ext j; fin_cases j <;> simp
    rw [hsum0, inner_zero_left]
  have hnec : NondegNecCond ex42Objective ex42Constraint p 1 := by
    rw [nondegNecCond_iff]
    intro q hq
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      nondegMatA1_apply, nondegMatA2_apply, hxx_sum, hwx_sum, zero_apply, zero_add] at hq ⊢
    have hγ : q.snd = 0 := by
      have h1 := hq.1
      change q.snd • partialGradX ex42Constraint (WithLp.toLp 2 (0, 0)) = 0 at h1
      rw [hgradX_F] at h1
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h1
      simpa using h2
    rw [hγ, zero_smul]
  have hnot_cq : ¬ NondegCQ ex42Objective ex42Constraint p 1 := by
    rw [nondegCQ_iff, Submodule.eq_bot_iff]
    intro hbot
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let q0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) := WithLp.toLp 2 (e0, 0)
    have hmem : q0 ∈ LinearMap.ker (nondegMatA1 ex42Objective ex42Constraint p 1).toLinearMap ⊓
        LinearMap.ker (nondegMatA2 ex42Objective ex42Constraint p 1).toLinearMap ⊓
        tangentGradXSubspace ex42Constraint p := by
      simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        nondegMatA1_apply, nondegMatA2_apply, hxx_sum, hwx_sum, zero_apply,
        zero_add, mem_tangentGradXSubspace_iff, q0]
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      change ⟪partialGradX ex42Constraint (WithLp.toLp 2 (0, 0)), e0⟫_ℝ = 0
      rw [hgradX_F]
      simp [e0, EuclideanSpace.inner_eq_star_dotProduct]
    have h0 := hbot q0 hmem
    have h1 := congrArg (fun r : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ r.fst 0) h0
    simp [q0, e0] at h1
  have hnot_aub : ¬ VariationalAnalysis.HasAubinPropertyAt
      (stationarySet ex42Objective ex42Constraint) 0 (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro haub
    rcases VariationalAnalysis.hasAubinPropertyAt_iff.1 haub with
      ⟨_, _, U, hU, V, hV, L, hL, hLip⟩
    obtain ⟨r₁, hr₁, hballU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨r₂, hr₂, hballV⟩ := Metric.mem_nhds_iff.1 hV
    let r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
    let w : ℝ := min (r / 2) (r / (4 * (L + 1)))
    have hw_pos : 0 < w := lt_min (half_pos hr) (div_pos hr (by positivity))
    have hwU : w ∈ U := hballU (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hw_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _)
        (lt_trans (half_lt_self hr) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))))
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, 0]
    have hx0V : x0 ∈ V := hballV (by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [x0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_abs]
      rw [Real.sqrt_sq (half_pos hr).le]
      exact lt_trans (half_lt_self hr) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)))
    have hx0_stat : x0 ∈ stationarySet ex42Objective ex42Constraint 0 := by
      rw [mem_stationarySet_iff_kkt_of_hasMFCQ
        (fun _ ↦ (hF_c2.contDiffAt).of_le (by norm_num)) (fun x ↦ hmfcq x 0)]
      refine ⟨by simp [ex42Constraint, x0], 1, zero_le_one, by simp [ex42Constraint, x0], ?_⟩
      rw [hgradX_f₀, hgradX_F]
      ext j; fin_cases j <;> simp
    have hSw_sub : stationarySet ex42Objective ex42Constraint w ⊆
        {WithLp.toLp 2 ![0, w]} := by
      intro x hx
      rw [mem_stationarySet_iff_kkt_of_hasMFCQ
        (fun _ ↦ (hF_c2.contDiffAt).of_le (by norm_num)) (fun x' ↦ hmfcq x' w)] at hx
      rcases hx with ⟨hF_le, lam, hlam_nn, hcomp, hkkt⟩
      rw [hgradX_f₀, hgradX_F] at hkkt
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hkkt
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hkkt
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, PiLp.zero_apply] at h0 h1
      have hlam1 : lam = 1 := by linarith
      subst hlam1
      have hF0 : ex42Constraint (WithLp.toLp 2 (x, w)) = 0 := by simpa using hcomp
      have hx0_eq : x 0 = 0 := by
        have hfac : w * x 0 ^ 3 = 0 := by linarith
        have hpow : x 0 ^ 3 = 0 := (mul_eq_zero.1 hfac).resolve_left hw_pos.ne'
        by_contra hx0; exact pow_ne_zero 3 hx0 hpow
      have hx1_eq : x 1 = w := by
        change w * x 0 + x 1 - w = 0 at hF0
        rw [hx0_eq, mul_zero, zero_add] at hF0
        linarith
      rw [mem_singleton_iff]
      ext j; fin_cases j <;> simp [hx0_eq, hx1_eq]
    obtain ⟨y, hySw, hx0y⟩ := hLip 0 (mem_of_mem_nhds hU) w hwU x0 ⟨hx0_stat, hx0V⟩
    have hy_eq : y = WithLp.toLp 2 ![0, w] := mem_singleton_iff.1 (hSw_sub hySw)
    rw [hy_eq] at hx0y
    have hdist_ge : r / 2 ≤ ‖x0 - WithLp.toLp 2 ![0, w]‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [x0, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, zero_sub, Real.norm_eq_abs, sq_abs]
      refine (Real.sqrt_sq (half_pos hr).le).symm.trans_le (Real.sqrt_le_sqrt ?_)
      nlinarith [sq_nonneg w]
    have hw_bd : L * ‖(0 : ℝ) - w‖ ≤ r / 4 := by
      rw [zero_sub, norm_neg, Real.norm_of_nonneg hw_pos.le]
      have h1 : w ≤ r / (4 * (L + 1)) := min_le_right _ _
      have h2 : L * w ≤ L * (r / (4 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL
      have h3 : L * (r / (4 * (L + 1))) ≤ r / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    linarith
  exact ⟨hmult, hnec, hnot_cq, hnot_aub⟩

end Example42

/-! ### Example 4.3 and Remark 4.3 -/

section Example43

/-- Objective `f₀(x, w) = x² (w - 2)` in Example 4.3. -/
noncomputable def ex43Objective (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  p.fst ^ 2 * (p.snd - 2)

/-- Constraint `F(x, w) = w (x - 1)` in Example 4.3. -/
noncomputable def ex43Constraint (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  p.snd * (p.fst - 1)

/-- **Example 4.3 and Remark 4.3**: at `(x̄, w̄) = (1, 1)`,
`∇_w F(x̄, w̄) = 0`, the unique Lagrange multiplier is `λ = 2 > 0`, `NondegSuffCond` holds, and `S`
is locally Lipschitz-like around `(1, 1)` even though previous results requiring
`∇_w F(x̄, w̄) ≠ 0` do not apply. -/
theorem ex43_nondegSuffCond_and_hasAubinPropertyAt :
    partialGradW ex43Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) = 0 ∧
      IsLagrangeMultiplierAt ex43Objective ex43Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) 2 ∧
      NondegSuffCond ex43Objective ex43Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) 2 ∧
      VariationalAnalysis.HasAubinPropertyAt
        (stationarySet ex43Objective ex43Constraint) 1 1 := by
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
  let fstX : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let sndW : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
  have hf₀_c2 : ContDiff ℝ 2 ex43Objective :=
    (fstX.contDiff.pow 2).mul (sndW.contDiff.sub contDiff_const)
  have hF_c2 : ContDiff ℝ 2 ex43Constraint :=
    sndW.contDiff.mul (fstX.contDiff.sub contDiff_const)
  have hgradX_f₀ : ∀ x w : ℝ,
      partialGradX ex43Objective (WithLp.toLp 2 (x, w)) = 2 * x * (w - 2) := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    exact ((hasDerivAt_pow 2 x).mul_const (w - 2)).congr_deriv (by ring)
  have hgradX_F : ∀ x w : ℝ, partialGradX ex43Constraint (WithLp.toLp 2 (x, w)) = w := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    have hd : HasDerivAt (fun t : ℝ ↦ ex43Constraint (WithLp.toLp 2 (t, w))) w x := by
      change HasDerivAt (fun t : ℝ ↦ w * (t - 1)) w x
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul w
    exact hd
  have hgradW_F : partialGradW ex43Constraint p = 0 := by
    rw [partialGradW_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    change HasDerivAt (fun w : ℝ ↦ w * ((1 : ℝ) - 1)) 0 1
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const ((1 : ℝ) - 1))
  have hp0 : ex43Constraint p = 0 := by norm_num [ex43Constraint, p]
  have hmfcq : HasMFCQAt ex43Constraint p := fun _ ↦ by
    change partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) ≠ 0
    rw [hgradX_F]; norm_num
  have hmult2 : IsLagrangeMultiplierAt ex43Objective ex43Constraint p 2 := by
    rw [isLagrangeMultiplierAt_iff_kkt]
    refine ⟨hp0.le, by norm_num, by simp [hp0], ?_⟩
    change partialGradX ex43Objective (WithLp.toLp 2 (1, 1)) +
      (2 : ℝ) • partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) = 0
    rw [hgradX_f₀, hgradX_F]; norm_num
  have hnondeg_suff : NondegSuffCond ex43Objective ex43Constraint p 2 := by
    rw [nondegSuffCond_iff, Submodule.eq_bot_iff]
    intro q hq
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      nondegMatA1_apply, mem_tangentGradXSubspace_iff] at hq
    have htan : q.fst = 0 := by
      have h1 : ⟪partialGradX ex43Constraint p, q.fst⟫_ℝ = 0 := hq.2
      change ⟪partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)), q.fst⟫_ℝ = 0 at h1
      rw [hgradX_F] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      linarith
    have hγ : q.snd = 0 := by
      have h1 := hq.1
      rw [htan, map_zero, zero_add] at h1
      change q.snd • partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) = 0 at h1
      rw [hgradX_F] at h1
      simp only [smul_eq_mul] at h1
      linarith
    exact WithLp.ofLp_injective 2 (Prod.ext htan hγ)
  exact ⟨hgradW_F, hmult2, hnondeg_suff, hasAubinPropertyAt_stationarySet_of_nondegSuffCond
    hf₀_c2.contDiffAt (Eventually.of_forall fun _ ↦ hF_c2.contDiffAt)
    hp0 hmfcq hmult2 (by norm_num) hnondeg_suff⟩

end Example43

/-! ### Degenerate Variant of Example 4.3 (`λ = 0`, `∇_w F(x̄, w̄) = 0`) -/

section Example43Deg

/-- Degenerate (`λ = 0`, `∇_w F(x̄, w̄) = 0`) variant of Example 4.3 with
`f₀(x, w) = (x - 1)² + (w - 1) (x - 1)` and `F(x, w) = w (x - 1)` at `(x̄, w̄) = (1, 1)`, where
`DegSuffCond` holds and `S` is locally Lipschitz-like by Theorem 4.2(b). -/
noncomputable def ex43DegObjective (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (p.fst - 1) ^ 2 + (p.snd - 1) * (p.fst - 1)

theorem ex43Deg_degSuffCond_and_hasAubinPropertyAt :
    partialGradW ex43Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) = 0 ∧
      IsLagrangeMultiplierAt ex43DegObjective ex43Constraint
        (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) 0 ∧
      DegSuffCond ex43DegObjective ex43Constraint (WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))) ∧
      VariationalAnalysis.HasAubinPropertyAt
        (stationarySet ex43DegObjective ex43Constraint) 1 1 := by
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
  let fstX : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let sndW : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
  have hf₀_c2 : ContDiff ℝ 2 ex43DegObjective :=
    ((fstX.contDiff.sub contDiff_const).pow 2).add
      ((sndW.contDiff.sub contDiff_const).mul (fstX.contDiff.sub contDiff_const))
  have hF_c2 : ContDiff ℝ 2 ex43Constraint :=
    sndW.contDiff.mul (fstX.contDiff.sub contDiff_const)
  have hgradX_f₀ : ∀ x w : ℝ,
      partialGradX ex43DegObjective (WithLp.toLp 2 (x, w)) = 2 * (x - 1) + (w - 1) := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    refine ((((hasDerivAt_id x).sub_const 1).pow 2).add
      (((hasDerivAt_id x).sub_const 1).const_mul (w - 1))).congr_deriv ?_
    dsimp; ring
  have hgradX_F : ∀ x w : ℝ, partialGradX ex43Constraint (WithLp.toLp 2 (x, w)) = w := by
    intro x w
    rw [partialGradX_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    have hd : HasDerivAt (fun t : ℝ ↦ ex43Constraint (WithLp.toLp 2 (t, w))) w x := by
      change HasDerivAt (fun t : ℝ ↦ w * (t - 1)) w x
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul w
    exact hd
  have hgradW_F : partialGradW ex43Constraint p = 0 := by
    rw [partialGradW_apply]
    refine gradient_real_eq_of_hasDerivAt ?_
    change HasDerivAt (fun w : ℝ ↦ w * ((1 : ℝ) - 1)) 0 1
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const ((1 : ℝ) - 1))
  have hp0 : ex43Constraint p = 0 := by norm_num [ex43Constraint, p]
  have hmfcq : HasMFCQAt ex43Constraint p := fun _ ↦ by
    change partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) ≠ 0
    rw [hgradX_F]; norm_num
  have hmult0 : IsLagrangeMultiplierAt ex43DegObjective ex43Constraint p 0 := by
    rw [isLagrangeMultiplierAt_iff_kkt]
    refine ⟨hp0.le, le_rfl, by simp [hp0], ?_⟩
    change partialGradX ex43DegObjective (WithLp.toLp 2 (1, 1)) +
      (0 : ℝ) • partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) = 0
    rw [hgradX_f₀, hgradX_F]
    simp only [smul_eq_mul]
    norm_num
  have hxx : hessianXX ex43DegObjective p 1 = 2 := by
    have hd : HasDerivAt (fun x : ℝ ↦ partialGradX ex43DegObjective (WithLp.toLp 2 (x, (1 : ℝ))))
        2 1 := by
      have heq : (fun x : ℝ ↦ partialGradX ex43DegObjective (WithLp.toLp 2 (x, (1 : ℝ)))) =
          fun x ↦ 2 * x - 2 := by ext x; rw [hgradX_f₀]; ring
      rw [heq]; simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).sub_const 2
    rw [hessianXX_real_eq_of_hasDerivAt hd]; ring
  have hwx : hessianWX ex43DegObjective p 1 = 1 := by
    have hd : HasDerivAt (fun w : ℝ ↦ partialGradX ex43DegObjective (WithLp.toLp 2 ((1 : ℝ), w)))
        1 1 := by
      have heq : (fun w : ℝ ↦ partialGradX ex43DegObjective (WithLp.toLp 2 ((1 : ℝ), w))) =
          fun w ↦ w - 1 := by ext w; rw [hgradX_f₀]; ring
      rw [heq]; simpa using (hasDerivAt_id (1 : ℝ)).sub_const 1
    rw [hessianWX_real_eq_of_hasDerivAt (p := p) hf₀_c2.contDiffAt hd]; simp
  have hdeg_suff : DegSuffCond ex43DegObjective ex43Constraint p := by
    have htan_zero : ∀ v : ℝ, ⟪partialGradX ex43Constraint p, v⟫_ℝ = 0 → v = 0 := by
      intro v hv
      change ⟪partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)), v⟫_ℝ = 0 at hv
      rw [hgradX_F] at hv
      simp only [RCLike.inner_apply, conj_trivial] at hv
      linarith
    rw [degSuffCond_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [degCQ_iff, Submodule.eq_bot_iff]
      intro q hq
      simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        degMatA1_apply, degMatA2_apply] at hq
      have hq1_mul : q.fst = q.fst • (1 : ℝ) := by simp
      have h2 := hq.2
      rw [hq1_mul, map_smul, hwx, hgradW_F, smul_zero, add_zero] at h2
      simp only [smul_eq_mul] at h2
      have hfst0 : q.fst = 0 := by linarith
      have h1 := hq.1
      rw [hfst0, map_zero, zero_add] at h1
      change q.snd • partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) = 0 at h1
      rw [hgradX_F] at h1
      simp only [smul_eq_mul, mul_one] at h1
      exact WithLp.ofLp_injective 2 (Prod.ext hfst0 h1)
    · intro q ⟨_, htan⟩
      have hfst0 : q.fst = 0 := htan_zero q.fst htan
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA2_apply, hfst0,
        map_zero, zero_add, hgradW_F, smul_zero]
    · intro q ⟨ha1, hpos, hγ_nn⟩
      exfalso
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA1_apply] at ha1
      have hq1_mul : q.fst = q.fst • (1 : ℝ) := by simp
      rw [hq1_mul, map_smul, hxx] at ha1
      change q.fst * 2 + q.snd • partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)) = 0 at ha1
      rw [hgradX_F] at ha1
      simp only [smul_eq_mul] at ha1
      have hpos' : 0 < q.fst := by
        change 0 < ⟪partialGradX ex43Constraint (WithLp.toLp 2 (1, 1)), q.fst⟫_ℝ at hpos
        rw [hgradX_F] at hpos
        simp only [RCLike.inner_apply, conj_trivial] at hpos
        linarith
      linarith
    · intro v ⟨hxx0, _⟩
      have hv1 : v = v • (1 : ℝ) := by simp
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hxx0 ⊢
      rw [hv1, map_smul, hxx] at hxx0
      simp only [smul_eq_mul] at hxx0
      have hv0 : v = 0 := by linarith
      rw [hv0, map_zero]
  exact ⟨hgradW_F, hmult0, hdeg_suff, hasAubinPropertyAt_stationarySet_of_degSuffCond
    hf₀_c2.contDiffAt (Eventually.of_forall fun _ ↦ hF_c2.contDiffAt)
    hp0 hmfcq hmult0 hdeg_suff⟩

end Example43Deg

end Papers.arxiv_1811_05144
