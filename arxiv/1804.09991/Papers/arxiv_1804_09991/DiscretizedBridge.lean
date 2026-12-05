module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09991.AlternatingDescent
public import Papers.arxiv_1804_09991.DirectionTensorField
public import Papers.arxiv_1804_09991.JointModel

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discretized Joint Sinogram Inpainting & Tomography Bridge (Sections 4–5.1)

This module bridges the continuous joint sinogram inpainting and limited-angle tomography
model (`Papers.arxiv_1804_09991.JointModel`), the `C¹` directional diffusion tensor regularity
and quadratic Taylor bounds (`Papers.arxiv_1804_09991.StructureTensorRegularity`,
`Papers.arxiv_1804_09991.DirectionTensorField`), and the alternating proximal gradient
descent convergence theory (`Papers.arxiv_1804_09991.AlternatingDescent`):

* `Papers.arxiv_1804_09991.jointFidelity`: discrete quadratic fidelity functional
  `F(u, v) = (1/2) ‖R u - v‖_{w₁}² + (α₂/2) ‖S R u - b‖₂² + (α₃/2) ‖S v - b‖₂²` on
  `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)`.
* `Papers.arxiv_1804_09991.hasFDerivAt_jointFidelity_fst`,
  `Papers.arxiv_1804_09991.hasFDerivAt_jointFidelity_snd`,
  `Papers.arxiv_1804_09991.lipschitz_fderiv_jointFidelity_fst`, and
  `Papers.arxiv_1804_09991.lipschitz_fderiv_jointFidelity_snd`.
* `Papers.arxiv_1804_09991.discreteDtvSeminorm` (`g(z) = β₂ ‖z‖_{2,1}`),
  `Papers.arxiv_1804_09991.discreteStructureTensor` (`M_d = (∇ d_ρ ∇ d_ρᵀ)_σ`), and
  `Papers.arxiv_1804_09991.discreteCouplingJ` (`J(u, v) = A_{Ru} ∇_h v`) (Section 2.3, Section 4,
  and Section 5.1).
* `Papers.arxiv_1804_09991.discreteJointCompositeObj` and
  `Papers.arxiv_1804_09991.discreteJoint_alternating_descent_convergence`: instantiation of
  `CompositeObjective` on the true non-convex coupled discrete objective and Theorem 4.1
  convergence for Algorithm 1 (using Lemma 4.3, Definition 4.4, and Lemma 4.6).
* `Papers.arxiv_1804_09991.concentricRings_jointModelParams` and
  `Papers.arxiv_1804_09991.concentricRings_joint_domain_nonvacuous`: non-degenerate
  intended-domain witness matching the Section 5.1, Table 1 Concentric Rings Phantom parameters
  (`β₃ = 10¹⁰`, `β₂ = 3 × 10³`, non-zero forward operator `R`, non-zero data `b`, and non-linear
  quadratic-structure-tensor coupling `J`).
-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter Finset Metric Set Topology TopologicalSpace
open scoped BigOperators ContDiff RealInnerProductSpace Topology

section DiscretizedBridge

/-- Coordinate evaluation functional `v ↦ v j` on `EuclideanSpace ℝ (Fin M)` as a continuous
linear functional. -/
noncomputable def sinogramCoordCLM (M : ℕ) (j : Fin M) : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (EuclideanSpace.equiv (Fin M) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
lemma sinogramCoordCLM_apply (M : ℕ) (j : Fin M) (v : EuclideanSpace ℝ (Fin M)) :
    sinogramCoordCLM M j v = v.ofLp j := rfl

lemma norm_sinogramCoordCLM_le_one (M : ℕ) (j : Fin M) :
    ‖sinogramCoordCLM M j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, sinogramCoordCLM_apply, Real.norm_eq_abs]
  simpa using PiLp.norm_apply_le v j

/-- **Discrete quadratic data-fidelity and sinogram-coupling functional** (Section 5.1):
`F(u, v) = (1/2) ∑_j w₁(j) ((Ru)_j - v_j)² + (α₂/2) ∑_j mask(j) ((Ru)_j - b_j)²`
`          + (α₃/2) ∑_j mask(j) (v_j - b_j)²`. -/
noncomputable def jointFidelity {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (w₁ mask : Fin M → ℝ) (b : EuclideanSpace ℝ (Fin M)) (α₂ α₃ : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin M, w₁ j * ((R u).ofLp j - v.ofLp j) ^ 2 +
    (α₂ / 2) * ∑ j : Fin M, mask j * ((R u).ofLp j - b.ofLp j) ^ 2 +
    (α₃ / 2) * ∑ j : Fin M, mask j * (v.ofLp j - b.ofLp j) ^ 2

theorem jointFidelity_nonneg {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    {w₁ mask : Fin M → ℝ} (hw₁ : ∀ j, 0 ≤ w₁ j) (hmask : ∀ j, 0 ≤ mask j)
    (b : EuclideanSpace ℝ (Fin M)) {α₂ α₃ : ℝ} (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    0 ≤ jointFidelity R w₁ mask b α₂ α₃ u v := by
  unfold jointFidelity
  have hs1 : 0 ≤ ∑ j : Fin M, w₁ j * ((R u).ofLp j - v.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₁ j) (sq_nonneg _)
  have hs2 : 0 ≤ ∑ j : Fin M, mask j * ((R u).ofLp j - b.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmask j) (sq_nonneg _)
  have hs3 : 0 ≤ ∑ j : Fin M, mask j * (v.ofLp j - b.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmask j) (sq_nonneg _)
  positivity

/-- Explicit partial Fréchet derivative `D_u F(u, v)` of `jointFidelity` with respect to `u`. -/
noncomputable def jointFidelityFDerivFst {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (w₁ mask : Fin M → ℝ) (b : EuclideanSpace ℝ (Fin M)) (α₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  ∑ j : Fin M,
    (w₁ j * ((R u).ofLp j - v.ofLp j) + α₂ * mask j * ((R u).ofLp j - b.ofLp j)) •
      ((sinogramCoordCLM M j).comp R)

/-- Explicit partial Fréchet derivative `D_v F(u, v)` of `jointFidelity` with respect to `v`. -/
noncomputable def jointFidelityFDerivSnd {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (w₁ mask : Fin M → ℝ) (b : EuclideanSpace ℝ (Fin M)) (α₃ : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ :=
  ∑ j : Fin M,
    (w₁ j * (v.ofLp j - (R u).ofLp j) + α₃ * mask j * (v.ofLp j - b.ofLp j)) •
      sinogramCoordCLM M j

private lemma hasFDerivAt_sq_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (L y - c) ^ 2) ((2 * (L x - c)) • L) x := by
  have h1 : HasFDerivAt (fun y : E ↦ L y - c) L x := L.hasFDerivAt.sub_const c
  have h2 : HasFDerivAt (fun y : E ↦ (L y - c) * (L y - c))
      ((L x - c) • L + (L x - c) • L) x := h1.mul h1
  refine (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ sq (L y - c))).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_jointFidelity_fst {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (w₁ mask : Fin M → ℝ) (b : EuclideanSpace ℝ (Fin M)) (α₂ α₃ : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (fun u' ↦ jointFidelity R w₁ mask b α₂ α₃ u' v)
      (jointFidelityFDerivFst R w₁ mask b α₂ u v) u := by
  have hterm1 : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun u' ↦ w₁ j * ((R u').ofLp j - v.ofLp j) ^ 2)
        ((w₁ j * (2 * ((R u).ofLp j - v.ofLp j))) • ((sinogramCoordCLM M j).comp R)) u := by
    intro j _
    simpa [smul_smul] using
      (hasFDerivAt_sq_sub_const ((sinogramCoordCLM M j).comp R) (v.ofLp j) u).const_mul (w₁ j)
  have hterm2 : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun u' ↦ mask j * ((R u').ofLp j - b.ofLp j) ^ 2)
        ((mask j * (2 * ((R u).ofLp j - b.ofLp j))) • ((sinogramCoordCLM M j).comp R)) u := by
    intro j _
    simpa [smul_smul] using
      (hasFDerivAt_sq_sub_const ((sinogramCoordCLM M j).comp R) (b.ofLp j) u).const_mul (mask j)
  have hsum1 := (HasFDerivAt.sum hterm1).const_mul (1 / 2 : ℝ)
  have hsum2 := (HasFDerivAt.sum hterm2).const_mul (α₂ / 2)
  have hconst : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin N) ↦
        (α₃ / 2) * ∑ j : Fin M, mask j * (v.ofLp j - b.ofLp j) ^ 2)
      (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) u :=
    hasFDerivAt_const _ u
  refine (((hsum1.add hsum2).add hconst).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u' ↦ by
      simp only [jointFidelity, Pi.add_apply, Finset.sum_apply])).congr_fderiv ?_
  ext h
  simp only [jointFidelityFDerivFst, add_apply, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, sinogramCoordCLM_apply,
    smul_eq_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem hasFDerivAt_jointFidelity_snd {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (w₁ mask : Fin M → ℝ) (b : EuclideanSpace ℝ (Fin M)) (α₂ α₃ : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (fun v' ↦ jointFidelity R w₁ mask b α₂ α₃ u v')
      (jointFidelityFDerivSnd R w₁ mask b α₃ u v) v := by
  have hterm1 : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun v' ↦ w₁ j * ((R u).ofLp j - v'.ofLp j) ^ 2)
        ((w₁ j * (2 * (v.ofLp j - (R u).ofLp j))) • sinogramCoordCLM M j) v := by
    intro j _
    have hsq : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin M) ↦ ((R u).ofLp j - v'.ofLp j) ^ 2)
        ((2 * (v.ofLp j - (R u).ofLp j)) • sinogramCoordCLM M j) v :=
      (hasFDerivAt_sq_sub_const (sinogramCoordCLM M j) ((R u).ofLp j) v).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v' ↦ by simp only [sinogramCoordCLM_apply]; ring)
    simpa [smul_smul] using hsq.const_mul (w₁ j)
  have hterm3 : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt (fun v' ↦ mask j * (v'.ofLp j - b.ofLp j) ^ 2)
        ((mask j * (2 * (v.ofLp j - b.ofLp j))) • sinogramCoordCLM M j) v := by
    intro j _
    simpa [smul_smul] using
      (hasFDerivAt_sq_sub_const (sinogramCoordCLM M j) (b.ofLp j) v).const_mul (mask j)
  have hconst1 : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin M) ↦
        (1 / 2 : ℝ) * ∑ j : Fin M, w₁ j * ((R u).ofLp j - v.ofLp j) ^ 2)
      (0 : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) v :=
    hasFDerivAt_const _ v
  have hconst2 : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin M) ↦
        (α₂ / 2) * ∑ j : Fin M, mask j * ((R u).ofLp j - b.ofLp j) ^ 2)
      (0 : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) v :=
    hasFDerivAt_const _ v
  have hsum1 := (HasFDerivAt.sum hterm1).const_mul (1 / 2 : ℝ)
  have hsum3 := (HasFDerivAt.sum hterm3).const_mul (α₃ / 2)
  refine (((hsum1.add hconst2).add hsum3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v' ↦ by
      simp only [jointFidelity, Pi.add_apply, Finset.sum_apply])).congr_fderiv ?_
  ext h
  simp only [jointFidelityFDerivSnd, add_apply,
    smul_apply, sum_apply, sinogramCoordCLM_apply,
    smul_eq_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Global Lipschitz bound on `u ↦ D_u F(u, v)`** (uniform in `v`). -/
theorem lipschitz_fderiv_jointFidelity_fst {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    {w₁ mask : Fin M → ℝ} (hw₁ : ∀ j, 0 ≤ w₁ j) (hmask : ∀ j, 0 ≤ mask j)
    (b : EuclideanSpace ℝ (Fin M)) {α₂ : ℝ} (hα₂ : 0 ≤ α₂)
    (v : EuclideanSpace ℝ (Fin M)) (u₁ u₂ : EuclideanSpace ℝ (Fin N)) :
    ‖jointFidelityFDerivFst R w₁ mask b α₂ u₁ v -
      jointFidelityFDerivFst R w₁ mask b α₂ u₂ v‖ ≤
      ((∑ j : Fin M, (w₁ j + α₂ * mask j)) * ‖R‖ ^ 2) * ‖u₁ - u₂‖ := by
  have heq : jointFidelityFDerivFst R w₁ mask b α₂ u₁ v -
      jointFidelityFDerivFst R w₁ mask b α₂ u₂ v =
      ∑ j : Fin M,
        ((w₁ j + α₂ * mask j) * (R (u₁ - u₂)).ofLp j) • ((sinogramCoordCLM M j).comp R) := by
    ext h
    simp only [jointFidelityFDerivFst, sub_apply,
      sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, sinogramCoordCLM_apply, smul_eq_mul, map_sub,
      PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hR_nonneg : 0 ≤ ‖R‖ := norm_nonneg R
  calc
    ‖∑ j : Fin M,
        ((w₁ j + α₂ * mask j) * (R (u₁ - u₂)).ofLp j) • ((sinogramCoordCLM M j).comp R)‖
        ≤ ∑ j : Fin M,
            ‖((w₁ j + α₂ * mask j) * (R (u₁ - u₂)).ofLp j) •
              ((sinogramCoordCLM M j).comp R)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin M, ((w₁ j + α₂ * mask j) * ‖R‖ ^ 2) * ‖u₁ - u₂‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have hc_nonneg : 0 ≤ w₁ j + α₂ * mask j := add_nonneg (hw₁ j) (mul_nonneg hα₂ (hmask j))
          rw [abs_of_nonneg hc_nonneg]
          have hcoord : |(R (u₁ - u₂)).ofLp j| ≤ ‖R‖ * ‖u₁ - u₂‖ :=
            (PiLp.norm_apply_le (R (u₁ - u₂)) j).trans (R.le_opNorm _)
          have hop : ‖(sinogramCoordCLM M j).comp R‖ ≤ ‖R‖ :=
            ((sinogramCoordCLM M j).opNorm_comp_le R).trans
              (mul_le_of_le_one_left hR_nonneg (norm_sinogramCoordCLM_le_one M j))
          calc
            (w₁ j + α₂ * mask j) * |(R (u₁ - u₂)).ofLp j| * ‖(sinogramCoordCLM M j).comp R‖
                ≤ (w₁ j + α₂ * mask j) * (‖R‖ * ‖u₁ - u₂‖) * ‖R‖ := by gcongr
            _ = ((w₁ j + α₂ * mask j) * ‖R‖ ^ 2) * ‖u₁ - u₂‖ := by ring
    _ = ((∑ j : Fin M, (w₁ j + α₂ * mask j)) * ‖R‖ ^ 2) * ‖u₁ - u₂‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- **Global Lipschitz bound on `v ↦ D_v F(u, v)`** (uniform in `u`). -/
theorem lipschitz_fderiv_jointFidelity_snd {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    {w₁ mask : Fin M → ℝ} (hw₁ : ∀ j, 0 ≤ w₁ j) (hmask : ∀ j, 0 ≤ mask j)
    (b : EuclideanSpace ℝ (Fin M)) {α₃ : ℝ} (hα₃ : 0 ≤ α₃)
    (u : EuclideanSpace ℝ (Fin N)) (v₁ v₂ : EuclideanSpace ℝ (Fin M)) :
    ‖jointFidelityFDerivSnd R w₁ mask b α₃ u v₁ -
      jointFidelityFDerivSnd R w₁ mask b α₃ u v₂‖ ≤
      (∑ j : Fin M, (w₁ j + α₃ * mask j)) * ‖v₁ - v₂‖ := by
  have heq : jointFidelityFDerivSnd R w₁ mask b α₃ u v₁ -
      jointFidelityFDerivSnd R w₁ mask b α₃ u v₂ =
      ∑ j : Fin M, ((w₁ j + α₃ * mask j) * (v₁ - v₂).ofLp j) • sinogramCoordCLM M j := by
    ext h
    simp only [jointFidelityFDerivSnd, sub_apply,
      sum_apply, smul_apply, sinogramCoordCLM_apply,
      smul_eq_mul, PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  calc
    ‖∑ j : Fin M, ((w₁ j + α₃ * mask j) * (v₁ - v₂).ofLp j) • sinogramCoordCLM M j‖
        ≤ ∑ j : Fin M,
            ‖((w₁ j + α₃ * mask j) * (v₁ - v₂).ofLp j) • sinogramCoordCLM M j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin M, (w₁ j + α₃ * mask j) * ‖v₁ - v₂‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have hc_nonneg : 0 ≤ w₁ j + α₃ * mask j := add_nonneg (hw₁ j) (mul_nonneg hα₃ (hmask j))
          rw [abs_of_nonneg hc_nonneg]
          have hcoord : |(v₁ - v₂).ofLp j| ≤ ‖v₁ - v₂‖ := PiLp.norm_apply_le (v₁ - v₂) j
          have hop : ‖sinogramCoordCLM M j‖ ≤ 1 := norm_sinogramCoordCLM_le_one M j
          calc
            (w₁ j + α₃ * mask j) * |(v₁ - v₂).ofLp j| * ‖sinogramCoordCLM M j‖
                ≤ (w₁ j + α₃ * mask j) * ‖v₁ - v₂‖ * 1 := by gcongr
            _ = (w₁ j + α₃ * mask j) * ‖v₁ - v₂‖ := by ring
    _ = (∑ j : Fin M, (w₁ j + α₃ * mask j)) * ‖v₁ - v₂‖ := by rw [← Finset.sum_mul]

private lemma convexOn_sq_sub_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (L x - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  have h1 : a * L x + b * L y - c = a * (L x - c) + b * (L y - c) := by
    calc
      a * L x + b * L y - c = a * L x + b * L y - (a + b) * c := by rw [hab, one_mul]
      _ = a * (L x - c) + b * (L y - c) := by ring
  rw [h1]
  have hsq : 0 ≤ a * b * ((L x - c) - (L y - c)) ^ 2 := by positivity
  have hid : a * (L x - c) ^ 2 + b * (L y - c) ^ 2 -
      (a * (L x - c) + b * (L y - c)) ^ 2 =
      (1 - (a + b)) * (a * (L x - c) ^ 2 + b * (L y - c) ^ 2) +
        a * b * ((L x - c) - (L y - c)) ^ 2 := by ring
  rw [hab, sub_self, zero_mul, zero_add] at hid
  linarith

private lemma convexOn_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum_eq]
    exact h1.add h2

/-- **Discrete directional total variation seminorm `g(z) = β₂ ‖z‖_{2,1}`** (Section 4 and
Section 5.1): `g(z) = β₂ ∑_{j=1}^M ‖z_j‖₂`. -/
noncomputable def discreteDtvSeminorm {M : ℕ} (β₂ : ℝ)
    (z : Fin M → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β₂ * ∑ j : Fin M, ‖z j‖

/-- **Symmetrized directional diffusion tensor map**
`S ↦ directionTensor (paperWeight₁ β₃) paperWeight₂ ((1/2) • (S + Sᵀ))` on `2 × 2` matrices
(Section 5.1). -/
noncomputable def paperSymmDirMat (β₃ : ℝ) (S : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i k ↦ directionTensor (paperWeight₁ β₃) paperWeight₂
    ((1 / 2 : ℝ) • (Matrix.of S + Matrix.transpose (Matrix.of S))) i k

/-- Continuous bilinear `2 × 2` matrix-vector multiplication on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def matVec2CLM :
    (Fin 2 → Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous₂
    { toFun := fun B ↦
        { toFun := fun w ↦ !₂[B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1,
            B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1]
          map_add' := fun w₁ w₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c w ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun B₁ B₂ ↦ by ext w i; fin_cases i <;> simp <;> ring
      map_smul' := fun c B ↦ by ext w i; fin_cases i <;> simp <;> ring }
    4 fun B w ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : |B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1| ≤ 2 * ‖B‖ * ‖w‖ := by
        have hb00 : |B 0 0| ≤ ‖B‖ := (norm_le_pi_norm (B 0) 0).trans (norm_le_pi_norm B 0)
        have hb01 : |B 0 1| ≤ ‖B‖ := (norm_le_pi_norm (B 0) 1).trans (norm_le_pi_norm B 0)
        have hw0 : |w.ofLp 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
        have hw1 : |w.ofLp 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
        calc |B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1|
          _ ≤ |B 0 0 * w.ofLp 0| + |B 0 1 * w.ofLp 1| := abs_add_le _ _
          _ = |B 0 0| * |w.ofLp 0| + |B 0 1| * |w.ofLp 1| := by rw [abs_mul, abs_mul]
          _ ≤ ‖B‖ * ‖w‖ + ‖B‖ * ‖w‖ := by gcongr
          _ = 2 * ‖B‖ * ‖w‖ := by ring
      have h1 : |B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1| ≤ 2 * ‖B‖ * ‖w‖ := by
        have hb10 : |B 1 0| ≤ ‖B‖ := (norm_le_pi_norm (B 1) 0).trans (norm_le_pi_norm B 1)
        have hb11 : |B 1 1| ≤ ‖B‖ := (norm_le_pi_norm (B 1) 1).trans (norm_le_pi_norm B 1)
        have hw0 : |w.ofLp 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
        have hw1 : |w.ofLp 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
        calc |B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1|
          _ ≤ |B 1 0 * w.ofLp 0| + |B 1 1 * w.ofLp 1| := abs_add_le _ _
          _ = |B 1 0| * |w.ofLp 0| + |B 1 1| * |w.ofLp 1| := by rw [abs_mul, abs_mul]
          _ ≤ ‖B‖ * ‖w‖ + ‖B‖ * ‖w‖ := by gcongr
          _ = 2 * ‖B‖ * ‖w‖ := by ring
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have hsq0 : (B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1) ^ 2 ≤ (2 * ‖B‖ * ‖w‖) ^ 2 := by
        nlinarith [abs_nonneg (B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1),
          sq_abs (B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1)]
      have hsq1 : (B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1) ^ 2 ≤ (2 * ‖B‖ * ‖w‖) ^ 2 := by
        nlinarith [abs_nonneg (B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1),
          sq_abs (B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1)]
      calc Real.sqrt ((B 0 0 * w.ofLp 0 + B 0 1 * w.ofLp 1) ^ 2 +
            (B 1 0 * w.ofLp 0 + B 1 1 * w.ofLp 1) ^ 2)
        _ ≤ Real.sqrt ((4 * ‖B‖ * ‖w‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 4 * ‖B‖ * ‖w‖ := Real.sqrt_sq (by positivity)

/-- Discrete quadratic structure tensor `M_d(j) = ∑ k, K_σ j k • (∇_ρ d)_k (∇_ρ d)_kᵀ`,
discretizing `(∇ d_ρ ∇ d_ρᵀ)_σ` (Section 2.3 and Section 5.1). -/
noncomputable def discreteStructureTensor {M : ℕ}
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ)
    (d : EuclideanSpace ℝ (Fin M)) (j : Fin M) : Fin 2 → Fin 2 → ℝ :=
  fun r c ↦ ∑ k : Fin M, K_σ j k * ((grad_ρ d k).ofLp r * (grad_ρ d k).ofLp c)

/-- The discrete quadratic structure tensor `M_d(j)` is symmetric at every pixel `j`. -/
theorem discreteStructureTensor_isSymm {M : ℕ}
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ)
    (d : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    Matrix.IsSymm (Matrix.of (discreteStructureTensor grad_ρ K_σ d j)) := by
  ext r c
  simp only [Matrix.transpose_apply, Matrix.of_apply, discreteStructureTensor]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The discrete quadratic structure tensor `M_d(j)` has nonnegative trace whenever `K_σ ≥ 0`. -/
theorem discreteStructureTensor_trace_nonneg {M : ℕ}
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    {K_σ : Fin M → Fin M → ℝ} (hK_σ : ∀ j k, 0 ≤ K_σ j k)
    (d : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    0 ≤ symmTrace (Matrix.of (discreteStructureTensor grad_ρ K_σ d j)) := by
  rw [symmTrace_def]
  simp only [Matrix.of_apply, discreteStructureTensor, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsq : 0 ≤ (grad_ρ d k).ofLp 0 * (grad_ρ d k).ofLp 0 +
      (grad_ρ d k).ofLp 1 * (grad_ρ d k).ofLp 1 :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have heq : K_σ j k * ((grad_ρ d k).ofLp 0 * (grad_ρ d k).ofLp 0) +
      K_σ j k * ((grad_ρ d k).ofLp 1 * (grad_ρ d k).ofLp 1) =
      K_σ j k * ((grad_ρ d k).ofLp 0 * (grad_ρ d k).ofLp 0 +
        (grad_ρ d k).ofLp 1 * (grad_ρ d k).ofLp 1) := by ring
  rw [heq]
  exact mul_nonneg (hK_σ j k) hsq

/-- Positive semidefiniteness of the discrete quadratic structure tensor `M_d(j)` for any
nonnegative smoothing kernel `K_σ ≥ 0`: `wᵀ M_d(j) w ≥ 0` for all `w : Fin 2 → ℝ`. -/
theorem discreteStructureTensor_quadForm_nonneg {M : ℕ}
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    {K_σ : Fin M → Fin M → ℝ} (hK_σ : ∀ j k, 0 ≤ K_σ j k)
    (d : EuclideanSpace ℝ (Fin M)) (j : Fin M) (w : Fin 2 → ℝ) :
    0 ≤ ∑ r : Fin 2, ∑ c : Fin 2, w r * discreteStructureTensor grad_ρ K_σ d j r c * w c := by
  have hrew : (∑ r : Fin 2, ∑ c : Fin 2,
      w r * discreteStructureTensor grad_ρ K_σ d j r c * w c) =
      ∑ k : Fin M, K_σ j k * (w 0 * (grad_ρ d k).ofLp 0 + w 1 * (grad_ρ d k).ofLp 1) ^ 2 := by
    simp only [Fin.sum_univ_two, discreteStructureTensor, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrew]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hK_σ j k) (sq_nonneg _)

private noncomputable def gradCoordCLM {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (k : Fin M) (r : Fin 2) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  (sinogramCoordCLM 2 r).comp ((ContinuousLinearMap.proj (R := ℝ) k).comp (grad_ρ.comp R))

private lemma abs_grad_R_coord_le {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin N)) (k : Fin M) (r : Fin 2) :
    |(grad_ρ (R u) k).ofLp r| ≤ ‖grad_ρ‖ * ‖R‖ * ‖u‖ := by
  have h1 : |(grad_ρ (R u) k).ofLp r| ≤ ‖grad_ρ (R u) k‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (grad_ρ (R u) k) r
  have h2 : ‖grad_ρ (R u) k‖ ≤ ‖grad_ρ (R u)‖ := norm_le_pi_norm (grad_ρ (R u)) k
  have h3 : ‖grad_ρ (R u)‖ ≤ ‖grad_ρ‖ * ‖R u‖ := grad_ρ.le_opNorm (R u)
  have h4 : ‖R u‖ ≤ ‖R‖ * ‖u‖ := R.le_opNorm u
  calc |(grad_ρ (R u) k).ofLp r|
    _ ≤ ‖grad_ρ‖ * ‖R u‖ := (h1.trans h2).trans h3
    _ ≤ ‖grad_ρ‖ * (‖R‖ * ‖u‖) := mul_le_mul_of_nonneg_left h4 (norm_nonneg grad_ρ)
    _ = ‖grad_ρ‖ * ‖R‖ * ‖u‖ := by ring

private noncomputable def discreteStructureTensorFDeriv {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ) (j : Fin M) (u : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.pi fun c ↦
    ∑ k : Fin M,
      ((K_σ j k * (grad_ρ (R u) k).ofLp r) • gradCoordCLM R grad_ρ k c +
        (K_σ j k * (grad_ρ (R u) k).ofLp c) • gradCoordCLM R grad_ρ k r)

private lemma hasFDerivAt_discreteStructureTensor {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ) (j : Fin M) (u : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun u' ↦ discreteStructureTensor grad_ρ K_σ (R u') j)
      (discreteStructureTensorFDeriv R grad_ρ K_σ j u) u := by
  unfold discreteStructureTensorFDeriv
  rw [hasFDerivAt_pi]
  intro r
  rw [hasFDerivAt_pi]
  intro c
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      HasFDerivAt
        (fun u' ↦ K_σ j k * (gradCoordCLM R grad_ρ k r u' * gradCoordCLM R grad_ρ k c u'))
        ((K_σ j k * (grad_ρ (R u) k).ofLp r) • gradCoordCLM R grad_ρ k c +
          (K_σ j k * (grad_ρ (R u) k).ofLp c) • gradCoordCLM R grad_ρ k r) u := by
    intro k _
    have hmul := (((gradCoordCLM R grad_ρ k r).hasFDerivAt (x := u)).mul
      ((gradCoordCLM R grad_ρ k c).hasFDerivAt (x := u))).const_mul (K_σ j k)
    refine hmul.congr_fderiv ?_
    ext du
    simp only [smul_apply, add_apply, smul_eq_mul, gradCoordCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sinogramCoordCLM_apply]
    ring
  have hsum := HasFDerivAt.sum hterm
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' ↦ ?_)
  simp only [discreteStructureTensor, Finset.sum_apply, gradCoordCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sinogramCoordCLM_apply]

private lemma contDiff_discreteStructureTensor {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ) (j : Fin M) :
    ContDiff ℝ 1 (fun u ↦ discreteStructureTensor grad_ρ K_σ (R u) j) := by
  rw [contDiff_pi]
  intro r
  rw [contDiff_pi]
  intro c
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul ((gradCoordCLM R grad_ρ k r).contDiff.mul
      (gradCoordCLM R grad_ρ k c).contDiff)

private lemma discreteStructureTensor_add {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ) (j : Fin M) (u du : EuclideanSpace ℝ (Fin N)) :
    discreteStructureTensor grad_ρ K_σ (R (u + du)) j =
      discreteStructureTensor grad_ρ K_σ (R u) j +
      discreteStructureTensorFDeriv R grad_ρ K_σ j u du +
      discreteStructureTensor grad_ρ K_σ (R du) j := by
  ext r c
  simp only [discreteStructureTensor, discreteStructureTensorFDeriv, Pi.add_apply,
    ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, gradCoordCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sinogramCoordCLM_apply,
    map_add, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma norm_discreteStructureTensor_le {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    {K_σ : Fin M → Fin M → ℝ} (hK_σ : ∀ j k, 0 ≤ K_σ j k) (j : Fin M)
    (u : EuclideanSpace ℝ (Fin N)) :
    ‖discreteStructureTensor grad_ρ K_σ (R u) j‖ ≤
      ((∑ k : Fin M, K_σ j k) * (‖grad_ρ‖ * ‖R‖) ^ 2) * ‖u‖ ^ 2 := by
  have hC : 0 ≤ ∑ k : Fin M, K_σ j k := Finset.sum_nonneg fun k _ ↦ hK_σ j k
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro c
  rw [Real.norm_eq_abs]
  dsimp [discreteStructureTensor]
  calc |∑ k : Fin M, K_σ j k * ((grad_ρ (R u) k).ofLp r * (grad_ρ (R u) k).ofLp c)|
    _ ≤ ∑ k : Fin M, |K_σ j k * ((grad_ρ (R u) k).ofLp r * (grad_ρ (R u) k).ofLp c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin M, K_σ j k * ((‖grad_ρ‖ * ‖R‖) ^ 2 * ‖u‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hK_σ j k)]
        have hr := abs_grad_R_coord_le R grad_ρ u k r
        have hc := abs_grad_R_coord_le R grad_ρ u k c
        have hk := hK_σ j k
        calc K_σ j k * (|(grad_ρ (R u) k).ofLp r| * |(grad_ρ (R u) k).ofLp c|)
          _ ≤ K_σ j k * ((‖grad_ρ‖ * ‖R‖ * ‖u‖) * (‖grad_ρ‖ * ‖R‖ * ‖u‖)) := by gcongr
          _ = K_σ j k * ((‖grad_ρ‖ * ‖R‖) ^ 2 * ‖u‖ ^ 2) := by ring
    _ = ((∑ k : Fin M, K_σ j k) * (‖grad_ρ‖ * ‖R‖) ^ 2) * ‖u‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

private lemma norm_discreteStructureTensorFDeriv_apply_le {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    {K_σ : Fin M → Fin M → ℝ} (hK_σ : ∀ j k, 0 ≤ K_σ j k) (j : Fin M)
    (u du : EuclideanSpace ℝ (Fin N)) :
    ‖discreteStructureTensorFDeriv R grad_ρ K_σ j u du‖ ≤
      (2 * ((∑ k : Fin M, K_σ j k) * (‖grad_ρ‖ * ‖R‖) ^ 2)) * ‖u‖ * ‖du‖ := by
  have hC : 0 ≤ ∑ k : Fin M, K_σ j k := Finset.sum_nonneg fun k _ ↦ hK_σ j k
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro c
  rw [Real.norm_eq_abs]
  simp only [discreteStructureTensorFDeriv, ContinuousLinearMap.pi_apply,
    sum_apply, add_apply, smul_apply, smul_eq_mul, gradCoordCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sinogramCoordCLM_apply]
  calc |∑ k : Fin M,
        (K_σ j k * (grad_ρ (R u) k).ofLp r * (grad_ρ (R du) k).ofLp c +
          K_σ j k * (grad_ρ (R u) k).ofLp c * (grad_ρ (R du) k).ofLp r)|
    _ ≤ ∑ k : Fin M,
          |K_σ j k * (grad_ρ (R u) k).ofLp r * (grad_ρ (R du) k).ofLp c +
            K_σ j k * (grad_ρ (R u) k).ofLp c * (grad_ρ (R du) k).ofLp r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin M, K_σ j k * (2 * (‖grad_ρ‖ * ‖R‖) ^ 2 * ‖u‖ * ‖du‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hur := abs_grad_R_coord_le R grad_ρ u k r
        have huc := abs_grad_R_coord_le R grad_ρ u k c
        have hdur := abs_grad_R_coord_le R grad_ρ du k r
        have hduc := abs_grad_R_coord_le R grad_ρ du k c
        have hk := hK_σ j k
        calc |K_σ j k * (grad_ρ (R u) k).ofLp r * (grad_ρ (R du) k).ofLp c +
              K_σ j k * (grad_ρ (R u) k).ofLp c * (grad_ρ (R du) k).ofLp r|
          _ ≤ |K_σ j k * (grad_ρ (R u) k).ofLp r * (grad_ρ (R du) k).ofLp c| +
              |K_σ j k * (grad_ρ (R u) k).ofLp c * (grad_ρ (R du) k).ofLp r| := abs_add_le _ _
          _ = K_σ j k * |(grad_ρ (R u) k).ofLp r| * |(grad_ρ (R du) k).ofLp c| +
              K_σ j k * |(grad_ρ (R u) k).ofLp c| * |(grad_ρ (R du) k).ofLp r| := by
              simp only [abs_mul, abs_of_nonneg hk]
          _ ≤ K_σ j k * (‖grad_ρ‖ * ‖R‖ * ‖u‖) * (‖grad_ρ‖ * ‖R‖ * ‖du‖) +
              K_σ j k * (‖grad_ρ‖ * ‖R‖ * ‖u‖) * (‖grad_ρ‖ * ‖R‖ * ‖du‖) := by gcongr
          _ = K_σ j k * (2 * (‖grad_ρ‖ * ‖R‖) ^ 2 * ‖u‖ * ‖du‖) := by ring
    _ = (2 * ((∑ k : Fin M, K_σ j k) * (‖grad_ρ‖ * ‖R‖) ^ 2)) * ‖u‖ * ‖du‖ := by
        rw [← Finset.sum_mul]
        ring

/-- **Discrete non-convex directional gradient coupling operator `J(u, v) = A_{Ru} ∇_h v`**
(Section 4 and Section 5.1): maps `(u, v)` to
`(j ↦ A_{M_{Ru}(j)} (∇_h v)_j)` where `M_{Ru} = (∇ (R u)_ρ ∇ (R u)_ρᵀ)_σ` is the quadratic
structure tensor `discreteStructureTensor grad_ρ K_σ (R u)`. -/
noncomputable def discreteCouplingJ {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ)
    (grad_v : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (β₃ : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))
    (j : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  matVec2CLM (paperSymmDirMat β₃ (discreteStructureTensor grad_ρ K_σ (R p.1) j)) (grad_v p.2 j)

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [abs_le]
  have hp : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
      (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by field_simp
  rw [h1, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

private lemma matVec2CLM_norm_apply_le (B : Fin 2 → Fin 2 → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖matVec2CLM B w‖ ≤ 4 * ‖B‖ * ‖w‖ := by
  have hn : ‖matVec2CLM‖ ≤ 4 := LinearMap.mkContinuous₂_norm_le _ (by norm_num) _
  exact (matVec2CLM.le_opNorm₂ B w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg B)) (norm_nonneg w))

private lemma norm_paperSymmDirMat_le {β₃ : ℝ} (hβ₃ : 0 ≤ β₃) (S : Fin 2 → Fin 2 → ℝ) :
    ‖paperSymmDirMat β₃ S‖ ≤ 4 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro k
  dsimp [paperSymmDirMat]
  rw [directionTensor_def]
  set M := (1 / 2 : ℝ) • (Matrix.of S + Matrix.transpose (Matrix.of S))
  have hden : 1 ≤ 1 + β₃ * symmCoherence M ^ 2 := by
    have : 0 ≤ β₃ * symmCoherence M ^ 2 := mul_nonneg hβ₃ (sq_nonneg _)
    linarith
  have hw1 : |paperWeight₁ β₃ (symmCoherence M) (symmTrace M)| ≤ 2 := by
    rw [paperWeight₁_def]
    have ht := abs_tanh_le_one (symmTrace M)
    have hdiv : |Real.tanh (symmTrace M) / (1 + β₃ * symmCoherence M ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hden), div_le_one (zero_lt_one.trans_le hden)]
      exact ht.trans hden
    calc |(10 : ℝ) ^ (-6 : ℤ) + Real.tanh (symmTrace M) /
            (1 + β₃ * symmCoherence M ^ 2)|
      _ ≤ |(10 : ℝ) ^ (-6 : ℤ)| +
            |Real.tanh (symmTrace M) / (1 + β₃ * symmCoherence M ^ 2)| := abs_add_le _ _
      _ ≤ 1 + 1 := by
            have h10 : |(10 : ℝ) ^ (-6 : ℤ)| ≤ 1 := by norm_num
            exact add_le_add h10 hdiv
      _ = 2 := by norm_num
  have hw2 : |paperWeight₂ (symmCoherence M) (symmTrace M)| ≤ 2 := by
    rw [paperWeight₂_def]
    have ht := abs_tanh_le_one (symmTrace M)
    calc |(10 : ℝ) ^ (-6 : ℤ) + Real.tanh (symmTrace M)|
      _ ≤ |(10 : ℝ) ^ (-6 : ℤ)| + |Real.tanh (symmTrace M)| := abs_add_le _ _
      _ ≤ 1 + 1 := by
            have h10 : |(10 : ℝ) ^ (-6 : ℤ)| ≤ 1 := by norm_num
            exact add_le_add h10 ht
      _ = 2 := by norm_num
  have he1 : |(symmEigenvec₁ M).ofLp i| ≤ 1 :=
    (PiLp.norm_apply_le (symmEigenvec₁ M) i).trans (norm_symmEigenvec₁ M).le
  have he2 : |(symmEigenvec₂ M).ofLp i| ≤ 1 :=
    (PiLp.norm_apply_le (symmEigenvec₂ M) i).trans (norm_symmEigenvec₂ M).le
  have he1k : |(symmEigenvec₁ M).ofLp k| ≤ 1 :=
    (PiLp.norm_apply_le (symmEigenvec₁ M) k).trans (norm_symmEigenvec₁ M).le
  have he2k : |(symmEigenvec₂ M).ofLp k| ≤ 1 :=
    (PiLp.norm_apply_le (symmEigenvec₂ M) k).trans (norm_symmEigenvec₂ M).le
  calc |paperWeight₁ β₃ (symmCoherence M) (symmTrace M) *
          ((symmEigenvec₁ M).ofLp i * (symmEigenvec₁ M).ofLp k) +
        paperWeight₂ (symmCoherence M) (symmTrace M) *
          ((symmEigenvec₂ M).ofLp i * (symmEigenvec₂ M).ofLp k)|
    _ ≤ |paperWeight₁ β₃ (symmCoherence M) (symmTrace M) *
          ((symmEigenvec₁ M).ofLp i * (symmEigenvec₁ M).ofLp k)| +
        |paperWeight₂ (symmCoherence M) (symmTrace M) *
          ((symmEigenvec₂ M).ofLp i * (symmEigenvec₂ M).ofLp k)| := abs_add_le _ _
    _ = |paperWeight₁ β₃ (symmCoherence M) (symmTrace M)| *
          (|(symmEigenvec₁ M).ofLp i| * |(symmEigenvec₁ M).ofLp k|) +
        |paperWeight₂ (symmCoherence M) (symmTrace M)| *
          (|(symmEigenvec₂ M).ofLp i| * |(symmEigenvec₂ M).ofLp k|) := by
        simp only [abs_mul]
    _ ≤ 2 * (1 * 1) + 2 * (1 * 1) := by gcongr
    _ = 4 := by norm_num

/-- **Discretized Joint Reconstruction `CompositeObjective`** (Section 4 and Section 5.1):
packages the smooth convex fidelity + image TV `f(u, v) = F(u, v) + β₁ TV_h(u)`, the
non-smooth directional TV seminorm `g(z) = β₂ ‖z‖_{2,1}`, and the smooth non-convex directional
gradient coupling `J(u, v) = A_{Ru} ∇_h v` with quadratic PSD structure tensor
`M_{Ru} = (∇ (R u)_ρ ∇ (R u)_ρᵀ)_σ` into a `CompositeObjective`. -/
noncomputable def discreteJointCompositeObj {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ) (hK_σ : ∀ j k, 0 ≤ K_σ j k)
    (grad_v : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    {w₁ mask : Fin M → ℝ} (hw₁ : ∀ j, 0 ≤ w₁ j) (hmask : ∀ j, 0 ≤ mask j)
    (b : EuclideanSpace ℝ (Fin M)) {α₂ α₃ β₁ β₂ β₃ : ℝ}
    (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (tv_u : EuclideanSpace ℝ (Fin N) → ℝ)
    (htv_u_conv : ConvexOn ℝ Set.univ tv_u)
    (htv_u_nonneg : ∀ u, 0 ≤ tv_u u) :
    CompositeObjective (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
      (Fin M → EuclideanSpace ℝ (Fin 2)) where
  f := fun p ↦ jointFidelity R w₁ mask b α₂ α₃ p.1 p.2 + β₁ * tv_u p.1
  g := discreteDtvSeminorm β₂
  J := discreteCouplingJ R grad_ρ K_σ grad_v β₃
  f_convex := by
    have hc1 : ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          (1 / 2 : ℝ) * ∑ j : Fin M, w₁ j * ((R p.1).ofLp j - p.2.ofLp j) ^ 2) := by
      refine (convexOn_finset_sum Finset.univ fun j _ ↦ ?_).smul (by norm_num)
      let L : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) →ₗ[ℝ] ℝ :=
        ((sinogramCoordCLM M j).comp R).toLinearMap.comp (LinearMap.fst ℝ _ _) -
          (sinogramCoordCLM M j).toLinearMap.comp (LinearMap.snd ℝ _ _)
      simpa [L] using (convexOn_sq_sub_linear L 0).smul (hw₁ j)
    have hc2 : ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          (α₂ / 2) * ∑ j : Fin M, mask j * ((R p.1).ofLp j - b.ofLp j) ^ 2) := by
      refine (convexOn_finset_sum Finset.univ fun j _ ↦ ?_).smul (by positivity)
      let L : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) →ₗ[ℝ] ℝ :=
        ((sinogramCoordCLM M j).comp R).toLinearMap.comp (LinearMap.fst ℝ _ _)
      simpa [L] using (convexOn_sq_sub_linear L (b.ofLp j)).smul (hmask j)
    have hc3 : ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          (α₃ / 2) * ∑ j : Fin M, mask j * (p.2.ofLp j - b.ofLp j) ^ 2) := by
      refine (convexOn_finset_sum Finset.univ fun j _ ↦ ?_).smul (by positivity)
      let L : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) →ₗ[ℝ] ℝ :=
        (sinogramCoordCLM M j).toLinearMap.comp (LinearMap.snd ℝ _ _)
      simpa [L] using (convexOn_sq_sub_linear L (b.ofLp j)).smul (hmask j)
    have hc_u : ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ β₁ * tv_u p.1) :=
      (htv_u_conv.comp_linearMap (LinearMap.fst ℝ _ _)).smul hβ₁
    exact ((hc1.add hc2).add hc3).add hc_u
  f_bddBelow := ⟨0, fun p ↦ by
    have h1 := jointFidelity_nonneg R hw₁ hmask b hα₂ hα₃ p.1 p.2
    have h2 := mul_nonneg hβ₁ (htv_u_nonneg p.1)
    linarith⟩
  g_nonneg := fun z ↦ mul_nonneg hβ₂ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  g_smul := fun t z ↦ by
    simp only [discreteDtvSeminorm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
    ring
  g_add_le := fun z₁ z₂ ↦ by
    simp only [discreteDtvSeminorm, Pi.add_apply]
    have hsum : ∑ j : Fin M, ‖z₁ j + z₂ j‖ ≤ ∑ j : Fin M, (‖z₁ j‖ + ‖z₂ j‖) :=
      Finset.sum_le_sum fun j _ ↦ norm_add_le _ _
    rw [Finset.sum_add_distrib] at hsum
    nlinarith
  g_lip := ⟨β₂ * (M : ℝ), by positivity, fun z ↦ by
    have hsum : ∑ j : Fin M, ‖z j‖ ≤ ∑ _j : Fin M, ‖z‖ :=
      Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm z j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc discreteDtvSeminorm β₂ z = β₂ * ∑ j : Fin M, ‖z j‖ := rfl
      _ ≤ β₂ * ((M : ℝ) * ‖z‖) := mul_le_mul_of_nonneg_left hsum hβ₂
      _ = (β₂ * (M : ℝ)) * ‖z‖ := by ring⟩
  J_contDiff := by
    rw [contDiff_pi]
    intro j
    have hA_cd : ContDiff ℝ 1 (paperSymmDirMat β₃) :=
      contDiff_one_directionTensor_paperWeights hβ₃
    have hT_cd : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          discreteStructureTensor grad_ρ K_σ (R p.1) j) :=
      (contDiff_discreteStructureTensor R grad_ρ K_σ j).comp contDiff_fst
    let L2 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp
        (grad_v.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))))
    exact matVec2CLM.isBoundedBilinearMap.contDiff.comp
      ((hA_cd.comp hT_cd).prodMk L2.contDiff)
  quad_bound_x := by
    intro K hK
    obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall 0
    let R_K : ℝ := max RK 0
    have hR_K_nonneg : 0 ≤ R_K := le_max_right RK 0
    have hmem_K : ∀ p ∈ K, ‖p‖ ≤ R_K := fun p hp ↦ by
      have h1 : dist p 0 ≤ RK := Metric.mem_closedBall.1 (hRK hp)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left RK 0)
    let C_quad : Fin M → ℝ := fun j ↦ (∑ k : Fin M, K_σ j k) * (‖grad_ρ‖ * ‖R‖) ^ 2
    have hC_quad_nonneg : ∀ j, 0 ≤ C_quad j := fun j ↦ by
      have hK_sum : 0 ≤ ∑ k : Fin M, K_σ j k := Finset.sum_nonneg fun k _ ↦ hK_σ j k
      exact mul_nonneg hK_sum (sq_nonneg _)
    have hC_quad_sum_nonneg : 0 ≤ ∑ j : Fin M, C_quad j :=
      Finset.sum_nonneg fun j _ ↦ hC_quad_nonneg j
    let R_M : ℝ := (∑ j : Fin M, C_quad j) * (R_K + 1) ^ 2 + 1
    have hR_M_pos : 0 < R_M := by positivity
    obtain ⟨C_A, hC_A_nonneg, hquad_A⟩ := quad_bound_directionTensor_paperWeights hβ₃ R_M
    have hA_cd : ContDiff ℝ 1 (paperSymmDirMat β₃) :=
      contDiff_one_directionTensor_paperWeights hβ₃
    obtain ⟨M_fd0, hM_fd0⟩ :=
      (isCompact_closedBall (0 : Fin 2 → Fin 2 → ℝ) R_M).exists_bound_of_continuousOn
        (hA_cd.continuous_fderiv one_ne_zero).norm.continuousOn
    let M_fd : ℝ := max M_fd0 0
    have hM_fd_nonneg : 0 ≤ M_fd := le_max_right M_fd0 0
    let B_j : Fin M → ℝ := fun j ↦
      max (4 * (C_A * (2 * C_quad j * R_K + C_quad j) ^ 2 + M_fd * C_quad j) * (‖grad_v‖ * R_K))
        (4 * (8 + M_fd * (2 * C_quad j * R_K)) * (‖grad_v‖ * R_K))
    have hB_j_nonneg : ∀ j, 0 ≤ B_j j := fun j ↦ by
      have hCj := hC_quad_nonneg j
      exact le_trans (by positivity) (le_max_left _ _)
    let L_x : ℝ := β₂ * ∑ j : Fin M, B_j j
    refine ⟨L_x, mul_nonneg hβ₂ (Finset.sum_nonneg fun j _ ↦ hB_j_nonneg j), fun p hp dx ↦ ?_⟩
    have hx_norm : ‖p.1‖ ≤ R_K := (le_max_left ‖p.1‖ ‖p.2‖).trans (hmem_K p hp)
    have hy_norm : ‖p.2‖ ≤ R_K := (le_max_right ‖p.1‖ ‖p.2‖).trans (hmem_K p hp)
    have hcomp_bound : ∀ j : Fin M,
        ‖(discreteCouplingJ R grad_ρ K_σ grad_v β₃ (p.1 + dx, p.2) -
            discreteCouplingJ R grad_ρ K_σ grad_v β₃ p -
            fderiv ℝ (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) p.1 dx) j‖ ≤
          B_j j * ‖dx‖ ^ 2 := by
      intro j
      let L_vj : (Fin 2 → Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        matVec2CLM.flip (grad_v p.2 j)
      let T_j : EuclideanSpace ℝ (Fin N) → (Fin 2 → Fin 2 → ℝ) :=
        fun u ↦ discreteStructureTensor grad_ρ K_σ (R u) j
      let DT_j : EuclideanSpace ℝ (Fin N) →
          EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
        discreteStructureTensorFDeriv R grad_ρ K_σ j
      have hfd_j :
          fderiv ℝ (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) p.1 dx j =
          L_vj (fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)) := by
        have hproj := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt (x :=
          discreteCouplingJ R grad_ρ K_σ grad_v β₃ p)
        have hfn :
            DifferentiableAt ℝ
              (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) p.1 := by
          rw [differentiableAt_pi]
          intro k
          exact (matVec2CLM.flip (grad_v p.2 k)).differentiableAt.comp p.1
            ((hA_cd.differentiable one_ne_zero _).comp p.1
              (hasFDerivAt_discreteStructureTensor R grad_ρ K_σ k p.1).differentiableAt)
        have hcomp : (⇑(ContinuousLinearMap.proj (R := ℝ) j) ∘
            fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) =
            fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2) j := rfl
        have h1 :
            fderiv ℝ (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) p.1 dx j =
            fderiv ℝ (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2) j) p.1 dx := by
          rw [← hcomp, (hproj.comp p.1 hfn.hasFDerivAt).fderiv]
          rfl
        have h2 : HasFDerivAt
            (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2) j)
            (L_vj.comp ((fderiv ℝ (paperSymmDirMat β₃) (T_j p.1)).comp (DT_j p.1))) p.1 :=
          L_vj.hasFDerivAt.comp p.1
            ((hA_cd.differentiable one_ne_zero (T_j p.1)).hasFDerivAt.comp p.1
              (hasFDerivAt_discreteStructureTensor R grad_ρ K_σ j p.1))
        rw [h1, h2.fderiv]
        rfl
      have hdiff_eq :
          (discreteCouplingJ R grad_ρ K_σ grad_v β₃ (p.1 + dx, p.2) -
            discreteCouplingJ R grad_ρ K_σ grad_v β₃ p -
            fderiv ℝ (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) p.1 dx) j =
          L_vj (paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
            fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)) := by
        simp only [Pi.sub_apply, hfd_j]
        dsimp [discreteCouplingJ, L_vj, T_j, DT_j]
        rw [← sub_apply, ← sub_apply, ← map_sub matVec2CLM, ← map_sub matVec2CLM]
      rw [hdiff_eq]
      have hCj_nonneg : 0 ≤ C_quad j := hC_quad_nonneg j
      have hCj_le : C_quad j ≤ ∑ k : Fin M, C_quad k :=
        Finset.single_le_sum (fun k _ ↦ hC_quad_nonneg k) (Finset.mem_univ j)
      have hTx_mem : T_j p.1 ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R_M := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hR_le : R_K ≤ R_K + 1 := by linarith
        calc ‖T_j p.1‖ ≤ C_quad j * ‖p.1‖ ^ 2 := norm_discreteStructureTensor_le R grad_ρ hK_σ j p.1
          _ ≤ (∑ k : Fin M, C_quad k) * (R_K + 1) ^ 2 := by
              have : ‖p.1‖ ≤ R_K + 1 := hx_norm.trans hR_le
              gcongr
          _ ≤ R_M := by dsimp [R_M]; linarith
      have hfd_le : ‖fderiv ℝ (paperSymmDirMat β₃) (T_j p.1)‖ ≤ M_fd := by
        have h1 := hM_fd0 (T_j p.1) hTx_mem
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left M_fd0 0)
      have hgv_le : ‖grad_v p.2 j‖ ≤ ‖grad_v‖ * R_K :=
        (norm_le_pi_norm (grad_v p.2) j).trans ((grad_v.le_opNorm p.2).trans (by gcongr))
      by_cases hdx1 : ‖dx‖ ≤ 1
      · let δM : Fin 2 → Fin 2 → ℝ := T_j (p.1 + dx) - T_j p.1
        have hTadd : T_j p.1 + δM = T_j (p.1 + dx) := add_sub_cancel _ _
        have hδM_eq : δM = DT_j p.1 dx + T_j dx := by
          have hadd := discreteStructureTensor_add R grad_ρ K_σ j p.1 dx
          change T_j (p.1 + dx) = T_j p.1 + DT_j p.1 dx + T_j dx at hadd
          dsimp [δM]
          rw [hadd, add_assoc, add_sub_cancel_left]
        have hTxdx_mem : T_j p.1 + δM ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R_M := by
          rw [hTadd, Metric.mem_closedBall, dist_zero_right]
          have hsum_norm : ‖p.1 + dx‖ ≤ R_K + 1 :=
            (norm_add_le p.1 dx).trans (add_le_add hx_norm hdx1)
          calc ‖T_j (p.1 + dx)‖ ≤ C_quad j * ‖p.1 + dx‖ ^ 2 :=
                norm_discreteStructureTensor_le R grad_ρ hK_σ j (p.1 + dx)
            _ ≤ (∑ k : Fin M, C_quad k) * (R_K + 1) ^ 2 := by gcongr
            _ ≤ R_M := by dsimp [R_M]; linarith
        have hδM_le : ‖δM‖ ≤ (2 * C_quad j * R_K + C_quad j) * ‖dx‖ := by
          rw [hδM_eq]
          have h1 := norm_discreteStructureTensorFDeriv_apply_le R grad_ρ hK_σ j p.1 dx
          have h2 := norm_discreteStructureTensor_le R grad_ρ hK_σ j dx
          have hsq_le : ‖dx‖ ^ 2 ≤ ‖dx‖ := by nlinarith [norm_nonneg dx]
          calc ‖DT_j p.1 dx + T_j dx‖
            _ ≤ ‖DT_j p.1 dx‖ + ‖T_j dx‖ := norm_add_le _ _
            _ ≤ (2 * C_quad j) * ‖p.1‖ * ‖dx‖ + C_quad j * ‖dx‖ ^ 2 := add_le_add h1 h2
            _ ≤ (2 * C_quad j) * R_K * ‖dx‖ + C_quad j * ‖dx‖ := by gcongr
            _ = (2 * C_quad j * R_K + C_quad j) * ‖dx‖ := by ring
        have hdecomp :
            paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
              fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx) =
            (paperSymmDirMat β₃ (T_j p.1 + δM) - paperSymmDirMat β₃ (T_j p.1) -
              fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) δM) +
            fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (T_j dx) := by
          rw [hTadd, hδM_eq, map_add]
          abel
        have hrem_le :
            ‖paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
              fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)‖ ≤
            (C_A * (2 * C_quad j * R_K + C_quad j) ^ 2 + M_fd * C_quad j) * ‖dx‖ ^ 2 := by
          rw [hdecomp]
          have hq1 := hquad_A (T_j p.1) hTx_mem δM hTxdx_mem
          have hq2 : ‖fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (T_j dx)‖ ≤
              M_fd * (C_quad j * ‖dx‖ ^ 2) :=
            ((fderiv ℝ (paperSymmDirMat β₃) (T_j p.1)).le_opNorm (T_j dx)).trans
              (mul_le_mul hfd_le (norm_discreteStructureTensor_le R grad_ρ hK_σ j dx)
                (norm_nonneg _) hM_fd_nonneg)
          calc ‖(paperSymmDirMat β₃ (T_j p.1 + δM) - paperSymmDirMat β₃ (T_j p.1) -
                  fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) δM) +
                fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (T_j dx)‖
            _ ≤ ‖paperSymmDirMat β₃ (T_j p.1 + δM) - paperSymmDirMat β₃ (T_j p.1) -
                  fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) δM‖ +
                ‖fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (T_j dx)‖ := norm_add_le _ _
            _ ≤ C_A * ‖δM‖ ^ 2 + M_fd * (C_quad j * ‖dx‖ ^ 2) := add_le_add hq1 hq2
            _ ≤ C_A * ((2 * C_quad j * R_K + C_quad j) * ‖dx‖) ^ 2 +
                  M_fd * (C_quad j * ‖dx‖ ^ 2) := by gcongr
            _ = (C_A * (2 * C_quad j * R_K + C_quad j) ^ 2 + M_fd * C_quad j) * ‖dx‖ ^ 2 := by ring
        calc ‖L_vj (paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
                fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx))‖
          _ ≤ 4 * ‖paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
                fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)‖ * ‖grad_v p.2 j‖ :=
              matVec2CLM_norm_apply_le _ _
          _ ≤ 4 * ((C_A * (2 * C_quad j * R_K + C_quad j) ^ 2 + M_fd * C_quad j) * ‖dx‖ ^ 2) *
                (‖grad_v‖ * R_K) := by gcongr
          _ = (4 * (C_A * (2 * C_quad j * R_K + C_quad j) ^ 2 + M_fd * C_quad j) *
                (‖grad_v‖ * R_K)) * ‖dx‖ ^ 2 := by ring
          _ ≤ B_j j * ‖dx‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · push Not at hdx1
        have hdx_le_sq : ‖dx‖ ≤ ‖dx‖ ^ 2 := by nlinarith
        have hone_le_sq : 1 ≤ ‖dx‖ ^ 2 := by nlinarith
        have hDT_le : ‖DT_j p.1 dx‖ ≤ (2 * C_quad j * R_K) * ‖dx‖ := by
          calc ‖DT_j p.1 dx‖ ≤ (2 * C_quad j) * ‖p.1‖ * ‖dx‖ :=
                norm_discreteStructureTensorFDeriv_apply_le R grad_ρ hK_σ j p.1 dx
            _ ≤ (2 * C_quad j) * R_K * ‖dx‖ := by gcongr
            _ = (2 * C_quad j * R_K) * ‖dx‖ := by ring
        have hrem_le :
            ‖paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
              fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)‖ ≤
            (8 + M_fd * (2 * C_quad j * R_K)) * ‖dx‖ ^ 2 := by
          calc ‖paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
                  fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)‖
            _ ≤ ‖paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1)‖ +
                  ‖fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)‖ := norm_sub_le _ _
            _ ≤ (‖paperSymmDirMat β₃ (T_j (p.1 + dx))‖ + ‖paperSymmDirMat β₃ (T_j p.1)‖) +
                  ‖fderiv ℝ (paperSymmDirMat β₃) (T_j p.1)‖ * ‖DT_j p.1 dx‖ :=
                add_le_add (norm_sub_le _ _) ((fderiv ℝ (paperSymmDirMat β₃) (T_j p.1)).le_opNorm _)
            _ ≤ (4 + 4) + M_fd * ((2 * C_quad j * R_K) * ‖dx‖) := by
                gcongr
                · exact norm_paperSymmDirMat_le hβ₃ _
                · exact norm_paperSymmDirMat_le hβ₃ _
            _ = 8 * 1 + M_fd * ((2 * C_quad j * R_K) * ‖dx‖) := by ring
            _ ≤ 8 * ‖dx‖ ^ 2 + M_fd * ((2 * C_quad j * R_K) * ‖dx‖ ^ 2) := by gcongr
            _ = (8 + M_fd * (2 * C_quad j * R_K)) * ‖dx‖ ^ 2 := by ring
        calc ‖L_vj (paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
                fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx))‖
          _ ≤ 4 * ‖paperSymmDirMat β₃ (T_j (p.1 + dx)) - paperSymmDirMat β₃ (T_j p.1) -
                fderiv ℝ (paperSymmDirMat β₃) (T_j p.1) (DT_j p.1 dx)‖ * ‖grad_v p.2 j‖ :=
              matVec2CLM_norm_apply_le _ _
          _ ≤ 4 * ((8 + M_fd * (2 * C_quad j * R_K)) * ‖dx‖ ^ 2) * (‖grad_v‖ * R_K) := by gcongr
          _ = (4 * (8 + M_fd * (2 * C_quad j * R_K)) * (‖grad_v‖ * R_K)) * ‖dx‖ ^ 2 := by ring
          _ ≤ B_j j * ‖dx‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    calc discreteDtvSeminorm β₂
          (discreteCouplingJ R grad_ρ K_σ grad_v β₃ (p.1 + dx, p.2) -
            discreteCouplingJ R grad_ρ K_σ grad_v β₃ p -
            fderiv ℝ (fun x' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (x', p.2)) p.1 dx)
      _ ≤ β₂ * ∑ j : Fin M, B_j j * ‖dx‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcomp_bound j) hβ₂
      _ = L_x * ‖dx‖ ^ 2 := by
          dsimp [L_x]
          rw [← Finset.sum_mul]
          ring
  quad_bound_y := by
    intro _K _hK
    refine ⟨0, le_rfl, fun p _ dy ↦ ?_⟩
    let L_y : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun v' j ↦
          matVec2CLM (paperSymmDirMat β₃ (discreteStructureTensor grad_ρ K_σ (R p.1) j))
            (grad_v v' j)
        map_add' := fun v₁ v₂ ↦ by ext j; simp [map_add]
        map_smul' := fun c v' ↦ by ext j; simp [map_smul]
        cont := continuous_pi fun j ↦
          (matVec2CLM
            (paperSymmDirMat β₃ (discreteStructureTensor grad_ρ K_σ (R p.1) j))).continuous.comp
            ((continuous_apply j).comp grad_v.continuous) }
    have heq_y : (fun y' ↦ discreteCouplingJ R grad_ρ K_σ grad_v β₃ (p.1, y')) = L_y := rfl
    rw [heq_y, ContinuousLinearMap.fderiv]
    change discreteDtvSeminorm β₂ (L_y (p.2 + dy) - L_y p.2 - L_y dy) ≤ 0 * ‖dy‖ ^ 2
    rw [map_add, add_sub_cancel_left, sub_self]
    simp [discreteDtvSeminorm]

/-- **Theorem 4.1 applied to the non-convex coupled discretized joint sinogram inpainting and
tomography model** (via Lemma 4.3, Definition 4.4, and Lemma 4.6): if the initial sublevel set
`{p | E_h(p) ≤ E_h(u_0, v_0)}` of the discretized joint objective
`E_h(u, v) = F(u, v) + β₁ TV_h(u) + β₂ ‖A_{Ru} ∇_h v‖_{2,1}` (with quadratic PSD structure tensor
`M_{Ru} = (∇ (R u)_ρ ∇ (R u)_ρᵀ)_σ`) is bounded, there exist finite local quadratic remainder
constants `Lx, Ly ≥ 0` on its closure such that whenever `τ_u(n) ∈ [Lx + τ_X, τ_u_hi]` and
`τ_v(n) ∈ [Ly + τ_Y, τ_v_hi]` with `τ_X > 0` and `τ_Y ≥ 0`, every sequence `(u_n, v_n)` generated
by Algorithm 1 (`IsAlternatingDescentSeq`) admits a norm-convergent subsequence whose limit
`(u*, v*)` is a coordinatewise critical point (`IsCoordCriticalPoint`, Definition 4.4). -/
theorem discreteJoint_alternating_descent_convergence {N M : ℕ}
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (grad_ρ : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    (K_σ : Fin M → Fin M → ℝ) (hK_σ : ∀ j k, 0 ≤ K_σ j k)
    (grad_v : EuclideanSpace ℝ (Fin M) →L[ℝ] (Fin M → EuclideanSpace ℝ (Fin 2)))
    {w₁ mask : Fin M → ℝ} (hw₁ : ∀ j, 0 ≤ w₁ j) (hmask : ∀ j, 0 ≤ mask j)
    (b : EuclideanSpace ℝ (Fin M)) {α₂ α₃ β₁ β₂ β₃ : ℝ}
    (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (tv_u : EuclideanSpace ℝ (Fin N) → ℝ)
    (htv_u_conv : ConvexOn ℝ Set.univ tv_u)
    (htv_u_nonneg : ∀ u, 0 ≤ tv_u u)
    {seq : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hsublevel : Bornology.IsBounded
      {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) |
        (discreteJointCompositeObj R grad_ρ K_σ hK_σ grad_v hw₁ hmask b hα₂ hα₃ hβ₁ hβ₂ hβ₃
          tv_u htv_u_conv htv_u_nonneg).eval p ≤
        (discreteJointCompositeObj R grad_ρ K_σ hK_σ grad_v hw₁ hmask b hα₂ hα₃ hβ₁ hβ₂ hβ₃
          tv_u htv_u_conv htv_u_nonneg).eval (seq 0)}) :
    let obj := discreteJointCompositeObj R grad_ρ K_σ hK_σ grad_v hw₁ hmask b hα₂ hα₃ hβ₁ hβ₂ hβ₃
      tv_u htv_u_conv htv_u_nonneg
    ∃ Lx Ly : ℝ, 0 ≤ Lx ∧ 0 ≤ Ly ∧
      ∀ {τ_u τ_v : ℕ → ℝ} {τ_X τ_Y τ_u_hi τ_v_hi : ℝ},
        0 < τ_X → 0 ≤ τ_Y →
        (∀ n, Lx + τ_X ≤ τ_u n) → (∀ n, τ_u n ≤ τ_u_hi) →
        (∀ n, Ly + τ_Y ≤ τ_v n) → (∀ n, τ_v n ≤ τ_v_hi) →
        IsAlternatingDescentSeq obj τ_u τ_v seq →
        ∃ (p_star : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) (φ : ℕ → ℕ),
          StrictMono φ ∧
          Tendsto (fun k ↦ seq (φ k)) atTop (𝓝 p_star) ∧
          IsCoordCriticalPoint obj.eval p_star := by
  intro obj
  let K : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
    closure {p | obj.eval p ≤ obj.eval (seq 0)}
  have hK_comp : IsCompact K :=
    isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hsublevel.closure⟩
  obtain ⟨Lx, hLx_nonneg, hqx⟩ := obj.quad_bound_x K hK_comp
  obtain ⟨Ly, hLy_nonneg, hqy⟩ := obj.quad_bound_y K hK_comp
  refine ⟨Lx, Ly, hLx_nonneg, hLy_nonneg, ?_⟩
  intro τ_u τ_v τ_X τ_Y τ_u_hi τ_v_hi hτX hτY hτu hτu_hi hτv hτv_hi hseq
  obtain ⟨_, ⟨p_star, φ, hφ, hlim⟩, hcrit⟩ :=
    alternating_descent_convergence_finiteDimensional
      hseq hsublevel hτX hτY hτu_hi hτv_hi
      ⟨Lx, Ly, fun p hp dx ↦ hqx p (subset_closure hp) dx,
        fun p hp dy ↦ hqy p (subset_closure hp) dy, hτu, hτv⟩
  exact ⟨p_star, φ, hφ, hlim, hcrit p_star φ hφ hlim⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness (Section 5.1, Table 1) -/

/-- Concrete `JointModelParams` instance implementing the Section 5.1, Table 1 Concentric Rings
Phantom hyperparameters: `α₁ = (1/4) 1_{Ω'^c}`, `α₂ = 1`, `α₃ = 10⁻¹`, `β₁ = 3 × 10⁻⁵`,
`β₂ = 3 × 10³`. -/
noncomputable def concentricRings_jointModelParams
    (Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ'_sub : (Ω' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ sinoStrip)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) : JointModelParams where
  Ω := Ω
  hΩ_bdd := hΩ_bdd
  Ω' := Ω'
  hΩ'_sub := hΩ'_sub
  α₁ := fun y ↦ by
    classical
    exact if y ∈ (Ω' : Set (EuclideanSpace ℝ (Fin 2))) then 0 else (1 / 4 : ℝ)
  hα₁_nonneg := fun y ↦ by
    classical
    split_ifs <;> norm_num
  hα₁_meas := by
    classical
    exact Measurable.ite Ω'.isOpen.measurableSet measurable_const measurable_const
  hα₁_bdd := ⟨1 / 4, fun y ↦ by
    classical
    split_ifs <;> norm_num⟩
  α₂ := 1
  hα₂ := by norm_num
  α₃ := (10 : ℝ) ^ (-1 : ℤ)
  hα₃ := by positivity
  β₁ := 3 * (10 : ℝ) ^ (-5 : ℤ)
  hβ₁ := by positivity
  β₂ := 3 * (10 : ℝ) ^ (3 : ℤ)
  hβ₂ := by positivity
  b := b

/-- Non-degenerate intended-domain witness verifying simultaneously that for the Section 5.1,
Table 1 Concentric Rings Phantom parameters (`β₃ = 10¹⁰`, `β₂ = 3 × 10³`, `α₂ = 1`, `α₃ = 10⁻¹`,
`β₁ = 3 × 10⁻⁵`) with non-zero forward operator `R`, non-zero mollified gradient `grad_ρ`,
nonnegative smoothing kernel `K_σ`, non-zero sinogram gradient `grad_v`, and non-zero observed
sinogram data `b`:
1. the directional diffusion tensor `directionTensor (paperWeight₁ (10^10)) paperWeight₂` is `C¹`
   on `2 × 2` matrices and strictly elliptic (`c₁, c₂ ≥ 10⁻⁶ > 0`) for all `Σ ≥ 0`;
2. `discreteJointCompositeObj` packages the non-convex coupled objective
   `E_h(u, v) = F(u, v) + β₁ ‖u‖ + β₂ ‖A_{Ru} ∇_h v‖_{2,1}` with quadratic PSD structure tensor
   `discreteStructureTensor grad_ρ K_σ (R u)`, strictly positive initial data energy
   `obj.eval (0, 0) > 0`, and non-trivial coupling `obj.J (u₁, v₁) ≠ 0`. -/
theorem concentricRings_joint_domain_nonvacuous :
    let β₃ : ℝ := (10 : ℝ) ^ (10 : ℤ)
    ContDiff ℝ 1
      (fun M : Fin 2 → Fin 2 → ℝ ↦
        (fun i j ↦ directionTensor (paperWeight₁ β₃) paperWeight₂
          ((1 / 2 : ℝ) • (Matrix.of M + Matrix.transpose (Matrix.of M))) i j)) ∧
    (∀ Δ S : ℝ, 0 ≤ S → (10 : ℝ) ^ (-6 : ℤ) ≤ paperWeight₁ β₃ Δ S) ∧
    (∀ Δ S : ℝ, 0 ≤ S → (10 : ℝ) ^ (-6 : ℤ) ≤ paperWeight₂ Δ S) ∧
    ∃ (obj : CompositeObjective (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 2 → EuclideanSpace ℝ (Fin 2))),
      0 < obj.eval (0, 0) ∧
      ∃ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), obj.J p ≠ 0 := by
  intro β₃
  have hβ₃ : 0 ≤ β₃ := by dsimp [β₃]; positivity
  refine ⟨contDiff_one_directionTensor_paperWeights hβ₃,
    fun Δ S hS ↦ paperWeight₁_ge_pos hβ₃ hS,
    fun Δ S hS ↦ paperWeight₂_ge_pos hS Δ, ?_⟩
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let grad_v : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v _ ↦ v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun _ ↦ continuous_id }
  let K_σ : Fin 2 → Fin 2 → ℝ := fun j k ↦ if j = k then 1 else 0
  have hK_σ : ∀ j k, 0 ≤ K_σ j k := fun j k ↦ by dsimp [K_σ]; split_ifs <;> norm_num
  let w₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else (1 / 4 : ℝ)
  let mask : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hw₁ : ∀ j, 0 ≤ w₁ j := fun j ↦ by dsimp [w₁]; split_ifs <;> norm_num
  have hmask : ∀ j, 0 ≤ mask j := fun j ↦ by dsimp [mask]; split_ifs <;> norm_num
  let obj := discreteJointCompositeObj R grad_v K_σ hK_σ grad_v hw₁ hmask b
    (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-1 : ℤ))
    (by positivity : (0 : ℝ) ≤ 3 * (10 : ℝ) ^ (-5 : ℤ))
    (by positivity : (0 : ℝ) ≤ 3 * (10 : ℝ) ^ (3 : ℤ)) hβ₃
    (fun u ↦ ‖u‖) (convexOn_norm convex_univ) (fun _ ↦ norm_nonneg _)
  refine ⟨obj, ?_, (!₂[1, 0], !₂[1, 0]), ?_⟩
  · rw [CompositeObjective.eval_def]
    dsimp [obj, discreteJointCompositeObj, jointFidelity, discreteDtvSeminorm,
      discreteCouplingJ, mask, w₁, b, grad_v, matVec2CLM]
    have h0n : !₂[(0 : ℝ), 0] = 0 := by ext i; fin_cases i <;> rfl
    norm_num [Fin.sum_univ_two, h0n]
  · intro h0
    have h00 : (obj.J (!₂[1, 0], !₂[1, 0]) 0).ofLp 0 = 0 := by
      rw [h0]
      rfl
    have hT0 : discreteStructureTensor grad_v K_σ (R !₂[1, 0]) 0 =
        fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [discreteStructureTensor, K_σ, grad_v, R]
    dsimp [obj, discreteJointCompositeObj, discreteCouplingJ, paperSymmDirMat] at h00
    rw [hT0] at h00
    dsimp [grad_v, matVec2CLM] at h00
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) •
      ((Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) +
        (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0).transpose)
    change directionTensor (paperWeight₁ β₃) paperWeight₂ M₀ 0 0 * 1 +
      directionTensor (paperWeight₁ β₃) paperWeight₂ M₀ 0 1 * 0 = 0 at h00
    have htr : 0 ≤ symmTrace M₀ := by
      rw [symmTrace_def]
      dsimp [M₀]
      norm_num [Function.swap]
    have hsum1 : (symmEigenvec₁ M₀ 0) ^ 2 + (symmEigenvec₂ M₀ 0) ^ 2 = 1 := by
      have h := congrFun (congrFun (vecOuter_symmEigenvec_add M₀) 0) 0
      simpa [vecOuter_apply, Matrix.add_apply, Matrix.one_apply, sq] using h
    have hpos : (10 : ℝ) ^ (-6 : ℤ) ≤ directionTensor (paperWeight₁ β₃) paperWeight₂ M₀ 0 0 := by
      rw [directionTensor_def]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecOuter_apply, ← sq]
      have hw1 := paperWeight₁_ge_pos (Δ := symmCoherence M₀) hβ₃ htr
      have hw2 := paperWeight₂_ge_pos htr (symmCoherence M₀)
      have he1 : 0 ≤ (symmEigenvec₁ M₀ 0) ^ 2 := sq_nonneg _
      have he2 : 0 ≤ (symmEigenvec₂ M₀ 0) ^ 2 := sq_nonneg _
      calc (10 : ℝ) ^ (-6 : ℤ)
          = (10 : ℝ) ^ (-6 : ℤ) * ((symmEigenvec₁ M₀ 0) ^ 2 + (symmEigenvec₂ M₀ 0) ^ 2) := by
              rw [show (symmEigenvec₁ M₀ 0) ^ 2 + (symmEigenvec₂ M₀ 0) ^ 2 = 1 from hsum1, mul_one]
        _ = (10 : ℝ) ^ (-6 : ℤ) * (symmEigenvec₁ M₀ 0) ^ 2 +
              (10 : ℝ) ^ (-6 : ℤ) * (symmEigenvec₂ M₀ 0) ^ 2 := mul_add _ _ _
        _ ≤ paperWeight₁ β₃ (symmCoherence M₀) (symmTrace M₀) * (symmEigenvec₁ M₀ 0) ^ 2 +
              paperWeight₂ (symmCoherence M₀) (symmTrace M₀) * (symmEigenvec₂ M₀ 0) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hw1 he1) (mul_le_mul_of_nonneg_right hw2 he2)
    linarith [show (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ) by positivity]

end DiscretizedBridge

end Papers.arxiv_1804_09991
