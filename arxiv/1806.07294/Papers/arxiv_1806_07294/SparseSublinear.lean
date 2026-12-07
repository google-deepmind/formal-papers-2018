module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v2),
   https://arxiv.org/abs/1806.07294v2 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.MasterLyapunov

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real

/-!
# Sublinear Convergence of Sparse VR-TOS

Formalizes Theorem 2 (`index.tex:613–622`) and Appendix C.4 (`index.tex:1939–2008`) of
Pedregosa–Fatras–Casotto (`arXiv:1806.07294v2`), establishing `O(1 / √t)` convergence in
expectation of the Three-Operator Splitting residual `‖y_k - G_γ(y_k)‖` for Sparse VR-TOS
(Algorithm 2) under general convexity and smoothness without strong convexity.

## Main declarations

* `stepExpect_sparse_sublinear_lyapunov_weighted`: single-step expected Lyapunov decrease in the
  `D⁻¹`-weighted operator residual norm (`index.tex:1994–1995`).
* `stepExpect_sparse_sublinear_lyapunov`: single-step expected Lyapunov decrease in the Euclidean
  operator residual norm with exact denominator constant `5` (`index.tex:1996–1997`).
* `sparse_sublinear_convergence_at_step`: squared and expected-norm operator-residual convergence
  bounds at canonical step size `γ = 1 / (3 * Lf)` (Theorem 2, `index.tex:616–618, 2005`).
* `sparse_sublinear_convergence`: general-step-size (`0 < γ ≤ 1 / (3 * Lf)`) operator-residual
  convergence via effective smoothness `Leff = 1 / (3 * γ)` (`index.tex:614`).

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`):
Theorem 2 (`index.tex:613–622`) and Appendix C.4 (`index.tex:1939–2008`). See
`SparseSublinearExamples.lean` for the counterexample refuting the doubly-divided radical in
Theorem 2 (Eq. (9), `index.tex:616`) and a non-vacuous 2D witness.

## Formalization notes

* **Duplicate division by `L_f * q * (t + 1)` in Theorem 2 (`index.tex:616–618`)**:
  In Theorem 2 (`index.tex:618, 1944`), `C_0` is defined as
  `(5 * d_max * n / (L_f * q * (t + 1))) * ((2 * L_f * q / n) * ‖y_0 - y⋆‖² + H_0)`, which
  already incorporates division by `L_f * q * (t + 1)` matching the appendix derivation at
  `index.tex:2005`, whereas Eq. (9) (`index.tex:616`) divides `C_0` by `L_f * q * (t + 1)` a
  second time under the square root. `SparseSublinearExamples.lean` exhibits a concrete instance
  refuting the doubly-divided formula; `sparse_sublinear_convergence_at_step` proves both the
  squared bound `≤ C_0` and the repaired norm bound `≤ √C_0`.
* **Sign typo `(s - 1)` vs. `(1 - s)` in Appendix C.4 (`index.tex:1983–1984`)**: When
  substituting line 1979 (which bounds `-E[‖y_{t+1} - y_t‖²]`) into line 1951 (whose coefficient
  `c * (s - 1)` is negative for `s = 8 / 10`), lines 1983–1984 write `(s - 1)` instead of
  `(1 - s)` inside the `H_t` and `∇ξ_i` brackets. Coupling block firm nonexpansiveness of the
  stochastic update against both `x⋆` and the deterministic full-gradient proximal step `x̃_t` via
  a joint inner-product completion of squares establishes the exact one-step decrease
  `-(L_f * q / (5 * d_max * n)) * ‖y_t - G_γ(y_t)‖²` of lines 1994–1997 with the stated constant
  `5`.
* **Support restriction on initial memory (`index.tex:354, 613–622, 1325, 2182`)**: Algorithm 2
  and Theorem 2 state arbitrary `α_0 ∈ ℝ^{n×p}`, whereas the variance/Lyapunov analysis requires
  `P_{T_j} α_{j,0} = α_{j,0}` (`hα` / `hinit`, preserved along paths by
  `blockProj_vrtosSparseIter_mem_eq`). Off-support initial memory violates both the one-step
  Lyapunov decrease and both residual bounds of Theorem 2, as proved by
  `exists_counterexample_sparse_sublinear_lyapunov_unrestricted_mem` and
  `exists_counterexample_sparse_sublinear_unrestricted_mem` in `SparseSublinearExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

section SparseSublinear

variable {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
private lemma sublinear_joint_sq_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d w u e : E) (γ : ℝ) :
    (1 / 10 : ℝ) * ‖d - w‖ ^ 2 - ‖d‖ ^ 2 - 2 * γ * ⟪d, u⟫_ℝ -
        (2 / 9 : ℝ) * (‖w‖ ^ 2 + γ * ⟪w, e⟫_ℝ) ≤
      (10 / 9 : ℝ) * γ ^ 2 * ‖u‖ ^ 2 + (1 / 9 : ℝ) * γ ^ 2 * ‖u - e‖ ^ 2 := by
  have hsmul_sq (r : ℝ) (v : E) : ‖r • v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hA : 0 ≤ ‖(d + (10 / 9 * γ) • u) + (1 / 9 : ℝ) • w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hsmul_sq, hsmul_sq, mul_pow] at hA
  have hB : 0 ≤ ‖w - γ • (u - e)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_right, hsmul_sq,
    real_inner_comm u w] at hB
  have hdw : ‖d - w‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪d, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real d w
  linarith only [hA, hB, hdw]

omit [Nonempty ι] [Fintype β] [DecidableEq β] in
private lemma scaledProx_g_eq_of_tosMap_fix
    {D : Matrix ι ι ℝ} {γ : ℝ} {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g h : EuclideanSpace ℝ ι → EReal} {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap D γ df g h yStar = yStar) :
    scaledProx D⁻¹ γ h yStar = scaledProx D⁻¹ γ g
      ((2 : ℝ) • scaledProx D⁻¹ γ h yStar - yStar -
        γ • D.toEuclideanLin (df (scaledProx D⁻¹ γ h yStar))) := by
  have htos : yStar - scaledProx D⁻¹ γ h yStar + scaledProx D⁻¹ γ g
      ((2 : ℝ) • scaledProx D⁻¹ γ h yStar - yStar -
        γ • D.toEuclideanLin (df (scaledProx D⁻¹ γ h yStar))) = yStar := by
    simpa only [tosMap_def] using hyStar
  have hsub := eq_sub_of_add_eq' htos
  rw [sub_sub_cancel] at hsub
  exact hsub.symm

omit [Nonempty ι] [Fintype β] in
private lemma sublinear_pointwise_step_bound {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hg : IsProperConvexLSC g)
    (hg_sep : IsBlockSeparableSubdiff blockOf g) {γ : ℝ} (hγ : 0 < γ)
    {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    (draw : Fin n × Finset (Fin n)) :
    let D := reweightMatrix blockOf T
    let z := scaledProx D⁻¹ γ h y
    let xStar := scaledProx D⁻¹ γ h yStar
    let P := (blockProj blockOf (T draw.1)).toEuclideanLin
    let u := vrtosGradEst blockOf T dψ dω z α draw.1 -
      (blockProj blockOf (T draw.1) * D).toEuclideanLin (smoothGrad dψ dω xStar)
    let diffD := (blockProj blockOf (T draw.1) * D).toEuclideanLin
      (smoothGrad dψ dω z - smoothGrad dψ dω xStar)
    ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2 ≤
      ‖y - yStar‖ ^ 2 -
        (1 / 10 : ℝ) * ‖P (y - tosMap D γ (smoothGrad dψ dω) g h y)‖ ^ 2 +
        (10 / 9 : ℝ) * γ ^ 2 * ‖u‖ ^ 2 +
        (1 / 9 : ℝ) * γ ^ 2 * ‖diffD‖ ^ 2 -
        2 * γ * ⟪z - xStar, u⟫_ℝ -
        2 * (⟪z - xStar, P (y - yStar)⟫_ℝ - ‖P (z - xStar)‖ ^ 2) := by
  intro D z xStar P u diffD
  let i := draw.1
  let v := vrtosGradEst blockOf T dψ dω z α i
  let x := scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • v)
  let xTilde := scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • D.toEuclideanLin (smoothGrad dψ dω z))
  let d := P (x - z)
  let w := P (x - xTilde)
  let e := v - (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω z)
  have hPsymm (a b : EuclideanSpace ℝ ι) : ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf (T i)).eq]
  have hPidem (a : EuclideanSpace ℝ ι) : P (P a) = P a := by
    simp only [P, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self]
  have hv_proj : P v = v := blockProj_vrtosGradEst_eq blockOf T dψ dω z α i (hα i) (hcov.1 i z)
  have hPiD (qVec : EuclideanSpace ℝ ι) :
      P (D.toEuclideanLin qVec) = (blockProj blockOf (T i) * D).toEuclideanLin qVec := by
    rw [Matrix.mul_toEuclideanLin_apply]
  have hu_proj : P u = u := by
    simp only [P, u, v, i, map_sub, hv_proj, ← Matrix.mul_toEuclideanLin_apply,
      ← Matrix.mul_assoc, blockProj_mul_self]
  have hxStar_eq : xStar = scaledProx D⁻¹ γ g ((2 : ℝ) • xStar - yStar -
      γ • D.toEuclideanLin (smoothGrad dψ dω xStar)) := scaledProx_g_eq_of_tosMap_fix hyStar
  have hbf_star : ‖P (x - xStar)‖ ^ 2 ≤
      ⟪P (x - xStar), (2 : ℝ) • P (z - xStar) - P (y - yStar) - γ • u⟫_ℝ := by
    have hbf := norm_blockProj_scaledProx_sub_sq_le_inner blockOf hcov.2 hγ hg hg_sep (T i)
      ((2 : ℝ) • z - y - γ • v)
      ((2 : ℝ) • xStar - yStar - γ • D.toEuclideanLin (smoothGrad dψ dω xStar))
    dsimp only at hbf
    rw [show scaledProx (reweightMatrix blockOf T)⁻¹ γ g ((2 : ℝ) • z - y - γ • v) = x from rfl,
      ← hxStar_eq] at hbf
    refine hbf.trans_eq ?_; congr 1
    rw [show ((2 : ℝ) • z - y - γ • v) -
        ((2 : ℝ) • xStar - yStar - γ • D.toEuclideanLin (smoothGrad dψ dω xStar)) =
      (2 : ℝ) • (z - xStar) - (y - yStar) -
        γ • (v - D.toEuclideanLin (smoothGrad dψ dω xStar)) by simp only [smul_sub]; abel]
    simp only [P, u, v, i, map_sub, map_smul, hv_proj, hPiD]
  have hbf_tilde : ‖w‖ ^ 2 + γ * ⟪w, e⟫_ℝ ≤ 0 := by
    have hbf := norm_blockProj_scaledProx_sub_sq_le_inner blockOf hcov.2 hγ hg hg_sep (T i)
      ((2 : ℝ) • z - y - γ • v)
      ((2 : ℝ) • z - y - γ • D.toEuclideanLin (smoothGrad dψ dω z))
    dsimp only at hbf
    have harg : P (((2 : ℝ) • z - y - γ • v) -
        ((2 : ℝ) • z - y - γ • D.toEuclideanLin (smoothGrad dψ dω z))) = -(γ • e) := by
      rw [show ((2 : ℝ) • z - y - γ • v) -
          ((2 : ℝ) • z - y - γ • D.toEuclideanLin (smoothGrad dψ dω z)) =
        -(γ • (v - D.toEuclideanLin (smoothGrad dψ dω z))) by simp only [smul_sub]; abel]
      simp only [P, e, i, map_neg, map_smul, map_sub, hv_proj, hPiD]
    change ‖w‖ ^ 2 ≤ ⟪w, P (((2 : ℝ) • z - y - γ • v) -
      ((2 : ℝ) • z - y - γ • D.toEuclideanLin (smoothGrad dψ dω z)))⟫_ℝ at hbf
    rw [harg, inner_neg_right, real_inner_smul_right] at hbf; linarith only [hbf]
  have hg_fne : ⟪x - xStar, P (y - yStar)⟫_ℝ ≤
      2 * ⟪P (x - xStar), P (z - xStar)⟫_ℝ - ‖P (x - xStar)‖ ^ 2 - γ * ⟪P (x - xStar), u⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      hPsymm (x - xStar) (P (y - yStar)), hPidem (y - yStar)] at hbf_star
    linarith only [hbf_star]
  have hsplit_inner : ⟪d, y - yStar⟫_ℝ =
      ⟪x - xStar, P (y - yStar)⟫_ℝ - ⟪z - xStar, P (y - yStar)⟫_ℝ := by
    rw [show d = P ((x - xStar) - (z - xStar)) by dsimp only [d]; congr 1; abel,
      map_sub, inner_sub_left, hPsymm, hPsymm]
  have hsq_d : ‖d‖ ^ 2 =
      ‖P (x - xStar)‖ ^ 2 - 2 * ⟪P (x - xStar), P (z - xStar)⟫_ℝ + ‖P (z - xStar)‖ ^ 2 := by
    rw [show d = P (x - xStar) - P (z - xStar) by dsimp only [d]; rw [← map_sub]; congr 1; abel,
      norm_sub_sq_real]
  have hgrad_split : ⟪P (x - xStar), u⟫_ℝ = ⟪d, u⟫_ℝ + ⟪z - xStar, u⟫_ℝ := by
    rw [show P (x - xStar) = d + P (z - xStar) by dsimp only [d]; rw [← map_add]; congr 1; abel,
      inner_add_left, hPsymm (z - xStar) u, hu_proj]
  rw [hgrad_split, mul_add] at hg_fne
  have hstep_sq : ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2 ≤
      ‖y - yStar‖ ^ 2 - ‖d‖ ^ 2 - 2 * γ * ⟪d, u⟫_ℝ - 2 * γ * ⟪z - xStar, u⟫_ℝ -
        2 * (⟪z - xStar, P (y - yStar)⟫_ℝ - ‖P (z - xStar)‖ ^ 2) := by
    have hstep_sub : (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar =
        (y - yStar) + d := by rw [vrtosSparseStep_def]; dsimp only [d, P, x, v, z, D, i]; abel
    rw [hstep_sub, norm_add_sq_real, real_inner_comm d (y - yStar)]
    linarith only [hg_fne, hsplit_inner, hsq_d]
  have hdw_norm : ‖d - w‖ ^ 2 = ‖P (y - tosMap D γ (smoothGrad dψ dω) g h y)‖ ^ 2 := by
    have htos_sub : y - tosMap D γ (smoothGrad dψ dω) g h y = z - xTilde := by
      rw [tosMap_def]; dsimp only [z, xTilde, D]; abel
    rw [htos_sub, show d - w = -P (z - xTilde) by
      dsimp only [d, w]; rw [← map_sub, ← map_neg]; congr 1; abel, norm_neg]
  have hue_eq : u - e = diffD := by dsimp only [u, e, diffD, v, i]; rw [map_sub]; abel
  have hjoint := sublinear_joint_sq_bound d w u e γ
  rw [hdw_norm, hue_eq] at hjoint
  linarith only [hstep_sq, hjoint, hbf_tilde]

omit [Nonempty ι] [Fintype β] in
private lemma stepExpect_reweight_smoothGrad_sub_sq_le {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hcov : IsBlockSupportCover blockOf dψ T) (z xStar : EuclideanSpace ℝ ι) :
    let D := reweightMatrix blockOf T
    stepExpect law.prob (fun draw ↦
        ‖(blockProj blockOf (T draw.1) * D).toEuclideanLin
          (smoothGrad dψ dω z - smoothGrad dψ dω xStar)‖ ^ 2) ≤
      4 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i z -
        auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) := by
  intro D
  let gd := smoothGrad dψ dω z - smoothGrad dψ dω xStar
  let ξ (i : Fin n) :=
    auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar
  let a (i : Fin n) := (blockProj blockOf (T i) * D).toEuclideanLin gd
  rw [stepExpect_fst_eq_avg law (fun i ↦ ‖a i‖ ^ 2)]
  have hξ_proj (i : Fin n) : (blockProj blockOf (T i)).toEuclideanLin (ξ i) = ξ i := by
    simp only [ξ, auxSmoothCompGrad_def, map_sub, map_add, hcov.1 i z, hcov.1 i xStar,
      ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc, blockProj_mul_self]
  have hQA : ((n : ℝ)⁻¹ • ∑ i : Fin n, blockProj blockOf (T i)) * D = 1 := by
    rw [show D = reweightMatrix blockOf T from rfl,
      avg_blockProj_eq_reweightMatrix_inv blockOf hcov.2]
    exact Matrix.nonsing_inv_mul _ (posDef_reweightMatrix blockOf hcov.2).det_pos.ne'.isUnit
  have hmean : (n : ℝ)⁻¹ • ∑ i : Fin n, ξ i = gd := by
    simp only [ξ, gd, Finset.sum_sub_distrib, smul_sub,
      avg_auxSmoothCompGrad_eq_smoothGrad blockOf hcov.2]
  have hvar := uniform_generalized_variance_decomposition
    (fun i ↦ isSymm_blockProj blockOf (T i)) (fun i ↦ blockProj_mul_self blockOf (T i))
    hξ_proj (posDef_reweightMatrix blockOf hcov.2).posSemidef hQA
  dsimp only at hvar; rw [hmean] at hvar
  have hpt (i : Fin n) : ‖a i‖ ^ 2 ≤ 2 * ‖ξ i‖ ^ 2 + 2 * ‖ξ i - a i‖ ^ 2 := by
    have h0 : 0 ≤ ‖ξ i + (ξ i - a i)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h0
    have h1 : ‖a i‖ ^ 2 = ‖ξ i - (ξ i - a i)‖ ^ 2 := by congr 1; abel
    rw [h1, norm_sub_sq_real]; linarith only [h0]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hnn : 0 ≤ Matrix.weightedNorm D gd ^ 2 := sq_nonneg _
  linarith only [hsum, hvar, hnn]

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
private lemma sublinear_lyapunov_scalar_combine
    {Lf q rn ySq Rw Ht S Bf Edist : ℝ}
    (hLf : 0 < Lf) (hq : 0 < q) (hrn : 0 < rn)
    (hHt : 0 ≤ Ht) (hS : 0 ≤ S) (hBf : 0 ≤ Bf)
    (hdist : Edist ≤ ySq - (1 / 10 : ℝ) * Rw +
      (10 / 9 : ℝ) * (1 / (3 * Lf)) ^ 2 * ((9 / 5 : ℝ) * 2 * Lf * Ht + (9 / 4 : ℝ) * S) +
      (1 / 9 : ℝ) * (1 / (3 * Lf)) ^ 2 * (4 * S) -
      2 * (1 / (3 * Lf)) * (Bf + (1 / (2 * Lf)) * S)) :
    (2 * Lf * q / rn) * Edist + ((q / rn) * Bf + (1 - q / rn) * Ht) ≤
      ((2 * Lf * q / rn) * ySq + Ht) - (Lf * q / (5 * rn)) * Rw := by
  let c := 2 * Lf * q / rn; let γ := 1 / (3 * Lf)
  have hc_nn : 0 ≤ c := by positivity
  have hc_dist := mul_le_mul_of_nonneg_left hdist hc_nn
  have hqn_pos : 0 < q / rn := div_pos hq hrn
  have hcoef_res : c * (1 / 10 : ℝ) = Lf * q / (5 * rn) := by
    dsimp only [c]; field_simp [hrn.ne']; ring
  have hcoef_H : c * ((10 / 9 : ℝ) * γ ^ 2 * ((9 / 5 : ℝ) * 2 * Lf)) - q / rn =
      -(1 / 9 : ℝ) * (q / rn) := by dsimp only [c, γ]; field_simp [hrn.ne', hLf.ne']; ring
  have hcoef_S : c * ((10 / 9 : ℝ) * γ ^ 2 * (9 / 4 : ℝ) + (1 / 9 : ℝ) * γ ^ 2 * 4 -
      2 * γ * (1 / (2 * Lf))) = -(c / (162 * Lf ^ 2)) := by
    dsimp only [γ]; field_simp [hLf.ne']; ring
  have hcoef_B : -(c * (2 * γ)) + q / rn = -(1 / 3 : ℝ) * (q / rn) := by
    dsimp only [c, γ]; field_simp [hrn.ne', hLf.ne']; ring
  have hdrop_H : (-(1 / 9 : ℝ) * (q / rn)) * Ht ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hqn_pos]) hHt
  have hdrop_S : (-(c / (162 * Lf ^ 2))) * S ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hS
  have hdrop_B : (-(1 / 3 : ℝ) * (q / rn)) * Bf ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hqn_pos]) hBf
  have hcomb : c * (ySq - (1 / 10 : ℝ) * Rw +
        (10 / 9 : ℝ) * γ ^ 2 * ((9 / 5 : ℝ) * 2 * Lf * Ht + (9 / 4 : ℝ) * S) +
        (1 / 9 : ℝ) * γ ^ 2 * (4 * S) - 2 * γ * (Bf + (1 / (2 * Lf)) * S)) +
      ((q / rn) * Bf + (1 - q / rn) * Ht) =
    (c * ySq + Ht) - (c * (1 / 10 : ℝ)) * Rw +
      (c * ((10 / 9 : ℝ) * γ ^ 2 * ((9 / 5 : ℝ) * 2 * Lf)) - q / rn) * Ht +
      (c * ((10 / 9 : ℝ) * γ ^ 2 * (9 / 4 : ℝ) + (1 / 9 : ℝ) * γ ^ 2 * 4 -
        2 * γ * (1 / (2 * Lf)))) * S + (-(c * (2 * γ)) + q / rn) * Bf := by ring
  rw [hcoef_res, hcoef_H, hcoef_S, hcoef_B] at hcomb
  linarith only [hc_dist, hcomb, hdrop_H, hdrop_S, hdrop_B]

/-- **One-step expected Lyapunov decrease in the `D⁻¹`-weighted residual norm.** At canonical step
size `γ = 1 / (3 * Lf)` and weight `c = 2 * Lf * q / n`, `lyapunovVal` decreases in conditional
expectation by at least `(Lf * q / (5 * n)) * ‖y - G_γ(y)‖_{D⁻¹}^2`. -/
theorem stepExpect_sparse_sublinear_lyapunov_weighted {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (hq : 0 < q) (blockOf : ι → β) (T : Fin n → Finset β)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω : ℝ} (hLf_pos : 0 < Lψ + maxReweight T * Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) (1 / (3 * (Lψ + maxReweight T * Lω)))
      (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i) {m : Fin n → ℝ}
    (hm : ∀ i : Fin n,
      ‖α i - dψ i (scaledProx (reweightMatrix blockOf T)⁻¹
        (1 / (3 * (Lψ + maxReweight T * Lω))) h yStar)‖ ^ 2 ≤
        2 * (Lψ + maxReweight T * Lω) * m i) :
    let D := reweightMatrix blockOf T; let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf); let c := 2 * Lf * q / (n : ℝ)
    let z := scaledProx D⁻¹ γ h y; let xStar := scaledProx D⁻¹ γ h yStar
    stepExpect law.prob (fun draw ↦
        lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
          (memLyapunovStep ψ ω z xStar draw.2 m)) ≤
      lyapunovVal c y yStar m -
        (Lf * q / (5 * (n : ℝ))) *
          Matrix.weightedNorm D⁻¹ (y - tosMap D γ (smoothGrad dψ dω) g h y) ^ 2 := by
  intro D Lf γ c z xStar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hγ_pos : 0 < γ := div_pos zero_lt_one (by positivity)
  have hm_nn (i : Fin n) : 0 ≤ m i :=
    (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * Lf)).1 ((sq_nonneg _).trans (hm i))
  have hexp := stepExpect_mono law.prob_nonneg (sublinear_pointwise_step_bound blockOf T dψ dω g h
    hcov hg hg_sep hγ_pos (y := y) hyStar hα)
  rw [stepExpect_sub, stepExpect_sub, stepExpect_add, stepExpect_add, stepExpect_sub,
    stepExpect_const_mul, stepExpect_const_mul, stepExpect_const_mul, stepExpect_const_mul,
    stepExpect_const_mul, stepExpect_sub] at hexp
  have hconst : stepExpect law.prob (fun _ ↦ ‖y - yStar‖ ^ 2) = ‖y - yStar‖ ^ 2 := by
    rw [stepExpect_def, ← Finset.sum_mul, law.sum_prob_eq_one, one_mul]
  have hres : stepExpect law.prob (fun draw ↦
        ‖(blockProj blockOf (T draw.1)).toEuclideanLin
          (y - tosMap D γ (smoothGrad dψ dω) g h y)‖ ^ 2) =
      Matrix.weightedNorm D⁻¹ (y - tosMap D γ (smoothGrad dψ dω) g h y) ^ 2 :=
    avg_blockProj_norm_sq_eq_weightedNorm law blockOf hcov.2 _
  have hh_fne : 0 ≤ stepExpect law.prob (fun draw ↦
        ⟪z - xStar, (blockProj blockOf (T draw.1)).toEuclideanLin (y - yStar)⟫_ℝ) -
      stepExpect law.prob (fun draw ↦
        ‖(blockProj blockOf (T draw.1)).toEuclideanLin (z - xStar)‖ ^ 2) := by
    have hPsymm (i : Fin n) :
        ⟪z - xStar, (blockProj blockOf (T i)).toEuclideanLin (y - yStar)⟫_ℝ =
          ⟪(blockProj blockOf (T i)).toEuclideanLin (z - xStar), y - yStar⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf (T i)).eq]
    simp_rw [hPsymm]
    have hDinv_symm : D⁻¹ = D⁻¹.transpose := by
      dsimp only [D]; rw [reweightMatrix_inv blockOf hcov.2, Matrix.diagonal_transpose]
    rw [stepExpect_fst_eq_avg law (fun i ↦
        ⟪(blockProj blockOf (T i)).toEuclideanLin (z - xStar), y - yStar⟫_ℝ),
      ← sum_inner, ← real_inner_smul_left,
      show (n : ℝ)⁻¹ • ∑ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (z - xStar) =
        D⁻¹.toEuclideanLin (z - xStar) by
        have hL := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin (z - xStar))
          (avg_blockProj_eq_reweightMatrix_inv blockOf hcov.2)
        simpa only [D, Matrix.toEuclideanLin, map_smul, map_sum, LinearMap.smul_apply,
          LinearMap.sum_apply, LinearEquiv.coe_coe] using hL,
      hDinv_symm, ← Matrix.inner_toEuclideanLin_eq_inner_transpose,
      avg_blockProj_norm_sq_eq_weightedNorm law blockOf hcov.2 (z - xStar)]
    exact sub_nonneg.2 (by
      dsimp only [z, xStar]; rw [scaledProx_def, scaledProx_def]
      exact weightedNorm_inv_sub_variableMetricProx_sq_le_inner
        (posDef_reweightMatrix blockOf hcov.2) hγ_pos hh.1 hh.2.1 hh.2.2 y yStar)
  have havg_u : stepExpect law.prob (fun draw ↦
        ⟪z - xStar, vrtosGradEst blockOf T dψ dω z α draw.1 -
          (blockProj blockOf (T draw.1) * D).toEuclideanLin (smoothGrad dψ dω xStar)⟫_ℝ) =
      ⟪smoothGrad dψ dω z - smoothGrad dψ dω xStar, z - xStar⟫_ℝ := by
    have hmul : ((n : ℝ)⁻¹ • ∑ i : Fin n, blockProj blockOf (T i)) * D = 1 := by
      rw [show D = reweightMatrix blockOf T from rfl,
        avg_blockProj_eq_reweightMatrix_inv blockOf hcov.2]
      exact Matrix.nonsing_inv_mul _ (posDef_reweightMatrix blockOf hcov.2).det_pos.ne'.isUnit
    have hPiD_avg : (n : ℝ)⁻¹ • ∑ i : Fin n,
        (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω xStar) =
        smoothGrad dψ dω xStar := by
      simpa only [smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, LinearMap.smul_apply,
        LinearMap.sum_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearEquiv.coe_coe,
        LinearMap.id_apply] using congrArg
        (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin (smoothGrad dψ dω xStar)) hmul
    rw [stepExpect_fst_eq_avg law (fun i ↦ ⟪z - xStar, vrtosGradEst blockOf T dψ dω z α i -
        (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω xStar)⟫_ℝ),
      ← inner_sum, ← real_inner_smul_right, Finset.sum_sub_distrib, smul_sub,
      avg_vrtosGradEst_eq blockOf hcov.2 dψ dω z α, hPiD_avg, real_inner_comm]
  let S := (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖auxSmoothCompGrad blockOf T dψ dω i z - auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2
  let Bf := bregmanDivergence (smoothObj ψ ω) z xStar
  have hS_nn : 0 ≤ S :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hBf_nn : 0 ≤ Bf := by
    have hsc := strongConvexOn_smoothObj law.n_pos
      (fun i ↦ strongConvexOn_zero.2 (hψ_conv i)) (strongConvexOn_zero.2 hω_conv)
    rw [add_zero, strongConvexOn_zero] at hsc
    exact (convexOn_univ_iff_bregmanDivergence_nonneg
      (fun w ↦ ((hasLipschitzGrad_smoothObj law.n_pos hψ_smooth hω_smooth).hasFDerivAt
        w).differentiableAt)).1 hsc z xStar
  have hHt_nn : 0 ≤ lyapunovH m := lyapunovH_nonneg hm_nn
  have hsc_simp : Bf + (1 / (2 * Lf)) * S ≤
      ⟪smoothGrad dψ dω z - smoothGrad dψ dω xStar, z - xStar⟫_ℝ := by
    have hsc_in := inner_smoothGrad_sub_ge_auxSmoothCompGrad law.n_pos blockOf hcov hω_sep
      le_rfl le_rfl (fun i ↦ strongConvexOn_zero.2 (hψ_conv i)) (strongConvexOn_zero.2 hω_conv)
      hψ_smooth hω_smooth hLf_pos z xStar
    dsimp only at hsc_in
    have halg (bVal sumVal zVal dM : ℝ) :
        ((Lf - (0 + 0)) / Lf) * bVal + (1 / (2 * (n : ℝ) * Lf)) * sumVal +
          ((0 + 0) / (2 * dM)) * zVal = bVal + (1 / (2 * Lf)) * ((n : ℝ)⁻¹ * sumVal) := by
      rw [add_zero, sub_zero, div_self hLf_pos.ne', one_mul, zero_div, zero_mul, add_zero]
      field_simp [hn_pos.ne', hLf_pos.ne']
    rwa [halg] at hsc_in
  have hvar_u : stepExpect law.prob (fun draw ↦
        ‖vrtosGradEst blockOf T dψ dω z α draw.1 -
          (blockProj blockOf (T draw.1) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2) ≤
      (9 / 5 : ℝ) * 2 * Lf * lyapunovH m + (9 / 4 : ℝ) * S := by
    have hv := stepExpect_norm_vrtosGradEst_sub_le law blockOf dω hcov (z := z) hα hm
      (by norm_num : (0 : ℝ) < 5 / 4)
    have hgd_nn : 0 ≤ (5 / 4 : ℝ) * ‖smoothGrad dψ dω z - smoothGrad dψ dω xStar‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    rw [show (1 + (5 / 4 : ℝ)⁻¹) = (9 / 5 : ℝ) by norm_num,
      show (1 + (5 / 4 : ℝ)) = (9 / 4 : ℝ) by norm_num] at hv
    dsimp only [D, S] at hv ⊢; linarith only [hv, hgd_nn]
  have hvar_diff : stepExpect law.prob (fun draw ↦
        ‖(blockProj blockOf (T draw.1) * D).toEuclideanLin
          (smoothGrad dψ dω z - smoothGrad dψ dω xStar)‖ ^ 2) ≤ 4 * S :=
    stepExpect_reweight_smoothGrad_sub_sq_le law blockOf T dψ dω hcov z xStar
  rw [hconst, hres, havg_u] at hexp
  have hdist_le : stepExpect law.prob (fun draw ↦
        ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) ≤
      ‖y - yStar‖ ^ 2 -
        (1 / 10 : ℝ) * Matrix.weightedNorm D⁻¹ (y - tosMap D γ (smoothGrad dψ dω) g h y) ^ 2 +
        (10 / 9 : ℝ) * γ ^ 2 * ((9 / 5 : ℝ) * 2 * Lf * lyapunovH m + (9 / 4 : ℝ) * S) +
        (1 / 9 : ℝ) * γ ^ 2 * (4 * S) - 2 * γ * (Bf + (1 / (2 * Lf)) * S) := by
    have h1 := mul_le_mul_of_nonneg_left hvar_u (by positivity : 0 ≤ (10 / 9 : ℝ) * γ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hvar_diff (by positivity : 0 ≤ (1 / 9 : ℝ) * γ ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hsc_simp (by positivity : 0 ≤ 2 * γ)
    linarith only [hexp, hh_fne, h1, h2, h3]
  have hH_step := stepExpect_lyapunovH_memLyapunovStep_bregman law z xStar
    (fun j ↦ ((hψ_smooth j).hasFDerivAt xStar).differentiableAt)
    (hω_smooth.hasFDerivAt xStar).differentiableAt m
  simp_rw [lyapunovVal_def]; rw [stepExpect_add, stepExpect_const_mul, hH_step]
  exact sublinear_lyapunov_scalar_combine hLf_pos hq hn_pos hHt_nn hS_nn hBf_nn hdist_le

/-- **One-step expected Lyapunov decrease in the Euclidean residual norm.** Deduces the Euclidean
operator-residual decrease `(Lf * q / (5 * dMax * n)) * ‖y - G_γ(y)‖^2` from
`stepExpect_sparse_sublinear_lyapunov_weighted`. -/
theorem stepExpect_sparse_sublinear_lyapunov {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (hq : 0 < q) (blockOf : ι → β) (T : Fin n → Finset β)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω : ℝ} (hLf_pos : 0 < Lψ + maxReweight T * Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) (1 / (3 * (Lψ + maxReweight T * Lω)))
      (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i) {m : Fin n → ℝ}
    (hm : ∀ i : Fin n,
      ‖α i - dψ i (scaledProx (reweightMatrix blockOf T)⁻¹
        (1 / (3 * (Lψ + maxReweight T * Lω))) h yStar)‖ ^ 2 ≤
        2 * (Lψ + maxReweight T * Lω) * m i) :
    let D := reweightMatrix blockOf T; let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf); let dMax := maxReweight T; let c := 2 * Lf * q / (n : ℝ)
    let z := scaledProx D⁻¹ γ h y; let xStar := scaledProx D⁻¹ γ h yStar
    stepExpect law.prob (fun draw ↦
        lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
          (memLyapunovStep ψ ω z xStar draw.2 m)) ≤
      lyapunovVal c y yStar m -
        (Lf * q / (5 * dMax * (n : ℝ))) *
          ‖y - tosMap D γ (smoothGrad dψ dω) g h y‖ ^ 2 := by
  intro D Lf γ dMax c z xStar
  have hw := stepExpect_sparse_sublinear_lyapunov_weighted law hq blockOf T ψ ω dψ dω g h
    hcov hω_sep hg hh hg_sep hψ_conv hω_conv hLf_pos hψ_smooth hω_smooth (y := y) hyStar hα hm
  dsimp only at hw
  have hdMax_pos : 0 < dMax := zero_lt_one.trans_le (one_le_maxReweight hcov.2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  let R := y - tosMap D γ (smoothGrad dψ dω) g h y
  have hb_low : dMax⁻¹ * ‖R‖ ^ 2 ≤ Matrix.weightedNorm D⁻¹ R ^ 2 := by
    dsimp only [D, dMax]; rw [reweightMatrix_inv blockOf hcov.2]
    exact (weightedNorm_diagonal_sq_bounds
      (d := fun c₀ ↦ (blockInvFreq T (blockOf c₀))⁻¹) (dMin := (maxReweight T)⁻¹) (dMax := 1)
      (inv_pos.2 hdMax_pos).le
      (fun c₀ ↦ inv_anti₀ (blockInvFreq_pos hcov.2 _) (blockInvFreq_le_maxReweight T _))
      (fun c₀ ↦ inv_le_one_of_one_le₀ (one_le_blockInvFreq hcov.2 _)) R).1
  have hmul := mul_le_mul_of_nonneg_left hb_low (by positivity : 0 ≤ Lf * q / (5 * (n : ℝ)))
  have hcoef : Lf * q / (5 * (n : ℝ)) * dMax⁻¹ = Lf * q / (5 * dMax * (n : ℝ)) := by
    field_simp [hn_pos.ne', hdMax_pos.ne']
  rw [← mul_assoc, hcoef] at hmul
  exact hw.trans (sub_le_sub_left hmul _)

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
private lemma sq_pathExpect_le {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (k : ℕ)
    (φ : (Fin k → Fin n × Finset (Fin n)) → ℝ) :
    pathExpect law.prob k φ ^ 2 ≤ pathExpect law.prob k (fun ωPath ↦ φ ωPath ^ 2) := by
  let μ := pathExpect law.prob k φ
  have hnn : 0 ≤ ∑ ωPath : Fin k → Fin n × Finset (Fin n),
      pathProb law.prob k ωPath * (φ ωPath - μ) ^ 2 :=
    Finset.sum_nonneg fun ωPath _ ↦
      mul_nonneg (pathProb_nonneg law.prob_nonneg k ωPath) (sq_nonneg _)
  have hexp : (∑ ωPath : Fin k → Fin n × Finset (Fin n),
        pathProb law.prob k ωPath * (φ ωPath - μ) ^ 2) =
      pathExpect law.prob k (fun ωPath ↦ φ ωPath ^ 2) - μ ^ 2 := by
    have hterm (ωPath : Fin k → Fin n × Finset (Fin n)) :
        pathProb law.prob k ωPath * (φ ωPath - μ) ^ 2 =
          pathProb law.prob k ωPath * φ ωPath ^ 2 -
            2 * μ * (pathProb law.prob k ωPath * φ ωPath) +
            μ ^ 2 * pathProb law.prob k ωPath := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← pathExpect_def, sum_pathProb_eq_one law.sum_prob_eq_one k]
    dsimp only [μ]; ring
  linarith only [hnn, hexp]

/-- **Sublinear `O(1 / √t)` operator-residual convergence of Sparse VR-TOS at canonical step size
`γ = 1 / (3 * Lf)`.** Establishes both the squared expected operator-residual bound `≤ C_0(t)` and
the expected-norm operator-residual bound `≤ √(C_0(t))` over `k ∈ {0, ..., t}`. -/
theorem sparse_sublinear_convergence_at_step {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (hq : 0 < q) (blockOf : ι → β) (T : Fin n → Finset β)
    (ψ : Fin n → EuclideanSpace ℝ ι → ℝ) (ω : EuclideanSpace ℝ ι → ℝ)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω : ℝ} (hLf_pos : 0 < Lψ + maxReweight T * Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω) {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) (1 / (3 * (Lψ + maxReweight T * Lω)))
      (smoothGrad dψ dω) g h yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (hinit : ∀ j : Fin n, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) :
    let D := reweightMatrix blockOf T; let Lf := Lψ + maxReweight T * Lω
    let γ := 1 / (3 * Lf); let dMax := maxReweight T; let c := 2 * Lf * q / (n : ℝ)
    let xStar := scaledProx D⁻¹ γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    let C0 (t : ℕ) := (5 * dMax * (n : ℝ) / (Lf * q * ((t : ℝ) + 1))) * V0
    ∀ t : ℕ,
      (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩ (fun k ↦
        pathExpect law.prob k (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
            tosMap D γ (smoothGrad dψ dω) g h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2)) ≤ C0 t ∧
      (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩ (fun k ↦
        pathExpect law.prob k (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
            tosMap D γ (smoothGrad dψ dω) g h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖)) ≤ Real.sqrt (C0 t) := by
  intro D Lf γ dMax c xStar m0 V0 C0 t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hdMax_ge : 1 ≤ dMax := one_le_maxReweight hcov.2
  have hdMax_pos : 0 < dMax := zero_lt_one.trans_le hdMax_ge
  have hc_pos : 0 < c := div_pos (by positivity) hn_pos
  let a := Lf * q / (5 * dMax * (n : ℝ))
  have ha_pos : 0 < a := div_pos (by positivity) (by positivity)
  let V (k : ℕ) : ℝ := pathExpect law.prob k (fun ωPath ↦
    lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
      (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath))
  let resNorm (k : ℕ) (ωPath : Fin k → Fin n × Finset (Fin n)) : ℝ :=
    ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
      tosMap D γ (smoothGrad dψ dω) g h (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖
  have hLψ_le : Lψ ≤ Lf := by
    have h0 := mul_nonneg (zero_le_one.trans hdMax_ge) hω_smooth.nonneg
    dsimp only [Lf]; linarith only [h0]
  have hstep_k (k : ℕ) : a * pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2) ≤
      V k - V (k + 1) := by
    dsimp only [V]; rw [pathExpect_succ]
    have hmono : pathExpect law.prob k (fun ωPath ↦ stepExpect law.prob (fun s ↦
        lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init (k + 1)
          (Fin.snoc ωPath s)).1 yStar
          (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar (k + 1) (Fin.snoc ωPath s)))) ≤
      pathExpect law.prob k (fun ωPath ↦
        lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
          (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath) -
        a * resNorm k ωPath ^ 2) := by
      refine pathExpect_mono law.prob_nonneg k fun ωPath ↦ ?_
      have hsnoc_iter (s : Fin n × Finset (Fin n)) :
          vrtosSparseIter blockOf T dψ dω g h γ init (k + 1) (Fin.snoc ωPath s) =
            vrtosSparseStep blockOf T dψ dω g h γ
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath) s := by
        rw [vrtosSparseIter_succ]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsnoc_mem (s : Fin n × Finset (Fin n)) :
          memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar (k + 1) (Fin.snoc ωPath s) =
            memLyapunovStep ψ ω (scaledProx D⁻¹ γ h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1) xStar s.2
              (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath) := by
        rw [memLyapunov_succ]; simp only [Fin.snoc_last, Fin.snoc_castSucc]; rfl
      simp_rw [hsnoc_iter, hsnoc_mem]
      exact stepExpect_sparse_sublinear_lyapunov law hq blockOf T ψ ω dψ dω g h
        hcov hω_sep hg hh hg_sep hψ_conv hω_conv hLf_pos hψ_smooth hω_smooth hyStar
        (blockProj_vrtosSparseIter_mem_eq blockOf T dψ dω g h γ init hcov hinit k ωPath)
        (norm_vrtosSparseIter_mem_sub_sq_le blockOf T ψ ω dψ dω g h hLf_pos hLψ_le
          hψ_conv hψ_smooth hω_conv (fun w ↦ (hω_smooth.hasFDerivAt w).differentiableAt)
          init xStar k ωPath)
    have hrhs : pathExpect law.prob k (fun ωPath ↦
          lyapunovVal c (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 yStar
            (memLyapunov blockOf T ψ ω dψ dω g h γ Lf init xStar k ωPath) -
          a * resNorm k ωPath ^ 2) =
        V k - a * pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2) := by
      dsimp only [V]
      simp only [pathExpect_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith only [hmono, hrhs]
  have htel : ∀ m : ℕ,
      a * ∑ k ∈ Finset.range (m + 1), pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2) ≤
        V 0 - V (m + 1) := by
    intro m; induction m with
    | zero => rw [Finset.range_one, Finset.sum_singleton]; exact hstep_k 0
    | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith only [ih, hstep_k (m + 1)]
  have hV0_eq : V 0 = V0 := by
    dsimp only [V, V0, m0]; rw [pathExpect_zero, vrtosSparseIter_zero, memLyapunov_zero]
  have hVt_nn : 0 ≤ V (t + 1) := by
    dsimp only [V]; rw [pathExpect_def]
    refine Finset.sum_nonneg fun ωPath _ ↦
      mul_nonneg (pathProb_nonneg law.prob_nonneg (t + 1) ωPath)
        (lyapunovVal_nonneg hc_pos.le _ yStar ?_)
    exact memLyapunov_nonneg blockOf T ψ ω dψ dω g h γ (Lf := Lf) init xStar hLf_pos.le
      (fun j ↦ convexOn_smoothComp j (hψ_conv j) hω_conv)
      (fun j w ↦ ((hasLipschitzGrad_smoothComp j (hψ_smooth j)
        hω_smooth).hasFDerivAt w).differentiableAt) (t + 1) ωPath
  have hsum_le :
      a * ∑ k ∈ Finset.range (t + 1), pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2) ≤
        V0 := by have ht := htel t; linarith only [ht, hV0_eq, hVt_nn]
  let hne : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩
  let M2 := (Finset.range (t + 1)).inf' hne
    (fun k ↦ pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2))
  let M1 := (Finset.range (t + 1)).inf' hne
    (fun k ↦ pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath))
  have hmin_sum : ((t : ℝ) + 1) * M2 ≤
      ∑ k ∈ Finset.range (t + 1), pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2) := by
    rw [show ((t : ℝ) + 1) * M2 = ∑ _k ∈ Finset.range (t + 1), M2 by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]]
    exact Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
  have hM2_le : M2 ≤ C0 t := by
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hprod : (a * ((t : ℝ) + 1)) * M2 ≤ V0 := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hmin_sum ha_pos.le).trans hsum_le
    have hdiv := mul_le_mul_of_nonneg_left hprod (inv_pos.2 (mul_pos ha_pos ht1_pos)).le
    have hinv : (a * ((t : ℝ) + 1))⁻¹ = 5 * dMax * (n : ℝ) / (Lf * q * ((t : ℝ) + 1)) := by
      dsimp only [a]; field_simp [hn_pos.ne', hdMax_pos.ne', hLf_pos.ne', hq.ne', ht1_pos.ne']
    rwa [← mul_assoc, inv_mul_cancel₀ (mul_pos ha_pos ht1_pos).ne', one_mul, hinv] at hdiv
  have hM1_nn : 0 ≤ M1 := Finset.le_inf' _ _ fun k _ ↦ Finset.sum_nonneg fun ωPath _ ↦
    mul_nonneg (pathProb_nonneg law.prob_nonneg k ωPath) (norm_nonneg _)
  have hM1_le : M1 ≤ Real.sqrt (C0 t) := by
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hne
      (fun k ↦ pathExpect law.prob k (fun ωPath ↦ resNorm k ωPath ^ 2))
    exact Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ hM1_nn (Finset.inf'_le _ hk₀) 2).trans
      ((sq_pathExpect_le law k₀ _).trans (hk₀_eq.symm.le.trans hM2_le)))
  exact ⟨hM2_le, hM1_le⟩

/-- **Sublinear `O(1 / √t)` operator-residual convergence of Sparse VR-TOS for arbitrary step size
`0 < γ ≤ 1 / (3 * Lf)`.** Obtained from `sparse_sublinear_convergence_at_step` by lifting the
smoothness constant of `ψ_i` to `L_ψ + (1 / (3 * γ) - Lf)` so that the effective smoothness
constant equals `Leff = 1 / (3 * γ)`. -/
theorem sparse_sublinear_convergence {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (hq : 0 < q)
    (blockOf : ι → β) (T : Fin n → Finset β) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g)
    (hψ_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ψ i)) (hω_conv : ConvexOn ℝ Set.univ ω)
    {Lψ Lω γ : ℝ} (hLf_pos : 0 < Lψ + maxReweight T * Lω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * (Lψ + maxReweight T * Lω)))
    {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g h yStar = yStar)
    (init : EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι))
    (hinit : ∀ j : Fin n, (blockProj blockOf (T j)).toEuclideanLin (init.2 j) = init.2 j) :
    let D := reweightMatrix blockOf T; let Lf := Lψ + maxReweight T * Lω
    let Leff := 1 / (3 * γ); let dMax := maxReweight T; let c := 2 * Leff * q / (n : ℝ)
    let xStar := scaledProx D⁻¹ γ h yStar
    let m0 (j : Fin n) := (1 / (2 * Lf)) * ‖init.2 j - dψ j xStar‖ ^ 2
    let V0 := lyapunovVal c init.1 yStar m0
    let C0 (t : ℕ) := (5 * dMax * (n : ℝ) / (Leff * q * ((t : ℝ) + 1))) * V0
    ∀ t : ℕ,
      (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩ (fun k ↦
        pathExpect law.prob k (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
            tosMap D γ (smoothGrad dψ dω) g h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖ ^ 2)) ≤ C0 t ∧
      (Finset.range (t + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩ (fun k ↦
        pathExpect law.prob k (fun ωPath ↦
          ‖(vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1 -
            tosMap D γ (smoothGrad dψ dω) g h
              (vrtosSparseIter blockOf T dψ dω g h γ init k ωPath).1‖)) ≤ Real.sqrt (C0 t) := by
  intro D Lf Leff dMax c xStar m0 V0 C0 t
  have hLf_le_Leff : Lf ≤ Leff := by
    rw [show Leff = 1 / (3 * γ) from rfl, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 3 * Lf)
    rw [mul_one_div_cancel (by positivity : 3 * Lf ≠ 0)] at hmul; linarith only [hmul]
  have hLeff_pos : 0 < Leff := hLf_pos.trans_le hLf_le_Leff
  let Lψ' := Lψ + (Leff - Lf)
  have hLψ'_eq : Lψ' + maxReweight T * Lω = Leff := by dsimp only [Lψ', Lf]; ring
  have hγ_eq : 1 / (3 * (Lψ' + maxReweight T * Lω)) = γ := by
    rw [hLψ'_eq]; dsimp only [Leff]; field_simp [hγ_pos.ne']
  have hLeff_eq : 1 / (3 * Leff) = γ := by dsimp only [Leff]; field_simp [hγ_pos.ne']
  have hLψ_le_Lψ' : Lψ ≤ Lψ' := by dsimp only [Lψ']; linarith only [hLf_le_Leff]
  have hres := sparse_sublinear_convergence_at_step law hq blockOf T ψ ω dψ dω g h hcov hω_sep hg
    hh hg_sep hψ_conv hω_conv (by rwa [hLψ'_eq])
    (fun i ↦ hasLipschitzGrad_mono hLψ_le_Lψ' (hψ_smooth i)) hω_smooth
    (by rwa [hγ_eq]) init hinit t
  dsimp only at hres; rw [hLψ'_eq, hLeff_eq] at hres; obtain ⟨hM2_eff, hM1_eff⟩ := hres
  have hdMax_pos : 0 < dMax := zero_lt_one.trans_le (one_le_maxReweight hcov.2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hV_le : lyapunovVal c init.1 yStar
      (fun j ↦ (1 / (2 * Leff)) * ‖init.2 j - dψ j xStar‖ ^ 2) ≤ V0 := by
    dsimp only [V0]; rw [lyapunovVal_def, lyapunovVal_def, lyapunovH_def, lyapunovH_def]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity : 0 < 2 * Lf)
        (by linarith only [hLf_le_Leff])) (sq_nonneg _)) (inv_nonneg.2 (Nat.cast_nonneg n)))
  have hC0_le : (5 * dMax * (n : ℝ) / (Leff * q * ((t : ℝ) + 1))) *
      lyapunovVal c init.1 yStar (fun j ↦ (1 / (2 * Leff)) * ‖init.2 j - dψ j xStar‖ ^ 2) ≤
      C0 t := mul_le_mul_of_nonneg_left hV_le (by positivity)
  exact ⟨hM2_eff.trans hC0_le, hM1_eff.trans (Real.sqrt_le_sqrt hC0_le)⟩

end SparseSublinear

end Papers.arxiv_1806_07294

end

end
