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

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.VariableMetricProx

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Basic Definitions and Proximal Splitting Lemmas for Variance-Reduced Splitting

This module formalizes the foundational analytical lemmas of Appendix A
of Fabian Pedregosa, Kilian Fatras, and Mattia Casotto, *Proximal Splitting Meets Variance
Reduction* (`arXiv:1806.07294v2`), together with the strong-convexity Bregman gradient bound used
in the linear convergence recurrence (Lemma 11), on canonical Euclidean and
Hilbert space carriers using `TauCeti.variableMetricProx`, `Matrix.weightedNorm`,
`TauCeti.subdifferential`, `TauCeti.fenchelConjugate`, `TauCeti.HasLipschitzGrad`,
`TauCeti.finiteSumObj`, and `bregmanDivergence`:

It proves: (1) subdifferential characterizations of `TauCeti.variableMetricProx (γ⁻¹ • H) g` and
its `H⁻¹` specialization; (2) graph and pointwise conjugate-inverse identities `(∂h)⁻¹ = ∂h⋆`;
(3) generalized and unweighted variance decompositions under arbitrary weights `w : α → ℝ` and
uniform `Fin n` averages; (4) `Lf`-smoothness (`0 ≤ Lf`) and `μ`-strong-convexity (`0 ≤ μ`)
Bregman gradient bounds; (5) two-sided diagonal `Matrix.weightedNorm` bounds; (6) `H⁻¹`-weighted
firm nonexpansiveness, a `Fin 2` counterexample to the uninverted `H`-norm display, and smooth
inverse-Lipschitz bounds; and (7) block firm nonexpansiveness over `A : Finset β`.

## Main declarations

* `eq_variableMetricProx_smul_iff_mem_subdifferential`,
  `eq_variableMetricProx_smul_inv_iff_mem_subdifferential`: subgradient
  characterizations of `variableMetricProx (γ⁻¹ • H) g` and `variableMetricProx (γ⁻¹ • H⁻¹) g`.
* `mem_subdifferential_iff_mem_subdifferential_conjugate`,
  `subdifferential_inv_eq_subdifferential_fenchelConjugate`,
  `subdifferential_inv_eq_subdifferential_fenchelConjugate_euclidean`: pointwise and
  set-graph conjugate-inverse subdifferential identities.
* `weighted_variance_decomposition_inner`,
  `weighted_variance_decomposition`,
  `uniform_generalized_variance_decomposition`,
  `uniform_variance_decomposition`: generalized and standard variance decompositions.
* `norm_grad_sub_sq_le_two_mul_bregmanDivergence`,
  `avg_norm_grad_sub_sq_le_two_mul_bregmanDivergence`,
  `two_mul_bregmanDivergence_le_norm_grad_sub_sq`: smoothness and strong-convexity
  Bregman gradient bounds.
* `weightedNorm_diagonal_sq_bounds`: two-sided diagonal weighted-norm bounds.
* `weightedNorm_inv_sub_variableMetricProx_sq_le_inner`,
  `weightedNorm_inv_sub_variableMetricProx_le`,
  `exists_counterexample_uninverted_prox_nonexpansive`,
  `norm_sub_le_one_add_mul_norm_variableMetricProx_sub`,
  `norm_sub_le_cond_add_mul_norm_variableMetricProx_sub`: `H⁻¹`-weighted firm
  nonexpansiveness, `Fin 2` counterexample, and smooth inverse-Lipschitz proximal bounds.
* `IsBlockSeparableSubdiff`, `isBlockSeparableSubdiff_def`,
  `isBlockSeparableSubdiff_iff`, `isBlockSeparableSubdiff_of_sum`,
  `norm_blockProj_variableMetricProx_sub_sq_le_inner_blockDiag`,
  `norm_blockProj_variableMetricProx_sub_sq_le_inner`,
  `norm_blockProj_variableMetricProx_sub_le_blockDiag`: block-separable subdifferential
  monotone decomposition and block firm nonexpansiveness over `A : Finset β`.

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`, Appendix A
and Appendix C Lemma 11):

* Lemma 1 (`index.tex:950–965`):
  `eq_variableMetricProx_smul_iff_mem_subdifferential`,
  `eq_variableMetricProx_smul_inv_iff_mem_subdifferential`.
* Lemma 2 (`index.tex:967–976`):
  `mem_subdifferential_iff_mem_subdifferential_conjugate`,
  `subdifferential_inv_eq_subdifferential_fenchelConjugate`,
  `subdifferential_inv_eq_subdifferential_fenchelConjugate_euclidean`.
* Lemma 3, Eq. (20) (`index.tex:980–1002`):
  `weighted_variance_decomposition_inner`,
  `weighted_variance_decomposition`,
  `uniform_generalized_variance_decomposition`,
  `uniform_variance_decomposition`.
* Lemma 4 (`index.tex:1029–1042`) and Lemma 11 (`index.tex:1613`):
  `norm_grad_sub_sq_le_two_mul_bregmanDivergence`,
  `avg_norm_grad_sub_sq_le_two_mul_bregmanDivergence`,
  `two_mul_bregmanDivergence_le_norm_grad_sub_sq`.
* Lemma 5 (`index.tex:1047–1060`):
  `weightedNorm_diagonal_sq_bounds`.
* Lemma 6, Eq. (31) and Eq. (32) (`index.tex:1064–1129`):
  `weightedNorm_inv_sub_variableMetricProx_sq_le_inner`,
  `weightedNorm_inv_sub_variableMetricProx_le`,
  `exists_counterexample_uninverted_prox_nonexpansive`,
  `norm_sub_le_one_add_mul_norm_variableMetricProx_sub`,
  `norm_sub_le_cond_add_mul_norm_variableMetricProx_sub`.
* Lemma 7 (`index.tex:1131–1149`): `IsBlockSeparableSubdiff`,
  `isBlockSeparableSubdiff_of_sum`,
  `norm_blockProj_variableMetricProx_sub_sq_le_inner_blockDiag`,
  `norm_blockProj_variableMetricProx_sub_sq_le_inner`,
  `norm_blockProj_variableMetricProx_sub_le_blockDiag`.

## Formalization notes

* **Metric exponent in scaled proximal firm nonexpansiveness (Lemma 6, Eq. (31), `index.tex:1067`,
  and `index.tex:1709`)**: Eq. (31) writes the `H`-norm and `H`-inner product on
  `prox^{H⁻¹}_{γ g}`, whereas `index.tex:1083–1085` prove the `H⁻¹`-weighted bound
  (`weightedNorm_inv_sub_variableMetricProx_sq_le_inner`,
  `weightedNorm_inv_sub_variableMetricProx_le`);
  `exists_counterexample_uninverted_prox_nonexpansive` refutes the uninverted `H`-norm
  inequalities on `ℝ²` with `H = diag(1, 100)` and `γ = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-! ### Subgradient Characterization of the Scaled Proximal Operator -/

section ProxCharacterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Subgradient characterization of the scaled proximal operator.** For `H.PosDef`, `0 < γ`, and
a proper lower-semicontinuous functional `g : EuclideanSpace ℝ ι → EReal` with convex real epigraph,
`z = TauCeti.variableMetricProx (γ⁻¹ • H) g x` iff
`γ⁻¹ • H.toEuclideanLin (x - z) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z`. -/
theorem eq_variableMetricProx_smul_iff_mem_subdifferential {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {γ : ℝ} (hγ : 0 < γ) {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) {x z : EuclideanSpace ℝ ι} :
    z = TauCeti.variableMetricProx (γ⁻¹ • H) g x ↔
      γ⁻¹ • H.toEuclideanLin (x - z) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z := by
  rw [TauCeti.eq_variableMetricProx_iff_mem_subdifferential (hH.smul (inv_pos.mpr hγ)) hg hconv
    hlsc]
  simp only [Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply]

/-- Inverse-metric specialization of the scaled proximal subgradient characterization: for
`H.PosDef`, `0 < γ`, and proper convex lower-semicontinuous `g`,
`z = TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g x` iff
`γ⁻¹ • H⁻¹.toEuclideanLin (x - z) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z`. -/
theorem eq_variableMetricProx_smul_inv_iff_mem_subdifferential {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {γ : ℝ} (hγ : 0 < γ) {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) {x z : EuclideanSpace ℝ ι} :
    z = TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g x ↔
      γ⁻¹ • H⁻¹.toEuclideanLin (x - z) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z :=
  eq_variableMetricProx_smul_iff_mem_subdifferential hH.inv hγ hg hconv hlsc

end ProxCharacterization

/-! ### Conjugate-Inverse Subdifferential Identity -/

section ConjugateInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Pointwise conjugate-inverse subdifferential equivalence** on a real Hilbert space: for proper
lower-semicontinuous `h : E → EReal` with convex real epigraph, `u ∈ ∂h(z)` iff `z ∈ ∂h⋆(u)`. -/
theorem mem_subdifferential_iff_mem_subdifferential_conjugate {h : E → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) {z u : E} :
    u ∈ TauCeti.subdifferential (innerₗ E) h z ↔
      z ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) h) u :=
  TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hh hconv hlsc

/-- **Graph-level conjugate-inverse subdifferential identity** `(∂h)⁻¹ = ∂h⋆` on a real Hilbert
space for proper lower-semicontinuous `h` with convex real epigraph. -/
theorem subdifferential_inv_eq_subdifferential_fenchelConjugate {h : E → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) :
    {p : E × E | p.2 ∈ TauCeti.subdifferential (innerₗ E) h p.1} =
      {p : E × E | p.1 ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) h) p.2} := by
  ext ⟨z, u⟩; exact mem_subdifferential_iff_mem_subdifferential_conjugate hh hconv hlsc

/-- Euclidean-space specialization of `(∂h)⁻¹ = ∂h⋆` on `EuclideanSpace ℝ ι`. -/
theorem subdifferential_inv_eq_subdifferential_fenchelConjugate_euclidean
    {ι : Type*} [Fintype ι] {h : EuclideanSpace ℝ ι → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) :
    {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
        p.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h p.1} =
      {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | p.1 ∈ TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ ι))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) h) p.2} :=
  subdifferential_inv_eq_subdifferential_fenchelConjugate hh hconv hlsc

end ConjugateInverse

/-! ### Generalized Variance Decomposition -/

section VarianceDecomposition

variable {α ι : Type*} [Fintype α] [Fintype ι]

section WeightedVariance

variable [DecidableEq ι]

/-- **Generalized variance decomposition (inner-product form).** Given weights `w : α → ℝ`,
symmetric idempotent matrices `Q : α → Matrix ι ι ℝ`, vectors `ζ : α → EuclideanSpace ℝ ι` with
`(Q i).toEuclideanLin (ζ i) = ζ i`, and `A : Matrix ι ι ℝ` with `(∑ i, w i • Q i) * A = 1`, let
`mean := ∑ i, w i • ζ i`. Then `∑ i, w i * ‖ζ i - (Q i * A).toEuclideanLin mean‖ ^ 2 =
(∑ i, w i * ‖ζ i‖ ^ 2) - ⟪mean, A.toEuclideanLin mean⟫_ℝ`. -/
theorem weighted_variance_decomposition_inner {w : α → ℝ} {Q : α → Matrix ι ι ℝ}
    (hQsymm : ∀ i, (Q i).IsSymm) (hQidem : ∀ i, Q i * Q i = Q i)
    {ζ : α → EuclideanSpace ℝ ι} (hζ : ∀ i, (Q i).toEuclideanLin (ζ i) = ζ i)
    {A : Matrix ι ι ℝ} (hQA : (∑ i, w i • Q i) * A = 1) :
    let mean := ∑ i, w i • ζ i
    ∑ i, w i * ‖ζ i - (Q i * A).toEuclideanLin mean‖ ^ 2 =
      (∑ i, w i * ‖ζ i‖ ^ 2) - ⟪mean, A.toEuclideanLin mean⟫_ℝ := by
  intro mean
  have hquad (i : α) : ‖(Q i * A).toEuclideanLin mean‖ ^ 2 =
      ⟪(Q i * A).toEuclideanLin mean, A.toEuclideanLin mean⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, Matrix.mul_toEuclideanLin_apply,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, (hQsymm i).eq,
      ← Matrix.mul_toEuclideanLin_apply, hQidem i, real_inner_comm]
  have hcross (i : α) :
      ⟪ζ i, (Q i * A).toEuclideanLin mean⟫_ℝ = ⟪ζ i, A.toEuclideanLin mean⟫_ℝ := by
    rw [Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      (hQsymm i).eq, hζ i]
  have hsum_quad :
      ∑ i, w i * ⟪(Q i * A).toEuclideanLin mean, A.toEuclideanLin mean⟫_ℝ =
        ⟪mean, A.toEuclideanLin mean⟫_ℝ := by
    have h1 : ∑ i, w i * ⟪(Q i * A).toEuclideanLin mean, A.toEuclideanLin mean⟫_ℝ =
        ⟪∑ i, w i • (Q i * A).toEuclideanLin mean, A.toEuclideanLin mean⟫_ℝ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_left]
    have h2 : ∑ i, w i • (Q i * A).toEuclideanLin mean =
        ((∑ i, w i • Q i) * A).toEuclideanLin mean := by
      rw [Finset.sum_mul]
      simp only [Matrix.toEuclideanLin, map_sum, LinearMap.sum_apply, smul_mul_assoc, map_smul,
        LinearMap.smul_apply]
    rw [h1, h2, hQA, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hsum_cross :
      ∑ i, w i * ⟪ζ i, A.toEuclideanLin mean⟫_ℝ = ⟪mean, A.toEuclideanLin mean⟫_ℝ := by
    dsimp only [mean]; rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
  have hexp : ∑ i, w i * ‖ζ i - (Q i * A).toEuclideanLin mean‖ ^ 2 =
      (∑ i, w i * ‖ζ i‖ ^ 2) - 2 * (∑ i, w i * ⟪ζ i, A.toEuclideanLin mean⟫_ℝ) +
        (∑ i, w i * ⟪(Q i * A).toEuclideanLin mean, A.toEuclideanLin mean⟫_ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real, hquad i, hcross i]; ring
  rw [hexp, hsum_cross, hsum_quad]; ring

/-- **Generalized variance decomposition (`Matrix.weightedNorm` form)** under `A.PosSemidef`. -/
theorem weighted_variance_decomposition {w : α → ℝ} {Q : α → Matrix ι ι ℝ}
    (hQsymm : ∀ i, (Q i).IsSymm) (hQidem : ∀ i, Q i * Q i = Q i)
    {ζ : α → EuclideanSpace ℝ ι} (hζ : ∀ i, (Q i).toEuclideanLin (ζ i) = ζ i)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hQA : (∑ i, w i • Q i) * A = 1) :
    let mean := ∑ i, w i • ζ i
    ∑ i, w i * ‖ζ i - (Q i * A).toEuclideanLin mean‖ ^ 2 =
      (∑ i, w i * ‖ζ i‖ ^ 2) - Matrix.weightedNorm A mean ^ 2 := by
  intro mean
  rw [weighted_variance_decomposition_inner hQsymm hQidem hζ hQA,
    Matrix.weightedNorm_sq_of_posSemidef hA]

/-- **Uniform `Fin n` generalized variance decomposition** for `A.PosSemidef` satisfying
`((n : ℝ)⁻¹ • ∑ i : Fin n, Q i) * A = 1` (yielding `n > 0` whenever `ι` is nonempty, and holding
for all `n : ℕ`). -/
theorem uniform_generalized_variance_decomposition {n : ℕ}
    {Q : Fin n → Matrix ι ι ℝ} (hQsymm : ∀ i, (Q i).IsSymm) (hQidem : ∀ i, Q i * Q i = Q i)
    {ζ : Fin n → EuclideanSpace ℝ ι} (hζ : ∀ i, (Q i).toEuclideanLin (ζ i) = ζ i)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hQA : ((n : ℝ)⁻¹ • ∑ i : Fin n, Q i) * A = 1) :
    let mean := (n : ℝ)⁻¹ • ∑ i : Fin n, ζ i
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ζ i - (Q i * A).toEuclideanLin mean‖ ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ζ i‖ ^ 2) - Matrix.weightedNorm A mean ^ 2 := by
  intro mean
  have hQA' : (∑ i : Fin n, (n : ℝ)⁻¹ • Q i) * A = 1 := by rwa [← Finset.smul_sum]
  have hmean : mean = ∑ i : Fin n, (n : ℝ)⁻¹ • ζ i := Finset.smul_sum
  have hgen := weighted_variance_decomposition (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    hQsymm hQidem hζ hA hQA'
  dsimp only at hgen
  rwa [← hmean, ← Finset.mul_sum, ← Finset.mul_sum] at hgen

end WeightedVariance

/-- **Standard unweighted `Fin n` variance decomposition** (`Q i = 1`, `A = 1`) for `0 < n`. -/
theorem uniform_variance_decomposition {n : ℕ} (hn : 0 < n) (ζ : Fin n → EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ζ i - (n : ℝ)⁻¹ • ∑ j : Fin n, ζ j‖ ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ζ i‖ ^ 2) - ‖(n : ℝ)⁻¹ • ∑ j : Fin n, ζ j‖ ^ 2 := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hQA : ((n : ℝ)⁻¹ • ∑ _i : Fin n, (1 : Matrix ι ι ℝ)) * (1 : Matrix ι ι ℝ) = 1 := by
    rw [Matrix.mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  have hgen := uniform_generalized_variance_decomposition
    (Q := fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ Matrix.isSymm_one) (fun _ ↦ Matrix.mul_one 1)
    (ζ := ζ) (fun _ ↦ by simp [Matrix.toEuclideanLin]) Matrix.PosDef.one.posSemidef hQA
  simpa only [Matrix.mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    Matrix.weightedNorm_one] using hgen

end VarianceDecomposition

/-! ### Smooth Bregman Cocoercivity and Strong-Convexity Bregman Gradient Bounds -/

section SmoothAndStrongBregman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Single-potential smooth Bregman cocoercivity inequality:** for any globally convex `Lf`-smooth
potential `f : E → ℝ` (`0 ≤ Lf`, including `Lf = 0`),
`‖df x - df y‖ ^ 2 ≤ 2 * Lf * bregmanDivergence f x y` for all `x, y : E`. -/
theorem norm_grad_sub_sq_le_two_mul_bregmanDivergence {Lf : ℝ} {f : E → ℝ} {df : E → E}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad Lf f df) (x y : E) :
    ‖df x - df y‖ ^ 2 ≤ 2 * Lf * bregmanDivergence f x y := by
  let φ : E → ℝ := fun z ↦ f z - ⟪df y, z⟫_ℝ
  have hφ_lip : TauCeti.HasLipschitzGrad Lf φ (fun z ↦ df z - df y) := by
    refine ⟨hsmooth.nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hsub := (hsmooth.hasFDerivAt z).sub (innerSL ℝ (df y)).hasFDerivAt
      rwa [show innerSL ℝ (df z) - innerSL ℝ (df y) = innerSL ℝ (df z - df y) by ext w; simp]
        at hsub
    · rw [show (df z₁ - df y) - (df z₂ - df y) = df z₁ - df z₂ by abel]
      exact hsmooth.lipschitz z₁ z₂
  have hφ_min : IsMinOn φ univ y := fun z _ ↦ by
    change φ y ≤ φ z
    have htan := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) z
    simp only [φ, inner_sub_right] at htan ⊢; linarith
  have hbound := hφ_lip.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min x
  have hbreg : φ x - φ y = bregmanDivergence f x y := by
    rw [(hsmooth.hasFDerivAt y).bregmanDivergence_eq x]
    simp only [φ, innerSL_apply_apply, inner_sub_right]; ring
  rwa [hbreg] at hbound

/-- **Finite-sum smooth Bregman cocoercivity average inequality:** for `0 < n`, if each component
`f i : E → ℝ` is convex on `Set.univ` and `Lf`-smooth (`TauCeti.HasLipschitzGrad Lf (f i) (df i)`,
valid for all `0 ≤ Lf`), then `(n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i y‖ ^ 2 ≤
2 * Lf * bregmanDivergence (TauCeti.finiteSumObj f) x y`. -/
theorem avg_norm_grad_sub_sq_le_two_mul_bregmanDivergence {n : ℕ} (hn : 0 < n) {Lf : ℝ}
    {f : Fin n → E → ℝ} {df : Fin n → E → E} (hf : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i)) (x y : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i y‖ ^ 2 ≤
      2 * Lf * bregmanDivergence (TauCeti.finiteSumObj f) x y := by
  have hsum_le : ∑ i : Fin n, ‖df i x - df i y‖ ^ 2 ≤
      ∑ i : Fin n, 2 * Lf * bregmanDivergence (f i) x y :=
    Finset.sum_le_sum fun i _ ↦ norm_grad_sub_sq_le_two_mul_bregmanDivergence (hf i) (hsmooth i) x y
  have havg_smooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hbreg_avg : (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence (f i) x y =
      bregmanDivergence (TauCeti.finiteSumObj f) x y := by
    rw [(havg_smooth.hasFDerivAt y).bregmanDivergence_eq x, TauCeti.finiteSumObj_def,
      TauCeti.finiteSumObj_def, innerSL_apply_apply, TauCeti.finiteSumGrad_def,
      real_inner_smul_left, sum_inner]
    have hcomp : ∑ i : Fin n, bregmanDivergence (f i) x y =
        (∑ i : Fin n, f i x) - (∑ i : Fin n, f i y) - ∑ i : Fin n, ⟪df i y, x - y⟫_ℝ := by
      have heq : ∀ i : Fin n, bregmanDivergence (f i) x y =
          f i x - f i y - ⟪df i y, x - y⟫_ℝ := fun i ↦ by
        rw [((hsmooth i).hasFDerivAt y).bregmanDivergence_eq x, innerSL_apply_apply]
      simp only [heq, Finset.sum_sub_distrib]
    rw [hcomp]; ring
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i y‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * Lf * bregmanDivergence (f i) x y :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 * Lf * ((n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence (f i) x y) := by
        rw [← Finset.mul_sum]; ring
    _ = 2 * Lf * bregmanDivergence (TauCeti.finiteSumObj f) x y := by rw [hbreg_avg]

/-- **Nesterov strong-convexity Bregman gradient bound:** for any `μ`-strongly convex potential
`f : E → ℝ` (`0 ≤ μ`) with Fréchet gradient `df` (`∀ x, HasFDerivAt f (innerSL ℝ (df x)) x`),
`2 * μ * bregmanDivergence f z xStar ≤ ‖df z - df xStar‖ ^ 2` for all `z, xStar : E`. -/
theorem two_mul_bregmanDivergence_le_norm_grad_sub_sq {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ}
    {df : E → E} (hf : StrongConvexOn univ μ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (df x)) x) (z xStar : E) :
    2 * μ * bregmanDivergence f z xStar ≤ ‖df z - df xStar‖ ^ 2 := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · simp only [mul_zero, zero_mul]; exact sq_nonneg _
  · let φ : E → ℝ := fun w ↦ f w - ⟪df xStar, w⟫_ℝ
    have hφ_sc : StrongConvexOn univ μ φ := by
      rw [strongConvexOn_iff_convex] at hf ⊢
      have heq : (fun w : E ↦ φ w - μ / 2 * ‖w‖ ^ 2) =
          fun w ↦ (f w - μ / 2 * ‖w‖ ^ 2) - (innerSL ℝ (df xStar)).toLinearMap w := by
        ext w; simp only [φ, ContinuousLinearMap.coe_coe, innerSL_apply_apply]; ring
      rw [heq]
      exact hf.sub ((innerSL ℝ (df xStar)).toLinearMap.concaveOn convex_univ)
    have hφ_deriv : ∀ w : E, HasFDerivAt φ (innerSL ℝ (df w - df xStar)) w := fun w ↦ by
      have hsub := (hd w).sub (innerSL ℝ (df xStar)).hasFDerivAt
      rwa [show innerSL ℝ (df w) - innerSL ℝ (df xStar) = innerSL ℝ (df w - df xStar) by
        ext v; simp] at hsub
    have hpl := TauCeti.sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hμ_pos hφ_sc hφ_deriv
      z xStar
    have hbreg : φ z - φ xStar = bregmanDivergence f z xStar := by
      rw [(hd xStar).bregmanDivergence_eq z]
      simp only [φ, innerSL_apply_apply, inner_sub_right]; ring
    rw [hbreg] at hpl
    exact (le_div_iff₀' (by positivity : 0 < 2 * μ)).mp hpl

end SmoothAndStrongBregman

/-! ### Diagonal Matrix Weighted-Norm Bounds -/

section DiagonalMatrixNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two-sided weighted-norm sandwich for diagonal matrices:** if `0 ≤ dMin`, `∀ c, dMin ≤ d c`,
and `∀ c, d c ≤ dMax`, then for `D = Matrix.diagonal d` and every `x : EuclideanSpace ℝ ι`,
`dMin * ‖x‖ ^ 2 ≤ Matrix.weightedNorm D x ^ 2 ≤ dMax * ‖x‖ ^ 2`. -/
theorem weightedNorm_diagonal_sq_bounds {d : ι → ℝ} {dMin dMax : ℝ} (hdMin0 : 0 ≤ dMin)
    (hMin : ∀ c, dMin ≤ d c) (hMax : ∀ c, d c ≤ dMax) (x : EuclideanSpace ℝ ι) :
    dMin * ‖x‖ ^ 2 ≤ Matrix.weightedNorm (Matrix.diagonal d) x ^ 2 ∧
      Matrix.weightedNorm (Matrix.diagonal d) x ^ 2 ≤ dMax * ‖x‖ ^ 2 := by
  have hpsd : (Matrix.diagonal d).PosSemidef :=
    Matrix.PosSemidef.diagonal fun c ↦ hdMin0.trans (hMin c)
  have hdiag : Matrix.weightedNorm (Matrix.diagonal d) x ^ 2 = ∑ c, ‖x c‖ ^ 2 * d c := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hpsd, real_inner_comm]
    simpa only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d x
  rw [hdiag, EuclideanSpace.norm_sq_eq x, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun c _ ↦ ?_, Finset.sum_le_sum fun c _ ↦ ?_⟩
  · rw [mul_comm dMin]; exact mul_le_mul_of_nonneg_left (hMin c) (sq_nonneg _)
  · rw [mul_comm dMax]; exact mul_le_mul_of_nonneg_left (hMax c) (sq_nonneg _)

private lemma diagonal_pos_inv {d : ι → ℝ} (hd : ∀ c, 0 < d c) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun c ↦ (d c)⁻¹) := by
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun c ↦ (d c)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext c; exact mul_inv_cancel₀ (hd c).ne'
  calc (Matrix.diagonal d)⁻¹
      = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * Matrix.diagonal (fun c ↦ (d c)⁻¹)) := by
        rw [hmul, Matrix.mul_one]
    _ = ((Matrix.diagonal d)⁻¹ * Matrix.diagonal d) * Matrix.diagonal (fun c ↦ (d c)⁻¹) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.diagonal (fun c ↦ (d c)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'), Matrix.one_mul]

end DiagonalMatrixNorm

/-! ### Properties of the Scaled Proximal Operator -/

section PropertiesOfProx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`H⁻¹`-weighted firm nonexpansiveness of the scaled proximal operator.** For `H.PosDef`,
`0 < γ`, and proper lower-semicontinuous `g : EuclideanSpace ℝ ι → EReal` with convex real epigraph,
`z = TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y` and
`zTilde = TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde` satisfy
`Matrix.weightedNorm H⁻¹ (z - zTilde) ^ 2 ≤ ⟪z - zTilde, H⁻¹.toEuclideanLin (y - yTilde)⟫_ℝ`. -/
theorem weightedNorm_inv_sub_variableMetricProx_sq_le_inner {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {γ : ℝ} (hγ : 0 < γ) {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (y yTilde : EuclideanSpace ℝ ι) :
    let z := TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y
    let zTilde := TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde
    Matrix.weightedNorm H⁻¹ (z - zTilde) ^ 2 ≤
      ⟪z - zTilde, H⁻¹.toEuclideanLin (y - yTilde)⟫_ℝ := by
  intro z zTilde
  have hz := (eq_variableMetricProx_smul_inv_iff_mem_subdifferential hH hγ hg hconv hlsc).mp
    (rfl : z = _)
  have hzT := (eq_variableMetricProx_smul_inv_iff_mem_subdifferential hH hγ hg hconv hlsc).mp
    (rfl : zTilde = _)
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι)) hzT hz
  simp only [innerₗ_apply_apply, real_inner_smul_right] at hmono
  have hdiff : 0 ≤ ⟪z - zTilde,
      H⁻¹.toEuclideanLin (y - z) - H⁻¹.toEuclideanLin (yTilde - zTilde)⟫_ℝ :=
    nonneg_of_mul_nonneg_right (by rw [inner_sub_right]; linarith) (inv_pos.mpr hγ)
  rw [← map_sub, show (y - z) - (yTilde - zTilde) = (y - yTilde) - (z - zTilde) by abel,
    map_sub, inner_sub_right,
    ← Matrix.weightedNorm_sq_of_posSemidef hH.inv.posSemidef (z - zTilde)] at hdiff
  linarith

/-- **`H⁻¹`-weighted nonexpansiveness of the scaled proximal operator:**
`Matrix.weightedNorm H⁻¹ (z - zTilde) ≤ Matrix.weightedNorm H⁻¹ (y - yTilde)`. -/
theorem weightedNorm_inv_sub_variableMetricProx_le {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {γ : ℝ} (hγ : 0 < γ) {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (y yTilde : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm H⁻¹
        (TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y -
          TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde) ≤
      Matrix.weightedNorm H⁻¹ (y - yTilde) := by
  set z := TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y
  set zTilde := TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hH.inv.posSemidef
  have hAT : Aᵀ * A = H⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hfne := weightedNorm_inv_sub_variableMetricProx_sq_le_inner hH hγ hg hconv hlsc y yTilde
  change Matrix.weightedNorm H⁻¹ (z - zTilde) ^ 2 ≤
    ⟪z - zTilde, H⁻¹.toEuclideanLin (y - yTilde)⟫_ℝ at hfne
  have hinner : ⟪z - zTilde, H⁻¹.toEuclideanLin (y - yTilde)⟫_ℝ =
      ⟪A.toEuclideanLin (z - zTilde), A.toEuclideanLin (y - yTilde)⟫_ℝ := by
    rw [← hAT, Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT,
    Matrix.weightedNorm_eq_norm_toEuclideanLin hAT]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hAT, hinner] at hfne
  have hcs := hfne.trans (real_inner_le_norm _ _)
  by_cases h0 : ‖A.toEuclideanLin (z - zTilde)‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hcs)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Counterexample to the uninverted `H`-norm statement in Lemma 6, Eq. (31):** on
`EuclideanSpace ℝ (Fin 2)` with `H = Matrix.diagonal ![1, 100]` (`H.PosDef`, entries `≥ 1`),
`γ = 1`, and `g` the `{0, ⊤}`-valued indicator of `{z | z 0 = z 1}` (proper, convex epigraph,
lower semicontinuous), `y = (1, 0)` and `yTilde = 0` satisfy both
`Matrix.weightedNorm H (z - zTilde) ^ 2 > ⟪z - zTilde, H.toEuclideanLin (y - yTilde)⟫_ℝ` and
`Matrix.weightedNorm H (z - zTilde) ^ 2 > Matrix.weightedNorm H (y - yTilde) ^ 2`. -/
theorem exists_counterexample_uninverted_prox_nonexpansive :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 = z 1}
    let g : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ @ite EReal (z ∈ C) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let yTilde : EuclideanSpace ℝ (Fin 2) := 0
    let z := TauCeti.variableMetricProx ((1 : ℝ)⁻¹ • H⁻¹) g y
    let zTilde := TauCeti.variableMetricProx ((1 : ℝ)⁻¹ • H⁻¹) g yTilde
    H.PosDef ∧ (∀ i : Fin 2, 1 ≤ H i i) ∧ TauCeti.IsProper g ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      ⟪z - zTilde, H.toEuclideanLin (y - yTilde)⟫_ℝ < Matrix.weightedNorm H (z - zTilde) ^ 2 ∧
      Matrix.weightedNorm H (y - yTilde) ^ 2 < Matrix.weightedNorm H (z - zTilde) ^ 2 := by
  classical
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 = z 1}
  let g : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ if z ∈ C then ((0 : ℝ) : EReal) else ⊤
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100 / 101, 100 / 101]
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hHge : ∀ i : Fin 2, 1 ≤ H i i := fun i ↦ by fin_cases i <;> simp [H]
  have hC_conv : Convex ℝ C := fun u hu v hv a b _ _ _ ↦ by
    simp only [C, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [hu, hv]
  have hC_closed : IsClosed C :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_ite ⟨0, rfl⟩ (fun _ ↦ 0)
  have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const 0 hC_conv)
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    by_cases ha : a = ⊤
    · subst ha
      rw [show g ⁻¹' Iic ⊤ = univ from
        eq_univ_of_forall fun _ ↦ mem_preimage.mpr (mem_Iic.mpr le_top)]
      exact isClosed_univ
    · by_cases ha0 : (0 : EReal) ≤ a
      · rw [show g ⁻¹' Iic a = C by
          ext w; simp only [g, mem_preimage, mem_Iic, EReal.coe_zero]
          by_cases hw : w ∈ C <;> simp [hw, ha0, ha]]
        exact hC_closed
      · rw [show g ⁻¹' Iic a = ∅ by
          ext w; simp only [g, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
            EReal.coe_zero]
          by_cases hw : w ∈ C <;> simp [hw, ha0, ha]]
        exact isClosed_empty
  have hHinv : H⁻¹ = Matrix.diagonal ![1, (100 : ℝ)⁻¹] := by
    rw [show H = Matrix.diagonal ![1, 100] from rfl,
      diagonal_pos_inv (fun i : Fin 2 ↦ by fin_cases i <;> norm_num)]
    congr 1; funext i; fin_cases i <;> norm_num
  have hz_eq : TauCeti.variableMetricProx ((1 : ℝ)⁻¹ • H⁻¹) g y = zStar := by
    symm
    rw [eq_variableMetricProx_smul_inv_iff_mem_subdifferential hH zero_lt_one hg_prop hg_conv
      hg_lsc, inv_one, one_smul,
      TauCeti.mem_subdifferential_ite_iff (innerₗ _) (by simp [C, zStar] : zStar ∈ C)]
    intro w hw
    have hw01 : w 0 = w 1 := hw
    rw [zero_add, innerₗ_apply_apply, hHinv]
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, PiLp.sub_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial, y, zStar, hw01]; linarith
  have hzT_eq : TauCeti.variableMetricProx ((1 : ℝ)⁻¹ • H⁻¹) g 0 = 0 := by
    symm
    rw [eq_variableMetricProx_smul_inv_iff_mem_subdifferential hH zero_lt_one hg_prop hg_conv
      hg_lsc, sub_self, map_zero, smul_zero,
      TauCeti.mem_subdifferential_ite_iff (innerₗ _) (rfl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C)]
    intro _ _; simp
  refine ⟨hH, hHge, hg_prop, hg_conv, hg_lsc, ?_, ?_⟩
  · rw [hz_eq, hzT_eq, sub_zero, sub_zero, Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef zStar]
    simp only [H, zStar, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; norm_num
  · rw [hz_eq, hzT_eq, sub_zero, sub_zero, Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef y,
      Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef zStar]
    simp only [H, y, zStar, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; norm_num

/-- **Sharper inverse-Lipschitz bound for the scaled proximal operator of a convex `Lg`-smooth
potential:** on a nonempty finite index type `ι`, if `H.PosDef`, `0 < γ`, `gReal` is convex on
`Set.univ` with `Lg`-Lipschitz gradient `dg`, and `σMax = hH.isHermitian.maxEigenvalue`, then for
`g := fun x ↦ (gReal x : EReal)` and all `y, yTilde`,
`‖y - yTilde‖ ≤ (1 + γ * Lg * σMax) * ‖prox_{γ⁻¹ • H⁻¹, g}(y) - prox_{γ⁻¹ • H⁻¹, g}(yTilde)‖`. -/
theorem norm_sub_le_one_add_mul_norm_variableMetricProx_sub [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {γ Lg : ℝ} (hγ : 0 < γ)
    {gReal : EuclideanSpace ℝ ι → ℝ} {dg : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_conv : ConvexOn ℝ univ gReal) (hg_smooth : TauCeti.HasLipschitzGrad Lg gReal dg)
    (y yTilde : EuclideanSpace ℝ ι) :
    let g : EuclideanSpace ℝ ι → EReal := fun x ↦ (gReal x : EReal)
    let σMax := hH.isHermitian.maxEigenvalue
    ‖y - yTilde‖ ≤
      (1 + γ * Lg * σMax) *
        ‖TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y -
          TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde‖ := by
  intro g σMax
  set z := TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y
  set zTilde := TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe gReal
  have hg_epi : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2} := by
    simpa only [g, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hg_conv
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp hg_smooth.continuous).lowerSemicontinuous
  have hz_eq : γ⁻¹ • H⁻¹.toEuclideanLin (y - z) = dg z :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hg_conv
      (hg_smooth.hasFDerivAt z)).mp
      ((eq_variableMetricProx_smul_inv_iff_mem_subdifferential hH hγ hg_prop hg_epi hg_lsc).mp rfl)
  have hzT_eq : γ⁻¹ • H⁻¹.toEuclideanLin (yTilde - zTilde) = dg zTilde :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hg_conv
      (hg_smooth.hasFDerivAt zTilde)).mp
      ((eq_variableMetricProx_smul_inv_iff_mem_subdifferential hH hγ hg_prop hg_epi hg_lsc).mp rfl)
  have hinv_cancel (v : EuclideanSpace ℝ ι) : H.toEuclideanLin (H⁻¹.toEuclideanLin v) = v := by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hy_z : y - z = γ • H.toEuclideanLin (dg z) := by
    rw [← hinv_cancel (y - z), ← one_smul ℝ (H⁻¹.toEuclideanLin (y - z)),
      ← mul_inv_cancel₀ hγ.ne', ← smul_smul, hz_eq, map_smul]
  have hyT_zT : yTilde - zTilde = γ • H.toEuclideanLin (dg zTilde) := by
    rw [← hinv_cancel (yTilde - zTilde), ← one_smul ℝ (H⁻¹.toEuclideanLin (yTilde - zTilde)),
      ← mul_inv_cancel₀ hγ.ne', ← smul_smul, hzT_eq, map_smul]
  have hy_diff : y - yTilde = (z - zTilde) + γ • H.toEuclideanLin (dg z - dg zTilde) := by
    rw [show y - yTilde = (z - zTilde) + ((y - z) - (yTilde - zTilde)) by abel, hy_z, hyT_zT,
      ← smul_sub, map_sub]
  have hH_norm : ‖H‖ = σMax := hH.posSemidef.l2_opNorm_eq_maxEigenvalue
  have hσ_nonneg : 0 ≤ σMax := hH_norm ▸ norm_nonneg H
  calc ‖y - yTilde‖
      ≤ ‖z - zTilde‖ + ‖γ • H.toEuclideanLin (dg z - dg zTilde)‖ :=
        hy_diff ▸ norm_add_le _ _
    _ = ‖z - zTilde‖ + γ * ‖H.toEuclideanLin (dg z - dg zTilde)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ.le]
    _ ≤ ‖z - zTilde‖ + γ * (‖H‖ * ‖dg z - dg zTilde‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le H _) hγ.le)
    _ ≤ ‖z - zTilde‖ + γ * (σMax * (Lg * ‖z - zTilde‖)) := by
        rw [hH_norm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hg_smooth.lipschitz z zTilde) hσ_nonneg) hγ.le)
    _ = (1 + γ * Lg * σMax) * ‖z - zTilde‖ := by ring

/-- **Condition-ratio inverse-Lipschitz bound (Lemma 6, Eq. (32)):** with
`σMin = hH.isHermitian.minEigenvalue` and `σMax = hH.isHermitian.maxEigenvalue`,
`‖y - yTilde‖ ≤ (σMax / σMin + γ * Lg * σMax) *
‖prox_{γ⁻¹ • H⁻¹, g}(y) - prox_{γ⁻¹ • H⁻¹, g}(yTilde)‖`. -/
theorem norm_sub_le_cond_add_mul_norm_variableMetricProx_sub [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {γ Lg : ℝ} (hγ : 0 < γ)
    {gReal : EuclideanSpace ℝ ι → ℝ} {dg : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_conv : ConvexOn ℝ univ gReal) (hg_smooth : TauCeti.HasLipschitzGrad Lg gReal dg)
    (y yTilde : EuclideanSpace ℝ ι) :
    let g : EuclideanSpace ℝ ι → EReal := fun x ↦ (gReal x : EReal)
    let σMin := hH.isHermitian.minEigenvalue; let σMax := hH.isHermitian.maxEigenvalue
    ‖y - yTilde‖ ≤ (σMax / σMin + γ * Lg * σMax) *
      ‖TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g y -
        TauCeti.variableMetricProx (γ⁻¹ • H⁻¹) g yTilde‖ := by
  intro g σMin σMax
  have h1le : 1 ≤ σMax / σMin :=
    (one_le_div hH.minEigenvalue_pos).mpr hH.isHermitian.minEigenvalue_le_maxEigenvalue
  exact (norm_sub_le_one_add_mul_norm_variableMetricProx_sub hH hγ hg_conv hg_smooth
    y yTilde).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end PropertiesOfProx

/-! ### Block Firm Nonexpansiveness -/

section BlockFirmNonexpansive

section BlockSeparableDef

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

/-- A functional `g : EuclideanSpace ℝ ι → EReal` has *block-separable subdifferentials* along a
coordinate partition `blockOf : ι → β` if its subdifferential is monotone on every individual
coordinate block `b : β`. -/
def IsBlockSeparableSubdiff (blockOf : ι → β) (g : EuclideanSpace ℝ ι → EReal) : Prop :=
  ∀ ⦃z zTilde u uTilde : EuclideanSpace ℝ ι⦄,
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z →
    uTilde ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g zTilde →
    ∀ b : β, 0 ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b),
      (z c - zTilde c) * (u c - uTilde c)

/-- Unfolded definition of `IsBlockSeparableSubdiff`. -/
theorem isBlockSeparableSubdiff_def (blockOf : ι → β) (g : EuclideanSpace ℝ ι → EReal) :
    IsBlockSeparableSubdiff blockOf g = ∀ ⦃z zTilde u uTilde : EuclideanSpace ℝ ι⦄,
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z →
      uTilde ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g zTilde →
      ∀ b : β, 0 ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b),
        (z c - zTilde c) * (u c - uTilde c) := rfl

@[simp, grind =]
theorem isBlockSeparableSubdiff_iff {blockOf : ι → β} {g : EuclideanSpace ℝ ι → EReal} :
    IsBlockSeparableSubdiff blockOf g ↔ ∀ ⦃z zTilde u uTilde : EuclideanSpace ℝ ι⦄,
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g z →
      uTilde ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g zTilde →
      ∀ b : β, 0 ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b),
        (z c - zTilde c) * (u c - uTilde c) := Iff.rfl

end BlockSeparableDef

section BlockSeparableSum

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Any functional expressible as a coordinate-block sum `g x = ∑ b : β, gBlock b (P_{b} x)` where
each `gBlock b` never takes `⊥` satisfies `IsBlockSeparableSubdiff blockOf g`. -/
theorem isBlockSeparableSubdiff_of_sum (blockOf : ι → β)
    {gBlock : β → EuclideanSpace ℝ ι → EReal} (hbot : ∀ b x, gBlock b x ≠ ⊥)
    {g : EuclideanSpace ℝ ι → EReal}
    (hg_eq : ∀ x, g x = ∑ b : β, gBlock b
      ((Matrix.diagonal (fun c ↦ if blockOf c = b then (1 : ℝ) else 0)).toEuclideanLin x)) :
    IsBlockSeparableSubdiff blockOf g := by
  rw [isBlockSeparableSubdiff_iff]
  intro z zTilde u uTilde hu huTilde b₀
  let P (b : β) : Matrix ι ι ℝ :=
    Matrix.diagonal (fun c ↦ if blockOf c = b then (1 : ℝ) else 0)
  let splice (v w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun c ↦ if blockOf c = b₀ then w c else v c)
  have hproj_eq (v w : EuclideanSpace ℝ ι) (b : β) :
      (P b).toEuclideanLin (splice v w) =
        if b = b₀ then (P b).toEuclideanLin w else (P b).toEuclideanLin v := by
    split_ifs with hbb
    · subst hbb; ext c
      simp only [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, splice]
      by_cases hc : blockOf c = b <;> simp [hc]
    · ext c
      simp only [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, splice]
      by_cases hc : blockOf c = b
      · simp [hc, hbb]
      · simp [hc]
  have hz_top : g z ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hu
  have hzT_top : g zTilde ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) huTilde
  have hterm_ne_top (x : EuclideanSpace ℝ ι) (hx : g x ≠ ⊤) (b : β) :
      gBlock b ((P b).toEuclideanLin x) ≠ ⊤ := fun htop ↦ hx <| by
    rw [hg_eq x]; change (∑ a : β, gBlock a ((P a).toEuclideanLin x)) = ⊤
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), htop]
    exact EReal.top_add_of_ne_bot (Finset.sum_induction _ (· ≠ ⊥)
      (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.mpr ⟨h₁, h₂⟩) EReal.zero_ne_bot fun a _ ↦ hbot a _)
  have hsplice_ne_top (v w : EuclideanSpace ℝ ι) (hv : g v ≠ ⊤) (hw : g w ≠ ⊤) :
      g (splice v w) ≠ ⊤ := by
    rw [hg_eq (splice v w)]
    exact Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ↦ EReal.add_ne_top) EReal.zero_ne_top fun b _ ↦ by
      change gBlock b ((P b).toEuclideanLin (splice v w)) ≠ ⊤
      rw [hproj_eq v w b]; split_ifs
      · exact hterm_ne_top w hw b
      · exact hterm_ne_top v hv b
  have toReal_sum_eq (x : EuclideanSpace ℝ ι) (hx : g x ≠ ⊤) :
      (g x).toReal = ∑ b : β, (gBlock b ((P b).toEuclideanLin x)).toReal := by
    have hcoe : ((∑ b : β, (gBlock b ((P b).toEuclideanLin x)).toReal : ℝ) : EReal) = g x := by
      rw [hg_eq x]
      change ((∑ b : β, (gBlock b ((P b).toEuclideanLin x)).toReal : ℝ) : EReal) =
        ∑ b : β, gBlock b ((P b).toEuclideanLin x)
      have hgen : ∀ s : Finset β,
          ((∑ b ∈ s, (gBlock b ((P b).toEuclideanLin x)).toReal : ℝ) : EReal) =
            ∑ b ∈ s, gBlock b ((P b).toEuclideanLin x) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, ih,
            EReal.coe_toReal (hterm_ne_top x hx b) (hbot b _)]
      exact hgen Finset.univ
    rw [← hcoe, EReal.toReal_coe]
  have hdiff (v w : EuclideanSpace ℝ ι) :
      (∑ b : β, (gBlock b ((P b).toEuclideanLin (splice v w))).toReal) -
        (∑ b : β, (gBlock b ((P b).toEuclideanLin v)).toReal) =
      (gBlock b₀ ((P b₀).toEuclideanLin w)).toReal -
        (gBlock b₀ ((P b₀).toEuclideanLin v)).toReal := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
    have hzero : ∑ b ∈ Finset.univ.erase b₀,
        ((gBlock b ((P b).toEuclideanLin (splice v w))).toReal -
          (gBlock b ((P b).toEuclideanLin v)).toReal) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [hproj_eq v w b, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hb),
          sub_self]
    rw [hzero, add_zero, hproj_eq v w b₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hin (v w q : EuclideanSpace ℝ ι) :
      innerₗ (EuclideanSpace ℝ ι) (splice v w - v) q =
        ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b₀), (w c - v c) * q c := by
    rw [innerₗ_apply_apply, PiLp.inner_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [PiLp.sub_apply, splice, RCLike.inner_apply, conj_trivial]; split_ifs <;> ring
  have hsub1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hu
    (hsplice_ne_top z zTilde hz_top hzT_top)
  have hsub2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) huTilde
    (hsplice_ne_top zTilde z hzT_top hz_top)
  rw [toReal_sum_eq z hz_top,
    toReal_sum_eq (splice z zTilde) (hsplice_ne_top z zTilde hz_top hzT_top), hin] at hsub1
  rw [toReal_sum_eq zTilde hzT_top,
    toReal_sum_eq (splice zTilde z) (hsplice_ne_top zTilde z hzT_top hz_top), hin] at hsub2
  have hsum_in :
      (∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b₀), (z c - zTilde c) * (u c - uTilde c)) =
        -(∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b₀), (zTilde c - z c) * u c) -
          (∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b₀), (z c - zTilde c) * uTilde c) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  linarith [hdiff z zTilde, hdiff zTilde z]

end BlockSeparableSum

section BlockNonexpansiveTheorems

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- **Block firm nonexpansiveness for positive block-diagonal scaling metrics.** Let
`D = Matrix.diagonal (fun c ↦ d (blockOf c))` with `∀ b, 0 < d b` and `0 < γ`, and let `g` be a
proper lower-semicontinuous functional with convex real epigraph satisfying
`IsBlockSeparableSubdiff blockOf g`. Then for any `A : Finset β` with
`P_A = Matrix.diagonal (fun c ↦ if blockOf c ∈ A then 1 else 0)`,
`z = TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g x`, and
`zTilde = TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g xTilde`,
`‖P_A.toEuclideanLin (z - zTilde)‖ ^ 2 ≤ ⟪P_A.toEuclideanLin (z - zTilde),
P_A.toEuclideanLin (x - xTilde)⟫_ℝ`. -/
theorem norm_blockProj_variableMetricProx_sub_sq_le_inner_blockDiag
    {blockOf : ι → β} {d : β → ℝ} (hd : ∀ b, 0 < d b) {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hsep : IsBlockSeparableSubdiff blockOf g)
    (A : Finset β) (x xTilde : EuclideanSpace ℝ ι) :
    let D : Matrix ι ι ℝ := Matrix.diagonal (fun c ↦ d (blockOf c))
    let PA : Matrix ι ι ℝ := Matrix.diagonal (fun c ↦ if blockOf c ∈ A then (1 : ℝ) else 0)
    let z := TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g x
    let zTilde := TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g xTilde
    ‖PA.toEuclideanLin (z - zTilde)‖ ^ 2 ≤
      ⟪PA.toEuclideanLin (z - zTilde), PA.toEuclideanLin (x - xTilde)⟫_ℝ := by
  intro D PA z zTilde
  have hD : D.PosDef := Matrix.PosDef.diagonal fun c ↦ hd (blockOf c)
  have hz := (eq_variableMetricProx_smul_inv_iff_mem_subdifferential hD hγ hg hconv hlsc).mp
    (rfl : z = _)
  have hzT := (eq_variableMetricProx_smul_inv_iff_mem_subdifferential hD hγ hg hconv hlsc).mp
    (rfl : zTilde = _)
  have hDinv : D⁻¹ = Matrix.diagonal (fun c ↦ (d (blockOf c))⁻¹) :=
    diagonal_pos_inv fun c ↦ hd (blockOf c)
  have hblock (b : β) :
      0 ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b),
        (z c - zTilde c) * ((x c - z c) - (xTilde c - zTilde c)) := by
    have hmon := hsep hz hzT b
    have heq : (∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b), (z c - zTilde c) *
        ((γ⁻¹ • D⁻¹.toEuclideanLin (x - z)) c - (γ⁻¹ • D⁻¹.toEuclideanLin (xTilde - zTilde)) c)) =
        (γ⁻¹ * (d b)⁻¹) * ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b),
          (z c - zTilde c) * ((x c - z c) - (xTilde c - zTilde c)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp only [hDinv, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, PiLp.sub_apply, (Finset.mem_filter.mp hc).2]; ring
    rw [heq] at hmon
    exact nonneg_of_mul_nonneg_right hmon (mul_pos (inv_pos.mpr hγ) (inv_pos.mpr (hd b)))
  have hsumA : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c ∈ A),
      (z c - zTilde c) * ((x c - z c) - (xTilde c - zTilde c)) := by
    have h0 : 0 ≤ ∑ b ∈ A, ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c = b),
        (z c - zTilde c) * ((x c - z c) - (xTilde c - zTilde c)) :=
      Finset.sum_nonneg fun b _ ↦ hblock b
    rwa [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
      hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)),
      show A.biUnion (fun b ↦ Finset.univ.filter (fun c ↦ blockOf c = b)) =
        Finset.univ.filter (fun c ↦ blockOf c ∈ A) by
        ext c; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hca⟩ ↦ hca ▸ ha, fun hcA ↦ ⟨blockOf c, hcA, rfl⟩⟩] at h0
  have hnorm_eq : ‖PA.toEuclideanLin (z - zTilde)‖ ^ 2 =
      ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c ∈ A), (z c - zTilde c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [PA, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
  have hinner_eq : ⟪PA.toEuclideanLin (z - zTilde), PA.toEuclideanLin (x - xTilde)⟫_ℝ =
      ∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c ∈ A), (z c - zTilde c) * (x c - xTilde c) := by
    rw [PiLp.inner_apply, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [PA, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; split_ifs <;> ring
  rw [hnorm_eq, hinner_eq]
  have hsplit : (∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c ∈ A),
      (z c - zTilde c) * ((x c - z c) - (xTilde c - zTilde c))) =
      (∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c ∈ A), (z c - zTilde c) * (x c - xTilde c)) -
        (∑ c ∈ Finset.univ.filter (fun c ↦ blockOf c ∈ A), (z c - zTilde c) ^ 2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  linarith

/-- **Unweighted block firm nonexpansiveness (Lemma 7):** for `0 < γ`
and proper convex lower-semicontinuous `g` with `IsBlockSeparableSubdiff blockOf g`,
`‖P_A.toEuclideanLin (z - zTilde)‖ ^ 2 ≤ ⟪P_A.toEuclideanLin (z - zTilde),
P_A.toEuclideanLin (x - xTilde)⟫_ℝ` where `z = TauCeti.variableMetricProx (γ⁻¹ • 1) g x` and
`zTilde = TauCeti.variableMetricProx (γ⁻¹ • 1) g xTilde`. -/
theorem norm_blockProj_variableMetricProx_sub_sq_le_inner
    {blockOf : ι → β} {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hsep : IsBlockSeparableSubdiff blockOf g)
    (A : Finset β) (x xTilde : EuclideanSpace ℝ ι) :
    let PA : Matrix ι ι ℝ := Matrix.diagonal (fun c ↦ if blockOf c ∈ A then (1 : ℝ) else 0)
    let z := TauCeti.variableMetricProx (γ⁻¹ • (1 : Matrix ι ι ℝ)) g x
    let zTilde := TauCeti.variableMetricProx (γ⁻¹ • (1 : Matrix ι ι ℝ)) g xTilde
    ‖PA.toEuclideanLin (z - zTilde)‖ ^ 2 ≤
      ⟪PA.toEuclideanLin (z - zTilde), PA.toEuclideanLin (x - xTilde)⟫_ℝ := by
  have hd1 : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = (1 : Matrix ι ι ℝ) := Matrix.diagonal_one
  have h1inv : ((1 : Matrix ι ι ℝ)⁻¹) = 1 := by
    simpa only [Matrix.mul_one] using Matrix.nonsing_inv_mul (1 : Matrix ι ι ℝ) (by simp)
  simpa only [hd1, h1inv] using norm_blockProj_variableMetricProx_sub_sq_le_inner_blockDiag
    (blockOf := blockOf) (d := fun _ : β ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) hγ hg hconv hlsc hsep
    A x xTilde

/-- **Block nonexpansiveness for positive block-diagonal scaling metrics:**
`‖P_A.toEuclideanLin (z - zTilde)‖ ≤ ‖P_A.toEuclideanLin (x - xTilde)‖`. -/
theorem norm_blockProj_variableMetricProx_sub_le_blockDiag
    {blockOf : ι → β} {d : β → ℝ} (hd : ∀ b, 0 < d b) {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ ι → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hsep : IsBlockSeparableSubdiff blockOf g)
    (A : Finset β) (x xTilde : EuclideanSpace ℝ ι) :
    let D : Matrix ι ι ℝ := Matrix.diagonal (fun c ↦ d (blockOf c))
    let PA : Matrix ι ι ℝ := Matrix.diagonal (fun c ↦ if blockOf c ∈ A then (1 : ℝ) else 0)
    ‖PA.toEuclideanLin (TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g x -
        TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g xTilde)‖ ≤
      ‖PA.toEuclideanLin (x - xTilde)‖ := by
  intro D PA
  have hfne := norm_blockProj_variableMetricProx_sub_sq_le_inner_blockDiag hd hγ hg hconv hlsc
    hsep A x xTilde
  dsimp only at hfne
  have hcs := hfne.trans (real_inner_le_norm _ _)
  set u := PA.toEuclideanLin (TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g x -
    TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g xTilde)
  by_cases h0 : ‖u‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hcs)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end BlockNonexpansiveTheorems

end BlockFirmNonexpansive

end Papers.arxiv_1806_07294

end

end
