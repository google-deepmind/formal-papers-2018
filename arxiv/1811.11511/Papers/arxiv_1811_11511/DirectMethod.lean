module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang and Shiqing Zhang,
   "A note on an Counter Example of Dacorogna", arXiv:1811.11511 (v1),
   https://arxiv.org/abs/1811.11511. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.WkpReflexive
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Reflexivity, Eberlein–Šmulian Weak Sequential Compactness, and the Direct Method

This module formalizes Section 1 of Yan Tang and Shiqing Zhang, *"A note on an Counter Example of
Dacorogna"* (`arXiv:1811.11511v1`), covering:

1. Background results on finite-dimensional normed spaces (completeness, reflexivity, and
   Heine–Borel compactness of bounded closed subsets) and infinite-dimensional function spaces
   (reflexivity of $L^p(\Omega)$ and $W^{1,p}(\Omega)$ for $1 < p < \infty$, contrasted with
   non-reflexivity of $C(\Omega)$ on an infinite compact metric space $\Omega$).
2. The Eberlein–Šmulian reflexivity theorem characterizing reflexive normed spaces by weak
   sequential compactness of bounded sequences, alongside a concrete counterexample in
   $\ell^2(\mathbb{N}, \mathbb{R})$ and the sharp finite-dimensionality characterization for the
   literal norm-subsequence reading.
3. Topological weak closedness (`IsWeakClosed`), norm coercivity on subsets
   (`IsCoerciveOn`), topological weak lower semicontinuity on subsets
   (`IsWeakLowerSemicontinuous`), the existence of minimizers in reflexive normed
   spaces via the direct method of the calculus of variations, and a concrete infinite-dimensional
   witness on an unbounded affine hyperplane in $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

* Finite-dimensional and function-space reflexivity background
  (in `namespace Papers.arxiv_1811_11511`):
  `completeSpace_and_surjective_inclusionInDoubleDual_of_finiteDimensional`,
  `completeSpace_and_surjective_inclusionInDoubleDual_real_of_finiteDimensional`,
  `isCompact_of_isBounded_of_isClosed_of_finiteDimensional`,
  `isCompact_of_isBounded_of_isClosed_of_finiteDimensional_real`,
  `completeSpace_and_surjective_inclusionInDoubleDual_Lp`,
  `completeSpace_and_surjective_inclusionInDoubleDual_Wkp_one`,
  `completeSpace_and_not_surjective_inclusionInDoubleDual_continuousMap`.
* Eberlein–Šmulian reflexivity theorem and norm-subsequence analysis:
  `surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace`,
  `complete_and_surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace`
  (and `ℝ` specializations `surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace_real`,
  `complete_and_surjective_inclusionInDoubleDual_real_iff_tendsto_subseq_weak`),
  `ellTwoUnitBasis`, `ellTwoUnitBasis_def`, `ellTwoUnitBasis_apply_self`,
  `ellTwoUnitBasis_apply_of_ne`, `inner_ellTwoUnitBasis_left`, `inner_ellTwoUnitBasis_self`,
  `inner_ellTwoUnitBasis_of_ne`, `norm_ellTwoUnitBasis`, `norm_ellTwoUnitBasis_sub_of_ne`,
  `dist_ellTwoUnitBasis_of_ne`,
  `surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq`,
  `finiteDimensional_iff_forall_isBounded_tendsto_subseq`.
* Direct method predicates and existence theorems:
  `IsWeakClosed`, `isWeakClosed_def`, `isWeakClosed_iff`, `IsWeakClosed.isClosed`,
  `IsWeakClosed.isWeakSeqClosed`, `isWeakClosed_of_isClosed_of_convex`, `isWeakClosed_hyperplane`,
  `IsCoerciveOn`, `isCoerciveOn_def`, `isCoerciveOn_iff`,
  `isCoerciveOn_iff_forall_exists_norm_ge`, `isCoerciveOn_iff_forall_isBounded_sublevel`,
  `isCoerciveOn_restrict_iff_isNormCoerciveOn`, `isCoerciveOn_norm`,
  `IsWeakLowerSemicontinuous`, `isWeakLowerSemicontinuous_def`, `isWeakLowerSemicontinuous_iff`,
  `IsWeakLowerSemicontinuous.le_liminf_of_tendsto_toWeakSpace`,
  `isWeakLowerSemicontinuous_of_convex_epigraph`, `isWeakLowerSemicontinuous_norm`,
  `exists_isMinOn_and_eq_iInf_of_surjective_inclusionInDoubleDual`,
  `exists_eq_iInf_and_mem_real_of_reflexive`,
  `exists_isMinOn_real_of_surjective_inclusionInDoubleDual`,
  `ellTwo_hyperplane_directMethod_witness`.

## Source correspondence

Reference: `Tang-Zhang.tex` (`arXiv:1811.11511v1`), Section 1:

* Section 1, line 67 (finite-dimensional reflexivity and compactness; reflexivity of $L^p(\Omega)$
  and $W^{1,p}(\Omega)$ for $1 < p < \infty$; non-reflexivity of $C(\Omega)$):
  `completeSpace_and_surjective_inclusionInDoubleDual_of_finiteDimensional`,
  `isCompact_of_isBounded_of_isClosed_of_finiteDimensional`,
  `completeSpace_and_surjective_inclusionInDoubleDual_Lp`,
  `completeSpace_and_surjective_inclusionInDoubleDual_Wkp_one`,
  `completeSpace_and_not_surjective_inclusionInDoubleDual_continuousMap`.
* Section 1, line 71 (Theorem 1.1, Eberlein–Šmulian reflexivity characterization):
  `surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace`,
  `complete_and_surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace`
  (with norm-subsequence analysis
  `surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq` and
  `finiteDimensional_iff_forall_isBounded_tendsto_subseq`).
* Section 1, lines 75–78 (Theorem 1.2, direct method existence of minimizers on weakly closed
  subsets of reflexive spaces):
  `IsWeakClosed`, `IsCoerciveOn`, `IsWeakLowerSemicontinuous`,
  `exists_isMinOn_and_eq_iInf_of_surjective_inclusionInDoubleDual`,
  `exists_eq_iInf_and_mem_real_of_reflexive`,
  `exists_isMinOn_real_of_surjective_inclusionInDoubleDual`,
  `ellTwo_hyperplane_directMethod_witness`.

## Formalization notes

* Section 1, Theorem 1.1, line 71 (`arXiv:1811.11511v1`): the statement writes *"The normed vector
  space $X$ is reflexive if and only if any bounded sequence in $X$ has a convergence subsequence"*,
  omitting the qualifier *"weakly"* before *"convergence subsequence"*. Under the literal norm
  topology reading, the orthonormal unit basis sequence `ellTwoUnitBasis` in the reflexive Hilbert
  space $\ell^2(\mathbb{N}, \mathbb{R})$ is bounded (`‖e_n‖ = 1`) yet satisfies `‖e_n - e_m‖ = √2`
  for `n ≠ m`, so it admits no norm-convergent subsequence
  (`surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq`); indeed, a real normed
  space satisfies the literal norm-subsequence property if and only if it is finite-dimensional
  (`finiteDimensional_iff_forall_isBounded_tendsto_subseq`). With weak convergence restored, the
  intended Eberlein–Šmulian characterization holds for every normed space
  (`surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace`).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1811_11511

/-! ### Section 1, Line 67: Finite-dimensional and function-space reflexivity background -/

section Background

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` is complete and reflexive (a reflexive
Banach space). -/
theorem completeSpace_and_surjective_inclusionInDoubleDual_of_finiteDimensional
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    CompleteSpace X ∧ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
  ⟨FiniteDimensional.completeSpace 𝕜 X,
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩

/-- Real-scalar specialization: every finite-dimensional real normed space is a reflexive Banach
space. -/
theorem completeSpace_and_surjective_inclusionInDoubleDual_real_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    CompleteSpace X ∧ Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
  completeSpace_and_surjective_inclusionInDoubleDual_of_finiteDimensional

/-- Every bounded and closed subset of a finite-dimensional normed space over `ℝ` or `ℂ` is
compact. -/
theorem isCompact_of_isBounded_of_isClosed_of_finiteDimensional
    (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] {S : Set X} (hS_bdd : IsBounded S) (hS_closed : IsClosed S) :
    IsCompact S := by
  have : ProperSpace X := FiniteDimensional.proper 𝕜 X
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

/-- Real-scalar specialization: every bounded and closed subset of a finite-dimensional real normed
space is compact. -/
theorem isCompact_of_isBounded_of_isClosed_of_finiteDimensional_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} (hS_bdd : IsBounded S) (hS_closed : IsClosed S) : IsCompact S :=
  isCompact_of_isBounded_of_isClosed_of_finiteDimensional ℝ hS_bdd hS_closed

/-- For `1 < p < ∞`, the Lebesgue space `Lp F p μ` valued in any finite-dimensional real normed
space `F` (in particular `F = ℝ`) is a reflexive Banach space. -/
theorem completeSpace_and_surjective_inclusionInDoubleDual_Lp
    {Ω F : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    CompleteSpace (MeasureTheory.Lp F p μ) ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (MeasureTheory.Lp F p μ)) := by
  have hsurj :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional
      (F := F) (μ := μ) hp hp_top
  exact ⟨TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hsurj, hsurj⟩

/-- For `1 < p < ∞`, the first-order Sobolev space `W^{1,p}(Ω, μ)` (`TauCeti.Wkp μ Ω p 1`) on an
open subset `Ω` of a finite-dimensional Euclidean space `E` is a reflexive Banach space. -/
theorem completeSpace_and_surjective_inclusionInDoubleDual_Wkp_one
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    (Ω : TopologicalSpace.Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    CompleteSpace (TauCeti.Wkp μ Ω p 1) ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.Wkp μ Ω p 1)) := by
  have hsurj := TauCeti.Wkp.surjective_inclusionInDoubleDual (mu := μ) (Omega := Ω) hp hp_top 1
  exact ⟨TauCeti.Wkp.instCompleteSpace 1, hsurj⟩

/-- On any infinite compact metric space `Ω`, the Banach space `C(Ω, ℝ)` of continuous real-valued
functions is complete under the supremum norm yet fails to be reflexive. -/
theorem completeSpace_and_not_surjective_inclusionInDoubleDual_continuousMap
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Infinite Ω] :
    CompleteSpace C(Ω, ℝ) ∧ ¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ C(Ω, ℝ)) := by
  let _ : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  exact ⟨inferInstance, MeasureTheory.not_surjective_inclusionInDoubleDual_continuousMap⟩

end Background

/-! ### Section 1, Line 71: Eberlein–Šmulian reflexivity theorem and norm-subsequence sharpness -/

section EberleinSmulian

/-- **Eberlein–Šmulian reflexivity theorem**: a normed vector space `X` over `ℝ` or `ℂ` is reflexive
if and only if every norm-bounded sequence in `X` admits a weakly convergent subsequence. Neither
completeness nor separability of `X` is assumed. -/
theorem surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ↔
      ∀ u : ℕ → X, IsBounded (range u) →
        ∃ x : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun n ↦ toWeakSpace 𝕜 X (u (σ n))) atTop (𝓝 (toWeakSpace 𝕜 X x)) := by
  refine ⟨fun hX u hu ↦ TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX hu)
    (fun n ↦ mem_range_self n), fun hseq ↦ ?_⟩
  have hrel : IsCompact (closure (toWeakSpace 𝕜 X '' closedBall (0 : X) 1)) :=
    TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun u hu ↦
      hseq u (isBounded_closedBall.subset (range_subset_iff.mpr hu))
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := .of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ X := NormedSpace.toLocallyConvexSpace' 𝕜
  have hball : IsCompact (toWeakSpace 𝕜 X '' closedBall (0 : X) 1) := by
    rwa [← (convex_closedBall (0 : X) 1).toWeakSpace_closure 𝕜, isClosed_closedBall.closure_eq]
      at hrel
  exact TauCeti.surjective_inclusionInDoubleDual_of_isCompact_toWeakSpace_closedBall hball

/-- A normed vector space `X` over `ℝ` or `ℂ` is a reflexive Banach space (complete and reflexive)
if and only if every norm-bounded sequence in `X` admits a weakly convergent subsequence. -/
theorem complete_and_surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (CompleteSpace X ∧ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) ↔
      ∀ u : ℕ → X, IsBounded (range u) →
        ∃ x : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun n ↦ toWeakSpace 𝕜 X (u (σ n))) atTop (𝓝 (toWeakSpace 𝕜 X x)) := by
  rw [← surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace]
  exact ⟨And.right, fun hX ↦ ⟨TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hX, hX⟩⟩

/-- Real-scalar Eberlein–Šmulian reflexivity theorem: a real normed vector space `X` is reflexive
if and only if every norm-bounded sequence in `X` admits a weakly convergent subsequence. -/
theorem surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace_real
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ↔
      ∀ u : ℕ → X, IsBounded (range u) →
        ∃ x : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun n ↦ toWeakSpace ℝ X (u (σ n))) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace

/-- Real-scalar Eberlein–Šmulian characterization of reflexive Banach spaces: a real normed vector
space `X` is a reflexive Banach space if and only if every norm-bounded sequence in `X` has a
weakly convergent subsequence. -/
theorem complete_and_surjective_inclusionInDoubleDual_real_iff_tendsto_subseq_weak
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (CompleteSpace X ∧ Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) ↔
      ∀ u : ℕ → X, IsBounded (range u) →
        ∃ x : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun n ↦ toWeakSpace ℝ X (u (σ n))) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  complete_and_surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace

/-- The `n`-th standard unit basis vector `e_n = lp.single 2 n 1` in the real Hilbert sequence
space `ℓ²(ℕ, ℝ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def ellTwoUnitBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

/-- Definitional unfolding of `ellTwoUnitBasis n` as `lp.single 2 n (1 : ℝ)`. -/
theorem ellTwoUnitBasis_def (n : ℕ) : ellTwoUnitBasis n = lp.single 2 n (1 : ℝ) := by
  rw [ellTwoUnitBasis]

@[simp, grind =]
theorem ellTwoUnitBasis_apply_self (n : ℕ) : (ellTwoUnitBasis n : ℕ → ℝ) n = 1 := by
  rw [ellTwoUnitBasis_def, lp.single_apply, Pi.single_eq_same]

theorem ellTwoUnitBasis_apply_of_ne {n m : ℕ} (hnm : n ≠ m) :
    (ellTwoUnitBasis n : ℕ → ℝ) m = 0 := by
  rw [ellTwoUnitBasis_def, lp.single_apply, Pi.single_eq_of_ne hnm.symm]

@[simp, grind =]
theorem inner_ellTwoUnitBasis_left (n : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ (ellTwoUnitBasis n) u = u n := by
  rw [ellTwoUnitBasis_def, lp.inner_single_left, real_inner_eq_re_inner ℝ, RCLike.inner_apply,
    conj_trivial, mul_one, RCLike.re_to_real]

@[grind =]
theorem inner_ellTwoUnitBasis_self (n : ℕ) :
    inner ℝ (ellTwoUnitBasis n) (ellTwoUnitBasis n) = 1 := by
  rw [inner_ellTwoUnitBasis_left, ellTwoUnitBasis_apply_self]

theorem inner_ellTwoUnitBasis_of_ne {n m : ℕ} (hnm : n ≠ m) :
    inner ℝ (ellTwoUnitBasis n) (ellTwoUnitBasis m) = 0 := by
  rw [inner_ellTwoUnitBasis_left, ellTwoUnitBasis_apply_of_ne hnm.symm]

@[simp, grind =]
theorem norm_ellTwoUnitBasis (n : ℕ) : ‖ellTwoUnitBasis n‖ = 1 := by
  rw [ellTwoUnitBasis_def, lp.norm_single two_pos, norm_one]

@[grind =]
theorem norm_ellTwoUnitBasis_sub_of_ne {n m : ℕ} (hnm : n ≠ m) :
    ‖ellTwoUnitBasis n - ellTwoUnitBasis m‖ = Real.sqrt 2 := by
  have hsq : ‖ellTwoUnitBasis n - ellTwoUnitBasis m‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_ellTwoUnitBasis, norm_ellTwoUnitBasis,
      inner_ellTwoUnitBasis_of_ne hnm]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

@[grind =]
theorem dist_ellTwoUnitBasis_of_ne {n m : ℕ} (hnm : n ≠ m) :
    dist (ellTwoUnitBasis n) (ellTwoUnitBasis m) = Real.sqrt 2 := by
  rw [dist_eq_norm, norm_ellTwoUnitBasis_sub_of_ne hnm]

/-- **Counterexample to the literal norm-convergence reading**: the Hilbert sequence space
`ℓ²(ℕ, ℝ)` is reflexive and the unit basis sequence `ellTwoUnitBasis` is norm-bounded, yet no
subsequence of `ellTwoUnitBasis` converges in norm. -/
theorem surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      IsBounded (range ellTwoUnitBasis) ∧
      ¬ ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n ↦ ellTwoUnitBasis (σ n)) atTop (𝓝 x) := by
  refine ⟨TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace,
    isBounded_iff_forall_norm_le.mpr ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (norm_ellTwoUnitBasis n).le⟩,
    fun ⟨x, σ, hσ, hlim⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have hlt : dist (ellTwoUnitBasis (σ N)) (ellTwoUnitBasis (σ (N + 1))) < 1 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_ellTwoUnitBasis_of_ne (hσ (Nat.lt_succ_self N)).ne] at hlt
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact hlt.not_gt hgt

/-- **Sharp characterization of the literal norm-subsequence property**: a real normed vector space
`X` (in particular any real Banach space) satisfies that every norm-bounded sequence has a
norm-convergent subsequence if and only if `X` is finite-dimensional. -/
theorem finiteDimensional_iff_forall_isBounded_tendsto_subseq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    FiniteDimensional ℝ X ↔
      ∀ u : ℕ → X, IsBounded (range u) →
        ∃ x : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n ↦ u (σ n)) atTop (𝓝 x) := by
  refine ⟨fun hfin u hu ↦ ?_, fun hseq ↦ ?_⟩
  · have hcomp : IsCompact (closure (range u)) :=
      isCompact_of_isBounded_of_isClosed_of_finiteDimensional_real hu.closure isClosed_closure
    obtain ⟨x, -, σ, hσ, hlim⟩ :=
      hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
    exact ⟨x, σ, hσ, hlim⟩
  · by_contra hinf
    obtain ⟨R, u, -, huR, hpair⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hinf
    have hbdd : IsBounded (range u) :=
      isBounded_iff_forall_norm_le.mpr ⟨R, fun _ ⟨n, hn⟩ ↦ hn ▸ huR n⟩
    obtain ⟨x, σ, hσ, hlim⟩ := hseq u hbdd
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
    have hlt : dist (u (σ N)) (u (σ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [dist_eq_norm] at hlt
    exact hlt.not_ge (hpair (hσ (Nat.lt_succ_self N)).ne)

end EberleinSmulian

/-! ### Section 1, Lines 75–78: Weak closedness, coercivity, weak LSC, and the direct method -/

section WeakClosed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A subset `M` of a real seminormed space `X` is weakly closed if its image in `WeakSpace ℝ X`
is closed in the weak topology. -/
def IsWeakClosed (M : Set X) : Prop :=
  IsClosed (toWeakSpace ℝ X '' M)

theorem isWeakClosed_def (M : Set X) :
    IsWeakClosed M ↔ IsClosed (toWeakSpace ℝ X '' M) :=
  Iff.rfl

@[simp, grind =]
theorem isWeakClosed_iff {M : Set X} :
    IsWeakClosed M ↔ IsClosed (toWeakSpace ℝ X '' M) :=
  Iff.rfl

/-- Every weakly closed subset of a real seminormed space is norm-closed. -/
theorem IsWeakClosed.isClosed {M : Set X} (hM : IsWeakClosed M) : IsClosed M := by
  have hpre : (toWeakSpaceCLM ℝ X) ⁻¹' (toWeakSpace ℝ X '' M) = M := by
    ext x
    simp [(toWeakSpace ℝ X).injective.mem_set_image]
  exact hpre ▸ hM.preimage (toWeakSpaceCLM ℝ X).continuous

/-- Every weakly closed subset of a real seminormed space is sequentially weakly closed. -/
theorem IsWeakClosed.isWeakSeqClosed {M : Set X} (hM : IsWeakClosed M) :
    TauCeti.IsWeakSeqClosed M := by
  rw [TauCeti.isWeakSeqClosed_iff]
  intro u x hu hlim
  have hmem : toWeakSpace ℝ X x ∈ toWeakSpace ℝ X '' M :=
    hM.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hu n))
  exact (toWeakSpace ℝ X).injective.mem_set_image.mp hmem

/-- **Mazur's theorem for sets**: every norm-closed convex subset of a real seminormed space is
weakly closed. -/
theorem isWeakClosed_of_isClosed_of_convex {M : Set X}
    (hM : IsClosed M) (hconv : Convex ℝ M) : IsWeakClosed M := by
  rw [isWeakClosed_iff, ← hM.closure_eq, hconv.toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- Every affine hyperplane `{x : X | ℓ x = c}` defined by a continuous linear functional
`ℓ : StrongDual ℝ X` and scalar `c : ℝ` is weakly closed. -/
theorem isWeakClosed_hyperplane (ℓ : StrongDual ℝ X) (c : ℝ) :
    IsWeakClosed {x : X | ℓ x = c} := by
  have hclosed : IsClosed {x : X | ℓ x = c} := isClosed_eq ℓ.continuous continuous_const
  have hconv : Convex ℝ {x : X | ℓ x = c} := fun x hx y hy a b _ _ hab ↦ by
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  exact isWeakClosed_of_isClosed_of_convex hclosed hconv

end WeakClosed

section Coercivity

variable {X : Type*} [SeminormedAddCommGroup X]

/-- An extended-real functional `f : M → EReal` on a subset `M ⊆ X` is coercive if `f(x) → +∞` as
`‖x‖ → +∞` in `M`, formalized via `Filter.comap (fun x : M ↦ ‖(x : X)‖) Filter.atTop`. Notice that
when `M` is norm-bounded, the comapped filter is `⊥`, so every functional on a bounded domain is
vacuously coercive. -/
def IsCoerciveOn {M : Set X} (f : M → EReal) : Prop :=
  Tendsto f (Filter.comap (fun x : M ↦ ‖(x : X)‖) atTop) (𝓝 (⊤ : EReal))

theorem isCoerciveOn_def {M : Set X} (f : M → EReal) :
    IsCoerciveOn f ↔ Tendsto f (Filter.comap (fun x : M ↦ ‖(x : X)‖) atTop) (𝓝 (⊤ : EReal)) :=
  Iff.rfl

@[simp, grind =]
theorem isCoerciveOn_iff {M : Set X} {f : M → EReal} :
    IsCoerciveOn f ↔ Tendsto f (Filter.comap (fun x : M ↦ ‖(x : X)‖) atTop) (𝓝 (⊤ : EReal)) :=
  Iff.rfl

/-- `f : M → EReal` is coercive if and only if for every real threshold `c : ℝ` there exists a
radius `R : ℝ` such that `(c : EReal) ≤ f x` whenever `x : M` satisfies `R ≤ ‖(x : X)‖`. -/
theorem isCoerciveOn_iff_forall_exists_norm_ge {M : Set X} {f : M → EReal} :
    IsCoerciveOn f ↔ ∀ c : ℝ, ∃ R : ℝ, ∀ x : M, R ≤ ‖(x : X)‖ → (c : EReal) ≤ f x := by
  rw [isCoerciveOn_def, tendsto_def]
  refine ⟨fun hf c ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨t, ht, hsub⟩ :=
      mem_comap.mp (hf (Ici (c : EReal)) (Ici_mem_nhds (EReal.coe_lt_top c)))
    obtain ⟨R, hR⟩ := mem_atTop_sets.mp ht
    exact ⟨R, fun x hx ↦ hsub (hR ‖(x : X)‖ hx)⟩
  · obtain ⟨c, hc⟩ := EReal.mem_nhds_top_iff.mp hs
    obtain ⟨R, hR⟩ := h (c + 1)
    refine mem_comap.mpr ⟨Ici R, Ici_mem_atTop R, fun x hx ↦ hc ?_⟩
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_one c)).trans_le (hR x hx)

/-- `f : M → EReal` is coercive if and only if every real sublevel `{x : M | f x ≤ c}` has a
norm-bounded image in `X`. -/
theorem isCoerciveOn_iff_forall_isBounded_sublevel {M : Set X} {f : M → EReal} :
    IsCoerciveOn f ↔ ∀ c : ℝ, IsBounded ((Subtype.val : M → X) '' {x : M | f x ≤ (c : EReal)}) := by
  rw [isCoerciveOn_iff_forall_exists_norm_ge]
  refine ⟨fun hf c ↦ ?_, fun hbdd c ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hf (c + 1)
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨x, hfx, rfl⟩
    by_contra! hgt
    have hle : ((c + 1 : ℝ) : EReal) ≤ (c : EReal) := (hR x hgt.le).trans hfx
    linarith [EReal.coe_le_coe_iff.mp hle]
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hbdd c)
    refine ⟨R + 1, fun x hx ↦ ?_⟩
    by_contra! hlt
    have hle : ‖(x : X)‖ ≤ R := hR (x : X) ⟨x, hlt.le, rfl⟩
    linarith

/-- For an ambient functional `φ : X → EReal`, coercivity of the domain restriction
`M.domRestrict φ` agrees with `TauCeti.IsNormCoerciveOn φ M`. -/
theorem isCoerciveOn_restrict_iff_isNormCoerciveOn {M : Set X} {φ : X → EReal} :
    IsCoerciveOn (M.domRestrict φ) ↔ TauCeti.IsNormCoerciveOn φ M := by
  rw [isCoerciveOn_iff_forall_isBounded_sublevel, TauCeti.isNormCoerciveOn_iff]
  refine forall_congr' fun c ↦ ?_
  have heq : (Subtype.val : M → X) '' {x : M | M.domRestrict φ x ≤ (c : EReal)} =
      {x ∈ M | φ x ≤ (c : EReal)} := by
    ext y
    simp [and_comm]
  rw [heq]

/-- The restricted norm functional `x ↦ (‖(x : X)‖ : EReal)` is coercive on every subset `M ⊆ X`. -/
theorem isCoerciveOn_norm (M : Set X) : IsCoerciveOn (fun x : M ↦ (‖(x : X)‖ : EReal)) :=
  isCoerciveOn_iff_forall_exists_norm_ge.mpr fun c ↦ ⟨c, fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx⟩

end Coercivity

section WeakLSC

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- An extended-real functional `f : M → EReal` on `M ⊆ X` is weakly lower semicontinuous if its
transport to the weak-topology subspace `toWeakSpace ℝ X '' M` is topologically lower
semicontinuous. -/
def IsWeakLowerSemicontinuous {M : Set X} (f : M → EReal) : Prop :=
  LowerSemicontinuous (f ∘ (Equiv.Set.image (toWeakSpace ℝ X) M (toWeakSpace ℝ X).injective).symm)

theorem isWeakLowerSemicontinuous_def {M : Set X} (f : M → EReal) :
    IsWeakLowerSemicontinuous f ↔
      LowerSemicontinuous
        (f ∘ (Equiv.Set.image (toWeakSpace ℝ X) M (toWeakSpace ℝ X).injective).symm) :=
  Iff.rfl

@[simp, grind =]
theorem isWeakLowerSemicontinuous_iff {M : Set X} {f : M → EReal} :
    IsWeakLowerSemicontinuous f ↔
      LowerSemicontinuous
        (f ∘ (Equiv.Set.image (toWeakSpace ℝ X) M (toWeakSpace ℝ X).injective).symm) :=
  Iff.rfl

/-- Sequential `liminf` inequality for a weakly lower semicontinuous functional `f : M → EReal`:
if `u : ℕ → M` converges weakly in `X` to `x : M`, then `f x ≤ liminf_{n → ∞} f (u n)`. -/
theorem IsWeakLowerSemicontinuous.le_liminf_of_tendsto_toWeakSpace {M : Set X} {f : M → EReal}
    (hf : IsWeakLowerSemicontinuous f) {u : ℕ → M} {x : M}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ X (u n : X)) atTop (𝓝 (toWeakSpace ℝ X (x : X)))) :
    f x ≤ liminf (fun n ↦ f (u n)) atTop := by
  rw [isWeakLowerSemicontinuous_def] at hf
  let e := Equiv.Set.image (toWeakSpace ℝ X) M (toWeakSpace ℝ X).injective
  have hsub : Tendsto (fun n ↦ e (u n)) atTop (𝓝 (e x)) :=
    tendsto_subtype_rng.mpr (by simpa [e] using hlim)
  have hle := (hf.le_liminf (e x)).trans (liminf_le_liminf_of_le hsub)
  have hcomp : liminf (f ∘ e.symm) (Filter.map (fun n ↦ e (u n)) atTop) =
      liminf (fun n ↦ f (u n)) atTop := by
    simp [Filter.liminf, Filter.limsInf, Filter.map_map, Function.comp_def]
  have hgx : (f ∘ e.symm) (e x) = f x := by simp
  change (f ∘ e.symm) (e x) ≤ liminf (f ∘ e.symm) (Filter.map (fun n ↦ e (u n)) atTop) at hle
  rwa [hgx, hcomp] at hle

/-- **Mazur's theorem for functionals on subsets**: if `φ : X → EReal` is norm-lower-semicontinuous
and has convex real epigraph `{p : X × ℝ | φ p.1 ≤ p.2}`, then its domain restriction
`M.domRestrict φ` to any subset `M ⊆ X` is weakly lower semicontinuous. -/
theorem isWeakLowerSemicontinuous_of_convex_epigraph {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2}) (M : Set X) :
    IsWeakLowerSemicontinuous (M.domRestrict φ) := by
  rw [isWeakLowerSemicontinuous_def]
  have hweak : LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
    (TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hconv).mp hlsc
  have hfun : M.domRestrict φ ∘
      (Equiv.Set.image (toWeakSpace ℝ X) M (toWeakSpace ℝ X).injective).symm =
      fun w : toWeakSpace ℝ X '' M ↦ φ ((toWeakSpace ℝ X).symm (w : WeakSpace ℝ X)) := by
    funext w
    obtain ⟨y, rfl⟩ :=
      (Equiv.Set.image (toWeakSpace ℝ X) M (toWeakSpace ℝ X).injective).surjective w
    simp
  rw [hfun]
  exact hweak.comp continuous_subtype_val

/-- The restricted norm functional `x ↦ (‖(x : X)‖ : EReal)` is weakly lower semicontinuous on
every subset `M ⊆ X`. -/
theorem isWeakLowerSemicontinuous_norm (M : Set X) :
    IsWeakLowerSemicontinuous (fun x : M ↦ (‖(x : X)‖ : EReal)) := by
  have hlsc : LowerSemicontinuous (fun x : X ↦ (‖x‖ : EReal)) :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hconv : Convex ℝ {p : X × ℝ | (‖p.1‖ : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hx hy ⊢
    change ‖a • x + b • y‖ ≤ a * r + b * s
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
      _ ≤ a * r + b * s := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
  exact isWeakLowerSemicontinuous_of_convex_epigraph hlsc hconv M

end WeakLSC

section DirectMethod

/-- **Direct method of the calculus of variations (general extended-real form)**: on a reflexive
real normed space `X`, every coercive, weakly lower semicontinuous functional `f : M → EReal` on a
nonempty weakly closed subset `M ⊆ X` attains its global infimum on `M`. -/
theorem exists_isMinOn_and_eq_iInf_of_surjective_inclusionInDoubleDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {M : Set X} (hM_ne : M.Nonempty) (hM_closed : IsWeakClosed M)
    {f : M → EReal} (hcoerc : IsCoerciveOn f) (hlsc : IsWeakLowerSemicontinuous f) :
    ∃ x₀ : M, (∀ x : M, f x₀ ≤ f x) ∧ f x₀ = ⨅ x : M, f x := by
  classical
  let φ : X → EReal := fun x ↦ if hx : x ∈ M then f ⟨x, hx⟩ else ⊤
  have hφ_coerc : TauCeti.IsNormCoerciveOn φ M := by
    have hrest : M.domRestrict φ = f := by
      ext ⟨x, hx⟩
      simp [φ, hx]
    exact isCoerciveOn_restrict_iff_isNormCoerciveOn.mp (hrest ▸ hcoerc)
  have hφ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn φ M := by
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
    intro x hx u hu hlim
    have hux (n : ℕ) : φ (u n) = f ⟨u n, hu n⟩ := by simp [φ, hu n]
    have hxx : φ x = f ⟨x, hx⟩ := by simp [φ, hx]
    simpa only [hxx, hux] using
      hlsc.le_liminf_of_tendsto_toWeakSpace (u := fun n ↦ ⟨u n, hu n⟩) (x := ⟨x, hx⟩) hlim
  obtain ⟨x₀, hx₀M, hmin, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hX hM_ne hM_closed.isWeakSeqClosed hφ_lsc (Or.inr hφ_coerc)
  have hle (x : M) : f ⟨x₀, hx₀M⟩ ≤ f x := by
    have h := isMinOn_iff.mp hmin x.1 x.2
    have h1 : φ x₀ = f ⟨x₀, hx₀M⟩ := by simp [φ, hx₀M]
    have h2 : φ x.1 = f x := by simp [φ, x.2]
    rwa [h1, h2] at h
  exact ⟨⟨x₀, hx₀M⟩, hle, le_antisymm (le_iInf hle) (iInf_le f ⟨x₀, hx₀M⟩)⟩

/-- **Direct method of the calculus of variations (proper `ℝ ∪ {+∞}` form)**: on a reflexive real
normed space `X`, if `M ⊆ X` is weakly closed and `f : M → EReal` never takes `⊥`, is not
identically `⊤` (`∃ x : M, f x ≠ ⊤`), is coercive, and is weakly lower semicontinuous, then
`inf_{x ∈ M} f(x)` is a finite real value (`⊥ < ⨅ x : M, f x` and `(⨅ x : M, f x) < ⊤`) attained at
some minimizer `x₀ : M`. -/
theorem exists_eq_iInf_and_mem_real_of_reflexive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {M : Set X} (hM_closed : IsWeakClosed M)
    {f : M → EReal} (hf_ne_bot : ∀ x : M, f x ≠ ⊥) (hf_ne_top : ∃ x : M, f x ≠ ⊤)
    (hcoerc : IsCoerciveOn f) (hlsc : IsWeakLowerSemicontinuous f) :
    ⊥ < (⨅ x : M, f x) ∧ (⨅ x : M, f x) < ⊤ ∧
      ∃ x₀ : M, (∀ x : M, f x₀ ≤ f x) ∧ f x₀ = ⨅ x : M, f x ∧ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ := by
  obtain ⟨x₁, hx₁_top⟩ := hf_ne_top
  obtain ⟨x₀, hmin, heq⟩ := exists_isMinOn_and_eq_iInf_of_surjective_inclusionInDoubleDual
    hX ⟨x₁.1, x₁.2⟩ hM_closed hcoerc hlsc
  have hx₀_bot : f x₀ ≠ ⊥ := hf_ne_bot x₀
  have hx₀_top : f x₀ ≠ ⊤ := ((hmin x₁).trans_lt hx₁_top.lt_top).ne
  exact ⟨heq ▸ hx₀_bot.bot_lt, heq ▸ hx₀_top.lt_top, x₀, hmin, heq, hx₀_bot, hx₀_top⟩

/-- **Direct method of the calculus of variations (real-valued specialization)**: on a reflexive
real normed space `X`, if `M ⊆ X` is nonempty and weakly closed and `g : X → ℝ` has coercive and
weakly lower semicontinuous restriction to `M`, then `g` is bounded below on `M` and attains its
infimum `sInf (g '' M)` at some `x₀ ∈ M`. -/
theorem exists_isMinOn_real_of_surjective_inclusionInDoubleDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {M : Set X} (hM_ne : M.Nonempty) (hM_closed : IsWeakClosed M)
    {g : X → ℝ} (hcoerc : IsCoerciveOn (fun x : M ↦ (g x : EReal)))
    (hlsc : IsWeakLowerSemicontinuous (fun x : M ↦ (g x : EReal))) :
    ∃ x₀ ∈ M, IsMinOn g M x₀ ∧ g x₀ = sInf (g '' M) := by
  obtain ⟨⟨x₀, hx₀M⟩, hmin_ereal, -⟩ :=
    exists_isMinOn_and_eq_iInf_of_surjective_inclusionInDoubleDual hX hM_ne hM_closed hcoerc hlsc
  have hmin : IsMinOn g M x₀ :=
    isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp (hmin_ereal ⟨x, hx⟩)
  have hbdd : BddBelow (g '' M) :=
    ⟨g x₀, fun _ ⟨x, hx, hgx⟩ ↦ hgx ▸ isMinOn_iff.mp hmin x hx⟩
  have heq : g x₀ = sInf (g '' M) := le_antisymm
    (le_csInf ⟨g x₀, x₀, hx₀M, rfl⟩ fun _ ⟨x, hx, hgx⟩ ↦ hgx ▸ isMinOn_iff.mp hmin x hx)
    (csInf_le hbdd ⟨x₀, hx₀M, rfl⟩)
  exact ⟨x₀, hx₀M, hmin, heq⟩

/-- **Infinite-dimensional Hilbert hyperplane witness**: on the infinite-dimensional reflexive
Banach space `ℓ²(ℕ, ℝ)` and the unbounded weakly closed affine hyperplane
`M = {u : ℓ²(ℕ, ℝ) | ⟪e₀, u⟫ = 1}`, the norm functional `f(u) = (‖u‖ : EReal)` satisfies all
hypotheses of the direct method and attains its infimum `⨅ x : M, f x = 1` at `e₀`. -/
theorem ellTwo_hyperplane_directMethod_witness :
    let M : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
      {u : lp (fun _ : ℕ ↦ ℝ) 2 | inner ℝ (ellTwoUnitBasis 0) u = 1}
    let f : M → EReal := fun u ↦ (‖(u : lp (fun _ : ℕ ↦ ℝ) 2)‖ : EReal)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      M.Nonempty ∧
      ¬ IsBounded M ∧
      IsWeakClosed M ∧
      (∀ x : M, f x ≠ ⊥) ∧
      (∃ x : M, f x ≠ ⊤) ∧
      ⊥ < (⨅ x : M, f x) ∧
      IsCoerciveOn f ∧
      IsWeakLowerSemicontinuous f ∧
      ∃ hx₀ : ellTwoUnitBasis 0 ∈ M,
        (∀ x : M, f ⟨ellTwoUnitBasis 0, hx₀⟩ ≤ f x) ∧
          f ⟨ellTwoUnitBasis 0, hx₀⟩ = 1 ∧
          (⨅ x : M, f x) = 1 := by
  intro M f
  obtain ⟨hrefl, hbdd_e, hno_sub⟩ :=
    surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq
  have hinf_dim : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfin ↦
    hno_sub (finiteDimensional_iff_forall_isBounded_tendsto_subseq.mp hfin ellTwoUnitBasis hbdd_e)
  have hx₀ : ellTwoUnitBasis 0 ∈ M := inner_ellTwoUnitBasis_self 0
  have hunbdd : ¬ IsBounded M := fun hB ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
    obtain ⟨n, hn⟩ := exists_nat_gt (R + 1)
    let v : lp (fun _ : ℕ ↦ ℝ) 2 := ellTwoUnitBasis 0 + (n : ℝ) • ellTwoUnitBasis 1
    have hvM : v ∈ M := by
      change inner ℝ (ellTwoUnitBasis 0) (ellTwoUnitBasis 0 + (n : ℝ) • ellTwoUnitBasis 1) = 1
      rw [inner_add_right, inner_smul_right, inner_ellTwoUnitBasis_self,
        inner_ellTwoUnitBasis_of_ne Nat.zero_ne_one, mul_zero, add_zero]
    have htri : (n : ℝ) - 1 ≤ ‖v‖ := by
      have hsub : (n : ℝ) • ellTwoUnitBasis 1 = v - ellTwoUnitBasis 0 := by simp [v]
      have h1 : ‖(n : ℝ) • ellTwoUnitBasis 1‖ ≤ ‖v‖ + ‖ellTwoUnitBasis 0‖ :=
        hsub ▸ norm_sub_le v (ellTwoUnitBasis 0)
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), norm_ellTwoUnitBasis,
        norm_ellTwoUnitBasis, mul_one] at h1
      linarith
    linarith [hR v hvM]
  have hM_closed : IsWeakClosed M := isWeakClosed_hyperplane (innerSL ℝ (ellTwoUnitBasis 0)) 1
  have hfx₀ : f ⟨ellTwoUnitBasis 0, hx₀⟩ = 1 := by
    change (‖ellTwoUnitBasis 0‖ : EReal) = 1
    rw [norm_ellTwoUnitBasis, EReal.coe_one]
  have hmin : ∀ x : M, f ⟨ellTwoUnitBasis 0, hx₀⟩ ≤ f x := fun x ↦ by
    rw [hfx₀, ← EReal.coe_one, EReal.coe_le_coe_iff]
    have hcs := real_inner_le_norm (ellTwoUnitBasis 0) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    have hx_eq : inner ℝ (ellTwoUnitBasis 0) (x : lp (fun _ : ℕ ↦ ℝ) 2) = 1 := x.2
    rw [hx_eq, norm_ellTwoUnitBasis, one_mul] at hcs
    exact hcs
  have hiInf : (⨅ x : M, f x) = 1 :=
    le_antisymm ((iInf_le f ⟨ellTwoUnitBasis 0, hx₀⟩).trans_eq hfx₀)
      (le_iInf fun x ↦ hfx₀ ▸ hmin x)
  exact ⟨hinf_dim, inferInstance, hrefl, ⟨ellTwoUnitBasis 0, hx₀⟩, hunbdd, hM_closed,
    fun _ ↦ EReal.coe_ne_bot _, ⟨⟨ellTwoUnitBasis 0, hx₀⟩, EReal.coe_ne_top _⟩,
    hiInf ▸ EReal.bot_lt_coe 1, isCoerciveOn_norm M, isWeakLowerSemicontinuous_norm M,
    hx₀, hmin, hfx₀, hiInf⟩

end DirectMethod

end Papers.arxiv_1811_11511
