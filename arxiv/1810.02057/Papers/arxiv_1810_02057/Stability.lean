module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, "Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem", arXiv:1810.02057 (v1), https://arxiv.org/abs/1810.02057v1.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import Papers.arxiv_1810_02057.LocalOptimality
public import Papers.arxiv_1810_02057.DCCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stability Properties of the Minimum Sum-of-Squares Clustering Problem

Formalization of Section 4 of Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen,
*Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem* (`arXiv:1810.02057v1`,
`CYY_p1_181004f.tex`).

## Main declarations

- **Optimal value function and solution maps**:
  `Papers.arxiv_1810_02057.msscVal`, `Papers.arxiv_1810_02057.msscVal_le`,
  `Papers.arxiv_1810_02057.IsGlobalSolution.msscObj_eq_msscVal`,
  `Papers.arxiv_1810_02057.isGlobalSolution_iff_msscObj_eq_msscVal`,
  `Papers.arxiv_1810_02057.msscVal_nonneg`,
  `Papers.arxiv_1810_02057.globalSolutionSet`, `Papers.arxiv_1810_02057.localSolutionSet`,
  `Papers.arxiv_1810_02057.globalSolutionSet_nonempty`,
  `Papers.arxiv_1810_02057.globalSolutionSet_subset_localSolutionSet`.
- **Index cover partitions and partition centroids**:
  `Papers.arxiv_1810_02057.IsIndexCoverPartition`,
  `Papers.arxiv_1810_02057.isIndexCoverPartition_attractionIndexSet_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.partitionCentroid`,
  `Papers.arxiv_1810_02057.partitionCentroid_eq_inv_card_smul_sum`,
  `Papers.arxiv_1810_02057.lipschitzWith_one_partitionCentroid_apply`,
  `Papers.arxiv_1810_02057.lipschitzWith_k_partitionCentroid_piLp1`.
- **Local Lipschitz property of the optimal value function**:
  `Papers.arxiv_1810_02057.isLocallyLipschitzAt_msscVal`,
  `Papers.arxiv_1810_02057.lipschitz_property_of_v`.
- **Local upper Lipschitz property of the global solution map**:
  `Papers.arxiv_1810_02057.upper_lipschitz_property_of_v`,
  `Papers.arxiv_1810_02057.upper_lipschitz_property_of_v_coords`.
- **Aubin property of the local solution map**:
  `Papers.arxiv_1810_02057.aubin_property_of_F1`,
  `Papers.arxiv_1810_02057.aubin_property_of_F1_coords`,
  `Papers.arxiv_1810_02057.hasAubinPropertyAt_localSolutionSet`.
  Internal helper lemmas `aubin_claim1_mem_localSolutionSet` and `aubin_claim2_dist_le` formalize
  Claims 1 and 2 of the Aubin-property proof via `necessary_optimality_condition` and
  `sufficient_optimality_condition`.

## Source correspondence

From `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):
- Optimal value function `\eqref{formula_v(a)}` and solution maps $F(\mathbf{a})$, $F_1(\mathbf{a})$
  (lines 495–498): `msscVal`, `globalSolutionSet`, `localSolutionSet`.
- Partition definition  (lines 499–501) and partition centroids
  `\eqref{x_omega}` (line 509): `IsIndexCoverPartition`, `partitionCentroid`.
- Theorem  (lines 506–535):
  `isLocallyLipschitzAt_msscVal`, `lipschitz_property_of_v`.
- Theorem  (lines 537–550):
  `upper_lipschitz_property_of_v`, `upper_lipschitz_property_of_v_coords`.
- Theorem  (lines 552–628):
  `aubin_property_of_F1`, `aubin_property_of_F1_coords`,
  `hasAubinPropertyAt_localSolutionSet`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_1810_02057

section ValueAndSolutionSets

/-- Optimal value $v(\mathbf{a}) = \inf_{\mathbf{x}} f(\mathbf{x})$ of the unconstrained MSSC
problem for data family `a`. -/
noncomputable def msscVal {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (Set.range (msscObj (k := k) a))

theorem msscVal_def {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    msscVal (k := k) a = sInf (Set.range (msscObj (k := k) a)) := by unfold msscVal; rfl

/-- The optimal value `msscVal a` is at most `msscObj a x` for every centroid system `x`. -/
theorem msscVal_le {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : msscVal (k := k) a ≤ msscObj a x := by
  rw [msscVal_def]
  exact csInf_le ⟨0, Set.forall_mem_range.2 fun y ↦ msscObj_nonneg a y⟩ ⟨x, rfl⟩

/-- At any global solution `x`, the objective value `msscObj a x` equals `msscVal a`. -/
theorem IsGlobalSolution.msscObj_eq_msscVal {n m k : ℕ} [NeZero k]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsGlobalSolution a x) : msscObj a x = msscVal (k := k) a := by
  rw [msscVal_def]
  exact le_antisymm (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 fun y ↦ hx.le y))
    (csInf_le ⟨0, Set.forall_mem_range.2 fun y ↦ msscObj_nonneg a y⟩ ⟨x, rfl⟩)

/-- Characterization of global solutions as centroid systems attaining `msscVal a`. -/
theorem isGlobalSolution_iff_msscObj_eq_msscVal {n m k : ℕ} [NeZero k]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsGlobalSolution a x ↔ msscObj a x = msscVal (k := k) a :=
  ⟨IsGlobalSolution.msscObj_eq_msscVal, fun heq y ↦ heq.symm ▸ msscVal_le a y⟩

/-- Nonnegativity of `Papers.arxiv_1810_02057.msscVal`. -/
theorem msscVal_nonneg {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ msscVal (k := k) a := by
  obtain ⟨x, hx⟩ := exists_isGlobalSolution (k := k) a
  rw [← hx.msscObj_eq_msscVal]; exact msscObj_nonneg a x

/-- Global solution set $F(\mathbf{a}) = \{\mathbf{x} \mid \mathrm{IsGlobalSolution}\,
\mathbf{a}\, \mathbf{x}\}$ of the unconstrained MSSC problem. -/
def globalSolutionSet {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {x | IsGlobalSolution a x}

theorem globalSolutionSet_def {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    globalSolutionSet (k := k) a = {x | IsGlobalSolution a x} := by unfold globalSolutionSet; rfl

@[simp, grind =] theorem mem_globalSolutionSet_iff {n m k : ℕ} [NeZero k]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    x ∈ globalSolutionSet a ↔ IsGlobalSolution a x := by rw [globalSolutionSet_def]; rfl

/-- Unconditional nonemptiness of `globalSolutionSet a`. -/
theorem globalSolutionSet_nonempty {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (globalSolutionSet (k := k) a).Nonempty :=
  exists_isGlobalSolution (k := k) a

/-- Local solution set $F_1(\mathbf{a}) = \{\mathbf{x} \mid \mathrm{IsLocalSolution}\,
\mathbf{a}\, \mathbf{x}\}$ of the unconstrained MSSC problem. -/
def localSolutionSet {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {x | IsLocalSolution a x}

theorem localSolutionSet_def {n m k : ℕ} [NeZero k] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    localSolutionSet (k := k) a = {x | IsLocalSolution a x} := by unfold localSolutionSet; rfl

@[simp, grind =] theorem mem_localSolutionSet_iff {n m k : ℕ} [NeZero k]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    x ∈ localSolutionSet a ↔ IsLocalSolution a x := by rw [localSolutionSet_def]; rfl

/-- Every global solution belongs to the local solution set: $F(\mathbf{a}) \subseteq
F_1(\mathbf{a})$. -/
theorem globalSolutionSet_subset_localSolutionSet {n m k : ℕ} [NeZero k]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    globalSolutionSet (k := k) a ⊆ localSolutionSet (k := k) a :=
  fun _ hx ↦ hx.isLocalSolution

end ValueAndSolutionSets

section PartitionsAndCentroids

/-- An indexed family `ω : Fin k → Finset (Fin m)` of pairwise distinct, nonempty subsets covering
`Finset.univ`. -/
def IsIndexCoverPartition {m k : ℕ} (ω : Fin k → Finset (Fin m)) : Prop :=
  Function.Injective ω ∧ (∀ j : Fin k, (ω j).Nonempty) ∧ Finset.univ.biUnion ω = Finset.univ

theorem isIndexCoverPartition_def {m k : ℕ} (ω : Fin k → Finset (Fin m)) :
    IsIndexCoverPartition ω =
      (Function.Injective ω ∧ (∀ j : Fin k, (ω j).Nonempty) ∧
        Finset.univ.biUnion ω = Finset.univ) := by unfold IsIndexCoverPartition; rfl

@[simp, grind =] theorem isIndexCoverPartition_iff {m k : ℕ} (ω : Fin k → Finset (Fin m)) :
    IsIndexCoverPartition ω ↔
      Function.Injective ω ∧ (∀ j : Fin k, (ω j).Nonempty) ∧
        Finset.univ.biUnion ω = Finset.univ := by rw [isIndexCoverPartition_def]

/-- Under `k ≤ m` and pairwise distinct data points, the attraction index sets of any global
solution form an `IsIndexCoverPartition`. -/
theorem isIndexCoverPartition_attractionIndexSet_of_isGlobalSolution {n m k : ℕ} [NeZero k]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hkm : k ≤ m) (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) :
    IsIndexCoverPartition (attractionIndexSet a x) := by
  rw [isIndexCoverPartition_iff]
  refine ⟨fun j₁ j₂ heq ↦ ?_,
    attractionIndexSet_nonempty_of_isGlobalSolution hkm hdist hx,
    biUnion_attractionIndexSet_eq_univ a x⟩
  have hcomp : x j₁ = x j₂ := by
    rw [eq_centroid_attractionIndexSet_of_isGlobalSolution hkm hdist hx j₁,
      eq_centroid_attractionIndexSet_of_isGlobalSolution hkm hdist hx j₂, heq]
  exact by_contra fun hne ↦ hasDistinctComponents_of_isGlobalSolution hkm hdist hx hne hcomp

/-- Centroid tuple $\mathbf{x}_\omega(\mathbf{a})$ assigning to each `j : Fin k` the barycenter
`(ω j).centroid ℝ a`. -/
noncomputable def partitionCentroid {n m k : ℕ} (ω : Fin k → Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) : EuclideanSpace ℝ (Fin n) :=
  (ω j).centroid ℝ a

theorem partitionCentroid_def {n m k : ℕ} (ω : Fin k → Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    partitionCentroid ω a = fun j ↦ (ω j).centroid ℝ a := by unfold partitionCentroid; rfl

@[simp, grind =] theorem partitionCentroid_apply {n m k : ℕ} (ω : Fin k → Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    partitionCentroid ω a j = (ω j).centroid ℝ a := by unfold partitionCentroid; rfl

private lemma partitionCentroid_empty_eq {n m k : ℕ} {ω : Fin k → Finset (Fin m)}
    {j : Fin k} (hj : ¬ (ω j).Nonempty) (a b : Fin m → EuclideanSpace ℝ (Fin n)) :
    partitionCentroid ω a j = partitionCentroid ω b j := by
  have hemp : ω j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
  simp only [partitionCentroid_apply, hemp, Finset.centroid_def]
  exact Finset.affineCombination_congr (s := (∅ : Finset (Fin m)))
    (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))
    fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)

private lemma partitionCentroid_eq_inv_card_smul_sum_of_nonempty {n m k : ℕ}
    (ω : Fin k → Finset (Fin m)) (a : Fin m → EuclideanSpace ℝ (Fin n)) {j : Fin k}
    (hj : (ω j).Nonempty) :
    partitionCentroid ω a j = ((ω j).card : ℝ)⁻¹ • ∑ i ∈ ω j, a i := by
  rw [partitionCentroid_apply, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      ((ω j).sum_centroidWeights_eq_one_of_nonempty ℝ hj)]
  simp [Finset.centroidWeights_apply, ← Finset.smul_sum]

/-- Explicit barycenter sum formula for `partitionCentroid ω a j` when `(ω j).Nonempty`. -/
theorem partitionCentroid_eq_inv_card_smul_sum {n m k : ℕ} {ω : Fin k → Finset (Fin m)}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) {j : Fin k} (hj : (ω j).Nonempty) :
    partitionCentroid ω a j = ((ω j).card : ℝ)⁻¹ • ∑ i ∈ ω j, a i :=
  partitionCentroid_eq_inv_card_smul_sum_of_nonempty ω a hj

/-- Each component `a ↦ partitionCentroid ω a j` is `1`-Lipschitz in the sup norm on `a`. -/
theorem lipschitzWith_one_partitionCentroid_apply {n m k : ℕ} (ω : Fin k → Finset (Fin m))
    (a a' : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    ‖partitionCentroid ω a j - partitionCentroid ω a' j‖ ≤ ‖a - a'‖ := by
  by_cases hj : (ω j).Nonempty
  · have hpos : (0 : ℝ) < ((ω j).card : ℝ) := Nat.cast_pos.mpr hj.card_pos
    rw [partitionCentroid_eq_inv_card_smul_sum_of_nonempty ω a hj,
      partitionCentroid_eq_inv_card_smul_sum_of_nonempty ω a' hj,
      ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc ((ω j).card : ℝ)⁻¹ * ‖∑ i ∈ ω j, (a i - a' i)‖
        ≤ ((ω j).card : ℝ)⁻¹ * ∑ i ∈ ω j, ‖a i - a' i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((ω j).card : ℝ)⁻¹ * ∑ _i ∈ ω j, ‖a - a'‖ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm (a - a') i) (inv_nonneg.mpr hpos.le)
      _ = ‖a - a'‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · rw [partitionCentroid_empty_eq hj a a', sub_self, norm_zero]; exact norm_nonneg _

/-- The map `a ↦ WithLp.toLp 1 (partitionCentroid ω a)` is `k`-Lipschitz into `PiLp 1`. -/
theorem lipschitzWith_k_partitionCentroid_piLp1 {n m k : ℕ} (ω : Fin k → Finset (Fin m))
    (a a' : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 1 (partitionCentroid ω a) - WithLp.toLp 1 (partitionCentroid ω a')‖ ≤
      (k : ℝ) * ‖a - a'‖ := by
  have hsub : WithLp.toLp 1 (partitionCentroid ω a) - WithLp.toLp 1 (partitionCentroid ω a') =
      WithLp.toLp 1 (fun j ↦ partitionCentroid ω a j - partitionCentroid ω a' j) := rfl
  rw [hsub, norm_toLp_one_eq_sum]
  calc ∑ j : Fin k, ‖partitionCentroid ω a j - partitionCentroid ω a' j‖
      ≤ ∑ _j : Fin k, ‖a - a'‖ :=
        Finset.sum_le_sum fun j _ ↦ lipschitzWith_one_partitionCentroid_apply ω a a' j
    _ = (k : ℝ) * ‖a - a'‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end PartitionsAndCentroids

section ValueAndGlobalStability

private lemma isLocallyLipschitzAt_msscObj_partitionCentroid {n m k : ℕ} [NeZero k]
    (ω : Fin k → Finset (Fin m)) (a₀ : Fin m → EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun a : Fin m → EuclideanSpace ℝ (Fin n) ↦ msscObj a (partitionCentroid ω a)) a₀ := by
  let E := Fin m → EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin n)
  have hfun : (fun a : E ↦ msscObj a (partitionCentroid ω a)) =
      fun a : E ↦ (1 / (m : ℝ)) * ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin k ↦ ‖a i - partitionCentroid ω a j‖ ^ 2) := by
    ext a; exact msscObj_apply a (partitionCentroid ω a)
  rw [hfun]
  refine isLocallyLipschitzAt_const_mul (1 / (m : ℝ)) (isLocallyLipschitzAt_finset_sum fun i _ ↦
    isLocallyLipschitzAt_finset_inf' Finset.univ_nonempty fun j _ ↦ ?_)
  by_cases hj : (ω j).Nonempty
  · let L : E →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ F) i -
      ((ω j).card : ℝ)⁻¹ •
        ∑ r ∈ ω j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ F) r
    have hL : ∀ a : E, L a = a i - partitionCentroid ω a j := fun a ↦ by
      rw [partitionCentroid_eq_inv_card_smul_sum_of_nonempty ω a hj]; dsimp only [L]
      rw [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply]; congr 2
    exact isLocallyLipschitzAt_of_hasStrictFDerivAt (by
      simpa only [hL] using (hasStrictFDerivAt_norm_sq (L a₀)).comp a₀ L.hasStrictFDerivAt)
  · let P : E →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ F) i
    let c : F := partitionCentroid ω 0 j
    have hconst : ∀ a : E, a i - partitionCentroid ω a j = P a - c := fun a ↦ by
      rw [partitionCentroid_empty_eq hj a 0]; rfl
    exact isLocallyLipschitzAt_of_hasStrictFDerivAt (by
      simpa only [hconst] using
        (hasStrictFDerivAt_norm_sq (P a₀ - c)).comp a₀ (P.hasStrictFDerivAt.sub_const c))

private lemma exists_optimal_partition_finset {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ aBar i₁ ≠ aBar i₂) :
    ∃ (Ω₁ : Finset (Fin k → Finset (Fin m))) (hΩ₁ : Ω₁.Nonempty) (δ₀ : ℝ), 0 < δ₀ ∧
      (∀ ω ∈ Ω₁, IsGlobalSolution aBar (partitionCentroid ω aBar)) ∧
      ∀ a : Fin m → EuclideanSpace ℝ (Fin n), ‖a - aBar‖ < δ₀ →
        globalSolutionSet (k := k) a ⊆ (fun ω ↦ partitionCentroid ω a) '' (Ω₁ : Set _) ∧
        msscVal (k := k) a = Ω₁.inf' hΩ₁ (fun ω ↦ msscObj a (partitionCentroid ω a)) := by
  classical
  let Ω : Finset (Fin k → Finset (Fin m)) := Finset.univ.filter IsIndexCoverPartition
  let Ω₁ : Finset (Fin k → Finset (Fin m)) :=
    Ω.filter fun ω ↦ IsGlobalSolution aBar (partitionCentroid ω aBar)
  obtain ⟨xBar, hxBar⟩ := exists_isGlobalSolution (k := k) aBar
  let ωBar : Fin k → Finset (Fin m) := attractionIndexSet aBar xBar
  have hxBar_eq : partitionCentroid ωBar aBar = xBar := by
    funext j; exact (eq_centroid_attractionIndexSet_of_isGlobalSolution hkm hdist hxBar j).symm
  have hωBar_mem : ωBar ∈ Ω₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isIndexCoverPartition_attractionIndexSet_of_isGlobalSolution hkm hdist hxBar⟩,
      hxBar_eq ▸ hxBar⟩
  have hΩ₁ : Ω₁.Nonempty := ⟨ωBar, hωBar_mem⟩
  let g : (Fin k → Finset (Fin m)) → (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun ω a ↦ msscObj a (partitionCentroid ω a)
  have hg_cont : ∀ ω, Continuous (g ω) := fun ω ↦ continuous_iff_continuousAt.mpr fun a ↦
    (isLocallyLipschitzAt_msscObj_partitionCentroid ω a).continuousAt
  have hstrict_bar : ∀ ω ∈ Ω \ Ω₁, g ωBar aBar < g ω aBar := fun ω hω ↦ by
    rcases Finset.mem_sdiff.mp hω with ⟨hω_Ω, hnot⟩
    have hne : g ω aBar ≠ msscVal (k := k) aBar := fun heq ↦ hnot (Finset.mem_filter.mpr
      ⟨hω_Ω, (isGlobalSolution_iff_msscObj_eq_msscVal aBar _).mpr heq⟩)
    have hbar_val : g ωBar aBar = msscVal (k := k) aBar := by
      dsimp only [g]; rw [hxBar_eq]; exact hxBar.msscObj_eq_msscVal
    exact hbar_val ▸ lt_of_le_of_ne (msscVal_le aBar _) hne.symm
  have hev_strict : ∀ᶠ a in 𝓝 aBar, ∀ ω ∈ Ω \ Ω₁, g ωBar a < g ω a :=
    (Finset.eventually_all (Ω \ Ω₁)).2 fun ω hω ↦
      (hg_cont ωBar).continuousAt.eventually_lt (hg_cont ω).continuousAt (hstrict_bar ω hω)
  have hev_dist : ∀ᶠ a in 𝓝 aBar, Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂ := by
    have hpair : ∀ᶠ a in 𝓝 aBar, ∀ p : Fin m × Fin m, p.1 ≠ p.2 → a p.1 ≠ a p.2 := by
      refine Filter.eventually_all.2 fun p ↦ ?_
      by_cases hp : p.1 = p.2
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hp)
      · have hopen : IsOpen {a : Fin m → EuclideanSpace ℝ (Fin n) | a p.1 - a p.2 ≠ 0} :=
          isOpen_ne.preimage ((continuous_apply p.1).sub (continuous_apply p.2))
        exact Filter.eventually_of_mem (hopen.mem_nhds (sub_ne_zero.mpr (hdist hp)))
          fun _ ha _ ↦ sub_ne_zero.mp ha
    exact hpair.mono fun a ha i₁ i₂ hne ↦ ha (i₁, i₂) hne
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev_strict.and hev_dist)
  refine ⟨Ω₁, hΩ₁, δ₀, hδ₀, fun ω hω ↦ (Finset.mem_filter.mp hω).2, fun a ha ↦ ?_⟩
  obtain ⟨ha_strict, ha_dist⟩ := hball a (by rwa [Metric.mem_ball, dist_eq_norm])
  have hsub : globalSolutionSet (k := k) a ⊆ (fun ω ↦ partitionCentroid ω a) '' (Ω₁ : Set _) := by
    intro x hx; rw [mem_globalSolutionSet_iff] at hx
    let ω : Fin k → Finset (Fin m) := attractionIndexSet a x
    have hω_Ω : ω ∈ Ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isIndexCoverPartition_attractionIndexSet_of_isGlobalSolution hkm ha_dist hx⟩
    have hx_eq : partitionCentroid ω a = x := by
      funext j; exact (eq_centroid_attractionIndexSet_of_isGlobalSolution hkm ha_dist hx j).symm
    have hω_Ω₁ : ω ∈ Ω₁ := by_contra fun hnot ↦ by
      have hlt : g ωBar a < g ω a := ha_strict ω (Finset.mem_sdiff.mpr ⟨hω_Ω, hnot⟩)
      have hle : g ω a ≤ g ωBar a := by
        dsimp only [g]; rw [hx_eq]; exact hx.le (partitionCentroid ωBar a)
      linarith
    exact ⟨ω, Finset.mem_coe.mpr hω_Ω₁, hx_eq⟩
  refine ⟨hsub, le_antisymm (Finset.le_inf' hΩ₁ _ fun ω _ ↦ msscVal_le a _) ?_⟩
  obtain ⟨x, hx⟩ := globalSolutionSet_nonempty (k := k) a
  obtain ⟨ω, hω, rfl⟩ := hsub hx
  rw [← hx.msscObj_eq_msscVal]; exact Finset.inf'_le (fun ω' ↦ g ω' a) (Finset.mem_coe.mp hω)

/-- Local Lipschitz continuity of `msscVal` at any data family `aBar` with pairwise distinct points
when `k ≤ m` and `[NeZero k]`. -/
theorem isLocallyLipschitzAt_msscVal {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ aBar i₁ ≠ aBar i₂) :
    VariationalAnalysis.IsLocallyLipschitzAt (msscVal (n := n) (m := m) (k := k)) aBar := by
  obtain ⟨Ω₁, hΩ₁, δ₀, hδ₀, _, hloc⟩ := exists_optimal_partition_finset (k := k) hkm hdist
  have hlip_inf := isLocallyLipschitzAt_finset_inf' hΩ₁ fun ω _ ↦
    isLocallyLipschitzAt_msscObj_partitionCentroid ω aBar
  have hev : (fun a ↦ Ω₁.inf' hΩ₁ (fun ω ↦ msscObj a (partitionCentroid ω a))) =ᶠ[𝓝 aBar]
      msscVal (n := n) (m := m) (k := k) := by
    filter_upwards [Metric.ball_mem_nhds aBar hδ₀] with a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha; exact (hloc a ha).2.symm
  exact isLocallyLipschitzAt_of_eventuallyEq hlip_inf hev

/-- Local Lipschitz property of the optimal value function: under `k ≤ m` and pairwise distinct
data points at `aBar`, there exist `L₀ > 0` and `δ₀ > 0` such that
`|msscVal a - msscVal a'| ≤ L₀ * ‖a - a'‖` on the `δ₀`-ball around `aBar`. -/
theorem lipschitz_property_of_v {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ aBar i₁ ≠ aBar i₂) :
    ∃ L₀ > 0, ∃ δ₀ > 0, ∀ a a' : Fin m → EuclideanSpace ℝ (Fin n),
      ‖a - aBar‖ < δ₀ → ‖a' - aBar‖ < δ₀ →
        |msscVal (k := k) a - msscVal (k := k) a'| ≤ L₀ * ‖a - a'‖ := by
  obtain ⟨K, _, U, hU, hlip⟩ := isLocallyLipschitzAt_msscVal (k := k) hkm hdist
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hU
  refine ⟨max K 1, by positivity, δ₀, hδ₀, fun a a' ha ha' ↦
    (hlip a (hball a (by rwa [Metric.mem_ball, dist_eq_norm])) a'
      (hball a' (by rwa [Metric.mem_ball, dist_eq_norm]))).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 1) (norm_nonneg _))⟩

private lemma mem_set_add_smul_closedBall_of_dist_le {n k : ℕ}
    {S : Set (Fin k → EuclideanSpace ℝ (Fin n))} {x x₀ : Fin k → EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hx₀ : x₀ ∈ S) (hr : 0 ≤ r) (hdist : ∑ j : Fin k, ‖x j - x₀ j‖ ≤ r) :
    WithLp.toLp 1 x ∈
      (WithLp.toLp 1 '' S) +
        r • Metric.closedBall (0 : PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) 1 := by
  let E1 := PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hnorm : ‖WithLp.toLp 1 x - WithLp.toLp 1 x₀‖ ≤ r := by
    have hsub : WithLp.toLp 1 x - WithLp.toLp 1 x₀ = WithLp.toLp 1 (fun j ↦ x j - x₀ j) := rfl
    rw [hsub, norm_toLp_one_eq_sum]; exact hdist
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have heq : WithLp.toLp 1 x = WithLp.toLp 1 x₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
    refine ⟨WithLp.toLp 1 x₀, ⟨x₀, hx₀, rfl⟩, (0 : ℝ) • (0 : E1),
      Set.smul_mem_smul_set (Metric.mem_closedBall_self zero_le_one), by simp [heq]⟩
  · refine ⟨WithLp.toLp 1 x₀, ⟨x₀, hx₀, rfl⟩,
      r • (r⁻¹ • (WithLp.toLp 1 x - WithLp.toLp 1 x₀)), Set.smul_mem_smul_set ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      calc r⁻¹ * ‖WithLp.toLp 1 x - WithLp.toLp 1 x₀‖
          ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    · rw [smul_inv_smul₀ hr_pos.ne']; exact add_sub_cancel (WithLp.toLp 1 x₀) (WithLp.toLp 1 x)

/-- Local upper Lipschitz property of the global solution map (coordinate form): under `k ≤ m` and
pairwise distinct data points at `aBar`, there exist `L > 0` and `δ > 0` such that every global
solution `x` at `a` (`‖a - aBar‖ < δ`) is within sum-norm distance `L * ‖a - aBar‖` of some
`x₀ ∈ globalSolutionSet aBar`. -/
theorem upper_lipschitz_property_of_v_coords {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ aBar i₁ ≠ aBar i₂) :
    ∃ L > 0, ∃ δ > 0, ∀ a : Fin m → EuclideanSpace ℝ (Fin n), ‖a - aBar‖ < δ →
      ∀ x ∈ globalSolutionSet (k := k) a, ∃ x₀ ∈ globalSolutionSet (k := k) aBar,
        ∑ j : Fin k, ‖x j - x₀ j‖ ≤ L * ‖a - aBar‖ := by
  obtain ⟨Ω₁, _, δ₀, hδ₀, hΩ₁_sol, hloc⟩ := exists_optimal_partition_finset (k := k) hkm hdist
  refine ⟨(k : ℝ), Nat.cast_pos.mpr (NeZero.pos k), δ₀, hδ₀, fun a ha x hx ↦ ?_⟩
  obtain ⟨ω, hω, rfl⟩ := (hloc a ha).1 hx
  refine ⟨partitionCentroid ω aBar, hΩ₁_sol ω (Finset.mem_coe.mp hω), ?_⟩
  have hbound := lipschitzWith_k_partitionCentroid_piLp1 ω a aBar
  have hsub : WithLp.toLp 1 (partitionCentroid ω a) - WithLp.toLp 1 (partitionCentroid ω aBar) =
      WithLp.toLp 1 (fun j ↦ partitionCentroid ω a j - partitionCentroid ω aBar j) := rfl
  rwa [hsub, norm_toLp_one_eq_sum] at hbound

/-- Local upper Lipschitz property of the global solution map into `PiLp 1`: under `k ≤ m` and
pairwise distinct data points at `aBar`, there exist `L > 0` and `δ > 0` such that
`WithLp.toLp 1 '' globalSolutionSet a ⊆ (WithLp.toLp 1 '' globalSolutionSet aBar) +
(L * ‖a - aBar‖) • Metric.closedBall 0 1` whenever `‖a - aBar‖ < δ`. -/
theorem upper_lipschitz_property_of_v {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ aBar i₁ ≠ aBar i₂) :
    ∃ L > 0, ∃ δ > 0, ∀ a : Fin m → EuclideanSpace ℝ (Fin n), ‖a - aBar‖ < δ →
      (WithLp.toLp 1 '' globalSolutionSet (k := k) a) ⊆
        (WithLp.toLp 1 '' globalSolutionSet (k := k) aBar) +
          (L * ‖a - aBar‖) •
            Metric.closedBall (0 : PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) 1 := by
  obtain ⟨L, hL, δ, hδ, hcoords⟩ := upper_lipschitz_property_of_v_coords (k := k) hkm hdist
  refine ⟨L, hL, δ, hδ, fun a ha z hz ↦ ?_⟩
  rcases hz with ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀, hbound⟩ := hcoords a ha x hx
  exact mem_set_add_smul_closedBall_of_dist_le hx₀ (mul_nonneg hL.le (norm_nonneg _)) hbound

end ValueAndGlobalStability

section AubinProperty

private noncomputable def aubinCandidate {n m k : ℕ} [NeZero k]
    (aBar : Fin m → EuclideanSpace ℝ (Fin n)) (xBar : Fin k → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) : EuclideanSpace ℝ (Fin n) :=
  ((attractionIndexSet aBar xBar j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet aBar xBar j, a i

private lemma aubinCandidate_lipschitz {n m k : ℕ} [NeZero k]
    (aBar : Fin m → EuclideanSpace ℝ (Fin n)) (xBar : Fin k → EuclideanSpace ℝ (Fin n))
    (a a' : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    ‖aubinCandidate aBar xBar a j - aubinCandidate aBar xBar a' j‖ ≤ ‖a - a'‖ := by
  by_cases hj : (attractionIndexSet aBar xBar j).Nonempty
  · have heq : ∀ b, aubinCandidate aBar xBar b j =
        partitionCentroid (attractionIndexSet aBar xBar) b j :=
      fun b ↦ (partitionCentroid_eq_inv_card_smul_sum_of_nonempty _ b hj).symm
    rw [heq a, heq a']; exact lipschitzWith_one_partitionCentroid_apply _ a a' j
  · simp [aubinCandidate, Finset.not_nonempty_iff_eq_empty.mp hj]

private lemma existsUnique_attractionIndexSet_of_nontrivial {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar) (i : Fin m) :
    ∃! q : Fin k, i ∈ attractionIndexSet aBar xBar q := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp
    (card_activeIndexSet_eq_one_of_isNontrivialLocalSolution hxBar i)
  refine ⟨q, (mem_activeIndexSet_iff_mem_attractionIndexSet aBar xBar i q).mp
    (hq ▸ Finset.mem_singleton_self q), fun q' hq' ↦ ?_⟩
  have hq'_act : q' ∈ activeIndexSet aBar xBar i :=
    (mem_activeIndexSet_iff_mem_attractionIndexSet aBar xBar i q').mpr hq'
  rwa [hq, Finset.mem_singleton] at hq'_act

private lemma norm_sub_lt_of_quarter_gap {E : Type*} [NormedAddCommGroup E]
    {u uBar v₁ v₂ v₁Bar v₂Bar : E} {r : ℝ}
    (hr : r ≤ (‖uBar - v₂Bar‖ - ‖uBar - v₁Bar‖) / 4)
    (hu : ‖u - uBar‖ < r) (hv₁ : ‖v₁ - v₁Bar‖ < r) (hv₂ : ‖v₂ - v₂Bar‖ < r) :
    ‖u - v₁‖ < ‖u - v₂‖ := by
  have h1 : ‖u - v₁‖ ≤ ‖uBar - v₁Bar‖ + ‖u - uBar‖ + ‖v₁ - v₁Bar‖ := by
    have hs : u - v₁ = (uBar - v₁Bar) + (u - uBar) - (v₁ - v₁Bar) := by abel
    rw [hs]; linarith [norm_sub_le ((uBar - v₁Bar) + (u - uBar)) (v₁ - v₁Bar),
      norm_add_le (uBar - v₁Bar) (u - uBar)]
  have h2 : ‖uBar - v₂Bar‖ ≤ ‖u - v₂‖ + ‖u - uBar‖ + ‖v₂ - v₂Bar‖ := by
    have hs : uBar - v₂Bar = (u - v₂) - (u - uBar) + (v₂ - v₂Bar) := by abel
    rw [hs]; linarith [norm_add_le ((u - v₂) - (u - uBar)) (v₂ - v₂Bar),
      norm_sub_le (u - v₂) (u - uBar)]
  linarith

private lemma exists_aubin_neighborhood {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar) :
    ∃ r > 0, ∀ (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)),
      ‖a - aBar‖ < r → ‖x - xBar‖ < r →
        HasDistinctComponents x ∧
        (∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
          ∀ i ∈ attractionIndexSet aBar xBar j, ∀ q : Fin k, q ≠ j →
            ‖a i - x j‖ < ‖a i - x q‖) ∧
        (∀ j : Fin k, attractionIndexSet aBar xBar j = ∅ →
          ∀ q : Fin k, ∀ p ∈ attractionIndexSet aBar xBar q,
            ‖a p - x q‖ < ‖a p - x j‖) := by
  classical
  obtain ⟨hJ_bar, _, h22_bar⟩ := necessary_optimality_condition hxBar
  let gapsC1 : Finset ℝ := insert 1 (Finset.univ.image fun p : Fin k × Fin k ↦
    if p.1 = p.2 then 1 else ‖xBar p.1 - xBar p.2‖ / 2)
  let gaps1 : Finset ℝ := insert 1 (Finset.univ.image fun t : Fin m × Fin k × Fin k ↦
    if t.1 ∈ attractionIndexSet aBar xBar t.2.1 ∧ t.2.2 ≠ t.2.1 then
      (‖aBar t.1 - xBar t.2.2‖ - ‖aBar t.1 - xBar t.2.1‖) / 4 else 1)
  let gaps2 : Finset ℝ := insert 1 (Finset.univ.image fun t : Fin m × Fin k × Fin k ↦
    if attractionIndexSet aBar xBar t.2.1 = ∅ ∧ t.1 ∈ attractionIndexSet aBar xBar t.2.2 then
      (‖aBar t.1 - xBar t.2.1‖ - ‖aBar t.1 - xBar t.2.2‖) / 4 else 1)
  let r : ℝ := min (gapsC1.inf' (Finset.insert_nonempty _ _) id)
    (min (gaps1.inf' (Finset.insert_nonempty _ _) id)
      (gaps2.inf' (Finset.insert_nonempty _ _) id))
  have hr_pos : 0 < r := by
    refine lt_min ?_ (lt_min ?_ ?_) <;> rw [Finset.lt_inf'_iff] <;> intro d hd
    · rcases Finset.mem_insert.mp hd with rfl | himg
      · exact zero_lt_one
      · obtain ⟨⟨p1, p2⟩, _, rfl⟩ := Finset.mem_image.mp himg
        dsimp only; split_ifs with hp
        · exact zero_lt_one
        · exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hxBar.hasDistinctComponents.ne hp)))
    · rcases Finset.mem_insert.mp hd with rfl | himg
      · exact zero_lt_one
      · obtain ⟨⟨i, j, q⟩, _, rfl⟩ := Finset.mem_image.mp himg
        dsimp only; split_ifs with ht
        · have hj_act : j ∈ activeIndexSet aBar xBar i :=
            (mem_activeIndexSet_iff_mem_attractionIndexSet aBar xBar i j).mpr ht.1
          have hle := (mem_attractionIndexSet_iff aBar xBar j i).mp ht.1 q
          have hlt : ‖aBar i - xBar j‖ < ‖aBar i - xBar q‖ :=
            lt_of_le_of_ne hle fun heq ↦ ht.2 (by
              have hq_act : q ∈ activeIndexSet aBar xBar i := by
                rw [mem_activeIndexSet_iff_mem_attractionIndexSet, mem_attractionIndexSet_iff]
                intro s; rw [← heq]; exact (mem_attractionIndexSet_iff aBar xBar j i).mp ht.1 s
              have hcard := Finset.one_lt_card.mpr ⟨q, hq_act, j, hj_act, ht.2⟩
              have h1 := hJ_bar i; omega)
          exact div_pos (sub_pos.mpr hlt) (by norm_num)
        · exact zero_lt_one
    · rcases Finset.mem_insert.mp hd with rfl | himg
      · exact zero_lt_one
      · obtain ⟨⟨p, j, q⟩, _, rfl⟩ := Finset.mem_image.mp himg
        dsimp only; split_ifs with ht
        · have hnot := h22_bar j ht.1
          rw [mem_attractionBallUnion_iff] at hnot; push Not at hnot
          have hlt := hnot q p ht.2; rw [norm_sub_rev (xBar j) (aBar p)] at hlt
          exact div_pos (sub_pos.mpr hlt) (by norm_num)
        · exact zero_lt_one
  refine ⟨r, hr_pos, fun a x ha hx ↦ ⟨?_, ?_, ?_⟩⟩
  · intro j₁ j₂ hne heq
    have hr_c1 : r ≤ ‖xBar j₁ - xBar j₂‖ / 2 := (min_le_left _ _).trans (Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j₁, j₂), Finset.mem_univ _,
        by simp [hne]⟩)))
    have hx1 : ‖x j₁ - xBar j₁‖ < r := (norm_le_pi_norm (x - xBar) j₁).trans_lt hx
    have hx2 : ‖x j₂ - xBar j₂‖ < r := (norm_le_pi_norm (x - xBar) j₂).trans_lt hx
    have htri : ‖xBar j₁ - xBar j₂‖ ≤ ‖x j₁ - xBar j₁‖ + ‖x j₂ - xBar j₂‖ := by
      have hs : xBar j₁ - xBar j₂ = (x j₂ - xBar j₂) - (x j₁ - xBar j₁) := by rw [heq]; abel
      rw [hs]; linarith [norm_sub_le (x j₂ - xBar j₂) (x j₁ - xBar j₁)]
    linarith
  · intro j _ i hi q hqj
    have hr_g1 : r ≤ (‖aBar i - xBar q‖ - ‖aBar i - xBar j‖) / 4 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le id
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j, q), Finset.mem_univ _,
          by simp [hi, hqj]⟩))))
    exact norm_sub_lt_of_quarter_gap hr_g1 ((norm_le_pi_norm (a - aBar) i).trans_lt ha)
      ((norm_le_pi_norm (x - xBar) j).trans_lt hx) ((norm_le_pi_norm (x - xBar) q).trans_lt hx)
  · intro j hj q p hp
    have hr_g2 : r ≤ (‖aBar p - xBar j‖ - ‖aBar p - xBar q‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le id
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, j, q), Finset.mem_univ _,
          by simp [hj, hp]⟩))))
    exact norm_sub_lt_of_quarter_gap hr_g2 ((norm_le_pi_norm (a - aBar) p).trans_lt ha)
      ((norm_le_pi_norm (x - xBar) q).trans_lt hx) ((norm_le_pi_norm (x - xBar) j).trans_lt hx)

private lemma attractionIndexSet_eq_bar_of_strict {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (h1a : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      ∀ i ∈ attractionIndexSet aBar xBar j, ∀ q : Fin k, q ≠ j → ‖a i - x j‖ < ‖a i - x q‖)
    {j : Fin k} (hj : (attractionIndexSet aBar xBar j).Nonempty) :
    attractionIndexSet a x j = attractionIndexSet aBar xBar j := by
  ext i; rw [mem_attractionIndexSet_iff]
  refine ⟨fun hmin ↦ by_contra fun hnot ↦ ?_, fun hi q ↦ ?_⟩
  · obtain ⟨q, hq, _⟩ := existsUnique_attractionIndexSet_of_nontrivial hxBar i
    exact (h1a q ⟨i, hq⟩ i hq j (fun heq ↦ hnot (heq ▸ hq))).not_ge (hmin q)
  · by_cases hqj : q = j
    · subst hqj; exact le_rfl
    · exact (h1a j hj i hi q hqj).le

private lemma aubin_claim1_mem_localSolutionSet {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar)
    {aTilde : Fin m → EuclideanSpace ℝ (Fin n)} {xTilde : Fin k → EuclideanSpace ℝ (Fin n)}
    (hc1 : HasDistinctComponents xTilde)
    (h1a : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      ∀ i ∈ attractionIndexSet aBar xBar j, ∀ q : Fin k, q ≠ j →
        ‖aTilde i - xTilde j‖ < ‖aTilde i - xTilde q‖)
    (h2a : ∀ j : Fin k, attractionIndexSet aBar xBar j = ∅ →
      ∀ q : Fin k, ∀ p ∈ attractionIndexSet aBar xBar q,
        ‖aTilde p - xTilde q‖ < ‖aTilde p - xTilde j‖)
    (hcand : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      xTilde j = aubinCandidate aBar xBar aTilde j) :
    xTilde ∈ localSolutionSet (k := k) aTilde := by
  have hattr_eq : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      attractionIndexSet aTilde xTilde j = attractionIndexSet aBar xBar j :=
    fun j hj ↦ attractionIndexSet_eq_bar_of_strict hxBar h1a hj
  have hattr_empty : ∀ j : Fin k, attractionIndexSet aBar xBar j = ∅ →
      attractionIndexSet aTilde xTilde j = ∅ := fun j hj ↦ by
    ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
    obtain ⟨q, hq, _⟩ := existsUnique_attractionIndexSet_of_nontrivial hxBar p
    exact (h2a j hj q p hq).not_ge ((mem_attractionIndexSet_iff aTilde xTilde j p).mp hp q)
  have hJ : ∀ i : Fin m, (activeIndexSet aTilde xTilde i).card = 1 := fun i ↦ by
    obtain ⟨j₀, hj₀, _⟩ := existsUnique_attractionIndexSet_of_nontrivial hxBar i
    have hset : activeIndexSet aTilde xTilde i = {j₀} := by
      ext q; rw [mem_activeIndexSet_iff_mem_attractionIndexSet, mem_attractionIndexSet_iff,
        Finset.mem_singleton]
      refine ⟨fun hmin ↦ by_contra fun hqj ↦
        (h1a j₀ ⟨i, hj₀⟩ i hj₀ q hqj).not_ge (hmin j₀), fun hq r ↦ ?_⟩
      subst hq; by_cases hrq : r = q
      · subst hrq; exact le_rfl
      · exact (h1a q ⟨i, hj₀⟩ i hj₀ r hrq).le
    rw [hset, Finset.card_singleton]
  have h21 : ∀ j : Fin k, (attractionIndexSet aTilde xTilde j).Nonempty →
      xTilde j = ((attractionIndexSet aTilde xTilde j).card : ℝ)⁻¹ •
        ∑ i ∈ attractionIndexSet aTilde xTilde j, aTilde i := fun j hj ↦ by
    by_cases hj_bar : (attractionIndexSet aBar xBar j).Nonempty
    · rw [hattr_eq j hj_bar]; exact hcand j hj_bar
    · rw [hattr_empty j (Finset.not_nonempty_iff_eq_empty.mp hj_bar)] at hj
      exact False.elim (Finset.not_nonempty_empty hj)
  have h22 : ∀ j : Fin k, attractionIndexSet aTilde xTilde j = ∅ →
      xTilde j ∉ attractionBallUnion aTilde xTilde := fun j hj hmem ↦ by
    have hj_bar : attractionIndexSet aBar xBar j = ∅ := by_contra fun hne ↦ by
      have hj_ne := Finset.nonempty_iff_ne_empty.mpr hne
      rw [hattr_eq j hj_ne] at hj; exact hj_ne.ne_empty hj
    rw [mem_attractionBallUnion_iff] at hmem; obtain ⟨q, p, hp, hle⟩ := hmem
    have hq_bar : (attractionIndexSet aBar xBar q).Nonempty := by_contra fun hq_emp ↦ by
      rw [hattr_empty q (Finset.not_nonempty_iff_eq_empty.mp hq_emp)] at hp
      exact Finset.notMem_empty p hp
    rw [hattr_eq q hq_bar] at hp
    have hlt := h2a j hj_bar q p hp
    rw [norm_sub_rev (xTilde j) (aTilde p)] at hle; linarith
  exact (sufficient_optimality_condition hc1 hJ h21 h22).isLocalSolution

private lemma aubin_claim2_dist_le {n m k : ℕ} [NeZero k]
    (aBar : Fin m → EuclideanSpace ℝ (Fin n)) (xBar : Fin k → EuclideanSpace ℝ (Fin n))
    (a aTilde : Fin m → EuclideanSpace ℝ (Fin n))
    {x xTilde : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx_eq : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      x j = aubinCandidate aBar xBar a j)
    (hxTilde_eq : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      xTilde j = aubinCandidate aBar xBar aTilde j)
    (hxTilde_inert : ∀ j : Fin k, ¬ (attractionIndexSet aBar xBar j).Nonempty →
      xTilde j = x j) :
    ∑ j : Fin k, ‖x j - xTilde j‖ ≤ (k : ℝ) * ‖a - aTilde‖ := by
  calc ∑ j : Fin k, ‖x j - xTilde j‖
      ≤ ∑ _j : Fin k, ‖a - aTilde‖ := Finset.sum_le_sum fun j _ ↦ by
        by_cases hj : (attractionIndexSet aBar xBar j).Nonempty
        · rw [hx_eq j hj, hxTilde_eq j hj]; exact aubinCandidate_lipschitz aBar xBar a aTilde j
        · rw [hxTilde_inert j hj, sub_self, norm_zero]; exact norm_nonneg _
    _ = (k : ℝ) * ‖a - aTilde‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Aubin (Lipschitz-like) property of the local solution map (coordinate form): at any
nontrivial local solution `(aBar, xBar)` satisfying condition `(C1)`, there exist `L₁ > 0`,
`ε > 0`, and `δ₁ > 0` such that every `x ∈ localSolutionSet a` with
`∑ j, ‖x j - xBar j‖ < ε` admits `xTilde ∈ localSolutionSet aTilde` within sum-norm distance
`L₁ * ‖a - aTilde‖`. -/
theorem aubin_property_of_F1_coords {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar) :
    ∃ L₁ > 0, ∃ ε > 0, ∃ δ₁ > 0, ∀ a aTilde : Fin m → EuclideanSpace ℝ (Fin n),
      ‖a - aBar‖ < δ₁ → ‖aTilde - aBar‖ < δ₁ →
        ∀ x ∈ localSolutionSet (k := k) a, ∑ j : Fin k, ‖x j - xBar j‖ < ε →
          ∃ xTilde ∈ localSolutionSet (k := k) aTilde,
            ∑ j : Fin k, ‖x j - xTilde j‖ ≤ L₁ * ‖a - aTilde‖ := by
  classical
  obtain ⟨r, hr, hnbhd⟩ := exists_aubin_neighborhood hxBar
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
  let L₁ : ℝ := (k : ℝ)
  let ε : ℝ := r / (2 * (k : ℝ))
  let δ₁ : ℝ := min (r / 2) (ε / 4)
  have hε_pos : 0 < ε := div_pos hr (mul_pos two_pos hk_pos)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hr) (by linarith)
  have hδ₁_lt_r : δ₁ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have h2δ₁_lt_ε : 2 * δ₁ < ε := by linarith [min_le_right (r / 2) (ε / 4)]
  have h2kε_eq : 2 * (k : ℝ) * ε = r := by dsimp only [ε]; field_simp [hk_pos.ne']
  refine ⟨L₁, hk_pos, ε, hε_pos, δ₁, hδ₁_pos, fun a aTilde ha haTilde x hx hx_ball ↦ ?_⟩
  have hx_r : ‖x - xBar‖ < r := (pi_norm_lt_iff hr).2 fun j ↦ by
    calc ‖(x - xBar) j‖ ≤ ∑ q : Fin k, ‖x q - xBar q‖ :=
          Finset.single_le_sum (fun q _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ < ε := hx_ball
      _ ≤ 2 * (k : ℝ) * ε := by nlinarith
      _ = r := h2kε_eq
  obtain ⟨_, h1a_x, _⟩ := hnbhd a x (ha.trans hδ₁_lt_r) hx_r
  have hx_eq : ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
      x j = aubinCandidate aBar xBar a j := fun j hj ↦ by
    have hattr := attractionIndexSet_eq_bar_of_strict hxBar h1a_x hj
    rw [eq_inv_card_smul_sum_of_isLocalSolution hx (hattr ▸ hj), hattr]; rfl
  let xTilde : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦
    if (attractionIndexSet aBar xBar j).Nonempty then aubinCandidate aBar xBar aTilde j else x j
  have hxTilde_sum : ∑ j : Fin k, ‖xTilde j - xBar j‖ < r := by
    have hcomp : ∀ j : Fin k, ‖xTilde j - xBar j‖ ≤ 2 * δ₁ + ‖x j - xBar j‖ := fun j ↦ by
      by_cases hj : (attractionIndexSet aBar xBar j).Nonempty
      · have hxt : xTilde j = aubinCandidate aBar xBar aTilde j := by simp [xTilde, hj]
        rw [hxt]
        have htri1 : ‖aubinCandidate aBar xBar aTilde j - xBar j‖ ≤
            ‖aubinCandidate aBar xBar aTilde j - aubinCandidate aBar xBar a j‖ +
              ‖x j - xBar j‖ := by
          have hs : aubinCandidate aBar xBar aTilde j - xBar j =
              (aubinCandidate aBar xBar aTilde j - aubinCandidate aBar xBar a j) +
                (x j - xBar j) := by rw [← hx_eq j hj]; abel
          rw [hs]; exact norm_add_le _ _
        have htri2 : ‖aTilde - a‖ ≤ ‖aTilde - aBar‖ + ‖a - aBar‖ := by
          have hs : aTilde - a = (aTilde - aBar) - (a - aBar) := by abel
          rw [hs]; exact norm_sub_le _ _
        linarith [aubinCandidate_lipschitz aBar xBar aTilde a j]
      · have hxt : xTilde j = x j := by simp [xTilde, hj]
        rw [hxt]; linarith [hδ₁_pos]
    calc ∑ j : Fin k, ‖xTilde j - xBar j‖
        ≤ ∑ j : Fin k, (2 * δ₁ + ‖x j - xBar j‖) := Finset.sum_le_sum fun j _ ↦ hcomp j
      _ = (k : ℝ) * (2 * δ₁) + ∑ j : Fin k, ‖x j - xBar j‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ < (k : ℝ) * ε + ε := by linarith [mul_lt_mul_of_pos_left h2δ₁_lt_ε hk_pos]
      _ ≤ 2 * (k : ℝ) * ε := by nlinarith
      _ = r := h2kε_eq
  have hxTilde_r : ‖xTilde - xBar‖ < r := (pi_norm_lt_iff hr).2 fun j ↦
    (Finset.single_le_sum (fun q _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans_lt hxTilde_sum
  obtain ⟨hc1_tilde, h1a_tilde, h2a_tilde⟩ := hnbhd aTilde xTilde (haTilde.trans hδ₁_lt_r) hxTilde_r
  refine ⟨xTilde, aubin_claim1_mem_localSolutionSet hxBar hc1_tilde h1a_tilde h2a_tilde
      (fun j hj ↦ by simp [xTilde, hj]), ?_⟩
  exact aubin_claim2_dist_le aBar xBar a aTilde hx_eq
    (fun j hj ↦ by simp [xTilde, hj]) (fun j hj ↦ by simp [xTilde, hj])

/-- Aubin (Lipschitz-like) property of the local solution map into `PiLp 1`: at any nontrivial
local solution `(aBar, xBar)` satisfying condition `(C1)`, there exist `L₁ > 0`, `ε > 0`, and
`δ₁ > 0` such that `(WithLp.toLp 1 '' localSolutionSet a) ∩ Metric.ball (WithLp.toLp 1 xBar) ε ⊆
(WithLp.toLp 1 '' localSolutionSet aTilde) + (L₁ * ‖a - aTilde‖) • Metric.closedBall 0 1`
whenever `‖a - aBar‖ < δ₁` and `‖aTilde - aBar‖ < δ₁`. -/
theorem aubin_property_of_F1 {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar) :
    ∃ L₁ > 0, ∃ ε > 0, ∃ δ₁ > 0, ∀ a aTilde : Fin m → EuclideanSpace ℝ (Fin n),
      ‖a - aBar‖ < δ₁ → ‖aTilde - aBar‖ < δ₁ →
        (WithLp.toLp 1 '' localSolutionSet (k := k) a) ∩ Metric.ball (WithLp.toLp 1 xBar) ε ⊆
          (WithLp.toLp 1 '' localSolutionSet (k := k) aTilde) +
            (L₁ * ‖a - aTilde‖) •
              Metric.closedBall (0 : PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) 1 := by
  obtain ⟨L₁, hL₁, ε, hε, δ₁, hδ₁, hcoords⟩ := aubin_property_of_F1_coords (k := k) hxBar
  refine ⟨L₁, hL₁, ε, hε, δ₁, hδ₁, fun a aTilde ha haTilde z hz ↦ ?_⟩
  rcases hz with ⟨⟨x, hx, rfl⟩, hx_ball⟩
  rw [mem_ball_piLp1_iff] at hx_ball
  obtain ⟨xTilde, hxTilde, hbound⟩ := hcoords a aTilde ha haTilde x hx hx_ball
  exact mem_set_add_smul_closedBall_of_dist_le hxTilde (mul_nonneg hL₁.le (norm_nonneg _)) hbound

private lemma exists_isClosed_graph_localSolutionSet_inter_nhds {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar) :
    ∃ W ∈ 𝓝 (aBar, WithLp.toLp 1 xBar),
      IsClosed (SetValuedMap.graph
        (fun a : Fin m → EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 1 '' localSolutionSet (k := k) a) ∩ W) := by
  let X := Fin m → EuclideanSpace ℝ (Fin n)
  let Y := PiLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  let F : X → Set Y := fun a ↦ WithLp.toLp 1 '' localSolutionSet (k := k) a
  obtain ⟨r, hr, hnbhd⟩ := exists_aubin_neighborhood hxBar
  let W : Set (X × Y) := Metric.closedBall (aBar, WithLp.toLp 1 xBar) (r / 2)
  have hr2 : 0 < r / 2 := half_pos hr
  have hr2_lt : r / 2 < r := half_lt_self hr
  have hmem_W_bounds : ∀ p : X × Y, p ∈ W → ‖p.1 - aBar‖ < r ∧ ‖p.2.ofLp - xBar‖ < r := by
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
    refine ⟨(dist_eq_norm p.1 aBar ▸ hp.1).trans_lt hr2_lt,
      (pi_norm_lt_iff hr).2 fun j ↦ ?_⟩
    have hsum : ∑ q : Fin k, ‖p.2.ofLp q - xBar q‖ ≤ r / 2 := by
      have hd : dist p.2 (WithLp.toLp 1 xBar) = ∑ q : Fin k, ‖p.2.ofLp q - xBar q‖ := by
        simpa using dist_toLp_one_eq_sum p.2.ofLp xBar
      linarith [hp.2]
    exact (Finset.single_le_sum (fun q _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans_lt
      (hsum.trans_lt hr2_lt)
  let S : Set (X × Y) := {p | ∀ j : Fin k, (attractionIndexSet aBar xBar j).Nonempty →
    p.2.ofLp j = aubinCandidate aBar xBar p.1 j}
  have hEq : SetValuedMap.graph F ∩ W = S ∩ W := by
    ext p; constructor
    · rintro ⟨hpF, hpW⟩
      refine ⟨fun j hj ↦ ?_, hpW⟩
      obtain ⟨x, hx, hzx⟩ := hpF
      have hof : p.2.ofLp = x := by rw [← hzx]
      obtain ⟨ha_r, hx_r⟩ := hmem_W_bounds p hpW
      rw [hof] at hx_r ⊢
      obtain ⟨_, h1a, _⟩ := hnbhd p.1 x ha_r hx_r
      have hattr := attractionIndexSet_eq_bar_of_strict hxBar h1a hj
      rw [eq_inv_card_smul_sum_of_isLocalSolution hx (hattr ▸ hj), hattr]; rfl
    · rintro ⟨hpS, hpW⟩
      refine ⟨⟨p.2.ofLp, ?_, rfl⟩, hpW⟩
      obtain ⟨ha_r, hx_r⟩ := hmem_W_bounds p hpW
      obtain ⟨hc1, h1a, h2a⟩ := hnbhd p.1 p.2.ofLp ha_r hx_r
      exact aubin_claim1_mem_localSolutionSet hxBar hc1 h1a h2a hpS
  have hS_closed : IsClosed S := by
    have hS_inter : S = ⋂ (j : Fin k) (_ : (attractionIndexSet aBar xBar j).Nonempty),
        {p : X × Y | p.2.ofLp j = aubinCandidate aBar xBar p.1 j} := by
      ext p; simp [S]
    rw [hS_inter]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ ?_
    · exact (continuous_apply j).comp
        ((PiLp.continuous_ofLp 1 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))).comp continuous_snd)
    · dsimp only [aubinCandidate]
      have hsum_cont : Continuous (fun p : X × Y ↦
          ∑ i ∈ attractionIndexSet aBar xBar j, p.1 i) :=
        continuous_finsetSum (attractionIndexSet aBar xBar j) fun i _ ↦
          (continuous_apply i).comp continuous_fst
      exact hsum_cont.const_smul ((attractionIndexSet aBar xBar j).card : ℝ)⁻¹
  refine ⟨W, Metric.closedBall_mem_nhds _ hr2, ?_⟩
  rw [hEq]
  exact hS_closed.inter Metric.isClosed_closedBall

/-- Canonical `VariationalAnalysis.HasAubinPropertyAt` characterization for the local solution map
$F_1 : \mathbf{a} \mapsto \mathrm{WithLp.toLp}\, 1 '' \mathrm{localSolutionSet}\, \mathbf{a}$ at any
nontrivial local solution `(aBar, xBar)`. -/
theorem hasAubinPropertyAt_localSolutionSet {n m k : ℕ} [NeZero k]
    {aBar : Fin m → EuclideanSpace ℝ (Fin n)} {xBar : Fin k → EuclideanSpace ℝ (Fin n)}
    (hxBar : IsNontrivialLocalSolution aBar xBar) :
    VariationalAnalysis.HasAubinPropertyAt
      (fun a : Fin m → EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 1 '' localSolutionSet (k := k) a)
      aBar (WithLp.toLp 1 xBar) := by
  rw [VariationalAnalysis.hasAubinPropertyAt_iff_subset_add_closedBall]
  obtain ⟨L₁, hL₁, ε, hε, δ₁, hδ₁, haubin⟩ := aubin_property_of_F1 (k := k) hxBar
  refine ⟨⟨xBar, hxBar.isLocalSolution, rfl⟩,
    exists_isClosed_graph_localSolutionSet_inter_nhds hxBar,
    Metric.ball aBar δ₁, Metric.ball_mem_nhds aBar hδ₁,
    Metric.ball (WithLp.toLp 1 xBar) ε, Metric.ball_mem_nhds _ hε,
    L₁, hL₁.le, fun a ha aTilde haTilde ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha haTilde
  exact haubin a aTilde ha haTilde

end AubinProperty

end Papers.arxiv_1810_02057
