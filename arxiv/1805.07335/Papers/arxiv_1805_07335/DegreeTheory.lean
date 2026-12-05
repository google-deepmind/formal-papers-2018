module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v1),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.BoundaryTransfer

import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Maximal Monotone Degree: Stabilization, Definition, Normalization, and Solvability

Section 2 of Mohammad Niksirat (`arXiv:1805.07335v1`, lines 311–457):

1. **Stepwise filtration inclusions and orthogonal projections** (`BrowderTonFiltration.stepIncl`,
   `BrowderTonFiltration.stepProj`): orthogonal splitting $Y_{m+1} = \iota_m(Y_m) \oplus \ker P_m$
   with contraction and dual-approximation compatibility.
2. **Dimensional stabilization of the finite-rank Brouwer degree**
   (`stepwise_finiteDimBrouwerDegree_eq` and `eventually_constant_finiteDimBrouwerDegree`):
   for $0 \notin \mathrm{cl}\, T(\partial D)$ and sufficiently small $\varepsilon > 0$, the Brouwer
   degree $\deg_B(\tilde{T}_{n,\varepsilon_n}, D_n, 0)$ stabilizes for large $n$ and small
   $\varepsilon_n \cdot \text{`filtrationScale`}\ F\ n$, independently of $\varepsilon_n$,
   the Hilbert-norm $\varepsilon_n$-selection $T_{n,\varepsilon_n}$, and
   $\varepsilon \in (0, \varepsilon_0)$.
3. **Maximal monotone topological degree** (`maximalMonotoneDegree`, `maximalMonotoneDegreeAt`,
   Definition 2.3, Equation (2.4)), duality-map normalization (`maximalMonotoneDegree_dualityMap`),
   and **Solvability Theorem** (`exists_mem_zero_mem_of_maximalMonotoneDegree_ne_zero`,
   `main.tex` Theorem 2.5, lines 428–433).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v1`), Section 2:
- Definition 2.3 and Equation (2.4) (lines 311–325)
- Proposition 2.4 (stability in $n$) and Equations (2.5), (2.6), (2.7), (2.8) (lines 327–423)
- Theorem 2.5 (solvability, lines 428–457)

## Formalization notes

- In `main.tex` (Proposition 2.4, lines 327–385), stepwise stabilization requires
  $\varepsilon_n \cdot \text{`filtrationScale`}\ F\ n \to 0$ (since $Y_n$ carries the ambient norm
  of $Y$ while $T_{n,\varepsilon_n}$ is an $\varepsilon_n$-selection in the Hilbert norm of $H_n$),
  local boundedness of $T$ (`IsLocallyBoundedMap T`, automatic when $Y = X$), and closed-range
  topological embedding `IsBoundedBelowCLM i` (without requiring dense range).
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u v

/-! ### Stepwise filtration inclusions and orthogonal projections -/

namespace BrowderTonFiltration

section StepMaps
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : BrowderTonFiltration Y)

/-- Canonical continuous linear inclusion $\iota_m : Y_m \toL[\mathbb{R}] Y_{m+1}$ between
consecutive Browder–Ton filtration subspaces. -/
@[expose] noncomputable def stepIncl (m : ℕ) : F.subspace m →L[ℝ] F.subspace (m + 1) :=
  LinearMap.toContinuousLinearMap (Submodule.inclusion (F.monotone_subspace m))

/-- `stepIncl F m u` has the same underlying ambient vector in `Y` as `u`. -/
@[simp, grind =] theorem stepIncl_val (m : ℕ) (u : F.subspace m) :
    ((F.stepIncl m u : F.subspace (m + 1)) : Y) = (u : Y) := rfl

/-- Canonical orthogonal projection $P_m : Y_{m+1} \toL[\mathbb{R}] Y_m$ induced by the Hilbert
orthogonal projection onto $H_m \le H_{m+1}$. -/
@[expose] noncomputable def stepProj (m : ℕ) : F.subspace (m + 1) →L[ℝ] F.subspace m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ F.subspaceEquiv m
        ⟨(F.hilbertSubspace m).starProjection ((F.subspaceEquiv (m + 1)).symm y : F.H),
          (F.hilbertSubspace m).starProjection_apply_mem _⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; ext; simp
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp }

/-- `stepIncl F m u` corresponds to the same ambient vector in `F.H` under `subspaceEquiv`. -/
theorem coe_subspaceEquiv_symm_stepIncl (m : ℕ) (u : F.subspace m) :
    ((F.subspaceEquiv (m + 1)).symm (F.stepIncl m u) : F.H) =
      ((F.subspaceEquiv m).symm u : F.H) :=
  F.coe_subspaceEquiv_symm_inclusion (Nat.le_succ m) u

/-- `stepProj F m` is a left inverse to `stepIncl F m`. -/
@[simp, grind =] theorem stepProj_stepIncl (m : ℕ) (u : F.subspace m) :
    F.stepProj m (F.stepIncl m u) = u := by
  have hmem : ((F.subspaceEquiv m).symm u : F.H) ∈ F.hilbertSubspace m :=
    ((F.subspaceEquiv m).symm u).2
  apply (F.subspaceEquiv m).symm.injective
  ext
  simp only [stepProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    (F.subspaceEquiv m).symm_apply_apply, F.coe_subspaceEquiv_symm_stepIncl]
  exact (F.hilbertSubspace m).starProjection_eq_self_iff.mpr hmem

/-- `stepIncl F m` preserves the induced Hilbert inner product. -/
theorem hilbertInner_stepIncl (m : ℕ) (u v : F.subspace m) :
    F.hilbertInner (m + 1) (F.stepIncl m u) (F.stepIncl m v) = F.hilbertInner m u v := by
  rw [F.hilbertInner_def, F.hilbertInner_def]
  exact congrArg₂ (inner ℝ) (F.coe_subspaceEquiv_symm_stepIncl m u)
    (F.coe_subspaceEquiv_symm_stepIncl m v)

/-- `stepIncl F m` preserves the induced Hilbert norm. -/
theorem hilbertNorm_stepIncl (m : ℕ) (u : F.subspace m) :
    F.hilbertNorm (m + 1) (F.stepIncl m u) = F.hilbertNorm m u := by
  rw [F.hilbertNorm_def, F.hilbertNorm_def]
  exact congrArg norm (F.coe_subspaceEquiv_symm_stepIncl m u)

/-- Orthogonality of $x - \iota_m(P_m x)$ to $\iota_m(Y_m)$ in `F.subspace (m + 1)`. -/
theorem hilbertInner_sub_stepIncl_stepProj_stepIncl (m : ℕ)
    (x : F.subspace (m + 1)) (v : F.subspace m) :
    F.hilbertInner (m + 1) (x - F.stepIncl m (F.stepProj m x)) (F.stepIncl m v) = 0 := by
  rw [F.hilbertInner_def, map_sub]
  have hproj_coe : ((F.subspaceEquiv (m + 1)).symm (F.stepIncl m (F.stepProj m x)) : F.H) =
      (F.hilbertSubspace m).starProjection ((F.subspaceEquiv (m + 1)).symm x : F.H) := by
    rw [F.coe_subspaceEquiv_symm_stepIncl]
    change (((F.subspaceEquiv m).symm (F.subspaceEquiv m
      ⟨(F.hilbertSubspace m).starProjection _, _⟩) : F.hilbertSubspace m) : F.H) = _
    rw [(F.subspaceEquiv m).symm_apply_apply]
  have hv_coe : ((F.subspaceEquiv (m + 1)).symm (F.stepIncl m v) : F.H) =
      ((F.subspaceEquiv m).symm v : F.H) :=
    F.coe_subspaceEquiv_symm_stepIncl m v
  change inner ℝ
    (((F.subspaceEquiv (m + 1)).symm x : F.H) -
      ((F.subspaceEquiv (m + 1)).symm (F.stepIncl m (F.stepProj m x)) : F.H))
    (((F.subspaceEquiv (m + 1)).symm (F.stepIncl m v) : F.H)) = 0
  rw [hproj_coe, hv_coe, inner_sub_left, sub_eq_zero,
    Submodule.inner_starProjection_left_eq_right (F.hilbertSubspace m)
      ((F.subspaceEquiv (m + 1)).symm x : F.H) ((F.subspaceEquiv m).symm v : F.H),
    (F.hilbertSubspace m).starProjection_eq_self_iff.mpr ((F.subspaceEquiv m).symm v).2]

/-- Orthogonality `(x - ι_m(P_m x), ι_m(P_m y)) = 0` in `F.subspace (m + 1)`. -/
theorem hilbertInner_sub_stepIncl_stepProj (m : ℕ) (x y : F.subspace (m + 1)) :
    F.hilbertInner (m + 1)
      (x - F.stepIncl m (F.stepProj m x)) (F.stepIncl m (F.stepProj m y)) = 0 :=
  F.hilbertInner_sub_stepIncl_stepProj_stepIncl m x (F.stepProj m y)

/-- Adjoint relation `(P_m x, v)_m = (x, ι_m v)_{m+1}`. -/
theorem hilbertInner_stepProj_left (m : ℕ) (x : F.subspace (m + 1)) (v : F.subspace m) :
    F.hilbertInner m (F.stepProj m x) v = F.hilbertInner (m + 1) x (F.stepIncl m v) := by
  have horth := F.hilbertInner_sub_stepIncl_stepProj_stepIncl m x v
  rw [F.hilbertInner_sub_left, sub_eq_zero, F.hilbertInner_stepIncl] at horth
  exact horth.symm

/-- Contraction bound `F.hilbertNorm m (F.stepProj m x) ≤ F.hilbertNorm (m + 1) x`. -/
theorem hilbertNorm_stepProj_le (m : ℕ) (x : F.subspace (m + 1)) :
    F.hilbertNorm m (F.stepProj m x) ≤ F.hilbertNorm (m + 1) x := by
  rw [← F.hilbertNorm_stepIncl m]
  have hpyth : F.hilbertNorm (m + 1) x ^ 2 =
      F.hilbertNorm (m + 1) (x - F.stepIncl m (F.stepProj m x)) ^ 2 +
        F.hilbertNorm (m + 1) (F.stepIncl m (F.stepProj m x)) ^ 2 := by
    have hsplit : x = (x - F.stepIncl m (F.stepProj m x)) + F.stepIncl m (F.stepProj m x) := by abel
    conv_lhs => rw [hsplit]
    rw [← F.hilbertInner_self_eq_hilbertNorm_sq, F.hilbertInner_add_left,
      F.hilbertInner_add_right, F.hilbertInner_add_right,
      F.hilbertInner_sub_stepIncl_stepProj m x x,
      F.hilbertInner_comm (m + 1) (F.stepIncl m (F.stepProj m x)),
      F.hilbertInner_sub_stepIncl_stepProj m x x,
      F.hilbertInner_self_eq_hilbertNorm_sq, F.hilbertInner_self_eq_hilbertNorm_sq]
    ring
  nlinarith [sq_nonneg (F.hilbertNorm (m + 1) (x - F.stepIncl m (F.stepProj m x))),
    F.hilbertNorm_nonneg (m + 1) (F.stepIncl m (F.stepProj m x)), F.hilbertNorm_nonneg (m + 1) x]

/-- Compatibility of `stepProj` with `F.approxDual`: $P_m(\hat{x}_{m+1}) = \hat{x}_m$. -/
@[simp, grind =] theorem stepProj_approxDual {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : Y →L[ℝ] X) (m : ℕ) (xstar : StrongDual ℝ X) :
    F.stepProj m (F.approxDual i (m + 1) xstar) = F.approxDual i m xstar := by
  rw [← sub_eq_zero, ← F.hilbertInner_self_eq_zero m]
  rw [F.hilbertInner_sub_left, F.hilbertInner_stepProj_left, F.hilbertInner_approxDual,
    F.stepIncl_val, F.hilbertInner_approxDual, sub_self]

/-- Compatibility of `stepProj` with `F.approxDuality`: $P_m(J_{m+1}(u)) = J_m(u)$. -/
@[simp, grind =] theorem stepProj_approxDuality {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X) (m : ℕ) (y : Y) :
    F.stepProj m (F.approxDuality i (m + 1) y) = F.approxDuality i m y :=
  F.stepProj_approxDual i m _
end StepMaps
end BrowderTonFiltration

/-! ### Stepwise Brouwer degree stabilization (`main.tex` Proposition, lines 327–423) -/
section StepwiseDegreeStability

private lemma exists_subseq_weak_uniformConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {u : ℕ → E} (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (z : E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := E)) (0 : E) R)
  obtain ⟨_, ⟨z, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦ ⟨u k, hR (Set.mem_range_self k), rfl⟩
  exact ⟨z, φ, hφ, hlim⟩

private lemma exists_subseq_weakDual_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {xstar : ℕ → StrongDual ℝ E} {C : ℝ} (hC : ∀ k, ‖xstar k‖ ≤ C) :
    ∃ (f : StrongDual ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ StrongDual.toWeakDual (xstar (φ k))) atTop
        (𝓝 (StrongDual.toWeakDual f)) := by
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl) (0 : StrongDual ℝ E) C)
  obtain ⟨_, ⟨f, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦
    ⟨xstar k, mem_closedBall_zero_iff.mpr (hC k), rfl⟩
  exact ⟨f, φ, hφ, tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
      (NormedSpace.inclusionInDoubleDual ℝ E x)⟩

/-- **Selection–projection homotopy non-vanishing** (`main.tex` Equation (2.7),
lines 365–381): for sufficiently large $m$ and sufficiently small scaled tolerances, the convex
homotopy $(1 - t)\tilde{T}_{m,\varepsilon_1} + t P_m \circ \tilde{T}_{m+1,\varepsilon_2} \circ
\iota_m$ has no zeros on $\partial D_m$. -/
theorem exists_threshold_stepProj_selection_homotopy_ne_zero
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D))) :
    ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ ∀ m ≥ M, ∀ {ε₁ ε₂ : ℝ},
      ε₁ * filtrationScale F m < δ → ε₂ * filtrationScale F (m + 1) < δ →
      ∀ {g : F.subspace m → F.subspace m} {f : F.subspace (m + 1) → F.subspace (m + 1)},
        IsHilbertEpsSelection F m (fun x ↦ F.approxMap i m T x.1) ε₁ g →
        IsHilbertEpsSelection F (m + 1) (fun x ↦ F.approxMap i (m + 1) T x.1) ε₂ f →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier (F.slice m D),
          (1 - t) • regApproxMap F i m g ε u +
            t • F.stepProj m (regApproxMap F i (m + 1) f ε (F.stepIncl m u)) ≠ 0 := by
  by_contra! hall
  choose m hm ε₁ ε₂ hε₁_lt hε₂_lt g f hg hf t ht u hu hzero using
    fun k : ℕ ↦ hall k (1 / ((k : ℝ) + 1)) (by positivity)
  have hε₁_pos (k : ℕ) : 0 < ε₁ k := (hg k).pos
  have hε₂_pos (k : ℕ) : 0 < ε₂ k := (hf k).pos
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hε₁_scale : Tendsto (fun k ↦ ε₁ k * filtrationScale F (m k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (hε₁_pos k).le (filtrationScale_pos F (m k)).le)
      (fun k ↦ (hε₁_lt k).le)
  have hε₂_scale : Tendsto (fun k ↦ ε₂ k * filtrationScale F (m k + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ mul_nonneg (hε₂_pos k).le (filtrationScale_pos F (m k + 1)).le)
      (fun k ↦ (hε₂_lt k).le)
  have hε₁_zero : Tendsto ε₁ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε₁_scale
      (fun k ↦ (hε₁_pos k).le)
      (fun k ↦ le_mul_of_one_le_right (hε₁_pos k).le (one_le_filtrationScale F (m k)))
  have hε₂_zero : Tendsto ε₂ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε₂_scale
      (fun k ↦ (hε₂_pos k).le)
      (fun k ↦ le_mul_of_one_le_right (hε₂_pos k).le (one_le_filtrationScale F (m k + 1)))
  have hfr_bdd : Bornology.IsBounded (frontier D) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
    exact (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
      ⟨R, fun _ hx ↦ Metric.isClosed_closedBall.closure_subset_iff.mpr hR
        (frontier_subset_closure hx)⟩
  have hu_fr (k : ℕ) : (u k : Y) ∈ frontier D := F.frontier_slice_subset (m k) hD (hu k)
  obtain ⟨z₀, φ₁, hφ₁, hz_weak⟩ := exists_subseq_weak_uniformConvex
    (hfr_bdd.subset (Set.range_subset_iff.mpr hu_fr))
  obtain ⟨t₀, ht₀, φ₂, hφ₂, ht_tend⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ ht (φ₁ k))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hz_weak_ψ : Tendsto (fun k ↦ toWeakSpace ℝ Y (u (ψ k) : Y)) atTop
      (𝓝 (toWeakSpace ℝ Y z₀)) := hz_weak.comp hφ₂.tendsto_atTop
  have ht_ψ : Tendsto (fun k ↦ t (ψ k)) atTop (𝓝 t₀) := ht_tend
  choose u₁ z₂₁ hx₁_mem hu₁_dist hg_dist using fun k ↦ (isHilbertEpsSelection_iff.mp (hg k)).2 (u k)
  choose xstar₁ hxstar₁_mem hxstar₁_eq using hx₁_mem
  choose u₂ z₂₂ hx₂_mem hu₂_dist hf_dist using
    fun k ↦ (isHilbertEpsSelection_iff.mp (hf k)).2 (F.stepIncl (m k) (u k))
  choose xstar₂ hxstar₂_mem hxstar₂_eq using hx₂_mem
  obtain ⟨Rs, hRs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hfr_bdd
  let R₀ := max Rs 0
  have hu_norm (k : ℕ) : ‖(u k : Y)‖ ≤ R₀ := by
    have h1 : ‖(u k : Y)‖ ≤ Rs := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRs (hu_fr k)
    exact h1.trans (le_max_left Rs 0)
  have hu₁_norm_diff (k : ℕ) : ‖(u₁ k : Y) - (u k : Y)‖ ≤ ‖F.embed‖ * ε₁ k := by
    rw [← Submodule.coe_sub]
    refine (F.norm_le_opNorm_embed_mul_hilbertNorm (m k) (u₁ k - u k)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F.embed)
    rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
    exact (hu₁_dist k).le
  have hu₂_norm_diff (k : ℕ) : ‖(u₂ k : Y) - (u k : Y)‖ ≤ ‖F.embed‖ * ε₂ k := by
    have hval : (u k : Y) = ((F.stepIncl (m k) (u k) : F.subspace (m k + 1)) : Y) :=
      (F.stepIncl_val (m k) (u k)).symm
    rw [hval, ← Submodule.coe_sub]
    refine (F.norm_le_opNorm_embed_mul_hilbertNorm (m k + 1)
      (u₂ k - F.stepIncl (m k) (u k))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F.embed)
    rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
    exact (hu₂_dist k).le
  have hu₁_diff_ψ : Tendsto (fun k ↦ (u₁ (ψ k) : Y) - (u (ψ k) : Y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₁ (ψ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
        (𝓝 ‖F.embed‖)).mul (hε₁_zero.comp hψ.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) (fun k ↦ hu₁_norm_diff (ψ k))
  have hu₂_diff_ψ : Tendsto (fun k ↦ (u₂ (ψ k) : Y) - (u (ψ k) : Y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₂ (ψ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
        (𝓝 ‖F.embed‖)).mul (hε₂_zero.comp hψ.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) (fun k ↦ hu₂_norm_diff (ψ k))
  have hp_proj_dist (k : ℕ) :
      F.hilbertNorm (m k) (F.stepProj (m k) (f k (F.stepIncl (m k) (u k))) -
        F.approxDual i (m k) (xstar₂ k)) ≤ ε₂ k := by
    have heq : F.stepProj (m k) (f k (F.stepIncl (m k) (u k))) - F.approxDual i (m k) (xstar₂ k) =
        F.stepProj (m k) (f k (F.stepIncl (m k) (u k)) - z₂₂ k) := by
      rw [map_sub, ← hxstar₂_eq k, F.stepProj_approxDual]
    rw [heq]
    exact (F.hilbertNorm_stepProj_le (m k) _).trans (hf_dist k).le
  have hzero_expand (k : ℕ) (v : F.subspace (m k)) :
      (1 - t k) * F.hilbertInner (m k)
          (g k (u k) - F.approxDual i (m k) (xstar₁ k)) v +
        t k * F.hilbertInner (m k)
          (F.stepProj (m k) (f k (F.stepIncl (m k) (u k))) -
            F.approxDual i (m k) (xstar₂ k)) v +
        ((1 - t k) * xstar₁ k (i (v : Y)) + t k * xstar₂ k (i (v : Y))) +
        ε * NormedSpace.dualityMap ℝ (i (u k : Y)) (i (v : Y)) = 0 := by
    have h0' := congrArg (fun x ↦ F.hilbertInner (m k) x v) (hzero k)
    rw [F.hilbertInner_zero_left] at h0'
    have hproj_reg :
        F.stepProj (m k) (regApproxMap F i (m k + 1) (f k) ε (F.stepIncl (m k) (u k))) =
        F.stepProj (m k) (f k (F.stepIncl (m k) (u k))) +
          ε • F.approxDuality i (m k) (u k : Y) := by
      rw [regApproxMap_apply, map_add, map_smul, F.stepProj_approxDuality, F.stepIncl_val]
    rw [hproj_reg] at h0'
    simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
      F.hilbertInner_approxDuality] at h0'
    simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual]
    linarith
  obtain ⟨w_raw, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₀
  let w : ∀ k, F.subspace (m k) := fun k ↦ ⟨w_raw (m k), hw_mem (m k)⟩
  have hw_tend_n : Tendsto (fun k ↦ (w k : Y)) atTop (𝓝 z₀) := hw_tend.comp hm_top
  have hw_tend_ψ : Tendsto (fun k ↦ (w (ψ k) : Y)) atTop (𝓝 z₀) :=
    hw_tend_n.comp hψ.tendsto_atTop
  have hw_bdd : ∃ Rw : ℝ, 0 ≤ Rw ∧ ∀ k, ‖(w k : Y)‖ ≤ Rw := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw_tend_n) 1 zero_lt_one
    let Mw := max
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun j ↦ ‖(w j : Y)‖)) (‖z₀‖ + 1)
    refine ⟨Mw, by positivity, fun k ↦ ?_⟩
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ ‖(w j : Y)‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have h1 := hN k (by omega); rw [dist_eq_norm] at h1
      calc
        ‖(w k : Y)‖ ≤ ‖(w k : Y) - z₀‖ + ‖z₀‖ := by simpa using norm_add_le ((w k : Y) - z₀) z₀
        _ ≤ 1 + ‖z₀‖ := add_le_add h1.le le_rfl
        _ ≤ Mw := (by linarith : 1 + ‖z₀‖ ≤ ‖z₀‖ + 1).trans (le_max_right _ _)
  obtain ⟨Rw, hRw0, hRw⟩ := hw_bdd
  have hH_uw_bound (k : ℕ) :
      F.hilbertNorm (m k) (u k - w k) ≤ filtrationScale F (m k) * (R₀ + Rw) := by
    refine (F.hilbertNorm_le_opNorm_symm_mul_norm (m k) (u k - w k)).trans ?_
    have hnorm : ‖u k - w k‖ ≤ R₀ + Rw := by
      change ‖(u k : Y) - (w k : Y)‖ ≤ R₀ + Rw
      exact (norm_sub_le _ _).trans (add_le_add (hu_norm k) (hRw k))
    have hsc : ‖((F.subspaceEquiv (m k)).symm : F.subspace (m k) →L[ℝ] F.hilbertSubspace (m k))‖ ≤
        filtrationScale F (m k) := by
      rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsc (by positivity))
  have hmono_lower : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      -δ < (1 - t (ψ k)) * xstar₁ (ψ k) (i ((u (ψ k) : Y) - (w (ψ k) : Y))) +
        t (ψ k) * xstar₂ (ψ k) (i ((u (ψ k) : Y) - (w (ψ k) : Y))) := by
    intro δ hδ
    have h1 := tendsto_monotone_approx_shift_lower_bound hT hz_weak_ψ hu₁_diff_ψ hw_tend_ψ
      (fun k ↦ hxstar₁_mem (ψ k)) (δ / 2) (half_pos hδ)
    have h2 := tendsto_monotone_approx_shift_lower_bound hT hz_weak_ψ hu₂_diff_ψ hw_tend_ψ
      (fun k ↦ hxstar₂_mem (ψ k)) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with k hk1 hk2
    have ht_nonneg : 0 ≤ t (ψ k) := (ht (ψ k)).1
    have h1t_nonneg : 0 ≤ 1 - t (ψ k) := sub_nonneg.mpr (ht (ψ k)).2
    have hcomb1 := mul_le_mul_of_nonneg_left hk1.le h1t_nonneg
    have hcomb2 := mul_le_mul_of_nonneg_left hk2.le ht_nonneg
    linarith
  have hJ_uw_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((u (ψ k) : Y) - (w (ψ k) : Y))) < δ := by
    intro δ hδ
    have hεδ : 0 < ε * δ := mul_pos hε hδ
    have hεδ4 : 0 < ε * δ / 4 := by positivity
    have h1 := hmono_lower (ε * δ / 4) hεδ4
    have h2 : ∀ᶠ k in atTop, ε₁ (ψ k) * filtrationScale F (m (ψ k)) * (R₀ + Rw) < ε * δ / 4 := by
      have ht1 :
          Tendsto (fun k ↦ ε₁ (ψ k) * filtrationScale F (m (ψ k)) * (R₀ + Rw)) atTop (𝓝 0) := by
        simpa using Tendsto.mul (hε₁_scale.comp hψ.tendsto_atTop)
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ R₀ + Rw) atTop (𝓝 (R₀ + Rw)))
      filter_upwards [ht1.eventually (Iio_mem_nhds hεδ4)] with k hk using hk
    have h3 : ∀ᶠ k in atTop, ε₂ (ψ k) * filtrationScale F (m (ψ k)) * (R₀ + Rw) < ε * δ / 4 := by
      have hle_scale (k : ℕ) :
          ε₂ (ψ k) * filtrationScale F (m (ψ k)) * (R₀ + Rw) ≤
            (ε₂ (ψ k) * filtrationScale F (m (ψ k) + 1)) * (R₀ + Rw) := by
        have hsc_le : filtrationScale F (m (ψ k)) ≤ filtrationScale F (m (ψ k) + 1) := by
          rw [filtrationScale_def, filtrationScale_def]
          have hop_le :
              ‖((F.subspaceEquiv (m (ψ k))).symm :
                F.subspace (m (ψ k)) →L[ℝ] F.hilbertSubspace (m (ψ k)))‖ ≤
              ‖((F.subspaceEquiv (m (ψ k) + 1)).symm :
                F.subspace (m (ψ k) + 1) →L[ℝ] F.hilbertSubspace (m (ψ k) + 1))‖ := by
            refine ContinuousLinearMap.opNorm_le_bound
              ((F.subspaceEquiv (m (ψ k))).symm :
                F.subspace (m (ψ k)) →L[ℝ] F.hilbertSubspace (m (ψ k))) (norm_nonneg _) fun y ↦ ?_
            change F.hilbertNorm (m (ψ k)) y ≤
              ‖((F.subspaceEquiv (m (ψ k) + 1)).symm :
                F.subspace (m (ψ k) + 1) →L[ℝ] F.hilbertSubspace (m (ψ k) + 1))‖ * ‖y‖
            rw [← F.hilbertNorm_stepIncl (m (ψ k)) y]
            have hval_eq : ‖y‖ = ‖F.stepIncl (m (ψ k)) y‖ := by
              change ‖(y : Y)‖ = ‖((F.stepIncl (m (ψ k)) y : F.subspace (m (ψ k) + 1)) : Y)‖
              rw [F.stepIncl_val]
            rw [hval_eq]
            exact F.hilbertNorm_le_opNorm_symm_mul_norm (m (ψ k) + 1) _
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsc_le (hε₂_pos (ψ k)).le) (by positivity)
      have ht2 :
          Tendsto (fun k ↦ (ε₂ (ψ k) * filtrationScale F (m (ψ k) + 1)) * (R₀ + Rw))
            atTop (𝓝 0) := by
        simpa using Tendsto.mul (hε₂_scale.comp hψ.tendsto_atTop)
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ R₀ + Rw) atTop (𝓝 (R₀ + Rw)))
      filter_upwards [ht2.eventually (Iio_mem_nhds hεδ4)] with k hk using (hle_scale k).trans_lt hk
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
    have hsel1 : |F.hilbertInner (m (ψ k))
        (g (ψ k) (u (ψ k)) - F.approxDual i (m (ψ k)) (xstar₁ (ψ k)))
        (u (ψ k) - w (ψ k))| ≤ ε₁ (ψ k) * filtrationScale F (m (ψ k)) * (R₀ + Rw) := by
      refine (F.abs_hilbertInner_le (m (ψ k)) _ _).trans ?_
      have hd1 : F.hilbertNorm (m (ψ k))
          (g (ψ k) (u (ψ k)) - F.approxDual i (m (ψ k)) (xstar₁ (ψ k))) ≤ ε₁ (ψ k) := by
        rw [hxstar₁_eq (ψ k)]; exact (hg_dist (ψ k)).le
      exact (mul_le_mul hd1 (hH_uw_bound (ψ k))
        (F.hilbertNorm_nonneg _ _) (hε₁_pos (ψ k)).le).trans_eq (by ring)
    have hsel2 : |F.hilbertInner (m (ψ k))
        (F.stepProj (m (ψ k)) (f (ψ k) (F.stepIncl (m (ψ k)) (u (ψ k)))) -
          F.approxDual i (m (ψ k)) (xstar₂ (ψ k)))
        (u (ψ k) - w (ψ k))| ≤ ε₂ (ψ k) * filtrationScale F (m (ψ k)) * (R₀ + Rw) :=
      ((F.abs_hilbertInner_le (m (ψ k)) _ _).trans
        (mul_le_mul (hp_proj_dist (ψ k)) (hH_uw_bound (ψ k))
          (F.hilbertNorm_nonneg _ _) (hε₂_pos (ψ k)).le)).trans_eq (by ring)
    have hcomb_sel :
        |(1 - t (ψ k)) * F.hilbertInner (m (ψ k))
            (g (ψ k) (u (ψ k)) - F.approxDual i (m (ψ k)) (xstar₁ (ψ k))) (u (ψ k) - w (ψ k)) +
          t (ψ k) * F.hilbertInner (m (ψ k))
            (F.stepProj (m (ψ k)) (f (ψ k) (F.stepIncl (m (ψ k)) (u (ψ k)))) -
              F.approxDual i (m (ψ k)) (xstar₂ (ψ k))) (u (ψ k) - w (ψ k))| <
          ε * δ / 2 := by
      have ht_nn : 0 ≤ t (ψ k) := (ht (ψ k)).1
      have h1t_nn : 0 ≤ 1 - t (ψ k) := sub_nonneg.mpr (ht (ψ k)).2
      calc
        |_ + _| ≤ |(1 - t (ψ k)) * _| + |t (ψ k) * _| := abs_add_le _ _
        _ = (1 - t (ψ k)) * |_| + t (ψ k) * |_| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t_nn, abs_of_nonneg ht_nn]
        _ ≤ (1 - t (ψ k)) * (ε * δ / 4) + t (ψ k) * (ε * δ / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsel1.trans hk2.le) h1t_nn)
            (mul_le_mul_of_nonneg_left (hsel2.trans hk3.le) ht_nn)
        _ = ε * δ / 4 := by ring
        _ < ε * δ / 2 := by linarith
    have heq0 := hzero_expand (ψ k) (u (ψ k) - w (ψ k))
    rw [Submodule.coe_sub] at heq0
    have heps_lt : ε * NormedSpace.dualityMap ℝ (i (u (ψ k) : Y))
        (i ((u (ψ k) : Y) - (w (ψ k) : Y))) < ε * δ := by
      linarith [heq0, hk1, (abs_lt.mp hcomb_sel).1]
    exact lt_of_mul_lt_mul_left heps_lt hε.le
  have hJ_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((u (ψ k) : Y) - z₀)) < δ := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by positivity
    have h1 := hJ_uw_upper (δ / 2) hδ2
    have h2 : ∀ᶠ k in atTop, ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) < δ / 2 := by
      have ht : Tendsto (fun k ↦ ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖)) atTop (𝓝 0) := by
        simpa using
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖ * R₀) atTop (𝓝 (‖i‖ * R₀))).mul
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
              (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend_ψ)))
      filter_upwards [ht.eventually (Iio_mem_nhds hδ2)] with k hk using hk
    filter_upwards [h1, h2] with k hk1 hk2
    have hsplit : NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((u (ψ k) : Y) - z₀)) =
        NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((u (ψ k) : Y) - (w (ψ k) : Y))) +
        NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀)) := by
      rw [← map_add, ← map_add]
      exact congrArg (NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)))
        (congrArg i (sub_add_sub_cancel _ _ _).symm)
    have htail : |NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀))| ≤
        ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) := by
      calc
        |NormedSpace.dualityMap ℝ (i (u (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀))| ≤
            ‖NormedSpace.dualityMap ℝ (i (u (ψ k) : Y))‖ * ‖i ((w (ψ k) : Y) - z₀)‖ :=
          (NormedSpace.dualityMap ℝ _).le_opNorm _
        _ = ‖i (u (ψ k) : Y)‖ * ‖i ((w (ψ k) : Y) - z₀)‖ := by rw [NormedSpace.norm_dualityMap]
        _ ≤ (‖i‖ * R₀) * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) :=
          mul_le_mul ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu_norm (ψ k))
            (norm_nonneg i))) (i.le_opNorm _) (norm_nonneg _) (by positivity)
    linarith [(abs_le.mp htail).2]
  have hu_norm_tend : Tendsto (fun k ↦ (u (ψ k) : Y)) atTop (𝓝 z₀) :=
    hi.tendsto_of_tendsto_map
      (tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt i hz_weak_ψ hJ_upper)
  have hz₀_fr : z₀ ∈ frontier D :=
    isClosed_frontier.mem_of_tendsto hu_norm_tend (Eventually.of_forall fun k ↦ hu_fr (ψ k))
  have hu₁_norm_ψ : Tendsto (fun k ↦ (u₁ (ψ k) : Y)) atTop (𝓝 z₀) := by
    simpa using hu₁_diff_ψ.add hu_norm_tend
  have hu₂_norm_ψ : Tendsto (fun k ↦ (u₂ (ψ k) : Y)) atTop (𝓝 z₀) := by
    simpa using hu₂_diff_ψ.add hu_norm_tend
  obtain ⟨Cx₁, hCx₁0, hxstar₁_norm_ψ⟩ :=
    exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hbdd hu₁_norm_ψ
      (fun k ↦ hxstar₁_mem (ψ k))
  obtain ⟨Cx₂, _, hxstar₂_norm_ψ⟩ :=
    exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hbdd hu₂_norm_ψ
      (fun k ↦ hxstar₂_mem (ψ k))
  let Cx : ℝ := max Cx₁ Cx₂
  have hCx0 : 0 ≤ Cx := hCx₁0.trans (le_max_left _ _)
  have hxstar₁_ψ (k : ℕ) : ‖xstar₁ (ψ k)‖ ≤ Cx :=
    (hxstar₁_norm_ψ k).trans (le_max_left _ _)
  have hxstar₂_ψ (k : ℕ) : ‖xstar₂ (ψ k)‖ ≤ Cx :=
    (hxstar₂_norm_ψ k).trans (le_max_right _ _)
  have hreflX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  obtain ⟨f₁_lim, ρ₁, hρ₁, hf₁_wstar⟩ :=
    exists_subseq_weakDual_norm_le hreflX hxstar₁_ψ
  obtain ⟨f₂_lim, ρ₂, hρ₂, hf₂_wstar⟩ :=
    exists_subseq_weakDual_norm_le hreflX (fun k ↦ hxstar₂_ψ (ρ₁ k))
  let χ : ℕ → ℕ := ψ ∘ ρ₁ ∘ ρ₂
  have hχ : StrictMono χ := hψ.comp (hρ₁.comp hρ₂)
  have hu_norm_χ : Tendsto (fun k ↦ (u (χ k) : Y)) atTop (𝓝 z₀) :=
    hu_norm_tend.comp (hρ₁.comp hρ₂).tendsto_atTop
  have hu₁_norm_χ : Tendsto (fun k ↦ (u₁ (χ k) : Y)) atTop (𝓝 z₀) := by
    have hdiff : Tendsto (fun k ↦ (u₁ (χ k) : Y) - (u (χ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₁ (χ k)) atTop (𝓝 0) := by
        simpa using Tendsto.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
          (hε₁_zero.comp hχ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun k ↦ hu₁_norm_diff (χ k))
    simpa using hdiff.add hu_norm_χ
  have hu₂_norm_χ : Tendsto (fun k ↦ (u₂ (χ k) : Y)) atTop (𝓝 z₀) := by
    have hdiff : Tendsto (fun k ↦ (u₂ (χ k) : Y) - (u (χ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε₂ (χ k)) atTop (𝓝 0) := by
        simpa using Tendsto.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
          (hε₂_zero.comp hχ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun k ↦ hu₂_norm_diff (χ k))
    simpa using hdiff.add hu_norm_χ
  have hf₁_mem : f₁_lim ∈ T z₀ :=
    mem_of_tendsto_norm_of_tendsto_weakDual hT hu₁_norm_χ (fun k ↦ hxstar₁_mem (χ k))
      (hf₁_wstar.comp hρ₂.tendsto_atTop)
  have hf₂_mem : f₂_lim ∈ T z₀ :=
    mem_of_tendsto_norm_of_tendsto_weakDual hT hu₂_norm_χ (fun k ↦ hxstar₂_mem (χ k)) hf₂_wstar
  let xstar₀ : StrongDual ℝ X := (1 - t₀) • f₁_lim + t₀ • f₂_lim
  have hxstar₀_mem : xstar₀ ∈ T z₀ :=
    convex_apply_of_isMaximalMonotoneGraphAlong (isMaximalMonotoneAlong_iff.mp hT).1 z₀
      hf₁_mem hf₂_mem (sub_nonneg.mpr ht₀.2) ht₀.1 (sub_add_cancel 1 t₀)
  have hzero_on_Y (v₀ : Y) : (xstar₀ + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀) = 0 := by
    obtain ⟨v_raw, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₀
    let v : ∀ k, F.subspace (m k) := fun k ↦ ⟨v_raw (m k), hv_mem (m k)⟩
    have hv_tend_n : Tendsto (fun k ↦ (v k : Y)) atTop (𝓝 v₀) := hv_tend.comp hm_top
    have hv_tend_χ : Tendsto (fun k ↦ (v (χ k) : Y)) atTop (𝓝 v₀) :=
      hv_tend_n.comp hχ.tendsto_atTop
    have hv_bdd : ∃ Rv : ℝ, 0 ≤ Rv ∧ ∀ k, ‖(v k : Y)‖ ≤ Rv := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_tend_n) 1 zero_lt_one
      let Mv := max
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          (fun j ↦ ‖(v j : Y)‖)) (‖v₀‖ + 1)
      refine ⟨Mv, by positivity, fun k ↦ ?_⟩
      by_cases hk : k ≤ N
      · exact (Finset.le_sup' (fun j ↦ ‖(v j : Y)‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
      · have h1 := hN k (by omega); rw [dist_eq_norm] at h1
        calc
          ‖(v k : Y)‖ ≤ ‖(v k : Y) - v₀‖ + ‖v₀‖ := by simpa using norm_add_le ((v k : Y) - v₀) v₀
          _ ≤ 1 + ‖v₀‖ := add_le_add h1.le le_rfl
          _ ≤ Mv := (by linarith : 1 + ‖v₀‖ ≤ ‖v₀‖ + 1).trans (le_max_right _ _)
    obtain ⟨Rv, hRv0, hRv⟩ := hv_bdd
    have herr_sel1 : Tendsto (fun k ↦ F.hilbertInner (m (χ k))
        (g (χ k) (u (χ k)) - F.approxDual i (m (χ k)) (xstar₁ (χ k))) (v (χ k)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound :
          Tendsto (fun k ↦ ε₁ (χ k) * filtrationScale F (m (χ k)) * Rv) atTop (𝓝 0) := by
        simpa using Tendsto.mul (hε₁_scale.comp hχ.tendsto_atTop)
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [Real.norm_eq_abs]
      refine (F.abs_hilbertInner_le (m (χ k)) _ _).trans ?_
      have hd1 : F.hilbertNorm (m (χ k))
          (g (χ k) (u (χ k)) - F.approxDual i (m (χ k)) (xstar₁ (χ k))) ≤ ε₁ (χ k) := by
        rw [hxstar₁_eq (χ k)]; exact (hg_dist (χ k)).le
      have hv1 : F.hilbertNorm (m (χ k)) (v (χ k)) ≤ filtrationScale F (m (χ k)) * Rv := by
        refine (F.hilbertNorm_le_opNorm_symm_mul_norm (m (χ k)) (v (χ k))).trans ?_
        have hsc : ‖((F.subspaceEquiv (m (χ k))).symm :
            F.subspace (m (χ k)) →L[ℝ] F.hilbertSubspace (m (χ k)))‖ ≤
            filtrationScale F (m (χ k)) := by
          rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
        exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hsc hRv0)
      exact (mul_le_mul hd1 hv1 (F.hilbertNorm_nonneg _ _) (hε₁_pos (χ k)).le).trans_eq (by ring)
    have herr_sel2 : Tendsto (fun k ↦ F.hilbertInner (m (χ k))
        (F.stepProj (m (χ k)) (f (χ k) (F.stepIncl (m (χ k)) (u (χ k)))) -
          F.approxDual i (m (χ k)) (xstar₂ (χ k))) (v (χ k)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle_scale (k : ℕ) :
          ε₂ (χ k) * filtrationScale F (m (χ k)) * Rv ≤
            (ε₂ (χ k) * filtrationScale F (m (χ k) + 1)) * Rv := by
        have hsc_le : filtrationScale F (m (χ k)) ≤ filtrationScale F (m (χ k) + 1) := by
          rw [filtrationScale_def, filtrationScale_def]
          have hop_le :
              ‖((F.subspaceEquiv (m (χ k))).symm :
                F.subspace (m (χ k)) →L[ℝ] F.hilbertSubspace (m (χ k)))‖ ≤
              ‖((F.subspaceEquiv (m (χ k) + 1)).symm :
                F.subspace (m (χ k) + 1) →L[ℝ] F.hilbertSubspace (m (χ k) + 1))‖ := by
            refine ContinuousLinearMap.opNorm_le_bound
              ((F.subspaceEquiv (m (χ k))).symm :
                F.subspace (m (χ k)) →L[ℝ] F.hilbertSubspace (m (χ k))) (norm_nonneg _) fun y ↦ ?_
            change F.hilbertNorm (m (χ k)) y ≤
              ‖((F.subspaceEquiv (m (χ k) + 1)).symm :
                F.subspace (m (χ k) + 1) →L[ℝ] F.hilbertSubspace (m (χ k) + 1))‖ * ‖y‖
            rw [← F.hilbertNorm_stepIncl (m (χ k)) y]
            have hval_eq : ‖y‖ = ‖F.stepIncl (m (χ k)) y‖ := by
              change ‖(y : Y)‖ = ‖((F.stepIncl (m (χ k)) y : F.subspace (m (χ k) + 1)) : Y)‖
              rw [F.stepIncl_val]
            rw [hval_eq]
            exact F.hilbertNorm_le_opNorm_symm_mul_norm (m (χ k) + 1) _
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsc_le (hε₂_pos (χ k)).le) hRv0
      have hbound :
          Tendsto (fun k ↦ (ε₂ (χ k) * filtrationScale F (m (χ k) + 1)) * Rv) atTop (𝓝 0) := by
        simpa using Tendsto.mul (hε₂_scale.comp hχ.tendsto_atTop)
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [Real.norm_eq_abs]
      refine (F.abs_hilbertInner_le (m (χ k)) _ _).trans ?_
      have hv2 : F.hilbertNorm (m (χ k)) (v (χ k)) ≤ filtrationScale F (m (χ k)) * Rv := by
        refine (F.hilbertNorm_le_opNorm_symm_mul_norm (m (χ k)) (v (χ k))).trans ?_
        have hsc : ‖((F.subspaceEquiv (m (χ k))).symm :
            F.subspace (m (χ k)) →L[ℝ] F.hilbertSubspace (m (χ k)))‖ ≤
            filtrationScale F (m (χ k)) := by
          rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
        exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hsc hRv0)
      exact ((mul_le_mul (hp_proj_dist (χ k)) hv2
        (F.hilbertNorm_nonneg _ _) (hε₂_pos (χ k)).le).trans_eq (by ring)).trans (hle_scale k)
    have ht_χ : Tendsto (fun k ↦ t (χ k)) atTop (𝓝 t₀) :=
      ht_ψ.comp (hρ₁.comp hρ₂).tendsto_atTop
    have hx1_eval :
        Tendsto (fun k ↦ xstar₁ (χ k) (i (v (χ k) : Y))) atTop (𝓝 (f₁_lim (i v₀))) := by
      have hdiff : Tendsto (fun k ↦ xstar₁ (χ k) (i ((v (χ k) : Y) - v₀))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound_lim : Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cx) atTop (𝓝 Cx)).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend_χ)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        exact ((xstar₁ (χ k)).le_opNorm _).trans
          (mul_le_mul (hxstar₁_ψ (ρ₁ (ρ₂ k))) (i.le_opNorm _) (norm_nonneg _) hCx0)
      have hbase : Tendsto (fun k ↦ xstar₁ (χ k) (i v₀)) atTop (𝓝 (f₁_lim (i v₀))) :=
        (tendsto_iff_forall_eval_tendsto_topDualPairing.mp (hf₁_wstar.comp hρ₂.tendsto_atTop))
          (i v₀)
      simpa [map_sub, sub_add_cancel] using hdiff.add hbase
    have hx2_eval :
        Tendsto (fun k ↦ xstar₂ (χ k) (i (v (χ k) : Y))) atTop (𝓝 (f₂_lim (i v₀))) := by
      have hdiff : Tendsto (fun k ↦ xstar₂ (χ k) (i ((v (χ k) : Y) - v₀))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound_lim : Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cx) atTop (𝓝 Cx)).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend_χ)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        exact ((xstar₂ (χ k)).le_opNorm _).trans
          (mul_le_mul (hxstar₂_ψ (ρ₁ (ρ₂ k))) (i.le_opNorm _) (norm_nonneg _) hCx0)
      have hbase : Tendsto (fun k ↦ xstar₂ (χ k) (i v₀)) atTop (𝓝 (f₂_lim (i v₀))) :=
        (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hf₂_wstar) (i v₀)
      simpa [map_sub, sub_add_cancel] using hdiff.add hbase
    have hJ_eval : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (i (u (χ k) : Y)) (i (v (χ k) : Y)))
        atTop (𝓝 (NormedSpace.dualityMap ℝ (i z₀) (i v₀))) := by
      have hJ_cont : Continuous (fun p : StrongDual ℝ X × X ↦ p.1 p.2) :=
        isBoundedBilinearMap_apply.continuous
      have hpair : Tendsto (fun k ↦
          (NormedSpace.dualityMap ℝ (i (u (χ k) : Y)), i (v (χ k) : Y))) atTop
          (𝓝 (NormedSpace.dualityMap ℝ (i z₀), i v₀)) := by
        rw [nhds_prod_eq]
        exact ((continuous_dualityMap.tendsto (i z₀)).comp
            (i.continuous.tendsto z₀ |>.comp hu_norm_χ)).prodMk
          (i.continuous.tendsto v₀ |>.comp hv_tend_χ)
      exact (hJ_cont.tendsto (NormedSpace.dualityMap ℝ (i z₀), i v₀)).comp hpair
    have hterm1 : Tendsto (fun k ↦
        (1 - t (χ k)) * F.hilbertInner (m (χ k))
          (g (χ k) (u (χ k)) - F.approxDual i (m (χ k)) (xstar₁ (χ k))) (v (χ k)) +
        t (χ k) * F.hilbertInner (m (χ k))
          (F.stepProj (m (χ k)) (f (χ k) (F.stepIncl (m (χ k)) (u (χ k)))) -
            F.approxDual i (m (χ k)) (xstar₂ (χ k))) (v (χ k)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.sub ht_χ).mul herr_sel1).add (ht_χ.mul herr_sel2)
    have hterm2 : Tendsto (fun k ↦
        (1 - t (χ k)) * xstar₁ (χ k) (i (v (χ k) : Y)) +
        t (χ k) * xstar₂ (χ k) (i (v (χ k) : Y)))
        atTop (𝓝 (xstar₀ (i v₀))) := by
      simpa [xstar₀, add_apply, smul_apply, smul_eq_mul] using
        ((tendsto_const_nhds.sub ht_χ).mul hx1_eval).add (ht_χ.mul hx2_eval)
    have hsum := (hterm1.add hterm2).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ε) atTop (𝓝 ε)).mul hJ_eval)
    rw [zero_add, ← smul_eq_mul, ← smul_apply, ← add_apply] at hsum
    have hlim_rhs : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 ((xstar₀ + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀))) :=
      Tendsto.congr (fun k ↦ hzero_expand (χ k) (v (χ k))) hsum
    exact tendsto_nhds_unique (b := (0 : ℝ)) hlim_rhs tendsto_const_nhds
  exact h0 (subset_closure (mem_setImage_iff.mpr
    ⟨z₀, hz₀_fr, zero_mem_perturbDuality_of_forall_eval_eq_zero hT hxstar₀_mem hzero_on_Y⟩))

/-- **Stepwise Brouwer degree stabilization** (`main.tex` Proposition, lines 327–423):
there exist $N \in \mathbb{N}$ and $\delta > 0$ such that for all $m \ge N$, all
$\varepsilon_1, \varepsilon_2 > 0$ with
$\varepsilon_1 \cdot \text{`filtrationScale`}\ F\ m < \delta$
and $\varepsilon_2 \cdot \text{`filtrationScale`}\ F\ (m+1) < \delta$, and all Hilbert-norm
selections $f_1$ at level $m$ and $f_2$ at level $m+1$,
$$\deg_B(\tilde{T}_{m+1,\varepsilon_2}, D_{m+1}, 0) =
  \deg_B(\tilde{T}_{m,\varepsilon_1}, D_m, 0).$$ -/
theorem stepwise_finiteDimBrouwerDegree_eq
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {D : Set Y} (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i T ε) (frontier D))) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ m ≥ N, ∀ {ε₁ ε₂ : ℝ},
      ε₁ * filtrationScale F m < δ → ε₂ * filtrationScale F (m + 1) < δ →
      ∀ {f₁ : F.subspace m → F.subspace m} {f₂ : F.subspace (m + 1) → F.subspace (m + 1)},
        IsHilbertEpsSelection F m (fun x ↦ F.approxMap i m T x.1) ε₁ f₁ →
        IsHilbertEpsSelection F (m + 1) (fun x ↦ F.approxMap i (m + 1) T x.1) ε₂ f₂ →
        finiteDimBrouwerDegree (regApproxMap F i (m + 1) f₂ ε) (F.slice (m + 1) D) 0 =
          finiteDimBrouwerDegree (regApproxMap F i m f₁ ε) (F.slice m D) 0 := by
  obtain ⟨M₁, δ₁, hδ₁, hproj_hom⟩ :=
    exists_threshold_stepProj_selection_homotopy_ne_zero F hi hT hbdd hD hDbdd hε h0
  have horth_hom : ∃ (M₂ : ℕ) (δ₂ : ℝ), 0 < δ₂ ∧ ∀ m ≥ M₂, ∀ {ε' : ℝ},
      ε' * filtrationScale F (m + 1) < δ₂ →
      ∀ {f : F.subspace (m + 1) → F.subspace (m + 1)},
        IsHilbertEpsSelection F (m + 1) (fun x ↦ F.approxMap i (m + 1) T x.1) ε' f →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (F.slice (m + 1) D),
          (1 - t) • regApproxMap F i (m + 1) f ε z +
            t • (F.stepIncl m (F.stepProj m (regApproxMap F i (m + 1) f ε z)) +
              (z - F.stepIncl m (F.stepProj m z))) ≠ 0 := by
    by_contra! hall
    choose m hm ε' hε'_lt f hf t ht z hz hzero using
      fun k : ℕ ↦ hall k (1 / ((k : ℝ) + 1)) (by positivity)
    have hε'_pos (k : ℕ) : 0 < ε' k := (hf k).pos
    have hε'_scale : Tendsto (fun k ↦ ε' k * filtrationScale F (m k + 1)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun k ↦ mul_nonneg (hε'_pos k).le (filtrationScale_pos F (m k + 1)).le)
        (fun k ↦ (hε'_lt k).le)
    let K : ℕ := 0
    let m' : ℕ → ℕ := fun k ↦ m (k + K) + 1
    have hshiftK : Tendsto (fun k : ℕ ↦ k + K) atTop atTop := Filter.tendsto_add_atTop_nat K
    have hm_shift : Tendsto (fun k ↦ m (k + K)) atTop atTop :=
      (tendsto_atTop_mono hm tendsto_id).comp hshiftK
    have hm' : Tendsto m' atTop atTop := (Filter.tendsto_add_atTop_nat 1).comp hm_shift
    have hε'_zero : Tendsto ε' atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε'_scale
        (fun k ↦ (hε'_pos k).le)
        (fun k ↦ le_mul_of_one_le_right (hε'_pos k).le (one_le_filtrationScale F (m k + 1)))
    have horth_range (k : ℕ) (w : F.subspace (m (k + K))) :
        F.hilbertInner (m' k) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
          (F.stepIncl (m (k + K)) w) = 0 := by
      have h0' := congrArg (fun x ↦ F.hilbertInner (m' k) x (F.stepIncl (m (k + K)) w))
        (hzero (k + K))
      rw [F.hilbertInner_zero_left] at h0'
      simp only [F.hilbertInner_add_left, F.hilbertInner_smul_left] at h0'
      have h1 : F.hilbertInner (m' k)
          (F.stepIncl (m (k + K)) (F.stepProj (m (k + K))
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))))
          (F.stepIncl (m (k + K)) w) =
          F.hilbertInner (m' k) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
            (F.stepIncl (m (k + K)) w) := by
        rw [F.hilbertInner_stepIncl, F.hilbertInner_stepProj_left]
      have h2 : F.hilbertInner (m' k)
          (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
          (F.stepIncl (m (k + K)) w) = 0 :=
        F.hilbertInner_sub_stepIncl_stepProj_stepIncl (m (k + K)) (z (k + K)) w
      change (1 - t (k + K)) * F.hilbertInner (m' k)
          (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) (F.stepIncl (m (k + K)) w) +
        t (k + K) * (F.hilbertInner (m' k)
          (F.stepIncl (m (k + K)) (F.stepProj (m (k + K))
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))))
          (F.stepIncl (m (k + K)) w) +
          F.hilbertInner (m' k)
            (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
            (F.stepIncl (m (k + K)) w)) = 0 at h0'
      have htot : F.hilbertInner (m' k)
          (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
          (F.stepIncl (m (k + K)) w) = 0 := by
        calc
          F.hilbertInner (m' k) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
              (F.stepIncl (m (k + K)) w)
            = (1 - t (k + K)) * F.hilbertInner (m' k)
                (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
                (F.stepIncl (m (k + K)) w) +
              t (k + K) * (F.hilbertInner (m' k)
                (F.stepIncl (m (k + K)) (F.stepProj (m (k + K))
                  (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))))
                (F.stepIncl (m (k + K)) w) +
                F.hilbertInner (m' k)
                  (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
                  (F.stepIncl (m (k + K)) w)) := by
              rw [h1, h2]; ring
          _ = 0 := h0'
      exact htot
    have hself_nonpos (k : ℕ) :
        F.hilbertInner (m' k) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
          (z (k + K)) ≤ 0 := by
      by_cases ht1 : t (k + K) = 1
      · have h0k := hzero (k + K)
        rw [ht1, sub_self, zero_smul, zero_add, one_smul] at h0k
        have hP0 : F.stepProj (m (k + K))
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) = 0 := by
          have hP := congrArg (F.stepProj (m (k + K))) h0k
          simpa only [map_add, map_sub, F.stepProj_stepIncl, sub_self, add_zero, map_zero]
            using hP
        rw [hP0, map_zero, zero_add, sub_eq_zero] at h0k
        have h_eq : F.hilbertInner (m' k)
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) (z (k + K)) =
            F.hilbertInner (m' k)
              (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))
              (F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K)))) :=
          congrArg (F.hilbertInner (m' k)
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)))) h0k
        rw [h_eq, horth_range k _]
      · have h0k := hzero (k + K)
        have h1t_ne : 1 - t (k + K) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        have hP0 : F.stepProj (m (k + K))
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) = 0 := by
          have hP := congrArg (F.stepProj (m (k + K))) h0k
          have hsum : (1 - t (k + K)) + t (k + K) = 1 := sub_add_cancel 1 _
          have hP' : ((1 - t (k + K)) + t (k + K)) •
              F.stepProj (m (k + K)) (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) = 0 := by
            rw [add_smul]
            simpa only [map_add, map_smul, map_sub, F.stepProj_stepIncl, sub_self,
              add_zero, map_zero] using hP
          rwa [hsum, one_smul] at hP'
        rw [hP0, map_zero, zero_add] at h0k
        have h1 : (1 - t (k + K)) • regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)) =
            -(t (k + K) •
              (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))) :=
          eq_neg_of_add_eq_zero_left h0k
        have hg_rel : regApproxMap F i (m' k) (f (k + K)) ε (z (k + K)) =
            -(t (k + K) / (1 - t (k + K))) •
              (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K)))) := by
          have h2 := congrArg ((1 - t (k + K))⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ h1t_ne, one_smul, smul_neg, smul_smul,
            ← div_eq_inv_mul, ← neg_smul] at h2
          exact h2
        rw [hg_rel, F.hilbertInner_smul_left]
        have horth_p : F.hilbertInner (m' k)
            (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
            (F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K)))) = 0 :=
          F.hilbertInner_sub_stepIncl_stepProj (m (k + K)) (z (k + K)) (z (k + K))
        have hsplit : F.hilbertInner (m' k)
            (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
            (z (k + K)) =
            F.hilbertInner (m' k)
              (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
              (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K)))) := by
          have hvec : (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K)))) +
              F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))) = z (k + K) :=
            sub_add_cancel _ _
          have hadd := F.hilbertInner_add_right (m' k)
            (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
            (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
            (F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K))))
          rw [hvec, horth_p] at hadd
          simpa only [add_zero] using hadd
        rw [hsplit, F.hilbertInner_self_eq_hilbertNorm_sq]
        have hc_nn : 0 ≤ t (k + K) / (1 - t (k + K)) :=
          div_nonneg (ht (k + K)).1 (sub_nonneg.mpr (ht (k + K)).2)
        nlinarith [sq_nonneg (F.hilbertNorm (m' k)
          (z (k + K) - F.stepIncl (m (k + K)) (F.stepProj (m (k + K)) (z (k + K)))))]
    have hfr_bdd : Bornology.IsBounded (frontier D) := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
      exact (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
        ⟨R, fun _ hx ↦ Metric.isClosed_closedBall.closure_subset_iff.mpr hR
          (frontier_subset_closure hx)⟩
    have hz_fr (k : ℕ) : (z (k + K) : Y) ∈ frontier D :=
      F.frontier_slice_subset (m' k) hD (hz (k + K))
    obtain ⟨z₀, φ, hφ, hz_weak⟩ := exists_subseq_weak_uniformConvex
      (hfr_bdd.subset (Set.range_subset_iff.mpr hz_fr))
    choose u_sel z_sel hx_sel hu_dist hf_dist using
      fun k ↦ (isHilbertEpsSelection_iff.mp (hf (k + K))).2 (z (k + K))
    choose xstar hxstar_mem hxstar_eq using hx_sel
    obtain ⟨Rs, hRs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hfr_bdd
    let R₀ := max Rs 0
    have hz_norm (k : ℕ) : ‖(z (k + K) : Y)‖ ≤ R₀ := by
      have h1 : ‖(z (k + K) : Y)‖ ≤ Rs := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRs (hz_fr k)
      exact h1.trans (le_max_left Rs 0)
    have hu_norm_diff (k : ℕ) : ‖(u_sel k : Y) - (z (k + K) : Y)‖ ≤ ‖F.embed‖ * ε' (k + K) := by
      rw [← Submodule.coe_sub]
      refine (F.norm_le_opNorm_embed_mul_hilbertNorm (m' k) (u_sel k - z (k + K))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F.embed)
      rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
      exact (hu_dist k).le
    have hu_diff_φ : Tendsto (fun k ↦ (u_sel (φ k) : Y) - (z (φ k + K) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (φ k + K)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
          (𝓝 ‖F.embed‖)).mul ((hε'_zero.comp hshiftK).comp hφ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun k ↦ hu_norm_diff (φ k))
    obtain ⟨w_raw, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₀
    let w_lift : ∀ k, F.subspace (m' k) :=
      fun k ↦ F.stepIncl (m (k + K)) ⟨w_raw (m (k + K)), hw_mem (m (k + K))⟩
    have hw_tend_k : Tendsto (fun k ↦ (w_lift k : Y)) atTop (𝓝 z₀) :=
      (hw_tend.comp hm_shift).congr fun k ↦
        (F.stepIncl_val (m (k + K)) ⟨w_raw (m (k + K)), hw_mem (m (k + K))⟩).symm
    have hw_tend_φ : Tendsto (fun k ↦ (w_lift (φ k) : Y)) atTop (𝓝 z₀) :=
      hw_tend_k.comp hφ.tendsto_atTop
    have hw_bdd : ∃ Rw : ℝ, 0 ≤ Rw ∧ ∀ k, ‖(w_lift k : Y)‖ ≤ Rw := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw_tend_k) 1 zero_lt_one
      let Mw := max
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          (fun j ↦ ‖(w_lift j : Y)‖)) (‖z₀‖ + 1)
      refine ⟨Mw, by positivity, fun k ↦ ?_⟩
      by_cases hk : k ≤ N
      · exact (Finset.le_sup' (fun j ↦ ‖(w_lift j : Y)‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
      · have h1 := hN k (by omega); rw [dist_eq_norm] at h1
        calc
          ‖(w_lift k : Y)‖ ≤ ‖(w_lift k : Y) - z₀‖ + ‖z₀‖ := by
            simpa using norm_add_le ((w_lift k : Y) - z₀) z₀
          _ ≤ 1 + ‖z₀‖ := add_le_add h1.le le_rfl
          _ ≤ Mw := (by linarith : 1 + ‖z₀‖ ≤ ‖z₀‖ + 1).trans (le_max_right _ _)
    obtain ⟨Rw, hRw0, hRw⟩ := hw_bdd
    have hinner_nonpos (k : ℕ) :
        F.hilbertInner (m' k)
          (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) (z (k + K) - w_lift k) ≤ 0 := by
      rw [F.hilbertInner_sub_right, horth_range k _, sub_zero]
      exact hself_nonpos k
    have hJ_zw_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y))
          (i ((z (φ k + K) : Y) - (w_lift (φ k) : Y))) < δ := by
      intro δ hδ
      have hεδ : 0 < ε * δ := mul_pos hε hδ
      have hεδ2 : 0 < ε * δ / 2 := by positivity
      have h1 := tendsto_monotone_approx_shift_lower_bound hT hz_weak hu_diff_φ hw_tend_φ
        (fun k ↦ hxstar_mem (φ k)) (ε * δ / 2) hεδ2
      have h2 : ∀ᶠ k in atTop,
          ε' (φ k + K) * filtrationScale F (m' (φ k)) * (R₀ + Rw) < ε * δ / 2 := by
        have ht3 : Tendsto (fun k ↦ ε' (φ k + K) * filtrationScale F (m' (φ k)) * (R₀ + Rw))
            atTop (𝓝 0) := by
          simpa using Tendsto.mul ((hε'_scale.comp hshiftK).comp hφ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ R₀ + Rw) atTop (𝓝 (R₀ + Rw)))
        filter_upwards [ht3.eventually (Iio_mem_nhds hεδ2)] with k hk using hk
      filter_upwards [h1, h2] with k hk1 hk2
      have hsel : |F.hilbertInner (m' (φ k))
          (f (φ k + K) (z (φ k + K)) - F.approxDual i (m' (φ k)) (xstar (φ k)))
          (z (φ k + K) - w_lift (φ k))| ≤
          ε' (φ k + K) * filtrationScale F (m' (φ k)) * (R₀ + Rw) := by
        refine (F.abs_hilbertInner_le (m' (φ k)) _ _).trans ?_
        have hd : F.hilbertNorm (m' (φ k))
            (f (φ k + K) (z (φ k + K)) - F.approxDual i (m' (φ k)) (xstar (φ k))) ≤
            ε' (φ k + K) := by
          rw [hxstar_eq (φ k)]; exact (hf_dist (φ k)).le
        have hw_h : F.hilbertNorm (m' (φ k)) (z (φ k + K) - w_lift (φ k)) ≤
            filtrationScale F (m' (φ k)) * (R₀ + Rw) := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (m' (φ k)) _).trans ?_
          have hnorm : ‖z (φ k + K) - w_lift (φ k)‖ ≤ R₀ + Rw := by
            change ‖(z (φ k + K) : Y) - (w_lift (φ k) : Y)‖ ≤ R₀ + Rw
            exact (norm_sub_le _ _).trans (add_le_add (hz_norm (φ k)) (hRw (φ k)))
          have hsc : ‖((F.subspaceEquiv (m' (φ k))).symm :
              F.subspace (m' (φ k)) →L[ℝ] F.hilbertSubspace (m' (φ k)))‖ ≤
              filtrationScale F (m' (φ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc (by positivity))
        exact (mul_le_mul hd hw_h (F.hilbertNorm_nonneg _ _) (hε'_pos (φ k + K)).le).trans_eq
          (by ring)
      have hid := hinner_nonpos (φ k)
      simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
        F.hilbertInner_approxDuality, Submodule.coe_sub] at hid
      have heps_lt : ε * NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y))
          (i ((z (φ k + K) : Y) - (w_lift (φ k) : Y))) < ε * δ := by
        have hsel1 := (abs_le.mp hsel).1
        simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual, Submodule.coe_sub] at hsel1
        linarith [hid, hsel1, hk1, hk2]
      exact lt_of_mul_lt_mul_left heps_lt hε.le
    have hJ_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y)) (i ((z (φ k + K) : Y) - z₀)) < δ := by
      intro δ hδ
      have hδ2 : 0 < δ / 2 := by positivity
      have h1 := hJ_zw_upper (δ / 2) hδ2
      have h2 : ∀ᶠ k in atTop, ‖i‖ * R₀ * (‖i‖ * ‖(w_lift (φ k) : Y) - z₀‖) < δ / 2 := by
        have ht : Tendsto (fun k ↦ ‖i‖ * R₀ * (‖i‖ * ‖(w_lift (φ k) : Y) - z₀‖)) atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖ * R₀) atTop (𝓝 (‖i‖ * R₀))).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend_φ)))
        filter_upwards [ht.eventually (Iio_mem_nhds hδ2)] with k hk using hk
      filter_upwards [h1, h2] with k hk1 hk2
      have hsplit : NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y)) (i ((z (φ k + K) : Y) - z₀)) =
          NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y))
            (i ((z (φ k + K) : Y) - (w_lift (φ k) : Y))) +
          NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y)) (i ((w_lift (φ k) : Y) - z₀)) := by
        rw [← map_add, ← map_add]
        exact congrArg (NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y)))
          (congrArg i (sub_add_sub_cancel _ _ _).symm)
      have htail : |NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y)) (i ((w_lift (φ k) : Y) - z₀))| ≤
          ‖i‖ * R₀ * (‖i‖ * ‖(w_lift (φ k) : Y) - z₀‖) := by
        calc
          |NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y)) (i ((w_lift (φ k) : Y) - z₀))| ≤
              ‖NormedSpace.dualityMap ℝ (i (z (φ k + K) : Y))‖ *
                ‖i ((w_lift (φ k) : Y) - z₀)‖ :=
            (NormedSpace.dualityMap ℝ _).le_opNorm _
          _ = ‖i (z (φ k + K) : Y)‖ * ‖i ((w_lift (φ k) : Y) - z₀)‖ := by
            rw [NormedSpace.norm_dualityMap]
          _ ≤ (‖i‖ * R₀) * (‖i‖ * ‖(w_lift (φ k) : Y) - z₀‖) :=
            mul_le_mul ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz_norm (φ k))
              (norm_nonneg i))) (i.le_opNorm _) (norm_nonneg _) (by positivity)
      linarith [(abs_le.mp htail).2]
    have hz_norm_tend : Tendsto (fun k ↦ (z (φ k + K) : Y)) atTop (𝓝 z₀) :=
      hi.tendsto_of_tendsto_map
        (tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt i hz_weak hJ_upper)
    have hz₀_fr : z₀ ∈ frontier D :=
      isClosed_frontier.mem_of_tendsto hz_norm_tend (Eventually.of_forall fun k ↦ hz_fr (φ k))
    have hu_norm_φ : Tendsto (fun k ↦ (u_sel (φ k) : Y)) atTop (𝓝 z₀) := by
      simpa using hu_diff_φ.add hz_norm_tend
    obtain ⟨Cx, hCx0, hxstar_φ⟩ :=
      exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hbdd hu_norm_φ
        (fun k ↦ hxstar_mem (φ k))
    have hreflX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    obtain ⟨f_lim, ρ, hρ, hf_wstar⟩ :=
      exists_subseq_weakDual_norm_le hreflX hxstar_φ
    let χ : ℕ → ℕ := φ ∘ ρ
    have hχ : StrictMono χ := hφ.comp hρ
    have hz_norm_χ : Tendsto (fun k ↦ (z (χ k + K) : Y)) atTop (𝓝 z₀) :=
      hz_norm_tend.comp hρ.tendsto_atTop
    have hu_norm_χ : Tendsto (fun k ↦ (u_sel (χ k) : Y)) atTop (𝓝 z₀) := by
      have hdiff : Tendsto (fun k ↦ (u_sel (χ k) : Y) - (z (χ k + K) : Y)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (χ k + K)) atTop (𝓝 0) := by
          simpa using Tendsto.mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
            ((hε'_zero.comp hshiftK).comp hχ.tendsto_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) (fun k ↦ hu_norm_diff (χ k))
      simpa using hdiff.add hz_norm_χ
    have hf_mem : f_lim ∈ T z₀ :=
      mem_of_tendsto_norm_of_tendsto_weakDual hT hu_norm_χ (fun k ↦ hxstar_mem (χ k)) hf_wstar
    have hzero_on_Y (v₀ : Y) : (f_lim + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀) = 0 := by
      obtain ⟨v_raw, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₀
      let v_lift : ∀ k, F.subspace (m' k) :=
        fun k ↦ F.stepIncl (m (k + K)) ⟨v_raw (m (k + K)), hv_mem (m (k + K))⟩
      have hv_tend_k : Tendsto (fun k ↦ (v_lift k : Y)) atTop (𝓝 v₀) :=
        (hv_tend.comp hm_shift).congr fun k ↦
          (F.stepIncl_val (m (k + K)) ⟨v_raw (m (k + K)), hv_mem (m (k + K))⟩).symm
      have hv_tend_χ : Tendsto (fun k ↦ (v_lift (χ k) : Y)) atTop (𝓝 v₀) :=
        hv_tend_k.comp hχ.tendsto_atTop
      have hv_bdd : ∃ Rv : ℝ, 0 ≤ Rv ∧ ∀ k, ‖(v_lift k : Y)‖ ≤ Rv := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_tend_k) 1 zero_lt_one
        let Mv := max
          ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
            (fun j ↦ ‖(v_lift j : Y)‖)) (‖v₀‖ + 1)
        refine ⟨Mv, by positivity, fun k ↦ ?_⟩
        by_cases hk : k ≤ N
        · exact (Finset.le_sup' (fun j ↦ ‖(v_lift j : Y)‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
        · have h1 := hN k (by omega); rw [dist_eq_norm] at h1
          calc
            ‖(v_lift k : Y)‖ ≤ ‖(v_lift k : Y) - v₀‖ + ‖v₀‖ := by
              simpa using norm_add_le ((v_lift k : Y) - v₀) v₀
            _ ≤ 1 + ‖v₀‖ := add_le_add h1.le le_rfl
            _ ≤ Mv := (by linarith : 1 + ‖v₀‖ ≤ ‖v₀‖ + 1).trans (le_max_right _ _)
      obtain ⟨Rv, hRv0, hRv⟩ := hv_bdd
      have hinner_v_zero (k : ℕ) :
          F.hilbertInner (m' k)
            (regApproxMap F i (m' k) (f (k + K)) ε (z (k + K))) (v_lift k) = 0 :=
        horth_range k _
      have herr_sel : Tendsto (fun k ↦ F.hilbertInner (m' (χ k))
          (f (χ k + K) (z (χ k + K)) - F.approxDual i (m' (χ k)) (xstar (χ k)))
          (v_lift (χ k))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound :
            Tendsto (fun k ↦ ε' (χ k + K) * filtrationScale F (m' (χ k)) * Rv) atTop (𝓝 0) := by
          simpa using Tendsto.mul ((hε'_scale.comp hshiftK).comp hχ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        refine (F.abs_hilbertInner_le (m' (χ k)) _ _).trans ?_
        have hd : F.hilbertNorm (m' (χ k))
            (f (χ k + K) (z (χ k + K)) - F.approxDual i (m' (χ k)) (xstar (χ k))) ≤
            ε' (χ k + K) := by
          rw [hxstar_eq (χ k)]; exact (hf_dist (χ k)).le
        have hv : F.hilbertNorm (m' (χ k)) (v_lift (χ k)) ≤
            filtrationScale F (m' (χ k)) * Rv := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (m' (χ k)) _).trans ?_
          have hsc : ‖((F.subspaceEquiv (m' (χ k))).symm :
              F.subspace (m' (χ k)) →L[ℝ] F.hilbertSubspace (m' (χ k)))‖ ≤
              filtrationScale F (m' (χ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc hRv0)
        exact (mul_le_mul hd hv (F.hilbertNorm_nonneg _ _) (hε'_pos (χ k + K)).le).trans_eq
          (by ring)
      have hx_eval :
          Tendsto (fun k ↦ xstar (χ k) (i (v_lift (χ k) : Y))) atTop (𝓝 (f_lim (i v₀))) := by
        have hdiff : Tendsto (fun k ↦ xstar (χ k) (i ((v_lift (χ k) : Y) - v₀))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hbound_lim :
              Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v_lift (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
            simpa using
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cx) atTop (𝓝 Cx)).mul
                ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                  (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend_χ)))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_
          rw [Real.norm_eq_abs]
          exact ((xstar (χ k)).le_opNorm _).trans
            (mul_le_mul (hxstar_φ (ρ k)) (i.le_opNorm _) (norm_nonneg _) hCx0)
        have hbase : Tendsto (fun k ↦ xstar (χ k) (i v₀)) atTop (𝓝 (f_lim (i v₀))) :=
          (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hf_wstar) (i v₀)
        simpa [map_sub, sub_add_cancel] using hdiff.add hbase
      have hJ_eval :
          Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (i (z (χ k + K) : Y)) (i (v_lift (χ k) : Y)))
            atTop (𝓝 (NormedSpace.dualityMap ℝ (i z₀) (i v₀))) := by
        have hJ_cont : Continuous (fun p : StrongDual ℝ X × X ↦ p.1 p.2) :=
          isBoundedBilinearMap_apply.continuous
        have hpair : Tendsto (fun k ↦
            (NormedSpace.dualityMap ℝ (i (z (χ k + K) : Y)), i (v_lift (χ k) : Y))) atTop
            (𝓝 (NormedSpace.dualityMap ℝ (i z₀), i v₀)) := by
          rw [nhds_prod_eq]
          exact ((continuous_dualityMap.tendsto (i z₀)).comp
              (i.continuous.tendsto z₀ |>.comp hz_norm_χ)).prodMk
            (i.continuous.tendsto v₀ |>.comp hv_tend_χ)
        exact (hJ_cont.tendsto (NormedSpace.dualityMap ℝ (i z₀), i v₀)).comp hpair
      have hsum := (herr_sel.add hx_eval).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ε) atTop (𝓝 ε)).mul hJ_eval)
      rw [zero_add, ← smul_eq_mul, ← smul_apply, ← add_apply] at hsum
      have hlim_rhs : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
          (𝓝 ((f_lim + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀))) := by
        refine Tendsto.congr (fun k ↦ ?_) hsum
        have h0k := hinner_v_zero (χ k)
        simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
          F.hilbertInner_approxDuality] at h0k
        simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual]
        linarith
      exact tendsto_nhds_unique (b := (0 : ℝ)) hlim_rhs tendsto_const_nhds
    exact h0 (subset_closure (mem_setImage_iff.mpr
      ⟨z₀, hz₀_fr, zero_mem_perturbDuality_of_forall_eval_eq_zero hT hf_mem hzero_on_Y⟩))
  obtain ⟨M₂, δ₂, hδ₂, horth⟩ := horth_hom
  refine ⟨max M₁ M₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m hm {ε₁ ε₂} hε₁ hε₂ {f₁ f₂} hf₁ hf₂ ↦ ?_⟩
  have hm₁ : m ≥ M₁ := (le_max_left M₁ M₂).trans hm
  have hm₂ : m ≥ M₂ := (le_max_right M₁ M₂).trans hm
  have hε₁_lt₁ : ε₁ * filtrationScale F m < δ₁ := hε₁.trans_le (min_le_left δ₁ δ₂)
  have hε₂_lt₁ : ε₂ * filtrationScale F (m + 1) < δ₁ := hε₂.trans_le (min_le_left δ₁ δ₂)
  have hε₂_lt₂ : ε₂ * filtrationScale F (m + 1) < δ₂ := hε₂.trans_le (min_le_right δ₁ δ₂)
  let Ttilde2 : F.subspace (m + 1) → F.subspace (m + 1) := regApproxMap F i (m + 1) f₂ ε
  let Ttilde1 : F.subspace m → F.subspace m := regApproxMap F i m f₁ ε
  let g_proj : F.subspace (m + 1) → F.subspace m := fun z ↦ F.stepProj m (Ttilde2 z)
  let S_map : F.subspace (m + 1) → F.subspace (m + 1) :=
    fun z ↦ F.stepIncl m (g_proj z) + (z - F.stepIncl m (F.stepProj m z))
  -- Step 1: Homotopy invariance (Equation (2.8)) between `Ttilde2` and `S_map`
  -- on `F.slice (m + 1) D`.
  have hdeg_S2 : finiteDimBrouwerDegree Ttilde2 (F.slice (m + 1) D) 0 =
      finiteDimBrouwerDegree S_map (F.slice (m + 1) D) 0 := by
    let H : ℝ → F.subspace (m + 1) → F.subspace (m + 1) :=
      fun t z ↦ (1 - t) • Ttilde2 z + t • S_map z
    have hH_cont : Continuous (Function.uncurry H) := by
      have hT2_cont : Continuous Ttilde2 :=
        continuous_regApproxMap F i (m + 1) (isHilbertEpsSelection_iff.mp hf₂).1 ε
      have hS_cont : Continuous S_map :=
        ((F.stepIncl m).continuous.comp ((F.stepProj m).continuous.comp hT2_cont)).add
          (continuous_id.sub ((F.stepIncl m).continuous.comp (F.stepProj m).continuous))
      exact (((continuous_const.sub continuous_fst).smul (hT2_cont.comp continuous_snd)).add
        (continuous_fst.smul (hS_cont.comp continuous_snd)))
    have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice (m + 1) D) (fun _ ↦ 0) :=
      ⟨F.isOpen_slice (m + 1) hD, F.isBounded_slice (m + 1) hDbdd, hH_cont.continuousOn,
        continuousOn_const, fun t ht ⟨z, hz, hHz⟩ ↦ horth m hm₂ hε₂_lt₂ hf₂ t ht z hz hHz⟩
    have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = S_map := by ext z; simp [H]
    have hH0 : H 0 = Ttilde2 := by ext z; simp [H]
    rw [hH1, hH0] at hinv
    exact hinv.symm
  -- Step 2: Retraction suspension (Equation (2.6)) between `S_map` and `g_proj ∘ ι_m`
  have hpre_slice : F.stepIncl m ⁻¹' F.slice (m + 1) D = F.slice m D := by
    ext u; simp [F.mem_slice_iff, F.stepIncl_val]
  have hg_proj_cont : Continuous g_proj :=
    (F.stepProj m).continuous.comp
      (continuous_regApproxMap F i (m + 1) (isHilbertEpsSelection_iff.mp hf₂).1 ε)
  have hS_fr : (0 : F.subspace (m + 1)) ∉ S_map '' frontier (F.slice (m + 1) D) := by
    rintro ⟨z, hz, hSz⟩
    have h := horth m hm₂ hε₂_lt₂ hf₂ 1 ⟨zero_le_one, le_rfl⟩ z hz
    simp only [sub_self, zero_smul, zero_add, one_smul] at h
    exact h hSz
  have hdeg_S1 : finiteDimBrouwerDegree S_map (F.slice (m + 1) D) 0 =
      finiteDimBrouwerDegree (g_proj ∘ F.stepIncl m) (F.slice m D) 0 := by
    have hsusp := (finiteDimBrouwerDegree_retraction_suspension (F.stepIncl m) (F.stepProj m)
      (F.stepProj_stepIncl m) (F.isOpen_slice (m + 1) hD) (F.isBounded_slice (m + 1) hDbdd)
      hg_proj_cont.continuousOn hS_fr).2
    rwa [hpre_slice] at hsusp
  -- Step 3: Selection-projection homotopy (Equation (2.7)) between `g_proj ∘ ι_m` and `Ttilde1`
  have hdeg_3eq : finiteDimBrouwerDegree (g_proj ∘ F.stepIncl m) (F.slice m D) 0 =
      finiteDimBrouwerDegree Ttilde1 (F.slice m D) 0 := by
    let H : ℝ → F.subspace m → F.subspace m :=
      fun t u ↦ (1 - t) • Ttilde1 u + t • (g_proj (F.stepIncl m u))
    have hT1_cont : Continuous Ttilde1 :=
      continuous_regApproxMap F i m (isHilbertEpsSelection_iff.mp hf₁).1 ε
    have hH_cont : Continuous (Function.uncurry H) :=
      (((continuous_const.sub continuous_fst).smul (hT1_cont.comp continuous_snd)).add
        (continuous_fst.smul ((hg_proj_cont.comp (F.stepIncl m).continuous).comp continuous_snd)))
    have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice m D) (fun _ ↦ 0) :=
      ⟨F.isOpen_slice m hD, F.isBounded_slice m hDbdd, hH_cont.continuousOn, continuousOn_const,
        fun t ht ⟨u, hu, hHu⟩ ↦ hproj_hom m hm₁ hε₁_lt₁ hε₂_lt₁ hf₁ hf₂ t ht u hu hHu⟩
    have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = g_proj ∘ F.stepIncl m := by ext u; simp [H, Function.comp_apply]
    have hH0 : H 0 = Ttilde1 := by ext u; simp [H]
    rw [hH1, hH0] at hinv
    exact hinv
  rw [hdeg_S2, hdeg_S1, hdeg_3eq]

end StepwiseDegreeStability

end Papers.arxiv_1805_07335
