module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v1),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.MaximalMonotoneDegree

import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Admissible Maximal Monotone Homotopies and Homotopy Invariance

Admissible homotopies of maximal monotone maps and homotopy invariance of `maximalMonotoneDegree`
(`arXiv:1805.07335v1`, Section 2, Definition 2.6 and Proposition 2.7, lines 459–481).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v1`), Section 2:
- Definition 2.6 (admissible homotopy, lines 459–466)
- Proposition 2.7 (homotopy invariance, lines 468–481)
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u v


section WeakHelpers

private lemma exists_subseq_weak_uc {E : Type*} [NormedAddCommGroup E]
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

private lemma exists_subseq_weakDual_le {E : Type*} [NormedAddCommGroup E]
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

private lemma opNorm_le_of_unit_ball_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) {B : ℝ} (hB : 0 ≤ B) (hunit : ∀ v : E, ‖v‖ ≤ 1 → L v ≤ B) :
    ‖L‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound L hB fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hv : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le), inv_mul_cancel₀ hnw_pos.ne']
    have hpos := hunit (‖w‖⁻¹ • w) hv
    have hneg := hunit (-(‖w‖⁻¹ • w)) (by rwa [norm_neg])
    rw [map_neg, map_smul, smul_eq_mul] at hneg; rw [map_smul, smul_eq_mul] at hpos
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hneg hnw_pos.le
      have hc : -(‖w‖⁻¹ * L w) * ‖w‖ = -L w := by
        rw [neg_mul, mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hnw_pos.ne', mul_one]
      rw [hc] at this; linarith
    · have := mul_le_mul_of_nonneg_right hpos hnw_pos.le
      have hc : ‖w‖⁻¹ * L w * ‖w‖ = L w := by
        rw [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hnw_pos.ne', mul_one]
      rwa [hc] at this

end WeakHelpers

section HomotopyInvariance

/-- **Admissible homotopy of maximal monotone maps** (`main.tex` Definition 2.6, lines 459–466):
$h : [0, 1] \times Y \to 2^{X^*}$ is maximal monotone along $i$ for each $t \in [0, 1]$,
jointly locally bounded on $[0, 1] \times Y$ (`IsLocallyBoundedMap`), jointly norm-to-weak
sequentially closed on $[0, 1] \times Y$, sequentially lower semicontinuous in $t \in [0, 1]$,
and satisfies $0 \notin \mathrm{cl}\, h([0, 1] \times \partial D)$. -/
def IsAdmissibleMonotoneHomotopy {X : Type v} {Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Y →L[ℝ] X) (h : ℝ → Y → Set (StrongDual ℝ X)) (D : Set Y) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, IsMaximalMonotoneAlong i (h t)) ∧
    IsLocallyBoundedMap (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2) ∧
    (∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto t atTop (𝓝 t₀) → ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
        ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ h (t m) (y m)) →
          ∀ (f : StrongDual ℝ X),
            Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ h t₀ y₀) ∧
    (∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ (z₀ : Y), ∀ zstar₀ ∈ h s₀ z₀,
      ∀ (r : ℕ → ℝ), (∀ k, r k ∈ Set.Icc (0 : ℝ) 1) → Tendsto r atTop (𝓝 s₀) →
        ∃ wstar : ℕ → StrongDual ℝ X, (∀ k, wstar k ∈ h (r k) z₀) ∧
          Tendsto wstar atTop (𝓝 zstar₀)) ∧
    (0 : StrongDual ℝ X) ∉
      closure (setImage (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2) (Set.univ ×ˢ frontier D))

theorem isAdmissibleMonotoneHomotopy_def {X : Type v} {Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Y →L[ℝ] X) (h : ℝ → Y → Set (StrongDual ℝ X)) (D : Set Y) :
    IsAdmissibleMonotoneHomotopy i h D =
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, IsMaximalMonotoneAlong i (h t)) ∧
        IsLocallyBoundedMap (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2) ∧
        (∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
          Tendsto t atTop (𝓝 t₀) → ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
            ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ h (t m) (y m)) →
              ∀ (f : StrongDual ℝ X),
                Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
                  (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ h t₀ y₀) ∧
        (∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ (z₀ : Y), ∀ zstar₀ ∈ h s₀ z₀,
          ∀ (r : ℕ → ℝ), (∀ k, r k ∈ Set.Icc (0 : ℝ) 1) → Tendsto r atTop (𝓝 s₀) →
            ∃ wstar : ℕ → StrongDual ℝ X, (∀ k, wstar k ∈ h (r k) z₀) ∧
              Tendsto wstar atTop (𝓝 zstar₀)) ∧
        (0 : StrongDual ℝ X) ∉ closure
          (setImage (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2) (Set.univ ×ˢ frontier D))) := by
  unfold IsAdmissibleMonotoneHomotopy; rfl

/-- Local boundedness of each slice `h t` from `IsAdmissibleMonotoneHomotopy i h D`. -/
theorem IsAdmissibleMonotoneHomotopy.isLocallyBoundedMap_slice {X : Type v} {Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {h : ℝ → Y → Set (StrongDual ℝ X)} {D : Set Y}
    (hadm : IsAdmissibleMonotoneHomotopy i h D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsLocallyBoundedMap (h t) := by
  rw [isLocallyBoundedMap_iff]
  intro y
  obtain ⟨U, hU, hUbdd⟩ := isLocallyBoundedMap_iff.mp hadm.2.1 (⟨t, ht⟩, y)
  have hcont : Continuous (fun z : Y ↦ ((⟨t, ht⟩ : Set.Icc (0 : ℝ) 1), z)) :=
    continuous_const.prodMk continuous_id
  refine ⟨(fun z : Y ↦ ((⟨t, ht⟩ : Set.Icc (0 : ℝ) 1), z)) ⁻¹' U, hcont.continuousAt hU,
    hUbdd.subset fun f hf ↦ ?_⟩
  obtain ⟨z, hz, hfz⟩ := mem_setImage_iff.mp hf
  exact mem_setImage_iff.mpr ⟨(⟨t, ht⟩, z), hz, hfz⟩

/-- Boundary gap at each slice `h t` from `IsAdmissibleMonotoneHomotopy i h D`. -/
theorem IsAdmissibleMonotoneHomotopy.notMem_closure_slice {X : Type v} {Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {h : ℝ → Y → Set (StrongDual ℝ X)} {D : Set Y}
    (hadm : IsAdmissibleMonotoneHomotopy i h D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (0 : StrongDual ℝ X) ∉ closure (setImage (h t) (frontier D)) := by
  intro h0
  refine hadm.2.2.2.2 (closure_mono ?_ h0)
  rintro f hf
  obtain ⟨y, hy, hfy⟩ := mem_setImage_iff.mp hf
  exact mem_setImage_iff.mpr ⟨(⟨t, ht⟩, y), ⟨Set.mem_univ _, hy⟩, hfy⟩

/-- Uniform regularization gap across $t \in [0, 1]$ for an admissible monotone homotopy. -/
theorem exists_pos_notMem_closure_homotopy_perturbDuality
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Y →L[ℝ] X) {h : ℝ → Y → Set (StrongDual ℝ X)} {D : Set Y}
    (hadm : IsAdmissibleMonotoneHomotopy i h D) (hDbdd : Bornology.IsBounded D) :
    ∃ ε₀ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
      (0 : StrongDual ℝ X) ∉ closure (setImage (perturbDuality i (h t) ε) (frontier D)) := by
  by_contra! hall
  choose t ht ε hε hcl using fun k : ℕ ↦ hall (1 / ((k : ℝ) + 1)) (by positivity)
  have hfr_bdd : Bornology.IsBounded (frontier D) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
    exact (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
      ⟨R, fun _ hx ↦ Metric.isClosed_closedBall.closure_subset_iff.mpr hR
        (frontier_subset_closure hx)⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hfr_bdd
  let M := max R 0
  have hnear (k : ℕ) : ∃ y ∈ frontier D, ∃ xstar ∈ h (t k) y,
      ‖xstar + ε k • NormedSpace.dualityMap ℝ (i y)‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (hcl k) (1 / ((k : ℝ) + 1))
      (by positivity)
    obtain ⟨y, hy, xstar, hxstar, rfl⟩ := mem_setImage_iff.mp hg_mem
    rw [dist_zero_left] at hg_dist
    exact ⟨y, hy, xstar, hxstar, hg_dist⟩
  choose y hy xstar hxstar hnorm using hnear
  have hy_norm (k : ℕ) : ‖y k‖ ≤ M := by
    have h1 : ‖y k‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hy k)
    exact h1.trans (le_max_left R 0)
  have hxstar_tend : Tendsto xstar atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + (1 / ((k : ℝ) + 1)) * (‖i‖ * M))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h1.add (h1.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖ * M) atTop (𝓝 (‖i‖ * M))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have htri : ‖xstar k‖ ≤
        ‖xstar k + ε k • NormedSpace.dualityMap ℝ (i (y k))‖ +
          ‖ε k • NormedSpace.dualityMap ℝ (i (y k))‖ := by
      simpa using norm_add_le (xstar k + ε k • NormedSpace.dualityMap ℝ (i (y k)))
        (-(ε k • NormedSpace.dualityMap ℝ (i (y k))))
    have hJ : ‖ε k • NormedSpace.dualityMap ℝ (i (y k))‖ ≤ (1 / ((k : ℝ) + 1)) * (‖i‖ * M) := by
      rw [norm_smul, Real.norm_of_nonneg (hε k).1, NormedSpace.norm_dualityMap]
      exact mul_le_mul (hε k).2
        ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hy_norm k) (norm_nonneg i)))
        (norm_nonneg _) (by positivity)
    linarith [hnorm k]
  refine hadm.2.2.2.2 (mem_closure_of_tendsto hxstar_tend (Eventually.of_forall fun k ↦ ?_))
  exact mem_setImage_iff.mpr ⟨(⟨t k, ht k⟩, y k), ⟨Set.mem_univ _, hy k⟩, hxstar k⟩

private lemma homotopy_approx_lower_bound
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : Y →L[ℝ] X} {h : ℝ → Y → Set (StrongDual ℝ X)} {D : Set Y}
    (hadm : IsAdmissibleMonotoneHomotopy i h D)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) {z₀ : Y} {zstar₀ : StrongDual ℝ X}
    {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (hr_tend : Tendsto r atTop (𝓝 s₀))
    {z u w : ℕ → Y}
    (hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (z k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)))
    (hu_diff : Tendsto (fun k ↦ u k - z k) atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 z₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ k, xstar k ∈ h (r k) (u k))
    {wstar : ℕ → StrongDual ℝ X} (hwstar : ∀ k, wstar k ∈ h (r k) z₀)
    (hwstar_tend : Tendsto wstar atTop (𝓝 zstar₀)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, -δ < xstar k (i (z k - w k)) := by
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (u k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    have h1 : Tendsto (fun k ↦ g (u k - z k)) atTop (𝓝 0) := by
      have hg0 : g 0 = 0 := map_zero g
      exact hg0 ▸ (g.continuous.tendsto 0).comp hu_diff
    have h2 : Tendsto (fun k ↦ g (z k)) atTop (𝓝 (g z₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak g
    simpa only [zero_add, map_sub, sub_add_cancel] using h1.add h2
  obtain ⟨U, hU, hUbdd⟩ := isLocallyBoundedMap_iff.mp hadm.2.1 (⟨s₀, hs₀⟩, z₀)
  obtain ⟨r₁, hr₁_pos, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hUbdd
  let M₀ : ℝ := max M₁ 0 * ‖i‖
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (le_max_right M₁ 0) (norm_nonneg i)
  have hM₀_bound {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hts : |t - s₀| ≤ r₀)
      {v : Y} (hv : v ∈ Metric.closedBall z₀ r₀) {vstar : StrongDual ℝ X}
      (hvstar : vstar ∈ h t v) : ‖vstar.comp i‖ ≤ M₀ := by
    have hmemU : (⟨t, ht⟩, v) ∈ U := by
      refine hball_U (Metric.mem_ball.mpr ?_)
      rw [Prod.dist_eq, max_lt_iff]
      have hdt : dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ⟨s₀, hs₀⟩ ≤ r₀ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hts
      exact ⟨hdt.trans_lt (half_lt_self hr₁_pos),
        (Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hr₁_pos)⟩
    have hvn : ‖vstar‖ ≤ max M₁ 0 :=
      (hM₁ vstar (mem_setImage_iff.mpr ⟨(⟨t, ht⟩, v), hmemU, hvstar⟩)).trans (le_max_left M₁ 0)
    exact (vstar.opNorm_comp_le i).trans (mul_le_mul_of_nonneg_right hvn (norm_nonneg i))
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp
    (Filter.Tendsto.isBounded_range_of_toWeakSpace hu_weak)
  let R : ℝ := max R₁ 0 + ‖z₀‖
  have hR_nn : 0 ≤ R := add_nonneg (le_max_right R₁ 0) (norm_nonneg z₀)
  have hu_sub_bound (k : ℕ) : ‖u k - z₀‖ ≤ R :=
    (norm_sub_le (u k) z₀).trans (add_le_add_left
      ((hR₁ (u k) (Set.mem_range_self k)).trans (le_max_left R₁ 0)) ‖z₀‖)
  have hdual_bound {k : ℕ} (hrk : |r k - s₀| ≤ r₀) :
      ‖(xstar k).comp i‖ ≤ (xstar k (i (u k - z₀)) + M₀ * (R + r₀)) / r₀ := by
    have hunit (y : Y) (hy : ‖y‖ ≤ 1) :
        ((xstar k).comp i) y ≤ (xstar k (i (u k - z₀)) + M₀ * (R + r₀)) / r₀ := by
      let v : Y := z₀ + r₀ • y
      have hv_cb : v ∈ Metric.closedBall z₀ r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr₀_pos.le]
        exact mul_le_of_le_one_right hr₀_pos.le hy
      obtain ⟨vstar, hvstar⟩ := (isMaximalMonotoneAlong_iff.mp (hadm.1 (r k) (hr k))).2 v
      have hm := (hadm.1 (r k) (hr k)).isMonotoneAlong (hxstar k) hvstar
      have hexp : (xstar k - vstar) (i (u k - v)) =
          xstar k (i (u k - z₀)) - r₀ * ((xstar k).comp i) y - (vstar.comp i) (u k - v) := by
        have hsub : u k - v = (u k - z₀) - r₀ • y := by simp [v, sub_add_eq_sub_sub]
        simp only [hsub, sub_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul, smul_eq_mul]
        ring
      have hv_le : -(vstar.comp i) (u k - v) ≤ M₀ * (R + r₀) := by
        calc
          -(vstar.comp i) (u k - v) ≤ |((vstar.comp i) (u k - v))| := neg_le_abs _
          _ = ‖(vstar.comp i) (u k - v)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖vstar.comp i‖ * ‖u k - v‖ := (vstar.comp i).le_opNorm _
          _ ≤ M₀ * (R + r₀) := by
            refine mul_le_mul (hM₀_bound (hr k) hrk hv_cb hvstar) ?_ (norm_nonneg _) hM₀_nn
            rw [show u k - v = (u k - z₀) - r₀ • y by simp [v, sub_add_eq_sub_sub]]
            calc
              ‖(u k - z₀) - r₀ • y‖ ≤ ‖u k - z₀‖ + ‖r₀ • y‖ := norm_sub_le _ _
              _ = ‖u k - z₀‖ + r₀ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
              _ ≤ R + r₀ := add_le_add (hu_sub_bound k) (mul_le_of_le_one_right hr₀_pos.le hy)
      exact (le_div_iff₀ hr₀_pos).mpr (by linarith)
    exact opNorm_le_of_unit_ball_le ((xstar k).comp i) (by simpa using hunit 0 (by simp)) hunit
  let ζ : ℕ → Y := fun k ↦ w k + (u k - z k)
  have hζ_sub : Tendsto (fun k ↦ ‖z₀ - ζ k‖) atTop (𝓝 0) := by
    have hζ : Tendsto ζ atTop (𝓝 z₀) := by simpa [ζ] using hw.add hu_diff
    simpa only [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hζ
  have hwstar_eval : Tendsto (fun k ↦ wstar k (i (u k - z₀))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (wstar k - zstar₀) (i (u k - z₀))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : Tendsto (fun k ↦ ‖wstar k - zstar₀‖ * (‖i‖ * R)) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hwstar_tend).mul_const (‖i‖ * R)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [Real.norm_eq_abs]
      exact ((wstar k - zstar₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((i.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hu_sub_bound k) (norm_nonneg i))) (norm_nonneg _))
    have h2 : Tendsto (fun k ↦ zstar₀ (i (u k - z₀))) atTop (𝓝 0) := by
      simpa only [ContinuousLinearMap.comp_apply, map_sub, sub_self] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (zstar₀.comp i)).sub_const
          (zstar₀ (i z₀))
    simpa only [zero_add, sub_apply, sub_add_cancel] using h1.add h2
  intro δ hδ
  have hε₁ : 0 < r₀ * (δ / 2) / (M₀ * (R + r₀) + 1) := by positivity
  have h1 := hζ_sub.eventually (Iio_mem_nhds (lt_min hr₀_pos hε₁))
  have h2 : ∀ᶠ k in atTop, |wstar k (i (u k - z₀))| < δ / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hwstar_eval (δ / 2) (half_pos hδ)
  have h3 : ∀ᶠ k in atTop, |r k - s₀| ≤ r₀ := by
    filter_upwards [Metric.tendsto_nhds.mp hr_tend r₀ hr₀_pos] with k hk
    simpa [Real.dist_eq] using hk.le
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
  have hlt_r₀ : ‖z₀ - ζ k‖ < r₀ := hk1.trans_le (min_le_left _ _)
  have hlt_err : ‖z₀ - ζ k‖ < r₀ * (δ / 2) / (M₀ * (R + r₀) + 1) := hk1.trans_le (min_le_right _ _)
  have herr_prod : (‖z₀ - ζ k‖ / r₀) * (M₀ * (R + r₀)) < δ / 2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < M₀ * (R + r₀) + 1)).mp hlt_err
    have hdiv := (div_lt_iff₀ hr₀_pos).mpr
      (by linarith [norm_nonneg (z₀ - ζ k)] : ‖z₀ - ζ k‖ * (M₀ * (R + r₀)) < (δ / 2) * r₀)
    linarith [show (‖z₀ - ζ k‖ / r₀) * (M₀ * (R + r₀)) =
      ‖z₀ - ζ k‖ * (M₀ * (R + r₀)) / r₀ by ring]
  have hm_w : wstar k (i (u k - z₀)) ≤ xstar k (i (u k - z₀)) := by
    have hm := (hadm.1 (r k) (hr k)).isMonotoneAlong (hxstar k) (hwstar k)
    rwa [sub_apply, sub_nonneg] at hm
  have hsplit : xstar k (i (z k - w k)) =
      xstar k (i (u k - z₀)) + ((xstar k).comp i) (z₀ - ζ k) := by
    have hvec : z k - w k = (u k - z₀) + (z₀ - ζ k) := by dsimp [ζ]; abel
    rw [hvec, map_add, map_add, ContinuousLinearMap.comp_apply]
  have hrem_ge : -‖(xstar k).comp i‖ * ‖z₀ - ζ k‖ ≤ ((xstar k).comp i) (z₀ - ζ k) := by
    have habs : |((xstar k).comp i) (z₀ - ζ k)| ≤ ‖(xstar k).comp i‖ * ‖z₀ - ζ k‖ := by
      rw [← Real.norm_eq_abs]; exact ((xstar k).comp i).le_opNorm (z₀ - ζ k)
    linarith [(abs_le.mp habs).1]
  have hnorm_le : ‖(xstar k).comp i‖ * ‖z₀ - ζ k‖ ≤
      (‖z₀ - ζ k‖ / r₀) * xstar k (i (u k - z₀)) + (‖z₀ - ζ k‖ / r₀) * (M₀ * (R + r₀)) := by
    have hdb := mul_le_mul_of_nonneg_right (hdual_bound hk3) (norm_nonneg (z₀ - ζ k))
    linarith [show (xstar k (i (u k - z₀)) + M₀ * (R + r₀)) / r₀ * ‖z₀ - ζ k‖ =
      (‖z₀ - ζ k‖ / r₀) * xstar k (i (u k - z₀)) + (‖z₀ - ζ k‖ / r₀) * (M₀ * (R + r₀)) by ring]
  have hcoef_nn : 0 ≤ 1 - ‖z₀ - ζ k‖ / r₀ :=
    sub_nonneg.mpr ((div_le_one hr₀_pos).mpr hlt_r₀.le)
  have hcoef_le : 1 - ‖z₀ - ζ k‖ / r₀ ≤ 1 :=
    sub_le_self 1 (div_nonneg (norm_nonneg _) hr₀_pos.le)
  have hmain : -(δ / 2) < (1 - ‖z₀ - ζ k‖ / r₀) * xstar k (i (u k - z₀)) := by
    have hlow2 := mul_le_mul_of_nonneg_left ((neg_abs_le _).trans hm_w) hcoef_nn
    have hlow3 : -|wstar k (i (u k - z₀))| ≤
        (1 - ‖z₀ - ζ k‖ / r₀) * -|wstar k (i (u k - z₀))| := by
      nlinarith [abs_nonneg (wstar k (i (u k - z₀)))]
    linarith
  linarith

/-- **Homotopy invariance of maximal monotone degree** (`main.tex` Proposition 2.7, lines 468–471):
if $h : [0, 1] \times Y \to 2^{X^*}$ is an admissible homotopy of maximal monotone maps on an
open bounded set $D \subseteq Y$, then $\deg(h(t), D, 0) = \deg(h(0), D, 0)$ for all
$t \in [0, 1]$. -/
theorem maximalMonotoneDegree_homotopy_invariant
    {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y]
    (F : BrowderTonFiltration Y) {i : Y →L[ℝ] X} (hi : IsBoundedBelowCLM i)
    {h : ℝ → Y → Set (StrongDual ℝ X)} {D : Set Y}
    (hD : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (hadm : IsAdmissibleMonotoneHomotopy i h D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    maximalMonotoneDegree F i (h t) D = maximalMonotoneDegree F i (h 0) D := by
  obtain ⟨ε₀, hε₀, hgap⟩ := exists_pos_notMem_closure_homotopy_perturbDuality i hadm hDbdd
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hε_le : ε ≤ ε₀ := half_le_self hε₀.le
  have hreg_eq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      regularizedMaximalMonotoneDegree F i (h s) D ε = maximalMonotoneDegree F i (h s) D :=
    regularizedMaximalMonotoneDegree_eq_maximalMonotoneDegree_of_forall_Ioc
      F hi (hadm.1 s hs) (hadm.isLocallyBoundedMap_slice hs) hD hDbdd
      (hadm.notMem_closure_slice hs) hε (fun r hr ↦ hgap s hs r ⟨hr.1.le, hr.2.trans hε_le⟩)
  rw [← hreg_eq t ht, ← hreg_eq 0 ⟨le_rfl, zero_le_one⟩]
  let IsParamSelAt (n : ℕ) (ε' : ℝ) (s : ℝ) (f : F.subspace n → F.subspace n) : Prop :=
    ∀ x : F.subspace n,
      ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ z₁ : F.subspace n, ∃ z₂ ∈ F.approxMap i n (h r) z₁.1,
        |s - r| < ε' ∧ F.hilbertNorm n (x - z₁) < ε' ∧ F.hilbertNorm n (f x - z₂) < ε'
  have hhom_ne : ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ M, ∀ {ε' : ℝ},
      0 < ε' → ε' * filtrationScale F n < δ →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {g₁ g₂ : F.subspace n → F.subspace n},
        IsParamSelAt n ε' s g₁ → IsParamSelAt n ε' s g₂ →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (F.slice n D),
          (1 - τ) • regApproxMap F i n g₁ ε z + τ • regApproxMap F i n g₂ ε z ≠ 0 := by
    by_contra! hall
    choose n hn ε' hε'_pos hε'_lt s hs f₁ f₂ hf₁ hf₂ τ hτ z hz hzero using
      fun k : ℕ ↦ hall k (1 / ((k : ℝ) + 1)) (by positivity)
    have hε'_scale : Tendsto (fun k ↦ ε' k * filtrationScale F (n k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun k ↦ mul_nonneg (hε'_pos k).le (filtrationScale_pos F (n k)).le)
        (fun k ↦ (hε'_lt k).le)
    have hε'_zero : Tendsto ε' atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε'_scale
        (fun k ↦ (hε'_pos k).le)
        (fun k ↦ le_mul_of_one_le_right (hε'_pos k).le (one_le_filtrationScale F (n k)))
    have hfr_bdd : Bornology.IsBounded (frontier D) := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hDbdd
      exact (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
        ⟨R, fun _ hx ↦ Metric.isClosed_closedBall.closure_subset_iff.mpr hR
          (frontier_subset_closure hx)⟩
    have hz_fr (k : ℕ) : (z k : Y) ∈ frontier D := F.frontier_slice_subset (n k) hD (hz k)
    obtain ⟨z₀, φ₁, hφ₁, hz_weak⟩ := exists_subseq_weak_uc
      (hfr_bdd.subset (Set.range_subset_iff.mpr hz_fr))
    obtain ⟨s₀, hs₀, φ₂, hφ₂, hs_tend⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ hs (φ₁ k))
    obtain ⟨τ₀, hτ₀, φ₃, hφ₃, hτ_tend⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun k ↦ τ (φ₁ (φ₂ k))) (fun k ↦ hτ (φ₁ (φ₂ k)))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
    have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
    have hn_ψ : Tendsto (fun k ↦ n (ψ k)) atTop atTop :=
      (tendsto_atTop_mono hn tendsto_id).comp hψ.tendsto_atTop
    have hz_weak_ψ :
        Tendsto (fun k ↦ toWeakSpace ℝ Y ((z (ψ k) : Y))) atTop (𝓝 (toWeakSpace ℝ Y z₀)) :=
      (hz_weak.comp hφ₂.tendsto_atTop).comp hφ₃.tendsto_atTop
    have hs_tend_ψ : Tendsto (fun k ↦ s (ψ k)) atTop (𝓝 s₀) :=
      hs_tend.comp hφ₃.tendsto_atTop
    choose r₁ hr₁ u₁ z₂₁ hx₁_mem hs₁_dist hu₁_dist hf₁_dist using
      fun k ↦ hf₁ k (z k)
    choose xstar₁ hxstar₁_mem hxstar₁_eq using fun k ↦ F.mem_approxMap_iff.mp (hx₁_mem k)
    choose r₂ hr₂ u₂ z₂₂ hx₂_mem hs₂_dist hu₂_dist hf₂_dist using
      fun k ↦ hf₂ k (z k)
    choose xstar₂ hxstar₂_mem hxstar₂_eq using fun k ↦ F.mem_approxMap_iff.mp (hx₂_mem k)
    obtain ⟨Rs, hRs⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hfr_bdd
    let R₀ := max Rs 0
    have hz_norm (k : ℕ) : ‖(z k : Y)‖ ≤ R₀ := by
      have h1 : ‖(z k : Y)‖ ≤ Rs := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRs (hz_fr k)
      exact h1.trans (le_max_left Rs 0)
    have hu₁_norm_diff (k : ℕ) : ‖(u₁ k : Y) - (z k : Y)‖ ≤ ‖F.embed‖ * ε' k := by
      rw [← Submodule.coe_sub]
      refine (F.norm_le_opNorm_embed_mul_hilbertNorm (n k) (u₁ k - z k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F.embed)
      rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
      exact (hu₁_dist k).le
    have hu₂_norm_diff (k : ℕ) : ‖(u₂ k : Y) - (z k : Y)‖ ≤ ‖F.embed‖ * ε' k := by
      rw [← Submodule.coe_sub]
      refine (F.norm_le_opNorm_embed_mul_hilbertNorm (n k) (u₂ k - z k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F.embed)
      rw [F.hilbertNorm_def, map_sub, norm_sub_rev, ← map_sub, ← F.hilbertNorm_def]
      exact (hu₂_dist k).le
    have hu₁_diff_ψ : Tendsto (fun k ↦ (u₁ (ψ k) : Y) - (z (ψ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (ψ k)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
          (𝓝 ‖F.embed‖)).mul (hε'_zero.comp hψ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun k ↦ hu₁_norm_diff (ψ k))
    have hu₂_diff_ψ : Tendsto (fun k ↦ (u₂ (ψ k) : Y) - (z (ψ k) : Y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (ψ k)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop
          (𝓝 ‖F.embed‖)).mul (hε'_zero.comp hψ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun k ↦ hu₂_norm_diff (ψ k))
    obtain ⟨w_raw, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto z₀
    let w : ∀ k, F.subspace (n k) := fun k ↦ ⟨w_raw (n k), hw_mem (n k)⟩
    have hw_tend_ψ : Tendsto (fun k ↦ (w (ψ k) : Y)) atTop (𝓝 z₀) := hw_tend.comp hn_ψ
    have hw_bdd : ∃ Rw : ℝ, 0 ≤ Rw ∧ ∀ k, ‖(w k : Y)‖ ≤ Rw := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hw_tend.comp
        (tendsto_atTop_mono hn tendsto_id))) 1 zero_lt_one
      let Mw := max ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun j ↦ ‖(w j : Y)‖)) (‖z₀‖ + 1)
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
    obtain ⟨zstar₀, hzstar₀⟩ := (isMaximalMonotoneAlong_iff.mp (hadm.1 s₀ hs₀)).2 z₀
    have hr₁_tend_ψ : Tendsto (fun k ↦ r₁ (ψ k)) atTop (𝓝 s₀) := by
      have hdiff : Tendsto (fun k ↦ r₁ (ψ k) - s (ψ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hε'_zero.comp hψ.tendsto_atTop) (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hs₁_dist (ψ k)).le
      simpa using hdiff.add hs_tend_ψ
    have hr₂_tend_ψ : Tendsto (fun k ↦ r₂ (ψ k)) atTop (𝓝 s₀) := by
      have hdiff : Tendsto (fun k ↦ r₂ (ψ k) - s (ψ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hε'_zero.comp hψ.tendsto_atTop) (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hs₂_dist (ψ k)).le
      simpa using hdiff.add hs_tend_ψ
    obtain ⟨wstar₁, hwstar₁_mem, hwstar₁_tend⟩ :=
      hadm.2.2.2.1 s₀ hs₀ z₀ zstar₀ hzstar₀ (fun k ↦ r₁ (ψ k))
        (fun k ↦ hr₁ (ψ k)) hr₁_tend_ψ
    obtain ⟨wstar₂, hwstar₂_mem, hwstar₂_tend⟩ :=
      hadm.2.2.2.1 s₀ hs₀ z₀ zstar₀ hzstar₀ (fun k ↦ r₂ (ψ k))
        (fun k ↦ hr₂ (ψ k)) hr₂_tend_ψ
    have hJ_zw_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) < δ := by
      intro δ hδ
      have hεδ : 0 < ε * δ := mul_pos hε hδ
      have hεδ4 : 0 < ε * δ / 4 := by positivity
      have h1 := homotopy_approx_lower_bound hadm hs₀ (fun k ↦ hr₁ (ψ k)) hr₁_tend_ψ
        hz_weak_ψ hu₁_diff_ψ hw_tend_ψ (fun k ↦ hxstar₁_mem (ψ k)) hwstar₁_mem hwstar₁_tend
        (ε * δ / 2) (by positivity)
      have h2 := homotopy_approx_lower_bound hadm hs₀ (fun k ↦ hr₂ (ψ k)) hr₂_tend_ψ
        hz_weak_ψ hu₂_diff_ψ hw_tend_ψ (fun k ↦ hxstar₂_mem (ψ k)) hwstar₂_mem hwstar₂_tend
        (ε * δ / 2) (by positivity)
      have h3 : ∀ᶠ k in atTop,
          ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) < ε * δ / 4 := by
        have ht3 : Tendsto (fun k ↦ ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw))
            atTop (𝓝 0) := by
          simpa using Tendsto.mul (hε'_scale.comp hψ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ R₀ + Rw) atTop (𝓝 (R₀ + Rw)))
        filter_upwards [ht3.eventually (Iio_mem_nhds hεδ4)] with k hk using hk
      filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
      have hsel1 : |F.hilbertInner (n (ψ k))
          (f₁ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₁ (ψ k)))
          (z (ψ k) - w (ψ k))| ≤
          ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
        refine (F.abs_hilbertInner_le (n (ψ k)) _ _).trans ?_
        have hd : F.hilbertNorm (n (ψ k))
            (f₁ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₁ (ψ k))) ≤
            ε' (ψ k) := by
          rw [hxstar₁_eq (ψ k)]; exact (hf₁_dist (ψ k)).le
        have hw_h : F.hilbertNorm (n (ψ k)) (z (ψ k) - w (ψ k)) ≤
            filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (ψ k)) _).trans ?_
          have hnorm : ‖z (ψ k) - w (ψ k)‖ ≤ R₀ + Rw := by
            change ‖(z (ψ k) : Y) - (w (ψ k) : Y)‖ ≤ R₀ + Rw
            exact (norm_sub_le _ _).trans (add_le_add (hz_norm (ψ k)) (hRw (ψ k)))
          have hsc : ‖((F.subspaceEquiv (n (ψ k))).symm :
              F.subspace (n (ψ k)) →L[ℝ] F.hilbertSubspace (n (ψ k)))‖ ≤
              filtrationScale F (n (ψ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc (by positivity))
        exact (mul_le_mul hd hw_h (F.hilbertNorm_nonneg _ _) (hε'_pos (ψ k)).le).trans_eq (by ring)
      have hsel2 : |F.hilbertInner (n (ψ k))
          (f₂ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₂ (ψ k)))
          (z (ψ k) - w (ψ k))| ≤
          ε' (ψ k) * filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
        refine (F.abs_hilbertInner_le (n (ψ k)) _ _).trans ?_
        have hd : F.hilbertNorm (n (ψ k))
            (f₂ (ψ k) (z (ψ k)) - F.approxDual i (n (ψ k)) (xstar₂ (ψ k))) ≤
            ε' (ψ k) := by
          rw [hxstar₂_eq (ψ k)]; exact (hf₂_dist (ψ k)).le
        have hw_h : F.hilbertNorm (n (ψ k)) (z (ψ k) - w (ψ k)) ≤
            filtrationScale F (n (ψ k)) * (R₀ + Rw) := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (ψ k)) _).trans ?_
          have hnorm : ‖z (ψ k) - w (ψ k)‖ ≤ R₀ + Rw := by
            change ‖(z (ψ k) : Y) - (w (ψ k) : Y)‖ ≤ R₀ + Rw
            exact (norm_sub_le _ _).trans (add_le_add (hz_norm (ψ k)) (hRw (ψ k)))
          have hsc : ‖((F.subspaceEquiv (n (ψ k))).symm :
              F.subspace (n (ψ k)) →L[ℝ] F.hilbertSubspace (n (ψ k)))‖ ≤
              filtrationScale F (n (ψ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc (by positivity))
        exact (mul_le_mul hd hw_h (F.hilbertNorm_nonneg _ _) (hε'_pos (ψ k)).le).trans_eq (by ring)
      have hid := congrArg (fun x ↦ F.hilbertInner (n (ψ k)) x (z (ψ k) - w (ψ k))) (hzero (ψ k))
      rw [F.hilbertInner_zero_left] at hid
      simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
        F.hilbertInner_approxDuality, Submodule.coe_sub] at hid
      have hsel1' := (abs_le.mp hsel1).1
      have hsel2' := (abs_le.mp hsel2).1
      simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual, Submodule.coe_sub]
        at hsel1' hsel2'
      have ht1_nn : 0 ≤ 1 - τ (ψ k) := sub_nonneg.mpr (hτ (ψ k)).2
      have ht2_nn : 0 ≤ τ (ψ k) := (hτ (ψ k)).1
      have ht_sum : (1 - τ (ψ k)) + τ (ψ k) = 1 := sub_add_cancel 1 _
      have hb1 : -(3 * ε * δ / 4) ≤
          F.hilbertInner (n (ψ k)) (f₁ (ψ k) (z (ψ k))) (z (ψ k) - w (ψ k)) := by
        linarith [hsel1', hk1, hk3]
      have hb2 : -(3 * ε * δ / 4) ≤
          F.hilbertInner (n (ψ k)) (f₂ (ψ k) (z (ψ k))) (z (ψ k) - w (ψ k)) := by
        linarith [hsel2', hk2, hk3]
      have hconv_low : -(3 * ε * δ / 4) ≤
          (1 - τ (ψ k)) * F.hilbertInner (n (ψ k)) (f₁ (ψ k) (z (ψ k))) (z (ψ k) - w (ψ k)) +
          τ (ψ k) * F.hilbertInner (n (ψ k)) (f₂ (ψ k) (z (ψ k))) (z (ψ k) - w (ψ k)) := by
        have hm1 := mul_le_mul_of_nonneg_left hb1 ht1_nn
        have hm2 := mul_le_mul_of_nonneg_left hb2 ht2_nn
        have hlin : (1 - τ (ψ k)) * (-(3 * ε * δ / 4)) + τ (ψ k) * (-(3 * ε * δ / 4)) =
            -(3 * ε * δ / 4) := by
          calc
            _ = ((1 - τ (ψ k)) + τ (ψ k)) * (-(3 * ε * δ / 4)) := by ring
            _ = -(3 * ε * δ / 4) := by rw [ht_sum, one_mul]
        linarith [hm1, hm2, hlin]
      have hJ_comb : (1 - τ (ψ k)) * (ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
            (i ((z (ψ k) : Y) - (w (ψ k) : Y)))) +
          τ (ψ k) * (ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
            (i ((z (ψ k) : Y) - (w (ψ k) : Y)))) =
          ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
            (i ((z (ψ k) : Y) - (w (ψ k) : Y))) := by
        calc
          _ = ((1 - τ (ψ k)) + τ (ψ k)) * (ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
                (i ((z (ψ k) : Y) - (w (ψ k) : Y)))) := by ring
          _ = _ := by rw [ht_sum, one_mul]
      have heps_lt : ε * NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))
          (i ((z (ψ k) : Y) - (w (ψ k) : Y))) < ε * δ := by
        linarith [hid, hconv_low, hJ_comb, hεδ4]
      exact lt_of_mul_lt_mul_left heps_lt hε.le
    have hJ_upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - z₀)) < δ := by
      intro δ hδ
      have hδ2 : 0 < δ / 2 := by positivity
      have h1 := hJ_zw_upper (δ / 2) hδ2
      have h2 : ∀ᶠ k in atTop, ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) < δ / 2 := by
        have ht : Tendsto (fun k ↦ ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖)) atTop (𝓝 0) := by
          simpa using
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖ * R₀) atTop (𝓝 (‖i‖ * R₀))).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖i‖) atTop (𝓝 ‖i‖)).mul
                (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend_ψ)))
        filter_upwards [ht.eventually (Iio_mem_nhds hδ2)] with k hk using hk
      filter_upwards [h1, h2] with k hk1 hk2
      have hsplit : NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - z₀)) =
          NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((z (ψ k) : Y) - (w (ψ k) : Y))) +
          NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀)) := by
        rw [← map_add, ← map_add]
        exact congrArg (NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)))
          (congrArg i (sub_add_sub_cancel _ _ _).symm)
      have htail : |NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀))| ≤
          ‖i‖ * R₀ * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) := by
        calc
          |NormedSpace.dualityMap ℝ (i (z (ψ k) : Y)) (i ((w (ψ k) : Y) - z₀))| ≤
              ‖NormedSpace.dualityMap ℝ (i (z (ψ k) : Y))‖ * ‖i ((w (ψ k) : Y) - z₀)‖ :=
            (NormedSpace.dualityMap ℝ _).le_opNorm _
          _ = ‖i (z (ψ k) : Y)‖ * ‖i ((w (ψ k) : Y) - z₀)‖ := by rw [NormedSpace.norm_dualityMap]
          _ ≤ (‖i‖ * R₀) * (‖i‖ * ‖(w (ψ k) : Y) - z₀‖) :=
            mul_le_mul ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz_norm (ψ k))
              (norm_nonneg i))) (i.le_opNorm _) (norm_nonneg _) (by positivity)
      linarith [(abs_le.mp htail).2]
    have hz_norm_tend : Tendsto (fun k ↦ (z (ψ k) : Y)) atTop (𝓝 z₀) :=
      hi.tendsto_of_tendsto_map
        (tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt i hz_weak_ψ hJ_upper)
    have hz₀_fr : z₀ ∈ frontier D :=
      isClosed_frontier.mem_of_tendsto hz_norm_tend (Eventually.of_forall fun k ↦ hz_fr (ψ k))
    have hu₁_norm_ψ : Tendsto (fun k ↦ (u₁ (ψ k) : Y)) atTop (𝓝 z₀) := by
      simpa using hu₁_diff_ψ.add hz_norm_tend
    have hu₂_norm_ψ : Tendsto (fun k ↦ (u₂ (ψ k) : Y)) atTop (𝓝 z₀) := by
      simpa using hu₂_diff_ψ.add hz_norm_tend
    have hp₁_tend : Tendsto (fun k ↦ ((⟨r₁ (ψ k), hr₁ (ψ k)⟩ : Set.Icc (0 : ℝ) 1), (u₁ (ψ k) : Y)))
        atTop (𝓝 (⟨s₀, hs₀⟩, z₀)) :=
      (tendsto_subtype_rng.mpr hr₁_tend_ψ).prodMk_nhds hu₁_norm_ψ
    have hp₂_tend : Tendsto (fun k ↦ ((⟨r₂ (ψ k), hr₂ (ψ k)⟩ : Set.Icc (0 : ℝ) 1), (u₂ (ψ k) : Y)))
        atTop (𝓝 (⟨s₀, hs₀⟩, z₀)) :=
      (tendsto_subtype_rng.mpr hr₂_tend_ψ).prodMk_nhds hu₂_norm_ψ
    obtain ⟨Cx₁, hCx₁0, hxstar₁_norm_ψ⟩ :=
      exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hadm.2.1 hp₁_tend
        (fun k ↦ hxstar₁_mem (ψ k))
    obtain ⟨Cx₂, _, hxstar₂_norm_ψ⟩ :=
      exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hadm.2.1 hp₂_tend
        (fun k ↦ hxstar₂_mem (ψ k))
    let Cx : ℝ := max Cx₁ Cx₂
    have hCx0 : 0 ≤ Cx := hCx₁0.trans (le_max_left _ _)
    have hxstar₁_ψ (k : ℕ) : ‖xstar₁ (ψ k)‖ ≤ Cx :=
      (hxstar₁_norm_ψ k).trans (le_max_left _ _)
    have hxstar₂_ψ (k : ℕ) : ‖xstar₂ (ψ k)‖ ≤ Cx :=
      (hxstar₂_norm_ψ k).trans (le_max_right _ _)
    have hreflX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := X)
    obtain ⟨f₁_lim, ρ₁, hρ₁, hf₁_wstar⟩ :=
      exists_subseq_weakDual_le hreflX hxstar₁_ψ
    obtain ⟨f₂_lim, ρ₂, hρ₂, hf₂_wstar⟩ :=
      exists_subseq_weakDual_le hreflX (fun k ↦ hxstar₂_ψ (ρ₁ k))
    let χ : ℕ → ℕ := ψ ∘ ρ₁ ∘ ρ₂
    have hχ : StrictMono χ := hψ.comp (hρ₁.comp hρ₂)
    have hz_norm_χ : Tendsto (fun k ↦ (z (χ k) : Y)) atTop (𝓝 z₀) :=
      hz_norm_tend.comp (hρ₁.comp hρ₂).tendsto_atTop
    have hu₁_norm_χ : Tendsto (fun k ↦ (u₁ (χ k) : Y)) atTop (𝓝 z₀) := by
      have hdiff : Tendsto (fun k ↦ (u₁ (χ k) : Y) - (z (χ k) : Y)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (χ k)) atTop (𝓝 0) := by
          simpa using Tendsto.mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
            (hε'_zero.comp hχ.tendsto_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) (fun k ↦ hu₁_norm_diff (χ k))
      simpa using hdiff.add hz_norm_χ
    have hu₂_norm_χ : Tendsto (fun k ↦ (u₂ (χ k) : Y)) atTop (𝓝 z₀) := by
      have hdiff : Tendsto (fun k ↦ (u₂ (χ k) : Y) - (z (χ k) : Y)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ‖F.embed‖ * ε' (χ k)) atTop (𝓝 0) := by
          simpa using Tendsto.mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖F.embed‖) atTop (𝓝 ‖F.embed‖))
            (hε'_zero.comp hχ.tendsto_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) (fun k ↦ hu₂_norm_diff (χ k))
      simpa using hdiff.add hz_norm_χ
    have hr₁_tend_χ : Tendsto (fun k ↦ r₁ (χ k)) atTop (𝓝 s₀) := by
      have hdiff : Tendsto (fun k ↦ r₁ (χ k) - s (χ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hε'_zero.comp hχ.tendsto_atTop) (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hs₁_dist (χ k)).le
      simpa [χ] using hdiff.add (hs_tend_ψ.comp (hρ₁.comp hρ₂).tendsto_atTop)
    have hr₂_tend_χ : Tendsto (fun k ↦ r₂ (χ k)) atTop (𝓝 s₀) := by
      have hdiff : Tendsto (fun k ↦ r₂ (χ k) - s (χ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hε'_zero.comp hχ.tendsto_atTop) (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hs₂_dist (χ k)).le
      simpa [χ] using hdiff.add (hs_tend_ψ.comp (hρ₁.comp hρ₂).tendsto_atTop)
    have toWeak_of_topDual {g_seq : ℕ → StrongDual ℝ X} {g_lim : StrongDual ℝ X}
        (hg : Tendsto (fun k ↦ StrongDual.toWeakDual (g_seq k)) atTop
          (𝓝 (StrongDual.toWeakDual g_lim))) :
        Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (g_seq k)) atTop
          (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) g_lim)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro Φ
      obtain ⟨x, rfl⟩ :=
        (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := X)) Φ
      exact (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hg) x
    have hf₁_mem : f₁_lim ∈ h s₀ z₀ :=
      hadm.2.2.1 (fun k ↦ r₁ (χ k)) s₀ (fun k ↦ hr₁ (χ k)) hr₁_tend_χ
        (fun k ↦ (u₁ (χ k) : Y)) z₀ hu₁_norm_χ (fun k ↦ xstar₁ (χ k))
        (fun k ↦ hxstar₁_mem (χ k)) f₁_lim
        (toWeak_of_topDual (hf₁_wstar.comp hρ₂.tendsto_atTop))
    have hf₂_mem : f₂_lim ∈ h s₀ z₀ :=
      hadm.2.2.1 (fun k ↦ r₂ (χ k)) s₀ (fun k ↦ hr₂ (χ k)) hr₂_tend_χ
        (fun k ↦ (u₂ (χ k) : Y)) z₀ hu₂_norm_χ (fun k ↦ xstar₂ (χ k))
        (fun k ↦ hxstar₂_mem (χ k)) f₂_lim (toWeak_of_topDual hf₂_wstar)
    let xstar₀ : StrongDual ℝ X := (1 - τ₀) • f₁_lim + τ₀ • f₂_lim
    have hxstar₀_mem : xstar₀ ∈ h s₀ z₀ :=
      convex_apply_of_isMaximalMonotoneGraphAlong (isMaximalMonotoneAlong_iff.mp (hadm.1 s₀ hs₀)).1
        z₀ hf₁_mem hf₂_mem (sub_nonneg.mpr hτ₀.2) hτ₀.1 (sub_add_cancel 1 τ₀)
    have hzero_on_Y (v₀ : Y) : (xstar₀ + ε • NormedSpace.dualityMap ℝ (i z₀)) (i v₀) = 0 := by
      obtain ⟨v_raw, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v₀
      let v : ∀ k, F.subspace (n k) := fun k ↦ ⟨v_raw (n k), hv_mem (n k)⟩
      have hv_tend_χ : Tendsto (fun k ↦ (v (χ k) : Y)) atTop (𝓝 v₀) :=
        (hv_tend.comp hn_ψ).comp (hρ₁.comp hρ₂).tendsto_atTop
      have hv_bdd : ∃ Rv : ℝ, 0 ≤ Rv ∧ ∀ k, ‖(v k : Y)‖ ≤ Rv := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hv_tend.comp
          (tendsto_atTop_mono hn tendsto_id))) 1 zero_lt_one
        let Mv := max ((Finset.range (N + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun j ↦ ‖(v j : Y)‖)) (‖v₀‖ + 1)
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
      have herr_sel1 : Tendsto (fun k ↦ F.hilbertInner (n (χ k))
          (f₁ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₁ (χ k))) (v (χ k)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ε' (χ k) * filtrationScale F (n (χ k)) * Rv)
            atTop (𝓝 0) := by
          simpa using Tendsto.mul (hε'_scale.comp hχ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        refine (F.abs_hilbertInner_le (n (χ k)) _ _).trans ?_
        have hd : F.hilbertNorm (n (χ k))
            (f₁ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₁ (χ k))) ≤
            ε' (χ k) := by
          rw [hxstar₁_eq (χ k)]; exact (hf₁_dist (χ k)).le
        have hv : F.hilbertNorm (n (χ k)) (v (χ k)) ≤ filtrationScale F (n (χ k)) * Rv := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (χ k)) _).trans ?_
          have hsc : ‖((F.subspaceEquiv (n (χ k))).symm :
              F.subspace (n (χ k)) →L[ℝ] F.hilbertSubspace (n (χ k)))‖ ≤
              filtrationScale F (n (χ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc hRv0)
        exact (mul_le_mul hd hv (F.hilbertNorm_nonneg _ _) (hε'_pos (χ k)).le).trans_eq (by ring)
      have herr_sel2 : Tendsto (fun k ↦ F.hilbertInner (n (χ k))
          (f₂ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₂ (χ k))) (v (χ k)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : Tendsto (fun k ↦ ε' (χ k) * filtrationScale F (n (χ k)) * Rv)
            atTop (𝓝 0) := by
          simpa using Tendsto.mul (hε'_scale.comp hχ.tendsto_atTop)
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Rv) atTop (𝓝 Rv))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        refine (F.abs_hilbertInner_le (n (χ k)) _ _).trans ?_
        have hd : F.hilbertNorm (n (χ k))
            (f₂ (χ k) (z (χ k)) - F.approxDual i (n (χ k)) (xstar₂ (χ k))) ≤
            ε' (χ k) := by
          rw [hxstar₂_eq (χ k)]; exact (hf₂_dist (χ k)).le
        have hv : F.hilbertNorm (n (χ k)) (v (χ k)) ≤ filtrationScale F (n (χ k)) * Rv := by
          refine (F.hilbertNorm_le_opNorm_symm_mul_norm (n (χ k)) _).trans ?_
          have hsc : ‖((F.subspaceEquiv (n (χ k))).symm :
              F.subspace (n (χ k)) →L[ℝ] F.hilbertSubspace (n (χ k)))‖ ≤
              filtrationScale F (n (χ k)) := by
            rw [filtrationScale_def]; exact le_add_of_nonneg_right zero_le_one
          exact (mul_le_mul_of_nonneg_left (hRv (χ k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hsc hRv0)
        exact (mul_le_mul hd hv (F.hilbertNorm_nonneg _ _) (hε'_pos (χ k)).le).trans_eq (by ring)
      have hx1_eval :
          Tendsto (fun k ↦ xstar₁ (χ k) (i (v (χ k) : Y))) atTop (𝓝 (f₁_lim (i v₀))) := by
        have hdiff : Tendsto (fun k ↦ xstar₁ (χ k) (i ((v (χ k) : Y) - v₀))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hbound_lim :
              Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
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
          have hbound_lim :
              Tendsto (fun k ↦ Cx * (‖i‖ * ‖(v (χ k) : Y) - v₀‖)) atTop (𝓝 0) := by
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
      have hJ_eval :
          Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (i (z (χ k) : Y)) (i (v (χ k) : Y)))
            atTop (𝓝 (NormedSpace.dualityMap ℝ (i z₀) (i v₀))) := by
        have hJ_cont : Continuous (fun p : StrongDual ℝ X × X ↦ p.1 p.2) :=
          isBoundedBilinearMap_apply.continuous
        have hpair : Tendsto (fun k ↦
            (NormedSpace.dualityMap ℝ (i (z (χ k) : Y)), i (v (χ k) : Y))) atTop
            (𝓝 (NormedSpace.dualityMap ℝ (i z₀), i v₀)) := by
          rw [nhds_prod_eq]
          exact ((continuous_dualityMap.tendsto (i z₀)).comp
              (i.continuous.tendsto z₀ |>.comp hz_norm_χ)).prodMk
            (i.continuous.tendsto v₀ |>.comp hv_tend_χ)
        exact (hJ_cont.tendsto (NormedSpace.dualityMap ℝ (i z₀), i v₀)).comp hpair
      have hτ_χ : Tendsto (fun k ↦ τ (χ k)) atTop (𝓝 τ₀) :=
        hτ_tend.comp (hρ₁.comp hρ₂).tendsto_atTop
      have hterm1 := ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
        hτ_χ).mul (herr_sel1.add hx1_eval)
      have hterm2 := hτ_χ.mul (herr_sel2.add hx2_eval)
      have hsum := (hterm1.add hterm2).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ε) atTop (𝓝 ε)).mul hJ_eval)
      simp only [zero_add] at hsum
      have hlim_rhs : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
          (𝓝 ((1 - τ₀) * f₁_lim (i v₀) + τ₀ * f₂_lim (i v₀) +
            ε * NormedSpace.dualityMap ℝ (i z₀) (i v₀))) := by
        refine Tendsto.congr (fun k ↦ ?_) hsum
        have h0k := congrArg (fun x ↦ F.hilbertInner (n (χ k)) x (v (χ k))) (hzero (χ k))
        rw [F.hilbertInner_zero_left] at h0k
        simp only [regApproxMap_apply, F.hilbertInner_add_left, F.hilbertInner_smul_left,
          F.hilbertInner_approxDuality] at h0k
        simp only [F.hilbertInner_sub_left, F.hilbertInner_approxDual]
        linarith
      exact tendsto_nhds_unique (b := (0 : ℝ)) hlim_rhs tendsto_const_nhds
    exact hgap s₀ hs₀ ε ⟨hε.le, hε_le⟩ (subset_closure (mem_setImage_iff.mpr
      ⟨z₀, hz₀_fr, zero_mem_perturbDuality_of_forall_eval_eq_zero
        (hadm.1 s₀ hs₀) hxstar₀_mem hzero_on_Y⟩))
  obtain ⟨M, δ, hδ, hhom_t⟩ := hhom_ne
  obtain ⟨N_t, δ_t, hδ_t, hdeg_t⟩ :=
    eventually_eq_regularizedMaximalMonotoneDegree F hi (hadm.1 t ht)
      (hadm.isLocallyBoundedMap_slice ht) hD hDbdd hε (hgap t ht ε ⟨hε.le, hε_le⟩)
  obtain ⟨N_0, δ_0, hδ_0, hdeg_0⟩ :=
    eventually_eq_regularizedMaximalMonotoneDegree F hi (hadm.1 0 ⟨le_rfl, zero_le_one⟩)
      (hadm.isLocallyBoundedMap_slice ⟨le_rfl, zero_le_one⟩) hD hDbdd hε
      (hgap 0 ⟨le_rfl, zero_le_one⟩ ε ⟨hε.le, hε_le⟩)
  let n := max M (max N_t N_0)
  let δ_tot := min δ (min δ_t δ_0)
  have hδ_tot : 0 < δ_tot := lt_min hδ (lt_min hδ_t hδ_0)
  let eps' : ℝ := δ_tot / (2 * filtrationScale F n)
  have heps'_pos : 0 < eps' := div_pos hδ_tot (mul_pos two_pos (filtrationScale_pos F n))
  have heps'_lt : eps' * filtrationScale F n < δ_tot := by
    have hne : filtrationScale F n ≠ 0 := (filtrationScale_pos F n).ne'
    calc
      (δ_tot / (2 * filtrationScale F n)) * filtrationScale F n = δ_tot / 2 := by field_simp [hne]
      _ < δ_tot := half_lt_self hδ_tot
  obtain ⟨f_param, hf_param_cont, hf_param_sel⟩ :=
    F.exists_approxMap_homotopy_hilbertNorm_epsSelection (i := i) n
      hadm.2.1 hadm.2.2.1
      (fun s hs y ↦ (isMaximalMonotoneAlong_iff.mp (hadm.1 s hs)).2 y)
      (fun s hs y ↦ convex_apply_of_isMaximalMonotoneGraphAlong
        (isMaximalMonotoneAlong_iff.mp (hadm.1 s hs)).1 y)
      (half_pos heps'_pos)
  have hf_param {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsParamSelAt n eps' s (f_param s) :=
    fun x ↦ by
      obtain ⟨r, hr, z₁, z₂, hz₂, h1, h2, h3⟩ := hf_param_sel s hs x
      exact ⟨r, hr, z₁, z₂, hz₂, h1.trans (half_lt_self heps'_pos),
        h2.trans (half_lt_self heps'_pos), h3.trans (half_lt_self heps'_pos)⟩
  obtain ⟨gt, hgt_cont, hgt_sel⟩ :=
    F.exists_approxMap_hilbertNorm_epsSelection (i := i) n (hadm.1 t ht)
      (hadm.isLocallyBoundedMap_slice ht) heps'_pos
  have hgt_isl : IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n (h t) x.1) eps' gt :=
    isHilbertEpsSelection_iff.mpr ⟨hgt_cont, hgt_sel⟩
  have hgt_param : IsParamSelAt n eps' t gt := fun x ↦ by
    obtain ⟨z₁, z₂, hz₂, h1, h2⟩ := hgt_sel x
    exact ⟨t, ht, z₁, z₂, hz₂, by simpa [sub_self, abs_zero] using heps'_pos, h1, h2⟩
  obtain ⟨g0, hg0_cont, hg0_sel⟩ :=
    F.exists_approxMap_hilbertNorm_epsSelection (i := i) n (hadm.1 0 ⟨le_rfl, zero_le_one⟩)
      (hadm.isLocallyBoundedMap_slice ⟨le_rfl, zero_le_one⟩) heps'_pos
  have hg0_isl : IsHilbertEpsSelection F n (fun x ↦ F.approxMap i n (h 0) x.1) eps' g0 :=
    isHilbertEpsSelection_iff.mpr ⟨hg0_cont, hg0_sel⟩
  have hg0_param : IsParamSelAt n eps' 0 g0 := fun x ↦ by
    obtain ⟨z₁, z₂, hz₂, h1, h2⟩ := hg0_sel x
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, z₁, z₂, hz₂,
      by simpa [sub_self, abs_zero] using heps'_pos, h1, h2⟩
  have hbridge_t : finiteDimBrouwerDegree (regApproxMap F i n (f_param t) ε) (F.slice n D) 0 =
      finiteDimBrouwerDegree (regApproxMap F i n gt ε) (F.slice n D) 0 := by
    let H : ℝ → F.subspace n → F.subspace n :=
      fun τ z ↦ (1 - τ) • regApproxMap F i n gt ε z + τ • regApproxMap F i n (f_param t) ε z
    have hH_cont : Continuous (Function.uncurry H) :=
      (((continuous_const.sub continuous_fst).smul
        ((continuous_regApproxMap F i n hgt_cont ε).comp continuous_snd)).add
        (continuous_fst.smul
          ((continuous_regApproxMap F i n (hf_param_cont.comp (continuous_const.prodMk
            continuous_id)) ε).comp continuous_snd)))
    have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice n D) (fun _ ↦ 0) :=
      ⟨F.isOpen_slice n hD, F.isBounded_slice n hDbdd, hH_cont.continuousOn, continuousOn_const,
        fun τ hτ ⟨z, hz, hHz⟩ ↦ hhom_t n (le_max_left M _) heps'_pos
          (heps'_lt.trans_le (min_le_left _ _)) ht hgt_param (hf_param ht) τ hτ z hz hHz⟩
    have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = regApproxMap F i n (f_param t) ε := by ext z; simp [H]
    have hH0 : H 0 = regApproxMap F i n gt ε := by ext z; simp [H]
    rw [hH1, hH0] at hinv
    exact hinv
  have hbridge_0 : finiteDimBrouwerDegree (regApproxMap F i n (f_param 0) ε) (F.slice n D) 0 =
      finiteDimBrouwerDegree (regApproxMap F i n g0 ε) (F.slice n D) 0 := by
    let H : ℝ → F.subspace n → F.subspace n :=
      fun τ z ↦ (1 - τ) • regApproxMap F i n g0 ε z + τ • regApproxMap F i n (f_param 0) ε z
    have hH_cont : Continuous (Function.uncurry H) :=
      (((continuous_const.sub continuous_fst).smul
        ((continuous_regApproxMap F i n hg0_cont ε).comp continuous_snd)).add
        (continuous_fst.smul
          ((continuous_regApproxMap F i n (hf_param_cont.comp (continuous_const.prodMk
            continuous_id)) ε).comp continuous_snd)))
    have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice n D) (fun _ ↦ 0) :=
      ⟨F.isOpen_slice n hD, F.isBounded_slice n hDbdd, hH_cont.continuousOn, continuousOn_const,
        fun τ hτ ⟨z, hz, hHz⟩ ↦ hhom_t n (le_max_left M _) heps'_pos
          (heps'_lt.trans_le (min_le_left _ _)) ⟨le_rfl, zero_le_one⟩ hg0_param
          (hf_param ⟨le_rfl, zero_le_one⟩) τ hτ z hz hHz⟩
    have hinv := finiteDimBrouwerDegree_homotopy_invariant hadmH ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = regApproxMap F i n (f_param 0) ε := by ext z; simp [H]
    have hH0 : H 0 = regApproxMap F i n g0 ε := by ext z; simp [H]
    rw [hH1, hH0] at hinv
    exact hinv
  have hbridge_s : finiteDimBrouwerDegree (regApproxMap F i n (f_param t) ε) (F.slice n D) 0 =
      finiteDimBrouwerDegree (regApproxMap F i n (f_param 0) ε) (F.slice n D) 0 := by
    let H : ℝ → F.subspace n → F.subspace n := fun s z ↦ regApproxMap F i n (f_param s) ε z
    have hH_eq : Function.uncurry H =
        fun p : ℝ × F.subspace n ↦ Function.uncurry f_param p +
          ε • F.approxDuality i n (p.2 : Y) := by
      ext ⟨s, z⟩; simp [H, regApproxMap_apply]
    have hH_cont : Continuous (Function.uncurry H) := by
      rw [hH_eq]
      exact hf_param_cont.add ((continuous_const_smul ε).comp
        ((F.continuous_approxDuality i n).comp (continuous_subtype_val.comp continuous_snd)))
    have hadmH : Dynamics.IsAdmissibleHomotopy H (F.slice n D) (fun _ ↦ 0) :=
      ⟨F.isOpen_slice n hD, F.isBounded_slice n hDbdd, hH_cont.continuousOn, continuousOn_const,
        fun s hs ⟨z, hz, hHz⟩ ↦ by
          have h1 := hhom_t n (le_max_left M _) heps'_pos
            (heps'_lt.trans_le (min_le_left _ _)) hs (hf_param hs) (hf_param hs)
            1 ⟨zero_le_one, le_rfl⟩ z hz
          simp only [sub_self, zero_smul, zero_add, one_smul] at h1
          exact h1 hHz⟩
    exact finiteDimBrouwerDegree_homotopy_invariant hadmH ht
  rw [← (hdeg_t n ((le_max_left N_t N_0).trans (le_max_right M _))
        (heps'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hgt_isl).2,
      ← (hdeg_0 n ((le_max_right N_t N_0).trans (le_max_right M _))
        (heps'_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hg0_isl).2,
      ← hbridge_t, ← hbridge_0, hbridge_s]

end HomotopyInvariance

end Papers.arxiv_1805_07335
