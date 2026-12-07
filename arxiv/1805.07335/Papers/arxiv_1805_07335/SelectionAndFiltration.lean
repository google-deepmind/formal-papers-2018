module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.Defs

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Cellina Approximate Selections, Rockafellar Local Boundedness, and Browder–Ton Filtrations

Analytic foundations for finite-rank approximations of maximal monotone multivalued operators
$T : Y \to 2^{X^*}$ along a continuous linear operator $i : Y \toL[\mathbb{R}] X$, adapted from
Section 1 of Mohammad Niksirat (`arXiv:1805.07335v2`):

1. **Cellina's approximate continuous selection theorem**: partition-of-unity construction of
   continuous single-valued $\varepsilon$-graph selections on general metric domains
   (`exists_continuous_approx_selection_metric`), normed-space specializations
   (`exists_isEpsSelection`, `exists_isEpsSelection_of_convex`), and induced Hilbert-norm and
   parametric homotopy selections on Browder–Ton subspaces
   (`BrowderTonFiltration.exists_hilbertNorm_epsSelection`,
   `BrowderTonFiltration.exists_hilbertNorm_homotopy_epsSelection`).
2. **Rockafellar's Baire local boundedness theorem**: unconditional local boundedness of the dual
   pullback $y \mapsto i^*(T(y)) \subseteq Y^*$ on any Banach space $Y$
   (`isLocallyBoundedMap_pullback_of_isMonotoneAlong`), unconditional local boundedness on $X$ when
   $Y = X$ (`isLocallyBoundedMap_of_isMonotoneOnSpace`), boundedness on compact sets
   (`isBounded_setImage_of_isCompact`), and the eventual lower bound along weak-norm difference
   sequences (`tendsto_monotone_approx_lower_bound`).
3. **Maximal monotone fiber geometry, norm-to-weak* graph closure, and demicontinuity**: closedness
   and convexity of fibers (`isClosed_apply_of_isMaximalMonotoneGraphAlong`,
   `convex_apply_of_isMaximalMonotoneGraphAlong`), norm-to-weak* sequential graph closure using
   Rockafellar local boundedness (`mem_of_tendsto_norm_of_tendsto_weakDual`), sequential weak
   extraction (`exists_subseq_tendsto_weak_mem`), and maximal monotonicity of demicontinuous
   single-valued monotone operators (`isMaximalMonotoneAlong_singleton_of_demicontinuous`,
   `isMaximalMonotoneOnSpace_dualityMap`).
4. **Browder–Ton filtration existence**: construction of an injective compact dense Hilbert
   embedding $H \hookrightarrow Y$ and nested finite-dimensional filtration on any separable real
   Banach space (`nonempty_browderTonFiltration`, `browderTonFiltration`,
   `exists_seq_mem_browderTonFiltration_subspace_tendsto`).
5. **Upper semicontinuity of finite-rank approximations**: compactness, closedness, convexity, and
   upper semicontinuity of $T_n : Y \to 2^{Y_n}$ and parametric homotopies on $[0, 1] \times Y$
   (`BrowderTonFiltration.isCompact_approxMap`, `BrowderTonFiltration.isClosed_approxMap`,
   `BrowderTonFiltration.isUpperSemicontinuous_approxMap`,
   `BrowderTonFiltration.isUpperSemicontinuous_approxMap_homotopy`).

## Main declarations

- `exists_continuous_approx_selection_metric`, `exists_isEpsSelection`,
  `exists_isEpsSelection_of_convex`, `BrowderTonFiltration.exists_hilbertNorm_epsSelection`,
  `BrowderTonFiltration.exists_hilbertNorm_homotopy_epsSelection`.
- `isLocallyBoundedMap_pullback_of_isMonotoneAlong`, `isLocallyBoundedMap_of_isMonotoneOnSpace`,
  `isLocallyBoundedMap_of_isMaximalMonotoneOnSpace`, `isBounded_setImage_of_isCompact`,
  `tendsto_monotone_approx_lower_bound`.
- `isClosed_apply_of_isMaximalMonotoneGraphAlong`, `convex_apply_of_isMaximalMonotoneGraphAlong`,
  `tendsto_toWeakSpace_strongDual_iff_toWeakDual`, `mem_of_tendsto_norm_of_tendsto_weakDual`,
  `exists_subseq_tendsto_weak_mem`, `exists_subseq_tendsto_weak_mem_onSpace`,
  `isMaximalMonotoneAlong_singleton_of_demicontinuous`, `isMaximalMonotoneOnSpace_dualityMap`.
- `nonempty_browderTonFiltration`, `browderTonFiltration`,
  `exists_seq_mem_browderTonFiltration_subspace_tendsto`.
- `BrowderTonFiltration.isCompact_approxMap`, `BrowderTonFiltration.isClosed_approxMap`,
  `BrowderTonFiltration.convex_approxMap_of_isMaximalMonotoneGraphAlong`,
  `BrowderTonFiltration.isUpperSemicontinuous_approxMap`,
  `BrowderTonFiltration.isUpperSemicontinuous_approxMap_id`,
  `BrowderTonFiltration.isUpperSemicontinuous_approxMap_homotopy`,
  `BrowderTonFiltration.exists_approxMap_hilbertNorm_epsSelection`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 1
(lines 82–190): Definition 1.1, Theorem 1.2, Proposition 1.3 (fiber closedness/convexity and
norm-to-weak* sequential closure), Proposition 1.4 (Browder–Ton Hilbert embedding and subspace
approximation), Definition 1.5, and Lemma 1.6.

## Formalization notes

- In Theorem 1.2 (`main.tex`, lines 92–101), the existence of an $\varepsilon$-continuous
  selection implicitly requires nonempty fibers `∀ x, (A x).Nonempty` (`exists_isEpsSelection`);
  closedness of `A x` is not needed when `A x` is convex (`exists_isEpsSelection_of_convex`).
- Along a general continuous linear map $i : Y \to X$, Rockafellar's Baire category argument yields
  local boundedness of the pullback $i^* \circ T$ in $Y^*$
  (`isLocallyBoundedMap_pullback_of_isMonotoneAlong`), which suffices for norm-to-weak* sequential
  graph closure (`mem_of_tendsto_norm_of_tendsto_weakDual`); sequential weak extraction in $X^*$
  (`exists_subseq_tendsto_weak_mem`, Proposition 1.3, Lemma 1.6) additionally uses reflexivity of
  $X$ and local boundedness of $T$ in $X^*$ (`IsLocallyBoundedMap T`), which holds automatically
  when $Y = X$ (`isLocallyBoundedMap_of_isMonotoneOnSpace`).
-/

@[expose] public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal lp

namespace Papers.arxiv_1805_07335

universe u v

/-! ### Cellina's approximate continuous selection theorem -/

section CellinaSelection

/-- Postcomposition of `IsUpperSemicontinuousAt` with a continuous map on the target space. -/
theorem IsUpperSemicontinuousAt.image_of_continuous {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] {A : X₁ → Set X₂} {g : X₂ → X₃} {x : X₁}
    (hA : IsUpperSemicontinuousAt A x) (hg : Continuous g) :
    IsUpperSemicontinuousAt (fun u ↦ g '' A u) x := by
  rw [isUpperSemicontinuousAt_iff_isOpen] at hA ⊢; intro O hO hsub
  obtain ⟨U, hUo, hxU, hUO⟩ := hA (g ⁻¹' O) (hO.preimage hg) (Set.image_subset_iff.mp hsub)
  exact ⟨U, hUo, hxU, fun u hu ↦ Set.image_subset_iff.mpr (hUO u hu)⟩

/-- Postcomposition of `IsUpperSemicontinuous` with a continuous map on the target space. -/
theorem IsUpperSemicontinuous.image_of_continuous {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] {A : X₁ → Set X₂} {g : X₂ → X₃}
    (hA : IsUpperSemicontinuous A) (hg : Continuous g) :
    IsUpperSemicontinuous (fun u ↦ g '' A u) := by
  rw [isUpperSemicontinuous_iff] at hA ⊢; exact fun x ↦ (hA x).image_of_continuous hg

/-- **Cellina's approximate selection theorem (convex-closure metric form)**: if `A : M → Set E` on
a metric space `M` into a real seminormed space `E` is upper semicontinuous with nonempty values
whose closures are convex, then for every `ε > 0` there is a continuous `f : M → E` whose graph lies
within `ε` of the fiberwise closure graph of `A`. -/
theorem exists_continuous_approx_selection_closure_metric {M E : Type*} [MetricSpace M]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : M → Set E}
    (husc : IsUpperSemicontinuous A) (hne : ∀ x, (A x).Nonempty)
    (hconv : ∀ x, Convex ℝ (closure (A x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → E, Continuous f ∧
      ∀ x : M, ∃ z₁ : M, ∃ z₂ ∈ closure (A z₁), dist x z₁ < ε ∧ ‖f x - z₂‖ < ε := by
  let V : M → Set E := fun x ↦ {w : E | ∃ y ∈ closure (A x), ‖w - y‖ < ε}
  have hVo (x : M) : IsOpen (V x) := by
    have heq : V x = ⋃ y ∈ closure (A x), Metric.ball y ε := by
      ext w; simp [V, Metric.mem_ball, dist_eq_norm]
    rw [heq]; exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hVsub (x : M) : A x ⊆ V x := fun y hy ↦ ⟨y, subset_closure hy, by simpa⟩
  have hVconv (x : M) : Convex ℝ (V x) := by
    rintro w₁ ⟨y₁, hy₁, hw₁⟩ w₂ ⟨y₂, hy₂, hw₂⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hconv x hy₁ hy₂ ha hb hab, ?_⟩
    have hsub : a • w₁ + b • w₂ - (a • y₁ + b • y₂) = a • (w₁ - y₁) + b • (w₂ - y₂) := by
      rw [smul_sub, smul_sub]; abel
    rw [hsub]
    calc
      ‖a • (w₁ - y₁) + b • (w₂ - y₂)‖ ≤ ‖a • (w₁ - y₁)‖ + ‖b • (w₂ - y₂)‖ := norm_add_le _ _
      _ = a * ‖w₁ - y₁‖ + b * ‖w₂ - y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * ε + b * ε := by
          rcases ha.eq_or_lt with rfl | ha'
          · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hw₂
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁ ha')
              (mul_le_mul_of_nonneg_left hw₂.le hb)
      _ = ε := by rw [← add_mul, hab, one_mul]
  have hloc (x : M) : ∃ r > 0, ∀ u ∈ Metric.ball x r, A u ⊆ V x := by
    obtain ⟨U, hUo, hxU, hUV⟩ := (isUpperSemicontinuousAt_iff_isOpen.mp
      (isUpperSemicontinuous_iff.mp husc x)) (V x) (hVo x) (hVsub x)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    exact ⟨r, hr, fun u hu ↦ hUV u (hball hu)⟩
  choose r hr_pos hr_sub using hloc
  let δ : M → ℝ := fun x ↦ min (r x / 2) (ε / 2)
  have hδ_pos (x : M) : 0 < δ x := lt_min (half_pos (hr_pos x)) (half_pos hε)
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : M ↦ Metric.ball i (δ i)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδ_pos x)⟩)
  choose y hy using hne
  refine ⟨fun x ↦ ∑ᶠ i, p i x • y i,
    hp.continuous_finsum_smul (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ continuousOn_const), fun x ↦ ?_⟩
  have hfin_ne : (p.finsupport x).Nonempty := by
    by_contra h_empty; have hsum := p.sum_finsupport (Set.mem_univ x)
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨z₁, hz₁_mem, hz₁_max⟩ := Finset.exists_max_image (p.finsupport x) δ hfin_ne
  have hx_ball_z₁ : x ∈ Metric.ball z₁ (δ z₁) :=
    hp z₁ (subset_closure ((p.mem_finsupport x).mp hz₁_mem))
  have hdist_xz₁ : dist x z₁ < ε :=
    (Metric.mem_ball.mp hx_ball_z₁).trans_le ((min_le_right _ _).trans (half_lt_self hε).le)
  have hf_mem : (∑ᶠ i, p i x • y i) ∈ V z₁ := by
    refine p.finsum_smul_mem_convex (g := fun i _ ↦ y i) (Set.mem_univ x)
      (fun i hi ↦ ?_) (hVconv z₁)
    have hi_fin : i ∈ p.finsupport x := (p.mem_finsupport x).mpr hi
    have hx_ball_i : x ∈ Metric.ball i (δ i) := hp i (subset_closure hi)
    have hdist_iz₁ : dist i z₁ < r z₁ := by
      calc
        dist i z₁ ≤ dist i x + dist x z₁ := dist_triangle i x z₁
        _ = dist x i + dist x z₁ := by rw [dist_comm i x]
        _ < δ i + δ z₁ := add_lt_add (Metric.mem_ball.mp hx_ball_i) (Metric.mem_ball.mp hx_ball_z₁)
        _ ≤ δ z₁ + δ z₁ := add_le_add_left (hz₁_max i hi_fin) _
        _ ≤ r z₁ / 2 + r z₁ / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = r z₁ := add_halves (r z₁)
    exact hr_sub z₁ i (Metric.mem_ball.mpr hdist_iz₁) (hy i)
  obtain ⟨z₂, hz₂, hfz₂⟩ := hf_mem; exact ⟨z₁, z₂, hz₂, hdist_xz₁, hfz₂⟩

/-- **Cellina's approximate continuous selection theorem on metric spaces**: if `A : M → Set E` is
upper semicontinuous with nonempty convex values in a real seminormed space `E`, then for every
`ε > 0` there exists a continuous map `f : M → E` such that for each `x : M` there are `z₁ : M` and
`z₂ ∈ A z₁` with `dist x z₁ < ε` and `‖f x - z₂‖ < ε`. -/
theorem exists_continuous_approx_selection_metric {M E : Type*} [MetricSpace M]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : M → Set E}
    (husc : IsUpperSemicontinuous A) (hne : ∀ x, (A x).Nonempty)
    (hconv : ∀ x, Convex ℝ (A x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → E, Continuous f ∧
      ∀ x : M, ∃ z₁ : M, ∃ z₂ ∈ A z₁, dist x z₁ < ε ∧ ‖f x - z₂‖ < ε := by
  obtain ⟨f, hf_cont, hf_approx⟩ := exists_continuous_approx_selection_closure_metric husc hne
    (fun x ↦ (hconv x).closure) hε
  refine ⟨f, hf_cont, fun x ↦ ?_⟩
  obtain ⟨z₁, w, hw_cl, hdist, hfw⟩ := hf_approx x
  obtain ⟨z₂, hz₂, hwz₂⟩ := Metric.mem_closure_iff.mp hw_cl (ε - ‖f x - w‖) (sub_pos.mpr hfw)
  refine ⟨z₁, z₂, hz₂, hdist, ?_⟩; rw [dist_eq_norm] at hwz₂
  calc
    ‖f x - z₂‖ = ‖(f x - w) + (w - z₂)‖ := by congr 1; abel
    _ ≤ ‖f x - w‖ + ‖w - z₂‖ := norm_add_le _ _
    _ < ‖f x - w‖ + (ε - ‖f x - w‖) := add_lt_add_right hwz₂ _
    _ = ε := add_sub_cancel _ _

/-- **Cellina's $\varepsilon$-selection theorem** for upper semicontinuous multivalued maps with
nonempty convex values between normed spaces (without requiring closed fibers). -/
theorem exists_isEpsSelection_of_convex {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂] {A : X₁ → Set X₂}
    (husc : IsUpperSemicontinuous A) (hne : ∀ x, (A x).Nonempty)
    (hconv : ∀ x, Convex ℝ (A x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X₁ → X₂, IsEpsSelection A ε f := by
  obtain ⟨f, hf_cont, hf_approx⟩ := exists_continuous_approx_selection_metric husc hne hconv hε
  refine ⟨f, isEpsSelection_iff.mpr ⟨hf_cont, fun x ↦ ?_⟩⟩
  obtain ⟨z₁, z₂, hz₂, h1, h2⟩ := hf_approx x
  exact ⟨z₁, z₂, hz₂, by simpa [dist_eq_norm] using h1, h2⟩

/-- **Cellina's $\varepsilon$-continuous selection theorem**: every upper semicontinuous multivalued
map `A : X₁ → Set X₂` with nonempty closed convex values admits an $\varepsilon$-selection for every
`ε > 0`. -/
theorem exists_isEpsSelection {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂] {A : X₁ → Set X₂}
    (husc : IsUpperSemicontinuous A) (hne : ∀ x, (A x).Nonempty)
    (hcl : ∀ x, IsClosed (A x)) (hconv : ∀ x, Convex ℝ (A x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X₁ → X₂, IsEpsSelection A ε f := by
  obtain ⟨f, hf_cont, hf_approx⟩ := exists_continuous_approx_selection_closure_metric husc hne
    (fun x ↦ (hconv x).closure) hε
  refine ⟨f, isEpsSelection_iff.mpr ⟨hf_cont, fun x ↦ ?_⟩⟩
  obtain ⟨z₁, z₂, hz₂, h1, h2⟩ := hf_approx x; rw [(hcl z₁).closure_eq] at hz₂
  exact ⟨z₁, z₂, hz₂, by simpa [dist_eq_norm] using h1, h2⟩

namespace BrowderTonFiltration
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : BrowderTonFiltration Y)

/-- **Hilbert-norm $\varepsilon$-selection on `F.subspace n`**: an upper semicontinuous map
`A : F.subspace n → Set (F.subspace n)` with nonempty convex values admits a continuous selection
`f : F.subspace n → F.subspace n` approximating the graph within `ε` in `F.hilbertNorm n`. -/
theorem exists_hilbertNorm_epsSelection (n : ℕ) {A : F.subspace n → Set (F.subspace n)}
    (husc : IsUpperSemicontinuous A) (hne : ∀ x, (A x).Nonempty)
    (hconv : ∀ x, Convex ℝ (A x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : F.subspace n → F.subspace n, Continuous f ∧
      ∀ x : F.subspace n, ∃ z₁ : F.subspace n, ∃ z₂ ∈ A z₁,
        F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f x - z₂) < ε := by
  let e := F.subspaceEquiv n
  let A' : F.hilbertSubspace n → Set (F.hilbertSubspace n) := fun h ↦ e.symm '' A (e h)
  obtain ⟨g, hg⟩ := exists_isEpsSelection_of_convex
    ((husc.comp e.continuous).image_of_continuous e.symm.continuous)
    (fun h ↦ (hne (e h)).image _)
    (fun h ↦ (hconv (e h)).linear_image e.symm.toLinearEquiv.toLinearMap) hε
  refine ⟨fun x ↦ e (g (e.symm x)), e.continuous.comp (hg.continuous.comp e.symm.continuous),
    fun x ↦ ?_⟩
  obtain ⟨w₁, w₂, ⟨z₂, hz₂, rfl⟩, h1, h2⟩ := hg.exists_approx (e.symm x)
  exact ⟨e w₁, z₂, hz₂, by rw [F.hilbertNorm_def, map_sub]; simpa [e] using h1,
    by rw [F.hilbertNorm_def, map_sub]; simpa [e] using h2⟩

/-- **Parametric Hilbert-norm $\varepsilon$-selection on `[0, 1] × F.subspace n`**: a jointly upper
semicontinuous homotopy `H : ℝ → F.subspace n → Set (F.subspace n)` on `Icc 0 1 × F.subspace n` with
nonempty convex values admits a jointly continuous `f : ℝ → F.subspace n → F.subspace n` (extended
outside `[0, 1]` via `Set.projIcc 0 1`) approximating the graph within `ε` in `|·|` and
`F.hilbertNorm n`. -/
theorem exists_hilbertNorm_homotopy_epsSelection (n : ℕ)
    {H : ℝ → F.subspace n → Set (F.subspace n)}
    (husc : IsUpperSemicontinuous (fun p : Set.Icc (0 : ℝ) 1 × F.subspace n ↦ H p.1.1 p.2))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : F.subspace n, (H t x).Nonempty)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : F.subspace n, Convex ℝ (H t x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → F.subspace n → F.subspace n, Continuous (Function.uncurry f) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : F.subspace n,
        ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ z₁ : F.subspace n, ∃ z₂ ∈ H s z₁,
          |t - s| < ε ∧ F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f t x - z₂) < ε := by
  let e := F.subspaceEquiv n
  have hmap_cont : Continuous (fun q : Set.Icc (0 : ℝ) 1 × F.hilbertSubspace n ↦ (q.1, e q.2)) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  obtain ⟨g, hg_cont, hg_approx⟩ := exists_continuous_approx_selection_metric
    ((husc.comp hmap_cont).image_of_continuous e.symm.continuous)
    (fun q ↦ (hne q.1.1 q.1.2 (e q.2)).image _)
    (fun q ↦ (hconv q.1.1 q.1.2 (e q.2)).linear_image e.symm.toLinearEquiv.toLinearMap) hε
  let f : ℝ → F.subspace n → F.subspace n :=
    fun t x ↦ e (g (Set.projIcc (0 : ℝ) 1 zero_le_one t, e.symm x))
  refine ⟨f, e.continuous.comp (hg_cont.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd))),
    fun t ht x ↦ ?_⟩
  obtain ⟨⟨s, w₁⟩, w₂, ⟨z₂, hz₂, rfl⟩, hdist, hgw₂⟩ := hg_approx (⟨t, ht⟩, e.symm x)
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
  exact ⟨s.1, s.2, e w₁, z₂, hz₂, by simpa [Subtype.dist_eq, Real.dist_eq] using hdist.1,
    by rw [F.hilbertNorm_def, map_sub]; simpa [e, dist_eq_norm] using hdist.2,
    by rw [F.hilbertNorm_def, map_sub]; simpa [f, hproj, e] using hgw₂⟩

end BrowderTonFiltration
end CellinaSelection

/-! ### Rockafellar's Baire local boundedness theorem and monotone lower bounds -/

section RockafellarLocalBoundedness

/-- Every locally bounded multivalued map sends compact sets to bounded sets. -/
theorem isBounded_setImage_of_isCompact {Y Z : Type*} [TopologicalSpace Y] [Bornology Z]
    {M : Y → Set Z} {K : Set Y} (hM : IsLocallyBoundedMap M) (hK : IsCompact K) :
    Bornology.IsBounded (setImage M K) := by
  have hloc (y : Y) : ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ Bornology.IsBounded (⋃ z ∈ O, M z) := by
    obtain ⟨U, hU, hbdd⟩ := isLocallyBoundedMap_iff.mp hM y
    obtain ⟨O, hOU, hOo, hyO⟩ := mem_nhds_iff.mp hU
    exact ⟨O, hOo, hyO, hbdd.subset (Set.biUnion_mono hOU fun _ _ ↦ Subset.rfl)⟩
  choose O hOo hyO hObdd using hloc
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hOo fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyO y⟩
  have hsub : setImage M K ⊆ ⋃ i ∈ s, ⋃ z ∈ O i, M z := fun w hw ↦ by
    obtain ⟨z, hzK, hwM⟩ := mem_setImage_iff.mp hw
    obtain ⟨i, his, hzOi⟩ := Set.mem_iUnion₂.mp (hs hzK)
    exact Set.mem_biUnion his (Set.mem_biUnion hzOi hwM)
  have hfin_bdd (t : Finset Y) : Bornology.IsBounded (⋃ i ∈ t, ⋃ z ∈ O i, M z) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t _ ih => rw [Finset.set_biUnion_insert]; exact (hObdd a).union ih
  exact (hfin_bdd s).subset hsub

private lemma opNorm_le_of_unit_ball_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : StrongDual ℝ Y) {B : ℝ} (hB : 0 ≤ B) (hunit : ∀ v : Y, ‖v‖ ≤ 1 → L v ≤ B) :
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

section BanachSource
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Rockafellar's Baire local boundedness theorem along $i : Y \toL[\mathbb{R}] X$**: if `Y` is a
real Banach space and `T : Y → Set (StrongDual ℝ X)` is monotone along `i` with nonempty fibers on
all of `Y`, then the dual pullback `y ↦ (·.comp i) '' T y` is locally bounded in `StrongDual ℝ Y`.
-/
theorem isLocallyBoundedMap_pullback_of_isMonotoneAlong {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hmono : IsMonotoneAlong i T) (hne : ∀ y, (T y).Nonempty) :
    IsLocallyBoundedMap (fun y : Y ↦ (fun xstar : StrongDual ℝ X ↦ xstar.comp i) '' T y) := by
  rw [isLocallyBoundedMap_iff]; intro y₀
  let S : Y → Set (StrongDual ℝ X) := fun u ↦ T (y₀ + u)
  let C : ℕ → Set Y := fun m ↦
    ⋂ z ∈ Metric.closedBall (0 : Y) 1, ⋂ zstar ∈ S z, {u : Y | zstar (i (u - z)) ≤ (m : ℝ)}
  have hC_closed (m : ℕ) : IsClosed (C m) :=
    isClosed_biInter fun z _ ↦ isClosed_biInter fun zstar _ ↦
      isClosed_le (zstar.continuous.comp (i.continuous.comp (continuous_id.sub continuous_const)))
        continuous_const
  have hC_conv (m : ℕ) : Convex ℝ (C m) := by
    refine convex_iInter fun z ↦ convex_iInter fun _ ↦ convex_iInter fun zstar ↦
      convex_iInter fun _ u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_
    change zstar (i (a • u₁ + b • u₂ - z)) ≤ (m : ℝ)
    have hlin : a • u₁ + b • u₂ - z = a • (u₁ - z) + b • (u₂ - z) := by
      calc
        a • u₁ + b • u₂ - z = a • u₁ + b • u₂ - (a + b) • z := by rw [hab, one_smul]
        _ = a • (u₁ - z) + b • (u₂ - z) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h₁ : zstar (i (u₁ - z)) ≤ (m : ℝ) := hu₁
    have h₂ : zstar (i (u₂ - z)) ≤ (m : ℝ) := hu₂
    nlinarith
  let D : ℕ → Set Y := fun m ↦ {u : Y | u ∈ C m ∧ -u ∈ C m}
  have hD_closed (m : ℕ) : IsClosed (D m) :=
    (hC_closed m).inter ((hC_closed m).preimage continuous_neg)
  have hD_conv (m : ℕ) : Convex ℝ (D m) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦
    ⟨hC_conv m hu₁.1 hu₂.1 ha hb hab, by
      rw [show -(a • u₁ + b • u₂) = a • (-u₁) + b • (-u₂) by rw [neg_add, smul_neg, smul_neg]]
      exact hC_conv m hu₁.2 hu₂.2 ha hb hab⟩
  have hpoint_bound (v : Y) : ∃ B : ℝ, ∀ z ∈ Metric.closedBall (0 : Y) 1, ∀ zstar ∈ S z,
      zstar (i (v - z)) ≤ B := by
    obtain ⟨vstar, hvstar⟩ := hne (y₀ + v)
    refine ⟨‖vstar.comp i‖ * (‖v‖ + 1), fun z hz zstar hzstar ↦ ?_⟩
    have hm := isMonotoneAlong_iff.mp hmono hvstar hzstar
    rw [show y₀ + v - (y₀ + z) = v - z by abel, sub_apply, sub_nonneg] at hm
    calc
      zstar (i (v - z)) ≤ vstar (i (v - z)) := hm
      _ ≤ |((vstar.comp i) (v - z))| := le_abs_self _
      _ = ‖(vstar.comp i) (v - z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖vstar.comp i‖ * ‖v - z‖ := (vstar.comp i).le_opNorm (v - z)
      _ ≤ ‖vstar.comp i‖ * (‖v‖ + 1) := by
          gcongr
          exact (norm_sub_le v z).trans (add_le_add_right (mem_closedBall_zero_iff.mp hz) ‖v‖)
  have hcover : (⋃ m : ℕ, D m) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨B₁, hB₁⟩ := hpoint_bound u; obtain ⟨B₂, hB₂⟩ := hpoint_bound (-u)
    obtain ⟨m, hm⟩ := exists_nat_ge (max B₁ B₂)
    exact ⟨m, Set.mem_iInter₂.mpr fun z hz ↦ Set.mem_iInter₂.mpr fun zstar hzstar ↦
        (hB₁ z hz zstar hzstar).trans ((le_max_left B₁ B₂).trans hm),
      Set.mem_iInter₂.mpr fun z hz ↦ Set.mem_iInter₂.mpr fun zstar hzstar ↦
        (hB₂ z hz zstar hzstar).trans ((le_max_right B₁ B₂).trans hm)⟩
  obtain ⟨m₀, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hD_closed hcover
  obtain ⟨r, hr_pos, hball_D⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₀)
  have hball_C {w : Y} (hw : ‖w‖ < r) : w ∈ C m₀ := by
    have hw₁ : u₀ + w ∈ D m₀ := hball_D (by simpa [dist_eq_norm] using hw)
    have hw₂_sub : u₀ - w ∈ D m₀ := hball_D (by simpa [dist_eq_norm, norm_neg] using hw)
    have hw₂ : -u₀ + w ∈ D m₀ :=
      ⟨(show -u₀ + w = -(u₀ - w) by abel) ▸ hw₂_sub.2,
        (show -(-u₀ + w) = u₀ - w by abel) ▸ hw₂_sub.1⟩
    have hmid := hD_conv m₀ hw₁ hw₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • (u₀ + w) + (1 / 2 : ℝ) • (-u₀ + w) = w := by
      have hsum : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (-u₀) = 0 := by rw [smul_neg, add_neg_cancel]
      have hw_eq : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w = w := by rw [← add_smul]; norm_num
      calc
        (1 / 2 : ℝ) • (u₀ + w) + (1 / 2 : ℝ) • (-u₀ + w)
          = ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (-u₀)) + ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w) := by
              rw [smul_add, smul_add]; abel
        _ = w := by rw [hsum, zero_add, hw_eq]
    rw [hcomb] at hmid; exact hmid.1
  let δ : ℝ := min (r / 3) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  refine ⟨Metric.ball y₀ δ, Metric.ball_mem_nhds y₀ hδ_pos,
    isBounded_iff_forall_norm_le.mpr ⟨3 * (m₀ : ℝ) / r, fun g hg ↦ ?_⟩⟩
  obtain ⟨y, hy_ball, xstar, hxstar, rfl⟩ := Set.mem_iUnion₂.mp hg
  let z : Y := y - y₀
  have hz_lt : ‖z‖ < δ := by simpa [z, dist_eq_norm] using Metric.mem_ball.mp hy_ball
  have hz_ball1 : z ∈ Metric.closedBall (0 : Y) 1 :=
    mem_closedBall_zero_iff.mpr (hz_lt.le.trans (min_le_right _ _))
  have hxstar_S : xstar ∈ S z := by simp [S, z, hxstar]
  refine opNorm_le_of_unit_ball_le (xstar.comp i) (by positivity) fun v hv ↦ ?_
  let u : Y := z + (r / 3) • v
  have hu_norm : ‖u‖ < r := by
    calc
      ‖u‖ ≤ ‖z‖ + ‖(r / 3) • v‖ := norm_add_le _ _
      _ = ‖z‖ + (r / 3) * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ < r / 3 + (r / 3) * 1 := add_lt_add_of_lt_of_le
          (hz_lt.trans_le (min_le_left _ _)) (mul_le_mul_of_nonneg_left hv (by positivity))
      _ < r := by linarith
  have hle : xstar (i (u - z)) ≤ (m₀ : ℝ) :=
    Set.mem_iInter₂.mp (Set.mem_iInter₂.mp (hball_C hu_norm) z hz_ball1) xstar hxstar_S
  rw [show u - z = (r / 3) • v from add_sub_cancel_left z _, map_smul, map_smul, smul_eq_mul,
    ← ContinuousLinearMap.comp_apply] at hle
  exact (le_div_iff₀ hr_pos).mpr (by linarith)

/-- **Eventual lower bound along weak-norm sequences**: if `Y` is a real Banach space, `T` is
monotone along `i` with nonempty fibers, `x n ⇀ z` weakly in `Y`, `xstar n ∈ T (x n)`, and
`ζ n → z` in norm in `Y`, then `liminf_{n → ∞} ⟨xstar n, i (x n - ζ n)⟩ ≥ 0` in guarded eventual
form `∀ δ > 0, ∀ᶠ n in atTop, -δ < xstar n (i (x n - ζ n))`. -/
theorem tendsto_monotone_approx_lower_bound {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hmono : IsMonotoneAlong i T) (hne : ∀ y, (T y).Nonempty)
    {x : ℕ → Y} {z : Y}
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (x n)) atTop (𝓝 (toWeakSpace ℝ Y z)))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ n, xstar n ∈ T (x n))
    {ζ : ℕ → Y} (hζ : Tendsto ζ atTop (𝓝 z)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, -δ < xstar n (i (x n - ζ n)) := by
  obtain ⟨U, hU, hUbdd⟩ :=
    isLocallyBoundedMap_iff.mp (isLocallyBoundedMap_pullback_of_isMonotoneAlong hmono hne) z
  obtain ⟨r₁, hr₁_pos, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcb_U : Metric.closedBall z r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hball_U
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hUbdd
  let M₀ : ℝ := max M₁ 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M₁ 0
  have hM₀_bound {u : Y} (hu : u ∈ Metric.closedBall z r₀) {ustar : StrongDual ℝ X}
      (hustar : ustar ∈ T u) : ‖ustar.comp i‖ ≤ M₀ :=
    (hM₁ (ustar.comp i) (Set.mem_biUnion (hcb_U hu) ⟨ustar, hustar, rfl⟩)).trans
      (le_max_left M₁ 0)
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp
    (Filter.Tendsto.isBounded_range_of_toWeakSpace hx_weak)
  let R : ℝ := max R₁ 0 + ‖z‖
  have hx_sub_bound (n : ℕ) : ‖x n - z‖ ≤ R :=
    (norm_sub_le (x n) z).trans (add_le_add_left
      ((hR₁ (x n) (mem_range_self n)).trans (le_max_left R₁ 0)) ‖z‖)
  have hdual_bound (n : ℕ) :
      ‖(xstar n).comp i‖ ≤ (xstar n (i (x n - z)) + M₀ * (R + r₀)) / r₀ := by
    have hunit (w : Y) (hw : ‖w‖ ≤ 1) :
        ((xstar n).comp i) w ≤ (xstar n (i (x n - z)) + M₀ * (R + r₀)) / r₀ := by
      let u : Y := z + r₀ • w
      have hu_cb : u ∈ Metric.closedBall z r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr₀_pos.le]
        exact mul_le_of_le_one_right hr₀_pos.le hw
      obtain ⟨ustar, hustar⟩ := hne u
      have hm := isMonotoneAlong_iff.mp hmono (hxstar n) hustar
      have hexpand : (xstar n - ustar) (i (x n - u)) =
          xstar n (i (x n - z)) - r₀ * ((xstar n).comp i) w - (ustar.comp i) (x n - u) := by
        have hsub : x n - u = (x n - z) - r₀ • w := by simp [u, sub_add_eq_sub_sub]
        simp only [hsub, sub_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul, smul_eq_mul]
        ring
      have hustar_le : -(ustar.comp i) (x n - u) ≤ M₀ * (R + r₀) := by
        calc
          -(ustar.comp i) (x n - u) ≤ |((ustar.comp i) (x n - u))| := neg_le_abs _
          _ = ‖(ustar.comp i) (x n - u)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ustar.comp i‖ * ‖x n - u‖ := (ustar.comp i).le_opNorm _
          _ ≤ M₀ * (R + r₀) := by
              refine mul_le_mul (hM₀_bound hu_cb hustar) ?_ (norm_nonneg _) hM₀_nonneg
              rw [show x n - u = (x n - z) - r₀ • w by simp [u, sub_add_eq_sub_sub]]
              calc
                ‖(x n - z) - r₀ • w‖ ≤ ‖x n - z‖ + ‖r₀ • w‖ := norm_sub_le _ _
                _ = ‖x n - z‖ + r₀ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
                _ ≤ R + r₀ := add_le_add (hx_sub_bound n) (mul_le_of_le_one_right hr₀_pos.le hw)
      exact (le_div_iff₀ hr₀_pos).mpr (by linarith)
    exact opNorm_le_of_unit_ball_le ((xstar n).comp i) (by simpa using hunit 0 (by simp)) hunit
  obtain ⟨zstar, hzstar⟩ := hne z
  have hz_tend : Tendsto (fun n ↦ (zstar.comp i) (x n - z)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak (zstar.comp i)).sub_const
        ((zstar.comp i) z)
  have hζ_sub : Tendsto (fun n ↦ ‖z - ζ n‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hζ
  intro δ hδ
  have hR_nonneg : 0 ≤ R := add_nonneg (le_max_right R₁ 0) (norm_nonneg z)
  have hε₁ : 0 < r₀ * (δ / 2) / (M₀ * (R + r₀) + 1) := by positivity
  have h1 := hζ_sub.eventually (Iio_mem_nhds (lt_min hr₀_pos hε₁))
  have h2 : ∀ᶠ n in atTop, |(zstar.comp i) (x n - z)| < δ / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hz_tend (δ / 2) (half_pos hδ)
  filter_upwards [h1, h2] with n hn1 hn2
  have hlt_r₀ : ‖z - ζ n‖ < r₀ := hn1.trans_le (min_le_left _ _)
  have hlt_err : ‖z - ζ n‖ < r₀ * (δ / 2) / (M₀ * (R + r₀) + 1) := hn1.trans_le (min_le_right _ _)
  have herr_prod : (‖z - ζ n‖ / r₀) * (M₀ * (R + r₀)) < δ / 2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < M₀ * (R + r₀) + 1)).mp hlt_err
    have hdiv := (div_lt_iff₀ hr₀_pos).mpr (by linarith [norm_nonneg (z - ζ n)] :
      ‖z - ζ n‖ * (M₀ * (R + r₀)) < (δ / 2) * r₀)
    linarith [show (‖z - ζ n‖ / r₀) * (M₀ * (R + r₀)) =
      ‖z - ζ n‖ * (M₀ * (R + r₀)) / r₀ by ring]
  have hm_z : (zstar.comp i) (x n - z) ≤ xstar n (i (x n - z)) := by
    have hm := isMonotoneAlong_iff.mp hmono (hxstar n) hzstar
    rwa [sub_apply, sub_nonneg] at hm
  have hsplit : xstar n (i (x n - ζ n)) = xstar n (i (x n - z)) + ((xstar n).comp i) (z - ζ n) := by
    rw [show x n - ζ n = (x n - z) + (z - ζ n) by abel, map_add, map_add,
      ContinuousLinearMap.comp_apply]
  have hrem_ge : -‖(xstar n).comp i‖ * ‖z - ζ n‖ ≤ ((xstar n).comp i) (z - ζ n) := by
    have habs : |((xstar n).comp i) (z - ζ n)| ≤ ‖(xstar n).comp i‖ * ‖z - ζ n‖ := by
      rw [← Real.norm_eq_abs]; exact ((xstar n).comp i).le_opNorm (z - ζ n)
    linarith [(abs_le.mp habs).1]
  have hnorm_le : ‖(xstar n).comp i‖ * ‖z - ζ n‖ ≤
      (‖z - ζ n‖ / r₀) * xstar n (i (x n - z)) + (‖z - ζ n‖ / r₀) * (M₀ * (R + r₀)) := by
    have hdb := mul_le_mul_of_nonneg_right (hdual_bound n) (norm_nonneg (z - ζ n))
    linarith [show (xstar n (i (x n - z)) + M₀ * (R + r₀)) / r₀ * ‖z - ζ n‖ =
      (‖z - ζ n‖ / r₀) * xstar n (i (x n - z)) + (‖z - ζ n‖ / r₀) * (M₀ * (R + r₀)) by ring]
  have hcoef_nonneg : 0 ≤ 1 - ‖z - ζ n‖ / r₀ :=
    sub_nonneg.mpr ((div_le_one hr₀_pos).mpr hlt_r₀.le)
  have hcoef_le_one : 1 - ‖z - ζ n‖ / r₀ ≤ 1 :=
    sub_le_self 1 (div_nonneg (norm_nonneg _) hr₀_pos.le)
  have hmain_term : -(δ / 2) < (1 - ‖z - ζ n‖ / r₀) * xstar n (i (x n - z)) := by
    have hlow2 := mul_le_mul_of_nonneg_left ((neg_abs_le _).trans hm_z) hcoef_nonneg
    have hlow3 : -|(zstar.comp i) (x n - z)| ≤
        (1 - ‖z - ζ n‖ / r₀) * -|(zstar.comp i) (x n - z)| := by
      nlinarith [abs_nonneg ((zstar.comp i) (x n - z))]
    linarith
  linarith

end BanachSource

/-- **Rockafellar's local boundedness theorem on Banach spaces**: every monotone operator
`T : X → Set (StrongDual ℝ X)` with full effective domain on a real Banach space `X` is locally
bounded. -/
theorem isLocallyBoundedMap_of_isMonotoneOnSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : X → Set (StrongDual ℝ X)}
    (hmono : IsMonotoneOnSpace T) (hne : ∀ x, (T x).Nonempty) :
    IsLocallyBoundedMap T := by
  rw [isMonotoneOnSpace_def] at hmono
  have h := isLocallyBoundedMap_pullback_of_isMonotoneAlong hmono hne
  rwa [show (fun x : X ↦
    (fun xstar : StrongDual ℝ X ↦ xstar.comp (ContinuousLinearMap.id ℝ X)) '' T x) = T by
      ext x f; simp] at h

/-- Every full-domain maximal monotone operator on a real Banach space `X` is locally bounded. -/
theorem isLocallyBoundedMap_of_isMaximalMonotoneOnSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) : IsLocallyBoundedMap T := by
  rw [isMaximalMonotoneOnSpace_iff, isMaximalMonotoneGraphOnSpace_iff] at hT
  exact isLocallyBoundedMap_of_isMonotoneOnSpace hT.1.1 hT.2

end RockafellarLocalBoundedness

/-! ### Maximal monotone fiber geometry, sequential graph closure, and demicontinuity -/

section MaximalMonotoneProperties

section GeneralSpaces
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pointwise variational characterization of membership in `T y₀` for a graph maximal monotone
operator along `i`. -/
theorem mem_of_isMaximalMonotoneGraphAlong_iff {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneGraphAlong i T) {y₀ : Y} {x₀ : StrongDual ℝ X} :
    x₀ ∈ T y₀ ↔ ∀ y : Y, ∀ x ∈ T y, 0 ≤ (x - x₀) (i (y - y₀)) := by
  rw [isMaximalMonotoneGraphAlong_iff] at hT
  exact ⟨fun hx₀ y x hx ↦ isMonotoneAlong_iff.mp hT.1 hx hx₀, fun h ↦ hT.2 h⟩

/-- Weak*-closedness in `WeakDual ℝ X` of every fiber `T y₀` of a graph maximal monotone operator
along `i`. -/
theorem isClosed_weakDual_of_isMaximalMonotoneGraphAlong {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneGraphAlong i T) (y₀ : Y) :
    IsClosed {w : WeakDual ℝ X | WeakDual.toStrongDual w ∈ T y₀} := by
  have heq : {w : WeakDual ℝ X | WeakDual.toStrongDual w ∈ T y₀} =
      ⋂ y : Y, ⋂ x ∈ T y, {w : WeakDual ℝ X | 0 ≤ x (i (y - y₀)) - w (i (y - y₀))} := by
    ext w; rw [Set.mem_ofPred_eq, mem_of_isMaximalMonotoneGraphAlong_iff hT]; simp [sub_apply]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_biInter fun x _ ↦
    isClosed_le continuous_const (continuous_const.sub (WeakDual.eval_continuous (i (y - y₀))))

/-- Norm-closedness of every fiber `T y₀` of a graph maximal monotone operator along `i`. -/
theorem isClosed_apply_of_isMaximalMonotoneGraphAlong {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneGraphAlong i T) (y₀ : Y) :
    IsClosed (T y₀) := by
  have heq : T y₀ =
      ⋂ y : Y, ⋂ x ∈ T y, {x₀ : StrongDual ℝ X | 0 ≤ x (i (y - y₀)) - x₀ (i (y - y₀))} := by
    ext x₀; rw [mem_of_isMaximalMonotoneGraphAlong_iff hT]; simp [sub_apply]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_biInter fun x _ ↦ isClosed_le continuous_const
    (continuous_const.sub (ContinuousLinearMap.apply ℝ ℝ (i (y - y₀))).continuous)

/-- Convexity of every fiber `T y₀` of a graph maximal monotone operator along `i`. -/
theorem convex_apply_of_isMaximalMonotoneGraphAlong {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneGraphAlong i T) (y₀ : Y) :
    Convex ℝ (T y₀) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_of_isMaximalMonotoneGraphAlong_iff hT] at hx₁ hx₂ ⊢
  intro y x hx
  have hcomb : (x - (a • x₁ + b • x₂)) (i (y - y₀)) =
      a * ((x - x₁) (i (y - y₀))) + b * ((x - x₂) (i (y - y₀))) := by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    calc
      x (i (y - y₀)) - (a * x₁ (i (y - y₀)) + b * x₂ (i (y - y₀)))
        = (a + b) * x (i (y - y₀)) - (a * x₁ (i (y - y₀)) + b * x₂ (i (y - y₀))) := by
            rw [hab, one_mul]
      _ = a * (x (i (y - y₀)) - x₁ (i (y - y₀))) + b * (x (i (y - y₀)) - x₂ (i (y - y₀))) := by
            ring
  rw [hcomb]; exact add_nonneg (mul_nonneg ha (hx₁ y x hx)) (mul_nonneg hb (hx₂ y x hx))

/-- Norm-closedness of fibers for graph maximal monotone operators on `X`. -/
theorem isClosed_apply_of_isMaximalMonotoneGraphOnSpace {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneGraphOnSpace T) (x₀ : X) : IsClosed (T x₀) := by
  rw [isMaximalMonotoneGraphOnSpace_def] at hT
  exact isClosed_apply_of_isMaximalMonotoneGraphAlong hT x₀

/-- Convexity of fibers for graph maximal monotone operators on `X`. -/
theorem convex_apply_of_isMaximalMonotoneGraphOnSpace {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneGraphOnSpace T) (x₀ : X) : Convex ℝ (T x₀) := by
  rw [isMaximalMonotoneGraphOnSpace_def] at hT
  exact convex_apply_of_isMaximalMonotoneGraphAlong hT x₀

private lemma tendsto_toWeakDual_of_tendsto_toWeakSpace {α : Type*} {l : Filter α}
    {u : α → StrongDual ℝ X} {f : StrongDual ℝ X}
    (h : Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (u m)) l
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f))) :
    Tendsto (fun m ↦ StrongDual.toWeakDual (u m)) l (𝓝 (StrongDual.toWeakDual f)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h
      (NormedSpace.inclusionInDoubleDual ℝ X x)

/-- On a reflexive normed space `X`, weak convergence in `StrongDual ℝ X` is equivalent to weak*
convergence in `WeakDual ℝ X`. -/
theorem tendsto_toWeakSpace_strongDual_iff_toWeakDual {α : Type*} {l : Filter α}
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {u : α → StrongDual ℝ X} {f : StrongDual ℝ X} :
    Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (u m)) l
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) ↔
      Tendsto (fun m ↦ StrongDual.toWeakDual (u m)) l (𝓝 (StrongDual.toWeakDual f)) := by
  refine ⟨tendsto_toWeakDual_of_tendsto_toWeakSpace, fun h ↦ ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro Φ
  obtain ⟨x, rfl⟩ := hrefl Φ
  exact tendsto_iff_forall_eval_tendsto_topDualPairing.mp h x

/-- **Maximal monotonicity of demicontinuous single-valued monotone operators**: if `i` has dense
range in `X` and `A : Y → StrongDual ℝ X` is norm-to-weak* continuous and monotone along `i`, then
`y ↦ {A y}` is maximal monotone along `i`. -/
theorem isMaximalMonotoneAlong_singleton_of_demicontinuous {i : Y →L[ℝ] X} (hi : DenseRange i)
    {A : Y → StrongDual ℝ X} (hdemi : Continuous (fun y ↦ StrongDual.toWeakDual (A y)))
    (hmono : IsMonotoneAlong i (fun y ↦ {A y})) :
    IsMaximalMonotoneAlong i (fun y ↦ {A y}) := by
  rw [isMaximalMonotoneAlong_iff, isMaximalMonotoneGraphAlong_iff]
  refine ⟨⟨hmono, fun y₀ x₀ hx₀ ↦ ?_⟩, fun y ↦ Set.singleton_nonempty (A y)⟩
  have hnonneg (v : Y) : 0 ≤ (A y₀ - x₀) (i v) := by
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_zero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    let yseq : ℕ → Y := fun k ↦ y₀ + t k • v
    have hyseq : Tendsto yseq atTop (𝓝 y₀) := by
      simpa [yseq] using tendsto_const_nhds.add (ht_zero.smul_const v)
    have heval : Tendsto (fun k ↦ (A (yseq k) - x₀) (i v)) atTop (𝓝 ((A y₀ - x₀) (i v))) := by
      have hw : Tendsto (fun k ↦ A (yseq k) (i v)) atTop (𝓝 (A y₀ (i v))) :=
        ((WeakDual.eval_continuous (i v)).tendsto (StrongDual.toWeakDual (A y₀))).comp
          ((hdemi.tendsto y₀).comp hyseq)
      simpa only [sub_apply] using hw.sub_const (x₀ (i v))
    refine ge_of_tendsto' heval fun k ↦ ?_
    have hk := hx₀ (y := yseq k) (x := A (yseq k)) rfl
    rw [show yseq k - y₀ = t k • v from add_sub_cancel_left y₀ _, map_smul, map_smul,
      smul_eq_mul] at hk
    exact nonneg_of_mul_nonneg_right hk (by positivity : 0 < t k)
  have hzero_range : Set.EqOn (A y₀ - x₀) 0 (Set.range i) := by
    rintro _ ⟨v, rfl⟩
    have h1 := hnonneg v; have h2 := hnonneg (-v)
    rw [map_neg, map_neg] at h2; change (A y₀ - x₀) (i v) = 0; linarith
  have heq_zero : A y₀ - x₀ = 0 := DFunLike.coe_injective
    (Continuous.ext_on hi (A y₀ - x₀).continuous continuous_const hzero_range)
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp heq_zero).symm

/-- Maximal monotonicity along `i` of the composed duality mapping `y ↦ {J (i y)}` on a smooth
normed space `X` when `DenseRange i`. -/
theorem isMaximalMonotoneAlong_dualityMap_comp [NormedSpace.IsSmoothNorm X] {i : Y →L[ℝ] X}
    (hi : DenseRange i) :
    IsMaximalMonotoneAlong i (fun y : Y ↦ {NormedSpace.dualityMap ℝ (i y)}) := by
  have hJ : Continuous (fun x : X ↦ StrongDual.toWeakDual (NormedSpace.dualityMap ℝ x)) := by
    simpa only [NormedSpace.dualityMapP_two] using
      NormedSpace.continuous_toWeakDual_dualityMapP (E := X) one_lt_two
  refine isMaximalMonotoneAlong_singleton_of_demicontinuous hi (hJ.comp i.continuous) ?_
  rw [isMonotoneAlong_iff]; intro y₁ x₁ hx₁ y₂ x₂ hx₂
  rw [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hx₂, map_sub]
  exact isMonotoneOnSpace_iff.mp isMonotoneOnSpace_dualitySet
    (NormedSpace.dualityMap_mem_dualitySet ℝ (i y₁))
    (NormedSpace.dualityMap_mem_dualitySet ℝ (i y₂))

/-- Maximal monotonicity of the single-valued duality mapping `x ↦ {J x}` on any smooth real normed
space `X`. -/
theorem isMaximalMonotoneOnSpace_dualityMap [NormedSpace.IsSmoothNorm X] :
    IsMaximalMonotoneOnSpace (fun x : X ↦ {NormedSpace.dualityMap ℝ x}) := by
  rw [isMaximalMonotoneOnSpace_def]; exact isMaximalMonotoneAlong_dualityMap_comp denseRange_id

end GeneralSpaces

section SequentialClosure
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Norm-to-weak* sequential graph closure**: if `Y` is a real Banach space, `T` is maximal
monotone along `i`, `y m → y₀` in norm in `Y`, `xstar m ∈ T (y m)`, and `xstar m → f` weak* in
`WeakDual ℝ X`, then `f ∈ T y₀`. -/
theorem mem_of_tendsto_norm_of_tendsto_weakDual {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ m, xstar m ∈ T (y m))
    {f : StrongDual ℝ X}
    (hf : Tendsto (fun m ↦ StrongDual.toWeakDual (xstar m)) atTop
      (𝓝 (StrongDual.toWeakDual f))) :
    f ∈ T y₀ := by
  have hTdef := isMaximalMonotoneAlong_iff.mp hT
  rw [mem_of_isMaximalMonotoneGraphAlong_iff hTdef.1]; intro u ustar hustar
  obtain ⟨C, _, hC⟩ := (isLocallyBoundedMap_pullback_of_isMonotoneAlong
    hT.isMonotoneAlong hTdef.2).exists_norm_le_of_tendsto hy
  have hrem : Tendsto (fun m ↦ ((xstar m).comp i) (y₀ - y m)) atTop (𝓝 0) := by
    have hnorm_zero : Tendsto (fun m ↦ C * ‖y₀ - y m‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm, norm_sub_rev, mul_zero] using
        (tendsto_iff_dist_tendsto_zero.mp hy).const_mul C
    refine squeeze_zero_norm' ?_ hnorm_zero
    filter_upwards [hC] with m hm
    exact (((xstar m).comp i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hm _ ⟨xstar m, hxstar m, rfl⟩) (norm_nonneg _))
  have h1 : Tendsto (fun m ↦ ustar (i (u - y m))) atTop (𝓝 (ustar (i (u - y₀)))) :=
    (ustar.continuous.comp (i.continuous.comp (continuous_const.sub continuous_id))).tendsto y₀
      |>.comp hy
  have h2 : Tendsto (fun m ↦ xstar m (i (u - y₀))) atTop (𝓝 (f (i (u - y₀)))) :=
    ((WeakDual.eval_continuous (i (u - y₀))).tendsto (StrongDual.toWeakDual f)).comp hf
  have hcomb : Tendsto (fun m ↦ (ustar - xstar m) (i (u - y m))) atTop
      (𝓝 ((ustar - f) (i (u - y₀)))) := by
    have hlim := (h1.sub h2).sub hrem; simp only [sub_zero] at hlim
    refine hlim.congr fun m ↦ ?_
    rw [show u - y m = (u - y₀) + (y₀ - y m) by abel, map_add, sub_apply, map_add, map_add,
      ContinuousLinearMap.comp_apply]
    ring
  exact ge_of_tendsto' hcomb fun m ↦ isMonotoneAlong_iff.mp hT.isMonotoneAlong hustar (hxstar m)

/-- **Norm-to-weak sequential graph closure**: if `Y` is a real Banach space, `T` is maximal
monotone along `i`, `y m → y₀` in norm in `Y`, `xstar m ∈ T (y m)`, and `xstar m ⇀ f` weakly in
`StrongDual ℝ X`, then `f ∈ T y₀`. -/
theorem mem_of_tendsto_norm_of_tendsto_weak {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ m, xstar m ∈ T (y m))
    {f : StrongDual ℝ X}
    (hf : Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f))) :
    f ∈ T y₀ :=
  mem_of_tendsto_norm_of_tendsto_weakDual hT hy hxstar
    (tendsto_toWeakDual_of_tendsto_toWeakSpace hf)

end SequentialClosure

private lemma exists_subseq_tendsto_weak_strongDual_of_eventually_norm_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {xstar : ℕ → StrongDual ℝ X} {C : ℝ} (hC : ∀ᶠ m in atTop, ‖xstar m‖ ≤ C) :
    ∃ (f : StrongDual ℝ X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  have hrefl_dual := TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual (0 : StrongDual ℝ X) C)
  obtain ⟨_, ⟨f, _, rfl⟩, ψ, hψ, hlim⟩ := hseq fun m ↦
    ⟨xstar (m + N), mem_closedBall_zero_iff.mpr (hN (m + N) (Nat.le_add_left N m)), rfl⟩
  exact ⟨f, fun k ↦ ψ k + N, fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N, hlim⟩

section SequentialExtraction
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Norm-to-weak sequential extraction (reflexive form)**: if `X` is reflexive, `Y` is a Banach
space, `T` is maximal monotone along `i` and locally bounded in `StrongDual ℝ X`, `y m → y₀` in
norm, and `xstar m ∈ T (y m)`, then some subsequence `xstar (φ k)` converges weakly in
`StrongDual ℝ X` to an element `f ∈ T y₀`. -/
theorem exists_subseq_tendsto_weak_mem_of_surjective_doubleDual
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ m, xstar m ∈ T (y m)) :
    ∃ f ∈ T y₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) := by
  obtain ⟨C, _, hC⟩ := hbdd.exists_norm_le_of_tendsto hy
  have hnorm : ∀ᶠ m in atTop, ‖xstar m‖ ≤ C := by
    filter_upwards [hC] with m hm using hm (xstar m) (hxstar m)
  obtain ⟨f, φ, hφ, hlim⟩ := exists_subseq_tendsto_weak_strongDual_of_eventually_norm_le hrefl hnorm
  exact ⟨f, mem_of_tendsto_norm_of_tendsto_weak hT (hy.comp hφ.tendsto_atTop)
    (fun k ↦ hxstar (φ k)) hlim, φ, hφ, hlim⟩

/-- **Norm-to-weak sequential extraction on uniformly convex target spaces**: if `X` is a uniformly
convex Banach space, `Y` is a Banach space, `T` is maximal monotone along `i` and locally bounded,
`y m → y₀`, and `xstar m ∈ T (y m)`, then `xstar` admits a weakly convergent subsequence with limit
in `T y₀`. -/
theorem exists_subseq_tendsto_weak_mem [CompleteSpace X] [UniformConvexSpace X]
    {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ m, xstar m ∈ T (y m)) :
    ∃ f ∈ T y₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) :=
  exists_subseq_tendsto_weak_mem_of_surjective_doubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hT hbdd hy hxstar

end SequentialExtraction

/-- **Unconditional norm-to-weak sequential extraction on `X`**: on a uniformly convex Banach space
`X`, every full-domain maximal monotone operator `T : X → Set (StrongDual ℝ X)` is automatically
locally bounded, so for `x m → x₀` and `xstar m ∈ T (x m)` some subsequence converges weakly to an
element of `T x₀`. -/
theorem exists_subseq_tendsto_weak_mem_onSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀))
    {xstar : ℕ → StrongDual ℝ X} (hxstar : ∀ m, xstar m ∈ T (x m)) :
    ∃ f ∈ T x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) := by
  have hbdd := isLocallyBoundedMap_of_isMaximalMonotoneOnSpace hT
  rw [isMaximalMonotoneOnSpace_def] at hT
  exact exists_subseq_tendsto_weak_mem hT hbdd hx hxstar

end MaximalMonotoneProperties

/-! ### Browder–Ton Hilbert filtration existence theorem -/

section BrowderTonExistence

/-- **Browder–Ton filtration existence theorem**: every separable real Banach space `Y` admits a
`BrowderTonFiltration Y` (a real Hilbert space `H : Type u`, an injective compact continuous linear
embedding `H →L[ℝ] Y` with dense range, and nested finite-dimensional subspaces growing in dimension
by at most `1` per step with dense union in `H`). -/
theorem nonempty_browderTonFiltration (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] :
    Nonempty (BrowderTonFiltration Y) := by
  let L2 : Type u := lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2
  have : TopologicalSpace.SeparableSpace L2 := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  let B : Set Y := Metric.closedBall (0 : Y) 1
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq B
  let v : ℕ → Y := fun k ↦ (u k).1
  have hv_norm (k : ℕ) : ‖v k‖ ≤ 1 := mem_closedBall_zero_iff.mp (u k).2
  let ψ : ℕ → (L2 →L[ℝ] Y) := fun k ↦
    (lp.evalCLM ℝ (fun _ : ULift.{u} ℕ ↦ ℝ) 2 (ULift.up k)).smulRight (v k)
  have hψ_norm (k : ℕ) : ‖ψ k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖x (ULift.up k) • v k‖ ≤ 1 * ‖x‖; rw [norm_smul, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv_norm k)).trans
      (lp.norm_apply_le_norm (by simp) x (ULift.up k))
  have hψ_compact (k : ℕ) : IsCompactOperator (ψ k) := by
    change IsCompactOperator (((ContinuousLinearMap.id ℝ ℝ).smulRight (v k)) ∘
      (lp.evalCLM ℝ (fun _ : ULift.{u} ℕ ↦ ℝ) 2 (ULift.up k)))
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (lp.evalCLM ℝ (fun _ : ULift.{u} ℕ ↦ ℝ) 2 (ULift.up k))).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (v k))
  let term : ℕ → (L2 →L[ℝ] Y) := fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • ψ k
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded ((summable_geometric_two).mul_right (2 : ℝ)⁻¹) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ, one_div]
    exact mul_le_of_le_one_right (by positivity) (hψ_norm k)
  let Φ : L2 →L[ℝ] Y := ∑' k : ℕ, term k
  have hΦ_compact : IsCompactOperator Φ :=
    isCompactOperator_of_tendsto hterm_summable.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦
        (compactOperator (RingHom.id ℝ) L2 Y).sum_mem fun k _ ↦ (hψ_compact k).smul _)
  have hΦ_single (m : ℕ) : Φ (lp.single 2 (ULift.up m) ((2 : ℝ) ^ (m + 1))) = v m := by
    let e_m : L2 := lp.single 2 (ULift.up m) ((2 : ℝ) ^ (m + 1))
    have happly := (ContinuousLinearMap.apply ℝ Y e_m).map_tsum hterm_summable
    change (ContinuousLinearMap.apply ℝ Y e_m) Φ = v m
    rw [happly, tsum_eq_single m]
    · change ((2 : ℝ)⁻¹ ^ (m + 1)) • ((e_m (ULift.up m)) • v m) = v m
      have hm_val : e_m (ULift.up m) = (2 : ℝ) ^ (m + 1) :=
        lp.single_apply_self (E := fun _ : ULift.{u} ℕ ↦ ℝ) 2 (ULift.up m) ((2 : ℝ) ^ (m + 1))
      rw [hm_val, smul_smul, inv_pow,
        inv_mul_cancel₀ (by positivity : ((2 : ℝ) ^ (m + 1)) ≠ 0), one_smul]
    · intro k hkm
      have hne : ULift.up m ≠ ULift.up k := fun h ↦ hkm (ULift.up_injective h).symm
      change ((2 : ℝ)⁻¹ ^ (k + 1)) • ((e_m (ULift.up k)) • v k) = 0
      have hk_val : e_m (ULift.up k) = 0 :=
        lp.single_apply_ne (E := fun _ : ULift.{u} ℕ ↦ ℝ) 2 (ULift.up m) ((2 : ℝ) ^ (m + 1))
          hne.symm
      rw [hk_val, zero_smul, smul_zero]
  have hΦ_dense : DenseRange Φ := by
    rw [Metric.denseRange_iff]; intro y ε hε
    let R : ℝ := ‖y‖ + 1
    have hR_pos : 0 < R := by positivity
    have hyB : R⁻¹ • y ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      exact (inv_mul_le_iff₀ hR_pos).mpr (by simp [R])
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hu_dense ⟨R⁻¹ • y, hyB⟩ (ε / R) (div_pos hε hR_pos)
    refine ⟨R • lp.single 2 (ULift.up m) ((2 : ℝ) ^ (m + 1)), ?_⟩
    rw [map_smul, hΦ_single m, dist_eq_norm,
      show y - R • v m = R • (R⁻¹ • y - v m) by rw [smul_sub, smul_inv_smul₀ hR_pos.ne'],
      norm_smul, Real.norm_of_nonneg hR_pos.le, mul_comm R]
    exact (lt_div_iff₀ hR_pos).mp (by simpa [Subtype.dist_eq, dist_eq_norm] using hm)
  let K : Submodule ℝ L2 := LinearMap.ker Φ.toLinearMap
  have : CompleteSpace K := (isClosed_singleton.preimage Φ.continuous).completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let Hsub : Submodule ℝ L2 := Kᗮ
  have : CompleteSpace Hsub := (Submodule.isClosed_orthogonal K).completeSpace_coe
  let embed : Hsub →L[ℝ] Y := Φ.comp Hsub.subtypeL
  have hinj : Function.Injective embed := fun h₁ h₂ heq ↦ by
    have hsub_zero : Φ ((h₁ - h₂ : Hsub) : L2) = 0 := by
      simpa [embed, map_sub, sub_eq_zero] using heq
    have hbot : ((h₁ - h₂ : Hsub) : L2) ∈ K ⊓ Kᗮ := ⟨hsub_zero, (h₁ - h₂).2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp (Subtype.ext hbot)
  have hdense : DenseRange embed := by
    have hrange : Set.range embed = Set.range Φ := by
      ext y; refine ⟨fun ⟨h, hh⟩ ↦ ⟨h.1, hh⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      have hpK : Φ (K.starProjection x) = 0 := K.starProjection_apply_mem x
      refine ⟨⟨x - K.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
      change Φ (x - K.starProjection x) = y; rw [map_sub, hpK, sub_zero, hx]
    rw [DenseRange, hrange]; exact hΦ_dense
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Hsub
  let Hn : ℕ → Submodule ℝ Hsub := fun n ↦ Submodule.span ℝ (d '' (Finset.range n : Set ℕ))
  exact ⟨{
    H := Hsub, embed := embed, injective_embed := hinj
    compact_embed := hΦ_compact.comp_clm Hsub.subtypeL, denseRange_embed := hdense
    hilbertSubspace := Hn, hilbertSubspace_zero := by simp [Hn]
    finiteDimensional_hilbertSubspace := fun n ↦
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range n)).image d)
    monotone_hilbertSubspace := fun n ↦ Submodule.span_mono
      (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ n))))
    finrank_succ_le := fun n ↦ by
      let S₂ : Submodule ℝ Hsub := Submodule.span ℝ {d n}
      have heq : Hn (n + 1) = Hn n ⊔ S₂ := by
        simp only [Hn, S₂, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq,
          ← Submodule.span_union, Set.union_singleton]
      have : FiniteDimensional ℝ (Hn n) :=
        FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range n)).image d)
      have : FiniteDimensional ℝ S₂ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Hn n) S₂
      have hle₁ : Module.finrank ℝ S₂ ≤ 1 := by
        simpa [S₂] using finrank_span_le_card ({d n} : Set Hsub)
      rw [heq]; omega
    dense_hilbertSubspace := fun h ε hε ↦ by
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd h ε hε
      exact ⟨k + 1, d k, Submodule.subset_span ⟨k, Finset.mem_coe.mpr
        (Finset.mem_range.mpr (Nat.lt_succ_self k)), rfl⟩, dist_eq_norm h (d k) ▸ hk⟩ }⟩

/-- Chosen Browder–Ton Hilbert filtration on any separable real Banach space `Y`. -/
noncomputable def browderTonFiltration (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] : BrowderTonFiltration Y :=
  (nonempty_browderTonFiltration Y).some

/-- Every element `y` of a separable real Banach space `Y` is the norm limit of a sequence
`y_seq n ∈ (browderTonFiltration Y).subspace n`. -/
theorem exists_seq_mem_browderTonFiltration_subspace_tendsto {Y : Type u} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] (y : Y) :
    ∃ y_seq : ℕ → Y, (∀ n, y_seq n ∈ (browderTonFiltration Y).subspace n) ∧
      Tendsto y_seq atTop (𝓝 y) :=
  (browderTonFiltration Y).exists_seq_mem_subspace_tendsto y

end BrowderTonExistence

/-! ### Compactness, closedness, convexity, and upper semicontinuity of $T_n$ -/

namespace BrowderTonFiltration

section GeneralParametric
variable {P : Type*} [PseudoMetricSpace P]
  {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : BrowderTonFiltration Y)

/-- General compactness criterion for finite-rank dual projections `p ↦ F.approxDual i n '' M p` of
locally bounded, norm-to-weak sequentially closed multivalued maps into `StrongDual ℝ X`. -/
theorem isCompact_approxDual_image_of_seqClosed
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (i : Y →L[ℝ] X) (n : ℕ) {M : P → Set (StrongDual ℝ X)} (hbdd : IsLocallyBoundedMap M)
    (hseq : ∀ (pseq : ℕ → P) (p₀ : P), Tendsto pseq atTop (𝓝 p₀) →
      ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ M (pseq m)) →
        ∀ (f : StrongDual ℝ X),
          Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ M p₀)
    (p₀ : P) :
    IsCompact (F.approxDual i n '' M p₀) := by
  rw [isCompact_iff_isSeqCompact]; intro u hu
  choose xstar hxstar hu_eq using hu
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hbdd.isBounded_apply p₀)
  obtain ⟨f, φ, hφ, hlim⟩ := exists_subseq_tendsto_weak_strongDual_of_eventually_norm_le hrefl
    (Filter.Eventually.of_forall fun m ↦ hC (xstar m) (hxstar m))
  have hf_mem : f ∈ M p₀ := hseq (fun _ ↦ p₀) p₀ tendsto_const_nhds (fun k ↦ xstar (φ k))
    (fun k ↦ hxstar (φ k)) f hlim
  exact ⟨F.approxDual i n f, ⟨f, hf_mem, rfl⟩, φ, hφ,
    (F.tendsto_approxDual_of_tendsto_weakDual i n
      (tendsto_toWeakDual_of_tendsto_toWeakSpace hlim)).congr fun k ↦ hu_eq (φ k)⟩

/-- General upper semicontinuity criterion for finite-rank dual projections
`p ↦ F.approxDual i n '' M p` of locally bounded, norm-to-weak sequentially closed multivalued maps
on a pseudometric parameter space `P`. -/
theorem isUpperSemicontinuous_approxDual_image_of_seqClosed
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (i : Y →L[ℝ] X) (n : ℕ) {M : P → Set (StrongDual ℝ X)} (hbdd : IsLocallyBoundedMap M)
    (hseq : ∀ (pseq : ℕ → P) (p₀ : P), Tendsto pseq atTop (𝓝 p₀) →
      ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ M (pseq m)) →
        ∀ (f : StrongDual ℝ X),
          Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ M p₀) :
    IsUpperSemicontinuous (fun p : P ↦ F.approxDual i n '' M p) := by
  rw [isUpperSemicontinuous_iff]; intro p₀
  have hK := F.isCompact_approxDual_image_of_seqClosed hrefl i n hbdd hseq p₀
  rw [isUpperSemicontinuousAt_iff_thickening_of_isCompact
    (A := fun p : P ↦ F.approxDual i n '' M p) hK]
  intro ε hε; by_contra! hbad
  have hex (m : ℕ) : ∃ p : P, dist p p₀ < 1 / ((m : ℝ) + 1) ∧
      ∃ u ∈ F.approxDual i n '' M p, u ∉ Metric.thickening ε (F.approxDual i n '' M p₀) := by
    obtain ⟨p, hp, hnot⟩ := hbad (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨u, huM, hu_not⟩ := Set.not_subset.mp hnot; exact ⟨p, hp, u, huM, hu_not⟩
  choose pseq hp_dist u hu_mem hu_not using hex
  choose xstar hxstar hu_eq using hu_mem
  have hp_tend : Tendsto pseq atTop (𝓝 p₀) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ (hp_dist m).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨C, _, hC⟩ := hbdd.exists_norm_le_of_tendsto hp_tend
  have hnorm : ∀ᶠ m in atTop, ‖xstar m‖ ≤ C := by
    filter_upwards [hC] with m hm using hm (xstar m) (hxstar m)
  obtain ⟨f, φ, hφ, hlim⟩ := exists_subseq_tendsto_weak_strongDual_of_eventually_norm_le hrefl hnorm
  have hf_mem : f ∈ M p₀ := hseq (pseq ∘ φ) p₀ (hp_tend.comp hφ.tendsto_atTop)
    (xstar ∘ φ) (fun k ↦ hxstar (φ k)) f hlim
  have hu_tend : Tendsto (u ∘ φ) atTop (𝓝 (F.approxDual i n f)) :=
    (F.tendsto_approxDual_of_tendsto_weakDual i n
      (tendsto_toWeakDual_of_tendsto_toWeakSpace hlim)).congr fun k ↦ hu_eq (φ k)
  have hf_thick : F.approxDual i n f ∈ Metric.thickening ε (F.approxDual i n '' M p₀) :=
    Metric.self_subset_thickening hε _ ⟨f, hf_mem, rfl⟩
  obtain ⟨k, hk⟩ := (hu_tend.eventually (Metric.isOpen_thickening.mem_nhds hf_thick)).exists
  exact hu_not (φ k) hk

end GeneralParametric

section ApproxMapProperties
variable {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : BrowderTonFiltration Y)

/-- Convexity of `F.approxMap i n T y` for any graph maximal monotone operator `T` along `i`. -/
theorem convex_approxMap_of_isMaximalMonotoneGraphAlong {i : Y →L[ℝ] X} {n : ℕ}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneGraphAlong i T) (y : Y) :
    Convex ℝ (F.approxMap i n T y) :=
  F.convex_approxMap (convex_apply_of_isMaximalMonotoneGraphAlong hT y)

section HomotopyApproxMap
variable [CompleteSpace X] [UniformConvexSpace X]

/-- Compactness of fibers of `p ↦ F.approxMap i n (h p.1.1) p.2` for a jointly locally bounded,
jointly sequentially norm-to-weak closed homotopy `h : ℝ → Y → Set (StrongDual ℝ X)` on
`Icc 0 1 × Y`. -/
theorem isCompact_approxMap_homotopy {i : Y →L[ℝ] X} (n : ℕ)
    {h : ℝ → Y → Set (StrongDual ℝ X)}
    (hbdd : IsLocallyBoundedMap (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2))
    (hseq : ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto t atTop (𝓝 t₀) → ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
        ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ h (t m) (y m)) →
          ∀ (f : StrongDual ℝ X),
            Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ h t₀ y₀)
    (p : Set.Icc (0 : ℝ) 1 × Y) :
    IsCompact (F.approxMap i n (h p.1.1) p.2) := by
  rw [F.approxMap_apply]
  refine F.isCompact_approxDual_image_of_seqClosed
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace i n hbdd ?_ p
  intro pseq p₀ hp_tend xstar hxstar f hf
  exact hseq (fun m ↦ (pseq m).1.1) p₀.1.1 (fun m ↦ (pseq m).1.2)
    ((continuous_subtype_val.comp continuous_fst).tendsto p₀ |>.comp hp_tend)
    (fun m ↦ (pseq m).2) p₀.2 (continuous_snd.tendsto p₀ |>.comp hp_tend) xstar hxstar f hf

/-- Closedness of fibers of `p ↦ F.approxMap i n (h p.1.1) p.2` for a jointly locally bounded,
jointly sequentially norm-to-weak closed homotopy `h` on `Icc 0 1 × Y`. -/
theorem isClosed_approxMap_homotopy {i : Y →L[ℝ] X} (n : ℕ)
    {h : ℝ → Y → Set (StrongDual ℝ X)}
    (hbdd : IsLocallyBoundedMap (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2))
    (hseq : ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto t atTop (𝓝 t₀) → ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
        ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ h (t m) (y m)) →
          ∀ (f : StrongDual ℝ X),
            Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ h t₀ y₀)
    (p : Set.Icc (0 : ℝ) 1 × Y) :
    IsClosed (F.approxMap i n (h p.1.1) p.2) :=
  (F.isCompact_approxMap_homotopy n hbdd hseq p).isClosed

/-- **Joint upper semicontinuity of parametric finite-rank approximations on `[0, 1] × Y`** for a
jointly locally bounded, jointly sequentially norm-to-weak closed homotopy `h`. -/
theorem isUpperSemicontinuous_approxMap_homotopy {i : Y →L[ℝ] X} (n : ℕ)
    {h : ℝ → Y → Set (StrongDual ℝ X)}
    (hbdd : IsLocallyBoundedMap (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2))
    (hseq : ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto t atTop (𝓝 t₀) → ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
        ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ h (t m) (y m)) →
          ∀ (f : StrongDual ℝ X),
            Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ h t₀ y₀) :
    IsUpperSemicontinuous
      (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ F.approxMap i n (h p.1.1) p.2) := by
  rw [show (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ F.approxMap i n (h p.1.1) p.2) =
    fun p ↦ F.approxDual i n '' h p.1.1 p.2 by ext p u; rw [F.approxMap_apply]]
  refine F.isUpperSemicontinuous_approxDual_image_of_seqClosed
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace i n hbdd ?_
  intro pseq p₀ hp_tend xstar hxstar f hf
  exact hseq (fun m ↦ (pseq m).1.1) p₀.1.1 (fun m ↦ (pseq m).1.2)
    ((continuous_subtype_val.comp continuous_fst).tendsto p₀ |>.comp hp_tend)
    (fun m ↦ (pseq m).2) p₀.2 (continuous_snd.tendsto p₀ |>.comp hp_tend) xstar hxstar f hf

/-- **Existence of a jointly continuous parametric Hilbert-norm $\varepsilon$-selection** for
`F.approxMap i n (h t)` on `Icc 0 1 × F.subspace n` when `h` has nonempty convex values and is
jointly locally bounded and norm-to-weak sequentially closed. -/
theorem exists_approxMap_homotopy_hilbertNorm_epsSelection {i : Y →L[ℝ] X} (n : ℕ)
    {h : ℝ → Y → Set (StrongDual ℝ X)}
    (hbdd : IsLocallyBoundedMap (fun p : Set.Icc (0 : ℝ) 1 × Y ↦ h p.1.1 p.2))
    (hseq : ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ m, t m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto t atTop (𝓝 t₀) → ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
        ∀ (xstar : ℕ → StrongDual ℝ X), (∀ m, xstar m ∈ h (t m) (y m)) →
          ∀ (f : StrongDual ℝ X),
            Tendsto (fun m ↦ toWeakSpace ℝ (StrongDual ℝ X) (xstar m)) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f)) → f ∈ h t₀ y₀)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y, (h t y).Nonempty)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Y, Convex ℝ (h t y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → F.subspace n → F.subspace n, Continuous (Function.uncurry f) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : F.subspace n,
        ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ z₁ : F.subspace n, ∃ z₂ ∈ F.approxMap i n (h s) z₁.1,
          |t - s| < ε ∧ F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f t x - z₂) < ε :=
  F.exists_hilbertNorm_homotopy_epsSelection n
    ((F.isUpperSemicontinuous_approxMap_homotopy n hbdd hseq).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun t ht x ↦ F.approxMap_nonempty_iff.mpr (hne t ht x.1))
    (fun t ht x ↦ F.convex_approxMap (hconv t ht x.1)) hε

end HomotopyApproxMap

section CompleteDomain
variable [CompleteSpace Y]

/-- Compactness of `F.approxMap i n T y` for a locally bounded maximal monotone operator `T` into
the dual of a reflexive normed space `X`. -/
theorem isCompact_approxMap_of_surjective_doubleDual
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) (y : Y) :
    IsCompact (F.approxMap i n T y) := by
  rw [F.approxMap_apply]
  exact F.isCompact_approxDual_image_of_seqClosed hrefl i n hbdd
    (fun _ _ hy _ hxstar _ hf ↦ mem_of_tendsto_norm_of_tendsto_weak hT hy hxstar hf) y

/-- Closedness of `F.approxMap i n T y` for a locally bounded maximal monotone operator `T` into
the dual of a reflexive normed space `X`. -/
theorem isClosed_approxMap_of_surjective_doubleDual
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) (y : Y) :
    IsClosed (F.approxMap i n T y) :=
  (F.isCompact_approxMap_of_surjective_doubleDual hrefl hT hbdd y).isClosed

/-- Upper semicontinuity of `F.approxMap i n T` for a locally bounded maximal monotone operator `T`
into the dual of a reflexive normed space `X`. -/
theorem isUpperSemicontinuous_approxMap_of_surjective_doubleDual
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) :
    IsUpperSemicontinuous (F.approxMap i n T) := by
  rw [F.approxMap_def]
  exact F.isUpperSemicontinuous_approxDual_image_of_seqClosed hrefl i n hbdd
    fun _ _ hy _ hxstar _ hf ↦ mem_of_tendsto_norm_of_tendsto_weak hT hy hxstar hf

section UniformConvexTarget
variable [CompleteSpace X] [UniformConvexSpace X]

/-- Compactness of every fiber `F.approxMap i n T y` when `X` is a uniformly convex Banach space,
`Y` is a Banach space, and `T` is maximal monotone along `i` and locally bounded. -/
theorem isCompact_approxMap {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) (y : Y) :
    IsCompact (F.approxMap i n T y) :=
  F.isCompact_approxMap_of_surjective_doubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hT hbdd y

/-- Closedness of every fiber `F.approxMap i n T y` when `X` is a uniformly convex Banach space,
`Y` is a Banach space, and `T` is maximal monotone along `i` and locally bounded. -/
theorem isClosed_approxMap {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) (y : Y) :
    IsClosed (F.approxMap i n T y) :=
  (F.isCompact_approxMap hT hbdd y).isClosed

/-- **Upper semicontinuity of finite-rank approximations $T_n : Y \to 2^{Y_n}$**: if `X` is a
uniformly convex Banach space, `Y` is a Banach space, and `T` is maximal monotone along `i` and
locally bounded, then `F.approxMap i n T` is upper semicontinuous on `Y`. -/
theorem isUpperSemicontinuous_approxMap {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) (hbdd : IsLocallyBoundedMap T) :
    IsUpperSemicontinuous (F.approxMap i n T) :=
  F.isUpperSemicontinuous_approxMap_of_surjective_doubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hT hbdd

/-- **Existence of a Hilbert-norm $\varepsilon$-selection $T_{n, \varepsilon} : Y_n \to Y_n$** for
the finite-rank approximation `F.approxMap i n T` restricted to `F.subspace n`. -/
theorem exists_approxMap_hilbertNorm_epsSelection {i : Y →L[ℝ] X} (n : ℕ)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneAlong i T)
    (hbdd : IsLocallyBoundedMap T) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : F.subspace n → F.subspace n, Continuous f ∧
      ∀ x : F.subspace n, ∃ z₁ : F.subspace n, ∃ z₂ ∈ F.approxMap i n T z₁.1,
        F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f x - z₂) < ε := by
  have hTdef := isMaximalMonotoneAlong_iff.mp hT
  exact F.exists_hilbertNorm_epsSelection n
    ((F.isUpperSemicontinuous_approxMap hT hbdd).comp continuous_subtype_val)
    (fun x ↦ F.approxMap_nonempty_iff.mpr (hTdef.2 x.1))
    (fun x ↦ F.convex_approxMap_of_isMaximalMonotoneGraphAlong hTdef.1 x.1) hε

end UniformConvexTarget
end CompleteDomain
end ApproxMapProperties

section SameSpaceConvex
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : BrowderTonFiltration X)

/-- Convexity of `F.approxMap (ContinuousLinearMap.id ℝ X) n T x` on `X`. -/
theorem convex_approxMap_id (n : ℕ) {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) (x : X) :
    Convex ℝ (F.approxMap (ContinuousLinearMap.id ℝ X) n T x) := by
  rw [isMaximalMonotoneOnSpace_iff, isMaximalMonotoneGraphOnSpace_def] at hT
  exact F.convex_approxMap_of_isMaximalMonotoneGraphAlong hT.1 x

end SameSpaceConvex

section SameSpaceCorollaries
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [UniformConvexSpace X] (F : BrowderTonFiltration X)

/-- Unconditional compactness of `F.approxMap (ContinuousLinearMap.id ℝ X) n T x` on a uniformly
convex Banach space `X` (discharging local boundedness automatically via Rockafellar's theorem). -/
theorem isCompact_approxMap_id (n : ℕ) {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) (x : X) :
    IsCompact (F.approxMap (ContinuousLinearMap.id ℝ X) n T x) := by
  have hbdd := isLocallyBoundedMap_of_isMaximalMonotoneOnSpace hT
  rw [isMaximalMonotoneOnSpace_def] at hT; exact F.isCompact_approxMap hT hbdd x

/-- Unconditional closedness of `F.approxMap (ContinuousLinearMap.id ℝ X) n T x` on a uniformly
convex Banach space `X`. -/
theorem isClosed_approxMap_id (n : ℕ) {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) (x : X) :
    IsClosed (F.approxMap (ContinuousLinearMap.id ℝ X) n T x) :=
  (F.isCompact_approxMap_id n hT x).isClosed

/-- Unconditional upper semicontinuity of `F.approxMap (ContinuousLinearMap.id ℝ X) n T` on a
uniformly convex Banach space `X`. -/
theorem isUpperSemicontinuous_approxMap_id (n : ℕ) {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) :
    IsUpperSemicontinuous (F.approxMap (ContinuousLinearMap.id ℝ X) n T) := by
  have hbdd := isLocallyBoundedMap_of_isMaximalMonotoneOnSpace hT
  rw [isMaximalMonotoneOnSpace_def] at hT; exact F.isUpperSemicontinuous_approxMap hT hbdd

/-- Unconditional existence of a Hilbert-norm $\varepsilon$-selection for
`F.approxMap (ContinuousLinearMap.id ℝ X) n T` on a uniformly convex Banach space `X`. -/
theorem exists_approxMap_id_hilbertNorm_epsSelection (n : ℕ) {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : F.subspace n → F.subspace n, Continuous f ∧
      ∀ x : F.subspace n, ∃ z₁ : F.subspace n,
        ∃ z₂ ∈ F.approxMap (ContinuousLinearMap.id ℝ X) n T z₁.1,
          F.hilbertNorm n (x - z₁) < ε ∧ F.hilbertNorm n (f x - z₂) < ε := by
  have hbdd := isLocallyBoundedMap_of_isMaximalMonotoneOnSpace hT
  rw [isMaximalMonotoneOnSpace_def] at hT
  exact F.exists_approxMap_hilbertNorm_epsSelection n hT hbdd hε

end SameSpaceCorollaries

end BrowderTonFiltration

end Papers.arxiv_1805_07335
