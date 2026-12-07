module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Analysis.NormedSpace.DualityMap
public import PaperLib.Analysis.NormedSpace.KadecKlee
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Dynamics.FixedPoints.Linearization
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Maximal Monotone Operators, Duality Mappings, and Browder–Ton Filtrations

Foundational definitions and analytic infrastructure for the finite-rank topological degree of
maximal monotone multivalued operators $T : Y \to 2^{X^*}$ along $i : Y \toL[\mathbb{R}] X$,
adapted from Mohammad Niksirat (`arXiv:1805.07335v2`).

## Main declarations

- `setImage`, `IsUpperSemicontinuousAt`, `IsUpperSemicontinuous`, `IsEpsSelection`,
  `IsLocallyBoundedMap`: multivalued upper semicontinuity, $\varepsilon$-selections, and local
  boundedness.
- `IsMonotoneAlong`, `IsMaximalMonotoneGraphAlong`, `IsMaximalMonotoneAlong`,
  `IsMonotoneOnSpace`, `IsMaximalMonotoneGraphOnSpace`, `IsMaximalMonotoneOnSpace`, `shiftDual`,
  `scaleDual`, `perturbDuality`: monotone and maximal monotone operators and regularizations.
- `continuous_dualityMap`, `dualityMapHomeomorph`, `bijective_dualityMap`,
  `tendsto_of_tendsto_weak_of_limsup_dualitySet_le`,
  `tendsto_of_tendsto_weak_of_limsup_dualityMap_le`,
  `tendsto_of_tendsto_weak_of_limsup_perturbDuality_le`, `disjoint_perturbDuality_of_ne`,
  `disjoint_perturbDuality_id_of_ne`: duality map continuity, $(S)_+$ convergence, and fiberwise
  disjointness of $T + \varepsilon J$.
- `BrowderTonFiltration`, `BrowderTonFiltration.subspace`, `BrowderTonFiltration.subspaceEquiv`,
  `BrowderTonFiltration.slice`, `BrowderTonFiltration.hilbertSlice`,
  `BrowderTonFiltration.hilbertInner`, `BrowderTonFiltration.hilbertNorm`,
  `BrowderTonFiltration.approxDualHilbert`, `BrowderTonFiltration.approxDual`,
  `BrowderTonFiltration.hilbertInner_approxDual`,
  `BrowderTonFiltration.coe_approxDual_eq_sum_orthonormalBasis`,
  `BrowderTonFiltration.approxMap`, `BrowderTonFiltration.approxDuality`,
  `finiteDimBrouwerDegree`, `finiteDimBrouwerDegree_eq_of_cle`,
  `finiteDimBrouwerDegree_retraction_suspension`, `lpTwoBrowderTonFiltration`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 1 and
opening definitions of Section 2: introductory properties (1), (3), and $J$; Theorem 1.2;
Definition 1.5 and Equation (1.2); Equation (2.1).

## Formalization notes

- Section 1, item (3) (`main.tex`, lines 65–66) omits the subscript $\varepsilon$, writing
  $T(x_1) \cap T(x_2) = \emptyset$ for $x_1 \neq x_2$ instead of
  $T_\varepsilon(x_1) \cap T_\varepsilon(x_2) = \emptyset$; compare
  `isMaximalMonotoneOnSpace_const_zero_and_not_disjoint` and `disjoint_perturbDuality_id_of_ne`.
- Section 1, line 70 states bi-continuity of $J : X \to X^*$ under uniform convexity of $X$ alone;
  norm-to-norm continuity of $J$ also requires uniform smoothness of $X$ (`continuous_dualityMap`,
  `dualityMapHomeomorph`).
-/

@[expose] public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal lp

namespace Papers.arxiv_1805_07335

universe u v

/-! ### Set-valued images, upper semicontinuity, $\varepsilon$-selections, and local boundedness -/

section MultivaluedPreliminaries
variable {X₁ X₂ X₃ Y Z : Type*}

/-- The set-valued image $\bigcup_{y \in S} T(y)$ of `S : Set Y` under `T : Y → Set Z`. -/
def setImage (T : Y → Set Z) (S : Set Y) : Set Z := ⋃ y ∈ S, T y
theorem setImage_def (T : Y → Set Z) (S : Set Y) : setImage T S = ⋃ y ∈ S, T y := rfl
@[simp, grind =] theorem mem_setImage_iff {T : Y → Set Z} {S : Set Y} {z : Z} :
    z ∈ setImage T S ↔ ∃ y ∈ S, z ∈ T y := by simp [setImage_def]
@[simp, grind =] theorem setImage_empty (T : Y → Set Z) : setImage T ∅ = ∅ := by simp [setImage_def]
@[simp, grind =] theorem setImage_singleton (T : Y → Set Z) (y : Y) : setImage T {y} = T y := by
  simp [setImage_def]
@[simp, grind =] theorem setImage_subset_iff {T : Y → Set Z} {S : Set Y} {V : Set Z} :
    setImage T S ⊆ V ↔ ∀ y ∈ S, T y ⊆ V := Set.iUnion₂_subset_iff
/-- Subset monotonicity of `setImage` in the domain set `S`. -/
theorem setImage_mono {T : Y → Set Z} {S₁ S₂ : Set Y} (h : S₁ ⊆ S₂) :
    setImage T S₁ ⊆ setImage T S₂ := Set.biUnion_mono h fun _ _ ↦ Subset.rfl

section Topological
variable [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- Upper semicontinuity of `A : X₁ → Set X₂` at `x` via `𝓝ˢ (A x)`. -/
def IsUpperSemicontinuousAt (A : X₁ → Set X₂) (x : X₁) : Prop :=
  ∀ V : Set X₂, V ∈ 𝓝ˢ (A x) → ∃ U : Set X₁, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, A u ⊆ V
theorem isUpperSemicontinuousAt_def (A : X₁ → Set X₂) (x : X₁) : IsUpperSemicontinuousAt A x =
    (∀ V : Set X₂, V ∈ 𝓝ˢ (A x) → ∃ U : Set X₁, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, A u ⊆ V) := rfl
@[simp, grind =] theorem isUpperSemicontinuousAt_iff {A : X₁ → Set X₂} {x : X₁} :
    IsUpperSemicontinuousAt A x ↔
      ∀ V : Set X₂, V ∈ 𝓝ˢ (A x) → ∃ U : Set X₁, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, A u ⊆ V := Iff.rfl
/-- Open-superset characterization of `IsUpperSemicontinuousAt`. -/
theorem isUpperSemicontinuousAt_iff_isOpen {A : X₁ → Set X₂} {x : X₁} :
    IsUpperSemicontinuousAt A x ↔
      ∀ O : Set X₂, IsOpen O → A x ⊆ O → ∃ U : Set X₁, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, A u ⊆ O := by
  refine ⟨fun h O hO hsub ↦ h O (hO.mem_nhdsSet.mpr hsub), fun h V hV ↦ ?_⟩
  obtain ⟨O, hOo, hAxO, hOV⟩ := mem_nhdsSet_iff_exists.mp hV
  obtain ⟨U, hUo, hxU, hUO⟩ := h O hOo hAxO
  exact ⟨U, hUo, hxU, fun u hu ↦ (hUO u hu).trans hOV⟩
/-- Filter characterization of `IsUpperSemicontinuousAt` in terms of `𝓝 x`. -/
theorem isUpperSemicontinuousAt_iff_eventually {A : X₁ → Set X₂} {x : X₁} :
    IsUpperSemicontinuousAt A x ↔ ∀ V ∈ 𝓝ˢ (A x), ∀ᶠ u in 𝓝 x, A u ⊆ V := by
  rw [isUpperSemicontinuousAt_iff]; refine forall₂_congr fun V _ ↦ ?_
  rw [_root_.eventually_nhds_iff]
  exact ⟨fun ⟨U, hUo, hxU, hsub⟩ ↦ ⟨U, hsub, hUo, hxU⟩,
    fun ⟨U, hsub, hUo, hxU⟩ ↦ ⟨U, hUo, hxU, hsub⟩⟩

/-- Global upper semicontinuity of `A : X₁ → Set X₂` at every `x : X₁`. -/
def IsUpperSemicontinuous (A : X₁ → Set X₂) : Prop := ∀ x : X₁, IsUpperSemicontinuousAt A x
theorem isUpperSemicontinuous_def (A : X₁ → Set X₂) :
    IsUpperSemicontinuous A = ∀ x : X₁, IsUpperSemicontinuousAt A x := rfl
@[simp, grind =] theorem isUpperSemicontinuous_iff {A : X₁ → Set X₂} :
    IsUpperSemicontinuous A ↔ ∀ x : X₁, IsUpperSemicontinuousAt A x := Iff.rfl
/-- Precomposition of `IsUpperSemicontinuousAt` with a function continuous at `x`. -/
theorem IsUpperSemicontinuousAt.comp [TopologicalSpace X₃] {A : X₂ → Set X₃} {g : X₁ → X₂}
    {x : X₁} (hA : IsUpperSemicontinuousAt A (g x)) (hg : ContinuousAt g x) :
    IsUpperSemicontinuousAt (fun u ↦ A (g u)) x := by
  rw [isUpperSemicontinuousAt_iff_eventually] at hA ⊢; exact fun V hV ↦ hg.eventually (hA V hV)
/-- Precomposition of `IsUpperSemicontinuous` with a continuous map. -/
theorem IsUpperSemicontinuous.comp [TopologicalSpace X₃] {A : X₂ → Set X₃} {g : X₁ → X₂}
    (hA : IsUpperSemicontinuous A) (hg : Continuous g) :
    IsUpperSemicontinuous (fun u ↦ A (g u)) := fun x ↦ (hA (g x)).comp hg.continuousAt
end Topological

section Metric
variable [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]

/-- Metric `ε`-thickening control for an upper semicontinuous map at `x`. -/
theorem IsUpperSemicontinuousAt.exists_pos_thickening {A : X₁ → Set X₂} {x : X₁}
    (hA : IsUpperSemicontinuousAt A x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : X₁, dist u x < δ → A u ⊆ Metric.thickening ε (A x) := by
  obtain ⟨U, hUo, hxU, hsub⟩ :=
    hA _ (Metric.isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening hε (A x)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  exact ⟨δ, hδ, fun u hu ↦ hsub u (hball hu)⟩
/-- Metric `ε`-thickening criterion for `IsUpperSemicontinuousAt` when `A x` is compact. -/
theorem isUpperSemicontinuousAt_of_forall_pos_thickening {A : X₁ → Set X₂} {x : X₁}
    (hK : IsCompact (A x))
    (hthick : ∀ ε > 0, ∃ δ > 0, ∀ u : X₁, dist u x < δ → A u ⊆ Metric.thickening ε (A x)) :
    IsUpperSemicontinuousAt A x := by
  rw [isUpperSemicontinuousAt_iff_isOpen]; intro O hO hAxO
  obtain ⟨ε, hε, hεO⟩ := hK.exists_thickening_subset_open hO hAxO
  obtain ⟨δ, hδ, hδ_sub⟩ := hthick ε hε
  exact ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    fun u hu ↦ (hδ_sub u hu).trans hεO⟩
/-- Metric `ε`-thickening equivalence for `IsUpperSemicontinuousAt` when `A x` is compact. -/
theorem isUpperSemicontinuousAt_iff_thickening_of_isCompact {A : X₁ → Set X₂} {x : X₁}
    (hK : IsCompact (A x)) : IsUpperSemicontinuousAt A x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u : X₁, dist u x < δ → A u ⊆ Metric.thickening ε (A x) :=
  ⟨fun h _ hε ↦ h.exists_pos_thickening hε, isUpperSemicontinuousAt_of_forall_pos_thickening hK⟩
end Metric

section Seminormed
variable [SeminormedAddCommGroup X₁] [SeminormedAddCommGroup X₂]

/-- Norm characterization of `IsUpperSemicontinuousAt` when `A x` is compact. -/
theorem isUpperSemicontinuousAt_iff_norm_of_isCompact {A : X₁ → Set X₂} {x : X₁}
    (hK : IsCompact (A x)) : IsUpperSemicontinuousAt A x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u : X₁, ‖u - x‖ < δ → ∀ y ∈ A u, ∃ a ∈ A x, ‖y - a‖ < ε := by
  rw [isUpperSemicontinuousAt_iff_thickening_of_isCompact hK]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun u ↦ ?_
  simp only [dist_eq_norm, Set.subset_def, Metric.mem_thickening_iff]

/-- Continuous single-valued $\varepsilon$-graph approximation (Cellina $\varepsilon$-selection). -/
def IsEpsSelection (A : X₁ → Set X₂) (ε : ℝ) (f : X₁ → X₂) : Prop :=
  Continuous f ∧ ∀ x : X₁, ∃ z₁ : X₁, ∃ z₂ ∈ A z₁, ‖x - z₁‖ < ε ∧ ‖f x - z₂‖ < ε
theorem isEpsSelection_def (A : X₁ → Set X₂) (ε : ℝ) (f : X₁ → X₂) : IsEpsSelection A ε f =
    (Continuous f ∧ ∀ x : X₁, ∃ z₁ : X₁, ∃ z₂ ∈ A z₁, ‖x - z₁‖ < ε ∧ ‖f x - z₂‖ < ε) := rfl
@[simp, grind =] theorem isEpsSelection_iff {A : X₁ → Set X₂} {ε : ℝ} {f : X₁ → X₂} :
    IsEpsSelection A ε f ↔
      Continuous f ∧ ∀ x : X₁, ∃ z₁ : X₁, ∃ z₂ ∈ A z₁, ‖x - z₁‖ < ε ∧ ‖f x - z₂‖ < ε := Iff.rfl
/-- Continuity of an $\varepsilon$-selection. -/
theorem IsEpsSelection.continuous {A : X₁ → Set X₂} {ε : ℝ} {f : X₁ → X₂}
    (hf : IsEpsSelection A ε f) : Continuous f := hf.1
/-- Pointwise $\varepsilon$-graph witness for an $\varepsilon$-selection `f`. -/
theorem IsEpsSelection.exists_approx {A : X₁ → Set X₂} {ε : ℝ} {f : X₁ → X₂}
    (hf : IsEpsSelection A ε f) (x : X₁) :
    ∃ z₁ : X₁, ∃ z₂ ∈ A z₁, ‖x - z₁‖ < ε ∧ ‖f x - z₂‖ < ε := hf.2 x
/-- Monotonicity of `IsEpsSelection` in the tolerance `ε`. -/
theorem IsEpsSelection.mono {A : X₁ → Set X₂} {ε₁ ε₂ : ℝ} {f : X₁ → X₂}
    (hf : IsEpsSelection A ε₁ f) (hε : ε₁ ≤ ε₂) : IsEpsSelection A ε₂ f :=
  ⟨hf.1, fun x ↦ let ⟨z₁, z₂, hz₂, h1, h2⟩ := hf.2 x; ⟨z₁, z₂, hz₂, h1.trans_le hε, h2.trans_le hε⟩⟩
/-- Strict positivity `0 < ε` of any `IsEpsSelection` on a nonempty domain. -/
theorem IsEpsSelection.pos [Nonempty X₁] {A : X₁ → Set X₂} {ε : ℝ} {f : X₁ → X₂}
    (hf : IsEpsSelection A ε f) : 0 < ε :=
  let ⟨x⟩ := ‹Nonempty X₁›; let ⟨z₁, _, _, h1, _⟩ := hf.2 x; (norm_nonneg (x - z₁)).trans_lt h1
end Seminormed

/-- Local boundedness of `T : Y → Set Z`: every `y : Y` has a neighborhood with bounded image. -/
def IsLocallyBoundedMap [TopologicalSpace Y] [Bornology Z] (T : Y → Set Z) : Prop :=
  ∀ y : Y, ∃ U ∈ 𝓝 y, Bornology.IsBounded (⋃ z ∈ U, T z)
theorem isLocallyBoundedMap_def [TopologicalSpace Y] [Bornology Z] (T : Y → Set Z) :
    IsLocallyBoundedMap T = ∀ y : Y, ∃ U ∈ 𝓝 y, Bornology.IsBounded (⋃ z ∈ U, T z) := rfl
@[simp, grind =] theorem isLocallyBoundedMap_iff [TopologicalSpace Y] [Bornology Z]
    {T : Y → Set Z} :
    IsLocallyBoundedMap T ↔ ∀ y : Y, ∃ U ∈ 𝓝 y, Bornology.IsBounded (⋃ z ∈ U, T z) := Iff.rfl
/-- Every fiber `T y` of a locally bounded multivalued map is bounded. -/
theorem IsLocallyBoundedMap.isBounded_apply [TopologicalSpace Y] [Bornology Z] {T : Y → Set Z}
    (hT : IsLocallyBoundedMap T) (y : Y) : Bornology.IsBounded (T y) :=
  let ⟨_, hU, hbdd⟩ := hT y; hbdd.subset (Set.subset_biUnion_of_mem (mem_of_mem_nhds hU))
/-- Eventual uniform norm bound on `T (u n)` along any convergent family `u → y`. -/
theorem IsLocallyBoundedMap.exists_norm_le_of_tendsto {α : Type*} [TopologicalSpace Y]
    [SeminormedAddCommGroup Z] {T : Y → Set Z} (hT : IsLocallyBoundedMap T) {l : Filter α}
    {u : α → Y} {y : Y} (hu : Tendsto u l (𝓝 y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in l, ∀ z ∈ T (u n), ‖z‖ ≤ C := by
  obtain ⟨U, hU, hbdd⟩ := hT y; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [hu.eventually hU] with n hn z hz
  exact (hC z (Set.mem_biUnion hn hz)).trans (le_max_left C 0)
end MultivaluedPreliminaries

/-! ### Monotone and maximal monotone operators along $i : Y \toL[\mathbb{R}] X$ -/

section DualAlgebraicOps
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Dual shift $(T - f)(y) = \{x^* - f \mid x^* \in T(y)\}$ by `f : StrongDual ℝ X`. -/
def shiftDual (T : Y → Set (StrongDual ℝ X)) (f : StrongDual ℝ X) (y : Y) : Set (StrongDual ℝ X) :=
  (· - f) '' T y
theorem shiftDual_def (T : Y → Set (StrongDual ℝ X)) (f : StrongDual ℝ X) :
    shiftDual T f = fun y ↦ (· - f) '' T y := rfl
theorem shiftDual_apply (T : Y → Set (StrongDual ℝ X)) (f : StrongDual ℝ X) (y : Y) :
    shiftDual T f y = (· - f) '' T y := rfl
@[simp, grind =] theorem mem_shiftDual_iff {T : Y → Set (StrongDual ℝ X)} {f g : StrongDual ℝ X}
    {y : Y} : g ∈ shiftDual T f y ↔ g + f ∈ T y := by
  simp only [shiftDual_apply, Set.mem_image]
  exact ⟨fun ⟨_, hx, hEq⟩ ↦ by rwa [← hEq, sub_add_cancel],
    fun h ↦ ⟨g + f, h, add_sub_cancel_right g f⟩⟩
@[simp, grind =] theorem shiftDual_zero (T : Y → Set (StrongDual ℝ X)) : shiftDual T 0 = T := by
  ext y g; simp

/-- Pointwise scalar multiple $(c T)(y) = \{c \cdot x^* \mid x^* \in T(y)\}$ of an operator. -/
def scaleDual (c : ℝ) (T : Y → Set (StrongDual ℝ X)) (y : Y) : Set (StrongDual ℝ X) :=
  (c • ·) '' T y
theorem scaleDual_def (c : ℝ) (T : Y → Set (StrongDual ℝ X)) :
    scaleDual c T = fun y ↦ (c • ·) '' T y := rfl
theorem scaleDual_apply (c : ℝ) (T : Y → Set (StrongDual ℝ X)) (y : Y) :
    scaleDual c T y = (c • ·) '' T y := rfl
@[simp, grind =] theorem mem_scaleDual_iff {c : ℝ} {T : Y → Set (StrongDual ℝ X)} {y : Y}
    {g : StrongDual ℝ X} : g ∈ scaleDual c T y ↔ ∃ x ∈ T y, c • x = g := Iff.rfl
@[simp, grind =] theorem scaleDual_one (T : Y → Set (StrongDual ℝ X)) : scaleDual 1 T = T := by
  ext y g; simp
end DualAlgebraicOps

section MonotoneOperators
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Monotonicity of `T : Y → Set (StrongDual ℝ X)` along `i : Y →L[ℝ] X`. -/
def IsMonotoneAlong (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X)) : Prop :=
  ∀ ⦃y₁ : Y⦄ ⦃x₁ : StrongDual ℝ X⦄, x₁ ∈ T y₁ →
    ∀ ⦃y₂ : Y⦄ ⦃x₂ : StrongDual ℝ X⦄, x₂ ∈ T y₂ → 0 ≤ (x₁ - x₂) (i (y₁ - y₂))
theorem isMonotoneAlong_def (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X)) :
    IsMonotoneAlong i T = (∀ ⦃y₁ : Y⦄ ⦃x₁ : StrongDual ℝ X⦄, x₁ ∈ T y₁ →
      ∀ ⦃y₂ : Y⦄ ⦃x₂ : StrongDual ℝ X⦄, x₂ ∈ T y₂ → 0 ≤ (x₁ - x₂) (i (y₁ - y₂))) := rfl
@[grind =] theorem isMonotoneAlong_iff {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)} :
    IsMonotoneAlong i T ↔ ∀ ⦃y₁ : Y⦄ ⦃x₁ : StrongDual ℝ X⦄, x₁ ∈ T y₁ →
      ∀ ⦃y₂ : Y⦄ ⦃x₂ : StrongDual ℝ X⦄, x₂ ∈ T y₂ → 0 ≤ (x₁ - x₂) (i (y₁ - y₂)) := Iff.rfl

/-- Graph maximal monotonicity of `T : Y → Set (StrongDual ℝ X)` along `i : Y →L[ℝ] X`. -/
def IsMaximalMonotoneGraphAlong (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X)) : Prop :=
  IsMonotoneAlong i T ∧ ∀ ⦃y₀ : Y⦄ ⦃x₀ : StrongDual ℝ X⦄,
    (∀ ⦃y : Y⦄ ⦃x : StrongDual ℝ X⦄, x ∈ T y → 0 ≤ (x - x₀) (i (y - y₀))) → x₀ ∈ T y₀
theorem isMaximalMonotoneGraphAlong_def (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X)) :
    IsMaximalMonotoneGraphAlong i T = (IsMonotoneAlong i T ∧ ∀ ⦃y₀ : Y⦄ ⦃x₀ : StrongDual ℝ X⦄,
      (∀ ⦃y : Y⦄ ⦃x : StrongDual ℝ X⦄, x ∈ T y → 0 ≤ (x - x₀) (i (y - y₀))) → x₀ ∈ T y₀) := rfl
@[grind =] theorem isMaximalMonotoneGraphAlong_iff {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} :
    IsMaximalMonotoneGraphAlong i T ↔ IsMonotoneAlong i T ∧ ∀ ⦃y₀ : Y⦄ ⦃x₀ : StrongDual ℝ X⦄,
      (∀ ⦃y : Y⦄ ⦃x : StrongDual ℝ X⦄, x ∈ T y → 0 ≤ (x - x₀) (i (y - y₀))) → x₀ ∈ T y₀ := Iff.rfl

/-- Maximal monotonicity of `T` along `i` with full effective domain $D(T) = Y$. -/
def IsMaximalMonotoneAlong (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X)) : Prop :=
  IsMaximalMonotoneGraphAlong i T ∧ ∀ y : Y, (T y).Nonempty
theorem isMaximalMonotoneAlong_def (i : Y →L[ℝ] X) (T : Y → Set (StrongDual ℝ X)) :
    IsMaximalMonotoneAlong i T =
      (IsMaximalMonotoneGraphAlong i T ∧ ∀ y : Y, (T y).Nonempty) := rfl
@[grind =] theorem isMaximalMonotoneAlong_iff {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} :
    IsMaximalMonotoneAlong i T ↔ IsMaximalMonotoneGraphAlong i T ∧ ∀ y : Y, (T y).Nonempty :=
  Iff.rfl
/-- Monotonicity extracted from `IsMaximalMonotoneAlong`. -/
theorem IsMaximalMonotoneAlong.isMonotoneAlong {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) : IsMonotoneAlong i T := hT.1.1

/-- Monotonicity of `T : X → Set (StrongDual ℝ X)` on `X` (`i = ContinuousLinearMap.id ℝ X`). -/
def IsMonotoneOnSpace (T : X → Set (StrongDual ℝ X)) : Prop :=
  IsMonotoneAlong (ContinuousLinearMap.id ℝ X) T
theorem isMonotoneOnSpace_def (T : X → Set (StrongDual ℝ X)) :
    IsMonotoneOnSpace T = IsMonotoneAlong (ContinuousLinearMap.id ℝ X) T := rfl
@[simp, grind =] theorem isMonotoneOnSpace_iff {T : X → Set (StrongDual ℝ X)} :
    IsMonotoneOnSpace T ↔ ∀ ⦃x₁ : X⦄ ⦃f₁ : StrongDual ℝ X⦄, f₁ ∈ T x₁ →
      ∀ ⦃x₂ : X⦄ ⦃f₂ : StrongDual ℝ X⦄, f₂ ∈ T x₂ → 0 ≤ (f₁ - f₂) (x₁ - x₂) := Iff.rfl

/-- Graph maximal monotonicity of `T : X → Set (StrongDual ℝ X)` on `X` itself. -/
def IsMaximalMonotoneGraphOnSpace (T : X → Set (StrongDual ℝ X)) : Prop :=
  IsMaximalMonotoneGraphAlong (ContinuousLinearMap.id ℝ X) T
theorem isMaximalMonotoneGraphOnSpace_def (T : X → Set (StrongDual ℝ X)) :
    IsMaximalMonotoneGraphOnSpace T =
      IsMaximalMonotoneGraphAlong (ContinuousLinearMap.id ℝ X) T := rfl
@[simp, grind =] theorem isMaximalMonotoneGraphOnSpace_iff {T : X → Set (StrongDual ℝ X)} :
    IsMaximalMonotoneGraphOnSpace T ↔ IsMonotoneOnSpace T ∧ ∀ ⦃x₀ : X⦄ ⦃f₀ : StrongDual ℝ X⦄,
      (∀ ⦃x : X⦄ ⦃f : StrongDual ℝ X⦄, f ∈ T x → 0 ≤ (f - f₀) (x - x₀)) → f₀ ∈ T x₀ := Iff.rfl

/-- Full-domain maximal monotonicity of `T : X → Set (StrongDual ℝ X)` on `X` itself. -/
def IsMaximalMonotoneOnSpace (T : X → Set (StrongDual ℝ X)) : Prop :=
  IsMaximalMonotoneAlong (ContinuousLinearMap.id ℝ X) T
theorem isMaximalMonotoneOnSpace_def (T : X → Set (StrongDual ℝ X)) :
    IsMaximalMonotoneOnSpace T = IsMaximalMonotoneAlong (ContinuousLinearMap.id ℝ X) T := rfl
@[simp, grind =] theorem isMaximalMonotoneOnSpace_iff {T : X → Set (StrongDual ℝ X)} :
    IsMaximalMonotoneOnSpace T ↔ IsMaximalMonotoneGraphOnSpace T ∧ ∀ x : X, (T x).Nonempty :=
  Iff.rfl

@[simp, grind =] theorem isMonotoneAlong_shiftDual_iff {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} {f : StrongDual ℝ X} :
    IsMonotoneAlong i (shiftDual T f) ↔ IsMonotoneAlong i T := by
  simp only [isMonotoneAlong_iff, mem_shiftDual_iff]
  exact ⟨fun h _ _ hx₁ _ _ hx₂ ↦ by
      simpa [sub_sub_sub_cancel_right] using h (x₁ := _ - f) (by simpa) (x₂ := _ - f) (by simpa),
    fun h _ _ hx₁ _ _ hx₂ ↦ by simpa [add_sub_add_right_eq_sub] using h hx₁ hx₂⟩

@[simp, grind =] theorem isMaximalMonotoneGraphAlong_shiftDual_iff {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} {f : StrongDual ℝ X} :
    IsMaximalMonotoneGraphAlong i (shiftDual T f) ↔ IsMaximalMonotoneGraphAlong i T := by
  simp only [isMaximalMonotoneGraphAlong_iff, isMonotoneAlong_shiftDual_iff, mem_shiftDual_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y₀ x₀ hx₀ ↦ ?_, fun h y₀ g₀ hg₀ ↦ ?_⟩
  · have h' := h (y₀ := y₀) (x₀ := x₀ - f) fun y g hg ↦ by
      rw [show g - (x₀ - f) = (g + f) - x₀ by abel]; exact hx₀ hg
    rwa [sub_add_cancel] at h'
  · refine h fun y x hx ↦ ?_
    rw [show x - (g₀ + f) = (x - f) - g₀ by abel]; exact hg₀ (x := x - f) (by simpa)

@[simp, grind =] theorem isMaximalMonotoneAlong_shiftDual_iff {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} {f : StrongDual ℝ X} :
    IsMaximalMonotoneAlong i (shiftDual T f) ↔ IsMaximalMonotoneAlong i T := by
  simp only [isMaximalMonotoneAlong_iff, isMaximalMonotoneGraphAlong_shiftDual_iff, shiftDual_apply,
    Set.image_nonempty]

/-- Nonnegative scalar multiplication preserves `IsMonotoneAlong`. -/
theorem IsMonotoneAlong.scaleDual {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMonotoneAlong i T) {c : ℝ} (hc : 0 ≤ c) : IsMonotoneAlong i (scaleDual c T) := by
  rintro y₁ _ ⟨x₁, hx₁, rfl⟩ y₂ _ ⟨x₂, hx₂, rfl⟩
  rw [← smul_sub, smul_apply, smul_eq_mul]; exact mul_nonneg hc (hT hx₁ hx₂)

/-- Strictly positive scalar multiplication preserves `IsMaximalMonotoneGraphAlong`. -/
theorem IsMaximalMonotoneGraphAlong.scaleDual {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneGraphAlong i T) {c : ℝ} (hc : 0 < c) :
    IsMaximalMonotoneGraphAlong i (scaleDual c T) := by
  refine ⟨hT.1.scaleDual hc.le, fun y₀ x₀ hx₀ ↦ ⟨c⁻¹ • x₀, hT.2 fun y x hx ↦ ?_,
    smul_inv_smul₀ hc.ne' x₀⟩⟩
  have h := hx₀ ⟨x, hx, rfl⟩
  have heq : (c • x - x₀) (i (y - y₀)) = c * ((x - c⁻¹ • x₀) (i (y - y₀))) := by
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  exact nonneg_of_mul_nonneg_right (heq ▸ h) hc

/-- Strictly positive scalar multiplication preserves `IsMaximalMonotoneAlong`. -/
theorem IsMaximalMonotoneAlong.scaleDual {i : Y →L[ℝ] X} {T : Y → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneAlong i T) {c : ℝ} (hc : 0 < c) :
    IsMaximalMonotoneAlong i (scaleDual c T) := ⟨hT.1.scaleDual hc, fun y ↦ (hT.2 y).image _⟩

/-- Duality-map regularization $T^\varepsilon(y) = T(y) + \varepsilon J(i(y))$ along `i`. -/
noncomputable def perturbDuality [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X)
    (T : Y → Set (StrongDual ℝ X)) (ε : ℝ) (y : Y) : Set (StrongDual ℝ X) :=
  (· + ε • NormedSpace.dualityMap ℝ (i y)) '' T y
theorem perturbDuality_def [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X)
    (T : Y → Set (StrongDual ℝ X)) (ε : ℝ) :
    perturbDuality i T ε = fun y ↦ (· + ε • NormedSpace.dualityMap ℝ (i y)) '' T y := rfl
theorem perturbDuality_apply [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X)
    (T : Y → Set (StrongDual ℝ X)) (ε : ℝ) (y : Y) :
    perturbDuality i T ε y = (· + ε • NormedSpace.dualityMap ℝ (i y)) '' T y := rfl
@[simp, grind =] theorem mem_perturbDuality_iff [NormedSpace.IsSmoothNorm X] {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} {ε : ℝ} {y : Y} {g : StrongDual ℝ X} :
    g ∈ perturbDuality i T ε y ↔ g - ε • NormedSpace.dualityMap ℝ (i y) ∈ T y := by
  simp only [perturbDuality_apply, Set.mem_image]
  exact ⟨fun ⟨_, hx, hEq⟩ ↦ by rwa [← hEq, add_sub_cancel_right],
    fun h ↦ ⟨g - ε • NormedSpace.dualityMap ℝ (i y), h, sub_add_cancel _ _⟩⟩
theorem mem_perturbDuality_iff_exists [NormedSpace.IsSmoothNorm X] {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} {ε : ℝ} {y : Y} {g : StrongDual ℝ X} :
    g ∈ perturbDuality i T ε y ↔
      ∃ x ∈ T y, x + ε • NormedSpace.dualityMap ℝ (i y) = g := Iff.rfl
@[simp, grind =] theorem perturbDuality_zero [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X)
    (T : Y → Set (StrongDual ℝ X)) : perturbDuality i T 0 = T := by ext y g; simp

/-- Asplund–Browder lower bound `(‖x‖ - ‖y‖) ^ 2 ≤ (f - g) (x - y)` on `TauCeti.dualitySet ℝ`. -/
theorem sq_norm_sub_le_dualitySet_sub {x y : X} {f g : StrongDual ℝ X}
    (hf : f ∈ TauCeti.dualitySet ℝ x) (hg : g ∈ TauCeti.dualitySet ℝ y) :
    (‖x‖ - ‖y‖) ^ 2 ≤ (f - g) (x - y) := by
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  obtain ⟨hgy, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx hgy
  have hfy : f y ≤ ‖x‖ * ‖y‖ := (le_abs_self (f y)).trans ((f.le_opNorm y).trans_eq (by rw [hfn]))
  have hgx : g x ≤ ‖y‖ * ‖x‖ := (le_abs_self (g x)).trans ((g.le_opNorm x).trans_eq (by rw [hgn]))
  simp only [sub_apply, map_sub, hfx, hgy]; nlinarith

/-- Monotonicity of `TauCeti.dualitySet ℝ` on `X`. -/
theorem isMonotoneOnSpace_dualitySet : IsMonotoneOnSpace (TauCeti.dualitySet ℝ (E := X)) :=
  fun _ _ hf _ _ hg ↦ (sq_nonneg _).trans (sq_norm_sub_le_dualitySet_sub hf hg)

/-- For `0 ≤ ε`, `perturbDuality i T ε` preserves monotonicity along `i`. -/
theorem IsMonotoneAlong.perturbDuality [NormedSpace.IsSmoothNorm X] {i : Y →L[ℝ] X}
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMonotoneAlong i T) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMonotoneAlong i (perturbDuality i T ε) := by
  rintro y₁ _ ⟨x₁, hx₁, rfl⟩ y₂ _ ⟨x₂, hx₂, rfl⟩
  have hJ : 0 ≤ (NormedSpace.dualityMap ℝ (i y₁) - NormedSpace.dualityMap ℝ (i y₂))
      (i (y₁ - y₂)) := by
    rw [map_sub]
    exact (sq_nonneg _).trans (sq_norm_sub_le_dualitySet_sub
      (NormedSpace.dualityMap_mem_dualitySet ℝ _) (NormedSpace.dualityMap_mem_dualitySet ℝ _))
  have hdecomp : (x₁ + ε • NormedSpace.dualityMap ℝ (i y₁) -
      (x₂ + ε • NormedSpace.dualityMap ℝ (i y₂))) (i (y₁ - y₂)) =
      (x₁ - x₂) (i (y₁ - y₂)) + ε *
        (NormedSpace.dualityMap ℝ (i y₁) - NormedSpace.dualityMap ℝ (i y₂)) (i (y₁ - y₂)) := by
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  rw [hdecomp]; exact add_nonneg (hT hx₁ hx₂) (mul_nonneg hε hJ)
end MonotoneOperators

/-! ### Duality map continuity, $(S)_+$ property, and regularization disjointness -/

section DualityContinuityAndSPlus

/-- Guarded real `limsup ≤ 0` equivalence: `a : ℕ → ℝ` is bounded above with `limsup a atTop ≤ 0`
if and only if `∀ δ > 0, ∀ᶠ n in atTop, a n < δ`. -/
theorem isBoundedUnder_and_limsup_le_zero_iff {a : ℕ → ℝ} :
    (IsBoundedUnder (· ≤ ·) atTop a ∧ limsup a atTop ≤ 0) ↔
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, a n < δ := by
  let S : Set ℝ := {b : ℝ | ∀ᶠ n in atTop, a n ≤ b}
  change S.Nonempty ∧ sInf S ≤ 0 ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, a n < δ
  refine ⟨fun ⟨hne, hinf⟩ δ hδ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbdd : BddBelow S
    · obtain ⟨b, hbS, hbδ⟩ := (csInf_lt_iff hbdd hne).mp (hinf.trans_lt (half_pos hδ))
      filter_upwards [hbS] with n hn using hn.trans_lt (hbδ.trans (half_lt_self hδ))
    · have hmem : δ / 2 ∈ S := by
        by_contra hnot; refine hbdd ⟨δ / 2, fun b hb ↦ ?_⟩; by_contra! hlt
        exact hnot (Filter.eventually_of_mem hb fun n hn ↦ hn.trans hlt.le)
      filter_upwards [hmem] with n hn using hn.trans_lt (half_lt_self hδ)
  · refine ⟨⟨1, by filter_upwards [h 1 zero_lt_one] with n hn using hn.le⟩, ?_⟩
    by_cases hbdd : BddBelow S
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      rw [zero_add]
      have hmem : δ / 2 ∈ S := by filter_upwards [h (δ / 2) (half_pos hδ)] with n hn using hn.le
      exact (csInf_le hbdd hmem).trans_lt (half_lt_self hδ)
    · rw [Real.sInf_of_not_bddBelow hbdd]

/-- Continuous linear maps preserve sequential weak convergence (`WeakSpace ℝ`). -/
private theorem tendsto_toWeakSpace_comp_clm {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (i : Y →L[ℝ] X) {u : ℕ → Y}
    {y : Y} (hu : Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y y))) :
    Tendsto (fun n ↦ toWeakSpace ℝ X (i (u n))) atTop (𝓝 (toWeakSpace ℝ X (i y))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢; exact fun f ↦ hu (f.comp i)

/-- **Norm-to-norm continuity of the duality map** on a uniformly smooth real Banach space `X`. -/
theorem continuous_dualityMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedSpace.IsUniformlySmooth X] :
    Continuous (NormedSpace.dualityMap ℝ : X → StrongDual ℝ X) := by
  rw [continuous_iff_seqContinuous]; intro u x hu
  have : UniformConvexSpace (StrongDual ℝ X) :=
    (NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := ℝ) (E := X)).mp
      inferInstance
  rw [NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm (𝕜 := ℝ)]
  refine ⟨TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Φ ↦ ?_,
    by simpa only [Function.comp_apply, NormedSpace.norm_dualityMap] using hu.norm⟩
  obtain ⟨y, rfl⟩ :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth (𝕜 := ℝ) (E := X) Φ
  have heval : Continuous (fun z : X ↦ NormedSpace.dualityMap ℝ z y) := by
    simpa only [NormedSpace.dualityMapP_two] using
      NormedSpace.continuous_dualityMapP_eval (E := X) one_lt_two y
  exact (heval.tendsto x).comp hu

/-- Homeomorphism `X ≃ₜ StrongDual ℝ X` given by `NormedSpace.dualityMap ℝ` on a uniformly convex
and uniformly smooth real Banach space `X`. -/
noncomputable def dualityMapHomeomorph (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X] :
    X ≃ₜ StrongDual ℝ X := by
  have : NormedSpace.IsUniformlySmooth (StrongDual ℝ X) :=
    (NormedSpace.isUniformlySmooth_strongDual_iff (𝕜 := ℝ) (E := X)).mpr inferInstance
  let Q := LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X))
    (NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth (𝕜 := ℝ) (E := X))
  let inv : StrongDual ℝ X → X := fun f ↦ Q.symm (NormedSpace.dualityMap ℝ f)
  have hinj : Function.Injective (NormedSpace.dualityMap ℝ : X → StrongDual ℝ X) := fun _ _ h ↦ by
    simpa only [NormedSpace.dualityMapP_two] using NormedSpace.dualityMapP_injective (E := X)
      one_lt_two (by simpa only [NormedSpace.dualityMapP_two] using h)
  have hright : Function.RightInverse inv (NormedSpace.dualityMap ℝ) := fun f ↦ by
    have hQx : Q (inv f) = NormedSpace.dualityMap ℝ f := Q.apply_symm_apply _
    have hnorm : ‖inv f‖ = ‖f‖ := by rw [← Q.norm_map (inv f), hQx, NormedSpace.norm_dualityMap]
    have hpair : f (inv f) = (‖inv f‖ : ℝ) ^ 2 := by
      have heval : (Q (inv f) : StrongDual ℝ (StrongDual ℝ X)) f = f (inv f) := rfl
      rw [← heval, hQx, NormedSpace.dualityMap_apply_self]
      simp [RCLike.ofReal_real_eq_id, hnorm]
    exact (NormedSpace.eq_dualityMap_of_mem_dualitySet
      (TauCeti.mem_dualitySet_iff.mpr ⟨hpair, hnorm.symm⟩)).symm
  exact { toFun := NormedSpace.dualityMap ℝ, invFun := inv
          left_inv := hright.leftInverse_of_injective hinj, right_inv := hright
          continuous_toFun := continuous_dualityMap
          continuous_invFun := Q.symm.continuous.comp continuous_dualityMap }

@[simp, grind =] theorem dualityMapHomeomorph_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    (x : X) : dualityMapHomeomorph X x = NormedSpace.dualityMap ℝ x := rfl

/-- Bijectivity of `NormedSpace.dualityMap ℝ` on a uniformly convex, uniformly smooth real Banach
space. -/
theorem bijective_dualityMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X] :
    Function.Bijective (NormedSpace.dualityMap ℝ : X → StrongDual ℝ X) :=
  (dualityMapHomeomorph X).bijective

section SPlusDuality
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace.IsLocallyUniformlyConvex X]

/-- **$(S)_+$ property of `TauCeti.dualitySet` (eventual form)** on a locally uniformly convex
real normed space `X`. -/
theorem tendsto_of_tendsto_weak_of_eventually_dualitySet_lt {u : ℕ → X} {x : X}
    {j : ℕ → StrongDual ℝ X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hj : ∀ n, j n ∈ TauCeti.dualitySet ℝ (u n))
    (hupper : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, j n (u n - x) < δ) :
    Tendsto u atTop (𝓝 x) := by
  obtain ⟨jx, hjx⟩ := TauCeti.dualitySet_nonempty ℝ x
  have hjx_zero : Tendsto (fun n ↦ jx (u n - x)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak jx).sub_const (jx x)
  refine NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak
    (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  have h2 : ∀ᶠ n in atTop, |jx (u n - x)| < ε ^ 2 / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hjx_zero (ε ^ 2 / 2) hε2
  filter_upwards [hupper (ε ^ 2 / 2) hε2, h2] with n hn1 hn2
  have hsq := sq_norm_sub_le_dualitySet_sub (hj n) hjx
  simp only [sub_apply] at hsq; rw [Real.dist_eq]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [(abs_lt.mp hn2).1]) hε.le)

/-- Boundedness of `j n (u n - x)` along `u n ⇀ x` for `j n ∈ TauCeti.dualitySet ℝ (u n)`. -/
theorem isBoundedUnder_dualitySet_sub_of_tendsto_weak {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E} {j : ℕ → StrongDual ℝ E}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hj : ∀ n, j n ∈ TauCeti.dualitySet ℝ (u n)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ j n (u n - x)) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ j n (u n - x)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (hC (u 0) (mem_range_self 0))
  let M : ℝ := C * (C + ‖x‖)
  have hbound (n : ℕ) : |j n (u n - x)| ≤ M := by
    have hun : ‖u n‖ ≤ C := hC (u n) (mem_range_self n)
    calc
      |j n (u n - x)| = ‖j n (u n - x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖j n‖ * ‖u n - x‖ := (j n).le_opNorm (u n - x)
      _ ≤ C * (‖u n‖ + ‖x‖) := by
        rw [(TauCeti.mem_dualitySet_iff.mp (hj n)).2]
        exact mul_le_mul hun (norm_sub_le (u n) x) (norm_nonneg _) hC0
      _ ≤ M := mul_le_mul_of_nonneg_left (add_le_add_left hun ‖x‖) hC0
  have hlow : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ j n (u n - x)) :=
    isBoundedUnder_of ⟨-M, fun n ↦ neg_le_of_abs_le (hbound n)⟩
  exact ⟨isBoundedUnder_of ⟨M, fun n ↦ (le_abs_self _).trans (hbound n)⟩, hlow.isCobounded_le⟩

/-- **$(S)_+$ property of `TauCeti.dualitySet` (`limsup ≤ 0` form)**. -/
theorem tendsto_of_tendsto_weak_of_limsup_dualitySet_le {u : ℕ → X} {x : X}
    {j : ℕ → StrongDual ℝ X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hj : ∀ n, j n ∈ TauCeti.dualitySet ℝ (u n))
    (hlimsup : limsup (fun n ↦ j n (u n - x)) atTop ≤ 0) : Tendsto u atTop (𝓝 x) :=
  tendsto_of_tendsto_weak_of_eventually_dualitySet_lt hweak hj
    (isBoundedUnder_and_limsup_le_zero_iff.mp
      ⟨(isBoundedUnder_dualitySet_sub_of_tendsto_weak hweak hj).1, hlimsup⟩)

/-- **$(S)_+$ property of `NormedSpace.dualityMap` (eventual form)**. -/
theorem tendsto_of_tendsto_weak_of_eventually_dualityMap_lt [NormedSpace.IsSmoothNorm X]
    {u : ℕ → X} {x : X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hupper : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, NormedSpace.dualityMap ℝ (u n) (u n - x) < δ) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_of_tendsto_weak_of_eventually_dualitySet_lt hweak
    (fun n ↦ NormedSpace.dualityMap_mem_dualitySet ℝ (u n)) hupper

/-- **$(S)_+$ property of `NormedSpace.dualityMap` (`limsup ≤ 0` form)**. -/
theorem tendsto_of_tendsto_weak_of_limsup_dualityMap_le [NormedSpace.IsSmoothNorm X]
    {u : ℕ → X} {x : X}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hlimsup : limsup (fun n ↦ NormedSpace.dualityMap ℝ (u n) (u n - x)) atTop ≤ 0) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_of_tendsto_weak_of_limsup_dualitySet_le hweak
    (fun n ↦ NormedSpace.dualityMap_mem_dualitySet ℝ (u n)) hlimsup

/-- Composed $(S)_+$ convergence along `i : Y →L[ℝ] X`, yielding `i (z n) → i y` in norm. -/
theorem tendsto_comp_of_tendsto_weak_of_eventually_dualityMap_lt {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace.IsSmoothNorm X]
    (i : Y →L[ℝ] X) {z : ℕ → Y} {y : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (z n)) atTop (𝓝 (toWeakSpace ℝ Y y)))
    (hupper : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, NormedSpace.dualityMap ℝ (i (z n)) (i (z n - y)) < δ) :
    Tendsto (fun n ↦ i (z n)) atTop (𝓝 (i y)) := by
  refine tendsto_of_tendsto_weak_of_eventually_dualityMap_lt
    (tendsto_toWeakSpace_comp_clm i hweak) fun δ hδ ↦ ?_
  filter_upwards [hupper δ hδ] with n hn; rwa [← map_sub]

/-- **$(S)_+$ property of the Browder regularization $T + \varepsilon J$ (eventual form)**. -/
theorem tendsto_of_tendsto_weak_of_eventually_perturbDuality_lt [NormedSpace.IsSmoothNorm X]
    {T : X → Set (StrongDual ℝ X)} (hT : IsMonotoneOnSpace T) {ε : ℝ} (hε : 0 < ε)
    {u : ℕ → X} {x : X} (hx : (T x).Nonempty) {xstar : ℕ → StrongDual ℝ X}
    (hxstar : ∀ n, xstar n ∈ T (u n))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hupper : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, (xstar n + ε • NormedSpace.dualityMap ℝ (u n)) (u n - x) < δ) :
    Tendsto u atTop (𝓝 x) := by
  obtain ⟨zstar, hzstar⟩ := hx
  have hz_tend : Tendsto (fun n ↦ zstar (u n - x)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak zstar).sub_const (zstar x)
  refine tendsto_of_tendsto_weak_of_eventually_dualityMap_lt hweak fun δ hδ ↦ ?_
  have h2 : ∀ᶠ n in atTop, |zstar (u n - x)| < ε * δ / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hz_tend (ε * δ / 2) (by positivity)
  filter_upwards [hupper (ε * δ / 2) (by positivity), h2] with n hn1 hn2
  have hmono : zstar (u n - x) ≤ xstar n (u n - x) := by
    have hm := hT (hxstar n) hzstar
    simp only [ContinuousLinearMap.id_apply, sub_apply] at hm; linarith
  simp only [add_apply, smul_apply, smul_eq_mul] at hn1
  exact lt_of_mul_lt_mul_left (by linarith [(abs_lt.mp hn2).1] :
    ε * NormedSpace.dualityMap ℝ (u n) (u n - x) < ε * δ) hε.le

/-- **$(S)_+$ property of the Browder regularization $T + \varepsilon J$ (`limsup ≤ 0` form)**. -/
theorem tendsto_of_tendsto_weak_of_limsup_perturbDuality_le [NormedSpace.IsSmoothNorm X]
    {T : X → Set (StrongDual ℝ X)} (hT : IsMonotoneOnSpace T) {ε : ℝ} (hε : 0 < ε)
    {u : ℕ → X} {x : X} (hx : (T x).Nonempty) {xstar : ℕ → StrongDual ℝ X}
    (hxstar : ∀ n, xstar n ∈ T (u n))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (xstar n + ε • NormedSpace.dualityMap ℝ (u n)) (u n - x)))
    (hlimsup : limsup (fun n ↦ (xstar n + ε • NormedSpace.dualityMap ℝ (u n)) (u n - x))
      atTop ≤ 0) : Tendsto u atTop (𝓝 x) :=
  tendsto_of_tendsto_weak_of_eventually_perturbDuality_lt hT hε hx hxstar hweak
    (isBoundedUnder_and_limsup_le_zero_iff.mp ⟨hbdd, hlimsup⟩)
end SPlusDuality

section RegularizationDisjointness
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace.IsSmoothNorm X] [StrictConvexSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Fiberwise disjointness of $T^\varepsilon = T + \varepsilon (J \circ i)$** for injective `i`,
monotone `T`, `ε > 0`, and `y₁ ≠ y₂`. -/
theorem disjoint_perturbDuality_of_ne {i : Y →L[ℝ] X} (hi : Function.Injective i)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMonotoneAlong i T) {ε : ℝ} (hε : 0 < ε)
    {y₁ y₂ : Y} (hne : y₁ ≠ y₂) :
    Disjoint (perturbDuality i T ε y₁) (perturbDuality i T ε y₂) := by
  refine Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_
  obtain ⟨f₁, hf₁, rfl⟩ := hg₁; obtain ⟨f₂, hf₂, hEq⟩ := hg₂; dsimp only at hEq
  have hmono : 0 ≤ (f₁ - f₂) (i (y₁ - y₂)) := hT hf₁ hf₂
  have hstrict : 0 <
      (NormedSpace.dualityMap ℝ (i y₁) - NormedSpace.dualityMap ℝ (i y₂)) (i y₁ - i y₂) := by
    simpa only [NormedSpace.dualityMapP_two] using
      NormedSpace.dualityMapP_strictMono (E := X) one_lt_two (hi.ne hne)
  have hzero : ((f₁ + ε • NormedSpace.dualityMap ℝ (i y₁)) -
      (f₂ + ε • NormedSpace.dualityMap ℝ (i y₂))) (i (y₁ - y₂)) = 0 := by
    rw [hEq, sub_self, zero_apply]
  have hexpand : ((f₁ + ε • NormedSpace.dualityMap ℝ (i y₁)) -
      (f₂ + ε • NormedSpace.dualityMap ℝ (i y₂))) (i (y₁ - y₂)) =
      (f₁ - f₂) (i (y₁ - y₂)) + ε *
        (NormedSpace.dualityMap ℝ (i y₁) - NormedSpace.dualityMap ℝ (i y₂)) (i y₁ - i y₂) := by
    rw [map_sub]; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  linarith [mul_pos hε hstrict]

/-- For any monotone operator `T` on a smooth strictly convex real normed space `X`, `ε > 0`, and
`x₁ ≠ x₂`, the regularized fibers `(T + ε J)(x₁)` and `(T + ε J)(x₂)` are disjoint. -/
theorem disjoint_perturbDuality_id_of_ne {T : X → Set (StrongDual ℝ X)} (hT : IsMonotoneOnSpace T)
    {ε : ℝ} (hε : 0 < ε) {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    Disjoint (perturbDuality (ContinuousLinearMap.id ℝ X) T ε x₁)
      (perturbDuality (ContinuousLinearMap.id ℝ X) T ε x₂) :=
  disjoint_perturbDuality_of_ne Function.injective_id hT hε hne
end RegularizationDisjointness
end DualityContinuityAndSPlus

/-! ### Browder–Ton Hilbert filtration and finite-rank approximations -/

/-- A **Browder–Ton Hilbert filtration** of a real normed space `Y` consists of a real Hilbert
space `H`, an injective compact continuous linear embedding `embed : H →L[ℝ] Y` with dense range,
and nested finite-dimensional subspaces `hilbertSubspace n ≤ H` starting at `⊥`, growing in
dimension by at most `1` per step, whose union is dense in `H`. -/
structure BrowderTonFiltration (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- Auxiliary real Hilbert space `H` densely and compactly embedded in `Y`. -/
  H : Type u
  /-- Normed additive group structure on `H`. -/
  [instNormedAddCommGroupH : NormedAddCommGroup H]
  /-- Real inner product space structure on `H`. -/
  [instInnerProductSpaceH : InnerProductSpace ℝ H]
  /-- Completeness of `H`. -/
  [instCompleteSpaceH : CompleteSpace H]
  /-- Continuous linear embedding $j : H \to Y$. -/
  embed : H →L[ℝ] Y
  /-- Injectivity of `embed`. -/
  injective_embed : Function.Injective embed
  /-- Compactness of `embed`. -/
  compact_embed : IsCompactOperator embed
  /-- Density of the range of `embed` in `Y`. -/
  denseRange_embed : DenseRange embed
  /-- Nested finite-dimensional subspaces $H_n \le H$. -/
  hilbertSubspace : ℕ → Submodule ℝ H
  /-- Base subspace $H_0 = \bot$. -/
  hilbertSubspace_zero : hilbertSubspace 0 = ⊥
  /-- Finite-dimensionality of each $H_n$. -/
  finiteDimensional_hilbertSubspace : ∀ n, FiniteDimensional ℝ (hilbertSubspace n)
  /-- Nesting $H_n \le H_{n+1}$. -/
  monotone_hilbertSubspace : ∀ n, hilbertSubspace n ≤ hilbertSubspace (n + 1)
  /-- Stepwise codimension bound $\dim H_{n+1} \le \dim H_n + 1$. -/
  finrank_succ_le : ∀ n,
    Module.finrank ℝ (hilbertSubspace (n + 1)) ≤ Module.finrank ℝ (hilbertSubspace n) + 1
  /-- Density of $\bigcup_n H_n$ in $H$ (equivalently strong convergence $P_n h \to h$). -/
  dense_hilbertSubspace : ∀ h : H, ∀ ε > 0, ∃ n : ℕ, ∃ u ∈ hilbertSubspace n, ‖h - u‖ < ε

namespace BrowderTonFiltration

section FiltrationSpaces
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : BrowderTonFiltration Y)

/-- Normed additive group instance on `F.H`. -/
instance instNormedAddCommGroupHilbert : NormedAddCommGroup F.H := F.instNormedAddCommGroupH
/-- Real inner product space instance on `F.H`. -/
instance instInnerProductSpaceHilbert : InnerProductSpace ℝ F.H := F.instInnerProductSpaceH
/-- Completeness instance on `F.H`. -/
instance instCompleteSpaceHilbert : CompleteSpace F.H := F.instCompleteSpaceH

/-- Finite-dimensionality instance on `F.hilbertSubspace n`. -/
instance instFiniteDimensionalHilbertSubspace (n : ℕ) :
    FiniteDimensional ℝ (F.hilbertSubspace n) := F.finiteDimensional_hilbertSubspace n
/-- Completeness instance on `F.hilbertSubspace n`. -/
instance instCompleteSpaceHilbertSubspace (n : ℕ) : CompleteSpace (F.hilbertSubspace n) :=
  FiniteDimensional.completeSpace ℝ (F.hilbertSubspace n)
/-- Orthogonal projection availability on `F.hilbertSubspace n`. -/
instance instHasOrthogonalProjectionHilbertSubspace (n : ℕ) :
    (F.hilbertSubspace n).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (F.hilbertSubspace n)

/-- Monotonicity of `F.hilbertSubspace`. -/
theorem hilbertSubspace_mono : Monotone F.hilbertSubspace :=
  monotone_nat_of_le_succ F.monotone_hilbertSubspace
/-- Ambient orthogonal projection $P_n : H \toL[\mathbb{R}] H$ onto `F.hilbertSubspace n`. -/
noncomputable def hilbertProj (n : ℕ) : F.H →L[ℝ] F.H := (F.hilbertSubspace n).starProjection
theorem hilbertProj_def (n : ℕ) : F.hilbertProj n = (F.hilbertSubspace n).starProjection := rfl

/-- Strong convergence `F.hilbertProj n h → h` as `n → ∞` on `F.H`. -/
theorem tendsto_hilbertProj (h : F.H) : Tendsto (fun n ↦ F.hilbertProj n h) atTop (𝓝 h) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, u, huN, hdist⟩ := F.dense_hilbertSubspace h ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hu : u ∈ F.hilbertSubspace n := F.hilbertSubspace_mono hn huN
  rw [dist_eq_norm, norm_sub_rev, F.hilbertProj_def, (F.hilbertSubspace n).starProjection_minimal h]
  exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨u, hu⟩).trans_lt hdist

/-- The $n$-th finite-dimensional subspace $Y_n = j(H_n) \le Y$ of the Browder–Ton filtration. -/
def subspace (n : ℕ) : Submodule ℝ Y := (F.hilbertSubspace n).map F.embed.toLinearMap
theorem subspace_def (n : ℕ) : F.subspace n = (F.hilbertSubspace n).map F.embed.toLinearMap := rfl
@[simp, grind =] theorem mem_subspace_iff {n : ℕ} {y : Y} :
    y ∈ F.subspace n ↔ ∃ h ∈ F.hilbertSubspace n, F.embed h = y := Submodule.mem_map
@[simp, grind =] theorem subspace_zero : F.subspace 0 = ⊥ := by
  rw [subspace_def, F.hilbertSubspace_zero, Submodule.map_bot]

/-- Finite-dimensionality of `F.subspace n`. -/
instance instFiniteDimensionalSubspace (n : ℕ) : FiniteDimensional ℝ (F.subspace n) :=
  Module.Finite.map (F.hilbertSubspace n) F.embed.toLinearMap
/-- Completeness of `F.subspace n`. -/
instance instCompleteSpaceSubspace (n : ℕ) : CompleteSpace (F.subspace n) :=
  FiniteDimensional.completeSpace ℝ (F.subspace n)
/-- Properness of `F.subspace n`. -/
instance instProperSpaceSubspace (n : ℕ) : ProperSpace (F.subspace n) :=
  FiniteDimensional.proper ℝ (F.subspace n)

/-- Stepwise nesting $Y_n \le Y_{n+1}$. -/
theorem monotone_subspace (n : ℕ) : F.subspace n ≤ F.subspace (n + 1) :=
  Submodule.map_mono (F.monotone_hilbertSubspace n)
/-- Monotonicity of `F.subspace`. -/
theorem subspace_mono : Monotone F.subspace := monotone_nat_of_le_succ F.monotone_subspace

/-- Continuous linear isomorphism $H_n \simeqL[\mathbb{R}] Y_n$ induced by restricting `F.embed`. -/
noncomputable def subspaceEquiv (n : ℕ) : F.hilbertSubspace n ≃L[ℝ] F.subspace n :=
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofBijective
    ((F.embed.toLinearMap.comp (F.hilbertSubspace n).subtype).codRestrict (F.subspace n)
      fun x ↦ Submodule.mem_map_of_mem x.2)
    ⟨fun _ _ h ↦ Subtype.ext (F.injective_embed (congrArg Subtype.val h)),
      fun y ↦ let ⟨h, hh, hEq⟩ := y.2; ⟨⟨h, hh⟩, Subtype.ext hEq⟩⟩
@[simp, grind =] theorem coe_subspaceEquiv_apply (n : ℕ) (x : F.hilbertSubspace n) :
    ((F.subspaceEquiv n x : F.subspace n) : Y) = F.embed (x : F.H) := rfl
@[simp, grind =] theorem embed_coe_subspaceEquiv_symm (n : ℕ) (y : F.subspace n) :
    F.embed ((F.subspaceEquiv n).symm y : F.H) = (y : Y) :=
  congrArg Subtype.val ((F.subspaceEquiv n).apply_symm_apply y)
@[simp, grind =] theorem subspaceEquiv_symm_embed (n : ℕ) {h : F.H}
    (hh : h ∈ F.hilbertSubspace n) :
    (F.subspaceEquiv n).symm ⟨F.embed h, Submodule.mem_map_of_mem hh⟩ = ⟨h, hh⟩ :=
  (F.subspaceEquiv n).symm_apply_eq.mpr rfl

/-- Inverse inclusion compatibility of `(subspaceEquiv _).symm` across `m ≤ n`. -/
theorem coe_subspaceEquiv_symm_inclusion {m n : ℕ} (hmn : m ≤ n) (y : F.subspace m) :
    ((F.subspaceEquiv n).symm (Submodule.inclusion (F.subspace_mono hmn) y) : F.H) =
      ((F.subspaceEquiv m).symm y : F.H) :=
  F.injective_embed (by rw [embed_coe_subspaceEquiv_symm, embed_coe_subspaceEquiv_symm]; rfl)

/-- Equality of dimensions $\dim_{\mathbb{R}} Y_n = \dim_{\mathbb{R}} H_n$. -/
theorem finrank_subspace_eq (n : ℕ) :
    Module.finrank ℝ (F.subspace n) = Module.finrank ℝ (F.hilbertSubspace n) :=
  (F.subspaceEquiv n).symm.toLinearEquiv.finrank_eq
/-- Base dimension $\dim_{\mathbb{R}} Y_0 = 0$. -/
theorem finrank_subspace_zero : Module.finrank ℝ (F.subspace 0) = 0 := by
  rw [subspace_zero, finrank_bot]
/-- Stepwise dimension bound $\dim_{\mathbb{R}} Y_{n+1} \le \dim_{\mathbb{R}} Y_n + 1$. -/
theorem finrank_subspace_succ_le (n : ℕ) :
    Module.finrank ℝ (F.subspace (n + 1)) ≤ Module.finrank ℝ (F.subspace n) + 1 := by
  rw [finrank_subspace_eq, finrank_subspace_eq]; exact F.finrank_succ_le n

/-- Every `y : Y` is the norm limit of a sequence `y_seq : ℕ → Y` with `y_seq n ∈ F.subspace n`. -/
theorem exists_seq_mem_subspace_tendsto (y : Y) :
    ∃ y_seq : ℕ → Y, (∀ n, y_seq n ∈ F.subspace n) ∧ Tendsto y_seq atTop (𝓝 y) := by
  have hdist_zero : Tendsto (fun n ↦ Metric.infDist y (F.subspace n : Set Y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (F.denseRange_embed y) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      ((F.embed.continuous.tendsto x).comp (F.tendsto_hilbertProj x))) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    have hmem : F.embed (F.hilbertProj n x) ∈ (F.subspace n : Set Y) :=
      Submodule.mem_map_of_mem ((F.hilbertSubspace n).starProjection_apply_mem x)
    calc
      Metric.infDist y (F.subspace n : Set Y) ≤ dist y (F.embed (F.hilbertProj n x)) :=
        Metric.infDist_le_dist_of_mem hmem
      _ ≤ dist y (F.embed x) + dist (F.embed x) (F.embed (F.hilbertProj n x)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm (F.embed x)]; exact add_lt_add hdist (hN n hn)
      _ = ε := add_halves ε
  choose y_seq hy_mem hy_dist using fun n : ℕ ↦
    (Metric.infDist_lt_iff ⟨0, (F.subspace n).zero_mem⟩).mp
      (lt_add_of_pos_right (Metric.infDist y (F.subspace n : Set Y))
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  refine ⟨y_seq, hy_mem, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hsum : Tendsto (fun n : ℕ ↦ Metric.infDist y (F.subspace n : Set Y) + 1 / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa using hdist_zero.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with n hn
  rw [dist_comm]; exact (hy_dist n).trans hn

/-- Domain slice $D_n = D \cap Y_n$ viewed as a subset of `F.subspace n`. -/
def slice (n : ℕ) (D : Set Y) : Set (F.subspace n) := (Subtype.val : F.subspace n → Y) ⁻¹' D
theorem slice_def (n : ℕ) (D : Set Y) : F.slice n D = (Subtype.val : F.subspace n → Y) ⁻¹' D := rfl
@[simp, grind =] theorem mem_slice_iff {n : ℕ} {D : Set Y} {y : F.subspace n} :
    y ∈ F.slice n D ↔ (y : Y) ∈ D := Iff.rfl
@[simp, grind =] theorem slice_empty (n : ℕ) : F.slice n (∅ : Set Y) = ∅ := rfl
/-- Openness of `F.slice n D` when `D ⊆ Y` is open. -/
theorem isOpen_slice (n : ℕ) {D : Set Y} (hD : IsOpen D) : IsOpen (F.slice n D) :=
  hD.preimage continuous_subtype_val
/-- Boundedness of `F.slice n D` when `D ⊆ Y` is bounded. -/
theorem isBounded_slice (n : ℕ) {D : Set Y} (hD : Bornology.IsBounded D) :
    Bornology.IsBounded (F.slice n D) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : F.subspace n)]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hD
  exact ⟨R, fun _ hx ↦ hR hx⟩
/-- Frontier points of `F.slice n D` coerce into `frontier D` when `D ⊆ Y` is open. -/
theorem frontier_slice_subset (n : ℕ) {D : Set Y} (hD : IsOpen D) {y : F.subspace n}
    (hy : y ∈ frontier (F.slice n D)) : (y : Y) ∈ frontier D := by
  have hy_not : y ∉ F.slice n D := by have h := hy.2; rwa [(F.isOpen_slice n hD).interior_eq] at h
  exact ⟨continuous_subtype_val.closure_preimage_subset D hy.1, by rwa [hD.interior_eq]⟩

/-- Pulled-back domain slice in `F.hilbertSubspace n` under `F.subspaceEquiv n`. -/
def hilbertSlice (n : ℕ) (D : Set Y) : Set (F.hilbertSubspace n) :=
  (fun h : F.hilbertSubspace n ↦ F.embed (h : F.H)) ⁻¹' D
theorem hilbertSlice_def (n : ℕ) (D : Set Y) :
    F.hilbertSlice n D = (fun h : F.hilbertSubspace n ↦ F.embed (h : F.H)) ⁻¹' D := rfl
@[simp, grind =] theorem mem_hilbertSlice_iff {n : ℕ} {D : Set Y} {h : F.hilbertSubspace n} :
    h ∈ F.hilbertSlice n D ↔ F.embed (h : F.H) ∈ D := Iff.rfl
@[simp, grind =] theorem preimage_subspaceEquiv_slice (n : ℕ) (D : Set Y) :
    F.subspaceEquiv n ⁻¹' F.slice n D = F.hilbertSlice n D := rfl
@[simp, grind =] theorem preimage_subspaceEquiv_symm_hilbertSlice (n : ℕ) (D : Set Y) :
    (F.subspaceEquiv n).symm ⁻¹' F.hilbertSlice n D = F.slice n D := by ext y; simp

/-- Induced Hilbert inner product $(u, v) = \langle j^{-1}(u), j^{-1}(v) \rangle_H$ on
`F.subspace n`. -/
noncomputable def hilbertInner (n : ℕ) (u v : F.subspace n) : ℝ :=
  inner ℝ ((F.subspaceEquiv n).symm u) ((F.subspaceEquiv n).symm v)
theorem hilbertInner_def (n : ℕ) (u v : F.subspace n) :
    F.hilbertInner n u v =
      inner ℝ ((F.subspaceEquiv n).symm u) ((F.subspaceEquiv n).symm v) := rfl
/-- Induced Hilbert norm $\|j^{-1}(u)\|_H$ on `F.subspace n`. -/
noncomputable def hilbertNorm (n : ℕ) (u : F.subspace n) : ℝ := ‖(F.subspaceEquiv n).symm u‖
theorem hilbertNorm_def (n : ℕ) (u : F.subspace n) :
    F.hilbertNorm n u = ‖(F.subspaceEquiv n).symm u‖ := rfl
@[simp, grind =] theorem hilbertInner_subspaceEquiv (n : ℕ) (x y : F.hilbertSubspace n) :
    F.hilbertInner n (F.subspaceEquiv n x) (F.subspaceEquiv n y) = inner ℝ (x : F.H) (y : F.H) := by
  simp [F.hilbertInner_def]
@[simp, grind =] theorem hilbertNorm_subspaceEquiv (n : ℕ) (x : F.hilbertSubspace n) :
    F.hilbertNorm n (F.subspaceEquiv n x) = ‖(x : F.H)‖ := by simp [F.hilbertNorm_def]
/-- Symmetry of `hilbertInner`. -/
theorem hilbertInner_comm (n : ℕ) (u v : F.subspace n) :
    F.hilbertInner n u v = F.hilbertInner n v u := real_inner_comm _ _
@[simp, grind =] theorem hilbertInner_zero_left (n : ℕ) (v : F.subspace n) :
    F.hilbertInner n 0 v = 0 := by simp [F.hilbertInner_def]
@[simp, grind =] theorem hilbertInner_zero_right (n : ℕ) (u : F.subspace n) :
    F.hilbertInner n u 0 = 0 := by simp [F.hilbertInner_def]
@[simp, grind =] theorem hilbertInner_add_left (n : ℕ) (u₁ u₂ v : F.subspace n) :
    F.hilbertInner n (u₁ + u₂) v = F.hilbertInner n u₁ v + F.hilbertInner n u₂ v := by
  simp [F.hilbertInner_def, inner_add_left]
@[simp, grind =] theorem hilbertInner_add_right (n : ℕ) (u v₁ v₂ : F.subspace n) :
    F.hilbertInner n u (v₁ + v₂) = F.hilbertInner n u v₁ + F.hilbertInner n u v₂ := by
  simp [F.hilbertInner_def, inner_add_right]
@[simp, grind =] theorem hilbertInner_sub_left (n : ℕ) (u₁ u₂ v : F.subspace n) :
    F.hilbertInner n (u₁ - u₂) v = F.hilbertInner n u₁ v - F.hilbertInner n u₂ v := by
  simp [F.hilbertInner_def, inner_sub_left]
@[simp, grind =] theorem hilbertInner_sub_right (n : ℕ) (u v₁ v₂ : F.subspace n) :
    F.hilbertInner n u (v₁ - v₂) = F.hilbertInner n u v₁ - F.hilbertInner n u v₂ := by
  simp [F.hilbertInner_def, inner_sub_right]
@[simp, grind =] theorem hilbertInner_smul_left (n : ℕ) (c : ℝ) (u v : F.subspace n) :
    F.hilbertInner n (c • u) v = c * F.hilbertInner n u v := by
  simp [F.hilbertInner_def, inner_smul_left]
@[simp, grind =] theorem hilbertInner_smul_right (n : ℕ) (c : ℝ) (u v : F.subspace n) :
    F.hilbertInner n u (c • v) = c * F.hilbertInner n u v := by
  simp [F.hilbertInner_def, inner_smul_right]
/-- Self-pairing identity `(u, u) = ‖u‖_{H_n}^2`. -/
theorem hilbertInner_self_eq_hilbertNorm_sq (n : ℕ) (u : F.subspace n) :
    F.hilbertInner n u u = F.hilbertNorm n u ^ 2 := real_inner_self_eq_norm_sq _
@[simp, grind =] theorem hilbertInner_self_eq_zero (n : ℕ) {u : F.subspace n} :
    F.hilbertInner n u u = 0 ↔ u = 0 := by
  rw [F.hilbertInner_def, inner_self_eq_zero, EmbeddingLike.map_eq_zero_iff]
/-- Nonnegativity of `hilbertNorm`. -/
theorem hilbertNorm_nonneg (n : ℕ) (u : F.subspace n) : 0 ≤ F.hilbertNorm n u := norm_nonneg _
@[simp, grind =] theorem hilbertNorm_zero (n : ℕ) : F.hilbertNorm n 0 = 0 := by
  simp [F.hilbertNorm_def]
@[simp, grind =] theorem hilbertNorm_eq_zero (n : ℕ) {u : F.subspace n} :
    F.hilbertNorm n u = 0 ↔ u = 0 := by
  rw [F.hilbertNorm_def, norm_eq_zero, EmbeddingLike.map_eq_zero_iff]
/-- Cauchy–Schwarz inequality for `hilbertInner` and `hilbertNorm`. -/
theorem abs_hilbertInner_le (n : ℕ) (u v : F.subspace n) :
    |F.hilbertInner n u v| ≤ F.hilbertNorm n u * F.hilbertNorm n v := abs_real_inner_le_norm _ _
/-- Upper bound `‖u‖ ≤ ‖F.embed‖ * F.hilbertNorm n u` on `F.subspace n`. -/
theorem norm_le_opNorm_embed_mul_hilbertNorm (n : ℕ) (u : F.subspace n) :
    ‖u‖ ≤ ‖F.embed‖ * F.hilbertNorm n u := by
  change ‖(u : Y)‖ ≤ ‖F.embed‖ * ‖((F.subspaceEquiv n).symm u : F.H)‖
  rw [← F.embed_coe_subspaceEquiv_symm n u]; exact F.embed.le_opNorm _
/-- Upper bound `F.hilbertNorm n u ≤ ‖(F.subspaceEquiv n).symm‖ * ‖u‖` on `F.subspace n`. -/
theorem hilbertNorm_le_opNorm_symm_mul_norm (n : ℕ) (u : F.subspace n) :
    F.hilbertNorm n u ≤
      ‖((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n)‖ * ‖u‖ :=
  ((F.subspaceEquiv n).symm : F.subspace n →L[ℝ] F.hilbertSubspace n).le_opNorm u
end FiltrationSpaces

section FiniteRankApproximation
variable {X : Type v} {Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : BrowderTonFiltration Y)

/-- Continuous linear map $H_n \toL[\mathbb{R}] X$ given by $h \mapsto i(j(h))$. -/
noncomputable def hilbertToTargetCLM (i : Y →L[ℝ] X) (n : ℕ) : F.hilbertSubspace n →L[ℝ] X :=
  i.comp (F.embed.comp (F.hilbertSubspace n).subtypeL)
@[simp, grind =] theorem hilbertToTargetCLM_apply (i : Y →L[ℝ] X) (n : ℕ)
    (h : F.hilbertSubspace n) : F.hilbertToTargetCLM i n h = i (F.embed (h : F.H)) := rfl

/-- Riesz representative in `F.hilbertSubspace n` of `xstar ∘ i ∘ embed`, bundled as
`StrongDual ℝ X →L[ℝ] F.hilbertSubspace n`. -/
noncomputable def approxDualHilbert (i : Y →L[ℝ] X) (n : ℕ) :
    StrongDual ℝ X →L[ℝ] F.hilbertSubspace n :=
  LinearMap.mkContinuous
    { toFun := fun xstar ↦ (InnerProductSpace.toDual ℝ (F.hilbertSubspace n)).symm
        (xstar.comp (F.hilbertToTargetCLM i n))
      map_add' := fun _ _ ↦ by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun _ _ ↦ by rw [ContinuousLinearMap.smul_comp, map_smul]; rfl }
    ‖F.hilbertToTargetCLM i n‖ fun xstar ↦ by
      change ‖(InnerProductSpace.toDual ℝ (F.hilbertSubspace n)).symm
        (xstar.comp (F.hilbertToTargetCLM i n))‖ ≤ ‖F.hilbertToTargetCLM i n‖ * ‖xstar‖
      rw [LinearIsometryEquiv.norm_map, mul_comm]
      exact xstar.opNorm_comp_le (F.hilbertToTargetCLM i n)
theorem approxDualHilbert_apply (i : Y →L[ℝ] X) (n : ℕ) (xstar : StrongDual ℝ X) :
    F.approxDualHilbert i n xstar = (InnerProductSpace.toDual ℝ (F.hilbertSubspace n)).symm
      (xstar.comp (F.hilbertToTargetCLM i n)) := rfl
@[grind =] theorem inner_approxDualHilbert (i : Y →L[ℝ] X) (n : ℕ) (xstar : StrongDual ℝ X)
    (h : F.hilbertSubspace n) :
    inner ℝ (F.approxDualHilbert i n xstar) h = xstar (i (F.embed (h : F.H))) := by
  rw [approxDualHilbert_apply, InnerProductSpace.toDual_symm_apply]; rfl

/-- Finite-rank approximation $\hat{x}_n \in Y_n$ of `xstar : StrongDual ℝ X` along `i`, bundled as
`StrongDual ℝ X →L[ℝ] F.subspace n`. -/
noncomputable def approxDual (i : Y →L[ℝ] X) (n : ℕ) : StrongDual ℝ X →L[ℝ] F.subspace n :=
  (F.subspaceEquiv n).toContinuousLinearMap.comp (F.approxDualHilbert i n)
theorem approxDual_def (i : Y →L[ℝ] X) (n : ℕ) :
    F.approxDual i n =
      (F.subspaceEquiv n).toContinuousLinearMap.comp (F.approxDualHilbert i n) := rfl
@[grind =] theorem approxDual_apply_eq_subspaceEquiv (i : Y →L[ℝ] X) (n : ℕ)
    (xstar : StrongDual ℝ X) :
    F.approxDual i n xstar = F.subspaceEquiv n (F.approxDualHilbert i n xstar) := rfl
@[simp, grind =] theorem subspaceEquiv_symm_approxDual (i : Y →L[ℝ] X) (n : ℕ)
    (xstar : StrongDual ℝ X) :
    (F.subspaceEquiv n).symm (F.approxDual i n xstar) = F.approxDualHilbert i n xstar :=
  (F.subspaceEquiv n).symm_apply_apply _

/-- **Fundamental pairing identity**: `F.hilbertInner n (F.approxDual i n xstar) y = xstar (i y.1)`.
-/
@[simp, grind =] theorem hilbertInner_approxDual (i : Y →L[ℝ] X) (n : ℕ) (xstar : StrongDual ℝ X)
    (y : F.subspace n) : F.hilbertInner n (F.approxDual i n xstar) y = xstar (i (y : Y)) := by
  rw [F.hilbertInner_def, subspaceEquiv_symm_approxDual, inner_approxDualHilbert,
    embed_coe_subspaceEquiv_symm]
@[simp, grind =] theorem hilbertInner_approxDual_right (i : Y →L[ℝ] X) (n : ℕ) (y : F.subspace n)
    (xstar : StrongDual ℝ X) : F.hilbertInner n y (F.approxDual i n xstar) = xstar (i (y : Y)) := by
  rw [hilbertInner_comm, hilbertInner_approxDual]

/-- **Orthonormal basis expansion in `F.subspace n`** for `F.approxDual i n xstar`. -/
theorem approxDual_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (i : Y →L[ℝ] X) (n : ℕ)
    (b : OrthonormalBasis ι ℝ (F.hilbertSubspace n)) (xstar : StrongDual ℝ X) :
    F.approxDual i n xstar =
      ∑ k : ι, xstar (i (F.embed (b k : F.H))) • F.subspaceEquiv n (b k) := by
  rw [approxDual_apply_eq_subspaceEquiv]
  conv_lhs => rw [(b.sum_repr' (F.approxDualHilbert i n xstar)).symm]
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, real_inner_comm, inner_approxDualHilbert]

/-- **Orthonormal basis sum formula in `Y`** for `(F.approxDual i n xstar : Y)`. -/
theorem coe_approxDual_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (i : Y →L[ℝ] X) (n : ℕ)
    (b : OrthonormalBasis ι ℝ (F.hilbertSubspace n)) (xstar : StrongDual ℝ X) :
    (F.approxDual i n xstar : Y) =
      ∑ k : ι, xstar (i (F.embed (b k : F.H))) • F.embed (b k : F.H) := by
  rw [F.approxDual_eq_sum_orthonormalBasis i n b xstar, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [SetLike.val_smul, coe_subspaceEquiv_apply]

/-- Weak*-to-norm continuity of `F.approxDual i n` on `WeakDual ℝ X`. -/
theorem continuous_approxDual_weakDual (i : Y →L[ℝ] X) (n : ℕ) :
    Continuous (fun w : WeakDual ℝ X ↦ F.approxDual i n (WeakDual.toStrongDual w)) := by
  classical
  let b := stdOrthonormalBasis ℝ (F.hilbertSubspace n)
  have heq : (fun w : WeakDual ℝ X ↦ F.approxDual i n (WeakDual.toStrongDual w)) = fun w ↦
      ∑ k ∈ Finset.univ, w (i (F.embed (b k : F.H))) • F.subspaceEquiv n (b k) := by
    ext w : 1; exact F.approxDual_eq_sum_orthonormalBasis i n b (WeakDual.toStrongDual w)
  rw [heq]
  have hsum (s : Finset (Fin (Module.finrank ℝ (F.hilbertSubspace n)))) :
      Continuous (fun w : WeakDual ℝ X ↦
        ∑ k ∈ s, w (i (F.embed (b k : F.H))) • F.subspaceEquiv n (b k)) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((WeakDual.eval_continuous (i (F.embed (b a : F.H)))).smul continuous_const).add ih
  exact hsum Finset.univ

/-- Weak* convergence in `WeakDual ℝ X` implies norm convergence under `F.approxDual i n`. -/
theorem tendsto_approxDual_of_tendsto_weakDual {α : Type*} {l : Filter α}
    (i : Y →L[ℝ] X) (n : ℕ) {xstar : α → StrongDual ℝ X} {f : StrongDual ℝ X}
    (h : Tendsto (fun m ↦ StrongDual.toWeakDual (xstar m)) l (𝓝 (StrongDual.toWeakDual f))) :
    Tendsto (fun m ↦ F.approxDual i n (xstar m)) l (𝓝 (F.approxDual i n f)) :=
  ((F.continuous_approxDual_weakDual i n).tendsto (StrongDual.toWeakDual f)).comp h

/-- Hilbert-norm operator bound
`F.hilbertNorm n (F.approxDual i n xstar) ≤ ‖i‖ * ‖F.embed‖ * ‖xstar‖`. -/
theorem hilbertNorm_approxDual_le (i : Y →L[ℝ] X) (n : ℕ) (xstar : StrongDual ℝ X) :
    F.hilbertNorm n (F.approxDual i n xstar) ≤ ‖i‖ * ‖F.embed‖ * ‖xstar‖ := by
  rw [F.hilbertNorm_def, subspaceEquiv_symm_approxDual, approxDualHilbert_apply,
    LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (norm_nonneg i) (norm_nonneg F.embed)) (norm_nonneg xstar)) fun h ↦ ?_
  calc
    ‖xstar (i (F.embed (h : F.H)))‖ ≤ ‖xstar‖ * ‖i (F.embed (h : F.H))‖ := xstar.le_opNorm _
    _ ≤ ‖xstar‖ * (‖i‖ * (‖F.embed‖ * ‖(h : F.H)‖)) :=
      mul_le_mul_of_nonneg_left ((i.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (F.embed.le_opNorm _) (norm_nonneg i))) (norm_nonneg xstar)
    _ = ‖i‖ * ‖F.embed‖ * ‖xstar‖ * ‖h‖ := by rw [Submodule.norm_coe]; ring

/-- Finite-rank multivalued approximation $T_n(y) = \{\hat{x}_n \mid x^* \in T(y)\} \subseteq Y_n$.
-/
noncomputable def approxMap (i : Y →L[ℝ] X) (n : ℕ) (T : Y → Set (StrongDual ℝ X)) (y : Y) :
    Set (F.subspace n) := F.approxDual i n '' T y
theorem approxMap_def (i : Y →L[ℝ] X) (n : ℕ) (T : Y → Set (StrongDual ℝ X)) :
    F.approxMap i n T = fun y ↦ F.approxDual i n '' T y := rfl
theorem approxMap_apply (i : Y →L[ℝ] X) (n : ℕ) (T : Y → Set (StrongDual ℝ X)) (y : Y) :
    F.approxMap i n T y = F.approxDual i n '' T y := rfl
@[simp, grind =] theorem mem_approxMap_iff {i : Y →L[ℝ] X} {n : ℕ}
    {T : Y → Set (StrongDual ℝ X)} {y : Y} {u : F.subspace n} :
    u ∈ F.approxMap i n T y ↔ ∃ xstar ∈ T y, F.approxDual i n xstar = u := Iff.rfl
@[simp, grind =] theorem approxMap_nonempty_iff {i : Y →L[ℝ] X} {n : ℕ}
    {T : Y → Set (StrongDual ℝ X)} {y : Y} :
    (F.approxMap i n T y).Nonempty ↔ (T y).Nonempty := Set.image_nonempty
/-- Convexity of `T y` implies convexity of `F.approxMap i n T y`. -/
theorem convex_approxMap {i : Y →L[ℝ] X} {n : ℕ} {T : Y → Set (StrongDual ℝ X)} {y : Y}
    (hconv : Convex ℝ (T y)) : Convex ℝ (F.approxMap i n T y) :=
  hconv.linear_image (F.approxDual i n).toLinearMap
/-- Monotonicity of `F.approxMap i n T` on `F.subspace n` with respect to `F.hilbertInner n`. -/
theorem hilbertInner_approxMap_sub_nonneg {i : Y →L[ℝ] X} (n : ℕ)
    {T : Y → Set (StrongDual ℝ X)} (hT : IsMonotoneAlong i T) {y₁ y₂ u₁ u₂ : F.subspace n}
    (hu₁ : u₁ ∈ F.approxMap i n T y₁.1) (hu₂ : u₂ ∈ F.approxMap i n T y₂.1) :
    0 ≤ F.hilbertInner n (u₁ - u₂) (y₁ - y₂) := by
  obtain ⟨x₁, hx₁, rfl⟩ := hu₁; obtain ⟨x₂, hx₂, rfl⟩ := hu₂
  rw [← map_sub, hilbertInner_approxDual]; exact hT hx₁ hx₂

/-- Finite-rank approximation $J_n(y) \in Y_n$ of $y \mapsto J(i(y))$ on a smooth normed space. -/
noncomputable def approxDuality [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X) (n : ℕ) (y : Y) :
    F.subspace n := F.approxDual i n (NormedSpace.dualityMap ℝ (i y))
theorem approxDuality_def [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X) (n : ℕ) :
    F.approxDuality i n = fun y ↦ F.approxDual i n (NormedSpace.dualityMap ℝ (i y)) := rfl
@[grind =] theorem approxDuality_apply [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X) (n : ℕ)
    (y : Y) : F.approxDuality i n y = F.approxDual i n (NormedSpace.dualityMap ℝ (i y)) := rfl
@[simp, grind =] theorem approxDuality_zero [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X) (n : ℕ) :
    F.approxDuality i n 0 = 0 := by
  rw [approxDuality_apply, map_zero, NormedSpace.dualityMap_zero, map_zero]
@[simp, grind =] theorem hilbertInner_approxDuality [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X)
    (n : ℕ) (y : Y) (v : F.subspace n) :
    F.hilbertInner n (F.approxDuality i n y) v = NormedSpace.dualityMap ℝ (i y) (i (v : Y)) :=
  F.hilbertInner_approxDual i n _ v
/-- Norm-to-norm continuity of `F.approxDuality i n : Y → F.subspace n` on any smooth real normed
space `X`. -/
theorem continuous_approxDuality [NormedSpace.IsSmoothNorm X] (i : Y →L[ℝ] X) (n : ℕ) :
    Continuous (F.approxDuality i n) := by
  have hdemicont : Continuous (fun x : X ↦ StrongDual.toWeakDual (NormedSpace.dualityMap ℝ x)) := by
    simpa only [NormedSpace.dualityMapP_two] using
      NormedSpace.continuous_toWeakDual_dualityMapP (E := X) one_lt_two
  exact (F.continuous_approxDual_weakDual i n).comp (hdemicont.comp i.continuous)
end FiniteRankApproximation
end BrowderTonFiltration

/-! ### Finite-dimensional Brouwer degree transfer and CLE conjugation invariance -/

section FiniteDimBrouwerDegree

/-- Canonical Brouwer topological degree $\deg_B(f, U, p) \in \mathbb{Z}$ on an arbitrary
finite-dimensional real normed space `V`, transferred via `Dynamics.finiteDimEuclideanEquiv V`. -/
noncomputable def finiteDimBrouwerDegree {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V) (U : Set V) (p : V) : ℤ :=
  let e := Dynamics.finiteDimEuclideanEquiv V
  Dynamics.brouwerDegree (e ∘ f ∘ e.symm) (e.symm ⁻¹' U) (e p)
theorem finiteDimBrouwerDegree_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V) (U : Set V) (p : V) :
    finiteDimBrouwerDegree f U p = Dynamics.brouwerDegree
      (Dynamics.finiteDimEuclideanEquiv V ∘ f ∘ (Dynamics.finiteDimEuclideanEquiv V).symm)
      ((Dynamics.finiteDimEuclideanEquiv V).symm ⁻¹' U)
      (Dynamics.finiteDimEuclideanEquiv V p) := rfl

/-- `finiteDimBrouwerDegree` satisfies all five Browder Brouwer degree axioms on `V`. -/
theorem isBrouwerDegree_finiteDimBrouwerDegree {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    Dynamics.IsBrouwerDegree (finiteDimBrouwerDegree (V := V)) :=
  PaperLib.Dynamics.isBrouwerDegree_map_continuousLinearEquiv
    Dynamics.BrouwerDegreeTheory.isBrouwerDegree_deg (Dynamics.finiteDimEuclideanEquiv V).symm

/-- Explicit `Dynamics.BrouwerDegreeTheory V` structure induced by `finiteDimBrouwerDegree`. -/
@[instance_reducible]
noncomputable def finiteDimBrouwerDegreeTheory (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Dynamics.BrouwerDegreeTheory V :=
  Dynamics.BrouwerDegreeTheory.ofIsBrouwerDegree
    (finiteDimBrouwerDegree (V := V)) isBrouwerDegree_finiteDimBrouwerDegree
@[simp, grind =] theorem finiteDimBrouwerDegreeTheory_deg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : V → V) (U : Set V) (p : V) :
    (finiteDimBrouwerDegreeTheory V).deg f U p = finiteDimBrouwerDegree f U p := rfl

section SingleFiniteDimSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Identification of `finiteDimBrouwerDegree` with `Dynamics.finiteDimFixedPointIndex`. -/
theorem finiteDimBrouwerDegree_eq_finiteDimFixedPointIndex (f : V → V) (U : Set V) (p : V) :
    finiteDimBrouwerDegree f U p =
      Dynamics.finiteDimFixedPointIndex
        (Dynamics.displacementMap (Dynamics.affineShift f p)) U := by
  let e := Dynamics.finiteDimEuclideanEquiv V
  rw [finiteDimBrouwerDegree_def, Dynamics.brouwerDegree_euclideanSpace_eq,
    Dynamics.brouwerTopologicalDegree_euclideanSpace_apply, Dynamics.finiteDimFixedPointIndex_def,
    Dynamics.indexComapHomeomorph_apply]
  refine Dynamics.euclideanFixedPointIndex_congr_eqOn fun z _ ↦ ?_
  change z - (e (f (e.symm z)) - e p) = e (e.symm z - (f (e.symm z) - p))
  rw [map_sub, map_sub, e.apply_symm_apply]

/-- **CLE conjugation invariance of `finiteDimBrouwerDegree`** into `EuclideanSpace ℝ (Fin d)`. -/
theorem finiteDimBrouwerDegree_eq_of_cle {d : ℕ} (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {f : V → V} {U : Set V} {p : V} (ht : Dynamics.IsAdmissibleTriple f U p) :
    finiteDimBrouwerDegree f U p =
      Dynamics.brouwerDegree (e ∘ f ∘ e.symm) (e.symm ⁻¹' U) (e p) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hadm_idx : Dynamics.IsIterateAdmissiblePair 1
      (Dynamics.displacementMap (Dynamics.affineShift f p)) U := by
    rw [Dynamics.isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair,
      Dynamics.displacementMap_involutive]; exact ht.isDegreeAdmissiblePair_affineShift
  rw [finiteDimBrouwerDegree_eq_finiteDimFixedPointIndex,
    Dynamics.finiteDimFixedPointIndex_eq_of_cle e hadm_idx,
    Dynamics.brouwerDegree_euclideanSpace_eq,
    Dynamics.brouwerTopologicalDegree_euclideanSpace_apply]
  exact Dynamics.euclideanFixedPointIndex_congr_eqOn fun z _ ↦ by
    simp only [Dynamics.displacementMap_apply, Dynamics.affineShift_apply, Function.comp_apply,
      map_sub, e.apply_symm_apply]

/-- Closure congruence for `finiteDimBrouwerDegree`. -/
theorem finiteDimBrouwerDegree_congr_closure {f g : V → V} {U : Set V} {p : V}
    (hfg : Set.EqOn f g (closure U)) :
    finiteDimBrouwerDegree f U p = finiteDimBrouwerDegree g U p :=
  isBrouwerDegree_finiteDimBrouwerDegree.1 hfg
@[simp, grind =] theorem finiteDimBrouwerDegree_empty (f : V → V) (p : V) :
    finiteDimBrouwerDegree f (∅ : Set V) p = 0 :=
  @Dynamics.brouwerDegree_empty V _ _ (finiteDimBrouwerDegreeTheory V) f p
/-- Normalization `finiteDimBrouwerDegree id U p = 1` for `p ∈ U`. -/
theorem finiteDimBrouwerDegree_id {U : Set V} {p : V} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hp : p ∈ U) : finiteDimBrouwerDegree id U p = 1 :=
  isBrouwerDegree_finiteDimBrouwerDegree.2.2.1 hUo hUb hp
/-- Kronecker solution existence for `finiteDimBrouwerDegree`. -/
theorem exists_mem_and_eq_of_finiteDimBrouwerDegree_ne_zero {f : V → V} {U : Set V} {p : V}
    (ht : Dynamics.IsAdmissibleTriple f U p) (hne : finiteDimBrouwerDegree f U p ≠ 0) :
    ∃ x ∈ U, f x = p :=
  @Dynamics.exists_mem_and_eq_of_brouwerDegree_ne_zero V _ _ (finiteDimBrouwerDegreeTheory V)
    f U p ht.isOpen ht.isBounded ht.continuousOn ht.notMem_image_frontier hne
/-- Domain excision for `finiteDimBrouwerDegree`. -/
theorem finiteDimBrouwerDegree_excision {f : V → V} {U W : Set V} {p : V}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hWo : IsOpen W) (hWU : W ⊆ U) (hp : p ∉ f '' (closure U \ W)) :
    finiteDimBrouwerDegree f U p = finiteDimBrouwerDegree f W p :=
  @Dynamics.brouwerDegree_excision V _ _ (finiteDimBrouwerDegreeTheory V) f U W p
    hUo hUb hf hWo hWU hp
/-- Homotopy invariance for `finiteDimBrouwerDegree` along any admissible homotopy. -/
theorem finiteDimBrouwerDegree_homotopy_invariant {H : ℝ → V → V} {U : Set V} {y : ℝ → V}
    (hH : Dynamics.IsAdmissibleHomotopy H U y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    finiteDimBrouwerDegree (H t) U (y t) = finiteDimBrouwerDegree (H 0) U (y 0) :=
  isBrouwerDegree_finiteDimBrouwerDegree.2.2.2.2 hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 hH.2.2.2.2 t ht
/-- Poincaré–Bohl / Rouché boundary perturbation stability for `finiteDimBrouwerDegree`. -/
theorem finiteDimBrouwerDegree_eq_of_norm_sub_lt_on_frontier {f g : V → V} {U : Set V} {p : V}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U)) (hfr : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x - p‖) :
    finiteDimBrouwerDegree f U p = finiteDimBrouwerDegree g U p :=
  (@Dynamics.brouwerDegree_eq_of_norm_sub_lt_on_frontier V _ _ (finiteDimBrouwerDegreeTheory V)
    f g U p hUo hUb hf hg hfr).symm
/-- Translation invariance `finiteDimBrouwerDegree f U p = finiteDimBrouwerDegree (f · - p) U 0`. -/
theorem finiteDimBrouwerDegree_eq_sub_zero {f : V → V} {U : Set V} {p : V}
    (ht : Dynamics.IsAdmissibleTriple f U p) :
    finiteDimBrouwerDegree f U p = finiteDimBrouwerDegree (fun x ↦ f x - p) U 0 :=
  (@Dynamics.brouwerDegreeZero_affineShift V _ _ (finiteDimBrouwerDegreeTheory V)
    f U p ht.isOpen ht.isBounded ht.continuousOn ht.notMem_image_frontier).symm
end SingleFiniteDimSpace

/-- Agreement of `finiteDimBrouwerDegree` with `Dynamics.brouwerDegree` on
`EuclideanSpace ℝ (Fin d)` for admissible triples. -/
theorem finiteDimBrouwerDegree_euclideanSpace_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    (ht : Dynamics.IsAdmissibleTriple f U p) :
    finiteDimBrouwerDegree f U p = Dynamics.brouwerDegree f U p := by
  have heq := finiteDimBrouwerDegree_eq_of_cle (ContinuousLinearEquiv.refl ℝ _) ht
  simpa [show ((ContinuousLinearEquiv.refl ℝ _) ∘ f ∘ (ContinuousLinearEquiv.refl ℝ _).symm) = f
    from rfl] using heq

/-- **CLE conjugation invariance between any two finite-dimensional real normed spaces**. -/
theorem finiteDimBrouwerDegree_eq_of_cle_between {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (e : V₁ ≃L[ℝ] V₂) {f : V₁ → V₁} {U : Set V₁} {p : V₁}
    (ht : Dynamics.IsAdmissibleTriple f U p) :
    finiteDimBrouwerDegree f U p =
      finiteDimBrouwerDegree (e ∘ f ∘ e.symm) (e.symm ⁻¹' U) (e p) := by
  rw [finiteDimBrouwerDegree_eq_of_cle (e.trans (Dynamics.finiteDimEuclideanEquiv V₂)) ht,
    finiteDimBrouwerDegree_def]; congr 1

/-- **Retraction-suspension invariance of `finiteDimBrouwerDegree`**. -/
theorem finiteDimBrouwerDegree_retraction_suspension {V₀ V₁ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    (ι : V₀ →L[ℝ] V₁) (P : V₁ →L[ℝ] V₀) (hPι : ∀ u : V₀, P (ι u) = u)
    {U₁ : Set V₁} (hU₁_open : IsOpen U₁) (hU₁_bdd : Bornology.IsBounded U₁)
    {g : V₁ → V₀} (hg : ContinuousOn g (closure U₁))
    (hfr : (0 : V₁) ∉ (fun x : V₁ ↦ ι (g x) + (x - ι (P x))) '' frontier U₁) :
    Dynamics.IsAdmissibleTriple (g ∘ ι) (ι ⁻¹' U₁) 0 ∧
      finiteDimBrouwerDegree (fun x : V₁ ↦ ι (g x) + (x - ι (P x))) U₁ 0 =
        finiteDimBrouwerDegree (g ∘ ι) (ι ⁻¹' U₁) 0 := by
  have : ProperSpace V₀ := FiniteDimensional.proper ℝ V₀
  have : ProperSpace V₁ := FiniteDimensional.proper ℝ V₁
  let S : V₁ → V₁ := fun x ↦ ι (g x) + (x - ι (P x))
  have hadmS : Dynamics.IsAdmissibleTriple S U₁ 0 :=
    ⟨hU₁_open, hU₁_bdd, (ι.continuous.comp_continuousOn hg).add
      (continuousOn_id.sub (ι.continuous.comp P.continuous).continuousOn), hfr⟩
  have hcl_pre : closure (ι ⁻¹' U₁) ⊆ ι ⁻¹' closure U₁ := ι.continuous.closure_preimage_subset U₁
  have hadm₀ : Dynamics.IsAdmissibleTriple (g ∘ ι) (ι ⁻¹' U₁) 0 := by
    refine ⟨hU₁_open.preimage ι.continuous, ?_, hg.comp ι.continuous.continuousOn hcl_pre, ?_⟩
    · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V₁)).mp hU₁_bdd
      rw [Metric.isBounded_iff_subset_closedBall (0 : V₀)]
      refine ⟨‖P‖ * R, fun u hu ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hιu : ‖ι u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
      exact (hPι u ▸ P.le_opNorm (ι u)).trans (mul_le_mul_of_nonneg_left hιu (norm_nonneg P))
    · rintro ⟨u, hu_fr, hgu⟩
      have hgu0 : g (ι u) = 0 := hgu
      have hSu : S (ι u) = 0 := by simp [S, hgu0, hPι u]
      have hnot_in : ι u ∉ U₁ := by
        have hnot := hu_fr.2; rwa [(hU₁_open.preimage ι.continuous).interior_eq] at hnot
      exact hfr ⟨ι u, ⟨hcl_pre hu_fr.1, by rwa [hU₁_open.interior_eq]⟩, hSu⟩
  refine ⟨hadm₀, ?_⟩
  rw [finiteDimBrouwerDegree_eq_finiteDimFixedPointIndex,
    finiteDimBrouwerDegree_eq_finiteDimFixedPointIndex]
  let f₁ : V₁ → V₀ := fun x ↦ P x - g x
  have hcomp₁ : (ι ∘ f₁) = Dynamics.displacementMap (Dynamics.affineShift S 0) := by
    ext x; simp only [Function.comp_apply, f₁, Dynamics.displacementMap_apply,
      Dynamics.affineShift_apply, sub_zero, S, map_sub]; abel
  have hcomp₂ : (f₁ ∘ ι) = Dynamics.displacementMap (Dynamics.affineShift (g ∘ ι) 0) := by
    ext u; simp [Function.comp_apply, f₁, hPι]
  have hidx₁ : Dynamics.IsIterateAdmissiblePair 1 (ι ∘ f₁) U₁ := by
    rw [hcomp₁, Dynamics.isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair,
      Dynamics.displacementMap_involutive]; exact hadmS.isDegreeAdmissiblePair_affineShift
  have hidx₂ : Dynamics.IsIterateAdmissiblePair 1 (f₁ ∘ ι) (ι ⁻¹' U₁) := by
    rw [hcomp₂, Dynamics.isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair,
      Dynamics.displacementMap_involutive]; exact hadm₀.isDegreeAdmissiblePair_affineShift
  have hmaps₁ : MapsTo f₁ (Dynamics.iterateFixedLocus 1 (ι ∘ f₁) U₁) (ι ⁻¹' U₁) := fun x hx ↦ by
    have hfix : ι (f₁ x) = x := hx.1
    change ι (f₁ x) ∈ U₁; rw [hfix]; exact hidx₁.subset hx
  rw [← hcomp₁, ← hcomp₂]
  exact Dynamics.finiteDimFixedPointIndex_comp_eq hidx₁ hidx₂ (P.continuous.continuousOn.sub hg)
    ι.continuous.continuousOn hmaps₁ fun _ hu ↦ hidx₂.subset hu
end FiniteDimBrouwerDegree

/-! ### Concrete infinite-dimensional Browder–Ton filtration and non-vacuity checks -/

section ConcreteWitnesses

/-- The antitone sequence $k \mapsto (k + 1)^{-1}$ in $\mathbb{R}_{\ge 0}$. -/
noncomputable def invSuccNNReal (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) + 1)⁻¹
/-- Antitonicity of `invSuccNNReal`. -/
theorem antitone_invSuccNNReal : Antitone invSuccNNReal := fun _ _ hmn ↦
  inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- Compact injective dense-range diagonal multiplier $(h_k) \mapsto ((k + 1)^{-1} h_k)$ on
$\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def lpTwoCompactDiagCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_invSuccNNReal)
@[simp, grind =] theorem lpTwoCompactDiagCLM_apply (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    lpTwoCompactDiagCLM x k = ((k : ℝ) + 1)⁻¹ * x k := by simp [lpTwoCompactDiagCLM, invSuccNNReal]

/-- Span of the first `n` standard unit vectors in $\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def lpTwoCoordSubspace (n : ℕ) : Submodule ℝ ℓ^2(ℕ, ℝ) :=
  Submodule.span ℝ ((fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) '' (Finset.range n : Set ℕ))

/-- Concrete infinite-dimensional `BrowderTonFiltration` on $\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def lpTwoBrowderTonFiltration : BrowderTonFiltration ℓ^2(ℕ, ℝ) where
  H := ℓ^2(ℕ, ℝ)
  embed := lpTwoCompactDiagCLM
  injective_embed x₁ x₂ h := by
    ext k; have hk := congrArg (fun z : ℓ^2(ℕ, ℝ) ↦ z k) h
    simp only [lpTwoCompactDiagCLM_apply] at hk
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hk
  compact_embed := by
    refine lp.isCompactOperator_diagonalCLM (p := 2) (𝕜 := ℝ) _ ?_
    rw [Nat.cofinite_eq_atTop]
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ ?_
    rw [lp.norm_ofAntitone_apply]; simp [invSuccNNReal, one_div]
  denseRange_embed := by
    rw [Metric.denseRange_iff]; intro y ε hε
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp
      ((lp.hasSum_single ENNReal.ofNat_ne_top y).tendsto_sum_nat)) ε hε
    refine ⟨∑ k ∈ Finset.range n, lp.single 2 k (((k : ℝ) + 1) * y k), ?_⟩
    have himg : lpTwoCompactDiagCLM (∑ k ∈ Finset.range n, lp.single 2 k (((k : ℝ) + 1) * y k)) =
        ∑ k ∈ Finset.range n, lp.single 2 k (y k) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext m
      by_cases hmk : m = k
      · subst hmk; simp [lp.single_apply, inv_mul_cancel_left₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
      · simp [lp.single_apply, hmk]
    rw [himg, dist_comm]; exact hn n le_rfl
  hilbertSubspace := lpTwoCoordSubspace
  hilbertSubspace_zero := by simp [lpTwoCoordSubspace]
  finiteDimensional_hilbertSubspace n :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range n)).image _)
  monotone_hilbertSubspace n :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ n))))
  finrank_succ_le n := by
    let v : ℓ^2(ℕ, ℝ) := lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1
    let S₂ : Submodule ℝ ℓ^2(ℕ, ℝ) := Submodule.span ℝ {v}
    have heq : lpTwoCoordSubspace (n + 1) = lpTwoCoordSubspace n ⊔ S₂ := by
      simp only [lpTwoCoordSubspace, v, S₂, Finset.range_add_one, Finset.coe_insert,
        Set.image_insert_eq, ← Submodule.span_union, Set.singleton_union, sup_comm]
    have : FiniteDimensional ℝ (lpTwoCoordSubspace n) :=
      FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range n)).image _)
    have : FiniteDimensional ℝ S₂ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (lpTwoCoordSubspace n) S₂
    have hle₁ : Module.finrank ℝ S₂ ≤ 1 := by simpa [S₂] using finrank_span_le_card ({v} : Set _)
    rw [heq]; omega
  dense_hilbertSubspace h ε hε := by
    have hsum : Tendsto (fun n ↦
        ∑ k ∈ Finset.range n, h k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) atTop (𝓝 h) :=
      ((lp.hasSum_single ENNReal.ofNat_ne_top h).tendsto_sum_nat).congr fun n ↦
        Finset.sum_congr rfl fun k _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hsum) ε hε
    let u : ℓ^2(ℕ, ℝ) := ∑ k ∈ Finset.range n, h k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1
    have hu : u ∈ lpTwoCoordSubspace n :=
      Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hdist : ‖h - u‖ < ε := by rw [← dist_eq_norm, dist_comm]; exact hn n le_rfl
    exact ⟨n, u, hu, hdist⟩

/-- The constant zero operator `fun _ ↦ {0}` is maximal monotone on any real normed space `X`, yet
its fibers at `0` and any nonzero `x : X` are not disjoint. -/
theorem isMaximalMonotoneOnSpace_const_zero_and_not_disjoint {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsMaximalMonotoneOnSpace (fun _ : X ↦ ({0} : Set (StrongDual ℝ X))) ∧
      (∀ x : X, x ≠ 0 →
        ¬ Disjoint (({0} : Set (StrongDual ℝ X))) (({0} : Set (StrongDual ℝ X)))) := by
  refine ⟨⟨⟨fun _ _ hf _ _ hg ↦ ?_, fun x₀ f₀ hf₀ ↦ ?_⟩, fun _ ↦ Set.singleton_nonempty 0⟩,
    fun _ _ ↦ Set.not_disjoint_iff.mpr ⟨0, rfl, rfl⟩⟩
  · rw [Set.mem_singleton_iff.mp hf, Set.mem_singleton_iff.mp hg, sub_self, zero_apply]
  · rw [Set.mem_singleton_iff]; ext v
    have h1 := hf₀ (y := x₀ + v) (x := 0) rfl
    have h2 := hf₀ (y := x₀ - v) (x := 0) rfl
    simp only [ContinuousLinearMap.id_apply, zero_sub, neg_apply, add_sub_cancel_left,
      sub_sub_cancel_left, map_neg, neg_neg] at h1 h2
    change f₀ v = 0; linarith

/-- Concrete negative witness for `IsUpperSemicontinuousAt` on `ℝ`. -/
theorem not_isUpperSemicontinuousAt_step_real :
    ¬ IsUpperSemicontinuousAt (fun t : ℝ ↦ if t = 0 then ({0} : Set ℝ) else {1}) 0 := by
  intro h
  obtain ⟨δ, hδ, hsub⟩ := h.exists_pos_thickening (ε := (1 / 2 : ℝ)) (by norm_num)
  have hne : δ / 2 ≠ 0 := (half_pos hδ).ne'
  have hmem : (1 : ℝ) ∈ (if δ / 2 = 0 then ({0} : Set ℝ) else {1}) := by simp [hne]
  have hthick := hsub (δ / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith) hmem
  simp only [ite_true, Metric.thickening_singleton, Metric.mem_ball, Real.dist_eq, sub_zero]
    at hthick
  norm_num at hthick

end ConcreteWitnesses

end Papers.arxiv_1805_07335
