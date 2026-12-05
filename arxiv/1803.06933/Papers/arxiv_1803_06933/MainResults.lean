module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Miculescu, Silviu Urziceanu, "The
   canonical projection associated to certain possibly infinite generalized iterated function
   system as a fixed point", arXiv:1803.06933v1, https://arxiv.org/abs/1803.06933. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_06933.OperatorHProperties

/-!
# Main Fixed-Point Theorems and Canonical Projection Identity

This module formalizes Section 4 of `arXiv:1803.06933v1` (Theorem 4.1, Proposition 4.2, and
Proposition 4.3), establishing:
1. Existence, uniqueness, and iterative convergence to the fixed point $\pi_0 \in \mathcal{C}$ of
   $H_{\mathcal{F}}$ under all three contractive regimes (Theorem 4.1).
2. The set invariance $\mathcal{F}_{\mathcal{F}}(\overline{\pi_0(\Omega)}, \dots,
   \overline{\pi_0(\Omega)}) = \overline{\pi_0(\Omega)}$ and the attractor identity
   $\overline{\pi_0(\Omega)} = A_{\mathcal{F}}$ (Proposition 4.2).
3. The inductive prefix-grafting identity $\pi_0(F_\alpha((\Lambda_\varepsilon))) =
   f_\alpha((\pi_0(\Lambda_\varepsilon)))$ and the equality $\pi_0 = \pi$ identifying the
   fixed point of $H_{\mathcal{F}}$ with the canonical projection (Proposition 4.3).

## Main declarations

- `GIFS.existsUnique_fixedPoint_opH`, `GIFS.existsUnique_fixedPoint_and_tendsto_opH`,
  `GIFS.existsUnique_fixedPoint_opH_of_comparison`,
  `GIFS.existsUnique_fixedPoint_opH_of_eLipschitzConst_lt_one`,
  `GIFS.existsUnique_fixedPoint_opH_of_uniformMeirKeeler`,
  `GIFS.existsUnique_fixedPoint_opH_of_finiteMeirKeeler`, `GIFS.fixedPointOpH`,
  `GIFS.opH_fixedPointOpH`, `GIFS.tendsto_presicDiag_opH`,
  `GIFS.tendsto_multiStepTreeIterate_opH`: Theorem 4.1(a) and (b).
- `GIFS.diagFractalOp_closureRangeFixedPoint`,
  `GIFS.closure_range_fixedPointOpH_eq_attractor_of_uniformMeirKeeler`,
  `GIFS.closure_range_fixedPointOpH_eq_attractor_of_comparison`,
  `GIFS.closure_range_fixedPointOpH_eq_compactAttractor_of_finite`: Proposition 4.2 across
  all three regimes (i)–(iii).
- `GIFS.fixedPointOpH_graftSpace`, `GIFS.image_fixedPointOpH_graftSpaceSet`,
  `GIFS.fixedPointOpH_eq_canonicalProj_of_uniformMeirKeeler`,
  `GIFS.fixedPointOpH_eq_canonicalProj_of_comparison`,
  `GIFS.fixedPointOpH_eq_compactCanonicalProj_of_finite`: Proposition 4.3 and its set-level
  Claim (1) across all three regimes (i)–(iii).

## Source correspondence

- `arXiv:1803.06933v1`, Section 4:
  - Theorem 4.1: `GIFS.existsUnique_fixedPoint_opH`,
    `GIFS.existsUnique_fixedPoint_and_tendsto_opH`,
    `GIFS.existsUnique_fixedPoint_opH_of_comparison`,
    `GIFS.existsUnique_fixedPoint_opH_of_eLipschitzConst_lt_one`,
    `GIFS.existsUnique_fixedPoint_opH_of_uniformMeirKeeler`,
    `GIFS.existsUnique_fixedPoint_opH_of_finiteMeirKeeler`, `GIFS.fixedPointOpH`,
    `GIFS.opH_fixedPointOpH`, `GIFS.tendsto_presicDiag_opH`,
    `GIFS.tendsto_multiStepTreeIterate_opH`.
  - Proposition 4.2: `GIFS.diagFractalOp_closureRangeFixedPoint`,
    `GIFS.closure_range_fixedPointOpH_eq_attractor_of_uniformMeirKeeler`,
    `GIFS.closure_range_fixedPointOpH_eq_attractor_of_comparison`,
    `GIFS.closure_range_fixedPointOpH_eq_compactAttractor_of_finite`.
  - Proposition 4.3 & Claim (1): `GIFS.fixedPointOpH_graftSpace`,
    `GIFS.image_fixedPointOpH_graftSpaceSet`,
    `GIFS.fixedPointOpH_eq_canonicalProj_of_uniformMeirKeeler`,
    `GIFS.fixedPointOpH_eq_canonicalProj_of_comparison`,
    `GIFS.fixedPointOpH_eq_compactCanonicalProj_of_finite`.

## Implementation notes

- Completeness of $(X, d)$ (`[CompleteSpace X]`) is included explicitly in Theorem 4.1 (and
  inherited by Propositions 4.2 and 4.3), matching the proof's invocation of Theorem 1.11 via
  Remark 1.5(i) (see `Papers/arxiv-1803.06933/README.md` and `incompleteBinaryGIFS` in
  `Examples.lean`).
- Under Definition 1.4's standing convention (`main.tex`, lines 303–307), the attractor
  $A_{\mathcal{F}}$ belongs to $\mathcal{B}(X)$ (`ClosedBoundeds X`) for general $I$ in regimes
  (i)–(ii) and to $\mathcal{K}(X)$ (`NonemptyCompacts X`) when $I$ is finite in regime (iii).
  Accordingly, Propositions 4.2 and 4.3 hold unconditionally on every nonempty complete metric
  space $(X, d)$ across all three regimes without requiring compactness of $X$; in regime (iii),
  compactness of $\Omega$ ensures $\overline{\pi_0(\Omega)} = \pi_0(\Omega) \in \mathcal{K}(X)$,
  so uniqueness of the fixed point of `compactFractalOp` on $\mathcal{K}(X)$ yields
  $\overline{\pi_0(\Omega)} = A_{\mathcal{F}}$ and $\pi_0 = \pi$ (whereas in the larger space
  $\mathcal{B}(X)$ invoked at `main.tex:1098`, multiple fixed points can exist when $X$ is not
  compact; see `Examples.lean`).
-/

public section

namespace Papers.arxiv_1803_06933

open Set Filter TopologicalSpace Metric ENNReal
open scoped Topology NNReal BoundedContinuousFunction

section MainTheorems

variable {I X : Type*} [MetricSpace X] {m : ℕ}

private instance instNonemptyWeightedCodeSpaceBCF [Nonempty X] {C : ℝ} [Fact (0 < C ∧ C < 1)] :
    Nonempty (WeightedCodeSpace I m C →ᵇ X) :=
  ⟨BoundedContinuousFunction.const _ ‹Nonempty X›.some⟩

/-- **Theorem 4.1 (Core fixed-point theorem for $H_{\mathcal{F}}$)**: whenever
$H_{\mathcal{F}} : \mathcal{C}^m \to \mathcal{C}$ ($m \ge 1$) is multi-step Meir–Keeler on a
nonempty complete metric space $X$, there exists a unique $\pi_0 \in \mathcal{C}$ satisfying
$H_{\mathcal{F}}(\pi_0, \dots, \pi_0) = \pi_0$. -/
theorem GIFS.existsUnique_fixedPoint_opH [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C))) :
    ∃! π₀ : WeightedCodeSpace I m C →ᵇ X, F.opH (fun _ ↦ π₀) = π₀ :=
  hMK.existsUnique_isPresicFixedPoint

/-- **Theorem 4.1 (Regime (i))**: existence and uniqueness of the fixed point $\pi_0 \in
\mathcal{C}$ when every $f_i$ is a $\varphi$-contraction for a right-continuous comparison
function $\varphi$. -/
theorem GIFS.existsUnique_fixedPoint_opH_of_comparison [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m) {φ : ℝ → ℝ}
    (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    ∃! π₀ : WeightedCodeSpace I m C →ᵇ X, F.opH (fun _ ↦ π₀) = π₀ :=
  F.existsUnique_fixedPoint_opH (F.isMultiStepMeirKeeler_opH_of_comparison hφ_rc hφ)

/-- **Theorem 4.1 (Regime (i), Lipschitz $< 1$)**: existence and uniqueness of $\pi_0 \in
\mathcal{C}$ when $\sup_{i \in I} \mathrm{lip}(f_i) < 1$. -/
theorem GIFS.existsUnique_fixedPoint_opH_of_eLipschitzConst_lt_one [CompleteSpace X] [Nonempty X]
    [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hlt : (⨆ i : I, Metric.eLipschitzConst (F.map i)) < 1) :
    ∃! π₀ : WeightedCodeSpace I m C →ᵇ X, F.opH (fun _ ↦ π₀) = π₀ :=
  F.existsUnique_fixedPoint_opH (F.isMultiStepMeirKeeler_opH_of_eLipschitzConst_lt_one hlt)

/-- **Theorem 4.1 (Regime (ii))**: existence and uniqueness of $\pi_0 \in \mathcal{C}$ when the
family $(f_i)_{i \in I}$ is uniformly Meir–Keeler. -/
theorem GIFS.existsUnique_fixedPoint_opH_of_uniformMeirKeeler [CompleteSpace X] [Nonempty X]
    [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hUMK : IsUniformlyMeirKeeler F.map) :
    ∃! π₀ : WeightedCodeSpace I m C →ᵇ X, F.opH (fun _ ↦ π₀) = π₀ :=
  F.existsUnique_fixedPoint_opH (F.isMultiStepMeirKeeler_opH_of_uniform hUMK)

/-- **Theorem 4.1 (Regime (iii))**: existence and uniqueness of $\pi_0 \in \mathcal{C}$ when $I$
is finite and every $f_i$ is multi-step Meir–Keeler. -/
theorem GIFS.existsUnique_fixedPoint_opH_of_finiteMeirKeeler [Finite I] [CompleteSpace X]
    [Nonempty X] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    ∃! π₀ : WeightedCodeSpace I m C →ᵇ X, F.opH (fun _ ↦ π₀) = π₀ :=
  F.existsUnique_fixedPoint_opH (F.isMultiStepMeirKeeler_opH_of_finite hMK)

/-- The unique fixed point $\pi_0 \in \mathcal{C}$ of $H_{\mathcal{F}}$ in Theorem 4.1. -/
@[expose] noncomputable def GIFS.fixedPointOpH [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C))) :
    WeightedCodeSpace I m C →ᵇ X :=
  (F.existsUnique_fixedPoint_opH hMK).choose

lemma GIFS.fixedPointOpH_def [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C))) :
    F.fixedPointOpH hMK = (F.existsUnique_fixedPoint_opH hMK).choose := rfl

/-- **Theorem 4.1 (a)**: $H_{\mathcal{F}}(\pi_0, \dots, \pi_0) = \pi_0$. -/
@[simp, grind =] theorem GIFS.opH_fixedPointOpH [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C))) :
    F.opH (fun _ ↦ F.fixedPointOpH hMK) = F.fixedPointOpH hMK :=
  (F.existsUnique_fixedPoint_opH hMK).choose_spec.1

theorem GIFS.eq_fixedPointOpH_of_fixed [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C)))
    {π₀ : WeightedCodeSpace I m C →ᵇ X} (hπ₀ : F.opH (fun _ ↦ π₀) = π₀) :
    π₀ = F.fixedPointOpH hMK :=
  (F.existsUnique_fixedPoint_opH hMK).choose_spec.2 π₀ hπ₀

/-- **Theorem 4.1 (b)**: for every $f \in \mathcal{C}$, the diagonal iterates
$H_{\mathcal{F}}^{[n]}(f, \dots, f)$ converge uniformly to $\pi_0$ as $n \to \infty$. -/
theorem GIFS.tendsto_presicDiag_opH [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C)))
    (f : WeightedCodeSpace I m C →ᵇ X) :
    Tendsto (fun n ↦ (presicDiag (F.opH (C := C)))^[n] f) atTop
      (𝓝 (F.fixedPointOpH hMK)) := by
  have hfp_eq : hMK.isMeirKeelerContraction_presicDiag.fixedPoint = F.fixedPointOpH hMK :=
    F.eq_fixedPointOpH_of_fixed hMK hMK.isMeirKeelerContraction_presicDiag.isFixedPt_fixedPoint
  rw [← hfp_eq]
  exact hMK.tendsto_iterate_presicDiag f

/-- **Theorem 4.1 (b, explicit $H_{\mathcal{F}}^{[n]}$ tree-iterate form)**: for every
$f \in \mathcal{C}$, $H_{\mathcal{F}}^{[n]}(f, \dots, f) \to \pi_0$ uniformly as $n \to \infty$. -/
theorem GIFS.tendsto_multiStepTreeIterate_opH [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : IsMultiStepMeirKeeler (F.opH (C := C)))
    (f : WeightedCodeSpace I m C →ᵇ X) :
    Tendsto (fun n ↦ multiStepTreeIterate (F.opH (C := C)) n (iteratedProductConst m n f)) atTop
      (𝓝 (F.fixedPointOpH hMK)) := by
  simp_rw [multiStepTreeIterate_const]
  exact F.tendsto_presicDiag_opH hMK f

/-- **Theorem 4.1 (Combined statement across regimes (i), (ii), and (iii))**: on a nonempty
complete metric space $(X, d)$ for $m \ge 1$, if (i) every $f_i$ is a $\varphi$-contraction for a
right-continuous comparison function $\varphi$, or (ii) $(f_i)_{i \in I}$ is uniformly
Meir–Keeler, or (iii) $I$ is finite and every $f_i$ is Meir–Keeler, then there exists a unique
$\pi_0 \in \mathcal{C}$ satisfying (a) $H_{\mathcal{F}}(\pi_0, \dots, \pi_0) = \pi_0$ and (b)
$\lim_{n \to \infty} H_{\mathcal{F}}^{[n]}(f, \dots, f) = \pi_0$ for every $f \in \mathcal{C}$. -/
theorem GIFS.existsUnique_fixedPoint_and_tendsto_opH [CompleteSpace X] [Nonempty X] [NeZero m]
    {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hcond :
      (∃ φ : ℝ → ℝ, IsRightContComparisonFunction φ ∧
        ∀ (i : I) (x y : Fin m → X), dist (F.map i x) (F.map i y) ≤ φ (dist x y)) ∨
      IsUniformlyMeirKeeler F.map ∨
      (Finite I ∧ ∀ i : I, IsMultiStepMeirKeeler (F.map i))) :
    ∃! π₀ : WeightedCodeSpace I m C →ᵇ X,
      F.opH (fun _ ↦ π₀) = π₀ ∧
      ∀ f : WeightedCodeSpace I m C →ᵇ X,
        Tendsto (fun n ↦ multiStepTreeIterate (F.opH (C := C)) n (iteratedProductConst m n f))
          atTop (𝓝 π₀) := by
  have hMK : IsMultiStepMeirKeeler (F.opH (C := C)) := by
    rcases hcond with ⟨φ, hφ_rc, hφ⟩ | hUMK | ⟨hfin, hMK_i⟩
    · exact F.isMultiStepMeirKeeler_opH_of_rightCont hφ_rc hφ
    · exact F.isMultiStepMeirKeeler_opH_of_uniform hUMK
    · have := hfin
      exact F.isMultiStepMeirKeeler_opH_of_finite hMK_i
  refine ⟨F.fixedPointOpH hMK, ⟨F.opH_fixedPointOpH hMK, F.tendsto_multiStepTreeIterate_opH hMK⟩,
    fun π₁ h₁ ↦ F.eq_fixedPointOpH_of_fixed hMK h₁.1⟩

/-- The closed bounded subset $\overline{\pi_0(\Omega)} \in \mathcal{B}(X)$ associated to any
continuous map $\pi_0 \in \mathcal{C}$ when $I$ is nonempty. -/
@[expose] def GIFS.closureRangeClosedBounded [Nonempty I] {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (_F : GIFS I X m) (π₀ : WeightedCodeSpace I m C →ᵇ X) : ClosedBoundeds X where
  carrier := closure (Set.range π₀)
  isClosedBounded' := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hne : (Set.range π₀).Nonempty := ⟨π₀ (WeightedCodeSpace.const m C i₀), mem_range_self _⟩
    exact isClosedBounded_iff.mpr ⟨hne.closure, isClosed_closure, π₀.isBounded_range.closure⟩

@[simp, norm_cast, grind =] lemma GIFS.coe_closureRangeClosedBounded [Nonempty I] {C : ℝ}
    [Fact (0 < C ∧ C < 1)] (F : GIFS I X m) (π₀ : WeightedCodeSpace I m C →ᵇ X) :
    (F.closureRangeClosedBounded π₀ : Set X) = closure (Set.range π₀) := rfl

/-- **Proposition 4.2 (Invariance identity (1))**: for any fixed point $\pi_0 \in \mathcal{C}$ of
$H_{\mathcal{F}}$, the closure $\overline{\pi_0(\Omega)} \in \mathcal{B}(X)$ satisfies
$\mathcal{F}_{\mathcal{F}}(\overline{\pi_0(\Omega)}, \dots, \overline{\pi_0(\Omega)}) =
\overline{\pi_0(\Omega)}$. -/
theorem GIFS.diagFractalOp_closureRangeFixedPoint [Nonempty I] {C : ℝ}
    [Fact (0 < C ∧ C < 1)] (F : GIFS I X m) {π₀ : WeightedCodeSpace I m C →ᵇ X}
    (hπ₀ : F.opH (fun _ ↦ π₀) = π₀) :
    F.diagFractalOp (F.closureRangeClosedBounded π₀) = F.closureRangeClosedBounded π₀ := by
  ext z
  change z ∈ (F.diagFractalOp (F.closureRangeClosedBounded π₀) : Set X) ↔
    z ∈ (F.closureRangeClosedBounded π₀ : Set X)
  rw [F.coe_diagFractalOp, F.coe_closureRangeClosedBounded]
  have hrange_eq : Set.range π₀ = Dynamics.diagUnionMap F.map (Set.range π₀) := by
    ext y
    constructor
    · rintro ⟨α, rfl⟩
      have hα : π₀ α = F.opH (fun _ ↦ π₀) α := congrFun (congrArg DFunLike.coe hπ₀.symm) α
      rw [hα, F.opH_apply]
      exact (Dynamics.mem_diagUnionMap_iff F.map (Set.range π₀) _).mpr
        ⟨α.rootSymbol, fun r ↦ π₀ (α.child r), fun r ↦ mem_range_self _, rfl⟩
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := (Dynamics.mem_diagUnionMap_iff F.map (Set.range π₀) y).mp hy
      choose β hβ using hx
      refine ⟨WeightedCodeSpace.consSpace i β, ?_⟩
      have hα : π₀ (WeightedCodeSpace.consSpace i β) =
          F.opH (fun _ ↦ π₀) (WeightedCodeSpace.consSpace i β) :=
        congrFun (congrArg DFunLike.coe hπ₀.symm) _
      rw [hα, F.opH_apply, WeightedCodeSpace.rootSymbol_consSpace]
      congr 1
      ext r
      rw [WeightedCodeSpace.child_consSpace, hβ r]
  have hclos_eq :
      closure (Dynamics.diagUnionMap F.map (closure (Set.range π₀))) =
        closure (Dynamics.diagUnionMap F.map (Set.range π₀)) := by
    refine le_antisymm ?_ (closure_mono ?_)
    · refine closure_minimal ?_ isClosed_closure
      intro y hy
      obtain ⟨i, x, hx, rfl⟩ :=
        (Dynamics.mem_diagUnionMap_iff F.map (closure (Set.range π₀)) y).mp hy
      have hx_mem : x ∈ closure (Set.pi Set.univ (fun _ : Fin m ↦ Set.range π₀)) := by
        rw [closure_pi_set]
        exact fun r _ ↦ hx r
      have himg := image_closure_subset_closure_image (F.continuous_map i)
        (mem_image_of_mem _ hx_mem)
      refine closure_mono ?_ himg
      rintro _ ⟨w, hw, rfl⟩
      exact (Dynamics.mem_diagUnionMap_iff F.map (Set.range π₀) _).mpr
        ⟨i, w, fun r ↦ hw r trivial, rfl⟩
    · intro y hy
      obtain ⟨i, x, hx, rfl⟩ := (Dynamics.mem_diagUnionMap_iff F.map (Set.range π₀) y).mp hy
      exact (Dynamics.mem_diagUnionMap_iff F.map (closure (Set.range π₀)) _).mpr
        ⟨i, x, fun r ↦ subset_closure (hx r), rfl⟩
  rw [hclos_eq, ← hrange_eq]

/-- **Proposition 4.2 (Uniform Meir–Keeler case (ii))**:
$\overline{\pi_0(\Omega)} = A_{\mathcal{F}}$. -/
theorem GIFS.closure_range_fixedPointOpH_eq_attractor_of_uniformMeirKeeler [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hUMK : IsUniformlyMeirKeeler F.map) :
    closure (Set.range (F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_uniform (C := C) hUMK))) =
      (F.attractor hUMK : Set X) :=
  congrArg SetLike.coe (F.eq_attractor_of_fixed hUMK
    (F.diagFractalOp_closureRangeFixedPoint
      (F.opH_fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_uniform (C := C) hUMK))))

/-- **Proposition 4.2 (Comparison-function case (i))**:
$\overline{\pi_0(\Omega)} = A_{\mathcal{F}}$. -/
theorem GIFS.closure_range_fixedPointOpH_eq_attractor_of_comparison [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    closure (Set.range
        (F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_comparison (C := C) hφ_rc hφ))) =
      (F.attractor (isUniformlyMeirKeeler_of_isRightContComparisonFunction hφ_rc hφ) : Set X) :=
  congrArg SetLike.coe (F.eq_attractor_of_fixed _
    (F.diagFractalOp_closureRangeFixedPoint
      (F.opH_fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_comparison (C := C) hφ_rc hφ))))

/-- **Proposition 4.2 (Unconditional finite Meir–Keeler case (iii) on $\mathcal{K}(X)$)**: on any
nonempty complete metric space $X$ (without requiring $X$ to be compact),
$\overline{\pi_0(\Omega)} = \pi_0(\Omega) = A_{\mathcal{F}}$ where $A_{\mathcal{F}} \in
\mathcal{K}(X)$ is the unique compact attractor of `compactFractalOp`. -/
theorem GIFS.closure_range_fixedPointOpH_eq_compactAttractor_of_finite [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    closure (Set.range
        (F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_finite (C := C) hMK))) =
      (F.compactAttractor hMK : Set X) := by
  let π₀ := F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_finite (C := C) hMK)
  have : CompactSpace (WeightedCodeSpace I m C) := WeightedCodeSpace.compactSpace_of_finite
  have hcomp : IsCompact (Set.range π₀) := isCompact_range π₀.continuous
  let K₀ : NonemptyCompacts X := ⟨⟨Set.range π₀, hcomp⟩, Set.range_nonempty π₀⟩
  have hK₀_cb : K₀.toClosedBoundeds = F.closureRangeClosedBounded π₀ := by
    ext z
    change z ∈ (K₀ : Set X) ↔ z ∈ closure (Set.range π₀)
    rw [hcomp.isClosed.closure_eq]
    rfl
  have hfix_K₀ : F.compactFractalOp (fun _ ↦ K₀) = K₀ := by
    refine NonemptyCompacts.toClosedBoundeds_injective ?_
    rw [← F.fractalOp_toClosedBoundeds]
    simp_rw [hK₀_cb]
    exact F.diagFractalOp_closureRangeFixedPoint
      (F.opH_fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_finite (C := C) hMK))
  have hK₀_eq : K₀ = F.compactAttractor hMK := F.eq_compactAttractor_of_fixed hMK hfix_K₀
  change closure (Set.range π₀) = (F.compactAttractor hMK : Set X)
  rw [hcomp.isClosed.closure_eq, ← hK₀_eq]
  rfl

/-- **Proposition 4.3 (Pointwise inductive grafting identity)**: for any fixed point
$\pi_0 \in \mathcal{C}$ of $H_{\mathcal{F}}$, any $k \in \mathbb{N}$, any $\alpha \in
{}_k\Omega(I, m)$, and any $(\beta_\varepsilon) \in \Omega^{m^k}$,
$\pi_0(F_\alpha((\beta_\varepsilon))) = f_\alpha((\pi_0(\beta_\varepsilon)))$. -/
theorem GIFS.fixedPointOpH_graftSpace {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    {π₀ : WeightedCodeSpace I m C →ᵇ X} (hπ₀ : F.opH (fun _ ↦ π₀) = π₀) :
    ∀ (k : ℕ) (α : Dynamics.CodePrefix I m k)
      (Λ : (Fin k → Fin m) → WeightedCodeSpace I m C),
      π₀ (WeightedCodeSpace.graftSpace α Λ) =
        Dynamics.evalCode F.map α (fun ε ↦ π₀ (Λ ε))
  | 0, _, _ => rfl
  | k + 1, α, Λ => by
    have hfix : π₀ (WeightedCodeSpace.graftSpace α Λ) =
        F.opH (fun _ ↦ π₀) (WeightedCodeSpace.graftSpace α Λ) :=
      congrFun (congrArg DFunLike.coe hπ₀.symm) _
    rw [hfix, F.opH_apply, WeightedCodeSpace.graftSpace_succ,
      WeightedCodeSpace.rootSymbol_consSpace, Dynamics.evalCode_succ]
    congr 1
    ext r
    rw [WeightedCodeSpace.child_consSpace,
      F.fixedPointOpH_graftSpace hπ₀ k (α.child r) (fun ε ↦ Λ (Fin.cons r ε))]

/-- **Proposition 4.3, Claim (1) (Set-level prefix-grafting identity)**: for any fixed point
$\pi_0 \in \mathcal{C}$ of $H_{\mathcal{F}}$, any $k \in \mathbb{N}$, any $\alpha \in
{}_k\Omega(I, m)$, and any family of subsets $\Lambda_1, \dots, \Lambda_{m^k} \subseteq \Omega$,
$\pi_0(F_\alpha(\Lambda_1, \dots, \Lambda_{m^k})) =
f_\alpha(\pi_0(\Lambda_1), \dots, \pi_0(\Lambda_{m^k}))$. -/
theorem GIFS.image_fixedPointOpH_graftSpaceSet {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    {π₀ : WeightedCodeSpace I m C →ᵇ X} (hπ₀ : F.opH (fun _ ↦ π₀) = π₀)
    (k : ℕ) (α : Dynamics.CodePrefix I m k)
    (Λ : (Fin k → Fin m) → Set (WeightedCodeSpace I m C)) :
    π₀ '' WeightedCodeSpace.graftSpaceSet α Λ =
      Dynamics.evalCode F.map α '' Set.pi Set.univ (fun ε ↦ π₀ '' Λ ε) := by
  ext y
  simp only [mem_image, WeightedCodeSpace.mem_graftSpaceSet_iff, Set.mem_pi, mem_univ, forall_const]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨fun ε ↦ π₀ (β ε), fun ε ↦ ⟨β ε, hβ ε, rfl⟩,
      (F.fixedPointOpH_graftSpace hπ₀ k α β).symm⟩
  · rintro ⟨x, hx, rfl⟩
    choose β hβ_mem hβ_eq using hx
    refine ⟨WeightedCodeSpace.graftSpace α β, ⟨β, hβ_mem, rfl⟩, ?_⟩
    rw [F.fixedPointOpH_graftSpace hπ₀ k α β]
    congr 1
    ext ε
    exact hβ_eq ε

/-- **Proposition 4.3 (General form)**: whenever $\overline{\pi_0(\Omega)} = A_{\mathcal{F}}$,
the fixed point $\pi_0 \in \mathcal{C}$ coincides identically with the canonical projection
$\pi : \Omega \to X$. -/
theorem GIFS.fixedPointOpH_eq_canonicalProj_of_closure_range_eq [CompleteSpace X] [Nonempty X]
    [Nonempty I] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hUMK : IsUniformlyMeirKeeler F.map) {π₀ : WeightedCodeSpace I m C →ᵇ X}
    (hπ₀ : F.opH (fun _ ↦ π₀) = π₀)
    (hclos : closure (Set.range π₀) = (F.attractor hUMK : Set X)) :
    (π₀ : WeightedCodeSpace I m C → X) = F.canonicalProj hUMK := by
  ext γ
  refine F.eq_canonicalProj_of_mem_iInter hUMK (mem_iInter.mpr fun k ↦ ?_)
  refine subset_closure ?_
  have hγ : π₀ γ = Dynamics.evalCode F.map (γ.prefixOf k) (fun ε ↦ π₀ (γ.subtree ε)) := by
    calc π₀ γ
        = π₀ (WeightedCodeSpace.graftSpace (γ.prefixOf k) (fun ε ↦ γ.subtree ε)) := by
          rw [WeightedCodeSpace.graftSpace_prefixOf_subtree]
      _ = Dynamics.evalCode F.map (γ.prefixOf k) (fun ε ↦ π₀ (γ.subtree ε)) :=
          F.fixedPointOpH_graftSpace hπ₀ k (γ.prefixOf k) (fun ε ↦ γ.subtree ε)
  rw [hγ]
  refine ⟨fun ε ↦ π₀ (γ.subtree ε), fun ε ↦ ?_, rfl⟩
  rw [← hclos]
  exact subset_closure (mem_range_self _)

/-- **Proposition 4.3 (Uniform Meir–Keeler case (ii))**: $\pi_0 = \pi$. -/
theorem GIFS.fixedPointOpH_eq_canonicalProj_of_uniformMeirKeeler [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hUMK : IsUniformlyMeirKeeler F.map) :
    (F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_uniform (C := C) hUMK) :
      WeightedCodeSpace I m C → X) = F.canonicalProj hUMK :=
  F.fixedPointOpH_eq_canonicalProj_of_closure_range_eq hUMK
    (F.opH_fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_uniform (C := C) hUMK))
    (F.closure_range_fixedPointOpH_eq_attractor_of_uniformMeirKeeler (C := C) hUMK)

/-- **Proposition 4.3 (Comparison-function case (i))**: $\pi_0 = \pi$. -/
theorem GIFS.fixedPointOpH_eq_canonicalProj_of_comparison [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    (F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_comparison (C := C) hφ_rc hφ) :
      WeightedCodeSpace I m C → X) =
      F.canonicalProj (isUniformlyMeirKeeler_of_isRightContComparisonFunction hφ_rc hφ) :=
  F.fixedPointOpH_eq_canonicalProj_of_closure_range_eq _
    (F.opH_fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_comparison (C := C) hφ_rc hφ))
    (F.closure_range_fixedPointOpH_eq_attractor_of_comparison (C := C) hφ_rc hφ)

/-- **Proposition 4.3 (Unconditional finite Meir–Keeler case (iii) on $\mathcal{K}(X)$)**: on any
nonempty complete metric space $X$ (without requiring $X$ to be compact), $\pi_0 = \pi$ where
$\pi$ is the canonical projection associated to the unique compact attractor $A_{\mathcal{F}} \in
\mathcal{K}(X)$. -/
theorem GIFS.fixedPointOpH_eq_compactCanonicalProj_of_finite [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    (F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_finite (C := C) hMK) :
      WeightedCodeSpace I m C → X) = F.compactCanonicalProj hMK := by
  let π₀ := F.fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_finite (C := C) hMK)
  have hπ₀ : F.opH (fun _ ↦ π₀) = π₀ :=
    F.opH_fixedPointOpH (F.isMultiStepMeirKeeler_opH_of_finite (C := C) hMK)
  have hclos : closure (Set.range π₀) = (F.compactAttractor hMK : Set X) :=
    F.closure_range_fixedPointOpH_eq_compactAttractor_of_finite (C := C) hMK
  ext γ
  refine F.eq_compactCanonicalProj_of_mem_iInter hMK (mem_iInter.mpr fun k ↦ ?_)
  have hγ : π₀ γ = Dynamics.evalCode F.map (γ.prefixOf (k + 1)) (fun ε ↦ π₀ (γ.subtree ε)) := by
    calc π₀ γ
        = π₀ (WeightedCodeSpace.graftSpace (γ.prefixOf (k + 1)) (fun ε ↦ γ.subtree ε)) := by
          rw [WeightedCodeSpace.graftSpace_prefixOf_subtree]
      _ = Dynamics.evalCode F.map (γ.prefixOf (k + 1)) (fun ε ↦ π₀ (γ.subtree ε)) :=
          F.fixedPointOpH_graftSpace hπ₀ (k + 1) (γ.prefixOf (k + 1)) (fun ε ↦ γ.subtree ε)
  rw [hγ]
  refine ⟨fun ε ↦ π₀ (γ.subtree ε), fun ε ↦ ?_, rfl⟩
  rw [← hclos]
  exact subset_closure (mem_range_self _)

end MainTheorems

end Papers.arxiv_1803_06933
