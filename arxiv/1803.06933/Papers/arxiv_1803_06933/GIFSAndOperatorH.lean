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

public import PaperLib.Dynamics.IteratedFunctionSystem.GeneralizedAttractor
public import PaperLib.Topology.FixedPoint.MeirKeeler
public import PaperLib.Topology.FixedPoint.Nadler
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_1803_06933.CodeSpaceMetric

/-!
# Generalized Iterated Function Systems, Operator $H_{\mathcal{F}}$, and Attractors

This module formalizes generalized possibly infinite iterated function systems (GIFS)
$\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$, the fractal operator
$\mathcal{F}_{\mathcal{F}}$ on closed-bounded and compact hyperspaces, the function-space
operator $H_{\mathcal{F}} : \mathcal{C}^m \to \mathcal{C}$ on bounded continuous maps
$\mathcal{C} = \Omega \toᵇ X$, right-continuous comparison functions, multi-step Meir–Keeler and
contractive mappings (including Dumitru's fixed-point theorem), and the attractor $A_{\mathcal{F}}$
and canonical projection $\pi : \Omega \to X$ of uniformly Meir–Keeler GIFSs.

## Main declarations

- `GIFS`, `GIFS.fractalOp`, `GIFS.diagFractalOp`, `GIFS.compactFractalOp`,
  `GIFS.fractalOp_toClosedBoundeds`: generalized possibly infinite iterated function systems of
  order $m$ and their set-valued fractal operators on $\mathcal{B}(X)$ and $\mathcal{K}(X)$.
- `GIFS.opH`, `GIFS.opH_apply`, `GIFS.range_opH`, `GIFS.completeSpace_bcf`: the function-space
  operator $H_{\mathcal{F}} : (\mathrm{Fin}\,m \to (\Omega \toᵇ X)) \to (\Omega \toᵇ X)$ and
  completeness of $\mathcal{C}$.
- `multiStepTreeIterate`, `iteratedProductConst`, `IsRightContComparisonFunction`,
  `IsRightContComparisonFunction.isComparisonFunction`, `IsMultiStepMeirKeeler`,
  `IsMultiStepContractive`, `IsUniformlyMeirKeeler`: $m$-ary tree iterates $f^{[k]} : X_k \to X$
  and contraction classes of Section 2.F.
- `IsMultiStepMeirKeeler.existsUnique_isPresicFixedPoint`,
  `IsMultiStepMeirKeeler.tendsto_iterate_presicDiag`,
  `IsMultiStepMeirKeeler.tendsto_multiStepTreeIterate_const`: Dumitru's fixed-point theorem for
  multi-step Meir–Keeler maps (Theorem 1.11).
- `GIFS.existsUnique_fixedPoint_compactFractalOp_of_phi`,
  `GIFS.isMultiStepMeirKeeler_compactFractalOp`, `GIFS.existsUnique_fixedPoint_compactFractalOp`,
  `GIFS.compactAttractor`, `GIFS.compactCanonicalProj`,
  `GIFS.existsUnique_fixedPoint_diagFractalOp`, `GIFS.attractor`,
  `GIFS.tendsto_sup_diam_codeImage_attractor_zero`, `GIFS.canonicalProj`,
  `GIFS.closure_range_canonicalProj_eq_attractor`: compact and closed-bounded attractors (Theorems
  1.13 & 1.15), cylinder diameter decay, and canonical projections $\pi : \Omega \to X$ with
  $A_{\mathcal{F}} = \overline{\pi(\Omega)}$ (Remarks 1.14 and 1.16).

## Source correspondence

- `arXiv:1803.06933v1`, Section 2.D: Definition 1.4 (`GIFS`, `GIFS.fractalOp`, `GIFS.diagFractalOp`,
  `GIFS.compactFractalOp`, `GIFS.fractalOp_toClosedBoundeds`, `Dynamics.evalCodeIterated`).
- `arXiv:1803.06933v1`, Section 2.E: Remark 1.5 (`GIFS.completeSpace_bcf`, `GIFS.opH`,
  `GIFS.opH_apply`, `GIFS.range_opH`).
- `arXiv:1803.06933v1`, Section 2.F:
  - Tree iterates $f^{[k]}$: `multiStepTreeIterate`, `multiStepTreeIterate_one`,
    `multiStepTreeIterate_succ`, `multiStepTreeIterate_const`, `multiStepTreeIterate_unary_eq`.
  - Definition 1.6: `IsPresicFixedPoint` (from `PaperLib.Topology.FixedPoint.PresicSequence`).
  - Definition 1.7: `IsRightContComparisonFunction`,
    `IsRightContComparisonFunction.isComparisonFunction`.
  - Definition 1.8: `IsMultiStepPhiContraction` (from `MultiStepContraction`),
    `IsRightContComparisonFunction.isMultiStepPhiContraction`.
  - Definition 1.9: `IsMultiStepMeirKeeler`.
  - Definition 1.10: `IsMultiStepContractive`, `IsMultiStepMeirKeeler.isMultiStepContractive`.
  - Theorem 1.11: `IsMultiStepMeirKeeler.existsUnique_isPresicFixedPoint`,
    `IsMultiStepMeirKeeler.tendsto_iterate_presicDiag`,
    `IsMultiStepMeirKeeler.tendsto_multiStepTreeIterate_const`.
  - Definition 1.12: `IsUniformlyMeirKeeler`.
- `arXiv:1803.06933v1`, Section 2.G:
  - Theorem 1.13: `GIFS.existsUnique_fixedPoint_compactFractalOp_of_phi`,
    `GIFS.existsUnique_fixedPoint_compactFractalOp_of_rightCont`,
    `GIFS.isMultiStepMeirKeeler_compactFractalOp`, `GIFS.existsUnique_fixedPoint_compactFractalOp`,
    `GIFS.compactAttractor`.
  - Remarks 1.14 & 1.16: `GIFS.existsUnique_mem_iInter_codeImage_compactAttractor`,
    `GIFS.compactCanonicalProj`, `GIFS.closure_range_compactCanonicalProj_eq_compactAttractor`,
    `GIFS.tendsto_sup_diam_codeImage_attractor_zero`, `GIFS.canonicalProj`,
    `GIFS.canonicalProj_mem_closure_codeImage`, `GIFS.eq_canonicalProj_of_mem_iInter`,
    `GIFS.iInter_closure_codeImage_succ_eq`, `GIFS.closure_range_canonicalProj_eq_attractor`,
    `GIFS.existsUnique_fixedPoint_diagFractalOp_of_comparison`.
  - Theorem 1.15: `GIFS.existsUnique_fixedPoint_diagFractalOp`, `GIFS.attractor`.
-/

public section

namespace Papers.arxiv_1803_06933

open Set Filter TopologicalSpace Metric
open scoped Topology NNReal BoundedContinuousFunction

section GIFSDefinitions

/-- A generalized possibly infinite iterated function system (GIFS)
$\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$ on a pseudometric space $X$, consisting of
continuous maps $f_i : (\mathrm{Fin}\,m \to X) \to X$ whose indexed image union
$\bigcup_{i \in I} f_i(B)$ is bounded for every bounded $B \subseteq \mathrm{Fin}\,m \to X$
(Definition 1.4). -/
structure GIFS (I X : Type*) [PseudoMetricSpace X] (m : ℕ) where
  /-- Constitutive $m$-ary maps $(f_i)_{i \in I}$. -/
  map : I → (Fin m → X) → X
  /-- Continuity of each constitutive map $f_i : (\mathrm{Fin}\,m \to X) \to X$. -/
  continuous_map : ∀ i : I, Continuous (map i)
  /-- Boundedness of $\bigcup_{i \in I} f_i(B)$ for every bounded subset $B \subseteq X^m$. -/
  isBounded_iUnion_image :
    ∀ B : Set (Fin m → X), Bornology.IsBounded B → Bornology.IsBounded (⋃ i : I, map i '' B)

lemma isBounded_univ_pi_fin {X : Type*} [PseudoMetricSpace X] {m : ℕ} {B : Fin m → Set X}
    (hB : ∀ r : Fin m, Bornology.IsBounded (B r)) :
    Bornology.IsBounded (Set.pi Set.univ B) := by
  by_cases hm : Nonempty (Fin m)
  · by_cases hpi : (Set.pi Set.univ B).Nonempty
    · obtain ⟨f₀, hf₀⟩ := hpi
      choose R hR using fun r : Fin m ↦ Bornology.IsBounded.subset_closedBall (hB r) (f₀ r)
      let Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty R
      have hRmax : 0 ≤ Rmax := by
        have h0 : 0 ≤ R hm.some := by
          simpa using Metric.mem_closedBall.mp (hR hm.some (hf₀ hm.some trivial))
        exact h0.trans (Finset.le_sup' R (Finset.mem_univ hm.some))
      refine (Metric.isBounded_closedBall (x := f₀) (r := Rmax)).subset fun f hf ↦ ?_
      rw [Metric.mem_closedBall, dist_pi_le_iff hRmax]
      intro r
      exact (Metric.mem_closedBall.mp (hR r (hf r trivial))).trans
        (Finset.le_sup' R (Finset.mem_univ r))
    · rw [Set.not_nonempty_iff_eq_empty] at hpi
      rw [hpi]
      exact Bornology.isBounded_empty
  · rcases (Set.pi Set.univ B).eq_empty_or_nonempty with hemp | ⟨f₀, _⟩
    · rw [hemp]
      exact Bornology.isBounded_empty
    · have hsub : Set.pi Set.univ B ⊆ {f₀} := fun f _ ↦
        Set.mem_singleton_iff.mpr (funext fun r ↦ False.elim (hm ⟨r⟩))
      exact Bornology.isBounded_singleton.subset hsub

namespace GIFS

section Operators

variable {I X : Type*} [MetricSpace X] {m : ℕ}

/-- The fractal operator $\mathcal{F}_{\mathcal{F}} : (\mathcal{B}(X))^m \to \mathcal{B}(X)$
given by $\mathcal{F}_{\mathcal{F}}(B_1, \dots, B_m) =
\overline{\bigcup_{i \in I} f_i(B_1 \times \dots \times B_m)}$ (Definition 1.4). -/
@[expose] def fractalOp [Nonempty I] (F : GIFS I X m) (B : Fin m → ClosedBoundeds X) :
    ClosedBoundeds X where
  carrier := closure (⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ (B r : Set X)))
  isClosedBounded' := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hpi_ne : (Set.pi Set.univ (fun r ↦ (B r : Set X))).Nonempty :=
      Set.univ_pi_nonempty_iff.mpr fun r ↦ (B r).nonempty
    have hpi_bdd : Bornology.IsBounded (Set.pi Set.univ (fun r ↦ (B r : Set X))) :=
      isBounded_univ_pi_fin fun r ↦ (B r).isBounded
    refine isClosedBounded_iff.mpr ⟨?_, isClosed_closure,
      (F.isBounded_iUnion_image _ hpi_bdd).closure⟩
    exact ((hpi_ne.image (F.map i₀)).mono
      (subset_iUnion (fun i ↦ F.map i '' Set.pi Set.univ (fun r ↦ (B r : Set X))) i₀)).closure

lemma fractalOp_def [Nonempty I] (F : GIFS I X m) (B : Fin m → ClosedBoundeds X) :
    F.fractalOp B =
      ⟨closure (⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ (B r : Set X))),
        (F.fractalOp B).isClosedBounded'⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_fractalOp [Nonempty I] (F : GIFS I X m)
    (B : Fin m → ClosedBoundeds X) :
    (F.fractalOp B : Set X) =
      closure (⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ (B r : Set X))) := rfl

/-- Diagonal fractal operator $B \mapsto \mathcal{F}_{\mathcal{F}}(B, \dots, B)$ on
$\mathcal{B}(X)$. -/
@[expose] def diagFractalOp [Nonempty I] (F : GIFS I X m) : ClosedBoundeds X → ClosedBoundeds X :=
  presicDiag F.fractalOp

lemma diagFractalOp_def [Nonempty I] (F : GIFS I X m) :
    F.diagFractalOp = presicDiag F.fractalOp := rfl

@[simp, grind =] lemma diagFractalOp_apply [Nonempty I] (F : GIFS I X m) (B : ClosedBoundeds X) :
    F.diagFractalOp B = F.fractalOp (fun _ ↦ B) := rfl

@[norm_cast, grind =] lemma coe_diagFractalOp [Nonempty I] (F : GIFS I X m)
    (B : ClosedBoundeds X) :
    (F.diagFractalOp B : Set X) = closure (Dynamics.diagUnionMap F.map (B : Set X)) := by
  rw [diagFractalOp_apply, coe_fractalOp, Dynamics.diagUnionMap_def]

/-- Compact-valued fractal operator $\mathcal{F}_{\mathcal{F}} : (\mathcal{K}(X))^m \to
\mathcal{K}(X)$ when the index set $I$ is finite (Definition 1.4). -/
@[expose] def compactFractalOp [Finite I] [Nonempty I] (F : GIFS I X m)
    (K : Fin m → NonemptyCompacts X) : NonemptyCompacts X :=
  NonemptyCompacts.multiStepHutchinsonOp F.map F.continuous_map K

@[simp, norm_cast, grind =] lemma coe_compactFractalOp [Finite I] [Nonempty I] (F : GIFS I X m)
    (K : Fin m → NonemptyCompacts X) :
    (F.compactFractalOp K : Set X) =
      ⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ (K r : Set X)) := rfl

/-- **Section 2.D (Compact-hyperspace convention)**: when $I$ is finite, $\mathcal{F}_{\mathcal{F}}$
maps $(\mathcal{K}(X))^m$ into $\mathcal{K}(X)$ and agrees with `compactFractalOp` under the
inclusion $\mathcal{K}(X) \hookrightarrow \mathcal{B}(X)$. -/
theorem fractalOp_toClosedBoundeds [Finite I] [Nonempty I] (F : GIFS I X m)
    (K : Fin m → NonemptyCompacts X) :
    F.fractalOp (fun r ↦ (K r).toClosedBoundeds) = (F.compactFractalOp K).toClosedBoundeds := by
  ext z
  change z ∈ (F.fractalOp (fun r ↦ (K r).toClosedBoundeds) : Set X) ↔
    z ∈ ((F.compactFractalOp K).toClosedBoundeds : Set X)
  simp only [F.coe_fractalOp, NonemptyCompacts.coe_toClosedBoundeds]
  rw [← F.coe_compactFractalOp, (F.compactFractalOp K).isCompact.isClosed.closure_eq]

/-- **Remark 1.5 (i)**: if $(X, d)$ is complete, then the space $\mathcal{C} = \Omega \toᵇ X$ of
bounded continuous functions equipped with the uniform metric is complete. -/
theorem completeSpace_bcf [CompleteSpace X] {C : ℝ} [Fact (0 < C ∧ C < 1)] (I : Type*) (m : ℕ) :
    CompleteSpace (WeightedCodeSpace I m C →ᵇ X) :=
  inferInstance

/-- Raw evaluation function of $H_{\mathcal{F}}(g_1, \dots, g_m)$ on `WeightedCodeSpace I m C`. -/
@[expose] def opHFun {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) (α : WeightedCodeSpace I m C) : X :=
  F.map α.rootSymbol (fun r ↦ g r (α.child r))

/-- **Remark 1.5 (ii) (Continuity)**: for every $g_1, \dots, g_m \in \mathcal{C}$, the function
$\alpha \mapsto f_{\alpha^1}(g_1(\alpha(1)), \dots, g_m(\alpha(m)))$ is continuous on $\Omega$. -/
theorem continuous_opHFun {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) : Continuous (F.opHFun g) := by
  rw [continuous_iff_continuousAt]
  intro α
  let i : I := α.rootSymbol
  have hopen : IsOpen (WeightedCodeSpace.cylinder I m C i) :=
    (WeightedCodeSpace.isClopen_cylinder i).isOpen
  have hmem : α ∈ WeightedCodeSpace.cylinder I m C i := rfl
  let localMap : WeightedCodeSpace I m C → X := fun β ↦ F.map i (fun r ↦ g r (β.child r))
  have hcont_local : Continuous localMap :=
    (F.continuous_map i).comp
      (continuous_pi fun r ↦ (g r).continuous.comp (WeightedCodeSpace.continuous_child r))
  have heq_on : Set.EqOn (F.opHFun g) localMap (WeightedCodeSpace.cylinder I m C i) := by
    intro β hβ
    have hi : β.rootSymbol = i := hβ
    simp [opHFun, localMap, hi]
  exact hcont_local.continuousAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq_on)

/-- **Remark 1.5 (ii) (Exact range decomposition)**:
$H_{\mathcal{F}}(g_1, \dots, g_m)(\Omega) = \bigcup_{i \in I} f_i(g_1(\Omega) \times \dots \times
g_m(\Omega))$. -/
theorem range_opHFun {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) :
    Set.range (F.opHFun g) =
      ⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ Set.range (g r)) := by
  ext y
  simp only [mem_range, opHFun, mem_iUnion, mem_image, Set.mem_pi, mem_univ, forall_const]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α.rootSymbol, fun r ↦ g r (α.child r), fun r ↦ ⟨α.child r, rfl⟩, rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    choose β hβ using hx
    refine ⟨WeightedCodeSpace.consSpace i β, ?_⟩
    rw [WeightedCodeSpace.rootSymbol_consSpace]
    congr 1
    ext r
    rw [WeightedCodeSpace.child_consSpace, hβ r]

/-- **Remark 1.5 (ii) (Boundedness)**: for every $g_1, \dots, g_m \in \mathcal{C}$, the image
$H_{\mathcal{F}}(g_1, \dots, g_m)(\Omega)$ is bounded in $X$. -/
theorem isBounded_range_opHFun {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) :
    Bornology.IsBounded (Set.range (F.opHFun g)) := by
  rw [F.range_opHFun g]
  exact F.isBounded_iUnion_image _ (isBounded_univ_pi_fin fun r ↦ (g r).isBounded_range)

/-- **Remark 1.5 (ii)**: the operator $H_{\mathcal{F}} : \mathcal{C}^m \to \mathcal{C}$
defined by $H_{\mathcal{F}}(g_1, \dots, g_m)(\alpha) =
f_{\alpha^1}(g_1(\alpha(1)), \dots, g_m(\alpha(m)))$ (Section 2.E). -/
@[expose] noncomputable def opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) : WeightedCodeSpace I m C →ᵇ X :=
  let h := Metric.isBounded_iff.mp (F.isBounded_range_opHFun g)
  BoundedContinuousFunction.mkOfBound ⟨F.opHFun g, F.continuous_opHFun g⟩ h.choose
    fun α β ↦ h.choose_spec (mem_range_self α) (mem_range_self β)

@[simp, grind =] lemma opH_apply {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) (α : WeightedCodeSpace I m C) :
    F.opH g α = F.map α.rootSymbol (fun r ↦ g r (α.child r)) := rfl

/-- **Remark 1.5 (ii) (Range identity for `opH`)**:
$H_{\mathcal{F}}(g_1, \dots, g_m)(\Omega) = \bigcup_{i \in I} f_i(g_1(\Omega) \times \dots \times
g_m(\Omega))$. -/
theorem range_opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (g : Fin m → (WeightedCodeSpace I m C →ᵇ X)) :
    Set.range (F.opH g) =
      ⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ Set.range (g r)) :=
  F.range_opHFun g

end Operators

end GIFS

end GIFSDefinitions

section ContractionClasses

open Set Filter

/-- Constant element $(x, \dots, x) \in X_k$ in the iterated $m$-ary product
`Dynamics.IteratedProduct m X k` (Section 2.F). -/
@[expose] def iteratedProductConst {X : Type*} (m : ℕ) : ∀ k : ℕ, X → Dynamics.IteratedProduct m X k
  | 0, x => x
  | k + 1, x => fun _ ↦ iteratedProductConst m k x

@[simp, grind =] lemma iteratedProductConst_zero {X : Type*} (m : ℕ) (x : X) :
    iteratedProductConst m 0 x = x := rfl

@[simp, grind =] lemma iteratedProductConst_succ {X : Type*} (m k : ℕ) (x : X) (i : Fin m) :
    iteratedProductConst m (k + 1) x i = iteratedProductConst m k x := rfl

/-- Recursive $m$-ary tree iterate $f^{[k]} : X_k \to X$ of $f : (\mathrm{Fin}\,m \to X) \to X$
defined by $f^{[1]} = f$ and $f^{[k+1]}(x_1, \dots, x_m) = f(f^{[k]}(x_1), \dots, f^{[k]}(x_m))$
(Section 2.F). -/
@[expose] def multiStepTreeIterate {X : Type*} {m : ℕ} (f : (Fin m → X) → X) :
    ∀ k : ℕ, Dynamics.IteratedProduct m X k → X
  | 0, x => x
  | k + 1, x => f (fun i ↦ multiStepTreeIterate f k (x i))

@[simp, grind =] lemma multiStepTreeIterate_zero {X : Type*} {m : ℕ} (f : (Fin m → X) → X)
    (x : Dynamics.IteratedProduct m X 0) :
    multiStepTreeIterate f 0 x = x := rfl

/-- **Section 2.F (i)**: $f^{[1]} = f$. -/
@[simp, grind =] theorem multiStepTreeIterate_one {X : Type*} {m : ℕ} (f : (Fin m → X) → X) :
    multiStepTreeIterate f 1 = f := rfl

/-- **Section 2.F (ii)**: $f^{[k+1]}(x_1, \dots, x_m) = f(f^{[k]}(x_1), \dots, f^{[k]}(x_m))$. -/
@[simp, grind =] theorem multiStepTreeIterate_succ {X : Type*} {m : ℕ} (f : (Fin m → X) → X)
    (k : ℕ) (x : Dynamics.IteratedProduct m X (k + 1)) :
    multiStepTreeIterate f (k + 1) x = f (fun i ↦ multiStepTreeIterate f k (x i)) := rfl

/-- Evaluating $f^{[k]}$ on the constant element $(x, \dots, x) \in X_k$ coincides with the $k$-th
unary iterate of `presicDiag f`. -/
@[simp, grind =] theorem multiStepTreeIterate_const {X : Type*} {m : ℕ} (f : (Fin m → X) → X) :
    ∀ (k : ℕ) (x : X),
      multiStepTreeIterate f k (iteratedProductConst m k x) = (presicDiag f)^[k] x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    change f (fun _ ↦ multiStepTreeIterate f k (iteratedProductConst m k x)) =
      presicDiag f ((presicDiag f)^[k] x)
    simp_rw [multiStepTreeIterate_const f k x, presicDiag_apply]

/-- Extraction of the single leaf value from `Dynamics.IteratedProduct 1 X k` in the unary case
$m = 1$. -/
@[expose] def iteratedProductUnaryVal {X : Type*} : ∀ k : ℕ, Dynamics.IteratedProduct 1 X k → X
  | 0, x => x
  | k + 1, x => iteratedProductUnaryVal k (x 0)

/-- **Section 2.F (Unary specialization)**: for $m = 1$, $f^{[k]}$ reduces to the $k$-fold
composition $(\mathrm{presicDiag}\,f)^{[k]}$. -/
theorem multiStepTreeIterate_unary_eq {X : Type*} (f : (Fin 1 → X) → X) :
    ∀ (k : ℕ) (x : Dynamics.IteratedProduct 1 X k),
      multiStepTreeIterate f k x = (presicDiag f)^[k] (iteratedProductUnaryVal k x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [multiStepTreeIterate_succ, Function.iterate_succ_apply', presicDiag_apply]
    refine congr_arg f (funext fun i ↦ ?_)
    rw [Fin.eq_zero i]
    exact multiStepTreeIterate_unary_eq f k (x 0)

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *right-continuous comparison
function* (Definition 1.7) if it maps $[0, \infty)$ into $[0, \infty)$, is nondecreasing on
$[0, \infty)$, is right-continuous at every $t \ge 0$, and satisfies $\varphi(t) < t$ for every
$t > 0$. -/
@[expose] def IsRightContComparisonFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
    (∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t) ∧ ∀ t > 0, φ t < t

lemma isRightContComparisonFunction_def (φ : ℝ → ℝ) :
    IsRightContComparisonFunction φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
        (∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t) ∧ ∀ t > 0, φ t < t) := rfl

@[simp, grind =] lemma isRightContComparisonFunction_iff {φ : ℝ → ℝ} :
    IsRightContComparisonFunction φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
        (∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t) ∧ ∀ t > 0, φ t < t := Iff.rfl

/-- Every right-continuous comparison function in the sense of Definition 1.7 is a
Matkowski–Rus comparison function (`IsComparisonFunction`). -/
theorem IsRightContComparisonFunction.isComparisonFunction {φ : ℝ → ℝ}
    (hφ : IsRightContComparisonFunction φ) : IsComparisonFunction φ := by
  obtain ⟨hmaps, hmono, hrc, hlt⟩ := hφ
  refine isComparisonFunction_iff.mpr ⟨hmaps, hmono, fun t ht ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ (φ^[n]) t
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ (hmaps.iterate n) ht.le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    induction n with
    | zero => exact (hlt t ht).le
    | succ k ih =>
      simpa only [u, Function.iterate_succ_apply'] using hmono (hu_nonneg (k + 1)) (hu_nonneg k) ih
  have hbdd : BddBelow (range u) := ⟨0, fun _ ⟨n, h⟩ ↦ h ▸ hu_nonneg n⟩
  have hlim : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hbdd
  set L : ℝ := ⨅ n, u n
  have hL_nonneg : 0 ≤ L := le_ciInf hu_nonneg
  have hwithin : Tendsto u atTop (𝓝[≥] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hlim
      (Eventually.of_forall fun n ↦ ciInf_le hbdd n)
  have hφ_lim : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ L)) :=
    (hrc L hL_nonneg).tendsto.comp hwithin
  have hshift : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 L) := by
    have heq : (fun n ↦ φ (u n)) = fun n ↦ u (n + 1) :=
      funext fun n ↦ (Function.iterate_succ_apply' φ n t).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hfix : φ L = L := tendsto_nhds_unique hφ_lim hshift
  have hL_zero : L = 0 := by
    by_contra hne
    exact (hlt L (lt_of_le_of_ne hL_nonneg (Ne.symm hne))).ne hfix
  exact hL_zero ▸ hlim

/-- **Definitions 1.7 & 1.8 bridge**: a mapping satisfying $d(f(x), f(y)) \le \varphi(d_{\max}(x,
y))$ for a right-continuous comparison function $\varphi$ is a multi-step $\varphi$-contraction. -/
theorem IsRightContComparisonFunction.isMultiStepPhiContraction {X : Type*} [PseudoMetricSpace X]
    {m : ℕ} {φ : ℝ → ℝ} (hφ : IsRightContComparisonFunction φ) {f : (Fin m → X) → X}
    (hf : ∀ x y : Fin m → X, dist (f x) (f y) ≤ φ (dist x y)) :
    IsMultiStepPhiContraction φ f :=
  ⟨hφ.isComparisonFunction, hf⟩

/-- Linear scaling $t \mapsto c \cdot t$ for $0 \le c < 1$ is a right-continuous comparison
function. -/
theorem isRightContComparisonFunction_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsRightContComparisonFunction (fun t ↦ c * t) := by
  refine ⟨fun t ht ↦ mul_nonneg hc0 ht, fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left hxy hc0,
    fun t _ ↦ (continuous_const.mul continuous_id).continuousWithinAt, fun t ht ↦ ?_⟩
  nlinarith

/-- An $m$-ary mapping $f : (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space is
*Meir–Keeler* (Definition 1.9) if for every $\varepsilon > 0$ there exists $\delta > 0$ such
that $d_{\max}(x, y) < \varepsilon + \delta$ implies $d(f(x), f(y)) < \varepsilon$. -/
@[expose] def IsMultiStepMeirKeeler {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (f : (Fin m → X) → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : Fin m → X, dist x y < ε + δ → dist (f x) (f y) < ε

lemma isMultiStepMeirKeeler_def {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (f : (Fin m → X) → X) :
    IsMultiStepMeirKeeler f =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : Fin m → X, dist x y < ε + δ → dist (f x) (f y) < ε) := rfl

@[simp, grind =] lemma isMultiStepMeirKeeler_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {f : (Fin m → X) → X} :
    IsMultiStepMeirKeeler f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : Fin m → X, dist x y < ε + δ → dist (f x) (f y) < ε := Iff.rfl

/-- An $m$-ary mapping $f : (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space is
*contractive* (Definition 1.10) if $d(f(x), f(y)) < d_{\max}(x, y)$ for all $x \ne y$. -/
@[expose] def IsMultiStepContractive {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (f : (Fin m → X) → X) : Prop :=
  ∀ ⦃x y : Fin m → X⦄, x ≠ y → dist (f x) (f y) < dist x y

lemma isMultiStepContractive_def {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (f : (Fin m → X) → X) :
    IsMultiStepContractive f = (∀ ⦃x y : Fin m → X⦄, x ≠ y → dist (f x) (f y) < dist x y) := rfl

@[simp, grind =] lemma isMultiStepContractive_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {f : (Fin m → X) → X} :
    IsMultiStepContractive f ↔ ∀ ⦃x y : Fin m → X⦄, x ≠ y → dist (f x) (f y) < dist x y := Iff.rfl

/-- A family of $m$-ary mappings $f_i : (\mathrm{Fin}\,m \to X) \to X$, $i \in I$, is *uniformly
Meir–Keeler* (Definition 1.12) if for every $\varepsilon > 0$ there exist $\delta, \lambda > 0$
such that $d_{\max}(x, y) < \varepsilon + \delta$ implies $d(f_i(x), f_i(y)) < \varepsilon -
\lambda$ for all $i \in I$. -/
@[expose] def IsUniformlyMeirKeeler {I X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (f : I → (Fin m → X) → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ l > 0, ∀ (i : I) (x y : Fin m → X),
    dist x y < ε + δ → dist (f i x) (f i y) < ε - l

lemma isUniformlyMeirKeeler_def {I X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (f : I → (Fin m → X) → X) :
    IsUniformlyMeirKeeler f =
      (∀ ε > 0, ∃ δ > 0, ∃ l > 0, ∀ (i : I) (x y : Fin m → X),
        dist x y < ε + δ → dist (f i x) (f i y) < ε - l) := rfl

@[simp, grind =] lemma isUniformlyMeirKeeler_iff {I X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {f : I → (Fin m → X) → X} :
    IsUniformlyMeirKeeler f ↔
      ∀ ε > 0, ∃ δ > 0, ∃ l > 0, ∀ (i : I) (x y : Fin m → X),
        dist x y < ε + δ → dist (f i x) (f i y) < ε - l := Iff.rfl

/-- Every constitutive map of a uniformly Meir–Keeler family is multi-step Meir–Keeler. -/
theorem IsUniformlyMeirKeeler.isMultiStepMeirKeeler {I X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {f : I → (Fin m → X) → X} (h : IsUniformlyMeirKeeler f) (i : I) :
    IsMultiStepMeirKeeler (f i) := by
  intro ε hε
  obtain ⟨δ, hδ, l, hl, hMK⟩ := h ε hε
  exact ⟨δ, hδ, fun x y hxy ↦ (hMK i x y hxy).trans (by linarith)⟩

/-- Every family $(f_i)_{i \in I}$ of $\varphi$-contractions for a right-continuous comparison
function $\varphi$ (Definition 1.7) is uniformly Meir–Keeler. -/
theorem isUniformlyMeirKeeler_of_isRightContComparisonFunction {I X : Type*} [PseudoMetricSpace X]
    {m : ℕ} {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ) {f : I → (Fin m → X) → X}
    (hf : ∀ i : I, IsMultiStepPhiContraction φ (f i)) :
    IsUniformlyMeirKeeler f := by
  obtain ⟨_, hmono, hrc, hlt⟩ := hφ_rc
  intro ε hε
  have hlt_φ : φ ε < ε := hlt ε hε
  let l : ℝ := (ε - φ ε) / 2
  have hl : 0 < l := half_pos (sub_pos.mpr hlt_φ)
  have hlt_l : φ ε < ε - l := by
    change φ ε < ε - (ε - φ ε) / 2
    linarith
  have hev : ∀ᶠ t in 𝓝[≥] ε, φ t < ε - l :=
    (hrc ε hε.le).eventually (gt_mem_nhds hlt_l)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_spec⟩ := hev
  refine ⟨δ, hδ, l, hl, fun i x y hxy ↦ ?_⟩
  refine ((hf i).2 x y).trans_lt ?_
  rcases lt_or_ge (dist x y) ε with hlt_ε | hge_ε
  · exact (hmono dist_nonneg hε.le hlt_ε.le).trans_lt hlt_l
  · have hmem : dist x y ∈ Ici ε := hge_ε
    have hdist_ε : dist (dist x y) ε < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_ε)]
      linarith
    exact hδ_spec hdist_ε hmem

/-- The diagonal self-map `presicDiag f : X → X` of a multi-step Meir–Keeler function
$f : (\mathrm{Fin}\,m \to X) \to X$ ($m \ge 1$) is a unary Meir–Keeler contraction
(`IsMeirKeelerContraction`). -/
theorem IsMultiStepMeirKeeler.isMeirKeelerContraction_presicDiag {X : Type*}
    [PseudoMetricSpace X] {m : ℕ} [NeZero m] {f : (Fin m → X) → X}
    (hf : IsMultiStepMeirKeeler f) : IsMeirKeelerContraction (presicDiag f) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y _ hlt ↦ ?_⟩
  have hconst : dist (fun _ : Fin m ↦ x) (fun _ : Fin m ↦ y) = dist x y := by
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_rfl) ?_
    exact dist_le_pi_dist (fun _ : Fin m ↦ x) (fun _ : Fin m ↦ y) 0
  exact h (fun _ ↦ x) (fun _ ↦ y) (hconst.trans_lt hlt)

/-- **Theorem 1.11 (Dumitru)**: on a nonempty complete metric space $(X, d)$, every multi-step
Meir–Keeler function $f : (\mathrm{Fin}\,m \to X) \to X$ ($m \ge 1$) admits a unique fixed point
$x_0 \in X$ satisfying $f(x_0, \dots, x_0) = x_0$. -/
theorem IsMultiStepMeirKeeler.existsUnique_isPresicFixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {m : ℕ} [NeZero m] {f : (Fin m → X) → X}
    (hf : IsMultiStepMeirKeeler f) : ∃! x₀ : X, IsPresicFixedPoint f x₀ := by
  simpa only [isPresicFixedPoint_iff_isFixedPt_presicDiag, Function.IsFixedPt] using
    hf.isMeirKeelerContraction_presicDiag.existsUnique_fixedPt

/-- Every multi-step Meir–Keeler mapping on a metric space is contractive (Definitions 1.9 &
1.10). -/
theorem IsMultiStepMeirKeeler.isMultiStepContractive {X : Type*} [MetricSpace X] {m : ℕ}
    {f : (Fin m → X) → X} (hf : IsMultiStepMeirKeeler f) : IsMultiStepContractive f := by
  intro x y hxy
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨δ, hδ, h⟩ := hf (dist x y) hpos
  exact h x y (lt_add_of_pos_right _ hδ)

/-- **Theorem 1.11 (Iterative convergence)**: for every $x \in X$, the diagonal iterates
$f^{[n]}(x, \dots, x) = (\mathrm{presicDiag}\,f)^{[n]}(x)$ converge to the unique fixed point of
$f$. -/
theorem IsMultiStepMeirKeeler.tendsto_iterate_presicDiag {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {m : ℕ} [NeZero m] {f : (Fin m → X) → X}
    (hf : IsMultiStepMeirKeeler f) (x : X) :
    Tendsto (fun n ↦ (presicDiag f)^[n] x) atTop
      (𝓝 hf.isMeirKeelerContraction_presicDiag.fixedPoint) :=
  hf.isMeirKeelerContraction_presicDiag.tendsto_iterate x

/-- **Theorem 1.11 (Tree-iterate form)**: for every $x \in X$, the sequence
$(f^{[n]}(x, \dots, x))_{n \in \mathbb{N}}$ converges to the unique fixed point of $f$. -/
theorem IsMultiStepMeirKeeler.tendsto_multiStepTreeIterate_const {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {m : ℕ} [NeZero m] {f : (Fin m → X) → X}
    (hf : IsMultiStepMeirKeeler f) (x : X) :
    Tendsto (fun n ↦ multiStepTreeIterate f n (iteratedProductConst m n x)) atTop
      (𝓝 hf.isMeirKeelerContraction_presicDiag.fixedPoint) := by
  simp_rw [multiStepTreeIterate_const]
  exact hf.tendsto_iterate_presicDiag x

end ContractionClasses

section UniformMeirKeelerAttractor

variable {I X : Type*} [MetricSpace X] {m : ℕ}

private lemma completeSpace_closedBoundeds_of_complete [CompleteSpace X] :
    CompleteSpace (ClosedBoundeds X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete
    ((ClosedBoundeds.isometry_toCloseds (X := X)).lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.mp hS 1 zero_lt_one
  have hed : hausdorffEDist (u N : Set X) (S : Set X) < 1 := hN N le_rfl
  have hne : (S : Set X).Nonempty := nonempty_of_hausdorffEDist_ne_top (u N).nonempty hed.ne_top
  obtain ⟨x₀, _⟩ := (u N).nonempty
  obtain ⟨R, hR⟩ := (u N).isBounded.subset_closedBall x₀
  have hbdd : Bornology.IsBounded (S : Set X) := by
    refine (isBounded_closedBall (x := x₀) (r := 1 + R)).subset fun z hz ↦ ?_
    have hed' : hausdorffEDist (S : Set X) (u N : Set X) < 1 := by rwa [hausdorffEDist_comm]
    obtain ⟨y, hy, hzy⟩ := exists_edist_lt_of_hausdorffEDist_lt hz hed'
    have hzy_real : dist z y ≤ 1 := by
      rw [dist_edist]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hzy.le
    exact mem_closedBall.mpr ((dist_triangle z y x₀).trans (add_le_add hzy_real (hR hy)))
  let A : ClosedBoundeds X := ⟨S, isClosedBounded_iff.mpr ⟨hne, S.isClosed, hbdd⟩⟩
  have hA : A.toCloseds = S := Closeds.ext rfl
  rw [← hA] at hS
  exact ⟨A, EMetric.tendsto_atTop.mpr fun ε hε ↦ EMetric.tendsto_atTop.mp hS ε hε⟩

/-- For a uniformly Meir–Keeler GIFS $\mathcal{F}$, the diagonal fractal operator
$B \mapsto \mathcal{F}_{\mathcal{F}}(B, \dots, B)$ on $\mathcal{B}(X)$ is a Meir–Keeler
contraction. -/
theorem GIFS.isMeirKeelerContraction_diagFractalOp [Nonempty I] (F : GIFS I X m)
    (hUMK : IsUniformlyMeirKeeler F.map) :
    IsMeirKeelerContraction F.diagFractalOp := by
  intro ε hε
  obtain ⟨δ, hδ, l, hl, hMK⟩ := hUMK ε hε
  refine ⟨δ, hδ, fun A B _ hAB_lt ↦ ?_⟩
  let r : ℝ := (dist A B + (ε + δ)) / 2
  have hr_gt : dist A B < r := by
    dsimp only [r]
    linarith
  have hr_lt : r < ε + δ := by
    dsimp only [r]
    linarith
  have hr_nonneg : 0 ≤ r := dist_nonneg.trans hr_gt.le
  have hel : 0 ≤ ε - l := by
    obtain ⟨x₀⟩ := ‹Nonempty I›
    obtain ⟨a₀, _⟩ := A.nonempty
    have h0 : dist (fun _ : Fin m ↦ a₀) (fun _ : Fin m ↦ a₀) < ε + δ := by
      simpa using add_pos hε hδ
    have h1 := hMK x₀ (fun _ ↦ a₀) (fun _ ↦ a₀) h0
    have h2 : 0 ≤ dist (F.map x₀ fun _ ↦ a₀) (F.map x₀ fun _ ↦ a₀) := dist_nonneg
    linarith
  have hstep : ∀ (M N : ClosedBoundeds X), dist M N < r →
      ∀ z ∈ Dynamics.diagUnionMap F.map (M : Set X),
        ∃ w ∈ Dynamics.diagUnionMap F.map (N : Set X), dist z w ≤ ε - l := by
    intro M N hMN z hz
    obtain ⟨i, x, hx, rfl⟩ := (Dynamics.mem_diagUnionMap_iff F.map (M : Set X) z).mp hz
    have hfin : hausdorffEDist (M : Set X) (N : Set X) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded M.nonempty N.nonempty M.isBounded N.isBounded
    have hex : ∀ k : Fin m, ∃ y ∈ (N : Set X), dist (x k) y < r := fun k ↦ by
      have hlt' : hausdorffDist (M : Set X) (N : Set X) < r := by
        rwa [← ClosedBoundeds.dist_eq]
      exact Metric.exists_dist_lt_of_hausdorffDist_lt (hx k) hlt' hfin
    choose y hy_mem hy_dist using hex
    have hdist_xy : dist x y < ε + δ :=
      lt_of_le_of_lt ((dist_pi_le_iff hr_nonneg).mpr fun k ↦ (hy_dist k).le) hr_lt
    exact ⟨F.map i y, (Dynamics.mem_diagUnionMap_iff F.map (N : Set X) (F.map i y)).mpr
      ⟨i, y, hy_mem, rfl⟩, (hMK i x y hdist_xy).le⟩
  rw [ClosedBoundeds.dist_eq, F.coe_diagFractalOp, F.coe_diagFractalOp,
    Metric.hausdorffDist_closure]
  refine (Metric.hausdorffDist_le_of_mem_dist hel ?_ ?_).trans_lt (by linarith)
  · intro z hz
    exact hstep A B hr_gt z hz
  · intro w hw
    have hr_gt' : dist B A < r := by rwa [dist_comm]
    obtain ⟨z, hz, hwz⟩ := hstep B A hr_gt' w hw
    exact ⟨z, hz, dist_comm w z ▸ hwz⟩

/-- **Theorem 1.15 (Dumitru)**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ on a
nonempty complete metric space $(X, d)$ whose family $(f_i)_{i \in I}$ is uniformly Meir–Keeler,
there exists a unique attractor $A_{\mathcal{F}} \in \mathcal{B}(X)$ satisfying
$\mathcal{F}_{\mathcal{F}}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}}) = A_{\mathcal{F}}$. -/
theorem GIFS.existsUnique_fixedPoint_diagFractalOp [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) :
    ∃! A : ClosedBoundeds X, F.diagFractalOp A = A := by
  have : CompleteSpace (ClosedBoundeds X) := completeSpace_closedBoundeds_of_complete
  simpa only [Function.IsFixedPt] using
    (F.isMeirKeelerContraction_diagFractalOp hUMK).existsUnique_fixedPt

/-- The unique attractor $A_{\mathcal{F}} \in \mathcal{B}(X)$ of a uniformly Meir–Keeler GIFS
on a nonempty complete metric space (Theorem 1.15). -/
@[expose] noncomputable def GIFS.attractor [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) : ClosedBoundeds X :=
  (F.existsUnique_fixedPoint_diagFractalOp hUMK).choose

lemma GIFS.attractor_def [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) :
    F.attractor hUMK = (F.existsUnique_fixedPoint_diagFractalOp hUMK).choose := rfl

@[grind =] theorem GIFS.diagFractalOp_attractor [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) :
    F.diagFractalOp (F.attractor hUMK) = F.attractor hUMK :=
  (F.existsUnique_fixedPoint_diagFractalOp hUMK).choose_spec.1

theorem GIFS.eq_attractor_of_fixed [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {A : ClosedBoundeds X}
    (hA : F.diagFractalOp A = A) : A = F.attractor hUMK :=
  (F.existsUnique_fixedPoint_diagFractalOp hUMK).choose_spec.2 A hA

/-- Any forward-invariant subset $\mathcal{F}_{\mathcal{F}}(B, \dots, B) \subseteq B$ contains
every cylinder image $f_\alpha(B^{m^k})$ for $\alpha \in {}_k\Omega(I, m)$. -/
theorem GIFS.codeImage_subset_of_diagUnionMap_subset (F : GIFS I X m) {B : Set X}
    (hB : Dynamics.diagUnionMap F.map B ⊆ B) :
    ∀ {k : ℕ} (α : Dynamics.CodePrefix I m k), Dynamics.codeImage F.map α B ⊆ B
  | 0, α => by
    rw [Dynamics.codeImage_zero]
  | k + 1, α => by
    rintro _ ⟨x, hx, rfl⟩
    rw [Dynamics.evalCode_succ]
    refine hB ((Dynamics.mem_diagUnionMap_iff F.map B _).mpr ⟨α.rootSymbol, _, fun i ↦ ?_, rfl⟩)
    exact F.codeImage_subset_of_diagUnionMap_subset hB (α.child i)
      ⟨fun ε ↦ x (Fin.cons i ε), fun ε ↦ hx (Fin.cons i ε), rfl⟩

/-- **Remark 1.16 (Nesting of cylinder images)**: for any set $B \subseteq X$ satisfying
$\mathcal{F}_{\mathcal{F}}(B, \dots, B) \subseteq B$ and any infinite code $\gamma \in \Omega$,
$f_{\gamma|_{n+1}}(B^{m^{n+1}}) \subseteq f_{\gamma|_n}(B^{m^n})$. -/
theorem GIFS.codeImage_prefixOf_succ_subset (F : GIFS I X m) {B : Set X}
    (hB : Dynamics.diagUnionMap F.map B ⊆ B) {C : ℝ} (γ : WeightedCodeSpace I m C) (n : ℕ) :
    Dynamics.codeImage F.map (γ.prefixOf (n + 1)) B ⊆
      Dynamics.codeImage F.map (γ.prefixOf n) B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Dynamics.evalCode_eq_truncate_subtree (p := n) (q := 1) F.map (γ.prefixOf (n + 1)) x]
  refine ⟨fun ε ↦ Dynamics.evalCode F.map ((γ.prefixOf (n + 1)).subtree ε)
      (fun δ ↦ x (Fin.append ε δ)), fun ε ↦ ?_, rfl⟩
  dsimp only
  rw [Dynamics.evalCode_succ]
  refine hB ((Dynamics.mem_diagUnionMap_iff F.map B _).mpr ⟨_, _, fun i ↦ ?_, rfl⟩)
  rw [Dynamics.evalCode_zero]
  exact hx _

private lemma GIFS.diagUnionMap_attractor_subset [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) :
    Dynamics.diagUnionMap F.map (F.attractor hUMK : Set X) ⊆ (F.attractor hUMK : Set X) :=
  subset_closure.trans (congrArg SetLike.coe (F.diagFractalOp_attractor hUMK)).le

private lemma GIFS.bddAbove_range_diam_codeImage_attractor [CompleteSpace X] [Nonempty X]
    [Nonempty I] (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) (n : ℕ) :
    BddAbove (Set.range fun α : Dynamics.CodePrefix I m n ↦
      Metric.diam (Dynamics.codeImage F.map α (F.attractor hUMK : Set X))) := by
  refine ⟨Metric.diam (F.attractor hUMK : Set X), ?_⟩
  rintro _ ⟨α, rfl⟩
  exact Metric.diam_mono
    (F.codeImage_subset_of_diagUnionMap_subset (F.diagUnionMap_attractor_subset hUMK) α)
    (F.attractor hUMK).isBounded

/-- **Remark 1.16 (Uniform cylinder diameter decay)**: for a uniformly Meir–Keeler GIFS
$\mathcal{F}$ of order $m \ge 1$ on a nonempty complete metric space, the supremum of diameters
$d_n = \sup_{\alpha \in {}_n\Omega} \mathrm{diam}(f_\alpha(A_{\mathcal{F}}, \dots,
A_{\mathcal{F}}))$ converges to $0$ as $n \to \infty$. -/
theorem GIFS.tendsto_sup_diam_codeImage_attractor_zero [CompleteSpace X] [Nonempty X]
    [Nonempty I] (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m n ↦
      Metric.diam (Dynamics.codeImage F.map α (F.attractor hUMK : Set X)))) atTop (𝓝 0) := by
  let A : Set X := (F.attractor hUMK : Set X)
  have hA_ne : A.Nonempty := (F.attractor hUMK).nonempty
  have hA_bdd : Bornology.IsBounded A := (F.attractor hUMK).isBounded
  have hcode_sub : ∀ {k : ℕ} (α : Dynamics.CodePrefix I m k),
      Dynamics.codeImage F.map α A ⊆ A :=
    fun α ↦ F.codeImage_subset_of_diagUnionMap_subset (F.diagUnionMap_attractor_subset hUMK) α
  let d : ℕ → ℝ := fun n ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m n ↦
    Metric.diam (Dynamics.codeImage F.map α A))
  have hd_bddAbove := F.bddAbove_range_diam_codeImage_attractor hUMK
  have hd_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦ by
    obtain ⟨α₀⟩ := (inferInstance : Nonempty (Dynamics.CodePrefix I m n))
    exact Metric.diam_nonneg.trans (le_csSup (hd_bddAbove n) (mem_range_self α₀))
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    have hsub : Dynamics.codeImage F.map α A ⊆ Dynamics.codeImage F.map α.truncate A := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Dynamics.evalCode_eq_truncate_subtree (p := n) (q := 1) F.map α x]
      refine ⟨fun ε ↦ Dynamics.evalCode F.map (α.subtree ε) (fun δ ↦ x (Fin.append ε δ)),
        fun ε ↦ hcode_sub (α.subtree ε) ⟨fun δ ↦ x (Fin.append ε δ), fun δ ↦ hx _, rfl⟩, rfl⟩
    have htrunc_bdd : Bornology.IsBounded (Dynamics.codeImage F.map α.truncate A) :=
      hA_bdd.subset (hcode_sub α.truncate)
    exact (Metric.diam_mono hsub htrunc_bdd).trans (le_csSup (hd_bddAbove n) (mem_range_self _))
  have hbdd_d : BddBelow (range d) := ⟨0, fun _ ⟨n, h⟩ ↦ h ▸ hd_nonneg n⟩
  have hlim : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hd_anti hbdd_d
  set l : ℝ := ⨅ n, d n
  have hl_nonneg : 0 ≤ l := le_ciInf hd_nonneg
  suffices hl_zero : l = 0 by exact hl_zero ▸ hlim
  by_contra hl_ne
  have hl_pos : 0 < l := lt_of_le_of_ne hl_nonneg (Ne.symm hl_ne)
  obtain ⟨δ, hδ, lam, hlam, hMK⟩ := hUMK l hl_pos
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right l hδ))).exists
  have hstep_le : d (n₀ + 1) ≤ l - lam := by
    have h0_le : 0 ≤ l - lam := by
      obtain ⟨α₀⟩ := (inferInstance : Nonempty (Dynamics.CodePrefix I m (n₀ + 1)))
      obtain ⟨_, y, _, rfl⟩ := Dynamics.codeImage_nonempty F.map α₀ hA_ne
      have hdist_lt : dist
          (fun i : Fin m ↦ Dynamics.evalCode F.map (α₀.child i) (fun ε ↦ y (Fin.cons i ε)))
          (fun i : Fin m ↦ Dynamics.evalCode F.map (α₀.child i) (fun ε ↦ y (Fin.cons i ε))) <
            l + δ := by
        simpa using add_pos hl_pos hδ
      have h1 := hMK α₀.rootSymbol _ _ hdist_lt
      have h2 : 0 ≤ dist
          (F.map α₀.rootSymbol
            (fun i ↦ Dynamics.evalCode F.map (α₀.child i) (fun ε ↦ y (Fin.cons i ε))))
          (F.map α₀.rootSymbol
            (fun i ↦ Dynamics.evalCode F.map (α₀.child i) (fun ε ↦ y (Fin.cons i ε)))) :=
        dist_nonneg
      linarith
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    refine Metric.diam_le_of_forall_dist_le h0_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Dynamics.evalCode_succ, Dynamics.evalCode_succ]
    have hmax_lt : dist
        (fun i : Fin m ↦ Dynamics.evalCode F.map (α.child i) (fun ε ↦ x (Fin.cons i ε)))
        (fun i : Fin m ↦ Dynamics.evalCode F.map (α.child i) (fun ε ↦ y (Fin.cons i ε))) <
          l + δ := by
      have hle_dn₀ : dist
          (fun i : Fin m ↦ Dynamics.evalCode F.map (α.child i) (fun ε ↦ x (Fin.cons i ε)))
          (fun i : Fin m ↦ Dynamics.evalCode F.map (α.child i) (fun ε ↦ y (Fin.cons i ε))) ≤
            d n₀ := by
        rw [dist_pi_le_iff (hd_nonneg n₀)]
        intro i
        have hci_bdd : Bornology.IsBounded (Dynamics.codeImage F.map (α.child i) A) :=
          hA_bdd.subset (hcode_sub (α.child i))
        have hx_mem : Dynamics.evalCode F.map (α.child i) (fun ε ↦ x (Fin.cons i ε)) ∈
            Dynamics.codeImage F.map (α.child i) A :=
          ⟨fun ε ↦ x (Fin.cons i ε), fun ε ↦ hx (Fin.cons i ε), rfl⟩
        have hy_mem : Dynamics.evalCode F.map (α.child i) (fun ε ↦ y (Fin.cons i ε)) ∈
            Dynamics.codeImage F.map (α.child i) A :=
          ⟨fun ε ↦ y (Fin.cons i ε), fun ε ↦ hy (Fin.cons i ε), rfl⟩
        exact (Metric.dist_le_diam_of_mem hci_bdd hx_mem hy_mem).trans
          (le_csSup (hd_bddAbove n₀) (mem_range_self (α.child i)))
      exact hle_dn₀.trans_lt hn₀
    exact (hMK α.rootSymbol _ _ hmax_lt).le
  have hl_le : l ≤ d (n₀ + 1) := ciInf_le hbdd_d (n₀ + 1)
  linarith

/-- **Remarks 1.14 & 1.16 (Canonical projection existence and uniqueness)**: for every code
$\gamma \in \Omega$, the intersection $\bigcap_{k \in \mathbb{N}}
\overline{f_{\gamma|_k}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}})}$ consists of a unique
point in $X$. -/
theorem GIFS.existsUnique_mem_iInter_closure_codeImage [CompleteSpace X] [Nonempty X]
    [Nonempty I] (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map)
    {C : ℝ} (γ : WeightedCodeSpace I m C) :
    ∃! x : X, x ∈ ⋂ k : ℕ,
      closure (Dynamics.codeImage F.map (γ.prefixOf k) (F.attractor hUMK : Set X)) := by
  let A : Set X := (F.attractor hUMK : Set X)
  have hA_sub := F.diagUnionMap_attractor_subset hUMK
  let S : ℕ → Set X := fun k ↦ closure (Dynamics.codeImage F.map (γ.prefixOf k) A)
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦
    (Dynamics.codeImage_nonempty F.map (γ.prefixOf k) (F.attractor hUMK).nonempty).closure
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦
    closure_mono (F.codeImage_prefixOf_succ_subset hA_sub γ k)
  let d : ℕ → ℝ := fun k ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m k ↦
    Metric.diam (Dynamics.codeImage F.map α A))
  have hd_bddAbove := F.bddAbove_range_diam_codeImage_attractor hUMK
  have hA_bdd : Bornology.IsBounded A := (F.attractor hUMK).isBounded
  have hdiam_le : ∀ k : ℕ, Metric.diam (S k) ≤ d k := fun k ↦ by
    rw [Metric.diam_closure]
    exact le_csSup (hd_bddAbove k) (mem_range_self (γ.prefixOf k))
  have hd_tend : Tendsto d atTop (𝓝 0) := F.tendsto_sup_diam_codeImage_attractor_zero hUMK
  choose seq hseq using fun k ↦ hS_ne k
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hd_tend.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpN : seq p ∈ S N := hS_anti hp (hseq p)
    have hqN : seq q ∈ S N := hS_anti hq (hseq q)
    have hSN_bdd : Bornology.IsBounded (S N) :=
      (hA_bdd.subset (F.codeImage_subset_of_diagUnionMap_subset hA_sub (γ.prefixOf N))).closure
    exact (Metric.dist_le_diam_of_mem hSN_bdd hpN hqN).trans_lt ((hdiam_le N).trans_lt hN)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, mem_iInter.mpr fun k ↦ ?_, fun y hy ↦ ?_⟩
  · refine isClosed_closure.mem_of_tendsto hx (eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
    exact hS_anti hn (hseq n)
  · refine eq_of_dist_eq_zero (le_antisymm (ge_of_tendsto' hd_tend fun k ↦ ?_) dist_nonneg)
    have hxS : x ∈ S k := by
      refine isClosed_closure.mem_of_tendsto hx (eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
      exact hS_anti hn (hseq n)
    have hyS : y ∈ S k := mem_iInter.mp hy k
    have hSk_bdd : Bornology.IsBounded (S k) :=
      (hA_bdd.subset (F.codeImage_subset_of_diagUnionMap_subset hA_sub (γ.prefixOf k))).closure
    exact (Metric.dist_le_diam_of_mem hSk_bdd hyS hxS).trans (hdiam_le k)

/-- **Remarks 1.14 & 1.16**: the canonical projection $\pi : \Omega \to X$ associated with a
uniformly Meir–Keeler GIFS $\mathcal{F}$, defined by $\{\pi(\gamma)\} =
\bigcap_{k \in \mathbb{N}} \overline{f_{\gamma|_k}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}})}$. -/
@[expose] noncomputable def GIFS.canonicalProj [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {C : ℝ}
    (γ : WeightedCodeSpace I m C) : X :=
  (F.existsUnique_mem_iInter_closure_codeImage hUMK γ).choose

lemma GIFS.canonicalProj_def [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {C : ℝ}
    (γ : WeightedCodeSpace I m C) :
    F.canonicalProj hUMK γ = (F.existsUnique_mem_iInter_closure_codeImage hUMK γ).choose := rfl

theorem GIFS.canonicalProj_mem_closure_codeImage [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {C : ℝ}
    (γ : WeightedCodeSpace I m C) (k : ℕ) :
    F.canonicalProj hUMK γ ∈
      closure (Dynamics.codeImage F.map (γ.prefixOf k) (F.attractor hUMK : Set X)) :=
  mem_iInter.mp (F.existsUnique_mem_iInter_closure_codeImage hUMK γ).choose_spec.1 k

theorem GIFS.eq_canonicalProj_of_mem_iInter [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {C : ℝ}
    {γ : WeightedCodeSpace I m C} {y : X}
    (hy : y ∈ ⋂ k : ℕ,
      closure (Dynamics.codeImage F.map (γ.prefixOf k) (F.attractor hUMK : Set X))) :
    y = F.canonicalProj hUMK γ :=
  (F.existsUnique_mem_iInter_closure_codeImage hUMK γ).choose_spec.2 y hy

/-- **Remarks 1.14 (ii) & 1.16 ($1$-indexed vs $0$-indexed cylinder intersection)**: intersecting
over $k \ge 1$ (`k + 1`) coincides with intersecting over $k \ge 0$. -/
@[simp] theorem GIFS.iInter_closure_codeImage_succ_eq [CompleteSpace X] [Nonempty X]
    [Nonempty I] (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {C : ℝ}
    (γ : WeightedCodeSpace I m C) :
    (⋂ k : ℕ,
      closure (Dynamics.codeImage F.map (γ.prefixOf (k + 1)) (F.attractor hUMK : Set X))) =
    (⋂ k : ℕ,
      closure (Dynamics.codeImage F.map (γ.prefixOf k) (F.attractor hUMK : Set X))) := by
  ext x
  simp only [mem_iInter]
  refine ⟨fun h k ↦ ?_, fun h k ↦ h (k + 1)⟩
  cases k with
  | zero =>
    have hA_fix : closure (Dynamics.diagUnionMap F.map (F.attractor hUMK : Set X)) =
        (F.attractor hUMK : Set X) :=
      congrArg SetLike.coe (F.diagFractalOp_attractor hUMK)
    have hA_sub : Dynamics.diagUnionMap F.map (F.attractor hUMK : Set X) ⊆
        (F.attractor hUMK : Set X) :=
      subset_closure.trans hA_fix.le
    exact closure_mono (F.codeImage_prefixOf_succ_subset hA_sub γ 0) (h 0)
  | succ k => exact h k

/-- **Remark 1.14 (ii) (Attractor existence and uniqueness for right-continuous comparison
functions)**: every GIFS on a nonempty complete metric space whose constitutive maps are
$\varphi$-contractions for a right-continuous comparison function $\varphi$ admits a unique
attractor in $\mathcal{B}(X)$. -/
theorem GIFS.existsUnique_fixedPoint_diagFractalOp_of_comparison [CompleteSpace X] [Nonempty X]
    [Nonempty I] (F : GIFS I X m) {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    ∃! A : ClosedBoundeds X, F.diagFractalOp A = A :=
  F.existsUnique_fixedPoint_diagFractalOp
    (isUniformlyMeirKeeler_of_isRightContComparisonFunction hφ_rc hφ)

/-- **Remarks 1.14 (ii) & 1.16 ($A_{\mathcal{F}} = \overline{\pi(\Omega)}$)**: for every uniformly
Meir–Keeler GIFS on a nonempty complete metric space, the closure of the range of the canonical
projection $\pi : \Omega \to X$ equals the attractor $A_{\mathcal{F}}$. -/
theorem GIFS.closure_range_canonicalProj_eq_attractor [CompleteSpace X] [Nonempty X] [Nonempty I]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) (C : ℝ) :
    closure (Set.range (F.canonicalProj hUMK (C := C))) = (F.attractor hUMK : Set X) := by
  let A : Set X := (F.attractor hUMK : Set X)
  have hA_closed : IsClosed A := (F.attractor hUMK).isClosed
  have hA_fix : closure (Dynamics.diagUnionMap F.map A) = A :=
    congrArg SetLike.coe (F.diagFractalOp_attractor hUMK)
  have hA_sub := F.diagUnionMap_attractor_subset hUMK
  refine le_antisymm ?_ ?_
  · refine closure_minimal ?_ hA_closed
    rintro _ ⟨γ, rfl⟩
    have h0 := F.canonicalProj_mem_closure_codeImage hUMK γ 0
    rwa [Dynamics.codeImage_zero, hA_closed.closure_eq] at h0
  · have hdens : ∀ k : ℕ,
        A ⊆ closure (⋃ α : Dynamics.CodePrefix I m k, Dynamics.codeImage F.map α A) := by
      intro k
      induction k with
      | zero =>
        intro x hx
        refine subset_closure (mem_iUnion.mpr ⟨Dynamics.CodePrefix.empty I m, ?_⟩)
        rwa [Dynamics.codeImage_zero]
      | succ k ih =>
        let D : Set X := ⋃ α : Dynamics.CodePrefix I m k, Dynamics.codeImage F.map α A
        have hstep_eq : (⋃ α : Dynamics.CodePrefix I m (k + 1), Dynamics.codeImage F.map α A) =
            Dynamics.diagUnionMap F.map D := by
          rw [← Dynamics.iterate_diagUnionMap_eq_iUnion_codeImage F.map (k + 1) A,
            Function.iterate_succ_apply',
            Dynamics.iterate_diagUnionMap_eq_iUnion_codeImage F.map k A]
        rw [hstep_eq, ← hA_fix]
        refine closure_minimal ?_ isClosed_closure
        intro y hy
        obtain ⟨i, x, hx, rfl⟩ := (Dynamics.mem_diagUnionMap_iff F.map A y).mp hy
        have hx_mem : x ∈ closure (Set.pi Set.univ (fun _ : Fin m ↦ D)) := by
          rw [closure_pi_set]
          exact fun r _ ↦ ih (hx r)
        have himg := image_closure_subset_closure_image (F.continuous_map i)
          (mem_image_of_mem _ hx_mem)
        refine closure_mono ?_ himg
        rintro _ ⟨w, hw, rfl⟩
        exact (Dynamics.mem_diagUnionMap_iff F.map D _).mpr ⟨i, w, fun r ↦ hw r trivial, rfl⟩
    intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    let d : ℕ → ℝ := fun k ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m k ↦
      Metric.diam (Dynamics.codeImage F.map α A))
    have hd_bddAbove := F.bddAbove_range_diam_codeImage_attractor hUMK
    obtain ⟨k, hk⟩ := ((F.tendsto_sup_diam_codeImage_attractor_zero hUMK).eventually
      (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨z, hz, haz⟩ := Metric.mem_closure_iff.mp (hdens k ha) (ε / 2) (half_pos hε)
    obtain ⟨α, hα⟩ := mem_iUnion.mp hz
    obtain ⟨i₀⟩ := ‹Nonempty I›
    let γ : WeightedCodeSpace I m C := ⟨α.extendConst i₀⟩
    have hγ_pref : γ.prefixOf k = α := Dynamics.CodeSpace.prefixOf_extendConst α i₀
    have hz_clos : z ∈ closure (Dynamics.codeImage F.map α A) := subset_closure hα
    have hπ_clos : F.canonicalProj hUMK γ ∈ closure (Dynamics.codeImage F.map α A) := by
      simpa [hγ_pref] using F.canonicalProj_mem_closure_codeImage hUMK γ k
    have hclos_bdd : Bornology.IsBounded (closure (Dynamics.codeImage F.map α A)) :=
      ((F.attractor hUMK).isBounded.subset
        (F.codeImage_subset_of_diagUnionMap_subset hA_sub α)).closure
    have hzπ : dist z (F.canonicalProj hUMK γ) < ε / 2 := by
      calc dist z (F.canonicalProj hUMK γ)
          ≤ Metric.diam (closure (Dynamics.codeImage F.map α A)) :=
            Metric.dist_le_diam_of_mem hclos_bdd hz_clos hπ_clos
        _ = Metric.diam (Dynamics.codeImage F.map α A) := by rw [Metric.diam_closure]
        _ ≤ d k := le_csSup (hd_bddAbove k) (mem_range_self α)
        _ < ε / 2 := hk
    refine ⟨F.canonicalProj hUMK γ, mem_range_self γ, ?_⟩
    linarith [dist_triangle a z (F.canonicalProj hUMK γ)]

/-- On a compact metric space $X$, any finite family of continuous multi-step Meir–Keeler maps
$(f_i)_{i \in I}$ is uniformly Meir–Keeler. -/
theorem GIFS.isUniformlyMeirKeeler_of_finite_compactSpace [Finite I] [CompactSpace X]
    (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    IsUniformlyMeirKeeler F.map := by
  cases nonempty_fintype I
  intro ε hε
  rcases isEmpty_or_nonempty I with hempI | hneI
  · exact ⟨1, zero_lt_one, ε / 2, half_pos hε, fun i ↦ (hempI.false i).elim⟩
  · choose δ hδ_pos hδ_spec using fun i : I ↦ hMK i ε hε
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
    let K : Set ((Fin m → X) × (Fin m → X)) :=
      {p | dist p.1 p.2 ≤ ε + δ₀ / 2}
    have hK_closed : IsClosed K :=
      isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    have hK_compact : IsCompact K := hK_closed.isCompact
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine ⟨δ₀ / 2, half_pos hδ₀_pos, ε / 2, half_pos hε, fun i x y hxy ↦ ?_⟩
      exfalso
      have hmem : (x, y) ∈ K := hxy.le
      rw [hK_emp] at hmem
      exact hmem
    · have hex_max : ∀ i : I, ∃ p₀ ∈ K,
          ∀ p ∈ K, dist (F.map i p.1) (F.map i p.2) ≤ dist (F.map i p₀.1) (F.map i p₀.2) := by
        intro i
        have hcont : Continuous (fun p : (Fin m → X) × (Fin m → X) ↦
            dist (F.map i p.1) (F.map i p.2)) :=
          ((F.continuous_map i).comp continuous_fst).dist
            ((F.continuous_map i).comp continuous_snd)
        exact hK_compact.exists_isMaxOn hK_ne hcont.continuousOn
      choose p₀ hp₀_mem hp₀_max using hex_max
      let M_i : I → ℝ := fun i ↦ dist (F.map i (p₀ i).1) (F.map i (p₀ i).2)
      have hMi_lt : ∀ i : I, M_i i < ε := fun i ↦ by
        have hδ_le : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
        have h1 : dist (p₀ i).1 (p₀ i).2 ≤ ε + δ₀ / 2 := hp₀_mem i
        exact hδ_spec i (p₀ i).1 (p₀ i).2 (by linarith)
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty M_i
      have hM_lt : M < ε :=
        (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hMi_lt i
      let l : ℝ := (ε - M) / 2
      have hl : 0 < l := half_pos (sub_pos.mpr hM_lt)
      refine ⟨δ₀ / 2, half_pos hδ₀_pos, l, hl, fun i x y hxy ↦ ?_⟩
      have hle_M : dist (F.map i x) (F.map i y) ≤ M :=
        (hp₀_max i (x, y) hxy.le).trans (Finset.le_sup' M_i (Finset.mem_univ i))
      have hM_lt_l : M < ε - l := by
        change M < ε - (ε - M) / 2
        linarith
      exact hle_M.trans_lt hM_lt_l

end UniformMeirKeelerAttractor

section CompactHyperspaceAttractor

variable {I X : Type*} [MetricSpace X] {m : ℕ}

/-- **Theorem 1.13 (Strobin–Swaczyna)**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$
on a nonempty complete metric space with finite nonempty $I$ whose constitutive maps are
$\varphi$-contractions for a Matkowski–Rus comparison function $\varphi$, there exists a unique
compact attractor $A_{\mathcal{F}} \in \mathcal{K}(X)$ satisfying
$\mathcal{F}_{\mathcal{F}}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}}) = A_{\mathcal{F}}$. -/
theorem GIFS.existsUnique_fixedPoint_compactFractalOp_of_phi [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] (F : GIFS I X m) {φ : ℝ → ℝ}
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    ∃! K : NonemptyCompacts X, F.compactFractalOp (fun _ ↦ K) = K := by
  have hgen : ∀ i : I, IsGenMatkowskiContraction (F.map i) :=
    fun i ↦ (hφ i).isGenMatkowskiContraction
  have heq : F.compactFractalOp =
      NonemptyCompacts.multiStepHutchinsonOp F.map (fun i ↦ (hgen i).continuous) := rfl
  rw [heq]
  exact NonemptyCompacts.existsUnique_fixedPoint_multiStepHutchinsonOp hgen

/-- **Theorem 1.13 (Right-continuous comparison function specialization)**: specialization of
`existsUnique_fixedPoint_compactFractalOp_of_phi` to Definition 1.7 comparison functions. -/
theorem GIFS.existsUnique_fixedPoint_compactFractalOp_of_rightCont [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] (F : GIFS I X m) {φ : ℝ → ℝ}
    (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ (i : I) (x y : Fin m → X), dist (F.map i x) (F.map i y) ≤ φ (dist x y)) :
    ∃! K : NonemptyCompacts X, F.compactFractalOp (fun _ ↦ K) = K :=
  F.existsUnique_fixedPoint_compactFractalOp_of_phi
    (fun i ↦ hφ_rc.isMultiStepPhiContraction (hφ i))

/-- **Hyperspace Multi-Step Meir–Keeler Theorem (Dumitru)**: for any GIFS with finite nonempty
index set $I$ whose constitutive maps are multi-step Meir–Keeler, the compact fractal operator
$\mathcal{F}_{\mathcal{F}} : (\mathcal{K}(X))^m \to \mathcal{K}(X)$ is multi-step Meir–Keeler. -/
theorem GIFS.isMultiStepMeirKeeler_compactFractalOp [Finite I] [Nonempty I] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    IsMultiStepMeirKeeler F.compactFractalOp := by
  cases nonempty_fintype I
  intro ε hε
  choose δ hδ_pos hδ_spec using fun i : I ↦ hMK i ε hε
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
  have hdir : ∀ (K L : Fin m → NonemptyCompacts X), dist K L < ε + δ₀ →
      sSup ((fun u ↦ infDist u (F.compactFractalOp L : Set X)) ''
        (F.compactFractalOp K : Set X)) < ε := by
    intro K L hKL
    let A : NonemptyCompacts X := F.compactFractalOp K
    let B : NonemptyCompacts X := F.compactFractalOp L
    have hcont : Continuous (fun u : X ↦ infDist u (B : Set X)) :=
      continuous_infDist_pt (B : Set X)
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
      A.isCompact.exists_isMaxOn A.nonempty hcont.continuousOn
    have hsSup_le : sSup ((fun u ↦ infDist u (B : Set X)) '' (A : Set X)) ≤
        infDist u₀ (B : Set X) := by
      refine csSup_le (A.nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hu₀_max hu
    refine hsSup_le.trans_lt ?_
    have hu₀_union : u₀ ∈ ⋃ i : I, F.map i '' Set.pi Set.univ (fun r ↦ (K r : Set X)) := hu₀_mem
    obtain ⟨i₀, x, hx, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hu₀_union
    have hex_y : ∀ r : Fin m, ∃ y ∈ (L r : Set X), dist (x r) y < ε + δ₀ := fun r ↦ by
      obtain ⟨y, hy, hxy⟩ := (L r).isCompact.exists_infDist_eq_dist (L r).nonempty (x r)
      have hdube : infDist (x r) (L r : Set X) ≤ dist (K r) (L r) := by
        rw [← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq]
        exact ClosedBoundeds.infDist_le_dist_of_mem (s := (K r).toClosedBoundeds)
          (t := (L r).toClosedBoundeds) (hx r trivial)
      exact ⟨y, hy, (hxy.symm.le.trans hdube).trans_lt ((dist_le_pi_dist K L r).trans_lt hKL)⟩
    choose y hy_mem hy_dist using hex_y
    have hxy_lt : dist x y < ε + δ i₀ := by
      have hδ_le : δ₀ ≤ δ i₀ := Finset.inf'_le δ (Finset.mem_univ i₀)
      have hpos : 0 < ε + δ₀ := add_pos hε hδ₀_pos
      have hxy_le : dist x y < ε + δ₀ := by
        rcases eq_or_ne m 0 with rfl | hm0
        · have heq : x = y := funext fun r ↦ r.elim0
          simpa [heq] using hpos
        · have : NeZero m := ⟨hm0⟩
          rw [dist_fin_pi_eq_sup']
          exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun r _ ↦ hy_dist r
      exact hxy_le.trans_le (add_le_add_right hδ_le ε)
    have hfy_mem : F.map i₀ y ∈ (B : Set X) :=
      mem_iUnion.mpr ⟨i₀, mem_image_of_mem _ fun r _ ↦ hy_mem r⟩
    exact (infDist_le_dist_of_mem hfy_mem).trans_lt (hδ_spec i₀ x y hxy_lt)
  refine ⟨δ₀, hδ₀_pos, fun K L hKL ↦ ?_⟩
  rw [← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq,
    ClosedBoundeds.dist_eq_max_sSup_infDist]
  simp only [NonemptyCompacts.coe_toClosedBoundeds]
  have hLK : dist L K < ε + δ₀ := by rwa [dist_comm]
  exact max_lt (hdir K L hKL) (hdir L K hLK)

/-- **Finite Meir–Keeler Compact Attractor Existence and Uniqueness (Dumitru)**: on any nonempty
complete metric space $X$ (without requiring $X$ itself to be compact), every GIFS of order
$m \ge 1$ with finite nonempty $I$ and multi-step Meir–Keeler maps admits a unique compact
attractor $A_{\mathcal{F}} \in \mathcal{K}(X)$ satisfying
$\mathcal{F}_{\mathcal{F}}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}}) = A_{\mathcal{F}}$. -/
theorem GIFS.existsUnique_fixedPoint_compactFractalOp [Finite I] [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    ∃! K : NonemptyCompacts X, F.compactFractalOp (fun _ ↦ K) = K :=
  (F.isMultiStepMeirKeeler_compactFractalOp hMK).existsUnique_isPresicFixedPoint

/-- The unique compact attractor $A_{\mathcal{F}} \in \mathcal{K}(X)$ of a finite Meir–Keeler
GIFS on a nonempty complete metric space. -/
@[expose] noncomputable def GIFS.compactAttractor [Finite I] [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    NonemptyCompacts X :=
  (F.existsUnique_fixedPoint_compactFractalOp hMK).choose

lemma GIFS.compactAttractor_def [Finite I] [CompleteSpace X] [Nonempty X] [Nonempty I] [NeZero m]
    (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    F.compactAttractor hMK = (F.existsUnique_fixedPoint_compactFractalOp hMK).choose := rfl

@[simp, grind =] theorem GIFS.compactFractalOp_compactAttractor [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    F.compactFractalOp (fun _ ↦ F.compactAttractor hMK) = F.compactAttractor hMK :=
  (F.existsUnique_fixedPoint_compactFractalOp hMK).choose_spec.1

theorem GIFS.eq_compactAttractor_of_fixed [Finite I] [CompleteSpace X] [Nonempty X] [Nonempty I]
    [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i))
    {K : NonemptyCompacts X} (hK : F.compactFractalOp (fun _ ↦ K) = K) :
    K = F.compactAttractor hMK :=
  (F.existsUnique_fixedPoint_compactFractalOp hMK).choose_spec.2 K hK

/-- **Section 2.D (Compact-vs-closed-bounded attractor compatibility)**: when $I$ is finite and
$(f_i)_{i \in I}$ is uniformly Meir–Keeler, the closed-bounded attractor `F.attractor hUMK` lies
in $\mathcal{K}(X)$ and coincides with `(F.compactAttractor ...).toClosedBoundeds`. -/
theorem GIFS.toClosedBoundeds_compactAttractor_eq_attractor [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] (F : GIFS I X m)
    (hUMK : IsUniformlyMeirKeeler F.map) :
    (F.compactAttractor hUMK.isMultiStepMeirKeeler).toClosedBoundeds = F.attractor hUMK := by
  refine F.eq_attractor_of_fixed hUMK ?_
  rw [F.diagFractalOp_apply, F.fractalOp_toClosedBoundeds, F.compactFractalOp_compactAttractor]

private noncomputable def GIFS.restrictToCompactFixed [Finite I] [Nonempty I] (F : GIFS I X m)
    (K : NonemptyCompacts X) (hK : F.compactFractalOp (fun _ ↦ K) = K) : GIFS I K m where
  map i x := ⟨F.map i (fun r ↦ (x r : X)), by
    have hmem : F.map i (fun r ↦ (x r : X)) ∈ (F.compactFractalOp (fun _ ↦ K) : Set X) :=
      mem_iUnion.mpr ⟨i, mem_image_of_mem _ fun r _ ↦ (x r).2⟩
    rwa [hK] at hmem⟩
  continuous_map i := by
    refine Continuous.subtype_mk ?_ _
    exact (F.continuous_map i).comp (continuous_pi fun r ↦ continuous_subtype_val.comp
      (continuous_apply r))
  isBounded_iUnion_image _ _ := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
    exact isCompact_univ.isBounded.subset (subset_univ _)

private lemma evalCode_restrictToCompactFixed [Finite I] [Nonempty I] (F : GIFS I X m)
    (K : NonemptyCompacts X) (hK : F.compactFractalOp (fun _ ↦ K) = K) :
    ∀ {n : ℕ} (α : Dynamics.CodePrefix I m n) (x : (Fin n → Fin m) → K),
      ((Dynamics.evalCode (F.restrictToCompactFixed K hK).map α x : K) : X) =
        Dynamics.evalCode F.map α (fun ε ↦ (x ε : X))
  | 0, _, _ => rfl
  | n + 1, α, x => by
    rw [Dynamics.evalCode_succ, Dynamics.evalCode_succ]
    dsimp only [GIFS.restrictToCompactFixed]
    congr 1
    ext i
    exact evalCode_restrictToCompactFixed F K hK (α.child i) (fun ε ↦ x (Fin.cons i ε))

/-- **Remarks 1.14 & 1.16 (Uniform cylinder diameter decay on $\mathcal{K}(X)$)**: for any finite
Meir–Keeler GIFS on a nonempty complete metric space, $\sup_{\alpha \in {}_n\Omega}
\mathrm{diam}(f_\alpha(A_{\mathcal{F}}, \dots, A_{\mathcal{F}})) \to 0$ as $n \to \infty$ (without
requiring $X$ to be compact). -/
theorem GIFS.tendsto_sup_diam_codeImage_compactAttractor_zero [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m n ↦
      Metric.diam (Dynamics.codeImage F.map α (F.compactAttractor hMK : Set X)))) atTop
      (𝓝 0) := by
  let K : NonemptyCompacts X := F.compactAttractor hMK
  have hK : F.compactFractalOp (fun _ ↦ K) = K := F.compactFractalOp_compactAttractor hMK
  have : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  have : CompleteSpace K := K.isCompact.isComplete.completeSpace_coe
  have : Nonempty K := K.nonempty.to_subtype
  let F_sub : GIFS I K m := F.restrictToCompactFixed K hK
  have hMK_sub : ∀ i : I, IsMultiStepMeirKeeler (F_sub.map i) := by
    intro i ε hε
    obtain ⟨δ, hδ, h⟩ := hMK i ε hε
    refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
    have hdist : dist (fun r ↦ (x r : X)) (fun r ↦ (y r : X)) = dist x y := by
      rw [dist_fin_pi_eq_sup', dist_fin_pi_eq_sup']
      rfl
    exact h (fun r ↦ (x r : X)) (fun r ↦ (y r : X)) (hdist.trans_lt hxy)
  have hUMK_sub : IsUniformlyMeirKeeler F_sub.map :=
    F_sub.isUniformlyMeirKeeler_of_finite_compactSpace hMK_sub
  let univK : ClosedBoundeds K :=
    ⟨Set.univ, isClosedBounded_iff.mpr ⟨Set.univ_nonempty, isClosed_univ, isCompact_univ.isBounded⟩⟩
  have huniv_fix : F_sub.diagFractalOp univK = univK := by
    ext z
    change z ∈ (F_sub.diagFractalOp univK : Set K) ↔ z ∈ (univK : Set K)
    rw [F_sub.coe_diagFractalOp]
    simp only [univK, ClosedBoundeds.coe_mk, mem_univ, iff_true]
    refine subset_closure ?_
    have hz_mem : (z : X) ∈ ⋃ i : I, F.map i '' Set.pi Set.univ (fun _ ↦ (K : Set X)) := by
      rw [← F.coe_compactFractalOp, hK]
      exact z.2
    obtain ⟨i, hx_img⟩ := mem_iUnion.mp hz_mem
    obtain ⟨x, hx, hx_eq⟩ := hx_img
    refine (Dynamics.mem_diagUnionMap_iff F_sub.map Set.univ z).mpr
      ⟨i, fun r ↦ ⟨x r, hx r trivial⟩, fun _ ↦ trivial, ?_⟩
    ext
    exact hx_eq
  have hattr_sub : (F_sub.attractor hUMK_sub : Set K) = Set.univ :=
    congrArg SetLike.coe (F_sub.eq_attractor_of_fixed hUMK_sub huniv_fix).symm
  have hdiam_eq : ∀ {n : ℕ} (α : Dynamics.CodePrefix I m n),
      Metric.diam (Dynamics.codeImage F.map α (K : Set X)) =
        Metric.diam (Dynamics.codeImage F_sub.map α (F_sub.attractor hUMK_sub : Set K)) := by
    intro n α
    have himg : Dynamics.codeImage F.map α (K : Set X) =
        Subtype.val '' Dynamics.codeImage F_sub.map α (F_sub.attractor hUMK_sub : Set K) := by
      rw [hattr_sub]
      ext y
      simp only [Dynamics.mem_codeImage_iff, Dynamics.mem_cubeSet_iff, mem_image, mem_univ,
        implies_true, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Dynamics.evalCode F_sub.map α (fun ε ↦ ⟨x ε, hx ε⟩),
          ⟨fun ε ↦ ⟨x ε, hx ε⟩, rfl⟩, evalCode_restrictToCompactFixed F K hK α _⟩
      · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
        exact ⟨fun ε ↦ (x ε : X), fun ε ↦ (x ε).2,
          (evalCode_restrictToCompactFixed F K hK α x).symm⟩
    rw [himg, isometry_subtype_coe.diam_image]
  change Tendsto (fun n : ℕ ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m n ↦
    Metric.diam (Dynamics.codeImage F.map α (K : Set X)))) atTop (𝓝 0)
  simp_rw [hdiam_eq]
  exact F_sub.tendsto_sup_diam_codeImage_attractor_zero hUMK_sub

/-- **Remark 1.14 (i) (Unclosed cylinder intersection for finite $I$)**: for every finite
Meir–Keeler GIFS on a nonempty complete metric space and every $\gamma \in \Omega$, the unclosed
intersection $\bigcap_{k \in \mathbb{N}^*} f_{\gamma|_k}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}})$
(as well as $\bigcap_{k \in \mathbb{N}}$) consists of a unique element in $X$. -/
theorem GIFS.existsUnique_mem_iInter_codeImage_compactAttractor [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) {C : ℝ}
    (γ : WeightedCodeSpace I m C) :
    ∃! x : X, x ∈ ⋂ k : ℕ,
      Dynamics.codeImage F.map (γ.prefixOf (k + 1)) (F.compactAttractor hMK : Set X) := by
  let K : Set X := (F.compactAttractor hMK : Set X)
  have hK_comp : IsCompact K := (F.compactAttractor hMK).isCompact
  have hK_ne : K.Nonempty := (F.compactAttractor hMK).nonempty
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_sub : Dynamics.diagUnionMap F.map K ⊆ K := by
    have heq : Dynamics.diagUnionMap F.map K = K := by
      simpa only [F.coe_compactFractalOp, Dynamics.diagUnionMap_def] using
        congrArg SetLike.coe (F.compactFractalOp_compactAttractor hMK)
    exact heq.le
  let S : ℕ → Set X := fun k ↦ Dynamics.codeImage F.map (γ.prefixOf (k + 1)) K
  have hS_comp : ∀ k, IsCompact (S k) := fun k ↦
    Dynamics.isCompact_codeImage F.map F.continuous_map (γ.prefixOf (k + 1)) hK_comp
  have hS_closed : ∀ k, IsClosed (S k) := fun k ↦ (hS_comp k).isClosed
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦
    Dynamics.codeImage_nonempty F.map (γ.prefixOf (k + 1)) hK_ne
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦
    F.codeImage_prefixOf_succ_subset hK_sub γ (k + 1)
  let d : ℕ → ℝ := fun n ↦ sSup (Set.range fun α : Dynamics.CodePrefix I m n ↦
    Metric.diam (Dynamics.codeImage F.map α K))
  have hd_bddAbove : ∀ n : ℕ, BddAbove (Set.range fun α : Dynamics.CodePrefix I m n ↦
      Metric.diam (Dynamics.codeImage F.map α K)) := fun n ↦ by
    refine ⟨Metric.diam K, ?_⟩
    rintro _ ⟨α, rfl⟩
    exact Metric.diam_mono (F.codeImage_subset_of_diagUnionMap_subset hK_sub α) hK_bdd
  have hdiam_le : ∀ k : ℕ, Metric.diam (S k) ≤ d (k + 1) := fun k ↦
    le_csSup (hd_bddAbove (k + 1)) (mem_range_self (γ.prefixOf (k + 1)))
  have hd_tend : Tendsto (fun k ↦ d (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (F.tendsto_sup_diam_codeImage_compactAttractor_zero hMK)
  choose seq hseq using hS_ne
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hd_tend.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    exact (Metric.dist_le_diam_of_mem (hS_comp N).isBounded (hS_anti hp (hseq p))
      (hS_anti hq (hseq q))).trans_lt ((hdiam_le N).trans_lt hN)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, mem_iInter.mpr fun k ↦ ?_, fun y hy ↦ ?_⟩
  · exact (hS_closed k).mem_of_tendsto hx (eventually_atTop.mpr ⟨k, fun n hn ↦ hS_anti hn (hseq n)⟩)
  · refine eq_of_dist_eq_zero (le_antisymm (ge_of_tendsto' hd_tend fun k ↦ ?_) dist_nonneg)
    have hxS : x ∈ S k :=
      (hS_closed k).mem_of_tendsto hx (eventually_atTop.mpr ⟨k, fun n hn ↦ hS_anti hn (hseq n)⟩)
    exact (Metric.dist_le_diam_of_mem (hS_comp k).isBounded (mem_iInter.mp hy k) hxS).trans
      (hdiam_le k)

/-- **Remark 1.14 (i)**: the canonical projection $\pi : \Omega \to X$ associated with a finite
Meir–Keeler GIFS on a nonempty complete metric space, defined by $\{\pi(\gamma)\} =
\bigcap_{k \in \mathbb{N}^*} f_{\gamma|_k}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}})$. -/
@[expose] noncomputable def GIFS.compactCanonicalProj [Finite I] [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i))
    {C : ℝ} (γ : WeightedCodeSpace I m C) : X :=
  (F.existsUnique_mem_iInter_codeImage_compactAttractor hMK γ).choose

lemma GIFS.compactCanonicalProj_def [Finite I] [CompleteSpace X] [Nonempty X] [Nonempty I]
    [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) {C : ℝ}
    (γ : WeightedCodeSpace I m C) :
    F.compactCanonicalProj hMK γ =
      (F.existsUnique_mem_iInter_codeImage_compactAttractor hMK γ).choose := rfl

theorem GIFS.compactCanonicalProj_mem_codeImage [Finite I] [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i))
    {C : ℝ} (γ : WeightedCodeSpace I m C) (k : ℕ) :
    F.compactCanonicalProj hMK γ ∈
      Dynamics.codeImage F.map (γ.prefixOf k) (F.compactAttractor hMK : Set X) := by
  cases k with
  | zero =>
    have h1 := mem_iInter.mp
      (F.existsUnique_mem_iInter_codeImage_compactAttractor hMK γ).choose_spec.1 0
    have hK_sub : Dynamics.diagUnionMap F.map (F.compactAttractor hMK : Set X) ⊆
        (F.compactAttractor hMK : Set X) := by
      have heq : Dynamics.diagUnionMap F.map (F.compactAttractor hMK : Set X) =
          (F.compactAttractor hMK : Set X) := by
        simpa only [F.coe_compactFractalOp, Dynamics.diagUnionMap_def] using
          congrArg SetLike.coe (F.compactFractalOp_compactAttractor hMK)
      exact heq.le
    exact F.codeImage_prefixOf_succ_subset hK_sub γ 0 h1
  | succ k =>
    exact mem_iInter.mp
      (F.existsUnique_mem_iInter_codeImage_compactAttractor hMK γ).choose_spec.1 k

theorem GIFS.eq_compactCanonicalProj_of_mem_iInter [Finite I] [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i))
    {C : ℝ} {γ : WeightedCodeSpace I m C} {y : X}
    (hy : y ∈ ⋂ k : ℕ,
      Dynamics.codeImage F.map (γ.prefixOf (k + 1)) (F.compactAttractor hMK : Set X)) :
    y = F.compactCanonicalProj hMK γ :=
  (F.existsUnique_mem_iInter_codeImage_compactAttractor hMK γ).choose_spec.2 y hy

/-- When $I$ is finite and $(f_i)_{i \in I}$ is uniformly Meir–Keeler, `compactCanonicalProj` and
`canonicalProj` coincide identically. -/
theorem GIFS.compactCanonicalProj_eq_canonicalProj [Finite I] [CompleteSpace X] [Nonempty X]
    [Nonempty I] [NeZero m] (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) {C : ℝ} :
    F.compactCanonicalProj hUMK.isMultiStepMeirKeeler (C := C) = F.canonicalProj hUMK := by
  ext γ
  refine F.eq_canonicalProj_of_mem_iInter hUMK (mem_iInter.mpr fun k ↦ ?_)
  have hattr : (F.compactAttractor hUMK.isMultiStepMeirKeeler : Set X) =
      (F.attractor hUMK : Set X) :=
    congrArg SetLike.coe (F.toClosedBoundeds_compactAttractor_eq_attractor hUMK)
  rw [← hattr]
  exact subset_closure (F.compactCanonicalProj_mem_codeImage hUMK.isMultiStepMeirKeeler γ k)

/-- **Remark 1.14 (i) & (ii) ($A_{\mathcal{F}} = \overline{\pi(\Omega)}$ on $\mathcal{K}(X)$)**:
for every finite Meir–Keeler GIFS on a nonempty complete metric space, the closure of the range of
`compactCanonicalProj` equals `compactAttractor`. -/
theorem GIFS.closure_range_compactCanonicalProj_eq_compactAttractor [Finite I] [CompleteSpace X]
    [Nonempty X] [Nonempty I] [NeZero m] (F : GIFS I X m)
    (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) (C : ℝ) :
    closure (Set.range (F.compactCanonicalProj hMK (C := C))) =
      (F.compactAttractor hMK : Set X) := by
  let K : Set X := (F.compactAttractor hMK : Set X)
  have hK_comp : IsCompact K := (F.compactAttractor hMK).isCompact
  have hK_eq : Dynamics.diagUnionMap F.map K = K := by
    simpa only [F.coe_compactFractalOp, Dynamics.diagUnionMap_def] using
      congrArg SetLike.coe (F.compactFractalOp_compactAttractor hMK)
  refine le_antisymm ?_ ?_
  · refine closure_minimal ?_ hK_comp.isClosed
    rintro _ ⟨γ, rfl⟩
    have h0 := F.compactCanonicalProj_mem_codeImage hMK γ 0
    rwa [Dynamics.codeImage_zero] at h0
  · intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hd_bddAbove : ∀ k : ℕ, BddAbove (Set.range fun α : Dynamics.CodePrefix I m k ↦
        Metric.diam (Dynamics.codeImage F.map α K)) := fun k ↦ by
      refine ⟨Metric.diam K, ?_⟩
      rintro _ ⟨α, rfl⟩
      exact Metric.diam_mono (F.codeImage_subset_of_diagUnionMap_subset hK_eq.le α)
        hK_comp.isBounded
    obtain ⟨k, hk⟩ := ((F.tendsto_sup_diam_codeImage_compactAttractor_zero hMK).eventually
      (gt_mem_nhds hε)).exists
    have ha_union : a ∈ ⋃ α : Dynamics.CodePrefix I m k, Dynamics.codeImage F.map α K := by
      rw [← Dynamics.eq_iUnion_codeImage_of_diagUnionMap_eq F.map hK_eq k]
      exact ha
    obtain ⟨α, hα⟩ := mem_iUnion.mp ha_union
    obtain ⟨i₀⟩ := ‹Nonempty I›
    let γ : WeightedCodeSpace I m C := ⟨α.extendConst i₀⟩
    have hγ_pref : γ.prefixOf k = α := Dynamics.CodeSpace.prefixOf_extendConst α i₀
    have hπ_mem : F.compactCanonicalProj hMK γ ∈ Dynamics.codeImage F.map α K := by
      rw [← hγ_pref]
      exact F.compactCanonicalProj_mem_codeImage hMK γ k
    have hci_bdd : Bornology.IsBounded (Dynamics.codeImage F.map α K) :=
      hK_comp.isBounded.subset (F.codeImage_subset_of_diagUnionMap_subset hK_eq.le α)
    refine ⟨F.compactCanonicalProj hMK γ, mem_range_self γ, ?_⟩
    exact (Metric.dist_le_diam_of_mem hci_bdd hα hπ_mem).trans_lt
      ((le_csSup (hd_bddAbove k) (mem_range_self α)).trans_lt hk)

end CompactHyperspaceAttractor

end Papers.arxiv_1803_06933
