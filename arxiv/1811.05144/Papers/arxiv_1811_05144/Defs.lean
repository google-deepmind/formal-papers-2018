module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v2),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.MordukhovichCriterion
public import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Objects, Partial Calculus, MFCQ, and Multipliers (`arXiv:1811.05144v2`)

Foundational problem objects, partial gradient and Hessian symmetry identities, Mangasarian–
Fromovitz constraint qualification (`MFCQ`), Robinson stability, and Lagrange multiplier
characterizations for the smooth parametric optimization problem `(P_w)` under total
perturbations.

## Main declarations

- **Problem objects**: `constraintSet`, `jointDomain`, `indicatorNonpos`, `compositeIndicator`,
  `partialGradX`, `partialGradW`, `partialSubdiffX`, `stationarySet`, `extendedStationarySet`,
  `mem_innerLimitingSubdiff_indicatorNonpos_iff`, `compositeIndicator_eq_charIndicator_jointDomain`,
  `compositeIndicator_toLp_eq_charIndicator_constraintSet`,
  `partialSubdiffX_eq_innerLimitingNormalCone_of_mem`, `partialSubdiffX_eq_innerLimitingNormalCone`,
  `mem_stationarySet_iff_zero_mem_add_normalCone`,
  `mem_stationarySet_iff_zero_mem_add_partialSubdiffX`, `extendedStationarySet_toLp_zero_eq`.
- **Calculus & symmetry**: `hessianXX`, `hessianXW`, `hessianWX`, `partialGradX_eq_fst_gradient`,
  `partialGradW_eq_snd_gradient`, `gradient_eq_toLp_partialGrad`, `contDiffAt_partialGradX`,
  `contDiffAt_partialGradW`, `fderiv_gradient_apply_fst_zero`, `adjoint_hessianXX_eq`,
  `adjoint_hessianXW_eq`, `adjoint_fderiv_partialGradX_apply`.
- **MFCQ, stability & multipliers**: `HasMFCQAt`, `IsLagrangeMultiplierAt`,
  `isLagrangeMultiplierAt_iff_kkt`, `HasRobinsonStabilityAt`,
  `hasRobinsonStabilityAt_iff_infDist`, `HasRobinsonStabilityAt.of_hasAubinPropertyAt_shifted`,
  `innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt`,
  `innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt`,
  `existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt`,
  `mem_stationarySet_iff_kkt_of_hasMFCQ`.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`): Section 2 Robinson stability
(`HasRobinsonStabilityAt`, `HasRobinsonStabilityAt.of_hasAubinPropertyAt_shifted`), problem
`(P_w)` and eqs. (1)–(2) (`constraintSet`, `jointDomain`, `indicatorNonpos`, `compositeIndicator`,
`partialGradX`, `partialGradW`, `partialSubdiffX`, `stationarySet`, `extendedStationarySet`),
condition `(MFCQ)` and eqs. (3)–(4) (`HasMFCQAt`,
`innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt`,
`innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt`), and Section 4 eq. (17) / Remark 4.2
(`IsLagrangeMultiplierAt`, `existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt`,
`mem_stationarySet_iff_kkt_of_hasMFCQ`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

/-! ### Problem Objects and Indicator Functionals -/

section ProblemObjects

variable {X W : Type*}

/-- Constraint set `C(w) = {x | F(x, w) ≤ 0}` at parameter `w : W`. -/
def constraintSet (F : WithLp 2 (X × W) → ℝ) (w : W) : Set X :=
  {x : X | F (WithLp.toLp 2 (x, w)) ≤ 0}

theorem constraintSet_def (F : WithLp 2 (X × W) → ℝ) (w : W) :
    constraintSet F w = {x : X | F (WithLp.toLp 2 (x, w)) ≤ 0} := rfl

@[simp, grind =] theorem mem_constraintSet_iff {F : WithLp 2 (X × W) → ℝ} {w : W} {x : X} :
    x ∈ constraintSet F w ↔ F (WithLp.toLp 2 (x, w)) ≤ 0 := Iff.rfl

/-- Joint programming variable-parameter domain `D = {(x, w) | F(x, w) ≤ 0}`. -/
def jointDomain (F : WithLp 2 (X × W) → ℝ) : Set (WithLp 2 (X × W)) := {p | F p ≤ 0}

theorem jointDomain_def (F : WithLp 2 (X × W) → ℝ) : jointDomain F = {p | F p ≤ 0} := rfl

@[simp, grind =] theorem mem_jointDomain_iff {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    p ∈ jointDomain F ↔ F p ≤ 0 := Iff.rfl

/-- Extended-real indicator function `δ_{(-∞, 0]}` on `ℝ`. -/
noncomputable def indicatorNonpos : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Iic 0)

theorem indicatorNonpos_def :
    indicatorNonpos = VariationalAnalysis.charIndicator (Set.Iic (0 : ℝ)) := rfl

@[simp, grind =] theorem indicatorNonpos_apply (t : ℝ) :
    indicatorNonpos t = VariationalAnalysis.charIndicator (Set.Iic (0 : ℝ)) t := rfl

/-- Characterization of the limiting subdifferential of `indicatorNonpos`. -/
theorem mem_innerLimitingSubdiff_indicatorNonpos_iff {t y : ℝ} :
    y ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos t ↔
      t ≤ 0 ∧ 0 ≤ y ∧ (t < 0 → y = 0) :=
  VariationalAnalysis.mem_innerLimitingSubdiff_charIndicator_Iic_zero_iff

/-- Composite indicator function `f(x, w) = δ_{(-∞, 0]}(F(x, w))`. -/
noncomputable def compositeIndicator (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    EReal := indicatorNonpos (F p)

theorem compositeIndicator_def (F : WithLp 2 (X × W) → ℝ) :
    compositeIndicator F = fun p ↦ indicatorNonpos (F p) := rfl

@[simp, grind =] theorem compositeIndicator_apply (F : WithLp 2 (X × W) → ℝ)
    (p : WithLp 2 (X × W)) : compositeIndicator F p = indicatorNonpos (F p) := rfl

/-- Equality of `compositeIndicator F` with `charIndicator (jointDomain F)`. -/
theorem compositeIndicator_eq_charIndicator_jointDomain (F : WithLp 2 (X × W) → ℝ) :
    compositeIndicator F = VariationalAnalysis.charIndicator (jointDomain F) := by
  ext p; by_cases hp : F p ≤ 0 <;> simp [hp]

/-- Slicewise equality of `compositeIndicator F` with `charIndicator (constraintSet F w)`. -/
theorem compositeIndicator_toLp_eq_charIndicator_constraintSet (F : WithLp 2 (X × W) → ℝ)
    (w : W) : (fun x ↦ compositeIndicator F (WithLp.toLp 2 (x, w))) =
      VariationalAnalysis.charIndicator (constraintSet F w) := by
  ext x; by_cases hx : F (WithLp.toLp 2 (x, w)) ≤ 0 <;> simp [hx]

end ProblemObjects

/-! ### Partial Gradients, Partial Subdifferential, and Stationary Point Maps -/

section GradX

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Partial gradient `∇_x φ(x, w)` of `φ : WithLp 2 (X × W) → ℝ` with respect to `x`. -/
noncomputable def partialGradX (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : X :=
  gradient (fun x ↦ φ (WithLp.toLp 2 (x, p.snd))) p.fst

theorem partialGradX_def (φ : WithLp 2 (X × W) → ℝ) :
    partialGradX φ = fun p ↦ gradient (fun x ↦ φ (WithLp.toLp 2 (x, p.snd))) p.fst := rfl

@[simp, grind =] theorem partialGradX_apply (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    partialGradX φ p = gradient (fun x ↦ φ (WithLp.toLp 2 (x, p.snd))) p.fst := rfl

end GradX

section GradW

variable {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Partial gradient `∇_w φ(x, w)` of `φ : WithLp 2 (X × W) → ℝ` with respect to `w`. -/
noncomputable def partialGradW (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : W :=
  gradient (fun w ↦ φ (WithLp.toLp 2 (p.fst, w))) p.snd

theorem partialGradW_def (φ : WithLp 2 (X × W) → ℝ) :
    partialGradW φ = fun p ↦ gradient (fun w ↦ φ (WithLp.toLp 2 (p.fst, w))) p.snd := rfl

@[simp, grind =] theorem partialGradW_apply (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    partialGradW φ p = gradient (fun w ↦ φ (WithLp.toLp 2 (p.fst, w))) p.snd := rfl

end GradW

section PartialSubdiffX

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Partial limiting subdifferential `∂_x f(x, w)` of `f = δ_{(-∞, 0]} ∘ F`. -/
noncomputable def partialSubdiffX (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Set X :=
  VariationalAnalysis.innerLimitingSubdiff
    (fun x ↦ compositeIndicator F (WithLp.toLp 2 (x, p.snd))) p.fst

theorem partialSubdiffX_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    partialSubdiffX F p = VariationalAnalysis.innerLimitingSubdiff
      (fun x ↦ compositeIndicator F (WithLp.toLp 2 (x, p.snd))) p.fst := rfl

@[simp, grind =] theorem mem_partialSubdiffX_iff {F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {v : X} : v ∈ partialSubdiffX F p ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ compositeIndicator F (WithLp.toLp 2 (x, p.snd))) p.fst := Iff.rfl

/-- At any feasible point `F p ≤ 0`, `partialSubdiffX F p = N_{C(p.snd)}(p.fst)`. -/
theorem partialSubdiffX_eq_innerLimitingNormalCone_of_mem {F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} (hp : F p ≤ 0) :
    partialSubdiffX F p =
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst := by
  have hpC : p.fst ∈ constraintSet F p.snd := hp
  ext v; rw [mem_partialSubdiffX_iff, compositeIndicator_toLp_eq_charIndicator_constraintSet,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hpC,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff]

/-- Under continuity of `x' ↦ F(x', w)` at `x`, `partialSubdiffX F (x, w) = N_{C(w)}(x)`. -/
theorem partialSubdiffX_eq_innerLimitingNormalCone {F : WithLp 2 (X × W) → ℝ}
    {w : W} {x : X} (hF : ContinuousAt (fun x' ↦ F (WithLp.toLp 2 (x', w))) x) :
    partialSubdiffX F (WithLp.toLp 2 (x, w)) =
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F w) x := by
  by_cases hx : x ∈ constraintSet F w
  · exact partialSubdiffX_eq_innerLimitingNormalCone_of_mem hx
  · have hdisj : ∀ᶠ x' in 𝓝 x, x' ∉ constraintSet F w :=
      (hF.eventually (Ioi_mem_nhds (lt_of_not_ge hx))).mono fun _ hx' hmem ↦ (not_le_of_gt hx') hmem
    have hx_not_cl : x ∉ closure (constraintSet F w) := fun hcl ↦
      let ⟨_, hyU, hyC⟩ := (mem_closure_iff_nhds.1 hcl) _ hdisj; hyU hyC
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · change v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x' ↦ compositeIndicator F (WithLp.toLp 2 (x', w))) x at hv
      rw [compositeIndicator_toLp_eq_charIndicator_constraintSet,
        VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.limitingSubdiff_eq_empty_of_eq_top
          (VariationalAnalysis.charIndicator_of_notMem hx)] at hv
      exact hv.elim
    · exact absurd (VariationalAnalysis.mem_closure_of_nonempty_limitingNormalCone ⟨_, hv⟩)
        hx_not_cl

end PartialSubdiffX

section StationaryMaps

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Stationary point set `S(w) = {x | -∇_x f₀(x, w) ∈ N_{C(w)}(x)}` at parameter `w : W`. -/
noncomputable def stationarySet (f₀ F : WithLp 2 (X × W) → ℝ) (w : W) : Set X :=
  {x : X | -partialGradX f₀ (WithLp.toLp 2 (x, w)) ∈
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F w) x}

theorem stationarySet_def (f₀ F : WithLp 2 (X × W) → ℝ) (w : W) :
    stationarySet f₀ F w = {x : X | -partialGradX f₀ (WithLp.toLp 2 (x, w)) ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F w) x} := rfl

@[simp, grind =] theorem mem_stationarySet_iff {f₀ F : WithLp 2 (X × W) → ℝ} {w : W} {x : X} :
    x ∈ stationarySet f₀ F w ↔ -partialGradX f₀ (WithLp.toLp 2 (x, w)) ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F w) x := Iff.rfl

/-- Sum-inclusion characterization `x ∈ S(w) ↔ 0 ∈ ∇_x f₀(x, w) + N_{C(w)}(x)`. -/
theorem mem_stationarySet_iff_zero_mem_add_normalCone {f₀ F : WithLp 2 (X × W) → ℝ}
    {w : W} {x : X} :
    x ∈ stationarySet f₀ F w ↔ (0 : X) ∈ (fun v ↦ partialGradX f₀ (WithLp.toLp 2 (x, w)) + v) ''
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F w) x := by
  rw [mem_stationarySet_iff, mem_image]
  exact ⟨fun h ↦ ⟨-partialGradX f₀ (WithLp.toLp 2 (x, w)), h, add_neg_cancel _⟩,
    fun ⟨v, hv, hsum⟩ ↦ by rwa [neg_eq_of_add_eq_zero_right hsum]⟩

/-- Under continuity of `x' ↦ F(x', w)` at `x`, `x ∈ S(w) ↔ 0 ∈ ∇_x f₀(x, w) + ∂_x f(x, w)`. -/
theorem mem_stationarySet_iff_zero_mem_add_partialSubdiffX {f₀ F : WithLp 2 (X × W) → ℝ}
    {w : W} {x : X} (hF : ContinuousAt (fun x' ↦ F (WithLp.toLp 2 (x', w))) x) :
    x ∈ stationarySet f₀ F w ↔ (0 : X) ∈ (fun v ↦ partialGradX f₀ (WithLp.toLp 2 (x, w)) + v) ''
      partialSubdiffX F (WithLp.toLp 2 (x, w)) := by
  rw [mem_stationarySet_iff_zero_mem_add_normalCone, partialSubdiffX_eq_innerLimitingNormalCone hF]

/-- Extended stationary point set map `S̃(w, z) = {x | z - ∇_x f₀(x, w) ∈ N_{C(w)}(x)}`. -/
noncomputable def extendedStationarySet (f₀ F : WithLp 2 (X × W) → ℝ)
    (q : WithLp 2 (W × X)) : Set X :=
  {x : X | q.snd - partialGradX f₀ (WithLp.toLp 2 (x, q.fst)) ∈
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.fst) x}

theorem extendedStationarySet_def (f₀ F : WithLp 2 (X × W) → ℝ) (q : WithLp 2 (W × X)) :
    extendedStationarySet f₀ F q = {x : X | q.snd - partialGradX f₀ (WithLp.toLp 2 (x, q.fst)) ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.fst) x} := rfl

@[simp, grind =] theorem mem_extendedStationarySet_iff {f₀ F : WithLp 2 (X × W) → ℝ}
    {q : WithLp 2 (W × X)} {x : X} :
    x ∈ extendedStationarySet f₀ F q ↔ q.snd - partialGradX f₀ (WithLp.toLp 2 (x, q.fst)) ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.fst) x := Iff.rfl

/-- Evaluating `extendedStationarySet` at `(w, 0)` recovers `stationarySet`. -/
@[simp] theorem extendedStationarySet_toLp_zero_eq (f₀ F : WithLp 2 (X × W) → ℝ) (w : W) :
    extendedStationarySet f₀ F (WithLp.toLp 2 (w, (0 : X))) = stationarySet f₀ F w := by
  ext x; simp [zero_sub]

end StationaryMaps

/-! ### Partial Gradients, Partial Hessians, and $C^2$ Symmetry -/

section LpSlices

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private noncomputable def inlLp : X →L[ℝ] WithLp 2 (X × W) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm : (X × W) →L[ℝ] WithLp 2 (X × W)).comp
    (.inl ℝ X W)

private noncomputable def inrLp : W →L[ℝ] WithLp 2 (X × W) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm : (X × W) →L[ℝ] WithLp 2 (X × W)).comp
    (.inr ℝ X W)

private lemma hasFDerivAt_sliceX (p : WithLp 2 (X × W)) (x₀ : X) :
    HasFDerivAt (fun x : X ↦ WithLp.toLp 2 (x, p.snd)) (inlLp (X := X) (W := W)) x₀ := by
  rw [show (fun x : X ↦ WithLp.toLp 2 (x, p.snd)) = fun x ↦ WithLp.toLp 2 ((0 : X), p.snd) +
    inlLp x from funext fun _ ↦ WithLp.ofLp_injective 2 (by ext <;> simp [inlLp])]
  exact (inlLp (X := X) (W := W)).hasFDerivAt.const_add _

private lemma hasFDerivAt_sliceW (p : WithLp 2 (X × W)) (w₀ : W) :
    HasFDerivAt (fun w : W ↦ WithLp.toLp 2 (p.fst, w)) (inrLp (X := X) (W := W)) w₀ := by
  rw [show (fun w : W ↦ WithLp.toLp 2 (p.fst, w)) = fun w ↦ WithLp.toLp 2 (p.fst, (0 : W)) +
    inrLp w from funext fun _ ↦ WithLp.ofLp_injective 2 (by ext <;> simp [inrLp])]
  exact (inrLp (X := X) (W := W)).hasFDerivAt.const_add _

private lemma contDiff_sliceX (w : W) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : X ↦ WithLp.toLp 2 (x, w)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_sliceW (x : X) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : W ↦ WithLp.toLp 2 (x, w)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

private lemma eventually_differentiableAt_of_two {φ : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} (hφ : ContDiffAt ℝ 2 φ p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q :=
  ((hφ.of_le one_le_two).eventually (by decide)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero

end LpSlices

section HessXX

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Partial Hessian `∇²_{xx} φ(x, w) : X →L[ℝ] X`. -/
noncomputable def hessianXX (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : X →L[ℝ] X :=
  fderiv ℝ (fun x ↦ partialGradX φ (WithLp.toLp 2 (x, p.snd))) p.fst

theorem hessianXX_def (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    hessianXX φ p = fderiv ℝ (fun x ↦ partialGradX φ (WithLp.toLp 2 (x, p.snd))) p.fst := rfl

@[simp, grind =] theorem hessianXX_apply (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (v : X) : hessianXX φ p v =
      fderiv ℝ (fun x ↦ partialGradX φ (WithLp.toLp 2 (x, p.snd))) p.fst v := rfl

end HessXX

section HessXW

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Partial mixed Hessian `∇²_{xw} φ(x, w) : W →L[ℝ] X`. -/
noncomputable def hessianXW (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : W →L[ℝ] X :=
  fderiv ℝ (fun w ↦ partialGradX φ (WithLp.toLp 2 (p.fst, w))) p.snd

theorem hessianXW_def (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    hessianXW φ p = fderiv ℝ (fun w ↦ partialGradX φ (WithLp.toLp 2 (p.fst, w))) p.snd := rfl

@[simp, grind =] theorem hessianXW_apply (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (u : W) : hessianXW φ p u =
      fderiv ℝ (fun w ↦ partialGradX φ (WithLp.toLp 2 (p.fst, w))) p.snd u := rfl

end HessXW

section HessWX

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Partial mixed Hessian `∇²_{wx} φ(x, w) : X →L[ℝ] W`. -/
noncomputable def hessianWX (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : X →L[ℝ] W :=
  fderiv ℝ (fun x ↦ partialGradW φ (WithLp.toLp 2 (x, p.snd))) p.fst

theorem hessianWX_def (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    hessianWX φ p = fderiv ℝ (fun x ↦ partialGradW φ (WithLp.toLp 2 (x, p.snd))) p.fst := rfl

@[simp, grind =] theorem hessianWX_apply (φ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (v : X) : hessianWX φ p v =
      fderiv ℝ (fun x ↦ partialGradW φ (WithLp.toLp 2 (x, p.snd))) p.fst v := rfl

end HessWX

section CalculusAndSymmetry

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

/-- At any differentiable point `p`, `partialGradX φ p` equals `(gradient φ p).fst`. -/
theorem partialGradX_eq_fst_gradient {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : DifferentiableAt ℝ φ p) : partialGradX φ p = (gradient φ p).fst := by
  have hg := hφ.hasGradientAt; rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg
  have hcomp := hg.comp p.fst (hasFDerivAt_sliceX p p.fst)
  have hclm : (innerSL ℝ (gradient φ p)).comp (inlLp (X := X) (W := W)) =
      innerSL ℝ (gradient φ p).fst := by
    ext v; change ⟪gradient φ p, WithLp.toLp 2 (v, (0 : W))⟫_ℝ = ⟪(gradient φ p).fst, v⟫_ℝ
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero]; rfl
  rw [hclm, ← toDual_eq_innerSL] at hcomp; exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

/-- At any differentiable point `p`, `partialGradW φ p` equals `(gradient φ p).snd`. -/
theorem partialGradW_eq_snd_gradient {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : DifferentiableAt ℝ φ p) : partialGradW φ p = (gradient φ p).snd := by
  have hg := hφ.hasGradientAt; rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg
  have hcomp := hg.comp p.snd (hasFDerivAt_sliceW p p.snd)
  have hclm : (innerSL ℝ (gradient φ p)).comp (inrLp (X := X) (W := W)) =
      innerSL ℝ (gradient φ p).snd := by
    ext u; change ⟪gradient φ p, WithLp.toLp 2 ((0 : X), u)⟫_ℝ = ⟪(gradient φ p).snd, u⟫_ℝ
    rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]; rfl
  rw [hclm, ← toDual_eq_innerSL] at hcomp; exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

/-- At any differentiable point `p`, `gradient φ p = (partialGradX φ p, partialGradW φ p)`. -/
theorem gradient_eq_toLp_partialGrad {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : DifferentiableAt ℝ φ p) :
    gradient φ p = WithLp.toLp 2 (partialGradX φ p, partialGradW φ p) :=
  WithLp.ofLp_injective 2 <| Prod.ext (partialGradX_eq_fst_gradient hφ).symm
    (partialGradW_eq_snd_gradient hφ).symm

private lemma contDiffAt_gradient_of_two {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 1 (gradient φ) p :=
  (InnerProductSpace.toDual ℝ (WithLp 2 (X × W))).symm.contDiff.contDiffAt.comp p
    (hφ.fderiv_right (m := 1) (by norm_num))

/-- If `φ` is `C²` at `p`, then `partialGradX φ` is `C¹` at `p`. -/
theorem contDiffAt_partialGradX {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 1 (partialGradX φ) p :=
  ((WithLp.fstL 2 ℝ X W).contDiff.contDiffAt.comp p
    (contDiffAt_gradient_of_two hφ)).congr_of_eventuallyEq
    ((eventually_differentiableAt_of_two hφ).mono fun _ hq ↦ partialGradX_eq_fst_gradient hq)

/-- If `φ` is `C²` at `p`, then `partialGradW φ` is `C¹` at `p`. -/
theorem contDiffAt_partialGradW {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 1 (partialGradW φ) p :=
  ((WithLp.sndL 2 ℝ X W).contDiff.contDiffAt.comp p
    (contDiffAt_gradient_of_two hφ)).congr_of_eventuallyEq
    ((eventually_differentiableAt_of_two hφ).mono fun _ hq ↦ partialGradW_eq_snd_gradient hq)

/-- Action of the full Hessian `∇² φ(p)` on `(v, 0)` in terms of `hessianXX` and `hessianWX`. -/
theorem fderiv_gradient_apply_fst_zero {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) (v : X) :
    fderiv ℝ (gradient φ) p (WithLp.toLp 2 (v, (0 : W))) =
      WithLp.toLp 2 (hessianXX φ p v, hessianWX φ p v) := by
  have hgrad := ((contDiffAt_gradient_of_two hφ).differentiableAt one_ne_zero).hasFDerivAt
  have hev := (contDiff_sliceX p.snd (n := 1)).continuous.continuousAt.eventually
    (eventually_differentiableAt_of_two hφ)
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · rw [hessianXX_apply, (((WithLp.fstL 2 ℝ X W).hasFDerivAt.comp p.fst
      (hgrad.comp p.fst (hasFDerivAt_sliceX p p.fst))).congr_of_eventuallyEq
      (hev.mono fun _ hx ↦ partialGradX_eq_fst_gradient hx)).fderiv]; rfl
  · rw [hessianWX_apply, (((WithLp.sndL 2 ℝ X W).hasFDerivAt.comp p.fst
      (hgrad.comp p.fst (hasFDerivAt_sliceX p p.fst))).congr_of_eventuallyEq
      (hev.mono fun _ hx ↦ partialGradW_eq_snd_gradient hx)).fderiv]; rfl

/-- Symmetry (self-adjointness) of the partial Hessian `∇²_{xx} φ(p)` when `φ` is `C²` at `p`. -/
theorem adjoint_hessianXX_eq {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContinuousLinearMap.adjoint (hessianXX φ p) = hessianXX φ p := by
  ext u; refine ext_inner_right ℝ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  have hpair := congrArg (fun T : WithLp 2 (X × W) →L[ℝ] WithLp 2 (X × W) ↦
    ⟪T (WithLp.toLp 2 (u, (0 : W))), WithLp.toLp 2 (v, (0 : W))⟫_ℝ)
    (VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hφ)
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_gradient_apply_fst_zero hφ u,
    fderiv_gradient_apply_fst_zero hφ v] at hpair
  simpa only [WithLp.prod_inner_apply, inner_zero_right, inner_zero_left, add_zero] using hpair

/-- Mixed Hessian adjoint identity `(∇²_{xw} φ(p))† = ∇²_{wx} φ(p)` when `φ` is `C²` at `p`. -/
theorem adjoint_hessianXW_eq {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContinuousLinearMap.adjoint (hessianXW φ p) = hessianWX φ p := by
  have hgrad := ((contDiffAt_gradient_of_two hφ).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (fun w ↦ partialGradX φ (WithLp.toLp 2 (p.fst, w))) =ᶠ[𝓝 p.snd]
      (fun w ↦ (gradient φ (WithLp.toLp 2 (p.fst, w))).fst) :=
    ((contDiff_sliceW p.fst (n := 1)).continuous.continuousAt.eventually
      (eventually_differentiableAt_of_two hφ)).mono fun _ hw ↦ partialGradX_eq_fst_gradient hw
  ext v; refine ext_inner_right ℝ fun u ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
  have hxw : hessianXW φ p u = (fderiv ℝ (gradient φ) p (WithLp.toLp 2 ((0 : X), u))).fst := by
    rw [hessianXW_apply, (((WithLp.fstL 2 ℝ X W).hasFDerivAt.comp p.snd
      (hgrad.comp p.snd (hasFDerivAt_sliceW p p.snd))).congr_of_eventuallyEq hev).fderiv]; rfl
  have hpair := congrArg (fun T : WithLp 2 (X × W) →L[ℝ] WithLp 2 (X × W) ↦
    ⟪T (WithLp.toLp 2 ((0 : X), u)), WithLp.toLp 2 (v, (0 : W))⟫_ℝ)
    (VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hφ)
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_gradient_apply_fst_zero hφ v] at hpair
  simp only [WithLp.prod_inner_apply, inner_zero_left, inner_zero_right, zero_add, add_zero]
    at hpair
  change ⟪u, hessianWX φ p v⟫_ℝ = ⟪(fderiv ℝ (gradient φ) p (WithLp.toLp 2 ((0 : X), u))).fst,
    v⟫_ℝ at hpair
  rw [← hxw] at hpair
  exact (real_inner_comm _ _).trans (hpair.symm.trans (real_inner_comm _ _))

/-- Adjoint derivative formula `(∇(∇_x φ)(p))† v = (∇²_{xx} φ(p) v, ∇²_{wx} φ(p) v)` for `C²`
functions `φ`. -/
theorem adjoint_fderiv_partialGradX_apply {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) (v : X) :
    ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX φ) p) v =
      WithLp.toLp 2 (hessianXX φ p v, hessianWX φ p v) := by
  have hcomp := (WithLp.fstL 2 ℝ X W).hasFDerivAt.comp p
    ((contDiffAt_gradient_of_two hφ).differentiableAt one_ne_zero).hasFDerivAt
  have hfd : fderiv ℝ (partialGradX φ) p = (WithLp.fstL 2 ℝ X W).comp (fderiv ℝ (gradient φ) p) :=
    (hcomp.congr_of_eventuallyEq ((eventually_differentiableAt_of_two hφ).mono fun _ hq ↦
      partialGradX_eq_fst_gradient hq)).fderiv
  refine ext_inner_right ℝ fun q ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left, hfd]
  have h1 : ⟪v, ((WithLp.fstL 2 ℝ X W).comp (fderiv ℝ (gradient φ) p)) q⟫_ℝ =
      ⟪WithLp.toLp 2 (v, (0 : W)), fderiv ℝ (gradient φ) p q⟫_ℝ := by
    rw [WithLp.prod_inner_apply, inner_zero_left, add_zero]; rfl
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left,
    VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hφ,
    fderiv_gradient_apply_fst_zero hφ v]

end CalculusAndSymmetry

/-! ### MFCQ, Robinson Stability, and Lagrange Multipliers -/

section MFCQDef

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Mangasarian–Fromovitz constraint qualification (`MFCQ`) for `F(x, w) ≤ 0` at `p = (x, w)`. -/
def HasMFCQAt (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  F p = 0 → partialGradX F p ≠ 0

theorem hasMFCQAt_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    HasMFCQAt F p = (F p = 0 → partialGradX F p ≠ 0) := rfl

@[simp, grind =] theorem hasMFCQAt_iff {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    HasMFCQAt F p ↔ (F p = 0 → partialGradX F p ≠ 0) := Iff.rfl

/-- `lam : ℝ` is a Lagrange multiplier at `p = (x, w)` for objective `f₀` and constraint `F`. -/
def IsLagrangeMultiplierAt (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) :
    Prop := lam ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) ∧
  partialGradX f₀ p + lam • partialGradX F p = 0

theorem isLagrangeMultiplierAt_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (lam : ℝ) : IsLagrangeMultiplierAt f₀ F p lam =
      (lam ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) ∧
        partialGradX f₀ p + lam • partialGradX F p = 0) := rfl

@[simp, grind =] theorem isLagrangeMultiplierAt_iff {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ} : IsLagrangeMultiplierAt f₀ F p lam ↔
      lam ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) ∧
        partialGradX f₀ p + lam • partialGradX F p = 0 := Iff.rfl

/-- Karush–Kuhn–Tucker scalar characterization of `IsLagrangeMultiplierAt`. -/
theorem isLagrangeMultiplierAt_iff_kkt {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {lam : ℝ} : IsLagrangeMultiplierAt f₀ F p lam ↔
      F p ≤ 0 ∧ 0 ≤ lam ∧ lam * F p = 0 ∧ partialGradX f₀ p + lam • partialGradX F p = 0 := by
  rw [isLagrangeMultiplierAt_iff, mem_innerLimitingSubdiff_indicatorNonpos_iff]
  refine ⟨fun ⟨⟨hp, hl, hc⟩, he⟩ ↦ ⟨hp, hl, ?_, he⟩,
    fun ⟨hp, hl, hc, he⟩ ↦ ⟨⟨hp, hl, fun hlt ↦ (mul_eq_zero.1 hc).resolve_right hlt.ne⟩, he⟩⟩
  rcases eq_or_lt_of_le hp with h0 | hlt
  · simp [h0]
  · simp [hc hlt]

end MFCQDef

section Robinson

variable {E₁ E₂ E₃ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
  [PseudoMetricSpace E₃] [Zero E₃]

/-- Robinson stability of `y ↦ {x' | 0 ∈ Φ(x', y)}` at `(xBar, yBar, 0)` via `Metric.infEDist`. -/
def HasRobinsonStabilityAt (Φ : E₁ × E₂ → Set E₃) (xBar : E₁) (yBar : E₂) : Prop :=
  (0 : E₃) ∈ Φ (xBar, yBar) ∧ ∃ r > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
    ∀ x ∈ U, ∀ y ∈ V, Metric.infEDist (0 : E₃) (Φ (x, y)) < ENNReal.ofReal γ →
      Metric.infEDist x {x' : E₁ | (0 : E₃) ∈ Φ (x', y)} ≤
        ENNReal.ofReal r * Metric.infEDist (0 : E₃) (Φ (x, y))

theorem hasRobinsonStabilityAt_def (Φ : E₁ × E₂ → Set E₃) (xBar : E₁) (yBar : E₂) :
    HasRobinsonStabilityAt Φ xBar yBar = ((0 : E₃) ∈ Φ (xBar, yBar) ∧ ∃ r > (0 : ℝ),
      ∃ γ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar, ∀ x ∈ U, ∀ y ∈ V,
        Metric.infEDist (0 : E₃) (Φ (x, y)) < ENNReal.ofReal γ →
          Metric.infEDist x {x' : E₁ | (0 : E₃) ∈ Φ (x', y)} ≤
            ENNReal.ofReal r * Metric.infEDist (0 : E₃) (Φ (x, y))) := rfl

@[simp, grind =] theorem hasRobinsonStabilityAt_iff {Φ : E₁ × E₂ → Set E₃} {xBar : E₁}
    {yBar : E₂} : HasRobinsonStabilityAt Φ xBar yBar ↔ (0 : E₃) ∈ Φ (xBar, yBar) ∧
      ∃ r > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar, ∀ x ∈ U, ∀ y ∈ V,
        Metric.infEDist (0 : E₃) (Φ (x, y)) < ENNReal.ofReal γ →
          Metric.infEDist x {x' : E₁ | (0 : E₃) ∈ Φ (x', y)} ≤
            ENNReal.ofReal r * Metric.infEDist (0 : E₃) (Φ (x, y)) := Iff.rfl

/-- Equivalence between `HasRobinsonStabilityAt` and `Metric.infDist` with fiber nonemptiness. -/
theorem hasRobinsonStabilityAt_iff_infDist {Φ : E₁ × E₂ → Set E₃} {xBar : E₁} {yBar : E₂} :
    HasRobinsonStabilityAt Φ xBar yBar ↔ (0 : E₃) ∈ Φ (xBar, yBar) ∧
      ∃ r > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ V, (Φ (x, y)).Nonempty → Metric.infDist (0 : E₃) (Φ (x, y)) < γ →
          {x' : E₁ | (0 : E₃) ∈ Φ (x', y)}.Nonempty ∧
            Metric.infDist x {x' : E₁ | (0 : E₃) ∈ Φ (x', y)} ≤
              r * Metric.infDist (0 : E₃) (Φ (x, y)) := by
  refine ⟨fun ⟨h0, r, hr, γ, hγ, U, hU, V, hV, h⟩ ↦
    ⟨h0, r, hr, γ, hγ, U, hU, V, hV, fun x hx y hy hne hlt ↦ ?_⟩,
    fun ⟨h0, r, hr, γ, hγ, U, hU, V, hV, h⟩ ↦
      ⟨h0, r, hr, γ, hγ, U, hU, V, hV, fun x hx y hy hltE ↦ ?_⟩⟩
  · have hltE : Metric.infEDist (0 : E₃) (Φ (x, y)) < ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 hlt
    have hleE := h x hx y hy hltE
    have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := r))
      (hltE.trans ENNReal.ofReal_lt_top)
    have hfib : {x' : E₁ | (0 : E₃) ∈ Φ (x', y)}.Nonempty := by
      by_contra hemp
      exact ((by rw [Set.not_nonempty_iff_eq_empty.1 hemp, Metric.infEDist_empty] :
        Metric.infEDist x {x' : E₁ | (0 : E₃) ∈ Φ (x', y)} = ⊤) ▸ hleE).not_gt hfin
    refine ⟨hfib, ?_⟩
    rw [Metric.infDist, Metric.infDist, ← ENNReal.toReal_ofReal hr.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hfin.ne hleE
  · have hfin : Metric.infEDist (0 : E₃) (Φ (x, y)) ≠ ⊤ := (hltE.trans ENNReal.ofReal_lt_top).ne
    have hne : (Φ (x, y)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.1 hemp, Metric.infEDist_empty] at hfin; exact hfin rfl
    obtain ⟨hfib, hle⟩ := h x hx y hy hne (by
      rw [Metric.infDist, ← ENNReal.ofReal_lt_ofReal_iff hγ, ENNReal.ofReal_toReal hfin]
      exact hltE)
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hfib), ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul hr.le]
    exact ENNReal.ofReal_le_ofReal hle

end Robinson

section RobinsonFromAubin

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  [NormedAddCommGroup E₃]

/-- The Aubin property of the shifted solution map `(y, z) ↦ {x' | z ∈ Φ(x', y)}` around
`((yBar, 0), xBar)` implies Robinson stability of `y ↦ {x' | 0 ∈ Φ(x', y)}` at `(xBar, yBar)`. -/
theorem HasRobinsonStabilityAt.of_hasAubinPropertyAt_shifted {Φ : E₁ × E₂ → Set E₃}
    {xBar : E₁} {yBar : E₂}
    (haubin : VariationalAnalysis.HasAubinPropertyAt
      (fun q : E₂ × E₃ ↦ {x' : E₁ | q.2 ∈ Φ (x', q.1)}) (yBar, (0 : E₃)) xBar) :
    HasRobinsonStabilityAt Φ xBar yBar := by
  rcases VariationalAnalysis.hasAubinPropertyAt_iff.1 haubin with
    ⟨h0, _, W, hW, U, hU, L, hL, hLip⟩
  rcases mem_nhds_prod_iff.1 hW with ⟨V₀, hV₀, B₀, hB₀, hVB⟩
  rcases Metric.mem_nhds_iff.1 hB₀ with ⟨γ, hγ, hball⟩
  refine ⟨h0, L + 1, by linarith, γ, hγ, U, hU, V₀, hV₀, fun x hx y hy hlt ↦ ?_⟩
  have hpos : ENNReal.ofReal (L + 1) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [mul_comm (ENNReal.ofReal (L + 1)),
    ← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf₂ fun z hz ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm _ (ENNReal.ofReal (L + 1))]
  by_cases hzd : edist (0 : E₃) z < ENNReal.ofReal γ
  · have hznorm : dist z (0 : E₃) < γ := by
      rw [dist_comm, dist_edist]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).1 (by rwa [ENNReal.ofReal_toReal (edist_ne_top _ _)])
    obtain ⟨x', hx'0, hxx'⟩ := hLip (y, z) (hVB ⟨hy, hball (by simpa using hznorm)⟩)
      (y, 0) (hVB ⟨hy, hball (by simp [hγ])⟩) x ⟨hz, hx⟩
    have hdist_q : dist (y, z) (y, (0 : E₃)) = dist (0 : E₃) z := by
      simp [Prod.dist_eq, dist_comm]
    refine (Metric.infEDist_le_edist_of_mem hx'0).trans ?_
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, ← hdist_q, dist_eq_norm]
    exact hxx'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · push Not at hzd
    have hlt_mul : Metric.infEDist x {x' : E₁ | (0 : E₃) ∈ Φ (x', y)} ≤
        ENNReal.ofReal (L + 1) * ENNReal.ofReal γ := by
      obtain ⟨z₀, hz₀, hz₀_lt⟩ := Metric.infEDist_lt_iff.1 hlt
      have hz₀norm : dist z₀ (0 : E₃) < γ := by
        rw [dist_comm, dist_edist]
        exact (ENNReal.ofReal_lt_ofReal_iff hγ).1
          (by rwa [ENNReal.ofReal_toReal (edist_ne_top _ _)])
      obtain ⟨x', hx'0, hxx'⟩ := hLip (y, z₀) (hVB ⟨hy, hball (by simpa using hz₀norm)⟩)
        (y, 0) (hVB ⟨hy, hball (by simp [hγ])⟩) x ⟨hz₀, hx⟩
      refine (Metric.infEDist_le_edist_of_mem hx'0).trans ?_
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal (hxx'.trans ?_)
      have hdq : ‖(y, z₀) - (y, (0 : E₃))‖ ≤ γ := by
        rw [← dist_eq_norm]; simpa [Prod.dist_eq, dist_comm] using hz₀norm.le
      exact mul_le_mul (by linarith) hdq (norm_nonneg _) (by linarith)
    exact hlt_mul.trans (mul_le_mul_of_nonneg_left hzd zero_le)

end RobinsonFromAubin

section FiniteDimMFCQ

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma adjoint_innerSL_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) (y : ℝ) :
    ContinuousLinearMap.adjoint (innerSL ℝ u) y = y • u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, real_inner_smul_left, mul_comm]

/-- Full limiting subdifferential formula for `f = δ_{(-∞, 0]} ∘ F` under `C¹` regularity and
`HasMFCQAt F p`: `∂f(p) = {y • ∇F(p) | y ∈ ∂δ_{(-∞, 0]}(F(p))}` (eq. (3)). -/
theorem innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt [FiniteDimensional ℝ W]
    {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 1 F p) (hp : F p ≤ 0) (hmfcq : HasMFCQAt F p) :
    VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) p =
      (fun y : ℝ ↦ y • gradient F p) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) := by
  have hpD : p ∈ jointDomain F := hp
  have hF_fderiv : fderiv ℝ F p = innerSL ℝ (gradient F p) := by
    have hg := (hF.differentiableAt one_ne_zero).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg; exact hg.fderiv.trans (by ext _; rfl)
  rw [compositeIndicator_eq_charIndicator_jointDomain]
  rcases eq_or_lt_of_le hp with hp0 | hp_lt
  · have hgrad_ne : gradient F p ≠ 0 := fun h0 ↦ hmfcq hp0 <| by
      rw [partialGradX_eq_fst_gradient (hF.differentiableAt one_ne_zero), h0]; rfl
    have hsurj : Function.Surjective (fderiv ℝ F p) := by
      rw [hF_fderiv]; intro r; refine ⟨(r / ‖gradient F p‖ ^ 2) • gradient F p, ?_⟩
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hn : ‖gradient F p‖ ≠ 0 := norm_ne_zero_iff.2 hgrad_ne; field_simp
    ext v
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hpD,
      ← VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      show jointDomain F = F ⁻¹' Set.Iic (0 : ℝ) from rfl,
      VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hF
        (Set.mem_Iic.2 hp) ⟨Set.univ, Filter.univ_mem, by simpa using isClosed_Iic⟩ hsurj,
      hF_fderiv]
    simp only [mem_image, adjoint_innerSL_apply, mem_innerLimitingSubdiff_indicatorNonpos_iff,
      VariationalAnalysis.mem_innerLimitingNormalCone_Iic_iff]
  · obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.1 (show jointDomain F ∈ 𝓝 p from
      Filter.mem_of_superset (hF.continuousAt.eventually (Iio_mem_nhds hp_lt)) fun _ hq ↦ hq.le)
    ext v
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hpD,
      ← VariationalAnalysis.mem_innerLimitingNormalCone_iff]
    have hlhs : VariationalAnalysis.innerLimitingNormalCone (jointDomain F) p = {0} := by
      refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 <|
        VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ <|
          VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 hpD)
      rcases VariationalAnalysis.mem_innerLimitingNormalCone_iff.1 hw with ⟨u, η, hmem, hu, hη⟩
      have hev : ∀ᶠ n in atTop, η n = 0 := by
        filter_upwards [hu.eventually (hU_open.mem_nhds hpU)] with n hn
        exact mem_singleton_iff.1
          (VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds
            (Filter.mem_of_superset (hU_open.mem_nhds hn) hU_sub) ▸ hmem n)
      exact mem_singleton_iff.2 (ext_inner_right ℝ fun z ↦ by
        simpa using DFunLike.congr_fun (tendsto_nhds_unique hη
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))) z)
    rw [hlhs, mem_singleton_iff]
    simp only [mem_image, mem_innerLimitingSubdiff_indicatorNonpos_iff]
    exact ⟨fun hv ↦ ⟨0, ⟨hp, le_rfl, fun _ ↦ rfl⟩, by rw [hv, zero_smul]⟩,
      fun ⟨y, ⟨_, _, hlt⟩, hy⟩ ↦ by rw [← hy, hlt hp_lt, zero_smul]⟩

/-- Exact normal cone formula for `constraintSet F p.snd` at `p.fst` under `C¹` regularity and
`HasMFCQAt F p`: `N_{C(w)}(x) = {y • ∇_x F(x, w) | y ∈ ∂δ_{(-∞, 0]}(F(x, w))}` (eq. (4)). -/
theorem innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt
    {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 1 F p) (hp : F p ≤ 0) (hmfcq : HasMFCQAt F p) :
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst =
      (fun y : ℝ ↦ y • partialGradX F p) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) := by
  let Φ : X → ℝ := fun x ↦ F (WithLp.toLp 2 (x, p.snd))
  have hΦ : ContDiffAt ℝ 1 Φ p.fst := hF.comp p.fst (contDiff_sliceX p.snd (n := 1)).contDiffAt
  have hΦ_fderiv : fderiv ℝ Φ p.fst = innerSL ℝ (partialGradX F p) := by
    have hg := (hΦ.differentiableAt one_ne_zero).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg; exact hg.fderiv.trans (by ext _; rfl)
  rcases eq_or_lt_of_le hp with hp0 | hp_lt
  · have hsurj : Function.Surjective (fderiv ℝ Φ p.fst) := by
      rw [hΦ_fderiv]; intro r; refine ⟨(r / ‖partialGradX F p‖ ^ 2) • partialGradX F p, ?_⟩
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hn : ‖partialGradX F p‖ ≠ 0 := norm_ne_zero_iff.2 (hmfcq hp0); field_simp
    rw [show constraintSet F p.snd = Φ ⁻¹' Set.Iic (0 : ℝ) from rfl,
      VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΦ
        (Set.mem_Iic.2 hp) ⟨Set.univ, Filter.univ_mem, by simpa using isClosed_Iic⟩ hsurj,
      hΦ_fderiv]
    ext v; simp only [mem_image, adjoint_innerSL_apply,
      mem_innerLimitingSubdiff_indicatorNonpos_iff,
      VariationalAnalysis.mem_innerLimitingNormalCone_Iic_iff]; rfl
  · obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.1 (show constraintSet F p.snd ∈ 𝓝 p.fst from
      Filter.mem_of_superset (hΦ.continuousAt.eventually (Iio_mem_nhds hp_lt)) fun _ hx ↦ hx.le)
    have hlhs : VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst =
        {(0 : X)} := by
      refine Subset.antisymm (fun v hv ↦ ?_) (singleton_subset_iff.2 <|
        VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ <|
          VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 (show p.fst ∈
            constraintSet F p.snd from hp))
      rcases (VariationalAnalysis.mem_innerLimitingNormalCone_iff.1 hv) with ⟨u, η, hmem, hu, hη⟩
      have hev : ∀ᶠ n in atTop, η n = 0 := by
        filter_upwards [hu.eventually (hU_open.mem_nhds hpU)] with n hn
        exact mem_singleton_iff.1
          (VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds
            (Filter.mem_of_superset (hU_open.mem_nhds hn) hU_sub) ▸ hmem n)
      exact mem_singleton_iff.2 (ext_inner_right ℝ fun w ↦ by
        simpa using DFunLike.congr_fun (tendsto_nhds_unique hη
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))) w)
    have hrhs : (fun y : ℝ ↦ y • partialGradX F p) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) = {(0 : X)} := by
      ext v; simp only [mem_image, mem_innerLimitingSubdiff_indicatorNonpos_iff, mem_singleton_iff]
      exact ⟨fun ⟨y, ⟨_, _, hlt⟩, hy⟩ ↦ by rw [← hy, hlt hp_lt, zero_smul],
        fun hv ↦ ⟨0, ⟨hp, le_rfl, fun _ ↦ rfl⟩, by rw [hv, zero_smul]⟩⟩
    rw [hlhs, hrhs]

/-- Existence and uniqueness of the Lagrange multiplier at a stationary point satisfying `C¹`
regularity and `MFCQ`. -/
theorem existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt
    {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 1 F p) (hmfcq : HasMFCQAt F p)
    (hstat : p.fst ∈ stationarySet f₀ F p.snd) :
    ∃! lam : ℝ, IsLagrangeMultiplierAt f₀ F p lam := by
  have hp_le : F p ≤ 0 := by
    by_contra! hp_gt
    have hdisj : ∀ᶠ x in 𝓝 p.fst, x ∉ constraintSet F p.snd :=
      ((hF.comp p.fst (contDiff_sliceX p.snd (n := 1)).contDiffAt).continuousAt.eventually
        (Ioi_mem_nhds hp_gt)).mono fun _ hx hm ↦ (not_le_of_gt hx) hm
    obtain ⟨_, hyU, hyC⟩ := (mem_closure_iff_nhds.1
      (VariationalAnalysis.mem_closure_of_nonempty_limitingNormalCone ⟨_, hstat⟩)) _ hdisj
    exact hyU hyC
  have hstat' : -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst := hstat
  rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF hp_le hmfcq, mem_image] at hstat'
  rcases hstat' with ⟨lam, hlam, heq⟩
  refine ⟨lam, ⟨hlam, by rw [add_comm]; exact eq_neg_iff_add_eq_zero.1 heq⟩,
    fun lam' ⟨hlam', heq'⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hp_le with hp0 | hp_lt
  · exact sub_eq_zero.1 ((smul_eq_zero.1 (by
      rw [sub_smul, eq_neg_of_add_eq_zero_right heq', heq, sub_self])).resolve_right (hmfcq hp0))
  · rw [mem_innerLimitingSubdiff_indicatorNonpos_iff] at hlam hlam'
    rw [hlam.2.2 hp_lt, hlam'.2.2 hp_lt]

/-- KKT characterization of `stationarySet f₀ F w` under `C¹` regularity and `MFCQ` (Remark 4.2). -/
theorem mem_stationarySet_iff_kkt_of_hasMFCQ {f₀ F : WithLp 2 (X × W) → ℝ} {w : W} {x : X}
    (hF : ∀ x' : X, ContDiffAt ℝ 1 F (WithLp.toLp 2 (x', w)))
    (hmfcq : ∀ x' : X, HasMFCQAt F (WithLp.toLp 2 (x', w))) :
    x ∈ stationarySet f₀ F w ↔ F (WithLp.toLp 2 (x, w)) ≤ 0 ∧ ∃ lam : ℝ, 0 ≤ lam ∧
      lam * F (WithLp.toLp 2 (x, w)) = 0 ∧
      partialGradX f₀ (WithLp.toLp 2 (x, w)) + lam • partialGradX F (WithLp.toLp 2 (x, w)) =
        0 := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (x, w)
  refine ⟨fun hx ↦ ?_, fun ⟨hp, lam, hlam, hcomp, heq⟩ ↦ ?_⟩
  · obtain ⟨lam, hlam, _⟩ :=
      existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt (hF x) (hmfcq x) hx
    rw [isLagrangeMultiplierAt_iff_kkt] at hlam; exact ⟨hlam.1, lam, hlam.2⟩
  · have hmult := isLagrangeMultiplierAt_iff_kkt.2 ⟨hp, hlam, hcomp, heq⟩
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt (hF x) hp (hmfcq x), mem_image]
    exact ⟨lam, hmult.1, eq_neg_of_add_eq_zero_right hmult.2⟩

end FiniteDimMFCQ

end Papers.arxiv_1811_05144
