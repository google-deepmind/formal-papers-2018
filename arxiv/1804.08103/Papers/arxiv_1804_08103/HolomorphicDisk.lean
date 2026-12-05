module

public import PaperLib.Topology.CompactOpen.CompactSeminorm
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Topology.ContinuousMap.CompactConvergence

/-!
# Space of Holomorphic Functions on a Disk and Canonical Operators

Constructs the locally convex spaces $H_R$ (`Complex.HolomorphicDisk`) of holomorphic functions on
$B(0, R) \subset \mathbb{C}$ under compact convergence and $H_0$ (`Complex.HolomorphicDiskZero`) of
functions vanishing at $0$, with Taylor series, spectral projections, and operators $\theta, I, U,
U^*$.

## Main declarations

* `Complex.diskZeroExtend`, `Complex.HolomorphicDisk`, `Complex.HolomorphicDiskZero`: carriers
  $H_R$ and $H_0$ with completeness, local convexity, and compact supremum seminorms.
* `Complex.monomialDisk`, `Complex.monomialDiskZero`, `Complex.taylorCoeffDisk`,
  `Complex.taylorCoeffDiskCLM`, `Complex.testGeomDiskZero`: monomials, Taylor functionals, Cauchy
  bounds, compactly convergent Taylor expansions, and power-series synthesis.
* `Complex.primRootExp`, `Complex.rotOp`, `Complex.projOp`, `Complex.projOpZero`: rotation $S(n)$
  and orthogonal spectral projections $P_j(n)$.
* `Complex.eulerOp`, `Complex.integralOp`, `Complex.shiftOp`, `Complex.backwardShiftOp`,
  `Complex.integralBackwardShiftOp`: concrete continuous linear operators $\theta, I, U, U^*, IU^*$.

## Source correspondence

* `arXiv:1804.08103v1`, Section 4 (lines 563–596, 631, 680–682):
  `Complex.HolomorphicDisk`, `Complex.HolomorphicDiskZero`, `Complex.primRootExp`,
  `Complex.sum_Icc_primRootExp_zpow`, `Complex.rotOp`, `Complex.projOp`, `Complex.projOpZero`,
  `Complex.sum_Icc_projOp`, `Complex.projOp_mul_projOp`, `Complex.projOp_eq_sum_Icc_mul`,
  `Complex.eulerOp`, `Complex.integralOp`, `Complex.shiftOp`, `Complex.backwardShiftOp`,
  `Complex.integralBackwardShiftOp`.

## Formalization Notes

* **Section 4 (`arXiv:1804.08103v1`, line 662)**: Writes $\limsup_{m \to \infty} |a_m|^{1/m} \le R$
  in place of $R^{-1}$ for $\sum_{m=1}^\infty a_m z^m \in H_R$; see
  `Complex.limsup_nnnorm_taylorCoeffDisk_rpow_le` and `Complex.testGeomDiskZero`.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology intervalIntegral PaperLib
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1804_08103
namespace Complex
open _root_.Complex

/-! ### 1. Zero-Extension and the Holomorphic Disk Spaces $H_R$ and $H_0$ -/

section DiskCarriers
/-- Extension by zero of a continuous map on `ball (0 : ℂ) R` to all of `ℂ`. -/
noncomputable def diskZeroExtend (R : ℝ) (f : C(ball (0 : ℂ) R, ℂ)) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ ball (0 : ℂ) R then f ⟨z, hz⟩ else 0
theorem diskZeroExtend_def (R : ℝ) (f : C(ball (0 : ℂ) R, ℂ)) (z : ℂ) : diskZeroExtend R f z =
    (by classical exact if hz : z ∈ ball (0 : ℂ) R then f ⟨z, hz⟩ else 0) := by rfl
/-- Inside `ball (0 : ℂ) R`, `diskZeroExtend R f z` equals `f ⟨z, hz⟩`. -/
@[simp, grind =] theorem diskZeroExtend_of_mem {R : ℝ} (f : C(ball (0 : ℂ) R, ℂ)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : diskZeroExtend R f z = f ⟨z, hz⟩ := by
  classical simp [diskZeroExtend_def, hz]
/-- Outside `ball (0 : ℂ) R`, `diskZeroExtend R f z` vanishes. -/
@[simp, grind =] theorem diskZeroExtend_of_notMem {R : ℝ} (f : C(ball (0 : ℂ) R, ℂ)) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) R) : diskZeroExtend R f z = 0 := by
  classical simp [diskZeroExtend_def, hz]
private theorem diskZeroExtend_zero (R : ℝ) : diskZeroExtend R (0 : C(ball (0 : ℂ) R, ℂ)) = 0 := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [hz]
private theorem diskZeroExtend_add {R : ℝ} (f g : C(ball (0 : ℂ) R, ℂ)) :
    diskZeroExtend R (f + g) = diskZeroExtend R f + diskZeroExtend R g := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [hz]
private theorem diskZeroExtend_smul {R : ℝ} (c : ℂ) (f : C(ball (0 : ℂ) R, ℂ)) :
    diskZeroExtend R (c • f) = c • diskZeroExtend R f := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [hz]

/-- The `ℂ`-submodule $H_R$ of holomorphic functions on `ball (0 : ℂ) R`, equipped with the induced
compact-open topology. -/
def HolomorphicDisk (R : ℝ) : Submodule ℂ C(ball (0 : ℂ) R, ℂ) where
  carrier := {f | DifferentiableOn ℂ (diskZeroExtend R f) (ball (0 : ℂ) R)}
  zero_mem' := by
    change DifferentiableOn ℂ (diskZeroExtend R 0) _; rw [diskZeroExtend_zero]
    exact differentiableOn_const 0
  add_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (diskZeroExtend R (f + g)) _; rw [diskZeroExtend_add]; exact hf.add hg
  smul_mem' c {f} hf := by
    change DifferentiableOn ℂ (diskZeroExtend R (c • f)) _; rw [diskZeroExtend_smul]
    exact hf.const_smul c
theorem holomorphicDisk_def (R : ℝ) : (HolomorphicDisk R : Set C(ball (0 : ℂ) R, ℂ)) =
    {f | DifferentiableOn ℂ (diskZeroExtend R f) (ball (0 : ℂ) R)} := by rfl
/-- Membership characterization for `HolomorphicDisk R`. -/
@[simp, grind =] theorem mem_holomorphicDisk_iff {R : ℝ} {f : C(ball (0 : ℂ) R, ℂ)} :
    f ∈ HolomorphicDisk R ↔ DifferentiableOn ℂ (diskZeroExtend R f) (ball (0 : ℂ) R) := by rfl
/-- Membership in `HolomorphicDisk R` is equivalent to complex analyticity on `ball (0 : ℂ) R`. -/
theorem mem_holomorphicDisk_iff_analyticOnNhd {R : ℝ} {f : C(ball (0 : ℂ) R, ℂ)} :
    f ∈ HolomorphicDisk R ↔ AnalyticOnNhd ℂ (diskZeroExtend R f) (ball (0 : ℂ) R) :=
  ⟨fun hf ↦ (mem_holomorphicDisk_iff.mp hf).analyticOnNhd isOpen_ball,
    fun hf ↦ mem_holomorphicDisk_iff.mpr hf.differentiableOn⟩

/-- `HolomorphicDisk R` is closed in `C(ball (0 : ℂ) R, ℂ)` under compact convergence. -/
theorem isClosed_holomorphicDisk (R : ℝ) :
    IsClosed (HolomorphicDisk R : Set C(ball (0 : ℂ) R, ℂ)) := by
  rw [isClosed_iff_forall_filter]; intro f l hne hle htend
  rw [SetLike.mem_coe, mem_holomorphicDisk_iff]
  have hdiff : ∀ᶠ g in l, DifferentiableOn ℂ (diskZeroExtend R g) (ball (0 : ℂ) R) :=
    eventually_iff_exists_mem.mpr
      ⟨HolomorphicDisk R, hle Subset.rfl, fun _ hg ↦ mem_holomorphicDisk_iff.mp hg⟩
  refine TendstoLocallyUniformlyOn.differentiableOn ?_ hdiff isOpen_ball
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKsub hK
  let K' : Compacts (ball (0 : ℂ) R) :=
    ⟨Subtype.val ⁻¹' K, IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])⟩
  rw [tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [((ContinuousMap.withSeminorms_compactSeminorm
    (X := ball (0 : ℂ) R) ℂ ℂ).tendsto_nhds id f).mp htend K' ε hε] with g hg z hz
  have hzb : z ∈ ball (0 : ℂ) R := hKsub hz
  rw [diskZeroExtend_of_mem f hzb, diskZeroExtend_of_mem g hzb, dist_eq_norm,
    norm_sub_rev (f ⟨z, hzb⟩) (g ⟨z, hzb⟩), ← ContinuousMap.sub_apply]
  exact (ContinuousMap.norm_apply_le_compactSeminorm (𝕜 := ℂ) (g - f) (K := K') hz).trans_lt hg

/-- `HolomorphicDisk R` is a uniform additive group under compact convergence. -/
instance instIsUniformAddGroupHolomorphicDisk (R : ℝ) : IsUniformAddGroup (HolomorphicDisk R) :=
  IsUniformAddGroup.comap (HolomorphicDisk R).subtype.toAddMonoidHom
/-- `HolomorphicDisk R` is complete under compact convergence. -/
instance instCompleteSpaceHolomorphicDisk (R : ℝ) : CompleteSpace (HolomorphicDisk R) :=
  have : LocallyCompactSpace (ball (0 : ℂ) R) := isOpen_ball.locallyCompactSpace
  (isClosed_holomorphicDisk R).completeSpace_coe
/-- Ring structure on `HolomorphicDisk R →L[ℂ] HolomorphicDisk R`. -/
noncomputable instance instRingHolomorphicDiskCLM (R : ℝ) :
    Ring (HolomorphicDisk R →L[ℂ] HolomorphicDisk R) := ContinuousLinearMap.ring
/-- `ℂ`-algebra structure on `HolomorphicDisk R →L[ℂ] HolomorphicDisk R`. -/
noncomputable instance instAlgebraHolomorphicDiskCLM (R : ℝ) :
    Algebra ℂ (HolomorphicDisk R →L[ℂ] HolomorphicDisk R) := ContinuousLinearMap.algebra

namespace HolomorphicDisk
variable {R : ℝ}
/-- Extensionality for `HolomorphicDisk R` by pointwise agreement on `ball (0 : ℂ) R`. -/
@[ext] theorem ext {f g : HolomorphicDisk R} (h : ∀ z : ball (0 : ℂ) R, f.1 z = g.1 z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)
private theorem subsingleton_of_nonpos (hR : R ≤ 0) : Subsingleton (HolomorphicDisk R) :=
  ⟨fun _ _ ↦ ext fun z ↦
    (not_lt_of_ge hR ((norm_nonneg z.1).trans_lt (mem_ball_zero_iff.mp z.2))).elim⟩
private theorem differentiableOn (f : HolomorphicDisk R) :
    DifferentiableOn ℂ (diskZeroExtend R f.1) (ball (0 : ℂ) R) := mem_holomorphicDisk_iff.mp f.2
private theorem analyticOnNhd (f : HolomorphicDisk R) :
    AnalyticOnNhd ℂ (diskZeroExtend R f.1) (ball (0 : ℂ) R) :=
  mem_holomorphicDisk_iff_analyticOnNhd.mp f.2

/-- Construct `f : HolomorphicDisk R` from `g : ℂ → ℂ` differentiable on `ball (0 : ℂ) R`. -/
def mkOfDifferentiableOn (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    HolomorphicDisk R :=
  ⟨⟨fun z ↦ g z.1, hg.continuousOn.domRestrict⟩, mem_holomorphicDisk_iff.mpr <|
    hg.congr fun _ hz ↦ diskZeroExtend_of_mem ⟨fun w ↦ g w.1, hg.continuousOn.domRestrict⟩ hz⟩
@[simp, grind =] theorem mkOfDifferentiableOn_apply (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) (z : ball (0 : ℂ) R) :
    (mkOfDifferentiableOn g hg).1 z = g z.1 := by rfl

/-- Continuous `ℂ`-linear point evaluation on `HolomorphicDisk R`. -/
noncomputable def evalCLM (z : ball (0 : ℂ) R) : HolomorphicDisk R →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ z).comp (HolomorphicDisk R).subtypeL
@[simp, grind =] theorem evalCLM_apply (z : ball (0 : ℂ) R) (f : HolomorphicDisk R) :
    evalCLM z f = f.1 z := by rfl

/-- Compact supremum seminorm on `HolomorphicDisk R` over `K : Compacts (ball (0 : ℂ) R)`. -/
noncomputable def compactSeminorm (K : Compacts (ball (0 : ℂ) R)) :
    Seminorm ℂ (HolomorphicDisk R) :=
  (ContinuousMap.compactSeminorm ℂ ℂ K).comp (HolomorphicDisk R).subtype
theorem compactSeminorm_def (K : Compacts (ball (0 : ℂ) R)) : compactSeminorm K =
    (ContinuousMap.compactSeminorm ℂ ℂ K).comp (HolomorphicDisk R).subtype := by rfl
@[simp, grind =] theorem compactSeminorm_apply (K : Compacts (ball (0 : ℂ) R))
    (f : HolomorphicDisk R) :
    compactSeminorm K f = ContinuousMap.compactSeminorm ℂ ℂ K f.1 := by rfl
private theorem compactSeminorm_le_iff {K : Compacts (ball (0 : ℂ) R)} {f : HolomorphicDisk R}
    {C : ℝ} (hC : 0 ≤ C) : compactSeminorm K f ≤ C ↔ ∀ z ∈ K, ‖f.1 z‖ ≤ C :=
  ContinuousMap.compactSeminorm_le_iff (𝕜 := ℂ) hC
private theorem compactSeminorm_mono {K₁ K₂ : Compacts (ball (0 : ℂ) R)} (h : K₁ ≤ K₂) :
    compactSeminorm K₁ ≤ compactSeminorm K₂ :=
  fun f ↦ ContinuousMap.compactSeminorm_mono (𝕜 := ℂ) (E := ℂ) h f.1
/-- The family `compactSeminorm` generates the topology on `HolomorphicDisk R`. -/
theorem withSeminorms_compactSeminorm :
    WithSeminorms (compactSeminorm :
      SeminormFamily ℂ (HolomorphicDisk R) (Compacts (ball (0 : ℂ) R))) :=
  IsInducing.subtypeVal.withSeminorms
    (ContinuousMap.withSeminorms_compactSeminorm (X := ball (0 : ℂ) R) ℂ ℂ)

/-- Closed subdisk of radius `r` (`0 ≤ r < R`) as an element of `Compacts (ball 0 R)`. -/
noncomputable def closedBallCompacts {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R) :
    Compacts (ball (0 : ℂ) R) :=
  ⟨Subtype.val ⁻¹' closedBall (0 : ℂ) r, IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_closedBall 0 r) (by
      have _ := hr₀; rw [Subtype.range_coe]; exact closedBall_subset_ball hr)⟩
/-- Membership in `closedBallCompacts hr₀ hr` is equivalent to `‖z.1‖ ≤ r`. -/
@[simp, grind =] theorem mem_closedBallCompacts_iff {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    {z : ball (0 : ℂ) R} : z ∈ closedBallCompacts hr₀ hr ↔ ‖z.1‖ ≤ r := by
  change z.1 ∈ closedBall (0 : ℂ) r ↔ ‖z.1‖ ≤ r; exact mem_closedBall_zero_iff
private theorem exists_le_closedBallCompacts (hR : 0 < R) (K : Compacts (ball (0 : ℂ) R)) :
    ∃ (r : ℝ) (hr₀ : 0 < r) (hr : r < R), K ≤ closedBallCompacts hr₀.le hr := by
  rcases eq_empty_or_nonempty (K : Set (ball (0 : ℂ) R)) with hK0 | hKne
  · refine ⟨R / 2, half_pos hR, half_lt_self hR, fun z hz ↦ ?_⟩
    have hz' : z ∈ (K : Set (ball (0 : ℂ) R)) := hz; rw [hK0] at hz'; exact hz'.elim
  · obtain ⟨z₀, -, hz₀max⟩ := K.isCompact.exists_isMaxOn hKne
      (continuous_norm.comp_continuousOn continuous_subtype_val.continuousOn)
    have hz₀lt : ‖z₀.1‖ < R := mem_ball_zero_iff.mp z₀.2
    set r := max (R / 2) ((‖z₀.1‖ + R) / 2)
    have hr₀ : 0 < r := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
    have hr : r < R := max_lt (half_lt_self hR) (by linarith)
    exact ⟨r, hr₀, hr, fun z hz ↦ (mem_closedBallCompacts_iff hr₀.le hr).mpr <|
      (hz₀max hz).trans ((by linarith : ‖z₀.1‖ ≤ (‖z₀.1‖ + R) / 2).trans (le_max_right _ _))⟩
end HolomorphicDisk

private theorem norm_diskZeroExtend_le_cb {R r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    (f : HolomorphicDisk R) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖diskZeroExtend R f.1 w‖ ≤
      HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀ hr) f := by
  rw [diskZeroExtend_of_mem f.1 (mem_ball_zero_iff.mpr (hw.trans_lt hr))]
  exact ContinuousMap.norm_apply_le_compactSeminorm (𝕜 := ℂ) f.1
    ((HolomorphicDisk.mem_closedBallCompacts_iff hr₀ hr).mpr hw)

/-- `HolomorphicDisk R` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceHolomorphicDisk (R : ℝ) : LocallyConvexSpace ℝ (HolomorphicDisk R) :=
  HolomorphicDisk.withSeminorms_compactSeminorm.toLocallyConvexSpace

/-- The `ℂ`-submodule $H_0 \subseteq H_R$ of holomorphic functions vanishing at $0$ (`0 < R`). -/
def HolomorphicDiskZero (R : ℝ) : Submodule ℂ (HolomorphicDisk R) where
  carrier := {f : HolomorphicDisk R | ∀ hR : 0 < R, f.1 ⟨0, mem_ball_self hR⟩ = 0}
  zero_mem' _ := rfl
  add_mem' hf hg hR := by simp [hf hR, hg hR]
  smul_mem' c {f} hf hR := by simp [hf hR]
theorem holomorphicDiskZero_def (R : ℝ) : (HolomorphicDiskZero R : Set (HolomorphicDisk R)) =
    {f : HolomorphicDisk R | ∀ hR : 0 < R, f.1 ⟨0, mem_ball_self hR⟩ = 0} := by rfl
/-- Membership characterization for `HolomorphicDiskZero R`. -/
@[simp, grind =] theorem mem_holomorphicDiskZero_iff {R : ℝ} {f : HolomorphicDisk R} :
    f ∈ HolomorphicDiskZero R ↔ ∀ hR : 0 < R, f.1 ⟨0, mem_ball_self hR⟩ = 0 := by rfl
/-- `HolomorphicDiskZero R` is closed in `HolomorphicDisk R`. -/
theorem isClosed_holomorphicDiskZero (R : ℝ) :
    IsClosed (HolomorphicDiskZero R : Set (HolomorphicDisk R)) := by
  by_cases hR : 0 < R
  · have heq : (HolomorphicDiskZero R : Set (HolomorphicDisk R)) =
        HolomorphicDisk.evalCLM ⟨0, mem_ball_self hR⟩ ⁻¹' {0} := by
      ext f; simp only [SetLike.mem_coe, mem_holomorphicDiskZero_iff, mem_preimage,
        mem_singleton_iff, HolomorphicDisk.evalCLM_apply]
      exact ⟨fun hf ↦ hf hR, fun hf _ ↦ hf⟩
    rw [heq]; exact isClosed_singleton.preimage (HolomorphicDisk.evalCLM _).continuous
  · have heq : (HolomorphicDiskZero R : Set (HolomorphicDisk R)) = univ :=
      eq_univ_of_forall fun _ hR' ↦ (hR hR').elim
    rw [heq]; exact isClosed_univ

/-- `HolomorphicDiskZero R` is a uniform additive group. -/
instance instIsUniformAddGroupHolomorphicDiskZero (R : ℝ) :
    IsUniformAddGroup (HolomorphicDiskZero R) :=
  IsUniformAddGroup.comap (HolomorphicDiskZero R).subtype.toAddMonoidHom
/-- `HolomorphicDiskZero R` is complete under compact convergence. -/
instance instCompleteSpaceHolomorphicDiskZero (R : ℝ) : CompleteSpace (HolomorphicDiskZero R) :=
  (isClosed_holomorphicDiskZero R).completeSpace_coe
/-- `HolomorphicDiskZero R` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceHolomorphicDiskZero (R : ℝ) :
    LocallyConvexSpace ℝ (HolomorphicDiskZero R) := by
  have hind : IsInducing ((HolomorphicDiskZero R).subtype) := IsInducing.subtypeVal
  exact (hind.withSeminorms
    (HolomorphicDisk.withSeminorms_compactSeminorm (R := R))).toLocallyConvexSpace
/-- Ring structure on `HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R`. -/
noncomputable instance instRingHolomorphicDiskZeroCLM (R : ℝ) :
    Ring (HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R) := ContinuousLinearMap.ring
/-- `ℂ`-algebra structure on `HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R`. -/
noncomputable instance instAlgebraHolomorphicDiskZeroCLM (R : ℝ) :
    Algebra ℂ (HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R) := ContinuousLinearMap.algebra

namespace HolomorphicDiskZero
/-- Extensionality for `HolomorphicDiskZero R` by pointwise agreement on `ball (0 : ℂ) R`. -/
@[ext] theorem ext {R : ℝ} {f g : HolomorphicDiskZero R}
    (h : ∀ z : ball (0 : ℂ) R, f.1.1 z = g.1.1 z) : f = g := Subtype.ext (HolomorphicDisk.ext h)
private theorem subsingleton_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    Subsingleton (HolomorphicDiskZero R) :=
  have : Subsingleton (HolomorphicDisk R) := HolomorphicDisk.subsingleton_of_nonpos hR
  inferInstance
end HolomorphicDiskZero

private noncomputable def mkDiskCLM {R : ℝ} (G : HolomorphicDisk R → ℂ → ℂ)
    (hdiff : ∀ f, DifferentiableOn ℂ (G f) (ball (0 : ℂ) R))
    (hadd : ∀ f g, ∀ z : ball (0 : ℂ) R, G (f + g) z.1 = G f z.1 + G g z.1)
    (hsmul : ∀ (c : ℂ) f, ∀ z : ball (0 : ℂ) R, G (c • f) z.1 = c * G f z.1)
    (hbound : 0 < R → ∀ r : ℝ, 0 < r → r < R → ∃ (r' : ℝ) (hr'₀ : 0 ≤ r') (hr' : r' < R)
      (C : ℝ), 0 ≤ C ∧ ∀ (f : HolomorphicDisk R) (z : ball (0 : ℂ) R), ‖z.1‖ ≤ r →
        ‖G f z.1‖ ≤ C * HolomorphicDisk.compactSeminorm
          (HolomorphicDisk.closedBallCompacts hr'₀ hr') f) :
    HolomorphicDisk R →L[ℂ] HolomorphicDisk R := by
  let L : HolomorphicDisk R →ₗ[ℂ] HolomorphicDisk R :=
    { toFun := fun f ↦ HolomorphicDisk.mkOfDifferentiableOn (G f) (hdiff f)
      map_add' := fun f g ↦ by ext z; exact hadd f g z
      map_smul' := fun c f ↦ by ext z; exact hsmul c f z }
  refine ⟨L, ?_⟩; rcases lt_or_ge 0 R with hR | hR
  · refine WithSeminorms.continuous_of_isBounded HolomorphicDisk.withSeminorms_compactSeminorm
      HolomorphicDisk.withSeminorms_compactSeminorm L fun K ↦ ?_
    obtain ⟨r, hr₀, hr, hKr⟩ := HolomorphicDisk.exists_le_closedBallCompacts hR K
    obtain ⟨r', hr'₀, hr', C, hC₀, hC⟩ := hbound hR r hr₀ hr
    let K' := HolomorphicDisk.closedBallCompacts hr'₀ hr'; let C_nn : ℝ≥0 := ⟨C, hC₀⟩
    refine ⟨{K'}, C_nn, fun f ↦ ?_⟩; rw [Seminorm.comp_apply, Finset.sup_singleton]
    change HolomorphicDisk.compactSeminorm K (L f) ≤ C * HolomorphicDisk.compactSeminorm K' f
    rw [HolomorphicDisk.compactSeminorm_le_iff (mul_nonneg hC₀ (apply_nonneg _ _))]
    exact fun z hz ↦ hC f z ((HolomorphicDisk.mem_closedBallCompacts_iff hr₀.le hr).mp (hKr hz))
  · have : Subsingleton (HolomorphicDisk R) := HolomorphicDisk.subsingleton_of_nonpos hR
    exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
end DiskCarriers

/-! ### 2. Monomials, Taylor Coefficients, Power-Series Convergence, and Cauchy–Hadamard Bounds -/

section TaylorSeriesAndMonomials
private theorem seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ E) (s : Finset ι) (u : ι → E) : p (∑ i ∈ s, u i) ≤ ∑ i ∈ s, p (u i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith [map_add_le_add p (u i) (∑ x ∈ s, u x)]

private theorem hasSum_holomorphicDiskZero_iff {R : ℝ} {ι : Type*}
    {u : ι → HolomorphicDiskZero R} {f : HolomorphicDiskZero R} :
    HasSum u f ↔ HasSum (fun i ↦ (u i : HolomorphicDisk R)) (f : HolomorphicDisk R) := by
  unfold HasSum; rw [IsInducing.subtypeVal.tendsto_nhds_iff]
  exact tendsto_congr fun s ↦ map_sum (HolomorphicDiskZero R).subtype u s

private theorem summable_holomorphicDisk_of_compactSeminorm {R : ℝ} {u : ℕ → HolomorphicDisk R}
    (hu : ∀ K : Compacts (ball (0 : ℂ) R),
      Summable fun m ↦ HolomorphicDisk.compactSeminorm K (u m)) : Summable u := by
  rw [summable_iff_vanishing]; intro U hU
  obtain ⟨s, ε, hε, hsU⟩ := (HolomorphicDisk.withSeminorms_compactSeminorm.mem_nhds_iff 0 U).mp hU
  let K : Compacts (ball (0 : ℂ) R) := s.sup id
  obtain ⟨s₀, hs₀⟩ := (hu K).vanishing (ball_mem_nhds 0 hε)
  refine ⟨s₀, fun t ht ↦ hsU ?_⟩; rw [Seminorm.mem_ball_zero]
  have h1 := (SeminormFamily.finset_sup_comp (ContinuousMap.compactSeminorm ℂ ℂ) s
    (HolomorphicDisk R).subtype).symm
  have h2 : s.sup (ContinuousMap.compactSeminorm (X := ball (0 : ℂ) R) ℂ ℂ) =
      ContinuousMap.compactSeminorm ℂ ℂ K := (ContinuousMap.compactSeminorm_finset_sup s id).symm
  have hsup : (s.sup HolomorphicDisk.compactSeminorm) (∑ m ∈ t, u m) =
      HolomorphicDisk.compactSeminorm K (∑ m ∈ t, u m) := by
    change (s.sup (SeminormFamily.comp _ _)) _ = _; rw [h1, h2]; rfl
  have hsum := hs₀ t ht
  rw [mem_ball, dist_zero_right,
    Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦ apply_nonneg _ (u m))] at hsum
  exact hsup ▸ (seminorm_sum_le _ t u).trans_lt hsum

private theorem compactSeminorm_le_tsum_of_hasSum {R : ℝ} (K : Compacts (ball (0 : ℂ) R))
    {u : ℕ → HolomorphicDisk R} {f : HolomorphicDisk R} (hsum : HasSum u f) {a : ℕ → ℝ}
    (ha : Summable a) (hle : ∀ m : ℕ, HolomorphicDisk.compactSeminorm K (u m) ≤ a m) :
    HolomorphicDisk.compactSeminorm K f ≤ ∑' m : ℕ, a m :=
  le_of_tendsto_of_tendsto
    ((HolomorphicDisk.withSeminorms_compactSeminorm.continuous_seminorm K |>.tendsto f).comp
      hsum.tendsto_sum_nat) ha.hasSum.tendsto_sum_nat
    (.of_forall fun N ↦
      (seminorm_sum_le _ (Finset.range N) u).trans (Finset.sum_le_sum fun m _ ↦ hle m))

/-- The `k`-th monomial $e_k(z) = z^k$ in `HolomorphicDisk R`. -/
noncomputable def monomialDisk (R : ℝ) (k : ℕ) : HolomorphicDisk R :=
  HolomorphicDisk.mkOfDifferentiableOn (fun z : ℂ ↦ z ^ k)
    (differentiable_id.pow k).differentiableOn
theorem monomialDisk_def (R : ℝ) (k : ℕ) : monomialDisk R k =
    HolomorphicDisk.mkOfDifferentiableOn (fun z : ℂ ↦ z ^ k)
      (differentiable_id.pow k).differentiableOn := by rfl
@[simp, grind =] theorem monomialDisk_apply (R : ℝ) (k : ℕ) (z : ball (0 : ℂ) R) :
    (monomialDisk R k).1 z = z.1 ^ k := by rfl
private theorem diskZeroExtend_monomialDisk_of_mem {R : ℝ} (k : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : diskZeroExtend R (monomialDisk R k).1 z = z ^ k := by
  simp [monomialDisk_def, hz]
private theorem compactSeminorm_closedBall_monomialDisk_le {R r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    (k : ℕ) : HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀ hr)
      (monomialDisk R k) ≤ r ^ k := by
  rw [HolomorphicDisk.compactSeminorm_le_iff (pow_nonneg hr₀ k)]
  exact fun z hz ↦ (norm_pow z.1 k).le.trans
    (pow_le_pow_left₀ (norm_nonneg _) ((HolomorphicDisk.mem_closedBallCompacts_iff hr₀ hr).mp hz) k)

/-- For `k ≠ 0`, the `k`-th monomial $e_k(z) = z^k$ in `HolomorphicDiskZero R`. -/
noncomputable def monomialDiskZero (R : ℝ) (k : ℕ) (hk : k ≠ 0) : HolomorphicDiskZero R :=
  ⟨monomialDisk R k, by rw [mem_holomorphicDiskZero_iff]; exact fun _ ↦ zero_pow hk⟩
/-- Coercion of `monomialDiskZero R k hk` to `HolomorphicDisk R` is `monomialDisk R k`. -/
@[simp, grind =] theorem coe_monomialDiskZero (R : ℝ) (k : ℕ) (hk : k ≠ 0) :
    (monomialDiskZero R k hk : HolomorphicDisk R) = monomialDisk R k := by rfl
/-- Pointwise evaluation of `monomialDiskZero R k hk` at `z ∈ ball 0 R`. -/
@[grind =] theorem monomialDiskZero_apply (R : ℝ) (k : ℕ) (hk : k ≠ 0)
    (z : ball (0 : ℂ) R) : (monomialDiskZero R k hk).1.1 z = z.1 ^ k := by rfl

section PosRadius
variable {R : ℝ}

private theorem norm_iteratedDeriv_div_factorial_mul_pow_le {r : ℝ} (hr₀ : 0 < r) (hr : r < R)
    (m : ℕ) (f : HolomorphicDisk R) :
    ‖iteratedDeriv m (diskZeroExtend R f.1) 0 / (m.factorial : ℂ)‖ * r ^ m ≤
      HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀.le hr) f := by
  set C := HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀.le hr) f
  have hdiff := (HolomorphicDisk.differentiableOn f).diffContOnCl_ball (closedBall_subset_ball hr)
  have hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖diskZeroExtend R f.1 z‖ ≤ C := fun z hz ↦
    norm_diskZeroExtend_le_cb hr₀.le hr f (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hz))
  have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr₀ hdiff hbound
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hrpow_pos : 0 < r ^ m := pow_pos hr₀ m
  rw [norm_div, norm_natCast, div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
  exact (mul_le_mul_of_nonneg_right hcauchy hrpow_pos.le).trans_eq (by field_simp [hrpow_pos.ne'])

private noncomputable def taylorCoeffDiskLinear (hR : 0 < R) (m : ℕ) :
    HolomorphicDisk R →ₗ[ℂ] ℂ where
  toFun f := iteratedDeriv m (diskZeroExtend R f.1) 0 / (m.factorial : ℂ)
  map_add' f g := by
    have hf := (HolomorphicDisk.analyticOnNhd f 0 (mem_ball_self hR)).contDiffAt (n := m)
    have hg := (HolomorphicDisk.analyticOnNhd g 0 (mem_ball_self hR)).contDiffAt (n := m)
    change iteratedDeriv m (diskZeroExtend R (f.1 + g.1)) 0 / (m.factorial : ℂ) = _
    rw [diskZeroExtend_add, iteratedDeriv_add hf hg, add_div]
  map_smul' c f := by
    change iteratedDeriv m (diskZeroExtend R (c • f.1)) 0 / (m.factorial : ℂ) = _
    rw [diskZeroExtend_smul, iteratedDeriv_const_smul_field, smul_eq_mul, smul_eq_mul,
      RingHom.id_apply, mul_div_assoc]

/-- Continuous `ℂ`-linear functional extracting the `m`-th Taylor coefficient at `0` (`0 < R`). -/
noncomputable def taylorCoeffDiskCLM (hR : 0 < R) (m : ℕ) : HolomorphicDisk R →L[ℂ] ℂ := by
  refine ⟨taylorCoeffDiskLinear hR m, ?_⟩
  set r := R / 2; have hr₀ : 0 < r := half_pos hR; have hr : r < R := half_lt_self hR
  let K := HolomorphicDisk.closedBallCompacts hr₀.le hr
  refine HolomorphicDisk.withSeminorms_compactSeminorm.continuous_normedSpace_rng ℂ
    (taylorCoeffDiskLinear hR m) ⟨{K}, ⟨r⁻¹ ^ m, pow_nonneg (inv_nonneg.mpr hr₀.le) m⟩, fun f ↦ ?_⟩
  rw [Seminorm.comp_apply, Finset.sup_singleton]
  change ‖iteratedDeriv m (diskZeroExtend R f.1) 0 / (m.factorial : ℂ)‖ ≤
    r⁻¹ ^ m * HolomorphicDisk.compactSeminorm K f
  have hc := norm_iteratedDeriv_div_factorial_mul_pow_le hr₀ hr m f
  have hrpow : 0 < r ^ m := pow_pos hr₀ m
  calc ‖iteratedDeriv m (diskZeroExtend R f.1) 0 / (m.factorial : ℂ)‖
      = (‖iteratedDeriv m (diskZeroExtend R f.1) 0 / (m.factorial : ℂ)‖ * r ^ m) * r⁻¹ ^ m := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr₀.ne', one_pow, mul_one]
    _ ≤ r⁻¹ ^ m * HolomorphicDisk.compactSeminorm K f := by
        rw [mul_comm (r⁻¹ ^ m)]
        exact mul_le_mul_of_nonneg_right hc (pow_nonneg (inv_nonneg.mpr hr₀.le) m)

/-- The `m`-th Taylor coefficient `f^{(m)}(0) / m!` on `HolomorphicDisk R` (`0 < R`). -/
noncomputable def taylorCoeffDisk (hR : 0 < R) (m : ℕ) (f : HolomorphicDisk R) : ℂ :=
  taylorCoeffDiskCLM hR m f
theorem taylorCoeffDisk_def (hR : 0 < R) (m : ℕ) (f : HolomorphicDisk R) :
    taylorCoeffDisk hR m f = iteratedDeriv m (diskZeroExtend R f.1) 0 / (m.factorial : ℂ) := by rfl
@[simp, grind =] theorem taylorCoeffDiskCLM_apply (hR : 0 < R) (m : ℕ) (f : HolomorphicDisk R) :
    taylorCoeffDiskCLM hR m f = taylorCoeffDisk hR m f := by rfl
/-- The `0`-th Taylor coefficient at `0` equals evaluation at `0`. -/
@[simp, grind =] theorem taylorCoeffDisk_zero (hR : 0 < R) (f : HolomorphicDisk R) :
    taylorCoeffDisk hR 0 f = f.1 ⟨0, mem_ball_self hR⟩ := by
  simp [taylorCoeffDisk_def, mem_ball_self hR]
/-- **Cauchy's inequality on closed subdisks**: for `0 < r < R`,
`‖taylorCoeffDisk hR m f‖ * r ^ m ≤ compactSeminorm K_r f`. -/
theorem norm_taylorCoeffDisk_mul_pow_le {r : ℝ} (hR : 0 < R) (hr₀ : 0 < r) (hr : r < R)
    (m : ℕ) (f : HolomorphicDisk R) : ‖taylorCoeffDisk hR m f‖ * r ^ m ≤
      HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₀.le hr) f :=
  taylorCoeffDisk_def hR m f ▸ norm_iteratedDeriv_div_factorial_mul_pow_le hr₀ hr m f

/-- Biorthogonality of `taylorCoeffDisk` and `monomialDisk` (`0 < R`). -/
@[simp, grind =] theorem taylorCoeffDisk_monomialDisk (hR : 0 < R) (k m : ℕ) :
    taylorCoeffDisk hR m (monomialDisk R k) = if m = k then 1 else 0 := by
  have heq : diskZeroExtend R (monomialDisk R k).1 =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ k) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
      using diskZeroExtend_monomialDisk_of_mem k hz
  rw [taylorCoeffDisk_def, heq.iteratedDeriv_eq m, iteratedDeriv_fun_pow_zero]
  by_cases hmk : m = k
  · subst hmk; simp [Nat.factorial_ne_zero m]
  · simp [hmk]

/-- Every `monomialDisk R k` is nonzero when `0 < R`. -/
theorem monomialDisk_ne_zero (hR : 0 < R) (k : ℕ) : monomialDisk R k ≠ 0 := fun h0 ↦ by
  have hc := congrArg (taylorCoeffDiskCLM hR k) h0
  rw [map_zero, taylorCoeffDiskCLM_apply, taylorCoeffDisk_monomialDisk hR] at hc; simp at hc
/-- For `0 < R`, `{monomialDisk R k}_{k : ℕ}` is `ℂ`-linearly independent. -/
theorem linearIndependent_monomialDisk (hR : 0 < R) : LinearIndependent ℂ (monomialDisk R) := by
  rw [linearIndependent_iff']; intro s g hsum k hk
  have hc := congrArg (taylorCoeffDiskCLM hR k) hsum
  rw [map_sum, map_zero] at hc; simpa [taylorCoeffDisk_monomialDisk hR, hk] using hc
/-- For `0 < R`, `HolomorphicDisk R` is infinite-dimensional (`¬ Module.Finite ℂ`). -/
theorem not_finite_holomorphicDisk (hR : 0 < R) : ¬ Module.Finite ℂ (HolomorphicDisk R) :=
  fun _ ↦ Infinite.not_finite (α := ℕ) (linearIndependent_monomialDisk hR).finite

/-- For `0 < R` and `0 < r < R`, `Summable (fun m ↦ ‖taylorCoeffDisk hR m g‖ * r ^ m)`. -/
theorem summable_norm_taylorCoeffDisk_mul_pow {r : ℝ} (hR : 0 < R) (hr₀ : 0 < r) (hr : r < R)
    (g : HolomorphicDisk R) : Summable (fun m : ℕ ↦ ‖taylorCoeffDisk hR m g‖ * r ^ m) := by
  set r₂ := (r + R) / 2 with hr₂_def
  have hr₂₀ : 0 < r₂ := by linarith
  have hr₁₂ : r < r₂ := by linarith
  have hr₂ : r₂ < R := by linarith
  have hq₀ : 0 ≤ r / r₂ := div_nonneg hr₀.le hr₂₀.le
  set C := HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) g
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le m))
    (fun m ↦ ?_) ((summable_geometric_of_lt_one hq₀ ((div_lt_one hr₂₀).mpr hr₁₂)).mul_left C)
  have heq : ‖taylorCoeffDisk hR m g‖ * r ^ m =
      (‖taylorCoeffDisk hR m g‖ * r₂ ^ m) * (r / r₂) ^ m := by
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr₂₀.ne']
  exact heq ▸ mul_le_mul_of_nonneg_right
    (norm_taylorCoeffDisk_mul_pow_le hR hr₂₀ hr₂ m g) (pow_nonneg hq₀ m)

private theorem nnnorm_rpow_one_div_le_iff {w : ℂ} {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    (‖w‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)) ≤ ENNReal.ofReal a ↔ ‖w‖ ≤ a ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := ENNReal.rpow_le_rpow h hm_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg ha.le m)).mp hp
  · have hp : (‖w‖₊ : ℝ≥0∞) ≤ (ENNReal.ofReal a) ^ (m : ℝ) := by
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal h
    exact (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one])

/-- **Cauchy–Hadamard upper bound** for `g : HolomorphicDisk R` (`0 < R`):
$\limsup_{m \to \infty} \|a_m\|_+^{1/m} \le R^{-1}$. -/
theorem limsup_nnnorm_taylorCoeffDisk_rpow_le (hR : 0 < R) (g : HolomorphicDisk R) :
    limsup (fun m : ℕ ↦ (‖taylorCoeffDisk hR m g‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) atTop ≤
      ENNReal.ofReal R⁻¹ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set ρ : ℝ := R⁻¹ + (ε : ℝ) with hρ_def
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR; have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hρ_pos : 0 < ρ := add_pos hRinv_pos hε_pos
  set r : ℝ := ρ⁻¹; have hr₀ : 0 < r := inv_pos.mpr hρ_pos
  have hr : r < R := by
    simpa [r] using (inv_lt_inv₀ hρ_pos hRinv_pos).mpr (lt_add_of_pos_right R⁻¹ hε_pos)
  have hev1 : ∀ᶠ m : ℕ in atTop, ‖taylorCoeffDisk hR m g‖ * r ^ m < 1 :=
    (Metric.tendsto_nhds.mp (summable_norm_taylorCoeffDisk_mul_pow hR hr₀ hr g).tendsto_atTop_zero
      1 one_pos).mono fun m hm ↦ by
      simpa [dist_zero_right,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le m))] using hm
  refine limsup_le_of_le isCobounded_le_of_bot ?_
  filter_upwards [hev1, eventually_ge_atTop 1] with m hm hm1
  have hε_eq : ENNReal.ofReal R⁻¹ + ε = ENNReal.ofReal ρ := by
    rw [hρ_def, ENNReal.ofReal_add hRinv_pos.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  rw [hε_eq, nnnorm_rpow_one_div_le_iff hρ_pos hm1]
  simpa [r, one_div, inv_pow, inv_inv] using (le_div_iff₀ (pow_pos hr₀ m)).mpr hm.le

/-- **Power-series synthesis in `HolomorphicDisk R`** (`0 < R`). -/
theorem summable_monomialDisk_of_summable_norm_mul_pow (hR : 0 < R) {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) :
    Summable (fun m : ℕ ↦ c m • monomialDisk R m) := by
  refine summable_holomorphicDisk_of_compactSeminorm fun K ↦ ?_
  obtain ⟨r, hr₀, hr, hKr⟩ := HolomorphicDisk.exists_le_closedBallCompacts hR K
  refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun m ↦ ?_) (hc r hr₀ hr)
  refine (HolomorphicDisk.compactSeminorm_mono hKr _).trans ?_; rw [map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (compactSeminorm_closedBall_monomialDisk_le hr₀.le hr m) (norm_nonneg _)

/-- **Taylor expansion convergence in `HolomorphicDisk R`** (`0 < R`). -/
theorem hasSum_taylorCoeffDisk_monomialDisk (hR : 0 < R) (f : HolomorphicDisk R) :
    HasSum (fun m : ℕ ↦ taylorCoeffDisk hR m f • monomialDisk R m) f := by
  have hsum := (summable_monomialDisk_of_summable_norm_mul_pow hR
    fun r hr₀ hr ↦ summable_norm_taylorCoeffDisk_mul_pow hR hr₀ hr f).hasSum
  have heq : (∑' m : ℕ, taylorCoeffDisk hR m f • monomialDisk R m) = f := by
    ext z; have hev := hsum.mapL (HolomorphicDisk.evalCLM z)
    have htaylor := hasSum_taylorSeries_on_ball (HolomorphicDisk.differentiableOn f) z.2
    rw [diskZeroExtend_of_mem f.1 z.2] at htaylor
    simpa only [HolomorphicDisk.evalCLM_apply] using hev.unique (htaylor.congr_fun fun m ↦ by
      simp only [HolomorphicDisk.evalCLM_apply, Submodule.coe_smul_of_tower,
        ContinuousMap.smul_apply, monomialDisk_apply, taylorCoeffDisk_def, sub_zero,
        smul_eq_mul, div_eq_mul_inv]; ring)
  rwa [heq] at hsum

/-- **Taylor expansion convergence in `HolomorphicDiskZero R`** (`0 < R`). -/
theorem hasSum_taylorCoeffDisk_monomialDiskZero (hR : 0 < R) (f : HolomorphicDiskZero R) :
    HasSum (fun m : ℕ ↦ if hm : m = 0 then (0 : HolomorphicDiskZero R)
      else taylorCoeffDisk hR m f.1 • monomialDiskZero R m hm) f := by
  rw [hasSum_holomorphicDiskZero_iff]
  refine (hasSum_taylorCoeffDisk_monomialDisk hR f.1).congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp [taylorCoeffDisk_zero hR, f.2 hR]
  · simp [hm]

/-- Continuous linear maps on `HolomorphicDisk R` into a `T2Space` module are determined by
their values on `monomialDisk R m` (`m : ℕ`). -/
theorem clm_ext_monomialDisk {E : Type*} [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E]
    {S T : HolomorphicDisk R →L[ℂ] E} :
    S = T ↔ ∀ m : ℕ, S (monomialDisk R m) = T (monomialDisk R m) := by
  refine ⟨fun h m ↦ congrArg (fun L ↦ L (monomialDisk R m)) h, fun h ↦ ?_⟩
  ext f; rcases lt_or_ge 0 R with hR | hR
  · exact (((hasSum_taylorCoeffDisk_monomialDisk hR f).mapL S).congr_fun fun m ↦ by
      rw [S.map_smul, T.map_smul, h m]).unique ((hasSum_taylorCoeffDisk_monomialDisk hR f).mapL T)
  · have : Subsingleton (HolomorphicDisk R) := HolomorphicDisk.subsingleton_of_nonpos hR
    rw [Subsingleton.elim f 0, map_zero, map_zero]

/-- Continuous linear maps on `HolomorphicDiskZero R` into a `T2Space` module are determined by
their values on `monomialDiskZero R m hm` (`m ≠ 0`). -/
theorem clm_ext_monomialDiskZero {E : Type*} [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E]
    {S T : HolomorphicDiskZero R →L[ℂ] E} :
    S = T ↔ ∀ (m : ℕ) (hm : m ≠ 0),
      S (monomialDiskZero R m hm) = T (monomialDiskZero R m hm) := by
  refine ⟨fun h m hm ↦ congrArg (fun L ↦ L (monomialDiskZero R m hm)) h, fun h ↦ ?_⟩
  ext f; rcases lt_or_ge 0 R with hR | hR
  · refine (((hasSum_taylorCoeffDisk_monomialDiskZero hR f).mapL S).congr_fun fun m ↦ ?_).unique
      ((hasSum_taylorCoeffDisk_monomialDiskZero hR f).mapL T)
    by_cases hm : m = 0 <;> simp [hm, S.map_smul, T.map_smul, h]
  · have : Subsingleton (HolomorphicDiskZero R) := HolomorphicDiskZero.subsingleton_of_nonpos hR
    rw [Subsingleton.elim f 0, map_zero, map_zero]

/-- Extracting the `k`-th Taylor coefficient of `∑' m, c m • monomialDisk R m` recovers `c k`. -/
theorem taylorCoeffDisk_tsum_monomialDisk (hR : 0 < R) {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) (k : ℕ) :
    taylorCoeffDisk hR k (∑' m : ℕ, c m • monomialDisk R m) = c k := by
  refine (((summable_monomialDisk_of_summable_norm_mul_pow hR hc).hasSum.mapL
    (taylorCoeffDiskCLM hR k)).congr_fun fun m ↦ ?_).unique (hasSum_ite_eq k (c k))
  rw [ContinuousLinearMap.map_smul, taylorCoeffDiskCLM_apply, taylorCoeffDisk_monomialDisk hR]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk, Ne.symm hmk]

private theorem hasSum_monomialDiskZero_aux (hR : 0 < R) {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) :
    ∃ g : HolomorphicDiskZero R,
      (g : HolomorphicDisk R) = ∑' m : ℕ, (if m = 0 then (0 : ℂ) else c m) • monomialDisk R m ∧
      HasSum (fun m : ℕ ↦ if hm : m = 0 then (0 : HolomorphicDiskZero R)
        else c m • monomialDiskZero R m hm) g := by
  have hc' : ∀ r : ℝ, 0 < r → r < R →
      Summable (fun m : ℕ ↦ ‖if m = 0 then (0 : ℂ) else c m‖ * r ^ m) := fun r hr₀ hr ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le m))
      (fun m ↦ by by_cases hm : m = 0 <;> simp [hm]) (hc r hr₀ hr)
  let S : HolomorphicDisk R := ∑' m : ℕ, (if m = 0 then (0 : ℂ) else c m) • monomialDisk R m
  have hS0 : S ∈ HolomorphicDiskZero R := by
    rw [mem_holomorphicDiskZero_iff]; intro _; rw [← taylorCoeffDisk_zero hR,
      taylorCoeffDisk_tsum_monomialDisk hR hc' 0]; simp
  refine ⟨⟨S, hS0⟩, rfl, hasSum_holomorphicDiskZero_iff.mpr
    ((summable_monomialDisk_of_summable_norm_mul_pow hR hc').hasSum.congr_fun fun m ↦ ?_)⟩
  by_cases hm : m = 0 <;> simp [hm]

/-- **Power-series synthesis in `HolomorphicDiskZero R`** (`0 < R`). -/
theorem summable_monomialDiskZero_of_summable_norm_mul_pow (hR : 0 < R) {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) :
    Summable (fun m : ℕ ↦ if hm : m = 0 then (0 : HolomorphicDiskZero R)
      else c m • monomialDiskZero R m hm) :=
  let ⟨g, _, hg⟩ := hasSum_monomialDiskZero_aux hR hc; ⟨g, hg⟩

/-- Positive-degree Taylor coefficients of a synthesized series in `HolomorphicDiskZero R`. -/
theorem taylorCoeffDisk_tsum_monomialDiskZero (hR : 0 < R) {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m)) {k : ℕ} (hk : k ≠ 0) :
    taylorCoeffDisk hR k (∑' m : ℕ, if hm : m = 0 then (0 : HolomorphicDiskZero R)
      else c m • monomialDiskZero R m hm).1 = c k := by
  obtain ⟨g, hgeq, hg⟩ := hasSum_monomialDiskZero_aux hR hc
  have hc' : ∀ r : ℝ, 0 < r → r < R →
      Summable (fun m : ℕ ↦ ‖if m = 0 then (0 : ℂ) else c m‖ * r ^ m) := fun r hr₀ hr ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le m))
      (fun m ↦ by by_cases hm : m = 0 <;> simp [hm]) (hc r hr₀ hr)
  rw [hg.tsum_eq, hgeq, taylorCoeffDisk_tsum_monomialDisk hR hc' k]; simp [hk]

/-- If `limsup ‖b m‖₊^(1/m) ≤ 1`, multiplying Taylor coefficients of `f : HolomorphicDisk R` by
`b m` preserves normal summability on every subdisk `0 < r < R`. -/
theorem summable_norm_mul_taylorCoeffDisk_mul_pow_of_limsup_le_one (hR : 0 < R) {b : ℕ → ℂ}
    (hb : limsup (fun m : ℕ ↦ (‖b m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) atTop ≤ 1)
    (f : HolomorphicDisk R) {r : ℝ} (hr₀ : 0 < r) (hr : r < R) :
    Summable (fun m : ℕ ↦ ‖b m * taylorCoeffDisk hR m f‖ * r ^ m) := by
  set r₁ := (r + R) / 2 with hr₁_def
  have hr₁₀ : 0 < r₁ := by linarith
  have hrr₁ : r < r₁ := by linarith
  have hr₁ : r₁ < R := by linarith
  set q : ℝ := r₁ / r; have hq1 : 1 < q := (one_lt_div hr₀).mpr hrr₁
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hlt : limsup (fun m : ℕ ↦ (‖b m‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) atTop < ENNReal.ofReal q :=
    hb.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
  have hmaj := summable_norm_taylorCoeffDisk_mul_pow hR hr₁₀ hr₁ f
  rw [← summable_nat_add_iff (N + 1)] at hmaj ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le _))
    (fun k ↦ ?_) hmaj
  set m := k + (N + 1)
  have hbm_le : ‖b m‖ ≤ q ^ m := (nnnorm_rpow_one_div_le_iff hq0 (by omega)).mp (hN m (by omega)).le
  have hqr : q ^ m * r ^ m = r₁ ^ m := by rw [← mul_pow, div_mul_cancel₀ _ hr₀.ne']
  rw [norm_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hbm_le
    (mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le m))).trans_eq (by rw [mul_left_comm, hqr])

private theorem sub_ne_zero_of_mem_ball (hR : 0 < R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    (R : ℂ) - z ≠ 0 := fun h0 ↦ lt_irrefl R <| by
  have hlt := mem_ball_zero_iff.mp hz
  rwa [(sub_eq_zero.mp h0).symm, norm_real, Real.norm_of_nonneg hR.le] at hlt

/-- Explicit geometric test function $f(z) = z / (R - z) = \sum_{m \ge 1} R^{-m} z^m$ in
`HolomorphicDiskZero R` for `0 < R`. -/
noncomputable def testGeomDiskZero (hR : 0 < R) : HolomorphicDiskZero R :=
  ⟨HolomorphicDisk.mkOfDifferentiableOn (fun z : ℂ ↦ z / ((R : ℂ) - z))
      (differentiableOn_id.div (differentiableOn_const (R : ℂ) |>.sub differentiableOn_id)
        fun _ hz ↦ sub_ne_zero_of_mem_ball hR hz),
    by rw [mem_holomorphicDiskZero_iff]; intro _; simp [HolomorphicDisk.mkOfDifferentiableOn_apply]⟩
@[simp, grind =] theorem testGeomDiskZero_apply (hR : 0 < R) (z : ball (0 : ℂ) R) :
    (testGeomDiskZero hR).1.1 z = z.1 / ((R : ℂ) - z.1) := by rfl
private theorem summable_testGeom_coeff {r : ℝ} (hR : 0 < R) (hr₀ : 0 < r) (hr : r < R) :
    Summable (fun m : ℕ ↦ ‖(R : ℂ)⁻¹ ^ m‖ * r ^ m) :=
  (summable_geometric_of_lt_one (div_nonneg hr₀.le hR.le) ((div_lt_one hR).mpr hr)).congr fun m ↦ by
    rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hR.le, ← mul_pow, inv_mul_eq_div]

/-- Series expansion of `testGeomDiskZero hR` in `HolomorphicDiskZero R`. -/
theorem hasSum_testGeomDiskZero (hR : 0 < R) :
    HasSum (fun m : ℕ ↦ if hm : m = 0 then (0 : HolomorphicDiskZero R)
      else ((R : ℂ)⁻¹ ^ m) • monomialDiskZero R m hm) (testGeomDiskZero hR) := by
  have hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun m : ℕ ↦ ‖(R : ℂ)⁻¹ ^ m‖ * r ^ m) :=
    fun _ ↦ summable_testGeom_coeff hR
  have hsum := (summable_monomialDiskZero_of_summable_norm_mul_pow hR hc).hasSum
  have heq : (∑' m : ℕ, if hm : m = 0 then (0 : HolomorphicDiskZero R)
      else ((R : ℂ)⁻¹ ^ m) • monomialDiskZero R m hm) = testGeomDiskZero hR := by
    ext z; have hev := (hsum.mapL (HolomorphicDiskZero R).subtypeL).mapL (HolomorphicDisk.evalCLM z)
    have hznorm : ‖z.1 / (R : ℂ)‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hR.le]
      exact (div_lt_one hR).mpr (mem_ball_zero_iff.mp z.2)
    have hgeom := (hasSum_geometric_of_norm_lt_one hznorm).mul_left (z.1 / (R : ℂ))
    have hval : z.1 / (R : ℂ) * (1 - z.1 / (R : ℂ))⁻¹ = z.1 / ((R : ℂ) - z.1) := by
      field_simp [ofReal_ne_zero.mpr hR.ne', sub_ne_zero_of_mem_ball hR z.2]
    rw [hval] at hgeom
    have hnat : HasSum (fun m : ℕ ↦ (HolomorphicDisk.evalCLM z) ((HolomorphicDiskZero R).subtypeL
        (if hm : m = 0 then (0 : HolomorphicDiskZero R)
          else ((R : ℂ)⁻¹ ^ m) • monomialDiskZero R m hm))) (z.1 / ((R : ℂ) - z.1)) := by
      rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, dite_true, map_zero, sub_zero]
      refine hgeom.congr_fun fun k ↦ ?_; simp only [Nat.succ_ne_zero k, dite_false]
      change (R : ℂ)⁻¹ ^ (k + 1) * z.1 ^ (k + 1) = z.1 / (R : ℂ) * (z.1 / (R : ℂ)) ^ k
      rw [div_eq_mul_inv, mul_pow, pow_succ', pow_succ']; ring
    simpa [testGeomDiskZero_apply] using hev.unique hnat
  rwa [heq] at hsum

/-- Positive-degree Taylor coefficients of `testGeomDiskZero hR` equal `(R : ℂ)⁻¹ ^ m`. -/
@[simp, grind =] theorem taylorCoeffDisk_testGeomDiskZero (hR : 0 < R) {m : ℕ} (hm : m ≠ 0) :
    taylorCoeffDisk hR m (testGeomDiskZero hR).1 = (R : ℂ)⁻¹ ^ m := by
  have hc : ∀ r : ℝ, 0 < r → r < R → Summable (fun k : ℕ ↦ ‖(R : ℂ)⁻¹ ^ k‖ * r ^ k) :=
    fun _ ↦ summable_testGeom_coeff hR
  rw [← (summable_monomialDiskZero_of_summable_norm_mul_pow hR hc).hasSum.unique
    (hasSum_testGeomDiskZero hR)]
  exact taylorCoeffDisk_tsum_monomialDiskZero hR hc hm
end PosRadius
end TaylorSeriesAndMonomials

/-! ### 3. Root-of-Unity Rotation $S(n)$, Spectral Projections $P_j(n)$, and Concrete Operators -/

section Operators
/-- Canonical complex `n`-th root of unity $\varepsilon_n = \exp(2\pi i / n)$ (`1` at `n = 0`). -/
noncomputable def primRootExp (n : ℕ) : ℂ := exp (2 * Real.pi * I / n)
theorem primRootExp_def (n : ℕ) : primRootExp n = exp (2 * Real.pi * I / n) := by rfl
/-- For `n ≠ 0`, `primRootExp n` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_primRootExp {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (primRootExp n) n :=
  isPrimitiveRoot_exp n hn
/-- Every `primRootExp n` lies on the unit circle `‖primRootExp n‖ = 1`. -/
@[simp, grind =] theorem norm_primRootExp (n : ℕ) : ‖primRootExp n‖ = 1 := by
  have heq : 2 * (Real.pi : ℂ) * I / (n : ℂ) = (((2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [primRootExp_def, heq]; exact norm_exp_ofReal_mul_I _
private theorem primRootExp_ne_zero (n : ℕ) : primRootExp n ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_primRootExp]; exact one_ne_zero)
/-- Raising `primRootExp n` to the `n`-th power yields `1`. -/
@[simp, grind =] theorem primRootExp_pow_self (n : ℕ) : primRootExp n ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (isPrimitiveRoot_primRootExp hn).pow_eq_one

private theorem sum_range_primRootExp_zpow {r : ℕ} (hr : 0 < r) (l : ℤ) :
    ∑ k ∈ Finset.range r, primRootExp r ^ (-l * (k : ℤ)) = if (r : ℤ) ∣ l then (r : ℂ) else 0 := by
  set ζ : ℂ := primRootExp r ^ (-l)
  have hterm (k : ℕ) : primRootExp r ^ (-l * (k : ℤ)) = ζ ^ k := by rw [zpow_mul, zpow_natCast]
  simp_rw [hterm]; have hprim := isPrimitiveRoot_primRootExp hr.ne'
  by_cases hdvd : (r : ℤ) ∣ l
  · have hζ1 : ζ = 1 := (hprim.zpow_eq_one_iff_dvd (-l)).mpr (dvd_neg.mpr hdvd); simp [hdvd, hζ1]
  · have hζne : ζ ≠ 1 := fun h1 ↦ hdvd (dvd_neg.mp ((hprim.zpow_eq_one_iff_dvd (-l)).mp h1))
    have hζr : ζ ^ r = 1 := by
      rw [← zpow_natCast ζ r, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        primRootExp_pow_self, one_zpow]
    simp [hdvd, geom_sum_eq hζne, hζr]

/-- Character orthogonality sum over `Finset.Icc 1 r` (`0 < r`):
$\sum_{k=1}^{r} \varepsilon_r^{-l k} = r$ if $r \mid l$, and $0$ otherwise. -/
theorem sum_Icc_primRootExp_zpow {r : ℕ} (hr : 0 < r) (l : ℤ) :
    ∑ k ∈ Finset.Icc 1 r, primRootExp r ^ (-l * (k : ℤ)) = if (r : ℤ) ∣ l then (r : ℂ) else 0 := by
  have heq : ∑ k ∈ Finset.Icc 1 r, primRootExp r ^ (-l * (k : ℤ)) =
      primRootExp r ^ (-l) * ∑ j ∈ Finset.range r, primRootExp r ^ (-l * (j : ℤ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm 1 j, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      zpow_add₀ (primRootExp_ne_zero r), mul_comm]
  rw [heq, sum_range_primRootExp_zpow hr l]
  by_cases hdvd : (r : ℤ) ∣ l
  · simp [hdvd, ((isPrimitiveRoot_primRootExp hr.ne').zpow_eq_one_iff_dvd (-l)).mpr
      (dvd_neg.mpr hdvd)]
  · simp [hdvd]

/-- Diagonal rotation operator $S(n) : H_R \to H_R$ sending $f(z) \mapsto f(\varepsilon_n z)$. -/
noncomputable def rotOp (R : ℝ) (n : ℕ) : HolomorphicDisk R →L[ℂ] HolomorphicDisk R :=
  mkDiskCLM (fun f w ↦ diskZeroExtend R f.1 (primRootExp n * w))
    (fun f ↦ (HolomorphicDisk.differentiableOn f).comp
      ((differentiable_const (primRootExp n)).mul differentiable_id).differentiableOn fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_primRootExp, one_mul]; exact mem_ball_zero_iff.mp hw)
    (fun _ _ _ ↦ by rw [Submodule.coe_add, diskZeroExtend_add]; rfl)
    (fun _ _ _ ↦ by rw [Submodule.coe_smul_of_tower, diskZeroExtend_smul]; rfl)
    (fun _ r hr₀ hr ↦ ⟨r, hr₀.le, hr, 1, zero_le_one, fun f z hzr ↦ by
      rw [one_mul]; exact norm_diskZeroExtend_le_cb hr₀.le hr f (by simpa [norm_mul] using hzr)⟩)
@[simp, grind =] theorem rotOp_apply (R : ℝ) (n : ℕ) (f : HolomorphicDisk R) (z : ball (0 : ℂ) R) :
    (rotOp R n f).1 z = f.1 ⟨primRootExp n * z.1, by
      rw [mem_ball_zero_iff, norm_mul, norm_primRootExp, one_mul]
      exact mem_ball_zero_iff.mp z.2⟩ := by
  change diskZeroExtend R f.1 (primRootExp n * z.1) = _
  rw [diskZeroExtend_of_mem f.1 (by
    rw [mem_ball_zero_iff, norm_mul, norm_primRootExp, one_mul]; exact mem_ball_zero_iff.mp z.2)]
/-- Pointwise formula for iterates `(rotOp R n ^ l) f`. -/
theorem rotOp_pow_apply (R : ℝ) (n l : ℕ) (f : HolomorphicDisk R) (z : ball (0 : ℂ) R) :
    ((rotOp R n ^ l) f).1 z = f.1 ⟨primRootExp n ^ l * z.1, by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_primRootExp, one_pow, one_mul]
      exact mem_ball_zero_iff.mp z.2⟩ := by
  induction l generalizing f z with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    congr 1; apply Subtype.ext; simp
  | succ l ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, rotOp_apply]
    congr 1; apply Subtype.ext; ring
/-- Diagonal action of `rotOp R n` on monomials: $S(n) e_k = \varepsilon_n^k e_k$. -/
@[simp, grind =] theorem rotOp_monomialDisk (R : ℝ) (n k : ℕ) :
    rotOp R n (monomialDisk R k) = (primRootExp n ^ k) • monomialDisk R k := by
  ext z; simp [rotOp_apply, mul_pow]
private theorem rotOp_pow_monomialDisk (R : ℝ) (n l k : ℕ) :
    (rotOp R n ^ l) (monomialDisk R k) = (primRootExp n ^ (l * k)) • monomialDisk R k := by
  ext z; simp [rotOp_pow_apply, mul_pow, pow_mul]
/-- Periodicity $S(n)^n = \mathrm{id}_{H_R}$. -/
@[simp, grind =] theorem rotOp_pow_self (R : ℝ) (n : ℕ) : rotOp R n ^ n = 1 := by
  ext f z; rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [rotOp_pow_apply]; congr 1; apply Subtype.ext; simp

/-- Spectral projection $P_j(n) = \frac{1}{n} \sum_{l=0}^{n-1} \varepsilon_n^{-lj} S(n)^l$ on
`HolomorphicDisk R` (`0` at `n = 0`). -/
noncomputable def projOp (R : ℝ) (j n : ℕ) : HolomorphicDisk R →L[ℂ] HolomorphicDisk R :=
  if n = 0 then 0
  else (n : ℂ)⁻¹ • ∑ l ∈ Finset.range n, (primRootExp n ^ (-(l * j : ℤ))) • (rotOp R n ^ l)
theorem projOp_def (R : ℝ) (j n : ℕ) : projOp R j n = if n = 0 then 0
    else (n : ℂ)⁻¹ • ∑ l ∈ Finset.range n,
      (primRootExp n ^ (-(l * j : ℤ))) • (rotOp R n ^ l) := by rfl
/-- At level `0`, `projOp R j 0` vanishes identically. -/
@[simp, grind =] theorem projOp_zero_right (R : ℝ) (j : ℕ) : projOp R j 0 = 0 := by
  rw [projOp_def]; simp only [↓reduceIte]

/-- Action of `projOp R j n` on monomials (`0 < n`): selects exponents `m ≡ j [MOD n]`. -/
@[simp, grind =] theorem projOp_monomialDisk {R : ℝ} {n : ℕ} (hn : 0 < n) (j m : ℕ) :
    projOp R j n (monomialDisk R m) = if m ≡ j [MOD n] then monomialDisk R m else 0 := by
  rw [projOp_def]; simp only [hn.ne', ↓reduceIte, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  have hterm (l : ℕ) : (primRootExp n ^ (-(l * j : ℤ))) • (rotOp R n ^ l) (monomialDisk R m) =
      (primRootExp n ^ (-((j : ℤ) - m) * (l : ℤ))) • monomialDisk R m := by
    rw [rotOp_pow_monomialDisk, smul_smul, ← zpow_natCast, ← zpow_add₀ (primRootExp_ne_zero n)]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.sum_smul, smul_smul,
    sum_range_primRootExp_zpow hn ((j : ℤ) - m)]
  have hdvd : ((n : ℤ) ∣ (j : ℤ) - m) ↔ m ≡ j [MOD n] :=
    Int.modEq_iff_dvd.symm.trans Int.natCast_modEq_iff
  by_cases hmj : m ≡ j [MOD n]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [hdvd.mpr hmj, hmj, ↓reduceIte, inv_mul_cancel₀ hn0, one_smul]
  · simp only [mt hdvd.mp hmj, hmj, ↓reduceIte, mul_zero, zero_smul]

private theorem projOp_congr_mod {R : ℝ} {i j n : ℕ} (h : i ≡ j [MOD n]) :
    projOp R i n = projOp R j n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [clm_ext_monomialDisk]; intro m
    have heq : (m ≡ i [MOD n]) ↔ (m ≡ j [MOD n]) := ⟨fun hm ↦ hm.trans h, fun hm ↦ hm.trans h.symm⟩
    simp [projOp_monomialDisk (Nat.pos_of_ne_zero hn), heq]
/-- Periodicity $P_{j+n}(n) = P_j(n)$. -/
@[simp, grind =] theorem projOp_add_self (R : ℝ) (j n : ℕ) : projOp R (j + n) n = projOp R j n :=
  projOp_congr_mod (by simp [Nat.ModEq])

/-- Resolution of the identity $\sum_{j=0}^{n-1} P_j(n) = \mathrm{id}_{H_R}$ for `0 < n`. -/
theorem sum_range_projOp {R : ℝ} {n : ℕ} (hn : 0 < n) : ∑ j ∈ Finset.range n, projOp R j n = 1 := by
  rw [clm_ext_monomialDisk]; intro m
  rw [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]
  have hcongr : ∑ j ∈ Finset.range n, projOp R j n (monomialDisk R m) =
      ∑ j ∈ Finset.range n, if j = m % n then monomialDisk R m else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hmod : (m ≡ j [MOD n]) ↔ j = m % n := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), eq_comm]
      simp [projOp_monomialDisk hn, hmod]
  rw [hcongr, Finset.sum_ite_eq']; simp [Nat.mod_lt m hn]

/-- Resolution of the identity $\sum_{j=1}^{n} P_j(n) = \mathrm{id}_{H_R}$ for `0 < n`. -/
theorem sum_Icc_projOp {R : ℝ} {n : ℕ} (hn : 0 < n) : ∑ j ∈ Finset.Icc 1 n, projOp R j n = 1 := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hself : projOp R n n = projOp R 0 n := by simpa using projOp_add_self R 0 n
  rw [hIcc, Finset.sum_insert (by simp), hself, ← sum_range_projOp hn, hrange,
    Finset.sum_insert (by simp)]

/-- Mutual orthogonality and idempotence $P_i(n) P_j(n) = \delta_{i \equiv j \pmod n} P_j(n)$
for `0 < n`. -/
theorem projOp_mul_projOp {R : ℝ} {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    projOp R i n * projOp R j n = if i ≡ j [MOD n] then projOp R j n else 0 := by
  rw [clm_ext_monomialDisk]; intro m
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, projOp_monomialDisk hn j m]
  by_cases hmj : m ≡ j [MOD n]
  · have heq : (m ≡ i [MOD n]) ↔ (i ≡ j [MOD n]) :=
      ⟨fun hmi ↦ hmi.symm.trans hmj, fun hij ↦ hmj.trans hij.symm⟩
    by_cases hij : i ≡ j [MOD n] <;> simp [hmj, hij, heq, projOp_monomialDisk hn]
  · by_cases hij : i ≡ j [MOD n] <;> simp [hmj, hij, projOp_monomialDisk hn]

/-- Arithmetic-progression refinement $P_j(n) = \sum_{k=1}^{r} P_{j + kn}(nr)$ (`0 < n`, `0 < r`).
-/
theorem projOp_eq_sum_Icc_mul {R : ℝ} {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (j : ℕ) :
    projOp R j n = ∑ k ∈ Finset.Icc 1 r, projOp R (j + k * n) (n * r) := by
  have hnr : 0 < n * r := Nat.mul_pos hn hr
  rw [clm_ext_monomialDisk]; intro m
  rw [projOp_monomialDisk hn, FunLike.coe_sum, Finset.sum_apply]
  by_cases hmj : m ≡ j [MOD n]
  · simp only [hmj, ↓reduceIte]
    obtain ⟨d, hd⟩ : (n : ℤ) ∣ (m : ℤ) - (j : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmj.symm)
    have hrZ : (0 : ℤ) < r := Nat.cast_pos.mpr hr
    set u : ℕ := (d % (r : ℤ)).toNat
    have hu_cast : (u : ℤ) = d % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d hrZ.ne')
    have hu_lt : u < r := Nat.cast_lt.mp (hu_cast ▸ Int.emod_lt_of_pos d hrZ)
    let k₀ : ℕ := if u = 0 then r else u
    have hk₀_mem : k₀ ∈ Finset.Icc 1 r := by
      rw [Finset.mem_Icc]; by_cases hu0 : u = 0 <;> simp only [k₀, hu0, ↓reduceIte] <;> omega
    have hk₀_iff : ∀ k ∈ Finset.Icc 1 r, (m ≡ j + k * n [MOD n * r]) ↔ k = k₀ := by
      intro k hk; rw [Finset.mem_Icc] at hk; rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      have hsub : ((j + k * n : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) * ((k : ℤ) - d) := by
        push_cast; linarith
      rw [hsub, Nat.cast_mul, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hn.ne'),
        ← Int.modEq_iff_dvd]
      change d % (r : ℤ) = (k : ℤ) % (r : ℤ) ↔ k = k₀
      have hk_mod : (k : ℤ) % (r : ℤ) = if k = r then 0 else (k : ℤ) := by
        by_cases hkr : k = r
        · simp [hkr]
        · simp only [hkr, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hk_mod, ← hu_cast]
      by_cases hu0 : u = 0 <;> by_cases hkr : k = r <;> simp [k₀, hu0, hkr] <;> omega
    have hcongr : ∑ k ∈ Finset.Icc 1 r, projOp R (j + k * n) (n * r) (monomialDisk R m) =
        ∑ k ∈ Finset.Icc 1 r, if k = k₀ then monomialDisk R m else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by simp [projOp_monomialDisk hnr, hk₀_iff k hk]
    rw [hcongr, Finset.sum_ite_eq']; simp [hk₀_mem]
  · simp only [hmj, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ (m ≡ j + k * n [MOD n * r]) := fun hmjk ↦
      hmj ((hmjk.of_mul_right r).trans (by simp [Nat.ModEq]))
    simp [projOp_monomialDisk hnr, hnot]

private theorem projOp_mapsTo_holomorphicDiskZero (R : ℝ) (j n : ℕ)
    (f : HolomorphicDiskZero R) : projOp R j n f.1 ∈ HolomorphicDiskZero R := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [projOp_def]
    simp only [hn, ↓reduceIte, smul_apply, FunLike.coe_sum, Finset.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_)
    rw [mem_holomorphicDiskZero_iff]; intro hR; rw [rotOp_pow_apply]; convert f.2 hR using 2; simp

/-- Restriction of $P_0(n)$ to a continuous linear operator on `HolomorphicDiskZero R` ($H_0$). -/
noncomputable def projOpZero (R : ℝ) (n : ℕ) :
    HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R :=
  ((projOp R 0 n).comp (HolomorphicDiskZero R).subtypeL).codRestrict (HolomorphicDiskZero R)
    (projOp_mapsTo_holomorphicDiskZero R 0 n)
@[simp, grind =] theorem coe_projOpZero_apply (R : ℝ) (n : ℕ) (f : HolomorphicDiskZero R) :
    (projOpZero R n f : HolomorphicDisk R) = projOp R 0 n f.1 := by rfl
/-- Action of `projOpZero R n` on positive-degree monomials (`0 < n`, `m ≠ 0`). -/
@[simp, grind =] theorem projOpZero_monomialDiskZero {R : ℝ} {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) :
    projOpZero R n (monomialDiskZero R m hm) = if n ∣ m then monomialDiskZero R m hm else 0 := by
  apply Subtype.ext; rw [coe_projOpZero_apply, coe_monomialDiskZero, projOp_monomialDisk hn]
  simp only [Nat.modEq_zero_iff_dvd]; by_cases hd : n ∣ m <;> simp [hd]

/-- **Compact seminorm tail bound for `projOpZero R n`** (`0 < r < r₂ < R`). -/
theorem compactSeminorm_closedBall_projOpZero_le {R r r₂ : ℝ} (hr₀ : 0 < r) (hr₁₂ : r < r₂)
    (hr₂ : r₂ < R) (n : ℕ) (f : HolomorphicDiskZero R) :
    HolomorphicDisk.compactSeminorm
        (HolomorphicDisk.closedBallCompacts hr₀.le (hr₁₂.trans hr₂)) (projOpZero R n f).1 ≤
      HolomorphicDisk.compactSeminorm
        (HolomorphicDisk.closedBallCompacts (hr₀.trans hr₁₂).le hr₂) f.1 *
        ((r / r₂) ^ n / (1 - r / r₂)) := by
  have hr₂₀ : 0 < r₂ := hr₀.trans hr₁₂; have hR : 0 < R := hr₂₀.trans hr₂
  have hq₀ : 0 ≤ r / r₂ := div_nonneg hr₀.le hr₂₀.le
  have hq₁ : r / r₂ < 1 := (div_lt_one hr₂₀).mpr hr₁₂
  let K_r := HolomorphicDisk.closedBallCompacts hr₀.le (hr₁₂.trans hr₂)
  set C := HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) f.1
  have hC₀ : 0 ≤ C := apply_nonneg _ _
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [coe_projOpZero_apply, projOp_zero_right, zero_apply, map_zero]
    exact mul_nonneg hC₀ (div_nonneg (by positivity) (sub_nonneg.mpr hq₁.le))
  · have hn := Nat.pos_of_ne_zero hn0
    have hsum := (hasSum_taylorCoeffDisk_monomialDisk hR f.1).mapL (projOp R 0 n)
    let a : ℕ → ℝ := fun m ↦ if n ≤ m then C * (r / r₂) ^ m else 0
    have ha_sum : HasSum a (C * ((r / r₂) ^ n / (1 - r / r₂))) := by
      rw [← hasSum_nat_add_iff' n]
      have hinit : ∑ i ∈ Finset.range n, a i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [a, not_le.mpr (Finset.mem_range.mp hi)]
      rw [hinit, sub_zero]
      have hgeom := (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left (C * (r / r₂) ^ n)
      rw [mul_assoc, ← div_eq_mul_inv] at hgeom
      exact hgeom.congr_fun fun k ↦ by
        simp only [a, Nat.le_add_left n k, ↓reduceIte]; rw [Nat.add_comm k n, pow_add, mul_assoc]
    refine (compactSeminorm_le_tsum_of_hasSum K_r hsum ha_sum.summable fun m ↦ ?_).trans
      ha_sum.tsum_eq.le
    rw [ContinuousLinearMap.map_smul, projOp_monomialDisk hn 0 m]
    simp only [Nat.modEq_zero_iff_dvd]
    by_cases hnm : n ≤ m
    · simp only [a, hnm, ↓reduceIte]; by_cases hdvd : n ∣ m
      · simp only [hdvd, ↓reduceIte, map_smul_eq_mul]
        have h1 := norm_taylorCoeffDisk_mul_pow_le hR hr₂₀ hr₂ m f.1
        have h2 := compactSeminorm_closedBall_monomialDisk_le hr₀.le (hr₁₂.trans hr₂) m
        have h3 : r ^ m = r₂ ^ m * (r / r₂) ^ m := by rw [← mul_pow, mul_div_cancel₀ _ hr₂₀.ne']
        nlinarith [norm_nonneg (taylorCoeffDisk hR m f.1), pow_nonneg hq₀ m]
      · simp only [hdvd, ↓reduceIte, smul_zero, map_zero]; positivity
    · simp only [a, hnm, ↓reduceIte]; rcases eq_or_ne m 0 with rfl | hm0
      · simp only [taylorCoeffDisk_zero hR, f.2 hR, zero_smul, map_zero]; rfl
      · have hndvd := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (not_le.mp hnm)
        simp only [hndvd, ↓reduceIte, smul_zero, map_zero]
        exact le_rfl

/-- **Euler differential operator** $\theta : H_0 \to H_0$ given by $(\theta f)(z) = z f'(z)$. -/
noncomputable def eulerOp (R : ℝ) : HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R :=
  ((mkDiskCLM (fun f w ↦ w * deriv (diskZeroExtend R f.1) w)
      (fun f ↦ differentiableOn_id.mul (HolomorphicDisk.analyticOnNhd f).deriv.differentiableOn)
      (fun f g z ↦ by
        have hf := (HolomorphicDisk.differentiableOn f).differentiableAt (isOpen_ball.mem_nhds z.2)
        have hg := (HolomorphicDisk.differentiableOn g).differentiableAt (isOpen_ball.mem_nhds z.2)
        change z.1 * deriv (diskZeroExtend R (f.1 + g.1)) z.1 = _
        rw [diskZeroExtend_add, deriv_add hf hg, mul_add])
      (fun c f z ↦ by
        change z.1 * deriv (diskZeroExtend R (c • f.1)) z.1 = _
        rw [diskZeroExtend_smul, deriv_const_smul_field, smul_eq_mul, mul_left_comm])
      (fun _ r hr₀ hr ↦ by
        set δ := (R - r) / 2 with hδ_def; have hδ : 0 < δ := by linarith
        set r₂ := (r + R) / 2 with hr₂_def; have hr₂₀ : 0 < r₂ := by linarith
        have hr₂ : r₂ < R := by linarith
        refine ⟨r₂, hr₂₀.le, hr₂, r / δ, div_nonneg hr₀.le hδ.le, fun f z hzr ↦ ?_⟩
        have htri (w : ℂ) : ‖w‖ ≤ ‖w - z.1‖ + ‖z.1‖ := by
          simpa only [sub_add_cancel] using norm_add_le (w - z.1) z.1
        have hsub : closedBall z.1 δ ⊆ ball (0 : ℂ) R := fun w hw ↦ by
          rw [mem_ball_zero_iff]; linarith [mem_closedBall_iff_norm.mp hw, htri w]
        have hd := (HolomorphicDisk.differentiableOn f).diffContOnCl_ball hsub
        have hsp : ∀ w ∈ sphere z.1 δ, ‖diskZeroExtend R f.1 w‖ ≤
            HolomorphicDisk.compactSeminorm (HolomorphicDisk.closedBallCompacts hr₂₀.le hr₂) f :=
          fun w hw ↦ norm_diskZeroExtend_le_cb hr₂₀.le hr₂ f
            (by linarith [mem_sphere_iff_norm.mp hw, htri w])
        rw [norm_mul]
        exact (mul_le_mul hzr (norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsp)
          (norm_nonneg _) hr₀.le).trans_eq (by ring))).comp
    (HolomorphicDiskZero R).subtypeL).codRestrict (HolomorphicDiskZero R)
    (fun _ _ ↦ by change (0 : ℂ) * _ = 0; exact zero_mul _)
@[simp, grind =] theorem eulerOp_apply (R : ℝ) (f : HolomorphicDiskZero R) (z : ball (0 : ℂ) R) :
    (eulerOp R f).1.1 z = z.1 * deriv (diskZeroExtend R f.1.1) z.1 := by rfl
/-- Diagonal action of `eulerOp R` on monomials: $\theta(z^m) = m z^m$ for `m ≠ 0`. -/
@[simp, grind =] theorem eulerOp_monomialDiskZero (R : ℝ) (m : ℕ) (hm : m ≠ 0) :
    eulerOp R (monomialDiskZero R m hm) = (m : ℂ) • monomialDiskZero R m hm := by
  ext z; rw [eulerOp_apply]
  have heq : diskZeroExtend R (monomialDisk R m).1 =ᶠ[𝓝 z.1] (fun w : ℂ ↦ w ^ m) := by
    filter_upwards [isOpen_ball.mem_nhds z.2] with w hw
      using diskZeroExtend_monomialDisk_of_mem m hw
  rw [coe_monomialDiskZero, heq.deriv_eq, deriv_pow_field]
  simp only [Submodule.coe_smul_of_tower, ContinuousMap.smul_apply, monomialDiskZero_apply,
    smul_eq_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; simp only [Nat.add_one_sub_one, pow_succ]
  ring

private theorem differentiableOn_radial_integral {R : ℝ} (f : HolomorphicDisk R) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z * diskZeroExtend R f.1 ((t : ℂ) * z))
      (ball (0 : ℂ) R) := fun z hz ↦ by
  have hzlt : ‖z‖ < R := mem_ball_zero_iff.mp hz
  set r : ℝ := (‖z‖ + R) / 2 with hr_def
  have hr₀ : 0 < r := by linarith [norm_nonneg z]
  have hrR : r < R := by linarith
  let r_nn : ℝ≥0 := ⟨r, hr₀.le⟩; have hr₀_nn : 0 < r_nn := hr₀
  have hzr : z ∈ eball (0 : ℂ) (r_nn : ℝ≥0∞) := by
    rw [eball_coe, mem_ball_zero_iff]; change ‖z‖ < r; linarith
  have hsub_cb : closedBall (0 : ℂ) (r_nn : ℝ) ⊆ ball (0 : ℂ) R := closedBall_subset_ball hrR
  have hp := ((HolomorphicDisk.differentiableOn f).mono hsub_cb).hasFPowerSeriesOnBall hr₀_nn
  set L : ℝ → ℂ →L[ℂ] ℂ := fun t ↦ (t : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hL1 : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 := .of_forall fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht; refine (L t).opNorm_le_bound zero_le_one fun w ↦ ?_
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_real,
      Real.norm_of_nonneg ht.1.le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg w) ht.2
  have han : AnalyticAt ℂ
      (fun w : ℂ ↦ w * ∫ t in (0 : ℝ)..1, diskZeroExtend R f.1 ((t : ℂ) * w)) z :=
    analyticAt_id.mul (by
      simpa only [L, zero_add, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        using (hp.intervalIntegral_comp (by fun_prop) hL1).analyticOnNhd z hzr)
  refine (han.congr (.of_forall fun w ↦ ?_)).differentiableAt.differentiableWithinAt
  exact (integral_const_mul w _).symm

/-- **Radial integration operator** $I : H_R \to H_0$ given by $(If)(z) = \int_0^1 z f(tz)\,dt$. -/
noncomputable def integralOp (R : ℝ) : HolomorphicDisk R →L[ℂ] HolomorphicDiskZero R :=
  (mkDiskCLM (fun f z ↦ ∫ t in (0 : ℝ)..1, z * diskZeroExtend R f.1 ((t : ℂ) * z))
    differentiableOn_radial_integral
    (fun f g z ↦ by
      have hcont (h : HolomorphicDisk R) :
          ContinuousOn (fun t : ℝ ↦ z.1 * diskZeroExtend R h.1 ((t : ℂ) * z.1)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        refine continuousOn_const.mul ((HolomorphicDisk.differentiableOn h).continuousOn.comp
          (continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ ?_)
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp z.2)
      change ∫ t in (0 : ℝ)..1, z.1 * diskZeroExtend R (f.1 + g.1) ((t : ℂ) * z.1) = _
      simp_rw [diskZeroExtend_add, Pi.add_apply, mul_add]
      exact integral_add (hcont f).intervalIntegrable (hcont g).intervalIntegrable)
    (fun c f z ↦ by
      change ∫ t in (0 : ℝ)..1, z.1 * diskZeroExtend R (c • f.1) ((t : ℂ) * z.1) = _
      have heq : (fun t : ℝ ↦ z.1 * diskZeroExtend R (c • f.1) ((t : ℂ) * z.1)) =
          fun t : ℝ ↦ c * (z.1 * diskZeroExtend R f.1 ((t : ℂ) * z.1)) := by
        ext t; rw [diskZeroExtend_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      rw [heq, integral_const_mul])
    (fun _ r hr₀ hr ↦ ⟨r, hr₀.le, hr, r, hr₀.le, fun f z hzr ↦ by
      have hint := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t : ℝ ↦ z.1 * diskZeroExtend R f.1 ((t : ℂ) * z.1))
        (C := r * HolomorphicDisk.compactSeminorm
          (HolomorphicDisk.closedBallCompacts hr₀.le hr) f) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht; rw [norm_mul]
          exact mul_le_mul hzr (norm_diskZeroExtend_le_cb hr₀.le hr f (by
            rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
            exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzr)) (norm_nonneg _) hr₀.le
      simpa only [sub_zero, abs_one, mul_one] using hint⟩)).codRestrict (HolomorphicDiskZero R)
    (fun _ _ ↦ by change ∫ t in (0 : ℝ)..1, (0 : ℂ) * _ = 0; simp)
@[simp, grind =] theorem integralOp_apply (R : ℝ) (f : HolomorphicDisk R) (z : ball (0 : ℂ) R) :
    (integralOp R f).1.1 z = ∫ t in (0 : ℝ)..1, z.1 * diskZeroExtend R f.1 ((t : ℂ) * z.1) := by rfl
/-- Action of `integralOp R` on monomials: $I(z^k) = \frac{1}{k+1} z^{k+1}$. -/
@[simp, grind =] theorem integralOp_monomialDisk (R : ℝ) (k : ℕ) :
    integralOp R (monomialDisk R k) =
      ((k + 1 : ℂ)⁻¹) • monomialDiskZero R (k + 1) (Nat.succ_ne_zero k) := by
  ext z; rw [integralOp_apply]
  have hcongr : ∫ t in (0 : ℝ)..1, z.1 * diskZeroExtend R (monomialDisk R k).1 ((t : ℂ) * z.1) =
      ∫ t in (0 : ℝ)..1, (t ^ k : ℝ) • z.1 ^ (k + 1) := by
    refine integral_congr fun t ht ↦ ?_; rw [uIcc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z.1 ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp z.2)
    rw [diskZeroExtend_monomialDisk_of_mem k htz, mul_pow, real_smul, ofReal_pow, pow_succ',
      mul_left_comm]
  rw [hcongr, intervalIntegral.integral_smul_const, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_div, Submodule.coe_smul_of_tower,
    ContinuousMap.smul_apply, monomialDiskZero_apply, real_smul, ofReal_inv, ofReal_add,
    ofReal_natCast, ofReal_one, smul_eq_mul]

/-- **Forward shift operator** $U : H_R \to H_0$ given by $(Uf)(z) = z f(z)$. -/
noncomputable def shiftOp (R : ℝ) : HolomorphicDisk R →L[ℂ] HolomorphicDiskZero R :=
  (mkDiskCLM (fun f w ↦ w * diskZeroExtend R f.1 w)
    (fun f ↦ differentiableOn_id.mul (HolomorphicDisk.differentiableOn f))
    (fun _ _ _ ↦ by rw [Submodule.coe_add, diskZeroExtend_add, Pi.add_apply, mul_add])
    (fun _ _ _ ↦ by
      rw [Submodule.coe_smul_of_tower, diskZeroExtend_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm])
    (fun _ r hr₀ hr ↦ ⟨r, hr₀.le, hr, r, hr₀.le, fun f z hzr ↦ by
      rw [norm_mul]; exact mul_le_mul hzr (norm_diskZeroExtend_le_cb hr₀.le hr f hzr)
        (norm_nonneg _) hr₀.le⟩)).codRestrict
    (HolomorphicDiskZero R) (fun _ _ ↦ by change (0 : ℂ) * _ = 0; exact zero_mul _)
@[simp, grind =] theorem shiftOp_apply (R : ℝ) (f : HolomorphicDisk R) (z : ball (0 : ℂ) R) :
    (shiftOp R f).1.1 z = z.1 * f.1 z := by
  change z.1 * diskZeroExtend R f.1 z.1 = _
  rw [diskZeroExtend_of_mem f.1 z.2]
/-- Action of `shiftOp R` on monomials: $U(z^k) = z^{k+1}$. -/
@[simp, grind =] theorem shiftOp_monomialDisk (R : ℝ) (k : ℕ) :
    shiftOp R (monomialDisk R k) = monomialDiskZero R (k + 1) (Nat.succ_ne_zero k) := by
  ext z; simp [shiftOp_apply, pow_succ']

/-- **Backward shift (divided-difference) operator** $U^* : H_R \to H_R$ for `0 < R`, given by
$(U^* f)(z) = \mathrm{dslope}(f, 0)(z)$. -/
noncomputable def backwardShiftOp {R : ℝ} (hR : 0 < R) :
    HolomorphicDisk R →L[ℂ] HolomorphicDisk R :=
  mkDiskCLM (fun f ↦ dslope (diskZeroExtend R f.1) 0)
    (fun f ↦ (differentiableOn_dslope (ball_mem_nhds 0 hR)).mpr
      (HolomorphicDisk.differentiableOn f))
    (fun f g z ↦ by
      rcases eq_or_ne z.1 0 with hz0 | hz0
      · have hf := (HolomorphicDisk.differentiableOn f).differentiableAt (ball_mem_nhds 0 hR)
        have hg := (HolomorphicDisk.differentiableOn g).differentiableAt (ball_mem_nhds 0 hR)
        change dslope (diskZeroExtend R (f.1 + g.1)) 0 z.1 = _
        rw [hz0, dslope_same, dslope_same, dslope_same, diskZeroExtend_add, deriv_add hf hg]
      · change dslope (diskZeroExtend R (f.1 + g.1)) 0 z.1 = _
        rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, dslope_of_ne _ hz0, diskZeroExtend_add,
          slope_def_field, slope_def_field, slope_def_field]; simp only [Pi.add_apply]; ring)
    (fun c f z ↦ by
      rcases eq_or_ne z.1 0 with hz0 | hz0
      · change dslope (diskZeroExtend R (c • f.1)) 0 z.1 = _
        rw [hz0, dslope_same, dslope_same, diskZeroExtend_smul, deriv_const_smul_field, smul_eq_mul]
      · change dslope (diskZeroExtend R (c • f.1)) 0 z.1 = _
        rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, diskZeroExtend_smul,
          slope_def_field, slope_def_field]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ r hr₀ hr ↦ ⟨r, hr₀.le, hr, 2 / r, div_nonneg zero_le_two hr₀.le, fun f z hzr ↦ by
      have hzc : z.1 ∈ closure (ball (0 : ℂ) r) := by
        rw [closure_ball 0 hr₀.ne']; exact mem_closedBall_zero_iff.mpr hzr
      have hd := ((differentiableOn_dslope (ball_mem_nhds 0 hR)).mpr
        (HolomorphicDisk.differentiableOn f)).diffContOnCl_ball (closedBall_subset_ball hr)
      refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw ↦ ?_) hzc
      rw [frontier_ball 0 hr₀.ne'] at hw; have hwnorm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hwne : w ≠ 0 := norm_ne_zero_iff.mp (hwnorm.symm ▸ hr₀.ne')
      rw [dslope_of_ne _ hwne, slope_def_field, sub_zero, norm_div, hwnorm]
      have hw1 := norm_diskZeroExtend_le_cb hr₀.le hr f hwnorm.le
      have hw0 := norm_diskZeroExtend_le_cb hr₀.le hr f (by simp [hr₀.le] : ‖(0 : ℂ)‖ ≤ r)
      exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hw1 hw0))
        hr₀.le).trans_eq (by ring)⟩)
@[simp, grind =] theorem backwardShiftOp_apply {R : ℝ} (hR : 0 < R) (f : HolomorphicDisk R)
    (z : ball (0 : ℂ) R) :
    (backwardShiftOp hR f).1 z = dslope (diskZeroExtend R f.1) 0 z.1 := by rfl

/-- Backward shift kills constant functions: $U^*(1) = 0$. -/
@[simp, grind =] theorem backwardShiftOp_monomialDisk_zero {R : ℝ} (hR : 0 < R) :
    backwardShiftOp hR (monomialDisk R 0) = 0 := by
  ext z; rw [backwardShiftOp_apply]; rcases eq_or_ne z.1 0 with hz0 | hz0
  · rw [hz0, dslope_same]
    have heq : diskZeroExtend R (monomialDisk R 0).1 =ᶠ[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with w hw
      simp [diskZeroExtend_monomialDisk_of_mem 0 hw]
    rw [heq.deriv_eq, deriv_const]; rfl
  · rw [dslope_of_ne _ hz0, slope_def_field, diskZeroExtend_monomialDisk_of_mem 0 z.2,
      diskZeroExtend_monomialDisk_of_mem 0 (mem_ball_self hR)]; simp

/-- Backward shift lowers positive-degree monomials: $U^*(z^{k+1}) = z^k$. -/
@[simp, grind =] theorem backwardShiftOp_monomialDisk_succ {R : ℝ} (hR : 0 < R) (k : ℕ) :
    backwardShiftOp hR (monomialDisk R (k + 1)) = monomialDisk R k := by
  ext z; rw [backwardShiftOp_apply, monomialDisk_apply]; rcases eq_or_ne z.1 0 with hz0 | hz0
  · rw [hz0, dslope_same]
    have heq : diskZeroExtend R (monomialDisk R (k + 1)).1 =ᶠ[𝓝 (0 : ℂ)]
        (fun w : ℂ ↦ w ^ (k + 1)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with w hw
      exact diskZeroExtend_monomialDisk_of_mem (k + 1) hw
    rw [heq.deriv_eq, deriv_pow_field]; rcases k with _ | k <;> simp
  · rw [dslope_of_ne _ hz0, slope_def_field, diskZeroExtend_monomialDisk_of_mem (k + 1) z.2,
      diskZeroExtend_monomialDisk_of_mem (k + 1) (mem_ball_self hR),
      zero_pow (Nat.succ_ne_zero k), sub_zero, sub_zero, pow_succ, mul_div_cancel_right₀ _ hz0]

/-- Composite operator $I U^* : H_0 \to H_0$ for `0 < R`. -/
noncomputable def integralBackwardShiftOp {R : ℝ} (hR : 0 < R) :
    HolomorphicDiskZero R →L[ℂ] HolomorphicDiskZero R :=
  (integralOp R).comp ((backwardShiftOp hR).comp (HolomorphicDiskZero R).subtypeL)
theorem integralBackwardShiftOp_def {R : ℝ} (hR : 0 < R) : integralBackwardShiftOp hR =
    (integralOp R).comp ((backwardShiftOp hR).comp (HolomorphicDiskZero R).subtypeL) := by rfl
/-- Evaluation of `integralBackwardShiftOp hR` as `integralOp R` applied to `backwardShiftOp hR`. -/
@[grind =] theorem integralBackwardShiftOp_apply {R : ℝ} (hR : 0 < R)
    (f : HolomorphicDiskZero R) :
    integralBackwardShiftOp hR f = integralOp R (backwardShiftOp hR f.1) := by rfl
/-- Diagonal action of `integralBackwardShiftOp hR` on monomials: $(I U^*)(z^m) = \frac{1}{m} z^m$
for `m ≠ 0`. -/
@[simp, grind =] theorem integralBackwardShiftOp_monomialDiskZero {R : ℝ} (hR : 0 < R) (m : ℕ)
    (hm : m ≠ 0) :
    integralBackwardShiftOp hR (monomialDiskZero R m hm) =
      ((m : ℂ)⁻¹) • monomialDiskZero R m hm := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [integralBackwardShiftOp_apply, coe_monomialDiskZero, backwardShiftOp_monomialDisk_succ hR,
    integralOp_monomialDisk]; simp [Nat.cast_add, Nat.cast_one]

/-- For `0 < R`, the continuous endomorphism algebra `HolomorphicDisk R →L[ℂ] HolomorphicDisk R`
is non-commutative: the forward and backward shift operators do not commute. -/
theorem exists_mul_ne_mul_holomorphicDiskCLM {R : ℝ} (hR : 0 < R) :
    ∃ A B : HolomorphicDisk R →L[ℂ] HolomorphicDisk R, A * B ≠ B * A := by
  let U : HolomorphicDisk R →L[ℂ] HolomorphicDisk R :=
    (HolomorphicDiskZero R).subtypeL.comp (shiftOp R)
  refine ⟨backwardShiftOp hR, U, fun hcomm ↦ ?_⟩
  have hev := congrArg (fun T : HolomorphicDisk R →L[ℂ] HolomorphicDisk R ↦ T (monomialDisk R 0))
    hcomm
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def] at hev
  simp only [U, ContinuousLinearMap.comp_apply, shiftOp_monomialDisk, Submodule.subtypeL_apply,
    coe_monomialDiskZero, backwardShiftOp_monomialDisk_succ, backwardShiftOp_monomialDisk_zero,
    map_zero] at hev
  exact monomialDisk_ne_zero hR 0 hev
end Operators
end Complex
end Papers.arxiv_1804_08103
