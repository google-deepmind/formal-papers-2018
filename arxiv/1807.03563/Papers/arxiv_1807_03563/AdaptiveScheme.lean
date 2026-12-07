module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v2),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.HierarchicalSpline
public import PaperLib.NumericalAnalysis.BoundaryElement.BoundarySobolev
public import PaperLib.NumericalAnalysis.BoundaryElement.SingleLayerPotential

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Residual Error Estimator, Dörfler Marking, and Adaptive Mesh Refinement (`arXiv:1807.03563v2`)

Formalization of Section 3.4 (`ErrorEstimator.tex:1–51`) of Falini, Giannelli, Kanduč, Sampoli, and
Sestini, *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
schemes* (`arXiv:1807.03563v2`), proved under standard Lean axioms:

1. **Symm Residual & Sobolev–Slobodeckij Partition Non-Locality (`ErrorEstimator.tex:3–24`)**:
   * Symm boundary integral residual $R_h = f - V\phi_h$ (`symmResidual`).
   * Finite-partition Sobolev–Slobodeckij decomposition (Eq. (13),
     Eq. (14)) on pairwise a.e.-disjoint families
     (`slobodeckijPartition_iUnion_eq_of_aeDisjoint`, `boundaryHHalfNormSq_partition_eq`),
     covering closed boundary arcs meeting at endpoints.
   * Carstensen's fractional Sobolev non-locality theorem
     (`exists_carstensen_nonlocal_slobodeckij`): on $[-1, 1] = [-1, 0] \cup [0, 1]$, for every
     $C > 0$ there exists a Lipschitz function $u$ such that
     $\|u\|_{H^{1/2}(\Gamma)}^2 > C \sum_i \|u\|_{H^{1/2}(\Gamma_i)}^2$.
2. **Overlapping Cell Patches, Residual Estimators, Dörfler Marking & Dyadic Refinement
   (`ErrorEstimator.tex:25–51`)**:
   * Overlapping physical cell patches $\omega(Q)$ via boundary parametrization `F` (`cellPatch`,
     with open-curve parametric equivalence `cellPatch_eq_parametric_of_injOn` and closed-curve
     seam-neighbor inclusion `closedCell_subset_cellPatch_of_closed_seam`), local and global
     residual indicators $\eta_h^2(Q)$, $\eta_h(Q)$, and $\eta_h^2$ (`localResidualEstimatorSq`,
     `localResidualEstimator`, `globalResidualEstimatorSq`).
   * Linear/mixed Dörfler marking characterization $\theta\,\eta_h \le \sum_{Q \in \mathcal{M}}
     \eta_h(Q)$ (`satisfiesMixedDoerflerMarking_localResidualEstimator_iff`) and existence of a
     minimal-cardinality marked set for every $\theta \in (0, 1]$
     (`exists_isMinimalMixedDoerflerMarking_localResidualEstimator`).
   * Dyadic mesh refinement (`refineSubdomainHierarchy`) inserting marked active cells into the next
     hierarchical level while preserving `BSpline.IsNestedSubdomainHierarchy`
     (`isNestedSubdomainHierarchy_refineSubdomainHierarchy`).

## Main declarations

* `Papers.«arxiv-1807.03563».symmResidual`
* `Papers.«arxiv-1807.03563».slobodeckijPartition_iUnion_eq_of_aeDisjoint`,
  `Papers.«arxiv-1807.03563».boundaryHHalfNormSq_partition_eq`,
  `Papers.«arxiv-1807.03563».exists_carstensen_nonlocal_slobodeckij`
* `Papers.«arxiv-1807.03563».cellPatch`,
  `Papers.«arxiv-1807.03563».cellPatch_eq_parametric_of_injOn`,
  `Papers.«arxiv-1807.03563».closedCell_subset_cellPatch_of_closed_seam`,
  `Papers.«arxiv-1807.03563».localResidualEstimatorSq`,
  `Papers.«arxiv-1807.03563».localResidualEstimator`,
  `Papers.«arxiv-1807.03563».globalResidualEstimatorSq`
* `Papers.«arxiv-1807.03563».satisfiesMixedDoerflerMarking_localResidualEstimator_iff`,
  `Papers.«arxiv-1807.03563».exists_isMinimalMixedDoerflerMarking_localResidualEstimator`
* `Papers.«arxiv-1807.03563».refineSubdomainHierarchy`,
  `Papers.«arxiv-1807.03563».isNestedSubdomainHierarchy_refineSubdomainHierarchy`

## Source correspondence

* `ErrorEstimator.tex` (`arXiv:1807.03563v2`, lines 1–51):
  residual $R_h$, Eq. (13), Eq. (14), non-locality of $H^{1/2}(\Gamma)$,
  overlapping patches $\omega(Q)$, residual estimators $\eta_h(Q)$ and $\eta_h$, Dörfler marking,
  and dyadic hierarchical mesh update.
-/

public section

open Finset MeasureTheory
open scoped BigOperators Interval Real Topology Matrix

namespace Papers.arxiv_1807_03563

/-! ### 1. Symm Residual and Slobodeckij Partition Non-Locality (`ErrorEstimator.tex:1–25`) -/

/-- Symm boundary integral residual $R_h(s) := f(s) - (V\phi_h)(\mathbf{F}(s))$
(`ErrorEstimator.tex:5`). -/
noncomputable def symmResidual
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (f φ_h : ℝ → ℝ) (s : ℝ) : ℝ :=
  f s - BoundaryElement.singleLayerPotentialParam F FDeriv a b φ_h (F s)

theorem symmResidual_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (f φ_h : ℝ → ℝ) (s : ℝ) :
    symmResidual F FDeriv a b f φ_h s =
      f s - BoundaryElement.singleLayerPotentialParam F FDeriv a b φ_h (F s) := by rfl

@[simp, grind =]
theorem symmResidual_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (f φ_h : ℝ → ℝ) (s : ℝ) :
    symmResidual F FDeriv a b f φ_h s =
      f s - BoundaryElement.singleLayerPotentialParam F FDeriv a b φ_h (F s) := by rfl

private lemma integral_biUnion_finset_aeDisjoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (t : Finset ι) {s : ι → Set X} {g : X → ℝ}
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : Set.Pairwise (t : Set ι) fun i j ↦ AEDisjoint μ (s i) (s j))
    (hg : ∀ i ∈ t, IntegrableOn g (s i) μ) :
    (∫ x in ⋃ i ∈ t, s i, g x ∂μ) = ∑ i ∈ t, ∫ x in s i, g x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i₀ t hi₀ ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hd hg ⊢
    have hae : AEDisjoint μ (s i₀) (⋃ i ∈ t, s i) := by
      change μ (s i₀ ∩ ⋃ i ∈ t, s i) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        (hd.2 i hi (ne_of_mem_of_not_mem hi hi₀).symm).1
    rw [setIntegral_union₀ hae (Finset.measurableSet_biUnion _ hs.2).nullMeasurableSet hg.1
        (integrableOn_finset_iUnion.mpr hg.2),
      Finset.sum_insert hi₀, ih hs.2 hd.1 hg.2]

/-- **Finite-partition Sobolev–Slobodeckij decomposition** (Eq. (13),
Eq. (14), `ErrorEstimator.tex:9–22`) over any finite family `ω : ι → Set ℝ` of
measurable sets that are pairwise a.e.-disjoint (covering both strictly disjoint subsets and
closed curve arcs intersecting at endpoints). -/
theorem slobodeckijPartition_iUnion_eq_of_aeDisjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (ω : ι → Set ℝ) (u : ℝ → ℝ)
    (hmeas : ∀ i, MeasurableSet (ω i))
    (hdisj : Pairwise fun i j ↦ AEDisjoint volume (ω i) (ω j))
    (hintL2 : IntegrableOn (fun t ↦ (u t) ^ 2 * ‖FDeriv t‖) (⋃ i, ω i) volume)
    (hintSlob : IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv u)
      ((⋃ i, ω i) ×ˢ (⋃ i, ω i)) (volume.prod volume)) :
    BoundaryElement.boundaryL2NormSqOn FDeriv (⋃ i, ω i) u +
        BoundaryElement.slobodeckijSeminormSqOn F FDeriv (⋃ i, ω i) u =
      ∑ i : ι, (BoundaryElement.boundaryL2NormSqOn FDeriv (ω i) u +
          BoundaryElement.slobodeckijSeminormSqOn F FDeriv (ω i) u) +
        ∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i,
          BoundaryElement.slobodeckijCrossIntegral F FDeriv (ω i) (ω j) u := by
  have huniv : (⋃ i, ω i) = ⋃ i ∈ (Finset.univ : Finset ι), ω i := by simp
  have hL2 : BoundaryElement.boundaryL2NormSqOn FDeriv (⋃ i, ω i) u =
      ∑ i : ι, BoundaryElement.boundaryL2NormSqOn FDeriv (ω i) u := by
    rw [BoundaryElement.boundaryL2NormSqOn_def, huniv,
      integral_biUnion_finset_aeDisjoint Finset.univ (fun i _ ↦ hmeas i)
        (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hintL2.mono_set (Set.subset_iUnion ω i))]
    rfl
  let rect : ι × ι → Set (ℝ × ℝ) := fun p ↦ ω p.1 ×ˢ ω p.2
  have hprod_eq : (⋃ i, ω i) ×ˢ (⋃ i, ω i) = ⋃ p ∈ (Finset.univ : Finset (ι × ι)), rect p := by
    ext ⟨s, t⟩; simp [rect]
  have hrect_meas : ∀ p ∈ (Finset.univ : Finset (ι × ι)), MeasurableSet (rect p) :=
    fun p _ ↦ (hmeas p.1).prod (hmeas p.2)
  have hrect_disj : Set.Pairwise ((Finset.univ : Finset (ι × ι)) : Set (ι × ι))
      fun p q ↦ AEDisjoint (volume.prod volume) (rect p) (rect q) := by
    intro p _ q _ hpq
    change (volume.prod volume) ((ω p.1 ×ˢ ω p.2) ∩ (ω q.1 ×ˢ ω q.2)) = 0
    rw [Set.prod_inter_prod, Measure.prod_prod]
    rcases ne_or_eq p.1 q.1 with h1 | h1
    · have hz : volume (ω p.1 ∩ ω q.1) = 0 := hdisj h1
      rw [hz, zero_mul]
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      have hz : volume (ω p.2 ∩ ω q.2) = 0 := hdisj h2
      rw [hz, mul_zero]
  have hrect_sub : ∀ p : ι × ι, rect p ⊆ (⋃ i, ω i) ×ˢ (⋃ i, ω i) :=
    fun p ↦ Set.prod_mono (Set.subset_iUnion ω p.1) (Set.subset_iUnion ω p.2)
  have hSlob : BoundaryElement.slobodeckijSeminormSqOn F FDeriv (⋃ i, ω i) u =
      ∑ i : ι, BoundaryElement.slobodeckijSeminormSqOn F FDeriv (ω i) u +
        ∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i,
          BoundaryElement.slobodeckijCrossIntegral F FDeriv (ω i) (ω j) u := by
    rw [BoundaryElement.slobodeckijSeminormSqOn_def,
      ← setIntegral_prod _ hintSlob, hprod_eq,
      integral_biUnion_finset_aeDisjoint Finset.univ hrect_meas hrect_disj
        (fun p _ ↦ hintSlob.mono_set (hprod_eq ▸ hrect_sub p))]
    have hsum_prod :
        (∑ p : ι × ι, ∫ x in rect p,
            BoundaryElement.slobodeckijIntegrand F FDeriv u x ∂(volume.prod volume)) =
        ∑ i : ι, ∑ j : ι, ∫ x in ω i ×ˢ ω j,
            BoundaryElement.slobodeckijIntegrand F FDeriv u x ∂(volume.prod volume) := by
      rw [Fintype.sum_prod_type]
    rw [hsum_prod]
    have hcell : ∀ i j : ι,
        ∫ x in ω i ×ˢ ω j,
          BoundaryElement.slobodeckijIntegrand F FDeriv u x ∂(volume.prod volume) =
        ∫ s in ω i, ∫ t in ω j, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t) :=
      fun i j ↦ setIntegral_prod _ (hintSlob.mono_set (hrect_sub (i, j)))
    simp_rw [hcell]
    have hsplit : ∀ i : ι,
        (∑ j : ι, ∫ s in ω i, ∫ t in ω j,
            BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t)) =
        BoundaryElement.slobodeckijSeminormSqOn F FDeriv (ω i) u +
          ∑ j ∈ (Finset.univ : Finset ι).erase i,
            BoundaryElement.slobodeckijCrossIntegral F FDeriv (ω i) (ω j) u := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hL2, hSlob, Finset.sum_add_distrib, add_assoc]

/-- Pairwise-disjoint specialization of `slobodeckijPartition_iUnion_eq_of_aeDisjoint` on a
measurable partition of `Set.Ioc a b`, yielding `BoundaryElement.boundaryHHalfNormSq` on the left
(Eq. (14), `ErrorEstimator.tex:18–22`). -/
theorem boundaryHHalfNormSq_partition_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≤ b)
    (ω : ι → Set ℝ) (u : ℝ → ℝ)
    (hcov : (⋃ i, ω i) = Set.Ioc a b)
    (hmeas : ∀ i, MeasurableSet (ω i))
    (hdisj : Pairwise fun i j ↦ Disjoint (ω i) (ω j))
    (hintL2 : IntegrableOn (fun t ↦ (u t) ^ 2 * ‖FDeriv t‖) (Set.Ioc a b) volume)
    (hintSlob : IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv u)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    BoundaryElement.boundaryHHalfNormSq F FDeriv a b u =
      ∑ i : ι, (BoundaryElement.boundaryL2NormSqOn FDeriv (ω i) u +
          BoundaryElement.slobodeckijSeminormSqOn F FDeriv (ω i) u) +
        ∑ i : ι, ∑ j ∈ (Finset.univ : Finset ι).erase i,
          BoundaryElement.slobodeckijCrossIntegral F FDeriv (ω i) (ω j) u := by
  rw [BoundaryElement.boundaryHHalfNormSq_def,
    BoundaryElement.boundaryL2NormSq_eq_on_Ioc FDeriv hab,
    BoundaryElement.slobodeckijSeminormSq_def, ← hcov]
  exact slobodeckijPartition_iUnion_eq_of_aeDisjoint F FDeriv ω u hmeas
    (fun _ _ hij ↦ (hdisj hij).aedisjoint) (hcov.symm ▸ hintL2) (hcov.symm ▸ hintSlob)

private noncomputable def carstensenRamp (ε t : ℝ) : ℝ := min 1 (max 0 (t / ε))

private lemma abs_carstensenRamp_sub_le {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    |carstensenRamp ε s - carstensenRamp ε t| ≤ |s - t| / ε := by
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmin _ _).trans ((hmax _ _).trans_eq (by rw [← sub_div, abs_div, abs_of_pos hε]))

private lemma integrableOn_setIntegral_prod_left {g : ℝ × ℝ → ℝ} {A B : Set ℝ}
    (hg : IntegrableOn g (A ×ˢ B) (volume.prod volume)) :
    IntegrableOn (fun s ↦ ∫ t in B, g (s, t)) A volume := by
  have hprod : Integrable g ((volume.restrict A).prod (volume.restrict B)) := by
    rwa [Measure.prod_restrict]
  exact hprod.integral_prod_left

/-- **Carstensen non-locality of $H^{1/2}(\Gamma)$** (`ErrorEstimator.tex:23`): on the two-element
partition $[-1, 1] = [-1, 0] \cup [0, 1]$ of the straight segment $t \mapsto (t, 0)$, for every
constant $C > 0$ there exists a globally Lipschitz function $u : \mathbb{R} \to \mathbb{R}$ with
finite Slobodeckij norm on $[-1, 1]$ such that
$C \bigl(\|u\|_{H^{1/2}([-1, 0])}^2 + \|u\|_{H^{1/2}([0, 1])}^2\bigr) <
\|u\|_{H^{1/2}([-1, 1])}^2$. -/
theorem exists_carstensen_nonlocal_slobodeckij {C : ℝ} (hC : 0 < C) :
    let F := BoundaryElement.slitSegmentCurve
    let FDeriv : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    ∃ u : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K u) ∧
      IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv u)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (volume.prod volume) ∧
      C * ((BoundaryElement.boundaryL2NormSqOn FDeriv (Set.Icc (-1 : ℝ) 0) u +
            BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc (-1 : ℝ) 0) u) +
          (BoundaryElement.boundaryL2NormSqOn FDeriv (Set.Icc (0 : ℝ) 1) u +
            BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc (0 : ℝ) 1) u)) <
        BoundaryElement.boundaryHHalfNormSq F FDeriv (-1) 1 u := by
  intro F FDeriv
  let ε : ℝ := Real.exp (-(8 * C + 2))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_half : ε ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp (8 * C + 2) := by
      linarith [Real.add_one_le_exp (8 * C + 2)]
    rw [show ε = (Real.exp (8 * C + 2))⁻¹ from Real.exp_neg (8 * C + 2), one_div]
    exact inv_anti₀ two_pos h2
  let u : ℝ → ℝ := carstensenRamp ε
  have hspeed : ∀ t : ℝ, ‖FDeriv t‖ = 1 := fun t ↦ by
    simpa only [BoundaryElement.curveSpeed_def] using BoundaryElement.curveSpeed_const_one_zero t
  have hu_zero : ∀ t ≤ 0, u t = 0 := fun t ht ↦ by
    dsimp [u, carstensenRamp]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg ht hε_pos.le), min_eq_right zero_le_one]
  have hu_one : ∀ t, ε ≤ t → u t = 1 := fun t ht ↦ by
    have h1 : 1 ≤ t / ε := (one_le_div hε_pos).mpr ht
    dsimp [u, carstensenRamp]
    rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  have hu_mid : ∀ t ∈ Set.Icc 0 ε, u t = t / ε := fun t ht ↦ by
    have h0 : 0 ≤ t / ε := div_nonneg ht.1 hε_pos.le
    have h1 : t / ε ≤ 1 := (div_le_one hε_pos).mpr ht.2
    dsimp [u, carstensenRamp]
    rw [max_eq_right h0, min_eq_right h1]
  have hu_nonneg : ∀ t, 0 ≤ u t := fun t ↦ le_min zero_le_one (le_max_left 0 _)
  have hu_le_one : ∀ t, u t ≤ 1 := fun t ↦ min_le_left 1 _
  have hint_eq : ∀ s t : ℝ,
      BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t) =
        (u s - u t) ^ 2 / (s - t) ^ 2 := fun s t ↦ by
    rw [BoundaryElement.slobodeckijIntegrand_apply, BoundaryElement.slobodeckijKernel_def,
      BoundaryElement.norm_slitSegmentCurve_sub, sq_abs, hspeed s, mul_one, mul_one]
  have hint_bdd : ∀ p : ℝ × ℝ,
      BoundaryElement.slobodeckijIntegrand F FDeriv u p ≤ 1 / ε ^ 2 := fun ⟨s, t⟩ ↦ by
    rw [hint_eq]
    by_cases hst : s = t
    · subst hst
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    · have hlip := abs_carstensenRamp_sub_le hε_pos s t
      have hsq : (u s - u t) ^ 2 ≤ (s - t) ^ 2 / ε ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rwa [sq_abs, div_pow, sq_abs] at h
      have hpos : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst)
      calc (u s - u t) ^ 2 / (s - t) ^ 2
          ≤ ((s - t) ^ 2 / ε ^ 2) / (s - t) ^ 2 := div_le_div_of_nonneg_right hsq hpos.le
        _ = 1 / ε ^ 2 := by field_simp [hpos.ne', hε_pos.ne']
  have hu_cont : Continuous u :=
    continuous_const.min (continuous_const.max (continuous_id.div_const ε))
  have hmeas_int : Measurable (BoundaryElement.slobodeckijIntegrand F FDeriv u) := by
    have hm : Measurable fun p : ℝ × ℝ ↦ (u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2 :=
      (((hu_cont.measurable.comp measurable_fst).sub
        (hu_cont.measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2)
    rw [show BoundaryElement.slobodeckijIntegrand F FDeriv u =
        fun p : ℝ × ℝ ↦ (u p.1 - u p.2) ^ 2 / (p.1 - p.2) ^ 2 from
      funext fun ⟨s, t⟩ ↦ hint_eq s t]
    exact hm
  have hint_box : ∀ a₁ b₁ a₂ b₂ : ℝ,
      IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv u)
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) (volume.prod volume) := fun a₁ b₁ a₂ b₂ ↦ by
    have hfin : (volume.prod volume) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    exact (integrableOn_const (C := 1 / ε ^ 2) hfin.ne).mono' hmeas_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (BoundaryElement.slobodeckijIntegrand_nonneg F FDeriv u p)]
        exact hint_bdd p)
  have hleft_zero : BoundaryElement.boundaryL2NormSqOn FDeriv (Set.Icc (-1 : ℝ) 0) u +
      BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc (-1 : ℝ) 0) u = 0 := by
    have h1 : BoundaryElement.boundaryL2NormSqOn FDeriv (Set.Icc (-1 : ℝ) 0) u = 0 := by
      rw [BoundaryElement.boundaryL2NormSqOn_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hu_zero t ht.2]
    have h2 : BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc (-1 : ℝ) 0) u = 0 := by
      rw [BoundaryElement.slobodeckijSeminormSqOn_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [hint_eq, hu_zero s hs.2, hu_zero t ht.2]; simp
    rw [h1, h2, add_zero]
  have hL2_right : BoundaryElement.boundaryL2NormSqOn FDeriv (Set.Icc (0 : ℝ) 1) u ≤ 1 := by
    rw [BoundaryElement.boundaryL2NormSqOn_def]
    calc (∫ t in Set.Icc (0 : ℝ) 1, (u t) ^ 2 * ‖FDeriv t‖)
        ≤ ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc fun t _ ↦ ?_
          · exact Continuous.integrableOn_Icc (by fun_prop)
          · rw [hspeed t, mul_one]
            nlinarith [hu_nonneg t, hu_le_one t]
      _ = 1 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul,
            mul_one]
  have hSlob_right :
      BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc (0 : ℝ) 1) u ≤ 3 := by
    have hunion : Set.Icc 0 ε ∪ Set.Ioc ε 1 = Set.Icc (0 : ℝ) 1 :=
      Set.Icc_union_Ioc_eq_Icc hε_pos.le (by linarith)
    have hdisj : Disjoint (Set.Icc 0 ε) (Set.Ioc ε 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
    rw [← hunion, BoundaryElement.slobodeckijSeminormSqOn_union_eq F FDeriv u hdisj
      measurableSet_Icc measurableSet_Ioc (hunion.symm ▸ hint_box 0 1 0 1)]
    have hS1 : BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc 0 ε) u ≤ 1 := by
      rw [BoundaryElement.slobodeckijSeminormSqOn_def,
        ← setIntegral_prod _ (hint_box 0 ε 0 ε)]
      have hfin : (volume.prod volume) (Set.Icc 0 ε ×ˢ Set.Icc 0 ε) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
      calc (∫ p in Set.Icc 0 ε ×ˢ Set.Icc 0 ε,
              BoundaryElement.slobodeckijIntegrand F FDeriv u p ∂(volume.prod volume))
          ≤ ∫ _ in Set.Icc 0 ε ×ˢ Set.Icc 0 ε, (1 / ε ^ 2 : ℝ) ∂(volume.prod volume) :=
            setIntegral_mono_on (hint_box 0 ε 0 ε) (integrableOn_const hfin.ne)
              (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hint_bdd p
        _ = 1 := by
            rw [setIntegral_const, Measure.real_def, Measure.prod_prod, Real.volume_Icc, sub_zero,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul]
            field_simp [hε_pos.ne']
    have hS2 : BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Ioc ε 1) u = 0 := by
      rw [BoundaryElement.slobodeckijSeminormSqOn_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [hint_eq, hu_one s hs.1.le, hu_one t ht.1.le]; simp
    have hCross : BoundaryElement.slobodeckijCrossIntegral F FDeriv
        (Set.Icc 0 ε) (Set.Ioc ε 1) u ≤ 1 := by
      rw [BoundaryElement.slobodeckijCrossIntegral_def]
      have hinner_le : ∀ s ∈ Set.Icc 0 ε,
          (∫ t in Set.Ioc ε 1, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t)) ≤
            1 / ε := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
        · rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            rw [hint_eq, hu_one s hs_eq.ge, hu_one t ht.1.le]; simp]
          positivity
        · rw [← intervalIntegral.integral_of_le (by linarith : ε ≤ 1)]
          have hcongr :
              (∫ t in ε..1, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t)) =
                ∫ t in ε..1, (1 - s / ε) ^ 2 * ((t - s) ^ 2)⁻¹ :=
            intervalIntegral.integral_congr fun t ht ↦ by
              rw [Set.uIcc_of_le (by linarith : ε ≤ 1)] at ht
              rw [hint_eq, hu_mid s hs, hu_one t ht.1, div_eq_mul_inv]
              ring
          have hftc : (∫ t in ε..1, ((t - s) ^ 2)⁻¹) = (ε - s)⁻¹ - (1 - s)⁻¹ := by
            have hd : ∀ t ∈ Set.uIcc ε 1,
                HasDerivAt (fun τ ↦ -(τ - s)⁻¹) (((t - s) ^ 2)⁻¹) t := by
              intro t ht
              rw [Set.uIcc_of_le (by linarith : ε ≤ 1)] at ht
              have hts : t - s ≠ 0 := by linarith [ht.1]
              refine (((hasDerivAt_id t).sub_const s).inv hts).neg.congr_deriv ?_
              dsimp only [id_eq]; field_simp [hts]
            have hint_inv : IntervalIntegrable (fun t ↦ ((t - s) ^ 2)⁻¹) volume ε 1 :=
              ContinuousOn.intervalIntegrable fun t ht ↦ by
                rw [Set.uIcc_of_le (by linarith : ε ≤ 1)] at ht
                have hts : (t - s) ^ 2 ≠ 0 := (sq_pos_of_ne_zero (by linarith [ht.1])).ne'
                exact ContinuousAt.continuousWithinAt
                  (((continuousAt_id (x := t)).sub continuousAt_const).pow 2 |>.inv₀ hts)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_inv]
            ring
          rw [hcongr, intervalIntegral.integral_const_mul, hftc]
          have hpos1 : 0 < 1 - s := by linarith [hs.2]
          have hposε : 0 < ε - s := by linarith
          have hle1 : (ε - s)⁻¹ - (1 - s)⁻¹ ≤ (ε - s)⁻¹ := sub_le_self _ (inv_nonneg.mpr hpos1.le)
          calc (1 - s / ε) ^ 2 * ((ε - s)⁻¹ - (1 - s)⁻¹)
              ≤ (1 - s / ε) ^ 2 * (ε - s)⁻¹ :=
                mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
            _ = (ε - s) / ε ^ 2 := by field_simp [hε_pos.ne', hposε.ne']
            _ ≤ ε / ε ^ 2 := by gcongr; linarith [hs.1]
            _ = 1 / ε := by field_simp [hε_pos.ne']
      have hint_s : IntegrableOn
          (fun s ↦ ∫ t in Set.Ioc ε 1, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t))
          (Set.Icc 0 ε) volume :=
        integrableOn_setIntegral_prod_left ((hint_box 0 ε 0 1).mono_set
          (Set.prod_mono Set.Subset.rfl (Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc hε_pos.le le_rfl))))
      calc (∫ s in Set.Icc 0 ε,
              ∫ t in Set.Ioc ε 1, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t))
          ≤ ∫ _ in Set.Icc 0 ε, (1 / ε : ℝ) :=
            setIntegral_mono_on hint_s (integrableOn_const measure_Icc_lt_top.ne)
              measurableSet_Icc hinner_le
        _ = 1 := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le hε_pos.le, sub_zero, smul_eq_mul]
            field_simp [hε_pos.ne']
    linarith
  have hlower : 4 * C + 1 ≤ BoundaryElement.boundaryHHalfNormSq F FDeriv (-1) 1 u := by
    have hL2_nn := BoundaryElement.boundaryL2NormSq_nonneg FDeriv (by norm_num : (-1 : ℝ) ≤ 1) u
    have hsub : Set.Ioc ε 1 ×ˢ Set.Ioc (-1 : ℝ) 0 ⊆ Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1 :=
      Set.prod_mono (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
        (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)
    have hint_all := (hint_box (-1 : ℝ) 1 (-1 : ℝ) 1).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hmono :
        (∫ s in Set.Ioc ε 1, ∫ t in Set.Ioc (-1 : ℝ) 0,
          BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t)) ≤
        BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Ioc (-1 : ℝ) 1) u := by
      rw [BoundaryElement.slobodeckijSeminormSqOn_def,
        ← setIntegral_prod _ (hint_all.mono_set hsub), ← setIntegral_prod _ hint_all]
      exact setIntegral_mono_set hint_all
        (Filter.Eventually.of_forall (BoundaryElement.slobodeckijIntegrand_nonneg F FDeriv u))
        (Filter.Eventually.of_forall hsub)
    have hinner_ge : ∀ s ∈ Set.Ioc ε 1,
        1 / (2 * s) ≤
          ∫ t in Set.Ioc (-1 : ℝ) 0, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t) := by
      intro s hs
      have hs_pos : 0 < s := hε_pos.trans hs.1
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      have hcongr :
          (∫ t in (-1 : ℝ)..0, BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t)) =
            ∫ t in (-1 : ℝ)..0, ((s - t) ^ 2)⁻¹ :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
          rw [hint_eq, hu_one s hs.1.le, hu_zero t ht.2]
          simp [div_eq_mul_inv]
      have hftc : (∫ t in (-1 : ℝ)..0, ((s - t) ^ 2)⁻¹) = s⁻¹ - (s + 1)⁻¹ := by
        have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 0,
            HasDerivAt (fun τ ↦ (s - τ)⁻¹) (((s - t) ^ 2)⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
          have hst : s - t ≠ 0 := by linarith [ht.2]
          refine (((hasDerivAt_const t s).sub (hasDerivAt_id t)).inv hst).congr_deriv ?_
          dsimp only [id_eq, Pi.sub_apply]; field_simp [hst]; ring
        have hint_inv : IntervalIntegrable (fun t ↦ ((s - t) ^ 2)⁻¹) volume (-1 : ℝ) 0 :=
          ContinuousOn.intervalIntegrable fun t ht ↦ by
            rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
            have hst : (s - t) ^ 2 ≠ 0 := (sq_pos_of_ne_zero (by linarith [ht.2])).ne'
            exact ContinuousAt.continuousWithinAt
              (((continuousAt_const (y := s)).sub (continuousAt_id (x := t))).pow 2 |>.inv₀ hst)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_inv]
        ring
      rw [hcongr, hftc]
      have hs1_pos : 0 < s + 1 := by linarith
      rw [div_le_iff₀ (by positivity : 0 < 2 * s)]
      have hcalc : (s⁻¹ - (s + 1)⁻¹) * (2 * s) = 2 / (s + 1) := by
        field_simp [hs_pos.ne', hs1_pos.ne']; ring
      rw [hcalc, one_le_div hs1_pos]
      linarith [hs.2]
    have hlog_int : (∫ s in Set.Ioc ε 1, (1 / (2 * s) : ℝ)) = 4 * C + 1 := by
      rw [← intervalIntegral.integral_of_le (by linarith : ε ≤ 1)]
      have hd : ∀ s ∈ Set.uIcc ε 1,
          HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * Real.log τ) (1 / (2 * s)) s := by
        intro s hs
        rw [Set.uIcc_of_le (by linarith : ε ≤ 1)] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le hε_pos hs.1
        refine ((Real.hasDerivAt_log hs_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [hs_pos.ne']
      have hint_s : IntervalIntegrable (fun s : ℝ ↦ 1 / (2 * s)) volume ε 1 :=
        ContinuousOn.intervalIntegrable fun s hs ↦ by
          rw [Set.uIcc_of_le (by linarith : ε ≤ 1)] at hs
          exact ContinuousAt.continuousWithinAt
            (continuousAt_const.div (continuousAt_const.mul (continuousAt_id (x := s)))
              (by linarith [hs.1]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_s, Real.log_one]
      dsimp [ε]
      rw [Real.log_exp]
      ring
    have hint_log : IntegrableOn (fun s : ℝ ↦ 1 / (2 * s)) (Set.Ioc ε 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : ε ≤ 1)]
      exact ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : ε ≤ 1)] at hs
        exact ContinuousAt.continuousWithinAt
          (continuousAt_const.div (continuousAt_const.mul (continuousAt_id (x := s)))
            (by linarith [hs.1]))
    have houter_ge :
        4 * C + 1 ≤
          ∫ s in Set.Ioc ε 1, ∫ t in Set.Ioc (-1 : ℝ) 0,
            BoundaryElement.slobodeckijIntegrand F FDeriv u (s, t) := by
      rw [← hlog_int]
      exact setIntegral_mono_on hint_log
        (integrableOn_setIntegral_prod_left (hint_all.mono_set hsub))
        measurableSet_Ioc hinner_ge
    rw [BoundaryElement.boundaryHHalfNormSq_def, BoundaryElement.slobodeckijSeminormSq_def]
    linarith
  refine ⟨u, ⟨Real.toNNReal (1 / ε), LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩,
    hint_box (-1 : ℝ) 1 (-1 : ℝ) 1, ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, one_div_mul_eq_div]
    exact abs_carstensenRamp_sub_le hε_pos s t
  · rw [hleft_zero, zero_add]
    have hsum_le : BoundaryElement.boundaryL2NormSqOn FDeriv (Set.Icc (0 : ℝ) 1) u +
        BoundaryElement.slobodeckijSeminormSqOn F FDeriv (Set.Icc (0 : ℝ) 1) u ≤ 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hC.le]

/-! ### 2. Overlapping Cell Patches, Residual Estimators, Dörfler Marking, and Mesh Update -/

/-- Parametric pullback of the overlapping physical cell patch
$\omega(Q) := \bigcup\{\overline{Q'} \in \mathcal{Q} :
\overline{Q'} \cap \overline{Q} \ne \emptyset\}$
with $Q = \mathbf{F}(\hat{Q})$ (`ErrorEstimator.tex:27–30`). Using physical image intersection
$(\mathbf{F}(\overline{\hat{Q}'}) \cap \mathbf{F}(\overline{\hat{Q}})) \ne \emptyset$ correctly
captures seam neighbors sharing $\mathbf{F}(a) = \mathbf{F}(b)$ on closed curves as well as open
curves. -/
noncomputable def cellPatch
    (F : ℝ → EuclideanSpace ℝ (Fin 2))
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (q : ℕ × ℕ) : Set ℝ :=
  ⋃ q' ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
    ⋃ (_ : (F '' BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 ∩
        F '' BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q.1) d q.2).Nonempty),
      BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2

theorem cellPatch_def
    (F : ℝ → EuclideanSpace ℝ (Fin 2))
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (q : ℕ × ℕ) :
    cellPatch F k₀ d m₀ M Ω q =
      ⋃ q' ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
        ⋃ (_ : (F '' BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 ∩
            F '' BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q.1) d q.2).Nonempty),
          BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 := by rfl

@[grind =]
theorem mem_cellPatch_iff
    (F : ℝ → EuclideanSpace ℝ (Fin 2))
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (q : ℕ × ℕ) (s : ℝ) :
    s ∈ cellPatch F k₀ d m₀ M Ω q ↔
      ∃ q' ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
        (F '' BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 ∩
          F '' BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q.1) d q.2).Nonempty ∧
        s ∈ BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 := by
  rw [cellPatch_def]
  simp only [Set.mem_iUnion, exists_prop]

theorem measurableSet_cellPatch
    (F : ℝ → EuclideanSpace ℝ (Fin 2))
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (q : ℕ × ℕ) :
    MeasurableSet (cellPatch F k₀ d m₀ M Ω q) := by
  rw [cellPatch_def]
  refine Finset.measurableSet_biUnion _ fun q' _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  rw [BSpline.closedCell_def]
  exact measurableSet_Icc

theorem closedCell_subset_cellPatch
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    {q : ℕ × ℕ} (hq : q ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q.1) d q.2 ⊆
      cellPatch F k₀ d m₀ M Ω q := by
  intro s hs
  rw [mem_cellPatch_iff]
  exact ⟨q, hq, ⟨F s, ⟨s, hs, rfl⟩, ⟨s, hs, rfl⟩⟩, hs⟩

/-- On an open curve where $\mathbf{F}$ is injective on $[a, b]$, `cellPatch F` reduces to
parametric closed-cell overlap. -/
theorem cellPatch_eq_parametric_of_injOn
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hInj : Set.InjOn F (Set.Icc a b))
    {q : ℕ × ℕ} (hq : q ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    cellPatch F k₀ d m₀ M Ω q =
      ⋃ q' ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
        ⋃ (_ : (BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 ∩
            BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q.1) d q.2).Nonempty),
          BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 := by
  have hsub : ∀ r ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
      BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ r.1) d r.2 ⊆ Set.Icc a b := by
    intro r hr x hx
    have hmem := (BSpline.mem_activeHierarchicalCells k₀ d m₀ M Ω r).mp hr
    rw [← BSpline.iUnion_closedCell_eq_Icc (BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ r.1)]
    exact Set.mem_iUnion₂.mpr ⟨r.2, Finset.mem_range.mpr hmem.2.1, hx⟩
  ext s
  simp only [mem_cellPatch_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q', hq', ⟨y, ⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, hy⟩⟩, hs⟩
    have hs_eq : s₁ = s₂ := hInj (hsub q' hq' hs₁) (hsub q hq hs₂) hy.symm
    exact ⟨q', hq', ⟨s₁, hs₁, hs_eq ▸ hs₂⟩, hs⟩
  · rintro ⟨q', hq', ⟨t, ht₁, ht₂⟩, hs⟩
    exact ⟨q', hq', ⟨F t, ⟨t, ht₁, rfl⟩, ⟨t, ht₂, rfl⟩⟩, hs⟩

/-- On a closed curve satisfying $\mathbf{F}(a) = \mathbf{F}(b)$, any active cell abutting $a$
and any active cell abutting $b$ belong to each other's physical patch `cellPatch F`. -/
theorem closedCell_subset_cellPatch_of_closed_seam
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    (hclosed : F a = F b) {q q' : ℕ × ℕ}
    (hq' : q' ∈ BSpline.activeHierarchicalCells k₀ d m₀ M Ω)
    (ha_q : a ∈ BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q.1) d q.2)
    (hb_q' : b ∈ BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2) :
    BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ q'.1) d q'.2 ⊆
      cellPatch F k₀ d m₀ M Ω q := by
  intro s hs
  rw [mem_cellPatch_iff]
  exact ⟨q', hq', ⟨F b, ⟨b, hb_q', rfl⟩, ⟨a, ha_q, hclosed⟩⟩, hs⟩

/-- Squared local patch residual error estimator $\eta_h^2(Q) := |R_h|_{H^{1/2}(\omega(Q))}^2$
(`ErrorEstimator.tex:34`). -/
noncomputable def localResidualEstimatorSq
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) : ℝ :=
  BoundaryElement.slobodeckijSeminormSqOn F FDeriv (cellPatch F k₀ d m₀ M Ω q.val)
    (symmResidual F FDeriv a b f φ_h)

theorem localResidualEstimatorSq_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q =
      BoundaryElement.slobodeckijSeminormSqOn F FDeriv (cellPatch F k₀ d m₀ M Ω q.val)
        (symmResidual F FDeriv a b f φ_h) := by rfl

@[simp, grind =]
theorem localResidualEstimatorSq_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q =
      BoundaryElement.slobodeckijSeminormSqOn F FDeriv (cellPatch F k₀ d m₀ M Ω q.val)
        (symmResidual F FDeriv a b f φ_h) := by rfl

theorem localResidualEstimatorSq_nonneg
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    0 ≤ localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q :=
  BoundaryElement.slobodeckijSeminormSqOn_nonneg F FDeriv _ _

/-- Local patch residual error indicator $\eta_h(Q) := \sqrt{\eta_h^2(Q)}$
(`ErrorEstimator.tex:32–34`). -/
noncomputable def localResidualEstimator
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) : ℝ :=
  Real.sqrt (localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q)

theorem localResidualEstimator_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h q =
      Real.sqrt (localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q) := by rfl

@[simp, grind =]
theorem localResidualEstimator_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h q =
      Real.sqrt (localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q) := by rfl

theorem localResidualEstimator_nonneg
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    0 ≤ localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h q :=
  Real.sqrt_nonneg _

/-- Global squared residual error estimator $\eta_h^2 := \sum_{Q \in \mathcal{Q}} \eta_h^2(Q)$
(`ErrorEstimator.tex:34`). -/
noncomputable def globalResidualEstimatorSq
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ) : ℝ :=
  ∑ q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
    localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q

theorem globalResidualEstimatorSq_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ) :
    globalResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h =
      ∑ q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
        localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q := by rfl

theorem sq_localResidualEstimator
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    (q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω) :
    (localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h q) ^ 2 =
      localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q :=
  Real.sq_sqrt (localResidualEstimatorSq_nonneg F FDeriv a b k₀ d m₀ M Ω f φ_h q)

/-- Linear/mixed Dörfler marking condition $\theta\,\sqrt{\sum_q \eta(q)^2} \le
\sum_{q \in \mathcal{M}} \eta(q)$. -/
def SatisfiesMixedDoerflerMarking {α : Type*} [Fintype α]
    (θ : ℝ) (η : α → ℝ) (M_cells : Finset α) : Prop :=
  θ * Real.sqrt (∑ q : α, (η q) ^ 2) ≤ ∑ q ∈ M_cells, η q

/-- Minimal-cardinality linear/mixed Dörfler marking set. -/
def IsMinimalMixedDoerflerMarking {α : Type*} [Fintype α]
    (θ : ℝ) (η : α → ℝ) (M_cells : Finset α) : Prop :=
  SatisfiesMixedDoerflerMarking θ η M_cells ∧
    ∀ M' : Finset α, SatisfiesMixedDoerflerMarking θ η M' → M_cells.card ≤ M'.card

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hih := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma exists_isMinimalMixedDoerflerMarking_aux {α : Type*} [Fintype α]
    {θ : ℝ} (hθ : θ ≤ 1) (η : α → ℝ) (hη : ∀ q, 0 ≤ η q) :
    ∃ M_cells : Finset α, IsMinimalMixedDoerflerMarking θ η M_cells := by
  classical
  have huniv : SatisfiesMixedDoerflerMarking θ η Finset.univ := by
    rw [SatisfiesMixedDoerflerMarking]
    have hsq : ∑ q : α, (η q) ^ 2 ≤ (∑ q : α, η q) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg Finset.univ fun q _ ↦ hη q
    have hsum_nn : 0 ≤ ∑ q : α, η q := Finset.sum_nonneg fun q _ ↦ hη q
    have hsqrt : Real.sqrt (∑ q : α, (η q) ^ 2) ≤ ∑ q : α, η q :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hsum_nn)
    have hmul : θ * Real.sqrt (∑ q : α, (η q) ^ 2) ≤ 1 * Real.sqrt (∑ q : α, (η q) ^ 2) :=
      mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg _)
    linarith
  let S : Finset (Finset α) := Finset.univ.filter fun M' ↦ SatisfiesMixedDoerflerMarking θ η M'
  have hS : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  obtain ⟨M_cells, hM_mem, hM_min⟩ := S.exists_min_image Finset.card hS
  rw [Finset.mem_filter] at hM_mem
  exact ⟨M_cells, hM_mem.2, fun M' hM' ↦
    hM_min M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

theorem satisfiesMixedDoerflerMarking_localResidualEstimator_iff
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ) (θ : ℝ)
    (M_cells : Finset (BSpline.activeHierarchicalCells k₀ d m₀ M Ω)) :
    SatisfiesMixedDoerflerMarking θ
        (localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h) M_cells ↔
      θ * Real.sqrt (globalResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h) ≤
        ∑ q ∈ M_cells, localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h q := by
  rw [SatisfiesMixedDoerflerMarking, globalResidualEstimatorSq_def]
  have hsum :
      (∑ q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
        (localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h q) ^ 2) =
      ∑ q : BSpline.activeHierarchicalCells k₀ d m₀ M Ω,
        localResidualEstimatorSq F FDeriv a b k₀ d m₀ M Ω f φ_h q :=
    Finset.sum_congr rfl fun q _ ↦
      Real.sq_sqrt (localResidualEstimatorSq_nonneg F FDeriv a b k₀ d m₀ M Ω f φ_h q)
  rw [hsum]

/-- Existence of a minimal-cardinality marked cell set $\mathcal{M} \subseteq \mathcal{Q}$
satisfying $\theta\,\eta_h \le \sum_{Q \in \mathcal{M}} \eta_h(Q)$ (`ErrorEstimator.tex:44–50`)
for every adaptivity parameter $\theta \in (0, 1]$. -/
theorem exists_isMinimalMixedDoerflerMarking_localResidualEstimator
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f φ_h : ℝ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ M_cells : Finset (BSpline.activeHierarchicalCells k₀ d m₀ M Ω),
      IsMinimalMixedDoerflerMarking θ
        (localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h) M_cells :=
  exists_isMinimalMixedDoerflerMarking_aux hθ.2
    (localResidualEstimator F FDeriv a b k₀ d m₀ M Ω f φ_h)
    fun _ ↦ Real.sqrt_nonneg _

/-- Dyadically refined subdomain hierarchy obtained from `Ω` by inserting every marked active cell
$(\ell, c) \in \mathcal{M}$ into $\hat{\Gamma}^{\ell + 1}$ (`ErrorEstimator.tex:50`). -/
noncomputable def refineSubdomainHierarchy
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (M_cells : Finset (BSpline.activeHierarchicalCells k₀ d m₀ M Ω)) : ℕ → Set ℝ
  | 0 => Ω 0
  | ℓ + 1 =>
      Ω (ℓ + 1) ∪
        ⋃ (q ∈ M_cells) (_ : q.val.1 = ℓ),
          BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ ℓ) d q.val.2

theorem refineSubdomainHierarchy_zero
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (M_cells : Finset (BSpline.activeHierarchicalCells k₀ d m₀ M Ω)) :
    refineSubdomainHierarchy k₀ d m₀ M Ω M_cells 0 = Ω 0 := by rfl

@[simp, grind =]
theorem refineSubdomainHierarchy_succ
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (M_cells : Finset (BSpline.activeHierarchicalCells k₀ d m₀ M Ω)) (ℓ : ℕ) :
    refineSubdomainHierarchy k₀ d m₀ M Ω M_cells (ℓ + 1) =
      Ω (ℓ + 1) ∪
        ⋃ (q ∈ M_cells) (_ : q.val.1 = ℓ),
          BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ ℓ) d q.val.2 := by rfl

/-- **Hierarchy preservation under dyadic marking refinement** (`ErrorEstimator.tex:50`):
if `Ω` is a valid depth-`M` nested subdomain hierarchy, then `refineSubdomainHierarchy` is a valid
depth-`(M + 1)` nested subdomain hierarchy. -/
theorem isNestedSubdomainHierarchy_refineSubdomainHierarchy
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {a b : ℝ} {Ω : ℕ → Set ℝ}
    (hΩ : BSpline.IsNestedSubdomainHierarchy k₀ d m₀ M a b Ω)
    (M_cells : Finset (BSpline.activeHierarchicalCells k₀ d m₀ M Ω)) :
    BSpline.IsNestedSubdomainHierarchy k₀ d m₀ (M + 1) a b
      (refineSubdomainHierarchy k₀ d m₀ M Ω M_cells) := by
  classical
  rw [BSpline.isNestedSubdomainHierarchy_iff] at hΩ ⊢
  obtain ⟨hM, hΩ0, hΩM, hnest, hcells⟩ := hΩ
  have hsub_orig : ∀ ℓ, Ω ℓ ⊆ refineSubdomainHierarchy k₀ d m₀ M Ω M_cells ℓ := by
    intro ℓ
    cases ℓ with
    | zero => exact Set.Subset.rfl
    | succ r => exact Set.subset_union_left
  have htop_empty : refineSubdomainHierarchy k₀ d m₀ M Ω M_cells (M + 1) = ∅ := by
    rw [refineSubdomainHierarchy_succ]
    have h1 : Ω (M + 1) = ∅ := Set.eq_empty_of_subset (hnest M) hΩM
    have h2 : (⋃ (q ∈ M_cells) (_ : q.val.1 = M),
        BSpline.closedCell (BSpline.iteratedBisectKnot k₀ d m₀ M) d q.val.2) = ∅ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, _, hqM, _⟩
      have hlt := (BSpline.mem_activeHierarchicalCells k₀ d m₀ M Ω q.val).mp q.property
      omega
    rw [h1, h2, Set.empty_union]
  refine ⟨by omega, hΩ0, htop_empty, ?_, ?_⟩
  · intro ℓ
    rw [refineSubdomainHierarchy_succ]
    refine Set.union_subset ((hnest ℓ).trans (hsub_orig ℓ)) ?_
    refine Set.iUnion₂_subset fun q _ ↦ Set.iUnion_subset fun hqℓ ↦ ?_
    have hmem := (BSpline.mem_activeHierarchicalCells k₀ d m₀ M Ω q.val).mp q.property
    exact (hqℓ ▸ hmem.2.2.1).trans (hsub_orig ℓ)
  · intro ℓ hℓ
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hℓ) with hlt | rfl
    · obtain ⟨cells₀, hcells₀_lt, hcells₀_eq⟩ := (BSpline.isClosedCellUnion_iff _ _ _ _).mp
        (hcells ℓ hlt)
      let cells₁ : Finset ℕ := (M_cells.filter fun q ↦ q.val.1 = ℓ).image fun q ↦ q.val.2
      rw [BSpline.isClosedCellUnion_iff]
      refine ⟨cells₀ ∪ cells₁, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_union.mp hc with hc0 | hc1
        · exact hcells₀_lt c hc0
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc1
          have hq_eq := (Finset.mem_filter.mp hq).2
          have hmem := (BSpline.mem_activeHierarchicalCells k₀ d m₀ M Ω q.val).mp q.property
          exact hq_eq ▸ hmem.2.1
      · rw [refineSubdomainHierarchy_succ, hcells₀_eq]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, cells₁, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro (⟨c, hc, hx⟩ | ⟨q, hq, rfl, hx⟩)
          · exact ⟨c, Or.inl hc, hx⟩
          · exact ⟨q.val.2, Or.inr ⟨q, ⟨hq, rfl⟩, rfl⟩, hx⟩
        · rintro ⟨c, hc | ⟨q, ⟨hq, rfl⟩, rfl⟩, hx⟩
          · exact Or.inl ⟨c, hc, hx⟩
          · exact Or.inr ⟨q, hq, rfl, hx⟩
    · rw [htop_empty, BSpline.isClosedCellUnion_iff]
      exact ⟨∅, by simp, by simp⟩

end Papers.arxiv_1807_03563
