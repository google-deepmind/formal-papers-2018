module

public import PaperLib.NumberTheory.LSeries.GeneralizedPerron
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Polar

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v1 (2018-09-30), https://arxiv.org/abs/1810.00382v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Definition and Basic Properties of the Hlawka Zeta Function

This module formalizes Section 1 ("Definition of the Hlawka Zeta Function") of Michael Montoro's
*The Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v1`). Given a positive
continuous radial profile $r \in C(\mathbb{R}/2\pi\mathbb{Z}, (0, \infty))$ defining a planar
star domain $D = \{v \in \mathbb{R}^2 : \|v\| \le r(\theta(v))\}$, we define the ray parameter
$t(m, n) = \min\{t > 0 : (m, n) \in t D\}$ and the Hlawka zeta function
$Z_r(s) = \sum_{(m, n) \neq (0, 0)} t(m, n)^{-2s}$. We prove the polar representation,
discreteness of the set of nonzero ray parameters in $[0, \infty)$, the strictly increasing
enumeration $\{t_k\}_{k \ge 0}$, the generalized $t$-Dirichlet series representation
$Z_r(s) = \sum_{k=0}^\infty a_k t_k^{-2s}$, and absolute convergence for $\mathrm{Re}(s) > 1$.

## Main declarations

- `Papers.arxiv_1810_00382.latticeVec`: embedding of $\mathbb{Z}^2$ into
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_1810_00382.polarAngle2`: circle-valued polar angle in `Real.Angle`, with
  continuity away from the origin and identification with `TauCeti.polarAngle`.
- `Papers.arxiv_1810_00382.starDomain`: closed star-shaped domain attached to
  `r : C(Real.Angle, Set.Ioi (0 : ℝ))`, with dilation and frontier characterizations.
- `Papers.arxiv_1810_00382.rayParam`, `Papers.arxiv_1810_00382.hlawkaZeta`: geometric ray
  parameter $t(m, n)$ and Hlawka zeta function $Z_r(s)$, with polar formulas.
- `Papers.arxiv_1810_00382.rayParamRange`, `Papers.arxiv_1810_00382.tSeq`,
  `Papers.arxiv_1810_00382.boundaryLatticeFinset`, `Papers.arxiv_1810_00382.aSeq`:
  discreteness in $[0, \infty)$, canonical order-isomorphic enumeration, boundary lattice-point
  counts, and the generalized $t$-Dirichlet series expansion.
- `Papers.arxiv_1810_00382.summable_norm_hlawkaZeta`,
  `Papers.arxiv_1810_00382.summable_hlawkaZeta`: absolute convergence for $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_1810_00382.unitCircleRadius`: concrete unit-circle benchmark witness.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 1 (lines 147–220):
  - Star domain and radial setup (line 149): `starDomain`, `zero_mem_starDomain`,
    `mem_smul_starDomain_iff`, `mem_frontier_smul_starDomain_iff`.
  - Definition 1 and Eq. (2) (lines 151–162): `rayParam`, `isLeast_rayParam`, `rayParam_pos`,
    `rayParam_eq_norm_div`, `rayParam_eq_sqrt_div`, `hlawkaZeta`, `hlawkaZeta_eq_polar_tsum`.
  - Proposition 2 (lines 166–174): `rayParamRange`, `finite_inter_Iic_rayParamRange`,
    `no_accPt_rayParamRange`.
  - Lemma 3 (lines 178–185): `least_and_orderIso_of_no_accPt_Ici` (bridging to
    `Real.exists_least_of_no_accPt_Ici` and `Real.orderIsoNatOfNoAccPtIci`).
  - Corollary 4 and Eq. (3) (lines 189–200): `tSeq`, `tSeq_strictMono`, `tSeq_pos`, `range_tSeq`,
    `tendsto_tSeq_atTop`, `boundaryLatticeFinset`, `aSeq`, `aSeq_eq_card_rayParam`, `one_le_aSeq`,
    `hlawkaZeta_eq_tDirichletSeries`, `summable_tDirichletSeries_hlawkaZeta`.
  - Lemma 5 (lines 204–212): `summable_norm_hlawkaZeta`, `summable_hlawkaZeta`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise Real InnerProductSpace

namespace Papers.arxiv_1810_00382

/-! ### 1. Lattice Vectors and Planar Polar Angle -/

section LatticeAndAngle

/-- Embed an integer lattice point `(m, n) ∈ ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def latticeVec (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `latticeVec`. -/
theorem latticeVec_def (p : ℤ × ℤ) :
    latticeVec p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] :=
  rfl

/-- The first coordinate of `latticeVec p` is `(p.1 : ℝ)`. -/
@[simp]
theorem latticeVec_apply_zero (p : ℤ × ℤ) : latticeVec p 0 = (p.1 : ℝ) :=
  rfl

/-- The second coordinate of `latticeVec p` is `(p.2 : ℝ)`. -/
@[simp]
theorem latticeVec_apply_one (p : ℤ × ℤ) : latticeVec p 1 = (p.2 : ℝ) :=
  rfl

/-- The origin of `ℤ × ℤ` maps to `0` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem latticeVec_zero : latticeVec (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp

/-- The squared Euclidean norm of `latticeVec p` equals `(p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2`. -/
theorem norm_latticeVec_sq (p : ℤ × ℤ) :
    ‖latticeVec p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The Euclidean norm of `latticeVec p` equals `Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)`. -/
theorem norm_latticeVec (p : ℤ × ℤ) :
    ‖latticeVec p‖ = Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (latticeVec p)), norm_latticeVec_sq]

/-- A lattice vector vanishes if and only if the lattice point is `(0, 0)`. -/
@[simp]
theorem latticeVec_eq_zero_iff (p : ℤ × ℤ) : latticeVec p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    ext
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp
      simpa using h0
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp
      simpa using h1
  · rintro rfl
    exact latticeVec_zero

/-- The lattice embedding `latticeVec` is injective. -/
theorem latticeVec_injective : Function.Injective latticeVec := by
  intro p q hpq
  ext
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    simpa using h0
  · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simpa using h1

/-- Only finitely many integer lattice points lie within any closed Euclidean disk around `0`. -/
theorem finite_latticeVec_norm_le (R : ℝ) : {p : ℤ × ℤ | ‖latticeVec p‖ ≤ R}.Finite := by
  let N : ℤ := Int.ceil (max R 0)
  have hbox : {p : ℤ × ℤ | ‖latticeVec p‖ ≤ R} ⊆
      ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro p hp
    have hnorm : ‖latticeVec p‖ ≤ R := hp
    have hp1_sq : (p.1 : ℝ) ^ 2 ≤ R ^ 2 := by
      have hsq : ‖latticeVec p‖ ^ 2 ≤ R ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [norm_latticeVec_sq] at hsq
      linarith [sq_nonneg (p.2 : ℝ)]
    have hp2_sq : (p.2 : ℝ) ^ 2 ≤ R ^ 2 := by
      have hsq : ‖latticeVec p‖ ^ 2 ≤ R ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [norm_latticeVec_sq] at hsq
      linarith [sq_nonneg (p.1 : ℝ)]
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hnorm
    have hp1_abs : |(p.1 : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR0]
      exact Real.sqrt_le_sqrt hp1_sq
    have hp2_abs : |(p.2 : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR0]
      exact Real.sqrt_le_sqrt hp2_sq
    have hRN : R ≤ (N : ℝ) := (le_max_left R 0).trans (Int.le_ceil (max R 0))
    have hp1 : -N ≤ p.1 ∧ p.1 ≤ N := by
      have h := abs_le.mp (hp1_abs.trans hRN)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hp2 : -N ≤ p.2 ∧ p.2 ≤ N := by
      have h := abs_le.mp (hp2_abs.trans hRN)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hp1, hp2⟩
  exact (Finset.finite_toSet _).subset hbox

/-- Circle-valued polar angle of a vector in `EuclideanSpace ℝ (Fin 2)`, defaulting to `0` at
the origin. -/
noncomputable def polarAngle2 (v : EuclideanSpace ℝ (Fin 2)) : Real.Angle :=
  Complex.arg ⟨v 0, v 1⟩

/-- Definitional unfolding of `polarAngle2`. -/
theorem polarAngle2_def (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2 v = (Complex.arg ⟨v 0, v 1⟩ : Real.Angle) :=
  rfl

/-- The polar angle of the origin is `0`. -/
@[simp]
theorem polarAngle2_zero : polarAngle2 0 = 0 := by
  have h : (⟨(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) = 0 :=
    Complex.ext (by simp) (by simp)
  rw [polarAngle2_def, h, Complex.arg_zero, Real.Angle.coe_zero]

/-- Positive scalar multiplication preserves `polarAngle2`. -/
theorem polarAngle2_smul_pos {t : ℝ} (ht : 0 < t) (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2 (t • v) = polarAngle2 v := by
  have h : (⟨(t • v) 0, (t • v) 1⟩ : ℂ) = (t : ℂ) * ⟨v 0, v 1⟩ := by
    apply Complex.ext <;> simp
  rw [polarAngle2_def, polarAngle2_def, h, Complex.arg_real_mul _ ht]

/-- `polarAngle2` coincides with `TauCeti.polarAngle` for the standard orthonormal basis
`EuclideanSpace.basisFun (Fin 2) ℝ`. -/
theorem polarAngle2_eq_polarAngle_basisFun (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2 v =
      TauCeti.polarAngle (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) v := by
  rw [polarAngle2_def, TauCeti.polarAngle_apply, EuclideanSpace.inner_basisFun_real,
    EuclideanSpace.inner_basisFun_real]

/-- Polar cosine reconstruction: `‖v‖ * Real.Angle.cos (polarAngle2 v) = v 0`. -/
theorem norm_mul_cos_polarAngle2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ * Real.Angle.cos (polarAngle2 v) = v 0 := by
  rw [polarAngle2_eq_polarAngle_basisFun,
    TauCeti.norm_mul_cos_polarAngle (EuclideanSpace.basisFun (Fin 2) ℝ) v,
    EuclideanSpace.inner_basisFun_real]

/-- Polar sine reconstruction: `‖v‖ * Real.Angle.sin (polarAngle2 v) = v 1`. -/
theorem norm_mul_sin_polarAngle2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ * Real.Angle.sin (polarAngle2 v) = v 1 := by
  rw [polarAngle2_eq_polarAngle_basisFun,
    TauCeti.norm_mul_sin_polarAngle (EuclideanSpace.basisFun (Fin 2) ℝ) v,
    EuclideanSpace.inner_basisFun_real]

private theorem continuousAt_arg_coe_angle {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ (Complex.arg w : Real.Angle)) z := by
  by_cases hslit : z ∈ Complex.slitPlane
  · exact Real.Angle.continuous_coe.continuousAt.comp (Complex.continuousAt_arg hslit)
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hslit
    have hzre : z.re < 0 := lt_of_le_of_ne hslit.1 fun h0 ↦ hz (Complex.ext h0 hslit.2)
    have hneg_slit : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl (by simpa using neg_pos.mpr hzre)
    have hcont : ContinuousAt (fun w : ℂ ↦ (Complex.arg (-w) : Real.Angle) + (π : Real.Angle)) z :=
      (Real.Angle.continuous_coe.continuousAt.comp
        ((Complex.continuousAt_arg hneg_slit).comp continuous_neg.continuousAt)).add
        continuousAt_const
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    have hneg_ne : -w ≠ 0 := neg_ne_zero.mpr hw
    have harg := Complex.arg_neg_coe_angle hneg_ne
    rw [neg_neg] at harg
    exact harg.symm

/-- The circle-valued polar angle `polarAngle2` is continuous at every nonzero vector. -/
theorem continuousAt_polarAngle2 {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ContinuousAt polarAngle2 v := by
  let toC : EuclideanSpace ℝ (Fin 2) → ℂ := fun w ↦ (w 0 : ℂ) + (w 1 : ℂ) * Complex.I
  have htoC_eq : ∀ w : EuclideanSpace ℝ (Fin 2), toC w = ⟨w 0, w 1⟩ := by
    intro w
    apply Complex.ext <;> simp [toC]
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)
  have htoC_ne : toC v ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    · simpa [toC] using congr_arg Complex.re h0
    · simpa [toC] using congr_arg Complex.im h0
  have hcomp : polarAngle2 = fun w ↦ (Complex.arg (toC w) : Real.Angle) := by
    ext w
    rw [polarAngle2_def, htoC_eq]
  rw [hcomp]
  exact (continuousAt_arg_coe_angle htoC_ne).comp htoC_cont.continuousAt

end LatticeAndAngle

/-! ### 2. Star Domains and Compactness Bounds -/

section StarDomain

/-- Star-shaped planar domain `{v ∈ ℝ² | ‖v‖ ≤ r (polarAngle2 v)}` attached to a continuous
positive radius function `r : C(Real.Angle, Set.Ioi (0 : ℝ))`. -/
def starDomain (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ‖v‖ ≤ (r (polarAngle2 v) : ℝ)}

/-- Membership characterization for `starDomain`. -/
theorem mem_starDomain_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ starDomain r ↔ ‖v‖ ≤ (r (polarAngle2 v) : ℝ) :=
  Iff.rfl

/-- The origin belongs to `starDomain r` for every positive radius function `r`. -/
theorem zero_mem_starDomain (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ starDomain r := by
  rw [mem_starDomain_iff, norm_zero]
  exact (r (polarAngle2 0)).2.le

private theorem isCompact_univ_angle : IsCompact (Set.univ : Set Real.Angle) := by
  have huniv : (Set.univ : Set Real.Angle) = ((↑) : ℝ → Real.Angle) '' Set.Icc (-π) π := by
    ext θ
    simp only [Set.mem_univ, Set.mem_image, Set.mem_Icc, true_iff]
    exact ⟨θ.toReal, ⟨(Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩,
      Real.Angle.coe_toReal θ⟩
  rw [huniv]
  exact isCompact_Icc.image Real.Angle.continuous_coe

/-- A continuous positive function `r` on the compact circle `Real.Angle` is bounded between two
positive real constants `0 < m ≤ r θ ≤ M`. -/
theorem exists_pos_bounds_starRadius (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ θ : Real.Angle, m ≤ (r θ : ℝ) ∧ (r θ : ℝ) ≤ M := by
  let f : Real.Angle → ℝ := fun θ ↦ (r θ : ℝ)
  have hf_cont : Continuous f := continuous_subtype_val.comp r.continuous
  obtain ⟨θmin, -, hmin⟩ :=
    isCompact_univ_angle.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  obtain ⟨θmax, -, hmax⟩ :=
    isCompact_univ_angle.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  refine ⟨f θmin, f θmax, (r θmin).2, (r θmax).2, fun θ ↦ ⟨?_, ?_⟩⟩
  · exact hmin (Set.mem_univ θ)
  · exact hmax (Set.mem_univ θ)

/-- Membership in a positive dilation `t • starDomain r` holds if and only if
`‖v‖ ≤ t * (r (polarAngle2 v) : ℝ)`. -/
theorem mem_smul_starDomain_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (ht : 0 < t)
    {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ t • starDomain r ↔ ‖v‖ ≤ t * (r (polarAngle2 v) : ℝ) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_starDomain_iff] at hw
    rw [norm_smul, Real.norm_of_nonneg ht.le, polarAngle2_smul_pos ht w]
    exact mul_le_mul_of_nonneg_left hw ht.le
  · intro hv
    refine ⟨t⁻¹ • v, ?_, ?_⟩
    · rw [mem_starDomain_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        polarAngle2_smul_pos (inv_pos.mpr ht) v]
      calc t⁻¹ * ‖v‖ ≤ t⁻¹ * (t * (r (polarAngle2 v) : ℝ)) :=
            mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ht.le)
        _ = (r (polarAngle2 v) : ℝ) := by field_simp
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- For every `t > 0`, the dilated star domain `t • starDomain r` is closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_smul_starDomain (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (ht : 0 < t) :
    IsClosed (t • starDomain r) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  simp only [Set.mem_compl_iff, mem_smul_starDomain_iff r ht, not_le] at hv
  have hv0 : v ≠ 0 := by
    intro h0
    subst h0
    simp only [norm_zero] at hv
    linarith [mul_pos ht (r (polarAngle2 0)).2]
  have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ‖w‖ - t * (r (polarAngle2 w) : ℝ)) v :=
    continuous_norm.continuousAt.sub
      (continuousAt_const.mul ((continuous_subtype_val.continuousAt.comp
        (r.continuous.continuousAt)).comp (continuousAt_polarAngle2 hv0)))
  have hpos : 0 < ‖v‖ - t * (r (polarAngle2 v) : ℝ) := sub_pos.mpr hv
  filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with w hw
  simp only [Set.mem_compl_iff, mem_smul_starDomain_iff r ht, not_le]
  exact sub_pos.mp hw

/-- For every `t > 0`, the interior of `t • starDomain r` is
`{v | ‖v‖ < t * (r (polarAngle2 v) : ℝ)}`. -/
theorem interior_smul_starDomain (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (ht : 0 < t) :
    interior (t • starDomain r) = {v | ‖v‖ < t * (r (polarAngle2 v) : ℝ)} := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | ‖v‖ < t * (r (polarAngle2 v) : ℝ)}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      obtain ⟨m, _, hm, _, hbd⟩ := exists_pos_bounds_starRadius r
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (mul_pos ht hm)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw.trans_le (mul_le_mul_of_nonneg_left (hbd (polarAngle2 w)).1 ht.le)
    · have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
          t * (r (polarAngle2 w) : ℝ) - ‖w‖) v :=
        (continuousAt_const.mul ((continuous_subtype_val.continuousAt.comp
          (r.continuous.continuousAt)).comp (continuousAt_polarAngle2 hv0))).sub
          continuous_norm.continuousAt
      have hpos : 0 < t * (r (polarAngle2 v) : ℝ) - ‖v‖ := sub_pos.mpr hv
      filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with w hw
      exact sub_pos.mp hw
  have hU_sub : U ⊆ t • starDomain r := fun w hw ↦
    (mem_smul_starDomain_iff r ht).mpr (le_of_lt hw)
  apply Set.Subset.antisymm
  · intro v hv
    have hv_mem : ‖v‖ ≤ t * (r (polarAngle2 v) : ℝ) :=
      (mem_smul_starDomain_iff r ht).mp (interior_subset hv)
    rcases lt_or_eq_of_le hv_mem with hlt | heq
    · exact hlt
    · exfalso
      have hv0 : v ≠ 0 := by
        intro h0
        subst h0
        simp only [norm_zero] at heq
        linarith [mul_pos ht (r (polarAngle2 0)).2]
      have htend : Tendsto (fun ε : ℝ ↦ (1 + ε) • v) (𝓝[>] 0) (𝓝 v) := by
        have h : Tendsto (fun ε : ℝ ↦ (1 + ε) • v) (𝓝 0) (𝓝 ((1 + (0 : ℝ)) • v)) :=
          ((continuous_const.add continuous_id).smul continuous_const).continuousAt.tendsto
        rw [add_zero, one_smul] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hev := htend.eventually (isOpen_interior.mem_nhds hv)
      obtain ⟨ε, hεmem, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hε_in : (1 + ε) • v ∈ t • starDomain r := interior_subset hεmem
      rw [mem_smul_starDomain_iff r ht, norm_smul, Real.norm_of_nonneg (by linarith),
        polarAngle2_smul_pos (by linarith) v, heq] at hε_in
      have hprod_pos : 0 < t * (r (polarAngle2 v) : ℝ) := mul_pos ht (r (polarAngle2 v)).2
      nlinarith
  · exact interior_maximal hU_sub hU_open

/-- For every `t > 0`, a vector `v` lies on the frontier `frontier (t • starDomain r)` if and only
if `‖v‖ = t * (r (polarAngle2 v) : ℝ)`. -/
theorem mem_frontier_smul_starDomain_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ}
    (ht : 0 < t) {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ frontier (t • starDomain r) ↔ ‖v‖ = t * (r (polarAngle2 v) : ℝ) := by
  rw [frontier, (isClosed_smul_starDomain r ht).closure_eq, interior_smul_starDomain r ht]
  simp only [Set.mem_sdiff, mem_smul_starDomain_iff r ht, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

end StarDomain

/-! ### 3. Ray Parameter and Hlawka Zeta Function -/

section RayParamAndZeta

/-- Geometric ray parameter `t(m, n) = inf {t > 0 | latticeVec (m, n) ∈ t • starDomain r}` of
an integer lattice point with respect to the star domain `starDomain r`. -/
noncomputable def rayParam (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (p : ℤ × ℤ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ latticeVec p ∈ t • starDomain r}

/-- Definitional unfolding of `rayParam`. -/
theorem rayParam_def (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (p : ℤ × ℤ) :
    rayParam r p = sInf {t : ℝ | 0 < t ∧ latticeVec p ∈ t • starDomain r} :=
  rfl

/-- At the origin `(0, 0)`, the ray parameter vanishes. -/
@[simp]
theorem rayParam_zero (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : rayParam r 0 = 0 := by
  have hset : {t : ℝ | 0 < t ∧ latticeVec 0 ∈ t • starDomain r} = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp, latticeVec_zero]
    intro ht
    rw [mem_smul_starDomain_iff r ht, norm_zero]
    exact mul_nonneg ht.le (r (polarAngle2 0)).2.le
  rw [rayParam_def, hset]
  refine le_antisymm ?_ (le_csInf Set.nonempty_Ioi fun _ (ht : 0 < _) ↦ ht.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  simpa using csInf_le (⟨0, fun _ (ht : 0 < _) ↦ ht.le⟩ : BddBelow (Set.Ioi (0 : ℝ)))
    (Set.mem_Ioi.mpr hε)

/-- For every nonzero lattice point `p ≠ 0`, `rayParam r p` attains the minimum of
`{t > 0 | latticeVec p ∈ t • starDomain r}`. -/
theorem isLeast_rayParam (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {p : ℤ × ℤ} (hp : p ≠ 0) :
    IsLeast {t : ℝ | 0 < t ∧ latticeVec p ∈ t • starDomain r} (rayParam r p) := by
  let t₀ : ℝ := ‖latticeVec p‖ / (r (polarAngle2 (latticeVec p)) : ℝ)
  have hpv : latticeVec p ≠ 0 := fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h)
  have hnorm_pos : 0 < ‖latticeVec p‖ := norm_pos_iff.mpr hpv
  have hr_pos : 0 < (r (polarAngle2 (latticeVec p)) : ℝ) := (r (polarAngle2 (latticeVec p))).2
  have ht₀_pos : 0 < t₀ := div_pos hnorm_pos hr_pos
  have hleast : IsLeast {t : ℝ | 0 < t ∧ latticeVec p ∈ t • starDomain r} t₀ := by
    refine ⟨⟨ht₀_pos, ?_⟩, ?_⟩
    · rw [mem_smul_starDomain_iff r ht₀_pos]
      simp [t₀, div_mul_cancel₀ _ hr_pos.ne']
    · rintro t ⟨ht, hmem⟩
      rw [mem_smul_starDomain_iff r ht] at hmem
      exact (div_le_iff₀ hr_pos).mpr hmem
  rwa [← hleast.csInf_eq] at hleast

/-- For every nonzero lattice point `p ≠ 0`, `0 < rayParam r p`. -/
theorem rayParam_pos (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {p : ℤ × ℤ} (hp : p ≠ 0) :
    0 < rayParam r p :=
  (isLeast_rayParam r hp).1.1

/-- Explicit norm-quotient formula `rayParam r p = ‖latticeVec p‖ / r (polarAngle2 (latticeVec p))`
for `p ≠ 0`. -/
theorem rayParam_eq_norm_div (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {p : ℤ × ℤ} (hp : p ≠ 0) :
    rayParam r p = ‖latticeVec p‖ / (r (polarAngle2 (latticeVec p)) : ℝ) := by
  have hpv : latticeVec p ≠ 0 := fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h)
  have hnorm_pos : 0 < ‖latticeVec p‖ := norm_pos_iff.mpr hpv
  have hr_pos : 0 < (r (polarAngle2 (latticeVec p)) : ℝ) := (r (polarAngle2 (latticeVec p))).2
  let t₀ : ℝ := ‖latticeVec p‖ / (r (polarAngle2 (latticeVec p)) : ℝ)
  have ht₀_pos : 0 < t₀ := div_pos hnorm_pos hr_pos
  have hmem : t₀ ∈ {t : ℝ | 0 < t ∧ latticeVec p ∈ t • starDomain r} := by
    refine ⟨ht₀_pos, ?_⟩
    rw [mem_smul_starDomain_iff r ht₀_pos]
    simp [t₀, div_mul_cancel₀ _ hr_pos.ne']
  have hle1 : rayParam r p ≤ t₀ := (isLeast_rayParam r hp).2 hmem
  have hle2 : t₀ ≤ rayParam r p := by
    have hmem_ray := (isLeast_rayParam r hp).1
    have hmem_smul := hmem_ray.2
    rw [mem_smul_starDomain_iff r hmem_ray.1] at hmem_smul
    exact (div_le_iff₀ hr_pos).mpr hmem_smul
  exact le_antisymm hle1 hle2

/-- Explicit coordinate formula for `rayParam r p` when `p ≠ 0`. -/
theorem rayParam_eq_sqrt_div (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {p : ℤ × ℤ} (hp : p ≠ 0) :
    rayParam r p =
      Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / (r (polarAngle2 (latticeVec p)) : ℝ) := by
  rw [rayParam_eq_norm_div r hp, norm_latticeVec]

/-- For `p ≠ 0` and `t > 0`, `latticeVec p ∈ t • starDomain r` iff `rayParam r p ≤ t`. -/
theorem latticeVec_mem_smul_starDomain_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {p : ℤ × ℤ}
    (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    latticeVec p ∈ t • starDomain r ↔ rayParam r p ≤ t := by
  have hr_pos : 0 < (r (polarAngle2 (latticeVec p)) : ℝ) := (r (polarAngle2 (latticeVec p))).2
  rw [mem_smul_starDomain_iff r ht, rayParam_eq_norm_div r hp, div_le_iff₀ hr_pos]

/-- For `p ≠ 0` and `t > 0`, `latticeVec p ∈ frontier (t • starDomain r)` iff
`rayParam r p = t`. -/
theorem latticeVec_mem_frontier_smul_starDomain_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {p : ℤ × ℤ} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    latticeVec p ∈ frontier (t • starDomain r) ↔ rayParam r p = t := by
  have hr_pos : 0 < (r (polarAngle2 (latticeVec p)) : ℝ) := (r (polarAngle2 (latticeVec p))).2
  rw [mem_frontier_smul_starDomain_iff r ht, rayParam_eq_norm_div r hp, div_eq_iff hr_pos.ne']

/-- The **Hlawka zeta function** attached to a continuous positive radial profile
`r : C(Real.Angle, Set.Ioi (0 : ℝ))`:
`hlawkaZeta r s = ∑' p : ℤ × ℤ, if p = 0 then 0 else ((rayParam r p : ℝ) : ℂ) ^ (-2 * s)`. -/
noncomputable def hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if p = 0 then 0 else ((rayParam r p : ℝ) : ℂ) ^ (-2 * s)

/-- Definitional unfolding of `hlawkaZeta` as a function of `s`. -/
theorem hlawkaZeta_def (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    hlawkaZeta r =
      fun s : ℂ ↦ ∑' p : ℤ × ℤ, if p = 0 then 0 else ((rayParam r p : ℝ) : ℂ) ^ (-2 * s) :=
  rfl

/-- Pointwise defining formula of `hlawkaZeta`. -/
theorem hlawkaZeta_apply (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    hlawkaZeta r s = ∑' p : ℤ × ℤ, if p = 0 then 0 else ((rayParam r p : ℝ) : ℂ) ^ (-2 * s) :=
  rfl

/-- Subtype form of `hlawkaZeta`, summing directly over `{p : ℤ × ℤ // p ≠ 0}`. -/
theorem hlawkaZeta_eq_subtype (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    hlawkaZeta r s = ∑' p : {p : ℤ × ℤ // p ≠ 0}, ((rayParam r p.1 : ℝ) : ℂ) ^ (-2 * s) := by
  symm
  change (∑' p : ({p : ℤ × ℤ | p ≠ 0} : Set (ℤ × ℤ)), ((rayParam r p.1 : ℝ) : ℂ) ^ (-2 * s)) =
    hlawkaZeta r s
  rw [tsum_subtype {p : ℤ × ℤ | p ≠ 0}
    (fun p : ℤ × ℤ ↦ ((rayParam r p : ℝ) : ℂ) ^ (-2 * s)), hlawkaZeta_apply]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p = 0
  · simp [hp]
  · simp [Set.indicator_of_mem, hp]

private theorem rayParam_cpow_neg_two_mul (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {p : ℤ × ℤ} (hp : p ≠ 0) (s : ℂ) :
    ((rayParam r p : ℝ) : ℂ) ^ (-2 * s) =
      ((r (polarAngle2 (latticeVec p)) : ℝ) : ℂ) ^ (2 * s) /
        (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ s := by
  have hpv : latticeVec p ≠ 0 := fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h)
  have hx_pos : 0 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    rw [← norm_latticeVec_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hpv)
  have ha_pos : 0 < Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := Real.sqrt_pos.mpr hx_pos
  have hb_pos : 0 < (r (polarAngle2 (latticeVec p)) : ℝ) := (r (polarAngle2 (latticeVec p))).2
  have hab_pos : 0 < Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) /
      (r (polarAngle2 (latticeVec p)) : ℝ) := div_pos ha_pos hb_pos
  rw [rayParam_eq_sqrt_div r hp]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
  rw [← Complex.exp_sub]
  congr 1
  rw [← Complex.ofReal_log hab_pos.le, ← Complex.ofReal_log hb_pos.le,
    ← Complex.ofReal_log hx_pos.le, Real.log_div ha_pos.ne' hb_pos.ne',
    Real.log_sqrt hx_pos.le]
  push_cast
  ring

/-- Polar series representation of `hlawkaZeta r s`. -/
theorem hlawkaZeta_eq_polar_tsum (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    hlawkaZeta r s =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        ((r (polarAngle2 (latticeVec p.1)) : ℝ) : ℂ) ^ (2 * s) /
          (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ s := by
  rw [hlawkaZeta_eq_subtype]
  exact tsum_congr fun p ↦ rayParam_cpow_neg_two_mul r p.2 s

end RayParamAndZeta

/-! ### 4. Discreteness, Ordered Frequency Sequence, and $t$-Dirichlet Series -/

section DiscretenessAndSeries

/-- Range of positive ray parameters `{rayParam r p | p ≠ (0, 0)} ⊆ ℝ`. -/
noncomputable def rayParamRange (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : Set ℝ :=
  Set.range fun p : {p : ℤ × ℤ // p ≠ 0} ↦ rayParam r p.1

/-- Every element of `rayParamRange r` is strictly positive. -/
theorem rayParamRange_subset_Ioi (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    rayParamRange r ⊆ Set.Ioi (0 : ℝ) := by
  rintro x ⟨p, rfl⟩
  exact rayParam_pos r p.2

/-- Every element of `rayParamRange r` is nonnegative. -/
theorem rayParamRange_subset_Ici (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    rayParamRange r ⊆ Set.Ici (0 : ℝ) :=
  (rayParamRange_subset_Ioi r).trans Set.Ioi_subset_Ici_self

/-- The set `rayParamRange r` is infinite. -/
theorem infinite_rayParamRange (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    (rayParamRange r).Infinite := by
  let f : ℕ → ℝ := fun n ↦ rayParam r ((n + 1 : ℤ), 0)
  have hne : ∀ n : ℕ, (((n + 1 : ℤ), (0 : ℤ)) : ℤ × ℤ) ≠ 0 := by
    intro n h
    have h0 : (n : ℤ) + 1 = 0 := congr_arg Prod.fst h
    omega
  have hf_mem : ∀ n : ℕ, f n ∈ rayParamRange r := fun n ↦ ⟨⟨((n + 1 : ℤ), 0), hne n⟩, rfl⟩
  have hf_eq : ∀ n : ℕ, f n = ((n + 1 : ℝ) / (r 0 : ℝ)) := by
    intro n
    have hp := hne n
    have hvec : latticeVec (((n + 1 : ℤ), (0 : ℤ))) =
        WithLp.toLp 2 ![((n + 1 : ℕ) : ℝ), 0] := by
      ext i
      fin_cases i <;> simp
    have hang : polarAngle2 (latticeVec ((n + 1 : ℤ), (0 : ℤ))) = 0 := by
      have hc : (⟨(latticeVec ((n + 1 : ℤ), (0 : ℤ))) 0,
          (latticeVec ((n + 1 : ℤ), (0 : ℤ))) 1⟩ : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hvec]
      rw [polarAngle2_def, hc, Complex.arg_ofReal_of_nonneg (by positivity), Real.Angle.coe_zero]
    rw [show f n = rayParam r ((n + 1 : ℤ), 0) from rfl, rayParam_eq_sqrt_div r hp, hang]
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp [Real.sqrt_sq hpos]
  have hf_inj : Function.Injective f := by
    intro m n hmn
    rw [hf_eq m, hf_eq n] at hmn
    have hr0 : (r 0 : ℝ) ≠ 0 := (r 0).2.ne'
    have hcast : (m : ℝ) + 1 = (n : ℝ) + 1 := (div_left_inj₀ hr0).mp hmn
    exact Nat.cast_injective (add_right_cancel hcast)
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- For any bound `B : ℝ`, the initial segment `rayParamRange r ∩ Set.Iic B` is finite. -/
theorem finite_inter_Iic_rayParamRange (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (B : ℝ) :
    (rayParamRange r ∩ Set.Iic B).Finite := by
  obtain ⟨_, M, _, _, hbd⟩ := exists_pos_bounds_starRadius r
  have hsub : rayParamRange r ∩ Set.Iic B ⊆
      (fun p : ℤ × ℤ ↦ rayParam r p) '' {p : ℤ × ℤ | ‖latticeVec p‖ ≤ max B 0 * M} := by
    rintro x ⟨⟨p, rfl⟩, hxB⟩
    refine ⟨p.1, ?_, rfl⟩
    have hray : rayParam r p.1 ≤ B := hxB
    have hray_pos : 0 < rayParam r p.1 := rayParam_pos r p.2
    have hB0 : 0 ≤ B := hray_pos.le.trans hray
    have hnorm : ‖latticeVec p.1‖ = rayParam r p.1 * (r (polarAngle2 (latticeVec p.1)) : ℝ) := by
      rw [rayParam_eq_norm_div r p.2, div_mul_cancel₀ _ (r (polarAngle2 (latticeVec p.1))).2.ne']
    have hrM : (r (polarAngle2 (latticeVec p.1)) : ℝ) ≤ M := (hbd _).2
    rw [Set.mem_ofPred_eq, hnorm, max_eq_left hB0]
    exact mul_le_mul hray hrM (r _).2.le hB0
  exact ((finite_latticeVec_norm_le (max B 0 * M)).image _).subset hsub

/-- The set `rayParamRange r` has no accumulation points in `Set.Ici (0 : ℝ)`. -/
theorem no_accPt_rayParamRange (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 (rayParamRange r)) := by
  intro x _ hacc
  let F : Set ℝ := (rayParamRange r ∩ Set.Iic (x + 1)) \ {x}
  have hF_fin : F.Finite := (finite_inter_Iic_rayParamRange r (x + 1)).sdiff
  have hU_mem : Set.Iio (x + 1) ∩ Fᶜ ∈ 𝓝 x :=
    Filter.inter_mem (Iio_mem_nhds (lt_add_one x))
      (hF_fin.isClosed.isOpen_compl.mem_nhds fun hx ↦ hx.2 rfl)
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hy_mem⟩, hy_ne⟩ := accPt_iff_nhds.mp hacc _ hU_mem
  exact hy2 ⟨⟨hy_mem, hy1.le⟩, hy_ne⟩

/-- Any nonempty subset of `[0, ∞)` with no accumulation points in `[0, ∞)` has a least element,
and if it is infinite it admits a strictly increasing enumeration `ℕ ≃o S`. -/
theorem least_and_orderIso_of_no_accPt_Ici {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hne : S.Nonempty) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    (∃ m ∈ S, ∀ y ∈ S, m ≤ y) ∧
      (S.Infinite → ∃ e : ℕ ≃o S, StrictMono (fun n : ℕ ↦ (e n : ℝ)) ∧
        Set.range (fun n : ℕ ↦ (e n : ℝ)) = S) :=
  ⟨Real.exists_least_of_no_accPt_Ici hS0 hne hacc, fun hinf ↦
    ⟨Real.orderIsoNatOfNoAccPtIci hS0 hinf hacc,
      Real.coe_orderIsoNatOfNoAccPtIci_strictMono hS0 hinf hacc,
      Real.range_coe_orderIsoNatOfNoAccPtIci hS0 hinf hacc⟩⟩

/-- Canonical strictly increasing enumeration `tSeq r : ℕ → ℝ` of `rayParamRange r`. -/
noncomputable def tSeq (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) : ℝ :=
  (Real.orderIsoNatOfNoAccPtIci (rayParamRange_subset_Ici r) (infinite_rayParamRange r)
    (no_accPt_rayParamRange r) k : ℝ)

/-- `tSeq r` is strictly increasing. -/
theorem tSeq_strictMono (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : StrictMono (tSeq r) :=
  Real.coe_orderIsoNatOfNoAccPtIci_strictMono (rayParamRange_subset_Ici r)
    (infinite_rayParamRange r) (no_accPt_rayParamRange r)

/-- `tSeq r` is injective. -/
theorem tSeq_injective (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : Function.Injective (tSeq r) :=
  (tSeq_strictMono r).injective

/-- The range of `tSeq r` equals `rayParamRange r`. -/
theorem range_tSeq (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    Set.range (tSeq r) = rayParamRange r :=
  Real.range_coe_orderIsoNatOfNoAccPtIci (rayParamRange_subset_Ici r)
    (infinite_rayParamRange r) (no_accPt_rayParamRange r)

/-- Every value `tSeq r k` belongs to `rayParamRange r`. -/
theorem tSeq_mem_rayParamRange (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) :
    tSeq r k ∈ rayParamRange r := by
  rw [← range_tSeq r]
  exact Set.mem_range_self k

/-- Every frequency `tSeq r k` is strictly positive. -/
theorem tSeq_pos (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) : 0 < tSeq r k :=
  rayParamRange_subset_Ioi r (tSeq_mem_rayParamRange r k)

/-- The sequence `tSeq r` tends to `+∞`. -/
theorem tendsto_tSeq_atTop (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    Tendsto (tSeq r) atTop atTop :=
  Real.tendsto_coe_orderIsoNatOfNoAccPtIci_atTop (rayParamRange_subset_Ici r)
    (infinite_rayParamRange r) (no_accPt_rayParamRange r)

/-- For every `t : ℝ`, only finitely many nonzero lattice points lie on the frontier of
`t • starDomain r`. -/
theorem finite_boundaryLattice (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (t : ℝ) :
    {p : ℤ × ℤ | p ≠ 0 ∧ latticeVec p ∈ frontier (t • starDomain r)}.Finite := by
  obtain ⟨_, M, _, _, hbd⟩ := exists_pos_bounds_starRadius r
  have hsub_ball :
      t • starDomain r ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|t| * M) := by
    rintro v ⟨w, hw, rfl⟩
    rw [mem_starDomain_iff] at hw
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw.trans (hbd (polarAngle2 w)).2) (abs_nonneg t)
  have hcl : closure (t • starDomain r) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|t| * M) :=
    closure_minimal hsub_ball Metric.isClosed_closedBall
  have hsub : {p : ℤ × ℤ | p ≠ 0 ∧ latticeVec p ∈ frontier (t • starDomain r)} ⊆
      {p : ℤ × ℤ | ‖latticeVec p‖ ≤ |t| * M} := by
    intro p hp
    have hball := hcl hp.2.1
    rwa [Metric.mem_closedBall, dist_zero_right] at hball
  exact (finite_latticeVec_norm_le (|t| * M)).subset hsub

/-- Finite set of nonzero lattice points lying on `frontier (t • starDomain r)`. -/
noncomputable def boundaryLatticeFinset (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (t : ℝ) :
    Finset (ℤ × ℤ) :=
  (finite_boundaryLattice r t).toFinset

/-- Membership characterization for `boundaryLatticeFinset`. -/
@[simp]
theorem mem_boundaryLatticeFinset (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} {p : ℤ × ℤ} :
    p ∈ boundaryLatticeFinset r t ↔ p ≠ 0 ∧ latticeVec p ∈ frontier (t • starDomain r) :=
  (finite_boundaryLattice r t).mem_toFinset

/-- For `t > 0`, `p ∈ boundaryLatticeFinset r t` if and only if `p ≠ 0` and `rayParam r p = t`. -/
theorem mem_boundaryLatticeFinset_iff_rayParam_eq (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {t : ℝ} (ht : 0 < t) {p : ℤ × ℤ} :
    p ∈ boundaryLatticeFinset r t ↔ p ≠ 0 ∧ rayParam r p = t := by
  rw [mem_boundaryLatticeFinset]
  constructor
  · rintro ⟨hp, hfr⟩
    exact ⟨hp, (latticeVec_mem_frontier_smul_starDomain_iff r hp ht).mp hfr⟩
  · rintro ⟨hp, hray⟩
    exact ⟨hp, (latticeVec_mem_frontier_smul_starDomain_iff r hp ht).mpr hray⟩

/-- Multiplicity `aSeq r k` of nonzero lattice points on `frontier (tSeq r k • starDomain r)`. -/
noncomputable def aSeq (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) : ℕ :=
  (boundaryLatticeFinset r (tSeq r k)).card

/-- Definitional unfolding of `aSeq r` as a function of `k`. -/
theorem aSeq_def (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    aSeq r = fun k ↦ (boundaryLatticeFinset r (tSeq r k)).card :=
  rfl

/-- Pointwise defining formula of `aSeq r k`. -/
theorem aSeq_apply (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) :
    aSeq r k = (boundaryLatticeFinset r (tSeq r k)).card :=
  rfl

/-- `aSeq r k` equals the cardinality of `{p : ℤ × ℤ // p ≠ 0 ∧ rayParam r p = tSeq r k}`. -/
theorem aSeq_eq_card_rayParam (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) :
    aSeq r k = Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ rayParam r p = tSeq r k} := by
  have he : {p : ℤ × ℤ // p ≠ 0 ∧ rayParam r p = tSeq r k} ≃
      boundaryLatticeFinset r (tSeq r k) :=
    Equiv.subtypeEquivRight fun p ↦
      (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r k)).symm
  rw [aSeq_apply, ← Fintype.card_coe (boundaryLatticeFinset r (tSeq r k)),
    ← Nat.card_eq_fintype_card, Nat.card_congr he]

/-- Every `aSeq r k` is at least `1`, since `tSeq r k` lies in `rayParamRange r`. -/
theorem one_le_aSeq (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) : 1 ≤ aSeq r k := by
  obtain ⟨p, hp⟩ := tSeq_mem_rayParamRange r k
  have hmem : p.1 ∈ boundaryLatticeFinset r (tSeq r k) :=
    (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r k)).mpr ⟨p.2, hp⟩
  exact Finset.card_pos.mpr ⟨p.1, hmem⟩

/-- Every `aSeq r k` is strictly positive. -/
theorem aSeq_pos (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) : 0 < aSeq r k :=
  one_le_aSeq r k

end DiscretenessAndSeries

/-! ### 5. Absolute Convergence and Generalized $t$-Dirichlet Series -/

section ConvergenceAndDirichlet

private theorem norm_finTwo_le_norm_latticeVec (p : ℤ × ℤ) :
    ‖![p.1, p.2]‖ ≤ ‖latticeVec p‖ := by
  have h0 : ((p.1).natAbs : ℝ) ≤ ‖latticeVec p‖ := by
    have hsq : ((p.1).natAbs : ℝ) ^ 2 ≤ ‖latticeVec p‖ ^ 2 := by
      rw [norm_latticeVec_sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
      linarith [sq_nonneg (p.2 : ℝ)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h1 : ((p.2).natAbs : ℝ) ≤ ‖latticeVec p‖ := by
    have hsq : ((p.2).natAbs : ℝ) ^ 2 ≤ ‖latticeVec p‖ ^ 2 := by
      rw [norm_latticeVec_sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
      linarith [sq_nonneg (p.1 : ℝ)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_max, max_le_iff]
  exact ⟨h0, h1⟩

private theorem norm_finTwo_pos_of_ne_zero {p : ℤ × ℤ} (hp : p ≠ 0) :
    0 < ‖![p.1, p.2]‖ := by
  rw [norm_pos_iff]
  intro h0
  apply hp
  ext
  · simpa using congr_fun h0 0
  · simpa using congr_fun h0 1

/-- The Hlawka zeta series converges absolutely for `1 < s.re`, independently of `r`. -/
theorem summable_norm_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun p : ℤ × ℤ ↦
      ‖if p = 0 then (0 : ℂ) else ((rayParam r p : ℝ) : ℂ) ^ (-2 * s)‖ := by
  obtain ⟨_, M, _, hM_pos, hbd⟩ := exists_pos_bounds_starRadius r
  have hk : 2 < 2 * s.re := by linarith
  have hs_pos : 0 < 2 * s.re := by linarith
  have heis : Summable fun p : ℤ × ℤ ↦ M ^ (2 * s.re) * ‖![p.1, p.2]‖ ^ (-(2 * s.re)) := by
    have h1 := (EisensteinSeries.summable_one_div_norm_rpow hk).comp_injective
      (finTwoArrowEquiv ℤ).symm.injective
    change Summable fun p : ℤ × ℤ ↦ ‖![p.1, p.2]‖ ^ (-(2 * s.re)) at h1
    exact h1.mul_left (M ^ (2 * s.re))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) heis
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [ite_eq_right hp]
    have hray_pos : 0 < rayParam r p := rayParam_pos r hp
    have hnorm : ‖((rayParam r p : ℝ) : ℂ) ^ (-2 * s)‖ = (rayParam r p) ^ (-2 * s.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hray_pos]
      simp
    have hlat_pos : 0 < ‖latticeVec p‖ :=
      norm_pos_iff.mpr fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h)
    have hr_pos : 0 < (r (polarAngle2 (latticeVec p)) : ℝ) := (r (polarAngle2 (latticeVec p))).2
    have hr_le : (r (polarAngle2 (latticeVec p)) : ℝ) ≤ M := (hbd _).2
    have hpow_r : (r (polarAngle2 (latticeVec p)) : ℝ) ^ (2 * s.re) ≤ M ^ (2 * s.re) :=
      Real.rpow_le_rpow hr_pos.le hr_le hs_pos.le
    have hpow_n : ‖latticeVec p‖ ^ (-(2 * s.re)) ≤ ‖![p.1, p.2]‖ ^ (-(2 * s.re)) :=
      Real.rpow_le_rpow_of_nonpos (norm_finTwo_pos_of_ne_zero hp)
        (norm_finTwo_le_norm_latticeVec p) (by linarith)
    rw [hnorm, rayParam_eq_norm_div r hp, neg_mul 2 s.re,
      Real.rpow_neg (div_nonneg hlat_pos.le hr_pos.le),
      Real.div_rpow hlat_pos.le hr_pos.le, inv_div, div_eq_mul_inv,
      ← Real.rpow_neg hlat_pos.le]
    exact mul_le_mul hpow_r hpow_n (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg hM_pos.le _)

/-- The Hlawka zeta series is summable on `ℤ × ℤ` for `1 < s.re`. -/
theorem summable_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : ℤ × ℤ ↦
      if p = 0 then (0 : ℂ) else ((rayParam r p : ℝ) : ℂ) ^ (-2 * s) :=
  Summable.of_norm (summable_norm_hlawkaZeta r hs)

/-- Subtype summability of `hlawkaZeta r s` over `{p : ℤ × ℤ // p ≠ 0}` for `1 < s.re`. -/
theorem summable_hlawkaZeta_subtype (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦ ((rayParam r p.1 : ℝ) : ℂ) ^ (-2 * s) := by
  have h := (summable_hlawkaZeta r hs).subtype (fun p : ℤ × ℤ ↦ p ≠ 0)
  refine h.congr fun p ↦ ?_
  exact ite_eq_right p.2

private noncomputable def fiberIndex (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (p : {p : ℤ × ℤ // p ≠ 0}) : ℕ :=
  (Real.orderIsoNatOfNoAccPtIci (rayParamRange_subset_Ici r) (infinite_rayParamRange r)
    (no_accPt_rayParamRange r)).symm ⟨rayParam r p.1, ⟨p, rfl⟩⟩

private theorem fiberIndex_eq_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (p : {p : ℤ × ℤ // p ≠ 0}) (k : ℕ) :
    fiberIndex r p = k ↔ rayParam r p.1 = tSeq r k := by
  let e := Real.orderIsoNatOfNoAccPtIci (rayParamRange_subset_Ici r) (infinite_rayParamRange r)
    (no_accPt_rayParamRange r)
  change e.symm ⟨rayParam r p.1, ⟨p, rfl⟩⟩ = k ↔ rayParam r p.1 = (e k : ℝ)
  constructor
  · intro hk
    have hk' := congr_arg e hk
    rw [e.apply_symm_apply] at hk'
    exact congr_arg Subtype.val hk'
  · intro hk
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hk

private noncomputable def fiberEquivBoundary (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) :
    (fiberIndex r ⁻¹' {k}) ≃ boundaryLatticeFinset r (tSeq r k) where
  toFun q := ⟨q.1.1, (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r k)).mpr
    ⟨q.1.2, (fiberIndex_eq_iff r q.1 k).mp q.2⟩⟩
  invFun p := ⟨⟨p.1, ((mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r k)).mp p.2).1⟩,
    (fiberIndex_eq_iff r _ k).mpr
      ((mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r k)).mp p.2).2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem fiber_tsum_eq (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) (k : ℕ) :
    (∑' p : fiberIndex r ⁻¹' {k}, ((rayParam r p.1.1 : ℝ) : ℂ) ^ (-2 * s)) =
      (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)) := by
  have heq : ∀ p : fiberIndex r ⁻¹' {k},
      ((rayParam r p.1.1 : ℝ) : ℂ) ^ (-2 * s) = ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)) := by
    intro p
    rw [(fiberIndex_eq_iff r p.1 k).mp p.2]
    congr 1
    ring
  rw [tsum_congr heq, Equiv.tsum_eq (fiberEquivBoundary r k)
    (fun _ ↦ ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)))]
  rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    aSeq_apply]

/-- For `1 < s.re`, the Hlawka zeta function agrees with the generalized `t`-Dirichlet series
`LSeries.tDirichletSeries (fun k ↦ (aSeq r k : ℂ)) (tSeq r) (2 * s)`. -/
theorem hlawkaZeta_eq_tDirichletSeries (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    hlawkaZeta r s = LSeries.tDirichletSeries (fun k ↦ (aSeq r k : ℂ)) (tSeq r) (2 * s) := by
  have hsum := summable_hlawkaZeta_subtype r hs
  have hfib := hsum.hasSum.tsum_fiberwise (fiberIndex r)
  have hfib' : HasSum (fun k : ℕ ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)))
      (hlawkaZeta r s) := by
    rw [← hlawkaZeta_eq_subtype r s] at hfib
    refine hfib.congr_fun fun k ↦ ?_
    exact (fiber_tsum_eq r s k).symm
  rw [LSeries.tDirichletSeries_apply]
  exact hfib'.tsum_eq.symm

/-- The generalized `t`-Dirichlet series representing `hlawkaZeta r s` is summable for
`1 < s.re`. -/
theorem summable_tDirichletSeries_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun k : ℕ ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)) := by
  have hsum := summable_hlawkaZeta_subtype r hs
  have hfib := hsum.hasSum.tsum_fiberwise (fiberIndex r)
  exact hfib.summable.congr fun k ↦ fiber_tsum_eq r s k

/-- Absolute summability of the generalized `t`-Dirichlet series terms of `hlawkaZeta r s`
for `1 < s.re`. -/
theorem summable_norm_tDirichletSeries_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun k : ℕ ↦ ‖(aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s))‖ := by
  have hre : (1 : ℝ) < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsum := summable_tDirichletSeries_hlawkaZeta r hre
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hsum.norm.congr fun _ ↦ rfl)
  simp [Complex.norm_cpow_eq_rpow_re_of_pos (tSeq_pos r k)]

end ConvergenceAndDirichlet

/-! ### 6. Unit-Circle Benchmark Witness -/

section UnitCircleWitness

/-- Constant unit radius function `θ ↦ 1` on `Real.Angle`, whose star domain is the closed
unit disk. -/
noncomputable def unitCircleRadius : C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ContinuousMap.const Real.Angle ⟨1, zero_lt_one⟩

/-- The real value of `unitCircleRadius` at every angle is `1`. -/
@[simp]
theorem unitCircleRadius_apply (θ : Real.Angle) : (unitCircleRadius θ : ℝ) = 1 :=
  rfl

/-- The star domain of `unitCircleRadius` is the closed unit disk `Metric.closedBall 0 1`. -/
theorem starDomain_unitCircleRadius :
    starDomain unitCircleRadius = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext v
  simp [mem_starDomain_iff, Metric.mem_closedBall, dist_zero_right]

/-- For the unit circle, `rayParam unitCircleRadius p` equals
`Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)` for every `p : ℤ × ℤ`. -/
theorem rayParam_unitCircleRadius (p : ℤ × ℤ) :
    rayParam unitCircleRadius p = Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · rw [rayParam_eq_sqrt_div unitCircleRadius hp, unitCircleRadius_apply, div_one]

/-- For the unit circle, `hlawkaZeta unitCircleRadius s` equals the classical circle Epstein
series `∑' p ≠ 0, (p.1 ^ 2 + p.2 ^ 2) ^ (-s)`. -/
theorem hlawkaZeta_unitCircleRadius (s : ℂ) :
    hlawkaZeta unitCircleRadius s =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) := by
  rw [hlawkaZeta_eq_polar_tsum]
  refine tsum_congr fun p ↦ ?_
  have hx_pos : 0 < (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 := by
    have hpv : latticeVec p.1 ≠ 0 := fun h ↦ p.2 ((latticeVec_eq_zero_iff p.1).mp h)
    rw [← norm_latticeVec_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hpv)
  rw [unitCircleRadius_apply, Complex.ofReal_one, Complex.one_cpow, one_div,
    ← Complex.cpow_neg _ _]

/-- The least nonzero ray parameter of the unit circle is `1`. -/
theorem tSeq_unitCircleRadius_zero : tSeq unitCircleRadius 0 = 1 := by
  have h1_mem : (1 : ℝ) ∈ rayParamRange unitCircleRadius := by
    refine ⟨⟨(1, 0), by simp⟩, ?_⟩
    dsimp only
    rw [rayParam_unitCircleRadius]
    norm_num
  have h1_le : ∀ y ∈ rayParamRange unitCircleRadius, 1 ≤ y := by
    rintro y ⟨p, rfl⟩
    dsimp only
    rw [rayParam_unitCircleRadius]
    have hsq : (1 : ℝ) ≤ (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 := by
      have hp : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact p.2 (Prod.ext h.1 h.2)
      rcases hp with h1 | h2
      · have h1z : (1 : ℤ) ≤ p.1.1 ^ 2 := by
          rcases (by omega : p.1.1 ≤ -1 ∨ 1 ≤ p.1.1) with h | h <;> nlinarith
        have h1r : (1 : ℝ) ≤ (p.1.1 : ℝ) ^ 2 := by exact_mod_cast h1z
        linarith [sq_nonneg (p.1.2 : ℝ)]
      · have h2z : (1 : ℤ) ≤ p.1.2 ^ 2 := by
          rcases (by omega : p.1.2 ≤ -1 ∨ 1 ≤ p.1.2) with h | h <;> nlinarith
        have h2r : (1 : ℝ) ≤ (p.1.2 : ℝ) ^ 2 := by exact_mod_cast h2z
        linarith [sq_nonneg (p.1.1 : ℝ)]
    simpa using Real.sqrt_le_sqrt hsq
  have hle1 : tSeq unitCircleRadius 0 ≤ 1 := by
    rw [← range_tSeq] at h1_mem
    obtain ⟨k, hk⟩ := h1_mem
    exact ((tSeq_strictMono unitCircleRadius).monotone (Nat.zero_le k)).trans_eq hk
  exact le_antisymm hle1 (h1_le _ (tSeq_mem_rayParamRange unitCircleRadius 0))

/-- There are `4` integer lattice points on the unit circle, `(±1, 0)` and `(0, ±1)`. -/
theorem aSeq_unitCircleRadius_zero : aSeq unitCircleRadius 0 = 4 := by
  have hset : boundaryLatticeFinset unitCircleRadius (tSeq unitCircleRadius 0) =
      ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
    ext p
    rw [tSeq_unitCircleRadius_zero,
      mem_boundaryLatticeFinset_iff_rayParam_eq unitCircleRadius zero_lt_one,
      rayParam_unitCircleRadius]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hsqrt⟩
      have hsq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = 1 := by
        have hnn : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
        have h1 := congr_arg (fun x : ℝ ↦ x ^ 2) hsqrt
        simpa [Real.sq_sqrt hnn] using h1
      have hsqz : p.1 ^ 2 + p.2 ^ 2 = (1 : ℤ) := by exact_mod_cast hsq
      have hm1 : -1 ≤ p.1 := by nlinarith
      have hm2 : p.1 ≤ 1 := by nlinarith
      have hn1 : -1 ≤ p.2 := by nlinarith
      have hn2 : p.2 ≤ 1 := by nlinarith
      rcases p with ⟨m, n⟩
      dsimp only at hsqz hm1 hm2 hn1 hn2 ⊢
      interval_cases m <;> interval_cases n <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by decide, ?_⟩ <;> norm_num
  rw [aSeq_apply, hset]
  decide

end UnitCircleWitness

end Papers.arxiv_1810_00382
