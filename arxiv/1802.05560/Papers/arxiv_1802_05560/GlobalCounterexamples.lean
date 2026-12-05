module

public import Papers.arxiv_1802_05560.Hypersurface
public import Papers.arxiv_1802_05560.MobiusChart

import PaperLib.Geometry.Euclidean.SignedDistance.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples to Global Parametric-Implicit Equivalence (`arXiv:1802.05560v1`)

Genuine-carrier formal counterexamples clarifying the scope of Lemma 1 in
R. Duduchava, E. Shargorodsky, and G. Tephnadze, *Extension of the unit normal vector field from a
hypersurface*, `arXiv:1802.05560v1`:

- **Unbounded regular level set (`lineAxis`)**: the horizontal axis
  $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$ is globally parametrized by a single bounded open
  chart $(-1, 1) \to \mathbb{R} \times \{0\}$ via $s \mapsto (s/(1 - s^2), 0)$
  (`lineAxis_isParametricHypersurface`), yet fails `IsImplicitHypersurface` because Definition 3
  requires a bounded ambient domain $\Omega$ (`lineAxis_not_isImplicitHypersurface`).
- **Bounded non-orientable parametric hypersurface (`mobiusStrip`)**: the open Möbius strip in
  $\mathbb{R}^3$ is a bounded, connected, real-analytic (`⊤`) parametric hypersurface covered by
  two regular open bounded charts (`mobiusStrip_isParametricHypersurface`, using
  `MobiusChart.lean`), yet admits no global defining function
  (`mobiusStrip_not_isImplicitHypersurface`), because any continuous unit normal field would reverse
  sign around the central circle.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.lineAxis`, `Papers.arxiv_1802_05560.lineAxis_def`,
  `Papers.arxiv_1802_05560.lineAxis_isParametricHypersurface`,
  `Papers.arxiv_1802_05560.lineAxis_not_isImplicitHypersurface`: unbounded parametric
  hypersurface failing bounded-domain implicitness.
- `Papers.arxiv_1802_05560.mobiusStrip`, `Papers.arxiv_1802_05560.mobiusStrip_def`,
  `Papers.arxiv_1802_05560.mobiusStrip_isParametricHypersurface`,
  `Papers.arxiv_1802_05560.mobiusStrip_not_isImplicitHypersurface`: bounded non-orientable
  Möbius strip counterexample to Lemma 1.

## Source correspondence

- Lemma 1 counterexamples:
  `Papers.arxiv_1802_05560.lineAxis_isParametricHypersurface`,
  `Papers.arxiv_1802_05560.lineAxis_not_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.mobiusStrip_isParametricHypersurface`,
  `Papers.arxiv_1802_05560.mobiusStrip_not_isImplicitHypersurface`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Unbounded line failure of bounded-domain implicitness -/

section UnboundedLine

/-- The horizontal axis $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$. -/
def lineAxis : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}

/-- Unfolding lemma for `lineAxis`. -/
lemma lineAxis_def : lineAxis = {x | x 1 = 0} := rfl

private noncomputable def lineAxisInv (t : ℝ) : ℝ :=
  2 * t / (1 + √(1 + 4 * t ^ 2))

private lemma lineAxisInv_mem_Ioo (t : ℝ) : lineAxisInv t ∈ Ioo (-1 : ℝ) 1 := by
  have hrad_ge : 1 ≤ √(1 + 4 * t ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t])
  have hden_pos : 0 < 1 + √(1 + 4 * t ^ 2) := by linarith
  have hsq_lt : (2 * t) ^ 2 < (√(1 + 4 * t ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have habs_lt : |2 * t| < √(1 + 4 * t ^ 2) := by
    nlinarith [abs_nonneg (2 * t), sq_abs (2 * t), Real.sqrt_nonneg (1 + 4 * t ^ 2)]
  have hnum_lt : |2 * t| < 1 + √(1 + 4 * t ^ 2) := by linarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hnum_lt
  dsimp only [lineAxisInv]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

private lemma lineAxis_right_inv (t : ℝ) :
    lineAxisInv t / (1 - (lineAxisInv t) ^ 2) = t := by
  set r : ℝ := √(1 + 4 * t ^ 2)
  have hr_ge : 1 ≤ r :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t])
  have hr_sq : r ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have h1r : 1 + r ≠ 0 := by linarith
  have hsub : 1 - (2 * t / (1 + r)) ^ 2 = 2 / (1 + r) := by
    field_simp [h1r]
    linarith [hr_sq]
  change (2 * t / (1 + r)) / (1 - (2 * t / (1 + r)) ^ 2) = t
  rw [hsub]
  field_simp [h1r]

private lemma lineAxis_left_inv {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    lineAxisInv (s / (1 - s ^ 2)) = s := by
  have hs_sq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  have hden_pos : 0 < 1 - s ^ 2 := by linarith
  have hrad_id : 1 + 4 * (s / (1 - s ^ 2)) ^ 2 = ((1 + s ^ 2) / (1 - s ^ 2)) ^ 2 := by
    field_simp [hden_pos.ne']
    ring
  have hquot_nonneg : 0 ≤ (1 + s ^ 2) / (1 - s ^ 2) :=
    div_nonneg (by positivity) hden_pos.le
  have hsqrt : √(1 + 4 * (s / (1 - s ^ 2)) ^ 2) = (1 + s ^ 2) / (1 - s ^ 2) := by
    rw [hrad_id, Real.sqrt_sq hquot_nonneg]
  dsimp only [lineAxisInv]
  rw [hsqrt]
  have h1s : 1 + (1 + s ^ 2) / (1 - s ^ 2) = 2 / (1 - s ^ 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [h1s]
  field_simp [hden_pos.ne']

/-- The horizontal axis $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$ is a real-analytic (`⊤`)
parametric hypersurface covered by a single bounded open chart $(-1, 1) \to \mathbb{R}^2$. -/
theorem lineAxis_isParametricHypersurface :
    IsParametricHypersurface 2 ⊤ lineAxis := by
  let dom₀ : Set (EuclideanSpace ℝ (Fin (2 - 1))) := {p | p 0 ∈ Ioo (-1 : ℝ) 1}
  let Θ₀ : EuclideanSpace ℝ (Fin (2 - 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![p 0 / (1 - p 0 ^ 2), 0]
  let dom : Fin 1 → Set (EuclideanSpace ℝ (Fin (2 - 1))) := fun _ ↦ dom₀
  let Θ : Fin 1 → EuclideanSpace ℝ (Fin (2 - 1)) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Θ₀
  have hdom₀_open : IsOpen dom₀ :=
    isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous
  have hdom₀_bdd : Bornology.IsBounded dom₀ := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset ?_
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    have h0_sq : p 0 ^ 2 < 1 := by nlinarith [hp.1, hp.2]
    have hsq : ‖p‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg p]
  have hcd₀ : ContDiffOn ℝ ⊤ Θ₀ dom₀ := by
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hnum : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) dom₀ :=
      p₀.contDiff.contDiffOn
    have hden : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) ↦ 1 - p 0 ^ 2) dom₀ :=
      (contDiff_const.sub (p₀.contDiff.pow 2)).contDiffOn
    have hdiv : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0 / (1 - p 0 ^ 2)) dom₀ :=
      hnum.div hden fun p hp ↦ by
        have : p 0 ^ 2 < 1 := by nlinarith [hp.1, hp.2]
        linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact hdiv
    · exact contDiffOn_const
  have hinj₀ : ∀ p ∈ dom₀, Function.Injective (fderiv ℝ Θ₀ p) := by
    intro p hp
    have hp_sq : p 0 ^ 2 < 1 := by nlinarith [hp.1, hp.2]
    have hden_ne : 1 - p 0 ^ 2 ≠ 0 := by linarith
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hdiv_1d : HasDerivAt (fun t : ℝ ↦ t / (1 - t ^ 2))
        ((1 + p 0 ^ 2) / (1 - p 0 ^ 2) ^ 2) (p 0) := by
      have hid := hasDerivAt_id' (p 0)
      have hden_1d : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * p 0)) (p 0) := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p 0) (p 0) := by
          simpa [pow_two] using (hid.fun_mul hid).congr_deriv (by ring)
        exact hsq.const_sub 1
      refine (hid.fun_div hden_1d hden_ne).congr_deriv ?_
      field_simp [hden_ne]; ring
    have hdiv_fd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0 / (1 - q 0 ^ 2))
        (((1 + p 0 ^ 2) / (1 - p 0 ^ 2) ^ 2) • p₀) p :=
      (hdiv_1d.comp_hasFDerivAt p p₀.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    let e2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have hpi_fd : HasFDerivAt (fun q (i : Fin 2) ↦ Θ₀ q i)
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => ((1 + p 0 ^ 2) / (1 - p 0 ^ 2) ^ 2) • p₀
          | 1 => 0) p := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hdiv_fd
      · exact hasFDerivAt_const (0 : ℝ) p
    have hΘ_fd : HasFDerivAt Θ₀
        (e2.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => ((1 + p 0 ^ 2) / (1 - p 0 ^ 2) ^ 2) • p₀
          | 1 => 0)) p :=
      e2.toContinuousLinearMap.hasFDerivAt.comp p hpi_fd
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hΘ_fd.fderiv] at hw
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw
    simp only [e2, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, p₀, PiLp.zero_apply] at h0
    have hcoef_pos : 0 < (1 + p 0 ^ 2) / (1 - p 0 ^ 2) ^ 2 := by
      apply div_pos (by positivity) (sq_pos_of_ne_zero hden_ne)
    have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left hcoef_pos.ne'
    ext i
    fin_cases i
    exact hw0
  have hcov_eq : (⋃ j : Fin 1, Θ j '' dom j) = Θ 0 '' dom 0 := by
    ext y; simp [Fin.exists_fin_one]
  have hcov : lineAxis = ⋃ j, Θ j '' dom j := by
    rw [hcov_eq]
    ext x
    simp only [lineAxis_def, mem_ofPred_eq, mem_image]
    constructor
    · intro hx1
      refine ⟨WithLp.toLp 2 ![lineAxisInv (x 0)], lineAxisInv_mem_Ioo (x 0), ?_⟩
      ext i
      fin_cases i
      · simp [Θ, Θ₀, lineAxis_right_inv]
      · simp [Θ, Θ₀, hx1]
    · rintro ⟨p, _, rfl⟩
      rfl
  have hpre_open : IsOpen ((Subtype.val : lineAxis → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      (Θ 0 '' dom 0)) := by
    have hpre_eq :
        (Subtype.val : lineAxis → EuclideanSpace ℝ (Fin 2)) ⁻¹' (Θ 0 '' dom 0) = univ := by
      ext x
      simp only [mem_preimage, mem_univ, iff_true]
      have hx_mem : (x.1 : EuclideanSpace ℝ (Fin 2)) ∈ ⋃ j, Θ j '' dom j := hcov ▸ x.2
      rwa [hcov_eq] at hx_mem
    rw [hpre_eq]
    exact isOpen_univ
  have hemb₀ : Topology.IsEmbedding (Set.domRestrict dom₀ Θ₀) := by
    let f_inv : Set.range (Set.domRestrict dom₀ Θ₀) → dom₀ := fun y ↦
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ lineAxisInv (y.1 0)), lineAxisInv_mem_Ioo (y.1 0)⟩
    have hcont_inv : Continuous lineAxisInv := by
      let p₀ := ContinuousLinearMap.id ℝ ℝ
      have hrad : Continuous (fun t : ℝ ↦ 1 + √(1 + 4 * t ^ 2)) :=
        continuous_const.add
          ((continuous_const.add (continuous_const.mul (p₀.continuous.pow 2))).sqrt)
      refine (continuous_const.mul p₀.continuous).div hrad fun t ↦ ?_
      have : 0 ≤ √(1 + 4 * t ^ 2) := Real.sqrt_nonneg _
      linarith
    have hemb_rf : Topology.IsEmbedding
        (Set.rangeFactorization (Set.domRestrict dom₀ Θ₀)) := by
      refine Topology.IsEmbedding.of_leftInverse (f := f_inv) ?_ ?_
        ((hcd₀.continuousOn).domRestrict.subtype_mk _)
      · intro ⟨p, hp⟩
        ext i
        fin_cases i
        exact lineAxis_left_inv hp
      · exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ hcont_inv.comp
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
              continuous_subtype_val))).subtype_mk _
    exact Topology.IsEmbedding.subtypeVal.comp hemb_rf
  refine ⟨1, dom, Θ, ?_, ?_, ?_, hcov, ?_⟩
  · intro j; fin_cases j; exact ⟨hdom₀_open, hdom₀_bdd⟩
  · intro j; fin_cases j; exact hcd₀
  · intro j; fin_cases j; exact hinj₀
  · intro j; fin_cases j; exact ⟨hpre_open, hemb₀⟩

private lemma lineAxis_unbounded : ¬ Bornology.IsBounded lineAxis := by
  intro hbdd
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) := (|r| + 1) • stdBasisVec 0
  have hx_mem : x ∈ lineAxis := by simp [lineAxis_def, x, stdBasisVec_apply]
  have hx := hr hx_mem
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_stdBasisVec,
    mul_one, abs_of_pos (by positivity : 0 < |r| + 1)] at hx
  linarith [le_abs_self r]

/-- The unbounded line $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$ is a regular zero set of
$\Psi(x_1, x_2) = x_2$ on $\mathbb{R}^2$, yet fails `IsImplicitHypersurface` because
Definition 3 requires a bounded ambient domain $\Omega$. -/
theorem lineAxis_not_isImplicitHypersurface {k : WithTop ℕ∞} :
    ¬ IsImplicitHypersurface 2 k lineAxis := by
  rintro ⟨Ω, Ψ, _, _, _, hΩ_bdd, _, _, hS⟩
  apply lineAxis_unbounded
  refine hΩ_bdd.subset ?_
  intro x hx
  rw [hS] at hx
  exact hx.1

end UnboundedLine

/-! ### Non-orientable bounded parametric hypersurface (open Möbius strip) -/

section MobiusStrip

/-- The open Möbius strip $M \subset \mathbb{R}^3$ of width $1$ and centerline radius $2$. -/
def mobiusStrip : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ u : ℝ, ∃ v ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
    x = mobiusChart (WithLp.toLp 2 ![u, v])}

/-- Unfolding lemma for `mobiusStrip`. -/
lemma mobiusStrip_def :
    mobiusStrip = {x | ∃ u : ℝ, ∃ v ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      x = mobiusChart (WithLp.toLp 2 ![u, v])} := rfl

/-- The open Möbius strip is a real-analytic (`⊤`) parametric hypersurface in $\mathbb{R}^3$
covered by two bounded open charts. -/
theorem mobiusStrip_isParametricHypersurface :
    IsParametricHypersurface 3 ⊤ mobiusStrip := by
  let dom₀ : Set (EuclideanSpace ℝ (Fin (3 - 1))) :=
    {p | p 0 ∈ Ioo (-Real.pi) Real.pi ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  let dom₁ : Set (EuclideanSpace ℝ (Fin (3 - 1))) :=
    {p | p 0 ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  let dom : Fin 2 → Set (EuclideanSpace ℝ (Fin (3 - 1))) := ![dom₀, dom₁]
  let Θ : Fin 2 → EuclideanSpace ℝ (Fin (3 - 1)) → EuclideanSpace ℝ (Fin 3) :=
    fun _ ↦ mobiusChart
  have hdom_open (s : Set ℝ) (hs : IsOpen s) :
      IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} :=
    (hs.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).inter
      (isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous)
  have hdom0_open : IsOpen dom₀ := hdom_open _ isOpen_Ioo
  have hdom1_open : IsOpen dom₁ := hdom_open _ isOpen_Ioo
  have hdom0_bdd : Bornology.IsBounded dom₀ := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 5)).subset ?_
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    have hlt : Real.pi < 4 := Real.pi_lt_four
    have h0_sq : p 0 ^ 2 < 16 := by nlinarith [hp.1.1, hp.1.2]
    have h1_sq : p 1 ^ 2 < 1 := by nlinarith [hp.2.1, hp.2.2]
    have hsq : ‖p‖ ^ 2 < 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg p]
  have hdom1_bdd : Bornology.IsBounded dom₁ := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 9)).subset ?_
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    have hlt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have h0_sq : p 0 ^ 2 < 64 := by nlinarith [hp.1.1, hp.1.2]
    have h1_sq : p 1 ^ 2 < 1 := by nlinarith [hp.2.1, hp.2.2]
    have hsq : ‖p‖ ^ 2 < 81 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg p]
  have hv_abs_iff {v v' : ℝ} (hab : |v'| = |v|) (hv : v ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
      v' ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    have hv_abs : |v| < 1 / 2 := abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hv'_lt : |v'| < 1 / 2 := hab ▸ hv_abs
    obtain ⟨h1, h2⟩ := abs_lt.mp hv'_lt
    exact ⟨by linarith, by linarith⟩
  have hcov : mobiusStrip = ⋃ j, Θ j '' dom j := by
    ext x
    constructor
    · rintro ⟨u, v, hv, rfl⟩
      obtain ⟨u', hu', v', hv'_abs, hx_eq⟩ := mobiusChart_reduce_on (-Real.pi) u v
      have hv' : v' ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hv_abs_iff hv'_abs hv
      rw [hx_eq]
      by_cases hgt : -Real.pi < u'
      · refine mem_iUnion.mpr ⟨0, WithLp.toLp 2 ![u', v'], ?_, rfl⟩
        exact ⟨⟨hgt, by change u' < Real.pi; linarith [hu'.2]⟩, hv'⟩
      · have hu'_eq : u' = -Real.pi := le_antisymm (not_lt.mp hgt) hu'.1
        have hx_pi : mobiusChart (WithLp.toLp 2 ![u', v']) =
            mobiusChart (WithLp.toLp 2 ![Real.pi, -v']) := by
          rw [hu'_eq]
          have hp := (mobiusChart_period (-Real.pi) v').symm
          rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
        rw [hx_pi]
        refine mem_iUnion.mpr ⟨1, WithLp.toLp 2 ![Real.pi, -v'], ?_, rfl⟩
        exact ⟨⟨by change 0 < Real.pi; exact Real.pi_pos,
            by change Real.pi < 2 * Real.pi; linarith [Real.pi_pos]⟩,
          ⟨by change -1 / 2 < -v'; linarith [hv'.2],
            by change -v' < 1 / 2; linarith [hv'.1]⟩⟩
    · intro hx
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hx
      have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
      fin_cases j
      · exact ⟨p 0, p 1, hp.2, by dsimp [Θ]; rw [← hp_eq]⟩
      · exact ⟨p 0, p 1, hp.2, by dsimp [Θ]; rw [← hp_eq]⟩
  have hopen_chart0 : IsOpen ((Subtype.val : mobiusStrip → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (mobiusChart '' dom₀)) := by
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (x 0 : ℂ) + (x 1 : ℂ) * Complex.I ∈ Complex.slitPlane}
    have hU_open : IsOpen U := by
      simpa [U] using isOpen_preimage_slitPlane 1
    have hpre_eq : (Subtype.val : mobiusStrip → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        (mobiusChart '' dom₀) =
        (Subtype.val : mobiusStrip → EuclideanSpace ℝ (Fin 3)) ⁻¹' U := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hp, hpx⟩
        rw [← hpx]
        exact mobiusChart_mem_slitPlane hp.1 hp.2
      · intro hxU
        obtain ⟨u, v, hv, hxu⟩ := x.2
        obtain ⟨u', hu', v', hv'_abs, hred⟩ := mobiusChart_reduce_on (-Real.pi) u v
        have hv' : v' ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hv_abs_iff hv'_abs hv
        have hx' : x.1 = mobiusChart (WithLp.toLp 2 ![u', v']) := hxu.trans hred
        have hu'_gt : -Real.pi < u' := by
          by_contra hle
          have hu'_eq : u' = -Real.pi := le_antisymm (not_lt.mp hle) hu'.1
          have hmem : ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ∈ Complex.slitPlane := hxU
          rw [hx', hu'_eq] at hmem
          have hrad_pos := radial_pos_of_mobius (-Real.pi) hv'
          simp only [mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero,
            Complex.mem_slitPlane_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.ofReal_im, Complex.mul_im] at hmem
          rcases hmem with hpos_re | hne_im
          · linarith
          · exact hne_im rfl
        refine ⟨WithLp.toLp 2 ![u', v'], ?_, hx'.symm⟩
        exact ⟨⟨hu'_gt, by change u' < Real.pi; linarith [hu'.2]⟩, hv'⟩
    rw [hpre_eq]
    exact hU_open.preimage continuous_subtype_val
  have hopen_chart1 : IsOpen ((Subtype.val : mobiusStrip → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      (mobiusChart '' dom₁)) := by
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | -((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ∈ Complex.slitPlane}
    have hU_open : IsOpen U := by
      have heq : U = {x : EuclideanSpace ℝ (Fin 3) |
          (-1 : ℝ) • ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ∈ Complex.slitPlane} := by
        ext x
        simp only [U, mem_ofPred_eq]
        rw [neg_one_smul ℝ]
      rw [heq]
      exact isOpen_preimage_slitPlane (-1)
    have hpre_eq : (Subtype.val : mobiusStrip → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        (mobiusChart '' dom₁) =
        (Subtype.val : mobiusStrip → EuclideanSpace ℝ (Fin 3)) ⁻¹' U := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hp, hpx⟩
        rw [← hpx]
        exact mobiusChart_neg_mem_slitPlane hp.1 hp.2
      · intro hxU
        obtain ⟨u, v, hv, hxu⟩ := x.2
        obtain ⟨u', hu', v', hv'_abs, hred⟩ := mobiusChart_reduce_on 0 u v
        have hv' : v' ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hv_abs_iff hv'_abs hv
        have hx' : x.1 = mobiusChart (WithLp.toLp 2 ![u', v']) := hxu.trans hred
        have hu'_gt : 0 < u' := by
          by_contra hle
          have hu'_eq : u' = 0 := le_antisymm (not_lt.mp hle) hu'.1
          have hmem : -((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ∈ Complex.slitPlane := hxU
          rw [hx', hu'_eq] at hmem
          have hrad_pos := radial_pos_of_mobius 0 hv'
          simp only [mobiusChart_def, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.cos_zero, Real.sin_zero, zero_div, mul_one, mul_zero,
            Complex.mem_slitPlane_iff, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, sub_zero, add_zero,
            Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            neg_zero] at hmem
          rcases hmem with hpos_re | hne_im
          · have : 0 < 2 + v' := by simpa using hrad_pos
            linarith
          · exact hne_im rfl
        refine ⟨WithLp.toLp 2 ![u', v'], ?_, hx'.symm⟩
        exact ⟨⟨hu'_gt, by change u' < 2 * Real.pi; linarith [hu'.2]⟩, hv'⟩
    rw [hpre_eq]
    exact hU_open.preimage continuous_subtype_val
  have hemb0 : Topology.IsEmbedding (Set.domRestrict dom₀ mobiusChart) := by
    let f_inv : Set.range (Set.domRestrict dom₀ mobiusChart) → dom₀ := fun y ↦
      ⟨mobiusInvMap y.1, by
        obtain ⟨⟨p, hp⟩, hyp⟩ := y.2
        have hy1 : y.1 = mobiusChart p := by simpa using hyp.symm
        rw [hy1, mobiusInvMap_left_inv hp.1 hp.2]
        exact hp⟩
    have hemb_rf : Topology.IsEmbedding
        (Set.rangeFactorization (Set.domRestrict dom₀ mobiusChart)) := by
      refine Topology.IsEmbedding.of_leftInverse (f := f_inv) ?_ ?_
        (contDiff_mobiusChart.continuous.continuousOn.domRestrict.subtype_mk _)
      · intro ⟨p, hp⟩
        ext i
        exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) (mobiusInvMap_left_inv hp.1 hp.2)
      · refine Continuous.subtype_mk ?_ _
        refine continuousOn_mobiusInvMap.comp_continuous continuous_subtype_val ?_
        rintro ⟨y, ⟨p, hp⟩, hyp⟩
        have hy1 : y = mobiusChart p := by simpa using hyp.symm
        dsimp only
        rw [hy1]
        exact mobiusChart_mem_slitPlane hp.1 hp.2
    exact Topology.IsEmbedding.subtypeVal.comp hemb_rf
  have hemb1 : Topology.IsEmbedding (Set.domRestrict dom₁ mobiusChart) := by
    let f_inv : Set.range (Set.domRestrict dom₁ mobiusChart) → dom₁ := fun y ↦
      ⟨mobiusInvMapShift y.1, by
        obtain ⟨⟨p, hp⟩, hyp⟩ := y.2
        have hy1 : y.1 = mobiusChart p := by simpa using hyp.symm
        rw [hy1, mobiusInvMapShift_left_inv hp.1 hp.2]
        exact hp⟩
    have hemb_rf : Topology.IsEmbedding
        (Set.rangeFactorization (Set.domRestrict dom₁ mobiusChart)) := by
      refine Topology.IsEmbedding.of_leftInverse (f := f_inv) ?_ ?_
        (contDiff_mobiusChart.continuous.continuousOn.domRestrict.subtype_mk _)
      · intro ⟨p, hp⟩
        ext i
        exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i)
          (mobiusInvMapShift_left_inv hp.1 hp.2)
      · refine Continuous.subtype_mk ?_ _
        refine continuousOn_mobiusInvMapShift.comp_continuous continuous_subtype_val ?_
        rintro ⟨y, ⟨p, hp⟩, hyp⟩
        have hy1 : y = mobiusChart p := by simpa using hyp.symm
        dsimp only
        rw [hy1]
        exact mobiusChart_neg_mem_slitPlane hp.1 hp.2
    exact Topology.IsEmbedding.subtypeVal.comp hemb_rf
  refine ⟨2, dom, Θ, ?_, fun _ ↦ contDiff_mobiusChart.contDiffOn, ?_, hcov, ?_⟩
  · intro j; fin_cases j
    · exact ⟨hdom0_open, hdom0_bdd⟩
    · exact ⟨hdom1_open, hdom1_bdd⟩
  · intro j p hp
    fin_cases j <;> exact mobiusChart_fderiv_inj hp.2
  · intro j; fin_cases j
    · exact ⟨hopen_chart0, hemb0⟩
    · exact ⟨hopen_chart1, hemb1⟩

/-- The open Möbius strip is **not** an implicit $C^k$-hypersurface for any $k \ge 1$
(`¬ IsImplicitHypersurface 3 1 mobiusStrip`), providing a bounded, connected parametric
counterexample to the global equivalence claimed in Lemma 1. -/
theorem mobiusStrip_not_isImplicitHypersurface {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k) :
    ¬ IsImplicitHypersurface 3 k mobiusStrip := by
  rintro ⟨Ω, Ψ, hΩ_open, _, _, _, hΨ_cd, hgrad, hS⟩
  have hΨ1 : ContDiffOn ℝ 1 Ψ Ω := hΨ_cd.of_le hk
  let ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := implicitNormal Ψ
  have hν_cont : ContinuousOn ν Ω :=
    (contDiffOn_implicitNormal (m := 0) hΩ_open hΨ1 (by norm_num) hgrad).continuousOn
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ mobiusChart (WithLp.toLp 2 ![u, 0])
  have hc_mem : ∀ u : ℝ, c u ∈ mobiusStrip := fun u ↦ ⟨u, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hc_cont : Continuous c :=
    contDiff_mobiusChart.continuous.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_id
        · exact continuous_const))
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    WithLp.toLp 2 ![Real.cos (u / 2) * Real.cos u, Real.cos (u / 2) * Real.sin u, Real.sin (u / 2)]
  have hdiff_chart : Differentiable ℝ mobiusChart :=
    contDiff_mobiusChart.differentiable (by simp)
  have hw_tangent : ∀ u : ℝ, ⟪ν (c u), w u⟫ = 0 := by
    intro u
    let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun v ↦ mobiusChart (WithLp.toLp 2 ![u, v])
    have hf_mem : ∀ᶠ v in 𝓝 (0 : ℝ), f v ∈ {t ∈ Ω | Ψ t = 0} := by
      filter_upwards
        [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2))]
        with v hv
      have hfv : f v ∈ mobiusStrip := ⟨u, v, hv, rfl⟩
      rwa [hS] at hfv
    have hf_deriv : HasDerivAt f (w u) 0 := by
      have hfd := (hdiff_chart (WithLp.toLp 2 ![u, 0])).hasFDerivAt
      have hline : HasDerivAt (fun v : ℝ ↦ WithLp.toLp 2 ![u, v]) (stdBasisVec 1) 0 := by
        have hlin : (fun v : ℝ ↦ WithLp.toLp 2 ![u, v]) =
            fun v : ℝ ↦ WithLp.toLp 2 ![u, 0] + v • stdBasisVec 1 := funext fun v ↦ by
          ext i; fin_cases i <;> simp [stdBasisVec_apply]
        rw [hlin]
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasisVec (d := 2) 1)).const_add
          (WithLp.toLp 2 ![u, 0])
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [hfd.fderiv, (mobiusChart_fderiv_apply (WithLp.toLp 2 ![u, 0])).2] at hcomp
      exact hcomp
    have hΨ1_at : ContDiffAt ℝ 1 Ψ (f 0) := by
      have hf0 : f 0 ∈ Ω := (hS ▸ hc_mem u).1
      exact (hΨ1 (f 0) hf0).contDiffAt (hΩ_open.mem_nhds hf0)
    have horth := implicitNormal_orthogonal_tangent_curve hf_mem hΨ1_at hf_deriv.differentiableAt
    rwa [hf_deriv.deriv] at horth
  have hν_tangent_u : ∀ u : ℝ,
      ⟪ν (c u), WithLp.toLp 2 ![-Real.sin u, Real.cos u, 0]⟫ = 0 := by
    intro u
    have hc_mem' : ∀ᶠ s in 𝓝 u, c s ∈ {t ∈ Ω | Ψ t = 0} :=
      Filter.Eventually.of_forall fun s ↦ hS ▸ hc_mem s
    have hcd_c : HasDerivAt c (WithLp.toLp 2 ![-2 * Real.sin u, 2 * Real.cos u, 0]) u := by
      have hfd := (hdiff_chart (WithLp.toLp 2 ![u, 0])).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![s, 0]) (stdBasisVec 0) u := by
        have hlin : (fun s : ℝ ↦ WithLp.toLp 2 ![s, 0]) =
            fun s : ℝ ↦ WithLp.toLp 2 ![0, 0] + s • stdBasisVec 0 := funext fun s ↦ by
          ext i; fin_cases i <;> simp [stdBasisVec_apply]
        rw [hlin]
        simpa using ((hasDerivAt_id' u).smul_const (stdBasisVec (d := 2) 0)).const_add
          (WithLp.toLp 2 ![0, 0])
      have hcomp := hfd.comp_hasDerivAt u hline
      rw [hfd.fderiv, (mobiusChart_fderiv_apply (WithLp.toLp 2 ![u, 0])).1] at hcomp
      change HasDerivAt (mobiusChart ∘ fun s : ℝ ↦ WithLp.toLp 2 ![s, 0]) _ u
      refine hcomp.congr_deriv ?_
      ext i
      fin_cases i <;> simp
    have hΨ1_at : ContDiffAt ℝ 1 Ψ (c u) := by
      have hcu : c u ∈ Ω := (hS ▸ hc_mem u).1
      exact (hΨ1 (c u) hcu).contDiffAt (hΩ_open.mem_nhds hcu)
    have horth := implicitNormal_orthogonal_tangent_curve hc_mem' hΨ1_at hcd_c.differentiableAt
    rw [hcd_c.deriv] at horth
    have hsm : WithLp.toLp 2 ![-Real.sin u, Real.cos u, (0 : ℝ)] =
        (1 / 2 : ℝ) • WithLp.toLp 2 ![-2 * Real.sin u, 2 * Real.cos u, 0] := by
      ext i; fin_cases i <;> simp
    rw [hsm, real_inner_smul_right, horth, mul_zero]
  let n_ref : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    WithLp.toLp 2 ![
      Real.sin (u / 2) * Real.cos u,
      Real.sin (u / 2) * Real.sin u,
      -Real.cos (u / 2)
    ]
  let g : ℝ → ℝ := fun u ↦ ⟪ν (c u), n_ref u⟫
  have hg_pm : ∀ u : ℝ, |g u| = 1 := by
    intro u
    let t_u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-Real.sin u, Real.cos u, 0]
    have hparseval (z : EuclideanSpace ℝ (Fin 3)) :
        ⟪z, w u⟫ ^ 2 + ⟪z, t_u⟫ ^ 2 + ⟪z, n_ref u⟫ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
      have hw_in : ⟪z, w u⟫ =
          z 0 * (Real.cos (u / 2) * Real.cos u) + z 1 * (Real.cos (u / 2) * Real.sin u) +
            z 2 * Real.sin (u / 2) := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, w, mul_comm]
      have ht_in : ⟪z, t_u⟫ = z 0 * (-Real.sin u) + z 1 * Real.cos u := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, t_u, mul_comm]
      have hn_in : ⟪z, n_ref u⟫ =
          z 0 * (Real.sin (u / 2) * Real.cos u) + z 1 * (Real.sin (u / 2) * Real.sin u) +
            z 2 * (-Real.cos (u / 2)) := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, n_ref, mul_comm]
      rw [hw_in, ht_in, hn_in]
      have hcs1 := Real.cos_sq_add_sin_sq u
      have hcs2 := Real.cos_sq_add_sin_sq (u / 2)
      calc _ = (z 0 * Real.cos u + z 1 * Real.sin u) ^ 2 *
              (Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2) +
            (-z 0 * Real.sin u + z 1 * Real.cos u) ^ 2 +
            z 2 ^ 2 * (Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2) := by ring
        _ = (z 0 * Real.cos u + z 1 * Real.sin u) ^ 2 +
            (-z 0 * Real.sin u + z 1 * Real.cos u) ^ 2 + z 2 ^ 2 := by rw [hcs2]; ring
        _ = (z 0 ^ 2 + z 1 ^ 2) * (Real.cos u ^ 2 + Real.sin u ^ 2) + z 2 ^ 2 := by ring
        _ = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by rw [hcs1]; ring
    have hν_norm : ‖ν (c u)‖ = 1 := norm_implicitNormal_eq_one (hgrad _ (hS ▸ hc_mem u).1)
    have hν_sq : ν (c u) 0 ^ 2 + ν (c u) 1 ^ 2 + ν (c u) 2 ^ 2 = 1 := by
      have h1 : ‖ν (c u)‖ ^ 2 = 1 := by rw [hν_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hp := hparseval (ν (c u))
    rw [hw_tangent u, hν_tangent_u u, hν_sq, zero_pow two_ne_zero, zero_add, zero_add] at hp
    have habs_sq : |g u| ^ 2 = 1 := by dsimp [g]; rwa [sq_abs]
    nlinarith [abs_nonneg (g u)]
  have hg_cont : Continuous g := by
    refine Continuous.inner ?_ ?_
    · exact hν_cont.comp_continuous hc_cont fun u ↦ (hS ▸ hc_mem u).1
    · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).mul Real.continuous_cos
        · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).mul Real.continuous_sin
        · exact (Real.continuous_cos.comp (continuous_id.div_const 2)).neg)
  have h2pi_c : c (2 * Real.pi) = c 0 := by
    simpa [c] using mobiusChart_period 0 0
  have h2pi_n : n_ref (2 * Real.pi) = -n_ref 0 := by
    ext i; fin_cases i <;> simp [n_ref, Real.sin_pi, Real.cos_pi]
  have hg_2pi : g (2 * Real.pi) = -g 0 := by
    dsimp [g]
    rw [h2pi_c, h2pi_n, inner_neg_right]
  have hg0_abs : |g 0| = 1 := hg_pm 0
  have hg0_ne : g 0 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hg0_abs; norm_num at hg0_abs
  have h0_mem : (0 : ℝ) ∈ g '' Icc 0 (2 * Real.pi) := by
    rcases lt_or_gt_of_ne hg0_ne with hlt | hgt
    · refine intermediate_value_Icc (by linarith [Real.pi_pos]) hg_cont.continuousOn ?_
      rw [hg_2pi]; exact ⟨hlt.le, by linarith⟩
    · refine intermediate_value_Icc' (by linarith [Real.pi_pos]) hg_cont.continuousOn ?_
      rw [hg_2pi]; exact ⟨by linarith, hgt.le⟩
  obtain ⟨u₀, _, hu₀⟩ := h0_mem
  have habs0 := hg_pm u₀
  rw [hu₀, abs_zero] at habs0
  norm_num at habs0

end MobiusStrip

end Papers.arxiv_1802_05560
