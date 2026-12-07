module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Probability.Density

/-!
# Grüss-Type Covariance Inequality and 3D Doi–Onsager Operator on `S²`

This module formalizes two foundational analytic ingredients from Mohammad Niksirat,
*"A new generalization of Browder's degree"* (`arXiv:1801.03450v4`):

1. **Grüss-type covariance inequality** (`abs_integral_mul_sub_integral_le` and
   `abs_integral_mul_sub_integral_le_eLpNorm`): for a probability measure `μ` and measurable
   functions `f, g : Ω → ℝ` bounded almost everywhere by `M, N ≥ 0`,
   `|(∫ x, f x ∂μ) * (∫ x, g x ∂μ) - ∫ x, f x * g x ∂μ| ≤ M * N`.
2. **Continuity and compactness of the 3D Doi–Onsager integral operator** (`sphereGamma` on
   `sphereOmega σ lam ⊆ sphereH0 σ`): on the unit sphere `S² ⊂ ℝ³` equipped with an
   antipodal-invariant finite Borel measure `σ`, the Doi–Onsager integral operator
   `Γ[u](r) = (∫ e^{-u} dσ)⁻¹ ∫ (‖r × r'‖ - π/4) e^{-u(r')} dσ(r')` is continuous on every
   `L^∞`-ball `Ω_λ = {u ∈ H_0(S²) : ‖u‖_∞ ≤ λ}` (`continuousOn_sphereGamma`) and maps `Ω_λ`
   into a relatively compact subset of `H_0(S²)` (`isCompact_closure_image_sphereGamma`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix BoundedContinuousFunction

namespace Papers.arxiv_1801_03450

/-! ### Part 1: Grüss-Type Covariance Inequality -/

section GrussInequality

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_sq_of_ae_abs_le {f : Ω → ℝ} (hf : Measurable f) {M : ℝ}
    (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) : MemLp f 2 μ := by
  have htop : MemLp f ⊤ μ :=
    memLp_top_of_bound hf.aestronglyMeasurable M (by simpa [Real.norm_eq_abs] using hfM)
  exact htop.mono_exponent le_top

private lemma integral_sub_mean_mul_sub_mean {f g : Ω → ℝ}
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ) ∂μ =
      ∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  set mf : ℝ := ∫ x, f x ∂μ
  set mg : ℝ := ∫ x, g x ∂μ
  have h1 : Integrable (fun x ↦ f x * mg) μ := hf_int.mul_const mg
  have h2 : Integrable (fun x ↦ mf * g x) μ := hg_int.const_mul mf
  have h3 : Integrable (fun _ : Ω ↦ mf * mg) μ := integrable_const (mf * mg)
  have hsub1 : ∫ x, (f x * g x - f x * mg) ∂μ = ∫ x, f x * g x ∂μ - mf * mg := by
    have h := integral_sub hfg_int h1
    simpa [Pi.sub_apply, integral_mul_const, mf] using h
  have hsub2 : ∫ x, (f x * g x - f x * mg - mf * g x) ∂μ =
      (∫ x, f x * g x ∂μ - mf * mg) - mf * mg := by
    have h := integral_sub (hfg_int.sub h1) h2
    simpa [Pi.sub_apply, hsub1, integral_const_mul, mg] using h
  have hadd : ∫ x, (f x * g x - f x * mg - mf * g x + mf * mg) ∂μ =
      ((∫ x, f x * g x ∂μ - mf * mg) - mf * mg) + mf * mg := by
    have h := integral_add ((hfg_int.sub h1).sub h2) h3
    simpa [Pi.add_apply, hsub2, integral_const, probReal_univ] using h
  calc ∫ x, (f x - mf) * (g x - mg) ∂μ
      = ∫ x, (f x * g x - f x * mg - mf * g x + mf * mg) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = ((∫ x, f x * g x ∂μ - mf * mg) - mf * mg) + mf * mg := hadd
    _ = ∫ x, f x * g x ∂μ - mf * mg := by ring

private lemma norm_toLp_sub_mean_le {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    ‖((integrable_sq_of_ae_abs_le hf hfM).sub
      (memLp_const (∫ x, f x ∂μ))).toLp (fun x ↦ f x - ∫ y, f y ∂μ)‖ ≤ M := by
  set mf : ℝ := ∫ x, f x ∂μ
  have hf_mem : MemLp f 2 μ := integrable_sq_of_ae_abs_le hf hfM
  have hf_int : Integrable f μ := hf_mem.integrable one_le_two
  have hf_sq_int : Integrable (fun x ↦ f x ^ 2) μ := hf_mem.integrable_sq
  have hf0_mem : MemLp (fun x ↦ f x - mf) 2 μ := hf_mem.sub (memLp_const mf)
  set F : Lp ℝ 2 μ := hf0_mem.toLp (fun x ↦ f x - mf)
  have hF_sq : ‖F‖ ^ 2 = ∫ x, (f x - mf) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf0_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [F]
    rw [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hsub : ∫ x, (f x ^ 2 - 2 * mf * f x) ∂μ = ∫ x, f x ^ 2 ∂μ - 2 * mf * mf := by
    have h := integral_sub hf_sq_int (hf_int.const_mul (2 * mf))
    simpa [Pi.sub_apply, integral_const_mul, mf] using h
  have hadd : ∫ x, (f x ^ 2 - 2 * mf * f x + mf ^ 2) ∂μ =
      (∫ x, f x ^ 2 ∂μ - 2 * mf * mf) + mf ^ 2 := by
    have h := integral_add (hf_sq_int.sub (hf_int.const_mul (2 * mf))) (integrable_const (mf ^ 2))
    simpa [Pi.add_apply, hsub, integral_const, probReal_univ] using h
  have h_expand : ∫ x, (f x - mf) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - mf ^ 2 := by
    calc ∫ x, (f x - mf) ^ 2 ∂μ
        = ∫ x, (f x ^ 2 - 2 * mf * f x + mf ^ 2) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      _ = (∫ x, f x ^ 2 ∂μ - 2 * mf * mf) + mf ^ 2 := hadd
      _ = ∫ x, f x ^ 2 ∂μ - mf ^ 2 := by ring
  have h_sq_le : ∫ x, f x ^ 2 ∂μ ≤ M ^ 2 := by
    have h_ae : ∀ᵐ x ∂μ, f x ^ 2 ≤ M ^ 2 := hfM.mono fun x hx ↦ by
      have : |f x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      simpa [sq_abs] using this
    calc ∫ x, f x ^ 2 ∂μ ≤ ∫ _ : Ω, M ^ 2 ∂μ :=
          integral_mono_ae hf_sq_int (integrable_const (M ^ 2)) h_ae
      _ = M ^ 2 := by simp
  have h_norm_sq : ‖F‖ ^ 2 ≤ M ^ 2 := by
    linarith [sq_nonneg mf]
  nlinarith [norm_nonneg F]

/-- **Grüss-type covariance inequality** (Lemma 4.5, `main.tex:494–499`) for
bounded measurable functions on a probability space: if `|f| ≤ M` and `|g| ≤ N` almost everywhere
with `0 ≤ M, N`, then `|(∫ x, f x ∂μ) * (∫ x, g x ∂μ) - ∫ x, f x * g x ∂μ| ≤ M * N`. -/
theorem abs_integral_mul_sub_integral_le
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) (hgN : ∀ᵐ x ∂μ, |g x| ≤ N) :
    |(∫ x, f x ∂μ) * (∫ x, g x ∂μ) - ∫ x, f x * g x ∂μ| ≤ M * N := by
  set mf : ℝ := ∫ x, f x ∂μ
  set mg : ℝ := ∫ x, g x ∂μ
  have hf_mem : MemLp f 2 μ := integrable_sq_of_ae_abs_le hf hfM
  have hg_mem : MemLp g 2 μ := integrable_sq_of_ae_abs_le hg hgN
  have hf_int : Integrable f μ := hf_mem.integrable one_le_two
  have hg_int : Integrable g μ := hg_mem.integrable one_le_two
  have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
    hg_int.bdd_mul hf.aestronglyMeasurable hfM
  have hf0_mem : MemLp (fun x ↦ f x - mf) 2 μ := hf_mem.sub (memLp_const mf)
  have hg0_mem : MemLp (fun x ↦ g x - mg) 2 μ := hg_mem.sub (memLp_const mg)
  set F : Lp ℝ 2 μ := hf0_mem.toLp (fun x ↦ f x - mf)
  set G : Lp ℝ 2 μ := hg0_mem.toLp (fun x ↦ g x - mg)
  have h_inner : inner ℝ F G = ∫ x, (f x - mf) * (g x - mg) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf0_mem.coeFn_toLp.and hg0_mem.coeFn_toLp).mono fun x ⟨hx, hy⟩ ↦ ?_)
    dsimp only [F, G]
    rw [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]
  have h_abs : |mf * mg - ∫ x, f x * g x ∂μ| = |inner ℝ F G| := by
    rw [h_inner, integral_sub_mean_mul_sub_mean hf_int hg_int hfg_int, ← abs_neg]
    congr 1; ring
  rw [h_abs]
  exact (abs_real_inner_le_norm F G).trans
    (mul_le_mul (norm_toLp_sub_mean_le hf hM hfM) (norm_toLp_sub_mean_le hg hN hgN)
      (norm_nonneg _) hM)

/-- `L^∞`-seminorm version of the Grüss-type covariance inequality (Lemma 4.5, `main.tex:494–499`),
`abs_integral_mul_sub_integral_le`. -/
theorem abs_integral_mul_sub_integral_le_eLpNorm
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_top : eLpNorm f ⊤ μ ≠ ⊤) (hg_top : eLpNorm g ⊤ μ ≠ ⊤) :
    |(∫ x, f x ∂μ) * (∫ x, g x ∂μ) - ∫ x, f x * g x ∂μ| ≤
      (eLpNorm f ⊤ μ).toReal * (eLpNorm g ⊤ μ).toReal := by
  have hf_top' : eLpNormEssSup f μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf_top
  have hg_top' : eLpNormEssSup g μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact hg_top
  have hf_ae : Filter.Eventually (fun x ↦ |f x| ≤ (eLpNorm f ⊤ μ).toReal) (ae μ) := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun x hx ↦ ?_
    rw [← ENNReal.ofReal_toReal hf_top', ← ofReal_norm] at hx
    simpa [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  have hg_ae : Filter.Eventually (fun x ↦ |g x| ≤ (eLpNorm g ⊤ μ).toReal) (ae μ) := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    refine (ae_le_eLpNormEssSup (f := g) (μ := μ)).mono fun x hx ↦ ?_
    rw [← ENNReal.ofReal_toReal hg_top', ← ofReal_norm] at hx
    simpa [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
  exact abs_integral_mul_sub_integral_le hf hg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hf_ae hg_ae

end GrussInequality

/-! ### Part 2: 3D Doi–Onsager Operator on the Unit Sphere `S²` -/

section DoiOnsagerSphere

/-- The unit sphere `S²` in three-dimensional Euclidean space `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The antipodal map `r ↦ -r` on `S²`. -/
def antipodal (r : S2) : S2 :=
  ⟨-r.1, by simp⟩

@[simp]
lemma coe_antipodal (r : S2) : (antipodal r : EuclideanSpace ℝ (Fin 3)) = -r.1 := by
  dsimp only [antipodal]

@[simp]
lemma antipodal_antipodal (r : S2) : antipodal (antipodal r) = r := by
  ext; simp

lemma continuous_antipodal : Continuous antipodal :=
  Continuous.subtype_mk continuous_subtype_val.neg _

lemma measurable_antipodal : Measurable antipodal :=
  continuous_antipodal.measurable

/-- Standard 3D cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct x.ofLp y.ofLp)

lemma cross3_neg_left (x y : EuclideanSpace ℝ (Fin 3)) : cross3 (-x) y = -cross3 x y := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

lemma cross3_sub_left (x₁ x₂ y : EuclideanSpace ℝ (Fin 3)) :
    cross3 (x₁ - x₂) y = cross3 x₁ y - cross3 x₂ y := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

lemma norm_cross3_le (x y : EuclideanSpace ℝ (Fin 3)) : ‖cross3 x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross3, crossProduct,
    WithLp.ofLp_toLp, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
    Function.comp_apply, Fin.succ_zero_eq_one]
  nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)]

/-- The 3D Doi–Onsager interaction kernel `K(r, r') = ‖r × r'‖ - π / 4` on `S² × S²`. -/
noncomputable def sphereKernel (r r' : S2) : ℝ :=
  ‖cross3 r.1 r'.1‖ - Real.pi / 4

lemma sphereKernel_antipodal_left (r r' : S2) :
    sphereKernel (antipodal r) r' = sphereKernel r r' := by
  simp [sphereKernel, cross3_neg_left]

lemma abs_sphereKernel_le (r r' : S2) : |sphereKernel r r'| ≤ 1 + Real.pi / 4 := by
  have hr : ‖r.1‖ = 1 := by simp
  have hr' : ‖r'.1‖ = 1 := by simp
  have h1 : ‖cross3 r.1 r'.1‖ ≤ 1 := by
    calc ‖cross3 r.1 r'.1‖ ≤ ‖r.1‖ * ‖r'.1‖ := norm_cross3_le r.1 r'.1
      _ = 1 := by rw [hr, hr', mul_one]
  rw [sphereKernel, abs_le]
  constructor
  · linarith [norm_nonneg (cross3 r.1 r'.1), Real.pi_pos]
  · linarith [h1, Real.pi_pos]

lemma abs_sphereKernel_sub_le (r₁ r₂ r' : S2) :
    |sphereKernel r₁ r' - sphereKernel r₂ r'| ≤ dist r₁ r₂ := by
  have hr' : ‖r'.1‖ = 1 := by simp
  calc |sphereKernel r₁ r' - sphereKernel r₂ r'|
      = |‖cross3 r₁.1 r'.1‖ - ‖cross3 r₂.1 r'.1‖| := by simp [sphereKernel]
    _ ≤ ‖cross3 r₁.1 r'.1 - cross3 r₂.1 r'.1‖ := abs_norm_sub_norm_le _ _
    _ = ‖cross3 (r₁.1 - r₂.1) r'.1‖ := by rw [cross3_sub_left]
    _ ≤ ‖r₁.1 - r₂.1‖ * ‖r'.1‖ := norm_cross3_le _ _
    _ = dist r₁ r₂ := by rw [hr', mul_one, Subtype.dist_eq, dist_eq_norm]

lemma continuous_sphereKernel : Continuous (fun p : S2 × S2 ↦ sphereKernel p.1 p.2) := by
  refine Continuous.sub (Continuous.norm ?_) continuous_const
  have hc0 : Continuous (fun p : S2 × S2 ↦ p.1.1 1 * p.2.1 2 - p.1.1 2 * p.2.1 1) := by
    fun_prop
  have hc1 : Continuous (fun p : S2 × S2 ↦ p.1.1 2 * p.2.1 0 - p.1.1 0 * p.2.1 2) := by
    fun_prop
  have hc2 : Continuous (fun p : S2 × S2 ↦ p.1.1 0 * p.2.1 1 - p.1.1 1 * p.2.1 0) := by
    fun_prop
  have h_toLp : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
  refine h_toLp.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

/-- The closed Hilbert subspace `H_0(S²)` of antipodal-even, zero-mean functions in `L²(S², σ)`. -/
def sphereH0 (σ : Measure S2) [IsFiniteMeasure σ] [Fact (MeasurePreserving antipodal σ σ)] :
    Submodule ℝ (Lp ℝ 2 σ) where
  carrier := {u | (u =ᵐ[σ] fun r ↦ u (antipodal r)) ∧ ∫ r, u r ∂σ = 0}
  zero_mem' := by
    have hmp : MeasurePreserving antipodal σ σ := Fact.out
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 σ,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_zero ℝ 2 σ)] with r hr1 hr2
      rw [hr1, hr2]
      simp
    · exact (integral_congr_ae (Lp.coeFn_zero ℝ 2 σ)).trans (integral_zero S2 ℝ)
  add_mem' {u v} hu hv := by
    have hmp : MeasurePreserving antipodal σ σ := Fact.out
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_add u v,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_add u v), hu.1, hv.1] with r h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
    · rw [integral_congr_ae (Lp.coeFn_add u v)]
      have h_add_fn : (fun r ↦ ((u : S2 → ℝ) + (v : S2 → ℝ)) r) = (fun r ↦ u r + v r) := rfl
      rw [h_add_fn,
        integral_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two),
        hu.2, hv.2, add_zero]
  smul_mem' c {u} hu := by
    have hmp : MeasurePreserving antipodal σ σ := Fact.out
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c u,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c u), hu.1] with r h1 h2 h3
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
    · rw [integral_congr_ae (Lp.coeFn_smul c u)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hu.2, mul_zero]

instance instIsClosedSphereH0 (σ : Measure S2) [IsFiniteMeasure σ]
    [Fact (MeasurePreserving antipodal σ σ)] :
    IsClosed (sphereH0 σ : Set (Lp ℝ 2 σ)) := by
  have hmp : MeasurePreserving antipodal σ σ := Fact.out
  let T_anti : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ :=
    (Lp.compMeasurePreservingₗᵢ ℝ antipodal hmp).toContinuousLinearMap
  let oneLp : Lp ℝ 2 σ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let T_int : Lp ℝ 2 σ →L[ℝ] ℝ := innerSL ℝ oneLp
  have h_eq : (sphereH0 σ : Set (Lp ℝ 2 σ)) =
      {u | T_anti u = u} ∩ {u | T_int u = 0} := by
    ext u
    simp only [SetLike.mem_coe, sphereH0, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr ?_ ?_
    · rw [Lp.ext_iff]
      refine ⟨fun h ↦ EventuallyEq.trans (Lp.coeFn_compMeasurePreserving u hmp) h.symm,
        fun h ↦ (EventuallyEq.trans (Lp.coeFn_compMeasurePreserving u hmp).symm h).symm⟩
    · have h1 : T_int u = ∫ r, u r ∂σ := by
        simp only [T_int, oneLp, innerSL_apply_apply, L2.inner_def]
        refine integral_congr_ae ((memLp_const (p := 2) (1 : ℝ)).coeFn_toLp.mono fun r hr ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, hr, mul_one]
      rw [h1]
  rw [h_eq]
  exact (isClosed_eq T_anti.continuous continuous_id).inter
    (isClosed_eq T_int.continuous continuous_const)

/-- The `L^∞`-bounded subset `Ω_λ = {u ∈ H_0(S²) : ‖u‖_∞ ≤ λ}`. -/
def sphereOmega (σ : Measure S2) [IsFiniteMeasure σ]
    [Fact (MeasurePreserving antipodal σ σ)] (lam : ℝ) :
    Set (sphereH0 σ) :=
  {u | eLpNorm (u : Lp ℝ 2 σ) ⊤ σ ≤ ENNReal.ofReal lam}

/-- Normalization denominator `∫_{S²} e^{-u(r')} dσ(r')`. -/
noncomputable def sphereDenom (σ : Measure S2) (u : Lp ℝ 2 σ) : ℝ :=
  ∫ r', Real.exp (-u r') ∂σ

/-- Unnormalized Doi–Onsager integral `∫_{S²} K(r, r') e^{-u(r')} dσ(r')`. -/
noncomputable def sphereNum (σ : Measure S2) (u : Lp ℝ 2 σ) (r : S2) : ℝ :=
  ∫ r', sphereKernel r r' * Real.exp (-u r') ∂σ

private lemma ae_abs_le_of_mem_sphereOmega {σ : Measure S2} [IsFiniteMeasure σ]
    [Fact (MeasurePreserving antipodal σ σ)] {lam : ℝ} {u : sphereH0 σ}
    (hu : u ∈ sphereOmega σ lam) :
    ∀ᵐ r' ∂σ, |(u : Lp ℝ 2 σ) r'| ≤ max lam 0 := by
  have hu' : eLpNormEssSup (u : Lp ℝ 2 σ) σ ≤ ENNReal.ofReal lam := by
    rw [sphereOmega, Set.mem_ofPred_eq,
      eLpNorm_exponent_top (Lp.aestronglyMeasurable (u : Lp ℝ 2 σ))] at hu
    exact hu
  refine (ae_le_eLpNormEssSup (f := (u : Lp ℝ 2 σ)) (μ := σ)).mono fun r' hr' ↦ ?_
  have h1 : ‖(u : Lp ℝ 2 σ) r'‖ₑ ≤ ENNReal.ofReal (max lam 0) :=
    hr'.trans (hu'.trans (ENNReal.ofReal_le_ofReal (le_max_left lam 0)))
  rw [← ofReal_norm] at h1
  simpa [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff (le_max_right lam 0)).mp h1

private lemma exp_integrable_of_ae_abs_le {σ : Measure S2} [IsFiniteMeasure σ]
    {u : Lp ℝ 2 σ} {B : ℝ} (huB : ∀ᵐ r' ∂σ, |u r'| ≤ B) :
    Integrable (fun r' ↦ Real.exp (-u r')) σ := by
  refine Integrable.mono' (integrable_const (Real.exp B))
    (Real.measurable_exp.comp_aemeasurable
      (Lp.aestronglyMeasurable u).neg.aemeasurable).aestronglyMeasurable
    (huB.mono fun r' hr' ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  linarith [(abs_le.mp hr').1]

private lemma sphereDenom_pos_of_ae_abs_le {σ : Measure S2} [IsFiniteMeasure σ] [NeZero σ]
    {u : Lp ℝ 2 σ} {B : ℝ} (huB : ∀ᵐ r' ∂σ, |u r'| ≤ B) :
    0 < sphereDenom σ u := by
  have hint : Integrable (fun r' ↦ Real.exp (-u r')) σ := exp_integrable_of_ae_abs_le huB
  have hlow : Filter.Eventually (fun r' ↦ Real.exp (-B) ≤ Real.exp (-u r')) (ae σ) :=
    huB.mono fun r' hr' ↦ Real.exp_le_exp.mpr (by linarith [(abs_le.mp hr').2])
  have hmeas : 0 < (σ Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr ‹NeZero σ›.out) (measure_ne_top σ _)
  calc 0 < (σ Set.univ).toReal * Real.exp (-B) := mul_pos hmeas (Real.exp_pos _)
    _ = ∫ _ : S2, Real.exp (-B) ∂σ := by simp [Measure.real]
    _ ≤ sphereDenom σ u := integral_mono_ae (integrable_const _) hint hlow

/-- Bounded continuous representative of the unprojected Doi–Onsager integral operator. -/
noncomputable def sphereRawBCF (σ : Measure S2) (u : Lp ℝ 2 σ) : S2 →ᵇ ℝ := by
  classical
  exact if h : Integrable (fun r' ↦ Real.exp (-u r')) σ ∧ 0 < sphereDenom σ u then
    { toFun := fun r ↦ (sphereDenom σ u)⁻¹ * sphereNum σ u r
      continuous_toFun := by
        refine LipschitzWith.continuous (K := 1) fun r₁ r₂ ↦ ?_
        rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
          ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq]
        have h_int1 : Integrable (fun r' ↦ sphereKernel r₁ r' * Real.exp (-u r')) σ :=
          h.1.bdd_mul
            (continuous_sphereKernel.comp
              (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun r' ↦ abs_sphereKernel_le r₁ r')
        have h_int2 : Integrable (fun r' ↦ sphereKernel r₂ r' * Real.exp (-u r')) σ :=
          h.1.bdd_mul
            (continuous_sphereKernel.comp
              (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun r' ↦ abs_sphereKernel_le r₂ r')
        have h_int_diff : Integrable
            (fun r' ↦ (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-u r')) σ :=
          h.1.bdd_mul (c := 2 * (1 + Real.pi / 4))
            ((continuous_sphereKernel.comp (continuous_const.prodMk continuous_id)).sub
              (continuous_sphereKernel.comp
                (continuous_const.prodMk continuous_id))).aestronglyMeasurable
            (ae_of_all _ fun r' ↦ by
              rw [Real.norm_eq_abs]
              linarith [abs_sub (sphereKernel r₁ r') (sphereKernel r₂ r'),
                abs_sphereKernel_le r₁ r', abs_sphereKernel_le r₂ r'])
        have h_diff : sphereNum σ u r₁ - sphereNum σ u r₂ =
            ∫ r', (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-u r') ∂σ := by
          rw [sphereNum, sphereNum, ← integral_sub h_int1 h_int2]
          exact integral_congr_ae (ae_of_all _ fun r' ↦ by ring)
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h.2), h_diff]
        have h_le : |∫ r', (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-u r') ∂σ| ≤
            dist r₁ r₂ * sphereDenom σ u := by
          calc |∫ r', (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-u r') ∂σ|
              ≤ ∫ r', |(sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-u r')| ∂σ :=
                abs_integral_le_integral_abs
            _ ≤ ∫ r', dist r₁ r₂ * Real.exp (-u r') ∂σ := by
                refine integral_mono_ae h_int_diff.norm (h.1.const_mul _)
                  (ae_of_all _ fun r' ↦ ?_)
                dsimp only
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right (abs_sphereKernel_sub_le r₁ r₂ r')
                  (Real.exp_nonneg _)
            _ = dist r₁ r₂ * sphereDenom σ u := integral_const_mul _ _
        rw [inv_mul_le_iff₀ h.2]
        linarith
      map_bounded' := by
        refine ⟨2 * (1 + Real.pi / 4), fun r₁ r₂ ↦ ?_⟩
        have hbound : ∀ r : S2, |(sphereDenom σ u)⁻¹ * sphereNum σ u r| ≤ 1 + Real.pi / 4 := by
          intro r
          have h_int : Integrable (fun r' ↦ sphereKernel r r' * Real.exp (-u r')) σ :=
            h.1.bdd_mul
              (continuous_sphereKernel.comp
                (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (ae_of_all _ fun r' ↦ abs_sphereKernel_le r r')
          rw [abs_mul, abs_of_pos (inv_pos.mpr h.2), inv_mul_le_iff₀ h.2]
          calc |sphereNum σ u r|
              ≤ ∫ r', |sphereKernel r r' * Real.exp (-u r')| ∂σ := abs_integral_le_integral_abs
            _ ≤ ∫ r', (1 + Real.pi / 4) * Real.exp (-u r') ∂σ := by
                refine integral_mono_ae h_int.norm (h.1.const_mul _) (ae_of_all _ fun r' ↦ ?_)
                dsimp only
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right (abs_sphereKernel_le r r') (Real.exp_nonneg _)
            _ = (1 + Real.pi / 4) * sphereDenom σ u := integral_const_mul _ _
            _ = sphereDenom σ u * (1 + Real.pi / 4) := mul_comm _ _
        rw [dist_eq_norm, Real.norm_eq_abs]
        linarith [abs_sub ((sphereDenom σ u)⁻¹ * sphereNum σ u r₁)
          ((sphereDenom σ u)⁻¹ * sphereNum σ u r₂), hbound r₁, hbound r₂] }
  else 0

private lemma sphereRawBCF_apply_of_mem_sphereOmega {σ : Measure S2} [IsFiniteMeasure σ] [NeZero σ]
    [Fact (MeasurePreserving antipodal σ σ)] {lam : ℝ} {u : sphereH0 σ}
    (hu : u ∈ sphereOmega σ lam) (r : S2) :
    sphereRawBCF σ (u : Lp ℝ 2 σ) r = (sphereDenom σ u)⁻¹ * sphereNum σ u r := by
  have huB := ae_abs_le_of_mem_sphereOmega hu
  have h : Integrable (fun r' ↦ Real.exp (-(u : Lp ℝ 2 σ) r')) σ ∧ 0 < sphereDenom σ u :=
    ⟨exp_integrable_of_ae_abs_le huB, sphereDenom_pos_of_ae_abs_le huB⟩
  simp [sphereRawBCF, h]

private lemma abs_sphereRawBCF_le_of_mem_sphereOmega {σ : Measure S2} [IsFiniteMeasure σ] [NeZero σ]
    [Fact (MeasurePreserving antipodal σ σ)] {lam : ℝ} {u : sphereH0 σ}
    (hu : u ∈ sphereOmega σ lam) (r : S2) :
    |sphereRawBCF σ (u : Lp ℝ 2 σ) r| ≤ 1 + Real.pi / 4 := by
  have huB := ae_abs_le_of_mem_sphereOmega hu
  have hint := exp_integrable_of_ae_abs_le huB
  have hpos := sphereDenom_pos_of_ae_abs_le huB
  have h_int : Integrable (fun r' ↦ sphereKernel r r' * Real.exp (-(u : Lp ℝ 2 σ) r')) σ :=
    hint.bdd_mul
      (continuous_sphereKernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun r' ↦ abs_sphereKernel_le r r')
  rw [sphereRawBCF_apply_of_mem_sphereOmega hu, abs_mul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_le_iff₀ hpos]
  calc |sphereNum σ u r|
      ≤ ∫ r', |sphereKernel r r' * Real.exp (-(u : Lp ℝ 2 σ) r')| ∂σ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ r', (1 + Real.pi / 4) * Real.exp (-(u : Lp ℝ 2 σ) r') ∂σ := by
        refine integral_mono_ae h_int.norm (hint.const_mul _) (ae_of_all _ fun r' ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (abs_sphereKernel_le r r') (Real.exp_nonneg _)
    _ = (1 + Real.pi / 4) * sphereDenom σ u := integral_const_mul _ _
    _ = sphereDenom σ u * (1 + Real.pi / 4) := mul_comm _ _

private lemma lipschitzWith_sphereRawBCF_of_mem_sphereOmega {σ : Measure S2} [IsFiniteMeasure σ]
    [NeZero σ] [Fact (MeasurePreserving antipodal σ σ)] {lam : ℝ} {u : sphereH0 σ}
    (hu : u ∈ sphereOmega σ lam) :
    LipschitzWith 1 (sphereRawBCF σ (u : Lp ℝ 2 σ) : S2 → ℝ) := by
  intro r₁ r₂
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq,
    sphereRawBCF_apply_of_mem_sphereOmega hu, sphereRawBCF_apply_of_mem_sphereOmega hu]
  have huB := ae_abs_le_of_mem_sphereOmega hu
  have hint := exp_integrable_of_ae_abs_le huB
  have hpos := sphereDenom_pos_of_ae_abs_le huB
  have h_int1 : Integrable (fun r' ↦ sphereKernel r₁ r' * Real.exp (-(u : Lp ℝ 2 σ) r')) σ :=
    hint.bdd_mul
      (continuous_sphereKernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun r' ↦ abs_sphereKernel_le r₁ r')
  have h_int2 : Integrable (fun r' ↦ sphereKernel r₂ r' * Real.exp (-(u : Lp ℝ 2 σ) r')) σ :=
    hint.bdd_mul
      (continuous_sphereKernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun r' ↦ abs_sphereKernel_le r₂ r')
  have h_int_diff : Integrable
      (fun r' ↦ (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-(u : Lp ℝ 2 σ) r')) σ :=
    hint.bdd_mul (c := 2 * (1 + Real.pi / 4))
      ((continuous_sphereKernel.comp (continuous_const.prodMk continuous_id)).sub
        (continuous_sphereKernel.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun r' ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_sub (sphereKernel r₁ r') (sphereKernel r₂ r'),
          abs_sphereKernel_le r₁ r', abs_sphereKernel_le r₂ r'])
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  have h_diff : sphereNum σ u r₁ - sphereNum σ u r₂ =
      ∫ r', (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-(u : Lp ℝ 2 σ) r') ∂σ := by
    rw [sphereNum, sphereNum, ← integral_sub h_int1 h_int2]
    exact integral_congr_ae (ae_of_all _ fun r' ↦ by ring)
  rw [h_diff]
  calc |∫ r', (sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-(u : Lp ℝ 2 σ) r') ∂σ|
      ≤ ∫ r', |(sphereKernel r₁ r' - sphereKernel r₂ r') * Real.exp (-(u : Lp ℝ 2 σ) r')| ∂σ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ r', dist r₁ r₂ * Real.exp (-(u : Lp ℝ 2 σ) r') ∂σ := by
        refine integral_mono_ae h_int_diff.norm (hint.const_mul _)
          (ae_of_all _ fun r' ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (abs_sphereKernel_sub_le r₁ r₂ r') (Real.exp_nonneg _)
    _ = dist r₁ r₂ * sphereDenom σ u := integral_const_mul _ _
    _ = sphereDenom σ u * dist r₁ r₂ := mul_comm _ _

/-- The 3D Doi–Onsager integral operator $\Gamma : H_0(S^2) \to H_0(S^2)$ (Eq. (1.7),
`main.tex:82–85`), obtained by embedding the continuous integral operator
`sphereRawBCF` into `L²(S², σ)` and projecting onto `H_0(S²)`. -/
noncomputable def sphereGamma (σ : Measure S2) [IsFiniteMeasure σ]
    [Fact (MeasurePreserving antipodal σ σ)] (u : sphereH0 σ) : sphereH0 σ :=
  ⟨(sphereH0 σ).starProjection
      (BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ (u : Lp ℝ 2 σ))),
    Submodule.starProjection_apply_mem _ _⟩

/-- Whenever `∫ r, sphereKernel r r' ∂σ = 0` for all `r'` (for instance, for a rotationally
balanced measure on `S²`), `sphereGamma σ u` already lies in `H_0(S²)` without projection. -/
theorem coe_sphereGamma_eq_toLp_of_integral_kernel_eq_zero (σ : Measure S2)
    [IsFiniteMeasure σ] [NeZero σ] [Fact (MeasurePreserving antipodal σ σ)]
    (h_bal : ∀ r' : S2, ∫ r, sphereKernel r r' ∂σ = 0)
    {lam : ℝ} {u : sphereH0 σ} (hu : u ∈ sphereOmega σ lam) :
    ((sphereGamma σ u : sphereH0 σ) : Lp ℝ 2 σ) =
      BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ (u : Lp ℝ 2 σ)) := by
  set g : Lp ℝ 2 σ := BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ (u : Lp ℝ 2 σ))
  have hg_mem : g ∈ sphereH0 σ := by
    have hmp : MeasurePreserving antipodal σ σ := Fact.out
    have hg_ae : g =ᵐ[σ] sphereRawBCF σ (u : Lp ℝ 2 σ) :=
      BoundedContinuousFunction.coeFn_toLp 2 σ ℝ _
    refine ⟨?_, ?_⟩
    · filter_upwards [hg_ae, hmp.quasiMeasurePreserving.ae hg_ae] with r h1 h2
      rw [h1, h2, sphereRawBCF_apply_of_mem_sphereOmega hu,
        sphereRawBCF_apply_of_mem_sphereOmega hu]
      simp [sphereNum, sphereKernel_antipodal_left]
    · rw [integral_congr_ae hg_ae]
      simp_rw [sphereRawBCF_apply_of_mem_sphereOmega hu, sphereNum]
      rw [integral_const_mul]
      have h_int_prod : Integrable
          (Function.uncurry fun r r' ↦ sphereKernel r r' * Real.exp (-(u : Lp ℝ 2 σ) r'))
          (σ.prod σ) := by
        have huB := ae_abs_le_of_mem_sphereOmega hu
        have h_snd : AEStronglyMeasurable
            (fun p : S2 × S2 ↦ Real.exp (-(u : Lp ℝ 2 σ) p.2)) (σ.prod σ) :=
          (Real.measurable_exp.comp_aemeasurable
            ((Lp.aestronglyMeasurable (u : Lp ℝ 2 σ)).neg.aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)).aestronglyMeasurable
        refine Integrable.mono' (integrable_const ((1 + Real.pi / 4) * Real.exp (max lam 0)))
          (continuous_sphereKernel.aestronglyMeasurable.mul h_snd) ?_
        filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd huB] with p hp
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (abs_sphereKernel_le p.1 p.2) (Real.exp_le_exp.mpr ?_)
          (Real.exp_nonneg _) (by positivity)
        linarith [(abs_le.mp hp).1]
      rw [integral_integral_swap h_int_prod]
      have h_zero : ∀ r' : S2,
          ∫ r, sphereKernel r r' * Real.exp (-(u : Lp ℝ 2 σ) r') ∂σ = 0 := fun r' ↦ by
        rw [integral_mul_const, h_bal r', zero_mul]
      simp [h_zero]
  exact Submodule.starProjection_eq_self_iff.mpr hg_mem

/-- **Theorem 1.1 (Continuity on `Ω_λ`, `main.tex:102–109`)**: For every `λ ∈ ℝ`, the 3D
Doi–Onsager operator `sphereGamma σ` is continuous on `Ω_λ = {u ∈ H_0(S²) : ‖u‖_∞ ≤ λ}` with
respect to the `L²(S², σ)` topology. -/
theorem continuousOn_sphereGamma (σ : Measure S2) [IsFiniteMeasure σ] [NeZero σ]
    [Fact (MeasurePreserving antipodal σ σ)] (lam : ℝ) :
    ContinuousOn (sphereGamma σ) (sphereOmega σ lam) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u u₀ hu_tendsto
  refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  have hLp_tendsto : Tendsto (fun k ↦ ((u (φ k)).1 : Lp ℝ 2 σ)) atTop (𝓝 (u₀.1 : Lp ℝ 2 σ)) :=
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto u₀).comp (hu_tendsto.comp hφ)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hLp_tendsto).exists_seq_tendsto_ae
  refine ⟨ψ, ?_⟩
  let v : ℕ → sphereOmega σ lam := fun k ↦ u (φ (ψ k))
  set B : ℝ := max lam 0
  have h_exp_tendsto : Filter.Eventually
      (fun r' ↦ Tendsto (fun k ↦ Real.exp (-((v k).1 : Lp ℝ 2 σ) r'))
        atTop (𝓝 (Real.exp (-(u₀.1 : Lp ℝ 2 σ) r')))) (ae σ) :=
    hψ_ae.mono fun r' hr' ↦ (Real.continuous_exp.tendsto _).comp hr'.neg
  have h_exp_meas : ∀ k, AEStronglyMeasurable (fun r' ↦ Real.exp (-((v k).1 : Lp ℝ 2 σ) r')) σ :=
    fun k ↦ (Real.measurable_exp.comp_aemeasurable
      (Lp.aestronglyMeasurable ((v k).1 : Lp ℝ 2 σ)).neg.aemeasurable).aestronglyMeasurable
  have h_exp_bound : ∀ k, ∀ᵐ r' ∂σ, ‖Real.exp (-((v k).1 : Lp ℝ 2 σ) r')‖ ≤ Real.exp B :=
    fun k ↦ (ae_abs_le_of_mem_sphereOmega (v k).2).mono fun r' hr' ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      linarith [(abs_le.mp hr').1]
  have h_denom_tendsto : Tendsto (fun k ↦ sphereDenom σ (v k).1) atTop (𝓝 (sphereDenom σ u₀.1)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp B) h_exp_meas
      (integrable_const _) h_exp_bound h_exp_tendsto
  have h_denom_pos : 0 < sphereDenom σ u₀.1 :=
    sphereDenom_pos_of_ae_abs_le (ae_abs_le_of_mem_sphereOmega u₀.2)
  have h_ptwise : ∀ r : S2, Tendsto (fun k ↦ sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ) r)
      atTop (𝓝 (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ) r)) := by
    intro r
    simp_rw [sphereRawBCF_apply_of_mem_sphereOmega (v _).2,
      sphereRawBCF_apply_of_mem_sphereOmega u₀.2]
    refine (h_denom_tendsto.inv₀ h_denom_pos.ne').mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (1 + Real.pi / 4) * Real.exp B)
      (fun k ↦ (continuous_sphereKernel.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul (h_exp_meas k))
      (integrable_const _) ?_ ?_
    · intro k
      filter_upwards [h_exp_bound k] with r' hr'
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (abs_sphereKernel_le r r') hr' (norm_nonneg _) (by positivity)
    · filter_upwards [h_exp_tendsto] with r' hr'
      exact tendsto_const_nhds.mul hr'
  have h_sq_tendsto : Tendsto
      (fun k ↦ ∫ r, (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ) r -
        sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ) r) ^ 2 ∂σ)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : S2, (0 : ℝ) ∂σ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (2 * (1 + Real.pi / 4)) ^ 2)
      (fun k ↦ ((sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ)).continuous.sub
        (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ)).continuous).aestronglyMeasurable.pow 2)
      (integrable_const _) ?_ ?_
    · intro k
      refine ae_of_all _ fun r ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := abs_sphereRawBCF_le_of_mem_sphereOmega (v k).2 r
      have h2 := abs_sphereRawBCF_le_of_mem_sphereOmega u₀.2 r
      have h3 : |sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ) r - sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ) r| ≤
          2 * (1 + Real.pi / 4) := by
        linarith [abs_sub (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ) r)
          (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ) r)]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      simpa [sq_abs] using h4
    · refine ae_of_all _ fun r ↦ ?_
      have hlim := ((h_ptwise r).sub_const (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ) r)).pow 2
      simpa using hlim
  have h_toLp_tendsto : Tendsto
      (fun k ↦ BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ)))
      atTop (𝓝 (BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_norm_sq : ∀ k,
        ‖BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ)) -
          BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ))‖ ^ 2 =
        ∫ r, (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ) r -
          sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ) r) ^ 2 ∂σ := by
      intro k
      set fk := BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ))
      set f0 := BoundedContinuousFunction.toLp 2 σ ℝ (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ))
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (((Lp.coeFn_sub fk f0).and
        ((BoundedContinuousFunction.coeFn_toLp 2 σ ℝ (sphereRawBCF σ ((v k).1 : Lp ℝ 2 σ))).and
          (BoundedContinuousFunction.coeFn_toLp 2 σ ℝ
            (sphereRawBCF σ (u₀.1 : Lp ℝ 2 σ))))).mono fun r ⟨hsub, hfk, hf0⟩ ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hfk, hf0]
      ring
    have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp h_sq_tendsto
    rw [Real.sqrt_zero] at h_sqrt
    refine h_sqrt.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← h_norm_sq k, Real.sqrt_sq (norm_nonneg _)]
  have h_proj_cont : Continuous (fun g : Lp ℝ 2 σ ↦
      (⟨(sphereH0 σ).starProjection g, Submodule.starProjection_apply_mem _ _⟩ : sphereH0 σ)) :=
    (sphereH0 σ).starProjection.continuous.subtype_mk _
  exact (h_proj_cont.tendsto _).comp h_toLp_tendsto

/-- **Theorem 1.1 (Compactness on `Ω_λ`, `main.tex:102–109`)**: For every `λ ∈ ℝ`, the image of
`Ω_λ = {u ∈ H_0(S²) : ‖u‖_∞ ≤ λ}` under `sphereGamma σ` has compact closure in `H_0(S²)`. -/
theorem isCompact_closure_image_sphereGamma (σ : Measure S2) [IsFiniteMeasure σ] [NeZero σ]
    [Fact (MeasurePreserving antipodal σ σ)] (lam : ℝ) :
    IsCompact (closure (sphereGamma σ '' sphereOmega σ lam)) := by
  let A : Set (S2 →ᵇ ℝ) :=
    (fun u : sphereH0 σ ↦ sphereRawBCF σ (u : Lp ℝ 2 σ)) '' sphereOmega σ lam
  let K : Set ℝ := Set.Icc (-(1 + Real.pi / 4)) (1 + Real.pi / 4)
  have h_equi : Equicontinuous ((↑) : A → S2 → ℝ) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun r₁ r₂ hr ⟨f, u, hu, hfu⟩ ↦ ?_⟩
    subst hfu
    have hlip := lipschitzWith_sphereRawBCF_of_mem_sphereOmega hu r₁ r₂
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hlip
    exact lt_of_le_of_lt hlip hr
  have hA_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K isCompact_Icc A
      (fun f r ⟨u, hu, hfu⟩ ↦ by
        rw [← hfu]
        exact abs_le.mp (abs_sphereRawBCF_le_of_mem_sphereOmega hu r))
      h_equi
  let Φ : (S2 →ᵇ ℝ) → sphereH0 σ := fun f ↦
    ⟨(sphereH0 σ).starProjection (BoundedContinuousFunction.toLp 2 σ ℝ f),
      Submodule.starProjection_apply_mem _ _⟩
  have hΦ_cont : Continuous Φ :=
    ((sphereH0 σ).starProjection.continuous.comp
      (BoundedContinuousFunction.toLp 2 σ ℝ).continuous).subtype_mk _
  have h_img : sphereGamma σ '' sphereOmega σ lam = Φ '' A := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨sphereRawBCF σ (u : Lp ℝ 2 σ), ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [h_img]
  have hΦ_compact : IsCompact (Φ '' closure A) := hA_compact.image hΦ_cont
  exact hΦ_compact.of_isClosed_subset isClosed_closure
    (hΦ_compact.isClosed.closure_subset_iff.mpr (Set.image_mono subset_closure))

section SurfaceMeasure

open scoped Pointwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Canonical rotational-invariant surface measure on `S² ⊂ ℝ³`, defined via Mathlib's
spherical measure `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere` (normalized so that
the area of `S²` is `4π`; see `sphereSurfaceMeasure_univ`). -/
noncomputable def sphereSurfaceMeasure : Measure S2 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

instance instIsFiniteMeasureSphereSurfaceMeasure :
    IsFiniteMeasure sphereSurfaceMeasure := by
  rw [sphereSurfaceMeasure]; infer_instance

scoped instance instNeZeroSphereSurfaceMeasure :
    NeZero sphereSurfaceMeasure := by
  rw [neZero_iff, ne_eq, ← Measure.measure_univ_eq_zero, sphereSurfaceMeasure,
    Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  have hdim3 : Module.finrank ℝ E3 = 3 := by simp
  rw [hdim3, ENNReal.ofReal_one, one_pow, one_mul]
  intro h
  simp at h
  linarith [Real.pi_pos]

private lemma e2_mem_S2 : !₂[(0 : ℝ), 0, 1] ∈ Metric.sphere (0 : E3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

private def e2S2 : S2 := ⟨!₂[0, 0, 1], e2_mem_S2⟩

private lemma cross3_smul_left (c : ℝ) (x y : E3) : cross3 (c • x) y = c • cross3 x y := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

private lemma norm_cross3_sq (x y : E3) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross3, crossProduct,
    WithLp.ofLp_toLp, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
    Function.comp_apply, Fin.succ_zero_eq_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_cross3_linearIsometryEquiv (T : E3 ≃ₗᵢ[ℝ] E3) (x y : E3) :
    ‖cross3 (T x) (T y)‖ = ‖cross3 x y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_cross3_sq, norm_cross3_sq,
    T.norm_map, T.norm_map, T.inner_map_map]

private lemma measurePreserving_sphereOfLinearIsometryEquiv (T : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (fun r : S2 ↦ (⟨T r.1, by simp⟩ : S2))
      sphereSurfaceMeasure sphereSurfaceMeasure := by
  let f : S2 → S2 := fun r ↦ ⟨T r.1, by simp⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (T.continuous.comp continuous_subtype_val) _
  refine ⟨hf_cont.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf_cont.measurable hs]
  have hs' : MeasurableSet (f ⁻¹' s) := hs.preimage hf_cont.measurable
  rw [sphereSurfaceMeasure, Measure.toSphere_apply' (volume : Measure E3) hs,
    Measure.toSphere_apply' (volume : Measure E3) hs']
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (f ⁻¹' s)) =
      T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_preimage, f]
    constructor
    · rintro ⟨t, ht, _, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨t, ht, T r.1, ⟨⟨T r.1, by simp⟩, hr, rfl⟩, (T.map_smul t r.1).symm⟩
    · rintro ⟨t, ht, _, ⟨r, hr, rfl⟩, hTx⟩
      refine ⟨t, ht, T.symm r.1, ⟨⟨T.symm r.1, by simp⟩, ?_, rfl⟩, ?_⟩
      · change (⟨T (T.symm r.1), _⟩ : S2) ∈ s
        have hsub : (⟨T (T.symm r.1), by simp⟩ : S2) = r := by ext1; simp
        rwa [hsub]
      · apply T.injective
        change T (t • T.symm r.1) = T x
        rw [T.map_smul, T.apply_symm_apply]
        exact hTx
  rw [hset]
  let e : E3 ≃ᵐ E3 := T.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : E3 → E3) = T := rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [he_coe]; exact T.measurePreserving
  change volume (e ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s))) = _
  exact hmp.measure_preimage_equiv _

/-- The antipodal map preserves `sphereSurfaceMeasure`. -/
theorem measurePreserving_antipodal_sphereSurfaceMeasure :
    MeasurePreserving antipodal sphereSurfaceMeasure sphereSurfaceMeasure :=
  measurePreserving_sphereOfLinearIsometryEquiv
    { toLinearEquiv :=
        { toFun := fun x : E3 ↦ -x
          invFun := fun x : E3 ↦ -x
          left_inv := neg_neg
          right_inv := neg_neg
          map_add' := neg_add
          map_smul' := fun c x ↦ by simp [smul_neg] }
      norm_map' := norm_neg }

scoped instance instFactMeasurePreservingAntipodalSphereSurfaceMeasure :
    Fact (MeasurePreserving antipodal sphereSurfaceMeasure sphereSurfaceMeasure) :=
  ⟨measurePreserving_antipodal_sphereSurfaceMeasure⟩

private lemma exists_linearIsometryEquiv_apply_eq (r₁ r₂ : S2) :
    ∃ T : E3 ≃ₗᵢ[ℝ] E3, T r₁.1 = r₂.1 := by
  by_cases h : r₁ = r₂
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, by rw [h]; rfl⟩
  · let w : E3 := r₁.1 - r₂.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (fun h0 ↦ h (Subtype.ext h0))
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let L : E3 →ₗ[ℝ] E3 :=
      { toFun := fun x ↦ x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by
          rw [inner_add_right, mul_add, add_div, add_smul]
          module
        map_smul' := fun c x ↦ by
          rw [inner_smul_right, RingHom.id_apply]
          have h1 : 2 * (c * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2 = c * (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) := by ring
          rw [h1]; module }
    let T : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometry.toLinearIsometryEquiv
      { toLinearMap := L
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq]
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
            real_inner_comm x w, real_inner_self_eq_norm_sq w]
          field_simp [hw_sq]
          ring } rfl
    refine ⟨T, ?_⟩
    change r₁.1 - (2 * ⟪w, r₁.1⟫_ℝ / ‖w‖ ^ 2) • w = r₂.1
    have h1 : ‖r₁.1‖ = 1 := by simp
    have h2 : ‖r₂.1‖ = 1 := by simp
    have h_norm_w : ‖w‖ ^ 2 = 2 - 2 * ⟪r₁.1, r₂.1⟫_ℝ := by
      dsimp only [w]
      rw [norm_sub_sq_real, h1, h2]; ring
    have h_in : ⟪w, r₁.1⟫_ℝ = 1 - ⟪r₁.1, r₂.1⟫_ℝ := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, h1, real_inner_comm r₂.1 r₁.1]; norm_num
    have h_in_ne : 1 - ⟪r₁.1, r₂.1⟫_ℝ ≠ 0 := by
      intro h0
      apply hw_sq
      rw [h_norm_w]
      linarith
    have hcoeff : 2 * ⟪w, r₁.1⟫_ℝ / ‖w‖ ^ 2 = 1 := by
      rw [h_norm_w, h_in]
      field_simp [h_in_ne]
    rw [hcoeff, one_smul]
    dsimp only [w]
    abel

private lemma norm_cross3_e2S2 (x : E3) :
    ‖cross3 x e2S2.1‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, cross3, crossProduct, e2S2]
  ring

private lemma continuous_cross3_e2S2 : Continuous (fun x : E3 ↦ ‖cross3 x e2S2.1‖) := by
  simp_rw [norm_cross3_e2S2]
  fun_prop

private lemma integral_one_sub_sq_mul_sqrt :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 3 * Real.pi / 8 :=
  calc
    _ = ∫ x in Real.sin (-(Real.pi / 2))..Real.sin (Real.pi / 2),
          (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by
        rw [Real.sin_neg, Real.sin_pi_div_two]
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
          ((1 - Real.sin x ^ 2) * Real.sqrt (1 - Real.sin x ^ 2)) * Real.cos x :=
        (intervalIntegral.integral_comp_mul_deriv (fun x _ ↦ Real.hasDerivAt_sin x)
          Real.continuousOn_cos (by fun_prop)).symm
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x ^ (2 + 2) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
        rw [Set.uIoc_of_le (neg_le_self (le_of_lt (half_pos Real.pi_pos))), Set.mem_Ioc] at hx
        rw [← Real.cos_eq_sqrt_one_sub_sin_sq (le_of_lt hx.1) hx.2, ← Real.cos_sq']
        ring
    _ = 3 * Real.pi / 8 := by
        rw [integral_cos_pow 2, integral_cos_sq]
        norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring

private lemma integral_ball_norm_cross3_e2S2 :
    ∫ x in Metric.ball (0 : E3) 1, ‖cross3 x e2S2.1‖ = Real.pi ^ 2 / 4 := by
  have hint_E3 : Integrable (fun x : E3 ↦ if ‖x‖ < 1 then ‖cross3 x e2S2.1‖ else 0) := by
    have h_ind : (fun x : E3 ↦ if ‖x‖ < 1 then ‖cross3 x e2S2.1‖ else 0) =
        (Metric.ball (0 : E3) 1).indicator (fun x : E3 ↦ ‖cross3 x e2S2.1‖) := by
      ext x; simp [Metric.mem_ball, dist_zero_right, Set.indicator]
    rw [h_ind, integrable_indicator_iff measurableSet_ball]
    exact (continuous_cross3_e2S2.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have heq : (∫ x in Metric.ball (0 : E3) 1, ‖cross3 x e2S2.1‖) =
      ∫ x : E3, (if ‖x‖ < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0) := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [Metric.mem_ball, dist_zero_right, norm_cross3_e2S2, Set.indicator]
  rw [heq]
  have hint_Fin3 : Integrable (fun x : Fin 3 → ℝ ↦
      if x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    have h2 := (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mpr hint_E3
    refine h2.congr (ae_of_all _ fun x ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 x‖ < 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 := by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    dsimp only [Function.comp_apply]
    simp [hnorm, norm_cross3_e2S2]
  have hpiLp : (∫ x : E3, (if ‖x‖ < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0)) =
      ∫ x : Fin 3 → ℝ,
        (if x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (fun x : E3 ↦ if ‖x‖ < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0)
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 x‖ < 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 := by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    simp [hnorm]
  rw [hpiLp]
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have heqv : ∀ (p : ℝ × (Fin 2 → ℝ)),
      (eqv.symm p) 0 = p.2 0 ∧ (eqv.symm p) 1 = p.2 1 ∧ (eqv.symm p) 2 = p.1 := fun p ↦
    ⟨rfl, rfl, rfl⟩
  have hfub_mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦
      if p.2 0 ^ 2 + p.2 1 ^ 2 + p.1 ^ 2 < 1 then
        Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) else 0) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have h := (hfub_mp.integrable_comp_emb eqv.symm.measurableEmbedding).mpr hint_Fin3
    refine h.congr (ae_of_all _ fun p ↦ ?_)
    obtain ⟨h0, h1, h2⟩ := heqv p
    dsimp only [Function.comp_apply]
    change (if eqv.symm p 0 ^ 2 + eqv.symm p 1 ^ 2 + eqv.symm p 2 ^ 2 < 1 then
      Real.sqrt (eqv.symm p 0 ^ 2 + eqv.symm p 1 ^ 2) else 0) = _
    rw [h0, h1, h2]
  have hfub' :
      (∫ x : Fin 3 → ℝ,
        (if x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0)) =
      ∫ p : ℝ × (Fin 2 → ℝ),
        (if p.2 0 ^ 2 + p.2 1 ^ 2 + p.1 ^ 2 < 1 then
          Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) else 0) := by
    have h := hfub_mp.integral_comp eqv.symm.measurableEmbedding
      (fun x : Fin 3 → ℝ ↦
        if x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 then Real.sqrt (x 0 ^ 2 + x 1 ^ 2) else 0)
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    obtain ⟨h0, h1, h2⟩ := heqv p
    dsimp only [Function.comp_apply]
    change (if eqv.symm p 0 ^ 2 + eqv.symm p 1 ^ 2 + eqv.symm p 2 ^ 2 < 1 then
      Real.sqrt (eqv.symm p 0 ^ 2 + eqv.symm p 1 ^ 2) else 0) = _
    rw [h0, h1, h2]
  rw [hfub', Measure.volume_eq_prod, integral_prod _ hint_prod]
  have hinner : ∀ z : ℝ,
      (∫ y : Fin 2 → ℝ,
        (if y 0 ^ 2 + y 1 ^ 2 + z ^ 2 < 1 then Real.sqrt (y 0 ^ 2 + y 1 ^ 2) else 0)) =
      if z ∈ Set.Ioo (-1 : ℝ) 1 then
        (2 * Real.pi / 3) * (Real.sqrt (1 - z ^ 2)) ^ 3 else 0 := by
    intro z
    split_ifs with hz
    · have hz_sq : z ^ 2 < 1 := by rcases hz with ⟨h1, h2⟩; nlinarith
      let R : ℝ := Real.sqrt (1 - z ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
      have h2 := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ if ‖y‖ < R then ‖y‖ else 0)
      have hlhs :
          (∫ y : Fin 2 → ℝ,
            (if y 0 ^ 2 + y 1 ^ 2 + z ^ 2 < 1 then Real.sqrt (y 0 ^ 2 + y 1 ^ 2) else 0)) =
          ∫ y : EuclideanSpace ℝ (Fin 2), (if ‖y‖ < R then ‖y‖ else 0) := by
        rw [← h2]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have hny : ‖WithLp.toLp 2 y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        have hcond : y 0 ^ 2 + y 1 ^ 2 + z ^ 2 < 1 ↔ ‖WithLp.toLp 2 y‖ < R := by
          rw [hny, Real.sqrt_lt' hR_pos]
          dsimp only [R]
          rw [Real.sq_sqrt (by linarith)]
          constructor <;> intro h <;> linarith
        simp [hcond, hny]
      rw [hlhs]
      have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (fun r : ℝ ↦ if r < R then r else 0)
      have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      simp only [hdim2, EuclideanSpace.volume_ball_fin_two,
        Measure.real_def, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at hrad
      rw [hrad]
      have hint_r : (∫ r in Set.Ioi (0 : ℝ), r * if r < R then r else 0) = R ^ 3 / 3 := by
        have h_eq : (∫ r in Set.Ioi (0 : ℝ), r * if r < R then r else 0) =
            ∫ r in Set.Ioo (0 : ℝ) R, r ^ 2 := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          by_cases h0 : 0 < r <;> by_cases hR : r < R <;>
            simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h0, hR, sq]
        rw [h_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
          integral_pow]
        norm_num
      norm_num at hint_r ⊢
      rw [hint_r]
      ring
    · have h0 : ∀ y : Fin 2 → ℝ, ¬ (y 0 ^ 2 + y 1 ^ 2 + z ^ 2 < 1) := by
        intro y hlt
        apply hz
        have h1 : z ^ 2 < 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        exact ⟨by nlinarith, by nlinarith⟩
      simp [h0]
  simp_rw [hinner]
  have hint_z :
      (∫ z : ℝ, if z ∈ Set.Ioo (-1 : ℝ) 1 then
        (2 * Real.pi / 3) * (Real.sqrt (1 - z ^ 2)) ^ 3 else 0) =
      (2 * Real.pi / 3) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) * Real.sqrt (1 - z ^ 2) := by
    have h_ind :
        (fun z : ℝ ↦ if z ∈ Set.Ioo (-1 : ℝ) 1 then
          (2 * Real.pi / 3) * (Real.sqrt (1 - z ^ 2)) ^ 3 else 0) =
        (Set.Ioo (-1 : ℝ) 1).indicator
          (fun z ↦ (2 * Real.pi / 3) * ((1 - z ^ 2) * Real.sqrt (1 - z ^ 2))) := by
      ext z
      split_ifs with hz
      · have hnn : 0 ≤ 1 - z ^ 2 := by rcases hz with ⟨h1, h2⟩; nlinarith
        rw [Set.indicator_of_mem hz, pow_succ', Real.sq_sqrt hnn, mul_comm _ (1 - z ^ 2)]
      · rw [Set.indicator_of_notMem hz]
    rw [h_ind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
  rw [hint_z, integral_one_sub_sq_mul_sqrt]
  ring

private lemma integral_cross3_e2S2_sphereSurfaceMeasure :
    ∫ r : S2, ‖cross3 r.1 e2S2.1‖ ∂sphereSurfaceMeasure = Real.pi ^ 2 := by
  have hball : ∫ x in Metric.ball (0 : E3) 1, ‖cross3 x e2S2.1‖ =
      (∫ r : S2, ‖cross3 r.1 e2S2.1‖ ∂sphereSurfaceMeasure) * (1 / 4 : ℝ) := by
    have h1 : ∫ x in Metric.ball (0 : E3) 1, ‖cross3 x e2S2.1‖ =
        ∫ x : E3, (if ‖x‖ < 1 then ‖cross3 x e2S2.1‖ else 0) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Metric.mem_ball, dist_zero_right, Set.indicator]
    rw [h1, ← restrict_compl_singleton (μ := (volume : Measure E3)) (0 : E3),
      ← integral_subtype_comap (measurableSet_singleton (0 : E3)).compl
        (fun x : E3 ↦ if ‖x‖ < 1 then ‖cross3 x e2S2.1‖ else 0)]
    have hmp := ((volume : Measure E3).measurePreserving_homeomorphUnitSphereProd).integral_comp
      (Homeomorph.measurableEmbedding _)
      (fun p : S2 × Set.Ioi (0 : ℝ) ↦ if p.2.1 < 1 then p.2.1 * ‖cross3 p.1.1 e2S2.1‖ else 0)
    have hcomap :
        (∫ x : ({(0 : E3)}ᶜ : Set E3), (if ‖x.1‖ < 1 then ‖cross3 x.1 e2S2.1‖ else 0)
          ∂(volume.comap Subtype.val)) =
        ∫ p : S2 × Set.Ioi (0 : ℝ),
          (if p.2.1 < 1 then p.2.1 * ‖cross3 p.1.1 e2S2.1‖ else 0)
          ∂(sphereSurfaceMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
      change _ = ∫ p : S2 × Set.Ioi (0 : ℝ),
        (if p.2.1 < 1 then p.2.1 * ‖cross3 p.1.1 e2S2.1‖ else 0)
        ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)))
      rw [← hmp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      have hx_norm : ((homeomorphUnitSphereProd E3 x).2 : ℝ) = ‖x.1‖ := by
        simp [homeomorphUnitSphereProd]
      have hx_unit : ((homeomorphUnitSphereProd E3 x).1 : E3) = ‖x.1‖⁻¹ • x.1 := by
        simp [homeomorphUnitSphereProd]
      have hpos : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
      rw [hx_norm, hx_unit, cross3_smul_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hcomap]
    have hsplit : (fun p : S2 × Set.Ioi (0 : ℝ) ↦
        if p.2.1 < 1 then p.2.1 * ‖cross3 p.1.1 e2S2.1‖ else 0) =
        fun p : S2 × Set.Ioi (0 : ℝ) ↦
          ‖cross3 p.1.1 e2S2.1‖ * (if p.2.1 < 1 then p.2.1 else 0) := by
      ext ⟨r, ρ⟩; split_ifs <;> ring
    rw [hsplit, integral_prod_mul (f := fun r : S2 ↦ ‖cross3 r.1 e2S2.1‖)
      (g := fun ρ : Set.Ioi (0 : ℝ) ↦ if ρ.1 < 1 then ρ.1 else 0)]
    congr 1
    have hdim3 : Module.finrank ℝ E3 - 1 = 2 := by simp
    rw [hdim3, Measure.volumeIoiPow]
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (measurable_subtype_coe.pow_const 2).aemeasurable (ae_of_all _ fun y ↦ sq_nonneg _)]
    rw [integral_subtype_comap measurableSet_Ioi
      (fun y : ℝ ↦ (y ^ 2) • if y < 1 then y else 0)]
    have h_eq_Ioo :
        (∫ y in Set.Ioi (0 : ℝ), (y ^ 2) • if y < 1 then y else 0) =
        ∫ y in Set.Ioo (0 : ℝ) 1, y ^ 3 := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases h0 : 0 < y <;> by_cases h1 : y < 1 <;>
        simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h0, h1, smul_eq_mul, pow_succ]
    rw [h_eq_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  linarith [integral_ball_norm_cross3_e2S2]

/-- Total area of `S²` under `sphereSurfaceMeasure` is `4π`. -/
lemma sphereSurfaceMeasure_univ :
    sphereSurfaceMeasure Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sphereSurfaceMeasure, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  have hdim3 : Module.finrank ℝ E3 = 3 := by simp
  rw [hdim3, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Balance identity for the canonical surface measure on `S²`: for every `r' ∈ S²`,
`∫ r, (‖r × r'‖ - π/4) dσ(r) = 0`. -/
theorem integral_sphereKernel_sphereSurfaceMeasure (r' : S2) :
    ∫ r, sphereKernel r r' ∂sphereSurfaceMeasure = 0 := by
  obtain ⟨T, hTe2⟩ := exists_linearIsometryEquiv_apply_eq e2S2 r'
  let f : S2 → S2 := fun r ↦ ⟨T r.1, by simp⟩
  let g : S2 → S2 := fun r ↦ ⟨T.symm r.1, by simp⟩
  let e : S2 ≃ᵐ S2 :=
    { toFun := f
      invFun := g
      left_inv := fun r ↦ Subtype.ext (T.symm_apply_apply r.1)
      right_inv := fun r ↦ Subtype.ext (T.apply_symm_apply r.1)
      measurable_toFun :=
        (Continuous.subtype_mk (T.continuous.comp continuous_subtype_val) _).measurable
      measurable_invFun :=
        (Continuous.subtype_mk (T.symm.continuous.comp continuous_subtype_val) _).measurable }
  have hmp : MeasurePreserving e sphereSurfaceMeasure sphereSurfaceMeasure :=
    measurePreserving_sphereOfLinearIsometryEquiv T
  have hcross : ∫ r : S2, ‖cross3 r.1 r'.1‖ ∂sphereSurfaceMeasure = Real.pi ^ 2 := by
    calc ∫ r : S2, ‖cross3 r.1 r'.1‖ ∂sphereSurfaceMeasure
        = ∫ r : S2, ‖cross3 (e r).1 r'.1‖ ∂sphereSurfaceMeasure :=
          (hmp.integral_comp e.measurableEmbedding (fun r : S2 ↦ ‖cross3 r.1 r'.1‖)).symm
      _ = ∫ r : S2, ‖cross3 (T r.1) (T e2S2.1)‖ ∂sphereSurfaceMeasure := by
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          change ‖cross3 (T r.1) r'.1‖ = _
          rw [← hTe2]
      _ = ∫ r : S2, ‖cross3 r.1 e2S2.1‖ ∂sphereSurfaceMeasure := by
          refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
          exact norm_cross3_linearIsometryEquiv T r.1 e2S2.1
      _ = Real.pi ^ 2 := integral_cross3_e2S2_sphereSurfaceMeasure
  have hint_cross : Integrable (fun r : S2 ↦ ‖cross3 r.1 r'.1‖) sphereSurfaceMeasure := by
    have hc : Continuous (fun r : S2 ↦ ‖cross3 r.1 r'.1‖) := by
      refine Continuous.norm ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun i ↦ ?_))
      fin_cases i <;> dsimp [crossProduct] <;> fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : (fun r : S2 ↦ sphereKernel r r') = fun r ↦ ‖cross3 r.1 r'.1‖ - Real.pi / 4 := rfl
  rw [hfn, integral_sub hint_cross (integrable_const _), hcross, integral_const,
    Measure.real_def, sphereSurfaceMeasure_univ, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  ring

/-- For the canonical surface measure `sphereSurfaceMeasure`, `sphereGamma` coincides directly
with the `L²`-embedding of `sphereRawBCF` without requiring orthogonal projection onto `H_0(S²)`. -/
theorem coe_sphereGamma_surface_eq_toLp {lam : ℝ} {u : sphereH0 sphereSurfaceMeasure}
    (hu : u ∈ sphereOmega sphereSurfaceMeasure lam) :
    ((sphereGamma sphereSurfaceMeasure u : sphereH0 sphereSurfaceMeasure) :
      Lp ℝ 2 sphereSurfaceMeasure) =
      BoundedContinuousFunction.toLp 2 sphereSurfaceMeasure ℝ
        (sphereRawBCF sphereSurfaceMeasure (u : Lp ℝ 2 sphereSurfaceMeasure)) :=
  coe_sphereGamma_eq_toLp_of_integral_kernel_eq_zero sphereSurfaceMeasure
    integral_sphereKernel_sphereSurfaceMeasure hu

/-- **Theorem 1.1 (Continuity on `Ω_λ` for surface measure, `main.tex:102–109`)**:
`sphereGamma sphereSurfaceMeasure` is continuous on `sphereOmega sphereSurfaceMeasure lam`. -/
theorem continuousOn_sphereGamma_surface (lam : ℝ) :
    ContinuousOn (sphereGamma sphereSurfaceMeasure) (sphereOmega sphereSurfaceMeasure lam) :=
  continuousOn_sphereGamma sphereSurfaceMeasure lam

/-- **Theorem 1.1 (Compactness on `Ω_λ` for surface measure, `main.tex:102–109`)**:
the image of `sphereOmega sphereSurfaceMeasure lam` under `sphereGamma sphereSurfaceMeasure`
has compact closure in `sphereH0 sphereSurfaceMeasure`. -/
theorem isCompact_closure_image_sphereGamma_surface (lam : ℝ) :
    IsCompact
      (closure (sphereGamma sphereSurfaceMeasure '' sphereOmega sphereSurfaceMeasure lam)) :=
  isCompact_closure_image_sphereGamma sphereSurfaceMeasure lam

end SurfaceMeasure

end DoiOnsagerSphere

end Papers.arxiv_1801_03450
