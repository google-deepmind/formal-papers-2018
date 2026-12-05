module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v1, https://arxiv.org/abs/1801.03450. Public domain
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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Grüss-Type Covariance Inequality and 3D Doi–Onsager Operator on `S²`

This module formalizes two foundational analytic ingredients from Mohammad Niksirat,
*"A new generalization of Browder's degree"* (`arXiv:1801.03450v1`):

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

@[expose] public section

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

/-- **Grüss-type covariance inequality** for bounded measurable functions on a probability space:
if `|f| ≤ M` and `|g| ≤ N` almost everywhere with `0 ≤ M, N`, then
`|(∫ x, f x ∂μ) * (∫ x, g x ∂μ) - ∫ x, f x * g x ∂μ| ≤ M * N`. -/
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

/-- `L^∞`-seminorm version of the Grüss-type covariance inequality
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
lemma coe_antipodal (r : S2) : (antipodal r : EuclideanSpace ℝ (Fin 3)) = -r.1 :=
  rfl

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

/-- The 3D Doi–Onsager integral operator `Γ : H_0(S²) → H_0(S²)`, obtained by embedding the
continuous integral operator `sphereRawBCF` into `L²(S², σ)` and projecting onto `H_0(S²)`. -/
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

/-- **Theorem 1.1 (Continuity on `Ω_λ`)**: For every `λ ∈ ℝ`, the 3D Doi–Onsager operator
`sphereGamma σ` is continuous on `Ω_λ = {u ∈ H_0(S²) : ‖u‖_∞ ≤ λ}` with respect to the
`L²(S², σ)` topology. -/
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

/-- **Theorem 1.1 (Compactness on `Ω_λ`)**: For every `λ ∈ ℝ`, the image of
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

end DoiOnsagerSphere

end Papers.arxiv_1801_03450
