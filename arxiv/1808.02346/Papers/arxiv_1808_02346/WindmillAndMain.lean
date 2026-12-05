module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02346.Defs
public import Papers.arxiv_1808_02346.Reynolds
public import Papers.arxiv_1808_02346.GoemansWilliamson
public import Papers.arxiv_1808_02346.Discretization
public import Papers.arxiv_1808_02346.UpperInterval

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Dimension-2 Windmill Partition, Exact Ratio $\alpha_2$, and Full Theorem 1.1

Formalizes Section 3 (Figure 1, Eq. (3)) and Section 1 (Theorem 1.1, Eq. (4)) of de Oliveira Filho
and Vallentin, *On the integrality gap of the maximum-cut semidefinite programming relaxation in
fixed dimension* (`arXiv:1808.02346v3`, *Discrete Analysis* 2020:10, `oliveira2020.tex`,
lines 260–264, 328–339, 887–953):

* Dimension-$2$ 8-sector windmill cut function (`windmillCutFn`) and its exact Reynolds profile
  $R(f_{\mathrm{wm}} \otimes f_{\mathrm{wm}}^*)(\cos\theta) =
  1 - \frac{2}{\pi}\arccos(\cos 4\theta)$ (`kernelProfile_reynoldsOp_windmillCutFn`).
* Convex combination (`windmillKernel`) with the Goemans–Williamson kernel achieving
  $\alpha_2 = 32 / (25 + 5\sqrt{5})$ (`isMainFeasible_windmillKernel`).
* Tight upper bound via the $5$-cycle $C_5$ establishing $\alpha_2 = 32 / (25 + 5\sqrt{5})$
  (Eq. (3), `integralityRatio_two_eq`) and Theorem 1.1 (`main_theorem_two`, `main_theorem`) for
  all $n \ge 2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Topology
open Set hiding pi
open Filter hiding pi
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1808_02346

/-- The 8-sector windmill cut function on $S^1$: $f_{\mathrm{wm}}(x) = 1$ if
$\cos(4\theta) = x_0^4 - 6 x_0^2 x_1^2 + x_1^4 \ge 0$ and $-1$ otherwise
(Figure 1). -/
def windmillCutFn (x : UnitSphere 2) : ℝ :=
  if 0 ≤ (x.1 0) ^ 4 - 6 * (x.1 0) ^ 2 * (x.1 1) ^ 2 + (x.1 1) ^ 4 then 1 else -1

private def unitCirclePt (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : UnitSphere 2 :=
  ⟨WithLp.toLp 2 ![a, b], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simpa [RCLike.inner_apply, RCLike.conj_to_real, sq] using hab⟩

private lemma cos_sq_add_sin_sq_eq_one (θ : ℝ) : cos θ ^ 2 + sin θ ^ 2 = 1 := by
  have := sin_sq_add_cos_sq θ; linarith

private lemma measurable_windmillCutFn : Measurable windmillCutFn := by
  unfold windmillCutFn
  have hc0 : Continuous fun x : UnitSphere 2 ↦ (x : EuclideanSpace ℝ (Fin 2)) 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hc1 : Continuous fun x : UnitSphere 2 ↦ (x : EuclideanSpace ℝ (Fin 2)) 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  exact Measurable.ite (isClosed_le continuous_const (((hc0.pow 4).sub
    ((continuous_const.mul (hc0.pow 2)).mul (hc1.pow 2))).add (hc1.pow 4))).measurableSet
    measurable_const measurable_const

private lemma cos_four_mul_eq_poly (φ : ℝ) :
    cos (4 * φ) = cos φ ^ 4 - 6 * cos φ ^ 2 * sin φ ^ 2 + sin φ ^ 4 := by
  have h1 : sin φ ^ 2 + cos φ ^ 2 = 1 := sin_sq_add_cos_sq φ
  rw [show 4 * φ = 2 * (2 * φ) by ring, cos_two_mul, cos_two_mul]
  calc 2 * (2 * cos φ ^ 2 - 1) ^ 2 - 1
      = 2 * (2 * cos φ ^ 2 - (sin φ ^ 2 + cos φ ^ 2)) ^ 2 - (sin φ ^ 2 + cos φ ^ 2) ^ 2 := by
          rw [h1, one_pow]
    _ = cos φ ^ 4 - 6 * cos φ ^ 2 * sin φ ^ 2 + sin φ ^ 4 := by ring

private lemma intervalIntegral_eq_const_of_Ioo {F : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Ioo a b, F t = C) : ∫ t in a..b, F t = C * (b - a) := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → F t = C := by
    rw [uIoc_of_le hab]; have hne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht hmem; exact hF t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

local instance factTwoPiPosWindmill : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

private lemma integral_haarAddCircle_cos_sign_prod {ψ₀ : ℝ} (hψ₀ : ψ₀ ∈ Icc (0 : ℝ) Real.pi) :
    (∫ t : AddCircle (2 * Real.pi), (if 0 ≤ cos_periodic.lift t then (1 : ℝ) else -1) *
      (if 0 ≤ cos_periodic.lift (t - ψ₀) then (1 : ℝ) else -1)
      ∂AddCircle.haarAddCircle) = 1 - (2 / Real.pi) * ψ₀ := by
  let s : ℝ → ℝ := fun u ↦ if 0 ≤ cos u then 1 else -1; let F : ℝ → ℝ := fun t ↦ s t * s (t - ψ₀)
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.integral_preimage (2 * Real.pi) (-Real.pi / 2),
    show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring,
    setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by
      change (if 0 ≤ cos_periodic.lift (t : AddCircle (2 * Real.pi)) then (1 : ℝ) else -1) *
          (if 0 ≤ cos_periodic.lift ((t - ψ₀ : ℝ) : AddCircle (2 * Real.pi)) then 1 else -1) =
          F t
      rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hs_m : Measurable s := Measurable.ite
    (isClosed_le continuous_const continuous_cos).measurableSet measurable_const measurable_const
  have hInt : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦
    (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
      (hs_m.mul (hs_m.comp (measurable_id.sub measurable_const))).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        change |s t * s (t - ψ₀)| ≤ 1; dsimp only [s]; split_ifs <;> norm_num)).intervalIntegrable
  have hs_pos : ∀ {u}, -Real.pi / 2 < u → u < Real.pi / 2 → s u = 1 := fun {u} h1 h2 ↦ by
    dsimp only [s]
    have hcos : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [hcos.le]
  have hs_neg : ∀ {u}, Real.pi / 2 < u → u < 3 * Real.pi / 2 → s u = -1 := fun {u} h1 h2 ↦ by
    dsimp only [s]
    have hcos : cos (2 * Real.pi - u) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [cos_two_pi_sub] at hcos; simp [not_le.mpr hcos]
  have hs_neg_lo : ∀ {u}, -3 * Real.pi / 2 < u → u < -Real.pi / 2 → s u = -1 := fun {u} h1 h2 ↦ by
    rw [show s u = s (-u) by dsimp only [s]; rw [cos_neg]]; exact hs_neg (by linarith) (by linarith)
  have hseg : ∀ {a b v₁ v₂ : ℝ}, a ≤ b → (∀ t ∈ Ioo a b, s t = v₁) →
      (∀ t ∈ Ioo a b, s (t - ψ₀) = v₂) → ∫ t in a..b, F t = (v₁ * v₂) * (b - a) := fun hab h1 h2 ↦
    intervalIntegral_eq_const_of_Ioo hab fun t ht ↦ by dsimp only [F]; rw [h1 t ht, h2 t ht]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (-Real.pi / 2) (Real.pi / 2))
      (hInt (Real.pi / 2) (3 * Real.pi / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hInt (-Real.pi / 2) (ψ₀ - Real.pi / 2)) (hInt (ψ₀ - Real.pi / 2) (Real.pi / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hInt (Real.pi / 2) (ψ₀ + Real.pi / 2)) (hInt (ψ₀ + Real.pi / 2) (3 * Real.pi / 2)),
    hseg (by linarith [hψ₀.1]) (fun t ht ↦ hs_pos ht.1 (by linarith [ht.2, hψ₀.2]))
      (fun t ht ↦ hs_neg_lo (by linarith [ht.1, hψ₀.2]) (by linarith [ht.2])),
    hseg (by linarith [hψ₀.2]) (fun t ht ↦ hs_pos (by linarith [ht.1, hψ₀.1]) ht.2)
      (fun t ht ↦ hs_pos (by linarith [ht.1]) (by linarith [ht.2, hψ₀.1])),
    hseg (by linarith [hψ₀.1]) (fun t ht ↦ hs_neg ht.1 (by linarith [ht.2, hψ₀.2]))
      (fun t ht ↦ hs_pos (by linarith [ht.1, hψ₀.2]) (by linarith [ht.2])),
    hseg (by linarith [hψ₀.2]) (fun t ht ↦ hs_neg (by linarith [ht.1, hψ₀.1]) ht.2)
      (fun t ht ↦ hs_neg (by linarith [ht.1]) (by linarith [ht.2, hψ₀.1]))]
  field_simp [Real.pi_ne_zero]; ring

private lemma four_nsmul_coe_addCircle (t : ℝ) :
    (4 : ℕ) • (t : AddCircle (2 * Real.pi)) = ((4 * t : ℝ) : AddCircle (2 * Real.pi)) := by
  have h2 : (2 : ℕ) • (t : AddCircle (2 * Real.pi)) = ((2 * t : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [two_nsmul, ← AddCircle.coe_add, ← two_mul]
  rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul, h2, ← AddCircle.coe_add]; congr 1; ring

private lemma integral_haarAddCircle_four_mul_cos_sign_prod (θ : ℝ) :
    (∫ φ : AddCircle (2 * Real.pi), (if 0 ≤ cos_periodic.lift (4 • φ) then (1 : ℝ) else -1) *
      (if 0 ≤ cos_periodic.lift (4 • φ + ((4 * θ : ℝ) : AddCircle (2 * Real.pi)))
        then (1 : ℝ) else -1)
      ∂AddCircle.haarAddCircle) = 1 - (2 / Real.pi) * arccos (cos (4 * θ)) := by
  let g : ℝ → ℝ := fun u ↦
    (if 0 ≤ cos u then (1 : ℝ) else -1) * (if 0 ≤ cos (u + 4 * θ) then (1 : ℝ) else -1)
  have hcongr :
      (∫ φ in Ioc (0 : ℝ) (0 + 2 * Real.pi),
        (if 0 ≤ cos_periodic.lift (4 • (φ : AddCircle (2 * Real.pi))) then (1 : ℝ) else -1) *
          (if 0 ≤ cos_periodic.lift (4 • (φ : AddCircle (2 * Real.pi)) +
            ((4 * θ : ℝ) : AddCircle (2 * Real.pi))) then 1 else -1)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g (4 * φ) := by
    rw [zero_add, ← intervalIntegral.integral_of_le two_pi_pos.le]
    exact intervalIntegral.integral_congr fun φ _ ↦ by
      dsimp only [g]
      rw [four_nsmul_coe_addCircle, ← AddCircle.coe_add, Function.Periodic.lift_coe,
        Function.Periodic.lift_coe]
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.integral_preimage (2 * Real.pi) 0, hcongr]
  have hMeasG : Measurable g :=
    (Measurable.ite (isClosed_le continuous_const continuous_cos).measurableSet
      measurable_const measurable_const).mul (Measurable.ite (isClosed_le continuous_const
        (continuous_cos.comp (continuous_id.add continuous_const))).measurableSet
        measurable_const measurable_const)
  have hIntG : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hMeasG.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        change |g x| ≤ 1; dsimp only [g]; split_ifs <;> norm_num)).intervalIntegrable
  have hstep : ∀ c : ℝ, ∫ u in c..(c + 2 * Real.pi), g u =
      ∫ u in (0 : ℝ)..(2 * Real.pi), g u := fun c ↦ by
    let G : AddCircle (2 * Real.pi) → ℝ := fun φ ↦
      (if 0 ≤ cos_periodic.lift φ then (1 : ℝ) else -1) *
        (if 0 ≤ cos_periodic.lift (φ + ((4 * θ : ℝ) : AddCircle (2 * Real.pi))) then 1 else -1)
    have hper : ∀ d : ℝ, ∫ u in d..(d + 2 * Real.pi), g u =
        ∫ φ : AddCircle (2 * Real.pi), G φ := fun d ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← AddCircle.integral_preimage (2 * Real.pi) d G]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
        dsimp only [G, g]
        rw [← AddCircle.coe_add, Function.Periodic.lift_coe, Function.Periodic.lift_coe]
    rw [hper c, ← hper 0, zero_add]
  have h4eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), g (4 * φ)) = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
      g (by norm_num : (4 : ℝ) ≠ 0)
    rw [mul_zero, show (4 : ℝ) * (2 * Real.pi) = 8 * Real.pi by ring] at hmul
    have h24 : ∫ u in (2 * Real.pi)..(4 * Real.pi), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring]; exact hstep (2 * Real.pi)
    have h46 : ∫ u in (4 * Real.pi)..(6 * Real.pi), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      rw [show (6 : ℝ) * Real.pi = 4 * Real.pi + 2 * Real.pi by ring]; exact hstep (4 * Real.pi)
    have h68 : ∫ u in (6 * Real.pi)..(8 * Real.pi), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      rw [show (8 : ℝ) * Real.pi = 6 * Real.pi + 2 * Real.pi by ring]; exact hstep (6 * Real.pi)
    rw [hmul, ← intervalIntegral.integral_add_adjacent_intervals
          (hIntG 0 (2 * Real.pi)) (hIntG (2 * Real.pi) (8 * Real.pi)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hIntG (2 * Real.pi) (4 * Real.pi)) (hIntG (4 * Real.pi) (8 * Real.pi)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hIntG (4 * Real.pi) (6 * Real.pi)) (hIntG (6 * Real.pi) (8 * Real.pi)),
        h24, h46, h68]
    ring
  rw [h4eq, intervalIntegral.integral_of_le two_pi_pos.le]; set ψ₀ : ℝ := arccos (cos (4 * θ))
  have hψ₀_Icc : ψ₀ ∈ Icc (0 : ℝ) Real.pi := ⟨arccos_nonneg _, arccos_le_pi _⟩
  rcases cos_eq_cos_iff.mp (cos_arccos (neg_one_le_cos (4 * θ)) (cos_le_one (4 * θ))) with
    ⟨k, hk | hk⟩
  · let G₁ : AddCircle (2 * Real.pi) → ℝ := fun φ ↦
      (if 0 ≤ cos_periodic.lift φ then (1 : ℝ) else -1) *
        (if 0 ≤ cos_periodic.lift (φ + (ψ₀ : AddCircle (2 * Real.pi))) then 1 else -1)
    have hEq1 : (∫ u in Ioc (0 : ℝ) (0 + 2 * Real.pi), g u) =
        ∫ u in Ioc (0 : ℝ) (0 + 2 * Real.pi), G₁ u :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
        dsimp only [g, G₁]
        rw [← AddCircle.coe_add, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
          show u + 4 * θ = (u + ψ₀) + (k : ℤ) * (2 * Real.pi) by
            dsimp only [ψ₀]; linear_combination hk, cos_add_int_mul_two_pi]
    rw [← zero_add (2 * Real.pi), hEq1, AddCircle.integral_preimage (2 * Real.pi) 0 G₁, zero_add,
      ← smul_eq_mul, ← AddCircle.integral_haarAddCircle,
      ← integral_sub_right_eq_self G₁ (ψ₀ : AddCircle (2 * Real.pi))]
    refine (integral_congr_ae (.of_forall fun φ ↦ ?_)).trans
      (integral_haarAddCircle_cos_sign_prod hψ₀_Icc)
    dsimp only [G₁]; rw [sub_add_cancel, mul_comm]
  · let G₂ : AddCircle (2 * Real.pi) → ℝ := fun φ ↦
      (if 0 ≤ cos_periodic.lift φ then (1 : ℝ) else -1) *
        (if 0 ≤ cos_periodic.lift (φ - (ψ₀ : AddCircle (2 * Real.pi))) then 1 else -1)
    have hEq2 : (∫ u in Ioc (0 : ℝ) (0 + 2 * Real.pi), g u) =
        ∫ u in Ioc (0 : ℝ) (0 + 2 * Real.pi), G₂ u :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
        dsimp only [g, G₂]
        rw [← AddCircle.coe_sub, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
          show u + 4 * θ = (u - ψ₀) + (k : ℤ) * (2 * Real.pi) by
            dsimp only [ψ₀]; linear_combination hk, cos_add_int_mul_two_pi]
    rw [← zero_add (2 * Real.pi), hEq2, AddCircle.integral_preimage (2 * Real.pi) 0 G₂, zero_add,
      ← smul_eq_mul, ← AddCircle.integral_haarAddCircle]
    exact integral_haarAddCircle_cos_sign_prod hψ₀_Icc

private def rotUnitSphere2 (α : ℝ) (u : UnitSphere 2) : UnitSphere 2 :=
  unitCirclePt (cos α * ((u : EuclideanSpace ℝ (Fin 2)) 0) -
      sin α * ((u : EuclideanSpace ℝ (Fin 2)) 1))
    (cos α * ((u : EuclideanSpace ℝ (Fin 2)) 1) + sin α * ((u : EuclideanSpace ℝ (Fin 2)) 0))
    (by have := cos_sq_add_sin_sq_eq_one α
        have : ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
            ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
          have h := UnitSphere.inner_self_coe u; rw [PiLp.inner_apply, Fin.sum_univ_two] at h
          simpa [RCLike.inner_apply, RCLike.conj_to_real, sq] using h
        nlinarith)

/-- Explicit Reynolds kernel profile of the 8-sector windmill partition on $S^1$:
$$R(f_{\mathrm{wm}} \otimes f_{\mathrm{wm}}^*)(\cos\theta) =
  1 - \frac{2}{\pi}\arccos(\cos 4\theta).$$ -/
theorem kernelProfile_reynoldsOp_windmillCutFn (θ : ℝ) :
    kernelProfile 2 (reynoldsOp 2 (outerSelf windmillCutFn)) (Real.cos θ) =
      1 - (2 / Real.pi) * Real.arccos (Real.cos (4 * θ)) := by
  have hn2 : 2 ≤ 2 := le_rfl; have hcos : cos θ ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos θ, cos_le_one θ⟩
  rw [kernelProfile_apply hn2 _ hcos]
  let E2 := EuclideanSpace ℝ (Fin 2); let x₀ : UnitSphere 2 := stdSphereVec₀ hn2
  have hx₀_coe : (x₀ : E2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
  let J : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let Φ (T : Matrix.orthogonalGroup (Fin 2) ℝ) (z : UnitSphere 2) : UnitSphere 2 :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv z
  have hJ_act : ∀ z : UnitSphere 2, (Φ J z : E2) = WithLp.toLp 2 ![(z : E2) 0, -(z : E2) 1] :=
    fun z ↦ by ext i; simp only [Φ, J, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; fin_cases i <;> simp
  have hJ_x₀ : Φ J x₀ = x₀ := Subtype.ext (by
    rw [hJ_act x₀, hx₀_coe]; ext i; fin_cases i <;> simp)
  have hMainAngle : ∀ θ' : ℝ, reynoldsOp 2 (outerSelf windmillCutFn) x₀
      (unitCirclePt (cos θ') (sin θ') (cos_sq_add_sin_sq_eq_one θ')) =
      1 - (2 / Real.pi) * arccos (cos (4 * θ')) := fun θ' ↦ by
    let y' := unitCirclePt (cos θ') (sin θ') (cos_sq_add_sin_sq_eq_one θ')
    let ym' := unitCirclePt (cos (-θ')) (sin (-θ')) (cos_sq_add_sin_sq_eq_one (-θ'))
    have hΦ_Jy' : Φ J y' = ym' := Subtype.ext (by
      rw [hJ_act]; ext i; fin_cases i <;> simp [y', ym', unitCirclePt, cos_neg, sin_neg])
    let H : UnitSphere 2 → ℝ := fun u ↦ windmillCutFn u *
      (windmillCutFn (rotUnitSphere2 θ' u) + windmillCutFn (rotUnitSphere2 (-θ') u))
    have hOrbitEq : ∀ T : Matrix.orthogonalGroup (Fin 2) ℝ,
        outerSelf windmillCutFn (Φ T x₀) (Φ T y') +
          outerSelf windmillCutFn (Φ (T * J) x₀) (Φ (T * J) y') = H (Φ T x₀) := fun T ↦ by
      have hmul : ∀ z, Φ (T * J) z = Φ T (Φ J z) := fun z ↦ Subtype.ext (by simp [Φ])
      rw [hmul x₀, hJ_x₀, hmul y', hΦ_Jy']; let U := Matrix.UnitaryGroup.toLinearIsometryEquiv T
      let e₁ : E2 := EuclideanSpace.single 1 1; let u : E2 := (Φ T x₀ : E2); let v : E2 := U e₁
      have hu_norm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := UnitSphere.inner_self_coe (Φ T x₀); rw [PiLp.inner_apply, Fin.sum_univ_two] at h
        simpa [RCLike.inner_apply, RCLike.conj_to_real, sq] using h
      have hv_norm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        have h : ⟪v, v⟫ = 1 := by
          dsimp only [v]; rw [U.inner_map_map, EuclideanSpace.inner_single_left]
          dsimp only [e₁]; simp
        rw [PiLp.inner_apply, Fin.sum_univ_two] at h
        simpa [RCLike.inner_apply, RCLike.conj_to_real, sq] using h
      have huv_orth : u 0 * v 0 + u 1 * v 1 = 0 := by
        have h : ⟪u, v⟫ = 0 := by
          dsimp only [u, v, Φ]; rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, hx₀_coe,
            U.inner_map_map, EuclideanSpace.inner_single_left]
          dsimp only [e₁]; simp
        rw [PiLp.inner_apply, Fin.sum_univ_two] at h
        simp only [RCLike.inner_apply, RCLike.conj_to_real] at h; linear_combination h
      have hdet_sq : (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by nlinarith
      have hΦ_coe : ∀ z : UnitSphere 2, (Φ T z : E2) = U (z : E2) := fun z ↦
        LinearIsometryEquiv.coe_unitSphereEquiv_apply U z
      have hTy : (Φ T y' : E2) = cos θ' • u + sin θ' • v := by
        have hy : (y' : E2) = cos θ' • (x₀ : E2) + sin θ' • e₁ := by
          rw [hx₀_coe]; ext i; fin_cases i
          · change cos θ' = cos θ' * 1 + sin θ' * 0; ring
          · change sin θ' = cos θ' * 0 + sin θ' * 1; ring
        rw [hΦ_coe y', hy, map_add, map_smul, map_smul, ← hΦ_coe x₀]
      have hTym : (Φ T ym' : E2) = cos θ' • u - sin θ' • v := by
        have hym : (ym' : E2) = cos θ' • (x₀ : E2) - sin θ' • e₁ := by
          rw [hx₀_coe]; ext i; fin_cases i
          · change cos (-θ') = cos θ' * 1 - sin θ' * 0; rw [cos_neg]; ring
          · change sin (-θ') = cos θ' * 0 - sin θ' * 1; rw [sin_neg]; ring
        rw [hΦ_coe ym', hym, map_sub, map_smul, map_smul, ← hΦ_coe x₀]
      have hOS : ∀ f : UnitSphere 2 → ℝ, ∀ a b, outerSelf f a b = f a * f b := fun _ _ _ ↦ rfl
      dsimp only [H]; rw [hOS, hOS]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hdet_sq.trans (one_pow 2).symm) with hp | hm
      · have hv0 : v 0 = -u 1 := by nlinarith [sq_nonneg (v 0 + u 1), sq_nonneg (v 1 - u 0)]
        have hv1 : v 1 = u 0 := by nlinarith [sq_nonneg (v 0 + u 1), sq_nonneg (v 1 - u 0)]
        rw [show Φ T y' = rotUnitSphere2 θ' (Φ T x₀) from Subtype.ext (by
              rw [hTy]; ext i; fin_cases i
              · change cos θ' * u 0 + sin θ' * v 0 =
                  cos θ' * (Φ T x₀ : E2) 0 - sin θ' * (Φ T x₀ : E2) 1
                rw [hv0]; ring
              · change cos θ' * u 1 + sin θ' * v 1 =
                  cos θ' * (Φ T x₀ : E2) 1 + sin θ' * (Φ T x₀ : E2) 0
                rw [hv1]),
            show Φ T ym' = rotUnitSphere2 (-θ') (Φ T x₀) from Subtype.ext (by
              rw [hTym]; ext i; fin_cases i
              · change cos θ' * u 0 - sin θ' * v 0 =
                  cos (-θ') * (Φ T x₀ : E2) 0 - sin (-θ') * (Φ T x₀ : E2) 1
                rw [hv0, cos_neg, sin_neg]; ring
              · change cos θ' * u 1 - sin θ' * v 1 =
                  cos (-θ') * (Φ T x₀ : E2) 1 + sin (-θ') * (Φ T x₀ : E2) 0
                rw [hv1, cos_neg, sin_neg]; ring)]; ring
      · have hv0 : v 0 = u 1 := by nlinarith [sq_nonneg (v 0 - u 1), sq_nonneg (v 1 + u 0)]
        have hv1 : v 1 = -u 0 := by nlinarith [sq_nonneg (v 0 - u 1), sq_nonneg (v 1 + u 0)]
        rw [show Φ T y' = rotUnitSphere2 (-θ') (Φ T x₀) from Subtype.ext (by
              rw [hTy]; ext i; fin_cases i
              · change cos θ' * u 0 + sin θ' * v 0 =
                  cos (-θ') * (Φ T x₀ : E2) 0 - sin (-θ') * (Φ T x₀ : E2) 1
                rw [hv0, cos_neg, sin_neg]; ring
              · change cos θ' * u 1 + sin θ' * v 1 =
                  cos (-θ') * (Φ T x₀ : E2) 1 + sin (-θ') * (Φ T x₀ : E2) 0
                rw [hv1, cos_neg, sin_neg]; ring),
            show Φ T ym' = rotUnitSphere2 θ' (Φ T x₀) from Subtype.ext (by
              rw [hTym]; ext i; fin_cases i
              · change cos θ' * u 0 - sin θ' * v 0 =
                  cos θ' * (Φ T x₀ : E2) 0 - sin θ' * (Φ T x₀ : E2) 1
                rw [hv0]
              · change cos θ' * u 1 - sin θ' * v 1 =
                  cos θ' * (Φ T x₀ : E2) 1 + sin θ' * (Φ T x₀ : E2) 0
                rw [hv1]; ring)]; ring
    have hrot_meas : ∀ α : ℝ, Measurable (rotUnitSphere2 α) := fun α ↦ by
      have hc0 : Continuous fun u : UnitSphere 2 ↦ (u : E2) 0 :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
      have hc1 : Continuous fun u : UnitSphere 2 ↦ (u : E2) 1 :=
        (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
      have hpi : Continuous fun u : UnitSphere 2 ↦
          ![cos α * (u : E2) 0 - sin α * (u : E2) 1,
            cos α * (u : E2) 1 + sin α * (u : E2) 0] := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact (continuous_const.mul hc0).sub (continuous_const.mul hc1)
        · exact (continuous_const.mul hc1).add (continuous_const.mul hc0)
      exact Continuous.measurable <| Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp hpi) _
    have hH_meas : Measurable H := measurable_windmillCutFn.mul
      ((measurable_windmillCutFn.comp (hrot_meas θ')).add
        (measurable_windmillCutFn.comp (hrot_meas (-θ'))))
    have hΦ_m : ∀ z : UnitSphere 2, Measurable (fun T : Matrix.orthogonalGroup (Fin 2) ℝ ↦ Φ T z) :=
      fun _ ↦ (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
        (continuous_id.prodMk continuous_const)).measurable
    have hInt1 : Integrable (fun T ↦ outerSelf windmillCutFn (Φ T x₀) (Φ T y')) (orthoHaar 2) :=
      Integrable.of_bound
        (((measurable_windmillCutFn.comp (hΦ_m x₀)).mul
          (measurable_windmillCutFn.comp (hΦ_m y'))).aestronglyMeasurable) 1
        (ae_of_all _ fun T ↦ by
          change |windmillCutFn (Φ T x₀) * windmillCutFn (Φ T y')| ≤ 1
          dsimp only [windmillCutFn]; split_ifs <;> norm_num)
    let cir := TauCeti.circleSphereHomeomorph
    have hDouble : 2 * reynoldsOp 2 (outerSelf windmillCutFn) x₀ y' =
        ∫ φ : AddCircle (2 * Real.pi), H (cir φ) ∂AddCircle.haarAddCircle := by
      have hshiftJ :
          (∫ T : Matrix.orthogonalGroup (Fin 2) ℝ,
            outerSelf windmillCutFn (Φ T x₀) (Φ T y') ∂orthoHaar 2) =
          ∫ T : Matrix.orthogonalGroup (Fin 2) ℝ,
            outerSelf windmillCutFn (Φ (T * J) x₀) (Φ (T * J) y') ∂orthoHaar 2 :=
        (integral_mul_right_eq_self (fun T : Matrix.orthogonalGroup (Fin 2) ℝ ↦
          outerSelf windmillCutFn (Φ T x₀) (Φ T y')) J).symm
      dsimp only [Φ] at hshiftJ
      rw [reynoldsOp_def, two_mul]
      nth_rw 2 [hshiftJ]
      change (∫ T, outerSelf windmillCutFn (Φ T x₀) (Φ T y') ∂orthoHaar 2) +
          (∫ T, ((fun T ↦ outerSelf windmillCutFn (Φ T x₀) (Φ T y')) ∘ (· * J)) T
            ∂orthoHaar 2) = _
      rw [← integral_add hInt1 ((⟨measurable_mul_const J, map_mul_right_eq_self (orthoHaar 2) J⟩ :
            MeasurePreserving (· * J) (orthoHaar 2) (orthoHaar 2)).integrable_comp_of_integrable
            hInt1)]
      dsimp only [Function.comp_apply]
      rw [integral_congr_ae (.of_forall fun T ↦ hOrbitEq T),
        ← integral_map (hΦ_m x₀).aemeasurable hH_meas.aestronglyMeasurable,
        map_orthoHaar_apply_sphere (by norm_num : 1 ≤ 2) x₀,
        ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
        integral_map cir.measurable.aemeasurable hH_meas.aestronglyMeasurable]
    let s : AddCircle (2 * Real.pi) → ℝ := fun c ↦ if 0 ≤ cos_periodic.lift c then 1 else -1
    let c₀ : AddCircle (2 * Real.pi) := ((4 * θ' : ℝ) : AddCircle (2 * Real.pi))
    have hCircEq : (fun φ : AddCircle (2 * Real.pi) ↦ H (cir φ)) =
        fun φ ↦ s (4 • φ) * s (4 • φ + c₀) + s (4 • φ) * s (4 • φ + (-c₀)) := by
      ext φ; induction φ using QuotientAddGroup.induction_on with | H t =>
      have hcir_coe : (cir (t : AddCircle (2 * Real.pi)) : E2) = WithLp.toLp 2 ![cos t, sin t] :=
        TauCeti.circleSphereHomeomorph_coe t
      have hrot_pt : ∀ α : ℝ, rotUnitSphere2 α (cir (t : AddCircle (2 * Real.pi))) =
          unitCirclePt (cos (t + α)) (sin (t + α)) (cos_sq_add_sin_sq_eq_one (t + α)) :=
        fun α ↦ Subtype.ext (by
          dsimp only [rotUnitSphere2, unitCirclePt]; rw [hcir_coe]; ext i
          fin_cases i <;> simp [cos_add, sin_add] <;> ring)
      have hrot_cos : ∀ α : ℝ,
          windmillCutFn (rotUnitSphere2 α (cir (t : AddCircle (2 * Real.pi)))) =
          if 0 ≤ cos (4 * (t + α)) then 1 else -1 := fun α ↦ by
        rw [hrot_pt α]; dsimp only [windmillCutFn, unitCirclePt]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [cos_four_mul_eq_poly]
        rfl
      have h0 := hrot_cos 0; dsimp only [H, s, c₀]
      rw [show rotUnitSphere2 0 (cir (t : AddCircle (2 * Real.pi))) =
            cir (t : AddCircle (2 * Real.pi)) by
          rw [hrot_pt 0]; apply Subtype.ext; dsimp only [unitCirclePt]; rw [hcir_coe]
          ext i; fin_cases i <;> simp] at h0
      simp only [h0, hrot_cos θ', hrot_cos (-θ'), four_nsmul_coe_addCircle, ← AddCircle.coe_neg,
        ← AddCircle.coe_add, Function.Periodic.lift_coe,
        show 4 * (t + 0) = 4 * t by ring,
        show 4 * (t + θ') = 4 * t + 4 * θ' by ring,
        show 4 * (t + -θ') = 4 * t + -(4 * θ') by ring]
      ring
    have hlift_m : Measurable cos_periodic.lift := fun _ hs ↦ continuous_cos.measurable hs
    have hs_m : Measurable s := Measurable.ite
      (hlift_m (isClosed_le continuous_const continuous_id).measurableSet)
      measurable_const measurable_const
    have hs_int : ∀ d : AddCircle (2 * Real.pi),
        Integrable (fun φ ↦ s (4 • φ) * s (4 • φ + d)) AddCircle.haarAddCircle := fun d ↦
      Integrable.of_bound
        (((hs_m.comp (continuous_nsmul 4).measurable).mul
          (hs_m.comp ((continuous_nsmul 4).add continuous_const).measurable)).aestronglyMeasurable)
        1 (ae_of_all _ fun _ ↦ by dsimp only [s, Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hShift :
        (∫ φ : AddCircle (2 * Real.pi), s (4 • φ) * s (4 • φ + (-c₀)) ∂AddCircle.haarAddCircle) =
        ∫ φ : AddCircle (2 * Real.pi), s (4 • φ) * s (4 • φ + c₀) ∂AddCircle.haarAddCircle := by
      rw [← integral_add_right_eq_self
        (fun φ ↦ s (4 • φ) * s (4 • φ + (-c₀))) ((θ' : ℝ) : AddCircle (2 * Real.pi))]
      refine integral_congr_ae (.of_forall fun φ ↦ ?_); dsimp only
      rw [show (4 : ℕ) • (φ + ((θ' : ℝ) : AddCircle (2 * Real.pi))) = 4 • φ + c₀ by
        dsimp only [c₀]; rw [nsmul_add, four_nsmul_coe_addCircle], add_neg_cancel_right, mul_comm]
    rw [hCircEq, integral_add (hs_int c₀) (hs_int (-c₀)), hShift, ← two_mul] at hDouble
    rw [show reynoldsOp 2 (outerSelf windmillCutFn) x₀ y' =
        ∫ φ : AddCircle (2 * Real.pi), s (4 • φ) * s (4 • φ + c₀) ∂AddCircle.haarAddCircle by
      linarith]
    exact integral_haarAddCircle_four_mul_cos_sign_prod θ'
  have hsq : sqrt (1 - cos θ ^ 2) ^ 2 = sin θ ^ 2 := by
    rw [sq_sqrt (by nlinarith [neg_one_le_cos θ, cos_le_one θ]), sin_sq]
  have hvec_eq : ∀ {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (ha : a ∈ Icc (-1 : ℝ) 1)
      (hsq_b : sqrt (1 - a ^ 2) = b), stdSphereVec₁ hn2 ha = unitCirclePt a b hab :=
    fun {a b} hab ha hsq_b ↦ Subtype.ext (by
      change WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a
        else if i = 1 then sqrt (1 - a ^ 2) else 0) = WithLp.toLp 2 ![a, b]
      ext i; fin_cases i <;> simp [hsq_b])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
  · rw [hvec_eq (cos_sq_add_sin_sq_eq_one θ) hcos hp]; exact hMainAngle θ
  · have hcos_neg : cos (-θ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos (-θ), cos_le_one (-θ)⟩
    have hvec_neg : stdSphereVec₁ hn2 hcos = stdSphereVec₁ hn2 hcos_neg := by
      congr 1; exact (cos_neg θ).symm
    rw [hvec_neg, hvec_eq (cos_sq_add_sin_sq_eq_one (-θ)) hcos_neg (by rw [cos_neg, hm, sin_neg]),
      hMainAngle (-θ), show 4 * (-θ) = -(4 * θ) by ring, cos_neg]

/-- The exact two-dimensional maximum-cut SDP integrality ratio
$\alpha_2 = \frac{32}{25 + 5\sqrt{5}}$ (Eq. (3)). -/
def alphaTwoExact : ℝ := 32 / (25 + 5 * Real.sqrt 5)

/-- The convex-combination weight $\lambda \in [0, 1]$ combining the 8-sector windmill kernel
with the Goemans–Williamson kernel in dimension $2$. -/
def windmillLambda : ℝ := (2 - alphaTwoExact * Real.pi * Real.sin (4 * Real.pi / 5)) / 10

/-- The feasible kernel $K = \lambda R(f_{\mathrm{wm}} \otimes f_{\mathrm{wm}}^*) +
(1 - \lambda) K_{\mathrm{GW}} \in \mathrm{CUT}_\square(S^1)$ achieving $\alpha_2$ in
dimension $2$. -/
def windmillKernel : UnitSphere 2 → UnitSphere 2 → ℝ :=
  windmillLambda • reynoldsOp 2 (outerSelf windmillCutFn) + (1 - windmillLambda) • gwKernel

private lemma cos_pi_div_five_eq : cos (Real.pi / 5) = (1 + sqrt 5) / 4 := by
  let α : ℝ := Real.pi / 5; have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hsin_ne : sin α ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hα_pos (by dsimp only [α]; linarith [Real.pi_pos])).ne'
  have h32 : sin (3 * α) = sin (2 * α) := by
    rw [show 3 * α = Real.pi - 2 * α by dsimp only [α]; ring, sin_pi_sub]
  have h3_exp : sin (3 * α) = sin α * (4 * cos α ^ 2 - 1) := by
    rw [show 3 * α = 2 * α + α by ring, sin_add, sin_two_mul, cos_two_mul]
    have hsq := sin_sq_add_cos_sq α; ring_nf at hsq ⊢
  rw [h3_exp, sin_two_mul] at h32
  have : 4 * cos α ^ 2 - 2 * cos α - 1 = 0 := mul_left_cancel₀ hsin_ne (by linarith)
  have hsq5 : (4 * cos α - 1) ^ 2 = 5 := by linarith
  have hcos_gt : 1 / 2 < cos α := by
    rw [← cos_pi_div_three]; exact cos_lt_cos_of_nonneg_of_le_pi hα_pos.le
      (by linarith [Real.pi_pos]) (by dsimp only [α]; linarith [Real.pi_pos])
  have : sqrt 5 = 4 * cos α - 1 := by rw [← hsq5, sqrt_sq (by linarith)]
  linarith

private lemma cos_four_pi_div_five_eq : cos (4 * Real.pi / 5) = -(1 + sqrt 5) / 4 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, cos_pi_sub, cos_pi_div_five_eq]; ring

private lemma alphaTwoExact_bounds :
    88445 / 100000 < alphaTwoExact ∧ alphaTwoExact < 88447 / 100000 := by
  have : (22360 / 10000 : ℝ) < sqrt 5 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have : sqrt 5 < 22361 / 10000 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp only [alphaTwoExact]; exact ⟨(div_lt_div_iff₀ (by norm_num) (by positivity)).mpr
    (by linarith), (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

private lemma windmillLambda_bounds :
    366 / 10000 < windmillLambda ∧ windmillLambda < 368 / 10000 := by
  obtain ⟨_, _⟩ := alphaTwoExact_bounds
  have : (3.1415 : ℝ) < Real.pi := pi_gt_d4
  have : Real.pi < 3.1416 := pi_lt_d4
  have hsin_sq : sin (Real.pi / 5) ^ 2 = (5 - sqrt 5) / 8 := by
    have h := sin_sq_add_cos_sq (Real.pi / 5)
    rw [cos_pi_div_five_eq] at h
    have h5 : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
    linear_combination h - h5 / 16
  have : (22360 / 10000 : ℝ) < sqrt 5 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have : sqrt 5 < 22361 / 10000 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsin_pos : 0 < sin (Real.pi / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_eq : sin (4 * Real.pi / 5) = sin (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, sin_pi_sub]
  have : 58777 / 100000 < sin (4 * Real.pi / 5) := by rw [hsin_eq]; nlinarith
  have : sin (4 * Real.pi / 5) < 58780 / 100000 := by rw [hsin_eq]; nlinarith
  have : (88445 / 100000 : ℝ) * (31415 / 10000) < alphaTwoExact * Real.pi := by nlinarith
  have : alphaTwoExact * Real.pi < (88447 / 100000) * (31416 / 10000) := by nlinarith
  dsimp only [windmillLambda]; exact ⟨by nlinarith, by nlinarith⟩

private lemma cos_ge_tangent_Icc_pi_div_two_pi (θ₀ θ : ℝ)
    (hθ₀ : θ₀ ∈ Ioo (Real.pi / 2) Real.pi) (hθ : θ ∈ Icc (Real.pi / 2) Real.pi) :
    cos θ₀ - sin θ₀ * (θ - θ₀) ≤ cos θ := by
  have hd1 : deriv cos = fun t ↦ -sin t := funext fun t ↦ (hasDerivAt_cos t).deriv
  have hconv : ConvexOn ℝ (Icc (Real.pi / 2) Real.pi) cos := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) continuous_cos.continuousOn
      (fun x _ ↦ (hasDerivAt_cos x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [hd1]; exact (hasDerivAt_sin x).neg.differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have := cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2, Real.pi_pos])
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1,
      show deriv (fun t ↦ -sin t) x = -cos x by exact (hasDerivAt_sin x).neg.deriv]
    linarith
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · have hsl := hconv.slope_le_deriv hθ (Ioo_subset_Icc_self hθ₀) hlt
      (differentiableAt_cos (x := θ₀))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt), hd1] at hsl; linarith
  · linarith
  · have hsl := hconv.deriv_le_slope (Ioo_subset_Icc_self hθ₀) hθ hgt
      (differentiableAt_cos (x := θ₀))
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt), hd1] at hsl; linarith

/-- Feasibility of `(windmillKernel, alphaTwoExact)` in the two-dimensional factor-revealing
problem (Eq. (3)–(4)). -/
theorem isMainFeasible_windmillKernel : IsMainFeasible 2 windmillKernel alphaTwoExact := by
  obtain ⟨hlam_lo, hlam_hi⟩ := windmillLambda_bounds; obtain ⟨hα_lo, hα_hi⟩ := alphaTwoExact_bounds
  have hpi_lo : (3.1415 : ℝ) < Real.pi := pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := pi_lt_d4
  refine ⟨convex_sphereCutPolytope 2
      (mem_sphereCutPolytope_reynoldsOp_outerSelf (by norm_num : 1 ≤ 2) measurable_windmillCutFn
        fun x ↦ by dsimp only [windmillCutFn]; split_ifs <;> simp)
      (gwKernel_mem_sphereCutPolytope (by norm_num : 2 ≤ 2))
      (by linarith) (by linarith) (by ring), fun U x y ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [windmillKernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hUx : U • x = U.unitSphereEquiv x := Subtype.ext rfl
    have hUy : U • y = U.unitSphereEquiv y := Subtype.ext rfl
    rw [hUx, hUy, reynoldsOp_ortho_invariant 2 (outerSelf windmillCutFn) U x y,
      ← hUx, ← hUy, gwKernel_isOrthoInvariant 2 U x y]
  · set θ : ℝ := arccos t
    have hθ_Icc : θ ∈ Icc (0 : ℝ) Real.pi := ⟨arccos_nonneg t, arccos_le_pi t⟩
    have hcosθ : cos θ = t := cos_arccos ht.1 ht.2
    rw [kernelProfile_apply le_rfl windmillKernel ht, show windmillKernel (stdSphereVec₀ le_rfl)
        (stdSphereVec₁ le_rfl ht) = windmillLambda * kernelProfile 2 (reynoldsOp 2
          (outerSelf windmillCutFn)) t + (1 - windmillLambda) * kernelProfile 2 gwKernel t by
        rw [kernelProfile_apply le_rfl _ ht, kernelProfile_apply le_rfl gwKernel ht]
        simp [windmillKernel],
      show kernelProfile 2 (reynoldsOp 2 (outerSelf windmillCutFn)) t =
        1 - (2 / Real.pi) * arccos (cos (4 * θ)) by
        rw [← hcosθ]; exact kernelProfile_reynoldsOp_windmillCutFn θ,
      show kernelProfile 2 gwKernel t = 1 - (2 / Real.pi) * θ by
        rw [kernelProfile_gwKernel (by norm_num : 2 ≤ 2) ht, ← hcosθ, ← sin_pi_div_two_sub,
          arcsin_sin (by linarith [hθ_Icc.1, hθ_Icc.2]) (by linarith [hθ_Icc.1, hθ_Icc.2])]
        field_simp [Real.pi_ne_zero],
      ← hcosθ, show 1 - (windmillLambda * (1 - 2 / Real.pi * arccos (cos (4 * θ))) +
          (1 - windmillLambda) * (1 - 2 / Real.pi * θ)) =
        windmillLambda * ((2 / Real.pi) * arccos (cos (4 * θ))) +
          (1 - windmillLambda) * ((2 / Real.pi) * θ) by ring]
    have hsq2_lo : (14142 / 10000 : ℝ) < sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsq2_hi : sqrt 2 < 14143 / 10000 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hd1 : deriv (fun s : ℝ ↦ 1 - cos s) = sin := by
      ext s; rw [((hasDerivAt_cos s).const_sub 1).deriv]; ring
    have hconv0 : ConvexOn ℝ (Icc (0 : ℝ) (Real.pi / 2)) (fun x ↦ 1 - cos x) := by
      refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
        (continuous_const.sub continuous_cos).continuousOn
        (fun x _ ↦ ((hasDerivAt_cos x).const_sub 1).differentiableAt.differentiableWithinAt)
        (fun x _ ↦ by rw [hd1]; exact (hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (hasDerivAt_sin x).deriv]
      exact this
    have h_pi4 : alphaTwoExact * (1 - cos (Real.pi / 4)) ≤ (1 + 3 * windmillLambda) / 2 := by
      rw [cos_pi_div_four]; nlinarith
    have h_pi2 : alphaTwoExact * (1 - cos (Real.pi / 2)) ≤ 1 - windmillLambda := by
      rw [cos_pi_div_two]; nlinarith
    by_cases h1 : θ ≤ Real.pi / 4
    · rw [arccos_cos (by linarith [hθ_Icc.1]) (by linarith),
        show windmillLambda * ((2 / Real.pi) * (4 * θ)) +
            (1 - windmillLambda) * ((2 / Real.pi) * θ) =
          (2 * (1 + 3 * windmillLambda) / Real.pi) * θ by field_simp [Real.pi_ne_zero]; ring]
      rcases eq_or_lt_of_le hθ_Icc.1 with h0 | hθ_pos; · simp [← h0]
      · let a : ℝ := (Real.pi / 4 - θ) / (Real.pi / 4); let b : ℝ := θ / (Real.pi / 4)
        have ha_nn : 0 ≤ a := div_nonneg (by linarith) (by positivity)
        have hb_nn : 0 ≤ b := div_nonneg hθ_pos.le (by positivity)
        have hcv := hconv0.2 (x := (0 : ℝ)) (y := Real.pi / 4) ⟨le_rfl, by positivity⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ ha_nn hb_nn
          (by dsimp only [a, b]; field_simp [Real.pi_ne_zero]; ring)
        simp only [smul_eq_mul, cos_zero, mul_zero, zero_add] at hcv
        rw [show b * (Real.pi / 4) = θ by dsimp only [b]; field_simp [Real.pi_ne_zero]] at hcv
        have hmul1 := mul_le_mul_of_nonneg_left hcv (by positivity : 0 ≤ alphaTwoExact)
        have hmul2 := mul_le_mul_of_nonneg_left h_pi4 hb_nn
        rw [show (2 * (1 + 3 * windmillLambda) / Real.pi) * θ =
            ((1 + 3 * windmillLambda) / 2) * b by
          dsimp only [b]; field_simp [Real.pi_ne_zero]; ring]
        linarith
    · push Not at h1; by_cases h2 : θ ≤ Real.pi / 2
      · rw [show arccos (cos (4 * θ)) = 2 * Real.pi - 4 * θ by
              rw [← cos_two_pi_sub, arccos_cos (by linarith) (by linarith)],
          show windmillLambda * ((2 / Real.pi) * (2 * Real.pi - 4 * θ)) +
              (1 - windmillLambda) * ((2 / Real.pi) * θ) =
            ((1 + 3 * windmillLambda) / 2) * ((Real.pi / 2 - θ) / (Real.pi / 4)) +
              (1 - windmillLambda) * ((θ - Real.pi / 4) / (Real.pi / 4)) by
              field_simp [Real.pi_ne_zero]; ring]
        let a : ℝ := (Real.pi / 2 - θ) / (Real.pi / 4)
        let b : ℝ := (θ - Real.pi / 4) / (Real.pi / 4)
        have ha_nn : 0 ≤ a := div_nonneg (by linarith) (by positivity)
        have hb_nn : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hcv := hconv0.2 (x := Real.pi / 4) (y := Real.pi / 2) ⟨by positivity, by linarith⟩
          ⟨by positivity, le_rfl⟩ ha_nn hb_nn
          (by dsimp only [a, b]; field_simp [Real.pi_ne_zero]; ring)
        simp only [smul_eq_mul] at hcv
        rw [show a * (Real.pi / 4) + b * (Real.pi / 2) = θ by
          dsimp only [a, b]; field_simp [Real.pi_ne_zero]; ring] at hcv
        have hmul1 := mul_le_mul_of_nonneg_left hcv (by positivity : 0 ≤ alphaTwoExact)
        have hmul2 := mul_le_mul_of_nonneg_left h_pi4 ha_nn
        have hmul3 := mul_le_mul_of_nonneg_left h_pi2 hb_nn
        dsimp only [a, b] at hmul1 hmul2 hmul3
        linarith
      · push Not at h2; by_cases h3 : θ ≤ 3 * Real.pi / 4
        · rw [show arccos (cos (4 * θ)) = 4 * θ - 2 * Real.pi by
                  rw [← cos_sub_two_pi, arccos_cos (by linarith) (by linarith)],
              show windmillLambda * ((2 / Real.pi) * (4 * θ - 2 * Real.pi)) +
                  (1 - windmillLambda) * ((2 / Real.pi) * θ) =
                -4 * windmillLambda + (2 * (1 + 3 * windmillLambda) / Real.pi) * θ by
                  field_simp [Real.pi_ne_zero]; ring]
          let θs : ℝ := 3 * Real.pi / 4 - 1 / 7
          have htan := cos_ge_tangent_Icc_pi_div_two_pi θs θ
            ⟨by dsimp only [θs]; linarith [Real.pi_pos], by dsimp only [θs]; linarith [Real.pi_pos]⟩
            ⟨h2.le, hθ_Icc.2⟩
          have hsb := abs_le.mp (sin_bound (x := 1 / 7) (by norm_num))
          have hcb := abs_le.mp (cos_bound (x := 1 / 7) (by norm_num)); norm_num at hsb hcb
          have hsin_θs : sin θs = (sqrt 2 / 2) * (cos (1 / 7) + sin (1 / 7)) := by
            dsimp only [θs]; rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
              sin_sub, sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four]; ring
          have hcos_θs : cos θs = (sqrt 2 / 2) * (sin (1 / 7) - cos (1 / 7)) := by
            dsimp only [θs]; rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
              cos_sub, sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four]; ring
          have hsin_lo : (8000 / 10000 : ℝ) < sin θs := by rw [hsin_θs]; nlinarith
          have hsin_hi : sin θs < 8007 / 10000 := by rw [hsin_θs]; nlinarith
          have hcos_hi : cos θs < -(5990 / 10000 : ℝ) := by rw [hcos_θs]; nlinarith
          have hθs_lo : (22132 / 10000 : ℝ) < θs := by dsimp only [θs]; linarith
          have hθ_lo : (15707 / 10000 : ℝ) ≤ θ := by linarith
          have hθ_hi : θ ≤ 23562 / 10000 := by linarith
          have h1cos : 1 - cos θ ≤ 1 - (-(5990 / 10000)) - (8000 / 10000) * (22132 / 10000) +
              (8007 / 10000) * θ := by nlinarith
          have hα_lhs : alphaTwoExact * (1 - cos θ) ≤ (88447 / 100000) *
              (1 - (-(5990 / 10000)) - (8000 / 10000) * (22132 / 10000) +
                (8007 / 10000) * θ) := by nlinarith
          have hslope_lo : 2 * (1 + 3 * (366 / 10000 : ℝ)) * (10000 / 31416) ≤
              2 * (1 + 3 * windmillLambda) / Real.pi :=
            (le_div_iff₀ Real.pi_pos).mpr (by nlinarith)
          have hprod_lo : 2 * (1 + 3 * (366 / 10000 : ℝ)) * (10000 / 31416) * θ ≤
              (2 * (1 + 3 * windmillLambda) / Real.pi) * θ :=
            mul_le_mul_of_nonneg_right hslope_lo (by linarith)
          linarith
        · push Not at h3; rw [show arccos (cos (4 * θ)) = 4 * Real.pi - 4 * θ by
                  rw [show cos (4 * θ) = cos (4 * Real.pi - 4 * θ) by
                        rw [show 4 * Real.pi - 4 * θ = -(4 * θ) + (2 : ℤ) * (2 * Real.pi) by
                              push_cast; ring,
                          cos_add_int_mul_two_pi, cos_neg],
                    arccos_cos (by linarith [hθ_Icc.2]) (by linarith)],
              show windmillLambda * ((2 / Real.pi) * (4 * Real.pi - 4 * θ)) +
                  (1 - windmillLambda) * ((2 / Real.pi) * θ) =
                8 * windmillLambda + (2 * (1 - 5 * windmillLambda) / Real.pi) * θ by
                  field_simp [Real.pi_ne_zero]; ring]
          let θ₀ : ℝ := 4 * Real.pi / 5
          have htan := cos_ge_tangent_Icc_pi_div_two_pi θ₀ θ
            ⟨by dsimp only [θ₀]; linarith [Real.pi_pos], by dsimp only [θ₀]; linarith [Real.pi_pos]⟩
            ⟨h2.le, hθ_Icc.2⟩
          have hslope_eq : 2 * (1 - 5 * windmillLambda) / Real.pi = alphaTwoExact * sin θ₀ := by
            dsimp only [windmillLambda, θ₀]; field_simp [Real.pi_ne_zero]; ring
          have hval_eq : 8 * windmillLambda + (2 * (1 - 5 * windmillLambda) / Real.pi) * θ₀ =
              alphaTwoExact * (1 - cos θ₀) := by
            have h1 : 8 * windmillLambda + (2 * (1 - 5 * windmillLambda) / Real.pi) * θ₀ =
                8 / 5 := by dsimp only [windmillLambda, θ₀]; field_simp [Real.pi_ne_zero]; ring
            have h2 : alphaTwoExact * (1 - cos θ₀) = 8 / 5 := by
              dsimp only [θ₀, alphaTwoExact]; rw [cos_four_pi_div_five_eq]
              have hsq5 : 0 < 25 + 5 * sqrt 5 := by positivity
              field_simp [hsq5.ne']; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ alphaTwoExact)
          linear_combination hmul - hval_eq - (θ - θ₀) * hslope_eq

private def c5AdjMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i - j = 2 ∨ j - i = 2 then 1 else 0

private lemma c5AdjMatrix_apply (i j : Fin 5) :
    c5AdjMatrix i j = if i - j = 2 ∨ j - i = 2 then 1 else 0 := rfl

private lemma sdp_one_c5AdjMatrix : sdp 1 c5AdjMatrix = 16 := by
  have hmc := maxCutWeight_eq_quarter_sdp_one (w := fun i j ↦ c5AdjMatrix i j) fun i j ↦ by
    rw [c5AdjMatrix_apply, c5AdjMatrix_apply]
    by_cases h : i - j = 2 ∨ j - i = 2 <;> simp [h, or_comm]
  have hcw : ∀ S : Finset (Fin 5),
      cutWeight (fun i j : Fin 5 ↦ c5AdjMatrix i j) S =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, c5AdjMatrix x y := fun _ ↦ rfl
  have hcut_nat : ∀ S : Finset (Fin 5),
      (∑ x ∈ S, ∑ y ∈ Finset.univ \ S, if x - y = 2 ∨ y - x = 2 then 1 else 0) ≤ 4 := by decide
  have hcut : maxCutWeight (fun i j : Fin 5 ↦ c5AdjMatrix i j) = 4 := by
    apply le_antisymm
    · refine csSup_le ⟨cutWeight (fun i j : Fin 5 ↦ c5AdjMatrix i j) ∅, Set.mem_range_self ∅⟩ ?_
      rintro _ ⟨S, rfl⟩; rw [hcw]
      have hcast : (∑ x ∈ S, ∑ y ∈ Finset.univ \ S, c5AdjMatrix x y) =
          ((∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
            if x - y = 2 ∨ y - x = 2 then 1 else 0 : ℕ) : ℝ) := by
        push_cast; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [c5AdjMatrix_apply]
      rw [hcast]; exact_mod_cast hcut_nat S
    · have h01 : cutWeight (fun i j : Fin 5 ↦ c5AdjMatrix i j) {0, 1} = 4 := by
        rw [hcw]
        have hcast :
            (∑ x ∈ ({0, 1} : Finset (Fin 5)), ∑ y ∈ Finset.univ \ {0, 1}, c5AdjMatrix x y) =
            ((∑ x ∈ ({0, 1} : Finset (Fin 5)), ∑ y ∈ Finset.univ \ {0, 1},
              if x - y = 2 ∨ y - x = 2 then 1 else 0 : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [c5AdjMatrix_apply]
        rw [hcast]; exact_mod_cast (by decide : (∑ x ∈ ({0, 1} : Finset (Fin 5)),
          ∑ y ∈ Finset.univ \ {0, 1}, if x - y = 2 ∨ y - x = 2 then 1 else 0) = 4)
      exact h01 ▸ le_csSup (Set.finite_range _).bddAbove
        (Set.mem_range_self ({0, 1} : Finset (Fin 5)))
  have hmat : Matrix.of (fun i j : Fin 5 ↦ c5AdjMatrix i j) = c5AdjMatrix := rfl
  rw [hmat, hcut] at hmc; linarith

private lemma sdp_two_c5AdjMatrix_ge : (25 + 5 * sqrt 5) / 2 ≤ sdp 2 c5AdjMatrix := by
  let v : Fin 5 → UnitSphere 2 := fun k ↦ unitCirclePt
    (cos ((k : ℕ) * (2 * Real.pi / 5))) (sin ((k : ℕ) * (2 * Real.pi / 5)))
    (cos_sq_add_sin_sq_eq_one _)
  have hinner : ∀ a b : Fin 5,
      ⟪(v a : EuclideanSpace ℝ (Fin 2)), (v b : EuclideanSpace ℝ (Fin 2))⟫ =
      cos (((a : ℕ) - (b : ℕ)) * (2 * Real.pi / 5)) := fun a b ↦ by
    simp only [v, unitCirclePt, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [sub_mul, cos_sub]; ring
  have hadj : ∀ a b : Fin 5,
      c5AdjMatrix a b = if b = a + 2 ∨ b = a + 3 then 1 else 0 := by
    intro a b; rw [c5AdjMatrix_apply]
    have hiff : (a - b = 2 ∨ b - a = 2) ↔ (b = a + 2 ∨ b = a + 3) := by
      fin_cases a <;> fin_cases b <;> decide
    by_cases h : b = a + 2 ∨ b = a + 3
    · simp [hiff.mpr h, h]
    · simp [mt hiff.mp h, h]
  have hcos3 : cos (3 * (2 * Real.pi / 5)) = -(1 + sqrt 5) / 4 := by
    rw [show 3 * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 by ring, cos_two_pi_sub,
      cos_four_pi_div_five_eq]
  have hcos2 : cos (2 * (2 * Real.pi / 5)) = -(1 + sqrt 5) / 4 := by
    rw [show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring, cos_four_pi_div_five_eq]
  have hc5_row : ∀ x : Fin 5, ∑ y : Fin 5, c5AdjMatrix x y *
      (1 - cos (((x : ℕ) - (y : ℕ)) * (2 * Real.pi / 5))) = (5 + sqrt 5) / 2 := fun x ↦ by
    have hsum2 : ∀ f : Fin 5 → ℝ,
        (∑ y : Fin 5, (if y = x + 2 ∨ y = x + 3 then (1 : ℝ) else 0) * f y) =
        f (x + 2) + f (x + 3) := fun f ↦ by
      have hne : x + 2 ≠ x + 3 := by fin_cases x <;> decide
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hset : Finset.univ.filter (fun y : Fin 5 ↦ y = x + 2 ∨ y = x + 3) =
          {x + 2, x + 3} := by ext y; simp
      rw [hset, Finset.sum_pair hne]
    simp_rw [hadj]; rw [hsum2]
    fin_cases x <;> dsimp only
    · change 1 - cos ((((0 : Fin 5) : ℕ) - (((0 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5)) +
        (1 - cos ((((0 : Fin 5) : ℕ) - (((0 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5))) =
        (5 + sqrt 5) / 2
      rw [show (((0 : Fin 5) : ℕ) - (((0 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          -(2 * (2 * Real.pi / 5)) by norm_num,
        show (((0 : Fin 5) : ℕ) - (((0 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          -(3 * (2 * Real.pi / 5)) by norm_num,
        cos_neg, cos_neg, hcos2, hcos3]; ring
    · change 1 - cos ((((1 : Fin 5) : ℕ) - (((1 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5)) +
        (1 - cos ((((1 : Fin 5) : ℕ) - (((1 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5))) =
        (5 + sqrt 5) / 2
      rw [show (((1 : Fin 5) : ℕ) - (((1 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          -(2 * (2 * Real.pi / 5)) by norm_num,
        show (((1 : Fin 5) : ℕ) - (((1 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          -(3 * (2 * Real.pi / 5)) by norm_num,
        cos_neg, cos_neg, hcos2, hcos3]; ring
    · change 1 - cos ((((2 : Fin 5) : ℕ) - (((2 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5)) +
        (1 - cos ((((2 : Fin 5) : ℕ) - (((2 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5))) =
        (5 + sqrt 5) / 2
      rw [show (((2 : Fin 5) : ℕ) - (((2 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          -(2 * (2 * Real.pi / 5)) by norm_num,
        show (((2 : Fin 5) : ℕ) - (((2 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          2 * (2 * Real.pi / 5) by norm_num,
        cos_neg, hcos2]; ring
    · change 1 - cos ((((3 : Fin 5) : ℕ) - (((3 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5)) +
        (1 - cos ((((3 : Fin 5) : ℕ) - (((3 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5))) =
        (5 + sqrt 5) / 2
      rw [show (((3 : Fin 5) : ℕ) - (((3 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          3 * (2 * Real.pi / 5) by norm_num,
        show (((3 : Fin 5) : ℕ) - (((3 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          2 * (2 * Real.pi / 5) by norm_num,
        hcos3, hcos2]; ring
    · change 1 - cos ((((4 : Fin 5) : ℕ) - (((4 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5)) +
        (1 - cos ((((4 : Fin 5) : ℕ) - (((4 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5))) =
        (5 + sqrt 5) / 2
      rw [show (((4 : Fin 5) : ℕ) - (((4 : Fin 5) + 2 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          3 * (2 * Real.pi / 5) by norm_num,
        show (((4 : Fin 5) : ℕ) - (((4 : Fin 5) + 3 : Fin 5) : ℕ)) * (2 * Real.pi / 5) =
          2 * (2 * Real.pi / 5) by norm_num,
        hcos3, hcos2]; ring
  have hobj : (∑ x : Fin 5, ∑ y : Fin 5, c5AdjMatrix x y * (1 - ⟪(v x : EuclideanSpace ℝ (Fin 2)),
        (v y : EuclideanSpace ℝ (Fin 2))⟫)) = (25 + 5 * sqrt 5) / 2 := by
    simp_rw [hinner, hc5_row]; simp; ring
  rw [← hobj]; exact le_sdp 2 c5AdjMatrix v

/-- **Exact two-dimensional integrality ratio (Eq. (3))**:
$$\alpha_2 = \frac{32}{25 + 5\sqrt{5}}.$$ -/
theorem integralityRatio_two_eq : integralityRatio 2 = alphaTwoExact := by
  apply le_antisymm
  · have hsdp2 : 0 < sdp 2 c5AdjMatrix := lt_of_lt_of_le (by positivity) sdp_two_c5AdjMatrix_ge
    have hle := integralityRatio_le_div (by norm_num : 1 ≤ 2)
      (fun i j ↦ by rw [c5AdjMatrix_apply]; split_ifs <;> norm_num) hsdp2
    rw [sdp_one_c5AdjMatrix] at hle; refine hle.trans ((div_le_iff₀ hsdp2).mpr ?_)
    dsimp only [alphaTwoExact]; have hsq5 : 0 < 25 + 5 * sqrt 5 := by positivity
    calc (16 : ℝ) = (32 / (25 + 5 * sqrt 5)) * ((25 + 5 * sqrt 5) / 2) := by
          field_simp [hsq5.ne']; ring
      _ ≤ (32 / (25 + 5 * sqrt 5)) * sdp 2 c5AdjMatrix :=
          mul_le_mul_of_nonneg_left sdp_two_c5AdjMatrix_ge (by positivity)
  · exact main_upper_bound (by norm_num : 2 ≤ 2) isMainFeasible_windmillKernel

/-- **Theorem 1.1 (case $n = 2$)**: The optimal value of the two-dimensional
factor-revealing problem equals $\alpha_2 = \frac{32}{25 + 5\sqrt{5}}$. -/
theorem main_theorem_two : mainOptValue 2 = integralityRatio 2 := by
  apply le_antisymm (mainOptValue_le_integralityRatio (by norm_num : 2 ≤ 2))
  rw [integralityRatio_two_eq]
  exact le_csSup ⟨integralityRatio 2, fun _ ⟨_, hfeas⟩ ↦ main_upper_bound (by norm_num) hfeas⟩
    ⟨windmillKernel, isMainFeasible_windmillKernel⟩

/-- **Theorem 1.1**: For every dimension $n \ge 2$, the optimal value of the
factor-revealing optimization problem equals the integrality ratio $\alpha_n$. -/
theorem main_theorem {n : ℕ} (hn : 2 ≤ n) : mainOptValue n = integralityRatio n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact main_theorem_two
  · exact main_theorem_ge_three (Nat.succ_le_of_lt hn3)

end Papers.arxiv_1808_02346
