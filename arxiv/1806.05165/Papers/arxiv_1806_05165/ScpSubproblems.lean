module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Esrafilian, Rajeev Gangula, David
   Gesbert, "Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches",
   arXiv:1806.05165 (v2), https://arxiv.org/abs/1806.05165. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05165.Defs
public import Papers.arxiv_1806_05165.ConvexityLemmas
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Scheduling LP and Successive Convex Approximation Subproblems (Section V-A–V-E)

Formalizes Sections V-A through V-E of Esrafilian, Gangula, and Gesbert (`arXiv:1806.05165v2`,
`TrajectoryDesign.tex`):
1. **First-order Taylor bounds & affine approximations**: univariate, squared-norm, and joint
   `auxThroughput` tangent lower bounds.
2. **Scheduling LP attainment (Section V-A, eq. (30))**: existence of an optimal relaxed TDMA
   schedule maximizing the worst-case user throughput `min_k C_k^{up}` for fixed `(X, z)`.
3. **Repaired convex SCP subproblems (Sections V-B, V-C, V-E)**: formalizes the tight convex
   upper/lower-envelope SCP formulations `IsFeasibleRepairedTrjOpt` and `IsFeasibleRepairedAltOpt`
   using convex epigraph bounds on `phiW`, `phiF`, `phiL`, `phiM`, `phiO`, and `phiH` together
   with tangent lower bounds on `phiL`, `phiTheta`, and `phiH`, proves convexity of both feasible
   sets, tightness at the current iterate (`Steps (a)` and `(d)`), and global lower-bound validity
   (`Steps (c)` and `(f)`). Literal eq. (32), (34), (35) counterexamples live in
   `Papers.arxiv_1806_05165.ScpCounterexamples`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real InnerProductSpace
open Filter Set Topology

/-! ### 1. First-Order Tangent Lower Bounds and Elevation Angle Bounds -/

/-- First-order Taylor lower bound for a convex function `f : ℝ → ℝ` at an interior point `x₀`:
`f x₀ + f' * (x - x₀) ≤ f x` for all `x ∈ s`. -/
theorem taylor_lower_bound_real {s : Set ℝ} {f : ℝ → ℝ} {x₀ f' : ℝ}
    (hf : ConvexOn ℝ s f) (hx₀ : x₀ ∈ s) (hd : HasDerivAt f f' x₀) {x : ℝ} (hx : x ∈ s) :
    f x₀ + f' * (x - x₀) ≤ f x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hsl := hf.slope_le_of_hasDerivAt hx hx₀ hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp
  · have hsl := hf.le_slope_of_hasDerivAt hx₀ hx hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- First-order tangent lower bound for the squared Euclidean distance `phiL u x = ‖x - u‖²` on
`EuclideanSpace ℝ (Fin 2)`: `‖x₀ - u‖² + 2 ⟪x₀ - u, x - x₀⟫ ≤ ‖x - u‖²`. -/
theorem phiL_taylor_lower_bound (u x₀ x : EuclideanSpace ℝ (Fin 2)) :
    phiL u x₀ + 2 * inner ℝ (x₀ - u) (x - x₀) ≤ phiL u x := by
  rw [phiL_def, phiL_def]
  have hvec : x - u = (x₀ - u) + (x - x₀) := by abel
  rw [hvec, norm_add_sq_real]
  linarith [sq_nonneg ‖x - x₀‖]

/-- Joint first-order tangent lower bound for `auxThroughput` in `(f, w, l)` on
`{ (f, w, l) | 0 ≤ f ∧ 0 < w ∧ 0 ≤ l }`. -/
theorem auxThroughput_taylor_lower_bound (p : ChannelModelParams) {P noiseVar z : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z)
    {f₀ w₀ l₀ f w l : ℝ} (hf₀ : 0 ≤ f₀) (hw₀ : 0 < w₀) (hl₀ : 0 ≤ l₀)
    (hf : 0 ≤ f) (hw : 0 < w) (hl : 0 ≤ l) :
    auxThroughput p P noiseVar z f₀ w₀ l₀ +
      deriv (fun f' ↦ auxThroughput p P noiseVar z f' w₀ l₀) f₀ * (f - f₀) +
      deriv (fun w' ↦ auxThroughput p P noiseVar z f₀ w' l₀) w₀ * (w - w₀) +
      deriv (fun l' ↦ auxThroughput p P noiseVar z f₀ w₀ l') l₀ * (l - l₀) ≤
      auxThroughput p P noiseVar z f w l := by
  let g : ℝ → ℝ := fun t ↦
    auxThroughput p P noiseVar z (f₀ + t * (f - f₀)) (w₀ + t * (w - w₀)) (l₀ + t * (l - l₀))
  let df := deriv (fun f' ↦ auxThroughput p P noiseVar z f' w₀ l₀) f₀
  let dw := deriv (fun w' ↦ auxThroughput p P noiseVar z f₀ w' l₀) w₀
  let dl := deriv (fun l' ↦ auxThroughput p P noiseVar z f₀ w₀ l') l₀
  have hg_cvx : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    obtain ⟨ht10, ht11⟩ := Set.mem_Icc.mp ht₁
    obtain ⟨ht20, ht21⟩ := Set.mem_Icc.mp ht₂
    have hmem1 : (f₀ + t₁ * (f - f₀), w₀ + t₁ * (w - w₀), l₀ + t₁ * (l - l₀)) ∈
        {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2} := by
      rw [Set.mem_ofPred_eq]; dsimp only
      exact ⟨by nlinarith,
        by rcases eq_or_lt_of_le ht10 with rfl | ht10' <;> nlinarith, by nlinarith⟩
    have hmem2 : (f₀ + t₂ * (f - f₀), w₀ + t₂ * (w - w₀), l₀ + t₂ * (l - l₀)) ∈
        {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2.1 ∧ 0 ≤ q.2.2} := by
      rw [Set.mem_ofPred_eq]; dsimp only
      exact ⟨by nlinarith,
        by rcases eq_or_lt_of_le ht20 with rfl | ht20' <;> nlinarith, by nlinarith⟩
    have hfst : f₀ + (a * t₁ + b * t₂) * (f - f₀) =
        a * (f₀ + t₁ * (f - f₀)) + b * (f₀ + t₂ * (f - f₀)) := by
      calc f₀ + (a * t₁ + b * t₂) * (f - f₀)
          = f₀ * (a + b) + (a * t₁ + b * t₂) * (f - f₀) := by rw [hab, mul_one]
        _ = a * (f₀ + t₁ * (f - f₀)) + b * (f₀ + t₂ * (f - f₀)) := by ring
    have hsnd1 : w₀ + (a * t₁ + b * t₂) * (w - w₀) =
        a * (w₀ + t₁ * (w - w₀)) + b * (w₀ + t₂ * (w - w₀)) := by
      calc w₀ + (a * t₁ + b * t₂) * (w - w₀)
          = w₀ * (a + b) + (a * t₁ + b * t₂) * (w - w₀) := by rw [hab, mul_one]
        _ = a * (w₀ + t₁ * (w - w₀)) + b * (w₀ + t₂ * (w - w₀)) := by ring
    have hsnd2 : l₀ + (a * t₁ + b * t₂) * (l - l₀) =
        a * (l₀ + t₁ * (l - l₀)) + b * (l₀ + t₂ * (l - l₀)) := by
      calc l₀ + (a * t₁ + b * t₂) * (l - l₀)
          = l₀ * (a + b) + (a * t₁ + b * t₂) * (l - l₀) := by rw [hab, mul_one]
        _ = a * (l₀ + t₁ * (l - l₀)) + b * (l₀ + t₂ * (l - l₀)) := by ring
    have h2 := (convexOn_auxThroughput p hP hnoise hz).2 hmem1 hmem2 ha hb hab
    dsimp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h2
    change auxThroughput p P noiseVar z (f₀ + (a * t₁ + b * t₂) * (f - f₀))
      (w₀ + (a * t₁ + b * t₂) * (w - w₀)) (l₀ + (a * t₁ + b * t₂) * (l - l₀)) ≤
      a * g t₁ + b * g t₂
    rw [hfst, hsnd1, hsnd2]
    exact h2
  have hdf_eq : df =
      -(P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ (p.nlos.alpha / 2))) /
        (w₀ * (1 + f₀) ^ 2 * Real.log 2 *
          (1 + (1 / (w₀ * (1 + f₀)) + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ (p.nlos.alpha / 2))))) :=
    (hasDerivAt_auxThroughput_f p hP hnoise hz (by linarith) hw₀ hl₀).deriv
  have hdw_eq : dw =
      -(P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ (p.nlos.alpha / 2))) /
        (w₀ ^ 2 * (1 + f₀) * Real.log 2 *
          (1 + (1 / (w₀ * (1 + f₀)) + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ (p.nlos.alpha / 2))))) :=
    (hasDerivAt_auxThroughput_w p hP hnoise hz (by linarith) hw₀ hl₀).deriv
  have hdl_eq : dl =
      -((1 / (w₀ * (1 + f₀)) + p.betaRatio) * P * p.los.beta * (p.nlos.alpha / 2)) /
        (noiseVar * (z ^ 2 + l₀) ^ (p.nlos.alpha / 2 + 1) * Real.log 2 *
          (1 + (1 / (w₀ * (1 + f₀)) + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ (p.nlos.alpha / 2))))) :=
    (hasDerivAt_auxThroughput_l p hP hnoise hz (by linarith) hw₀ hl₀).deriv
  have hg_deriv : HasDerivAt g (df * (f - f₀) + dw * (w - w₀) + dl * (l - l₀)) 0 := by
    have hbeta := p.los.beta_pos; have hbr := p.betaRatio_pos.le
    have hd0 : 0 < z ^ 2 + l₀ := by positivity
    let α := p.nlos.alpha / 2
    have hpow0 : 0 < (z ^ 2 + l₀) ^ α := Real.rpow_pos_of_pos hd0 α
    have h1f0 : 0 < 1 + f₀ := by linarith
    have hf_lin : HasDerivAt (fun t : ℝ ↦ f₀ + t * (f - f₀)) (f - f₀) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (f - f₀)).const_add f₀
    have hw_lin : HasDerivAt (fun t : ℝ ↦ w₀ + t * (w - w₀)) (w - w₀) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (w - w₀)).const_add w₀
    have hl_lin : HasDerivAt (fun t : ℝ ↦ l₀ + t * (l - l₀)) (l - l₀) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (l - l₀)).const_add l₀
    have hprod_wf : HasDerivAt (fun t : ℝ ↦ (w₀ + t * (w - w₀)) * (1 + (f₀ + t * (f - f₀))))
        ((w - w₀) * (1 + f₀) + w₀ * (f - f₀)) 0 :=
      (hw_lin.fun_mul (hf_lin.const_add 1)).congr_deriv (by simp only [zero_mul, add_zero])
    have hinv_wf : HasDerivAt (fun t : ℝ ↦ ((w₀ + t * (w - w₀)) * (1 + (f₀ + t * (f - f₀))))⁻¹)
        (-((w - w₀) * (1 + f₀) + w₀ * (f - f₀)) / (w₀ * (1 + f₀)) ^ 2) 0 :=
      (hprod_wf.fun_inv
        (by simp only [zero_mul, add_zero]; exact (mul_pos hw₀ h1f0).ne')).congr_deriv
        (by simp only [zero_mul, add_zero])
    have hbase : HasDerivAt (fun t : ℝ ↦ z ^ 2 + (l₀ + t * (l - l₀))) (l - l₀) 0 := by
      simpa using hl_lin.const_add (z ^ 2)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (z ^ 2 + (l₀ + t * (l - l₀))) ^ α)
        ((l - l₀) * α * (z ^ 2 + l₀) ^ (α - 1)) 0 :=
      (hbase.rpow_const
        (Or.inl (by simp only [zero_mul, add_zero]; exact hd0.ne'))).congr_deriv
        (by simp only [zero_mul, add_zero])
    have hden_l : HasDerivAt (fun t : ℝ ↦ noiseVar * (z ^ 2 + (l₀ + t * (l - l₀))) ^ α)
        (noiseVar * ((l - l₀) * α * (z ^ 2 + l₀) ^ (α - 1))) 0 := by
      simpa using hrpow.const_mul noiseVar
    have hnum_l : HasDerivAt (fun t : ℝ ↦ P * p.los.beta /
        (noiseVar * (z ^ 2 + (l₀ + t * (l - l₀))) ^ α))
        (-(P * p.los.beta) * (noiseVar * ((l - l₀) * α * (z ^ 2 + l₀) ^ (α - 1))) /
          (noiseVar * (z ^ 2 + l₀) ^ α) ^ 2) 0 := by
      have hinv_den := hden_l.fun_inv
        (by simp only [zero_mul, add_zero]; exact (mul_pos hnoise hpow0).ne')
      have hmul_den : HasDerivAt
          (fun t : ℝ ↦ P * p.los.beta * (noiseVar * (z ^ 2 + (l₀ + t * (l - l₀))) ^ α)⁻¹)
          (-(P * p.los.beta) * (noiseVar * ((l - l₀) * α * (z ^ 2 + l₀) ^ (α - 1))) /
            (noiseVar * (z ^ 2 + l₀) ^ α) ^ 2) 0 :=
        (hinv_den.const_mul (P * p.los.beta)).congr_deriv
          (by simp only [zero_mul, add_zero]; ring)
      simpa only [div_eq_mul_inv] using hmul_den
    have hq_t : HasDerivAt (fun t : ℝ ↦
        ((w₀ + t * (w - w₀)) * (1 + (f₀ + t * (f - f₀))))⁻¹ + p.betaRatio)
        (-((w - w₀) * (1 + f₀) + w₀ * (f - f₀)) / (w₀ * (1 + f₀)) ^ 2) 0 :=
      hinv_wf.add_const p.betaRatio
    have hprod_all : HasDerivAt
        (fun t : ℝ ↦
          (((w₀ + t * (w - w₀)) * (1 + (f₀ + t * (f - f₀))))⁻¹ + p.betaRatio) *
            (P * p.los.beta / (noiseVar * (z ^ 2 + (l₀ + t * (l - l₀))) ^ α)))
        (-((w - w₀) * (1 + f₀) + w₀ * (f - f₀)) / (w₀ * (1 + f₀)) ^ 2 *
            (P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ α)) +
          ((w₀ * (1 + f₀))⁻¹ + p.betaRatio) *
            (-(P * p.los.beta) * (noiseVar * ((l - l₀) * α * (z ^ 2 + l₀) ^ (α - 1))) /
              (noiseVar * (z ^ 2 + l₀) ^ α) ^ 2)) 0 :=
      (hq_t.fun_mul hnum_l).congr_deriv (by simp only [zero_mul, add_zero])
    have hpos_arg : 0 < 1 + ((w₀ * (1 + f₀))⁻¹ + p.betaRatio) *
        (P * p.los.beta / (noiseVar * (z ^ 2 + l₀) ^ α)) :=
      add_pos zero_lt_one (mul_pos (add_pos_of_pos_of_nonneg
        (inv_pos.mpr (mul_pos hw₀ h1f0)) hbr) (div_pos (mul_pos hP hbeta)
          (mul_pos hnoise hpow0)))
    have hlog := ((hprod_all.const_add 1).log
      (by simp only [zero_mul, add_zero]; exact hpos_arg.ne')).div_const (Real.log 2)
    have hg_eq : g = fun t : ℝ ↦ Real.log (1 + (((w₀ + t * (w - w₀)) *
        (1 + (f₀ + t * (f - f₀))))⁻¹ + p.betaRatio) *
        (P * p.los.beta / (noiseVar * (z ^ 2 + (l₀ + t * (l - l₀))) ^ α))) / Real.log 2 := by
      ext t; dsimp [g, α]; rw [auxThroughput_def, Real.logb, one_div]
    rw [hg_eq]; refine hlog.congr_deriv ?_
    rw [hdf_eq, hdw_eq, hdl_eq]
    have hrpow_sq : ((z ^ 2 + l₀) ^ α) ^ 2 = (z ^ 2 + l₀) ^ (α - 1) * (z ^ 2 + l₀) ^ (α + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_add hd0]; congr 1; ring
    have hsub1 : (z ^ 2 + l₀) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
    have hsub2 : (z ^ 2 + l₀) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp only [zero_mul, add_zero]
    rw [show (noiseVar * (z ^ 2 + l₀) ^ α) ^ 2 =
      noiseVar ^ 2 * ((z ^ 2 + l₀) ^ (α - 1) * (z ^ 2 + l₀) ^ (α + 1)) by
      rw [mul_pow, hrpow_sq]]
    dsimp [α] at hpos_arg ⊢
    field_simp [hw₀.ne', h1f0.ne', hnoise.ne', hpow0.ne', hsub1, hsub2, hlog2, hpos_arg.ne']
    ring
  have htlb := taylor_lower_bound_real hg_cvx (Set.left_mem_Icc.mpr zero_le_one)
    hg_deriv (Set.right_mem_Icc.mpr zero_le_one)
  dsimp [g] at htlb
  simp only [zero_mul, add_zero, one_mul, sub_zero, mul_one, add_sub_cancel] at htlb
  linarith

private lemma arctan_add_div_le_pi_div_two {t : ℝ} (ht : 0 < t) :
    Real.arctan t + t / (1 + t ^ 2) ≤ Real.pi / 2 := by
  have hu : 0 < t⁻¹ := inv_pos.mpr ht
  have hat : Real.arctan t = Real.pi / 2 - Real.arctan t⁻¹ :=
    Real.arctan_inv_of_pos ht ▸ (sub_sub_cancel (Real.pi / 2) (Real.arctan t)).symm
  have hdiv : t / (1 + t ^ 2) = t⁻¹ / (1 + (t⁻¹) ^ 2) := by
    field_simp [ht.ne', (by positivity : 1 + t ^ 2 ≠ 0), (by positivity : 1 + (t⁻¹) ^ 2 ≠ 0)]; ring
  have hsub : t⁻¹ / (1 + (t⁻¹) ^ 2) ≤ Real.arctan t⁻¹ := by
    let φ : ℝ → ℝ := fun u ↦ Real.arctan u - u / (1 + u ^ 2)
    have hmono : MonotoneOn φ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro u _
        have hpos : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 :=
          fun x ↦ (zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg x))).ne'
        exact (Real.continuous_arctan.sub (continuous_id.div
          (continuous_const.add (continuous_pow 2)) hpos)).continuousWithinAt
      · intro u _
        have hd : 1 + u ^ 2 ≠ 0 :=
          (zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg u))).ne'
        exact ((Real.hasDerivAt_arctan u).sub
          ((hasDerivAt_id' u).div ((hasDerivAt_pow 2 u).const_add 1)
            hd)).differentiableAt.differentiableWithinAt
      · intro u _
        have hd : 1 + u ^ 2 ≠ 0 :=
          (zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg u))).ne'
        have hderiv : HasDerivAt φ (2 * u ^ 2 / (1 + u ^ 2) ^ 2) u := by
          refine ((Real.hasDerivAt_arctan u).sub
            ((hasDerivAt_id' u).div ((hasDerivAt_pow 2 u).const_add 1)
              hd)).congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hd]; ring
        rw [hderiv.deriv]; positivity
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu.le
    dsimp [φ] at h0; simp only [Real.arctan_zero, zero_div, sub_zero] at h0; linarith
  linarith

/-- Auxiliary throughput `auxThroughput` equals `nodeSlotThroughputUp` when evaluated at the
exact squared distance `l = ‖x - u‖²`, elevation `θ = elevationAngle z ‖x - u‖`,
`f = exp(-a θ + b)`, and `w = ((z² + l)^{(A-1)α_LoS/2} - B)⁻¹`. -/
theorem auxThroughput_eq_nodeSlotThroughputUp (p : ChannelModelParams) (c : LoSModelCoeffs)
    {P noiseVar z : ℝ} (hz : 0 < z) (u x : EuclideanSpace ℝ (Fin 2)) :
    let l := horizDistSq x u
    let θ := elevationAngle z ‖x - u‖
    let f := phiF c.a c.b θ
    let w := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l
    auxThroughput p P noiseVar z f w l = nodeSlotThroughputUp p c P noiseVar u x z := by
  intro l θ f w
  have hd_pos : 0 < dist3DFromHoriz z ‖x - u‖ := dist3DFromHoriz_pos hz
  have hz2l_pos : 0 < z ^ 2 + l := by
    dsimp [l]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (horizDistSq_nonneg _ _)
  have hd_rpow : ∀ e : ℝ, dist3DFromHoriz z ‖x - u‖ ^ e = (z ^ 2 + l) ^ (e / 2) := by
    intro e
    have h1 : dist3DFromHoriz z ‖x - u‖ = (z ^ 2 + l) ^ ((1 : ℝ) / 2) := by
      rw [dist3DFromHoriz_def, Real.sqrt_eq_rpow]; dsimp [l]; rw [horizDistSq_def]
    rw [h1, ← Real.rpow_mul hz2l_pos.le]
    congr 1; ring
  have h1f_pos : 0 < 1 + f := by dsimp [f]; rw [phiF_def]; positivity
  rw [nodeSlotThroughputUp_def, slotThroughputUp_def, nodeSlotAvgGain_def, avgChannelGain_def,
    auxThroughput_def]
  congr 2
  rw [hd_rpow ((p.alphaRatio - 1) * p.los.alpha), hd_rpow p.nlos.alpha]
  dsimp [w, f, θ]
  rw [phiW_def, phiF_def]
  set U := (z ^ 2 + l) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)
  set E := Real.exp (-c.a * elevationAngle z ‖x - u‖ + c.b)
  have hE1 : 1 + E ≠ 0 := by dsimp [E]; positivity
  have hPowNlos : (z ^ 2 + l) ^ (p.nlos.alpha / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hz2l_pos _).ne'
  by_cases hUB : U - p.betaRatio = 0
  · rw [hUB]; simp [div_eq_mul_inv]; ring
  · rw [one_div, mul_inv, inv_inv]; field_simp [h1f_pos.ne', hE1, hPowNlos]

/-! ### 2. Scheduling LP Attainment (Section V-A, eq. (30)) -/

/-- Set of valid relaxed TDMA schedules `IsValidRelaxedSchedule` is compact in
`Fin K → Fin Nc → ℝ`. -/
theorem isCompact_isValidRelaxedSchedule (K Nc : ℕ) :
    IsCompact {Q : Fin K → Fin Nc → ℝ | IsValidRelaxedSchedule Q} := by
  have heq : {Q : Fin K → Fin Nc → ℝ | IsValidRelaxedSchedule Q} =
      (Set.pi Set.univ fun _ : Fin K ↦ Set.pi Set.univ fun _ : Fin Nc ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ n : Fin Nc, {Q : Fin K → Fin Nc → ℝ | ∑ k : Fin K, Q k n ≤ 1} := by
    ext Q
    simp only [Set.mem_ofPred_eq, isValidRelaxedSchedule_def, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_iInter, Set.mem_Icc]
  have hsum_cont : ∀ (s : Finset (Fin K)) (g : Fin K → (Fin K → Fin Nc → ℝ) → ℝ),
      (∀ k ∈ s, Continuous (g k)) → Continuous (fun Q ↦ ∑ k ∈ s, g k Q) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | insert a s ha ih =>
      intro g hg
      have heq' : (fun Q ↦ ∑ k ∈ insert a s, g k Q) = fun Q ↦ g a Q + ∑ k ∈ s, g k Q := by
        ext Q; exact Finset.sum_insert ha
      rw [heq']
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih g fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
  rw [heq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  refine isClosed_iInter (X := Fin K → Fin Nc → ℝ) fun n ↦ ?_
  exact isClosed_le (α := ℝ) (β := Fin K → Fin Nc → ℝ)
    (hsum_cont Finset.univ _ fun k _ ↦
      (continuous_apply n : Continuous fun x : Fin Nc → ℝ ↦ x n).comp
        (continuous_apply k : Continuous fun Q : Fin K → Fin Nc → ℝ ↦ Q k))
    continuous_const

/-- The zero schedule `Q = 0` is always a valid relaxed TDMA schedule. -/
theorem zero_isValidRelaxedSchedule (K Nc : ℕ) :
    IsValidRelaxedSchedule (fun (_ : Fin K) (_ : Fin Nc) ↦ (0 : ℝ)) := by
  rw [isValidRelaxedSchedule_def]
  exact ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩

/-- **Section V-A Scheduling LP attainment (eq. (30))**: for any `K > 0`, fixed horizontal
trajectory `X`, and altitude `z`, there exists an optimal relaxed TDMA schedule `Q*` maximizing
the worst-case user throughput `min_k C_k^{up}`. -/
theorem exists_optimal_relaxed_schedule {K Nc : ℕ} (hK : 0 < K) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin 2))
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ∃ Qstar : Fin K → Fin Nc → ℝ, IsValidRelaxedSchedule Qstar ∧
      ∀ Q : Fin K → Fin Nc → ℝ, IsValidRelaxedSchedule Q →
        minUserThroughputUp hK p c P noiseVar u Q X z ≤
          minUserThroughputUp hK p c P noiseVar u Qstar X z := by
  let S := {Q : Fin K → Fin Nc → ℝ | IsValidRelaxedSchedule Q}
  have hS_comp : IsCompact S := isCompact_isValidRelaxedSchedule K Nc
  have hS_ne : S.Nonempty := ⟨fun _ _ ↦ 0, zero_isValidRelaxedSchedule K Nc⟩
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsum_cont : ∀ (s : Finset (Fin Nc)) (g : Fin Nc → (Fin K → Fin Nc → ℝ) → ℝ),
      (∀ n ∈ s, Continuous (g n)) → Continuous (fun Q ↦ ∑ n ∈ s, g n Q) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | insert a s ha ih =>
      intro g hg
      have heq' : (fun Q ↦ ∑ n ∈ insert a s, g n Q) = fun Q ↦ g a Q + ∑ n ∈ s, g n Q := by
        ext Q; exact Finset.sum_insert ha
      rw [heq']
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih g fun n hn ↦ hg n (Finset.mem_insert_of_mem hn))
  have hinf_cont : ∀ (s : Finset (Fin K)) (hs : s.Nonempty)
      (g : Fin K → (Fin K → Fin Nc → ℝ) → ℝ),
      (∀ k ∈ s, Continuous (g k)) → Continuous (fun Q ↦ s.inf' hs fun k ↦ g k Q) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro _ g hg
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hg a (Finset.mem_insert_self a ∅)
      · have heq' : (fun Q ↦ (insert a s).inf' (Finset.insert_nonempty a s) fun k ↦ g k Q) =
            fun Q ↦ min (g a Q) (s.inf' hs' fun k ↦ g k Q) := by
          ext Q; exact Finset.inf'_insert (f := fun k ↦ g k Q) hs'
        rw [heq']
        exact Continuous.min (α := ℝ) (β := Fin K → Fin Nc → ℝ)
          (hg a (Finset.mem_insert_self a s))
          (ih hs' g fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
  have hcont : Continuous (fun Q : Fin K → Fin Nc → ℝ ↦
      minUserThroughputUp hK p c P noiseVar u Q X z) := by
    have heq : (fun Q : Fin K → Fin Nc → ℝ ↦ minUserThroughputUp hK p c P noiseVar u Q X z) =
        fun Q ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
          avgUserThroughputUp (Q k)
            (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z) := by
      ext Q; exact minUserThroughputUp_def hK p c P noiseVar u Q X z
    rw [heq]
    refine hinf_cont Finset.univ Finset.univ_nonempty _ fun k _ ↦ ?_
    have havg : (fun Q : Fin K → Fin Nc → ℝ ↦ avgUserThroughputUp (Q k)
        (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z)) =
        fun Q ↦ (∑ n : Fin Nc, Q k n *
          nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z) / (Nc : ℝ) := by
      ext Q; exact avgUserThroughputUp_def _ _
    rw [havg]
    exact (hsum_cont Finset.univ _ fun n _ ↦
      ((continuous_apply n : Continuous fun x : Fin Nc → ℝ ↦ x n).comp
        (continuous_apply k : Continuous fun Q : Fin K → Fin Nc → ℝ ↦ Q k)).mul
        continuous_const).div_const _
  obtain ⟨Qstar, hQstar_mem, hQstar_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  exact ⟨Qstar, hQstar_mem, fun Q hQ ↦ hQstar_max hQ⟩

/-! ### 3. First-Order Taylor Affine Approximations -/

/-- First-order Taylor affine approximation of `phiW z gamma B` at `l₀`. -/
@[expose] noncomputable def phiWTaylor (z gamma B l₀ l : ℝ) : ℝ :=
  phiW z gamma B l₀ + deriv (phiW z gamma B) l₀ * (l - l₀)

lemma phiWTaylor_def (z gamma B l₀ l : ℝ) :
    phiWTaylor z gamma B l₀ l =
      phiW z gamma B l₀ + deriv (phiW z gamma B) l₀ * (l - l₀) := rfl

/-- First-order Taylor affine approximation of `phiF a b` at `θ₀`. -/
@[expose] noncomputable def phiFTaylor (a b theta₀ theta : ℝ) : ℝ :=
  phiF a b theta₀ + deriv (phiF a b) theta₀ * (theta - theta₀)

lemma phiFTaylor_def (a b theta₀ theta : ℝ) :
    phiFTaylor a b theta₀ theta =
      phiF a b theta₀ + deriv (phiF a b) theta₀ * (theta - theta₀) := rfl

/-- First-order Taylor affine approximation of `phiL u` at `x₀`. -/
@[expose] noncomputable def phiLTaylor (u x₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  phiL u x₀ + 2 * inner ℝ (x₀ - u) (x - x₀)

lemma phiLTaylor_def (u x₀ x : EuclideanSpace ℝ (Fin 2)) :
    phiLTaylor u x₀ x = phiL u x₀ + 2 * inner ℝ (x₀ - u) (x - x₀) := rfl

/-- First-order Taylor affine approximation of `phiTheta z` at `l₀`. -/
@[expose] noncomputable def phiThetaTaylor (z l₀ l : ℝ) : ℝ :=
  phiTheta z l₀ + deriv (phiTheta z) l₀ * (l - l₀)

lemma phiThetaTaylor_def (z l₀ l : ℝ) :
    phiThetaTaylor z l₀ l = phiTheta z l₀ + deriv (phiTheta z) l₀ * (l - l₀) := rfl

/-- First-order Taylor affine approximation of `auxThroughput p P noiseVar z` at `(f₀, w₀, l₀)`.
-/
@[expose] noncomputable def auxThroughputTaylor (p : ChannelModelParams)
    (P noiseVar z f₀ w₀ l₀ f w l : ℝ) : ℝ :=
  auxThroughput p P noiseVar z f₀ w₀ l₀ +
    deriv (fun f' ↦ auxThroughput p P noiseVar z f' w₀ l₀) f₀ * (f - f₀) +
    deriv (fun w' ↦ auxThroughput p P noiseVar z f₀ w' l₀) w₀ * (w - w₀) +
    deriv (fun l' ↦ auxThroughput p P noiseVar z f₀ w₀ l') l₀ * (l - l₀)

lemma auxThroughputTaylor_def (p : ChannelModelParams) (P noiseVar z f₀ w₀ l₀ f w l : ℝ) :
    auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ f w l =
      auxThroughput p P noiseVar z f₀ w₀ l₀ +
        deriv (fun f' ↦ auxThroughput p P noiseVar z f' w₀ l₀) f₀ * (f - f₀) +
        deriv (fun w' ↦ auxThroughput p P noiseVar z f₀ w' l₀) w₀ * (w - w₀) +
        deriv (fun l' ↦ auxThroughput p P noiseVar z f₀ w₀ l') l₀ * (l - l₀) := rfl

/-- First-order Taylor affine approximation of `phiM a b r` at `z₀`. -/
@[expose] noncomputable def phiMTaylor (a b r z₀ z : ℝ) : ℝ :=
  phiM a b r z₀ + deriv (phiM a b r) z₀ * (z - z₀)

lemma phiMTaylor_def (a b r z₀ z : ℝ) :
    phiMTaylor a b r z₀ z = phiM a b r z₀ + deriv (phiM a b r) z₀ * (z - z₀) := rfl

/-- First-order Taylor affine approximation of `phiO r gamma B` at `h₀`. -/
@[expose] noncomputable def phiOTaylor (r gamma B h₀ h : ℝ) : ℝ :=
  phiO r gamma B h₀ + deriv (phiO r gamma B) h₀ * (h - h₀)

lemma phiOTaylor_def (r gamma B h₀ h : ℝ) :
    phiOTaylor r gamma B h₀ h = phiO r gamma B h₀ + deriv (phiO r gamma B) h₀ * (h - h₀) := rfl

/-- First-order Taylor affine approximation of `phiH z = z²` at `z₀`. -/
@[expose] noncomputable def phiHTaylor (z₀ z : ℝ) : ℝ :=
  phiH z₀ + deriv phiH z₀ * (z - z₀)

lemma phiHTaylor_def (z₀ z : ℝ) :
    phiHTaylor z₀ z = phiH z₀ + deriv phiH z₀ * (z - z₀) := rfl

/-! ### 4. Repaired Convex SCP Subproblems (Section V-E, Steps `(a)–(f)`) -/

/-- **Repaired convex horizontal trajectory SCP subproblem (Section V-B / V-E)**:
given local trajectory `Xj` and altitude `z > 0`, enforces convex upper/lower envelopes:
- `lUp ≥ phiL (u k) (X n)`,
- `0 ≤ lLo ≤ phiLTaylor (u k) (Xj n) (X n)`,
- `B < (z² + lLo)^γ` and `w ≥ phiW z γ B lLo` (convex epigraph of `phiW`, which is convex and
  antitone),
- `0 ≤ theta ≤ phiThetaTaylor z l₀ lUp` (affine upper envelope of convex antitone `phiTheta`),
- `f ≥ phiF a_k b_k theta`,
- `(1/N_c) ∑_n Q_{k,n} auxThroughputTaylor(f, w, lUp) ≥ μ_hp`. -/
def IsFeasibleRepairedTrjOpt {K Nc : ℕ} (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (f w lUp lLo theta : Fin K → Fin Nc → ℝ) (muHp : ℝ) : Prop :=
  IsValidCommTrajectory hNc hMin hMax rhoMax X z ∧
  (∀ k n,
    let l₀ := horizDistSq (Xj n) (u k)
    let γ := (p.alphaRatio - 1) * p.los.alpha / 2
    0 ≤ f k n ∧ 0 < w k n ∧ 0 ≤ lLo k n ∧ 0 ≤ lUp k n ∧ 0 ≤ theta k n ∧
    p.betaRatio < (z ^ 2 + lLo k n) ^ γ ∧
    lUp k n ≥ phiL (u k) (X n) ∧
    lLo k n ≤ phiLTaylor (u k) (Xj n) (X n) ∧
    w k n ≥ phiW z γ p.betaRatio (lLo k n) ∧
    theta k n ≤ phiThetaTaylor z l₀ (lUp k n) ∧
    f k n ≥ phiF (c k).a (c k).b (theta k n)) ∧
  (∀ k : Fin K,
    (∑ n : Fin Nc, Q k n *
      let l₀ := horizDistSq (Xj n) (u k)
      let θ₀ := elevationAngle z ‖Xj n - u k‖
      let f₀ := phiF (c k).a (c k).b θ₀
      let w₀ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
      auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ (f k n) (w k n) (lUp k n)) / (Nc : ℝ) ≥ muHp)

/-- Unfolding lemma for `IsFeasibleRepairedTrjOpt`. -/
@[simp] theorem isFeasibleRepairedTrjOpt_def {K Nc : ℕ} (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (f w lUp lLo theta : Fin K → Fin Nc → ℝ) (muHp : ℝ) :
    IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Q Xj z X f w lUp lLo theta muHp ↔
      IsValidCommTrajectory hNc hMin hMax rhoMax X z ∧
      (∀ k n,
        let l₀ := horizDistSq (Xj n) (u k)
        let γ := (p.alphaRatio - 1) * p.los.alpha / 2
        0 ≤ f k n ∧ 0 < w k n ∧ 0 ≤ lLo k n ∧ 0 ≤ lUp k n ∧ 0 ≤ theta k n ∧
        p.betaRatio < (z ^ 2 + lLo k n) ^ γ ∧
        lUp k n ≥ phiL (u k) (X n) ∧
        lLo k n ≤ phiLTaylor (u k) (Xj n) (X n) ∧
        w k n ≥ phiW z γ p.betaRatio (lLo k n) ∧
        theta k n ≤ phiThetaTaylor z l₀ (lUp k n) ∧
        f k n ≥ phiF (c k).a (c k).b (theta k n)) ∧
      (∀ k : Fin K,
        (∑ n : Fin Nc, Q k n *
          let l₀ := horizDistSq (Xj n) (u k)
          let θ₀ := elevationAngle z ‖Xj n - u k‖
          let f₀ := phiF (c k).a (c k).b θ₀
          let w₀ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
          auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ (f k n) (w k n) (lUp k n)) /
            (Nc : ℝ) ≥ muHp) :=
  Iff.rfl

/-- **Step `(a)` of Section V-E (tightness at `X = Xj`)**: the current trajectory `Xj` with its
exact auxiliary variables is feasible for `IsFeasibleRepairedTrjOpt` and achieves objective value
`minUserThroughputUp hK p c P noiseVar u Q Xj z`. -/
theorem repairedTrjOpt_tight_at_current {K Nc : ℕ} (hK : 0 < K) (hNc : 0 < Nc)
    (p : ChannelModelParams) (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (hTraj : IsValidCommTrajectory hNc hMin hMax rhoMax Xj z) (hz : 0 < z)
    (hR₀ : ∀ k n, 0 < ‖Xj n - u k‖)
    (hDom : ∀ k n, p.betaRatio <
      (z ^ 2 + horizDistSq (Xj n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)) :
    let γ := (p.alphaRatio - 1) * p.los.alpha / 2
    let l₀ : Fin K → Fin Nc → ℝ := fun k n ↦ horizDistSq (Xj n) (u k)
    let θ₀ : Fin K → Fin Nc → ℝ := fun k n ↦ elevationAngle z ‖Xj n - u k‖
    let f₀ : Fin K → Fin Nc → ℝ := fun k n ↦ phiF (c k).a (c k).b (θ₀ k n)
    let w₀ : Fin K → Fin Nc → ℝ := fun k n ↦ phiW z γ p.betaRatio (l₀ k n)
    IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Q Xj z Xj
      f₀ w₀ l₀ l₀ θ₀ (minUserThroughputUp hK p c P noiseVar u Q Xj z) := by
  intro γ l₀ θ₀ f₀ w₀
  refine ⟨hTraj, ?_, ?_⟩
  · intro k n
    dsimp only [f₀, w₀, l₀, θ₀, γ]
    have hl_nn : 0 ≤ horizDistSq (Xj n) (u k) := horizDistSq_nonneg _ _
    have hw_pos : 0 < phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio
        (horizDistSq (Xj n) (u k)) := by
      rw [phiW_def]; exact inv_pos.mpr (sub_pos.mpr (hDom k n))
    have hth_nn : 0 ≤ elevationAngle z ‖Xj n - u k‖ := elevationAngle_nonneg hz.le (norm_nonneg _)
    refine ⟨by rw [phiF_def]; positivity, hw_pos, hl_nn, hl_nn, hth_nn, hDom k n, ?_, ?_, le_rfl,
      ?_, le_rfl⟩
    · rw [phiL_def, horizDistSq_def]
    · rw [phiLTaylor_def, phiL_def, horizDistSq_def]; simp
    · rw [phiThetaTaylor_def, elevationAngle_of_ne_zero z (hR₀ k n).ne', phiTheta_def,
        horizDistSq_def, Real.sqrt_sq (norm_nonneg _)]
      simp
  · intro k
    have hle := (minUserThroughputUp_le_iff hK p c P noiseVar u Q Xj z
      (minUserThroughputUp hK p c P noiseVar u Q Xj z)).mp le_rfl k
    have heq : (∑ n : Fin Nc, Q k n *
        (let l₁ := horizDistSq (Xj n) (u k)
         let θ₁ := elevationAngle z ‖Xj n - u k‖
         let f₁ := phiF (c k).a (c k).b θ₁
         let w₁ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₁
         auxThroughputTaylor p P noiseVar z f₁ w₁ l₁ (f₀ k n) (w₀ k n) (l₀ k n))) / (Nc : ℝ) =
        avgUserThroughputUp (Q k)
          (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (Xj n) z) := by
      rw [avgUserThroughputUp_def]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
      dsimp only [f₀, w₀, l₀, θ₀, γ]
      rw [auxThroughputTaylor_def]
      have haux := auxThroughput_eq_nodeSlotThroughputUp p (c k) (P := P) (noiseVar := noiseVar)
        hz (u k) (Xj n)
      dsimp only at haux; linarith
    rw [heq]; exact hle

/-- **Step `(c)` of Section V-E (global lower bound property)**: for any local trajectory `Xj`
with non-zero horizontal node distances (`0 < ‖Xj n - u k‖`), every feasible solution of
`IsFeasibleRepairedTrjOpt` satisfies `muHp ≤ minUserThroughputUp hK p c P noiseVar u Q X z` for
ALL trajectories `X` (including overhead points `X n = u k`). -/
theorem repairedTrjOpt_le_minUserThroughputUp {K Nc : ℕ} (hK : 0 < K) (hNc : 0 < Nc)
    (p : ChannelModelParams) (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (hQ : IsValidRelaxedSchedule Q) (hP : 0 < P) (hnoise : 0 < noiseVar) (hz : 0 < z)
    (hR₀ : ∀ k n, 0 < ‖Xj n - u k‖)
    (hDom₀ : ∀ k n, p.betaRatio <
      (z ^ 2 + horizDistSq (Xj n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2))
    {X : Fin Nc → EuclideanSpace ℝ (Fin 2)} {f w lUp lLo theta : Fin K → Fin Nc → ℝ}
    {muHp : ℝ}
    (hDomX : ∀ k n, p.betaRatio <
      (z ^ 2 + horizDistSq (X n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2))
    (hFeas : IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Q Xj z X
      f w lUp lLo theta muHp) :
    muHp ≤ minUserThroughputUp hK p c P noiseVar u Q X z := by
  rcases hFeas with ⟨_, hAux, hCap⟩
  rw [minUserThroughputUp_le_iff]
  intro k
  refine (hCap k).trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_)
    (Nat.cast_nonneg Nc))
  refine mul_le_mul_of_nonneg_left ?_ (hQ.1 k n).1
  let l₀ := horizDistSq (Xj n) (u k)
  let θ₀ := elevationAngle z ‖Xj n - u k‖
  let f₀ := phiF (c k).a (c k).b θ₀
  let γ := (p.alphaRatio - 1) * p.los.alpha / 2
  let w₀ := phiW z γ p.betaRatio l₀
  let lEx := horizDistSq (X n) (u k)
  let θEx := elevationAngle z ‖X n - u k‖
  let fEx := phiF (c k).a (c k).b θEx
  let wEx := phiW z γ p.betaRatio lEx
  obtain ⟨hf_nn, hw_pos, hlLo_nn, hlUp_nn, _, hDomLo, hlUp_ge, hlLo_le, hw_ge, hth_le, hf_ge⟩ :=
    hAux k n
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr p.one_le_alphaRatio)
      p.los.alpha_pos.le) (by norm_num)
  have hl₀_pos : 0 < l₀ := by dsimp [l₀]; rw [horizDistSq_def]; exact sq_pos_of_pos (hR₀ k n)
  have hlEx_nn : 0 ≤ lEx := horizDistSq_nonneg _ _
  have hf₀_nn : 0 ≤ f₀ := by dsimp [f₀]; rw [phiF_def]; positivity
  have hw₀_pos : 0 < w₀ := by dsimp [w₀]; rw [phiW_def]; exact inv_pos.mpr (sub_pos.mpr (hDom₀ k n))
  have hwEx_pos : 0 < wEx := by
    dsimp [wEx]; rw [phiW_def]; exact inv_pos.mpr (sub_pos.mpr (hDomX k n))
  have hfEx_nn : 0 ≤ fEx := by dsimp [fEx]; rw [phiF_def]; positivity
  have hStep1 : auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ (f k n) (w k n) (lUp k n) ≤
      auxThroughput p P noiseVar z (f k n) (w k n) (lUp k n) := by
    rw [auxThroughputTaylor_def]
    exact auxThroughput_taylor_lower_bound p hP hnoise hz hf₀_nn hw₀_pos hl₀_pos.le
      hf_nn hw_pos hlUp_nn
  have hlLo_le_lEx : lLo k n ≤ lEx :=
    hlLo_le.trans (phiL_taylor_lower_bound (u k) (Xj n) (X n))
  have hlUp_ge_lEx : lEx ≤ lUp k n := by
    simpa only [lEx, phiL_def, horizDistSq_def] using hlUp_ge
  have hAntiW_fn : AntitoneOn (phiW z γ p.betaRatio)
      {l : ℝ | 0 ≤ l ∧ p.betaRatio < (z ^ 2 + l) ^ γ} := by
    rcases eq_or_lt_of_le hγ_nn with h0 | hgpos
    · intro l₁ _ l₂ _ _; simp [phiW_def, ← h0]
    · exact (strictAntiOn_phiW hz hgpos).antitoneOn
  have hw_ge_wEx : wEx ≤ w k n :=
    (hAntiW_fn ⟨hlLo_nn, hDomLo⟩ ⟨hlEx_nn, hDomX k n⟩ hlLo_le_lEx).trans hw_ge
  have hth_le_thEx : theta k n ≤ θEx := by
    have hd_neg : deriv (phiTheta z) l₀ ≤ 0 := by
      rw [(hasDerivAt_phiTheta z hl₀_pos).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (by positivity)
    have h1 : phiThetaTaylor z l₀ (lUp k n) ≤ phiThetaTaylor z l₀ lEx := by
      rw [phiThetaTaylor_def, phiThetaTaylor_def]; nlinarith
    rcases eq_or_lt_of_le hlEx_nn with hlEx_0 | hlEx_pos
    · have hr0 : ‖X n - u k‖ = 0 :=
        sq_eq_zero_iff.mp (by simpa [lEx, horizDistSq_def] using hlEx_0.symm)
      have hthEx_pi : θEx = Real.pi / 2 := by dsimp [θEx]; rw [hr0, elevationAngle_zero]
      have h_at_0 : phiThetaTaylor z l₀ 0 ≤ Real.pi / 2 := by
        rw [phiThetaTaylor_def, (hasDerivAt_phiTheta z hl₀_pos).deriv, phiTheta_def]
        have hs_pos : 0 < Real.sqrt l₀ := Real.sqrt_pos.mpr hl₀_pos
        let t := z / Real.sqrt l₀
        have ht : 0 < t := div_pos hz hs_pos
        have hid : Real.arctan (z / Real.sqrt l₀) +
            -z / (2 * Real.sqrt l₀ * (z ^ 2 + l₀)) * (0 - l₀) ≤
            Real.arctan t + t / (1 + t ^ 2) := by
          have heq : -z / (2 * Real.sqrt l₀ * (z ^ 2 + l₀)) * (0 - l₀) =
              (1 / 2) * (t / (1 + t ^ 2)) := by
            dsimp [t]; rw [div_pow, Real.sq_sqrt hl₀_pos.le]
            field_simp [hs_pos.ne', (by positivity : z ^ 2 + l₀ ≠ 0)]; ring
          have ht_nn : 0 ≤ t / (1 + t ^ 2) := by positivity
          dsimp [t] at heq ⊢; linarith
        exact hid.trans (arctan_add_div_le_pi_div_two ht)
      rw [hthEx_pi]; rw [← hlEx_0] at h1; linarith
    · have hr_ne : ‖X n - u k‖ ≠ 0 := by
        intro hr0; dsimp [lEx] at hlEx_pos; rw [horizDistSq_def, hr0] at hlEx_pos; simp at hlEx_pos
      have hth_eq : θEx = phiTheta z lEx := by
        dsimp [θEx, lEx]; rw [elevationAngle_of_ne_zero z hr_ne, phiTheta_def, horizDistSq_def,
          Real.sqrt_sq (norm_nonneg _)]
      rw [hth_eq]
      have htlb := taylor_lower_bound_real (convexOn_phiTheta hz)
        (Set.mem_Ioi.mpr hl₀_pos) (hasDerivAt_phiTheta z hl₀_pos)
        (Set.mem_Ioi.mpr hlEx_pos)
      change theta k n ≤ phiThetaTaylor z l₀ (lUp k n) at hth_le
      simp only [phiThetaTaylor_def, (hasDerivAt_phiTheta z hl₀_pos).deriv] at hth_le h1
      exact hth_le.trans (h1.trans htlb)
  have hf_ge_fEx : fEx ≤ f k n :=
    ((strictAnti_phiF (c k).a_pos (c k).b).antitone hth_le_thEx).trans hf_ge
  obtain ⟨hAntiF, hAntiW, hAntiL⟩ := strictAntiOn_auxThroughput p hP hnoise hz
  have hc1 : auxThroughput p P noiseVar z (f k n) (w k n) (lUp k n) ≤
      auxThroughput p P noiseVar z fEx (w k n) (lUp k n) :=
    (hAntiF hw_pos hlUp_nn).antitoneOn hfEx_nn hf_nn hf_ge_fEx
  have hc2 : auxThroughput p P noiseVar z fEx (w k n) (lUp k n) ≤
      auxThroughput p P noiseVar z fEx wEx (lUp k n) :=
    (hAntiW hfEx_nn hlUp_nn).antitoneOn hwEx_pos hw_pos hw_ge_wEx
  have hc3 : auxThroughput p P noiseVar z fEx wEx (lUp k n) ≤
      auxThroughput p P noiseVar z fEx wEx lEx :=
    (hAntiL hfEx_nn hwEx_pos).antitoneOn hlEx_nn hlUp_nn hlUp_ge_lEx
  have hAuxEq := auxThroughput_eq_nodeSlotThroughputUp p (c k) (P := P) (noiseVar := noiseVar)
    hz (u k) (X n)
  dsimp only at hAuxEq
  exact hStep1.trans (hc1.trans (hc2.trans (hc3.trans_eq hAuxEq)))

/-- **Repaired convex altitude SCP subproblem (Section V-C / V-E)**:
given local altitude `zj > 0` and fixed `(Q, X)` with `0 < ‖X n - u k‖`, enforces:
- `hUp ≥ phiH z = z²`,
- `0 ≤ hLo ≤ phiHTaylor zj z`,
- `m k n ≥ phiM a_k b_k r_k[n] z`,
- `B < (hLo + r_k[n]²)^γ` and `o k n ≥ phiO r_k[n] γ B hLo` (convex epigraph of `phiO`),
- `(1/N_c) ∑_n Q_{k,n} auxThroughputTaylor(m, o, hUp) ≥ μ_alt`. -/
def IsFeasibleRepairedAltOpt {K Nc : ℕ} (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (m o : Fin K → Fin Nc → ℝ) (hUp hLo z muAlt : ℝ) : Prop :=
  hMin ≤ z ∧ z ≤ hMax ∧ 0 ≤ hLo ∧ 0 ≤ hUp ∧
  hUp ≥ phiH z ∧
  hLo ≤ phiHTaylor zj z ∧
  (∀ k n,
    let r := ‖X n - u k‖
    let γ := (p.alphaRatio - 1) * p.los.alpha / 2
    0 < m k n ∧ 0 < o k n ∧
    p.betaRatio < (hLo + r ^ 2) ^ γ ∧
    m k n ≥ phiM (c k).a (c k).b r z ∧
    o k n ≥ phiO r γ p.betaRatio hLo) ∧
  (∀ k : Fin K,
    (∑ n : Fin Nc, Q k n *
      let r := ‖X n - u k‖
      let h₀ := phiH zj
      let m₀ := phiM (c k).a (c k).b r zj
      let o₀ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀
      auxThroughputTaylor p P noiseVar r m₀ o₀ h₀ (m k n) (o k n) hUp) / (Nc : ℝ) ≥ muAlt)

/-- Unfolding lemma for `IsFeasibleRepairedAltOpt`. -/
@[simp] theorem isFeasibleRepairedAltOpt_def {K Nc : ℕ} (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (m o : Fin K → Fin Nc → ℝ) (hUp hLo z muAlt : ℝ) :
    IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Q X zj m o hUp hLo z muAlt ↔
      hMin ≤ z ∧ z ≤ hMax ∧ 0 ≤ hLo ∧ 0 ≤ hUp ∧
      hUp ≥ phiH z ∧ hLo ≤ phiHTaylor zj z ∧
      (∀ k n,
        let r := ‖X n - u k‖
        let γ := (p.alphaRatio - 1) * p.los.alpha / 2
        0 < m k n ∧ 0 < o k n ∧
        p.betaRatio < (hLo + r ^ 2) ^ γ ∧
        m k n ≥ phiM (c k).a (c k).b r z ∧
        o k n ≥ phiO r γ p.betaRatio hLo) ∧
      (∀ k : Fin K,
        (∑ n : Fin Nc, Q k n *
          let r := ‖X n - u k‖
          let h₀ := phiH zj
          let m₀ := phiM (c k).a (c k).b r zj
          let o₀ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀
          auxThroughputTaylor p P noiseVar r m₀ o₀ h₀ (m k n) (o k n) hUp) / (Nc : ℝ) ≥ muAlt) :=
  Iff.rfl

/-- **Step `(d)` of Section V-E (tightness at `z = zj`)**: the current altitude `zj` with its
exact auxiliary variables is feasible for `IsFeasibleRepairedAltOpt` and achieves objective value
`minUserThroughputUp hK p c P noiseVar u Q X zj`. -/
theorem repairedAltOpt_tight_at_current {K Nc : ℕ} (hK : 0 < K)
    (p : ChannelModelParams) (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (hzMin : hMin ≤ zj) (hzMax : zj ≤ hMax) (hzj : 0 < zj)
    (hR : ∀ k n, 0 < ‖X n - u k‖)
    (hDom : ∀ k n, p.betaRatio <
      (phiH zj + ‖X n - u k‖ ^ 2) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)) :
    let γ := (p.alphaRatio - 1) * p.los.alpha / 2
    let h₀ := phiH zj
    let m₀ : Fin K → Fin Nc → ℝ := fun k n ↦ phiM (c k).a (c k).b ‖X n - u k‖ zj
    let o₀ : Fin K → Fin Nc → ℝ := fun k n ↦ phiO ‖X n - u k‖ γ p.betaRatio h₀
    IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Q X zj m₀ o₀ h₀ h₀ zj
      (minUserThroughputUp hK p c P noiseVar u Q X zj) := by
  intro γ h₀ m₀ o₀
  have hh₀_nn : 0 ≤ h₀ := by dsimp [h₀]; rw [phiH_def]; exact sq_nonneg zj
  refine ⟨hzMin, hzMax, hh₀_nn, hh₀_nn, le_rfl, ?_, ?_, ?_⟩
  · rw [phiHTaylor_def]; dsimp [h₀]; simp
  · intro k n
    dsimp only [m₀, o₀, h₀, γ]
    have hm_pos : 0 < phiM (c k).a (c k).b ‖X n - u k‖ zj := by rw [phiM_def]; positivity
    have ho_pos : 0 < phiO ‖X n - u k‖ ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio
        (phiH zj) := by rw [phiO_def]; exact inv_pos.mpr (sub_pos.mpr (hDom k n))
    exact ⟨hm_pos, ho_pos, hDom k n, le_rfl, le_rfl⟩
  · intro k
    have hle := (minUserThroughputUp_le_iff hK p c P noiseVar u Q X zj
      (minUserThroughputUp hK p c P noiseVar u Q X zj)).mp le_rfl k
    have heq : (∑ n : Fin Nc, Q k n *
        (let r := ‖X n - u k‖
         let h₁ := phiH zj
         let m₁ := phiM (c k).a (c k).b r zj
         let o₁ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₁
         auxThroughputTaylor p P noiseVar r m₁ o₁ h₁ (m₀ k n) (o₀ k n) h₀)) / (Nc : ℝ) =
        avgUserThroughputUp (Q k)
          (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) zj) := by
      rw [avgUserThroughputUp_def]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
      dsimp only [m₀, o₀, h₀, γ]
      rw [auxThroughputTaylor_def]
      have haux := auxThroughput_eq_nodeSlotThroughputUp p (c k) (P := P) (noiseVar := noiseVar)
        hzj (u k) (X n)
      dsimp only at haux
      have hm_eq : phiM (c k).a (c k).b ‖X n - u k‖ zj =
          phiF (c k).a (c k).b (elevationAngle zj ‖X n - u k‖) := by
        rw [phiM_def, phiF_def, elevationAngle_of_ne_zero zj (hR k n).ne']
      have ho_eq : phiO ‖X n - u k‖ ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (phiH zj) =
          phiW zj ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (horizDistSq (X n) (u k)) := by
        rw [phiO_def, phiW_def, phiH_def, horizDistSq_def]
      have hsame : auxThroughput p P noiseVar ‖X n - u k‖
          (phiM (c k).a (c k).b ‖X n - u k‖ zj)
          (phiO ‖X n - u k‖ ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (phiH zj))
          (phiH zj) =
          auxThroughput p P noiseVar zj
            (phiF (c k).a (c k).b (elevationAngle zj ‖X n - u k‖))
            (phiW zj ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (horizDistSq (X n) (u k)))
            (horizDistSq (X n) (u k)) := by
        rw [hm_eq, ho_eq, auxThroughput_def, auxThroughput_def, phiH_def, horizDistSq_def,
          add_comm (‖X n - u k‖ ^ 2)]
      linarith
    rw [heq]; exact hle

/-- **Step `(f)` of Section V-E (global lower bound property)**: every feasible solution of
`IsFeasibleRepairedAltOpt` satisfies `muAlt ≤ minUserThroughputUp hK p c P noiseVar u Q X z`. -/
theorem repairedAltOpt_le_minUserThroughputUp {K Nc : ℕ} (hK : 0 < K)
    (p : ChannelModelParams) (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (hQ : IsValidRelaxedSchedule Q) (hP : 0 < P) (hnoise : 0 < noiseVar)
    (hR : ∀ k n, 0 < ‖X n - u k‖)
    (hDom₀ : ∀ k n, p.betaRatio <
      (phiH zj + ‖X n - u k‖ ^ 2) ^ ((p.alphaRatio - 1) * p.los.alpha / 2))
    {m o : Fin K → Fin Nc → ℝ} {hUp hLo z muAlt : ℝ} (hz : 0 < z)
    (hDomZ : ∀ k n, p.betaRatio <
      (phiH z + ‖X n - u k‖ ^ 2) ^ ((p.alphaRatio - 1) * p.los.alpha / 2))
    (hFeas : IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Q X zj m o hUp hLo z muAlt) :
    muAlt ≤ minUserThroughputUp hK p c P noiseVar u Q X z := by
  rcases hFeas with ⟨_, _, hhLo_nn, hhUp_nn, hhUp_ge, hhLo_le, hmo, hCap⟩
  rw [minUserThroughputUp_le_iff]
  intro k
  refine (hCap k).trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_)
    (Nat.cast_nonneg Nc))
  refine mul_le_mul_of_nonneg_left ?_ (hQ.1 k n).1
  let r := ‖X n - u k‖
  let h₀ := phiH zj
  let γ := (p.alphaRatio - 1) * p.los.alpha / 2
  let m₀ := phiM (c k).a (c k).b r zj
  let o₀ := phiO r γ p.betaRatio h₀
  let hEx := phiH z
  let mEx := phiM (c k).a (c k).b r z
  let oEx := phiO r γ p.betaRatio hEx
  obtain ⟨hm_pos, ho_pos, hDomLo, hm_ge, ho_ge⟩ := hmo k n
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr p.one_le_alphaRatio)
      p.los.alpha_pos.le) (by norm_num)
  have hh₀_nn : 0 ≤ h₀ := by dsimp [h₀]; rw [phiH_def]; exact sq_nonneg zj
  have hhEx_nn : 0 ≤ hEx := by dsimp [hEx]; rw [phiH_def]; exact sq_nonneg z
  have hm₀_nn : 0 ≤ m₀ := by dsimp [m₀]; rw [phiM_def]; positivity
  have ho₀_pos : 0 < o₀ := by dsimp [o₀]; rw [phiO_def]; exact inv_pos.mpr (sub_pos.mpr (hDom₀ k n))
  have hmEx_nn : 0 ≤ mEx := by dsimp [mEx]; rw [phiM_def]; positivity
  have hoEx_pos : 0 < oEx := by
    dsimp [oEx]; rw [phiO_def]; exact inv_pos.mpr (sub_pos.mpr (hDomZ k n))
  have hStep1 : auxThroughputTaylor p P noiseVar r m₀ o₀ h₀ (m k n) (o k n) hUp ≤
      auxThroughput p P noiseVar r (m k n) (o k n) hUp := by
    rw [auxThroughputTaylor_def]
    exact auxThroughput_taylor_lower_bound p hP hnoise (hR k n) hm₀_nn ho₀_pos hh₀_nn
      hm_pos.le ho_pos hhUp_nn
  have hhLo_le_hEx : hLo ≤ hEx := by
    have ht := taylor_lower_bound_real convexOn_phiH (Set.mem_univ zj) (hasDerivAt_phiH zj)
      (Set.mem_univ z)
    have hdH : deriv phiH zj = 2 * zj := (hasDerivAt_phiH zj).deriv
    rw [phiHTaylor_def, hdH] at hhLo_le; exact hhLo_le.trans ht
  have hAntiO_fn : AntitoneOn (phiO r γ p.betaRatio)
      {h : ℝ | 0 ≤ h ∧ p.betaRatio < (h + r ^ 2) ^ γ} := by
    rcases eq_or_lt_of_le hγ_nn with h0 | hgpos
    · intro h₁ _ h₂ _ _; simp [phiO_def, ← h0]
    · exact (strictAntiOn_phiO (hR k n).ne' hgpos).antitoneOn
  have ho_ge_oEx : oEx ≤ o k n :=
    (hAntiO_fn ⟨hhLo_nn, hDomLo⟩ ⟨hhEx_nn, hDomZ k n⟩ hhLo_le_hEx).trans ho_ge
  have hm_ge_mEx : mEx ≤ m k n := hm_ge
  have hhUp_ge_hEx : hEx ≤ hUp := hhUp_ge
  obtain ⟨hAntiM, hAntiO, hAntiH⟩ := strictAntiOn_auxThroughput p hP hnoise (hR k n)
  have hc1 : auxThroughput p P noiseVar r (m k n) (o k n) hUp ≤
      auxThroughput p P noiseVar r mEx (o k n) hUp :=
    (hAntiM ho_pos hhUp_nn).antitoneOn hmEx_nn hm_pos.le hm_ge_mEx
  have hc2 : auxThroughput p P noiseVar r mEx (o k n) hUp ≤
      auxThroughput p P noiseVar r mEx oEx hUp :=
    (hAntiO hmEx_nn hhUp_nn).antitoneOn hoEx_pos ho_pos ho_ge_oEx
  have hc3 : auxThroughput p P noiseVar r mEx oEx hUp ≤
      auxThroughput p P noiseVar r mEx oEx hEx :=
    (hAntiH hmEx_nn hoEx_pos).antitoneOn hhEx_nn hhUp_nn hhUp_ge_hEx
  have hSameZ : auxThroughput p P noiseVar r mEx oEx hEx =
      nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z := by
    have haux := auxThroughput_eq_nodeSlotThroughputUp p (c k) (P := P) (noiseVar := noiseVar)
      hz (u k) (X n)
    dsimp only at haux
    have hm_eq : mEx = phiF (c k).a (c k).b (elevationAngle z ‖X n - u k‖) := by
      dsimp [mEx, r]; rw [phiM_def, phiF_def, elevationAngle_of_ne_zero z (hR k n).ne']
    have ho_eq : oEx = phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio
        (horizDistSq (X n) (u k)) := by
      dsimp [oEx, hEx, r]; rw [phiO_def, phiW_def, phiH_def, horizDistSq_def]
    rw [hm_eq, ho_eq]
    dsimp only [hEx, r]
    rw [auxThroughput_def, phiH_def, horizDistSq_def, add_comm (‖X n - u k‖ ^ 2)]
    rw [auxThroughput_def, horizDistSq_def] at haux
    exact haux
  exact hStep1.trans (hc1.trans (hc2.trans (hc3.trans_eq hSameZ)))

private lemma auxThroughputTaylor_convex_comb (p : ChannelModelParams)
    (P noiseVar z f₀ w₀ l₀ f₁ w₁ l₁ f₂ w₂ l₂ a b : ℝ) (hab : a + b = 1) :
    auxThroughputTaylor p P noiseVar z f₀ w₀ l₀
        (a * f₁ + b * f₂) (a * w₁ + b * w₂) (a * l₁ + b * l₂) =
      a * auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ f₁ w₁ l₁ +
        b * auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ f₂ w₂ l₂ := by
  simp only [auxThroughputTaylor_def]
  set c0 := auxThroughput p P noiseVar z f₀ w₀ l₀
  set df := deriv (fun f' ↦ auxThroughput p P noiseVar z f' w₀ l₀) f₀
  set dw := deriv (fun w' ↦ auxThroughput p P noiseVar z f₀ w' l₀) w₀
  set dl := deriv (fun l' ↦ auxThroughput p P noiseVar z f₀ w₀ l') l₀
  linear_combination (df * f₀ + dw * w₀ + dl * l₀ - c0) * hab

/-- **Convexity of the repaired horizontal trajectory SCP subproblem (Section V-B / V-E)**:
any convex combination of two feasible solutions to `IsFeasibleRepairedTrjOpt` is feasible whenever
`0 < z`. -/
theorem isFeasibleRepairedTrjOpt_convex_comb {K Nc : ℕ} (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) {z : ℝ} (hz : 0 < z)
    {X₁ X₂ : Fin Nc → EuclideanSpace ℝ (Fin 2)}
    {f₁ w₁ lUp₁ lLo₁ theta₁ f₂ w₂ lUp₂ lLo₂ theta₂ : Fin K → Fin Nc → ℝ} {mu₁ mu₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Q Xj z X₁
      f₁ w₁ lUp₁ lLo₁ theta₁ mu₁)
    (h2 : IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Q Xj z X₂
      f₂ w₂ lUp₂ lLo₂ theta₂ mu₂) :
    IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Q Xj z
      (fun n ↦ a • X₁ n + b • X₂ n)
      (fun k n ↦ a * f₁ k n + b * f₂ k n)
      (fun k n ↦ a * w₁ k n + b * w₂ k n)
      (fun k n ↦ a * lUp₁ k n + b * lUp₂ k n)
      (fun k n ↦ a * lLo₁ k n + b * lLo₂ k n)
      (fun k n ↦ a * theta₁ k n + b * theta₂ k n)
      (a * mu₁ + b * mu₂) := by
  rcases h1 with ⟨hTrj1, hAux1, hCap1⟩
  rcases h2 with ⟨hTrj2, hAux2, hCap2⟩
  have hγ_nn : 0 ≤ (p.alphaRatio - 1) * p.los.alpha / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr p.one_le_alphaRatio) p.los.alpha_pos.le) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [isValidCommTrajectory_def] at hTrj1 hTrj2 ⊢
    refine ⟨hTrj1.1, hTrj1.2.1, ?_, fun n ↦ ?_⟩
    · rw [hTrj1.2.2.1, hTrj2.2.2.1]
    · have hsub : (a • X₁ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ +
            b • X₂ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩) -
          (a • X₁ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩ +
            b • X₂ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩) =
          a • (X₁ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
            X₁ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩) +
          b • (X₂ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
            X₂ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩) := by
        rw [smul_sub, smul_sub]; abel
      rw [hsub]
      calc ‖a • (X₁ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
              X₁ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩) +
            b • (X₂ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
              X₂ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩)‖
          ≤ ‖a • (X₁ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
              X₁ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩)‖ +
            ‖b • (X₂ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
              X₂ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩)‖ := norm_add_le _ _
        _ = a * ‖X₁ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
              X₁ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩‖ +
            b * ‖X₂ ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
              X₂ ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * rhoMax + b * rhoMax :=
            add_le_add (mul_le_mul_of_nonneg_left (hTrj1.2.2.2 n) ha)
              (mul_le_mul_of_nonneg_left (hTrj2.2.2.2 n) hb)
        _ = rhoMax := by rw [← add_mul, hab, one_mul]
  · intro k n
    obtain ⟨hf1, hw1, hlLo1, hlUp1, hth1, hDom1, hlUpGe1, hlLoLe1, hwGe1, hthLe1, hfGe1⟩ :=
      hAux1 k n
    obtain ⟨hf2, hw2, hlLo2, hlUp2, hth2, hDom2, hlUpGe2, hlLoLe2, hwGe2, hthLe2, hfGe2⟩ :=
      hAux2 k n
    have hw_pos : 0 < a * w₁ k n + b * w₂ k n := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp only [zero_add] at hab; rw [hab]; linarith
      · nlinarith
    have hDom_comb : p.betaRatio <
        (z ^ 2 + (a * lLo₁ k n + b * lLo₂ k n)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2) := by
      rcases le_total (lLo₁ k n) (lLo₂ k n) with hle | hle
      · exact hDom1.trans_le (Real.rpow_le_rpow (by positivity) (by nlinarith) hγ_nn)
      · exact hDom2.trans_le (Real.rpow_le_rpow (by positivity) (by nlinarith) hγ_nn)
    refine ⟨by nlinarith, hw_pos, by nlinarith, by nlinarith, by nlinarith, hDom_comb,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hc := (convexOn_phiL (u k)).2 (Set.mem_univ (X₁ n)) (Set.mem_univ (X₂ n)) ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hlUpGe1 ha)
        (mul_le_mul_of_nonneg_left hlUpGe2 hb))
    · rw [phiLTaylor_def] at hlLoLe1 hlLoLe2 ⊢
      have hlin : (a • X₁ n + b • X₂ n) - Xj n =
          a • (X₁ n - Xj n) + b • (X₂ n - Xj n) := by
        calc (a • X₁ n + b • X₂ n) - Xj n
            = (a • X₁ n + b • X₂ n) - (a + b) • Xj n := by rw [hab, one_smul]
          _ = a • (X₁ n - Xj n) + b • (X₂ n - Xj n) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hsum := add_le_add (mul_le_mul_of_nonneg_left hlLoLe1 ha)
        (mul_le_mul_of_nonneg_left hlLoLe2 hb)
      have heq : a * (phiL (u k) (Xj n) + 2 * inner ℝ (Xj n - u k) (X₁ n - Xj n)) +
          b * (phiL (u k) (Xj n) + 2 * inner ℝ (Xj n - u k) (X₂ n - Xj n)) =
          phiL (u k) (Xj n) + 2 * (a * inner ℝ (Xj n - u k) (X₁ n - Xj n) +
            b * inner ℝ (Xj n - u k) (X₂ n - Xj n)) := by
        linear_combination phiL (u k) (Xj n) * hab
      linarith
    · have hc := (convexOn_phiW hz hγ_nn p.betaRatio_pos.le).2
        (show lLo₁ k n ∈ {l : ℝ | 0 ≤ l ∧ p.betaRatio <
          (z ^ 2 + l) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)} from ⟨hlLo1, hDom1⟩)
        (show lLo₂ k n ∈ {l : ℝ | 0 ≤ l ∧ p.betaRatio <
          (z ^ 2 + l) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)} from ⟨hlLo2, hDom2⟩) ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hwGe1 ha)
        (mul_le_mul_of_nonneg_left hwGe2 hb))
    · rw [phiThetaTaylor_def] at hthLe1 hthLe2 ⊢
      have hsum := add_le_add (mul_le_mul_of_nonneg_left hthLe1 ha)
        (mul_le_mul_of_nonneg_left hthLe2 hb)
      set l₀ := horizDistSq (Xj n) (u k)
      set c₀ := phiTheta z l₀
      set d₀ := deriv (phiTheta z) l₀
      have heq : a * (c₀ + d₀ * (lUp₁ k n - l₀)) + b * (c₀ + d₀ * (lUp₂ k n - l₀)) =
          c₀ + d₀ * ((a * lUp₁ k n + b * lUp₂ k n) - l₀) := by
        linear_combination (c₀ - d₀ * l₀) * hab
      linarith
    · have hc := (convexOn_phiF (c k).a (c k).b).2
        (Set.mem_univ (theta₁ k n)) (Set.mem_univ (theta₂ k n)) ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hfGe1 ha)
        (mul_le_mul_of_nonneg_left hfGe2 hb))
  · intro k
    have hsum : (∑ n : Fin Nc, Q k n *
        (let l₀ := horizDistSq (Xj n) (u k)
         let θ₀ := elevationAngle z ‖Xj n - u k‖
         let f₀ := phiF (c k).a (c k).b θ₀
         let w₀ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
         auxThroughputTaylor p P noiseVar z f₀ w₀ l₀
           (a * f₁ k n + b * f₂ k n) (a * w₁ k n + b * w₂ k n)
           (a * lUp₁ k n + b * lUp₂ k n))) / (Nc : ℝ) =
        a * ((∑ n : Fin Nc, Q k n *
          (let l₀ := horizDistSq (Xj n) (u k)
           let θ₀ := elevationAngle z ‖Xj n - u k‖
           let f₀ := phiF (c k).a (c k).b θ₀
           let w₀ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
           auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ (f₁ k n) (w₁ k n) (lUp₁ k n))) / (Nc : ℝ)) +
        b * ((∑ n : Fin Nc, Q k n *
          (let l₀ := horizDistSq (Xj n) (u k)
           let θ₀ := elevationAngle z ‖Xj n - u k‖
           let f₀ := phiF (c k).a (c k).b θ₀
           let w₀ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
           auxThroughputTaylor p P noiseVar z f₀ w₀ l₀
             (f₂ k n) (w₂ k n) (lUp₂ k n))) / (Nc : ℝ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only
      rw [auxThroughputTaylor_convex_comb p P noiseVar z _ _ _ _ _ _ _ _ _ a b hab]
      ring
    rw [hsum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hCap1 k) ha)
      (mul_le_mul_of_nonneg_left (hCap2 k) hb)

/-- **Convexity of the repaired altitude SCP subproblem (Section V-C / V-E)**:
any convex combination of two feasible solutions to `IsFeasibleRepairedAltOpt` is feasible whenever
`0 ≤ hMin` and `0 < ‖X n - u k‖` for all `(k, n)`. -/
theorem isFeasibleRepairedAltOpt_convex_comb {K Nc : ℕ} (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (hhMin : 0 ≤ hMin) (hR : ∀ k n, 0 < ‖X n - u k‖)
    {m₁ o₁ m₂ o₂ : Fin K → Fin Nc → ℝ} {hUp₁ hLo₁ z₁ mu₁ hUp₂ hLo₂ z₂ mu₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Q X zj m₁ o₁ hUp₁ hLo₁ z₁ mu₁)
    (h2 : IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Q X zj m₂ o₂ hUp₂ hLo₂ z₂ mu₂) :
    IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Q X zj
      (fun k n ↦ a * m₁ k n + b * m₂ k n)
      (fun k n ↦ a * o₁ k n + b * o₂ k n)
      (a * hUp₁ + b * hUp₂) (a * hLo₁ + b * hLo₂) (a * z₁ + b * z₂) (a * mu₁ + b * mu₂) := by
  rcases h1 with ⟨hzMin1, hzMax1, hhLo1, hhUp1, hhUpGe1, hhLoLe1, hmo1, hCap1⟩
  rcases h2 with ⟨hzMin2, hzMax2, hhLo2, hhUp2, hhUpGe2, hhLoLe2, hmo2, hCap2⟩
  have hγ_nn : 0 ≤ (p.alphaRatio - 1) * p.los.alpha / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr p.one_le_alphaRatio) p.los.alpha_pos.le) (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · have hc := convexOn_phiH.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
    simp only [smul_eq_mul] at hc
    exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hhUpGe1 ha)
      (mul_le_mul_of_nonneg_left hhUpGe2 hb))
  · rw [phiHTaylor_def] at hhLoLe1 hhLoLe2 ⊢
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hhLoLe1 ha)
      (mul_le_mul_of_nonneg_left hhLoLe2 hb)
    have hcomb : a * (phiH zj + deriv phiH zj * (z₁ - zj)) +
        b * (phiH zj + deriv phiH zj * (z₂ - zj)) =
        phiH zj + deriv phiH zj * ((a * z₁ + b * z₂) - zj) := by
      linear_combination (phiH zj - deriv phiH zj * zj) * hab
    linarith
  · intro k n
    obtain ⟨hm1, ho1, hDom1, hmGe1, hoGe1⟩ := hmo1 k n
    obtain ⟨hm2, ho2, hDom2, hmGe2, hoGe2⟩ := hmo2 k n
    have hm_pos : 0 < a * m₁ k n + b * m₂ k n := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp only [zero_add] at hab; rw [hab]; linarith
      · nlinarith
    have ho_pos : 0 < a * o₁ k n + b * o₂ k n := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp only [zero_add] at hab; rw [hab]; linarith
      · nlinarith
    have hDom_comb : p.betaRatio <
        ((a * hLo₁ + b * hLo₂) + ‖X n - u k‖ ^ 2) ^ ((p.alphaRatio - 1) * p.los.alpha / 2) := by
      rcases le_total hLo₁ hLo₂ with hle | hle
      · exact hDom1.trans_le (Real.rpow_le_rpow (by positivity) (by nlinarith) hγ_nn)
      · exact hDom2.trans_le (Real.rpow_le_rpow (by positivity) (by nlinarith) hγ_nn)
    refine ⟨hm_pos, ho_pos, hDom_comb, ?_, ?_⟩
    · have hc := (convexOn_phiM (c k).a_pos.le (c k).b (hR k n)).2
        (Set.mem_Ici.mpr (hhMin.trans hzMin1)) (Set.mem_Ici.mpr (hhMin.trans hzMin2)) ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hmGe1 ha)
        (mul_le_mul_of_nonneg_left hmGe2 hb))
    · have hc := (convexOn_phiO (hR k n).ne' hγ_nn p.betaRatio_pos.le).2
        (show hLo₁ ∈ {h : ℝ | 0 ≤ h ∧ p.betaRatio <
          (h + ‖X n - u k‖ ^ 2) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)} from ⟨hhLo1, hDom1⟩)
        (show hLo₂ ∈ {h : ℝ | 0 ≤ h ∧ p.betaRatio <
          (h + ‖X n - u k‖ ^ 2) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)} from ⟨hhLo2, hDom2⟩)
        ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hoGe1 ha)
        (mul_le_mul_of_nonneg_left hoGe2 hb))
  · intro k
    have hsum : (∑ n : Fin Nc, Q k n *
        (let r := ‖X n - u k‖
         let h₀ := phiH zj
         let m₀ := phiM (c k).a (c k).b r zj
         let o₀ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀
         auxThroughputTaylor p P noiseVar r m₀ o₀ h₀
           (a * m₁ k n + b * m₂ k n) (a * o₁ k n + b * o₂ k n) (a * hUp₁ + b * hUp₂))) / (Nc : ℝ) =
        a * ((∑ n : Fin Nc, Q k n *
          (let r := ‖X n - u k‖
           let h₀ := phiH zj
           let m₀ := phiM (c k).a (c k).b r zj
           let o₀ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀
           auxThroughputTaylor p P noiseVar r m₀ o₀ h₀ (m₁ k n) (o₁ k n) hUp₁)) / (Nc : ℝ)) +
        b * ((∑ n : Fin Nc, Q k n *
          (let r := ‖X n - u k‖
           let h₀ := phiH zj
           let m₀ := phiM (c k).a (c k).b r zj
           let o₀ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀
           auxThroughputTaylor p P noiseVar r m₀ o₀ h₀ (m₂ k n) (o₂ k n) hUp₂)) / (Nc : ℝ)) := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only
      rw [auxThroughputTaylor_convex_comb p P noiseVar ‖X n - u k‖ _ _ _ _ _ _ _ _ _ a b hab]
      ring
    rw [hsum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hCap1 k) ha)
      (mul_le_mul_of_nonneg_left (hCap2 k) hb)

end Papers.arxiv_1806_05165
