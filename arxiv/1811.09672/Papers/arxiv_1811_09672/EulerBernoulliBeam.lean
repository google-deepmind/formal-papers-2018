module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Malzer, Hubert Rams, Markus
   Schöberl, "Energy-Based In-Domain Control of a Piezo-Actuated Euler-Bernoulli Beam",
   arXiv:1811.09672v1, https://arxiv.org/abs/1811.09672, DOI:
   https://doi.org/10.1016/j.ifacol.2019.08.025. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_1811_09672.PortHamiltonianSystem

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Piezo-Actuated Euler-Bernoulli Beam: Lagrangian, PDE, and Port-Hamiltonian Model

Formalizes Example 1 (`ex:Euler-Bernoulli_Beam_Piezo_actuated`, Eqs. (7)–(16), lines 348–509) of
Malzer, Rams, and Schöberl (`arXiv:1811.09672v1`): physical parameters, discontinuous and smooth
$\tanh$ actuator spatial characteristics $\Gamma(z^1)$, beam and piezoelectric energy densities,
second-order Lagrangian density and Euler-Lagrange PDE/boundary conditions, and the equivalent
infinite-dimensional port-Hamiltonian formulation with collocated output and electrical power
balance.

## Main declarations

- `Papers.arxiv_1811_09672.PiezoBeamParams`,
  `Papers.arxiv_1811_09672.PiezoBeamParams.IsAdmissible`,
  `Papers.arxiv_1811_09672.PiezoBeamParams.unitParams`: beam and MFC patch physical parameters.
- `Papers.arxiv_1811_09672.heaviside`, `Papers.arxiv_1811_09672.piezoSpatialStep`,
  `Papers.arxiv_1811_09672.piezoSpatialSmooth`: discontinuous Eq. (7) and smooth $\tanh$
  spatial actuator characteristics.
- `Papers.arxiv_1811_09672.beamMassDensity`, `Papers.arxiv_1811_09672.beamStiffness`,
  `Papers.arxiv_1811_09672.beamLagrangian`: beam/patch energy densities and Eqs. (8)–(10).
- `Papers.arxiv_1811_09672.eulerLagrange2ST_beamLagrangian_eq`,
  `Papers.arxiv_1811_09672.stBoundaryOp1_beam_eq_of_eventuallyEq_zero`,
  `Papers.arxiv_1811_09672.stBoundaryOp2_beam_eq_of_eventuallyEq_zero`: Eqs. (13)–(14).
- `Papers.arxiv_1811_09672.beamHamiltonian`, `Papers.arxiv_1811_09672.beamJ`,
  `Papers.arxiv_1811_09672.beamR`, `Papers.arxiv_1811_09672.beamInputGain`,
  `Papers.arxiv_1811_09672.beamG`, `Papers.arxiv_1811_09672.beamState`: Eq. (15) operators.
- `Papers.arxiv_1811_09672.isPdePhTrajectoryOn_beam_iff_pde`,
  `Papers.arxiv_1811_09672.pdePhOutput_beam`,
  `Papers.arxiv_1811_09672.hasZeroBoundaryExchangeAt_beam_clamped_free`,
  `Papers.arxiv_1811_09672.hasDerivAt_hamiltonianFunctional_beam`: PDE ↔ pH equivalence,
  collocated output, clamped-free boundary sufficiency, and Eq. (16) power balance.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1811_09672

private lemma iteratedDeriv_two_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffAt_iteratedDeriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} {f : ℝ → F} {z : ℝ} (hf : ContDiffAt ℝ (k + 2) f z) :
    ContDiffAt ℝ k (iteratedDeriv 2 f) z := by
  have hk1 : k + 1 + 1 ≤ k + 2 := by rw [add_assoc, one_add_one_eq_two]
  rw [iteratedDeriv_two_eq]
  exact (hf.derivWithin (m := k + 1) hk1).derivWithin (m := k) le_rfl

private lemma eventually_differentiableAt_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (k + 1) f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) f x := hf.of_le (le_add_of_nonneg_left bot_le)
  obtain ⟨u, hu, h'u⟩ := h1.contDiffOn (m := 1) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, hv_u, hv_open, hxv⟩
  filter_upwards [hv_open.mem_nhds hxv] with y hy
  exact ((h'u.mono hv_u).contDiffAt (hv_open.mem_nhds hy)).differentiableAt one_ne_zero

private lemma eventually_contDiffAt_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {z : ℝ} (hf : ContDiffAt ℝ 2 f z) : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 f w := by
  obtain ⟨u, hu, h'u⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, hv_u, hv_open, hzv⟩
  filter_upwards [hv_open.mem_nhds hzv] with w hw
  exact (h'u.mono hv_u).contDiffAt (hv_open.mem_nhds hw)

private lemma iteratedDeriv2_apply_of_contDiffAt {n : ℕ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (hq : ContDiffAt ℝ 2 q z) (α : Fin n) :
    iteratedDeriv 2 q z α = iteratedDeriv 2 (fun s ↦ q s α) z := by
  have h1 : ContDiffAt ℝ (1 + 1 : ℕ∞ω) q z := by
    simpa only [show (1 + 1 : ℕ∞ω) = 2 by norm_num] using hq
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ q w :=
    eventually_differentiableAt_of_contDiffAt (k := 1) h1
  have hd_eq : (fun w ↦ deriv q w α) =ᶠ[𝓝 z] fun w ↦ deriv (fun s ↦ q s α) w := by
    filter_upwards [hdiff] with w hw
    exact congrFun (deriv_pi fun i ↦ (differentiableAt_pi.mp hw) i) α
  have hd_q : DifferentiableAt ℝ (deriv q) z :=
    (hq.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq,
    congrFun (deriv_pi fun i ↦ (differentiableAt_pi.mp hd_q) i) α, hd_eq.deriv_eq]

private lemma deriv_fin1_const (f : ℝ → ℝ) :
    deriv (fun s (_ : Fin 1) ↦ f s) = fun s _ ↦ deriv f s := funext fun x ↦ by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hasDerivAt_pi.mpr fun _ ↦ hf.hasDerivAt).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun s (_ : Fin 1) ↦ f s) x := fun h ↦
      hf (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ)
        0).differentiableAt).comp x h)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf]
    rfl

private lemma iteratedDeriv2_fin1_eq (f : ℝ → ℝ) (z : ℝ) :
    iteratedDeriv 2 (fun ζ (_ : Fin 1) ↦ f ζ) z 0 = iteratedDeriv 2 f z := by
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq, deriv_fin1_const, deriv_fin1_const]

private lemma contDiffOn_uncurry_deriv_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {g : ℝ → ℝ → E} {I_t I_z : Set ℝ} (hI_t : IsOpen I_t)
    (hg : ContDiffOn ℝ (k + 1) (Function.uncurry g) (I_t ×ˢ I_z)) :
    ContDiffOn ℝ k (Function.uncurry fun t z ↦ deriv (fun τ ↦ g τ z) t) (I_t ×ˢ I_z) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp_contDiffOn (hg.fderiv_left hI_t)

private lemma hasDerivAt_uncurry_time {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) {t z : ℝ} (ht : t ∈ I_t)
    (hz : z ∈ I_z) :
    HasDerivAt (fun τ ↦ w τ z) (deriv (fun τ ↦ w τ z) t) t ∧
      HasDerivAt (fun τ ↦ deriv (fun s ↦ w s z) τ)
        (iteratedDeriv 2 (fun τ ↦ w τ z) t) t := by
  have hw_t : ContDiffAt ℝ 4 (fun τ ↦ w τ z) t :=
    (hw.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hz))).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd0 : HasDerivAt (fun τ ↦ w τ z) (deriv (fun τ ↦ w τ z) t) t :=
    (hw_t.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (fun τ ↦ deriv (fun s ↦ w s z) τ)
      (iteratedDeriv 2 (fun τ ↦ w τ z) t) t := by
    rw [iteratedDeriv_two_eq]
    exact ((hw_t.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  exact ⟨hd0, hd1⟩

/-! ### 1. Physical parameters (Example 1 and Example 2 values) -/

/-- Physical parameters of the piezo-actuated Euler-Bernoulli beam (Example 1, lines 366–458). -/
@[ext]
structure PiezoBeamParams where
  /-- Beam length `L`. -/
  L : ℝ
  /-- Young's modulus `E`. -/
  E : ℝ
  /-- Area moment of inertia `I`. -/
  I : ℝ
  /-- Beam mass density `ρ_b`. -/
  ρb : ℝ
  /-- Beam cross-sectional area `A_b`. -/
  Ab : ℝ
  /-- Piezoelectric patch mass density `ρ_p`. -/
  ρp : ℝ
  /-- Piezoelectric patch cross-sectional area `A_p`. -/
  Ap : ℝ
  /-- Piezoelectric patch stiffness parameter `Θ_p`. -/
  Θp : ℝ
  /-- Piezoelectric patch actuation coupling parameter `Δ_p`. -/
  Δp : ℝ
  /-- Patch attachment start coordinate `z_p^1`. -/
  zp : ℝ
  /-- Patch length `L_p`. -/
  Lp : ℝ
  /-- Smooth `tanh` transition scaling parameter `σ`. -/
  σ : ℝ

/-- Admissibility conditions on `PiezoBeamParams` (Example 1, lines 384, 458). -/
def PiezoBeamParams.IsAdmissible (P : PiezoBeamParams) : Prop :=
  0 < P.L ∧ 0 < P.E ∧ 0 < P.I ∧ 0 < P.ρb ∧ 0 < P.Ab ∧
    0 ≤ P.ρp ∧ 0 ≤ P.Ap ∧ 0 ≤ P.Θp ∧
    0 < P.zp ∧ 0 < P.Lp ∧ P.zp + P.Lp < P.L ∧ 0 < P.σ

@[simp] theorem PiezoBeamParams.isAdmissible_iff (P : PiezoBeamParams) :
    P.IsAdmissible ↔
      0 < P.L ∧ 0 < P.E ∧ 0 < P.I ∧ 0 < P.ρb ∧ 0 < P.Ab ∧
        0 ≤ P.ρp ∧ 0 ≤ P.Ap ∧ 0 ≤ P.Θp ∧
        0 < P.zp ∧ 0 < P.Lp ∧ P.zp + P.Lp < P.L ∧ 0 < P.σ := by rfl

/-- Unit simulation parameter choice from Example 2 (lines 710–712). -/
def PiezoBeamParams.unitParams : PiezoBeamParams :=
  { L := 1, E := 1, I := 1, ρb := 1, Ab := 1, ρp := 1, Ap := 1, Θp := 1, Δp := 1,
    zp := 0.2, Lp := 0.2, σ := 1 }

theorem PiezoBeamParams.unitParams_def :
    PiezoBeamParams.unitParams =
      { L := 1, E := 1, I := 1, ρb := 1, Ab := 1, ρp := 1, Ap := 1, Θp := 1, Δp := 1,
        zp := 0.2, Lp := 0.2, σ := 1 } := by rfl

theorem PiezoBeamParams.unitParams_isAdmissible : PiezoBeamParams.unitParams.IsAdmissible := by
  norm_num [PiezoBeamParams.unitParams_def]

/-! ### 2. Spatial actuator characteristic Γ(z¹) (Eq. (7) and smooth tanh approximation) -/

/-- Heaviside unit step function `h(s) = 1` for `s ≥ 0` and `0` for `s < 0`. -/
noncomputable def heaviside (s : ℝ) : ℝ := if 0 ≤ s then 1 else 0

theorem heaviside_def (s : ℝ) : heaviside s = if 0 ≤ s then 1 else 0 := by rfl

@[simp] theorem heaviside_of_nonneg {s : ℝ} (hs : 0 ≤ s) : heaviside s = 1 := by
  simp [heaviside_def, hs]

@[simp] theorem heaviside_of_neg {s : ℝ} (hs : s < 0) : heaviside s = 0 := by
  simp [heaviside_def, hs.not_ge]

/-- Discontinuous spatial actuator characteristic `Γ(z) = h(z - zp) - h(z - zp - Lp)`
(Eq. (7), line 380). -/
noncomputable def piezoSpatialStep (zp Lp z : ℝ) : ℝ :=
  heaviside (z - zp) - heaviside (z - zp - Lp)

theorem piezoSpatialStep_def (zp Lp z : ℝ) :
    piezoSpatialStep zp Lp z = heaviside (z - zp) - heaviside (z - zp - Lp) := by rfl

theorem piezoSpatialStep_eq_one_of_mem {zp Lp z : ℝ} (h1 : zp ≤ z) (h2 : z < zp + Lp) :
    piezoSpatialStep zp Lp z = 1 := by
  rw [piezoSpatialStep_def, heaviside_of_nonneg (by linarith), heaviside_of_neg (by linarith)]
  norm_num

theorem piezoSpatialStep_eq_zero_of_lt {zp Lp z : ℝ} (hLp : 0 ≤ Lp) (hz : z < zp) :
    piezoSpatialStep zp Lp z = 0 := by
  rw [piezoSpatialStep_def, heaviside_of_neg (by linarith), heaviside_of_neg (by linarith)]
  norm_num

theorem piezoSpatialStep_eq_zero_of_ge {zp Lp z : ℝ} (hLp : 0 ≤ Lp) (hz : zp + Lp ≤ z) :
    piezoSpatialStep zp Lp z = 0 := by
  rw [piezoSpatialStep_def, heaviside_of_nonneg (by linarith),
    heaviside_of_nonneg (by linarith)]
  norm_num

theorem piezoSpatialStep_eventuallyEq_zero_near_endpoints {zp Lp L : ℝ} (hzp : 0 < zp)
    (hLp : 0 < Lp) (hL : zp + Lp < L) :
    piezoSpatialStep zp Lp =ᶠ[𝓝 0] 0 ∧ piezoSpatialStep zp Lp =ᶠ[𝓝 L] 0 := by
  refine ⟨?_, ?_⟩
  · filter_upwards [Iio_mem_nhds hzp] with z hz
    exact piezoSpatialStep_eq_zero_of_lt hLp.le hz
  · filter_upwards [Ioi_mem_nhds hL] with z hz
    exact piezoSpatialStep_eq_zero_of_ge hLp.le hz.le

/-- Smooth hyperbolic-tangent spatial actuator characteristic
`Γ(z) = ½ tanh(σ(z - zp)) - ½ tanh(σ(z - zp - Lp))` (line 456). -/
noncomputable def piezoSpatialSmooth (zp Lp σ z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.tanh (σ * (z - zp)) - (1 / 2 : ℝ) * Real.tanh (σ * (z - zp - Lp))

theorem piezoSpatialSmooth_def (zp Lp σ z : ℝ) :
    piezoSpatialSmooth zp Lp σ z =
      (1 / 2 : ℝ) * Real.tanh (σ * (z - zp)) - (1 / 2 : ℝ) * Real.tanh (σ * (z - zp - Lp)) := by
  rfl

theorem contDiff_piezoSpatialSmooth_of {k : ℕ∞ω} (zp Lp σ : ℝ) :
    ContDiff ℝ k (piezoSpatialSmooth zp Lp σ) := by
  have h1 : ContDiff ℝ k (fun z : ℝ ↦ Real.tanh (σ * (z - zp))) :=
    Real.contDiff_tanh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h2 : ContDiff ℝ k (fun z : ℝ ↦ Real.tanh (σ * (z - zp - Lp))) :=
    Real.contDiff_tanh.comp
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const))
  simpa only [show piezoSpatialSmooth zp Lp σ =
      fun z ↦ (1 / 2 : ℝ) * Real.tanh (σ * (z - zp)) -
        (1 / 2 : ℝ) * Real.tanh (σ * (z - zp - Lp)) from funext (piezoSpatialSmooth_def zp Lp σ)]
    using (contDiff_const.mul h1).sub (contDiff_const.mul h2)

theorem contDiff_piezoSpatialSmooth (zp Lp σ : ℝ) :
    ContDiff ℝ ∞ (piezoSpatialSmooth zp Lp σ) :=
  contDiff_piezoSpatialSmooth_of zp Lp σ

theorem piezoSpatialSmooth_pos {zp Lp σ : ℝ} (hLp : 0 < Lp) (hσ : 0 < σ) (z : ℝ) :
    0 < piezoSpatialSmooth zp Lp σ z := by
  rw [piezoSpatialSmooth_def]
  have hlt : σ * (z - zp - Lp) < σ * (z - zp) := mul_lt_mul_of_pos_left (by linarith) hσ
  have ht : Real.tanh (σ * (z - zp - Lp)) < Real.tanh (σ * (z - zp)) :=
    Real.tanh_lt_tanh_iff.mpr hlt
  linarith

theorem piezoSpatialSmooth_lt_one (zp Lp σ z : ℝ) : piezoSpatialSmooth zp Lp σ z < 1 := by
  rw [piezoSpatialSmooth_def]
  have h1 := Real.tanh_lt_one (σ * (z - zp))
  have h2 := Real.neg_one_lt_tanh (σ * (z - zp - Lp))
  linarith

/-! ### 3. Energy densities and Lagrangian density (Eqs. (8)–(10)) -/

/-- Beam potential-energy density `V_b = ½ E I (w_{11})²` (line 366). -/
noncomputable def beamPotentialDensity (E I w11 : ℝ) : ℝ := (1 / 2 : ℝ) * (E * I) * w11 ^ 2

theorem beamPotentialDensity_def (E I w11 : ℝ) :
    beamPotentialDensity E I w11 = (1 / 2 : ℝ) * (E * I) * w11 ^ 2 := by rfl

/-- Beam kinetic-energy density `T_b = ½ ρ_b A_b (w_t)²` (line 372). -/
noncomputable def beamKineticDensity (ρb Ab wt : ℝ) : ℝ := (1 / 2 : ℝ) * (ρb * Ab) * wt ^ 2

theorem beamKineticDensity_def (ρb Ab wt : ℝ) :
    beamKineticDensity ρb Ab wt = (1 / 2 : ℝ) * (ρb * Ab) * wt ^ 2 := by rfl

/-- MFC patch kinetic-energy density `T_p = ρ_p A_p Γ(z) (w_t)²` (line 387). -/
def piezoKineticDensity (ρp Ap : ℝ) (Γ : ℝ → ℝ) (z wt : ℝ) : ℝ :=
  ρp * Ap * Γ z * wt ^ 2

theorem piezoKineticDensity_def (ρp Ap : ℝ) (Γ : ℝ → ℝ) (z wt : ℝ) :
    piezoKineticDensity ρp Ap Γ z wt = ρp * Ap * Γ z * wt ^ 2 := by rfl

/-- MFC patch potential-energy density `V_p = Γ(z) (Θ_p (w_{11})² + 2 Δ_p w_{11} u_{in})`
(line 402). -/
def piezoPotentialDensity (Θp Δp : ℝ) (Γ : ℝ → ℝ) (z w11 uin : ℝ) : ℝ :=
  Γ z * (Θp * w11 ^ 2 + 2 * Δp * w11 * uin)

theorem piezoPotentialDensity_def (Θp Δp : ℝ) (Γ : ℝ → ℝ) (z w11 uin : ℝ) :
    piezoPotentialDensity Θp Δp Γ z w11 uin =
      Γ z * (Θp * w11 ^ 2 + 2 * Δp * w11 * uin) := by rfl

/-- Effective spatially varying mass density `κ(z) = ρ_b A_b + 2 ρ_p A_p Γ(z)` (line 421). -/
def beamMassDensity (P : PiezoBeamParams) (Γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  P.ρb * P.Ab + 2 * P.ρp * P.Ap * Γ z

theorem beamMassDensity_def (P : PiezoBeamParams) (Γ : ℝ → ℝ) (z : ℝ) :
    beamMassDensity P Γ z = P.ρb * P.Ab + 2 * P.ρp * P.Ap * Γ z := by rfl

/-- Effective spatially varying bending stiffness `Θ(z) = E I + 2 Θ_p Γ(z)` (line 422). -/
def beamStiffness (P : PiezoBeamParams) (Γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  P.E * P.I + 2 * P.Θp * Γ z

theorem beamStiffness_def (P : PiezoBeamParams) (Γ : ℝ → ℝ) (z : ℝ) :
    beamStiffness P Γ z = P.E * P.I + 2 * P.Θp * Γ z := by rfl

/-- Total kinetic-energy density `T = ½ κ(z) (w_t)²` (Eq. (9), line 415). -/
noncomputable def beamTotalKineticDensity (κ : ℝ → ℝ) (z wt : ℝ) : ℝ := (1 / 2 : ℝ) * κ z * wt ^ 2

theorem beamTotalKineticDensity_def (κ : ℝ → ℝ) (z wt : ℝ) :
    beamTotalKineticDensity κ z wt = (1 / 2 : ℝ) * κ z * wt ^ 2 := by rfl

/-- Total potential-energy density `V = ½ Θ(z) (w_{11})² + 2 Γ(z) Δ_p w_{11} u_{in}`
(Eq. (10), line 419). -/
noncomputable def beamTotalPotentialDensity (Θ Γ : ℝ → ℝ) (Δp z w11 uin : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Θ z * w11 ^ 2 + 2 * Γ z * Δp * w11 * uin

theorem beamTotalPotentialDensity_def (Θ Γ : ℝ → ℝ) (Δp z w11 uin : ℝ) :
    beamTotalPotentialDensity Θ Γ Δp z w11 uin =
      (1 / 2 : ℝ) * Θ z * w11 ^ 2 + 2 * Γ z * Δp * w11 * uin := by rfl

/-- Second-order space-time Lagrangian density `L = T - V` (Eq. (8), line 410). -/
noncomputable def beamLagrangian (P : PiezoBeamParams) (Γ u : ℝ → ℝ) (p : JetST2Space) : ℝ :=
  beamTotalKineticDensity (beamMassDensity P Γ) p.2.1 p.2.2.2.1 -
    beamTotalPotentialDensity (beamStiffness P Γ) Γ P.Δp p.2.1 p.2.2.2.2.2 (u p.1)

theorem beamLagrangian_def (P : PiezoBeamParams) (Γ u : ℝ → ℝ) (p : JetST2Space) :
    beamLagrangian P Γ u p =
      beamTotalKineticDensity (beamMassDensity P Γ) p.2.1 p.2.2.2.1 -
        beamTotalPotentialDensity (beamStiffness P Γ) Γ P.Δp p.2.1 p.2.2.2.2.2 (u p.1) := by
  rfl

/-- Equivalence `L = T_b + T_p - V_b - V_p` (Eq. (8), line 410). -/
theorem beamLagrangian_eq_parts (P : PiezoBeamParams) (Γ u : ℝ → ℝ) (p : JetST2Space) :
    beamLagrangian P Γ u p =
      beamKineticDensity P.ρb P.Ab p.2.2.2.1 +
        piezoKineticDensity P.ρp P.Ap Γ p.2.1 p.2.2.2.1 -
        beamPotentialDensity P.E P.I p.2.2.2.2.2 -
        piezoPotentialDensity P.Θp P.Δp Γ p.2.1 p.2.2.2.2.2 (u p.1) := by
  simp only [beamLagrangian_def, beamTotalKineticDensity_def, beamTotalPotentialDensity_def,
    beamMassDensity_def, beamStiffness_def, beamKineticDensity_def, piezoKineticDensity_def,
    beamPotentialDensity_def, piezoPotentialDensity_def]
  ring

theorem beamMassDensity_pos_of_nonneg {P : PiezoBeamParams} {Γ : ℝ → ℝ} {z : ℝ}
    (hP : P.IsAdmissible) (hΓ : 0 ≤ Γ z) : 0 < beamMassDensity P Γ z := by
  rcases (PiezoBeamParams.isAdmissible_iff P).mp hP with ⟨_, _, _, hρb, hAb, hρp, hAp, _⟩
  rw [beamMassDensity_def]
  have h1 : 0 < P.ρb * P.Ab := mul_pos hρb hAb
  have h2 : 0 ≤ 2 * P.ρp * P.Ap * Γ z := by positivity
  linarith

theorem beamStiffness_pos_of_nonneg {P : PiezoBeamParams} {Γ : ℝ → ℝ} {z : ℝ}
    (hP : P.IsAdmissible) (hΓ : 0 ≤ Γ z) : 0 < beamStiffness P Γ z := by
  rcases (PiezoBeamParams.isAdmissible_iff P).mp hP with ⟨_, hE, hI, _, _, _, _, hΘp, _⟩
  rw [beamStiffness_def]
  have h1 : 0 < P.E * P.I := mul_pos hE hI
  have h2 : 0 ≤ 2 * P.Θp * Γ z := by positivity
  linarith

theorem contDiffAt_beamMassDensity {k : ℕ∞ω} (P : PiezoBeamParams) {Γ : ℝ → ℝ} {z : ℝ}
    (hΓ : ContDiffAt ℝ k Γ z) : ContDiffAt ℝ k (beamMassDensity P Γ) z := by
  have heq : beamMassDensity P Γ = fun ζ ↦ P.ρb * P.Ab + 2 * P.ρp * P.Ap * Γ ζ :=
    funext (beamMassDensity_def P Γ)
  rw [heq]; exact contDiffAt_const.add (contDiffAt_const.mul hΓ)

theorem contDiff_beamMassDensity {k : ℕ∞ω} (P : PiezoBeamParams) {Γ : ℝ → ℝ}
    (hΓ : ContDiff ℝ k Γ) : ContDiff ℝ k (beamMassDensity P Γ) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_beamMassDensity P hΓ.contDiffAt

theorem contDiffAt_beamStiffness {k : ℕ∞ω} (P : PiezoBeamParams) {Γ : ℝ → ℝ} {z : ℝ}
    (hΓ : ContDiffAt ℝ k Γ z) : ContDiffAt ℝ k (beamStiffness P Γ) z := by
  have heq : beamStiffness P Γ = fun ζ ↦ P.E * P.I + 2 * P.Θp * Γ ζ :=
    funext (beamStiffness_def P Γ)
  rw [heq]; exact contDiffAt_const.add (contDiffAt_const.mul hΓ)

theorem contDiff_beamStiffness {k : ℕ∞ω} (P : PiezoBeamParams) {Γ : ℝ → ℝ}
    (hΓ : ContDiff ℝ k Γ) : ContDiff ℝ k (beamStiffness P Γ) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_beamStiffness P hΓ.contDiffAt

/-! ### 4. Euler-Lagrange PDE and boundary conditions (Eqs. (11)–(14)) -/

private lemma beamLagrangian_eq_expanded (P : PiezoBeamParams) (Γ u : ℝ → ℝ) :
    beamLagrangian P Γ u = fun p : JetST2Space ↦
      (1 / 2 : ℝ) * beamMassDensity P Γ p.2.1 * p.2.2.2.1 ^ 2 -
        (1 / 2 : ℝ) * beamStiffness P Γ p.2.1 * p.2.2.2.2.2 ^ 2 -
        2 * Γ p.2.1 * P.Δp * p.2.2.2.2.2 * u p.1 := by
  ext p; simp only [beamLagrangian_def, beamTotalKineticDensity_def, beamTotalPotentialDensity_def]
  ring

private lemma deriv_beamStiffness {P : PiezoBeamParams} {Γ : ℝ → ℝ} {z : ℝ}
    (hΓ : DifferentiableAt ℝ Γ z) :
    deriv (beamStiffness P Γ) z = 2 * P.Θp * deriv Γ z := by
  have hd := (hΓ.hasDerivAt.const_mul (2 * P.Θp)).const_add (P.E * P.I)
  simpa only [← beamStiffness_def] using hd.deriv

private lemma iteratedDeriv2_beamStiffness {P : PiezoBeamParams} {Γ : ℝ → ℝ} {z : ℝ}
    (hΓ : ContDiffAt ℝ 2 Γ z) :
    iteratedDeriv 2 (beamStiffness P Γ) z = 2 * P.Θp * iteratedDeriv 2 Γ z := by
  have h1 : ContDiffAt ℝ (1 + 1 : ℕ∞ω) Γ z := by
    simpa only [show (1 + 1 : ℕ∞ω) = 2 by norm_num] using hΓ
  have hd_ev : deriv (beamStiffness P Γ) =ᶠ[𝓝 z] fun ζ ↦ 2 * P.Θp * deriv Γ ζ := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (k := 1) h1] with ζ hζ
    exact deriv_beamStiffness hζ
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq, hd_ev.deriv_eq, deriv_const_mul_field]

/-- Value of `eulerLagrange2ST (beamLagrangian P Γ u)` (Eqs. (11), (13)). -/
theorem eulerLagrange2ST_beamLagrangian_val {P : PiezoBeamParams} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΓ : ContDiffAt ℝ 2 Γ z) (hw : ContDiffAt ℝ 4 (w t) z) :
    eulerLagrange2ST (beamLagrangian P Γ u) w t z =
      -(beamMassDensity P Γ z * iteratedDeriv 2 (fun τ ↦ w τ z) t +
        beamStiffness P Γ z * iteratedDeriv 4 (w t) z +
        4 * P.Θp * deriv Γ z * iteratedDeriv 3 (w t) z +
        2 * P.Θp * iteratedDeriv 2 Γ z * iteratedDeriv 2 (w t) z +
        2 * P.Δp * iteratedDeriv 2 Γ z * u t) := by
  rw [beamLagrangian_eq_expanded,
    eulerLagrange2ST_beamLagrangian (contDiffAt_beamStiffness P hΓ) hΓ hw,
    deriv_beamStiffness (hΓ.differentiableAt (by norm_num)),
    iteratedDeriv2_beamStiffness hΓ]
  ring

/-- Equivalence between `δ_w L = 0` and the beam PDE Eq. (13) (`eq:PDE_beam_piezo`). -/
theorem eulerLagrange2ST_beamLagrangian_eq {P : PiezoBeamParams} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΓ : ContDiffAt ℝ 2 Γ z) (hw : ContDiffAt ℝ 4 (w t) z) :
    eulerLagrange2ST (beamLagrangian P Γ u) w t z = 0 ↔
      beamMassDensity P Γ z * iteratedDeriv 2 (fun τ ↦ w τ z) t =
        -(beamStiffness P Γ z * iteratedDeriv 4 (w t) z +
          4 * P.Θp * deriv Γ z * iteratedDeriv 3 (w t) z +
          2 * P.Θp * iteratedDeriv 2 Γ z * iteratedDeriv 2 (w t) z +
          2 * P.Δp * iteratedDeriv 2 Γ z * u t) := by
  rw [eulerLagrange2ST_beamLagrangian_val hΓ hw]
  constructor <;> intro h <;> linarith

/-- Boundary operator `δ_w^{∂,1} L` when `Γ = 0` near `z` (Eqs. (12a), (14a)). -/
theorem stBoundaryOp1_beam_eq_of_eventuallyEq_zero {P : PiezoBeamParams} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΓ : Γ =ᶠ[𝓝 z] 0) (hw : ContDiffAt ℝ 3 (w t) z) :
    stBoundaryOp1 (beamLagrangian P Γ u) w t z = P.E * P.I * iteratedDeriv 3 (w t) z := by
  have hΓ_diff : DifferentiableAt ℝ Γ z :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hΓ
  have hΘ_diff : DifferentiableAt ℝ (beamStiffness P Γ) z :=
    (hΓ_diff.const_mul (2 * P.Θp)).const_add (P.E * P.I)
  have hΓ_z : Γ z = 0 := hΓ.eq_of_nhds
  have hΓ'_z : deriv Γ z = 0 := by rw [hΓ.deriv_eq]; simp
  rw [beamLagrangian_eq_expanded, stBoundaryOp1_beamLagrangian hΘ_diff hΓ_diff hw,
    deriv_beamStiffness hΓ_diff, beamStiffness_def, hΓ_z, hΓ'_z]
  ring

/-- Boundary operator `δ_w^{∂,2} L` when `Γ = 0` near `z` (Eqs. (12b), (14b)). -/
theorem stBoundaryOp2_beam_eq_of_eventuallyEq_zero {P : PiezoBeamParams} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΓ : Γ =ᶠ[𝓝 z] 0) :
    stBoundaryOp2 (beamLagrangian P Γ u) w t z = -(P.E * P.I * iteratedDeriv 2 (w t) z) := by
  have hΓ_z : Γ z = 0 := hΓ.eq_of_nhds
  rw [beamLagrangian_eq_expanded, stBoundaryOp2_beamLagrangian, beamStiffness_def, hΓ_z]
  ring

/-- First beam boundary condition equivalence (Eq. (14a)) when `Γ = 0` near `z`. -/
theorem stBoundaryCond1_beam_iff_of_eventuallyEq_zero {P : PiezoBeamParams} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΓ : Γ =ᶠ[𝓝 z] 0) (hw : ContDiffAt ℝ 3 (w t) z) :
    deriv (fun τ ↦ w τ z) t * stBoundaryOp1 (beamLagrangian P Γ u) w t z = 0 ↔
      deriv (fun τ ↦ w τ z) t * (P.E * P.I * iteratedDeriv 3 (w t) z) = 0 := by
  rw [stBoundaryOp1_beam_eq_of_eventuallyEq_zero hΓ hw]

/-- Second beam boundary condition equivalence (Eq. (14b)) when `Γ = 0` near `z`. -/
theorem stBoundaryCond2_beam_iff_of_eventuallyEq_zero {P : PiezoBeamParams} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΓ : Γ =ᶠ[𝓝 z] 0) :
    deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) z * stBoundaryOp2 (beamLagrangian P Γ u) w t z = 0 ↔
      deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) z * (P.E * P.I * iteratedDeriv 2 (w t) z) = 0 := by
  rw [stBoundaryOp2_beam_eq_of_eventuallyEq_zero hΓ, mul_neg, neg_eq_zero]

/-- Specialization of Eq. (14a)–(14b) at `∂B = {0, L}` for `piezoSpatialStep P.zp P.Lp`. -/
theorem stBoundaryCond_piezoSpatialStep_iff {P : PiezoBeamParams} {u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t : ℝ} (hP : P.IsAdmissible) (hw0 : ContDiffAt ℝ 3 (w t) 0)
    (hwL : ContDiffAt ℝ 3 (w t) P.L) :
    (deriv (fun τ ↦ w τ 0) t *
        stBoundaryOp1 (beamLagrangian P (piezoSpatialStep P.zp P.Lp) u) w t 0 = 0 ↔
        deriv (fun τ ↦ w τ 0) t * (P.E * P.I * iteratedDeriv 3 (w t) 0) = 0) ∧
      (deriv (fun τ ↦ w τ P.L) t *
        stBoundaryOp1 (beamLagrangian P (piezoSpatialStep P.zp P.Lp) u) w t P.L = 0 ↔
        deriv (fun τ ↦ w τ P.L) t * (P.E * P.I * iteratedDeriv 3 (w t) P.L) = 0) ∧
      (deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) 0 *
        stBoundaryOp2 (beamLagrangian P (piezoSpatialStep P.zp P.Lp) u) w t 0 = 0 ↔
        deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) 0 * (P.E * P.I * iteratedDeriv 2 (w t) 0) = 0) ∧
      (deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) P.L *
        stBoundaryOp2 (beamLagrangian P (piezoSpatialStep P.zp P.Lp) u) w t P.L = 0 ↔
        deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) P.L *
          (P.E * P.I * iteratedDeriv 2 (w t) P.L) = 0) := by
  rcases (PiezoBeamParams.isAdmissible_iff P).mp hP with
    ⟨_, _, _, _, _, _, _, _, hzp, hLp, hL, _⟩
  obtain ⟨h0, hPL⟩ := piezoSpatialStep_eventuallyEq_zero_near_endpoints hzp hLp hL
  exact ⟨stBoundaryCond1_beam_iff_of_eventuallyEq_zero h0 hw0,
    stBoundaryCond1_beam_iff_of_eventuallyEq_zero hPL hwL,
    stBoundaryCond2_beam_iff_of_eventuallyEq_zero h0,
    stBoundaryCond2_beam_iff_of_eventuallyEq_zero hPL⟩

/-! ### 5. Port-Hamiltonian beam representation and power balance (Eqs. (15)–(16)) -/

/-- Second-order beam Hamiltonian density `H = (1 / (2 κ(z))) p² + ½ Θ(z) (w_{11})²`
(line 473). -/
noncomputable def beamHamiltonian (κ Θ : ℝ → ℝ) (p : Jet2Space 2) : ℝ :=
  (1 / (2 * κ p.1)) * (p.2.1 1) ^ 2 + (1 / 2 : ℝ) * Θ p.1 * (p.2.2.2 0) ^ 2

theorem beamHamiltonian_def (κ Θ : ℝ → ℝ) (p : Jet2Space 2) :
    beamHamiltonian κ Θ p =
      (1 / (2 * κ p.1)) * (p.2.1 1) ^ 2 + (1 / 2 : ℝ) * Θ p.1 * (p.2.2.2 0) ^ 2 := by rfl

/-- Canonical skew-symmetric interconnection operator `J = [[0, 1], [-1, 0]]` (Eq. (15)). -/
def beamJ (_ : Jet4Space 2) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem beamJ_def (p : Jet4Space 2) : beamJ p = !![0, 1; -1, 0] := by rfl

/-- Zero dissipation operator `R = 0` for the undamped Euler-Bernoulli beam (Eq. (15)). -/
def beamR (_ : Jet4Space 2) : Matrix (Fin 2) (Fin 2) ℝ := 0

theorem beamR_def (p : Jet4Space 2) : beamR p = 0 := by rfl

/-- Distributed actuation input gain `g(z) = -2 Δ_p ∂_{11}(Γ(z))` (line 478). -/
noncomputable def beamInputGain (Δp : ℝ) (Γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -2 * Δp * iteratedDeriv 2 Γ z

theorem beamInputGain_def (Δp : ℝ) (Γ : ℝ → ℝ) (z : ℝ) :
    beamInputGain Δp Γ z = -2 * Δp * iteratedDeriv 2 Γ z := by rfl

/-- Distributed input matrix `G(z) = [0, g(z)]ᵀ` (Eq. (15), line 493). -/
noncomputable def beamG (Δp : ℝ) (Γ : ℝ → ℝ) (p : Jet4Space 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; beamInputGain Δp Γ p.1]

theorem beamG_def (Δp : ℝ) (Γ : ℝ → ℝ) (p : Jet4Space 2) :
    beamG Δp Γ p = !![0; beamInputGain Δp Γ p.1] := by rfl

theorem isSkewSymmOp_beamJ : IsSkewSymmOp beamJ :=
  (isSkewSymmOp_iff _).mpr fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [beamJ_def]

theorem isPosSemidefOp_beamR : IsPosSemidefOp beamR :=
  (isPosSemidefOp_iff _).mpr fun _ ↦ by rw [beamR_def]; exact Matrix.PosSemidef.zero

theorem contDiff_beamHamiltonian {k : ℕ∞ω} {κ Θ : ℝ → ℝ} (hκ : ContDiff ℝ k κ)
    (hκ0 : ∀ z, κ z ≠ 0) (hΘ : ContDiff ℝ k Θ) : ContDiff ℝ k (beamHamiltonian κ Θ) := by
  have heq : beamHamiltonian κ Θ = fun p : Jet2Space 2 ↦
      (2 * κ p.1)⁻¹ * (p.2.1 1) ^ 2 + (1 / 2 : ℝ) * Θ p.1 * (p.2.2.2 0) ^ 2 :=
    funext fun p ↦ by rw [beamHamiltonian_def, one_div]
  rw [heq]
  have hinv : ContDiff ℝ k (fun p : Jet2Space 2 ↦ (2 * κ p.1)⁻¹) :=
    (contDiff_const.mul (hκ.comp contDiff_fst)).inv fun p ↦ mul_ne_zero two_ne_zero (hκ0 p.1)
  have hp1 : ContDiff ℝ k (fun p : Jet2Space 2 ↦ p.2.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hp2 : ContDiff ℝ k (fun p : Jet2Space 2 ↦ p.2.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (hinv.mul (hp1.pow 2)).add ((contDiff_const.mul (hΘ.comp contDiff_fst)).mul (hp2.pow 2))

private lemma partialVal_beamHamiltonian (κ Θ : ℝ → ℝ) (α : Fin 2) (p : Jet2Space 2) :
    partialVal (beamHamiltonian κ Θ) α p = if α = 1 then (1 / κ p.1) * p.2.1 1 else 0 := by
  rw [partialVal_def]
  have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
    1).hasFDerivAt (x := p.2.1)
  have hf := ((hp.pow 2).const_mul (1 / (2 * κ p.1))).add_const
    ((1 / 2 : ℝ) * Θ p.1 * (p.2.2.2 0) ^ 2)
  have heq : 2 * (1 / (2 * κ p.1)) = 1 / κ p.1 := by
    by_cases h : κ p.1 = 0
    · simp [h]
    · field_simp [h]
  have hf' : HasFDerivAt (fun v : Fin 2 → ℝ ↦ beamHamiltonian κ Θ (p.1, v, p.2.2.1, p.2.2.2))
      (((1 / κ p.1) * p.2.1 1) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) p.2.1 :=
    hf.congr_fderiv (by ext v; simp [← heq]; ring)
  rw [hf'.fderiv]
  fin_cases α <;> simp

private lemma partialDeriv1_beamHamiltonian (κ Θ : ℝ → ℝ) (α : Fin 2) (p : Jet2Space 2) :
    partialDeriv1 (beamHamiltonian κ Θ) α p = 0 := by
  rw [partialDeriv1_def,
    show (fun v ↦ beamHamiltonian κ Θ (p.1, p.2.1, v, p.2.2.2)) = fun _ ↦ beamHamiltonian κ Θ p
      from rfl]
  simp

private lemma partialDeriv2_beamHamiltonian (κ Θ : ℝ → ℝ) (α : Fin 2) (p : Jet2Space 2) :
    partialDeriv2 (beamHamiltonian κ Θ) α p = if α = 0 then Θ p.1 * p.2.2.2 0 else 0 := by
  rw [partialDeriv2_def]
  have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
    0).hasFDerivAt (x := p.2.2.2)
  have hf := ((hp.pow 2).const_mul ((1 / 2 : ℝ) * Θ p.1)).const_add
    ((1 / (2 * κ p.1)) * (p.2.1 1) ^ 2)
  have hf' : HasFDerivAt (fun v : Fin 2 → ℝ ↦ beamHamiltonian κ Θ (p.1, p.2.1, p.2.2.1, v))
      ((Θ p.1 * p.2.2.2 0) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) p.2.2.2 :=
    hf.congr_fderiv (by ext v; simp; ring)
  rw [hf'.fderiv]
  fin_cases α <;> simp

private lemma partialVal_beamHamiltonian_zero (κ Θ : ℝ → ℝ) (p : Jet2Space 2) :
    partialVal (beamHamiltonian κ Θ) 0 p = 0 := by
  rw [partialVal_beamHamiltonian]; simp

private lemma partialVal_beamHamiltonian_one (κ Θ : ℝ → ℝ) (p : Jet2Space 2) :
    partialVal (beamHamiltonian κ Θ) 1 p = (1 / κ p.1) * p.2.1 1 := by
  rw [partialVal_beamHamiltonian]; simp

private lemma partialDeriv2_beamHamiltonian_zero (κ Θ : ℝ → ℝ) (p : Jet2Space 2) :
    partialDeriv2 (beamHamiltonian κ Θ) 0 p = Θ p.1 * p.2.2.2 0 := by
  rw [partialDeriv2_beamHamiltonian]; simp

private lemma partialDeriv2_beamHamiltonian_one (κ Θ : ℝ → ℝ) (p : Jet2Space 2) :
    partialDeriv2 (beamHamiltonian κ Θ) 1 p = 0 := by
  rw [partialDeriv2_beamHamiltonian]; simp

private lemma partialDeriv2_beamHamiltonian_zero_ev (κ Θ : ℝ → ℝ) {q : ℝ → Fin 2 → ℝ} {z : ℝ}
    (hq : ContDiffAt ℝ 2 q z) :
    (fun ζ ↦ partialDeriv2 (beamHamiltonian κ Θ) 0 (jet2Eval q ζ)) =ᶠ[𝓝 z]
      fun ζ ↦ Θ ζ * iteratedDeriv 2 (fun s ↦ q s 0) ζ := by
  filter_upwards [eventually_contDiffAt_two hq] with ζ hζ
  rw [partialDeriv2_beamHamiltonian_zero, jet2Eval_fst,
    jet2Eval_snd_snd_snd, iteratedDeriv2_apply_of_contDiffAt hζ 0]

/-- Variational derivative `δ_w H` of `beamHamiltonian κ Θ` (unexpanded second-derivative form). -/
theorem variationalDeriv2_beamHamiltonian_zero (κ Θ : ℝ → ℝ) {q : ℝ → Fin 2 → ℝ} {z : ℝ}
    (hq : ContDiffAt ℝ 2 q z) :
    variationalDeriv2 (beamHamiltonian κ Θ) q z 0 =
      iteratedDeriv 2 (fun ζ ↦ Θ ζ * iteratedDeriv 2 (fun s ↦ q s 0) ζ) z := by
  have hp1 : (fun ζ ↦ partialDeriv1 (beamHamiltonian κ Θ) 0 (jet2Eval q ζ)) = fun _ ↦ 0 :=
    funext fun _ ↦ partialDeriv1_beamHamiltonian κ Θ 0 _
  rw [variationalDeriv2_def, partialVal_beamHamiltonian_zero, hp1,
    deriv_const, sub_zero, zero_add,
    (partialDeriv2_beamHamiltonian_zero_ev κ Θ hq).iteratedDeriv_eq 2]

private lemma variationalDeriv2_beamHamiltonian_zero_expanded_aux (κ Θ : ℝ → ℝ)
    {q : ℝ → Fin 2 → ℝ} {z : ℝ} (hΘ : ContDiffAt ℝ 2 Θ z) (hq : ContDiffAt ℝ 2 q z)
    (hq0 : ContDiffAt ℝ 4 (fun s ↦ q s 0) z) :
    variationalDeriv2 (beamHamiltonian κ Θ) q z 0 =
      Θ z * iteratedDeriv 4 (fun s ↦ q s 0) z +
        2 * deriv Θ z * iteratedDeriv 3 (fun s ↦ q s 0) z +
        iteratedDeriv 2 Θ z * iteratedDeriv 2 (fun s ↦ q s 0) z := by
  have hq0_2 : ContDiffAt ℝ 2 (iteratedDeriv 2 (fun s ↦ q s 0)) z :=
    contDiffAt_iteratedDeriv2 (k := 2)
      (by simpa only [show (2 + 2 : ℕ∞ω) = 4 by norm_num] using hq0)
  have hd3 : deriv (iteratedDeriv 2 (fun s ↦ q s 0)) z =
      iteratedDeriv 3 (fun s ↦ q s 0) z :=
    (congrFun (iteratedDeriv_succ (n := 2) (f := fun s ↦ q s 0)) z).symm
  have hd4 : iteratedDeriv 2 (iteratedDeriv 2 (fun s ↦ q s 0)) z =
      iteratedDeriv 4 (fun s ↦ q s 0) z := by
    rw [iteratedDeriv_two_eq]; simp only [← iteratedDeriv_succ]
  rw [variationalDeriv2_beamHamiltonian_zero κ Θ hq, iteratedDeriv_two_mul hΘ hq0_2, hd3, hd4]

/-- Expanded variational derivative `δ_w H = Θ w_{1111} + 2 Θ' w_{111} + Θ'' w_{11}`. -/
theorem variationalDeriv2_beamHamiltonian_zero_expanded (κ Θ : ℝ → ℝ) {q : ℝ → Fin 2 → ℝ}
    {z : ℝ} (hΘ : ContDiffAt ℝ 2 Θ z) (hq : ContDiffAt ℝ 4 q z) :
    variationalDeriv2 (beamHamiltonian κ Θ) q z 0 =
      Θ z * iteratedDeriv 4 (fun s ↦ q s 0) z +
        2 * deriv Θ z * iteratedDeriv 3 (fun s ↦ q s 0) z +
        iteratedDeriv 2 Θ z * iteratedDeriv 2 (fun s ↦ q s 0) z :=
  variationalDeriv2_beamHamiltonian_zero_expanded_aux κ Θ hΘ (hq.of_le (by norm_num))
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
      0).contDiff.contDiffAt.comp z hq)

/-- Variational derivative `δ_p H = p / κ(z)` of `beamHamiltonian κ Θ`. -/
theorem variationalDeriv2_beamHamiltonian_one (κ Θ : ℝ → ℝ) (q : ℝ → Fin 2 → ℝ) {z : ℝ}
    (hκ : κ z ≠ 0) : variationalDeriv2 (beamHamiltonian κ Θ) q z 1 = q z 1 / κ z := by
  have hp1 : (fun ζ ↦ partialDeriv1 (beamHamiltonian κ Θ) 1 (jet2Eval q ζ)) = fun _ ↦ 0 :=
    funext fun _ ↦ partialDeriv1_beamHamiltonian κ Θ 1 _
  have hp2 : (fun ζ ↦ partialDeriv2 (beamHamiltonian κ Θ) 1 (jet2Eval q ζ)) = fun _ ↦ 0 :=
    funext fun _ ↦ partialDeriv2_beamHamiltonian_one κ Θ _
  rw [variationalDeriv2_def, partialVal_beamHamiltonian_one, hp1, hp2, deriv_const]
  simp only [iteratedDeriv_const, ite_self, sub_zero, add_zero, jet2Eval_fst, jet2Eval_snd_fst]
  field_simp [hκ]

private lemma boundaryOp1_beamHamiltonian_zero_aux (κ Θ : ℝ → ℝ) {q : ℝ → Fin 2 → ℝ} {z : ℝ}
    (hΘ : DifferentiableAt ℝ Θ z) (hq : ContDiffAt ℝ 2 q z)
    (hq0 : ContDiffAt ℝ 3 (fun s ↦ q s 0) z) :
    boundaryOp1 (beamHamiltonian κ Θ) q z 0 =
      -(deriv Θ z * iteratedDeriv 2 (fun s ↦ q s 0) z +
        Θ z * iteratedDeriv 3 (fun s ↦ q s 0) z) := by
  have hq0_2 : ContDiffAt ℝ 1 (iteratedDeriv 2 (fun s ↦ q s 0)) z :=
    contDiffAt_iteratedDeriv2 (k := 1)
      (by simpa only [show (1 + 2 : ℕ∞ω) = 3 by norm_num] using hq0)
  have hm := hΘ.hasDerivAt.mul (hq0_2.differentiableAt one_ne_zero).hasDerivAt
  have hm_eq : deriv (fun ζ ↦ Θ ζ * iteratedDeriv 2 (fun s ↦ q s 0) ζ) z =
      deriv Θ z * iteratedDeriv 2 (fun s ↦ q s 0) z +
        Θ z * deriv (iteratedDeriv 2 (fun s ↦ q s 0)) z := hm.deriv
  have hd3 : deriv (iteratedDeriv 2 (fun s ↦ q s 0)) z =
      iteratedDeriv 3 (fun s ↦ q s 0) z :=
    (congrFun (iteratedDeriv_succ (n := 2) (f := fun s ↦ q s 0)) z).symm
  rw [boundaryOp1_def, partialDeriv1_beamHamiltonian, zero_sub,
    (partialDeriv2_beamHamiltonian_zero_ev κ Θ hq).deriv_eq, hm_eq, hd3]

/-- First boundary operator `δ_w^{∂,1} H` of `beamHamiltonian κ Θ`. -/
theorem boundaryOp1_beamHamiltonian_zero (κ Θ : ℝ → ℝ) {q : ℝ → Fin 2 → ℝ} {z : ℝ}
    (hΘ : DifferentiableAt ℝ Θ z) (hq : ContDiffAt ℝ 3 q z) :
    boundaryOp1 (beamHamiltonian κ Θ) q z 0 =
      -(deriv Θ z * iteratedDeriv 2 (fun s ↦ q s 0) z +
        Θ z * iteratedDeriv 3 (fun s ↦ q s 0) z) :=
  boundaryOp1_beamHamiltonian_zero_aux κ Θ hΘ (hq.of_le (by norm_num))
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
      0).contDiff.contDiffAt.comp z hq)

theorem boundaryOp1_beamHamiltonian_one (κ Θ : ℝ → ℝ) (q : ℝ → Fin 2 → ℝ) (z : ℝ) :
    boundaryOp1 (beamHamiltonian κ Θ) q z 1 = 0 := by
  have hp2 : (fun ζ ↦ partialDeriv2 (beamHamiltonian κ Θ) 1 (jet2Eval q ζ)) = fun _ ↦ 0 :=
    funext fun _ ↦ partialDeriv2_beamHamiltonian_one κ Θ _
  rw [boundaryOp1_def, partialDeriv1_beamHamiltonian, hp2, deriv_const, sub_zero]

/-- Second boundary operator `δ_w^{∂,2} H` of `beamHamiltonian κ Θ`. -/
theorem boundaryOp2_beamHamiltonian_zero (κ Θ : ℝ → ℝ) {q : ℝ → Fin 2 → ℝ} {z : ℝ}
    (hq : ContDiffAt ℝ 2 q z) :
    boundaryOp2 (beamHamiltonian κ Θ) q z 0 = Θ z * iteratedDeriv 2 (fun s ↦ q s 0) z := by
  rw [boundaryOp2_def, (partialDeriv2_beamHamiltonian_zero_ev κ Θ hq).eq_of_nhds]

theorem boundaryOp2_beamHamiltonian_one (κ Θ : ℝ → ℝ) (q : ℝ → Fin 2 → ℝ) (z : ℝ) :
    boundaryOp2 (beamHamiltonian κ Θ) q z 1 = 0 := by
  rw [boundaryOp2_def, partialDeriv2_beamHamiltonian_one]

/-- Port-Hamiltonian beam state vector `x(t, z) = (w(t, z), κ(z) w_t(t, z))` (line 468). -/
noncomputable def beamState (κ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) : Fin 2 → ℝ :=
  ![w t z, κ z * deriv (fun τ ↦ w τ z) t]

theorem beamState_def (κ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    beamState κ w t z = ![w t z, κ z * deriv (fun τ ↦ w τ z) t] := by rfl

@[simp] theorem beamState_apply_zero (κ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    beamState κ w t z 0 = w t z := by rfl

@[simp] theorem beamState_apply_one (κ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    beamState κ w t z 1 = κ z * deriv (fun τ ↦ w τ z) t := by rfl

private lemma contDiffOn_beamState_spatial {κ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ}
    (hI_t : IsOpen I_t) (hκ : ContDiffOn ℝ 2 κ I_z)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) {t : ℝ} (ht : t ∈ I_t) :
    ContDiffOn ℝ 2 (beamState κ w t) I_z := by
  have hw_t : ContDiffOn ℝ 2 (w t) I_z :=
    (hw.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hz ↦ ⟨ht, hz⟩
  have hwt_cd : ContDiffOn ℝ 3 (Function.uncurry fun τ ζ ↦ deriv (fun s ↦ w s ζ) τ) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_left hI_t hw
  have hwt_z : ContDiffOn ℝ 2 (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) I_z :=
    (hwt_cd.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hz ↦ ⟨ht, hz⟩
  have h1 : ContDiffOn ℝ 2 (fun ζ ↦ κ ζ * deriv (fun τ ↦ w τ ζ) t) I_z := hκ.mul hwt_z
  refine contDiffOn_pi.mpr fun α ↦ ?_
  fin_cases α
  · simpa only [Fin.zero_eta, beamState_apply_zero] using hw_t
  · simpa only [Fin.mk_one, beamState_apply_one] using h1

private lemma hasDerivAt_beamState_time {κ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) {t z : ℝ} (ht : t ∈ I_t)
    (hz : z ∈ I_z) :
    HasDerivAt (fun τ ↦ beamState κ w τ z)
      ![deriv (fun τ ↦ w τ z) t, κ z * iteratedDeriv 2 (fun τ ↦ w τ z) t] t := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_uncurry_time hI_t hI_z hw ht hz
  refine hasDerivAt_pi.mpr fun α ↦ ?_
  fin_cases α
  · simpa only [Fin.zero_eta, beamState_apply_zero, Matrix.cons_val_zero] using hd0
  · simpa only [Fin.mk_one, beamState_apply_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      using hd1.const_mul (κ z)

private lemma pdePhRhs_beam_apply_zero {κ Θ : ℝ → ℝ} {Δp : ℝ} {Γ u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hκ0 : κ z ≠ 0) :
    pdePhRhs beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ) (beamState κ w t) ![u t] z 0 =
      deriv (fun τ ↦ w τ z) t := by
  rw [pdePhRhs_apply]
  simp only [beamJ_def, beamR_def, beamG_def, jet4Eval_fst, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, sub_zero, zero_mul, one_mul,
    zero_add, Fin.sum_univ_one, Matrix.cons_val_fin_one, add_zero]
  rw [variationalDeriv2_beamHamiltonian_one κ Θ (beamState κ w t) hκ0, beamState_apply_one]
  field_simp [hκ0]

private lemma pdePhRhs_beam_apply_one {P : PiezoBeamParams} {Γ u : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {I_t I_z : Set ℝ} (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (hΓ : ContDiffOn ℝ 2 Γ I_z)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) {t z : ℝ} (ht : t ∈ I_t)
    (hz : z ∈ I_z) :
    pdePhRhs beamJ beamR (beamG P.Δp Γ)
        (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
        (beamState (beamMassDensity P Γ) w t) ![u t] z 1 =
      -(beamStiffness P Γ z * iteratedDeriv 4 (w t) z +
        4 * P.Θp * deriv Γ z * iteratedDeriv 3 (w t) z +
        2 * P.Θp * iteratedDeriv 2 Γ z * iteratedDeriv 2 (w t) z +
        2 * P.Δp * iteratedDeriv 2 Γ z * u t) := by
  have hΓ_at : ContDiffAt ℝ 2 Γ z := hΓ.contDiffAt (hI_z.mem_nhds hz)
  have hκ_cd : ContDiffOn ℝ 2 (beamMassDensity P Γ) I_z := fun ζ hζ ↦
    (contDiffAt_beamMassDensity P (hΓ.contDiffAt (hI_z.mem_nhds hζ))).contDiffWithinAt
  have hx_cd : ContDiffAt ℝ 2 (beamState (beamMassDensity P Γ) w t) z :=
    (contDiffOn_beamState_spatial hI_t hκ_cd hw ht).contDiffAt (hI_z.mem_nhds hz)
  have hw_at : ContDiffAt ℝ 4 (w t) z :=
    (hw.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hz))).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hvd0 := variationalDeriv2_beamHamiltonian_zero_expanded_aux
    (beamMassDensity P Γ) (beamStiffness P Γ) (contDiffAt_beamStiffness P hΓ_at) hx_cd hw_at
  simp only [beamState_apply_zero] at hvd0
  rw [pdePhRhs_apply]
  simp only [beamJ_def, beamR_def, beamG_def, jet4Eval_fst, beamInputGain_def, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, sub_zero,
    neg_mul, one_mul, zero_mul, add_zero, Fin.sum_univ_one, Matrix.cons_val_fin_one]
  rw [hvd0, deriv_beamStiffness (hΓ_at.differentiableAt (by norm_num)),
    iteratedDeriv2_beamStiffness hΓ_at]
  ring

/-- Equivalence between the port-Hamiltonian PDE formulation (Eq. (15)) and the fourth-order
Euler-Bernoulli beam PDE (Eq. (13)) on `I_t ×ˢ I_z`. -/
theorem isPdePhTrajectoryOn_beam_iff_pde {P : PiezoBeamParams} {Γ u : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {I_t I_z : Set ℝ} (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (hκ0 : ∀ z ∈ I_z, beamMassDensity P Γ z ≠ 0) (hΓ : ContDiffOn ℝ 2 Γ I_z)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) :
    IsPdePhTrajectoryOn beamJ beamR (beamG P.Δp Γ)
        (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
        (beamState (beamMassDensity P Γ) w) (fun t ↦ ![u t]) I_t I_z ↔
      ∀ t ∈ I_t, ∀ z ∈ I_z, eulerLagrange2ST (beamLagrangian P Γ u) w t z = 0 := by
  rw [isPdePhTrajectoryOn_iff]
  refine ⟨fun h t ht z hz ↦ ?_, fun h t ht z hz ↦ ?_⟩
  · have htraj := h t ht z hz
    have hder := hasDerivAt_beamState_time (κ := beamMassDensity P Γ) hI_t hI_z hw ht hz
    have heq1 := congrFun (htraj.unique hder) 1
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pdePhRhs_beam_apply_one hI_t hI_z hΓ hw ht hz] at heq1
    have hΓ_at : ContDiffAt ℝ 2 Γ z := hΓ.contDiffAt (hI_z.mem_nhds hz)
    have hw_at : ContDiffAt ℝ 4 (w t) z :=
      (hw.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hz))).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (eulerLagrange2ST_beamLagrangian_eq hΓ_at hw_at).mpr heq1.symm
  · have hΓ_at : ContDiffAt ℝ 2 Γ z := hΓ.contDiffAt (hI_z.mem_nhds hz)
    have hw_at : ContDiffAt ℝ 4 (w t) z :=
      (hw.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hz))).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    have hpde := (eulerLagrange2ST_beamLagrangian_eq hΓ_at hw_at).mp (h t ht z hz)
    have hder := hasDerivAt_beamState_time (κ := beamMassDensity P Γ) hI_t hI_z hw ht hz
    refine hder.congr_deriv ?_
    ext α; fin_cases α
    · exact (pdePhRhs_beam_apply_zero (hκ0 z hz)).symm
    · exact ((pdePhRhs_beam_apply_one hI_t hI_z hΓ hw ht hz).trans hpde.symm).symm

/-- Collocated distributed output density `y = g(z) w_t(t, z)` (Eq. (15b), line 499). -/
theorem pdePhOutput_beam (Δp : ℝ) (Γ κ Θ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) {z : ℝ}
    (hκ : κ z ≠ 0) :
    pdePhOutput (beamG Δp Γ) (beamHamiltonian κ Θ) (beamState κ w t) z 0 =
      beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t := by
  rw [pdePhOutput_apply, Fin.sum_univ_two, beamG_def, jet4Eval_fst]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, zero_add]
  rw [variationalDeriv2_beamHamiltonian_one κ Θ (beamState κ w t) hκ, beamState_apply_one]
  field_simp [hκ]

private lemma deriv_deriv_beamState_zero {κ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ}
    {t z : ℝ} (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht : t ∈ I_t) (hz : z ∈ I_z)
    (hκ : DifferentiableAt ℝ κ z) (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) :
    deriv (fun ζ ↦ deriv (fun τ ↦ beamState κ w τ ζ) t) z 0 =
      deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) z := by
  have hwt_cd : ContDiffOn ℝ 3 (Function.uncurry fun τ ζ ↦ deriv (fun s ↦ w s ζ) τ) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_left hI_t hw
  have hwt_cd' : ContDiffOn ℝ (2 + 1 : ℕ∞ω)
      (Function.uncurry fun τ ζ ↦ deriv (fun s ↦ w s ζ) τ) (I_t ×ˢ I_z) := by
    simpa only [show (2 + 1 : ℕ∞ω) = 3 by norm_num] using hwt_cd
  have hdt_ev : (fun ζ ↦ deriv (fun τ ↦ beamState κ w τ ζ) t 0) =ᶠ[𝓝 z]
      fun ζ ↦ deriv (fun τ ↦ w τ ζ) t := by
    filter_upwards [hI_z.mem_nhds hz] with ζ hζ
    rw [(hasDerivAt_beamState_time (κ := κ) hI_t hI_z hw ht hζ).deriv]; simp
  have hdt_diff : DifferentiableAt ℝ (fun ζ ↦ deriv (fun τ ↦ beamState κ w τ ζ) t) z := by
    have hev : (fun ζ ↦ deriv (fun τ ↦ beamState κ w τ ζ) t) =ᶠ[𝓝 z]
        fun ζ ↦ ![deriv (fun τ ↦ w τ ζ) t, κ ζ * iteratedDeriv 2 (fun τ ↦ w τ ζ) t] := by
      filter_upwards [hI_z.mem_nhds hz] with ζ hζ
      exact (hasDerivAt_beamState_time (κ := κ) hI_t hI_z hw ht hζ).deriv
    refine differentiableAt_pi.mpr fun α ↦ ?_
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (hev.fun_comp fun v ↦ v α)
    have hwt_at : ContDiffAt ℝ 3 (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) z :=
      (hwt_cd.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hz))).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    have hwtt_at : ContDiffAt ℝ 2 (fun ζ ↦ iteratedDeriv 2 (fun τ ↦ w τ ζ) t) z := by
      have h2 := (contDiffOn_uncurry_deriv_left hI_t hwt_cd').contDiffAt
        ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hz))
      have h2' := h2.comp z (contDiffAt_const.prodMk contDiffAt_id)
      refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)
      simp only [Function.comp_apply, Function.uncurry_apply_pair, iteratedDeriv_two_eq]
    fin_cases α
    · exact hwt_at.differentiableAt (by norm_num)
    · exact hκ.mul (hwtt_at.differentiableAt (by norm_num))
  rw [congrFun (deriv_pi fun α ↦ (differentiableAt_pi.mp hdt_diff) α) 0, hdt_ev.deriv_eq]

/-- Clamped at `z = 0` (`w_t(t, 0) = 0`, `w_{t1}(t, 0) = 0`) and free at `z = L`
(`w_{11}(t, L) = 0`, `w_{111}(t, L) = 0`) imply zero boundary power exchange (Eqs. (14), (16)). -/
theorem hasZeroBoundaryExchangeAt_beam_clamped_free {κ Θ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {I_t I_z : Set ℝ} {t L : ℝ} (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht : t ∈ I_t)
    (h0 : (0 : ℝ) ∈ I_z) (hL : L ∈ I_z) (hκ : ContDiffOn ℝ 2 κ I_z)
    (hΘ : DifferentiableAt ℝ Θ L) (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z))
    (hwt0 : deriv (fun τ ↦ w τ 0) t = 0)
    (hwtz0 : deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) 0 = 0)
    (hw2L : iteratedDeriv 2 (w t) L = 0) (hw3L : iteratedDeriv 3 (w t) L = 0) :
    HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t 0 L := by
  have hdt0 : deriv (fun τ ↦ beamState κ w τ 0) t 0 = 0 := by
    rw [(hasDerivAt_beamState_time (κ := κ) hI_t hI_z hw ht h0).deriv]; simp [hwt0]
  have hdtz0 : deriv (fun ζ ↦ deriv (fun τ ↦ beamState κ w τ ζ) t) 0 0 = 0 := by
    rw [deriv_deriv_beamState_zero hI_t hI_z ht h0
      ((hκ.contDiffAt (hI_z.mem_nhds h0)).differentiableAt (by norm_num)) hw, hwtz0]
  have hx_cdL : ContDiffAt ℝ 2 (beamState κ w t) L :=
    (contDiffOn_beamState_spatial hI_t hκ hw ht).contDiffAt (hI_z.mem_nhds hL)
  have hwL_at : ContDiffAt ℝ 3 (w t) L :=
    ((hw.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod ht hL))).comp L
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hb1L : boundaryOp1 (beamHamiltonian κ Θ) (beamState κ w t) L 0 = 0 := by
    rw [boundaryOp1_beamHamiltonian_zero_aux κ Θ hΘ hx_cdL hwL_at]
    simp only [beamState_apply_zero, hw2L, hw3L, mul_zero, add_zero, neg_zero]
  have hb2L : boundaryOp2 (beamHamiltonian κ Θ) (beamState κ w t) L 0 = 0 := by
    rw [boundaryOp2_beamHamiltonian_zero κ Θ hx_cdL]
    simp only [beamState_apply_zero, hw2L, mul_zero]
  rw [hasZeroBoundaryExchangeAt_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dotProduct, Fin.sum_univ_two, hdt0, boundaryOp1_beamHamiltonian_one]; ring
  · rw [dotProduct, Fin.sum_univ_two, hb1L, boundaryOp1_beamHamiltonian_one]; ring
  · rw [dotProduct, Fin.sum_univ_two, hdtz0, boundaryOp2_beamHamiltonian_one]; ring
  · rw [dotProduct, Fin.sum_univ_two, hb2L, boundaryOp2_beamHamiltonian_one]; ring

/-- Specialization of `hasZeroBoundaryExchangeAt_beam_clamped_free` when `Γ = 0` near `L`. -/
theorem hasZeroBoundaryExchangeAt_beam_clamped_free_of_eventuallyEq_zero
    {P : PiezoBeamParams} {Γ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ} {t : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht : t ∈ I_t) (h0 : (0 : ℝ) ∈ I_z)
    (hL : P.L ∈ I_z) (hΓ_cd : ContDiffOn ℝ 2 Γ I_z) (hΓL : Γ =ᶠ[𝓝 P.L] 0)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z))
    (hwt0 : deriv (fun τ ↦ w τ 0) t = 0)
    (hwtz0 : deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) 0 = 0)
    (hw2L : iteratedDeriv 2 (w t) P.L = 0) (hw3L : iteratedDeriv 3 (w t) P.L = 0) :
    HasZeroBoundaryExchangeAt (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
      (beamState (beamMassDensity P Γ) w) t 0 P.L := by
  have hκ_cd : ContDiffOn ℝ 2 (beamMassDensity P Γ) I_z := fun ζ hζ ↦
    (contDiffAt_beamMassDensity P (hΓ_cd.contDiffAt (hI_z.mem_nhds hζ))).contDiffWithinAt
  have hΓL_diff : DifferentiableAt ℝ Γ P.L :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hΓL
  have hΘL_diff : DifferentiableAt ℝ (beamStiffness P Γ) P.L :=
    (hΓL_diff.const_mul (2 * P.Θp)).const_add (P.E * P.I)
  exact hasZeroBoundaryExchangeAt_beam_clamped_free hI_t hI_z ht h0 hL hκ_cd hΘL_diff hw
    hwt0 hwtz0 hw2L hw3L

private noncomputable def beamPotH (Θ : ℝ → ℝ) (p : Jet2Space 1) : ℝ :=
  (1 / 2 : ℝ) * Θ p.1 * (p.2.2.2 0) ^ 2

private lemma contDiff_beamPotH {k : ℕ∞ω} {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ k Θ) :
    ContDiff ℝ k (beamPotH Θ) := by
  have hp2 : ContDiff ℝ k (fun p : Jet2Space 1 ↦ p.2.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (contDiff_const.mul (hΘ.comp contDiff_fst)).mul (hp2.pow 2)

private lemma partialVal_beamPotH (Θ : ℝ → ℝ) (p : Jet2Space 1) :
    partialVal (beamPotH Θ) 0 p = 0 := by
  rw [partialVal_def,
    show (fun v ↦ beamPotH Θ (p.1, v, p.2.2.1, p.2.2.2)) = fun _ ↦ beamPotH Θ p from rfl]
  simp

private lemma partialDeriv1_beamPotH (Θ : ℝ → ℝ) (p : Jet2Space 1) :
    partialDeriv1 (beamPotH Θ) 0 p = 0 := by
  rw [partialDeriv1_def,
    show (fun v ↦ beamPotH Θ (p.1, p.2.1, v, p.2.2.2)) = fun _ ↦ beamPotH Θ p from rfl]
  simp

private lemma partialDeriv2_beamPotH (Θ : ℝ → ℝ) (p : Jet2Space 1) :
    partialDeriv2 (beamPotH Θ) 0 p = Θ p.1 * p.2.2.2 0 := by
  rw [partialDeriv2_def]
  have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ)
    0).hasFDerivAt (x := p.2.2.2)
  have hf := (hp.pow 2).const_mul ((1 / 2 : ℝ) * Θ p.1)
  have hf' : HasFDerivAt (fun v : Fin 1 → ℝ ↦ beamPotH Θ (p.1, p.2.1, p.2.2.1, v))
      ((Θ p.1 * p.2.2.2 0) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) p.2.2.2 :=
    hf.congr_fderiv (by ext v; simp; ring)
  rw [hf'.fderiv]; simp

private lemma variationalDeriv2_beamPotH_eq {κ Θ : ℝ → ℝ} {w : ℝ → ℝ}
    {z : ℝ} {q : ℝ → Fin 2 → ℝ} (hq : ContDiffAt ℝ 2 q z)
    (heq : (fun ζ ↦ q ζ 0) =ᶠ[𝓝 z] w) :
    variationalDeriv2 (beamPotH Θ) (fun ζ _ ↦ w ζ) z 0 =
      variationalDeriv2 (beamHamiltonian κ Θ) q z 0 := by
  have hp1 : (fun ζ ↦ partialDeriv1 (beamPotH Θ) 0 (jet2Eval (fun s _ ↦ w s) ζ)) =
      fun _ ↦ 0 := funext fun _ ↦ partialDeriv1_beamPotH Θ _
  have hp2 : (fun ζ ↦ partialDeriv2 (beamPotH Θ) 0 (jet2Eval (fun s _ ↦ w s) ζ)) =
      fun ζ ↦ Θ ζ * iteratedDeriv 2 w ζ := funext fun ζ ↦ by
    rw [partialDeriv2_beamPotH, jet2Eval_fst, jet2Eval_snd_snd_snd, iteratedDeriv2_fin1_eq]
  rw [variationalDeriv2_beamHamiltonian_zero κ Θ hq, variationalDeriv2_def, partialVal_beamPotH,
    hp1, hp2, deriv_const, sub_zero, zero_add]
  refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
  filter_upwards [heq.iteratedDeriv 2] with ζ hζ; rw [hζ]

private lemma boundaryOp_beamPotH_eq {κ Θ : ℝ → ℝ} {w : ℝ → ℝ} {z : ℝ} {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiffAt ℝ 2 q z) (heq : (fun ζ ↦ q ζ 0) =ᶠ[𝓝 z] w) :
    boundaryOp1 (beamPotH Θ) (fun ζ _ ↦ w ζ) z 0 =
        boundaryOp1 (beamHamiltonian κ Θ) q z 0 ∧
      boundaryOp2 (beamPotH Θ) (fun ζ _ ↦ w ζ) z 0 =
        boundaryOp2 (beamHamiltonian κ Θ) q z 0 := by
  have hp2_pot : (fun ζ ↦ partialDeriv2 (beamPotH Θ) 0 (jet2Eval (fun s _ ↦ w s) ζ)) =
      fun ζ ↦ Θ ζ * iteratedDeriv 2 w ζ := funext fun ζ ↦ by
    rw [partialDeriv2_beamPotH, jet2Eval_fst, jet2Eval_snd_snd_snd, iteratedDeriv2_fin1_eq]
  have hp2_ham := partialDeriv2_beamHamiltonian_zero_ev κ Θ hq
  have hmul : (fun ζ ↦ Θ ζ * iteratedDeriv 2 (fun s ↦ q s 0) ζ) =ᶠ[𝓝 z]
      fun ζ ↦ Θ ζ * iteratedDeriv 2 w ζ := by
    filter_upwards [heq.iteratedDeriv 2] with ζ hζ; rw [hζ]
  refine ⟨?_, ?_⟩
  · rw [boundaryOp1_def, boundaryOp1_def, partialDeriv1_beamPotH, partialDeriv1_beamHamiltonian,
      zero_sub, zero_sub, hp2_pot, hp2_ham.deriv_eq, hmul.deriv_eq]
  · rw [boundaryOp2_def, boundaryOp2_beamHamiltonian_zero κ Θ hq, partialDeriv2_beamPotH,
      jet2Eval_fst, jet2Eval_snd_snd_snd, iteratedDeriv2_fin1_eq, heq.iteratedDeriv_eq 2]

private lemma hasDerivAt_beamKinetic_aux {κ : ℝ → ℝ} {wt wtt : ℝ → ℝ → ℝ}
    {I_t I_z : Set ℝ} {L t₀ : ℝ} (hI_t : IsOpen I_t) (ht₀ : t₀ ∈ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hκ : ContDiff ℝ 3 κ)
    (hwt_cd : ContDiffOn ℝ 3 (Function.uncurry wt) (I_t ×ˢ I_z))
    (hwtt_cd : ContDiffOn ℝ 2 (Function.uncurry wtt) (I_t ×ˢ I_z))
    (h_deriv : ∀ z ∈ I_z, ∀ t ∈ I_t, HasDerivAt (fun τ ↦ wt τ z) (wtt t z) t) :
    HasDerivAt
      (fun t ↦ ∫ z in (0 : ℝ)..L, (1 / 2 : ℝ) * κ z * (wt t z) ^ 2)
      (∫ z in (0 : ℝ)..L, wt t₀ z * (κ z * wtt t₀ z)) t₀ := by
  rcases Metric.isOpen_iff.mp hI_t t₀ ht₀ with ⟨ε, hε, hball⟩
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_eq : δ = ε / 2 := rfl
  have hIcc_t : Icc (t₀ - δ) (t₀ + δ) ⊆ I_t := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hδ_eq])
  have hmaps : MapsTo Prod.swap (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) (I_t ×ˢ I_z) :=
    fun ⟨z, t⟩ ⟨hz, ht⟩ ↦ ⟨hIcc_t ht, hIcc hz⟩
  have hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wt p.2 p.1)
      (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hwt_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  have hwtt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wtt p.2 p.1)
      (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hwtt_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  have hκ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ κ p.1) (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    (hκ.continuous.comp continuous_fst).continuousOn
  let F : ℝ → ℝ → ℝ := fun z t ↦ (1 / 2 : ℝ) * κ z * (wt t z) ^ 2
  let Ft : ℝ → ℝ → ℝ := fun z t ↦ wt t z * (κ z * wtt t z)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    (continuousOn_const.mul hκ_cont).mul (hwt_cont.pow 2)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hwt_cont.mul (hκ_cont.mul hwtt_cont)
  have hF_deriv : ∀ z ∈ Icc 0 L, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F z τ) (Ft z t) t :=
    fun z hz t ht ↦ by
      have hd1 := h_deriv z (hIcc hz) t (hIcc_t ht)
      refine ((hd1.pow 2).const_mul ((1 / 2 : ℝ) * κ z)).congr_deriv ?_
      dsimp only [Ft]; ring
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := F) (Ft := Ft) hδ hF_cont hFt_cont hF_deriv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, hL⟩) (Eventually.of_forall fun _ ↦ ⟨hL, le_rfl⟩)
    (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ L)
  refine hleib.congr_deriv ?_
  dsimp only [F, Ft]
  ring

private lemma hasDerivAt_beamKinetic {κ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ}
    {L t₀ : ℝ} (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hκ : ContDiff ℝ 3 κ)
    (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z)) :
    HasDerivAt
      (fun t ↦ ∫ z in (0 : ℝ)..L, (1 / 2 : ℝ) * κ z * (deriv (fun τ ↦ w τ z) t) ^ 2)
      (∫ z in (0 : ℝ)..L,
        deriv (fun τ ↦ w τ z) t₀ * (κ z * iteratedDeriv 2 (fun τ ↦ w τ z) t₀)) t₀ := by
  have hwt_cd : ContDiffOn ℝ 3 (Function.uncurry fun t z ↦ deriv (fun τ ↦ w τ z) t) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_left (k := 3) hI_t hw
  have hwt_cd' : ContDiffOn ℝ (2 + 1 : ℕ∞ω)
      (Function.uncurry fun t z ↦ deriv (fun τ ↦ w τ z) t) (I_t ×ˢ I_z) := by
    simpa only [show (2 + 1 : ℕ∞ω) = 3 by norm_num] using hwt_cd
  have hwtt_cd : ContDiffOn ℝ 2
      (Function.uncurry fun t z ↦ iteratedDeriv 2 (fun τ ↦ w τ z) t) (I_t ×ˢ I_z) := by
    have heq : (Function.uncurry fun t z ↦ iteratedDeriv 2 (fun τ ↦ w τ z) t) =
        Function.uncurry fun t z ↦ deriv (fun τ ↦ deriv (fun s ↦ w s z) τ) t := by
      ext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, iteratedDeriv_two_eq]
    rw [heq]; exact contDiffOn_uncurry_deriv_left (k := 2) hI_t hwt_cd'
  exact hasDerivAt_beamKinetic_aux hI_t ht₀ hL hIcc hκ hwt_cd hwtt_cd fun z hz t ht ↦
    (hasDerivAt_uncurry_time hI_t hI_z hw ht hz).2

/-- Electrical power-balance relation for the piezo-actuated Euler-Bernoulli beam
(Eq. (16), `eq:h_p_piezo_beam`, line 504): under zero boundary power exchange and pH trajectory
dynamics, `d/dt H = ∫_0^L g(z) w_t(t₀, z) u(t₀) dz`. -/
theorem hasDerivAt_hamiltonianFunctional_beam {κ Θ Γ u : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {I_t I_z : Set ℝ} {Δp L t₀ : ℝ} (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t)
    (hL : 0 ≤ L) (hIcc : Icc 0 L ⊆ I_z) (hκ : ContDiff ℝ 3 κ) (hκ0 : ∀ z ∈ I_z, κ z ≠ 0)
    (hΘ : ContDiff ℝ 3 Θ) (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamState κ w) (fun t ↦ ![u t]) I_t I_z)
    (hb : HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t₀ 0 L) :
    HasDerivAt (fun t ↦ hamiltonianFunctional (beamHamiltonian κ Θ) (beamState κ w t) 0 L)
      (∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀ * u t₀) t₀ := by
  let wv : ℝ → ℝ → Fin 1 → ℝ := fun t z _ ↦ w t z
  have hwv_cd : ContDiffOn ℝ 4 (Function.uncurry wv) (I_t ×ˢ I_z) :=
    contDiffOn_pi.mpr fun _ ↦ hw
  have hpot := hasDerivAt_hamiltonianFunctional (H := beamPotH Θ) hI_t hI_z ht₀ hL hIcc
    (contDiff_beamPotH hΘ) hwv_cd
  have hkin := hasDerivAt_beamKinetic hI_t hI_z ht₀ hL hIcc hκ hw
  have hκ_cd : ContDiffOn ℝ 2 κ I_z := (hκ.of_le (by norm_num)).contDiffOn
  have hsplit : (fun t ↦ hamiltonianFunctional (beamHamiltonian κ Θ) (beamState κ w t) 0 L) =ᶠ[𝓝 t₀]
      fun t ↦ (∫ z in (0 : ℝ)..L, (1 / 2 : ℝ) * κ z * (deriv (fun τ ↦ w τ z) t) ^ 2) +
        hamiltonianFunctional (beamPotH Θ) (wv t) 0 L := by
    filter_upwards [hI_t.mem_nhds ht₀] with t ht
    have hx_t := contDiffOn_beamState_spatial hI_t hκ_cd hw ht
    have hwt_t : ContDiffOn ℝ 3 (fun z ↦ deriv (fun τ ↦ w τ z) t) I_z :=
      (contDiffOn_uncurry_deriv_left (k := 3) hI_t hw).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hz ↦ ⟨ht, hz⟩
    have hw_t : ContDiffOn ℝ 4 (w t) I_z :=
      hw.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨ht, hz⟩
    have huIcc : uIcc 0 L ⊆ I_z := by rwa [uIcc_of_le hL]
    have hK_int : IntervalIntegrable
        (fun z ↦ (1 / 2 : ℝ) * κ z * (deriv (fun τ ↦ w τ z) t) ^ 2) volume 0 L :=
      (((continuousOn_const.mul (hκ.continuous.continuousOn.mono huIcc)).mul
        ((hwt_t.continuousOn.mono huIcc).pow 2))).intervalIntegrable
    have hP_int : IntervalIntegrable (fun z ↦ beamPotH Θ (jet2Eval (wv t) z)) volume 0 L := by
      have hw2_c : ContinuousOn (iteratedDeriv 2 (w t)) (uIcc 0 L) := by
        have h1 : ContDiffOn ℝ 2 (iteratedDeriv 2 (w t)) I_z := by
          have heq : iteratedDeriv 2 (w t) = deriv (deriv (w t)) := iteratedDeriv_two_eq (w t)
          rw [heq]
          exact ((hw_t.deriv_of_isOpen hI_z (m := 3) (by norm_num)).deriv_of_isOpen
            hI_z (m := 2) (by norm_num))
        exact h1.continuousOn.mono huIcc
      have heq_p : (fun z ↦ beamPotH Θ (jet2Eval (wv t) z)) =
          fun z ↦ (1 / 2 : ℝ) * Θ z * (iteratedDeriv 2 (w t) z) ^ 2 := funext fun z ↦ by
        rw [beamPotH, jet2Eval_fst, jet2Eval_snd_snd_snd, iteratedDeriv2_fin1_eq]
      rw [heq_p]
      exact ((continuousOn_const.mul (hΘ.continuous.continuousOn.mono huIcc)).mul
        (hw2_c.pow 2)).intervalIntegrable
    rw [hamiltonianFunctional_def, hamiltonianFunctional_def,
      ← intervalIntegral.integral_add hK_int hP_int]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hz_I : z ∈ I_z := hIcc (by rwa [uIcc_of_le hL] at hz)
    have hκz : κ z ≠ 0 := hκ0 z hz_I
    have hx_at : ContDiffAt ℝ 2 (beamState κ w t) z := hx_t.contDiffAt (hI_z.mem_nhds hz_I)
    have hwv2 : iteratedDeriv 2 (wv t) z 0 = iteratedDeriv 2 (fun s ↦ w t s) z :=
      iteratedDeriv2_fin1_eq (w t) z
    rw [beamHamiltonian_def, beamPotH, jet2Eval_fst, jet2Eval_snd_fst, jet2Eval_snd_snd_snd,
      jet2Eval_fst, jet2Eval_snd_snd_snd, beamState_apply_one,
      iteratedDeriv2_apply_of_contDiffAt hx_at 0, hwv2]
    simp only [beamState_apply_zero]
    field_simp [hκz]
  have hsum0 : HasDerivAt (fun t ↦
      (∫ z in (0 : ℝ)..L, (1 / 2 : ℝ) * κ z * (deriv (fun τ ↦ w τ z) t) ^ 2) +
        hamiltonianFunctional (beamPotH Θ) (wv t) 0 L) _ t₀ :=
    hkin.add hpot
  have hsum : HasDerivAt
      (fun t ↦ hamiltonianFunctional (beamHamiltonian κ Θ) (beamState κ w t) 0 L) _ t₀ :=
    hsum0.congr_of_eventuallyEq hsplit
  refine hsum.congr_deriv ?_
  have hb_zero := (hasZeroBoundaryExchangeAt_iff (beamHamiltonian κ Θ) (beamState κ w) t₀ 0 L).mp hb
  have hx_t0 := contDiffOn_beamState_spatial hI_t hκ_cd hw ht₀
  have h0_I : (0 : ℝ) ∈ I_z := hIcc ⟨le_rfl, hL⟩
  have hL_I : L ∈ I_z := hIcc ⟨hL, le_rfl⟩
  have hbp0 := boundaryOp_beamPotH_eq (κ := κ) (Θ := Θ)
    (hx_t0.contDiffAt (hI_z.mem_nhds h0_I)) (Eventually.of_forall fun _ ↦ rfl)
  have hbpL := boundaryOp_beamPotH_eq (κ := κ) (Θ := Θ)
    (hx_t0.contDiffAt (hI_z.mem_nhds hL_I)) (Eventually.of_forall fun _ ↦ rfl)
  have h_dt_0 : deriv (fun τ ↦ beamState κ w τ 0) t₀ 0 = deriv (fun τ ↦ w τ 0) t₀ := by
    rw [(hasDerivAt_beamState_time (κ := κ) hI_t hI_z hw ht₀ h0_I).deriv]; simp
  have h_dt_L : deriv (fun τ ↦ beamState κ w τ L) t₀ 0 = deriv (fun τ ↦ w τ L) t₀ := by
    rw [(hasDerivAt_beamState_time (κ := κ) hI_t hI_z hw ht₀ hL_I).deriv]; simp
  have hdtz0 := deriv_deriv_beamState_zero hI_t hI_z ht₀ h0_I (hκ.differentiable (by norm_num) 0) hw
  have hdtzL := deriv_deriv_beamState_zero hI_t hI_z ht₀ hL_I (hκ.differentiable (by norm_num) L) hw
  have hdwv : ∀ b, deriv (fun τ ↦ wv τ b) t₀ 0 = deriv (fun τ ↦ w τ b) t₀ := fun b ↦
    congrFun (congrFun (deriv_fin1_const fun τ ↦ w τ b) t₀) 0
  have hdwvz : ∀ b, deriv (fun ζ ↦ deriv (fun τ ↦ wv τ ζ) t₀) b 0 =
      deriv (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t₀) b := fun b ↦ by
    have heq : (fun ζ ↦ deriv (fun τ ↦ wv τ ζ) t₀) =
        fun ζ (_ : Fin 1) ↦ deriv (fun τ ↦ w τ ζ) t₀ := funext fun ζ ↦ by
      dsimp only [wv]; exact congrFun (deriv_fin1_const fun τ ↦ w τ ζ) t₀
    rw [heq, deriv_fin1_const]
  have hb1_0 : deriv (fun τ ↦ wv τ 0) t₀ ⬝ᵥ boundaryOp1 (beamPotH Θ) (wv t₀) 0 = 0 := by
    have h := hb_zero.1
    rw [dotProduct, Fin.sum_univ_two, boundaryOp1_beamHamiltonian_one, mul_zero, add_zero,
      h_dt_0, ← hbp0.1] at h
    rw [dotProduct, Fin.sum_univ_one, hdwv 0]; exact h
  have hb1_L : deriv (fun τ ↦ wv τ L) t₀ ⬝ᵥ boundaryOp1 (beamPotH Θ) (wv t₀) L = 0 := by
    have h := hb_zero.2.1
    rw [dotProduct, Fin.sum_univ_two, boundaryOp1_beamHamiltonian_one, mul_zero, add_zero,
      h_dt_L, ← hbpL.1] at h
    rw [dotProduct, Fin.sum_univ_one, hdwv L]; exact h
  have hb2_0 : deriv (fun ζ ↦ deriv (fun τ ↦ wv τ ζ) t₀) 0 ⬝ᵥ
      boundaryOp2 (beamPotH Θ) (wv t₀) 0 = 0 := by
    have h := hb_zero.2.2.1
    rw [dotProduct, Fin.sum_univ_two, boundaryOp2_beamHamiltonian_one, mul_zero, add_zero,
      hdtz0, ← hbp0.2] at h
    rw [dotProduct, Fin.sum_univ_one, hdwvz 0]; exact h
  have hb2_L : deriv (fun ζ ↦ deriv (fun τ ↦ wv τ ζ) t₀) L ⬝ᵥ
      boundaryOp2 (beamPotH Θ) (wv t₀) L = 0 := by
    have h := hb_zero.2.2.2
    rw [dotProduct, Fin.sum_univ_two, boundaryOp2_beamHamiltonian_one, mul_zero, add_zero,
      hdtzL, ← hbpL.2] at h
    rw [dotProduct, Fin.sum_univ_one, hdwvz L]; exact h
  simp only [hb1_L, hb2_L, hb1_0, hb2_0, add_zero, sub_zero]
  have hK_int : IntervalIntegrable
      (fun z ↦ deriv (fun τ ↦ w τ z) t₀ * (κ z * iteratedDeriv 2 (fun τ ↦ w τ z) t₀))
      volume 0 L := by
    have hwt_cd := contDiffOn_uncurry_deriv_left (k := 3) hI_t hw
    have hwt_cd' : ContDiffOn ℝ (2 + 1 : ℕ∞ω)
        (Function.uncurry fun t z ↦ deriv (fun τ ↦ w τ z) t) (I_t ×ˢ I_z) := by
      simpa only [show (2 + 1 : ℕ∞ω) = 3 by norm_num] using hwt_cd
    have hwtt_cd : ContDiffOn ℝ 2
        (Function.uncurry fun t z ↦ iteratedDeriv 2 (fun τ ↦ w τ z) t) (I_t ×ˢ I_z) := by
      have heq : (Function.uncurry fun t z ↦ iteratedDeriv 2 (fun τ ↦ w τ z) t) =
          Function.uncurry fun t z ↦ deriv (fun τ ↦ deriv (fun s ↦ w s z) τ) t := by
        ext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, iteratedDeriv_two_eq]
      rw [heq]; exact contDiffOn_uncurry_deriv_left (k := 2) hI_t hwt_cd'
    have h1 := (hwt_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hz ↦ ⟨ht₀, hIcc hz⟩)
    have h2 := (hwtt_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hz ↦ ⟨ht₀, hIcc hz⟩)
    rw [← uIcc_of_le hL] at h1 h2
    exact (h1.mul ((hκ.continuous.continuousOn).mul h2)).intervalIntegrable
  have hP_int : IntervalIntegrable
      (fun z ↦ deriv (fun τ ↦ wv τ z) t₀ ⬝ᵥ variationalDeriv2 (beamPotH Θ) (wv t₀) z)
      volume 0 L := by
    have hvd := continuousOn_variationalDeriv2 hI_z (contDiff_beamPotH hΘ)
      (hwv_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨ht₀, hz⟩)
    have hwt := (contDiffOn_uncurry_deriv_left (k := 3) hI_t hwv_cd).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hz ↦ ⟨ht₀, hz⟩
    rw [← uIcc_of_le hL] at hIcc
    refine (continuousOn_finsetSum Finset.univ fun α _ ↦ ?_).intervalIntegrable
    exact (((continuous_apply α).comp_continuousOn (hwt.mono hIcc)).mul
      ((continuous_apply α).comp_continuousOn (hvd.mono hIcc)))
  rw [← intervalIntegral.integral_add hK_int hP_int]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  have hz_I : z ∈ I_z := hIcc (by rwa [uIcc_of_le hL] at hz)
  have hvd_eq : variationalDeriv2 (beamPotH Θ) (wv t₀) z 0 =
      variationalDeriv2 (beamHamiltonian κ Θ) (beamState κ w t₀) z 0 :=
    variationalDeriv2_beamPotH_eq (κ := κ) (Θ := Θ) (w := w t₀)
      (hx_t0.contDiffAt (hI_z.mem_nhds hz_I)) (Eventually.of_forall fun _ ↦ rfl)
  have htraj_z := htraj.hasDerivAt ht₀ hz_I
  have hder_z := hasDerivAt_beamState_time (κ := κ) hI_t hI_z hw ht₀ hz_I
  have h_mom := congrFun (htraj_z.unique hder_z) 1
  rw [pdePhRhs_apply] at h_mom
  simp only [beamJ_def, beamR_def, beamG_def, jet4Eval_fst, beamInputGain_def, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, sub_zero,
    neg_mul, one_mul, zero_mul, add_zero, Fin.sum_univ_one, Matrix.cons_val_fin_one] at h_mom
  rw [dotProduct, Fin.sum_univ_one, hdwv z, hvd_eq, ← h_mom, beamInputGain_def]
  ring

/-! ### 6. Non-vacuity witness on an admissible clamped-free piezo beam -/

private noncomputable def witnessPhi (z : ℝ) : ℝ := z ^ 4 - 4 * z ^ 3 + 6 * z ^ 2

private lemma witnessPhi_derivs :
    (deriv witnessPhi = fun z ↦ 4 * z ^ 3 - 12 * z ^ 2 + 12 * z) ∧
      (iteratedDeriv 2 witnessPhi = fun z ↦ 12 * z ^ 2 - 24 * z + 12) ∧
      (iteratedDeriv 3 witnessPhi = fun z ↦ 24 * z - 24) ∧
      (iteratedDeriv 4 witnessPhi = fun _ ↦ 24) := by
  have hd1 : deriv witnessPhi = fun z ↦ 4 * z ^ 3 - 12 * z ^ 2 + 12 * z := funext fun z ↦ by
    refine (((((hasDerivAt_pow 4 z).sub ((hasDerivAt_pow 3 z).const_mul 4)).add
      ((hasDerivAt_pow 2 z).const_mul 6)).congr_deriv ?_)).deriv
    ring
  have hd2 : iteratedDeriv 2 witnessPhi = fun z ↦ 12 * z ^ 2 - 24 * z + 12 := funext fun z ↦ by
    rw [iteratedDeriv_two_eq, hd1]
    refine ((((((hasDerivAt_pow 3 z).const_mul 4).sub ((hasDerivAt_pow 2 z).const_mul 12)).add
      ((hasDerivAt_id z).const_mul 12)).congr_deriv ?_)).deriv
    ring
  have hd3 : iteratedDeriv 3 witnessPhi = fun z ↦ 24 * z - 24 := funext fun z ↦ by
    rw [iteratedDeriv_succ, hd2]
    refine ((((((hasDerivAt_pow 2 z).const_mul 12).sub ((hasDerivAt_id z).const_mul 24)).add_const
      12).congr_deriv ?_)).deriv
    ring
  have hd4 : iteratedDeriv 4 witnessPhi = fun _ ↦ 24 := funext fun z ↦ by
    rw [iteratedDeriv_succ, hd3]
    refine ((((hasDerivAt_id z).const_mul 24).sub_const 24).congr_deriv ?_).deriv
    ring
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma witnessGamma_deriv2 (z : ℝ) :
    iteratedDeriv 2 (fun ζ ↦ -6 * ζ ^ 2 + (1 / 4 : ℝ) * ζ ^ 4 - (1 / 10 : ℝ) * ζ ^ 5 +
        (1 / 60 : ℝ) * ζ ^ 6) z =
      -12 + 3 * z ^ 2 - 2 * z ^ 3 + (1 / 2 : ℝ) * z ^ 4 := by
  have hd1 : deriv (fun ζ ↦ -6 * ζ ^ 2 + (1 / 4 : ℝ) * ζ ^ 4 - (1 / 10 : ℝ) * ζ ^ 5 +
      (1 / 60 : ℝ) * ζ ^ 6) =
      fun ζ ↦ -12 * ζ + ζ ^ 3 - (1 / 2 : ℝ) * ζ ^ 4 + (1 / 10 : ℝ) * ζ ^ 5 := funext fun ζ ↦ by
    refine (((((((hasDerivAt_pow 2 ζ).const_mul (-6 : ℝ)).add
      ((hasDerivAt_pow 4 ζ).const_mul (1 / 4 : ℝ))).sub
      ((hasDerivAt_pow 5 ζ).const_mul (1 / 10 : ℝ))).add
      ((hasDerivAt_pow 6 ζ).const_mul (1 / 60 : ℝ))).congr_deriv ?_)).deriv
    ring
  rw [iteratedDeriv_two_eq, hd1]
  refine (((((((hasDerivAt_id z).const_mul (-12 : ℝ)).add (hasDerivAt_pow 3 z)).sub
    ((hasDerivAt_pow 4 z).const_mul (1 / 2 : ℝ))).add
    ((hasDerivAt_pow 5 z).const_mul (1 / 10 : ℝ))).congr_deriv ?_)).deriv
  ring

/-- Non-vacuity witness on `[0, 1]`: `PiezoBeamParams.unitParams` with `piezoSpatialSmooth` gives
strictly positive mass density and stiffness; and the nonzero clamped-free deflection
`w(t, z) = sin(t) (z⁴ - 4 z³ + 6 z²)` satisfies the beam PDE (Eq. (13)), pH trajectory
(Eq. (15)), zero boundary power exchange (Eq. (14)), and Eq. (16) power balance. -/
theorem nonvacuity_piezoBeam_witness (t₀ z₀ : ℝ) :
    let P : PiezoBeamParams :=
      { L := 1, E := 1, I := 1, ρb := 1, Ab := 1, ρp := 0, Ap := 0, Θp := 0, Δp := 1,
        zp := 0.2, Lp := 0.2, σ := 1 }
    let Γ : ℝ → ℝ := fun z ↦
      -6 * z ^ 2 + (1 / 4 : ℝ) * z ^ 4 - (1 / 10 : ℝ) * z ^ 5 + (1 / 60 : ℝ) * z ^ 6
    let w : ℝ → ℝ → ℝ := fun t z ↦ Real.sin t * (z ^ 4 - 4 * z ^ 3 + 6 * z ^ 2)
    let u : ℝ → ℝ := fun t ↦ Real.sin t
    PiezoBeamParams.unitParams.IsAdmissible ∧
      0 < beamMassDensity PiezoBeamParams.unitParams
        (piezoSpatialSmooth PiezoBeamParams.unitParams.zp PiezoBeamParams.unitParams.Lp
          PiezoBeamParams.unitParams.σ) z₀ ∧
      0 < beamStiffness PiezoBeamParams.unitParams
        (piezoSpatialSmooth PiezoBeamParams.unitParams.zp PiezoBeamParams.unitParams.Lp
          PiezoBeamParams.unitParams.σ) z₀ ∧
      P.IsAdmissible ∧ IsSkewSymmOp beamJ ∧ IsPosSemidefOp beamR ∧
      w (Real.pi / 2) 1 ≠ 0 ∧
      (∀ t z : ℝ, eulerLagrange2ST (beamLagrangian P Γ u) w t z = 0) ∧
      IsPdePhTrajectoryOn beamJ beamR (beamG P.Δp Γ)
        (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
        (beamState (beamMassDensity P Γ) w) (fun t ↦ ![u t]) univ univ ∧
      HasZeroBoundaryExchangeAt
        (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
        (beamState (beamMassDensity P Γ) w) t₀ 0 P.L ∧
      HasDerivAt
        (fun t ↦ hamiltonianFunctional
          (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
          (beamState (beamMassDensity P Γ) w t) 0 P.L)
        (∫ z in (0 : ℝ)..P.L,
          beamInputGain P.Δp Γ z * deriv (fun τ ↦ w τ z) t₀ * u t₀) t₀ := by
  intro P Γ w u
  have hU_adm := PiezoBeamParams.unitParams_isAdmissible
  have hΓ_sm_pos : 0 < piezoSpatialSmooth PiezoBeamParams.unitParams.zp
      PiezoBeamParams.unitParams.Lp PiezoBeamParams.unitParams.σ z₀ :=
    piezoSpatialSmooth_pos (by norm_num [PiezoBeamParams.unitParams_def])
      (by norm_num [PiezoBeamParams.unitParams_def]) z₀
  have hP_adm : P.IsAdmissible := by norm_num [P]
  have hnz : w (Real.pi / 2) 1 ≠ 0 := by norm_num [w]
  have hκ_eq : beamMassDensity P Γ = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ by norm_num [beamMassDensity_def, P]
  have hΘ_eq : beamStiffness P Γ = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ by norm_num [beamStiffness_def, P]
  have hw_eq : w = fun t z ↦ Real.sin t * witnessPhi z := rfl
  have hΓ_cd : ContDiff ℝ 3 Γ :=
    (((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))).sub
      (contDiff_const.mul (contDiff_id.pow 5))).add (contDiff_const.mul (contDiff_id.pow 6))
  have hw_cd : ContDiff ℝ 4 (Function.uncurry w) := by
    have hp : ContDiff ℝ 4 witnessPhi :=
      ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 3))).add
        (contDiff_const.mul (contDiff_id.pow 2))
    exact (Real.contDiff_sin.comp contDiff_fst).mul (hp.comp contDiff_snd)
  have hdt_w : ∀ t z, deriv (fun τ ↦ w τ z) t = Real.cos t * witnessPhi z := fun t z ↦
    ((Real.hasDerivAt_sin t).mul_const (witnessPhi z)).deriv
  have hdtt_w : ∀ t z, iteratedDeriv 2 (fun τ ↦ w τ z) t = -Real.sin t * witnessPhi z :=
    fun t z ↦ by
      rw [iteratedDeriv_two_eq, show (deriv fun τ ↦ w τ z) =
        fun τ ↦ Real.cos τ * witnessPhi z from funext fun τ ↦ hdt_w τ z]
      exact (((Real.hasDerivAt_cos t).mul_const (witnessPhi z)).congr_deriv (by ring)).deriv
  have hd_space : ∀ t,
      (deriv (w t) = fun z ↦ Real.sin t * deriv witnessPhi z) ∧
      (iteratedDeriv 2 (w t) = fun z ↦ Real.sin t * iteratedDeriv 2 witnessPhi z) ∧
      (iteratedDeriv 3 (w t) = fun z ↦ Real.sin t * iteratedDeriv 3 witnessPhi z) ∧
      (iteratedDeriv 4 (w t) = fun z ↦ Real.sin t * iteratedDeriv 4 witnessPhi z) :=
    fun t ↦ by
      have h1 : deriv (w t) = fun z ↦ Real.sin t * deriv witnessPhi z := funext fun z ↦ by
        rw [hw_eq]; exact deriv_const_mul_field (Real.sin t)
      have h2 : iteratedDeriv 2 (w t) = fun z ↦ Real.sin t * iteratedDeriv 2 witnessPhi z :=
        funext fun z ↦ by rw [iteratedDeriv_two_eq, h1, deriv_const_mul_field, iteratedDeriv_two_eq]
      have h3 : iteratedDeriv 3 (w t) = fun z ↦ Real.sin t * iteratedDeriv 3 witnessPhi z :=
        funext fun z ↦ by
          rw [iteratedDeriv_succ (n := 2), h2, deriv_const_mul_field,
            ← iteratedDeriv_succ (n := 2)]
      have h4 : iteratedDeriv 4 (w t) = fun z ↦ Real.sin t * iteratedDeriv 4 witnessPhi z :=
        funext fun z ↦ by
          rw [iteratedDeriv_succ (n := 3), h3, deriv_const_mul_field,
            ← iteratedDeriv_succ (n := 3)]
      exact ⟨h1, h2, h3, h4⟩
  have hpde : ∀ t z : ℝ, eulerLagrange2ST (beamLagrangian P Γ u) w t z = 0 := fun t z ↦ by
    have hwt_cd : ContDiffAt ℝ 4 (w t) z :=
      hw_cd.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
    rw [eulerLagrange2ST_beamLagrangian_eq ((hΓ_cd.of_le (by norm_num)).contDiffAt) hwt_cd,
      hκ_eq, hΘ_eq, hdtt_w, (hd_space t).2.2.2, witnessPhi_derivs.2.2.2, witnessGamma_deriv2]
    simp only [P, u, mul_zero, zero_mul, add_zero]
    dsimp [witnessPhi]; ring
  have htraj := (isPdePhTrajectoryOn_beam_iff_pde isOpen_univ isOpen_univ
    (fun z _ ↦ by rw [hκ_eq]; exact one_ne_zero) ((hΓ_cd.of_le (by norm_num)).contDiffOn)
    hw_cd.contDiffOn).mpr fun t _ z _ ↦ hpde t z
  have hκ_cd := contDiff_beamMassDensity P hΓ_cd
  have hΘ_cd := contDiff_beamStiffness P hΓ_cd
  have hbd : HasZeroBoundaryExchangeAt
      (beamHamiltonian (beamMassDensity P Γ) (beamStiffness P Γ))
      (beamState (beamMassDensity P Γ) w) t₀ 0 P.L := by
    refine hasZeroBoundaryExchangeAt_beam_clamped_free isOpen_univ isOpen_univ (mem_univ t₀)
      (mem_univ _) (mem_univ _) (hκ_cd.of_le (by norm_num)).contDiffOn
      (hΘ_cd.differentiable (by norm_num) _) hw_cd.contDiffOn ?_ ?_ ?_ ?_
    · rw [hdt_w]; simp [witnessPhi]
    · have heq : (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t₀) = fun ζ ↦ Real.cos t₀ * witnessPhi ζ :=
        funext fun ζ ↦ hdt_w t₀ ζ
      rw [heq, deriv_const_mul_field, witnessPhi_derivs.1]; norm_num
    · rw [(hd_space t₀).2.1, witnessPhi_derivs.2.1]; norm_num [P]
    · rw [(hd_space t₀).2.2.1, witnessPhi_derivs.2.2.1]; norm_num [P]
  have hpow := hasDerivAt_hamiltonianFunctional_beam isOpen_univ isOpen_univ (mem_univ t₀)
    (by norm_num [P]) (subset_univ _) hκ_cd (fun z _ ↦ by rw [hκ_eq]; exact one_ne_zero)
    hΘ_cd hw_cd.contDiffOn htraj hbd
  exact ⟨hU_adm, beamMassDensity_pos_of_nonneg hU_adm hΓ_sm_pos.le,
    beamStiffness_pos_of_nonneg hU_adm hΓ_sm_pos.le, hP_adm, isSkewSymmOp_beamJ,
    isPosSemidefOp_beamR, hnz, hpde, htraj, hbd, hpow⟩

end Papers.arxiv_1811_09672
