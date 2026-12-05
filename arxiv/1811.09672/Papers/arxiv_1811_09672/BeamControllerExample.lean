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

public import Papers.arxiv_1811_09672.CasimirInvariants
public import Papers.arxiv_1811_09672.EulerBernoulliBeam

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Piecewise

/-!
# Example 2: Energy-Casimir Controller for the Piezo-Actuated Euler-Bernoulli Beam

Formalizes Example 2 (`ex:Controler_Beam_Piezo`, Eqs. (23)–(24), lines 648–720) of Malzer,
Rams, and Schöberl (`arXiv:1811.09672v1`):

- Desired equilibrium deflection $w^d$ (Eq. (23), `eq:equilibrium_piezo_beam`, fixing the minor
  third-branch typo $z_p^1 + L_p \le z_p^1 \le L$ to $z_p^1 + L_p \le z^1$).
- Three-state finite-dimensional port-Hamiltonian controller $(J_c, R_c, G_c, K = 1)$.
- Casimir density $\mathcal{C}^1 = -g(z^1) w$, verifying all four Proposition 1 conditions
  (Eqs. (21a)–(21d)) and yielding $x_c^1(t) = \int_0^L g(z^1) w(t, z^1)\,\mathrm{d}z^1$.
- Controller Hamiltonian $H_c$ with equilibrium holding term $u_s / c_1$, exact closed-loop
  energy derivative Eq. (24) (`eq:H_cl_p_Piezo`), and Lyapunov non-increase.
- Numerical Example 2 parameter admissibility and an exact rational PDE-ODE closed-loop trajectory
  witness exhibiting the Casimir relation and strict closed-loop energy decay.

## Main declarations

- `Papers.arxiv_1811_09672.beamDesiredDeflection`,
  `Papers.arxiv_1811_09672.beamDesiredDeflection_literal_third_branch_empty`,
  `Papers.arxiv_1811_09672.beamDesiredCtrlState1`: Eq. (23) target equilibrium and $x_c^{1,d}$.
- `Papers.arxiv_1811_09672.beamCtrl3J`, `Papers.arxiv_1811_09672.beamCtrl3R`,
  `Papers.arxiv_1811_09672.beamCtrl3G`, `Papers.arxiv_1811_09672.beamCtrl3K`,
  `Papers.arxiv_1811_09672.beamCtrl3M`, `Papers.arxiv_1811_09672.beamCtrl3Rsub`:
  3-state controller matrices and positivity characterizations.
- `Papers.arxiv_1811_09672.beamCasimirDensity`,
  `Papers.arxiv_1811_09672.hasDerivAt_beamCasimir_eq_zero`,
  `Papers.arxiv_1811_09672.beamCtrl3_state0_eq_integral`: Proposition 1 verification and
  Casimir integral relation.
- `Papers.arxiv_1811_09672.beamCtrl3H`, `Papers.arxiv_1811_09672.beamCtrl3GradH`,
  `Papers.arxiv_1811_09672.hasDerivAt_closedLoopHamiltonian_beamCtrl3`,
  `Papers.arxiv_1811_09672.closedLoopHamiltonian_beamCtrl3_antitoneOn`: controller Hamiltonian,
  Eq. (24) dissipation rate, and closed-loop energy non-increase.
- `Papers.arxiv_1811_09672.example2_params_admissible`,
  `Papers.arxiv_1811_09672.nonvacuity_example2_closedLoop_witness`: Example 2 numerical
  admissibility and concrete closed-loop PDE-ODE trajectory witness.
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

private lemma contDiff_iteratedDeriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} {f : ℝ → F} (hf : ContDiff ℝ (k + 2) f) :
    ContDiff ℝ k (iteratedDeriv 2 f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_iteratedDeriv2 hf.contDiffAt

private lemma contDiffOn_uncurry_deriv_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {g : ℝ → ℝ → E} {I_t I_z : Set ℝ} (hI_t : IsOpen I_t)
    (hg : ContDiffOn ℝ (k + 1) (Function.uncurry g) (I_t ×ˢ I_z)) :
    ContDiffOn ℝ k (Function.uncurry fun t z ↦ deriv (fun τ ↦ g τ z) t) (I_t ×ˢ I_z) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp_contDiffOn (hg.fderiv_left hI_t)

private lemma mem_frontier_lt_eq {c z : ℝ} (hz : z ∈ frontier {x : ℝ | x < c}) : z = c := by
  have h1 : z ≤ c := by
    have hcl : closure {x : ℝ | x < c} ⊆ Iic c :=
      isClosed_Iic.closure_subset_iff.mpr fun _ hx ↦ le_of_lt hx
    exact hcl hz.1
  have h2 : c ≤ z := by
    have hint : interior {x : ℝ | x < c} = Iio c := isOpen_Iio.interior_eq
    have hnot : z ∉ Iio c := by simpa [hint] using hz.2
    exact not_lt.mp hnot
  exact le_antisymm h1 h2

/-! ### 1. Desired equilibrium deflection (Eq. (23)) -/

/-- Desired equilibrium beam deflection `w^d` (Eq. (23), `eq:equilibrium_piezo_beam`,
lines 652–658), with repaired third-branch guard `z_p^1 + L_p ≤ z`. -/
noncomputable def beamDesiredDeflection (zp Lp a b z : ℝ) : ℝ :=
  if z < zp then 0
  else if z < zp + Lp then a * (z - zp) ^ 2
  else b * (z - zp - Lp) + a * Lp ^ 2

theorem beamDesiredDeflection_def (zp Lp a b z : ℝ) :
    beamDesiredDeflection zp Lp a b z =
      if z < zp then 0
      else if z < zp + Lp then a * (z - zp) ^ 2
      else b * (z - zp - Lp) + a * Lp ^ 2 := by rfl

theorem beamDesiredDeflection_eq_zero_of_lt {zp Lp a b z : ℝ} (hz : z < zp) :
    beamDesiredDeflection zp Lp a b z = 0 := by
  simp [beamDesiredDeflection_def, hz]

theorem beamDesiredDeflection_eq_quad_of_mem {zp Lp a b z : ℝ} (hz1 : zp ≤ z)
    (hz2 : z < zp + Lp) :
    beamDesiredDeflection zp Lp a b z = a * (z - zp) ^ 2 := by
  simp [beamDesiredDeflection_def, not_lt.mpr hz1, hz2]

theorem beamDesiredDeflection_eq_linear_of_ge {zp Lp a b z : ℝ} (hLp : 0 ≤ Lp)
    (hz : zp + Lp ≤ z) :
    beamDesiredDeflection zp Lp a b z = b * (z - zp - Lp) + a * Lp ^ 2 := by
  have hz1 : ¬ z < zp := not_lt.mpr (by linarith)
  have hz2 : ¬ z < zp + Lp := not_lt.mpr hz
  simp [beamDesiredDeflection_def, hz1, hz2]

/-- Refutation of the literal third-branch guard `z_p^1 + L_p ≤ z_p^1 ≤ L` in Eq. (23)
(`eq:equilibrium_piezo_beam`, `In_Domain_Malzer_ArXiv.tex:656`): for every admissible
`PiezoBeamParams`, the literal guard is vacuous whereas the repaired third branch is nonempty. -/
theorem beamDesiredDeflection_literal_third_branch_empty {P : PiezoBeamParams}
    (hP : P.IsAdmissible) (a b : ℝ) :
    ¬ (P.zp + P.Lp ≤ P.zp ∧ P.zp ≤ P.L) ∧
      ∃ z : ℝ, P.zp + P.Lp ≤ z ∧ z ≤ P.L ∧
        beamDesiredDeflection P.zp P.Lp a b z = b * (z - P.zp - P.Lp) + a * P.Lp ^ 2 := by
  rcases (PiezoBeamParams.isAdmissible_iff P).mp hP with ⟨_, _, _, _, _, _, _, _, _, hLp, hL, _⟩
  refine ⟨fun ⟨hle, _⟩ ↦ by linarith, (P.zp + P.Lp + P.L) / 2, by linarith, by linarith,
    beamDesiredDeflection_eq_linear_of_ge hLp.le (by linarith)⟩

/-- Global continuity of `beamDesiredDeflection` for `0 ≤ Lp`. -/
theorem continuous_beamDesiredDeflection {zp Lp a b : ℝ} (hLp : 0 ≤ Lp) :
    Continuous (beamDesiredDeflection zp Lp a b) := by
  let g : ℝ → ℝ := fun z ↦
    if z < zp + Lp then a * (z - zp) ^ 2 else b * (z - zp - Lp) + a * Lp ^ 2
  have hg1 : Continuous fun z ↦ a * (z - zp) ^ 2 :=
    continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
  have hg2 : Continuous fun z ↦ b * (z - zp - Lp) + a * Lp ^ 2 :=
    (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)).add
      continuous_const
  have hg : Continuous g := Continuous.if (fun z hz ↦ by
    rw [mem_frontier_lt_eq hz]
    ring) hg1 hg2
  refine Continuous.if (fun z hz ↦ ?_) continuous_const hg
  rw [mem_frontier_lt_eq hz]
  show 0 = if zp < zp + Lp then a * (zp - zp) ^ 2 else b * (zp - zp - Lp) + a * Lp ^ 2
  by_cases hpos : zp < zp + Lp
  · simp [hpos]
  · have hLp0 : Lp = 0 := by linarith
    simp [hLp0]

theorem beamDesiredDeflection_zero_at_zero {zp Lp a b : ℝ} (hzp : 0 < zp) :
    beamDesiredDeflection zp Lp a b 0 = 0 :=
  beamDesiredDeflection_eq_zero_of_lt hzp

theorem hasDerivAt_beamDesiredDeflection_zero {zp Lp a b : ℝ} (hzp : 0 < zp) :
    HasDerivAt (beamDesiredDeflection zp Lp a b) 0 0 := by
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hzp] with z hz
  exact beamDesiredDeflection_eq_zero_of_lt hz

/-- When `0 < Lp` and `b = 2 * a * Lp`, `beamDesiredDeflection` is everywhere differentiable
(`C¹`). -/
theorem hasDerivAt_beamDesiredDeflection_of_c1 {zp Lp a b : ℝ} (hLp : 0 < Lp)
    (hb : b = 2 * a * Lp) (z : ℝ) :
    HasDerivAt (beamDesiredDeflection zp Lp a b)
      (if z < zp then 0 else if z < zp + Lp then 2 * a * (z - zp) else b) z := by
  have hd_quad : ∀ ζ, HasDerivAt (fun w ↦ a * (w - zp) ^ 2) (2 * a * (ζ - zp)) ζ := fun ζ ↦ by
    refine (((((hasDerivAt_id ζ).sub_const zp).pow 2).const_mul a)).congr_deriv ?_
    simp only [id_eq]; ring
  have hd_lin : ∀ ζ, HasDerivAt (fun w ↦ b * (w - zp - Lp) + a * Lp ^ 2) b ζ := fun ζ ↦ by
    refine (((((hasDerivAt_id ζ).sub_const zp).sub_const Lp).const_mul b).add_const
      _).congr_deriv ?_
    ring
  rcases lt_trichotomy z zp with hlt | hzp | hgt
  · simp only [hlt, ↓reduceIte]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with w hw
    exact beamDesiredDeflection_eq_zero_of_lt hw
  · rw [hzp]
    simp only [lt_irrefl, ↓reduceIte, show zp < zp + Lp by linarith, sub_self, mul_zero]
    have hL : HasDerivWithinAt (beamDesiredDeflection zp Lp a b) 0 (Iic zp) zp := by
      refine ((hasDerivAt_const zp (0 : ℝ)).hasDerivWithinAt).congr (fun w hw ↦ ?_) ?_
      · rcases eq_or_lt_of_le (mem_Iic.mp hw) with rfl | hwlt
        · rw [beamDesiredDeflection_eq_quad_of_mem le_rfl (by linarith)]; ring
        · exact beamDesiredDeflection_eq_zero_of_lt hwlt
      · rw [beamDesiredDeflection_eq_quad_of_mem le_rfl (by linarith)]; ring
    have hR : HasDerivWithinAt (beamDesiredDeflection zp Lp a b) 0 (Ici zp) zp := by
      have hd0 : HasDerivAt (fun w ↦ a * (w - zp) ^ 2) 0 zp := by
        simpa only [sub_self, mul_zero] using hd_quad zp
      refine hd0.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : zp < zp + Lp)),
          self_mem_nhdsWithin] with w hw1 hw2
        exact beamDesiredDeflection_eq_quad_of_mem hw2 hw1
      · rw [beamDesiredDeflection_eq_quad_of_mem le_rfl (by linarith)]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hL.union hR
  · rcases lt_trichotomy z (zp + Lp) with hlt2 | hzp2 | hgt2
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, hlt2]
      refine (hd_quad z).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt, Iio_mem_nhds hlt2] with w hw1 hw2
      exact beamDesiredDeflection_eq_quad_of_mem hw1.le hw2
    · subst hzp2
      simp only [not_lt.mpr hgt.le, ↓reduceIte, lt_irrefl]
      have hL :
          HasDerivWithinAt (beamDesiredDeflection zp Lp a b) b (Iic (zp + Lp)) (zp + Lp) := by
        have hd_at : HasDerivAt (fun w ↦ a * (w - zp) ^ 2) b (zp + Lp) := by
          simpa only [add_sub_cancel_left, hb] using hd_quad (zp + Lp)
        refine hd_at.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt),
            self_mem_nhdsWithin] with w hw1 hw2
          rcases eq_or_lt_of_le hw2 with rfl | hwlt
          · rw [beamDesiredDeflection_eq_linear_of_ge hLp.le le_rfl]; ring
          · exact beamDesiredDeflection_eq_quad_of_mem hw1.le hwlt
        · rw [beamDesiredDeflection_eq_linear_of_ge hLp.le le_rfl]; ring
      have hR :
          HasDerivWithinAt (beamDesiredDeflection zp Lp a b) b (Ici (zp + Lp)) (zp + Lp) := by
        refine (hd_lin (zp + Lp)).hasDerivWithinAt.congr (fun w hw ↦ ?_) ?_
        · exact beamDesiredDeflection_eq_linear_of_ge hLp.le hw
        · exact beamDesiredDeflection_eq_linear_of_ge hLp.le le_rfl
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hL.union hR
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, not_lt.mpr hgt2.le]
      refine (hd_lin z).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with w hw
      exact beamDesiredDeflection_eq_linear_of_ge hLp.le hw.le

/-- Beyond the patch (`zp + Lp < z`), `w^d` is affine so its second and third derivatives vanish
(free-end moment/shear compatibility). -/
theorem iteratedDeriv2_beamDesiredDeflection_eq_zero_of_gt {zp Lp a b z : ℝ} (hLp : 0 ≤ Lp)
    (hz : zp + Lp < z) :
    iteratedDeriv 2 (beamDesiredDeflection zp Lp a b) z = 0 ∧
      iteratedDeriv 3 (beamDesiredDeflection zp Lp a b) z = 0 := by
  have hev : beamDesiredDeflection zp Lp a b =ᶠ[𝓝 z]
      fun ζ ↦ b * (ζ - zp - Lp) + a * Lp ^ 2 := by
    filter_upwards [Ioi_mem_nhds hz] with ζ hζ
    exact beamDesiredDeflection_eq_linear_of_ge hLp hζ.le
  have hd1 : deriv (fun ζ ↦ b * (ζ - zp - Lp) + a * Lp ^ 2) = fun _ ↦ b := funext fun ζ ↦ by
    refine (((((hasDerivAt_id ζ).sub_const zp).sub_const Lp).const_mul b).add_const
      _).deriv.trans ?_
    ring
  have hd2 : iteratedDeriv 2 (fun ζ ↦ b * (ζ - zp - Lp) + a * Lp ^ 2) = fun _ ↦ 0 := by
    rw [iteratedDeriv_two_eq, hd1, deriv_const']
  have hd3 : iteratedDeriv 3 (fun ζ ↦ b * (ζ - zp - Lp) + a * Lp ^ 2) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, hd2, deriv_const']
  refine ⟨?_, ?_⟩
  · rw [hev.iteratedDeriv_eq 2, hd2]
  · rw [hev.iteratedDeriv_eq 3, hd3]

/-- Desired equilibrium controller state `x_c^{1,d} = ∫_0^L g(z) w^d(z) dz` (line 692). -/
noncomputable def beamDesiredCtrlState1 (Δp : ℝ) (Γ : ℝ → ℝ) (zp Lp a b L : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * beamDesiredDeflection zp Lp a b z

theorem beamDesiredCtrlState1_def (Δp : ℝ) (Γ : ℝ → ℝ) (zp Lp a b L : ℝ) :
    beamDesiredCtrlState1 Δp Γ zp Lp a b L =
      ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * beamDesiredDeflection zp Lp a b z := by rfl

/-! ### 2. Three-state controller interconnection, damping, input, and shaping matrices -/

/-- Three-state controller skew-symmetric interconnection matrix `J_c` (lines 674–678). -/
def beamCtrl3J (jc23 : ℝ) (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, jc23; 0, -jc23, 0]

theorem beamCtrl3J_def (jc23 : ℝ) (xc : Fin 3 → ℝ) :
    beamCtrl3J jc23 xc = !![0, 0, 0; 0, 0, jc23; 0, -jc23, 0] := by rfl

/-- Three-state controller damping matrix `R_c` with zero first row/column (lines 674–678). -/
def beamCtrl3R (r22 r23 r33 : ℝ) (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, r22, r23; 0, r23, r33]

theorem beamCtrl3R_def (r22 r23 r33 : ℝ) (xc : Fin 3 → ℝ) :
    beamCtrl3R r22 r23 r33 xc = !![0, 0, 0; 0, r22, r23; 0, r23, r33] := by rfl

/-- Three-state controller input matrix `G_c = [1, G_c^2, G_c^3]ᵀ` (lines 664, 678–682). -/
def beamCtrl3G (gc2 gc3 : ℝ) (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![1; gc2; gc3]

theorem beamCtrl3G_def (gc2 gc3 : ℝ) (xc : Fin 3 → ℝ) :
    beamCtrl3G gc2 gc3 xc = !![1; gc2; gc3] := by rfl

/-- Scalar coupling matrix `K = [1]` (line 664). -/
def beamCtrl3K : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem beamCtrl3K_def : beamCtrl3K = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Lower `2 × 2` damping submatrix `R_{c,sub} = [[r22, r23], [r23, r33]]`. -/
def beamCtrl3Rsub (r22 r23 r33 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r22, r23; r23, r33]

theorem beamCtrl3Rsub_def (r22 r23 r33 : ℝ) :
    beamCtrl3Rsub r22 r23 r33 = !![r22, r23; r23, r33] := by rfl

/-- Lower `2 × 2` symmetric energy-shaping matrix `M_c = [[M22, M23], [M23, M33]]`
(lines 690–694). -/
def beamCtrl3M (M22 M23 M33 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M22, M23; M23, M33]

theorem beamCtrl3M_def (M22 M23 M33 : ℝ) :
    beamCtrl3M M22 M23 M33 = !![M22, M23; M23, M33] := by rfl

theorem beamCtrl3J_transpose (jc23 : ℝ) (xc : Fin 3 → ℝ) :
    (beamCtrl3J jc23 xc)ᵀ = -(beamCtrl3J jc23 xc) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [beamCtrl3J_def]

theorem beamCtrl3K_transpose : beamCtrl3Kᵀ = beamCtrl3K := by
  rw [beamCtrl3K_def, transpose_one]

theorem beamCtrl3M_transpose (M22 M23 M33 : ℝ) :
    (beamCtrl3M M22 M23 M33)ᵀ = beamCtrl3M M22 M23 M33 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [beamCtrl3M_def]

theorem beamCtrl3J_sub_beamCtrl3R (jc23 r22 r23 r33 : ℝ) (xc : Fin 3 → ℝ) :
    beamCtrl3J jc23 xc - beamCtrl3R r22 r23 r33 xc =
      !![0, 0, 0; 0, -r22, jc23 - r23; 0, -jc23 - r23, -r33] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [beamCtrl3J_def, beamCtrl3R_def]

private lemma two_by_two_quadForm_eq (a b c : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ !![a, b; b, c] *ᵥ v = a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma beamCtrl3R_quadForm_eq (r22 r23 r33 : ℝ) (xc : Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ beamCtrl3R r22 r23 r33 xc *ᵥ v =
      r22 * v 1 ^ 2 + 2 * r23 * v 1 * v 2 + r33 * v 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, beamCtrl3R_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

private lemma two_by_two_posSemidef_iff (a b c : ℝ) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔
      0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  constructor
  · intro h
    have ha : 0 ≤ a := by
      have hv := h.dotProduct_mulVec_nonneg ![1, 0]
      rw [star_trivial, two_by_two_quadForm_eq] at hv
      simpa using hv
    have hc : 0 ≤ c := by
      have hv := h.dotProduct_mulVec_nonneg ![0, 1]
      rw [star_trivial, two_by_two_quadForm_eq] at hv
      simpa using hv
    refine ⟨ha, hc, ?_⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hlin : ∀ t : ℝ, 0 ≤ 2 * b * t + c * t ^ 2 := fun t ↦ by
        have hv := h.dotProduct_mulVec_nonneg ![1, t]
        rw [star_trivial, two_by_two_quadForm_eq] at hv
        simpa using hv
      by_contra hne
      have hb0 : b ≠ 0 := by intro hb; rw [hb] at hne; norm_num at hne
      by_cases hc0 : c = 0
      · subst hc0
        have ht1 := hlin (-1 / (2 * b))
        have hbad1 : 2 * b * (-1 / (2 * b)) + 0 * (-1 / (2 * b)) ^ 2 = -1 := by
          field_simp [hb0]; ring
        linarith
      · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hpoly := hlin (-b / c)
        have hbad2 : 2 * b * (-b / c) + c * (-b / c) ^ 2 = -(b ^ 2) / c := by
          field_simp [hc0]; ring
        rw [hbad2] at hpoly
        have hdiv : 0 ≤ -(b ^ 2) := by
          have := mul_nonneg hpoly hpos.le
          rwa [div_mul_cancel₀ _ hc0] at this
        nlinarith [sq_pos_of_ne_zero hb0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hv := h.dotProduct_mulVec_nonneg ![(-b), a]
      rw [star_trivial, two_by_two_quadForm_eq] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      have hfac : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
      rw [hfac] at hv
      have hsub : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hv ha_pos
      linarith
  · rintro ⟨ha, hc, hdet⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun v ↦ ?_
    simp only [star_trivial, two_by_two_quadForm_eq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : b = 0 := by nlinarith
      rw [hb0]; nlinarith [sq_nonneg (v 1)]
    · have hid : a * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2) =
          (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by ring
      have hrhs : 0 ≤ (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by
        nlinarith [sq_nonneg (a * v 0 + b * v 1),
          mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (v 1))]
      exact nonneg_of_mul_nonneg_right (hid ▸ hrhs) ha_pos

private lemma two_by_two_posDef_iff (a b c : ℝ) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔ 0 < a ∧ b ^ 2 < a * c := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have ha : 0 < a := by
      have hv := hpos (x := ![1, 0]) (by intro h; simpa using congrFun h 0)
      rw [star_trivial, two_by_two_quadForm_eq] at hv
      simpa using hv
    have hv := hpos (x := ![(-b), a]) (by intro h; have := congrFun h 1; simp at this; linarith)
    rw [star_trivial, two_by_two_quadForm_eq] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    have hfac : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [hfac] at hv
    exact ⟨ha, by linarith [pos_of_mul_pos_right hv ha.le]⟩
  · rintro ⟨ha, hdet⟩
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    simp only [star_trivial, two_by_two_quadForm_eq]
    have hpos_id : a * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2) =
        (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by ring
    have hrhs : 0 < (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
        rw [hv1]
        have hsq : 0 < (a * v 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hv0)
        linarith
      · have h1 : 0 ≤ (a * v 0 + b * v 1) ^ 2 := sq_nonneg _
        have h2 : 0 < (a * c - b ^ 2) * v 1 ^ 2 :=
          mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hv1)
        linarith
    exact pos_of_mul_pos_right (hpos_id ▸ hrhs) ha.le

theorem beamCtrl3Rsub_posSemidef_iff (r22 r23 r33 : ℝ) :
    (beamCtrl3Rsub r22 r23 r33).PosSemidef ↔ 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33 :=
  two_by_two_posSemidef_iff r22 r23 r33

theorem beamCtrl3Rsub_posDef_iff (r22 r23 r33 : ℝ) :
    (beamCtrl3Rsub r22 r23 r33).PosDef ↔ 0 < r22 ∧ r23 ^ 2 < r22 * r33 :=
  two_by_two_posDef_iff r22 r23 r33

theorem beamCtrl3M_posSemidef_iff (M22 M23 M33 : ℝ) :
    (beamCtrl3M M22 M23 M33).PosSemidef ↔ 0 ≤ M22 ∧ 0 ≤ M33 ∧ M23 ^ 2 ≤ M22 * M33 :=
  two_by_two_posSemidef_iff M22 M23 M33

theorem beamCtrl3M_posDef_iff (M22 M23 M33 : ℝ) :
    (beamCtrl3M M22 M23 M33).PosDef ↔ 0 < M22 ∧ M23 ^ 2 < M22 * M33 :=
  two_by_two_posDef_iff M22 M23 M33

theorem beamCtrl3R_posSemidef_iff (r22 r23 r33 : ℝ) (xc : Fin 3 → ℝ) :
    (beamCtrl3R r22 r23 r33 xc).PosSemidef ↔ 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33 := by
  constructor
  · intro h
    have hsub : (beamCtrl3Rsub r22 r23 r33).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [beamCtrl3Rsub_def]) fun v ↦ ?_
      have hv := h.dotProduct_mulVec_nonneg ![0, v 0, v 1]
      rw [star_trivial, beamCtrl3R_quadForm_eq] at hv
      rw [star_trivial, beamCtrl3Rsub_def, two_by_two_quadForm_eq]
      simpa using hv
    exact (beamCtrl3Rsub_posSemidef_iff r22 r23 r33).mp hsub
  · intro hr
    have hsub := (beamCtrl3Rsub_posSemidef_iff r22 r23 r33).mpr hr
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [beamCtrl3R_def]) fun v ↦ ?_
    have hv := hsub.dotProduct_mulVec_nonneg ![v 1, v 2]
    rw [star_trivial, beamCtrl3Rsub_def, two_by_two_quadForm_eq] at hv
    rw [star_trivial, beamCtrl3R_quadForm_eq]
    simpa using hv

/-! ### 3. Casimir function `C^1 = -g(z^1) w` and Proposition 1 verification -/

/-- Casimir density `C^1 = -g(z^1) w` for the 3-state piezo-beam controller
(Example 2, line 662). -/
noncomputable def beamCasimirDensity (Δp : ℝ) (Γ : ℝ → ℝ) (p : Jet2Space 2) : ℝ :=
  -(beamInputGain Δp Γ p.1) * p.2.1 0

theorem beamCasimirDensity_def (Δp : ℝ) (Γ : ℝ → ℝ) (p : Jet2Space 2) :
    beamCasimirDensity Δp Γ p = -(beamInputGain Δp Γ p.1) * p.2.1 0 := by rfl

theorem contDiff_beamCasimirDensity {k : ℕ∞ω} {Δp : ℝ} {Γ : ℝ → ℝ}
    (hΓ : ContDiff ℝ (k + 2) Γ) : ContDiff ℝ k (beamCasimirDensity Δp Γ) := by
  have hg : ContDiff ℝ k (fun p : Jet2Space 2 ↦ -(beamInputGain Δp Γ p.1)) := by
    have h1 : ContDiff ℝ k (fun z : ℝ ↦ -(beamInputGain Δp Γ z)) := by
      have heq : (fun z ↦ -(beamInputGain Δp Γ z)) =
          fun z ↦ -(-2 * Δp * iteratedDeriv 2 Γ z) :=
        funext fun z ↦ by rw [beamInputGain_def]
      rw [heq]
      exact (contDiff_const.mul (contDiff_iteratedDeriv2 hΓ)).neg
    exact h1.comp contDiff_fst
  have hp0 : ContDiff ℝ k (fun p : Jet2Space 2 ↦ p.2.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  exact hg.mul hp0

theorem variationalDeriv2_beamCasimirDensity (Δp : ℝ) (Γ : ℝ → ℝ) (q : ℝ → Fin 2 → ℝ)
    (z : ℝ) (α : Fin 2) :
    variationalDeriv2 (beamCasimirDensity Δp Γ) q z α =
      if α = 0 then -(beamInputGain Δp Γ z) else 0 := by
  have heq : beamCasimirDensity Δp Γ =
      fun x : Jet2Space 2 ↦ (fun ζ (v : Fin 2 → ℝ) ↦ -(beamInputGain Δp Γ ζ) * v 0) x.1 x.2.1 :=
    rfl
  rw [heq, variationalDeriv2_zeroOrder (fun ζ (v : Fin 2 → ℝ) ↦ -(beamInputGain Δp Γ ζ) * v 0),
    partialVal_def, jet2Eval_fst]
  have hf := ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
    0).hasFDerivAt (x := (jet2Eval q z).2.1)).const_mul (-(beamInputGain Δp Γ z))
  have hfun : (fun v : Fin 2 → ℝ ↦ -(beamInputGain Δp Γ z) * v 0) =
      fun v ↦ -(beamInputGain Δp Γ z) *
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) v := rfl
  change fderiv ℝ (fun v : Fin 2 → ℝ ↦ -(beamInputGain Δp Γ z) * v 0) (jet2Eval q z).2.1
    (Pi.single α 1) = _
  rw [hfun, hf.fderiv]
  fin_cases α <;> simp

/-- Verification of Eq. (21a) (`CasimirControllerRowZero`) for `λ = 0`. -/
theorem casimirControllerRowZero_beamCtrl3 (jc23 r22 r23 r33 : ℝ) (xc : Fin 3 → ℝ) :
    CasimirControllerRowZero (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) xc 0 := by
  rw [casimirControllerRowZero_iff]
  intro βc
  fin_cases βc <;> simp [beamCtrl3J_def, beamCtrl3R_def]

/-- Verification of Eq. (21b) (`CasimirDomainCondition`) for `C^1 = -g(z) w`, `λ = 0`. -/
theorem casimirDomainCondition_beamCtrl3 (Δp gc2 gc3 : ℝ) (Γ : ℝ → ℝ) (q : ℝ → Fin 2 → ℝ)
    (xc : Fin 3 → ℝ) (z : ℝ) :
    CasimirDomainCondition beamJ beamR (beamG Δp Γ) (beamCtrl3G gc2 gc3) beamCtrl3K
      (beamCasimirDensity Δp Γ) q xc 0 z := by
  rw [casimirDomainCondition_iff]
  intro β
  fin_cases β <;>
    simp [beamJ_def, beamR_def, beamG_def, beamCtrl3G_def, beamCtrl3K_def,
      variationalDeriv2_beamCasimirDensity]

/-- Verification of Eq. (21c) (`CasimirInputObstacle`) for `C^1 = -g(z) w`. -/
theorem casimirInputObstacle_beamCtrl3 (Δp gc2 gc3 : ℝ) (Γ : ℝ → ℝ) (q : ℝ → Fin 2 → ℝ)
    (xc : Fin 3 → ℝ) (z : ℝ) :
    CasimirInputObstacle (beamG Δp Γ) (beamCtrl3G gc2 gc3) beamCtrl3K
      (beamCasimirDensity Δp Γ) q xc z := by
  rw [casimirInputObstacle_iff]
  intro αc
  simp [beamG_def, beamCtrl3G_def, beamCtrl3K_def, variationalDeriv2_beamCasimirDensity]

/-- Verification of Eq. (21d) (`CasimirBoundaryConditionAt`) for zero-order `C^1 = -g(z) w`. -/
theorem casimirBoundaryConditionAt_beamCtrl3 (Δp : ℝ) (Γ : ℝ → ℝ)
    (x : ℝ → ℝ → Fin 2 → ℝ) (t a b : ℝ) :
    CasimirBoundaryConditionAt (beamCasimirDensity Δp Γ) x t a b :=
  casimirBoundaryConditionAt_of_zeroOrder (fun _ _ _ _ ↦ rfl) x t a b

/-- Regularity transfer from `(κ, w)` to `beamState κ w`. -/
theorem contDiffOn_beamState {k : ℕ∞ω} {κ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {I_t I_z : Set ℝ}
    (hI_t : IsOpen I_t) (hκ : ContDiffOn ℝ k κ I_z)
    (hw : ContDiffOn ℝ (k + 1) (Function.uncurry w) (I_t ×ˢ I_z)) :
    ContDiffOn ℝ k (Function.uncurry (beamState κ w)) (I_t ×ˢ I_z) := by
  have hw0 : ContDiffOn ℝ k (Function.uncurry w) (I_t ×ˢ I_z) := hw.of_le le_self_add
  have hwt : ContDiffOn ℝ k (Function.uncurry fun t z ↦ deriv (fun τ ↦ w τ z) t) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_left hI_t hw
  have hκp : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ κ p.2) (I_t ×ˢ I_z) :=
    hκ.comp contDiffOn_snd fun _ h ↦ h.2
  have heq0 : (fun p : ℝ × ℝ ↦ Function.uncurry (beamState κ w) p 0) = Function.uncurry w :=
    funext fun ⟨_, _⟩ ↦ beamState_apply_zero ..
  have heq1 : (fun p : ℝ × ℝ ↦ Function.uncurry (beamState κ w) p 1) =
      fun p : ℝ × ℝ ↦ κ p.2 * Function.uncurry (fun t z ↦ deriv (fun τ ↦ w τ z) t) p :=
    funext fun ⟨_, _⟩ ↦ beamState_apply_one ..
  refine contDiffOn_pi.mpr fun α ↦ ?_
  fin_cases α
  · rw [Fin.zero_eta, heq0]; exact hw0
  · rw [Fin.mk_one, heq1]; exact hκp.mul hwt

private lemma pdePhOutput_beam_general {Δp : ℝ} {Γ κ Θ : ℝ → ℝ} {q : ℝ → Fin 2 → ℝ} {z : ℝ}
    (hκ : κ z ≠ 0) :
    pdePhOutput (beamG Δp Γ) (beamHamiltonian κ Θ) q z 0 =
      beamInputGain Δp Γ z * (q z 1 / κ z) := by
  rw [pdePhOutput_apply, Fin.sum_univ_two, beamG_def, jet4Eval_fst]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, zero_add]
  rw [variationalDeriv2_beamHamiltonian_one κ Θ q hκ]

/-- Proposition 1 yields `d/dt C^1 = 0` along any `C⁴` closed-loop trajectory of the 3-state
controller and beam plant. -/
theorem hasDerivAt_beamCasimir_eq_zero {κ Θ Γ : ℝ → ℝ}
    {gradHc : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : ℝ → ℝ → Fin 2 → ℝ} {xc : ℝ → Fin 3 → ℝ}
    {I_t I_z : Set ℝ} {Δp jc23 r22 r23 r33 gc2 gc3 L t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hΓ : ContDiff ℝ 5 Γ) (hκ : ContDiffOn ℝ 1 κ I_z)
    (hκ0 : ∀ z ∈ I_z, κ z ≠ 0) (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3) gradHc beamCtrl3K
      x xc 0 L I_t I_z) :
    HasDerivAt (fun t ↦ casimirFunctional (beamCasimirDensity Δp Γ) (x t) (xc t) 0 0 L) 0 t₀ := by
  have hC : ContDiff ℝ 3 (beamCasimirDensity Δp Γ) :=
    contDiff_beamCasimirDensity (k := 3)
      (by simpa only [show (3 + 2 : ℕ∞ω) = 5 by norm_num] using hΓ)
  have hg_cont : Continuous (beamInputGain Δp Γ) := by
    have hΓ3 : ContDiff ℝ (3 + 2 : ℕ∞ω) Γ := by
      simpa only [show (3 + 2 : ℕ∞ω) = 5 by norm_num] using hΓ
    rw [show beamInputGain Δp Γ = fun z ↦ -2 * Δp * iteratedDeriv 2 Γ z from
      funext (beamInputGain_def Δp Γ)]
    exact continuous_const.mul (contDiff_iteratedDeriv2 hΓ3).continuous
  have hx0_cont : ContinuousOn (fun z ↦ x t₀ z 1) (Icc 0 L) :=
    ((continuous_apply 1).comp_continuousOn (hx.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hz ↦ ⟨ht₀, hIcc hz⟩))
  have hIntY : ∀ η : Fin 1, IntervalIntegrable
      (fun z ↦ pdePhOutput (beamG Δp Γ) (beamHamiltonian κ Θ) (x t₀) z η) volume 0 L := by
    intro η; fin_cases η
    have hcont : ContinuousOn
        (fun z ↦ beamInputGain Δp Γ z * (x t₀ z 1 / κ z)) (uIcc 0 L) := by
      rw [uIcc_of_le hL]
      exact hg_cont.continuousOn.mul
        (hx0_cont.div (hκ.continuousOn.mono hIcc) fun z hz ↦ hκ0 z (hIcc hz))
    refine hcont.intervalIntegrable.congr ?_
    intro z hz
    have hzI : z ∈ I_z := hIcc (by rw [← uIcc_of_le hL]; exact Set.uIoc_subset_uIcc hz)
    exact (pdePhOutput_beam_general (hκ0 z hzI)).symm
  exact casimir_deriv_eq_zero_of_conditions hI_t hI_z ht₀ hL hIcc hC hx hcl
    (casimirControllerRowZero_beamCtrl3 jc23 r22 r23 r33 (xc t₀))
    (fun z _ ↦ casimirDomainCondition_beamCtrl3 Δp gc2 gc3 Γ (x t₀) (xc t₀) z)
    (fun z _ ↦ casimirInputObstacle_beamCtrl3 Δp gc2 gc3 Γ (x t₀) (xc t₀) z)
    (casimirBoundaryConditionAt_beamCtrl3 Δp Γ x t₀ 0 L) hIntY

theorem casimirFunctional_beamCasimir_beamState (Δp : ℝ) (Γ κ : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (xc : Fin 3 → ℝ) (t a b : ℝ) :
    casimirFunctional (beamCasimirDensity Δp Γ) (beamState κ w t) xc 0 a b =
      xc 0 - ∫ z in a..b, beamInputGain Δp Γ z * w t z := by
  rw [casimirFunctional_def, hamiltonianFunctional_def]
  have heq : (fun z ↦ beamCasimirDensity Δp Γ (jet2Eval (beamState κ w t) z)) =
      fun z ↦ -(beamInputGain Δp Γ z * w t z) := funext fun z ↦ by
    rw [beamCasimirDensity_def, jet2Eval_fst, jet2Eval_snd_fst, beamState_apply_zero]
    ring
  rw [heq, intervalIntegral.integral_neg]; ring

/-- Coupled controller input `u_c = ∫_0^L g(z) w_t(t, z) dz` (Example 2, line 698). -/
theorem coupledControllerInput_beamCtrl3 {Δp : ℝ} {Γ κ Θ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {t L : ℝ} (hκ : ∀ z ∈ uIcc 0 L, κ z ≠ 0) :
    coupledControllerInput beamCtrl3K (beamG Δp Γ) (beamHamiltonian κ Θ)
        (beamState κ w t) 0 L =
      ![∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t] := by
  rw [coupledControllerInput_def, beamCtrl3K_def, one_mulVec]
  ext ξ
  rw [Subsingleton.elim ξ 0, integratedPlantOutput_apply, Matrix.cons_val_zero]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  exact pdePhOutput_beam Δp Γ κ Θ w t (hκ z hz)

/-- Coupled plant input `u = -y_c` (Example 2, line 699). -/
theorem coupledPlantInput_beamCtrl3 (gc2 gc3 : ℝ) (gradHc : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (xc : Fin 3 → ℝ) :
    coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 xc) gradHc xc =
      -Dynamics.phOutput (beamCtrl3G gc2 gc3 xc) gradHc xc := by
  rw [coupledPlantInput_def, beamCtrl3K_def, one_mulVec]

/-- Direct closed-loop Casimir constancy on `(beamState κ w, xc)` requiring only `Γ ∈ C²` and
`w ∈ C²` (`HasDerivAt ... 0 t₀`). -/
theorem hasDerivAt_beamCasimir_beamState_eq_zero {κ Θ Γ : ℝ → ℝ}
    {gradHc : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w : ℝ → ℝ → ℝ} {xc : ℝ → Fin 3 → ℝ}
    {I_t I_z : Set ℝ} {Δp jc23 r22 r23 r33 gc2 gc3 L t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hΓ : ContDiff ℝ 2 Γ) (hκ0 : ∀ z ∈ I_z, κ z ≠ 0)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3) gradHc beamCtrl3K
      (beamState κ w) xc 0 L I_t I_z) :
    HasDerivAt
      (fun t ↦ casimirFunctional (beamCasimirDensity Δp Γ) (beamState κ w t) (xc t) 0 0 L)
      0 t₀ := by
  have hctrl := ((isClosedLoopTrajectoryOn_iff ..).mp hcl).2.hasDerivAt ht₀
  have hxc0 : HasDerivAt (fun t ↦ xc t 0)
      (∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀) t₀ := by
    have h0 := hasDerivAt_pi.mp hctrl 0
    have hrhs : Dynamics.phVectorField (beamCtrl3J jc23 (xc t₀))
        (beamCtrl3R r22 r23 r33 (xc t₀)) (beamCtrl3G gc2 gc3 (xc t₀)) gradHc (xc t₀)
        (coupledControllerInput beamCtrl3K (beamG Δp Γ) (beamHamiltonian κ Θ)
          (beamState κ w t₀) 0 L) 0 =
        ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀ := by
      have hκu : ∀ z ∈ uIcc 0 L, κ z ≠ 0 := fun z hz ↦
        hκ0 z (hIcc (by rwa [uIcc_of_le hL] at hz))
      rw [Dynamics.phVectorField_def, Pi.add_apply,
        coupledControllerInput_beamCtrl3 hκu]
      simp [beamCtrl3J_def, beamCtrl3R_def, beamCtrl3G_def, Matrix.mulVec_apply_eq_sum]
    exact h0.congr_deriv hrhs
  rcases Metric.isOpen_iff.mp hI_t t₀ ht₀ with ⟨ε, hε, hball⟩
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_eq : δ = ε / 2 := rfl
  have hIcc_t : Icc (t₀ - δ) (t₀ + δ) ⊆ I_t := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hδ_eq])
  have hmaps : MapsTo Prod.swap (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) (I_t ×ˢ I_z) :=
    fun ⟨z, t⟩ ⟨hz, ht⟩ ↦ ⟨hIcc_t ht, hIcc hz⟩
  have hg_cont : Continuous (beamInputGain Δp Γ) := by
    have hΓ2 : ContDiff ℝ (0 + 2 : ℕ∞ω) Γ := by simpa only [zero_add] using hΓ
    rw [show beamInputGain Δp Γ = fun z ↦ -2 * Δp * iteratedDeriv 2 Γ z from
      funext (beamInputGain_def Δp Γ)]
    exact continuous_const.mul (contDiff_iteratedDeriv2 hΓ2).continuous
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 p.1) (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hw.continuousOn.comp continuous_swap.continuousOn hmaps
  have hwt_cd : ContDiffOn ℝ 1
      (Function.uncurry fun τ ζ ↦ deriv (fun s ↦ w s ζ) τ) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_left (k := 1) hI_t
      (by simpa only [show (1 + 1 : ℕ∞ω) = 2 by norm_num] using hw)
  have hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ w τ p.1) p.2)
      (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hwt_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  let F : ℝ → ℝ → ℝ := fun z t ↦ beamInputGain Δp Γ z * w t z
  let Ft : ℝ → ℝ → ℝ := fun z t ↦ beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    (hg_cont.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _).mul hw_cont
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 L ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    (hg_cont.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _).mul hwt_cont
  have hF_deriv : ∀ z ∈ Icc 0 L, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F z τ) (Ft z t) t := fun z hz t ht ↦ by
    have hw_at : ContDiffAt ℝ 2 (fun τ ↦ w τ z) t :=
      (hw.contDiffAt ((hI_t.prod hI_z).mem_nhds (mk_mem_prod (hIcc_t ht) (hIcc hz)))).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    exact ((hw_at.differentiableAt (by norm_num)).hasDerivAt).const_mul (beamInputGain Δp Γ z)
  have hint : HasDerivAt (fun t ↦ ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * w t z)
      (∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀) t₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_cont hFt_cont hF_deriv
      (Eventually.of_forall fun _ ↦ ⟨le_rfl, hL⟩) (Eventually.of_forall fun _ ↦ ⟨hL, le_rfl⟩)
      (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ L)).congr_deriv ?_
    dsimp only [F, Ft]; ring
  have hsub := (hxc0.sub hint).congr_deriv (sub_self _)
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  exact casimirFunctional_beamCasimir_beamState Δp Γ κ w (xc t) t 0 L

/-- Casimir relation `x_c^1(t) = ∫_0^L g(z) w(t, z) dz` when initialized consistently at `t₁`
(Example 2, lines 665–667). -/
theorem beamCtrl3_state0_eq_integral {κ Θ Γ : ℝ → ℝ}
    {gradHc : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w : ℝ → ℝ → ℝ} {xc : ℝ → Fin 3 → ℝ}
    {I_t I_z : Set ℝ} {Δp jc23 r22 r23 r33 gc2 gc3 L t₁ t₂ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht_sub : uIcc t₁ t₂ ⊆ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hΓ : ContDiff ℝ 2 Γ) (hκ0 : ∀ z ∈ I_z, κ z ≠ 0)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3) gradHc beamCtrl3K
      (beamState κ w) xc 0 L I_t I_z)
    (hinit : xc t₁ 0 = ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * w t₁ z) :
    xc t₂ 0 = ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * w t₂ z := by
  let Cfun : ℝ → ℝ := fun t ↦
    casimirFunctional (beamCasimirDensity Δp Γ) (beamState κ w t) (xc t) 0 0 L
  have hd : ∀ t ∈ uIcc t₁ t₂, HasDerivAt Cfun 0 t := fun t ht ↦
    hasDerivAt_beamCasimir_beamState_eq_zero hI_t hI_z (ht_sub ht) hL hIcc hΓ hκ0 hw hcl
  have hconst : Cfun t₂ = Cfun t₁ := by
    rcases le_total t₁ t₂ with hle | hle
    · rw [uIcc_of_le hle] at hd
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Cfun (fun _ ↦ (0 : ℝ)) hlt
          (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
        rcases div_eq_zero_iff.mp hslope.symm with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 (sub_ne_zero.mpr hlt.ne')
    · rw [uIcc_of_ge hle] at hd
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Cfun (fun _ ↦ (0 : ℝ)) hlt
          (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
        rcases div_eq_zero_iff.mp hslope.symm with h0 | h0
        · exact (sub_eq_zero.mp h0).symm
        · exact absurd h0 (sub_ne_zero.mpr hlt.ne')
  simp only [Cfun, casimirFunctional_beamCasimir_beamState] at hconst
  linarith

/-! ### 4. Controller Hamiltonian `H_c` and closed-loop energy non-increase (Eq. (24)) -/

/-- Controller Hamiltonian `H_c` for Example 2 (`ex:Controler_Beam_Piezo`, line 690):
`H_c(x_c) = ½ c_1 (x_c^1 - x_c^{1,d} - u_s / c_1)² + ½ [x_c^2, x_c^3]ᵀ M_c [x_c^2, x_c^3]`. -/
noncomputable def beamCtrl3H (c1 xc1d us M22 M23 M33 : ℝ) (xc : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * c1 * (xc 0 - xc1d - us / c1) ^ 2 +
    (1 / 2 : ℝ) * (![xc 1, xc 2] ⬝ᵥ beamCtrl3M M22 M23 M33 *ᵥ ![xc 1, xc 2])

theorem beamCtrl3H_def (c1 xc1d us M22 M23 M33 : ℝ) (xc : Fin 3 → ℝ) :
    beamCtrl3H c1 xc1d us M22 M23 M33 xc =
      (1 / 2 : ℝ) * c1 * (xc 0 - xc1d - us / c1) ^ 2 +
        (1 / 2 : ℝ) * (![xc 1, xc 2] ⬝ᵥ beamCtrl3M M22 M23 M33 *ᵥ ![xc 1, xc 2]) := by rfl

/-- Gradient `∇H_c(x_c)` of `beamCtrl3H` when `c1 ≠ 0` (lines 690–703). -/
def beamCtrl3GradH (c1 xc1d us M22 M23 M33 : ℝ) (xc : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c1 * (xc 0 - xc1d) - us, M22 * xc 1 + M23 * xc 2, M23 * xc 1 + M33 * xc 2]

theorem beamCtrl3GradH_def (c1 xc1d us M22 M23 M33 : ℝ) (xc : Fin 3 → ℝ) :
    beamCtrl3GradH c1 xc1d us M22 M23 M33 xc =
      ![c1 * (xc 0 - xc1d) - us, M22 * xc 1 + M23 * xc 2, M23 * xc 1 + M33 * xc 2] := by rfl

theorem hasFDerivAt_beamCtrl3H {c1 : ℝ} (hc1 : c1 ≠ 0) (xc1d us M22 M23 M33 : ℝ)
    (xc : Fin 3 → ℝ) :
    HasFDerivAt (beamCtrl3H c1 xc1d us M22 M23 M33)
      (Dynamics.dotProductCLM (beamCtrl3GradH c1 xc1d us M22 M23 M33 xc)) xc := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
  have hfun : beamCtrl3H c1 xc1d us M22 M23 M33 = fun y : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * c1 * (y 0 - (xc1d + us / c1)) ^ 2 +
        ((1 / 2 : ℝ) * M22 * (y 1) ^ 2 + M23 * (y 1 * y 2) + (1 / 2 : ℝ) * M33 * (y 2) ^ 2) := by
    ext y
    rw [beamCtrl3H_def, beamCtrl3M_def, two_by_two_quadForm_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hfun]
  have d0 := (((p0.hasFDerivAt (x := xc)).sub_const (xc1d + us / c1)).pow 2).const_mul
    ((1 / 2 : ℝ) * c1)
  have d1 := ((p1.hasFDerivAt (x := xc)).pow 2).const_mul ((1 / 2 : ℝ) * M22)
  have d12 := ((p1.hasFDerivAt (x := xc)).mul (p2.hasFDerivAt (x := xc))).const_mul M23
  have d2 := ((p2.hasFDerivAt (x := xc)).pow 2).const_mul ((1 / 2 : ℝ) * M33)
  refine (d0.add ((d1.add d12).add d2)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Dynamics.dotProductCLM_apply, dotProduct, Fin.sum_univ_three, beamCtrl3GradH_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue, Nat.cast_ofNat,
    pow_one, Nat.reduceSub, nsmul_eq_mul, p0, p1, p2]
  have hid : c1 * (xc 0 - (xc1d + us / c1)) = c1 * (xc 0 - xc1d) - us := by
    field_simp [hc1]; ring
  calc (1 / 2 : ℝ) * c1 * (2 * (xc 0 - (xc1d + us / c1)) * v 0) +
        ((1 / 2 : ℝ) * M22 * (2 * xc 1 * v 1) + M23 * (xc 1 * v 2 + xc 2 * v 1) +
          (1 / 2 : ℝ) * M33 * (2 * xc 2 * v 2))
      = (c1 * (xc 0 - (xc1d + us / c1))) * v 0 + (M22 * xc 1 + M23 * xc 2) * v 1 +
          (M23 * xc 1 + M33 * xc 2) * v 2 := by ring
    _ = (c1 * (xc 0 - xc1d) - us) * v 0 + (M22 * xc 1 + M23 * xc 2) * v 1 +
          (M23 * xc 1 + M33 * xc 2) * v 2 := by rw [hid]

theorem beamCtrl3H_nonneg {c1 M22 M23 M33 : ℝ} (hc1 : 0 ≤ c1)
    (hM : (beamCtrl3M M22 M23 M33).PosSemidef) (xc1d us : ℝ) (xc : Fin 3 → ℝ) :
    0 ≤ beamCtrl3H c1 xc1d us M22 M23 M33 xc := by
  rw [beamCtrl3H_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * c1 * (xc 0 - xc1d - us / c1) ^ 2 := by positivity
  have h2 : 0 ≤ ![xc 1, xc 2] ⬝ᵥ beamCtrl3M M22 M23 M33 *ᵥ ![xc 1, xc 2] := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg ![xc 1, xc 2]
  linarith

theorem isPortHamiltonian_beamCtrl3 {c1 r22 r23 r33 M22 M23 M33 : ℝ} (hc1 : 0 < c1)
    (hR : 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33)
    (hM : (beamCtrl3M M22 M23 M33).PosSemidef) (jc23 xc1d us : ℝ) (xc0 : Fin 3 → ℝ) :
    Dynamics.IsPortHamiltonian (beamCtrl3J jc23 xc0) (beamCtrl3R r22 r23 r33 xc0)
      (beamCtrl3H c1 xc1d us M22 M23 M33) (beamCtrl3GradH c1 xc1d us M22 M23 M33) := by
  rw [Dynamics.isPortHamiltonian_iff]
  refine ⟨beamCtrl3J_transpose jc23 xc0, (beamCtrl3R_posSemidef_iff r22 r23 r33 xc0).mpr hR,
    hasFDerivAt_beamCtrl3H hc1.ne' xc1d us M22 M23 M33,
    beamCtrl3H_nonneg hc1.le hM xc1d us⟩

theorem isFinitePhController_beamCtrl3 {c1 r22 r23 r33 M22 M23 M33 : ℝ} (hc1 : 0 < c1)
    (hR : 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33)
    (hM : (beamCtrl3M M22 M23 M33).PosSemidef) (jc23 xc1d us : ℝ) :
    IsFinitePhController (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33)
      (beamCtrl3H c1 xc1d us M22 M23 M33) (beamCtrl3GradH c1 xc1d us M22 M23 M33) :=
  isFinitePhController_of_dynamics (isPortHamiltonian_beamCtrl3 hc1 hR hM jc23 xc1d us 0)

/-- At the desired equilibrium controller state `![x_c^{1,d}, 0, 0]`, the coupled plant input
equals the static holding voltage `![u_s]` (lines 695–697). -/
theorem coupledPlantInput_at_desired_eq (gc2 gc3 c1 xc1d us M22 M23 M33 : ℝ) (xc0 : Fin 3 → ℝ) :
    coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 xc0)
      (beamCtrl3GradH c1 xc1d us M22 M23 M33) ![xc1d, 0, 0] = ![us] := by
  ext ξ; fin_cases ξ
  simp [coupledPlantInput_apply, beamCtrl3K_def, Dynamics.phOutput_def, beamCtrl3G_def,
    beamCtrl3GradH_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]

theorem beamCtrl3_dissipation_eq_quadForm (c1 xc1d us r22 r23 r33 M22 M23 M33 : ℝ)
    (xc : Fin 3 → ℝ) :
    beamCtrl3GradH c1 xc1d us M22 M23 M33 xc ⬝ᵥ
        beamCtrl3R r22 r23 r33 xc *ᵥ beamCtrl3GradH c1 xc1d us M22 M23 M33 xc =
      ![xc 1, xc 2] ⬝ᵥ
        (beamCtrl3M M22 M23 M33 * beamCtrl3Rsub r22 r23 r33 * beamCtrl3M M22 M23 M33) *ᵥ
          ![xc 1, xc 2] := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.sum_univ_two, beamCtrl3GradH_def, beamCtrl3R_def, beamCtrl3Rsub_def, beamCtrl3M_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Einstein summation identity for
`-x_c^{μ_c} M_{c,μ_c ν_c} R_c^{ν_c ρ_c} M_{c,ρ_c ϑ_c} x_c^{ϑ_c}`
(Eq. (24), `eq:H_cl_p_Piezo`, lines 701–704). -/
theorem closedLoopHamiltonian_beamCtrl3_deriv_eq_sum (r22 r23 r33 M22 M23 M33 v1 v2 : ℝ) :
    ![v1, v2] ⬝ᵥ
        (beamCtrl3M M22 M23 M33 * beamCtrl3Rsub r22 r23 r33 * beamCtrl3M M22 M23 M33) *ᵥ
          ![v1, v2] =
      ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ ρ : Fin 2, ∑ ϑ : Fin 2,
        ![v1, v2] μ * beamCtrl3M M22 M23 M33 μ ν * beamCtrl3Rsub r22 r23 r33 ν ρ *
          beamCtrl3M M22 M23 M33 ρ ϑ * ![v1, v2] ϑ := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two,
    beamCtrl3M_def, beamCtrl3Rsub_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  ring

/-- Exact closed-loop Hamiltonian time derivative Eq. (24) (`eq:H_cl_p_Piezo`, lines 701–703) for
the piezo-actuated Euler-Bernoulli beam coupled to the 3-state controller. -/
theorem hasDerivAt_closedLoopHamiltonian_beamCtrl3 {κ Θ Γ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {xc : ℝ → Fin 3 → ℝ} {I_t I_z : Set ℝ}
    {Δp jc23 r22 r23 r33 gc2 gc3 c1 xc1d us M22 M23 M33 L t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hκ : ContDiff ℝ 3 κ) (hκ0 : ∀ z ∈ I_z, κ z ≠ 0)
    (hΘ : ContDiff ℝ 3 Θ) (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z))
    (hc1 : c1 ≠ 0)
    (hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3)
      (beamCtrl3GradH c1 xc1d us M22 M23 M33) beamCtrl3K (beamState κ w) xc 0 L I_t I_z)
    (hb : HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t₀ 0 L) :
    HasDerivAt
      (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ)
        (beamCtrl3H c1 xc1d us M22 M23 M33) (beamState κ w t) (xc t) 0 L)
      (-(![xc t₀ 1, xc t₀ 2] ⬝ᵥ
        (beamCtrl3M M22 M23 M33 * beamCtrl3Rsub r22 r23 r33 * beamCtrl3M M22 M23 M33) *ᵥ
          ![xc t₀ 1, xc t₀ 2])) t₀ := by
  obtain ⟨hplant, hctrl⟩ := (isClosedLoopTrajectoryOn_iff ..).mp hcl
  let u_s : ℝ → ℝ := fun t ↦
    coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 (xc t))
      (beamCtrl3GradH c1 xc1d us M22 M23 M33) (xc t) 0
  have hplant_s : IsPdePhTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamState κ w) (fun t ↦ ![u_s t]) I_t I_z := by
    refine (isPdePhTrajectoryOn_iff ..).mpr fun t ht z hz ↦ ?_
    have heq : ![u_s t] = coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 (xc t))
        (beamCtrl3GradH c1 xc1d us M22 M23 M33) (xc t) := by
      ext ξ; fin_cases ξ; rfl
    rw [heq]
    exact hplant.hasDerivAt ht hz
  have hpde :=
    hasDerivAt_hamiltonianFunctional_beam hI_t hI_z ht₀ hL hIcc hκ hκ0 hΘ hw hplant_s hb
  have hode : HasDerivAt (fun t ↦ beamCtrl3H c1 xc1d us M22 M23 M33 (xc t))
      (Dynamics.phOutput (beamCtrl3G gc2 gc3 (xc t₀)) (beamCtrl3GradH c1 xc1d us M22 M23 M33)
          (xc t₀) ⬝ᵥ
        coupledControllerInput beamCtrl3K (beamG Δp Γ) (beamHamiltonian κ Θ)
          (beamState κ w t₀) 0 L -
        beamCtrl3GradH c1 xc1d us M22 M23 M33 (xc t₀) ⬝ᵥ
          beamCtrl3R r22 r23 r33 (xc t₀) *ᵥ
            beamCtrl3GradH c1 xc1d us M22 M23 M33 (xc t₀)) t₀ := by
    have hd := Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM
      (hctrl.hasDerivAt ht₀) (hasFDerivAt_beamCtrl3H hc1 xc1d us M22 M23 M33 (xc t₀))
    rwa [Dynamics.dotProduct_gradH_phVectorField (beamCtrl3J_transpose jc23 (xc t₀))
      (beamCtrl3G gc2 gc3 (xc t₀)) (beamCtrl3GradH c1 xc1d us M22 M23 M33) (xc t₀)
      (coupledControllerInput beamCtrl3K (beamG Δp Γ) (beamHamiltonian κ Θ)
        (beamState κ w t₀) 0 L)] at hd
  have hsum : (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ)
      (beamCtrl3H c1 xc1d us M22 M23 M33) (beamState κ w t) (xc t) 0 L) =
      fun t ↦ hamiltonianFunctional (beamHamiltonian κ Θ) (beamState κ w t) 0 L +
        beamCtrl3H c1 xc1d us M22 M23 M33 (xc t) :=
    funext fun t ↦ closedLoopHamiltonian_def ..
  rw [hsum]
  refine (hpde.add hode).congr_deriv ?_
  have hκu : ∀ z ∈ uIcc 0 L, κ z ≠ 0 := fun z hz ↦
    hκ0 z (hIcc (by rwa [uIcc_of_le hL] at hz))
  have hcoup_plant :
      (∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀ * u_s t₀) =
        -(Dynamics.phOutput (beamCtrl3G gc2 gc3 (xc t₀)) (beamCtrl3GradH c1 xc1d us M22 M23 M33)
            (xc t₀) 0 *
          ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀) := by
    rw [intervalIntegral.integral_mul_const]
    simp only [u_s, coupledPlantInput_apply, beamCtrl3K_def, Matrix.one_apply_eq, one_mul,
      Fin.sum_univ_one]
    ring
  have hcoup_ctrl :
      Dynamics.phOutput (beamCtrl3G gc2 gc3 (xc t₀)) (beamCtrl3GradH c1 xc1d us M22 M23 M33)
          (xc t₀) ⬝ᵥ
        coupledControllerInput beamCtrl3K (beamG Δp Γ) (beamHamiltonian κ Θ)
          (beamState κ w t₀) 0 L =
        Dynamics.phOutput (beamCtrl3G gc2 gc3 (xc t₀)) (beamCtrl3GradH c1 xc1d us M22 M23 M33)
            (xc t₀) 0 *
          ∫ z in (0 : ℝ)..L, beamInputGain Δp Γ z * deriv (fun τ ↦ w τ z) t₀ := by
    rw [coupledControllerInput_beamCtrl3 hκu, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_fin_one]
  rw [hcoup_plant, hcoup_ctrl, beamCtrl3_dissipation_eq_quadForm]
  ring

private lemma beamCtrl3_quadForm_nonneg {r22 r23 r33 : ℝ}
    (hR : 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33) (M22 M23 M33 v1 v2 : ℝ) :
    0 ≤ ![v1, v2] ⬝ᵥ
      (beamCtrl3M M22 M23 M33 * beamCtrl3Rsub r22 r23 r33 * beamCtrl3M M22 M23 M33) *ᵥ
        ![v1, v2] := by
  have hsub := (beamCtrl3Rsub_posSemidef_iff r22 r23 r33).mpr hR
  have hv := hsub.dotProduct_mulVec_nonneg (beamCtrl3M M22 M23 M33 *ᵥ ![v1, v2])
  have heq : (beamCtrl3M M22 M23 M33 *ᵥ ![v1, v2]) ⬝ᵥ
      beamCtrl3Rsub r22 r23 r33 *ᵥ (beamCtrl3M M22 M23 M33 *ᵥ ![v1, v2]) =
      ![v1, v2] ⬝ᵥ
        (beamCtrl3M M22 M23 M33 * beamCtrl3Rsub r22 r23 r33 * beamCtrl3M M22 M23 M33) *ᵥ
          ![v1, v2] := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two,
      beamCtrl3M_def, beamCtrl3Rsub_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    ring
  simpa only [star_trivial, heq] using hv

/-- Non-positivity `d/dt H_cl ≤ 0` (Eq. (24), line 702). -/
theorem deriv_closedLoopHamiltonian_beamCtrl3_nonpos {κ Θ Γ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {xc : ℝ → Fin 3 → ℝ} {I_t I_z : Set ℝ}
    {Δp jc23 r22 r23 r33 gc2 gc3 c1 xc1d us M22 M23 M33 L t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hL : 0 ≤ L)
    (hIcc : Icc 0 L ⊆ I_z) (hκ : ContDiff ℝ 3 κ) (hκ0 : ∀ z ∈ I_z, κ z ≠ 0)
    (hΘ : ContDiff ℝ 3 Θ) (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z))
    (hc1 : c1 ≠ 0) (hR : 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33)
    (hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3)
      (beamCtrl3GradH c1 xc1d us M22 M23 M33) beamCtrl3K (beamState κ w) xc 0 L I_t I_z)
    (hb : HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t₀ 0 L) :
    deriv (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ)
      (beamCtrl3H c1 xc1d us M22 M23 M33) (beamState κ w t) (xc t) 0 L) t₀ ≤ 0 := by
  rw [(hasDerivAt_closedLoopHamiltonian_beamCtrl3 hI_t hI_z ht₀ hL hIcc hκ hκ0 hΘ hw hc1 hcl
    hb).deriv]
  linarith [beamCtrl3_quadForm_nonneg hR M22 M23 M33 (xc t₀ 1) (xc t₀ 2)]

/-- Lyapunov non-increase of `closedLoopHamiltonian` along `[t₁, t₂] ⊆ I_t`
(Example 2, lines 706–707). -/
theorem closedLoopHamiltonian_beamCtrl3_antitoneOn {κ Θ Γ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {xc : ℝ → Fin 3 → ℝ} {I_t I_z : Set ℝ}
    {Δp jc23 r22 r23 r33 gc2 gc3 c1 xc1d us M22 M23 M33 L t₁ t₂ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht_sub : Icc t₁ t₂ ⊆ I_t) (ht₁₂ : t₁ ≤ t₂)
    (hL : 0 ≤ L) (hIcc : Icc 0 L ⊆ I_z) (hκ : ContDiff ℝ 3 κ) (hκ0 : ∀ z ∈ I_z, κ z ≠ 0)
    (hΘ : ContDiff ℝ 3 Θ) (hw : ContDiffOn ℝ 4 (Function.uncurry w) (I_t ×ˢ I_z))
    (hc1 : c1 ≠ 0) (hR : 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33)
    (hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3)
      (beamCtrl3GradH c1 xc1d us M22 M23 M33) beamCtrl3K (beamState κ w) xc 0 L I_t I_z)
    (hb : ∀ t ∈ Icc t₁ t₂,
      HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t 0 L) :
    closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 xc1d us M22 M23 M33)
        (beamState κ w t₂) (xc t₂) 0 L ≤
      closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 xc1d us M22 M23 M33)
        (beamState κ w t₁) (xc t₁) 0 L := by
  have hd : ∀ t ∈ Icc t₁ t₂, HasDerivAt
      (fun τ ↦ closedLoopHamiltonian (beamHamiltonian κ Θ)
        (beamCtrl3H c1 xc1d us M22 M23 M33) (beamState κ w τ) (xc τ) 0 L)
      (-(![xc t 1, xc t 2] ⬝ᵥ
        (beamCtrl3M M22 M23 M33 * beamCtrl3Rsub r22 r23 r33 * beamCtrl3M M22 M23 M33) *ᵥ
          ![xc t 1, xc t 2])) t := fun t ht ↦
    hasDerivAt_closedLoopHamiltonian_beamCtrl3 hI_t hI_z (ht_sub ht) hL hIcc hκ hκ0 hΘ hw hc1
      hcl (hb t ht)
  have hant : AntitoneOn
      (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ)
        (beamCtrl3H c1 xc1d us M22 M23 M33) (beamState κ w t) (xc t) 0 L) (Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hd t (interior_subset ht)).deriv]
    linarith [beamCtrl3_quadForm_nonneg hR M22 M23 M33 (xc t 1) (xc t 2)]
  exact hant (left_mem_Icc.mpr ht₁₂) (right_mem_Icc.mpr ht₁₂) ht₁₂

/-! ### 5. Numerical Example 2 parameters & closed-loop PDE-ODE trajectory witness -/

/-- Exact Example 2 parameter admissibility (`ex:Controler_Beam_Piezo`, lines 708–715):
`unitParams`, `a = 0.3587`, `b = 0.1436`, `jc23 = 1`, `r22 = 3`, `r23 = -1`, `r33 = 1.5`,
`M22 = 85`, `M23 = 0`, `M33 = 60`, `gc2 = gc3 = 1.7`, `c1 = 0.1`. -/
theorem example2_params_admissible (xc1d us : ℝ) (xc : Fin 3 → ℝ) :
    let P := PiezoBeamParams.unitParams
    let jc23 : ℝ := 1
    let r22 : ℝ := 3
    let r23 : ℝ := -1
    let r33 : ℝ := 1.5
    let M22 : ℝ := 85
    let M23 : ℝ := 0
    let M33 : ℝ := 60
    let gc2 : ℝ := 1.7
    let gc3 : ℝ := 1.7
    let c1 : ℝ := 0.1
    let a : ℝ := 0.3587
    let b : ℝ := 0.1436
    P.IsAdmissible ∧
      (beamCtrl3J jc23 xc)ᵀ = -(beamCtrl3J jc23 xc) ∧
      (beamCtrl3R r22 r23 r33 xc).PosSemidef ∧
      (beamCtrl3Rsub r22 r23 r33).PosDef ∧
      (beamCtrl3M M22 M23 M33).PosDef ∧
      Dynamics.IsPortHamiltonian (beamCtrl3J jc23 0) (beamCtrl3R r22 r23 r33 0)
        (beamCtrl3H c1 xc1d us M22 M23 M33) (beamCtrl3GradH c1 xc1d us M22 M23 M33) ∧
      IsFinitePhController (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33)
        (beamCtrl3H c1 xc1d us M22 M23 M33) (beamCtrl3GradH c1 xc1d us M22 M23 M33) ∧
      beamCtrl3Kᵀ = beamCtrl3K ∧
      0 ≤ beamCtrl3H c1 xc1d us M22 M23 M33 xc ∧
      coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 xc)
        (beamCtrl3GradH c1 xc1d us M22 M23 M33) ![xc1d, 0, 0] = ![us] ∧
      Continuous (beamDesiredDeflection P.zp P.Lp a b) ∧
      beamDesiredDeflection P.zp P.Lp a b 0 = 0 ∧
      HasDerivAt (beamDesiredDeflection P.zp P.Lp a b) 0 0 ∧
      iteratedDeriv 2 (beamDesiredDeflection P.zp P.Lp a b) P.L = 0 ∧
      iteratedDeriv 3 (beamDesiredDeflection P.zp P.Lp a b) P.L = 0 := by
  intro P jc23 r22 r23 r33 M22 M23 M33 gc2 gc3 c1 a b
  have hP : P.IsAdmissible := PiezoBeamParams.unitParams_isAdmissible
  have hR : 0 ≤ r22 ∧ 0 ≤ r33 ∧ r23 ^ 2 ≤ r22 * r33 := by norm_num [r22, r23, r33]
  have hRdef : (beamCtrl3Rsub r22 r23 r33).PosDef :=
    (beamCtrl3Rsub_posDef_iff r22 r23 r33).mpr (by norm_num [r22, r23, r33])
  have hMdef : (beamCtrl3M M22 M23 M33).PosDef :=
    (beamCtrl3M_posDef_iff M22 M23 M33).mpr (by norm_num [M22, M23, M33])
  have hMsem : (beamCtrl3M M22 M23 M33).PosSemidef := hMdef.posSemidef
  have hzp : 0 < P.zp := by norm_num [P, PiezoBeamParams.unitParams_def]
  have hLp : 0 ≤ P.Lp := by norm_num [P, PiezoBeamParams.unitParams_def]
  have hLgt : P.zp + P.Lp < P.L := by norm_num [P, PiezoBeamParams.unitParams_def]
  have hfree := iteratedDeriv2_beamDesiredDeflection_eq_zero_of_gt (a := a) (b := b) hLp hLgt
  exact ⟨hP, beamCtrl3J_transpose jc23 xc, (beamCtrl3R_posSemidef_iff r22 r23 r33 xc).mpr hR,
    hRdef, hMdef, isPortHamiltonian_beamCtrl3 (by norm_num [c1]) hR hMsem jc23 xc1d us 0,
    isFinitePhController_beamCtrl3 (by norm_num [c1]) hR hMsem jc23 xc1d us, beamCtrl3K_transpose,
    beamCtrl3H_nonneg (by norm_num [c1]) hMsem xc1d us xc,
    coupledPlantInput_at_desired_eq gc2 gc3 c1 xc1d us M22 M23 M33 xc,
    continuous_beamDesiredDeflection hLp, beamDesiredDeflection_zero_at_zero hzp,
    hasDerivAt_beamDesiredDeflection_zero hzp, hfree.1, hfree.2⟩

private noncomputable def ex2Phi (z : ℝ) : ℝ := z ^ 4 - 4 * z ^ 3 + 6 * z ^ 2

private lemma ex2Phi_derivs :
    (deriv ex2Phi = fun z ↦ 4 * z ^ 3 - 12 * z ^ 2 + 12 * z) ∧
      (iteratedDeriv 2 ex2Phi = fun z ↦ 12 * z ^ 2 - 24 * z + 12) ∧
      (iteratedDeriv 3 ex2Phi = fun z ↦ 24 * z - 24) ∧
      (iteratedDeriv 4 ex2Phi = fun _ ↦ 24) := by
  have hd1 : deriv ex2Phi = fun z ↦ 4 * z ^ 3 - 12 * z ^ 2 + 12 * z := funext fun z ↦ by
    refine (((((hasDerivAt_pow 4 z).sub ((hasDerivAt_pow 3 z).const_mul 4)).add
      ((hasDerivAt_pow 2 z).const_mul 6)).congr_deriv ?_)).deriv
    ring
  have hd2 : iteratedDeriv 2 ex2Phi = fun z ↦ 12 * z ^ 2 - 24 * z + 12 := funext fun z ↦ by
    rw [iteratedDeriv_two_eq, hd1]
    refine ((((((hasDerivAt_pow 3 z).const_mul 4).sub ((hasDerivAt_pow 2 z).const_mul 12)).add
      ((hasDerivAt_id z).const_mul 12)).congr_deriv ?_)).deriv
    ring
  have hd3 : iteratedDeriv 3 ex2Phi = fun z ↦ 24 * z - 24 := funext fun z ↦ by
    rw [iteratedDeriv_succ, hd2]
    refine ((((((hasDerivAt_pow 2 z).const_mul 12).sub ((hasDerivAt_id z).const_mul 24)).add_const
      12).congr_deriv ?_)).deriv
    ring
  have hd4 : iteratedDeriv 4 ex2Phi = fun _ ↦ 24 := funext fun z ↦ by
    rw [iteratedDeriv_succ, hd3]
    refine ((((hasDerivAt_id z).const_mul 24).sub_const 24).congr_deriv ?_).deriv
    ring
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma ex2Gamma_deriv2 (z : ℝ) :
    iteratedDeriv 2 (fun ζ ↦ 6 * ζ ^ 2 + (1 / 4 : ℝ) * ζ ^ 4 - (1 / 10 : ℝ) * ζ ^ 5 +
        (1 / 60 : ℝ) * ζ ^ 6) z =
      12 + 3 * z ^ 2 - 2 * z ^ 3 + (1 / 2 : ℝ) * z ^ 4 := by
  have hd1 : deriv (fun ζ ↦ 6 * ζ ^ 2 + (1 / 4 : ℝ) * ζ ^ 4 - (1 / 10 : ℝ) * ζ ^ 5 +
      (1 / 60 : ℝ) * ζ ^ 6) =
      fun ζ ↦ 12 * ζ + ζ ^ 3 - (1 / 2 : ℝ) * ζ ^ 4 + (1 / 10 : ℝ) * ζ ^ 5 := funext fun ζ ↦ by
    refine (((((((hasDerivAt_pow 2 ζ).const_mul (6 : ℝ)).add
      ((hasDerivAt_pow 4 ζ).const_mul (1 / 4 : ℝ))).sub
      ((hasDerivAt_pow 5 ζ).const_mul (1 / 10 : ℝ))).add
      ((hasDerivAt_pow 6 ζ).const_mul (1 / 60 : ℝ))).congr_deriv ?_)).deriv
    ring
  rw [iteratedDeriv_two_eq, hd1]
  refine (((((((hasDerivAt_id z).const_mul (12 : ℝ)).add (hasDerivAt_pow 3 z)).sub
    ((hasDerivAt_pow 4 z).const_mul (1 / 2 : ℝ))).add
    ((hasDerivAt_pow 5 z).const_mul (1 / 10 : ℝ))).congr_deriv ?_)).deriv
  ring

private lemma ex2_phi_integral :
    (∫ z in (0 : ℝ)..1, (ex2Phi z + 24) * ex2Phi z) = 280 / 9 := by
  let F : ℝ → ℝ := fun z ↦
    (1 / 9 : ℝ) * z ^ 9 - z ^ 8 + 4 * z ^ 7 - 8 * z ^ 6 + 12 * z ^ 5 - 24 * z ^ 4 + 48 * z ^ 3
  have hF_deriv : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((ex2Phi z + 24) * ex2Phi z) z :=
    fun z _ ↦ by
    have hd := (((((((((hasDerivAt_pow 9 z).const_mul (1 / 9 : ℝ)).sub (hasDerivAt_pow 8 z)).add
      ((hasDerivAt_pow 7 z).const_mul 4)).sub ((hasDerivAt_pow 6 z).const_mul 8)).add
      ((hasDerivAt_pow 5 z).const_mul 12)).sub ((hasDerivAt_pow 4 z).const_mul 24)).add
      ((hasDerivAt_pow 3 z).const_mul 48)))
    refine hd.congr_deriv ?_
    dsimp [ex2Phi]; ring
  have hcont : ContinuousOn (fun z ↦ (ex2Phi z + 24) * ex2Phi z) (uIcc (0 : ℝ) 1) := by
    have hp : Continuous ex2Phi :=
      ((continuous_id.pow 4).sub (continuous_const.mul (continuous_id.pow 3))).add
        (continuous_const.mul (continuous_id.pow 2))
    exact ((hp.add continuous_const).mul hp).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  rw [hftc]; norm_num [F]

/-- Exact rational closed-loop PDE-ODE non-vacuity witness on `[0, 1]` pairing the clamped-free
Euler-Bernoulli beam with the 3-state Example 2 controller (`jc23 = 1, r22 = 3, r23 = -1,
r33 = 1.5, M22 = 85, M23 = 0, M33 = 60`), verifying `IsClosedLoopTrajectoryOn`,
`HasZeroBoundaryExchangeAt`, Casimir invariant `x_c^1(t) = ∫ g w`, and strict closed-loop
energy decay `d/dt H_cl = -16875 e^{-2t} < 0`. -/
theorem nonvacuity_example2_closedLoop_witness (t₀ t₁ t₂ : ℝ) :
    let P : PiezoBeamParams :=
      { L := 1, E := 1, I := 1, ρb := 1, Ab := 1, ρp := 0, Ap := 0, Θp := 0, Δp := 1,
        zp := 0.2, Lp := 0.2, σ := 1 }
    let Γ : ℝ → ℝ := fun z ↦
      6 * z ^ 2 + (1 / 4 : ℝ) * z ^ 4 - (1 / 10 : ℝ) * z ^ 5 + (1 / 60 : ℝ) * z ^ 6
    let w : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (-t) * (z ^ 4 - 4 * z ^ 3 + 6 * z ^ 2)
    let xc : ℝ → Fin 3 → ℝ := fun t ↦ Real.exp (-t) • ![-(280 / 9 : ℝ), 1, 1]
    let jc23 : ℝ := 1
    let r22 : ℝ := 3
    let r23 : ℝ := -1
    let r33 : ℝ := 1.5
    let M22 : ℝ := 85
    let M23 : ℝ := 0
    let M33 : ℝ := 60
    let gc2 : ℝ := 603 / 140
    let gc3 : ℝ := 801 / 280
    let c1 : ℝ := 135261 / 7840
    let κ := beamMassDensity P Γ
    let Θ := beamStiffness P Γ
    P.IsAdmissible ∧
      IsFinitePhController (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33)
        (beamCtrl3H c1 0 0 M22 M23 M33) (beamCtrl3GradH c1 0 0 M22 M23 M33) ∧
      w 0 1 ≠ 0 ∧
      IsClosedLoopTrajectoryOn beamJ beamR (beamG P.Δp Γ) (beamHamiltonian κ Θ)
        (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3)
        (beamCtrl3GradH c1 0 0 M22 M23 M33) beamCtrl3K (beamState κ w) xc 0 P.L univ univ ∧
      HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t₀ 0 P.L ∧
      (∀ t, casimirFunctional (beamCasimirDensity P.Δp Γ) (beamState κ w t) (xc t) 0 0 P.L = 0) ∧
      (∀ t, xc t 0 = ∫ z in (0 : ℝ)..P.L, beamInputGain P.Δp Γ z * w t z) ∧
      HasDerivAt
        (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
          (beamState κ w t) (xc t) 0 P.L)
        (-16875 * Real.exp (-2 * t₀)) t₀ ∧
      deriv (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
        (beamState κ w t) (xc t) 0 P.L) t₀ < 0 ∧
      (t₁ < t₂ →
        closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
            (beamState κ w t₂) (xc t₂) 0 P.L <
          closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
            (beamState κ w t₁) (xc t₁) 0 P.L) := by
  intro P Γ w xc jc23 r22 r23 r33 M22 M23 M33 gc2 gc3 c1 κ Θ
  have hP : P.IsAdmissible := by norm_num [P]
  have hCtrl : IsFinitePhController (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33)
      (beamCtrl3H c1 0 0 M22 M23 M33) (beamCtrl3GradH c1 0 0 M22 M23 M33) :=
    isFinitePhController_beamCtrl3 (by norm_num [c1]) (by norm_num [r22, r23, r33])
      ((beamCtrl3M_posDef_iff M22 M23 M33).mpr (by norm_num [M22, M23, M33])).posSemidef
      jc23 0 0
  have hnz : w 0 1 ≠ 0 := by norm_num [w]
  have hκ_eq : beamMassDensity P Γ = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ by norm_num [beamMassDensity_def, P]
  have hΘ_eq : beamStiffness P Γ = fun _ ↦ (1 : ℝ) :=
    funext fun z ↦ by norm_num [beamStiffness_def, P]
  have hw_eq : w = fun t z ↦ Real.exp (-t) * ex2Phi z := rfl
  have hΓ_cd : ContDiff ℝ 3 Γ :=
    (((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))).sub
      (contDiff_const.mul (contDiff_id.pow 5))).add (contDiff_const.mul (contDiff_id.pow 6))
  have hw_cd : ContDiff ℝ 4 (Function.uncurry w) := by
    have hp : ContDiff ℝ 4 ex2Phi :=
      ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 3))).add
        (contDiff_const.mul (contDiff_id.pow 2))
    exact (Real.contDiff_exp.comp contDiff_fst.neg).mul (hp.comp contDiff_snd)
  have hdt_w : ∀ t z, deriv (fun τ ↦ w τ z) t = -Real.exp (-t) * ex2Phi z := fun t z ↦ by
    have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).mul_const (ex2Phi z)
    refine (h1.congr_deriv ?_).deriv
    simp
  have hdtt_w : ∀ t z, iteratedDeriv 2 (fun τ ↦ w τ z) t = Real.exp (-t) * ex2Phi z :=
    fun t z ↦ by
    rw [iteratedDeriv_two_eq, show (deriv fun τ ↦ w τ z) =
      fun τ ↦ -Real.exp (-τ) * ex2Phi z from funext fun τ ↦ hdt_w τ z]
    have h1 := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg).mul_const
      (ex2Phi z)
    refine (h1.congr_deriv ?_).deriv
    simp
  have hd_space : ∀ t,
      (deriv (w t) = fun z ↦ Real.exp (-t) * deriv ex2Phi z) ∧
      (iteratedDeriv 2 (w t) = fun z ↦ Real.exp (-t) * iteratedDeriv 2 ex2Phi z) ∧
      (iteratedDeriv 3 (w t) = fun z ↦ Real.exp (-t) * iteratedDeriv 3 ex2Phi z) ∧
      (iteratedDeriv 4 (w t) = fun z ↦ Real.exp (-t) * iteratedDeriv 4 ex2Phi z) := fun t ↦ by
    have h1 : deriv (w t) = fun z ↦ Real.exp (-t) * deriv ex2Phi z := funext fun z ↦ by
      rw [hw_eq]; exact deriv_const_mul_field (Real.exp (-t))
    have h2 : iteratedDeriv 2 (w t) = fun z ↦ Real.exp (-t) * iteratedDeriv 2 ex2Phi z :=
      funext fun z ↦ by rw [iteratedDeriv_two_eq, h1, deriv_const_mul_field, iteratedDeriv_two_eq]
    have h3 : iteratedDeriv 3 (w t) = fun z ↦ Real.exp (-t) * iteratedDeriv 3 ex2Phi z :=
      funext fun z ↦ by
        rw [iteratedDeriv_succ (n := 2), h2, deriv_const_mul_field, ← iteratedDeriv_succ (n := 2)]
    have h4 : iteratedDeriv 4 (w t) = fun z ↦ Real.exp (-t) * iteratedDeriv 4 ex2Phi z :=
      funext fun z ↦ by
        rw [iteratedDeriv_succ (n := 3), h3, deriv_const_mul_field, ← iteratedDeriv_succ (n := 3)]
    exact ⟨h1, h2, h3, h4⟩
  have hg_eq : ∀ z, beamInputGain P.Δp Γ z = -(ex2Phi z + 24) := fun z ↦ by
    rw [beamInputGain_def, ex2Gamma_deriv2]
    dsimp [P, ex2Phi]; ring
  have hint_w : ∀ t, (∫ z in (0 : ℝ)..P.L, beamInputGain P.Δp Γ z * w t z) =
      -(280 / 9 : ℝ) * Real.exp (-t) := fun t ↦ by
    have hL1 : P.L = 1 := rfl
    have heq : (fun z ↦ beamInputGain P.Δp Γ z * w t z) =
        fun z ↦ (-Real.exp (-t)) * ((ex2Phi z + 24) * ex2Phi z) := funext fun z ↦ by
      rw [hg_eq, hw_eq]; ring
    rw [hL1, heq, intervalIntegral.integral_const_mul, ex2_phi_integral]; ring
  have hint_wt : ∀ t, (∫ z in (0 : ℝ)..P.L, beamInputGain P.Δp Γ z * deriv (fun τ ↦ w τ z) t) =
      (280 / 9 : ℝ) * Real.exp (-t) := fun t ↦ by
    have hL1 : P.L = 1 := rfl
    have heq : (fun z ↦ beamInputGain P.Δp Γ z * deriv (fun τ ↦ w τ z) t) =
        fun z ↦ Real.exp (-t) * ((ex2Phi z + 24) * ex2Phi z) := funext fun z ↦ by
      rw [hg_eq, hdt_w]; ring
    rw [hL1, heq, intervalIntegral.integral_const_mul, ex2_phi_integral]; ring
  have hu_eq : ∀ t, coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 (xc t))
      (beamCtrl3GradH c1 0 0 M22 M23 M33) (xc t) = ![-Real.exp (-t)] := fun t ↦ by
    ext ξ; fin_cases ξ
    simp [coupledPlantInput_apply, beamCtrl3K_def, Dynamics.phOutput_def, beamCtrl3G_def,
      beamCtrl3GradH_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, xc, c1, gc2, gc3, M22,
      M23, M33]
    ring
  have hpde : ∀ t z : ℝ, eulerLagrange2ST (beamLagrangian P Γ fun t ↦ -Real.exp (-t)) w t z = 0 :=
    fun t z ↦ by
    have hwt_cd : ContDiffAt ℝ 4 (w t) z :=
      hw_cd.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
    rw [eulerLagrange2ST_beamLagrangian_eq ((hΓ_cd.of_le (by norm_num)).contDiffAt) hwt_cd,
      hκ_eq, hΘ_eq, hdtt_w, (hd_space t).2.2.2, ex2Phi_derivs.2.2.2, ex2Gamma_deriv2]
    simp only [P, mul_zero, zero_mul, add_zero]
    dsimp [ex2Phi]; ring
  have hplant : IsPdePhTrajectoryOn beamJ beamR (beamG P.Δp Γ) (beamHamiltonian κ Θ)
      (beamState κ w) (fun t ↦ coupledPlantInput beamCtrl3K (beamCtrl3G gc2 gc3 (xc t))
        (beamCtrl3GradH c1 0 0 M22 M23 M33) (xc t)) univ univ := by
    have hp := (isPdePhTrajectoryOn_beam_iff_pde isOpen_univ isOpen_univ
      (fun z _ ↦ by rw [hκ_eq]; exact one_ne_zero) ((hΓ_cd.of_le (by norm_num)).contDiffOn)
      hw_cd.contDiffOn).mpr fun t _ z _ ↦ hpde t z
    refine (isPdePhTrajectoryOn_iff ..).mpr fun t ht z hz ↦ ?_
    rw [hu_eq t]
    exact hp.hasDerivAt ht hz
  have hctrl : IsControllerTrajectoryOn (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33)
      (beamCtrl3G gc2 gc3) (beamCtrl3GradH c1 0 0 M22 M23 M33) xc
      (fun t ↦ coupledControllerInput beamCtrl3K (beamG P.Δp Γ) (beamHamiltonian κ Θ)
        (beamState κ w t) 0 P.L) univ := by
    refine (isControllerTrajectoryOn_iff ..).mpr fun t _ ↦ ?_
    have hder : HasDerivAt xc (-Real.exp (-t) • ![-(280 / 9 : ℝ), 1, 1]) t := by
      rw [hasDerivAt_pi]; intro i
      have hexp := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
      fin_cases i
      · exact ((hexp.const_mul (-(280 / 9 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by simp [xc]; ring)).congr_deriv (by simp; ring)
      · exact (hexp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
          simp [xc])).congr_deriv (by simp)
      · exact (hexp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
          simp [xc])).congr_deriv (by simp)
    refine hder.congr_deriv ?_
    have huc := coupledControllerInput_beamCtrl3 (Δp := P.Δp) (Γ := Γ) (κ := κ) (Θ := Θ)
      (w := w) (t := t) (L := P.L)
      (fun z _ ↦ by rw [show κ = beamMassDensity P Γ from rfl, hκ_eq]; exact one_ne_zero)
    rw [huc, hint_wt t]
    ext i; fin_cases i <;>
      simp [Dynamics.phVectorField_def, beamCtrl3J_def, beamCtrl3R_def, beamCtrl3G_def,
        beamCtrl3GradH_def, xc, jc23, r22, r23, r33, gc2, gc3, M22, M23, M33, c1] <;> ring
  have hcl : IsClosedLoopTrajectoryOn beamJ beamR (beamG P.Δp Γ) (beamHamiltonian κ Θ)
      (beamCtrl3J jc23) (beamCtrl3R r22 r23 r33) (beamCtrl3G gc2 gc3)
      (beamCtrl3GradH c1 0 0 M22 M23 M33) beamCtrl3K (beamState κ w) xc 0 P.L univ univ :=
    (isClosedLoopTrajectoryOn_iff ..).mpr ⟨hplant, hctrl⟩
  have hκ_cd : ContDiff ℝ 3 κ := contDiff_beamMassDensity P hΓ_cd
  have hΘ_cd : ContDiff ℝ 3 Θ := contDiff_beamStiffness P hΓ_cd
  have hbd : ∀ t, HasZeroBoundaryExchangeAt (beamHamiltonian κ Θ) (beamState κ w) t 0 P.L :=
    fun t ↦ by
    refine hasZeroBoundaryExchangeAt_beam_clamped_free isOpen_univ isOpen_univ (mem_univ t)
      (mem_univ _) (mem_univ _) (hκ_cd.of_le (by norm_num)).contDiffOn
      (hΘ_cd.differentiable (by norm_num) _) hw_cd.contDiffOn ?_ ?_ ?_ ?_
    · rw [hdt_w]; simp [ex2Phi]
    · have heq : (fun ζ ↦ deriv (fun τ ↦ w τ ζ) t) = fun ζ ↦ -Real.exp (-t) * ex2Phi ζ :=
        funext fun ζ ↦ hdt_w t ζ
      rw [heq, deriv_const_mul_field, ex2Phi_derivs.1]; norm_num
    · rw [(hd_space t).2.1, ex2Phi_derivs.2.1]; norm_num [P]
    · rw [(hd_space t).2.2.1, ex2Phi_derivs.2.2.1]; norm_num [P]
  have hcas : ∀ t, casimirFunctional
      (beamCasimirDensity P.Δp Γ) (beamState κ w t) (xc t) 0 0 P.L = 0 := fun t ↦ by
    rw [casimirFunctional_beamCasimir_beamState, hint_w t]
    simp [xc]; ring
  have hint_xc : ∀ t, xc t 0 = ∫ z in (0 : ℝ)..P.L, beamInputGain P.Δp Γ z * w t z := fun t ↦ by
    rw [hint_w t]; simp [xc]; ring
  have hd_cl : ∀ t, HasDerivAt
      (fun τ ↦ closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
        (beamState κ w τ) (xc τ) 0 P.L) (-16875 * Real.exp (-2 * t)) t := fun t ↦ by
    have hd := hasDerivAt_closedLoopHamiltonian_beamCtrl3 isOpen_univ isOpen_univ (mem_univ t)
      (by norm_num [P]) (subset_univ _) hκ_cd
      (fun z _ ↦ by rw [show κ = beamMassDensity P Γ from rfl, hκ_eq]; exact one_ne_zero)
      hΘ_cd hw_cd.contDiffOn (by norm_num [c1]) hcl (hbd t)
    refine hd.congr_deriv ?_
    have hexp : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; ring_nf
    have h15 : (1.5 : ℝ) = 3 / 2 := by norm_num
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Fin.sum_univ_two,
      beamCtrl3M_def, beamCtrl3Rsub_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      xc, Pi.smul_apply, smul_eq_mul, M22, M23, M33, r22, r23, r33, h15]
    calc _ = -16875 * (Real.exp (-t) * Real.exp (-t)) := by ring
      _ = -16875 * Real.exp (-2 * t) := by rw [hexp]
  have hneg : deriv (fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ)
      (beamCtrl3H c1 0 0 M22 M23 M33) (beamState κ w t) (xc t) 0 P.L) t₀ < 0 := by
    rw [(hd_cl t₀).deriv]
    have hpos : 0 < 16875 * Real.exp (-2 * t₀) := by positivity
    linarith
  have hstrict : t₁ < t₂ →
      closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
          (beamState κ w t₂) (xc t₂) 0 P.L <
        closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
          (beamState κ w t₁) (xc t₁) 0 P.L := fun h12 ↦
    strictAnti_of_deriv_neg
      (f := fun t ↦ closedLoopHamiltonian (beamHamiltonian κ Θ) (beamCtrl3H c1 0 0 M22 M23 M33)
        (beamState κ w t) (xc t) 0 P.L)
      (fun t ↦ by
        rw [(hd_cl t).deriv]
        have hpos : 0 < 16875 * Real.exp (-2 * t) := by positivity
        linarith)
      h12
  exact ⟨hP, hCtrl, hnz, hcl, hbd t₀, hcas, hint_xc, hd_cl t₀, hneg, hstrict⟩

end Papers.arxiv_1811_09672
