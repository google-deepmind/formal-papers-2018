module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Vallières, Malik Amir, "Trajectories
   of two identical particles on a plane in a constant magnetic field subject to non-Coulomb
   potentials", arXiv:1801.06276 (v1), https://arxiv.org/abs/1801.06276. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_06276.GeneralAndCentral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Third Non-Coulomb Potential `V₃` and Double-Well Orbits

Formalizes Section IV.iii of Vallières–Amir (`arXiv:1801.06276v1`) for the third non-Coulomb
potential `V₃(ρ) = a/ρ⁴ + b/ρ³ + c/ρ² + d/ρ - e ρ²` (Eq. (62)).

## Main declarations

* `relPolarLagrangian_pot3_scaling`, `dimlessRelHamiltonian_pot3_eq`,
  `relPolarHamiltonian_pot3_scaling`: dimensionless rescaling of the relative Lagrangian and
  Hamiltonian (Eqs. (63)–(65)).
* `effPot3_energy_sub_eq`, `relKinetic_eq_eval_polyG3`: turning-point sextic identity (Eq. (67)).
* `hasDerivAt_effPot3`, `rhsForce3`, `neg_deriv_effPot3_div_small_tendsto`,
  `neg_deriv_effPot3_div_large_tendsto`, `rhsForce3_div_small_tendsto`,
  `rhsForce3_div_large_tendsto`: exact radial force derivative and asymptotic limit ratios
  (Eqs. (68)–(74)).
* `effPot3_tendsto_atTop_nhdsWithin_zero`, `effPot3_tendsto_atTop_atTop`, `effPot3_bounded_orbit`,
  `effPot3_tendsto_atTop_of_eq`, `effPot3_tendsto_zero_of_eq`,
  `neg_deriv_effPot3_tendsto_zero_of_eq`, `effPot3_antitoneOn_of_eq`, `effPot3_escape_of_eq`,
  `effPot3_tendsto_atBot_atTop`, `neg_deriv_effPot3_pos_of_gt`, `effPot3_strictAntiOn_of_gt`,
  `effPot3_atMostOne_turningPoint_of_gt`: the `E < 1/16`, `E = 1/16`, and `E > 1/16` regimes.
* `zetaKulkarni`, `polyG3_kulkarni_factorization`, `polyG3_kulkarni_rational_witness`: Kulkarni
  sextic factorization into two real cubics (Eqs. (76)–(77)) with a rational witness.
* `polyG3_ne_zero_of_bounds`, `polyG3_pos_roots_le_four`, `polyG3_nonneg_roots_le_four`,
  `polyG3_double_well_four_roots`: Descartes' rule-of-signs `≤ 4` bound and exact 4-root
  double-well witness matching Figures 13 and 14.
* `pot3_apsidal_integral_eq`, `pot3_periodic_orbit_iff`: radial apsidal quadrature and periodic
  orbit commensurability criterion (Eqs. (66), (78)).

## Source correspondence

* `AmirVallieres.tex` (arXiv:1801.06276v1), Section IV.iii, lines 691–880.
-/

public section

namespace Papers.arxiv_1801_06276

open Filter Polynomial Set
open scoped Polynomial Real Topology

/-! ### Dimensionless rescaling and turning-point sextic `G₃` -/

/-- Dimensionless rescaling of the relative polar Lagrangian for `V₃`
(Eqs. (63)–(64)). -/
theorem relPolarLagrangian_pot3_scaling {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0) (hq : q ≠ 0)
    (a b c d e γ γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    let A := a / (lB ^ 3 * q ^ 2)
    let B' := b / (lB ^ 2 * q ^ 2)
    let Γ := c / (lB * q ^ 2)
    let Δ := d / q ^ 2
    let E := e * lB ^ 3 / q ^ 2
    relPolarLagrangian m q B (pot3 a b c d e) (lB * γ) (lB * wc * γ') (wc * dθ) =
      (q ^ 2 / lB) * dimlessRelLagrangian (dimlessPot3 A B' Γ Δ E) γ γ' dθ := by
  intro lB wc A B' Γ Δ E
  have hlB : lB ≠ 0 := by
    dsimp only [lB]
    rw [magneticLength_def]
    exact (Real.rpow_pos_of_pos (div_pos hm (sq_pos_of_ne_zero hB)) _).ne'
  have hscale : m * wc ^ 2 * lB ^ 2 = q ^ 2 / lB := dimless_scale_identity (q := q) hm hB
  have hqB : q * B = m * wc := by
    dsimp only [wc]
    rw [cyclotronFreq_def]
    field_simp [hm.ne']
  rw [relPolarLagrangian_def, dimlessRelLagrangian_def, pot3_def, dimlessPot3_def]
  have hkin :
      (m / 4) * ((lB * wc * γ') ^ 2 + (lB * γ) ^ 2 * (wc * dθ) ^ 2) +
          (q * B / 4) * (lB * γ) ^ 2 * (wc * dθ) =
        (q ^ 2 / lB) * ((γ' ^ 2 + γ ^ 2 * (dθ ^ 2 + dθ)) / 4) := by
    rw [← hscale, hqB]
    ring
  have hpot :
      a / (lB * γ) ^ 4 + b / (lB * γ) ^ 3 + c / (lB * γ) ^ 2 + d / (lB * γ) - e * (lB * γ) ^ 2 =
        (q ^ 2 / lB) * (A / γ ^ 4 + B' / γ ^ 3 + Γ / γ ^ 2 + Δ / γ - E * γ ^ 2) := by
    dsimp only [A, B', Γ, Δ, E]
    by_cases hγ : γ = 0
    · subst hγ
      simp
    · field_simp [hlB, hq, hγ]
  linarith

/-- Decomposition of the dimensionless relative Hamiltonian for `V₃` into total kinetic energy
plus `dimlessPot3` and into radial kinetic energy plus `effPot3` (Eqs. (65), (68)). -/
theorem dimlessRelHamiltonian_pot3_eq (A B Γ Δ E γ γ' dθ : ℝ) {pθ : ℝ}
    (hpθ : pθ = pThetaRel γ dθ) :
    dimlessRelHamiltonian (dimlessPot3 A B Γ Δ E) γ γ' dθ =
      relKinetic pθ γ γ' + dimlessPot3 A B Γ Δ E γ ∧
    dimlessRelHamiltonian (dimlessPot3 A B Γ Δ E) γ γ' dθ =
      γ' ^ 2 / 4 + effPot3 A B Γ Δ E pθ γ := by
  subst hpθ
  have h := dimlessRelHamiltonian_eq_effPot (dimlessPot3 A B Γ Δ E) γ γ' dθ
  have heff : effPot3 A B Γ Δ E (pThetaRel γ dθ) γ =
      relEffectivePotential (dimlessPot3 A B Γ Δ E) (pThetaRel γ dθ) γ := by
    rw [effPot3_def, relEffectivePotential_def, dimlessPot3_def]
  exact ⟨h.1.trans h.2.symm, heff.symm ▸ h.1⟩

/-- Dimensionless scaling of `relPolarHamiltonian` for `V₃` (Eq. (65)). -/
theorem relPolarHamiltonian_pot3_scaling {m q B : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hB : B ≠ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (a b c d e γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    let ρ := lB * γ
    let ρ' := lB * wc * γ'
    let θ' := wc * dθ
    let A := a / (lB ^ 3 * q ^ 2)
    let B' := b / (lB ^ 2 * q ^ 2)
    let Γ := c / (lB * q ^ 2)
    let Δ := d / q ^ 2
    let E := e * lB ^ 3 / q ^ 2
    relPolarHamiltonian m q B (pot3 a b c d e) ρ (m * ρ' / 2)
        ((2 * m * ρ ^ 2 * θ' + q * B * ρ ^ 2) / 4) =
      (q ^ 2 / lB) * dimlessRelHamiltonian (dimlessPot3 A B' Γ Δ E) γ γ' dθ := by
  intro lB wc ρ ρ' θ' A B' Γ Δ E
  have hlB : lB ≠ 0 := by
    dsimp only [lB]
    rw [magneticLength_def]
    exact (Real.rpow_pos_of_pos (div_pos hm (sq_pos_of_ne_zero hB)) _).ne'
  rw [relPolarHamiltonian_eq_energy hm.ne' (mul_ne_zero hlB hγ)]
  have hscale := dimless_scale_identity (q := q) hm hB
  rw [dimlessRelHamiltonian_def, pot3_def, dimlessPot3_def]
  have hkin :
      (m / 4) * (ρ' ^ 2 + ρ ^ 2 * θ' ^ 2) =
        (q ^ 2 / lB) * ((γ' ^ 2 + γ ^ 2 * dθ ^ 2) / 4) := by
    dsimp only [ρ, ρ', θ']
    rw [← hscale]
    ring
  have hpot :
      a / ρ ^ 4 + b / ρ ^ 3 + c / ρ ^ 2 + d / ρ - e * ρ ^ 2 =
        (q ^ 2 / lB) * (A / γ ^ 4 + B' / γ ^ 3 + Γ / γ ^ 2 + Δ / γ - E * γ ^ 2) := by
    dsimp only [ρ, A, B', Γ, Δ, E]
    field_simp [hlB, hq, hγ]
  linarith

/-- Turning-point identity relating `H - effPot3` to the sextic polynomial `polyG3` (Eq. (67)). -/
theorem effPot3_energy_sub_eq (A B Γ Δ E pθ H : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    H - effPot3 A B Γ Δ E pθ γ = (polyG3 A B Γ Δ E pθ H).eval γ / (16 * γ ^ 4) := by
  rw [effPot3_def, polyG3_eval]
  field_simp [hγ]
  ring

/-- Radial kinetic equation `4 γ⁴ γ'² = G₃(γ)` along an orbit of energy `H` (Eq. (67)). -/
theorem relKinetic_eq_eval_polyG3 (A B Γ Δ E pθ H γ' : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot3 A B Γ Δ E pθ γ) :
    4 * γ ^ 4 * γ' ^ 2 = (polyG3 A B Γ Δ E pθ H).eval γ := by
  have hsub : H - effPot3 A B Γ Δ E pθ γ = γ' ^ 2 / 4 := by linarith
  have hpol := effPot3_energy_sub_eq A B Γ Δ E pθ H hγ
  rw [hsub] at hpol
  have hden : (16 : ℝ) * γ ^ 4 ≠ 0 := by positivity
  have hmul := congrArg (· * (16 * γ ^ 4)) hpol
  field_simp [hden] at hmul
  linarith

/-! ### Radial force derivative and asymptotic limit ratios -/

/-- Exact derivative of the effective potential `effPot3` for `γ ≠ 0` (Eq. (69)). -/
theorem hasDerivAt_effPot3 (A B Γ Δ E pθ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    HasDerivAt (effPot3 A B Γ Δ E pθ)
      (-(4 * A / γ ^ 5 + 3 * B / γ ^ 4 + 2 * (Γ + pθ ^ 2) / γ ^ 3 +
          Δ / γ ^ 2 - 2 * (1 / 16 - E) * γ)) γ := by
  have heq : (effPot3 A B Γ Δ E pθ) =ᶠ[𝓝 γ]
      fun r ↦ A * r ^ (-4 : ℤ) + B * r ^ (-3 : ℤ) + (Γ + pθ ^ 2) * r ^ (-2 : ℤ) +
        Δ * r ^ (-1 : ℤ) - pθ / 2 + (1 / 16 - E) * r ^ 2 := by
    filter_upwards [eventually_ne_nhds hγ] with r hr
    rw [effPot3_def]
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hr]
    ring
  have h4 := (hasDerivAt_zpow (-4 : ℤ) γ (Or.inl hγ)).const_mul A
  have h3 := (hasDerivAt_zpow (-3 : ℤ) γ (Or.inl hγ)).const_mul B
  have h2 := (hasDerivAt_zpow (-2 : ℤ) γ (Or.inl hγ)).const_mul (Γ + pθ ^ 2)
  have h1 := (hasDerivAt_zpow (-1 : ℤ) γ (Or.inl hγ)).const_mul Δ
  have hq := (hasDerivAt_pow 2 γ).const_mul (1 / 16 - E)
  have htot := (((((h4.add h3).add h2).add h1).sub_const (pθ / 2)).add hq).congr_of_eventuallyEq
    heq
  refine htot.congr_deriv ?_
  norm_num [zpow_neg, zpow_ofNat]
  field_simp [hγ]
  ring

/-- Exact radial force `-∂V_eff/∂γ` for `γ ≠ 0` (Eq. (69)). -/
theorem neg_deriv_effPot3_eq (A B Γ Δ E pθ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    -deriv (effPot3 A B Γ Δ E pθ) γ =
      4 * A / γ ^ 5 + 3 * B / γ ^ 4 + 2 * (Γ + pθ ^ 2) / γ ^ 3 +
        Δ / γ ^ 2 - 2 * (1 / 16 - E) * γ := by
  rw [(hasDerivAt_effPot3 A B Γ Δ E pθ hγ).deriv]
  ring

/-- Right-hand side of Eq. (69) with numerical differentiation multiplicities omitted:
`-(1/16 - E) γ + A/γ⁵ + B/γ⁴ + (Γ + p_θ²)/γ³ + Δ/γ²`. -/
noncomputable def rhsForce3 (A B Γ Δ E pθ γ : ℝ) : ℝ :=
  -(1 / 16 - E) * γ + A / γ ^ 5 + B / γ ^ 4 + (Γ + pθ ^ 2) / γ ^ 3 + Δ / γ ^ 2

lemma rhsForce3_def (A B Γ Δ E pθ γ : ℝ) :
    rhsForce3 A B Γ Δ E pθ γ =
      -(1 / 16 - E) * γ + A / γ ^ 5 + B / γ ^ 4 + (Γ + pθ ^ 2) / γ ^ 3 + Δ / γ ^ 2 := (rfl)

private lemma tendsto_inv_tail4 (c c₆ c₅ c₄ c₃ : ℝ) :
    Tendsto (fun γ : ℝ ↦ c + c₆ * γ⁻¹ ^ 6 + c₅ * γ⁻¹ ^ 5 + c₄ * γ⁻¹ ^ 4 + c₃ * γ⁻¹ ^ 3)
      atTop (𝓝 c) := by
  have hinv : Tendsto (fun γ : ℝ ↦ γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((tendsto_const_nhds (x := c).add ((hinv.pow 6).const_mul c₆)).add
    ((hinv.pow 5).const_mul c₅)).add ((hinv.pow 4).const_mul c₄)).add
    ((hinv.pow 3).const_mul c₃)
  rwa [show c + c₆ * (0 : ℝ) ^ 6 + c₅ * (0 : ℝ) ^ 5 + c₄ * (0 : ℝ) ^ 4 + c₃ * (0 : ℝ) ^ 3 = c by
    ring] at h

/-- Small-radius limit ratio of the exact radial force `-∂V_eff/∂γ` against `A / γ⁵`:
equals `4` as `γ → 0⁺` (Eq. (70), exact derivative scaling). -/
theorem neg_deriv_effPot3_div_small_tendsto {A : ℝ} (hA : A ≠ 0) (B Γ Δ E pθ : ℝ) :
    Tendsto (fun γ ↦ (-deriv (effPot3 A B Γ Δ E pθ) γ) / (A / γ ^ 5)) (𝓝[>] 0) (𝓝 4) := by
  have heq : (fun γ ↦ (-deriv (effPot3 A B Γ Δ E pθ) γ) / (A / γ ^ 5)) =ᶠ[𝓝[>] 0]
      fun γ ↦ 4 + (3 * B / A) * γ + (2 * (Γ + pθ ^ 2) / A) * γ ^ 2 +
        (Δ / A) * γ ^ 3 - (2 * (1 / 16 - E) / A) * γ ^ 6 := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [neg_deriv_effPot3_eq A B Γ Δ E pθ hγne]
    field_simp [hA, hγne]
  rw [tendsto_congr' heq]
  have hcont : Continuous (fun γ : ℝ ↦ 4 + (3 * B / A) * γ + (2 * (Γ + pθ ^ 2) / A) * γ ^ 2 +
      (Δ / A) * γ ^ 3 - (2 * (1 / 16 - E) / A) * γ ^ 6) := by fun_prop
  have hlim := (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  rwa [show (4 + (3 * B / A) * (0 : ℝ) + (2 * (Γ + pθ ^ 2) / A) * 0 ^ 2 +
    (Δ / A) * 0 ^ 3 - (2 * (1 / 16 - E) / A) * 0 ^ 6) = 4 by ring] at hlim

/-- Large-radius limit ratio of the exact radial force `-∂V_eff/∂γ` against `-(1/16 - E) γ`:
equals `2` as `γ → +∞` (Eq. (73), exact derivative scaling). -/
theorem neg_deriv_effPot3_div_large_tendsto (A B Γ Δ : ℝ) {E : ℝ} (hE : E ≠ 1 / 16) (pθ : ℝ) :
    Tendsto (fun γ ↦ (-deriv (effPot3 A B Γ Δ E pθ) γ) / (-(1 / 16 - E) * γ)) atTop (𝓝 2) := by
  set c : ℝ := -(1 / 16 - E)
  have hc : c ≠ 0 := fun h ↦ hE (by dsimp only [c] at h; linarith)
  have heq : (fun γ ↦ (-deriv (effPot3 A B Γ Δ E pθ) γ) / (c * γ)) =ᶠ[atTop]
      fun γ ↦ 2 + (4 * A / c) * γ⁻¹ ^ 6 + (3 * B / c) * γ⁻¹ ^ 5 +
        (2 * (Γ + pθ ^ 2) / c) * γ⁻¹ ^ 4 + (Δ / c) * γ⁻¹ ^ 3 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := hγ.ne'
    rw [neg_deriv_effPot3_eq A B Γ Δ E pθ hγne,
      show 1 / 16 - E = -c by dsimp only [c]; ring]
    field_simp [hc, hγne]
    ring
  rw [tendsto_congr' heq]
  exact tendsto_inv_tail4 2 _ _ _ _

/-- Small-radius limit ratio of `rhsForce3` against `A / γ⁵`: equals `1` as `γ → 0⁺`
(Eqs. (70)–(71)). -/
theorem rhsForce3_div_small_tendsto {A : ℝ} (hA : A ≠ 0) (B Γ Δ E pθ : ℝ) :
    Tendsto (fun γ ↦ rhsForce3 A B Γ Δ E pθ γ / (A / γ ^ 5)) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun γ ↦ rhsForce3 A B Γ Δ E pθ γ / (A / γ ^ 5)) =ᶠ[𝓝[>] 0]
      fun γ ↦ 1 + (B / A) * γ + ((Γ + pθ ^ 2) / A) * γ ^ 2 +
        (Δ / A) * γ ^ 3 - ((1 / 16 - E) / A) * γ ^ 6 := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [rhsForce3_def]
    field_simp [hA, hγne]
    ring
  rw [tendsto_congr' heq]
  have hcont : Continuous (fun γ : ℝ ↦ 1 + (B / A) * γ + ((Γ + pθ ^ 2) / A) * γ ^ 2 +
      (Δ / A) * γ ^ 3 - ((1 / 16 - E) / A) * γ ^ 6) := by fun_prop
  have hlim := (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  rwa [show (1 + (B / A) * (0 : ℝ) + ((Γ + pθ ^ 2) / A) * 0 ^ 2 +
    (Δ / A) * 0 ^ 3 - ((1 / 16 - E) / A) * 0 ^ 6) = 1 by ring] at hlim

/-- Large-radius limit ratio of `rhsForce3` against `-(1/16 - E) γ`: equals `1` as `γ → +∞`
(correcting the `γ → 0⁺` typo in Eq. (73), `AmirVallieres.tex:792`; Eq. (74)). -/
theorem rhsForce3_div_large_tendsto (A B Γ Δ : ℝ) {E : ℝ} (hE : E ≠ 1 / 16) (pθ : ℝ) :
    Tendsto (fun γ ↦ rhsForce3 A B Γ Δ E pθ γ / (-(1 / 16 - E) * γ)) atTop (𝓝 1) := by
  set c : ℝ := -(1 / 16 - E)
  have hc : c ≠ 0 := fun h ↦ hE (by dsimp only [c] at h; linarith)
  have heq : (fun γ ↦ rhsForce3 A B Γ Δ E pθ γ / (c * γ)) =ᶠ[atTop]
      fun γ ↦ 1 + (A / c) * γ⁻¹ ^ 6 + (B / c) * γ⁻¹ ^ 5 +
        ((Γ + pθ ^ 2) / c) * γ⁻¹ ^ 4 + (Δ / c) * γ⁻¹ ^ 3 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := hγ.ne'
    rw [rhsForce3_def]
    change (c * γ + A / γ ^ 5 + B / γ ^ 4 + (Γ + pθ ^ 2) / γ ^ 3 + Δ / γ ^ 2) / (c * γ) = _
    field_simp [hc, hγne]
  rw [tendsto_congr' heq]
  exact tendsto_inv_tail4 1 _ _ _ _

/-! ### Energy and coupling regimes (`E < 1/16`, `E = 1/16`, `E > 1/16`) -/

private lemma effPot3_eventuallyEq_large (A B Γ Δ E pθ : ℝ) :
    effPot3 A B Γ Δ E pθ =ᶠ[atTop]
      fun γ ↦ γ ^ 2 * ((1 / 16 - E) + (-pθ / 2) * γ⁻¹ ^ 2 + Δ * γ⁻¹ ^ 3 +
        (Γ + pθ ^ 2) * γ⁻¹ ^ 4 + B * γ⁻¹ ^ 5 + A * γ⁻¹ ^ 6) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hγne : γ ≠ 0 := hγ.ne'
  rw [effPot3_def]
  field_simp [hγne]
  ring

private lemma effPot3_large_bracket_tendsto (A B Γ Δ E pθ : ℝ) :
    Tendsto (fun γ : ℝ ↦ (1 / 16 - E) + (-pθ / 2) * γ⁻¹ ^ 2 + Δ * γ⁻¹ ^ 3 +
        (Γ + pθ ^ 2) * γ⁻¹ ^ 4 + B * γ⁻¹ ^ 5 + A * γ⁻¹ ^ 6)
      atTop (𝓝 (1 / 16 - E)) := by
  have hinv : Tendsto (fun γ : ℝ ↦ γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((((tendsto_const_nhds (x := 1 / 16 - E).add ((hinv.pow 2).const_mul (-pθ / 2))).add
    ((hinv.pow 3).const_mul Δ)).add ((hinv.pow 4).const_mul (Γ + pθ ^ 2))).add
    ((hinv.pow 5).const_mul B)).add ((hinv.pow 6).const_mul A)
  rwa [show (1 / 16 - E) + (-pθ / 2) * (0 : ℝ) ^ 2 + Δ * 0 ^ 3 +
    (Γ + pθ ^ 2) * 0 ^ 4 + B * 0 ^ 5 + A * 0 ^ 6 = 1 / 16 - E by ring] at h

/-- Short-range repulsive barrier: when `A > 0`, `effPot3` tends to `+∞` as `γ → 0⁺`
(Eq. (72)). -/
theorem effPot3_tendsto_atTop_nhdsWithin_zero {A : ℝ} (hA : 0 < A) (B Γ Δ E pθ : ℝ) :
    Tendsto (effPot3 A B Γ Δ E pθ) (𝓝[>] 0) atTop := by
  have heq : effPot3 A B Γ Δ E pθ =ᶠ[𝓝[>] 0]
      fun γ ↦ γ⁻¹ ^ 4 * (A + B * γ + (Γ + pθ ^ 2) * γ ^ 2 + Δ * γ ^ 3 -
        (pθ / 2) * γ ^ 4 + (1 / 16 - E) * γ ^ 6) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [effPot3_def]
    field_simp [hγne]
    ring
  rw [tendsto_congr' heq]
  have hpow : Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 4) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hcont : Continuous (fun γ : ℝ ↦ A + B * γ + (Γ + pθ ^ 2) * γ ^ 2 + Δ * γ ^ 3 -
      (pθ / 2) * γ ^ 4 + (1 / 16 - E) * γ ^ 6) := by fun_prop
  have hbr := (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  rw [show (A + B * (0 : ℝ) + (Γ + pθ ^ 2) * 0 ^ 2 + Δ * 0 ^ 3 -
    (pθ / 2) * 0 ^ 4 + (1 / 16 - E) * 0 ^ 6) = A by ring] at hbr
  exact hpow.atTop_mul_pos hA hbr

/-- Confining large-radius regime `E < 1/16`: `effPot3` tends to `+∞` as `γ → +∞`
(Eq. (75), Figure 10). -/
theorem effPot3_tendsto_atTop_atTop (A B Γ Δ : ℝ) {E : ℝ} (hE : E < 1 / 16) (pθ : ℝ) :
    Tendsto (effPot3 A B Γ Δ E pθ) atTop atTop := by
  rw [tendsto_congr' (effPot3_eventuallyEq_large A B Γ Δ E pθ)]
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_pos (by linarith)
    (effPot3_large_bracket_tendsto A B Γ Δ E pθ)

/-- Confined radial motion for `V₃` when `A > 0` and `E < 1/16`: every energetically allowed
radius lies in a compact positive interval `[γ_min, γ_max]` (Eqs. (72), (75)). -/
theorem effPot3_bounded_orbit {A : ℝ} (hA : 0 < A) (B Γ Δ : ℝ) {E : ℝ} (hE : E < 1 / 16)
    (pθ H : ℝ) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ γmin ≤ γmax ∧
      ∀ γ : ℝ, 0 < γ → effPot3 A B Γ Δ E pθ γ ≤ H → γmin ≤ γ ∧ γ ≤ γmax :=
  bounded_orbit_of_effectivePotential_tendsto
    (effPot3_tendsto_atTop_nhdsWithin_zero hA B Γ Δ E pθ)
    (effPot3_tendsto_atTop_atTop A B Γ Δ hE pθ) H

/-- Critical regime `E = 1/16`: `effPot3` approaches the finite asymptotic constant `-p_θ / 2`
as `γ → +∞` (Figure 11, `AmirVallieres.tex:806, 860`). -/
theorem effPot3_tendsto_atTop_of_eq (A B Γ Δ pθ : ℝ) :
    Tendsto (effPot3 A B Γ Δ (1 / 16) pθ) atTop (𝓝 (-pθ / 2)) := by
  have heq : effPot3 A B Γ Δ (1 / 16) pθ =ᶠ[atTop]
      fun γ ↦ -pθ / 2 + Δ * γ⁻¹ + (Γ + pθ ^ 2) * γ⁻¹ ^ 2 + B * γ⁻¹ ^ 3 + A * γ⁻¹ ^ 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := hγ.ne'
    rw [effPot3_def]
    field_simp [hγne]
    ring
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun γ : ℝ ↦ γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((tendsto_const_nhds (x := -pθ / 2).add (hinv.const_mul Δ)).add
    ((hinv.pow 2).const_mul (Γ + pθ ^ 2))).add ((hinv.pow 3).const_mul B)).add
    ((hinv.pow 4).const_mul A)
  rwa [show -pθ / 2 + Δ * (0 : ℝ) + (Γ + pθ ^ 2) * 0 ^ 2 + B * 0 ^ 3 + A * 0 ^ 4 = -pθ / 2 by
    ring] at h

/-- For `E = 1/16` and `p_θ = 0`, `effPot3` tends to `0` as `γ → +∞` (Figure 11). -/
theorem effPot3_tendsto_zero_of_eq (A B Γ Δ : ℝ) :
    Tendsto (effPot3 A B Γ Δ (1 / 16) 0) atTop (𝓝 0) := by
  simpa only [neg_zero, zero_div] using effPot3_tendsto_atTop_of_eq A B Γ Δ 0

/-- In the critical regime `E = 1/16`, the radial force `-∂V_eff/∂γ` vanishes as `γ → +∞`
(`AmirVallieres.tex:806, 860`). -/
theorem neg_deriv_effPot3_tendsto_zero_of_eq (A B Γ Δ pθ : ℝ) :
    Tendsto (fun γ ↦ -deriv (effPot3 A B Γ Δ (1 / 16) pθ) γ) atTop (𝓝 0) := by
  have heq : (fun γ ↦ -deriv (effPot3 A B Γ Δ (1 / 16) pθ) γ) =ᶠ[atTop]
      fun γ ↦ 4 * A * γ⁻¹ ^ 5 + 3 * B * γ⁻¹ ^ 4 + 2 * (Γ + pθ ^ 2) * γ⁻¹ ^ 3 +
        Δ * γ⁻¹ ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := hγ.ne'
    rw [neg_deriv_effPot3_eq A B Γ Δ (1 / 16) pθ hγne]
    field_simp [hγne]
    ring
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun γ : ℝ ↦ γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((((hinv.pow 5).const_mul (4 * A)).add ((hinv.pow 4).const_mul (3 * B))).add
    ((hinv.pow 3).const_mul (2 * (Γ + pθ ^ 2)))).add ((hinv.pow 2).const_mul Δ)
  rwa [show 4 * A * (0 : ℝ) ^ 5 + 3 * B * 0 ^ 4 + 2 * (Γ + pθ ^ 2) * 0 ^ 3 + Δ * 0 ^ 2 = 0 by
    ring] at h

/-- In the critical regime `E = 1/16` with `A, B, Γ + p_θ², Δ ≥ 0`, the radial force is
nonnegative everywhere on `(0, +∞)` and `effPot3` is antitone on `(0, +∞)`. -/
theorem effPot3_antitoneOn_of_eq {A B Γ Δ pθ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ + pθ ^ 2) (hΔ : 0 ≤ Δ) :
    AntitoneOn (effPot3 A B Γ Δ (1 / 16) pθ) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun _ hγ ↦
      (hasDerivAt_effPot3 A B Γ Δ (1 / 16) pθ (ne_of_gt hγ)).continuousAt.continuousWithinAt)
    (fun _ hγ ↦ by
      rw [interior_Ioi] at hγ
      exact (hasDerivAt_effPot3 A B Γ Δ (1 / 16) pθ
        (ne_of_gt hγ)).differentiableAt.differentiableWithinAt)
    (fun γ hγ ↦ by
      rw [interior_Ioi] at hγ
      rw [(hasDerivAt_effPot3 A B Γ Δ (1 / 16) pθ (ne_of_gt hγ)).deriv]
      have hpos : 0 < γ := hγ
      have hnonneg :
          0 ≤ 4 * A / γ ^ 5 + 3 * B / γ ^ 4 + 2 * (Γ + pθ ^ 2) / γ ^ 3 + Δ / γ ^ 2 := by
        positivity
      linarith)

/-- Outward escape in the critical regime `E = 1/16` with nonnegative repulsive parameters:
once `effPot3 γ₀ ≤ H`, every larger radius `γ ≥ γ₀` remains energetically accessible
(Figure 11, `AmirVallieres.tex:806`). -/
theorem effPot3_escape_of_eq {A B Γ Δ pθ γ₀ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ + pθ ^ 2) (hΔ : 0 ≤ Δ) (hγ₀ : 0 < γ₀) :
    ∀ H : ℝ, effPot3 A B Γ Δ (1 / 16) pθ γ₀ ≤ H →
      ∀ γ : ℝ, γ₀ ≤ γ → effPot3 A B Γ Δ (1 / 16) pθ γ ≤ H :=
  fun _ hH _ hle ↦ (effPot3_antitoneOn_of_eq hA hB hΓ hΔ hγ₀ (hγ₀.trans_le hle) hle).trans hH

/-- Deconfining regime `E > 1/16`: `effPot3` tends to `-∞` as `γ → +∞` (Figure 12,
`AmirVallieres.tex:806`). -/
theorem effPot3_tendsto_atBot_atTop (A B Γ Δ : ℝ) {E : ℝ} (hE : 1 / 16 < E) (pθ : ℝ) :
    Tendsto (effPot3 A B Γ Δ E pθ) atTop atBot := by
  rw [tendsto_congr' (effPot3_eventuallyEq_large A B Γ Δ E pθ)]
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_neg (by linarith)
    (effPot3_large_bracket_tendsto A B Γ Δ E pθ)

/-- Strictly positive (repulsive) radial force everywhere on `(0, +∞)` when `E > 1/16` and
`A, B, Γ + p_θ², Δ ≥ 0` (Figure 12, `AmirVallieres.tex:806`). -/
theorem neg_deriv_effPot3_pos_of_gt {A B Γ Δ E pθ γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ + pθ ^ 2) (hΔ : 0 ≤ Δ)
    (hE : 1 / 16 < E) (hγ : 0 < γ) :
    0 < -deriv (effPot3 A B Γ Δ E pθ) γ := by
  rw [neg_deriv_effPot3_eq A B Γ Δ E pθ hγ.ne']
  have h1 : 0 ≤ 4 * A / γ ^ 5 + 3 * B / γ ^ 4 + 2 * (Γ + pθ ^ 2) / γ ^ 3 + Δ / γ ^ 2 := by
    positivity
  have h2 : 0 < 2 * (E - 1 / 16) * γ := mul_pos (mul_pos (by norm_num) (by linarith)) hγ
  linarith

/-- Strict decrease of `effPot3` on `(0, +∞)` when `E > 1/16` and `A, B, Γ + p_θ², Δ ≥ 0`. -/
theorem effPot3_strictAntiOn_of_gt {A B Γ Δ E pθ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ + pθ ^ 2) (hΔ : 0 ≤ Δ) (hE : 1 / 16 < E) :
    StrictAntiOn (effPot3 A B Γ Δ E pθ) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hγ ↦ (hasDerivAt_effPot3 A B Γ Δ E pθ (ne_of_gt hγ)).continuousAt.continuousWithinAt)
    (fun _ hγ ↦ by
      rw [interior_Ioi] at hγ
      linarith [neg_deriv_effPot3_pos_of_gt hA hB hΓ hΔ hE hγ])

/-- No bounded orbits when `E > 1/16` and `A, B, Γ + p_θ², Δ ≥ 0`: there is at most one positive
turning point at any energy `H`, and every sufficiently large radius is energetically allowed
(Figure 12, `AmirVallieres.tex:806`). -/
theorem effPot3_atMostOne_turningPoint_of_gt {A B Γ Δ E pθ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ + pθ ^ 2) (hΔ : 0 ≤ Δ) (hE : 1 / 16 < E) (H : ℝ) :
    (∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ →
      (polyG3 A B Γ Δ E pθ H).eval γ₁ = 0 → (polyG3 A B Γ Δ E pθ H).eval γ₂ = 0 → γ₁ = γ₂) ∧
    (∃ M : ℝ, ∀ γ : ℝ, M ≤ γ → effPot3 A B Γ Δ E pθ γ < H) := by
  refine ⟨fun γ₁ γ₂ hγ₁ hγ₂ h1 h2 ↦ ?_,
    eventually_atTop.mp ((effPot3_tendsto_atBot_atTop A B Γ Δ hE pθ).eventually_lt_atBot H)⟩
  have he1 : effPot3 A B Γ Δ E pθ γ₁ = H := by
    have h := effPot3_energy_sub_eq A B Γ Δ E pθ H hγ₁.ne'; rw [h1, zero_div] at h; linarith
  have he2 : effPot3 A B Γ Δ E pθ γ₂ = H := by
    have h := effPot3_energy_sub_eq A B Γ Δ E pθ H hγ₂.ne'; rw [h2, zero_div] at h; linarith
  exact (effPot3_strictAntiOn_of_gt hA hB hΓ hΔ hE).injOn hγ₁ hγ₂ (he1.trans he2.symm)

/-! ### Kulkarni sextic factorization (Eqs. (76)–(77)) -/

/-- Auxiliary parameter `ζ = -16 / (16 E - 1)` in Kulkarni's sextic restriction
(Eqs. (76)–(77)). -/
noncomputable def zetaKulkarni (E : ℝ) : ℝ := -16 / (16 * E - 1)

lemma zetaKulkarni_def (E : ℝ) : zetaKulkarni E = -16 / (16 * E - 1) := (rfl)

/-- Kulkarni sextic factorization (Eqs. (76)–(77)): under the algebraic restriction on
`A` with `16 E - 1 ≠ 0`, `D = 4 ζ (p_θ + 2 H)² - 64 (Γ + p_θ²) ≠ 0`, and `0 ≤ ζ D`, the
turning-point sextic `polyG3` factors over `ℝ[X]` as `(16 E - 1) * P₁ * P₂` for two monic real
cubics `P₁, P₂`, so `G₃(γ) = 0` is algebraically solvable by Cardano's formula. -/
theorem polyG3_kulkarni_factorization {A B Γ Δ E pθ H : ℝ}
    (hE : 16 * E - 1 ≠ 0)
    (hD : 4 * zetaKulkarni E * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2) ≠ 0)
    (hζD : 0 ≤ zetaKulkarni E * (4 * zetaKulkarni E * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2)))
    (hA : A = zetaKulkarni E * Δ ^ 2 / 4 -
      (Δ * pθ * zetaKulkarni E + 2 * Δ * H * zetaKulkarni E + 4 * B) ^ 2 /
        (4 * zetaKulkarni E * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2))) :
    let ζ := zetaKulkarni E
    let D := 4 * ζ * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2)
    let u := -ζ * (pθ + 2 * H) / 4
    let v := ζ * Δ / 2
    let w := √(ζ * D) / 8
    let z := -ζ * (Δ * pθ * ζ + 2 * Δ * H * ζ + 4 * B) / (8 * w)
    let P₁ : ℝ[X] := X ^ 3 + C (u - w) * X + C (v - z)
    let P₂ : ℝ[X] := X ^ 3 + C (u + w) * X + C (v + z)
    polyG3 A B Γ Δ E pθ H = C (16 * E - 1) * (P₁ * P₂) := by
  intro ζ D u v w z P₁ P₂
  have hζ_ne : ζ ≠ 0 := by
    dsimp only [ζ]; rw [zetaKulkarni_def]; exact div_ne_zero (by norm_num) hE
  have hζD' : 0 ≤ ζ * D := hζD
  have hζD_pos : 0 < ζ * D := lt_of_le_of_ne hζD' (Ne.symm (mul_ne_zero hζ_ne hD))
  have hw_ne : w ≠ 0 := (div_pos (Real.sqrt_pos.2 hζD_pos) (by norm_num)).ne'
  have hw_sq : w ^ 2 = ζ * D / 64 := by dsimp only [w]; rw [div_pow, Real.sq_sqrt hζD']; norm_num
  have h16ζ : (16 * E - 1) * ζ = -16 := by dsimp only [ζ]; rw [zetaKulkarni_def]; field_simp [hE]
  have hc4 : (16 * E - 1) * (2 * u) = 8 * pθ + 16 * H := by
    dsimp only [u]; linear_combination -((pθ + 2 * H) / 2) * h16ζ
  have hc3 : (16 * E - 1) * (2 * v) = -16 * Δ := by dsimp only [v]; linear_combination Δ * h16ζ
  have hc2 : (16 * E - 1) * (u ^ 2 - w ^ 2) = -16 * Γ - 16 * pθ ^ 2 := by
    rw [show u ^ 2 - w ^ 2 = ζ * (Γ + pθ ^ 2) by rw [hw_sq]; dsimp only [u, D]; ring]
    linear_combination (Γ + pθ ^ 2) * h16ζ
  have hc1 : (16 * E - 1) * (2 * u * v - 2 * w * z) = -16 * B := by
    rw [show 2 * u * v - 2 * w * z = ζ * B by dsimp only [u, v, z]; field_simp [hw_ne]; ring]
    linear_combination B * h16ζ
  have hc0 : (16 * E - 1) * (v ^ 2 - z ^ 2) = -16 * A := by
    have hz_sq : z ^ 2 = ζ * (Δ * pθ * ζ + 2 * Δ * H * ζ + 4 * B) ^ 2 / D := by
      dsimp only [z]; rw [div_pow, mul_pow, mul_pow, hw_sq]; field_simp [hζ_ne, hD]; ring
    rw [show v ^ 2 - z ^ 2 = ζ * A by rw [hA, hz_sq]; dsimp only [v, D]; ring]
    linear_combination A * h16ζ
  have hexp : C (16 * E - 1) * (P₁ * P₂) =
      C (16 * E - 1) * X ^ 6 + C ((16 * E - 1) * (2 * u)) * X ^ 4 +
        C ((16 * E - 1) * (2 * v)) * X ^ 3 + C ((16 * E - 1) * (u ^ 2 - w ^ 2)) * X ^ 2 +
        C ((16 * E - 1) * (2 * u * v - 2 * w * z)) * X + C ((16 * E - 1) * (v ^ 2 - z ^ 2)) := by
    dsimp only [P₁, P₂]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    ring
  rw [hexp, hc4, hc3, hc2, hc1, hc0, polyG3_def]

/-- Non-vacuity and concrete rational witness for Kulkarni's sextic factorization:
at `(A, B, Γ, Δ, E, p_θ, H) = (12, 0, -3, 2, 0, 0, 1/2)`, all restriction hypotheses hold and
`G₃(γ) = -(γ³ - 12 γ + 24)(γ³ + 4 γ + 8)`. -/
theorem polyG3_kulkarni_rational_witness :
    let A : ℝ := 12; let B : ℝ := 0; let Γ : ℝ := -3; let Δ : ℝ := 2
    let E : ℝ := 0; let pθ : ℝ := 0; let H : ℝ := 1 / 2
    16 * E - 1 ≠ 0 ∧
    4 * zetaKulkarni E * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2) ≠ 0 ∧
    0 ≤ zetaKulkarni E * (4 * zetaKulkarni E * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2)) ∧
    A = zetaKulkarni E * Δ ^ 2 / 4 -
      (Δ * pθ * zetaKulkarni E + 2 * Δ * H * zetaKulkarni E + 4 * B) ^ 2 /
        (4 * zetaKulkarni E * (pθ + 2 * H) ^ 2 - 64 * (Γ + pθ ^ 2)) ∧
    polyG3 A B Γ Δ E pθ H =
      C (-1) * ((X ^ 3 - C 12 * X + C 24) * (X ^ 3 + C 4 * X + C 8)) := by
  dsimp only
  have hζ : zetaKulkarni 0 = 16 := by rw [zetaKulkarni_def]; norm_num
  refine ⟨by norm_num, by rw [hζ]; norm_num, by rw [hζ]; norm_num, by rw [hζ]; norm_num, ?_⟩
  rw [polyG3_def]
  norm_num
  simp only [map_ofNat]
  ring

/-! ### Descartes' rule of signs (`≤ 4` turning points) and double-well 4-root witness -/

/-- Under `A > 0`, `polyG3` is nonzero (its constant term is `-16 A ≠ 0`). -/
theorem polyG3_ne_zero_of_bounds {A B Γ Δ E pθ H : ℝ} (hA : 0 < A) :
    polyG3 A B Γ Δ E pθ H ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp only [polyG3_eval, eval_zero] at hev
  linarith

private lemma polyG3_coeff (A B Γ Δ E pθ H : ℝ) (n : ℕ) :
    (polyG3 A B Γ Δ E pθ H).coeff n =
      if n = 6 then 16 * E - 1
      else if n = 4 then 8 * pθ + 16 * H
      else if n = 3 then -16 * Δ
      else if n = 2 then -16 * Γ - 16 * pθ ^ 2
      else if n = 1 then -16 * B
      else if n = 0 then -16 * A
      else 0 := by
  rw [polyG3_def]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;>
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] <;>
    norm_num

private lemma polyG3_natDegree_eq_six {A B Γ Δ E pθ H : ℝ} (hE : E < 1 / 16) :
    (polyG3 A B Γ Δ E pθ H).natDegree = 6 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [polyG3_coeff]
    split_ifs <;> first | rfl | omega
  · apply le_natDegree_of_ne_zero
    rw [polyG3_coeff]
    norm_num
    linarith

/-- Descartes' rule of signs for `G₃` (`AmirVallieres.tex:822`): under the bounded-motion
conditions `A > 0` and `E < 1/16`, `polyG3` has at most 4 positive real roots (counted with
multiplicity). -/
theorem polyG3_pos_roots_le_four {A B Γ Δ E pθ H : ℝ} (hA : 0 < A) (hE : E < 1 / 16) :
    (polyG3 A B Γ Δ E pθ H).roots.countP (0 < ·) ≤ 4 := by
  refine (Polynomial.roots_countP_pos_le_signVariations (P := polyG3 A B Γ Δ E pθ H)).trans ?_
  have hne : polyG3 A B Γ Δ E pθ H ≠ 0 := polyG3_ne_zero_of_bounds hA
  have hdeg : (polyG3 A B Γ Δ E pθ H).natDegree = 6 := polyG3_natDegree_eq_six hE
  have hcoeffList : (polyG3 A B Γ Δ E pθ H).coeffList =
      [16 * E - 1, 0, 8 * pθ + 16 * H, -16 * Δ, -16 * Γ - 16 * pθ ^ 2, -16 * B, -16 * A] := by
    rw [Polynomial.coeffList_of_ne_zero hne, hdeg]
    simp only [show (List.range (6 + 1)).reverse = [6, 5, 4, 3, 2, 1, 0] by decide,
      List.map_cons, List.map_nil, polyG3_coeff]
    norm_num
  change (polyG3 A B Γ Δ E pθ H).coeffList.signVariations ≤ 4
  rw [hcoeffList]
  exact signVariations_seven_neg_ends_le_four (by linarith) (by linarith)

/-- Under `A > 0` and `E < 1/16`, `0` is not a root of `polyG3`, so the number of nonnegative real
roots is also at most `4` (`AmirVallieres.tex:822, 871`). -/
theorem polyG3_nonneg_roots_le_four {A B Γ Δ E pθ H : ℝ} (hA : 0 < A) (hE : E < 1 / 16) :
    (polyG3 A B Γ Δ E pθ H).roots.countP (0 ≤ ·) ≤ 4 := by
  have h0 : (0 : ℝ) ∉ (polyG3 A B Γ Δ E pθ H).roots := by
    rw [mem_roots (polyG3_ne_zero_of_bounds hA), IsRoot.def, polyG3_eval]
    linarith
  have hEq : (polyG3 A B Γ Δ E pθ H).roots.countP (0 ≤ ·) =
      (polyG3 A B Γ Δ E pθ H).roots.countP (0 < ·) := by
    refine Multiset.countP_congr rfl fun r hr ↦ ?_
    exact propext ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ h0 (heq ▸ hr), le_of_lt⟩
  rw [hEq]
  exact polyG3_pos_roots_le_four hA hE

/-- Sharpness of the Descartes `≤ 4` bound and double-well witness (Figures 13–14):
for `A = 3, B = -6, Γ = -6, Δ = 16, E = -1/5, p_θ = 0, H = 7`, the sextic
`polyG3` has four distinct positive real roots `0 < r₁ < r₂ < r₃ < r₄` separating two potential
wells (`V_eff(2/3) < 7 < V_eff(5/4)` and `V_eff(3) < 7`), achieving `countP (0 < ·) = 4`. -/
theorem polyG3_double_well_four_roots :
    let P := polyG3 3 (-6) (-6) 16 (-1 / 5) 0 7
    (∃ r₁ r₂ r₃ r₄ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      P.eval r₁ = 0 ∧ P.eval r₂ = 0 ∧ P.eval r₃ = 0 ∧ P.eval r₄ = 0) ∧
    P.roots.countP (0 < ·) = 4 := by
  intro P
  have hP_ne : P ≠ 0 := polyG3_ne_zero_of_bounds (by norm_num : (0 : ℝ) < 3)
  have hcont : Continuous (fun γ : ℝ ↦ P.eval γ) := by
    have heq : (fun γ : ℝ ↦ P.eval γ) = fun γ ↦
        (16 * (-1 / 5) - 1) * γ ^ 6 + (8 * 0 + 16 * 7) * γ ^ 4 + (-16 * 16) * γ ^ 3 +
          (-16 * (-6) - 16 * 0 ^ 2) * γ ^ 2 + (-16 * (-6)) * γ + (-16 * 3) :=
      funext fun γ ↦ polyG3_eval 3 (-6) (-6) 16 (-1 / 5) 0 7 γ
    rw [heq]; fun_prop
  have hev1 : P.eval (1 / 2) < 0 := by rw [show P = _ from rfl, polyG3_eval]; norm_num
  have hev2 : 0 < P.eval (2 / 3) := by rw [show P = _ from rfl, polyG3_eval]; norm_num
  have hev3 : P.eval (5 / 4) < 0 := by rw [show P = _ from rfl, polyG3_eval]; norm_num
  have hev4 : 0 < P.eval 3 := by rw [show P = _ from rfl, polyG3_eval]; norm_num
  have hev5 : P.eval 5 < 0 := by rw [show P = _ from rfl, polyG3_eval]; norm_num
  obtain ⟨r₁, ⟨hr₁_lo, hr₁_hi⟩, hr₁_z⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) hcont.continuousOn
      ⟨hev1.le, hev2.le⟩
  obtain ⟨r₂, ⟨hr₂_lo, hr₂_hi⟩, hr₂_z⟩ :=
    intermediate_value_Icc' (by norm_num : (2 / 3 : ℝ) ≤ 5 / 4) hcont.continuousOn
      ⟨hev3.le, hev2.le⟩
  obtain ⟨r₃, ⟨hr₃_lo, hr₃_hi⟩, hr₃_z⟩ :=
    intermediate_value_Icc (by norm_num : (5 / 4 : ℝ) ≤ 3) hcont.continuousOn ⟨hev3.le, hev4.le⟩
  obtain ⟨r₄, ⟨hr₄_lo, hr₄_hi⟩, hr₄_z⟩ :=
    intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 5) hcont.continuousOn ⟨hev5.le, hev4.le⟩
  have h12 : r₁ < r₂ := (lt_of_le_of_ne hr₁_hi fun h ↦ by rw [h] at hr₁_z; linarith).trans
    (lt_of_le_of_ne hr₂_lo fun h ↦ by rw [← h] at hr₂_z; linarith)
  have h23 : r₂ < r₃ := (lt_of_le_of_ne hr₂_hi fun h ↦ by rw [h] at hr₂_z; linarith).trans
    (lt_of_le_of_ne hr₃_lo fun h ↦ by rw [← h] at hr₃_z; linarith)
  have h34 : r₃ < r₄ := (lt_of_le_of_ne hr₃_hi fun h ↦ by rw [h] at hr₃_z; linarith).trans
    (lt_of_le_of_ne hr₄_lo fun h ↦ by rw [← h] at hr₄_z; linarith)
  have hr₁_pos : 0 < r₁ := by linarith
  refine ⟨⟨r₁, r₂, r₃, r₄, hr₁_pos, h12, h23, h34, hr₁_z, hr₂_z, hr₃_z, hr₄_z⟩, ?_⟩
  apply le_antisymm (polyG3_pos_roots_le_four (by norm_num) (by norm_num))
  have hnodup : ({r₁, r₂, r₃, r₄} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34.ne]
    · simp [h23.ne, (h23.trans h34).ne]
    · simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]
  have hsub : ({r₁, r₂, r₃, r₄} : Finset ℝ).val ≤ P.roots.filter (0 < ·) := by
    rw [Multiset.le_iff_subset ({r₁, r₂, r₃, r₄} : Finset ℝ).nodup]
    intro x hx
    rw [Multiset.mem_filter, mem_roots hP_ne, IsRoot.def]
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hr₁_z, hr₁_pos⟩
    · exact ⟨hr₂_z, hr₁_pos.trans h12⟩
    · exact ⟨hr₃_z, (hr₁_pos.trans h12).trans h23⟩
    · exact ⟨hr₄_z, ((hr₁_pos.trans h12).trans h23).trans h34⟩
  rw [Multiset.countP_eq_card_filter]
  exact hnodup.symm.trans_le (Multiset.card_le_card hsub)

/-! ### Apsidal quadrature and periodicity (Eqs. (66), (78)) -/

/-- Radial apsidal quadrature for the third potential `V₃` (Eq. (66)): along an increasing
radial branch `(t₁, t₂)` of energy `H` and angular momentum `p_θ`,
`θ(t₂) - θ(t₁) = 4 ∫_{γ(t₁)}^{γ(t₂)} r (p_θ / r - r / 4) / √(G₃(r)) dr`. -/
theorem pot3_apsidal_integral_eq {A B Γ Δ E pθ H t₁ t₂ : ℝ} {γ θ γ' θ' : ℝ → ℝ}
    (ht : t₁ ≤ t₂)
    (hγ_cont : ContinuousOn γ (Icc t₁ t₂)) (hθ_cont : ContinuousOn θ (Icc t₁ t₂))
    (hγ_pos : ∀ t ∈ Icc t₁ t₂, 0 < γ t)
    (hγ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt γ (γ' t) t)
    (hθ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt θ (θ' t) t)
    (hγ'_pos : ∀ t ∈ Ioo t₁ t₂, 0 < γ' t)
    (hθ'_eq : ∀ t ∈ Icc t₁ t₂, θ' t = 2 * pθ / (γ t) ^ 2 - 1 / 2)
    (hH_eq : ∀ t ∈ Ioo t₁ t₂, H = (γ' t) ^ 2 / 4 + effPot3 A B Γ Δ E pθ (γ t)) :
    θ t₂ - θ t₁ =
      4 * ∫ r in γ t₁..γ t₂,
        r * (pθ / r - r / 4) / √((polyG3 A B Γ Δ E pθ H).eval r) := by
  have h := rel_apsidal_integral_eq (G := fun r ↦ (polyG3 A B Γ Δ E pθ H).eval r)
    (mPow := 2) (by decide) ht hγ_cont hθ_cont hγ_pos hγ_deriv hθ_deriv hγ'_pos hθ'_eq
    (fun t ht_mem ↦ by
      have hγt : γ t ≠ 0 := (hγ_pos t (Ioo_subset_Icc_self ht_mem)).ne'
      have hk := relKinetic_eq_eval_polyG3 A B Γ Δ E pθ H (γ' t) hγt (hH_eq t ht_mem)
      simpa only [show (2 * 2 : ℕ) = 4 by decide] using hk)
  simpa only [show (2 - 1 : ℕ) = 1 by decide, pow_one] using h

/-- Periodicity criterion for bounded orbits in `V₃` (Eq. (78), `AmirVallieres.tex:826-833`): a
radial-periodic planar trajectory closes after finitely many radial periods iff
`(4 / π) ∫_{γ_min}^{γ_max} r (p_θ / r - r / 4) / √(G₃(r)) dr - 1 ∈ ℚ`. -/
theorem pot3_periodic_orbit_iff {A B Γ Δ E pθ H T γmin γmax : ℝ} {γ θ : ℝ → ℝ}
    (hγ_pos : ∃ t₀, 0 < γ t₀) (hγ_per : ∀ t, γ (t + T) = γ t)
    (hθ_adv : ∀ t, θ (t + T) = θ t +
      2 * (4 * ∫ r in γmin..γmax,
        r * (pθ / r - r / 4) / √((polyG3 A B Γ Δ E pθ H).eval r))) :
    (∃ m : ℕ, 0 < m ∧ ∀ t, polarPoint (γ (t + (m : ℝ) * T)) (θ (t + (m : ℝ) * T)) =
      polarPoint (γ t) (θ t)) ↔
      ∃ α : ℚ,
        (4 / Real.pi) *
          (∫ r in γmin..γmax,
            r * (pθ / r - r / 4) / √((polyG3 A B Γ Δ E pθ H).eval r)) - 1 = (α : ℝ) := by
  rw [planar_periodic_orbit_iff_rational hγ_pos hγ_per hθ_adv]
  simp only [mul_div_right_comm]

end Papers.arxiv_1801_06276
