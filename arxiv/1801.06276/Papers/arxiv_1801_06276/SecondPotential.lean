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
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Second Potential `V₂`: Asymptotics, Turning-Point Disproof, Sharp Repair, and Quadrature

Formalizes Section IV.ii of Vallières–Amir (`arXiv:1801.06276v1`) for the non-Coulomb potential
`V₂(ρ) = a/ρ² + b ρ² + c ρ⁴ + d ρ⁶` (Eq. (42)), including:

* dimensionless rescaling of the relative Lagrangian and Hamiltonian (Eqs. (43)–(45),
  `relPolarHamiltonian_pot2_scaling`);
* exact turning-point identities for `polyG2` and `polyG2X` (Eqs. (47), (55));
* exact derivative of `effPot2`, force limit ratios as `γ → 0⁺` and `γ → +∞`, and radial orbit
  confinement under `A > -p_θ²` and `Δ > 0` (Eqs. (48)–(54));
* explicit counterexamples with 4 distinct positive roots (`1, 2, 3, 4`) and 3 distinct
  positive roots (`1, √2, √3`) refuting the unrepaired turning-point claim at
  `AmirVallieres.tex:599-650`, together with the proof-gap sign-flip analysis on `G₂''(X) = 0`;
* the sharp repaired Descartes turning-point bound (`≤ 2` non-negative roots under `A > -p_θ²`,
  `Δ > 0`, and `Γ ≥ 0 ∨ B ≤ -1/16 ∨ H ≤ -p_θ/2`);
* apsidal quadrature (Eq. (46)) and rational periodicity criterion (Eq. (61)).

## Source correspondence

* `AmirVallieres.tex` (`arXiv:1801.06276v1`), Section IV.ii (Eqs. (42)–(61),
  lines 477–690).
-/

public section

namespace Papers.arxiv_1801_06276

open Filter MeasureTheory Polynomial Set
open scoped Polynomial Real Topology

/-! ### Dimensionless rescaling and Hamiltonian (Eqs. (43)–(45)) -/

/-- Dimensionless rescaling of `relPolarLagrangian` for `pot2` (Eqs. (43)–(44)). -/
theorem relPolarLagrangian_pot2_scaling {m q B : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hB : B ≠ 0)
    (a b c d γ γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    let A := a / (lB * q ^ 2)
    let B' := b * lB ^ 3 / q ^ 2
    let Γ := c * lB ^ 5 / q ^ 2
    let Δ := d * lB ^ 7 / q ^ 2
    relPolarLagrangian m q B (pot2 a b c d) (lB * γ) (lB * wc * γ') (wc * dθ) =
      (q ^ 2 / lB) * dimlessRelLagrangian (dimlessPot2 A B' Γ Δ) γ γ' dθ := by
  intro lB wc A B' Γ Δ
  have hlB : lB ≠ 0 := by
    dsimp only [lB]
    rw [magneticLength_def]
    exact (Real.rpow_pos_of_pos (div_pos hm (sq_pos_of_ne_zero hB)) _).ne'
  have hscale : m * wc ^ 2 * lB ^ 2 = q ^ 2 / lB := dimless_scale_identity (q := q) hm hB
  have hqB : q * B = m * wc := by
    dsimp only [wc]
    rw [cyclotronFreq_def]
    field_simp [hm.ne']
  rw [relPolarLagrangian_def, dimlessRelLagrangian_def, pot2_def, dimlessPot2_def]
  have hkin :
      (m / 4) * ((lB * wc * γ') ^ 2 + (lB * γ) ^ 2 * (wc * dθ) ^ 2) +
          (q * B / 4) * (lB * γ) ^ 2 * (wc * dθ) =
        (q ^ 2 / lB) * ((γ' ^ 2 + γ ^ 2 * (dθ ^ 2 + dθ)) / 4) := by
    rw [hqB, ← hscale]
    ring
  have hpot :
      a / (lB * γ) ^ 2 + b * (lB * γ) ^ 2 + c * (lB * γ) ^ 4 + d * (lB * γ) ^ 6 =
        (q ^ 2 / lB) * (A / γ ^ 2 + B' * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6) := by
    dsimp only [A, B', Γ, Δ]
    by_cases hγ : γ = 0
    · simp only [hγ, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_add]
    · field_simp [hlB, hq, hγ]
  linarith

/-- Equivalence of `dimlessRelHamiltonian (dimlessPot2 A B Γ Δ)` with
`relKinetic pθ γ γ' + dimlessPot2 A B Γ Δ γ` and `γ'² / 4 + effPot2 A B Γ Δ pθ γ` when
`pθ = pThetaRel γ dθ` (Eq. (45)). -/
theorem dimlessRelHamiltonian_pot2_eq (A B Γ Δ γ γ' dθ : ℝ) {pθ : ℝ}
    (hpθ : pθ = pThetaRel γ dθ) :
    dimlessRelHamiltonian (dimlessPot2 A B Γ Δ) γ γ' dθ =
      γ' ^ 2 / 4 + effPot2 A B Γ Δ pθ γ ∧
    relKinetic pθ γ γ' + dimlessPot2 A B Γ Δ γ =
      γ' ^ 2 / 4 + effPot2 A B Γ Δ pθ γ := by
  subst hpθ
  have h := dimlessRelHamiltonian_eq_effPot (dimlessPot2 A B Γ Δ) γ γ' dθ
  have heff :
      relEffectivePotential (dimlessPot2 A B Γ Δ) (pThetaRel γ dθ) γ =
        effPot2 A B Γ Δ (pThetaRel γ dθ) γ := by
    rw [relEffectivePotential_def, dimlessPot2_def, effPot2_def]
  rw [heff] at h
  exact h

/-- Dimensionless scaling of `relPolarHamiltonian` for `V₂` (Eq. (45)). -/
theorem relPolarHamiltonian_pot2_scaling {m q B : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hB : B ≠ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (a b c d γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    let ρ := lB * γ
    let ρ' := lB * wc * γ'
    let θ' := wc * dθ
    let A := a / (lB * q ^ 2)
    let B' := b * lB ^ 3 / q ^ 2
    let Γ := c * lB ^ 5 / q ^ 2
    let Δ := d * lB ^ 7 / q ^ 2
    relPolarHamiltonian m q B (pot2 a b c d) ρ (m * ρ' / 2)
        ((2 * m * ρ ^ 2 * θ' + q * B * ρ ^ 2) / 4) =
      (q ^ 2 / lB) * dimlessRelHamiltonian (dimlessPot2 A B' Γ Δ) γ γ' dθ := by
  intro lB wc ρ ρ' θ' A B' Γ Δ
  have hlB : lB ≠ 0 := by
    dsimp only [lB]
    rw [magneticLength_def]
    exact (Real.rpow_pos_of_pos (div_pos hm (sq_pos_of_ne_zero hB)) _).ne'
  rw [relPolarHamiltonian_eq_energy hm.ne' (mul_ne_zero hlB hγ)]
  have hscale := dimless_scale_identity (q := q) hm hB
  rw [dimlessRelHamiltonian_def, pot2_def, dimlessPot2_def]
  have hkin :
      (m / 4) * (ρ' ^ 2 + ρ ^ 2 * θ' ^ 2) =
        (q ^ 2 / lB) * ((γ' ^ 2 + γ ^ 2 * dθ ^ 2) / 4) := by
    dsimp only [ρ, ρ', θ']
    rw [← hscale]
    ring
  have hpot :
      a / ρ ^ 2 + b * ρ ^ 2 + c * ρ ^ 4 + d * ρ ^ 6 =
        (q ^ 2 / lB) * (A / γ ^ 2 + B' * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6) := by
    dsimp only [ρ, A, B', Γ, Δ]
    field_simp [hlB, hq, hγ]
  linarith

/-! ### Turning-point polynomial identities (Eqs. (47), (55)) -/

/-- Exact turning-point identity expressing `H - effPot2` in terms of `polyG2` and `polyG2X`
(Eqs. (47), (55)). -/
theorem effPot2_energy_sub_eq (A B Γ Δ pθ H : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    H - effPot2 A B Γ Δ pθ γ = (polyG2 A B Γ Δ pθ H).eval γ / (16 * γ ^ 2) ∧
    (polyG2 A B Γ Δ pθ H).eval γ / (16 * γ ^ 2) =
      (polyG2X A B Γ Δ pθ H).eval (γ ^ 2) / (16 * γ ^ 2) := by
  constructor
  · rw [effPot2_def, polyG2_eval]
    field_simp [hγ]
    ring
  · rw [polyG2_eval_eq_polyG2X_eval_sq]

/-- Radial kinetic identity `4 γ² γ'² = G₂(γ)` from energy conservation
`H = γ'² / 4 + effPot2 A B Γ Δ pθ γ` (Eqs. (46)–(47)). -/
theorem relKinetic_eq_eval_polyG2 (A B Γ Δ pθ H γ γ' : ℝ) (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot2 A B Γ Δ pθ γ) :
    4 * γ ^ 2 * γ' ^ 2 = (polyG2 A B Γ Δ pθ H).eval γ := by
  have hsub := (effPot2_energy_sub_eq A B Γ Δ pθ H hγ).1
  have hsub' : H - effPot2 A B Γ Δ pθ γ = γ' ^ 2 / 4 := by linarith
  rw [hsub'] at hsub
  have h16 : 16 * γ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hγ)
  have hmul := congrArg (· * (16 * γ ^ 2)) hsub
  rw [div_mul_cancel₀ _ h16] at hmul
  linarith

/-! ### Force derivative, asymptotics, and boundedness (Eqs. (48)–(54)) -/

/-- Dropped-multiplicity radial force expression on the right-hand side of Eq. (48). -/
noncomputable def rhsForce2 (A B Γ Δ pθ γ : ℝ) : ℝ :=
  (pθ ^ 2 + A) / γ ^ 3 - (1 / 16 + B) * γ - Γ * γ ^ 3 - Δ * γ ^ 5

lemma rhsForce2_def (A B Γ Δ pθ γ : ℝ) :
    rhsForce2 A B Γ Δ pθ γ =
      (pθ ^ 2 + A) / γ ^ 3 - (1 / 16 + B) * γ - Γ * γ ^ 3 - Δ * γ ^ 5 := (rfl)

private lemma effPot2_expanded (A B Γ Δ pθ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    effPot2 A B Γ Δ pθ γ =
      (pθ ^ 2 + A) * (γ ^ 2)⁻¹ - pθ / 2 + (1 / 16 + B) * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6 := by
  rw [effPot2_def]
  field_simp [hγ]
  ring

/-- Exact radial derivative of `effPot2` for `γ ≠ 0` (Eq. (48)). -/
theorem hasDerivAt_effPot2 (A B Γ Δ pθ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    HasDerivAt (effPot2 A B Γ Δ pθ)
      (-(2 * (pθ ^ 2 + A) / γ ^ 3 - 2 * (1 / 16 + B) * γ - 4 * Γ * γ ^ 3 - 6 * Δ * γ ^ 5)) γ := by
  have hinv : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-(2 * γ) / (γ ^ 2) ^ 2) γ := by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * γ) γ := by
      simpa using (hasDerivAt_pow 2 γ)
    exact hsq.inv (pow_ne_zero 2 hγ)
  have h1 : HasDerivAt (fun r : ℝ ↦ (pθ ^ 2 + A) * (r ^ 2)⁻¹)
      ((pθ ^ 2 + A) * (-(2 * γ) / (γ ^ 2) ^ 2)) γ := hinv.const_mul (pθ ^ 2 + A)
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 16 + B) * r ^ 2) ((1 / 16 + B) * (2 * γ)) γ := by
    simpa using (hasDerivAt_pow 2 γ).const_mul (1 / 16 + B)
  have h3 : HasDerivAt (fun r : ℝ ↦ Γ * r ^ 4) (Γ * (4 * γ ^ 3)) γ := by
    simpa using (hasDerivAt_pow 4 γ).const_mul Γ
  have h4 : HasDerivAt (fun r : ℝ ↦ Δ * r ^ 6) (Δ * (6 * γ ^ 5)) γ := by
    simpa using (hasDerivAt_pow 6 γ).const_mul Δ
  have hsum := (((h1.sub_const (pθ / 2)).add h2).add h3).add h4
  have hev : effPot2 A B Γ Δ pθ =ᶠ[𝓝 γ]
      fun r ↦ (pθ ^ 2 + A) * (r ^ 2)⁻¹ - pθ / 2 +
        (1 / 16 + B) * r ^ 2 + Γ * r ^ 4 + Δ * r ^ 6 := by
    filter_upwards [eventually_ne_nhds hγ] with r hr
    exact effPot2_expanded A B Γ Δ pθ hr
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hγ]
  ring

/-- Exact small-radius limit ratio of `-∂V_eff2/∂γ` against `(p_θ² + A)/γ³`: equals `2`
(Eqs. (48)–(49)). -/
theorem neg_deriv_effPot2_ratio_zero (A B Γ Δ pθ : ℝ) (hA : pθ ^ 2 + A ≠ 0) :
    Tendsto
      (fun γ ↦ -(deriv (effPot2 A B Γ Δ pθ) γ) / ((pθ ^ 2 + A) / γ ^ 3))
      (𝓝[>] 0) (𝓝 2) := by
  have hev :
      (fun γ ↦ -(deriv (effPot2 A B Γ Δ pθ) γ) / ((pθ ^ 2 + A) / γ ^ 3)) =ᶠ[𝓝[>] 0]
      (fun γ ↦ 2 -
        (2 * (1 / 16 + B) * γ ^ 4 + 4 * Γ * γ ^ 6 + 6 * Δ * γ ^ 8) / (pθ ^ 2 + A)) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [(hasDerivAt_effPot2 A B Γ Δ pθ hγne).deriv, neg_neg]
    field_simp [hγne, hA]
    ring
  rw [tendsto_congr' hev]
  have hcont : Continuous
      (fun γ : ℝ ↦
        2 - (2 * (1 / 16 + B) * γ ^ 4 + 4 * Γ * γ ^ 6 + 6 * Δ * γ ^ 8) / (pθ ^ 2 + A)) := by
    fun_prop
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- Exact large-radius limit ratio of `-∂V_eff2/∂γ` against `-Δ γ⁵`: equals `6`
(Eqs. (48), (52)). -/
theorem neg_deriv_effPot2_ratio_atTop (A B Γ Δ pθ : ℝ) (hΔ : Δ ≠ 0) :
    Tendsto (fun γ ↦ -(deriv (effPot2 A B Γ Δ pθ) γ) / (-Δ * γ ^ 5)) atTop (𝓝 6) := by
  have hev :
      (fun γ ↦ -(deriv (effPot2 A B Γ Δ pθ) γ) / (-Δ * γ ^ 5)) =ᶠ[atTop]
      (fun γ ↦ 6 + (4 * Γ / Δ) * (γ ^ 2)⁻¹ + (2 * (1 / 16 + B) / Δ) * (γ ^ 4)⁻¹ -
        (2 * (pθ ^ 2 + A) / Δ) * (γ ^ 8)⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [(hasDerivAt_effPot2 A B Γ Δ pθ hγne).deriv, neg_neg]
    field_simp [hγne, hΔ]
    ring
  rw [tendsto_congr' hev]
  have hpow (k : ℕ) (hk : k ≠ 0) : Tendsto (fun γ : ℝ ↦ (γ ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
  simpa using ((tendsto_const_nhds.add ((hpow 2 (by norm_num)).const_mul _)).add
    ((hpow 4 (by norm_num)).const_mul _)).sub ((hpow 8 (by norm_num)).const_mul _)

/-- Small-radius limit ratio `1` for the dropped-multiplicity force expression `rhsForce2`
(Eq. (49)). -/
theorem rhsForce2_ratio_zero (A B Γ Δ pθ : ℝ) (hA : pθ ^ 2 + A ≠ 0) :
    Tendsto (fun γ ↦ rhsForce2 A B Γ Δ pθ γ / ((pθ ^ 2 + A) / γ ^ 3)) (𝓝[>] 0) (𝓝 1) := by
  have hev :
      (fun γ ↦ rhsForce2 A B Γ Δ pθ γ / ((pθ ^ 2 + A) / γ ^ 3)) =ᶠ[𝓝[>] 0]
      (fun γ ↦ 1 - ((1 / 16 + B) * γ ^ 4 + Γ * γ ^ 6 + Δ * γ ^ 8) / (pθ ^ 2 + A)) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [rhsForce2_def]
    field_simp [hγne, hA]
    ring
  rw [tendsto_congr' hev]
  have hcont : Continuous
      (fun γ : ℝ ↦ 1 - ((1 / 16 + B) * γ ^ 4 + Γ * γ ^ 6 + Δ * γ ^ 8) / (pθ ^ 2 + A)) := by
    fun_prop
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- Large-radius limit ratio `1` for the dropped-multiplicity force expression `rhsForce2`
(Eq. (52), with `γ → +∞`). -/
theorem rhsForce2_ratio_atTop (A B Γ Δ pθ : ℝ) (hΔ : Δ ≠ 0) :
    Tendsto (fun γ ↦ rhsForce2 A B Γ Δ pθ γ / (-Δ * γ ^ 5)) atTop (𝓝 1) := by
  have hev :
      (fun γ ↦ rhsForce2 A B Γ Δ pθ γ / (-Δ * γ ^ 5)) =ᶠ[atTop]
      (fun γ ↦ 1 + (Γ / Δ) * (γ ^ 2)⁻¹ + ((1 / 16 + B) / Δ) * (γ ^ 4)⁻¹ -
        ((pθ ^ 2 + A) / Δ) * (γ ^ 8)⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [rhsForce2_def]
    field_simp [hγne, hΔ]
    ring
  rw [tendsto_congr' hev]
  have hpow (k : ℕ) (hk : k ≠ 0) : Tendsto (fun γ : ℝ ↦ (γ ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
  simpa using ((tendsto_const_nhds.add ((hpow 2 (by norm_num)).const_mul _)).add
    ((hpow 4 (by norm_num)).const_mul _)).sub ((hpow 8 (by norm_num)).const_mul _)

/-- Short-distance repulsive barrier `V_eff2(γ) → +∞` as `γ → 0⁺` when `A > -p_θ²`
(Eq. (51)). -/
theorem effPot2_tendsto_atTop_nhdsWithin_zero (A B Γ Δ pθ : ℝ) (hA : -pθ ^ 2 < A) :
    Tendsto (effPot2 A B Γ Δ pθ) (𝓝[>] 0) atTop := by
  have hc : 0 < pθ ^ 2 + A := by linarith
  have hev : effPot2 A B Γ Δ pθ =ᶠ[𝓝[>] 0]
      fun γ ↦ (pθ ^ 2 + A) * (γ ^ 2)⁻¹ +
        (-pθ / 2 + (1 / 16 + B) * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [effPot2_expanded A B Γ Δ pθ (ne_of_gt hγ)]
    ring
  rw [tendsto_congr' hev]
  have hsq0 : Tendsto (fun γ : ℝ ↦ γ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun γ : ℝ ↦ γ ^ 2) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact sq_pos_of_pos hγ
  have hlead : Tendsto (fun γ : ℝ ↦ (pθ ^ 2 + A) * (γ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsq0).const_mul_atTop hc
  have htail : Tendsto (fun γ : ℝ ↦ -pθ / 2 + (1 / 16 + B) * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6)
      (𝓝[>] 0) (𝓝 (-pθ / 2)) := by
    have hcont : Continuous
        (fun γ : ℝ ↦ -pθ / 2 + (1 / 16 + B) * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlead.atTop_add htail

/-- Long-distance confining barrier `V_eff2(γ) → +∞` as `γ → +∞` when `Δ > 0`
(Eq. (54)). -/
theorem effPot2_tendsto_atTop_atTop (A B Γ Δ pθ : ℝ) (hΔ : 0 < Δ) :
    Tendsto (effPot2 A B Γ Δ pθ) atTop atTop := by
  have hev : effPot2 A B Γ Δ pθ =ᶠ[atTop]
      fun γ ↦ γ ^ 6 * (Δ + Γ * (γ ^ 2)⁻¹ + (1 / 16 + B) * (γ ^ 4)⁻¹) +
        ((pθ ^ 2 + A) * (γ ^ 2)⁻¹ - pθ / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hγne : γ ≠ 0 := ne_of_gt hγ
    rw [effPot2_expanded A B Γ Δ pθ hγne]
    field_simp [hγne]
    ring
  rw [tendsto_congr' hev]
  have hpow (k : ℕ) (hk : k ≠ 0) : Tendsto (fun γ : ℝ ↦ (γ ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
  have hcoef : Tendsto (fun γ : ℝ ↦ Δ + Γ * (γ ^ 2)⁻¹ + (1 / 16 + B) * (γ ^ 4)⁻¹)
      atTop (𝓝 Δ) := by
    simpa using (tendsto_const_nhds.add ((hpow 2 (by norm_num)).const_mul Γ)).add
      ((hpow 4 (by norm_num)).const_mul (1 / 16 + B))
  have hmain : Tendsto
      (fun γ : ℝ ↦ γ ^ 6 * (Δ + Γ * (γ ^ 2)⁻¹ + (1 / 16 + B) * (γ ^ 4)⁻¹)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).atTop_mul_pos hΔ hcoef
  have htail : Tendsto (fun γ : ℝ ↦ (pθ ^ 2 + A) * (γ ^ 2)⁻¹ - pθ / 2)
      atTop (𝓝 (-(pθ / 2))) := by
    simpa using ((hpow 2 (by norm_num)).const_mul (pθ ^ 2 + A)).sub
      (tendsto_const_nhds (x := pθ / 2))
  exact hmain.atTop_add htail

/-- Confined radial motion for `V₂`: when `A > -p_θ²` and `Δ > 0`, every orbit of energy `H` is
trapped in a positive compact interval `[γ_min, γ_max]`
(Eqs. (51), (54)). -/
theorem effPot2_bounded_orbit (A B Γ Δ pθ H : ℝ) (hA : -pθ ^ 2 < A) (hΔ : 0 < Δ) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ γmin ≤ γmax ∧
      ∀ γ : ℝ, 0 < γ → effPot2 A B Γ Δ pθ γ ≤ H → γmin ≤ γ ∧ γ ≤ γmax :=
  bounded_orbit_of_effectivePotential_tendsto
    (effPot2_tendsto_atTop_nhdsWithin_zero A B Γ Δ pθ hA)
    (effPot2_tendsto_atTop_atTop A B Γ Δ pθ hΔ) H

/-! ### Counterexamples and proof-gap analysis (`AmirVallieres.tex:599-650`) -/

private lemma roots_X_sq_sub_C_sq (r : ℝ) :
    (X ^ 2 - C (r ^ 2) : ℝ[X]).roots = {r, -r} := by
  have hfac : (X ^ 2 - C (r ^ 2) : ℝ[X]) = (X - C r) * (X - C (-r)) := by
    simp only [map_neg, map_pow]; ring
  rw [hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero r) (X_sub_C_ne_zero (-r))),
    roots_X_sub_C, roots_X_sub_C]
  rfl

private lemma X_sq_sub_C_ne_zero (c : ℝ) : (X ^ 2 - C c : ℝ[X]) ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h
  simp only [coeff_sub, coeff_X_pow, coeff_C, coeff_zero] at h2
  norm_num at h2

/-- Explicit 4-turning-point counterexample to `AmirVallieres.tex:599-650`:
for `A = 576, B = 4367/16, Γ = -30, Δ = 1, p_θ = 0, H = 820` (satisfying `A > -p_θ²`, `Δ > 0`,
and even `A, B, Δ > 0`), `G₂(X) = -16 (X - 1)(X - 4)(X - 9)(X - 16)` and `G₂(γ)` has the four
distinct positive roots `1, 2, 3, 4`. -/
theorem polyG2_four_pos_roots_counterexample :
    let A : ℝ := 576
    let B : ℝ := 4367 / 16
    let Γ : ℝ := -30
    let Δ : ℝ := 1
    let pθ : ℝ := 0
    let H : ℝ := 820
    (-pθ ^ 2 < A) ∧ 0 < A ∧ 0 < B ∧ 0 < Δ ∧
    polyG2X A B Γ Δ pθ H =
      C (-16) * (X - C 1) * (X - C 4) * (X - C 9) * (X - C 16) ∧
    (∀ γ : ℝ, (polyG2 A B Γ Δ pθ H).eval γ =
      -16 * (γ ^ 2 - 1) * (γ ^ 2 - 4) * (γ ^ 2 - 9) * (γ ^ 2 - 16)) ∧
    (polyG2 A B Γ Δ pθ H).roots.countP (0 < ·) = 4 ∧
    (polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·) = {1, 2, 3, 4} ∧
    ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card = 4 := by
  intro A B Γ Δ pθ H
  have hGX : polyG2X A B Γ Δ pθ H =
      C (-16) * (X - C 1) * (X - C 4) * (X - C 9) * (X - C 16) :=
    Polynomial.funext fun x ↦ by
      simp only [polyG2X_eval, eval_mul, eval_sub, eval_X, eval_C]; dsimp only [A, B, Γ, Δ, pθ, H]
      ring
  have hGpoly : polyG2 A B Γ Δ pθ H =
      C (-16) * (X ^ 2 - C ((1 : ℝ) ^ 2)) * (X ^ 2 - C ((2 : ℝ) ^ 2)) *
        (X ^ 2 - C ((3 : ℝ) ^ 2)) * (X ^ 2 - C ((4 : ℝ) ^ 2)) :=
    Polynomial.funext fun x ↦ by
      simp only [polyG2_eval, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
      dsimp only [A, B, Γ, Δ, pθ, H]; ring
  have hGeval : ∀ γ : ℝ, (polyG2 A B Γ Δ pθ H).eval γ =
      -16 * (γ ^ 2 - 1) * (γ ^ 2 - 4) * (γ ^ 2 - 9) * (γ ^ 2 - 16) := fun γ ↦ by
    rw [polyG2_eval]; dsimp only [A, B, Γ, Δ, pθ, H]; ring
  have hneC : (C (-16 : ℝ) : ℝ[X]) ≠ 0 := C_ne_zero.mpr (by norm_num)
  have hroots : (polyG2 A B Γ Δ pθ H).roots = ([1, -1, 2, -2, 3, -3, 4, -4] : List ℝ) := by
    rw [hGpoly,
      roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hneC (X_sq_sub_C_ne_zero _))
        (X_sq_sub_C_ne_zero _)) (X_sq_sub_C_ne_zero _)) (X_sq_sub_C_ne_zero _)),
      roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hneC (X_sq_sub_C_ne_zero _))
        (X_sq_sub_C_ne_zero _)) (X_sq_sub_C_ne_zero _)),
      roots_mul (mul_ne_zero (mul_ne_zero hneC (X_sq_sub_C_ne_zero _)) (X_sq_sub_C_ne_zero _)),
      roots_mul (mul_ne_zero hneC (X_sq_sub_C_ne_zero _)),
      roots_C, zero_add, roots_X_sq_sub_C_sq, roots_X_sq_sub_C_sq,
      roots_X_sq_sub_C_sq, roots_X_sq_sub_C_sq]
    rfl
  have hcount : (polyG2 A B Γ Δ pθ H).roots.countP (0 < ·) = 4 := by
    rw [hroots, Multiset.coe_countP]; simp only [List.countP_cons, List.countP_nil]; norm_num
  have hfin : (polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·) = {1, 2, 3, 4} := by
    rw [hroots]; ext x
    simp only [Multiset.mem_toFinset, Finset.mem_filter, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hpos⟩ ↦ by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | linarith | norm_num,
      fun hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> norm_num⟩
  refine ⟨by norm_num [A, pθ], by norm_num [A], by norm_num [B], by norm_num [Δ],
    hGX, hGeval, hcount, hfin, by rw [hfin]; norm_num⟩

/-- Direct disproof of the unrepaired universal claim (`AmirVallieres.tex:599-650`) that
`A > -p_θ²` and `Δ > 0` alone limit `G₂` to at most two positive turning points. -/
theorem not_polyG2_pos_roots_le_two_unrepaired :
    ¬ (∀ A B Γ Δ pθ H : ℝ, -pθ ^ 2 < A → 0 < Δ →
        ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card ≤ 2) := by
  intro hall
  obtain ⟨hA, _, _, hΔ, _, _, _, _, hcard⟩ := polyG2_four_pos_roots_counterexample
  have hle := hall 576 (4367 / 16) (-30) 1 0 820 hA hΔ
  omega

/-- Explicit 3-turning-point counterexample refuting `AmirVallieres.tex:649` ("the case of three
turning points is impossible"): for `A = 12, B = 367/16, Γ = -8, Δ = 1, p_θ = 0, H = 28`,
`G₂(X) = -16 (X - 1)(X - 2)²(X - 3)` has a double root at `X = 2`, giving exactly three distinct
positive turning points `1, √2, √3`. -/
theorem polyG2_three_distinct_pos_roots_counterexample :
    let A : ℝ := 12
    let B : ℝ := 367 / 16
    let Γ : ℝ := -8
    let Δ : ℝ := 1
    let pθ : ℝ := 0
    let H : ℝ := 28
    (-pθ ^ 2 < A) ∧ 0 < A ∧ 0 < B ∧ 0 < Δ ∧
    polyG2X A B Γ Δ pθ H =
      C (-16) * (X - C 1) * (X - C 2) ^ 2 * (X - C 3) ∧
    (∀ γ : ℝ, (polyG2 A B Γ Δ pθ H).eval γ =
      -16 * (γ ^ 2 - 1) * (γ ^ 2 - 2) ^ 2 * (γ ^ 2 - 3)) ∧
    (polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·) = {1, √2, √3} ∧
    ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card = 3 := by
  intro A B Γ Δ pθ H
  have hGX : polyG2X A B Γ Δ pθ H =
      C (-16) * (X - C 1) * (X - C 2) ^ 2 * (X - C 3) :=
    Polynomial.funext fun x ↦ by
      simp only [polyG2X_eval, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
      dsimp only [A, B, Γ, Δ, pθ, H]; ring
  have hGpoly : polyG2 A B Γ Δ pθ H =
      C (-16) * (X ^ 2 - C ((1 : ℝ) ^ 2)) * (X ^ 2 - C ((√2) ^ 2)) ^ 2 *
        (X ^ 2 - C ((√3) ^ 2)) :=
    Polynomial.funext fun x ↦ by
      simp only [polyG2_eval, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      dsimp only [A, B, Γ, Δ, pθ, H]; ring
  have hGeval : ∀ γ : ℝ, (polyG2 A B Γ Δ pθ H).eval γ =
      -16 * (γ ^ 2 - 1) * (γ ^ 2 - 2) ^ 2 * (γ ^ 2 - 3) := fun γ ↦ by
    rw [polyG2_eval]; dsimp only [A, B, Γ, Δ, pθ, H]; ring
  have hneC : (C (-16 : ℝ) : ℝ[X]) ≠ 0 := C_ne_zero.mpr (by norm_num)
  have hroots : (polyG2 A B Γ Δ pθ H).roots =
      ([1, -1, √2, -√2, √2, -√2, √3, -√3] : List ℝ) := by
    rw [hGpoly,
      roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hneC (X_sq_sub_C_ne_zero _))
        (pow_ne_zero 2 (X_sq_sub_C_ne_zero _))) (X_sq_sub_C_ne_zero _)),
      roots_mul (mul_ne_zero (mul_ne_zero hneC (X_sq_sub_C_ne_zero _))
        (pow_ne_zero 2 (X_sq_sub_C_ne_zero _))),
      roots_mul (mul_ne_zero hneC (X_sq_sub_C_ne_zero _)),
      roots_C, zero_add, roots_pow, roots_X_sq_sub_C_sq, roots_X_sq_sub_C_sq,
      roots_X_sq_sub_C_sq, two_nsmul]
    rfl
  have hfin : (polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·) = {1, √2, √3} := by
    rw [hroots]; ext x
    have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Multiset.mem_toFinset, Finset.mem_filter, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
        first
        | linarith | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2pos⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h3pos⟩
  have hcard : ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card = 3 := by
    rw [hfin]
    have h12 : (1 : ℝ) ≠ √2 := fun h ↦ by have := congrArg (· ^ 2) h; norm_num at this
    have h13 : (1 : ℝ) ≠ √3 := fun h ↦ by have := congrArg (· ^ 2) h; norm_num at this
    have h23 : √2 ≠ √3 := fun h ↦ by have := congrArg (· ^ 2) h; norm_num at this
    simp [h12, h13, h23]
  refine ⟨by norm_num [A, pθ], by norm_num [A], by norm_num [B], by norm_num [Δ],
    hGX, hGeval, hfin, hcard⟩

/-- Explicit second derivative of `polyG2X`:
`G₂''(X) = (-192 Δ) X² + (-96 Γ) X + 2 (-1 - 16 B)`. -/
theorem polyG2X_secondDeriv_eq (A B Γ Δ pθ H : ℝ) :
    derivative^[2] (polyG2X A B Γ Δ pθ H) =
      C (-192 * Δ) * X ^ 2 + C (-96 * Γ) * X + C (2 * (-1 - 16 * B)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    polyG2X_def, derivative_add, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C,
    derivative_one, derivative_zero]
  exact Polynomial.funext fun x ↦ by
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]; ring

/-- Proof-gap analysis for `AmirVallieres.tex:628-646`: in the 4-sign-change regime
`Δ > 0, Γ < 0, B > -1/16` with nonnegative discriminant `D = 9216 Γ² + 1536 Δ (-1 - 16 B) ≥ 0`,
BOTH roots `X₁, X₂` of `G₂''(X) = 0` are strictly positive (`0 < X₁ ≤ X₂`). Dividing by
`-384 Δ < 0` in line 642 flips `>` to `<`, so no contradiction arises. -/
theorem polyG2X_secondDeriv_root_pos_of_four_sign_changes
    (A B Γ Δ pθ H : ℝ) (hΔ : 0 < Δ) (hΓ : Γ < 0) (hB : -1 / 16 < B)
    (hD : 0 ≤ 9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B)) :
    let D := 9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B)
    let X₁ := (96 * Γ + √D) / (-384 * Δ)
    let X₂ := (96 * Γ - √D) / (-384 * Δ)
    (derivative^[2] (polyG2X A B Γ Δ pθ H)).eval X₁ = 0 ∧
    (derivative^[2] (polyG2X A B Γ Δ pθ H)).eval X₂ = 0 ∧
    0 < X₁ ∧ X₁ ≤ X₂ ∧ 0 < X₂ := by
  intro D X₁ X₂
  have hsqD : √D ^ 2 = 9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B) := Real.sq_sqrt hD
  have hsqrt_lt : √D < -(96 * Γ) := by
    have hneg : 1536 * Δ * (-1 - 16 * B) < 0 := by nlinarith
    nlinarith [Real.sqrt_nonneg D]
  have hden : -384 * Δ < 0 := by linarith
  have hX1_pos : 0 < X₁ := div_pos_of_neg_of_neg (by linarith) hden
  have hX1_le_X2 : X₁ ≤ X₂ := by
    have hnonneg : 0 ≤ (-2 * √D) / (-384 * Δ) :=
      div_nonneg_of_nonpos (by linarith [Real.sqrt_nonneg D]) hden.le
    have hdiff : X₂ - X₁ = (-2 * √D) / (-384 * Δ) := by dsimp only [X₁, X₂]; ring
    linarith
  have heval (s : ℝ) (hs : s ^ 2 = 1) :
      (derivative^[2] (polyG2X A B Γ Δ pθ H)).eval ((96 * Γ + s * √D) / (-384 * Δ)) = 0 := by
    rw [polyG2X_secondDeriv_eq]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp [hΔ.ne']
    linear_combination -192 * s ^ 2 * hsqD -
      192 * (9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B)) * hs
  refine ⟨by simpa [X₁] using heval 1 (by norm_num),
    by simpa [X₂, sub_eq_add_neg] using heval (-1) (by norm_num),
    hX1_pos, hX1_le_X2, lt_of_lt_of_le hX1_pos hX1_le_X2⟩

/-! ### Sharp repaired Descartes turning-point bound -/

private lemma polyG2X_coeff_eq (A B Γ Δ pθ H : ℝ) :
    (polyG2X A B Γ Δ pθ H).coeff 4 = -16 * Δ ∧
    (polyG2X A B Γ Δ pθ H).coeff 3 = -16 * Γ ∧
    (polyG2X A B Γ Δ pθ H).coeff 2 = -1 - 16 * B ∧
    (polyG2X A B Γ Δ pθ H).coeff 1 = 16 * H + 8 * pθ ∧
    (polyG2X A B Γ Δ pθ H).coeff 0 = -16 * A - 16 * pθ ^ 2 := by
  simp only [polyG2X_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma polyG2X_natDegree_eq (A B Γ Δ pθ H : ℝ) (hΔ : Δ ≠ 0) :
    (polyG2X A B Γ Δ pθ H).natDegree = 4 := by
  apply le_antisymm
  · rw [polyG2X_def]
    compute_degree!
  · apply le_natDegree_of_ne_zero
    rw [(polyG2X_coeff_eq A B Γ Δ pθ H).1]
    exact mul_ne_zero (by norm_num) hΔ

private lemma polyG2X_coeffList_eq (A B Γ Δ pθ H : ℝ) (hΔ : Δ ≠ 0) :
    (polyG2X A B Γ Δ pθ H).coeffList =
      [-16 * Δ, -16 * Γ, -1 - 16 * B, 16 * H + 8 * pθ, -16 * A - 16 * pθ ^ 2] := by
  have hne : polyG2X A B Γ Δ pθ H ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 4) h
    rw [coeff_zero, (polyG2X_coeff_eq A B Γ Δ pθ H).1] at hc
    exact mul_ne_zero (by norm_num) hΔ hc
  have hdeg := polyG2X_natDegree_eq A B Γ Δ pθ H hΔ
  have hcs := polyG2X_coeff_eq A B Γ Δ pθ H
  rw [Polynomial.coeffList_of_ne_zero hne, hdeg]
  simp only [List.range_succ, List.range_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2]

/-- Sharp repaired turning-point bound for `V₂`: under `A > -p_θ²`, `Δ > 0`, and
`Γ ≥ 0 ∨ B ≤ -1/16 ∨ H ≤ -p_θ/2` (which rules out the unique 4-sign-change pattern and covers
all positive parameters `A, B, Γ, Δ > 0`), `polyG2X` has at most 2 non-negative roots counted with
multiplicity, and `polyG2` has at most 2 distinct non-negative turning points. -/
theorem polyG2_pos_roots_repaired_le_two (A B Γ Δ pθ H : ℝ)
    (hA : -pθ ^ 2 < A) (hΔ : 0 < Δ) (hrep : 0 ≤ Γ ∨ B ≤ -1 / 16 ∨ H ≤ -pθ / 2) :
    (polyG2X A B Γ Δ pθ H).roots.countP (0 ≤ ·) ≤ 2 ∧
    (∀ s : Finset ℝ, (∀ γ ∈ s, 0 ≤ γ ∧ (polyG2 A B Γ Δ pθ H).eval γ = 0) → s.card ≤ 2) ∧
    ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·)).card ≤ 2 := by
  have hGX_ne : polyG2X A B Γ Δ pθ H ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 4) h
    rw [coeff_zero, (polyG2X_coeff_eq A B Γ Δ pθ H).1] at hc
    exact mul_ne_zero (by norm_num) hΔ.ne' hc
  have hG_ne : polyG2 A B Γ Δ pθ H ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    rw [eval_zero, polyG2_eval] at h0
    linarith
  have h0_not_root : (polyG2X A B Γ Δ pθ H).eval 0 ≠ 0 := by
    rw [polyG2X_eval]
    linarith
  have hcount_eq :
      (polyG2X A B Γ Δ pθ H).roots.countP (0 ≤ ·) =
        (polyG2X A B Γ Δ pθ H).roots.countP (0 < ·) := by
    apply Multiset.countP_congr rfl
    intro r hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact h0_not_root ((mem_roots hGX_ne).mp hr)
    exact propext ⟨fun hle ↦ lt_of_le_of_ne hle hr0.symm, le_of_lt⟩
  have hsv : (polyG2X A B Γ Δ pθ H).signVariations ≤ 2 := by
    rw [Polynomial.signVariations, polyG2X_coeffList_eq A B Γ Δ pθ H hΔ.ne']
    apply signVariations_five_repaired_le_two (by linarith) (by linarith)
    rcases hrep with hΓ | hB | hH
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hGX_le : (polyG2X A B Γ Δ pθ H).roots.countP (0 ≤ ·) ≤ 2 := by
    rw [hcount_eq]
    exact (Polynomial.roots_countP_pos_le_signVariations (P := polyG2X A B Γ Δ pθ H)).trans hsv
  have hfin_le :
      ∀ s : Finset ℝ, (∀ γ ∈ s, 0 ≤ γ ∧ (polyG2 A B Γ Δ pθ H).eval γ = 0) → s.card ≤ 2 := by
    intro s hs
    have hinj : Set.InjOn (fun γ : ℝ ↦ γ ^ 2) (s : Set ℝ) := by
      intro x hx y hy hxy
      have hx0 : 0 ≤ x := (hs x hx).1
      have hy0 : 0 ≤ y := (hs y hy).1
      nlinarith
    have hsub : s.image (fun γ : ℝ ↦ γ ^ 2) ⊆
        (polyG2X A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨γ, hγs, rfl⟩
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hGX_ne, IsRoot.def,
        ← polyG2_eval_eq_polyG2X_eval_sq]
      exact ⟨(hs γ hγs).2, sq_nonneg γ⟩
    have hcard_filt :
        ((polyG2X A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·)).card ≤
          (polyG2X A B Γ Δ pθ H).roots.countP (0 ≤ ·) := by
      rw [Multiset.countP_eq_card_filter]
      have hsub_ms :
          ((polyG2X A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·)).val ≤
            (polyG2X A B Γ Δ pθ H).roots.filter (0 ≤ ·) := by
        rw [Finset.filter_val]
        exact Multiset.filter_le_filter _ (Multiset.dedup_le _)
      exact Multiset.card_le_card hsub_ms
    calc
      s.card = (s.image (fun γ : ℝ ↦ γ ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((polyG2X A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·)).card :=
        Finset.card_le_card hsub
      _ ≤ (polyG2X A B Γ Δ pθ H).roots.countP (0 ≤ ·) := hcard_filt
      _ ≤ 2 := hGX_le
  refine ⟨hGX_le, hfin_le, hfin_le _ ?_⟩
  intro γ hγ
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hG_ne, IsRoot.def] at hγ
  exact ⟨hγ.2, hγ.1⟩

/-- Specialization of `polyG2_pos_roots_repaired_le_two` to the positive-parameter regime
`A, B, Γ, Δ > 0` (Footnote 5, `AmirVallieres.tex:541`). -/
theorem polyG2_pos_roots_of_pos_params_le_two (A B Γ Δ pθ H : ℝ)
    (hA : 0 < A) (hΓ : 0 < Γ) (hΔ : 0 < Δ) :
    (polyG2X A B Γ Δ pθ H).roots.countP (0 ≤ ·) ≤ 2 ∧
    ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·)).card ≤ 2 := by
  have h := polyG2_pos_roots_repaired_le_two A B Γ Δ pθ H
    (by nlinarith [sq_nonneg pθ]) hΔ (Or.inl hΓ.le)
  exact ⟨h.1, h.2.2⟩

/-! ### Apsidal quadrature and periodicity (Eqs. (46), (61)) -/

/-- Apsidal angle increment `Δθ_rel` for the second potential `V₂` (Eq. (46)). -/
noncomputable def apsidalAngle2 (A B Γ Δ pθ H γmin γmax : ℝ) : ℝ :=
  4 * ∫ r in γmin..γmax, (pθ / r - r / 4) / √((polyG2 A B Γ Δ pθ H).eval r)

lemma apsidalAngle2_def (A B Γ Δ pθ H γmin γmax : ℝ) :
    apsidalAngle2 A B Γ Δ pθ H γmin γmax =
      4 * ∫ r in γmin..γmax, (pθ / r - r / 4) / √((polyG2 A B Γ Δ pθ H).eval r) := (rfl)

/-- Periodicity ratio `f₂(A, B, Γ, Δ, p_θ, H) = Δθ_rel / π - 1`
(Eq. (61), `AmirVallieres.tex:653-659`). -/
noncomputable def periodRatio2 (A B Γ Δ pθ H γmin γmax : ℝ) : ℝ :=
  apsidalAngle2 A B Γ Δ pθ H γmin γmax / Real.pi - 1

lemma periodRatio2_def (A B Γ Δ pθ H γmin γmax : ℝ) :
    periodRatio2 A B Γ Δ pθ H γmin γmax =
      apsidalAngle2 A B Γ Δ pθ H γmin γmax / Real.pi - 1 := (rfl)

/-- Apsidal quadrature formula for `V₂` (Eq. (46)), specializing `rel_apsidal_integral_eq`
with `mPow = 1` and `G = (polyG2 A B Γ Δ pθ H).eval`. -/
theorem pot2_apsidal_integral_eq {A B Γ Δ pθ H : ℝ} {γ θ γ' θ' : ℝ → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hγ_cont : ContinuousOn γ (Icc t₁ t₂)) (hθ_cont : ContinuousOn θ (Icc t₁ t₂))
    (hγ_pos : ∀ t ∈ Icc t₁ t₂, 0 < γ t)
    (hγ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt γ (γ' t) t)
    (hθ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt θ (θ' t) t)
    (hγ'_pos : ∀ t ∈ Ioo t₁ t₂, 0 < γ' t)
    (hθ'_eq : ∀ t ∈ Icc t₁ t₂, θ' t = 2 * pθ / (γ t) ^ 2 - 1 / 2)
    (hH : ∀ t ∈ Ioo t₁ t₂, H = (γ' t) ^ 2 / 4 + effPot2 A B Γ Δ pθ (γ t)) :
    θ t₂ - θ t₁ = apsidalAngle2 A B Γ Δ pθ H (γ t₁) (γ t₂) := by
  have hG : ∀ t ∈ Ioo t₁ t₂,
      4 * (γ t) ^ (2 * 1) * (γ' t) ^ 2 = (polyG2 A B Γ Δ pθ H).eval (γ t) := by
    intro t ht_mem
    have hγne : γ t ≠ 0 := (hγ_pos t (Ioo_subset_Icc_self ht_mem)).ne'
    simpa using relKinetic_eq_eval_polyG2 A B Γ Δ pθ H (γ t) (γ' t) hγne (hH t ht_mem)
  have hint := rel_apsidal_integral_eq (G := fun r ↦ (polyG2 A B Γ Δ pθ H).eval r)
    (mPow := 1) (by norm_num) ht hγ_cont hθ_cont hγ_pos hγ_deriv hθ_deriv hγ'_pos hθ'_eq hG
  simpa [apsidalAngle2_def] using hint

/-- Rational periodicity criterion for `V₂` (Eq. (61), `AmirVallieres.tex:653-659`):
a radially periodic
orbit with apsidal increment `apsidalAngle2 A B Γ Δ pθ H γmin γmax` closes after `m ≥ 1` radial
periods iff `periodRatio2 A B Γ Δ pθ H γmin γmax ∈ ℚ`. -/
theorem pot2_periodic_orbit_iff {A B Γ Δ pθ H γmin γmax T : ℝ} {γ θ : ℝ → ℝ}
    (hγ_pos : ∃ t₀, 0 < γ t₀) (hγ_per : ∀ t, γ (t + T) = γ t)
    (hθ_adv : ∀ t, θ (t + T) = θ t + 2 * apsidalAngle2 A B Γ Δ pθ H γmin γmax) :
    (∃ m : ℕ, 0 < m ∧ ∀ t, polarPoint (γ (t + (m : ℝ) * T)) (θ (t + (m : ℝ) * T)) =
      polarPoint (γ t) (θ t)) ↔
      ∃ α : ℚ, periodRatio2 A B Γ Δ pθ H γmin γmax = (α : ℝ) := by
  rw [periodRatio2_def]
  exact planar_periodic_orbit_iff_rational hγ_pos hγ_per hθ_adv

end Papers.arxiv_1801_06276
