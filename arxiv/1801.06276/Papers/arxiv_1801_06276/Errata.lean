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

public import Papers.arxiv_1801_06276.FirstPotential
public import Papers.arxiv_1801_06276.SecondPotential
public import Papers.arxiv_1801_06276.ThirdPotential

/-!
# Errata Disproofs and Standing-Hypothesis Non-Vacuity Witnesses

Public, `sorry`-free disproof theorems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the mathematical discrepancies identified in
`AmirVallieres.tex` (`arXiv:1801.06276v1`), together with concrete standing-hypothesis
non-vacuity witnesses and sharp repairs.

## Main declarations

* `erratum_g2_at_most_two_turning_points_false`, `erratum_g2_three_turning_points_possible`,
  `erratum_g2_secondDeriv_root_pos_witness`, `erratum_g2_discriminant_typo`,
  `erratum_g2_nonvacuity_physical_witness`: disproofs and physical witness for the `G₂`
  turning-point bound (`AmirVallieres.tex:599-650`, paired with the sharp repair
  `polyG2_pos_roots_repaired_le_two` in `SecondPotential.lean`).
* `erratum_force_v1_not_proportional`, `erratum_force_v2_not_proportional`,
  `erratum_force_v2_limit_typo`, `erratum_force_v3_not_proportional`,
  `erratum_force_v3_limit_typo`: disproofs of exact force proportionality and misprinted
  `γ → 0⁺` large-radius limit filters (`AmirVallieres.tex:363-398, 549-584, 759-793`).
* `erratum_v1_newton_omega_sq_iff`: verification that `ω² = ω_c²` is required in
  Eq. (20) (`AmirVallieres.tex:282`).

## Source correspondence

* `AmirVallieres.tex` (`arXiv:1801.06276v1`), lines 282, 363–398, 549–650, and 759–793.
-/

public section

namespace Papers.arxiv_1801_06276

open Filter Polynomial
open scoped Topology

/-! ### Erratum 1: `G₂` turning-point bound and 3-root claim (`AmirVallieres.tex:599-650`) -/

/-- Direct disproof of the unrepaired `G₂` turning-point claim (`AmirVallieres.tex:599-650`):
under `A > -p_θ²` (Eq. (51)) and `Δ > 0` (Eq. (54)), `G₂` need not have at
most two non-negative roots (`A = 576, B = 4367/16, Γ = -30, Δ = 1, p_θ = 0, H = 820` has
the four distinct positive roots `1, 2, 3, 4`). -/
theorem erratum_g2_at_most_two_turning_points_false :
    ¬ (∀ A B Γ Δ pθ H : ℝ, -pθ ^ 2 < A → 0 < Δ →
        ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 ≤ ·)).card ≤ 2) := by
  intro hall
  obtain ⟨hA, _, _, hΔ, _, _, _, hfin, _⟩ := polyG2_four_pos_roots_counterexample
  have hle := hall 576 (4367 / 16) (-30) 1 0 820 hA hΔ
  have hsub :
      (polyG2 576 (4367 / 16) (-30) 1 0 820).roots.toFinset.filter (0 < ·) ⊆
        (polyG2 576 (4367 / 16) (-30) 1 0 820).roots.toFinset.filter (0 ≤ ·) := by
    intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    exact ⟨hγ.1, hγ.2.le⟩
  have h4 :
      ((polyG2 576 (4367 / 16) (-30) 1 0 820).roots.toFinset.filter (0 < ·)).card = 4 := by
    rw [hfin]
    norm_num
  have hcard := Finset.card_le_card hsub
  omega

/-- Direct disproof of `AmirVallieres.tex:649` ("the case of three turning points is
impossible"): `A = 12, B = 367/16, Γ = -8, Δ = 1, p_θ = 0, H = 28` satisfies `A > -p_θ²` and
`Δ > 0` (with `A, B, Δ > 0`) and yields exactly three distinct positive turning points
`1, √2, √3`. -/
theorem erratum_g2_three_turning_points_possible :
    ∃ A B Γ Δ pθ H : ℝ, -pθ ^ 2 < A ∧ 0 < A ∧ 0 < B ∧ 0 < Δ ∧
      ((polyG2 A B Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card = 3 := by
  obtain ⟨hA, hAp, hBp, hΔp, _, _, _, hcard⟩ :=
    polyG2_three_distinct_pos_roots_counterexample
  exact ⟨12, 367 / 16, -8, 1, 0, 28, hA, hAp, hBp, hΔp, hcard⟩

/-- Under all assumptions of `AmirVallieres.tex:618` and real inflection discriminant
`D ≥ 0`, both inflection points `X₁` and `X₂` of `G₂(X)` are strictly positive, explaining why
dividing by `-384 Δ < 0` at `AmirVallieres.tex:642` flips `>` to `<` rather than giving a
contradiction. -/
theorem erratum_g2_secondDeriv_root_pos_witness :
    ∃ A B Γ Δ pθ H : ℝ,
      Γ < 0 ∧ -1 / 16 < B ∧ -pθ / 2 < H ∧ -pθ ^ 2 < A ∧ 0 < Δ ∧
      0 ≤ 9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B) ∧
      0 < (96 * Γ + √(9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B))) / (-384 * Δ) ∧
      0 < (96 * Γ - √(9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B))) / (-384 * Δ) := by
  have h := polyG2X_secondDeriv_root_pos_of_four_sign_changes
    576 (4367 / 16) (-30) 1 0 820 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨576, 4367 / 16, -30, 1, 0, 820, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, h.2.2.1, h.2.2.2.2⟩

/-- The discriminant formula `9216 Γ² + 1536 Δ (1 - 16 B)` printed at
`AmirVallieres.tex:636` differs from the true second-derivative discriminant
`9216 Γ² + 1536 Δ (-1 - 16 B)` whenever `Δ ≠ 0`. -/
theorem erratum_g2_discriminant_typo (B Γ Δ : ℝ) (hΔ : Δ ≠ 0) :
    9216 * Γ ^ 2 + 1536 * Δ * (1 - 16 * B) ≠
      9216 * Γ ^ 2 + 1536 * Δ * (-1 - 16 * B) := by
  intro h
  have hdiff : 3072 * Δ = 0 := by linarith
  exact hΔ ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))

/-- Standing-hypothesis non-vacuity witness on physical parameters: taking `m = 1, q = 1, B = 1`
(`ℓ_B = 1, ω_c = 1`) and `a = 576, b = 4367/16, c = -30, d = 1` produces the exact 4-root
dimensionless `V₂` parameters at turning point `γ = 2` with `dθ = -1/2` (`p_θ = 0`,
`H = 820`). -/
theorem erratum_g2_nonvacuity_physical_witness :
    let m : ℝ := 1
    let q : ℝ := 1
    let Bmag : ℝ := 1
    let a : ℝ := 576
    let b : ℝ := 4367 / 16
    let c : ℝ := -30
    let d : ℝ := 1
    let lB := magneticLength m Bmag
    let wc := cyclotronFreq q m Bmag
    let A := a / (lB * q ^ 2)
    let B' := b * lB ^ 3 / q ^ 2
    let Γ := c * lB ^ 5 / q ^ 2
    let Δ := d * lB ^ 7 / q ^ 2
    let pθ := pThetaRel 2 (-1 / 2)
    let H := dimlessRelHamiltonian (dimlessPot2 A B' Γ Δ) 2 0 (-1 / 2)
    0 < m ∧ q ≠ 0 ∧ Bmag ≠ 0 ∧ lB = 1 ∧ wc = 1 ∧
      -pθ ^ 2 < A ∧ 0 < Δ ∧ H = effPot2 A B' Γ Δ pθ 2 ∧
      ((polyG2 A B' Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card = 4 := by
  intro m q Bmag a b c d lB wc A B' Γ Δ pθ H
  have hlB : lB = 1 := by
    dsimp only [lB]
    rw [magneticLength_def]
    norm_num
  have hwc : wc = 1 := by
    dsimp only [wc]
    rw [cyclotronFreq_def]
    norm_num
  have hpθ : pθ = 0 := by dsimp only [pθ]; rw [pThetaRel_def]; norm_num
  have hA : A = 576 := by dsimp only [A]; rw [hlB]; norm_num [a, q]
  have hB' : B' = 4367 / 16 := by dsimp only [B']; rw [hlB]; norm_num [b, q]
  have hΓ : Γ = -30 := by dsimp only [Γ]; rw [hlB]; norm_num [c, q]
  have hΔ : Δ = 1 := by dsimp only [Δ]; rw [hlB]; norm_num [d, q]
  have hH : H = 820 := by
    dsimp only [H]
    rw [dimlessRelHamiltonian_def, dimlessPot2_def, hA, hB', hΓ, hΔ]
    norm_num
  have heff : effPot2 A B' Γ Δ pθ 2 = 820 := by
    rw [effPot2_def, hpθ, hA, hB', hΓ, hΔ]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, hfin, _⟩ := polyG2_four_pos_roots_counterexample
  have hcard : ((polyG2 A B' Γ Δ pθ H).roots.toFinset.filter (0 < ·)).card = 4 := by
    rw [hA, hB', hΓ, hΔ, hpθ, hH, hfin]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hlB, hwc, ?_, ?_, ?_, hcard⟩
  · rw [hpθ, hA]; norm_num
  · rw [hΔ]; norm_num
  · rw [hH, heff]

/-! ### Erratum 2: Force derivative multiplicities and limit-filter typos -/

/-- Exact negative radial derivative `-∂V_eff1/∂γ` is not a constant scalar multiple of the
dropped-multiplicity expression `rhsForce1` (Eq. (31), `AmirVallieres.tex:363-367`). -/
theorem erratum_force_v1_not_proportional :
    ¬ (∃ c : ℝ, ∀ γ : ℝ, 0 < γ →
        -deriv (effPot1 1 1 1 0) γ = c * rhsForce1 1 1 1 0 γ) := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  rw [(hasDerivAt_effPot1 1 1 1 0 (by norm_num : (1 : ℝ) ≠ 0)).deriv, rhsForce1_def] at h1
  rw [(hasDerivAt_effPot1 1 1 1 0 (by norm_num : (2 : ℝ) ≠ 0)).deriv, rhsForce1_def] at h2
  norm_num at h1 h2
  linarith

/-- Exact negative radial derivative `-∂V_eff2/∂γ` is not a constant scalar multiple of the
dropped-multiplicity expression `rhsForce2` (Eq. (48), `AmirVallieres.tex:549-555`). -/
theorem erratum_force_v2_not_proportional :
    ¬ (∃ c : ℝ, ∀ γ : ℝ, 0 < γ →
        -deriv (effPot2 1 1 1 1 0) γ = c * rhsForce2 1 1 1 1 0 γ) := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  rw [(hasDerivAt_effPot2 1 1 1 1 0 (by norm_num : (1 : ℝ) ≠ 0)).deriv, rhsForce2_def] at h1
  rw [(hasDerivAt_effPot2 1 1 1 1 0 (by norm_num : (2 : ℝ) ≠ 0)).deriv, rhsForce2_def] at h2
  norm_num at h1 h2
  linarith

/-- The literal `γ → 0⁺` filter printed in Eq. (52) (`AmirVallieres.tex:583`)
does not converge to `1` when `A + p_θ² ≠ 0` and `Δ ≠ 0` (the intended filter is `γ → +∞`, as
proved in `rhsForce2_ratio_atTop`). -/
theorem erratum_force_v2_limit_typo :
    ¬ Tendsto (fun γ ↦ rhsForce2 1 1 1 1 0 γ / (-1 * γ ^ 5)) (𝓝[>] 0) (𝓝 1) := by
  intro ht
  have hev : (fun γ ↦ rhsForce2 1 1 1 1 0 γ / (-1 * γ ^ 5)) =ᶠ[𝓝[>] 0]
      fun γ ↦ 1 + (17 / 16) * (γ ^ 4)⁻¹ + (γ ^ 2)⁻¹ - (γ ^ 8)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [rhsForce2_def]
    field_simp [hγ.ne']
    ring
  have ht' : Tendsto (fun γ : ℝ ↦ 1 + (17 / 16) * (γ ^ 4)⁻¹ + (γ ^ 2)⁻¹ - (γ ^ 8)⁻¹)
      (𝓝[>] 0) (𝓝 1) := (tendsto_congr' hev).1 ht
  have hbd : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      0 < 1 + (17 / 16) * (γ ^ 4)⁻¹ + (γ ^ 2)⁻¹ - (γ ^ 8)⁻¹ :=
    ht' (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlim : Tendsto (fun γ : ℝ ↦ 1 + (17 / 16) * (γ ^ 4)⁻¹ + (γ ^ 2)⁻¹ - (γ ^ 8)⁻¹)
      (𝓝[>] 0) atBot := by
    have hev2 : (fun γ : ℝ ↦ 1 + (17 / 16) * (γ ^ 4)⁻¹ + (γ ^ 2)⁻¹ - (γ ^ 8)⁻¹) =ᶠ[𝓝[>] 0]
        fun γ ↦ (γ ^ 8)⁻¹ * (-1 + (γ ^ 6 + (17 / 16) * γ ^ 4 + γ ^ 8)) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      field_simp [hγ.ne']
      ring
    rw [tendsto_congr' hev2]
    have hpow8 : Tendsto (fun γ : ℝ ↦ (γ ^ 8)⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_pow 8).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact pow_pos hγ 8)))
    have hcont : Continuous
        (fun γ : ℝ ↦ -1 + (γ ^ 6 + (17 / 16) * γ ^ 4 + γ ^ 8)) := by fun_prop
    have hbr := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hbr' : Tendsto (fun γ : ℝ ↦ -1 + (γ ^ 6 + (17 / 16) * γ ^ 4 + γ ^ 8))
        (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using hbr
    exact hpow8.atTop_mul_neg (by norm_num) hbr'
  have hlt := hlim.eventually_lt_atBot (0 : ℝ)
  have hfalse : ∀ᶠ γ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hbd, hlt] with γ h1 h2
    linarith
  exact (Filter.frequently_false (𝓝[>] (0 : ℝ))) hfalse.frequently

/-- Exact negative radial derivative `-∂V_eff3/∂γ` is not a constant scalar multiple of the
dropped-multiplicity expression `rhsForce3` (Eq. (69), `AmirVallieres.tex:759-764`). -/
theorem erratum_force_v3_not_proportional :
    ¬ (∃ c : ℝ, ∀ γ : ℝ, 0 < γ →
        -deriv (effPot3 1 1 1 1 0 0) γ = c * rhsForce3 1 1 1 1 0 0 γ) := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  rw [neg_deriv_effPot3_eq 1 1 1 1 0 0 (by norm_num : (1 : ℝ) ≠ 0), rhsForce3_def] at h1
  rw [neg_deriv_effPot3_eq 1 1 1 1 0 0 (by norm_num : (2 : ℝ) ≠ 0), rhsForce3_def] at h2
  norm_num at h1 h2
  linarith

/-- The literal `γ → 0⁺` filter printed in Eq. (73) (`AmirVallieres.tex:792`)
does not converge to `1` when `A ≠ 0` and `E ≠ 1/16` (the intended filter is `γ → +∞`, as
proved in `rhsForce3_div_large_tendsto`). -/
theorem erratum_force_v3_limit_typo :
    ¬ Tendsto (fun γ ↦ rhsForce3 1 1 1 1 0 0 γ / (-(1 / 16 - 0) * γ)) (𝓝[>] 0) (𝓝 1) := by
  intro ht
  have hev : (fun γ ↦ rhsForce3 1 1 1 1 0 0 γ / (-(1 / 16 - 0) * γ)) =ᶠ[𝓝[>] 0]
      fun γ ↦ (γ ^ 6)⁻¹ * (-16 + (-16 * γ - 16 * γ ^ 2 - 16 * γ ^ 3 + γ ^ 6)) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [rhsForce3_def]
    field_simp [hγ.ne']
    ring
  have ht' : Tendsto
      (fun γ : ℝ ↦ (γ ^ 6)⁻¹ * (-16 + (-16 * γ - 16 * γ ^ 2 - 16 * γ ^ 3 + γ ^ 6)))
      (𝓝[>] 0) (𝓝 1) := (tendsto_congr' hev).1 ht
  have hbd : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      0 < (γ ^ 6)⁻¹ * (-16 + (-16 * γ - 16 * γ ^ 2 - 16 * γ ^ 3 + γ ^ 6)) :=
    ht' (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpow6 : Tendsto (fun γ : ℝ ↦ (γ ^ 6)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 6).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact pow_pos hγ 6))
  have hcont : Continuous
      (fun γ : ℝ ↦ -16 + (-16 * γ - 16 * γ ^ 2 - 16 * γ ^ 3 + γ ^ 6)) := by fun_prop
  have hbr : Tendsto (fun γ : ℝ ↦ -16 + (-16 * γ - 16 * γ ^ 2 - 16 * γ ^ 3 + γ ^ 6))
      (𝓝[>] 0) (𝓝 (-16)) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hlim : Tendsto
      (fun γ : ℝ ↦ (γ ^ 6)⁻¹ * (-16 + (-16 * γ - 16 * γ ^ 2 - 16 * γ ^ 3 + γ ^ 6)))
      (𝓝[>] 0) atBot := hpow6.atTop_mul_neg (by norm_num) hbr
  have hlt := hlim.eventually_lt_atBot (0 : ℝ)
  have hfalse : ∀ᶠ γ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hbd, hlt] with γ h1 h2
    linarith
  exact (Filter.frequently_false (𝓝[>] (0 : ℝ))) hfalse.frequently

/-! ### Erratum 3: Subscript typo `ω²` for `ω_c²` in Eq. (20) -/

/-- In Eq. (20) (`AmirVallieres.tex:282`), replacing `ω_c²` by an arbitrary `ω²`
is consistent with the dimensionless angular equation `2 γ γ' dθ + γ² dθ' + γ γ' = 0` (when
`γ ≠ 0`, `Λ = γ`, and `dθ' ≠ 0`) if and only if `ω² = ω_c²`. -/
theorem erratum_v1_newton_omega_sq_iff {B Γ Δ pθ H γ γ' dθ dθ' wc ω : ℝ}
    (hγ : γ ≠ 0) (hH : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ)
    (hwc : wc ≠ 0) (hω : ω ≠ 0) (hdθ' : dθ' ≠ 0)
    (hang : 2 * γ * γ' * dθ + γ ^ 2 * dθ' + γ * γ' = 0) :
    let Λ := pot1_lambda B Γ Δ pθ H γ γ'
    let θ' := wc * dθ
    let θ'' := wc ^ 2 * dθ'
    2 * Λ * γ' * θ' / wc + Λ ^ 2 * θ'' / ω ^ 2 + Λ * γ' = 0 ↔ ω ^ 2 = wc ^ 2 := by
  intro Λ θ' θ''
  have hΛ : Λ = γ := pot1_lambda_eq_gamma hγ hH
  have h2 : 2 * Λ * γ' * dθ + Λ ^ 2 * dθ' + Λ * γ' = 0 :=
    pot1_newton_rel_2_of_angular hγ hH hang
  have hwc_mul : 2 * Λ * γ' * θ' / wc = 2 * Λ * γ' * dθ := by
    dsimp only [θ']
    field_simp [hwc]
  have hdiff :
      2 * Λ * γ' * θ' / wc + Λ ^ 2 * θ'' / ω ^ 2 + Λ * γ' =
        Λ ^ 2 * dθ' * (wc ^ 2 / ω ^ 2 - 1) := by
    rw [hwc_mul]
    dsimp only [θ'']
    have hid :
        2 * Λ * γ' * dθ + Λ ^ 2 * (wc ^ 2 * dθ') / ω ^ 2 + Λ * γ' -
            Λ ^ 2 * dθ' * (wc ^ 2 / ω ^ 2 - 1) =
          2 * Λ * γ' * dθ + Λ ^ 2 * dθ' + Λ * γ' := by
      ring
    linarith
  rw [hdiff, hΛ]
  have hcoef : γ ^ 2 * dθ' ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ) hdθ'
  rw [mul_eq_zero, or_iff_right hcoef, sub_eq_zero,
    div_eq_one_iff_eq (pow_ne_zero 2 hω), eq_comm]

end Papers.arxiv_1801_06276
