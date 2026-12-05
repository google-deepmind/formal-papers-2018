module

public import Papers.arxiv_1809_05251.Defs

/-!
# Restricted-Analytic Harmonic Subclass and Bloch Formulas for `arXiv:1809.05251v1`

Formalizes Definition 1.1, Facts (i)--(iii) (lines 76--84), non-degenerate intended-domain
inhabitants, and the Bloch mapping definitions and Colonna's formulas (Eq. (1.3),
lines 120--141) of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic
univalent mappings with a restricted analytic part"*, `arXiv:1809.05251v1`:

1. **Restricted-analytic harmonic subclass $\mathcal{S}_H^\delta[\alpha, \beta]$
   (`IsHarmonicRestrictedAnalytic`)**: Definition 1.1, antitonicity in $\delta$, and Facts
   (i)--(iii) (`\mathcal{S}_H^\delta[\alpha, \beta] \subseteq \mathcal{S}_{\mathcal{H}}` for
   $\delta \ge 1$, `\mathcal{S}_H^\delta[\alpha, 0] \subseteq \mathcal{S}_{\mathcal{H}}^0` for
   $\delta \ge 1$, and analytic-part membership in $\mathcal{C}(\alpha)$ for $\delta \ge 1$ and
   $\mathcal{S}^*(\alpha)$ for $\delta \ge 0$).
2. **Non-degenerate intended-domain witnesses**: constructs the quadratic-plus-conjugate witness
   $f_{\delta,\alpha,\beta}(z) = h(z) + \beta\,\overline{h(z)}$ with
   $h(z) = z + \frac{1-\alpha}{2^\delta(2-\alpha)} z^2$, showing joint satisfiability of
   `IsHarmonicRestrictedAnalytic δ α β` for all `0 ≤ δ`, `0 ≤ α < 1`, `0 ≤ β < 1` with nontrivial
   `a₂ ≠ 0` and `β > 0`.
3. **Harmonic Bloch mappings and Colonna's formulas (Eq. (1.3))**: defines
   `IsHarmonicBlochMapping` and `harmonicBlochNorm`, and proves both decomposed and dilatation
   expressions for `Complex.harmonicBlochSeminorm`.

## Main declarations

* `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic`,
  `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_of_add_conj`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.canonical_parts`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.anti_delta`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.isStarlikeOfOrder_analyticPart`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.isConvexOfOrder_analyticPart`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.injOn_ball`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.isHarmonicSchlicht`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.isHarmonicSchlichtZero`: Definition 1.1
  and Facts (i)--(iii).
* `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_affine`,
  `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_quadWitness`: concrete intended-domain
  witnesses for all `0 ≤ δ`, `0 ≤ α < 1`, `0 ≤ β < 1`.
* `Papers.arxiv_1809_05251.IsHarmonicBlochMapping`,
  `Papers.arxiv_1809_05251.harmonicBlochNorm`,
  `Papers.arxiv_1809_05251.harmonicBlochSeminorm_eq_sup_add_conj`,
  `Papers.arxiv_1809_05251.harmonicBlochSeminorm_eq_sup_dilatation`: harmonic Bloch mappings,
  Banach norm, and Eq. (1.3).

## Source correspondence

* Definition 1.1 & Facts (i)--(iii) (lines 76--84): `IsHarmonicRestrictedAnalytic`,
  `IsHarmonicRestrictedAnalytic.anti_delta`,
  `IsHarmonicRestrictedAnalytic.isConvexOfOrder_analyticPart`,
  `IsHarmonicRestrictedAnalytic.isHarmonicSchlicht`,
  `IsHarmonicRestrictedAnalytic.isHarmonicSchlichtZero`,
  `IsHarmonicRestrictedAnalytic.isStarlikeOfOrder_analyticPart`.
* Eq. (1.3) (lines 120--141): `IsHarmonicBlochMapping`, `harmonicBlochNorm`,
  `harmonicBlochSeminorm_eq_sup_add_conj`, `harmonicBlochSeminorm_eq_sup_dilatation`.

## Formalization Notes

Proposition 1.1 is analyzed and repaired in `ErrataConvexityArea.lean`.
-/

@[expose] public section

namespace Papers.arxiv_1809_05251

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. The restricted-analytic harmonic subclass $\mathcal{S}_H^\delta[\alpha, \beta]$ -/

section RestrictedAnalyticHarmonicClass

/-- **Restricted-analytic harmonic subclass $\mathcal{S}_H^\delta[\alpha, \beta]$:** a function
`f : ℂ → ℂ` belongs to $\mathcal{S}_H^\delta[\alpha, \beta]$ (`\alpha, \beta \in [0, 1)`,
`\delta \in \mathbb{R}`) if `f ∈ IsSensePreservingHarmonic` ($f \in \mathcal{H}$), its canonical
analytic part `harmonicAnalyticPart f` belongs to Kumar's class `IsKumarStarlike δ α`
($\mathcal{S}^\delta[\alpha]$), and its first co-analytic Taylor coefficient has modulus
$|b_1| = |g'(0)| = \beta$. -/
def IsHarmonicRestrictedAnalytic (δ α β : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ IsSensePreservingHarmonic f ∧
    IsKumarStarlike δ α (harmonicAnalyticPart f) ∧
    ‖deriv (harmonicCoanalyticPart f) 0‖ = β

/-- Definitional unfolding of `IsHarmonicRestrictedAnalytic`. -/
lemma isHarmonicRestrictedAnalytic_def {δ α β : ℝ} {f : ℂ → ℂ} :
    IsHarmonicRestrictedAnalytic δ α β f ↔
      0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ IsSensePreservingHarmonic f ∧
        IsKumarStarlike δ α (harmonicAnalyticPart f) ∧
        ‖deriv (harmonicCoanalyticPart f) 0‖ = β := Iff.rfl

/-- Characterization of `IsHarmonicRestrictedAnalytic`. -/
@[simp, grind =]
lemma isHarmonicRestrictedAnalytic_iff {δ α β : ℝ} {f : ℂ → ℂ} :
    IsHarmonicRestrictedAnalytic δ α β f ↔
      0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 ∧ IsSensePreservingHarmonic f ∧
        IsKumarStarlike δ α (harmonicAnalyticPart f) ∧
        ‖deriv (harmonicCoanalyticPart f) 0‖ = β := Iff.rfl

/-- Explicit decomposition constructor for `IsHarmonicRestrictedAnalytic`: if `h, g` are holomorphic
on `Metric.ball (0 : ℂ) 1` with `g 0 = 0`, `h ∈ IsKumarStarlike δ α`, `0 ≤ β`, `β < 1`,
`‖deriv g 0‖ = β`, `f = h + conj g` on `Metric.ball (0 : ℂ) 1`, and `‖deriv g z‖ < ‖deriv h z‖`
on `Metric.ball (0 : ℂ) 1`, then `f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem isHarmonicRestrictedAnalytic_of_add_conj {δ α β : ℝ} {f h g : ℂ → ℂ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hh_kumar : IsKumarStarlike δ α h)
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hb1 : ‖deriv g 0‖ = β)
    (hsense : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖)
    (hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    IsHarmonicRestrictedAnalytic δ α β f := by
  have hh_diff := hh_kumar.isNormalizedAnalytic.differentiableOn
  have hh_an := hh_diff.analyticOnNhd isOpen_ball
  have hg_an := hg_diff.analyticOnNhd isOpen_ball
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := fun z hz ↦
    (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ hf_eq w hw)).mpr (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
  have hf_sp_sum : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball 0 1) :=
    (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh_an z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt)).mpr hsense
  have hf_sp : IsSensePreservingOn f (ball 0 1) := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hf_eq w hw
    rw [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]
    exact hf_sp_sum z hz
  obtain ⟨heq_h, heq_g⟩ := harmonicAnalyticPart_eqOn_of_add_conj hh_diff hg_diff hg0 hf_eq
  have hderiv_g0 : deriv (harmonicCoanalyticPart f) 0 = deriv g 0 :=
    (heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq
  exact ⟨hh_kumar.alpha_nonneg, hh_kumar.alpha_lt_one, hβ0, hβ1, ⟨hf_harm, hf_sp⟩,
    hh_kumar.congr heq_h.symm, hderiv_g0.symm ▸ hb1⟩

/-- Extracting all canonical properties of `h = harmonicAnalyticPart f` and
`g = harmonicCoanalyticPart f` from `f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.canonical_parts {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    let h := harmonicAnalyticPart f
    let g := harmonicCoanalyticPart f
    IsKumarStarlike δ α h ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      h 0 = 0 ∧ g 0 = 0 ∧ deriv h 0 = 1 ∧ ‖deriv g 0‖ = β ∧
      ‖taylorCoeffZero g 1‖ = β ∧ ‖secondDilatation f 0‖ = β ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) := by
  intro h g
  obtain ⟨_, _, _, _, hf_sp, hh_kumar, hb1⟩ := hf
  obtain ⟨hh_an, hg_an, hg0, hdecomp⟩ := harmonicAnalyticPart_spec hf_sp.1
  have hsense_sum : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball 0 1) := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdecomp w hw
    rw [← hev.planarWirtingerDeriv, ← hev.planarWirtingerDerivBar]
    exact hf_sp.2 z hz
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ :=
    (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh_an z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt)).mp hsense_sum
  have hh0 := hh_kumar.isNormalizedAnalytic.map_zero
  have hhd0 := hh_kumar.isNormalizedAnalytic.deriv_zero
  have htc_g1 : ‖taylorCoeffZero g 1‖ = β := by rw [taylorCoeffZero_one]; exact hb1
  have hdil0 : ‖secondDilatation f 0‖ = β := by
    rw [secondDilatation_apply]
    change ‖deriv g 0 / deriv h 0‖ = β
    rw [hhd0, div_one, hb1]
  exact ⟨hh_kumar, hg_an.differentiableOn, hh0, hg0, hhd0, hb1, htc_g1, hdil0, hdecomp, hlt⟩

/-- For any `f ∈ IsHarmonicRestrictedAnalytic δ α β`, `f 0 = 0`. -/
theorem IsHarmonicRestrictedAnalytic.map_zero {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) : f 0 = 0 := by
  obtain ⟨_, _, hh0, hg0, _, _, _, _, hdecomp, _⟩ := hf.canonical_parts
  rw [hdecomp 0 (mem_ball_self one_pos), hh0, hg0, RingHom.map_zero, add_zero]

/-- **Antitonicity of $\mathcal{S}_H^\delta[\alpha, \beta]$ in $\delta$:** if `δ₁ ≤ δ₂`, then
`IsHarmonicRestrictedAnalytic δ₂ α β f` implies `IsHarmonicRestrictedAnalytic δ₁ α β f`. -/
theorem IsHarmonicRestrictedAnalytic.anti_delta {δ₁ δ₂ α β : ℝ} (hδ : δ₁ ≤ δ₂) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ₂ α β f) :
    IsHarmonicRestrictedAnalytic δ₁ α β f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1.anti_delta hδ,
    hf.2.2.2.2.2.2⟩

/-- **Fact (iii) (lines 83--84):** for `δ ≥ 0`, the analytic part of every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` is starlike of order `α` (so $f$ belongs to the
Zhu--Huang class $\mathcal{S}_H^\beta[S_\alpha]$). -/
theorem IsHarmonicRestrictedAnalytic.isStarlikeOfOrder_analyticPart {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    IsStarlikeOfOrder α (harmonicAnalyticPart f) :=
  hf.2.2.2.2.2.1.isStarlikeOfOrder hδ

/-- **Fact (ii) (line 82):** for `δ ≥ 1`, the analytic part of every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` is convex of order `α` (so $f$ belongs to the
Zhu--Huang class $\mathcal{S}_H^\beta[C_\alpha]$). -/
theorem IsHarmonicRestrictedAnalytic.isConvexOfOrder_analyticPart {δ α β : ℝ} (hδ : 1 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    IsConvexOfOrder α (harmonicAnalyticPart f) :=
  hf.2.2.2.2.2.1.isConvexOfOrder hδ

/-- **Fact (i), part 1 (line 81):** for `δ ≥ 1`, every `f ∈ IsHarmonicRestrictedAnalytic δ α β` is
globally univalent (`InjOn f (ball 0 1)`) via Clunie and Sheil-Small's convex-range univalence
criterion. -/
theorem IsHarmonicRestrictedAnalytic.injOn_ball {δ α β : ℝ} (hδ : 1 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    Set.InjOn f (ball (0 : ℂ) 1) := by
  obtain ⟨hh_kumar, hg_diff, _, _, _, _, _, _, hdecomp, hlt⟩ := hf.canonical_parts
  let h := harmonicAnalyticPart f
  let g := harmonicCoanalyticPart f
  have hsense_sum : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball 0 1) :=
    (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ hh_kumar.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ hg_diff.differentiableAt (isOpen_ball.mem_nhds hz))).mpr hlt
  have hinj := injOn_add_conj_ball_of_isConvexOfOrder hf.1 (hh_kumar.isConvexOfOrder hδ)
    hg_diff hsense_sum
  exact hinj.congr fun z hz ↦ (hdecomp z hz).symm

/-- **Fact (i), part 2 (line 81):** for `δ ≥ 1`, $\mathcal{S}_H^\delta[\alpha, \beta] \subseteq
\mathcal{S}_{\mathcal{H}}$ (`IsHarmonicSchlicht f`). -/
theorem IsHarmonicRestrictedAnalytic.isHarmonicSchlicht {δ α β : ℝ} (hδ : 1 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    IsHarmonicSchlicht f :=
  ⟨hf.2.2.2.2.1, hf.injOn_ball hδ, hf.2.2.2.2.2.1.isNormalizedAnalytic.map_zero,
    hf.2.2.2.2.2.1.isNormalizedAnalytic.deriv_zero⟩

/-- **Fact (i), part 3 (line 81):** for `δ ≥ 1` and `β = 0`,
$\mathcal{S}_H^\delta[\alpha, 0] \subseteq \mathcal{S}_{\mathcal{H}}^0$
(`IsHarmonicSchlichtZero f`). -/
theorem IsHarmonicRestrictedAnalytic.isHarmonicSchlichtZero {δ α : ℝ} (hδ : 1 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α 0 f) :
    IsHarmonicSchlichtZero f :=
  ⟨hf.isHarmonicSchlicht hδ, norm_eq_zero.mp hf.2.2.2.2.2.2⟩

end RestrictedAnalyticHarmonicClass

/-! ### 2. Non-degenerate intended-domain witnesses -/

section IntendedDomainWitnesses

/-- Affine harmonic mapping $z \mapsto z + \beta \bar{z}$ lies in
`IsHarmonicRestrictedAnalytic δ α β` for every `δ ∈ ℝ`, `α ∈ [0, 1)`, and `β ∈ [0, 1)`. -/
theorem isHarmonicRestrictedAnalytic_affine (δ : ℝ) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsHarmonicRestrictedAnalytic δ α β (fun z : ℂ ↦ z + conj ((β : ℂ) * z)) := by
  refine isHarmonicRestrictedAnalytic_of_add_conj hβ0 hβ1 (isKumarStarlike_id δ hα0 hα1)
    (differentiableOn_id.const_mul (β : ℂ)) (by simp) ?_ ?_ (fun _ _ ↦ rfl)
  · have hder : HasDerivAt (fun z : ℂ ↦ (β : ℂ) * z) (β : ℂ) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (β : ℂ)
    rw [hder.deriv, norm_real, Real.norm_of_nonneg hβ0]
  · intro z _
    have hder : HasDerivAt (fun w : ℂ ↦ (β : ℂ) * w) (β : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (β : ℂ)
    rw [hder.deriv, deriv_id z, norm_one, norm_real, Real.norm_of_nonneg hβ0]
    exact hβ1

/-- Quadratic-plus-conjugate witness $f(z) = h(z) + \beta \overline{h(z)}$ with
$h(z) = z + \frac{1 - \alpha}{2^\delta(2 - \alpha)} z^2$ (so $a_2 \neq 0$, saturating Kumar's
coefficient sum) lies in `IsHarmonicRestrictedAnalytic δ α β` for all `δ ≥ 0`, `α ∈ [0, 1)`,
and `β ∈ [0, 1)`. -/
noncomputable def quadWitnessAnalytic (δ α : ℝ) (z : ℂ) : ℂ :=
  z + (((1 - α) / ((2 : ℝ) ^ δ * (2 - α)) : ℝ) : ℂ) * z ^ 2

/-- Unfolding lemma for `quadWitnessAnalytic`. -/
lemma quadWitnessAnalytic_def (δ α : ℝ) :
    quadWitnessAnalytic δ α =
      fun z ↦ z + (((1 - α) / ((2 : ℝ) ^ δ * (2 - α)) : ℝ) : ℂ) * z ^ 2 := rfl

/-- Non-degenerate harmonic polynomial witness in $\mathcal{S}_H^\delta[\alpha, \beta]$ for all
`δ ≥ 0`, `α ∈ [0, 1)`, `β ∈ [0, 1)`. -/
theorem isHarmonicRestrictedAnalytic_quadWitness {δ α β : ℝ} (hδ : 0 ≤ δ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsHarmonicRestrictedAnalytic δ α β
      (fun z : ℂ ↦ quadWitnessAnalytic δ α z + conj ((β : ℂ) * quadWitnessAnalytic δ α z)) := by
  let c : ℝ := (1 - α) / ((2 : ℝ) ^ δ * (2 - α))
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
    have h3 : 0 < 2 - α := by linarith
    exact div_pos h1 (mul_pos h2 h3)
  have h2c_le : 2 * c ≤ 1 := by
    have h2δ : (1 : ℝ) ≤ (2 : ℝ) ^ δ := one_le_rpow one_le_two hδ
    have h3 : 0 < 2 - α := by linarith
    have hnum : 2 * (1 - α) ≤ 2 - α := by linarith
    have hden : 2 - α ≤ (2 : ℝ) ^ δ * (2 - α) := le_mul_of_one_le_left h3.le h2δ
    have hpos : 0 < (2 : ℝ) ^ δ * (2 - α) := mul_pos (by linarith) h3
    rw [show 2 * c = (2 * (1 - α)) / ((2 : ℝ) ^ δ * (2 - α)) by dsimp [c]; ring,
      div_le_one hpos]
    exact hnum.trans hden
  have hnorm : IsNormalizedAnalytic (quadWitnessAnalytic δ α) := by
    rw [← isNormalizedHolomorphicOn_ball_iff]
    have hdiff : DifferentiableOn ℂ (quadWitnessAnalytic δ α) (ball 0 1) :=
      differentiableOn_id.add ((differentiableOn_id.pow 2).const_mul (c : ℂ))
    have h0 : quadWitnessAnalytic δ α 0 = 0 := by simp [quadWitnessAnalytic]
    have hd0 : HasDerivAt (quadWitnessAnalytic δ α) 1 0 := by
      have hsq : HasDerivAt (fun z : ℂ ↦ (c : ℂ) * z ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (c : ℂ))
      simpa [quadWitnessAnalytic_def, c] using (hasDerivAt_id' (0 : ℂ)).fun_add hsq
    exact ⟨hdiff, h0, hd0.deriv⟩
  have htc : ∀ k : ℕ, taylorCoeffZero (quadWitnessAnalytic δ α) k =
      if k = 1 then 1 else if k = 2 then (c : ℂ) else 0 := by
    intro k
    let coeff : ℕ → ℂ := fun m ↦ if m = 1 then 1 else if m = 2 then (c : ℂ) else 0
    have hsum : ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ coeff m * z ^ m) (quadWitnessAnalytic δ α z) := fun z _ ↦ by
      have hfin : HasSum (fun m : ℕ ↦ coeff m * z ^ m)
          (∑ m ∈ ({1, 2} : Finset ℕ), coeff m * z ^ m) :=
        hasSum_sum_of_ne_finset_zero fun m hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [coeff, hm.1, hm.2]
      rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)] at hfin
      simpa [coeff, quadWitnessAnalytic, c] using hfin
    exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k
  let u : ℕ → ℝ := fun m ↦
    kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero (quadWitnessAnalytic δ α) (m + 2)‖
  have hu : ∀ m : ℕ, u m = if m = 0 then 1 else 0 := fun m ↦ by
    dsimp only [u]
    rw [htc (m + 2), ite_eq_right (by omega : m + 2 ≠ 1)]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_add, ↓reduceIte, kumarStarlikeWeight_apply, Nat.cast_ofNat, norm_real,
        Real.norm_of_nonneg hc_pos.le, c]
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
      have h2α : 0 < 2 - α := by linarith
      field_simp [h1α.ne', h2δ.ne', h2α.ne']
    · rw [ite_eq_right (by omega : m + 2 ≠ 2), ite_eq_right hm0, norm_zero, mul_zero]
  have hhas : HasSum u 1 := (hasSum_ite_eq 0 (1 : ℝ)).congr_fun hu
  have hkumar : IsKumarStarlike δ α (quadWitnessAnalytic δ α) :=
    ⟨hα0, hα1, hnorm, hhas.summable, hhas.tsum_eq.le⟩
  have hderiv_val : ∀ z : ℂ, deriv (quadWitnessAnalytic δ α) z = 1 + 2 * (c : ℂ) * z := fun z ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w ^ 2) ((c : ℂ) * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul (c : ℂ)
    have htot : HasDerivAt (quadWitnessAnalytic δ α) (1 + (c : ℂ) * (2 * z ^ 1)) z :=
      (hasDerivAt_id' z).fun_add hsq
    rw [htot.deriv]
    ring
  have hd_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv (quadWitnessAnalytic δ α) z ≠ 0 := fun z hz ↦ by
    rw [hderiv_val z]
    intro h0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have heq : -(2 * (c : ℂ) * z) = 1 := by linear_combination -h0
    have hnorm1 : ‖2 * (c : ℂ) * z‖ = 1 := by
      have := congrArg norm heq
      simpa using this
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
      Real.norm_of_nonneg hc_pos.le] at hnorm1
    nlinarith [norm_nonneg z]
  refine isHarmonicRestrictedAnalytic_of_add_conj hβ0 hβ1 hkumar
    (hnorm.differentiableOn.const_mul (β : ℂ)) (by simp [hnorm.map_zero]) ?_ ?_
    (fun _ _ ↦ rfl)
  · have hgd0 : deriv (fun w : ℂ ↦ (β : ℂ) * quadWitnessAnalytic δ α w) 0 =
        (β : ℂ) * deriv (quadWitnessAnalytic δ α) 0 := by
      have h1 := ((hnorm.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).const_mul (β : ℂ)
      exact h1.deriv
    rw [hgd0, hnorm.deriv_zero, mul_one, norm_real, Real.norm_of_nonneg hβ0]
  · intro z hz
    have hgdz : deriv (fun w : ℂ ↦ (β : ℂ) * quadWitnessAnalytic δ α w) z =
        (β : ℂ) * deriv (quadWitnessAnalytic δ α) z := by
      have h1 := ((hnorm.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul (β : ℂ)
      exact h1.deriv
    rw [hgdz, norm_mul, norm_real, Real.norm_of_nonneg hβ0]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hd_ne z hz)) hβ1

end IntendedDomainWitnesses

/-! ### 3. Harmonic Bloch mappings, Banach norm, and Colonna's formulas (Eq. (1.3)) -/

section HarmonicBlochNotations

/-- **Bloch mapping predicate (lines 120--124):** a planar mapping `f : ℂ → ℂ` on
`Metric.ball (0 : ℂ) 1` is a *harmonic Bloch mapping* if `f` is harmonic on `Metric.ball (0 : ℂ) 1`
and its hyperbolic difference quotients $|f(z) - f(\xi)| / \mathcal{Q}(z, \xi)$ ($z \neq \xi \in
\mathbb{D}$) are bounded above, equivalently `∃ B : ℝ, IsHyperbolicLipschitzWith f B`. -/
def IsHarmonicBlochMapping (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ ∃ B : ℝ, IsHyperbolicLipschitzWith f B

/-- Characterization of `IsHarmonicBlochMapping`. -/
@[simp, grind =]
lemma isHarmonicBlochMapping_iff {f : ℂ → ℂ} :
    IsHarmonicBlochMapping f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ ∃ B : ℝ, IsHyperbolicLipschitzWith f B := Iff.rfl

/-- By Colonna's theorem, `IsHarmonicBlochMapping f` holds iff `f` is harmonic on
`Metric.ball (0 : ℂ) 1` and `∃ B, IsHarmonicBlochBoundedBy f B`. -/
theorem isHarmonicBlochMapping_iff_exists_isHarmonicBlochBoundedBy {f : ℂ → ℂ} :
    IsHarmonicBlochMapping f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ ∃ B : ℝ, IsHarmonicBlochBoundedBy f B := by
  refine and_congr_right fun hf ↦ exists_congr fun B ↦ ?_
  have hc1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hf z hz).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  exact (isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith hc1).symm

/-- The harmonic Bloch norm $\|f\| = |f(0)| + \sup_{z \in \mathbb{D}} (1 - |z|^2)\Lambda_f(z)$
(line 138). -/
noncomputable def harmonicBlochNorm (f : ℂ → ℂ) : ℝ :=
  ‖f 0‖ + harmonicBlochSeminorm f

/-- Unfolding lemma for `harmonicBlochNorm`. -/
lemma harmonicBlochNorm_def (f : ℂ → ℂ) :
    harmonicBlochNorm f = ‖f 0‖ + harmonicBlochSeminorm f := rfl

/-- Pointwise evaluation of `harmonicBlochNorm`. -/
@[simp, grind =]
lemma harmonicBlochNorm_apply (f : ℂ → ℂ) :
    harmonicBlochNorm f = ‖f 0‖ + harmonicBlochSeminorm f := rfl

/-- **Colonna's Bloch-constant formula (Eq. (1.3), line 134):** for any harmonic mapping `f`
on `Metric.ball (0 : ℂ) 1` with canonical decomposition `f = h + conj g`, both
`hyperbolicLipschitzSeminorm f` and `harmonicBlochSeminorm f` equal
$\sup_{z \in \mathbb{D}} (1 - |z|^2)(|h'(z)| + |g'(z)|)$. -/
theorem harmonicBlochSeminorm_eq_sup_add_conj {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    hyperbolicLipschitzSeminorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) *
        (‖deriv (harmonicAnalyticPart f) z‖ + ‖deriv (harmonicCoanalyticPart f) z‖)) ''
          ball (0 : ℂ) 1) ∧
    harmonicBlochSeminorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) *
        (‖deriv (harmonicAnalyticPart f) z‖ + ‖deriv (harmonicCoanalyticPart f) z‖)) ''
          ball (0 : ℂ) 1) := by
  have hc1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hf z hz).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  obtain ⟨hh_an, hg_an, _, hdecomp⟩ := harmonicAnalyticPart_spec hf
  have himg : ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1) =
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) *
        (‖deriv (harmonicAnalyticPart f) z‖ + ‖deriv (harmonicCoanalyticPart f) z‖)) ''
          ball (0 : ℂ) 1) := by
    refine image_congr fun z hz ↦ ?_
    congr 1
    have hev : f =ᶠ[𝓝 z] fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdecomp w hw
    rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      ← maxDirectionalStretch_apply,
      maxDirectionalStretch_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt]
  have hB : harmonicBlochSeminorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) *
        (‖deriv (harmonicAnalyticPart f) z‖ + ‖deriv (harmonicCoanalyticPart f) z‖)) ''
          ball (0 : ℂ) 1) := by
    rw [harmonicBlochSeminorm_def, himg]
  exact ⟨(harmonicBlochSeminorm_eq_hyperbolicLipschitzSeminorm hc1).symm.trans hB, hB⟩

/-- **Colonna's dilatation Bloch-constant formula (Eq. (1.3), line 135):** for any
sense-preserving harmonic mapping `f ∈ IsSensePreservingHarmonic`, the Bloch constant equals
$\sup_{z \in \mathbb{D}} (1 - |z|^2)|h'(z)|(1 + |w(z)|)$. -/
theorem harmonicBlochSeminorm_eq_sup_dilatation {f : ℂ → ℂ}
    (hf : IsSensePreservingHarmonic f) :
    harmonicBlochSeminorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv (harmonicAnalyticPart f) z‖ *
        (1 + ‖secondDilatation f z‖)) '' ball (0 : ℂ) 1) := by
  rw [(harmonicBlochSeminorm_eq_sup_add_conj hf.1).2]
  obtain ⟨_, _, _, hg_eq⟩ := hf.secondDilatation_spec
  congr 1
  refine image_congr fun z hz ↦ ?_
  rw [hg_eq z hz, norm_mul]
  ring

end HarmonicBlochNotations

end Papers.arxiv_1809_05251
