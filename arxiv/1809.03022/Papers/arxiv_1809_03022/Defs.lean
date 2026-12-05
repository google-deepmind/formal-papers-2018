module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Motamedinezhad and R. Kargar, "Some new inequalities for univalent functions",
arXiv:1809.03022 (submitted 2018-09-09; updated 2018-12-19), https://arxiv.org/abs/1809.03022.
Original paper copyright (c) 2018 M. M. Motamedinezhad and R. Kargar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Convexity

/-!
# Subclasses of Univalent and Analytic Functions

This module defines the four subclasses of normalized analytic functions on the open unit disc
`Metric.ball (0 : ℂ) 1` introduced in Section 1 of Motamedinezhad and Kargar (*Some new
inequalities for univalent functions*, `arXiv:1809.03022`):

- `Papers.arxiv_1809_03022.IsUralegaddiStarlike` ($\mathcal{M}(\delta)$): normalized analytic
  functions whose normalized logarithmic derivative has real part strictly less than `δ` on
  `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_1809_03022.IsUralegaddiConvex` ($\mathcal{N}(\delta)$): normalized analytic
  functions `f` for which `z ↦ z * deriv f z` belongs to `IsUralegaddiStarlike δ`.
- `Papers.arxiv_1809_03022.IsChichra` ($\mathcal{F}_\gamma$): Chichra's class of normalized
  analytic functions satisfying `0 < (f'(z) + γ z f''(z)).re` on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_1809_03022.IsGaoZhou` ($R(\beta, \gamma)$): the Gao–Zhou class of normalized
  analytic functions satisfying `β < (f'(z) + γ z f''(z)).re` on `Metric.ball (0 : ℂ) 1`.

## Main declarations

- Uralegaddi–Ganigi–Sarangi starlike class $\mathcal{M}(\delta)$:
  `Papers.arxiv_1809_03022.IsUralegaddiStarlike`,
  `Papers.arxiv_1809_03022.isUralegaddiStarlike_def`,
  `Papers.arxiv_1809_03022.isUralegaddiStarlike_iff`,
  `Papers.arxiv_1809_03022.isUralegaddiStarlike_iff_re_mul_deriv_div_lt`,
  `Papers.arxiv_1809_03022.isUralegaddiStarlike_id`,
  `Papers.arxiv_1809_03022.isUralegaddiStarlike_add_sq`,
  `Papers.arxiv_1809_03022.not_isUralegaddiStarlike_const`,
  `Papers.arxiv_1809_03022.exists_isUralegaddiStarlike`,
  `Papers.arxiv_1809_03022.exists_not_isUralegaddiStarlike`.
- Alexander-dual Uralegaddi–Ganigi–Sarangi class $\mathcal{N}(\delta)$:
  `Papers.arxiv_1809_03022.IsUralegaddiConvex`,
  `Papers.arxiv_1809_03022.isUralegaddiConvex_def`,
  `Papers.arxiv_1809_03022.isUralegaddiConvex_iff`,
  `Papers.arxiv_1809_03022.isUralegaddiConvex_iff_re_one_add_mul_deriv_div_lt`,
  `Papers.arxiv_1809_03022.isUralegaddiConvex_iff_punctured`,
  `Papers.arxiv_1809_03022.isUralegaddiConvex_id`,
  `Papers.arxiv_1809_03022.isUralegaddiConvex_add_half_sq`,
  `Papers.arxiv_1809_03022.not_isUralegaddiConvex_const`,
  `Papers.arxiv_1809_03022.exists_isUralegaddiConvex`,
  `Papers.arxiv_1809_03022.exists_not_isUralegaddiConvex`.
- Chichra's class $\mathcal{F}_\gamma$: `Papers.arxiv_1809_03022.IsChichra`,
  `Papers.arxiv_1809_03022.isChichra_def`, `Papers.arxiv_1809_03022.isChichra_iff`,
  `Papers.arxiv_1809_03022.isChichra_id`, `Papers.arxiv_1809_03022.not_isChichra_const`.
- Gao–Zhou class $R(\beta, \gamma)$: `Papers.arxiv_1809_03022.IsGaoZhou`,
  `Papers.arxiv_1809_03022.isGaoZhou_def`, `Papers.arxiv_1809_03022.isGaoZhou_iff`,
  `Papers.arxiv_1809_03022.isGaoZhou_zero_iff_isChichra`, `Papers.arxiv_1809_03022.isGaoZhou_id`,
  `Papers.arxiv_1809_03022.not_isGaoZhou_const`.

## Source correspondence

In `main.tex` (`arXiv:1809.03022`, Section 1, lines 43–82):

- Background classes $\mathcal{A}$, $\mathcal{S}$, $\mathcal{S}^*(\mu)$, $\mathcal{K}(\mu)$,
  $\mathcal{K}$, $\mathcal{CK}$, and Noshiro–Warschawski class (lines 44–68): already provided in
  `PaperLib.Analysis.UnivalentFunctions` (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`,
  `Complex.IsStarlikeOfOrder`, `Complex.IsConvexOfOrder`, `Complex.IsConvexAnalytic`,
  `Complex.IsCloseToConvex`, `Complex.IsNoshiroWarschawski`).
- $\mathcal{M}(\delta)$ (lines 52–56): `Papers.arxiv_1809_03022.IsUralegaddiStarlike` and its API.
- $\mathcal{N}(\delta)$ (line 57): `Papers.arxiv_1809_03022.IsUralegaddiConvex` and its API.
- $\mathcal{F}_\gamma$ (lines 70–73): `Papers.arxiv_1809_03022.IsChichra` and its API.
- $R(\beta, \gamma)$ (lines 75–77): `Papers.arxiv_1809_03022.IsGaoZhou` and its API.

## Formalization notes

In Section 1 of `main.tex` (line 57), the remark that $\mathcal{M}(3/2)$ is a subclass of
univalent functions does not hold literally: the extremal polynomial $z \mapsto z + z^2$ belongs
to $\mathcal{M}(3/2)$ (established in `Papers.arxiv_1809_03022.isUralegaddiStarlike_add_sq`), yet
fails injectivity on `Metric.ball (0 : ℂ) 1` since its values at $-2/5$ and $-3/5$ coincide (and
its derivative vanishes at $-1/2$). No discrepancy affects the defining conditions of
$\mathcal{M}(\delta)$, $\mathcal{N}(\delta)$, $\mathcal{F}_\gamma$, or $R(\beta, \gamma)$.
-/

public section

open Complex Metric Set

namespace Papers.arxiv_1809_03022

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma dslope_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma logDerivNormalized_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_eqOn_of_eqOn_ball heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

/-! ### Uralegaddi–Ganigi–Sarangi starlike class $\mathcal{M}(\delta)$ -/

section UralegaddiStarlike

/-- The Uralegaddi–Ganigi–Sarangi starlike class $\mathcal{M}(\delta)$ on `Metric.ball (0 : ℂ) 1`:
normalized analytic functions `f` with `dslope f 0 z ≠ 0` and `(logDerivNormalized f z).re < δ`
throughout `Metric.ball (0 : ℂ) 1`. -/
def IsUralegaddiStarlike (δ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < δ

/-- Definitional characterization of `IsUralegaddiStarlike`. -/
theorem isUralegaddiStarlike_def {δ : ℝ} {f : ℂ → ℂ} :
    IsUralegaddiStarlike δ f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < δ :=
  Iff.rfl

/-- Definitional characterization of `IsUralegaddiStarlike`. -/
@[simp, grind =]
theorem isUralegaddiStarlike_iff {δ : ℝ} {f : ℂ → ℂ} :
    IsUralegaddiStarlike δ f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < δ :=
  Iff.rfl

/-- Every function in `IsUralegaddiStarlike δ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsUralegaddiStarlike.isNormalizedAnalytic {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiStarlike δ f) : IsNormalizedAnalytic f := hf.1

/-- For `f ∈ IsUralegaddiStarlike δ`, `dslope f 0` is nowhere zero on `Metric.ball 0 1`. -/
theorem IsUralegaddiStarlike.dslope_ne_zero {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiStarlike δ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Every function in `IsUralegaddiStarlike δ` satisfies
`(logDerivNormalized f z).re < δ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUralegaddiStarlike.re_logDerivNormalized_lt {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiStarlike δ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivNormalized f z).re < δ := hf.2.2 z hz

/-- Any `f ∈ IsUralegaddiStarlike δ` forces `1 < δ` via evaluation at `0`. -/
theorem IsUralegaddiStarlike.one_lt {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiStarlike δ f) : 1 < δ := by
  simpa [logDerivNormalized_zero] using hf.re_logDerivNormalized_lt (mem_ball_self one_pos)

/-- Membership in `IsUralegaddiStarlike δ` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUralegaddiStarlike.congr {δ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUralegaddiStarlike δ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUralegaddiStarlike δ f₂ :=
  ⟨hf.isNormalizedAnalytic.congr heq,
    fun _ hz ↦ dslope_eqOn_of_eqOn_ball heq hz ▸ hf.dslope_ne_zero hz,
    fun _ hz ↦ logDerivNormalized_eqOn_of_eqOn_ball heq hz ▸ hf.re_logDerivNormalized_lt hz⟩

/-- Punctured-disc characterization of `IsUralegaddiStarlike δ` under `1 < δ`: `f` belongs
to `IsUralegaddiStarlike δ` if and only if `f ∈ Complex.IsNormalizedAnalytic` and
`(z * deriv f z / f z).re < δ` whenever `z ∈ Metric.ball 0 1`, `z ≠ 0`, and `f z ≠ 0`. -/
theorem isUralegaddiStarlike_iff_re_mul_deriv_div_lt {δ : ℝ} (hδ : 1 < δ) {f : ℂ → ℂ} :
    IsUralegaddiStarlike δ f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → (z * deriv f z / f z).re < δ := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun z hz hz0 hfz ↦ ?_⟩, fun ⟨hfA, hlt⟩ ↦ ?_⟩
  · have hd := hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [← logDerivNormalized_eq_mul_deriv_div hd hf.isNormalizedAnalytic.map_zero hz0 hfz]
    exact hf.re_logDerivNormalized_lt hz
  · exact isUralegaddiStarlike_iff.mpr
      ⟨hfA, hfA.dslope_ne_zero_of_re_mul_deriv_div_lt hlt,
        hfA.re_logDerivNormalized_lt_of_re_mul_deriv_div_lt hδ hlt⟩

/-- Positive witness: for every `1 < δ`, the identity map belongs to
`IsUralegaddiStarlike δ`. -/
theorem isUralegaddiStarlike_id {δ : ℝ} (hδ : 1 < δ) : IsUralegaddiStarlike δ id :=
  (isUralegaddiStarlike_iff_re_mul_deriv_div_lt hδ).mpr
    ⟨isNormalizedAnalytic_id, fun z _ hz0 _ ↦ by
      rw [deriv_id, id_eq, mul_one, div_self hz0, one_re]
      exact hδ⟩

/-- Extremal witness: `z ↦ z + z ^ 2` belongs to `IsUralegaddiStarlike (3 / 2)`. -/
theorem isUralegaddiStarlike_add_sq : IsUralegaddiStarlike (3 / 2) (fun z : ℂ ↦ z + z ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z + z ^ 2
  have hf_at : ∀ z : ℂ, HasDerivAt f (1 + 2 * z) z := fun z ↦ by
    simpa [f] using (hasDerivAt_id' z).fun_add (hasDerivAt_pow 2 z)
  have hfA : IsNormalizedAnalytic f := by
    rw [isNormalizedAnalytic_iff]
    exact ⟨(differentiable_id.add (differentiable_id.pow 2)).differentiableOn, by simp [f],
      by simpa using (hf_at 0).deriv⟩
  refine (isUralegaddiStarlike_iff_re_mul_deriv_div_lt (by norm_num)).mpr
    ⟨hfA, fun z hz hz0 hfz ↦ ?_⟩
  have h1z : 1 + z ≠ 0 := fun h0 ↦ hfz (by linear_combination z * h0)
  have hdiv : z * deriv f z / f z = 2 - (1 + z)⁻¹ := by
    rw [(hf_at z).deriv]
    dsimp [f]
    field_simp [hz0, h1z]
    ring
  have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
  have hhalf := one_half_lt_re_inv_one_sub hneg
  rw [sub_neg_eq_add] at hhalf
  rw [hdiv, sub_re, re_ofNat]
  linarith

/-- Negative witness: no constant function belongs to `IsUralegaddiStarlike δ`. -/
theorem not_isUralegaddiStarlike_const (δ : ℝ) (c : ℂ) :
    ¬ IsUralegaddiStarlike δ (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `IsUralegaddiStarlike`. -/
theorem exists_isUralegaddiStarlike : ∃ (δ : ℝ) (f : ℂ → ℂ), IsUralegaddiStarlike δ f :=
  ⟨3 / 2, fun z ↦ z + z ^ 2, isUralegaddiStarlike_add_sq⟩

/-- Negative non-tautology witness for `IsUralegaddiStarlike`. -/
theorem exists_not_isUralegaddiStarlike : ∃ (δ : ℝ) (f : ℂ → ℂ), ¬ IsUralegaddiStarlike δ f :=
  ⟨2, fun _ ↦ 0, not_isUralegaddiStarlike_const 2 0⟩

end UralegaddiStarlike

/-! ### Uralegaddi–Ganigi–Sarangi convex class $\mathcal{N}(\delta)$ -/

section UralegaddiConvex

/-- The Alexander-dual Uralegaddi–Ganigi–Sarangi class $\mathcal{N}(\delta)$ on
`Metric.ball (0 : ℂ) 1`: functions `f ∈ Complex.IsNormalizedAnalytic` such that
`z ↦ z * deriv f z` belongs to `IsUralegaddiStarlike δ`. -/
def IsUralegaddiConvex (δ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ IsUralegaddiStarlike δ (fun z ↦ z * deriv f z)

/-- Definitional characterization of `IsUralegaddiConvex`. -/
theorem isUralegaddiConvex_def {δ : ℝ} {f : ℂ → ℂ} :
    IsUralegaddiConvex δ f ↔
      IsNormalizedAnalytic f ∧ IsUralegaddiStarlike δ (fun z ↦ z * deriv f z) :=
  Iff.rfl

/-- Definitional characterization of `IsUralegaddiConvex`. -/
@[simp, grind =]
theorem isUralegaddiConvex_iff {δ : ℝ} {f : ℂ → ℂ} :
    IsUralegaddiConvex δ f ↔
      IsNormalizedAnalytic f ∧ IsUralegaddiStarlike δ (fun z ↦ z * deriv f z) :=
  Iff.rfl

/-- Every function in `IsUralegaddiConvex δ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsUralegaddiConvex.isNormalizedAnalytic {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiConvex δ f) : IsNormalizedAnalytic f := hf.1

/-- For `f ∈ IsUralegaddiConvex δ`, `z ↦ z * deriv f z` belongs to
`IsUralegaddiStarlike δ`. -/
theorem IsUralegaddiConvex.isUralegaddiStarlike_mul_deriv {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiConvex δ f) : IsUralegaddiStarlike δ (fun z ↦ z * deriv f z) := hf.2

/-- Any `f ∈ IsUralegaddiConvex δ` forces `1 < δ` via evaluation at `0`. -/
theorem IsUralegaddiConvex.one_lt {δ : ℝ} {f : ℂ → ℂ} (hf : IsUralegaddiConvex δ f) : 1 < δ :=
  hf.isUralegaddiStarlike_mul_deriv.one_lt

private lemma logDerivNormalized_mul_deriv_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ z * deriv f z) ∧
      (∀ z : ℂ, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (fun w ↦ w * deriv f w) z = 1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    have hd0 := (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hd0
  have hg_norm : IsNormalizedAnalytic g := by
    rw [isNormalizedAnalytic_iff]
    exact ⟨differentiableOn_id.mul hf1, by simp [g], hg_at0.deriv.trans hf.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_at0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized g z = 1 + z * deriv (deriv f) z / deriv f z := fun z _ ↦ by
    rw [logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope]
  exact ⟨hg_norm, hdslope, hlog⟩

/-- Every function in `IsUralegaddiConvex δ` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUralegaddiConvex.deriv_ne_zero {δ : ℝ} {f : ℂ → ℂ} (hf : IsUralegaddiConvex δ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := by
  obtain ⟨_, hdslope, _⟩ := logDerivNormalized_mul_deriv_eq hf.isNormalizedAnalytic
  rw [← hdslope z]
  exact hf.isUralegaddiStarlike_mul_deriv.dslope_ne_zero hz

/-- Every function in `IsUralegaddiConvex δ` satisfies
`(1 + z * deriv (deriv f) z / deriv f z).re < δ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUralegaddiConvex.re_one_add_mul_deriv_div_lt {δ : ℝ} {f : ℂ → ℂ}
    (hf : IsUralegaddiConvex δ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * deriv (deriv f) z / deriv f z).re < δ := by
  obtain ⟨_, _, hlog⟩ := logDerivNormalized_mul_deriv_eq hf.isNormalizedAnalytic
  rw [← hlog z hz]
  exact hf.isUralegaddiStarlike_mul_deriv.re_logDerivNormalized_lt hz

/-- Membership in `IsUralegaddiConvex δ` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUralegaddiConvex.congr {δ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUralegaddiConvex δ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUralegaddiConvex δ f₂ := by
  have hd := deriv_eqOn_of_eqOn_ball heq
  exact ⟨hf.isNormalizedAnalytic.congr heq,
    hf.isUralegaddiStarlike_mul_deriv.congr fun z hz ↦ by dsimp only; rw [hd hz]⟩

/-- Explicit derivative characterization of `IsUralegaddiConvex δ`. -/
theorem isUralegaddiConvex_iff_re_one_add_mul_deriv_div_lt {δ : ℝ} {f : ℂ → ℂ} :
    IsUralegaddiConvex δ f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < δ := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.deriv_ne_zero hz,
    fun _ hz ↦ hf.re_one_add_mul_deriv_div_lt hz⟩, fun ⟨hfA, hne, hlt⟩ ↦ ?_⟩
  obtain ⟨hgA, hdslope, hlog⟩ := logDerivNormalized_mul_deriv_eq hfA
  refine isUralegaddiConvex_iff.mpr ⟨hfA, isUralegaddiStarlike_iff.mpr ⟨hgA, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩⟩
  · rw [hdslope z]; exact hne z hz
  · rw [hlog z hz]; exact hlt z hz

/-- Punctured derivative characterization of `IsUralegaddiConvex δ` under `1 < δ`,
automatically excluding zeros of `deriv f` on `Metric.ball (0 : ℂ) 1`. -/
theorem isUralegaddiConvex_iff_punctured {δ : ℝ} (hδ : 1 < δ) {f : ℂ → ℂ} :
    IsUralegaddiConvex δ f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
          (1 + z * deriv (deriv f) z / deriv f z).re < δ := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun _ hz _ ↦ hf.re_one_add_mul_deriv_div_lt hz⟩,
    fun ⟨hfA, hlt⟩ ↦ ?_⟩
  obtain ⟨hgA, _, _⟩ := logDerivNormalized_mul_deriv_eq hfA
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hfA.differentiableOn.deriv isOpen_ball
  refine isUralegaddiConvex_iff.mpr ⟨hfA,
    (isUralegaddiStarlike_iff_re_mul_deriv_div_lt hδ).mpr ⟨hgA, fun z hz hz0 hgz ↦ ?_⟩⟩
  have hfd : deriv f z ≠ 0 := right_ne_zero_of_mul hgz
  have hdg : HasDerivAt (fun w ↦ w * deriv f w) (deriv f z + z * deriv (deriv f) z) z := by
    have hd := (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simpa using (hasDerivAt_id' z).fun_mul hd
  have hquot : z * deriv (fun w ↦ w * deriv f w) z / (z * deriv f z) =
      1 + z * deriv (deriv f) z / deriv f z := by
    rw [hdg.deriv]
    field_simp [hz0, hfd]
  rw [hquot]
  exact hlt z hz hfd

/-- Positive witness: for every `1 < δ`, the identity map belongs to
`IsUralegaddiConvex δ`. -/
theorem isUralegaddiConvex_id {δ : ℝ} (hδ : 1 < δ) : IsUralegaddiConvex δ id :=
  isUralegaddiConvex_iff.mpr ⟨isNormalizedAnalytic_id,
    (isUralegaddiStarlike_id hδ).congr fun _ _ ↦ by simp⟩

/-- Extremal witness: `z ↦ z + z ^ 2 / 2` belongs to `IsUralegaddiConvex (3 / 2)`. -/
theorem isUralegaddiConvex_add_half_sq :
    IsUralegaddiConvex (3 / 2) (fun z : ℂ ↦ z + z ^ 2 / 2) := by
  let f : ℂ → ℂ := fun z ↦ z + z ^ 2 / 2
  have hf_at : ∀ z : ℂ, HasDerivAt f (1 + z) z := fun z ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
      simpa using ((hasDerivAt_pow 2 z).div_const (2 : ℂ)).congr_deriv (by ring)
    simpa [f] using (hasDerivAt_id' z).fun_add hsq
  have hfA : IsNormalizedAnalytic f := by
    rw [isNormalizedAnalytic_iff]
    exact ⟨(differentiable_id.add ((differentiable_id.pow 2).div_const 2)).differentiableOn,
      by simp [f], by simpa using (hf_at 0).deriv⟩
  refine isUralegaddiConvex_iff.mpr ⟨hfA, isUralegaddiStarlike_add_sq.congr fun z _ ↦ ?_⟩
  rw [(hf_at z).deriv]
  ring

/-- Negative witness: no constant function belongs to `IsUralegaddiConvex δ`. -/
theorem not_isUralegaddiConvex_const (δ : ℝ) (c : ℂ) :
    ¬ IsUralegaddiConvex δ (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `IsUralegaddiConvex`. -/
theorem exists_isUralegaddiConvex : ∃ (δ : ℝ) (f : ℂ → ℂ), IsUralegaddiConvex δ f :=
  ⟨3 / 2, fun z ↦ z + z ^ 2 / 2, isUralegaddiConvex_add_half_sq⟩

/-- Negative non-tautology witness for `IsUralegaddiConvex`. -/
theorem exists_not_isUralegaddiConvex : ∃ (δ : ℝ) (f : ℂ → ℂ), ¬ IsUralegaddiConvex δ f :=
  ⟨2, fun _ ↦ 0, not_isUralegaddiConvex_const 2 0⟩

end UralegaddiConvex

/-! ### Chichra's class $\mathcal{F}_\gamma$ -/

section Chichra

/-- Chichra's class $\mathcal{F}_\gamma$ on `Metric.ball (0 : ℂ) 1`: functions
`f ∈ Complex.IsNormalizedAnalytic` satisfying `0 < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsChichra (γ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re

/-- Definitional characterization of `IsChichra`. -/
theorem isChichra_def {γ : ℝ} {f : ℂ → ℂ} :
    IsChichra γ f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re :=
  Iff.rfl

/-- Definitional characterization of `IsChichra`. -/
@[simp, grind =]
theorem isChichra_iff {γ : ℝ} {f : ℂ → ℂ} :
    IsChichra γ f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re :=
  Iff.rfl

/-- Every function in `IsChichra γ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsChichra.isNormalizedAnalytic {γ : ℝ} {f : ℂ → ℂ} (hf : IsChichra γ f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `IsChichra γ` satisfies
`0 < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsChichra.re_deriv_add_mul_pos {γ : ℝ} {f : ℂ → ℂ} (hf : IsChichra γ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re := hf.2 z hz

/-- Membership in `IsChichra γ` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsChichra.congr {γ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsChichra γ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsChichra γ f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by
    rw [← hd1 hz, ← hd2 hz]
    exact hf.re_deriv_add_mul_pos hz⟩

/-- Positive witness: the identity map belongs to `IsChichra γ` for every `γ : ℝ`. -/
theorem isChichra_id (γ : ℝ) : IsChichra γ id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd, deriv_const]; simp⟩

/-- Negative witness: no constant function belongs to `IsChichra γ`. -/
theorem not_isChichra_const (γ : ℝ) (c : ℂ) : ¬ IsChichra γ (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

end Chichra

/-! ### Gao–Zhou class $R(\beta, \gamma)$ -/

section GaoZhou

/-- The Gao–Zhou class $R(\beta, \gamma)$ on `Metric.ball (0 : ℂ) 1`: functions
`f ∈ Complex.IsNormalizedAnalytic` satisfying `β < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsGaoZhou (β γ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re

/-- Definitional characterization of `IsGaoZhou`. -/
theorem isGaoZhou_def {β γ : ℝ} {f : ℂ → ℂ} :
    IsGaoZhou β γ f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re :=
  Iff.rfl

/-- Definitional characterization of `IsGaoZhou`. -/
@[simp, grind =]
theorem isGaoZhou_iff {β γ : ℝ} {f : ℂ → ℂ} :
    IsGaoZhou β γ f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re :=
  Iff.rfl

/-- Every function in `IsGaoZhou β γ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsGaoZhou.isNormalizedAnalytic {β γ : ℝ} {f : ℂ → ℂ} (hf : IsGaoZhou β γ f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `IsGaoZhou β γ` satisfies
`β < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsGaoZhou.re_deriv_add_mul_gt {β γ : ℝ} {f : ℂ → ℂ} (hf : IsGaoZhou β γ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    β < (deriv f z + (γ : ℂ) * z * deriv (deriv f) z).re := hf.2 z hz

/-- Any `f ∈ IsGaoZhou β γ` forces `β < 1` via evaluation at `0`. -/
theorem IsGaoZhou.lt_one {β γ : ℝ} {f : ℂ → ℂ} (hf : IsGaoZhou β γ f) : β < 1 := by
  simpa [hf.isNormalizedAnalytic.deriv_zero] using hf.re_deriv_add_mul_gt (mem_ball_self one_pos)

/-- Membership in `IsGaoZhou β γ` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsGaoZhou.congr {β γ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsGaoZhou β γ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsGaoZhou β γ f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by
    rw [← hd1 hz, ← hd2 hz]
    exact hf.re_deriv_add_mul_gt hz⟩

/-- The case `β = 0` of `IsGaoZhou` coincides with `IsChichra`. -/
theorem isGaoZhou_zero_iff_isChichra {γ : ℝ} {f : ℂ → ℂ} :
    IsGaoZhou 0 γ f ↔ IsChichra γ f := by
  rw [isGaoZhou_iff, isChichra_iff]

/-- Positive witness: for every `β < 1` and `γ : ℝ`, the identity map belongs to
`IsGaoZhou β γ`. -/
theorem isGaoZhou_id {β : ℝ} (γ : ℝ) (hβ : β < 1) : IsGaoZhou β γ id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd, deriv_const]; simpa using hβ⟩

/-- Negative witness: no constant function belongs to `IsGaoZhou β γ`. -/
theorem not_isGaoZhou_const (β γ : ℝ) (c : ℂ) : ¬ IsGaoZhou β γ (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

end GaoZhou

end Papers.arxiv_1809_03022
