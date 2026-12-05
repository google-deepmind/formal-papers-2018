module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.ENNReal
public import TauCeti.Analysis.GradientFlow.Slope

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Metric Slope and First-Order Critical Points for Nonsmooth Functions

This module formalizes the strong metric slope and first-order criticality notion from Section 4.3
of Tovey et al. (`arXiv:1804.09991v2`), built directly on the canonical carrier
`TauCeti.descendingSlope`:

1. **Metric slope and criticality (`metricSlope`, `IsCriticalPoint`, `IsCoordCriticalPoint`)**:
   for a real-valued function `F : X → ℝ` on a normed real vector space `X`,
   `metricSlope F x = TauCeti.descendingSlope (fun y ↦ (F y : EReal)) x`, which equals
   `limsup_{dx → 0, dx ≠ 0} max(0, F x - F (x + dx)) / ‖dx‖` in `ℝ≥0∞`, and
   `IsCriticalPoint F x` holds iff `metricSlope F x = 0` (Definition 4.4).
2. **Smooth and convex characterizations**:
   - If `F` has Fréchet derivative `f'` at `x`, then `metricSlope F x = ENNReal.ofReal ‖f'‖`, so
     `IsCriticalPoint F x ↔ f' = 0` (`HasFDerivAt.metricSlope_eq`,
     `HasFDerivAt.isCriticalPoint_iff`), delegated to `HasFDerivAt.descendingSlope_eq`.
   - If `F` is globally convex, then `IsCriticalPoint F x ↔ ∀ y, F x ≤ F y`
     (`ConvexOn.isCriticalPoint_iff_forall_le`).
3. **Nonsmooth counterexamples and sharpness curves**:
   - `F(x) = -‖x‖` on any nontrivial normed space has `metricSlope F 0 = 1`, hence `0` is not a
     critical point (`metricSlope_neg_norm_zero`, `not_isCriticalPoint_neg_norm_zero`, Example 4.5).
   - On `ℝ`, the one-sided power family `powerCuspFun c ε x = if 0 < x then c * x ^ (1 + ε) else 0`
     (Figure 7) has `0` as a critical point whenever `c ≥ 0` or (`c < 0` and `ε > 0`, despite `0`
     failing to be a local minimum), whereas for `c < 0` and `ε ≤ 0` the slope at `0` equals
     `ENNReal.ofReal (-c)` when `ε = 0` and `⊤` when `ε < 0`.

## Main declarations

* `Papers.arxiv_1804_09991.metricSlope`,
  `Papers.arxiv_1804_09991.metricSlope_eq_descendingSlope`,
  `Papers.arxiv_1804_09991.metricSlope_def`,
  `Papers.arxiv_1804_09991.IsCriticalPoint`,
  `Papers.arxiv_1804_09991.IsCoordCriticalPoint`
* `Papers.arxiv_1804_09991.HasFDerivAt.metricSlope_eq`,
  `Papers.arxiv_1804_09991.HasFDerivAt.isCriticalPoint_iff`
* `Papers.arxiv_1804_09991.ConvexOn.isCriticalPoint_iff_forall_le`
* `Papers.arxiv_1804_09991.metricSlope_neg_norm_zero`,
  `Papers.arxiv_1804_09991.not_isCriticalPoint_neg_norm_zero`
* `Papers.arxiv_1804_09991.powerCuspFun`,
  `Papers.arxiv_1804_09991.isCriticalPoint_powerCuspFun_of_nonneg`,
  `Papers.arxiv_1804_09991.isCriticalPoint_powerCuspFun_of_neg_of_pos`,
  `Papers.arxiv_1804_09991.metricSlope_powerCuspFun_zero_exp`,
  `Papers.arxiv_1804_09991.metricSlope_powerCuspFun_neg_exp`,
  `Papers.arxiv_1804_09991.not_isCriticalPoint_powerCuspFun_of_neg_of_nonpos`

## Source correspondence

* `master.tex` (`arXiv:1804.09991v2`, Section 4.3):
  * Definition 4.4 (lines 360–365): `metricSlope`, `IsCriticalPoint`.
  * Smooth and convex characterizations (lines 366–374): `HasFDerivAt.metricSlope_eq`,
    `HasFDerivAt.isCriticalPoint_iff`, `ConvexOn.isCriticalPoint_iff_forall_le`.
  * Example 4.5 (lines 378–383): `metricSlope_neg_norm_zero`,
    `not_isCriticalPoint_neg_norm_zero`.
  * Figure 7 (lines 385–405): `powerCuspFun` and its slope lemmas.

-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter Metric Set Topology
open scoped ENNReal NNReal Topology

section MetricSlopeDefs

variable {X : Type*} [NormedAddCommGroup X]

/-- **Definition 4.4**: the strong metric slope `|∂F(x)|` of `F : X → ℝ`
at `x : X` in `ℝ≥0∞`, defined via the canonical carrier `TauCeti.descendingSlope`. It coincides
with `limsup_{dx → 0, dx ≠ 0} max(0, F x - F (x + dx)) / ‖dx‖` (`metricSlope_def`). -/
noncomputable def metricSlope (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  TauCeti.descendingSlope (fun y ↦ (F y : EReal)) x

/-- Definitional identification of `metricSlope` with `TauCeti.descendingSlope`. -/
theorem metricSlope_eq_descendingSlope (F : X → ℝ) (x : X) :
    metricSlope F x = TauCeti.descendingSlope (fun y ↦ (F y : EReal)) x :=
  rfl

/-- Characterization of `metricSlope` as the paper's displacement `limsup`
`limsup_{dx → 0, dx ≠ 0} max(0, F x - F (x + dx)) / ‖dx‖` (Definition 4.4). -/
theorem metricSlope_def (F : X → ℝ) (x : X) :
    metricSlope F x =
      Filter.limsup (fun dx : X ↦ ENNReal.ofReal (max 0 (F x - F (x + dx)) / ‖dx‖))
        (𝓝[≠] (0 : X)) := by
  have hcomp :
      TauCeti.descendingSlope (fun dx : X ↦ (F (x + dx) : EReal)) 0 =
        TauCeti.descendingSlope (fun y : X ↦ (F y : EReal)) x := by
    have hrange : range (fun dx : X ↦ x + dx) ∈ 𝓝 (x + 0) := by
      have : range (fun dx : X ↦ x + dx) = univ :=
        eq_univ_of_forall fun y ↦ ⟨y - x, add_sub_cancel x y⟩
      simp [this]
    simpa [Function.comp_def, add_zero] using
      (isometry_add_left x).descendingSlope_comp (fun y : X ↦ (F y : EReal)) 0 hrange
  rw [metricSlope_eq_descendingSlope, ← hcomp, TauCeti.descendingSlope_coe]
  refine Filter.limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with dx hdx
  have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.2 hdx
  have hed : edist (0 : X) dx = ENNReal.ofReal ‖dx‖ := by
    rw [eDist_eq_eNorm_sub, zero_sub, eNorm_neg, ofReal_norm]
  have hmax : ENNReal.ofReal (F x - F (x + dx)) = ENNReal.ofReal (max 0 (F x - F (x + dx))) := by
    by_cases hle : F x - F (x + dx) ≤ 0
    · rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
    · rw [max_eq_right (le_of_not_ge hle)]
  rw [add_zero, hed, hmax, ENNReal.ofReal_div_of_pos hdx_pos]

/-- **Definition 4.4**: a point `x : X` is a first-order critical point
of `F : X → ℝ` iff its metric slope at `x` vanishes (`|∂F(x)| = 0`). -/
def IsCriticalPoint (F : X → ℝ) (x : X) : Prop :=
  metricSlope F x = 0

/-- Definitional formula for `IsCriticalPoint`. -/
theorem isCriticalPoint_def (F : X → ℝ) (x : X) :
    IsCriticalPoint F x ↔ metricSlope F x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCriticalPoint_iff {F : X → ℝ} {x : X} :
    IsCriticalPoint F x ↔ metricSlope F x = 0 :=
  Iff.rfl

/-- Coordinate-wise first-order criticality for a bivariate functional `E : X × Y → ℝ` at
`p = (x, y)`: both partial metric slopes `|∂_x E(x, y)|` and `|∂_y E(x, y)|` vanish. -/
def IsCoordCriticalPoint {Y : Type*} [NormedAddCommGroup Y]
    (E : X × Y → ℝ) (p : X × Y) : Prop :=
  IsCriticalPoint (fun x ↦ E (x, p.2)) p.1 ∧ IsCriticalPoint (fun y ↦ E (p.1, y)) p.2

/-- Definitional formula for `IsCoordCriticalPoint`. -/
theorem isCoordCriticalPoint_def {Y : Type*} [NormedAddCommGroup Y]
    (E : X × Y → ℝ) (p : X × Y) :
    IsCoordCriticalPoint E p ↔
      IsCriticalPoint (fun x ↦ E (x, p.2)) p.1 ∧ IsCriticalPoint (fun y ↦ E (p.1, y)) p.2 :=
  Iff.rfl

@[simp, grind =]
theorem isCoordCriticalPoint_iff {Y : Type*} [NormedAddCommGroup Y]
    {E : X × Y → ℝ} {p : X × Y} :
    IsCoordCriticalPoint E p ↔
      metricSlope (fun x ↦ E (x, p.2)) p.1 = 0 ∧ metricSlope (fun y ↦ E (p.1, y)) p.2 = 0 :=
  Iff.rfl

/-- Upper-bound characterization of `metricSlope` via eventual quotient bounds on punctured
neighbourhoods of `0`. -/
theorem metricSlope_le_of_eventually {F : X → ℝ} {x : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ dx : X in 𝓝[≠] (0 : X), F x - F (x + dx) ≤ c * ‖dx‖) :
    metricSlope F x ≤ ENNReal.ofReal c := by
  rw [metricSlope_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, self_mem_nhdsWithin] with dx hdx _
  have hnorm : 0 ≤ ‖dx‖ := norm_nonneg dx
  have hnum : max 0 (F x - F (x + dx)) ≤ c * ‖dx‖ :=
    max_le (mul_nonneg hc hnorm) hdx
  have hquot : max 0 (F x - F (x + dx)) / ‖dx‖ ≤ c := by
    by_cases h0 : ‖dx‖ = 0
    · simp [h0, hc]
    · exact (div_le_iff₀ (lt_of_le_of_ne hnorm (Ne.symm h0))).2 hnum
  exact ENNReal.ofReal_le_ofReal hquot

/-- `IsCriticalPoint F x` holds iff for every `ε > 0`, `F x - F (x + dx) ≤ ε * ‖dx‖` holds
eventually for small `dx ≠ 0` on a normed space `X`. -/
theorem isCriticalPoint_iff_forall_pos {F : X → ℝ} {x : X} :
    IsCriticalPoint F x ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ dx : X in 𝓝[≠] (0 : X), F x - F (x + dx) ≤ ε * ‖dx‖ := by
  rw [isCriticalPoint_iff]
  constructor
  · intro h0 ε hε
    rw [metricSlope_def] at h0
    have hlt : Filter.limsup
        (fun dx : X ↦ ENNReal.ofReal (max 0 (F x - F (x + dx)) / ‖dx‖)) (𝓝[≠] (0 : X)) <
        ENNReal.ofReal ε := by
      rw [h0]
      exact ENNReal.ofReal_pos.mpr hε
    have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    filter_upwards [hev, self_mem_nhdsWithin] with dx hdx hdx0
    have hle : max 0 (F x - F (x + dx)) / ‖dx‖ ≤ ε :=
      ((ENNReal.ofReal_lt_ofReal_iff hε).1 hdx).le
    have hpos : 0 < ‖dx‖ := norm_pos_iff.2 hdx0
    exact (le_max_right 0 _).trans ((div_le_iff₀ hpos).1 hle)
  · intro h
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    exact metricSlope_le_of_eventually (NNReal.coe_nonneg ε) (h ε (NNReal.coe_pos.mpr hε))

/-- Lower bound on `metricSlope` from a sequence `u n → 0` with `u n ≠ 0` along which the
downward difference quotients are bounded below by `c`. -/
theorem le_metricSlope_of_tendsto {F : X → ℝ} {x : X} {u : ℕ → X}
    (hu0 : Tendsto u atTop (𝓝 0)) (hune : ∀ᶠ n in atTop, u n ≠ 0) {c : ℝ≥0∞}
    (hc : ∀ᶠ n in atTop, c ≤ ENNReal.ofReal (max 0 (F x - F (x + u n)) / ‖u n‖)) :
    c ≤ metricSlope F x := by
  rw [metricSlope_def]
  have hu_nhds : Tendsto u atTop (𝓝[≠] (0 : X)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, hune⟩
  have hfreq : ∃ᶠ dx : X in 𝓝[≠] (0 : X),
      c ≤ ENNReal.ofReal (max 0 (F x - F (x + dx)) / ‖dx‖) :=
    hu_nhds.frequently hc.frequently
  exact le_limsup_of_frequently_le hfreq (by isBoundedDefault)

/-- A local minimizer of `F` is a critical point (`|∂F(x)| = 0`), delegated to
`IsLocalMin.descendingSlope_eq_zero`. -/
theorem isCriticalPoint_of_isLocalMin {F : X → ℝ} {x : X} (hmin : IsLocalMin F x) :
    IsCriticalPoint F x := by
  rw [isCriticalPoint_iff, metricSlope_eq_descendingSlope]
  exact IsLocalMin.descendingSlope_eq_zero (hmin.mono fun _ hy ↦ EReal.coe_le_coe_iff.2 hy)

end MetricSlopeDefs

/-! ### Smooth and Convex Characterizations (Section 4.3) -/

section SmoothAndConvex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Smooth characterization of the metric slope**: if `F : X → ℝ` has Fréchet derivative
`f' : X →L[ℝ] ℝ` at `x`, then `|∂F(x)| = ‖f'‖`, delegated to `HasFDerivAt.descendingSlope_eq`. -/
theorem HasFDerivAt.metricSlope_eq {F : X → ℝ} {f' : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt F f' x) :
    metricSlope F x = ENNReal.ofReal ‖f'‖ := by
  rw [metricSlope_eq_descendingSlope, hf.descendingSlope_eq, ofReal_norm]

/-- A Fréchet-differentiable function `F : X → ℝ` has `x` as a critical point iff `f' = 0`
for `HasFDerivAt F f' x`. -/
theorem HasFDerivAt.isCriticalPoint_iff {F : X → ℝ} {f' : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt F f' x) :
    IsCriticalPoint F x ↔ f' = 0 := by
  rw [Papers.arxiv_1804_09991.isCriticalPoint_iff, HasFDerivAt.metricSlope_eq hf,
    ENNReal.ofReal_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext v
  have hv := (f'.le_opNorm v).trans (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg v))
  exact norm_le_zero_iff.1 hv

/-- **Convex characterization of criticality**: for a globally convex function `F : X → ℝ`,
`IsCriticalPoint F x` holds iff `x` is a global minimizer of `F`. -/
theorem ConvexOn.isCriticalPoint_iff_forall_le {F : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (x : X) :
    IsCriticalPoint F x ↔ ∀ y : X, F x ≤ F y := by
  constructor
  · intro hcrit y
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < F x - F y := sub_pos.2 hlt
    have hyx : y ≠ x := fun h ↦ by simp [h] at hlt
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    let ε : ℝ := (F x - F y) / (2 * ‖y - x‖)
    have hε : 0 < ε := div_pos hdiff_pos (by positivity)
    have hev : ∀ᶠ dx : X in 𝓝[≠] (0 : X), F x - F (x + dx) ≤ ε * ‖dx‖ :=
      isCriticalPoint_iff_forall_pos.1 hcrit ε hε
    let u : ℕ → X := fun n ↦ (1 / ((n : ℝ) + 2)) • (y - x)
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine h1.congr fun n ↦ ?_
        dsimp
        push_cast
        congr 1
        ring
      simpa [u] using ht.smul_const (y - x)
    have hune : ∀ᶠ n in atTop, u n ≠ 0 := by
      refine Eventually.of_forall fun n ↦ ?_
      have hc : 1 / ((n : ℝ) + 2) ≠ 0 := by positivity
      exact smul_ne_zero hc (sub_ne_zero.2 hyx)
    have hu_nhds : Tendsto u atTop (𝓝[≠] (0 : X)) :=
      tendsto_nhdsWithin_iff.2 ⟨hu0, hune⟩
    obtain ⟨n, hn⟩ := (hu_nhds.eventually hev).exists
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt_one : t < 1 := by
      dsimp [t]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcomb : x + u n = (1 - t) • x + t • y := by
      dsimp [u, t]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hsum1 : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hcv := hconv.2 (mem_univ x) (mem_univ y) (by linarith) ht_pos.le hsum1
    rw [smul_eq_mul, smul_eq_mul, ← hcomb] at hcv
    have hlower : t * (F x - F y) ≤ F x - F (x + u n) := by linarith
    have hunorm : ‖u n‖ = t * ‖y - x‖ := by
      dsimp [u, t]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hupper : F x - F (x + u n) ≤ (t / 2) * (F x - F y) := by
      calc
        F x - F (x + u n) ≤ ε * ‖u n‖ := hn
        _ = ((F x - F y) / (2 * ‖y - x‖)) * (t * ‖y - x‖) := by rw [hunorm]
        _ = (t / 2) * (F x - F y) := by field_simp [hnorm_pos.ne']
    linarith [mul_pos ht_pos hdiff_pos]
  · intro hmin
    exact isCriticalPoint_of_isLocalMin (Eventually.of_forall hmin)

end SmoothAndConvex

/-! ### Nonsmooth Examples and Sharpness Curves (Section 4.3, Example 4.5 & Figure 7) -/

section NonsmoothExamples

/-- **Example 4.5**: on any nontrivial normed space `X`, `F(x) = -‖x‖` has metric slope `1` at `0`,
hence `0` is not a critical point despite vanishing symmetric directional derivatives. -/
theorem metricSlope_neg_norm_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    metricSlope (fun x : X ↦ -‖x‖) 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_one]
    refine metricSlope_le_of_eventually zero_le_one ?_
    refine Eventually.of_forall fun dx ↦ ?_
    simp
  · obtain ⟨w, hw⟩ := exists_ne (0 : X)
    let u : ℕ → X := fun n ↦ (1 / ((n : ℝ) + 1)) • w
    have hu0 : Tendsto u atTop (𝓝 0) := by
      simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w
    have hune : ∀ᶠ n in atTop, u n ≠ 0 := by
      refine Eventually.of_forall fun n ↦ ?_
      have hc : 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
      exact smul_ne_zero hc hw
    refine le_metricSlope_of_tendsto hu0 hune (Eventually.of_forall fun n ↦ ?_)
    have hunorm : ‖u n‖ ≠ 0 := by
      have hc : 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
      exact norm_ne_zero_iff.2 (smul_ne_zero hc hw)
    simp [div_self hunorm]

/-- On any nontrivial normed space `X`, `0` is not a critical point of `x ↦ -‖x‖`. -/
theorem not_isCriticalPoint_neg_norm_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    ¬ IsCriticalPoint (fun x : X ↦ -‖x‖) 0 := by
  rw [isCriticalPoint_iff, metricSlope_neg_norm_zero]
  exact one_ne_zero

/-- One-sided power family `F_{c, ε}(x) = c x^{1 + ε}` for `x > 0` and `0` for `x ≤ 0`
(Figure 7 of `arXiv:1804.09991v2`), illustrating the sharp boundary between critical and
non-critical cusp singularities at `0`. -/
noncomputable def powerCuspFun (c ε x : ℝ) : ℝ :=
  if 0 < x then c * x ^ (1 + ε) else 0

@[simp]
theorem powerCuspFun_zero (c ε : ℝ) : powerCuspFun c ε 0 = 0 := by
  simp [powerCuspFun]

theorem powerCuspFun_of_pos {c ε x : ℝ} (hx : 0 < x) :
    powerCuspFun c ε x = c * x ^ (1 + ε) :=
  ite_eq_left_iff.2 fun h ↦ absurd hx h

theorem powerCuspFun_of_nonpos {c ε x : ℝ} (hx : x ≤ 0) :
    powerCuspFun c ε x = 0 :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hx)

/-- When `c ≥ 0`, `0` is a global minimizer and hence a critical point of `powerCuspFun c ε` for
every `ε : ℝ`. -/
theorem isCriticalPoint_powerCuspFun_of_nonneg {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    IsCriticalPoint (powerCuspFun c ε) 0 := by
  refine isCriticalPoint_of_isLocalMin (Eventually.of_forall fun x ↦ ?_)
  rw [powerCuspFun_zero]
  by_cases hx : 0 < x
  · rw [powerCuspFun_of_pos hx]
    exact mul_nonneg hc (Real.rpow_nonneg hx.le _)
  · rw [powerCuspFun_of_nonpos (not_lt.1 hx)]

/-- When `ε > 0`, `0` is a critical point of `powerCuspFun c ε` for every `c : ℝ`
(including `c < 0`, even though `0` is not a local minimum). -/
theorem isCriticalPoint_powerCuspFun_of_neg_of_pos (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsCriticalPoint (powerCuspFun c ε) 0 := by
  rw [isCriticalPoint_iff]
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  refine metricSlope_le_of_eventually (NNReal.coe_nonneg δ) ?_
  have hlim : Tendsto (fun x : ℝ ↦ (-c) * x ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (-c)
    simpa [Real.zero_rpow hε.ne'] using h1
  have hev_pos : ∀ᶠ x : ℝ in 𝓝[>] 0, (-c) * x ^ ε < δ :=
    hlim.eventually (gt_mem_nhds hδ_pos)
  rw [eventually_nhdsWithin_iff] at hev_pos ⊢
  filter_upwards [hev_pos] with dx hdx hdx0
  rw [zero_add, powerCuspFun_zero, zero_sub]
  by_cases hpos : 0 < dx
  · rw [powerCuspFun_of_pos hpos, Real.norm_of_nonneg hpos.le, neg_mul_eq_neg_mul]
    have h1 : dx ^ (1 + ε) = dx ^ ε * dx := by
      rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
    rw [h1]
    have hlt : (-c) * dx ^ ε < δ := hdx hpos
    calc
      -c * (dx ^ ε * dx) = ((-c) * dx ^ ε) * dx := by ring
      _ ≤ (δ : ℝ) * dx := mul_le_mul_of_nonneg_right hlt.le hpos.le
  · rw [powerCuspFun_of_nonpos (not_lt.1 hpos), neg_zero]
    exact mul_nonneg (NNReal.coe_nonneg δ) (norm_nonneg dx)

/-- When `c < 0` and `ε = 0`, `metricSlope (powerCuspFun c 0) 0 = ENNReal.ofReal (-c)`. -/
theorem metricSlope_powerCuspFun_zero_exp {c : ℝ} (hc : c < 0) :
    metricSlope (powerCuspFun c 0) 0 = ENNReal.ofReal (-c) := by
  have hc_pos : 0 < -c := neg_pos.2 hc
  refine le_antisymm ?_ ?_
  · refine metricSlope_le_of_eventually hc_pos.le (Eventually.of_forall fun dx ↦ ?_)
    rw [zero_add, powerCuspFun_zero, zero_sub]
    by_cases hpos : 0 < dx
    · rw [powerCuspFun_of_pos hpos, add_zero, Real.rpow_one, Real.norm_of_nonneg hpos.le]
      linarith
    · rw [powerCuspFun_of_nonpos (not_lt.1 hpos), neg_zero]
      exact mul_nonneg hc_pos.le (norm_nonneg dx)
  · let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hu0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hune : ∀ᶠ n in atTop, u n ≠ 0 := Eventually.of_forall fun n ↦ by dsimp [u]; positivity
    refine le_metricSlope_of_tendsto hu0 hune (Eventually.of_forall fun n ↦ ?_)
    have hpos : 0 < u n := by dsimp [u]; positivity
    rw [zero_add, powerCuspFun_zero, powerCuspFun_of_pos hpos, add_zero, Real.rpow_one,
      Real.norm_of_nonneg hpos.le, zero_sub, neg_mul_eq_neg_mul,
      max_eq_right (mul_nonneg hc_pos.le hpos.le), mul_div_cancel_right₀ _ hpos.ne']

/-- When `c < 0` and `ε < 0`, the metric slope of `powerCuspFun c ε` at `0` is `⊤`. -/
theorem metricSlope_powerCuspFun_neg_exp {c ε : ℝ} (hc : c < 0) (hε : ε < 0) :
    metricSlope (powerCuspFun c ε) 0 = ⊤ := by
  have hc_pos : 0 < -c := neg_pos.2 hc
  rw [eq_top_iff]
  refine ENNReal.le_of_forall_nnreal_lt fun M _ ↦ ?_
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hune : ∀ᶠ n in atTop, u n ≠ 0 := Eventually.of_forall fun n ↦ by dsimp [u]; positivity
  have hgrow : Tendsto (fun n : ℕ ↦ (-c) * ((n : ℝ) + 1) ^ (-ε)) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_atTop (neg_pos.2 hε)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine (le_metricSlope_of_tendsto hu0 hune ?_).trans' le_rfl
  filter_upwards [hgrow.eventually (eventually_ge_atTop (M : ℝ))] with n hn
  have hpos : 0 < u n := by dsimp [u]; positivity
  rw [zero_add, powerCuspFun_zero, powerCuspFun_of_pos hpos, Real.norm_of_nonneg hpos.le, zero_sub,
    neg_mul_eq_neg_mul]
  have h1 : (u n) ^ (1 + ε) = (u n) ^ ε * u n := by
    rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
  rw [h1]
  have hnonneg : 0 ≤ -c * ((u n) ^ ε * u n) :=
    mul_nonneg hc_pos.le (mul_nonneg (Real.rpow_nonneg hpos.le _) hpos.le)
  rw [max_eq_right hnonneg]
  have hdiv : -c * ((u n) ^ ε * u n) / u n = (-c) * ((n : ℝ) + 1) ^ (-ε) := by
    have hmul : -c * ((u n) ^ ε * u n) = ((-c) * (u n) ^ ε) * u n := by ring
    rw [hmul, mul_div_cancel_right₀ _ hpos.ne']
    have hrpow : (u n) ^ ε = ((n : ℝ) + 1) ^ (-ε) := by
      dsimp [u]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    rw [hrpow]
  rw [hdiv, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hn

/-- When `c < 0` and `ε ≤ 0`, `0` is not a critical point of `powerCuspFun c ε`. -/
theorem not_isCriticalPoint_powerCuspFun_of_neg_of_nonpos {c ε : ℝ} (hc : c < 0) (hε : ε ≤ 0) :
    ¬ IsCriticalPoint (powerCuspFun c ε) 0 := by
  rw [isCriticalPoint_iff]
  rcases eq_or_lt_of_le hε with rfl | hlt
  · rw [metricSlope_powerCuspFun_zero_exp hc]
    exact (ENNReal.ofReal_pos.2 (neg_pos.2 hc)).ne'
  · rw [metricSlope_powerCuspFun_neg_exp hc hlt]
    exact ENNReal.top_ne_zero

end NonsmoothExamples

end Papers.arxiv_1804_09991
