module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, "On the Fenchel Duality
   between Strong Convexity and Lipschitz Continuous Gradient", arXiv:1803.06573v1,
   https://arxiv.org/abs/1803.06573. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_1803_06573.Convexity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability

/-!
# Equivalent Conditions for Lipschitz Continuous Gradient

This module formalizes Section 5 (Lemma 4 and Equation (4))
of Xingyu Zhou, *On the Fenchel Duality between Strong Convexity and Lipschitz Continuous
Gradient* (`arXiv:1803.06573v1`).

On a real Hilbert space `H`, for a Fréchet differentiable function `f : H → ℝ` with gradient
`g : H → H` and `0 < L`, we define the eight conditions `[0]`–`[7]` of Lemma 4 and establish:

1. Without convexity:
   `[5] ↔ [7] → [6] → [0] → [1] ↔ [2] ↔ [3] ↔ [4]`.
2. When `f` is globally convex (`ConvexOn ℝ Set.univ f`), `[3] → [5]` holds as well, so all
   eight conditions `[0]`–`[7]` are mutually equivalent.

## Main declarations

* `Papers.arxiv_1803_06573.LCGCond0` through `Papers.arxiv_1803_06573.LCGCond7`: the eight
  conditions `[0]`–`[7]` in Lemma 4.
* `Papers.arxiv_1803_06573.lcg_cond1_to_4_tfae`: equivalence of `[1]`, `[2]`, `[3]`, `[4]`
  for any differentiable `f` via Lemma 1 applied to `(L / 2) * ‖x‖ ^ 2 - f x`.
* `Papers.arxiv_1803_06573.lcg_cond5_iff_cond7`,
  `Papers.arxiv_1803_06573.lcg_cond5_implies_cond6`,
  `Papers.arxiv_1803_06573.lcg_cond6_implies_cond0`,
  `Papers.arxiv_1803_06573.lcg_cond0_implies_cond3`: unconditional implication chain
  `[5] ↔ [7] → [6] → [0] → [3]`.
* `Papers.arxiv_1803_06573.lcg_cond3_implies_cond5_of_convexOn`: co-coercivity / Baillon–Haddad
  bridge `[3] → [5]` under global convexity of `f`.
* `Papers.arxiv_1803_06573.lcg_conditions_tfae_of_convexOn`: full `List.TFAE` equivalence of
  conditions `[0]`–`[7]` for convex differentiable functions.
* `Papers.arxiv_1803_06573.lcg_cond0_not_implies_cond5_of_nonconvex`: witness `f(x) = -x^2`
  showing why convexity is required for `[3] → [5]`.

## Source correspondence

* `ms.tex`, Section 5 (`Conditions Related to Lipschitz Continuous
  Gradient`), Lemma 4 (Equation (4), lines 224–280).
-/

public section

namespace Papers.arxiv_1803_06573

open Filter Set TauCeti
open scoped RealInnerProductSpace Topology

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Condition `[0]` in Lemma 4: `‖g x - g y‖ ≤ L * ‖x - y‖` for all `x, y : H`. -/
def LCGCond0 (L : ℝ) (g : H → H) : Prop :=
  ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Condition `[1]` in Lemma 4: `x ↦ (L / 2) * ‖x‖ ^ 2 - f x` is convex on `Set.univ`. -/
def LCGCond1 (L : ℝ) (f : H → ℝ) : Prop :=
  ConvexOn ℝ univ (fun x ↦ (L / 2) * ‖x‖ ^ 2 - f x)

/-- Condition `[2]` in Lemma 4 (descent quadratic upper bound):
`f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y : H`. -/
def LCGCond2 (L : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2

/-- Condition `[3]` in Lemma 4: `⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2` for all `x, y : H`. -/
def LCGCond3 (L : ℝ) (g : H → H) : Prop :=
  ∀ x y : H, ⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2

/-- Condition `[4]` in Lemma 4:
`f (α • x + (1 - α) • y) ≥ α * f x + (1 - α) * f y - (α * (1 - α) * L / 2) * ‖x - y‖ ^ 2`
for all `x, y : H` and `α ∈ [0, 1]`. -/
def LCGCond4 (L : ℝ) (f : H → ℝ) : Prop :=
  ∀ (x y : H) (α : ℝ), 0 ≤ α → α ≤ 1 →
    α * f x + (1 - α) * f y - (α * (1 - α) * L / 2) * ‖x - y‖ ^ 2 ≤
      f (α • x + (1 - α) • y)

/-- Condition `[5]` in Lemma 4 (Bregman lower bound):
`f y ≥ f x + ⟪g x, y - x⟫ + (1 / (2 * L)) * ‖g y - g x‖ ^ 2` for all `x, y : H`. -/
def LCGCond5 (L : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  ∀ x y : H, f x + ⟪g x, y - x⟫ + (1 / (2 * L)) * ‖g y - g x‖ ^ 2 ≤ f y

/-- Condition `[6]` in Lemma 4 (co-coercivity / Baillon–Haddad inequality):
`⟪g x - g y, x - y⟫ ≥ (1 / L) * ‖g x - g y‖ ^ 2` for all `x, y : H`. -/
def LCGCond6 (L : ℝ) (g : H → H) : Prop :=
  ∀ x y : H, (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫

/-- Condition `[7]` in Lemma 4:
`f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y - (α * (1 - α) / (2 * L)) * ‖g x - g y‖ ^ 2`
for all `x, y : H` and `α ∈ [0, 1]`. -/
def LCGCond7 (L : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  ∀ (x y : H) (α : ℝ), 0 ≤ α → α ≤ 1 →
    f (α • x + (1 - α) • y) ≤
      α * f x + (1 - α) * f y - (α * (1 - α) / (2 * L)) * ‖g x - g y‖ ^ 2

omit [InnerProductSpace ℝ H] in
/-- Unfolding characterization of `LCGCond0`. -/
@[simp, grind =]
theorem lcgCond0_iff {L : ℝ} {g : H → H} :
    LCGCond0 L g ↔ ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond1`. -/
@[simp, grind =]
theorem lcgCond1_iff {L : ℝ} {f : H → ℝ} :
    LCGCond1 L f ↔ ConvexOn ℝ univ (fun x ↦ (L / 2) * ‖x‖ ^ 2 - f x) :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond2`. -/
@[simp, grind =]
theorem lcgCond2_iff {L : ℝ} {f : H → ℝ} {g : H → H} :
    LCGCond2 L f g ↔ ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond3`. -/
@[simp, grind =]
theorem lcgCond3_iff {L : ℝ} {g : H → H} :
    LCGCond3 L g ↔ ∀ x y : H, ⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond4`. -/
@[simp, grind =]
theorem lcgCond4_iff {L : ℝ} {f : H → ℝ} :
    LCGCond4 L f ↔
      ∀ (x y : H) (α : ℝ), 0 ≤ α → α ≤ 1 →
        α * f x + (1 - α) * f y - (α * (1 - α) * L / 2) * ‖x - y‖ ^ 2 ≤
          f (α • x + (1 - α) • y) :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond5`. -/
@[simp, grind =]
theorem lcgCond5_iff {L : ℝ} {f : H → ℝ} {g : H → H} :
    LCGCond5 L f g ↔
      ∀ x y : H, f x + ⟪g x, y - x⟫ + (1 / (2 * L)) * ‖g y - g x‖ ^ 2 ≤ f y :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond6`. -/
@[simp, grind =]
theorem lcgCond6_iff {L : ℝ} {g : H → H} :
    LCGCond6 L g ↔ ∀ x y : H, (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ :=
  Iff.rfl

/-- Unfolding characterization of `LCGCond7`. -/
@[simp, grind =]
theorem lcgCond7_iff {L : ℝ} {f : H → ℝ} {g : H → H} :
    LCGCond7 L f g ↔
      ∀ (x y : H) (α : ℝ), 0 ≤ α → α ≤ 1 →
        f (α • x + (1 - α) • y) ≤
          α * f x + (1 - α) * f y - (α * (1 - α) / (2 * L)) * ‖g x - g y‖ ^ 2 :=
  Iff.rfl

end Definitions

section UnconditionalRelations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sq_sub_norm_sq_sub_two_inner_lcg (x y : H) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫ = ‖y - x‖ ^ 2 := by
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [hy, norm_add_sq_real]
  linarith

private lemma convex_combo_norm_sq_identity (x y : H) (α : ℝ) :
    α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - ‖α • x + (1 - α) • y‖ ^ 2 =
      α * (1 - α) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Equivalence of conditions `[1]`, `[2]`, `[3]`, `[4]` in **Lemma 4**:
for any Fréchet differentiable function `f : H → ℝ` with gradient `g`, `[1] ↔ [2] ↔ [3] ↔ [4]`. -/
theorem lcg_cond1_to_4_tfae [CompleteSpace H] (L : ℝ) {f : H → ℝ} {g : H → H}
    (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    List.TFAE [
      LCGCond1 L f,
      LCGCond2 L f g,
      LCGCond3 L g,
      LCGCond4 L f
    ] := by
  let h : H → ℝ := fun z ↦ (L / 2) * ‖z‖ ^ 2 - f z
  let gh : H → H := fun z ↦ L • z - g z
  have hgrad_h : ∀ x : H, HasFDerivAt h (innerSL ℝ (gh x)) x := by
    intro x
    have hnorm : HasFDerivAt (fun z : H ↦ (L / 2) * ‖z‖ ^ 2)
        ((L / 2) • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (L / 2)
    refine (hnorm.sub (hgrad x)).congr_fderiv ?_
    ext v
    simp only [gh, sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
      real_inner_smul_left, smul_eq_mul]
    ring
  have htfae_h := smooth_convexity_conditions_tfae hgrad_h
  tfae_have 1 ↔ 2 := by
    refine (htfae_h.out 1 2).trans ⟨fun hfo ↦ fun x y ↦ ?_, fun hfo ↦ fun x y ↦ ?_⟩
    · have hxy := hfo x y
      dsimp only [h, gh] at hxy
      simp only [inner_sub_left, real_inner_smul_left] at hxy
      have hid := norm_sq_sub_norm_sq_sub_two_inner_lcg x y
      have hLid : L / 2 * ‖y‖ ^ 2 - L / 2 * ‖x‖ ^ 2 - L * ⟪x, y - x⟫ = L / 2 * ‖y - x‖ ^ 2 := by
        linear_combination (L / 2) * hid
      linarith
    · have hxy := hfo x y
      dsimp only [h, gh]
      simp only [inner_sub_left, real_inner_smul_left]
      have hid := norm_sq_sub_norm_sq_sub_two_inner_lcg x y
      have hLid : L / 2 * ‖y‖ ^ 2 - L / 2 * ‖x‖ ^ 2 - L * ⟪x, y - x⟫ = L / 2 * ‖y - x‖ ^ 2 := by
        linear_combination (L / 2) * hid
      linarith
  tfae_have 2 ↔ 3 := by
    refine (Iff.trans ?_ (htfae_h.out 2 3)).trans ?_
    · refine ⟨fun hfo ↦ fun x y ↦ ?_, fun hfo ↦ fun x y ↦ ?_⟩
      · have hxy := hfo x y
        dsimp only [h, gh]
        simp only [inner_sub_left, real_inner_smul_left]
        have hid := norm_sq_sub_norm_sq_sub_two_inner_lcg x y
        have hLid : L / 2 * ‖y‖ ^ 2 - L / 2 * ‖x‖ ^ 2 - L * ⟪x, y - x⟫ = L / 2 * ‖y - x‖ ^ 2 := by
          linear_combination (L / 2) * hid
        linarith
      · have hxy := hfo x y
        dsimp only [h, gh] at hxy
        simp only [inner_sub_left, real_inner_smul_left] at hxy
        have hid := norm_sq_sub_norm_sq_sub_two_inner_lcg x y
        have hLid : L / 2 * ‖y‖ ^ 2 - L / 2 * ‖x‖ ^ 2 - L * ⟪x, y - x⟫ = L / 2 * ‖y - x‖ ^ 2 := by
          linear_combination (L / 2) * hid
        linarith
    · refine forall₂_congr fun x y ↦ ?_
      have hvec : gh y - gh x = L • (y - x) - (g y - g x) := by
        dsimp only [gh]; rw [smul_sub]; abel
      have hflip : ⟪g y - g x, y - x⟫ = ⟪g x - g y, x - y⟫ := by
        rw [← neg_sub (g x) (g y), ← neg_sub x y, inner_neg_left, inner_neg_right, neg_neg]
      rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hflip,
        norm_sub_rev y x, sub_nonneg]
  tfae_have 1 ↔ 4 := by
    refine ⟨fun hc x y α hα0 hα1 ↦ ?_, fun h4 ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
    · have hconv := hc.2 (mem_univ x) (mem_univ y) hα0 (sub_nonneg.2 hα1) (add_sub_cancel α 1)
      dsimp only [h] at hconv
      simp only [smul_eq_mul] at hconv
      have hid := convex_combo_norm_sq_identity x y α
      have hLid : α * (L / 2 * ‖x‖ ^ 2) + (1 - α) * (L / 2 * ‖y‖ ^ 2) -
          L / 2 * ‖α • x + (1 - α) • y‖ ^ 2 = α * (1 - α) * L / 2 * ‖x - y‖ ^ 2 := by
        linear_combination (L / 2) * hid
      linarith
    · obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
      have hxy := h4 x y a ha (sub_nonneg.1 hb)
      dsimp only [h]
      simp only [smul_eq_mul]
      have hid := convex_combo_norm_sq_identity x y a
      have hLid : a * (L / 2 * ‖x‖ ^ 2) + (1 - a) * (L / 2 * ‖y‖ ^ 2) -
          L / 2 * ‖a • x + (1 - a) • y‖ ^ 2 = a * (1 - a) * L / 2 * ‖x - y‖ ^ 2 := by
        linear_combination (L / 2) * hid
      linarith
  tfae_finish

/-- **`[5] → [7]`** in Lemma 4. -/
theorem lcg_cond5_implies_cond7 {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (h5 : LCGCond5 L f g) : LCGCond7 L f g := by
  intro x y α hα0 hα1
  let xα : H := α • x + (1 - α) • y
  have h1 := h5 xα x
  have h2 := h5 xα y
  have hcomb : α • (x - xα) + (1 - α) • (y - xα) = 0 := by
    calc α • (x - xα) + (1 - α) • (y - xα)
        = (α • x + (1 - α) • y) - (α + (1 - α)) • xα := by
          rw [add_smul, smul_sub, smul_sub]; abel
      _ = xα - (1 : ℝ) • xα := by rw [add_sub_cancel α 1]
      _ = 0 := by rw [one_smul, sub_self]
  have hinner : α * ⟪g xα, x - xα⟫ + (1 - α) * ⟪g xα, y - xα⟫ = 0 := by
    calc α * ⟪g xα, x - xα⟫ + (1 - α) * ⟪g xα, y - xα⟫
        = ⟪g xα, α • (x - xα) + (1 - α) • (y - xα)⟫ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hnorm_var :
      α * (1 - α) * ‖g x - g y‖ ^ 2 ≤
        α * ‖g x - g xα‖ ^ 2 + (1 - α) * ‖g y - g xα‖ ^ 2 := by
    have hid := convex_combo_norm_sq_identity (g x - g xα) (g y - g xα) α
    have hsub : (g x - g xα) - (g y - g xα) = g x - g y := sub_sub_sub_cancel_right _ _ _
    rw [hsub] at hid
    have hnn : 0 ≤ ‖α • (g x - g xα) + (1 - α) • (g y - g xα)‖ ^ 2 := sq_nonneg _
    linarith
  have ha1 := mul_le_mul_of_nonneg_left h1 hα0
  have hb2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hα1)
  have hcoeff : 0 ≤ 1 / (2 * L) := by positivity
  have hnorm_scaled := mul_le_mul_of_nonneg_left hnorm_var hcoeff
  have hsum : (α + (1 - α)) * f xα = f xα := by ring
  have hdiv : (1 / (2 * L)) * (α * (1 - α) * ‖g x - g y‖ ^ 2) =
      (α * (1 - α) / (2 * L)) * ‖g x - g y‖ ^ 2 := by ring
  linarith

/-- **`[7] → [5]`** in Lemma 4. -/
theorem lcg_cond7_implies_cond5 {L : ℝ} {f : H → ℝ} {g : H → H}
    (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    (h7 : LCGCond7 L f g) : LCGCond5 L f g := by
  intro x y
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (f (x + t • (y - x)) - f x) / t + ((1 - t) / (2 * L)) * ‖g y - g x‖ ^ 2 ≤
        f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hstep := h7 y x t ht.1.le ht.2.le
    have hpt : t • y + (1 - t) • x = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt] at hstep
    rw [div_add', div_le_iff₀ ht.1]
    · have hmul : (t * (1 - t) / (2 * L)) * ‖g y - g x‖ ^ 2 =
          ((1 - t) / (2 * L) * ‖g y - g x‖ ^ 2) * t := by ring
      linarith
    · exact ht.1.ne'
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪g x, y - x⟫ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • (y - x)) := by
      simpa [zero_smul, add_zero] using hgrad x
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hlim_slope : Tendsto (fun t : ℝ ↦ (f (x + t • (y - x)) - f x) / t) (𝓝[>] 0)
      (𝓝 ⟪g x, y - x⟫) := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hline.hasDerivWithinAt
    refine hslope.congr fun t ↦ ?_
    simp [slope, div_eq_inv_mul]
  have hlim_rem : Tendsto (fun t : ℝ ↦ ((1 - t) / (2 * L)) * ‖g y - g x‖ ^ 2) (𝓝[>] 0)
      (𝓝 (((1 - 0) / (2 * L)) * ‖g y - g x‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim := le_of_tendsto (hlim_slope.add hlim_rem) hev
  simp only [sub_zero] at hlim
  linarith

/-- **`[5] ↔ [7]`** in Lemma 4. -/
theorem lcg_cond5_iff_cond7 {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    LCGCond5 L f g ↔ LCGCond7 L f g :=
  ⟨lcg_cond5_implies_cond7 hL, lcg_cond7_implies_cond5 hgrad⟩

/-- **`[5] → [6]`** in Lemma 4. -/
theorem lcg_cond5_implies_cond6 {L : ℝ} {f : H → ℝ} {g : H → H}
    (h5 : LCGCond5 L f g) : LCGCond6 L g := by
  intro x y
  have h₁ := h5 x y
  have h₂ := h5 y x
  rw [norm_sub_rev (g x) (g y)] at h₂
  have hneg : ⟪g y, x - y⟫ = -⟪g y, y - x⟫ := by
    rw [← neg_sub y x, inner_neg_right]
  rw [hneg] at h₂
  have hflip : ⟪g y - g x, y - x⟫ = ⟪g x - g y, x - y⟫ := by
    rw [← neg_sub (g x) (g y), ← neg_sub x y, inner_neg_left, inner_neg_right, neg_neg]
  rw [← hflip, inner_sub_left]
  have hhalf : (1 / (2 * L)) * ‖g y - g x‖ ^ 2 + (1 / (2 * L)) * ‖g y - g x‖ ^ 2 =
      (1 / L) * ‖g x - g y‖ ^ 2 := by
    rw [norm_sub_rev (g y) (g x)]
    ring
  linarith

/-- **`[6] → [0]`** in Lemma 4. -/
theorem lcg_cond6_implies_cond0 {L : ℝ} (hL : 0 < L) {g : H → H}
    (h6 : LCGCond6 L g) : LCGCond0 L g := by
  intro x y
  have hcs := (h6 x y).trans (real_inner_le_norm (g x - g y) (x - y))
  rcases eq_or_ne (g x - g y) 0 with h0 | hne
  · simp only [h0, norm_zero]
    positivity
  · have hpos : 0 < ‖g x - g y‖ := norm_pos_iff.2 hne
    rw [mul_comm ‖g x - g y‖ ‖x - y‖] at hcs
    have hdiv : (1 / L) * ‖g x - g y‖ ≤ ‖x - y‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos
    have hmul := mul_le_mul_of_nonneg_left hdiv hL.le
    have hLne : L ≠ 0 := hL.ne'
    have hlhs : L * ((1 / L) * ‖g x - g y‖) = ‖g x - g y‖ := by field_simp
    linarith

/-- **`[0] → [3]`** in Lemma 4. -/
theorem lcg_cond0_implies_cond3 {L : ℝ} {g : H → H}
    (h0 : LCGCond0 L g) : LCGCond3 L g := by
  intro x y
  calc ⟪g x - g y, x - y⟫
      ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
    _ ≤ (L * ‖x - y‖) * ‖x - y‖ := mul_le_mul_of_nonneg_right (h0 x y) (norm_nonneg _)
    _ = L * ‖x - y‖ ^ 2 := by ring

end UnconditionalRelations

section ConvexEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`[3] → [5]` under convexity** in Lemma 4: when `f : H → ℝ` is globally
convex (`ConvexOn ℝ Set.univ f`) with gradient `g` and `0 < L`, condition `[3]` implies the
Bregman lower bound `[5]`. -/
theorem lcg_cond3_implies_cond5_of_convexOn {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    (h3 : LCGCond3 L g) : LCGCond5 L f g := by
  intro x y
  let φ : H → ℝ := fun z ↦ f z - ⟪g x, z⟫
  let gφ : H → H := fun z ↦ g z - g x
  have hgrad_φ : ∀ z : H, HasFDerivAt φ (innerSL ℝ (gφ z)) z := by
    intro z
    refine ((hgrad z).sub (innerSL ℝ (g x)).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [gφ, sub_apply, innerSL_apply_apply, inner_sub_left]
  have h3_φ : LCGCond3 L gφ := by
    intro z₁ z₂
    simpa only [gφ, sub_sub_sub_cancel_right] using h3 z₁ z₂
  have h2_φ : LCGCond2 L φ gφ := ((lcg_cond1_to_4_tfae L hgrad_φ).out 3 2).1 h3_φ
  let z : H := y - (1 / L) • gφ y
  have hmin : φ x ≤ φ z := by
    have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hf
    have hmem : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
      mem_subdifferential_of_hasFDerivAt (innerₗ H) hepi (fun _ ↦ EReal.coe_ne_bot _)
        (EReal.coe_ne_top _) (by simpa only [EReal.toReal_coe] using hgrad x)
        (fun v ↦ by simp [innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm])
    have hfo := convexity_first_order_of_convexOn hf
    rw [convexityFirstOrder_iff] at hfo
    have hconv := hfo x z (g x) hmem
    simp only [φ, inner_sub_right] at hconv ⊢
    linarith
  have hstep := h2_φ y z
  have hzy : z - y = -((1 / L) • gφ y) := by dsimp only [z]; abel
  rw [hzy] at hstep
  have hinner : ⟪gφ y, -((1 / L) • gφ y)⟫ = -(1 / L) * ‖gφ y‖ ^ 2 := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm : (L / 2) * ‖-((1 / L) • gφ y)‖ ^ 2 = (1 / (2 * L)) * ‖gφ y‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hLne : L ≠ 0 := hL.ne'
    field_simp
  have hcombine : φ x ≤ φ y - (1 / (2 * L)) * ‖gφ y‖ ^ 2 := by
    have hhalves : -(1 / L) * ‖gφ y‖ ^ 2 + (1 / (2 * L)) * ‖gφ y‖ ^ 2 =
        -(1 / (2 * L)) * ‖gφ y‖ ^ 2 := by ring
    linarith
  simp only [φ, gφ] at hcombine
  rw [inner_sub_right]
  linarith

/-- **Lemma 4**: on a real Hilbert space `H`, for a globally convex
Fréchet differentiable function `f : H → ℝ` with gradient `g : H → H` and `0 < L`, all eight
smoothness conditions `[0]`–`[7]` are mutually equivalent. -/
theorem lcg_conditions_tfae_of_convexOn {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    List.TFAE [
      LCGCond0 L g,
      LCGCond1 L f,
      LCGCond2 L f g,
      LCGCond3 L g,
      LCGCond4 L f,
      LCGCond5 L f g,
      LCGCond6 L g,
      LCGCond7 L f g
    ] := by
  have h14 := lcg_cond1_to_4_tfae L hgrad
  tfae_have 1 → 4 := lcg_cond0_implies_cond3
  tfae_have 4 ↔ 2 := h14.out 3 1
  tfae_have 2 ↔ 3 := h14.out 1 2
  tfae_have 2 ↔ 5 := h14.out 1 4
  tfae_have 4 → 6 := lcg_cond3_implies_cond5_of_convexOn hL hf hgrad
  tfae_have 6 ↔ 8 := lcg_cond5_iff_cond7 hL hgrad
  tfae_have 6 → 7 := lcg_cond5_implies_cond6
  tfae_have 7 → 1 := lcg_cond6_implies_cond0 hL
  tfae_finish

omit [CompleteSpace H] in
/-- Bridge from `LCGCond0` to `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_of_lcgCond0 {L : ℝ} (hL : 0 ≤ L) {f : H → ℝ} {g : H → H}
    (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) (h0 : LCGCond0 L g) :
    HasLipschitzGrad L f g :=
  ⟨hL, hgrad, h0⟩

/-- **Non-convexity witness for Lemma 4**: `f(x) = -x^2` on `ℝ` satisfies `[0]` with `L = 2`
(hence `[0]–[4]`), while `[5]` fails. -/
theorem lcg_cond0_not_implies_cond5_of_nonconvex :
    let f : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let g : ℝ → ℝ := fun x ↦ -2 * x
    LCGCond0 2 g ∧ ¬ LCGCond5 2 f g := by
  intro f g
  refine ⟨fun x y ↦ ?_, fun h5 ↦ ?_⟩
  · simp only [g, Real.norm_eq_abs]
    have heq : -2 * x - -2 * y = -2 * (x - y) := by ring
    rw [heq, abs_mul]
    norm_num
  · have h01 := h5 0 1
    norm_num [f, g] at h01

end ConvexEquivalence

end Papers.arxiv_1803_06573
