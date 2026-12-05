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

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_1803_06573.Convexity

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equivalent Conditions and Implications of Strong Convexity

This module formalizes Section 4 (Lemma 2, *Equivalence for Strong Convexity*, and Lemma 3,
*Implications of Strong Convexity (SC)*) of Xingyu Zhou, *On the Fenchel Duality between Strong
Convexity and Lipschitz Continuous Gradient* (`arXiv:1803.06573v1`).

On a real inner product space `H`, for a function `f : H → ℝ` whose subdifferential `∂f(z)` is
nonempty everywhere, Lemma 2 establishes the equivalence of:

1. `StrongConvexOn Set.univ μ f`.
2. Jensen strong convexity:
   `f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y - (μ / 2) * α * (1 - α) * ‖y - x‖ ^ 2`
   for all `x, y : H` and `α ∈ [0, 1]`.
3. First-order strong convexity:
   `f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y : H` and `s_x ∈ ∂f(x)`.
4. Strong monotonicity of the subdifferential:
   `μ * ‖y - x‖ ^ 2 ≤ ⟪s_y - s_x, y - x⟫` for all `x, y : H`, `s_x ∈ ∂f(x)`, `s_y ∈ ∂f(y)`.

For `0 < μ`, Lemma 3 proves four consequences of `μ`-strong convexity:
- `(i)` Polyak–Łojasiewicz (PL) subgradient inequality
  `μ * (f x - sInf (Set.range f)) ≤ ‖s_x‖ ^ 2 / 2`,
- `(ii)` Metric expansion `μ * ‖y - x‖ ≤ ‖s_y - s_x‖`,
- `(iii)` Quadratic upper bound `f y ≤ f x + ⟪s_x, y - x⟫ + (1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2`,
- `(iv)` Co-coercivity `⟪s_y - s_x, y - x⟫ ≤ (1 / μ) * ‖s_y - s_x‖ ^ 2`.

## Main declarations

* `Papers.arxiv_1803_06573.StrongConvexJensen`,
  `Papers.arxiv_1803_06573.StrongConvexFirstOrder`,
  `Papers.arxiv_1803_06573.StrongConvexMonotoneSubgrad`: the three conditions in Lemma 2.
* `Papers.arxiv_1803_06573.strong_convexity_conditions_tfae` and
  `Papers.arxiv_1803_06573.smooth_strong_convexity_conditions_tfae`: Lemma 2 (*Equivalence for
  Strong Convexity*) in the subdifferential and smooth gradient settings.
* `Papers.arxiv_1803_06573.sc_implies_pl_ineq`,
  `Papers.arxiv_1803_06573.sc_implies_norm_sub_le`,
  `Papers.arxiv_1803_06573.sc_implies_upper_quad_bound`,
  `Papers.arxiv_1803_06573.sc_implies_cocoercive`: the four parts of Lemma 3 (*Implications of
  Strong Convexity*).
* `Papers.arxiv_1803_06573.pl_not_implies_strongConvexOn`: counterexample confirming that the
  PL inequality does not imply strong convexity.

## Source correspondence

* `ms.tex`, Section 4 (`Conditions Related to Strong Convexity`),
  Lemma 2 (*Equivalence for Strong Convexity*, lines 149–168) and Lemma 3 (*Implications of
  Strong Convexity (SC)*, lines 170–219).

## Formalization notes

* Like Lemma 1, Lemma 2 (lines 149–158) uses the implicit hypothesis that `∂f(x)` is nonempty
  everywhere; without it, `(iii)` and `(iv)` hold vacuously for `f(x) = -x^2`
  (`Papers.arxiv_1803_06573.not_strongConvexOn_neg_sq`).
* In Lemma 3 (lines 170–179), `(iii)` and `(iv)` divide by `μ`, requiring `0 < μ`.
-/

public section

namespace Papers.arxiv_1803_06573

open Set TauCeti
open scoped RealInnerProductSpace

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Jensen-form strong convexity condition `(ii)` in Lemma 2:
`f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y - (μ / 2) * α * (1 - α) * ‖y - x‖ ^ 2`
for all `x, y : H` and `α ∈ [0, 1]`. -/
def StrongConvexJensen (μ : ℝ) (f : H → ℝ) : Prop :=
  ∀ (x y : H) (α : ℝ), 0 ≤ α → α ≤ 1 →
    f (α • x + (1 - α) • y) ≤
      α * f x + (1 - α) * f y - (μ / 2) * α * (1 - α) * ‖y - x‖ ^ 2

/-- First-order strong convexity condition `(iii)` in Lemma 2:
`f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y : H` and `s_x ∈ ∂f(x)`. -/
def StrongConvexFirstOrder (μ : ℝ) (f : H → ℝ) : Prop :=
  ∀ (x y : H) (s_x : H),
    s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
    f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y

/-- Strong monotonicity of the subdifferential, condition `(iv)` in Lemma 2:
`μ * ‖y - x‖ ^ 2 ≤ ⟪s_y - s_x, y - x⟫` for all `x, y : H`, `s_x ∈ ∂f(x)`, `s_y ∈ ∂f(y)`. -/
def StrongConvexMonotoneSubgrad (μ : ℝ) (f : H → ℝ) : Prop :=
  ∀ (x y : H) (s_x s_y : H),
    s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
    s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y →
    μ * ‖y - x‖ ^ 2 ≤ ⟪s_y - s_x, y - x⟫

/-- Unfolding characterization of `StrongConvexJensen`. -/
@[simp, grind =]
theorem strongConvexJensen_iff {μ : ℝ} {f : H → ℝ} :
    StrongConvexJensen μ f ↔
      ∀ (x y : H) (α : ℝ), 0 ≤ α → α ≤ 1 →
        f (α • x + (1 - α) • y) ≤
          α * f x + (1 - α) * f y - (μ / 2) * α * (1 - α) * ‖y - x‖ ^ 2 :=
  Iff.rfl

/-- Unfolding characterization of `StrongConvexFirstOrder`. -/
@[simp, grind =]
theorem strongConvexFirstOrder_iff {μ : ℝ} {f : H → ℝ} :
    StrongConvexFirstOrder μ f ↔
      ∀ (x y : H) (s_x : H),
        s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
        f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y :=
  Iff.rfl

/-- Unfolding characterization of `StrongConvexMonotoneSubgrad`. -/
@[simp, grind =]
theorem strongConvexMonotoneSubgrad_iff {μ : ℝ} {f : H → ℝ} :
    StrongConvexMonotoneSubgrad μ f ↔
      ∀ (x y : H) (s_x s_y : H),
        s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x →
        s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y →
        μ * ‖y - x‖ ^ 2 ≤ ⟪s_y - s_x, y - x⟫ :=
  Iff.rfl

end Definitions

section EquivalenceForStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between `StrongConvexOn Set.univ μ f` and `StrongConvexJensen μ f`
(`(i) ↔ (ii)` in Lemma 2). -/
theorem strongConvexOn_iff_strongConvexJensen {μ : ℝ} {f : H → ℝ} :
    StrongConvexOn univ μ f ↔ StrongConvexJensen μ f := by
  refine ⟨fun hf x y α hα0 hα1 ↦ ?_, fun hj ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have h := hf.2 (mem_univ x) (mem_univ y) hα0 (sub_nonneg.2 hα1) (add_sub_cancel α 1)
    simp only [smul_eq_mul, norm_sub_rev x y] at h
    linarith
  · obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    have h := hj x y a ha (sub_nonneg.1 hb)
    simp only [norm_sub_rev y x] at h
    simp only [smul_eq_mul]
    linarith

private lemma norm_sq_sub_norm_sq_sub_two_inner (x y : H) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪y - x, x⟫ = ‖y - x‖ ^ 2 := by
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  conv_lhs =>
    rw [hy, norm_add_sq_real]
    simp only [add_sub_cancel_left]
    rw [real_inner_comm (y - x) x]
  ring

private lemma two_mul_sum_range_cast (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- **(i) → (iii)** in Lemma 2 (*Equivalence for Strong Convexity*): if `f : H → ℝ` is
`μ`-strongly convex (`StrongConvexOn Set.univ μ f`), then
`f y ≥ f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2` for all `x, y : H` and `s_x ∈ ∂f(x)`. -/
theorem strongConvexFirstOrder_of_strongConvexOn {μ : ℝ} {f : H → ℝ}
    (hf : StrongConvexOn univ μ f) : StrongConvexFirstOrder μ f := by
  intro x y s_x hsx
  have hg : ConvexOn ℝ univ (fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.1 hf
  have hsub := (mem_subdifferential_coe_iff (innerₗ H) f).1 hsx
  by_contra! hlt
  set D : ℝ := f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 - f y
  have hD : 0 < D := sub_pos.2 hlt
  set C : ℝ := |(μ / 2) * ‖y - x‖ ^ 2| + 1
  have hC : 0 < C := by positivity
  set t : ℝ := min (1 / 2) (D / (2 * C))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t * C ≤ D / 2 := by
    calc t * C ≤ (D / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = D / 2 := by field_simp [hC.ne']
  let xt : H := x + t • (y - x)
  have hxt_combo : xt = (1 - t) • x + t • y := by
    dsimp only [xt]; rw [sub_smul, one_smul, smul_sub]; abel
  have hg_conv := hg.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht_lt1.le) ht_pos.le
    (sub_add_cancel 1 t)
  rw [← hxt_combo] at hg_conv
  simp only [smul_eq_mul] at hg_conv
  have hf_sub := hsub xt
  simp only [xt, add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hf_sub
  have hnorm_xt : ‖xt‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫ + t ^ 2 * ‖y - x‖ ^ 2 := by
    dsimp only [xt]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right]
    ring
  have hnorm_y : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    conv_lhs => rw [hy, norm_add_sq_real]
  have hquad_le : t * D ≤ t ^ 2 * ((μ / 2) * ‖y - x‖ ^ 2) := by
    rw [hnorm_xt, hnorm_y] at hg_conv
    have halg : (1 - t) * (f x - μ / 2 * ‖x‖ ^ 2) +
        t * (f y - μ / 2 * (‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2)) -
        (f (x + t • (y - x)) - μ / 2 * (‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫ + t ^ 2 * ‖y - x‖ ^ 2)) =
        (f x + t * ⟪y - x, s_x⟫ - f (x + t • (y - x))) -
        t * D + t ^ 2 * (μ / 2 * ‖y - x‖ ^ 2) := by
      dsimp only [D]
      rw [real_inner_comm (y - x) s_x]
      ring
    linarith
  have habs_quad : t ^ 2 * ((μ / 2) * ‖y - x‖ ^ 2) ≤ t ^ 2 * C := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    have h1 := le_abs_self ((μ / 2) * ‖y - x‖ ^ 2)
    dsimp only [C]
    linarith
  have hdiv_t : D ≤ t * C := by
    have hmul : t * D ≤ t * (t * C) := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  linarith

/-- **(iii) → (iv)** in Lemma 2 (*Equivalence for Strong Convexity*): first-order strong
convexity implies `μ`-strong monotonicity of the subdifferential. -/
theorem strongConvexMonotoneSubgrad_of_first_order {μ : ℝ} {f : H → ℝ}
    (hfo : StrongConvexFirstOrder μ f) : StrongConvexMonotoneSubgrad μ f := by
  intro x y s_x s_y hsx hsy
  have h₁ := hfo x y s_x hsx
  have h₂ := hfo y x s_y hsy
  rw [norm_sub_rev x y] at h₂
  have hneg : ⟪s_y, x - y⟫ = -⟪s_y, y - x⟫ := by
    rw [← neg_sub y x, inner_neg_right]
  rw [hneg] at h₂
  rw [inner_sub_left]
  linarith

/-- **(iv) → (iii)** in Lemma 2 (*Equivalence for Strong Convexity*): when `0 ≤ μ` and `∂f(z)`
is nonempty everywhere, `μ`-strong monotonicity of `∂f` implies first-order strong convexity. -/
theorem strongConvexFirstOrder_of_monotone_subgrad {μ : ℝ} (hμ : 0 ≤ μ) {f : H → ℝ}
    (hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty)
    (hmono : StrongConvexMonotoneSubgrad μ f) : StrongConvexFirstOrder μ f := by
  classical
  choose S₀ hS₀ using hsub
  intro x y s_x hsx
  let S : H → H := fun z ↦ if z = x then s_x else S₀ z
  have hS : ∀ z, S z ∈ subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z := by
    intro z
    dsimp only [S]
    split_ifs with hzx
    · exact hzx ▸ hsx
    · exact hS₀ z
  have hSx : S x = s_x := by simp [S]
  by_contra! hlt
  set D : ℝ := f x + ⟪s_x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 - f y
  have hD : 0 < D := sub_pos.2 hlt
  set Q : ℝ := μ * ‖y - x‖ ^ 2
  have hQ : 0 ≤ Q := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (Q / (2 * D))
  have hN_pos : 0 < N := by
    by_contra! hN0
    interval_cases N
    simp only [Nat.cast_zero] at hN
    linarith [div_nonneg hQ (by positivity : (0 : ℝ) ≤ 2 * D)]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  let pt : ℕ → H := fun k ↦ x + ((k : ℝ) / (N : ℝ)) • (y - x)
  have hstep : ∀ k : ℕ,
      (1 / (N : ℝ)) * (⟪s_x, y - x⟫ + ((k : ℝ) / (N : ℝ)) * Q) ≤ f (pt (k + 1)) - f (pt k) := by
    intro k
    have hsub_k := (mem_subdifferential_coe_iff (innerₗ H) f).1 (hS (pt k)) (pt (k + 1))
    have hdiff_k : pt (k + 1) - pt k = (1 / (N : ℝ)) • (y - x) := by
      dsimp only [pt]
      push_cast
      rw [add_div, add_smul, ← add_assoc]
      simp
    rw [hdiff_k, innerₗ_apply_apply, real_inner_smul_left] at hsub_k
    rw [real_inner_comm (S (pt k)) (y - x)] at hsub_k
    have hmono_k : ((k : ℝ) / (N : ℝ)) * Q ≤ ⟪S (pt k) - s_x, y - x⟫ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · have hpt0 : pt 0 = x := by simp [pt]
        rw [hpt0, hSx, sub_self, inner_zero_left]
        simp
      · have hk_pos : 0 < (k : ℝ) / (N : ℝ) :=
          div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)) hN_real
        have hm := hmono x (pt k) s_x (S (pt k)) hsx (hS (pt k))
        have hpt_sub : pt k - x = ((k : ℝ) / (N : ℝ)) • (y - x) := by
          dsimp only [pt]; abel
        rw [hpt_sub, norm_smul, Real.norm_of_nonneg hk_pos.le, real_inner_smul_right] at hm
        have hmul : ((k : ℝ) / (N : ℝ)) * (((k : ℝ) / (N : ℝ)) * Q) ≤
            ((k : ℝ) / (N : ℝ)) * ⟪S (pt k) - s_x, y - x⟫ := by
          dsimp only [Q]
          calc ((k : ℝ) / (N : ℝ)) * (((k : ℝ) / (N : ℝ)) * (μ * ‖y - x‖ ^ 2))
              = μ * (((k : ℝ) / (N : ℝ)) * ‖y - x‖) ^ 2 := by ring
            _ ≤ ((k : ℝ) / (N : ℝ)) * ⟪S (pt k) - s_x, y - x⟫ := hm
        exact le_of_mul_le_mul_left hmul hk_pos
    rw [inner_sub_left] at hmono_k
    have hmul_step := mul_le_mul_of_nonneg_left hmono_k (by positivity : 0 ≤ 1 / (N : ℝ))
    linarith
  have hsum_ineq :
      (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * (⟪s_x, y - x⟫ + ((k : ℝ) / (N : ℝ)) * Q)) ≤
        ∑ k ∈ Finset.range N, (f (pt (k + 1)) - f (pt k)) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  have htelesc : ∑ k ∈ Finset.range N, (f (pt (k + 1)) - f (pt k)) = f y - f x := by
    rw [Finset.sum_range_sub (fun k ↦ f (pt k)) N]
    simp [pt, hN_real.ne']
  have hsum_lhs :
      (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * (⟪s_x, y - x⟫ + ((k : ℝ) / (N : ℝ)) * Q)) =
        ⟪s_x, y - x⟫ + (1 / 2 - 1 / (2 * (N : ℝ))) * Q := by
    have h1 :
        (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * (⟪s_x, y - x⟫ + ((k : ℝ) / (N : ℝ)) * Q)) =
        (1 / (N : ℝ)) *
          ((N : ℝ) * ⟪s_x, y - x⟫ + (Q / (N : ℝ)) * ∑ k ∈ Finset.range N, (k : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      congr 1
      have hterm : ∀ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) * Q = (Q / (N : ℝ)) * (k : ℝ) := by
        intro k _; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [h1]
    have hNne : (N : ℝ) ≠ 0 := hN_real.ne'
    have hk_eq : ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      linarith [two_mul_sum_range_cast N]
    rw [hk_eq]
    field_simp
  rw [hsum_lhs, htelesc] at hsum_ineq
  have hQD : Q < 2 * D * (N : ℝ) := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * D)).1 hN
    linarith
  have hQD' : (1 / (2 * (N : ℝ))) * Q < D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    linarith
  dsimp only [D, Q] at hQD'
  linarith

/-- **(iii) → (i)** in Lemma 2 (*Equivalence for Strong Convexity*): when `∂f(z)` is nonempty
everywhere, first-order strong convexity implies `StrongConvexOn Set.univ μ f`. -/
theorem strongConvexOn_of_strongConvexFirstOrder {μ : ℝ} {f : H → ℝ}
    (hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty)
    (hfo : StrongConvexFirstOrder μ f) : StrongConvexOn univ μ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let xα : H := a • x + b • y
  obtain ⟨sα, hsα⟩ := hsub xα
  have hx := hfo xα x sα hsα
  have hy := hfo xα y sα hsα
  have hcomb : a • (x - xα) + b • (y - xα) = 0 := by
    calc a • (x - xα) + b • (y - xα)
        = (a • x + b • y) - (a + b) • xα := by rw [add_smul, smul_sub, smul_sub]; abel
      _ = xα - (1 : ℝ) • xα := by rw [hab]
      _ = 0 := by rw [one_smul, sub_self]
  have hinner : a * ⟪sα, x - xα⟫ + b * ⟪sα, y - xα⟫ = 0 := by
    calc a * ⟪sα, x - xα⟫ + b * ⟪sα, y - xα⟫
        = ⟪sα, a • (x - xα) + b • (y - xα)⟫ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hxa : x - xα = b • (x - y) := by
    dsimp only [xα]
    have h1 : x = (a + b) • x := by rw [hab, one_smul]
    calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [← h1]
      _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
  have hyb : y - xα = (-a) • (x - y) := by
    dsimp only [xα]
    have h1 : y = (a + b) • y := by rw [hab, one_smul]
    calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [← h1]
      _ = (-a) • (x - y) := by rw [add_smul, neg_smul, smul_sub]; abel
  have hquad : a * ‖x - xα‖ ^ 2 + b * ‖y - xα‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hxa, hyb, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, neg_sq]
    calc a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2)
        = a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      _ = a * b * 1 * ‖x - y‖ ^ 2 := by rw [hab]
      _ = a * b * ‖x - y‖ ^ 2 := by ring
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hsum : (a + b) * f xα = f xα := by rw [hab, one_mul]
  have hμ_comb : a * ((μ / 2) * ‖x - xα‖ ^ 2) + b * ((μ / 2) * ‖y - xα‖ ^ 2) =
      a * b * ((μ / 2) * ‖x - y‖ ^ 2) := by
    linear_combination (μ / 2) * hquad
  simp only [smul_eq_mul]
  linarith

/-- **Lemma 2 (Equivalence for Strong Convexity)**: on a real inner
product space `H`, for `f : H → ℝ` with `0 ≤ μ` and nonempty subdifferential everywhere, strong
convexity (`StrongConvexOn Set.univ μ f`), Jensen strong convexity, first-order strong convexity,
and strong monotonicity of `∂f` are mutually equivalent. -/
theorem strong_convexity_conditions_tfae {μ : ℝ} (hμ : 0 ≤ μ) {f : H → ℝ}
    (hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty) :
    List.TFAE [
      StrongConvexOn univ μ f,
      StrongConvexJensen μ f,
      StrongConvexFirstOrder μ f,
      StrongConvexMonotoneSubgrad μ f
    ] := by
  tfae_have 1 ↔ 2 := strongConvexOn_iff_strongConvexJensen
  tfae_have 1 → 3 := strongConvexFirstOrder_of_strongConvexOn
  tfae_have 3 → 4 := strongConvexMonotoneSubgrad_of_first_order
  tfae_have 4 → 3 := strongConvexFirstOrder_of_monotone_subgrad hμ hsub
  tfae_have 3 → 1 := strongConvexOn_of_strongConvexFirstOrder hsub
  tfae_finish

end EquivalenceForStrongConvexity

section SmoothStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Smooth specialization of **Lemma 2 (*Equivalence for Strong Convexity*)**: when `f : H → ℝ`
has gradient `g : H → H` everywhere, `StrongConvexOn Set.univ μ f`, the first-order gradient
inequality, and strong monotonicity of `g` are equivalent without an external subdifferential
hypothesis. -/
theorem smooth_strong_convexity_conditions_tfae (μ : ℝ) {f : H → ℝ} {g : H → H}
    (hgrad : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    List.TFAE [
      StrongConvexOn univ μ f,
      StrongConvexJensen μ f,
      ∀ x y : H, f x + ⟪g x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y,
      ∀ x y : H, μ * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫
    ] := by
  let h : H → ℝ := fun z ↦ f z - (μ / 2) * ‖z‖ ^ 2
  let gh : H → H := fun z ↦ g z - μ • z
  have hgrad_h : ∀ x : H, HasFDerivAt h (innerSL ℝ (gh x)) x := by
    intro x
    have hnorm : HasFDerivAt (fun z : H ↦ (μ / 2) * ‖z‖ ^ 2)
        ((μ / 2) • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (μ / 2)
    have hsub := (hgrad x).sub hnorm
    refine hsub.congr_fderiv ?_
    ext v
    simp only [gh, sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
      real_inner_smul_left, smul_eq_mul]
    ring
  have htfae_h := smooth_convexity_conditions_tfae hgrad_h
  tfae_have 1 ↔ 2 := strongConvexOn_iff_strongConvexJensen
  tfae_have 1 ↔ 3 := by
    rw [strongConvexOn_iff_convex]
    refine (htfae_h.out 1 2).trans ⟨fun hfo ↦ fun x y ↦ ?_, fun hfo ↦ fun x y ↦ ?_⟩
    · have hxy := hfo x y
      dsimp only [h, gh] at hxy
      simp only [inner_sub_left, real_inner_smul_left] at hxy
      have hid := norm_sq_sub_norm_sq_sub_two_inner x y
      rw [real_inner_comm x (y - x)] at hid
      have hμid : μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 - μ * ⟪x, y - x⟫ = μ / 2 * ‖y - x‖ ^ 2 := by
        linear_combination (μ / 2) * hid
      linarith
    · have hxy := hfo x y
      dsimp only [h, gh]
      simp only [inner_sub_left, real_inner_smul_left]
      have hid := norm_sq_sub_norm_sq_sub_two_inner x y
      rw [real_inner_comm x (y - x)] at hid
      have hμid : μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 - μ * ⟪x, y - x⟫ = μ / 2 * ‖y - x‖ ^ 2 := by
        linear_combination (μ / 2) * hid
      linarith
  tfae_have 3 ↔ 4 := by
    refine (Iff.trans ?_ (htfae_h.out 2 3)).trans ?_
    · refine ⟨fun hfo ↦ fun x y ↦ ?_, fun hfo ↦ fun x y ↦ ?_⟩
      · have hxy := hfo x y
        dsimp only [h, gh]
        simp only [inner_sub_left, real_inner_smul_left]
        have hid := norm_sq_sub_norm_sq_sub_two_inner x y
        rw [real_inner_comm x (y - x)] at hid
        have hμid : μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 - μ * ⟪x, y - x⟫ = μ / 2 * ‖y - x‖ ^ 2 := by
          linear_combination (μ / 2) * hid
        linarith
      · have hxy := hfo x y
        dsimp only [h, gh] at hxy
        simp only [inner_sub_left, real_inner_smul_left] at hxy
        have hid := norm_sq_sub_norm_sq_sub_two_inner x y
        rw [real_inner_comm x (y - x)] at hid
        have hμid : μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 - μ * ⟪x, y - x⟫ = μ / 2 * ‖y - x‖ ^ 2 := by
          linear_combination (μ / 2) * hid
        linarith
    · refine forall₂_congr fun x y ↦ ?_
      have hvec : gh y - gh x = (g y - g x) - μ • (y - x) := by
        dsimp only [gh]; rw [smul_sub]; abel
      rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg]
  tfae_finish

end SmoothStrongConvexity

section ImplicationsOfStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 3(i) (*Implications of Strong Convexity*, Polyak–Łojasiewicz inequality)**: if
`f : H → ℝ` is `μ`-strongly convex with `0 < μ`, then `Set.range f` is bounded below and every
subgradient `s_x ∈ ∂f(x)` satisfies `μ * (f x - sInf (Set.range f)) ≤ (1 / 2) * ‖s_x‖ ^ 2`. -/
theorem sc_implies_pl_ineq {μ : ℝ} (hμ : 0 < μ) {f : H → ℝ} (hf : StrongConvexOn univ μ f)
    {x s_x : H} (hsx : s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) :
    BddBelow (range f) ∧ μ * (f x - sInf (range f)) ≤ (1 / 2) * ‖s_x‖ ^ 2 := by
  have hfo : StrongConvexFirstOrder μ f := strongConvexFirstOrder_of_strongConvexOn hf
  have hlb : ∀ y : H, f x - (1 / (2 * μ)) * ‖s_x‖ ^ 2 ≤ f y := by
    intro y
    have hy := hfo x y s_x hsx
    have hcs : -(‖s_x‖ * ‖y - x‖) ≤ ⟪s_x, y - x⟫ := by
      have habs := abs_le.1 (abs_real_inner_le_norm s_x (y - x))
      linarith
    have hsq : 0 ≤ (μ * ‖y - x‖ - ‖s_x‖) ^ 2 := sq_nonneg _
    have hquad : -(1 / (2 * μ)) * ‖s_x‖ ^ 2 ≤ -(‖s_x‖ * ‖y - x‖) + (μ / 2) * ‖y - x‖ ^ 2 := by
      have hmul : 0 ≤ 2 * μ * (-(‖s_x‖ * ‖y - x‖) + (μ / 2) * ‖y - x‖ ^ 2 +
          (1 / (2 * μ)) * ‖s_x‖ ^ 2) := by
        have hid : 2 * μ * (-(‖s_x‖ * ‖y - x‖) + (μ / 2) * ‖y - x‖ ^ 2 +
            (1 / (2 * μ)) * ‖s_x‖ ^ 2) = (μ * ‖y - x‖ - ‖s_x‖) ^ 2 := by
          have hμne : μ ≠ 0 := hμ.ne'
          field_simp
          ring
        linarith
      linarith [nonneg_of_mul_nonneg_right hmul (by positivity : (0 : ℝ) < 2 * μ)]
    linarith
  have hbdd : BddBelow (range f) := ⟨f x - (1 / (2 * μ)) * ‖s_x‖ ^ 2, by
    rintro _ ⟨y, rfl⟩; exact hlb y⟩
  have hinf : f x - (1 / (2 * μ)) * ‖s_x‖ ^ 2 ≤ sInf (range f) :=
    le_csInf (range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hlb y)
  refine ⟨hbdd, ?_⟩
  have hmul : μ * (f x - sInf (range f)) ≤ μ * ((1 / (2 * μ)) * ‖s_x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ.le
  have hμne : μ ≠ 0 := hμ.ne'
  have hrhs : μ * ((1 / (2 * μ)) * ‖s_x‖ ^ 2) = (1 / 2) * ‖s_x‖ ^ 2 := by
    field_simp
  linarith

/-- **Lemma 3(ii) (*Implications of Strong Convexity*)**: if `f : H → ℝ` is `μ`-strongly convex,
then `μ * ‖y - x‖ ≤ ‖s_y - s_x‖` for all `x, y : H`, `s_x ∈ ∂f(x)`, and `s_y ∈ ∂f(y)`. -/
theorem sc_implies_norm_sub_le {μ : ℝ} {f : H → ℝ}
    (hf : StrongConvexOn univ μ f) {x y s_x s_y : H}
    (hsx : s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hsy : s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    μ * ‖y - x‖ ≤ ‖s_y - s_x‖ := by
  have hmono : StrongConvexMonotoneSubgrad μ f :=
    strongConvexMonotoneSubgrad_of_first_order (strongConvexFirstOrder_of_strongConvexOn hf)
  have hm := hmono x y s_x s_y hsx hsy
  have hcs := hm.trans (real_inner_le_norm (s_y - s_x) (y - x))
  rcases eq_or_ne (y - x) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 hne
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos

/-- **Lemma 3(iii) (*Implications of Strong Convexity*)**: if `f : H → ℝ` is `μ`-strongly convex
with `0 < μ`, then `f y ≤ f x + ⟪s_x, y - x⟫ + (1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2` for all
`x, y : H`, `s_x ∈ ∂f(x)`, and `s_y ∈ ∂f(y)`. -/
theorem sc_implies_upper_quad_bound {μ : ℝ} (hμ : 0 < μ) {f : H → ℝ} (hf : StrongConvexOn univ μ f)
    {x y s_x s_y : H}
    (hsx : s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hsy : s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    f y ≤ f x + ⟪s_x, y - x⟫ + (1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2 := by
  let φ : H → ℝ := fun z ↦ f z - ⟪s_x, z⟫
  have hφ_sc : StrongConvexOn univ μ φ := by
    rw [strongConvexOn_iff_convex] at hf ⊢
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h := hf.2 (mem_univ u) (mem_univ v) ha hb hab
    simp only [φ, inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢
    linarith
  have hφ_min : ∀ z : H, φ x ≤ φ z := by
    intro z
    have h := (mem_subdifferential_coe_iff (innerₗ H) f).1 hsx z
    simp only [φ, innerₗ_apply_apply, inner_sub_left] at h ⊢
    rw [real_inner_comm s_x z, real_inner_comm s_x x] at h
    linarith
  have hφ_inf : sInf (range φ) = φ x := by
    refine le_antisymm (csInf_le ⟨φ x, by rintro _ ⟨z, rfl⟩; exact hφ_min z⟩ ⟨x, rfl⟩) ?_
    refine le_csInf (range_nonempty φ) ?_
    rintro _ ⟨z, rfl⟩
    exact hφ_min z
  have hsy_φ : s_y - s_x ∈ subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) y := by
    rw [mem_subdifferential_coe_iff (innerₗ H) φ]
    intro z
    have h := (mem_subdifferential_coe_iff (innerₗ H) f).1 hsy z
    simp only [φ, innerₗ_apply_apply, inner_sub_right, inner_sub_left] at h ⊢
    rw [real_inner_comm s_x z, real_inner_comm s_x y]
    linarith
  have hpl := (sc_implies_pl_ineq hμ hφ_sc hsy_φ).2
  rw [hφ_inf] at hpl
  have hμne : μ ≠ 0 := hμ.ne'
  have hdiv : φ y - φ x ≤ (1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2 := by
    have hmul : 2 * μ * (φ y - φ x) ≤ 2 * μ * ((1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2) := by
      have hrhs : 2 * μ * ((1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2) = ‖s_y - s_x‖ ^ 2 := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  simp only [φ] at hdiv
  rw [inner_sub_right]
  linarith

/-- **Lemma 3(iv) (*Implications of Strong Convexity*)**: if `f : H → ℝ` is `μ`-strongly convex
with `0 < μ`, then `⟪s_y - s_x, y - x⟫ ≤ (1 / μ) * ‖s_y - s_x‖ ^ 2` for all `x, y : H`,
`s_x ∈ ∂f(x)`, and `s_y ∈ ∂f(y)`. -/
theorem sc_implies_cocoercive {μ : ℝ} (hμ : 0 < μ) {f : H → ℝ} (hf : StrongConvexOn univ μ f)
    {x y s_x s_y : H}
    (hsx : s_x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hsy : s_y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    ⟪s_y - s_x, y - x⟫ ≤ (1 / μ) * ‖s_y - s_x‖ ^ 2 := by
  have h₁ := sc_implies_upper_quad_bound hμ hf hsx hsy
  have h₂ := sc_implies_upper_quad_bound hμ hf hsy hsx
  rw [norm_sub_rev s_x s_y] at h₂
  have hneg : ⟪s_y, x - y⟫ = -⟪s_y, y - x⟫ := by
    rw [← neg_sub y x, inner_neg_right]
  rw [hneg] at h₂
  rw [inner_sub_left]
  have hhalf : (1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2 + (1 / (2 * μ)) * ‖s_y - s_x‖ ^ 2 =
      (1 / μ) * ‖s_y - s_x‖ ^ 2 := by
    have hμne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  linarith

end ImplicationsOfStrongConvexity

section Counterexamples

private lemma neg_sq_subdifferential_empty (x s : ℝ) :
    s ∉ subdifferential (innerₗ ℝ) (fun z : ℝ ↦ (-(z ^ 2) : EReal)) x := by
  intro hmem
  obtain ⟨hfo, _, _⟩ := not_convexOn_neg_sq
  rw [convexityFirstOrder_iff] at hfo
  have h1 : |(|s| + 1) * s| = (|s| + 1) * |s| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rcases le_or_gt 0 x with hx | hx
  · have h := hfo x (x + (|s| + 1)) s hmem
    simp only [RCLike.inner_apply, conj_trivial, add_sub_cancel_left] at h
    have habs : -(|s| * (|s| + 1)) ≤ (|s| + 1) * s := by
      have h2 := (abs_le.1 h1.le).1
      linarith
    nlinarith [abs_nonneg s]
  · have h := hfo x (x - (|s| + 1)) s hmem
    simp only [RCLike.inner_apply, conj_trivial, sub_sub_cancel_left] at h
    have habs : -(|s| * (|s| + 1)) ≤ -((|s| + 1) * s) := by
      have h2 := (abs_le.1 h1.le).2
      linarith
    nlinarith [abs_nonneg s]

/-- **Counterexample for Lemma 2 without nonempty subdifferentials**: `f(x) = -x^2` on `ℝ` has
empty subdifferential everywhere, so `StrongConvexFirstOrder 1 f` and
`StrongConvexMonotoneSubgrad 1 f` hold vacuously while `¬ StrongConvexOn Set.univ 1 f`. -/
theorem not_strongConvexOn_neg_sq :
    let f : ℝ → ℝ := fun x ↦ -(x ^ 2)
    StrongConvexFirstOrder 1 f ∧ StrongConvexMonotoneSubgrad 1 f ∧
      ¬ StrongConvexOn univ 1 f := by
  intro f
  obtain ⟨_, _, hnconv⟩ := not_convexOn_neg_sq
  exact ⟨fun x _ s hs ↦ absurd hs (neg_sq_subdifferential_empty x s),
    fun x _ s _ hs _ ↦ absurd hs (neg_sq_subdifferential_empty x s),
    fun hsc ↦ hnconv (hsc.convexOn (fun _ ↦ by positivity))⟩

/-- **Non-equivalence remark after Lemma 3**: the constant function `f(x) = 0` on `ℝ` satisfies
the Polyak–Łojasiewicz inequality `(i)` with `μ = 1` everywhere, yet is not `1`-strongly convex. -/
theorem pl_not_implies_strongConvexOn :
    let f : ℝ → ℝ := fun _ ↦ 0
    (∀ x s_x : ℝ, s_x ∈ subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) x →
      (1 : ℝ) * (f x - sInf (range f)) ≤ (1 / 2) * ‖s_x‖ ^ 2) ∧
    ¬ StrongConvexOn univ 1 f := by
  intro f
  refine ⟨fun x s_x _ ↦ ?_, fun hsc ↦ ?_⟩
  · have hrange : range f = {0} := by
      ext y; simp [f]
    rw [hrange, csInf_singleton]
    simp only [f, sub_self, mul_zero]
    positivity
  · have hmid := hsc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num [f] at hmid

end Counterexamples

end Papers.arxiv_1803_06573
