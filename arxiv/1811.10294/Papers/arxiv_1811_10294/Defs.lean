module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: R. Kargar and J. Sokół, "On starlike functions related
with the convex conic domain", arXiv:1811.10294 (v1),
https://arxiv.org/abs/1811.10294. Original paper copyright (c) 2018 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Normalized $p$-Valent Functions and Conic Starlike Classes

This module formalizes the foundational definitions and geometric properties from Section 1 of
R. Kargar and J. Sokół, *On starlike functions related with the convex conic domain*
(`arXiv:1811.10294v1`, dated 2018-11-26):

* $p$-valence on a subset of $\mathbb{C}$ (`Papers.arxiv_1811_10294.IsPValentOn`), $p$-th order
  normalized analytic functions on the open unit disc $\Delta = B(0, 1)$
  (`Papers.arxiv_1811_10294.IsNormalizedAnalyticOfOrder`), and the $p$-valent normalized analytic
  class $\mathcal{A}_p$ (`Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic`).
* The holomorphic divided-power quotient `Papers.arxiv_1811_10294.divPowNormalized` extending
  $f(z) / z^p$ across the origin via iterated `dslope`, its nonvanishing throughout $B(0, 1)$ for
  $f \in \mathcal{A}_p$
  (`Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic.divPowNormalized_ne_zero`), and the $p$-th
  order normalized logarithmic derivative `Papers.arxiv_1811_10294.logDerivOrder` extending
  $z f'(z) / f(z)$ to $z = 0$.
* The conic starlike class $\mathcal{M}_p(\alpha, \beta)$
  (`Papers.arxiv_1811_10294.IsConicStarlike`) together with its holomorphic counterpart without
  the global $p$-valence assumption (`Papers.arxiv_1811_10294.IsConicStarlikeHol`), focus-directrix
  eccentricity characterization and convexity of the conic target domain
  (`Papers.arxiv_1811_10294.inConicDomain_iff_div_lt`,
  `Papers.arxiv_1811_10294.convex_conicDomain`), and a coefficient univalence criterion at $p = 1$
  (`Papers.arxiv_1811_10294.isPValentNormalizedAnalytic_one_of_sum_mul_norm_lt_one`).

## Main declarations

* `Papers.arxiv_1811_10294.IsPValentOn`, `Papers.arxiv_1811_10294.isPValentOn_one_iff_injOn`,
  `Papers.arxiv_1811_10294.isPValentOn_pow`: $p$-valence on subsets of `ℂ` and specialization to
  `Set.InjOn` and $z \mapsto z^p$.
* `Papers.arxiv_1811_10294.IsNormalizedAnalyticOfOrder`,
  `Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_one_iff`,
  `Papers.arxiv_1811_10294.IsNormalizedAnalyticOfOrder.hasSum_tail`: analytic functions on
  `Metric.ball 0 1` of the form $f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$.
* `Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic`,
  `Papers.arxiv_1811_10294.isPValentNormalizedAnalytic_one_iff_isSchlicht`,
  `Papers.arxiv_1811_10294.isPValentNormalizedAnalytic_pow`: the $p$-valent normalized class
  $\mathcal{A}_p$.
* `Papers.arxiv_1811_10294.divPowNormalized`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_divPowNormalized`,
  `Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic.divPowNormalized_ne_zero`,
  `Papers.arxiv_1811_10294.logDerivOrder`,
  `Papers.arxiv_1811_10294.logDerivOrder_eq_mul_deriv_div`: removable-singularity models of
  $f(z) / z^p$ and $z f'(z) / f(z)$ across $z = 0$.
* `Papers.arxiv_1811_10294.IsConicStarlikeHol`, `Papers.arxiv_1811_10294.IsConicStarlike`,
  `Papers.arxiv_1811_10294.isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn`,
  `Papers.arxiv_1811_10294.isConicStarlike_pow`,
  `Papers.arxiv_1811_10294.inConicDomain_iff_div_lt`,
  `Papers.arxiv_1811_10294.convex_conicDomain`: the conic starlike classes and conic
  target-domain geometry.
* `Papers.arxiv_1811_10294.isPValentNormalizedAnalytic_one_of_sum_mul_norm_lt_one`:
  Noshiro–Warschawski univalence criterion
  $\sum_{k=2}^\infty k |a_k| < 1 \implies f \in \mathcal{A}_1$.

## Source correspondence

In `main.tex` (`arXiv:1811.10294v1`, Section 1, lines 48–104):

* Lines 50–57 (class $\mathcal{A}_p$ and $\mathcal{A}_1 = \mathcal{A}$): `IsPValentOn`,
  `IsNormalizedAnalyticOfOrder`, `IsPValentNormalizedAnalytic`,
  `isNormalizedAnalyticOfOrder_one_iff`, `isPValentNormalizedAnalytic_one_iff_isSchlicht`,
  `IsPValentNormalizedAnalytic.divPowNormalized_ne_zero`,
  `isPValentNormalizedAnalytic_one_of_sum_mul_norm_lt_one`.
* Lines 60–65 (Eq. (1.1), class $\mathcal{M}_p(\alpha, \beta)$): `divPowNormalized`,
  `logDerivOrder`, `IsConicStarlikeHol`, `IsConicStarlike`,
  `isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn`, `isConicStarlike_pow`,
  `not_isConicStarlike_const`, `not_isConicStarlikeHol_add_two_mul_sq`.
* Lines 66–88 (Eq. (1.2) and focus-directrix conic geometry):
  `IsConicStarlikeHol.re_logDerivOrder_lt`, `IsConicStarlike.re_logDerivOrder_lt`,
  `inConicDomain_iff_div_lt`, `convex_conicDomain`.

## Formalization notes

* In `main.tex` (`arXiv:1811.10294v1`) line 57, $\mathcal{A}_1 = \mathcal{A}$ is written after
  defining $\mathcal{A}_p$ (lines 50–56) to consist of functions in $\Delta$ that are both
  analytic and $p$-valent; at $p = 1$, $1$-valence is univalence, so $\mathcal{A}_1$ coincides with
  the univalent schlicht class `Complex.IsSchlicht`, while the normalization-only analytic class is
  `Complex.IsNormalizedAnalytic` (`IsNormalizedAnalyticOfOrder 1`). Both classes and their
  corresponding conic starlike predicates (`IsConicStarlike` and `IsConicStarlikeHol`) are
  formalized explicitly; see `README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_1811_10294

/-! ### $p$-valent functions on subsets of `ℂ` -/

/-- A function `f : ℂ → ℂ` is $p$-valent on `s : Set ℂ` if every fiber of `f` restricted to `s`
has extended cardinality at most `p`. -/
@[expose] def IsPValentOn (p : ℕ) (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ w : ℂ, (s ∩ f ⁻¹' {w}).encard ≤ p

theorem isPValentOn_def {p : ℕ} {f : ℂ → ℂ} {s : Set ℂ} :
    IsPValentOn p f s ↔ ∀ w : ℂ, (s ∩ f ⁻¹' {w}).encard ≤ p := Iff.rfl

@[simp, grind =] theorem isPValentOn_iff {p : ℕ} {f : ℂ → ℂ} {s : Set ℂ} :
    IsPValentOn p f s ↔ ∀ w : ℂ, (s ∩ f ⁻¹' {w}).encard ≤ p := Iff.rfl

/-- A function is `1`-valent on `s` if and only if it is injective on `s`. -/
theorem isPValentOn_one_iff_injOn {f : ℂ → ℂ} {s : Set ℂ} :
    IsPValentOn 1 f s ↔ Set.InjOn f s := by
  simp only [isPValentOn_iff, Nat.cast_one, Set.encard_le_one_iff, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h a ha b hb hab ↦ h (f b) a b ⟨ha, hab⟩ ⟨hb, rfl⟩,
    fun h w a b ⟨ha, haw⟩ ⟨hb, hbw⟩ ↦ h ha hb (haw.trans hbw.symm)⟩

/-- Monotonicity of `IsPValentOn` under domain restriction. -/
theorem IsPValentOn.mono {p : ℕ} {f : ℂ → ℂ} {s₁ s₂ : Set ℂ} (hf : IsPValentOn p f s₂)
    (hsub : s₁ ⊆ s₂) : IsPValentOn p f s₁ := fun w ↦
  (Set.encard_le_encard (Set.inter_subset_inter_left _ hsub)).trans (hf w)

/-- Congruence of `IsPValentOn` under pointwise agreement on `s`. -/
theorem IsPValentOn.congr {p : ℕ} {f₁ f₂ : ℂ → ℂ} {s : Set ℂ} (hf : IsPValentOn p f₁ s)
    (heq : Set.EqOn f₁ f₂ s) : IsPValentOn p f₂ s := fun w ↦ by
  have hset : s ∩ f₂ ⁻¹' {w} = s ∩ f₁ ⁻¹' {w} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hfz⟩ ↦ ⟨hz, (heq hz).trans hfz⟩,
      fun ⟨hz, hfz⟩ ↦ ⟨hz, (heq hz).symm.trans hfz⟩⟩
  rw [hset]
  exact hf w

/-- For `1 ≤ p`, the power map `z ↦ z ^ p` is $p$-valent on every subset `s : Set ℂ`. -/
theorem isPValentOn_pow {p : ℕ} (hp : 1 ≤ p) (s : Set ℂ) :
    IsPValentOn p (fun z : ℂ ↦ z ^ p) s := fun w ↦ by
  classical
  let P : Polynomial ℂ := Polynomial.X ^ p - Polynomial.C w
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hp w
  have hsub : s ∩ (fun z : ℂ ↦ z ^ p) ⁻¹' {w} ⊆ (P.roots.toFinset : Set ℂ) := by
    rintro z ⟨-, hzw⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hzw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, Polynomial.IsRoot, hzw]
  calc (s ∩ (fun z : ℂ ↦ z ^ p) ⁻¹' {w}).encard
      ≤ (P.roots.toFinset : Set ℂ).encard := Set.encard_le_encard hsub
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (Multiset.card P.roots : ℕ∞) := Nat.cast_le.mpr (Multiset.toFinset_card_le P.roots)
    _ ≤ (p : ℕ∞) := Nat.cast_le.mpr (Polynomial.card_roots_X_pow_sub_C hp w)

/-! ### Normalized analytic functions of order `p` and the class $\mathcal{A}_p$ -/

/-- Normalized analytic functions of order `p` on `Metric.ball (0 : ℂ) 1`: holomorphic functions
on the open unit disc whose Taylor expansion at `0` begins
$f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$. -/
@[expose] def IsNormalizedAnalyticOfOrder (p : ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    (∀ k < p, taylorCoeffZero f k = 0) ∧ taylorCoeffZero f p = 1

theorem isNormalizedAnalyticOfOrder_def {p : ℕ} {f : ℂ → ℂ} :
    IsNormalizedAnalyticOfOrder p f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ k < p, taylorCoeffZero f k = 0) ∧ taylorCoeffZero f p = 1 := Iff.rfl

@[simp, grind =] theorem isNormalizedAnalyticOfOrder_iff {p : ℕ} {f : ℂ → ℂ} :
    IsNormalizedAnalyticOfOrder p f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ k < p, taylorCoeffZero f k = 0) ∧ taylorCoeffZero f p = 1 := Iff.rfl

/-- Every `f` satisfying `IsNormalizedAnalyticOfOrder p f` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalyticOfOrder.differentiableOn {p : ℕ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f) : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Vanishing of the `k`-th Taylor coefficient at `0` for `k < p` under
`IsNormalizedAnalyticOfOrder p f`. -/
theorem IsNormalizedAnalyticOfOrder.taylorCoeffZero_eq_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f) {k : ℕ} (hk : k < p) :
    taylorCoeffZero f k = 0 := hf.2.1 k hk

/-- Unit `p`-th Taylor coefficient at `0` under `IsNormalizedAnalyticOfOrder p f`. -/
theorem IsNormalizedAnalyticOfOrder.taylorCoeffZero_self {p : ℕ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f) : taylorCoeffZero f p = 1 := hf.2.2

/-- When `1 ≤ p`, every function satisfying `IsNormalizedAnalyticOfOrder p f` vanishes at `0`. -/
theorem IsNormalizedAnalyticOfOrder.map_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f) (hp : 1 ≤ p) : f 0 = 0 := by
  simpa using hf.taylorCoeffZero_eq_zero hp

/-- At order `p = 1`, `IsNormalizedAnalyticOfOrder 1` coincides with `IsNormalizedAnalytic`. -/
theorem isNormalizedAnalyticOfOrder_one_iff {f : ℂ → ℂ} :
    IsNormalizedAnalyticOfOrder 1 f ↔ IsNormalizedAnalytic f := by
  rw [isNormalizedAnalyticOfOrder_iff, isNormalizedAnalytic_iff]
  refine ⟨fun ⟨hd, h0, h1⟩ ↦ ⟨hd, ?_, ?_⟩, fun ⟨hd, h0, h1⟩ ↦ ⟨hd, fun k hk ↦ ?_, ?_⟩⟩
  · simpa using h0 0 zero_lt_one
  · simpa using h1
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simpa using h0
  · simpa using h1

/-- Membership in `IsNormalizedAnalyticOfOrder p` is invariant under agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalyticOfOrder.congr {p : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsNormalizedAnalyticOfOrder p f₂ := by
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have htc : ∀ n : ℕ, taylorCoeffZero f₂ n = taylorCoeffZero f₁ n := fun n ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  exact ⟨hf.1.congr heq.symm, fun k hk ↦ (htc k).trans (hf.2.1 k hk), (htc p).trans hf.2.2⟩

/-- The monomial `z ↦ z ^ p` belongs to `IsNormalizedAnalyticOfOrder p` for every `p : ℕ`. -/
theorem isNormalizedAnalyticOfOrder_pow (p : ℕ) :
    IsNormalizedAnalyticOfOrder p (fun z : ℂ ↦ z ^ p) := by
  let a : ℕ → ℂ := fun n ↦ if n = p then 1 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (z ^ p) := fun z _ ↦ by
    refine (hasSum_ite_eq p (z ^ p)).congr_fun fun n ↦ ?_
    by_cases hnp : n = p <;> simp [a, hnp]
  have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  exact ⟨differentiableOn_id.pow p,
    fun k hk ↦ by rw [htc k]; simp [a, hk.ne],
    by rw [htc p]; simp [a]⟩

/-- Tail Taylor series expansion $f(z) - z^p = \sum_{m=0}^\infty a_{p+1+m} z^{p+1+m}$ on
`Metric.ball (0 : ℂ) 1` for `f` satisfying `IsNormalizedAnalyticOfOrder p f`. -/
theorem IsNormalizedAnalyticOfOrder.hasSum_tail {p : ℕ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ taylorCoeffZero f (p + 1 + m) * z ^ (p + 1 + m)) (f z - z ^ p) := by
  have hfull := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ taylorCoeffZero f n * z ^ n) (p + 1)).mpr
    hfull
  have hinit : (∑ i ∈ Finset.range (p + 1), taylorCoeffZero f i * z ^ i) = z ^ p := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      rw [hf.taylorCoeffZero_eq_zero (Finset.mem_range.mp hi), zero_mul],
      zero_add, hf.taylorCoeffZero_self, one_mul]
  rw [hinit] at hshift
  exact hshift.congr_fun fun m ↦ by rw [Nat.add_comm m (p + 1)]

/-- The class $\mathcal{A}_p$ of $p$-valent normalized analytic functions on
`Metric.ball (0 : ℂ) 1`, with `1 ≤ p`. -/
@[expose] def IsPValentNormalizedAnalytic (p : ℕ) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ IsNormalizedAnalyticOfOrder p f ∧ IsPValentOn p f (Metric.ball 0 1)

theorem isPValentNormalizedAnalytic_def {p : ℕ} {f : ℂ → ℂ} :
    IsPValentNormalizedAnalytic p f ↔
      1 ≤ p ∧ IsNormalizedAnalyticOfOrder p f ∧ IsPValentOn p f (Metric.ball 0 1) := Iff.rfl

@[simp, grind =] theorem isPValentNormalizedAnalytic_iff {p : ℕ} {f : ℂ → ℂ} :
    IsPValentNormalizedAnalytic p f ↔
      1 ≤ p ∧ IsNormalizedAnalyticOfOrder p f ∧ IsPValentOn p f (Metric.ball 0 1) := Iff.rfl

/-- Every function in `IsPValentNormalizedAnalytic p` has `1 ≤ p`. -/
theorem IsPValentNormalizedAnalytic.one_le {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) : 1 ≤ p := hf.1

/-- Every function in `IsPValentNormalizedAnalytic p` satisfies `IsNormalizedAnalyticOfOrder p`. -/
theorem IsPValentNormalizedAnalytic.isNormalizedAnalyticOfOrder {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) : IsNormalizedAnalyticOfOrder p f := hf.2.1

/-- Every function in `IsPValentNormalizedAnalytic p` is $p$-valent on `Metric.ball (0 : ℂ) 1`. -/
theorem IsPValentNormalizedAnalytic.isPValentOn {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) : IsPValentOn p f (Metric.ball 0 1) := hf.2.2

/-- Every function in `IsPValentNormalizedAnalytic p` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPValentNormalizedAnalytic.differentiableOn {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) : DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.2.1.differentiableOn

/-- Every function in `IsPValentNormalizedAnalytic p` vanishes at `0`. -/
theorem IsPValentNormalizedAnalytic.map_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) : f 0 = 0 :=
  hf.2.1.map_zero hf.1

/-- At `p = 1`, `IsPValentNormalizedAnalytic 1` coincides with the univalent schlicht class
`Complex.IsSchlicht`. -/
theorem isPValentNormalizedAnalytic_one_iff_isSchlicht {f : ℂ → ℂ} :
    IsPValentNormalizedAnalytic 1 f ↔ IsSchlicht f := by
  rw [isPValentNormalizedAnalytic_iff, isNormalizedAnalyticOfOrder_one_iff,
    isPValentOn_one_iff_injOn, isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  simp

/-- Membership in `IsPValentNormalizedAnalytic p` is invariant under agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPValentNormalizedAnalytic.congr {p : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsPValentNormalizedAnalytic p f₂ :=
  ⟨hf.1, hf.2.1.congr heq, hf.2.2.congr heq⟩

/-- For `1 ≤ p`, the power map `z ↦ z ^ p` belongs to `IsPValentNormalizedAnalytic p`. -/
theorem isPValentNormalizedAnalytic_pow {p : ℕ} (hp : 1 ≤ p) :
    IsPValentNormalizedAnalytic p (fun z : ℂ ↦ z ^ p) :=
  ⟨hp, isNormalizedAnalyticOfOrder_pow p, isPValentOn_pow hp _⟩

/-! ### Iterated `dslope` quotient `divPowNormalized` and nonvanishing on $\mathcal{A}_p$ -/

/-- The `p`-fold iterated difference quotient `(fun h ↦ dslope h 0)^[p] f`, providing the
holomorphic extension of `z ↦ f z / z ^ p` across `z = 0` when the first `p` Taylor coefficients
of `f` vanish. -/
@[expose] def divPowNormalized (p : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fun h ↦ dslope h 0)^[p] f z

theorem divPowNormalized_def (p : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    divPowNormalized p f z = (fun h ↦ dslope h 0)^[p] f z := rfl

@[simp] theorem divPowNormalized_zero (f : ℂ → ℂ) : divPowNormalized 0 f = f := rfl

/-- Step recurrence `divPowNormalized (p + 1) f = dslope (divPowNormalized p f) 0`. -/
theorem divPowNormalized_succ (p : ℕ) (f : ℂ → ℂ) :
    divPowNormalized (p + 1) f = dslope (divPowNormalized p f) 0 :=
  Function.iterate_succ_apply' (fun h ↦ dslope h 0) p f

/-- At `p = 1`, `divPowNormalized 1 f` is `dslope f 0`. -/
theorem divPowNormalized_one_eq (f : ℂ → ℂ) : divPowNormalized 1 f = dslope f 0 := rfl

/-- `divPowNormalized p f` is complex differentiable on any open neighborhood `Ω` of `0` on which
`f` is complex differentiable. -/
theorem differentiableOn_divPowNormalized {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (p : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (divPowNormalized p f) Ω := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    rw [divPowNormalized_succ]
    exact (_root_.Complex.differentiableOn_dslope (hΩ.mem_nhds h0)).mpr ih

private lemma dslope_zero_congr_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ Ω) : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) Ω := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (hΩ.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

/-- Congruence of `divPowNormalized p` on any open neighborhood `Ω` of `0`. -/
theorem divPowNormalized_congr {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω) (p : ℕ)
    {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ Ω) :
    Set.EqOn (divPowNormalized p f₁) (divPowNormalized p f₂) Ω := by
  induction p with
  | zero => exact heq
  | succ p ih =>
    rw [divPowNormalized_succ, divPowNormalized_succ]
    exact dslope_zero_congr_on hΩ h0 ih

private lemma hasSum_dslope_zero_on_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ taylorCoeffZero g (m + 1) * z ^ m) (dslope g 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same]
    refine (hasSum_ite_eq 0 (deriv g 0)).congr_fun fun m ↦ ?_
    rcases m with _ | m <;> simp
  · have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ taylorCoeffZero g n * z ^ n) 1).mpr
      (hasSum_taylorCoeffZero_mul_pow hg hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one] at hshift
    have hmul := hshift.mul_right z⁻¹
    rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, div_eq_mul_inv]
    exact hmul.congr_fun fun m ↦ by
      rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hz0]

/-- Power series expansion of `divPowNormalized p f` on `Metric.ball (0 : ℂ) 1` for any function
complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_divPowNormalized (p : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ taylorCoeffZero f (p + m) * z ^ m) (divPowNormalized p f z) := by
  induction p generalizing z with
  | zero =>
    simpa using hasSum_taylorCoeffZero_mul_pow hf hz
  | succ p ih =>
    have hdiff_p := differentiableOn_divPowNormalized isOpen_ball (mem_ball_self one_pos) p hf
    have htc_p : ∀ n : ℕ, taylorCoeffZero (divPowNormalized p f) n = taylorCoeffZero f (p + n) :=
      taylorCoeffZero_eq_of_hasSum_on_ball fun _ hw ↦ ih hw
    rw [divPowNormalized_succ]
    refine (hasSum_dslope_zero_on_ball hdiff_p hz).congr_fun fun m ↦ ?_
    rw [htc_p (m + 1), show p + (m + 1) = p + 1 + m by omega]

/-- Taylor coefficient shift `taylorCoeffZero (divPowNormalized p f) m = taylorCoeffZero f (p + m)`
for holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_divPowNormalized (p : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) :
    taylorCoeffZero (divPowNormalized p f) m = taylorCoeffZero f (p + m) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_divPowNormalized p hf hz) m

/-- For `f` satisfying `IsNormalizedAnalyticOfOrder p f`, `divPowNormalized p f 0 = 1`. -/
theorem divPowNormalized_at_zero {p : ℕ} {f : ℂ → ℂ} (hf : IsNormalizedAnalyticOfOrder p f) :
    divPowNormalized p f 0 = 1 := by
  rw [← taylorCoeffZero_zero (divPowNormalized p f),
    taylorCoeffZero_divPowNormalized p hf.differentiableOn 0, add_zero, hf.taylorCoeffZero_self]

/-- Factorization `f z = z ^ p * divPowNormalized p f z` across all `z : ℂ` when
`IsNormalizedAnalyticOfOrder p f`. -/
theorem eq_pow_mul_divPowNormalized {p : ℕ} {f : ℂ → ℂ} (hf : IsNormalizedAnalyticOfOrder p f)
    (z : ℂ) : f z = z ^ p * divPowNormalized p f z := by
  have haux : ∀ q ≤ p, f z = z ^ q * divPowNormalized q f z := by
    intro q hqp
    induction q with
    | zero => simp
    | succ q ih =>
      rw [ih (Nat.le_of_succ_le hqp)]
      have hq0 : divPowNormalized q f 0 = 0 := by
        rw [← taylorCoeffZero_zero (divPowNormalized q f),
          taylorCoeffZero_divPowNormalized q hf.differentiableOn 0, add_zero]
        exact hf.taylorCoeffZero_eq_zero (Nat.lt_of_succ_le hqp)
      have hd := sub_smul_dslope (divPowNormalized q f) 0 z
      rw [sub_zero, smul_eq_mul, hq0, sub_zero, ← divPowNormalized_succ] at hd
      rw [← hd, pow_succ]
      ring
  exact haux p le_rfl

/-- Away from the origin, `divPowNormalized p f z = f z / z ^ p` when
`IsNormalizedAnalyticOfOrder p f`. -/
theorem divPowNormalized_eq_div {p : ℕ} {f : ℂ → ℂ} (hf : IsNormalizedAnalyticOfOrder p f)
    {z : ℂ} (hz : z ≠ 0) : divPowNormalized p f z = f z / z ^ p := by
  rw [eq_pow_mul_divPowNormalized hf z, mul_div_cancel_left₀ _ (pow_ne_zero p hz)]

private lemma dslope_pow_zero (n : ℕ) :
    dslope (fun z : ℂ ↦ z ^ (n + 1)) 0 = fun z : ℂ ↦ z ^ n := by
  ext z
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same]
    rcases n with _ | n
    · simp
    · rw [(hasDerivAt_pow (n + 2) (0 : ℂ)).deriv]
      simp
  · rw [dslope_of_ne _ hz, slope_def_field]
    simp [pow_succ, mul_div_cancel_right₀ _ hz]

/-- For every `p : ℕ`, `divPowNormalized p (fun z ↦ z ^ p)` is the constant function `1`. -/
@[simp] theorem divPowNormalized_pow (p : ℕ) :
    divPowNormalized p (fun z : ℂ ↦ z ^ p) = fun _ ↦ 1 := by
  induction p with
  | zero => ext z; simp
  | succ p ih =>
    have hstep : divPowNormalized (p + 1) (fun z : ℂ ↦ z ^ (p + 1)) =
        divPowNormalized p (dslope (fun z : ℂ ↦ z ^ (p + 1)) 0) := rfl
    rw [hstep, dslope_pow_zero, ih]

/-- For every $f \in \mathcal{A}_p$, the divided-power quotient `divPowNormalized p f` vanishes
nowhere on `Metric.ball (0 : ℂ) 1`: `0` already has local multiplicity `p`, so any zero of
`divPowNormalized p f` at `z₀ ≠ 0` would produce a fiber of size at least `p + 1` via Rouché
local degree near `0` and the open mapping theorem near `z₀`. -/
theorem IsPValentNormalizedAnalytic.divPowNormalized_ne_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    divPowNormalized p f z ≠ 0 := by
  intro hg_zero
  have hn := hf.isNormalizedAnalyticOfOrder
  let g := divPowNormalized p f
  have hg0 : g 0 = 1 := divPowNormalized_at_zero hn
  have hz_ne : z ≠ 0 := fun h ↦ by subst h; exact one_ne_zero (hg0.symm.trans hg_zero)
  have hfz : f z = 0 := by rw [eq_pow_mul_divPowNormalized hn z, hg_zero, mul_zero]
  have hf0 : f 0 = 0 := hf.map_zero
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hf.differentiableOn.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    (differentiableOn_divPowNormalized isOpen_ball (mem_ball_self one_pos) p
      hf.differentiableOn).analyticOnNhd isOpen_ball
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- Step 1: `deriv f` is eventually nonzero on `𝓝[≠] 0`.
  have hderiv_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), deriv f w ≠ 0 := by
    rcases (hf_an 0 h0_mem).deriv.eventually_eq_zero_or_eventually_ne_zero with h0d | hned
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hf.one_le
      have h0d_eq : deriv f =ᶠ[𝓝 (0 : ℂ)] 0 := h0d
      have hiter : iteratedDeriv (1 + m) f 0 = 0 := by
        rw [Nat.add_comm 1 m, iteratedDeriv_succ', h0d_eq.iteratedDeriv_eq]
        simp
      have htc := hn.taylorCoeffZero_self
      rw [taylorCoeffZero_def, hiter, zero_div] at htc
      exact zero_ne_one htc
    · exact hned
  -- Step 2: `g` is eventually nonzero near `0`.
  have hg_ev : ∀ᶠ w in 𝓝 (0 : ℂ), g w ≠ 0 :=
    (hg_an 0 h0_mem).continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)
  -- Step 3: Pick a small closed disc around `0` disjoint from a neighborhood of `z`.
  have hall₀ : ∀ᶠ w in 𝓝 (0 : ℂ),
      w ∈ Metric.ball (0 : ℂ) 1 ∧ g w ≠ 0 ∧ (w ≠ 0 → deriv f w ≠ 0) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hg_ev, eventually_nhdsWithin_iff.mp hderiv_ev]
      with w h1 h2 h3
    exact ⟨h1, h2, fun hw ↦ h3 (by simpa using hw)⟩
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.eventually_nhds_iff.mp hall₀
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let r₀ : ℝ := min (ε₀ / 2) (‖z‖ / 3)
  have hr₀ : 0 < r₀ := lt_min (half_pos hε₀) (by positivity)
  have hr₀_lt_ε₀ : ∀ w ∈ closedBall (0 : ℂ) r₀, dist w 0 < ε₀ := fun w hw ↦
    (mem_closedBall.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  have hf_an_cb : AnalyticOnNhd ℂ f (closedBall 0 r₀) :=
    fun w hw ↦ hf_an w (hball₀ (hr₀_lt_ε₀ w hw)).1
  have hisol₀ : ∀ w ∈ closedBall (0 : ℂ) r₀, w ≠ 0 → f w ≠ f 0 := fun w hw hw0 ↦ by
    rw [hf0, eq_pow_mul_divPowNormalized hn w]
    exact mul_ne_zero (pow_ne_zero p hw0) (hball₀ (hr₀_lt_ε₀ w hw)).2.1
  have hderiv₀ : ∀ w ∈ ball (0 : ℂ) r₀, w ≠ 0 → deriv f w ≠ 0 := fun w hw hw0 ↦
    (hball₀ (hr₀_lt_ε₀ w (ball_subset_closedBall hw))).2.2 hw0
  obtain ⟨δ, hδ, hdeg⟩ := TauCeti.localDegree_card hr₀ hf_an_cb hisol₀ hderiv₀
  -- Compute `analyticOrderNatAt (fun ζ ↦ f ζ - f 0) 0 = p`.
  have hord : analyticOrderNatAt (fun ζ ↦ f ζ - f 0) 0 = p := by
    have heq_f : (fun ζ ↦ f ζ - f 0) = f := funext fun ζ ↦ by rw [hf0, sub_zero]
    rw [heq_f]
    have ha : analyticOrderAt f 0 = (p : ℕ∞) := by
      refine (hf_an 0 h0_mem).analyticOrderAt_eq_natCast.mpr ⟨g, hg_an 0 h0_mem, ?_, ?_⟩
      · rw [hg0]; exact one_ne_zero
      · exact Eventually.of_forall fun ζ ↦ by
          simp only [sub_zero, smul_eq_mul]
          exact eq_pow_mul_divPowNormalized hn ζ
    simp [analyticOrderNatAt, ha]
  -- Step 4: Use the open mapping theorem at `z`.
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  let r₁ : ℝ := min (ε₁ / 2) (‖z‖ / 3)
  have hr₁ : 0 < r₁ := lt_min (half_pos hε₁) (by positivity)
  have hr₁_sub : ball z r₁ ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦
    hball₁ ((mem_ball.mp hw).trans ((min_le_left _ _).trans_lt (half_lt_self hε₁)))
  rcases (hf_an z hz).eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · -- `f` cannot be eventually constant (`= 0`) near `z` on the connected disc `B(0, 1)`.
    have hconst0 : f =ᶠ[𝓝 z] 0 := hconst.mono fun w hw ↦ hw.trans hfz
    have hzero_on : Set.EqOn f 0 (Metric.ball 0 1) :=
      hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz hconst0
    have hev0 : f =ᶠ[𝓝 (0 : ℂ)] 0 := hzero_on.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_mem)
    have htc := hn.taylorCoeffZero_self
    rw [taylorCoeffZero_def, hev0.iteratedDeriv_eq] at htc
    simp at htc
  · -- `f '' ball z r₁` is a neighborhood of `f z = 0`.
    have himg : f '' ball z r₁ ∈ 𝓝 (0 : ℂ) := by
      rw [← hfz]
      exact hopen (Filter.image_mem_map (ball_mem_nhds z hr₁))
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp himg
    let ρ : ℝ := min (δ / 2) (ε₂ / 2)
    have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hε₂)
    let w : ℂ := (ρ : ℂ)
    have hw_ne : w ≠ f 0 := by
      rw [hf0]
      exact Complex.ofReal_ne_zero.mpr hρ.ne'
    have hw_norm : ‖w‖ = ρ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hw_δ : ‖w - f 0‖ < δ := by
      rw [hf0, sub_zero, hw_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hw_ε₂ : w ∈ ball (0 : ℂ) ε₂ := by
      rw [mem_ball_zero_iff, hw_norm]
      exact (min_le_right _ _).trans_lt (half_lt_self hε₂)
    obtain ⟨hfin₀, hncard₀, -⟩ := hdeg w hw_ne hw_δ
    obtain ⟨z₁, hz₁_ball, hfz₁⟩ := hball₂ hw_ε₂
    let S₀ : Set ℂ := {ζ ∈ ball (0 : ℂ) r₀ | f ζ = w}
    have hz₁_notMem : z₁ ∉ S₀ := by
      rintro ⟨hz₁_r₀, -⟩
      have h1 : ‖z₁‖ < ‖z‖ / 3 := (mem_ball_zero_iff.mp hz₁_r₀).trans_le (min_le_right _ _)
      have h2 : ‖z₁ - z‖ < ‖z‖ / 3 := by
        simpa [dist_eq_norm] using (mem_ball.mp hz₁_ball).trans_le (min_le_right _ _)
      have htri : ‖z‖ ≤ ‖z₁‖ + ‖z - z₁‖ := by
        simpa using norm_add_le z₁ (z - z₁)
      rw [norm_sub_rev] at h2
      linarith
    have hins_sub : insert z₁ S₀ ⊆ Metric.ball (0 : ℂ) 1 ∩ f ⁻¹' {w} := by
      intro ζ hζ
      rcases Set.mem_insert_iff.mp hζ with rfl | ⟨hζ_r₀, hζw⟩
      · exact ⟨hr₁_sub hz₁_ball, hfz₁⟩
      · exact ⟨(hball₀ (hr₀_lt_ε₀ ζ (ball_subset_closedBall hζ_r₀))).1, hζw⟩
    have hencard₀ : S₀.encard = (p : ℕ∞) := by
      rw [← hfin₀.cast_ncard_eq, hncard₀, hord]
    have hcard_le : (p : ℕ∞) + 1 ≤ (p : ℕ∞) := by
      calc (p : ℕ∞) + 1
          = S₀.encard + 1 := by rw [hencard₀]
        _ = (insert z₁ S₀).encard := (Set.encard_insert_of_notMem hz₁_notMem).symm
        _ ≤ (Metric.ball (0 : ℂ) 1 ∩ f ⁻¹' {w}).encard := Set.encard_le_encard hins_sub
        _ ≤ (p : ℕ∞) := hf.isPValentOn w
    norm_cast at hcard_le
    omega

/-- Every function $f \in \mathcal{A}_p$ vanishes nowhere on the punctured unit disc
`Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsPValentNormalizedAnalytic.ne_zero_of_ne_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : f z ≠ 0 := by
  rw [eq_pow_mul_divPowNormalized hf.isNormalizedAnalyticOfOrder z]
  exact mul_ne_zero (pow_ne_zero p hz0) (hf.divPowNormalized_ne_zero hz)

/-! ### Normalized logarithmic derivative of order `p` -/

/-- The `p`-th order normalized logarithmic derivative
`p + z * (divPowNormalized p f)'(z) / (divPowNormalized p f)(z)`, extending `z * f'(z) / f(z)`
holomorphically across `z = 0` for $f \in \mathcal{A}_p$. -/
@[expose] def logDerivOrder (p : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (p : ℂ) + z * deriv (divPowNormalized p f) z / divPowNormalized p f z

theorem logDerivOrder_def (p : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    logDerivOrder p f z =
      (p : ℂ) + z * deriv (divPowNormalized p f) z / divPowNormalized p f z := rfl

/-- At `z = 0`, `logDerivOrder p f 0 = p`. -/
@[simp] theorem logDerivOrder_zero (p : ℕ) (f : ℂ → ℂ) : logDerivOrder p f 0 = p := by
  simp [logDerivOrder_def]

/-- At `p = 1`, `logDerivOrder 1 f` coincides with `Complex.logDerivNormalized f`. -/
theorem logDerivOrder_one_eq_logDerivNormalized (f : ℂ → ℂ) :
    logDerivOrder 1 f = logDerivNormalized f := by
  ext z
  simp [logDerivOrder_def, logDerivNormalized_def, divPowNormalized_one_eq]

/-- Away from `0` on `Metric.ball (0 : ℂ) 1`, `logDerivOrder p f z = z * deriv f z / f z` when
`IsNormalizedAnalyticOfOrder p f` and `f z ≠ 0`. -/
theorem logDerivOrder_eq_mul_deriv_div {p : ℕ} {f : ℂ → ℂ} (hf : IsNormalizedAnalyticOfOrder p f)
    {z : ℂ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : z ≠ 0) (hfz : f z ≠ 0) :
    logDerivOrder p f z = z * deriv f z / f z := by
  rcases p with _ | p
  · simp [logDerivOrder_def]
  · have hdf : DifferentiableAt ℂ f z :=
      hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz_mem)
    have hpow_ne : z ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hz
    have hev : divPowNormalized (p + 1) f =ᶠ[𝓝 z] fun w ↦ f w / w ^ (p + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact divPowNormalized_eq_div hf hw
    have hd_quot : HasDerivAt (fun w ↦ f w / w ^ (p + 1))
        ((deriv f z * z ^ (p + 1) - f z * (((p + 1 : ℕ) : ℂ) * z ^ p)) / (z ^ (p + 1)) ^ 2) z :=
      hdf.hasDerivAt.fun_div (hasDerivAt_pow (p + 1) z) hpow_ne
    rw [logDerivOrder_def, hev.deriv_eq, hd_quot.deriv, divPowNormalized_eq_div hf hz]
    push_cast
    have hz_pow : z ^ (p + 1) = z * z ^ p := pow_succ' z p
    field_simp [hpow_ne, hfz]
    rw [hz_pow]
    ring

/-- `logDerivOrder p f` is complex differentiable on any open neighborhood `Ω` of `0` on which
`f` is complex differentiable and `divPowNormalized p f` vanishes nowhere. -/
theorem differentiableOn_logDerivOrder {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (p : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hne : ∀ z ∈ Ω, divPowNormalized p f z ≠ 0) :
    DifferentiableOn ℂ (logDerivOrder p f) Ω := by
  have hd := differentiableOn_divPowNormalized hΩ h0 p hf
  exact (differentiableOn_const (p : ℂ)).add ((differentiableOn_id.mul (hd.deriv hΩ)).div hd hne)

/-- Congruence of `logDerivOrder p` on any open neighborhood `Ω` of `0`. -/
theorem logDerivOrder_congr {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω) (p : ℕ)
    {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ Ω) :
    Set.EqOn (logDerivOrder p f₁) (logDerivOrder p f₂) Ω := fun z hz ↦ by
  have hd := divPowNormalized_congr hΩ h0 p heq
  rw [logDerivOrder_def, logDerivOrder_def, hd hz,
    (hd.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq]

/-- For every `p : ℕ`, `logDerivOrder p (fun w ↦ w ^ p) z = p`. -/
@[simp] theorem logDerivOrder_pow (p : ℕ) (z : ℂ) :
    logDerivOrder p (fun w : ℂ ↦ w ^ p) z = p := by
  rw [logDerivOrder_def, divPowNormalized_pow]
  simp

/-! ### Conic starlike classes -/

/-- The holomorphic conic starlike class $\mathcal{M}_p^{\mathrm{hol}}(\alpha, \beta)$ (without
assuming global $p$-valence): `1 ≤ p`, `1 < α`, `β ≤ 0`, `IsNormalizedAnalyticOfOrder p f`,
`divPowNormalized p f` vanishes nowhere on `Metric.ball (0 : ℂ) 1`, and
`Re(z f'(z) / f(z)) < β |z f'(z) / f(z) - p| + p α` throughout `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsConicStarlikeHol (p : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ 1 < α ∧ β ≤ 0 ∧ IsNormalizedAnalyticOfOrder p f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, divPowNormalized p f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α

theorem isConicStarlikeHol_def {p : ℕ} {α β : ℝ} {f : ℂ → ℂ} :
    IsConicStarlikeHol p α β f ↔
      1 ≤ p ∧ 1 < α ∧ β ≤ 0 ∧ IsNormalizedAnalyticOfOrder p f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, divPowNormalized p f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α :=
  Iff.rfl

@[simp, grind =] theorem isConicStarlikeHol_iff {p : ℕ} {α β : ℝ} {f : ℂ → ℂ} :
    IsConicStarlikeHol p α β f ↔
      1 ≤ p ∧ 1 < α ∧ β ≤ 0 ∧ IsNormalizedAnalyticOfOrder p f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, divPowNormalized p f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α :=
  Iff.rfl

/-- Every function in `IsConicStarlikeHol p α β` has `1 ≤ p`. -/
theorem IsConicStarlikeHol.one_le {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) : 1 ≤ p := hf.1

/-- Every function in `IsConicStarlikeHol p α β` has `1 < α`. -/
theorem IsConicStarlikeHol.one_lt_alpha {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) : 1 < α := hf.2.1

/-- Every function in `IsConicStarlikeHol p α β` has `β ≤ 0`. -/
theorem IsConicStarlikeHol.beta_nonpos {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) : β ≤ 0 := hf.2.2.1

/-- Every function in `IsConicStarlikeHol p α β` satisfies `IsNormalizedAnalyticOfOrder p`. -/
theorem IsConicStarlikeHol.isNormalizedAnalyticOfOrder {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) : IsNormalizedAnalyticOfOrder p f := hf.2.2.2.1

/-- Every function in `IsConicStarlikeHol p α β` has nonvanishing `divPowNormalized p f` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsConicStarlikeHol.divPowNormalized_ne_zero {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    divPowNormalized p f z ≠ 0 := hf.2.2.2.2.1 z hz

/-- Pointwise conic inequality on `Metric.ball (0 : ℂ) 1` for `f ∈ IsConicStarlikeHol p α β`. -/
theorem IsConicStarlikeHol.conic_bound {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α :=
  hf.2.2.2.2.2 z hz

/-- Half-plane consequence `Re(logDerivOrder p f z) < p * α` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsConicStarlikeHol p α β`. -/
theorem IsConicStarlikeHol.re_logDerivOrder_lt {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivOrder p f z).re < (p : ℝ) * α := by
  have hlt := hf.conic_bound hz
  have hnonpos : β * ‖logDerivOrder p f z - (p : ℂ)‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hf.beta_nonpos (norm_nonneg _)
  linarith

/-- Congruence of `IsConicStarlikeHol` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsConicStarlikeHol.congr {p : ℕ} {α β : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsConicStarlikeHol p α β f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsConicStarlikeHol p α β f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := divPowNormalized_congr isOpen_ball h0 p heq
  have hl := logDerivOrder_congr isOpen_ball h0 p heq
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.congr heq,
    fun z hz ↦ hd hz ▸ hf.2.2.2.2.1 z hz,
    fun z hz ↦ hl hz ▸ hf.2.2.2.2.2 z hz⟩

/-- The $p$-valent conic starlike class $\mathcal{M}_p(\alpha, \beta)$: functions in
$\mathcal{A}_p$ (`IsPValentNormalizedAnalytic p f`) with `1 < α`, `β ≤ 0`, and
`Re(z f'(z) / f(z)) < β |z f'(z) / f(z) - p| + p α` throughout `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsConicStarlike (p : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  1 < α ∧ β ≤ 0 ∧ IsPValentNormalizedAnalytic p f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α

theorem isConicStarlike_def {p : ℕ} {α β : ℝ} {f : ℂ → ℂ} :
    IsConicStarlike p α β f ↔
      1 < α ∧ β ≤ 0 ∧ IsPValentNormalizedAnalytic p f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α :=
  Iff.rfl

@[simp, grind =] theorem isConicStarlike_iff {p : ℕ} {α β : ℝ} {f : ℂ → ℂ} :
    IsConicStarlike p α β f ↔
      1 < α ∧ β ≤ 0 ∧ IsPValentNormalizedAnalytic p f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α :=
  Iff.rfl

/-- Every function in `IsConicStarlike p α β` has `1 < α`. -/
theorem IsConicStarlike.one_lt_alpha {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlike p α β f) : 1 < α := hf.1

/-- Every function in `IsConicStarlike p α β` has `β ≤ 0`. -/
theorem IsConicStarlike.beta_nonpos {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlike p α β f) : β ≤ 0 := hf.2.1

/-- Every function in `IsConicStarlike p α β` belongs to `IsPValentNormalizedAnalytic p`. -/
theorem IsConicStarlike.isPValentNormalizedAnalytic {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlike p α β f) : IsPValentNormalizedAnalytic p f := hf.2.2.1

/-- Pointwise conic inequality on `Metric.ball (0 : ℂ) 1` for `f ∈ IsConicStarlike p α β`. -/
theorem IsConicStarlike.conic_bound {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlike p α β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivOrder p f z).re < β * ‖logDerivOrder p f z - (p : ℂ)‖ + (p : ℝ) * α :=
  hf.2.2.2 z hz

/-- Every $p$-valent conic starlike function belongs to `IsConicStarlikeHol`, since $p$-valence
forces `divPowNormalized p f` to vanish nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem IsConicStarlike.toHol {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlike p α β f) : IsConicStarlikeHol p α β f :=
  ⟨hf.isPValentNormalizedAnalytic.one_le, hf.one_lt_alpha, hf.beta_nonpos,
    hf.isPValentNormalizedAnalytic.isNormalizedAnalyticOfOrder,
    fun _ hz ↦ hf.isPValentNormalizedAnalytic.divPowNormalized_ne_zero hz, hf.2.2.2⟩

/-- Equivalence `IsConicStarlike p α β f ↔ IsConicStarlikeHol p α β f ∧ IsPValentOn p f (ball 0 1)`.
-/
theorem isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn {p : ℕ} {α β : ℝ} {f : ℂ → ℂ} :
    IsConicStarlike p α β f ↔
      IsConicStarlikeHol p α β f ∧ IsPValentOn p f (Metric.ball 0 1) :=
  ⟨fun hf ↦ ⟨hf.toHol, hf.2.2.1.isPValentOn⟩,
    fun ⟨hhol, hpval⟩ ↦ ⟨hhol.2.1, hhol.2.2.1, ⟨hhol.1, hhol.2.2.2.1, hpval⟩, hhol.2.2.2.2.2⟩⟩

/-- Half-plane consequence `Re(logDerivOrder p f z) < p * α` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsConicStarlike p α β`. -/
theorem IsConicStarlike.re_logDerivOrder_lt {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsConicStarlike p α β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivOrder p f z).re < (p : ℝ) * α :=
  hf.toHol.re_logDerivOrder_lt hz

/-- Congruence of `IsConicStarlike` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsConicStarlike.congr {p : ℕ} {α β : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsConicStarlike p α β f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsConicStarlike p α β f₂ := by
  rw [isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn] at hf ⊢
  exact ⟨hf.1.congr heq, hf.2.congr heq⟩

/-- Positive witness: for all `1 ≤ p`, `1 < α`, and `β ≤ 0`, the monomial `z ↦ z ^ p` belongs to
`IsConicStarlike p α β`. -/
theorem isConicStarlike_pow {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) :
    IsConicStarlike p α β (fun z : ℂ ↦ z ^ p) := by
  refine ⟨hα, hβ, isPValentNormalizedAnalytic_pow hp, fun z _ ↦ ?_⟩
  rw [logDerivOrder_pow, sub_self, norm_zero, mul_zero, zero_add, natCast_re]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  nlinarith

/-- Negative witness: no constant function belongs to `IsConicStarlike p α β`. -/
theorem not_isConicStarlike_const (p : ℕ) (α β : ℝ) (c : ℂ) :
    ¬ IsConicStarlike p α β (fun _ ↦ c) := by
  intro hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hf.2.2.1.one_le
  have htc := hf.2.2.1.isNormalizedAnalyticOfOrder.taylorCoeffZero_self
  rw [taylorCoeffZero_def, Nat.add_comm 1 m, iteratedDeriv_succ'] at htc
  simp at htc

/-- Negative witness: `z ↦ z + 2 * z ^ 2` does not belong to `IsConicStarlikeHol p α β` for any
`p : ℕ` and `α, β : ℝ`. -/
theorem not_isConicStarlikeHol_add_two_mul_sq (p : ℕ) (α β : ℝ) :
    ¬ IsConicStarlikeHol p α β (fun z : ℂ ↦ z + 2 * z ^ 2) := by
  intro hf
  let g : ℂ → ℂ := fun z ↦ z + 2 * z ^ 2
  have hg1 : deriv g 0 = 1 := by
    have hd : HasDerivAt g (1 + 2 * ((2 : ℕ) * (0 : ℂ) ^ 1)) 0 :=
      (hasDerivAt_id' (0 : ℂ)).add ((hasDerivAt_pow 2 (0 : ℂ)).const_mul 2)
    simpa using hd.deriv
  rcases p with _ | _ | p
  · exact Nat.not_succ_le_zero 0 hf.1
  · have hne := hf.2.2.2.2.1 (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    rw [divPowNormalized_one_eq, dslope_of_ne _ (by norm_num), slope_def_field] at hne
    exact hne (by ring)
  · have h0 := hf.2.2.2.1.taylorCoeffZero_eq_zero (k := 1) (by omega)
    rw [taylorCoeffZero_one, hg1] at h0
    exact one_ne_zero h0

/-! ### Conic target-domain geometry -/

/-- Focus-directrix eccentricity characterization of the conic domain when `β < 0`:
`Re(w) < β * ‖w - p‖ + p * α` holds if and only if `0 < Re(p * α - w)` and the ratio of the
distance `‖w - p‖` to the focus `p` over the distance `Re(p * α - w)` to the directrix
`Re(w) = p * α` is strictly less than `(-β)⁻¹`. -/
theorem inConicDomain_iff_div_lt {p : ℕ} {α β : ℝ} (hβ : β < 0) {w : ℂ} :
    w.re < β * ‖w - (p : ℂ)‖ + (p : ℝ) * α ↔
      0 < ((p : ℝ) * α - w).re ∧
        ‖w - (p : ℂ)‖ / ((p : ℝ) * α - w).re < (-β)⁻¹ := by
  have hre : ((p : ℝ) * α - w).re = (p : ℝ) * α - w.re := by simp
  rw [hre]
  have hnegβ : 0 < -β := neg_pos.mpr hβ
  refine ⟨fun h ↦ ?_, fun ⟨hd, hdiv⟩ ↦ ?_⟩
  · have hnonpos : β * ‖w - (p : ℂ)‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hβ.le (norm_nonneg _)
    have hd : 0 < (p : ℝ) * α - w.re := by linarith
    refine ⟨hd, ?_⟩
    rw [div_lt_iff₀ hd, inv_mul_eq_div, lt_div_iff₀ hnegβ]
    linarith
  · rw [div_lt_iff₀ hd, inv_mul_eq_div, lt_div_iff₀ hnegβ] at hdiv
    linarith

/-- For every `p : ℕ`, `α : ℝ`, and `β ≤ 0`, the conic target domain
`{w : ℂ | w.re < β * ‖w - p‖ + p * α}` is a convex subset of `ℂ`. -/
theorem convex_conicDomain {p : ℕ} {α β : ℝ} (hβ : β ≤ 0) :
    Convex ℝ {w : ℂ | w.re < β * ‖w - (p : ℂ)‖ + (p : ℝ) * α} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
  have hsub : (a • w₁ + b • w₂) - (p : ℂ) = a • (w₁ - (p : ℂ)) + b • (w₂ - (p : ℂ)) := by
    calc (a • w₁ + b • w₂) - (p : ℂ)
        = (a • w₁ + b • w₂) - (a + b) • (p : ℂ) := by rw [hab, one_smul]
      _ = a • (w₁ - (p : ℂ)) + b • (w₂ - (p : ℂ)) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hnorm : ‖(a • w₁ + b • w₂) - (p : ℂ)‖ ≤ a * ‖w₁ - (p : ℂ)‖ + b * ‖w₂ - (p : ℂ)‖ := by
    rw [hsub]
    calc ‖a • (w₁ - (p : ℂ)) + b • (w₂ - (p : ℂ))‖
        ≤ ‖a • (w₁ - (p : ℂ))‖ + ‖b • (w₂ - (p : ℂ))‖ := norm_add_le _ _
      _ = a * ‖w₁ - (p : ℂ)‖ + b * ‖w₂ - (p : ℂ)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hβ_norm : β * (a * ‖w₁ - (p : ℂ)‖ + b * ‖w₂ - (p : ℂ)‖) ≤
      β * ‖(a • w₁ + b • w₂) - (p : ℂ)‖ :=
    mul_le_mul_of_nonpos_left hnorm hβ
  have hre : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp
  rw [hre]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hw₂
  · have h1 : a * w₁.re < a * (β * ‖w₁ - (p : ℂ)‖ + (p : ℝ) * α) :=
      mul_lt_mul_of_pos_left hw₁ hapos
    have h2 : b * w₂.re ≤ b * (β * ‖w₂ - (p : ℂ)‖ + (p : ℝ) * α) :=
      mul_le_mul_of_nonneg_left hw₂.le hb
    have hsum_pa : a * ((p : ℝ) * α) + b * ((p : ℝ) * α) = (p : ℝ) * α := by
      linear_combination (p : ℝ) * α * hab
    linarith

/-! ### Coefficient univalence criterion at `p = 1` -/

/-- Noshiro–Warschawski coefficient univalence criterion: if $f(z) = z + \sum_{k=2}^\infty a_k z^k$
is holomorphic on `Metric.ball (0 : ℂ) 1` and satisfies $\sum_{k=2}^\infty k |a_k| < 1$, then
$\mathrm{Re}(f'(z)) > 0$ on `Metric.ball (0 : ℂ) 1`, hence `f` is univalent and belongs to
`IsPValentNormalizedAnalytic 1`. -/
theorem isPValentNormalizedAnalytic_one_of_sum_mul_norm_lt_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder 1 f)
    (hsum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖))
    (hlt : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖) < 1) :
    IsPValentNormalizedAnalytic 1 f := by
  refine ⟨le_rfl, hf, isPValentOn_one_iff_injOn.mpr ?_⟩
  refine (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ ?_
  rw [one_mul, RCLike.re_to_complex]
  have hfp := hasFPowerSeriesOnBall_taylorCoeffZero hf.differentiableOn
  have hz_enorm : ‖z‖ₑ < 1 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [eNorm_eq_nnNorm]
    exact_mod_cast hz1
  have hderiv_eq : deriv f z =
      ∑' n : ℕ, (n.descFactorial 1 : ℂ) * taylorCoeffZero f n * z ^ (n - 1) := by
    simpa only [iteratedDeriv_one] using
      hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_enorm 1
  let term : ℕ → ℂ := fun n ↦ (n.descFactorial 1 : ℂ) * taylorCoeffZero f n * z ^ (n - 1)
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hbound : ∀ k : ℕ, ‖term (k + 2)‖ ≤ ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖ := by
    intro k
    have hpow : ‖z‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_le
    simp only [term, Nat.descFactorial_one, norm_mul, norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hpow
  have hsum_tail_norm : Summable (fun k : ℕ ↦ ‖term (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum
  have hsum_full : Summable term :=
    (summable_nat_add_iff 2).mp hsum_tail_norm.of_norm
  have hsplit := hsum_full.sum_add_tsum_nat_add 2
  have hinit : ∑ i ∈ Finset.range 2, term i = 1 := by
    simp [Finset.sum_range_succ, term, hf.taylorCoeffZero_self]
  have hsub_one : deriv f z - 1 = ∑' k : ℕ, term (k + 2) := by
    rw [hderiv_eq, ← hsplit, hinit, add_sub_cancel_left]
  have hnorm_sub : ‖deriv f z - 1‖ < 1 := by
    rw [hsub_one]
    calc ‖∑' k : ℕ, term (k + 2)‖
        ≤ ∑' k : ℕ, ‖term (k + 2)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖ :=
          hsum_tail_norm.tsum_le_tsum hbound hsum
      _ < 1 := hlt
  have hre_sub : 1 - (deriv f z).re ≤ ‖deriv f z - 1‖ := by
    have h1 : ((1 : ℂ) - deriv f z).re ≤ ‖(1 : ℂ) - deriv f z‖ := re_le_norm _
    simpa [norm_sub_rev] using h1
  linarith

end Papers.arxiv_1811_10294
