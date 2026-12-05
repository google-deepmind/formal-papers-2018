module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.BinomialMoments
public import Papers.arxiv_1810_12791.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L^p$-Almost-Periodicity with Invariant Pairs of Measures

Formalizes Section 6 (Part 1: Lemma 6.1 `\label{lemma:probsampMeasure}`, Definitions 6.2–6.4, and
Theorem 6.5 `\label{thm:plainAPwMeasures}`) of Thomas F. Bloom and Olof Sisask, *"Logarithmic
bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- Group convolution `mulConvFin` ($(f * g)(x) = \sum_y f(y) g(y^{-1} x)$) on arbitrary groups $G$,
  together with finite-support formulas for $\mu_A * 1_L$ and $\mu_{\mathbf{a}} * 1_L$.
- Empirical $L^{2m}(\mu)$ random sampling moment bound (`almostPeriodicity_randomSample`)
  for $\mu_{\mathbf{a}} * 1_L$ on arbitrary discrete groups $G$ and arbitrary measures $\mu$ via
  Mathlib's `MeasureTheory.eLpNorm`.
- Left translation operators `translateFn` ($\tau_t f(x) = f(t x)$) on functions and
  `translateMeasure` ($\tau_t \mu(X) = \mu(t X)$) on measures on arbitrary discrete groups, together
  with the change-of-variables identities `eLpNorm_translateMeasure` and
  `normMeasLP_translateMeasure` ($\|\tau_t f\|_{L^p(\mu)} = \|f\|_{L^p(\tau_{t^{-1}} \mu)}$).
- Measure domination `IsMeasureLe` ($\nu \le \mu$), `IsMeasureLe.measure_le`, monotonicity of
  discrete $L^p(\mu)$ norms, and the $L^p(\mu)$–$L^\infty$ bound.
- $S$-invariant pairs of measures `IsSetInvariantPair` and `IsAddSetInvariantPair`, quotient sets
  `invMulFinset` ($S^{-1} S$), iterated product sets `powFinset` ($U^n$), and iterated sumsets
  `addPowFinset` ($n U$).
- The invariant-measure $L^{2m}$-almost-periodicity theorem (`almostPeriodicity_invariantMeasure`)
  for $\mu_A * 1_L$ on arbitrary discrete groups and arbitrary measures $(\nu, \mu)$, together with
  the finite-group `normMeasLP` corollary (`almostPeriodicity_invariantMeasure_finite`).

## Main declarations

- `Papers.arxiv_1810_12791.mulConvFin`,
  `Papers.arxiv_1810_12791.mulConvFin_normMeasFn_eq`,
  `Papers.arxiv_1810_12791.mulConvFin_empiricalTupleFn_eq`,
  `Papers.arxiv_1810_12791.mulConvFin_eq_mulConv`.
- `Papers.arxiv_1810_12791.eLpNorm_eq_ofReal_normMeasLP`,
  `Papers.arxiv_1810_12791.almostPeriodicity_randomSample`.
- `Papers.arxiv_1810_12791.translateFn`, `Papers.arxiv_1810_12791.addTranslateFn`,
  `Papers.arxiv_1810_12791.translateMeasure`, `Papers.arxiv_1810_12791.addTranslateMeasure`,
  `Papers.arxiv_1810_12791.eLpNorm_translateMeasure`,
  `Papers.arxiv_1810_12791.normMeasLP_translateMeasure`.
- `Papers.arxiv_1810_12791.IsMeasureLe`, `Papers.arxiv_1810_12791.IsMeasureLe.measure_le`,
  `Papers.arxiv_1810_12791.normMeasLP_mono_measure`,
  `Papers.arxiv_1810_12791.normMeasLP_le_finSupNorm_mul_l1`.
- `Papers.arxiv_1810_12791.IsSetInvariantPair`, `Papers.arxiv_1810_12791.IsAddSetInvariantPair`,
  `Papers.arxiv_1810_12791.invMulFinset`, `Papers.arxiv_1810_12791.powFinset`,
  `Papers.arxiv_1810_12791.addPowFinset`.
- `Papers.arxiv_1810_12791.almostPeriodicity_invariantMeasure`,
  `Papers.arxiv_1810_12791.almostPeriodicity_invariantMeasure_finite`.

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Section 6):
- Convolution setup (line 509): `mulConvFin`.
- Lemma 6.1 (`\label{lemma:probsampMeasure}`, lines 515–520): `almostPeriodicity_randomSample`.
- Definition 6.2 (lines 524–529): `translateFn`, `addTranslateFn`, `translateMeasure`,
  `addTranslateMeasure`, `eLpNorm_translateMeasure`, `normMeasLP_translateMeasure`.
- Definition 6.3 (lines 531–535): `IsMeasureLe`, `IsMeasureLe.measure_le`,
  `normMeasLP_mono_measure`, `normMeasLP_le_finSupNorm_mul_l1`.
- Definition 6.4 (lines 537–539): `IsSetInvariantPair`, `IsAddSetInvariantPair`.
- Theorem 6.5 (`\label{thm:plainAPwMeasures}`, lines 546–590): `invMulFinset`, `powFinset`,
  `addPowFinset`, `almostPeriodicity_invariantMeasure`, `almostPeriodicity_invariantMeasure_finite`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Group convolution on arbitrary discrete groups -/

section Convolution

/-- Multiplicative convolution $(f * g)(x) = \sum_{y \in G} f(y)\,g(y^{-1} x)$ on an arbitrary
group $G$. -/
noncomputable def mulConvFin {G : Type*} [Group G] (f g : G → ℝ) (x : G) : ℝ :=
  ∑' y : G, f y * g (y⁻¹ * x)

/-- Definitional unfolding of `mulConvFin`. -/
theorem mulConvFin_def {G : Type*} [Group G] (f g : G → ℝ) (x : G) :
    mulConvFin f g x = ∑' y : G, f y * g (y⁻¹ * x) := rfl

/-- Evaluation of $\mu_A * 1_L$ on an arbitrary group $G$. -/
theorem mulConvFin_normMeasFn_eq {G : Type*} [Group G] (A L : Finset G) (x : G) :
    mulConvFin (normMeasFn A) (indFn L) x = 𝔼 y ∈ A, indFn L (y⁻¹ * x) := by
  rw [mulConvFin_def]
  have hsupp : ∀ y : G, y ∉ A → normMeasFn A y * indFn L (y⁻¹ * x) = 0 := fun y hy ↦ by
    rw [normMeasFn_def, indFn_of_notMem hy, zero_div, zero_mul]
  rw [tsum_eq_sum hsupp, Finset.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [normMeasFn_def, indFn_of_mem hy]
  ring

/-- Evaluation of $\mu_{\mathbf{a}} * 1_L$ on an arbitrary group $G$. -/
theorem mulConvFin_empiricalTupleFn_eq {G : Type*} [Group G] {k : ℕ} (a : Fin k → G)
    (L : Finset G) (x : G) :
    mulConvFin (empiricalTupleFn a) (indFn L) x =
      (1 / (k : ℝ)) * ∑ j : Fin k, indFn L ((a j)⁻¹ * x) := by
  classical
  let S : Finset G := Finset.univ.image a
  have hsupp : ∀ y : G, y ∉ S → empiricalTupleFn a y * indFn L (y⁻¹ * x) = 0 := fun y hy ↦ by
    have hne : ∀ j : Fin k, y ≠ a j := fun j heq ↦
      hy (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
    simp [empiricalTupleFn_def, hne]
  rw [mulConvFin_def, tsum_eq_sum hsupp]
  have h1 : ∀ y : G, empiricalTupleFn a y * indFn L (y⁻¹ * x) =
      (1 / (k : ℝ)) * ∑ j : Fin k, (if y = a j then 1 else 0) * indFn L (y⁻¹ * x) := fun y ↦ by
    rw [empiricalTupleFn_def, mul_assoc, Finset.sum_mul]
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ y ∈ S, (if y = a j then (1 : ℝ) else 0) * indFn L (y⁻¹ * x) =
      if y = a j then indFn L ((a j)⁻¹ * x) else 0 := fun y _ ↦ by
    split_ifs with hy
    · subst hy; ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  exact ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot (Finset.mem_image_of_mem a (Finset.mem_univ j)))

/-- On a finite group, `mulConvFin` agrees with `mulConv`. -/
theorem mulConvFin_eq_mulConv {G : Type*} [Group G] [Fintype G] (f g : G → ℝ) (x : G) :
    mulConvFin f g x = mulConv f g x := by
  rw [mulConvFin_def, mulConv_def, tsum_eq_sum fun y hy ↦ False.elim (hy (Finset.mem_univ y))]

/-- Outside the product set $A \cdot L$, $\mu_A * 1_L$ vanishes identically. -/
theorem mulConvFin_normMeasFn_eq_zero_of_notMem {G : Type*} [Group G] {A L : Finset G} {x : G}
    (hx : by classical exact x ∉ A * L) :
    mulConvFin (normMeasFn A) (indFn L) x = 0 := by
  classical
  rw [mulConvFin_normMeasFn_eq, Finset.expect_eq_sum_div_card]
  have hzero : ∀ y ∈ A, indFn L (y⁻¹ * x) = 0 := fun y hy ↦ by
    apply indFn_of_notMem
    intro hL
    apply hx
    rw [Finset.mem_mul]
    exact ⟨y, hy, y⁻¹ * x, hL, mul_inv_cancel_left y x⟩
  rw [Finset.sum_eq_zero hzero, zero_div]

/-- For a tuple $\mathbf{a}$ taking values in $A$, $\mu_{\mathbf{a}} * 1_L$ vanishes outside
$A \cdot L$. -/
theorem mulConvFin_empiricalTupleFn_eq_zero_of_notMem {G : Type*} [Group G] {A L : Finset G}
    {k : ℕ} {a : Fin k → G} (ha : ∀ j, a j ∈ A) {x : G}
    (hx : by classical exact x ∉ A * L) :
    mulConvFin (empiricalTupleFn a) (indFn L) x = 0 := by
  classical
  rw [mulConvFin_empiricalTupleFn_eq]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)), indFn L ((a j)⁻¹ * x) = 0 := fun j _ ↦ by
    apply indFn_of_notMem
    intro hL
    apply hx
    rw [Finset.mem_mul]
    exact ⟨a j, ha j, (a j)⁻¹ * x, hL, mul_inv_cancel_left (a j) x⟩
  rw [Finset.sum_eq_zero hzero, mul_zero]

end Convolution

/-! ### Translation operators on functions and measures (Definition 6.2) -/

section Translations

/-- Left translation $\tau_t f(x) = f(t x)$ of a function $f : G \to \alpha$ by $t \in G$. -/
def translateFn {G α : Type*} [Mul G] (t : G) (f : G → α) (x : G) : α := f (t * x)

/-- Definitional unfolding of `translateFn`. -/
theorem translateFn_def {G α : Type*} [Mul G] (t : G) (f : G → α) (x : G) :
    translateFn t f x = f (t * x) := rfl

@[simp, grind =]
theorem translateFn_apply {G α : Type*} [Mul G] (t : G) (f : G → α) (x : G) :
    translateFn t f x = f (t * x) := rfl

@[simp, grind =]
theorem translateFn_one {G α : Type*} [Monoid G] (f : G → α) : translateFn (1 : G) f = f := by
  ext x; simp [translateFn]

@[simp, grind =]
theorem translateFn_mul {G α : Type*} [Semigroup G] (s t : G) (f : G → α) :
    translateFn (s * t) f = translateFn t (translateFn s f) := by
  ext x; simp [translateFn, mul_assoc]

/-- Left translation $\tau_t \mu(X) = \mu(t X)$ of a measure $\mu$ on $G$, defined as the comap
of $\mu$ along left multiplication $x \mapsto t x$. -/
noncomputable def translateMeasure {G : Type*} [Mul G] [MeasurableSpace G] (t : G)
    (μ : Measure G) : Measure G := μ.comap (fun x ↦ t * x)

/-- Definitional unfolding of `translateMeasure`. -/
theorem translateMeasure_def {G : Type*} [Mul G] [MeasurableSpace G] (t : G) (μ : Measure G) :
    translateMeasure t μ = μ.comap (fun x ↦ t * x) := rfl

/-- Evaluation of `translateMeasure t μ` on measurable sets in a discrete group. -/
theorem translateMeasure_apply {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (t : G) (μ : Measure G) {X : Set G} (hX : MeasurableSet X) :
    translateMeasure t μ X = μ ((fun x ↦ t * x) '' X) :=
  Measure.comap_apply (fun x ↦ t * x) (mul_right_injective t)
    (fun _ _ ↦ MeasurableSet.of_discrete) μ hX

@[simp, grind =]
theorem translateMeasure_singleton {G : Type*} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (t x : G) (μ : Measure G) :
    translateMeasure t μ {x} = μ {t * x} := by
  rw [translateMeasure_apply t μ (measurableSet_singleton x), Set.image_singleton]

@[simp, grind =]
theorem translateMeasure_one {G : Type*} [Monoid G] [MeasurableSpace G] (μ : Measure G) :
    translateMeasure (1 : G) μ = μ := by simp [translateMeasure]

/-- Composition of measure translations: $\tau_{s t} \mu = \tau_t (\tau_s \mu)$. -/
theorem translateMeasure_mul {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (s t : G) (μ : Measure G) :
    translateMeasure (s * t) μ = translateMeasure t (translateMeasure s μ) := by
  ext X hX
  rw [translateMeasure_apply (s * t) μ hX, translateMeasure_apply t _ hX,
    translateMeasure_apply s μ MeasurableSet.of_discrete, ← Set.image_comp]
  congr 1; ext x; simp [mul_assoc]

/-- Change-of-variables identity $\|\tau_t f\|_{L^p(\mu)} = \|f\|_{L^p(\tau_{t^{-1}} \mu)}$ on an
arbitrary discrete group. -/
theorem eLpNorm_translateMeasure {G E : Type*} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] [TopologicalSpace E] [ContinuousENorm E] (t : G) (f : G → E)
    (μ : Measure G) {p : ℝ≥0∞} :
    eLpNorm (translateFn t f) p μ = eLpNorm f p (translateMeasure t⁻¹ μ) := by
  let e : G ≃ᵐ G :=
    { toFun := fun x ↦ t * x
      invFun := fun x ↦ t⁻¹ * x
      left_inv := fun x ↦ inv_mul_cancel_left t x
      right_inv := fun x ↦ mul_inv_cancel_left t x
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hmap : translateMeasure t⁻¹ μ = Measure.map e μ := by
    rw [← e.comap_symm, translateMeasure_def]
    rfl
  rw [hmap, e.measurableEmbedding.eLpNorm_map_measure]
  rfl

/-- Change-of-variables identity $\|\tau_t f\|_{L^p(\mu)} = \|f\|_{L^p(\tau_{t^{-1}} \mu)}$ on a
finite discrete group. -/
theorem normMeasLP_translateMeasure {G E : Type*} [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup E] (t : G) (f : G → E) (μ : Measure G)
    (p : ℝ) :
    normMeasLP (translateFn t f) μ p = normMeasLP f (translateMeasure t⁻¹ μ) p := by
  let _ : DiscreteMeasurableSpace G := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  simp only [normMeasLP_def, translateFn_apply, translateMeasure_singleton]
  congr 1; refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun x ↦ ?_; simp [Equiv.coe_mulLeft]

end Translations

/-! ### Measure domination and $L^p(\mu)$ inequalities (Definition 6.3) -/

section MeasureOrder

/-- Pointwise set domination $\nu \le \mu$ on measurable subsets of $G$. -/
def IsMeasureLe {G : Type*} [MeasurableSpace G] (ν μ : Measure G) : Prop :=
  ∀ X : Set G, MeasurableSet X → ν X ≤ μ X

/-- Definitional unfolding of `IsMeasureLe`. -/
theorem isMeasureLe_def {G : Type*} [MeasurableSpace G] (ν μ : Measure G) :
    IsMeasureLe ν μ = ∀ X : Set G, MeasurableSet X → ν X ≤ μ X := rfl

theorem IsMeasureLe.measure_le {G : Type*} [MeasurableSpace G] {ν μ : Measure G}
    (hνμ : IsMeasureLe ν μ) : ν ≤ μ :=
  Measure.le_iff.mpr hνμ

theorem IsMeasureLe.refl {G : Type*} [MeasurableSpace G] (μ : Measure G) : IsMeasureLe μ μ :=
  fun _ _ ↦ le_rfl

theorem IsMeasureLe.trans {G : Type*} [MeasurableSpace G] {ν₁ ν₂ ν₃ : Measure G}
    (h12 : IsMeasureLe ν₁ ν₂) (h23 : IsMeasureLe ν₂ ν₃) : IsMeasureLe ν₁ ν₃ :=
  fun X hX ↦ (h12 X hX).trans (h23 X hX)

theorem IsMeasureLe.singleton_le {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    {ν μ : Measure G} (hνμ : IsMeasureLe ν μ) (x : G) : ν {x} ≤ μ {x} :=
  hνμ {x} (measurableSet_singleton x)

/-- Monotonicity of discrete $L^p(\mu)$ norms under measure domination $\nu \le \mu$. -/
theorem normMeasLP_mono_measure {G E : Type*} [MeasurableSpace G] [Fintype G]
    [MeasurableSingletonClass G] [NormedAddCommGroup E] {ν μ : Measure G} [IsFiniteMeasure μ]
    (hνμ : IsMeasureLe ν μ) (f : G → E) {p : ℝ} (hp : 0 < p) :
    normMeasLP f ν p ≤ normMeasLP f μ p := by
  simp only [normMeasLP_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top μ {x}) (hνμ.singleton_le x))
      (Real.rpow_nonneg (norm_nonneg _) _))
    (inv_nonneg.mpr hp.le)

/-- Upper bound $\|f\|_{L^p(\mu)} \le \|f\|_\infty \cdot \mu(G)^{1/p}$ for $p > 0$. -/
theorem normMeasLP_le_finSupNorm_mul_l1 {G E : Type*} [MeasurableSpace G] [Fintype G]
    [MeasurableSingletonClass G] [NormedAddCommGroup E] (f : G → E) (μ : Measure G)
    [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) :
    normMeasLP f μ p ≤ finSupNorm f * (μ Set.univ).toReal ^ p⁻¹ := by
  have huniv : (μ Set.univ).toReal = ∑ x : G, (μ {x}).toReal := by
    have hsum : μ Set.univ = ∑ x : G, μ {x} := by
      simp [sum_measure_singleton (s := (Finset.univ : Finset G)) (μ := μ)]
    rw [hsum, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x})]
  rw [huniv, normMeasLP_def]
  calc (∑ x : G, (μ {x}).toReal * ‖f x‖ ^ p) ^ p⁻¹
      ≤ (∑ x : G, (μ {x}).toReal * (finSupNorm f) ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg (norm_nonneg _) _))
          (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (norm_apply_le_finSupNorm f x) hp.le)
            ENNReal.toReal_nonneg)
          (inv_nonneg.mpr hp.le)
    _ = (∑ x : G, (μ {x}).toReal) ^ p⁻¹ * ((finSupNorm f) ^ p) ^ p⁻¹ := by
        rw [← Finset.sum_mul, Real.mul_rpow
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (Real.rpow_nonneg (finSupNorm_nonneg f) _)]
    _ = finSupNorm f * (∑ x : G, (μ {x}).toReal) ^ p⁻¹ := by
        rw [← Real.rpow_mul (finSupNorm_nonneg f), mul_inv_cancel₀ hp.ne', Real.rpow_one, mul_comm]

end MeasureOrder

/-! ### Invariant pairs of measures, quotient sets, and product powers (Definition 6.4) -/

section InvariantPairs

/-- A pair of measures $(\nu, \mu)$ on $G$ is $S$-invariant if $\tau_t \nu \le \mu$ for all
$t \in S$. -/
def IsSetInvariantPair {G : Type*} [Mul G] [MeasurableSpace G] (S : Set G)
    (ν μ : Measure G) : Prop :=
  ∀ t ∈ S, IsMeasureLe (translateMeasure t ν) μ

/-- Definitional unfolding of `IsSetInvariantPair`. -/
theorem isSetInvariantPair_def {G : Type*} [Mul G] [MeasurableSpace G] (S : Set G)
    (ν μ : Measure G) :
    IsSetInvariantPair S ν μ = ∀ t ∈ S, IsMeasureLe (translateMeasure t ν) μ := rfl

/-- Additive left translation $\tau_t f(x) = f(t + x)$ of a function $f : G \to \alpha$ by
$t \in G$. -/
def addTranslateFn {G α : Type*} [Add G] (t : G) (f : G → α) (x : G) : α := f (t + x)

/-- Definitional unfolding of `addTranslateFn`. -/
theorem addTranslateFn_def {G α : Type*} [Add G] (t : G) (f : G → α) (x : G) :
    addTranslateFn t f x = f (t + x) := rfl

@[simp, grind =]
theorem addTranslateFn_apply {G α : Type*} [Add G] (t : G) (f : G → α) (x : G) :
    addTranslateFn t f x = f (t + x) := rfl

/-- Additive left translation $\tau_t \mu(X) = \mu(t + X)$ of a measure $\mu$ on an additive
group $G$, defined as the comap of $\mu$ along $x \mapsto t + x$. -/
noncomputable def addTranslateMeasure {G : Type*} [Add G] [MeasurableSpace G] (t : G)
    (μ : Measure G) : Measure G := μ.comap (fun x ↦ t + x)

/-- Definitional unfolding of `addTranslateMeasure`. -/
theorem addTranslateMeasure_def {G : Type*} [Add G] [MeasurableSpace G] (t : G) (μ : Measure G) :
    addTranslateMeasure t μ = μ.comap (fun x ↦ t + x) := rfl

/-- A pair of measures $(\nu, \mu)$ on an additive group $G$ is $S$-invariant if
$\tau_t \nu \le \mu$ for all $t \in S$. -/
def IsAddSetInvariantPair {G : Type*} [Add G] [MeasurableSpace G] (S : Set G)
    (ν μ : Measure G) : Prop :=
  ∀ t ∈ S, IsMeasureLe (addTranslateMeasure t ν) μ

/-- Definitional unfolding of `IsAddSetInvariantPair`. -/
theorem isAddSetInvariantPair_def {G : Type*} [Add G] [MeasurableSpace G] (S : Set G)
    (ν μ : Measure G) :
    IsAddSetInvariantPair S ν μ = ∀ t ∈ S, IsMeasureLe (addTranslateMeasure t ν) μ := rfl

/-- The quotient set $S^{-1} S = \{s_1^{-1} s_2 : s_1, s_2 \in S\}$ in a group $G$. -/
noncomputable def invMulFinset {G : Type*} [Group G] (S : Finset G) : Finset G := by
  classical
  exact S⁻¹ * S

/-- Definitional unfolding of `invMulFinset`. -/
theorem invMulFinset_def {G : Type*} [Group G] (S : Finset G) :
    invMulFinset S = by classical exact S⁻¹ * S := rfl

@[simp, grind =]
theorem mem_invMulFinset_iff {G : Type*} [Group G] {S : Finset G} {x : G} :
    x ∈ invMulFinset S ↔ ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁⁻¹ * s₂ = x := by
  classical
  simp only [invMulFinset, Finset.mem_mul, Finset.mem_inv]
  exact ⟨fun ⟨_, ⟨s₁, hs₁, rfl⟩, s₂, hs₂, h⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, h⟩,
    fun ⟨s₁, hs₁, s₂, hs₂, h⟩ ↦ ⟨s₁⁻¹, ⟨s₁, hs₁, rfl⟩, s₂, hs₂, h⟩⟩

theorem one_mem_invMulFinset {G : Type*} [Group G] {S : Finset G} (hS : S.Nonempty) :
    (1 : G) ∈ invMulFinset S := by
  obtain ⟨s, hs⟩ := hS; exact mem_invMulFinset_iff.mpr ⟨s, hs, s, hs, inv_mul_cancel s⟩

theorem inv_mem_invMulFinset {G : Type*} [Group G] {S : Finset G} {x : G}
    (hx : x ∈ invMulFinset S) : x⁻¹ ∈ invMulFinset S := by
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := mem_invMulFinset_iff.mp hx
  exact mem_invMulFinset_iff.mpr ⟨s₂, hs₂, s₁, hs₁, by simp⟩

theorem invMulFinset_mono {G : Type*} [Group G] {T S : Finset G} (hTS : T ⊆ S) :
    invMulFinset T ⊆ invMulFinset S := by
  intro x hx
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := mem_invMulFinset_iff.mp hx
  exact mem_invMulFinset_iff.mpr ⟨s₁, hTS hs₁, s₂, hTS hs₂, rfl⟩

/-- Iterated $n$-fold product set $U^n = U \cdot U \cdots U$ in a monoid $G$, with
$U^0 = \{1\}$ and $U^{n+1} = U^n \cdot U$. -/
noncomputable def powFinset {G : Type*} [Monoid G] (U : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => by
      classical
      exact powFinset U n * U

@[simp, grind =]
theorem powFinset_zero {G : Type*} [Monoid G] (U : Finset G) : powFinset U 0 = {1} := rfl

theorem powFinset_succ {G : Type*} [Monoid G] (U : Finset G) (n : ℕ) :
    powFinset U (n + 1) = by classical exact powFinset U n * U := rfl

@[simp, grind =]
theorem powFinset_one {G : Type*} [Monoid G] (U : Finset G) : powFinset U 1 = U := by
  classical
  ext x; simp [powFinset_succ, Finset.mem_mul]

theorem one_mem_powFinset {G : Type*} [Monoid G] {U : Finset G} (h1 : (1 : G) ∈ U) :
    ∀ n : ℕ, (1 : G) ∈ powFinset U n
  | 0 => Finset.mem_singleton_self 1
  | n + 1 => by
      classical
      rw [powFinset_succ]; simpa using Finset.mul_mem_mul (one_mem_powFinset h1 n) h1

theorem mul_mem_powFinset {G : Type*} [Monoid G] {U : Finset G} :
    ∀ {m n : ℕ} {x y : G}, x ∈ powFinset U m → y ∈ powFinset U n → x * y ∈ powFinset U (m + n)
  | m, 0, x, y, hx, hy => by
      rw [powFinset_zero, Finset.mem_singleton] at hy; simpa [hy] using hx
  | m, n + 1, x, y, hx, hy => by
      classical
      rw [powFinset_succ, Finset.mem_mul] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := hy
      rw [← Nat.add_assoc, powFinset_succ, ← mul_assoc]
      exact Finset.mul_mem_mul (mul_mem_powFinset hx hu) hv

theorem powFinset_mono_left {G : Type*} [Monoid G] {U V : Finset G} (hUV : U ⊆ V) :
    ∀ n : ℕ, powFinset U n ⊆ powFinset V n
  | 0 => Subset.rfl
  | n + 1 => by
      classical
      intro x hx
      rw [powFinset_succ, Finset.mem_mul] at hx ⊢
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact ⟨u, powFinset_mono_left hUV n hu, v, hUV hv, rfl⟩

theorem powFinset_mono_right {G : Type*} [Monoid G] {U : Finset G} (h1 : (1 : G) ∈ U)
    {m n : ℕ} (hmn : m ≤ n) : powFinset U m ⊆ powFinset U n := by
  intro x hx
  have hmul := mul_mem_powFinset hx (one_mem_powFinset h1 (n - m))
  rwa [mul_one, Nat.add_sub_of_le hmn] at hmul

/-- Iterated $n$-fold sumset $n U = U + U + \cdots + U$ in an additive monoid $G$, with
$0 U = \{0\}$ and $(n+1) U = n U + U$. -/
noncomputable def addPowFinset {G : Type*} [AddMonoid G] (U : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => by
      classical
      exact addPowFinset U n + U

@[simp, grind =]
theorem addPowFinset_zero {G : Type*} [AddMonoid G] (U : Finset G) :
    addPowFinset U 0 = {0} := rfl

theorem addPowFinset_succ {G : Type*} [AddMonoid G] (U : Finset G) (n : ℕ) :
    addPowFinset U (n + 1) = by classical exact addPowFinset U n + U := rfl

@[simp, grind =]
theorem addPowFinset_one {G : Type*} [AddMonoid G] (U : Finset G) : addPowFinset U 1 = U := by
  classical
  ext x; simp [addPowFinset_succ, Finset.mem_add]

theorem zero_mem_addPowFinset {G : Type*} [AddMonoid G] {U : Finset G} (h0 : (0 : G) ∈ U) :
    ∀ n : ℕ, (0 : G) ∈ addPowFinset U n
  | 0 => Finset.mem_singleton_self 0
  | n + 1 => by
      classical
      rw [addPowFinset_succ]; simpa using Finset.add_mem_add (zero_mem_addPowFinset h0 n) h0

theorem add_mem_addPowFinset {G : Type*} [AddMonoid G] {U : Finset G} :
    ∀ {m n : ℕ} {x y : G},
      x ∈ addPowFinset U m → y ∈ addPowFinset U n → x + y ∈ addPowFinset U (m + n)
  | m, 0, x, y, hx, hy => by
      rw [addPowFinset_zero, Finset.mem_singleton] at hy; simpa [hy] using hx
  | m, n + 1, x, y, hx, hy => by
      classical
      rw [addPowFinset_succ, Finset.mem_add] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := hy
      rw [← Nat.add_assoc, addPowFinset_succ, ← add_assoc]
      exact Finset.add_mem_add (add_mem_addPowFinset hx hu) hv

theorem addPowFinset_mono_left {G : Type*} [AddMonoid G] {U V : Finset G} (hUV : U ⊆ V) :
    ∀ n : ℕ, addPowFinset U n ⊆ addPowFinset V n
  | 0 => Subset.rfl
  | n + 1 => by
      classical
      intro x hx
      rw [addPowFinset_succ, Finset.mem_add] at hx ⊢
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact ⟨u, addPowFinset_mono_left hUV n hu, v, hUV hv, rfl⟩

theorem addPowFinset_mono_right {G : Type*} [AddMonoid G] {U : Finset G} (h0 : (0 : G) ∈ U)
    {m n : ℕ} (hmn : m ≤ n) : addPowFinset U m ⊆ addPowFinset U n := by
  intro x hx
  have hadd := add_mem_addPowFinset hx (zero_mem_addPowFinset h0 (n - m))
  rwa [add_zero, Nat.add_sub_of_le hmn] at hadd

end InvariantPairs

/-! ### Invariant-measure $L^{2m}$-almost-periodicity (Lemma 6.1 and Theorem 6.5) -/

section AlmostPeriodicity

private lemma mulConvFin_normMeasFn_mem_Icc {G : Type*} [Group G] (A L : Finset G) (x : G) :
    0 ≤ mulConvFin (normMeasFn A) (indFn L) x ∧ mulConvFin (normMeasFn A) (indFn L) x ≤ 1 := by
  rw [mulConvFin_normMeasFn_eq]
  by_cases hA : A.Nonempty
  · exact ⟨Finset.expect_nonneg fun y _ ↦ indFn_nonneg L _,
      (Finset.expect_le_expect fun y _ ↦ indFn_le_one L _).trans_eq (by simp [hA])⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA; simp [hA]

private lemma eLpNorm_pow_eq_sum_of_finset_support {G : Type*} [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (μ : Measure G) {S : Finset G} {h : G → ℝ}
    (hh : ∀ x, x ∉ S → h x = 0) {k : ℕ} (hk : 1 ≤ k) :
    eLpNorm h (k : ℝ≥0∞) μ ^ k = ∑ x ∈ S, μ {x} * ENNReal.ofReal (|h x| ^ k) := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmeas : AEStronglyMeasurable h μ :=
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop hmeas, ENNReal.toReal_natCast,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hk_pos.ne',
    ENNReal.rpow_one]
  have hind : (S : Set G).indicator (fun x ↦ ‖h x‖ₑ ^ (k : ℝ)) =
      fun x ↦ ‖h x‖ₑ ^ (k : ℝ) := by
    ext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hh x hx, eNorm_zero, ENNReal.zero_rpow_of_pos hk_pos]
  rw [← hind, lintegral_indicator S.measurableSet, lintegral_finset]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (abs_nonneg _)]

/-- On a finite discrete space with a finite measure $\mu$, `MeasureTheory.eLpNorm` agrees with
`ENNReal.ofReal` of `normMeasLP` for every $p > 0$. -/
theorem eLpNorm_eq_ofReal_normMeasLP {G E : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup E] (f : G → E) (μ : Measure G)
    [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal (normMeasLP f μ p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable f μ := .of_discrete
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp.le,
    lintegral_fintype]
  have hterm : ∀ x : G, ‖f x‖ₑ ^ p * μ {x} = ENNReal.ofReal ((μ {x}).toReal * ‖f x‖ ^ p) :=
    fun x ↦ by
      rw [mul_comm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x})]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    one_div, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
      (inv_nonneg.mpr hp.le),
    normMeasLP_def]

/-- **Lemma 6.1 (`\label{lemma:probsampMeasure}`)**: Empirical $L^{2m}(\mu)$ random sampling
moment bound on an arbitrary discrete group $G$ and arbitrary measure $\mu$ (with constant $C = 4$).
For $m, k \ge 1$, $\varepsilon > 0$ with $k \ge 4 m / \varepsilon^2$, finite subsets
$A, L \subseteq G$ with $A$ nonempty, and any measure $\mu$ on $G$, sampling $\mathbf{a} \in A^k$
uniformly at random satisfies
$$\mathbb{E}_{\mathbf{a}} \|\mu_{\mathbf{a}} * 1_L - \mu_A * 1_L\|_{L^{2m}(\mu)}^{2m} \le
\varepsilon^{2m} \|f\|_{L^m(\mu)}^m + \varepsilon^{4m-2} \|f\|_{L^1(\mu)},$$
where $f = (\mu_A * 1_L)(1 - \mu_A * 1_L)$. -/
theorem almostPeriodicity_randomSample {G : Type*} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (μ : Measure G) {A L : Finset G} (hA : A.Nonempty)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hkε : 4 * (m : ℝ) / ε ^ 2 ≤ (k : ℝ)) :
    ((#A : ℝ≥0∞) ^ k)⁻¹ *
      ∑ a : Fin k → {y : G // y ∈ A},
        eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x -
          mulConvFin (normMeasFn A) (indFn L) x) ((2 * m : ℕ) : ℝ≥0∞) μ ^ (2 * m) ≤
      ENNReal.ofReal ε ^ (2 * m) *
        eLpNorm (fun x ↦ mulConvFin (normMeasFn A) (indFn L) x *
          (1 - mulConvFin (normMeasFn A) (indFn L) x)) (m : ℝ≥0∞) μ ^ m +
        ENNReal.ofReal ε ^ (4 * m - 2) *
          eLpNorm (fun x ↦ mulConvFin (normMeasFn A) (indFn L) x *
            (1 - mulConvFin (normMeasFn A) (indFn L) x)) 1 μ := by
  classical
  let _ : Nonempty {y : G // y ∈ A} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let g : G → ℝ := mulConvFin (normMeasFn A) (indFn L)
  let f : G → ℝ := fun x ↦ g x * (1 - g x)
  have hf_nonneg : ∀ x : G, 0 ≤ f x := fun x ↦ by
    have hx := mulConvFin_normMeasFn_mem_Icc A L x
    exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hg_supp : ∀ x : G, x ∉ A * L → g x = 0 := fun x hx ↦
    mulConvFin_normMeasFn_eq_zero_of_notMem hx
  have hf_supp : ∀ x : G, x ∉ A * L → f x = 0 := fun x hx ↦ by
    simp [f, hg_supp x hx]
  have ha_supp : ∀ (a : Fin k → {y : G // y ∈ A}) (x : G), x ∉ A * L →
      mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x = 0 := fun a x hx ↦ by
    rw [mulConvFin_empiricalTupleFn_eq_zero_of_notMem (fun j ↦ (a j).2) hx, hg_supp x hx,
      sub_self]
  have hpt : ∀ x : G,
      (𝔼 a : Fin k → {y : G // y ∈ A},
        |mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m)) ≤
      ε ^ (2 * m) * f x ^ m + ε ^ (4 * m - 2) * f x := by
    intro x
    let gx : {y : G // y ∈ A} → ℝ := fun y ↦ indFn L (y.1⁻¹ * x)
    have hmean : (𝔼 s : {y : G // y ∈ A}, gx s) = g x := by
      simp only [g, gx, mulConvFin_normMeasFn_eq, Finset.expect_eq_sum_div_card,
        Finset.card_univ, Fintype.card_coe]
      congr 1; exact Finset.sum_coe_sort A (fun y ↦ indFn L (y⁻¹ * x))
    have hemp : ∀ a : Fin k → {y : G // y ∈ A},
        (1 / (k : ℝ)) * ∑ j : Fin k, gx (a j) =
          mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x :=
      fun a ↦ (mulConvFin_empiricalTupleFn_eq _ L x).symm
    have hbin := expect_abs_empirical_bernoulli_sub_pow_two_mul_le gx
      (fun y ↦ indFn_eq_zero_or_one L _) hk hm (sq_pos_of_pos hε) hkε
    simp_rw [hmean, hemp] at hbin
    refine hbin.trans_eq ?_
    rw [← pow_mul, ← pow_mul, show 2 * (2 * m - 1) = 4 * m - 2 by omega]
  have hpt_enn : ∀ x : G,
      ((#A : ℝ≥0∞) ^ k)⁻¹ * ∑ a : Fin k → {y : G // y ∈ A},
          ENNReal.ofReal
            (|mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m)) ≤
        ENNReal.ofReal ε ^ (2 * m) * ENNReal.ofReal (f x ^ m) +
          ENNReal.ofReal ε ^ (4 * m - 2) * ENNReal.ofReal (f x) := by
    intro x
    have hA_pow_pos : (0 : ℝ) < (#A : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hA.card_pos) k
    have hexp_eq :
        ((#A : ℝ≥0∞) ^ k)⁻¹ * ∑ a : Fin k → {y : G // y ∈ A},
            ENNReal.ofReal
              (|mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m)) =
          ENNReal.ofReal (𝔼 a : Fin k → {y : G // y ∈ A},
            |mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m)) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Fintype.card_coe]
      simp only [Finset.prod_const, Finset.card_fin, Nat.cast_pow]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hA_pow_pos.le),
        ENNReal.ofReal_inv_of_pos hA_pow_pos, ENNReal.ofReal_pow (Nat.cast_nonneg _) k,
        ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _]
    rw [hexp_eq]
    have hfx : 0 ≤ f x := hf_nonneg x
    refine (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg hfx _))
        (mul_nonneg (pow_nonneg hε.le _) hfx),
      ENNReal.ofReal_mul (pow_nonneg hε.le _), ENNReal.ofReal_mul (pow_nonneg hε.le _),
      ENNReal.ofReal_pow hε.le, ENNReal.ofReal_pow hε.le]
  have hLHS :
      ((#A : ℝ≥0∞) ^ k)⁻¹ *
        ∑ a : Fin k → {y : G // y ∈ A},
          eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x)
            ((2 * m : ℕ) : ℝ≥0∞) μ ^ (2 * m) =
      ∑ x ∈ A * L, μ {x} * (((#A : ℝ≥0∞) ^ k)⁻¹ *
        ∑ a : Fin k → {y : G // y ∈ A},
          ENNReal.ofReal
            (|mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m))) := by
    have hterm : ∀ a : Fin k → {y : G // y ∈ A},
        eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x)
          ((2 * m : ℕ) : ℝ≥0∞) μ ^ (2 * m) =
        ∑ x ∈ A * L, μ {x} *
          ENNReal.ofReal
            (|mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m)) :=
      fun a ↦ eLpNorm_pow_eq_sum_of_finset_support μ (ha_supp a) (by omega)
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
  have hEm : eLpNorm f (m : ℝ≥0∞) μ ^ m = ∑ x ∈ A * L, μ {x} * ENNReal.ofReal (f x ^ m) := by
    rw [eLpNorm_pow_eq_sum_of_finset_support μ hf_supp hm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (hf_nonneg x)]
  have hE1 : eLpNorm f 1 μ = ∑ x ∈ A * L, μ {x} * ENNReal.ofReal (f x) := by
    have heq : eLpNorm f 1 μ = eLpNorm f ((1 : ℕ) : ℝ≥0∞) μ ^ 1 := by simp
    rw [heq, eLpNorm_pow_eq_sum_of_finset_support μ hf_supp le_rfl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (hf_nonneg x), pow_one]
  change ((#A : ℝ≥0∞) ^ k)⁻¹ *
      ∑ a : Fin k → {y : G // y ∈ A},
        eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x)
          ((2 * m : ℕ) : ℝ≥0∞) μ ^ (2 * m) ≤
    ENNReal.ofReal ε ^ (2 * m) * eLpNorm f (m : ℝ≥0∞) μ ^ m +
      ENNReal.ofReal ε ^ (4 * m - 2) * eLpNorm f 1 μ
  rw [hLHS, hEm, hE1]
  calc ∑ x ∈ A * L, μ {x} * (((#A : ℝ≥0∞) ^ k)⁻¹ *
          ∑ a : Fin k → {y : G // y ∈ A},
            ENNReal.ofReal
              (|mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x| ^ (2 * m)))
      ≤ ∑ x ∈ A * L, μ {x} * (ENNReal.ofReal ε ^ (2 * m) * ENNReal.ofReal (f x ^ m) +
          ENNReal.ofReal ε ^ (4 * m - 2) * ENNReal.ofReal (f x)) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt_enn x) zero_le
    _ = ∑ x ∈ A * L, (ENNReal.ofReal ε ^ (2 * m) * (μ {x} * ENNReal.ofReal (f x ^ m)) +
          ENNReal.ofReal ε ^ (4 * m - 2) * (μ {x} * ENNReal.ofReal (f x))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_add, mul_left_comm (μ {x}) (ENNReal.ofReal ε ^ (2 * m)),
          mul_left_comm (μ {x}) (ENNReal.ofReal ε ^ (4 * m - 2))]
    _ = ENNReal.ofReal ε ^ (2 * m) * (∑ x ∈ A * L, μ {x} * ENNReal.ofReal (f x ^ m)) +
          ENNReal.ofReal ε ^ (4 * m - 2) * ∑ x ∈ A * L, μ {x} * ENNReal.ofReal (f x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma good_tuple_fraction_ge {G : Type*} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (μ : Measure G) {A L : Finset G} (hA : A.Nonempty)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hkε₀ : 1600 * (m : ℝ) / ε₀ ^ 2 ≤ (k : ℝ))
    (hEm_top : eLpNorm (fun x ↦ mulConvFin (normMeasFn A) (indFn L) x *
        (1 - mulConvFin (normMeasFn A) (indFn L) x)) (m : ℝ≥0∞) μ ≠ ⊤)
    (hE1_top : eLpNorm (fun x ↦ mulConvFin (normMeasFn A) (indFn L) x *
        (1 - mulConvFin (normMeasFn A) (indFn L) x)) 1 μ ≠ ⊤) :
    let g : G → ℝ := mulConvFin (normMeasFn A) (indFn L)
    let f : G → ℝ := fun x ↦ g x * (1 - g x)
    let B : ℝ≥0∞ := ENNReal.ofReal ε₀ * eLpNorm f (m : ℝ≥0∞) μ ^ (1 / 2 : ℝ) +
      ENNReal.ofReal (ε₀ ^ (2 - 1 / (m : ℝ))) * eLpNorm f 1 μ ^ (1 / (2 * (m : ℝ)))
    0.99 * (#A : ℝ) ^ k ≤
      (#((Fintype.piFinset fun _ : Fin k ↦ A).filter fun a ↦
        eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn a) (indFn L) x - g x)
          ((2 * m : ℕ) : ℝ≥0∞) μ ≤ B) : ℝ) := by
  classical
  intro g f B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Em : ℝ≥0∞ := eLpNorm f (m : ℝ≥0∞) μ
  let E1 : ℝ≥0∞ := eLpNorm f 1 μ
  let u : ℝ≥0∞ := ENNReal.ofReal ε₀ * Em ^ (1 / 2 : ℝ)
  let v : ℝ≥0∞ := ENNReal.ofReal (ε₀ ^ (2 - 1 / (m : ℝ))) * E1 ^ (1 / (2 * (m : ℝ)))
  have hB_eq : B = u + v := rfl
  have hEm_pow_top : Em ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEm_top
  have hE1_pow_top : E1 ^ (1 / (2 * (m : ℝ))) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hE1_top
  have hB_top : B ≠ ⊤ := by
    rw [hB_eq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEm_pow_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE1_pow_top⟩
  have hB_pow : ENNReal.ofReal ε₀ ^ (2 * m) * Em ^ m + ENNReal.ofReal ε₀ ^ (4 * m - 2) * E1 ≤
      B ^ (2 * m) := by
    have hu_pow : u ^ (2 * m) = ENNReal.ofReal ε₀ ^ (2 * m) * Em ^ m := by
      dsimp [u]
      rw [mul_pow, ← ENNReal.rpow_natCast (Em ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
        Nat.cast_mul, Nat.cast_ofNat,
        show (1 / 2 : ℝ) * (2 * (m : ℝ)) = (m : ℝ) by ring, ENNReal.rpow_natCast]
    have hv_pow : v ^ (2 * m) = ENNReal.ofReal ε₀ ^ (4 * m - 2) * E1 := by
      dsimp [v]
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hε₀.le _),
        ← Real.rpow_natCast (ε₀ ^ (2 - 1 / (m : ℝ))), ← Real.rpow_mul hε₀.le,
        ← ENNReal.rpow_natCast (E1 ^ (1 / (2 * (m : ℝ)))), ← ENNReal.rpow_mul,
        Nat.cast_mul, Nat.cast_ofNat,
        show (2 - 1 / (m : ℝ)) * (2 * (m : ℝ)) = ((4 * m - 2 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; field_simp [hm_pos.ne']; ring,
        show (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = 1 by field_simp [hm_pos.ne'],
        Real.rpow_natCast, ENNReal.ofReal_pow hε₀.le, ENNReal.rpow_one]
    have h2m1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    have hadd := ENNReal.add_rpow_le_rpow_add u v h2m1
    rwa [ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast, hu_pow, hv_pow,
      ← hB_eq] at hadd
  let X : (Fin k → {y : G // y ∈ A}) → ℝ≥0∞ := fun a ↦
    eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x)
      ((2 * m : ℕ) : ℝ≥0∞) μ ^ (2 * m)
  have hmom : ((#A : ℝ≥0∞) ^ k)⁻¹ * ∑ a : Fin k → {y : G // y ∈ A}, X a ≤
      ENNReal.ofReal (1 / 100) * B ^ (2 * m) := by
    have hkε₁ : 4 * (m : ℝ) / (ε₀ / 10) ^ 2 ≤ (k : ℝ) := by
      calc 4 * (m : ℝ) / (ε₀ / 10) ^ 2 = 400 * (m : ℝ) / ε₀ ^ 2 := by field_simp; ring
        _ ≤ 1600 * (m : ℝ) / ε₀ ^ 2 := by gcongr; norm_num
        _ ≤ (k : ℝ) := hkε₀
    have hdiv10 : ∀ d : ℕ, 2 ≤ d →
        ENNReal.ofReal (ε₀ / 10) ^ d ≤ ENNReal.ofReal (1 / 100) * ENNReal.ofReal ε₀ ^ d :=
      fun d hd ↦ by
        have hp10 : (100 : ℝ) ≤ (10 : ℝ) ^ d :=
          (by norm_num : (100 : ℝ) = (10 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hd)
        have hinv10 : ((10 : ℝ) ^ d)⁻¹ ≤ (1 / 100 : ℝ) :=
          ((inv_le_inv₀ (by positivity) (by norm_num)).mpr hp10).trans_eq (by norm_num)
        have hreal : (ε₀ / 10) ^ d ≤ (1 / 100 : ℝ) * ε₀ ^ d := by
          calc (ε₀ / 10) ^ d = ε₀ ^ d * ((10 : ℝ) ^ d)⁻¹ := by rw [div_pow, div_eq_mul_inv]
            _ ≤ ε₀ ^ d * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hinv10 (pow_nonneg hε₀.le _)
            _ = (1 / 100 : ℝ) * ε₀ ^ d := mul_comm _ _
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hε₀.le,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hreal
    have hsamp := almostPeriodicity_randomSample μ (L := L) hA hm hk
      (by positivity : 0 < ε₀ / 10) hkε₁
    have hm1 := mul_le_mul_of_nonneg_right (hdiv10 (2 * m) (by omega)) (zero_le : 0 ≤ Em ^ m)
    have hm2 := mul_le_mul_of_nonneg_right (hdiv10 (4 * m - 2) (by omega)) (zero_le : 0 ≤ E1)
    have hsum : ENNReal.ofReal (ε₀ / 10) ^ (2 * m) * Em ^ m +
          ENNReal.ofReal (ε₀ / 10) ^ (4 * m - 2) * E1 ≤
        ENNReal.ofReal (1 / 100) * (ENNReal.ofReal ε₀ ^ (2 * m) * Em ^ m +
          ENNReal.ofReal ε₀ ^ (4 * m - 2) * E1) := by
      calc ENNReal.ofReal (ε₀ / 10) ^ (2 * m) * Em ^ m +
            ENNReal.ofReal (ε₀ / 10) ^ (4 * m - 2) * E1
          ≤ ENNReal.ofReal (1 / 100) * ENNReal.ofReal ε₀ ^ (2 * m) * Em ^ m +
            ENNReal.ofReal (1 / 100) * ENNReal.ofReal ε₀ ^ (4 * m - 2) * E1 :=
            add_le_add hm1 hm2
        _ = ENNReal.ofReal (1 / 100) * (ENNReal.ofReal ε₀ ^ (2 * m) * Em ^ m +
            ENNReal.ofReal ε₀ ^ (4 * m - 2) * E1) := by ring
    exact hsamp.trans (hsum.trans (mul_le_mul_of_nonneg_left hB_pow zero_le))
  let pSub : (Fin k → {y : G // y ∈ A}) → Prop := fun a ↦
    eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x - g x)
      ((2 * m : ℕ) : ℝ≥0∞) μ ≤ B
  let GoodSub : Finset (Fin k → {y : G // y ∈ A}) := Finset.univ.filter pSub
  let BadSub : Finset (Fin k → {y : G // y ∈ A}) := Finset.univ.filter (fun a ↦ ¬pSub a)
  have hcard_split : (#GoodSub : ℝ) + (#BadSub : ℝ) = (#A : ℝ) ^ k := by
    have hcast : (#GoodSub : ℝ) + (#BadSub : ℝ) = (Fintype.card (Fin k → {y : G // y ∈ A}) : ℝ) :=
      by exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := pSub)
    simpa [Fintype.card_pi, Fintype.card_coe] using hcast
  have hGood_eq : (#GoodSub : ℝ) = (#((Fintype.piFinset fun _ : Fin k ↦ A).filter fun a ↦
      eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn a) (indFn L) x - g x)
        ((2 * m : ℕ) : ℝ≥0∞) μ ≤ B) : ℝ) := by
    congr 1
    refine Finset.card_bij (fun a _ j ↦ (a j).1) (fun a ha ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)) (fun b hb ↦ ?_)
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun j ↦ (a j).2, (Finset.mem_filter.mp ha).2⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hb
      exact ⟨fun j ↦ ⟨b j, hb.1 j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
  rw [← hGood_eq]
  by_cases hB0 : B = 0
  · have hinv_ne0 : ((#A : ℝ≥0∞) ^ k)⁻¹ ≠ 0 := by
      rw [ENNReal.inv_ne_zero]
      exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hmom0 : ((#A : ℝ≥0∞) ^ k)⁻¹ * ∑ a : Fin k → {y : G // y ∈ A}, X a = 0 :=
      le_antisymm (hmom.trans (by rw [hB0, zero_pow (by omega), mul_zero])) zero_le
    have hsum0 : ∑ a : Fin k → {y : G // y ∈ A}, X a = 0 :=
      (mul_eq_zero.mp hmom0).resolve_left hinv_ne0
    have hbad0 : BadSub = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hnot := (Finset.mem_filter.mp ha).2
      have hXa0 : X a = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) a (Finset.mem_univ a)
      have hn0 : eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn (fun j ↦ (a j).1)) (indFn L) x -
          g x) ((2 * m : ℕ) : ℝ≥0∞) μ = 0 := eq_zero_of_pow_eq_zero hXa0
      exact hnot (by dsimp [pSub]; rw [hn0, hB0])
    simp only [hbad0, Finset.card_empty, Nat.cast_zero, add_zero] at hcard_split
    rw [hcard_split]
    exact mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  · have hBp0 : B ^ (2 * m) ≠ 0 := pow_ne_zero _ hB0
    have hBptop : B ^ (2 * m) ≠ ⊤ := ENNReal.pow_ne_top hB_top
    have hA_pow0 : (#A : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hA.card_pos.ne')
    have hA_pow_top : (#A : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hsum_le : ∑ a : Fin k → {y : G // y ∈ A}, X a ≤
        (#A : ℝ≥0∞) ^ k * (ENNReal.ofReal (1 / 100) * B ^ (2 * m)) := by
      have hmul := mul_le_mul_of_nonneg_left hmom (zero_le : 0 ≤ (#A : ℝ≥0∞) ^ k)
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hA_pow0 hA_pow_top, one_mul] at hmul
    have hbad_le : (#BadSub : ℝ≥0∞) * B ^ (2 * m) ≤
        (ENNReal.ofReal (1 / 100) * (#A : ℝ≥0∞) ^ k) * B ^ (2 * m) := by
      calc (#BadSub : ℝ≥0∞) * B ^ (2 * m)
          = ∑ _ ∈ BadSub, B ^ (2 * m) := by simp [nsmul_eq_mul]
        _ ≤ ∑ a ∈ BadSub, X a := Finset.sum_le_sum fun a ha ↦
            pow_le_pow_left' (not_le.mp (Finset.mem_filter.mp ha).2).le (2 * m)
        _ ≤ ∑ a : Fin k → {y : G // y ∈ A}, X a :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ BadSub)
        _ ≤ (#A : ℝ≥0∞) ^ k * (ENNReal.ofReal (1 / 100) * B ^ (2 * m)) := hsum_le
        _ = (ENNReal.ofReal (1 / 100) * (#A : ℝ≥0∞) ^ k) * B ^ (2 * m) := by ring
    have hbad_enn : (#BadSub : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 100) * (#A : ℝ≥0∞) ^ k :=
      (ENNReal.mul_le_mul_iff_left hBp0 hBptop).mp hbad_le
    have hbad_real : (#BadSub : ℝ) ≤ 0.01 * (#A : ℝ) ^ k := by
      rw [← ENNReal.ofReal_natCast (#BadSub), ← ENNReal.ofReal_natCast (#A),
        ← ENNReal.ofReal_pow (Nat.cast_nonneg _) k, ← ENNReal.ofReal_mul (by norm_num)] at hbad_enn
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbad_enn).trans_eq (by norm_num)
    linarith

private lemma shift_pigeonhole_good_tuples {G : Type*} [Group G]
    {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) {k : ℕ} {K : ℝ}
    (hK : by classical exact (#(S * A) : ℝ) ≤ K * (#A : ℝ)) (GoodSet : Finset (Fin k → G))
    (hGoodSub : by classical exact GoodSet ⊆ Fintype.piFinset fun _ : Fin k ↦ A)
    (hGoodCard : 0.99 * (#A : ℝ) ^ k ≤ (#GoodSet : ℝ)) :
    ∃ b : Fin k → G, ∃ T ⊆ S,
      0.99 * (K ^ k)⁻¹ * (#S : ℝ) ≤ (#T : ℝ) ∧
      ∀ t ∈ T, (fun j : Fin k ↦ t⁻¹ * b j) ∈ GoodSet := by
  classical
  let Φ : Finset (Fin k → G) := Fintype.piFinset fun _ : Fin k ↦ S * A
  have hΦ_ne : Φ.Nonempty := by
    obtain ⟨s, hs⟩ := hS; obtain ⟨a, ha⟩ := hA
    exact ⟨fun _ ↦ s * a, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mul_mem_mul hs ha⟩
  have hK1 : 1 ≤ K := by
    obtain ⟨s, hs⟩ := hS
    have hsub : A.image (fun a ↦ s * a) ⊆ S * A := fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mul_mem_mul hs ha
    have hcard_eq : #(A.image fun a ↦ s * a) = #A :=
      Finset.card_image_of_injective A (mul_right_injective s)
    have hle : (#A : ℝ) ≤ K * (#A : ℝ) :=
      (Nat.cast_le.mpr (hcard_eq ▸ Finset.card_le_card hsub)).trans hK
    have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    nlinarith
  have hΦ_le : (#Φ : ℝ) ≤ K ^ k * (#A : ℝ) ^ k := by
    have hΦ_card : (#Φ : ℝ) = (#(S * A) : ℝ) ^ k := by simp [Φ, Fintype.card_piFinset]
    rw [hΦ_card, ← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hK k
  let Tof (b : Fin k → G) : Finset G := S.filter fun t ↦ (fun j : Fin k ↦ t⁻¹ * b j) ∈ GoodSet
  have hsum_ge : (#S : ℝ) * (#GoodSet : ℝ) ≤ ∑ b ∈ Φ, (#(Tof b) : ℝ) := by
    have hswap : ∑ b ∈ Φ, (#(Tof b) : ℝ) =
        ∑ t ∈ S, (#(Φ.filter fun b ↦ (fun j : Fin k ↦ t⁻¹ * b j) ∈ GoodSet) : ℝ) := by
      simp_rw [Tof, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hswap, show (#S : ℝ) * (#GoodSet : ℝ) = ∑ _ ∈ S, (#GoodSet : ℝ) by simp [nsmul_eq_mul]]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have himg : GoodSet.image (fun a : Fin k → G ↦ fun j ↦ t * a j) ⊆
        Φ.filter fun b ↦ (fun j : Fin k ↦ t⁻¹ * b j) ∈ GoodSet := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.mpr fun j ↦
        Finset.mul_mem_mul ht (Fintype.mem_piFinset.mp (hGoodSub ha) j),
        by convert ha using 1; ext j; simp⟩
    have hinj : Function.Injective (fun a : Fin k → G ↦ fun j ↦ t * a j) := fun _ _ h ↦
      funext fun j ↦ mul_left_cancel (congrFun h j)
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective GoodSet hinj] at hle; exact_mod_cast hle
  have hex_b : ∃ b ∈ Φ, ∑ b' ∈ Φ, (#(Tof b') : ℝ) ≤ (#Φ : ℝ) * (#(Tof b) : ℝ) := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty hΦ_ne hall
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt; exact lt_irrefl _ hlt
  obtain ⟨b, _, hb_max⟩ := hex_b
  refine ⟨b, Tof b, Finset.filter_subset _ S, ?_, fun t ht ↦ (Finset.mem_filter.mp ht).2⟩
  have hA_pow_pos : (0 : ℝ) < (#A : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hA.card_pos) k
  have hK_pow_pos : (0 : ℝ) < K ^ k := pow_pos (by linarith) k
  have hmul_le' : (0.99 * (K ^ k)⁻¹ * (#S : ℝ)) * (K ^ k * (#A : ℝ) ^ k) ≤
      (#(Tof b) : ℝ) * (K ^ k * (#A : ℝ) ^ k) := by
    calc (0.99 * (K ^ k)⁻¹ * (#S : ℝ)) * (K ^ k * (#A : ℝ) ^ k)
        = (#S : ℝ) * (0.99 * (#A : ℝ) ^ k) * ((K ^ k)⁻¹ * K ^ k) := by ring
      _ = (#S : ℝ) * (0.99 * (#A : ℝ) ^ k) := by rw [inv_mul_cancel₀ hK_pow_pos.ne', mul_one]
      _ ≤ (#S : ℝ) * (#GoodSet : ℝ) := mul_le_mul_of_nonneg_left hGoodCard (Nat.cast_nonneg _)
      _ ≤ ∑ b' ∈ Φ, (#(Tof b') : ℝ) := hsum_ge
      _ ≤ (#Φ : ℝ) * (#(Tof b) : ℝ) := hb_max
      _ ≤ (K ^ k * (#A : ℝ) ^ k) * (#(Tof b) : ℝ) :=
          mul_le_mul_of_nonneg_right hΦ_le (Nat.cast_nonneg _)
      _ = (#(Tof b) : ℝ) * (K ^ k * (#A : ℝ) ^ k) := by ring
  exact le_of_mul_le_mul_right hmul_le' (mul_pos hK_pow_pos hA_pow_pos)

private lemma mulConvFin_empiricalTupleFn_inv_shift {G : Type*} [Group G] {k : ℕ} (t : G)
    (b : Fin k → G) (L : Finset G) (x : G) :
    mulConvFin (empiricalTupleFn (fun j : Fin k ↦ t⁻¹ * b j)) (indFn L) x =
      translateFn t (mulConvFin (empiricalTupleFn b) (indFn L)) x := by
  simp only [mulConvFin_empiricalTupleFn_eq, translateFn_apply, mul_inv_rev, inv_inv, mul_assoc]

private lemma telescoping_almostPeriod_bound {G : Type*} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] {S T : Finset G} (hTS : T ⊆ S) (hS : S.Nonempty)
    {ν μ : Measure G} {n m : ℕ} (hm : 1 ≤ m)
    (hinv : IsSetInvariantPair (powFinset (invMulFinset S) n : Set G) ν μ)
    (g gb : G → ℝ) {B : ℝ≥0∞}
    (hB : ∀ t ∈ T, eLpNorm (fun x ↦ translateFn t gb x - g x) ((2 * m : ℕ) : ℝ≥0∞) μ ≤ B) :
    ∀ k ≤ n, ∀ t ∈ powFinset (invMulFinset T) k, ∀ r ∈ powFinset (invMulFinset T) (n - k),
      eLpNorm (fun x ↦ translateFn t g x - g x) ((2 * m : ℕ) : ℝ≥0∞) (translateMeasure r ν) ≤
        (k : ℝ≥0∞) * (2 * B)
  | 0, _, t, ht, _, _ => by
      rw [powFinset_zero, Finset.mem_singleton] at ht; subst ht
      have h0 : (fun x : G ↦ translateFn (1 : G) g x - g x) = 0 := by ext x; simp
      rw [h0, eLpNorm_zero, Nat.cast_zero, zero_mul]
  | k + 1, hk, u, hu, r, hr => by
      classical
      have h2m1 : (1 : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by omega : 1 ≤ 2 * m)
      have h1S : (1 : G) ∈ invMulFinset S := one_mem_invMulFinset hS
      rw [powFinset_succ, Finset.mem_mul] at hu
      obtain ⟨t, ht, d, hd, rfl⟩ := hu
      have hsplit1 : (fun x ↦ translateFn (t * d) g x - g x) =
          (translateFn (t * d) g - translateFn d g) + (translateFn d g - g) := by
        ext x; simp [mul_assoc]
      have htri1 : eLpNorm (fun x ↦ translateFn (t * d) g x - g x) ((2 * m : ℕ) : ℝ≥0∞)
            (translateMeasure r ν) ≤
          eLpNorm (translateFn (t * d) g - translateFn d g) ((2 * m : ℕ) : ℝ≥0∞)
            (translateMeasure r ν) +
          eLpNorm (translateFn d g - g) ((2 * m : ℕ) : ℝ≥0∞) (translateMeasure r ν) := by
        rw [hsplit1]; exact eLpNorm_add_le h2m1
      have hstep1 : eLpNorm (translateFn (t * d) g - translateFn d g) ((2 * m : ℕ) : ℝ≥0∞)
          (translateMeasure r ν) ≤ (k : ℝ≥0∞) * (2 * B) := by
        have hfn : translateFn (t * d) g - translateFn d g =
            translateFn d (fun y ↦ translateFn t g y - g y) := by
          ext x; simp [translateFn]
        rw [hfn, eLpNorm_translateMeasure, ← translateMeasure_mul]
        have hrd : r * d⁻¹ ∈ powFinset (invMulFinset T) (n - k) := by
          have hd1 : d⁻¹ ∈ powFinset (invMulFinset T) 1 := by
            rw [powFinset_one]; exact inv_mem_invMulFinset hd
          have hm := mul_mem_powFinset hr hd1
          rwa [show (n - (k + 1)) + 1 = n - k by omega] at hm
        exact telescoping_almostPeriod_bound hTS hS hm hinv g gb hB k (by omega) t ht
          (r * d⁻¹) hrd
      have hstep2 : eLpNorm (translateFn d g - g) ((2 * m : ℕ) : ℝ≥0∞)
          (translateMeasure r ν) ≤ 2 * B := by
        obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := mem_invMulFinset_iff.mp hd
        have hdom1 : IsMeasureLe (translateMeasure r ν) μ :=
          hinv r (Finset.mem_coe.mpr (powFinset_mono_right h1S (by omega : n - (k + 1) ≤ n)
            (powFinset_mono_left (invMulFinset_mono hTS) (n - (k + 1)) hr)))
        have hdom2 : IsMeasureLe (translateMeasure (r * s₂⁻¹ * s₁) ν) μ := by
          apply hinv (r * s₂⁻¹ * s₁); rw [Finset.mem_coe]
          have hs21 : s₂⁻¹ * s₁ ∈ powFinset (invMulFinset T) 1 := by
            rw [powFinset_one]; exact mem_invMulFinset_iff.mpr ⟨s₂, hs₂, s₁, hs₁, rfl⟩
          have hm := mul_mem_powFinset hr hs21
          rw [← mul_assoc, show (n - (k + 1)) + 1 = n - k by omega] at hm
          exact powFinset_mono_right h1S (by omega : n - k ≤ n)
            (powFinset_mono_left (invMulFinset_mono hTS) (n - k) hm)
        have hsplit2 : translateFn (s₁⁻¹ * s₂) g - g =
            (translateFn (s₁⁻¹ * s₂) g - translateFn s₂ gb) + (translateFn s₂ gb - g) := by
          ext x; simp
        have hdirect : eLpNorm (translateFn (s₁⁻¹ * s₂) g - g) ((2 * m : ℕ) : ℝ≥0∞)
              (translateMeasure r ν) ≤
            eLpNorm (translateFn (s₁⁻¹ * s₂) g - translateFn s₂ gb) ((2 * m : ℕ) : ℝ≥0∞)
              (translateMeasure r ν) +
            eLpNorm (translateFn s₂ gb - g) ((2 * m : ℕ) : ℝ≥0∞) (translateMeasure r ν) := by
          rw [hsplit2]; exact eLpNorm_add_le h2m1
        have hp1 : eLpNorm (translateFn (s₁⁻¹ * s₂) g - translateFn s₂ gb) ((2 * m : ℕ) : ℝ≥0∞)
            (translateMeasure r ν) ≤ B := by
          have hfn : translateFn (s₁⁻¹ * s₂) g - translateFn s₂ gb =
              translateFn (s₁⁻¹ * s₂) (-(fun y ↦ translateFn s₁ gb y - g y)) := by
            ext x; simp [translateFn, mul_assoc]
          rw [hfn, eLpNorm_translateMeasure, eLpNorm_neg, ← translateMeasure_mul,
            show r * (s₁⁻¹ * s₂)⁻¹ = r * s₂⁻¹ * s₁ by simp [mul_assoc]]
          exact (eLpNorm_mono_measure _ hdom2.measure_le).trans (hB s₁ hs₁)
        have hp2 : eLpNorm (translateFn s₂ gb - g) ((2 * m : ℕ) : ℝ≥0∞)
            (translateMeasure r ν) ≤ B :=
          (eLpNorm_mono_measure _ hdom1.measure_le).trans (hB s₂ hs₂)
        exact hdirect.trans ((add_le_add hp1 hp2).trans_eq (two_mul B).symm)
      have hcast : ((k + 1 : ℕ) : ℝ≥0∞) * (2 * B) = (k : ℝ≥0∞) * (2 * B) + 2 * B := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact htri1.trans ((add_le_add hstep1 hstep2).trans_eq hcast.symm)

/-- **Theorem 6.5 (`\label{thm:plainAPwMeasures}`)**: Invariant-measure $L^{2m}$-almost-periodicity
of $\mu_A * 1_L$ on an arbitrary discrete group $G$ and arbitrary measures $\nu, \mu$. For
$m, n \ge 1$, $\varepsilon \in (0, 1)$, finite subsets $A, L, S \subseteq G$ with $A, S$ nonempty
and $|S \cdot A| \le K |A|$, and an $(S^{-1} S)^n$-invariant pair of measures $(\nu, \mu)$ on $G$,
there exists $T \subseteq S$ of size $|T| \ge 0.99\, K^{-C m n^2 / \varepsilon^2} |S|$ such that
for every $t \in (T^{-1} T)^n$,
$$\|\tau_t(\mu_A * 1_L) - \mu_A * 1_L\|_{L^{2m}(\nu)} \le
\varepsilon \|f\|_{L^m(\mu)}^{1/2} +
\varepsilon^{2 - 1/m} \|f\|_{L^1(\mu)}^{1/(2m)} / n^{1 - 1/m},$$
where $f = (\mu_A * 1_L)(1 - \mu_A * 1_L)$. -/
theorem almostPeriodicity_invariantMeasure :
    ∃ C > (0 : ℝ), ∀ {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
      {A L S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty)
      {ν μ : Measure G} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
      (hinv : IsSetInvariantPair (powFinset (invMulFinset S) n : Set G) ν μ)
      {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {K : ℝ}
      (hK : by classical exact (#(S * A) : ℝ) ≤ K * (#A : ℝ)),
      ∃ T ⊆ S,
        0.99 * K ^ (-(C * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)) * (#S : ℝ) ≤ (#T : ℝ) ∧
        ∀ t ∈ powFinset (invMulFinset T) n,
          eLpNorm (fun x ↦ translateFn t (mulConvFin (normMeasFn A) (indFn L)) x -
            mulConvFin (normMeasFn A) (indFn L) x) ((2 * m : ℕ) : ℝ≥0∞) ν ≤
            ENNReal.ofReal ε *
              eLpNorm (fun x ↦ mulConvFin (normMeasFn A) (indFn L) x *
                (1 - mulConvFin (normMeasFn A) (indFn L) x)) (m : ℝ≥0∞) μ ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ))) *
                eLpNorm (fun x ↦ mulConvFin (normMeasFn A) (indFn L) x *
                  (1 - mulConvFin (normMeasFn A) (indFn L) x)) 1 μ ^ (1 / (2 * (m : ℝ))) := by
  refine ⟨6401, by norm_num, ?_⟩
  intro G _ _ _ A L S hA hS ν μ m n hm hn hinv ε hε K hK
  classical
  obtain ⟨hε0, hε1⟩ := hε
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1m : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h1n : (1 : ℝ) ≤ (n : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hn
  have hK1 : 1 ≤ K := by
    obtain ⟨s, hs⟩ := hS
    have hsub : A.image (fun a ↦ s * a) ⊆ S * A := fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mul_mem_mul hs ha
    have hcard_eq : #(A.image fun a ↦ s * a) = #A :=
      Finset.card_image_of_injective A (mul_right_injective s)
    have hle : (#A : ℝ) ≤ K * (#A : ℝ) :=
      (Nat.cast_le.mpr (hcard_eq ▸ Finset.card_le_card hsub)).trans hK
    have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    nlinarith
  let g : G → ℝ := mulConvFin (normMeasFn A) (indFn L)
  let f : G → ℝ := fun x ↦ g x * (1 - g x)
  let Em : ℝ≥0∞ := eLpNorm f (m : ℝ≥0∞) μ
  let E1 : ℝ≥0∞ := eLpNorm f 1 μ
  by_cases htop : Em = ⊤ ∨ E1 = ⊤
  · refine ⟨S, Subset.rfl, ?_, fun t _ ↦ ?_⟩
    · have hexp_nonpos : -(6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) ≤ 0 :=
        neg_nonpos.mpr (by positivity)
      have hrpow_le1 : K ^ (-(6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hK1 hexp_nonpos
      calc 0.99 * K ^ (-(6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)) * (#S : ℝ)
          ≤ 0.99 * 1 * (#S : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le1 (by norm_num))
              (Nat.cast_nonneg _)
        _ ≤ (#S : ℝ) := by nlinarith [show (0 : ℝ) ≤ (#S : ℝ) from Nat.cast_nonneg _]
    · have hRHS_top :
          ENNReal.ofReal ε * Em ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ))) *
              E1 ^ (1 / (2 * (m : ℝ))) = ⊤ := by
        rcases htop with hEm | hE1
        · have h1 : Em ^ (1 / 2 : ℝ) = ⊤ := by rw [hEm, ENNReal.top_rpow_of_pos (by norm_num)]
          have hc : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε0).ne'
          rw [h1, ENNReal.mul_top hc, top_add]
        · have h2 : E1 ^ (1 / (2 * (m : ℝ))) = ⊤ := by
            rw [hE1, ENNReal.top_rpow_of_pos (by positivity)]
          have hc : ENNReal.ofReal (ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ))) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos hε0 _)
              (Real.rpow_pos_of_pos hn_pos _))).ne'
          rw [h2, ENNReal.mul_top hc, add_top]
      exact hRHS_top ▸ le_top
  · push Not at htop
    obtain ⟨hEm_top, hE1_top⟩ := htop
    let ε₀ : ℝ := ε / (2 * (n : ℝ))
    have hε₀_pos : 0 < ε₀ := div_pos hε0 (by positivity)
    let k : ℕ := Nat.ceil (6400 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)
    have hk_ge_real : 6400 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
    have h1_le_ratio : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by
      have hmn : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 := by nlinarith
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith
      exact (le_div_iff₀ (sq_pos_of_pos hε0)).mpr (by nlinarith)
    have hk : 1 ≤ k := by
      have h6400 : (6400 : ℝ) ≤ 6400 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by
        rw [mul_assoc, mul_div_assoc]; nlinarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast hk1
    have hkε₀ : 1600 * (m : ℝ) / ε₀ ^ 2 ≤ (k : ℝ) := by
      calc 1600 * (m : ℝ) / ε₀ ^ 2 = 6400 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by
            dsimp [ε₀]; field_simp; ring
        _ ≤ (k : ℝ) := hk_ge_real
    let B : ℝ≥0∞ := ENNReal.ofReal ε₀ * Em ^ (1 / 2 : ℝ) +
      ENNReal.ofReal (ε₀ ^ (2 - 1 / (m : ℝ))) * E1 ^ (1 / (2 * (m : ℝ)))
    let GoodSet : Finset (Fin k → G) := (Fintype.piFinset fun _ : Fin k ↦ A).filter fun a ↦
      eLpNorm (fun x ↦ mulConvFin (empiricalTupleFn a) (indFn L) x - g x)
        ((2 * m : ℕ) : ℝ≥0∞) μ ≤ B
    obtain ⟨b, T, hTS, hT_card, hT_good⟩ := shift_pigeonhole_good_tuples hA hS hK GoodSet
      (Finset.filter_subset _ _)
      (good_tuple_fraction_ge μ hA hm hk hε₀_pos hkε₀ hEm_top hE1_top)
    refine ⟨T, hTS, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ 6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by
        have hlt : (k : ℝ) < 6400 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        rw [show 6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 =
          6400 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 + (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 by ring]
        linarith
      have hrpow : K ^ (-(6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)) ≤ (K ^ k)⁻¹ := by
        rw [← Real.rpow_natCast K k, ← Real.rpow_neg (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hK1 (neg_le_neg hk_le)
      calc 0.99 * K ^ (-(6401 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)) * (#S : ℝ)
          ≤ 0.99 * (K ^ k)⁻¹ * (#S : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by norm_num))
              (Nat.cast_nonneg _)
        _ ≤ (#T : ℝ) := hT_card
    · let gb : G → ℝ := mulConvFin (empiricalTupleFn b) (indFn L)
      have hgb_B : ∀ t ∈ T,
          eLpNorm (fun x ↦ translateFn t gb x - g x) ((2 * m : ℕ) : ℝ≥0∞) μ ≤ B := by
        intro t ht
        have hmem := (Finset.mem_filter.mp (hT_good t ht)).2
        rw [show (fun x ↦ translateFn t gb x - g x) =
            fun x ↦ mulConvFin (empiricalTupleFn fun j ↦ t⁻¹ * b j) (indFn L) x - g x from
          funext fun x ↦ by rw [mulConvFin_empiricalTupleFn_inv_shift]]
        exact hmem
      intro t ht
      have h1T : (1 : G) ∈ powFinset (invMulFinset T) (n - n) := by
        rw [Nat.sub_self]; exact Finset.mem_singleton_self 1
      have hbound := telescoping_almostPeriod_bound hTS hS hm hinv g gb hgb_B n le_rfl t ht 1 h1T
      rw [translateMeasure_one] at hbound
      refine hbound.trans ?_
      have hterm1 : (n : ℝ≥0∞) * (2 * (ENNReal.ofReal ε₀ * Em ^ (1 / 2 : ℝ))) =
          ENNReal.ofReal ε * Em ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_natCast n, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp [ε₀]; field_simp
      have hterm2_real : (n : ℝ) * 2 * (ε₀ ^ (2 - 1 / (m : ℝ))) ≤
          ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ)) := by
        dsimp [ε₀]
        have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        have hexp_nn : 0 ≤ 1 - 1 / (m : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; exact h1m
        have hdiv : (2 * (n : ℝ)) / (2 * (n : ℝ)) ^ (2 - 1 / (m : ℝ)) =
            ((2 * (n : ℝ)) ^ (1 - 1 / (m : ℝ)))⁻¹ := by
          rw [show (2 * (n : ℝ)) / (2 * (n : ℝ)) ^ (2 - 1 / (m : ℝ)) =
                (2 * (n : ℝ)) ^ (1 : ℝ) / (2 * (n : ℝ)) ^ (2 - 1 / (m : ℝ)) by rw [Real.rpow_one],
              ← Real.rpow_sub h2n_pos, ← Real.rpow_neg h2n_pos.le]; congr 1; ring
        rw [Real.div_rpow hε0.le h2n_pos.le,
          show (n : ℝ) * 2 * (ε ^ (2 - 1 / (m : ℝ)) / (2 * (n : ℝ)) ^ (2 - 1 / (m : ℝ))) =
            ε ^ (2 - 1 / (m : ℝ)) * ((2 * (n : ℝ)) / (2 * (n : ℝ)) ^ (2 - 1 / (m : ℝ))) by ring,
          hdiv, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε0.le _)
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos h2n_pos _) (Real.rpow_pos_of_pos hn_pos _)).mpr
          (Real.rpow_le_rpow hn_pos.le (by linarith) hexp_nn)
      have hterm2 :
          (n : ℝ≥0∞) * (2 * (ENNReal.ofReal (ε₀ ^ (2 - 1 / (m : ℝ))) *
              E1 ^ (1 / (2 * (m : ℝ))))) ≤
            ENNReal.ofReal (ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ))) *
              E1 ^ (1 / (2 * (m : ℝ))) := by
        rw [← ENNReal.ofReal_natCast n, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hterm2_real) zero_le
      calc (n : ℝ≥0∞) * (2 * B)
          = (n : ℝ≥0∞) * (2 * (ENNReal.ofReal ε₀ * Em ^ (1 / 2 : ℝ))) +
              (n : ℝ≥0∞) * (2 * (ENNReal.ofReal (ε₀ ^ (2 - 1 / (m : ℝ))) *
                E1 ^ (1 / (2 * (m : ℝ))))) := by
            dsimp [B]; rw [mul_add, mul_add]
        _ ≤ ENNReal.ofReal ε * Em ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ))) *
                E1 ^ (1 / (2 * (m : ℝ))) := add_le_add hterm1.le hterm2

/-- Finite-group `normMeasLP` specialization of Theorem 6.5 (`almostPeriodicity_invariantMeasure`).
-/
theorem almostPeriodicity_invariantMeasure_finite :
    ∃ C > (0 : ℝ), ∀ {G : Type*} [Group G] [Fintype G] [MeasurableSpace G]
      [MeasurableSingletonClass G] {A L S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty)
      {ν μ : Measure G} [IsFiniteMeasure ν] [IsFiniteMeasure μ] {m n : ℕ} (hm : 1 ≤ m)
      (hn : 1 ≤ n) (hinv : IsSetInvariantPair (powFinset (invMulFinset S) n : Set G) ν μ)
      {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {K : ℝ}
      (hK : by classical exact (#(S * A) : ℝ) ≤ K * (#A : ℝ)),
      ∃ T ⊆ S,
        0.99 * K ^ (-(C * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2)) * (#S : ℝ) ≤ (#T : ℝ) ∧
        ∀ t ∈ powFinset (invMulFinset T) n,
          normMeasLP (fun x ↦ translateFn t (mulConv (normMeasFn A) (indFn L)) x -
            mulConv (normMeasFn A) (indFn L) x) ν (2 * m) ≤
            ε * (normMeasLP (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
                (1 - mulConv (normMeasFn A) (indFn L) x)) μ m) ^ (1 / 2 : ℝ) +
              ε ^ (2 - 1 / (m : ℝ)) *
                (normMeasLP (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
                  (1 - mulConv (normMeasFn A) (indFn L) x)) μ 1) ^ (1 / (2 * (m : ℝ))) /
                (n : ℝ) ^ (1 - 1 / (m : ℝ)) := by
  obtain ⟨C, hC, hap⟩ := almostPeriodicity_invariantMeasure
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ _ A L S hA hS ν μ _ _ m n hm hn hinv ε hε K hK
  let _ : DiscreteMeasurableSpace G := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  obtain ⟨T, hTS, hT_card, hT_bound⟩ := hap hA hS hm hn hinv hε hK
  refine ⟨T, hTS, hT_card, fun t ht ↦ ?_⟩
  have hbt := hT_bound t ht
  have hconv_eq : mulConvFin (normMeasFn A) (indFn L) = mulConv (normMeasFn A) (indFn L) :=
    funext fun x ↦ mulConvFin_eq_mulConv _ _ x
  rw [hconv_eq] at hbt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hLHS :
      eLpNorm (fun x ↦ translateFn t (mulConv (normMeasFn A) (indFn L)) x -
        mulConv (normMeasFn A) (indFn L) x) ((2 * m : ℕ) : ℝ≥0∞) ν =
      ENNReal.ofReal (normMeasLP (fun x ↦ translateFn t (mulConv (normMeasFn A) (indFn L)) x -
        mulConv (normMeasFn A) (indFn L) x) ν (2 * m)) := by
    rw [← ENNReal.ofReal_natCast (2 * m),
      show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
    exact eLpNorm_eq_ofReal_normMeasLP _ ν h2m_pos
  have hEm :
      eLpNorm (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
        (1 - mulConv (normMeasFn A) (indFn L) x)) (m : ℝ≥0∞) μ =
      ENNReal.ofReal (normMeasLP (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
        (1 - mulConv (normMeasFn A) (indFn L) x)) μ m) := by
    rw [← ENNReal.ofReal_natCast m]
    exact eLpNorm_eq_ofReal_normMeasLP _ μ hm_pos
  have hE1 :
      eLpNorm (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
        (1 - mulConv (normMeasFn A) (indFn L) x)) 1 μ =
      ENNReal.ofReal (normMeasLP (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
        (1 - mulConv (normMeasFn A) (indFn L) x)) μ 1) := by
    rw [← ENNReal.ofReal_one]
    exact eLpNorm_eq_ofReal_normMeasLP _ μ zero_lt_one
  have hcoeff_nn : 0 ≤ ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ)) :=
    div_nonneg (Real.rpow_nonneg hε.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ht1_nn :
      0 ≤ ε * (normMeasLP (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
          (1 - mulConv (normMeasFn A) (indFn L) x)) μ m) ^ (1 / 2 : ℝ) :=
    mul_nonneg hε.1.le (Real.rpow_nonneg (normMeasLP_nonneg _ μ _) _)
  have ht2_nn :
      0 ≤ (ε ^ (2 - 1 / (m : ℝ)) / (n : ℝ) ^ (1 - 1 / (m : ℝ))) *
          (normMeasLP (fun x ↦ mulConv (normMeasFn A) (indFn L) x *
            (1 - mulConv (normMeasFn A) (indFn L) x)) μ 1) ^ (1 / (2 * (m : ℝ))) :=
    mul_nonneg hcoeff_nn (Real.rpow_nonneg (normMeasLP_nonneg _ μ _) _)
  rw [hLHS, hEm, hE1,
    ENNReal.ofReal_rpow_of_nonneg (normMeasLP_nonneg _ μ _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (normMeasLP_nonneg _ μ _) (by positivity),
    ← ENNReal.ofReal_mul hε.1.le, ← ENNReal.ofReal_mul hcoeff_nn,
    ← ENNReal.ofReal_add ht1_nn ht2_nn] at hbt
  refine ((ENNReal.ofReal_le_ofReal_iff (add_nonneg ht1_nn ht2_nn)).mp hbt).trans_eq ?_
  rw [div_mul_eq_mul_div]

end AlmostPeriodicity

end Papers.arxiv_1810_12791
