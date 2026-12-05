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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution, Discrete $L^p$ Norms, and Three-Term Arithmetic Progression Counts

Formalizes the finite-group and additive-group notation and basic $L^p$ inequalities from Section 2
and Section 6 of Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds for Roth's theorem via
almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- Indicator $1_B$, normalized measure function $\mu_B = 1_B / |B|$, and empirical measure function
  $\mu_{\vec{a}} = \frac{1}{k} \sum_{j=1}^k 1_{\{a_j\}}$.
- Additive convolution $(f * g)(x) = \sum_{y \in G} f(y) g(x - y)$ and multiplicative convolution
  $(f * g)(x) = \sum_{y \in G} f(y) g(y^{-1} x)$.
- Subset $\ell^p(B)$, normalized $L^p(B)$, weighted $L^p(\mu)$, and supremum norms, plus the inner
  product $\langle f, g \rangle = \sum_{x \in G} f(x) g(x)$.
- Set dilation $2 \cdot B = \{2 x : x \in B\}$ and three-term arithmetic progression counts
  $T(A, B, C)$ and $T(A) = T(A, A, A)$, with
  $T(A, B, C) = \langle 1_A * 1_C, 1_{2 \cdot B} \rangle$.
- Minkowski triangle inequality, Hölder's inequality, and $L^p(B)$ nesting.

## Main declarations

- `Papers.arxiv_1810_12791.indFn`, `Papers.arxiv_1810_12791.normMeasFn`,
  `Papers.arxiv_1810_12791.empiricalTupleFn`,
  `Papers.arxiv_1810_12791.addConv`, `Papers.arxiv_1810_12791.mulConv`.
- `Papers.arxiv_1810_12791.normEllP`, `Papers.arxiv_1810_12791.normLP`,
  `Papers.arxiv_1810_12791.normMeasLP`, `Papers.arxiv_1810_12791.finSupNorm`,
  `Papers.arxiv_1810_12791.innerProd`.
- `Papers.arxiv_1810_12791.setDilationTwo`,
  `Papers.arxiv_1810_12791.threeAPCount`,
  `Papers.arxiv_1810_12791.threeAPCountSelf`,
  `Papers.arxiv_1810_12791.threeAPCount_eq_innerProd_addConv`.
- `Papers.arxiv_1810_12791.normLP_add_le`, `Papers.arxiv_1810_12791.normLP_sub_le`,
  `Papers.arxiv_1810_12791.innerProd_le_normLP_mul`,
  `Papers.arxiv_1810_12791.normLP_mono`,
  `Papers.arxiv_1810_12791.normMeasLP_add_le`,
  `Papers.arxiv_1810_12791.normMeasLP_sub_le`.

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 2 (lines 155–169): `indFn`, `normMeasFn`, `addConv`, `normEllP`, `normLP`, `finSupNorm`,
  `innerProd`, `setDilationTwo`, `threeAPCount`, `threeAPCountSelf`,
  `threeAPCount_eq_innerProd_addConv`, `normLP_add_le`, `innerProd_le_normLP_mul`, `normLP_mono`.
- Section 6 (lines 506–510): `normMeasLP`, `mulConv`, `empiricalTupleFn`, `normMeasLP_add_le`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Indicators, normalized densities, and convolutions -/

section IndicatorAndConv

/-- Real indicator function $1_B : G \to \mathbb{R}$ of a finite subset $B \subseteq G$. -/
noncomputable def indFn {G : Type*} (B : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ B then 1 else 0

theorem indFn_def {G : Type*} (B : Finset G) (x : G) :
    indFn B x = by classical exact if x ∈ B then 1 else 0 := rfl

@[simp, grind =]
theorem indFn_of_mem {G : Type*} {B : Finset G} {x : G} (hx : x ∈ B) :
    indFn B x = 1 := by
  classical
  simp [indFn, hx]

@[simp, grind =]
theorem indFn_of_notMem {G : Type*} {B : Finset G} {x : G} (hx : x ∉ B) :
    indFn B x = 0 := by
  classical
  simp [indFn, hx]

theorem indFn_nonneg {G : Type*} (B : Finset G) (x : G) : 0 ≤ indFn B x := by
  classical
  simp only [indFn]; split_ifs <;> norm_num

theorem indFn_le_one {G : Type*} (B : Finset G) (x : G) : indFn B x ≤ 1 := by
  classical
  simp only [indFn]; split_ifs <;> norm_num

theorem indFn_eq_zero_or_one {G : Type*} (B : Finset G) (x : G) :
    indFn B x = 0 ∨ indFn B x = 1 := by
  classical
  simp only [indFn]; split_ifs <;> simp

/-- Normalized probability measure weight $\mu_B = 1_B / |B|$. -/
noncomputable def normMeasFn {G : Type*} (B : Finset G) (x : G) : ℝ :=
  indFn B x / (#B : ℝ)

theorem normMeasFn_def {G : Type*} (B : Finset G) (x : G) :
    normMeasFn B x = indFn B x / (#B : ℝ) := rfl

theorem normMeasFn_nonneg {G : Type*} (B : Finset G) (x : G) : 0 ≤ normMeasFn B x :=
  div_nonneg (indFn_nonneg B x) (Nat.cast_nonneg _)

theorem sum_indFn {G : Type*} [Fintype G] (B : Finset G) :
    ∑ x : G, indFn B x = (#B : ℝ) := by
  classical
  simp only [indFn, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem sum_normMeasFn {G : Type*} [Fintype G] {B : Finset G} (hB : B.Nonempty) :
    ∑ x : G, normMeasFn B x = 1 := by
  simp only [normMeasFn, ← Finset.sum_div, sum_indFn]
  exact div_self (Nat.cast_ne_zero.mpr hB.card_pos.ne')

/-- Additive convolution $(f * g)(x) = \sum_{y \in G} f(y)\,g(x - y)$ on a finite additive group.
-/
def addConv {G α : Type*} [AddGroup G] [Fintype G] [Semiring α] (f g : G → α) (x : G) : α :=
  ∑ y : G, f y * g (x - y)

theorem addConv_def {G α : Type*} [AddGroup G] [Fintype G] [Semiring α] (f g : G → α) (x : G) :
    addConv f g x = ∑ y : G, f y * g (x - y) := rfl

/-- Multiplicative convolution $(f * g)(x) = \sum_{y \in G} f(y)\,g(y^{-1} x)$ on a finite group. -/
def mulConv {G α : Type*} [Group G] [Fintype G] [Semiring α] (f g : G → α) (x : G) : α :=
  ∑ y : G, f y * g (y⁻¹ * x)

theorem mulConv_def {G α : Type*} [Group G] [Fintype G] [Semiring α] (f g : G → α) (x : G) :
    mulConv f g x = ∑ y : G, f y * g (y⁻¹ * x) := rfl

/-- Empirical tuple density $\mu_{\vec{a}}(x) = \frac{1}{k} \sum_{j=1}^k 1_{\{a_j\}}(x)$. -/
noncomputable def empiricalTupleFn {G : Type*} {k : ℕ} (a : Fin k → G) (x : G) : ℝ := by
  classical
  exact (1 / (k : ℝ)) * ∑ j : Fin k, if x = a j then 1 else 0

theorem empiricalTupleFn_def {G : Type*} {k : ℕ} (a : Fin k → G) (x : G) :
    empiricalTupleFn a x = by
      classical exact (1 / (k : ℝ)) * ∑ j : Fin k, if x = a j then 1 else 0 :=
  rfl

theorem mulConv_empiricalTupleFn_eq {G : Type*} [Group G] [Fintype G] {k : ℕ} (a : Fin k → G)
    (L : Finset G) (x : G) :
    mulConv (empiricalTupleFn a) (indFn L) x =
      (1 / (k : ℝ)) * ∑ j : Fin k, indFn L ((a j)⁻¹ * x) := by
  classical
  simp only [mulConv, empiricalTupleFn, mul_ite, mul_one, mul_zero, Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ y : G, (if y = a j then (1 / (k : ℝ)) else 0) * indFn L (y⁻¹ * x) =
      if y = a j then (1 / (k : ℝ)) * indFn L ((a j)⁻¹ * x) else 0 := fun y ↦ by
    split_ifs with hy
    · subst hy; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mulConv_normMeasFn_eq {G : Type*} [Group G] [Fintype G] (A L : Finset G) (x : G) :
    mulConv (normMeasFn A) (indFn L) x = 𝔼 y ∈ A, indFn L (y⁻¹ * x) := by
  classical
  simp only [mulConv, normMeasFn, Finset.expect_eq_sum_div_card]
  have hterm : ∀ y : G, indFn A y / (#A : ℝ) * indFn L (y⁻¹ * x) =
      if y ∈ A then indFn L (y⁻¹ * x) / (#A : ℝ) else 0 := fun y ↦ by
    by_cases hy : y ∈ A
    · simp [hy, div_eq_inv_mul]
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]

theorem addConv_comm {G α : Type*} [AddCommGroup G] [Fintype G] [CommSemiring α]
    (f g : G → α) : addConv f g = addConv g f := by
  ext x
  simp only [addConv]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  simp [Equiv.subLeft_apply, mul_comm]

theorem addConv_assoc {G α : Type*} [AddCommGroup G] [Fintype G] [CommSemiring α]
    (f g h : G → α) : addConv (addConv f g) h = addConv f (addConv g h) := by
  ext x
  simp only [addConv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ ?_).symm
  simp only [Equiv.coe_addLeft]
  rw [add_sub_cancel_left, show x - (y + z) = x - y - z by abel, mul_assoc]

theorem addConv_add_right {G α : Type*} [AddGroup G] [Fintype G] [Semiring α]
    (f g h : G → α) : addConv f (g + h) = addConv f g + addConv f h := by
  ext x
  simp [addConv, mul_add, Finset.sum_add_distrib]

theorem addConv_sub_right {G α : Type*} [AddGroup G] [Fintype G] [Ring α]
    (f g h : G → α) : addConv f (g - h) = addConv f g - addConv f h := by
  ext x
  simp [addConv, mul_sub, Finset.sum_sub_distrib]

theorem addConv_smul_left {G α : Type*} [AddGroup G] [Fintype G] [CommSemiring α]
    (c : α) (f g : G → α) : addConv (fun x ↦ c * f x) g = fun x ↦ c * addConv f g x := by
  ext x
  simp [addConv, mul_assoc, Finset.mul_sum]

theorem addConv_smul_right {G α : Type*} [AddGroup G] [Fintype G] [CommSemiring α]
    (f g : G → α) (c : α) : addConv f (fun x ↦ c * g x) = fun x ↦ c * addConv f g x := by
  ext x
  simp [addConv, mul_left_comm, Finset.mul_sum]

theorem addConv_nonneg {G : Type*} [AddGroup G] [Fintype G] {f g : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) : 0 ≤ addConv f g x :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hf y) (hg (x - y))

theorem addConv_normMeasFn_le_one {G : Type*} [AddGroup G] [Fintype G]
    (A B : Finset G) (x : G) : addConv (normMeasFn A) (indFn B) x ≤ 1 := by
  by_cases hA : A.Nonempty
  · calc addConv (normMeasFn A) (indFn B) x
        ≤ ∑ y : G, normMeasFn A y * 1 := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (indFn_le_one B (x - y)) (normMeasFn_nonneg A y)
      _ = 1 := by simpa [mul_one] using sum_normMeasFn hA
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [addConv, normMeasFn, hA]

theorem addConv_indFn_normMeasFn_eq_expect {G : Type*} [AddCommGroup G] [Fintype G]
    (A B : Finset G) (x : G) :
    addConv (indFn A) (normMeasFn B) x = 𝔼 t ∈ B, indFn A (x - t) := by
  classical
  simp only [addConv, normMeasFn, div_eq_inv_mul]
  have h1 : ∀ y : G, indFn A y * ((#B : ℝ)⁻¹ * indFn B (x - y)) =
      (#B : ℝ)⁻¹ * (indFn A y * indFn B (x - y)) := fun y ↦ by ring
  simp_rw [h1, ← Finset.mul_sum, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  congr 1
  calc ∑ y : G, indFn A y * indFn B (x - y)
      = ∑ t : G, indFn A (x - t) * indFn B t :=
        Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ by simp [Equiv.subLeft_apply]
    _ = ∑ t ∈ B, indFn A (x - t) := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · exact Finset.sum_congr rfl fun t ht ↦ by simp [ht]
        · intro t _ ht; simp [ht]

theorem addConv_indFn_normMeasFn_nonneg {G : Type*} [AddGroup G] [Fintype G]
    (A B : Finset G) (x : G) : 0 ≤ addConv (indFn A) (normMeasFn B) x :=
  addConv_nonneg (indFn_nonneg A) (normMeasFn_nonneg B) x

theorem addConv_indFn_normMeasFn_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    (A B : Finset G) (x : G) : addConv (indFn A) (normMeasFn B) x ≤ 1 := by
  rw [addConv_comm]
  exact addConv_normMeasFn_le_one B A x

theorem addConv_indFn_normMeasFn_eq_density_inter {G : Type*} [AddCommGroup G] [Fintype G]
    (A B : Finset G) (x : G) :
    addConv (indFn A) (normMeasFn B) x =
      (by classical exact (#((A.map ⟨fun a ↦ x - a, sub_right_injective⟩) ∩ B) : ℝ) /
        (#B : ℝ)) := by
  classical
  rw [addConv_indFn_normMeasFn_eq_expect, Finset.expect_eq_sum_div_card]
  congr 1
  have hsum : ∑ t ∈ B, indFn A (x - t) = ∑ t ∈ B, if x - t ∈ A then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      by_cases ht : x - t ∈ A <;> simp [ht]
  rw [hsum, Finset.sum_boole]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨htB, htA⟩
    exact ⟨⟨x - t, htA, sub_sub_cancel x t⟩, htB⟩
  · rintro ⟨⟨a, haA, rfl⟩, htB⟩
    exact ⟨htB, by simpa using haA⟩

end IndicatorAndConv

/-! ### Discrete $\ell^p(B)$, $L^p(B)$, $L^p(\mu)$, $L^\infty$, and inner product -/

section NormsAndInner

/-- The subset $\ell^p(B)$ norm $\|f\|_{\ell^p(B)} = \bigl(\sum_{x \in B} \|f(x)\|^p\bigr)^{1/p}$.
-/
noncomputable def normEllP {G E : Type*} [NormedAddCommGroup E] (f : G → E)
    (B : Finset G) (p : ℝ) : ℝ :=
  (∑ x ∈ B, ‖f x‖ ^ p) ^ p⁻¹

theorem normEllP_def {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G) (p : ℝ) :
    normEllP f B p = (∑ x ∈ B, ‖f x‖ ^ p) ^ p⁻¹ := rfl

theorem normEllP_nonneg {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G) (p : ℝ) :
    0 ≤ normEllP f B p :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

theorem normEllP_rpow {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G)
    {p : ℝ} (hp : 0 < p) : normEllP f B p ^ p = ∑ x ∈ B, ‖f x‖ ^ p := by
  rw [normEllP, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- The normalized $L^p(B)$ norm
$\|f\|_{L^p(B)} = \bigl(\mathbb{E}_{x \in B} \|f(x)\|^p\bigr)^{1/p}$. -/
noncomputable def normLP {G E : Type*} [NormedAddCommGroup E] (f : G → E)
    (B : Finset G) (p : ℝ) : ℝ :=
  (𝔼 x ∈ B, ‖f x‖ ^ p) ^ p⁻¹

theorem normLP_def {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G) (p : ℝ) :
    normLP f B p = (𝔼 x ∈ B, ‖f x‖ ^ p) ^ p⁻¹ := rfl

theorem normLP_nonneg {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G) (p : ℝ) :
    0 ≤ normLP f B p :=
  Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

theorem normLP_rpow {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G)
    {p : ℝ} (hp : 0 < p) : normLP f B p ^ p = 𝔼 x ∈ B, ‖f x‖ ^ p := by
  rw [normLP, ← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem normEllP_eq_normLP_mul_card_rpow {G E : Type*} [NormedAddCommGroup E] (f : G → E)
    (B : Finset G) {p : ℝ} (hp : 0 < p) :
    normEllP f B p = normLP f B p * (#B : ℝ) ^ p⁻¹ := by
  by_cases hB : B.Nonempty
  · rw [normEllP, normLP, ← Real.mul_rpow (Finset.expect_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _), Finset.expect_eq_sum_div_card,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr hB.card_pos).ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    simp [normEllP, normLP, hB, Real.zero_rpow (inv_ne_zero hp.ne')]

/-- The measure-weighted $L^p(\mu)$ norm $\|f\|_{L^p(\mu)} =
\bigl(\sum_{x \in G} \mu(\{x\}).\mathrm{toReal} \cdot \|f(x)\|^p\bigr)^{1/p}$ on a finite group. -/
noncomputable def normMeasLP {G E : Type*} [MeasurableSpace G] [Fintype G] [NormedAddCommGroup E]
    (f : G → E) (μ : MeasureTheory.Measure G) (p : ℝ) : ℝ :=
  (∑ x : G, (μ {x}).toReal * ‖f x‖ ^ p) ^ p⁻¹

theorem normMeasLP_def {G E : Type*} [MeasurableSpace G] [Fintype G] [NormedAddCommGroup E]
    (f : G → E) (μ : MeasureTheory.Measure G) (p : ℝ) :
    normMeasLP f μ p = (∑ x : G, (μ {x}).toReal * ‖f x‖ ^ p) ^ p⁻¹ := rfl

theorem normMeasLP_nonneg {G E : Type*} [MeasurableSpace G] [Fintype G] [NormedAddCommGroup E]
    (f : G → E) (μ : MeasureTheory.Measure G) (p : ℝ) : 0 ≤ normMeasLP f μ p :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)) _

theorem normMeasLP_rpow {G E : Type*} [MeasurableSpace G] [Fintype G] [NormedAddCommGroup E]
    (f : G → E) (μ : MeasureTheory.Measure G) {p : ℝ} (hp : 0 < p) :
    normMeasLP f μ p ^ p = ∑ x : G, (μ {x}).toReal * ‖f x‖ ^ p := by
  rw [normMeasLP, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- The $\ell^\infty$ norm $\|f\|_\infty = \max_{x \in G} \|f(x)\|$ on a finite type $G$. -/
noncomputable def finSupNorm {G E : Type*} [Fintype G] [NormedAddCommGroup E] (f : G → E) : ℝ :=
  (Finset.univ.sup fun x : G ↦ (⟨‖f x‖, norm_nonneg _⟩ : NNReal) : NNReal)

theorem finSupNorm_nonneg {G E : Type*} [Fintype G] [NormedAddCommGroup E] (f : G → E) :
    0 ≤ finSupNorm f :=
  NNReal.coe_nonneg _

theorem norm_apply_le_finSupNorm {G E : Type*} [Fintype G] [NormedAddCommGroup E]
    (f : G → E) (x : G) : ‖f x‖ ≤ finSupNorm f := by
  exact_mod_cast Finset.le_sup (f := fun y : G ↦ (⟨‖f y‖, norm_nonneg _⟩ : NNReal))
    (Finset.mem_univ x)

theorem finSupNorm_le {G E : Type*} [Fintype G] [NormedAddCommGroup E] (f : G → E) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) : finSupNorm f ≤ C := by
  rw [finSupNorm, ← NNReal.coe_mk C hC, NNReal.coe_le_coe]
  exact Finset.sup_le fun x _ ↦ NNReal.coe_le_coe.mp (hf x)

theorem exists_eq_finSupNorm {G E : Type*} [Fintype G] [Nonempty G] [NormedAddCommGroup E]
    (f : G → E) : ∃ x : G, ‖f x‖ = finSupNorm f := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun y : G ↦ (⟨‖f y‖, norm_nonneg _⟩ : NNReal))
  exact ⟨x, congrArg NNReal.toReal hx.symm⟩

theorem normLP_le_finSupNorm {G E : Type*} [Fintype G] [NormedAddCommGroup E] (f : G → E)
    {B : Finset G} (hB : B.Nonempty) {p : ℝ} (hp : 0 < p) :
    normLP f B p ≤ finSupNorm f := by
  refine (Real.rpow_le_rpow_iff (normLP_nonneg f B p) (finSupNorm_nonneg f) hp).mp ?_
  rw [normLP_rpow f B hp]
  refine (Finset.expect_le_expect fun x _ ↦
    Real.rpow_le_rpow (norm_nonneg _) (norm_apply_le_finSupNorm f x) hp.le).trans_eq ?_
  rw [Finset.expect_const hB]

/-- The real inner product $\langle f, g \rangle = \sum_{x \in G} f(x) g(x)$. -/
def innerProd {G : Type*} [Fintype G] (f g : G → ℝ) : ℝ :=
  ∑ x : G, f x * g x

theorem innerProd_def {G : Type*} [Fintype G] (f g : G → ℝ) :
    innerProd f g = ∑ x : G, f x * g x := rfl

theorem innerProd_comm {G : Type*} [Fintype G] (f g : G → ℝ) :
    innerProd f g = innerProd g f := by
  simp [innerProd, mul_comm]

theorem innerProd_sub_left {G : Type*} [Fintype G] (f₁ f₂ g : G → ℝ) :
    innerProd (f₁ - f₂) g = innerProd f₁ g - innerProd f₂ g := by
  simp [innerProd, sub_mul, Finset.sum_sub_distrib]

theorem innerProd_addConv_adjoint {G : Type*} [AddCommGroup G] [Fintype G] (f g h : G → ℝ) :
    innerProd (addConv f g) h = innerProd f (fun y ↦ ∑ z : G, g z * h (y + z)) := by
  simp only [innerProd, addConv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply]
  rw [add_sub_cancel, mul_assoc]

end NormsAndInner

/-! ### Triangle inequality, Hölder's inequality, and nesting for $L^p$ norms -/

section LpInequalities

theorem normEllP_add_le {G E : Type*} [NormedAddCommGroup E] (f g : G → E)
    (B : Finset G) {p : ℝ} (hp : 1 ≤ p) :
    normEllP (f + g) B p ≤ normEllP f B p + normEllP g B p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : (∑ x ∈ B, ‖(f + g) x‖ ^ p) ^ p⁻¹ ≤ (∑ x ∈ B, (‖f x‖ + ‖g x‖) ^ p) ^ p⁻¹ :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun x _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f x) (g x)) hp0.le) (inv_nonneg.mpr hp0.le)
  have h2 := Real.Lp_add_le B (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖) hp
  have hnorm1 : ∀ (x : G), |‖f x‖ + ‖g x‖| = ‖f x‖ + ‖g x‖ := fun x ↦
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnorm2 : ∀ (u : G → E) (x : G), |‖u x‖| = ‖u x‖ := fun u x ↦
    abs_of_nonneg (norm_nonneg _)
  simp only [one_div, hnorm1, hnorm2] at h2
  exact h1.trans h2

theorem normLP_add_le {G E : Type*} [NormedAddCommGroup E] (f g : G → E)
    (B : Finset G) {p : ℝ} (hp : 1 ≤ p) :
    normLP (f + g) B p ≤ normLP f B p + normLP g B p := by
  by_cases hB : B.Nonempty
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hBp : (0 : ℝ) < (#B : ℝ) ^ p⁻¹ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hB.card_pos) _
    have h := normEllP_add_le f g B hp
    simp only [normEllP_eq_normLP_mul_card_rpow _ B hp0, ← add_mul] at h
    exact le_of_mul_le_mul_right h hBp
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    simp [normLP, hB, Real.zero_rpow (inv_ne_zero (zero_lt_one.trans_le hp).ne')]

theorem normLP_sub_le {G E : Type*} [NormedAddCommGroup E] (f g h : G → E)
    (B : Finset G) {p : ℝ} (hp : 1 ≤ p) :
    normLP (f - h) B p ≤ normLP (f - g) B p + normLP (g - h) B p := by
  have heq : f - h = (f - g) + (g - h) := by ext x; simp
  rw [heq]
  exact normLP_add_le (f - g) (g - h) B hp

theorem normMeasLP_add_le {G E : Type*} [MeasurableSpace G] [Fintype G] [NormedAddCommGroup E]
    (f g : G → E) (μ : MeasureTheory.Measure G) {p : ℝ} (hp : 1 ≤ p) :
    normMeasLP (f + g) μ p ≤ normMeasLP f μ p + normMeasLP g μ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw (x : G) : 0 ≤ (μ {x}).toReal := ENNReal.toReal_nonneg
  have h1 : (∑ x : G, (μ {x}).toReal * ‖(f + g) x‖ ^ p) ^ p⁻¹ ≤
      (∑ x : G, ((μ {x}).toReal ^ p⁻¹ * ‖f x‖ + (μ {x}).toReal ^ p⁻¹ * ‖g x‖) ^ p) ^ p⁻¹ := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hw x) (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_le_sum fun x _ ↦ ?_)
      (inv_nonneg.mpr hp0.le)
    rw [← mul_add, Real.mul_rpow (Real.rpow_nonneg (hw x) _) (by positivity),
      ← Real.rpow_mul (hw x), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le) (hw x)
  have h2 := Real.Lp_add_le (Finset.univ : Finset G)
    (fun x ↦ (μ {x}).toReal ^ p⁻¹ * ‖f x‖) (fun x ↦ (μ {x}).toReal ^ p⁻¹ * ‖g x‖) hp
  have habs : ∀ x : G, |(μ {x}).toReal ^ p⁻¹ * ‖f x‖ + (μ {x}).toReal ^ p⁻¹ * ‖g x‖| =
      (μ {x}).toReal ^ p⁻¹ * ‖f x‖ + (μ {x}).toReal ^ p⁻¹ * ‖g x‖ := fun x ↦
    abs_of_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg (hw x) _) (norm_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (hw x) _) (norm_nonneg _)))
  simp only [one_div, habs] at h2
  refine h1.trans (h2.trans_eq ?_)
  congr 1 <;> [skip; skip]
  · congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw x) _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hw x) _) (norm_nonneg _),
      ← Real.rpow_mul (hw x), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  · congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw x) _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hw x) _) (norm_nonneg _),
      ← Real.rpow_mul (hw x), inv_mul_cancel₀ hp0.ne', Real.rpow_one]

theorem normMeasLP_sub_le {G E : Type*} [MeasurableSpace G] [Fintype G] [NormedAddCommGroup E]
    (f g h : G → E) (μ : MeasureTheory.Measure G) {p : ℝ} (hp : 1 ≤ p) :
    normMeasLP (f - h) μ p ≤ normMeasLP (f - g) μ p + normMeasLP (g - h) μ p := by
  have heq : f - h = (f - g) + (g - h) := by ext x; simp
  rw [heq]
  exact normMeasLP_add_le (f - g) (g - h) μ hp

/-- Hölder's inequality for discrete averages over $B$:
$\bigl\lvert \mathbb{E}_{x \in B} f(x) g(x) \bigr\rvert \le \|f\|_{L^p(B)} \|g\|_{L^q(B)}$
whenever $p, q$ are conjugate Hölder exponents. -/
theorem abs_expect_mul_le_normLP_mul {G : Type*} (f g : G → ℝ) (B : Finset G) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    |𝔼 x ∈ B, f x * g x| ≤ normLP f B p * normLP g B q := by
  by_cases hB : B.Nonempty
  · have hp0 : 0 < p := hpq.pos
    have hq0 : 0 < q := hpq.symm.pos
    have hBp : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hhold := Real.inner_le_Lp_mul_Lq B (fun x ↦ |f x|) (fun x ↦ |g x|) hpq
    simp only [abs_abs] at hhold
    calc |𝔼 x ∈ B, f x * g x|
        = |∑ x ∈ B, f x * g x| / (#B : ℝ) := by
          rw [Finset.expect_eq_sum_div_card, abs_div, abs_of_pos hBp]
      _ ≤ (∑ x ∈ B, |f x| * |g x|) / (#B : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hBp.le
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun x _ ↦ abs_mul _ _)
      _ ≤ ((∑ x ∈ B, |f x| ^ p) ^ (1 / p) * (∑ x ∈ B, |g x| ^ q) ^ (1 / q)) / (#B : ℝ) :=
          div_le_div_of_nonneg_right hhold hBp.le
      _ = normLP f B p * normLP g B q := by
          simp only [normLP, Real.norm_eq_abs, Finset.expect_eq_sum_div_card,
            Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hBp.le,
            one_div]
          rw [div_mul_div_comm, ← Real.rpow_add hBp, hpq.inv_add_inv_eq_one, Real.rpow_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    simp [normLP, hB, Real.zero_rpow (inv_ne_zero hpq.pos.ne')]

/-- Monotonicity (nesting) of discrete $L^p(B)$ norms: for $0 < p \le q$,
$\|f\|_{L^p(B)} \le \|f\|_{L^q(B)}$. -/
theorem normLP_mono {G E : Type*} [NormedAddCommGroup E] (f : G → E) (B : Finset G) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) : normLP f B p ≤ normLP f B q := by
  by_cases hB : B.Nonempty
  · have hq : 0 < q := hp.trans_le hpq
    have hBp : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hr : 1 ≤ q / p := (one_le_div hp).mpr hpq
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow B (fun _ ↦ (#B : ℝ)⁻¹)
      (fun x ↦ ‖f x‖ ^ p) (fun _ _ ↦ inv_nonneg.mpr hBp.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hBp.ne'])
      (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hr
    simp only [← Finset.mul_sum, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp.ne'] at hmean
    have hexp_eq : ∀ u : G → ℝ, (#B : ℝ)⁻¹ * ∑ x ∈ B, u x = 𝔼 x ∈ B, u x := fun u ↦ by
      rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [hexp_eq, hexp_eq] at hmean
    refine (Real.rpow_le_rpow_iff (normLP_nonneg f B p) (normLP_nonneg f B q) hq).mp ?_
    rw [normLP_rpow f B hq, normLP, ← Real.rpow_mul
      (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), inv_mul_eq_div]
    exact hmean
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    simp [normLP, hB, Real.zero_rpow (inv_ne_zero hp.ne'),
      Real.zero_rpow (inv_ne_zero (hp.trans_le hpq).ne')]

end LpInequalities

/-! ### Three-term arithmetic progressions and set dilation -/

section ThreeAP

/-- Set dilation $2 \cdot B = \{2 x : x \in B\}$ as a `Finset G`. -/
noncomputable def setDilationTwo {G : Type*} [AddCommGroup G] (B : Finset G) : Finset G := by
  classical
  exact B.image fun x ↦ (2 : ℕ) • x

theorem setDilationTwo_def {G : Type*} [AddCommGroup G] (B : Finset G) :
    setDilationTwo B = by classical exact B.image fun x ↦ (2 : ℕ) • x := rfl

@[simp, grind =]
theorem mem_setDilationTwo_iff {G : Type*} [AddCommGroup G] {B : Finset G} {y : G} :
    y ∈ setDilationTwo B ↔ ∃ x ∈ B, (2 : ℕ) • x = y := by
  classical
  simp [setDilationTwo]

theorem two_nsmul_injective_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : Function.Injective (fun x : G ↦ (2 : ℕ) • x) := by
  intro x y hxy
  have hsub : (2 : ℕ) • (x - y) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.mpr hxy
  have hord : (Fintype.card G) • (x - y) = 0 := card_nsmul_eq_zero
  obtain ⟨k, hk⟩ := hodd
  have h1 : (1 : ℕ) • (x - y) = 0 := by
    calc (1 : ℕ) • (x - y)
        = (2 * k + 1) • (x - y) - (2 * k) • (x - y) := by
          rw [add_nsmul, one_nsmul, add_sub_cancel_left]
      _ = (Fintype.card G) • (x - y) - k • ((2 : ℕ) • (x - y)) := by
          rw [hk, ← mul_nsmul', mul_comm k 2]
      _ = 0 := by rw [hord, hsub, smul_zero, sub_zero]
  simpa [sub_eq_zero] using h1

theorem card_setDilationTwo_of_odd {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (B : Finset G) :
    #(setDilationTwo B) = #B := by
  classical
  rw [setDilationTwo, Finset.card_image_of_injective B (two_nsmul_injective_of_odd_card hodd)]

/-- Count $T(A, B, C)$ of three-term arithmetic progressions $(x, y, z) \in A \times B \times C$
satisfying $x + z = 2 y$. -/
noncomputable def threeAPCount {G : Type*} [AddCommGroup G] (A B C : Finset G) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, by classical exact if x + z = (2 : ℕ) • y then 1 else 0

/-- Self three-term progression count $T(A) = T(A, A, A)$. -/
noncomputable def threeAPCountSelf {G : Type*} [AddCommGroup G] (A : Finset G) : ℝ :=
  threeAPCount A A A

theorem threeAPCount_def {G : Type*} [AddCommGroup G] (A B C : Finset G) :
    threeAPCount A B C =
      ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, by classical exact if x + z = (2 : ℕ) • y then 1 else 0 := rfl

theorem threeAPCountSelf_def {G : Type*} [AddCommGroup G] (A : Finset G) :
    threeAPCountSelf A = threeAPCount A A A := rfl

theorem threeAPCount_nonneg {G : Type*} [AddCommGroup G] (A B C : Finset G) :
    0 ≤ threeAPCount A B C := by
  classical
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> norm_num

/-- Identity $T(A, B, C) = \langle 1_A * 1_C, 1_{2 \cdot B} \rangle$ in an odd-order finite abelian
group. -/
theorem threeAPCount_eq_innerProd_addConv {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A B C : Finset G) :
    threeAPCount A B C = innerProd (addConv (indFn A) (indFn C)) (indFn (setDilationTwo B)) := by
  classical
  have hinj := two_nsmul_injective_of_odd_card hodd
  have hrhs : innerProd (addConv (indFn A) (indFn C)) (indFn (setDilationTwo B)) =
      ∑ y ∈ B, ∑ x ∈ A, ∑ z ∈ C, (if x + z = (2 : ℕ) • y then (1 : ℝ) else 0) := by
    simp only [innerProd, addConv, Finset.sum_mul]
    calc ∑ w : G, ∑ x : G, indFn A x * indFn C (w - x) * indFn (setDilationTwo B) w
        = ∑ w ∈ setDilationTwo B, ∑ x : G, indFn A x * indFn C (w - x) := by
          rw [← Finset.sum_subset (Finset.subset_univ (setDilationTwo B))]
          · exact Finset.sum_congr rfl fun w hw ↦ by
              simp [indFn_of_mem hw]
          · intro w _ hw
            simp [hw]
      _ = ∑ y ∈ B, ∑ x : G, indFn A x * indFn C ((2 : ℕ) • y - x) := by
          rw [setDilationTwo, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      _ = ∑ y ∈ B, ∑ x ∈ A, ∑ z ∈ C, (if x + z = (2 : ℕ) • y then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp only [indFn_of_mem hx, one_mul]
            by_cases hmem : (2 : ℕ) • y - x ∈ C
            · rw [indFn_of_mem hmem]
              symm
              rw [Finset.sum_eq_single ((2 : ℕ) • y - x)]
              · simp [add_sub_cancel]
              · intro z _ hne
                exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (by rw [← heq]; abel))
              · intro hc; exact absurd hmem hc
            · rw [indFn_of_notMem hmem]
              symm
              exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.mpr fun heq ↦
                False.elim (hmem (by have hzeq : (2 : ℕ) • y - x = z := by rw [← heq]; abel
                                     rwa [hzeq]))
          · intro x _ hx; simp [hx]
  rw [hrhs, threeAPCount]
  rw [Finset.sum_comm]

theorem threeAPCount_mono {G : Type*} [AddCommGroup G] {A₁ A₂ B₁ B₂ C₁ C₂ : Finset G}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    threeAPCount A₁ B₁ C₁ ≤ threeAPCount A₂ B₂ C₂ := by
  classical
  let φ : G → G → G → ℝ := fun x y z ↦ if x + z = (2 : ℕ) • y then 1 else 0
  have hnn : ∀ x y z : G, 0 ≤ φ x y z := fun x y z ↦ by dsimp [φ]; split_ifs <;> norm_num
  have hC_le : ∀ x y : G, ∑ z ∈ C₁, φ x y z ≤ ∑ z ∈ C₂, φ x y z := fun x y ↦
    Finset.sum_le_sum_of_subset_of_nonneg hC fun z _ _ ↦ hnn x y z
  have hB_le : ∀ x : G, (∑ y ∈ B₁, ∑ z ∈ C₁, φ x y z) ≤ ∑ y ∈ B₂, ∑ z ∈ C₂, φ x y z := fun x ↦
    (Finset.sum_le_sum fun y _ ↦ hC_le x y).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ ↦
        Finset.sum_nonneg fun z _ ↦ hnn x y z)
  exact (Finset.sum_le_sum fun x _ ↦ hB_le x).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ ↦
      Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ hnn x y z)

theorem threeAPCount_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t : G) (A B C : Finset G) :
    threeAPCount (A.image (· + t)) (B.image (· + t)) (C.image (· + t)) = threeAPCount A B C := by
  simp only [threeAPCount]
  rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have heq : (x + t) + (z + t) = (2 : ℕ) • (y + t) ↔ x + z = (2 : ℕ) • y := by
    rw [smul_add, two_nsmul, two_nsmul]
    constructor <;> intro h
    · have h1 : (x + t) + (z + t) = x + z + (t + t) := by abel
      have h2 : y + y + (t + t) = y + t + (y + t) := by abel
      rw [h1, h2] at h
      exact add_right_cancel (h.trans (by abel))
    · have h1 : (x + t) + (z + t) = x + z + (t + t) := by abel
      have h2 : y + y + (t + t) = y + t + (y + t) := by abel
      rw [h1, h, h2]
  rw [heq]

theorem threeAPCountSelf_mono {G : Type*} [AddCommGroup G] {A B : Finset G} (hAB : A ⊆ B) :
    threeAPCountSelf A ≤ threeAPCountSelf B :=
  threeAPCount_mono hAB hAB hAB

theorem threeAPCountSelf_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t : G) (A : Finset G) :
    threeAPCountSelf (A.image (· + t)) = threeAPCountSelf A :=
  threeAPCount_translate t A A A

end ThreeAP

end Papers.arxiv_1810_12791
