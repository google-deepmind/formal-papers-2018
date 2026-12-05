module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Zhang, "Weighted Super Poincare
   Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution",
   arXiv:1810.09359, https://arxiv.org/abs/1810.09359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_09359.InfiniteDirichlet
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Cylindrical Functions, Directional Partial Derivatives, and Infinite-Dimensional Forms

This module formalizes the smooth cylindrical test function space
$\mathcal{F}C^p(\Delta^{(\infty)})$, directional partial derivatives on `InfiniteSimplex`, and the
infinite-dimensional Dirichlet forms and generators from Weiwei Zhang (`arXiv:1810.09359`,
`main.tex:104-118, 181, 246`):

* `IsCylindricalC`: the space $\mathcal{F}C^p(\Delta^{(\infty)})$ of functions depending on finitely
  many coordinates through a $C^p$ map on $\mathbb{R}^m$, together with continuity, uniform
  boundedness via compactness of `finiteSimplex`, conversion to `BoundedContinuousFunction`, and
  integrability against any finite measure.
* `shiftCoord`, `partialDerivInf`, `secondPartialDerivInf`: directional partial derivatives along
  coordinate perturbations, matching `fderiv` along coordinate vectors on `openInfiniteSimplex`.
* `weightedFirstTypeFormInf`, `firstTypeFormInf`, `weightedSecondTypeFormInf`,
  `secondTypeFormInf`, `firstTypeGeneratorInf`, `secondTypeGeneratorInf`: the first- and
  second-type infinite-dimensional Dirichlet forms, weighted variants, and diffusion generators,
  together with vanishing on constants and coordinate evaluation formulas.
-/

public section

noncomputable section

open scoped Topology ContDiff
open Filter MeasureTheory Set Finset

namespace Papers.arxiv_1810_09359

/-! ### Smooth cylindrical functions `ℱC^p(Δ^{(∞)})` -/

/-- The space of `C^p` cylindrical functions on `InfiniteSimplex`: functions depending only on
the first `m` coordinates (`0 < m`) through a `C^p` map `f : (Fin m → ℝ) → ℝ`. -/
def IsCylindricalC (p : ℕ∞ω) (F : InfiniteSimplex → ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ f : (Fin m → ℝ) → ℝ,
    ContDiff ℝ p f ∧ ∀ x : InfiniteSimplex, F x = f (InfiniteSimplex.truncCoord m x)

theorem isCylindricalC_iff {p : ℕ∞ω} {F : InfiniteSimplex → ℝ} :
    IsCylindricalC p F ↔
      ∃ m : ℕ, 0 < m ∧ ∃ f : (Fin m → ℝ) → ℝ,
        ContDiff ℝ p f ∧ ∀ x : InfiniteSimplex, F x = f (InfiniteSimplex.truncCoord m x) :=
  Iff.rfl

theorem isCylindricalC_const (p : ℕ∞ω) (c : ℝ) : IsCylindricalC p (fun _ ↦ c) :=
  ⟨1, one_pos, fun _ ↦ c, contDiff_const, fun _ ↦ rfl⟩

theorem isCylindricalC_coord (p : ℕ∞ω) (k : ℕ) : IsCylindricalC p (fun x ↦ x.coord k) := by
  refine ⟨k + 1, Nat.succ_pos k, fun z ↦ z ⟨k, Nat.lt_succ_self k⟩, contDiff_apply ℝ _ _,
    fun x ↦ ?_⟩
  simp [InfiniteSimplex.truncCoord_apply]

theorem IsCylindricalC.mono {p q : ℕ∞ω} (hpq : q ≤ p) {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC p F) : IsCylindricalC q F := by
  rcases hF with ⟨m, hm, f, hf, hEq⟩
  exact ⟨m, hm, f, hf.of_le hpq, hEq⟩

theorem IsCylindricalC.continuous {p : ℕ∞ω} {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC p F) : Continuous F := by
  rcases hF with ⟨m, _, f, hf, hEq⟩
  have hF_eq : F = fun x ↦ f (InfiniteSimplex.truncCoord m x) := funext hEq
  rw [hF_eq]
  exact hf.continuous.comp (InfiniteSimplex.continuous_truncCoord m)

theorem IsCylindricalC.bounded {p : ℕ∞ω} {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC p F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : InfiniteSimplex, |F x| ≤ C := by
  rcases hF with ⟨m, _, f, hf, hEq⟩
  obtain ⟨C, hC⟩ := (isCompact_finiteSimplex m).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  rw [hEq x, ← Real.norm_eq_abs]
  exact (hC _ (InfiniteSimplex.truncCoord_mem_finiteSimplex m x)).trans (le_max_left C 0)

/-- Package a `C^p` cylindrical function as a `BoundedContinuousFunction`. -/
def IsCylindricalC.toBCF {p : ℕ∞ω} {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC p F) : BoundedContinuousFunction InfiniteSimplex ℝ :=
  let C := hF.bounded.choose
  let hC := hF.bounded.choose_spec
  BoundedContinuousFunction.mkOfBound ⟨F, hF.continuous⟩ (2 * C) fun x y ↦ by
    rw [ContinuousMap.coe_mk, Real.dist_eq]
    calc |F x - F y| ≤ |F x| + |F y| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC.2 x) (hC.2 y)
      _ = 2 * C := (two_mul C).symm

@[simp]
theorem IsCylindricalC.toBCF_apply {p : ℕ∞ω} {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC p F) (x : InfiniteSimplex) : hF.toBCF x = F x := by
  simp only [IsCylindricalC.toBCF, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]

theorem IsCylindricalC.integrable {p : ℕ∞ω} {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC p F) (μ : Measure InfiniteSimplex) [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨C, _, hC⟩ := hF.bounded
  exact Integrable.of_bound hF.continuous.aestronglyMeasurable C
    (ae_of_all μ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-! ### Coordinate shift and directional partial derivatives on `InfiniteSimplex` -/

/-- Perturb the `i`-th coordinate of `x : InfiniteSimplex` by `t : ℝ`, clipped onto
`InfiniteSimplex`. -/
def shiftCoord (x : InfiniteSimplex) (i : ℕ) (t : ℝ) : InfiniteSimplex :=
  InfiniteSimplex.clipSeq (Function.update x.coord i (x.coord i + t))

theorem shiftCoord_def (x : InfiniteSimplex) (i : ℕ) (t : ℝ) :
    shiftCoord x i t =
      InfiniteSimplex.clipSeq (Function.update x.coord i (x.coord i + t)) := by
  simp only [shiftCoord]

@[simp]
theorem shiftCoord_zero (x : InfiniteSimplex) (i : ℕ) : shiftCoord x i 0 = x := by
  ext k
  rw [shiftCoord, add_zero, Function.update_eq_self]
  exact InfiniteSimplex.coord_clipSeq_of_bounds x.coord_nonneg x.sum_range_coord_le_one k

private theorem shiftCoord_ball_mem {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Metric.ball (0 : ℝ) δ,
      (∀ k : ℕ, (shiftCoord x i t).coord k = Function.update x.coord i (x.coord i + t) k) ∧
      (∀ k : ℕ, 0 < (shiftCoord x i t).coord k) ∧
      ∑' k : ℕ, (shiftCoord x i t).coord k < 1 := by
  rw [InfiniteSimplex.mem_openInfiniteSimplex_iff] at hx
  obtain ⟨hx_pos, hx_sum⟩ := hx
  let δ := min (x.coord i) (1 - ∑' k, x.coord k)
  have hδ : 0 < δ := lt_min (hx_pos i) (sub_pos.2 hx_sum)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht_coord : |t| < x.coord i := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_sum : |t| < 1 - ∑' k, x.coord k := lt_of_lt_of_le ht (min_le_right _ _)
  have hcoord_pos : 0 < x.coord i + t := by
    linarith [(abs_lt.1 ht_coord).1]
  have hsum_lt : (∑' k, x.coord k) + t < 1 := by
    linarith [(abs_lt.1 ht_sum).2]
  let u : ℕ → ℝ := Function.update x.coord i (x.coord i + t)
  have hu_eq : u = fun k ↦ x.coord k + if k = i then t else 0 := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp [u]
    · simp [u, hk]
  have hu_pos (k : ℕ) : 0 < u k := by
    by_cases hk : k = i
    · subst hk
      simpa [u] using hcoord_pos
    · simpa [u, hk] using hx_pos k
  have hu_nonneg (k : ℕ) : 0 ≤ u k := (hu_pos k).le
  have hu_hasSum : HasSum u ((∑' k, x.coord k) + t) := by
    have h1 : HasSum x.coord (∑' k, x.coord k) := x.summable_coord.hasSum
    have h2 : HasSum (fun k : ℕ ↦ if k = i then t else 0) t := hasSum_ite_eq i t
    rw [hu_eq]
    exact h1.add h2
  have hu_range (n : ℕ) : ∑ k ∈ range n, u k ≤ 1 := by
    have hsplit : ∑ k ∈ range n, u k =
        (∑ k ∈ range n, x.coord k) + ∑ k ∈ range n, (if k = i then t else 0) := by
      rw [hu_eq]
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, Finset.sum_ite_eq']
    split_ifs with hin
    · have hle : ∑ k ∈ range n, x.coord k ≤ ∑' k, x.coord k :=
        x.summable_coord.sum_le_tsum (range n) fun k _ ↦ x.coord_nonneg k
      linarith
    · rw [add_zero]
      exact x.sum_range_coord_le_one n
  have hclip (k : ℕ) : (shiftCoord x i t).coord k = u k := by
    rw [shiftCoord]
    exact InfiniteSimplex.coord_clipSeq_of_bounds hu_nonneg hu_range k
  refine ⟨hclip, fun k ↦ by rw [hclip k]; exact hu_pos k, ?_⟩
  have htsum : ∑' k, (shiftCoord x i t).coord k = ∑' k, u k := tsum_congr hclip
  rw [htsum, hu_hasSum.tsum_eq]
  exact hsum_lt

theorem shiftCoord_coord_eventuallyEq {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k : ℕ,
      (shiftCoord x i t).coord k = Function.update x.coord i (x.coord i + t) k := by
  obtain ⟨δ, hδ, hprops⟩ := shiftCoord_ball_mem hx i
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ (hprops t ht).1

theorem shiftCoord_mem_openInfiniteSimplex {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), shiftCoord x i t ∈ InfiniteSimplex.openInfiniteSimplex := by
  obtain ⟨δ, hδ, hprops⟩ := shiftCoord_ball_mem hx i
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ ?_
  rw [InfiniteSimplex.mem_openInfiniteSimplex_iff]
  exact ⟨(hprops t ht).2.1, (hprops t ht).2.2⟩

theorem truncCoord_shiftCoord_eventuallyEq {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i m : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      InfiniteSimplex.truncCoord m (shiftCoord x i t) =
        if hi : i < m then InfiniteSimplex.truncCoord m x + t • Pi.single ⟨i, hi⟩ 1
        else InfiniteSimplex.truncCoord m x := by
  filter_upwards [shiftCoord_coord_eventuallyEq hx i] with t ht
  ext j
  rw [InfiniteSimplex.truncCoord_apply, ht j.1]
  by_cases hi : i < m
  · rw [dite_eq_left hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      InfiniteSimplex.truncCoord_apply, Function.update_apply]
    by_cases hji : j.1 = i
    · have hj : j = ⟨i, hi⟩ := Fin.ext hji
      subst hj
      simp
    · have hj : j ≠ ⟨i, hi⟩ := fun h ↦ hji (congrArg Fin.val h)
      simp [hji, Pi.single_eq_of_ne hj]
  · rw [dite_eq_right hi, InfiniteSimplex.truncCoord_apply, Function.update_apply]
    have hji : j.1 ≠ i := by omega
    simp [hji]

/-- Directional partial derivative of `F : InfiniteSimplex → ℝ` along coordinate `i` at `x`. -/
def partialDerivInf (i : ℕ) (F : InfiniteSimplex → ℝ) (x : InfiniteSimplex) : ℝ :=
  deriv (fun t : ℝ ↦ F (shiftCoord x i t)) 0

theorem partialDerivInf_def (i : ℕ) (F : InfiniteSimplex → ℝ) (x : InfiniteSimplex) :
    partialDerivInf i F x = deriv (fun t : ℝ ↦ F (shiftCoord x i t)) 0 := by
  simp only [partialDerivInf]

/-- Second directional partial derivative of `F : InfiniteSimplex → ℝ` along `(i, j)` at `x`. -/
def secondPartialDerivInf (i j : ℕ) (F : InfiniteSimplex → ℝ) (x : InfiniteSimplex) : ℝ :=
  partialDerivInf j (partialDerivInf i F) x

theorem secondPartialDerivInf_def (i j : ℕ) (F : InfiniteSimplex → ℝ) (x : InfiniteSimplex) :
    secondPartialDerivInf i j F x = partialDerivInf j (partialDerivInf i F) x := by
  simp only [secondPartialDerivInf]

@[simp]
theorem partialDerivInf_const (i : ℕ) (c : ℝ) (x : InfiniteSimplex) :
    partialDerivInf i (fun _ ↦ c) x = 0 := by
  simp [partialDerivInf]

@[simp]
theorem secondPartialDerivInf_const (i j : ℕ) (c : ℝ) (x : InfiniteSimplex) :
    secondPartialDerivInf i j (fun _ ↦ c) x = 0 := by
  rw [secondPartialDerivInf, partialDerivInf]
  simp only [partialDerivInf_const, deriv_const]

theorem partialDerivInf_eq_zero_of_ge {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {F : InfiniteSimplex → ℝ} (hF : ∀ y, F y = f (InfiniteSimplex.truncCoord m y))
    {x : InfiniteSimplex} (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) {i : ℕ}
    (hi : m ≤ i) : partialDerivInf i F x = 0 := by
  have hnot : ¬ i < m := not_lt.2 hi
  have hev : (fun t : ℝ ↦ F (shiftCoord x i t)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ f (InfiniteSimplex.truncCoord m x) := by
    filter_upwards [truncCoord_shiftCoord_eventuallyEq hx i m] with t ht
    rw [hF, ht, dite_eq_right hnot]
  rw [partialDerivInf, hev.deriv_eq, deriv_const]

theorem partialDerivInf_eq_fderiv {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i : ℕ) :
    partialDerivInf i (fun y ↦ f (InfiniteSimplex.truncCoord m y)) x =
      if hi : i < m then fderiv ℝ f (InfiniteSimplex.truncCoord m x) (Pi.single ⟨i, hi⟩ 1)
      else 0 := by
  by_cases hi : i < m
  · rw [dite_eq_left hi]
    let g : ℝ → Fin m → ℝ :=
      fun t ↦ InfiniteSimplex.truncCoord m x + t • Pi.single (⟨i, hi⟩ : Fin m) (1 : ℝ)
    have hev : (fun t : ℝ ↦ f (InfiniteSimplex.truncCoord m (shiftCoord x i t))) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ f (g t) := by
      filter_upwards [truncCoord_shiftCoord_eventuallyEq hx i m] with t ht
      rw [ht, dite_eq_left hi]
    have hf_at : HasFDerivAt f (fderiv ℝ f (InfiniteSimplex.truncCoord m x))
        (InfiniteSimplex.truncCoord m x) :=
      (hf.differentiable one_ne_zero (InfiniteSimplex.truncCoord m x)).hasFDerivAt
    have hg : HasDerivAt g (Pi.single (⟨i, hi⟩ : Fin m) (1 : ℝ)) 0 := by
      have hg0 := ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (⟨i, hi⟩ : Fin m) (1 : ℝ))).const_add (InfiniteSimplex.truncCoord m x)
      simpa only [id_eq, one_smul] using hg0
    have hg0 : g 0 = InfiniteSimplex.truncCoord m x := by simp [g]
    rw [← hg0] at hf_at
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (g t))
        (fderiv ℝ f (g 0) (Pi.single ⟨i, hi⟩ 1)) 0 :=
      hf_at.comp_hasDerivAt 0 hg
    rw [hg0] at hcomp
    rw [partialDerivInf, hev.deriv_eq, hcomp.deriv]
  · rw [dite_eq_right hi]
    exact partialDerivInf_eq_zero_of_ge (fun _ ↦ rfl) hx (not_lt.1 hi)

theorem secondPartialDerivInf_eq_fderiv {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i j : ℕ) :
    secondPartialDerivInf i j (fun y ↦ f (InfiniteSimplex.truncCoord m y)) x =
      if hi : i < m then
        if hj : j < m then
          fderiv ℝ (fun z ↦ fderiv ℝ f z (Pi.single ⟨i, hi⟩ 1))
            (InfiniteSimplex.truncCoord m x) (Pi.single ⟨j, hj⟩ 1)
        else 0
      else 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [secondPartialDerivInf]
  by_cases hi : i < m
  · rw [dite_eq_left hi]
    let g₁ : (Fin m → ℝ) → ℝ := fun z ↦ fderiv ℝ f z (Pi.single ⟨i, hi⟩ 1)
    have hev : (fun t : ℝ ↦
        partialDerivInf i (fun y ↦ f (InfiniteSimplex.truncCoord m y)) (shiftCoord x j t)) =ᶠ[
          𝓝 (0 : ℝ)]
        fun t ↦ g₁ (InfiniteSimplex.truncCoord m (shiftCoord x j t)) := by
      filter_upwards [shiftCoord_mem_openInfiniteSimplex hx j] with t ht
      rw [partialDerivInf_eq_fderiv hf1 ht i, dite_eq_left hi]
    have hf2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := by rwa [one_add_one_eq_two]
    have hfderiv : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.1 hf2).2.2
    have hg₁ : ContDiff ℝ 1 g₁ := by
      change ContDiff ℝ 1 fun z ↦
        ContinuousLinearMap.apply ℝ ℝ (Pi.single (⟨i, hi⟩ : Fin m) (1 : ℝ)) (fderiv ℝ f z)
      exact hfderiv.continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single (⟨i, hi⟩ : Fin m) (1 : ℝ)))
    rw [partialDerivInf, hev.deriv_eq]
    exact partialDerivInf_eq_fderiv hg₁ hx j
  · rw [dite_eq_right hi]
    have hev : (fun t : ℝ ↦
        partialDerivInf i (fun y ↦ f (InfiniteSimplex.truncCoord m y)) (shiftCoord x j t)) =ᶠ[
          𝓝 (0 : ℝ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [shiftCoord_mem_openInfiniteSimplex hx j] with t ht
      rw [partialDerivInf_eq_fderiv hf1 ht i, dite_eq_right hi]
    rw [partialDerivInf, hev.deriv_eq, deriv_const]

theorem partialDerivInf_eq_partialDerivFin {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i : ℕ) :
    partialDerivInf i (fun y ↦ f (InfiniteSimplex.truncCoord m y)) x =
      if hi : i < m then partialDerivFin m ⟨i, hi⟩ f (InfiniteSimplex.truncCoord m x)
      else 0 := by
  rw [partialDerivInf_eq_fderiv hf hx i]
  split_ifs with hi
  · rw [partialDerivFin_def]
  · rfl

theorem secondPartialDerivInf_eq_secondPartialDerivFin {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i j : ℕ) :
    secondPartialDerivInf i j (fun y ↦ f (InfiniteSimplex.truncCoord m y)) x =
      if hi : i < m then
        if hj : j < m then
          secondPartialDerivFin m ⟨i, hi⟩ ⟨j, hj⟩ f (InfiniteSimplex.truncCoord m x)
        else 0
      else 0 := by
  rw [secondPartialDerivInf_eq_fderiv hf hx i j]
  split_ifs with hi hj
  · have hp : partialDerivFin m ⟨i, hi⟩ f = fun z ↦ fderiv ℝ f z (Pi.single ⟨i, hi⟩ 1) :=
      funext fun z ↦ partialDerivFin_def m ⟨i, hi⟩ f z
    rw [secondPartialDerivFin_def, partialDerivFin_def, hp]
  · rfl
  · rfl

theorem partialDerivInf_coord {x : InfiniteSimplex}
    (hx : x ∈ InfiniteSimplex.openInfiniteSimplex) (i k : ℕ) :
    partialDerivInf i (fun y ↦ y.coord k) x = if i = k then 1 else 0 := by
  let f : (Fin (k + 1) → ℝ) → ℝ := fun z ↦ z ⟨k, Nat.lt_succ_self k⟩
  have hf : ContDiff ℝ 1 f := contDiff_apply ℝ _ _
  have hfun : (fun y : InfiniteSimplex ↦ y.coord k) =
      fun y ↦ f (InfiniteSimplex.truncCoord (k + 1) y) := by
    funext y
    simp [f, InfiniteSimplex.truncCoord_apply]
  rw [hfun, partialDerivInf_eq_fderiv hf hx i]
  by_cases hi : i < k + 1
  · rw [dite_eq_left hi]
    have hfd : fderiv ℝ f (InfiniteSimplex.truncCoord (k + 1) x) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
          ⟨k, Nat.lt_succ_self k⟩ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
        ⟨k, Nat.lt_succ_self k⟩).hasFDerivAt.fderiv
    rw [hfd, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hik : i = k
    · subst hik
      simp
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨i, hi⟩ := fun h ↦
        hik (congrArg Fin.val h).symm
      simp [hik, hne]
  · have hik : i ≠ k := by omega
    simp [hi, hik]

/-! ### Infinite-dimensional Dirichlet forms and generators -/

/-- Weighted first-type infinite-dimensional Dirichlet form. -/
def weightedFirstTypeFormInf (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (γ : ℕ → ℝ)
    (f g : InfiniteSimplex → ℝ) : ℝ :=
  ∫ y, ∑' i : ℕ,
      γ i * y.coord i * y.oneSubNorm * partialDerivInf i f y * partialDerivInf i g y
    ∂infiniteDirichletMeasure α αInf hα hsum hαInf

theorem weightedFirstTypeFormInf_def (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (γ : ℕ → ℝ)
    (f g : InfiniteSimplex → ℝ) :
    weightedFirstTypeFormInf α αInf hα hsum hαInf γ f g =
      ∫ y, ∑' i : ℕ,
          γ i * y.coord i * y.oneSubNorm * partialDerivInf i f y * partialDerivInf i g y
        ∂infiniteDirichletMeasure α αInf hα hsum hαInf := by
  simp only [weightedFirstTypeFormInf]

/-- Unweighted first-type infinite-dimensional Dirichlet form. -/
def firstTypeFormInf (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (hαInf : 0 < αInf) (f g : InfiniteSimplex → ℝ) : ℝ :=
  ∫ x, x.oneSubNorm * ∑' i : ℕ, x.coord i * partialDerivInf i f x * partialDerivInf i g x
    ∂infiniteDirichletMeasure α αInf hα hsum hαInf

theorem firstTypeFormInf_def (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (hαInf : 0 < αInf) (f g : InfiniteSimplex → ℝ) :
    firstTypeFormInf α αInf hα hsum hαInf f g =
      ∫ x, x.oneSubNorm * ∑' i : ℕ, x.coord i * partialDerivInf i f x * partialDerivInf i g x
        ∂infiniteDirichletMeasure α αInf hα hsum hαInf := by
  simp only [firstTypeFormInf]

/-- Weighted second-type infinite-dimensional Dirichlet form. -/
def weightedSecondTypeFormInf (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (n : ℕ) (γ : ℕ → ℝ)
    (f g : InfiniteSimplex → ℝ) : ℝ :=
  ∫ y, ∑' i : ℕ, ∑' j : ℕ,
      (1 - ∑' k : ℕ, y.coord (n + k))⁻¹ *
        (γ i * γ j * y.coord i * ((if i = j then 1 else 0) - y.coord j) *
          partialDerivInf i f y * partialDerivInf j g y)
    ∂infiniteDirichletMeasure α αInf hα hsum hαInf

theorem weightedSecondTypeFormInf_def (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (n : ℕ) (γ : ℕ → ℝ)
    (f g : InfiniteSimplex → ℝ) :
    weightedSecondTypeFormInf α αInf hα hsum hαInf n γ f g =
      ∫ y, ∑' i : ℕ, ∑' j : ℕ,
          (1 - ∑' k : ℕ, y.coord (n + k))⁻¹ *
            (γ i * γ j * y.coord i * ((if i = j then 1 else 0) - y.coord j) *
              partialDerivInf i f y * partialDerivInf j g y)
        ∂infiniteDirichletMeasure α αInf hα hsum hαInf := by
  simp only [weightedSecondTypeFormInf]

/-- Unweighted second-type infinite-dimensional Dirichlet form. -/
def secondTypeFormInf (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (hαInf : 0 < αInf) (f g : InfiniteSimplex → ℝ) : ℝ :=
  ∫ x, ∑' i : ℕ, ∑' j : ℕ,
      x.coord i * ((if i = j then 1 else 0) - x.coord j) *
        partialDerivInf i f x * partialDerivInf j g x
    ∂infiniteDirichletMeasure α αInf hα hsum hαInf

theorem secondTypeFormInf_def (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (hαInf : 0 < αInf) (f g : InfiniteSimplex → ℝ) :
    secondTypeFormInf α αInf hα hsum hαInf f g =
      ∫ x, ∑' i : ℕ, ∑' j : ℕ,
          x.coord i * ((if i = j then 1 else 0) - x.coord j) *
            partialDerivInf i f x * partialDerivInf j g x
        ∂infiniteDirichletMeasure α αInf hα hsum hαInf := by
  simp only [secondTypeFormInf]

/-- First-type infinite-dimensional diffusion generator evaluated at `x`. -/
def firstTypeGeneratorInf (α : ℕ → ℝ) (αInf : ℝ) (f : InfiniteSimplex → ℝ)
    (x : InfiniteSimplex) : ℝ :=
  ∑' n : ℕ,
    (x.coord n * x.oneSubNorm * secondPartialDerivInf n n f x +
      (α n * x.oneSubNorm - αInf * x.coord n) * partialDerivInf n f x)

theorem firstTypeGeneratorInf_def (α : ℕ → ℝ) (αInf : ℝ) (f : InfiniteSimplex → ℝ)
    (x : InfiniteSimplex) :
    firstTypeGeneratorInf α αInf f x =
      ∑' n : ℕ,
        (x.coord n * x.oneSubNorm * secondPartialDerivInf n n f x +
          (α n * x.oneSubNorm - αInf * x.coord n) * partialDerivInf n f x) := by
  simp only [firstTypeGeneratorInf]

/-- Second-type infinite-dimensional diffusion generator evaluated at `x`. -/
def secondTypeGeneratorInf (α : ℕ → ℝ) (αInf : ℝ) (f : InfiniteSimplex → ℝ)
    (x : InfiniteSimplex) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ,
      x.coord i * ((if i = j then 1 else 0) - x.coord j) * secondPartialDerivInf i j f x +
    ∑' i : ℕ, (α i - ((∑' k, α k) + αInf) * x.coord i) * partialDerivInf i f x

theorem secondTypeGeneratorInf_def (α : ℕ → ℝ) (αInf : ℝ) (f : InfiniteSimplex → ℝ)
    (x : InfiniteSimplex) :
    secondTypeGeneratorInf α αInf f x =
      ∑' i : ℕ, ∑' j : ℕ,
          x.coord i * ((if i = j then 1 else 0) - x.coord j) * secondPartialDerivInf i j f x +
        ∑' i : ℕ, (α i - ((∑' k, α k) + αInf) * x.coord i) * partialDerivInf i f x := by
  simp only [secondTypeGeneratorInf]

@[simp]
theorem firstTypeGeneratorInf_const (α : ℕ → ℝ) (αInf c : ℝ) (x : InfiniteSimplex) :
    firstTypeGeneratorInf α αInf (fun _ ↦ c) x = 0 := by
  simp [firstTypeGeneratorInf]

@[simp]
theorem secondTypeGeneratorInf_const (α : ℕ → ℝ) (αInf c : ℝ) (x : InfiniteSimplex) :
    secondTypeGeneratorInf α αInf (fun _ ↦ c) x = 0 := by
  simp [secondTypeGeneratorInf]

@[simp]
theorem weightedFirstTypeFormInf_const_left (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (γ : ℕ → ℝ) (c : ℝ)
    (g : InfiniteSimplex → ℝ) :
    weightedFirstTypeFormInf α αInf hα hsum hαInf γ (fun _ ↦ c) g = 0 := by
  simp [weightedFirstTypeFormInf]

@[simp]
theorem weightedFirstTypeFormInf_const_right (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (γ : ℕ → ℝ) (f : InfiniteSimplex → ℝ)
    (c : ℝ) :
    weightedFirstTypeFormInf α αInf hα hsum hαInf γ f (fun _ ↦ c) = 0 := by
  simp [weightedFirstTypeFormInf]

@[simp]
theorem firstTypeFormInf_const_left (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (c : ℝ) (g : InfiniteSimplex → ℝ) :
    firstTypeFormInf α αInf hα hsum hαInf (fun _ ↦ c) g = 0 := by
  simp [firstTypeFormInf]

@[simp]
theorem firstTypeFormInf_const_right (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (f : InfiniteSimplex → ℝ) (c : ℝ) :
    firstTypeFormInf α αInf hα hsum hαInf f (fun _ ↦ c) = 0 := by
  simp [firstTypeFormInf]

@[simp]
theorem weightedSecondTypeFormInf_const_left (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (n : ℕ) (γ : ℕ → ℝ) (c : ℝ)
    (g : InfiniteSimplex → ℝ) :
    weightedSecondTypeFormInf α αInf hα hsum hαInf n γ (fun _ ↦ c) g = 0 := by
  simp [weightedSecondTypeFormInf]

@[simp]
theorem weightedSecondTypeFormInf_const_right (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (n : ℕ) (γ : ℕ → ℝ)
    (f : InfiniteSimplex → ℝ) (c : ℝ) :
    weightedSecondTypeFormInf α αInf hα hsum hαInf n γ f (fun _ ↦ c) = 0 := by
  simp [weightedSecondTypeFormInf]

@[simp]
theorem secondTypeFormInf_const_left (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (c : ℝ) (g : InfiniteSimplex → ℝ) :
    secondTypeFormInf α αInf hα hsum hαInf (fun _ ↦ c) g = 0 := by
  simp [secondTypeFormInf]

@[simp]
theorem secondTypeFormInf_const_right (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (f : InfiniteSimplex → ℝ) (c : ℝ) :
    secondTypeFormInf α αInf hα hsum hαInf f (fun _ ↦ c) = 0 := by
  simp [secondTypeFormInf]

theorem weightedFirstTypeFormInf_coord (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (γ : ℕ → ℝ) (k : ℕ) :
    weightedFirstTypeFormInf α αInf hα hsum hαInf γ (fun y ↦ y.coord k) (fun y ↦ y.coord k) =
      γ k * ∫ y, y.coord k * y.oneSubNorm ∂infiniteDirichletMeasure α αInf hα hsum hαInf := by
  rw [weightedFirstTypeFormInf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_openInfiniteSimplex hα hsum hαInf] with y hy
  have hts : (∑' i : ℕ,
      γ i * y.coord i * y.oneSubNorm *
        partialDerivInf i (fun z ↦ z.coord k) y * partialDerivInf i (fun z ↦ z.coord k) y) =
      γ k * y.coord k * y.oneSubNorm *
        partialDerivInf k (fun z ↦ z.coord k) y * partialDerivInf k (fun z ↦ z.coord k) y :=
    tsum_eq_single k fun i hi ↦ by simp [partialDerivInf_coord hy i k, hi]
  rw [hts, partialDerivInf_coord hy k k, ite_eq_left rfl]
  ring

theorem weightedSecondTypeFormInf_coord (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (n : ℕ) (γ : ℕ → ℝ) (k : ℕ) :
    weightedSecondTypeFormInf α αInf hα hsum hαInf n γ (fun y ↦ y.coord k) (fun y ↦ y.coord k) =
      (γ k) ^ 2 *
        ∫ y, (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ * (y.coord k * (1 - y.coord k))
          ∂infiniteDirichletMeasure α αInf hα hsum hαInf := by
  rw [weightedSecondTypeFormInf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_openInfiniteSimplex hα hsum hαInf] with y hy
  have hinner (i : ℕ) : (∑' j : ℕ,
      (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ *
        (γ i * γ j * y.coord i * ((if i = j then 1 else 0) - y.coord j) *
          partialDerivInf i (fun z ↦ z.coord k) y * partialDerivInf j (fun z ↦ z.coord k) y)) =
      (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ *
        (γ i * γ k * y.coord i * ((if i = k then 1 else 0) - y.coord k) *
          partialDerivInf i (fun z ↦ z.coord k) y * partialDerivInf k (fun z ↦ z.coord k) y) :=
    tsum_eq_single k fun j hj ↦ by simp [partialDerivInf_coord hy j k, hj]
  simp_rw [hinner]
  have houter : (∑' i : ℕ,
      (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ *
        (γ i * γ k * y.coord i * ((if i = k then 1 else 0) - y.coord k) *
          partialDerivInf i (fun z ↦ z.coord k) y * partialDerivInf k (fun z ↦ z.coord k) y)) =
      (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ *
        (γ k * γ k * y.coord k * ((if k = k then 1 else 0) - y.coord k) *
          partialDerivInf k (fun z ↦ z.coord k) y * partialDerivInf k (fun z ↦ z.coord k) y) :=
    tsum_eq_single k fun i hi ↦ by simp [partialDerivInf_coord hy i k, hi]
  rw [houter, partialDerivInf_coord hy k k, ite_eq_left rfl]
  ring

end Papers.arxiv_1810_09359
