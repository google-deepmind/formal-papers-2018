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

public import TauCeti.Probability.Distributions.Dirichlet.Aggregation
public import TauCeti.Probability.Distributions.Dirichlet.Factorization
public import TauCeti.Probability.Distributions.Dirichlet.Continuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite-Dimensional Dirichlet Distributions, Generators, and Disintegration

This module formalizes the finite-dimensional objects and identities from Sections 1 and 2 of
Weiwei Zhang, *Weighted Super Poincare Inequalities for Infinite-Dimensional Extension of the
Dirichlet Distribution* (`arXiv:1810.09359`, `main.tex:74-92, 125-172`) on top of
`TauCeti.Probability.Distributions.Dirichlet.*`:

* `finiteSimplex` and `openFiniteSimplex`: the finite-dimensional simplex
  $\Delta^{(n)} = \{x \in [0, 1]^n : |x|_1 \le 1\}$ and its open interior.
* `finiteDirichletDensity` and `finiteDirichletMeasure`: the Dirichlet distribution
  $\mu_{\alpha,\alpha_\infty}^{(n)} = D(\alpha_1,\dots,\alpha_n,\alpha_\infty)$ on $\Delta^{(n)}$
  with density `\eqref{RR}` (`main.tex:77`).
* `firstTypeGeneratorFin`, `firstTypeDirichletFormFin`, `secondTypeGeneratorFin`, and
  `secondTypeDirichletFormFin`: the two finite-dimensional diffusion generators and symmetric
  Dirichlet forms (`main.tex:82-91`). Note that in `main.tex:85` (`\eqref{one}`), `\partial_n g`
  is a typographical slip for `\partial_i g`; we formalize the true symmetric Dirichlet form.
* `dirichletPartitionProperty`: the partition / aggregation property (`main.tex:126-129`).
* `TFin` and `TFin_disintegration`: the concatenation-scaling map $T_m$ (`main.tex:133-134`) and
  the finite-dimensional disintegration step `\eqref{step}` (`main.tex:172`), proved via the
  Gamma-Dirichlet factorization in `TauCeti.Probability.Distributions.Dirichlet.Factorization`.
-/

public section

noncomputable section

open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Set Finset

namespace Papers.arxiv_1810_09359

/-! ### Finite-dimensional simplex and coordinate embeddings -/

/-- The closed `n`-dimensional simplex `Δ^{(n)} = {x ∈ [0,1]^n : ∑ i, x i ≤ 1}`
(`main.tex:76`). -/
def finiteSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

@[simp]
theorem mem_finiteSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ finiteSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

theorem isClosed_finiteSimplex (n : ℕ) : IsClosed (finiteSimplex n) := by
  have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_apply i)
  have h2 : IsClosed {x : Fin n → ℝ | ∑ i, x i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

theorem measurableSet_finiteSimplex (n : ℕ) : MeasurableSet (finiteSimplex n) :=
  (isClosed_finiteSimplex n).measurableSet

theorem isCompact_finiteSimplex (n : ℕ) : IsCompact (finiteSimplex n) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_finiteSimplex n) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- The open `n`-dimensional simplex `{x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}`. -/
def openFiniteSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

@[simp]
theorem mem_openFiniteSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ openFiniteSimplex n ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := Iff.rfl

theorem isOpen_openFiniteSimplex (n : ℕ) : IsOpen (openFiniteSimplex n) := by
  have h1 : IsOpen {x : Fin n → ℝ | ∀ i, 0 < x i} := by
    simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      (continuous_apply i)
  have h2 : IsOpen {x : Fin n → ℝ | ∑ i, x i < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem openFiniteSimplex_subset_finiteSimplex (n : ℕ) :
    openFiniteSimplex n ⊆ finiteSimplex n := fun _ hx ↦
  ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩

/-- Drop the slack coordinate (`Fin.last n`) from a point on the standard simplex in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def dropLastCoord (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : Fin n → ℝ :=
  fun i ↦ x i.castSucc

@[simp]
theorem dropLastCoord_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    dropLastCoord n x i = x i.castSucc := by
  simp only [dropLastCoord]

@[fun_prop]
theorem continuous_dropLastCoord (n : ℕ) : Continuous (dropLastCoord n) :=
  continuous_pi fun i ↦ (EuclideanSpace.proj i.castSucc).continuous

@[fun_prop]
theorem measurable_dropLastCoord (n : ℕ) : Measurable (dropLastCoord n) :=
  (continuous_dropLastCoord n).measurable

/-- Lift `x : Fin n → ℝ` into `EuclideanSpace ℝ (Fin (n + 1))` by setting the slack coordinate to
`1 - ∑ i, x i`. -/
def liftSimplexCoord (n : ℕ) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc x (1 - ∑ i, x i))

@[simp]
theorem liftSimplexCoord_castSucc (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    liftSimplexCoord n x i.castSucc = x i := by
  simp [liftSimplexCoord, Fin.snoc_castSucc]

@[simp]
theorem liftSimplexCoord_last (n : ℕ) (x : Fin n → ℝ) :
    liftSimplexCoord n x (Fin.last n) = 1 - ∑ i, x i := by
  simp [liftSimplexCoord, Fin.snoc_last]

@[simp]
theorem dropLastCoord_liftSimplexCoord (n : ℕ) (x : Fin n → ℝ) :
    dropLastCoord n (liftSimplexCoord n x) = x := by
  ext i
  simp

theorem liftSimplexCoord_dropLastCoord {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∑ i, x i = 1) : liftSimplexCoord n (dropLastCoord n x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [liftSimplexCoord_last]
    have hsum : (∑ k : Fin n, dropLastCoord n x k) + x (Fin.last n) = 1 := by
      simpa [dropLastCoord_apply, ← Fin.sum_univ_castSucc (fun k ↦ x k)] using hx
    linarith
  · simp

@[fun_prop]
theorem continuous_liftSimplexCoord (n : ℕ) : Continuous (liftSimplexCoord n) := by
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (by fun_prop : Continuous fun x : Fin n → ℝ ↦ 1 - ∑ k, x k)
  · simpa only [Fin.snoc_castSucc] using continuous_apply j

@[fun_prop]
theorem measurable_liftSimplexCoord (n : ℕ) : Measurable (liftSimplexCoord n) :=
  (continuous_liftSimplexCoord n).measurable

/-- Append the slack concentration parameter `αInf` to `(α_1, ..., α_n)`. -/
def appendParam (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc α αInf

@[simp]
theorem appendParam_castSucc (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ) (i : Fin n) :
    appendParam n α αInf i.castSucc = α i := by
  simp [appendParam]

@[simp]
theorem appendParam_last (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ) :
    appendParam n α αInf (Fin.last n) = αInf := by
  simp [appendParam]

theorem sum_appendParam (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ) :
    ∑ i, appendParam n α αInf i = (∑ i, α i) + αInf := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem appendParam_pos {n : ℕ} {α : Fin n → ℝ} {αInf : ℝ}
    (hα : ∀ i, 0 < α i) (hαInf : 0 < αInf) (i : Fin (n + 1)) :
    0 < appendParam n α αInf i :=
  Fin.lastCases (by simpa using hαInf) (fun j ↦ by simpa using hα j) i

/-! ### Finite-dimensional Dirichlet density and measure (`\eqref{RR}`, `main.tex:77`) -/

/-- The Lebesgue density `\eqref{RR}` (`main.tex:77`) of the finite-dimensional Dirichlet
distribution `D(α_1, ..., α_n, αInf)` on `Δ^{(n)}`. -/
def finiteDirichletDensity (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ) (x : Fin n → ℝ) : ℝ :=
  Set.indicator (finiteSimplex n) (fun y ↦
    (Real.Gamma ((∑ i, α i) + αInf) / ((∏ i, Real.Gamma (α i)) * Real.Gamma αInf)) *
      (1 - ∑ i, y i) ^ (αInf - 1) * ∏ i, y i ^ (α i - 1)) x

theorem finiteDirichletDensity_of_mem {n : ℕ} {α : Fin n → ℝ} {αInf : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ finiteSimplex n) :
    finiteDirichletDensity n α αInf x =
      (Real.Gamma ((∑ i, α i) + αInf) / ((∏ i, Real.Gamma (α i)) * Real.Gamma αInf)) *
        (1 - ∑ i, x i) ^ (αInf - 1) * ∏ i, x i ^ (α i - 1) := by
  simpa only [finiteDirichletDensity] using Set.indicator_of_mem hx _

theorem finiteDirichletDensity_of_notMem {n : ℕ} {α : Fin n → ℝ} {αInf : ℝ} {x : Fin n → ℝ}
    (hx : x ∉ finiteSimplex n) :
    finiteDirichletDensity n α αInf x = 0 := by
  simpa only [finiteDirichletDensity] using Set.indicator_of_notMem hx _

theorem finiteDirichletDensity_nonneg {n : ℕ} {α : Fin n → ℝ} {αInf : ℝ}
    (hα : ∀ i, 0 < α i) (hαInf : 0 < αInf) (x : Fin n → ℝ) :
    0 ≤ finiteDirichletDensity n α αInf x := by
  by_cases hx : x ∈ finiteSimplex n
  · rw [finiteDirichletDensity_of_mem hx]
    have hA : 0 < (∑ i, α i) + αInf :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hα i).le) hαInf
    refine mul_nonneg (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos hA).le
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (hα i)).le)
        (Real.Gamma_pos_of_pos hαInf).le))
      (Real.rpow_nonneg (sub_nonneg.2 hx.2) _))
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx.1 i) _)
  · simp [finiteDirichletDensity_of_notMem hx]

/-- The finite-dimensional Dirichlet measure `μ_{α,α_∞}^{(n)}` on `Fin n → ℝ` (`main.tex:76-78`),
defined as the pushforward of `TauCeti.Probability.dirichletMeasure (appendParam n α αInf)` along
`dropLastCoord n`. -/
def finiteDirichletMeasure (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ) : Measure (Fin n → ℝ) :=
  (TauCeti.Probability.dirichletMeasure (appendParam n α αInf)).map (dropLastCoord n)

theorem isProbabilityMeasure_finiteDirichletMeasure {n : ℕ} {α : Fin n → ℝ} {αInf : ℝ}
    (hα : ∀ i, 0 < α i) (hαInf : 0 < αInf) :
    IsProbabilityMeasure (finiteDirichletMeasure n α αInf) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (appendParam_pos hα hαInf)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_dropLastCoord n).aemeasurable).2 inferInstance

theorem ae_mem_openFiniteSimplex {n : ℕ} (α : Fin n → ℝ) (αInf : ℝ) :
    ∀ᵐ x ∂finiteDirichletMeasure n α αInf, x ∈ openFiniteSimplex n := by
  refine (ae_map_iff (measurable_dropLastCoord n).aemeasurable
    (isOpen_openFiniteSimplex n).measurableSet).2 ?_
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := appendParam n α αInf),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := appendParam n α αInf)] with y hy hsum
  simp only [dropLastCoord_apply]
  refine ⟨fun i ↦ hy i.castSucc, ?_⟩
  have hs : (∑ i : Fin n, y i.castSucc) + y (Fin.last n) = 1 := by
    rwa [← Fin.sum_univ_castSucc (fun i ↦ y i)]
  linarith [hy (Fin.last n)]

theorem ae_mem_finiteSimplex {n : ℕ} (α : Fin n → ℝ) (αInf : ℝ) :
    ∀ᵐ x ∂finiteDirichletMeasure n α αInf, x ∈ finiteSimplex n :=
  (ae_mem_openFiniteSimplex α αInf).mono fun _ hx ↦
    openFiniteSimplex_subset_finiteSimplex n hx

theorem map_liftSimplexCoord_finiteDirichletMeasure {n : ℕ} (α : Fin n → ℝ) (αInf : ℝ) :
    (finiteDirichletMeasure n α αInf).map (liftSimplexCoord n) =
      TauCeti.Probability.dirichletMeasure (appendParam n α αInf) := by
  rw [finiteDirichletMeasure, Measure.map_map (measurable_liftSimplexCoord n)
    (measurable_dropLastCoord n)]
  conv_rhs =>
    rw [← Measure.map_id (μ := TauCeti.Probability.dirichletMeasure (appendParam n α αInf))]
  refine Measure.map_congr ?_
  filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := appendParam n α αInf)]
    with y hy
  exact liftSimplexCoord_dropLastCoord hy

private def neLastEquiv (n : ℕ) : Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun j := Fin.castPred j.1 j.2
  left_inv i := by simp
  right_inv j := Subtype.ext (by simp)

private theorem volume_finiteSimplex_diff_open_eq_zero (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) (finiteSimplex n \ openFiniteSimplex n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : finiteSimplex 0 \ openFiniteSimplex 0 = ∅ := by
      ext x
      simp [finiteSimplex, openFiniteSimplex]
    simp [hsub]
  · have hcov : finiteSimplex n \ openFiniteSimplex n ⊆
        (⋃ i : Fin n, {x : Fin n → ℝ | x i = 0}) ∪ {x : Fin n → ℝ | ∑ i, x i = 1} := by
      intro x ⟨hx, hno⟩
      by_contra hmem
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hmem
      exact hno ⟨fun i ↦ lt_of_le_of_ne (hx.1 i) (Ne.symm (hmem.1 i)),
        lt_of_le_of_ne hx.2 hmem.2⟩
    refine measure_mono_null hcov (measure_union_null (measure_iUnion_null fun i ↦ ?_) ?_)
    · let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i)
      have hne : K ≠ ⊤ := by
        intro hK
        have h1 : (fun _ : Fin n ↦ (1 : ℝ)) ∈ K := hK ▸ Submodule.mem_top
        simp [K] at h1
      change (volume : Measure (Fin n → ℝ)) (K : Set (Fin n → ℝ)) = 0
      exact Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) K hne
    · let S : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
      let c : Fin n → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
      have hc : S c = 1 := by
        simp only [S, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, c]
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro b _ hb
          simp [Fin.ext_iff.not.1 hb]
        · simp
      let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker S
      have hne : K ≠ ⊤ := by
        intro hK
        have hmem : c ∈ K := hK ▸ Submodule.mem_top
        simp only [K, LinearMap.mem_ker, hc, one_ne_zero] at hmem
      have hpre : {x : Fin n → ℝ | ∑ i, x i = 1} = (fun x ↦ x + (-c)) ⁻¹' (K : Set _) := by
        ext x
        simp only [Set.mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker, S, LinearMap.coe_sum,
          Finset.sum_apply, LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply,
          Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have hsc : ∑ i, c i = 1 := by simpa [S] using hc
        rw [hsc, Set.mem_ofPred_eq, ← sub_eq_add_neg, sub_eq_zero]
      have hm : Measurable (fun x : Fin n → ℝ ↦ x + (-c)) := by fun_prop
      rw [hpre, ← Measure.map_apply hm (Submodule.isClosed_of_finiteDimensional K).measurableSet,
        MeasureTheory.map_add_right_eq_self volume (-c)]
      exact Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) K hne

/-- The finite-dimensional Dirichlet measure equals Lebesgue measure weighted by `\eqref{RR}`
(`main.tex:77`). -/
theorem finiteDirichletMeasure_eq_withDensity {n : ℕ} {α : Fin n → ℝ} {αInf : ℝ}
    (hα : ∀ i, 0 < α i) (hαInf : 0 < αInf) :
    finiteDirichletMeasure n α αInf =
      (volume : Measure (Fin n → ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (finiteDirichletDensity n α αInf x) := by
  let e := neLastEquiv n
  let Φ : ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm
  have hΦ_apply (x : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (i : Fin n) :
      Φ x i = x (e i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) e.symm x (e i)
    simpa [Φ, e.symm_apply_apply] using h
  have hΦ_symm (x : Fin n → ℝ) (j : {i : Fin (n + 1) // i ≠ Fin.last n}) :
      Φ.symm x j = x (e.symm j) := by
    have h := hΦ_apply (Φ.symm x) (e.symm j)
    simpa [Φ.apply_symm_apply, e.apply_symm_apply] using h.symm
  have hvol : Measure.map Φ (volume : Measure ({i // i ≠ Fin.last n} → ℝ)) =
      (volume : Measure (Fin n → ℝ)) :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e.symm).map_eq
  have hcomp : dropLastCoord n ∘ TauCeti.Probability.dirichletChart (Fin.last n) = Φ := by
    funext x
    ext i
    rw [Function.comp_apply, dropLastCoord_apply, hΦ_apply,
      TauCeti.Probability.dirichletChart_apply_coe (Fin.last n) x
        ⟨i.castSucc, Fin.castSucc_ne_last i⟩]
    rfl
  have hChart : finiteDirichletMeasure n α αInf =
      Measure.map Φ ((volume : Measure ({i // i ≠ Fin.last n} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (appendParam n α αInf) (Fin.last n))) := by
    rw [finiteDirichletMeasure,
      TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
        (appendParam_pos hα hαInf) (Fin.last n),
      Measure.map_map (measurable_dropLastCoord n) TauCeti.Probability.measurable_dirichletChart,
      hcomp]
  rw [hChart, Φ.map_withDensity, hvol]
  refine withDensity_congr_ae ?_
  have hdiff0 : (volume : Measure (Fin n → ℝ))
      {x | ¬ (x ∈ openFiniteSimplex n ↔ x ∈ finiteSimplex n)} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_finiteSimplex_diff_open_eq_zero n)
    by_cases ho : x ∈ openFiniteSimplex n
    · exact absurd (iff_of_true ho (openFiniteSimplex_subset_finiteSimplex n ho)) hx
    · by_cases hf : x ∈ finiteSimplex n
      · exact ⟨hf, ho⟩
      · exact absurd (iff_of_false ho hf) hx
  filter_upwards [ae_iff.2 hdiff0] with x hx
  have hsum_eq : (∑ j : {i // i ≠ Fin.last n}, Φ.symm x j) = ∑ i : Fin n, x i := by
    simp_rw [hΦ_symm]
    exact Fintype.sum_equiv e.symm _ x (fun _ ↦ rfl)
  have hprod_eq : (∏ j : {i // i ≠ Fin.last n},
      (Φ.symm x j) ^ (appendParam n α αInf j.1 - 1)) =
      ∏ i : Fin n, x i ^ (α i - 1) := by
    simp_rw [hΦ_symm]
    refine Fintype.prod_equiv e.symm _ _ fun j ↦ ?_
    have hj : j.1 = (e (e.symm j)).1 := congrArg Subtype.val (e.apply_symm_apply j).symm
    have hsub : (e (e.symm j)).1 = (e.symm j).castSucc := rfl
    rw [hj, hsub, appendParam_castSucc]
  have hgamma_prod : (∏ i : Fin (n + 1), Real.Gamma (appendParam n α αInf i)) =
      (∏ i : Fin n, Real.Gamma (α i)) * Real.Gamma αInf := by
    rw [Fin.prod_univ_castSucc]
    simp
  by_cases hmem : x ∈ openFiniteSimplex n
  · have hmem' : Φ.symm x ∈ TauCeti.Probability.dirichletChartRegion (Fin.last n) := by
      rw [TauCeti.Probability.mem_dirichletChartRegion_iff, hsum_eq]
      exact ⟨fun j ↦ by rw [hΦ_symm]; exact hmem.1 (e.symm j), hmem.2⟩
    rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hmem',
      finiteDirichletDensity_of_mem (openFiniteSimplex_subset_finiteSimplex n hmem),
      hsum_eq, hprod_eq, sum_appendParam, hgamma_prod]
    simp only [appendParam_last]
    congr 1
    ring
  · have hnotSimplex : x ∉ finiteSimplex n := fun h ↦ hmem (hx.2 h)
    have hnotChart : Φ.symm x ∉ TauCeti.Probability.dirichletChartRegion (Fin.last n) := by
      rw [TauCeti.Probability.mem_dirichletChartRegion_iff, hsum_eq]
      intro h
      refine hmem ⟨fun i ↦ ?_, h.2⟩
      have hi := h.1 (e i)
      rwa [hΦ_symm, e.symm_apply_apply] at hi
    rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hnotChart,
      finiteDirichletDensity_of_notMem hnotSimplex, ENNReal.ofReal_zero]

/-! ### Finite-dimensional generators and Dirichlet forms (`main.tex:82-91`) -/

/-- The `i`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
def partialDerivFin (n : ℕ) (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDerivFin_def (n : ℕ) (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDerivFin n i f x = fderiv ℝ f x (Pi.single i 1) := by
  simp only [partialDerivFin]

/-- The `(i, j)`-th second partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
def secondPartialDerivFin (n : ℕ) (i j : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  partialDerivFin n j (partialDerivFin n i f) x

theorem secondPartialDerivFin_def (n : ℕ) (i j : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    secondPartialDerivFin n i j f x = partialDerivFin n j (partialDerivFin n i f) x := by
  simp only [secondPartialDerivFin]

@[simp]
theorem partialDerivFin_const (n : ℕ) (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDerivFin n i (fun _ ↦ c) x = 0 := by
  simp [partialDerivFin]

@[simp]
theorem partialDerivFin_proj (n : ℕ) (i k : Fin n) (x : Fin n → ℝ) :
    partialDerivFin n i (fun y ↦ y k) x = if i = k then 1 else 0 := by
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ y k) (ContinuousLinearMap.proj (R := ℝ) k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt
  rw [partialDerivFin, hd.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- First-type finite-dimensional diffusion generator `L_{α,1}^{(n)} f(x)`
(`\eqref{one}`, `main.tex:82-84`). -/
def firstTypeGeneratorFin (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    (x i * (1 - ∑ k, x k) * secondPartialDerivFin n i i f x +
      (α i * (1 - ∑ k, x k) - αInf * x i) * partialDerivFin n i f x)

theorem firstTypeGeneratorFin_def (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    firstTypeGeneratorFin n α αInf f x =
      ∑ i : Fin n,
        (x i * (1 - ∑ k, x k) * secondPartialDerivFin n i i f x +
          (α i * (1 - ∑ k, x k) - αInf * x i) * partialDerivFin n i f x) := by
  simp only [firstTypeGeneratorFin]

/-- First-type finite-dimensional Dirichlet form `E_{α,1}^{(n)}(f, g)` (`\eqref{one}`,
`main.tex:85`, using the corrected symmetric diagonal sum `∂_i f ∂_i g`). -/
def firstTypeDirichletFormFin (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, (1 - ∑ k, x k) * ∑ i : Fin n, x i * partialDerivFin n i f x * partialDerivFin n i g x
    ∂finiteDirichletMeasure n α αInf

theorem firstTypeDirichletFormFin_def (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f g : (Fin n → ℝ) → ℝ) :
    firstTypeDirichletFormFin n α αInf f g =
      ∫ x, (1 - ∑ k, x k) *
          ∑ i : Fin n, x i * partialDerivFin n i f x * partialDerivFin n i g x
        ∂finiteDirichletMeasure n α αInf := by
  simp only [firstTypeDirichletFormFin]

/-- Second-type finite-dimensional diffusion generator `L_{α,2}^{(n)} f(x)`
(`main.tex:88-90`). -/
def secondTypeGeneratorFin (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  let total := (∑ k, α k) + αInf
  ∑ i : Fin n, ∑ j : Fin n,
    x i * ((if i = j then 1 else 0) - x j) * secondPartialDerivFin n i j f x +
    ∑ i : Fin n, (α i - total * x i) * partialDerivFin n i f x

theorem secondTypeGeneratorFin_def (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    secondTypeGeneratorFin n α αInf f x =
      ∑ i : Fin n, ∑ j : Fin n,
        x i * ((if i = j then 1 else 0) - x j) * secondPartialDerivFin n i j f x +
        ∑ i : Fin n, (α i - ((∑ k, α k) + αInf) * x i) * partialDerivFin n i f x := by
  simp only [secondTypeGeneratorFin]

/-- Second-type finite-dimensional Dirichlet form `E_{α,2}^{(n)}(f, g)` (`main.tex:91`). -/
def secondTypeDirichletFormFin (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin n, ∑ j : Fin n,
      x i * ((if i = j then 1 else 0) - x j) * partialDerivFin n i f x * partialDerivFin n j g x
    ∂finiteDirichletMeasure n α αInf

theorem secondTypeDirichletFormFin_def (n : ℕ) (α : Fin n → ℝ) (αInf : ℝ)
    (f g : (Fin n → ℝ) → ℝ) :
    secondTypeDirichletFormFin n α αInf f g =
      ∫ x, ∑ i : Fin n, ∑ j : Fin n,
          x i * ((if i = j then 1 else 0) - x j) *
            partialDerivFin n i f x * partialDerivFin n j g x
        ∂finiteDirichletMeasure n α αInf := by
  simp only [secondTypeDirichletFormFin]

/-! ### Partition property (`main.tex:126-129`) -/

/-- Aggregate coordinates of `x : EuclideanSpace ℝ ι` over a family of blocks `A : κ → Finset ι`.
-/
def blockSum {ι κ : Type*}
    (A : κ → Finset ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  (EuclideanSpace.equiv κ ℝ).symm fun j ↦ ∑ r ∈ A j, x r

@[simp]
theorem blockSum_apply {ι κ : Type*}
    (A : κ → Finset ι) (x : EuclideanSpace ℝ ι) (j : κ) :
    blockSum A x j = ∑ r ∈ A j, x r := by
  rw [blockSum]
  simp

@[fun_prop]
theorem measurable_blockSum {ι κ : Type*} [Finite ι] [Finite κ]
    (A : κ → Finset ι) : Measurable (blockSum A) := by
  rw [show blockSum A = fun x ↦ (EuclideanSpace.equiv κ ℝ).symm (fun j ↦ ∑ r ∈ A j, x r) from rfl]
  refine (EuclideanSpace.equiv κ ℝ).symm.continuous.measurable.comp (Measurable.of_eval fun j ↦ ?_)
  exact Finset.measurable_sum _ fun r _ ↦ (EuclideanSpace.proj r).continuous.measurable

/-- **Partition property of the Dirichlet distribution (`main.tex:126-129`)**:
summing the coordinates of `dirichletMeasure α` across any partition `{A_1, ..., A_k}` yields
`dirichletMeasure` with summed concentration parameters `β_j = ∑_{r ∈ A_j} α_r`. -/
theorem dirichletPartitionProperty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → Finset ι) (hAne : ∀ j, (A j).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcov : ∀ i, ∃ j, i ∈ A j)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    (TauCeti.Probability.dirichletMeasure α).map (blockSum A) =
      TauCeti.Probability.dirichletMeasure (fun j ↦ ∑ r ∈ A j, α r) := by
  classical
  let f : ι → κ := fun i ↦ (hcov i).choose
  have hf_mem : ∀ i, i ∈ A (f i) := fun i ↦ (hcov i).choose_spec
  have hfib (j : κ) : (Finset.univ.filter fun i ↦ f i = j) = A j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      exact hf_mem i
    · intro hi
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) (hf_mem i) hi
  have hsurj : Function.Surjective f := fun j ↦ by
    obtain ⟨i, hi⟩ := hAne j
    refine ⟨i, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj hne) (hf_mem i) hi
  have hmap : blockSum A = TauCeti.euclideanFiberSum f := by
    funext x
    ext j
    simp [TauCeti.euclideanFiberSum_apply, hfib j]
  rw [hmap, TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hsurj hα]
  congr 1
  funext j
  rw [hfib j]

/-! ### Truncated tail parameters, `T_m`, and finite disintegration `\eqref{step}` -/

/-- Truncated concentration parameters `α^{(m)} = (α_1, ..., α_{m-1}, ∑_{i ≥ m} α_i)`
(`main.tex:98`), 0-indexed as `Fin m → ℝ`. -/
def tailParam (α : ℕ → ℝ) (m : ℕ) : Fin m → ℝ :=
  fun i ↦ if i.1 + 1 < m then α i.1 else ∑' k, α (i.1 + k)

theorem tailParam_of_lt {α : ℕ → ℝ} {m : ℕ} {i : Fin m} (hi : i.1 + 1 < m) :
    tailParam α m i = α i.1 := by
  simp [tailParam, hi]

theorem tailParam_last (α : ℕ → ℝ) (m : ℕ) :
    tailParam α (m + 1) (Fin.last m) = ∑' k, α (m + k) := by
  simp [tailParam]

theorem tailParam_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α) (m : ℕ)
    (i : Fin m) : 0 < tailParam α m i := by
  dsimp only [tailParam]
  split_ifs
  · exact hα i.1
  · have hs : Summable fun k ↦ α (i.1 + k) :=
      hsum.comp_injective (add_right_injective i.1)
    exact hs.tsum_pos (fun k ↦ (hα _).le) 0 (hα _)

theorem sum_tailParam {α : ℕ → ℝ} (hsum : Summable α) {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, tailParam α m i = ∑' k, α k := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Fin.sum_univ_castSucc]
  have hpref : (∑ i : Fin m', tailParam α (m' + 1) i.castSucc) = ∑ i ∈ range m', α i := by
    have h1 : (∑ i : Fin m', tailParam α (m' + 1) i.castSucc) = ∑ i : Fin m', α i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact tailParam_of_lt (Nat.succ_lt_succ i.isLt)
    rw [h1, Fin.sum_univ_eq_sum_range]
  rw [hpref, tailParam_last]
  simp_rw [add_comm m']
  exact hsum.sum_add_tsum_nat_add m'

/-- Parameters `(α_{n+1}, ..., α_{m-1}, ∑_{i ≥ m} α_i; ∑_{i=1}^n α_i + α_∞)` of `μ_2^{(m)}`
for `m = n + k` (`k ≥ 1`, `main.tex:140`). -/
def mu2FinParam (α : ℕ → ℝ) (αInf : ℝ) (n k : ℕ) : (Fin k → ℝ) × ℝ :=
  (tailParam (fun j ↦ α (n + j)) k, (∑ i ∈ range n, α i) + αInf)

theorem mu2FinParam_fst_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α) (αInf : ℝ)
    (n k : ℕ) (j : Fin k) : 0 < (mu2FinParam α αInf n k).1 j :=
  tailParam_pos (fun r ↦ hα (n + r)) (hsum.comp_injective (add_right_injective n)) k j

theorem mu2FinParam_snd_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) {αInf : ℝ} (hαInf : 0 < αInf)
    (n k : ℕ) : 0 < (mu2FinParam α αInf n k).2 :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hα i).le) hαInf

/-- The finite-dimensional map `T_m : Δ^{(n)} × Δ^{(m-n)} → Δ^{(m)}` (`main.tex:133-134`),
indexed with `m = n + k`. -/
def TFin (n k : ℕ) (x : Fin n → ℝ) (y : Fin k → ℝ) : Fin (n + k) → ℝ :=
  Fin.addCases (fun i ↦ x i * (1 - ∑ j, y j)) y

@[simp]
theorem TFin_castAdd (n k : ℕ) (x : Fin n → ℝ) (y : Fin k → ℝ) (i : Fin n) :
    TFin n k x y (Fin.castAdd k i) = x i * (1 - ∑ j, y j) := by
  simp [TFin]

@[simp]
theorem TFin_natAdd (n k : ℕ) (x : Fin n → ℝ) (y : Fin k → ℝ) (j : Fin k) :
    TFin n k x y (Fin.natAdd n j) = y j := by
  simp [TFin]

@[fun_prop]
theorem continuous_TFin (n k : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ TFin n k p.1 p.2) := by
  refine continuous_pi fun idx ↦ ?_
  refine Fin.addCases (motive := fun idx ↦ Continuous fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦
      TFin n k p.1 p.2 idx) (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [TFin_castAdd]
    fun_prop
  · simp only [TFin_natAdd]
    fun_prop

@[fun_prop]
theorem measurable_TFin (n k : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ TFin n k p.1 p.2) :=
  (continuous_TFin n k).measurable

theorem TFin_mem_finiteSimplex {n k : ℕ} {x : Fin n → ℝ} {y : Fin k → ℝ}
    (hx : x ∈ finiteSimplex n) (hy : y ∈ finiteSimplex k) :
    TFin n k x y ∈ finiteSimplex (n + k) := by
  refine ⟨fun idx ↦ ?_, ?_⟩
  · refine Fin.addCases (motive := fun idx ↦ 0 ≤ TFin n k x y idx) (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [TFin_castAdd]
      exact mul_nonneg (hx.1 i) (sub_nonneg.2 hy.2)
    · rw [TFin_natAdd]
      exact hy.1 j
  · rw [Fin.sum_univ_add]
    simp only [TFin_castAdd, TFin_natAdd, ← Finset.sum_mul]
    nlinarith [hx.2, sub_nonneg.2 hy.2]

private def splitSumEquiv (n k : ℕ) : Fin (n + 1) ⊕ Fin k ≃ Fin (n + k + 1) where
  toFun := Sum.elim
    (Fin.lastCases (Fin.last (n + k)) (fun r ↦ (Fin.castAdd k r).castSucc))
    (fun j ↦ (Fin.natAdd n j).castSucc)
  invFun := Fin.lastCases (Sum.inl (Fin.last n))
    (Fin.addCases (fun i ↦ Sum.inl i.castSucc) Sum.inr)
  left_inv s := by
    rcases s with i | j
    · refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [Fin.addCases]
    · simp only [Sum.elim_inr]
      have hcast : (Fin.natAdd n j).castSucc = Fin.castSucc (Fin.natAdd n j) := rfl
      rw [hcast, Fin.lastCases_castSucc]
      simp [Fin.addCases]
  right_inv idx := by
    refine Fin.lastCases ?_ (fun r ↦ ?_) idx
    · simp
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp
      · simp only [Fin.lastCases_castSucc]
        exact Fin.ext (by simp)

private def gammaSplitEquiv (k : ℕ) : Fin (k + 1) ≃ Unit ⊕ Fin k where
  toFun j := Fin.lastCases (Sum.inl ()) Sum.inr j
  invFun s := match s with
    | Sum.inl () => Fin.last k
    | Sum.inr j => j.castSucc
  left_inv j := Fin.lastCases (by simp) (fun r ↦ by simp) j
  right_inv s := by rcases s with ⟨⟩ | j <;> simp

private def gammaSplitProdEquiv (k : ℕ) : (ℝ × (Fin k → ℝ)) ≃ᵐ (Fin (k + 1) → ℝ) :=
  ((MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).symm.prodCongr
      (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin k ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (gammaSplitEquiv k).symm))

private theorem gammaSplitProdEquiv_castSucc (k : ℕ) (s : ℝ) (w : Fin k → ℝ) (r : Fin k) :
    gammaSplitProdEquiv k (s, w) r.castSucc = w r := by
  have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (k + 1) ↦ ℝ)
    (gammaSplitEquiv k).symm
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin k ↦ ℝ)).symm
      ((MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).symm s, w)) (Sum.inr r)
  have h2 : (gammaSplitEquiv k).symm (Sum.inr r) = r.castSucc := rfl
  rw [h2] at h1
  exact h1

private theorem gammaSplitProdEquiv_last (k : ℕ) (s : ℝ) (w : Fin k → ℝ) :
    gammaSplitProdEquiv k (s, w) (Fin.last k) = s := by
  have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (k + 1) ↦ ℝ)
    (gammaSplitEquiv k).symm
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin k ↦ ℝ)).symm
      ((MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).symm s, w)) (Sum.inl ())
  have h2 : (gammaSplitEquiv k).symm (Sum.inl ()) = Fin.last k := rfl
  rw [h2] at h1
  exact h1

theorem map_TFin_finiteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ) (hk : 0 < k) :
    ((finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf).prod
        (finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2)).map
        (fun p ↦ TFin n k p.1 p.2) =
      finiteDirichletMeasure (n + k) (tailParam α (n + k)) αInf := by
  let a₁ : Fin (n + 1) → ℝ := appendParam n (fun i : Fin n ↦ α i.1) αInf
  let a₂ : Fin (k + 1) → ℝ := appendParam k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2
  let a₃ : Fin (n + k + 1) → ℝ := appendParam (n + k) (tailParam α (n + k)) αInf
  have ha₁ : ∀ i, 0 < a₁ i := appendParam_pos (fun i ↦ hα i.1) hαInf
  have ha₂ : ∀ j, 0 < a₂ j := appendParam_pos (mu2FinParam_fst_pos hα hsum αInf n k)
    (mu2FinParam_snd_pos hα hαInf n k)
  have ha₃ : ∀ idx, 0 < a₃ idx :=
    appendParam_pos (tailParam_pos hα hsum (n + k)) hαInf
  have ha₁_sum : ∑ i, a₁ i = (∑ i ∈ range n, α i) + αInf := by
    simp [a₁, sum_appendParam, Fin.sum_univ_eq_sum_range]
  have ha₃_split (s : Fin (n + 1) ⊕ Fin k) :
      a₃ (splitSumEquiv n k s) = match s with
        | Sum.inl i => a₁ i
        | Sum.inr j => (mu2FinParam α αInf n k).1 j := by
    rcases s with i | j
    · refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [splitSumEquiv, a₃, a₁]
      · have hr : (Fin.castAdd k r).1 + 1 < n + k := by simp; omega
        simp [splitSumEquiv, a₃, a₁, tailParam_of_lt hr]
    · have h0 : a₃ (splitSumEquiv n k (Sum.inr j)) = tailParam α (n + k) (Fin.natAdd n j) :=
        appendParam_castSucc (n + k) (tailParam α (n + k)) αInf (Fin.natAdd n j)
      rw [h0]
      have hiff : (Fin.natAdd n j).1 + 1 < n + k ↔ j.1 + 1 < k := by simp; omega
      by_cases hj : j.1 + 1 < k
      · rw [tailParam_of_lt (hiff.2 hj)]
        change α (n + j.1) = (mu2FinParam α αInf n k).1 j
        dsimp only [mu2FinParam]
        rw [tailParam_of_lt hj]
      · change tailParam α (n + k) (Fin.natAdd n j) = (mu2FinParam α αInf n k).1 j
        simp [tailParam, hj, Fin.val_natAdd, mu2FinParam, add_assoc]
  let P₁ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun i ↦ gammaMeasure (a₁ i) 1
  let P₂ : Measure (Fin k → ℝ) := Measure.pi fun j ↦ gammaMeasure ((mu2FinParam α αInf n k).1 j) 1
  have (i : Fin (n + 1)) : IsProbabilityMeasure (gammaMeasure (a₁ i) 1) :=
    isProbabilityMeasure_gammaMeasure (ha₁ i) one_pos
  have (j : Fin k) : IsProbabilityMeasure
      (gammaMeasure ((mu2FinParam α αInf n k).1 j) 1) :=
    isProbabilityMeasure_gammaMeasure (mu2FinParam_fst_pos hα hsum αInf n k j) one_pos
  have : IsProbabilityMeasure (gammaMeasure (∑ i, a₁ i) 1) :=
    isProbabilityMeasure_gammaMeasure (ha₁_sum ▸ mu2FinParam_snd_pos hα hαInf n k) one_pos
  let μ₁ := finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf
  let μ₂ := finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2
  have := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₁
  have := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha₂
  let step1 : (Fin (n + 1) → ℝ) × (Fin k → ℝ) →
      EuclideanSpace ℝ (Fin (n + 1)) × (ℝ × (Fin k → ℝ)) :=
    fun p ↦ (TauCeti.Probability.dirichletNormalize p.1, (∑ i, p.1 i, p.2))
  have hstep1 : (P₁.prod P₂).map step1 =
      (TauCeti.Probability.dirichletMeasure a₁).prod
        ((gammaMeasure (∑ i, a₁ i) 1).prod P₂) := by
    let assoc : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) × (Fin k → ℝ) ≃ᵐ
        EuclideanSpace ℝ (Fin (n + 1)) × (ℝ × (Fin k → ℝ)) := MeasurableEquiv.prodAssoc
    have hcomp1 : step1 = assoc ∘
        Prod.map (fun x : Fin (n + 1) → ℝ ↦ (TauCeti.Probability.dirichletNormalize x, ∑ i, x i))
          id := by
      funext ⟨x, y⟩
      rfl
    rw [hcomp1, ← Measure.map_map assoc.measurable (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      TauCeti.Probability.map_dirichletNormalize_sum_pi_gammaMeasure ha₁ one_pos,
      Measure.map_id, Measure.prodAssoc_prod]
  let gsplit : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) :=
    TauCeti.Probability.dirichletNormalize ∘ gammaSplitProdEquiv k
  have hgsplit : ((gammaMeasure (∑ i, a₁ i) 1).prod P₂).map gsplit =
      TauCeti.Probability.dirichletMeasure a₂ := by
    let μ2Fam : Unit ⊕ Fin k → Measure ℝ :=
      Sum.elim (fun _ ↦ gammaMeasure (∑ i, a₁ i) 1)
        (fun j ↦ gammaMeasure ((mu2FinParam α αInf n k).1 j) 1)
    have (s : Unit ⊕ Fin k) : IsProbabilityMeasure (μ2Fam s) := by
      rcases s with ⟨⟩ | j <;> dsimp [μ2Fam] <;> infer_instance
    have (i : Unit) : IsProbabilityMeasure (μ2Fam (Sum.inl i)) := inferInstance
    have (j : Fin k) : IsProbabilityMeasure (μ2Fam (Sum.inr j)) := inferInstance
    have hmp : ((gammaMeasure (∑ i, a₁ i) 1).prod P₂).map (gammaSplitProdEquiv k) =
        Measure.pi fun j : Fin (k + 1) ↦ gammaMeasure (a₂ j) 1 := by
      have he1 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)).symm
          (gammaMeasure (∑ i, a₁ i) 1) (Measure.pi fun _ : Unit ↦ gammaMeasure (∑ i, a₁ i) 1) :=
        (MeasureTheory.measurePreserving_piUnique (fun _ : Unit ↦ gammaMeasure (∑ i, a₁ i) 1)).symm
      have he2 : MeasurePreserving
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin k ↦ ℝ)).symm
          ((Measure.pi fun i : Unit ↦ μ2Fam (Sum.inl i)).prod
            (Measure.pi fun j : Fin k ↦ μ2Fam (Sum.inr j)))
          (Measure.pi μ2Fam) :=
        (MeasureTheory.measurePreserving_sumPiEquivProdPi μ2Fam).symm
      have he3 := MeasureTheory.measurePreserving_piCongrLeft
        (fun j : Fin (k + 1) ↦ gammaMeasure (a₂ j) 1) (gammaSplitEquiv k).symm
      have hEq : (Measure.pi fun s : Unit ⊕ Fin k ↦
            gammaMeasure (a₂ ((gammaSplitEquiv k).symm s)) 1) =
          Measure.pi μ2Fam := by
        congr 1
        funext s
        rcases s with ⟨⟩ | j
        · simp [μ2Fam, gammaSplitEquiv, a₂, ha₁_sum, mu2FinParam]
        · simp [μ2Fam, gammaSplitEquiv, a₂]
      rw [hEq] at he3
      exact (he3.comp (he2.comp (he1.prod (MeasurePreserving.id P₂)))).map_eq
    rw [show gsplit = TauCeti.Probability.dirichletNormalize ∘ gammaSplitProdEquiv k from rfl,
      ← Measure.map_map TauCeti.Probability.measurable_dirichletNormalize
        (gammaSplitProdEquiv k).measurable,
      hmp, TauCeti.Probability.map_dirichletNormalize_pi_gammaMeasure ha₂ one_pos]
  let joinProdEquiv : ((Fin (n + 1) → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (n + k + 1) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ Fin k ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (splitSumEquiv n k))
  let compL : (Fin (n + 1) → ℝ) × (Fin k → ℝ) → Fin (n + k) → ℝ :=
    fun p ↦ TFin n k (dropLastCoord n (TauCeti.Probability.dirichletNormalize p.1))
      (dropLastCoord k (gsplit (∑ i, p.1 i, p.2)))
  let compR : (Fin (n + 1) → ℝ) × (Fin k → ℝ) → Fin (n + k) → ℝ :=
    fun p ↦ dropLastCoord (n + k) (TauCeti.Probability.dirichletNormalize (joinProdEquiv p))
  have hLHS : (P₁.prod P₂).map compL = (μ₁.prod μ₂).map (fun p ↦ TFin n k p.1 p.2) := by
    let step2 : EuclideanSpace ℝ (Fin (n + 1)) × (ℝ × (Fin k → ℝ)) →
        (Fin n → ℝ) × (Fin k → ℝ) :=
      Prod.map (dropLastCoord n) (dropLastCoord k ∘ gsplit)
    have hm1 : Measurable step1 :=
      (TauCeti.Probability.measurable_dirichletNormalize.comp measurable_fst).prodMk
        ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
          measurable_snd)
    have hm_gsplit : Measurable gsplit :=
      TauCeti.Probability.measurable_dirichletNormalize.comp (gammaSplitProdEquiv k).measurable
    have hm2 : Measurable step2 :=
      (measurable_dropLastCoord n).prodMap ((measurable_dropLastCoord k).comp hm_gsplit)
    have hcomp : compL = (fun p ↦ TFin n k p.1 p.2) ∘ step2 ∘ step1 := rfl
    rw [hcomp, ← Measure.map_map (measurable_TFin n k) (hm2.comp hm1),
      ← Measure.map_map hm2 hm1, hstep1,
      ← Measure.map_prod_map _ _ (measurable_dropLastCoord n)
        ((measurable_dropLastCoord k).comp hm_gsplit),
      ← Measure.map_map (measurable_dropLastCoord k) hm_gsplit, hgsplit]
    rfl
  have hRHS : (P₁.prod P₂).map compR =
      finiteDirichletMeasure (n + k) (tailParam α (n + k)) αInf := by
    let μ3Fam : Fin (n + 1) ⊕ Fin k → Measure ℝ :=
      Sum.elim (fun i ↦ gammaMeasure (a₁ i) 1)
        (fun j ↦ gammaMeasure ((mu2FinParam α αInf n k).1 j) 1)
    have (s : Fin (n + 1) ⊕ Fin k) : IsProbabilityMeasure (μ3Fam s) := by
      rcases s with i | j <;> dsimp [μ3Fam] <;> infer_instance
    have (i : Fin (n + 1)) : IsProbabilityMeasure (μ3Fam (Sum.inl i)) := inferInstance
    have (j : Fin k) : IsProbabilityMeasure (μ3Fam (Sum.inr j)) := inferInstance
    let P₃ : Measure (Fin (n + k + 1) → ℝ) := Measure.pi fun idx ↦ gammaMeasure (a₃ idx) 1
    have hmp : (P₁.prod P₂).map joinProdEquiv = P₃ := by
      have he2 : MeasurePreserving
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ Fin k ↦ ℝ)).symm
          ((Measure.pi fun i ↦ μ3Fam (Sum.inl i)).prod (Measure.pi fun j ↦ μ3Fam (Sum.inr j)))
          (Measure.pi μ3Fam) :=
        (MeasureTheory.measurePreserving_sumPiEquivProdPi μ3Fam).symm
      have he3 := MeasureTheory.measurePreserving_piCongrLeft
        (fun idx : Fin (n + k + 1) ↦ gammaMeasure (a₃ idx) 1) (splitSumEquiv n k)
      have hEq : (Measure.pi fun s : Fin (n + 1) ⊕ Fin k ↦
            gammaMeasure (a₃ (splitSumEquiv n k s)) 1) =
          Measure.pi μ3Fam := by
        congr 1
        funext s
        simp only [ha₃_split]
        rcases s with i | j <;> rfl
      rw [hEq] at he3
      exact (he3.comp he2).map_eq
    have hcompR : compR = (dropLastCoord (n + k) ∘ TauCeti.Probability.dirichletNormalize) ∘
        joinProdEquiv := rfl
    rw [hcompR, ← Measure.map_map ((measurable_dropLastCoord (n + k)).comp
      TauCeti.Probability.measurable_dirichletNormalize) joinProdEquiv.measurable, hmp,
      ← Measure.map_map (measurable_dropLastCoord (n + k))
        TauCeti.Probability.measurable_dirichletNormalize,
      TauCeti.Probability.map_dirichletNormalize_pi_gammaMeasure ha₃ one_pos]
    rfl
  rw [← hLHS, ← hRHS]
  refine Measure.map_congr ?_
  have hae1 : ∀ᵐ p ∂(P₁.prod P₂), ∀ i, 0 < p.1 i :=
    Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_pi_gammaMeasure a₁ fun _ ↦ 1)
  have hae2 : ∀ᵐ p ∂(P₁.prod P₂), ∀ j, 0 < p.2 j :=
    Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_pi_gammaMeasure (mu2FinParam α αInf n k).1 fun _ ↦ 1)
  filter_upwards [hae1, hae2] with ⟨ω₁, ω₂⟩ hω₁ hω₂
  have hS1 : 0 < ∑ i, ω₁ i := Finset.sum_pos (fun i _ ↦ hω₁ i) Finset.univ_nonempty
  have hS2 : 0 < ∑ j, ω₂ j :=
    Finset.sum_pos (fun j _ ↦ hω₂ j) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hjoin_inl (i : Fin (n + 1)) :
      joinProdEquiv (ω₁, ω₂) (splitSumEquiv n k (Sum.inl i)) = ω₁ i := by
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + k + 1) ↦ ℝ)
      (splitSumEquiv n k)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ Fin k ↦ ℝ)).symm (ω₁, ω₂))
      (Sum.inl i)
    dsimp only [joinProdEquiv, MeasurableEquiv.trans_apply]
    exact h1
  have hjoin_inr (j : Fin k) :
      joinProdEquiv (ω₁, ω₂) (splitSumEquiv n k (Sum.inr j)) = ω₂ j := by
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + k + 1) ↦ ℝ)
      (splitSumEquiv n k)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ Fin k ↦ ℝ)).symm (ω₁, ω₂))
      (Sum.inr j)
    dsimp only [joinProdEquiv, MeasurableEquiv.trans_apply]
    exact h1
  have hStot : (∑ idx : Fin (n + k + 1), joinProdEquiv (ω₁, ω₂) idx) =
      (∑ i, ω₁ i) + (∑ j, ω₂ j) := by
    rw [← Fintype.sum_equiv (splitSumEquiv n k)
      (fun s ↦ joinProdEquiv (ω₁, ω₂) (splitSumEquiv n k s)) (joinProdEquiv (ω₁, ω₂))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ hjoin_inl i
    · exact Finset.sum_congr rfl fun j _ ↦ hjoin_inr j
  have hS2split : (∑ r : Fin (k + 1), gammaSplitProdEquiv k (∑ i, ω₁ i, ω₂) r) =
      (∑ i, ω₁ i) + (∑ j, ω₂ j) := by
    rw [Fin.sum_univ_castSucc, gammaSplitProdEquiv_last]
    have hpre : (∑ r : Fin k, gammaSplitProdEquiv k (∑ i, ω₁ i, ω₂) r.castSucc) = ∑ j, ω₂ j :=
      Finset.sum_congr rfl fun r _ ↦ gammaSplitProdEquiv_castSucc k _ _ r
    rw [hpre, add_comm]
  ext idx
  refine Fin.addCases (motive := fun idx ↦ compL (ω₁, ω₂) idx = compR (ω₁, ω₂) idx)
    (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [compL, compR, TFin_castAdd, dropLastCoord_apply,
      TauCeti.Probability.dirichletNormalize_apply, gsplit, Function.comp_apply, hStot, hS2split]
    have hsum_y : (∑ j : Fin k,
        gammaSplitProdEquiv k (∑ i, ω₁ i, ω₂) j.castSucc / ((∑ i, ω₁ i) + ∑ j, ω₂ j)) =
        (∑ j, ω₂ j) / ((∑ i, ω₁ i) + ∑ j, ω₂ j) := by
      rw [← Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ gammaSplitProdEquiv_castSucc k _ _ r
    have hj := hjoin_inl i.castSucc
    have hsi : splitSumEquiv n k (Sum.inl i.castSucc) = (Fin.castAdd k i).castSucc := by
      simp [splitSumEquiv]
    rw [hsi] at hj
    rw [hsum_y, hj]
    have hne1 : (∑ i, ω₁ i) ≠ 0 := hS1.ne'
    have hne : (∑ i, ω₁ i) + (∑ j, ω₂ j) ≠ 0 := (add_pos hS1 hS2).ne'
    field_simp
    ring
  · simp only [compL, compR, TFin_natAdd, dropLastCoord_apply,
      TauCeti.Probability.dirichletNormalize_apply, gsplit, Function.comp_apply, hStot, hS2split]
    have hj := hjoin_inr j
    have hsj : splitSumEquiv n k (Sum.inr j) = (Fin.natAdd n j).castSucc := rfl
    rw [hsj] at hj
    rw [gammaSplitProdEquiv_castSucc, hj]

/-- **Finite-dimensional disintegration identity `\eqref{step}` (`main.tex:172`)**:
integrating `f` against `μ^{(n+k)}_{α,α_∞}` equals the iterated integral against `μ_1` and
`μ_2^{(n+k)}` via `T_{n+k}`. -/
theorem TFin_disintegration {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ) (hk : 0 < k)
    {f : (Fin (n + k) → ℝ) → ℝ}
    (hf : Integrable f (finiteDirichletMeasure (n + k) (tailParam α (n + k)) αInf)) :
    ∫ z, f z ∂finiteDirichletMeasure (n + k) (tailParam α (n + k)) αInf =
      ∫ x, (∫ y, f (TFin n k x y)
        ∂finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2)
        ∂finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf := by
  have : IsProbabilityMeasure (finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf) :=
    isProbabilityMeasure_finiteDirichletMeasure (fun i ↦ hα i.1) hαInf
  have : IsProbabilityMeasure
      (finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2) :=
    isProbabilityMeasure_finiteDirichletMeasure
      (mu2FinParam_fst_pos hα hsum αInf n k) (mu2FinParam_snd_pos hα hαInf n k)
  rw [← map_TFin_finiteDirichletMeasure hα hsum hαInf n k hk] at hf ⊢
  rw [integral_map (measurable_TFin n k).aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ f (TFin n k p.1 p.2))
    ((integrable_map_measure hf.aestronglyMeasurable (measurable_TFin n k).aemeasurable).1 hf)

end Papers.arxiv_1810_09359
