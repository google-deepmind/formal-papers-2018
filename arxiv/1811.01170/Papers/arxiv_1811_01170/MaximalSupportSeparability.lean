module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01170.HilbertDominantPoint
public import Papers.arxiv_1811_01170.HilbertSchmidtSupport

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Maximal Support Separability (`thMX1`, Example, `corCHe2`) (Section 4.5)

Formalization of the separability part of Section 4.5 of Anar Dosi, *Separable morphisms of
operator Hilbert systems, Pietsch factorizations and entanglement breaking maps*
(`arXiv:1811.01170v1`), continuing `Papers.«arxiv-1811.01170».HilbertSchmidtSupport`: the exact
countable-range / strict-maximality / norm-closure characterizations for Theorem `\label{thMX1}`,
the `dim H = 3` counterexample to literal Part 2 of `\label{thMX1}`, the `ℓ²` trigonometric
Example (lines 3776–3805), and Corollary `\label{corCHe2}`.

## Main declarations

* `Papers.«arxiv-1811.01170».thMX1_separable_iff`: exact characterization of separability for a
  unital positive map `T : C(X, ℂ) →L[ℂ] H` with `H`-support `k` (`IsMaximalHSupportOn μ i₀ k`
  together with `supportVectorField b i₀ k` taking `μ`-a.e. countably many values on the unit
  sphere `{t : ‖g(t)‖ = 1}`).
* `Papers.«arxiv-1811.01170».thMX1_separable_of_strictlyMaximal`,
  `Papers.«arxiv-1811.01170».thMX1_maximal_iff_mem_closure_separable`: sufficient strict-maximality
  condition and norm-closure equivalence for maximal supports.
* `Papers.«arxiv-1811.01170».thMX1_separable_counterexample`: concrete counterexample in `dim H = 3`
  on `X = [0, 1]` with `k₀ = 1`, `k₁(t) = cos(2πt)`, `k₂(t) = sin(2πt)` showing literal Part 2 of
  `\label{thMX1}` fails without the boundary countable-range hypothesis.
* `Papers.«arxiv-1811.01170».exmSec45Basis`, `Papers.«arxiv-1811.01170».exmSec45Support`,
  `Papers.«arxiv-1811.01170».exmSec45_separable_and_hilbertSchmidt`: Example (lines 3776–3805).
* `Papers.«arxiv-1811.01170».corCHe2`, `Papers.«arxiv-1811.01170».corCHe2_finite`,
  `Papers.«arxiv-1811.01170».corCHe2_fin`: Corollary `\label{corCHe2}`.

## Source correspondence

* `main.tex`, Section 4.5 (lines 3737–3856): `\label{thMX1}`
  (separability part), Example (lines 3776–3805), and `\label{corCHe2}` (lines 3807–3856).

## Formalization Notes

* In `main.tex`, Theorem `\label{thMX1}` (lines 3737–3745) asserts that a unital positive map
  `T : C(X, ℂ) →L[ℂ] H` is a separable morphism iff its `H`-support `k` is maximal. While every
  `H`-support on compact `X` is maximal (`IsHSupportOn.isMaximalHSupportOn`), taking `X = [0, 1]`
  with Lebesgue measure, `H = ℂ³`, `e = e₀`, `k₀ = 1`, `k₁(t) = cos(2πt)`, `k₂(t) = sin(2πt)`
  gives a maximal `H`-support whose map `T` is not separable (`thMX1_separable_counterexample`),
  because extreme points of the unit ball of `ℝ²` force the support vector field `g` to be `μ`-a.e.
  countably valued on `{‖g(t)‖ = 1}`. The exact equivalence is proved in `thMX1_separable_iff`,
  strict maximality (`‖g(t)‖ < 1` a.e.) in `thMX1_separable_of_strictlyMaximal`, and norm-closure
  in `thMX1_maximal_iff_mem_closure_separable`.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory Set Filter Function
open scoped ComplexOrder ENNReal NNReal InnerProductSpace lp Matrix MatrixOrder Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 0. Shared Private Measure and Charge Helpers -/

section SharedHelpers
variable {X : Type*} [MeasurableSpace X]

private lemma integrable_continuous_smul [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure X} [IsFiniteMeasure μ] (v : C(X, ℂ)) {f : X → E}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hbd : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) :
    Integrable (fun t ↦ v t • f t) μ :=
  Integrable.of_bound (v.continuous.aestronglyMeasurable.smul hf) (‖v‖ * max C 0) <|
    hbd.mono fun t ht ↦ (norm_smul (v t) (f t)).le.trans <|
      mul_le_mul (v.norm_coe_le_norm t) (ht.trans (le_max_left _ _)) (norm_nonneg _)
        (norm_nonneg _)

private lemma ae_eq_tsum_of_forall_continuous_integral
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {g : X → ℝ} {f : ℕ → X → ℝ}
    (hg : Integrable g μ) (hf_int : ∀ l, Integrable (f l) μ)
    (hf_sum : Summable fun l ↦ ∫ t, ‖f l t‖ ∂μ)
    (heq : ∀ v : C(X, ℝ), ∫ t, v t * g t ∂μ = ∑' l, ∫ t, v t * f l t ∂μ) :
    (∀ᵐ t ∂μ, Summable fun l ↦ f l t) ∧ g =ᵐ[μ] fun t ↦ ∑' l, f l t := by
  have hlt : ∫⁻ t, ∑' l, ‖f l t‖ₑ ∂μ < ∞ := by
    rw [lintegral_tsum fun l ↦ (hf_int l).aestronglyMeasurable.eNorm]
    simp_rw [show ∀ l, ∫⁻ t, ‖f l t‖ₑ ∂μ = ((∫ t, ‖f l t‖ ∂μ).toNNReal : ℝ≥0∞) from fun l ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int l), ENNReal.ofReal]]
    exact lt_top_iff_ne_top.mpr <| ENNReal.tsum_coe_ne_top_iff_summable.mpr <|
      NNReal.summable_coe.mp (hf_sum.congr fun l ↦
        (Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)).symm)
  have hs : ∀ᵐ t ∂μ, Summable fun l ↦ f l t :=
    (ae_lt_top' (AEMeasurable.tsum fun l ↦ (hf_int l).aestronglyMeasurable.eNorm) hlt.ne).mono
      fun t ht ↦ Summable.of_norm <| NNReal.summable_coe.mpr <|
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using ht.ne)
  have hts_int : Integrable (fun t ↦ ∑' l, f l t) μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦
        (Finset.range N).aestronglyMeasurable_fun_sum fun l _ ↦ (hf_int l).aestronglyMeasurable)
        (hs.mono fun t ht ↦ ht.hasSum.tendsto_sum_nat),
      lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlt⟩
  have hmul : ∀ (v : C(X, ℝ)) {c : X → ℝ}, Integrable c μ → Integrable (fun t ↦ v t * c t) μ :=
    fun v {_} hc ↦ hc.bdd_mul v.continuous.aestronglyMeasurable
      (ae_of_all _ fun t ↦ v.norm_coe_le_norm t)
  have heq' : ∀ v : C(X, ℝ), ∫ t, v t * g t ∂μ = ∫ t, v t * (∑' l, f l t) ∂μ := fun v ↦ by
    have hsv : Summable fun l ↦ ∫ t, ‖v t * f l t‖ ∂μ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦
        (integral_mono (hmul v (hf_int l)).norm ((hf_int l).norm.const_mul ‖v‖) fun t ↦ by
          change ‖v t * f l t‖ ≤ ‖v‖ * ‖f l t‖; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm t) (norm_nonneg _)).trans_eq
          (integral_const_mul _ _)) (hf_sum.mul_left ‖v‖)
    simpa only [tsum_mul_left] using
      (heq v).trans (integral_tsum_of_summable_integral_norm (fun l ↦ hmul v (hf_int l)) hsv)
  have hsub : ∀ {a b : X → ℝ}, Integrable a μ → Integrable b μ →
      (∀ v : C(X, ℝ), ∫ t, v t * a t ∂μ = ∫ t, v t * b t ∂μ) → ∀ᵐ t ∂μ, 0 ≤ a t - b t :=
    fun {a b} ha hb h ↦ ae_nonneg_of_forall_continuous_integral_mul_nonneg (ha.sub hb) fun v _ ↦ by
      rw [show (fun t ↦ v t * (a t - b t)) = fun t ↦ v t * a t - v t * b t from
          funext fun _ ↦ mul_sub _ _ _, integral_sub (hmul v ha) (hmul v hb), h v, sub_self]
  exact ⟨hs, (hsub hg hts_int heq').and (hsub hts_int hg fun v ↦ (heq' v).symm) |>.mono
    fun _ ⟨h1, h2⟩ ↦ by linarith⟩

private lemma norm_toDual_hermitian_smul_le [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : HermitianCharge X) (v : C(X, ℂ)) (w : E) :
    ‖toDualRadonEquiv (hermitianToRadon τ) v • w‖ ≤ ‖τ‖ * ‖v‖ * ‖w‖ :=
  (norm_smul _ _).le.trans <| mul_le_mul_of_nonneg_right (by
    simpa [(toDualRadonEquiv (X := X)).norm_map, hermitianToRadon.norm_map] using
      (toDualRadonEquiv (hermitianToRadon τ)).le_opNorm v) (norm_nonneg w)

private lemma indicatorCharge_norm_nonneg [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {A : Set X} (hA : MeasurableSet A) :
    let χ : Lp ℝ 1 μ := indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ)
    ‖withDensityHermitian μ χ‖ = μ.real A ∧ 0 ≤ (withDensityHermitian μ χ : SignedMeasure X) :=
  ⟨by rw [(withDensityHermitian μ).norm_map]; simp [norm_indicatorConstLp],
   withDensityHermitian_nonneg_of_ae_nonneg <| (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hA)
     (hμs := measure_ne_top _ _) (c := (1 : ℝ))).mono fun t ht ↦ by
       rw [ht]; by_cases h : t ∈ A <;> simp [h]⟩

private lemma indicatorCharge_eval [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Set X} (hA : MeasurableSet A) (v : C(X, ℂ)) (w : E) :
    toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ
      (indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ)))) v • w = ∫ t in A, v t • w ∂μ := by
  rw [toDualRadonEquiv_hermitianToRadon_withDensityHermitian, ← integral_smul_const,
    ← integral_indicator hA]
  refine integral_congr_ae <| (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hA)
    (hμs := measure_ne_top _ _) (c := (1 : ℝ))).mono fun t ht ↦ ?_
  change (v t * (((indicatorConstLp 1 hA (measure_ne_top _ _) (1 : ℝ) : X → ℝ) t) : ℂ)) • w = _
  rw [ht]; by_cases h : t ∈ A <;> simp [h]

private lemma simpleFunc_sum_apply {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (F : ι → SimpleFunc X E) (t : X) : (∑ f ∈ s, F f) t = ∑ f ∈ s, F f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma stronglyMeasurable_comp_countable_index {E : Type*} [NormedAddCommGroup E]
    {d : ℕ → E} {idx : X → ℕ} (hidx : ∀ m : ℕ, MeasurableSet {t : X | idx t = m}) :
    StronglyMeasurable (fun t ↦ d (idx t)) := by
  let s : ℕ → SimpleFunc X E := fun N ↦ ∑ m ∈ Finset.range N,
    SimpleFunc.piecewise {t : X | idx t = m} (hidx m) (SimpleFunc.const X (d m)) 0
  refine stronglyMeasurable_of_tendsto atTop (fun N ↦ (s N).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun t ↦ tendsto_atTop_of_eventually_const (i₀ := idx t + 1) fun N hN ↦ ?_)
  rw [show (s N) t = ∑ m ∈ Finset.range N, if idx t = m then d m else 0 from
      (simpleFunc_sum_apply _ _ t).trans (Finset.sum_congr rfl fun _ _ ↦ by
        simp [SimpleFunc.piecewise_apply]),
    Finset.sum_eq_single (idx t) (fun _ _ hm ↦ by simp [hm.symm])
      (fun hn ↦ absurd (Finset.mem_range.mpr hN) hn)]; simp

private lemma hasSum_measureReal_iUnion {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℕ → Set X} (hF : ∀ m, MeasurableSet (F m)) (hd : Pairwise (Disjoint on F)) :
    HasSum (fun m : ℕ ↦ μ.real (F m)) (μ.real (⋃ m, F m)) := by
  simpa [setIntegral_const] using
    hasSum_integral_iUnion hF hd (integrable_const (1 : ℝ)).integrableOn

private lemma real_inner_toLp_continuousMap [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (g : X → ℝ) (hg : MemLp (fun t ↦ (g t : ℂ)) 2 μ) (v : C(X, ℂ)) :
    (⟪hg.toLp _, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re = ∫ t, (v t).re * g t ∂μ := by
  rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t h1 h2
  rw [h1, h2, Complex.reCLM_apply, RCLike.inner_apply', Complex.conj_ofReal, Complex.re_ofReal_mul,
    mul_comm]

private lemma real_inner_l2Unit_continuousMap [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (v : C(X, ℂ)) :
    (⟪l2Unit μ, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re = ∫ t, (v t).re ∂μ := by
  rw [inner_l2Unit_eq_integral, integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v),
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (v.integrable _)]; rfl

private lemma integral_sin_linear_eq {c a b : ℝ} (hc : c ≠ 0) :
    ∫ x in a..b, Real.sin (c * x) = (Real.cos (c * a) - Real.cos (c * b)) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      simpa [mul_div_cancel_right₀ _ hc] using
        (((Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id x).const_mul c)).neg).div_const c)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (c * x)).intervalIntegrable a b)]; ring

end SharedHelpers

/-! ### 1. Separability Characterization in Theorem `thMX1` (Lines 3737–3774) -/

section SupportVectorFieldAndThMX1
section SupportVectorFieldAPI
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_sq_finset_sum_real_basis
    (b : HilbertBasis ι ℂ H) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ f ∈ s, ((c f : ℝ) : ℂ) • b f‖ ^ 2 = ∑ f ∈ s, (c f) ^ 2 := by
  classical
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, map_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Finset.sum_eq_single f (fun g _ hgf ↦ by rw [hbo g f]; simp [hgf]) (fun h ↦ absurd hf h),
    hbo f f]; simp [sq]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [CompleteSpace H]

private lemma geometric_splitting_on_ball [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {d : ℕ → H} (hd_perp : ∀ m, d m ∈ hilbertHermPerp e)
    {K : Submodule ℝ H} (hd_mem : ∀ m, d m ∈ K)
    (hd_dense : ∀ x ∈ K, ∀ ε > 0, ∃ m : ℕ, ‖x - d m‖ < ε)
    {g' : X → H} (hg'_meas : StronglyMeasurable g')
    {E : Set X} (hE : MeasurableSet E) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hE_good : ∀ t ∈ E, g' t ∈ K ∧ ‖g' t‖ ≤ 1 - δ) :
    ∃ (p : ℕ × ℕ → H) (q : ℕ × ℕ → HermitianCharge X),
      (∀ i, p i ∈ hilbertCone e) ∧ (∀ i, ‖p i‖ ≤ 2) ∧ (∀ i, 0 ≤ (q i : SignedMeasure X)) ∧
      Summable (fun i ↦ ‖q i‖) ∧ (∑' i, ‖q i‖) ≤ μ.real E ∧
      ∀ v : C(X, ℂ), HasSum (fun i ↦ toDualRadonEquiv (hermitianToRadon (q i)) v • p i)
        (∫ t in E, v t • (g' t + e) ∂μ) := by
  classical
  let α : ℕ → ℝ := fun | 0 => 1 - δ / 2 | n + 1 => δ / 2 ^ (n + 2)
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by
    cases n with | zero => dsimp only [α]; linarith | succ _ => dsimp only [α]; positivity
  have hα_hasSum : HasSum α 1 := (hasSum_nat_add_iff' 1 (f := α)).mp <| by
    have htail : HasSum (fun n : ℕ ↦ α (n + 1)) (δ / 2) :=
      (show (δ / 4) * 2 = δ / 2 by ring) ▸
        (by simpa [one_div] using hasSum_geometric_two.mul_left (δ / 4) :
          HasSum (fun n : ℕ ↦ (δ / 4) * ((1 : ℝ) / 2) ^ n) ((δ / 4) * 2)).congr_fun fun n ↦ by
            dsimp only [α]; rw [one_div, inv_pow, pow_add]; ring
    simpa [α] using htail
  let ε : ℕ → ℝ := fun | 0 => δ / 8 | _ + 1 => 1 / 4
  let pick : ℝ → H → ℕ := fun r x ↦ if h : ∃ m : ℕ, ‖x - d m‖ < r then Nat.find h else 0
  have hpick_meas : ∀ {r : ℝ} {f : X → H}, StronglyMeasurable f → ∀ m : ℕ,
      MeasurableSet {t : X | pick r (f t) = m} := fun {r f} hf m ↦ by
    have hb : ∀ j : ℕ, MeasurableSet {t : X | ‖f t - d j‖ < r} := fun j ↦
      measurableSet_lt (hf.sub stronglyMeasurable_const).norm.measurable measurable_const
    cases m with
    | zero =>
      exact (show {t : X | pick r (f t) = 0} = {t | ‖f t - d 0‖ < r} ∪ (⋃ j, {t | ‖f t - d j‖ < r})ᶜ
        by ext t; simp only [Set.mem_ofPred_eq, pick, Set.mem_union, Set.mem_compl_iff,
            Set.mem_iUnion]
           split_ifs with h
           · exact ⟨fun h0 ↦ Or.inl (h0 ▸ Nat.find_spec h), fun hx ↦ hx.elim
               (fun h0 ↦ Nat.eq_zero_of_le_zero (Nat.find_min' h h0)) (fun hn ↦ absurd h hn)⟩
           · simp [h]) ▸ (hb 0).union (MeasurableSet.iUnion hb).compl
    | succ k =>
      exact (show {t : X | pick r (f t) = k + 1} = {t | ‖f t - d (k + 1)‖ < r} \
          ⋃ j ∈ Finset.range (k + 1), {t | ‖f t - d j‖ < r} by
        ext t; simp only [Set.mem_ofPred_eq, pick, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range]
        split_ifs with h
        · rw [Nat.find_eq_iff]; simp
        · simp only [false_iff, not_and, not_not]; exact fun hk ↦ absurd ⟨k + 1, hk⟩ h) ▸
        (hb (k + 1)).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hb j)
  let rem : ℕ → X → H := Nat.rec g' fun n prev t ↦ prev t - α n • d (pick (ε n) ((α n)⁻¹ • prev t))
  let idx : ℕ → X → ℕ := fun n t ↦ pick (ε n) ((α n)⁻¹ • rem n t)
  have hstep_bound : ∀ (n : ℕ) (t : X), rem n t ∈ K → ‖(α n)⁻¹ • rem n t‖ + ε n ≤ 1 →
      ‖d (idx n t)‖ ≤ 1 ∧ ‖rem (n + 1) t‖ ≤ α (n + 1) / 2 := fun n t hK hsum ↦ by
    have hε : 0 < ε n := by cases n <;> dsimp only [ε] <;> positivity
    have hlt : ‖(α n)⁻¹ • rem n t - d (idx n t)‖ < ε n := by
      change ‖(α n)⁻¹ • rem n t - d (pick (ε n) ((α n)⁻¹ • rem n t))‖ < ε n
      dsimp only [pick]; split_ifs with h
      · exact Nat.find_spec h
      · exact absurd (hd_dense _ (K.smul_mem _ hK) (ε n) hε) h
    have htri := norm_le_norm_sub_add (d (idx n t)) ((α n)⁻¹ • rem n t); rw [norm_sub_rev] at htri
    have hrem : rem (n + 1) t = α n • ((α n)⁻¹ • rem n t - d (idx n t)) := by
      change rem n t - α n • d (idx n t) = _
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (hα_pos n).ne', one_smul]
    have hαε : α n * ε n ≤ α (n + 1) / 2 := by
      cases n with
      | zero => dsimp only [α, ε]; nlinarith
      | succ m => exact le_of_eq (by
          dsimp only [α, ε]; rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ 2 (m + 2)]; ring)
    refine ⟨by linarith, ?_⟩
    rw [hrem, norm_smul, Real.norm_of_nonneg (hα_pos n).le]
    exact (mul_le_mul_of_nonneg_left hlt.le (hα_pos n).le).trans hαε
  have hstep_props : ∀ n : ℕ, StronglyMeasurable (rem n) ∧
      (∀ m : ℕ, MeasurableSet {t : X | idx n t = m}) ∧
      ∀ t ∈ E, rem n t ∈ K ∧ (0 < n → ‖rem n t‖ ≤ α n / 2) ∧
        ‖d (idx n t)‖ ≤ 1 ∧ ‖rem (n + 1) t‖ ≤ α (n + 1) / 2 := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨hg'_meas, fun m ↦ hpick_meas (hg'_meas.const_smul (α 0)⁻¹) m, fun t ht ↦ ?_⟩
      obtain ⟨hK, hnorm⟩ := hE_good t ht
      have hsc : ‖(α 0)⁻¹ • rem 0 t‖ ≤ 1 - δ / 2 := by
        rw [show rem 0 t = g' t from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hα_pos 0).le), inv_mul_le_iff₀ (hα_pos 0)]
        dsimp only [α]; nlinarith [sq_nonneg δ]
      exact ⟨hK, fun h ↦ absurd h (Nat.lt_irrefl 0),
        hstep_bound 0 t hK (by dsimp only [ε]; linarith)⟩
    | succ k ih =>
      obtain ⟨hrem_sm, hidx_m, hbound⟩ := ih
      have hsm : StronglyMeasurable (rem (k + 1)) :=
        hrem_sm.sub ((stronglyMeasurable_comp_countable_index hidx_m).const_smul (α k))
      refine ⟨hsm, fun m ↦ hpick_meas (hsm.const_smul (α (k + 1))⁻¹) m, fun t ht ↦ ?_⟩
      obtain ⟨hK_k, _, _, hrem_le⟩ := hbound t ht
      have hK_next : rem (k + 1) t ∈ K := K.sub_mem hK_k (K.smul_mem (α k) (hd_mem _))
      have hsc : ‖(α (k + 1))⁻¹ • rem (k + 1) t‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hα_pos (k + 1)).le),
          inv_mul_le_iff₀ (hα_pos (k + 1))]; linarith
      exact ⟨hK_next, fun _ ↦ hrem_le, hstep_bound (k + 1) t hK_next (by dsimp only [ε]; linarith)⟩
  let F : ℕ × ℕ → Set X := fun nm ↦ E ∩ {t : X | idx nm.1 t = nm.2}
  have hF_meas : ∀ nm, MeasurableSet (F nm) := fun nm ↦ hE.inter ((hstep_props nm.1).2.1 nm.2)
  let p_vec : ℕ × ℕ → H := fun nm ↦ (if ‖d nm.2‖ ≤ 1 then d nm.2 else 0) + e
  let q_ch : ℕ × ℕ → HermitianCharge X := fun nm ↦
    α nm.1 • withDensityHermitian μ (indicatorConstLp 1 (hF_meas nm) (measure_ne_top _ _) (1 : ℝ))
  have hp_norm : ∀ nm, ‖p_vec nm‖ ≤ 2 := fun nm ↦ by
    dsimp only [p_vec]; split_ifs with hle
    · exact (norm_add_le _ _).trans (by rw [he_norm]; linarith)
    · rw [zero_add, he_norm]; norm_num
  have hq_norm : ∀ nm, ‖q_ch nm‖ = α nm.1 * μ.real (F nm) := fun nm ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hα_pos nm.1).le,
      (indicatorCharge_norm_nonneg μ (hF_meas nm)).1]
  have hF_disj : ∀ n : ℕ, Pairwise (Disjoint on fun m : ℕ ↦ F (n, m)) := fun _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ hti htj ↦ hij (hti.2.symm.trans htj.2)
  have hF_union : ∀ n : ℕ, (⋃ m : ℕ, F (n, m)) = E := fun _ ↦ by ext t; simp [F]
  have hq_summ_prod : Summable (fun nm : ℕ × ℕ ↦ ‖q_ch nm‖) ∧ (∑' nm, ‖q_ch nm‖) = μ.real E := by
    have hinner : ∀ n, HasSum (fun m ↦ ‖q_ch (n, m)‖) (α n * μ.real E) := fun n ↦ by
      simp_rw [hq_norm]
      exact (hF_union n ▸ hasSum_measureReal_iUnion (fun m ↦ hF_meas (n, m))
        (hF_disj n)).mul_left (α n)
    have houter : HasSum (fun n ↦ α n * μ.real E) (μ.real E) := by
      simpa using hα_hasSum.mul_right (μ.real E)
    have hs : Summable fun nm : ℕ × ℕ ↦ ‖q_ch nm‖ :=
      (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
        ⟨fun n ↦ (hinner n).summable, by simpa only [(hinner _).tsum_eq] using houter.summable⟩
    exact ⟨hs, (hs.hasSum.prod_fiberwise hinner).unique houter⟩
  refine ⟨p_vec, q_ch, fun nm ↦ by
      dsimp only [p_vec]; split_ifs with hle
      · simpa using add_smul_unit_mem_hilbertCone he_star he_norm (r := 1) (hd_perp nm.2) hle
      · simpa using (isUnitalCone_hilbertCone he_star he_norm).unit_mem,
    hp_norm, fun nm A hA ↦ mul_nonneg (hα_pos nm.1).le
      ((indicatorCharge_norm_nonneg μ (hF_meas nm)).2 A hA),
    hq_summ_prod.1, hq_summ_prod.2.le, fun v ↦ ?_⟩
  have hsumm_v : Summable fun nm : ℕ × ℕ ↦
      toDualRadonEquiv (hermitianToRadon (q_ch nm)) v • p_vec nm :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun nm ↦
      (norm_toDual_hermitian_smul_le _ v _).trans <|
        (mul_le_mul_of_nonneg_left (hp_norm nm) (by positivity)).trans_eq (by ring))
      (hq_summ_prod.1.mul_left (2 * ‖v‖))
  have hint_n : ∀ n : ℕ, IntegrableOn (fun t ↦ v t • (d (idx n t) + e)) E μ := fun n ↦
    integrable_continuous_smul v (C := 2)
      ((stronglyMeasurable_comp_countable_index (hstep_props n).2.1).aestronglyMeasurable.add
        aestronglyMeasurable_const) ((ae_restrict_mem hE).mono fun t ht ↦ (norm_add_le _ _).trans
          (by rw [he_norm]; linarith [((hstep_props n).2.2 t ht).2.2.1]))
  have hinner_v : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ toDualRadonEquiv (hermitianToRadon (q_ch (n, m))) v • p_vec (n, m))
        (α n • ∫ t in E, v t • (d (idx n t) + e) ∂μ) := fun n ↦ by
    have hterm : ∀ m, toDualRadonEquiv (hermitianToRadon (q_ch (n, m))) v • p_vec (n, m) =
        α n • ∫ t in F (n, m), v t • (d (idx n t) + e) ∂μ := fun m ↦ by
      rw [show hermitianToRadon (q_ch (n, m)) = (α n : ℂ) • hermitianToRadon
          (withDensityHermitian μ (indicatorConstLp 1 (hF_meas (n, m)) (measure_ne_top _ _) 1))
          from by rw [Complex.coe_smul]; exact map_smul hermitianToRadon _ _,
        map_smul, smul_apply, smul_eq_mul, ← smul_smul,
        indicatorCharge_eval μ (hF_meas (n, m)) v (p_vec (n, m)), Complex.coe_smul]
      congr 1; refine setIntegral_congr_fun (hF_meas (n, m)) fun t ht ↦ ?_
      have hidx_eq : idx n t = m := ht.2
      have hdn : ‖d m‖ ≤ 1 := hidx_eq ▸ ((hstep_props n).2.2 t ht.1).2.2.1
      simp only [p_vec, ite_eq_left_iff.mpr fun h ↦ absurd hdn h, hidx_eq]
    simp_rw [hterm]
    exact (hF_union n ▸ hasSum_integral_iUnion (fun m ↦ hF_meas (n, m)) (hF_disj n)
      (hF_union n ▸ hint_n n)).const_smul (α n)
  have houter_v : HasSum (fun n : ℕ ↦ α n • ∫ t in E, v t • (d (idx n t) + e) ∂μ)
      (∫ t in E, v t • (g' t + e) ∂μ) := by
    have hrem_eq : ∀ N t, g' t - ∑ n ∈ Finset.range N, α n • d (idx n t) = rem N t := fun N t ↦ by
      induction N with | zero => simp [rem] | succ k ih => rw [Finset.sum_range_succ, ← sub_sub, ih]
    have hpt_has : ∀ t ∈ E, HasSum (fun n ↦ α n • (v t • (d (idx n t) + e))) (v t • (g' t + e)) :=
      fun t ht ↦ by
        have h1 : HasSum (fun n ↦ α n • d (idx n t)) (g' t) :=
          (hasSum_iff_tendsto_nat_of_summable_norm <| Summable.of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) (fun n ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hα_pos n).le]
              exact mul_le_of_le_one_right (hα_pos n).le ((hstep_props n).2.2 t ht).2.2.1)
            hα_hasSum.summable).mpr <| by
            rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
              (by simpa using (hα_hasSum.summable.tendsto_atTop_zero.comp
                (tendsto_add_atTop_nat 1)).div_const 2)
            rw [norm_sub_rev, hrem_eq]; exact ((hstep_props (N + 1)).2.2 t ht).2.1 (Nat.succ_pos N)
        exact ((h1.add (by simpa using hα_hasSum.smul_const e)).const_smul (v t)).congr_fun
          fun n ↦ by rw [smul_add, smul_add, smul_add, smul_comm (α n), smul_comm (α n)]
    simp_rw [← integral_smul]
    have hsumm_int : Summable fun n : ℕ ↦ ∫ t in E, ‖α n • (v t • (d (idx n t) + e))‖ ∂μ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (integral_mono_ae ((hint_n n).smul (α n)).norm (integrable_const (α n * (2 * ‖v‖))) <|
          (ae_restrict_mem hE).mono fun t ht ↦ by
            change ‖α n • (v t • (d (idx n t) + e))‖ ≤ α n * (2 * ‖v‖)
            rw [norm_smul, Real.norm_of_nonneg (hα_pos n).le, norm_smul]
            exact mul_le_mul_of_nonneg_left ((mul_le_mul (v.norm_coe_le_norm t)
              ((norm_add_le _ _).trans (by
                rw [he_norm]; linarith [((hstep_props n).2.2 t ht).2.2.1]))
              (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)) (hα_pos n).le).trans_eq
          (by rw [setIntegral_const, smul_eq_mul]; ring))
        (hα_hasSum.summable.mul_right (2 * ‖v‖ * μ.real E))
    exact (integral_congr_ae <| (ae_restrict_mem hE).mono fun t ht ↦ (hpt_has t ht).tsum_eq) ▸
      hasSum_integral_of_summable_integral_norm (fun n ↦ (hint_n n).smul (α n)) hsumm_int
  exact (hsumm_v.hasSum.prod_fiberwise hinner_v).unique houter_v ▸ hsumm_v.hasSum

/-- **Repaired Theorem `\label{thMX1}` (Part 2, exact separability characterization)**:
a unital positive mapping `T : C(X, ℂ) →L[ℂ] H` with `H`-support `k` on `(X, μ)` and support
vector field `g = supportVectorField b i₀ k` is a separable morphism if and only if `k` is a
maximal `H`-support on `X` AND the boundary values `{g(t) : ‖g(t)‖ = 1}` lie `μ`-a.e. in a
countable subset `S ⊆ H`. -/
theorem thMX1_separable_iff [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {T : C(X, ℂ) →L[ℂ] H} (hT : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) :
    IsSeparableContinuousMap e T ↔
      IsMaximalHSupportOn μ i₀ k ∧
        ∃ S : Set H, S.Countable ∧ ∀ᵐ t ∂μ, ‖supportVectorField b i₀ k t‖ = 1 →
          supportVectorField b i₀ k t ∈ S := by
  classical
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  have hTeq : T = continuousSupportOp b hk := ContinuousLinearMap.ext hT
  subst hTeq
  set g := supportVectorField b i₀ k
  obtain ⟨hg_ae, hg_asm, _, _, hg_boch⟩ := supportVectorField_ae_properties b hb_star hi₀ hk
  let J := {f : ι // f ≠ i₀ ∧ k f ≠ 0}
  have : Countable J := countable_activeSupport hk
  constructor
  · intro hsep
    refine ⟨hk.isMaximalHSupportOn, ?_⟩
    obtain ⟨p, qs, hp, hqs, hlim⟩ := hsep
    obtain ⟨_, _, hhas_sum, _⟩ := IsSeparableContinuousMap.summable_norm_mul hp hqs hlim
    choose σ hσ_nn hσ_eq using fun l ↦ exists_hermitian_of_mem_positiveRadonCharges (hqs l)
    let r : ℕ → ℝ := fun l ↦ (⟪e, p l⟫_ℂ).re
    have hr_nn : ∀ l, 0 ≤ r l := fun l ↦
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hp l).2) (Real.sqrt_pos.mpr zero_lt_two)
    have hp_perp : ∀ l, ‖projPerp e (p l)‖ ≤ r l := fun l ↦
      ((mem_hilbertCone_iff_projPerp he_star he_norm).mp (hp l)).2
    let ζ : ℕ → H := fun l ↦ if r l = 0 then 0 else (r l)⁻¹ • projPerp e (p l)
    let μl : ℕ → HermitianCharge X := fun l ↦ r l • σ l
    have hζ_mem : ∀ l, ζ l ∈ closedUnitBallHermPerp e := fun l ↦ by
      dsimp only [ζ]; split_ifs with h0
      · exact zero_mem_closedUnitBallHermPerp e
      · have hr_pos : 0 < r l := lt_of_le_of_ne (hr_nn l) (Ne.symm h0)
        have hpp := projPerp_mem_hilbertHermPerp he_star he_norm (hp l).1
        refine ⟨by rw [star_smul, star_trivial, hpp.1],
          by rw [← Complex.coe_smul, inner_smul_right, hpp.2, mul_zero], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos,
          mul_one]; exact hp_perp l
    have hμl_nn : ∀ l, 0 ≤ (μl l : SignedMeasure X) := fun l A hA ↦
      mul_nonneg (hr_nn l) (hσ_nn l A hA)
    have hterm_eq : ∀ (l : ℕ) (v : C(X, ℂ)), toDualRadonEquiv (qs l) v • p l =
        toDualRadonEquiv (hermitianToRadon (μl l)) v • ζ l +
        toDualRadonEquiv (hermitianToRadon (μl l)) v • e := fun l v ↦ by
      have hp_split : p l = (r l : ℂ) • (ζ l + e) := by
        have hsp : p l = projPerp e (p l) + ((r l : ℝ) : ℂ) • e := by
          rw [inner_eq_re_of_hermitian (hp l).1 he_star]; simp [projPerp_apply]
        dsimp only [ζ]; split_ifs with h0
        · rw [hsp, show projPerp e (p l) = 0 from norm_le_zero_iff.mp (h0 ▸ hp_perp l), h0]; simp
        · rw [smul_add, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
            Complex.ofReal_one, one_smul, ← hsp]
      rw [← hσ_eq l, hp_split, show hermitianToRadon (μl l) = (r l : ℂ) • hermitianToRadon (σ l)
        from by rw [Complex.coe_smul]; exact map_smul hermitianToRadon (r l) (σ l)]
      simp only [map_smul, smul_apply, smul_eq_mul, smul_add, smul_smul]; ring_nf
    have hμ_dual : ∀ f : C(X, ℝ), toDualHermitianEquiv (measureToHermitian μ) f = ∫ t, f t ∂μ :=
      fun f ↦ by
        have h := congrArg Complex.re (toDualRadonEquiv_hermitianToRadon_realToRCLike
          (measureToHermitian μ) f)
        rw [hermitianToRadon_measureToHermitian, toDualRadonEquiv_measureToRadon_apply,
          show (fun t ↦ (f.realToRCLike ℂ) t) = fun t ↦ (f t : ℂ) from rfl,
          integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re] at h; exact h.symm
    have hreal_has : ∀ f : C(X, ℝ),
        HasSum (fun l ↦ toDualHermitianEquiv (μl l) f) (∫ t, f t ∂μ) := fun f ↦ by
      have he_has : HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (μl l)) (f.realToRCLike ℂ))
          (toDualRadonEquiv (measureToRadon μ) (f.realToRCLike ℂ)) :=
        (show innerSL ℂ e (continuousSupportOp b hk (f.realToRCLike ℂ)) =
            toDualRadonEquiv (measureToRadon μ) (f.realToRCLike ℂ) by
          rw [innerSL_apply_apply, ← hi₀, inner_basis_continuousSupportOp,
            hk.inner_unit_index_eq_integral, toDualRadonEquiv_measureToRadon_apply]) ▸
        ((hhas_sum (f.realToRCLike ℂ)).mapL (innerSL ℂ e)).congr_fun fun l ↦ by
          simp only [innerSL_apply_apply, hterm_eq l _, inner_add_right, inner_smul_right,
            (hζ_mem l).2.1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp
      rw [← hμ_dual f, ← Complex.ofReal_re (toDualHermitianEquiv (measureToHermitian μ) f),
        ← toDualRadonEquiv_hermitianToRadon_realToRCLike, hermitianToRadon_measureToHermitian]
      exact (he_has.mapL Complex.reCLM).congr_fun fun l ↦ by
        rw [Complex.reCLM_apply, toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.ofReal_re]
    have hμl_id : ∀ l, μl l ∈ closedIdeal (measureToHermitian μ) := fun l ↦ by
      rw [mem_closedIdeal_iff_variation_ac]
      refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
      have hsub : 0 ≤ ((measureToHermitian μ - μl l : HermitianCharge X) : SignedMeasure X) := by
        rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro f hf
        rw [← toDualHermitianEquiv_apply, map_sub, sub_apply, sub_nonneg, hμ_dual f,
          ← (hreal_has f).tsum_eq]
        exact (hreal_has f).summable.le_tsum l fun j _ ↦ by
          rw [toDualHermitianEquiv_apply]
          exact (hermitian_nonneg_iff_forall_nonneg_toDual _).mp (hμl_nn j) f hf
      have hle_A : (μl l : SignedMeasure X) A ≤ (measureToHermitian μ : SignedMeasure X) A := by
        have h0 := hsub A hA
        change 0 ≤ (measureToHermitian μ : SignedMeasure X) A - (μl l : SignedMeasure X) A at h0
        linarith
      have h1 := congrArg (fun τ : HermitianCharge X ↦ (τ : SignedMeasure X) A)
        (absCharge_eq_of_nonneg (hμl_nn l))
      rw [coe_absCharge, Measure.toSignedMeasure_apply_measurable hA, measureReal_def] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1]
      exact ENNReal.ofReal_eq_zero.mpr <| hle_A.trans_eq <| by
        rw [coe_measureToHermitian, Measure.toSignedMeasure_apply_measurable hA, measureReal_def,
          hμA, ENNReal.toReal_zero]
    choose m hm_eq using fun l ↦ exists_withDensityHermitian_eq_of_mem_closedIdeal (hμl_id l)
    have hm_nn : ∀ l, ∀ᵐ t ∂μ, 0 ≤ (m l : X → ℝ) t := fun l ↦
      ae_nonneg_of_forall_continuous_integral_mul_nonneg (L1.integrable_coeFn (m l)) fun f hf ↦ by
        rw [← toDualHermitianEquiv_withDensityHermitian, hm_eq l, toDualHermitianEquiv_apply]
        exact (hermitian_nonneg_iff_forall_nonneg_toDual _).mp (hμl_nn l) f hf
    have hm_summ_norm : Summable fun l ↦ ‖m l‖ := by
      have hm_norm : ∀ l, ‖m l‖ = toDualHermitianEquiv (μl l) 1 := fun l ↦ by
        rw [← (withDensityHermitian μ).norm_map, hm_eq l, ← hermitianToRadon.norm_map,
          norm_eq_re_eval_one_of_mem_positiveRadonCharges
            ((hermitianToRadon_mem_positiveRadonCharges_iff _).mpr (hμl_nn l)),
          show (1 : C(X, ℂ)) = (1 : C(X, ℝ)).realToRCLike ℂ by
            ext; simp [ContinuousMap.realToRCLike],
          toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.ofReal_re]
      simpa [hm_norm] using (hreal_has 1).summable
    have hsum_m := ae_eq_tsum_of_forall_continuous_integral (integrable_const (1 : ℝ))
      (fun l ↦ L1.integrable_coeFn (m l)) (hm_summ_norm.congr fun l ↦ L1.norm_eq_integral_norm _)
      fun f ↦ by
        rw [show (fun t ↦ f t * (1 : ℝ)) = fun t ↦ f t from funext fun _ ↦ mul_one _,
          ← (hreal_has f).tsum_eq]
        exact tsum_congr fun l ↦ by rw [← toDualHermitianEquiv_withDensityHermitian, hm_eq l]
    have hcoord_eq : ∀ f : J, ∀ᵐ t ∂μ,
        ((k f.1 : X → ℂ) t).re = ∑' l, (m l : X → ℝ) t * (⟪b f.1, ζ l⟫_ℂ).re := fun f ↦
      (ae_eq_tsum_of_forall_continuous_integral
        (show Integrable (fun t ↦ ((k f.1 : X → ℂ) t).re) μ from
          Complex.reCLM.integrable_comp ((Lp.memLp (k f.1)).integrable one_le_two))
        (fun l ↦ (L1.integrable_coeFn (m l)).mul_const _)
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ by
          have hbd : |(⟪b f.1, ζ l⟫_ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans <|
            (norm_inner_le_norm _ _).trans <| by
              rw [b.orthonormal.1 f.1, one_mul]; exact (hζ_mem l).2.2
          exact (integral_mono ((L1.integrable_coeFn (m l)).mul_const _).norm
            (L1.integrable_coeFn (m l)).norm fun t ↦ by
              change ‖(m l : X → ℝ) t * (⟪b f.1, ζ l⟫_ℂ).re‖ ≤ ‖(m l : X → ℝ) t‖
              rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (norm_nonneg ((m l : X → ℝ) t)) hbd).trans_eq
            (L1.norm_eq_integral_norm (m l)).symm) hm_summ_norm) fun v ↦ by
          let vc : C(X, ℂ) := v.realToRCLike ℂ
          have hhas_f := ((hhas_sum vc).mapL (innerSL ℂ (b f.1))).mapL Complex.reCLM
          have hlhs_f : Complex.reCLM (innerSL ℂ (b f.1) (continuousSupportOp b hk vc)) =
              ∫ t, v t * ((k f.1 : X → ℂ) t).re ∂μ := by
            rw [Complex.reCLM_apply, innerSL_apply_apply, inner_basis_continuousSupportOp,
              L2.inner_def, ← Complex.reCLM_apply,
              ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
            refine integral_congr_ae ?_
            filter_upwards [(lp_star_eq_iff_ae_im_eq_zero (k f.1)).mp (hk.star_eq f.1),
              ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ vc] with t him hvt
            rw [hvt, Complex.reCLM_apply, RCLike.inner_apply', show vc t = (v t : ℂ) from rfl]
            simp [him]; ring
          rw [← hlhs_f, ← hhas_f.tsum_eq]
          refine tsum_congr fun l ↦ ?_
          rw [hterm_eq l vc, innerSL_apply_apply, inner_add_right, inner_smul_right,
            inner_smul_right, ← hi₀, orthonormal_iff_ite.mp b.orthonormal f.1 i₀,
            ite_eq_right_iff.mpr fun h ↦ absurd h f.2.1, mul_zero, add_zero, Complex.reCLM_apply,
            toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.re_ofReal_mul,
            ← hm_eq l, toDualHermitianEquiv_withDensityHermitian, ← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).2
    refine ⟨Set.range ζ, Set.countable_range ζ, ?_⟩
    filter_upwards [hg_ae, hsum_m.1, hsum_m.2, ae_all_iff.mpr hm_nn, ae_all_iff.mpr hcoord_eq]
      with t ⟨hg_has, _, hg_sq⟩ hm_s hm_one hm_t hct hnorm1
    have hw_summ : Summable fun l : ℕ ↦ ((m l : X → ℝ) t : ℂ) • ζ l :=
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hm_t l)]
        exact mul_le_of_le_one_right (hm_t l) (hζ_mem l).2.2) hm_s
    set w := ∑' l : ℕ, ((m l : X → ℝ) t : ℂ) • ζ l
    have hbw : ∀ f : J, ⟪b f.1, w⟫_ℂ = (((k f.1 : X → ℂ) t).re : ℂ) := fun f ↦ by
      have h1 := (hw_summ.hasSum.mapL (innerSL ℂ (b f.1))).tsum_eq
      rw [innerSL_apply_apply] at h1; rw [← h1, hct f, Complex.ofReal_tsum]
      exact tsum_congr fun l ↦ by
        rw [innerSL_apply_apply, inner_smul_right,
          ← inner_eq_re_of_hermitian (hζ_mem l).1 (hb_star f.1), Complex.ofReal_mul,
          Complex.ofReal_re]
    have hgw_eq : (⟪g t, w⟫_ℂ).re = 1 := by
      have h3 := (hg_has.mapL (innerSL ℂ w)).mapL Complex.reCLM
      have hre : (⟪w, g t⟫_ℂ).re = ∑' f : J, ((k f.1 : X → ℂ) t).re ^ 2 := by
        rw [← innerSL_apply_apply ℂ w (g t), ← Complex.reCLM_apply, ← h3.tsum_eq]
        exact tsum_congr fun f ↦ by
          rw [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right,
            show ⟪w, b f.1⟫_ℂ = starRingEnd ℂ ⟪b f.1, w⟫_ℂ from (inner_conj_symm w (b f.1)).symm,
            hbw f]; simp [sq]
      rw [← Complex.conj_re (⟪g t, w⟫_ℂ), inner_conj_symm, hre, ← hg_sq, hnorm1, one_pow]
    have hgw_tsum : HasSum (fun l ↦ (m l : X → ℝ) t * (⟪g t, ζ l⟫_ℂ).re) 1 := by
      have h1 := (hw_summ.hasSum.mapL (innerSL ℂ (g t))).mapL Complex.reCLM
      rw [Complex.reCLM_apply, innerSL_apply_apply, hgw_eq] at h1
      exact h1.congr_fun fun l ↦ by
        rw [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right, Complex.re_ofReal_mul]
    have hdiff : HasSum (fun l ↦ (m l : X → ℝ) t * (1 - (⟪g t, ζ l⟫_ℂ).re)) 0 := by
      have hsub := (hm_one.symm ▸ hm_s.hasSum).sub hgw_tsum
      rw [sub_self] at hsub; exact hsub.congr_fun fun _ ↦ by ring
    have hterm_nn : ∀ l, 0 ≤ (m l : X → ℝ) t * (1 - (⟪g t, ζ l⟫_ℂ).re) := fun l ↦
      mul_nonneg (hm_t l) <| by
        have hcs : (⟪g t, ζ l⟫_ℂ).re ≤ 1 := (Complex.re_le_norm _).trans <|
          (norm_inner_le_norm _ _).trans <| by rw [hnorm1, one_mul]; exact (hζ_mem l).2.2
        linarith
    obtain ⟨l0, hl0_pos⟩ : ∃ l, 0 < (m l : X → ℝ) t := by
      by_contra hnone; push Not at hnone
      have h0 : ∑' l, (m l : X → ℝ) t = 0 := by
        rw [tsum_congr fun l ↦ le_antisymm (hnone l) (hm_t l)]; simp
      linarith [hm_one.symm]
    have hterm0 : (m l0 : X → ℝ) t * (1 - (⟪g t, ζ l0⟫_ℂ).re) = 0 :=
      le_antisymm ((hdiff.summable.le_tsum l0 fun j _ ↦ hterm_nn j).trans_eq hdiff.tsum_eq)
        (hterm_nn l0)
    have hre1 : (⟪g t, ζ l0⟫_ℂ).re = 1 := by
      rcases mul_eq_zero.mp hterm0 with h0 | h1 <;> linarith
    have hdist0 : ‖g t - ζ l0‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq ℂ, RCLike.re_to_complex, hnorm1, hre1]
      nlinarith [norm_nonneg (ζ l0), (hζ_mem l0).2.2]
    exact ⟨l0, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hdist0 (sq_nonneg _))))).symm⟩
  · rintro ⟨_, S, hS_cnt, hS_ae⟩
    let g' : X → H := hg_asm.mk g
    have hg'_sm : StronglyMeasurable g' := hg_asm.stronglyMeasurable_mk
    have hg'_ae : g =ᵐ[μ] g' := hg_asm.ae_eq_mk
    let K : Submodule ℝ H := (Submodule.span ℝ (Set.range fun f : J ↦ b f.1)).topologicalClosure
    have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
    let evalQ : Finset (J × ℚ) → H := fun s ↦ ∑ p ∈ s, ((p.2 : ℝ) : ℂ) • b p.1.1
    obtain ⟨d, hd_range⟩ := (Set.countable_range evalQ).exists_eq_range ⟨0, ∅, by simp [evalQ]⟩
    have hd_perp : ∀ m, d m ∈ hilbertHermPerp e := fun m ↦ by
      obtain ⟨s, hs⟩ : d m ∈ Set.range evalQ := hd_range ▸ Set.mem_range_self m
      rw [← hs]
      refine ⟨by simp only [evalQ, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal,
          hb_star],
        by simp only [evalQ, inner_sum, inner_smul_right]
           exact Finset.sum_eq_zero fun p _ ↦ by
             rw [← hi₀, orthonormal_iff_ite.mp b.orthonormal i₀ p.1.1]; simp [Ne.symm p.1.2.1]⟩
    have hd_K : ∀ m, d m ∈ K := fun m ↦ by
      obtain ⟨s, hs⟩ : d m ∈ Set.range evalQ := hd_range ▸ Set.mem_range_self m
      rw [← hs]
      exact Submodule.le_topologicalClosure _ <| Submodule.sum_mem _ fun p _ ↦ by
        rw [Complex.coe_smul]
        exact Submodule.smul_mem _ (p.2 : ℝ) (Submodule.subset_span ⟨p.1, rfl⟩)
    have hd_dense : ∀ x ∈ K, ∀ ε > 0, ∃ m : ℕ, ‖x - d m‖ < ε := fun x hx ε hε ↦ by
      obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
      obtain ⟨c, hc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (show y ∈ Submodule.span ℝ (Set.range fun f : J ↦ b f.1) from hy_span)
      have hpos_card : (0 : ℝ) < (c.support.card + 1 : ℝ) := by positivity
      choose q hq using fun f : J ↦ show ∃ r : ℚ, |(c f : ℝ) - (r : ℝ)| <
          (ε / 2) / (c.support.card + 1 : ℝ) by
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c f - (ε / 2) / (c.support.card + 1) <
          c f + (ε / 2) / (c.support.card + 1) by linarith [div_pos (half_pos hε) hpos_card])
        exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      let s : Finset (J × ℚ) := c.support.image fun f ↦ (f, q f)
      have hs_lt : ‖y - evalQ s‖ < ε / 2 := by
        rw [show evalQ s = ∑ f ∈ c.support, ((q f : ℝ) : ℂ) • b f.1 from
            Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
          show y = ∑ f ∈ c.support, ((c f : ℝ) : ℂ) • b f.1 by
            rw [← hc_eq]; simp [Finsupp.sum, Complex.coe_smul], ← Finset.sum_sub_distrib]
        calc ‖∑ f ∈ c.support, (((c f : ℝ) : ℂ) • b f.1 - ((q f : ℝ) : ℂ) • b f.1)‖
            ≤ ∑ _f ∈ c.support, (ε / 2) / (c.support.card + 1 : ℝ) :=
              (norm_sum_le _ _).trans <| Finset.sum_le_sum fun f _ ↦ by
                rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
                  Real.norm_eq_abs, b.orthonormal.1 f.1, mul_one]; exact (hq f).le
          _ < ε / 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ hpos_card]
              nlinarith [half_pos hε]
      obtain ⟨m, hm⟩ : evalQ s ∈ Set.range d := hd_range.symm ▸ Set.mem_range_self s
      refine ⟨m, hm ▸ ?_⟩
      have htri := norm_add_le (x - y) (y - evalQ s); rw [sub_add_sub_cancel] at htri
      linarith [show ‖x - y‖ < ε / 2 by simpa [dist_eq_norm] using hy_dist]
    have hg'_K : ∀ᵐ t ∂μ, g' t ∈ K ∧ g' t ∈ closedUnitBallHermPerp e := by
      filter_upwards [hg_ae, hg'_ae] with t ⟨hhas, hball, _⟩ heq
      exact heq ▸ ⟨hK_closed.mem_of_tendsto hhas (Eventually.of_forall fun s ↦
        Submodule.le_topologicalClosure _ <| Submodule.sum_mem _ fun f _ ↦ by
          rw [Complex.coe_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)),
        hball⟩
    let goodK : Set X := {t : X | g' t ∈ K}
    have hgoodK : MeasurableSet goodK :=
      (show goodK = {t : X | Metric.infDist (g' t) (K : Set H) = 0} by
        ext t; exact hK_closed.mem_iff_infDist_zero ⟨0, K.zero_mem⟩) ▸
      measurableSet_eq_fun ((Metric.continuous_infDist_pt _).comp_stronglyMeasurable
        hg'_sm).measurable measurable_const
    let E : ℕ → Set X := fun n ↦ goodK ∩
      {t : X | 1 - (1 / 2 : ℝ) ^ n ≤ ‖g' t‖ ∧ ‖g' t‖ < 1 - (1 / 2 : ℝ) ^ (n + 1)}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
      hgoodK.inter ((measurableSet_le measurable_const hg'_sm.norm.measurable).inter
        (measurableSet_lt hg'_sm.norm.measurable measurable_const))
    have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
      Set.disjoint_left.mpr fun t hti htj ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have h1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
          linarith [hti.2.2, htj.2.1]
        · have h1 : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
          linarith [htj.2.2, hti.2.1]
    choose pE qE hpE hpE_norm hqE_nn hqE_summ hqE_le hqE_has using fun n : ℕ ↦
      geometric_splitting_on_ball μ he_star he_norm hd_perp hd_K hd_dense hg'_sm
        (hE_meas n) (by positivity)
        (pow_le_of_le_one (by positivity) (by norm_num) (Nat.succ_ne_zero n))
        (fun t ht ↦ ⟨ht.1, ht.2.2.le⟩)
    obtain ⟨s, hs_range⟩ := ((hS_cnt.mono (Set.inter_subset_left (t := closedUnitBallHermPerp e))
      ).union (Set.countable_singleton 0)).exists_eq_range ⟨0, Or.inr rfl⟩
    have hs_ball : ∀ m : ℕ, s m ∈ closedUnitBallHermPerp e := fun m ↦ by
      rcases show s m ∈ (S ∩ closedUnitBallHermPerp e) ∪ {0} from
          hs_range ▸ Set.mem_range_self m with ⟨_, hb⟩ | h0
      · exact hb
      · rw [Set.mem_singleton_iff.mp h0]; exact zero_mem_closedUnitBallHermPerp e
    let B : ℕ → Set X := fun m ↦
      ({t : X | ‖g' t‖ = 1} ∩ {t : X | g' t = s m}) \ ⋃ j ∈ Finset.range m, {t : X | g' t = s j}
    have h_eq_sm : ∀ j : ℕ, MeasurableSet {t : X | g' t = s j} := fun j ↦
      (show {t : X | g' t = s j} = {t : X | ‖g' t - s j‖ = 0} by ext t; simp [sub_eq_zero]) ▸
      measurableSet_eq_fun (hg'_sm.sub stronglyMeasurable_const).norm.measurable measurable_const
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦
      ((measurableSet_eq_fun hg'_sm.norm.measurable measurable_const).inter (h_eq_sm m)).diff
        (Finset.measurableSet_biUnion _ fun j _ ↦ h_eq_sm j)
    have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦
      Set.disjoint_left.mpr fun t hti htj ↦ (lt_or_gt_of_ne hij).elim
        (fun hlt ↦ htj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hti.1.2⟩))
        (fun hgt ↦ hti.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hgt, htj.1.2⟩))
    let qB : ℕ → HermitianCharge X := fun m ↦
      withDensityHermitian μ (indicatorConstLp 1 (hB_meas m) (measure_ne_top _ _) (1 : ℝ))
    let p_all : ℕ ⊕ (ℕ × (ℕ × ℕ)) → H := Sum.elim (fun m ↦ s m + e) fun x ↦ pE x.1 x.2
    let q_all : ℕ ⊕ (ℕ × (ℕ × ℕ)) → RadonCharge X :=
      Sum.elim (fun m ↦ hermitianToRadon (qB m)) fun x ↦ hermitianToRadon (qE x.1 x.2)
    refine isSeparableContinuousMap_of_countable_hasSum (p := p_all) (q := q_all)
      (fun | .inl m => by
              change s m + e ∈ hilbertCone e
              simpa using add_smul_unit_mem_hilbertCone he_star he_norm (r := 1)
                ⟨(hs_ball m).1, (hs_ball m).2.1⟩ (hs_ball m).2.2
           | .inr x => hpE x.1 x.2)
      (fun | .inl m => (hermitianToRadon_mem_positiveRadonCharges_iff _).mpr
              (indicatorCharge_norm_nonneg μ (hB_meas m)).2
           | .inr x => (hermitianToRadon_mem_positiveRadonCharges_iff _).mpr (hqE_nn x.1 x.2))
      fun v ↦ ?_
    have hint_g' : Integrable (fun t ↦ v t • (g' t + e)) μ :=
      integrable_continuous_smul v (C := 2) (hg'_sm.aestronglyMeasurable.add
        aestronglyMeasurable_const) (hg'_K.mono fun _ ⟨_, hb⟩ ↦ (norm_add_le _ _).trans
          (by rw [he_norm]; linarith [hb.2.2]))
    have hB_has : HasSum (fun m : ℕ ↦ toDualRadonEquiv (hermitianToRadon (qB m)) v • (s m + e))
        (∫ t in ⋃ m, B m, v t • (g' t + e) ∂μ) := by
      have hterm : ∀ m : ℕ, toDualRadonEquiv (hermitianToRadon (qB m)) v • (s m + e) =
          ∫ t in B m, v t • (g' t + e) ∂μ := fun m ↦ by
        rw [indicatorCharge_eval μ (hB_meas m) v (s m + e)]
        exact setIntegral_congr_fun (hB_meas m) fun t ht ↦ by rw [show g' t = s m from ht.1.2]
      simp_rw [hterm]; exact hasSum_integral_iUnion hB_meas hB_disj hint_g'.integrableOn
    have hE_has : HasSum (fun x : ℕ × (ℕ × ℕ) ↦
        toDualRadonEquiv (hermitianToRadon (qE x.1 x.2)) v • pE x.1 x.2)
        (∫ t in ⋃ n, E n, v t • (g' t + e) ∂μ) := by
      have hqE_prod : Summable fun x : ℕ × (ℕ × ℕ) ↦ ‖qE x.1 x.2‖ :=
        (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hqE_summ,
          Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hqE_le
            (hasSum_measureReal_iUnion hE_meas hE_disj).summable⟩
      have hs : Summable fun x : ℕ × (ℕ × ℕ) ↦
          toDualRadonEquiv (hermitianToRadon (qE x.1 x.2)) v • pE x.1 x.2 :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦
          (norm_toDual_hermitian_smul_le _ v _).trans <|
            (mul_le_mul_of_nonneg_left (hpE_norm x.1 x.2) (by positivity)).trans_eq (by ring))
          (hqE_prod.mul_left (2 * ‖v‖))
      exact (hs.hasSum.prod_fiberwise fun n ↦ hqE_has n v).unique
        (hasSum_integral_iUnion hE_meas hE_disj hint_g'.integrableOn) ▸ hs.hasSum
    have hdisj_BE : Disjoint (⋃ m, B m) (⋃ n, E n) := Set.disjoint_left.mpr fun t htB htE ↦ by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp htB; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htE
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith [show ‖g' t‖ = 1 from hm.1.1, show ‖g' t‖ < 1 - (1 / 2 : ℝ) ^ (n + 1) from hn.2.2]
    have hcov_ae : ∀ᵐ t ∂μ, t ∈ (⋃ m, B m) ∪ (⋃ n, E n) := by
      filter_upwards [hg'_K, hg'_ae, hS_ae] with t ⟨hKt, hball⟩ heq hSt
      by_cases h1 : ‖g' t‖ = 1
      · left
        have hex : ∃ m : ℕ, g' t = s m :=
          let ⟨m, hm⟩ : g' t ∈ Set.range s := hs_range ▸ Or.inl ⟨heq ▸ hSt (heq.symm ▸ h1), hball⟩
          ⟨m, hm.symm⟩
        refine Set.mem_iUnion.mpr ⟨Nat.find hex, ⟨h1, Nat.find_spec hex⟩, fun hprev ↦ ?_⟩
        obtain ⟨j, hj, hjeq⟩ := Set.mem_iUnion₂.mp hprev
        exact Nat.find_min hex (Finset.mem_range.mp hj) hjeq
      · right
        have hex : ∃ n : ℕ, ‖g' t‖ < 1 - (1 / 2 : ℝ) ^ (n + 1) := by
          have ht0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          obtain ⟨n, hn⟩ := ((tendsto_order.mp ht0).2 (1 - ‖g' t‖)
            (sub_pos.mpr (lt_of_le_of_ne hball.2.2 h1))).exists
          exact ⟨n, by linarith⟩
        refine Set.mem_iUnion.mpr ⟨Nat.find hex, hKt, ?_, Nat.find_spec hex⟩
        cases h0 : Nat.find hex with
        | zero => simp [norm_nonneg]
        | succ k => exact not_lt.mp (Nat.find_min hex (h0 ▸ Nat.lt_succ_self k))
    have hsum_int : (∫ t in ⋃ m, B m, v t • (g' t + e) ∂μ) +
        (∫ t in ⋃ n, E n, v t • (g' t + e) ∂μ) = continuousSupportOp b hk v := by
      rw [← setIntegral_union hdisj_BE (MeasurableSet.iUnion hE_meas)
          hint_g'.integrableOn hint_g'.integrableOn,
        Measure.restrict_eq_self_of_ae_mem hcov_ae, hg_boch v]
      have hint_vg : Integrable (fun t ↦ v t • g t) μ :=
        Integrable.of_bound (v.continuous.aestronglyMeasurable.smul hg_asm) ‖v‖ <|
          hg_ae.mono fun t ⟨_, hball, _⟩ ↦ by
            rw [norm_smul]
            exact (mul_le_of_le_one_right (norm_nonneg _) hball.2.2).trans (v.norm_coe_le_norm t)
      rw [show ∫ t, v t • (g' t + e) ∂μ = ∫ t, v t • g t ∂μ + ∫ t, v t • e ∂μ by
          rw [← integral_add hint_vg ((v.integrable μ).smul_const e)]
          exact integral_congr_ae (hg'_ae.mono fun t ht ↦ by
            change v t • (g' t + e) = v t • g t + v t • e; rw [← ht, smul_add]),
        integral_smul_const, add_comm]
    exact hsum_int ▸ HasSum.sum
      (f := fun x : ℕ ⊕ (ℕ × (ℕ × ℕ)) ↦ toDualRadonEquiv (q_all x) v • p_all x) hB_has hE_has

/-- **Strict-maximality sufficient condition**: if `‖supportVectorField b i₀ k t‖ < 1` `μ`-a.e.,
then `T = continuousSupportOp b hk` is a separable morphism. -/
theorem thMX1_separable_of_strictlyMaximal [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    (hstrict : ∀ᵐ t ∂μ, ‖supportVectorField b i₀ k t‖ < 1) :
    IsSeparableContinuousMap e (continuousSupportOp b hk) :=
  (thMX1_separable_iff b hb_star hi₀ hk (fun _ ↦ rfl)).mpr
    ⟨hk.isMaximalHSupportOn, ∅, Set.countable_empty,
      hstrict.mono fun _ ht h1 ↦ absurd h1 (ne_of_lt ht)⟩

/-- **Norm-closure characterization**: `k` is a maximal `H`-support on `(X, μ)` if and only if
`T = continuousSupportOp b hk` belongs to the operator-norm closure of the separable morphisms
`C(X, ℂ) →L[ℂ] H`. -/
theorem thMX1_maximal_iff_mem_closure_separable [StarAddMonoid H] [StarModule ℂ H]
    [IsHilbertStarSpace H] (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) :
    IsMaximalHSupportOn μ i₀ k ↔
      continuousSupportOp b hk ∈
        closure {S : C(X, ℂ) →L[ℂ] H | IsSeparableContinuousMap e S} := by
  classical
  refine ⟨fun _ ↦ ?_, fun _ ↦ hk.isMaximalHSupportOn⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  set T := continuousSupportOp b hk
  set Eop := rankOneContinuousMap e (measureToRadon μ)
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖Eop - T‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have h1m_pos : 0 < 1 - δ := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  let kδ : ι → Lp ℂ 2 μ := fun f ↦ if f = i₀ then k i₀ else ((1 - δ : ℝ) : ℂ) • k f
  have hkδ : IsHSupportOn μ i₀ kδ := by
    rw [isHSupportOn_iff_finset_sum]
    refine ⟨fun f ↦ ?_, fun f ↦ ?_, by simp [kδ, hk.unit_eq], fun f hf ↦ ?_, fun v hv s hi₀_s ↦ ?_⟩
    · dsimp only [kδ]; split_ifs
      · exact hk.star_eq i₀
      · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hk.star_eq f]
    · dsimp only [kδ]; split_ifs
      · exact hk.ae_norm_le_one i₀
      · filter_upwards [Lp.coeFn_smul ((1 - δ : ℝ) : ℂ) (k f), hk.ae_norm_le_one f] with t hsm h1
        rw [hsm, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1m_pos.le]
        nlinarith [norm_nonneg ((k f : X → ℂ) t)]
    · simp only [kδ, ite_eq_right_iff.mpr fun h ↦ absurd h hf, inner_smul_right,
        hk.inner_unit_eq_zero hf, mul_zero]
    · have hterm : ∀ f ∈ s, (⟪kδ f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 =
          (1 - δ) ^ 2 * (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := fun f hf ↦ by
        have hne : f ≠ i₀ := fun h ↦ hi₀_s (h ▸ hf)
        simp only [kδ, ite_eq_right_iff.mpr fun h ↦ absurd h hne, inner_smul_left,
          Complex.conj_ofReal, Complex.re_ofReal_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, show kδ i₀ = k i₀ by simp [kδ]]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by nlinarith)).trans (hk.finset_sum_sq_le hv s hi₀_s)
  have hTδ_eq : continuousSupportOp b hkδ = T + δ • (Eop - T) := by
    ext v; refine b.repr.injective ?_; ext f
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_continuousSupportOp,
      add_apply, smul_apply, sub_apply, inner_add_right, ← Complex.coe_smul, inner_smul_right,
      inner_sub_right, inner_basis_continuousSupportOp]
    by_cases hf : f = i₀
    · subst hf
      simp only [kδ, ↓reduceIte, Eop, rankOneContinuousMap_apply, inner_smul_right, ← hi₀,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 f,
        toDualRadonEquiv_measureToRadon_apply, hk.inner_unit_index_eq_integral v]; simp
    · simp only [kδ, ite_eq_right_iff.mpr fun h ↦ absurd h hf, Eop, rankOneContinuousMap_apply,
        inner_smul_right, ← hi₀, orthonormal_iff_ite.mp b.orthonormal f i₀, mul_zero, zero_sub,
        inner_smul_left, Complex.ofReal_sub, Complex.ofReal_one, map_sub, map_one,
        Complex.conj_ofReal]; ring
  have hstrict : ∀ᵐ t ∂μ, ‖supportVectorField b i₀ kδ t‖ < 1 := by
    obtain ⟨hg_ae, _, _, _, _⟩ := supportVectorField_ae_properties b hb_star hi₀ hk
    obtain ⟨hgδ_ae, _, _, _, _⟩ := supportVectorField_ae_properties b hb_star hi₀ hkδ
    have : Countable {f : ι // f ≠ i₀ ∧ k f ≠ 0} := countable_activeSupport hk
    let eJ : {f : ι // f ≠ i₀ ∧ kδ f ≠ 0} ≃ {f : ι // f ≠ i₀ ∧ k f ≠ 0} :=
      Equiv.subtypeEquivRight fun f ↦ and_congr_right fun hf ↦ by
        simp only [kδ, ite_eq_right_iff.mpr fun h ↦ absurd h hf, ne_eq, smul_eq_zero,
          Complex.ofReal_eq_zero, h1m_pos.ne', false_or]
    have hae_sm : ∀ f : {f : ι // f ≠ i₀ ∧ k f ≠ 0},
        ∀ᵐ t ∂μ, ((kδ f.1 : X → ℂ) t).re = (1 - δ) * ((k f.1 : X → ℂ) t).re := fun f ↦ by
      filter_upwards [show ((kδ f.1 : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] _ from by
        simpa [kδ, f.2.1] using Lp.coeFn_smul ((1 - δ : ℝ) : ℂ) (k f.1)] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul,
        show (1 - (δ : ℂ)) = ((1 - δ : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    filter_upwards [hg_ae, hgδ_ae, ae_all_iff.mpr hae_sm]
      with t ⟨hg_has, hball, _⟩ ⟨hgδ_has, _, _⟩ hsm
    have hscaled : HasSum (fun f : {f : ι // f ≠ i₀ ∧ kδ f ≠ 0} ↦
        (((kδ f.1 : X → ℂ) t).re : ℂ) • b f.1)
        (((1 - δ : ℝ) : ℂ) • supportVectorField b i₀ k t) :=
      (eJ.hasSum_iff.mpr (hg_has.const_smul ((1 - δ : ℝ) : ℂ))).congr_fun fun f ↦ by
        change (((kδ f.1 : X → ℂ) t).re : ℂ) • b f.1 =
          ((1 - δ : ℝ) : ℂ) • (((k (eJ f).1 : X → ℂ) t).re : ℂ) • b (eJ f).1
        rw [smul_smul, ← Complex.ofReal_mul, ← hsm (eJ f)]; rfl
    rw [hgδ_has.unique hscaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1m_pos.le]
    exact (mul_le_of_le_one_right h1m_pos.le hball.2.2).trans_lt (by linarith)
  refine ⟨continuousSupportOp b hkδ,
    thMX1_separable_of_strictlyMaximal b hb_star hi₀ hkδ hstrict, ?_⟩
  rw [dist_eq_norm, hTδ_eq, show T - (T + δ • (Eop - T)) = -(δ • (Eop - T)) by abel, norm_neg,
    norm_smul, Real.norm_of_nonneg hδ_pos.le]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt <| by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (Eop - T)]

end SupportVectorFieldAPI
end SupportVectorFieldAndThMX1

/-! ### 3. Counterexample to Literal `thMX1` Part 2 in `dim H = 3` (Erratum #3) -/

section CounterexampleThMX1

/-- Lebesgue probability measure on `[0, 1]`. -/
def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = Measure.comap Subtype.val (volume : Measure ℝ) := rfl

private lemma unitIntervalMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalMeasure s = volume (Subtype.val '' s) := by
  rw [unitIntervalMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_apply Set.univ, Subtype.coe_image_univ, Real.volume_Icc]; norm_num

private lemma integral_unitIntervalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t : Set.Icc (0 : ℝ) 1, f t.1 ∂unitIntervalMeasure = ∫ x in (0 : ℝ)..1, f x := by
  have hemb := MeasurableEmbedding.subtype_coe (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [unitIntervalMeasure_def, ← hemb.integral_map, hemb.map_comap, Subtype.range_coe,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma memLp_cos_unitInterval :
    MemLp (fun t : Set.Icc (0 : ℝ) 1 ↦ (Real.cos (2 * Real.pi * t.1) : ℂ)) 2 unitIntervalMeasure :=
  MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private lemma memLp_sin_unitInterval :
    MemLp (fun t : Set.Icc (0 : ℝ) 1 ↦ (Real.sin (2 * Real.pi * t.1) : ℂ)) 2 unitIntervalMeasure :=
  MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

private def counterexampleSupport : Fin 3 → Lp ℂ 2 unitIntervalMeasure
  | ⟨0, _⟩ => l2Unit unitIntervalMeasure
  | ⟨1, _⟩ => memLp_cos_unitInterval.toLp _
  | ⟨2, _⟩ => memLp_sin_unitInterval.toLp _

private lemma counterexampleSupport_isHSupportOn :
    IsHSupportOn unitIntervalMeasure (0 : Fin 3) counterexampleSupport := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [isHSupportOn_iff_finset_sum]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, rfl, fun i hi ↦ ?_, fun v hv s h0s ↦ ?_⟩
  · rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact star_l2Unit unitIntervalMeasure
    · exact (lp_star_eq_iff_ae_im_eq_zero _).mpr <|
        (show counterexampleSupport ⟨1, hi⟩ = memLp_cos_unitInterval.toLp _ from rfl) ▸
          memLp_cos_unitInterval.coeFn_toLp.mono fun t ht ↦ by rw [ht]; exact Complex.ofReal_im _
    · exact (lp_star_eq_iff_ae_im_eq_zero _).mpr <|
        (show counterexampleSupport ⟨2, hi⟩ = memLp_sin_unitInterval.toLp _ from rfl) ▸
          memLp_sin_unitInterval.coeFn_toLp.mono fun t ht ↦ by rw [ht]; exact Complex.ofReal_im _
    · omega
  · rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact (show counterexampleSupport ⟨0, hi⟩ = l2Unit unitIntervalMeasure from rfl) ▸
        (coeFn_l2Unit unitIntervalMeasure).mono fun t ht ↦ by rw [ht]; simp
    · exact (show counterexampleSupport ⟨1, hi⟩ = memLp_cos_unitInterval.toLp _ from rfl) ▸
        memLp_cos_unitInterval.coeFn_toLp.mono fun t ht ↦ by
          rw [ht, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    · exact (show counterexampleSupport ⟨2, hi⟩ = memLp_sin_unitInterval.toLp _ from rfl) ▸
        memLp_sin_unitInterval.coeFn_toLp.mono fun t ht ↦ by
          rw [ht, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    · omega
  · rcases i with ⟨_ | _ | _ | _, hlt⟩
    · exact absurd rfl hi
    · rw [show counterexampleSupport ⟨1, hlt⟩ = memLp_cos_unitInterval.toLp _ from rfl,
        inner_l2Unit_eq_integral, integral_congr_ae memLp_cos_unitInterval.coeFn_toLp,
        integral_complex_ofReal, integral_unitIntervalMeasure (fun x ↦ Real.cos (2 * Real.pi * x)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
          simpa [mul_div_cancel_right₀ _ hpi] using ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
            ((hasDerivAt_id x).const_mul (2 * Real.pi))).div_const (2 * Real.pi))
          ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x)).intervalIntegrable
            0 1)]
      simp [Real.sin_two_pi]
    · rw [show counterexampleSupport ⟨2, hlt⟩ = memLp_sin_unitInterval.toLp _ from rfl,
        inner_l2Unit_eq_integral, integral_congr_ae memLp_sin_unitInterval.coeFn_toLp,
        integral_complex_ofReal, integral_unitIntervalMeasure (fun x ↦ Real.sin (2 * Real.pi * x)),
        integral_sin_linear_eq hpi]
      simp [Real.cos_two_pi]
    · omega
  · have hsub : s ⊆ ({1, 2} : Finset (Fin 3)) := fun i hi ↦ by
      rcases i with ⟨_ | _ | _ | _, hlt⟩
      · exact absurd hi h0s
      · simp
      · simp
      · omega
    let zf : Set.Icc (0 : ℝ) 1 → ℂ :=
      fun t ↦ ((v t).re : ℂ) * Complex.exp (↑(2 * Real.pi * t.1) * Complex.I)
    have hzf_int : Integrable zf unitIntervalMeasure :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    let z : ℂ := ∫ t, zf t ∂unitIntervalMeasure
    have h1eq : (⟪counterexampleSupport 1, ContinuousMap.toLp 2 unitIntervalMeasure ℂ v⟫_ℂ).re =
        z.re := (real_inner_toLp_continuousMap (μ := unitIntervalMeasure)
      (fun t ↦ Real.cos (2 * Real.pi * t.1)) memLp_cos_unitInterval v).trans <| by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hzf_int]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by
        change _ = (((v t).re : ℂ) * Complex.exp (↑(2 * Real.pi * t.1) * Complex.I)).re
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
    have h2eq : (⟪counterexampleSupport 2, ContinuousMap.toLp 2 unitIntervalMeasure ℂ v⟫_ℂ).re =
        z.im := (real_inner_toLp_continuousMap (μ := unitIntervalMeasure)
      (fun t ↦ Real.sin (2 * Real.pi * t.1)) memLp_sin_unitInterval v).trans <| by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hzf_int]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by
        change _ = (((v t).re : ℂ) * Complex.exp (↑(2 * Real.pi * t.1) * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im])
    have hz_norm : ‖z‖ ≤ ∫ t, (v t).re ∂unitIntervalMeasure :=
      (norm_integral_le_integral_norm zf).trans_eq <| integral_congr_ae (ae_of_all _ fun t ↦ by
        dsimp only [zf]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Complex.nonneg_iff.mp (hv t)).1])
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans ?_
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), h1eq, h2eq,
      show counterexampleSupport 0 = l2Unit unitIntervalMeasure from rfl,
      real_inner_l2Unit_continuousMap, show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    exact pow_le_pow_left₀ (norm_nonneg _) hz_norm 2

/-- **Erratum #3 Counterexample to `thMX1` Part 2**: on `X = [0, 1]` with Lebesgue measure,
`H = EuclideanSpace ℂ (Fin 3)`, `e = e₀`, `k₀ = 1`, `k₁(t) = cos(2πt)`, `k₂(t) = sin(2πt)`,
the family `k` is a maximal `H`-support on `X` (`IsMaximalHSupportOn`), yet the induced unital
positive map `T = continuousSupportOp b hk` is NOT separable (`¬ IsSeparableContinuousMap e T`). -/
theorem thMX1_separable_counterexample :
    ∃ (b : HilbertBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)))
      (k : Fin 3 → Lp ℂ 2 unitIntervalMeasure)
      (hk : IsHSupportOn unitIntervalMeasure (0 : Fin 3) k),
      (∀ i, star (b i) = b i) ∧ b 0 = EuclideanSpace.single 0 1 ∧
      IsMaximalHSupportOn unitIntervalMeasure (0 : Fin 3) k ∧
      ¬ IsSeparableContinuousMap (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
          (continuousSupportOp b hk) := by
  let b : HilbertBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    HilbertBasis.mkOfOrthogonalEqBot EuclideanSpace.orthonormal_single <| by
      rw [Submodule.eq_bot_iff]; intro x hx; ext i
      simpa [EuclideanSpace.inner_single_left] using (Submodule.mem_orthogonal _ _).mp hx
        (EuclideanSpace.single i 1) (Submodule.subset_span ⟨i, rfl⟩)
  have hb_coe : ∀ i : Fin 3, b i = EuclideanSpace.single i (1 : ℂ) := fun i ↦ by simp [b]
  have hb_star : ∀ i : Fin 3, star (b i) = b i := fun i ↦ by
    rw [hb_coe i]; ext j
    change star ((EuclideanSpace.single i (1 : ℂ)) j) = (EuclideanSpace.single i (1 : ℂ)) j
    fin_cases i <;> fin_cases j <;> simp
  have hk := counterexampleSupport_isHSupportOn
  refine ⟨b, counterexampleSupport, hk, hb_star, hb_coe 0, hk.isMaximalHSupportOn, fun hsep ↦ ?_⟩
  obtain ⟨_, S, hS_cnt, hS_ae⟩ :=
    (thMX1_separable_iff b hb_star (hb_coe 0) hk (fun _ ↦ rfl)).mp hsep
  obtain ⟨_, _, hg0, hg_ne, _⟩ := supportVectorField_ae_properties b hb_star (hb_coe 0) hk
  set g := supportVectorField b (0 : Fin 3) counterexampleSupport
  let φ : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℂ (Fin 3) := fun t ↦
    (Real.cos (2 * Real.pi * t.1) : ℂ) • b 1 + (Real.sin (2 * Real.pi * t.1) : ℂ) • b 2
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  have hg_eq_φ : ∀ᵐ t ∂unitIntervalMeasure, g t = φ t := by
    filter_upwards [hg0 0 rfl, hg_ne 1 (by decide), hg_ne 2 (by decide),
      memLp_cos_unitInterval.coeFn_toLp, memLp_sin_unitInterval.coeFn_toLp] with t h0 h1 h2 hf1 hf2
    refine b.repr.injective ?_; ext i; rw [b.repr_apply_apply, b.repr_apply_apply]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · change ⟪b 0, g t⟫_ℂ = ⟪b 0, φ t⟫_ℂ
      rw [h0]; simp only [φ, inner_add_right, inner_smul_right, hbo]; simp
    · change ⟪b 1, g t⟫_ℂ = ⟪b 1, φ t⟫_ℂ
      rw [h1, show (counterexampleSupport 1 : Set.Icc (0 : ℝ) 1 → ℂ) t = _ from hf1]
      simp only [φ, inner_add_right, inner_smul_right, hbo, Complex.ofReal_re,
        ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide, mul_one, mul_zero, add_zero]
    · change ⟪b 2, g t⟫_ℂ = ⟪b 2, φ t⟫_ℂ
      rw [h2, show (counterexampleSupport 2 : Set.Icc (0 : ℝ) 1 → ℂ) t = _ from hf2]
      simp only [φ, inner_add_right, inner_smul_right, hbo, Complex.ofReal_re,
        ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, mul_one, mul_zero, zero_add]
    · omega
  have hφ_norm : ∀ t : Set.Icc (0 : ℝ) 1, ‖φ t‖ = 1 := fun t ↦ (sq_eq_sq₀ (norm_nonneg _)
    zero_le_one).mp <| by
      have h := norm_sq_finset_sum_real_basis b ({1, 2} : Finset (Fin 3))
        (fun i ↦ if i = 1 then Real.cos (2 * Real.pi * t.1) else Real.sin (2 * Real.pi * t.1))
      simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte,
        show (2 : Fin 3) ≠ 1 by decide] at h
      rw [show φ t = _ from rfl, h, Real.cos_sq_add_sin_sq, one_pow]
  have hφ_in_S : ∀ᵐ t ∂unitIntervalMeasure, φ t ∈ S :=
    (hg_eq_φ.and hS_ae).mono fun t ⟨heq, hS⟩ ↦ heq ▸ hS (heq.symm ▸ hφ_norm t)
  have hφ_inj : Set.InjOn φ {t : Set.Icc (0 : ℝ) 1 | t.1 < 1} := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hcos : Real.cos (2 * Real.pi * t₁.1) = Real.cos (2 * Real.pi * t₂.1) := by
      simpa only [φ, inner_add_right, inner_smul_right, hbo, ↓reduceIte,
        show (1 : Fin 3) ≠ 2 by decide, mul_one, mul_zero, add_zero, Complex.ofReal_re] using
        congrArg (fun w ↦ (⟪b 1, w⟫_ℂ).re) heq
    have hsin : Real.sin (2 * Real.pi * t₁.1) = Real.sin (2 * Real.pi * t₂.1) := by
      simpa only [φ, inner_add_right, inner_smul_right, hbo, ↓reduceIte,
        show (2 : Fin 3) ≠ 1 by decide, mul_one, mul_zero, zero_add, Complex.ofReal_re] using
        congrArg (fun w ↦ (⟪b 2, w⟫_ℂ).re) heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (by rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin] :
        Complex.exp (↑(2 * Real.pi * t₁.1) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * t₂.1) * Complex.I))
    have hdiff : (t₁.1 - t₂.1 : ℝ) = n := by
      have him := congrArg Complex.im hn
      rw [Complex.mul_I_im, Complex.ofReal_re, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re,
        show (↑n * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) by
          rw [show (↑n * (2 * ↑Real.pi * Complex.I) : ℂ) = ↑((n : ℝ) * (2 * Real.pi)) * Complex.I by
            push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]] at him
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (t₁.1 - t₂.1 - n) * (2 * Real.pi) = 0)
        ).resolve_right (by positivity))
    have hn0 : n = 0 := by
      have ht1_lt : (t₁ : ℝ) < 1 := ht₁; have ht2_lt : (t₂ : ℝ) < 1 := ht₂
      have : (-1 : ℤ) < n := by
        exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [t₁.2.1, ht2_lt])
      have : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [t₂.2.1, ht1_lt])
      omega
    exact Subtype.ext (by rw [hn0, Int.cast_zero] at hdiff; linarith)
  have hcnt_pre : (φ ⁻¹' S).Countable :=
    (((Set.mapsTo_preimage φ S |>.mono_left Set.inter_subset_left).countable_of_injOn
      (hφ_inj.mono Set.inter_subset_right) hS_cnt).union
      (Set.countable_singleton (⟨1, by norm_num, le_rfl⟩ : Set.Icc (0 : ℝ) 1))).mono fun t ht ↦
      if hlt : t.1 < 1 then Or.inl ⟨ht, hlt⟩
      else Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm t.2.2 (not_lt.mp hlt))))
  have hle : (1 : ℝ≥0∞) ≤ unitIntervalMeasure (φ ⁻¹' S) + unitIntervalMeasure (φ ⁻¹' S)ᶜ :=
    (measure_univ (μ := unitIntervalMeasure)) ▸
      (measure_mono (Set.union_compl_self _).ge).trans (measure_union_le _ _)
  have hcompl : unitIntervalMeasure (φ ⁻¹' S)ᶜ = 0 := ae_iff.mp hφ_in_S
  rw [unitIntervalMeasure_apply, (hcnt_pre.image Subtype.val).measure_zero volume,
    hcompl, add_zero] at hle
  exact not_le_of_gt zero_lt_one hle

end CounterexampleThMX1

/-! ### 4. The `ℓ²` Trigonometric Example (Lines 3776–3805) -/

section TrigonometricExample

/-- Coordinatewise complex conjugation on `ℓ²(ι, ℂ)`. -/
scoped instance instStarLpTwo {ι : Type*} : Star (lp (fun _ : ι ↦ ℂ) 2) where
  star x := ⟨fun i ↦ star (x i), by
    change Memℓp (fun i ↦ star (x i)) 2; rw [memℓp_gen_iff (by norm_num)]
    simpa only [norm_star] using (lp.memℓp x).summable (by norm_num)⟩

private lemma star_lpTwo_apply {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (star x) i = star (x i) := rfl

/-- Coordinatewise additive involution on `ℓ²(ι, ℂ)`. -/
scoped instance instStarAddMonoidLpTwo {ι : Type*} : StarAddMonoid (lp (fun _ : ι ↦ ℂ) 2) where
  star_involutive x := by ext i; exact star_star (x i)
  star_add x y := by ext i; exact star_add (x i) (y i)

/-- Coordinatewise `*`-module structure on `ℓ²(ι, ℂ)`. -/
scoped instance instStarModuleComplexLpTwo {ι : Type*} :
    StarModule ℂ (lp (fun _ : ι ↦ ℂ) 2) where
  star_smul c x := by ext i; exact star_smul c (x i)

/-- Hilbert `*`-space structure on `ℓ²(ι, ℂ)` with coordinatewise conjugation. -/
scoped instance instIsHilbertStarSpaceLpTwo {ι : Type*} :
    IsHilbertStarSpace (lp (fun _ : ι ↦ ℂ) 2) where
  inner_star_star x y := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_star]
    exact tsum_congr fun i ↦ by
      simp only [star_lpTwo_apply, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star,
        mul_comm]

/-- Canonical Hilbert basis `{f_n}` of `ℓ²(ℕ, ℂ)` (line 3777). -/
def exmSec45Basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

theorem exmSec45Basis_def :
    exmSec45Basis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := rfl

private lemma exmSec45Basis_star (n : ℕ) : star (exmSec45Basis n) = exmSec45Basis n := by
  ext m; rw [star_lpTwo_apply]
  have h1 := congrArg (fun f ↦ f m) (HilbertBasis.repr_self exmSec45Basis n)
  change star ((exmSec45Basis.repr (exmSec45Basis n)) m) = (exmSec45Basis.repr (exmSec45Basis n)) m
  rw [h1, lp.single_apply (E := fun _ : ℕ ↦ ℂ) 2 n 1 m]; by_cases h : m = n <;> simp [h]

theorem exmSec45_memLp (n : ℕ) :
    MemLp (fun t : Set.Icc (-1 : ℝ) 1 ↦
      (((n + 2 : ℝ)⁻¹ * Real.sin ((n + 2) * Real.pi * t.1) : ℝ) : ℂ)) 2 exm11Measure :=
  MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (n + 2 : ℝ)⁻¹
    (ae_of_all _ fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))

/-- Trigonometric `ℓ²`-support on `([-1, 1], 2⁻¹ dt)`: `k_0 = 1` and
`k_{n+1}(t) = (n + 2)⁻¹ sin((n + 2) π t)` (lines 3782–3784). -/
def exmSec45Support : ℕ → Lp ℂ 2 exm11Measure
  | 0 => l2Unit exm11Measure
  | n + 1 => (exmSec45_memLp n).toLp _

theorem exmSec45Support_zero : exmSec45Support 0 = l2Unit exm11Measure := rfl

theorem exmSec45Support_succ (n : ℕ) :
    exmSec45Support (n + 1) = (exmSec45_memLp n).toLp
      (fun t : Set.Icc (-1 : ℝ) 1 ↦
        (((n + 2 : ℝ)⁻¹ * Real.sin ((n + 2) * Real.pi * t.1) : ℝ) : ℂ)) := rfl

private lemma integral_exm11Measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t : Set.Icc (-1 : ℝ) 1, f t.1 ∂exm11Measure = (2 : ℝ)⁻¹ • ∫ x in (-1 : ℝ)..1, f x := by
  have hemb := MeasurableEmbedding.subtype_coe (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc
  rw [exm11Measure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ← hemb.integral_map, hemb.map_comap, Subtype.range_coe,
    intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma tsum_inv_sq_add_two_le :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) ^ 2)⁻¹) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) ^ 2)⁻¹) ≤ 3 / 4 ∧
      (∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹) = Real.pi ^ 2 / 6 := by
  have hz : HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, sq, mul_zero, div_zero, sub_zero] at h1
    exact (show Real.pi * Real.pi / 6 = Real.pi ^ 2 / 6 by ring) ▸
      h1.congr_fun fun _ ↦ by push_cast; ring_nf
  have hshift : HasSum (fun n : ℕ ↦ ((n + 2 : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hz
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, inv_one] at h1
    exact h1.congr_fun fun _ ↦ by push_cast; ring_nf
  exact ⟨hshift.summable, hshift.tsum_eq.le.trans (by nlinarith [Real.pi_lt_d2, Real.pi_pos]),
    hz.tsum_eq⟩

/-- **Example (lines 3776–3805)**: `exmSec45Support` is a strictly maximal `ℓ²`-support on
`([-1, 1], 2⁻¹ dt)` (`∑_{n ≥ 0} (n + 2)⁻² ≤ 3/4 < 1`), so the induced unital positive map
`T : C([-1, 1], ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` is a separable morphism and its `L²`-extension `T_k` is
Hilbert–Schmidt with `‖T_k‖₂² ≤ π² / 6`. -/
theorem exmSec45_separable_and_hilbertSchmidt :
    ∃ hk : IsHSupportOn exm11Measure (0 : ℕ) exmSec45Support,
      (∀ᵐ t ∂exm11Measure, ‖supportVectorField exmSec45Basis (0 : ℕ) exmSec45Support t‖ < 1) ∧
      IsSeparableContinuousMap (exmSec45Basis 0) (continuousSupportOp exmSec45Basis hk) ∧
      let T_k := supportOp exmSec45Basis (star_l2Unit exm11Measure) norm_l2Unit_of_prob
        hk.isUnitalHSupportIn.1
      T_k.IsHilbertSchmidt ∧ T_k.hilbertSchmidtNorm ^ 2 ≤ Real.pi ^ 2 / 6 := by
  obtain ⟨hs_two, hle_34, hzeta⟩ := tsum_inv_sq_add_two_le
  have hk : IsHSupportOn exm11Measure (0 : ℕ) exmSec45Support := by
    rw [isHSupportOn_iff_finset_sum]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, rfl, fun n hn ↦ ?_, fun v hv s h0s ↦ ?_⟩
    · cases n with
      | zero => exact star_l2Unit exm11Measure
      | succ m =>
        exact exmSec45Support_succ m ▸ (lp_star_eq_iff_ae_im_eq_zero _).mpr
          ((exmSec45_memLp m).coeFn_toLp.mono fun t ht ↦ by rw [ht]; exact Complex.ofReal_im _)
    · cases n with
      | zero =>
        exact exmSec45Support_zero ▸ (coeFn_l2Unit exm11Measure).mono fun t ht ↦ by rw [ht]; simp
      | succ m =>
        exact exmSec45Support_succ m ▸ (exmSec45_memLp m).coeFn_toLp.mono fun t ht ↦ by
          rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
            (inv_le_one_of_one_le₀ (by linarith))
    · cases n with
      | zero => exact absurd rfl hn
      | succ m =>
        rw [exmSec45Support_succ, inner_l2Unit_eq_integral,
          integral_congr_ae (exmSec45_memLp m).coeFn_toLp, integral_complex_ofReal,
          integral_exm11Measure (fun x ↦ (m + 2 : ℝ)⁻¹ * Real.sin ((m + 2) * Real.pi * x)),
          intervalIntegral.integral_const_mul, integral_sin_linear_eq (by positivity)]
        simp [mul_neg, Real.cos_neg]
    · have hterm : ∀ n ∈ s, (⟪exmSec45Support n, ContinuousMap.toLp 2 exm11Measure ℂ v⟫_ℂ).re ^ 2 ≤
          ((n + 1 : ℝ) ^ 2)⁻¹ * (∫ t, (v t).re ∂exm11Measure) ^ 2 := fun n hn ↦ by
        cases n with
        | zero => exact absurd hn h0s
        | succ m =>
          rw [exmSec45Support_succ, real_inner_toLp_continuousMap
            (fun t : Set.Icc (-1 : ℝ) 1 ↦ (m + 2 : ℝ)⁻¹ * Real.sin ((m + 2) * Real.pi * t.1))
            (exmSec45_memLp m), ← sq_abs]
          have habs : |∫ t, (v t).re * ((m + 2 : ℝ)⁻¹ * Real.sin ((m + 2) * Real.pi * t.1))
              ∂exm11Measure| ≤ (m + 2 : ℝ)⁻¹ * ∫ t, (v t).re ∂exm11Measure :=
            abs_integral_le_integral_abs.trans <| (integral_mono
              (Continuous.integrable_of_hasCompactSupport (by fun_prop)
                (HasCompactSupport.of_compactSpace _)).abs
              ((Complex.reCLM.integrable_comp (v.integrable _)).const_mul _) fun t ↦ by
                have hv0 : 0 ≤ (v t).re := (Complex.nonneg_iff.mp (hv t)).1
                change |(v t).re * ((m + 2 : ℝ)⁻¹ * Real.sin ((m + 2) * Real.pi * t.1))| ≤
                  (m + 2 : ℝ)⁻¹ * (v t).re
                rw [abs_mul, abs_of_nonneg hv0, abs_mul, abs_of_pos (by positivity)]
                nlinarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (m + 2 : ℝ)⁻¹)
                  (Real.abs_sin_le_one ((m + 2) * Real.pi * t.1))]
              ).trans_eq (integral_const_mul _ _)
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq
            (by rw [mul_pow, inv_pow]; push_cast; ring)
      let emb : {n : ℕ // n ∈ s} ↪ ℕ := ⟨fun x ↦ x.1 - 1, fun a b hab ↦ Subtype.ext <| by
        have := Nat.one_le_iff_ne_zero.mpr (fun h ↦ h0s (h ▸ a.2))
        have := Nat.one_le_iff_ne_zero.mpr (fun h ↦ h0s (h ▸ b.2)); dsimp only at hab; omega⟩
      have hsum_s : ∑ n ∈ s, ((n + 1 : ℝ) ^ 2)⁻¹ ≤ 3 / 4 :=
        (show ∑ n ∈ s, ((n + 1 : ℝ) ^ 2)⁻¹ = ∑ m ∈ s.attach.map emb, ((m + 2 : ℝ) ^ 2)⁻¹ by
          rw [Finset.sum_map, ← Finset.sum_attach s]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have := Nat.one_le_iff_ne_zero.mpr (fun h ↦ h0s (h ▸ x.2))
          congr 2; exact_mod_cast (show x.1 + 1 = x.1 - 1 + 2 by omega)) ▸
          (hs_two.sum_le_tsum _ fun _ _ ↦ by positivity).trans hle_34
      rw [exmSec45Support_zero, real_inner_l2Unit_continuousMap]
      exact (Finset.sum_le_sum hterm).trans <| by
        rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (hsum_s.trans (by norm_num))
          (sq_nonneg _)).trans_eq (one_mul _)
  have hstrict : ∀ᵐ t ∂exm11Measure,
      ‖supportVectorField exmSec45Basis (0 : ℕ) exmSec45Support t‖ < 1 := by
    obtain ⟨hg_ae, _, _, _, _⟩ := supportVectorField_ae_properties exmSec45Basis exmSec45Basis_star
      (e := exmSec45Basis 0) rfl hk
    have hae_m : ∀ m : ℕ, ∀ᵐ t ∂exm11Measure,
        ((exmSec45Support (m + 1) : Set.Icc (-1 : ℝ) 1 → ℂ) t).re ^ 2 ≤ ((m + 2 : ℝ) ^ 2)⁻¹ :=
      fun m ↦ exmSec45Support_succ m ▸ (exmSec45_memLp m).coeFn_toLp.mono fun t ht ↦ by
        rw [ht, Complex.ofReal_re, mul_pow, inv_pow]
        exact mul_le_of_le_one_right (by positivity)
          (by nlinarith [Real.sin_sq_le_one ((m + 2) * Real.pi * t.1)])
    filter_upwards [hg_ae, ae_all_iff.mpr hae_m] with t ⟨_, _, hgsq⟩ hbd
    refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ?_; rw [one_pow, hgsq]
    let emb : {n : ℕ // n ≠ 0 ∧ exmSec45Support n ≠ 0} ↪ ℕ :=
      ⟨fun x ↦ x.1 - 1, fun a b hab ↦ Subtype.ext <| by
        have := Nat.one_le_iff_ne_zero.mpr a.2.1; have := Nat.one_le_iff_ne_zero.mpr b.2.1
        dsimp only at hab; omega⟩
    have hle_pt : ∀ x, ((exmSec45Support x.1 : Set.Icc (-1 : ℝ) 1 → ℂ) t).re ^ 2 ≤
        ((emb x + 2 : ℝ) ^ 2)⁻¹ := fun x ↦
      (show x.1 = (x.1 - 1) + 1 by have := Nat.one_le_iff_ne_zero.mpr x.2.1; omega) ▸ hbd (x.1 - 1)
    have hcomp := hs_two.comp_injective emb.injective
    exact ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt hcomp).tsum_le_tsum hle_pt
      hcomp).trans_lt ((hcomp.tsum_le_tsum_of_inj emb emb.injective (fun _ _ ↦ by positivity)
        (fun _ ↦ le_rfl) hs_two).trans_lt (hle_34.trans_lt (by norm_num)))
  obtain ⟨hHS, hnorm_sq, _⟩ := hk.supportOp_isHilbertSchmidt exmSec45Basis
  refine ⟨hk, hstrict,
    thMX1_separable_of_strictlyMaximal exmSec45Basis exmSec45Basis_star rfl hk hstrict, hHS, ?_⟩
  rw [hnorm_sq, ← hzeta]
  refine hk.isHSupportOnOfType_two.2.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mp (by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hs_two))
  cases n with
  | zero => rw [exmSec45Support_zero, norm_l2Unit_of_prob]; norm_num
  | succ m =>
    rw [exmSec45Support_succ, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    refine (integral_mono_ae (Complex.reCLM.integrable_comp (L2.integrable_inner _ _))
      (integrable_const (((m + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹) <|
      (exmSec45_memLp m).coeFn_toLp.mono fun t ht ↦ by
        change (⟪((exmSec45_memLp m).toLp _ : Set.Icc (-1 : ℝ) 1 → ℂ) t,
          ((exmSec45_memLp m).toLp _ : Set.Icc (-1 : ℝ) 1 → ℂ) t⟫_ℂ).re ≤ _
        rw [ht, RCLike.inner_apply', Complex.conj_ofReal, Complex.re_ofReal_mul,
          Complex.ofReal_re, ← sq, mul_pow, inv_pow,
          show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
        exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)).trans_eq (by simp)

end TrigonometricExample

/-! ### 5. Corollary `corCHe2` — Finitely Supported Atomic Measures and `C(Fin m, ℂ)` -/

section CorollaryCorCHe2
variable {X H ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

/-- **Corollary `\label{corCHe2}` (general finitely supported atomic measure, lines 3807–3846)**:
if `T : C(X, ℂ) →L[ℂ] H` is a unital positive mapping with `H`-support `k` on `(X, μ)` and `μ` is
supported on a finite set `S : Finset X` (`μ Sᶜ = 0`), then `k` is maximal, `T` is a separable
morphism, and `T^(∞)(M(C(X))_+) ⊆ max c`. -/
theorem corCHe2 (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {T : C(X, ℂ) →L[ℂ] H} (hT : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk v)
    (hatom : ∃ S : Finset X, μ (S : Set X)ᶜ = 0) :
    IsMaximalHSupportOn μ i₀ k ∧
      IsSeparableContinuousMap e T ∧
      QuantumSet.map T.toLinearMap (continuousMatrixPosCone X) ⊆q
        maxQuantization hilbertPairing (hilbertCone e) := by
  obtain ⟨S, hS⟩ := hatom
  have hsep : IsSeparableContinuousMap e T :=
    (thMX1_separable_iff b hb_star hi₀ hk hT).mpr
      ⟨hk.isMaximalHSupportOn, supportVectorField b i₀ k '' (S : Set X),
        (S.finite_toSet.image _).countable,
        (ae_iff.mpr hS).mono fun t ht _ ↦ Set.mem_image_of_mem _ ht⟩
  exact ⟨hk.isMaximalHSupportOn, hsep,
    hsep.amplification_subset_maxQuantization (hi₀ ▸ hb_star i₀) (hi₀ ▸ b.orthonormal.1 i₀)⟩

/-- **Corollary `\label{corCHe2}` (finite compact space `X`, lines 3848–3856)**: every unital
positive bounded linear map `T : C(X, ℂ) →L[ℂ] H` on a finite discrete space `X` is separable and
satisfies `T^(∞)(M(C(X))_+) ⊆ max c`. -/
theorem corCHe2_finite [Finite X]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {T : C(X, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap) :
    IsSeparableContinuousMap e T ∧
      QuantumSet.map T.toLinearMap (continuousMatrixPosCone X) ⊆q
        maxQuantization hilbertPairing (hilbertCone e) := by
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨μ, hprob, hreg, k, hk, hTeq, _⟩ := corCHe1 b hb_star hi₀ hT
  have ⟨_, hsep, hamp⟩ := corCHe2 b hb_star hi₀ hk hTeq ⟨Finset.univ, by simp⟩
  exact ⟨hsep, hamp⟩

/-- **Corollary `\label{corCHe2}` specialized to `ℓ^∞(m) = C(Fin m, ℂ)` (lines 3811–3815,
3848–3856)**: every unital positive mapping `T : C(Fin m, ℂ) →L[ℂ] H` is separable and maps
`continuousMatrixPosCone (Fin m) n` into `maxQuantization hilbertPairing (hilbertCone e) n`. -/
theorem corCHe2_fin (m : ℕ) (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {T : C(Fin m, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap) :
    IsSeparableContinuousMap e T ∧
      ∀ (n : ℕ) {v : Matrix (Fin n) (Fin n) C(Fin m, ℂ)},
        v ∈ continuousMatrixPosCone (Fin m) n →
        v.map T ∈ maxQuantization hilbertPairing (hilbertCone e) n := by
  obtain ⟨hsep, hamp⟩ := corCHe2_finite (X := Fin m) b hb_star hi₀ hT
  exact ⟨hsep, fun n v hv ↦ hamp n ⟨v, hv, rfl⟩⟩

end CorollaryCorCHe2

end
end Papers.arxiv_1811_01170
