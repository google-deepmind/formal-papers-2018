module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.HypercubeFourier
public import Papers.arxiv_1811_06510.TwoCubeClaim

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Layer-Cake Torus Integration and Measurability Primitives

This module proves the layer-cake exponential bound on `UnitAddCircle` and measurability /
Fourier-rewriting helpers used in Theorem 8 (Section 4.3, lines 1843–1870) of Rao
and Yehudayoff, *"Anti-concentration in most directions"* (`arXiv:1811.06510v2`, `CC BY 4.0`):

1. **Layer-cake exponential torus bound (`integral_exp_neg_mul_circleSinSum_le`)**: combines
   `haarAddCircle_circleSinSum_lt_le` (Section 4.3 `Claim`) with Fubini's theorem on `[0, 1]` and
   `∫_0^1 √(-ln t) dt ≤ 1` to bound `E_θ[exp(-c ν D(θ))]`.
2. **Measurability and torus rewriting (`measurable_condPhase`, `norm_sum_div_card_fourier_eq`)**:
   proves measurability of `η ↦ condPhase Y η x j y` and equates normalized exponential sums on
   `UnitAddCircle` with expectations against `uniformFinsetPMF B hBne`.

## Main declarations

* `Papers.arxiv_1811_06510.integral_exp_neg_mul_circleSinSum_le`:
  layer-cake upper bound on `∫ θ, exp(-c ν D(θ)) ∂haarAddCircle`.
* `Papers.arxiv_1811_06510.measurable_condPhase`:
  measurability of `condPhase Y · x j y`.
* `Papers.arxiv_1811_06510.norm_sum_div_card_fourier_eq`:
  rewrites `‖(∑ y ∈ B, fourier ⟨x, y⟩ θ) / |B|‖` using `uniformFinsetPMF` and `realIntInner`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Layer-cake integration in Section 4.3 (lines 1843–1870):
    `integral_exp_neg_mul_circleSinSum_le`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_1811_06510

section LayerCakeAndMeasurability

private lemma integral_sqrt_neg_log_le_one :
    IntegrableOn (fun t : ℝ ↦ Real.sqrt (-Real.log t)) (Set.Ioc (0 : ℝ) 1) volume ∧
      ∫ t in Set.Ioc (0 : ℝ) 1, Real.sqrt (-Real.log t) ≤ 1 := by
  have hlog_ii : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have hrhs_ii : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.log t) / 2) volume 0 1 :=
    (intervalIntegrable_const.sub hlog_ii).div_const 2
  have hrhs_io : IntegrableOn (fun t : ℝ ↦ (1 - Real.log t) / 2) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hrhs_ii
  have hmeas : Measurable (fun t : ℝ ↦ Real.sqrt (-Real.log t)) :=
    Real.continuous_sqrt.measurable.comp Real.measurable_log.neg
  have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖Real.sqrt (-Real.log t)‖ ≤ (1 - Real.log t) / 2 := by
    intro t ht
    have hlog_le : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
    have hnn : 0 ≤ -Real.log t := neg_nonneg.mpr hlog_le
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg ((-Real.log t) - 1)]
  have hle_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖Real.sqrt (-Real.log t)‖ ≤ (1 - Real.log t) / 2 :=
    (ae_restrict_mem measurableSet_Ioc).mono hbd
  have hlhs_io : IntegrableOn (fun t : ℝ ↦ Real.sqrt (-Real.log t)) (Set.Ioc 0 1) volume :=
    hrhs_io.mono' hmeas.aestronglyMeasurable hle_ae
  refine ⟨hlhs_io, ?_⟩
  have hmono : ∫ t in Set.Ioc (0 : ℝ) 1, Real.sqrt (-Real.log t) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.log t) / 2 := by
    refine setIntegral_mono_on hlhs_io hrhs_io measurableSet_Ioc fun t ht ↦ ?_
    have h := hbd t ht
    rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have hval : ∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.log t) / 2 = 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const hlog_ii,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      integral_log_from_zero, Real.log_one, mul_zero, zero_sub]
    norm_num
  exact hmono.trans_eq hval

/-- Layer-cake torus integral bound for Section 4.3 (`main.tex` lines 1843–1870): when `d_j ≠ 0`
on `G` and `λ n ≤ |G|`,
`E_θ[exp(-c ν D(θ))] ≤ exp(-c ν λ n / 4) + 4 r_ℓ(A) / (√(c ν) (λ n)^{2ℓ+1/2})`. -/
theorem integral_exp_neg_mul_circleSinSum_le {n : ℕ} {u v : Fin n → ℤ}
    {G : Finset (Fin n)} (hd : ∀ j ∈ G, twoCubeDiff u v j ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (hn : 0 < n) (hG : lam * (n : ℝ) ≤ (G.card : ℝ)) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (ℓ : ℕ+) :
    ∫ θ : UnitAddCircle, Real.exp (-c * ν * circleSinSum u v G θ) ∂AddCircle.haarAddCircle ≤
      Real.exp (-(c * ν * lam * (n : ℝ) / 4)) +
        4 * (twoCubeCollisionCount u v ℓ : ℝ) /
          (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) *
            Real.sqrt (lam * (n : ℝ)))) := by
  let D := circleSinSum u v G
  let μH : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hfinI : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  let S : Set (UnitAddCircle × ℝ) := {p | p.2 < Real.exp (-c * ν * D p.1)}
  have hS_meas : MeasurableSet S := by
    have hc1 : Continuous fun p : UnitAddCircle × ℝ ↦ p.2 := continuous_snd
    have hc2 : Continuous fun p : UnitAddCircle × ℝ ↦ Real.exp (-c * ν * D p.1) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_circleSinSum u v G).comp
        continuous_fst))
    exact measurableSet_lt hc1.measurable hc2.measurable
  let f : UnitAddCircle → ℝ → ℝ := fun θ t ↦ if t < Real.exp (-c * ν * D θ) then 1 else 0
  have hf_eq_ind : Function.uncurry f = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨θ, t⟩
    simp [f, S, Set.indicator_apply]
  have hf_int : Integrable (Function.uncurry f) (μH.prod μI) := by
    rw [hf_eq_ind]
    refine (integrable_const (1 : ℝ)).indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hf_int
  have hinner_θ : ∀ θ : UnitAddCircle,
      ∫ t, f θ t ∂μI = Real.exp (-c * ν * D θ) := by
    intro θ
    let a : ℝ := Real.exp (-c * ν * D θ)
    have ha0 : 0 < a := Real.exp_pos _
    have ha1 : a ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hD0 : 0 ≤ D θ := circleSinSum_nonneg u v G θ
      nlinarith [mul_pos hc hν]
    have hf_ind : (fun t ↦ f θ t) = (Set.Iio a).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      simp [f, a, Set.indicator_apply]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio a = Set.Ioo (0 : ℝ) a := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨⟨ht0, _⟩, hta⟩ ↦ ⟨ht0, hta⟩,
        fun ⟨ht0, hta⟩ ↦ ⟨⟨ht0, hta.le.trans ha1⟩, hta⟩⟩
    rw [hf_ind, setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ha0.le),
      sub_zero]
  have hinner_t : ∀ t : ℝ,
      ∫ θ, f θ t ∂μH = μH.real {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)} := by
    intro t
    have hf_ind : (fun θ ↦ f θ t) =
        {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext θ
      simp [f, Set.indicator_apply]
    have hmeas_t : MeasurableSet {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)} :=
      measurableSet_lt measurable_const
        (Real.continuous_exp.comp (continuous_const.mul (continuous_circleSinSum u v G))).measurable
    rw [hf_ind, integral_indicator hmeas_t, setIntegral_const, smul_eq_mul, mul_one]
  have hlayer : ∫ θ : UnitAddCircle, Real.exp (-c * ν * D θ) ∂μH =
      ∫ t in Set.Ioc (0 : ℝ) 1, μH.real {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)} := by
    calc
      ∫ θ : UnitAddCircle, Real.exp (-c * ν * D θ) ∂μH
        = ∫ θ : UnitAddCircle, (∫ t, f θ t ∂μI) ∂μH := by simp_rw [hinner_θ]
      _ = ∫ t, (∫ θ, f θ t ∂μH) ∂μI := hswap
      _ = ∫ t in Set.Ioc (0 : ℝ) 1,
            μH.real {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)} := by
          simp_rw [hinner_t]
          rfl
  let g : ℝ → ℝ := fun t ↦ μH.real {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)}
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume := by
    have hF : Integrable (fun t ↦ ∫ θ, f θ t ∂μH) μI := hf_int.integral_prod_right
    change Integrable g μI
    simpa only [g, hinner_t] using hF
  let a₀ : ℝ := Real.exp (-(c * ν * lam * (n : ℝ) / 4))
  have ha₀0 : 0 < a₀ := Real.exp_pos _
  have ha₀1 : a₀ ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    positivity
  have hsplit : ∫ t in Set.Ioc (0 : ℝ) 1, g t =
      (∫ t in Set.Ioc (0 : ℝ) a₀, g t) + ∫ t in Set.Ioc a₀ 1, g t := by
    have hU : Set.Ioc (0 : ℝ) a₀ ∪ Set.Ioc a₀ 1 = Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_union_Ioc_eq_Ioc ha₀0.le ha₀1
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) a₀) (Set.Ioc a₀ 1) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have h1 : IntegrableOn g (Set.Ioc (0 : ℝ) a₀) volume :=
      hg_int.mono_set (Set.Ioc_subset_Ioc_right ha₀1)
    have h2 : IntegrableOn g (Set.Ioc a₀ 1) volume :=
      hg_int.mono_set (Set.Ioc_subset_Ioc_left ha₀0.le)
    rw [← setIntegral_union hdisj measurableSet_Ioc h1 h2, hU]
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) a₀, g t ≤ a₀ := by
    have h1 : IntegrableOn g (Set.Ioc (0 : ℝ) a₀) volume :=
      hg_int.mono_set (Set.Ioc_subset_Ioc_right ha₀1)
    have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (0 : ℝ) a₀) volume :=
      integrableOn_const (hs := by simp)
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) a₀, g t ≤ 1 := fun t _ ↦ by
      dsimp [g, μH]
      exact MeasureTheory.measureReal_le_one
    have hm := setIntegral_mono_on h1 hc_int measurableSet_Ioc hle
    refine hm.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha₀0.le), sub_zero]
  have hcv : 0 < c * ν := mul_pos hc hν
  let K : ℝ := 4 * (twoCubeCollisionCount u v ℓ : ℝ) /
    (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) * Real.sqrt (lam * (n : ℝ))))
  obtain ⟨hlog_io, hlog_le⟩ := integral_sqrt_neg_log_le_one
  have hpart2 : ∫ t in Set.Ioc a₀ 1, g t ≤ K := by
    have h2 : IntegrableOn g (Set.Ioc a₀ 1) volume :=
      hg_int.mono_set (Set.Ioc_subset_Ioc_left ha₀0.le)
    have hsub_io : IntegrableOn (fun t : ℝ ↦ K * Real.sqrt (-Real.log t)) (Set.Ioc a₀ 1) volume :=
      (hlog_io.mono_set (Set.Ioc_subset_Ioc_left ha₀0.le)).const_mul K
    have hle : ∀ t ∈ Set.Ioc a₀ 1, g t ≤ K * Real.sqrt (-Real.log t) := by
      intro t ht
      have ht0 : 0 < t := ha₀0.trans ht.1
      let ρ : ℝ := -Real.log t / (c * ν)
      have hρ0 : 0 ≤ ρ := div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)) hcv.le
      have hρ1 : ρ ≤ lam * (n : ℝ) / 4 := by
        have hlt : Real.log a₀ < Real.log t := Real.log_lt_log ha₀0 ht.1
        dsimp [a₀] at hlt
        rw [Real.log_exp] at hlt
        rw [div_le_div_iff₀ hcv (by norm_num)]
        nlinarith
      have hset_eq : {θ : UnitAddCircle | t < Real.exp (-c * ν * D θ)} =
          {θ : UnitAddCircle | D θ < ρ} := by
        ext θ
        simp only [Set.mem_ofPred_eq]
        rw [← Real.log_lt_iff_lt_exp ht0]
        dsimp [ρ]
        constructor
        · intro h
          rw [lt_div_iff₀ hcv]
          linarith
        · intro h
          rw [lt_div_iff₀ hcv] at h
          linarith
      have hclaim := haarAddCircle_circleSinSum_lt_le hd hlam hn hG hρ0 hρ1 ℓ
      dsimp [g, μH]
      rw [hset_eq]
      refine hclaim.trans_eq ?_
      have hsq : Real.sqrt ρ = Real.sqrt (-Real.log t) / Real.sqrt (c * ν) :=
        Real.sqrt_div (neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)) (c * ν)
      rw [hsq]
      dsimp [K]
      ring
    have hm := setIntegral_mono_on h2 hsub_io measurableSet_Ioc hle
    have hmono2 : ∫ t in Set.Ioc a₀ 1, K * Real.sqrt (-Real.log t) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, K * Real.sqrt (-Real.log t) := by
      rw [integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [K]; positivity)
      exact setIntegral_mono_set hlog_io (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_left ha₀0.le))
    have hfin : ∫ t in Set.Ioc (0 : ℝ) 1, K * Real.sqrt (-Real.log t) ≤ K := by
      rw [integral_const_mul]
      calc
        K * ∫ t in Set.Ioc (0 : ℝ) 1, Real.sqrt (-Real.log t) ≤ K * 1 :=
            mul_le_mul_of_nonneg_left hlog_le (by dsimp [K]; positivity)
        _ = K := mul_one K
    exact hm.trans (hmono2.trans hfin)
  rw [hlayer, hsplit]
  exact add_le_add hpart1 hpart2

/-- Measurability of `η ↦ condPhase Y η x j y`. -/
theorem measurable_condPhase {n : ℕ} (Y : PMF (Fin n → ℤ)) (x : Fin n → ℝ) (j : Fin n)
    (y : Fin n → ℤ) : Measurable (fun η : ℝ ↦ condPhase Y η x j y) := by
  have hcond_eq : (fun η : ℝ ↦ condPhase Y η x j y) = fun η : ℝ ↦
      if condMinProb Y j y = 0 then 0 else
        Complex.arg (condTailExp Y η x j y 1 * starRingEnd ℂ (condTailExp Y η x j y (-1))) / 2 := by
    ext η
    exact condPhase_def Y η x j y
  rw [hcond_eq]
  by_cases h0 : condMinProb Y j y = 0
  · simp [h0, measurable_const]
  · simp only [h0, ↓reduceIte]
    have hcont : Continuous fun η : ℝ ↦
        condTailExp Y η x j y 1 * starRingEnd ℂ (condTailExp Y η x j y (-1)) := by
      have hc : ∀ ε : ℤ, Continuous fun η : ℝ ↦ condTailExp Y η x j y ε := fun ε ↦ by
        have heq : (fun η : ℝ ↦ condTailExp Y η x j y ε) = fun η : ℝ ↦
            (∑ z ∈ (pmOneFinset n).filter (fun z ↦ (∀ i : Fin n, i < j → z i = y i) ∧ z j = ε),
              ((Y z).toReal : ℂ) * Complex.exp (Complex.I * η * tailDotProduct x z j)) /
              (prefixBranchMass Y j y ε : ℂ) := by
          ext η
          exact condTailExp_def Y η x j y ε
        rw [heq]
        refine Continuous.div_const ?_ _
        refine continuous_finsetSum _ fun z _ ↦ continuous_const.mul ?_
        exact Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact (hc 1).mul (Complex.continuous_conj.comp (hc (-1)))
    exact (Complex.measurable_arg.comp hcont.measurable).div_const 2

/-- Rewrites `‖(∑ y ∈ B, fourier ⟨x, y⟩ θ) / |B|‖` as an expectation over `pmOneFinset n` against
`uniformFinsetPMF B hBne`. -/
theorem norm_sum_div_card_fourier_eq {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hBsub : B ⊆ pmOneFinset n) (hBne : B.Nonempty) (x : Fin n → ℤ) (θ : UnitAddCircle) :
    ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖ =
      ‖∑ y ∈ pmOneFinset n, ((uniformFinsetPMF B hBne y).toReal : ℂ) *
        Complex.exp (Complex.I *
          ((2 * Real.pi * ((AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) : ℝ) : ℂ) *
          realIntInner (fun i ↦ (x i : ℝ)) y)‖ := by
  classical
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)
  have ht_eq : (t : UnitAddCircle) = θ := AddCircle.coe_equivIoc
  have hsum :
      ∑ y ∈ pmOneFinset n, ((uniformFinsetPMF B hBne y).toReal : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) *
            realIntInner (fun i ↦ (x i : ℝ)) y) =
        (∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ) := by
    have hsplit : ∑ y ∈ pmOneFinset n, ((uniformFinsetPMF B hBne y).toReal : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) *
          realIntInner (fun i ↦ (x i : ℝ)) y) =
        ∑ y ∈ B, ((B.card : ℂ)⁻¹ * _root_.fourier (dotProduct x y) θ) := by
      rw [← Finset.sum_subset hBsub]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [uniformFinsetPMF_toReal hBne y]
        simp only [hy, ↓reduceIte, Complex.ofReal_inv, Complex.ofReal_natCast]
        congr 1
        conv_rhs => rw [← ht_eq]
        rw [_root_.fourier_coe_apply]
        simp only [Complex.ofReal_one, div_one]
        congr 1
        have hinner : realIntInner (fun i ↦ (x i : ℝ)) y = ((dotProduct x y : ℤ) : ℝ) := by
          rw [realIntInner_def, dotProduct]
          push_cast
          rfl
        rw [hinner]
        push_cast
        ring
      · intro y _ hyB
        rw [uniformFinsetPMF_toReal hBne y]
        simp only [hyB, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    rw [hsplit, ← Finset.mul_sum, div_eq_inv_mul]
  rw [hsum]

end LayerCakeAndMeasurability

end Papers.arxiv_1811_06510
