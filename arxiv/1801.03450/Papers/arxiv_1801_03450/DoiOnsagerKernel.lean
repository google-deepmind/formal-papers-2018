module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_03450.DoiOnsagerSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.DifferenceQuotient

/-!
# 2D Doi–Onsager Interaction Kernel, Onsager Kernel, and Integral Operator

This module formalizes the 2D Doi–Onsager interaction kernels, Onsager's kernel, Lipschitz-to-`DoiY`
Sobolev lifting, and the nonlinear integral operator $\Gamma : Y \to Y$ from Section 4 of
Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v4`):

* `DoiKernel` and `onsagerKernel`: interaction kernels
  $\hat{K}(\theta) = \sum_{n=0}^\infty k_{n+1} \cos(2(n+1)\theta)$ in $W^{1,\infty}([0, 2\pi])$
  with $k_1 < k_2 < \cdots < 0$, and the exact Fourier series identity
  `onsagerKernel_eval_eq`: $\hat{K}(\theta) = |\sin\theta| - 2/\pi$.
* `exists_doiY_of_lipschitz`: Sobolev $W^{1,2}$ lifting of symmetric zero-mean Lipschitz functions
  on $[0, 2\pi]$ into `DoiY` with explicit gradient norm bound.
* `doiDenom`, `doiRawEval`, and `doiGammaY`: the 2D Doi–Onsager integral operator
  $\Gamma[u](\theta) = (\int_0^{2\pi} e^{-u(\theta)}\,d\theta)^{-1}
  \int_0^{2\pi} \hat{K}(\theta - \theta') e^{-u(\theta')}\,d\theta'$ mapping `DoiY` into `DoiY`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1801_03450

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Interval Topology

local instance instIsFiniteMeasureIoo2piKer :
    IsFiniteMeasure (volume.restrict (Ioo 0 (2 * Real.pi))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

local instance instIsFiniteMeasureI2piKer :
    IsFiniteMeasure (volume.restrict (I2pi : Set ℝ)) :=
  instIsFiniteMeasureIoo2piKer

private lemma continuous_memLp_Ioo2pi {h : ℝ → ℝ} (hh : Continuous h) :
    MemLp h 2 (volume.restrict (Ioo 0 (2 * Real.pi))) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
  refine (memLp_top_of_bound hh.aestronglyMeasurable (max B 0) ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact (hB θ (Ioo_subset_Icc_self hθ)).trans (le_max_left _ _)

private lemma exists_Icc_two_pi_shift (θ : ℝ) :
    ∃ (t : ℝ) (m : ℤ), t ∈ Icc 0 (2 * Real.pi) ∧ θ = t + (m : ℝ) * (2 * Real.pi) := by
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let t : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have h1 : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have h2 : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ Real.two_pi_pos] at h1
  rw [div_lt_iff₀ Real.two_pi_pos] at h2
  exact ⟨t, m, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, by dsimp [t]; ring⟩

theorem eq_zero_of_forall_mem_orthogonal_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} (b : ι → H)
    (hdense : Dense (Submodule.span ℝ (Set.range b) : Set H)) {z : H}
    (hz : ∀ j : ι, ⟪b j, z⟫_ℝ = 0) : z = 0 := by
  have horth : ∀ x ∈ Submodule.span ℝ (Set.range b), ⟪x, z⟫_ℝ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hmem => obtain ⟨j, rfl⟩ := hmem; exact hz j
    | zero => simp
    | add a c _ _ iha ihc => rw [inner_add_left, iha, ihc, add_zero]
    | smul r a _ iha => rw [inner_smul_left, starRingEnd_apply, star_trivial, iha, mul_zero]
  have hz_mem_cl : z ∈ closure (Submodule.span ℝ (Set.range b) : Set H) := by
    rw [dense_iff_closure_eq.mp hdense]; trivial
  have hinner_zero : ⟪z, z⟫_ℝ = 0 := by
    have hcont : Continuous fun x : H ↦ ⟪x, z⟫_ℝ := continuous_id.inner continuous_const
    have hzero_cl : z ∈ {x : H | ⟪x, z⟫_ℝ = 0} :=
      (isClosed_eq hcont continuous_const).closure_subset_iff.mpr
        (fun x hx ↦ horth x hx) hz_mem_cl
    exact hzero_cl
  exact inner_self_eq_zero.mp hinner_zero

private lemma memLp_toLp_mem_doiX {f : ℝ → ℝ}
    (hf_mem : MemLp f 2 (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hf_pi : ∀ θ : ℝ, f (θ + Real.pi) = f θ)
    (hf_ref : ∀ θ : ℝ, f (2 * Real.pi - θ) = f θ)
    (hf_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0) :
    hf_mem.toLp f ∈ DoiX := by
  rw [mem_doiX_iff]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [measurePreserving_add_pi_Ioo.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left Real.pi_pos.le)
        hf_mem.coeFn_toLp),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
        hf_mem.coeFn_toLp] with t h1 h2
    dsimp only [Function.comp_apply] at h1; rw [h1, h2, hf_pi]
  · filter_upwards [measurePreserving_sub_two_pi_Ioo.quasiMeasurePreserving.ae_eq_comp
      hf_mem.coeFn_toLp, hf_mem.coeFn_toLp] with t h1 h2
    dsimp only [Function.comp_apply] at h1; rw [h1, h2, hf_ref]
  · rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hf_mem.coeFn_toLp, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hf_mean

private lemma intervalIntegral_tsum_two_pi {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (hf_cont : ∀ m : ℕ, Continuous (f m))
    (hf_bound : ∀ (m : ℕ) (θ : ℝ), ‖f m θ‖ ≤ c m)
    (hc_sum : Summable c) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, f m θ =
      ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f m θ := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_tsum (fun m ↦ (hf_cont m).aestronglyMeasurable) ?_
  have hbound_int : ∀ m : ℕ, ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖f m θ‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi) * c m) := fun m ↦ by
    calc
      ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖f m θ‖ₑ
          ≤ ∫⁻ _ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (c m) :=
            setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf_bound m θ)
      _ = ENNReal.ofReal ((2 * Real.pi) * c m) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound_int)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg Real.two_pi_pos.le ((norm_nonneg (f m 0)).trans (hf_bound m 0)))
    (hc_sum.mul_left (2 * Real.pi))]
  exact ENNReal.ofReal_ne_top

private lemma integral_cos_series_mul_cos_two_succ {a : ℕ → ℝ} (ha_neg : ∀ m : ℕ, a m < 0)
    (ha_sum : Summable a) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' m : ℕ, a m * Real.cos (2 * ((m : ℝ) + 1) * θ)) * Real.cos (2 * ((n : ℝ) + 1) * θ) =
      Real.pi * a n := by
  let f : ℕ → ℝ → ℝ := fun m θ ↦
    (a m * Real.cos (2 * ((m : ℝ) + 1) * θ)) * Real.cos (2 * ((n : ℝ) + 1) * θ)
  have heq_tsum : (fun θ : ℝ ↦
      (∑' m : ℕ, a m * Real.cos (2 * ((m : ℝ) + 1) * θ)) * Real.cos (2 * ((n : ℝ) + 1) * θ)) =
      fun θ : ℝ ↦ ∑' m : ℕ, f m θ := by ext θ; dsimp only [f]; rw [← tsum_mul_right]
  rw [heq_tsum, intervalIntegral_tsum_two_pi (fun m ↦ by dsimp [f]; fun_prop)
    (fun m θ ↦ by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg (ha_neg m)]
      have h1 : -a m * |Real.cos (2 * ((m : ℝ) + 1) * θ)| ≤ -a m * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (neg_nonneg.mpr (ha_neg m).le)
      have h2 : (-a m * |Real.cos (2 * ((m : ℝ) + 1) * θ)|) *
          |Real.cos (2 * ((n : ℝ) + 1) * θ)| ≤
          (-a m * |Real.cos (2 * ((m : ℝ) + 1) * θ)|) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
          (mul_nonneg (neg_nonneg.mpr (ha_neg m).le) (abs_nonneg _))
      linarith) ha_sum.neg]
  have hterm : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f m θ =
      if m = n then Real.pi * a n else 0 := fun m ↦ by
    have hcos_eq : ∀ θ : ℝ, f m θ =
        (Real.pi * a m) * (doiBasisFn m θ * doiBasisFn n θ) := fun θ ↦ by
      dsimp only [f]; rw [doiBasisFn_apply, doiBasisFn_apply]
      have hpi : 0 < Real.pi := Real.pi_pos
      calc
        a m * Real.cos (2 * ((m : ℝ) + 1) * θ) * Real.cos (2 * ((n : ℝ) + 1) * θ)
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) * a m *
                ((1 / Real.sqrt Real.pi * Real.cos (2 * ((m : ℝ) + 1) * θ)) *
                 (1 / Real.sqrt Real.pi * Real.cos (2 * ((n : ℝ) + 1) * θ))) := by
              field_simp [hpi.ne']
        _ = (Real.pi * a m) *
              ((1 / Real.sqrt Real.pi * Real.cos (2 * ((m : ℝ) + 1) * θ)) *
               (1 / Real.sqrt Real.pi * Real.cos (2 * ((n : ℝ) + 1) * θ))) := by
              rw [Real.mul_self_sqrt hpi.le]
    simp_rw [hcos_eq]
    rw [intervalIntegral.integral_const_mul]
    have hinner : ∫ θ in (0 : ℝ)..(2 * Real.pi), doiBasisFn m θ * doiBasisFn n θ =
        ⟪doiBasisX m, doiBasisX n⟫_ℝ := by
      change _ = ⟪(doiBasisX m : L2TwoPi), (doiBasisX n : L2TwoPi)⟫_ℝ
      rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_doiBasisX m, coeFn_doiBasisX n] with θ hm hn
      rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, inner_doiBasisX_eq]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  simp_rw [hterm]
  exact (tsum_eq_single n fun m hm ↦ ite_eq_right hm).trans (ite_eq_left rfl)

/-! ### Part 1: 2D Doi–Onsager Kernels and Onsager's Kernel -/

/-- A 2D Doi–Onsager interaction kernel
$\hat{K}(\theta) = \sum_{n=0}^\infty k_{n+1} \cos(2(n+1)\theta)$ in $W^{1,\infty}([0, 2\pi])$
with strictly increasing negative cosine coefficients $k_1 < k_2 < \cdots < 0$. -/
structure DoiKernel where
  /-- Cosine Fourier coefficients `k_{n+1}` for `n : ℕ`. -/
  coeff : ℕ → ℝ
  /-- All cosine coefficients are strictly negative. -/
  coeff_neg : ∀ n : ℕ, coeff n < 0
  /-- The negative cosine coefficients are strictly increasing (`k₁ < k₂ < ⋯ < 0`). -/
  coeff_strictMono : StrictMono coeff
  /-- Absolute summability of the cosine coefficients. -/
  summable_coeff : Summable coeff
  /-- Lipschitz constant bound for the kernel on `ℝ`. -/
  derivBound : ℝ
  /-- Nonnegativity of `derivBound`. -/
  derivBound_nonneg : 0 ≤ derivBound
  /-- Global Lipschitz continuity of the kernel series with constant `derivBound`. -/
  lipschitz_eval :
    LipschitzWith (Real.toNNReal derivBound)
      (fun θ : ℝ ↦ ∑' n : ℕ, coeff n * Real.cos (2 * ((n : ℝ) + 1) * θ))

/-- Pointwise evaluation $\hat{K}(\theta) = \sum_{n=0}^\infty k_{n+1} \cos(2(n+1)\theta)$. -/
@[expose]
noncomputable def DoiKernel.eval (K : DoiKernel) (θ : ℝ) : ℝ :=
  ∑' n : ℕ, K.coeff n * Real.cos (2 * ((n : ℝ) + 1) * θ)

/-- Public definitional formula for `DoiKernel.eval`. -/
theorem DoiKernel.eval_eq (K : DoiKernel) (θ : ℝ) :
    K.eval θ = ∑' n : ℕ, K.coeff n * Real.cos (2 * ((n : ℝ) + 1) * θ) := rfl

/-- Supremum norm $\|\hat{K}\|_\infty = \sup_{\theta \in [0, 2\pi]} |\hat{K}(\theta)|$. -/
noncomputable def DoiKernel.supNorm (K : DoiKernel) : ℝ :=
  sSup (Set.range fun θ : Set.Icc 0 (2 * Real.pi) ↦ |K.eval θ.1|)

theorem DoiKernel.continuous_eval (K : DoiKernel) : Continuous K.eval :=
  K.lipschitz_eval.continuous

theorem DoiKernel.eval_neg (K : DoiKernel) (θ : ℝ) : K.eval (-θ) = K.eval θ := by
  rw [K.eval_eq, K.eval_eq]; refine tsum_congr fun n ↦ ?_
  rw [show 2 * ((n : ℝ) + 1) * (-θ) = -(2 * ((n : ℝ) + 1) * θ) by ring, Real.cos_neg]

theorem DoiKernel.eval_add_pi (K : DoiKernel) (θ : ℝ) : K.eval (θ + Real.pi) = K.eval θ := by
  dsimp only [DoiKernel.eval]; refine tsum_congr fun n ↦ ?_
  rw [show 2 * ((n : ℝ) + 1) * (θ + Real.pi) =
      2 * ((n : ℝ) + 1) * θ + ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_add_nat_mul_pi, Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul]

theorem DoiKernel.eval_add_two_pi (K : DoiKernel) (θ : ℝ) :
    K.eval (θ + 2 * Real.pi) = K.eval θ := by
  rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, K.eval_add_pi, K.eval_add_pi]

theorem DoiKernel.eval_two_pi_sub (K : DoiKernel) (θ : ℝ) :
    K.eval (2 * Real.pi - θ) = K.eval θ := by
  rw [show 2 * Real.pi - θ = (-θ) + 2 * Real.pi by ring, K.eval_add_two_pi, K.eval_neg]

private lemma DoiKernel.eval_add_int_mul_two_pi (K : DoiKernel) (θ : ℝ) (m : ℤ) :
    K.eval (θ + (m : ℝ) * (2 * Real.pi)) = K.eval θ := by
  dsimp only [DoiKernel.eval]; refine tsum_congr fun n ↦ ?_
  rw [show 2 * ((n : ℝ) + 1) * (θ + (m : ℝ) * (2 * Real.pi)) =
      2 * ((n : ℝ) + 1) * θ + (((2 * ((n : ℤ) + 1) * m : ℤ) : ℝ)) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi]

theorem DoiKernel.abs_eval_le_supNorm (K : DoiKernel) (θ : ℝ) : |K.eval θ| ≤ K.supNorm := by
  obtain ⟨t, m, ht_mem, hsplit⟩ := exists_Icc_two_pi_shift θ
  have hbdd : BddAbove (Set.range fun s : Icc 0 (2 * Real.pi) ↦ |K.eval s.1|) :=
    (isCompact_Icc.image_of_continuousOn K.continuous_eval.abs.continuousOn).bddAbove.mono
      (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩)
  rw [hsplit, K.eval_add_int_mul_two_pi]
  exact le_csSup hbdd ⟨⟨t, ht_mem⟩, rfl⟩

theorem DoiKernel.supNorm_pos (K : DoiKernel) : 0 < K.supNorm := by
  have heval0 : K.eval 0 = ∑' n : ℕ, K.coeff n := by dsimp only [DoiKernel.eval]; simp
  have hlt0 : K.eval 0 < 0 := by
    rw [heval0]
    have hpos := K.summable_coeff.neg.tsum_pos
      (fun n ↦ neg_nonneg.mpr (K.coeff_neg n).le) 0 (neg_pos.mpr (K.coeff_neg 0))
    rw [tsum_neg] at hpos; linarith
  exact lt_of_lt_of_le (abs_pos.mpr hlt0.ne) (K.abs_eval_le_supNorm 0)

theorem DoiKernel.integral_eval_mul_cos_two_succ (K : DoiKernel) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), K.eval θ * Real.cos (2 * ((n : ℝ) + 1) * θ) =
      Real.pi * K.coeff n :=
  integral_cos_series_mul_cos_two_succ K.coeff_neg K.summable_coeff n

theorem DoiKernel.integral_eval_mul_doiBasisFn (K : DoiKernel) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), K.eval θ * doiBasisFn n θ =
      Real.sqrt Real.pi * K.coeff n := by
  have heq : (fun θ : ℝ ↦ K.eval θ * doiBasisFn n θ) =
      fun θ : ℝ ↦ (1 / Real.sqrt Real.pi) * (K.eval θ * Real.cos (2 * ((n : ℝ) + 1) * θ)) := by
    ext θ; rw [doiBasisFn_apply]; ring
  rw [heq, intervalIntegral.integral_const_mul, K.integral_eval_mul_cos_two_succ]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    1 / Real.sqrt Real.pi * (Real.pi * K.coeff n)
        = 1 / Real.sqrt Real.pi * ((Real.sqrt Real.pi * Real.sqrt Real.pi) * K.coeff n) := by
          rw [Real.mul_self_sqrt hpi.le]
    _ = Real.sqrt Real.pi * K.coeff n := by field_simp [hpi.ne']

/-! #### Onsager's Interaction Kernel $\hat{K}(\theta) = |\sin\theta| - 2/\pi$ -/

/-- Fourier cosine coefficients of Onsager's interaction kernel. -/
noncomputable def onsagerCoeff (n : ℕ) : ℝ :=
  -4 / (Real.pi * (4 * (((n : ℝ) + 1) ^ 2) - 1))

theorem onsagerCoeff_neg (n : ℕ) : onsagerCoeff n < 0 := by
  dsimp only [onsagerCoeff]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos Real.pi_pos (by nlinarith))

theorem onsagerCoeff_strictMono : StrictMono onsagerCoeff := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [onsagerCoeff]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq2 : 4 * (((n : ℝ) + 1) ^ 2) - 1 < 4 * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2) - 1 := by
    push_cast; nlinarith
  have hdiv : 4 / (Real.pi * (4 * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2) - 1)) <
      4 / (Real.pi * (4 * (((n : ℝ) + 1) ^ 2) - 1)) :=
    div_lt_div_of_pos_left (by norm_num)
      (mul_pos Real.pi_pos (by nlinarith)) (mul_lt_mul_of_pos_left hq2 Real.pi_pos)
  simpa only [neg_div] using neg_lt_neg hdiv

theorem summable_onsagerCoeff : Summable onsagerCoeff := by
  have hnat : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
    have h0 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
    simpa [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr h0
  refine Summable.of_norm_bounded (hnat.mul_left (4 / Real.pi)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_neg (onsagerCoeff_neg n)]
  dsimp only [onsagerCoeff]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden : Real.pi * (((n : ℝ) + 1) ^ 2) ≤ Real.pi * (4 * (((n : ℝ) + 1) ^ 2) - 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le
  calc
    -(-4 / (Real.pi * (4 * (((n : ℝ) + 1) ^ 2) - 1)))
        = 4 / (Real.pi * (4 * (((n : ℝ) + 1) ^ 2) - 1)) := by ring
    _ ≤ 4 / (Real.pi * (((n : ℝ) + 1) ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = (4 / Real.pi) * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [div_eq_mul_inv, mul_inv]; ring

private lemma integral_sin_odd_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) =
      2 / ((2 * (m : ℝ) + 1)) := by
  have hk0 : (((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ -Real.cos (((2 * m + 1 : ℕ) : ℝ) * t) / (((2 * m + 1 : ℕ) : ℝ)))
        (Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ)) θ := fun θ _ ↦ by
    have h1 := ((Real.hasDerivAt_cos (((2 * m + 1 : ℕ) : ℝ) * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (((2 * m + 1 : ℕ) : ℝ)))).neg.div_const
        (((2 * m + 1 : ℕ) : ℝ))
    refine h1.congr_deriv ?_
    push_cast at hk0 ⊢; field_simp [hk0]
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _),
    Real.cos_nat_mul_pi, Odd.neg_one_pow ⟨m, rfl⟩, mul_zero, Real.cos_zero]
  push_cast; field_simp [hk0]; norm_num

private lemma integral_cos_two_succ_eq_zero (n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) + 1) * t) = 0 := by
  have heq : (fun t : ℝ ↦ Real.cos (2 * ((n : ℝ) + 1) * t)) =
      fun t : ℝ ↦ Real.cos (((2 * (n + 1) : ℕ) : ℝ) * t) := by ext t; push_cast; ring
  rw [heq]; exact integral_cos_nat_mul_two_pi (by positivity)

theorem onsagerSeries_eq_abs_sin_sub (θ : ℝ) :
    (∑' n : ℕ, onsagerCoeff n * Real.cos (2 * ((n : ℝ) + 1) * θ)) =
      |Real.sin θ| - 2 / Real.pi := by
  let s : ℝ → ℝ := fun t ↦ ∑' n : ℕ, onsagerCoeff n * Real.cos (2 * ((n : ℝ) + 1) * t)
  let g : ℝ → ℝ := fun t ↦ |Real.sin t| - 2 / Real.pi
  have hs_cont : Continuous s := continuous_tsum (fun n ↦ by fun_prop) summable_onsagerCoeff.neg
    fun n t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_neg (onsagerCoeff_neg n)]
      exact mul_le_of_le_one_right (neg_nonneg.mpr (onsagerCoeff_neg n).le) (Real.abs_cos_le_one _)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hs_mem := continuous_memLp_Ioo2pi hs_cont
  have hg_mem := continuous_memLp_Ioo2pi hg_cont
  have hs_pi : ∀ t : ℝ, s (t + Real.pi) = s t := fun t ↦ tsum_congr fun n ↦ by
    rw [show 2 * ((n : ℝ) + 1) * (t + Real.pi) =
        2 * ((n : ℝ) + 1) * t + ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_add_nat_mul_pi, Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul]
  have hs_ref : ∀ t : ℝ, s (2 * Real.pi - t) = s t := fun t ↦ tsum_congr fun n ↦ by
    rw [show 2 * ((n : ℝ) + 1) * (2 * Real.pi - t) =
        (-(2 * ((n : ℝ) + 1) * t)) + ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_add_nat_mul_pi, Real.cos_neg, Even.neg_one_pow ⟨2 * (n + 1), by ring⟩, one_mul]
  have hs_mean : ∫ t in (0 : ℝ)..(2 * Real.pi), s t = 0 := by
    rw [show (∫ t in (0 : ℝ)..(2 * Real.pi), s t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∑' n : ℕ, onsagerCoeff n * Real.cos (2 * ((n : ℝ) + 1) * t)
        from rfl,
      intervalIntegral_tsum_two_pi (fun n ↦ by fun_prop)
        (fun n t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_neg (onsagerCoeff_neg n)]
          exact mul_le_of_le_one_right (neg_nonneg.mpr (onsagerCoeff_neg n).le)
            (Real.abs_cos_le_one _))
        summable_onsagerCoeff.neg]
    simp_rw [intervalIntegral.integral_const_mul, integral_cos_two_succ_eq_zero, mul_zero]
    exact tsum_zero
  have hg_pi : ∀ t : ℝ, g (t + Real.pi) = g t := fun t ↦ by dsimp [g]; rw [Real.sin_add_pi, abs_neg]
  have hg_ref : ∀ t : ℝ, g (2 * Real.pi - t) = g t := fun t ↦ by
    dsimp [g]; rw [show 2 * Real.pi - t = (-t) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_neg, abs_neg]
  have hg_mean : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 := by
    have hfirst : ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| = 2 := by
      have hcongr : ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| =
          ∫ t in (0 : ℝ)..Real.pi, Real.sin t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le Real.pi_pos.le] at ht
          exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)
      rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
    have hsecond : ∫ t in Real.pi..(2 * Real.pi), |Real.sin t| = 2 := by
      have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
        (fun t : ℝ ↦ |Real.sin t|) Real.pi
      rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
      rw [← hcomp]; simp_rw [Real.sin_add_pi, abs_neg]; exact hfirst
    dsimp only [g]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        ← intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        hfirst, hsecond, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring
  let us : DoiX := ⟨hs_mem.toLp s, memLp_toLp_mem_doiX hs_mem hs_pi hs_ref hs_mean⟩
  let ug : DoiX := ⟨hg_mem.toLp g, memLp_toLp_mem_doiX hg_mem hg_pi hg_ref hg_mean⟩
  have hdiff_zero : us - ug = 0 := by
    refine eq_zero_of_forall_mem_orthogonal_span doiBasisX dense_span_doiBasisX fun n ↦ ?_
    rw [inner_sub_right, sub_eq_zero]
    have hinner_s : ⟪doiBasisX n, us⟫_ℝ = Real.sqrt Real.pi * onsagerCoeff n := by
      change ⟪(doiBasisX n : L2TwoPi), us.1⟫_ℝ = _
      rw [L2.inner_def]
      have hae : (fun t : ℝ ↦ inner ℝ ((doiBasisX n : L2TwoPi) t) (us.1 t)) =ᵐ[
          volume.restrict (Ioo 0 (2 * Real.pi))]
          fun t : ℝ ↦ (1 / Real.sqrt Real.pi) * (s t * Real.cos (2 * ((n : ℝ) + 1) * t)) := by
        filter_upwards [hs_mem.coeFn_toLp, coeFn_doiBasisX n] with t hs1 hn1
        rw [hs1, hn1, RCLike.inner_apply, conj_trivial, doiBasisFn_apply]; ring
      rw [integral_congr_ae hae, MeasureTheory.integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_cos_series_mul_cos_two_succ onsagerCoeff_neg summable_onsagerCoeff n]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hsqrt : (1 / Real.sqrt Real.pi) * Real.pi = Real.sqrt Real.pi := by
        rw [one_div, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr hpi), Real.mul_self_sqrt hpi.le]
      rw [← mul_assoc, hsqrt]
    have hinner_g : ⟪doiBasisX n, ug⟫_ℝ = Real.sqrt Real.pi * onsagerCoeff n := by
      change ⟪(doiBasisX n : L2TwoPi), ug.1⟫_ℝ = _
      rw [L2.inner_def]
      have hae : (fun t : ℝ ↦ inner ℝ ((doiBasisX n : L2TwoPi) t) (ug.1 t)) =ᵐ[
          volume.restrict (Ioo 0 (2 * Real.pi))]
          fun t : ℝ ↦ (1 / Real.sqrt Real.pi) *
            (Real.cos (2 * ((n : ℝ) + 1) * t) * (|Real.sin t| - 2 / Real.pi)) := by
        filter_upwards [hg_mem.coeFn_toLp, coeFn_doiBasisX n] with t hg1 hn1
        rw [hg1, hn1, RCLike.inner_apply, conj_trivial, doiBasisFn_apply]; ring
      rw [integral_congr_ae hae, MeasureTheory.integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hdrop :
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.cos (2 * ((n : ℝ) + 1) * t) * (|Real.sin t| - 2 / Real.pi)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) + 1) * t) * |Real.sin t| := by
        simp_rw [mul_sub]
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_mul_const, integral_cos_two_succ_eq_zero,
            zero_mul, sub_zero]
      have hhalf1 : (∫ t in (0 : ℝ)..Real.pi,
          Real.cos (2 * ((n : ℝ) + 1) * t) * |Real.sin t|) =
          ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * ((n : ℝ) + 1) * t) * Real.sin t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le Real.pi_pos.le] at ht
          rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)]
      have hhalf2 : (∫ t in Real.pi..(2 * Real.pi),
          Real.cos (2 * ((n : ℝ) + 1) * t) * |Real.sin t|) =
          ∫ t in (0 : ℝ)..Real.pi, Real.cos (2 * ((n : ℝ) + 1) * t) * Real.sin t := by
        have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
          (fun t : ℝ ↦ Real.cos (2 * ((n : ℝ) + 1) * t) * |Real.sin t|) Real.pi
        rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
        rw [← hcomp, intervalIntegral.integral_congr fun t _ ↦ by
          rw [Real.sin_add_pi, abs_neg,
            show 2 * ((n : ℝ) + 1) * (t + Real.pi) =
              2 * ((n : ℝ) + 1) * t + ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
            Real.cos_add_nat_mul_pi, Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul], hhalf1]
      have hprod_sin : ∀ t : ℝ, Real.cos (2 * ((n : ℝ) + 1) * t) * Real.sin t =
          (1 / 2 : ℝ) * (Real.sin (((2 * (n + 1) + 1 : ℕ) : ℝ) * t) -
            Real.sin (((2 * n + 1 : ℕ) : ℝ) * t)) := fun t ↦ by
        have h1 := Real.sin_add (2 * ((n : ℝ) + 1) * t) t
        have h2 := Real.sin_sub (2 * ((n : ℝ) + 1) * t) t
        rw [show 2 * ((n : ℝ) + 1) * t + t = ((2 * (n + 1) + 1 : ℕ) : ℝ) * t by push_cast; ring]
          at h1
        rw [show 2 * ((n : ℝ) + 1) * t - t = ((2 * n + 1 : ℕ) : ℝ) * t by push_cast; ring] at h2
        linarith
      rw [hdrop, ← intervalIntegral.integral_add_adjacent_intervals
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          hhalf1, hhalf2, ← two_mul]
      simp_rw [hprod_sin]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        integral_sin_odd_pi (n + 1), integral_sin_odd_pi n]
      push_cast; dsimp only [onsagerCoeff]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hn1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
      have hn3 : (4 * (((n : ℝ) + 1) ^ 2) - 1) ≠ 0 := by
        have hnn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hsqrt : (1 / Real.sqrt Real.pi) * Real.pi = Real.sqrt Real.pi := by
        rw [one_div, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr hpi), Real.mul_self_sqrt hpi.le]
      calc
        1 / Real.sqrt Real.pi *
            (2 * (1 / 2 * (2 / (2 * ((n : ℝ) + 1) + 1) - 2 / (2 * (n : ℝ) + 1))))
            = (1 / Real.sqrt Real.pi) * (-4 / (4 * (((n : ℝ) + 1) ^ 2) - 1)) := by
              congr 1; ring_nf at hn3 ⊢; field_simp [hn1, hn2, hn3]; ring
        _ = Real.sqrt Real.pi * (-4 / (Real.pi * (4 * (((n : ℝ) + 1) ^ 2) - 1))) := by
              rw [← hsqrt]; field_simp [hpi.ne', hn3]; congr 1; exact Real.sq_sqrt hpi.le
    rw [hinner_s, hinner_g]
  have hval_ae : s =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] g :=
    hs_mem.coeFn_toLp.symm.trans
      ((Lp.ext_iff.mp (congrArg Subtype.val (sub_eq_zero.mp hdiff_zero))).trans hg_mem.coeFn_toLp)
  have heq_Icc : EqOn s g (Icc 0 (2 * Real.pi)) := by
    rw [← closure_Ioo Real.two_pi_pos.ne]
    exact (Measure.eqOn_Ioo_of_ae_eq volume hval_ae hs_cont.continuousOn
      hg_cont.continuousOn).closure hs_cont hg_cont
  obtain ⟨t, m, ht_mem, hsplit⟩ := exists_Icc_two_pi_shift θ
  have hs_shift : s θ = s t := by
    rw [hsplit]; dsimp only [s]; refine tsum_congr fun n ↦ ?_
    rw [show 2 * ((n : ℝ) + 1) * (t + (m : ℝ) * (2 * Real.pi)) =
        2 * ((n : ℝ) + 1) * t + (((2 * ((n : ℤ) + 1) * m : ℤ) : ℝ)) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hg_shift : g θ = g t := by
    rw [hsplit]; dsimp only [g]
    rw [show t + (m : ℝ) * (2 * Real.pi) = t + ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_int_mul_pi, (Even.neg_one_zpow ⟨m, by ring⟩ : (-1 : ℝ) ^ (2 * m) = 1), one_mul]
  change s θ = g θ
  rw [hs_shift, hg_shift]; exact heq_Icc ht_mem

/-- Onsager's interaction kernel $\hat{K}(\theta) = |\sin\theta| - 2/\pi$. -/
noncomputable def onsagerKernel : DoiKernel where
  coeff := onsagerCoeff
  coeff_neg := onsagerCoeff_neg
  coeff_strictMono := onsagerCoeff_strictMono
  summable_coeff := summable_onsagerCoeff
  derivBound := 1
  derivBound_nonneg := zero_le_one
  lipschitz_eval := by
    have heq : (fun θ : ℝ ↦ ∑' n : ℕ, onsagerCoeff n * Real.cos (2 * ((n : ℝ) + 1) * θ)) =
        fun θ : ℝ ↦ |Real.sin θ| - 2 / Real.pi := funext onsagerSeries_eq_abs_sin_sub
    rw [heq, Real.toNNReal_one]
    refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show (|Real.sin θ₁| - 2 / Real.pi) - (|Real.sin θ₂| - 2 / Real.pi) =
        |Real.sin θ₁| - |Real.sin θ₂| by ring]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sin_sub_sin_le θ₁ θ₂)

theorem onsagerKernel_eval_eq (θ : ℝ) :
    onsagerKernel.eval θ = |Real.sin θ| - 2 / Real.pi :=
  onsagerSeries_eq_abs_sin_sub θ

/-! ### Part 2: Lipschitz-to-`DoiY` Lifting and the 2D Doi–Onsager Integral Operator -/

/-- Sobolev $W^{1,2}$ lifting of a symmetric zero-mean Lipschitz function on `[0, 2π]` into
`DoiY`. -/
theorem exists_doiY_of_lipschitz {f : ℝ → ℝ} {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_pi : ∀ θ : ℝ, f (θ + Real.pi) = f θ)
    (hf_ref : ∀ θ : ℝ, f (2 * Real.pi - θ) = f θ)
    (hf_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0) :
    ∃ v : DoiY,
      (∀ t : Icc 0 (2 * Real.pi), doiRep v t = f t.1) ∧
      (TauCeti.W1p.value v.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] f ∧
      ‖TauCeti.W1p.gradient v.1‖ ≤ L * Real.sqrt (2 * Real.pi) := by
  let C : ℝ := L * Real.sqrt (2 * Real.pi)
  have hC_nonneg : 0 ≤ C := by positivity
  have hdiff_bound : ∀ K ⊆ (I2pi : Set ℝ), IsCompact K → ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      eLpNorm (fun x : ℝ ↦ t⁻¹ * (f (x + t • (1 : ℝ)) - f x)) 2 (volume.restrict K) ≤
        ENNReal.ofReal C := fun K hK _ ↦ by
    refine Eventually.frequently
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    by_cases hK0 : volume K = 0
    · simp [Measure.restrict_eq_zero.mpr hK0]
    · have hpt : ∀ x : ℝ, ‖t⁻¹ * (f (x + t • (1 : ℝ)) - f x)‖ ≤ L := fun x ↦ by
        rw [smul_eq_mul, mul_one, Real.norm_eq_abs, abs_mul, abs_inv]
        have hlip := hf_lip.dist_le_mul (x + t) x
        rw [Real.coe_toNNReal L hL_nonneg, Real.dist_eq, Real.dist_eq,
          show x + t - x = t by ring] at hlip
        rw [inv_mul_le_iff₀ (abs_pos.mpr ht)]; linarith
      have heLp_le := eLpNorm_mono_ae (μ := volume.restrict K) (p := 2)
        (f := fun x : ℝ ↦ t⁻¹ * (f (x + t • (1 : ℝ)) - f x))
        (g := fun _ : ℝ ↦ L)
        ((continuous_const.mul
          ((hf_lip.continuous.comp (continuous_id.add continuous_const)).sub
            hf_lip.continuous)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL_nonneg]; exact hpt x)
      have hconst_eLp : eLpNorm (fun _ : ℝ ↦ L) 2 (volume.restrict K) =
          ENNReal.ofReal L * (volume.restrict K Set.univ) ^ ((1 : ℝ) / 2) := by
        rw [eLpNorm_const L (by norm_num : (2 : ℝ≥0∞) ≠ 0)
              (by simp [Measure.restrict_eq_zero, hK0]),
          ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hL_nonneg]
      have hvol : (volume.restrict K) Set.univ ≤ ENNReal.ofReal (2 * Real.pi) := by
        rw [Measure.restrict_apply_univ]; exact (measure_mono hK).trans (by simp [Real.volume_Ioo])
      have hrpow : (volume.restrict K Set.univ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (Real.sqrt (2 * Real.pi)) :=
        (ENNReal.rpow_le_rpow hvol (by norm_num)).trans_eq
          (by rw [ENNReal.ofReal_rpow_of_pos Real.two_pi_pos, ← Real.sqrt_eq_rpow])
      exact heLp_le.trans (hconst_eLp.trans_le
        ((mul_le_mul_of_nonneg_left hrpow zero_le).trans_eq
          (ENNReal.ofReal_mul hL_nonneg).symm))
  obtain ⟨g, hg_norm, hg_weak⟩ :=
    TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      (hf_lip.continuous.locallyIntegrable.locallyIntegrableOn _) (1 : ℝ) hC_nonneg hdiff_bound
  have hf_mem : MemLp f 2 (volume.restrict (I2pi : Set ℝ)) :=
    continuous_memLp_Ioo2pi hf_lip.continuous
  let D : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g x)
  have hD_mem : MemLp D 2 (volume.restrict (I2pi : Set ℝ)) :=
    (Lp.memLp g).of_le
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g))
      (ae_of_all _ fun x ↦ by
        dsimp only [D]
        exact ((ContinuousLinearMap.id ℝ ℝ).norm_smulRight_apply (g x)).trans_le
          (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le))
  have hweak_fderiv : TauCeti.HasWeakFDerivOn volume I2pi f D := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    rw [show v = v • (1 : ℝ) by simp]
    refine (hg_weak.smul_direction v).congr_ae_deriv (ae_of_all _ fun x ↦ ?_)
    simp [D, smul_eq_mul]
  obtain ⟨w, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf_mem hD_mem hweak_fderiv
  have hw_val' : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] f :=
    hw_val
  have hw_grad_eq : TauCeti.W1p.gradient w = g := by
    apply Lp.ext; filter_upwards [hw_grad] with x hx
    rw [hx]; apply (InnerProductSpace.toDual ℝ ℝ).injective; ext
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply]
    simp [D, RCLike.inner_apply]
  let wRep : C(Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun t : Icc 0 (2 * Real.pi) ↦ f t.1, hf_lip.continuous.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos w = wRep := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.two_pi_pos w wRep).2
    filter_upwards [hw_val', ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rwa [projIcc_of_mem Real.two_pi_pos.le (Ioo_subset_Icc_self hmem)]
  have hw_mem_doiY : w ∈ DoiY := by
    rw [mem_doiY_iff]
    refine ⟨?_, ?_⟩
    · rw [show TauCeti.W1p.value w = hf_mem.toLp f from
        Lp.ext (hw_val'.trans hf_mem.coeFn_toLp.symm)]
      exact memLp_toLp_mem_doiX hf_mem hf_pi hf_ref hf_mean
    · rw [TauCeti.W1p.intervalTraceL_apply, hrep]
      refine Prod.ext rfl ?_
      change f (2 * Real.pi) = f 0
      simpa using hf_ref 0
  refine ⟨⟨w, hw_mem_doiY⟩, fun t ↦ ?_, hw_val', ?_⟩
  · change TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos w t = f t.1; rw [hrep]; rfl
  · change ‖TauCeti.W1p.gradient w‖ ≤ C; rw [hw_grad_eq]; exact hg_norm

/-- Partition function $Z(u) = \int_0^{2\pi} e^{-u(\theta)}\,d\theta$. -/
noncomputable def doiDenom (u : L2TwoPi) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-u θ)

theorem doiDenom_apply (u : L2TwoPi) :
    doiDenom u = ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-u θ) := by
  dsimp only [doiDenom]

/-- Pointwise evaluation of the 2D Doi–Onsager integral operator
$\Gamma[u](\theta) = Z(u)^{-1} \int_0^{2\pi} \hat{K}(\theta - \theta') e^{-u(\theta')}\,d\theta'$.
-/
@[expose]
noncomputable def doiRawEval (K : DoiKernel) (u : L2TwoPi) (θ : ℝ) : ℝ :=
  (doiDenom u)⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * Real.exp (-u θ')

theorem doiRawEval_apply (K : DoiKernel) (u : L2TwoPi) (θ : ℝ) :
    doiRawEval K u θ =
      (doiDenom u)⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * Real.exp (-u θ') := rfl

theorem coe_doiEmbed_ae_doiRep (u : DoiY) :
    (doiEmbed u : L2TwoPi) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
      fun θ : ℝ ↦ doiRep u (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ) := by
  rw [coe_doiEmbed_apply]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.two_pi_pos u.1

theorem integrable_exp_neg_of_doiY (u : DoiY) :
    Integrable (fun θ : ℝ ↦ Real.exp (-(doiEmbed u : L2TwoPi) θ))
      (volume.restrict (Ioo 0 (2 * Real.pi))) := by
  refine Integrable.mono' (integrable_const (Real.exp ‖doiRep u‖))
    (Real.measurable_exp.comp_aemeasurable
      (Lp.aestronglyMeasurable (doiEmbed u : L2TwoPi)).neg.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [coe_doiEmbed_ae_doiRep u] with θ hθ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, hθ]
  have hle := ContinuousMap.norm_coe_le_norm (doiRep u)
    (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ)
  rw [Real.norm_eq_abs] at hle; linarith [(abs_le.mp hle).1]

theorem doiDenom_pos {u : L2TwoPi}
    (hint : Integrable (fun θ : ℝ ↦ Real.exp (-u θ)) (volume.restrict (Ioo 0 (2 * Real.pi)))) :
    0 < doiDenom u := by
  dsimp only [doiDenom]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint,
    show Function.support (fun θ : ℝ ↦ Real.exp (-u θ)) = Set.univ from
      Set.ext fun θ ↦ by simp [(Real.exp_pos _).ne'],
    Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith [Real.two_pi_pos])

theorem intervalIntegrable_kernel_mul_exp (K : DoiKernel) {u : L2TwoPi}
    (hint : Integrable (fun θ : ℝ ↦ Real.exp (-u θ)) (volume.restrict (Ioo 0 (2 * Real.pi))))
    (θ : ℝ) :
    IntervalIntegrable (fun θ' : ℝ ↦ K.eval (θ - θ') * Real.exp (-u θ'))
      volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hint.bdd_mul (c := K.supNorm)
    (K.continuous_eval.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun θ' ↦ by rw [Real.norm_eq_abs]; exact K.abs_eval_le_supNorm _)

theorem abs_doiRawEval_le_supNorm (K : DoiKernel) {u : L2TwoPi}
    (hint : Integrable (fun θ : ℝ ↦ Real.exp (-u θ)) (volume.restrict (Ioo 0 (2 * Real.pi))))
    (θ : ℝ) :
    |doiRawEval K u θ| ≤ K.supNorm := by
  have hden_pos : 0 < doiDenom u := doiDenom_pos hint
  dsimp only [doiRawEval]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hden_pos), inv_mul_le_iff₀ hden_pos]
  calc
    |∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * Real.exp (-u θ')|
        ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi), ‖K.eval (θ - θ') * Real.exp (-u θ')‖ :=
          (Real.norm_eq_abs _).symm.trans_le
            (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
    _ ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.supNorm * Real.exp (-u θ') :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (intervalIntegrable_kernel_mul_exp K hint θ).norm
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
              ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hint.const_mul K.supNorm)))
            fun θ' _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right (K.abs_eval_le_supNorm _) (Real.exp_nonneg _)
    _ = K.supNorm * doiDenom u := by rw [intervalIntegral.integral_const_mul]; rfl
    _ = doiDenom u * K.supNorm := mul_comm _ _

theorem lipschitzWith_doiRawEval (K : DoiKernel) {u : L2TwoPi}
    (hint : Integrable (fun θ : ℝ ↦ Real.exp (-u θ)) (volume.restrict (Ioo 0 (2 * Real.pi)))) :
    LipschitzWith (Real.toNNReal K.derivBound) (doiRawEval K u) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro θ₁ θ₂
  have hden_pos : 0 < doiDenom u := doiDenom_pos hint
  rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq, Real.dist_eq]
  dsimp only [doiRawEval]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hden_pos),
    ← intervalIntegral.integral_sub (intervalIntegrable_kernel_mul_exp K hint θ₁)
      (intervalIntegrable_kernel_mul_exp K hint θ₂)]
  have hint_diff : IntervalIntegrable
      (fun θ' : ℝ ↦ (K.derivBound * |θ₁ - θ₂|) * Real.exp (-u θ')) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hint.const_mul _))
  calc
    (doiDenom u)⁻¹ * |∫ θ' in (0 : ℝ)..(2 * Real.pi),
        (K.eval (θ₁ - θ') * Real.exp (-u θ') - K.eval (θ₂ - θ') * Real.exp (-u θ'))|
        ≤ (doiDenom u)⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
            ‖K.eval (θ₁ - θ') * Real.exp (-u θ') - K.eval (θ₂ - θ') * Real.exp (-u θ')‖ := by
          gcongr; exact (Real.norm_eq_abs _).symm.trans_le
            (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
    _ ≤ (doiDenom u)⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (K.derivBound * |θ₁ - θ₂|) * Real.exp (-u θ') := by
          gcongr
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            ((intervalIntegrable_kernel_mul_exp K hint θ₁).sub
              (intervalIntegrable_kernel_mul_exp K hint θ₂)).norm hint_diff fun θ' _ ↦ ?_
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have hlip := K.lipschitz_eval.dist_le_mul (θ₁ - θ') (θ₂ - θ')
          rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq, Real.dist_eq,
            show θ₁ - θ' - (θ₂ - θ') = θ₁ - θ₂ by ring] at hlip
          exact hlip
    _ = K.derivBound * |θ₁ - θ₂| := by
          rw [intervalIntegral.integral_const_mul]
          change (doiDenom u)⁻¹ * ((K.derivBound * |θ₁ - θ₂|) * doiDenom u) = _
          field_simp [hden_pos.ne']

theorem doiRawEval_add_pi (K : DoiKernel) (u : L2TwoPi) (θ : ℝ) :
    doiRawEval K u (θ + Real.pi) = doiRawEval K u θ := by
  dsimp only [doiRawEval]; congr 1
  exact intervalIntegral.integral_congr fun θ' _ ↦ by
    rw [show θ + Real.pi - θ' = (θ - θ') + Real.pi by ring, K.eval_add_pi]

theorem doiRawEval_two_pi_sub (K : DoiKernel) (u : DoiX) (θ : ℝ) :
    doiRawEval K u.1 (2 * Real.pi - θ) = doiRawEval K u.1 θ := by
  dsimp only [doiRawEval]; congr 1
  have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
    (fun θ' : ℝ ↦ K.eval (2 * Real.pi - θ - θ') * Real.exp (-u.1 θ')) (2 * Real.pi)
  rw [sub_zero, sub_self] at hcomp
  rw [← hcomp, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [DoiX.ae_two_pi_sub u] with θ' hθ'
  rw [hθ', show 2 * Real.pi - θ - (2 * Real.pi - θ') = -(θ - θ') by ring, K.eval_neg]

theorem integral_doiRawEval_eq_zero (K : DoiKernel) {u : L2TwoPi}
    (hint : Integrable (fun θ : ℝ ↦ Real.exp (-u θ)) (volume.restrict (Ioo 0 (2 * Real.pi)))) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), doiRawEval K u θ = 0 := by
  dsimp only [doiRawEval]
  rw [intervalIntegral.integral_const_mul, mul_eq_zero]; right
  let μ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
  have hint_prod : Integrable
      (Function.uncurry fun θ θ' : ℝ ↦ K.eval (θ - θ') * Real.exp (-u θ')) (μ.prod μ) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ K.eval (p.1 - p.2) :=
      K.continuous_eval.comp (continuous_fst.sub continuous_snd)
    have hexp_meas := (Real.measurable_exp.comp_aemeasurable
      (Lp.aestronglyMeasurable u).neg.aemeasurable).aestronglyMeasurable
    refine Integrable.mono' ((hint.const_mul K.supNorm).comp_snd (μ := μ))
      (hcont.aestronglyMeasurable.mul
        (hexp_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (K.abs_eval_le_supNorm _) (Real.exp_nonneg _)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  rw [integral_integral_swap hint_prod]
  have hinner_zero : ∀ θ' : ℝ,
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), K.eval (θ - θ') * Real.exp (-u θ') = 0 := fun θ' ↦ by
    rw [MeasureTheory.integral_mul_const, mul_eq_zero]; left
    have hshift : ∫ x in (0 - θ')..(2 * Real.pi - θ'), K.eval x =
        ∫ x in (0 : ℝ)..(2 * Real.pi), K.eval x := by
      have h1 :=
        intervalIntegral.integral_comp_add_right (a := 0 - θ') (b := 0) K.eval (2 * Real.pi)
      have h1' : ∫ x in (0 - θ')..(0 : ℝ), K.eval x =
          ∫ x in (2 * Real.pi - θ')..(2 * Real.pi), K.eval x := by
        rw [show 0 - θ' + 2 * Real.pi = 2 * Real.pi - θ' by ring, zero_add] at h1
        rw [← h1]; exact intervalIntegral.integral_congr fun x _ ↦ (K.eval_add_two_pi x).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (K.continuous_eval.intervalIntegrable (0 - θ') 0)
            (K.continuous_eval.intervalIntegrable 0 (2 * Real.pi - θ')),
          h1', add_comm,
          intervalIntegral.integral_add_adjacent_intervals
            (K.continuous_eval.intervalIntegrable 0 (2 * Real.pi - θ'))
            (K.continuous_eval.intervalIntegrable (2 * Real.pi - θ') (2 * Real.pi))]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_sub_right (a := 0) (b := 2 * Real.pi) K.eval θ', hshift,
      show (∫ t in (0 : ℝ)..(2 * Real.pi), K.eval t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∑' n : ℕ, K.coeff n * Real.cos (2 * ((n : ℝ) + 1) * t)
        from rfl,
      intervalIntegral_tsum_two_pi (fun n ↦ by fun_prop)
        (fun n t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_neg (K.coeff_neg n)]
          exact mul_le_of_le_one_right (neg_nonneg.mpr (K.coeff_neg n).le)
            (Real.abs_cos_le_one _))
        K.summable_coeff.neg]
    simp_rw [intervalIntegral.integral_const_mul, integral_cos_two_succ_eq_zero, mul_zero]
    exact tsum_zero
  have houter :
      (fun θ' : ℝ ↦ ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), K.eval (θ - θ') * Real.exp (-u θ')) =
      fun _ : ℝ ↦ 0 := funext hinner_zero
  rw [houter]; exact integral_zero _ _

theorem exists_doiGammaY (K : DoiKernel) (u : DoiY) :
    ∃ v : DoiY,
      (∀ t : Icc 0 (2 * Real.pi), doiRep v t = doiRawEval K (doiEmbed u : L2TwoPi) t.1) ∧
      (TauCeti.W1p.value v.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        doiRawEval K (doiEmbed u : L2TwoPi) ∧
      ‖TauCeti.W1p.gradient v.1‖ ≤ K.derivBound * Real.sqrt (2 * Real.pi) :=
  exists_doiY_of_lipschitz K.derivBound_nonneg
    (lipschitzWith_doiRawEval K (integrable_exp_neg_of_doiY u))
    (doiRawEval_add_pi K (doiEmbed u : L2TwoPi))
    (doiRawEval_two_pi_sub K (doiEmbed u))
    (integral_doiRawEval_eq_zero K (integrable_exp_neg_of_doiY u))

/-- The 2D Doi–Onsager integral operator $\Gamma : Y \to Y$ (`main.tex:392–394`). -/
noncomputable def doiGammaY (K : DoiKernel) (u : DoiY) : DoiY :=
  (exists_doiGammaY K u).choose

theorem doiRep_doiGammaY (K : DoiKernel) (u : DoiY) (t : Set.Icc 0 (2 * Real.pi)) :
    doiRep (doiGammaY K u) t = doiRawEval K (doiEmbed u : L2TwoPi) t.1 :=
  (exists_doiGammaY K u).choose_spec.1 t

theorem value_doiGammaY_ae (K : DoiKernel) (u : DoiY) :
    (TauCeti.W1p.value (doiGammaY K u).1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))]
      doiRawEval K (doiEmbed u : L2TwoPi) :=
  (exists_doiGammaY K u).choose_spec.2.1

theorem norm_doiRep_doiGammaY_le (K : DoiKernel) (u : DoiY) :
    ‖doiRep (doiGammaY K u)‖ ≤ K.supNorm := by
  apply (ContinuousMap.norm_le _ K.supNorm_pos.le).2
  intro t; rw [doiRep_doiGammaY, Real.norm_eq_abs]
  exact abs_doiRawEval_le_supNorm K (integrable_exp_neg_of_doiY u) t.1

theorem norm_value_le_of_ae_bound {w : W12TwoPi} {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] f)
    (hbound : ∀ θ : ℝ, |f θ| ≤ B) :
    ‖TauCeti.W1p.value w‖ ≤ B * Real.sqrt (2 * Real.pi) := by
  rw [Lp.norm_def]
  change (eLpNorm (TauCeti.W1p.value w : ℝ → ℝ) 2
    (volume.restrict (Ioo 0 (2 * Real.pi)))).toReal ≤ _
  rw [eLpNorm_congr_ae hae]
  have heLp := eLpNorm_le_of_ae_bound (μ := volume.restrict (Ioo 0 (2 * Real.pi)))
    (p := 2) (C := B) hf_meas (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hbound θ)
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat] at heLp
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) heLp
  have hhalf : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    hhalf, ← Real.sqrt_eq_rpow] at htoReal
  simpa [mul_comm] using htoReal

theorem norm_doiGammaY_le (K : DoiKernel) (u : DoiY) :
    ‖doiGammaY K u‖ ≤ (K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi) := by
  have hval := norm_value_le_of_ae_bound K.supNorm_pos.le
    ((lipschitzWith_doiRawEval K (integrable_exp_neg_of_doiY u)).continuous.aestronglyMeasurable)
    (value_doiGammaY_ae K u) (abs_doiRawEval_le_supNorm K (integrable_exp_neg_of_doiY u))
  have hgrad : ‖TauCeti.W1p.gradient (doiGammaY K u).1‖ ≤ K.derivBound * Real.sqrt (2 * Real.pi) :=
    (exists_doiGammaY K u).choose_spec.2.2
  exact (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans
    ((add_le_add hval hgrad).trans_eq (by ring))

end Papers.arxiv_1801_03450
