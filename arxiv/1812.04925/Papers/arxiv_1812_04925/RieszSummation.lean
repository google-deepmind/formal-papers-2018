module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Abel Summation Identities and $L^1$ Integrability of Riesz Sums

Formalization of the Abel summation identities and Lemma 3.7 (`main.tex:378–401`)
of Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v1`):

* **Abel summation for $A^0(t)$ (Eq. (12))**: `rieszSum_zero_eq_abel_integral`.
* **Fractional Abel identity for $A^k(x)$ (Eq. (14))**: `rieszSum_eq_integral_rieszSum_zero`.
* **Exponential growth bound (Eq. (13))**: `norm_rieszSum_le_of_convergesAt` and
  half-plane convergence `convergesOnRightHalfPlane_of_convergesAt`.
* **$L^1(\mathbb{R})$ integrability (Lemma 3.7)**: `integrable_exp_neg_mul_rieszSum`.

## Main declarations

- `rieszSum_zero_eq_abel_integral`, `rieszSum_eq_integral_rieszSum_zero`
- `norm_rieszSum_zero_le_of_bdd_partialSum`, `norm_rieszSum_le_of_convergesAt`
- `convergesOnRightHalfPlane_of_convergesAt`, `abscissaConv_le_of_convergesAt`
- `aestronglyMeasurable_rieszSum`, `integrable_exp_neg_mul_rieszSum`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Section 3 (Lemma 3.7, Eqs. (12)–(14), lines 378–401).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

/-! ### Calculus, Abel shift, and measure helpers -/

lemma hasDerivAt_real_exp_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)

lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c)
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hd

lemma integral_real_exp_mul_sub {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ Real.exp (c * u) / c) (Real.exp (c * t)) t :=
    fun t _ ↦ by convert (hasDerivAt_real_exp_mul c t).div_const c using 1; field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]

lemma integral_cexp_mul_ofReal_sub {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Complex.exp (c * (t : ℂ))) =
      (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t :=
    fun t _ ↦ by convert (hasDerivAt_cexp_mul_ofReal c t).div_const c using 1; field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]

lemma norm_cexp_neg_mul_sub_le {z : ℂ} (hz : 0 < z.re) {u v : ℝ} (huv : u ≤ v) :
    ‖Complex.exp (-(u : ℂ) * z) - Complex.exp (-(v : ℂ) * z)‖ ≤
      (‖z‖ / z.re) * (Real.exp (-u * z.re) - Real.exp (-v * z.re)) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hdiff : Complex.exp (-(u : ℂ) * z) - Complex.exp (-(v : ℂ) * z) =
      z * ∫ t in u..v, Complex.exp (-(t : ℂ) * z) := by
    simp_rw [show ∀ t : ℝ, Complex.exp (-(t : ℂ) * z) = Complex.exp (-z * (t : ℂ)) by
      intro t; congr 1; ring]
    rw [integral_cexp_mul_ofReal_sub (neg_ne_zero.mpr hz_ne) u v]
    field_simp [hz_ne]; ring
  rw [hdiff, norm_mul]
  have h1 : ‖∫ t in u..v, Complex.exp (-(t : ℂ) * z)‖ ≤ ∫ t in u..v, Real.exp (-z.re * t) := by
    refine intervalIntegral.norm_integral_le_of_norm_le huv ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards with t _; rw [Complex.norm_exp]; simp [mul_comm]
  rw [integral_real_exp_mul_sub (neg_ne_zero.mpr hz.ne') u v] at h1
  calc ‖z‖ * ‖∫ t in u..v, Complex.exp (-(t : ℂ) * z)‖
      ≤ ‖z‖ * ((Real.exp (-z.re * v) - Real.exp (-z.re * u)) / -z.re) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
    _ = (‖z‖ / z.re) * (Real.exp (-u * z.re) - Real.exp (-v * z.re)) := by
        field_simp [hz.ne']; ring

lemma partialSum_abel_shift (lam : ℕ → ℝ) (a : ℕ → ℂ) (s₀ z : ℂ) (N : ℕ) :
    partialSum lam a N (s₀ + z) =
      partialSum lam a N s₀ * Complex.exp (-(lam N : ℂ) * z) +
        ∑ n ∈ Finset.range N, partialSum lam a n s₀ *
          (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z)) := by
  induction N with
  | zero =>
    simp only [partialSum_def, zero_add, Finset.sum_range_one, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  | succ N ih =>
    rw [partialSum_def, Finset.sum_range_succ, ← partialSum_def, ← dirichletTerm_def, ih,
      Finset.sum_range_succ]
    have hdiff : partialSum lam a (N + 1) s₀ - partialSum lam a N s₀ =
        dirichletTerm lam a (N + 1) s₀ := by
      simp [partialSum_def, dirichletTerm_def, Finset.sum_range_succ]
    have hterm : dirichletTerm lam a (N + 1) (s₀ + z) =
        (partialSum lam a (N + 1) s₀ - partialSum lam a N s₀) *
          Complex.exp (-(lam (N + 1) : ℂ) * z) := by
      rw [hdiff, dirichletTerm_def, dirichletTerm_def, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [hterm]; ring

lemma partialSum_sub_partialSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (M K : ℕ) :
    partialSum lam a (M + 1 + K) s - partialSum lam a M s =
      ∑ j ∈ Finset.range (K + 1), dirichletTerm lam a (j + M + 1) s := by
  have h1 : M + 1 + K + 1 = (M + 1) + (K + 1) := by omega
  rw [partialSum_def, partialSum_def, h1, Finset.sum_range_add, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dirichletTerm_def, show M + 1 + j = j + M + 1 by omega]

lemma partialSum_bdd_of_convergesAt {lam : ℕ → ℝ} {a : ℕ → ℂ} {s₀ : ℂ}
    (hconv : ConvergesAt lam a s₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖partialSum lam a N s₀‖ ≤ C := by
  obtain ⟨L, hL⟩ := hconv
  obtain ⟨C₀, hC₀⟩ := Tendsto.isBoundedUnder_le hL.norm
  rw [eventually_map, eventually_atTop] at hC₀
  obtain ⟨N₀, hN₀⟩ := hC₀
  refine ⟨max (max C₀ 0) (∑ n ∈ Finset.range (N₀ + 1), ‖dirichletTerm lam a n s₀‖),
    le_trans (le_max_right _ _) (le_max_left _ _), fun N ↦ ?_⟩
  rcases le_total N₀ N with hN | hN
  · exact (hN₀ N hN).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hN)) fun _ _ _ ↦ norm_nonneg _).trans
      (le_max_right _ _))

lemma integrableOn_exp_neg_mul_rpow_Ioi {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * t) * t ^ (r - 1)) (Ioi 0) volume := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (r - 1)) 0 hδ).mpr
    (by simpa using Real.GammaIntegral_convergent hr)
  refine (hcomp.const_mul (δ ^ (r - 1))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.mul_rpow hδ.le ht.out.le, neg_mul]
  field_simp [(Real.rpow_pos_of_pos hδ _).ne']

lemma integral_indicator_Ioi_of_le {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (f : ℝ → α) :
    (∫ t in (0 : ℝ)..b, (Set.Ioi a).indicator f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le (ha.trans hab.le), intervalIntegral.integral_of_le hab.le,
    setIntegral_indicator measurableSet_Ioi]
  congr 2; ext t
  exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ha.trans_lt h1, h2⟩, h1⟩⟩

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℂ} (hf : ∀ n ∈ s, IntervalIntegrable (f n) volume a b) :
    (∫ t in a..b, ∑ n ∈ s, f n t) = ∑ n ∈ s, ∫ t in a..b, f n t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    simp only [Finset.sum_insert hm]
    have hadd := intervalIntegral.integral_add (hf m (Finset.mem_insert_self m s))
      (IntervalIntegrable.sum s fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))
    simp only [Finset.sum_apply] at hadd
    rw [hadd, ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn)]

lemma norm_cpow_of_re_pos {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Complex.norm_cpow_of_ne_zero hz_ne]; simp

lemma intervalIntegrable_sub_rpow {x r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ r) volume 0 x := by
  simpa using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) hr).comp_sub_left x).symm

/-! ### Abel summation identities and Lemma 3.7 -/

lemma rieszSum_zero_apply (lam : ℕ → ℝ) (a : ℕ → ℂ) (x : ℝ) :
    rieszSum lam a 0 x =
      ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x), a n := by
  simp [rieszSum_def]

lemma rieszSum_eq_sum_of_le {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ) (k x : ℝ) {M : ℕ}
    (hM : ∀ n, M ≤ n → x ≤ lam n) :
    rieszSum lam a k x =
      ∑ n ∈ (Finset.range M).filter (fun n ↦ lam n < x), a n * (((x - lam n) ^ k : ℝ) : ℂ) :=
  sum_filter_lt_eq_of_le hlam hM _

lemma rieszSum_zero_eq_sum_of_le {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ) (x : ℝ) {M : ℕ}
    (hM : ∀ n, M ≤ n → x ≤ lam n) :
    rieszSum lam a 0 x = ∑ n ∈ (Finset.range M).filter (fun n ↦ lam n < x), a n := by
  simpa using rieszSum_eq_sum_of_le hlam a 0 x hM

/-- Eq. (12) (`main.tex:386`): Abel summation identity for $A^0(t)$ on $t > 0$:
$A^0(t) = e^{t\sigma}\sum_{\lambda_n < t} a_n e^{-\sigma\lambda_n} -
\sigma \int_0^t e^{\sigma y}\sum_{\lambda_n < y} a_n e^{-\sigma\lambda_n}\,dy$. -/
theorem rieszSum_zero_eq_abel_integral {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    rieszSum lam a 0 t =
      ((Real.exp (t * σ) : ℝ) : ℂ) *
          rieszSum lam (fun n ↦ dirichletTerm lam a n (σ : ℂ)) 0 t -
        (σ : ℂ) * ∫ y in (0 : ℝ)..t,
          ((Real.exp (σ * y) : ℝ) : ℂ) *
            rieszSum lam (fun n ↦ dirichletTerm lam a n (σ : ℂ)) 0 y := by
  classical
  let M : ℕ := rieszIndexBound lam t
  have hM : ∀ n, M ≤ n → t ≤ lam n := fun n hn ↦ by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam t hlt)
  let F : Finset ℕ := (Finset.range M).filter (fun n ↦ lam n < t)
  have h_inner : ∀ y ∈ uIcc (0 : ℝ) t,
      ((Real.exp (σ * y) : ℝ) : ℂ) *
          rieszSum lam (fun n ↦ dirichletTerm lam a n (σ : ℂ)) 0 y =
        ∑ n ∈ F, dirichletTerm lam a n (σ : ℂ) *
          (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ ((Real.exp (σ * u) : ℝ) : ℂ)) y := by
    intro y hy; rw [uIcc_of_le ht.le] at hy
    rw [rieszSum_zero_eq_sum_of_le hlam _ y (fun n hn ↦ hy.2.trans (hM n hn)), Finset.mul_sum]
    have hsub : (Finset.range M).filter (fun n ↦ lam n < y) = F.filter (fun n ↦ lam n < y) := by
      ext n; simp only [F, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans_le hy.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hny : lam n < y <;> simp [hny, mul_comm]
  have hsum_int :
      (∫ y in (0 : ℝ)..t, ∑ n ∈ F, dirichletTerm lam a n (σ : ℂ) *
        (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ ((Real.exp (σ * u) : ℝ) : ℂ)) y) =
      ∑ n ∈ F, ∫ y in (0 : ℝ)..t, dirichletTerm lam a n (σ : ℂ) *
        (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ ((Real.exp (σ * u) : ℝ) : ℂ)) y :=
    intervalIntegral_finset_sum F fun n _ ↦ IntervalIntegrable.const_mul
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
        ((Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ioi)) _
  rw [intervalIntegral.integral_congr h_inner, hsum_int]
  simp only [intervalIntegral.integral_const_mul]
  rw [rieszSum_zero_apply, rieszSum_zero_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnt : lam n < t := (Finset.mem_filter.mp hn).2
  rw [integral_indicator_Ioi_of_le (hlam.nonneg n) hnt]
  have hftc : (σ : ℂ) * ∫ y in lam n..t, ((Real.exp (σ * y) : ℝ) : ℂ) =
      ((Real.exp (σ * t) : ℝ) : ℂ) - ((Real.exp (σ * lam n) : ℝ) : ℂ) := by
    rcases eq_or_ne σ 0 with rfl | hσ
    · simp
    · rw [intervalIntegral.integral_ofReal, integral_real_exp_mul_sub hσ]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ]
  rw [mul_left_comm (σ : ℂ) _ _, hftc, dirichletTerm_def]
  have hexp_cancel :
      Complex.exp (-(lam n : ℂ) * (σ : ℂ)) * ((Real.exp (σ * lam n) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    have : -(lam n : ℂ) * (σ : ℂ) + ((σ * lam n : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  symm
  calc ((Real.exp (t * σ) : ℝ) : ℂ) * (a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ))) -
        a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ)) *
          (((Real.exp (σ * t) : ℝ) : ℂ) - ((Real.exp (σ * lam n) : ℝ) : ℂ))
      = a n * (Complex.exp (-(lam n : ℂ) * (σ : ℂ)) * ((Real.exp (σ * lam n) : ℝ) : ℂ)) := by
          rw [mul_comm t σ]; ring
    _ = a n := by rw [hexp_cancel, mul_one]

/-- Eq. (14) (`main.tex:394`): Abel summation identity expressing $A^k(x)$ in terms of $A^0(t)$:
$A^k(x) = k \int_0^x (x - t)^{k-1} A^0(t)\,dt$ for all $k > 0$ and $x \ge 0$. -/
theorem rieszSum_eq_integral_rieszSum_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    rieszSum lam a k x =
      (k : ℂ) * ∫ t in (0 : ℝ)..x, (((x - t) ^ (k - 1) : ℝ) : ℂ) * rieszSum lam a 0 t := by
  classical
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [rieszSum_of_nonpos hlam a k le_rfl]
  let M : ℕ := rieszIndexBound lam x
  have hM : ∀ n, M ≤ n → x ≤ lam n := fun n hn ↦ by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam x hlt)
  let F : Finset ℕ := (Finset.range M).filter (fun n ↦ lam n < x)
  have h_inner : ∀ t ∈ uIcc (0 : ℝ) x,
      (((x - t) ^ (k - 1) : ℝ) : ℂ) * rieszSum lam a 0 t =
        ∑ n ∈ F, a n *
          (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ (((x - u) ^ (k - 1) : ℝ) : ℂ)) t := by
    intro t ht; rw [uIcc_of_le hx_pos.le] at ht
    rw [rieszSum_zero_eq_sum_of_le hlam a t (fun n hn ↦ ht.2.trans (hM n hn)), Finset.mul_sum]
    have hsub : (Finset.range M).filter (fun n ↦ lam n < t) = F.filter (fun n ↦ lam n < t) := by
      ext n; simp only [F, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans_le ht.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hnt : lam n < t <;> simp [hnt, mul_comm]
  have hsum_int :
      (∫ t in (0 : ℝ)..x, ∑ n ∈ F, a n *
        (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ (((x - u) ^ (k - 1) : ℝ) : ℂ)) t) =
      ∑ n ∈ F, ∫ t in (0 : ℝ)..x, a n *
        (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ (((x - u) ^ (k - 1) : ℝ) : ℂ)) t := by
    refine intervalIntegral_finset_sum F fun n _ ↦ IntervalIntegrable.const_mul ?_ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx_pos.le]
    exact (Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx_pos.le).mp
        (intervalIntegrable_sub_rpow (by linarith)))).indicator measurableSet_Ioi
  rw [intervalIntegral.integral_congr h_inner, hsum_int]
  simp only [intervalIntegral.integral_const_mul]
  rw [rieszSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnx : lam n < x := (Finset.mem_filter.mp hn).2
  rw [integral_indicator_Ioi_of_le (hlam.nonneg n) hnx]
  have hcomp : (∫ t in lam n..x, (((x - t) ^ (k - 1) : ℝ) : ℂ)) =
      ∫ u in (0 : ℝ)..(x - lam n), ((u ^ (k - 1) : ℝ) : ℂ) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ ((u ^ (k - 1) : ℝ) : ℂ)) x (a := lam n) (b := x)
  rw [hcomp, intervalIntegral.integral_ofReal, integral_rpow (Or.inl (by linarith : -1 < k - 1)),
    sub_add_cancel, Real.zero_rpow hk.ne', sub_zero]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']

lemma norm_rieszSum_zero_le_of_bdd_partialSum {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ N : ℕ, ‖partialSum lam a N 0‖ ≤ C)
    (y : ℝ) : ‖rieszSum lam a 0 y‖ ≤ C := by
  let F : Finset ℕ := (Finset.range (rieszIndexBound lam y)).filter (fun n ↦ lam n < y)
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [rieszSum_zero_apply]; change ‖∑ n ∈ F, a n‖ ≤ C; rw [hF, Finset.sum_empty, norm_zero]
    exact hC0
  · let N : ℕ := F.max' hF
    have hF_eq : F = Finset.range (N + 1) := by
      ext m; simp only [Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun hm ↦ Finset.le_max' F m hm, fun hm ↦ ?_⟩
      have hm_lt : lam m < y :=
        (hlam.strictMono.monotone hm).trans_lt (Finset.mem_filter.mp (Finset.max'_mem F hF)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rieszIndexBound_spec hlam y hm_lt), hm_lt⟩
    rw [rieszSum_zero_apply]; change ‖∑ n ∈ F, a n‖ ≤ C; rw [hF_eq]
    simpa [partialSum_def, dirichletTerm_def] using hC N

/-- Growth bound (Eq. (13) and `main.tex:398`) on $A^k(x)$ whenever $\sum a_n e^{-\lambda_n
\sigma_0}$ converges at some $\sigma_0 \ge 0$. -/
theorem norm_rieszSum_le_of_convergesAt {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hconv : ConvergesAt lam a (σ₀ : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 ≤ k → ∀ x : ℝ, 0 < x →
      ‖rieszSum lam a k x‖ ≤ 2 * C * x ^ k * Real.exp (σ₀ * x) := by
  obtain ⟨C, hC_nonneg, hS_bdd⟩ := partialSum_bdd_of_convergesAt hconv
  let b : ℕ → ℂ := fun n ↦ dirichletTerm lam a n (σ₀ : ℂ)
  have hb_bdd : ∀ N : ℕ, ‖partialSum lam b N 0‖ ≤ C := fun N ↦ by
    have hps : partialSum lam b N 0 = partialSum lam a N (σ₀ : ℂ) := by
      simp [b, partialSum_def, dirichletTerm_def]
    rw [hps]; exact hS_bdd N
  have hzero_bound : ∀ t : ℝ, 0 < t → ‖rieszSum lam a 0 t‖ ≤ 2 * C * Real.exp (σ₀ * t) := by
    intro t ht
    rw [rieszSum_zero_eq_abel_integral hlam a σ₀ ht]
    have h1 : ‖((Real.exp (t * σ₀) : ℝ) : ℂ) * rieszSum lam b 0 t‖ ≤ C * Real.exp (σ₀ * t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm t σ₀,
        mul_comm (Real.exp (σ₀ * t))]
      exact mul_le_mul_of_nonneg_right
        (norm_rieszSum_zero_le_of_bdd_partialSum hlam b hC_nonneg hb_bdd t) (Real.exp_pos _).le
    have h2 : ‖(σ₀ : ℂ) * ∫ y in (0 : ℝ)..t,
        ((Real.exp (σ₀ * y) : ℝ) : ℂ) * rieszSum lam b 0 y‖ ≤ C * Real.exp (σ₀ * t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ₀]
      rcases hσ₀.eq_or_lt with rfl | hσ₀_pos
      · simp [hC_nonneg]
      · have hint_le : ‖∫ y in (0 : ℝ)..t,
            ((Real.exp (σ₀ * y) : ℝ) : ℂ) * rieszSum lam b 0 y‖ ≤
            ∫ y in (0 : ℝ)..t, C * Real.exp (σ₀ * y) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          filter_upwards with y _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (norm_rieszSum_zero_le_of_bdd_partialSum hlam b hC_nonneg hb_bdd y) (Real.exp_pos _).le
        rw [intervalIntegral.integral_const_mul, integral_real_exp_mul_sub hσ₀_pos.ne'] at hint_le
        calc σ₀ * ‖∫ y in (0 : ℝ)..t, _‖
            ≤ σ₀ * (C * ((Real.exp (σ₀ * t) - Real.exp (σ₀ * 0)) / σ₀)) :=
              mul_le_mul_of_nonneg_left hint_le hσ₀
          _ = C * (Real.exp (σ₀ * t) - 1) := by simp; field_simp [hσ₀_pos.ne']
          _ ≤ C * Real.exp (σ₀ * t) := mul_le_mul_of_nonneg_left (by linarith) hC_nonneg
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (σ₀ * t) + C * Real.exp (σ₀ * t) := add_le_add h1 h2
      _ = 2 * C * Real.exp (σ₀ * t) := by ring
  refine ⟨C, hC_nonneg, fun k hk x hx ↦ ?_⟩
  rcases hk.eq_or_lt with rfl | hk_pos
  · simpa using hzero_bound x hx
  · rw [rieszSum_eq_integral_rieszSum_zero hlam a hk_pos hx.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hk_pos.le]
    have hint_le : ‖∫ t in (0 : ℝ)..x, (((x - t) ^ (k - 1) : ℝ) : ℂ) * rieszSum lam a 0 t‖ ≤
        ∫ t in (0 : ℝ)..x, 2 * C * Real.exp (σ₀ * x) * (x - t) ^ (k - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hx.le ?_
        ((intervalIntegrable_sub_rpow (by linarith)).const_mul _)
      filter_upwards with t ⟨ht1, ht2⟩
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht2) _)]
      have hA0 : ‖rieszSum lam a 0 t‖ ≤ 2 * C * Real.exp (σ₀ * x) :=
        (hzero_bound t ht1).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2 hσ₀)) (by positivity))
      calc (x - t) ^ (k - 1) * ‖rieszSum lam a 0 t‖
          ≤ (x - t) ^ (k - 1) * (2 * C * Real.exp (σ₀ * x)) :=
            mul_le_mul_of_nonneg_left hA0 (Real.rpow_nonneg (sub_nonneg.mpr ht2) _)
        _ = 2 * C * Real.exp (σ₀ * x) * (x - t) ^ (k - 1) := by ring
    have heval : ∫ t in (0 : ℝ)..x, 2 * C * Real.exp (σ₀ * x) * (x - t) ^ (k - 1) =
        2 * C * Real.exp (σ₀ * x) * (x ^ k / k) := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      have hcomp : ∫ t in (0 : ℝ)..x, (x - t) ^ (k - 1) = ∫ u in (0 : ℝ)..x, u ^ (k - 1) := by
        simpa using intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ u ^ (k - 1)) x (a := 0) (b := x)
      rw [hcomp, integral_rpow (Or.inl (by linarith : -1 < k - 1)), sub_add_cancel,
        Real.zero_rpow hk_pos.ne', sub_zero]
    calc k * ‖∫ t in (0 : ℝ)..x, _‖
        ≤ k * (2 * C * Real.exp (σ₀ * x) * (x ^ k / k)) :=
          mul_le_mul_of_nonneg_left (hint_le.trans_eq heval) hk_pos.le
      _ = 2 * C * x ^ k * Real.exp (σ₀ * x) := by field_simp [hk_pos.ne']

/-- If $\sum a_n e^{-\lambda_n s_0}$ converges at $s_0 \in \mathbb{C}$, then it converges on the
entire half-plane $[\mathrm{Re} > \mathrm{Re}(s_0)]$. -/
theorem convergesOnRightHalfPlane_of_convergesAt {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {s₀ : ℂ} (hconv : ConvergesAt lam a s₀) :
    ConvergesOnRightHalfPlane lam a s₀.re := by
  intro s hs
  obtain ⟨C, hC0, hS_bdd⟩ := partialSum_bdd_of_convergesAt hconv
  let z : ℂ := s - s₀
  have hz_re : 0 < z.re := by simpa [z, sub_re] using hs
  let d : ℕ → ℂ := fun n ↦ partialSum lam a n s₀ *
    (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))
  have hd_summable : Summable d := by
    refine Summable.of_norm_bounded_eventually (g := fun n ↦
      C * (‖z‖ / z.re) * (Real.exp (-lam n * z.re) - Real.exp (-lam (n + 1) * z.re))) ?_
      (Eventually.of_forall fun n ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hS_bdd n)
          (norm_cexp_neg_mul_sub_le hz_re (hlam.strictMono (Nat.lt_succ_self n)).le)
          (norm_nonneg _) hC0).trans_eq (by ring))
    have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (Real.exp (-lam n * z.re) - Real.exp (-lam (n + 1) * z.re)) =
        Real.exp (-lam 0 * z.re) - Real.exp (-lam N * z.re) := fun N ↦ by
      induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have hnonneg : ∀ n, 0 ≤ Real.exp (-lam n * z.re) - Real.exp (-lam (n + 1) * z.re) := fun n ↦ by
      linarith [Real.exp_le_exp.mpr (show -lam (n + 1) * z.re ≤ -lam n * z.re by
        nlinarith [(hlam.strictMono (Nat.lt_succ_self n)).le, hz_re])]
    exact (summable_of_sum_range_le (c := Real.exp (-lam 0 * z.re)) hnonneg fun N ↦ by
      rw [hsum_eq N]; linarith [Real.exp_pos (-lam N * z.re)]).mul_left _
  have htail_zero : Tendsto (fun N : ℕ ↦ partialSum lam a N s₀ * Complex.exp (-(lam N : ℂ) * z))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ C * Real.exp (-lam N * z.re))
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_mul, Complex.norm_exp]; simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im,
        neg_zero, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_right (hS_bdd N) (Real.exp_pos _).le
    · have hlin : Tendsto (fun N : ℕ ↦ lam N * (-z.re)) atTop atBot :=
        hlam.tendsto_atTop.atTop_mul_const_of_neg (by linarith : -z.re < 0)
      simpa using (Real.tendsto_exp_atBot.comp (hlin.congr fun N ↦ by ring)).const_mul C
  refine ⟨0 + ∑' n, d n, (htail_zero.add hd_summable.hasSum.tendsto_sum_nat).congr fun N ↦ ?_⟩
  simpa [z, add_sub_cancel s₀ s, d] using (partialSum_abel_shift lam a s₀ z N).symm

theorem abscissaConv_le_of_convergesAt {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {s₀ : ℂ} (hconv : ConvergesAt lam a s₀) :
    abscissaConv lam a ≤ (s₀.re : EReal) :=
  sInf_le ⟨s₀.re, rfl, convergesOnRightHalfPlane_of_convergesAt hlam a hconv⟩

lemma aestronglyMeasurable_rieszSum {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ) (k : ℝ) :
    AEStronglyMeasurable (rieszSum lam a k) volume := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N : ℕ ↦ fun x : ℝ ↦
      ∑ n ∈ Finset.range N,
        (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ a n * (((u - lam n) ^ k : ℝ) : ℂ)) x) ?_ ?_
  · intro N
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ ?_
    have hcont : ContinuousOn (fun v : ℝ ↦ a n * (((v - lam n) ^ k : ℝ) : ℂ)) (Ioi (lam n)) :=
      fun u hu ↦ (ContinuousAt.fun_mul continuousAt_const
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_id (x := u)).sub continuousAt_const |>.rpow_const
            (Or.inl (sub_pos.mpr hu).ne')))).continuousWithinAt
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine Eventually.of_forall fun x ↦
      tendsto_atTop_of_eventually_const (i₀ := rieszIndexBound lam x) fun N hN ↦ ?_
    have hM : ∀ n, N ≤ n → x ≤ lam n := fun n hn ↦ by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (hN.trans hn) (rieszIndexBound_spec hlam x hlt)
    rw [rieszSum_eq_sum_of_le hlam a k x hM, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hnx : lam n < x <;> simp [hnx]

/-- **Lemma 3.7** (`main.tex:378–383`): For any $\lambda$-Dirichlet series with
$\sigma_c(D) < \infty$,
any $\sigma > \max(0, \sigma_c(D))$, and any $k \ge 0$, the function
$x \mapsto e^{-\sigma x} \sum_{\lambda_n < x} a_n (x - \lambda_n)^k$ belongs to $L^1(\mathbb{R})$.
-/
theorem integrable_exp_neg_mul_rieszSum {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {σ k : ℝ} (hσ : max 0 (abscissaConv lam a) < (σ : EReal)) (hk : 0 ≤ k) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-σ * x) : ℝ) : ℂ) * rieszSum lam a k x) := by
  have hσ_pos : 0 < σ := EReal.coe_lt_coe_iff.mp ((le_max_left _ _).trans_lt hσ)
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real ((le_max_right _ _).trans_lt hσ)
  obtain ⟨y, ⟨σ₁, rfl, hconv₁⟩, hyr⟩ := sInf_lt_iff.mp hr1
  have hσ₁_lt : σ₁ < σ := (EReal.coe_lt_coe_iff.mp hyr).trans (EReal.coe_lt_coe_iff.mp hr2)
  let σ₀ : ℝ := max 0 ((σ₁ + σ) / 2)
  have hσ₀_lt : σ₀ < σ := max_lt hσ_pos (by linarith)
  have hconv₀ : ConvergesAt lam a (σ₀ : ℂ) := by
    apply hconv₁; simp only [mem_shiftedRightHalfPlane, ofReal_re]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨C, _, hbound⟩ := norm_rieszSum_le_of_convergesAt hlam a (le_max_left _ _) hconv₀
  let δ : ℝ := σ - σ₀
  have hδ : 0 < δ := sub_pos.mpr hσ₀_lt
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ((Real.exp (-σ * x) : ℝ) : ℂ) * rieszSum lam a k x) volume :=
    (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
      (aestronglyMeasurable_rieszSum hlam a k)
  let dom : ℝ → ℝ := fun x : ℝ ↦
    if 0 < x then 2 * C * (Real.exp (-δ * x) * x ^ ((k + 1) - 1)) else 0
  have hdom_int : Integrable dom volume := by
    have hscaled := integrableOn_exp_neg_mul_rpow_Ioi hδ (by linarith : 0 < k + 1)
    rw [← integrable_indicator_iff measurableSet_Ioi] at hscaled
    exact (hscaled.const_mul (2 * C)).congr (Eventually.of_forall fun x ↦ by
      simp [dom, Set.indicator_apply])
  refine hdom_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  dsimp only [dom]
  split_ifs with hx
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, add_sub_cancel_right]
    calc Real.exp (-σ * x) * ‖rieszSum lam a k x‖
        ≤ Real.exp (-σ * x) * (2 * C * x ^ k * Real.exp (σ₀ * x)) :=
          mul_le_mul_of_nonneg_left (hbound k hk x hx) (Real.exp_pos _).le
      _ = 2 * C * ((Real.exp (-σ * x) * Real.exp (σ₀ * x)) * x ^ k) := by ring
      _ = 2 * C * (Real.exp (-δ * x) * x ^ k) := by rw [← Real.exp_add]; congr 3; ring
  · rw [rieszSum_of_nonpos hlam a k (not_lt.mp hx), mul_zero, norm_zero]

end Papers.arxiv_1812_04925
