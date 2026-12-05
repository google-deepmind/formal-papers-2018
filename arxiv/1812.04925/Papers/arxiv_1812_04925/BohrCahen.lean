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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bohr–Cahen Uniform Convergence Formula and Applications

Formalization of Section 2.1 (Proposition 2.4, Corollary 2.5, Eq. (7)), Section 3
(Remark 3.1), and Section 4 (Eq. (25), $L(\lambda) = 0 \implies$ Bohr's theorem) of Ingo
Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v1`).
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

/-! ### Helper lemmas for finite sums, integrals, and imported definitions -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (a b : ℝ) (hg : ∀ m ∈ s, IntervalIntegrable (g m) volume a b) :
    (∫ t in a..b, ∑ m ∈ s, g m t) = ∑ m ∈ s, ∫ t in a..b, g m t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hsum : IntervalIntegrable (fun t ↦ ∑ m ∈ s, g m t) volume a b :=
      (IntervalIntegrable.sum s fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)).congr
        (fun t _ ↦ Finset.sum_apply t s g)
    rw [intervalIntegral.integral_congr fun t _ ↦ Finset.sum_insert hx,
      intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s)) hsum,
      Finset.sum_insert (f := fun m ↦ ∫ t in a..b, g m t) hx,
      ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)]
private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℕ → α) (L : ι → α)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma partialSum_succ_eq (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialSum lam a (N + 1) s = partialSum lam a N s + dirichletTerm lam a (N + 1) s := by
  simp [partialSum_def, dirichletTerm_def, Finset.sum_range_succ]
private lemma bohrExponent_eq (lam : ℕ → ℝ) :
    bohrExponent lam = limsup (bohrExponentTerm lam) atTop := rfl
private lemma bohrExponentTerm_eq (lam : ℕ → ℝ) (N : ℕ) :
    bohrExponentTerm lam N =
      if lam N ≤ 0 then ⊥ else ((Real.log ((N : ℝ) + 1) / lam N : ℝ) : EReal) := rfl
private lemma eventually_lt_of_limsup_lt {ι : Type*} {l : Filter ι} {f : ι → EReal} {c : EReal}
    (h : limsup f l < c) : ∀ᶠ i in l, f i < c := by
  rw [limsup_eq] at h; obtain ⟨b, hb_ev, hb_lt⟩ := sInf_lt_iff.mp h
  exact hb_ev.mono fun i hi ↦ lt_of_le_of_lt hi hb_lt
private lemma limsup_eq_bot_of_eventually_eq_bot {ι : Type*} {l : Filter ι} {f : ι → EReal}
    (h : ∀ᶠ i in l, f i = ⊥) : limsup f l = ⊥ :=
  le_antisymm (limsup_le_of_le (h := h.mono fun _ hi ↦ hi.le)) bot_le
private lemma eventually_lt_of_tendsto_nhds_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n ≥ N₀, g n < ε := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hg ε hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hd := hN₀ n hn; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self (g n)).trans_lt hd

/-! ### Vertical-line supremum norm and Bohr–Cahen exponents -/

/-- Supremum norm $\sup_{t \in \mathbb{R}} |\sum_{n=0}^N a_n e^{-\lambda_n i t}|$ along
the imaginary axis $[\mathrm{Re} = 0]$. -/
noncomputable def verticalLineSupNorm (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) : ℝ :=
  ⨆ t : ℝ, ‖partialSum lam a N ((t : ℂ) * Complex.I)‖

lemma verticalLineSupNorm_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    verticalLineSupNorm lam a N = ⨆ t : ℝ, ‖partialSum lam a N ((t : ℂ) * Complex.I)‖ := rfl
lemma norm_partialSum_verticalLine_le_sum_norm (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖partialSum lam a N ((t : ℂ) * Complex.I)‖ ≤ ∑ n ∈ Finset.range (N + 1), ‖a n‖ := by
  rw [partialSum_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by simp [Complex.norm_exp])
lemma bddAbove_norm_partialSum_verticalLine (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    BddAbove (Set.range fun t : ℝ ↦ ‖partialSum lam a N ((t : ℂ) * Complex.I)‖) :=
  ⟨∑ n ∈ Finset.range (N + 1), ‖a n‖, by
    rintro _ ⟨t, rfl⟩; exact norm_partialSum_verticalLine_le_sum_norm lam a N t⟩
lemma verticalLineSupNorm_nonneg (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    0 ≤ verticalLineSupNorm lam a N :=
  le_ciSup_of_le (bddAbove_norm_partialSum_verticalLine lam a N) 0 (norm_nonneg _)
lemma norm_partialSum_verticalLine_le (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖partialSum lam a N ((t : ℂ) * Complex.I)‖ ≤ verticalLineSupNorm lam a N :=
  le_ciSup (bddAbove_norm_partialSum_verticalLine lam a N) t
lemma verticalLineSupNorm_le_sum_norm (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    verticalLineSupNorm lam a N ≤ ∑ n ∈ Finset.range (N + 1), ‖a n‖ :=
  ciSup_le (norm_partialSum_verticalLine_le_sum_norm lam a N)
@[simp] lemma verticalLineSupNorm_zero (lam : ℕ → ℝ) (N : ℕ) :
    verticalLineSupNorm lam (fun _ ↦ 0) N = 0 :=
  le_antisymm (by simpa using verticalLineSupNorm_le_sum_norm lam (fun _ ↦ 0) N)
    (verticalLineSupNorm_nonneg _ _ _)

/-- Every coefficient $a_k$ ($k \le N$) of a Dirichlet polynomial is bounded in modulus by its
supremum norm along the imaginary axis. -/
lemma norm_coeff_le_verticalLineSupNorm {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {N k : ℕ} (hk : k ≤ N) :
    ‖a k‖ ≤ verticalLineSupNorm lam a N := by
  let M := verticalLineSupNorm lam a N
  let E := (Finset.range (N + 1)).erase k
  let C : ℝ := ∑ m ∈ E, ‖a m‖ / |lam k - lam m|
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let T : ℝ := (C + 1) / ε
  have hT : 0 < T := div_pos (by positivity) hε
  let e : ℝ → ℝ → ℂ := fun r t ↦ Complex.exp (Complex.I * ((r : ℂ) * (t : ℂ)))
  let f : ℝ → ℂ := fun t ↦
    partialSum lam a N ((t : ℂ) * Complex.I) * Complex.exp ((lam k : ℂ) * ((t : ℂ) * Complex.I))
  have hf_eq : ∀ t : ℝ, f t = ∑ m ∈ Finset.range (N + 1), a m * e (lam k - lam m) t := fun t ↦ by
    simp only [f, e, partialSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_term : ∀ m ∈ Finset.range (N + 1), (∫ t in (-T)..T, a m * e (lam k - lam m) t) =
      if m = k then (2 * T : ℂ) * a k else a m * ((e (lam k - lam m) T - e (lam k - lam m) (-T)) /
        (Complex.I * ((lam k - lam m : ℝ) : ℂ))) := by
    intro m _; rw [intervalIntegral.integral_const_mul]
    split_ifs with hmk
    · subst hmk; simp [e, two_mul]; ring
    · have hne : lam k - lam m ≠ 0 := sub_ne_zero.mpr (hlam.strictMono.injective.ne (Ne.symm hmk))
      let c : ℂ := Complex.I * ((lam k - lam m : ℝ) : ℂ)
      have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)
      have hderiv : ∀ t ∈ Set.uIcc (-T) T,
          HasDerivAt (fun u : ℝ ↦ e (lam k - lam m) u / c) (e (lam k - lam m) t) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
          simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c
        have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const c
        rw [mul_div_cancel_right₀ _ hc] at h2
        have h3 : HasDerivAt (fun u : ℝ ↦ e (lam k - lam m) u / c) (Complex.exp (c * (t : ℂ))) t :=
          h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [e, c, mul_assoc])
        simpa [e, c, mul_assoc] using h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]
  let rem : ℂ := ∑ m ∈ E, a m * ((e (lam k - lam m) T - e (lam k - lam m) (-T)) /
    (Complex.I * ((lam k - lam m : ℝ) : ℂ)))
  have hint_sum : (∫ t in (-T)..T, f t) = (2 * T : ℂ) * a k + rem := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hf_eq t, intervalIntegral_finset_sum _ _ _ _
      fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [← Finset.add_sum_erase _ _ hk_mem, hint_term k hk_mem,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1; exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hint_term m (Finset.mem_of_mem_erase hm),
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hm)]
  have hint_le : ‖∫ t in (-T)..T, f t‖ ≤ M * (2 * T) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := -T) (b := T)
      fun t _ ↦ by simpa [f, Complex.norm_exp] using norm_partialSum_verticalLine_le lam a N t
    rwa [(show |T - -T| = 2 * T by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)])]
      at h1
  have hrem_le : ‖rem‖ ≤ 2 * C := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖e (lam k - lam m) T - e (lam k - lam m) (-T)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp [e, Complex.norm_exp]; norm_num)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  have hnorm2T : ‖(2 * T : ℂ) * a k‖ = 2 * T * ‖a k‖ := by
    rw [norm_mul, show (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖(2 * T : ℂ) * a k‖ ≤ ‖∫ t in (-T)..T, f t‖ + ‖rem‖ := by
    rw [show (2 * T : ℂ) * a k = (∫ t in (-T)..T, f t) - rem by rw [hint_sum]; ring]
    exact norm_sub_le _ _
  have hrhs : (M + C / T) * (2 * T) = M * (2 * T) + 2 * C := by field_simp [hT.ne']
  have hCT : C / T ≤ ε := by rw [div_le_iff₀ hT]; linarith [div_mul_cancel₀ (C + 1) hε.ne']
  have hdiv : ‖a k‖ ≤ M + C / T := by
    rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 * T by positivity)]; linarith
  linarith
lemma verticalLineSupNorm_eq_zero_iff {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) (N : ℕ) : verticalLineSupNorm lam a N = 0 ↔ ∀ k ≤ N, a k = 0 :=
  ⟨fun h0 k hk ↦ norm_le_zero_iff.mp (h0 ▸ norm_coeff_le_verticalLineSupNorm hlam a hk),
   fun ha ↦ le_antisymm ((verticalLineSupNorm_le_sum_norm lam a N).trans_eq
     (Finset.sum_eq_zero fun k hk ↦ by simp [ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]))
     (verticalLineSupNorm_nonneg lam a N)⟩

/-- Guarded logarithmic term $\frac{\log(\sup_{t \in \mathbb{R}} |\sum_{n=0}^N a_n^j
e^{-\lambda_n i t}|)}{\lambda_N} \in [-\infty, +\infty]$ (taking value $\bot$ when
$\lambda_N \le 0$). -/
noncomputable def bohrCahenSeqTerm (lam : ℕ → ℝ) (aSeq : ℕ → ℕ → ℂ) (p : ℕ × ℕ) : EReal :=
  if lam p.1 ≤ 0 ∨ verticalLineSupNorm lam (aSeq p.2) p.1 = 0 then ⊥
  else ((Real.log (verticalLineSupNorm lam (aSeq p.2) p.1) / lam p.1 : ℝ) : EReal)
lemma bohrCahenSeqTerm_def (lam : ℕ → ℝ) (aSeq : ℕ → ℕ → ℂ) (p : ℕ × ℕ) :
    bohrCahenSeqTerm lam aSeq p = if lam p.1 ≤ 0 ∨ verticalLineSupNorm lam (aSeq p.2) p.1 = 0
      then ⊥ else ((Real.log (verticalLineSupNorm lam (aSeq p.2) p.1) / lam p.1 : ℝ) : EReal) := rfl
private lemma verticalLineSupNorm_le_exp_of_bohrCahenSeqTerm_lt {lam : ℕ → ℝ}
    {aSeq : ℕ → ℕ → ℂ} {N j : ℕ} {c : ℝ} (hN_pos : 0 < lam N)
    (hterm : bohrCahenSeqTerm lam aSeq (N, j) < (c : EReal)) :
    verticalLineSupNorm lam (aSeq j) N ≤ Real.exp (lam N * c) := by
  rw [bohrCahenSeqTerm_def] at hterm; split_ifs at hterm with hguard
  · rcases hguard with hlam_le | hv0
    · linarith
    · rw [hv0]; exact Real.exp_nonneg _
  · push Not at hguard
    have hv_pos : 0 < verticalLineSupNorm lam (aSeq j) N :=
      lt_of_le_of_ne (verticalLineSupNorm_nonneg lam (aSeq j) N) (Ne.symm hguard.2)
    rw [← Real.log_le_iff_le_exp hv_pos, mul_comm]
    exact ((div_lt_iff₀ hN_pos).mp (EReal.coe_lt_coe_iff.mp hterm)).le
/-- Bohr–Cahen sequence exponent $\Delta((D_j)) \in [-\infty, +\infty]$ along $\mathbb{N} \times
\mathbb{N}$ endowed with the product order. -/
noncomputable def bohrCahenSeqExponent (lam : ℕ → ℝ) (aSeq : ℕ → ℕ → ℂ) : EReal :=
  limsup (bohrCahenSeqTerm lam aSeq) atTop
lemma bohrCahenSeqExponent_def (lam : ℕ → ℝ) (aSeq : ℕ → ℕ → ℂ) :
    bohrCahenSeqExponent lam aSeq = limsup (bohrCahenSeqTerm lam aSeq) atTop := rfl
/-- Guarded logarithmic term $\frac{\log(\sup_{t \in \mathbb{R}} |\sum_{n=0}^N a_n
e^{-\lambda_n i t}|)}{\lambda_N} \in [-\infty, +\infty]$. -/
noncomputable def bohrCahenUnifTerm (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) : EReal :=
  if lam N ≤ 0 ∨ verticalLineSupNorm lam a N = 0 then ⊥
  else ((Real.log (verticalLineSupNorm lam a N) / lam N : ℝ) : EReal)
lemma bohrCahenUnifTerm_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    bohrCahenUnifTerm lam a N = if lam N ≤ 0 ∨ verticalLineSupNorm lam a N = 0 then ⊥
      else ((Real.log (verticalLineSupNorm lam a N) / lam N : ℝ) : EReal) := rfl
/-- Bohr–Cahen upper bound $\limsup_{N \to \infty} \frac{\log(\sup_{t \in \mathbb{R}}
|\sum_{n=0}^N a_n e^{-\lambda_n i t}|)}{\lambda_N} \in [-\infty, +\infty]$. -/
noncomputable def bohrCahenUnifExponent (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  limsup (bohrCahenUnifTerm lam a) atTop
lemma bohrCahenUnifExponent_def (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    bohrCahenUnifExponent lam a = limsup (bohrCahenUnifTerm lam a) atTop := rfl

/-- If $\Delta((D_j)) < 0$, then eventually $a_k^j = 0$ for every $k \in \mathbb{N}$. -/
lemma bohrCahenSeqExponent_lt_zero_imp_eventually_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (aSeq : ℕ → ℕ → ℂ) (hlt : bohrCahenSeqExponent lam aSeq < 0) :
    ∀ᶠ j in atTop, ∀ k : ℕ, aSeq j k = 0 := by
  obtain ⟨δ, hδ_gt, hδ_lt0⟩ := EReal.exists_between_coe_real hlt
  rw [bohrCahenSeqExponent_def] at hδ_gt
  obtain ⟨⟨N₁, j₁⟩, hNj⟩ := Filter.eventually_atTop.mp (eventually_lt_of_limsup_lt hδ_gt)
  refine Filter.eventually_atTop.mpr ⟨j₁, fun j hj k ↦ ?_⟩
  have hlim_exp : Tendsto (fun N ↦ Real.exp (lam N * δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.atTop_mul_const_of_neg (EReal.coe_lt_coe_iff.mp hδ_lt0) hlam.tendsto_atTop)
  have hle_exp : ∀ N ≥ max (max N₁ k) 1, ‖aSeq j k‖ ≤ Real.exp (lam N * δ) := fun N hN ↦
    (norm_coeff_le_verticalLineSupNorm hlam (aSeq j)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).trans
      (verticalLineSupNorm_le_exp_of_bohrCahenSeqTerm_lt
        (hlam.pos_of_pos ((le_max_right _ _).trans hN))
        (hNj (N, j) ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hN), hj⟩))
  exact norm_le_zero_iff.mp
    (ge_of_tendsto (a := 0) hlim_exp (Filter.eventually_atTop.mpr ⟨max (max N₁ k) 1, hle_exp⟩))

lemma bohrCahenUnifExponent_lt_zero_imp_eq_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) (hlt : bohrCahenUnifExponent lam a < 0) : ∀ k : ℕ, a k = 0 := by
  have heq : bohrCahenSeqExponent lam (fun _ ↦ a) = bohrCahenUnifExponent lam a := by
    simp only [bohrCahenSeqExponent_def, bohrCahenUnifExponent_def, limsup_eq]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, Prod.exists, Prod.forall]
    exact ⟨fun ⟨N₀, j₀, h⟩ ↦ ⟨N₀, fun N hN ↦ h N j₀ ⟨hN, le_rfl⟩⟩,
      fun ⟨N₀, h⟩ ↦ ⟨N₀, 0, fun N _ hp ↦ h N hp.1⟩⟩
  rw [← heq] at hlt
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (bohrCahenSeqExponent_lt_zero_imp_eventually_zero hlam (fun _ ↦ a) hlt)
  exact hj₀ j₀ le_rfl

/-! ### Abel summation and uniform tail bounds on shifted half-planes -/

/-- Discrete Abel summation identity for the difference of two partial sums along any vertical line
$\mathrm{Re}(s) = x$. -/
lemma partialSum_sub_eq_abel (lam : ℕ → ℝ) (b : ℕ → ℂ) {N M : ℕ} (hNM : N ≤ M) (s : ℂ) :
    partialSum lam b M s - partialSum lam b N s =
      partialSum lam b M ((s.im : ℂ) * Complex.I) * ((Real.exp (-lam M * s.re) : ℝ) : ℂ) -
        partialSum lam b N ((s.im : ℂ) * Complex.I) * ((Real.exp (-lam N * s.re) : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ico N M, partialSum lam b n ((s.im : ℂ) * Complex.I) *
          (((Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re) : ℝ) : ℂ)) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hsplit : partialSum lam b (M + 1) s - partialSum lam b N s =
        (partialSum lam b M s - partialSum lam b N s) + dirichletTerm lam b (M + 1) s := by
      rw [partialSum_succ_eq]; ring
    have hterm : dirichletTerm lam b (M + 1) s =
        (partialSum lam b (M + 1) ((s.im : ℂ) * Complex.I) -
          partialSum lam b M ((s.im : ℂ) * Complex.I)) *
          ((Real.exp (-lam (M + 1) * s.re) : ℝ) : ℂ) := by
      rw [show partialSum lam b (M + 1) ((s.im : ℂ) * Complex.I) -
          partialSum lam b M ((s.im : ℂ) * Complex.I) =
          dirichletTerm lam b (M + 1) ((s.im : ℂ) * Complex.I) by rw [partialSum_succ_eq]; ring]
      simp only [dirichletTerm_def]; conv_lhs => rw [(Complex.re_add_im s).symm]
      rw [mul_add, Complex.exp_add, Complex.ofReal_exp]; push_cast; ring
    rw [hsplit, ih, hterm, Finset.sum_Ico_succ_top hNM]; push_cast; ring

/-- Integral bound for the exponential increment $|e^{-a x} - e^{-b x}|$ weighted by $e^{a c}$ when
$0 \le c$ and $a \le b$. -/
lemma exp_mul_abs_exp_sub_exp_le {a b c x : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    Real.exp (a * c) * |Real.exp (-a * x) - Real.exp (-b * x)| ≤
      |x| * ∫ u in a..b, Real.exp (-u * (x - c)) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x)) (-x * Real.exp (-u * x)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * x) (-x) u := by
      simpa using (hasDerivAt_id u).neg.mul_const x
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-u * x)).scomp u h1
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsub_eq : Real.exp (-a * x) - Real.exp (-b * x) = x * ∫ u in a..b, Real.exp (-u * x) := by
    rw [intervalIntegral.integral_const_mul] at hint_eq; linarith
  rw [hsub_eq, abs_mul, abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦
    Real.exp_nonneg _), ← mul_assoc, mul_comm (Real.exp (a * c)) |x|,
    mul_assoc, ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.1 hc))
    (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

/-- Telescoping integral bound for the Abel summation remainder along $(\lambda_n)$. -/
lemma sum_exp_mul_abs_exp_sub_exp_le {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {c ε x : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hx : c + ε ≤ x) {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ico N M,
      Real.exp (lam n * c) * |Real.exp (-lam n * x) - Real.exp (-lam (n + 1) * x)| ≤
      (1 + c / ε) * Real.exp (-ε * lam N) := by
  have hxc : ε ≤ x - c := by linarith
  have hxc_pos : 0 < x - c := lt_of_lt_of_le hε hxc
  have hsum_le : ∑ n ∈ Finset.Ico N M,
      Real.exp (lam n * c) * |Real.exp (-lam n * x) - Real.exp (-lam (n + 1) * x)| ≤
      |x| * ∫ u in lam N..lam M, Real.exp (-u * (x - c)) := by
    refine (Finset.sum_le_sum fun n _ ↦ exp_mul_abs_exp_sub_exp_le
      (hlam.strictMono.monotone (Nat.le_succ n)) hc).trans_eq ?_
    rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals_Ico hNM
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hint_eval : (∫ u in lam N..lam M, Real.exp (-u * (x - c))) =
      (Real.exp (-lam N * (x - c)) - Real.exp (-lam M * (x - c))) / (x - c) := by
    have hderiv : ∀ u ∈ Set.uIcc (lam N) (lam M),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t * (x - c)) / (x - c))
          (Real.exp (-u * (x - c))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t * (x - c)) (-(x - c)) u := by
        simpa using (hasDerivAt_id u).neg.mul_const (x - c)
      have h2 := ((Real.hasDerivAt_exp (-u * (x - c))).scomp u h1).neg.div_const (x - c)
      rwa [(show -(-(x - c) • Real.exp (-u * (x - c))) / (x - c) =
        Real.exp (-u * (x - c)) by rw [smul_eq_mul]; field_simp [hxc_pos.ne'])] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
  have hint_bound : (∫ u in lam N..lam M, Real.exp (-u * (x - c))) ≤
      Real.exp (-ε * lam N) / (x - c) := by
    rw [hint_eval]; refine div_le_div_of_nonneg_right ?_ hxc_pos.le
    have hsub := sub_le_self (Real.exp (-lam N * (x - c))) (Real.exp_nonneg (-lam M * (x - c)))
    have hexp :=
      Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg N] : -lam N * (x - c) ≤ -ε * lam N)
    linarith
  have hratio : |x| / (x - c) ≤ 1 + c / ε := by
    rw [abs_of_pos (show 0 < x by linarith)]
    calc x / (x - c) = ((x - c) + c) / (x - c) := by ring
      _ = 1 + c / (x - c) := by rw [add_div, div_self hxc_pos.ne']
      _ ≤ 1 + c / ε := by gcongr
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hint_bound (abs_nonneg _)).trans
    (by rw [mul_div_left_comm, mul_comm]
        exact mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg _)))

/-- Uniform tail estimate on $[\mathrm{Re} > c + \varepsilon]$ for partial sums whose vertical-line
norms satisfy $\sup_{t \in \mathbb{R}} |S_n(i t)| \le e^{\lambda_n c}$. -/
lemma norm_partialSum_sub_le_of_verticalLine_bound {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (b : ℕ → ℂ) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) {N M : ℕ} (hNM : N ≤ M)
    (hv : ∀ n ∈ Finset.Icc N M, verticalLineSupNorm lam b n ≤ Real.exp (lam n * c))
    {s : ℂ} (hs : s ∈ shiftedRightHalfPlane (c + ε)) :
    ‖partialSum lam b M s - partialSum lam b N s‖ ≤ (3 + c / ε) * Real.exp (-ε * lam N) := by
  have hx : c + ε ≤ s.re := (mem_shiftedRightHalfPlane.mp hs).le
  have hxc : ε ≤ s.re - c := by linarith
  let term : ℕ → ℂ := fun k ↦
    partialSum lam b k ((s.im : ℂ) * Complex.I) * ((Real.exp (-lam k * s.re) : ℝ) : ℂ)
  have hpt : ∀ k ∈ Finset.Icc N M, ‖term k‖ ≤ Real.exp (-ε * lam N) := by
    intro k hk; dsimp only [term]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hlamNk : lam N ≤ lam k := hlam.strictMono.monotone (Finset.mem_Icc.mp hk).1
    calc ‖partialSum lam b k ((s.im : ℂ) * Complex.I)‖ * Real.exp (-lam k * s.re)
        ≤ Real.exp (lam k * c) * Real.exp (-lam k * s.re) :=
          mul_le_mul_of_nonneg_right ((norm_partialSum_verticalLine_le lam b k s.im).trans
            (hv k hk)) (Real.exp_nonneg _)
      _ = Real.exp (-lam k * (s.re - c)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-ε * lam N) :=
          Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg N, hlam.nonneg k])
  let tailSum : ℂ := ∑ n ∈ Finset.Ico N M, partialSum lam b n ((s.im : ℂ) * Complex.I) *
    (((Real.exp (-lam n * s.re) - Real.exp (-lam (n + 1) * s.re) : ℝ) : ℂ))
  have hsum : ‖tailSum‖ ≤ (1 + c / ε) * Real.exp (-ε * lam N) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans
      (sum_exp_mul_abs_exp_sub_exp_le hlam hc hε hx hNM))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((norm_partialSum_verticalLine_le lam b n s.im).trans
      (hv n (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2.le⟩)))
      (abs_nonneg _)
  rw [partialSum_sub_eq_abel lam b hNM s]
  have hSM := hpt M (Finset.right_mem_Icc.mpr hNM)
  have hSN := hpt N (Finset.left_mem_Icc.mpr hNM)
  have htri1 := norm_add_le (term M - term N) tailSum; have htri2 := norm_sub_le (term M) (term N)
  linarith [show Real.exp (-ε * lam N) + Real.exp (-ε * lam N) +
    (1 + c / ε) * Real.exp (-ε * lam N) = (3 + c / ε) * Real.exp (-ε * lam N) by ring]

/-! ### Proposition 2.4 (`main.tex:239–242`) -/

/-- A uniform Cauchy tail estimate `‖F M s - F N s‖ ≤ B N` (`N₀ ≤ N ≤ M`, `B N → 0`) implies
uniform convergence on `S` to `s ↦ limUnder atTop (fun N ↦ F N s)` together with the uniform
remainder bound `‖g s - F N s‖ ≤ B N`. -/
lemma tendstoUniformlyOn_of_norm_sub_le {F : ℕ → ℂ → ℂ} {S : Set ℂ} {B : ℕ → ℝ} {N₀ : ℕ}
    (hB : Tendsto B atTop (𝓝 0))
    (hF : ∀ ⦃M N : ℕ⦄, N₀ ≤ N → N ≤ M → ∀ s ∈ S, ‖F M s - F N s‖ ≤ B N) :
    TendstoUniformlyOn F (fun s ↦ limUnder atTop (fun N ↦ F N s)) atTop S ∧
      ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ s ∈ S, ‖limUnder atTop (fun N ↦ F N s) - F N s‖ ≤ B N := by
  have hpoint : ∀ s ∈ S,
      Tendsto (fun N ↦ F N s) atTop (𝓝 (limUnder atTop (fun N ↦ F N s))) := by
    intro s hs; refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_lt_of_tendsto_nhds_zero hB (half_pos hε)
    refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
    let k := min m n
    have hBk := hN₁ k ((le_max_right N₀ N₁).trans (le_min hm hn))
    have hmk := hF ((le_max_left N₀ N₁).trans (le_min hm hn)) (min_le_left m n) s hs
    have hnk := hF ((le_max_left N₀ N₁).trans (le_min hm hn)) (min_le_right m n) s hs
    rw [dist_eq_norm]
    have htri : ‖F m s - F n s‖ ≤ ‖F m s - F k s‖ + ‖F n s - F k s‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (F m s - F k s) (F n s - F k s)
    linarith
  have hrem : ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ s ∈ S, ‖limUnder atTop (fun N ↦ F N s) - F N s‖ ≤ B N :=
    fun N hN s hs ↦ le_of_tendsto (b := B N) (((hpoint s hs).sub_const (F N s)).norm)
      (Filter.eventually_atTop.mpr ⟨N, fun M hNM ↦ hF hN hNM s hs⟩)
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_, hrem⟩
  obtain ⟨N₁, hN₁⟩ := eventually_lt_of_tendsto_nhds_zero hB hε
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun N hN s hs ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hrem ((le_max_left N₀ N₁).trans hN) s hs).trans_lt
    (hN₁ N ((le_max_right N₀ N₁).trans hN))

/-- **Proposition 2.4 (`main.tex:239–242`)**:
If $\lambda$ is a frequency and $a_n^j \to a_n$ as $j \to \infty$ for every $n \in \mathbb{N}$,
then for every $\sigma > \Delta((D_j))$, eventually $D_j$ converges uniformly on
$[\mathrm{Re} > \sigma]$, the limit series $D = \sum a_n e^{-\lambda_n s}$ converges uniformly
on $[\mathrm{Re} > \sigma]$, and $D_j \to D$ uniformly on $[\mathrm{Re} > \sigma]$. -/
theorem bohrCahen_uniform_conv {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (aSeq : ℕ → ℕ → ℂ) (a : ℕ → ℂ)
    (hlim : ∀ n : ℕ, Tendsto (fun j ↦ aSeq j n) atTop (𝓝 (a n)))
    {σ : ℝ} (hσ : bohrCahenSeqExponent lam aSeq < (σ : EReal)) :
    (∀ᶠ j in atTop, UniformlyConvergesOnRightHalfPlane lam (aSeq j) σ) ∧
      UniformlyConvergesOnRightHalfPlane lam a σ ∧
      TendstoUniformlyOn (fun j s ↦ seriesSum lam (aSeq j) s)
        (fun s ↦ seriesSum lam a s) atTop (shiftedRightHalfPlane σ) := by
  rcases lt_or_ge (bohrCahenSeqExponent lam aSeq) 0 with hneg | hnonneg
  · obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.mp
      (bohrCahenSeqExponent_lt_zero_imp_eventually_zero hlam aSeq hneg)
    have ha0 : ∀ k : ℕ, a k = 0 := fun k ↦ tendsto_nhds_unique (hlim k)
      (tendsto_atTop_of_eventually_const (i₀ := j₁) fun j hj ↦ hj₁ j hj k)
    have hp_j : ∀ j ≥ j₁, ∀ N s, partialSum lam (aSeq j) N s = 0 := fun j hj N s ↦ by
      simp [partialSum_def, hj₁ j hj]
    have hp_a : ∀ N s, partialSum lam a N s = 0 := fun N s ↦ by simp [partialSum_def, ha0]
    refine ⟨Filter.eventually_atTop.mpr ⟨j₁, fun j hj ↦ ⟨fun _ ↦ 0,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.eventually_atTop.mpr
        ⟨0, fun N _ s _ ↦ by simpa [hp_j j hj N s] using hε⟩⟩⟩,
      ⟨fun _ ↦ 0, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.eventually_atTop.mpr
        ⟨0, fun N _ s _ ↦ by simpa [hp_a N s] using hε⟩⟩,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.eventually_atTop.mpr
        ⟨j₁, fun j hj s _ ↦ by
        rw [ConvergesAt.seriesSum_eq (tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦
            hp_j j hj N s),
          ConvergesAt.seriesSum_eq (tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦
            hp_a N s)]
        simpa using hε⟩⟩
  · obtain ⟨c, hc_gt, hc_lt⟩ := EReal.exists_between_coe_real hσ
    have hc_nonneg : 0 ≤ c := EReal.coe_nonneg.mp (hnonneg.trans hc_gt.le)
    let ε : ℝ := (σ - c) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc_lt))
    have hcεσ : c + ε ≤ σ := by simp only [ε]; linarith [EReal.coe_lt_coe_iff.mp hc_lt]
    rw [bohrCahenSeqExponent_def] at hc_gt
    obtain ⟨⟨N₁, j₁⟩, hNj⟩ := Filter.eventually_atTop.mp (eventually_lt_of_limsup_lt hc_gt)
    let N₀ : ℕ := max N₁ 1
    have hv_bound : ∀ j ≥ j₁, ∀ n ≥ N₀,
        verticalLineSupNorm lam (aSeq j) n ≤ Real.exp (lam n * c) := fun j hj n hn ↦
      verticalLineSupNorm_le_exp_of_bohrCahenSeqTerm_lt
        (hlam.pos_of_pos ((le_max_right N₁ 1).trans hn))
        (hNj (n, j) ⟨(le_max_left N₁ 1).trans hn, hj⟩)
    let B : ℕ → ℝ := fun N ↦ (3 + c / ε) * Real.exp (-ε * lam N)
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      simpa [B] using (Real.tendsto_exp_atBot.comp
        ((Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hε) hlam.tendsto_atTop).congr
          fun N ↦ mul_comm (lam N) (-ε))).const_mul (3 + c / ε)
    have htail_j : ∀ j ≥ j₁, ∀ ⦃M N : ℕ⦄, N₀ ≤ N → N ≤ M → ∀ s ∈ shiftedRightHalfPlane σ,
        ‖partialSum lam (aSeq j) M s - partialSum lam (aSeq j) N s‖ ≤ B N :=
      fun j hj _ _ hN hNM _ hs ↦ norm_partialSum_sub_le_of_verticalLine_bound hlam (aSeq j)
        hc_nonneg hε hNM (fun n hn ↦ hv_bound j hj n (hN.trans (Finset.mem_Icc.mp hn).1))
        (lt_of_le_of_lt hcεσ (mem_shiftedRightHalfPlane.mp hs))
    have htail_a : ∀ ⦃M N : ℕ⦄, N₀ ≤ N → N ≤ M → ∀ s ∈ shiftedRightHalfPlane σ,
        ‖partialSum lam a M s - partialSum lam a N s‖ ≤ B N := fun M N hN hNM s hs ↦
      le_of_tendsto (b := B N)
        (((tendsto_finset_sum_nhds _ _ _ fun n _ ↦ (hlim n).mul_const _).sub
          (tendsto_finset_sum_nhds _ _ _ fun n _ ↦ (hlim n).mul_const _)).norm)
        (Filter.eventually_atTop.mpr ⟨j₁, fun j hj ↦ htail_j j hj hN hNM s hs⟩)
    have hunif_j := fun j hj ↦ tendstoUniformlyOn_of_norm_sub_le hB_lim (htail_j j hj)
    have hunif_a := tendstoUniformlyOn_of_norm_sub_le hB_lim htail_a
    refine ⟨Filter.eventually_atTop.mpr ⟨j₁, fun j hj ↦ ⟨_, (hunif_j j hj).1⟩⟩, ⟨_, hunif_a.1⟩, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    obtain ⟨N₂, hN₂⟩ := eventually_lt_of_tendsto_nhds_zero
      (by simpa using hB_lim.const_mul 2 : Tendsto (fun N ↦ 2 * B N) atTop (𝓝 0)) (half_pos hη)
    let N : ℕ := max N₀ N₂; have h2BN := hN₂ N (le_max_right N₀ N₂)
    let finErr : ℕ → ℝ := fun j ↦
      ∑ n ∈ Finset.range (N + 1), ‖aSeq j n - a n‖ * Real.exp (-lam n * σ)
    have hfin_lim : Tendsto finErr atTop (𝓝 0) := by
      rw [← (Finset.sum_const_zero : (∑ n ∈ Finset.range (N + 1), (0 : ℝ)) = 0)]
      exact tendsto_finset_sum_nhds _ _ _ fun n _ ↦ by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
          (sub_self (a n) ▸ (hlim n).sub_const (a n))).mul_const (Real.exp (-lam n * σ))
    obtain ⟨J₁, hJ₁⟩ := eventually_lt_of_tendsto_nhds_zero hfin_lim (half_pos hη)
    refine Filter.eventually_atTop.mpr ⟨max j₁ J₁, fun j hj s hs ↦ ?_⟩
    have hfin_lt := hJ₁ j ((le_max_right j₁ J₁).trans hj)
    have hp_diff : ‖partialSum lam (aSeq j) N s - partialSum lam a N s‖ ≤ finErr j := by
      rw [(show partialSum lam (aSeq j) N s - partialSum lam a N s =
        partialSum lam (fun n ↦ aSeq j n - a n) N s by
          simp only [partialSum_def, ← Finset.sum_sub_distrib, sub_mul])]
      exact norm_partialSum_le_on_shiftedRightHalfPlane hlam (fun n ↦ aSeq j n - a n) N hs
    let u := seriesSum lam (aSeq j) s - partialSum lam (aSeq j) N s
    let v := partialSum lam (aSeq j) N s - partialSum lam a N s
    let w := seriesSum lam a s - partialSum lam a N s
    have hrem_j : ‖u‖ ≤ B N :=
      (hunif_j j ((le_max_left j₁ J₁).trans hj)).2 (le_max_left N₀ N₂) s hs
    have hrem_a : ‖w‖ ≤ B N := hunif_a.2 (le_max_left N₀ N₂) s hs
    rw [dist_eq_norm, norm_sub_rev]
    have htri1 := norm_sub_le (u + v) w; have htri2 := norm_add_le u v
    rw [(show u + v - w = seriesSum lam (aSeq j) s - seriesSum lam a s by dsimp [u, v, w]; ring)]
      at htri1
    linarith

/-! ### Corollary 2.5 (`main.tex:289–294`) -/

/-- Truncated coefficient sequence `a_n^j = a_n` for `n ≤ j` and `0` otherwise. -/
def truncCoeff (a : ℕ → ℂ) (j n : ℕ) : ℂ := if n ≤ j then a n else 0

lemma partialSum_truncCoeff (lam : ℕ → ℝ) (a : ℕ → ℂ) (j N : ℕ) :
    partialSum lam (truncCoeff a j) N = partialSum lam a (min N j) := by
  ext s; simp only [partialSum_def, truncCoeff]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left N j)))]
  · exact Finset.sum_congr rfl fun n hn ↦ by
      simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans (min_le_right N j)]
  · intro n hn hn_min
    have hnot_j : ¬ n ≤ j := fun h ↦ hn_min (Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (le_min (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) h)))
    simp [hnot_j]
lemma verticalLineSupNorm_truncCoeff (lam : ℕ → ℝ) (a : ℕ → ℂ) (j N : ℕ) :
    verticalLineSupNorm lam (truncCoeff a j) N = verticalLineSupNorm lam a (min N j) := by
  simp [verticalLineSupNorm_def, partialSum_truncCoeff]

/-- The sequence exponent $\Delta((D_j))$ of the partial-sum sequence $D_j = \sum_{n=0}^j a_n
e^{-\lambda_n s}$ is bounded above by the Bohr–Cahen exponent of $D$. -/
theorem bohrCahenSeqExponent_truncCoeff_le {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ) :
    bohrCahenSeqExponent lam (truncCoeff a) ≤ bohrCahenUnifExponent lam a := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases lt_or_ge (bohrCahenUnifExponent lam a) 0 with hneg | hnonneg
  · have ha0 := bohrCahenUnifExponent_lt_zero_imp_eq_zero hlam a hneg
    rw [bohrCahenSeqExponent_def, limsup_eq_bot_of_eventually_eq_bot]
    · exact bot_le
    · exact Filter.Eventually.of_forall fun p ↦ by
        simp [bohrCahenSeqTerm_def, verticalLineSupNorm_truncCoeff,
          (verticalLineSupNorm_eq_zero_iff hlam a _).mpr fun k _ ↦ ha0 k]
  · obtain ⟨c, hc_gt, hc_lt⟩ := EReal.exists_between_coe_real hr
    have hc_pos : 0 < c := EReal.coe_pos.mp (hnonneg.trans_lt hc_gt)
    rw [bohrCahenUnifExponent_def] at hc_gt
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (eventually_lt_of_limsup_lt hc_gt)
    let K : ℕ := max M₀ 1
    rw [bohrCahenSeqExponent_def]
    refine (limsup_le_of_le (h := Filter.eventually_atTop.mpr ⟨(K, K), fun p hp ↦ ?_⟩)).trans
      hc_lt.le
    let m : ℕ := min p.1 p.2
    have hm_K : K ≤ m := le_min hp.1 hp.2
    have hm_pos : 0 < lam m := hlam.pos_of_pos ((le_max_right M₀ 1).trans hm_K)
    have hmN : lam m ≤ lam p.1 := hlam.strictMono.monotone (min_le_left p.1 p.2)
    rw [bohrCahenSeqTerm_def, verticalLineSupNorm_truncCoeff]
    split_ifs with hguard
    · exact bot_le
    · push Not at hguard
      have hv_pos : 0 < verticalLineSupNorm lam a m :=
        lt_of_le_of_ne (verticalLineSupNorm_nonneg lam a m) (Ne.symm hguard.2)
      rcases le_or_gt 1 (verticalLineSupNorm lam a m) with hv_ge1 | hv_lt1
      · have htm := hM₀ m ((le_max_left M₀ 1).trans hm_K)
        have hnot_guard : ¬ (lam m ≤ 0 ∨ verticalLineSupNorm lam a m = 0) := by
          rintro (h1 | h2) <;> [linarith; exact absurd h2 hguard.2]
        rw [bohrCahenUnifTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_guard] at htm
        exact EReal.coe_le_coe_iff.mpr ((div_le_div_of_nonneg_left (Real.log_nonneg hv_ge1)
          hm_pos hmN).trans (EReal.coe_lt_coe_iff.mp htm).le)
      · exact EReal.coe_le_coe_iff.mpr ((div_neg_of_neg_of_pos (Real.log_neg hv_pos hv_lt1)
          (lt_of_lt_of_le hm_pos hmN)).le.trans hc_pos.le)
/-- Every $\sigma > \limsup_{N \to \infty} \frac{\log(\sup_{t \in \mathbb{R}} |\sum_{n=0}^N a_n
e^{-\lambda_n i t}|)}{\lambda_N}$ lies in the domain of uniform convergence of $D$. -/
theorem uniformlyConvergesOnRightHalfPlane_of_bohrCahenUnifExponent_lt
    {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ) {σ : ℝ}
    (hσ : bohrCahenUnifExponent lam a < (σ : EReal)) :
    UniformlyConvergesOnRightHalfPlane lam a σ := by
  have hlim : ∀ n : ℕ, Tendsto (fun j ↦ truncCoeff a j n) atTop (𝓝 (a n)) := fun n ↦
    tendsto_atTop_of_eventually_const (i₀ := n) fun j hj ↦ by simp [truncCoeff, hj]
  exact (bohrCahen_uniform_conv hlam (truncCoeff a) a hlim
    ((bohrCahenSeqExponent_truncCoeff_le hlam a).trans_lt hσ)).2.1
/-- **Corollary 2.5 (`main.tex:289–294`)**:
$$\sigma_u(D) \le \limsup_{N \to \infty} \frac{\log\left(\sup_{t \in \mathbb{R}} \left|\sum_{n=0}^N
a_n e^{-\lambda_n i t}\right|\right)}{\lambda_N}.$$ -/
theorem abscissaUnifConv_le_bohrCahenUnifExponent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) : abscissaUnifConv lam a ≤ bohrCahenUnifExponent lam a := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := EReal.exists_between_coe_real hr
  exact (sInf_le (s := {x : EReal | ∃ σ' : ℝ, x = (σ' : EReal) ∧
    UniformlyConvergesOnRightHalfPlane lam a σ'})
    ⟨σ, rfl, uniformlyConvergesOnRightHalfPlane_of_bohrCahenUnifExponent_lt hlam a hσ_gt⟩).trans
    hσ_lt.le

private lemma partialSum_verticalLine_abel_eq {lam : ℕ → ℝ} (a : ℕ → ℂ) (u t : ℝ) (N : ℕ) :
    partialSum lam a N ((t : ℂ) * Complex.I) =
      partialSum lam a N ((u : ℂ) + (t : ℂ) * Complex.I) * ((Real.exp (u * lam N) : ℝ) : ℂ) +
        ∑ n ∈ Finset.range N, partialSum lam a n ((u : ℂ) + (t : ℂ) * Complex.I) *
          (((Real.exp (u * lam n) - Real.exp (u * lam (n + 1)) : ℝ) : ℂ)) := by
  induction N with
  | zero =>
    simp only [partialSum_def, Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
      Finset.sum_range_one]
    rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  | succ N ih =>
    rw [partialSum_succ_eq, ih, Finset.sum_range_succ, partialSum_succ_eq]
    have hdiff : dirichletTerm lam a (N + 1) ((t : ℂ) * Complex.I) =
        dirichletTerm lam a (N + 1) ((u : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.exp (u * lam (N + 1)) : ℝ) : ℂ) := by
      rw [dirichletTerm_def, dirichletTerm_def, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hdiff]
    push_cast
    ring

/-- **Equality in the Bohr–Cahen uniform convergence formula (Eq. (7), `main.tex:229–232`)**:
whenever $\sigma_u(D) \ge 0$,
$$\sigma_u(D) = \limsup_{N \to \infty}
  \frac{\log\left(\sup_{t \in \mathbb{R}}
    \left|\sum_{n=0}^N a_n e^{-\lambda_n i t}\right|\right)}{\lambda_N}.$$ -/
theorem abscissaUnifConv_eq_bohrCahenUnifExponent_of_nonneg {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) (hnonneg : (0 : EReal) ≤ abscissaUnifConv lam a) :
    abscissaUnifConv lam a = bohrCahenUnifExponent lam a := by
  refine le_antisymm (abscissaUnifConv_le_bohrCahenUnifExponent hlam a) ?_
  by_cases htop : abscissaUnifConv lam a = ⊤
  · rw [htop]; exact le_top
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, abscissaUnifConv lam a = (σ₀ : EReal) := by
    induction h : abscissaUnifConv lam a using EReal.rec with
    | bot => rw [h] at hnonneg; exact absurd hnonneg (by simp)
    | top => exact absurd h htop
    | coe σ₀ => exact ⟨σ₀, rfl⟩
  have hσ₀_nonneg : 0 ≤ σ₀ := EReal.coe_le_coe_iff.mp (hσ₀ ▸ hnonneg)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd (lt_of_le_of_lt hnonneg hr) (by simp)
  | top => exact le_top
  | coe r₀ =>
  have hσ₀_lt_r : σ₀ < r₀ := EReal.coe_lt_coe_iff.mp (by rw [← hσ₀]; exact hr)
  let u : ℝ := (σ₀ + r₀) / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hσ₀_lt_u : σ₀ < u := by dsimp [u]; linarith
  have hu_lt_r : u < r₀ := by dsimp [u]; linarith
  obtain ⟨z, ⟨σ, rfl, g, hunif_σ⟩, hzu⟩ := sInf_lt_iff.mp
    (by change abscissaUnifConv lam a < (u : EReal)
        rw [hσ₀]; exact EReal.coe_lt_coe_iff.mpr hσ₀_lt_u)
  have hunif_u : TendstoUniformlyOn (fun N s ↦ partialSum lam a N s) g atTop
      (shiftedRightHalfPlane u) :=
    hunif_σ.mono fun s hs ↦ lt_trans (EReal.coe_lt_coe_iff.mp hzu) hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_u 1 zero_lt_one)
  let M : ℝ := 2 + ∑ n ∈ Finset.range (N₀ + 1), ‖a n‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ n ∈ Finset.range (N₀ + 1), ‖a n‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [M]; linarith
  have h_unif_bdd : ∀ N : ℕ, ∀ s ∈ shiftedRightHalfPlane u, ‖partialSum lam a N s‖ ≤ M := by
    intro N s hs
    have hs_pos : 0 ≤ s.re := (lt_trans hu_pos hs).le
    have h_trunc : ∀ K : ℕ, ‖partialSum lam a K s‖ ≤ ∑ n ∈ Finset.range (K + 1), ‖a n‖ := by
      intro K
      rw [partialSum_def]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(lam n : ℂ) * s).re ≤ 0 := by
        simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hlam.nonneg n)) hs_pos
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
    by_cases hN : N₀ ≤ N
    · have h1 : ‖partialSum lam a N s - g s‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]; exact hN₀ N hN s hs
      have h2 : ‖g s - partialSum lam a N₀ s‖ < 1 := by
        rw [← dist_eq_norm]; exact hN₀ N₀ le_rfl s hs
      have htri1 : ‖partialSum lam a N s‖ ≤ ‖partialSum lam a N s - g s‖ + ‖g s‖ := by
        simpa using norm_add_le (partialSum lam a N s - g s) (g s)
      have htri2 : ‖g s‖ ≤ ‖g s - partialSum lam a N₀ s‖ + ‖partialSum lam a N₀ s‖ := by
        simpa using norm_add_le (g s - partialSum lam a N₀ s) (partialSum lam a N₀ s)
      have hN₀_le := h_trunc N₀
      dsimp [M]; linarith
    · have hle : N ≤ N₀ := le_of_not_ge hN
      have hsum_le : ∑ n ∈ Finset.range (N + 1), ‖a n‖ ≤ ∑ n ∈ Finset.range (N₀ + 1), ‖a n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hle))
          fun _ _ _ ↦ norm_nonneg _
      have := (h_trunc N).trans hsum_le
      dsimp [M]; linarith
  have h_line_u : ∀ N : ℕ, ∀ t : ℝ,
      ‖partialSum lam a N ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := by
    intro N t
    let hd : Differentiable ℂ (partialSum lam a N) := fun w ↦
      (differentiableOn_partialSum lam a N Set.univ w trivial).differentiableAt Filter.univ_mem
    have hcont : Continuous (fun ε : ℝ ↦
        ‖partialSum lam a N ((u : ℂ) + (ε : ℂ) + (t : ℂ) * Complex.I)‖) :=
      (hd.continuous.comp ((continuous_const.add Complex.continuous_ofReal).add
        continuous_const)).norm
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ‖partialSum lam a N ((u : ℂ) + (ε : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M :=
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε ↦
        h_unif_bdd N _ (by simpa [mem_shiftedRightHalfPlane] using hε))
    exact le_of_tendsto (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds) hev
  have hv_le : ∀ N : ℕ, verticalLineSupNorm lam a N ≤ 2 * M * Real.exp (u * lam N) := by
    intro N
    refine ciSup_le fun t ↦ ?_
    rw [partialSum_verticalLine_abel_eq a u t N]
    have h1 : ‖partialSum lam a N ((u : ℂ) + (t : ℂ) * Complex.I) *
        ((Real.exp (u * lam N) : ℝ) : ℂ)‖ ≤ M * Real.exp (u * lam N) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (h_line_u N t) (Real.exp_pos _).le
    have h2 : ‖∑ n ∈ Finset.range N, partialSum lam a n ((u : ℂ) + (t : ℂ) * Complex.I) *
        (((Real.exp (u * lam n) - Real.exp (u * lam (n + 1)) : ℝ) : ℂ))‖ ≤
        M * Real.exp (u * lam N) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.range N,
              ‖partialSum lam a n ((u : ℂ) + (t : ℂ) * Complex.I) *
                (((Real.exp (u * lam n) - Real.exp (u * lam (n + 1)) : ℝ) : ℂ))‖
          ≤ ∑ n ∈ Finset.range N, M * (Real.exp (u * lam (n + 1)) - Real.exp (u * lam n)) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hle : Real.exp (u * lam n) ≤ Real.exp (u * lam (n + 1)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (hlam.strictMono (Nat.lt_succ_self n)).le hu_pos.le)
            rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
            exact mul_le_mul_of_nonneg_right (h_line_u n t) (sub_nonneg.mpr hle)
        _ = M * (Real.exp (u * lam N) - Real.exp (u * lam 0)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun n ↦ Real.exp (u * lam n))]
        _ ≤ M * Real.exp (u * lam N) := by
            refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
            linarith [Real.exp_pos (u * lam 0)]
    exact (norm_add_le _ _).trans (by linarith)
  have hlim : Tendsto (fun N : ℕ ↦ Real.log (2 * M) / lam N + u) atTop (𝓝 (0 + u)) :=
    (tendsto_const_nhds.div_atTop hlam.tendsto_atTop).add tendsto_const_nhds
  rw [zero_add] at hlim
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlim).2 r₀ hu_lt_r)
  rw [bohrCahenUnifExponent_def]
  refine limsup_le_of_le (h := Filter.eventually_atTop.mpr ⟨max N₁ 1, fun N hN ↦ ?_⟩)
  rw [bohrCahenUnifTerm_def]
  split_ifs with hguard
  · exact bot_le
  · push Not at hguard
    have hv_pos : 0 < verticalLineSupNorm lam a N :=
      lt_of_le_of_ne (verticalLineSupNorm_nonneg lam a N) (Ne.symm hguard.2)
    have hlam_pos : 0 < lam N := hlam.pos_of_pos ((le_max_right N₁ 1).trans hN)
    have hlog : Real.log (verticalLineSupNorm lam a N) ≤ Real.log (2 * M) + u * lam N := by
      calc Real.log (verticalLineSupNorm lam a N)
          ≤ Real.log (2 * M * Real.exp (u * lam N)) := Real.log_le_log hv_pos (hv_le N)
        _ = Real.log (2 * M) + u * lam N := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have hdiv : Real.log (verticalLineSupNorm lam a N) / lam N ≤ Real.log (2 * M) / lam N + u := by
      calc Real.log (verticalLineSupNorm lam a N) / lam N
          ≤ (Real.log (2 * M) + u * lam N) / lam N :=
            div_le_div_of_nonneg_right hlog hlam_pos.le
        _ = Real.log (2 * M) / lam N + u := by
            rw [add_div, mul_div_cancel_right₀ _ hlam_pos.ne']
    exact EReal.coe_le_coe_iff.mpr (hdiv.trans (hN₁ N ((le_max_left N₁ 1).trans hN)).le)

/-! ### Remark 3.1 and $L(\lambda) = 0 \implies$ Bohr's theorem -/

private lemma hasBohrProperty_of_abscissaUnifConv_le_zero {lam : ℕ → ℝ}
    (h : ∀ D : DInftyExt lam, abscissaUnifConv lam D.1 ≤ 0) : HasBohrProperty lam := by
  intro a ha ε hε
  obtain ⟨x, ⟨σ, rfl, g, hg⟩, hxε⟩ := sInf_lt_iff.mp ((h ⟨a, ha⟩).trans_lt (EReal.coe_pos.mpr hε))
  exact ⟨g, hg.mono fun s hs ↦ lt_of_le_of_lt (EReal.coe_lt_coe_iff.mp hxε).le
    (mem_shiftedRightHalfPlane.mp hs)⟩
/-- The vertical-line supremum norm of the $N$-th partial sum is bounded by the $\mathcal{D}_\infty$
norm of $S_N(D)$. -/
lemma verticalLineSupNorm_le_partialSumOp_norm {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInftyExt lam) (N : ℕ) :
    verticalLineSupNorm lam D.1 N ≤ (partialSumOp hlam N D).norm := by
  refine ciSup_le fun t ↦ ?_
  have hd : Differentiable ℂ (partialSum lam D.1 N) := fun z ↦
    (differentiableOn_partialSum lam D.1 N Set.univ z trivial).differentiableAt Filter.univ_mem
  have hcont : Continuous (fun ε : ℝ ↦
      ‖partialSum lam D.1 N ((ε : ℂ) + (t : ℂ) * Complex.I)‖) :=
    (hd.continuous.comp (Complex.continuous_ofReal.add continuous_const)).norm
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖partialSum lam D.1 N ((ε : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (partialSumOp hlam N D).norm := by
    refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε ↦ ?_)
    have hs : ((ε : ℂ) + (t : ℂ) * Complex.I) ∈ rightHalfPlane := by
      simpa [mem_rightHalfPlane] using hε
    rw [← partialSumOp_extFun_eqOn hlam N D hs]
    exact (partialSumOp hlam N D).norm_extFun_apply_le hs
  exact le_of_tendsto (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds) hev
/-- The Bohr–Cahen exponent of $D \in \mathcal{D}_\infty^{ext}(\lambda)$ is bounded above by the
logarithmic growth rate of $\|S_N(D)\|_\infty$. -/
theorem bohrCahenUnifExponent_le_limsup_partialSumOp {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInftyExt lam) :
    bohrCahenUnifExponent lam D.1 ≤
      limsup (fun N ↦ if lam N ≤ 0 then ⊥
        else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) atTop := by
  rw [bohrCahenUnifExponent_def]
  refine limsup_le_limsup (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [bohrCahenUnifTerm_def]; split_ifs with h1 h2 h2
  · exact le_rfl
  · exact bot_le
  · exact absurd (Or.inl h2) h1
  · push Not at h1
    have hv_pos : 0 < verticalLineSupNorm lam D.1 N :=
      lt_of_le_of_ne (verticalLineSupNorm_nonneg lam D.1 N) (Ne.symm h1.2)
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (Real.log_le_log hv_pos (verticalLineSupNorm_le_partialSumOp_norm hlam D N)) h1.1.le)
/-- **Remark 3.1 (`main.tex:317–321`)**:
If $\limsup_{N \to \infty} \frac{\log \|S_N(D)\|_\infty}{\lambda_N} \le 0$ for every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$, then $\lambda$ satisfies Bohr's theorem. -/
theorem hasBohrProperty_of_limsup_partialSumOp_le_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (h : ∀ D : DInftyExt lam,
      limsup (fun N ↦ if lam N ≤ 0 then ⊥
        else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) atTop ≤ 0) :
    HasBohrProperty lam :=
  hasBohrProperty_of_abscissaUnifConv_le_zero fun D ↦
    (abscissaUnifConv_le_bohrCahenUnifExponent hlam D.1).trans
      ((bohrCahenUnifExponent_le_limsup_partialSumOp hlam D).trans (h D))

private lemma limsup_guarded_log_mul_le {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {A B : ℕ → ℝ} {C : ℝ} (hA_nn : ∀ N, 0 ≤ A N) (hB_pos : ∀ N, 0 < B N)
    (hAB : ∀ N ≥ 1, A N ≤ B N * C) (hC_pos : 0 < C) :
    limsup (fun N ↦ if lam N ≤ 0 ∨ A N = 0 then ⊥
      else ((Real.log (A N) / lam N : ℝ) : EReal)) atTop ≤
    limsup (fun N ↦ if lam N ≤ 0 then ⊥
      else ((Real.log (B N) / lam N : ℝ) : EReal)) atTop := by
  have hlogC : Tendsto (fun N ↦ Real.log C / lam N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlam.tendsto_atTop
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨x, hx_gt, hx_lt⟩ := EReal.exists_between_coe_real hr
  obtain ⟨y, hy_gt, hy_lt⟩ := EReal.exists_between_coe_real hx_gt
  let η : ℝ := x - y
  have hη : 0 < η := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy_lt)
  have hev_B := eventually_lt_of_limsup_lt hy_gt
  have hev_C : ∀ᶠ N in atTop, Real.log C / lam N < η := (tendsto_order.mp hlogC).2 η hη
  refine (limsup_le_of_le (h := ?_)).trans hx_lt.le
  filter_upwards [hev_B, hev_C, Filter.eventually_ge_atTop 1] with N hNB hNC hN1
  have hN_pos : 0 < lam N := hlam.pos_of_pos hN1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hN_pos)] at hNB
  have hNB' : Real.log (B N) / lam N < y := EReal.coe_lt_coe_iff.mp hNB
  split_ifs with hguard
  · exact bot_le
  · push Not at hguard
    have hA_pos : 0 < A N := lt_of_le_of_ne (hA_nn N) (Ne.symm hguard.2)
    have hlog_le : Real.log (A N) ≤ Real.log (B N) + Real.log C := by
      rw [← Real.log_mul (hB_pos N).ne' hC_pos.ne']; exact Real.log_le_log hA_pos (hAB N hN1)
    have hdiv_le : Real.log (A N) / lam N ≤ Real.log (B N) / lam N + Real.log C / lam N := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hlog_le hN_pos.le
    exact EReal.coe_le_coe_iff.mpr (by linarith [show y + η = x by dsimp [η]; ring])

/-- Operator-norm variant of Remark 3.1: if $\|S_N(D)\|_\infty \le C_N \|D\|_\infty$ for a
sequence $(C_N)$ with $\limsup_{N \to \infty} \frac{\log C_N}{\lambda_N} \le 0$, then $\lambda$
satisfies Bohr's theorem. -/
theorem hasBohrProperty_of_limsup_opNorm_le_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (C : ℕ → ℝ) (hC_pos : ∀ N : ℕ, 0 < C N)
    (hbound : ∀ (N : ℕ) (D : DInftyExt lam), (partialSumOp hlam N D).norm ≤ C N * D.norm)
    (hC_lim : limsup (fun N ↦ if lam N ≤ 0 then ⊥
      else ((Real.log (C N) / lam N : ℝ) : EReal)) atTop ≤ 0) :
    HasBohrProperty lam := by
  refine hasBohrProperty_of_limsup_partialSumOp_le_zero hlam fun D ↦ ?_
  by_cases hD0 : D.norm = 0
  · refine limsup_le_of_le (h := Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hlam.pos_of_pos hN))]
    simp [le_antisymm (by simpa [hD0] using hbound N D) (partialSumOp hlam N D).norm_nonneg]
  · have hD_pos : 0 < D.norm := lt_of_le_of_ne D.norm_nonneg (Ne.symm hD0)
    have hsup : limsup (fun N ↦ if lam N ≤ 0 ∨ (partialSumOp hlam N D).norm = 0 then ⊥
        else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) atTop ≤ 0 :=
      (limsup_guarded_log_mul_le hlam (fun N ↦ (partialSumOp hlam N D).norm_nonneg)
        hC_pos (fun N _ ↦ hbound N D) hD_pos).trans hC_lim
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := EReal.exists_between_coe_real hr
    have hev := eventually_lt_of_limsup_lt (hsup.trans_lt hδ_pos)
    refine (limsup_le_of_le (h := ?_)).trans hδ_lt.le
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hlam.pos_of_pos hN1))]
    by_cases hsn0 : (partialSumOp hlam N D).norm = 0
    · simp only [hsn0, Real.log_zero, zero_div]; exact hδ_pos.le
    · have hnot : ¬ (lam N ≤ 0 ∨ (partialSumOp hlam N D).norm = 0) := by
        rintro (h1 | h2) <;> [linarith [hlam.pos_of_pos hN1]; exact absurd h2 hsn0]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hN; exact hN.le

/-- For any Dirichlet series with uniformly bounded coefficients (`‖a n‖ ≤ C`), the Bohr–Cahen
exponent is bounded above by Bohr's frequency exponent $L(\lambda)$. -/
theorem bohrCahenUnifExponent_le_bohrExponent_of_bdd_coeff {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {C : ℝ} (hC : ∀ n : ℕ, ‖a n‖ ≤ C) :
    bohrCahenUnifExponent lam a ≤ bohrExponent lam := by
  by_cases ha0 : ∀ n : ℕ, a n = 0
  · rw [bohrCahenUnifExponent_def, limsup_eq_bot_of_eventually_eq_bot]
    · exact bot_le
    · exact Filter.Eventually.of_forall fun N ↦ by
        simp [bohrCahenUnifTerm_def, (verticalLineSupNorm_eq_zero_iff hlam a N).mpr fun k _ ↦ ha0 k]
  · push Not at ha0; obtain ⟨n₀, hn₀⟩ := ha0
    exact limsup_guarded_log_mul_le hlam (verticalLineSupNorm_nonneg lam a) (fun N ↦ by positivity)
      (fun N _ ↦ (verticalLineSupNorm_le_sum_norm lam a N).trans
        ((Finset.sum_le_sum fun n _ ↦ hC n).trans_eq (by simp [Nat.cast_add])))
      ((norm_pos_iff.mpr hn₀).trans_le (hC n₀))
/-- For any Dirichlet series with uniformly bounded coefficients (`‖a n‖ ≤ C`),
$\sigma_u(D) \le L(\lambda)$. -/
theorem abscissaUnifConv_le_bohrExponent_of_bdd_coeff {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {C : ℝ} (hC : ∀ n : ℕ, ‖a n‖ ≤ C) :
    abscissaUnifConv lam a ≤ bohrExponent lam :=
  (abscissaUnifConv_le_bohrCahenUnifExponent hlam a).trans
    (bohrCahenUnifExponent_le_bohrExponent_of_bdd_coeff hlam a hC)
/-- **Section 4 (Eq. (25), `main.tex:569–571`)**: If $L(\lambda) \le 0$ and every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$ has coefficients bounded by $\|D\|_\infty$, then
$\lambda$ satisfies Bohr's theorem. -/
theorem hasBohrProperty_of_bohrExponent_le_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hL : bohrExponent lam ≤ 0) (hcoeff : ∀ D : DInftyExt lam, ∀ n : ℕ, ‖D.1 n‖ ≤ D.norm) :
    HasBohrProperty lam :=
  hasBohrProperty_of_abscissaUnifConv_le_zero fun D ↦
    (abscissaUnifConv_le_bohrExponent_of_bdd_coeff hlam D.1 (hcoeff D)).trans hL
/-- Special case $L(\lambda) = 0 \implies$ Bohr's theorem (Eq. (25), `main.tex:569–571`). -/
theorem hasBohrProperty_of_bohrExponent_eq_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hL : bohrExponent lam = 0) (hcoeff : ∀ D : DInftyExt lam, ∀ n : ℕ, ‖D.1 n‖ ≤ D.norm) :
    HasBohrProperty lam :=
  hasBohrProperty_of_bohrExponent_le_zero hlam hL.le hcoeff
/-- The ordinary frequency $\lambda_n = n$ satisfies $L((n)) = 0$ (`main.tex`, Section 4). -/
theorem bohrExponent_nat_eq_zero : bohrExponent (fun n : ℕ ↦ (n : ℝ)) = 0 := by
  have hlim : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
      have hev : (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) =ᶠ[atTop] fun N : ℕ ↦ 1 + 1 / (N : ℝ) :=
        Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
          dsimp only; rw [add_div, div_self (Nat.cast_ne_zero.mpr (by omega))]⟩
      rw [tendsto_congr' hev]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hprod := hcomp.mul hratio
    have hev_eq : (fun N : ℕ ↦ (Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1)) * (((N : ℝ) + 1) / (N : ℝ)))
        =ᶠ[atTop] fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / (N : ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ div_mul_div_cancel₀ (by positivity)⟩
    rw [tendsto_congr' hev_eq] at hprod; simpa using hprod
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨ε, hε_pos, hε_lt⟩ := EReal.exists_between_coe_real hr
    have hev := (tendsto_order.mp hlim).2 ε (EReal.coe_pos.mp hε_pos)
    rw [bohrExponent_eq]; refine (limsup_le_of_le (h := ?_)).trans hε_lt.le
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hN_pos)]
    exact EReal.coe_le_coe_iff.mpr hN.le
  · rw [bohrExponent_eq, limsup_eq]
    refine le_csInf ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩ fun b hb ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hb
    have hN_pos : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm := hN₀ (max N₀ 1) (le_max_left N₀ 1)
    rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hN_pos)] at hterm
    have h1 : (1 : ℝ) ≤ ((max N₀ 1 : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 _
    exact (EReal.coe_nonneg.mpr (div_nonneg (Real.log_nonneg h1) hN_pos.le)).trans hterm

end Papers.arxiv_1812_04925
