module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1806_04636.CantorSpace

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Subadditive

/-!
# Quasi-Bernoulli Measures, Pressure Function `tau`, and Degenerate Case

Formalization of quasi-Bernoulli measures on $\{0, 1\}^{\mathbb{N}}$, the finite-level and
asymptotic pressure functions $\tau_\mu(p, n)$ and $\tau_\mu(p)$, convergence with $O(1/n)$ error
bounds, normalization $\tau_\mu(1) = 0$, convexity on $(0, \infty)$, and the degenerate case where
a 1-cylinder has zero measure, from Bilel Selmi, *Multifractal dimensions for projections of
measures* (`arXiv:1806.04636v2`, `main.tex`, lines 967–987), proved
under standard Lean axioms.

## Source correspondence

- `main.tex:967-974`: `IsQuasiBernoulliMeasure`, `wordCyl_real_pos_of_pos`.
- `main.tex:977-984`: `tauSum`, `tauPre`, `tau`, `tendsto_tauPre`, `abs_tau_sub_tauPre_le`,
  `tau_one`, `convexOn_tau`.
- `main.tex:985-987` (degenerate case): `tau_eq_zero_of_degenerate`,
  `hasDerivAt_tau_one_of_degenerate`, `ae_forall_cantorCyl_eq_one_of_degenerate`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

/-! ### 1. Quasi-Bernoulli Measures, `tau`, and Convexity -/

section QuasiBernoulliTau

/-- A measure $\mu$ on `CantorSeq` is quasi-Bernoulli with constant $C \ge 1$ if
$C^{-1} \mu(u)\mu(v) \le \mu(uv) \le C \mu(u)\mu(v)$ for all finite words $u, v$. -/
def IsQuasiBernoulliMeasure (μ : Measure CantorSeq) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ u v : List Bool,
    C⁻¹ * μ.real (wordCyl u) * μ.real (wordCyl v) ≤ μ.real (wordCyl (u ++ v)) ∧
      μ.real (wordCyl (u ++ v)) ≤ C * μ.real (wordCyl u) * μ.real (wordCyl v)

/-- Definitional unfolding of `IsQuasiBernoulliMeasure`. -/
theorem isQuasiBernoulliMeasure_def (μ : Measure CantorSeq) (C : ℝ) :
    IsQuasiBernoulliMeasure μ C = (1 ≤ C ∧ ∀ u v : List Bool,
      C⁻¹ * μ.real (wordCyl u) * μ.real (wordCyl v) ≤ μ.real (wordCyl (u ++ v)) ∧
        μ.real (wordCyl (u ++ v)) ≤ C * μ.real (wordCyl u) * μ.real (wordCyl v)) := by rfl

/-- Characterization of `IsQuasiBernoulliMeasure`. -/
@[simp, grind =]
theorem isQuasiBernoulliMeasure_iff (μ : Measure CantorSeq) (C : ℝ) :
    IsQuasiBernoulliMeasure μ C ↔ 1 ≤ C ∧ ∀ u v : List Bool,
      C⁻¹ * μ.real (wordCyl u) * μ.real (wordCyl v) ≤ μ.real (wordCyl (u ++ v)) ∧
        μ.real (wordCyl (u ++ v)) ≤ C * μ.real (wordCyl u) * μ.real (wordCyl v) := Iff.rfl

/-- Partition function $\sum_{w \in \{0, 1\}^n} \mu(w)^p$. -/
noncomputable def tauSum (μ : Measure CantorSeq) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ w ∈ wordsOfLength n, μ.real (wordCyl w) ^ p

/-- Definitional unfolding of `tauSum`. -/
theorem tauSum_def (μ : Measure CantorSeq) (p : ℝ) (n : ℕ) :
    tauSum μ p n = ∑ w ∈ wordsOfLength n, μ.real (wordCyl w) ^ p := by rfl

/-- Finite-level pressure $\tau_\mu(p, n) = \frac{1}{n \log 2} \log \sum_{|w|=n} \mu(w)^p$. -/
noncomputable def tauPre (μ : Measure CantorSeq) (p : ℝ) (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) * Real.log 2)) * Real.log (tauSum μ p n)

/-- Definitional unfolding of `tauPre`. -/
theorem tauPre_def (μ : Measure CantorSeq) (p : ℝ) (n : ℕ) :
    tauPre μ p n = (1 / ((n : ℝ) * Real.log 2)) * Real.log (tauSum μ p n) := by rfl

/-- Quasi-Bernoulli pressure $\tau_\mu(p) = \lim_{n \to \infty} \tau_\mu(p, n)$. -/
noncomputable def tau (μ : Measure CantorSeq) (p : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (tauPre μ p)

/-- Definitional unfolding of `tau`. -/
theorem tau_def (μ : Measure CantorSeq) (p : ℝ) :
    tau μ p = Filter.limUnder Filter.atTop (tauPre μ p) := by rfl

/-- Fekete limit and $O(1/m)$ error bound for almost-additive sequences. -/
theorem almostAdditive_tendsto_and_bound {f : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ m n, f m + f n - K ≤ f (m + n) ∧ f (m + n) ≤ f m + f n + K) :
    Tendsto (fun m ↦ f m / m) atTop (𝓝 (limUnder atTop fun m ↦ f m / m)) ∧
      ∀ m : ℕ, 1 ≤ m → |limUnder atTop (fun m ↦ f m / m) - f m / m| ≤ K / m := by
  let a : ℕ → ℝ := fun m ↦ f m + K
  let g : ℕ → ℝ := fun m ↦ K - f m
  have ha : Subadditive a := fun m n ↦ by dsimp [a]; linarith [(hf m n).2]
  have hg : Subadditive g := fun m n ↦ by dsimp [g]; linarith [(hf m n).1]
  have hmul_lb : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (f 1 - K) ≤ f m - K := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => push_cast; linarith [(hf m 1).1]
  have hmul_ub : ∀ m : ℕ, 1 ≤ m → f m + K ≤ (m : ℝ) * (f 1 + K) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => push_cast; linarith [(hf m 1).2]
  have ha_bdd : BddBelow (Set.range fun m ↦ a m / m) := by
    refine ⟨min 0 (f 1 - K), ?_⟩; rintro _ ⟨m, rfl⟩
    rcases m with _ | m
    · simp
    · refine (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr ?_)
      linarith [hmul_lb (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
  have hg_bdd : BddBelow (Set.range fun m ↦ g m / m) := by
    refine ⟨min 0 (-(f 1 + K)), ?_⟩; rintro _ ⟨m, rfl⟩
    rcases m with _ | m
    · simp
    · refine (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr ?_)
      linarith [hmul_ub (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
  have hKa : Tendsto (fun m : ℕ ↦ K / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htf : Tendsto (fun m ↦ f m / m) atTop (𝓝 ha.lim) := by
    simpa [a, add_div, sub_zero] using (ha.tendsto_lim ha_bdd).sub hKa
  have hlim : limUnder atTop (fun m ↦ f m / m) = ha.lim := htf.limUnder_eq
  have hglim : hg.lim = -ha.lim := tendsto_nhds_unique (hg.tendsto_lim hg_bdd)
    (by simpa [g, sub_div, zero_sub] using hKa.sub htf)
  refine ⟨hlim ▸ htf, fun m hm ↦ ?_⟩
  have h1 : ha.lim ≤ f m / m + K / m := by
    simpa [a, add_div] using ha.lim_le_div ha_bdd (n := m) (by omega)
  have h2 : f m / m - K / m ≤ ha.lim := by
    have := hg.lim_le_div hg_bdd (n := m) (by omega)
    rw [hglim] at this; simp only [g, sub_div] at this; linarith
  rw [hlim, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Every finite cylinder has strictly positive $\mu$-measure when both 1-cylinders are positive. -/
theorem wordCyl_real_pos_of_pos {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : ∀ b : Bool, 0 < μ (wordCyl [b])) (w : List Bool) : 0 < μ.real (wordCyl w) := by
  induction w with
  | nil => simp [Measure.real]
  | cons b ws ih =>
    have hb : 0 < μ.real (wordCyl [b]) := ENNReal.toReal_pos (hpos b).ne' (measure_ne_top μ _)
    have h1 := mul_pos (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hQB.1)) hb) ih
    simpa [List.singleton_append] using h1.trans_le (hQB.2 [b] ws).1

/-- Positivity of `tauSum μ p n` for any probability measure. -/
theorem tauSum_pos_of_pos_exp {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    (p : ℝ) (n : ℕ) : 0 < tauSum μ p n := by
  have hsum : ∑ w ∈ wordsOfLength n, μ.real (wordCyl w) = 1 := sum_real_wordCyl_eq_one μ n
  obtain ⟨w₀, hw₀, hw₀ne⟩ : ∃ w ∈ wordsOfLength n, μ.real (wordCyl w) ≠ 0 := by
    by_contra! h; have : ∑ w ∈ wordsOfLength n, μ.real (wordCyl w) = 0 := Finset.sum_eq_zero h
    linarith
  exact Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
    ⟨w₀, hw₀, Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg hw₀ne.symm) p⟩

/-- Quasi-Bernoulli two-sided power bounds on real quantities. -/
theorem rpow_quasiBernoulli_bounds {C x y z p : ℝ} (hC : 1 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hxy : C⁻¹ * x * y ≤ z ∧ z ≤ C * x * y)
    (hp : 0 < p ∨ (0 < x ∧ 0 < y ∧ 0 < z)) :
    C ^ (-|p|) * x ^ p * y ^ p ≤ z ^ p ∧ z ^ p ≤ C ^ |p| * x ^ p * y ^ p := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  rcases le_or_gt 0 p with hp0 | hpneg
  · rw [abs_of_nonneg hp0, Real.rpow_neg hCpos.le]
    refine ⟨?_, ?_⟩
    · calc (C ^ p)⁻¹ * x ^ p * y ^ p
        _ = (C⁻¹ * x * y) ^ p := by
          rw [← Real.inv_rpow hCpos.le, ← Real.mul_rpow (inv_nonneg.mpr hCpos.le) hx,
            ← Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hCpos.le) hx) hy]
        _ ≤ z ^ p := Real.rpow_le_rpow (by positivity) hxy.1 hp0
    · calc z ^ p ≤ (C * x * y) ^ p := Real.rpow_le_rpow hz hxy.2 hp0
        _ = C ^ p * x ^ p * y ^ p := by
          rw [Real.mul_rpow (mul_nonneg hCpos.le hx) hy, Real.mul_rpow hCpos.le hx]
  · have hxyz : 0 < x ∧ 0 < y ∧ 0 < z := hp.resolve_left (not_lt.mpr hpneg.le)
    rw [abs_of_neg hpneg, neg_neg]
    refine ⟨?_, ?_⟩
    · calc C ^ p * x ^ p * y ^ p
        _ = (C * x * y) ^ p := by
          rw [Real.mul_rpow (mul_nonneg hCpos.le hx) hy, Real.mul_rpow hCpos.le hx]
        _ ≤ z ^ p := Real.rpow_le_rpow_of_nonpos hxyz.2.2 hxy.2 hpneg.le
    · calc z ^ p
        _ ≤ (C⁻¹ * x * y) ^ p := Real.rpow_le_rpow_of_nonpos
            (mul_pos (mul_pos (inv_pos.mpr hCpos) hxyz.1) hxyz.2.1) hxy.1 hpneg.le
        _ = C ^ (-p) * x ^ p * y ^ p := by
          rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hCpos.le) hx) hy,
            Real.mul_rpow (inv_nonneg.mpr hCpos.le) hx, Real.inv_rpow hCpos.le,
            ← Real.rpow_neg hCpos.le]

/-- Sub/super-multiplicative bounds on `tauSum`. -/
theorem tauSum_mul_bounds {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) {p : ℝ}
    (hp : 0 < p ∨ ∀ b : Bool, 0 < μ (wordCyl [b])) (m n : ℕ) :
    C ^ (-|p|) * tauSum μ p m * tauSum μ p n ≤ tauSum μ p (m + n) ∧
      tauSum μ p (m + n) ≤ C ^ |p| * tauSum μ p m * tauSum μ p n := by
  simp only [tauSum_def, sum_wordsOfLength_add]
  have hterm : ∀ u ∈ wordsOfLength m, ∀ v ∈ wordsOfLength n,
      C ^ (-|p|) * μ.real (wordCyl u) ^ p * μ.real (wordCyl v) ^ p ≤
        μ.real (wordCyl (u ++ v)) ^ p ∧
      μ.real (wordCyl (u ++ v)) ^ p ≤
        C ^ |p| * μ.real (wordCyl u) ^ p * μ.real (wordCyl v) ^ p := fun u _ v _ ↦
    rpow_quasiBernoulli_bounds hQB.1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (hQB.2 u v) (hp.imp id fun hpos ↦ ⟨wordCyl_real_pos_of_pos hQB hpos u,
        wordCyl_real_pos_of_pos hQB hpos v, wordCyl_real_pos_of_pos hQB hpos (u ++ v)⟩)
  refine ⟨?_, ?_⟩
  · calc C ^ (-|p|) * (∑ u ∈ wordsOfLength m, μ.real (wordCyl u) ^ p) *
          (∑ v ∈ wordsOfLength n, μ.real (wordCyl v) ^ p)
      _ = ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n,
            C ^ (-|p|) * μ.real (wordCyl u) ^ p * μ.real (wordCyl v) ^ p := by
          rw [mul_assoc]
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
      _ ≤ ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, μ.real (wordCyl (u ++ v)) ^ p :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ (hterm u hu v hv).1
  · calc ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, μ.real (wordCyl (u ++ v)) ^ p
      _ ≤ ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n,
            C ^ |p| * μ.real (wordCyl u) ^ p * μ.real (wordCyl v) ^ p :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ (hterm u hu v hv).2
      _ = C ^ |p| * (∑ u ∈ wordsOfLength m, μ.real (wordCyl u) ^ p) *
            (∑ v ∈ wordsOfLength n, μ.real (wordCyl v) ^ p) := by
          rw [mul_assoc]
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]

/-- Base-2 logarithm expression for `tauPre`. -/
theorem tauPre_eq_logb_div (μ : Measure CantorSeq) (p : ℝ) (n : ℕ) :
    tauPre μ p n = Real.logb 2 (tauSum μ p n) / n := by
  rw [tauPre_def, Real.logb]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp [(Real.log_pos one_lt_two).ne', Nat.cast_ne_zero.mpr hn]

private lemma tendsto_and_bound_tauPre {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) {p : ℝ}
    (hp : 0 < p ∨ ∀ b : Bool, 0 < μ (wordCyl [b])) :
    Tendsto (tauPre μ p) atTop (𝓝 (tau μ p)) ∧
      ∀ n : ℕ, 1 ≤ n → |tau μ p - tauPre μ p n| ≤ |p| * Real.logb 2 C / n := by
  have hpos_sum : ∀ n, 0 < tauSum μ p n := fun n ↦ tauSum_pos_of_pos_exp p n
  have hCpos : 0 < C := zero_lt_one.trans_le hQB.1
  have hK : 0 ≤ |p| * Real.logb 2 C :=
    mul_nonneg (abs_nonneg p) (Real.logb_nonneg one_lt_two hQB.1)
  have hf : ∀ m n, Real.logb 2 (tauSum μ p m) + Real.logb 2 (tauSum μ p n) -
        |p| * Real.logb 2 C ≤ Real.logb 2 (tauSum μ p (m + n)) ∧
      Real.logb 2 (tauSum μ p (m + n)) ≤
        Real.logb 2 (tauSum μ p m) + Real.logb 2 (tauSum μ p n) + |p| * Real.logb 2 C := by
    intro m n
    have hb := tauSum_mul_bounds hQB hp m n
    have hCp1 := Real.rpow_pos_of_pos hCpos (-|p|)
    have hCp2 := Real.rpow_pos_of_pos hCpos |p|
    constructor
    · have h1 := (Real.logb_le_logb one_lt_two
        (mul_pos (mul_pos hCp1 (hpos_sum m)) (hpos_sum n)) (hpos_sum (m + n))).mpr hb.1
      rw [Real.logb_mul (mul_pos hCp1 (hpos_sum m)).ne' (hpos_sum n).ne',
        Real.logb_mul hCp1.ne' (hpos_sum m).ne', Real.logb_rpow_eq_mul_logb_of_pos hCpos] at h1
      linarith
    · have h2 := (Real.logb_le_logb one_lt_two (hpos_sum (m + n))
        (mul_pos (mul_pos hCp2 (hpos_sum m)) (hpos_sum n))).mpr hb.2
      rw [Real.logb_mul (mul_pos hCp2 (hpos_sum m)).ne' (hpos_sum n).ne',
        Real.logb_mul hCp2.ne' (hpos_sum m).ne', Real.logb_rpow_eq_mul_logb_of_pos hCpos] at h2
      linarith
  have hcongr : (fun m : ℕ ↦ Real.logb 2 (tauSum μ p m) / m) = tauPre μ p :=
    funext fun m ↦ (tauPre_eq_logb_div μ p m).symm
  have hres := almostAdditive_tendsto_and_bound hK hf
  rw [hcongr, ← tau_def] at hres
  simp only [← tauPre_eq_logb_div] at hres
  exact hres

/-- Convergence of $\tau_\mu(p, n)$ to $\tau_\mu(p)$ for $p > 0$. -/
theorem tendsto_tauPre {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) {p : ℝ} (hp : 0 < p) :
    Tendsto (tauPre μ p) atTop (𝓝 (tau μ p)) := (tendsto_and_bound_tauPre hQB (Or.inl hp)).1

/-- Convergence of $\tau_\mu(p, n)$ to $\tau_\mu(p)$ for all $p \in \mathbb{R}$ when both
length-1 cylinders have positive measure. -/
theorem tendsto_tauPre_of_pos {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : ∀ b : Bool, 0 < μ (wordCyl [b])) (p : ℝ) :
    Tendsto (tauPre μ p) atTop (𝓝 (tau μ p)) := (tendsto_and_bound_tauPre hQB (Or.inr hpos)).1

/-- Finite-level sandwich error bound $|\tau_\mu(p) - \tau_\mu(p, n)| \le |p| \log_2 C / n$. -/
theorem abs_tau_sub_tauPre_le {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    |tau μ p - tauPre μ p n| ≤ |p| * Real.logb 2 C / n :=
  (tendsto_and_bound_tauPre hQB (Or.inl hp)).2 n hn

/-- Finite-level sandwich error bound for arbitrary $p \in \mathbb{R}$ under positivity. -/
theorem abs_tau_sub_tauPre_le_of_pos {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : ∀ b : Bool, 0 < μ (wordCyl [b])) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |tau μ p - tauPre μ p n| ≤ |p| * Real.logb 2 C / n :=
  (tendsto_and_bound_tauPre hQB (Or.inr hpos)).2 n hn

/-- Normalization $\tau_\mu(1) = 0$ for every probability measure $\mu$. -/
@[simp]
theorem tau_one (μ : Measure CantorSeq) [IsProbabilityMeasure μ] : tau μ 1 = 0 := by
  have hpre : tauPre μ 1 = fun _ ↦ 0 := by
    ext n; simp [tauPre_def, tauSum_def, sum_real_wordCyl_eq_one μ n]
  rw [tau_def, hpre]
  exact (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

/-- Convexity of $\tau_\mu$ on $(0, \infty)$ for any quasi-Bernoulli probability measure. -/
theorem convexOn_tau {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) : ConvexOn ℝ (Set.Ioi 0) (tau μ) := by
  refine ⟨convex_Ioi 0, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hcomb : 0 < a * p + b * q := add_pos (mul_pos ha' hp) (mul_pos hb' hq)
  refine le_of_tendsto_of_tendsto (tendsto_tauPre hQB hcomb)
    (((tendsto_tauPre hQB hp).const_mul a).add ((tendsto_tauPre hQB hq).const_mul b))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  set A := tauSum μ p n
  set B := tauSum μ q n
  have hA : 0 < A := tauSum_pos_of_pos_exp p n
  have hB : 0 < B := tauSum_pos_of_pos_exp q n
  have hC : 0 < tauSum μ (a * p + b * q) n := tauSum_pos_of_pos_exp (a * p + b * q) n
  have hsum_le : tauSum μ (a * p + b * q) n / (A ^ a * B ^ b) ≤ 1 := by
    rw [tauSum_def, Finset.sum_div]
    calc ∑ w ∈ wordsOfLength n, μ.real (wordCyl w) ^ (a * p + b * q) / (A ^ a * B ^ b)
      _ ≤ ∑ w ∈ wordsOfLength n,
            (a * (μ.real (wordCyl w) ^ p / A) + b * (μ.real (wordCyl w) ^ q / B)) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hnn : 0 ≤ μ.real (wordCyl w) := ENNReal.toReal_nonneg
          rcases eq_or_lt_of_le hnn with hc0 | hcpos
          · rw [← hc0, Real.zero_rpow hcomb.ne', zero_div]; positivity
          · have h1 : μ.real (wordCyl w) ^ (a * p + b * q) / (A ^ a * B ^ b) =
                Real.exp (a * Real.log (μ.real (wordCyl w) ^ p / A) +
                  b * Real.log (μ.real (wordCyl w) ^ q / B)) := by
              have hApos := div_pos (Real.rpow_pos_of_pos hcpos p) hA
              have hBpos := div_pos (Real.rpow_pos_of_pos hcpos q) hB
              have ha_eq : Real.exp (a * Real.log (μ.real (wordCyl w) ^ p / A)) =
                  (μ.real (wordCyl w) ^ p / A) ^ a := by
                rw [mul_comm, ← Real.rpow_def_of_pos hApos]
              have hb_eq : Real.exp (b * Real.log (μ.real (wordCyl w) ^ q / B)) =
                  (μ.real (wordCyl w) ^ q / B) ^ b := by
                rw [mul_comm, ← Real.rpow_def_of_pos hBpos]
              rw [Real.exp_add, ha_eq, hb_eq, Real.div_rpow (Real.rpow_nonneg hcpos.le p) hA.le,
                Real.div_rpow (Real.rpow_nonneg hcpos.le q) hB.le,
                ← Real.rpow_mul hcpos.le, ← Real.rpow_mul hcpos.le]
              calc μ.real (wordCyl w) ^ (a * p + b * q) / (A ^ a * B ^ b)
                _ = (μ.real (wordCyl w) ^ (p * a) * μ.real (wordCyl w) ^ (q * b)) /
                      (A ^ a * B ^ b) := by rw [← Real.rpow_add hcpos]; ring_nf
                _ = μ.real (wordCyl w) ^ (p * a) / A ^ a *
                      (μ.real (wordCyl w) ^ (q * b) / B ^ b) := by ring
            rw [h1]
            have hconv := convexOn_exp.2
              (Set.mem_univ (Real.log (μ.real (wordCyl w) ^ p / A)))
              (Set.mem_univ (Real.log (μ.real (wordCyl w) ^ q / B))) ha hb hab
            simpa only [smul_eq_mul, Real.exp_log (div_pos (Real.rpow_pos_of_pos hcpos p) hA),
              Real.exp_log (div_pos (Real.rpow_pos_of_pos hcpos q) hB)] using hconv
      _ = a * (∑ w ∈ wordsOfLength n, μ.real (wordCyl w) ^ p / A) +
            b * (∑ w ∈ wordsOfLength n, μ.real (wordCyl w) ^ q / B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by
          rw [← Finset.sum_div, ← Finset.sum_div, ← tauSum_def, ← tauSum_def,
            div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab]
  have hlog : Real.log (tauSum μ (a * p + b * q) n) ≤ a * Real.log A + b * Real.log B := by
    have h1 := (Real.log_le_log_iff hC (mul_pos (Real.rpow_pos_of_pos hA a)
      (Real.rpow_pos_of_pos hB b))).mpr ((div_le_one (mul_pos (Real.rpow_pos_of_pos hA a)
        (Real.rpow_pos_of_pos hB b))).mp hsum_le)
    rwa [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
      Real.log_rpow hA, Real.log_rpow hB] at h1
  have hden : 0 < (n : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hn) (Real.log_pos one_lt_two)
  simp only [tauPre_def, smul_eq_mul, one_div]
  calc ((n : ℝ) * Real.log 2)⁻¹ * Real.log (tauSum μ (a * p + b * q) n)
    _ ≤ ((n : ℝ) * Real.log 2)⁻¹ * (a * Real.log A + b * Real.log B) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hden.le)
    _ = a * (((n : ℝ) * Real.log 2)⁻¹ * Real.log A) +
          b * (((n : ℝ) * Real.log 2)⁻¹ * Real.log B) := by ring

end QuasiBernoulliTau

/-! ### 2. Degenerate Quasi-Bernoulli Case -/

section DegenerateCase

private lemma wordCyl_eq_zero_of_mem_degenerate {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) {b₀ : Bool} (hb₀ : μ (wordCyl [b₀]) = 0)
    {w : List Bool} (hw : b₀ ∈ w) : μ (wordCyl w) = 0 := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hw
  have hreal0 : μ.real (wordCyl [b₀]) = 0 := by simp [Measure.real, hb₀]
  have h1 : μ.real (wordCyl (b₀ :: v)) = 0 :=
    le_antisymm (by simpa [hreal0] using (hQB.2 [b₀] v).2) ENNReal.toReal_nonneg
  have h2 : μ.real (wordCyl (u ++ b₀ :: v)) = 0 :=
    le_antisymm (by simpa [h1] using (hQB.2 u (b₀ :: v)).2) ENNReal.toReal_nonneg
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h2
  exact h2.resolve_right (measure_ne_top μ _)

/-- In the degenerate case where a 1-cylinder vanishes, $\tau_\mu(p) = 0$ for all $p > 0$. -/
theorem tau_eq_zero_of_degenerate {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hdeg : μ (wordCyl [false]) = 0 ∨ μ (wordCyl [true]) = 0) {p : ℝ} (hp : 0 < p) :
    tau μ p = 0 := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, μ (wordCyl [b₀]) = 0 :=
    hdeg.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  have hpre : ∀ n ≥ 1, tauPre μ p n = 0 := fun n _ ↦ by
    let wstar := List.replicate n (!b₀)
    have hwstar_mem : wstar ∈ wordsOfLength n := mem_wordsOfLength.mpr (by simp [wstar])
    have hother : ∀ w ∈ wordsOfLength n, w ≠ wstar → μ.real (wordCyl w) = 0 := fun w hw hne ↦ by
      have hmem : b₀ ∈ w := by
        by_contra hnot
        apply hne
        refine List.ext_getElem (by simpa [wstar] using mem_wordsOfLength.mp hw) fun i hi _ ↦ ?_
        have hwi : w[i] ≠ b₀ := fun heq ↦ hnot (heq ▸ List.getElem_mem hi)
        simp only [wstar, List.getElem_replicate]
        cases hb : b₀ <;> cases hw_i : w[i] <;> simp_all
      simp [Measure.real, wordCyl_eq_zero_of_mem_degenerate hQB hb₀ hmem]
    have hsum1 : μ.real (wordCyl wstar) = 1 := by
      have htot := sum_real_wordCyl_eq_one μ n
      rw [← Finset.add_sum_erase _ _ hwstar_mem, Finset.sum_eq_zero fun w hw ↦
        hother w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw), add_zero] at htot
      exact htot
    have hts : tauSum μ p n = 1 := by
      rw [tauSum_def, ← Finset.add_sum_erase _ _ hwstar_mem, hsum1, Real.one_rpow,
        Finset.sum_eq_zero fun w hw ↦ by
          rw [hother w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw),
            Real.zero_rpow hp.ne'], add_zero]
    simp [tauPre_def, hts]
  exact tendsto_nhds_unique (tendsto_tauPre hQB hp)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hpre n hn).symm⟩))

/-- Differentiability of $\tau_\mu$ at $p = 1$ with derivative $0$ in the degenerate case. -/
theorem hasDerivAt_tau_one_of_degenerate {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hdeg : μ (wordCyl [false]) = 0 ∨ μ (wordCyl [true]) = 0) : HasDerivAt (tau μ) 0 1 :=
  (hasDerivAt_const 1 (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds zero_lt_one] with p hp
        exact tau_eq_zero_of_degenerate hQB hdeg hp)

/-- In the degenerate case, $\mu$-almost every point has all cylinder measures equal to $1$. -/
theorem ae_forall_cantorCyl_eq_one_of_degenerate {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hdeg : μ (wordCyl [false]) = 0 ∨ μ (wordCyl [true]) = 0) :
    ∀ᵐ x ∂μ, ∀ n, μ (cantorCyl x n) = 1 := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, μ (wordCyl [b₀]) = 0 :=
    hdeg.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  let xstar : CantorSeq := ⟨fun _ ↦ !b₀⟩
  have hcoord_null : ∀ i : ℕ, μ ((fun x : CantorSeq ↦ x.toSeq i) ⁻¹' {b₀}) = 0 := fun i ↦ by
    have heq : (fun x : CantorSeq ↦ x.toSeq i) ⁻¹' {b₀} =
        ⋃ u ∈ wordsOfLength i, wordCyl (u ++ [b₀]) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ⟨List.ofFn (fun j : Fin i ↦ x.toSeq j.1),
        mem_wordsOfLength.mpr (by simp), mem_wordCyl_iff.mpr fun j ↦ ?_⟩,
        by rintro ⟨u, hu, hxu⟩
           simpa [mem_wordsOfLength.mp hu] using mem_wordCyl_iff.mp hxu ⟨u.length, by simp⟩⟩
      by_cases hj : j.1 < i
      · have hj' : j.1 < (List.ofFn (fun k : Fin i ↦ x.toSeq k.1)).length := by simp [hj]
        dsimp only [Fin.getElem_fin]
        rw [List.getElem_append_left hj']
        simp
      · have heq : j.1 = i := by have := j.2; simp at this; omega
        dsimp only [Fin.getElem_fin]
        rw [List.getElem_append_right (by simp [heq])]
        simp [heq, hx]
    rw [heq]
    exact (measure_biUnion_null_iff (wordsOfLength i).countable_toSet).mpr fun _ _ ↦
      wordCyl_eq_zero_of_mem_degenerate hQB hb₀ (by simp)
  have hcyl1 : ∀ n, μ (cantorCyl xstar n) = 1 := fun n ↦ by
    rw [cantorCyl_def, ← prob_compl_eq_zero_iff (measurableSet_wordCyl _), ← cantorCyl_def]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun i : Fin n ↦ hcoord_null i.1)
    simp only [mem_compl_iff, mem_cantorCyl_iff, not_forall] at hx
    obtain ⟨i, hi, hne⟩ := hx
    refine mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
    simp only [mem_preimage, mem_singleton_iff]
    have hxi : x.toSeq i ≠ !b₀ := hne
    cases hb : b₀ <;> cases hx_i : x.toSeq i <;> simp_all
  have hae : ∀ᵐ x ∂μ, x = xstar := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hcoord_null)
    have hne : ∃ i, x.toSeq i ≠ xstar.toSeq i := by
      by_contra! h; exact hx (CantorSeq.ext (funext h))
    obtain ⟨i, hi⟩ := hne
    refine mem_iUnion.mpr ⟨i, ?_⟩
    simp only [mem_preimage, mem_singleton_iff]
    have hi' : x.toSeq i ≠ !b₀ := hi
    cases hb : b₀ <;> cases hx_i : x.toSeq i <;> simp_all
  filter_upwards [hae] with x hx n; exact hx ▸ hcyl1 n

end DegenerateCase

end Papers.arxiv_1806_04636

end
