module

public import Mathlib.Analysis.Normed.Module.Completion
public import Papers.arxiv_1806_06060.LinearInterpolative

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Linear Summing and `(p, q)`-Dominated Operator Ideals

Formalizes the linear sequence gauges, general-exponent linear $p$-summing operators, Pietsch
$(r, p, q)$-summing operators (`Proposition 2`, Eq. (5)), unified two-measure Pietsch
separation, and $(p, q)$-dominated operators (`Proposition 3`, `main.tex:162-179`) from Section 2
(`main.tex:107-111` and `151-179`) of `main.tex` (`arXiv:1806.06060v1`) over a generic scalar field
`𝕜` (`[RCLike 𝕜]`).

## Main declarations

- `seqLpNorm`, `weakSeqLpNorm`, `weakSeqLpNorm_eq_linearDeltaNorm_zero`: finite $\ell_r$ and weak
  $\ell_p^w$ gauges across all $0 < r, p \le \infty$.
- `IsPSummingLinearWith`, `IsPSummingLinear`, `pSummingLinearNorm`, `isPSummingLinear_top`,
  `pSummingLinearNorm_top`, `isPSummingLinear_iff_summingENorm`,
  `pSummingLinearNorm_eq_summingENorm`, `isPSummingLinearWith_of_measure`: general-exponent linear
  $p$-summing operators $[\Pi_p, \pi_p]$ for $0 < p \le \infty$.
- `IsRPQSummingWith`, `IsRPQSumming`, `rpqSummingNorm`, `rpqSummingLinearIdeal`,
  `isRPQSumming_add`, `rpqSummingNorm_add_rpow_le`, `not_rpqSummingNorm_add_le_half`: Pietsch
  $(r, p, q)$-summing operators (`Proposition 2`, Eq. (5) `main.tex:151-160`).
- `linearDominated_seq_iff_measure`, `SeminormCopy`, `pairingSupSeminorm`, `seminormComplSpace`,
  `toSeminormComplL`: unified two-measure Pietsch separation for $0 < p, q$ and Banach completion.
- `IsPQDominated`, `pqDominatedNorm`, `isPQDominated_top_iff`, `pqDominatedNorm_top_eq`,
  `isPQDominated_top_left_iff`, `pqDominatedNorm_top_left_eq`, `isPQDominated_of_factor`,
  `pqDominated_iff_factor`, `not_pqDominated_literal_typo`: $(p, q)$-dominated operators
  (`Proposition 3`, `main.tex:162-179`) across all $0 < p, q \le \infty$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Finite $\ell_r$ and weak $\ell_p^w$ gauges for all $0 < r, p \le \infty$ -/

/-- Finite scalar $\ell_r$-quasi-norm for $0 < r \le \infty$. -/
def seqLpNorm (r : ℝ≥0∞) {α : Type*} [SeminormedAddCommGroup α] {m : ℕ} (u : Fin m → α) : ℝ :=
  if r = ∞ then ↑(Finset.univ.sup fun j : Fin m ↦ (⟨‖u j‖, norm_nonneg _⟩ : ℝ≥0))
  else (∑ j : Fin m, ‖u j‖ ^ r.toReal) ^ (1 / r.toReal)

/-- Explicit sum-of-powers formula for `seqLpNorm r` when `r ≠ ∞`. -/
theorem seqLpNorm_of_ne_top {r : ℝ≥0∞} (hr : r ≠ ∞) {α : Type*} [SeminormedAddCommGroup α]
    {m : ℕ} (u : Fin m → α) :
    seqLpNorm r u = (∑ j : Fin m, ‖u j‖ ^ r.toReal) ^ (1 / r.toReal) := by simp [seqLpNorm, hr]

/-- Explicit sum-of-powers formula for `seqLpNorm (ENNReal.ofReal r')` when `0 ≤ r'`. -/
theorem seqLpNorm_ofReal {r' : ℝ} (hr' : 0 ≤ r') {α : Type*} [SeminormedAddCommGroup α]
    {m : ℕ} (u : Fin m → α) :
    seqLpNorm (ENNReal.ofReal r') u = (∑ j : Fin m, ‖u j‖ ^ r') ^ (1 / r') := by
  simp [seqLpNorm, ENNReal.toReal_ofReal hr']

/-- Nonnegativity of `seqLpNorm r u`. -/
theorem seqLpNorm_nonneg (r : ℝ≥0∞) {α : Type*} [SeminormedAddCommGroup α] {m : ℕ}
    (u : Fin m → α) : 0 ≤ seqLpNorm r u := by
  unfold seqLpNorm; split_ifs; · exact NNReal.coe_nonneg _
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

/-- `seqLpNorm r 0 = 0` for every $0 < r \le \infty$. -/
theorem seqLpNorm_zero {r : ℝ≥0∞} (hr0 : 0 < r) {α : Type*} [SeminormedAddCommGroup α]
    (m : ℕ) : seqLpNorm r (0 : Fin m → α) = 0 := by
  unfold seqLpNorm; split_ifs with hr
  · exact NNReal.coe_eq_zero.2 <| (Finset.sup_eq_bot_iff
      (f := fun j : Fin m ↦ (⟨‖(0 : Fin m → α) j‖, norm_nonneg _⟩ : ℝ≥0)) Finset.univ).2
      fun _ _ ↦ Subtype.ext (by simp)
  · have hrp := ENNReal.toReal_pos hr0.ne' hr
    simp [Real.zero_rpow hrp.ne', Real.zero_rpow (inv_pos.2 hrp).ne']

/-- Coordinate bound `‖u j‖ ≤ seqLpNorm r u` for $0 < r \le \infty$. -/
theorem norm_le_seqLpNorm {r : ℝ≥0∞} (hr0 : 0 < r) {α : Type*} [SeminormedAddCommGroup α]
    {m : ℕ} (u : Fin m → α) (j : Fin m) : ‖u j‖ ≤ seqLpNorm r u := by
  unfold seqLpNorm; split_ifs with hr
  · exact_mod_cast Finset.le_sup
      (f := fun i : Fin m ↦ (⟨‖u i‖, norm_nonneg _⟩ : ℝ≥0)) (mem_univ j)
  · have hrp := ENNReal.toReal_pos hr0.ne' hr
    refine (Real.rpow_le_rpow (by positivity) (Finset.single_le_sum
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ j))
      (one_div_pos.2 hrp).le).trans_eq'
      (by rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hrp.ne', Real.rpow_one])

/-- Coordinate bound `|u j| ≤ seqLpNorm r u` for $0 < r \le \infty$. -/
theorem abs_le_seqLpNorm {r : ℝ≥0∞} (hr0 : 0 < r) {m : ℕ} (u : Fin m → ℝ) (j : Fin m) :
    |u j| ≤ seqLpNorm r u :=
  norm_le_seqLpNorm hr0 u j

/-- Supremum characterization of `seqLpNorm ∞ u ≤ C` for `0 ≤ C`. -/
theorem seqLpNorm_top_le_iff {m : ℕ} {C : ℝ} (hC : 0 ≤ C) {α : Type*} [SeminormedAddCommGroup α]
    (u : Fin m → α) : seqLpNorm ∞ u ≤ C ↔ ∀ j : Fin m, ‖u j‖ ≤ C := by
  refine ⟨fun h j ↦ (norm_le_seqLpNorm ENNReal.zero_lt_top u j).trans h, fun h ↦ ?_⟩
  simp only [seqLpNorm, ↓reduceIte]
  exact_mod_cast (Finset.sup_le fun j _ ↦ Subtype.mk_le_mk.2 (h j) :
    (Finset.univ.sup fun j : Fin m ↦ (⟨‖u j‖, norm_nonneg _⟩ : ℝ≥0)) ≤ ⟨C, hC⟩)

/-- Positive homogeneity `seqLpNorm r (c • u) = ‖c‖ * seqLpNorm r u` for $0 < r \le \infty$. -/
theorem seqLpNorm_smul {r : ℝ≥0∞} (hr0 : 0 < r) {𝕜 α : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup α] [NormedSpace 𝕜 α] {m : ℕ} (c : 𝕜) (u : Fin m → α) :
    seqLpNorm r (fun j ↦ c • u j) = ‖c‖ * seqLpNorm r u := by
  rcases eq_or_ne r ∞ with rfl | hr
  · refine le_antisymm ((seqLpNorm_top_le_iff (mul_nonneg (norm_nonneg c) (seqLpNorm_nonneg ∞ u))
      (fun j ↦ c • u j)).2 fun j ↦ ?_) ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_seqLpNorm ENNReal.zero_lt_top u j) (norm_nonneg c)
    rcases (norm_nonneg c).eq_or_lt with hc0 | hcpos
    · rw [← hc0, zero_mul]; exact seqLpNorm_nonneg _ _
    · exact (le_div_iff₀' hcpos).1 <| (seqLpNorm_top_le_iff
        (div_nonneg (seqLpNorm_nonneg _ _) hcpos.le) u).2 fun j ↦ (le_div_iff₀' hcpos).2 <|
          norm_smul c (u j) ▸ norm_le_seqLpNorm ENNReal.zero_lt_top (fun i ↦ c • u i) j
  · have hrp := ENNReal.toReal_pos hr0.ne' hr; simp only [seqLpNorm, hr, ↓reduceIte, norm_smul]
    rw [show ∑ j : Fin m, (‖c‖ * ‖u j‖) ^ r.toReal = ‖c‖ ^ r.toReal * ∑ j, ‖u j‖ ^ r.toReal by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (by positivity) (sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hrp.ne', Real.rpow_one]

/-- Lattice monotonicity of `seqLpNorm r` with respect to pointwise norms. -/
theorem seqLpNorm_mono_norm {r : ℝ≥0∞} (hr0 : 0 < r) {α β : Type*}
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup β] {m : ℕ}
    {u : Fin m → α} {v : Fin m → β} (h : ∀ j, ‖u j‖ ≤ ‖v j‖) :
    seqLpNorm r u ≤ seqLpNorm r v := by
  rcases eq_or_ne r ∞ with rfl | hr
  · exact (seqLpNorm_top_le_iff (seqLpNorm_nonneg ∞ v) u).2 fun j ↦
      (h j).trans (norm_le_seqLpNorm ENNReal.zero_lt_top v j)
  · have hrp := ENNReal.toReal_pos hr0.ne' hr; simp only [seqLpNorm, hr, ↓reduceIte]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h j) hrp.le)
      (one_div_pos.2 hrp).le

/-- Lattice monotonicity of `seqLpNorm r` with respect to pointwise absolute values. -/
theorem seqLpNorm_mono_abs {r : ℝ≥0∞} (hr0 : 0 < r) {m : ℕ} {u v : Fin m → ℝ}
    (h : ∀ j, |u j| ≤ |v j|) : seqLpNorm r u ≤ seqLpNorm r v :=
  seqLpNorm_mono_norm hr0 h

/-- Congruence of `seqLpNorm r` under pointwise norm equality. -/
theorem seqLpNorm_congr_norm {r : ℝ≥0∞} (hr0 : 0 < r) {α β : Type*}
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup β] {m : ℕ}
    {u : Fin m → α} {v : Fin m → β} (h : ∀ j, ‖u j‖ = ‖v j‖) :
    seqLpNorm r u = seqLpNorm r v :=
  le_antisymm (seqLpNorm_mono_norm hr0 fun j ↦ (h j).le)
    (seqLpNorm_mono_norm hr0 fun j ↦ (h j).ge)

/-- Evaluation of `seqLpNorm r` on a 1-element family. -/
theorem seqLpNorm_single {r : ℝ≥0∞} (hr0 : 0 < r) {α : Type*} [SeminormedAddCommGroup α]
    (c : α) : seqLpNorm r (fun _ : Fin 1 ↦ c) = ‖c‖ := by
  rcases eq_or_ne r ∞ with rfl | hr
  · exact le_antisymm ((seqLpNorm_top_le_iff (norm_nonneg c) _).2 fun _ ↦ le_rfl)
      (norm_le_seqLpNorm ENNReal.zero_lt_top (fun _ : Fin 1 ↦ c) 0)
  · simp [seqLpNorm, hr, ← Real.rpow_mul (norm_nonneg c),
      mul_inv_cancel₀ (ENNReal.toReal_pos hr0.ne' hr).ne']

/-- Agreement of `seqLpNorm r u` with `‖WithLp.toLp r u‖` for $1 \le r \le \infty$. -/
theorem seqLpNorm_eq_norm_toLp {r : ℝ≥0∞} (hr1 : 1 ≤ r) {α : Type*} [SeminormedAddCommGroup α]
    {m : ℕ} (u : Fin m → α) : seqLpNorm r u = ‖WithLp.toLp r u‖ := by
  have : Fact (1 ≤ r) := ⟨hr1⟩; rcases eq_or_ne r ∞ with rfl | hr
  · refine le_antisymm ((seqLpNorm_top_le_iff (norm_nonneg _) u).2 fun j ↦
        PiLp.norm_apply_le (WithLp.toLp ∞ u) j) ?_
    rw [PiLp.norm_eq_ciSup]; refine Real.iSup_le (fun j : Fin m ↦ ?_) (seqLpNorm_nonneg ∞ u)
    exact norm_le_seqLpNorm ENNReal.zero_lt_top u j
  · simp [seqLpNorm, hr, PiLp.norm_eq_sum (ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr)]

/-- Minkowski triangle inequality for `seqLpNorm r` when $1 \le r \le \infty$. -/
theorem seqLpNorm_add_le {r : ℝ≥0∞} (hr1 : 1 ≤ r) {α : Type*} [SeminormedAddCommGroup α]
    {m : ℕ} (u v : Fin m → α) : seqLpNorm r (u + v) ≤ seqLpNorm r u + seqLpNorm r v := by
  have : Fact (1 ≤ r) := ⟨hr1⟩; rw [seqLpNorm_eq_norm_toLp hr1, seqLpNorm_eq_norm_toLp hr1,
    seqLpNorm_eq_norm_toLp hr1, WithLp.toLp_add]; exact norm_add_le _ _

/-- $r$-triangle inequality for `seqLpNorm r` when $0 < r \le 1$. -/
theorem seqLpNorm_add_rpow_le {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r ≤ 1) {α : Type*}
    [SeminormedAddCommGroup α] {m : ℕ} (u v : Fin m → α) :
    seqLpNorm r (u + v) ^ r.toReal ≤ seqLpNorm r u ^ r.toReal + seqLpNorm r v ^ r.toReal := by
  have hr_top : r ≠ ∞ := (hr1.trans_lt ENNReal.one_lt_top).ne
  have hrp := ENNReal.toReal_pos hr0.ne' hr_top
  have hr_le : r.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr1
  have hpow (w : Fin m → α) : seqLpNorm r w ^ r.toReal = ∑ j : Fin m, ‖w j‖ ^ r.toReal := by
    simp only [seqLpNorm, hr_top, ↓reduceIte]
    rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity), one_div_mul_cancel hrp.ne',
      Real.rpow_one]
  rw [hpow, hpow, hpow, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
    hrp.le).trans (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hrp.le hr_le)

/-- Antitonicity `seqLpNorm r u ≤ seqLpNorm s u` in the exponent for $0 < s \le r \le \infty$. -/
theorem seqLpNorm_mono_exp {s r : ℝ≥0∞} (hs0 : 0 < s) (hsr : s ≤ r) {α : Type*}
    [SeminormedAddCommGroup α] {m : ℕ} (u : Fin m → α) : seqLpNorm r u ≤ seqLpNorm s u := by
  rcases eq_or_ne s ∞ with rfl | hs_top; · rw [top_le_iff.1 hsr]
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact (seqLpNorm_top_le_iff (seqLpNorm_nonneg s u) u).2 (norm_le_seqLpNorm hs0 u)
  have hr0 := hs0.trans_le hsr; have hsp := ENNReal.toReal_pos hs0.ne' hs_top
  have hrp := ENNReal.toReal_pos hr0.ne' hr_top; let M := seqLpNorm s u
  rcases (seqLpNorm_nonneg s u).eq_or_lt with hM0 | hMpos
  · have hu0 : ∀ j, ‖u j‖ = 0 := fun j ↦
      le_antisymm ((norm_le_seqLpNorm hs0 u j).trans_eq hM0.symm) (norm_nonneg _)
    calc seqLpNorm r u = seqLpNorm r (0 : Fin m → α) :=
          seqLpNorm_congr_norm hr0 fun j ↦ by simp [hu0 j]
      _ = 0 := seqLpNorm_zero hr0 m
      _ ≤ seqLpNorm s u := seqLpNorm_nonneg s u
  · have hM_pow : M ^ s.toReal = ∑ j : Fin m, ‖u j‖ ^ s.toReal := by
      dsimp [M]; simp only [seqLpNorm, hs_top, ↓reduceIte]
      rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity), one_div_mul_cancel hsp.ne',
        Real.rpow_one]
    have hsum : ∑ j : Fin m, (‖u j‖ / M) ^ r.toReal ≤ 1 := by
      calc ∑ j : Fin m, (‖u j‖ / M) ^ r.toReal
        _ ≤ ∑ j : Fin m, (‖u j‖ / M) ^ s.toReal := Finset.sum_le_sum fun j _ ↦ by
            rcases (norm_nonneg (u j)).eq_or_lt with huj | huj
            · simp [← huj, Real.zero_rpow hrp.ne', Real.zero_rpow hsp.ne']
            · exact Real.rpow_le_rpow_of_exponent_ge (div_pos huj hMpos)
                ((div_le_one hMpos).2 (norm_le_seqLpNorm hs0 u j))
                (ENNReal.toReal_mono hr_top hsr)
        _ = (∑ j : Fin m, ‖u j‖ ^ s.toReal) / M ^ s.toReal := by
            rw [Finset.sum_div]
            exact sum_congr rfl fun j _ ↦ Real.div_rpow (norm_nonneg (u j)) hMpos.le s.toReal
        _ = 1 := by rw [← hM_pow, div_self (Real.rpow_pos_of_pos hMpos s.toReal).ne']
    rw [seqLpNorm_of_ne_top hr_top, one_div,
      Real.rpow_inv_le_iff_of_pos (sum_nonneg fun _ _ ↦ by positivity) hMpos.le hrp]
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hMpos.le r.toReal)
    rw [one_mul, Finset.sum_mul] at hmul
    exact (le_of_eq <| sum_congr rfl fun j _ ↦ by rw [Real.div_rpow (norm_nonneg _) hMpos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hMpos _).ne']).trans hmul

private lemma seqLpNorm_mul_le_top_left {r q : ℝ≥0∞} (hq0 : 0 < q) (hqr : q ≤ r) {m : ℕ}
    (u v : Fin m → ℝ) : seqLpNorm r (fun j ↦ u j * v j) ≤ seqLpNorm ∞ u * seqLpNorm q v :=
  (seqLpNorm_mono_exp hq0 hqr _).trans <|
    (seqLpNorm_mono_norm hq0 (v := fun j ↦ seqLpNorm ∞ u • v j) fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (seqLpNorm_nonneg ∞ u)]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_le_seqLpNorm ENNReal.zero_lt_top u j)
        (abs_nonneg _)).trans_eq
      (by rw [seqLpNorm_smul hq0, Real.norm_eq_abs, abs_of_nonneg (seqLpNorm_nonneg ∞ u)])

private lemma seqLpNorm_mul_le_real {r p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q)
    (hrel : r⁻¹ ≤ p⁻¹ + q⁻¹) {m : ℕ} (u v : Fin m → ℝ) :
    seqLpNorm r (fun j ↦ u j * v j) ≤ seqLpNorm p u * seqLpNorm q v := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact seqLpNorm_mul_le_top_left hq0 (ENNReal.inv_le_inv.1 (by simpa using hrel)) u v
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simpa [mul_comm] using
      seqLpNorm_mul_le_top_left hp0 (ENNReal.inv_le_inv.1 (by simpa using hrel)) v u
  set s : ℝ≥0∞ := (p⁻¹ + q⁻¹)⁻¹; have hp_inv := ENNReal.inv_ne_top.2 hp0.ne'
  have hq_inv := ENNReal.inv_ne_top.2 hq0.ne'
  have hs0 : s ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hp_inv, hq_inv⟩)
  have hs_top : s ≠ ∞ := ENNReal.inv_ne_top.2 (lt_of_lt_of_le (ENNReal.inv_pos.2 hp_top)
    le_self_add).ne'
  refine (seqLpNorm_mono_exp (pos_iff_ne_zero.2 hs0)
    (ENNReal.inv_le_inv.1 (by simpa [s] using hrel)) _).trans ?_
  have hpp := ENNReal.toReal_pos hp0.ne' hp_top; have hqp := ENNReal.toReal_pos hq0.ne' hq_top
  have hsp := ENNReal.toReal_pos hs0 hs_top
  have hs_inv : 1 / s.toReal = 1 / p.toReal + 1 / q.toReal := by
    simpa [ENNReal.toReal_inv, one_div] using (by
      rw [show s⁻¹ = p⁻¹ + q⁻¹ by simp [s], ENNReal.toReal_add hp_inv hq_inv] :
        s⁻¹.toReal = p⁻¹.toReal + q⁻¹.toReal)
  have hconj : (p.toReal / s.toReal).HolderConjugate (q.toReal / s.toReal) :=
    Real.holderConjugate_iff.2 ⟨by
      rw [lt_div_iff₀ hsp, one_mul]
      exact (one_div_lt_one_div hpp hsp).1 (by rw [hs_inv]; linarith [one_div_pos.2 hqp]), by
      have h1 := congrArg (s.toReal * ·) hs_inv; field_simp [hpp.ne', hqp.ne', hsp.ne'] at h1 ⊢
      linarith⟩
  have hH := Real.inner_le_Lp_mul_Lq Finset.univ (fun j : Fin m ↦ |u j| ^ s.toReal)
    (fun j : Fin m ↦ |v j| ^ s.toReal) hconj
  have hpow {e : ℝ≥0∞} (he_top : e ≠ ∞) (w : Fin m → ℝ) :
      (∑ j : Fin m, |(|w j| ^ s.toReal)| ^ (e.toReal / s.toReal)) ^ (1 / (e.toReal / s.toReal)) =
        seqLpNorm e w ^ s.toReal := by
    simp only [seqLpNorm, he_top, ↓reduceIte, Real.norm_eq_abs]
    rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity), one_div_div, one_div_mul_eq_div]
    congr 1; exact sum_congr rfl fun j _ ↦ by
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hsp.ne']
  rw [show ∑ j : Fin m, |u j| ^ s.toReal * |v j| ^ s.toReal = ∑ j, |u j * v j| ^ s.toReal from
      sum_congr rfl fun _ _ ↦ by rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)],
    hpow hp_top u, hpow hq_top v, ← Real.mul_rpow (seqLpNorm_nonneg p u) (seqLpNorm_nonneg q v)]
    at hH
  rw [seqLpNorm_of_ne_top hs_top]
  simp_rw [Real.norm_eq_abs]
  rwa [one_div, Real.rpow_inv_le_iff_of_pos
    (sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg (seqLpNorm_nonneg p u) (seqLpNorm_nonneg q v))
    hsp]

/-- Generalized Hölder inequality for `seqLpNorm` when $r^{-1} \le p^{-1} + q^{-1}$. -/
theorem seqLpNorm_mul_le {r p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q) (hrel : r⁻¹ ≤ p⁻¹ + q⁻¹)
    {β : Type*} [SeminormedRing β] {m : ℕ} (u v : Fin m → β) :
    seqLpNorm r (fun j ↦ u j * v j) ≤ seqLpNorm p u * seqLpNorm q v := by
  have hr0 : 0 < r := ENNReal.inv_lt_top.1 <| hrel.trans_lt <|
    ENNReal.add_lt_top.2 ⟨ENNReal.inv_lt_top.2 hp0, ENNReal.inv_lt_top.2 hq0⟩
  refine (seqLpNorm_mono_norm hr0 (v := fun j ↦ ‖u j‖ * ‖v j‖) fun j ↦ ?_).trans
    ((seqLpNorm_mul_le_real hp0 hq0 hrel _ _).trans_eq ?_)
  · simpa [Real.norm_eq_abs, abs_mul, abs_norm] using norm_mul_le (u j) (v j)
  · congr 1 <;> exact seqLpNorm_congr_norm (by assumption) fun j ↦ norm_norm _

/-- Weak $\ell_p^w$-quasi-norm $\sup_{\|x^*\| \le 1} \|(\langle x_j, x^* \rangle)_j\|_{\ell_p}$. -/
def weakSeqLpNorm (p : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {m : ℕ}
    (x : Fin m → E) : ℝ :=
  sSup {v : ℝ | ∃ φ : StrongDual 𝕜 E, ‖φ‖ ≤ 1 ∧ v = seqLpNorm p (fun j ↦ φ (x j))}

/-- Nonnegativity of `weakSeqLpNorm p x`. -/
theorem weakSeqLpNorm_nonneg (p : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {m : ℕ}
    (x : Fin m → E) : 0 ≤ weakSeqLpNorm p x :=
  Real.sSup_nonneg fun _ ⟨_, _, hv⟩ ↦ hv ▸ seqLpNorm_nonneg p _

private lemma weakSeqLpNorm_bddAbove {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) :
    BddAbove {v : ℝ | ∃ φ : StrongDual 𝕜 E, ‖φ‖ ≤ 1 ∧ v = seqLpNorm p (fun j ↦ φ (x j))} :=
  ⟨seqLpNorm p (fun j ↦ ‖x j‖), fun _ ⟨φ, hφ, hv⟩ ↦ hv ▸ seqLpNorm_mono_norm hp0 fun j ↦ by
    rw [Real.norm_eq_abs, abs_norm]; simpa only [one_mul] using φ.le_of_opNorm_le hφ (x j)⟩

/-- Dual-unit-ball evaluation bound against `weakSeqLpNorm p x`. -/
theorem le_weakSeqLpNorm {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜}
    {m : ℕ} (x : Fin m → E) {φ : StrongDual 𝕜 E} (hφ : ‖φ‖ ≤ 1) :
    seqLpNorm p (fun j ↦ φ (x j)) ≤ weakSeqLpNorm p x :=
  le_csSup (weakSeqLpNorm_bddAbove hp0 x) ⟨φ, hφ, rfl⟩

/-- Upper-bound characterization of `weakSeqLpNorm p x ≤ C` for $0 < p \le \infty$. -/
theorem weakSeqLpNorm_le_iff {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜}
    {m : ℕ} (x : Fin m → E) {C : ℝ} : weakSeqLpNorm p x ≤ C ↔
      ∀ φ : StrongDual 𝕜 E, ‖φ‖ ≤ 1 → seqLpNorm p (fun j ↦ φ (x j)) ≤ C :=
  ⟨fun h _ hφ ↦ (le_weakSeqLpNorm hp0 x hφ).trans h, fun h ↦
    csSup_le ⟨_, (0 : StrongDual 𝕜 E), norm_zero.le.trans zero_le_one, rfl⟩
      fun _ ⟨φ, hφ, hv⟩ ↦ hv ▸ h φ hφ⟩

/-- Homogeneous dual evaluation bound `seqLpNorm p (a ∘ x) ≤ ‖a‖ * weakSeqLpNorm p x`. -/
theorem seqLpNorm_eval_le_weakSeqLpNorm {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) (a : StrongDual 𝕜 E) :
    seqLpNorm p (fun j ↦ a (x j)) ≤ ‖a‖ * weakSeqLpNorm p x := by
  rcases (norm_nonneg a).eq_or_lt with ha0 | hapos
  · rw [norm_le_zero_iff.1 ha0.ge, norm_zero, zero_mul]; exact (seqLpNorm_zero hp0 m).le
  · have h1 := le_weakSeqLpNorm hp0 x (φ := (RCLike.ofReal ‖a‖⁻¹ : 𝕜) • a) (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hapos), inv_mul_cancel₀ hapos.ne'])
    rwa [show seqLpNorm p (fun j ↦ ((RCLike.ofReal ‖a‖⁻¹ : 𝕜) • a) (x j)) =
        ‖a‖⁻¹ * seqLpNorm p (fun j ↦ a (x j)) by
      simpa [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hapos)] using
        seqLpNorm_smul hp0 (RCLike.ofReal ‖a‖⁻¹ : 𝕜) (fun j ↦ a (x j)),
      inv_mul_le_iff₀ hapos] at h1

/-- Bounded linear operators contract `weakSeqLpNorm p` up to `‖A‖`. -/
theorem weakSeqLpNorm_comp_le {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E₀ E : BanachSpace 𝕜} (A : E₀ →L[𝕜] E) {m : ℕ} (x : Fin m → E₀) :
    weakSeqLpNorm p (A ∘ x) ≤ ‖A‖ * weakSeqLpNorm p x :=
  (weakSeqLpNorm_le_iff hp0 _).2 fun φ hφ ↦ (seqLpNorm_eval_le_weakSeqLpNorm hp0 x (φ.comp A)).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le φ A).trans
      (mul_le_of_le_one_left (norm_nonneg A) hφ)) (weakSeqLpNorm_nonneg p x))

/-- Singleton bound `weakSeqLpNorm p (fun _ : Fin 1 ↦ x₀) ≤ ‖x₀‖` for $0 < p \le \infty$. -/
theorem weakSeqLpNorm_single_le {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E : BanachSpace 𝕜} (x₀ : E) : weakSeqLpNorm p (fun _ : Fin 1 ↦ x₀) ≤ ‖x₀‖ :=
  (weakSeqLpNorm_le_iff hp0 _).2 fun φ hφ ↦ by
    rw [seqLpNorm_single hp0]; simpa only [one_mul] using φ.le_of_opNorm_le hφ x₀

/-- Hahn–Banach coordinate bound `‖x j‖ ≤ weakSeqLpNorm ∞ x`. -/
theorem norm_le_weakSeqLpNorm_top {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {m : ℕ}
    (x : Fin m → E) (j : Fin m) : ‖x j‖ ≤ weakSeqLpNorm ∞ x := by
  by_cases hxj : x j = 0; · rw [hxj, norm_zero]; exact weakSeqLpNorm_nonneg ∞ x
  obtain ⟨φ, hφ_norm, hφ_app⟩ := exists_dual_vector 𝕜 (x j) (norm_ne_zero_iff.2 hxj)
  have happ : ‖φ (x j)‖ = ‖x j‖ := by
    rw [hφ_app, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  exact (happ ▸ norm_le_seqLpNorm ENNReal.zero_lt_top (fun i ↦ φ (x i)) j).trans
    (le_weakSeqLpNorm ENNReal.zero_lt_top x hφ_norm.le)

private lemma weakSeqLpNorm_eq_weakLpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {𝕜 : Type} [RCLike 𝕜]
    {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) :
    weakSeqLpNorm p x = TauCeti.weakLpNorm (𝕜 := 𝕜) p x := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  refine le_antisymm ((weakSeqLpNorm_le_iff hp0 x).2 fun φ hφ ↦ ?_)
    ((TauCeti.weakLpNorm_le_iff p x (weakSeqLpNorm_nonneg p x)).2 fun φ ↦ ?_)
  · rw [seqLpNorm_eq_norm_toLp hp1]; exact (TauCeti.norm_eval_le_weakLpNorm p x φ).trans
      (mul_le_of_le_one_right (apply_nonneg _ _) hφ)
  · rw [← seqLpNorm_eq_norm_toLp hp1, mul_comm]; exact seqLpNorm_eval_le_weakSeqLpNorm hp0 x φ

/-- Agreement of `weakSeqLpNorm p x` with `linearDeltaNorm p.toReal 0 x` for $0 < p < \infty$. -/
theorem weakSeqLpNorm_eq_linearDeltaNorm_zero {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {m : ℕ} (x : Fin m → E) :
    weakSeqLpNorm p x = linearDeltaNorm p.toReal 0 x := by
  have hpp := ENNReal.toReal_pos hp0.ne' hp_top
  exact le_antisymm ((weakSeqLpNorm_le_iff hp0 x).2 fun φ hφ ↦ by
      simpa [seqLpNorm, hp_top] using le_linearDeltaNorm hpp.le zero_le_one x (.ofStrongDual φ hφ))
    ((linearDeltaNorm_le_iff hpp.le zero_le_one x).2 fun ξ ↦ by
      simpa [seqLpNorm, hp_top] using le_weakSeqLpNorm hp0 x ξ.norm_le_one)

/-! ### 2. General-exponent linear $p$-summing operators ($0 < p \le \infty$, `main.tex:107-111`) -/

/-- Pietsch's linear $p$-summing inequality
(Eq. (2) `main.tex:107-111`). -/
def IsPSummingLinearWith (p : ℝ≥0∞) (C : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (x : Fin m → E), seqLpNorm p (fun j ↦ ‖T (x j)‖) ≤ C * weakSeqLpNorm p x

/-- Membership predicate for $\Pi_p(E, F)$ across all $0 < p \le \infty$ (`main.tex:107-111`). -/
def IsPSummingLinear (p : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  ∃ C, IsPSummingLinearWith p C T

/-- Linear $p$-summing quasi-norm $\pi_p(T)$ across all $0 < p \le \infty$ (`main.tex:111`). -/
def pSummingLinearNorm (p : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : ℝ :=
  sInf {C : ℝ | IsPSummingLinearWith p C T}

/-- Attainment of the infimum in `pSummingLinearNorm p T`. -/
theorem isPSummingLinearWith_pSummingLinearNorm {p : ℝ≥0∞} {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : IsPSummingLinear p T) :
    IsPSummingLinearWith p (pSummingLinearNorm p T) T := by
  refine ⟨Real.sInf_nonneg fun _ hC ↦ hC.1, fun m x ↦ ?_⟩
  rcases (weakSeqLpNorm_nonneg p x).eq_or_lt with hW0 | hWpos
  · obtain ⟨C₀, hC₀⟩ := hT; have h := hC₀.2 m x; rw [← hW0, mul_zero] at h ⊢; exact h
  · rw [← div_le_iff₀ hWpos]; exact le_csInf hT fun _ hC ↦ (div_le_iff₀ hWpos).2 (hC.2 m x)

/-- Characterization `pSummingLinearNorm p T ≤ C ↔ IsPSummingLinearWith p C T` when `T ∈ Π_p`. -/
theorem pSummingLinearNorm_le_iff {p : ℝ≥0∞} {C : ℝ} {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    {T : E →L[𝕜] F} (hT : IsPSummingLinear p T) :
    pSummingLinearNorm p T ≤ C ↔ IsPSummingLinearWith p C T :=
  ⟨fun h ↦ let hw := isPSummingLinearWith_pSummingLinearNorm hT
    ⟨hw.1.trans h, fun m x ↦ (hw.2 m x).trans (mul_le_mul_of_nonneg_right h
      (weakSeqLpNorm_nonneg p x))⟩, fun h ↦ csInf_le ⟨0, fun _ hC ↦ hC.1⟩ h⟩

/-- Operator-norm bound `‖T‖ ≤ pSummingLinearNorm p T` for all $0 < p \le \infty$. -/
theorem norm_le_pSummingLinearNorm {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : IsPSummingLinear p T) :
    ‖T‖ ≤ pSummingLinearNorm p T := by
  have hw := isPSummingLinearWith_pSummingLinearNorm hT; refine T.opNorm_le_bound hw.1 fun x ↦ ?_
  have h1 := hw.2 1 (fun _ ↦ x); rw [seqLpNorm_single hp0, norm_norm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (weakSeqLpNorm_single_le hp0 x) hw.1)

/-- At $p = \infty$, every bounded linear operator satisfies `IsPSummingLinearWith ∞ ‖T‖ T`. -/
theorem isPSummingLinearWith_top_norm {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : IsPSummingLinearWith ∞ ‖T‖ T :=
  ⟨norm_nonneg T, fun _ x ↦ (seqLpNorm_top_le_iff (mul_nonneg (norm_nonneg T)
    (weakSeqLpNorm_nonneg ∞ x)) _).2 fun j ↦ (norm_norm (T (x j))).le.trans <|
      (T.le_opNorm (x j)).trans (mul_le_mul_of_nonneg_left (norm_le_weakSeqLpNorm_top x j)
        (norm_nonneg T))⟩

/-- Every bounded linear operator is $\infty$-summing (`Π_∞(E, F) = L(E, F)`). -/
theorem isPSummingLinear_top {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsPSummingLinear ∞ T :=
  ⟨‖T‖, isPSummingLinearWith_top_norm T⟩

/-- Exact equality `pSummingLinearNorm ∞ T = ‖T‖` at $p = \infty$. -/
theorem pSummingLinearNorm_top {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    pSummingLinearNorm ∞ T = ‖T‖ :=
  le_antisymm ((pSummingLinearNorm_le_iff (isPSummingLinear_top T)).2 (isPSummingLinearWith_top_norm
    T)) (norm_le_pSummingLinearNorm ENNReal.zero_lt_top (isPSummingLinear_top T))

private lemma isPSummingLinearWith_iff_summingENorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {C : ℝ}
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsPSummingLinearWith p C T ↔ 0 ≤ C ∧ T.summingENorm p ≤ ENNReal.ofReal C := by
  have hp1 : 1 ≤ p := Fact.out; refine and_congr_right fun hC ↦ ?_
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff hC]; refine forall₂_congr fun m x ↦ ?_
  rw [← weakSeqLpNorm_eq_weakLpNorm p x, seqLpNorm_eq_norm_toLp hp1]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp [PiLp.norm_eq_ciSup]
  · simp [PiLp.norm_eq_sum (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top)]

/-- Equivalence `IsPSummingLinear p T ↔ T.summingENorm p ≠ ∞` for $1 \le p \le \infty$. -/
theorem isPSummingLinear_iff_summingENorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : IsPSummingLinear p T ↔ T.summingENorm p ≠ ∞ := by
  simp only [IsPSummingLinear, isPSummingLinearWith_iff_summingENorm_le p T]
  exact ⟨fun ⟨_, _, hle⟩ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle,
    fun hne ↦ ⟨(T.summingENorm p).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hne).ge⟩⟩

/-- Equality `pSummingLinearNorm p T = (T.summingENorm p).toReal` for $1 \le p \le \infty$. -/
theorem pSummingLinearNorm_eq_summingENorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : T.summingENorm p ≠ ∞) :
    pSummingLinearNorm p T = (T.summingENorm p).toReal := by
  simp only [pSummingLinearNorm, isPSummingLinearWith_iff_summingENorm_le p T]
  refine le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal hT).ge⟩)
    (le_csInf ⟨(T.summingENorm p).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hT).ge⟩ ?_)
  rintro C ⟨hC, hle⟩; simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono (by simp) hle

/-- Probability-measure domination on `DualUnitBall E` implies `IsPSummingLinearWith p C T`. -/
theorem isPSummingLinearWith_of_measure {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞) {C : ℝ}
    (hC : 0 ≤ C) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (μ : Measure (DualUnitBall E)) [IsProbabilityMeasure μ]
    (hdom : ∀ x : E, ‖T x‖ ≤ C * (∫ a : DualUnitBall E, ‖a x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)) :
    IsPSummingLinearWith p C T := by
  have hpp := ENNReal.toReal_pos hp0.ne' hp_top; refine ⟨hC, fun m x ↦ ?_⟩
  set W := weakSeqLpNorm p x; have hW : 0 ≤ W := weakSeqLpNorm_nonneg p x
  have hint (j : Fin m) : Integrable (fun a : DualUnitBall E ↦ ‖a (x j)‖ ^ p.toReal) μ :=
    (evalDualRpow (x j) hpp.le).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [seqLpNorm_of_ne_top hp_top, one_div,
    Real.rpow_inv_le_iff_of_pos (sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hC hW) hpp]
  calc ∑ j : Fin m, ‖‖T (x j)‖‖ ^ p.toReal
    _ ≤ ∑ j : Fin m, C ^ p.toReal * ∫ a : DualUnitBall E, ‖a (x j)‖ ^ p.toReal ∂μ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, abs_norm]
          exact (Real.le_mul_rpow_one_div_iff (norm_nonneg _) hC
            (integral_nonneg fun _ ↦ by positivity) hpp).1 (hdom (x j))
    _ = C ^ p.toReal * ∫ a : DualUnitBall E, ∑ j : Fin m, ‖a (x j)‖ ^ p.toReal ∂μ := by
        rw [← Finset.mul_sum, integral_finsetSum univ fun j _ ↦ hint j]
    _ ≤ C ^ p.toReal * ∫ _ : DualUnitBall E, W ^ p.toReal ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum univ fun j _ ↦ hint j)
          (integrable_const (W ^ p.toReal)) fun a ↦ by
            have ha := le_weakSeqLpNorm hp0 x a.norm_le_one; change seqLpNorm p _ ≤ W at ha
            rwa [seqLpNorm_of_ne_top hp_top, one_div, Real.rpow_inv_le_iff_of_pos
              (sum_nonneg fun _ _ ↦ by positivity) hW hpp] at ha) (by positivity)
    _ = (C * W) ^ p.toReal := by simp [Real.mul_rpow hC hW]

/-! ### 3. Pietsch $(r, p, q)$-summing operators and Proposition 2 (`main.tex:151-160`) -/

/-- Pietsch's $(r, p, q)$-summing inequality (Eq. (5) `main.tex:151-155`). -/
@[expose]
def IsRPQSummingWith (r p q : ℝ≥0∞) (C : ℝ) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (x : Fin m → E) (b : Fin m → StrongDual 𝕜 F),
    seqLpNorm r (fun j ↦ b j (T (x j))) ≤ C * weakSeqLpNorm p x * weakSeqLpNorm (E := F.dual) q b

/-- Membership predicate for $\mathfrak{P}_{(r, p, q)}(E, F)$ (`main.tex:151-155`,
Eq. (5)). -/
@[expose]
def IsRPQSumming (r p q : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : Prop :=
  ∃ C, IsRPQSummingWith r p q C T

/-- Pietsch's $(r, p, q)$-summing quasi-norm $\mathbf{P}_{(r, p, q)}(T)$ (`main.tex:155`,
Eq. (5)). -/
@[expose]
def rpqSummingNorm (r p q : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : ℝ :=
  sInf {C : ℝ | IsRPQSummingWith r p q C T}

/-- Definitional unfolding of `rpqSummingNorm`. -/
theorem rpqSummingNorm_def (r p q : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : rpqSummingNorm r p q T = sInf {C : ℝ | IsRPQSummingWith r p q C T} := rfl

/-- Attainment of the infimum in `rpqSummingNorm r p q T`. -/
theorem isRPQSummingWith_rpqSummingNorm {r p q : ℝ≥0∞} {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : IsRPQSumming r p q T) :
    IsRPQSummingWith r p q (rpqSummingNorm r p q T) T := by
  refine ⟨Real.sInf_nonneg fun _ hC ↦ hC.1, fun m x b ↦ ?_⟩
  have hW : 0 ≤ weakSeqLpNorm p x * weakSeqLpNorm (E := F.dual) q b :=
    mul_nonneg (weakSeqLpNorm_nonneg p x) (weakSeqLpNorm_nonneg (E := F.dual) q b)
  rcases hW.eq_or_lt with hW0 | hWpos
  · obtain ⟨C₀, hC₀⟩ := hT; have h := hC₀.2 m x b
    rw [mul_assoc, ← hW0, mul_zero] at h ⊢; exact h
  · rw [mul_assoc, ← div_le_iff₀ hWpos]
    exact le_csInf hT fun _ hC ↦ (div_le_iff₀ hWpos).2 (by simpa [mul_assoc] using hC.2 m x b)

/-- Characterization `rpqSummingNorm r p q T ≤ C ↔ IsRPQSummingWith r p q C T` when `hT` holds. -/
theorem rpqSummingNorm_le_iff {r p q : ℝ≥0∞} {C : ℝ} {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    {T : E →L[𝕜] F} (hT : IsRPQSumming r p q T) :
    rpqSummingNorm r p q T ≤ C ↔ IsRPQSummingWith r p q C T :=
  ⟨fun h ↦ let hw := isRPQSummingWith_rpqSummingNorm hT
    ⟨hw.1.trans h, fun m x b ↦ (hw.2 m x b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (weakSeqLpNorm_nonneg p x))
      (weakSeqLpNorm_nonneg (E := F.dual) q b))⟩, fun h ↦ csInf_le ⟨0, fun _ hC ↦ hC.1⟩ h⟩

/-- Operator-norm bound `‖T‖ ≤ rpqSummingNorm r p q T` for $0 < r, p, q \le \infty$. -/
theorem norm_le_rpqSummingNorm {r p q : ℝ≥0∞} (hr0 : 0 < r) (hp0 : 0 < p) (hq0 : 0 < q)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : IsRPQSumming r p q T) :
    ‖T‖ ≤ rpqSummingNorm r p q T := by
  have hw := isRPQSummingWith_rpqSummingNorm hT; refine T.opNorm_le_bound hw.1 fun x ↦ ?_
  by_cases hTx : T x = 0; · rw [hTx, norm_zero]; exact mul_nonneg hw.1 (norm_nonneg x)
  obtain ⟨b, hb_norm, hb_app⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.2 hTx)
  have hb' : ‖b (T x)‖ = ‖T x‖ := by
    rw [hb_app, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have h1 := hw.2 1 (fun _ ↦ x) (fun _ ↦ b); rw [seqLpNorm_single hr0, hb'] at h1
  exact h1.trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left (weakSeqLpNorm_single_le hp0 x) hw.1)
      ((weakSeqLpNorm_single_le (E := F.dual) hq0 b).trans_eq hb_norm)
      (weakSeqLpNorm_nonneg (E := F.dual) q _) (mul_nonneg hw.1 (norm_nonneg x))).trans_eq
      (mul_one _)

/-- Rank-one bound `IsRPQSummingWith r p q (‖a‖ * ‖e‖) (a.smulRight e)`. -/
theorem isRPQSummingWith_rankOne {r p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q)
    (hrel : r⁻¹ ≤ p⁻¹ + q⁻¹) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (a : StrongDual 𝕜 E) (e : F) :
    IsRPQSummingWith r p q (‖a‖ * ‖e‖) (a.smulRight e) := by
  let ê : StrongDual 𝕜 F.dual := NormedSpace.inclusionInDoubleDualLi 𝕜 e
  refine ⟨by positivity, fun m x b ↦ ?_⟩
  rw [show (fun j : Fin m ↦ b j (a.smulRight e (x j))) = fun j ↦ a (x j) * ê (b j) by
    ext j; simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul]; rfl]
  exact (seqLpNorm_mul_le hp0 hq0 hrel _ _).trans <| (mul_le_mul
    (seqLpNorm_eval_le_weakSeqLpNorm hp0 x a)
    (seqLpNorm_eval_le_weakSeqLpNorm (E := F.dual) hq0 b ê) (seqLpNorm_nonneg q _)
    (mul_nonneg (norm_nonneg a) (weakSeqLpNorm_nonneg p x))).trans_eq
    (by rw [(NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map e]; ring)

private lemma isRPQSummingWith_add_of_ge_one {r p q : ℝ≥0∞} (hr1 : 1 ≤ r) {CS CT : ℝ}
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F}
    (hCS : IsRPQSummingWith r p q CS S) (hCT : IsRPQSummingWith r p q CT T) :
    IsRPQSummingWith r p q (CS + CT) (S + T) :=
  ⟨add_nonneg hCS.1 hCT.1, fun m x b ↦ by
    rw [show (fun j ↦ b j ((S + T) (x j))) =
      (fun j ↦ b j (S (x j))) + (fun j ↦ b j (T (x j))) by ext j; simp]
    exact (seqLpNorm_add_le hr1 _ _).trans ((add_le_add (hCS.2 m x b) (hCT.2 m x b)).trans_eq
      (by ring))⟩

private lemma isRPQSummingWith_add_of_le_one {r p q : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {CS CT : ℝ} {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F}
    (hCS : IsRPQSummingWith r p q CS S) (hCT : IsRPQSummingWith r p q CT T) :
    IsRPQSummingWith r p q ((CS ^ r.toReal + CT ^ r.toReal) ^ (1 / r.toReal)) (S + T) := by
  have hrp := ENNReal.toReal_pos hr0.ne' (hr1.trans_lt ENNReal.one_lt_top).ne
  have hCS0 := hCS.1; have hCT0 := hCT.1
  set K := (CS ^ r.toReal + CT ^ r.toReal) ^ (1 / r.toReal); have hK0 : 0 ≤ K := by positivity
  refine ⟨hK0, fun m x b ↦ ?_⟩
  set W := weakSeqLpNorm p x * weakSeqLpNorm (E := F.dual) q b
  have hW0 := mul_nonneg (weakSeqLpNorm_nonneg p x) (weakSeqLpNorm_nonneg (E := F.dual) q b)
  rw [show (fun j ↦ b j ((S + T) (x j))) =
    (fun j ↦ b j (S (x j))) + (fun j ↦ b j (T (x j))) by ext j; simp, mul_assoc]
  change seqLpNorm r _ ≤ K * W
  refine (Real.rpow_le_rpow_iff (seqLpNorm_nonneg r _) (mul_nonneg hK0 hW0) hrp).1 ?_
  exact (seqLpNorm_add_rpow_le hr0 hr1 _ _).trans <| (add_le_add
    (Real.rpow_le_rpow (seqLpNorm_nonneg r _) (by simpa [W, mul_assoc] using hCS.2 m x b) hrp.le)
    (Real.rpow_le_rpow (seqLpNorm_nonneg r _)
      (by simpa [W, mul_assoc] using hCT.2 m x b) hrp.le)).trans_eq <| by
        rw [Real.mul_rpow hCS0 hW0, Real.mul_rpow hCT0 hW0, ← add_mul, Real.mul_rpow hK0 hW0,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hrp.ne', Real.rpow_one]

private lemma isRPQSummingWith_comp {r p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q) {C : ℝ}
    {𝕜 : Type} [RCLike 𝕜] {E₀ E F F₀ : BanachSpace 𝕜} (B : F →L[𝕜] F₀) {T : E →L[𝕜] F}
    (A : E₀ →L[𝕜] E) (hC : IsRPQSummingWith r p q C T) :
    IsRPQSummingWith r p q (‖B‖ * C * ‖A‖) (B.comp (T.comp A)) :=
  ⟨mul_nonneg (mul_nonneg (norm_nonneg B) hC.1) (norm_nonneg A), fun m x b ↦ by
    have hdual : ‖dualAdj B‖ ≤ ‖B‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _
    exact (hC.2 m (A ∘ x) (dualAdj B ∘ b)).trans <| (mul_le_mul
      (mul_le_mul_of_nonneg_left (weakSeqLpNorm_comp_le hp0 A x) hC.1)
      ((weakSeqLpNorm_comp_le (E₀ := F₀.dual) (E := F.dual) hq0 (dualAdj B) b).trans
        (mul_le_mul_of_nonneg_right hdual (weakSeqLpNorm_nonneg (E := F₀.dual) q b)))
      (weakSeqLpNorm_nonneg (E := F.dual) q _)
      (mul_nonneg hC.1 (mul_nonneg (norm_nonneg A) (weakSeqLpNorm_nonneg p x)))).trans_eq (by ring)⟩

/-- **Proposition 2** (`main.tex:158-160`, Eq. (5)): Pietsch's $(r, p, q)$-summing
normed operator ideal $[\mathfrak{P}_{(r, p, q)}, \mathbf{P}_{(r, p, q)}]$. -/
def rpqSummingLinearIdeal (𝕜 : Type) [RCLike 𝕜] (r p q : ℝ≥0∞) (hr1 : 1 ≤ r) (hp0 : 0 < p)
    (hq0 : 0 < q) (hrel : r⁻¹ ≤ p⁻¹ + q⁻¹) : NormedOperatorIdeal 𝕜 where
  memSet := {T | IsRPQSumming r p q T}
  rankOne_mem a e := ⟨_, isRPQSummingWith_rankOne hp0 hq0 hrel a e⟩
  add_mem {_ _ _ _} hS hT := by
    exact ⟨_, isRPQSummingWith_add_of_ge_one hr1 hS.choose_spec hT.choose_spec⟩
  comp_mem {_ _ _ _} B {_} A hT := by
    exact ⟨_, isRPQSummingWith_comp hp0 hq0 B A hT.choose_spec⟩
  inorm T := rpqSummingNorm r p q T
  inorm_nonneg _ := Real.sInf_nonneg fun _ hC ↦ hC.1
  inorm_rankOne a e :=
    have hmem := isRPQSummingWith_rankOne hp0 hq0 hrel a e
    le_antisymm ((rpqSummingNorm_le_iff ⟨_, hmem⟩).2 hmem)
      (ContinuousLinearMap.norm_smulRight_apply a e ▸
        norm_le_rpqSummingNorm (zero_lt_one.trans_le hr1) hp0 hq0 ⟨_, hmem⟩)
  inorm_add_le hS hT := by
    have hsum := isRPQSummingWith_add_of_ge_one hr1 (isRPQSummingWith_rpqSummingNorm hS)
      (isRPQSummingWith_rpqSummingNorm hT)
    exact (rpqSummingNorm_le_iff ⟨_, hsum⟩).2 hsum
  inorm_comp_le B _ A hT := by
    have hcomp := isRPQSummingWith_comp hp0 hq0 B A (isRPQSummingWith_rpqSummingNorm hT)
    exact (rpqSummingNorm_le_iff ⟨_, hcomp⟩).2 hcomp

/-- Additive closure of $\mathfrak{P}_{(r, p, q)}$ across all $0 < r \le \infty$. -/
theorem isRPQSumming_add {r p q : ℝ≥0∞} (hr0 : 0 < r) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F}
    (hS : IsRPQSumming r p q S) (hT : IsRPQSumming r p q T) : IsRPQSumming r p q (S + T) := by
  obtain ⟨_, hCS⟩ := hS; obtain ⟨_, hCT⟩ := hT; rcases le_or_gt 1 r with hr1 | hrl1
  · exact ⟨_, isRPQSummingWith_add_of_ge_one hr1 hCS hCT⟩
  · exact ⟨_, isRPQSummingWith_add_of_le_one hr0 hrl1.le hCS hCT⟩

/-- For $0 < r \le 1$, $\mathbf{P}_{(r, p, q)}$ satisfies the $r$-triangle inequality. -/
theorem rpqSummingNorm_add_rpow_le {r p q : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F}
    (hS : IsRPQSumming r p q S) (hT : IsRPQSumming r p q T) :
    rpqSummingNorm r p q (S + T) ^ r.toReal ≤
      rpqSummingNorm r p q S ^ r.toReal + rpqSummingNorm r p q T ^ r.toReal := by
  have hrp := ENNReal.toReal_pos hr0.ne' (hr1.trans_lt ENNReal.one_lt_top).ne
  have hws := isRPQSummingWith_rpqSummingNorm hS; have hwt := isRPQSummingWith_rpqSummingNorm hT
  have hsum := isRPQSummingWith_add_of_le_one hr0 hr1 hws hwt
  have hws0 := hws.1; have hwt0 := hwt.1
  exact (Real.rpow_le_rpow (isRPQSummingWith_rpqSummingNorm ⟨_, hsum⟩).1
    ((rpqSummingNorm_le_iff ⟨_, hsum⟩).2 hsum) hrp.le).trans_eq
    (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hrp.ne', Real.rpow_one])

/-- Failure of the $1$-norm triangle inequality for $\mathbf{P}_{(1/2, 1, 1)}$ on
$\ell_\infty(\mathrm{Fin}\,2) \to \ell_1(\mathrm{Fin}\,2)$. -/
theorem not_rpqSummingNorm_add_le_half :
    ∃ (E F : RealBanachSpace) (S T : E →L[ℝ] F), IsRPQSumming (1 / 2) 1 1 S ∧
      IsRPQSumming (1 / 2) 1 1 T ∧ IsRPQSumming (1 / 2) 1 1 (S + T) ∧
      ¬ rpqSummingNorm (1 / 2) 1 1 (S + T) ≤
        rpqSummingNorm (1 / 2) 1 1 S + rpqSummingNorm (1 / 2) 1 1 T := by
  let E := RealBanachSpace.of (PiLp ∞ fun _ : Fin 2 ↦ ℝ)
  let F := RealBanachSpace.of (PiLp 1 fun _ : Fin 2 ↦ ℝ)
  let coord {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin 2) : StrongDual ℝ (PiLp s fun _ : Fin 2 ↦ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ (WithLp.ofLp x) i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun x ↦ by
      change |(WithLp.ofLp x) i| ≤ 1 * ‖x‖; rw [one_mul]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  let aE : Fin 2 → StrongDual ℝ E := coord (s := ∞)
  let bF : Fin 2 → StrongDual ℝ F := coord (s := 1)
  have haE_app (i : Fin 2) (v : E) : aE i v = (WithLp.ofLp v) i := rfl
  have hbF_app (i : Fin 2) (y : F) : bF i y = (WithLp.ofLp y) i := rfl
  let eF (i : Fin 2) : F := WithLp.toLp 1 (Pi.single i (1 : ℝ))
  have heF_norm (i : Fin 2) : ‖eF i‖ ≤ 1 := by
    rw [PiLp.norm_eq_sum one_pos, Fin.sum_univ_two]; fin_cases i <;> simp [eF]
  let P (i : Fin 2) : E →L[ℝ] F := (aE i).smulRight (eF i)
  have hr0 : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos one_ne_zero (by norm_num)
  have hPw (i : Fin 2) := isRPQSummingWith_rankOne zero_lt_one zero_lt_one (r := 1 / 2)
    (by rw [one_div, inv_inv, inv_one, one_add_one_eq_two]) (aE i) (eF i)
  have hP (i : Fin 2) : IsRPQSumming (1 / 2) 1 1 (P i) := ⟨_, hPw i⟩
  have hP_le (i : Fin 2) : rpqSummingNorm (1 / 2) 1 1 (P i) ≤ 1 :=
    ((rpqSummingNorm_le_iff (hP i)).2 (hPw i)).trans
      ((mul_le_of_le_one_left (norm_nonneg _)
        (LinearMap.mkContinuous_norm_le _ zero_le_one _)).trans (heF_norm i))
  have hST := isRPQSumming_add hr0 (hP 0) (hP 1)
  refine ⟨E, F, P 0, P 1, hP 0, hP 1, hST, fun htri ↦ ?_⟩
  let sgn (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
  have hsgn_mul (r : ℝ) : sgn r * r = |r| := by
    dsimp [sgn]; split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (not_le.1 h)]]
  have hsgn_abs (r : ℝ) : |sgn r| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hweak2 {V : RealBanachSpace} (z : Fin 2 → V)
      (hz : ∀ s0 s1 : ℝ, |s0| = 1 → |s1| = 1 → ‖s0 • z 0 + s1 • z 1‖ ≤ 1) :
      weakSeqLpNorm 1 z ≤ 1 := (weakSeqLpNorm_le_iff zero_lt_one z).2 fun φ hφ ↦ by
    rw [seqLpNorm_eq_norm_toLp le_rfl, PiLp.norm_eq_sum one_pos, Fin.sum_univ_two]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Real.norm_eq_abs]
    let w := sgn (φ (z 0)) • z 0 + sgn (φ (z 1)) • z 1
    calc |φ (z 0)| + |φ (z 1)|
      _ = φ w := by
          dsimp [w]; rw [← hsgn_mul (φ (z 0)), ← hsgn_mul (φ (z 1)), map_add, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul]
      _ ≤ |φ w| := le_abs_self _
      _ ≤ ‖φ‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using φ.le_opNorm w
      _ ≤ 1 * 1 := mul_le_mul hφ (hz _ _ (hsgn_abs _) (hsgn_abs _)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let x : Fin 2 → E := fun j ↦ WithLp.toLp ∞ (Pi.single j (1 : ℝ))
  have hx_weak : weakSeqLpNorm 1 x ≤ 1 := hweak2 x fun s0 s1 hs0 hs1 ↦ by
    rw [PiLp.norm_eq_ciSup]; refine Real.iSup_le (fun i : Fin 2 ↦ ?_) zero_le_one
    fin_cases i <;> [change |s0 * 1 + s1 * 0| ≤ 1; change |s0 * 0 + s1 * 1| ≤ 1] <;> simp [hs0, hs1]
  have hb_weak : weakSeqLpNorm (E := F.dual) 1 bF ≤ 1 := hweak2 (V := F.dual) bF
    fun t0 t1 ht0 ht1 ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul, PiLp.norm_eq_sum one_pos, Fin.sum_univ_two]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Real.norm_eq_abs, add_apply,
        smul_apply, smul_eq_mul, hbF_app]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, ht0, ht1, one_mul, one_mul])
  have hdiag (j : Fin 2) : bF j ((P 0 + P 1) (x j)) = 1 := by
    fin_cases j <;> simp [P, haE_app, hbF_app, eF, x]
  have hLHS : seqLpNorm (1 / 2) (fun j : Fin 2 ↦ bF j ((P 0 + P 1) (x j))) = 4 := by
    have hne : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
    simp only [seqLpNorm, hne, ↓reduceIte, hdiag, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, Fin.sum_univ_two]; norm_num
  have hw := isRPQSummingWith_rpqSummingNorm hST; have h4 := hw.2 2 x bF; rw [hLHS] at h4
  have h4' : 4 ≤ rpqSummingNorm (1 / 2) 1 1 (P 0 + P 1) := h4.trans <|
    (mul_le_mul (mul_le_of_le_one_right hw.1 hx_weak) hb_weak
      (weakSeqLpNorm_nonneg (E := F.dual) 1 bF) hw.1).trans_eq (mul_one _)
  linarith [hP_le 0, hP_le 1]

/-! ### 4. Unified two-measure Pietsch separation and seminorm completions -/

private lemma deltaIntegral_smul {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {p θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (μ : Measure (DualUnitBall E)) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    (∫ a : DualUnitBall E,
        (‖a ((RCLike.ofReal t : 𝕜) • y)‖ ^ (1 - θ) * ‖(RCLike.ofReal t : 𝕜) • y‖ ^ θ) ^
          (p / (1 - θ)) ∂μ) =
      t ^ (p / (1 - θ)) *
        ∫ a : DualUnitBall E, (‖a y‖ ^ (1 - θ) * ‖y‖ ^ θ) ^ (p / (1 - θ)) ∂μ := by
  rw [← integral_const_mul]; congr 1; ext a
  rw [a.map_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg ht, Real.mul_rpow ht (norm_nonneg _), Real.mul_rpow ht (norm_nonneg _),
    mul_mul_mul_comm, ← Real.rpow_add_of_nonneg ht (sub_pos.2 hθ1).le hθ0, sub_add_cancel,
    Real.rpow_one, Real.mul_rpow ht (by positivity)]

private lemma le_zero_of_forall_pos_rpow_le {a B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s)
    (h : ∀ t : ℝ, 0 < t → (t * a) ^ s ≤ B) : a ≤ 0 := by
  by_contra! hpos; have h1 := h ((B + 1) ^ (1 / s) / a) (div_pos (by positivity) hpos)
  rw [div_mul_cancel₀ _ hpos.ne', ← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne',
    Real.rpow_one] at h1; linarith

private lemma deltaNorm_rpow_finsupp {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {ι : Type*}
    {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (supp : Finset ι)
    (e : supp ≃ Fin (Fintype.card supp)) (w : ι → ℝ) (hw : ∀ z, 0 ≤ w z) (f : ι → E)
    (φ₀ : DualUnitBall E)
    (hφ₀ : linearDeltaNorm p θ
        (fun j ↦ (RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • f (e.symm j).1) =
      (∑ j : Fin (Fintype.card supp),
        (‖φ₀ ((RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • f (e.symm j).1)‖ ^
          (1 - θ) *
          ‖(RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • f (e.symm j).1‖ ^ θ) ^
          (p / (1 - θ))) ^ ((1 - θ) / p)) :
    linearDeltaNorm p θ
        (fun j ↦ (RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • f (e.symm j).1) ^
        (p / (1 - θ)) =
      ∑ z ∈ supp, w z * (‖φ₀ (f z)‖ ^ (1 - θ) * ‖f z‖ ^ θ) ^ (p / (1 - θ)) := by
  have h1θ := sub_pos.2 hθ1; rw [hφ₀, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
    show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp, Real.rpow_one]
  refine (sum_congr rfl fun j _ ↦ ?_).trans <| (Equiv.sum_comp e.symm
    (fun u : supp ↦ w u.1 * (‖φ₀ (f u.1)‖ ^ (1 - θ) * ‖f u.1‖ ^ θ) ^ (p / (1 - θ)))).trans
    (Finset.sum_coe_sort supp fun z ↦ w z * (‖φ₀ (f z)‖ ^ (1 - θ) * ‖f z‖ ^ θ) ^ (p / (1 - θ)))
  set sc := w (e.symm j).1 ^ ((1 - θ) / p); have hsc : 0 ≤ sc := Real.rpow_nonneg (hw _) _
  rw [φ₀.map_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hsc, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg hsc, Real.mul_rpow hsc (norm_nonneg _), Real.mul_rpow hsc (norm_nonneg _),
    mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hsc h1θ.le hθ0, sub_add_cancel, Real.rpow_one,
    Real.mul_rpow hsc (by positivity), ← Real.rpow_mul (hw _),
    show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp, Real.rpow_one]

private lemma sum_deltaIntegral_rpow_le {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {p θ s : ℝ}
    (hp0 : 0 < p) (hθ1 : θ < 1) (hs : 0 < s) (μ : Measure (DualUnitBall E))
    [IsProbabilityMeasure μ] {m : ℕ} (x : Fin m → E) :
    let p₀ := p / (1 - θ); let α := s / p₀
    (∑ j : Fin m,
      |((∫ a : DualUnitBall E, (‖a (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀ ∂μ) ^ α)| ^ (1 / α)) ^
        (1 / (1 / α)) ≤ linearDeltaNorm p θ x ^ s := by
  dsimp only; set p₀ := p / (1 - θ); set α := s / p₀
  have hp₀ := div_pos hp0 (sub_pos.2 hθ1); have hα := div_pos hs hp₀
  set W := linearDeltaNorm p θ x; have hW := linearDeltaNorm_nonneg p θ x
  have hint (j : Fin m) :
      Integrable (fun a : DualUnitBall E ↦ (‖a (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀) μ :=
    (evalDualDeltaRpowL (x j) hp0.le hθ1.le).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [one_div_one_div, show ∑ j : Fin m,
      |((∫ a : DualUnitBall E, (‖a (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀ ∂μ) ^ α)| ^ (1 / α) =
      ∫ a : DualUnitBall E, ∑ j : Fin m, (‖a (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀ ∂μ by
    rw [integral_finsetSum univ fun j _ ↦ hint j]; exact sum_congr rfl fun j _ ↦ by
      rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        mul_one_div_cancel hα.ne', Real.rpow_one]]
  have hle : ∫ a : DualUnitBall E, ∑ j : Fin m, (‖a (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀ ∂μ ≤
      W ^ p₀ :=
    (integral_mono (integrable_finsetSum univ fun j _ ↦ hint j) (integrable_const (W ^ p₀))
      fun a ↦ by
        have ha := le_linearDeltaNorm hp0.le hθ1.le x a; change _ ≤ W at ha
        rwa [show (1 - θ) / p = p₀⁻¹ by dsimp [p₀]; rw [inv_div],
          Real.rpow_inv_le_iff_of_pos (sum_nonneg fun _ _ ↦ by positivity) hW hp₀] at ha).trans_eq
      (by simp)
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    hle hα.le).trans_eq (by rw [← Real.rpow_mul hW, mul_div_cancel₀ _ hp₀.ne'])

private lemma exists_marginal_prob {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (L : C(K, ℝ) →L[ℝ] ℝ)
    (hL1 : L 1 < 0) (hLpos : ∀ h : C(K, ℝ), 0 ≤ h → L h ≤ 0) (pr : C(K, X)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂μ = L (f.comp pr) / L 1 := by
  let Lm : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ -L (f.comp pr)
      map_add' := fun f₁ f₂ ↦ by
        change -L ((f₁ + f₂).comp pr) = _; rw [ContinuousMap.add_comp, map_add, neg_add]
      map_smul' := fun c f ↦ by
        change -L ((c • f).comp pr) = _; rw [ContinuousMap.smul_comp, map_smul]; simp }
  have hLm1 : Lm 1 = -L 1 := by congr 2
  obtain ⟨μ, hμ, hμr, hμL⟩ := Lm.exists_isProbabilityMeasure_integral_eq_div
    (hLm1.symm ▸ neg_pos.2 hL1) fun f hf ↦ neg_nonneg.2 (hLpos _ fun k ↦ hf (pr k))
  exact ⟨μ, hμ, hμr, fun f ↦ by
    have h := hμL f; rwa [hLm1, show Lm f = -L (f.comp pr) from rfl, neg_div_neg_eq] at h⟩

/-- Unified constant-level equivalence between the finite-sequence inequality and two-measure
Borel probability domination on $B_{E^*} \times B_{F^{**}}$ across all $0 < p, q$. -/
theorem linearDominated_seq_iff_measure {p θ q ν s C : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hs : 0 < s)
    (hrel : 1 / s = (1 - θ) / p + (1 - ν) / q) (hC : 0 ≤ C) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    (∀ (m : ℕ) (x : Fin m → E) (b : Fin m → F.dual),
      (∑ j : Fin m, ‖b j (T (x j))‖ ^ s) ^ (1 / s) ≤
        C * linearDeltaNorm p θ x * linearDeltaNorm q ν b) ↔
      ∃ (μ : Measure (DualUnitBall E)) (τ : Measure (DualUnitBall F.dual)),
        IsProbabilityMeasure μ ∧ μ.Regular ∧ IsProbabilityMeasure τ ∧ τ.Regular ∧
        ∀ (x : E) (b : F.dual), ‖b (T x)‖ ≤ C *
          (∫ a : DualUnitBall E, (‖a x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^
            ((1 - θ) / p) *
          (∫ bss : DualUnitBall F.dual,
            (‖bss b‖ ^ (1 - ν) * ‖b‖ ^ ν) ^ (q / (1 - ν)) ∂τ) ^ ((1 - ν) / q) := by
  classical
  set p₀ := p / (1 - θ); set q₀ := q / (1 - ν)
  have hp₀ := div_pos hp0 (sub_pos.2 hθ1); have hq₀ := div_pos hq0 (sub_pos.2 hν1)
  have hp₀_inv : 1 / p₀ = (1 - θ) / p := one_div_div p (1 - θ)
  have hq₀_inv : 1 / q₀ = (1 - ν) / q := one_div_div q (1 - ν)
  set α := s / p₀; set β := s / q₀; have hα := div_pos hs hp₀; have hβ := div_pos hs hq₀
  have hαβ : α + β = 1 := by
    have h1 : s * (1 / s) = 1 := mul_one_div_cancel hs.ne'
    rwa [hrel, ← hp₀_inv, ← hq₀_inv, mul_add, mul_one_div, mul_one_div] at h1
  constructor
  · intro hseq; rcases hC.eq_or_lt with rfl | hCpos
    · obtain ⟨μ, hμ, hμr, -⟩ := exists_dualUnitBall_measure_of_summingENorm_ne_top
        ENNReal.one_ne_top (R := (0 : E →L[𝕜] scalarBanach 𝕜)) (by simp)
      obtain ⟨τ, hτ, hτr, -⟩ := exists_dualUnitBall_measure_of_summingENorm_ne_top
        ENNReal.one_ne_top (R := (0 : F.dual →L[𝕜] scalarBanach 𝕜)) (by simp)
      exact ⟨μ, τ, hμ, hμr, hτ, hτr, fun x b ↦ by
        simpa [Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hs.ne'] using
          hseq 1 (fun _ ↦ x) (fun _ ↦ b)⟩
    let K := DualUnitBall E × DualUnitBall F.dual
    let fstC : C(K, DualUnitBall E) := ⟨Prod.fst, continuous_fst⟩
    let sndC : C(K, DualUnitBall F.dual) := ⟨Prod.snd, continuous_snd⟩
    let g : E × F.dual → C(K, ℝ) := fun z ↦ ‖z.2 (T z.1)‖ ^ s • 1 - C ^ s •
      (α • (evalDualDeltaRpowL z.1 hp0.le hθ1.le).comp fstC +
       β • (evalDualDeltaRpowL (E := F.dual) z.2 hq0.le hν1.le).comp sndC)
    have hsep (w : (E × F.dual) →₀ ℝ) (hw : ∀ z, 0 ≤ w z) {δ : ℝ} (hδ : 0 < δ) :
        ∃ k : K, ∑ z ∈ w.support, w z * g z k < δ := by
      set supp := w.support; set m := Fintype.card supp; let e := Fintype.equivFin supp
      let x : Fin m → E :=
        fun j ↦ (RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • (e.symm j).1.1
      let b : Fin m → F.dual :=
        fun j ↦ (RCLike.ofReal (w (e.symm j).1 ^ ((1 - ν) / q)) : 𝕜) • (e.symm j).1.2
      obtain ⟨φ₀, hφ₀⟩ := exists_attaining_linearDeltaNorm hp0.le hθ1.le x
      obtain ⟨ψ₀, hψ₀⟩ := exists_attaining_linearDeltaNorm hq0.le hν1.le b
      refine ⟨(φ₀, ψ₀), ?_⟩
      have hLHS : ∑ j : Fin m, ‖b j (T (x j))‖ ^ s = ∑ z ∈ supp, w z * ‖z.2 (T z.1)‖ ^ s :=
        (sum_congr rfl fun j _ ↦ by
          have hwz := hw (e.symm j).1
          rw [show b j (T (x j)) = (RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p) *
              w (e.symm j).1 ^ ((1 - ν) / q)) : 𝕜) * (e.symm j).1.2 (T (e.symm j).1.1) by
            dsimp only [x, b]; rw [T.map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
              RCLike.ofReal_mul]; ring,
            ← Real.rpow_add_of_nonneg hwz (by positivity) (by positivity), ← hrel, norm_mul,
            RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hwz _),
            Real.mul_rpow (Real.rpow_nonneg hwz _) (norm_nonneg _), ← Real.rpow_mul hwz,
            one_div_mul_cancel hs.ne', Real.rpow_one]).trans <|
          (Equiv.sum_comp e.symm fun u : supp ↦ w u.1 * ‖u.1.2 (T u.1.1)‖ ^ s).trans
            (Finset.sum_coe_sort supp fun z ↦ w z * ‖z.2 (T z.1)‖ ^ s)
      have hDx := deltaNorm_rpow_finsupp hp0 hθ0 hθ1 supp e w hw Prod.fst φ₀ hφ₀
      have hDb := deltaNorm_rpow_finsupp hq0 hν0 hν1 supp e w hw Prod.snd ψ₀ hψ₀
      have hseq_pow : ∑ j : Fin m, ‖b j (T (x j))‖ ^ s ≤
          C ^ s * (linearDeltaNorm p θ x ^ s * linearDeltaNorm q ν b ^ s) := by
        have h1 := (one_div s ▸ Real.rpow_inv_le_iff_of_pos (sum_nonneg fun _ _ ↦ by positivity)
          (mul_nonneg (mul_nonneg hCpos.le (linearDeltaNorm_nonneg p θ x))
            (linearDeltaNorm_nonneg q ν b)) hs).1 (hseq m x b)
        rwa [Real.mul_rpow (mul_nonneg hCpos.le (linearDeltaNorm_nonneg p θ x))
          (linearDeltaNorm_nonneg q ν b),
          Real.mul_rpow hCpos.le (linearDeltaNorm_nonneg p θ x), mul_assoc] at h1
      have hamgm : linearDeltaNorm p θ x ^ s * linearDeltaNorm q ν b ^ s ≤
          α * linearDeltaNorm p θ x ^ p₀ + β * linearDeltaNorm q ν b ^ q₀ := by
        rw [show linearDeltaNorm p θ x ^ s = (linearDeltaNorm p θ x ^ p₀) ^ α by
              rw [← Real.rpow_mul (linearDeltaNorm_nonneg p θ x), mul_div_cancel₀ _ hp₀.ne'],
            show linearDeltaNorm q ν b ^ s = (linearDeltaNorm q ν b ^ q₀) ^ β by
              rw [← Real.rpow_mul (linearDeltaNorm_nonneg q ν b), mul_div_cancel₀ _ hq₀.ne']]
        exact Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
          (Real.rpow_nonneg (linearDeltaNorm_nonneg p θ x) _)
          (Real.rpow_nonneg (linearDeltaNorm_nonneg q ν b) _) hαβ
      have htot := hseq_pow.trans (mul_le_mul_of_nonneg_left hamgm (by positivity))
      rw [hLHS, hDx, hDb] at htot
      have heq_sum : ∑ z ∈ supp, w z * g z (φ₀, ψ₀) = ∑ z ∈ supp, w z * ‖z.2 (T z.1)‖ ^ s -
          C ^ s * (α * ∑ z ∈ supp, w z * (‖φ₀ z.1‖ ^ (1 - θ) * ‖z.1‖ ^ θ) ^ p₀ +
            β * ∑ z ∈ supp, w z * (‖ψ₀ z.2‖ ^ (1 - ν) * ‖z.2‖ ^ ν) ^ q₀) := by
        have hg_pt (z : E × F.dual) : g z (φ₀, ψ₀) = ‖z.2 (T z.1)‖ ^ s -
            C ^ s * (α * (‖φ₀ z.1‖ ^ (1 - θ) * ‖z.1‖ ^ θ) ^ p₀ +
              β * (‖ψ₀ z.2‖ ^ (1 - ν) * ‖z.2‖ ^ ν) ^ q₀) := by
          simp only [g, fstC, sndC, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
            ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.one_apply,
            ContinuousMap.coe_mk, evalDualDeltaRpowL_apply, smul_eq_mul, mul_one, p₀, q₀]
        simp_rw [hg_pt, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]; congr 1; congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
      linarith
    let Φ : ((E × F.dual) →₀ ℝ) →ₗ[ℝ] C(K, ℝ) := Finsupp.linearCombination ℝ g
    have hΦ (w : (E × F.dual) →₀ ℝ) (k : K) : Φ w k = ∑ z ∈ w.support, w z * g z k := by
      simp [Φ, Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.coe_sum]
    obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
      ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) <| by
        rw [Set.disjoint_left]; rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
        obtain ⟨k, hk⟩ := hsep w (Finsupp.le_def.1 hw) hδ; exact (hhδ k).not_gt (hΦ w k ▸ hk)
    have hL1 : L 1 < 0 := (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le
      ((hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L))
    have hLpos (h : C(K, ℝ)) (hh : 0 ≤ h) : L h ≤ 0 :=
      L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh
    obtain ⟨μ, hμ, hμr, hμL⟩ := exists_marginal_prob L hL1 hLpos fstC
    obtain ⟨τ, hτ, hτr, hτL⟩ := exists_marginal_prob L hL1 hLpos sndC
    have hadd_dom (x : E) (b : F.dual) : ‖b (T x)‖ ^ s ≤ C ^ s *
        (α * ∫ a : DualUnitBall E, (‖a x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ p₀ ∂μ +
         β * ∫ bss : DualUnitBall F.dual, (‖bss b‖ ^ (1 - ν) * ‖b‖ ^ ν) ^ q₀ ∂τ) := by
      have hgz' : 0 ≤ L (g (x, b)) := by
        simpa [Φ] using LinearMap.apply_nonneg_of_forall_le (L.toLinearMap ∘ₗ Φ)
          (fun w hw ↦ hLQ _ ⟨w, hw, rfl⟩) (w := Finsupp.single (x, b) 1)
          (Finsupp.single_nonneg.2 zero_le_one)
      let f₁ := (evalDualDeltaRpowL x hp0.le hθ1.le).comp fstC
      let f₂ := (evalDualDeltaRpowL (E := F.dual) b hq0.le hν1.le).comp sndC
      have hI₁ : (∫ a : DualUnitBall E, (‖a x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ p₀ ∂μ) = L f₁ / L 1 :=
        hμL (evalDualDeltaRpowL x hp0.le hθ1.le)
      have hI₂ : (∫ bss : DualUnitBall F.dual, (‖bss b‖ ^ (1 - ν) * ‖b‖ ^ ν) ^ q₀ ∂τ) =
          L f₂ / L 1 := hτL (evalDualDeltaRpowL (E := F.dual) b hq0.le hν1.le)
      rw [hI₁, hI₂, show α * (L f₁ / L 1) + β * (L f₂ / L 1) = (α * L f₁ + β * L f₂) / L 1 by ring,
        mul_div_assoc', le_div_iff_of_neg hL1]
      simp only [g, f₁, f₂, map_sub, map_smul, map_add, smul_eq_mul, sub_nonneg] at hgz' ⊢
      linarith
    refine ⟨μ, τ, hμ, hμr, hτ, hτr, fun x b ↦ ?_⟩
    let J₁ (y : E) : ℝ := ∫ a : DualUnitBall E, (‖a y‖ ^ (1 - θ) * ‖y‖ ^ θ) ^ p₀ ∂μ
    let J₂ (d : F.dual) : ℝ := ∫ bss : DualUnitBall F.dual, (‖bss d‖ ^ (1 - ν) * ‖d‖ ^ ν) ^ q₀ ∂τ
    have hJ₁_nn (y : E) : 0 ≤ J₁ y := integral_nonneg fun _ ↦ by positivity
    have hJ₂_nn (d : F.dual) : 0 ≤ J₂ d := integral_nonneg fun _ ↦ by positivity
    have hscale (t v : ℝ) (ht : 0 < t) (hv : 0 < v) :
        (v * (t * ‖b (T x)‖)) ^ s ≤ C ^ s * (α * (t ^ p₀ * J₁ x) + β * (v ^ q₀ * J₂ b)) := by
      have h := hadd_dom ((RCLike.ofReal t : 𝕜) • x) ((RCLike.ofReal v : 𝕜) • b)
      change ‖(((RCLike.ofReal v : 𝕜) • b : StrongDual 𝕜 F) (T ((RCLike.ofReal t : 𝕜) • x)))‖ ^ s ≤
        C ^ s * (α * J₁ ((RCLike.ofReal t : 𝕜) • x) + β * J₂ ((RCLike.ofReal v : 𝕜) • b)) at h
      rwa [show ‖(((RCLike.ofReal v : 𝕜) • b : StrongDual 𝕜 F) (T ((RCLike.ofReal t : 𝕜) • x)))‖ =
              v * (t * ‖b (T x)‖) by
            rw [smul_apply, T.map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
              RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hv, abs_of_pos ht],
          show J₁ ((RCLike.ofReal t : 𝕜) • x) = t ^ p₀ * J₁ x from
            deltaIntegral_smul hθ0 hθ1 μ ht.le x,
          show J₂ ((RCLike.ofReal v : 𝕜) • b) = v ^ q₀ * J₂ b from
            deltaIntegral_smul (E := F.dual) hν0 hν1 τ hv.le b] at h
    change ‖b (T x)‖ ≤ C * J₁ x ^ ((1 - θ) / p) * J₂ b ^ ((1 - ν) / q); rw [← hp₀_inv, ← hq₀_inv]
    rcases (hJ₁_nn x).eq_or_lt with hJ₁0 | hJ₁_pos
    · exact (le_zero_of_forall_pos_rpow_le
        (mul_nonneg (Real.rpow_nonneg hCpos.le s) (mul_nonneg hβ.le (hJ₂_nn b))) hs fun t ht ↦
          by simpa [← hJ₁0] using hscale t 1 ht one_pos).trans (by positivity)
    rcases (hJ₂_nn b).eq_or_lt with hJ₂0 | hJ₂_pos
    · exact (le_zero_of_forall_pos_rpow_le
        (mul_nonneg (Real.rpow_nonneg hCpos.le s) (mul_nonneg hα.le (hJ₁_nn x))) hs fun v hv ↦
          by simpa [← hJ₂0] using hscale 1 v one_pos hv).trans (by positivity)
    let t := (J₁ x ^ (1 / p₀))⁻¹; let v := (J₂ b ^ (1 / q₀))⁻¹
    have htest := hscale t v (inv_pos.2 (Real.rpow_pos_of_pos hJ₁_pos _))
      (inv_pos.2 (Real.rpow_pos_of_pos hJ₂_pos _))
    have hinv_pow {J r₀ : ℝ} (hJ : 0 < J) (hr₀ : 0 < r₀) : ((J ^ (1 / r₀))⁻¹) ^ r₀ * J = 1 := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hJ.le, one_div_mul_cancel hr₀.ne',
        Real.rpow_one, inv_mul_cancel₀ hJ.ne']
    rw [hinv_pow hJ₁_pos hp₀, hinv_pow hJ₂_pos hq₀, mul_one, mul_one, hαβ, mul_one] at htest
    have h1 := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_iff (by positivity) hCpos.le hs).1 htest)
      (mul_nonneg (Real.rpow_nonneg hJ₁_pos.le (1 / p₀)) (Real.rpow_nonneg hJ₂_pos.le (1 / q₀)))
    calc ‖b (T x)‖
      _ = (v * (t * ‖b (T x)‖)) * (J₁ x ^ (1 / p₀) * J₂ b ^ (1 / q₀)) := by
          dsimp [t, v]; field_simp
      _ ≤ C * J₁ x ^ (1 / p₀) * J₂ b ^ (1 / q₀) := h1.trans_eq (mul_assoc _ _ _).symm
  · rintro ⟨μ, τ, hμ, -, hτ, -, hdom⟩ m x b
    set Wx := linearDeltaNorm p θ x; set Wb := linearDeltaNorm q ν b
    have hWx := linearDeltaNorm_nonneg p θ x; have hWb := linearDeltaNorm_nonneg q ν b
    let u₁ (j : Fin m) := (∫ a : DualUnitBall E, (‖a (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ p₀ ∂μ) ^ α
    let u₂ (j : Fin m) :=
      (∫ bss : DualUnitBall F.dual, (‖bss (b j)‖ ^ (1 - ν) * ‖b j‖ ^ ν) ^ q₀ ∂τ) ^ β
    have hH := Real.inner_le_Lp_mul_Lq univ u₁ u₂ (Real.holderConjugate_one_div hα hβ hαβ)
    refine (one_div s ▸ Real.rpow_inv_le_iff_of_pos (sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (mul_nonneg hC hWx) hWb) hs).2 ?_
    refine (sum_le_sum fun j _ ↦ (Real.rpow_le_rpow (norm_nonneg _) (hdom (x j) (b j))
      hs.le).trans_eq <| by
        rw [Real.mul_rpow (mul_nonneg hC (by positivity)) (by positivity),
          Real.mul_rpow hC (by positivity), ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), ← hp₀_inv, ← hq₀_inv,
          one_div_mul_eq_div, one_div_mul_eq_div, mul_assoc]).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul
      (sum_deltaIntegral_rpow_le hp0 hθ1 hs μ x)
      (sum_deltaIntegral_rpow_le (E := F.dual) hq0 hν1 hs τ b)
      (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _) (Real.rpow_nonneg hWx _)))
      (by positivity)).trans_eq
      (by rw [Real.mul_rpow (mul_nonneg hC hWx) hWb, Real.mul_rpow hC hWx, mul_assoc])

/-- Type copy of `E` equipped with the seminormed structure induced by `N₀ : Seminorm 𝕜 E`. -/
@[ext]
structure SeminormCopy {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (N₀ : Seminorm 𝕜 E) where
  /-- Underlying element of `E`. -/
  val : E

/-- `SeminormedAddCommGroup` structure on `SeminormCopy N₀`. -/
instance instSeminormedAddCommGroupSeminormCopy {𝕜 : Type*} [NormedField 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (N₀ : Seminorm 𝕜 E) :
    SeminormedAddCommGroup (SeminormCopy N₀) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := SeminormCopy.ext (add_assoc _ _ _)
  zero_add _ := SeminormCopy.ext (zero_add _); add_zero _ := SeminormCopy.ext (add_zero _)
  neg_add_cancel _ := SeminormCopy.ext (neg_add_cancel _)
  add_comm _ _ := SeminormCopy.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SeminormCopy.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SeminormCopy.ext (zero_smul _ _)
  zsmul_zero' _ := SeminormCopy.ext (zero_smul _ _)
  nsmul_succ n x := SeminormCopy.ext (succ_nsmul x.val n)
  zsmul_succ' n x := SeminormCopy.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := SeminormCopy.ext (SubNegMonoid.zsmul_neg' n x.val)
  norm x := N₀ x.val; dist x y := N₀ (x.val - y.val); dist_self _ := by simp [sub_self]
  dist_comm x y := by rw [← map_neg_eq_map N₀, neg_sub]
  dist_triangle x y z := by
    simpa [sub_add_sub_cancel] using map_add_le_add N₀ (x.val - y.val) (y.val - z.val)
  edist_dist _ _ := (ENNReal.ofReal_eq_coe_nnreal (apply_nonneg N₀ _)).symm
  dist_eq x y := by
    change N₀ (x.val - y.val) = N₀ (-x.val + y.val)
    rw [← map_neg_eq_map N₀, neg_sub, sub_eq_neg_add]

/-- `NormedSpace 𝕜` structure on `SeminormCopy N₀`. -/
instance instNormedSpaceSeminormCopy {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] (N₀ : Seminorm 𝕜 E) : NormedSpace 𝕜 (SeminormCopy N₀) where
  smul c x := ⟨c • x.val⟩; one_smul x := SeminormCopy.ext (one_smul 𝕜 x.val)
  mul_smul a b x := SeminormCopy.ext (mul_smul a b x.val)
  smul_zero c := SeminormCopy.ext (smul_zero c)
  smul_add c x y := SeminormCopy.ext (smul_add c x.val y.val)
  add_smul a b x := SeminormCopy.ext (add_smul a b x.val)
  zero_smul x := SeminormCopy.ext (zero_smul 𝕜 x.val)
  norm_smul_le c x := (map_smul_eq_mul N₀ c x.val).le

/-- Hausdorff Banach completion of `(E, N₀)` as a `BanachSpace 𝕜`. -/
@[expose]
def seminormComplSpace {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (N₀ : Seminorm 𝕜 E) :
    BanachSpace 𝕜 :=
  BanachSpace.of 𝕜 (UniformSpace.Completion (SeminormCopy N₀))

/-- Canonical bounded linear map `E →L[𝕜] seminormComplSpace N₀` when `N₀ x ≤ M * ‖x‖`. -/
@[expose]
def toSeminormComplL {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (N₀ : Seminorm 𝕜 E) {M : ℝ}
    (hbound : ∀ x : E, N₀ x ≤ M * ‖x‖) : E →L[𝕜] seminormComplSpace N₀ :=
  (UniformSpace.Completion.toComplL (α := SeminormCopy N₀) (S := 𝕜)).comp
    (LinearMap.mkContinuous
      ({ toFun := fun x ↦ ⟨x⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : E →ₗ[𝕜] SeminormCopy N₀) M hbound)

/-- Evaluation of `toSeminormComplL` in `UniformSpace.Completion (SeminormCopy N₀)`. -/
theorem toSeminormComplL_apply {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (N₀ : Seminorm 𝕜 E)
    {M : ℝ} (hbound : ∀ x : E, N₀ x ≤ M * ‖x‖) (x : E) :
    (toSeminormComplL N₀ hbound x : UniformSpace.Completion (SeminormCopy N₀)) =
      ((⟨x⟩ : SeminormCopy N₀) : UniformSpace.Completion (SeminormCopy N₀)) := by
  unfold toSeminormComplL
  exact congrFun (UniformSpace.Completion.coe_toComplL (S := 𝕜)) (⟨x⟩ : SeminormCopy N₀)

/-- Norm preservation `‖toSeminormComplL N₀ hbound x‖ = N₀ x`. -/
@[simp]
theorem norm_toSeminormComplL {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (N₀ : Seminorm 𝕜 E)
    {M : ℝ} (hbound : ∀ x : E, N₀ x ≤ M * ‖x‖) (x : E) :
    ‖toSeminormComplL N₀ hbound x‖ = N₀ x := by
  unfold toSeminormComplL
  change ‖((⟨x⟩ : SeminormCopy N₀) : UniformSpace.Completion (SeminormCopy N₀))‖ = N₀ x
  rw [UniformSpace.Completion.norm_coe]; rfl

/-- Quotient-supremum seminorm `u ↦ sSup ({0} ∪ {‖pair u v‖ / ψ v | 0 < ψ v})`. -/
def pairingSupSeminorm {𝕜 : Type*} [NormedField 𝕜] {U V : Type*} [AddCommGroup U] [Module 𝕜 U]
    (pair : U →ₗ[𝕜] (V → 𝕜)) (φ : U → ℝ) (ψ : V → ℝ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_zero : φ 0 = 0) (hdom : ∀ u v, ‖pair u v‖ ≤ φ u * ψ v) : Seminorm 𝕜 U :=
  let S (u : U) : Set ℝ := {0} ∪ {w : ℝ | ∃ v : V, 0 < ψ v ∧ w = ‖pair u v‖ / ψ v}
  have hS_ne (u : U) : (S u).Nonempty := ⟨0, Or.inl rfl⟩
  have hS_bdd (u : U) : BddAbove (S u) := ⟨φ u, by
    rintro w (rfl | ⟨v, hv, rfl⟩); · exact hφ_nn u
    exact (div_le_iff₀ hv).2 (hdom u v)⟩
  let f₀ (u : U) : ℝ := sSup (S u)
  have hf₀_nn (u : U) : 0 ≤ f₀ u := le_csSup (hS_bdd u) (Or.inl rfl)
  have hpos_pair (u : U) {v : V} (hv : 0 < ψ v) : ‖pair u v‖ ≤ f₀ u * ψ v :=
    (div_le_iff₀ hv).1 (le_csSup (hS_bdd u) (Or.inr ⟨v, hv, rfl⟩))
  Seminorm.ofSMulLE f₀
    (le_antisymm ((csSup_le (hS_ne 0) <| by
      rintro w (rfl | ⟨v, hv, rfl⟩); · exact hφ_nn 0
      exact (div_le_iff₀ hv).2 (hdom 0 v)).trans_eq hφ_zero) (hf₀_nn 0))
    (fun x y ↦ csSup_le (hS_ne _) <| by
      rintro w (rfl | ⟨v, hv, rfl⟩); · exact add_nonneg (hf₀_nn x) (hf₀_nn y)
      rw [div_le_iff₀ hv, add_mul, map_add, Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hpos_pair x hv) (hpos_pair y hv)))
    (fun r x ↦ csSup_le (hS_ne _) <| by
      rintro w (rfl | ⟨v, hv, rfl⟩); · exact mul_nonneg (norm_nonneg r) (hf₀_nn x)
      rw [div_le_iff₀ hv, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpos_pair x hv) (norm_nonneg r))

/-- Pointwise domination `pairingSupSeminorm ... u ≤ φ u`. -/
theorem pairingSupSeminorm_le {𝕜 : Type*} [NormedField 𝕜] {U V : Type*} [AddCommGroup U]
    [Module 𝕜 U] (pair : U →ₗ[𝕜] (V → 𝕜)) (φ : U → ℝ) (ψ : V → ℝ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_zero : φ 0 = 0) (hdom : ∀ u v, ‖pair u v‖ ≤ φ u * ψ v) (u : U) :
    pairingSupSeminorm pair φ ψ hφ_nn hφ_zero hdom u ≤ φ u :=
  csSup_le ⟨0, Or.inl rfl⟩ <| by
    rintro w (rfl | ⟨v, hv, rfl⟩); · exact hφ_nn u
    exact (div_le_iff₀ hv).2 (hdom u v)

/-- Tightened pairing bound `‖pair u v‖ ≤ pairingSupSeminorm ... u * ψ v` when `0 ≤ ψ v`. -/
theorem norm_le_pairingSupSeminorm_mul {𝕜 : Type*} [NormedField 𝕜] {U V : Type*} [AddCommGroup U]
    [Module 𝕜 U] (pair : U →ₗ[𝕜] (V → 𝕜)) (φ : U → ℝ) (ψ : V → ℝ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_zero : φ 0 = 0) (hψ_nn : ∀ v, 0 ≤ ψ v) (hdom : ∀ u v, ‖pair u v‖ ≤ φ u * ψ v)
    (u : U) (v : V) :
    ‖pair u v‖ ≤ pairingSupSeminorm pair φ ψ hφ_nn hφ_zero hdom u * ψ v := by
  rcases (hψ_nn v).eq_or_lt with hv0 | hv_pos
  · have h0 := hdom u v; rw [← hv0, mul_zero] at h0 ⊢; exact h0
  · refine (div_le_iff₀ hv_pos).1 (le_csSup ⟨φ u, ?_⟩ (Or.inr ⟨v, hv_pos, rfl⟩))
    rintro w (rfl | ⟨v', hv', rfl⟩); · exact hφ_nn u
    exact (div_le_iff₀ hv').2 (hdom u v')

/-- Tightened pairing bound `|pair u v| ≤ pairingSupSeminorm ... u * ψ v` when `0 ≤ ψ v`. -/
theorem abs_le_pairingSupSeminorm_mul {U V : Type*} [AddCommGroup U] [Module ℝ U]
    (pair : U →ₗ[ℝ] (V → ℝ)) (φ : U → ℝ) (ψ : V → ℝ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_zero : φ 0 = 0) (hψ_nn : ∀ v, 0 ≤ ψ v) (hdom : ∀ u v, |pair u v| ≤ φ u * ψ v)
    (u : U) (v : V) :
    |pair u v| ≤ pairingSupSeminorm pair φ ψ hφ_nn hφ_zero hdom u * ψ v :=
  norm_le_pairingSupSeminorm_mul pair φ ψ hφ_nn hφ_zero hψ_nn hdom u v

/-! ### 5. Pietsch / López Molina–Sánchez Pérez $(p, q)$-dominated operators (`main.tex:162-179`) -/

/-- Pietsch's $(p, q)$-dominated operators $\mathcal{D}_{(p, q)}(E, F)$ (`main.tex:162-164`). -/
@[expose]
def IsPQDominated (p q : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    Prop :=
  IsRPQSumming (p⁻¹ + q⁻¹)⁻¹ p q T

/-- Pietsch's $(p, q)$-dominated quasi-norm $D_{(p, q)}(T)$ (`main.tex:162-164`). -/
@[expose]
def pqDominatedNorm (p q : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    ℝ :=
  rpqSummingNorm (p⁻¹ + q⁻¹)⁻¹ p q T

/-- Definitional unfolding of `pqDominatedNorm`. -/
theorem pqDominatedNorm_def (p q : ℝ≥0∞) {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : pqDominatedNorm p q T = rpqSummingNorm (p⁻¹ + q⁻¹)⁻¹ p q T := rfl

private lemma isRPQSummingWith_top_right_iff {p : ℝ≥0∞} (hp0 : 0 < p) {C : ℝ}
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsRPQSummingWith p p ∞ C T ↔ IsPSummingLinearWith p C T := by
  refine and_congr_right fun hC ↦ ⟨fun h m x ↦ ?_, fun h m x b ↦ ?_⟩
  · choose b hb_norm hb_app using fun j : Fin m ↦ (by
      by_cases hTx : T (x j) = 0; · exact ⟨0, by simp, by simp [hTx]⟩
      obtain ⟨b, hbn, hba⟩ := exists_dual_vector 𝕜 (T (x j)) (norm_ne_zero_iff.2 hTx)
      exact ⟨b, hbn.le, by rw [hba, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]⟩ :
        ∃ b : StrongDual 𝕜 F, ‖b‖ ≤ 1 ∧ ‖b (T (x j))‖ = ‖T (x j)‖)
    have hb_weak : weakSeqLpNorm (E := F.dual) ∞ b ≤ 1 :=
      (weakSeqLpNorm_le_iff (E := F.dual) ENNReal.zero_lt_top b).2 fun ψ hψ ↦
        (seqLpNorm_top_le_iff zero_le_one _).2 fun j ↦ by
          simpa only [one_mul] using (ψ.le_of_opNorm_le hψ (b j)).trans (by simpa using hb_norm j)
    have h1 := h m x b
    rw [seqLpNorm_congr_norm hp0 (v := fun j ↦ ‖T (x j)‖)
      fun j ↦ by rw [hb_app j, Real.norm_eq_abs, abs_norm]] at h1
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg hC (weakSeqLpNorm_nonneg p x)) hb_weak)
  · refine (seqLpNorm_mono_norm hp0
      (v := fun j ↦ weakSeqLpNorm (E := F.dual) ∞ b • ‖T (x j)‖) fun j ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (weakSeqLpNorm_nonneg (E := F.dual) ∞ b), abs_norm]
        exact ((b j).le_opNorm (T (x j))).trans
          (mul_le_mul_of_nonneg_right (norm_le_weakSeqLpNorm_top (E := F.dual) b j)
            (norm_nonneg _))).trans ?_
    rw [seqLpNorm_smul hp0, Real.norm_eq_abs,
      abs_of_nonneg (weakSeqLpNorm_nonneg (E := F.dual) ∞ b)]
    exact (mul_le_mul_of_nonneg_left (h m x) (weakSeqLpNorm_nonneg (E := F.dual) ∞ b)).trans_eq
      (by ring)

/-- Special case $q = \infty$ (`main.tex:164`): $\mathcal{D}_{(p, \infty)} = \Pi_p$. -/
theorem isPQDominated_top_iff {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : IsPQDominated p ∞ T ↔ IsPSummingLinear p T := by
  simp [IsPQDominated, IsRPQSumming, IsPSummingLinear, isRPQSummingWith_top_right_iff hp0 T]

/-- Special case $q = \infty$ norm identity (`main.tex:164`): $D_{(p, \infty)}(T) = \pi_p(T)$. -/
theorem pqDominatedNorm_top_eq {p : ℝ≥0∞} (hp0 : 0 < p) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    pqDominatedNorm p ∞ T = pSummingLinearNorm p T := by
  simp [pqDominatedNorm, rpqSummingNorm, pSummingLinearNorm, isRPQSummingWith_top_right_iff hp0 T]

private lemma exists_norm_le_one_sub_le_norm {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜}
    (φ : StrongDual 𝕜 E) {δ : ℝ} (hδ : 0 < δ) : ∃ x : E, ‖x‖ ≤ 1 ∧ ‖φ‖ - δ ≤ ‖φ x‖ := by
  by_contra! hlt; rcases le_or_gt (‖φ‖ - δ) 0 with hnp | hpos
  · exact (hlt 0 (by simp)).not_ge (by simpa using hnp)
  · refine (φ.opNorm_le_bound hpos.le fun y ↦ ?_).not_gt (sub_lt_self _ hδ)
    rcases (norm_nonneg y).eq_or_lt with hy0 | hypos
    · rw [norm_le_zero_iff.1 hy0.ge]; simp
    · have h1 := (hlt ((RCLike.ofReal ‖y‖⁻¹ : 𝕜) • y) (by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hypos),
          inv_mul_cancel₀ hypos.ne'])).le
      rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hypos),
        inv_mul_le_iff₀ hypos] at h1
      simpa [mul_comm] using h1

private lemma isRPQSummingWith_top_left_iff {q : ℝ≥0∞} (hq0 : 0 < q) {C : ℝ}
    {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsRPQSummingWith q ∞ q C T ↔
      IsPSummingLinearWith (E := F.dual) (F := E.dual) q C (dualAdj T) := by
  refine and_congr_right fun hC ↦ ⟨fun h m b ↦ ?_, fun h m x b ↦ ?_⟩
  · set K := C * weakSeqLpNorm (E := F.dual) q b
    have hK := mul_nonneg hC (weakSeqLpNorm_nonneg (E := F.dual) q b)
    have hδ_le {δ : ℝ} (hδ : 0 < δ) :
        seqLpNorm q (fun j ↦ max (‖dualAdj T (b j)‖ - δ) 0) ≤ K := by
      choose x hx_norm hx_app using fun j : Fin m ↦
        exists_norm_le_one_sub_le_norm (dualAdj T (b j)) hδ
      have hx_weak : weakSeqLpNorm ∞ x ≤ 1 := (weakSeqLpNorm_le_iff ENNReal.zero_lt_top x).2
        fun φ hφ ↦ (seqLpNorm_top_le_iff zero_le_one _).2 fun j ↦ by
          have h1 : ‖φ (x j)‖ ≤ 1 * ‖x j‖ := φ.le_of_opNorm_le hφ (x j)
          linarith [hx_norm j]
      refine (seqLpNorm_mono_norm hq0 (v := fun j ↦ b j (T (x j))) fun j ↦ ?_).trans
        ((h m x b).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hx_weak)
          (weakSeqLpNorm_nonneg (E := F.dual) q b)))
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hx_app j) (norm_nonneg _)
    rcases eq_or_ne q ∞ with rfl | hq_top
    · refine (seqLpNorm_top_le_iff hK _).2 fun j ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [Real.norm_eq_abs, abs_norm]
      have hj := (norm_le_seqLpNorm ENNReal.zero_lt_top _ j).trans (hδ_le hδ)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hj
      linarith [le_max_left (‖dualAdj T (b j)‖ - δ) 0]
    · have hqp := ENNReal.toReal_pos hq0.ne' hq_top
      let g (j : Fin m) (δ : ℝ) := (max (‖dualAdj T (b j)‖ - δ) 0) ^ q.toReal
      have hg (j : Fin m) : Continuous (g j) :=
        ((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦ Or.inr hqp.le
      let Fδ (δ : ℝ) := (∑ j : Fin m, g j δ) ^ (1 / q.toReal)
      have hsum_cont : Continuous (fun δ : ℝ ↦ ∑ j : Fin m, g j δ) := by fun_prop
      have hcont : Continuous Fδ := hsum_cont.rpow_const fun _ ↦ Or.inr (one_div_pos.2 hqp).le
      rw [show seqLpNorm q (fun j ↦ ‖dualAdj T (b j)‖) = Fδ 0 by
        simp only [Fδ, g, seqLpNorm, hq_top, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_norm]
        congr 1; exact sum_congr rfl fun _ _ ↦ by rw [max_eq_left (norm_nonneg _)]]
      refine le_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ))) ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have h1 := hδ_le hδ; rw [seqLpNorm_of_ne_top hq_top] at h1
      refine (le_of_eq ?_).trans h1; dsimp only [Fδ, g]; congr 1
      exact sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  · refine (seqLpNorm_mono_norm hq0 (v := fun j ↦ weakSeqLpNorm ∞ x • ‖dualAdj T (b j)‖)
      fun j ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weakSeqLpNorm_nonneg ∞ x),
          abs_norm, mul_comm]
        exact ((dualAdj T (b j)).le_opNorm (x j)).trans
          (mul_le_mul_of_nonneg_left (norm_le_weakSeqLpNorm_top x j) (norm_nonneg _))).trans ?_
    rw [seqLpNorm_smul hq0, Real.norm_eq_abs, abs_of_nonneg (weakSeqLpNorm_nonneg ∞ x)]
    exact (mul_le_mul_of_nonneg_left (h m b) (weakSeqLpNorm_nonneg ∞ x)).trans_eq (by ring)

/-- Symmetric $p = \infty$ characterization: $T \in \mathcal{D}_{(\infty, q)} \leftrightarrow
T^* \in \Pi_q$ across all $0 < q \le \infty$. -/
theorem isPQDominated_top_left_iff {q : ℝ≥0∞} (hq0 : 0 < q) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsPQDominated ∞ q T ↔ IsPSummingLinear (E := F.dual) (F := E.dual) q (dualAdj T) := by
  simp [IsPQDominated, IsRPQSumming, IsPSummingLinear, isRPQSummingWith_top_left_iff hq0 T]

/-- Symmetric $p = \infty$ norm identity: $D_{(\infty, q)}(T) = \pi_q(T^*)$ ($0 < q \le \infty$). -/
theorem pqDominatedNorm_top_left_eq {q : ℝ≥0∞} (hq0 : 0 < q) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    pqDominatedNorm ∞ q T = pSummingLinearNorm (E := F.dual) (F := E.dual) q (dualAdj T) := by
  simp [pqDominatedNorm, rpqSummingNorm, pSummingLinearNorm, isRPQSummingWith_top_left_iff hq0 T]

/-- Sufficiency of bilinear factorization for $(p, q)$-domination across $0 < p, q \le \infty$. -/
theorem isPQDominated_of_factor {p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q) {𝕜 : Type} [RCLike 𝕜]
    {E F G H : BanachSpace 𝕜} {T : E →L[𝕜] F} (S₁ : E →L[𝕜] G) (S₂ : StrongDual 𝕜 F →L[𝕜] H)
    {C : ℝ} (hS₁ : IsPSummingLinear p S₁) (hS₂ : IsPSummingLinear (E := F.dual) q S₂) (hC : 0 ≤ C)
    (hdom : ∀ (x : E) (b : StrongDual 𝕜 F), ‖b (T x)‖ ≤ C * ‖S₁ x‖ * ‖S₂ b‖) :
    IsPQDominated p q T := by
  obtain ⟨C₁, hC₁, hS₁_seq⟩ := hS₁; obtain ⟨C₂, hC₂, hS₂_seq⟩ := hS₂; set r := (p⁻¹ + q⁻¹)⁻¹
  have hr0 : 0 < r := pos_iff_ne_zero.2 <| ENNReal.inv_ne_zero.2
    (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hp0.ne', ENNReal.inv_ne_top.2 hq0.ne'⟩)
  refine ⟨C * C₁ * C₂, by positivity, fun m x b ↦ ?_⟩
  refine (seqLpNorm_mono_norm hr0 (v := fun j ↦ C • (‖S₁ (x j)‖ * ‖S₂ (b j)‖)) fun j ↦ by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC, abs_norm, abs_norm]
    exact (hdom (x j) (b j)).trans_eq (mul_assoc _ _ _)).trans ?_
  rw [seqLpNorm_smul hr0, Real.norm_eq_abs, abs_of_nonneg hC]
  exact (mul_le_mul_of_nonneg_left ((seqLpNorm_mul_le hp0 hq0 (by simp [r]) _ _).trans
    (mul_le_mul (hS₁_seq m x) (hS₂_seq m b) (seqLpNorm_nonneg q _)
      (mul_nonneg hC₁ (weakSeqLpNorm_nonneg p x)))) hC).trans_eq (by ring)

private lemma dualIntegral_rpow_le_norm {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {s : ℝ}
    (hs : 0 < s) (μ : Measure (DualUnitBall E)) [IsProbabilityMeasure μ] (x : E) :
    (∫ a : DualUnitBall E, ‖a x‖ ^ s ∂μ) ^ (1 / s) ≤ ‖x‖ := by
  have hint : Integrable (fun a : DualUnitBall E ↦ ‖a x‖ ^ s) μ :=
    (evalDualRpow x hs.le).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle : ∫ a : DualUnitBall E, ‖a x‖ ^ s ∂μ ≤ ‖x‖ ^ s :=
    (integral_mono hint (integrable_const (‖x‖ ^ s)) fun a ↦
      Real.rpow_le_rpow (norm_nonneg _) (a.norm_apply_le x) hs.le).trans_eq (by simp)
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hle
    (one_div_pos.2 hs).le).trans_eq
    (by rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hs.ne', Real.rpow_one])

/-- **Proposition 3** (`main.tex:168-179`): López Molina–Sánchez Pérez characterization of
$(p, q)$-dominated operators across the full range $0 < p, q \le \infty$. -/
theorem pqDominated_iff_factor {p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q) {𝕜 : Type} [RCLike 𝕜]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    IsPQDominated p q T ↔
      ∃ (G H : BanachSpace 𝕜) (S₁ : E →L[𝕜] G) (S₂ : StrongDual 𝕜 F →L[𝕜] H) (C : ℝ),
        IsPSummingLinear p S₁ ∧ IsPSummingLinear (E := F.dual) q S₂ ∧ 0 < C ∧
        ∀ (x : E) (b : StrongDual 𝕜 F), ‖b (T x)‖ ≤ C * ‖S₁ x‖ * ‖S₂ b‖ := by
  refine ⟨fun hT ↦ ?_, fun ⟨G, H, S₁, S₂, C, hS₁, hS₂, hC, hdom⟩ ↦
    isPQDominated_of_factor hp0 hq0 S₁ S₂ hS₁ hS₂ hC.le hdom⟩
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact ⟨F, F.dual, T, ContinuousLinearMap.id 𝕜 F.dual, 1, (isPQDominated_top_iff hp0 T).1 hT,
      isPSummingLinear_top (E := F.dual) (F := F.dual) _, one_pos, fun x b ↦ by
        simpa [mul_comm] using b.le_opNorm (T x)⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact ⟨E, E.dual, ContinuousLinearMap.id 𝕜 E, dualAdj T, 1, isPSummingLinear_top _,
      (isPQDominated_top_left_iff hq0 T).1 hT, one_pos, fun x b ↦ by
        simpa [mul_comm] using (dualAdj T b).le_opNorm x⟩
  obtain ⟨C₀, _, hseq⟩ := hT
  have hp_inv := ENNReal.inv_ne_top.2 hp0.ne'; have hq_inv := ENNReal.inv_ne_top.2 hq0.ne'
  set r := (p⁻¹ + q⁻¹)⁻¹
  have hr0 : r ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨hp_inv, hq_inv⟩)
  have hr_top : r ≠ ∞ := ENNReal.inv_ne_top.2 (lt_of_lt_of_le (ENNReal.inv_pos.2 hp_top)
    le_self_add).ne'
  have hrp := ENNReal.toReal_pos hr0 hr_top; have hpp := ENNReal.toReal_pos hp0.ne' hp_top
  have hqp := ENNReal.toReal_pos hq0.ne' hq_top
  have hrel : 1 / r.toReal = (1 - 0) / p.toReal + (1 - 0) / q.toReal := by
    simpa [ENNReal.toReal_inv, one_div] using (by
      rw [show r⁻¹ = p⁻¹ + q⁻¹ by simp [r], ENNReal.toReal_add hp_inv hq_inv] :
        r⁻¹.toReal = p⁻¹.toReal + q⁻¹.toReal)
  set C := max C₀ 1; have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right C₀ 1)
  obtain ⟨μ, τ, hμ, -, hτ, -, hdom⟩ := (linearDominated_seq_iff_measure hpp hqp le_rfl
    zero_lt_one le_rfl zero_lt_one hrp hrel hC_pos.le T).1 fun m x b ↦ by
      have h := hseq m x b
      simp only [seqLpNorm, hr_top, ↓reduceIte, weakSeqLpNorm_eq_linearDeltaNorm_zero hp0 hp_top,
        weakSeqLpNorm_eq_linearDeltaNorm_zero (E := F.dual) hq0 hq_top] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (linearDeltaNorm_nonneg p.toReal 0 x))
        (linearDeltaNorm_nonneg q.toReal 0 b))
  let Φ (x : E) := (∫ a : DualUnitBall E, ‖a x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)
  let Ψ (b : F.dual) := (∫ ψ : DualUnitBall F.dual, ‖ψ b‖ ^ q.toReal ∂τ) ^ (1 / q.toReal)
  have hΦ_nn (x : E) : 0 ≤ Φ x := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hΨ_nn (b : F.dual) : 0 ≤ Ψ b := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hΦ_le (x : E) : Φ x ≤ ‖x‖ := dualIntegral_rpow_le_norm hpp μ x
  have hΨ_le (b : F.dual) : Ψ b ≤ ‖b‖ := dualIntegral_rpow_le_norm (E := F.dual) hqp τ b
  have hΦ0 : Φ 0 = 0 := le_antisymm (by simpa using hΦ_le 0) (hΦ_nn 0)
  have hΨ0 : Ψ 0 = 0 := le_antisymm (by simpa using hΨ_le 0) (hΨ_nn 0)
  have hdom' (x : E) (b : F.dual) : ‖b (T x)‖ ≤ (C * Φ x) * Ψ b := by
    simpa [Φ, Ψ, sub_zero, div_one, one_div] using hdom x b
  let pair₁ : E →ₗ[𝕜] (F.dual → 𝕜) :=
    { toFun := fun x b ↦ b (T x)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let N₁ := pairingSupSeminorm pair₁ (fun x ↦ C * Φ x) Ψ
    (fun x ↦ mul_nonneg hC_pos.le (hΦ_nn x)) (by simp [hΦ0]) hdom'
  have hN₁_le (x : E) : N₁ x ≤ C * Φ x := pairingSupSeminorm_le _ _ _ _ _ _ x
  have hpair₁ (x : E) (b : F.dual) : ‖b (T x)‖ ≤ N₁ x * Ψ b :=
    norm_le_pairingSupSeminorm_mul pair₁ (fun x ↦ C * Φ x) Ψ _ _ hΨ_nn hdom' x b
  let pair₂ : F.dual →ₗ[𝕜] (E → 𝕜) :=
    { toFun := fun b x ↦ b (T x)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let N₂ := pairingSupSeminorm pair₂ Ψ N₁ hΨ_nn hΨ0
    fun b x ↦ (hpair₁ x b).trans_eq (mul_comm _ _)
  have hN₂_le (b : F.dual) : N₂ b ≤ Ψ b := pairingSupSeminorm_le _ _ _ _ _ _ b
  let S₁ := toSeminormComplL N₁ (M := C)
    fun x ↦ (hN₁_le x).trans (mul_le_mul_of_nonneg_left (hΦ_le x) hC_pos.le)
  let S₂ := toSeminormComplL (E := F.dual) N₂ (M := 1)
    fun b ↦ (hN₂_le b).trans ((hΨ_le b).trans_eq (one_mul ‖b‖).symm)
  refine ⟨seminormComplSpace N₁, seminormComplSpace N₂, S₁, S₂, 1,
    ⟨C, isPSummingLinearWith_of_measure hp0 hp_top hC_pos.le μ fun x ↦ by
      rw [norm_toSeminormComplL]; exact hN₁_le x⟩,
    ⟨1, isPSummingLinearWith_of_measure (E := F.dual) hq0 hq_top zero_le_one τ fun b ↦ by
      rw [norm_toSeminormComplL, one_mul]; exact hN₂_le b⟩,
    one_pos, fun x b ↦ ?_⟩
  rw [norm_toSeminormComplL, norm_toSeminormComplL, one_mul, mul_comm (N₁ x)]
  exact norm_le_pairingSupSeminorm_mul pair₂ Ψ N₁ hΨ_nn hΨ0 (apply_nonneg N₁) _ b x

/-- The identity on $\mathbb{R}$ is $(p, q)$-dominated for all $0 < p, q \le \infty$, yet cannot
satisfy $|b(Tx)| \le C \|S_1 x\| \|S_2 x\|$ with RHS independent of $b \in \mathbb{R}^*$. -/
theorem not_pqDominated_literal_typo {p q : ℝ≥0∞} (hp0 : 0 < p) (hq0 : 0 < q) :
    IsPQDominated p q (ContinuousLinearMap.id ℝ realBanach) ∧
      ¬ ∃ (G H : RealBanachSpace) (S₁ : realBanach →L[ℝ] G) (S₂ : realBanach →L[ℝ] H) (C : ℝ),
        0 < C ∧ ∀ (x : realBanach) (b : StrongDual ℝ realBanach),
          |b (ContinuousLinearMap.id ℝ realBanach x)| ≤ C * ‖S₁ x‖ * ‖S₂ x‖ := by
  refine ⟨?_, fun ⟨G, H, S₁, S₂, C, hC, hdom⟩ ↦ ?_⟩
  · rw [IsPQDominated, show ContinuousLinearMap.id ℝ realBanach =
        (ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ realBanach).smulRight (1 : realBanach) from
      ContinuousLinearMap.ext fun x : realBanach ↦ by change x = x * 1; ring]
    exact ⟨_, isRPQSummingWith_rankOne hp0 hq0 (by simp) _ _⟩
  · set M := C * ‖S₁ (1 : realBanach)‖ * ‖S₂ (1 : realBanach)‖; have hM : 0 ≤ M := by positivity
    have hb := hdom (1 : realBanach) ((M + 1) • ContinuousLinearMap.id ℝ ℝ)
    have hval : |((M + 1) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ realBanach)
        (ContinuousLinearMap.id ℝ realBanach (1 : realBanach))| = M + 1 := by
      change |(M + 1) * 1| = M + 1; rw [mul_one, abs_of_pos (by linarith)]
    linarith

end Papers.arxiv_1806_06060
