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

public import Papers.arxiv_1806_04636.QuasiBernoulliTilted

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Cross-Entropy Limit and Differentiability of `tau` at `p = 1`

Formalization of the shift cross-entropy $h_\mu(\nu)$, the KL-divergence inequality
$\tau_\mu(p) \le (p - 1) h_\mu(\mu_p)$, weak convergence $\mu_p \to \mu_1$ on cylinders via
ergodicity of $\mu_1$, and existence of $\tau_\mu'(1)$ (Heurteaux `[H2]`), from Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 985–987), proved under standard Lean axioms.

## Source correspondence

- `main.tex:985-987`: `shiftCrossEntropy`, `quasientropyLimit`,
  `tendsto_and_bound_shiftCrossEntropy`, `tau_le_mul_quasientropyLimit`,
  `tendsto_tiltedShiftProb_real_wordCyl`, `hasDerivAt_tau_one_of_pos`, `exists_hasDerivAt_tau_one`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

/-! ### 1. Cross-Entropy, KL Bound, Weak Convergence, and Differentiability at $p = 1$ -/

section QuasientropyAndDeriv

/-- Level-$m$ shift cross-entropy $\sum_{|w|=m} \nu(w) \log_2 \mu(w)$. -/
noncomputable def shiftCrossEntropy (μ ν : Measure CantorSeq) (m : ℕ) : ℝ :=
  ∑ w ∈ wordsOfLength m, ν.real (wordCyl w) * Real.logb 2 (μ.real (wordCyl w))

/-- Definitional unfolding of `shiftCrossEntropy`. -/
theorem shiftCrossEntropy_def (μ ν : Measure CantorSeq) (m : ℕ) :
    shiftCrossEntropy μ ν m =
      ∑ w ∈ wordsOfLength m, ν.real (wordCyl w) * Real.logb 2 (μ.real (wordCyl w)) := by rfl

/-- Asymptotic cross-entropy rate
$\lim_{m \to \infty} \frac{1}{m} \sum_{|w|=m} \nu(w) \log_2 \mu(w)$. -/
noncomputable def quasientropyLimit (μ ν : Measure CantorSeq) : ℝ :=
  Filter.limUnder Filter.atTop (fun m ↦ shiftCrossEntropy μ ν m / m)

/-- Definitional unfolding of `quasientropyLimit`. -/
theorem quasientropyLimit_def (μ ν : Measure CantorSeq) :
    quasientropyLimit μ ν =
      Filter.limUnder Filter.atTop (fun m ↦ shiftCrossEntropy μ ν m / m) := by rfl

/-- Convergence and $O(1/m)$ error bound for `shiftCrossEntropy` for any shift-invariant
probability measure $\nu$. -/
theorem tendsto_and_bound_shiftCrossEntropy {μ ν : Measure CantorSeq}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true]))
    (hinv : MeasurePreserving cantorShift ν ν) :
    Tendsto (fun m ↦ shiftCrossEntropy μ ν m / m) atTop (𝓝 (quasientropyLimit μ ν)) ∧
      ∀ m : ℕ, 1 ≤ m → |quasientropyLimit μ ν - shiftCrossEntropy μ ν m / m| ≤
        Real.logb 2 C / m := by
  have ⟨hC1, hQB_mul⟩ := (isQuasiBernoulliMeasure_iff μ C).mp hQB
  have hpos' : ∀ b : Bool, 0 < μ (wordCyl [b]) := Bool.forall_bool.mpr ⟨hpos.1, hpos.2⟩
  have hK : 0 ≤ Real.logb 2 C := Real.logb_nonneg one_lt_two hC1
  have hf : ∀ m n, shiftCrossEntropy μ ν m + shiftCrossEntropy μ ν n - Real.logb 2 C ≤
        shiftCrossEntropy μ ν (m + n) ∧
      shiftCrossEntropy μ ν (m + n) ≤
        shiftCrossEntropy μ ν m + shiftCrossEntropy μ ν n + Real.logb 2 C := by
    intro m n
    have hrow : ∀ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, ν.real (wordCyl (u ++ v)) =
        ν.real (wordCyl u) := fun u _ ↦ by
      have h := congrArg ENNReal.toReal (measure_wordCyl_eq_sum_append ν u n)
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _)] at h; exact h.symm
    have hcol : ∀ v ∈ wordsOfLength n, ∑ u ∈ wordsOfLength m, ν.real (wordCyl (u ++ v)) =
        ν.real (wordCyl v) := fun v _ ↦ by
      have hpre : cantorShift^[m] ⁻¹' wordCyl v = ⋃ u ∈ wordsOfLength m, wordCyl (u ++ v) := by
        ext x; simp only [mem_preimage, wordCyl_append, mem_inter_iff, mem_iUnion, exists_prop]
        exact ⟨fun hx ↦ ⟨List.ofFn (fun i : Fin m ↦ x.toSeq i.1),
          mem_wordsOfLength.mpr (by simp),
          mem_wordCyl_iff_ofFn.mpr (List.ext_getElem (by simp) fun i hi _ ↦ by simp),
          by simpa using hx⟩, by rintro ⟨u, hu, _, hx⟩; simpa [mem_wordsOfLength.mp hu] using hx⟩
      have hmeas :
          ν (cantorShift^[m] ⁻¹' wordCyl v) = ∑ u ∈ wordsOfLength m, ν (wordCyl (u ++ v)) := by
        rw [hpre, measure_biUnion_finset]
        · intro u₁ hu₁ u₂ hu₂ hne
          refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
          simp only [wordCyl_append, mem_inter_iff, mem_preimage] at h1 h2
          exact (pairwiseDisjoint_wordCyl m hu₁ hu₂ hne).le_bot ⟨h1.1, h2.1⟩
        · intro _ _; exact measurableSet_wordCyl _
      rw [(hinv.iterate m).measure_preimage (measurableSet_wordCyl v).nullMeasurableSet] at hmeas
      have hreal := congrArg ENNReal.toReal hmeas
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _)] at hreal; exact hreal.symm
    have htot : ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, ν.real (wordCyl (u ++ v)) = 1 := by
      rw [Finset.sum_congr rfl fun u hu ↦ hrow u hu, sum_real_wordCyl_eq_one ν m]
    have hsum_m : ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n,
        ν.real (wordCyl (u ++ v)) * Real.logb 2 (μ.real (wordCyl u)) =
          shiftCrossEntropy μ ν m := by
      calc ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n,
            ν.real (wordCyl (u ++ v)) * Real.logb 2 (μ.real (wordCyl u))
        _ = ∑ u ∈ wordsOfLength m,
              (∑ v ∈ wordsOfLength n, ν.real (wordCyl (u ++ v))) *
                Real.logb 2 (μ.real (wordCyl u)) :=
            Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ u ∈ wordsOfLength m, ν.real (wordCyl u) * Real.logb 2 (μ.real (wordCyl u)) :=
            Finset.sum_congr rfl fun u hu ↦ by rw [hrow u hu]
        _ = shiftCrossEntropy μ ν m := (shiftCrossEntropy_def μ ν m).symm
    have hsum_n : ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n,
        ν.real (wordCyl (u ++ v)) * Real.logb 2 (μ.real (wordCyl v)) =
          shiftCrossEntropy μ ν n := by
      calc ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n,
            ν.real (wordCyl (u ++ v)) * Real.logb 2 (μ.real (wordCyl v))
        _ = ∑ v ∈ wordsOfLength n, ∑ u ∈ wordsOfLength m,
              ν.real (wordCyl (u ++ v)) * Real.logb 2 (μ.real (wordCyl v)) := Finset.sum_comm
        _ = ∑ v ∈ wordsOfLength n,
              (∑ u ∈ wordsOfLength m, ν.real (wordCyl (u ++ v))) *
                Real.logb 2 (μ.real (wordCyl v)) :=
            Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ v ∈ wordsOfLength n, ν.real (wordCyl v) * Real.logb 2 (μ.real (wordCyl v)) :=
            Finset.sum_congr rfl fun v hv ↦ by rw [hcol v hv]
        _ = shiftCrossEntropy μ ν n := (shiftCrossEntropy_def μ ν n).symm
    have hlog_bd (u v : List Bool) :
        Real.logb 2 (μ.real (wordCyl u)) + Real.logb 2 (μ.real (wordCyl v)) - Real.logb 2 C ≤
          Real.logb 2 (μ.real (wordCyl (u ++ v))) ∧
        Real.logb 2 (μ.real (wordCyl (u ++ v))) ≤
          Real.logb 2 (μ.real (wordCyl u)) + Real.logb 2 (μ.real (wordCyl v)) +
            Real.logb 2 C := by
      have hu := wordCyl_real_pos_of_pos hQB hpos' u
      have hv := wordCyl_real_pos_of_pos hQB hpos' v
      have huv := wordCyl_real_pos_of_pos hQB hpos' (u ++ v)
      have hCpos : 0 < C := zero_lt_one.trans_le hC1
      constructor
      · have h1 := (Real.logb_le_logb one_lt_two
          (mul_pos (mul_pos (inv_pos.mpr hCpos) hu) hv) huv).mpr (hQB_mul u v).1
        rw [Real.logb_mul (mul_pos (inv_pos.mpr hCpos) hu).ne' hv.ne',
          Real.logb_mul (inv_pos.mpr hCpos).ne' hu.ne', Real.logb_inv] at h1; linarith
      · have h2 := (Real.logb_le_logb one_lt_two huv
          (mul_pos (mul_pos hCpos hu) hv)).mpr (hQB_mul u v).2
        rw [Real.logb_mul (mul_pos hCpos hu).ne' hv.ne', Real.logb_mul hCpos.ne' hu.ne'] at h2
        linarith
    rw [shiftCrossEntropy_def μ ν (m + n), sum_wordsOfLength_add]
    refine ⟨?_, ?_⟩
    · calc shiftCrossEntropy μ ν m + shiftCrossEntropy μ ν n - Real.logb 2 C
        _ = ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, ν.real (wordCyl (u ++ v)) *
              (Real.logb 2 (μ.real (wordCyl u)) + Real.logb 2 (μ.real (wordCyl v)) -
                Real.logb 2 C) := by
            simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            rw [hsum_m, hsum_n]
            simp_rw [← Finset.sum_mul, htot, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (hlog_bd u v).1 ENNReal.toReal_nonneg
    · calc _ ≤ ∑ u ∈ wordsOfLength m, ∑ v ∈ wordsOfLength n, ν.real (wordCyl (u ++ v)) *
              (Real.logb 2 (μ.real (wordCyl u)) + Real.logb 2 (μ.real (wordCyl v)) +
                Real.logb 2 C) := Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (hlog_bd u v).2 ENNReal.toReal_nonneg
        _ = shiftCrossEntropy μ ν m + shiftCrossEntropy μ ν n + Real.logb 2 C := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            rw [hsum_m, hsum_n]
            simp_rw [← Finset.sum_mul, htot, one_mul]
  simpa [quasientropyLimit_def] using almostAdditive_tendsto_and_bound hK hf

/-- KL-divergence bound $\tau_\mu(p) \le (p - 1) h_\mu(\mu_p)$. -/
theorem tau_le_mul_quasientropyLimit {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (p : ℝ) :
    tau μ p ≤ (p - 1) * quasientropyLimit μ (tiltedShiftProb μ hQB hpos p) := by
  let μp := tiltedShiftProb μ hQB hpos p
  let μ₀ := tiltedShiftProb μ hQB hpos 1
  have hpos' : ∀ b : Bool, 0 < μ (wordCyl [b]) := Bool.forall_bool.mpr ⟨hpos.1, hpos.2⟩
  have hCpos : 0 < C := zero_lt_one.trans_le ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
  have h2pos : (0 : ℝ) < 2 := zero_lt_two
  have ht := (tendsto_and_bound_shiftCrossEntropy hQB hpos
    (measurePreserving_tiltedShiftProb μ hQB hpos p)).1
  have hlim_rhs : Tendsto (fun m : ℕ ↦ (p - 1) * (shiftCrossEntropy μ μp m / m) +
        ((5 * |p| + 5) * Real.logb 2 C) / m) atTop (𝓝 ((p - 1) * quasientropyLimit μ μp)) := by
    simpa using (ht.const_mul (p - 1)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
    (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos (w : List Bool) : 0 < μp.real (wordCyl w) :=
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hCpos _) (Real.rpow_pos_of_pos
      (wordCyl_real_pos_of_pos hQB hpos' w) p)) (Real.rpow_pos_of_pos h2pos _)).trans_le
      (tiltedShiftProb_wordCyl_bounds μ hQB hpos p w).1
  have h0_pos (w : List Bool) : 0 < μ₀.real (wordCyl w) :=
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hCpos _) (Real.rpow_pos_of_pos
      (wordCyl_real_pos_of_pos hQB hpos' w) 1)) (Real.rpow_pos_of_pos h2pos _)).trans_le
      (tiltedShiftProb_wordCyl_bounds μ hQB hpos 1 w).1
  have hKL : 0 ≤ ∑ w ∈ wordsOfLength m,
      μp.real (wordCyl w) * Real.logb 2 (μp.real (wordCyl w) / μ₀.real (wordCyl w)) := by
    have hsum_ge : 0 ≤ ∑ w ∈ wordsOfLength m,
        μp.real (wordCyl w) * Real.log (μp.real (wordCyl w) / μ₀.real (wordCyl w)) := by
      have h1 : ∑ w ∈ wordsOfLength m, (μp.real (wordCyl w) - μ₀.real (wordCyl w)) ≤
          ∑ w ∈ wordsOfLength m,
            μp.real (wordCyl w) * Real.log (μp.real (wordCyl w) / μ₀.real (wordCyl w)) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hlog := Real.log_le_sub_one_of_pos (div_pos (h0_pos w) (hp_pos w))
        rw [← inv_div, Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) (hp_pos w).le
        rw [neg_sub, mul_sub, mul_one, inv_div, mul_div_cancel₀ _ (hp_pos w).ne'] at hmul
        exact hmul
      rwa [Finset.sum_sub_distrib, sum_real_wordCyl_eq_one μp m,
        sum_real_wordCyl_eq_one μ₀ m, sub_self] at h1
    rw [show ∑ w ∈ wordsOfLength m,
        μp.real (wordCyl w) * Real.logb 2 (μp.real (wordCyl w) / μ₀.real (wordCyl w)) =
        (∑ w ∈ wordsOfLength m,
          μp.real (wordCyl w) * Real.log (μp.real (wordCyl w) / μ₀.real (wordCyl w))) / Real.log 2
        from by simp_rw [Real.logb, mul_div_assoc', ← Finset.sum_div]]
    exact div_nonneg hsum_ge (Real.log_pos one_lt_two).le
  have hterm_ub : ∀ w ∈ wordsOfLength m,
      μp.real (wordCyl w) * Real.logb 2 (μp.real (wordCyl w) / μ₀.real (wordCyl w)) ≤
        μp.real (wordCyl w) * ((5 * |p| + 5) * Real.logb 2 C +
          (p - 1) * Real.logb 2 (μ.real (wordCyl w)) - m * tau μ p) := fun w hw ↦ by
    have hwμ := wordCyl_real_pos_of_pos hQB hpos' w
    have hbd_p := tiltedShiftProb_wordCyl_bounds μ hQB hpos p w
    have hbd_1 := tiltedShiftProb_wordCyl_bounds μ hQB hpos 1 w
    have hl1 : Real.logb 2 (μp.real (wordCyl w)) ≤
        5 * |p| * Real.logb 2 C + p * Real.logb 2 (μ.real (wordCyl w)) - m * tau μ p := by
      have h0 := (Real.logb_le_logb one_lt_two (hp_pos w)
        (mul_pos (mul_pos (Real.rpow_pos_of_pos hCpos _) (Real.rpow_pos_of_pos hwμ _))
          (Real.rpow_pos_of_pos h2pos _))).mpr hbd_p.2
      rw [Real.logb_mul (mul_pos (Real.rpow_pos_of_pos hCpos _)
        (Real.rpow_pos_of_pos hwμ _)).ne' (Real.rpow_pos_of_pos h2pos _).ne',
        Real.logb_mul (Real.rpow_pos_of_pos hCpos _).ne' (Real.rpow_pos_of_pos hwμ _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos hCpos, Real.logb_rpow_eq_mul_logb_of_pos hwμ,
        Real.logb_rpow h2pos one_lt_two.ne', mem_wordsOfLength.mp hw] at h0
      linarith
    have hl0 : -5 * Real.logb 2 C + Real.logb 2 (μ.real (wordCyl w)) ≤
        Real.logb 2 (μ₀.real (wordCyl w)) := by
      have h0 := (Real.logb_le_logb one_lt_two (mul_pos (mul_pos (Real.rpow_pos_of_pos hCpos _)
        (Real.rpow_pos_of_pos hwμ _)) (Real.rpow_pos_of_pos h2pos _)) (h0_pos w)).mpr hbd_1.1
      rw [Real.logb_mul (mul_pos (Real.rpow_pos_of_pos hCpos _)
        (Real.rpow_pos_of_pos hwμ _)).ne' (Real.rpow_pos_of_pos h2pos _).ne',
        Real.logb_mul (Real.rpow_pos_of_pos hCpos _).ne' (Real.rpow_pos_of_pos hwμ _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos hCpos, Real.logb_rpow_eq_mul_logb_of_pos hwμ,
        Real.logb_rpow h2pos one_lt_two.ne', tau_one, mul_zero, add_zero] at h0
      simp only [abs_one, mul_one] at h0
      linarith
    rw [Real.logb_div (hp_pos w).ne' (h0_pos w).ne']
    exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
  have hsum_ub : 0 ≤ (5 * |p| + 5) * Real.logb 2 C +
      (p - 1) * shiftCrossEntropy μ μp m - m * tau μ p := by
    have h2 := hKL.trans (Finset.sum_le_sum hterm_ub)
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_real_wordCyl_eq_one μp m, one_mul, mul_left_comm (μp.real _), ← Finset.mul_sum,
      ← shiftCrossEntropy_def] at h2
    exact h2
  rw [← div_le_div_iff_of_pos_right hmpos, zero_div] at hsum_ub
  have hdiv_eq : ((5 * |p| + 5) * Real.logb 2 C + (p - 1) * shiftCrossEntropy μ μp m -
      m * tau μ p) / m = (p - 1) * (shiftCrossEntropy μ μp m / m) +
      ((5 * |p| + 5) * Real.logb 2 C) / m - tau μ p := by
    field_simp [hmpos.ne']; ring
  linarith

private lemma tendsto_tau_one {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) : Tendsto (tau μ) (𝓝 1) (𝓝 0) := by
  have hpos' : ∀ b : Bool, 0 < μ (wordCyl [b]) := Bool.forall_bool.mpr ⟨hpos.1, hpos.2⟩
  have hlogC : 0 ≤ Real.logb 2 C :=
    Real.logb_nonneg one_lt_two ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / (6 * (Real.logb 2 C + 1)) by positivity)
  have hsum_cont : ContinuousAt (fun p ↦ tauSum μ p (n + 1)) 1 := by
    simp only [tauSum_def]
    exact tendsto_finsetSum (wordsOfLength (n + 1)) fun w _ ↦
      (ContinuousAt.rpow continuousAt_const (continuousAt_id : ContinuousAt (fun x : ℝ ↦ x) 1)
        (Or.inl (wordCyl_real_pos_of_pos hQB hpos' w).ne')).tendsto
  have hcont : ContinuousAt (fun p ↦ tauPre μ p (n + 1)) 1 := by
    rw [show (fun p ↦ tauPre μ p (n + 1)) =
        fun p ↦ (1 / (((n + 1 : ℕ) : ℝ) * Real.log 2)) * Real.log (tauSum μ p (n + 1)) from
      funext fun p ↦ tauPre_def μ p (n + 1)]
    exact continuousAt_const.mul (hsum_cont.log (tauSum_pos_of_pos_exp (μ := μ) 1 (n + 1)).ne')
  have hpre_lt : ∀ᶠ p in 𝓝 (1 : ℝ), |tauPre μ p (n + 1)| < ε / 2 := by
    have hpre1 : tauPre μ 1 (n + 1) = 0 := by simp [tauPre_def, tauSum_def, sum_real_wordCyl_eq_one]
    simpa [hpre1, Real.dist_eq, sub_zero] using
      hcont.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hpre_lt, Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with p hp_pre hpI
  have hbd := abs_tau_sub_tauPre_le hQB hpI.1 (Nat.le_add_left 1 n)
  have habs_p : |p| ≤ 2 := abs_le.mpr ⟨by linarith [hpI.1], hpI.2.le⟩
  have htail : |p| * Real.logb 2 C / (n + 1 : ℕ) < ε / 2 := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) * (6 * (Real.logb 2 C + 1)) < ε := by
      simpa [← lt_div_iff₀ (show 0 < 6 * (Real.logb 2 C + 1) by positivity)] using hn
    calc |p| * Real.logb 2 C / (n + 1 : ℕ) ≤ 2 * (Real.logb 2 C + 1) / ((n : ℝ) + 1) := by
          rw [Nat.cast_add, Nat.cast_one]; gcongr; linarith
      _ = (1 / ((n : ℝ) + 1) * (6 * (Real.logb 2 C + 1))) / 3 := by ring
      _ < ε / 3 := div_lt_div_of_pos_right h1 zero_lt_three
      _ < ε / 2 := by linarith
  have hdiff : |tau μ p| ≤ |tau μ p - tauPre μ p (n + 1)| + |tauPre μ p (n + 1)| := by
    linarith [abs_sub_abs_le_abs_sub (tau μ p) (tauPre μ p (n + 1))]
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Weak convergence on cylinder sets $\mu_p(u) \to \mu_1(u)$ as $p \to 1$. -/
theorem tendsto_tiltedShiftProb_real_wordCyl {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (u : List Bool) :
    Tendsto (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl u))
      (𝓝[≠] 1) (𝓝 ((tiltedShiftProb μ hQB hpos 1).real (wordCyl u))) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro g hg
  have hg1 : (g : Filter ℝ) ≤ 𝓝 1 := hg.trans nhdsWithin_le_nhds
  have hpos' : ∀ b : Bool, 0 < μ (wordCyl [b]) := Bool.forall_bool.mpr ⟨hpos.1, hpos.2⟩
  have hlim_w : ∀ w : List Bool,
      Tendsto (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)) g
        (𝓝 (limUnder g fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w))) ∧
      limUnder g (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)) ∈ Set.Icc (0 : ℝ) 1 :=
    fun w ↦ by
      obtain ⟨L, hLmem, hL⟩ := isCompact_Icc.ultrafilter_le_nhds'
        (g.map (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)))
        (Filter.mem_map.mpr (Eventually.of_forall fun p ↦ ⟨ENNReal.toReal_nonneg,
          by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩))
      have ht : Tendsto (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)) g (𝓝 L) := hL
      rw [ht.limUnder_eq]; exact ⟨ht, hLmem⟩
  let W : CylinderWeight :=
    { weight := fun w ↦
        ⟨limUnder g (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)), (hlim_w w).2.1⟩
      weight_nil := by
        apply NNReal.eq
        change limUnder (g : Filter ℝ)
            (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl [])) = 1
        rw [show (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl [])) = fun _ ↦ (1 : ℝ) from
          funext fun p ↦ by simp [wordCyl_nil, Measure.real]]
        exact (tendsto_const_nhds (x := (1 : ℝ)) (f := (g : Filter ℝ))).limUnder_eq
      weight_add := fun w ↦ NNReal.eq (tendsto_nhds_unique
        (by have hw := (hlim_w w).1
            have hfun : (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)) =
                fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl (w ++ [false])) +
                  (tiltedShiftProb μ hQB hpos p).real (wordCyl (w ++ [true])) := funext fun p ↦ by
              have h := congrArg ENNReal.toReal ((measure_union (wordCyl_append_disjoint w)
                (measurableSet_wordCyl _)).symm.trans
                (congrArg (tiltedShiftProb μ hQB hpos p) (wordCyl_append_union w)))
              simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ _)
                (measure_ne_top _ _)] using h.symm
            rw [← hfun]
            exact hw) ((hlim_w _).1.add (hlim_w _).1)) }
  let ν := measureOfCylinderWeight W
  let μ₀ := tiltedShiftProb μ hQB hpos 1
  have hν_inv : MeasurePreserving cantorShift ν ν := by
    refine ⟨measurable_cantorShift, ext_of_wordCyl_eq fun w ↦ ?_⟩
    rw [Measure.map_apply measurable_cantorShift (measurableSet_wordCyl w),
      cantorShift_preimage_wordCyl,
      measure_union (wordCyl_cons_disjoint w) (measurableSet_wordCyl _)]
    have hsum := tendsto_nhds_unique
      (by have hw := (hlim_w w).1
          have hfun : (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)) =
              fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl (false :: w)) +
                (tiltedShiftProb μ hQB hpos p).real (wordCyl (true :: w)) := funext fun p ↦ by
            have h := (measurePreserving_tiltedShiftProb μ hQB hpos p).measure_preimage
              (measurableSet_wordCyl w).nullMeasurableSet
            rw [cantorShift_preimage_wordCyl,
              measure_union (wordCyl_cons_disjoint w) (measurableSet_wordCyl _)] at h
            simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ _)
              (measure_ne_top _ _)] using congrArg ENNReal.toReal h.symm
          rw [← hfun]
          exact hw) ((hlim_w _).1.add (hlim_w _).1)
    simp only [ν, measureOfCylinderWeight_wordCyl]
    rw [← ENNReal.coe_add]; congr 1; exact NNReal.eq hsum.symm
  have hν_le_cyl :
      ∀ w : List Bool, ν (wordCyl w) ≤ ENNReal.ofReal (C ^ (10 : ℝ)) * μ₀ (wordCyl w) := by
    intro w
    have hCpos : 0 < C := zero_lt_one.trans_le ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
    have hwμ := wordCyl_real_pos_of_pos hQB hpos' w
    have ht_ub : Tendsto (fun p ↦ C ^ (5 * |p|) * μ.real (wordCyl w) ^ p *
        (2 : ℝ) ^ (-(w.length : ℝ) * tau μ p)) g (𝓝 (C ^ (5 : ℝ) * μ.real (wordCyl w))) := by
      have h1 : Tendsto (fun p : ℝ ↦ C ^ (5 * |p|)) (𝓝 1) (𝓝 (C ^ (5 : ℝ))) := by
        simpa using (ContinuousAt.rpow continuousAt_const
          (((continuous_const (y := (5 : ℝ))).mul continuous_abs).continuousAt (x := (1 : ℝ)))
          (Or.inl hCpos.ne')).tendsto
      have h2 : Tendsto (fun p : ℝ ↦ μ.real (wordCyl w) ^ p) (𝓝 1) (𝓝 (μ.real (wordCyl w))) := by
        simpa using (ContinuousAt.rpow continuousAt_const
          (continuousAt_id : ContinuousAt (fun p : ℝ ↦ p) 1) (Or.inl hwμ.ne')).tendsto
      have h3 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (-(w.length : ℝ) * x)) (𝓝 0) (𝓝 1) := by
        simpa using (ContinuousAt.rpow continuousAt_const
          (((continuous_const (y := -(w.length : ℝ))).mul continuous_id).continuousAt
            (x := (0 : ℝ))) (Or.inl two_ne_zero)).tendsto
      simpa using ((h1.mono_left hg1).mul (h2.mono_left hg1)).mul
        (h3.comp ((tendsto_tau_one hQB hpos).mono_left hg1))
    have hνw : ν.real (wordCyl w) =
        limUnder g (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl w)) := by
      dsimp only [ν]; rw [measureOfCylinderWeight_real_wordCyl]; rfl
    have hle_real : ν.real (wordCyl w) ≤ C ^ (5 : ℝ) * μ.real (wordCyl w) :=
      le_of_tendsto_of_tendsto (hνw ▸ (hlim_w w).1) ht_ub
        (Eventually.of_forall fun p ↦ (tiltedShiftProb_wordCyl_bounds μ hQB hpos p w).2)
    have hμ₀_lb := by simpa [tau_one] using (tiltedShiftProb_wordCyl_bounds μ hQB hpos 1 w).1
    have hle10 : ν.real (wordCyl w) ≤ C ^ (10 : ℝ) * μ₀.real (wordCyl w) :=
      calc ν.real (wordCyl w) ≤ C ^ (5 : ℝ) * μ.real (wordCyl w) := hle_real
        _ = C ^ (10 : ℝ) * (C ^ (-5 : ℝ) * μ.real (wordCyl w)) := by
            rw [← mul_assoc, ← Real.rpow_add hCpos, show (10 : ℝ) + -5 = 5 by ring]
        _ ≤ C ^ (10 : ℝ) * μ₀.real (wordCyl w) := by
            gcongr; rw [Real.rpow_neg hCpos.le]; norm_cast
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_toReal (measure_ne_top μ₀ _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hCpos.le _)]
    exact ENNReal.ofReal_le_ofReal hle10
  let κ := ENNReal.ofReal (C ^ (10 : ℝ)) • μ₀
  have : IsFiniteMeasure κ := ⟨by simp [κ]⟩
  have hν_le : ν ≤ κ := Measure.le_iff'.mpr fun s ↦ by
    rw [s.measure_eq_iInf_isOpen ν, s.measure_eq_iInf_isOpen κ]
    refine iInf_mono fun U ↦ iInf_mono fun _ ↦ iInf_mono fun hUo ↦ ?_
    obtain ⟨F, hFsub, hFU, hmono, hUnion⟩ := isOpen_eq_iUnion_wordCyl U hUo
    refine le_of_tendsto (by rw [← hUnion]; exact tendsto_measure_iUnion_atTop hmono)
      (Eventually.of_forall fun N ↦ ?_)
    have hFdisj := (pairwiseDisjoint_wordCyl N).subset (hFsub N)
    calc ν (⋃ w ∈ F N, wordCyl w) = ∑ w ∈ F N, ν (wordCyl w) :=
          measure_biUnion_finset hFdisj fun _ _ ↦ measurableSet_wordCyl _
      _ ≤ ∑ w ∈ F N, ENNReal.ofReal (C ^ (10 : ℝ)) * μ₀ (wordCyl w) :=
          Finset.sum_le_sum fun w _ ↦ hν_le_cyl w
      _ = κ (⋃ w ∈ F N, wordCyl w) := by
          simp [κ, measure_biUnion_finset hFdisj fun _ _ ↦ measurableSet_wordCyl _,
            ← Finset.mul_sum]
      _ ≤ κ U := measure_mono (hFU N)
  have hν_ac : ν ≪ μ₀ := Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ by
    have h := hν_le s
    dsimp only [κ] at h
    rw [smul_apply, smul_eq_mul, hμs, mul_zero] at h
    exact le_zero_iff.mp h
  have hinv_rn : ν.rnDeriv μ₀ ∘ cantorShift =ᵐ[μ₀] ν.rnDeriv μ₀ :=
    hν_inv.rnDeriv_comp_aeEq (measurePreserving_tiltedShiftProb μ hQB hpos 1)
  obtain ⟨c, hc⟩ := (ergodic_tiltedShiftOne hQB hpos).ae_eq_const_of_ae_eq_comp_ae
    (Measure.measurable_rnDeriv ν μ₀).ennreal_toReal.aestronglyMeasurable
    (by filter_upwards [hinv_rn] with x hx; exact congrArg ENNReal.toReal hx)
  have hrn_eq : ν.rnDeriv μ₀ =ᵐ[μ₀] fun _ ↦ ENNReal.ofReal c := by
    filter_upwards [hc, Measure.rnDeriv_lt_top ν μ₀] with x hx hlt
    rw [← ENNReal.ofReal_toReal hlt.ne, hx]; rfl
  have hc1 : ENNReal.ofReal c = 1 := by
    have h1 : ν Set.univ = ∫⁻ x, ν.rnDeriv μ₀ x ∂μ₀ := by
      rw [← Measure.setLIntegral_rnDeriv hν_ac Set.univ, setLIntegral_univ]
    rw [measure_univ, lintegral_congr_ae hrn_eq, lintegral_const, measure_univ, mul_one] at h1
    exact h1.symm
  have hν_eq : ν = μ₀ := by
    rw [← Measure.withDensity_rnDeriv_eq ν μ₀ hν_ac,
      withDensity_congr_ae (show ν.rnDeriv μ₀ =ᵐ[μ₀] 1 from hrn_eq.mono fun _ hx ↦ hx.trans hc1),
      withDensity_one]
  have hlim_u : (tiltedShiftProb μ hQB hpos 1).real (wordCyl u) =
      limUnder g (fun p ↦ (tiltedShiftProb μ hQB hpos p).real (wordCyl u)) := by
    have h := congrArg (fun m : Measure CantorSeq ↦ m.real (wordCyl u)) hν_eq
    dsimp only [μ₀, ν] at h
    rw [measureOfCylinderWeight_real_wordCyl] at h
    exact h.symm
  simpa [hlim_u] using (hlim_w u).1

/-- Differentiability of $\tau_\mu$ at $p = 1$ with explicit derivative `quasientropyLimit μ μ₁`
in the non-degenerate case. -/
theorem hasDerivAt_tau_one_of_pos {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) :
    HasDerivAt (tau μ) (quasientropyLimit μ (tiltedShiftProb μ hQB hpos 1)) 1 := by
  let μ₀ := tiltedShiftProb μ hQB hpos 1
  let d := quasientropyLimit μ μ₀
  have hconv := convexOn_tau hQB
  have h1 : (1 : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simp [interior_Ioi]
  have hR := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior h1
  have hL := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior h1
  have hLR := hconv.leftDeriv_le_rightDeriv_of_mem_interior h1
  set dR := derivWithin (tau μ) (Set.Ioi 1) 1
  set dL := derivWithin (tau μ) (Set.Iio 1) 1
  have hq_lim : Tendsto (fun p ↦ quasientropyLimit μ (tiltedShiftProb μ hQB hpos p))
      (𝓝[≠] 1) (𝓝 d) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlogC : 0 ≤ Real.logb 2 C :=
      Real.logb_nonneg one_lt_two ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * (Real.logb 2 C + 1)) by positivity)
    have htail : Real.logb 2 C / (m + 1 : ℕ) < ε / 3 := by
      have hm' : (1 : ℝ) / ((m : ℝ) + 1) * (3 * (Real.logb 2 C + 1)) < ε := by
        simpa [← lt_div_iff₀ (show 0 < 3 * (Real.logb 2 C + 1) by positivity)] using hm
      calc Real.logb 2 C / (m + 1 : ℕ) ≤ (Real.logb 2 C + 1) / ((m : ℝ) + 1) := by
            push_cast; gcongr; linarith
        _ = (1 / ((m : ℝ) + 1) * (3 * (Real.logb 2 C + 1))) / 3 := by ring
        _ < ε / 3 := div_lt_div_of_pos_right hm' zero_lt_three
    have hce_lim : Tendsto (fun p ↦ shiftCrossEntropy μ (tiltedShiftProb μ hQB hpos p) (m + 1) /
        (m + 1 : ℕ)) (𝓝[≠] 1) (𝓝 (shiftCrossEntropy μ μ₀ (m + 1) / (m + 1 : ℕ))) :=
      (tendsto_finsetSum _ fun w _ ↦
        (tendsto_tiltedShiftProb_real_wordCyl hQB hpos w).mul_const _).div_const _
    have hbd0 := (tendsto_and_bound_shiftCrossEntropy hQB hpos
      (measurePreserving_tiltedShiftProb μ hQB hpos 1)).2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    filter_upwards [hce_lim.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))]
      with p hp_near
    have hbdp := (tendsto_and_bound_shiftCrossEntropy hQB hpos
      (measurePreserving_tiltedShiftProb μ hQB hpos p)).2 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    rw [Real.dist_eq] at hp_near ⊢
    have hbd0' : |shiftCrossEntropy μ μ₀ (m + 1) / (m + 1 : ℕ) - d| ≤
        Real.logb 2 C / (m + 1 : ℕ) := by
      rw [abs_sub_comm]; exact hbd0
    calc |quasientropyLimit μ (tiltedShiftProb μ hQB hpos p) - d|
      _ ≤ |quasientropyLimit μ (tiltedShiftProb μ hQB hpos p) -
            shiftCrossEntropy μ μ₀ (m + 1) / (m + 1 : ℕ)| +
          |shiftCrossEntropy μ μ₀ (m + 1) / (m + 1 : ℕ) - d| := abs_sub_le _ _ _
      _ ≤ |quasientropyLimit μ (tiltedShiftProb μ hQB hpos p) -
            shiftCrossEntropy μ (tiltedShiftProb μ hQB hpos p) (m + 1) / (m + 1 : ℕ)| +
          |shiftCrossEntropy μ (tiltedShiftProb μ hQB hpos p) (m + 1) / (m + 1 : ℕ) -
            shiftCrossEntropy μ μ₀ (m + 1) / (m + 1 : ℕ)| +
          |shiftCrossEntropy μ μ₀ (m + 1) / (m + 1 : ℕ) - d| := by
          gcongr; exact abs_sub_le _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hdR_le : dR ≤ d := by
    refine le_of_tendsto_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hR)
      (hq_lim.mono_left (nhdsWithin_mono 1 fun x hx ↦ ne_of_gt hx)) ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 1 < p)
    rw [slope_def_field, tau_one, sub_zero, div_le_iff₀ (sub_pos.mpr hp)]
    exact (tau_le_mul_quasientropyLimit hQB hpos p).trans_eq (mul_comm _ _)
  have hd_leL : d ≤ dL := by
    refine le_of_tendsto_of_tendsto (hq_lim.mono_left (nhdsWithin_mono 1 fun x hx ↦ ne_of_lt hx))
      ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp hL) ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : p < 1)
    rw [slope_def_field, tau_one, sub_zero, le_div_iff_of_neg (sub_neg.mpr hp)]
    exact (tau_le_mul_quasientropyLimit hQB hpos p).trans_eq (mul_comm _ _)
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  exact ⟨by simpa [le_antisymm (hLR.trans hdR_le) hd_leL] using
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp hL,
    by simpa [le_antisymm hdR_le (hd_leL.trans hLR)] using
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hR⟩

/-- Existence of the derivative $\tau_\mu'(1)$ for every quasi-Bernoulli probability measure
$\mu$ on `CantorSeq` (`main.tex:986-987`, Heurteaux `[H2]`). -/
theorem exists_hasDerivAt_tau_one (μ : Measure CantorSeq) [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) : ∃ d : ℝ, HasDerivAt (tau μ) d 1 := by
  by_cases hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])
  · exact ⟨quasientropyLimit μ (tiltedShiftProb μ hQB hpos 1), hasDerivAt_tau_one_of_pos hQB hpos⟩
  · simp only [not_and_or, not_lt, nonpos_iff_eq_zero] at hpos
    exact ⟨0, hasDerivAt_tau_one_of_degenerate hQB hpos⟩

end QuasientropyAndDeriv

end Papers.arxiv_1806_04636

end
