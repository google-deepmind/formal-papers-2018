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
public import Papers.arxiv_1806_04636.CantorDimension
public import Papers.arxiv_1806_04636.QuasiBernoulliDerivative

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Example 3.2: Quasi-Bernoulli Cylinder Asymptotics and Multifractal Dimensions

Formalization of Example 3.2 (Eq. (3.1), the sound Borel–Cantelli Eq. (3.2) comparison, and
the resulting $(q, \mu)$-unidimensionality and multifractal dimension equalities) from Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v1`,
`main.tex`, lines 985–1005), proved under standard Lean axioms.

## Source correspondence

- `main.tex:985-993` (Eq. (3.1)): `tendsto_cantorCyl_of_pos_quasiBernoulli`, `example3_2_e1`.
- `main.tex:995-999` (sound Eq. (3.2)): `ae_tendsto_sub_logb_cantorCyl_zero_of_ac`,
  `example3_2_e2_of_ac`.
- `main.tex:1001-1005` (sound dimension equalities): `example3_2_dimensions_of_ac`.

## Formalization notes

See `QuasiBernoulliCounterexample.lean` and `README.md` (`## Formalization Notes`, item 2) for the
counterexample showing `τ'_ν(1)` need not exist under only `ν ≪ μ`, and the sharp repair adding
`IsQuasiBernoulliMeasure ν Cν`.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

/-! ### 1. Cylinder Domination, Ergodic Block Decomposition, and Eq. (3.1) -/

section EquationE1

/-- If a finite measure `κ₁` is bounded by `M • κ₂` on all binary cylinders `wordCyl w`, then
`κ₁ ≤ ENNReal.ofReal M • κ₂` globally on `CantorSeq`. -/
theorem measure_le_ofReal_smul_of_wordCyl {κ₁ κ₂ : Measure CantorSeq} [IsFiniteMeasure κ₁]
    [IsFiniteMeasure κ₂] {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w : List Bool, κ₁.real (wordCyl w) ≤ M * κ₂.real (wordCyl w)) :
    κ₁ ≤ ENNReal.ofReal M • κ₂ := by
  have hcyl : ∀ w : List Bool, κ₁ (wordCyl w) ≤ ENNReal.ofReal M * κ₂ (wordCyl w) := fun w ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top κ₁ _),
      ← ENNReal.ofReal_toReal (measure_ne_top κ₂ _), ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (h w)
  let κ := ENNReal.ofReal M • κ₂
  have : IsFiniteMeasure κ := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top κ₂ _)⟩
  refine Measure.le_iff'.mpr fun s ↦ ?_
  rw [s.measure_eq_iInf_isOpen κ₁, s.measure_eq_iInf_isOpen κ]
  refine iInf_mono fun U ↦ iInf_mono fun _ ↦ iInf_mono fun hUo ↦ ?_
  obtain ⟨F, hFsub, hFU, hmono, hUnion⟩ := isOpen_eq_iUnion_wordCyl U hUo
  refine le_of_tendsto (by rw [← hUnion]; exact tendsto_measure_iUnion_atTop hmono)
    (Eventually.of_forall fun N ↦ ?_)
  have hFdisj := (pairwiseDisjoint_wordCyl N).subset (hFsub N)
  calc κ₁ (⋃ w ∈ F N, wordCyl w) = ∑ w ∈ F N, κ₁ (wordCyl w) :=
        measure_biUnion_finset hFdisj fun _ _ ↦ measurableSet_wordCyl _
    _ ≤ ∑ w ∈ F N, ENNReal.ofReal M * κ₂ (wordCyl w) := Finset.sum_le_sum fun w _ ↦ hcyl w
    _ = κ (⋃ w ∈ F N, wordCyl w) := by
        simp [κ, measure_biUnion_finset hFdisj fun _ _ ↦ measurableSet_wordCyl _,
          ← Finset.mul_sum]
    _ ≤ κ U := measure_mono (hFU N)

private lemma ac_tiltedShiftOne_of_pos {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) :
    μ ≪ tiltedShiftProb μ hQB hpos 1 := by
  have hC1 : 1 ≤ C := ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hle : μ ≤ ENNReal.ofReal (C ^ (5 : ℝ)) • tiltedShiftProb μ hQB hpos 1 := by
    refine measure_le_ofReal_smul_of_wordCyl (Real.rpow_nonneg hCpos.le _) fun w ↦ ?_
    have hbd := tiltedShiftProb_wordCyl_bounds μ hQB hpos 1 w
    simp only [tau_one, mul_zero, Real.rpow_zero, mul_one, abs_one, Real.rpow_one] at hbd
    calc μ.real (wordCyl w)
      _ = C ^ (5 : ℝ) * (C ^ (-5 : ℝ) * μ.real (wordCyl w)) := by
          rw [← mul_assoc, ← Real.rpow_add hCpos, show (5 : ℝ) + -5 = 0 by ring,
            Real.rpow_zero, one_mul]
      _ ≤ C ^ (5 : ℝ) * (tiltedShiftProb μ hQB hpos 1).real (wordCyl w) := by
          gcongr; exact hbd.1
  refine Measure.AbsolutelyContinuous.mk fun s _ hμ₁s ↦ ?_
  have h := hle s
  rw [smul_apply, smul_eq_mul, hμ₁s, mul_zero] at h
  exact le_zero_iff.mp h

private noncomputable def cylLogObs (μ : Measure CantorSeq) (m : ℕ) (x : CantorSeq) : ℝ :=
  Real.logb 2 (μ.real (cantorCyl x m))

private lemma cylLogObs_eq_sum (μ : Measure CantorSeq) (m : ℕ) (x : CantorSeq) :
    cylLogObs μ m x = ∑ w ∈ wordsOfLength m,
      (wordCyl w).indicator (fun _ ↦ Real.logb 2 (μ.real (wordCyl w))) x := by
  classical
  let wx : List Bool := List.ofFn fun i : Fin m ↦ x.toSeq i.1
  have hwx_mem : wx ∈ wordsOfLength m := mem_wordsOfLength.mpr (by simp [wx])
  have hx_in : x ∈ wordCyl wx := by simp [wx, mem_wordCyl_iff]
  rw [← Finset.add_sum_erase _ _ hwx_mem, Set.indicator_of_mem hx_in]
  have hrest : ∑ w ∈ (wordsOfLength m).erase wx,
      (wordCyl w).indicator (fun _ ↦ Real.logb 2 (μ.real (wordCyl w))) x = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Set.indicator_of_notMem fun hxw ↦
      (pairwiseDisjoint_wordCyl m (Finset.mem_of_mem_erase hw) hwx_mem
        (Finset.ne_of_mem_erase hw)).le_bot ⟨hxw, hx_in⟩]
  rw [hrest, add_zero, cylLogObs, cantorCyl_def]

private lemma integrable_cylLogObs (μ ν : Measure CantorSeq) [IsFiniteMeasure ν] (m : ℕ) :
    Integrable (cylLogObs μ m) ν := by
  have hfun : cylLogObs μ m = fun x ↦ ∑ w ∈ wordsOfLength m,
      (wordCyl w).indicator (fun _ ↦ Real.logb 2 (μ.real (wordCyl w))) x :=
    funext (cylLogObs_eq_sum μ m)
  rw [hfun]
  exact integrable_finsetSum _ fun w _ ↦
    (integrableOn_const (hs := measure_ne_top ν _)).integrable_indicator (measurableSet_wordCyl w)

private lemma integral_cylLogObs_eq_shiftCrossEntropy (μ ν : Measure CantorSeq) [IsFiniteMeasure ν]
    (m : ℕ) : ∫ x, cylLogObs μ m x ∂ν = shiftCrossEntropy μ ν m := by
  simp_rw [cylLogObs_eq_sum]
  rw [integral_finsetSum _ fun w _ ↦
    (integrableOn_const (hs := measure_ne_top ν _)).integrable_indicator (measurableSet_wordCyl w),
    shiftCrossEntropy_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_indicator (measurableSet_wordCyl w), setIntegral_const, smul_eq_mul]

private def segWord (x : CantorSeq) (j k : ℕ) : List Bool :=
  List.ofFn fun i : Fin k ↦ x.toSeq (j + i.1)

private lemma segWord_length (x : CantorSeq) (j k : ℕ) : (segWord x j k).length = k := by
  simp [segWord]

private lemma wordCyl_segWord_zero (x : CantorSeq) (n : ℕ) :
    wordCyl (segWord x 0 n) = cantorCyl x n := by
  simp [segWord, cantorCyl_def]

private lemma wordCyl_segWord_shift (x : CantorSeq) (j m : ℕ) :
    wordCyl (segWord x j m) = cantorCyl (cantorShift^[j] x) m := by
  simp [segWord, cantorCyl_def]

private lemma segWord_add (x : CantorSeq) (j k₁ k₂ : ℕ) :
    segWord x j (k₁ + k₂) = segWord x j k₁ ++ segWord x (j + k₁) k₂ := by
  refine List.ext_getElem (by simp [segWord]) fun i hi _ ↦ ?_
  simp only [segWord, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with h
  · rfl
  · congr 1; omega

private def blockChain (x : CantorSeq) (s m : ℕ) : ℕ → List Bool
  | 0 => []
  | b + 1 => blockChain x s m b ++ segWord x (s + b * m) m

private lemma segWord_mul_eq_blockChain (x : CantorSeq) (s m b : ℕ) :
    segWord x s (b * m) = blockChain x s m b := by
  induction b with
  | zero => simp [segWord, blockChain]
  | succ b ih =>
    rw [Nat.succ_mul, segWord_add, ih, blockChain]

private lemma wordCyl_real_lower_of_pos {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (_hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) (w : List Bool) :
    (C⁻¹ * min (μ.real (wordCyl [false])) (μ.real (wordCyl [true]))) ^ w.length ≤
      μ.real (wordCyl w) := by
  have hC1 : 1 ≤ C := ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
  have hCinv : 0 ≤ C⁻¹ := inv_nonneg.mpr (zero_lt_one.trans_le hC1).le
  have hQB_mul := ((isQuasiBernoulliMeasure_iff μ C).mp hQB).2
  set p₀ : ℝ := min (μ.real (wordCyl [false])) (μ.real (wordCyl [true]))
  have hp₀ : 0 ≤ p₀ := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  induction w with
  | nil => simp [wordCyl_nil, Measure.real]
  | cons b ws ih =>
    have hb : p₀ ≤ μ.real (wordCyl [b]) := by cases b <;> simp [p₀]
    have hqb := (hQB_mul [b] ws).1
    simp only [List.singleton_append] at hqb
    calc (C⁻¹ * p₀) ^ (b :: ws).length
      _ = C⁻¹ * p₀ * (C⁻¹ * p₀) ^ ws.length := by rw [List.length_cons, pow_succ']
      _ ≤ C⁻¹ * μ.real (wordCyl [b]) * μ.real (wordCyl ws) := by gcongr
      _ ≤ μ.real (wordCyl (b :: ws)) := hqb

private lemma blockChain_quasiBernoulli_bounds {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) (x : CantorSeq) (s m b : ℕ) :
    C ^ (-(b : ℝ)) * ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) ≤
      μ.real (wordCyl (blockChain x s m b)) ∧
    μ.real (wordCyl (blockChain x s m b)) ≤
      C ^ (b : ℝ) * ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) := by
  have ⟨hC1, hQB_mul⟩ := (isQuasiBernoulliMeasure_iff μ C).mp hQB
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  induction b with
  | zero => simp [blockChain, wordCyl_nil, Measure.real]
  | succ b ih =>
    rw [blockChain, Finset.prod_range_succ]
    have hqb := hQB_mul (blockChain x s m b) (segWord x (s + b * m) m)
    rw [wordCyl_segWord_shift] at hqb
    have hPnn : 0 ≤ ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) :=
      Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hCn : C ^ (-((b + 1 : ℕ) : ℝ)) = C⁻¹ * C ^ (-(b : ℝ)) := by
      push_cast; rw [neg_add, Real.rpow_add hCpos, Real.rpow_neg_one, mul_comm]
    have hCp : C ^ ((b + 1 : ℕ) : ℝ) = C * C ^ (b : ℝ) := by
      push_cast; rw [Real.rpow_add hCpos, Real.rpow_one, mul_comm]
    refine ⟨?_, ?_⟩
    · calc C ^ (-((b + 1 : ℕ) : ℝ)) *
            ((∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)) *
              μ.real (cantorCyl (cantorShift^[s + b * m] x) m))
        _ = C⁻¹ * (C ^ (-(b : ℝ)) *
              ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)) *
              μ.real (cantorCyl (cantorShift^[s + b * m] x) m) := by rw [hCn]; ring
        _ ≤ C⁻¹ * μ.real (wordCyl (blockChain x s m b)) *
              μ.real (cantorCyl (cantorShift^[s + b * m] x) m) := by
            gcongr; exact ih.1
        _ ≤ μ.real (wordCyl (blockChain x s m b ++ segWord x (s + b * m) m)) := hqb.1
    · calc μ.real (wordCyl (blockChain x s m b ++ segWord x (s + b * m) m))
        _ ≤ C * μ.real (wordCyl (blockChain x s m b)) *
              μ.real (cantorCyl (cantorShift^[s + b * m] x) m) := hqb.2
        _ ≤ C * (C ^ (b : ℝ) *
              ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)) *
              μ.real (cantorCyl (cantorShift^[s + b * m] x) m) := by
            gcongr; exact ih.2
        _ = C ^ ((b + 1 : ℕ) : ℝ) *
              ((∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)) *
                μ.real (cantorCyl (cantorShift^[s + b * m] x) m)) := by rw [hCp]; ring

private lemma logb_cantorCyl_block_bounds {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true]))
    (x : CantorSeq) {m n s : ℕ} (hm : 1 ≤ m) (hsm : s < m) (hmn : m ≤ n) :
    (∑ j ∈ Finset.range ((n - s) / m), cylLogObs μ m (cantorShift^[s + j * m] x)) -
        ((n / m : ℕ) + 2 : ℝ) * Real.logb 2 C +
        2 * (m : ℝ) * Real.logb 2
          (C⁻¹ * min (μ.real (wordCyl [false])) (μ.real (wordCyl [true]))) ≤
      Real.logb 2 (μ.real (cantorCyl x n)) ∧
    Real.logb 2 (μ.real (cantorCyl x n)) ≤
      (∑ j ∈ Finset.range ((n - s) / m), cylLogObs μ m (cantorShift^[s + j * m] x)) +
        ((n / m : ℕ) + 2 : ℝ) * Real.logb 2 C := by
  have ⟨hC1, hQB_mul⟩ := (isQuasiBernoulliMeasure_iff μ C).mp hQB
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hpos' : ∀ b : Bool, 0 < μ (wordCyl [b]) := Bool.forall_bool.mpr ⟨hpos.1, hpos.2⟩
  set p₀ : ℝ := min (μ.real (wordCyl [false])) (μ.real (wordCyl [true]))
  have hp₀_pos : 0 < p₀ := lt_min (ENNReal.toReal_pos (hpos.1).ne' (measure_ne_top μ _))
    (ENNReal.toReal_pos (hpos.2).ne' (measure_ne_top μ _))
  have hp₀_le1 : p₀ ≤ 1 := (min_le_left _ _).trans
    (by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ)))
  have hq0_pos : 0 < C⁻¹ * p₀ := mul_pos (inv_pos.mpr hCpos) hp₀_pos
  have hq0_le1 : C⁻¹ * p₀ ≤ 1 :=
    (mul_le_mul (inv_le_one_of_one_le₀ hC1) hp₀_le1 hp₀_pos.le zero_le_one).trans_eq (one_mul 1)
  let b := (n - s) / m
  let r := (n - s) % m
  have hn_eq : n = s + b * m + r := by
    calc n = s + (n - s) := by omega
      _ = s + (m * b + r) := by rw [Nat.div_add_mod]
      _ = s + b * m + r := by ring
  have hr_lt : r < m := Nat.mod_lt _ hm
  have hb_le : b ≤ n / m := Nat.div_le_div_right (Nat.sub_le n s)
  have hword : segWord x 0 n = segWord x 0 s ++ blockChain x s m b ++ segWord x (s + b * m) r := by
    conv_lhs => rw [hn_eq]
    rw [segWord_add x 0 (s + b * m) r, segWord_add x 0 s (b * m)]
    simp only [zero_add, segWord_mul_eq_blockChain]
  set pref := segWord x 0 s
  set mid := blockChain x s m b
  set suff := segWord x (s + b * m) r
  have hqb1 := hQB_mul (pref ++ mid) suff
  have hqb2 := hQB_mul pref mid
  have hpref_pos : 0 < μ.real (wordCyl pref) := wordCyl_real_pos_of_pos hQB hpos' pref
  have hmid_pos : 0 < μ.real (wordCyl mid) := wordCyl_real_pos_of_pos hQB hpos' mid
  have hsuff_pos : 0 < μ.real (wordCyl suff) := wordCyl_real_pos_of_pos hQB hpos' suff
  have hpm_pos : 0 < μ.real (wordCyl (pref ++ mid)) := wordCyl_real_pos_of_pos hQB hpos' _
  have hpref_le1 : μ.real (wordCyl pref) ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
  have hsuff_le1 : μ.real (wordCyl suff) ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
  have hpref_lb : (C⁻¹ * p₀) ^ m ≤ μ.real (wordCyl pref) := by
    refine (pow_le_pow_of_le_one hq0_pos.le hq0_le1 ?_).trans
      (wordCyl_real_lower_of_pos hQB hpos pref)
    rw [segWord_length]; exact hsm.le
  have hsuff_lb : (C⁻¹ * p₀) ^ m ≤ μ.real (wordCyl suff) := by
    refine (pow_le_pow_of_le_one hq0_pos.le hq0_le1 ?_).trans
      (wordCyl_real_lower_of_pos hQB hpos suff)
    rw [segWord_length]; exact hr_lt.le
  have hmid_bd := blockChain_quasiBernoulli_bounds hQB x s m b
  have hprod_pos : ∀ j ∈ Finset.range b,
      0 < μ.real (cantorCyl (cantorShift^[s + j * m] x) m) := fun j _ ↦ by
    rw [cantorCyl_def]; exact wordCyl_real_pos_of_pos hQB hpos' _
  have hP_pos : 0 < ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) :=
    Finset.prod_pos hprod_pos
  have hlogP : Real.logb 2
        (∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)) =
      ∑ j ∈ Finset.range b, cylLogObs μ m (cantorShift^[s + j * m] x) := by
    rw [Real.logb, Real.log_prod (fun j hj ↦ (hprod_pos j hj).ne'), Finset.sum_div]
    rfl
  have hlogC : 0 ≤ Real.logb 2 C := Real.logb_nonneg one_lt_two hC1
  have hbd_lb : C ^ (-((b + 2 : ℕ) : ℝ)) * (C⁻¹ * p₀) ^ (2 * m) *
        ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) ≤
      μ.real (wordCyl (segWord x 0 n)) := by
    rw [hword]
    have hCb2 : C ^ (-((b + 2 : ℕ) : ℝ)) = C⁻¹ * C⁻¹ * C ^ (-(b : ℝ)) := by
      push_cast; rw [show -(b + 2 : ℝ) = -1 + -1 + -(b : ℝ) by ring,
        Real.rpow_add hCpos, Real.rpow_add hCpos, Real.rpow_neg_one]
    calc C ^ (-((b + 2 : ℕ) : ℝ)) * (C⁻¹ * p₀) ^ (2 * m) *
          ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)
      _ = C⁻¹ * (C⁻¹ * ((C⁻¹ * p₀) ^ m *
            (C ^ (-(b : ℝ)) *
              ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m)))) *
            (C⁻¹ * p₀) ^ m := by
          rw [hCb2, show 2 * m = m + m by ring, pow_add]; ring
      _ ≤ C⁻¹ * (C⁻¹ * (μ.real (wordCyl pref) * μ.real (wordCyl mid))) *
            μ.real (wordCyl suff) := by gcongr; exact hmid_bd.1
      _ ≤ C⁻¹ * μ.real (wordCyl (pref ++ mid)) * μ.real (wordCyl suff) := by
          gcongr; simpa [mul_assoc] using hqb2.1
      _ ≤ μ.real (wordCyl (pref ++ mid ++ suff)) := hqb1.1
  have hbd_ub : μ.real (wordCyl (segWord x 0 n)) ≤
      C ^ ((n / m : ℕ) + 2 : ℝ) *
        ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) := by
    rw [hword]
    have hCb2 : C ^ ((b + 2 : ℕ) : ℝ) = C * C * C ^ (b : ℝ) := by
      push_cast; rw [Real.rpow_add hCpos, Real.rpow_two]; ring
    calc μ.real (wordCyl (pref ++ mid ++ suff))
      _ ≤ C * μ.real (wordCyl (pref ++ mid)) * μ.real (wordCyl suff) := hqb1.2
      _ ≤ C * (C * μ.real (wordCyl pref) * μ.real (wordCyl mid)) * 1 := by
          gcongr; exact hqb2.2
      _ ≤ C * (C * 1 * (C ^ (b : ℝ) *
            ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m))) * 1 := by
          gcongr; exact hmid_bd.2
      _ = C ^ ((b + 2 : ℕ) : ℝ) *
            ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) := by
          rw [hCb2]; ring
      _ ≤ C ^ ((n / m : ℕ) + 2 : ℝ) *
            ∏ j ∈ Finset.range b, μ.real (cantorCyl (cantorShift^[s + j * m] x) m) := by
          gcongr
          push_cast
          exact add_le_add (by exact_mod_cast hb_le) le_rfl
  have hcyl_pos : 0 < μ.real (cantorCyl x n) := by
    rw [cantorCyl_def]; exact wordCyl_real_pos_of_pos hQB hpos' _
  rw [← wordCyl_segWord_zero]
  refine ⟨?_, ?_⟩
  · have hl := (Real.logb_le_logb one_lt_two (mul_pos (mul_pos (Real.rpow_pos_of_pos hCpos _)
        (pow_pos hq0_pos _)) hP_pos) (by rwa [wordCyl_segWord_zero])).mpr hbd_lb
    rw [Real.logb_mul (mul_pos (Real.rpow_pos_of_pos hCpos _) (pow_pos hq0_pos _)).ne'
        hP_pos.ne',
      Real.logb_mul (Real.rpow_pos_of_pos hCpos _).ne' (pow_pos hq0_pos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hCpos, Real.logb_pow, hlogP] at hl
    have hb2_le : ((b + 2 : ℕ) : ℝ) * Real.logb 2 C ≤ ((n / m : ℕ) + 2 : ℝ) * Real.logb 2 C := by
      gcongr; push_cast; linarith [show (b : ℝ) ≤ (n / m : ℕ) by exact_mod_cast hb_le]
    push_cast at hl hb2_le
    linarith
  · have hu := (Real.logb_le_logb one_lt_two (by rwa [wordCyl_segWord_zero])
        (mul_pos (Real.rpow_pos_of_pos hCpos _) hP_pos)).mpr hbd_ub
    rw [Real.logb_mul (Real.rpow_pos_of_pos hCpos _).ne' hP_pos.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hCpos, hlogP] at hu
    linarith

private lemma sum_mod_blocks_eq_birkhoffSum (f : CantorSeq → ℝ) (x : CantorSeq) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ s ∈ Finset.range m, ∑ j ∈ Finset.range ((n - s) / m), f (cantorShift^[s + j * m] x)) =
      birkhoffSum cantorShift f (n - m + 1) x := by
  rw [birkhoffSum, ← Finset.sum_sigma (Finset.range m) (fun s ↦ Finset.range ((n - s) / m))
    (fun p ↦ f (cantorShift^[p.1 + p.2 * m] x))]
  refine Finset.sum_bij (fun sj _ ↦ sj.1 + sj.2 * m) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨s, j⟩ hsj
    simp only [Finset.mem_sigma, Finset.mem_range] at hsj ⊢
    have hmul : (j + 1) * m ≤ n - s := by
      rw [← Nat.le_div_iff_mul_le hm]
      exact hsj.2
    rw [Nat.succ_mul] at hmul
    omega
  · rintro ⟨s₁, j₁⟩ h₁ ⟨s₂, j₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    have heq' : s₁ + m * j₁ = s₂ + m * j₂ := by linarith
    have hs : s₁ = s₂ := by
      have hmod := congrArg (· % m) heq'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] using hmod
    have hj : j₁ = j₂ := by
      have hdiv := congrArg (· / m) heq'
      simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h₁.1,
        Nat.div_eq_of_lt h₂.1] using hdiv
    exact Sigma.ext hs (heq_of_eq hj)
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨⟨t % m, t / m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hm),
      Finset.mem_range.mpr ?_⟩, ?_⟩
    · dsimp only
      have htm := Nat.div_add_mod t m
      rw [Nat.mul_comm m (t / m)] at htm
      rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hm, Nat.add_one_mul]
      omega
    · have htm := Nat.div_add_mod t m
      linarith

/-- Eq. (3.1) (`main.tex:988-993`) for non-degenerate quasi-Bernoulli measures via Birkhoff's
pointwise ergodic theorem applied to `(cantorShift, μ₁)`. -/
theorem tendsto_cantorCyl_of_pos_quasiBernoulli {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ Real.logb 2 (μ.real (cantorCyl x n)) / (-n))
      atTop (𝓝 (-deriv (tau μ) 1)) := by
  let μ₁ := tiltedShiftProb μ hQB hpos 1
  have hderiv : deriv (tau μ) 1 = quasientropyLimit μ μ₁ :=
    (hasDerivAt_tau_one_of_pos hQB hpos).deriv
  have hC1 : 1 ≤ C := ((isQuasiBernoulliMeasure_iff μ C).mp hQB).1
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hlogC : 0 ≤ Real.logb 2 C := Real.logb_nonneg one_lt_two hC1
  set c₀ : ℝ := Real.logb 2 (C⁻¹ * min (μ.real (wordCyl [false])) (μ.real (wordCyl [true])))
  have hbirk : ∀ᵐ x ∂μ, ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N ↦ birkhoffAverage ℝ cantorShift (cylLogObs μ m) N x)
        atTop (𝓝 (shiftCrossEntropy μ μ₁ m)) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro _
    refine (ac_tiltedShiftOne_of_pos hQB hpos) ?_
    have h1 := (ergodic_tiltedShiftOne hQB hpos).ae_tendsto_birkhoffAverage_integral
      (integrable_cylLogObs μ μ₁ m)
    filter_upwards [h1] with x hx
    rwa [integral_cylLogObs_eq_shiftCrossEntropy] at hx
  filter_upwards [hbirk] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm_div⟩ := exists_nat_one_div_lt (show 0 < ε / (5 * (Real.logb 2 C + 1)) by positivity)
  set M := m + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le m)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hce := (tendsto_and_bound_shiftCrossEntropy hQB hpos
    (measurePreserving_tiltedShiftProb μ hQB hpos 1)).2 M hM1
  rw [← hderiv] at hce
  have hC_M : Real.logb 2 C / M < ε / 5 := by
    have h1 : (1 : ℝ) / (M : ℝ) * (5 * (Real.logb 2 C + 1)) < ε := by
      simpa [M, Nat.cast_add, Nat.cast_one,
        ← lt_div_iff₀ (show 0 < 5 * (Real.logb 2 C + 1) by positivity)] using hm_div
    calc Real.logb 2 C / M ≤ (Real.logb 2 C + 1) / (M : ℝ) := by gcongr; linarith
      _ = (1 / (M : ℝ) * (5 * (Real.logb 2 C + 1))) / 5 := by ring
      _ < ε / 5 := div_lt_div_of_pos_right h1 (by norm_num)
  have hsub_tend : Tendsto (fun n : ℕ ↦ n - M + 1) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    exact eventually_atTop.mpr ⟨N + M, fun n hn ↦ by omega⟩
  have hbirk_M : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ cantorShift (cylLogObs μ M)
      (n - M + 1) x) atTop (𝓝 (shiftCrossEntropy μ μ₁ M)) := (hx M hM1).comp hsub_tend
  have hratio : Tendsto (fun n : ℕ ↦ ((n - M + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((M : ℝ) - 1) / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (M : ℝ) - 1)).div_atTop tendsto_natCast_atTop_atTop)
    refine ht.congr' (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((n - M + 1 : ℕ) : ℝ) = (n : ℝ) - M + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
    dsimp only; rw [hcast]; field_simp [hn0]; ring
  have hlim_main : Tendsto (fun n : ℕ ↦
      -(((n - M + 1 : ℕ) : ℝ) / n) *
        (birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x / M))
      atTop (𝓝 (-(shiftCrossEntropy μ μ₁ M / M))) := by
    simpa using hratio.neg.mul (hbirk_M.div_const (M : ℝ))
  have hlim_err1 : Tendsto (fun n : ℕ ↦ ((n + 2 * M : ℝ) / (M * n)) * Real.logb 2 C)
      atTop (𝓝 (Real.logb 2 C / M)) := by
    have hdiv : (M : ℝ)⁻¹ * Real.logb 2 C = Real.logb 2 C / M := by rw [inv_mul_eq_div]
    have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / M + 2 / n) * Real.logb 2 C) atTop
        (𝓝 (Real.logb 2 C / M)) := by
      simpa [hdiv] using ((tendsto_const_nhds (x := (1 : ℝ) / M)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const
          (Real.logb 2 C)
    refine ht.congr' (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMpos.ne', hn0]
  have hlim_err2 : Tendsto (fun n : ℕ ↦ (2 * (M : ℝ) * c₀) / n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 2 * (M : ℝ) * c₀)).div_atTop tendsto_natCast_atTop_atTop
  have hev_main := hlim_main.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 5 by positivity))
  have hev_err1 := hlim_err1.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 5 by positivity))
  have hev_err2 := hlim_err2.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 5 by positivity))
  filter_upwards [eventually_ge_atTop M, hev_main, hev_err1, hev_err2]
    with n hnM hmain herr1 herr2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hM1.trans hnM)
  have hsum_bd : (birkhoffSum cantorShift (cylLogObs μ M) (n - M + 1) x : ℝ) -
        (M : ℝ) * ((n / M : ℕ) + 2 : ℝ) * Real.logb 2 C + 2 * (M : ℝ) ^ 2 * c₀ ≤
      (M : ℝ) * Real.logb 2 (μ.real (cantorCyl x n)) ∧
    (M : ℝ) * Real.logb 2 (μ.real (cantorCyl x n)) ≤
      (birkhoffSum cantorShift (cylLogObs μ M) (n - M + 1) x : ℝ) +
        (M : ℝ) * ((n / M : ℕ) + 2 : ℝ) * Real.logb 2 C := by
    have hlow := Finset.sum_le_sum fun s (hs : s ∈ Finset.range M) ↦
      (logb_cantorCyl_block_bounds hQB hpos x hM1 (Finset.mem_range.mp hs) hnM).1
    have hhigh := Finset.sum_le_sum fun s (hs : s ∈ Finset.range M) ↦
      (logb_cantorCyl_block_bounds hQB hpos x hM1 (Finset.mem_range.mp hs) hnM).2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_mod_blocks_eq_birkhoffSum _ _ hM1 hnM] at hlow hhigh
    refine ⟨by linarith, by linarith⟩
  have hdiv_M : (M : ℝ) * ((n / M : ℕ) + 2 : ℝ) ≤ (n + 2 * M : ℝ) := by
    have hnm_le : ((n / M : ℕ) : ℝ) * M ≤ n := by exact_mod_cast Nat.div_mul_le_self n M
    linarith
  have hsub_ne : ((n - M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hbirk_eq : birkhoffSum cantorShift (cylLogObs μ M) (n - M + 1) x =
      ((n - M + 1 : ℕ) : ℝ) * birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x := by
    rw [birkhoffAverage, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
  have hlower_s : -(((n - M + 1 : ℕ) : ℝ) / n) *
        (birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x / M) -
        ((n + 2 * M : ℝ) / (M * n)) * Real.logb 2 C ≤
      Real.logb 2 (μ.real (cantorCyl x n)) / (-n) := by
    have h1 : (M : ℝ) * Real.logb 2 (μ.real (cantorCyl x n)) ≤
        ((n - M + 1 : ℕ) : ℝ) * birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x +
          (n + 2 * M : ℝ) * Real.logb 2 C := by
      have h2 := mul_le_mul_of_nonneg_right hdiv_M hlogC
      linarith [hsum_bd.2, hbirk_eq]
    have h4 : (-(((n - M + 1 : ℕ) : ℝ) / n) *
          (birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x / M) -
          ((n + 2 * M : ℝ) / (M * n)) * Real.logb 2 C) * (-n) =
        (((n - M + 1 : ℕ) : ℝ) * birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x +
          (n + 2 * M : ℝ) * Real.logb 2 C) / M := by
      field_simp [hMpos.ne', hn0.ne']; ring
    rw [le_div_iff_of_neg (neg_lt_zero.mpr hn0), h4, le_div_iff₀ hMpos]
    linarith
  have hupper_s : Real.logb 2 (μ.real (cantorCyl x n)) / (-n) ≤
      -(((n - M + 1 : ℕ) : ℝ) / n) *
        (birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x / M) +
        ((n + 2 * M : ℝ) / (M * n)) * Real.logb 2 C - (2 * (M : ℝ) * c₀) / n := by
    have h1 : ((n - M + 1 : ℕ) : ℝ) * birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x -
          (n + 2 * M : ℝ) * Real.logb 2 C + 2 * (M : ℝ) ^ 2 * c₀ ≤
        (M : ℝ) * Real.logb 2 (μ.real (cantorCyl x n)) := by
      have h2 := mul_le_mul_of_nonneg_right hdiv_M hlogC
      linarith [hsum_bd.1, hbirk_eq]
    have h4 : (-(((n - M + 1 : ℕ) : ℝ) / n) *
          (birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x / M) +
          ((n + 2 * M : ℝ) / (M * n)) * Real.logb 2 C - (2 * (M : ℝ) * c₀) / n) * (-n) =
        (((n - M + 1 : ℕ) : ℝ) * birkhoffAverage ℝ cantorShift (cylLogObs μ M) (n - M + 1) x -
          (n + 2 * M : ℝ) * Real.logb 2 C + 2 * (M : ℝ) ^ 2 * c₀) / M := by
      field_simp [hMpos.ne', hn0.ne']; ring
    rw [div_le_iff_of_neg (neg_lt_zero.mpr hn0), h4, div_le_iff₀ hMpos]
    linarith
  rw [Real.dist_eq] at hmain herr1 herr2 ⊢
  rw [abs_lt] at hmain herr1 herr2 ⊢
  rw [abs_le] at hce
  constructor <;> linarith

/-- **Example 3.2, Eq. (3.1) (`main.tex:985-993`)**: for every quasi-Bernoulli probability
measure `μ` on `CantorSeq`, `τ_μ'(1)` exists, and `μ`-almost everywhere both
`log μ(B(x, 2^{-n})) / log(2^{-n})` and `log₂ μ(I_n(x)) / (-n)` converge to `-τ_μ'(1)`. -/
theorem example3_2_e1 {μ : Measure CantorSeq} [IsProbabilityMeasure μ]
    {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) :
    DifferentiableAt ℝ (tau μ) 1 ∧
      ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ ↦
            Real.log (μ.real (Metric.closedBall x ((1 / 2 : ℝ) ^ n))) /
              Real.log ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (-deriv (tau μ) 1)) ∧
          Tendsto (fun n : ℕ ↦ Real.logb 2 (μ.real (cantorCyl x n)) / (-n))
            atTop (𝓝 (-deriv (tau μ) 1)) := by
  have hdiff : DifferentiableAt ℝ (tau μ) 1 := (exists_hasDerivAt_tau_one μ hQB).elim
    fun _ hd ↦ hd.differentiableAt
  have hlogb : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ Real.logb 2 (μ.real (cantorCyl x n)) / (-n))
      atTop (𝓝 (-deriv (tau μ) 1)) := by
    by_cases hpos : 0 < μ (wordCyl [false]) ∧ 0 < μ (wordCyl [true])
    · exact tendsto_cantorCyl_of_pos_quasiBernoulli hQB hpos
    · simp only [not_and_or, not_lt, nonpos_iff_eq_zero] at hpos
      have hd0 : deriv (tau μ) 1 = 0 := (hasDerivAt_tau_one_of_degenerate hQB hpos).deriv
      filter_upwards [ae_forall_cantorCyl_eq_one_of_degenerate hQB hpos] with x hx
      rw [hd0, neg_zero]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
      simp [Measure.real, hx n]
  refine ⟨hdiff, ?_⟩
  filter_upwards [hlogb] with x hx
  refine ⟨hx.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩), hx⟩
  dsimp only
  rw [closedBall_pow_half_eq_cantorCyl, Real.logb, Real.log_pow,
    Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub, mul_neg]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hn0, hlog2]

end EquationE1

/-! ### 2. Absolute Continuity Cylinder Comparison and Sound Eq. (3.2) -/

section EquationE2

/-- Borel–Cantelli cylinder comparison: if `ν ≪ μ` on `CantorSeq`, then `ν`-almost everywhere all
cylinders have positive measure and `log₂ ν(I_n(x)) / (-n) - log₂ μ(I_n(x)) / (-n) → 0`. -/
theorem ae_tendsto_sub_logb_cantorCyl_zero_of_ac {μ ν : Measure CantorSeq}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    ∀ᵐ x ∂ν,
      (∀ n : ℕ, 0 < μ (cantorCyl x n) ∧ 0 < ν (cantorCyl x n)) ∧
      Tendsto (fun n : ℕ ↦
        (Real.logb 2 (ν.real (cantorCyl x n)) - Real.logb 2 (μ.real (cantorCyl x n))) / (-n))
        atTop (𝓝 0) := by
  classical
  have hν_pos : ∀ᵐ x ∂ν, ∀ n : ℕ, 0 < ν (cantorCyl x n) := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    have hsub : {x : CantorSeq | ¬ 0 < ν (cantorCyl x n)} ⊆
        ⋃ w ∈ (wordsOfLength n).filter (fun w ↦ ν (wordCyl w) = 0), wordCyl w := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hx
      simp only [mem_iUnion, Finset.mem_filter, mem_wordsOfLength, exists_prop]
      exact ⟨List.ofFn (fun i : Fin n ↦ x.toSeq i.1),
        ⟨by simp, by rwa [← cantorCyl_def]⟩, by simp [mem_wordCyl_iff]⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff
      (Finset.countable_toSet _)).mpr fun w hw ↦ (Finset.mem_filter.mp hw).2)
  have hμ_pos : ∀ᵐ x ∂ν, ∀ n : ℕ, 0 < μ (cantorCyl x n) := by
    rw [ae_all_iff]
    intro n
    refine hνμ.ae_le ?_
    change ∀ᵐ x ∂μ, 0 < μ (cantorCyl x n)
    rw [ae_iff]
    have hsub : {x : CantorSeq | ¬ 0 < μ (cantorCyl x n)} ⊆
        ⋃ w ∈ (wordsOfLength n).filter (fun w ↦ μ (wordCyl w) = 0), wordCyl w := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hx
      simp only [mem_iUnion, Finset.mem_filter, mem_wordsOfLength, exists_prop]
      exact ⟨List.ofFn (fun i : Fin n ↦ x.toSeq i.1),
        ⟨by simp, by rwa [← cantorCyl_def]⟩, by simp [mem_wordCyl_iff]⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff
      (Finset.countable_toSet _)).mpr fun w hw ↦ (Finset.mem_filter.mp hw).2)
  have h_upper : ∀ k : ℕ, ∀ᵐ x ∂ν, ∀ᶠ (n : ℕ) in atTop,
      ν (cantorCyl x n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (((n : ℕ) : ℝ) / (k + 1))) * μ (cantorCyl x n) := by
    intro k
    let ε : ℝ := 1 / (k + 1 : ℝ)
    have hε : 0 < ε := by positivity
    let A : ℕ → Set CantorSeq := fun n ↦
      {x : CantorSeq | ENNReal.ofReal ((2 : ℝ) ^ (ε * n)) * μ (cantorCyl x n) < ν (cantorCyl x n)}
    have hA_meas : ∀ n, μ (A n) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) := fun n ↦ by
      let F := (wordsOfLength n).filter fun w ↦
        ENNReal.ofReal ((2 : ℝ) ^ (ε * n)) * μ (wordCyl w) < ν (wordCyl w)
      have hA_eq : A n = ⋃ w ∈ F, wordCyl w := by
        ext x
        simp only [A, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_filter, mem_wordsOfLength,
          exists_prop, F]
        refine ⟨fun hx ↦ ⟨List.ofFn (fun i : Fin n ↦ x.toSeq i.1),
          ⟨by simp, by rwa [← cantorCyl_def]⟩, by simp [mem_wordCyl_iff]⟩,
          fun ⟨w, ⟨hwlen, hlt⟩, hxw⟩ ↦ ?_⟩
        have hceq : cantorCyl x n = wordCyl w := by
          rw [cantorCyl_def]; congr 1
          exact List.ext_getElem (by simp [hwlen]) fun i hi _ ↦ by
            simpa using mem_wordCyl_iff.mp hxw ⟨i, by omega⟩
        rwa [hceq]
      have hpow_eq : (ENNReal.ofReal ((2 : ℝ) ^ (ε * n)))⁻¹ =
          ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
          ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 2; ring
      have hc0 : ENNReal.ofReal ((2 : ℝ) ^ (ε * n)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)).ne'
      have hc_top : ENNReal.ofReal ((2 : ℝ) ^ (ε * n)) ≠ ∞ := ENNReal.ofReal_ne_top
      rw [hA_eq, measure_biUnion_finset ((pairwiseDisjoint_wordCyl n).subset
        (Finset.filter_subset _ _)) (fun _ _ ↦ measurableSet_wordCyl _)]
      calc ∑ w ∈ F, μ (wordCyl w)
        _ ≤ ∑ w ∈ F, (ENNReal.ofReal ((2 : ℝ) ^ (ε * n)))⁻¹ * ν (wordCyl w) :=
            Finset.sum_le_sum fun w hw ↦ by
              have hlt := (Finset.mem_filter.mp hw).2
              calc μ (wordCyl w)
                _ = (ENNReal.ofReal ((2 : ℝ) ^ (ε * n)))⁻¹ *
                      (ENNReal.ofReal ((2 : ℝ) ^ (ε * n)) * μ (wordCyl w)) := by
                    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
                _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (ε * n)))⁻¹ * ν (wordCyl w) :=
                    mul_le_mul' le_rfl hlt.le
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) * ∑ w ∈ F, ν (wordCyl w) := by
            rw [← Finset.mul_sum, hpow_eq]
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) * ν (⋃ w ∈ F, wordCyl w) := by
            rw [measure_biUnion_finset ((pairwiseDisjoint_wordCyl n).subset
              (Finset.filter_subset _ _)) (fun _ _ ↦ measurableSet_wordCyl _)]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) * 1 := mul_le_mul' le_rfl prob_le_one
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) := mul_one _
    have hsum_ne_top : ∑' n : ℕ, μ (A n) ≠ ∞ := by
      have hq_lt : (2 : ℝ) ^ (-ε) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
      have hsum : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-ε)) ^ n) :=
        summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hq_lt
      have hle : ∑' n : ℕ, μ (A n) ≤ ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) :=
        tsum_le_tsum hA_meas
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hμ_null : μ {x | ∃ᶠ n in atTop, x ∈ A n} = 0 :=
      measure_setOfPred_frequently_eq_zero hsum_ne_top
    have hν_ae : ∀ᵐ x ∂ν, ¬ ∃ᶠ n in atTop, x ∈ A n := by
      rw [ae_iff]
      convert hνμ hμ_null using 2
      ext x
      simp [Filter.frequently_atTop]
    filter_upwards [hν_ae] with x hx
    simp only [Filter.not_frequently, A, Set.mem_ofPred_eq, not_lt] at hx
    refine hx.mono fun n hn ↦ ?_
    simpa [ε, div_eq_inv_mul, mul_comm (n : ℝ)] using hn
  have h_lower : ∀ k : ℕ, ∀ᵐ x ∂ν, ∀ᶠ (n : ℕ) in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℕ) : ℝ) / (k + 1))) * μ (cantorCyl x n) ≤
        ν (cantorCyl x n) := by
    intro k
    let ε : ℝ := 1 / (k + 1 : ℝ)
    have hε : 0 < ε := by positivity
    let B : ℕ → Set CantorSeq := fun n ↦
      {x : CantorSeq | ν (cantorCyl x n) < ENNReal.ofReal ((2 : ℝ) ^ (-ε * n)) * μ (cantorCyl x n)}
    have hB_meas : ∀ n, ν (B n) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) := fun n ↦ by
      let G := (wordsOfLength n).filter fun w ↦
        ν (wordCyl w) < ENNReal.ofReal ((2 : ℝ) ^ (-ε * n)) * μ (wordCyl w)
      have hB_eq : B n = ⋃ w ∈ G, wordCyl w := by
        ext x
        simp only [B, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_filter, mem_wordsOfLength,
          exists_prop, G]
        refine ⟨fun hx ↦ ⟨List.ofFn (fun i : Fin n ↦ x.toSeq i.1),
          ⟨by simp, by rwa [← cantorCyl_def]⟩, by simp [mem_wordCyl_iff]⟩,
          fun ⟨w, ⟨hwlen, hlt⟩, hxw⟩ ↦ ?_⟩
        have hceq : cantorCyl x n = wordCyl w := by
          rw [cantorCyl_def]; congr 1
          exact List.ext_getElem (by simp [hwlen]) fun i hi _ ↦ by
            simpa using mem_wordCyl_iff.mp hxw ⟨i, by omega⟩
        rwa [hceq]
      have hpow_eq : ENNReal.ofReal ((2 : ℝ) ^ (-ε * n)) =
          ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      rw [hB_eq, measure_biUnion_finset ((pairwiseDisjoint_wordCyl n).subset
        (Finset.filter_subset _ _)) (fun _ _ ↦ measurableSet_wordCyl _)]
      calc ∑ w ∈ G, ν (wordCyl w)
        _ ≤ ∑ w ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-ε * n)) * μ (wordCyl w) :=
            Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2.le
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) * ∑ w ∈ G, μ (wordCyl w) := by
            rw [← Finset.mul_sum, hpow_eq]
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) * μ (⋃ w ∈ G, wordCyl w) := by
            rw [measure_biUnion_finset ((pairwiseDisjoint_wordCyl n).subset
              (Finset.filter_subset _ _)) (fun _ _ ↦ measurableSet_wordCyl _)]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) * 1 := mul_le_mul' le_rfl prob_le_one
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) := mul_one _
    have hsum_ne_top : ∑' n : ℕ, ν (B n) ≠ ∞ := by
      have hq_lt : (2 : ℝ) ^ (-ε) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
      have hsum : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-ε)) ^ n) :=
        summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hq_lt
      have hle : ∑' n : ℕ, ν (B n) ≤ ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ n) :=
        tsum_le_tsum hB_meas
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hν_ae : ∀ᵐ x ∂ν, ¬ ∃ᶠ n in atTop, x ∈ B n := by
      rw [ae_iff]; simp only [not_not]; exact measure_setOfPred_frequently_eq_zero hsum_ne_top
    filter_upwards [hν_ae] with x hx
    simp only [Filter.not_frequently, B, Set.mem_ofPred_eq, not_lt] at hx
    refine hx.mono fun n hn ↦ ?_
    simpa [ε, neg_div, div_eq_inv_mul, mul_comm (n : ℝ)] using hn
  have hup_ae : ∀ᵐ x ∂ν, ∀ k : ℕ, ∀ᶠ (n : ℕ) in atTop,
      ν (cantorCyl x n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (((n : ℕ) : ℝ) / (k + 1))) * μ (cantorCyl x n) :=
    ae_all_iff.mpr h_upper
  have hlo_ae : ∀ᵐ x ∂ν, ∀ k : ℕ, ∀ᶠ (n : ℕ) in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℕ) : ℝ) / (k + 1))) * μ (cantorCyl x n) ≤
        ν (cantorCyl x n) :=
    ae_all_iff.mpr h_lower
  filter_upwards [hμ_pos, hν_pos, hup_ae, hlo_ae] with x hxμ hxν hup hlo
  refine ⟨fun n ↦ ⟨hxμ n, hxν n⟩, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop 1, hup k, hlo k] with n hn1 hup_n hlo_n
  have hμ_r : 0 < μ.real (cantorCyl x n) := ENNReal.toReal_pos (hxμ n).ne' (measure_ne_top μ _)
  have hν_r : 0 < ν.real (cantorCyl x n) := ENNReal.toReal_pos (hxν n).ne' (measure_ne_top ν _)
  have hup_r : ν.real (cantorCyl x n) ≤ (2 : ℝ) ^ ((n : ℝ) / (k + 1)) * μ.real (cantorCyl x n) := by
    rw [Measure.real, Measure.real,
      ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (measure_ne_top ν _),
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact hup_n
  have hlo_r :
      (2 : ℝ) ^ (-(n : ℝ) / (k + 1)) * μ.real (cantorCyl x n) ≤ ν.real (cantorCyl x n) := by
    rw [Measure.real, Measure.real,
      ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact hlo_n
  have hl_up : Real.logb 2 (ν.real (cantorCyl x n)) ≤
      (n : ℝ) / (k + 1) + Real.logb 2 (μ.real (cantorCyl x n)) := by
    have h := (Real.logb_le_logb one_lt_two hν_r
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hμ_r)).mpr hup_r
    rwa [Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' hμ_r.ne',
      Real.logb_rpow zero_lt_two one_lt_two.ne'] at h
  have hl_lo : -(n : ℝ) / (k + 1) + Real.logb 2 (μ.real (cantorCyl x n)) ≤
      Real.logb 2 (ν.real (cantorCyl x n)) := by
    have h := (Real.logb_le_logb one_lt_two
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hμ_r) hν_r).mpr hlo_r
    rwa [Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' hμ_r.ne',
      Real.logb_rpow zero_lt_two one_lt_two.ne'] at h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have habs : |(Real.logb 2 (ν.real (cantorCyl x n)) - Real.logb 2 (μ.real (cantorCyl x n))) /
      (-n)| ≤ 1 / ((k : ℝ) + 1) := by
    rw [abs_le]
    have hd1 : -(1 / ((k : ℝ) + 1)) * (-(n : ℝ)) = (n : ℝ) / (k + 1) := by
      field_simp [hn_pos.ne']
    have hd2 : (1 / ((k : ℝ) + 1)) * (-(n : ℝ)) = -(n : ℝ) / (k + 1) := by
      field_simp [hn_pos.ne']
    refine ⟨(le_div_iff_of_neg (neg_lt_zero.mpr hn_pos)).mpr (by rw [hd1]; linarith),
      (div_le_iff_of_neg (neg_lt_zero.mpr hn_pos)).mpr (by rw [hd2]; linarith)⟩
  have habs' : |Real.logb 2 (ν.real (cantorCyl x n)) - Real.logb 2 (μ.real (cantorCyl x n))| /
      (n : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    simpa [abs_div, abs_neg, abs_of_pos hn_pos] using habs
  simpa [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos hn_pos] using habs'.trans_lt hk

/-- **Example 3.2, sound Eq. (3.2) (`main.tex:995-999`)**: whenever `ν ≪ μ` and `μ` is
quasi-Bernoulli on `CantorSeq`, `ν`-almost everywhere `log₂ ν(I_n(x)) / (-n) → -τ_μ'(1)`. -/
theorem example3_2_e2_of_ac {μ ν : Measure CantorSeq} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C) :
    ∀ᵐ x ∂ν, Tendsto (fun n : ℕ ↦ Real.logb 2 (ν.real (cantorCyl x n)) / (-n))
      atTop (𝓝 (-deriv (tau μ) 1)) := by
  have hE1_ν : ∀ᵐ x ∂ν, Tendsto (fun n : ℕ ↦ Real.logb 2 (μ.real (cantorCyl x n)) / (-n))
      atTop (𝓝 (-deriv (tau μ) 1)) :=
    hνμ ((example3_2_e1 hQB).2.mono fun _ hx ↦ hx.2)
  filter_upwards [hE1_ν, ae_tendsto_sub_logb_cantorCyl_zero_of_ac hνμ] with x hxμ ⟨_, hx_diff⟩
  have hsum := hx_diff.add hxμ
  rw [zero_add] at hsum
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  ring

/-- **Example 3.2, final dimension equalities (`main.tex:1001-1005`)**: under `ν ≪ μ` and
`IsQuasiBernoulliMeasure μ C`, for every `q : ℝ`, `ν` is `(q, μ)`-unidimensional, has exact
multifractal packing dimension, and all four multifractal dimensions equal `(q - 1) τ_μ'(1)`. -/
theorem example3_2_dimensions_of_ac {μ ν : Measure CantorSeq} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) {C : ℝ} (hQB : IsQuasiBernoulliMeasure μ C)
    (q : ℝ) :
    IsMultifractalUnidimensional μ ν q ∧ IsExactMultifractalPackingDim μ ν q ∧
      lowerMultifractalHausdorffDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      upperMultifractalHausdorffDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      lowerMultifractalPackingDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      upperMultifractalPackingDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) := by
  have hE1_ν : ∀ᵐ x ∂ν, Tendsto (fun n : ℕ ↦ Real.logb 2 (μ.real (cantorCyl x n)) / (-n))
      atTop (𝓝 (-deriv (tau μ) 1)) :=
    hνμ ((example3_2_e1 hQB).2.mono fun _ hx ↦ hx.2)
  refine dim_eq_of_ae_localMultifractalDim_eq_cantor μ ν q ((q - 1) * deriv (tau μ) 1) ?_
  filter_upwards [Measure.support_mem_ae (μ := ν), ae_tendsto_sub_logb_cantorCyl_zero_of_ac hνμ,
    hE1_ν, example3_2_e2_of_ac hνμ hQB] with x hsupp ⟨hpos_cyl, _⟩ hμ_lim hν_lim
  have hlocal := localMultifractalDim_eq_of_tendsto_cantorCyl (μ := μ) (ν := ν) (q := q) hsupp
    (Or.inr fun n ↦ (hpos_cyl n).1) hμ_lim hν_lim
  have heq_val : ((-deriv (tau μ) 1 - q * -deriv (tau μ) 1 : ℝ) : EReal) =
      (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) := by
    congr 1; ring
  exact ⟨hlocal.1.trans heq_val, hlocal.2.trans heq_val⟩

end EquationE2

end Papers.arxiv_1806_04636

end
