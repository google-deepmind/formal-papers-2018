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

public import Papers.arxiv_1806_04636.QuasiBernoulliDimension

/-!
# Example 3.2, Eq. (3.2) Counterexample and Sharp Quasi-Bernoulli Repair

Formalization of the Eq. (3.2) statement discrepancy in Example 3.2 of Bilel Selmi, *Multifractal
dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 995–1005), proved under standard Lean axioms.

The source preprint claims that whenever `μ` is quasi-Bernoulli and `ν ≪ μ`, `τ_ν'(1) = τ_μ'(1)`
and `dim_μ^q(ν) = Dim_μ^q(ν) = (q - 1) τ_ν'(1)`. We construct `fairCoinMeasure` (`μ`,
quasi-Bernoulli with `C = 1` and `τ_μ(p) = 1 - p`) and `telescopingSpikeMeasure` (`ν ≪ μ`), prove
`τ_ν(p) = 0` for `p ≥ 1` and `τ_ν(p) = 1 - p` for `0 < p ≤ 1`, refute differentiability of `τ_ν` at
`1` and the claimed `deriv (tau ν) 1` equality (`counterexample_example3_2_literal_e2`), prove the
sharp repair adding `IsQuasiBernoulliMeasure ν Cν`, and verify joint non-vacuity.

## Source correspondence

- `main.tex:995-1005` (counterexample): `fairCoinMeasure`, `telescopingSpikeMeasure`,
  `tau_telescopingSpikeMeasure_of_one_le`, `tau_telescopingSpikeMeasure_of_Ioc`,
  `not_differentiableAt_tau_telescopingSpikeMeasure`, `counterexample_example3_2_literal_e2`.
- `main.tex:995-1005` (sharp repair & non-vacuity): `example3_2_e2_sharp_repair`,
  `example3_2_dimensions_sharp_repair`, `example3_2_joint_nonvacuity_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`, item 2) for the full note on Example 3.2, Eq. (3.2)
(`main.tex:995-1005`).
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1806_04636

section CounterexampleAndRepair

private noncomputable def fairCoinWeight : CylinderWeight where
  weight w := (1 / 2 : ℝ≥0) ^ w.length
  weight_nil := by simp
  weight_add w := by
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

/-- Fair symmetric Bernoulli `(1/2, 1/2)` probability measure on `CantorSeq`. -/
noncomputable def fairCoinMeasure : Measure CantorSeq :=
  measureOfCylinderWeight fairCoinWeight

instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure :=
  isProbabilityMeasure_measureOfCylinderWeight fairCoinWeight

/-- Exact cylinder measure of `fairCoinMeasure`. -/
@[simp]
theorem fairCoinMeasure_wordCyl (w : List Bool) :
    fairCoinMeasure (wordCyl w) = ((1 / 2 : ℝ≥0) ^ w.length : ℝ≥0∞) :=
  measureOfCylinderWeight_wordCyl fairCoinWeight w

/-- Real-valued cylinder measure of `fairCoinMeasure`. -/
@[simp]
theorem fairCoinMeasure_real_wordCyl (w : List Bool) :
    fairCoinMeasure.real (wordCyl w) = (1 / 2 : ℝ) ^ w.length := by
  simp [fairCoinMeasure, fairCoinWeight]

/-- `fairCoinMeasure` is quasi-Bernoulli with constant `C = 1`. -/
theorem isQuasiBernoulliMeasure_fairCoinMeasure : IsQuasiBernoulliMeasure fairCoinMeasure 1 := by
  refine (isQuasiBernoulliMeasure_iff _ _).mpr ⟨le_rfl, fun u v ↦ ?_⟩
  simp [fairCoinMeasure_real_wordCyl, List.length_append, pow_add]

/-- Exact formula `τ_fairCoin(p) = 1 - p` for all `p : ℝ`. -/
theorem tau_fairCoinMeasure (p : ℝ) : tau fairCoinMeasure p = 1 - p := by
  have hpre : ∀ n ≥ 1, tauPre fairCoinMeasure p n = 1 - p := fun n hn ↦ by
    have hsum : tauSum fairCoinMeasure p n = (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
      rw [tauSum_def]
      calc ∑ w ∈ wordsOfLength n, fairCoinMeasure.real (wordCyl w) ^ p
        _ = ∑ _w ∈ wordsOfLength n, ((1 / 2 : ℝ) ^ n) ^ p :=
            Finset.sum_congr rfl fun w hw ↦ by
              rw [fairCoinMeasure_real_wordCyl, mem_wordsOfLength.mp hw]
        _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * p) := by
            rw [Finset.sum_const, card_wordsOfLength, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← Real.rpow_natCast (2 : ℝ) n, one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
        _ = (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
            rw [← Real.rpow_add zero_lt_two]
            congr 1; ring
    have hlog : Real.log (tauSum fairCoinMeasure p n) = (n : ℝ) * (1 - p) * Real.log 2 := by
      rw [hsum, Real.log_rpow zero_lt_two]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [tauPre_def, hlog]
    field_simp [hn0, hlog2]
  have ht : Tendsto (tauPre fairCoinMeasure p) atTop (𝓝 (1 - p)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hpre n hn).symm⟩)
  rw [tau_def]
  exact ht.limUnder_eq

/-- Derivative `τ_fairCoin'(1) = -1`. -/
theorem hasDerivAt_tau_fairCoinMeasure_one : HasDerivAt (tau fairCoinMeasure) (-1) 1 := by
  have h : HasDerivAt (fun p : ℝ ↦ (1 : ℝ) - p) (-1) 1 := (hasDerivAt_id (1 : ℝ)).const_sub 1
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ tau_fairCoinMeasure p)

private def firstTrueIdx : List Bool → Option ℕ
  | [] => none
  | true :: _ => some 0
  | false :: t => (firstTrueIdx t).map (· + 1)

private lemma firstTrueIdx_none_iff (w : List Bool) :
    firstTrueIdx w = none ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp [firstTrueIdx]
  | cons b t ih =>
    cases b with
    | false =>
      simp only [firstTrueIdx, Option.map_eq_none_iff, ih, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and]
    | true => simp [firstTrueIdx, List.replicate_succ]

private lemma firstTrueIdx_some_lt {w : List Bool} {j : ℕ} (h : firstTrueIdx w = some j) :
    j < w.length := by
  induction w generalizing j with
  | nil => simp [firstTrueIdx] at h
  | cons b t ih =>
    cases b with
    | false =>
      simp only [firstTrueIdx, Option.map_eq_some_iff] at h
      obtain ⟨j', hj', rfl⟩ := h
      exact Nat.succ_lt_succ (ih hj')
    | true =>
      simp only [firstTrueIdx, Option.some.injEq] at h
      subst h; simp

private lemma getElem_lt_of_firstTrueIdx_some {w : List Bool} {j i : ℕ}
    (h : firstTrueIdx w = some j) (hi : i < j) :
    w[i]'(hi.trans (firstTrueIdx_some_lt h)) = false := by
  induction w generalizing j i with
  | nil => simp [firstTrueIdx] at h
  | cons b t ih =>
    cases b with
    | false =>
      simp only [firstTrueIdx, Option.map_eq_some_iff] at h
      obtain ⟨j', hj', rfl⟩ := h
      cases i with
      | zero => rfl
      | succ i' => exact ih hj' (Nat.lt_of_succ_lt_succ hi)
    | true =>
      simp only [firstTrueIdx, Option.some.injEq] at h
      omega

private lemma getElem_of_firstTrueIdx_some {w : List Bool} {j : ℕ}
    (h : firstTrueIdx w = some j) :
    w[j]'(firstTrueIdx_some_lt h) = true := by
  induction w generalizing j with
  | nil => simp [firstTrueIdx] at h
  | cons b t ih =>
    cases b with
    | false =>
      simp only [firstTrueIdx, Option.map_eq_some_iff] at h
      obtain ⟨j', hj', rfl⟩ := h
      exact ih hj'
    | true =>
      simp only [firstTrueIdx, Option.some.injEq] at h
      subst h; rfl

private lemma firstTrueIdx_append_false (w : List Bool) :
    firstTrueIdx (w ++ [false]) = firstTrueIdx w := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp [firstTrueIdx, ih]

private lemma firstTrueIdx_append_true (w : List Bool) :
    firstTrueIdx (w ++ [true]) = match firstTrueIdx w with
      | some j => some j
      | none => some w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false =>
      simp only [List.cons_append, firstTrueIdx, ih, List.length_cons]
      cases firstTrueIdx t <;> rfl
    | true => rfl

private lemma firstTrueIdx_replicate_false_append_true (j : ℕ) (v : List Bool) :
    firstTrueIdx (List.replicate j false ++ true :: v) = some j := by
  induction j with
  | zero => simp [firstTrueIdx]
  | succ j ih => simp [List.replicate_succ, firstTrueIdx, ih]

private noncomputable def telescopingSpikeWeightFun (w : List Bool) : ℝ≥0 :=
  match firstTrueIdx w with
  | none => 1 / ((w.length + 1 : ℕ) : ℝ≥0)
  | some j =>
      (1 / (((j + 1 : ℕ) : ℝ≥0) * ((j + 2 : ℕ) : ℝ≥0))) *
        (1 / 2 : ℝ≥0) ^ (w.length - (j + 1))

private noncomputable def telescopingSpikeWeight : CylinderWeight where
  weight := telescopingSpikeWeightFun
  weight_nil := by simp [telescopingSpikeWeightFun, firstTrueIdx]
  weight_add w := by
    cases hidx : firstTrueIdx w with
    | none =>
      have h0 : firstTrueIdx (w ++ [false]) = none := by
        rw [firstTrueIdx_append_false, hidx]
      have h1 : firstTrueIdx (w ++ [true]) = some w.length := by
        rw [firstTrueIdx_append_true, hidx]
      simp only [telescopingSpikeWeightFun, hidx, h0, h1, List.length_append,
        List.length_singleton, Nat.sub_self, pow_zero, mul_one]
      apply NNReal.eq
      push_cast
      have h1' : (w.length : ℝ) + 1 ≠ 0 := by positivity
      have h2' : (w.length : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1', h2']; ring
    | some j =>
      have hj : j < w.length := firstTrueIdx_some_lt hidx
      have h0 : firstTrueIdx (w ++ [false]) = some j := by
        rw [firstTrueIdx_append_false, hidx]
      have h1 : firstTrueIdx (w ++ [true]) = some j := by
        rw [firstTrueIdx_append_true, hidx]
      have hlen : w.length + 1 - (j + 1) = (w.length - (j + 1)) + 1 := by omega
      simp only [telescopingSpikeWeightFun, hidx, h0, h1, List.length_append,
        List.length_singleton, hlen, pow_succ]
      apply NNReal.eq
      push_cast
      ring

/-- Telescoping spike probability measure `ν` satisfying `ν ≪ fairCoinMeasure` while failing
differentiability of `τ_ν` at `p = 1`. -/
noncomputable def telescopingSpikeMeasure : Measure CantorSeq :=
  measureOfCylinderWeight telescopingSpikeWeight

instance isProbabilityMeasure_telescopingSpikeMeasure :
    IsProbabilityMeasure telescopingSpikeMeasure :=
  isProbabilityMeasure_measureOfCylinderWeight telescopingSpikeWeight

private lemma telescopingSpikeMeasure_real_wordCyl (w : List Bool) :
    telescopingSpikeMeasure.real (wordCyl w) = (telescopingSpikeWeightFun w : ℝ) := by
  simp [telescopingSpikeMeasure, telescopingSpikeWeight]

/-- Cylinder mass of `0^n` under `telescopingSpikeMeasure`. -/
theorem telescopingSpikeMeasure_real_replicate_false (n : ℕ) :
    telescopingSpikeMeasure.real (wordCyl (List.replicate n false)) = 1 / ((n : ℝ) + 1) := by
  have hidx : firstTrueIdx (List.replicate n false) = none :=
    (firstTrueIdx_none_iff _).mpr (by simp)
  rw [telescopingSpikeMeasure_real_wordCyl]
  dsimp only [telescopingSpikeWeightFun]
  rw [hidx]
  simp

/-- Cylinder mass of `0^j ++ true :: v` under `telescopingSpikeMeasure`. -/
theorem telescopingSpikeMeasure_real_replicate_false_cons_true (j : ℕ) (v : List Bool) :
    telescopingSpikeMeasure.real (wordCyl (List.replicate j false ++ true :: v)) =
      (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * (1 / 2 : ℝ) ^ v.length := by
  have hidx := firstTrueIdx_replicate_false_append_true j v
  rw [telescopingSpikeMeasure_real_wordCyl]
  dsimp only [telescopingSpikeWeightFun]
  rw [hidx]
  dsimp only
  have hlen : (List.replicate j false ++ true :: v).length - (j + 1) = v.length := by
    simp; omega
  rw [hlen]
  push_cast
  rfl

/-- `telescopingSpikeMeasure` is absolutely continuous with respect to `fairCoinMeasure`. -/
theorem telescopingSpikeMeasure_ac_fairCoin :
    telescopingSpikeMeasure ≪ fairCoinMeasure := by
  let xZero : CantorSeq := ⟨fun _ ↦ false⟩
  let u : ℕ → List Bool := fun j ↦ List.replicate j false ++ [true]
  have hxZero : telescopingSpikeMeasure {xZero} = 0 := by
    have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩))
    have hsub : {xZero} ⊆ wordCyl (List.replicate n false) := fun y hy ↦ by
      rw [mem_singleton_iff.mp hy, mem_wordCyl_iff]
      intro i; simp [xZero]
    refine (measure_mono hsub).trans_eq ?_
    have hidx : firstTrueIdx (List.replicate n false) = none :=
      (firstTrueIdx_none_iff _).mpr (by simp)
    rw [telescopingSpikeMeasure, telescopingSpikeWeight, measureOfCylinderWeight_wordCyl]
    dsimp only [telescopingSpikeWeightFun]
    rw [hidx, ← ENNReal.ofReal_coe_nnreal]
    congr 1; push_cast; simp
  have hpiece : ∀ j : ℕ, telescopingSpikeMeasure.restrict (wordCyl (u j)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / ((j + 1 : ℝ) * (j + 2))) •
        fairCoinMeasure.restrict (wordCyl (u j)) := fun j ↦ by
    let M : ℝ := (2 : ℝ) ^ (j + 1) / ((j + 1 : ℝ) * (j + 2))
    refine measure_le_ofReal_smul_of_wordCyl (by positivity) fun v ↦ ?_
    have hsub_eq : ∀ w : List Bool, wordCyl w ⊆ wordCyl (u j) →
        telescopingSpikeMeasure.real (wordCyl w) = M * fairCoinMeasure.real (wordCyl w) :=
      fun w hw ↦ by
        obtain ⟨x, hxw⟩ := wordCyl_nonempty w
        have hxu : x ∈ wordCyl (u j) := hw hxw
        have hwlen : u j <+: w := by
          rcases wordCyl_inter_cases w (u j) with hd | hsub | ⟨r, _, rfl⟩
          · exact ((Set.disjoint_left.mp hd hxw hxu)).elim
          · have heq := wordCyl_injective (Subset.antisymm hw hsub)
            exact ⟨[], by simp [heq]⟩
          · exact ⟨r, rfl⟩
        obtain ⟨r, rfl⟩ := hwlen
        have hr_eq : u j ++ r = List.replicate j false ++ true :: r := by
          simp [u, List.append_assoc]
        rw [hr_eq, telescopingSpikeMeasure_real_replicate_false_cons_true,
          fairCoinMeasure_real_wordCyl]
        dsimp only [M]
        have hlen : (List.replicate j false ++ true :: r).length = r.length + (j + 1) := by
          simp; omega
        rw [hlen, pow_add (1 / 2 : ℝ) r.length (j + 1)]
        have hpow_cancel : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * (1 / 2 : ℝ) ^ r.length
          _ = (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * (1 / 2 : ℝ) ^ r.length *
                ((2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1)) := by rw [hpow_cancel, mul_one]
          _ = ((2 : ℝ) ^ (j + 1) / ((j + 1 : ℝ) * (j + 2))) *
                ((1 / 2 : ℝ) ^ r.length * (1 / 2 : ℝ) ^ (j + 1)) := by ring
    rcases wordCyl_inter_cases v (u j) with hd | hsub | ⟨r, _, hvu⟩
    · simp [Measure.real, Measure.restrict_apply (measurableSet_wordCyl v), hd.inter_eq]
    · rw [Measure.real, Measure.real,
        Measure.restrict_apply (measurableSet_wordCyl v),
        Measure.restrict_apply (measurableSet_wordCyl v),
        Set.inter_eq_right.mpr hsub]
      exact (hsub_eq (u j) Subset.rfl).le
    · have hvsub : wordCyl v ⊆ wordCyl (u j) := by
        rw [← hvu, wordCyl_append]; exact Set.inter_subset_left
      rw [Measure.real, Measure.real,
        Measure.restrict_apply (measurableSet_wordCyl v),
        Measure.restrict_apply (measurableSet_wordCyl v),
        Set.inter_eq_left.mpr hvsub]
      exact (hsub_eq v hvsub).le
  refine Measure.AbsolutelyContinuous.mk fun A hAm hμA ↦ ?_
  have hcov : A ⊆ {xZero} ∪ ⋃ j : ℕ, A ∩ wordCyl (u j) := fun x hx ↦ by
    by_cases hzx : x = xZero
    · exact Or.inl hzx
    · have hex : ∃ n : ℕ, x.toSeq n = true := by
        by_contra! h
        exact hzx (CantorSeq.ext (funext fun n ↦ by simpa [xZero] using h n))
      classical
      let j := Nat.find hex
      have hju : x ∈ wordCyl (u j) := mem_wordCyl_iff.mpr fun i ↦ by
        dsimp only [u]
        simp only [Fin.getElem_fin]
        rw [List.getElem_append]
        split_ifs with hi
        · rw [List.getElem_replicate]
          exact Bool.eq_false_iff.mpr
            (Nat.find_min hex (by simpa only [List.length_replicate] using hi : (i : ℕ) < j))
        · have heq : (i : ℕ) = j := by
            have hi2 := i.2
            simp only [u, List.length_append, List.length_replicate, List.length_singleton] at hi2
            simp only [List.length_replicate] at hi
            omega
          simp only [List.getElem_singleton]
          rw [heq]
          exact Nat.find_spec hex
      exact Or.inr (mem_iUnion.mpr ⟨j, hx, hju⟩)
  refine le_zero_iff.mp ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_))
  rw [hxZero, zero_add]
  refine (measure_iUnion_le _).trans ?_
  have heq0 : ∀ j : ℕ, telescopingSpikeMeasure (A ∩ wordCyl (u j)) = 0 := fun j ↦ by
    have h1 := hpiece j A
    rw [Measure.restrict_apply hAm, smul_apply, smul_eq_mul,
      Measure.restrict_apply hAm, measure_mono_null Set.inter_subset_left hμA, mul_zero] at h1
    exact le_zero_iff.mp h1
  simp [heq0]

/-- `τ_ν(p) = 0` for all `p ≥ 1`. -/
theorem tau_telescopingSpikeMeasure_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    tau telescopingSpikeMeasure p = 0 := by
  have hpre : ∀ n : ℕ, 1 ≤ n →
      -(p * Real.log ((n : ℝ) + 1)) / ((n : ℝ) * Real.log 2) ≤
        tauPre telescopingSpikeMeasure p n ∧
      tauPre telescopingSpikeMeasure p n ≤ 0 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2
    have hts_pos : 0 < tauSum telescopingSpikeMeasure p n := tauSum_pos_of_pos_exp p n
    have hub : tauSum telescopingSpikeMeasure p n ≤ 1 := by
      rw [tauSum_def]
      calc ∑ w ∈ wordsOfLength n, telescopingSpikeMeasure.real (wordCyl w) ^ p
        _ ≤ ∑ w ∈ wordsOfLength n, telescopingSpikeMeasure.real (wordCyl w) :=
            Finset.sum_le_sum fun w _ ↦ by
              have hle1 : telescopingSpikeMeasure.real (wordCyl w) ≤ 1 := by
                simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
                  (prob_le_one (μ := telescopingSpikeMeasure))
              exact Real.rpow_le_self_of_le_one ENNReal.toReal_nonneg hle1 hp
        _ = 1 := sum_real_wordCyl_eq_one telescopingSpikeMeasure n
    have hlb : (1 / ((n : ℝ) + 1)) ^ p ≤ tauSum telescopingSpikeMeasure p n := by
      let w0 := List.replicate n false
      have hw0 : w0 ∈ wordsOfLength n := mem_wordsOfLength.mpr (by simp [w0])
      have hmeas : telescopingSpikeMeasure.real (wordCyl w0) = 1 / ((n : ℝ) + 1) :=
        telescopingSpikeMeasure_real_replicate_false n
      calc (1 / ((n : ℝ) + 1)) ^ p = telescopingSpikeMeasure.real (wordCyl w0) ^ p := by rw [hmeas]
        _ ≤ tauSum telescopingSpikeMeasure p n := by
            rw [tauSum_def]
            exact Finset.single_le_sum
              (f := fun w ↦ telescopingSpikeMeasure.real (wordCyl w) ^ p)
              (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) hw0
    refine ⟨?_, ?_⟩
    · have hpos_pow : 0 < (1 / ((n : ℝ) + 1)) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have hl := Real.log_le_log hpos_pow hlb
      rw [Real.log_rpow (by positivity), one_div, Real.log_inv] at hl
      rw [tauPre_def]
      calc -(p * Real.log ((n : ℝ) + 1)) / ((n : ℝ) * Real.log 2)
        _ = (1 / ((n : ℝ) * Real.log 2)) * (p * -Real.log ((n : ℝ) + 1)) := by ring
        _ ≤ (1 / ((n : ℝ) * Real.log 2)) * Real.log (tauSum telescopingSpikeMeasure p n) :=
            mul_le_mul_of_nonneg_left hl (one_div_nonneg.mpr hden.le)
    · have hu := Real.log_nonpos hts_pos.le hub
      rw [tauPre_def, one_div]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hden.le) hu
  have hlow_lim : Tendsto (fun n : ℕ ↦ -(p * Real.log ((n : ℝ) + 1)) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine ht.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hprod : Tendsto (fun n : ℕ ↦ -(p / Real.log 2) *
        ((Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(p / Real.log 2))).mul (h1.mul h2)
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hn0, hn1, hlog2]
  have ht : Tendsto (tauPre telescopingSpikeMeasure p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hpre n hn).1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hpre n hn).2⟩)
  rw [tau_def]
  exact ht.limUnder_eq

/-- `τ_ν(p) = 1 - p` for all `p ∈ (0, 1]`. -/
theorem tau_telescopingSpikeMeasure_of_Ioc {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    tau telescopingSpikeMeasure p = 1 - p := by
  have hpre : ∀ n : ℕ, 1 ≤ n →
      (1 - p) - 1 / n ≤ tauPre telescopingSpikeMeasure p n ∧
        tauPre telescopingSpikeMeasure p n ≤ (1 - p) + Real.logb 2 ((n : ℝ) + 1) / n :=
    fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hts_pos : 0 < tauSum telescopingSpikeMeasure p n := tauSum_pos_of_pos_exp p n
    have hlb : (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - p)) ≤
        tauSum telescopingSpikeMeasure p n := by
      let S := (wordsOfLength (n - 1)).image (true :: ·)
      have hS_sub : S ⊆ wordsOfLength n := by
        intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        rw [mem_wordsOfLength] at hv ⊢
        simp [hv]; omega
      have hS_card : S.card = 2 ^ (n - 1) := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.tail_eq_of_cons_eq h),
          card_wordsOfLength]
      calc (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - p))
        _ = (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * p) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
              Nat.cast_sub hn, Nat.cast_one]
            congr 1; ring
        _ = (2 : ℝ) ^ (n - 1) * (((1 / 2 : ℝ) ^ n) ^ p) := by
            rw [Real.rpow_natCast, one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
        _ = ∑ _w ∈ S, ((1 / 2 : ℝ) ^ n) ^ p := by
            rw [Finset.sum_const, hS_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ∑ w ∈ S, telescopingSpikeMeasure.real (wordCyl w) ^ p :=
            Finset.sum_congr rfl fun w hw ↦ by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
              have hvlen : v.length = n - 1 := mem_wordsOfLength.mp hv
              have hcons : true :: v = List.replicate 0 false ++ true :: v := rfl
              rw [hcons, telescopingSpikeMeasure_real_replicate_false_cons_true, hvlen]
              congr 1
              norm_num
              rw [← pow_succ']; congr 1; omega
        _ ≤ tauSum telescopingSpikeMeasure p n := by
            rw [tauSum_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub
              (fun _ _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
    have hub : tauSum telescopingSpikeMeasure p n ≤
        ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
      let w0 := List.replicate n false
      let block : ℕ → Finset (List Bool) := fun j ↦
        (wordsOfLength (n - (j + 1))).image (List.replicate j false ++ true :: ·)
      have hcov : wordsOfLength n ⊆ insert w0 (Finset.biUnion (Finset.range n) block) := by
        intro w hw
        have hwlen : w.length = n := mem_wordsOfLength.mp hw
        cases hidx : firstTrueIdx w with
        | none =>
          rw [firstTrueIdx_none_iff, hwlen] at hidx
          rw [hidx]
          exact Finset.mem_insert_self _ _
        | some j =>
          have hj : j < n := hwlen ▸ firstTrueIdx_some_lt hidx
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr
              ⟨w.drop (j + 1), mem_wordsOfLength.mpr (by simp [hwlen]), ?_⟩⟩)
          have ht : ∀ (i : ℕ) (hij : i < j), w[i]'(by rw [hwlen]; exact hij.trans hj) = false :=
            fun i hij ↦ getElem_lt_of_firstTrueIdx_some hidx hij
          have hj_true : w[j]'(by omega) = true := getElem_of_firstTrueIdx_some hidx
          refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
          have hlen_rep : (List.replicate j false).length = j := List.length_replicate
          rw [List.getElem_append]
          split_ifs with h1
          · rw [List.getElem_replicate]
            exact (ht i (hlen_rep ▸ h1)).symm
          · have hij : j ≤ i := by omega
            rcases eq_or_lt_of_le hij with rfl | hgt
            · simp [hlen_rep, hj_true]
            · have hi_sub : i - (List.replicate j false).length = (i - (j + 1)) + 1 := by
                rw [hlen_rep]; omega
              simp only [hi_sub, List.getElem_cons_succ, List.getElem_drop]
              congr 1; omega
      have hw0_notMem : w0 ∉ (Finset.range n).biUnion block := by
        intro hmem
        simp only [Finset.mem_biUnion, Finset.mem_image, block] at hmem
        obtain ⟨j, _, v, _, hv⟩ := hmem
        have hnone : firstTrueIdx w0 = none := (firstTrueIdx_none_iff _).mpr (by simp [w0])
        have hsome := firstTrueIdx_replicate_false_append_true j v
        rw [hv, hnone] at hsome
        exact absurd hsome (by simp)
      have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint block := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_image, block] at hw1 hw2
        obtain ⟨v₁, _, rfl⟩ := hw1
        obtain ⟨v₂, _, hv⟩ := hw2
        have h1 := firstTrueIdx_replicate_false_append_true j₁ v₁
        have h2 := firstTrueIdx_replicate_false_append_true j₂ v₂
        rw [hv, h1] at h2
        exact hne (Option.some.inj h2)
      have hblock_le : ∀ j ∈ Finset.range n,
          ∑ w ∈ block j, telescopingSpikeMeasure.real (wordCyl w) ^ p ≤
            (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hcard : (block j).card ≤ 2 ^ (n - (j + 1)) :=
          (Finset.card_image_le).trans_eq (card_wordsOfLength _)
        calc ∑ w ∈ block j, telescopingSpikeMeasure.real (wordCyl w) ^ p
          _ ≤ ∑ _w ∈ block j, ((1 / 2 : ℝ) ^ (n - (j + 1))) ^ p :=
              Finset.sum_le_sum fun w hw ↦ by
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
                have hvlen : v.length = n - (j + 1) := mem_wordsOfLength.mp hv
                rw [telescopingSpikeMeasure_real_replicate_false_cons_true, hvlen]
                refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
                have hcoeff : (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ 1 := by
                  rw [div_le_one (by positivity)]
                  exact_mod_cast (by nlinarith : 1 ≤ (j + 1) * (j + 2))
                exact mul_le_of_le_one_left (pow_nonneg (by norm_num) _) hcoeff
          _ = ((block j).card : ℝ) * ((1 / 2 : ℝ) ^ (n - (j + 1))) ^ p := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (n - (j + 1)) * ((1 / 2 : ℝ) ^ (n - (j + 1))) ^ p := by
              gcongr; exact_mod_cast hcard
          _ = (2 : ℝ) ^ (((n - (j + 1) : ℕ) : ℝ) * (1 - p)) := by
              rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (n - (j + 1)),
                ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_add zero_lt_two]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n (j + 1))
                  (sub_nonneg.mpr hp1))
      have hw0_le : telescopingSpikeMeasure.real (wordCyl w0) ^ p ≤
          (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
        have h1 : telescopingSpikeMeasure.real (wordCyl w0) ≤ 1 := by
          simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
            (prob_le_one (μ := telescopingSpikeMeasure))
        calc telescopingSpikeMeasure.real (wordCyl w0) ^ p
          _ ≤ 1 ^ p := Real.rpow_le_rpow ENNReal.toReal_nonneg h1 hp0.le
          _ = 1 := Real.one_rpow p
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p)) :=
              Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp1))
      rw [tauSum_def]
      calc ∑ w ∈ wordsOfLength n, telescopingSpikeMeasure.real (wordCyl w) ^ p
        _ ≤ ∑ w ∈ insert w0 (Finset.biUnion (Finset.range n) block),
              telescopingSpikeMeasure.real (wordCyl w) ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              (fun _ _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
        _ = telescopingSpikeMeasure.real (wordCyl w0) ^ p +
              ∑ j ∈ Finset.range n, ∑ w ∈ block j,
                telescopingSpikeMeasure.real (wordCyl w) ^ p := by
            rw [Finset.sum_insert hw0_notMem, Finset.sum_biUnion hdisj]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p)) + ∑ _j ∈ Finset.range n, (2 : ℝ) ^ ((n : ℝ) * (1 - p)) :=
            add_le_add hw0_le (Finset.sum_le_sum hblock_le)
        _ = ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (1 - p)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [tauPre_eq_logb_div]
    refine ⟨?_, ?_⟩
    · have hl := (Real.logb_le_logb one_lt_two
        (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _))
        hts_pos).mpr hlb
      rw [Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two _).ne'
        (Real.rpow_pos_of_pos zero_lt_two _).ne',
        Real.logb_rpow zero_lt_two one_lt_two.ne',
        Real.logb_rpow zero_lt_two one_lt_two.ne'] at hl
      have hd := div_le_div_of_nonneg_right hl hn_pos.le
      refine le_trans ?_ hd
      field_simp [hn_pos.ne']; linarith
    · have hu := (Real.logb_le_logb one_lt_two hts_pos
        (mul_pos (by positivity) (Real.rpow_pos_of_pos zero_lt_two _))).mpr hub
      rw [Real.logb_mul (by positivity) (Real.rpow_pos_of_pos zero_lt_two _).ne',
        Real.logb_rpow zero_lt_two one_lt_two.ne'] at hu
      have hd := div_le_div_of_nonneg_right hu hn_pos.le
      refine hd.trans_eq ?_
      field_simp [hn_pos.ne']; ring
  have hlow_lim : Tendsto (fun n : ℕ ↦ (1 - p) - 1 / (n : ℝ)) atTop (𝓝 (1 - p)) := by
    simpa using (tendsto_const_nhds (x := 1 - p)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hhigh_lim : Tendsto (fun n : ℕ ↦ (1 - p) + Real.logb 2 ((n : ℝ) + 1) / n)
      atTop (𝓝 (1 - p)) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine ht.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hzero : Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
      have hprod : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ *
          ((Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul (h1.mul h2)
      refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      dsimp only [Real.logb]; field_simp [hn0, hn1, hlog2]
    simpa using (tendsto_const_nhds (x := 1 - p)).add hzero
  have ht : Tendsto (tauPre telescopingSpikeMeasure p) atTop (𝓝 (1 - p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hpre n hn).1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (hpre n hn).2⟩)
  rw [tau_def]
  exact ht.limUnder_eq

/-- `τ_ν` is not differentiable at `p = 1` (left derivative `-1`, right derivative `0`). -/
theorem not_differentiableAt_tau_telescopingSpikeMeasure :
    ¬ DifferentiableAt ℝ (tau telescopingSpikeMeasure) 1 := by
  intro hdiff
  let d := deriv (tau telescopingSpikeMeasure) 1
  have hd : HasDerivAt (tau telescopingSpikeMeasure) d 1 := hdiff.hasDerivAt
  have hR := hd.hasDerivWithinAt (s := Set.Ici 1)
  have hL := hd.hasDerivWithinAt (s := Set.Iic 1)
  have hd0 : d = 0 := by
    have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Ici 1) 1 :=
      hasDerivWithinAt_const 1 (Set.Ici 1) 0
    have hz' : HasDerivWithinAt (tau telescopingSpikeMeasure) 0 (Set.Ici 1) 1 :=
      hz.congr (fun _ hp ↦ tau_telescopingSpikeMeasure_of_one_le hp)
        (tau_telescopingSpikeMeasure_of_one_le le_rfl)
    exact (hR.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
      (hz'.derivWithin (uniqueDiffWithinAt_Ici 1))
  have hd_neg1 : d = -1 := by
    have h1 : HasDerivWithinAt (fun p : ℝ ↦ (1 : ℝ) - p) (-1) (Set.Iic 1) 1 :=
      (hasDerivWithinAt_id (1 : ℝ) (Set.Iic 1)).const_sub 1
    have h_ev : tau telescopingSpikeMeasure =ᶠ[𝓝[Set.Iic 1] 1] fun p : ℝ ↦ (1 : ℝ) - p :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one,
        fun _ ⟨hp0, hp1⟩ ↦ tau_telescopingSpikeMeasure_of_Ioc hp0 hp1⟩
    have h1' : HasDerivWithinAt (tau telescopingSpikeMeasure) (-1) (Set.Iic 1) 1 :=
      h1.congr_of_eventuallyEq h_ev (tau_telescopingSpikeMeasure_of_Ioc zero_lt_one le_rfl)
    exact (hL.derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
      (h1'.derivWithin (uniqueDiffWithinAt_Iic 1))
  linarith

/-- **Counterexample to Literal Eq. (3.2)** (`main.tex:995-1005`):
under only `ν ≪ μ` and `μ` quasi-Bernoulli, `(fairCoinMeasure, telescopingSpikeMeasure)` satisfies
every hypothesis of `main.tex:985-1005`, yet `τ_ν'(1)` fails to exist (and `deriv (tau ν) 1 ≠
deriv (tau μ) 1`), refuting `-τ_ν'(1) = -τ_μ'(1)` and `(q - 1) τ_ν'(1) = (q - 1) τ_μ'(1)` for
all `q ≠ 1`. -/
theorem counterexample_example3_2_literal_e2 :
    IsProbabilityMeasure fairCoinMeasure ∧
    IsProbabilityMeasure telescopingSpikeMeasure ∧
    IsQuasiBernoulliMeasure fairCoinMeasure 1 ∧
    telescopingSpikeMeasure ≪ fairCoinMeasure ∧
    ¬ DifferentiableAt ℝ (tau telescopingSpikeMeasure) 1 ∧
    deriv (tau telescopingSpikeMeasure) 1 ≠ deriv (tau fairCoinMeasure) 1 ∧
    ∀ q : ℝ, q ≠ 1 →
      lowerMultifractalHausdorffDim fairCoinMeasure telescopingSpikeMeasure q ≠
        (((q - 1) * deriv (tau telescopingSpikeMeasure) 1 : ℝ) : EReal) := by
  have hdiff_fair : deriv (tau fairCoinMeasure) 1 = -1 := hasDerivAt_tau_fairCoinMeasure_one.deriv
  have hderiv_spike : deriv (tau telescopingSpikeMeasure) 1 = 0 :=
    deriv_zero_of_not_differentiableAt not_differentiableAt_tau_telescopingSpikeMeasure
  refine ⟨inferInstance, inferInstance, isQuasiBernoulliMeasure_fairCoinMeasure,
    telescopingSpikeMeasure_ac_fairCoin, not_differentiableAt_tau_telescopingSpikeMeasure,
    by rw [hderiv_spike, hdiff_fair]; norm_num, fun q hq ↦ ?_⟩
  have hdim := (example3_2_dimensions_of_ac telescopingSpikeMeasure_ac_fairCoin
    isQuasiBernoulliMeasure_fairCoinMeasure q).2.2.1
  rw [hdim, hdiff_fair, hderiv_spike, mul_zero, mul_neg_one, ne_eq, EReal.coe_eq_coe_iff]
  intro heq
  exact hq (by linarith)

/-- **Sharp Repair of Eq. (3.2)** (`main.tex:995-999`): when `ν ≪ μ` and BOTH `μ` and
`ν` are quasi-Bernoulli probability measures, `τ_ν'(1)` exists, equals `τ_μ'(1)`, and the full
Eq. (3.2) chain holds `ν`-almost everywhere. -/
theorem example3_2_e2_sharp_repair {μ ν : Measure CantorSeq} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) {Cμ Cν : ℝ} (hQBμ : IsQuasiBernoulliMeasure μ Cμ)
    (hQBν : IsQuasiBernoulliMeasure ν Cν) :
    DifferentiableAt ℝ (tau μ) 1 ∧ DifferentiableAt ℝ (tau ν) 1 ∧
      deriv (tau ν) 1 = deriv (tau μ) 1 ∧
      ∀ᵐ x ∂ν,
        Tendsto (fun n : ℕ ↦ Real.logb 2 (ν.real (cantorCyl x n)) / (-n))
          atTop (𝓝 (-deriv (tau ν) 1)) ∧
        Tendsto (fun n : ℕ ↦ Real.logb 2 (ν.real (cantorCyl x n)) / (-n))
          atTop (𝓝 (-deriv (tau μ) 1)) := by
  have h1 := example3_2_e1 hQBμ
  have h2 := example3_2_e1 hQBν
  have h3 := example3_2_e2_of_ac hνμ hQBμ
  have hae : ∀ᵐ x ∂ν,
      Tendsto (fun n : ℕ ↦ Real.logb 2 (ν.real (cantorCyl x n)) / (-n))
        atTop (𝓝 (-deriv (tau ν) 1)) ∧
      Tendsto (fun n : ℕ ↦ Real.logb 2 (ν.real (cantorCyl x n)) / (-n))
        atTop (𝓝 (-deriv (tau μ) 1)) := by
    filter_upwards [h2.2, h3] with x hxν hxμ
    exact ⟨hxν.2, hxμ⟩
  obtain ⟨_, hxν, hxμ⟩ := hae.exists
  have heq : deriv (tau ν) 1 = deriv (tau μ) 1 := by
    linarith [tendsto_nhds_unique hxν hxμ]
  exact ⟨h1.1, h2.1, heq, hae⟩

/-- **Sharp Repair of `main.tex:1001-1005`**: when `ν ≪ μ` and both `μ` and `ν` are
quasi-Bernoulli, `ν` is `(q, μ)`-unidimensional with exact packing dimension and all four
multifractal dimensions equal to `(q - 1) τ_μ'(1) = (q - 1) τ_ν'(1)`. -/
theorem example3_2_dimensions_sharp_repair {μ ν : Measure CantorSeq} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) {Cμ Cν : ℝ} (hQBμ : IsQuasiBernoulliMeasure μ Cμ)
    (hQBν : IsQuasiBernoulliMeasure ν Cν) (q : ℝ) :
    IsMultifractalUnidimensional μ ν q ∧ IsExactMultifractalPackingDim μ ν q ∧
      lowerMultifractalHausdorffDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      upperMultifractalHausdorffDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      lowerMultifractalPackingDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      upperMultifractalPackingDim μ ν q = (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) ∧
      (((q - 1) * deriv (tau μ) 1 : ℝ) : EReal) =
        (((q - 1) * deriv (tau ν) 1 : ℝ) : EReal) := by
  have hd := example3_2_dimensions_of_ac hνμ hQBμ q
  have heq := (example3_2_e2_sharp_repair hνμ hQBμ hQBν).2.2.1
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, by rw [heq]⟩

/-- **Joint Non-Vacuity Witness for Example 3.2**: `(fairCoinMeasure, fairCoinMeasure)` satisfies
every hypothesis of `example3_2_e2_sharp_repair` and `example3_2_dimensions_sharp_repair`
simultaneously, achieving `dim_μ^q(ν) = Dim_μ^q(ν) = 1 - q` for all `q : ℝ`. -/
theorem example3_2_joint_nonvacuity_witness (q : ℝ) :
    IsProbabilityMeasure fairCoinMeasure ∧
    IsQuasiBernoulliMeasure fairCoinMeasure 1 ∧
    deriv (tau fairCoinMeasure) 1 = -1 ∧
    IsMultifractalUnidimensional fairCoinMeasure fairCoinMeasure q ∧
    IsExactMultifractalPackingDim fairCoinMeasure fairCoinMeasure q ∧
    lowerMultifractalHausdorffDim fairCoinMeasure fairCoinMeasure q = ((1 - q : ℝ) : EReal) := by
  have hd := example3_2_dimensions_sharp_repair Measure.AbsolutelyContinuous.rfl
    isQuasiBernoulliMeasure_fairCoinMeasure isQuasiBernoulliMeasure_fairCoinMeasure q
  have hderiv := hasDerivAt_tau_fairCoinMeasure_one.deriv
  refine ⟨inferInstance, isQuasiBernoulliMeasure_fairCoinMeasure, hderiv, hd.1, hd.2.1, ?_⟩
  rw [hd.2.2.1, hderiv]
  congr 1; ring

end CounterexampleAndRepair

end Papers.arxiv_1806_04636

end
