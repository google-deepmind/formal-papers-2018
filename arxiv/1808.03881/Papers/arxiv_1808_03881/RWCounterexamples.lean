module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soubhik Deb, Prasanna Chaporkar, Abhay
   Karandikar, "Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks",
   arXiv:1808.03881 (v1), https://arxiv.org/abs/1808.03881. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1808_03881.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Theorem 2 Discrepancy Counterexamples: `\Delta_{IID}^T` and Unnormalized `\tau_T`

Formalizes concrete genuine-carrier counterexamples for the two Theorem 2
source discrepancies in `arXiv:1808.03881v1`
(`conference_041818.tex`), under standard Lean axioms.

## Main declarations

* `piUnif2`, `ceRateSwitchNet`, `ceRateSwitch_mem_lambdaEpsInterior`,
  `ceRateSwitch_not_isRateStable_iidDecision`: literal `\Delta_{IID}^T` typo in Theorem 2, where
  coupling decisions to an independent `s_{IID}` fails on a
  state-dependent `s_{RW}` channel inside `\Lambda_{1/2}`.
* `lazySymm2Kernel`, `isIrreducible_lazySymm2Kernel`, `isAperiodic_lazySymm2Kernel`,
  `invariant_lazySymm2Kernel`, `rwTwoStateExpectedTau`, `ceTau_ge_half`, `ceTau_not_tendsto_zero`:
  literal unnormalized state-count discrepancy `\tau_T` in the proof of Theorem 2 satisfies
  `E[\tau_T] \ge 1 / 2` for every `T \ge 1` against a genuine irreducible aperiodic 2-state Markov
  chain.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-! ### 1. Literal `\Delta_{IID}^T` typo in Theorem 2 (`ceRateSwitchNet`) -/

/-- Uniform `1 / 2` probability distribution on `Fin 2`. -/
noncomputable def piUnif2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]
    simpa [one_div] using ENNReal.inv_two_add_inv_two)

@[simp]
lemma piUnif2_apply (s : Fin 2) : piUnif2 s = (1 / 2 : ℝ≥0∞) := by
  rw [piUnif2, PMF.ofFintype_apply]

lemma piUnif2_toReal (s : Fin 2) : (piUnif2 s).toReal = 1 / 2 := by
  simp

/-- Rate-switching two-state cellular network (`N = 1`, `S_card = 2`, `M = 3`) where schedule `1`
achieves rate `8` exclusively in topology `0` and schedule `2` achieves rate `8` exclusively in
topology `1`. -/
def ceRateSwitchNet : D2DNetwork 1 2 3 where
  zeroIdx := 0
  powerBS _ _ := 0
  powerD2D _ _ _ := 0
  rateBS s k _ := if (s = 0 ∧ k = 1) ∨ (s = 1 ∧ k = 2) then 8 else 0
  rateD2D _ _ _ _ := 0
  avgPowerLimit _ := 1
  aMax := 5
  muMax := 8
  pMax := 0
  powerBS_zeroIdx _ := rfl
  powerD2D_zeroIdx _ _ := rfl
  rateBS_zeroIdx s _ := by fin_cases s <;> simp
  rateD2D_zeroIdx _ _ _ := rfl
  powerBS_nonneg _ _ := le_rfl
  powerD2D_nonneg _ _ _ := le_rfl
  powerD2D_diag _ _ := rfl
  rateBS_nonneg _ k _ := by split_ifs <;> norm_num
  rateD2D_nonneg _ _ _ _ := le_rfl
  rateD2D_diag _ _ _ := rfl
  rateBS_le_muMax _ k _ := by split_ifs <;> norm_num
  rateD2D_le_muMax _ _ _ _ := by norm_num
  single_receiver_rate _ k _ := by
    simp only [Finset.sum_const_zero, add_zero]
    split_ifs <;> norm_num
  totalPower_le_pMax _ _ := by simp
  avgPowerLimit_nonneg _ := zero_le_one
  aMax_nonneg := by norm_num
  muMax_nonneg := by norm_num
  pMax_nonneg := le_rfl

/-- Arrival rate `![5]` belongs to `ceRateSwitchNet.lambdaEpsInterior` with slack `ε = 1 / 2`
(and `δ = 1 / 4`). -/
theorem ceRateSwitch_mem_lambdaEpsInterior :
    (![(5 : ℝ)] : Fin 1 → ℝ) ∈
      ceRateSwitchNet.lambdaEpsInterior (fun s ↦ (piUnif2 s).toReal) (1 / 2) := by
  rw [D2DNetwork.mem_lambdaEpsInterior_iff]
  let rp : StationaryRandomizedPolicy 1 2 3 :=
    { w := fun s k ↦ if (s = 0 ∧ k = 1) ∨ (s = 1 ∧ k = 2) then 1 else 0
      q := fun _ _ _ ↦ 3 / 4
      w_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      sum_w_le_one := fun s ↦ by fin_cases s <;> simp
      q_nonneg := fun _ _ _ ↦ by norm_num
      q_le_one := fun _ _ _ ↦ by norm_num }
  refine ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; norm_num, 1 / 4, rp,
      by norm_num, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    simp only [D2DNetwork.stationaryOwnService_apply, piUnif2_toReal, Fin.sum_univ_two,
      Fin.sum_univ_three, ceRateSwitchNet, rp]
    norm_num
  · fin_cases i
    simp only [D2DNetwork.stationaryRelayArrival_apply, D2DNetwork.stationaryRelayService_apply,
      piUnif2_toReal, Fin.sum_univ_two, Fin.sum_univ_three, ceRateSwitchNet, rp]
    norm_num
  · fin_cases i
    simp [D2DNetwork.stationaryPower_apply, D2DNetwork.totalPower_apply, ceRateSwitchNet, rp]
    norm_num

/-- Literal `\Delta_{IID}^T` typo in Theorem 2: on independent uniform
topologies `(s_RW, s_IID)`, any stationary decision rule `k_fn (s_IID n ω)` coupled to `s_IID`
instead of `s_RW` achieves expected cellular rate at most `4 < 5` and therefore fails
`IsRateStable` for `![5]` even though `![5] ∈ lambdaEpsInterior _ (1 / 2)`. -/
theorem ceRateSwitch_not_isRateStable_iidDecision (k_fn : Fin 2 → Fin 3)
    (own_sel : Fin 1 → Bool) :
    let pairPMF : PMF (Fin 2 × Fin 2) := piUnif2.bind fun s ↦ piUnif2.map fun t ↦ (s, t)
    let P : Measure (ℕ → Fin 2 × Fin 2) := Measure.infinitePi fun _ ↦ pairPMF.toMeasure
    let sRW : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun n ω ↦ (ω n).1
    let Δ : Policy (ℕ → Fin 2 × Fin 2) 1 3 :=
      { schedule := fun n ω ↦ k_fn (ω n).2
        ownBSIndicator := fun _ _ ↦ own_sel }
    ¬ ceRateSwitchNet.IsRateStable P sRW Δ (![(5 : ℝ)]) := by
  intro pairPMF P sRW Δ
  have hpair_apply (a b : Fin 2) : pairPMF (a, b) = (1 / 4 : ℝ≥0∞) := by
    dsimp only [pairPMF]
    rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    have ht (x : Fin 2) :
        (piUnif2.map fun t ↦ (x, t)) (a, b) = if x = a then 1 / 2 else 0 := by
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
      fin_cases x <;> fin_cases a <;> fin_cases b <;> simp [piUnif2_apply]
    simp_rw [ht]
    fin_cases a <;>
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, Fin.reduceEq, mul_zero,
        add_zero, zero_add, piUnif2_apply]
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
        ENNReal.toReal_mul]
      norm_num
  let Y : Fin 2 × Fin 2 → ℝ := fun p ↦
    ceRateSwitchNet.rateBS p.1 (k_fn p.2) 0 * (if own_sel 0 then 1 else 0)
  let Z : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ := fun n ω ↦ Y (ω n)
  have hY_meas : Measurable Y := Measurable.of_discrete
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ hY_meas.comp (measurable_pi_apply n)
  have hZ_int : Integrable (Z 0) P :=
    Integrable.of_bound (hZ_meas 0).aestronglyMeasurable 8 (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [Z, Y, ceRateSwitchNet]
      split_ifs <;> norm_num)
  have h_eval_indep := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ pairPMF.toMeasure)
  have hZ_indep : Pairwise fun m n ↦ Z m ⟂ᵢ[P] Z n := fun m n hmn ↦
    (h_eval_indep.indepFun hmn).comp hY_meas hY_meas
  have hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P := fun n ↦
    (Measure.identDistrib_eval_infinitePi pairPMF.toMeasure n 0).comp hY_meas
  have hLaw0 : HasLaw (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) pairPMF.toMeasure P :=
    ⟨(measurable_pi_apply 0).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ pairPMF.toMeasure) 0⟩
  have hmean_le : P[Z 0] ≤ 4 := by
    have hint_Y : Integrable Y pairPMF.toMeasure :=
      Integrable.of_bound hY_meas.aestronglyMeasurable 8 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Y, ceRateSwitchNet]; split_ifs <;> norm_num)
    change P[Y ∘ fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0] ≤ 4
    rw [hLaw0.integral_comp hY_meas.aestronglyMeasurable, integral_fintype hint_Y]
    have hsum_eq : (∑ x : Fin 2 × Fin 2, pairPMF.toMeasure.real {x} • Y x) =
        (1 / 4 : ℝ) * ∑ b : Fin 2, ∑ a : Fin 2, Y (a, b) := by
      simp_rw [Measure.real_def,
        PMF.toMeasure_apply_singleton pairPMF _ (measurableSet_singleton _),
        smul_eq_mul, hpair_apply]
      have hc : ((1 / 4 : ℝ≥0∞).toReal) = 1 / 4 := by norm_num
      simp_rw [hc, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsum_eq]
    have hcol (b : Fin 2) : ∑ a : Fin 2, Y (a, b) ≤ 8 := by
      rw [Fin.sum_univ_two]
      dsimp only [Y, ceRateSwitchNet]
      generalize k_fn b = k
      cases own_sel 0 <;> fin_cases k <;> norm_num
    calc (1 / 4 : ℝ) * ∑ b : Fin 2, ∑ a : Fin 2, Y (a, b)
        ≤ (1 / 4 : ℝ) * ∑ _b : Fin 2, (8 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hcol b) (by norm_num)
      _ = 4 := by norm_num
  have hslln := ProbabilityTheory.strong_law_ae_real Z hZ_int hZ_indep hZ_ident
  intro hstable
  rw [D2DNetwork.isRateStable_iff] at hstable
  have hown0 := hstable.2.2.1 0
  obtain ⟨ω₀, hω_lim, hω_own⟩ := (hslln.and hown0).exists
  have heq_emp : (fun T : ℕ ↦ ceRateSwitchNet.empOwnBSRate sRW Δ T ω₀ 0) =
      fun T : ℕ ↦ (∑ n ∈ Finset.range T, Z n ω₀) / (T : ℝ) := by
    ext T
    rw [D2DNetwork.empOwnBSRate_apply, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Z, Y, sRW, Δ, Policy.indReal_apply]
  rw [D2DNetwork.avgOwnBSRate_def, heq_emp, hω_lim.liminf_eq] at hω_own
  simp at hω_own
  linarith

/-! ### 2. Unnormalized `\tau_T` discrepancy in Theorem 2 proof -/

private noncomputable def lazySymm2PMF (s : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun s' : Fin 2 ↦ if s' = s then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞)) (by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
    have h14 : (1 / 4 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
    have hsum : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h34, h14⟩) ENNReal.one_ne_top,
        ENNReal.toReal_add h34 h14]
      norm_num
    fin_cases s
    · rw [Fin.sum_univ_two]
      simpa [h10.symm] using hsum
    · rw [Fin.sum_univ_two]
      simpa [h10, add_comm] using hsum)

private lemma lazySymm2PMF_apply (s s' : Fin 2) :
    lazySymm2PMF s s' = if s' = s then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞) := by
  rw [lazySymm2PMF, PMF.ofFintype_apply]

/-- Genuine non-IID 2-state Markov transition kernel staying with probability `3 / 4` and flipping
with probability `1 / 4`. -/
noncomputable def lazySymm2Kernel : Kernel (Fin 2) (Fin 2) :=
  Kernel.ofPMF lazySymm2PMF

instance instIsMarkovKernelLazySymm2Kernel : IsMarkovKernel lazySymm2Kernel := by
  rw [lazySymm2Kernel]
  infer_instance

lemma lazySymm2Kernel_apply_singleton (s s' : Fin 2) :
    lazySymm2Kernel s {s'} = if s' = s then (3 / 4 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞) := by
  rw [lazySymm2Kernel, Kernel.ofPMF_apply_singleton, lazySymm2PMF_apply]

/-- `lazySymm2Kernel` is irreducible with respect to counting measure. -/
theorem isIrreducible_lazySymm2Kernel : Kernel.IsIrreducible Measure.count lazySymm2Kernel := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro s s'
  refine Kernel.reaches_of_pos ?_
  rw [lazySymm2Kernel_apply_singleton]
  split_ifs <;> norm_num

/-- `lazySymm2Kernel` is aperiodic. -/
theorem isAperiodic_lazySymm2Kernel : lazySymm2Kernel.IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro s
  refine Kernel.period_eq_one_of_pos_apply ?_
  rw [lazySymm2Kernel_apply_singleton]
  simp

/-- Uniform distribution `piUnif2.toMeasure` is invariant under `lazySymm2Kernel`. -/
theorem invariant_lazySymm2Kernel : lazySymm2Kernel.Invariant piUnif2.toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro s'
  rw [tsum_fintype, Fin.sum_univ_two]
  have hpi : ∀ s : Fin 2, piUnif2.toMeasure {s} = (1 / 2 : ℝ≥0∞) := fun s ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), piUnif2_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
  have h14 : (1 / 4 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
  have hsum : (1 / 2 : ℝ≥0∞) * (3 / 4) + (1 / 2) * (1 / 4) = 1 / 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h12 h34, ENNReal.mul_ne_top h12 h14⟩) h12,
      ENNReal.toReal_add (ENNReal.mul_ne_top h12 h34) (ENNReal.mul_ne_top h12 h14),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  simp_rw [hpi, lazySymm2Kernel_apply_singleton]
  fin_cases s'
  · simpa [h10.symm] using hsum
  · simpa [h10, add_comm] using hsum

private noncomputable def twoStateBlockRWWeight (m : ℕ) (ρ : Fin (m + 1) → Fin 2) : ℝ≥0∞ :=
  (if ρ 0 = 0 then 1 else 0) * ∏ t : Fin m, lazySymm2Kernel (ρ t.castSucc) {ρ t.succ}

private lemma sum_twoStateBlockRWWeight_eq_one (m : ℕ) :
    ∑ ρ : Fin (m + 1) → Fin 2, twoStateBlockRWWeight m ρ = 1 := by
  induction m with
  | zero =>
    let e := (Equiv.funUnique (Fin 1) (Fin 2)).symm
    rw [← Equiv.sum_comp e]
    have hterm (s : Fin 2) : twoStateBlockRWWeight 0 (e s) = if s = 0 then 1 else 0 := by
      simp [twoStateBlockRWWeight, e]
    simp [hterm]
  | succ r ih =>
    let e := Fin.snocEquiv (fun _ : Fin (r + 2) ↦ Fin 2)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep (ρ' : Fin (r + 1) → Fin 2) (sLast : Fin 2) :
        twoStateBlockRWWeight (r + 1) (e (sLast, ρ')) =
          twoStateBlockRWWeight r ρ' * lazySymm2Kernel (ρ' (Fin.last r)) {sLast} := by
      dsimp only [twoStateBlockRWWeight]
      rw [Fin.prod_univ_castSucc]
      have h0 : e (sLast, ρ') 0 = ρ' 0 := by rw [Fin.snocEquiv_apply]; simp
      have hprod :
          (∏ t : Fin r, lazySymm2Kernel (e (sLast, ρ') t.castSucc.castSucc)
            {e (sLast, ρ') t.castSucc.succ}) =
            ∏ t : Fin r, lazySymm2Kernel (ρ' t.castSucc) {ρ' t.succ} := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Fin.snocEquiv_apply, ← Fin.castSucc_succ t]
        simp only [Fin.snoc_castSucc]
      have hlast1 : e (sLast, ρ') (Fin.last r).castSucc = ρ' (Fin.last r) := by
        rw [Fin.snocEquiv_apply]; simp [Fin.snoc_castSucc]
      have hlast2 : e (sLast, ρ') (Fin.last r).succ = sLast := by
        rw [Fin.snocEquiv_apply]; simp
      rw [h0, hprod, hlast1, hlast2]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hrow (ρ' : Fin (r + 1) → Fin 2) :
        ∑ sLast : Fin 2, lazySymm2Kernel (ρ' (Fin.last r)) {sLast} = 1 := by
      have h1 : (∑ sLast : Fin 2, lazySymm2Kernel (ρ' (Fin.last r)) {sLast}) =
          (lazySymm2Kernel (ρ' (Fin.last r))) Set.univ := by
        simpa only [Finset.coe_univ] using
          (sum_measure_singleton (s := (Finset.univ : Finset (Fin 2)))
            (μ := lazySymm2Kernel (ρ' (Fin.last r))))
      rw [h1, measure_univ]
    simp_rw [hrow, mul_one]
    exact ih

/-- Expected unnormalized occupancy difference `E[\tau_T]` (`T = m + 1`) between an IID
`piUnif2` chain and the irreducible aperiodic non-IID Markov chain `lazySymm2Kernel` started at `0`,
formalizing the literal definition of `\tau` in lines 338--345 of `arXiv:1808.03881v1`. -/
noncomputable def rwTwoStateExpectedTau (m : ℕ) : ℝ :=
  ∑ σ : Fin (m + 1) → Fin 2, ∑ ρ : Fin (m + 1) → Fin 2,
    ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal *
      |(∑ t : Fin (m + 1), if σ t = 0 then (1 : ℝ) else 0) -
        ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0|

/-- For every block length `T = m + 1 ≥ 1`, `E[\tau_T] ≥ 1 / 2` (so `\tau_T` does not vanish
in expectation without dividing by `T`). -/
theorem ceTau_ge_half (m : ℕ) : 1 / 2 ≤ rwTwoStateExpectedTau m := by
  rw [rwTwoStateExpectedTau, Finset.sum_comm]
  have hρ_sum : ∑ ρ : Fin (m + 1) → Fin 2, (twoStateBlockRWWeight m ρ).toReal = 1 := by
    have hne : ∀ ρ : Fin (m + 1) → Fin 2, twoStateBlockRWWeight m ρ ≠ ∞ := fun ρ ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ ρ)).trans_eq
          (sum_twoStateBlockRWWeight_eq_one m)
    rw [← ENNReal.toReal_sum (fun ρ _ ↦ hne ρ), sum_twoStateBlockRWWeight_eq_one m,
      ENNReal.toReal_one]
  let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin 2)
  have hinner (ρ : Fin (m + 1) → Fin 2) :
      1 / 2 * (twoStateBlockRWWeight m ρ).toReal ≤
        ∑ σ : Fin (m + 1) → Fin 2,
          ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal *
            |(∑ t : Fin (m + 1), if σ t = 0 then (1 : ℝ) else 0) -
              ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0| := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hpair (σ' : Fin m → Fin 2) :
        ((1 / 2 : ℝ) ^ m * (twoStateBlockRWWeight m ρ).toReal) * (1 / 2) ≤
          ∑ sLast : Fin 2,
            ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal *
              |(∑ t : Fin (m + 1), if (e (sLast, σ')) t = 0 then (1 : ℝ) else 0) -
                ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0| := by
      have hsum_snoc (sLast : Fin 2) :
          (∑ t : Fin (m + 1), if (e (sLast, σ')) t = 0 then (1 : ℝ) else 0) =
            (∑ t : Fin m, if σ' t = 0 then (1 : ℝ) else 0) +
              (if sLast = 0 then (1 : ℝ) else 0) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp [e, Fin.snoc_castSucc]
        · simp [e]
      let x : ℝ := (∑ t : Fin m, if σ' t = 0 then (1 : ℝ) else 0) -
        ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0
      rw [Fin.sum_univ_two, hsum_snoc 0, hsum_snoc 1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.isValue, ↓reduceIte, h10, add_zero]
      have hdiff0 : ((∑ t : Fin m, if σ' t = 0 then (1 : ℝ) else 0) + 1 -
          ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0) = x + 1 := by
        dsimp only [x]; ring
      have hdiff1 : ((∑ t : Fin m, if σ' t = 0 then (1 : ℝ) else 0) -
          ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0) = x := rfl
      rw [hdiff0, hdiff1]
      have habs : (1 : ℝ) ≤ |x + 1| + |x| := by
        have htri := abs_sub (x + 1) x
        simpa [add_sub_cancel_left] using htri
      have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ m * (twoStateBlockRWWeight m ρ).toReal :=
        mul_nonneg (by positivity) ENNReal.toReal_nonneg
      calc ((1 / 2 : ℝ) ^ m * (twoStateBlockRWWeight m ρ).toReal) * (1 / 2)
          ≤ ((1 / 2 : ℝ) ^ m * (twoStateBlockRWWeight m ρ).toReal) * (1 / 2 * (|x + 1| + |x|)) :=
            mul_le_mul_of_nonneg_left (by linarith) hp_nn
        _ = ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal * |x + 1| +
              ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal * |x| := by
            rw [pow_succ]; ring
    have hσ_sum : ∑ _σ' : Fin m → Fin 2,
        ((1 / 2 : ℝ) ^ m * (twoStateBlockRWWeight m ρ).toReal) * (1 / 2) =
        1 / 2 * (twoStateBlockRWWeight m ρ).toReal := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    calc 1 / 2 * (twoStateBlockRWWeight m ρ).toReal
        = ∑ σ' : Fin m → Fin 2,
            ((1 / 2 : ℝ) ^ m * (twoStateBlockRWWeight m ρ).toReal) * (1 / 2) := hσ_sum.symm
      _ ≤ ∑ σ' : Fin m → Fin 2, ∑ sLast : Fin 2,
            ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal *
              |(∑ t : Fin (m + 1), if (e (sLast, σ')) t = 0 then (1 : ℝ) else 0) -
                ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0| :=
          Finset.sum_le_sum fun σ' _ ↦ hpair σ'
  calc 1 / 2 = ∑ ρ : Fin (m + 1) → Fin 2, 1 / 2 * (twoStateBlockRWWeight m ρ).toReal := by
        rw [← Finset.mul_sum, hρ_sum, mul_one]
    _ ≤ ∑ ρ : Fin (m + 1) → Fin 2, ∑ σ : Fin (m + 1) → Fin 2,
          ((1 / 2 : ℝ) ^ (m + 1)) * (twoStateBlockRWWeight m ρ).toReal *
            |(∑ t : Fin (m + 1), if σ t = 0 then (1 : ℝ) else 0) -
              ∑ t : Fin (m + 1), if ρ t = 0 then (1 : ℝ) else 0| :=
        Finset.sum_le_sum fun ρ _ ↦ hinner ρ

/-- Consequently, `rwTwoStateExpectedTau` does not tend to `0` as `m → ∞`. -/
theorem ceTau_not_tendsto_zero : ¬ Tendsto rwTwoStateExpectedTau atTop (𝓝 0) := by
  intro ht
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (1 / 4) (by norm_num)
  have h1 := hN₀ N₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (by norm_num) (ceTau_ge_half N₀))] at h1
  linarith [ceTau_ge_half N₀]

end Papers.arxiv_1808_03881
