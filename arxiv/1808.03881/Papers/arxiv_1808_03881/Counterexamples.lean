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

public import Papers.arxiv_1808_03881.OnlineRandomWalk
public import Papers.arxiv_1808_03881.StabilityRegion

import Mathlib.Data.Nat.Log
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Source Discrepancy and Boundary Counterexamples: Rate Region and Relay Stability

Formalizes concrete genuine-carrier counterexamples documenting three mathematical discrepancies
and boundary conditions observed against the compiled `arXiv:1808.03881v1` source
(`conference_041818.tex`), under standard Lean axioms.

## Main declarations

* `D2DNetwork.lambdaIIDLiteralPow`, `ceEq13Net`, `ceEq13_mem_lambdaIIDLiteralPow`,
  `ceEq13_notMem_systemStabilityRegionIID`: literal D2D-only Eq. (13)
  omits cellular power `\ell_{i0k}` and admits unfeasible rate vectors outside `lambdaIID` and
  `systemStabilityRegionIID`.
* `ceRelayNet`, `ceRelayPolicy`, `ceRelay_isRateStableLiteral`, `ceRelay_not_isRateStable`,
  `ceRelay_relayQueue_unbounded`: oscillating non-stationary schedule satisfying the literal
  `liminf` condition in Definition 2 while violating `limsup` incoming
  relay stability (`IsRateStable`) and causing unbounded relay-queue growth.
* `cePowerRatchetNet`, `cePowerRatchetArr`, `isBoundedArrivalPMF_cePowerRatchetArr`,
  `arrivalMean_cePowerRatchetArr`, `cePowerRatchet_mem_lambdaEps_notMem_lambdaEpsInterior`,
  `cePowerRatchet_not_isQueueChainStable_onlineRWTStep`: `lambdaEps` vs `lambdaEpsInterior`
  boundary separation at `avgPowerLimit = 0`, where `\Delta_{RW}^T` fails `IsQueueChainStable`
  for every `0 < T`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Equation (13) literal D2D-only power condition vs `lambdaIID` -/

/-- Literal D2D-only power condition from Eq. (13) of
`arXiv:1808.03881v1`, omitting cellular transmit power `powerBS` from the average power
constraint. -/
def D2DNetwork.lambdaIIDLiteralPow {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (π : Fin S_card → ℝ) : Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    ∃ rp : StationaryRandomizedPolicy N S_card M,
      (∀ i, lam i ≤ net.stationaryOwnService π rp i) ∧
      (∀ i, net.stationaryRelayArrival π rp i ≤ net.stationaryRelayService π rp i) ∧
      (∀ i, ∑ s : Fin S_card, ∑ k : Fin M,
        π s * rp.w s k * ∑ j ∈ Finset.univ.erase i, net.powerD2D k i j ≤ net.avgPowerLimit i)}

lemma D2DNetwork.mem_lambdaIIDLiteralPow_iff {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (π : Fin S_card → ℝ) (lam : Fin N → ℝ) :
    lam ∈ net.lambdaIIDLiteralPow π ↔
      (∀ i, 0 ≤ lam i) ∧
      ∃ rp : StationaryRandomizedPolicy N S_card M,
        (∀ i, lam i ≤ net.stationaryOwnService π rp i) ∧
        (∀ i, net.stationaryRelayArrival π rp i ≤ net.stationaryRelayService π rp i) ∧
        (∀ i, ∑ s : Fin S_card, ∑ k : Fin M,
          π s * rp.w s k * ∑ j ∈ Finset.univ.erase i, net.powerD2D k i j ≤
            net.avgPowerLimit i) := by
  rfl

/-- Single-MS cellular network where cellular schedule `1` yields rate `1` at cellular power
`2 > 1 = avgPowerLimit 0`, while D2D transmit power is `0`. -/
def ceEq13Net : D2DNetwork 1 1 2 where
  zeroIdx := 0
  powerBS k _ := if k = 1 then 2 else 0
  powerD2D _ _ _ := 0
  rateBS _ k _ := if k = 1 then 1 else 0
  rateD2D _ _ _ _ := 0
  avgPowerLimit _ := 1
  aMax := 1
  muMax := 1
  pMax := 2
  powerBS_zeroIdx _ := by simp
  powerD2D_zeroIdx _ _ := rfl
  rateBS_zeroIdx _ := by simp
  rateD2D_zeroIdx _ _ _ := rfl
  powerBS_nonneg k _ := by split_ifs <;> norm_num
  powerD2D_nonneg _ _ _ := le_rfl
  powerD2D_diag _ _ := rfl
  rateBS_nonneg _ k _ := by split_ifs <;> norm_num
  rateD2D_nonneg _ _ _ _ := le_rfl
  rateD2D_diag _ _ _ := rfl
  rateBS_le_muMax _ k _ := by split_ifs <;> norm_num
  rateD2D_le_muMax _ _ _ _ := zero_le_one
  single_receiver_rate _ k _ := by
    simp only [Finset.sum_const_zero, add_zero]
    split_ifs <;> norm_num
  totalPower_le_pMax k _ := by
    simp only [Finset.sum_const_zero, add_zero]
    split_ifs <;> norm_num
  avgPowerLimit_nonneg _ := zero_le_one
  aMax_nonneg := zero_le_one
  muMax_nonneg := zero_le_one
  pMax_nonneg := by norm_num

/-- Arrival rate `![1]` satisfies the literal D2D-only Eq. (13) condition on `ceEq13Net`. -/
theorem ceEq13_mem_lambdaIIDLiteralPow :
    (![(1 : ℝ)] : Fin 1 → ℝ) ∈
      ceEq13Net.lambdaIIDLiteralPow (fun s ↦ (PMF.pure (0 : Fin 1) s).toReal) := by
  rw [D2DNetwork.mem_lambdaIIDLiteralPow_iff]
  let rp : StationaryRandomizedPolicy 1 1 2 :=
    { w := fun _ k ↦ if k = 1 then 1 else 0
      q := fun _ _ _ ↦ 1
      w_nonneg := fun _ k ↦ by split_ifs <;> norm_num
      sum_w_le_one := fun _ ↦ by simp
      q_nonneg := fun _ _ _ ↦ zero_le_one
      q_le_one := fun _ _ _ ↦ le_rfl }
  refine ⟨fun i ↦ by fin_cases i; norm_num, rp, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    simp [ceEq13Net, rp, D2DNetwork.stationaryOwnService_apply]
  · fin_cases i
    simp [ceEq13Net, rp, D2DNetwork.stationaryRelayArrival_apply,
      D2DNetwork.stationaryRelayService_apply]
  · fin_cases i
    simp [ceEq13Net, rp]

/-- Yet `![1]` violates the true power-constrained IID stability region
`ceEq13Net.systemStabilityRegionIID (PMF.pure 0)`. -/
theorem ceEq13_notMem_systemStabilityRegionIID :
    (![(1 : ℝ)] : Fin 1 → ℝ) ∉ ceEq13Net.systemStabilityRegionIID (PMF.pure (0 : Fin 1)) := by
  rw [ceEq13Net.systemStabilityRegionIID_eq_lambdaIID (PMF.pure (0 : Fin 1)),
    D2DNetwork.mem_lambdaIID_iff]
  rintro ⟨-, rp, hown, -, hpow⟩
  have hown0 := hown 0
  have hpow0 := hpow 0
  simp only [ceEq13Net, Matrix.cons_val_zero, D2DNetwork.stationaryOwnService_apply,
    D2DNetwork.stationaryPower_apply, D2DNetwork.totalPower_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Finset.sum_const_zero, add_zero,
    Finset.erase_singleton, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, Fin.isValue,
    Fin.reduceEq, mul_zero, zero_mul, zero_add] at hown0 hpow0
  have hw1 : 1 ≤ rp.w 0 1 := by
    have hq := rp.q_le_one 0 0 1
    have hw := rp.w_nonneg 0 1
    nlinarith
  linarith

/-! ### 2. Definition 2 (`liminf` vs `limsup`) incoming relay rate counterexample -/

/-- Two-MS network (`N = 2`, `S_card = 1`, `M = 3`) with D2D link `(0, 1)` active on schedule `1`
and cellular BS links `(0, 0)` and `(1, 0)` active on schedule `2`. -/
def ceRelayNet : D2DNetwork 2 1 3 where
  zeroIdx := 0
  powerBS _ _ := 0
  powerD2D _ _ _ := 0
  rateBS _ k _ := if k = 2 then 1 else 0
  rateD2D _ k i j := if k = 1 ∧ i = 0 ∧ j = 1 then 1 else 0
  avgPowerLimit _ := 1
  aMax := 1
  muMax := 1
  pMax := 0
  powerBS_zeroIdx _ := rfl
  powerD2D_zeroIdx _ _ := rfl
  rateBS_zeroIdx _ := by simp
  rateD2D_zeroIdx _ _ _ := by simp
  powerBS_nonneg _ _ := le_rfl
  powerD2D_nonneg _ _ _ := le_rfl
  powerD2D_diag _ _ := rfl
  rateBS_nonneg _ k _ := by split_ifs <;> norm_num
  rateD2D_nonneg _ k i j := by split_ifs <;> norm_num
  rateD2D_diag _ k i := by
    by_cases h : k = 1 ∧ i = 0 ∧ i = 1
    · omega
    · simp [h]
  rateBS_le_muMax _ k _ := by split_ifs <;> norm_num
  rateD2D_le_muMax _ k i j := by split_ifs <;> norm_num
  single_receiver_rate _ k i := by fin_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_two]
  totalPower_le_pMax _ _ := by simp
  avgPowerLimit_nonneg _ := zero_le_one
  aMax_nonneg := zero_le_one
  muMax_nonneg := zero_le_one
  pMax_nonneg := le_rfl

private def oscPhase (n : ℕ) : Bool :=
  decide (n < 2 * 4 ^ (Nat.log 4 n))

private def oscCount (T : ℕ) : ℕ :=
  ∑ n ∈ Finset.range T, if oscPhase n = true then 1 else 0

private lemma oscPhase_true_of_Ico {k n : ℕ} (h1 : 4 ^ k ≤ n) (h2 : n < 2 * 4 ^ k) :
    oscPhase n = true := by
  have hlt : n < 4 ^ (k + 1) := lt_of_lt_of_le h2 (by rw [pow_succ]; omega)
  have hlog : Nat.log 4 n = k := Nat.log_eq_iff (by omega) |>.mpr ⟨h1, hlt⟩
  simp [oscPhase, hlog, h2]

private lemma oscPhase_false_of_Ico {k n : ℕ} (h1 : 2 * 4 ^ k ≤ n) (h2 : n < 4 ^ (k + 1)) :
    oscPhase n = false := by
  have h1' : 4 ^ k ≤ n := le_trans (by omega) h1
  have hlog : Nat.log 4 n = k := Nat.log_eq_iff (by omega) |>.mpr ⟨h1', h2⟩
  simp only [oscPhase, hlog, decide_eq_false_iff_not, not_lt]
  exact h1

private lemma oscCount_add_split {a b : ℕ} (hab : a ≤ b) :
    oscCount b = oscCount a + ∑ n ∈ Finset.Ico a b, if oscPhase n = true then 1 else 0 :=
  (Finset.sum_range_add_sum_Ico (fun n ↦ if oscPhase n = true then 1 else 0) hab).symm

private lemma oscCount_two_mul_pow (k : ℕ) :
    oscCount (2 * 4 ^ k) = oscCount (4 ^ k) + 4 ^ k := by
  have hab : 4 ^ k ≤ 2 * 4 ^ k := by omega
  rw [oscCount_add_split hab]
  congr 1
  calc ∑ n ∈ Finset.Ico (4 ^ k) (2 * 4 ^ k), (if oscPhase n = true then 1 else 0)
      = ∑ _n ∈ Finset.Ico (4 ^ k) (2 * 4 ^ k), 1 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        simp [oscPhase_true_of_Ico hn.1 hn.2]
    _ = 2 * 4 ^ k - 4 ^ k := by simp
    _ = 4 ^ k := by omega

private lemma oscCount_pow_succ (k : ℕ) :
    oscCount (4 ^ (k + 1)) = oscCount (2 * 4 ^ k) := by
  have hab : 2 * 4 ^ k ≤ 4 ^ (k + 1) := by rw [pow_succ]; omega
  rw [oscCount_add_split hab]
  have hz : ∑ n ∈ Finset.Ico (2 * 4 ^ k) (4 ^ (k + 1)),
      (if oscPhase n = true then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      simp [oscPhase_false_of_Ico hn.1 hn.2]
  rw [hz, add_zero]

private lemma three_mul_oscCount_pow (k : ℕ) :
    3 * oscCount (4 ^ k) = 4 ^ k + 2 := by
  induction k with
  | zero =>
    have h0 : oscPhase 0 = true := by simp [oscPhase]
    rw [pow_zero, oscCount, Finset.sum_range_one, h0]
    norm_num
  | succ m ih =>
    rw [oscCount_pow_succ m, oscCount_two_mul_pow m, pow_succ]
    omega

private lemma three_mul_oscCount_two_mul_pow (k : ℕ) :
    3 * oscCount (2 * 4 ^ k) = 4 * 4 ^ k + 2 := by
  rw [oscCount_two_mul_pow k]
  have ih := three_mul_oscCount_pow k
  omega

private lemma three_mul_oscCount_le (T : ℕ) :
    3 * oscCount T ≤ 2 * T + 2 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [oscCount]
  · let k := Nat.log 4 T
    have hk1 : 4 ^ k ≤ T := Nat.pow_log_le_self 4 hT.ne'
    have hk2 : T < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
    rcases lt_or_ge T (2 * 4 ^ k) with hlt | hge
    · rw [oscCount_add_split hk1]
      have hmid :
          ∑ n ∈ Finset.Ico (4 ^ k) T, (if oscPhase n = true then 1 else 0) = T - 4 ^ k :=
        calc ∑ n ∈ Finset.Ico (4 ^ k) T, (if oscPhase n = true then 1 else 0)
            = ∑ _n ∈ Finset.Ico (4 ^ k) T, 1 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [Finset.mem_Ico] at hn
              simp [oscPhase_true_of_Ico hn.1 (lt_trans hn.2 hlt)]
          _ = T - 4 ^ k := by simp
      have h3 := three_mul_oscCount_pow k
      rw [hmid]
      omega
    · have hle : oscCount T ≤ oscCount (4 ^ (k + 1)) := by
        rw [oscCount_add_split hk2.le]
        omega
      rw [oscCount_pow_succ] at hle
      have h3 := three_mul_oscCount_two_mul_pow k
      omega

/-- Deterministic oscillating policy `ceRelayPolicy` choosing schedule `1` on `[4^k, 2 * 4^k)`
and schedule `2` on `[2 * 4^k, 4^(k + 1))`, routing own traffic of MS `0` and relay traffic of
MS `1` to the base station. -/
def ceRelayPolicy : Policy Unit 2 3 where
  schedule n _ := if oscPhase n = true then 1 else 2
  ownBSIndicator _ _ i := if i = 0 then true else false

private lemma ceRelay_empLinkRate_eq (T : ℕ) :
    ceRelayNet.empLinkRate (fun _ _ ↦ (0 : Fin 1)) ceRelayPolicy T () 0 1 =
      (oscCount T : ℝ) / (T : ℝ) := by
  rw [D2DNetwork.empLinkRate_apply, oscCount, Nat.cast_sum, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [ceRelayNet, ceRelayPolicy]
  cases oscPhase n <;> simp

private lemma ceRelay_empOwnBSRate_zero_eq (T : ℕ) :
    ceRelayNet.empOwnBSRate (fun _ _ ↦ (0 : Fin 1)) ceRelayPolicy T () 0 =
      ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) := by
  rw [D2DNetwork.empOwnBSRate_apply, inv_mul_eq_div]
  congr 1
  have hsplit : ∑ n ∈ Finset.range T,
      ceRelayNet.rateBS 0 (ceRelayPolicy.schedule n ()) 0 * ceRelayPolicy.indReal n () 0 =
      ∑ n ∈ Finset.range T, (1 - (if oscPhase n = true then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [ceRelayNet, ceRelayPolicy, Policy.indReal_apply]
    cases oscPhase n <;> norm_num
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    oscCount, Nat.cast_sum]
  push_cast
  rfl

private lemma ceRelay_empRelayBSRate_one_eq (T : ℕ) :
    ceRelayNet.empRelayBSRate (fun _ _ ↦ (0 : Fin 1)) ceRelayPolicy T () 1 =
      ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) := by
  rw [D2DNetwork.empRelayBSRate_apply, inv_mul_eq_div]
  congr 1
  have hsplit : ∑ n ∈ Finset.range T,
      ceRelayNet.rateBS 0 (ceRelayPolicy.schedule n ()) 1 * (1 - ceRelayPolicy.indReal n () 1) =
      ∑ n ∈ Finset.range T, (1 - (if oscPhase n = true then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [ceRelayNet, ceRelayPolicy, Policy.indReal_apply]
    cases oscPhase n <;> norm_num
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    oscCount, Nat.cast_sum]
  push_cast
  rfl

private lemma ceRelay_empRelayArrivalRate_one_eq (T : ℕ) :
    ceRelayNet.empRelayArrivalRate (fun _ _ ↦ (0 : Fin 1)) ceRelayPolicy T () 1 =
      (oscCount T : ℝ) / (T : ℝ) := by
  rw [ceRelayNet.empRelayArrivalRate_eq_sum_empLinkRate]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase, Finset.sum_singleton, ceRelay_empLinkRate_eq]

private lemma ceRelay_ratio_pow_tendsto :
    Tendsto (fun k : ℕ ↦ (oscCount (4 ^ k) : ℝ) / ((4 ^ k : ℕ) : ℝ)) atTop (𝓝 (1 / 3)) := by
  have hrew : (fun k : ℕ ↦ (oscCount (4 ^ k) : ℝ) / ((4 ^ k : ℕ) : ℝ)) =
      fun k : ℕ ↦ (1 / 3 : ℝ) + (2 / 3 : ℝ) * ((4 : ℝ) ^ k)⁻¹ := by
    ext k
    have hk : (0 : ℝ) < (4 ^ k : ℕ) := Nat.cast_pos.mpr (pow_pos (by norm_num) k)
    have h3 : (3 : ℝ) * (oscCount (4 ^ k) : ℝ) = ((4 ^ k : ℕ) : ℝ) + 2 := by
      exact_mod_cast three_mul_oscCount_pow k
    push_cast at h3 hk ⊢
    field_simp [hk.ne']
    linarith
  rw [hrew]
  have hinv : Tendsto (fun k : ℕ ↦ ((4 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)

private lemma ceRelay_ratio_two_mul_pow_tendsto :
    Tendsto (fun k : ℕ ↦ (oscCount (2 * 4 ^ k) : ℝ) / ((2 * 4 ^ k : ℕ) : ℝ)) atTop
      (𝓝 (2 / 3)) := by
  have hrew : (fun k : ℕ ↦ (oscCount (2 * 4 ^ k) : ℝ) / ((2 * 4 ^ k : ℕ) : ℝ)) =
      fun k : ℕ ↦ (2 / 3 : ℝ) + (1 / 3 : ℝ) * ((4 : ℝ) ^ k)⁻¹ := by
    ext k
    have hk : (0 : ℝ) < (2 * 4 ^ k : ℕ) := Nat.cast_pos.mpr (by positivity)
    have h3 : (3 : ℝ) * (oscCount (2 * 4 ^ k) : ℝ) = 4 * ((4 ^ k : ℕ) : ℝ) + 2 := by
      exact_mod_cast three_mul_oscCount_two_mul_pow k
    push_cast at h3 hk ⊢
    field_simp [hk.ne']
    linarith
  rw [hrew]
  have hinv : Tendsto (fun k : ℕ ↦ ((4 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)

/-- Under the literal `liminf` condition of Definition 2, `ceRelayPolicy`
satisfies `IsRateStableLiteral` for arrival rates `![1 / 3, 0]`. -/
theorem ceRelay_isRateStableLiteral :
    ceRelayNet.IsRateStableLiteral (Measure.dirac ()) (fun _ _ ↦ (0 : Fin 1)) ceRelayPolicy
      (![(1 / 3 : ℝ), 0]) := by
  rw [D2DNetwork.isRateStableLiteral_iff, D2DNetwork.isFeasible_iff]
  have hlow_bs : ∀ T : ℕ, 1 ≤ T →
      (1 / 3 : ℝ) - 2 / (3 * (T : ℝ)) ≤
        ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) := fun T hT ↦ by
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have h3 : 3 * (oscCount T : ℝ) ≤ 2 * (T : ℝ) + 2 := by
      exact_mod_cast three_mul_oscCount_le T
    rw [le_div_iff₀ hTr]
    field_simp [hTr.ne']
    linarith
  have hlim_sub : Tendsto (fun T : ℕ ↦ (1 / 3 : ℝ) - 2 / (3 * (T : ℝ))) atTop (𝓝 (1 / 3)) := by
    have hinv : Tendsto (fun T : ℕ ↦ (2 / 3 : ℝ) * (T : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have hrew : (fun T : ℕ ↦ (1 / 3 : ℝ) - 2 / (3 * (T : ℝ))) =
        fun T : ℕ ↦ (1 / 3 : ℝ) - (2 / 3 : ℝ) * (T : ℝ)⁻¹ := by
      ext T; ring
    rw [hrew]
    simpa using tendsto_const_nhds.sub hinv
  have hbd_sub : ∀ T : ℕ, 0 ≤ ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) ∧
      ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) ≤ 1 := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hosc : oscCount T ≤ T := by
        calc oscCount T ≤ ∑ _n ∈ Finset.range T, 1 := Finset.sum_le_sum fun _ _ ↦ by
              split_ifs <;> norm_num
          _ = T := by simp
      have hosc_r : (oscCount T : ℝ) ≤ T := by exact_mod_cast hosc
      exact ⟨div_nonneg (sub_nonneg.mpr hosc_r) hTr.le,
        (div_le_one hTr).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (oscCount T)])⟩
  have hliminf_ge : (1 / 3 : ℝ) ≤
      liminf (fun T : ℕ ↦ ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ)) atTop := by
    rw [← hlim_sub.liminf_eq]
    refine liminf_le_liminf (eventually_atTop.mpr ⟨1, fun T hT ↦ hlow_bs T hT⟩)
      hlim_sub.isBoundedUnder_ge
      (Filter.isCoboundedUnder_ge_of_eventually_le atTop
        (eventually_atTop.mpr ⟨0, fun T _ ↦ (hbd_sub T).2⟩))
  have hbd_osc : ∀ T : ℕ, 0 ≤ (oscCount T : ℝ) / (T : ℝ) ∧ (oscCount T : ℝ) / (T : ℝ) ≤ 1 :=
    fun T ↦ by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
        have hosc : oscCount T ≤ T := by
          calc oscCount T ≤ ∑ _n ∈ Finset.range T, 1 := Finset.sum_le_sum fun _ _ ↦ by
                split_ifs <;> norm_num
            _ = T := by simp
        have hosc_r : (oscCount T : ℝ) ≤ T := by exact_mod_cast hosc
        exact ⟨div_nonneg (Nat.cast_nonneg _) hTr.le, (div_le_one hTr).mpr hosc_r⟩
  have hpow_mono : StrictMono (fun k : ℕ ↦ 4 ^ k) :=
    fun m n h ↦ Nat.pow_lt_pow_right (by norm_num) h
  have hliminf_osc_le :
      liminf (fun T : ℕ ↦ (oscCount T : ℝ) / (T : ℝ)) atTop ≤ 1 / 3 :=
    (tendsto_subseq_le_limsup_and_ge_liminf (u := fun T : ℕ ↦ (oscCount T : ℝ) / (T : ℝ))
      hpow_mono ceRelay_ratio_pow_tendsto hbd_osc).1
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine ae_of_all _ fun _ ↦ ?_
    simp [D2DNetwork.avgPower_def, D2DNetwork.empPower_apply, ceRelayNet]
  · refine ae_of_all _ fun _ ↦ ?_
    fin_cases i
    · have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      change ![1 / 3, 0] (0 : Fin 2) ≤
        ceRelayNet.avgOwnBSRate (fun _ _ ↦ 0) ceRelayPolicy () 0 +
          ∑ j ∈ Finset.univ.erase (0 : Fin 2),
            ceRelayNet.avgLinkRate (fun _ _ ↦ 0) ceRelayPolicy () 0 j
      rw [herase, Finset.sum_singleton, D2DNetwork.avgOwnBSRate_def, D2DNetwork.avgLinkRate_def]
      simp_rw [ceRelay_empOwnBSRate_zero_eq, ceRelay_empLinkRate_eq]
      have hnn : 0 ≤ liminf (fun T : ℕ ↦ (oscCount T : ℝ) / (T : ℝ)) atTop :=
        le_liminf_of_le
          (Filter.isCoboundedUnder_ge_of_eventually_le atTop
            (eventually_atTop.mpr ⟨0, fun T _ ↦ (hbd_osc T).2⟩))
          (eventually_atTop.mpr ⟨0, fun T _ ↦ (hbd_osc T).1⟩)
      norm_num
      linarith
    · have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      change ![1 / 3, 0] (1 : Fin 2) ≤
        ceRelayNet.avgOwnBSRate (fun _ _ ↦ 0) ceRelayPolicy () 1 +
          ∑ j ∈ Finset.univ.erase (1 : Fin 2),
            ceRelayNet.avgLinkRate (fun _ _ ↦ 0) ceRelayPolicy () 1 j
      rw [herase, Finset.sum_singleton, D2DNetwork.avgOwnBSRate_def, D2DNetwork.avgLinkRate_def]
      have h0' : (fun T ↦ ceRelayNet.empOwnBSRate (fun _ _ ↦ 0) ceRelayPolicy T () 1) =
          fun _ ↦ 0 := funext fun T ↦ by simp [ceRelayNet, ceRelayPolicy]
      have h1' : (fun T ↦ ceRelayNet.empLinkRate (fun _ _ ↦ 0) ceRelayPolicy T () 1 0) =
          fun _ ↦ 0 := funext fun T ↦ by simp [ceRelayNet, ceRelayPolicy]
      rw [h0', h1', liminf_const]
      norm_num
  · refine ae_of_all _ fun _ ↦ ?_
    fin_cases i
    · have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      change ∑ j ∈ Finset.univ.erase (0 : Fin 2),
            ceRelayNet.avgLinkRate (fun _ _ ↦ 0) ceRelayPolicy () j 0 ≤
          ceRelayNet.avgRelayBSRate (fun _ _ ↦ 0) ceRelayPolicy () 0
      rw [herase, Finset.sum_singleton, D2DNetwork.avgLinkRate_def, D2DNetwork.avgRelayBSRate_def]
      have h10 : (fun T ↦ ceRelayNet.empLinkRate (fun _ _ ↦ 0) ceRelayPolicy T () 1 0) =
          fun _ ↦ 0 := funext fun T ↦ by simp [ceRelayNet, ceRelayPolicy]
      have h0bs : (fun T ↦ ceRelayNet.empRelayBSRate (fun _ _ ↦ 0) ceRelayPolicy T () 0) =
          fun _ ↦ 0 := funext fun T ↦ by simp [ceRelayNet, ceRelayPolicy, Policy.indReal_apply]
      rw [h10, h0bs, liminf_const]
    · have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      change ∑ j ∈ Finset.univ.erase (1 : Fin 2),
            ceRelayNet.avgLinkRate (fun _ _ ↦ 0) ceRelayPolicy () j 1 ≤
          ceRelayNet.avgRelayBSRate (fun _ _ ↦ 0) ceRelayPolicy () 1
      rw [herase, Finset.sum_singleton, D2DNetwork.avgLinkRate_def, D2DNetwork.avgRelayBSRate_def]
      simp_rw [ceRelay_empLinkRate_eq, ceRelay_empRelayBSRate_one_eq]
      exact hliminf_osc_le.trans hliminf_ge

/-- Under the sharp `limsup` incoming relay condition `IsRateStable`, `ceRelayPolicy` fails for
`![1 / 3, 0]`. -/
theorem ceRelay_not_isRateStable :
    ¬ ceRelayNet.IsRateStable (Measure.dirac ()) (fun _ _ ↦ (0 : Fin 1)) ceRelayPolicy
      (![(1 / 3 : ℝ), 0]) := by
  rw [D2DNetwork.isRateStable_iff]
  rintro ⟨-, -, -, hrel⟩
  have ha : ceRelayNet.avgRelayArrivalRate (fun _ _ ↦ 0) ceRelayPolicy () 1 ≤
      ceRelayNet.avgRelayBSRate (fun _ _ ↦ 0) ceRelayPolicy () 1 := by
    have hm := hrel 1
    rw [ae_iff] at hm
    by_contra hnot
    have hsub : {()} ⊆ {ω : Unit | ¬ ceRelayNet.avgRelayArrivalRate (fun _ _ ↦ 0) ceRelayPolicy
        ω 1 ≤ ceRelayNet.avgRelayBSRate (fun _ _ ↦ 0) ceRelayPolicy ω 1} := by
      intro u hu
      have hu' : u = () := hu
      subst hu'
      exact hnot
    have h0 := measure_mono_null hsub hm
    simp at h0
  have hphi : StrictMono (fun k : ℕ ↦ 2 * 4 ^ k) := fun m n h ↦
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num : 1 < 4) h) (by norm_num)
  have hbd_osc : ∀ T : ℕ, 0 ≤ (oscCount T : ℝ) / (T : ℝ) ∧ (oscCount T : ℝ) / (T : ℝ) ≤ 1 :=
    fun T ↦ by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
        have hosc : oscCount T ≤ T := by
          calc oscCount T ≤ ∑ _n ∈ Finset.range T, 1 := Finset.sum_le_sum fun _ _ ↦ by
                split_ifs <;> norm_num
            _ = T := by simp
        exact ⟨div_nonneg (Nat.cast_nonneg _) hTr.le,
          (div_le_one hTr).mpr (by exact_mod_cast hosc)⟩
  have hbd_sub : ∀ T : ℕ, 0 ≤ ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) ∧
      ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ) ≤ 1 := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hosc : oscCount T ≤ T := by
        calc oscCount T ≤ ∑ _n ∈ Finset.range T, 1 := Finset.sum_le_sum fun _ _ ↦ by
              split_ifs <;> norm_num
          _ = T := by simp
      have hosc_r : (oscCount T : ℝ) ≤ T := by exact_mod_cast hosc
      exact ⟨div_nonneg (sub_nonneg.mpr hosc_r) hTr.le,
        (div_le_one hTr).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (oscCount T)])⟩
  have hsub_tend :
      Tendsto (fun k : ℕ ↦ (((2 * 4 ^ k : ℕ) : ℝ) - (oscCount (2 * 4 ^ k) : ℝ)) /
        ((2 * 4 ^ k : ℕ) : ℝ)) atTop (𝓝 (1 / 3)) := by
    have hrew : (fun k : ℕ ↦ (((2 * 4 ^ k : ℕ) : ℝ) - (oscCount (2 * 4 ^ k) : ℝ)) /
        ((2 * 4 ^ k : ℕ) : ℝ)) =
        fun k : ℕ ↦ 1 - (oscCount (2 * 4 ^ k) : ℝ) / ((2 * 4 ^ k : ℕ) : ℝ) := by
      ext k
      have hk : ((2 * 4 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]
    rw [hrew, show (1 / 3 : ℝ) = 1 - 2 / 3 by norm_num]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub ceRelay_ratio_two_mul_pow_tendsto
  have hsup_ge : (2 / 3 : ℝ) ≤
      ceRelayNet.avgRelayArrivalRate (fun _ _ ↦ 0) ceRelayPolicy () 1 := by
    rw [D2DNetwork.avgRelayArrivalRate_def]
    simp_rw [ceRelay_empRelayArrivalRate_one_eq]
    exact (tendsto_subseq_le_limsup_and_ge_liminf (u := fun T : ℕ ↦ (oscCount T : ℝ) / (T : ℝ))
      hphi ceRelay_ratio_two_mul_pow_tendsto hbd_osc).2
  have hinf_le :
      ceRelayNet.avgRelayBSRate (fun _ _ ↦ 0) ceRelayPolicy () 1 ≤ 1 / 3 := by
    rw [D2DNetwork.avgRelayBSRate_def]
    simp_rw [ceRelay_empRelayBSRate_one_eq]
    exact (tendsto_subseq_le_limsup_and_ge_liminf
      (u := fun T : ℕ ↦ ((T : ℝ) - (oscCount T : ℝ)) / (T : ℝ)) hphi hsub_tend hbd_sub).1
  linarith

/-- Moreover, along `T = 2 * 4^k`, the actual relay-queue backlog `relayQ 1` of `ceRelayPolicy`
grows linearly without bound: `(2 * 4^k + 4) / 3 ≤ relayQ 1`. -/
theorem ceRelay_relayQueue_unbounded (k : ℕ) :
    ((2 * (4 ^ k : ℕ) : ℝ) + 4) / 3 ≤
      (ceRelayNet.queueTrajectorySplit (zeroQueueBacklog 2) (fun _ ↦ 0)
        (fun n ↦ ceRelayPolicy.schedule n ()) (fun n ↦ ceRelayPolicy.ownBSIndicator n ())
        (fun _ _ ↦ 0) (2 * 4 ^ k)).relayQ 1 := by
  have hgen (T : ℕ) :
      (oscCount T : ℝ) - ((T : ℝ) - (oscCount T : ℝ)) ≤
        (ceRelayNet.queueTrajectorySplit (zeroQueueBacklog 2) (fun _ ↦ 0)
          (fun n ↦ ceRelayPolicy.schedule n ()) (fun n ↦ ceRelayPolicy.ownBSIndicator n ())
          (fun _ _ ↦ 0) T).relayQ 1 := by
    induction T with
    | zero => simp [oscCount]
    | succ m ih =>
      rw [D2DNetwork.queueTrajectorySplit_succ, D2DNetwork.queueStepSplit_relayQ,
        D2DNetwork.nextRelayQueueSplit_apply]
      have hosc_succ : oscCount (m + 1) = oscCount m + if oscPhase m = true then 1 else 0 := by
        rw [oscCount, oscCount, Finset.sum_range_succ]
      rw [hosc_succ, Nat.cast_add]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hind1 : ceRelayPolicy.ownBSIndicator m () 1 = false := by
        simp [ceRelayPolicy, h10]
      have hd2d_m :
          ∑ j : Fin 2, ceRelayNet.rateD2D 0 (ceRelayPolicy.schedule m ()) j 1 =
            if oscPhase m = true then (1 : ℝ) else 0 := by
        rw [Fin.sum_univ_two]
        cases hph : oscPhase m <;> simp [ceRelayNet, ceRelayPolicy, hph]
      have hbs_m : ceRelayNet.rateBS 0 (ceRelayPolicy.schedule m ()) 1 =
          if oscPhase m = true then (0 : ℝ) else 1 := by
        cases hph : oscPhase m <;> simp [ceRelayNet, ceRelayPolicy, hph]
      rw [hind1, hbs_m, hd2d_m]
      cases hph : oscPhase m
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero]
        have hmax := le_max_left
          ((ceRelayNet.queueTrajectorySplit (zeroQueueBacklog 2) (fun _ ↦ 0)
            (fun n ↦ ceRelayPolicy.schedule n ()) (fun n ↦ ceRelayPolicy.ownBSIndicator n ())
            (fun _ _ ↦ 0) m).relayQ 1 - 1) 0
        push_cast; linarith
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Nat.cast_one]
        have hmax := le_max_left
          ((ceRelayNet.queueTrajectorySplit (zeroQueueBacklog 2) (fun _ ↦ 0)
            (fun n ↦ ceRelayPolicy.schedule n ()) (fun n ↦ ceRelayPolicy.ownBSIndicator n ())
            (fun _ _ ↦ 0) m).relayQ 1) 0
        push_cast; linarith
  have h3 : (3 : ℝ) * (oscCount (2 * 4 ^ k) : ℝ) = 4 * ((4 ^ k : ℕ) : ℝ) + 2 := by
    exact_mod_cast three_mul_oscCount_two_mul_pow k
  have hspec := hgen (2 * 4 ^ k)
  push_cast at h3 hspec ⊢
  linarith

/-! ### 3. Boundary separation between `lambdaEps` and `lambdaEpsInterior` at `avgPowerLimit = 0` -/

/-- Single-MS discrete cellular network (`N = 1`, `S_card = 1`, `M = 3`) with zero average power
limit `avgPowerLimitNat = ![0]`, a zero-power schedule `k = 1` of rate `2`, and a positive-power
schedule `k = 2` (`powerBSNat = 1`, `rateBSNat = 3`) that ratchets `virtQ` upward whenever
`virtQ < max(ownQ, relayQ)`. -/
def cePowerRatchetNet : DiscreteD2DNetwork 1 1 3 where
  zeroIdx := 0
  powerBSNat k _ := if k = 2 then 1 else 0
  powerD2DNat _ _ _ := 0
  rateBSNat _ k _ := if k = 1 then 2 else if k = 2 then 3 else 0
  rateD2DNat _ _ _ _ := 0
  avgPowerLimitNat _ := 0
  aMaxNat := 3
  muMaxNat := 3
  pMaxNat := 1
  powerBSNat_zeroIdx i := by fin_cases i; decide
  powerD2DNat_zeroIdx i j := by fin_cases i; fin_cases j; decide
  rateBSNat_zeroIdx s i := by fin_cases s; fin_cases i; decide
  rateD2DNat_zeroIdx s i j := by fin_cases s; fin_cases i; fin_cases j; decide
  powerD2DNat_diag k i := by fin_cases k <;> fin_cases i <;> decide
  rateD2DNat_diag s k i := by fin_cases s; fin_cases k <;> fin_cases i <;> decide
  single_receiver_rateNat s k i := by fin_cases s; fin_cases k <;> fin_cases i <;> decide
  totalPowerNat_le_pMaxNat k i := by fin_cases k <;> fin_cases i <;> decide

/-- Bounded `{0, 3}`-valued arrival distribution with `P(0) = 2 / 3` and `P(3) = 1 / 3`, giving
mean arrival rate `1`. -/
noncomputable def cePowerRatchetArr : Fin 1 → PMF ℕ :=
  fun _ ↦ PMF.ofFinset
    (fun n : ℕ ↦ if n = 0 then (2 / 3 : ℝ≥0∞) else if n = 3 then 1 / 3 else 0)
    {0, 3}
    (by
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 3)]
      have h23 : (2 / 3 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
      have h13 : (1 / 3 : ℝ≥0∞) ≠ ∞ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
      have hsum : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h23, h13⟩)
            ENNReal.one_ne_top,
          ENNReal.toReal_add h23 h13]
        norm_num
      simpa using hsum)
    (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      have h0 : n ≠ 0 := fun h ↦ hn (Or.inl h)
      have h3 : n ≠ 3 := fun h ↦ hn (Or.inr h)
      simp [h0, h3])

lemma cePowerRatchetArr_apply (i : Fin 1) (n : ℕ) :
    cePowerRatchetArr i n =
      if n = 0 then (2 / 3 : ℝ≥0∞) else if n = 3 then 1 / 3 else 0 := by
  rw [cePowerRatchetArr, PMF.ofFinset_apply]

lemma isBoundedArrivalPMF_cePowerRatchetArr :
    cePowerRatchetNet.IsBoundedArrivalPMF cePowerRatchetArr := by
  rw [DiscreteD2DNetwork.isBoundedArrivalPMF_iff]
  intro i a ha
  have hmax : cePowerRatchetNet.aMaxNat = 3 := rfl
  rw [hmax] at ha
  rw [cePowerRatchetArr_apply]
  have h0 : a ≠ 0 := by omega
  have h3 : a ≠ 3 := by omega
  simp [h0, h3]

lemma arrivalMean_cePowerRatchetArr (i : Fin 1) :
    cePowerRatchetNet.arrivalMean cePowerRatchetArr i = 1 := by
  rw [DiscreteD2DNetwork.arrivalMean_apply]
  have hmax : cePowerRatchetNet.aMaxNat = 3 := rfl
  rw [hmax, show Finset.Iic (3 : ℕ) = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    cePowerRatchetArr_apply, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
  norm_num

/-- Arrival mean `![1]` belongs to `lambdaEps _ (1 / 2)` (via zero-power schedule `k = 1`) yet
lies outside `lambdaEpsInterior _ (1 / 2)` because `avgPowerLimit = 0` precludes positive
average-power slack `δ > 0`. -/
theorem cePowerRatchet_mem_lambdaEps_notMem_lambdaEpsInterior :
    cePowerRatchetNet.arrivalMean cePowerRatchetArr ∈
        cePowerRatchetNet.toD2DNetwork.lambdaEps
          (fun s ↦ (PMF.pure (0 : Fin 1) s).toReal) (1 / 2) ∧
      cePowerRatchetNet.arrivalMean cePowerRatchetArr ∉
        cePowerRatchetNet.toD2DNetwork.lambdaEpsInterior
          (fun s ↦ (PMF.pure (0 : Fin 1) s).toReal) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [D2DNetwork.mem_lambdaEps_iff, D2DNetwork.mem_lambdaIID_iff]
    let rp : StationaryRandomizedPolicy 1 1 3 :=
      { w := fun _ k ↦ if k = 1 then 1 else 0
        q := fun _ _ _ ↦ 3 / 4
        w_nonneg := fun _ k ↦ by split_ifs <;> norm_num
        sum_w_le_one := fun _ ↦ by simp
        q_nonneg := fun _ _ _ ↦ by norm_num
        q_le_one := fun _ _ _ ↦ by norm_num }
    refine ⟨fun i ↦ by rw [arrivalMean_cePowerRatchetArr i]; norm_num,
      fun i ↦ by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
          arrivalMean_cePowerRatchetArr i]
        norm_num, rp,
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
        arrivalMean_cePowerRatchetArr, D2DNetwork.stationaryOwnService_apply]
      simp [cePowerRatchetNet, rp, Fin.sum_univ_three]
      norm_num
    · fin_cases i
      simp [cePowerRatchetNet, rp, D2DNetwork.stationaryRelayArrival_apply,
        D2DNetwork.stationaryRelayService_apply, Fin.sum_univ_three]
      norm_num
    · fin_cases i
      simp [cePowerRatchetNet, rp, D2DNetwork.stationaryPower_apply,
        D2DNetwork.totalPower_apply]
  · rw [D2DNetwork.mem_lambdaEpsInterior_iff]
    rintro ⟨-, -, δ, rp, hδ, -, -, hpow⟩
    have hp0 := hpow 0
    have hnn : 0 ≤ cePowerRatchetNet.toD2DNetwork.stationaryPower
        (fun s ↦ (PMF.pure (0 : Fin 1) s).toReal) rp 0 := by
      rw [D2DNetwork.stationaryPower_apply]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (rp.w_nonneg s k))
          (cePowerRatchetNet.toD2DNetwork.totalPower_nonneg k 0)
    have hlim : cePowerRatchetNet.toD2DNetwork.avgPowerLimit 0 = 0 := by
      simp [cePowerRatchetNet]
    linarith

private lemma cePowerRatchet_stepSplit_virt_ge (d : DiscreteQueueBacklog 1)
    (s : Fin 1) (k : Fin 3) (ownSel : Fin 1 → Bool) (a : Fin 1 → ℕ) :
    d.2.2 0 ≤ (cePowerRatchetNet.stepSplit d s k ownSel a).2.2 0 := by
  simp only [DiscreteD2DNetwork.stepSplit_virt, cePowerRatchetNet]
  omega

private lemma cePowerRatchet_staleBlockTrajectory_virt_ge (d0 : DiscreteQueueBacklog 1)
    (s : ℕ → Fin 1) (a : ℕ → Fin 1 → ℕ) (t : ℕ) :
    d0.2.2 0 ≤ (cePowerRatchetNet.staleBlockTrajectory d0 s a t).2.2 0 := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [DiscreteD2DNetwork.staleBlockTrajectory_succ, DiscreteD2DNetwork.staleBlockStep_apply]
    exact ih.trans (cePowerRatchet_stepSplit_virt_ge _ _ _ _ _)

private lemma cePowerRatchet_rwBlockNextBacklog_virt_ge (d0 : DiscreteQueueBacklog 1)
    (s0 : Fin 1) {T : ℕ} (σ : Fin (T + 1) → Fin 1) (a : Fin T → Fin 1 → ℕ) :
    d0.2.2 0 ≤ (cePowerRatchetNet.rwBlockNextBacklog d0 s0 σ a).2.2 0 := by
  rw [DiscreteD2DNetwork.rwBlockNextBacklog_def]
  exact cePowerRatchet_staleBlockTrajectory_virt_ge _ _ _ _

private lemma cePowerRatchet_isClosedSet_gt (T u : ℕ) :
    (cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
      isBoundedArrivalPMF_cePowerRatchetArr).IsClosedSet
      {x : DiscreteQueueBacklog 1 × Fin 1 | u < x.1.2.2 0} := by
  rw [Kernel.isClosedSet_def]
  intro x hx
  have hnull : ∀ y : DiscreteQueueBacklog 1 × Fin 1,
      y ∈ ({x : DiscreteQueueBacklog 1 × Fin 1 | u < x.1.2.2 0}ᶜ) →
        cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
          isBoundedArrivalPMF_cePowerRatchetArr x {y} = 0 := by
    intro y hy
    have hyu : y.1.2.2 0 ≤ u := not_lt.mp hy
    have hlt : y.1.2.2 0 < x.1.2.2 0 := lt_of_le_of_lt hyu hx
    rw [DiscreteD2DNetwork.onlineRWTStepKernel_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      DiscreteD2DNetwork.onlineRWTStepPMF_def, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun σa ↦ ?_
    have hne : y ≠ (cePowerRatchetNet.rwBlockNextBacklog x.1 x.2 σa.1 σa.2, σa.1 (Fin.last T)) := by
      intro heq
      have hv : y.1.2.2 0 = (cePowerRatchetNet.rwBlockNextBacklog x.1 x.2 σa.1 σa.2).2.2 0 :=
        congrArg (fun p : DiscreteQueueBacklog 1 × Fin 1 ↦ p.1.2.2 0) heq
      have hge := cePowerRatchet_rwBlockNextBacklog_virt_ge x.1 x.2 σa.1 σa.2
      omega
    simp [hne]
  rw [← Set.biUnion_of_singleton ({x : DiscreteQueueBacklog 1 × Fin 1 | u < x.1.2.2 0}ᶜ),
    measure_biUnion_null_iff (Set.to_countable _)]
  exact hnull

private noncomputable def ceRatchetAll3Next (T : ℕ) (d0 : DiscreteQueueBacklog 1) :
    DiscreteQueueBacklog 1 :=
  cePowerRatchetNet.rwBlockNextBacklog (T := T) d0 0 (fun _ ↦ 0) (fun _ _ ↦ 3)

private lemma ceRatchet_optScheduleIdx_eq_two_of_lt {d0 : DiscreteQueueBacklog 1}
    (hlt : d0.2.2 0 < max (d0.1 0) (d0.2.1 0)) :
    cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 = 2 := by
  have hle := cePowerRatchetNet.toD2DNetwork.backpressureWeight_le_optScheduleIdx
    d0.toQueueBacklog 0 2
  have hltR : (d0.2.2 0 : ℝ) < max (d0.1 0 : ℝ) (d0.2.1 0 : ℝ) := by
    exact_mod_cast (by simpa [Nat.cast_max] using hlt :
      (d0.2.2 0 : ℝ) < max (d0.1 0 : ℝ) (d0.2.1 0 : ℝ))
  have h0max : (0 : ℝ) ≤ max (d0.1 0 : ℝ) (d0.2.1 0 : ℝ) :=
    le_max_of_le_left (Nat.cast_nonneg _)
  generalize hk : cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 = k at hle
  fin_cases k
  · simp [D2DNetwork.backpressureWeight_apply, D2DNetwork.totalPower_apply,
      cePowerRatchetNet] at hle
    linarith
  · simp [D2DNetwork.backpressureWeight_apply, D2DNetwork.totalPower_apply,
      cePowerRatchetNet] at hle
    linarith
  · rfl

private lemma ceRatchet_all3Step_progress (d0 d : DiscreteQueueBacklog 1) :
    d.1 0 + d.2.1 0 ≤
      (cePowerRatchetNet.staleBlockStep d0 d 0 (fun _ ↦ 3)).1 0 +
        (cePowerRatchetNet.staleBlockStep d0 d 0 (fun _ ↦ 3)).2.1 0 ∧
    (cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 = 2 →
      (cePowerRatchetNet.staleBlockStep d0 d 0 (fun _ ↦ 3)).2.2 0 = d.2.2 0 + 1) ∧
    (cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 ≠ 2 →
      d.1 0 + d.2.1 0 + 1 ≤
        (cePowerRatchetNet.staleBlockStep d0 d 0 (fun _ ↦ 3)).1 0 +
          (cePowerRatchetNet.staleBlockStep d0 d 0 (fun _ ↦ 3)).2.1 0 ∧
      (cePowerRatchetNet.staleBlockStep d0 d 0 (fun _ ↦ 3)).2.2 0 = d.2.2 0) := by
  rw [DiscreteD2DNetwork.staleBlockStep_apply]
  generalize hk : cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 = k
  fin_cases k <;> dsimp only <;> simp [cePowerRatchetNet] <;> split_ifs <;> omega

private lemma ceRatchetAll3Next_progress {T : ℕ} (hT : 0 < T) (d0 : DiscreteQueueBacklog 1) :
    d0.1 0 + d0.2.1 0 ≤ (ceRatchetAll3Next T d0).1 0 + (ceRatchetAll3Next T d0).2.1 0 ∧
    d0.2.2 0 ≤ (ceRatchetAll3Next T d0).2.2 0 ∧
    (d0.2.2 0 + 1 ≤ (ceRatchetAll3Next T d0).2.2 0 ∨
      (d0.1 0 + d0.2.1 0 + 1 ≤
          (ceRatchetAll3Next T d0).1 0 + (ceRatchetAll3Next T d0).2.1 0 ∧
        d0.1 0 + d0.2.1 0 ≤ 2 * d0.2.2 0)) := by
  let sSeq : ℕ → Fin 1 := fun _ ↦ 0
  let aSeq : ℕ → Fin 1 → ℕ := fun τ ↦ if τ < T then fun _ ↦ 3 else fun _ ↦ 0
  have heq : ceRatchetAll3Next T d0 = cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq T := by
    rw [ceRatchetAll3Next, DiscreteD2DNetwork.rwBlockNextBacklog_def]
    have hs : (fun τ ↦ if hτ : τ < T then (0 : Fin 1) else 0) = sSeq := by
      funext τ; split_ifs <;> rfl
    have ha : (fun τ ↦ if hτ : τ < T then (fun _ : Fin 1 ↦ 3) else fun _ ↦ 0) = aSeq := by
      funext τ; dsimp only [aSeq]; split_ifs <;> rfl
    rw [hs, ha]
  have htraj : ∀ t ≤ T,
      d0.1 0 + d0.2.1 0 ≤
        (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq t).1 0 +
          (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq t).2.1 0 ∧
      d0.2.2 0 ≤ (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq t).2.2 0 ∧
      (cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 = 2 →
        (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq t).2.2 0 = d0.2.2 0 + t) ∧
      (cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 ≠ 2 →
        d0.1 0 + d0.2.1 0 + t ≤
          (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq t).1 0 +
            (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq t).2.1 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ m ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (Nat.le_of_succ_le ht)
      rw [DiscreteD2DNetwork.staleBlockTrajectory_succ]
      have hmT : m < T := ht
      have ha_m : aSeq m = fun _ ↦ 3 := by simp [aSeq, hmT]
      have hs_m : sSeq m = 0 := rfl
      rw [hs_m, ha_m]
      obtain ⟨hstep1, hstep2, hstep3⟩ := ceRatchet_all3Step_progress d0
        (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq m)
      have hv_step := cePowerRatchet_stepSplit_virt_ge
        (cePowerRatchetNet.staleBlockTrajectory d0 sSeq aSeq m) 0
        (cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0)
        (optOwnBSIndicator d0.toQueueBacklog) (fun _ ↦ 3)
      rw [← DiscreteD2DNetwork.staleBlockStep_apply] at hv_step
      refine ⟨ih1.trans hstep1, ih2.trans hv_step, fun hk2 ↦ ?_, fun hkne ↦ ?_⟩
      · rw [(hstep2 hk2), (ih3 hk2)]
        omega
      · have h3 := (hstep3 hkne).1
        have h4 := ih4 hkne
        omega
  obtain ⟨h1, h2, h3, h4⟩ := htraj T le_rfl
  rw [heq]
  refine ⟨h1, h2, ?_⟩
  by_cases hk2 : cePowerRatchetNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0 = 2
  · left
    rw [h3 hk2]
    omega
  · right
    have hnot : ¬ d0.2.2 0 < max (d0.1 0) (d0.2.1 0) :=
      fun hlt ↦ hk2 (ceRatchet_optScheduleIdx_eq_two_of_lt hlt)
    have hmax : max (d0.1 0) (d0.2.1 0) ≤ d0.2.2 0 := not_lt.mp hnot
    refine ⟨?_, ?_⟩
    · have h4' := h4 hk2
      omega
    · have h1le := le_trans (le_max_left _ _) hmax
      have h2le := le_trans (le_max_right _ _) hmax
      omega

private def ceRatchetSlack (u : ℕ) (d : DiscreteQueueBacklog 1) : ℕ :=
  (2 * u + 1 - min (2 * u + 1) (d.1 0 + d.2.1 0)) + (u + 1 - min (u + 1) (d.2.2 0))

private lemma ceRatchetSlack_step {T : ℕ} (hT : 0 < T) (u : ℕ)
    {d : DiscreteQueueBacklog 1} (hdu : d.2.2 0 ≤ u) :
    ceRatchetSlack u (ceRatchetAll3Next T d) + 1 ≤ ceRatchetSlack u d := by
  rcases ceRatchetAll3Next_progress hT d with ⟨hxy, hv, hdisj⟩
  unfold ceRatchetSlack
  rcases hdisj with hv1 | ⟨hxy1, hbd⟩ <;> omega

private lemma ceRatchetAll3Next_iter_slack_le {T : ℕ} (hT : 0 < T) (u n : ℕ)
    (d : DiscreteQueueBacklog 1) :
    u < ((ceRatchetAll3Next T)^[n] d).2.2 0 ∨
      ceRatchetSlack u ((ceRatchetAll3Next T)^[n] d) + n ≤ ceRatchetSlack u d := by
  induction n with
  | zero => right; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with hgt | hs
    · left
      exact lt_of_lt_of_le hgt (ceRatchetAll3Next_progress hT _).2.1
    · by_cases hdm : u < ((ceRatchetAll3Next T)^[m] d).2.2 0
      · left
        exact lt_of_lt_of_le hdm (ceRatchetAll3Next_progress hT _).2.1
      · right
        have hstep := ceRatchetSlack_step hT u (not_lt.mp hdm)
        omega

private lemma ceRatchetAll3Next_iter_gt {T : ℕ} (hT : 0 < T) (u : ℕ)
    (d : DiscreteQueueBacklog 1) :
    u < ((ceRatchetAll3Next T)^[3 * u + 2] d).2.2 0 := by
  rcases ceRatchetAll3Next_iter_slack_le hT u (3 * u + 2) d with hgt | hs
  · exact hgt
  · have hbd : ceRatchetSlack u d ≤ 3 * u + 2 := by
      unfold ceRatchetSlack; omega
    have h0 : ceRatchetSlack u ((ceRatchetAll3Next T)^[3 * u + 2] d) = 0 := by omega
    unfold ceRatchetSlack at h0
    omega

private lemma cePowerRatchet_kernel_all3_ge (T : ℕ) (d : DiscreteQueueBacklog 1) :
    (1 / 3 : ℝ≥0∞) ^ T ≤
      cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
        isBoundedArrivalPMF_cePowerRatchetArr (d, 0) {(ceRatchetAll3Next T d, 0)} := by
  rw [DiscreteD2DNetwork.onlineRWTStepKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    DiscreteD2DNetwork.onlineRWTStepPMF_def, PMF.map_apply]
  let σ0 : Fin (T + 1) → Fin 1 := fun _ ↦ 0
  let a3 : Fin T → Fin 1 → ℕ := fun _ _ ↦ 3
  dsimp only
  refine le_trans ?_ (Summable.le_tsum CompleteLattice.summable (σ0, a3) fun _ _ ↦ zero_le)
  have heq : (ceRatchetAll3Next T d, (0 : Fin 1)) =
      (cePowerRatchetNet.rwBlockNextBacklog d 0 σ0 a3, σ0 (Fin.last T)) := by
    dsimp only [ceRatchetAll3Next, σ0, a3]
  dsimp only
  split_ifs
  rw [DiscreteD2DNetwork.rwBlockOutcomePMF_apply]
  have htop : rwBlockTopologyPMF Kernel.id T (0 : Fin 1) σ0 = 1 := by
    rw [rwBlockTopologyPMF_apply]
    have hid : (Kernel.id : Kernel (Fin 1) (Fin 1)) 0 {0} = 1 := by
      rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp
    simp [σ0, hid]
  have harr : cePowerRatchetNet.blockArrivalPMF T cePowerRatchetArr
      isBoundedArrivalPMF_cePowerRatchetArr a3 = (1 / 3 : ℝ≥0∞) ^ T := by
    rw [DiscreteD2DNetwork.blockArrivalPMF_apply]
    have ha_mem : a3 ∈ cePowerRatchetNet.blockArrivalSupport T := by
      rw [DiscreteD2DNetwork.mem_blockArrivalSupport_iff]
      intro t
      rw [DiscreteD2DNetwork.mem_jointArrivalBox_iff]
      intro i
      have hmax : cePowerRatchetNet.aMaxNat = 3 := rfl
      simp [a3, hmax]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_mem h)]
    have hslot : ∀ t : Fin T,
        cePowerRatchetNet.jointArrivalPMF cePowerRatchetArr
          isBoundedArrivalPMF_cePowerRatchetArr (a3 t) = 1 / 3 := fun t ↦ by
      rw [DiscreteD2DNetwork.jointArrivalPMF_apply]
      have hbox : a3 t ∈ cePowerRatchetNet.jointArrivalBox := by
        rw [DiscreteD2DNetwork.mem_jointArrivalBox_iff]
        intro i
        have hmax : cePowerRatchetNet.aMaxNat = 3 := rfl
        simp [a3, hmax]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbox h), Fin.prod_univ_one]
      simp [a3, cePowerRatchetArr_apply]
    simp [hslot]
  rw [htop, harr, one_mul]

private lemma cePowerRatchet_kernel_pow_all3_ge (T m : ℕ) (d : DiscreteQueueBacklog 1) :
    ((1 / 3 : ℝ≥0∞) ^ T) ^ m ≤
      ((cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
        isBoundedArrivalPMF_cePowerRatchetArr) ^ m) (d, 0)
        {((ceRatchetAll3Next T)^[m] d, 0)} := by
  induction m with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ r ih =>
    rw [pow_succ, Function.iterate_succ_apply']
    have hmul := Kernel.pow_apply_singleton_mul_le_pow_add_apply
      (cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
        isBoundedArrivalPMF_cePowerRatchetArr)
      r 1 (d, 0) ((ceRatchetAll3Next T)^[r] d, 0)
      (s := {((ceRatchetAll3Next T) ((ceRatchetAll3Next T)^[r] d), 0)})
    rw [pow_one] at hmul
    have h1 := cePowerRatchet_kernel_all3_ge T ((ceRatchetAll3Next T)^[r] d)
    exact (mul_le_mul' ih h1).trans hmul

/-- On `cePowerRatchetNet`, even though `![1] ∈ lambdaEps _ (1 / 2)`, the $T$-step online
random-walk policy `\Delta_{RW}^T` fails `IsQueueChainStable` for every `0 < T` because
virtual power queues ratchet upward without bound and admit no invariant probability measure. -/
theorem cePowerRatchet_not_isQueueChainStable_onlineRWTStep {T : ℕ} (hT : 0 < T) :
    ¬ IsQueueChainStable
      (cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
        isBoundedArrivalPMF_cePowerRatchetArr)
      Prod.fst := by
  let κ := cePowerRatchetNet.onlineRWTStepKernel Kernel.id T cePowerRatchetArr
    isBoundedArrivalPMF_cePowerRatchetArr
  intro hstab
  rw [isQueueChainStable_iff] at hstab
  rcases hstab.2.1 with ⟨ν, hν_prob, hν_inv⟩
  have hB_null : ∀ u : ℕ, ν {y : DiscreteQueueBacklog 1 × Fin 1 | y.1.2.2 0 ≤ u} = 0 := by
    intro u
    let m : ℕ := 3 * u + 2
    let Bc : Set (DiscreteQueueBacklog 1 × Fin 1) := {y | u < y.1.2.2 0}
    let c : ℝ≥0∞ := ((1 / 3 : ℝ≥0∞) ^ T) ^ m
    have hc_pos : 0 < c :=
      ENNReal.pow_pos (ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by norm_num)) T) m
    have hc_ne_top : c ≠ ∞ := by
      have h13 : (1 / 3 : ℝ≥0∞) < ∞ := ENNReal.div_lt_top (by norm_num) (by norm_num)
      exact (ENNReal.pow_lt_top (ENNReal.pow_lt_top h13)).ne
    have hBc_compl : Bcᶜ = {y : DiscreteQueueBacklog 1 × Fin 1 | y.1.2.2 0 ≤ u} := by
      ext y
      simp [Bc, not_lt]
    have hBc_meas : MeasurableSet Bc := MeasurableSet.of_discrete
    have hinv_eq : ((κ ^ m) ∘ₘ ν) Bc = ν Bc := by
      rw [hν_inv.pow_comp m]
    have hcomp_eq : ((κ ^ m) ∘ₘ ν) Bc =
        (∫⁻ x in Bc, (κ ^ m) x Bc ∂ν) + ∫⁻ x in Bcᶜ, (κ ^ m) x Bc ∂ν := by
      rw [Measure.bind_apply hBc_meas (κ ^ m).aemeasurable, lintegral_add_compl _ hBc_meas]
    have hpiece1 : ∫⁻ x in Bc, (κ ^ m) x Bc ∂ν = ν Bc := by
      have hconst : ∀ x ∈ Bc, (κ ^ m) x Bc = 1 := fun x hx ↦ by
        have h0 : (κ ^ m) x Bcᶜ = 0 :=
          Kernel.pow_apply_compl_eq_zero κ hBc_meas (cePowerRatchet_isClosedSet_gt T u) m hx
        have hsum := measure_add_measure_compl hBc_meas (μ := (κ ^ m) x)
        rw [h0, add_zero, measure_univ] at hsum
        exact hsum
      calc ∫⁻ x in Bc, (κ ^ m) x Bc ∂ν
          = ∫⁻ _x in Bc, (1 : ℝ≥0∞) ∂ν := setLIntegral_congr_fun hBc_meas hconst
        _ = ν Bc := by simp
    have hpiece2 : c * ν Bcᶜ ≤ ∫⁻ x in Bcᶜ, (κ ^ m) x Bc ∂ν := by
      have hpt : ∀ x : DiscreteQueueBacklog 1 × Fin 1, c ≤ (κ ^ m) x Bc := fun x ↦ by
        have hx2 : x.2 = 0 := Subsingleton.elim _ _
        have hmem : ((ceRatchetAll3Next T)^[m] x.1, (0 : Fin 1)) ∈ Bc :=
          ceRatchetAll3Next_iter_gt hT u x.1
        have hsub : {((ceRatchetAll3Next T)^[m] x.1, (0 : Fin 1))} ⊆ Bc :=
          Set.singleton_subset_iff.mpr hmem
        calc c = ((1 / 3 : ℝ≥0∞) ^ T) ^ m := rfl
          _ ≤ (κ ^ m) (x.1, 0) {((ceRatchetAll3Next T)^[m] x.1, 0)} :=
              cePowerRatchet_kernel_pow_all3_ge T m x.1
          _ = (κ ^ m) x {((ceRatchetAll3Next T)^[m] x.1, 0)} := by rw [← hx2]
          _ ≤ (κ ^ m) x Bc := measure_mono hsub
      calc c * ν Bcᶜ = ∫⁻ _x in Bcᶜ, c ∂ν := by simp
        _ ≤ ∫⁻ x in Bcᶜ, (κ ^ m) x Bc ∂ν := lintegral_mono hpt
    have hle_enn : ν Bc + c * ν Bcᶜ ≤ ν Bc := by
      calc ν Bc + c * ν Bcᶜ ≤ (∫⁻ x in Bc, (κ ^ m) x Bc ∂ν) +
            ∫⁻ x in Bcᶜ, (κ ^ m) x Bc ∂ν := add_le_add hpiece1.ge hpiece2
        _ = ν Bc := hcomp_eq.symm.trans hinv_eq
    have hle_real := ENNReal.toReal_mono (measure_ne_top ν Bc) hle_enn
    rw [ENNReal.toReal_add (measure_ne_top ν Bc)
        (ENNReal.mul_ne_top hc_ne_top (measure_ne_top ν Bcᶜ)),
      ENNReal.toReal_mul] at hle_real
    have hcR_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
    have hBc_c_zero : (ν Bcᶜ).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := ν Bcᶜ)]
    rw [← hBc_compl]
    exact (ENNReal.toReal_eq_zero_iff (ν Bcᶜ)).mp hBc_c_zero |>.resolve_right (measure_ne_top ν Bcᶜ)
  have huniv : (Set.univ : Set (DiscreteQueueBacklog 1 × Fin 1)) =
      ⋃ u : ℕ, {y : DiscreteQueueBacklog 1 × Fin 1 | y.1.2.2 0 ≤ u} := by
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨y.1.2.2 0, le_rfl⟩
  have h1 : ν Set.univ = 1 := measure_univ
  rw [huniv, measure_iUnion_null hB_null] at h1
  exact zero_ne_one h1

end Papers.arxiv_1808_03881
