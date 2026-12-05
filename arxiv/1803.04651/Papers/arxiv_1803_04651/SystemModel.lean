module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Ming
   Chen, "Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding
   Power", arXiv:1803.04651 (v1), https://arxiv.org/abs/1803.04651, DOI:
   https://doi.org/10.1109/LSP.2018.2817181. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import PaperLib.Optimization.SparseSphere.Basic

/-!
# Downlink NOMA System Model, Decoding Power, and Joint Power-Clustering Formulation

This module formalizes Section II of Zhaohui Yang, Cunhua Pan, Wei Xu, and Ming Chen,
*Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding Power*
(`arXiv:1803.04651v1`), covering the multi-carrier downlink non-orthogonal multiple access (NOMA)
baseband signal model, successive interference cancellation (SIC) achievable rates, linear user
decoding power consumption, and the joint power control and user clustering problem.

## Main declarations

- **Baseband signal and SIC achievable rates**:
  `Papers.arxiv_1803_04651.txSignal`, `Papers.arxiv_1803_04651.rxObservation`,
  `Papers.arxiv_1803_04651.sicRate`, `Papers.arxiv_1803_04651.userRate`, together with
  `sicRate_last_eq`, `sicRate_nonneg`, and `sicRate_eq_zero_iff`.
- **Transmit and decoding power consumption**:
  `Papers.arxiv_1803_04651.txPower`, `Papers.arxiv_1803_04651.scalarL0`,
  `Papers.arxiv_1803_04651.subcarrierL0`, `Papers.arxiv_1803_04651.userDecodedRate`,
  `Papers.arxiv_1803_04651.userDecodingPower`, and `Papers.arxiv_1803_04651.totalPower`.
- **Power-domain optimization problem**:
  `Papers.arxiv_1803_04651.IsPowerFeasible` and `Papers.arxiv_1803_04651.IsPowerOptimal`.

## Source correspondence

Corresponds to `noma_multiple_carriers_20180311_black.tex`
(`arXiv:1803.04651v1`, Section II):
- Section II-A (Eqs. (1)–(5), lines 99–161): downlink NOMA superposition signal,
  received signal, SIC achievable rates, and multi-subcarrier user rate.
- Section II-B (Eqs. (6)–(9), lines 163–194): base station transmit
  power, user decoded rate, user decoding power, and total system power consumption.
- Section II-C (Problem (10), lines 196–221): joint power control and user clustering
  minimization problem with per-user rate constraints and per-subcarrier $\ell_0$ cluster limits.
-/

public section

namespace Papers.arxiv_1803_04651

/-! ### 1. Baseband Signal Model and SIC Achievable Rates -/

section BasebandRates

/-- Baseband superposed signal transmitted by the base station on subcarrier `n`, where users are
indexed in nondecreasing order of squared channel gain `0 ≤ m < M` on subcarrier `n` (Eq. (1)). -/
noncomputable def txSignal {M N : ℕ} (p : Fin M → Fin N → ℝ) (x : Fin M → Fin N → ℂ)
    (n : Fin N) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (p m n) : ℝ) : ℂ) * x m n

/-- Definitional formula for `txSignal`. -/
theorem txSignal_def {M N : ℕ} (p : Fin M → Fin N → ℝ) (x : Fin M → Fin N → ℂ) (n : Fin N) :
    txSignal p x n = ∑ m : Fin M, ((Real.sqrt (p m n) : ℝ) : ℂ) * x m n := by
  rw [txSignal]

/-- Received baseband observation `y_{mn}` at the `m`-th sorted user on subcarrier `n` with
complex channel gain `h m n` and additive noise `z m n` (Eq. (2)). -/
noncomputable def rxObservation {M N : ℕ} (h : Fin M → Fin N → ℂ) (p : Fin M → Fin N → ℝ)
    (x z : Fin M → Fin N → ℂ) (m : Fin M) (n : Fin N) : ℂ :=
  h m n * txSignal p x n + z m n

/-- Definitional expansion of `rxObservation` matching Eq. (2). -/
theorem rxObservation_def {M N : ℕ} (h : Fin M → Fin N → ℂ) (p : Fin M → Fin N → ℝ)
    (x z : Fin M → Fin N → ℂ) (m : Fin M) (n : Fin N) :
    rxObservation h p x z m n =
      h m n * (∑ l : Fin M, ((Real.sqrt (p l n) : ℝ) : ℂ) * x l n) + z m n := by
  rw [rxObservation, txSignal]

/-- Channel power gain `H_{mn} = ‖h_{mn}‖²` for complex channel coefficient `h_{mn}`. -/
def channelPowerGain {M N : ℕ} (h : Fin M → Fin N → ℂ) (m : Fin M) (n : Fin N) : ℝ :=
  Complex.normSq (h m n)

/-- Definitional formula for `channelPowerGain`. -/
theorem channelPowerGain_def {M N : ℕ} (h : Fin M → Fin N → ℂ) (m : Fin M) (n : Fin N) :
    channelPowerGain h m n = Complex.normSq (h m n) := by
  rw [channelPowerGain]

/-- Nonnegativity of `channelPowerGain`. -/
theorem channelPowerGain_nonneg {M N : ℕ} (h : Fin M → Fin N → ℂ) (m : Fin M) (n : Fin N) :
    0 ≤ channelPowerGain h m n :=
  Complex.normSq_nonneg (h m n)

/-- Achievable SIC rate `r_{mn}` (in bits/s) of the `m`-th sorted user on subcarrier `n` with
bandwidth `B`, noise variance `σSq`, sorted channel power gains `H`, and power allocation `p`
(Eqs. (3)–(4)). -/
noncomputable def sicRate {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  B * Real.logb 2 (1 + (H m n * p m n) / (H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq))

/-- Definitional formula for `sicRate`. -/
theorem sicRate_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ) (p : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    sicRate B σSq H p m n =
      B * Real.logb 2 (1 + (H m n * p m n) / (H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq)) := by
  rw [sicRate]

/-- Zero allocated power yields zero SIC rate. -/
@[simp]
theorem sicRate_zero_of_power_eq_zero {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) (hp : p m n = 0) :
    sicRate B σSq H p m n = 0 := by
  simp [sicRate_def, hp]

/-- Specialization of `sicRate` to the strongest user `m = ⟨M - 1, _⟩` on subcarrier `n`,
recovering the interference-free rate formula of Eq. (4). -/
theorem sicRate_last_eq {M N : ℕ} (hM : 0 < M) (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (p : Fin M → Fin N → ℝ) (n : Fin N) :
    sicRate B σSq H p ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ n =
      B * Real.logb 2 (1 + (H ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ n *
        p ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ n) / σSq) := by
  have hIoi : Finset.Ioi (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) = ∅ := by
    ext l
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
    omega
  simp [sicRate_def, hIoi]

/-- Nonnegativity of `sicRate` for nonnegative bandwidth, channel gains, powers, and positive
noise variance. -/
theorem sicRate_nonneg {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 ≤ B) (hσ : 0 < σSq) (hH : ∀ m n, 0 ≤ H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    0 ≤ sicRate B σSq H p m n := by
  rw [sicRate_def]
  refine mul_nonneg hB (Real.logb_nonneg one_lt_two ?_)
  have hnum : 0 ≤ H m n * p m n := mul_nonneg (hH m n) (hp m n)
  have hsum : 0 ≤ ∑ l ∈ Finset.Ioi m, p l n := Finset.sum_nonneg fun l _ ↦ hp l n
  have hden : 0 < H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq := by
    nlinarith [hH m n]
  linarith [div_nonneg hnum hden.le]

/-- Characterization of zero SIC rate: for `0 < B`, `0 < σSq`, `0 < H m n`, and `0 ≤ p`,
`sicRate B σSq H p m n = 0` holds if and only if `p m n = 0`. -/
theorem sicRate_eq_zero_iff {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    sicRate B σSq H p m n = 0 ↔ p m n = 0 := by
  constructor
  · intro hr
    rw [sicRate_def, mul_eq_zero] at hr
    rcases hr with hB0 | hlog
    · exact absurd hB0 hB.ne'
    · have hsum : 0 ≤ ∑ l ∈ Finset.Ioi m, p l n := Finset.sum_nonneg fun l _ ↦ hp l n
      have hden : 0 < H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq := by
        nlinarith [hH m n]
      have hnum : 0 ≤ H m n * p m n := mul_nonneg (hH m n).le (hp m n)
      have hdiv_nonneg : 0 ≤ (H m n * p m n) / (H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq) :=
        div_nonneg hnum hden.le
      rw [Real.logb_eq_zero] at hlog
      rcases hlog with h2 | h2 | h2 | h0 | h1 | hm1
      · norm_num at h2
      · norm_num at h2
      · norm_num at h2
      · linarith
      · have hdiv0 : (H m n * p m n) / (H m n * (∑ l ∈ Finset.Ioi m, p l n) + σSq) = 0 := by
          linarith
        rw [div_eq_zero_iff] at hdiv0
        rcases hdiv0 with hmul0 | hden0
        · exact (mul_eq_zero.mp hmul0).resolve_left (hH m n).ne'
        · exact absurd hden0 hden.ne'
      · linarith
  · intro hp0
    exact sicRate_zero_of_power_eq_zero B σSq H p m n hp0

/-- Strict positivity equivalence for `sicRate` under positive bandwidth, noise, and channel
gains. -/
theorem sicRate_pos_iff {M N : ℕ} {B σSq : ℝ} {H p : Fin M → Fin N → ℝ}
    (hB : 0 < B) (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hp : ∀ m n, 0 ≤ p m n)
    (m : Fin M) (n : Fin N) :
    0 < sicRate B σSq H p m n ↔ 0 < p m n := by
  have hnonneg := sicRate_nonneg hB.le hσ (fun i j ↦ (hH i j).le) hp m n
  constructor
  · intro hpos
    exact lt_of_le_of_ne (hp m n) fun hp0 ↦
      hpos.ne' ((sicRate_eq_zero_iff hB hσ hH hp m n).2 hp0.symm)
  · intro hppos
    exact lt_of_le_of_ne hnonneg fun hr0 ↦
      hppos.ne' ((sicRate_eq_zero_iff hB hσ hH hp m n).1 hr0.symm)

/-- Total achievable rate `r_u = ∑_n r_{u_n, n}` of user `u` across all subcarriers, where
`rankOn n : Equiv.Perm (Fin M)` maps each user `u` to its sorted channel-gain rank `u_n` on
subcarrier `n` (Eq. (5)). -/
noncomputable def userRate {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (p : Fin M → Fin N → ℝ) (u : Fin M) : ℝ :=
  ∑ n : Fin N, sicRate B σSq H p (rankOn n u) n

/-- Definitional formula for `userRate`. -/
theorem userRate_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (p : Fin M → Fin N → ℝ) (u : Fin M) :
    userRate B σSq H rankOn p u = ∑ n : Fin N, sicRate B σSq H p (rankOn n u) n := by
  rw [userRate]

end BasebandRates

/-! ### 2. Transmit Power, Decoding Power, and Problem Formulation -/

section PowerConsumption

/-- Total base station transmit power `∑_n ∑_m p_{mn}` across all subcarriers and users (Eq. (6)).
-/
def txPower {M N : ℕ} (p : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ m : Fin M, p m n

/-- Definitional formula for `txPower`. -/
theorem txPower_def {M N : ℕ} (p : Fin M → Fin N → ℝ) :
    txPower p = ∑ n : Fin N, ∑ m : Fin M, p m n := by
  rw [txPower]

/-- Commuted-sum identity `txPower p = ∑_m ∑_n p_{mn}` matching Eq. (6). -/
theorem txPower_eq_sum_users {M N : ℕ} (p : Fin M → Fin N → ℝ) :
    txPower p = ∑ m : Fin M, ∑ n : Fin N, p m n := by
  rw [txPower_def, Finset.sum_comm]

/-- Scalar $\ell_0$-norm indicator `‖x‖₀ ∈ {0, 1}` on `ℝ`. -/
noncomputable def scalarL0 (x : ℝ) : ℝ := by
  classical exact if x = 0 then 0 else 1

/-- Definitional formula for `scalarL0`. -/
theorem scalarL0_def (x : ℝ) [Decidable (x = 0)] :
    scalarL0 x = if x = 0 then 0 else 1 := by
  classical simp [scalarL0]

@[simp]
theorem scalarL0_zero : scalarL0 0 = 0 := by
  classical simp [scalarL0]

@[simp]
theorem scalarL0_of_ne_zero {x : ℝ} (hx : x ≠ 0) : scalarL0 x = 1 := by
  classical simp [scalarL0, hx]

theorem scalarL0_nonneg (x : ℝ) : 0 ≤ scalarL0 x := by
  classical
  by_cases hx : x = 0 <;> simp [scalarL0, hx]

theorem scalarL0_le_one (x : ℝ) : scalarL0 x ≤ 1 := by
  classical
  by_cases hx : x = 0 <;> simp [scalarL0, hx]

/-- Subcarrier $\ell_0$-norm `‖p_n‖₀`, defined as the support cardinality of the subcarrier
vector `(p_{1n}, ..., p_{Mn})` via `EuclideanSpace.l0Norm`. -/
noncomputable def subcarrierL0 {M N : ℕ} (p : Fin M → Fin N → ℝ) (n : Fin N) : ℕ :=
  EuclideanSpace.l0Norm (WithLp.toLp 2 (fun m : Fin M ↦ p m n))

/-- Definitional formula for `subcarrierL0`. -/
theorem subcarrierL0_def {M N : ℕ} (p : Fin M → Fin N → ℝ) (n : Fin N) :
    subcarrierL0 p n = EuclideanSpace.l0Norm (WithLp.toLp 2 (fun m : Fin M ↦ p m n)) := by
  rw [subcarrierL0]

/-- Real-cast `subcarrierL0` equals the sum of scalar $\ell_0$-indicators across users on
subcarrier `n`. -/
theorem natCast_subcarrierL0_eq_sum_scalarL0 {M N : ℕ} (p : Fin M → Fin N → ℝ) (n : Fin N) :
    (subcarrierL0 p n : ℝ) = ∑ m : Fin M, scalarL0 (p m n) := by
  classical
  rw [subcarrierL0_def, EuclideanSpace.l0Norm_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : p m n = 0 <;> simp [scalarL0, hm]

/-- Total decoded rate `r̄_u` of user `u` across all subcarriers under SIC decoding order
(Eq. (8)). -/
noncomputable def userDecodedRate {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (p : Fin M → Fin N → ℝ) (u : Fin M) : ℝ :=
  ∑ n : Fin N, (∑ s ∈ Finset.Iic (rankOn n u), sicRate B σSq H p s n) *
    scalarL0 (p (rankOn n u) n)

/-- Definitional formula for `userDecodedRate`. -/
theorem userDecodedRate_def {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (p : Fin M → Fin N → ℝ) (u : Fin M) :
    userDecodedRate B σSq H rankOn p u =
      ∑ n : Fin N, (∑ s ∈ Finset.Iic (rankOn n u), sicRate B σSq H p s n) *
        scalarL0 (p (rankOn n u) n) := by
  rw [userDecodedRate]

/-- Decoding power consumption `P_u^{dec}(r̄_u) = λ_u r̄_u` of user `u` (Eqs. (7)–(8)). -/
noncomputable def userDecodingPower {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (p : Fin M → Fin N → ℝ)
    (u : Fin M) : ℝ :=
  lam u * userDecodedRate B σSq H rankOn p u

/-- Expanded triple-sum formula for `userDecodingPower` matching Eq. (8). -/
theorem userDecodingPower_eq_sum {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (p : Fin M → Fin N → ℝ)
    (u : Fin M) :
    userDecodingPower B σSq H rankOn lam p u =
      ∑ n : Fin N, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * sicRate B σSq H p s n * scalarL0 (p (rankOn n u) n) := by
  rw [userDecodingPower, userDecodedRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Total power consumption `P_{total}` combining BS transmission power and all users' decoding
power (Eq. (9)). -/
noncomputable def totalPower {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (p : Fin M → Fin N → ℝ) : ℝ :=
  txPower p + ∑ u : Fin M, userDecodingPower B σSq H rankOn lam p u

/-- Expanded formula for `totalPower` matching Eq. (9) and Eq. (10a). -/
theorem totalPower_eq_sum {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (p : Fin M → Fin N → ℝ) :
    totalPower B σSq H rankOn lam p =
      (∑ n : Fin N, ∑ m : Fin M, p m n) +
        ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
          lam u * sicRate B σSq H p s n * scalarL0 (p (rankOn n u) n) := by
  rw [totalPower, txPower_def, add_right_inj]
  simp_rw [userDecodingPower_eq_sum]
  rw [Finset.sum_comm]

/-- Feasibility predicate for the power-domain optimization Problem (10): nonnegativity
`p ≥ 0`, per-user rate satisfaction `∑_n r_{u_n, n} = R_u`, and per-subcarrier clustering bound
`‖p_n‖₀ ≤ L`. -/
def IsPowerFeasible {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (R : Fin M → ℝ) (L : ℕ)
    (p : Fin M → Fin N → ℝ) : Prop :=
  (∀ m n, 0 ≤ p m n) ∧
    (∀ u : Fin M, userRate B σSq H rankOn p u = R u) ∧
    (∀ n : Fin N, subcarrierL0 p n ≤ L)

/-- Unfolding equivalence for `IsPowerFeasible`. -/
@[simp, grind =]
theorem isPowerFeasible_iff {M N : ℕ} {B σSq : ℝ} {H : Fin M → Fin N → ℝ}
    {rankOn : Fin N → Equiv.Perm (Fin M)} {R : Fin M → ℝ} {L : ℕ}
    {p : Fin M → Fin N → ℝ} :
    IsPowerFeasible B σSq H rankOn R L p ↔
      (∀ m n, 0 ≤ p m n) ∧
        (∀ u : Fin M, userRate B σSq H rankOn p u = R u) ∧
        (∀ n : Fin N, subcarrierL0 p n ≤ L) := by
  rw [IsPowerFeasible]

/-- Global optimality predicate for the power-domain optimization Problem (10). -/
def IsPowerOptimal {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam R : Fin M → ℝ) (L : ℕ)
    (pStar : Fin M → Fin N → ℝ) : Prop :=
  IsPowerFeasible B σSq H rankOn R L pStar ∧
    ∀ p, IsPowerFeasible B σSq H rankOn R L p →
      totalPower B σSq H rankOn lam pStar ≤ totalPower B σSq H rankOn lam p

/-- Unfolding equivalence for `IsPowerOptimal`. -/
@[simp, grind =]
theorem isPowerOptimal_iff {M N : ℕ} {B σSq : ℝ} {H : Fin M → Fin N → ℝ}
    {rankOn : Fin N → Equiv.Perm (Fin M)} {lam R : Fin M → ℝ} {L : ℕ}
    {pStar : Fin M → Fin N → ℝ} :
    IsPowerOptimal B σSq H rankOn lam R L pStar ↔
      IsPowerFeasible B σSq H rankOn R L pStar ∧
        ∀ p, IsPowerFeasible B σSq H rankOn R L p →
          totalPower B σSq H rankOn lam pStar ≤ totalPower B σSq H rankOn lam p := by
  rw [IsPowerOptimal]

end PowerConsumption

end Papers.arxiv_1803_04651
