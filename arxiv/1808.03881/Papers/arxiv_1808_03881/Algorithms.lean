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

public import PaperLib.Optimization.Combinatorial.Hungarian
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_1808_03881.Basic

import Mathlib.Data.Finset.Max
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Online PRB Algorithms, No-Relay Baseline, and Intended-Domain Witness

Formalizes the Section V OFDMA physical-resource-block (PRB) power-selection and maximum-weight
bipartite-matching algorithms (Algorithms 1 and 2), the no-relay cellular baseline objective, and
a concrete non-degenerate two-station reflected grid walk witness in `lambdaEpsInterior` for
Soubhik Deb, Prasanna Chaporkar, and Abhay Karandikar, *Stability Analysis of Device-to-Device
Relay-Assisted Cellular Networks* (`arXiv:1808.03881v1`), under standard Lean axioms.

## Main declarations

* `PRBSystem`, `PRBSystem.optPowBS`, `PRBSystem.optPowD2D`, `PRBSystem.optPow`,
  `PRBSystem.optPowIdxBS`, `PRBSystem.optPowIdxD2D`: non-interfering OFDMA PRB model and
  per-link optimal power selection (`OptPow`).
* `PRBSystem.prbEdgeWeight`, `PRBSystem.isValidPRBAssignment`, `PRBSystem.prbAssignmentWeight`,
  `PRBSystem.exists_optimal_bipartiteMatching_backpressure`, `witnessPRBSys`,
  `exists_optimal_bipartiteMatching_backpressure_witnessPRBSys`: bipartite matching reduction
  over `(MS, PRB)` pairs via `Optimization.exists_isMaxOn_matching_weight_of_nonneg` covering
  both `N ≤ R` and `R < N`, plus a non-degenerate `N = 2, R = 2, P_card = 3` witness.
* `D2DNetwork.noRelayBackpressureWeight`,
  `D2DNetwork.noRelayBackpressureWeight_eq_backpressureWeight`: no-relay cellular baseline
  specializing `D2DNetwork.backpressureWeight` to zero relay queues and zero D2D links.
* `gridWalk2`, `isReflectedGridWalk_gridWalk2`, `jointGridWalk2`, `uniformGrid2PMF`,
  `invariant_jointGridWalk2`, `pi2`, `witnessDNet`, `witnessArr`,
  `witnessDNet_mem_lambdaEpsInterior`: explicit `N = 2`, `G = 2` reflected grid walk with
  uniform stationary distribution and non-degenerate relay-assisted network in `lambdaEpsInterior`.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section V:
  - Algorithm 2 (`\label{algo2}`, lines 394--410, 450--459): `PRBSystem`, `PRBSystem.optPowBS`,
    `PRBSystem.optPowD2D`, `PRBSystem.optPow`, `PRBSystem.optPowIdxBS`,
    `PRBSystem.optPowIdxD2D`.
  - Algorithm 1 (`\label{algo1}`, lines 361--392, 450--459): `PRBSystem.prbEdgeWeight`,
    `PRBSystem.isValidPRBAssignment`, `PRBSystem.exists_optimal_bipartiteMatching_backpressure`.
  - Equation (20) (`\label{eq:Maxopt_no_relay}`, lines 441--447):
    `D2DNetwork.noRelayBackpressureWeight`,
    `D2DNetwork.noRelayBackpressureWeight_eq_backpressureWeight`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. OFDMA / PRB model and Algorithm 2 (`OptPow`) -/

/-- Non-interfering OFDMA physical-resource-block (PRB) channel and power model over `N` mobile
stations, `S_card` topology states, `R` PRBs, and `P_card` discrete transmit power levels
containing an idle zero-power index `zeroPowerIdx`. -/
@[ext]
structure PRBSystem (N S_card R P_card : ℕ) where
  /-- Index of the zero-power allocation in `Fin P_card`. -/
  zeroPowerIdx : Fin P_card
  /-- Transmit power level associated with each power index. -/
  powerLevel : Fin P_card → ℝ
  /-- Cellular transmission rate to the base station on PRB `r` for MS `i` at power `p`. -/
  prbRateBS : Fin S_card → Fin R → Fin N → Fin P_card → ℝ
  /-- D2D transmission rate from MS `i` to MS `j` on PRB `r` at power `p`. -/
  prbRateD2D : Fin S_card → Fin R → Fin N → Fin N → Fin P_card → ℝ
  /-- Uniform per-PRB transmit power upper bound. -/
  pMax : ℝ
  /-- Uniform per-PRB transmission rate upper bound. -/
  muMax : ℝ
  /-- Zero-power index carries zero transmit power. -/
  powerLevel_zeroPowerIdx : powerLevel zeroPowerIdx = 0
  /-- Nonnegativity of discrete transmit power levels. -/
  powerLevel_nonneg : ∀ p, 0 ≤ powerLevel p
  /-- Upper bound `pMax` on discrete transmit power levels. -/
  powerLevel_le_pMax : ∀ p, powerLevel p ≤ pMax
  /-- Zero-power index yields zero cellular rate. -/
  prbRateBS_zeroPowerIdx : ∀ s r i, prbRateBS s r i zeroPowerIdx = 0
  /-- Zero-power index yields zero D2D rate. -/
  prbRateD2D_zeroPowerIdx : ∀ s r i j, prbRateD2D s r i j zeroPowerIdx = 0
  /-- Nonnegativity of cellular PRB rates. -/
  prbRateBS_nonneg : ∀ s r i p, 0 ≤ prbRateBS s r i p
  /-- Nonnegativity of D2D PRB rates. -/
  prbRateD2D_nonneg : ∀ s r i j p, 0 ≤ prbRateD2D s r i j p
  /-- Absence of self-loop D2D PRB transmission. -/
  prbRateD2D_diag : ∀ s r i p, prbRateD2D s r i i p = 0
  /-- Upper bound `muMax` on cellular PRB rates. -/
  prbRateBS_le_muMax : ∀ s r i p, prbRateBS s r i p ≤ muMax
  /-- Upper bound `muMax` on D2D PRB rates. -/
  prbRateD2D_le_muMax : ∀ s r i j p, prbRateD2D s r i j p ≤ muMax
  /-- Nonnegativity of `pMax`. -/
  pMax_nonneg : 0 ≤ pMax
  /-- Nonnegativity of `muMax`. -/
  muMax_nonneg : 0 ≤ muMax

section PRBAlgorithms

variable {N S_card R P_card : ℕ} (sys : PRBSystem N S_card R P_card)

/-- Back-pressure weight of assigning PRB `r` to MS `i` for cellular transmission at power `p`. -/
def PRBSystem.bsEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N)
    (p : Fin P_card) : ℝ :=
  max (q.ownQ i) (q.relayQ i) * sys.prbRateBS s r i p - q.virtQ i * sys.powerLevel p

lemma PRBSystem.bsEdgeWeight_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.bsEdgeWeight q s r i = fun p ↦
      max (q.ownQ i) (q.relayQ i) * sys.prbRateBS s r i p - q.virtQ i * sys.powerLevel p := by
  rfl

@[simp]
lemma PRBSystem.bsEdgeWeight_apply (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N)
    (p : Fin P_card) :
    sys.bsEdgeWeight q s r i p =
      max (q.ownQ i) (q.relayQ i) * sys.prbRateBS s r i p - q.virtQ i * sys.powerLevel p := by
  rfl

/-- Back-pressure weight of assigning PRB `r` to MS `i` for D2D transmission to `j` at power
`p`. -/
def PRBSystem.d2dEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N)
    (p : Fin P_card) : ℝ :=
  (q.ownQ i - q.relayQ j) * sys.prbRateD2D s r i j p - q.virtQ i * sys.powerLevel p

lemma PRBSystem.d2dEdgeWeight_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) :
    sys.d2dEdgeWeight q s r i j = fun p ↦
      (q.ownQ i - q.relayQ j) * sys.prbRateD2D s r i j p - q.virtQ i * sys.powerLevel p := by
  rfl

@[simp]
lemma PRBSystem.d2dEdgeWeight_apply (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) (p : Fin P_card) :
    sys.d2dEdgeWeight q s r i j p =
      (q.ownQ i - q.relayQ j) * sys.prbRateD2D s r i j p - q.virtQ i * sys.powerLevel p := by
  rfl

lemma PRBSystem.bsEdgeWeight_zeroPowerIdx (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) :
    sys.bsEdgeWeight q s r i sys.zeroPowerIdx = 0 := by
  simp [sys.prbRateBS_zeroPowerIdx, sys.powerLevel_zeroPowerIdx]

lemma PRBSystem.d2dEdgeWeight_zeroPowerIdx (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) :
    sys.d2dEdgeWeight q s r i j sys.zeroPowerIdx = 0 := by
  simp [sys.prbRateD2D_zeroPowerIdx, sys.powerLevel_zeroPowerIdx]

/-- Optimal cellular back-pressure weight for MS `i` on PRB `r` over `Fin P_card` (`OptPow` with
`flag = false`). -/
def PRBSystem.optPowBS (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) : ℝ :=
  Finset.univ.sup' ⟨sys.zeroPowerIdx, Finset.mem_univ _⟩ (sys.bsEdgeWeight q s r i)

lemma PRBSystem.optPowBS_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.optPowBS q s r i =
      Finset.univ.sup' ⟨sys.zeroPowerIdx, Finset.mem_univ _⟩ (sys.bsEdgeWeight q s r i) := by
  rfl

lemma PRBSystem.bsEdgeWeight_le_optPowBS (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) (p : Fin P_card) :
    sys.bsEdgeWeight q s r i p ≤ sys.optPowBS q s r i :=
  Finset.le_sup' (sys.bsEdgeWeight q s r i) (Finset.mem_univ p)

lemma PRBSystem.optPowBS_nonneg (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    0 ≤ sys.optPowBS q s r i := by
  calc (0 : ℝ) = sys.bsEdgeWeight q s r i sys.zeroPowerIdx :=
        (sys.bsEdgeWeight_zeroPowerIdx q s r i).symm
    _ ≤ sys.optPowBS q s r i := sys.bsEdgeWeight_le_optPowBS q s r i sys.zeroPowerIdx

private lemma exists_optPowIdxBS (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    ∃ p : Fin P_card, sys.optPowBS q s r i = sys.bsEdgeWeight q s r i p := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨sys.zeroPowerIdx, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin P_card)).Nonempty)
    (sys.bsEdgeWeight q s r i)
  exact ⟨p, hp⟩

/-- Optimal power index attaining `PRBSystem.optPowBS`. -/
noncomputable def PRBSystem.optPowIdxBS (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) : Fin P_card :=
  (exists_optPowIdxBS sys q s r i).choose

lemma PRBSystem.bsEdgeWeight_optPowIdxBS (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) :
    sys.bsEdgeWeight q s r i (sys.optPowIdxBS q s r i) = sys.optPowBS q s r i :=
  (exists_optPowIdxBS sys q s r i).choose_spec.symm

/-- Optimal D2D back-pressure weight from MS `i` to MS `j` on PRB `r` over `Fin P_card` (`OptPow`
with `flag = true`). -/
def PRBSystem.optPowD2D (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N) : ℝ :=
  Finset.univ.sup' ⟨sys.zeroPowerIdx, Finset.mem_univ _⟩ (sys.d2dEdgeWeight q s r i j)

lemma PRBSystem.optPowD2D_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N) :
    sys.optPowD2D q s r i j =
      Finset.univ.sup' ⟨sys.zeroPowerIdx, Finset.mem_univ _⟩ (sys.d2dEdgeWeight q s r i j) := by
  rfl

lemma PRBSystem.d2dEdgeWeight_le_optPowD2D (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) (p : Fin P_card) :
    sys.d2dEdgeWeight q s r i j p ≤ sys.optPowD2D q s r i j :=
  Finset.le_sup' (sys.d2dEdgeWeight q s r i j) (Finset.mem_univ p)

lemma PRBSystem.optPowD2D_nonneg (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) :
    0 ≤ sys.optPowD2D q s r i j := by
  calc (0 : ℝ) = sys.d2dEdgeWeight q s r i j sys.zeroPowerIdx :=
        (sys.d2dEdgeWeight_zeroPowerIdx q s r i j).symm
    _ ≤ sys.optPowD2D q s r i j := sys.d2dEdgeWeight_le_optPowD2D q s r i j sys.zeroPowerIdx

private lemma exists_optPowIdxD2D (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) :
    ∃ p : Fin P_card, sys.optPowD2D q s r i j = sys.d2dEdgeWeight q s r i j p := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨sys.zeroPowerIdx, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin P_card)).Nonempty)
    (sys.d2dEdgeWeight q s r i j)
  exact ⟨p, hp⟩

/-- Optimal power index attaining `PRBSystem.optPowD2D`. -/
noncomputable def PRBSystem.optPowIdxD2D (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) : Fin P_card :=
  (exists_optPowIdxD2D sys q s r i j).choose

lemma PRBSystem.d2dEdgeWeight_optPowIdxD2D (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i j : Fin N) :
    sys.d2dEdgeWeight q s r i j (sys.optPowIdxD2D q s r i j) = sys.optPowD2D q s r i j :=
  (exists_optPowIdxD2D sys q s r i j).choose_spec.symm

/-- Unified Algorithm 2 (`OptPow`) dispatcher: `flag = false` selects the optimal cellular weight
`optPowBS`; `flag = true` selects the optimal D2D weight `optPowD2D` to receiver `j`. -/
def PRBSystem.optPow (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) (flag : Bool)
    (j : Fin N) : ℝ :=
  if flag then sys.optPowD2D q s r i j else sys.optPowBS q s r i

lemma PRBSystem.optPow_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.optPow q s r i = fun flag j ↦
      if flag then sys.optPowD2D q s r i j else sys.optPowBS q s r i := by
  rfl

@[simp]
lemma PRBSystem.optPow_false (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N) :
    sys.optPow q s r i false j = sys.optPowBS q s r i := by
  rfl

@[simp]
lemma PRBSystem.optPow_true (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N) :
    sys.optPow q s r i true j = sys.optPowD2D q s r i j := by
  rfl

lemma PRBSystem.optPow_nonneg (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N)
    (flag : Bool) (j : Fin N) :
    0 ≤ sys.optPow q s r i flag j := by
  cases flag
  · exact sys.optPowBS_nonneg q s r i
  · exact sys.optPowD2D_nonneg q s r i j

/-! ### 2. Algorithm 1 and maximum-weight bipartite matching optimality -/

/-- Link back-pressure weight for receiver `rx : Option (Fin N)` (`none` for BS, `some j` for D2D
receiver `j`) and power index `p`. -/
def PRBSystem.linkWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N)
    (rx : Option (Fin N)) (p : Fin P_card) : ℝ :=
  match rx with
  | none => sys.bsEdgeWeight q s r i p
  | some j => sys.d2dEdgeWeight q s r i j p

lemma PRBSystem.linkWeight_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.linkWeight q s r i = fun rx p ↦ match rx with
      | none => sys.bsEdgeWeight q s r i p
      | some j => sys.d2dEdgeWeight q s r i j p := by
  rfl

@[simp]
lemma PRBSystem.linkWeight_none (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N)
    (p : Fin P_card) :
    sys.linkWeight q s r i none p = sys.bsEdgeWeight q s r i p := by
  rfl

@[simp]
lemma PRBSystem.linkWeight_some (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N)
    (p : Fin P_card) :
    sys.linkWeight q s r i (some j) p = sys.d2dEdgeWeight q s r i j p := by
  rfl

/-- Optimal per-receiver weight `Γ(i, rx, r)` returned by `OptPow` for receiver `rx`. -/
def PRBSystem.rxOptWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N)
    (rx : Option (Fin N)) : ℝ :=
  match rx with
  | none => sys.optPow q s r i false i
  | some j => sys.optPow q s r i true j

lemma PRBSystem.rxOptWeight_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.rxOptWeight q s r i = fun rx ↦ match rx with
      | none => sys.optPow q s r i false i
      | some j => sys.optPow q s r i true j := by
  rfl

@[simp]
lemma PRBSystem.rxOptWeight_none (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.rxOptWeight q s r i none = sys.optPowBS q s r i := by
  rfl

@[simp]
lemma PRBSystem.rxOptWeight_some (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i j : Fin N) :
    sys.rxOptWeight q s r i (some j) = sys.optPowD2D q s r i j := by
  rfl

/-- Bipartite graph edge weight between MS `i` and PRB `r`, maximizing `OptPow` over the BS
(`none`) and all other mobile stations `j ≠ i` (`some j`). -/
def PRBSystem.prbEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) : ℝ :=
  (Finset.univ.erase (some i)).sup' ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
    (sys.rxOptWeight q s r i)

lemma PRBSystem.prbEdgeWeight_def (q : QueueBacklog N) (s : Fin S_card) (r : Fin R) (i : Fin N) :
    sys.prbEdgeWeight q s r i =
      (Finset.univ.erase (some i)).sup' ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩
        (sys.rxOptWeight q s r i) := by
  rfl

lemma PRBSystem.optPowBS_le_prbEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) :
    sys.optPowBS q s r i ≤ sys.prbEdgeWeight q s r i := by
  rw [PRBSystem.prbEdgeWeight_def, ← PRBSystem.rxOptWeight_none sys q s r i]
  exact Finset.le_sup' (sys.rxOptWeight q s r i)
    (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)

lemma PRBSystem.optPowD2D_le_prbEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    {i j : Fin N} (hij : j ≠ i) :
    sys.optPowD2D q s r i j ≤ sys.prbEdgeWeight q s r i := by
  rw [PRBSystem.prbEdgeWeight_def, ← PRBSystem.rxOptWeight_some sys q s r i j]
  exact Finset.le_sup' (sys.rxOptWeight q s r i)
    (Finset.mem_erase.mpr ⟨by simp [hij], Finset.mem_univ _⟩)

lemma PRBSystem.prbEdgeWeight_nonneg (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) :
    0 ≤ sys.prbEdgeWeight q s r i :=
  (sys.optPowBS_nonneg q s r i).trans (sys.optPowBS_le_prbEdgeWeight q s r i)

lemma PRBSystem.linkWeight_le_prbEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) {rx : Option (Fin N)} (hrx : rx ≠ some i) (p : Fin P_card) :
    sys.linkWeight q s r i rx p ≤ sys.prbEdgeWeight q s r i := by
  cases rx with
  | none =>
    exact (sys.bsEdgeWeight_le_optPowBS q s r i p).trans (sys.optPowBS_le_prbEdgeWeight q s r i)
  | some j =>
    have hij : j ≠ i := fun h ↦ hrx (congrArg some h)
    exact (sys.d2dEdgeWeight_le_optPowD2D q s r i j p).trans
      (sys.optPowD2D_le_prbEdgeWeight q s r hij)

private lemma exists_optRx_prbEdgeWeight (q : QueueBacklog N) (s : Fin S_card) (r : Fin R)
    (i : Fin N) :
    ∃ rx : Option (Fin N), rx ≠ some i ∧ sys.rxOptWeight q s r i rx = sys.prbEdgeWeight q s r i :=
  by
  obtain ⟨rx, hmem, hrxeq⟩ := Finset.exists_mem_eq_sup'
    (⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩⟩ :
      (Finset.univ.erase (some i) : Finset (Option (Fin N))).Nonempty)
    (sys.rxOptWeight q s r i)
  exact ⟨rx, (Finset.mem_erase.mp hmem).1, hrxeq.symm⟩

/-- Validity predicate for per-slot PRB assignments: `matchMat` is a bipartite matching between
`Fin N` and `Fin R`, no MS selects itself as a D2D receiver, and unmatched MSs use
`zeroPowerIdx`. -/
def PRBSystem.isValidPRBAssignment (matchMat : Fin N → Fin R → ℝ) (rx : Fin N → Option (Fin N))
    (pow : Fin N → Fin P_card) : Prop :=
  Optimization.IsBipartiteMatching matchMat ∧ (∀ i, rx i ≠ some i) ∧
    (∀ i, (∀ r, matchMat i r = 0) → pow i = sys.zeroPowerIdx)

lemma PRBSystem.isValidPRBAssignment_def (matchMat : Fin N → Fin R → ℝ)
    (rx : Fin N → Option (Fin N)) (pow : Fin N → Fin P_card) :
    sys.isValidPRBAssignment matchMat rx pow =
      (Optimization.IsBipartiteMatching matchMat ∧ (∀ i, rx i ≠ some i) ∧
        (∀ i, (∀ r, matchMat i r = 0) → pow i = sys.zeroPowerIdx)) := by
  rfl

@[simp]
lemma PRBSystem.isValidPRBAssignment_iff (matchMat : Fin N → Fin R → ℝ)
    (rx : Fin N → Option (Fin N)) (pow : Fin N → Fin P_card) :
    sys.isValidPRBAssignment matchMat rx pow ↔
      Optimization.IsBipartiteMatching matchMat ∧ (∀ i, rx i ≠ some i) ∧
        (∀ i, (∀ r, matchMat i r = 0) → pow i = sys.zeroPowerIdx) := by
  rfl

/-- Total back-pressure weight achieved by PRB matching `matchMat`, receiver selection `rx`, and
power choice `pow`. -/
def PRBSystem.prbAssignmentWeight (q : QueueBacklog N) (s : Fin S_card)
    (matchMat : Fin N → Fin R → ℝ) (rx : Fin N → Option (Fin N)) (pow : Fin N → Fin P_card) :
    ℝ :=
  ∑ i : Fin N, ∑ r : Fin R, matchMat i r * sys.linkWeight q s r i (rx i) (pow i)

lemma PRBSystem.prbAssignmentWeight_def (q : QueueBacklog N) (s : Fin S_card)
    (matchMat : Fin N → Fin R → ℝ) (rx : Fin N → Option (Fin N)) (pow : Fin N → Fin P_card) :
    sys.prbAssignmentWeight q s matchMat rx pow =
      ∑ i : Fin N, ∑ r : Fin R, matchMat i r * sys.linkWeight q s r i (rx i) (pow i) := by
  rfl

@[simp]
lemma PRBSystem.prbAssignmentWeight_apply (q : QueueBacklog N) (s : Fin S_card)
    (matchMat : Fin N → Fin R → ℝ) (rx : Fin N → Option (Fin N)) (pow : Fin N → Fin P_card) :
    sys.prbAssignmentWeight q s matchMat rx pow =
      ∑ i : Fin N, ∑ r : Fin R, matchMat i r * sys.linkWeight q s r i (rx i) (pow i) := by
  rfl

lemma PRBSystem.prbAssignmentWeight_le_sum_prbEdgeWeight (q : QueueBacklog N) (s : Fin S_card)
    {matchMat : Fin N → Fin R → ℝ} (hm : Optimization.IsBipartiteMatching matchMat)
    {rx : Fin N → Option (Fin N)} (hrx : ∀ i, rx i ≠ some i) (pow : Fin N → Fin P_card) :
    sys.prbAssignmentWeight q s matchMat rx pow ≤
      ∑ i : Fin N, ∑ r : Fin R, matchMat i r * sys.prbEdgeWeight q s r i := by
  rw [PRBSystem.prbAssignmentWeight_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (sys.linkWeight_le_prbEdgeWeight q s r i (hrx i) (pow i))
    (hm.nonneg i r)

private lemma isBipartiteMatching_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : ι → κ → ℝ} (hρ : Optimization.IsBipartiteMatching ρ) :
    Optimization.IsBipartiteMatching (fun j i ↦ ρ i j) := by
  rw [Optimization.isBipartiteMatching_iff] at hρ ⊢
  exact ⟨fun j i ↦ hρ.1 i j, hρ.2.2, hρ.2.1⟩

/-- **Algorithm 1 optimality**: for every queue backlog `q` and topology `s` (for both `N ≤ R` and
`R < N`), there exists a valid bipartite-matching PRB assignment with optimal receiver and `OptPow`
power choices maximizing `prbAssignmentWeight` over all bipartite matchings, receiver selections,
and power levels. -/
theorem PRBSystem.exists_optimal_bipartiteMatching_backpressure (q : QueueBacklog N)
    (s : Fin S_card) :
    ∃ (matchMatStar : Fin N → Fin R → ℝ) (rxStar : Fin N → Option (Fin N))
      (powStar : Fin N → Fin P_card),
      sys.isValidPRBAssignment matchMatStar rxStar powStar ∧
      (∀ i r, matchMatStar i r = 1 →
        (rxStar i = none →
          powStar i = sys.optPowIdxBS q s r i ∧
          sys.linkWeight q s r i (rxStar i) (powStar i) = sys.optPow q s r i false i) ∧
        (∀ j, rxStar i = some j →
          powStar i = sys.optPowIdxD2D q s r i j ∧
          sys.linkWeight q s r i (rxStar i) (powStar i) = sys.optPow q s r i true j)) ∧
      (∀ (matchMat : Fin N → Fin R → ℝ) (rx : Fin N → Option (Fin N))
        (pow : Fin N → Fin P_card),
        Optimization.IsBipartiteMatching matchMat → (∀ i, rx i ≠ some i) →
        sys.prbAssignmentWeight q s matchMat rx pow ≤
          sys.prbAssignmentWeight q s matchMatStar rxStar powStar) := by
  classical
  have hchoice : ∀ r i, ∃ (rx : Option (Fin N)),
      rx ≠ some i ∧ sys.rxOptWeight q s r i rx = sys.prbEdgeWeight q s r i :=
    fun r i ↦ exists_optRx_prbEdgeWeight sys q s r i
  let optRx (r : Fin R) (i : Fin N) : Option (Fin N) := (hchoice r i).choose
  let optPowChoice (r : Fin R) (i : Fin N) : Fin P_card :=
    match optRx r i with
    | none => sys.optPowIdxBS q s r i
    | some j => sys.optPowIdxD2D q s r i j
  have hopt_spec (r : Fin R) (i : Fin N) :
      optRx r i ≠ some i ∧
      sys.linkWeight q s r i (optRx r i) (optPowChoice r i) = sys.prbEdgeWeight q s r i := by
    have hrx := (hchoice r i).choose_spec
    have h2 : sys.rxOptWeight q s r i (optRx r i) = sys.prbEdgeWeight q s r i := hrx.2
    refine ⟨hrx.1, ?_⟩
    cases h : optRx r i with
    | none =>
      rw [h, rxOptWeight_none] at h2
      simp only [optPowChoice, h, linkWeight_none, sys.bsEdgeWeight_optPowIdxBS]
      exact h2
    | some j =>
      rw [h, rxOptWeight_some] at h2
      simp only [optPowChoice, h, linkWeight_some, sys.d2dEdgeWeight_optPowIdxD2D]
      exact h2
  rcases le_or_gt N R with hNR | hRN
  · have hle : Fintype.card (Fin N) ≤ Fintype.card (Fin R) := by simpa using hNR
    obtain ⟨σ, hσm, hσmax⟩ := Optimization.exists_isMaxOn_matching_weight_of_nonneg hle
      (w := fun i r ↦ sys.prbEdgeWeight q s r i) fun i r ↦ sys.prbEdgeWeight_nonneg q s r i
    let matchMatStar : Fin N → Fin R → ℝ := Optimization.assignmentMatrix σ
    let rxStar : Fin N → Option (Fin N) := fun i ↦ optRx (σ i) i
    let powStar : Fin N → Fin P_card := fun i ↦ optPowChoice (σ i) i
    refine ⟨matchMatStar, rxStar, powStar, ⟨hσm, fun i ↦ (hopt_spec (σ i) i).1, ?_⟩, ?_, ?_⟩
    · intro i hzero
      have h1 : matchMatStar i (σ i) = 1 := Optimization.assignmentMatrix_self σ i
      have h0 : matchMatStar i (σ i) = 0 := hzero (σ i)
      linarith
    · intro i r hir
      have hreq : σ i = r := by
        by_contra hne
        have h0 : matchMatStar i r = 0 := Optimization.assignmentMatrix_of_ne σ hne
        linarith
      subst hreq
      refine ⟨fun hnone ↦ ?_, fun j hsome ↦ ?_⟩
      · change optRx (σ i) i = none at hnone
        refine ⟨by simp [powStar, optPowChoice, hnone], ?_⟩
        rw [show rxStar i = none from hnone, show powStar i = sys.optPowIdxBS q s (σ i) i by
          simp [powStar, optPowChoice, hnone]]
        rw [linkWeight_none, sys.bsEdgeWeight_optPowIdxBS, optPow_false]
      · change optRx (σ i) i = some j at hsome
        refine ⟨by simp [powStar, optPowChoice, hsome], ?_⟩
        rw [show rxStar i = some j from hsome, show powStar i = sys.optPowIdxD2D q s (σ i) i j by
          simp [powStar, optPowChoice, hsome]]
        rw [linkWeight_some, sys.d2dEdgeWeight_optPowIdxD2D, optPow_true]
    · intro matchMat rx pow hm hrx
      have hopt_eq : sys.prbAssignmentWeight q s matchMatStar rxStar powStar =
          ∑ i : Fin N, ∑ r : Fin R, matchMatStar i r * sys.prbEdgeWeight q s r i := by
        rw [PRBSystem.prbAssignmentWeight_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h : σ i = r
        · subst h
          rw [(hopt_spec (σ i) i).2]
        · simp [matchMatStar, h]
      calc sys.prbAssignmentWeight q s matchMat rx pow
          ≤ ∑ i : Fin N, ∑ r : Fin R, matchMat i r * sys.prbEdgeWeight q s r i :=
            sys.prbAssignmentWeight_le_sum_prbEdgeWeight q s hm hrx pow
        _ ≤ ∑ i : Fin N, ∑ r : Fin R, matchMatStar i r * sys.prbEdgeWeight q s r i :=
            hσmax matchMat hm
        _ = sys.prbAssignmentWeight q s matchMatStar rxStar powStar := hopt_eq.symm
  · have hle : Fintype.card (Fin R) ≤ Fintype.card (Fin N) := by simpa using hRN.le
    obtain ⟨τ, hτm, hτmax⟩ := Optimization.exists_isMaxOn_matching_weight_of_nonneg hle
      (w := fun r i ↦ sys.prbEdgeWeight q s r i) fun r i ↦ sys.prbEdgeWeight_nonneg q s r i
    let matchMatStar : Fin N → Fin R → ℝ := fun i r ↦ Optimization.assignmentMatrix τ r i
    have hmStar : Optimization.IsBipartiteMatching matchMatStar :=
      isBipartiteMatching_transpose hτm
    let rxStar : Fin N → Option (Fin N) := fun i ↦
      if h : ∃ r : Fin R, τ r = i then optRx h.choose i else none
    let powStar : Fin N → Fin P_card := fun i ↦
      if h : ∃ r : Fin R, τ r = i then optPowChoice h.choose i else sys.zeroPowerIdx
    refine ⟨matchMatStar, rxStar, powStar, ⟨hmStar, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      by_cases h : ∃ r : Fin R, τ r = i
      · simpa [rxStar, h] using (hopt_spec h.choose i).1
      · simp [rxStar, h]
    · intro i hzero
      by_cases h : ∃ r : Fin R, τ r = i
      · exfalso
        obtain ⟨r, hr⟩ := h
        have h1 : matchMatStar i r = 1 := by simp [matchMatStar, hr]
        have h0 : matchMatStar i r = 0 := hzero r
        linarith
      · simp [powStar, h]
    · intro i r hir
      have hτr : τ r = i := by
        by_contra hne
        have h0 : matchMatStar i r = 0 := Optimization.assignmentMatrix_of_ne τ hne
        linarith
      have h : ∃ r' : Fin R, τ r' = i := ⟨r, hτr⟩
      have hcr : h.choose = r := τ.injective (h.choose_spec.trans hτr.symm)
      refine ⟨fun hnone ↦ ?_, fun j hsome ↦ ?_⟩
      · have hrx_eq : optRx r i = none := by simpa [rxStar, h, hcr] using hnone
        have hpow_eq : powStar i = sys.optPowIdxBS q s r i := by
          simp [powStar, h, hcr, optPowChoice, hrx_eq]
        refine ⟨hpow_eq, ?_⟩
        rw [hnone, hpow_eq, linkWeight_none, sys.bsEdgeWeight_optPowIdxBS, optPow_false]
      · have hrx_eq : optRx r i = some j := by simpa [rxStar, h, hcr] using hsome
        have hpow_eq : powStar i = sys.optPowIdxD2D q s r i j := by
          simp [powStar, h, hcr, optPowChoice, hrx_eq]
        refine ⟨hpow_eq, ?_⟩
        rw [hsome, hpow_eq, linkWeight_some, sys.d2dEdgeWeight_optPowIdxD2D, optPow_true]
    · intro matchMat rx pow hm hrx
      have hopt_eq : sys.prbAssignmentWeight q s matchMatStar rxStar powStar =
          ∑ r : Fin R, ∑ i : Fin N,
            Optimization.assignmentMatrix τ r i * sys.prbEdgeWeight q s r i := by
        rw [PRBSystem.prbAssignmentWeight_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hτr : τ r = i
        · have hex : ∃ r' : Fin R, τ r' = i := ⟨r, hτr⟩
          have hrx_val : rxStar i = optRx r i := by
            simp only [rxStar]
            split_ifs
            rw [τ.injective (hex.choose_spec.trans hτr.symm)]
          have hpow_val : powStar i = optPowChoice r i := by
            simp only [powStar]
            split_ifs
            rw [τ.injective (hex.choose_spec.trans hτr.symm)]
          rw [hrx_val, hpow_val, (hopt_spec r i).2]
        · simp [matchMatStar, hτr]
      calc sys.prbAssignmentWeight q s matchMat rx pow
          ≤ ∑ i : Fin N, ∑ r : Fin R, matchMat i r * sys.prbEdgeWeight q s r i :=
            sys.prbAssignmentWeight_le_sum_prbEdgeWeight q s hm hrx pow
        _ = ∑ r : Fin R, ∑ i : Fin N, matchMat i r * sys.prbEdgeWeight q s r i := Finset.sum_comm
        _ ≤ ∑ r : Fin R, ∑ i : Fin N,
              Optimization.assignmentMatrix τ r i * sys.prbEdgeWeight q s r i :=
            hτmax (fun r i ↦ matchMat i r) (isBipartiteMatching_transpose hm)
        _ = sys.prbAssignmentWeight q s matchMatStar rxStar powStar := hopt_eq.symm

end PRBAlgorithms

/-- Concrete non-degenerate OFDMA PRB model (`N = 2` MSs, `S_card = 2` topologies, `R = 2` PRBs,
`P_card = 3` power levels `{0, 1, 2}`) with state-, PRB-, link-, and power-dependent rates. -/
def witnessPRBSys : PRBSystem 2 2 2 3 where
  zeroPowerIdx := 0
  powerLevel p := (p : ℝ)
  prbRateBS s r i p :=
    if p = 0 then 0 else if (s : ℕ) = (r : ℕ) then ((i : ℕ) + 1 : ℝ) * (p : ℝ) else (p : ℝ)
  prbRateD2D s r i j p :=
    if p = 0 ∨ i = j then 0 else if (s : ℕ) ≠ (r : ℕ) then (p : ℝ) + 1 else (p : ℝ)
  pMax := 2
  muMax := 4
  powerLevel_zeroPowerIdx := by simp
  powerLevel_nonneg p := Nat.cast_nonneg _
  powerLevel_le_pMax p := by fin_cases p <;> norm_num
  prbRateBS_zeroPowerIdx _ _ _ := by simp
  prbRateD2D_zeroPowerIdx _ _ _ _ := by simp
  prbRateBS_nonneg _ _ _ p := by split_ifs <;> positivity
  prbRateD2D_nonneg _ _ _ _ p := by split_ifs <;> positivity
  prbRateD2D_diag _ _ _ _ := by simp
  prbRateBS_le_muMax s r i p := by
    fin_cases s <;> fin_cases r <;> fin_cases i <;> fin_cases p <;> norm_num
  prbRateD2D_le_muMax s r i j p := by
    fin_cases s <;> fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases p <;> norm_num
  pMax_nonneg := by norm_num
  muMax_nonneg := by norm_num

/-- Non-degenerate queue backlog for `witnessPRBSys`. -/
def witnessPRBBacklog : QueueBacklog 2 :=
  ⟨![3, 2], ![1, 1], ![1, 1]⟩

/-- Non-vacuity check: `PRBSystem.exists_optimal_bipartiteMatching_backpressure` applies to
`witnessPRBSys` and achieves strictly positive optimal assignment weight (`≥ 6`). -/
theorem exists_optimal_bipartiteMatching_backpressure_witnessPRBSys :
    ∃ (matchMatStar : Fin 2 → Fin 2 → ℝ) (rxStar : Fin 2 → Option (Fin 2))
      (powStar : Fin 2 → Fin 3),
      witnessPRBSys.isValidPRBAssignment matchMatStar rxStar powStar ∧
      6 ≤ witnessPRBSys.prbAssignmentWeight witnessPRBBacklog 0 matchMatStar rxStar powStar := by
  obtain ⟨matchMatStar, rxStar, powStar, hvalid, -, hmax⟩ :=
    witnessPRBSys.exists_optimal_bipartiteMatching_backpressure witnessPRBBacklog 0
  refine ⟨matchMatStar, rxStar, powStar, hvalid, ?_⟩
  let matchId : Fin 2 → Fin 2 → ℝ :=
    Optimization.assignmentMatrix (Function.Embedding.refl (Fin 2))
  have hId_m : Optimization.IsBipartiteMatching matchId :=
    Optimization.isBipartiteMatching_assignmentMatrix (Function.Embedding.refl (Fin 2))
  have hbound := hmax matchId (fun _ ↦ none) (fun _ ↦ 2) hId_m (fun _ ↦ by simp)
  have hval : witnessPRBSys.prbAssignmentWeight witnessPRBBacklog 0 matchId
      (fun _ ↦ none) (fun _ ↦ 2) = 6 := by
    simp only [PRBSystem.prbAssignmentWeight_apply, matchId, PRBSystem.linkWeight_none,
      PRBSystem.bsEdgeWeight_apply, Fin.sum_univ_two, witnessPRBBacklog, witnessPRBSys]
    norm_num [Optimization.assignmentMatrix_apply]
  linarith

/-! ### 3. Section V no-relay baseline objective -/

section NoRelayBaseline

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Section V no-relay baseline back-pressure objective with own queues `x` and virtual power
queues `u`. -/
def D2DNetwork.noRelayBackpressureWeight (x u : Fin N → ℝ) (s : Fin S_card) (k : Fin M) : ℝ :=
  ∑ i : Fin N, (x i * net.rateBS s k i - u i * net.powerBS k i)

lemma D2DNetwork.noRelayBackpressureWeight_def (x u : Fin N → ℝ) (s : Fin S_card) :
    net.noRelayBackpressureWeight x u s = fun k ↦
      ∑ i : Fin N, (x i * net.rateBS s k i - u i * net.powerBS k i) := by
  rfl

@[simp]
lemma D2DNetwork.noRelayBackpressureWeight_apply (x u : Fin N → ℝ) (s : Fin S_card) (k : Fin M) :
    net.noRelayBackpressureWeight x u s k =
      ∑ i : Fin N, (x i * net.rateBS s k i - u i * net.powerBS k i) := by
  rfl

/-- When all D2D link rates and powers vanish and own-queue backlogs `x` are nonnegative,
`noRelayBackpressureWeight` coincides with `backpressureWeight ⟨x, 0, u⟩`. -/
theorem D2DNetwork.noRelayBackpressureWeight_eq_backpressureWeight {x : Fin N → ℝ} (u : Fin N → ℝ)
    (s : Fin S_card) (k : Fin M) (hx : ∀ i, 0 ≤ x i)
    (hrate : ∀ s' k' i j, net.rateD2D s' k' i j = 0)
    (hpow : ∀ k' i j, net.powerD2D k' i j = 0) :
    net.noRelayBackpressureWeight x u s k = net.backpressureWeight ⟨x, 0, u⟩ s k := by
  rw [D2DNetwork.noRelayBackpressureWeight_apply, D2DNetwork.backpressureWeight_apply,
    Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hrate, max_eq_left (hx i)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [D2DNetwork.totalPower_apply, hpow]

end NoRelayBaseline

/-! ### 4. Concrete non-degenerate `N = 2`, `G = 2` reflected grid walk witness -/

private noncomputable def gridWalk2StepWeight (p q : GridPos 2) : ℝ≥0∞ :=
  if q = p then 1 / 2
  else if Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1
  then 1 / 4 else 0

private lemma gridWalk2StepWeight_eq (p q : GridPos 2) :
    gridWalk2StepWeight p q =
      if q = p then 1 / 2
      else if Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1
      then 1 / 4 else 0 := by
  rfl

private lemma gridWalk2StepWeight_symm (p q : GridPos 2) :
    gridWalk2StepWeight p q = gridWalk2StepWeight q p := by
  fin_cases p <;> fin_cases q <;> simp [gridWalk2StepWeight_eq]

private lemma gridWalk2StepWeight_sum (p : GridPos 2) :
    ∑ q : GridPos 2, gridWalk2StepWeight p q = 1 := by
  fin_cases p <;>
  · simp only [gridWalk2StepWeight_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self, and_true, true_and,
      ↓reduceIte, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    norm_num
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num

/-- Explicit single-MS reflected random walk PMF on `GridPos 2 = Fin 2 × Fin 2` (stay with
probability `1/2`, step to each orthogonal neighbor with probability `1/4`). -/
noncomputable def gridWalk2PMF (p : GridPos 2) : PMF (GridPos 2) :=
  PMF.ofFintype (gridWalk2StepWeight p) (gridWalk2StepWeight_sum p)

private lemma gridWalk2PMF_apply_weight (p q : GridPos 2) :
    gridWalk2PMF p q = gridWalk2StepWeight p q := by
  rw [gridWalk2PMF, PMF.ofFintype_apply]

lemma gridWalk2PMF_apply (p q : GridPos 2) :
    gridWalk2PMF p q =
      if q = p then (1 / 2 : ℝ≥0∞)
      else if Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1
      then 1 / 4 else 0 := by
  rw [gridWalk2PMF_apply_weight, gridWalk2StepWeight_eq]

lemma gridWalk2PMF_symm (p q : GridPos 2) :
    gridWalk2PMF p q = gridWalk2PMF q p := by
  simp only [gridWalk2PMF_apply_weight, gridWalk2StepWeight_symm]

/-- Explicit single-MS reflected grid walk Markov kernel on `GridPos 2`. -/
noncomputable def gridWalk2 : Kernel (GridPos 2) (GridPos 2) :=
  Kernel.ofPMF gridWalk2PMF

private lemma gridWalk2_def : gridWalk2 = Kernel.ofPMF gridWalk2PMF := by
  rfl

instance instIsMarkovKernelGridWalk2 : IsMarkovKernel gridWalk2 := by
  rw [gridWalk2_def]
  infer_instance

lemma gridWalk2_apply_singleton (p q : GridPos 2) :
    gridWalk2 p {q} = gridWalk2PMF p q := by
  rw [gridWalk2_def, Kernel.ofPMF_apply_singleton]

private lemma gridWalk2_step_fst (a b : Fin 2) :
    0 < gridWalk2 (a, b) {(a + 1, b)} := by
  rw [gridWalk2_apply_singleton, gridWalk2PMF_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma gridWalk2_step_snd (a b : Fin 2) :
    0 < gridWalk2 (a, b) {(a, b + 1)} := by
  rw [gridWalk2_apply_singleton, gridWalk2PMF_apply]
  fin_cases a <;> fin_cases b <;> norm_num

/-- `gridWalk2` is a generalized reflected random walk on `GridPos 2`. -/
theorem isReflectedGridWalk_gridWalk2 : IsReflectedGridWalk gridWalk2 := by
  rw [isReflectedGridWalk_iff]
  refine ⟨instIsMarkovKernelGridWalk2, ?_, ?_, ?_⟩
  · rw [Kernel.isIrreducible_count_iff_forall_reaches]
    intro p q
    rcases p with ⟨a₁, b₁⟩
    rcases q with ⟨a₂, b₂⟩
    have h1 : gridWalk2.Reaches (a₁, b₁) (a₂, b₁) := by
      fin_cases a₁ <;> fin_cases a₂
      · exact Kernel.Reaches.refl _
      · exact Kernel.reaches_of_pos (by simpa using gridWalk2_step_fst 0 b₁)
      · exact Kernel.reaches_of_pos (by simpa using gridWalk2_step_fst 1 b₁)
      · exact Kernel.Reaches.refl _
    have h2 : gridWalk2.Reaches (a₂, b₁) (a₂, b₂) := by
      fin_cases b₁ <;> fin_cases b₂
      · exact Kernel.Reaches.refl _
      · exact Kernel.reaches_of_pos (by simpa using gridWalk2_step_snd a₂ 0)
      · exact Kernel.reaches_of_pos (by simpa using gridWalk2_step_snd a₂ 1)
      · exact Kernel.Reaches.refl _
    exact h1.trans h2
  · rw [Kernel.isAperiodic_iff]
    intro p
    refine Kernel.period_eq_one_of_pos_apply ?_
    rw [gridWalk2_apply_singleton, gridWalk2PMF_apply]
    simp
  · intro p q hnot
    rw [gridWalk2_apply_singleton, gridWalk2PMF_apply]
    have hne : q ≠ p := fun h ↦ hnot (h ▸ isGridNeighbor_refl p)
    rw [isGridNeighbor_iff] at hnot
    simp [hne, hnot]

/-- Two-MS product topology Markov kernel on `Fin 2 → GridPos 2`. -/
noncomputable def jointGridWalk2 : Kernel (Fin 2 → GridPos 2) (Fin 2 → GridPos 2) :=
  productTopologyKernel (fun _ : Fin 2 ↦ gridWalk2)

private lemma jointGridWalk2_def :
    jointGridWalk2 = productTopologyKernel (fun _ : Fin 2 ↦ gridWalk2) := by
  rfl

instance instIsMarkovKernelJointGridWalk2 : IsMarkovKernel jointGridWalk2 := by
  rw [jointGridWalk2_def]
  infer_instance

theorem isIrreducible_jointGridWalk2 :
    Kernel.IsIrreducible Measure.count jointGridWalk2 := by
  rw [jointGridWalk2_def]
  exact isIrreducible_productTopologyKernel (fun _ : Fin 2 ↦ gridWalk2)
    (fun _ ↦ isReflectedGridWalk_gridWalk2)

theorem isAperiodic_jointGridWalk2 : jointGridWalk2.IsAperiodic := by
  rw [jointGridWalk2_def]
  exact isAperiodic_productTopologyKernel (fun _ : Fin 2 ↦ gridWalk2)
    (fun _ ↦ isReflectedGridWalk_gridWalk2)

/-- Uniform stationary distribution on `Fin 2 → GridPos 2` (`1/16` at every joint state). -/
noncomputable def uniformGrid2PMF : PMF (Fin 2 → GridPos 2) :=
  PMF.ofFintype (fun _ ↦ (16 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [ENNReal.mul_inv_cancel])

@[simp]
lemma uniformGrid2PMF_apply (s : Fin 2 → GridPos 2) :
    uniformGrid2PMF s = (16 : ℝ≥0∞)⁻¹ := by
  rw [uniformGrid2PMF, PMF.ofFintype_apply]

/-- `uniformGrid2PMF.toMeasure` is invariant under `jointGridWalk2`. -/
theorem invariant_jointGridWalk2 :
    jointGridWalk2.Invariant uniformGrid2PMF.toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro s'
  rw [tsum_fintype]
  have hmeas : ∀ s : Fin 2 → GridPos 2,
      uniformGrid2PMF.toMeasure {s} = (16 : ℝ≥0∞)⁻¹ := fun s ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), uniformGrid2PMF_apply]
  simp_rw [hmeas, jointGridWalk2_def, productTopologyKernel_apply_singleton, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i x ↦ gridWalk2 x {s' i})]
  have hrow : ∀ i : Fin 2, ∑ x : GridPos 2, gridWalk2 x {s' i} = 1 := fun i ↦ by
    simp_rw [gridWalk2_apply_singleton, gridWalk2PMF_symm _ (s' i), gridWalk2PMF_apply_weight,
      gridWalk2StepWeight_sum]
  simp [hrow]

/-- Equivalence between `Fin 2 → GridPos 2` and `Fin 16`. -/
noncomputable def gridPairEquivFin16 : (Fin 2 → GridPos 2) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by decide)

/-- Uniform `1/16` stationary distribution indexed by `Fin 16`. -/
noncomputable def pi2 : PMF (Fin 16) :=
  PMF.ofFintype (fun _ ↦ (16 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [ENNReal.mul_inv_cancel])

@[simp]
lemma pi2_apply (s : Fin 16) : pi2 s = (16 : ℝ≥0∞)⁻¹ := by
  rw [pi2, PMF.ofFintype_apply]

lemma pi2_toReal (s : Fin 16) : (pi2 s).toReal = 1 / 16 := by
  simp

lemma uniformGrid2PMF_map_eq_pi2 :
    uniformGrid2PMF.map gridPairEquivFin16 = pi2 := by
  ext y
  rw [PMF.map_apply, tsum_fintype, pi2_apply]
  rw [Finset.sum_eq_single (gridPairEquivFin16.symm y)]
  · simp
  · intro x _ hx
    have hne : y ≠ gridPairEquivFin16 x := by
      intro hy
      exact hx
        (gridPairEquivFin16.injective (hy.symm.trans (gridPairEquivFin16.apply_symm_apply y).symm))
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Explicit non-degenerate two-MS discrete D2D relay-assisted network (`N = 2`, `S_card = 16`,
`M = 4`): schedule `1` transmits D2D (`0 → 1`, rate `4`, power `1`), schedule `2` relays/transmits
from MS `1` to BS (rate `4`, power `1`), and schedule `3` transmits directly from MS `0` to BS
(rate `2`, power `1`). -/
def witnessDNet : DiscreteD2DNetwork 2 16 4 where
  zeroIdx := 0
  powerBSNat k i :=
    if k = 2 ∧ i = 1 then 1 else if k = 3 ∧ i = 0 then 1 else 0
  powerD2DNat k i j := if k = 1 ∧ i = 0 ∧ j = 1 then 1 else 0
  rateBSNat _ k i :=
    if k = 2 ∧ i = 1 then 4 else if k = 3 ∧ i = 0 then 2 else 0
  rateD2DNat _ k i j := if k = 1 ∧ i = 0 ∧ j = 1 then 4 else 0
  avgPowerLimitNat := ![1, 1]
  aMaxNat := 1
  muMaxNat := 4
  pMaxNat := 1
  powerBSNat_zeroIdx i := by fin_cases i <;> decide
  powerD2DNat_zeroIdx i j := by fin_cases i <;> fin_cases j <;> decide
  rateBSNat_zeroIdx s i := by fin_cases i <;> decide
  rateD2DNat_zeroIdx s i j := by fin_cases i <;> fin_cases j <;> decide
  powerD2DNat_diag k i := by fin_cases k <;> fin_cases i <;> decide
  rateD2DNat_diag s k i := by fin_cases k <;> fin_cases i <;> decide
  single_receiver_rateNat s k i := by fin_cases k <;> fin_cases i <;> decide
  totalPowerNat_le_pMaxNat k i := by fin_cases k <;> fin_cases i <;> decide

@[simp]
lemma witnessDNet_aMaxNat : witnessDNet.aMaxNat = 1 := by
  rfl

@[simp]
lemma witnessDNet_avgPowerLimitNat (i : Fin 2) :
    witnessDNet.avgPowerLimitNat i = 1 := by
  fin_cases i <;> rfl

@[simp]
lemma witnessDNet_powerBSNat (k : Fin 4) (i : Fin 2) :
    witnessDNet.powerBSNat k i =
      if k = 2 ∧ i = 1 then 1 else if k = 3 ∧ i = 0 then 1 else 0 := by
  rfl

@[simp]
lemma witnessDNet_powerD2DNat (k : Fin 4) (i j : Fin 2) :
    witnessDNet.powerD2DNat k i j = if k = 1 ∧ i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

@[simp]
lemma witnessDNet_rateBSNat (s : Fin 16) (k : Fin 4) (i : Fin 2) :
    witnessDNet.rateBSNat s k i =
      if k = 2 ∧ i = 1 then 4 else if k = 3 ∧ i = 0 then 2 else 0 := by
  rfl

@[simp]
lemma witnessDNet_rateD2DNat (s : Fin 16) (k : Fin 4) (i j : Fin 2) :
    witnessDNet.rateD2DNat s k i j = if k = 1 ∧ i = 0 ∧ j = 1 then 4 else 0 := by
  rfl

/-- Symmetric Bernoulli(`1/2`) arrival PMF on `{0, 1}` with mean `1/2`. -/
noncomputable def witnessArr : Fin 2 → PMF ℕ :=
  fun _ ↦ PMF.ofFinset (fun n : ℕ ↦ if n = 0 ∨ n = 1 then (1 / 2 : ℝ≥0∞) else 0) {0, 1}
    (by
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp [ENNReal.inv_two_add_inv_two])
    (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      simp [hn])

@[simp]
lemma witnessArr_apply (i : Fin 2) (n : ℕ) :
    witnessArr i n = if n = 0 ∨ n = 1 then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [witnessArr, PMF.ofFinset_apply]

lemma isBoundedArrivalPMF_witnessArr : witnessDNet.IsBoundedArrivalPMF witnessArr := by
  rw [DiscreteD2DNetwork.isBoundedArrivalPMF_iff]
  intro i a ha
  rw [witnessDNet_aMaxNat] at ha
  rw [witnessArr_apply]
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  simp [h0, h1]

lemma arrivalMean_witnessArr (i : Fin 2) : witnessDNet.arrivalMean witnessArr i = 1 / 2 := by
  rw [DiscreteD2DNetwork.arrivalMean_apply, witnessDNet_aMaxNat,
    show Finset.Iic (1 : ℕ) = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp

/-- Stationary randomized policy witnessing strict interior membership for `witnessDNet` with
`w = (0, 1/4, 1/2, 1/4)`, `q 0 = 1/2`, `q 1 = 3/8`. -/
noncomputable def witnessRP : StationaryRandomizedPolicy 2 16 4 where
  w _ k :=
    match k with
    | 0 => 0
    | 1 => 1 / 4
    | 2 => 1 / 2
    | 3 => 1 / 4
  q i _ _ := if i = 0 then 1 / 2 else 3 / 8
  w_nonneg _ k := by fin_cases k <;> norm_num
  sum_w_le_one _ := by rw [Fin.sum_univ_four]; norm_num
  q_nonneg i _ _ := by fin_cases i <;> norm_num
  q_le_one i _ _ := by fin_cases i <;> norm_num

@[simp]
lemma witnessRP_w (s : Fin 16) (k : Fin 4) :
    witnessRP.w s k = match k with
      | 0 => 0
      | 1 => 1 / 4
      | 2 => 1 / 2
      | 3 => 1 / 4 := by
  rfl

@[simp]
lemma witnessRP_q (i : Fin 2) (s : Fin 16) (k : Fin 4) :
    witnessRP.q i s k = if i = 0 then 1 / 2 else 3 / 8 := by
  rfl

/-- Non-degenerate `N = 2` relay-assisted witness jointly satisfies strict interior slack
`ε = 1/16` (with `δ = 1/16`) across own-queue, relay-queue, and average-power constraints under the
uniform stationary distribution `π2`. -/
theorem witnessDNet_mem_lambdaEpsInterior :
    witnessDNet.arrivalMean witnessArr ∈
      witnessDNet.toD2DNetwork.lambdaEpsInterior (fun s ↦ (pi2 s).toReal) (1 / 16) := by
  rw [D2DNetwork.mem_lambdaEpsInterior_iff]
  refine ⟨fun i ↦ witnessDNet.arrivalMean_nonneg witnessArr i,
    fun i ↦ by rw [arrivalMean_witnessArr i]; norm_num,
    1 / 16, witnessRP, by norm_num, ?_, ?_, ?_⟩
  · intro i
    rw [arrivalMean_witnessArr i, D2DNetwork.stationaryOwnService_apply]
    fin_cases i <;>
    · simp only [pi2_toReal, Fin.sum_univ_four, witnessRP_w, witnessRP_q,
        DiscreteD2DNetwork.toD2DNetwork_rateBS, DiscreteD2DNetwork.toD2DNetwork_rateD2D,
        witnessDNet_rateBSNat, witnessDNet_rateD2DNat]
      norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    rw [D2DNetwork.stationaryRelayArrival_apply, D2DNetwork.stationaryRelayService_apply]
    fin_cases i <;>
    · simp only [pi2_toReal, Fin.sum_univ_four, witnessRP_w, witnessRP_q,
        DiscreteD2DNetwork.toD2DNetwork_rateBS, DiscreteD2DNetwork.toD2DNetwork_rateD2D,
        witnessDNet_rateBSNat, witnessDNet_rateD2DNat]
      norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    rw [D2DNetwork.stationaryPower_apply]
    fin_cases i <;>
    · simp only [pi2_toReal, Fin.sum_univ_four, D2DNetwork.totalPower_apply,
        witnessRP_w, DiscreteD2DNetwork.toD2DNetwork_powerBS,
        DiscreteD2DNetwork.toD2DNetwork_powerD2D,
        DiscreteD2DNetwork.toD2DNetwork_avgPowerLimit, witnessDNet_powerBSNat,
        witnessDNet_powerD2DNat, witnessDNet_avgPowerLimitNat]
      norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_1808_03881
