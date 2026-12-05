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

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_1808_03881.Basic

import PaperLib.Probability.MarkovChain.MixingMcDiarmid
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.Process.MarkovChain

/-!
# Finite-Horizon Markov Block Laws, Mixing Error `c(T)`, and Occupancy Discrepancy

Formalizes the finite-horizon Markov topology and arrival block distributions, transition-matrix
primitivity, Cesàro total-variation mixing error `c(T) → 0`, and empirical occupancy discrepancy
decay `E[|empStateCount T ω s₀ / T - π(s₀)|] → 0` for Soubhik Deb, Prasanna Chaporkar, and Abhay
Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
(`arXiv:1808.03881v1`), under standard Lean axioms.

## Main declarations

* `rwBlockTopologyPMF`, `rwBlockTopologyPMF_eq_markovChainLaw`, `rwBlockTopologyPMF_map_eval`,
  `sum_rwBlockTopologyPMF_mul_eval`: finite-horizon Markov topology law and marginal identities.
* `DiscreteD2DNetwork.blockArrivalSupport`, `DiscreteD2DNetwork.blockArrivalPMF`,
  `DiscreteD2DNetwork.rwBlockOutcomeSupport`, `DiscreteD2DNetwork.rwBlockOutcomePMF`: bounded
  block exogenous arrival distribution and joint block outcome distribution.
* `kernelTransitionMatrix`, `isPrimitive_kernelTransitionMatrix`, `D2DNetwork.rwMixingError`,
  `D2DNetwork.tendsto_rwMixingError`, `rwMixingDeficit`, `rwMixingDeficit_nonneg`,
  `rwMixingDeficit_le_one`, `mul_le_cesaro_transition_of_rwMixingDeficit`,
  `tendsto_rwMixingDeficit`: transition-matrix primitivity, Cesàro mixing error convergence
  `c(T) → 0`, and relative Cesàro mixing deficit `η(T) → 0`.
* `empStateCount`, `rwOccupancyError`, `tendsto_rwOccupancyError`: finite-state empirical occupancy
  discrepancy decay via Paulin's Markov chain McDiarmid inequality.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section IV, Theorem 2 (`\label{thm:RWoptimal}`, lines 319--347):
  `D2DNetwork.rwMixingError`, `D2DNetwork.tendsto_rwMixingError`, `rwMixingDeficit`,
  `tendsto_rwMixingDeficit`, `empStateCount`, `rwOccupancyError`, `tendsto_rwOccupancyError`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

private lemma sum_pmf_fintype_toReal_eq_one {α : Type*} [Fintype α] (π : PMF α) :
    ∑ s : α, (π s).toReal = 1 := by
  have h1 : ∑ s : α, π s = 1 := (tsum_fintype π).symm.trans π.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum (fun s _ ↦ π.apply_ne_top s), ENNReal.toReal_one] at h2

/-! ### 1. Finite-horizon block topology and arrival PMFs -/

private noncomputable def rwBlockTopologyWeight {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) (T : ℕ) (s0 : Fin S_card)
    (σ : Fin (T + 1) → Fin S_card) : ℝ≥0∞ :=
  (if σ 0 = s0 then 1 else 0) * ∏ t : Fin T, κS (σ t.castSucc) {σ t.succ}

private lemma sum_rwBlockTopologyWeight_eq_one {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) :
    ∑ σ : Fin (T + 1) → Fin S_card, rwBlockTopologyWeight κS T s0 σ = 1 := by
  induction T with
  | zero =>
    let e := (Equiv.funUnique (Fin 1) (Fin S_card)).symm
    rw [← Equiv.sum_comp e]
    have hterm (s : Fin S_card) :
        rwBlockTopologyWeight κS 0 s0 (e s) = if s = s0 then 1 else 0 := by
      simp [rwBlockTopologyWeight, e]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  | succ m ih =>
    let e := Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Fin S_card)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep (σ' : Fin (m + 1) → Fin S_card) (sLast : Fin S_card) :
        rwBlockTopologyWeight κS (m + 1) s0 (e (sLast, σ')) =
          rwBlockTopologyWeight κS m s0 σ' * κS (σ' (Fin.last m)) {sLast} := by
      dsimp only [rwBlockTopologyWeight]
      rw [Fin.snocEquiv_apply]
      dsimp only
      rw [Fin.snoc_apply_zero, Fin.prod_univ_castSucc]
      have hsnoc_castSucc (i : Fin (m + 1)) :
          Fin.snoc (α := fun _ : Fin (m + 2) ↦ Fin S_card) σ' sLast i.castSucc = σ' i := by
        simp
      have hsnoc_succ (t : Fin m) :
          Fin.snoc (α := fun _ : Fin (m + 2) ↦ Fin S_card) σ' sLast t.castSucc.succ =
            σ' t.succ := by
        change Fin.snoc (α := fun _ : Fin (m + 2) ↦ Fin S_card) σ' sLast t.succ.castSucc =
          σ' t.succ
        exact hsnoc_castSucc t.succ
      have hsnoc_last :
          Fin.snoc (α := fun _ : Fin (m + 2) ↦ Fin S_card) σ' sLast (Fin.last m).succ =
            sLast := by
        change Fin.snoc (α := fun _ : Fin (m + 2) ↦ Fin S_card) σ' sLast (Fin.last (m + 1)) =
          sLast
        simp
      simp_rw [hsnoc_castSucc, hsnoc_succ, hsnoc_last]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hrow (σ' : Fin (m + 1) → Fin S_card) :
        ∑ sLast : Fin S_card, κS (σ' (Fin.last m)) {sLast} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    simp_rw [hrow, mul_one]
    exact ih

/-- Finite-horizon joint distribution of the Markov topology trajectory
`σ : Fin (T + 1) → Fin S_card` started at `σ 0 = s0` with transition kernel `κS`. -/
noncomputable def rwBlockTopologyPMF {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) : PMF (Fin (T + 1) → Fin S_card) :=
  PMF.ofFintype (rwBlockTopologyWeight κS T s0) (sum_rwBlockTopologyWeight_eq_one κS T s0)

lemma rwBlockTopologyPMF_apply {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (σ : Fin (T + 1) → Fin S_card) :
    rwBlockTopologyPMF κS T s0 σ =
      (if σ 0 = s0 then 1 else 0) * ∏ t : Fin T, κS (σ t.castSucc) {σ t.succ} := by
  rw [rwBlockTopologyPMF, PMF.ofFintype_apply, rwBlockTopologyWeight]

/-- Exact equality between `rwBlockTopologyPMF` and the `(T + 1)`-prefix marginal of
`TauCeti.Probability.markovChainLaw (Measure.dirac s0) κS`. -/
theorem rwBlockTopologyPMF_eq_markovChainLaw {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (σ : Fin (T + 1) → Fin S_card) :
    rwBlockTopologyPMF κS T s0 σ =
      ((markovChainLaw (Measure.dirac s0) κS).map (fun x (i : Fin (T + 1)) ↦ x i.1)) {σ} := by
  rw [rwBlockTopologyPMF_apply,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton (ν := Measure.dirac s0)
      (κ := κS) T σ]
  congr 1
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases h : σ 0 = s0 <;> simp [h]

lemma rwBlockTopologyPMF_toMeasure_eq {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) :
    (rwBlockTopologyPMF κS T s0).toMeasure =
      (markovChainLaw (Measure.dirac s0) κS).map (fun x (i : Fin (T + 1)) ↦ x i.1) := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ),
    rwBlockTopologyPMF_eq_markovChainLaw]

/-- Coordinate marginal of `rwBlockTopologyPMF` at time `t : Fin (T + 1)` equals the `t`-step
Markov transition law `(κS ^ t.1) s0`. -/
theorem rwBlockTopologyPMF_map_eval {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (t : Fin (T + 1)) :
    (rwBlockTopologyPMF κS T s0).map (fun σ ↦ σ t) = (κS ^ t.1).toPMF s0 := by
  have hm1 : Measurable (fun σ : Fin (T + 1) → Fin S_card ↦ σ t) := measurable_of_countable _
  have hm2 : Measurable (fun x : ℕ → Fin S_card ↦ fun i : Fin (T + 1) ↦ x i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ hm1,
    rwBlockTopologyPMF_toMeasure_eq, Measure.map_map hm1 hm2]
  change (markovChainLaw (Measure.dirac s0) κS).map (fun x ↦ x t.1) =
    ((κS ^ t.1).toPMF s0).toMeasure
  rw [Measure.markovChainLaw_map_eval, Kernel.toPMF_toMeasure]
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton s) (κS ^ t.1).aemeasurable,
    lintegral_dirac' _ ((κS ^ t.1).measurable_coe (measurableSet_singleton s))]

lemma rwBlockTopologyPMF_eval_singleton {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (t : Fin (T + 1)) (s : Fin S_card) :
    ((rwBlockTopologyPMF κS T s0).map (fun σ ↦ σ t)) s = (κS ^ t.1) s0 {s} := by
  rw [rwBlockTopologyPMF_map_eval, Kernel.toPMF_apply]

/-- Marginal expectation identity for `f (σ t)` under `rwBlockTopologyPMF κS T s0`. -/
theorem sum_rwBlockTopologyPMF_mul_eval {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (t : Fin (T + 1)) (f : Fin S_card → ℝ) :
    ∑ σ : Fin (T + 1) → Fin S_card, (rwBlockTopologyPMF κS T s0 σ).toReal * f (σ t) =
      ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal * f s := by
  classical
  have hmarg (s : Fin S_card) :
      ((κS ^ t.1) s0 {s}).toReal =
        ∑ σ : Fin (T + 1) → Fin S_card,
          if s = σ t then (rwBlockTopologyPMF κS T s0 σ).toReal else 0 := by
    rw [← rwBlockTopologyPMF_eval_singleton κS T s0 t s, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> simp
    · intro σ _
      split_ifs <;> simp [(rwBlockTopologyPMF κS T s0).apply_ne_top σ]
  simp_rw [hmarg, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsingle : (∑ s : Fin S_card,
      (if s = σ t then (rwBlockTopologyPMF κS T s0 σ).toReal else 0) * f s) =
      (rwBlockTopologyPMF κS T s0 σ).toReal * f (σ t) := by
    refine (Finset.sum_eq_single (σ t) (fun s _ hs ↦ by simp [hs]) (by simp)).trans ?_
    simp
  exact hsingle.symm

section BlockArrivals

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- Finite support cube of `T`-slot exogenous arrival blocks `Fin T → Fin N → ℕ`. -/
def DiscreteD2DNetwork.blockArrivalSupport (T : ℕ) : Finset (Fin T → Fin N → ℕ) :=
  Fintype.piFinset fun _ : Fin T ↦ dnet.jointArrivalBox

lemma DiscreteD2DNetwork.mem_blockArrivalSupport_iff {T : ℕ} (a : Fin T → Fin N → ℕ) :
    a ∈ dnet.blockArrivalSupport T ↔ ∀ t : Fin T, a t ∈ dnet.jointArrivalBox := by
  simp [blockArrivalSupport, Fintype.mem_piFinset]

private lemma sum_jointArrivalBox_ennreal_eq_one (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ a ∈ dnet.jointArrivalBox, dnet.jointArrivalPMF arr harr a = 1 := by
  have hts := (dnet.jointArrivalPMF arr harr).tsum_coe
  rwa [tsum_eq_sum (s := dnet.jointArrivalBox) fun a ha ↦ by
    simp [dnet.jointArrivalPMF_apply, ha]] at hts

/-- Independent product distribution over `T`-slot bounded exogenous arrival blocks. -/
noncomputable def DiscreteD2DNetwork.blockArrivalPMF (T : ℕ) (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) : PMF (Fin T → Fin N → ℕ) :=
  PMF.ofFinset
    (fun a ↦ if a ∈ dnet.blockArrivalSupport T then
      ∏ t : Fin T, dnet.jointArrivalPMF arr harr (a t) else 0)
    (dnet.blockArrivalSupport T)
    (by
      have h1 : (∑ a ∈ dnet.blockArrivalSupport T,
          if a ∈ dnet.blockArrivalSupport T then
            ∏ t : Fin T, dnet.jointArrivalPMF arr harr (a t) else 0) =
          ∑ a ∈ dnet.blockArrivalSupport T, ∏ t : Fin T, dnet.jointArrivalPMF arr harr (a t) :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [h1, blockArrivalSupport,
        ← Finset.prod_univ_sum (t := fun _ : Fin T ↦ dnet.jointArrivalBox)
          (f := fun _ x ↦ dnet.jointArrivalPMF arr harr x)]
      exact Finset.prod_eq_one fun _ _ ↦ sum_jointArrivalBox_ennreal_eq_one dnet arr harr)
    (fun a ha ↦ by simp [ha])

lemma DiscreteD2DNetwork.blockArrivalPMF_apply (T : ℕ) (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) (a : Fin T → Fin N → ℕ) :
    dnet.blockArrivalPMF T arr harr a =
      if a ∈ dnet.blockArrivalSupport T then
        ∏ t : Fin T, dnet.jointArrivalPMF arr harr (a t) else 0 := by
  simp [blockArrivalPMF]

lemma DiscreteD2DNetwork.blockArrivalPMF_eq_zero_of_notMem (T : ℕ) (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) :
    ∀ a ∉ dnet.blockArrivalSupport T, dnet.blockArrivalPMF T arr harr a = 0 := by
  intro a ha
  simp [blockArrivalPMF_apply, ha]

lemma DiscreteD2DNetwork.blockArrivalPMF_toReal_of_mem {T : ℕ} (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) {a : Fin T → Fin N → ℕ}
    (ha : a ∈ dnet.blockArrivalSupport T) :
    (dnet.blockArrivalPMF T arr harr a).toReal =
      ∏ t : Fin T, (dnet.jointArrivalPMF arr harr (a t)).toReal := by
  simp [blockArrivalPMF_apply, ha, ENNReal.toReal_prod]

lemma DiscreteD2DNetwork.sum_blockArrivalSupport_toReal_eq_one (T : ℕ) (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ a ∈ dnet.blockArrivalSupport T, (dnet.blockArrivalPMF T arr harr a).toReal = 1 := by
  have h1 : (∑ a ∈ dnet.blockArrivalSupport T, (dnet.blockArrivalPMF T arr harr a).toReal) =
      ∑ a ∈ dnet.blockArrivalSupport T,
        ∏ t : Fin T, (dnet.jointArrivalPMF arr harr (a t)).toReal :=
    Finset.sum_congr rfl fun a ha ↦ dnet.blockArrivalPMF_toReal_of_mem arr harr ha
  rw [h1, blockArrivalSupport,
    ← Finset.prod_univ_sum (t := fun _ : Fin T ↦ dnet.jointArrivalBox)
      (f := fun _ x ↦ (dnet.jointArrivalPMF arr harr x).toReal)]
  exact Finset.prod_eq_one fun _ _ ↦ dnet.sum_jointArrivalBox_toReal_eq_one harr

/-- Slot-`t₀` arrival expectation identity under `blockArrivalPMF`. -/
theorem DiscreteD2DNetwork.sum_blockArrivalSupport_mul_coord_eq_arrivalMean {T : ℕ}
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (t₀ : Fin T) (i₀ : Fin N) :
    ∑ a ∈ dnet.blockArrivalSupport T,
        (dnet.blockArrivalPMF T arr harr a).toReal * (a t₀ i₀ : ℝ) =
      dnet.arrivalMean arr i₀ := by
  classical
  let w : (Fin N → ℕ) → ℝ := fun x ↦ (dnet.jointArrivalPMF arr harr x).toReal
  have hw_sum : ∑ x ∈ dnet.jointArrivalBox, w x = 1 := dnet.sum_jointArrivalBox_toReal_eq_one harr
  have h1 :
      (∑ a ∈ dnet.blockArrivalSupport T,
        (dnet.blockArrivalPMF T arr harr a).toReal * (a t₀ i₀ : ℝ)) =
      ∑ a ∈ dnet.blockArrivalSupport T,
        ∏ t : Fin T, (if t = t₀ then w (a t) * (a t i₀ : ℝ) else w (a t)) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [dnet.blockArrivalPMF_toReal_of_mem arr harr ha,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
      simp only [↓reduceIte]
      have hp : (∏ t ∈ Finset.univ.erase t₀,
          if t = t₀ then w (a t) * (a t i₀ : ℝ) else w (a t)) =
          ∏ t ∈ Finset.univ.erase t₀, w (a t) :=
        Finset.prod_congr rfl fun t ht ↦ by simp [Finset.ne_of_mem_erase ht]
      rw [hp]; dsimp [w]; ring
  rw [h1, blockArrivalSupport,
    ← Finset.prod_univ_sum (t := fun _ : Fin T ↦ dnet.jointArrivalBox)
      (f := fun t x ↦ if t = t₀ then w x * (x i₀ : ℝ) else w x),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  have hrest : (∏ t ∈ Finset.univ.erase t₀,
      ∑ x ∈ dnet.jointArrivalBox, if t = t₀ then w x * (x i₀ : ℝ) else w x) = 1 :=
    Finset.prod_eq_one fun t ht ↦ by simpa [Finset.ne_of_mem_erase ht] using hw_sum
  rw [hrest, one_mul]
  simpa [w] using dnet.sum_jointArrivalBox_mul_coord_eq_arrivalMean harr i₀

/-- Finite support box of joint Markov-topology and bounded-arrival block outcomes. -/
def DiscreteD2DNetwork.rwBlockOutcomeSupport (T : ℕ) :
    Finset ((Fin (T + 1) → Fin S_card) × (Fin T → Fin N → ℕ)) :=
  Finset.univ ×ˢ dnet.blockArrivalSupport T

lemma DiscreteD2DNetwork.rwBlockOutcomeSupport_def (T : ℕ) :
    dnet.rwBlockOutcomeSupport T = Finset.univ ×ˢ dnet.blockArrivalSupport T := by
  rfl

lemma DiscreteD2DNetwork.mem_rwBlockOutcomeSupport_iff {T : ℕ}
    (σa : (Fin (T + 1) → Fin S_card) × (Fin T → Fin N → ℕ)) :
    σa ∈ dnet.rwBlockOutcomeSupport T ↔ σa.2 ∈ dnet.blockArrivalSupport T := by
  simp [rwBlockOutcomeSupport]

/-- Joint `T`-step block outcome distribution combining Markov topology `rwBlockTopologyPMF κS T s0`
and independent bounded arrivals `dnet.blockArrivalPMF T arr harr`. -/
noncomputable def DiscreteD2DNetwork.rwBlockOutcomePMF
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    PMF ((Fin (T + 1) → Fin S_card) × (Fin T → Fin N → ℕ)) :=
  PMF.bind (rwBlockTopologyPMF κS T s0) fun σ ↦
    (dnet.blockArrivalPMF T arr harr).map (fun a ↦ (σ, a))

@[simp]
lemma DiscreteD2DNetwork.rwBlockOutcomePMF_apply
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (σ : Fin (T + 1) → Fin S_card) (a : Fin T → Fin N → ℕ) :
    dnet.rwBlockOutcomePMF κS T s0 arr harr (σ, a) =
      rwBlockTopologyPMF κS T s0 σ * dnet.blockArrivalPMF T arr harr a := by
  rw [rwBlockOutcomePMF, PMF.bind_apply, tsum_fintype]
  have hterm (σ' : Fin (T + 1) → Fin S_card) :
      ((dnet.blockArrivalPMF T arr harr).map (fun a' ↦ (σ', a'))) (σ, a) =
        if σ' = σ then dnet.blockArrivalPMF T arr harr a else 0 := by
    rw [PMF.map_apply]
    by_cases h : σ' = σ
    · subst h
      simp only [↓reduceIte]
      rw [tsum_eq_single a]
      · simp
      · intro a' ha'; simp [ha'.symm]
    · simp only [h, ↓reduceIte]
      exact tsum_eq_zero_iff.mpr fun a' ↦ by simp [Ne.symm h]
  simp_rw [hterm]
  simp

lemma DiscreteD2DNetwork.rwBlockOutcomePMF_eq_zero_of_notMem
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∀ σa ∉ dnet.rwBlockOutcomeSupport T,
      dnet.rwBlockOutcomePMF κS T s0 arr harr σa = 0 := by
  rintro ⟨σ, a⟩ hmem
  rw [dnet.rwBlockOutcomePMF_apply]
  have ha : a ∉ dnet.blockArrivalSupport T := by
    simpa [rwBlockOutcomeSupport] using hmem
  rw [dnet.blockArrivalPMF_eq_zero_of_notMem T arr harr a ha, mul_zero]

lemma DiscreteD2DNetwork.sum_rwBlockOutcomeSupport_toReal_eq_one
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (s0 : Fin S_card) (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
      (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal = 1 := by
  rw [rwBlockOutcomeSupport, Finset.sum_product]
  simp_rw [dnet.rwBlockOutcomePMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
    dnet.sum_blockArrivalSupport_toReal_eq_one T arr harr, mul_one,
    sum_pmf_fintype_toReal_eq_one]

end BlockArrivals

/-! ### 2. Markov mixing matrix, Cesàro mixing error `c(T)`, and occupancy discrepancy -/

/-- Real-valued transition matrix `κS.toMatrix.map NNReal.toReal` of a kernel on `Fin S_card`. -/
noncomputable def kernelTransitionMatrix {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) : Matrix (Fin S_card) (Fin S_card) ℝ :=
  κS.toMatrix.map NNReal.toReal

lemma kernelTransitionMatrix_def {S_card : ℕ} (κS : Kernel (Fin S_card) (Fin S_card)) :
    kernelTransitionMatrix κS = κS.toMatrix.map NNReal.toReal := by
  rfl

@[simp]
lemma kernelTransitionMatrix_apply {S_card : ℕ} (κS : Kernel (Fin S_card) (Fin S_card))
    (s₀ s : Fin S_card) :
    kernelTransitionMatrix κS s₀ s = (κS.toMatrix s₀ s : ℝ) := by
  rfl

lemma kernelTransitionMatrix_apply_eq_toReal {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) (s₀ s : Fin S_card) :
    kernelTransitionMatrix κS s₀ s = (κS s₀ {s}).toReal := by
  rw [kernelTransitionMatrix_apply, Kernel.toMatrix_apply]
  rfl

lemma isStochasticMatrix_kernelTransitionMatrix {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] :
    IsStochasticMatrix (kernelTransitionMatrix κS) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s₀ s ↦ NNReal.coe_nonneg _, fun s₀ ↦ ?_⟩
  simp_rw [kernelTransitionMatrix_apply_eq_toReal]
  rw [← ENNReal.toReal_sum (fun s _ ↦ measure_ne_top (κS s₀) {s}),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

lemma isStationaryMeasure_kernelTransitionMatrix {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (π : PMF (Fin S_card)) (hinv : κS.Invariant π.toMeasure) :
    IsStationaryMeasure (kernelTransitionMatrix κS) (fun s ↦ (π s).toReal) := by
  have hvec := (Kernel.invariant_iff_vecMul κS π.toMeasure).mp hinv
  rw [isStationaryMeasure_iff]
  ext s
  have hs := congrFun hvec s
  have hsR := congrArg NNReal.toReal hs
  simp only [Matrix.vecMul, dotProduct,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hsR
  rw [NNReal.coe_sum] at hsR
  have hpi : ∀ a : Fin S_card, ((π a).toNNReal : ℝ) = (π a).toReal := fun _ ↦ rfl
  simp_rw [NNReal.coe_mul, hpi] at hsR
  exact hsR

lemma kernelTransitionMatrix_pow_apply {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (t : ℕ) (s₀ s : Fin S_card) :
    ((kernelTransitionMatrix κS) ^ t) s₀ s = ((κS ^ t) s₀ {s}).toReal := by
  have hmap : kernelTransitionMatrix κS = κS.toMatrix.map NNReal.toRealHom := rfl
  rw [hmap, ← Matrix.map_pow, ← Kernel.toMatrix_pow, Matrix.map_apply,
    NNReal.coe_toRealHom, Kernel.toMatrix_apply]
  rfl

/-- An irreducible aperiodic Markov kernel on `Fin S_card` has a primitive transition matrix. -/
theorem isPrimitive_kernelTransitionMatrix {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (hirr : Kernel.IsIrreducible Measure.count κS) (hap : κS.IsAperiodic) :
    (kernelTransitionMatrix κS).IsPrimitive := by
  refine ⟨(isStochasticMatrix_kernelTransitionMatrix κS).nonneg, ?_⟩
  have hev : ∀ p : Fin S_card × Fin S_card, ∀ᶠ k in atTop, 0 < (κS ^ k) p.1 {p.2} :=
    fun p ↦ hap.eventually_pos_pow_apply_singleton p.1 p.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_all.mpr hev)
  refine ⟨max N₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun i j ↦ ?_⟩
  rw [kernelTransitionMatrix_pow_apply]
  have hpos : 0 < (κS ^ max N₀ 1) i {j} := hN₀ (max N₀ 1) (le_max_left _ _) (i, j)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Cesàro total-variation mixing error `c(T) = μ_max * T⁻¹ ∑_{t < T} d_TV_max(P^t, π)`
controlling the `T`-step random-walk stability margin in Theorem 2. -/
noncomputable def D2DNetwork.rwMixingError {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ) : ℝ :=
  net.muMax * ((T : ℝ)⁻¹ *
    ∑ t ∈ Finset.range T, (kernelTransitionMatrix κS).maxTvDist (fun s ↦ (π s).toReal) t)

lemma D2DNetwork.rwMixingError_def {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ) :
    net.rwMixingError κS π T = net.muMax * ((T : ℝ)⁻¹ *
      ∑ t ∈ Finset.range T, (kernelTransitionMatrix κS).maxTvDist (fun s ↦ (π s).toReal) t) := by
  rfl

lemma D2DNetwork.rwMixingError_nonneg {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ) :
    0 ≤ net.rwMixingError κS π T := by
  rw [rwMixingError_def]
  exact mul_nonneg net.muMax_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ Matrix.maxTvDist_nonneg _ _ t))

/-- Cesàro convergence `c(T) → 0` as `T → ∞` for any irreducible, aperiodic Markov topology
kernel `κS` with stationary distribution `π`. -/
theorem D2DNetwork.tendsto_rwMixingError {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (hirr : Kernel.IsIrreducible Measure.count κS) (hap : κS.IsAperiodic)
    (π : PMF (Fin S_card)) (hinv : κS.Invariant π.toMeasure) :
    Tendsto (net.rwMixingError κS π) atTop (𝓝 0) := by
  let P := kernelTransitionMatrix κS
  let πReal : Fin S_card → ℝ := fun s ↦ (π s).toReal
  have hP : IsStochasticMatrix P := isStochasticMatrix_kernelTransitionMatrix κS
  have hPrim : P.IsPrimitive := isPrimitive_kernelTransitionMatrix κS hirr hap
  have hstat : IsStationaryMeasure P πReal := isStationaryMeasure_kernelTransitionMatrix κS π hinv
  have hπ_prob : IsProbDist πReal := π.isProbDist_toProbDist
  have hmax : Tendsto (fun t ↦ P.maxTvDist πReal t) atTop (𝓝 0) :=
    hPrim.tendsto_maxTvDist hP hstat hπ_prob
  have hces : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t)
      atTop (𝓝 0) :=
    hmax.cesaro
  have hfun : net.rwMixingError κS π = fun T : ℕ ↦ net.muMax *
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t) :=
    funext fun _ ↦ rfl
  rw [hfun]
  simpa using (tendsto_const_nhds (x := net.muMax)).mul hces

/-- Uniform worst-case relative Cesàro transition deficit `η(T)` comparing `T⁻¹ ∑_{t < T} P^t`
against stationary weights `(π s).toReal` on `Fin S_card`. -/
noncomputable def rwMixingDeficit {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ) : ℝ :=
  if hS : 0 < S_card then
    (Finset.univ : Finset (Fin S_card × Fin S_card)).sup'
      ⟨(⟨0, hS⟩, ⟨0, hS⟩), Finset.mem_univ _⟩
      fun p ↦ if (π p.2).toReal = 0 then 0 else
        max 0 (1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) /
          (π p.2).toReal)
  else 0

lemma rwMixingDeficit_nonneg {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ) :
    0 ≤ rwMixingDeficit κS π T := by
  rw [rwMixingDeficit]
  split_ifs with hS
  · refine le_trans ?_ (Finset.le_sup' (s := (Finset.univ : Finset (Fin S_card × Fin S_card)))
      (f := fun p ↦ if (π p.2).toReal = 0 then 0 else
        max 0 (1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) /
          (π p.2).toReal))
      (Finset.mem_univ (⟨0, hS⟩, ⟨0, hS⟩)))
    split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  · exact le_rfl

lemma rwMixingDeficit_le_one {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ) :
    rwMixingDeficit κS π T ≤ 1 := by
  rw [rwMixingDeficit]
  split_ifs with hS
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    split_ifs with hp
    · exact zero_le_one
    · have hpi_pos : 0 < (π p.2).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have havg_nn : 0 ≤ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) /
          (π p.2).toReal :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) hpi_pos.le
      exact max_le zero_le_one (sub_le_self _ havg_nn)
  · exact zero_le_one

/-- Pointwise multiplicative Cesàro transition lower bound in terms of `rwMixingDeficit`. -/
lemma mul_le_cesaro_transition_of_rwMixingDeficit {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) (π : PMF (Fin S_card)) (T : ℕ)
    (s₀ s : Fin S_card) :
    (1 - rwMixingDeficit κS π T) * (π s).toReal ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal := by
  have havg_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  by_cases hp : (π s).toReal = 0
  · simpa [hp] using havg_nn
  · have hS : 0 < S_card := Fin.pos s
    have hpi_pos : 0 < (π s).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hsup : max 0 (1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal) /
        (π s).toReal) ≤ rwMixingDeficit κS π T := by
      rw [rwMixingDeficit, dite_eq_left hS]
      simpa [hp] using Finset.le_sup'
        (s := (Finset.univ : Finset (Fin S_card × Fin S_card)))
        (f := fun p ↦ if (π p.2).toReal = 0 then 0 else
          max 0 (1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) /
            (π p.2).toReal))
        (Finset.mem_univ (s₀, s))
    have h1 : 1 - rwMixingDeficit κS π T ≤
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal) / (π s).toReal := by
      linarith [le_max_right (0 : ℝ)
        (1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal) / (π s).toReal)]
    calc (1 - rwMixingDeficit κS π T) * (π s).toReal
        ≤ (((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal) / (π s).toReal) *
            (π s).toReal := mul_le_mul_of_nonneg_right h1 hpi_pos.le
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s₀ {s}).toReal :=
          div_mul_cancel₀ _ hpi_pos.ne'

/-- Relative Cesàro mixing deficit `rwMixingDeficit κS π T` vanishes as `T → ∞` for any
irreducible, aperiodic Markov kernel `κS` with stationary distribution `π`. -/
theorem tendsto_rwMixingDeficit {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (hirr : Kernel.IsIrreducible Measure.count κS) (hap : κS.IsAperiodic)
    (π : PMF (Fin S_card)) (hinv : κS.Invariant π.toMeasure) :
    Tendsto (rwMixingDeficit κS π) atTop (𝓝 0) := by
  let P := kernelTransitionMatrix κS
  let πReal : Fin S_card → ℝ := fun s ↦ (π s).toReal
  have hP : IsStochasticMatrix P := isStochasticMatrix_kernelTransitionMatrix κS
  have hPrim : P.IsPrimitive := isPrimitive_kernelTransitionMatrix κS hirr hap
  have hstat : IsStationaryMeasure P πReal := isStationaryMeasure_kernelTransitionMatrix κS π hinv
  have hπ_prob : IsProbDist πReal := π.isProbDist_toProbDist
  obtain ⟨s_pos, hs_pos⟩ := π.support_nonempty
  have hS : 0 < S_card := Fin.pos s_pos
  have hπ_pos_all : ∀ s : Fin S_card, 0 < πReal s := by
    rcases hPrim with ⟨-, N₁, -, hN₁⟩
    have hstatN := hstat.pow N₁
    rw [isStationaryMeasure_iff] at hstatN
    have hπs0 : 0 < πReal s_pos := ENNReal.toReal_pos hs_pos (π.apply_ne_top s_pos)
    intro s
    have heq : πReal s = ∑ x : Fin S_card, πReal x * (P ^ N₁) x s := by
      simpa [Matrix.vecMul, dotProduct] using (congrFun hstatN s).symm
    rw [heq]
    refine lt_of_lt_of_le (mul_pos hπs0 (hN₁ s_pos s)) ?_
    exact Finset.single_le_sum
      (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_of_lt (hN₁ x s)))
      (Finset.mem_univ s_pos)
  let p_min : ℝ := (Finset.univ : Finset (Fin S_card)).inf' ⟨s_pos, Finset.mem_univ _⟩ πReal
  have hp_min_pos : 0 < p_min := by
    obtain ⟨s_min, -, hs_min⟩ := Finset.exists_mem_eq_inf'
      (⟨s_pos, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin S_card)).Nonempty) πReal
    dsimp only [p_min]
    rw [hs_min]
    exact hπ_pos_all s_min
  have hp_min_le : ∀ s : Fin S_card, p_min ≤ πReal s :=
    fun s ↦ Finset.inf'_le πReal (Finset.mem_univ s)
  have hmax : Tendsto (fun t ↦ P.maxTvDist πReal t) atTop (𝓝 0) :=
    hPrim.tendsto_maxTvDist hP hstat hπ_prob
  have hces : Tendsto (fun T : ℕ ↦
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t) / p_min) atTop (𝓝 0) := by
    simpa using hmax.cesaro.div_const p_min
  have hle_ev : ∀ᶠ T : ℕ in atTop, rwMixingDeficit κS π T ≤
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t) / p_min := by
    refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hces_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t :=
      mul_nonneg (inv_nonneg.mpr hTr.le)
        (Finset.sum_nonneg fun _ _ ↦ Matrix.maxTvDist_nonneg _ _ _)
    rw [rwMixingDeficit, dite_eq_left hS]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hπp_ne : πReal p.2 ≠ 0 := (hπ_pos_all p.2).ne'
    change (if πReal p.2 = 0 then 0 else
      max 0 (1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) /
        πReal p.2)) ≤ _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hπp_ne]
    refine max_le (div_nonneg hces_nn hp_min_pos.le) ?_
    have hpt (t : ℕ) : πReal p.2 - ((κS ^ t) p.1 {p.2}).toReal ≤ P.maxTvDist πReal t := by
      let ν₀ : Fin S_card → ℝ := Pi.single p.1 (1 : ℝ)
      have hν_eq : (ν₀ ᵥ* (P ^ t)) p.2 = ((κS ^ t) p.1 {p.2}).toReal := by
        simp [ν₀, P, Matrix.vecMul, dotProduct, Pi.single_apply,
          kernelTransitionMatrix_pow_apply κS t p.1 p.2]
      have hsum_eq : ∑ x : Fin S_card, (ν₀ ᵥ* (P ^ t)) x = ∑ x : Fin S_card, πReal x := by
        rw [((hP.pow t).vecMul_isProbDist (isProbDist_pi_single p.1)).sum_eq_one,
          hπ_prob.sum_eq_one]
      have habs := abs_sum_sub_le_tvDistVec hsum_eq {p.2}
      simp only [Finset.sum_singleton] at habs
      rw [hν_eq] at habs
      have hle := habs.trans
        (Matrix.tvDistVec_vecMul_pow_le_maxTvDist P πReal t (isProbDist_pi_single p.1))
      linarith [(abs_le.mp hle).1]
    have havg_sub : πReal p.2 - (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t := by
      have hsum_diff :
          (∑ t ∈ Finset.range T, (πReal p.2 - ((κS ^ t) p.1 {p.2}).toReal)) ≤
            ∑ t ∈ Finset.range T, P.maxTvDist πReal t :=
        Finset.sum_le_sum fun t _ ↦ hpt t
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_diff
      have hmul := mul_le_mul_of_nonneg_left hsum_diff (inv_nonneg.mpr hTr.le)
      rwa [mul_sub, ← mul_assoc, inv_mul_cancel₀ hTr.ne', one_mul] at hmul
    calc 1 - ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) / πReal p.2
        = (πReal p.2 - (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) p.1 {p.2}).toReal) /
            πReal p.2 := by rw [one_sub_div hπp_ne]
      _ ≤ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t) / πReal p.2 :=
          div_le_div_of_nonneg_right havg_sub (hπ_pos_all p.2).le
      _ ≤ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.maxTvDist πReal t) / p_min :=
          div_le_div_of_nonneg_left hces_nn hp_min_pos (hp_min_le p.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hces
    (Eventually.of_forall fun T ↦ rwMixingDeficit_nonneg κS π T) hle_ev

/-- Empirical occupancy count of state `s₀` over the first `T` slots of trajectory `ω`. -/
def empStateCount {S_card : ℕ} (T : ℕ) (ω : ℕ → Fin S_card) (s₀ : Fin S_card) : ℝ :=
  ∑ t ∈ Finset.range T, if ω t = s₀ then (1 : ℝ) else 0

lemma empStateCount_def {S_card : ℕ} (T : ℕ) (ω : ℕ → Fin S_card) (s₀ : Fin S_card) :
    empStateCount T ω s₀ = ∑ t ∈ Finset.range T, if ω t = s₀ then (1 : ℝ) else 0 := by
  rfl

/-- Expected `L¹` discrepancy `E[|T⁻¹ empStateCount T ω s₀ - π(s₀)|]` under the Markov chain
law started from `μ₀`. -/
noncomputable def rwOccupancyError {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (π : PMF (Fin S_card)) (μ₀ : Measure (Fin S_card)) (s₀ : Fin S_card) (T : ℕ) : ℝ :=
  ∫ ω, |(T : ℝ)⁻¹ * empStateCount T ω s₀ - (π s₀).toReal| ∂(markovChainLaw μ₀ κS)

lemma rwOccupancyError_def {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (π : PMF (Fin S_card)) (μ₀ : Measure (Fin S_card)) (s₀ : Fin S_card) (T : ℕ) :
    rwOccupancyError κS π μ₀ s₀ T =
      ∫ ω, |(T : ℝ)⁻¹ * empStateCount T ω s₀ - (π s₀).toReal| ∂(markovChainLaw μ₀ κS) := by
  rfl

private lemma comp_pow_apply_singleton_eq_vecMul {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (μ₀ : Measure (Fin S_card)) [IsProbabilityMeasure μ₀] (t : ℕ) (s₀ : Fin S_card) :
    (((κS ^ t) ∘ₘ μ₀) {s₀}).toReal =
      ((fun s : Fin S_card ↦ (μ₀ {s}).toReal) ᵥ* (kernelTransitionMatrix κS ^ t)) s₀ := by
  have h := congrArg NNReal.toReal
    (Kernel.comp_apply_singleton_eq_vecMul (κS ^ t) μ₀ s₀)
  simp only [Matrix.vecMul, dotProduct] at h ⊢
  rw [NNReal.coe_sum] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun s _ ↦ ?_))
  · rfl
  · rw [NNReal.coe_mul, kernelTransitionMatrix_pow_apply, Kernel.toMatrix_apply]
    rfl

private lemma isProbDist_measureReal_singleton {S_card : ℕ} (μ₀ : Measure (Fin S_card))
    [IsProbabilityMeasure μ₀] : IsProbDist (fun s : Fin S_card ↦ (μ₀ {s}).toReal) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [← ENNReal.toReal_sum (fun s _ ↦ measure_ne_top μ₀ {s}),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

/-- Vanishing empirical-occupancy discrepancy `E[|empStateCount T ω s₀ / T - π(s₀)|] → 0`
as `T → ∞` via Paulin's Markov chain McDiarmid inequality and Cesàro mixing convergence. -/
theorem tendsto_rwOccupancyError {S_card : ℕ}
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (hirr : Kernel.IsIrreducible Measure.count κS) (hap : κS.IsAperiodic)
    (π : PMF (Fin S_card)) (hinv : κS.Invariant π.toMeasure)
    (μ₀ : Measure (Fin S_card)) [IsProbabilityMeasure μ₀] (s₀ : Fin S_card) :
    Tendsto (rwOccupancyError κS π μ₀ s₀) atTop (𝓝 0) := by
  have : Nonempty (Fin S_card) := ⟨π.support_nonempty.choose⟩
  let P_law := markovChainLaw μ₀ κS
  let A := kernelTransitionMatrix κS
  let πReal : Fin S_card → ℝ := fun s ↦ (π s).toReal
  have hA : IsStochasticMatrix A := isStochasticMatrix_kernelTransitionMatrix κS
  have hPrim : A.IsPrimitive := isPrimitive_kernelTransitionMatrix κS hirr hap
  have hstat : IsStationaryMeasure A πReal := isStationaryMeasure_kernelTransitionMatrix κS π hinv
  have hπ_prob : IsProbDist πReal := π.isProbDist_toProbDist
  have hmax : Tendsto (fun t ↦ A.maxTvDist πReal t) atTop (𝓝 0) :=
    hPrim.tendsto_maxTvDist hA hstat hπ_prob
  have hces : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, A.maxTvDist πReal t)
      atTop (𝓝 0) := hmax.cesaro
  have hmix : ∃ t₀ : ℕ, 0 < t₀ ∧ pairwiseMixingDist A t₀ < 1 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmax (1 / 4) (by norm_num)
    let t₀ := max N₀ 1
    have hlt : A.maxTvDist πReal t₀ < 1 / 4 := by
      simpa [Real.dist_eq, abs_of_nonneg (Matrix.maxTvDist_nonneg A πReal t₀)] using
        hN₀ t₀ (le_max_left _ _)
    have hm1 : mixingDist A πReal t₀ ≤ 1 / 4 := by
      rw [mixingDist_le_iff (by norm_num)]
      intro x
      have hsup := Matrix.maxTvDist_eq_sup' (P := A) (π := πReal) (t := t₀)
      have hle : tvDistVec ((A ^ t₀) x) πReal ≤ A.maxTvDist πReal t₀ := by
        rw [hsup]
        exact Finset.le_sup' (f := fun y ↦ tvDistVec ((A ^ t₀) y) πReal) (Finset.mem_univ x)
      exact hle.trans hlt.le
    exact ⟨t₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
      (pairwiseMixingDist_le_two_mul_mixingDist A πReal t₀).trans_lt (by linarith)⟩
  have hpaulin : 0 < paulinMixingConst A :=
    lt_of_lt_of_le (by norm_num) (four_le_paulinMixingConst hmix)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hterm2_ev : ∀ᶠ T : ℕ in atTop,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, A.maxTvDist πReal t < η / 3 := by
    obtain ⟨(N₂ : ℕ), hN₂⟩ := Metric.tendsto_atTop.mp hces (η / 3) (by positivity)
    refine eventually_atTop.mpr ⟨N₂, fun (T : ℕ) hT ↦ ?_⟩
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, A.maxTvDist πReal t :=
      Finset.sum_nonneg fun _ _ ↦ Matrix.maxTvDist_nonneg _ _ _
    simpa [Real.dist_eq, abs_of_nonneg hsum_nn] using hN₂ T hT
  let rate : ℝ := 2 * (η / 3) ^ 2 / paulinMixingConst A
  have hrate : 0 < rate := by positivity
  have hexp_lim : Tendsto (fun T : ℕ ↦ 2 * Real.exp (-rate * (T : ℝ))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun T : ℕ ↦ -rate * (T : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp hbot)
  have hexp_ev : ∀ᶠ T : ℕ in atTop, 2 * Real.exp (-rate * (T : ℝ)) < η / 3 := by
    obtain ⟨(N₁ : ℕ), hN₁⟩ := Metric.tendsto_atTop.mp hexp_lim (η / 3) (by positivity)
    refine eventually_atTop.mpr ⟨N₁, fun (T : ℕ) hT ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)] using hN₁ T hT
  obtain ⟨(N₀ : ℕ), hN₀⟩ := eventually_atTop.mp (hterm2_ev.and hexp_ev)
  refine ⟨max N₀ 1, fun (T : ℕ) hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hT)
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  obtain ⟨hterm2_lt, hexp_lt⟩ := hN₀ T (le_trans (le_max_left _ _) hT)
  have hnn_err : 0 ≤ rwOccupancyError κS π μ₀ s₀ T :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_err]
  let fT : (Fin T → Fin S_card) → ℝ :=
    fun x ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, if x t = s₀ then (1 : ℝ) else 0
  let ET : ℝ := ∫ ω', fT (fun t : Fin T ↦ ω' t.1) ∂P_law
  have hfT_eq (ω : ℕ → Fin S_card) :
      fT (fun t : Fin T ↦ ω t.1) = (T : ℝ)⁻¹ * empStateCount T ω s₀ := by
    dsimp only [fT]
    rw [empStateCount_def, ← Fin.sum_univ_eq_sum_range]
  have hfT_bdd (x : Fin T → Fin S_card) : 0 ≤ fT x ∧ fT x ≤ 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hTr.le)
      (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num), ?_⟩
    rw [show fT x = (T : ℝ)⁻¹ * ∑ t : Fin T, if x t = s₀ then (1 : ℝ) else 0 from rfl,
      inv_mul_le_iff₀ hTr, mul_one]
    calc ∑ t : Fin T, (if x t = s₀ then (1 : ℝ) else 0)
        ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
      _ = (T : ℝ) := by simp
  have hfT_meas : Measurable (fun ω : ℕ → Fin S_card ↦ fT (fun t : Fin T ↦ ω t.1)) :=
    (Measurable.of_discrete (f := fT)).comp
      (measurable_pi_iff.mpr fun t : Fin T ↦ measurable_pi_apply t.1)
  have hfT_int : Integrable (fun ω : ℕ → Fin S_card ↦ fT (fun t : Fin T ↦ ω t.1)) P_law :=
    Integrable.of_bound hfT_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfT_bdd _).1]; exact (hfT_bdd _).2)
  let gT : (ℕ → Fin S_card) → ℝ := fun ω ↦ |fT (fun t : Fin T ↦ ω t.1) - ET|
  have hET_bdd : 0 ≤ ET ∧ ET ≤ 1 := by
    refine ⟨integral_nonneg fun ω ↦ (hfT_bdd _).1, ?_⟩
    calc ET ≤ ∫ _ω : ℕ → Fin S_card, (1 : ℝ) ∂P_law :=
          integral_mono hfT_int (integrable_const 1) fun ω ↦ (hfT_bdd _).2
      _ = 1 := by simp [P_law]
  have hgT_bdd (ω : ℕ → Fin S_card) : 0 ≤ gT ω ∧ gT ω ≤ 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hfT_bdd (fun t : Fin T ↦ ω t.1)).1, hET_bdd.2],
      by linarith [(hfT_bdd (fun t : Fin T ↦ ω t.1)).2, hET_bdd.1]⟩⟩
  have hgT_meas : Measurable gT :=
    continuous_abs.measurable.comp (hfT_meas.sub measurable_const)
  have hgT_int : Integrable gT P_law :=
    Integrable.of_bound hgT_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgT_bdd ω).1]; exact (hgT_bdd ω).2)
  have htri : rwOccupancyError κS π μ₀ s₀ T ≤
      (∫ ω, gT ω ∂P_law) + |ET - πReal s₀| := by
    rw [rwOccupancyError_def]
    calc ∫ ω, |(T : ℝ)⁻¹ * empStateCount T ω s₀ - πReal s₀| ∂P_law
        ≤ ∫ ω, (gT ω + |ET - πReal s₀|) ∂P_law := by
          refine integral_mono ?_ (hgT_int.add (integrable_const _)) fun ω ↦ ?_
          · have h_meas :
                Measurable (fun ω : ℕ → Fin S_card ↦ (T : ℝ)⁻¹ * empStateCount T ω s₀) := by
              convert hfT_meas using 1
              ext ω
              exact (hfT_eq ω).symm
            refine Integrable.of_bound
              (continuous_abs.measurable.comp
                (h_meas.sub measurable_const)).aestronglyMeasurable
              (1 + |πReal s₀|) (Filter.Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_abs, ← hfT_eq ω]
            exact (abs_sub _ _).trans (by
              linarith [(hfT_bdd (fun t : Fin T ↦ ω t.1)).2,
                abs_of_nonneg (hfT_bdd (fun t : Fin T ↦ ω t.1)).1])
          · rw [← hfT_eq ω]
            simpa [gT, sub_add_sub_cancel] using abs_add_le
              (fT (fun t : Fin T ↦ ω t.1) - ET) (ET - πReal s₀)
      _ = (∫ ω, gT ω ∂P_law) + |ET - πReal s₀| := by
          rw [integral_add hgT_int (integrable_const _), integral_const]
          simp [P_law]
  have hET_eq : ET = (T : ℝ)⁻¹ * ∑ t : Fin T, (((κS ^ t.1) ∘ₘ μ₀) {s₀}).toReal := by
    dsimp only [ET, fT]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hset : MeasurableSet {ω' : ℕ → Fin S_card | ω' t.1 = s₀} :=
        (measurableSet_singleton s₀).preimage (measurable_pi_apply t.1)
      have hind : (fun ω' : ℕ → Fin S_card ↦ if ω' t.1 = s₀ then (1 : ℝ) else 0) =
          {ω' : ℕ → Fin S_card | ω' t.1 = s₀}.indicator 1 := by
        ext ω'; by_cases h : ω' t.1 = s₀ <;> simp [h]
      rw [hind, integral_indicator_one hset, Measure.real_def,
        Measure.markovChainLaw_setOf_apply_eq_comp]
    · intro t _
      have hset : MeasurableSet {ω' : ℕ → Fin S_card | ω' t.1 = s₀} :=
        (measurableSet_singleton s₀).preimage (measurable_pi_apply t.1)
      have hind : (fun ω' : ℕ → Fin S_card ↦ if ω' t.1 = s₀ then (1 : ℝ) else 0) =
          {ω' : ℕ → Fin S_card | ω' t.1 = s₀}.indicator 1 := by
        ext ω'; by_cases h : ω' t.1 = s₀ <;> simp [h]
      rw [hind]
      exact (integrable_const (1 : ℝ)).indicator hset
  have hterm2_le : |ET - πReal s₀| ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, A.maxTvDist πReal t := by
    rw [hET_eq, show πReal s₀ = (T : ℝ)⁻¹ * ∑ _t : Fin T, πReal s₀ by
      simp [Finset.sum_const, nsmul_eq_mul, hTr.ne'], ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hTr.le)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.mpr hTr.le)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [comp_pow_apply_singleton_eq_vecMul]
    let ν₀ : Fin S_card → ℝ := fun s ↦ (μ₀ {s}).toReal
    have hν₀ : IsProbDist ν₀ := isProbDist_measureReal_singleton μ₀
    have hsum_eq : ∑ s : Fin S_card, (ν₀ ᵥ* (A ^ t.1)) s = ∑ s : Fin S_card, πReal s := by
      rw [(hA.pow t.1).vecMul_isProbDist hν₀ |>.sum_eq_one, hπ_prob.sum_eq_one]
    have habs_le : |(ν₀ ᵥ* (A ^ t.1)) s₀ - πReal s₀| ≤ tvDistVec (ν₀ ᵥ* (A ^ t.1)) πReal := by
      simpa using abs_sum_sub_le_tvDistVec hsum_eq {s₀}
    exact habs_le.trans (Matrix.tvDistVec_vecMul_pow_le_maxTvDist A πReal t.1 hν₀)
  let E : Set (ℕ → Fin S_card) := {ω | η / 3 ≤ gT ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hgT_meas
  have hgT_split : ∫ ω, gT ω ∂P_law ≤ P_law.real E + η / 3 := by
    have hpt (ω : ℕ → Fin S_card) :
        gT ω ≤ E.indicator (fun _ ↦ (1 : ℝ)) ω + Eᶜ.indicator (fun _ ↦ η / 3) ω := by
      by_cases hω : ω ∈ E
      · simp [hω, (hgT_bdd ω).2]
      · have hlt : gT ω < η / 3 := not_le.mp hω
        simp [hω, hlt.le]
    have h1 : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P_law :=
      (integrable_const (1 : ℝ)).indicator hE_meas
    have h2 : Integrable (Eᶜ.indicator (fun _ ↦ η / 3)) P_law :=
      (integrable_const (η / 3)).indicator hE_meas.compl
    calc ∫ ω, gT ω ∂P_law
        ≤ ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω +
            Eᶜ.indicator (fun _ ↦ η / 3) ω) ∂P_law :=
          integral_mono hgT_int (h1.add h2) hpt
      _ = P_law.real E + (η / 3) * P_law.real Eᶜ := by
          rw [integral_add h1 h2, integral_indicator_const _ hE_meas,
            integral_indicator_const _ hE_meas.compl, smul_eq_mul, mul_one, smul_eq_mul,
            mul_comm (P_law.real Eᶜ) (η / 3)]
      _ ≤ P_law.real E + η / 3 := by
          have hEc : P_law.real Eᶜ ≤ 1 := by simp [P_law]
          linarith [mul_le_of_le_one_right (by positivity : 0 ≤ η / 3) hEc]
  let c : Fin T → ℝ := fun _ ↦ (T : ℝ)⁻¹
  have hc_nn : ∀ t, 0 ≤ c t := fun _ ↦ inv_nonneg.mpr hTr.le
  have hc_sq : ∑ t : Fin T, c t ^ 2 = (T : ℝ)⁻¹ := by
    simp [c, Finset.sum_const, nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ hTr.ne']
  have hc_pos : 0 < ∑ t : Fin T, c t ^ 2 := by rw [hc_sq]; positivity
  have hbd : ∀ x y : Fin T → Fin S_card, ∀ t : Fin T,
      (∀ j, j ≠ t → x j = y j) → |fT x - fT y| ≤ c t := by
    intro x y t hxy
    dsimp only [fT, c]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single t (fun j _ hj ↦ by simp [hxy j hj]) (by simp),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hTr.le)]
    have hdiff : |(if x t = s₀ then (1 : ℝ) else 0) - (if y t = s₀ then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    simpa using mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hTr.le)
  have htail := markovChainLaw_measureReal_abs_sub_integral_ge_le_of_paulinMixingConst
    μ₀ κS (fun u v ↦ (kernelTransitionMatrix_apply_eq_toReal κS u v).symm)
    hmix hc_nn hbd (u := η / 3) (by positivity) hc_pos
  have hE_le : P_law.real E ≤ 2 * Real.exp (-rate * (T : ℝ)) := by
    refine htail.trans_eq ?_
    congr 2
    rw [hc_sq]
    dsimp only [rate, A]
    field_simp [hpaulin.ne', hTr.ne']
  linarith

end Papers.arxiv_1808_03881
