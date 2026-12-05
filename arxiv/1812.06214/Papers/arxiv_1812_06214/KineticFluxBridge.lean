module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu,
   "An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible
   systems", arXiv:1812.06214v4, https://arxiv.org/abs/1812.06214. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1812_06214.FluxSystems
public import Papers.arxiv_1812_06214.MassActionSystems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear-to-Linear Bridge Between Mass-Action Systems and Flux Systems

This module formalizes the Section 3 nonlinear-to-linear correspondence between mass-action kinetic
systems (`MassActionSystem n`) and linear reaction flux systems (`FluxSystem n`) from Gheorghe
Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient Characterization of Complex-Balanced,
Detailed-Balanced, and Weakly Reversible Systems* (`arXiv:1812.06214v4`):

1. **Mass-action to flux bridge (`MassActionSystem.toFluxSystem`,
   `FluxSystem.toMassActionSystem`)**: fixing a positive vector `x ∈ ℝⁿ_{>0}`, a mass-action
   system `M` induces the flux system with edge fluxes `J_{y → y'} = k_{y → y'} x^y`, whose
   `netFluxVector` equals `x^y • M.netReactionVector y`, whose `stoichiometricSum` equals
   `M.vectorField x`, and whose virtual sources agree with those of `M`. Conversely, any flux
   system `F` reconstructs a mass-action system `F.toMassActionSystem x₀ hx₀` with rates
   `J_{y → y'} / x₀^y` forming a two-sided inverse at `x₀`.
2. **Non-uniqueness benchmark (Example 3.3, Figure 4)**: two distinct mass-action realizations
   `planarFigureMASAtOne` (at state `(1, 1)`) and `planarFigureMASAtOneTwo` (at state `(1, 2)`)
   induce the planar complex-balanced flux system `FluxSystem.planarFigureFluxSystem`.
3. **Steady-state and balance equivalences (Lemma 3.4)**: `M.toFluxSystem x hx` is a steady-state,
   detailed-balanced, or complex-balanced flux system if and only if `x` is a positive,
   detailed-balanced, or complex-balanced steady state of `M`. A 3-complex 1D irreversible
   branching counterexample (`counterexample_naiveReversiblePair_detailedBalance`) illustrates the
   distinction between checking only reversible reaction pairs versus all directed reactions in
   detailed balance (see `README.md` `## Formalization Notes`).
4. **Structural converses (Lemma 3.5, Section 5.3)**: every complex-balanced mass-action system
   has a weakly reversible network, and a reaction network is weakly reversible (respectively,
   reversible) if and only if it supports a complex-balanced (respectively, detailed-balanced)
   mass-action system.
5. **Dynamical vs. flux equivalence (Proposition 3.8, general-kinetics remark, Proposition 3.9)**:
   dynamical equivalence of mass-action systems is equivalent to flux equivalence at every
   `x ∈ ℝⁿ_{>0}` and to flux equivalence at some `x₀ ∈ ℝⁿ_{>0}` (with the analogous equivalence
   for general strictly positive kinetics `ν`). Consequently, any complex-balanced or
   detailed-balanced flux system flux-equivalent to `M.toFluxSystem x₀ hx₀` lifts to a dynamically
   equivalent complex-balanced or detailed-balanced mass-action realization on `F'.network`.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

* `MassActionSystem.toFluxSystem`, `MassActionSystem.network_toFluxSystem`,
  `MassActionSystem.toFluxSystem_flux`, `MassActionSystem.toFluxSystem_netFluxVector`,
  `MassActionSystem.toFluxSystem_stoichiometricSum`,
  `MassActionSystem.isVirtualSource_toFluxSystem_iff`
* `FluxSystem.toMassActionSystem`, `FluxSystem.network_toMassActionSystem`,
  `FluxSystem.toMassActionSystem_rate`, `FluxSystem.toFluxSystem_toMassActionSystem`,
  `MassActionSystem.toMassActionSystem_toFluxSystem`
* `MassActionSystem.planarFigureMASAtOne`, `MassActionSystem.planarFigureMASAtOneTwo`,
  `MassActionSystem.planarFigureMASAtOne_toFluxSystem`,
  `MassActionSystem.planarFigureMASAtOneTwo_toFluxSystem`,
  `MassActionSystem.planarFigureMASAtOne_ne_planarFigureMASAtOneTwo`
* `MassActionSystem.isSteadyStateFlux_toFluxSystem_iff`,
  `MassActionSystem.isDetailedBalanced_toFluxSystem_iff`,
  `MassActionSystem.isComplexBalanced_toFluxSystem_iff`,
  `MassActionSystem.flux_steadyState_equivalences`
* `MassActionSystem.irreversibleBranchNetwork1D`, `MassActionSystem.irreversibleBranchMAS1D`,
  `MassActionSystem.counterexample_naiveReversiblePair_detailedBalance`
* `MassActionSystem.IsComplexBalanced.isWeaklyReversible`,
  `ReactionNetwork.isWeaklyReversible_iff_exists_isComplexBalanced_massActionSystem`,
  `ReactionNetwork.isReversible_iff_exists_isDetailedBalanced_massActionSystem`
* `MassActionSystem.dynamicallyEquiv_tfae`,
  `MassActionSystem.dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv`,
  `MassActionSystem.dynamicallyEquiv_iff_exists_toFluxSystem_fluxEquiv`,
  `MassActionSystem.toGeneralKineticFlux`,
  `MassActionSystem.forall_toGeneralKineticFlux_fluxEquiv_iff_exists`
* `MassActionSystem.exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv`,
  `MassActionSystem.exists_dynamicallyEquiv_isDetailedBalancedSteadyState_of_fluxEquiv`

## Source correspondence (`arXiv:1812.06214v4`)

* Section 3 (Example 3.3, Figure 4): `planarFigureMASAtOne`, `planarFigureMASAtOneTwo`,
  `planarFigureMASAtOne_toFluxSystem`, `planarFigureMASAtOneTwo_toFluxSystem`,
  `planarFigureMASAtOne_ne_planarFigureMASAtOneTwo`.
* Section 3 (Lemma 3.4) and Section 2 (Definition 2.8, Eq. (6)):
  `isSteadyStateFlux_toFluxSystem_iff`, `isDetailedBalanced_toFluxSystem_iff`,
  `isComplexBalanced_toFluxSystem_iff`, `flux_steadyState_equivalences`,
  `irreversibleBranchNetwork1D`, `irreversibleBranchMAS1D`,
  `counterexample_naiveReversiblePair_detailedBalance`.
* Section 3 (Lemma 3.5) and Section 5.3: `IsComplexBalanced.isWeaklyReversible`,
  `ReactionNetwork.isWeaklyReversible_iff_exists_isComplexBalanced_massActionSystem`,
  `ReactionNetwork.isReversible_iff_exists_isDetailedBalanced_massActionSystem`.
* Section 3 (Proposition 3.8 and general-kinetics remark): `dynamicallyEquiv_tfae`,
  `dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv`,
  `dynamicallyEquiv_iff_exists_toFluxSystem_fluxEquiv`, `toGeneralKineticFlux`,
  `forall_toGeneralKineticFlux_fluxEquiv_iff_exists`.
* Section 3 (Proposition 3.9): `FluxSystem.toMassActionSystem`,
  `exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv`,
  `exists_dynamicallyEquiv_isDetailedBalancedSteadyState_of_fluxEquiv`.
* Section 4 (Definition 4.1): `isVirtualSource_toFluxSystem_iff`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset ReactionNetwork

/-! ### Mass-action to flux bridge and rate reconstruction -/

section BridgeMaps

variable {n : ℕ}

/-- The flux system `(M.network, J)` induced by a mass-action system `M` at a strictly positive
concentration vector `x ∈ ℝⁿ_{>0}`, with reaction fluxes `J_{y → y'} = M.rate y y' * x^y`. -/
@[expose] noncomputable def MassActionSystem.toFluxSystem (M : MassActionSystem n) (x : Fin n → ℝ)
    (hx : IsPositiveVec x) : FluxSystem n where
  network := M.network
  flux y y' := M.rate y y' * monomialEval x y
  flux_pos _ _ h := mul_pos (M.rate_pos h) (monomialEval_pos hx _)
  flux_eq_zero_of_notMem _ _ h := by rw [M.rate_eq_zero_of_notMem h, zero_mul]

@[simp] theorem MassActionSystem.network_toFluxSystem (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) :
    (M.toFluxSystem x hx).network = M.network :=
  rfl

@[simp] theorem MassActionSystem.toFluxSystem_flux (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) (y y' : Fin n → ℝ) :
    (M.toFluxSystem x hx).flux y y' = M.rate y y' * monomialEval x y :=
  rfl

/-- At every vector `y₀`, the net outgoing flux vector of `M.toFluxSystem x hx` equals
`monomialEval x y₀ • M.netReactionVector y₀`. -/
theorem MassActionSystem.toFluxSystem_netFluxVector (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) (y₀ : Fin n → ℝ) :
    (M.toFluxSystem x hx).netFluxVector y₀ = monomialEval x y₀ • M.netReactionVector y₀ := by
  rw [FluxSystem.netFluxVector_def, M.network_toFluxSystem, M.netReactionVector_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [M.toFluxSystem_flux, smul_smul, mul_comm]

/-- The total stoichiometric flux sum of `M.toFluxSystem x hx` equals the mass-action ODE vector
field `M.vectorField x`. -/
theorem MassActionSystem.toFluxSystem_stoichiometricSum (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) :
    (M.toFluxSystem x hx).stoichiometricSum = M.vectorField x := by
  rw [FluxSystem.stoichiometricSum_def, M.network_toFluxSystem, M.vectorField_def]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [M.toFluxSystem_flux]

/-- The mass-action system `(F.network, k)` reconstructed from a flux system `F` at a strictly
positive state `x₀ ∈ ℝⁿ_{>0}` via rate constants `k_{y → y'} = F.flux y y' / x₀^y`. -/
@[expose] noncomputable def FluxSystem.toMassActionSystem (F : FluxSystem n) (x₀ : Fin n → ℝ)
    (hx₀ : IsPositiveVec x₀) : MassActionSystem n where
  network := F.network
  rate y y' := F.flux y y' / monomialEval x₀ y
  rate_pos _ _ h := div_pos (F.flux_pos h) (monomialEval_pos hx₀ _)
  rate_eq_zero_of_notMem _ _ h := by rw [F.flux_eq_zero_of_notMem h, zero_div]

@[simp] theorem FluxSystem.network_toMassActionSystem (F : FluxSystem n)
    (x₀ : Fin n → ℝ) (hx₀ : IsPositiveVec x₀) :
    (F.toMassActionSystem x₀ hx₀).network = F.network :=
  rfl

@[simp] theorem FluxSystem.toMassActionSystem_rate (F : FluxSystem n)
    (x₀ : Fin n → ℝ) (hx₀ : IsPositiveVec x₀) (y y' : Fin n → ℝ) :
    (F.toMassActionSystem x₀ hx₀).rate y y' = F.flux y y' / monomialEval x₀ y :=
  rfl

@[simp] theorem FluxSystem.toFluxSystem_toMassActionSystem (F : FluxSystem n)
    (x₀ : Fin n → ℝ) (hx₀ : IsPositiveVec x₀) :
    (F.toMassActionSystem x₀ hx₀).toFluxSystem x₀ hx₀ = F := by
  refine FluxSystem.ext rfl ?_
  ext y y'
  rw [MassActionSystem.toFluxSystem_flux, F.toMassActionSystem_rate,
    div_mul_cancel₀ _ (monomialEval_ne_zero hx₀ y)]

@[simp] theorem MassActionSystem.toMassActionSystem_toFluxSystem (M : MassActionSystem n)
    (x₀ : Fin n → ℝ) (hx₀ : IsPositiveVec x₀) :
    (M.toFluxSystem x₀ hx₀).toMassActionSystem x₀ hx₀ = M := by
  refine MassActionSystem.ext rfl ?_
  ext y y'
  rw [FluxSystem.toMassActionSystem_rate, M.toFluxSystem_flux,
    mul_div_cancel_right₀ _ (monomialEval_ne_zero hx₀ y)]

/-- A complex `y₀` is a virtual source of the induced flux system `M.toFluxSystem x hx` if and only
if it is a virtual source of the mass-action system `M`. -/
theorem MassActionSystem.isVirtualSource_toFluxSystem_iff (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) (y₀ : Fin n → ℝ) :
    (M.toFluxSystem x hx).IsVirtualSource y₀ ↔ M.IsVirtualSource y₀ := by
  rw [FluxSystem.isVirtualSource_iff, MassActionSystem.isVirtualSource_iff,
    M.network_toFluxSystem, M.toFluxSystem_netFluxVector]
  exact and_congr_right fun _ ↦ smul_eq_zero_iff_right (monomialEval_ne_zero hx y₀)

end BridgeMaps

namespace ReactionNetwork

/-- A `1`-vector `![a]` with positive coordinate lies in `ℝ¹_{>0}`. -/
theorem isPositiveVec_singleton {a : ℝ} (ha : 0 < a) : IsPositiveVec ![a] := fun i ↦ by
  fin_cases i; exact ha

/-- A `2`-vector `![a, b]` with positive coordinates lies in `ℝ²_{>0}`. -/
theorem isPositiveVec_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsPositiveVec ![a, b] :=
  fun i ↦ by fin_cases i <;> assumption

end ReactionNetwork

namespace MassActionSystem

/-! ### Non-uniqueness of mass-action realizations of a flux system -/

section PlanarFluxExample

private theorem mem_reactions_planarFigureNetwork_iff (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ FluxSystem.planarFigureNetwork.reactions ↔
      e = (![0, 0], ![0, 1]) ∨ e = (![0, 1], ![0, 0]) ∨ e = (![0, 1], ![1, 1]) ∨
      e = (![1, 1], ![0, 0]) ∨ e = (![1, 1], ![2, 0]) ∨ e = (![2, 0], ![1, 1]) := by
  classical
  change e ∈ ({(![0, 0], ![0, 1]), (![0, 1], ![0, 0]), (![0, 1], ![1, 1]),
    (![1, 1], ![0, 0]), (![1, 1], ![2, 0]), (![2, 0], ![1, 1])} :
      Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ))) ↔ _
  simp [Finset.mem_insert, Finset.mem_singleton]

private theorem planarFigureFluxSystem_flux_eq (y y' : Fin 2 → ℝ) :
    FluxSystem.planarFigureFluxSystem.flux y y' =
      if y = ![0, 0] ∧ y' = ![0, 1] then 3
      else if y = ![0, 1] ∧ y' = ![0, 0] then 1
      else if y = ![0, 1] ∧ y' = ![1, 1] then 2
      else if y = ![1, 1] ∧ y' = ![0, 0] then 2
      else if y = ![1, 1] ∧ y' = ![2, 0] then 5
      else if y = ![2, 0] ∧ y' = ![1, 1] then 5
      else 0 :=
  rfl

/-- Unit-state mass-action realization on `FluxSystem.planarFigureNetwork` with rate constants
equal to the fluxes `3, 1, 2, 2, 5, 5` of `FluxSystem.planarFigureFluxSystem` at `(1, 1)`. -/
@[expose] noncomputable def planarFigureMASAtOne : MassActionSystem 2 :=
  FluxSystem.planarFigureFluxSystem.toMassActionSystem ![1, 1]
    (isPositiveVec_pair zero_lt_one zero_lt_one)

/-- Distinct rational-rate mass-action realization on `FluxSystem.planarFigureNetwork` realizing
`FluxSystem.planarFigureFluxSystem` at `(1, 2)`, with rate constants `3` (`0 → Y`), `1/2`
(`Y → 0`), `1` (`Y → X + Y`), `1` (`X + Y → 0`), `5/2` (`X + Y → 2X`), and `5` (`2X → X + Y`). -/
@[expose] noncomputable def planarFigureMASAtOneTwo : MassActionSystem 2 := by
  classical exact
    { network := FluxSystem.planarFigureNetwork
      rate := fun y y' ↦
        if y = ![0, 0] ∧ y' = ![0, 1] then 3
        else if y = ![0, 1] ∧ y' = ![0, 0] then 1 / 2
        else if y = ![0, 1] ∧ y' = ![1, 1] then 1
        else if y = ![1, 1] ∧ y' = ![0, 0] then 1
        else if y = ![1, 1] ∧ y' = ![2, 0] then 5 / 2
        else if y = ![2, 0] ∧ y' = ![1, 1] then 5
        else 0
      rate_pos := fun y y' h ↦ by
        rw [mem_reactions_planarFigureNetwork_iff] at h
        rcases h with h | h | h | h | h | h <;>
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            norm_num
      rate_eq_zero_of_notMem := fun y y' h ↦ by
        rw [mem_reactions_planarFigureNetwork_iff] at h
        simp only [Prod.mk.injEq, not_or] at h
        rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
        simp [h1, h2, h3, h4, h5, h6] }

/-- Evaluating `planarFigureMASAtOne.toFluxSystem` at `(1, 1)` recovers
`FluxSystem.planarFigureFluxSystem`. -/
theorem planarFigureMASAtOne_toFluxSystem :
    planarFigureMASAtOne.toFluxSystem ![1, 1] (isPositiveVec_pair zero_lt_one zero_lt_one) =
      FluxSystem.planarFigureFluxSystem :=
  FluxSystem.planarFigureFluxSystem.toFluxSystem_toMassActionSystem ![1, 1]
    (isPositiveVec_pair zero_lt_one zero_lt_one)

/-- Evaluating `planarFigureMASAtOneTwo.toFluxSystem` at `(1, 2)` recovers
`FluxSystem.planarFigureFluxSystem`. -/
theorem planarFigureMASAtOneTwo_toFluxSystem :
    planarFigureMASAtOneTwo.toFluxSystem ![1, 2] (isPositiveVec_pair zero_lt_one zero_lt_two) =
      FluxSystem.planarFigureFluxSystem := by
  classical
  refine FluxSystem.ext rfl ?_
  ext y y'
  rw [toFluxSystem_flux, planarFigureFluxSystem_flux_eq]
  change (if y = ![0, 0] ∧ y' = ![0, 1] then 3
    else if y = ![0, 1] ∧ y' = ![0, 0] then 1 / 2
    else if y = ![0, 1] ∧ y' = ![1, 1] then 1
    else if y = ![1, 1] ∧ y' = ![0, 0] then 1
    else if y = ![1, 1] ∧ y' = ![2, 0] then 5 / 2
    else if y = ![2, 0] ∧ y' = ![1, 1] then 5
    else 0) * monomialEval ![1, 2] y = _
  rw [monomialEval_fin_two]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨rfl, _⟩; norm_num
  · rcases h2 with ⟨rfl, _⟩; norm_num
  · rcases h3 with ⟨rfl, _⟩; norm_num
  · rcases h4 with ⟨rfl, _⟩; norm_num
  · rcases h5 with ⟨rfl, _⟩; norm_num
  · rcases h6 with ⟨rfl, _⟩; norm_num
  · ring

/-- The two mass-action realizations `planarFigureMASAtOne` and `planarFigureMASAtOneTwo` are
distinct even though they generate the same flux system at `(1, 1)` and `(1, 2)` respectively. -/
theorem planarFigureMASAtOne_ne_planarFigureMASAtOneTwo :
    planarFigureMASAtOne ≠ planarFigureMASAtOneTwo := by
  intro heq
  have hr : planarFigureMASAtOne.rate ![1, 1] ![2, 0] =
      planarFigureMASAtOneTwo.rate ![1, 1] ![2, 0] := by
    rw [heq]
  have h1 : planarFigureMASAtOne.rate ![1, 1] ![2, 0] = 5 := by
    change FluxSystem.planarFigureFluxSystem.flux ![1, 1] ![2, 0] /
      monomialEval ![1, 1] ![1, 1] = 5
    rw [planarFigureFluxSystem_flux_eq, monomialEval_fin_two]
    norm_num
  have h2 : planarFigureMASAtOneTwo.rate ![1, 1] ![2, 0] = 5 / 2 := by
    classical
    change (if (![1, 1] : Fin 2 → ℝ) = ![0, 0] ∧ (![2, 0] : Fin 2 → ℝ) = ![0, 1] then 3
      else if ![1, 1] = ![0, 1] ∧ ![2, 0] = ![0, 0] then 1 / 2
      else if ![1, 1] = ![0, 1] ∧ ![2, 0] = ![1, 1] then 1
      else if ![1, 1] = ![1, 1] ∧ ![2, 0] = ![0, 0] then 1
      else if ![1, 1] = ![1, 1] ∧ ![2, 0] = ![2, 0] then 5 / 2
      else if ![1, 1] = ![2, 0] ∧ ![2, 0] = ![1, 1] then 5
      else 0) = 5 / 2
    norm_num
  linarith

end PlanarFluxExample

/-! ### Steady-state and balance equivalences (Lemma 3.4) -/

section SteadyStateBridge

variable {n : ℕ}

/-- `M.toFluxSystem x hx` is a steady-state flux system if and only if `x` is a positive steady
state of `M`. -/
theorem isSteadyStateFlux_toFluxSystem_iff (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) :
    (M.toFluxSystem x hx).IsSteadyStateFlux ↔ M.IsPositiveSteadyState x := by
  rw [FluxSystem.isSteadyStateFlux_iff, M.toFluxSystem_stoichiometricSum,
    M.isPositiveSteadyState_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- `M.toFluxSystem x hx` is detailed-balanced if and only if `x` is a detailed-balanced steady
state of `M`. -/
theorem isDetailedBalanced_toFluxSystem_iff (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) :
    (M.toFluxSystem x hx).IsDetailedBalanced ↔ M.IsDetailedBalancedSteadyState x := by
  constructor
  · intro h
    refine (M.isDetailedBalancedSteadyState_def x).mpr
      ⟨(M.isSteadyStateFlux_toFluxSystem_iff x hx).mp h.isSteadyStateFlux, fun y y' hy ↦ ?_⟩
    have heq := (FluxSystem.isDetailedBalanced_def _).mp h hy
    simpa only [M.toFluxSystem_flux] using heq
  · intro h
    rw [FluxSystem.isDetailedBalanced_def, M.network_toFluxSystem]
    intro y y' hy
    simpa only [M.toFluxSystem_flux] using ((M.isDetailedBalancedSteadyState_def x).mp h).2 hy

/-- `M.toFluxSystem x hx` is complex-balanced if and only if `x` is a complex-balanced steady
state of `M`. -/
theorem isComplexBalanced_toFluxSystem_iff (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) :
    (M.toFluxSystem x hx).IsComplexBalanced ↔ M.IsComplexBalancedSteadyState x := by
  constructor
  · intro h
    refine (M.isComplexBalancedSteadyState_def x).mpr
      ⟨(M.isSteadyStateFlux_toFluxSystem_iff x hx).mp h.isSteadyStateFlux, fun y₀ hy₀ ↦ ?_⟩
    have hbal := (FluxSystem.isComplexBalanced_def _).mp h y₀ (by rwa [M.network_toFluxSystem])
    rwa [FluxSystem.outFlux_def, FluxSystem.inFlux_def, M.network_toFluxSystem] at hbal
  · intro h
    rw [FluxSystem.isComplexBalanced_def, M.network_toFluxSystem]
    intro y₀ hy₀
    rw [FluxSystem.outFlux_def, FluxSystem.inFlux_def, M.network_toFluxSystem]
    exact ((M.isComplexBalancedSteadyState_def x).mp h).2 y₀ hy₀

/-- Combined steady-state, detailed-balance, and complex-balance equivalence between a mass-action
system `M` at `x ∈ ℝⁿ_{>0}` and its induced flux system `M.toFluxSystem x hx`. -/
theorem flux_steadyState_equivalences (M : MassActionSystem n)
    (x : Fin n → ℝ) (hx : IsPositiveVec x) :
    ((M.toFluxSystem x hx).IsSteadyStateFlux ↔ M.IsPositiveSteadyState x) ∧
    ((M.toFluxSystem x hx).IsDetailedBalanced ↔ M.IsDetailedBalancedSteadyState x) ∧
    ((M.toFluxSystem x hx).IsComplexBalanced ↔ M.IsComplexBalancedSteadyState x) :=
  ⟨M.isSteadyStateFlux_toFluxSystem_iff x hx,
   M.isDetailedBalanced_toFluxSystem_iff x hx,
   M.isComplexBalanced_toFluxSystem_iff x hx⟩

/-- By complex-balance equivalence, `(1, 1)` is a complex-balanced steady state of
`planarFigureMASAtOne`. -/
theorem isComplexBalancedSteadyState_planarFigureMASAtOne :
    planarFigureMASAtOne.IsComplexBalancedSteadyState ![1, 1] := by
  refine (planarFigureMASAtOne.isComplexBalanced_toFluxSystem_iff ![1, 1]
    (isPositiveVec_pair zero_lt_one zero_lt_one)).mp ?_
  rw [planarFigureMASAtOne_toFluxSystem]
  exact FluxSystem.isComplexBalanced_planarFigureFluxSystem

/-- By complex-balance equivalence, `(1, 2)` is a complex-balanced steady state of
`planarFigureMASAtOneTwo`. -/
theorem isComplexBalancedSteadyState_planarFigureMASAtOneTwo :
    planarFigureMASAtOneTwo.IsComplexBalancedSteadyState ![1, 2] := by
  refine (planarFigureMASAtOneTwo.isComplexBalanced_toFluxSystem_iff ![1, 2]
    (isPositiveVec_pair zero_lt_one zero_lt_two)).mp ?_
  rw [planarFigureMASAtOneTwo_toFluxSystem]
  exact FluxSystem.isComplexBalanced_planarFigureFluxSystem

end SteadyStateBridge

/-! ### Reversible-pair-only detailed balance counterexample -/

section DetailedBalanceCounterexample

/-- Loopless 3-complex irreversible branching network in `ℝ¹` with complexes `{0, 1, -1}` and
directed reactions `0 → 1` and `0 → -1`. -/
@[expose] noncomputable def irreversibleBranchNetwork1D : ReactionNetwork 1 := by
  classical exact
    { complexes := {![0], ![1], ![-1]}
      reactions := {(![0], ![1]), (![0], ![-1])}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> norm_num at h }

private theorem mem_reactions_irreversibleBranchNetwork1D_iff
    (e : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    e ∈ irreversibleBranchNetwork1D.reactions ↔ e = (![0], ![1]) ∨ e = (![0], ![-1]) := by
  classical
  change e ∈ ({(![0], ![1]), (![0], ![-1])} : Finset ((Fin 1 → ℝ) × (Fin 1 → ℝ))) ↔ _
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- Unit-rate mass-action system on `irreversibleBranchNetwork1D`. -/
@[expose] noncomputable def irreversibleBranchMAS1D : MassActionSystem 1 :=
  ofEdgeRates irreversibleBranchNetwork1D fun _ ↦ ⟨1, zero_lt_one⟩

/-- At `x₀ = ![1]`, `irreversibleBranchMAS1D` is at a positive steady state and satisfies the
reversible-pair-only detailed-balance check vacuously (since no reaction is reversible), yet
neither its induced flux system nor `irreversibleBranchMAS1D` is detailed-balanced. -/
theorem counterexample_naiveReversiblePair_detailedBalance :
    irreversibleBranchMAS1D.IsPositiveSteadyState ![1] ∧
    (∀ y y' : Fin 1 → ℝ,
      (y, y') ∈ irreversibleBranchNetwork1D.reactions ∧
        (y', y) ∈ irreversibleBranchNetwork1D.reactions →
      irreversibleBranchMAS1D.rate y y' * monomialEval ![1] y =
        irreversibleBranchMAS1D.rate y' y * monomialEval ![1] y') ∧
    ¬ (irreversibleBranchMAS1D.toFluxSystem ![1]
        (isPositiveVec_singleton zero_lt_one)).IsDetailedBalanced ∧
    ¬ irreversibleBranchMAS1D.IsDetailedBalancedSteadyState ![1] := by
  classical
  have hx1 : IsPositiveVec (![1] : Fin 1 → ℝ) := isPositiveVec_singleton zero_lt_one
  have hpos : irreversibleBranchMAS1D.IsPositiveSteadyState ![1] := by
    refine (irreversibleBranchMAS1D.isPositiveSteadyState_iff).mpr ⟨hx1, ?_⟩
    rw [vectorField_def]
    have hnet : irreversibleBranchMAS1D.network = irreversibleBranchNetwork1D :=
      network_ofEdgeRates _ _
    rw [hnet]
    have hreact : irreversibleBranchNetwork1D.reactions = {(![0], ![1]), (![0], ![-1])} := by
      ext e; simp [mem_reactions_irreversibleBranchNetwork1D_iff]
    rw [hreact, Finset.sum_insert (by norm_num [Finset.mem_singleton]), Finset.sum_singleton]
    have hr1 : irreversibleBranchMAS1D.rate ![0] ![1] = 1 :=
      ofEdgeRates_rate_of_mem _ _ ((mem_reactions_irreversibleBranchNetwork1D_iff _).mpr (.inl rfl))
    have hr2 : irreversibleBranchMAS1D.rate ![0] ![-1] = 1 :=
      ofEdgeRates_rate_of_mem _ _ ((mem_reactions_irreversibleBranchNetwork1D_iff _).mpr (.inr rfl))
    rw [hr1, hr2, monomialEval_fin_one]
    ext i; fin_cases i; norm_num
  have hvac : ∀ y y' : Fin 1 → ℝ,
      (y, y') ∈ irreversibleBranchNetwork1D.reactions ∧
        (y', y) ∈ irreversibleBranchNetwork1D.reactions →
      irreversibleBranchMAS1D.rate y y' * monomialEval ![1] y =
        irreversibleBranchMAS1D.rate y' y * monomialEval ![1] y' := by
    intro y y' ⟨h1, h2⟩
    rw [mem_reactions_irreversibleBranchNetwork1D_iff] at h1 h2
    rcases h1 with h1 | h1 <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        rcases h2 with h2 | h2 <;> norm_num at h2
  have hnot_rev : ¬ irreversibleBranchNetwork1D.IsReversible := by
    intro hrev
    have hmem : ((![0] : Fin 1 → ℝ), ![1]) ∈ irreversibleBranchNetwork1D.reactions :=
      (mem_reactions_irreversibleBranchNetwork1D_iff _).mpr (.inl rfl)
    have hback := (mem_reactions_irreversibleBranchNetwork1D_iff _).mp (hrev hmem)
    rcases hback with hback | hback <;> norm_num at hback
  have hnot_db : ¬ irreversibleBranchMAS1D.IsDetailedBalancedSteadyState ![1] :=
    fun hdb ↦ hnot_rev hdb.isReversible
  have hnot_flux_db :
      ¬ (irreversibleBranchMAS1D.toFluxSystem ![1]
          (isPositiveVec_singleton zero_lt_one)).IsDetailedBalanced :=
    fun hdb ↦ hnot_db ((irreversibleBranchMAS1D.isDetailedBalanced_toFluxSystem_iff _ _).mp hdb)
  exact ⟨hpos, hvac, hnot_flux_db, hnot_db⟩

end DetailedBalanceCounterexample

/-! ### Structural converses and network reversibility characterizations -/

section StructuralCorollaries

variable {n : ℕ}

/-- If `x₀` is a complex-balanced steady state of `M`, then `M.network` is weakly reversible. -/
theorem IsComplexBalancedSteadyState.isWeaklyReversible {M : MassActionSystem n}
    {x₀ : Fin n → ℝ} (h : M.IsComplexBalancedSteadyState x₀) : M.network.IsWeaklyReversible := by
  have hflux : (M.toFluxSystem x₀ h.1.1).IsComplexBalanced :=
    (M.isComplexBalanced_toFluxSystem_iff x₀ h.1.1).mpr h
  simpa only [M.network_toFluxSystem] using hflux.isWeaklyReversible

/-- Every complex-balanced mass-action system has a weakly reversible underlying reaction network.
-/
theorem IsComplexBalanced.isWeaklyReversible {M : MassActionSystem n} (h : M.IsComplexBalanced) :
    M.network.IsWeaklyReversible :=
  let ⟨_, hx₀⟩ := (M.isComplexBalanced_def).mp h
  hx₀.isWeaklyReversible

/-- Every detailed-balanced mass-action system has a weakly reversible underlying reaction network.
-/
theorem IsDetailedBalanced.isWeaklyReversible {M : MassActionSystem n} (h : M.IsDetailedBalanced) :
    M.network.IsWeaklyReversible :=
  h.isComplexBalanced.isWeaklyReversible

end StructuralCorollaries

end MassActionSystem

namespace ReactionNetwork

variable {n : ℕ}

/-- A reaction network is weakly reversible if and only if it is the underlying network of some
complex-balanced mass-action system. -/
theorem isWeaklyReversible_iff_exists_isComplexBalanced_massActionSystem
    {G : ReactionNetwork n} :
    G.IsWeaklyReversible ↔ ∃ M : MassActionSystem n, M.network = G ∧ M.IsComplexBalanced := by
  constructor
  · intro hG
    obtain ⟨F, hFnet, hFCB⟩ := hG.exists_isComplexBalanced
    refine ⟨F.toMassActionSystem 1 isPositiveVec_one, ?_, ?_⟩
    · rw [F.network_toMassActionSystem, hFnet]
    · rw [MassActionSystem.isComplexBalanced_def]
      refine ⟨1, (MassActionSystem.isComplexBalanced_toFluxSystem_iff _ 1 isPositiveVec_one).mp ?_⟩
      rwa [F.toFluxSystem_toMassActionSystem]
  · rintro ⟨M, rfl, hCB⟩
    exact hCB.isWeaklyReversible

/-- A reaction network is reversible if and only if it is the underlying network of some
detailed-balanced mass-action system. -/
theorem isReversible_iff_exists_isDetailedBalanced_massActionSystem
    {G : ReactionNetwork n} :
    G.IsReversible ↔ ∃ M : MassActionSystem n, M.network = G ∧ M.IsDetailedBalanced := by
  constructor
  · intro hG
    obtain ⟨F, hFnet, hFDB⟩ := hG.exists_isDetailedBalanced
    refine ⟨F.toMassActionSystem 1 isPositiveVec_one, ?_, ?_⟩
    · rw [F.network_toMassActionSystem, hFnet]
    · rw [MassActionSystem.isDetailedBalanced_def]
      refine ⟨1, (MassActionSystem.isDetailedBalanced_toFluxSystem_iff _ 1 isPositiveVec_one).mp ?_⟩
      rwa [F.toFluxSystem_toMassActionSystem]
  · rintro ⟨M, rfl, hDB⟩
    exact hDB.isReversible

end ReactionNetwork

namespace MassActionSystem

/-! ### Dynamical equivalence versus flux equivalence (Proposition 3.8) and general kinetics -/

section DynamicalFluxEquiv

variable {n : ℕ}

/-- TFAE characterization of dynamical equivalence: `M` and `M'` are dynamically equivalent iff
`M.toFluxSystem x hx` and `M'.toFluxSystem x hx` are flux equivalent for all `x ∈ ℝⁿ_{>0}`, iff
they are flux equivalent for some `x ∈ ℝⁿ_{>0}`. -/
theorem dynamicallyEquiv_tfae (M M' : MassActionSystem n) :
    List.TFAE
      [ M.DynamicallyEquiv M',
        ∀ (x : Fin n → ℝ) (hx : IsPositiveVec x),
          (M.toFluxSystem x hx).FluxEquiv (M'.toFluxSystem x hx),
        ∃ x : Fin n → ℝ, ∃ hx : IsPositiveVec x,
          (M.toFluxSystem x hx).FluxEquiv (M'.toFluxSystem x hx) ] := by
  tfae_have 1 → 2 := by
    intro hDE x hx
    rw [FluxSystem.fluxEquiv_iff_forall]
    intro y₀
    rw [M.toFluxSystem_netFluxVector, M'.toFluxSystem_netFluxVector,
      (M.dynamicallyEquiv_iff_forall_netReactionVector.mp hDE) y₀]
  tfae_have 2 → 3 := fun h ↦ ⟨1, isPositiveVec_one, h 1 isPositiveVec_one⟩
  tfae_have 3 → 1 := by
    rintro ⟨x₀, hx₀, hFE⟩
    rw [M.dynamicallyEquiv_iff_forall_netReactionVector]
    intro y₀
    have hnet := (FluxSystem.fluxEquiv_iff_forall.mp hFE) y₀
    rw [M.toFluxSystem_netFluxVector, M'.toFluxSystem_netFluxVector] at hnet
    exact smul_right_injective _ (monomialEval_ne_zero hx₀ y₀) hnet
  tfae_finish

/-- Two mass-action systems `M` and `M'` are dynamically equivalent if and only if their induced
flux systems at every positive concentration `x ∈ ℝⁿ_{>0}` are flux equivalent. -/
theorem dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv (M M' : MassActionSystem n) :
    M.DynamicallyEquiv M' ↔
      ∀ (x : Fin n → ℝ) (hx : IsPositiveVec x),
        (M.toFluxSystem x hx).FluxEquiv (M'.toFluxSystem x hx) :=
  (dynamicallyEquiv_tfae M M').out 1 2

/-- Two mass-action systems `M` and `M'` are dynamically equivalent if and only if their induced
flux systems at some positive concentration `x ∈ ℝⁿ_{>0}` are flux equivalent. -/
theorem dynamicallyEquiv_iff_exists_toFluxSystem_fluxEquiv (M M' : MassActionSystem n) :
    M.DynamicallyEquiv M' ↔
      ∃ x : Fin n → ℝ, ∃ hx : IsPositiveVec x,
        (M.toFluxSystem x hx).FluxEquiv (M'.toFluxSystem x hx) :=
  (dynamicallyEquiv_tfae M M').out 1 3

/-- The flux system on `M.network` induced at state `x` by an arbitrary positive kinetic rate-law
family `ν y x` (`0 < ν y x` for every source complex `y ∈ M.network.sourceComplexes`), with edge
fluxes `J_{y → y'} = M.rate y y' * ν y x`. -/
@[expose] noncomputable def toGeneralKineticFlux (M : MassActionSystem n)
    (ν : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hν : ∀ y ∈ M.network.sourceComplexes, 0 < ν y x) : FluxSystem n where
  network := M.network
  flux y y' := M.rate y y' * ν y x
  flux_pos y y' h :=
    mul_pos (M.rate_pos h) (hν y (ReactionNetwork.mem_sourceComplexes.mpr ⟨y', h⟩))
  flux_eq_zero_of_notMem _ _ h := by rw [M.rate_eq_zero_of_notMem h, zero_mul]

@[simp] theorem network_toGeneralKineticFlux (M : MassActionSystem n)
    (ν : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hν : ∀ y ∈ M.network.sourceComplexes, 0 < ν y x) :
    (M.toGeneralKineticFlux ν x hν).network = M.network :=
  rfl

@[simp] theorem toGeneralKineticFlux_flux (M : MassActionSystem n)
    (ν : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hν : ∀ y ∈ M.network.sourceComplexes, 0 < ν y x) (y y' : Fin n → ℝ) :
    (M.toGeneralKineticFlux ν x hν).flux y y' = M.rate y y' * ν y x :=
  rfl

/-- At every vector `y₀`, the net outgoing flux vector of `M.toGeneralKineticFlux ν x hν` equals
`ν y₀ x • M.netReactionVector y₀`. -/
theorem toGeneralKineticFlux_netFluxVector (M : MassActionSystem n)
    (ν : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hν : ∀ y ∈ M.network.sourceComplexes, 0 < ν y x) (y₀ : Fin n → ℝ) :
    (M.toGeneralKineticFlux ν x hν).netFluxVector y₀ = ν y₀ x • M.netReactionVector y₀ := by
  rw [FluxSystem.netFluxVector_def, M.network_toGeneralKineticFlux, M.netReactionVector_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [M.toGeneralKineticFlux_flux, smul_smul, mul_comm]

/-- For any positive kinetic family `ν` on `ℝⁿ_{>0}`, flux equivalence of the general-kinetics flux
systems induced by `M` and `M'` holds for all `x ∈ ℝⁿ_{>0}` if and only if it holds for some
`x ∈ ℝⁿ_{>0}` (and both are equivalent to `M.DynamicallyEquiv M'`). -/
theorem toGeneralKineticFlux_fluxEquiv_tfae (M M' : MassActionSystem n)
    (ν : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (hν : ∀ y x, IsPositiveVec x → 0 < ν y x) :
    List.TFAE
      [ M.DynamicallyEquiv M',
        ∀ (x : Fin n → ℝ) (hx : IsPositiveVec x),
          (M.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx)).FluxEquiv
            (M'.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx)),
        ∃ x : Fin n → ℝ, ∃ hx : IsPositiveVec x,
          (M.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx)).FluxEquiv
            (M'.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx)) ] := by
  tfae_have 1 → 2 := by
    intro hDE x hx
    rw [FluxSystem.fluxEquiv_iff_forall]
    intro y₀
    rw [M.toGeneralKineticFlux_netFluxVector, M'.toGeneralKineticFlux_netFluxVector,
      (M.dynamicallyEquiv_iff_forall_netReactionVector.mp hDE) y₀]
  tfae_have 2 → 3 := fun h ↦ ⟨1, isPositiveVec_one, h 1 isPositiveVec_one⟩
  tfae_have 3 → 1 := by
    rintro ⟨x₀, hx₀, hFE⟩
    rw [M.dynamicallyEquiv_iff_forall_netReactionVector]
    intro y₀
    have hnet := (FluxSystem.fluxEquiv_iff_forall.mp hFE) y₀
    rw [M.toGeneralKineticFlux_netFluxVector, M'.toGeneralKineticFlux_netFluxVector] at hnet
    exact smul_right_injective _ (hν y₀ x₀ hx₀).ne' hnet
  tfae_finish

/-- General-kinetics equivalence: for any strictly positive rate-law family `ν` on `ℝⁿ_{>0}`,
flux equivalence of the general-kinetics flux systems of `M` and `M'` holds for all
`x ∈ ℝⁿ_{>0}` if and only if it holds at some `x ∈ ℝⁿ_{>0}`. -/
theorem forall_toGeneralKineticFlux_fluxEquiv_iff_exists (M M' : MassActionSystem n)
    (ν : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (hν : ∀ y x, IsPositiveVec x → 0 < ν y x) :
    (∀ (x : Fin n → ℝ) (hx : IsPositiveVec x),
      (M.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx)).FluxEquiv
        (M'.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx))) ↔
    (∃ x : Fin n → ℝ, ∃ hx : IsPositiveVec x,
      (M.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx)).FluxEquiv
        (M'.toGeneralKineticFlux ν x (fun y _ ↦ hν y x hx))) :=
  (toGeneralKineticFlux_fluxEquiv_tfae M M' ν hν).out 2 3

end DynamicalFluxEquiv

/-! ### Lifting flux equivalence to dynamically equivalent balanced mass-action systems -/

section LiftingTool

variable {n : ℕ}

/-- If `M.toFluxSystem x₀ hx₀` is flux equivalent to a complex-balanced flux system `F'`, then `M`
is dynamically equivalent to a mass-action system `M'` on `F'.network` having `x₀` as a
complex-balanced steady state (namely `F'.toMassActionSystem x₀ hx₀`). -/
theorem exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv
    (M : MassActionSystem n) (x₀ : Fin n → ℝ) (hx₀ : IsPositiveVec x₀)
    (F' : FluxSystem n) (hFE : (M.toFluxSystem x₀ hx₀).FluxEquiv F')
    (hCB : F'.IsComplexBalanced) :
    ∃ M' : MassActionSystem n,
      M'.network = F'.network ∧ M.DynamicallyEquiv M' ∧ M'.IsComplexBalancedSteadyState x₀ := by
  refine ⟨F'.toMassActionSystem x₀ hx₀, F'.network_toMassActionSystem x₀ hx₀, ?_, ?_⟩
  · refine (M.dynamicallyEquiv_iff_exists_toFluxSystem_fluxEquiv _).mpr ⟨x₀, hx₀, ?_⟩
    rwa [F'.toFluxSystem_toMassActionSystem]
  · refine (isComplexBalanced_toFluxSystem_iff _ x₀ hx₀).mp ?_
    rwa [F'.toFluxSystem_toMassActionSystem]

/-- If `M.toFluxSystem x₀ hx₀` is flux equivalent to a detailed-balanced flux system `F'`, then `M`
is dynamically equivalent to a mass-action system `M'` on `F'.network` having `x₀` as a
detailed-balanced steady state (namely `F'.toMassActionSystem x₀ hx₀`). -/
theorem exists_dynamicallyEquiv_isDetailedBalancedSteadyState_of_fluxEquiv
    (M : MassActionSystem n) (x₀ : Fin n → ℝ) (hx₀ : IsPositiveVec x₀)
    (F' : FluxSystem n) (hFE : (M.toFluxSystem x₀ hx₀).FluxEquiv F')
    (hDB : F'.IsDetailedBalanced) :
    ∃ M' : MassActionSystem n,
      M'.network = F'.network ∧ M.DynamicallyEquiv M' ∧ M'.IsDetailedBalancedSteadyState x₀ := by
  refine ⟨F'.toMassActionSystem x₀ hx₀, F'.network_toMassActionSystem x₀ hx₀, ?_, ?_⟩
  · refine (M.dynamicallyEquiv_iff_exists_toFluxSystem_fluxEquiv _).mpr ⟨x₀, hx₀, ?_⟩
    rwa [F'.toFluxSystem_toMassActionSystem]
  · refine (isDetailedBalanced_toFluxSystem_iff _ x₀ hx₀).mp ?_
    rwa [F'.toFluxSystem_toMassActionSystem]

/-- Concrete instantiation of the flux-equivalence lifting bridge on the paper's benchmark
networks: `twoTargetSquareMAS` is flux-equivalent at `1` to the detailed-balanced flux system
induced by `reversibleCompleteFourMAS`, and lifts to a dynamically equivalent detailed-balanced
realization on `reversibleCompleteFourNetwork`. -/
theorem exists_dynamicallyEquiv_isDetailedBalanced_twoTargetSquareMAS :
    ∃ M' : MassActionSystem 2,
      M'.network = reversibleCompleteFourNetwork ∧
      twoTargetSquareMAS.DynamicallyEquiv M' ∧
      M'.IsDetailedBalancedSteadyState 1 := by
  have hFE :
      (twoTargetSquareMAS.toFluxSystem 1 isPositiveVec_one).FluxEquiv
        (reversibleCompleteFourMAS.toFluxSystem 1 isPositiveVec_one) :=
    (twoTargetSquareMAS.dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv
        reversibleCompleteFourMAS).mp
      dynamicallyEquiv_twoTargetSquareMAS_reversibleCompleteFourMAS 1 isPositiveVec_one
  have hDB : (reversibleCompleteFourMAS.toFluxSystem 1 isPositiveVec_one).IsDetailedBalanced :=
    (reversibleCompleteFourMAS.isDetailedBalanced_toFluxSystem_iff 1 isPositiveVec_one).mpr
      isDetailedBalancedSteadyState_reversibleCompleteFourMAS_one
  simpa only [network_toFluxSystem, network_reversibleCompleteFourMAS] using
    twoTargetSquareMAS.exists_dynamicallyEquiv_isDetailedBalancedSteadyState_of_fluxEquiv
      1 isPositiveVec_one (reversibleCompleteFourMAS.toFluxSystem 1 isPositiveVec_one) hFE hDB

end LiftingTool

end MassActionSystem

end Papers.arxiv_1812_06214

