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

public import Papers.arxiv_1812_06214.MassActionSystems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_1812_06214.FluxElimination
import Papers.arxiv_1812_06214.KineticFluxBridge
import Papers.arxiv_1812_06214.NetworkElimination

/-!
# Nonlinear Feasibility Characterizations and Support Reduction for Mass-Action Realizations

This module formalizes the mass-action support-reduction ("no additional vertices") theorems and
the Section 5.2–5.3 nonlinear feasibility characterizations from Gheorghe Craciun, Jiaxin Jin, and
Polly Y. Yu, *An Efficient Characterization of Complex-Balanced, Detailed-Balanced, and Weakly
Reversible Systems* (`arXiv:1812.06214v4`):

1. **No-additional-vertices theorems**: dynamical equivalence of `M : MassActionSystem n` to a
   complex-balanced, detailed-balanced, weakly reversible, or reversible system holds iff it holds
   on a subnetwork supported on `M.network.sourceComplexes` (and hence on `M.network.complexes`).
2. **Nonlinear feasibility (`IsFeasibleCBMASSol`, `IsFeasibleDBMASSol`, `IsFeasibleWRMASSol`)**:
   finite-dimensional feasibility problems on `M.network.sourceComplexes` characterizing
   complex-balanced, detailed-balanced, and weakly reversible realizations.
3. **Two-target square parameter characterization (Example 5.2)**: `twoTargetSquareParamMAS
   k₁ k₂ k₃ k₄` has a complex-balanced realization iff `1 / 25 ≤ (k₁ * k₃) / (k₂ * k₄) ≤ 25`
   (including both boundary endpoints), realized for `1 < (k₁ * k₃) / (k₂ * k₄) < 25` on the
   10-reaction deficiency-`1` reversible single-diagonal square
   `ReactionNetwork.reversibleSquareDiag13Network`.
4. **Weak-reversibility obstruction**:
   `not_exists_dynamicallyEquiv_isWeaklyReversible_lotkaVolterraMAS` proves that no Lotka–Volterra
   system `lotkaVolterraMAS k₁ k₂ k₃` admits a dynamically equivalent weakly reversible mass-action
   realization.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

* `MassActionSystem.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_sourceComplexes`,
  `MassActionSystem.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_complexes`,
  `MassActionSystem.exists_dynamicallyEquiv_isDetailedBalanced_iff_subset_sourceComplexes`,
  `MassActionSystem.exists_dynamicallyEquiv_isDetailedBalanced_iff_subset_complexes`,
  `MassActionSystem.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_complexes`,
  `MassActionSystem.exists_dynamicallyEquiv_isReversible_iff_subset_complexes`
* `MassActionSystem.IsFeasibleCBMASSol`, `MassActionSystem.exists_isFeasibleCBMASSol_at_state_iff`,
  `MassActionSystem.exists_isFeasibleCBMASSol_iff`, `MassActionSystem.IsFeasibleDBMASSol`,
  `MassActionSystem.exists_isFeasibleDBMASSol_at_state_iff`,
  `MassActionSystem.exists_isFeasibleDBMASSol_iff`
* `ReactionNetwork.reversibleSquareDiag13Network`,
  `ReactionNetwork.card_reactions_reversibleSquareDiag13Network`,
  `ReactionNetwork.deficiency_reversibleSquareDiag13Network`,
  `MassActionSystem.twoTargetSquareParamMAS`,
  `MassActionSystem.twoTargetSquareParamMAS_exists_isComplexBalanced_iff`,
  `MassActionSystem.twoTargetSquareParamMAS_exists_isFeasibleCBMASSol_iff`,
  `MassActionSystem.twoTargetSquareParamMAS_exists_isComplexBalanced_reversibleSquareDiag13`
* `MassActionSystem.IsFeasibleWRMASSol`, `MassActionSystem.exists_isFeasibleWRMASSol_iff`
* `MassActionSystem.not_exists_dynamicallyEquiv_isWeaklyReversible_lotkaVolterraMAS`

## Source correspondence (`arXiv:1812.06214v4`)

* Section 1 (unnumbered Theorem), Section 4 (Theorem 4.7), and Section 6: support-reduction
  theorems in `MassActionSystem`.
* Section 5.1 (Remark, Eq. (18b)) and Section 5.2 (Eqs. (21)–(24), Example 5.2, Eq. (25)):
  `IsFeasibleCBMASSol`, `IsFeasibleDBMASSol`, `reversibleSquareDiag13Network`,
  `twoTargetSquareParamMAS`, `twoTargetSquareParamMAS_exists_isComplexBalanced_iff`,
  `twoTargetSquareParamMAS_exists_isComplexBalanced_reversibleSquareDiag13`.
* Section 5.3 (Eqs. (26)–(29)): `IsFeasibleWRMASSol`, `exists_isFeasibleWRMASSol_iff`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset ReactionNetwork

namespace MassActionSystem

/-! ### Support-reduction theorems for balanced and reversible mass-action realizations -/

section SupportReduction
variable {n : ℕ}

private lemma exists_isComplexBalancedSteadyState_subset_sourceComplexes
    {M M₀ : MassActionSystem n} {x₀ : Fin n → ℝ}
    (hCB₀ : M₀.IsComplexBalancedSteadyState x₀) (hDE₀ : M.DynamicallyEquiv M₀) :
    ∃ M' : MassActionSystem n, M'.IsComplexBalancedSteadyState x₀ ∧
      M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M' := by
  have hx₀ :=
    (M₀.isPositiveSteadyState_iff.mp ((M₀.isComplexBalancedSteadyState_def x₀).mp hCB₀).1).1
  obtain ⟨F', hFCB', hsub', hFE'⟩ :=
    (FluxSystem.exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes
      (M.toFluxSystem x₀ hx₀)).mp ⟨M₀.toFluxSystem x₀ hx₀,
        (M₀.isComplexBalanced_toFluxSystem_iff x₀ hx₀).mpr hCB₀,
        (M.dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv M₀).mp hDE₀ x₀ hx₀⟩
  obtain ⟨M', hnet', hDE', hCB'⟩ :=
    M.exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv x₀ hx₀ F' hFE' hFCB'
  rw [M.network_toFluxSystem] at hsub'; exact ⟨M', hCB', hnet' ▸ hsub', hDE'⟩

private lemma exists_isDetailedBalancedSteadyState_subset_sourceComplexes
    {M M₀ : MassActionSystem n} {x₀ : Fin n → ℝ}
    (hDB₀ : M₀.IsDetailedBalancedSteadyState x₀) (hDE₀ : M.DynamicallyEquiv M₀) :
    ∃ M' : MassActionSystem n, M'.IsDetailedBalancedSteadyState x₀ ∧
      M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M' := by
  have hx₀ :=
    (M₀.isPositiveSteadyState_iff.mp ((M₀.isDetailedBalancedSteadyState_def x₀).mp hDB₀).1).1
  obtain ⟨F', hFDB', hsub', hFE'⟩ :=
    (FluxSystem.exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes
      (M.toFluxSystem x₀ hx₀)).mp ⟨M₀.toFluxSystem x₀ hx₀,
        (M₀.isDetailedBalanced_toFluxSystem_iff x₀ hx₀).mpr hDB₀,
        (M.dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv M₀).mp hDE₀ x₀ hx₀⟩
  obtain ⟨M', hnet', hDE', hDB'⟩ :=
    M.exists_dynamicallyEquiv_isDetailedBalancedSteadyState_of_fluxEquiv x₀ hx₀ F' hFE' hFDB'
  rw [M.network_toFluxSystem] at hsub'; exact ⟨M', hDB', hnet' ▸ hsub', hDE'⟩

/-- A mass-action system `M` is dynamically equivalent to some complex-balanced mass-action system
iff it is dynamically equivalent to one whose complexes lie in `M.network.sourceComplexes`. -/
theorem exists_dynamicallyEquiv_isComplexBalanced_iff_subset_sourceComplexes
    (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.IsComplexBalanced ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.IsComplexBalanced ∧
        M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M') := by
  refine ⟨fun ⟨M₀, hCB₀, hDE₀⟩ ↦ ?_, fun ⟨M', hCB, _, hDE⟩ ↦ ⟨M', hCB, hDE⟩⟩
  obtain ⟨x₀, hx₀⟩ := M₀.isComplexBalanced_def.mp hCB₀
  obtain ⟨M', hCB', hsub', hDE'⟩ :=
    exists_isComplexBalancedSteadyState_subset_sourceComplexes hx₀ hDE₀
  exact ⟨M', M'.isComplexBalanced_def.mpr ⟨x₀, hCB'⟩, hsub', hDE'⟩

/-- A mass-action system `M` is dynamically equivalent to some complex-balanced mass-action system
iff it is dynamically equivalent to one using only complexes in `M.network.complexes`. -/
theorem exists_dynamicallyEquiv_isComplexBalanced_iff_subset_complexes (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.IsComplexBalanced ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.IsComplexBalanced ∧
        M'.network.complexes ⊆ M.network.complexes ∧ M.DynamicallyEquiv M') :=
  ⟨fun h ↦ let ⟨M', hCB, hs, hDE⟩ :=
      M.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_sourceComplexes.mp h
    ⟨M', hCB, hs.trans M.network.sourceComplexes_subset_complexes, hDE⟩,
   fun ⟨M', hCB, _, hDE⟩ ↦ ⟨M', hCB, hDE⟩⟩

/-- A mass-action system `M` is dynamically equivalent to some detailed-balanced mass-action system
iff it is dynamically equivalent to one whose complexes lie in `M.network.sourceComplexes`. -/
theorem exists_dynamicallyEquiv_isDetailedBalanced_iff_subset_sourceComplexes
    (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.IsDetailedBalanced ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.IsDetailedBalanced ∧
        M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M') := by
  refine ⟨fun ⟨M₀, hDB₀, hDE₀⟩ ↦ ?_, fun ⟨M', hDB, _, hDE⟩ ↦ ⟨M', hDB, hDE⟩⟩
  obtain ⟨x₀, hx₀⟩ := M₀.isDetailedBalanced_def.mp hDB₀
  obtain ⟨M', hDB', hsub', hDE'⟩ :=
    exists_isDetailedBalancedSteadyState_subset_sourceComplexes hx₀ hDE₀
  exact ⟨M', M'.isDetailedBalanced_def.mpr ⟨x₀, hDB'⟩, hsub', hDE'⟩

/-- A mass-action system `M` is dynamically equivalent to some detailed-balanced mass-action system
iff it is dynamically equivalent to one using only complexes in `M.network.complexes`. -/
theorem exists_dynamicallyEquiv_isDetailedBalanced_iff_subset_complexes (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.IsDetailedBalanced ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.IsDetailedBalanced ∧
        M'.network.complexes ⊆ M.network.complexes ∧ M.DynamicallyEquiv M') :=
  ⟨fun h ↦ let ⟨M', hDB, hs, hDE⟩ :=
      M.exists_dynamicallyEquiv_isDetailedBalanced_iff_subset_sourceComplexes.mp h
    ⟨M', hDB, hs.trans M.network.sourceComplexes_subset_complexes, hDE⟩,
   fun ⟨M', hDB, _, hDE⟩ ↦ ⟨M', hDB, hDE⟩⟩

/-- A mass-action system `M` is dynamically equivalent to some weakly reversible mass-action system
iff it is dynamically equivalent to one using only complexes in `M.network.complexes`. -/
theorem exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_complexes (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.network.IsWeaklyReversible ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.network.IsWeaklyReversible ∧
        M'.network.complexes ⊆ M.network.complexes ∧ M.DynamicallyEquiv M') :=
  ⟨fun h ↦ let ⟨M', hWR, hs, hDE⟩ :=
      M.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes.mp h
    ⟨M', hWR, hs.trans M.network.sourceComplexes_subset_complexes, hDE⟩,
   fun ⟨M', hWR, _, hDE⟩ ↦ ⟨M', hWR, hDE⟩⟩

/-- A mass-action system `M` is dynamically equivalent to some reversible mass-action system iff it
is dynamically equivalent to one using only complexes in `M.network.complexes`. -/
theorem exists_dynamicallyEquiv_isReversible_iff_subset_complexes (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.network.IsReversible ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.network.IsReversible ∧
        M'.network.complexes ⊆ M.network.complexes ∧ M.DynamicallyEquiv M') :=
  ⟨fun h ↦ let ⟨M', hRev, hs, hDE⟩ :=
      M.exists_dynamicallyEquiv_isReversible_iff_subset_sourceComplexes.mp h
    ⟨M', hRev, hs.trans M.network.sourceComplexes_subset_complexes, hDE⟩,
   fun ⟨M', hRev, _, hDE⟩ ↦ ⟨M', hRev, hDE⟩⟩

end SupportReduction

/-! ### Nonlinear feasibility for complex-balanced and detailed-balanced realizations -/

section NonlinearFeasibilityCBDB
variable {n : ℕ}

private lemma sum_subtype_ne_eq_sum_finset {A : Type*} [AddCommMonoid A]
    {S : Finset (Fin n → ℝ)} {N : ℕ} (enum : Fin N ≃ S) (i : Fin N)
    (F : {j : Fin N // j ≠ i} → A) (f : (Fin n → ℝ) → A)
    (hf : f (enum i).1 = 0) (hF : ∀ j : {j : Fin N // j ≠ i}, F j = f (enum j.1).1) :
    ∑ j : {j : Fin N // j ≠ i}, F j = ∑ y ∈ S, f y := by
  calc
    ∑ j : {j : Fin N // j ≠ i}, F j
      = ∑ j : {j : Fin N // j ≠ i}, f (enum j.1).1 := Finset.sum_congr rfl fun j _ ↦ hF j
    _ = ∑ j ∈ Finset.univ.erase i, f (enum j).1 :=
        (Finset.sum_subtype (Finset.univ.erase i) (fun _ ↦ by simp) (fun j ↦ f (enum j).1)).symm
    _ = f (enum i).1 + ∑ j ∈ Finset.univ.erase i, f (enum j).1 := by rw [hf, zero_add]
    _ = ∑ j : Fin N, f (enum j).1 :=
        Finset.add_sum_erase Finset.univ (fun j ↦ f (enum j).1) (Finset.mem_univ i)
    _ = ∑ m : S, f m.1 := enum.sum_comp (fun m : S ↦ f m.1)
    _ = ∑ y ∈ S, f y := Finset.sum_coe_sort S f

private noncomputable def offDiagRateFun {S : Finset (Fin n → ℝ)} {N : ℕ}
    (enum : Fin N ≃ S) (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (u v : Fin n → ℝ) : ℝ := by
  classical exact
    if hu : u ∈ S then
      if hv : v ∈ S then
        if hij : enum.symm ⟨u, hu⟩ ≠ enum.symm ⟨v, hv⟩ then
          k' ⟨(enum.symm ⟨u, hu⟩, enum.symm ⟨v, hv⟩), hij⟩
        else 0
      else 0
    else 0

private lemma offDiagRateFun_nonneg {S : Finset (Fin n → ℝ)} {N : ℕ}
    (enum : Fin N ≃ S) {k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ}
    (hk' : ∀ p, 0 ≤ k' p) (u v : Fin n → ℝ) : 0 ≤ offDiagRateFun enum k' u v := by
  unfold offDiagRateFun; split_ifs; exacts [hk' _, le_rfl, le_rfl, le_rfl]

private lemma offDiagRateFun_enum_of_ne {S : Finset (Fin n → ℝ)} {N : ℕ}
    (enum : Fin N ≃ S) (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) {i j : Fin N} (hij : i ≠ j) :
    offDiagRateFun enum k' (enum i).1 (enum j).1 = k' ⟨(i, j), hij⟩ := by
  classical
  have hsi : enum.symm ⟨(enum i).1, (enum i).2⟩ = i := enum.symm_apply_apply i
  have hsj : enum.symm ⟨(enum j).1, (enum j).2⟩ = j := enum.symm_apply_apply j
  unfold offDiagRateFun; simp [(enum i).2, (enum j).2, hsi, hsj, hij]

private noncomputable def masOfOffDiagRates {S : Finset (Fin n → ℝ)} {N : ℕ}
    (enum : Fin N ≃ S) (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ)
    (hk' : ∀ p, 0 ≤ k' p) : MassActionSystem n := by
  classical exact
    { network :=
        { complexes := S
          reactions := S.offDiag.filter fun e ↦ 0 < offDiagRateFun enum k' e.1 e.2
          reactions_subset := fun _ he ↦
            let h := Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1; ⟨h.1, h.2.1⟩
          loopless := fun _ hy ↦ (Finset.mem_offDiag.mp (Finset.mem_filter.mp hy).1).2.2 rfl }
      rate := offDiagRateFun enum k'
      rate_pos := fun _ _ h ↦ (Finset.mem_filter.mp h).2
      rate_eq_zero_of_notMem := fun u v hnot ↦ by
        by_contra hnz
        have hpos := lt_of_le_of_ne (offDiagRateFun_nonneg enum hk' u v) (Ne.symm hnz)
        have hmem : u ∈ S ∧ v ∈ S ∧ u ≠ v := by
          unfold offDiagRateFun at hpos; split_ifs at hpos with hu hv hij
          · exact ⟨hu, hv, fun huv ↦ hij (by subst huv; rfl)⟩
          all_goals exact (lt_irrefl 0 hpos).elim
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr hmem, hpos⟩) }

private lemma dynamicallyEquiv_masOfOffDiagRates (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (hk' : ∀ p, 0 ≤ k' p)
    (hDE_vec : ∀ i : Fin N,
      ∑ j : {j : Fin N // j ≠ i}, k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
        M.netReactionVector (enum i).1) :
    M.DynamicallyEquiv (masOfOffDiagRates enum k' hk') := by
  let M' := masOfOffDiagRates enum k' hk'
  rw [dynamicallyEquiv_iff_forall_netReactionVector]; intro y₀
  by_cases hy₀ : y₀ ∈ M.network.sourceComplexes
  · let i : Fin N := enum.symm ⟨y₀, hy₀⟩
    have hi : (enum i).1 = y₀ := congrArg Subtype.val (enum.apply_symm_apply ⟨y₀, hy₀⟩)
    rw [← hi, ← hDE_vec i, M'.netReactionVector_def]
    exact sum_subtype_ne_eq_sum_finset enum i _
      (fun y ↦ M'.rate (enum i).1 y • (y - (enum i).1)) (by simp)
      fun j ↦ by rw [show M'.rate _ _ = _ from offDiagRateFun_enum_of_ne enum k' j.2.symm]
  · rw [M.netReactionVector_eq_zero_of_not_mem_sourceComplexes hy₀,
      M'.netReactionVector_eq_zero_of_not_mem_complexes hy₀]

private lemma sum_sourceComplexes_rate_smul_eq_netReactionVector {M M' : MassActionSystem n}
    (hsub : M'.network.complexes ⊆ M.network.sourceComplexes) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes) (i : Fin N) :
    ∑ j : {j : Fin N // j ≠ i},
      M'.rate (enum i).1 (enum j.1).1 • ((enum j.1).1 - (enum i).1) =
      M'.netReactionVector (enum i).1 := by
  rw [sum_subtype_ne_eq_sum_finset enum i _
    (fun y ↦ M'.rate (enum i).1 y • (y - (enum i).1)) (by simp) (fun _ ↦ rfl),
    M'.netReactionVector_def]
  exact (Finset.sum_subset hsub fun y _ hy ↦ by
    rw [M'.rate_eq_zero_of_notMem fun h ↦ hy (M'.network.snd_mem_complexes h), zero_smul]).symm

private lemma isComplexBalancedSteadyState_masOfOffDiagRates {S : Finset (Fin n → ℝ)} {N : ℕ}
    (enum : Fin N ≃ S) {k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} (hk' : ∀ p, 0 ≤ k' p)
    {x : Fin n → ℝ} (hx : IsPositiveVec x)
    (hbal : ∀ i : Fin N,
      ∑ j : {j : Fin N // j ≠ i}, k' ⟨(i, j.1), j.2.symm⟩ * monomialEval x (enum i).1 =
        ∑ j : {j : Fin N // j ≠ i}, k' ⟨(j.1, i), j.2⟩ * monomialEval x (enum j.1).1) :
    (masOfOffDiagRates enum k' hk').IsComplexBalancedSteadyState x := by
  let M' := masOfOffDiagRates enum k' hk'
  refine isComplexBalancedSteadyState_of_balance hx fun y₀ hy₀ ↦ ?_
  change y₀ ∈ S at hy₀
  change ∑ y' ∈ S, M'.rate y₀ y' * monomialEval x y₀ = ∑ y ∈ S, M'.rate y y₀ * monomialEval x y
  let i : Fin N := enum.symm ⟨y₀, hy₀⟩
  have hi : (enum i).1 = y₀ := congrArg Subtype.val (enum.apply_symm_apply ⟨y₀, hy₀⟩)
  rw [← hi,
    ← sum_subtype_ne_eq_sum_finset enum i
      (fun j ↦ k' ⟨(i, j.1), j.2.symm⟩ * monomialEval x (enum i).1)
      (fun y' ↦ M'.rate (enum i).1 y' * monomialEval x (enum i).1) (by simp [M'])
      (fun j ↦ by rw [show M'.rate _ _ = _ from offDiagRateFun_enum_of_ne enum k' j.2.symm]),
    ← sum_subtype_ne_eq_sum_finset enum i
      (fun j ↦ k' ⟨(j.1, i), j.2⟩ * monomialEval x (enum j.1).1)
      (fun y ↦ M'.rate y (enum i).1 * monomialEval x y) (by simp [M'])
      (fun j ↦ by rw [show M'.rate _ _ = _ from offDiagRateFun_enum_of_ne enum k' j.2])]
  exact hbal i

/-- Nonlinear feasibility predicate characterizing when off-diagonal nonnegative rate constants
`k'` on `M.network.sourceComplexes` and `x ∈ ℝⁿ` define a dynamically equivalent mass-action
realization of `M` having `x` as a complex-balanced steady state. -/
@[expose] def IsFeasibleCBMASSol (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i}, k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
      M.netReactionVector (enum i).1) ∧
  (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i}, k' ⟨(i, j.1), j.2.symm⟩ * monomialEval x (enum i).1 =
      ∑ j : {j : Fin N // j ≠ i}, k' ⟨(j.1, i), j.2⟩ * monomialEval x (enum j.1).1) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ k' p) ∧ IsPositiveVec x

/-- Definitional expansion of `MassActionSystem.IsFeasibleCBMASSol`. -/
theorem isFeasibleCBMASSol_def (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (x : Fin n → ℝ) :
    M.IsFeasibleCBMASSol enum k' x ↔
      (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i},
          k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) = M.netReactionVector (enum i).1) ∧
      (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i},
          k' ⟨(i, j.1), j.2.symm⟩ * monomialEval x (enum i).1 =
          ∑ j : {j : Fin N // j ≠ i}, k' ⟨(j.1, i), j.2⟩ * monomialEval x (enum j.1).1) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ k' p) ∧ IsPositiveVec x := Iff.rfl

/-- Any state `x` appearing in a feasible complex-balancing solution is a positive steady state of
`M`. -/
theorem IsFeasibleCBMASSol.isPositiveSteadyState {M : MassActionSystem n} {N : ℕ}
    {enum : Fin N ≃ M.network.sourceComplexes}
    {k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} {x : Fin n → ℝ}
    (h : M.IsFeasibleCBMASSol enum k' x) : M.IsPositiveSteadyState x :=
  let ⟨hDE_vec, hbal, hk', hx⟩ := h
  (dynamicallyEquiv_masOfOffDiagRates M enum k' hk' hDE_vec).isPositiveSteadyState_iff.mpr
    ((isComplexBalancedSteadyState_def _ x).mp
      (isComplexBalancedSteadyState_masOfOffDiagRates enum hk' hx hbal)).1

/-- At a fixed state `x`, `M.IsFeasibleCBMASSol enum k' x` is satisfiable in `k'` iff `M` is
dynamically equivalent to some mass-action system `M'` having `x` as a complex-balanced steady
state. -/
theorem exists_isFeasibleCBMASSol_at_state_iff (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes) (x : Fin n → ℝ) :
    (∃ k', M.IsFeasibleCBMASSol enum k' x) ↔
      ∃ M' : MassActionSystem n, M'.IsComplexBalancedSteadyState x ∧ M.DynamicallyEquiv M' := by
  constructor
  · rintro ⟨k', hDE_vec, hbal, hk', hx⟩
    exact ⟨masOfOffDiagRates enum k' hk',
      isComplexBalancedSteadyState_masOfOffDiagRates enum hk' hx hbal,
      dynamicallyEquiv_masOfOffDiagRates M enum k' hk' hDE_vec⟩
  · rintro ⟨M₀, hCB₀, hDE₀⟩
    obtain ⟨M', hCB', hsub', hDE'⟩ :=
      exists_isComplexBalancedSteadyState_subset_sourceComplexes hCB₀ hDE₀
    obtain ⟨hpos', hbal'⟩ := (M'.isComplexBalancedSteadyState_def x).mp hCB'
    refine ⟨fun p ↦ M'.rate (enum p.1.1).1 (enum p.1.2).1, fun i ↦ ?_, fun i ↦ ?_,
      fun _ ↦ M'.rate_nonneg _ _, (M'.isPositiveSteadyState_iff.mp hpos').1⟩
    · rw [sum_sourceComplexes_rate_smul_eq_netReactionVector hsub' enum i,
        (M.dynamicallyEquiv_iff_forall_netReactionVector.mp hDE' (enum i).1).symm]
    · rw [sum_subtype_ne_eq_sum_finset enum i _
          (fun y' ↦ M'.rate (enum i).1 y' * monomialEval x (enum i).1) (by simp) (fun _ ↦ rfl),
        sum_subtype_ne_eq_sum_finset enum i _
          (fun y ↦ M'.rate y (enum i).1 * monomialEval x y) (by simp) (fun _ ↦ rfl),
        ← Finset.sum_subset hsub' fun y' _ hy' ↦ by
          rw [M'.rate_eq_zero_of_notMem fun h ↦ hy' (M'.network.snd_mem_complexes h), zero_mul],
        ← Finset.sum_subset hsub' fun y _ hy ↦ by
          rw [M'.rate_eq_zero_of_notMem fun h ↦ hy (M'.network.fst_mem_complexes h), zero_mul]]
      by_cases hmem : (enum i).1 ∈ M'.network.complexes
      · exact hbal' (enum i).1 hmem
      · rw [Finset.sum_eq_zero fun y' _ ↦ by
            rw [M'.rate_eq_zero_of_notMem fun h ↦ hmem (M'.network.fst_mem_complexes h), zero_mul],
          Finset.sum_eq_zero fun y _ ↦ by
            rw [M'.rate_eq_zero_of_notMem fun h ↦ hmem (M'.network.snd_mem_complexes h), zero_mul]]

/-- **Nonlinear feasibility characterization of complex-balanced realizations**: for any
enumeration `enum : Fin N ≃ M.network.sourceComplexes`, `M.IsFeasibleCBMASSol enum k' x` admits a
solution `(k', x)` iff `M` is dynamically equivalent to some complex-balanced mass-action system. -/
theorem exists_isFeasibleCBMASSol_iff (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes) :
    (∃ k' x, M.IsFeasibleCBMASSol enum k' x) ↔
      ∃ M' : MassActionSystem n, M'.IsComplexBalanced ∧ M.DynamicallyEquiv M' := by
  rw [exists_comm]; simp_rw [M.exists_isFeasibleCBMASSol_at_state_iff enum]; rw [exists_comm]
  exact exists_congr fun M' ↦ by rw [M'.isComplexBalanced_def, exists_and_right]

/-- Nonlinear feasibility predicate characterizing when off-diagonal nonnegative rate constants
`k'` on `M.network.sourceComplexes` and `x ∈ ℝⁿ` define a dynamically equivalent mass-action
realization of `M` having `x` as a detailed-balanced steady state. -/
@[expose] def IsFeasibleDBMASSol (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i}, k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
      M.netReactionVector (enum i).1) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2},
    k' p * monomialEval x (enum p.1.1).1 =
      k' ⟨(p.1.2, p.1.1), p.2.symm⟩ * monomialEval x (enum p.1.2).1) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ k' p) ∧ IsPositiveVec x

/-- Definitional expansion of `MassActionSystem.IsFeasibleDBMASSol`. -/
theorem isFeasibleDBMASSol_def (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (x : Fin n → ℝ) :
    M.IsFeasibleDBMASSol enum k' x ↔
      (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i},
          k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) = M.netReactionVector (enum i).1) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, k' p * monomialEval x (enum p.1.1).1 =
          k' ⟨(p.1.2, p.1.1), p.2.symm⟩ * monomialEval x (enum p.1.2).1) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ k' p) ∧ IsPositiveVec x := Iff.rfl

/-- Every feasible detailed-balancing solution is also a feasible complex-balancing solution. -/
theorem IsFeasibleDBMASSol.isFeasibleCBMASSol {M : MassActionSystem n} {N : ℕ}
    {enum : Fin N ≃ M.network.sourceComplexes}
    {k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} {x : Fin n → ℝ}
    (h : M.IsFeasibleDBMASSol enum k' x) : M.IsFeasibleCBMASSol enum k' x :=
  ⟨h.1, fun i ↦ Finset.sum_congr rfl fun j _ ↦ h.2.1 ⟨(i, j.1), j.2.symm⟩, h.2.2.1, h.2.2.2⟩

/-- Any state `x` appearing in a feasible detailed-balancing solution is a positive steady state of
`M`. -/
theorem IsFeasibleDBMASSol.isPositiveSteadyState {M : MassActionSystem n} {N : ℕ}
    {enum : Fin N ≃ M.network.sourceComplexes}
    {k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} {x : Fin n → ℝ}
    (h : M.IsFeasibleDBMASSol enum k' x) : M.IsPositiveSteadyState x :=
  h.isFeasibleCBMASSol.isPositiveSteadyState

/-- At a fixed state `x`, `M.IsFeasibleDBMASSol enum k' x` is satisfiable in `k'` iff `M` is
dynamically equivalent to some mass-action system `M'` having `x` as a detailed-balanced steady
state. -/
theorem exists_isFeasibleDBMASSol_at_state_iff (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes) (x : Fin n → ℝ) :
    (∃ k', M.IsFeasibleDBMASSol enum k' x) ↔
      ∃ M' : MassActionSystem n, M'.IsDetailedBalancedSteadyState x ∧ M.DynamicallyEquiv M' := by
  constructor
  · rintro ⟨k', h⟩
    have hCB := isComplexBalancedSteadyState_masOfOffDiagRates enum h.2.2.1 h.2.2.2
      h.isFeasibleCBMASSol.2.1
    let M' := masOfOffDiagRates enum k' h.2.2.1
    refine ⟨M', M'.isDetailedBalancedSteadyState_iff_forall.mpr
      ⟨((M'.isComplexBalancedSteadyState_def x).mp hCB).1, fun u v ↦ ?_⟩,
      dynamicallyEquiv_masOfOffDiagRates M enum k' h.2.2.1 h.1⟩
    change offDiagRateFun enum k' u v * monomialEval x u =
      offDiagRateFun enum k' v u * monomialEval x v
    unfold offDiagRateFun
    by_cases hu : u ∈ M.network.sourceComplexes
    · by_cases hv : v ∈ M.network.sourceComplexes
      · let i := enum.symm ⟨u, hu⟩
        let j := enum.symm ⟨v, hv⟩
        have hi : (enum i).1 = u := congrArg Subtype.val (enum.apply_symm_apply ⟨u, hu⟩)
        have hj : (enum j).1 = v := congrArg Subtype.val (enum.apply_symm_apply ⟨v, hv⟩)
        by_cases hij : i = j
        · rw [← hi, ← hj, hij]
        · rw [← hi, ← hj]
          change offDiagRateFun enum k' (enum i).1 (enum j).1 * monomialEval x (enum i).1 =
            offDiagRateFun enum k' (enum j).1 (enum i).1 * monomialEval x (enum j).1
          rw [offDiagRateFun_enum_of_ne enum k' hij,
            offDiagRateFun_enum_of_ne enum k' (Ne.symm hij)]
          exact h.2.1 ⟨(i, j), hij⟩
      · simp [hu, hv]
    · simp [hu]
  · rintro ⟨M₀, hDB₀, hDE₀⟩
    obtain ⟨M', hDB', hsub', hDE'⟩ :=
      exists_isDetailedBalancedSteadyState_subset_sourceComplexes hDB₀ hDE₀
    obtain ⟨hpos', hbal'⟩ := M'.isDetailedBalancedSteadyState_iff_forall.mp hDB'
    refine ⟨fun p ↦ M'.rate (enum p.1.1).1 (enum p.1.2).1, fun i ↦ ?_,
      fun p ↦ hbal' (enum p.1.1).1 (enum p.1.2).1, fun _ ↦ M'.rate_nonneg _ _,
      (M'.isPositiveSteadyState_iff.mp hpos').1⟩
    rw [sum_sourceComplexes_rate_smul_eq_netReactionVector hsub' enum i,
      (M.dynamicallyEquiv_iff_forall_netReactionVector.mp hDE' (enum i).1).symm]

/-- **Nonlinear feasibility characterization of detailed-balanced realizations**: for any
enumeration `enum : Fin N ≃ M.network.sourceComplexes`, `M.IsFeasibleDBMASSol enum k' x` admits a
solution `(k', x)` iff `M` is dynamically equivalent to some detailed-balanced mass-action
system. -/
theorem exists_isFeasibleDBMASSol_iff (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes) :
    (∃ k' x, M.IsFeasibleDBMASSol enum k' x) ↔
      ∃ M' : MassActionSystem n, M'.IsDetailedBalanced ∧ M.DynamicallyEquiv M' := by
  rw [exists_comm]; simp_rw [M.exists_isFeasibleDBMASSol_at_state_iff enum]; rw [exists_comm]
  exact exists_congr fun M' ↦ by rw [M'.isDetailedBalanced_def, exists_and_right]

end NonlinearFeasibilityCBDB

end MassActionSystem

/-! ### Single-diagonal reversible square network (`reversibleSquareDiag13Network`) -/

namespace ReactionNetwork

section SingleDiagonalSquare

/-- The 4-complex, 10-reaction reversible square network on `{sqY1, sqY2, sqY3, sqY4}` consisting
of the four reversible boundary sides together with the single reversible diagonal `sqY1 ⇌ sqY3`. -/
@[expose] noncomputable def reversibleSquareDiag13Network : ReactionNetwork 2 := by
  classical exact
    { complexes := {sqY1, sqY2, sqY3, sqY4}
      reactions := {(sqY1, sqY2), (sqY2, sqY1), (sqY2, sqY3), (sqY3, sqY2),
        (sqY3, sqY4), (sqY4, sqY3), (sqY4, sqY1), (sqY1, sqY4), (sqY1, sqY3), (sqY3, sqY1)}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
            ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def] at h }

@[simp] theorem mem_complexes_reversibleSquareDiag13Network (y : Fin 2 → ℝ) :
    y ∈ reversibleSquareDiag13Network.complexes ↔
      y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 := by
  classical simp [reversibleSquareDiag13Network]

@[simp] theorem mem_reactions_reversibleSquareDiag13Network (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ reversibleSquareDiag13Network.reactions ↔
      e = (sqY1, sqY2) ∨ e = (sqY2, sqY1) ∨ e = (sqY2, sqY3) ∨ e = (sqY3, sqY2) ∨
      e = (sqY3, sqY4) ∨ e = (sqY4, sqY3) ∨ e = (sqY4, sqY1) ∨ e = (sqY1, sqY4) ∨
      e = (sqY1, sqY3) ∨ e = (sqY3, sqY1) := by
  classical simp [reversibleSquareDiag13Network]

/-- The single-diagonal reversible square network has `4` complexes. -/
theorem card_complexes_reversibleSquareDiag13Network :
    reversibleSquareDiag13Network.complexes.card = 4 := by
  have heq : reversibleSquareDiag13Network.complexes = reversibleCompleteFourNetwork.complexes := by
    ext y; simp
  rw [heq, card_complexes_reversibleCompleteFourNetwork]

/-- The single-diagonal reversible square network has `10` directed reactions. -/
theorem card_reactions_reversibleSquareDiag13Network :
    reversibleSquareDiag13Network.reactions.card = 10 := by
  unfold reversibleSquareDiag13Network; dsimp only
  repeat rw [Finset.card_insert_of_notMem (by
    norm_num [Finset.mem_insert, Finset.mem_singleton, sqY1_def, sqY2_def, sqY3_def, sqY4_def])]
  simp

/-- The single-diagonal square network `reversibleSquareDiag13Network` is reversible. -/
theorem isReversible_reversibleSquareDiag13Network :
    reversibleSquareDiag13Network.IsReversible := by
  intro y y' hy; rw [mem_reactions_reversibleSquareDiag13Network] at hy ⊢
  rcases hy with h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp

/-- Every reaction of `reversibleSquareDiag13Network` belongs to
`reversibleCompleteFourNetwork.reactions`. -/
theorem reactions_reversibleSquareDiag13Network_subset :
    reversibleSquareDiag13Network.reactions ⊆ reversibleCompleteFourNetwork.reactions := fun _ he ↦
  (mem_reactions_reversibleCompleteFourNetwork _).mpr
    ⟨(mem_complexes_reversibleCompleteFourNetwork _).mpr <|
        (mem_complexes_reversibleSquareDiag13Network _).mp
          (reversibleSquareDiag13Network.fst_mem_complexes he),
      (mem_complexes_reversibleCompleteFourNetwork _).mpr <|
        (mem_complexes_reversibleSquareDiag13Network _).mp
          (reversibleSquareDiag13Network.snd_mem_complexes he),
      reversibleSquareDiag13Network.ne_of_mem_reactions he⟩

/-- The stoichiometric subspace of `reversibleSquareDiag13Network` is all of `ℝ²`. -/
theorem stoichiometricSubspace_reversibleSquareDiag13Network :
    reversibleSquareDiag13Network.stoichiometricSubspace = ⊤ := by
  rw [eq_top_iff]; intro v _
  have h14 := reversibleSquareDiag13Network.stoichiometricSubspace.smul_mem (1 / 3 : ℝ)
    (reversibleSquareDiag13Network.sub_mem_stoichiometricSubspace_of_mem_reactions
      (y := sqY1) (y' := sqY4) (by simp))
  have h12 := reversibleSquareDiag13Network.stoichiometricSubspace.smul_mem (1 / 2 : ℝ)
    (reversibleSquareDiag13Network.sub_mem_stoichiometricSubspace_of_mem_reactions
      (y := sqY1) (y' := sqY2) (by simp))
  have hv : v = v 0 • ((1 / 3 : ℝ) • (sqY4 - sqY1)) + v 1 • ((1 / 2 : ℝ) • (sqY2 - sqY1)) := by
    ext i; fin_cases i <;> norm_num [sqY1_def, sqY2_def, sqY4_def]
  rw [hv]
  exact reversibleSquareDiag13Network.stoichiometricSubspace.add_mem
    (reversibleSquareDiag13Network.stoichiometricSubspace.smul_mem (v 0) h14)
    (reversibleSquareDiag13Network.stoichiometricSubspace.smul_mem (v 1) h12)

/-- The single-diagonal reversible square network has `1` linkage class. -/
theorem numLinkageClasses_reversibleSquareDiag13Network :
    reversibleSquareDiag13Network.numLinkageClasses = 1 := by
  let u₀ : reversibleSquareDiag13Network.complexes := ⟨sqY1, by simp⟩
  refine numLinkageClasses_eq_one_of_forall_toWCC_eq u₀ fun ⟨y, hy⟩ ↦ ?_
  rcases (mem_complexes_reversibleSquareDiag13Network y).mp hy with rfl | rfl | rfl | rfl
  · rfl
  · exact (Digraph.toWCC_eq_of_adj (u := u₀) (v := ⟨sqY2, by simp⟩) (by simp [u₀])).symm
  · exact (Digraph.toWCC_eq_of_adj (u := u₀) (v := ⟨sqY3, by simp⟩) (by simp [u₀])).symm
  · exact (Digraph.toWCC_eq_of_adj (u := u₀) (v := ⟨sqY4, by simp⟩) (by simp [u₀])).symm

/-- The single-diagonal reversible square network `reversibleSquareDiag13Network` has deficiency
`δ = 4 - 1 - 2 = 1`. -/
theorem deficiency_reversibleSquareDiag13Network :
    reversibleSquareDiag13Network.deficiency = 1 := by
  rw [deficiency_def, card_complexes_reversibleSquareDiag13Network,
    numLinkageClasses_reversibleSquareDiag13Network,
    stoichiometricRank_eq_of_stoichiometricSubspace_eq_top
      stoichiometricSubspace_reversibleSquareDiag13Network]

end SingleDiagonalSquare

end ReactionNetwork

/-! ### Parameter characterization on the two-target square mass-action family -/

namespace MassActionSystem

section TwoTargetSquareCharacterization

/-- Parametric mass-action system on `twoTargetSquareNetwork` assigning positive rate constants
`k₁, k₂, k₃, k₄ > 0` to `sqY1 → sqY5`, `sqY2 → sqY5`, `sqY3 → sqY6`, and `sqY4 → sqY6`. -/
@[expose] noncomputable def twoTargetSquareParamMAS (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) : MassActionSystem 2 where
  network := twoTargetSquareNetwork
  rate y y' := by
    classical exact
      if (y, y') = (sqY1, sqY5) then k₁ else if (y, y') = (sqY2, sqY5) then k₂
      else if (y, y') = (sqY3, sqY6) then k₃ else if (y, y') = (sqY4, sqY6) then k₄ else 0
  rate_pos y y' h := by
    classical
    rcases (mem_reactions_twoTargetSquareNetwork (y, y')).mp h with he | he | he | he <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj he;
       norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def, hk₁, hk₂, hk₃, hk₄])
  rate_eq_zero_of_notMem y y' h := by
    classical rw [mem_reactions_twoTargetSquareNetwork] at h; push Not at h
    rcases h with ⟨h₁, h₂, h₃, h₄⟩; simp [h₁, h₂, h₃, h₄]

@[simp] theorem network_twoTargetSquareParamMAS (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).network = twoTargetSquareNetwork := rfl

@[simp] theorem twoTargetSquareParamMAS_rate_sqY1_sqY5 (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).rate sqY1 sqY5 = k₁ := by
  classical simp [twoTargetSquareParamMAS]

@[simp] theorem twoTargetSquareParamMAS_rate_sqY2_sqY5 (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).rate sqY2 sqY5 = k₂ := by
  classical norm_num [twoTargetSquareParamMAS, sqY1_def, sqY2_def]

@[simp] theorem twoTargetSquareParamMAS_rate_sqY3_sqY6 (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).rate sqY3 sqY6 = k₃ := by
  classical norm_num [twoTargetSquareParamMAS, sqY1_def, sqY2_def, sqY3_def, sqY5_def, sqY6_def]

@[simp] theorem twoTargetSquareParamMAS_rate_sqY4_sqY6 (k₁ k₂ k₃ k₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).rate sqY4 sqY6 = k₄ := by
  classical
  norm_num [twoTargetSquareParamMAS, sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def]

private lemma mem_sourceComplexes_twoTargetSquareNetwork_iff (y : Fin 2 → ℝ) :
    y ∈ twoTargetSquareNetwork.sourceComplexes ↔
      y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 := by
  rw [mem_sourceComplexes]; simp only [mem_reactions_twoTargetSquareNetwork, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨sqY5, .inl ⟨rfl, rfl⟩⟩, ⟨sqY5, .inr (.inl ⟨rfl, rfl⟩)⟩,
      ⟨sqY6, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩, ⟨sqY6, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩]

private lemma sourceComplexes_twoTargetSquareNetwork_eq :
    twoTargetSquareNetwork.sourceComplexes = reversibleCompleteFourNetwork.complexes := by
  ext y; rw [mem_sourceComplexes_twoTargetSquareNetwork_iff,
    mem_complexes_reversibleCompleteFourNetwork]

private lemma sum_complexes_four_sq {A : Type*} [AddCommMonoid A] (f : (Fin 2 → ℝ) → A) :
    ∑ y ∈ reversibleCompleteFourNetwork.complexes, f y =
      f sqY1 + f sqY2 + f sqY3 + f sqY4 := by
  classical
  have hset : reversibleCompleteFourNetwork.complexes = {sqY1, sqY2, sqY3, sqY4} := by ext y; simp
  rw [hset]
  repeat rw [Finset.sum_insert (by
    norm_num [Finset.mem_insert, Finset.mem_singleton, sqY1_def, sqY2_def, sqY3_def, sqY4_def])]
  rw [Finset.sum_singleton]; abel

private lemma netFluxVector_eq_single_of_unique_out {F : FluxSystem 2}
    (y₀ y₁ : Fin 2 → ℝ) (hmem : (y₀, y₁) ∈ F.network.reactions)
    (huniq : ∀ y, (y₀, y) ∈ F.network.reactions → y = y₁) :
    F.netFluxVector y₀ = F.flux y₀ y₁ • (y₁ - y₀) := by
  rw [FluxSystem.netFluxVector_def]
  refine Finset.sum_eq_single y₁ (fun y _ hy ↦ ?_)
    (fun hnot ↦ (hnot (F.network.snd_mem_complexes hmem)).elim)
  rw [F.flux_eq_zero_of_notMem fun h ↦ hy (huniq y h), zero_smul]

private lemma netFluxVector_twoTargetSquare_corners {F : FluxSystem 2}
    (hF : F.network = twoTargetSquareNetwork) :
    F.netFluxVector sqY1 = ![F.flux sqY1 sqY5, F.flux sqY1 sqY5] ∧
    F.netFluxVector sqY2 = ![F.flux sqY2 sqY5, -F.flux sqY2 sqY5] ∧
    F.netFluxVector sqY3 = ![-F.flux sqY3 sqY6, -F.flux sqY3 sqY6] ∧
    F.netFluxVector sqY4 = ![-F.flux sqY4 sqY6, F.flux sqY4 sqY6] := by
  have huniq : ∀ (u w : Fin 2 → ℝ),
      ((u = sqY1 ∨ u = sqY2) ∧ w = sqY5 ∨ (u = sqY3 ∨ u = sqY4) ∧ w = sqY6) →
      ∀ y, (u, y) ∈ F.network.reactions → y = w := fun u w hmem y huy ↦ by
    rw [hF, mem_reactions_twoTargetSquareNetwork] at huy
    rcases hmem with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
      (rcases huy with h | h | h | h <;>
        norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def] at h; exact h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [netFluxVector_eq_single_of_unique_out sqY1 sqY5 (by rw [hF]; simp)
      (huniq sqY1 sqY5 (.inl ⟨.inl rfl, rfl⟩))]
    ext i; fin_cases i <;> norm_num [sqY1_def, sqY5_def]
  · rw [netFluxVector_eq_single_of_unique_out sqY2 sqY5 (by rw [hF]; simp)
      (huniq sqY2 sqY5 (.inl ⟨.inr rfl, rfl⟩))]
    ext i; fin_cases i <;> norm_num [sqY2_def, sqY5_def]
  · rw [netFluxVector_eq_single_of_unique_out sqY3 sqY6 (by rw [hF]; simp)
      (huniq sqY3 sqY6 (.inr ⟨.inl rfl, rfl⟩))]
    ext i; fin_cases i <;> norm_num [sqY3_def, sqY6_def]
  · rw [netFluxVector_eq_single_of_unique_out sqY4 sqY6 (by rw [hF]; simp)
      (huniq sqY4 sqY6 (.inr ⟨.inr rfl, rfl⟩))]
    ext i; fin_cases i <;> norm_num [sqY4_def, sqY6_def]

private lemma twoTargetSquare_flux_bounds_of_fluxEquiv {F F' : FluxSystem 2}
    (hF : F.network = twoTargetSquareNetwork)
    (hsub : F'.network.complexes ⊆ twoTargetSquareNetwork.sourceComplexes)
    (hCB : F'.IsComplexBalanced) (hFE : F.FluxEquiv F') :
    F.flux sqY1 sqY5 = F.flux sqY3 sqY6 ∧ F.flux sqY2 sqY5 = F.flux sqY4 sqY6 ∧
    (1 / 5 : ℝ) * F.flux sqY2 sqY5 ≤ F.flux sqY1 sqY5 ∧
    F.flux sqY1 sqY5 ≤ 5 * F.flux sqY2 sqY5 := by
  have hsub4 : F'.network.complexes ⊆ reversibleCompleteFourNetwork.complexes :=
    sourceComplexes_twoTargetSquareNetwork_eq ▸ hsub
  obtain ⟨hn1, hn2, hn3, hn4⟩ := netFluxVector_twoTargetSquare_corners hF
  have hss : F.stoichiometricSum = 0 :=
    FluxSystem.isSteadyStateFlux_iff.mp (hFE.isSteadyStateFlux_iff.mpr hCB.isSteadyStateFlux)
  rw [F.stoichiometricSum_eq_sum_sourceComplexes, hF, sourceComplexes_twoTargetSquareNetwork_eq,
    sum_complexes_four_sq, hn1, hn2, hn3, hn4] at hss
  have hss0 := congr_fun hss 0; have hss1 := congr_fun hss 1
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hss0 hss1
  have hJ13 : F.flux sqY1 sqY5 = F.flux sqY3 sqY6 := by linarith
  have hJ24 : F.flux sqY2 sqY5 = F.flux sqY4 sqY6 := by linarith
  have hnet' : ∀ u : Fin 2 → ℝ, F'.netFluxVector u =
      F'.flux u sqY1 • (sqY1 - u) + F'.flux u sqY2 • (sqY2 - u) +
      F'.flux u sqY3 • (sqY3 - u) + F'.flux u sqY4 • (sqY4 - u) := fun u ↦ by
    rw [FluxSystem.netFluxVector_def, Finset.sum_subset hsub4 fun y _ hy ↦ by
      rw [F'.flux_eq_zero_of_notMem fun h ↦ hy (F'.network.snd_mem_complexes h), zero_smul],
      sum_complexes_four_sq]
  have hbal1 : F'.flux sqY1 sqY2 + F'.flux sqY1 sqY3 + F'.flux sqY1 sqY4 =
      F'.flux sqY2 sqY1 + F'.flux sqY3 sqY1 + F'.flux sqY4 sqY1 := by
    have hb := FluxSystem.isComplexBalanced_iff_forall.mp hCB sqY1
    rwa [FluxSystem.outFlux_def, Finset.sum_subset hsub4 fun y _ hy ↦
        F'.flux_eq_zero_of_notMem fun h ↦ hy (F'.network.snd_mem_complexes h),
      sum_complexes_four_sq, F'.flux_self_eq_zero, zero_add,
      FluxSystem.inFlux_def, Finset.sum_subset hsub4 fun y _ hy ↦
        F'.flux_eq_zero_of_notMem fun h ↦ hy (F'.network.fst_mem_complexes h),
      sum_complexes_four_sq, F'.flux_self_eq_zero, zero_add] at hb
  have hfe := FluxSystem.fluxEquiv_iff_forall.mp hFE
  have h10 := congr_fun ((hnet' sqY1).symm.trans ((hfe sqY1).symm.trans hn1)) 0
  have h11 := congr_fun ((hnet' sqY1).symm.trans ((hfe sqY1).symm.trans hn1)) 1
  have h20 := congr_fun ((hnet' sqY2).symm.trans ((hfe sqY2).symm.trans hn2)) 0
  have h21 := congr_fun ((hnet' sqY2).symm.trans ((hfe sqY2).symm.trans hn2)) 1
  have h30 := congr_fun ((hnet' sqY3).symm.trans ((hfe sqY3).symm.trans hn3)) 0
  have h40 := congr_fun ((hnet' sqY4).symm.trans ((hfe sqY4).symm.trans hn4)) 0
  have nn13 := F'.flux_nonneg sqY1 sqY3; have nn14 := F'.flux_nonneg sqY1 sqY4
  have nn23 := F'.flux_nonneg sqY2 sqY3; have nn24 := F'.flux_nonneg sqY2 sqY4
  have nn31 := F'.flux_nonneg sqY3 sqY1; have nn32 := F'.flux_nonneg sqY3 sqY2
  have nn41 := F'.flux_nonneg sqY4 sqY1; have nn42 := F'.flux_nonneg sqY4 sqY2
  simp only [sqY1_def, sqY2_def, sqY3_def, sqY4_def] at h10 h11 h20 h21 h30 h40 hbal1 hJ13 hJ24 ⊢
  simp only [sqY1_def, sqY2_def, sqY3_def, sqY4_def] at nn13 nn14 nn23 nn24 nn31 nn32 nn41 nn42
  norm_num at h10 h11 h20 h21 h30 h40
  exact ⟨hJ13, hJ24, by linarith, by linarith⟩

private noncomputable def squareBalancedFluxVal (J₁ J₂ : ℝ) (u v : Fin 2 → ℝ) : ℝ := by
  classical
  let d₁ := max 0 ((5 / 12 : ℝ) * (J₁ - J₂))
  let d₂ := max 0 ((5 / 12 : ℝ) * (J₂ - J₁))
  exact
    if (u, v) ∈ reversibleCompleteFourNetwork.reactions then
      if (u, v) = (sqY1, sqY2) ∨ (u, v) = (sqY3, sqY4) then J₁ / 2 - d₁
      else if (u, v) = (sqY1, sqY4) ∨ (u, v) = (sqY3, sqY2) then J₁ / 3 - d₁
      else if (u, v) = (sqY1, sqY3) ∨ (u, v) = (sqY3, sqY1) then d₁
      else if (u, v) = (sqY2, sqY1) ∨ (u, v) = (sqY4, sqY3) then J₂ / 2 - d₂
      else if (u, v) = (sqY2, sqY3) ∨ (u, v) = (sqY4, sqY1) then J₂ / 3 - d₂
      else d₂
    else 0

private lemma squareBalancedFluxVal_nonneg {J₁ J₂ : ℝ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hlo : (1 / 5 : ℝ) * J₂ ≤ J₁) (hhi : J₁ ≤ 5 * J₂) (u v : Fin 2 → ℝ) :
    0 ≤ squareBalancedFluxVal J₁ J₂ u v := by
  unfold squareBalancedFluxVal
  have hd1_le : max 0 ((5 / 12 : ℝ) * (J₁ - J₂)) ≤ J₁ / 3 := max_le (by linarith) (by linarith)
  have hd2_le : max 0 ((5 / 12 : ℝ) * (J₂ - J₁)) ≤ J₂ / 3 := max_le (by linarith) (by linarith)
  have hd1_nn : 0 ≤ max 0 ((5 / 12 : ℝ) * (J₁ - J₂)) := le_max_left _ _
  have hd2_nn : 0 ≤ max 0 ((5 / 12 : ℝ) * (J₂ - J₁)) := le_max_left _ _
  dsimp only; split_ifs <;> linarith

private noncomputable def squareBalancedFluxSystem (J₁ J₂ : ℝ) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hlo : (1 / 5 : ℝ) * J₂ ≤ J₁) (hhi : J₁ ≤ 5 * J₂) : FluxSystem 2 := by
  classical exact
    { network :=
        { complexes := reversibleCompleteFourNetwork.complexes
          reactions := reversibleCompleteFourNetwork.reactions.filter fun e ↦
            0 < squareBalancedFluxVal J₁ J₂ e.1 e.2
          reactions_subset := fun _ he ↦
            reversibleCompleteFourNetwork.reactions_subset (Finset.mem_filter.mp he).1
          loopless := fun y hy ↦
            reversibleCompleteFourNetwork.loopless y (Finset.mem_filter.mp hy).1 }
      flux := squareBalancedFluxVal J₁ J₂
      flux_pos := fun _ _ h ↦ (Finset.mem_filter.mp h).2
      flux_eq_zero_of_notMem := fun u v hnot ↦ by
        by_contra hnz
        have hpos := lt_of_le_of_ne (squareBalancedFluxVal_nonneg hJ₁ hJ₂ hlo hhi u v) (Ne.symm hnz)
        have hoff : (u, v) ∈ reversibleCompleteFourNetwork.reactions := by
          unfold squareBalancedFluxVal at hpos; dsimp only at hpos
          by_cases hm : (u, v) ∈ reversibleCompleteFourNetwork.reactions
          · exact hm
          · simp [hm] at hpos
        exact hnot (Finset.mem_filter.mpr ⟨hoff, hpos⟩) }

private lemma isComplexBalanced_squareBalancedFluxSystem {J₁ J₂ : ℝ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hlo : (1 / 5 : ℝ) * J₂ ≤ J₁) (hhi : J₁ ≤ 5 * J₂) :
    (squareBalancedFluxSystem J₁ J₂ hJ₁ hJ₂ hlo hhi).IsComplexBalanced := by
  have hdiff : max 0 ((5 / 12 : ℝ) * (J₁ - J₂)) - max 0 ((5 / 12 : ℝ) * (J₂ - J₁)) =
      (5 / 12 : ℝ) * (J₁ - J₂) := by
    rcases le_total J₁ J₂ with hle | hge
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  intro y₀ hy₀; rw [FluxSystem.outFlux_def, FluxSystem.inFlux_def]
  change ∑ y ∈ reversibleCompleteFourNetwork.complexes, squareBalancedFluxVal J₁ J₂ y₀ y =
    ∑ y ∈ reversibleCompleteFourNetwork.complexes, squareBalancedFluxVal J₁ J₂ y y₀
  rw [sum_complexes_four_sq, sum_complexes_four_sq]
  rcases (mem_complexes_reversibleCompleteFourNetwork y₀).mp hy₀ with rfl | rfl | rfl | rfl <;>
    (unfold squareBalancedFluxVal; dsimp only;
     norm_num [mem_reactions_reversibleCompleteFourNetwork,
       mem_complexes_reversibleCompleteFourNetwork, sqY1_def, sqY2_def, sqY3_def, sqY4_def];
     linarith)

private lemma fluxEquiv_squareBalancedFluxSystem {F : FluxSystem 2}
    (hF : F.network = twoTargetSquareNetwork) {J₁ J₂ : ℝ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hlo : (1 / 5 : ℝ) * J₂ ≤ J₁) (hhi : J₁ ≤ 5 * J₂)
    (heq1 : F.flux sqY1 sqY5 = J₁) (heq2 : F.flux sqY2 sqY5 = J₂)
    (heq3 : F.flux sqY3 sqY6 = J₁) (heq4 : F.flux sqY4 sqY6 = J₂) :
    F.FluxEquiv (squareBalancedFluxSystem J₁ J₂ hJ₁ hJ₂ hlo hhi) := by
  let F' := squareBalancedFluxSystem J₁ J₂ hJ₁ hJ₂ hlo hhi
  obtain ⟨hn1, hn2, hn3, hn4⟩ := netFluxVector_twoTargetSquare_corners hF
  rw [FluxSystem.fluxEquiv_iff_forall]; intro y₀
  by_cases hy₀ : y₀ ∈ reversibleCompleteFourNetwork.complexes
  · change F.netFluxVector y₀ =
      ∑ y ∈ reversibleCompleteFourNetwork.complexes, squareBalancedFluxVal J₁ J₂ y₀ y • (y - y₀)
    rw [sum_complexes_four_sq]
    rcases (mem_complexes_reversibleCompleteFourNetwork y₀).mp hy₀ with rfl | rfl | rfl | rfl
    · rw [hn1, heq1]; ext i; fin_cases i <;>
        (unfold squareBalancedFluxVal; dsimp only;
         norm_num [mem_reactions_reversibleCompleteFourNetwork,
           mem_complexes_reversibleCompleteFourNetwork, sqY1_def, sqY2_def, sqY3_def, sqY4_def];
         ring)
    · rw [hn2, heq2]; ext i; fin_cases i <;>
        (unfold squareBalancedFluxVal; dsimp only;
         norm_num [mem_reactions_reversibleCompleteFourNetwork,
           mem_complexes_reversibleCompleteFourNetwork, sqY1_def, sqY2_def, sqY3_def, sqY4_def];
         ring)
    · rw [hn3, heq3]; ext i; fin_cases i <;>
        (unfold squareBalancedFluxVal; dsimp only;
         norm_num [mem_reactions_reversibleCompleteFourNetwork,
           mem_complexes_reversibleCompleteFourNetwork, sqY1_def, sqY2_def, sqY3_def, sqY4_def];
         ring)
    · rw [hn4, heq4]; ext i; fin_cases i <;>
        (unfold squareBalancedFluxVal; dsimp only;
         norm_num [mem_reactions_reversibleCompleteFourNetwork,
           mem_complexes_reversibleCompleteFourNetwork, sqY1_def, sqY2_def, sqY3_def, sqY4_def];
         ring)
  · have hy₀_src : y₀ ∉ F.network.sourceComplexes := by
      rwa [hF, sourceComplexes_twoTargetSquareNetwork_eq]
    rw [F.netFluxVector_eq_zero_of_not_mem_sourceComplexes hy₀_src,
      F'.netFluxVector_eq_zero_of_not_mem_complexes hy₀]

private lemma monomialEval_sqY_corners (x : Fin 2 → ℝ) :
    monomialEval x sqY1 = 1 ∧ monomialEval x sqY2 = (x 1) ^ 2 ∧
    monomialEval x sqY3 = (x 0) ^ 3 * (x 1) ^ 2 ∧ monomialEval x sqY4 = (x 0) ^ 3 :=
  ⟨by rw [monomialEval_fin_two, sqY1_def]; norm_num,
   by rw [monomialEval_fin_two, sqY2_def]; norm_num,
   by rw [monomialEval_fin_two, sqY3_def]; norm_num,
   by rw [monomialEval_fin_two, sqY4_def]; norm_num⟩

private lemma exists_state_of_param_bounds {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hlo : 1 / 25 ≤ (k₁ * k₃) / (k₂ * k₄)) (hhi : (k₁ * k₃) / (k₂ * k₄) ≤ 25) :
    ∃ x : Fin 2 → ℝ, IsPositiveVec x ∧ k₃ * ((x 0) ^ 3 * (x 1) ^ 2) = k₁ ∧
      k₄ * (x 0) ^ 3 = k₂ * (x 1) ^ 2 ∧ 0 < k₂ * (x 1) ^ 2 ∧
      (1 / 5 : ℝ) * (k₂ * (x 1) ^ 2) ≤ k₁ ∧ k₁ ≤ 5 * (k₂ * (x 1) ^ 2) ∧
      (k₂ * (x 1) ^ 2) ^ 2 = (k₁ * k₂ * k₄) / k₃ := by
  have hfrac_pos : 0 < (k₁ * k₄) / (k₂ * k₃) := div_pos (mul_pos hk₁ hk₄) (mul_pos hk₂ hk₃)
  let v : ℝ := Real.sqrt ((k₁ * k₄) / (k₂ * k₃))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hfrac_pos
  have hv_sq : v ^ 2 = (k₁ * k₄) / (k₂ * k₃) := Real.sq_sqrt hfrac_pos.le
  let u : ℝ := (k₂ / k₄) * v
  have hu_pos : 0 < u := mul_pos (div_pos hk₂ hk₄) hv_pos
  let x₁ : ℝ := u ^ ((1 : ℝ) / 3); let x₂ : ℝ := Real.sqrt v
  have hx₁_cube : x₁ ^ 3 = u := by
    rw [← Real.rpow_natCast x₁ 3, ← Real.rpow_mul hu_pos.le]; norm_num
  have hx₂_sq : x₂ ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hk₂_ne := hk₂.ne'; have hk₃_ne := hk₃.ne'; have hk₄_ne := hk₄.ne'
  have hJ3 : k₃ * (u * v) = k₁ := by
    have hkuv : k₃ * (u * v) = (k₂ * k₃ / k₄) * v ^ 2 := by dsimp [u]; ring
    rw [hkuv, hv_sq]; field_simp
  have hJ4 : k₄ * u = k₂ * v := by dsimp [u]; field_simp
  have hJ2_pos : 0 < k₂ * v := mul_pos hk₂ hv_pos
  have hJ2_sq : (k₂ * v) ^ 2 = (k₁ * k₂ * k₄) / k₃ := by
    have hsq : (k₂ * v) ^ 2 = k₂ ^ 2 * v ^ 2 := by ring
    rw [hsq, hv_sq]; field_simp
  have hk24_pos : 0 < k₂ * k₄ := mul_pos hk₂ hk₄
  have hlo' := (le_div_iff₀ hk24_pos).mp hlo; have hhi' := (div_le_iff₀ hk24_pos).mp hhi
  have hsq_lo : ((1 / 5 : ℝ) * (k₂ * v)) ^ 2 ≤ k₁ ^ 2 := by
    have hmul : (1 / 25 : ℝ) * ((k₁ * k₂ * k₄) / k₃) ≤ k₁ ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hk₃]; nlinarith
    nlinarith [hJ2_sq, hmul]
  have hsq_hi : k₁ ^ 2 ≤ (5 * (k₂ * v)) ^ 2 := by
    have hmul : k₁ ^ 2 ≤ 25 * ((k₁ * k₂ * k₄) / k₃) := by
      rw [mul_div_assoc', le_div_iff₀ hk₃]; nlinarith
    nlinarith [hJ2_sq, hmul]
  refine ⟨![x₁, x₂], isPositiveVec_pair (Real.rpow_pos_of_pos hu_pos _)
    (Real.sqrt_pos.mpr hv_pos), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx₁_cube, hx₂_sq]
  exacts [hJ3, hJ4, hJ2_pos, by nlinarith [hsq_lo, hk₁, hJ2_pos],
    by nlinarith [hsq_hi, hk₁, hJ2_pos], hJ2_sq]

/-- **Complete parameter characterization for complex-balanced realizations on the two-target
square network**: `twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄` is dynamically equivalent
to some complex-balanced mass-action system if and only if
`1 / 25 ≤ (k₁ * k₃) / (k₂ * k₄) ∧ (k₁ * k₃) / (k₂ * k₄) ≤ 25`. -/
theorem twoTargetSquareParamMAS_exists_isComplexBalanced_iff
    (k₁ k₂ k₃ k₄ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (∃ M' : MassActionSystem 2, M'.IsComplexBalanced ∧
      (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).DynamicallyEquiv M') ↔
      1 / 25 ≤ (k₁ * k₃) / (k₂ * k₄) ∧ (k₁ * k₃) / (k₂ * k₄) ≤ 25 := by
  let M := twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄
  constructor
  · intro h
    obtain ⟨M', hCB', hsub', hDE'⟩ :=
      M.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_sourceComplexes.mp h
    obtain ⟨x, hxCB⟩ := M'.isComplexBalanced_def.mp hCB'
    have hx :=
      (M'.isPositiveSteadyState_iff.mp ((M'.isComplexBalancedSteadyState_def x).mp hxCB).1).1
    obtain ⟨h13, h24, hlo, hhi⟩ := twoTargetSquare_flux_bounds_of_fluxEquiv
      (M.network_toFluxSystem x hx) hsub' ((M'.isComplexBalanced_toFluxSystem_iff x hx).mpr hxCB)
      ((M.dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv M').mp hDE' x hx)
    obtain ⟨hm1, hm2, hm3, hm4⟩ := monomialEval_sqY_corners x
    simp only [M, toFluxSystem_flux, twoTargetSquareParamMAS_rate_sqY1_sqY5,
      twoTargetSquareParamMAS_rate_sqY2_sqY5, twoTargetSquareParamMAS_rate_sqY3_sqY6,
      twoTargetSquareParamMAS_rate_sqY4_sqY6, hm1, hm2, hm3, hm4, mul_one] at h13 h24 hlo hhi
    have huv_pos : 0 < (x 0) ^ 3 * (x 1) ^ 2 := mul_pos (pow_pos (hx 0) 3) (pow_pos (hx 1) 2)
    have hJ1_sq : k₁ ^ 2 = (k₁ * k₃) * ((x 0) ^ 3 * (x 1) ^ 2) := by nlinarith [h13]
    have hJ2_sq : (k₂ * (x 1) ^ 2) ^ 2 = (k₂ * k₄) * ((x 0) ^ 3 * (x 1) ^ 2) := by nlinarith [h24]
    have hk24_pos : 0 < k₂ * k₄ := mul_pos hk₂ hk₄
    have hkv_pos : 0 < k₂ * (x 1) ^ 2 := mul_pos hk₂ (pow_pos (hx 1) 2)
    refine ⟨(le_div_iff₀ hk24_pos).mpr ?_, (div_le_iff₀ hk24_pos).mpr ?_⟩
    · have hsq : ((1 / 5 : ℝ) * (k₂ * (x 1) ^ 2)) ^ 2 ≤ k₁ ^ 2 := by nlinarith [hlo, hkv_pos, hk₁]
      nlinarith [hsq, hJ1_sq, hJ2_sq, huv_pos]
    · have hsq : k₁ ^ 2 ≤ (5 * (k₂ * (x 1) ^ 2)) ^ 2 := by nlinarith [hhi, hkv_pos, hk₁]
      nlinarith [hsq, hJ1_sq, hJ2_sq, huv_pos]
  · rintro ⟨hlo, hhi⟩
    obtain ⟨x, hx, hJ3, hJ4, hJ2_pos, hJlo, hJhi, _⟩ :=
      exists_state_of_param_bounds hk₁ hk₂ hk₃ hk₄ hlo hhi
    obtain ⟨hm1, hm2, hm3, hm4⟩ := monomialEval_sqY_corners x
    obtain ⟨M', _, hDE', hxCB'⟩ :=
      M.exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv x hx
        (squareBalancedFluxSystem k₁ (k₂ * (x 1) ^ 2) hk₁ hJ2_pos hJlo hJhi)
        (fluxEquiv_squareBalancedFluxSystem (M.network_toFluxSystem x hx) hk₁ hJ2_pos hJlo hJhi
          (by simp [M, hm1]) (by simp [M, hm2]) (by simp [M, hm3, hJ3]) (by simp [M, hm4, hJ4]))
        (isComplexBalanced_squareBalancedFluxSystem hk₁ hJ2_pos hJlo hJhi)
    exact ⟨M', M'.isComplexBalanced_def.mpr ⟨x, hxCB'⟩, hDE'⟩

/-- **Nonlinear feasibility parameter criterion on the two-target square network**: for any
enumeration `enum : Fin N ≃ twoTargetSquareNetwork.sourceComplexes`, `IsFeasibleCBMASSol` for
`twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄` is solvable if and only if
`1 / 25 ≤ (k₁ * k₃) / (k₂ * k₄) ∧ (k₁ * k₃) / (k₂ * k₄) ≤ 25`. -/
theorem twoTargetSquareParamMAS_exists_isFeasibleCBMASSol_iff
    (k₁ k₂ k₃ k₄ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    {N : ℕ} (enum : Fin N ≃ twoTargetSquareNetwork.sourceComplexes) :
    (∃ k' x,
      (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).IsFeasibleCBMASSol enum k' x) ↔
      1 / 25 ≤ (k₁ * k₃) / (k₂ * k₄) ∧ (k₁ * k₃) / (k₂ * k₄) ≤ 25 := by
  rw [(twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).exists_isFeasibleCBMASSol_iff enum,
    twoTargetSquareParamMAS_exists_isComplexBalanced_iff]

/-- In the strict regime `1 < (k₁ * k₃) / (k₂ * k₄) < 25`, `twoTargetSquareParamMAS` admits a
dynamically equivalent complex-balanced realization whose underlying network is the deficiency-`1`
single-diagonal reversible square `ReactionNetwork.reversibleSquareDiag13Network`. -/
theorem twoTargetSquareParamMAS_exists_isComplexBalanced_reversibleSquareDiag13
    (k₁ k₂ k₃ k₄ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hgt : 1 < (k₁ * k₃) / (k₂ * k₄)) (hlt : (k₁ * k₃) / (k₂ * k₄) < 25) :
    ∃ M' : MassActionSystem 2, M'.network = reversibleSquareDiag13Network ∧ M'.IsComplexBalanced ∧
      (twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄).DynamicallyEquiv M' := by
  let M := twoTargetSquareParamMAS k₁ k₂ k₃ k₄ hk₁ hk₂ hk₃ hk₄
  obtain ⟨x, hx, hJ3, hJ4, hJ2_pos, hJlo, hJhi, hJ2_sq⟩ :=
    exists_state_of_param_bounds hk₁ hk₂ hk₃ hk₄ (by linarith) hlt.le
  obtain ⟨hm1, hm2, hm3, hm4⟩ := monomialEval_sqY_corners x
  let J₂ := k₂ * (x 1) ^ 2
  have hk24_pos : 0 < k₂ * k₄ := mul_pos hk₂ hk₄
  have hgt' : k₂ * k₄ < k₁ * k₃ := by simpa using (lt_div_iff₀ hk24_pos).mp hgt
  have hlt' : k₁ * k₃ < 25 * (k₂ * k₄) := (div_lt_iff₀ hk24_pos).mp hlt
  have hJ2_lt_J1 : J₂ < k₁ := by
    have hsq : J₂ ^ 2 < k₁ ^ 2 := by rw [hJ2_sq, div_lt_iff₀ hk₃]; nlinarith [hk₁, hgt']
    nlinarith [hsq, hk₁, hJ2_pos]
  have hJ1_lt_5J2 : k₁ < 5 * J₂ := by
    have hsq : k₁ ^ 2 < (5 * J₂) ^ 2 := by
      have h25 : (5 * J₂) ^ 2 = 25 * ((k₁ * k₂ * k₄) / k₃) := by
        calc (5 * J₂) ^ 2 = 25 * J₂ ^ 2 := by ring
          _ = 25 * ((k₁ * k₂ * k₄) / k₃) := by rw [hJ2_sq]
      rw [h25, mul_div_assoc', lt_div_iff₀ hk₃]; nlinarith [hk₁, hlt']
    nlinarith [hsq, hk₁, hJ2_pos]
  let F' := squareBalancedFluxSystem k₁ J₂ hk₁ hJ2_pos hJlo hJhi
  obtain ⟨M', hnet', hDE', hxCB'⟩ :=
    M.exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv x hx F'
      (fluxEquiv_squareBalancedFluxSystem (M.network_toFluxSystem x hx) hk₁ hJ2_pos hJlo hJhi
        (by simp [M, hm1]) (by simp [M, hm2]) (by simp [M, hm3, hJ3]) (by simp [M, hm4, hJ4]))
      (isComplexBalanced_squareBalancedFluxSystem hk₁ hJ2_pos hJlo hJhi)
  refine ⟨M', hnet'.trans ?_, M'.isComplexBalanced_def.mpr ⟨x, hxCB'⟩, hDE'⟩
  have hd1_eq : max 0 ((5 / 12 : ℝ) * (k₁ - J₂)) = (5 / 12 : ℝ) * (k₁ - J₂) :=
    max_eq_right (by linarith)
  have hd2_eq : max 0 ((5 / 12 : ℝ) * (J₂ - k₁)) = 0 := max_eq_left (by linarith)
  refine ReactionNetwork.ext (by ext y; simp [F', squareBalancedFluxSystem]) ?_
  ext e; change e ∈ reversibleCompleteFourNetwork.reactions.filter _ ↔ _; rw [Finset.mem_filter]
  constructor
  · rintro ⟨he, hpos⟩
    obtain ⟨h1, h2, hne⟩ := (mem_reactions_reversibleCompleteFourNetwork e).mp he
    rcases e with ⟨u, v⟩; dsimp only at h1 h2 hne hpos
    unfold squareBalancedFluxVal at hpos; dsimp only at hpos
    rw [mem_reactions_reversibleSquareDiag13Network]
    rcases (mem_complexes_reversibleCompleteFourNetwork u).mp h1 with rfl | rfl | rfl | rfl <;>
      rcases (mem_complexes_reversibleCompleteFourNetwork v).mp h2 with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (hne rfl).elim
      | (simp; done)
      | (norm_num [mem_reactions_reversibleCompleteFourNetwork,
          mem_complexes_reversibleCompleteFourNetwork,
          sqY1_def, sqY2_def, sqY3_def, sqY4_def] at hpos;
         linarith)
  · intro he; refine ⟨reactions_reversibleSquareDiag13Network_subset he, ?_⟩
    unfold squareBalancedFluxVal; dsimp only
    have hm : (e.1, e.2) ∈ reversibleCompleteFourNetwork.reactions := by
      simpa only [Prod.mk.eta] using reactions_reversibleSquareDiag13Network_subset he
    simp only [hm, ↓reduceIte, hd1_eq, hd2_eq]
    rcases (mem_reactions_reversibleSquareDiag13Network e).mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def]; linarith)

end TwoTargetSquareCharacterization

/-! ### Decoupled nonlinear feasibility for weakly reversible realizations -/

section NonlinearFeasibilityWR
variable {n : ℕ}

/-- Nonlinear feasibility predicate characterizing when off-diagonal nonnegative rate constants
`k'` on `M.network.sourceComplexes` and positive edge-scaling parameters `α > 0` yield a
dynamically equivalent weakly reversible mass-action realization of `M`. -/
@[expose] def IsFeasibleWRMASSol (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' α : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) : Prop :=
  (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i}, k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
      M.netReactionVector (enum i).1) ∧
  (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i}, α ⟨(i, j.1), j.2.symm⟩ * k' ⟨(i, j.1), j.2.symm⟩ =
      ∑ j : {j : Fin N // j ≠ i}, α ⟨(j.1, i), j.2⟩ * k' ⟨(j.1, i), j.2⟩) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ k' p) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 < α p)

/-- Definitional expansion of `MassActionSystem.IsFeasibleWRMASSol`. -/
theorem isFeasibleWRMASSol_def (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes)
    (k' α : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) :
    M.IsFeasibleWRMASSol enum k' α ↔
      (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i},
          k' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) = M.netReactionVector (enum i).1) ∧
      (∀ i : Fin N, ∑ j : {j : Fin N // j ≠ i},
          α ⟨(i, j.1), j.2.symm⟩ * k' ⟨(i, j.1), j.2.symm⟩ =
          ∑ j : {j : Fin N // j ≠ i}, α ⟨(j.1, i), j.2⟩ * k' ⟨(j.1, i), j.2⟩) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ k' p) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 < α p) := Iff.rfl

/-- **Nonlinear feasibility characterization of weakly reversible realizations**: for any
enumeration `enum : Fin N ≃ M.network.sourceComplexes`, `M.IsFeasibleWRMASSol enum k' α` admits a
solution `(k', α)` iff `M` is dynamically equivalent to some weakly reversible mass-action
system. -/
theorem exists_isFeasibleWRMASSol_iff (M : MassActionSystem n) {N : ℕ}
    (enum : Fin N ≃ M.network.sourceComplexes) :
    (∃ k' α, M.IsFeasibleWRMASSol enum k' α) ↔
      ∃ M' : MassActionSystem n, M'.network.IsWeaklyReversible ∧ M.DynamicallyEquiv M' := by
  constructor
  · rintro ⟨k', α, hDE_vec, hα_bal, hk', hα⟩
    let M' := masOfOffDiagRates enum k' hk'
    let k'' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ := fun p ↦ α p * k' p
    have hk'' : ∀ p, 0 ≤ k'' p := fun p ↦ mul_nonneg (hα p).le (hk' p)
    let M'' := masOfOffDiagRates enum k'' hk''
    have hCB'' : M''.IsComplexBalanced := M''.isComplexBalanced_def.mpr
      ⟨1, isComplexBalancedSteadyState_masOfOffDiagRates enum hk'' isPositiveVec_one fun i ↦ by
        simpa only [monomialEval_one_left, mul_one] using hα_bal i⟩
    have hnet_eq : M''.network = M'.network := by
      refine ReactionNetwork.ext rfl ?_; ext e
      change e ∈ M.network.sourceComplexes.offDiag.filter _ ↔
        e ∈ M.network.sourceComplexes.offDiag.filter _
      simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      unfold offDiagRateFun; split_ifs with hu hv hij
      · exact mul_pos_iff_of_pos_left (hα _)
      all_goals rfl
    exact ⟨M', hnet_eq ▸ hCB''.isWeaklyReversible,
      dynamicallyEquiv_masOfOffDiagRates M enum k' hk' hDE_vec⟩
  · intro h
    obtain ⟨M', hWR', hsub', hDE'⟩ :=
      M.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes.mp h
    obtain ⟨F, hFnet, hFCB⟩ := hWR'.exists_isComplexBalanced
    classical
    let k' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ :=
      fun p ↦ M'.rate (enum p.1.1).1 (enum p.1.2).1
    let α : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ := fun p ↦
      if ((enum p.1.1).1, (enum p.1.2).1) ∈ M'.network.reactions then
        F.flux (enum p.1.1).1 (enum p.1.2).1 / M'.rate (enum p.1.1).1 (enum p.1.2).1
      else 1
    have hprod : ∀ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        α p * k' p = F.flux (enum p.1.1).1 (enum p.1.2).1 := fun p ↦ by
      dsimp only [α, k']; split_ifs with hmem
      · exact div_mul_cancel₀ _ (M'.rate_pos hmem).ne'
      · rw [one_mul, M'.rate_eq_zero_of_notMem hmem, F.flux_eq_zero_of_notMem (hFnet ▸ hmem)]
    have hFsub : F.network.complexes ⊆ M.network.sourceComplexes := hFnet ▸ hsub'
    refine ⟨k', α, fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ M'.rate_nonneg _ _, fun p ↦ ?_⟩
    · rw [sum_sourceComplexes_rate_smul_eq_netReactionVector hsub' enum i,
        (M.dynamicallyEquiv_iff_forall_netReactionVector.mp hDE' (enum i).1).symm]
    · simp_rw [hprod]
      rw [sum_subtype_ne_eq_sum_finset enum i _
          (fun y ↦ F.flux (enum i).1 y) (by simp) (fun _ ↦ rfl),
        sum_subtype_ne_eq_sum_finset enum i _
          (fun y ↦ F.flux y (enum i).1) (by simp) (fun _ ↦ rfl),
        ← Finset.sum_subset hFsub fun y _ hy ↦
          F.flux_eq_zero_of_notMem fun hm ↦ hy (F.network.snd_mem_complexes hm),
        ← Finset.sum_subset hFsub fun y _ hy ↦
          F.flux_eq_zero_of_notMem fun hm ↦ hy (F.network.fst_mem_complexes hm),
        ← FluxSystem.outFlux_def, ← FluxSystem.inFlux_def]
      exact FluxSystem.isComplexBalanced_iff_forall.mp hFCB (enum i).1
    · dsimp only [α]; split_ifs with hmem
      · exact div_pos (F.flux_pos (hFnet ▸ hmem)) (M'.rate_pos hmem)
      · exact zero_lt_one

end NonlinearFeasibilityWR

/-! ### Weak-reversibility obstruction on the Lotka–Volterra system -/

section LotkaVolterraObstruction

private lemma mem_sourceComplexes_lotkaVolterraNetwork_iff (y : Fin 2 → ℝ) :
    y ∈ lotkaVolterraNetwork.sourceComplexes ↔ y = ![1, 0] ∨ y = ![1, 1] ∨ y = ![0, 1] := by
  rw [mem_sourceComplexes]; simp only [mem_reactions_lotkaVolterraNetwork, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨![2, 0], .inl ⟨rfl, rfl⟩⟩, ⟨![0, 2], .inr (.inl ⟨rfl, rfl⟩)⟩,
      ⟨![0, 0], .inr (.inr ⟨rfl, rfl⟩)⟩]

private lemma lotkaVolterraMAS_netReactionVector_one_zero (k₁ k₂ k₃ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    (lotkaVolterraMAS k₁ k₂ k₃ hk₁ hk₂ hk₃).netReactionVector ![1, 0] = ![k₁, 0] := by
  classical
  let M := lotkaVolterraMAS k₁ k₂ k₃ hk₁ hk₂ hk₃
  let S : Finset (Fin 2 → ℝ) := {![1, 0], ![1, 1], ![0, 1]}
  have hS : M.network.sourceComplexes ⊆ S := fun y hy ↦ by
    rw [network_lotkaVolterraMAS, mem_sourceComplexes_lotkaVolterraNetwork_iff] at hy
    simpa [S] using hy
  let w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦
    if y = ![1, 0] then ![k₁, 0] else if y = ![1, 1] then ![-k₂, k₂] else ![0, -k₃]
  have hfeq : ∀ x : Fin 2 → ℝ, IsPositiveVec x →
      ∑ y ∈ S, monomialEval x y • M.netReactionVector y =
        ∑ y ∈ S, monomialEval x y • w y := fun x hx ↦ by
    rw [← M.vectorField_eq_sum_of_sourceComplexes_subset x hS,
      lotkaVolterraMAS_vectorField k₁ k₂ k₃ hk₁ hk₂ hk₃ hx]
    repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
    rw [Finset.sum_singleton]
    have hm1 : monomialEval x ![1, 0] = x 0 := by rw [monomialEval_fin_two]; simp
    have hm2 : monomialEval x ![1, 1] = x 0 * x 1 := by rw [monomialEval_fin_two]; simp
    have hm3 : monomialEval x ![0, 1] = x 1 := by rw [monomialEval_fin_two]; simp
    rw [hm1, hm2, hm3]; ext i; fin_cases i <;> (dsimp only [w]; norm_num; ring)
  simpa [w] using sum_monomialEval_smul_eq_iff.mp hfeq ![1, 0] (by simp [S])

/-- No planar Lotka–Volterra mass-action system `lotkaVolterraMAS k₁ k₂ k₃` (`k₁, k₂, k₃ > 0`) is
dynamically equivalent to a weakly reversible mass-action system. -/
theorem not_exists_dynamicallyEquiv_isWeaklyReversible_lotkaVolterraMAS
    (k₁ k₂ k₃ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ¬ ∃ M' : MassActionSystem 2, M'.network.IsWeaklyReversible ∧
      (lotkaVolterraMAS k₁ k₂ k₃ hk₁ hk₂ hk₃).DynamicallyEquiv M' := by
  let M := lotkaVolterraMAS k₁ k₂ k₃ hk₁ hk₂ hk₃
  intro h
  obtain ⟨M', _, hsub', hDE'⟩ :=
    M.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes.mp h
  have hvec := congr_fun (dynamicallyEquiv_iff_forall_netReactionVector.mp hDE' ![1, 0]) 0
  rw [lotkaVolterraMAS_netReactionVector_one_zero, Matrix.cons_val_zero] at hvec
  have hle : (M'.netReactionVector ![1, 0]) 0 ≤ 0 := by
    rw [M'.netReactionVector_def, Finset.sum_apply]; refine Finset.sum_nonpos fun y hy ↦ ?_
    have hysrc := hsub' hy
    rw [network_lotkaVolterraMAS, mem_sourceComplexes_lotkaVolterraNetwork_iff] at hysrc
    have hy0 : y 0 - (![1, 0] : Fin 2 → ℝ) 0 ≤ 0 := by
      rcases hysrc with rfl | rfl | rfl <;> norm_num
    simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos (M'.rate_nonneg ![1, 0] y) hy0
  linarith

end LotkaVolterraObstruction

end MassActionSystem

end Papers.arxiv_1812_06214
