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

public import Papers.arxiv_1812_06214.FluxSystems

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_1812_06214.FluxElimination

/-!
# Linear Feasibility Characterizations for Complex- and Detailed-Balanced Flux Equivalence

This module formalizes Section 5.1 of Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient
Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems*
(`arXiv:1812.06214v4`):

1. **Linear feasibility systems (`IsFeasibleCBFluxSol`, `IsFeasibleDBFluxSol`)**: over any
   enumeration `enum : Fin N ≃ F.network.sourceComplexes`, linear feasibility on `ℝ^{N² - N}`
   characterizes flux equivalence to complex-balanced and detailed-balanced flux systems.
2. **Planar four-reaction benchmark (Example 5.1)**: on `ReactionNetwork.twoTargetSquareNetwork`,
   `twoTargetSquareFlux J₁ J₂ J₃ J₄` is flux equivalent to a complex-balanced system iff
   `J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5` (including both closed boundary endpoints;
   realized on a subnetwork of `ReactionNetwork.reversibleCompleteFourNetwork`), and
   detailed-balanced iff `J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄`.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

- `FluxSystem.IsFeasibleCBFluxSol`, `FluxSystem.IsFeasibleDBFluxSol`,
  `FluxSystem.IsFeasibleDBFluxSol.isFeasibleCBFluxSol`
- `FluxSystem.sourceComplexesEnum`, `FluxSystem.exists_sourceComplexes_enum`,
  `FluxSystem.exists_isFeasibleCBFluxSol_iff`, `FluxSystem.exists_isFeasibleDBFluxSol_iff`,
  `FluxSystem.IsFeasibleCBFluxSol.isSteadyStateFlux`,
  `FluxSystem.netFluxVector_eq_sum_sourceOnly_of_productComplexes_subset`
- `FluxSystem.twoTargetSquareSourceEnum`, `FluxSystem.twoTargetSquareFlux`,
  `FluxSystem.twoTargetSquareFlux_isSteadyStateFlux_iff`,
  `FluxSystem.twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff`,
  `FluxSystem.twoTargetSquareFlux_exists_isComplexBalanced_iff`,
  `FluxSystem.twoTargetSquareFlux_exists_isComplexBalanced_subnetwork`,
  `FluxSystem.twoTargetSquareFlux_exists_isFeasibleDBFluxSol_iff`,
  `FluxSystem.twoTargetSquareFlux_exists_isDetailedBalanced_iff`,
  `FluxSystem.twoTargetSquareFlux_exists_isDetailedBalanced_subnetwork`

## Source correspondence (`arXiv:1812.06214v4`, Section 5.1)

- Eqs. (17), (18a), (19): `IsFeasibleCBFluxSol`, `exists_sourceComplexes_enum`,
  `exists_isFeasibleCBFluxSol_iff`,
  `netFluxVector_eq_sum_sourceOnly_of_productComplexes_subset`.
- Example 5.1, Eq. (20): `twoTargetSquareSourceEnum`, `twoTargetSquareFlux`,
  `twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff`,
  `twoTargetSquareFlux_exists_isComplexBalanced_iff`,
  `twoTargetSquareFlux_exists_isComplexBalanced_subnetwork`.
- Remark and Eq. (18b): `IsFeasibleDBFluxSol`, `exists_isFeasibleDBFluxSol_iff`,
  `twoTargetSquareFlux_exists_isFeasibleDBFluxSol_iff`,
  `twoTargetSquareFlux_exists_isDetailedBalanced_iff`,
  `twoTargetSquareFlux_exists_isDetailedBalanced_subnetwork`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset

namespace FluxSystem

section FeasibilitySystems
variable {n : ℕ}

/-- Linear feasibility conditions on an off-diagonal flux vector
`J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ` over an enumeration `enum` of
`F.network.sourceComplexes` for flux equivalence to a complex-balanced flux system: net flux
matching at each source complex, vertex flux balance at each source complex, and coordinatewise
nonnegativity. -/
@[expose] def IsFeasibleCBFluxSol (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) : Prop :=
  (∀ i : Fin N,
    ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
      F.netFluxVector (enum i).1) ∧
  (∀ i : Fin N,
    ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ =
      ∑ j : {j : Fin N // j ≠ i}, J' ⟨(j.1, i), j.2⟩) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p)

/-- Unfolding equation for `FluxSystem.IsFeasibleCBFluxSol`. -/
lemma isFeasibleCBFluxSol_def (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) :
    F.IsFeasibleCBFluxSol enum J' =
      ((∀ i : Fin N,
        ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
          F.netFluxVector (enum i).1) ∧
      (∀ i : Fin N,
        ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ =
          ∑ j : {j : Fin N // j ≠ i}, J' ⟨(j.1, i), j.2⟩) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p)) := rfl

/-- Linear feasibility conditions on an off-diagonal flux vector
`J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ` over an enumeration `enum` of
`F.network.sourceComplexes` for flux equivalence to a detailed-balanced flux system: net flux
matching at each source complex, pairwise symmetry `J'_{y_i → y_j} = J'_{y_j → y_i}`, and
coordinatewise nonnegativity. -/
@[expose] def IsFeasibleDBFluxSol (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) : Prop :=
  (∀ i : Fin N,
    ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
      F.netFluxVector (enum i).1) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, J' p = J' ⟨(p.1.2, p.1.1), p.2.symm⟩) ∧
  (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p)

/-- Unfolding equation for `FluxSystem.IsFeasibleDBFluxSol`. -/
lemma isFeasibleDBFluxSol_def (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) :
    F.IsFeasibleDBFluxSol enum J' =
      ((∀ i : Fin N,
        ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1) =
          F.netFluxVector (enum i).1) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, J' p = J' ⟨(p.1.2, p.1.1), p.2.symm⟩) ∧
      (∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p)) := rfl

/-- Every detailed-balanced feasible flux solution is also a complex-balanced feasible flux
solution. -/
theorem IsFeasibleDBFluxSol.isFeasibleCBFluxSol {F : FluxSystem n} {N : ℕ}
    {enum : Fin N ≃ F.network.sourceComplexes}
    {J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} (h : F.IsFeasibleDBFluxSol enum J') :
    F.IsFeasibleCBFluxSol enum J' :=
  ⟨h.1, fun i ↦ Finset.sum_congr rfl fun j _ ↦ h.2.1 ⟨(i, j.1), j.2.symm⟩, h.2.2⟩

/-- Canonical enumeration `Fin |V_{G,s}| ≃ F.network.sourceComplexes` of the source complexes of any
flux system `F`. -/
@[expose] noncomputable def sourceComplexesEnum (F : FluxSystem n) :
    Fin F.network.sourceComplexes.card ≃ F.network.sourceComplexes :=
  ((Fintype.equivFin F.network.sourceComplexes).trans
    (finCongr (Fintype.card_coe F.network.sourceComplexes))).symm

/-- Every flux system admits an enumeration `Fin |V_{G,s}| ≃ F.network.sourceComplexes` of its
source complexes without auxiliary hypotheses. -/
theorem exists_sourceComplexes_enum (F : FluxSystem n) :
    Nonempty (Fin F.network.sourceComplexes.card ≃ F.network.sourceComplexes) :=
  ⟨F.sourceComplexesEnum⟩

private lemma sum_fin_eq_sum_ne {N : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin N)
    (φ : Fin N → M) (hi : φ i = 0) :
    ∑ k : Fin N, φ k = ∑ j : {j : Fin N // j ≠ i}, φ j.1 := by
  rw [← Finset.sum_erase_add Finset.univ φ (Finset.mem_univ i), hi, add_zero]
  refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_finset_eq_sum_fin {N : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Finset (Fin n → ℝ)) (enum : Fin N ≃ s) (f : (Fin n → ℝ) → M) :
    ∑ y ∈ s, f y = ∑ k : Fin N, f (enum k).1 := by
  rw [← Finset.sum_coe_sort s f, ← Equiv.sum_comp enum (fun x ↦ f x.1)]

private noncomputable def candidateFlux (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) (u v : Fin n → ℝ) : ℝ := by
  classical exact
    if hu : u ∈ F.network.sourceComplexes then
      if hv : v ∈ F.network.sourceComplexes then
        if huv : u ≠ v then
          J' ⟨(enum.symm ⟨u, hu⟩, enum.symm ⟨v, hv⟩),
            fun heq ↦ huv (congrArg Subtype.val (enum.symm.injective heq))⟩
        else 0
      else 0
    else 0

private lemma candidateFlux_nonneg {F : FluxSystem n} {N : ℕ}
    {enum : Fin N ≃ F.network.sourceComplexes}
    {J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} (hnn : ∀ p, 0 ≤ J' p) (u v : Fin n → ℝ) :
    0 ≤ candidateFlux F enum J' u v := by
  classical unfold candidateFlux; split_ifs; exacts [hnn _, le_rfl, le_rfl, le_rfl]

private lemma candidateFlux_enum_of_ne (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ) {i j : Fin N} (hij : i ≠ j) :
    candidateFlux F enum J' (enum i).1 (enum j).1 = J' ⟨(i, j), hij⟩ := by
  classical have hne : (enum i).1 ≠ (enum j).1 := fun h ↦ hij (enum.injective (Subtype.ext h))
  unfold candidateFlux
  simp only [(enum i).2, (enum j).2, hne, ne_eq, not_false_eq_true, ↓reduceDIte]
  congr 1; apply Subtype.ext; exact Prod.ext (enum.symm_apply_apply i) (enum.symm_apply_apply j)

private lemma candidateFlux_comm {F : FluxSystem n} {N : ℕ}
    {enum : Fin N ≃ F.network.sourceComplexes}
    {J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ}
    (hsym : ∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, J' p = J' ⟨(p.1.2, p.1.1), p.2.symm⟩)
    (u v : Fin n → ℝ) : candidateFlux F enum J' u v = candidateFlux F enum J' v u := by
  classical
  by_cases hu : u ∈ F.network.sourceComplexes <;> by_cases hv : v ∈ F.network.sourceComplexes
  · by_cases huv : u ≠ v
    · unfold candidateFlux
      simp only [hu, hv, huv, huv.symm, ne_eq, not_false_eq_true, ↓reduceDIte]; exact hsym _
    · push Not at huv; subst huv; rfl
  · unfold candidateFlux; simp [hu, hv]
  · unfold candidateFlux; simp [hu, hv]
  · unfold candidateFlux; simp [hu]

private noncomputable def realizeFeasibleFluxSol (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes) (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ)
    (hnn : ∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p) : FluxSystem n where
  network :=
    { complexes := F.network.sourceComplexes
      reactions := by
        classical exact F.network.sourceComplexes.offDiag.filter fun e ↦
          0 < candidateFlux F enum J' e.1 e.2
      reactions_subset := fun _ he ↦ by
        classical have hoff := (Finset.mem_filter.mp he).1
        exact ⟨(Finset.mem_offDiag.mp hoff).1, (Finset.mem_offDiag.mp hoff).2.1⟩
      loopless := fun _ hy ↦ by
        classical exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hy).1).2.2 rfl }
  flux := candidateFlux F enum J'
  flux_pos _ _ huv := by classical exact (Finset.mem_filter.mp huv).2
  flux_eq_zero_of_notMem u v huv := by
    classical
    by_cases hu : u ∈ F.network.sourceComplexes <;> by_cases hv : v ∈ F.network.sourceComplexes
    · by_cases hne : u ≠ v
      · have hoff : (u, v) ∈ F.network.sourceComplexes.offDiag :=
          Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩
        exact le_antisymm
          (not_lt.mp fun hp ↦ huv (Finset.mem_filter.mpr ⟨hoff, hp⟩)) (candidateFlux_nonneg hnn u v)
      · push Not at hne; subst hne; simp [candidateFlux]
    · unfold candidateFlux; simp [hu, hv]
    · unfold candidateFlux; simp [hu]
    · unfold candidateFlux; simp [hu]

private lemma reactions_realizeFeasibleFluxSol_subset_offDiag (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes) (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ)
    (hnn : ∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p) :
    (realizeFeasibleFluxSol F enum J' hnn).network.reactions ⊆ F.network.sourceComplexes.offDiag :=
  fun _ he ↦ Finset.mem_offDiag.mpr
    ⟨((realizeFeasibleFluxSol F enum J' hnn).network.reactions_subset he).1,
     ((realizeFeasibleFluxSol F enum J' hnn).network.reactions_subset he).2,
     (realizeFeasibleFluxSol F enum J' hnn).network.ne_of_mem_reactions he⟩

private lemma realizeFeasibleFluxSol_sums_enum (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes) (J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ)
    (hnn : ∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, 0 ≤ J' p) (i : Fin N) :
    ((realizeFeasibleFluxSol F enum J' hnn).netFluxVector (enum i).1 =
      ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ • ((enum j.1).1 - (enum i).1)) ∧
    ((realizeFeasibleFluxSol F enum J' hnn).outFlux (enum i).1 =
      ∑ j : {j : Fin N // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩) ∧
    ((realizeFeasibleFluxSol F enum J' hnn).inFlux (enum i).1 =
      ∑ j : {j : Fin N // j ≠ i}, J' ⟨(j.1, i), j.2⟩) := by
  let F' := realizeFeasibleFluxSol F enum J' hnn
  have hc : F'.network.complexes = F.network.sourceComplexes := rfl
  have hf : F'.flux = candidateFlux F enum J' := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [netFluxVector_def, hc, sum_finset_eq_sum_fin _ enum, sum_fin_eq_sum_ne i
      (fun k ↦ F'.flux (enum i).1 (enum k).1 • ((enum k).1 - (enum i).1))
      (by rw [F'.flux_self_eq_zero, zero_smul])]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf, candidateFlux_enum_of_ne F enum J' j.2.symm]
  · rw [outFlux_def, hc, sum_finset_eq_sum_fin _ enum,
      sum_fin_eq_sum_ne i (fun k ↦ F'.flux (enum i).1 (enum k).1) (F'.flux_self_eq_zero _)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf, candidateFlux_enum_of_ne F enum J' j.2.symm]
  · rw [inFlux_def, hc, sum_finset_eq_sum_fin _ enum,
      sum_fin_eq_sum_ne i (fun k ↦ F'.flux (enum k).1 (enum i).1) (F'.flux_self_eq_zero _)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf, candidateFlux_enum_of_ne F enum J' j.2]

private lemma isComplexBalanced_and_fluxEquiv_realizeFeasibleFluxSol {F : FluxSystem n} {N : ℕ}
    {enum : Fin N ≃ F.network.sourceComplexes} {J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ}
    (h : F.IsFeasibleCBFluxSol enum J') :
    (realizeFeasibleFluxSol F enum J' h.2.2).IsComplexBalanced ∧
      F.FluxEquiv (realizeFeasibleFluxSol F enum J' h.2.2) := by
  let F' := realizeFeasibleFluxSol F enum J' h.2.2
  have hcomp : F'.network.complexes = F.network.sourceComplexes := rfl
  refine ⟨?_, ?_⟩
  · rw [isComplexBalanced_def, hcomp]; intro y₀ hy₀; let i : Fin N := enum.symm ⟨y₀, hy₀⟩
    have hi : (enum i).1 = y₀ := congrArg Subtype.val (Equiv.apply_symm_apply enum ⟨y₀, hy₀⟩)
    obtain ⟨_, hout, hin⟩ := realizeFeasibleFluxSol_sums_enum F enum J' h.2.2 i
    rw [← hi, hout, hin, h.2.1 i]
  · rw [fluxEquiv_iff_forall]; intro y₀; by_cases hy₀ : y₀ ∈ F.network.sourceComplexes
    · let i : Fin N := enum.symm ⟨y₀, hy₀⟩
      have hi : (enum i).1 = y₀ := congrArg Subtype.val (Equiv.apply_symm_apply enum ⟨y₀, hy₀⟩)
      rw [← hi, (realizeFeasibleFluxSol_sums_enum F enum J' h.2.2 i).1, h.1 i]
    · rw [F.netFluxVector_eq_zero_of_not_mem_sourceComplexes hy₀,
        F'.netFluxVector_eq_zero_of_not_mem_complexes (hcomp ▸ hy₀)]

private lemma isDetailedBalanced_and_fluxEquiv_realizeFeasibleFluxSol {F : FluxSystem n} {N : ℕ}
    {enum : Fin N ≃ F.network.sourceComplexes} {J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ}
    (h : F.IsFeasibleDBFluxSol enum J') :
    (realizeFeasibleFluxSol F enum J' h.2.2).IsDetailedBalanced ∧
      F.FluxEquiv (realizeFeasibleFluxSol F enum J' h.2.2) :=
  ⟨isDetailedBalanced_iff_forall.mpr (candidateFlux_comm (F := F) (enum := enum) h.2.1),
    (isComplexBalanced_and_fluxEquiv_realizeFeasibleFluxSol h.isFeasibleCBFluxSol).2⟩

private lemma extract_netFlux_and_balance_of_subset_sourceComplexes {F F' : FluxSystem n} {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (hsub : F'.network.complexes ⊆ F.network.sourceComplexes) (hFE : F.FluxEquiv F') (i : Fin N) :
    (∑ j : {j : Fin N // j ≠ i},
      F'.flux (enum i).1 (enum j.1).1 • ((enum j.1).1 - (enum i).1) = F.netFluxVector (enum i).1) ∧
    (∑ j : {j : Fin N // j ≠ i}, F'.flux (enum i).1 (enum j.1).1 = F'.outFlux (enum i).1) ∧
    (∑ j : {j : Fin N // j ≠ i}, F'.flux (enum j.1).1 (enum i).1 = F'.inFlux (enum i).1) := by
  have hnot_out : ∀ y ∈ F.network.sourceComplexes, y ∉ F'.network.complexes →
      F'.flux (enum i).1 y = 0 := fun y _ hy ↦
    F'.flux_eq_zero_of_notMem fun hr ↦ hy (F'.network.snd_mem_complexes hr)
  have hnot_in : ∀ y ∈ F.network.sourceComplexes, y ∉ F'.network.complexes →
      F'.flux y (enum i).1 = 0 := fun y _ hy ↦
    F'.flux_eq_zero_of_notMem fun hr ↦ hy (F'.network.fst_mem_complexes hr)
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_fin_eq_sum_ne i (fun k ↦ F'.flux (enum i).1 (enum k).1 • ((enum k).1 - (enum i).1))
        (by rw [F'.flux_self_eq_zero, zero_smul]),
      ← sum_finset_eq_sum_fin _ enum (fun y ↦ F'.flux (enum i).1 y • (y - (enum i).1)),
      ← Finset.sum_subset hsub (fun y hy hynot ↦ by rw [hnot_out y hy hynot, zero_smul]),
      ← netFluxVector_def, fluxEquiv_iff_forall.mp hFE (enum i).1]
  · rw [← sum_fin_eq_sum_ne i (fun k ↦ F'.flux (enum i).1 (enum k).1) (F'.flux_self_eq_zero _),
      ← sum_finset_eq_sum_fin _ enum (fun y ↦ F'.flux (enum i).1 y),
      ← Finset.sum_subset hsub hnot_out, ← outFlux_def]
  · rw [← sum_fin_eq_sum_ne i (fun k ↦ F'.flux (enum k).1 (enum i).1) (F'.flux_self_eq_zero _),
      ← sum_finset_eq_sum_fin _ enum (fun y ↦ F'.flux y (enum i).1),
      ← Finset.sum_subset hsub hnot_in, ← inFlux_def]

/-- Linear feasibility characterization of complex-balanced flux equivalence: given any enumeration
`enum : Fin N ≃ F.network.sourceComplexes`, a feasible vector `J' ∈ ℝ^{N² - N}` satisfying
`F.IsFeasibleCBFluxSol enum J'` exists if and only if `F` is flux equivalent to some
complex-balanced flux system `F'`. -/
theorem exists_isFeasibleCBFluxSol_iff (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes) :
    (∃ J', F.IsFeasibleCBFluxSol enum J') ↔
      ∃ F' : FluxSystem n, F'.IsComplexBalanced ∧ F.FluxEquiv F' := by
  constructor
  · rintro ⟨J', hJ'⟩
    have h := isComplexBalanced_and_fluxEquiv_realizeFeasibleFluxSol hJ'
    exact ⟨realizeFeasibleFluxSol F enum J' hJ'.2.2, h.1, h.2⟩
  · intro h
    obtain ⟨F', hCB, hsub, hFE⟩ :=
      (F.exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes).mp h
    refine ⟨fun p ↦ F'.flux (enum p.1.1).1 (enum p.1.2).1,
      fun i ↦ (extract_netFlux_and_balance_of_subset_sourceComplexes enum hsub hFE i).1, fun i ↦ ?_,
      fun _ ↦ F'.flux_nonneg _ _⟩
    obtain ⟨_, hout, hin⟩ := extract_netFlux_and_balance_of_subset_sourceComplexes enum hsub hFE i
    rw [hout, hin, isComplexBalanced_iff_forall.mp hCB (enum i).1]

/-- Linear feasibility characterization of detailed-balanced flux equivalence: given any enumeration
`enum : Fin N ≃ F.network.sourceComplexes`, a feasible vector `J' ∈ ℝ^{N² - N}` satisfying
`F.IsFeasibleDBFluxSol enum J'` exists if and only if `F` is flux equivalent to some
detailed-balanced flux system `F'`. -/
theorem exists_isFeasibleDBFluxSol_iff (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes) :
    (∃ J', F.IsFeasibleDBFluxSol enum J') ↔
      ∃ F' : FluxSystem n, F'.IsDetailedBalanced ∧ F.FluxEquiv F' := by
  constructor
  · rintro ⟨J', hJ'⟩
    have h := isDetailedBalanced_and_fluxEquiv_realizeFeasibleFluxSol hJ'
    exact ⟨realizeFeasibleFluxSol F enum J' hJ'.2.2, h.1, h.2⟩
  · intro h
    obtain ⟨F', hDB, hsub, hFE⟩ :=
      (F.exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes).mp h
    exact ⟨fun p ↦ F'.flux (enum p.1.1).1 (enum p.1.2).1,
      fun i ↦ (extract_netFlux_and_balance_of_subset_sourceComplexes enum hsub hFE i).1,
      fun p ↦ hDB.flux_comm (enum p.1.1).1 (enum p.1.2).1, fun _ ↦ F'.flux_nonneg _ _⟩

/-- Any flux system admitting a complex-balanced feasible flux solution is necessarily a
steady-state flux. -/
theorem IsFeasibleCBFluxSol.isSteadyStateFlux {F : FluxSystem n} {N : ℕ}
    {enum : Fin N ≃ F.network.sourceComplexes}
    {J' : {p : Fin N × Fin N // p.1 ≠ p.2} → ℝ} (h : F.IsFeasibleCBFluxSol enum J') :
    F.IsSteadyStateFlux :=
  let hreal := isComplexBalanced_and_fluxEquiv_realizeFeasibleFluxSol h
  hreal.2.isSteadyStateFlux_iff.mpr hreal.1.isSteadyStateFlux

/-- Whenever every product complex of `F.network` is also a source complex (for example when
`F.network` is weakly reversible), the full outgoing net flux vector `F.netFluxVector (enum i).1`
coincides with the source-only sum `∑_{j ≠ i} F.flux y_i y_j • (y_j - y_i)`. -/
theorem netFluxVector_eq_sum_sourceOnly_of_productComplexes_subset (F : FluxSystem n) {N : ℕ}
    (enum : Fin N ≃ F.network.sourceComplexes)
    (hprod : F.network.productComplexes ⊆ F.network.sourceComplexes) (i : Fin N) :
    F.netFluxVector (enum i).1 =
      ∑ j : {j : Fin N // j ≠ i},
        F.flux (enum i).1 (enum j.1).1 • ((enum j.1).1 - (enum i).1) := by
  rw [← sum_fin_eq_sum_ne i (fun k ↦ F.flux (enum i).1 (enum k).1 • ((enum k).1 - (enum i).1))
      (by rw [F.flux_self_eq_zero, zero_smul]),
    ← sum_finset_eq_sum_fin _ enum (fun y ↦ F.flux (enum i).1 y • (y - (enum i).1)),
    netFluxVector_def]
  refine (Finset.sum_subset F.network.sourceComplexes_subset_complexes fun y _ hynot ↦ ?_).symm
  have hno : ((enum i).1, y) ∉ F.network.reactions := fun hr ↦
    hynot (hprod (ReactionNetwork.mem_productComplexes.mpr ⟨(enum i).1, hr⟩))
  rw [F.flux_eq_zero_of_notMem hno, zero_smul]

end FeasibilitySystems

section TwoTargetSquareExample

open ReactionNetwork

private lemma twoTargetSquare_ne :
    sqY1 ≠ sqY2 ∧ sqY1 ≠ sqY3 ∧ sqY1 ≠ sqY4 ∧ sqY2 ≠ sqY3 ∧ sqY2 ≠ sqY4 ∧ sqY3 ≠ sqY4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have h1 := congrFun h 1; norm_num [sqY1_def, sqY2_def] at h1
  · have h0 := congrFun h 0; norm_num [sqY1_def, sqY3_def] at h0
  · have h0 := congrFun h 0; norm_num [sqY1_def, sqY4_def] at h0
  · have h0 := congrFun h 0; norm_num [sqY2_def, sqY3_def] at h0
  · have h0 := congrFun h 0; norm_num [sqY2_def, sqY4_def] at h0
  · have h1 := congrFun h 1; norm_num [sqY3_def, sqY4_def] at h1

/-- A complex belongs to `twoTargetSquareNetwork.sourceComplexes` if and only if it is one of the
four rectangle corners `sqY1`, `sqY2`, `sqY3`, `sqY4`. -/
theorem mem_sourceComplexes_twoTargetSquareNetwork (y : Fin 2 → ℝ) :
    y ∈ twoTargetSquareNetwork.sourceComplexes ↔ y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 := by
  rw [mem_sourceComplexes]; refine ⟨?_, ?_⟩
  · rintro ⟨_, hy'⟩; rw [mem_reactions_twoTargetSquareNetwork] at hy'
    rcases hy' with h | h | h | h
    exacts [.inl (Prod.mk.inj h).1, .inr (.inl (Prod.mk.inj h).1),
      .inr (.inr (.inl (Prod.mk.inj h).1)), .inr (.inr (.inr (Prod.mk.inj h).1))]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨sqY5, (mem_reactions_twoTargetSquareNetwork _).mpr (.inl rfl)⟩
    · exact ⟨sqY5, (mem_reactions_twoTargetSquareNetwork _).mpr (.inr (.inl rfl))⟩
    · exact ⟨sqY6, (mem_reactions_twoTargetSquareNetwork _).mpr (.inr (.inr (.inl rfl)))⟩
    · exact ⟨sqY6, (mem_reactions_twoTargetSquareNetwork _).mpr (.inr (.inr (.inr rfl)))⟩

/-- Explicit enumeration `0 ↦ sqY1`, `1 ↦ sqY2`, `2 ↦ sqY3`, `3 ↦ sqY4` of the four source
complexes of `ReactionNetwork.twoTargetSquareNetwork`. -/
@[expose] noncomputable def twoTargetSquareSourceEnum :
    Fin 4 ≃ twoTargetSquareNetwork.sourceComplexes where
  toFun
    | 0 => ⟨sqY1, (mem_sourceComplexes_twoTargetSquareNetwork _).mpr (.inl rfl)⟩
    | 1 => ⟨sqY2, (mem_sourceComplexes_twoTargetSquareNetwork _).mpr (.inr (.inl rfl))⟩
    | 2 => ⟨sqY3, (mem_sourceComplexes_twoTargetSquareNetwork _).mpr (.inr (.inr (.inl rfl)))⟩
    | 3 => ⟨sqY4, (mem_sourceComplexes_twoTargetSquareNetwork _).mpr (.inr (.inr (.inr rfl)))⟩
  invFun y := by
    classical exact if y.1 = sqY1 then 0 else if y.1 = sqY2 then 1 else if y.1 = sqY3 then 2 else 3
  left_inv i := by
    classical obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoTargetSquare_ne
    fin_cases i <;>
      simp [h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
  right_inv y := by
    classical obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoTargetSquare_ne
    rcases y with ⟨y, hy⟩
    rcases (mem_sourceComplexes_twoTargetSquareNetwork y).mp hy with rfl | rfl | rfl | rfl <;>
      apply Subtype.ext <;> simp [h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]

@[simp, grind =] theorem coe_twoTargetSquareSourceEnum_zero :
    (twoTargetSquareSourceEnum 0 : Fin 2 → ℝ) = sqY1 := rfl
@[simp, grind =] theorem coe_twoTargetSquareSourceEnum_one :
    (twoTargetSquareSourceEnum 1 : Fin 2 → ℝ) = sqY2 := rfl
@[simp, grind =] theorem coe_twoTargetSquareSourceEnum_two :
    (twoTargetSquareSourceEnum 2 : Fin 2 → ℝ) = sqY3 := rfl
@[simp, grind =] theorem coe_twoTargetSquareSourceEnum_three :
    (twoTargetSquareSourceEnum 3 : Fin 2 → ℝ) = sqY4 := rfl

/-- Parametric flux system on `ReactionNetwork.twoTargetSquareNetwork` assigning positive edge
fluxes `J₁`, `J₂`, `J₃`, `J₄` to `(sqY1, sqY5)`, `(sqY2, sqY5)`, `(sqY3, sqY6)`, `(sqY4, sqY6)`. -/
@[expose] noncomputable def twoTargetSquareFlux (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) : FluxSystem 2 where
  network := twoTargetSquareNetwork
  flux y y' := by
    classical exact
      if y = sqY1 ∧ y' = sqY5 then J₁
      else if y = sqY2 ∧ y' = sqY5 then J₂
      else if y = sqY3 ∧ y' = sqY6 then J₃
      else if y = sqY4 ∧ y' = sqY6 then J₄ else 0
  flux_pos y y' h := by
    classical obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoTargetSquare_ne
    rw [mem_reactions_twoTargetSquareNetwork] at h; rcases h with h | h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa using h₁
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa [h12.symm] using h₂
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa [h13.symm, h23.symm] using h₃
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa [h14.symm, h24.symm, h34.symm] using h₄
  flux_eq_zero_of_notMem y y' h := by
    classical rw [mem_reactions_twoTargetSquareNetwork] at h
    simp only [Prod.mk.injEq, not_or] at h; rcases h with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]

/-- The underlying network of `twoTargetSquareFlux` is `twoTargetSquareNetwork`. -/
@[simp, grind =] theorem network_twoTargetSquareFlux (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).network = twoTargetSquareNetwork := rfl

@[simp, grind =] theorem twoTargetSquareFlux_flux_sqY1_sqY5 (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).flux sqY1 sqY5 = J₁ := by
  classical simp [twoTargetSquareFlux]
@[simp, grind =] theorem twoTargetSquareFlux_flux_sqY2_sqY5 (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).flux sqY2 sqY5 = J₂ := by
  classical simp [twoTargetSquareFlux, twoTargetSquare_ne.1.symm]
@[simp, grind =] theorem twoTargetSquareFlux_flux_sqY3_sqY6 (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).flux sqY3 sqY6 = J₃ := by
  classical simp [twoTargetSquareFlux, twoTargetSquare_ne.2.1.symm, twoTargetSquare_ne.2.2.2.1.symm]
@[simp, grind =] theorem twoTargetSquareFlux_flux_sqY4_sqY6 (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).flux sqY4 sqY6 = J₄ := by
  classical simp [twoTargetSquareFlux, twoTargetSquare_ne.2.2.1.symm,
    twoTargetSquare_ne.2.2.2.2.1.symm, twoTargetSquare_ne.2.2.2.2.2.symm]

private lemma netFluxVector_twoTargetSquare {J₁ J₂ J₃ J₄ : ℝ}
    {h₁ : 0 < J₁} {h₂ : 0 < J₂} {h₃ : 0 < J₃} {h₄ : 0 < J₄}
    {y₀ y₁ : Fin 2 → ℝ} (hy₁ : y₁ ∈ twoTargetSquareNetwork.complexes)
    (honly : ∀ y : Fin 2 → ℝ, (y₀, y) ∈ twoTargetSquareNetwork.reactions → y = y₁) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector y₀ =
      (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).flux y₀ y₁ • (y₁ - y₀) := by
  let F := twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄
  rw [netFluxVector_def]
  refine Finset.sum_eq_single y₁ (fun y _ hne ↦ ?_) (fun hnot ↦ (hnot hy₁).elim)
  rw [F.flux_eq_zero_of_notMem (fun hr ↦ hne (honly y hr)), zero_smul]

private lemma twoTargetSquareFlux_netFluxVectors (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector sqY1 = ![J₁, J₁] ∧
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector sqY2 = ![J₂, -J₂] ∧
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector sqY3 = ![-J₃, -J₃] ∧
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector sqY4 = ![-J₄, J₄] := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoTargetSquare_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [netFluxVector_twoTargetSquare (y₁ := sqY5) (by simp) fun _ hy ↦ by
      rw [mem_reactions_twoTargetSquareNetwork] at hy; rcases hy with h | h | h | h
      exacts [(Prod.mk.inj h).2, (h12 (Prod.mk.inj h).1).elim, (h13 (Prod.mk.inj h).1).elim,
        (h14 (Prod.mk.inj h).1).elim], twoTargetSquareFlux_flux_sqY1_sqY5]
    ext i; fin_cases i <;> norm_num [sqY1_def, sqY5_def]
  · rw [netFluxVector_twoTargetSquare (y₁ := sqY5) (by simp) fun _ hy ↦ by
      rw [mem_reactions_twoTargetSquareNetwork] at hy; rcases hy with h | h | h | h
      exacts [(h12.symm (Prod.mk.inj h).1).elim, (Prod.mk.inj h).2, (h23 (Prod.mk.inj h).1).elim,
        (h24 (Prod.mk.inj h).1).elim], twoTargetSquareFlux_flux_sqY2_sqY5]
    ext i; fin_cases i <;> norm_num [sqY2_def, sqY5_def]
  · rw [netFluxVector_twoTargetSquare (y₁ := sqY6) (by simp) fun _ hy ↦ by
      rw [mem_reactions_twoTargetSquareNetwork] at hy; rcases hy with h | h | h | h
      exacts [(h13.symm (Prod.mk.inj h).1).elim, (h23.symm (Prod.mk.inj h).1).elim,
        (Prod.mk.inj h).2, (h34 (Prod.mk.inj h).1).elim], twoTargetSquareFlux_flux_sqY3_sqY6]
    ext i; fin_cases i <;> norm_num [sqY3_def, sqY6_def]
  · rw [netFluxVector_twoTargetSquare (y₁ := sqY6) (by simp) fun _ hy ↦ by
      rw [mem_reactions_twoTargetSquareNetwork] at hy; rcases hy with h | h | h | h
      exacts [(h14.symm (Prod.mk.inj h).1).elim, (h24.symm (Prod.mk.inj h).1).elim,
        (h34.symm (Prod.mk.inj h).1).elim, (Prod.mk.inj h).2], twoTargetSquareFlux_flux_sqY4_sqY6]
    ext i; fin_cases i <;> norm_num [sqY4_def, sqY6_def]

/-- Total stoichiometric flux sum of `twoTargetSquareFlux J₁ J₂ J₃ J₄`. -/
theorem twoTargetSquareFlux_stoichiometricSum (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).stoichiometricSum =
      ![J₁ + J₂ - J₃ - J₄, J₁ - J₂ - J₃ + J₄] := by
  let F := twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄
  obtain ⟨hn1, hn2, hn3, hn4⟩ := twoTargetSquareFlux_netFluxVectors J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄
  rw [F.stoichiometricSum_eq_sum_sourceComplexes, network_twoTargetSquareFlux,
    sum_finset_eq_sum_fin _ twoTargetSquareSourceEnum, Fin.sum_univ_four,
    coe_twoTargetSquareSourceEnum_zero, coe_twoTargetSquareSourceEnum_one,
    coe_twoTargetSquareSourceEnum_two, coe_twoTargetSquareSourceEnum_three, hn1, hn2, hn3, hn4]
  ext i; fin_cases i <;> simp <;> ring

/-- `twoTargetSquareFlux J₁ J₂ J₃ J₄` is a steady-state flux if and only if `J₁ = J₃` and
`J₂ = J₄`. -/
theorem twoTargetSquareFlux_isSteadyStateFlux_iff (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).IsSteadyStateFlux ↔ J₁ = J₃ ∧ J₂ = J₄ := by
  rw [isSteadyStateFlux_iff, twoTargetSquareFlux_stoichiometricSum]
  refine ⟨fun h ↦ ?_, fun ⟨h13, h24⟩ ↦ ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0 h1; exact ⟨by linarith, by linarith⟩
  · subst h13; subst h24; ext i; fin_cases i <;> simp

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3]

private lemma forall_offDiag_fin_four {P : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → Prop}
    (h01 : P ⟨(0, 1), by decide⟩) (h02 : P ⟨(0, 2), by decide⟩) (h03 : P ⟨(0, 3), by decide⟩)
    (h10 : P ⟨(1, 0), by decide⟩) (h12 : P ⟨(1, 2), by decide⟩) (h13 : P ⟨(1, 3), by decide⟩)
    (h20 : P ⟨(2, 0), by decide⟩) (h21 : P ⟨(2, 1), by decide⟩) (h23 : P ⟨(2, 3), by decide⟩)
    (h30 : P ⟨(3, 0), by decide⟩) (h31 : P ⟨(3, 1), by decide⟩) (h32 : P ⟨(3, 2), by decide⟩) :
    ∀ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}, P p := by
  rintro ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;>
    first
    | exact (hab rfl).elim | exact h01 | exact h02 | exact h03
    | exact h10 | exact h12 | exact h13 | exact h20
    | exact h21 | exact h23 | exact h30 | exact h31 | exact h32

private lemma sum_ne_fin_four {M : Type*} [AddCommMonoid M] (i : Fin 4)
    (ψ : {j : Fin 4 // j ≠ i} → M) :
    ∑ j : {j : Fin 4 // j ≠ i}, ψ j =
      (if h0 : (0 : Fin 4) ≠ i then ψ ⟨0, h0⟩ else 0) +
      (if h1 : (1 : Fin 4) ≠ i then ψ ⟨1, h1⟩ else 0) +
      (if h2 : (2 : Fin 4) ≠ i then ψ ⟨2, h2⟩ else 0) +
      (if h3 : (3 : Fin 4) ≠ i then ψ ⟨3, h3⟩ else 0) := by
  let g : Fin 4 → M := fun k ↦ if hk : k ≠ i then ψ ⟨k, hk⟩ else 0
  have hsum := sum_fin_eq_sum_ne i g (by simp [g]); rw [Fin.sum_univ_four] at hsum
  exact (Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]).trans hsum.symm

private lemma netFlux_coord_eqs_of_twoTargetSquare {J₁ J₂ J₃ J₄ : ℝ}
    {h₁ : 0 < J₁} {h₂ : 0 < J₂} {h₃ : 0 < J₃} {h₄ : 0 < J₄}
    {J' : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ}
    (hfe : ∀ i : Fin 4, ∑ j : {j : Fin 4 // j ≠ i}, J' ⟨(i, j.1), j.2.symm⟩ •
          ((twoTargetSquareSourceEnum j.1).1 - (twoTargetSquareSourceEnum i).1) =
        (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector
          (twoTargetSquareSourceEnum i).1) :
    3 * (J' ⟨(0, 2), by decide⟩ + J' ⟨(0, 3), by decide⟩) = J₁ ∧
    2 * (J' ⟨(0, 1), by decide⟩ + J' ⟨(0, 2), by decide⟩) = J₁ ∧
    3 * (J' ⟨(1, 2), by decide⟩ + J' ⟨(1, 3), by decide⟩) = J₂ ∧
    2 * (J' ⟨(1, 0), by decide⟩ + J' ⟨(1, 3), by decide⟩) = J₂ ∧
    3 * (J' ⟨(2, 0), by decide⟩ + J' ⟨(2, 1), by decide⟩) = J₃ ∧
    2 * (J' ⟨(2, 0), by decide⟩ + J' ⟨(2, 3), by decide⟩) = J₃ ∧
    3 * (J' ⟨(3, 0), by decide⟩ + J' ⟨(3, 1), by decide⟩) = J₄ ∧
    2 * (J' ⟨(3, 1), by decide⟩ + J' ⟨(3, 2), by decide⟩) = J₄ := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := twoTargetSquareFlux_netFluxVectors J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄
  have he0 := hfe 0; have he1 := hfe 1; have he2 := hfe 2; have he3 := hfe 3
  rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_zero, hn1] at he0
  rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_one, hn2] at he1
  rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_two, hn3] at he2
  rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_three, hn4] at he3
  have h00 := congrFun he0 0; have h01 := congrFun he0 1; have h10 := congrFun he1 0
  have h11 := congrFun he1 1; have h20 := congrFun he2 0; have h21 := congrFun he2 1
  have h30 := congrFun he3 0; have h31 := congrFun he3 1
  simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceDIte, not_true_eq_false,
    zero_add, add_zero, coe_twoTargetSquareSourceEnum_zero, coe_twoTargetSquareSourceEnum_one,
    coe_twoTargetSquareSourceEnum_two, coe_twoTargetSquareSourceEnum_three, Pi.add_apply,
    Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sqY1_def, sqY2_def, sqY3_def, sqY4_def,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11 h20 h21 h30 h31
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def twoTargetSquareParamSol (J₁ J₂ x y : ℝ) :
    {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ := fun p ↦
  if p.1 = (0, 1) then J₁ / 2 - x else if p.1 = (0, 2) then x
  else if p.1 = (0, 3) then J₁ / 3 - x else if p.1 = (1, 0) then J₂ / 2 - y
  else if p.1 = (1, 2) then J₂ / 3 - y else if p.1 = (1, 3) then y
  else if p.1 = (2, 0) then x else if p.1 = (2, 1) then J₁ / 3 - x
  else if p.1 = (2, 3) then J₁ / 2 - x else if p.1 = (3, 0) then J₂ / 3 - y
  else if p.1 = (3, 1) then y else J₂ / 2 - y

private lemma isFeasibleCBFluxSol_twoTargetSquareParamSol {J₁ J₂ J₃ J₄ x y : ℝ}
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄)
    (h13 : J₁ = J₃) (h24 : J₂ = J₄) (hx0 : 0 ≤ x) (hx1 : x ≤ J₁ / 3) (hy0 : 0 ≤ y)
    (hy1 : y ≤ J₂ / 3) (hdiff : x - y = 5 / 12 * (J₁ - J₂)) :
    (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).IsFeasibleCBFluxSol
      twoTargetSquareSourceEnum (twoTargetSquareParamSol J₁ J₂ x y) := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := twoTargetSquareFlux_netFluxVectors J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_⟩
  · change ∀ i : Fin 4, ∑ j : {j : Fin 4 // j ≠ i},
        twoTargetSquareParamSol J₁ J₂ x y ⟨(i, j.1), j.2.symm⟩ •
          ((twoTargetSquareSourceEnum j.1).1 - (twoTargetSquareSourceEnum i).1) =
        (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).netFluxVector (twoTargetSquareSourceEnum i).1
    refine forall_fin_four ?_ ?_ ?_ ?_
    · rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_zero, hn1]; ext c; fin_cases c <;>
        simp [twoTargetSquareParamSol, sqY1_def, sqY2_def, sqY3_def, sqY4_def] <;> ring
    · rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_one, hn2]; ext c; fin_cases c <;>
        simp [twoTargetSquareParamSol, sqY1_def, sqY2_def, sqY3_def, sqY4_def] <;> ring
    · rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_two, hn3, ← h13]; ext c; fin_cases c <;>
        simp [twoTargetSquareParamSol, sqY1_def, sqY2_def, sqY3_def, sqY4_def] <;> ring
    · rw [sum_ne_fin_four, coe_twoTargetSquareSourceEnum_three, hn4, ← h24]; ext c; fin_cases c <;>
        simp [twoTargetSquareParamSol, sqY1_def, sqY2_def, sqY3_def, sqY4_def] <;> ring
  · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      · rw [sum_ne_fin_four, sum_ne_fin_four]
        simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceDIte,
          not_true_eq_false, twoTargetSquareParamSol, Prod.mk.injEq, and_self, and_false, false_and,
          ↓reduceIte]
        linarith
  · refine forall_offDiag_fin_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [Fin.isValue, twoTargetSquareParamSol, Prod.mk.injEq, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte]
        linarith

/-- On `twoTargetSquareNetwork`, the linear feasibility system `IsFeasibleCBFluxSol` for
`twoTargetSquareFlux J₁ J₂ J₃ J₄` is solvable if and only if
`J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5`. -/
theorem twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (∃ J', (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).IsFeasibleCBFluxSol
      twoTargetSquareSourceEnum J') ↔ J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5 := by
  constructor
  · rintro ⟨J', hJ'⟩
    obtain ⟨h13, h24⟩ :=
      (twoTargetSquareFlux_isSteadyStateFlux_iff J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).mp hJ'.isSteadyStateFlux
    obtain ⟨hc00, hc01, hc10, hc11, hc20, _, hc30, _⟩ := netFlux_coord_eqs_of_twoTargetSquare hJ'.1
    have hcb0 := hJ'.2.1 0; rw [sum_ne_fin_four, sum_ne_fin_four] at hcb0
    simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceDIte,
      not_true_eq_false, zero_add] at hcb0
    have hn02 := hJ'.2.2 ⟨(0, 2), by decide⟩; have hn03 := hJ'.2.2 ⟨(0, 3), by decide⟩
    have hn12 := hJ'.2.2 ⟨(1, 2), by decide⟩; have hn13 := hJ'.2.2 ⟨(1, 3), by decide⟩
    have hn20 := hJ'.2.2 ⟨(2, 0), by decide⟩; have hn21 := hJ'.2.2 ⟨(2, 1), by decide⟩
    have hn30 := hJ'.2.2 ⟨(3, 0), by decide⟩; have hn31 := hJ'.2.2 ⟨(3, 1), by decide⟩
    exact ⟨h13, h24, (le_div_iff₀ h₂).mpr (by linarith), (div_le_iff₀ h₂).mpr (by linarith)⟩
  · rintro ⟨h13, h24, hlo, hhi⟩
    have hJ₂_le : J₂ ≤ 5 * J₁ := by rw [le_div_iff₀ h₂] at hlo; linarith
    have hJ₁_le : J₁ ≤ 5 * J₂ := (div_le_iff₀ h₂).mp hhi
    by_cases hcmp : J₂ ≤ J₁
    · exact ⟨twoTargetSquareParamSol J₁ J₂ (5 / 12 * (J₁ - J₂)) 0,
        isFeasibleCBFluxSol_twoTargetSquareParamSol h₁ h₂ h₃ h₄ h13 h24
          (by linarith) (by linarith) le_rfl (by linarith) (by ring)⟩
    · exact ⟨twoTargetSquareParamSol J₁ J₂ 0 (5 / 12 * (J₂ - J₁)),
        isFeasibleCBFluxSol_twoTargetSquareParamSol h₁ h₂ h₃ h₄ h13 h24
          le_rfl (by linarith) (by linarith) (by linarith) (by ring)⟩

/-- Exact necessary and sufficient flux inequalities on `twoTargetSquareNetwork`: the flux system
`twoTargetSquareFlux J₁ J₂ J₃ J₄` is flux equivalent to some complex-balanced flux system if and
only if `J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5`. -/
theorem twoTargetSquareFlux_exists_isComplexBalanced_iff (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (∃ F' : FluxSystem 2, F'.IsComplexBalanced ∧
      (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).FluxEquiv F') ↔
      J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5 :=
  (exists_isFeasibleCBFluxSol_iff _ twoTargetSquareSourceEnum).symm.trans
    (twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄)

private lemma sourceComplexes_twoTargetSquare_eq_reversibleCompleteFour :
    twoTargetSquareNetwork.sourceComplexes = reversibleCompleteFourNetwork.complexes := by
  ext y
  rw [mem_sourceComplexes_twoTargetSquareNetwork, mem_complexes_reversibleCompleteFourNetwork]

private lemma realize_twoTargetSquare_subnetwork (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄)
    {J' : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ} (hnn : ∀ p, 0 ≤ J' p) :
    (realizeFeasibleFluxSol (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄)
        twoTargetSquareSourceEnum J' hnn).network.complexes ⊆
      reversibleCompleteFourNetwork.complexes ∧
    (realizeFeasibleFluxSol (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄)
        twoTargetSquareSourceEnum J' hnn).network.reactions ⊆
      reversibleCompleteFourNetwork.reactions := by
  refine ⟨?_, ?_⟩
  · change twoTargetSquareNetwork.sourceComplexes ⊆ reversibleCompleteFourNetwork.complexes
    rw [sourceComplexes_twoTargetSquare_eq_reversibleCompleteFour]
  · intro e he
    have hoff := reactions_realizeFeasibleFluxSol_subset_offDiag
      (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄) twoTargetSquareSourceEnum J' hnn he
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
    rw [network_twoTargetSquareFlux, sourceComplexes_twoTargetSquare_eq_reversibleCompleteFour]
      at h1 h2
    exact (mem_reactions_reversibleCompleteFourNetwork e).mpr ⟨h1, h2, hne⟩

/-- Whenever `J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5`, `twoTargetSquareFlux J₁ J₂ J₃ J₄`
admits a complex-balanced flux-equivalent realization whose underlying network is a subnetwork of
`ReactionNetwork.reversibleCompleteFourNetwork`. -/
theorem twoTargetSquareFlux_exists_isComplexBalanced_subnetwork {J₁ J₂ J₃ J₄ : ℝ}
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄)
    (hcond : J₁ = J₃ ∧ J₂ = J₄ ∧ 1 / 5 ≤ J₁ / J₂ ∧ J₁ / J₂ ≤ 5) :
    ∃ F' : FluxSystem 2, F'.IsComplexBalanced ∧
      F'.network.complexes ⊆ reversibleCompleteFourNetwork.complexes ∧
      F'.network.reactions ⊆ reversibleCompleteFourNetwork.reactions ∧
      (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).FluxEquiv F' := by
  obtain ⟨J', hJ'⟩ :=
    (twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).mpr hcond
  have hreal := isComplexBalanced_and_fluxEquiv_realizeFeasibleFluxSol hJ'
  have hsub := realize_twoTargetSquare_subnetwork J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄ hJ'.2.2
  exact ⟨realizeFeasibleFluxSol (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄)
    twoTargetSquareSourceEnum J' hJ'.2.2, hreal.1, hsub.1, hsub.2, hreal.2⟩

/-- On `twoTargetSquareNetwork`, the detailed-balanced linear feasibility system
`IsFeasibleDBFluxSol` for `twoTargetSquareFlux J₁ J₂ J₃ J₄` is solvable if and only if
`J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄`. -/
theorem twoTargetSquareFlux_exists_isFeasibleDBFluxSol_iff (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (∃ J', (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).IsFeasibleDBFluxSol
      twoTargetSquareSourceEnum J') ↔ J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄ := by
  constructor
  · rintro ⟨J', hJ'⟩
    obtain ⟨h13, h24⟩ :=
      (twoTargetSquareFlux_isSteadyStateFlux_iff J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).mp
        hJ'.isFeasibleCBFluxSol.isSteadyStateFlux
    obtain ⟨_, hc01, hc10, hc11, hc20, _, _, _⟩ := netFlux_coord_eqs_of_twoTargetSquare hJ'.1
    have hs01 := hJ'.2.1 ⟨(0, 1), by decide⟩; have hs02 := hJ'.2.1 ⟨(0, 2), by decide⟩
    have hs12 := hJ'.2.1 ⟨(1, 2), by decide⟩; exact ⟨by linarith, h13, h24⟩
  · rintro ⟨h12, h13, h24⟩
    subst h12
    have hcb := isFeasibleCBFluxSol_twoTargetSquareParamSol h₁ h₂ h₃ h₄ h13 h24
      le_rfl (by linarith) le_rfl (by linarith) (by linarith)
    refine ⟨twoTargetSquareParamSol J₁ J₁ 0 0, hcb.1, ?_, hcb.2.2⟩
    refine forall_offDiag_fin_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Fin.isValue, twoTargetSquareParamSol, Prod.mk.injEq, Fin.reduceEq, and_self,
        and_false, false_and, ↓reduceIte]

/-- The flux system `twoTargetSquareFlux J₁ J₂ J₃ J₄` is flux equivalent to some detailed-balanced
flux system if and only if `J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄`. -/
theorem twoTargetSquareFlux_exists_isDetailedBalanced_iff (J₁ J₂ J₃ J₄ : ℝ)
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄) :
    (∃ F' : FluxSystem 2, F'.IsDetailedBalanced ∧
      (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).FluxEquiv F') ↔
      J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄ :=
  (exists_isFeasibleDBFluxSol_iff _ twoTargetSquareSourceEnum).symm.trans
    (twoTargetSquareFlux_exists_isFeasibleDBFluxSol_iff J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄)

/-- Whenever `J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄`, `twoTargetSquareFlux J₁ J₂ J₃ J₄` admits a
detailed-balanced flux-equivalent realization whose underlying network is a subnetwork of
`ReactionNetwork.reversibleCompleteFourNetwork`. -/
theorem twoTargetSquareFlux_exists_isDetailedBalanced_subnetwork {J₁ J₂ J₃ J₄ : ℝ}
    (h₁ : 0 < J₁) (h₂ : 0 < J₂) (h₃ : 0 < J₃) (h₄ : 0 < J₄)
    (hcond : J₁ = J₂ ∧ J₁ = J₃ ∧ J₂ = J₄) :
    ∃ F' : FluxSystem 2, F'.IsDetailedBalanced ∧
      F'.network.complexes ⊆ reversibleCompleteFourNetwork.complexes ∧
      F'.network.reactions ⊆ reversibleCompleteFourNetwork.reactions ∧
      (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).FluxEquiv F' := by
  obtain ⟨J', hJ'⟩ :=
    (twoTargetSquareFlux_exists_isFeasibleDBFluxSol_iff J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄).mpr hcond
  have hreal := isDetailedBalanced_and_fluxEquiv_realizeFeasibleFluxSol hJ'
  have hsub := realize_twoTargetSquare_subnetwork J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄ hJ'.2.2
  exact ⟨realizeFeasibleFluxSol (twoTargetSquareFlux J₁ J₂ J₃ J₄ h₁ h₂ h₃ h₄)
    twoTargetSquareSourceEnum J' hJ'.2.2, hreal.1, hsub.1, hsub.2, hreal.2⟩

end TwoTargetSquareExample

end FluxSystem

end Papers.arxiv_1812_06214
