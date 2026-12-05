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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Virtual-Source Elimination and Support Reduction for Flux Systems

This module formalizes Section 4 of Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient
Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems*
(`arXiv:1812.06214v4`):

1. **Base-case diversion**: `FluxSystem.divertSingleIncoming` removes a virtual source `yStar` with
   one incoming reaction `(z, yStar)` and zero potential, preserving flux equivalence and vertex
   potentials (even when `z` is an outgoing target of `yStar`).
2. **Complex-balanced elimination**: `FluxSystem.eliminateVirtualSource` removes any virtual source
   `yStar`, preserving flux equivalence, potentials, and complex balance;
   `FluxSystem.reversibleLineFlux1D` and
   `FluxSystem.counterexample_diagonal_flux_formula_on_reversible` illustrate the off-diagonal
   condition `y_i ≠ y_k` required on loopless networks (see `README.md` `## Formalization Notes`).
3. **Support reduction**: `FluxSystem.eraseNonSourceComplex` and source-complex support theorems
   for complex-balanced and detailed-balanced flux systems and reaction networks.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

- `FluxSystem.divertSingleIncoming`, `FluxSystem.not_mem_complexes_divertSingleIncoming`,
  `FluxSystem.coe_complexes_divertSingleIncoming`, `FluxSystem.divertSingleIncoming_flux_of_ne`,
  `FluxSystem.fluxEquiv_divertSingleIncoming`, `FluxSystem.potential_divertSingleIncoming`,
  `FluxSystem.exists_fluxEquiv_notMem_potential_eq_of_singleIncoming`
- `FluxSystem.IsVirtualSource.inFlux_pos_of_isComplexBalanced`, `FluxSystem.eliminateVirtualSource`,
  `FluxSystem.mem_complexes_eliminateVirtualSource`,
  `FluxSystem.coe_complexes_eliminateVirtualSource`, `FluxSystem.eliminateVirtualSource_flux_of_ne`,
  `FluxSystem.fluxEquiv_eliminateVirtualSource`, `FluxSystem.potential_eliminateVirtualSource`,
  `FluxSystem.isComplexBalanced_eliminateVirtualSource`,
  `FluxSystem.exists_fluxEquiv_isComplexBalanced_erase_virtualSource`
- `FluxSystem.reversibleLineNetwork1D`, `FluxSystem.reversibleLineFlux1D`,
  `FluxSystem.isDetailedBalanced_reversibleLineFlux1D`,
  `FluxSystem.isComplexBalanced_reversibleLineFlux1D`,
  `FluxSystem.isVirtualSource_reversibleLineFlux1D`,
  `FluxSystem.counterexample_diagonal_flux_formula_on_reversible`
- `FluxSystem.eraseNonSourceComplex`,
  `FluxSystem.exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes`,
  `ReactionNetwork.exists_flux_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes`
- `FluxSystem.isDetailedBalanced_eliminateVirtualSource`,
  `FluxSystem.exists_fluxEquiv_isDetailedBalanced_erase_virtualSource`,
  `FluxSystem.exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes`,
  `ReactionNetwork.exists_flux_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes`

## Source correspondence (`arXiv:1812.06214v4`, Section 4)

- Lemma 4.3 and Remark: `divertSingleIncoming`,
  `exists_fluxEquiv_notMem_potential_eq_of_singleIncoming`.
- Theorem 4.4 (Eq. (14)): `eliminateVirtualSource`,
  `exists_fluxEquiv_isComplexBalanced_erase_virtualSource`,
  `counterexample_diagonal_flux_formula_on_reversible`.
- Theorems 4.5 and 4.6: `eraseNonSourceComplex`,
  `exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes`,
  `ReactionNetwork.exists_flux_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes`.
- Theorem 4.9 (Eq. (15)): `isDetailedBalanced_eliminateVirtualSource`,
  `exists_fluxEquiv_isDetailedBalanced_erase_virtualSource`,
  `exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes`,
  `ReactionNetwork.exists_flux_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset

namespace FluxSystem

private lemma sum_erase_of_eq_zero {n : ℕ} {M : Type*} [AddCommMonoid M]
    [DecidableEq (Fin n → ℝ)] (s : Finset (Fin n → ℝ)) (yStar : Fin n → ℝ)
    (f : (Fin n → ℝ) → M) (hf : f yStar = 0) :
    ∑ y ∈ s.erase yStar, f y = ∑ y ∈ s, f y := by
  by_cases hy : yStar ∈ s
  · rw [← Finset.add_sum_erase s f hy, hf, zero_add]
  · rw [Finset.erase_eq_of_notMem hy]

private lemma sum_add_diag_eq_sum {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (s : Finset (Fin n → ℝ)) (v : Fin n → ℝ) (hv : v ∈ s) (f g : (Fin n → ℝ) → ℝ)
    (hfv : f v = 0) (hcongr : ∀ w ∈ s.erase v, f w = g w) :
    (∑ w ∈ s, f w) + g v = ∑ w ∈ s, g w := by
  rw [← Finset.add_sum_erase s f hv, hfv, zero_add, Finset.sum_congr rfl hcongr, add_comm,
    Finset.add_sum_erase s g hv]

section BaseCase
variable {n : ℕ}

/-- Redirects a single incoming reaction `(z, yStar)` through a virtual source `yStar` into direct
reactions `(z, y)` for all outgoing targets `y ≠ z` of `yStar`, erasing `yStar`. -/
@[expose] noncomputable def divertSingleIncoming (F : FluxSystem n) (z yStar : Fin n → ℝ)
    (hz : (z, yStar) ∈ F.network.reactions) : FluxSystem n := by
  classical exact
    { network :=
        { complexes := F.network.complexes.erase yStar
          reactions := (F.network.complexes.filter fun y ↦
            (yStar, y) ∈ F.network.reactions ∧ y ≠ z).image fun y ↦ (z, y)
          reactions_subset := fun _ he ↦ by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨hyc, hyr, _⟩ := Finset.mem_filter.mp hy
            exact ⟨Finset.mem_erase.mpr ⟨F.network.ne_of_mem_reactions hz,
                F.network.fst_mem_complexes (e := (z, yStar)) hz⟩,
              Finset.mem_erase.mpr ⟨(F.network.ne_of_mem_reactions hyr).symm, hyc⟩⟩
          loopless := fun _ hw ↦ by
            obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hw
            exact (Finset.mem_filter.mp hy).2.2
              ((Prod.ext_iff.mp heq).2.trans (Prod.ext_iff.mp heq).1.symm) }
      flux := fun u v ↦ if u = z ∧ v ≠ z then F.flux yStar v else 0
      flux_pos := fun _ _ huv ↦ by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp huv
        obtain ⟨_, hyr, hne⟩ := Finset.mem_filter.mp hy
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        dsimp only; split_ifs with h
        · exact F.flux_pos hyr
        · exact (h ⟨rfl, hne⟩).elim
      flux_eq_zero_of_notMem := fun _ v huv ↦ by
        split_ifs with h
        · exact F.flux_eq_zero_of_notMem fun hyr ↦ huv <| Finset.mem_image.mpr ⟨v,
            Finset.mem_filter.mpr ⟨F.network.snd_mem_complexes hyr, hyr, h.2⟩,
            Prod.ext h.1.symm rfl⟩
        · rfl }

/-- Membership in the complex set of `F.divertSingleIncoming z yStar hz`. -/
@[simp, grind =] theorem mem_complexes_divertSingleIncoming {F : FluxSystem n}
    {z yStar y : Fin n → ℝ} (hz : (z, yStar) ∈ F.network.reactions) :
    y ∈ (F.divertSingleIncoming z yStar hz).network.complexes ↔
      y ∈ F.network.complexes ∧ y ≠ yStar := by
  classical simp [divertSingleIncoming, and_comm]

/-- The diverted virtual source `yStar` is absent from `divertSingleIncoming`'s complexes. -/
theorem not_mem_complexes_divertSingleIncoming {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions) :
    yStar ∉ (F.divertSingleIncoming z yStar hz).network.complexes := by simp

/-- Set-level complex deletion identity for `divertSingleIncoming`. -/
theorem coe_complexes_divertSingleIncoming {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions) :
    ((F.divertSingleIncoming z yStar hz).network.complexes : Set (Fin n → ℝ)) =
      (F.network.complexes : Set (Fin n → ℝ)) \ {yStar} := by ext y; simp

/-- Characterization of reactions in `F.divertSingleIncoming z yStar hz`. -/
@[simp, grind =] theorem mem_reactions_divertSingleIncoming {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions) {e : (Fin n → ℝ) × (Fin n → ℝ)} :
    e ∈ (F.divertSingleIncoming z yStar hz).network.reactions ↔
      e.1 = z ∧ (yStar, e.2) ∈ F.network.reactions ∧ e.2 ≠ z := by
  classical rcases e with ⟨u, v⟩
  simp only [divertSingleIncoming, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨y, ⟨_, hyr, hne⟩, hzy, hyv⟩ ↦ ⟨hzy.symm, hyv ▸ hyr, hyv ▸ hne⟩,
    fun ⟨hu, hyr, hne⟩ ↦ ⟨v, ⟨F.network.snd_mem_complexes hyr, hyr, hne⟩, hu.symm, rfl⟩⟩

/-- For every target `y ≠ z`, `divertSingleIncoming` assigns flux `F.flux yStar y` to `(z, y)`. -/
theorem divertSingleIncoming_flux_of_ne {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions) {y : Fin n → ℝ} (hy : y ≠ z) :
    (F.divertSingleIncoming z yStar hz).flux z y = F.flux yStar y := by
  classical simp [divertSingleIncoming, hy]

private theorem divertSingleIncoming_flux_of_fst_ne {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions) {u y : Fin n → ℝ} (hu : u ≠ z) :
    (F.divertSingleIncoming z yStar hz).flux u y = 0 := by
  classical simp [divertSingleIncoming, hu]

private lemma divert_flux_eq_zero_of_ne_left {F : FluxSystem n} {z yStar u v : Fin n → ℝ}
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar)
    (huz : u ≠ z) (huy : u ≠ yStar) : F.flux u v = 0 :=
  F.flux_eq_zero_of_notMem fun h ↦
    (honly (u, v) h).elim (fun h1 ↦ huz (Prod.ext_iff.mp h1).1) (fun h2 ↦ huy h2)

private lemma divert_flux_z_eq_zero_of_ne {F : FluxSystem n} {z yStar v : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions)
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar) (hv : v ≠ yStar) :
    F.flux z v = 0 := F.flux_eq_zero_of_notMem fun h ↦
  (honly (z, v) h).elim (fun h1 ↦ hv (Prod.ext_iff.mp h1).2)
    (fun h2 ↦ F.network.ne_of_mem_reactions hz h2)

private lemma divert_inFlux_yStar {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions)
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar) :
    F.inFlux yStar = F.flux z yStar := by
  rw [inFlux_def]; refine Finset.sum_eq_single z (fun u _ huz ↦ F.flux_eq_zero_of_notMem fun h ↦
      (honly (u, yStar) h).elim (fun h1 ↦ huz (Prod.ext_iff.mp h1).1)
        (fun h2 ↦ F.network.loopless yStar (h2 ▸ h)))
    (fun h ↦ (h (F.network.fst_mem_complexes hz)).elim)

private lemma divert_inFlux_of_ne_yStar {F : FluxSystem n} {z yStar v : Fin n → ℝ}
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar)
    (hvy : v ≠ yStar) (hy_mem : yStar ∈ F.network.complexes) : F.inFlux v = F.flux yStar v := by
  rw [inFlux_def]; refine Finset.sum_eq_single yStar (fun u _ huy ↦ F.flux_eq_zero_of_notMem fun h ↦
      (honly (u, v) h).elim (fun h1 ↦ hvy (Prod.ext_iff.mp h1).2) (fun h2 ↦ huy h2))
    (fun h ↦ (h hy_mem).elim)

/-- Single-incoming-edge diversion preserves flux equivalence, even when `z` is itself an outgoing
target of `yStar`. -/
theorem fluxEquiv_divertSingleIncoming {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions)
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar)
    (hvirt : F.IsVirtualSource yStar) (hpot : F.potential yStar = 0) :
    F.FluxEquiv (F.divertSingleIncoming z yStar hz) := by
  classical
  let F' := F.divertSingleIncoming z yStar hz
  have hcomp : F'.network.complexes = F.network.complexes.erase yStar := rfl
  rw [fluxEquiv_iff_forall]; intro v
  by_cases hvz : v = z
  · subst hvz
    have hnet' : F'.netFluxVector v =
        ∑ y ∈ F.network.complexes.erase yStar, F.flux yStar y • (y - v) := by
      rw [netFluxVector_def, hcomp]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyv : y = v
      · subst hyv; simp
      · rw [divertSingleIncoming_flux_of_ne hz hyv]
    have hfull := sum_erase_of_eq_zero F.network.complexes yStar
      (fun y ↦ F.flux yStar y • (y - v)) (by rw [F.flux_self_eq_zero yStar, zero_smul])
    have hsplit : (∑ y ∈ F.network.complexes, F.flux yStar y • (y - v)) =
        F.netFluxVector yStar + F.outFlux yStar • (yStar - v) := by
      rw [netFluxVector_def, outFlux_def, Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_add, sub_add_sub_cancel]
    have hout : F.outFlux yStar = F.flux v yStar := by
      have hbal : F.inFlux yStar - F.outFlux yStar = 0 := hpot
      rw [← divert_inFlux_yStar hz honly]; linarith
    have hFz : F.netFluxVector v = F.flux v yStar • (yStar - v) := by
      rw [netFluxVector_def]; exact Finset.sum_eq_single yStar
        (fun w _ hwy ↦ by rw [divert_flux_z_eq_zero_of_ne hz honly hwy, zero_smul])
        (fun h ↦ (h (F.network.snd_mem_complexes hz)).elim)
    rw [hnet', hfull, hsplit, hvirt.netFluxVector_eq_zero, zero_add, hout, hFz]
  · have hnet' : F'.netFluxVector v = 0 := by
      rw [netFluxVector_def]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [divertSingleIncoming_flux_of_fst_ne hz hvz, zero_smul]
    rw [hnet']; by_cases hvy : v = yStar
    · subst hvy; exact hvirt.netFluxVector_eq_zero
    · rw [netFluxVector_def]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [divert_flux_eq_zero_of_ne_left honly hvz hvy, zero_smul]

/-- Single-incoming-edge diversion preserves the scalar vertex potential at every vector in `ℝⁿ`.
-/
theorem potential_divertSingleIncoming {F : FluxSystem n} {z yStar : Fin n → ℝ}
    (hz : (z, yStar) ∈ F.network.reactions)
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar)
    (hpot : F.potential yStar = 0) :
    ∀ v : Fin n → ℝ, (F.divertSingleIncoming z yStar hz).potential v = F.potential v := by
  classical
  let F' := F.divertSingleIncoming z yStar hz
  have hcomp : F'.network.complexes = F.network.complexes.erase yStar := rfl
  have hyStar_mem : yStar ∈ F.network.complexes := F.network.snd_mem_complexes hz
  have hz_mem : z ∈ F.network.complexes := F.network.fst_mem_complexes hz
  intro v
  by_cases hvy : v = yStar
  · subst hvy; rw [F'.potential_eq_zero_of_not_mem_complexes
      (not_mem_complexes_divertSingleIncoming hz), hpot]
  · by_cases hvz : v = z
    · subst hvz
      have hin' : F'.inFlux v = 0 := by
        rw [inFlux_def]; exact Finset.sum_eq_zero fun u _ ↦ by
          by_cases huv : u = v
          · subst huv; exact F'.flux_self_eq_zero u
          · exact divertSingleIncoming_flux_of_fst_ne hz huv
      have hout' : F'.outFlux v = F.flux v yStar - F.flux yStar v := by
        have hv_er : v ∈ F.network.complexes.erase yStar := Finset.mem_erase.mpr ⟨hvy, hz_mem⟩
        have hsum := sum_add_diag_eq_sum (F.network.complexes.erase yStar) v hv_er (F'.flux v)
          (F.flux yStar) (F'.flux_self_eq_zero v)
          (fun w hw ↦ divertSingleIncoming_flux_of_ne hz (Finset.mem_erase.mp hw).1)
        have hout_y := sum_erase_of_eq_zero F.network.complexes yStar (F.flux yStar)
          (F.flux_self_eq_zero yStar)
        have hout_eq : F.outFlux yStar = F.flux v yStar := by
          have hbal : F.inFlux yStar - F.outFlux yStar = 0 := hpot
          rw [← divert_inFlux_yStar hz honly]; linarith
        rw [outFlux_def, hcomp]; rw [outFlux_def] at hout_eq; linarith
      have hout_z : F.outFlux v = F.flux v yStar := by
        rw [outFlux_def]; exact Finset.sum_eq_single yStar
          (fun w _ hwy ↦ divert_flux_z_eq_zero_of_ne hz honly hwy) (fun h ↦ (h hyStar_mem).elim)
      rw [potential_def, potential_def, hin', hout',
        divert_inFlux_of_ne_yStar honly hvy hyStar_mem, hout_z]; ring
    · have hout' : F'.outFlux v = 0 := by
        rw [outFlux_def]; exact Finset.sum_eq_zero fun _ _ ↦
          divertSingleIncoming_flux_of_fst_ne hz hvz
      have hin' : F'.inFlux v = F.flux yStar v := by
        rw [inFlux_def, hcomp]
        exact (Finset.sum_eq_single z (fun _ _ huz ↦ divertSingleIncoming_flux_of_fst_ne hz huz)
          fun h ↦ (h (Finset.mem_erase.mpr ⟨F.network.ne_of_mem_reactions hz, hz_mem⟩)).elim).trans
          (divertSingleIncoming_flux_of_ne hz hvz)
      have hout : F.outFlux v = 0 := by
        rw [outFlux_def]; exact Finset.sum_eq_zero fun _ _ ↦
          divert_flux_eq_zero_of_ne_left honly hvz hvy
      rw [potential_def, potential_def, hin', hout', hout,
        divert_inFlux_of_ne_yStar honly hvy hyStar_mem]

/-- Existential base-case diversion lemma: if `yStar` is a virtual source with potential `0` and
every reaction in `F` is either `(z, yStar)` or originates at `yStar`, then `yStar` can be
eliminated while preserving flux equivalence and all vertex potentials. -/
theorem exists_fluxEquiv_notMem_potential_eq_of_singleIncoming {F : FluxSystem n}
    {z yStar : Fin n → ℝ} (hz : (z, yStar) ∈ F.network.reactions)
    (honly : ∀ e ∈ F.network.reactions, e = (z, yStar) ∨ e.1 = yStar)
    (hvirt : F.IsVirtualSource yStar) (hpot : F.potential yStar = 0) :
    ∃ F' : FluxSystem n, yStar ∉ F'.network.complexes ∧
      (F'.network.complexes : Set (Fin n → ℝ)) =
        (F.network.complexes : Set (Fin n → ℝ)) \ {yStar} ∧
      F.FluxEquiv F' ∧ (∀ v : Fin n → ℝ, F'.potential v = F.potential v) ∧
      (∀ y : Fin n → ℝ, y ≠ z → F'.flux z y = F.flux yStar y) :=
  ⟨F.divertSingleIncoming z yStar hz, not_mem_complexes_divertSingleIncoming hz,
    coe_complexes_divertSingleIncoming hz, fluxEquiv_divertSingleIncoming hz honly hvirt hpot,
    potential_divertSingleIncoming hz honly hpot, fun _ hy ↦ divertSingleIncoming_flux_of_ne hz hy⟩

end BaseCase

section EliminateVirtualSource
variable {n : ℕ}

/-- A virtual source in a complex-balanced flux system receives strictly positive incoming flux. -/
theorem IsVirtualSource.inFlux_pos_of_isComplexBalanced {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) : 0 < F.inFlux yStar := by
  rw [← hCB yStar hVirt.mem_complexes]; exact hVirt.outFlux_pos

/-- Eliminates a virtual source `yStar` from a complex-balanced flux system `F` by erasing `yStar`
and redirecting flux `F.flux yStar v * (F.flux u yStar / F.inFlux yStar)` onto every off-diagonal
pair `(u, v)` with `u ≠ yStar`, `v ≠ yStar`, `u ≠ v`. -/
@[expose] noncomputable def eliminateVirtualSource (F : FluxSystem n) (yStar : Fin n → ℝ)
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) : FluxSystem n := by
  classical exact
    { network :=
        { complexes := F.network.complexes.erase yStar
          reactions := (F.network.complexes.erase yStar).offDiag.filter fun e ↦
            0 < F.flux e.1 e.2 + F.flux yStar e.2 * (F.flux e.1 yStar / F.inFlux yStar)
          reactions_subset := fun _ he ↦
            let h := Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1; ⟨h.1, h.2.1⟩
          loopless := fun _ hy ↦
            (Finset.mem_offDiag.mp (Finset.mem_filter.mp hy).1).2.2 rfl }
      flux := fun u v ↦ if u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v then
        F.flux u v + F.flux yStar v * (F.flux u yStar / F.inFlux yStar) else 0
      flux_pos := fun u v huv ↦ by
        obtain ⟨hoff, hpos⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu, hv, huv_ne⟩ := Finset.mem_offDiag.mp hoff
        have hc : u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v :=
          ⟨(Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hv).1, huv_ne⟩
        simpa [hc] using hpos
      flux_eq_zero_of_notMem := fun u v huv ↦ by
        split_ifs with hcond
        · rcases hcond with ⟨hu_ne, hv_ne, huv_ne⟩
          have hdiv := hVirt.inFlux_pos_of_isComplexBalanced hCB
          have hnn : 0 ≤ F.flux u v + F.flux yStar v * (F.flux u yStar / F.inFlux yStar) :=
            add_nonneg (F.flux_nonneg u v)
              (mul_nonneg (F.flux_nonneg yStar v) (div_nonneg (F.flux_nonneg u yStar) hdiv.le))
          by_contra hne; have hpos := lt_of_le_of_ne hnn (Ne.symm hne)
          have hmem : u ∈ F.network.complexes ∧ v ∈ F.network.complexes := by
            rcases lt_or_ge 0 (F.flux u v) with hp | hl
            · have hr := F.flux_pos_iff_mem_reactions.mp hp
              exact ⟨F.network.fst_mem_complexes hr, F.network.snd_mem_complexes hr⟩
            · have hz : F.flux u v = 0 := le_antisymm hl (F.flux_nonneg u v)
              have hpr : 0 < F.flux yStar v * (F.flux u yStar / F.inFlux yStar) := by linarith
              exact ⟨F.network.fst_mem_complexes (F.flux_pos_iff_mem_reactions.mp
                  ((div_pos_iff_of_pos_right hdiv).mp
                    (pos_of_mul_pos_right hpr (F.flux_nonneg yStar v)))),
                F.network.snd_mem_complexes (F.flux_pos_iff_mem_reactions.mp
                  (pos_of_mul_pos_left hpr (div_nonneg (F.flux_nonneg u yStar) hdiv.le)))⟩
          exact huv (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr
            ⟨hu_ne, hmem.1⟩, Finset.mem_erase.mpr ⟨hv_ne, hmem.2⟩, huv_ne⟩, hpos⟩)
        · rfl }

/-- Membership in the complex set of `F.eliminateVirtualSource yStar hCB hVirt`. -/
@[simp, grind =] theorem mem_complexes_eliminateVirtualSource {F : FluxSystem n}
    {yStar y : Fin n → ℝ} (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    y ∈ (F.eliminateVirtualSource yStar hCB hVirt).network.complexes ↔
      y ∈ F.network.complexes ∧ y ≠ yStar := by
  classical simp [eliminateVirtualSource, and_comm]

/-- Set-level complex deletion identity for `eliminateVirtualSource`. -/
theorem coe_complexes_eliminateVirtualSource {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    ((F.eliminateVirtualSource yStar hCB hVirt).network.complexes : Set (Fin n → ℝ)) =
      (F.network.complexes : Set (Fin n → ℝ)) \ {yStar} := by ext y; simp

/-- Explicit off-diagonal flux formula for `eliminateVirtualSource` on distinct complexes different
from `yStar`. -/
theorem eliminateVirtualSource_flux_of_ne {F : FluxSystem n} {yStar u v : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar)
    (hu : u ≠ yStar) (hv : v ≠ yStar) (huv : u ≠ v) :
    (F.eliminateVirtualSource yStar hCB hVirt).flux u v =
      F.flux u v + F.flux yStar v * (F.flux u yStar / F.inFlux yStar) := by
  classical simp [eliminateVirtualSource, hu, hv, huv]

private theorem eliminateVirtualSource_flux_eq_zero_of_fst {F : FluxSystem n} {yStar v : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    (F.eliminateVirtualSource yStar hCB hVirt).flux yStar v = 0 := by
  classical simp [eliminateVirtualSource]

private theorem eliminateVirtualSource_flux_eq_zero_of_snd {F : FluxSystem n} {yStar u : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    (F.eliminateVirtualSource yStar hCB hVirt).flux u yStar = 0 := by
  classical simp [eliminateVirtualSource]

/-- Fluxes between complexes distinct from `yStar` are unchanged unless there is a 2-path
`u → yStar → v` in `F`. -/
theorem eliminateVirtualSource_flux_of_not_path {F : FluxSystem n} {yStar u v : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar)
    (hu : u ≠ yStar) (hv : v ≠ yStar)
    (hno : (u, yStar) ∉ F.network.reactions ∨ (yStar, v) ∉ F.network.reactions) :
    (F.eliminateVirtualSource yStar hCB hVirt).flux u v = F.flux u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [eliminateVirtualSource_flux_of_ne hCB hVirt hu hv huv]
    rcases hno with h1 | h2
    · rw [F.flux_eq_zero_of_notMem h1, zero_div, mul_zero, add_zero]
    · rw [F.flux_eq_zero_of_notMem h2, zero_mul, add_zero]

/-- Eliminating a virtual source from a complex-balanced flux system preserves flux equivalence. -/
theorem fluxEquiv_eliminateVirtualSource {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    F.FluxEquiv (F.eliminateVirtualSource yStar hCB hVirt) := by
  classical
  let F' := F.eliminateVirtualSource yStar hCB hVirt
  have hcomp : F'.network.complexes = F.network.complexes.erase yStar := rfl
  have hc_ne : F.inFlux yStar ≠ 0 := (hVirt.inFlux_pos_of_isComplexBalanced hCB).ne'
  have hout_eq : F.outFlux yStar = F.inFlux yStar := hCB yStar hVirt.mem_complexes
  rw [fluxEquiv_iff_forall]; intro u
  by_cases hu_eq : u = yStar
  · subst hu_eq; rw [hVirt.netFluxVector_eq_zero,
      F'.netFluxVector_eq_zero_of_not_mem_complexes (by simp [F'])]
  · by_cases hu_mem : u ∈ F.network.complexes
    · let θ := F.flux u yStar / F.inFlux yStar
      have hterm : F'.netFluxVector u =
          (∑ v ∈ F.network.complexes.erase yStar, F.flux u v • (v - u)) +
            θ • (∑ v ∈ F.network.complexes.erase yStar, F.flux yStar v • (v - u)) := by
        rw [netFluxVector_def, hcomp, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        by_cases huv : u = v
        · subst huv; simp
        · rw [eliminateVirtualSource_flux_of_ne hCB hVirt hu_eq (Finset.mem_erase.mp hv).1 huv,
            add_smul, mul_comm (F.flux yStar v) θ, mul_smul]
      have hfull := sum_erase_of_eq_zero F.network.complexes yStar
        (fun v ↦ F.flux yStar v • (v - u)) (by rw [F.flux_self_eq_zero yStar, zero_smul])
      have hsplit : (∑ v ∈ F.network.complexes, F.flux yStar v • (v - u)) =
          F.netFluxVector yStar + F.outFlux yStar • (yStar - u) := by
        rw [netFluxVector_def, outFlux_def, Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_add, sub_add_sub_cancel]
      rw [hterm, hfull, hsplit, hVirt.netFluxVector_eq_zero, zero_add, hout_eq, ← mul_smul,
        div_mul_cancel₀ _ hc_ne, add_comm, netFluxVector_def,
        Finset.add_sum_erase F.network.complexes (fun v ↦ F.flux u v • (v - u)) hVirt.mem_complexes]
    · rw [F.netFluxVector_eq_zero_of_not_mem_complexes hu_mem,
        F'.netFluxVector_eq_zero_of_not_mem_complexes fun h ↦
          hu_mem ((mem_complexes_eliminateVirtualSource hCB hVirt).mp h).1]

/-- Eliminating a virtual source from a complex-balanced flux system preserves the scalar vertex
potential at every vector in `ℝⁿ`. -/
theorem potential_eliminateVirtualSource {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    ∀ v : Fin n → ℝ, (F.eliminateVirtualSource yStar hCB hVirt).potential v = F.potential v := by
  classical
  let F' := F.eliminateVirtualSource yStar hCB hVirt
  have hcomp : F'.network.complexes = F.network.complexes.erase yStar := rfl
  have hc_ne : F.inFlux yStar ≠ 0 := (hVirt.inFlux_pos_of_isComplexBalanced hCB).ne'
  have hout_eq : F.outFlux yStar = F.inFlux yStar := hCB yStar hVirt.mem_complexes
  intro v
  by_cases hv_eq : v = yStar
  · subst hv_eq; rw [F'.potential_eq_zero_of_not_mem_complexes (by simp [F']),
      isComplexBalanced_iff_forall_potential_eq_zero.mp hCB v]
  · by_cases hv_mem : v ∈ F.network.complexes
    · have hv_er : v ∈ F.network.complexes.erase yStar := Finset.mem_erase.mpr ⟨hv_eq, hv_mem⟩
      let diag := F.flux yStar v * (F.flux v yStar / F.inFlux yStar)
      let g : (Fin n → ℝ) → ℝ := fun w ↦
        F.flux v w + F.flux yStar w * (F.flux v yStar / F.inFlux yStar)
      have hout' : F'.outFlux v + diag = F.outFlux v := by
        have hstep := sum_add_diag_eq_sum (F.network.complexes.erase yStar) v hv_er (F'.flux v) g
          (F'.flux_self_eq_zero v) fun w hw ↦ eliminateVirtualSource_flux_of_ne hCB hVirt hv_eq
            (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1.symm
        have hsum_y : (∑ w ∈ F.network.complexes.erase yStar, F.flux yStar w) = F.inFlux yStar := by
          rw [← hout_eq, outFlux_def,
            sum_erase_of_eq_zero F.network.complexes yStar _ (F.flux_self_eq_zero yStar)]
        have hsum_v : (∑ w ∈ F.network.complexes.erase yStar, F.flux v w) + F.flux v yStar =
            F.outFlux v := by rw [add_comm, outFlux_def,
          Finset.add_sum_erase F.network.complexes (F.flux v) hVirt.mem_complexes]
        rw [outFlux_def, hcomp, show diag = g v by simp [g, diag], hstep, Finset.sum_add_distrib,
          ← Finset.sum_mul, hsum_y, mul_div_cancel₀ _ hc_ne]; linarith
      let h : (Fin n → ℝ) → ℝ := fun u ↦
        F.flux u v + (F.flux yStar v / F.inFlux yStar) * F.flux u yStar
      have hin' : F'.inFlux v + diag = F.inFlux v := by
        have hstep := sum_add_diag_eq_sum (F.network.complexes.erase yStar) v hv_er
          (fun u ↦ F'.flux u v) h (F'.flux_self_eq_zero v) fun u hu ↦ by
            rw [eliminateVirtualSource_flux_of_ne hCB hVirt
              (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 hv_eq (Finset.mem_erase.mp hu).1]
            dsimp [h]; ring
        have hsum_y : (∑ u ∈ F.network.complexes.erase yStar, F.flux u yStar) = F.inFlux yStar := by
          rw [inFlux_def, sum_erase_of_eq_zero F.network.complexes yStar (fun u ↦ F.flux u yStar)
            (F.flux_self_eq_zero yStar)]
        have hsum_v : (∑ u ∈ F.network.complexes.erase yStar, F.flux u v) + F.flux yStar v =
            F.inFlux v := by rw [add_comm, inFlux_def,
          Finset.add_sum_erase F.network.complexes (fun u ↦ F.flux u v) hVirt.mem_complexes]
        have hhv : diag = h v := by dsimp [h, diag]; rw [F.flux_self_eq_zero v, zero_add]; ring
        rw [inFlux_def, hcomp, hhv, hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y,
          div_mul_cancel₀ _ hc_ne]; linarith
      rw [potential_def, potential_def]; linarith
    · rw [F'.potential_eq_zero_of_not_mem_complexes fun h ↦
          hv_mem ((mem_complexes_eliminateVirtualSource hCB hVirt).mp h).1,
        F.potential_eq_zero_of_not_mem_complexes hv_mem]

/-- Eliminating a virtual source from a complex-balanced flux system preserves complex balance. -/
theorem isComplexBalanced_eliminateVirtualSource {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    (F.eliminateVirtualSource yStar hCB hVirt).IsComplexBalanced :=
  isComplexBalanced_iff_forall_potential_eq_zero.mpr fun v ↦
    (potential_eliminateVirtualSource hCB hVirt v).trans
      (isComplexBalanced_iff_forall_potential_eq_zero.mp hCB v)

/-- Virtual-source elimination theorem for complex-balanced flux systems: any virtual source
`yStar` can be removed while preserving flux equivalence and complex balance, with explicit
off-diagonal edge fluxes. -/
theorem exists_fluxEquiv_isComplexBalanced_erase_virtualSource {F : FluxSystem n}
    {yStar : Fin n → ℝ} (hCB : F.IsComplexBalanced) (hVirt : F.IsVirtualSource yStar) :
    ∃ F' : FluxSystem n, (F'.network.complexes : Set (Fin n → ℝ)) =
        (F.network.complexes : Set (Fin n → ℝ)) \ {yStar} ∧
      F'.IsComplexBalanced ∧ F.FluxEquiv F' ∧
      (∀ y_i y_k : Fin n → ℝ,
        (y_i, yStar) ∈ F.network.reactions → (yStar, y_k) ∈ F.network.reactions → y_i ≠ y_k →
        F'.flux y_i y_k =
          F.flux y_i y_k + F.flux yStar y_k * (F.flux y_i yStar / F.inFlux yStar)) ∧
      (∀ y y' : Fin n → ℝ, y ≠ yStar → y' ≠ yStar →
        ((y, yStar) ∉ F.network.reactions ∨ (yStar, y') ∉ F.network.reactions) →
        F'.flux y y' = F.flux y y') :=
  ⟨F.eliminateVirtualSource yStar hCB hVirt, coe_complexes_eliminateVirtualSource hCB hVirt,
    isComplexBalanced_eliminateVirtualSource hCB hVirt, fluxEquiv_eliminateVirtualSource hCB hVirt,
    fun _ _ hi hk hik ↦ eliminateVirtualSource_flux_of_ne hCB hVirt
      (F.network.ne_of_mem_reactions hi) (F.network.ne_of_mem_reactions hk).symm hik,
    fun _ _ hy hy' hno ↦ eliminateVirtualSource_flux_of_not_path hCB hVirt hy hy' hno⟩

/-- The reversible 3-complex chain `(-1) ⇌ (0) ⇌ (1)` in `ℝ¹`. -/
@[expose] noncomputable def reversibleLineNetwork1D : ReactionNetwork 1 := by
  classical exact
    { complexes := {![-1], ![0], ![1]}
      reactions := {(![-1], ![0]), (![0], ![-1]), (![0], ![1]), (![1], ![0])}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          have h0 := congrFun h 0 <;> norm_num at h0 }

/-- Complex membership in `reversibleLineNetwork1D`. -/
@[simp] theorem mem_complexes_reversibleLineNetwork1D (y : Fin 1 → ℝ) :
    y ∈ reversibleLineNetwork1D.complexes ↔ y = ![-1] ∨ y = ![0] ∨ y = ![1] := by
  classical simp [reversibleLineNetwork1D]

/-- Reaction membership in `reversibleLineNetwork1D`. -/
@[simp] theorem mem_reactions_reversibleLineNetwork1D (e : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    e ∈ reversibleLineNetwork1D.reactions ↔
      e = (![-1], ![0]) ∨ e = (![0], ![-1]) ∨ e = (![0], ![1]) ∨ e = (![1], ![0]) := by
  classical simp [reversibleLineNetwork1D]

/-- Unit-flux system on the 3-complex reversible chain `(-1) ⇌ (0) ⇌ (1)` in `ℝ¹`. -/
@[expose] noncomputable def reversibleLineFlux1D : FluxSystem 1 :=
  ofEdgeFluxes reversibleLineNetwork1D fun _ ↦ ⟨1, zero_lt_one⟩

/-- Underlying network of `reversibleLineFlux1D`. -/
@[simp] theorem network_reversibleLineFlux1D :
    reversibleLineFlux1D.network = reversibleLineNetwork1D := network_ofEdgeFluxes _ _

private lemma flux_reversibleLineFlux1D_of_mem {x y : Fin 1 → ℝ}
    (h : (x, y) ∈ reversibleLineNetwork1D.reactions) : reversibleLineFlux1D.flux x y = 1 :=
  ofEdgeFluxes_flux_of_mem reversibleLineNetwork1D _ h

private lemma sum_reversibleLine_complexes {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ℝ) → M) :
    ∑ y ∈ reversibleLineFlux1D.network.complexes, f y = f ![-1] + (f ![0] + f ![1]) := by
  classical
  have hc : reversibleLineFlux1D.network.complexes = {![-1], ![0], ![1]} := by ext y; simp
  rw [hc]; repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
  rw [Finset.sum_singleton]

/-- Both directions `(-1) ⇌ (0)` belong to `reversibleLineFlux1D.network.reactions`. -/
theorem mem_reactions_reversibleLineFlux1D_negOne_zero :
    (![-1], ![0]) ∈ reversibleLineFlux1D.network.reactions ∧
      (![0], ![-1]) ∈ reversibleLineFlux1D.network.reactions := by simp

/-- The 3-complex chain flux system `reversibleLineFlux1D` is detailed-balanced. -/
theorem isDetailedBalanced_reversibleLineFlux1D : reversibleLineFlux1D.IsDetailedBalanced := by
  intro y y' hy; rw [network_reversibleLineFlux1D, mem_reactions_reversibleLineNetwork1D] at hy
  rcases hy with h | h | h | h <;>
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      rw [flux_reversibleLineFlux1D_of_mem (by simp), flux_reversibleLineFlux1D_of_mem (by simp)]

/-- The 3-complex chain flux system `reversibleLineFlux1D` is complex-balanced. -/
theorem isComplexBalanced_reversibleLineFlux1D : reversibleLineFlux1D.IsComplexBalanced :=
  isDetailedBalanced_reversibleLineFlux1D.isComplexBalanced

/-- The midpoint `![0]` is a virtual source of `reversibleLineFlux1D`. -/
theorem isVirtualSource_reversibleLineFlux1D : reversibleLineFlux1D.IsVirtualSource ![0] := by
  refine ⟨ReactionNetwork.mem_sourceComplexes.mpr ⟨![1], by simp⟩, ?_⟩
  rw [netFluxVector_def, sum_reversibleLine_complexes, flux_reversibleLineFlux1D_of_mem (by simp),
    reversibleLineFlux1D.flux_self_eq_zero ![0], flux_reversibleLineFlux1D_of_mem (by simp)]
  ext i; fin_cases i; norm_num

private lemma inFlux_reversibleLineFlux1D_zero : reversibleLineFlux1D.inFlux ![0] = 2 := by
  rw [inFlux_def, sum_reversibleLine_complexes, flux_reversibleLineFlux1D_of_mem (by simp),
    reversibleLineFlux1D.flux_self_eq_zero ![0], flux_reversibleLineFlux1D_of_mem (by simp)]
  norm_num

/-- Genuine looplessness counterexample showing why `y_i ≠ y_k` cannot be dropped from the
explicit edge-flux formula in virtual-source elimination: on `reversibleLineFlux1D`, `(![-1], ![0])`
and `(![0], ![-1])` are both present, yet no loopless flux system `F'` can match the diagonal
formula at `![-1]`. -/
theorem counterexample_diagonal_flux_formula_on_reversible (F' : FluxSystem 1) :
    F'.flux ![-1] ![-1] ≠
      reversibleLineFlux1D.flux ![-1] ![-1] +
        reversibleLineFlux1D.flux ![0] ![-1] *
          (reversibleLineFlux1D.flux ![-1] ![0] / reversibleLineFlux1D.inFlux ![0]) := by
  rw [F'.flux_self_eq_zero ![-1], reversibleLineFlux1D.flux_self_eq_zero ![-1],
    flux_reversibleLineFlux1D_of_mem (by simp), flux_reversibleLineFlux1D_of_mem (by simp),
    inFlux_reversibleLineFlux1D_zero]; norm_num

end EliminateVirtualSource

section SupportReduction
variable {n : ℕ}

/-- In a complex-balanced flux system, any complex outside `sourceComplexes` has neither outgoing
nor incoming reactions. -/
theorem not_mem_reactions_of_isComplexBalanced_not_mem_sourceComplexes {F : FluxSystem n}
    (hCB : F.IsComplexBalanced) {y : Fin n → ℝ} (hy : y ∉ F.network.sourceComplexes)
    (z : Fin n → ℝ) : (y, z) ∉ F.network.reactions ∧ (z, y) ∉ F.network.reactions :=
  ⟨F.network.not_mem_reactions_left_of_not_mem_sourceComplexes hy z,
    hCB.isWeaklyReversible.not_mem_reactions_right_of_not_mem_sourceComplexes hy z⟩

/-- Erases a non-source complex `yStar` from a complex-balanced flux system `F`, leaving reactions
and fluxes unchanged since `yStar` is isolated in `F.network`. -/
@[expose] noncomputable def eraseNonSourceComplex (F : FluxSystem n) (yStar : Fin n → ℝ)
    (hCB : F.IsComplexBalanced) (hns : yStar ∉ F.network.sourceComplexes) : FluxSystem n := by
  classical exact
    { network :=
        { complexes := F.network.complexes.erase yStar
          reactions := F.network.reactions
          reactions_subset := fun e he ↦ by
            have hno := not_mem_reactions_of_isComplexBalanced_not_mem_sourceComplexes hCB hns
            exact ⟨Finset.mem_erase.mpr ⟨fun h ↦ (hno e.2).1 (h ▸ he),
                F.network.fst_mem_complexes he⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ (hno e.1).2 (h ▸ he), F.network.snd_mem_complexes he⟩⟩
          loopless := F.network.loopless }
      flux := F.flux, flux_pos := F.flux_pos, flux_eq_zero_of_notMem := F.flux_eq_zero_of_notMem }

/-- Membership in the complex set of `F.eraseNonSourceComplex yStar hCB hns`. -/
@[simp, grind =] theorem mem_complexes_eraseNonSourceComplex {F : FluxSystem n}
    {yStar y : Fin n → ℝ} (hCB : F.IsComplexBalanced) (hns : yStar ∉ F.network.sourceComplexes) :
    y ∈ (F.eraseNonSourceComplex yStar hCB hns).network.complexes ↔
      y ∈ F.network.complexes ∧ y ≠ yStar := by
  classical simp [eraseNonSourceComplex, and_comm]

/-- `eraseNonSourceComplex` preserves the reaction set. -/
@[simp, grind =] theorem reactions_eraseNonSourceComplex {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hns : yStar ∉ F.network.sourceComplexes) :
    (F.eraseNonSourceComplex yStar hCB hns).network.reactions = F.network.reactions := rfl

/-- `eraseNonSourceComplex` preserves the flux function. -/
@[simp, grind =] theorem flux_eraseNonSourceComplex {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hns : yStar ∉ F.network.sourceComplexes) :
    (F.eraseNonSourceComplex yStar hCB hns).flux = F.flux := rfl

/-- Erasing a non-source complex from a complex-balanced flux system preserves flux equivalence. -/
theorem fluxEquiv_eraseNonSourceComplex {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hns : yStar ∉ F.network.sourceComplexes) :
    F.FluxEquiv (F.eraseNonSourceComplex yStar hCB hns) := by
  classical
  let F' := F.eraseNonSourceComplex yStar hCB hns
  rw [fluxEquiv_iff_forall]; intro u
  by_cases hu : u = yStar
  · subst hu; rw [F.netFluxVector_eq_zero_of_not_mem_sourceComplexes hns,
      F'.netFluxVector_eq_zero_of_not_mem_complexes (by simp [F'])]
  · have hno := (not_mem_reactions_of_isComplexBalanced_not_mem_sourceComplexes hCB hns u).2
    rw [netFluxVector_def, netFluxVector_def, show F'.network.complexes =
      F.network.complexes.erase yStar from rfl, flux_eraseNonSourceComplex]
    exact (sum_erase_of_eq_zero F.network.complexes yStar (fun y ↦ F.flux u y • (y - u))
      (by rw [F.flux_eq_zero_of_notMem hno, zero_smul])).symm

/-- Erasing a non-source complex from a complex-balanced flux system preserves complex balance. -/
theorem isComplexBalanced_eraseNonSourceComplex {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hCB : F.IsComplexBalanced) (hns : yStar ∉ F.network.sourceComplexes) :
    (F.eraseNonSourceComplex yStar hCB hns).IsComplexBalanced := by
  classical
  let F' := F.eraseNonSourceComplex yStar hCB hns
  intro u hu
  have hu_mem : u ∈ F.network.complexes := ((mem_complexes_eraseNonSourceComplex hCB hns).mp hu).1
  have hno := not_mem_reactions_of_isComplexBalanced_not_mem_sourceComplexes hCB hns u
  rw [outFlux_def, inFlux_def, show F'.network.complexes =
      F.network.complexes.erase yStar from rfl, flux_eraseNonSourceComplex,
    sum_erase_of_eq_zero F.network.complexes yStar (fun y ↦ F.flux u y)
      (F.flux_eq_zero_of_notMem hno.2),
    sum_erase_of_eq_zero F.network.complexes yStar (fun y ↦ F.flux y u)
      (F.flux_eq_zero_of_notMem hno.1)]
  simpa [outFlux_def, inFlux_def] using hCB u hu_mem

/-- Erasing a non-source complex from a detailed-balanced flux system preserves detailed balance.
-/
theorem isDetailedBalanced_eraseNonSourceComplex {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hDB : F.IsDetailedBalanced) (hns : yStar ∉ F.network.sourceComplexes) :
    (F.eraseNonSourceComplex yStar hDB.isComplexBalanced hns).IsDetailedBalanced := by
  intro y y' hy; rw [reactions_eraseNonSourceComplex] at hy; rw [flux_eraseNonSourceComplex]
  exact hDB hy

private lemma exists_subset_sourceComplexes_of_step [DecidableEq (Fin n → ℝ)]
    (P : FluxSystem n → Prop)
    (hstep : ∀ (G : FluxSystem n) (yStar : Fin n → ℝ), P G → G.netFluxVector yStar = 0 →
      ∃ G' : FluxSystem n, P G' ∧ G.FluxEquiv G' ∧
        ∀ y, y ∈ G'.network.complexes ↔ y ∈ G.network.complexes ∧ y ≠ yStar)
    (F : FluxSystem n) :
    ∀ k : ℕ, ∀ Ftilde : FluxSystem n,
      (Ftilde.network.complexes \ F.network.sourceComplexes).card = k →
      P Ftilde → F.FluxEquiv Ftilde → ∃ F' : FluxSystem n,
        P F' ∧ F'.network.complexes ⊆ F.network.sourceComplexes ∧ F.FluxEquiv F' := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Ftilde hk hP hFE
    by_cases hsub : Ftilde.network.complexes ⊆ F.network.sourceComplexes
    · exact ⟨Ftilde, hP, hsub, hFE⟩
    · obtain ⟨yStar, hyStar_mem, hyStar_not⟩ := Finset.not_subset.mp hsub
      have hyStar_sdiff : yStar ∈ Ftilde.network.complexes \ F.network.sourceComplexes :=
        Finset.mem_sdiff.mpr ⟨hyStar_mem, hyStar_not⟩
      have hnet : Ftilde.netFluxVector yStar = 0 := (fluxEquiv_iff_forall.mp hFE yStar).symm.trans
        (F.netFluxVector_eq_zero_of_not_mem_sourceComplexes hyStar_not)
      obtain ⟨Fnext, hPnext, hFEnext, hmem_next⟩ := hstep Ftilde yStar hP hnet
      have hsdiff_eq : Fnext.network.complexes \ F.network.sourceComplexes =
          (Ftilde.network.complexes \ F.network.sourceComplexes).erase yStar := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, hmem_next]; tauto
      have hlt : (Fnext.network.complexes \ F.network.sourceComplexes).card < k := by
        rw [hsdiff_eq, ← hk]; exact Finset.card_erase_lt_of_mem hyStar_sdiff
      exact ih _ hlt Fnext rfl hPnext (hFE.trans hFEnext)

/-- A flux system `F` is flux equivalent to some complex-balanced flux system if and only if it is
flux equivalent to a complex-balanced flux system whose complexes are a subset of
`F.network.sourceComplexes`. -/
theorem exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes (F : FluxSystem n) :
    (∃ F' : FluxSystem n, F'.IsComplexBalanced ∧ F.FluxEquiv F') ↔
      ∃ F' : FluxSystem n, F'.IsComplexBalanced ∧
        F'.network.complexes ⊆ F.network.sourceComplexes ∧ F.FluxEquiv F' := by
  classical refine ⟨?_, fun ⟨F', hCB', _, hFE'⟩ ↦ ⟨F', hCB', hFE'⟩⟩; rintro ⟨Ftilde, hCB, hFE⟩
  refine exists_subset_sourceComplexes_of_step IsComplexBalanced (fun G yStar hG hnet ↦ ?_)
    F _ Ftilde rfl hCB hFE
  by_cases hsrc : yStar ∈ G.network.sourceComplexes
  · exact ⟨G.eliminateVirtualSource yStar hG ⟨hsrc, hnet⟩,
      isComplexBalanced_eliminateVirtualSource hG ⟨hsrc, hnet⟩,
      fluxEquiv_eliminateVirtualSource hG ⟨hsrc, hnet⟩,
      fun _ ↦ mem_complexes_eliminateVirtualSource hG ⟨hsrc, hnet⟩⟩
  · exact ⟨G.eraseNonSourceComplex yStar hG hsrc, isComplexBalanced_eraseNonSourceComplex hG hsrc,
      fluxEquiv_eraseNonSourceComplex hG hsrc, fun _ ↦ mem_complexes_eraseNonSourceComplex hG hsrc⟩

end SupportReduction

section DetailedBalanced
variable {n : ℕ}

/-- Eliminating a virtual source from a detailed-balanced flux system preserves detailed balance.
-/
theorem isDetailedBalanced_eliminateVirtualSource {F : FluxSystem n} {yStar : Fin n → ℝ}
    (hDB : F.IsDetailedBalanced) (hVirt : F.IsVirtualSource yStar) :
    (F.eliminateVirtualSource yStar hDB.isComplexBalanced hVirt).IsDetailedBalanced := by
  rw [isDetailedBalanced_iff_forall]; intro u v
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hu : u = yStar
    · subst hu; rw [eliminateVirtualSource_flux_eq_zero_of_fst hDB.isComplexBalanced hVirt,
        eliminateVirtualSource_flux_eq_zero_of_snd hDB.isComplexBalanced hVirt]
    · by_cases hv : v = yStar
      · subst hv; rw [eliminateVirtualSource_flux_eq_zero_of_snd hDB.isComplexBalanced hVirt,
          eliminateVirtualSource_flux_eq_zero_of_fst hDB.isComplexBalanced hVirt]
      · rw [eliminateVirtualSource_flux_of_ne hDB.isComplexBalanced hVirt hu hv huv,
          eliminateVirtualSource_flux_of_ne hDB.isComplexBalanced hVirt hv hu (Ne.symm huv),
          hDB.flux_comm u v, hDB.flux_comm yStar v, hDB.flux_comm u yStar]; ring

/-- Virtual-source elimination theorem for detailed-balanced flux systems: any virtual source
`yStar` can be removed while preserving flux equivalence and detailed balance, with explicit
off-diagonal edge fluxes. -/
theorem exists_fluxEquiv_isDetailedBalanced_erase_virtualSource {F : FluxSystem n}
    {yStar : Fin n → ℝ} (hDB : F.IsDetailedBalanced) (hVirt : F.IsVirtualSource yStar) :
    ∃ F' : FluxSystem n, (F'.network.complexes : Set (Fin n → ℝ)) =
        (F.network.complexes : Set (Fin n → ℝ)) \ {yStar} ∧
      F'.IsDetailedBalanced ∧ F.FluxEquiv F' ∧
      (∀ y_i y_k : Fin n → ℝ,
        (y_i, yStar) ∈ F.network.reactions → (yStar, y_k) ∈ F.network.reactions → y_i ≠ y_k →
        F'.flux y_i y_k =
          F.flux y_i y_k + F.flux yStar y_k * (F.flux y_i yStar / F.inFlux yStar)) ∧
      (∀ y y' : Fin n → ℝ, y ≠ yStar → y' ≠ yStar →
        ((y, yStar) ∉ F.network.reactions ∨ (yStar, y') ∉ F.network.reactions) →
        F'.flux y y' = F.flux y y') :=
  ⟨F.eliminateVirtualSource yStar hDB.isComplexBalanced hVirt,
    coe_complexes_eliminateVirtualSource hDB.isComplexBalanced hVirt,
    isDetailedBalanced_eliminateVirtualSource hDB hVirt,
    fluxEquiv_eliminateVirtualSource hDB.isComplexBalanced hVirt,
    fun _ _ hi hk hik ↦ eliminateVirtualSource_flux_of_ne hDB.isComplexBalanced hVirt
      (F.network.ne_of_mem_reactions hi) (F.network.ne_of_mem_reactions hk).symm hik,
    fun _ _ hy hy' hno ↦
      eliminateVirtualSource_flux_of_not_path hDB.isComplexBalanced hVirt hy hy' hno⟩

/-- A flux system `F` is flux equivalent to some detailed-balanced flux system if and only if it is
flux equivalent to a detailed-balanced flux system whose complexes are a subset of
`F.network.sourceComplexes`. -/
theorem exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes (F : FluxSystem n) :
    (∃ F' : FluxSystem n, F'.IsDetailedBalanced ∧ F.FluxEquiv F') ↔
      ∃ F' : FluxSystem n, F'.IsDetailedBalanced ∧
        F'.network.complexes ⊆ F.network.sourceComplexes ∧ F.FluxEquiv F' := by
  classical refine ⟨?_, fun ⟨F', hDB', _, hFE'⟩ ↦ ⟨F', hDB', hFE'⟩⟩; rintro ⟨Ftilde, hDB, hFE⟩
  refine exists_subset_sourceComplexes_of_step IsDetailedBalanced (fun G yStar hG hnet ↦ ?_)
    F _ Ftilde rfl hDB hFE
  by_cases hsrc : yStar ∈ G.network.sourceComplexes
  · exact ⟨G.eliminateVirtualSource yStar hG.isComplexBalanced ⟨hsrc, hnet⟩,
      isDetailedBalanced_eliminateVirtualSource hG ⟨hsrc, hnet⟩,
      fluxEquiv_eliminateVirtualSource hG.isComplexBalanced ⟨hsrc, hnet⟩,
      fun _ ↦ mem_complexes_eliminateVirtualSource hG.isComplexBalanced ⟨hsrc, hnet⟩⟩
  · exact ⟨G.eraseNonSourceComplex yStar hG.isComplexBalanced hsrc,
      isDetailedBalanced_eraseNonSourceComplex hG hsrc,
      fluxEquiv_eraseNonSourceComplex hG.isComplexBalanced hsrc,
      fun _ ↦ mem_complexes_eraseNonSourceComplex hG.isComplexBalanced hsrc⟩

end DetailedBalanced

end FluxSystem

namespace ReactionNetwork

/-- A reaction network `G` admits a flux system equivalent to a complex-balanced flux system if and
only if it admits one equivalent to a complex-balanced flux system using only complexes in
`G.sourceComplexes`. -/
theorem exists_flux_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes
    {n : ℕ} (G : ReactionNetwork n) :
    (∃ F : FluxSystem n, F.network = G ∧
      ∃ F' : FluxSystem n, F'.IsComplexBalanced ∧ F.FluxEquiv F') ↔
    (∃ F : FluxSystem n, F.network = G ∧ ∃ F' : FluxSystem n,
      F'.IsComplexBalanced ∧ F'.network.complexes ⊆ G.sourceComplexes ∧ F.FluxEquiv F') := by
  refine ⟨?_, fun ⟨F, hG, F', hCB, _, hFE⟩ ↦ ⟨F, hG, F', hCB, hFE⟩⟩; rintro ⟨F, rfl, h⟩
  obtain ⟨F', hCB', hsub', hFE'⟩ :=
    (FluxSystem.exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes F).mp h
  exact ⟨F, rfl, F', hCB', hsub', hFE'⟩

/-- A reaction network `G` admits a flux system equivalent to a detailed-balanced flux system if and
only if it admits one equivalent to a detailed-balanced flux system using only complexes in
`G.sourceComplexes`. -/
theorem exists_flux_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes
    {n : ℕ} (G : ReactionNetwork n) :
    (∃ F : FluxSystem n, F.network = G ∧
      ∃ F' : FluxSystem n, F'.IsDetailedBalanced ∧ F.FluxEquiv F') ↔
    (∃ F : FluxSystem n, F.network = G ∧ ∃ F' : FluxSystem n,
      F'.IsDetailedBalanced ∧ F'.network.complexes ⊆ G.sourceComplexes ∧ F.FluxEquiv F') := by
  refine ⟨?_, fun ⟨F, hG, F', hDB, _, hFE⟩ ↦ ⟨F, hG, F', hDB, hFE⟩⟩; rintro ⟨F, rfl, h⟩
  obtain ⟨F', hDB', hsub', hFE'⟩ :=
    (FluxSystem.exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes F).mp h
  exact ⟨F, rfl, F', hDB', hsub', hFE'⟩

end ReactionNetwork

end Papers.arxiv_1812_06214
