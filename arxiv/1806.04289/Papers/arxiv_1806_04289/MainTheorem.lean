module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.Defs
public import Papers.arxiv_1806_04289.UprootedTrees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enumeration of Standard Monomials of `M_n^{(n-2)}` and Spherical Parking Functions

This module proves Corollary 3.9 of Dochtermann and King (`arXiv:1806.04289v4`): for every `n ≥ 2`,
the number of spherical parking functions `|∂(stan_n^{n-2})|` equals `(n - 1)^(n - 1)`, and the
number of standard monomials of `M_n^{(n-2)}` (and `Module.finrank K (S ⧸ M_n^{(n-2)})`) equals
`(n + 1)^(n - 1) + (n - 1)^(n - 1)`, via the raised-coordinate fiber recursion matching Takács's
forest count `takacsForestCount`.

## Main declarations

- `raisedCoordSet`, `sphericalRaisedFinset`, `sphericalRaisedCount`: the raised-coordinate subset
  `{i | 2 ≤ (x i).1}`, the fiber of spherical parking functions with a prescribed raised set, and
  its cardinality `F(n, s)`.
- `sphericalRaisedCount_zero`, `sphericalRaisedCount_self`, `sphericalRaisedCount_rec`,
  `sphericalRaisedCount_eq_takacsForestCount`: recursion and identification
  `sphericalRaisedCount n s = takacsForestCount n s`.
- `card_sphericalParkingFunctions`: `(sphericalParkingFunctions n).card = (n - 1)^(n - 1)` for
  `n ≥ 2`.
- `natCard_standardMonomialExponents_codimOneSkeletonIdeal`,
  `finrank_quotient_codimOneSkeletonIdeal`: Corollary 3.9: the number of standard monomials of
  `M_n^{(n-2)}` (and `Module.finrank K (S ⧸ M_n^{(n-2)})`) equals
  `(n + 1)^(n - 1) + (n - 1)^(n - 1)` for `n ≥ 2`.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.2, Corollary 3.9 (`|stan_n^{n-2}| = (n + 1)^{n - 1} + (n - 1)^{n - 1}` and
    `|∂(stan_n^{n-2})| = (n - 1)^{n - 1}`):
    `natCard_standardMonomialExponents_codimOneSkeletonIdeal`,
    `finrank_quotient_codimOneSkeletonIdeal`, `card_sphericalParkingFunctions`.
  - Raised-coordinate fiber recursion matching `takacsForestCount`:
    `sphericalRaisedCount_zero`, `sphericalRaisedCount_self`, `sphericalRaisedCount_rec`,
    `sphericalRaisedCount_eq_takacsForestCount`.
-/

public section

namespace Papers.arxiv_1806_04289

section CombinatoricsSection

open Combinatorics

/-! ### 1. Raised-Coordinate Fibers and Permutation Symmetry -/

/-- The subset of coordinates of `x : Fin m → Fin m` whose exponent is raised strictly above `1`
(i.e. `2 ≤ (x i).1`). -/
@[expose] def raisedCoordSet {m : ℕ} (x : Fin m → Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ 2 ≤ (x i).1

/-- Definitional unfolding of `raisedCoordSet`. -/
lemma raisedCoordSet_def {m : ℕ} (x : Fin m → Fin m) :
    raisedCoordSet x = Finset.univ.filter fun i : Fin m ↦ 2 ≤ (x i).1 := by rfl

@[simp, grind =]
lemma mem_raisedCoordSet {m : ℕ} {x : Fin m → Fin m} {i : Fin m} :
    i ∈ raisedCoordSet x ↔ 2 ≤ (x i).1 := by
  simp [raisedCoordSet_def]

/-- The finset of spherical parking functions of length `n + 1` whose raised-coordinate set equals
`S : Finset (Fin (n + 1))`. -/
@[expose] def sphericalRaisedFinset (n : ℕ) (S : Finset (Fin (n + 1))) :
    Finset (Fin (n + 1) → Fin (n + 1)) :=
  (sphericalParkingFunctions (n + 1)).filter fun x ↦ raisedCoordSet x = S

/-- Definitional unfolding of `sphericalRaisedFinset`. -/
lemma sphericalRaisedFinset_def (n : ℕ) (S : Finset (Fin (n + 1))) :
    sphericalRaisedFinset n S =
      (sphericalParkingFunctions (n + 1)).filter fun x ↦ raisedCoordSet x = S := by rfl

@[simp, grind =]
lemma mem_sphericalRaisedFinset {n : ℕ} {S : Finset (Fin (n + 1))}
    {x : Fin (n + 1) → Fin (n + 1)} :
    x ∈ sphericalRaisedFinset n S ↔ IsSphericalParkingFunction x ∧ raisedCoordSet x = S := by
  simp [sphericalRaisedFinset_def]

/-- Permuting coordinates gives a cardinality-preserving bijection between
`sphericalRaisedFinset n S₁` and `sphericalRaisedFinset n S₂` whenever `S₁.card = S₂.card`. -/
theorem card_sphericalRaisedFinset_eq_of_card_eq {n : ℕ} (hn : 1 ≤ n)
    {S₁ S₂ : Finset (Fin (n + 1))} (hcard : S₁.card = S₂.card) :
    (sphericalRaisedFinset n S₁).card = (sphericalRaisedFinset n S₂).card := by
  classical
  have hcompl : S₁ᶜ.card = S₂ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 : {i : Fin (n + 1) // i ∈ S₂} ≃ {i : Fin (n + 1) // i ∈ S₁} :=
    Fintype.equivOfCardEq (by simp [hcard])
  let e2 : {i : Fin (n + 1) // i ∉ S₂} ≃ {i : Fin (n + 1) // i ∉ S₁} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {i : Fin (n + 1) // i ∉ S₂} = S₂ᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_compl.mpr hi⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_compl.mp hi⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have h2 : Fintype.card {i : Fin (n + 1) // i ∉ S₁} = S₁ᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_compl.mpr hi⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_compl.mp hi⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, h2, hcompl])
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (Equiv.sumCompl (· ∈ S₂)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S₁)))
  have hσ_mem : ∀ i : Fin (n + 1), σ i ∈ S₁ ↔ i ∈ S₂ := by
    intro i
    by_cases hi : i ∈ S₂
    · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl, hi, iff_true]
      exact (e1 ⟨i, hi⟩).2
    · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumCompl_apply_inr, hi, iff_false]
      exact (e2 ⟨i, hi⟩).2
  refine Finset.card_bij (fun x _ ↦ x ∘ σ) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_)
  · rw [mem_sphericalRaisedFinset] at hx ⊢
    refine ⟨(isSphericalParkingFunction_comp_equiv (by omega) x σ).mpr hx.1, ?_⟩
    ext i
    rw [mem_raisedCoordSet, Function.comp_apply, ← mem_raisedCoordSet, hx.2, hσ_mem]
  · funext i
    have hi := congrFun h (σ.symm i)
    simpa using hi
  · rw [mem_sphericalRaisedFinset] at hy
    refine ⟨y ∘ σ.symm, mem_sphericalRaisedFinset.mpr ⟨?_, ?_⟩, by ext i; simp⟩
    · exact (isSphericalParkingFunction_comp_equiv (by omega) y σ.symm).mpr hy.1
    · ext i
      rw [mem_raisedCoordSet, Function.comp_apply, ← mem_raisedCoordSet, hy.2, ← hσ_mem,
        Equiv.apply_symm_apply]

/-- Canonical initial subset `{i : Fin (n + 1) | i.1 < t}` of size `t ≤ n + 1`. -/
def initRaisedSet (n t : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < t

/-- Cardinality of `initRaisedSet n t`: for `t ≤ n + 1`, `(initRaisedSet n t).card = t`. -/
lemma card_initRaisedSet {n t : ℕ} (ht : t ≤ n + 1) : (initRaisedSet n t).card = t := by
  have hbij : (initRaisedSet n t).card = (Finset.range t).card :=
    Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- `sphericalRaisedCount n s` is the number `F(n, s)` of spherical parking functions of length
`n + 1` with a fixed set of `n - s` raised variables (and all other `s + 1` variables equal to
`1`). -/
@[expose] def sphericalRaisedCount (n s : ℕ) : ℕ :=
  (sphericalRaisedFinset n (initRaisedSet n (n - s))).card

/-- Definitional unfolding of `sphericalRaisedCount`. -/
lemma sphericalRaisedCount_def (n s : ℕ) :
    sphericalRaisedCount n s = (sphericalRaisedFinset n (initRaisedSet n (n - s))).card := by rfl

/-- For any `S ⊆ Fin (n + 1)` with `S.card = n - s` (`1 ≤ n`, `s ≤ n`),
`(sphericalRaisedFinset n S).card = sphericalRaisedCount n s`. -/
theorem card_sphericalRaisedFinset_eq {n s : ℕ} (hn : 1 ≤ n) {S : Finset (Fin (n + 1))}
    (hS : S.card = n - s) :
    (sphericalRaisedFinset n S).card = sphericalRaisedCount n s := by
  rw [sphericalRaisedCount_def]
  exact card_sphericalRaisedFinset_eq_of_card_eq hn (hS.trans (card_initRaisedSet (by omega)).symm)

/-! ### 2. Base Cases and Raised-Coordinate Recursion -/

/-- Base case `F(n, 0) = 0` for `n ≥ 1`: raising `n` of `n + 1` variables violates the
`M_{n+1}^{(n-1)}` standard-monomial condition (`r = n` requires fewer than `n` coordinates `≥ 2`).
-/
theorem sphericalRaisedCount_zero {n : ℕ} (hn : 1 ≤ n) : sphericalRaisedCount n 0 = 0 := by
  rw [sphericalRaisedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_sphericalRaisedFinset] at hx
  have hcard := ((isSphericalParkingFunction_iff_card (by omega) x).mp hx.1).2 n hn (by omega)
  have hsub : (n + 1) - n + 1 = 2 := by omega
  rw [hsub] at hcard
  have heq : (Finset.univ.filter fun i : Fin (n + 1) ↦ 2 ≤ (x i).1) = initRaisedSet n n := by
    simpa [raisedCoordSet_def] using hx.2
  rw [heq, card_initRaisedSet (by omega)] at hcard
  omega

/-- No spherical parking function of length `n + 1` can have `n + 1` raised variables either. -/
theorem card_sphericalRaisedFinset_univ {n : ℕ} (hn : 1 ≤ n) :
    (sphericalRaisedFinset n Finset.univ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_sphericalRaisedFinset] at hx
  have hcard := ((isSphericalParkingFunction_iff_card (by omega) x).mp hx.1).2 n hn (by omega)
  have hsub : (n + 1) - n + 1 = 2 := by omega
  rw [hsub] at hcard
  have heq : (Finset.univ.filter fun i : Fin (n + 1) ↦ 2 ≤ (x i).1) = Finset.univ := by
    simpa [raisedCoordSet_def] using hx.2
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Base case `F(n, n) = 1` for `n ≥ 1`: when zero variables are raised, the unique spherical
parking function is the constant sequence `(1, …, 1)`. -/
theorem sphericalRaisedCount_self {n : ℕ} (hn : 1 ≤ n) : sphericalRaisedCount n n = 1 := by
  rw [sphericalRaisedCount_def, Nat.sub_self]
  have hemp : initRaisedSet n 0 = ∅ := by
    ext i
    simp [initRaisedSet]
  rw [hemp]
  let ones : Fin (n + 1) → Fin (n + 1) := fun _ ↦ ⟨1, by omega⟩
  have hones_mem : ones ∈ sphericalRaisedFinset n ∅ := by
    rw [mem_sphericalRaisedFinset]
    refine ⟨(isSphericalParkingFunction_iff_card (by omega) ones).mpr ⟨fun _ ↦ le_rfl,
      fun r hr1 hrn ↦ ?_⟩, ?_⟩
    · have hf : (Finset.univ.filter fun i : Fin (n + 1) ↦ n + 1 - r + 1 ≤ (ones i).1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have h1 : (ones i).1 = 1 := by rfl
        omega
      rw [hf, Finset.card_empty]
      omega
    · ext i
      have h1 : (ones i).1 = 1 := by rfl
      simp only [mem_raisedCoordSet, Finset.notMem_empty, iff_false]
      omega
  have heq : sphericalRaisedFinset n ∅ = {ones} := by
    ext x
    rw [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hones_mem⟩
    rw [mem_sphericalRaisedFinset] at hx
    funext i
    have hge1 : 1 ≤ (x i).1 := hx.1.1 i
    have hnot2 : ¬ 2 ≤ (x i).1 := by
      have hi : i ∉ raisedCoordSet x := by rw [hx.2]; exact Finset.notMem_empty i
      simpa [mem_raisedCoordSet] using hi
    have h1 : (ones i).1 = 1 := by rfl
    exact Fin.ext (by omega)
  rw [heq, Finset.card_singleton]

/-- Recursion for `sphericalRaisedCount`: for every `n ≥ 2` and `1 ≤ s ≤ n`,
`sphericalRaisedCount n s = ∑ j ∈ Finset.range (n - s + 1), (n - s).choose j *
  sphericalRaisedCount (n - 1) (s + j - 1)`. -/
theorem sphericalRaisedCount_rec {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n) :
    sphericalRaisedCount n s =
      ∑ j ∈ Finset.range (n - s + 1),
        (n - s).choose j * sphericalRaisedCount (n - 1) (s + j - 1) := by
  classical
  set t := n - s with ht_def
  set S : Finset (Fin (n + 1)) := initRaisedSet n t
  have hS_card : S.card = t := card_initRaisedSet (by omega)
  have hpart :
      sphericalRaisedFinset n S =
        S.powerset.biUnion fun J ↦
          (sphericalRaisedFinset n S).filter fun x ↦
            (Finset.univ.filter fun i : Fin (n + 1) ↦ (x i).1 = 2) = J := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i : Fin (n + 1) ↦ (x i).1 = 2, ?_, hx, rfl⟩
      intro i hi
      have h2 := (Finset.mem_filter.mp hi).2
      rw [← (mem_sphericalRaisedFinset.mp hx).2, mem_raisedCoordSet]
      omega
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (S.powerset : Set (Finset (Fin (n + 1))))
      (fun J ↦ (sphericalRaisedFinset n S).filter fun x ↦
        (Finset.univ.filter fun i : Fin (n + 1) ↦ (x i).1 = 2) = J) := by
    intro J₁ _ J₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [sphericalRaisedCount_def, ← ht_def, hpart, Finset.card_biUnion hdisj]
  -- For every `J ⊆ S`, prove the fiber has cardinality
  -- `sphericalRaisedCount (n - 1) (s + J.card - 1)`.
  have hfiber : ∀ J ∈ S.powerset,
      ((sphericalRaisedFinset n S).filter fun x ↦
          (Finset.univ.filter fun i : Fin (n + 1) ↦ (x i).1 = 2) = J).card =
        sphericalRaisedCount (n - 1) (s + J.card - 1) := by
    intro J hJ
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    have hS_lt_n : ∀ i ∈ S, i.1 < n := by
      intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      omega
    set T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Fin.castSucc i ∈ S \ J
    have hT_card : T.card = (n - 1) - (s + J.card - 1) := by
      have hbij : T.card = (S \ J).card :=
        Finset.card_bij (fun i _ ↦ Fin.castSucc i)
          (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
          (fun x hx ↦ ⟨⟨x.1, hS_lt_n x (Finset.mem_sdiff.mp hx).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castSucc] using hx⟩,
            Fin.ext rfl⟩)
      have hcard_sdiff : (S \ J).card = t - J.card := by
        rw [Finset.card_sdiff_of_subset hJS, hS_card]
      have hJ_le : J.card ≤ t := by
        have := Finset.card_le_card hJS
        omega
      omega
    have hn_eq : (n - 1) + 1 = n := by omega
    let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq
    let T' : Finset (Fin ((n - 1) + 1)) := T.map eFin.symm.toEmbedding
    have hT'_card : T'.card = (n - 1) - (s + J.card - 1) := by rw [Finset.card_map, hT_card]
    rw [← card_sphericalRaisedFinset_eq (n := n - 1) (s := s + J.card - 1) (by omega) hT'_card]
    let fwd (x : Fin (n + 1) → Fin (n + 1)) : Fin ((n - 1) + 1) → Fin ((n - 1) + 1) :=
      fun i ↦
        if Fin.castSucc (eFin i) ∈ S \ J then
          ⟨(x (Fin.castSucc (eFin i))).1 - 1, by
            have hxlt := (x (Fin.castSucc (eFin i))).2
            omega⟩
        else
          ⟨1, by omega⟩
    let bwd (y : Fin ((n - 1) + 1) → Fin ((n - 1) + 1)) : Fin (n + 1) → Fin (n + 1) :=
      fun k ↦
        if h1 : k ∈ S \ J then
          ⟨(y (eFin.symm ⟨k.1, hS_lt_n k (Finset.mem_sdiff.mp h1).1⟩)).1 + 1, by
            have hylt := (y (eFin.symm ⟨k.1, hS_lt_n k (Finset.mem_sdiff.mp h1).1⟩)).2
            omega⟩
        else if k ∈ J then
          ⟨2, by omega⟩
        else
          ⟨1, by omega⟩
    have hfwd_val : ∀ x i, (fwd x i).1 =
        if Fin.castSucc (eFin i) ∈ S \ J then (x (Fin.castSucc (eFin i))).1 - 1 else 1 := by
      intro x i
      dsimp only [fwd]
      split_ifs <;> rfl
    have hbwd_val : ∀ y k, (bwd y k).1 =
        if h1 : k ∈ S \ J then
          (y (eFin.symm ⟨k.1, hS_lt_n k (Finset.mem_sdiff.mp h1).1⟩)).1 + 1
        else if k ∈ J then 2 else 1 := by
      intro y k
      dsimp only [bwd]
      split_ifs <;> rfl
    refine Finset.card_bij (fun x _ ↦ fwd x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun y hy ↦ ?_)
    · rw [Finset.mem_filter, mem_sphericalRaisedFinset] at hx
      rcases hx with ⟨⟨hx_sph, hx_S⟩, hx_J⟩
      have hx_ge3 : ∀ k ∈ S \ J, 3 ≤ (x k).1 := by
        intro k hk
        have hkS : k ∈ raisedCoordSet x := hx_S.symm ▸ (Finset.mem_sdiff.mp hk).1
        have hkJ : k ∉ Finset.univ.filter fun i : Fin (n + 1) ↦ (x i).1 = 2 :=
          hx_J.symm ▸ (Finset.mem_sdiff.mp hk).2
        rw [mem_raisedCoordSet] at hkS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkJ
        omega
      have hx_le2 : ∀ k ∉ S \ J, (x k).1 ≤ 2 := by
        intro k hk
        by_cases hkS : k ∈ S
        · have hkJ : k ∈ J := by
            by_contra hnot
            exact hk (Finset.mem_sdiff.mpr ⟨hkS, hnot⟩)
          have hmem : k ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ (x i).1 = 2 :=
            hx_J.symm ▸ hkJ
          have h2 := (Finset.mem_filter.mp hmem).2
          omega
        · have hnot : k ∉ raisedCoordSet x := hx_S.symm ▸ hkS
          rw [mem_raisedCoordSet] at hnot
          omega
      rw [mem_sphericalRaisedFinset]
      refine ⟨(isSphericalParkingFunction_iff_card (by omega) (fwd x)).mpr ⟨fun i ↦ ?_,
        fun r hr1 hrn ↦ ?_⟩, ?_⟩
      · rw [hfwd_val]
        split_ifs with h
        · have := hx_ge3 _ h
          omega
        · exact le_rfl
      · have hxr :=
          ((isSphericalParkingFunction_iff_card (by omega) x).mp hx_sph).2 r hr1 (by omega)
        have hcard_eq :
            (Finset.univ.filter fun i : Fin ((n - 1) + 1) ↦
                ((n - 1) + 1) - r + 1 ≤ (fwd x i).1).card =
              (Finset.univ.filter fun k : Fin (n + 1) ↦ (n + 1) - r + 1 ≤ (x k).1).card := by
          refine Finset.card_bij (fun i _ ↦ Fin.castSucc (eFin i))
            (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ eFin.injective (Fin.castSucc_injective n h))
            (fun k hk ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfwd_val] at hi ⊢
            split_ifs at hi with h
            · omega
            · omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hk_ge3 : 3 ≤ (x k).1 := by omega
            have hk_SJ : k ∈ S \ J := by
              by_contra hnot
              have := hx_le2 k hnot
              omega
            have hk_lt : k.1 < n := hS_lt_n k (Finset.mem_sdiff.mp hk_SJ).1
            refine ⟨eFin.symm ⟨k.1, hk_lt⟩, ?_, by simp [Fin.castSucc]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfwd_val]
            have hcast : Fin.castSucc (eFin (eFin.symm ⟨k.1, hk_lt⟩)) = k := by
              simp [Fin.castSucc]
            rw [hcast, ite_eq_left hk_SJ]
            omega
        rw [hcard_eq]
        exact hxr
      · ext i
        rw [mem_raisedCoordSet, hfwd_val, Finset.mem_map]
        dsimp only [T', T]
        constructor
        · intro h2
          split_ifs at h2 with h
          · exact ⟨eFin i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩
          · omega
        · rintro ⟨j, hj, rfl⟩
          have hj' := (Finset.mem_filter.mp hj).2
          simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply, ite_eq_left hj']
          have := hx_ge3 _ hj'
          omega
    · rw [Finset.mem_filter, mem_sphericalRaisedFinset] at hx₁ hx₂
      funext k
      by_cases hkSJ : k ∈ S \ J
      · have hk_lt : k.1 < n := hS_lt_n k (Finset.mem_sdiff.mp hkSJ).1
        let i : Fin ((n - 1) + 1) := eFin.symm ⟨k.1, hk_lt⟩
        have hcast : Fin.castSucc (eFin i) = k := Fin.ext (by simp [i])
        have hi_eq := congrArg Fin.val (congrFun heq i)
        rw [hfwd_val, hfwd_val, hcast, ite_eq_left hkSJ, ite_eq_left hkSJ] at hi_eq
        have h1 : 1 ≤ (x₁ k).1 := hx₁.1.1.1 k
        have h2 : 1 ≤ (x₂ k).1 := hx₂.1.1.1 k
        exact Fin.ext (by omega)
      · by_cases hkJ : k ∈ J
        · have hm1 : k ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ (x₁ i).1 = 2 := hx₁.2.symm ▸ hkJ
          have hm2 : k ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ (x₂ i).1 = 2 := hx₂.2.symm ▸ hkJ
          have h1 : (x₁ k).1 = 2 := (Finset.mem_filter.mp hm1).2
          have h2 : (x₂ k).1 = 2 := (Finset.mem_filter.mp hm2).2
          exact Fin.ext (h1.trans h2.symm)
        · have hkS : k ∉ S := fun hkS ↦ hkSJ (Finset.mem_sdiff.mpr ⟨hkS, hkJ⟩)
          have h1_ge : 1 ≤ (x₁ k).1 := hx₁.1.1.1 k
          have h1_lt : ¬ 2 ≤ (x₁ k).1 := by
            have : k ∉ raisedCoordSet x₁ := hx₁.1.2.symm ▸ hkS
            simpa [mem_raisedCoordSet] using this
          have h2_ge : 1 ≤ (x₂ k).1 := hx₂.1.1.1 k
          have h2_lt : ¬ 2 ≤ (x₂ k).1 := by
            have : k ∉ raisedCoordSet x₂ := hx₂.1.2.symm ▸ hkS
            simpa [mem_raisedCoordSet] using this
          exact Fin.ext (by omega)
    · rw [mem_sphericalRaisedFinset] at hy
      rcases hy with ⟨hy_sph, hy_T'⟩
      have hy_ge2 : ∀ k (hk : k ∈ S \ J),
          2 ≤ (y (eFin.symm ⟨k.1, hS_lt_n k (Finset.mem_sdiff.mp hk).1⟩)).1 := by
        intro k hk
        rw [← mem_raisedCoordSet, hy_T', Finset.mem_map]
        exact ⟨⟨k.1, hS_lt_n k (Finset.mem_sdiff.mp hk).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castSucc] using hk⟩, rfl⟩
      have hy_eq1 : ∀ i : Fin ((n - 1) + 1), Fin.castSucc (eFin i) ∉ S \ J → (y i).1 = 1 := by
        intro i hi
        have hge : 1 ≤ (y i).1 := hy_sph.1 i
        have hnot2 : ¬ 2 ≤ (y i).1 := by
          rw [← mem_raisedCoordSet, hy_T', Finset.mem_map]
          rintro ⟨j, hj, hji⟩
          have hj_eq : j = eFin i := by
            have := congrArg eFin hji
            simpa using this
          exact hi (hj_eq ▸ (Finset.mem_filter.mp hj).2)
        omega
      refine ⟨bwd y, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_sphericalRaisedFinset]
        have hbwd_S : raisedCoordSet (bwd y) = S := by
          ext k
          rw [mem_raisedCoordSet, hbwd_val]
          split_ifs with h1 h2
          · have := hy_ge2 k h1
            simp only [Finset.mem_sdiff.mp h1 |>.1, iff_true]
            omega
          · simp [hJS h2]
          · have hkS : k ∉ S := fun hkS ↦ h1 (Finset.mem_sdiff.mpr ⟨hkS, h2⟩)
            simp [hkS]
        have hbwd_J : (Finset.univ.filter fun k : Fin (n + 1) ↦ (bwd y k).1 = 2) = J := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbwd_val]
          split_ifs with h1 h2
          · have := hy_ge2 k h1
            have hkJ : k ∉ J := (Finset.mem_sdiff.mp h1).2
            simp only [hkJ, iff_false]
            omega
          · simp [h2]
          · simp [h2]
        refine ⟨⟨(isSphericalParkingFunction_iff_card (by omega) (bwd y)).mpr ⟨fun k ↦ ?_,
          fun r hr1 hrn ↦ ?_⟩, hbwd_S⟩, hbwd_J⟩
        · rw [hbwd_val]
          split_ifs <;> omega
        · by_cases hr_top : r = n
          · have hsub : (n + 1) - r + 1 = 2 := by omega
            rw [hsub]
            have heq_S : (Finset.univ.filter fun k : Fin (n + 1) ↦ 2 ≤ (bwd y k).1) = S := by
              simpa [raisedCoordSet_def] using hbwd_S
            rw [heq_S, hS_card]
            omega
          · have hr_le : r ≤ n - 1 := by omega
            have hyr := ((isSphericalParkingFunction_iff_card (by omega) y).mp hy_sph).2 r hr1
              (by omega)
            have hcard_eq :
                (Finset.univ.filter fun k : Fin (n + 1) ↦ (n + 1) - r + 1 ≤ (bwd y k).1).card =
                  (Finset.univ.filter fun i : Fin ((n - 1) + 1) ↦
                    ((n - 1) + 1) - r + 1 ≤ (y i).1).card := by
              refine Finset.card_bij
                (fun k hk ↦ eFin.symm ⟨k.1, by
                  have hge3 : 3 ≤ (bwd y k).1 := by
                    have := (Finset.mem_filter.mp hk).2
                    omega
                  have hkS : k ∈ S := by
                    rw [hbwd_val] at hge3
                    split_ifs at hge3 with h1 h2
                    · exact (Finset.mem_sdiff.mp h1).1
                    · omega
                    · omega
                  exact hS_lt_n k hkS⟩)
                (fun k hk ↦ ?_)
                (fun k₁ _ k₂ _ heq ↦ by
                  have := congrArg (fun i ↦ (eFin i).1) heq
                  simp only [Equiv.apply_symm_apply] at this
                  exact Fin.ext this)
                (fun i hi ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                have hk_SJ : k ∈ S \ J := by
                  rw [hbwd_val] at hk
                  split_ifs at hk with h1 h2
                  · exact h1
                  · omega
                  · omega
                rw [hbwd_val, dite_eq_left hk_SJ] at hk
                omega
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hi_SJ : Fin.castSucc (eFin i) ∈ S \ J := by
                  by_contra hnot
                  have := hy_eq1 i hnot
                  omega
                refine ⟨Fin.castSucc (eFin i), ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbwd_val,
                  dite_eq_left hi_SJ]
                have hidx : eFin.symm ⟨(Fin.castSucc (eFin i)).1,
                    hS_lt_n _ (Finset.mem_sdiff.mp hi_SJ).1⟩ = i := by
                  apply eFin.injective
                  simp [Fin.castSucc]
                rw [hidx]
                omega
            rw [hcard_eq]
            exact hyr
      · funext i
        apply Fin.ext
        rw [hfwd_val]
        split_ifs with h
        · rw [hbwd_val, dite_eq_left h]
          have hidx : eFin.symm ⟨(Fin.castSucc (eFin i)).1,
              hS_lt_n _ (Finset.mem_sdiff.mp h).1⟩ = i := by
            apply eFin.injective
            simp [Fin.castSucc]
          rw [hidx]
          omega
        · exact (hy_eq1 i h).symm
  rw [Finset.sum_congr rfl hfiber]
  have hpow_part :
      S.powerset = (Finset.range (t + 1)).biUnion fun j ↦ S.powersetCard j := by
    ext J
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hJS
      exact ⟨J.card, Nat.lt_succ_of_le ((Finset.card_le_card hJS).trans_eq hS_card), hJS, rfl⟩
    · rintro ⟨_, _, hJS, _⟩
      exact hJS
  have hpow_disj : Set.PairwiseDisjoint (Finset.range (t + 1) : Set ℕ)
      (fun j ↦ S.powersetCard j) := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun J h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpow_part, Finset.sum_biUnion hpow_disj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ J ∈ S.powersetCard j, sphericalRaisedCount (n - 1) (s + J.card - 1) =
        ∑ _J ∈ S.powersetCard j, sphericalRaisedCount (n - 1) (s + j - 1) :=
    Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, hS_card, smul_eq_mul]

/-- Exact identification of `sphericalRaisedCount n s` with `takacsForestCount n s`
for all `n ≥ 1` and `s ≤ n`. -/
theorem sphericalRaisedCount_eq_takacsForestCount :
    ∀ n : ℕ, 1 ≤ n → ∀ s ≤ n, sphericalRaisedCount n s = takacsForestCount n s := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ s hs_le
    by_cases hm : m = 0
    · subst hm
      interval_cases s
      · rw [sphericalRaisedCount_zero le_rfl, takacsForestCount_zero]
      · rw [sphericalRaisedCount_self le_rfl, takacsForestCount_self le_rfl]
    · by_cases hs0 : s = 0
      · subst hs0
        rw [sphericalRaisedCount_zero (by omega), takacsForestCount_zero]
      · rw [sphericalRaisedCount_rec (by omega) (by omega) hs_le,
          takacsForestCount_rec (by omega) (by omega) hs_le]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m + 1 - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle : s + j - 1 ≤ m := by omega
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, ih (by omega) (s + j - 1) hle]

/-! ### 3. Corollary 3.9 -/

private lemma card_sphericalParkingFunctions_succ {m : ℕ} (hm1 : 1 ≤ m) :
    (sphericalParkingFunctions (m + 1)).card = m ^ m := by
  classical
  have hpart :
      sphericalParkingFunctions (m + 1) =
        (Finset.univ : Finset (Finset (Fin (m + 1)))).biUnion (sphericalRaisedFinset m) := by
    ext x
    simp only [mem_sphericalParkingFunctions, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_sphericalRaisedFinset]
    exact ⟨fun hx ↦ ⟨raisedCoordSet x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Finset (Fin (m + 1)))) :
        Set (Finset (Fin (m + 1))))
      (sphericalRaisedFinset m) := by
    intro S₁ _ S₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((mem_sphericalRaisedFinset.mp hx₁).2.symm.trans (mem_sphericalRaisedFinset.mp hx₂).2)
  rw [hpart, Finset.card_biUnion hdisj]
  have huniv_part :
      (Finset.univ : Finset (Finset (Fin (m + 1)))) =
        (Finset.range (m + 2)).biUnion fun t ↦
          (Finset.univ : Finset (Fin (m + 1))).powersetCard t := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  have huniv_disj : Set.PairwiseDisjoint (Finset.range (m + 2) : Set ℕ)
      (fun t ↦ (Finset.univ : Finset (Fin (m + 1))).powersetCard t) := by
    intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun S h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [huniv_part, Finset.sum_biUnion huniv_disj]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have htop1 :
      ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + 1),
        (sphericalRaisedFinset m S).card = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSuniv : S = Finset.univ :=
      Finset.eq_univ_of_card S (by rw [(Finset.mem_powersetCard.mp hS).2, Fintype.card_fin])
    rw [hSuniv, card_sphericalRaisedFinset_univ hm1]
  have htop2 :
      ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard m,
        (sphericalRaisedFinset m S).card = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = m - 0 := by
      rw [Nat.sub_zero]
      exact (Finset.mem_powersetCard.mp hS).2
    rw [card_sphericalRaisedFinset_eq hm1 hcard, sphericalRaisedCount_zero hm1]
  rw [htop1, htop2, add_zero, add_zero]
  have hsum :
      ∑ t ∈ Finset.range m,
          ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard t,
            (sphericalRaisedFinset m S).card =
        ∑ s ∈ Finset.Icc 1 m, (m + 1).choose (s + 1) * takacsForestCount m s := by
    refine Finset.sum_bij (fun t _ ↦ m - t)
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        have h1 := Finset.mem_range.mp ht₁
        have h2 := Finset.mem_range.mp ht₂
        omega)
      (fun s hs ↦ ⟨m - s, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
        by have := Finset.mem_Icc.mp hs; omega⟩)
      (fun t ht ↦ ?_)
    have htm : t < m := Finset.mem_range.mp ht
    have hconst :
        ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard t,
            (sphericalRaisedFinset m S).card =
          ∑ _S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard t,
            takacsForestCount m (m - t) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcard : S.card = m - (m - t) := by
        rw [(Finset.mem_powersetCard.mp hS).2]
        omega
      rw [card_sphericalRaisedFinset_eq hm1 hcard,
        sphericalRaisedCount_eq_takacsForestCount m hm1 (m - t) (by omega)]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hsymm : (m + 1).choose t = (m + 1).choose ((m - t) + 1) := by
      have h := Nat.choose_symm (show t ≤ m + 1 by omega)
      have hsub : m + 1 - t = (m - t) + 1 := by omega
      rw [hsub] at h
      exact h.symm
    rw [hsymm]
  rw [hsum]
  exact sum_choose_mul_takacsForestCount hm1

/-- For every `n ≥ 2`, the number of spherical parking functions of length `n` equals
`(n - 1) ^ (n - 1)`. -/
theorem card_sphericalParkingFunctions {n : ℕ} (hn : 2 ≤ n) :
    (sphericalParkingFunctions n).card = (n - 1) ^ (n - 1) := by
  have hnm : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hnm]
  exact card_sphericalParkingFunctions_succ (by omega)

end CombinatoricsSection

section MvPolynomialSection

open MvPolynomial

/-- Over any nontrivial commutative semiring `R`, for every `n ≥ 2`, the number of standard
monomials of the codimension-one skeleton ideal `M_n^{(n-2)}` equals
`(n + 1) ^ (n - 1) + (n - 1) ^ (n - 1)`. -/
theorem natCard_standardMonomialExponents_codimOneSkeletonIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (standardMonomialExponents (codimOneSkeletonIdeal R n)) =
      (n + 1) ^ (n - 1) + (n - 1) ^ (n - 1) := by
  rw [natCard_standardMonomialExponents_codimOneSkeletonIdeal_eq_add hn,
    card_sphericalParkingFunctions hn]

/-- Over any field `K`, for every `n ≥ 2`,
`Module.finrank K (MvPolynomial (Fin n) K ⧸ codimOneSkeletonIdeal K n) =
(n + 1) ^ (n - 1) + (n - 1) ^ (n - 1)`. -/
theorem finrank_quotient_codimOneSkeletonIdeal {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (MvPolynomial (Fin n) K ⧸ codimOneSkeletonIdeal K n) =
      (n + 1) ^ (n - 1) + (n - 1) ^ (n - 1) := by
  rw [finrank_quotient_eq_natCard (isMonomialIdeal_codimOneSkeletonIdeal K n),
    natCard_standardMonomialExponents_codimOneSkeletonIdeal hn]

end MvPolynomialSection

end Papers.arxiv_1806_04289
