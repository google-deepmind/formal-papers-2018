module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_1801_10280.Defs

import Mathlib.Topology.MetricSpace.PiNat

/-!
# Partial Continuous Functions on Baire Space with `Gδ` Domain

This module formalizes the class `F` (`BaireContGDelta`) of partial continuous functions on Baire
space `ℕ → ℕ` with `Gδ` (`Π⁰₂`) domain and proves Weihrauch's characterization equating membership
in `F` with Type-2 continuity (`Computability.IsType2Continuous`), from Section 2 of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`).

## Main declarations

- `Papers.arxiv_1801_10280.IsBaireContGDelta`, `Papers.arxiv_1801_10280.BaireContGDelta`:
  partial continuous functions `(ℕ → ℕ) →. (ℕ → ℕ)` with `Gδ` domain.
- `Papers.arxiv_1801_10280.isBaireContGDelta_iff_isType2Continuous`: equivalence with
  `Computability.IsType2Continuous`.

## Source correspondence

- `short5crev2.tex`, Section 2, L628–635.
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### The class `F` of partial continuous maps on Baire space with `Gδ` domain -/

section BaireContGDelta

/-- Membership in `F` (Section 2, L632–635): a partial map `f : (ℕ → ℕ) →. (ℕ → ℕ)` has `Gδ` (`Π⁰₂`)
domain and is continuous on its domain subspace. -/
def IsBaireContGDelta (f : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  IsGδ {p : ℕ → ℕ | (f p).Dom} ∧
    Continuous fun p : {p : ℕ → ℕ // (f p).Dom} ↦ (f p).get p.2

/-- Definitional equality for `IsBaireContGDelta`. -/
theorem isBaireContGDelta_def (f : (ℕ → ℕ) →. (ℕ → ℕ)) :
    IsBaireContGDelta f = (IsGδ {p : ℕ → ℕ | (f p).Dom} ∧
      Continuous fun p : {p : ℕ → ℕ // (f p).Dom} ↦ (f p).get p.2) := by rfl

/-- Unfolding equivalence for `IsBaireContGDelta`. -/
@[simp] theorem isBaireContGDelta_iff {f : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsBaireContGDelta f ↔ IsGδ {p : ℕ → ℕ | (f p).Dom} ∧
      Continuous fun p : {p : ℕ → ℕ // (f p).Dom} ↦ (f p).get p.2 := Iff.rfl

/-- The type `F` of partial continuous functions on Baire space with `Gδ` domain (L632–635). -/
abbrev BaireContGDelta := {f : (ℕ → ℕ) →. (ℕ → ℕ) // IsBaireContGDelta f}

private noncomputable def gdeltaWordStep (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) (u : List ℕ) (a : ℕ) (prev : List ℕ) : List ℕ := by
  classical
  exact if h : (PiNat.wordCylinder (u ++ [a]) ∩ D).Nonempty ∧
      (∀ j ≤ prev.length, PiNat.wordCylinder (u ++ [a]) ⊆ U j) ∧
      ∃ b : ℕ, ∀ q : D, q.1 ∈ PiNat.wordCylinder (u ++ [a]) → G q prev.length = b
    then prev ++ [h.2.2.choose]
    else prev

private noncomputable def gdeltaWordMachine (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) : List ℕ → List ℕ :=
  List.reverseRec [] (gdeltaWordStep D U G)

private lemma gdeltaWordMachine_nil (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ)) (G : D → ℕ → ℕ) :
    gdeltaWordMachine D U G [] = [] :=
  List.reverseRec_nil _ _

private lemma gdeltaWordMachine_concat (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) (u : List ℕ) (a : ℕ) :
    gdeltaWordMachine D U G (u ++ [a]) =
      gdeltaWordStep D U G u a (gdeltaWordMachine D U G u) :=
  List.reverseRec_concat a u _ _

private lemma isPrefix_gdeltaWordStep (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) (u : List ℕ) (a : ℕ) (prev : List ℕ) :
    prev <+: gdeltaWordStep D U G u a prev := by
  dsimp only [gdeltaWordStep]
  split_ifs
  · exact List.prefix_append prev _
  · exact List.prefix_refl prev

private lemma isPrefixMonotone_gdeltaWordMachine (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) : IsPrefixMonotone (gdeltaWordMachine D U G) := by
  rw [isPrefixMonotone_iff]
  rintro u _ ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc, gdeltaWordMachine_concat]
    exact ih.trans (isPrefix_gdeltaWordStep D U G (u ++ t) a _)

private lemma mem_wordCylinder_gdeltaWordMachine (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) (u : List ℕ) {q : D} (hq : q.1 ∈ PiNat.wordCylinder u) :
    G q ∈ PiNat.wordCylinder (gdeltaWordMachine D U G u) := by
  induction u using List.reverseRecOn with
  | nil => rw [gdeltaWordMachine_nil, PiNat.wordCylinder_nil]; trivial
  | append_singleton u a ih =>
    have hprev := ih ((List.prefix_append u [a]).wordCylinder_subset hq)
    rw [gdeltaWordMachine_concat]
    dsimp only [gdeltaWordStep]
    split_ifs with h
    · refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
      rw [List.length_append, List.length_singleton] at hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        exact PiNat.mem_wordCylinder_iff.mp hprev i hlt
      · simp [h.2.2.choose_spec q hq]
    · exact hprev

private lemma mem_U_of_lt_length_gdeltaWordMachine (D : Set (ℕ → ℕ)) (U : ℕ → Set (ℕ → ℕ))
    (G : D → ℕ → ℕ) (w : List ℕ) {p : ℕ → ℕ} (hp : p ∈ PiNat.wordCylinder w)
    {k : ℕ} (hk : k < (gdeltaWordMachine D U G w).length) : p ∈ U k := by
  induction w using List.reverseRecOn with
  | nil => rw [gdeltaWordMachine_nil] at hk; simp at hk
  | append_singleton u a ih =>
    have hpu : p ∈ PiNat.wordCylinder u := (List.prefix_append u [a]).wordCylinder_subset hp
    rw [gdeltaWordMachine_concat] at hk
    dsimp only [gdeltaWordStep] at hk
    split_ifs at hk with h
    · rw [List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact ih hpu hlt
      · exact h.2.1 _ le_rfl hp
    · exact ih hpu hk

/-- Weihrauch's characterization of `F`: a partial stream map belongs to `F` (`IsBaireContGDelta`)
if and only if it is Type-2 continuous (`IsType2Continuous`). -/
theorem isBaireContGDelta_iff_isType2Continuous {f : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsBaireContGDelta f ↔ IsType2Continuous f := by
  constructor
  · rintro ⟨hgδ, hcont⟩
    set D : Set (ℕ → ℕ) := {p | (f p).Dom}
    set G : D → ℕ → ℕ := fun p ↦ (f p.1).get p.2
    obtain ⟨U, hUopen, hD_eq⟩ := isGδ_iff_eq_iInter_nat.mp hgδ
    have hmono := isPrefixMonotone_gdeltaWordMachine D U G
    refine isType2Continuous_iff.mpr ⟨gdeltaWordMachine D U G, hmono, PFun.ext fun p q ↦ ?_⟩
    have hdom_imp : (evalWordMachine (gdeltaWordMachine D U G) p).Dom → p ∈ D := by
      intro hdom
      rw [hD_eq, Set.mem_iInter]
      intro k
      obtain ⟨n, hn⟩ := (hmono.evalWordMachine_dom_iff.mp hdom) k
      exact mem_U_of_lt_length_gdeltaWordMachine D U G (prefixWord p n)
        (mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp)) hn
    have hmem_D : ∀ pSub : D, G pSub ∈ evalWordMachine (gdeltaWordMachine D U G) pSub.1 := by
      intro pSub
      refine hmono.mem_evalWordMachine_iff.mpr ⟨?_, fun n ↦ ?_⟩
      · suffices ∀ m : ℕ, ∃ n : ℕ, m ≤ (gdeltaWordMachine D U G (prefixWord pSub.1 n)).length from
          fun k ↦ this (k + 1)
        intro m
        induction m with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ m ih =>
          obtain ⟨N, hN⟩ := ih
          set ℓ := (gdeltaWordMachine D U G (prefixWord pSub.1 N)).length
          have hopen_coord : IsOpen ((fun q : D ↦ G q ℓ) ⁻¹' {G pSub ℓ}) :=
            (isOpen_discrete {G pSub ℓ}).preimage ((continuous_apply ℓ).comp hcont)
          obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp hopen_coord
          have hpV : pSub.1 ∈ V := by
            have hpre : pSub ∈ Subtype.val ⁻¹' V := hVpre.symm ▸ Set.mem_singleton (G pSub ℓ)
            exact hpre
          have hinter_open : IsOpen (V ∩ ⋂ j ≤ ℓ, U j) :=
            hVopen.inter ((Set.finite_le_nat ℓ).isOpen_biInter fun j _ ↦ hUopen j)
          have hp_inter : pSub.1 ∈ V ∩ ⋂ j ≤ ℓ, U j := by
            refine ⟨hpV, Set.mem_iInter₂.mpr fun j _ ↦ ?_⟩
            have hpD : pSub.1 ∈ ⋂ k, U k := hD_eq ▸ pSub.2
            exact Set.mem_iInter.mp hpD j
          obtain ⟨_, ⟨x, M, rfl⟩, hpx, hxSub⟩ :=
            (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ ℕ).exists_subset_of_mem_open
              hp_inter hinter_open
          rw [← PiNat.mem_cylinder_iff_eq.mp hpx] at hxSub
          set n := max N M
          have hlen_le : ℓ ≤ (gdeltaWordMachine D U G (prefixWord pSub.1 n)).length :=
            hmono.monotone_length_prefixWord pSub.1 (le_max_left N M)
          rcases lt_or_eq_of_le hlen_le with hlt | heq
          · exact ⟨n, Nat.succ_le_of_lt (lt_of_le_of_lt hN hlt)⟩
          · refine ⟨n + 1, ?_⟩
            have hp_cyl : pSub.1 ∈ PiNat.wordCylinder (prefixWord pSub.1 n ++ [pSub.1 n]) := by
              rw [← prefixWord_succ]
              exact mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp)
            have hcyl_sub : PiNat.wordCylinder (prefixWord pSub.1 n ++ [pSub.1 n]) ⊆
                PiNat.cylinder pSub.1 M := by
              intro z hz
              rw [← prefixWord_succ] at hz
              have hzM : z ∈ PiNat.wordCylinder (prefixWord pSub.1 M) :=
                (prefixWord_isPrefix_iff.mpr
                  ((le_max_right N M).trans (Nat.le_succ n))).wordCylinder_subset hz
              have hpreM : prefixWord pSub.1 M <+: prefixWord z M := by
                simpa using mem_wordCylinder_iff_isPrefix_prefixWord.mp hzM
              exact prefixWord_eq_iff_cylinder.mp (hpreM.eq_of_length_le (by simp))
            have hcond : (PiNat.wordCylinder (prefixWord pSub.1 n ++ [pSub.1 n]) ∩ D).Nonempty ∧
                (∀ j ≤ (gdeltaWordMachine D U G (prefixWord pSub.1 n)).length,
                  PiNat.wordCylinder (prefixWord pSub.1 n ++ [pSub.1 n]) ⊆ U j) ∧
                ∃ b : ℕ, ∀ q' : D,
                  q'.1 ∈ PiNat.wordCylinder (prefixWord pSub.1 n ++ [pSub.1 n]) →
                  G q' (gdeltaWordMachine D U G (prefixWord pSub.1 n)).length = b := by
              refine ⟨⟨pSub.1, hp_cyl, pSub.2⟩, fun j hj z hz ↦ ?_, G pSub ℓ, fun q' hq' ↦ ?_⟩
              · rw [← heq] at hj
                exact Set.mem_iInter₂.mp (hxSub (hcyl_sub hz)).2 j hj
              · rw [← heq]
                have hqV : q' ∈ Subtype.val ⁻¹' V := (hxSub (hcyl_sub hq')).1
                rw [hVpre] at hqV
                exact Set.mem_singleton_iff.mp hqV
            rw [prefixWord_succ, gdeltaWordMachine_concat]
            dsimp only [gdeltaWordStep]
            rw [dite_eq_left hcond, List.length_append, List.length_singleton, ← heq]
            exact Nat.succ_le_succ hN
      · exact mem_wordCylinder_gdeltaWordMachine D U G (prefixWord pSub.1 n)
          (mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp))
    constructor
    · intro hq
      have hpD : p ∈ D := Part.dom_iff_mem.mpr ⟨q, hq⟩
      have hG : G ⟨p, hpD⟩ = q := Part.mem_unique (Part.get_mem hpD) hq
      exact hG ▸ hmem_D ⟨p, hpD⟩
    · intro hq
      have hpD : p ∈ D := hdom_imp (Part.dom_iff_mem.mpr ⟨q, hq⟩)
      have hG := hmem_D ⟨p, hpD⟩
      have heq : q = G ⟨p, hpD⟩ := Part.mem_unique hq hG
      exact heq ▸ Part.get_mem hpD
  · intro hf
    refine ⟨?_, hf.continuous_dom⟩
    obtain ⟨φ, hφ, rfl⟩ := isType2Continuous_iff.mp hf
    rw [isGδ_iff_eq_iInter_nat]
    refine ⟨fun k ↦ ⋃ n : ℕ, {p : ℕ → ℕ | k < (φ (prefixWord p n)).length}, fun k ↦ ?_, ?_⟩
    · refine isOpen_iUnion fun n ↦ isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
      refine Filter.mem_of_superset ((PiNat.isOpen_cylinder _ p n).mem_nhds
        (PiNat.self_mem_cylinder p n)) fun q hq ↦ ?_
      have hpfx : prefixWord q n = prefixWord p n := (prefixWord_eq_iff_cylinder.mpr hq).symm
      simpa [hpfx] using hp
    · ext p
      simp [hφ.evalWordMachine_dom_iff]

end BaireContGDelta

end Papers.arxiv_1801_10280
