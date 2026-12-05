module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1802_06027.IdentifiabilityVerifiability

import Mathlib.Algebra.Order.Star.Real

/-!
# Concrete Verifiability Examples and Box-Constraint Witness

This module formalizes concrete finite-network witnesses accompanying Section III-B and Section IV
of `arXiv:1802.06027v3`:

1. **Example 1 (Section IV-B) and joint non-vacuity witness**:
   Because `figure/prop3b.pdf` (Fig. 4) is omitted from the staged `.tex` source, this module
   constructs an explicit 7-bus (`none` plus `Fin 6`) distribution network with 7 lines
   (`0: none-0`, `1: 0-1`, `2: 1-2`, `3: 1-3`, `4: 0-3`, `5: 0-4`, `6: 0-5`), injective positive
   line resistances `r ℓ = ℓ + 1`, and two radial configurations `exB1 = ![1, 1, 1, 1, 0, 1, 1]` and
   `exB2 = ![1, 1, 1, 0, 1, 1, 1]` matching every assertion of Example 1:
   - fixing the five non-switching lines `0, 1, 2, 5, 6` leaves exactly two radial configurations
     `exB1` and `exB2`;
   - both `exB1` and `exB2` share the exact same four candidate leaf nodes `C_all = {2, 3, 4, 5}`
     (`C_all.card = 4`), and probing all four leaves recovers `exB1` uniquely under both Theorem 1
     (`probing_identifiable_of_rootedLeaves_subset`) and Corollary 2
     (`verifiable_of_rootedLeaves_subset`), respecting a nontrivial off-diagonal prior `Γ` with
     `Γ (some 2) (some 5) = 0`;
   - bus `m = some 1` is a non-leaf internal node in both `exB1` and `exB2` with
     `D_m(b₁) ≠ D_m(b₂)` and `N_m^2(b₁) ≠ N_m^2(b₂)`, and probing only `C_m = {1}` makes `exB1`
     the unique global minimizer of Eq. (30) over all feasible `b : Fin 7 → ℝ` (with strictly
     positive objective at `exB2`);
   - bus `n = some 4` satisfies `D_n(b₁) = D_n(b₂)` (and identical ancestor and level sets), so
     probing only `C_n = {4}` renders `exB1` and `exB2` indistinguishable exact minimizers of
     Eq. (30).
2. **Section IV-C box-constraint dimension witness**:
   `erratum_tv_rel_box_dim_counterexample` exhibits a 3-bus meshed infrastructure
   (`N = Fin 2`, `L = Fin 3`) where `N < L_e`, `[0, 1]^N ∩ {b | 1ᵀ b = N} = {1}` collapses to a
   singleton, whereas `[0, 1]^{L_e} ∩ {b | 1ᵀ b = N}` contains the non-binary interior point
   `![1, 1/2, 1/2]` with `Θ(b) ≻ 0`.

## Main declarations

- `Papers.arxiv_1802_06027.exFrom`, `Papers.arxiv_1802_06027.exTo`,
  `Papers.arxiv_1802_06027.exR`, `Papers.arxiv_1802_06027.exB1`,
  `Papers.arxiv_1802_06027.exB2`, `Papers.arxiv_1802_06027.isTree_exG1`,
  `Papers.arxiv_1802_06027.isTree_exG2`,
  `Papers.arxiv_1802_06027.example1_verifiability_witness`.
- `Papers.arxiv_1802_06027.triFrom`, `Papers.arxiv_1802_06027.triTo`,
  `Papers.arxiv_1802_06027.erratum_tv_rel_box_dim_counterexample`.

## Source correspondence

- `Final_main.tex` (`arXiv:1802.06027v3`):
  - Section IV-B (Example 1): `example1_verifiability_witness`.
  - Section IV-C (Eq. (32), Eq. (33)): `erratum_tv_rel_box_dim_counterexample`.

## Formalization notes

In `arXiv:1802.06027v3` (`Final_main.tex`, Section IV-C, Eq. (32) and Eq. (33)), the box
constraint on line-status weights `b` is printed as `b ∈ [0, 1]^N` rather than
`b ∈ [0, 1]^{L_e}` (matching Eq. (30b) and the gradient `[g(b)]_ℓ` over `ℓ ∈ L_e`),
witnessed by `erratum_tv_rel_box_dim_counterexample`. For Example 1 (Section IV-B), because
`figure/prop3b.pdf` (Fig. 4) is absent from the staged `.tex` source,
`example1_verifiability_witness` provides an explicit 7-bus realization matching all properties
asserted in the text of Example 1.
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open Matrix SimpleGraph ElectricalNetwork

section Example1

/-- Source endpoint map for the 7-bus, 7-line Example 1 realization. -/
def exFrom : Fin 7 → Option (Fin 6) :=
  ![none, some 0, some 1, some 1, some 0, some 0, some 0]

/-- Target endpoint map for the 7-bus, 7-line Example 1 realization. -/
def exTo : Fin 7 → Option (Fin 6) :=
  ![some 0, some 1, some 2, some 3, some 3, some 4, some 5]

/-- Strictly positive, pairwise distinct line resistances `r ℓ = ℓ + 1` on `Fin 7`. -/
def exR : Fin 7 → ℝ := fun ℓ ↦ (ℓ : ℝ) + 1

/-- First radial line-status configuration `b₁ = [1, 1, 1, 1, 0, 1, 1]` (bus `3` fed from
non-leaf bus `m = 1`). -/
def exB1 : Fin 7 → ℝ := ![1, 1, 1, 1, 0, 1, 1]

/-- Second radial line-status configuration `b₂ = [1, 1, 1, 0, 1, 1, 1]` (bus `3` fed directly
from bus `0`). -/
def exB2 : Fin 7 → ℝ := ![1, 1, 1, 0, 1, 1, 1]

private lemma exFrom_ne_exTo : ∀ ℓ : Fin 7, exFrom ℓ ≠ exTo ℓ := by
  intro ℓ; fin_cases ℓ <;> decide

private lemma exEdge_inj : Function.Injective (fun ℓ ↦ s(exFrom ℓ, exTo ℓ)) := by
  intro ℓ₁ ℓ₂ h
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [exFrom, exTo] at h <;> rfl

private lemma exR_pos : ∀ ℓ : Fin 7, 0 < exR ℓ := fun ℓ ↦ by
  dsimp [exR]; positivity

private lemma exR_inj : Function.Injective exR := fun ℓ₁ ℓ₂ h ↦ by
  dsimp [exR] at h
  have hcast : (ℓ₁ : ℝ) = (ℓ₂ : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hcast)

private lemma exB1_bin : ∀ ℓ : Fin 7, exB1 ℓ = 0 ∨ exB1 ℓ = 1 := by
  intro ℓ; fin_cases ℓ <;> simp [exB1]

private lemma exB2_bin : ∀ ℓ : Fin 7, exB2 ℓ = 0 ∨ exB2 ℓ = 1 := by
  intro ℓ; fin_cases ℓ <;> simp [exB2]

private lemma exG1_adj (u v : Option (Fin 6)) (ℓ : Fin 7) (h : exB1 ℓ = 1)
    (hu : exFrom ℓ = u) (hv : exTo ℓ = v) :
    (energizedSubgraph exFrom exTo exB1).Adj u v :=
  ⟨by subst hu hv; exact exFrom_ne_exTo ℓ, ℓ, h, by subst hu hv; rfl⟩

private lemma exG2_adj (u v : Option (Fin 6)) (ℓ : Fin 7) (h : exB2 ℓ = 1)
    (hu : exFrom ℓ = u) (hv : exTo ℓ = v) :
    (energizedSubgraph exFrom exTo exB2).Adj u v :=
  ⟨by subst hu hv; exact exFrom_ne_exTo ℓ, ℓ, h, by subst hu hv; rfl⟩

/-- The first configuration `exB1` forms a radial spanning tree on `Option (Fin 6)`. -/
theorem isTree_exG1 : (energizedSubgraph exFrom exTo exB1).IsTree := by
  let G := energizedSubgraph exFrom exTo exB1
  have h0 : G.Adj none (some 0) := exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl
  have h1 : G.Adj (some 0) (some 1) := exG1_adj (some 0) (some 1) 1 (by simp [exB1]) rfl rfl
  have h2 : G.Adj (some 1) (some 2) := exG1_adj (some 1) (some 2) 2 (by simp [exB1]) rfl rfl
  have h3 : G.Adj (some 1) (some 3) := exG1_adj (some 1) (some 3) 3 (by simp [exB1]) rfl rfl
  have h5 : G.Adj (some 0) (some 4) := exG1_adj (some 0) (some 4) 5 (by simp [exB1]) rfl rfl
  have h6 : G.Adj (some 0) (some 5) := exG1_adj (some 0) (some 5) 6 (by simp [exB1]) rfl rfl
  have hreach : ∀ u : Option (Fin 6), G.Reachable none u := fun u ↦ by
    rcases u with _ | i
    · exact Reachable.refl none
    · fin_cases i
      · exact h0.reachable
      · exact h0.reachable.trans h1.reachable
      · exact (h0.reachable.trans h1.reachable).trans h2.reachable
      · exact (h0.reachable.trans h1.reachable).trans h3.reachable
      · exact h0.reachable.trans h5.reachable
      · exact h0.reachable.trans h6.reachable
  have hconn : G.Connected := ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hcard : Nat.card G.edgeSet = 6 := by
    have hr := energizedSubgraph_natCard_edgeSet exFrom_ne_exTo exEdge_inj exB1_bin
    have hs : ∑ ℓ : Fin 7, exB1 ℓ = 6 := by
      simp [Fin.sum_univ_seven, exB1]; norm_num
    rw [hs] at hr
    exact_mod_cast (show (Nat.card G.edgeSet : ℝ) = (6 : ℕ) by simpa using hr)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  exact ⟨hconn, by rw [hcard, Nat.card_eq_fintype_card]; simp⟩

/-- The second configuration `exB2` forms a radial spanning tree on `Option (Fin 6)`. -/
theorem isTree_exG2 : (energizedSubgraph exFrom exTo exB2).IsTree := by
  let G := energizedSubgraph exFrom exTo exB2
  have h0 : G.Adj none (some 0) := exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl
  have h1 : G.Adj (some 0) (some 1) := exG2_adj (some 0) (some 1) 1 (by simp [exB2]) rfl rfl
  have h2 : G.Adj (some 1) (some 2) := exG2_adj (some 1) (some 2) 2 (by simp [exB2]) rfl rfl
  have h4 : G.Adj (some 0) (some 3) := exG2_adj (some 0) (some 3) 4 (by simp [exB2]) rfl rfl
  have h5 : G.Adj (some 0) (some 4) := exG2_adj (some 0) (some 4) 5 (by simp [exB2]) rfl rfl
  have h6 : G.Adj (some 0) (some 5) := exG2_adj (some 0) (some 5) 6 (by simp [exB2]) rfl rfl
  have hreach : ∀ u : Option (Fin 6), G.Reachable none u := fun u ↦ by
    rcases u with _ | i
    · exact Reachable.refl none
    · fin_cases i
      · exact h0.reachable
      · exact h0.reachable.trans h1.reachable
      · exact (h0.reachable.trans h1.reachable).trans h2.reachable
      · exact h0.reachable.trans h4.reachable
      · exact h0.reachable.trans h5.reachable
      · exact h0.reachable.trans h6.reachable
  have hconn : G.Connected := ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hcard : Nat.card G.edgeSet = 6 := by
    have hr := energizedSubgraph_natCard_edgeSet exFrom_ne_exTo exEdge_inj exB2_bin
    have hs : ∑ ℓ : Fin 7, exB2 ℓ = 6 := by
      simp [Fin.sum_univ_seven, exB2]; norm_num
    rw [hs] at hr
    exact_mod_cast (show (Nat.card G.edgeSet : ℝ) = (6 : ℕ) by simpa using hr)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  exact ⟨hconn, by rw [hcard, Nat.card_eq_fintype_card]; simp⟩

private lemma exG1_uniquePath_0 :
    isTree_exG1.uniquePath none (some 0) =
      Walk.cons (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl) Walk.nil := by
  symm; refine isTree_exG1.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG1_uniquePath_1 :
    isTree_exG1.uniquePath none (some 1) =
      Walk.cons (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl)
        (Walk.cons (exG1_adj (some 0) (some 1) 1 (by simp [exB1]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG1.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG1_uniquePath_2 :
    isTree_exG1.uniquePath none (some 2) =
      Walk.cons (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl)
        (Walk.cons (exG1_adj (some 0) (some 1) 1 (by simp [exB1]) rfl rfl)
          (Walk.cons (exG1_adj (some 1) (some 2) 2 (by simp [exB1]) rfl rfl) Walk.nil)) := by
  symm; refine isTree_exG1.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG1_uniquePath_3 :
    isTree_exG1.uniquePath none (some 3) =
      Walk.cons (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl)
        (Walk.cons (exG1_adj (some 0) (some 1) 1 (by simp [exB1]) rfl rfl)
          (Walk.cons (exG1_adj (some 1) (some 3) 3 (by simp [exB1]) rfl rfl) Walk.nil)) := by
  symm; refine isTree_exG1.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG1_uniquePath_4 :
    isTree_exG1.uniquePath none (some 4) =
      Walk.cons (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl)
        (Walk.cons (exG1_adj (some 0) (some 4) 5 (by simp [exB1]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG1.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG1_uniquePath_5 :
    isTree_exG1.uniquePath none (some 5) =
      Walk.cons (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl)
        (Walk.cons (exG1_adj (some 0) (some 5) 6 (by simp [exB1]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG1.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG2_uniquePath_0 :
    isTree_exG2.uniquePath none (some 0) =
      Walk.cons (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl) Walk.nil := by
  symm; refine isTree_exG2.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG2_uniquePath_1 :
    isTree_exG2.uniquePath none (some 1) =
      Walk.cons (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl)
        (Walk.cons (exG2_adj (some 0) (some 1) 1 (by simp [exB2]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG2.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG2_uniquePath_2 :
    isTree_exG2.uniquePath none (some 2) =
      Walk.cons (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl)
        (Walk.cons (exG2_adj (some 0) (some 1) 1 (by simp [exB2]) rfl rfl)
          (Walk.cons (exG2_adj (some 1) (some 2) 2 (by simp [exB2]) rfl rfl) Walk.nil)) := by
  symm; refine isTree_exG2.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG2_uniquePath_3 :
    isTree_exG2.uniquePath none (some 3) =
      Walk.cons (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl)
        (Walk.cons (exG2_adj (some 0) (some 3) 4 (by simp [exB2]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG2.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG2_uniquePath_4 :
    isTree_exG2.uniquePath none (some 4) =
      Walk.cons (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl)
        (Walk.cons (exG2_adj (some 0) (some 4) 5 (by simp [exB2]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG2.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG2_uniquePath_5 :
    isTree_exG2.uniquePath none (some 5) =
      Walk.cons (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl)
        (Walk.cons (exG2_adj (some 0) (some 5) 6 (by simp [exB2]) rfl rfl) Walk.nil) := by
  symm; refine isTree_exG2.uniquePath_eq_of_isPath ?_; simp [Walk.support]

private lemma exG1_vertexLength_1 :
    (energizedSubgraph exFrom exTo exB1).vertexLength none (some 1) = 2 := by
  rw [vertexLength_def, ← isTree_exG1.uniquePath_length_eq_dist, exG1_uniquePath_1]; rfl

private lemma exG2_vertexLength_1 :
    (energizedSubgraph exFrom exTo exB2).vertexLength none (some 1) = 2 := by
  rw [vertexLength_def, ← isTree_exG2.uniquePath_length_eq_dist, exG2_uniquePath_1]; rfl

private lemma exG1_vertexLength_4 :
    (energizedSubgraph exFrom exTo exB1).vertexLength none (some 4) = 2 := by
  rw [vertexLength_def, ← isTree_exG1.uniquePath_length_eq_dist, exG1_uniquePath_4]; rfl

private lemma exG2_vertexLength_4 :
    (energizedSubgraph exFrom exTo exB2).vertexLength none (some 4) = 2 := by
  rw [vertexLength_def, ← isTree_exG2.uniquePath_length_eq_dist, exG2_uniquePath_4]; rfl

private lemma exG1_isAncestor_some0 (v : Option (Fin 6)) :
    isTree_exG1.IsAncestor none (some 0) v ↔ v ≠ none := by
  rcases v with _ | i
  · simp [IsTree.isAncestor_def]
  · fin_cases i <;>
      simp [IsTree.isAncestor_def, exG1_uniquePath_1, exG1_uniquePath_2,
        exG1_uniquePath_3, exG1_uniquePath_4, exG1_uniquePath_5, Walk.support]

private lemma exG2_isAncestor_some0 (v : Option (Fin 6)) :
    isTree_exG2.IsAncestor none (some 0) v ↔ v ≠ none := by
  rcases v with _ | i
  · simp [IsTree.isAncestor_def]
  · fin_cases i <;>
      simp [IsTree.isAncestor_def, exG2_uniquePath_1, exG2_uniquePath_2,
        exG2_uniquePath_3, exG2_uniquePath_4, exG2_uniquePath_5, Walk.support]

private lemma exG1_isAncestor_some4 (v : Option (Fin 6)) :
    isTree_exG1.IsAncestor none (some 4) v ↔ v = some 4 := by
  rcases v with _ | i
  · simp [IsTree.isAncestor_def]
  · fin_cases i <;>
      simp [IsTree.isAncestor_def, exG1_uniquePath_0, exG1_uniquePath_1,
        exG1_uniquePath_2, exG1_uniquePath_3, exG1_uniquePath_5, Walk.support]

private lemma exG2_isAncestor_some4 (v : Option (Fin 6)) :
    isTree_exG2.IsAncestor none (some 4) v ↔ v = some 4 := by
  rcases v with _ | i
  · simp [IsTree.isAncestor_def]
  · fin_cases i <;>
      simp [IsTree.isAncestor_def, exG2_uniquePath_0, exG2_uniquePath_1,
        exG2_uniquePath_2, exG2_uniquePath_3, exG2_uniquePath_5, Walk.support]

private lemma exG1_not_isRootedLeaf_1 : ¬ IsRootedLeaf isTree_exG1 none (some 1) := by
  intro hleaf
  have hterm :=
    (isRootedLeaf_iff_isTerminalVertex_of_ne isTree_exG1 (Option.some_ne_none 1)).mp hleaf
  obtain ⟨w, _, huniq⟩ := hterm
  have h1 : w = some 0 :=
    (huniq (some 0) (exG1_adj (some 0) (some 1) 1 (by simp [exB1]) rfl rfl).symm).symm
  have h2 : w = some 2 :=
    (huniq (some 2) (exG1_adj (some 1) (some 2) 2 (by simp [exB1]) rfl rfl)).symm
  exact absurd (Option.some.inj (h1.symm.trans h2)) (by decide)

private lemma exG2_not_isRootedLeaf_1 : ¬ IsRootedLeaf isTree_exG2 none (some 1) := by
  intro hleaf
  have hterm :=
    (isRootedLeaf_iff_isTerminalVertex_of_ne isTree_exG2 (Option.some_ne_none 1)).mp hleaf
  obtain ⟨w, _, huniq⟩ := hterm
  have h1 : w = some 0 :=
    (huniq (some 0) (exG2_adj (some 0) (some 1) 1 (by simp [exB2]) rfl rfl).symm).symm
  have h2 : w = some 2 :=
    (huniq (some 2) (exG2_adj (some 1) (some 2) 2 (by simp [exB2]) rfl rfl)).symm
  exact absurd (Option.some.inj (h1.symm.trans h2)) (by decide)

private lemma exG1_rootedLeaves_eq :
    rootedLeaves isTree_exG1 none =
      Option.some '' (({2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  ext u
  rw [mem_rootedLeaves_iff]
  constructor
  · intro hu
    rcases u with _ | i
    · exact absurd hu (not_isRootedLeaf_root_of_nontrivial isTree_exG1 none)
    · fin_cases i
      · exfalso
        have hterm :=
          (isRootedLeaf_iff_isTerminalVertex_of_ne isTree_exG1 (Option.some_ne_none 0)).mp hu
        obtain ⟨w, _, huniq⟩ := hterm
        have h1 : w = none :=
          (huniq none (exG1_adj none (some 0) 0 (by simp [exB1]) rfl rfl).symm).symm
        have h2 : w = some 1 :=
          (huniq (some 1) (exG1_adj (some 0) (some 1) 1 (by simp [exB1]) rfl rfl)).symm
        rw [h1] at h2; contradiction
      · exact absurd hu exG1_not_isRootedLeaf_1
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
      · exact ⟨5, by simp, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rw [isRootedLeaf_iff_isTerminalVertex_of_ne isTree_exG1 (Option.some_ne_none i),
      isTerminalVertex_def]
    fin_cases i
    · simp at hi
    · simp at hi
    · refine ⟨some 1, (exG1_adj (some 1) (some 2) 2 (by simp [exB1]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB1]
    · refine ⟨some 1, (exG1_adj (some 1) (some 3) 3 (by simp [exB1]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB1]
    · refine ⟨some 0, (exG1_adj (some 0) (some 4) 5 (by simp [exB1]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB1]
    · refine ⟨some 0, (exG1_adj (some 0) (some 5) 6 (by simp [exB1]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB1]

private lemma exG2_rootedLeaves_eq :
    rootedLeaves isTree_exG2 none =
      Option.some '' (({2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  ext u
  rw [mem_rootedLeaves_iff]
  constructor
  · intro hu
    rcases u with _ | i
    · exact absurd hu (not_isRootedLeaf_root_of_nontrivial isTree_exG2 none)
    · fin_cases i
      · exfalso
        have hterm :=
          (isRootedLeaf_iff_isTerminalVertex_of_ne isTree_exG2 (Option.some_ne_none 0)).mp hu
        obtain ⟨w, _, huniq⟩ := hterm
        have h1 : w = none :=
          (huniq none (exG2_adj none (some 0) 0 (by simp [exB2]) rfl rfl).symm).symm
        have h2 : w = some 1 :=
          (huniq (some 1) (exG2_adj (some 0) (some 1) 1 (by simp [exB2]) rfl rfl)).symm
        rw [h1] at h2; contradiction
      · exact absurd hu exG2_not_isRootedLeaf_1
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
      · exact ⟨5, by simp, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rw [isRootedLeaf_iff_isTerminalVertex_of_ne isTree_exG2 (Option.some_ne_none i),
      isTerminalVertex_def]
    fin_cases i
    · simp at hi
    · simp at hi
    · refine ⟨some 1, (exG2_adj (some 1) (some 2) 2 (by simp [exB2]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB2]
    · refine ⟨some 0, (exG2_adj (some 0) (some 3) 4 (by simp [exB2]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB2]
    · refine ⟨some 0, (exG2_adj (some 0) (some 4) 5 (by simp [exB2]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB2]
    · refine ⟨some 0, (exG2_adj (some 0) (some 5) 6 (by simp [exB2]) rfl rfl).symm, fun v hv ↦ ?_⟩
      obtain ⟨_, ℓ, hℓ, hs⟩ := hv
      fin_cases ℓ <;> simp_all [exFrom, exTo, exB2]

/-- Concrete 7-bus, 7-line realization of Example 1 (Section IV-B) with injective resistances
`exR` and radial configurations `exB1 ≠ exB2`:
1. Fixing the non-switching lines `0, 1, 2, 5, 6` leaves exactly two feasible radial
   configurations (`exB1` and `exB2`).
2. Both `exB1` and `exB2` share the exact four candidate leaf nodes `C_all = {2, 3, 4, 5}`
   (`C_all.card = 4`); full leaf probing at `C_all` uniquely recovers `exB1` and its reduced
   Laplacian under Theorem 1 (with nontrivial prior `Γ` forbidding edge `(2, 5)`) and Corollary 2.
3. Bus `m = some 1` is a non-leaf internal node in both `exB1` and `exB2` satisfying
   `D_m(b₁) ≠ D_m(b₂)` and `N_m^2(b₁) ≠ N_m^2(b₂)`; probing only `C_m = {1}` makes `exB1` the
   unique global minimizer of Eq. (30) over all feasible `b : Fin 7 → ℝ` (while `exB2` has strictly
   positive objective).
4. Bus `n = some 4` satisfies `D_n(b₁) = D_n(b₂)` (and identical ancestor and level sets), so
   probing only `C_n = {4}` renders `exB1` and `exB2` indistinguishable exact global minimizers of
   Eq. (30). -/
theorem example1_verifiability_witness :
    let A := reducedIncidenceOption exFrom exTo
    let G₁ := energizedSubgraph exFrom exTo exB1
    let w := infraResistance exFrom exTo exR
    let Γ : Matrix (Option (Fin 6)) (Option (Fin 6)) ℝ :=
      Matrix.of fun u v ↦ if s(u, v) = s(some 2, some 5) then 0 else 1
    let C_all : Finset (Fin 6) := {2, 3, 4, 5}
    let C_m : Finset (Fin 6) := {1}
    let C_n : Finset (Fin 6) := {4}
    let Δ_all := asyncProbingMatrix (C := C_all) (fun _ ↦ 1)
    let Δ_m := asyncProbingMatrix (C := C_m) (fun _ ↦ 1)
    let Δ_n := asyncProbingMatrix (C := C_n) (fun _ ↦ 1)
    exB1 ≠ exB2 ∧
    (∀ u v, Γ u v = 0 ∨ Γ u v = 1) ∧
    (∀ u v, Γ u v = 0 → ¬ G₁.Adj u v) ∧
    Δ_all.rank = Fintype.card C_all ∧
    C_all.card = 4 ∧
    (rootedLeaves isTree_exG1 none = Option.some '' (C_all : Set (Fin 6))) ∧
    (rootedLeaves isTree_exG2 none = Option.some '' (C_all : Set (Fin 6))) ∧
    (¬ IsRootedLeaf isTree_exG1 none (some 1) ∧ ¬ IsRootedLeaf isTree_exG2 none (some 1)) ∧
    IsFeasibleLineStatus exFrom exTo exR exB1 ∧
    IsFeasibleLineStatus exFrom exTo exR exB2 ∧
    (∀ b : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b →
      b 0 = 1 → b 1 = 1 → b 2 = 1 → b 5 = 1 → b 6 = 1 → b = exB1 ∨ b = exB2) ∧
    (∀ Θ ∈ admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet,
      (∀ Θ' ∈ admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet,
        (1 / 2 : ℝ) * weightedFrobSq 1
          (Θ * ((reducedWeightedLaplacianOption G₁ w)⁻¹ *
              probingIncidence C_all * Δ_all) - probingIncidence C_all * Δ_all) ≤
        (1 / 2 : ℝ) * weightedFrobSq 1
          (Θ' * ((reducedWeightedLaplacianOption G₁ w)⁻¹ *
              probingIncidence C_all * Δ_all) - probingIncidence C_all * Δ_all)) →
      Θ = reducedWeightedLaplacianOption G₁ w ∧ reconstructedGraph Θ = G₁) ∧
    (∀ b : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b →
      ((∀ b' : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b' →
        weightedFrobSq 1 (paramLaplacian A exR b *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m) ≤
        weightedFrobSq 1 (paramLaplacian A exR b' *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m)) ↔ b = exB1)) ∧
    (isTree_exG1.sector none (some 1) ≠ isTree_exG2.sector none (some 1)) ∧
    (levelSet isTree_exG1 none (some 1) 2 ≠ levelSet isTree_exG2 none (some 1) 2) ∧
    (0 < weightedFrobSq 1 (paramLaplacian A exR exB2 *
      ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
      probingIncidence C_m * Δ_m)) ∧
    (isTree_exG1.sector none (some 4) = isTree_exG2.sector none (some 4)) ∧
    (IsFeasibleLineStatus exFrom exTo exR exB2 ∧
      ∀ b' : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b' →
        weightedFrobSq 1 (paramLaplacian A exR exB2 *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_n * Δ_n) -
          probingIncidence C_n * Δ_n) ≤
        weightedFrobSq 1 (paramLaplacian A exR b' *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_n * Δ_n) -
          probingIncidence C_n * Δ_n)) := by
  intro A G₁ w Γ C_all C_m C_n Δ_all Δ_m Δ_n
  have hne : exB1 ≠ exB2 := fun h ↦ by
    have h3 := congrFun h 3
    simp [exB1, exB2] at h3
  have hΓ : ∀ u v : Option (Fin 6), Γ u v = 0 ∨ Γ u v = 1 := fun u v ↦ by
    dsimp [Γ]; split_ifs <;> simp
  have hcompat : ∀ u v : Option (Fin 6), Γ u v = 0 → ¬ G₁.Adj u v := by
    intro u v h0 hadj
    dsimp [Γ] at h0
    split_ifs at h0 with hs
    · obtain ⟨_, ℓ, h1, hs'⟩ := hadj
      have hs'' := hs'.symm.trans hs
      fin_cases ℓ
      · simp [exFrom, exTo] at hs''
      · simp [exFrom, exTo] at hs''
      · simp [exFrom, exTo] at hs''
      · simp [exFrom, exTo] at hs''
      · simp [exB1] at h1
      · simp [exFrom, exTo] at hs''
      · simp [exFrom, exTo] at hs''
    · norm_num at h0
  have hrank_all : Δ_all.rank = Fintype.card C_all :=
    asyncProbingMatrix_rank_eq (fun _ ↦ one_ne_zero)
  have hrank_m : Δ_m.rank = Fintype.card C_m :=
    asyncProbingMatrix_rank_eq (fun _ ↦ one_ne_zero)
  have hrank_n : Δ_n.rank = Fintype.card C_n :=
    asyncProbingMatrix_rank_eq (fun _ ↦ one_ne_zero)
  have hcard_all : C_all.card = 4 := by decide
  have hw1 : ∀ e ∈ G₁.edgeSet, 0 < w e := fun e _ ↦ infraResistance_pos exR exR_pos e
  have hfeas1 : IsFeasibleLineStatus exFrom exTo exR exB1 :=
    (isFeasibleLineStatus_iff_isTree exFrom_ne_exTo exEdge_inj exR_pos exB1).mpr
      ⟨exB1_bin, isTree_exG1⟩
  have hfeas2 : IsFeasibleLineStatus exFrom exTo exR exB2 :=
    (isFeasibleLineStatus_iff_isTree exFrom_ne_exTo exEdge_inj exR_pos exB2).mpr
      ⟨exB2_bin, isTree_exG2⟩
  have htwo_configs : ∀ b : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b →
      b 0 = 1 → b 1 = 1 → b 2 = 1 → b 5 = 1 → b 6 = 1 → b = exB1 ∨ b = exB2 := by
    intro b hb_feas hb0 hb1 hb2 hb5 hb6
    have hsum : ∑ ℓ : Fin 7, b ℓ = 6 := by simpa using hb_feas.2.1
    rw [Fin.sum_univ_seven, hb0, hb1, hb2, hb5, hb6] at hsum
    rcases hb_feas.1 3 with hb3 | hb3
    · right
      have hb4 : b 4 = 1 := by linarith
      ext ℓ; fin_cases ℓ <;> simp [exB2, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
    · left
      have hb4 : b 4 = 0 := by linarith
      ext ℓ; fin_cases ℓ <;> simp [exB1, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  have hid : ∀ Θ ∈ admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet,
      (∀ Θ' ∈ admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet,
        (1 / 2 : ℝ) * weightedFrobSq 1
          (Θ * ((reducedWeightedLaplacianOption G₁ w)⁻¹ *
              probingIncidence C_all * Δ_all) - probingIncidence C_all * Δ_all) ≤
        (1 / 2 : ℝ) * weightedFrobSq 1
          (Θ' * ((reducedWeightedLaplacianOption G₁ w)⁻¹ *
              probingIncidence C_all * Δ_all) - probingIncidence C_all * Δ_all)) →
      Θ = reducedWeightedLaplacianOption G₁ w ∧ reconstructedGraph Θ = G₁ := by
    intro Θ hΘ hmin
    have hre := probing_identifiable_of_rootedLeaves_subset isTree_exG1 hw1 hΓ hcompat
      C_all exG1_rootedLeaves_eq.subset (PosDef.one (R := ℝ) (n := Fin 6)) hrank_all hΘ hmin
    exact ⟨hre.1, hre.2.1⟩
  have hD_m_ne : isTree_exG1.sector none (some 1) ≠ isTree_exG2.sector none (some 1) := by
    intro heq
    have hm1 : (some 3 : Option (Fin 6)) ∈ isTree_exG1.sector none (some 1) := by
      simp [IsTree.mem_sector_iff, IsTree.isAncestor_def, exG1_uniquePath_3, Walk.support]
    have hm2 : (some 3 : Option (Fin 6)) ∈ isTree_exG2.sector none (some 1) := by
      rwa [← heq]
    simp [IsTree.mem_sector_iff, IsTree.isAncestor_def, exG2_uniquePath_3, Walk.support] at hm2
  have hLS_ne : levelSet isTree_exG1 none (some 1) 2 ≠
      levelSet isTree_exG2 none (some 1) 2 := by
    rw [← exG1_vertexLength_1, levelSet_self isTree_exG1, exG1_vertexLength_1,
      ← exG2_vertexLength_1, levelSet_self isTree_exG2]
    exact hD_m_ne
  have hm_iff : ∀ b : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b →
      ((∀ b' : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b' →
        weightedFrobSq 1 (paramLaplacian A exR b *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m) ≤
        weightedFrobSq 1 (paramLaplacian A exR b' *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m)) ↔ b = exB1) := by
    intro b hb_feas
    constructor
    · intro hmin
      have hiff := (isMin_verification_iff_ancestorFinset_and_levelSet_eq exFrom_ne_exTo exEdge_inj
        exR_pos exR_inj exB1_bin isTree_exG1 C_m (PosDef.one (R := ℝ) (n := Fin 6)) hrank_m b).mp
        ⟨hb_feas, hmin⟩
      obtain ⟨_, hb_tree, hprobe⟩ := hiff
      obtain ⟨hA_eq, hN_eq⟩ := hprobe 1 (by simp [C_m])
      have hcard_eq : (hb_tree.ancestorFinset none (some 1)).card =
          (isTree_exG1.ancestorFinset none (some 1)).card := by rw [hA_eq]
      rw [hb_tree.card_ancestorFinset, isTree_exG1.card_ancestorFinset,
        exG1_vertexLength_1] at hcard_eq
      have hd : (energizedSubgraph exFrom exTo b).vertexLength none (some 1) = 2 := by omega
      have hanc_eq : ∀ k ≤ 2,
          ancestorAt hb_tree none (some 1) k = ancestorAt isTree_exG1 none (some 1) k := by
        intro k hk
        have hs1 : {u | hb_tree.IsAncestor none u (some 1)} ∩ levelSet hb_tree none (some 1) k =
            {ancestorAt hb_tree none (some 1) k} :=
          ancestorSet_inter_levelSet_eq_singleton hb_tree (by rw [hd]; exact hk)
        have hs2 : {u | isTree_exG1.IsAncestor none u (some 1)} ∩
              levelSet isTree_exG1 none (some 1) k =
            {ancestorAt isTree_exG1 none (some 1) k} :=
          ancestorSet_inter_levelSet_eq_singleton isTree_exG1
            (by rw [exG1_vertexLength_1]; exact hk)
        have hsetA : {u | hb_tree.IsAncestor none u (some 1)} =
            {u | isTree_exG1.IsAncestor none u (some 1)} := by
          ext u; simp only [Set.mem_ofPred_eq, ← IsTree.mem_ancestorFinset_iff, hA_eq]
        rw [hsetA, hN_eq k (by rw [exG1_vertexLength_1]; exact hk), hs2] at hs1
        exact (Set.singleton_eq_singleton_iff.mp hs1).symm
      have hadj0 : (energizedSubgraph exFrom exTo b).Adj none (some 0) := by
        have h := adj_ancestorAt_succ hb_tree (k := 0) (by rw [hd]; omega)
        rwa [hanc_eq 0 (by omega), hanc_eq 1 (by omega), ancestorAt_zero,
          show ancestorAt isTree_exG1 none (some 1) 1 = some 0 from by
            rw [ancestorAt_def, exG1_uniquePath_1]; rfl] at h
      have hadj1 : (energizedSubgraph exFrom exTo b).Adj (some 0) (some 1) := by
        have h := adj_ancestorAt_succ hb_tree (k := 1) (by rw [hd]; omega)
        rwa [hanc_eq 1 (by omega), hanc_eq 2 (by omega),
          show ancestorAt isTree_exG1 none (some 1) 1 = some 0 from by
            rw [ancestorAt_def, exG1_uniquePath_1]; rfl,
          show ancestorAt isTree_exG1 none (some 1) 2 = some 1 from by
            rw [ancestorAt_def, exG1_uniquePath_1]; rfl] at h
      have hb0 : b 0 = 1 := by
        obtain ⟨_, ℓ, hℓ, hs⟩ := hadj0
        fin_cases ℓ
        · exact hℓ
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
      have hb1 : b 1 = 1 := by
        obtain ⟨_, ℓ, hℓ, hs⟩ := hadj1
        fin_cases ℓ
        · simp [exFrom, exTo] at hs
        · exact hℓ
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
      have hdeg2 : ∃ v, (energizedSubgraph exFrom exTo b).Adj (some 2) v := by
        obtain ⟨w⟩ := hb_tree.connected.preconnected (some 2) none
        cases w with | cons hadj _ => exact ⟨_, hadj⟩
      have hb2 : b 2 = 1 := by
        obtain ⟨v, _, ℓ, hℓ, hs⟩ := hdeg2
        fin_cases ℓ
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · exact hℓ
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
      have hdeg4 : ∃ v, (energizedSubgraph exFrom exTo b).Adj (some 4) v := by
        obtain ⟨w⟩ := hb_tree.connected.preconnected (some 4) none
        cases w with | cons hadj _ => exact ⟨_, hadj⟩
      have hb5 : b 5 = 1 := by
        obtain ⟨v, _, ℓ, hℓ, hs⟩ := hdeg4
        fin_cases ℓ
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · exact hℓ
        · simp [exFrom, exTo] at hs
      have hdeg5 : ∃ v, (energizedSubgraph exFrom exTo b).Adj (some 5) v := by
        obtain ⟨w⟩ := hb_tree.connected.preconnected (some 5) none
        cases w with | cons hadj _ => exact ⟨_, hadj⟩
      have hb6 : b 6 = 1 := by
        obtain ⟨v, _, ℓ, hℓ, hs⟩ := hdeg5
        fin_cases ℓ
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · simp [exFrom, exTo] at hs
        · exact hℓ
      rcases htwo_configs b hb_feas hb0 hb1 hb2 hb5 hb6 with rfl | rfl
      · rfl
      · exfalso
        have hN2 := hN_eq 2 (by rw [exG1_vertexLength_1])
        exact hLS_ne hN2.symm
    · rintro rfl b' _
      have hfit : paramLaplacian A exR exB1 *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m = 0 := by
        have hunit : IsUnit (paramLaplacian A exR exB1).det :=
          isUnit_iff_ne_zero.mpr hfeas1.2.2.det_pos.ne'
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.one_mul,
          sub_self]
      rw [hfit, weightedFrobSq_zero]
      exact weightedFrobSq_nonneg PosDef.one.posSemidef _
  have hm_subopt : 0 < weightedFrobSq 1 (paramLaplacian A exR exB2 *
      ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
      probingIncidence C_m * Δ_m) := by
    have hge : 0 ≤ weightedFrobSq 1 (paramLaplacian A exR exB2 *
        ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
        probingIncidence C_m * Δ_m) :=
      weightedFrobSq_nonneg PosDef.one.posSemidef _
    refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
    have hmin2 : ∀ b' : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b' →
        weightedFrobSq 1 (paramLaplacian A exR exB2 *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m) ≤
        weightedFrobSq 1 (paramLaplacian A exR b' *
          ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_m * Δ_m) -
          probingIncidence C_m * Δ_m) := fun b' _ ↦ by
      rw [← h0]; exact weightedFrobSq_nonneg PosDef.one.posSemidef _
    exact hne ((hm_iff exB2 hfeas2).mp hmin2).symm
  have hD_n_eq : isTree_exG1.sector none (some 4) = isTree_exG2.sector none (some 4) := by
    ext u; simp only [IsTree.mem_sector_iff, exG1_isAncestor_some4, exG2_isAncestor_some4]
  have hn_min : ∀ b' : Fin 7 → ℝ, IsFeasibleLineStatus exFrom exTo exR b' →
      weightedFrobSq 1 (paramLaplacian A exR exB2 *
        ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_n * Δ_n) -
        probingIncidence C_n * Δ_n) ≤
      weightedFrobSq 1 (paramLaplacian A exR b' *
        ((paramLaplacian A exR exB1)⁻¹ * probingIncidence C_n * Δ_n) -
        probingIncidence C_n * Δ_n) := by
    have hiff := (isMin_verification_iff_ancestorFinset_and_levelSet_eq exFrom_ne_exTo exEdge_inj
      exR_pos exR_inj exB1_bin isTree_exG1 C_n (PosDef.one (R := ℝ) (n := Fin 6)) hrank_n exB2).mpr
    refine (hiff ⟨exB2_bin, isTree_exG2, fun m hm ↦ ?_⟩).2
    have hm4 : m = 4 := by simpa [C_n] using hm
    subst hm4
    refine ⟨?_, fun k hk ↦ ?_⟩
    · ext u
      simp only [IsTree.mem_ancestorFinset_iff, IsTree.isAncestor_def,
        exG2_uniquePath_4, exG1_uniquePath_4, Walk.support]
    · have hk2 : k ≤ 2 := by rw [exG1_vertexLength_4] at hk; exact hk
      interval_cases k
      · rw [levelSet_of_lt isTree_exG2 (by rw [exG2_vertexLength_4]; decide),
          levelSet_of_lt isTree_exG1 (by rw [exG1_vertexLength_4]; decide)]
        have h0_2 : ancestorAt isTree_exG2 none (some 4) 0 = none := ancestorAt_zero _ _ _
        have h1_2 : ancestorAt isTree_exG2 none (some 4) 1 = some 0 := by
          rw [ancestorAt_def, exG2_uniquePath_4]; rfl
        have h0_1 : ancestorAt isTree_exG1 none (some 4) 0 = none := ancestorAt_zero _ _ _
        have h1_1 : ancestorAt isTree_exG1 none (some 4) 1 = some 0 := by
          rw [ancestorAt_def, exG1_uniquePath_4]; rfl
        rw [h0_2, h1_2, h0_1, h1_1]
        ext u
        simp only [Set.mem_sdiff, IsTree.mem_sector_iff, IsTree.isAncestor_root, true_and,
          exG2_isAncestor_some0, exG1_isAncestor_some0]
      · rw [levelSet_of_lt isTree_exG2 (by rw [exG2_vertexLength_4]; decide),
          levelSet_of_lt isTree_exG1 (by rw [exG1_vertexLength_4]; decide)]
        have h1_2 : ancestorAt isTree_exG2 none (some 4) 1 = some 0 := by
          rw [ancestorAt_def, exG2_uniquePath_4]; rfl
        have h2_2 : ancestorAt isTree_exG2 none (some 4) 2 = some 4 := by
          rw [ancestorAt_def, exG2_uniquePath_4]; rfl
        have h1_1 : ancestorAt isTree_exG1 none (some 4) 1 = some 0 := by
          rw [ancestorAt_def, exG1_uniquePath_4]; rfl
        have h2_1 : ancestorAt isTree_exG1 none (some 4) 2 = some 4 := by
          rw [ancestorAt_def, exG1_uniquePath_4]; rfl
        rw [h1_2, h2_2, h1_1, h2_1]
        ext u
        simp only [Set.mem_sdiff, IsTree.mem_sector_iff,
          exG2_isAncestor_some0, exG1_isAncestor_some0,
          exG2_isAncestor_some4, exG1_isAncestor_some4]
      · rw [← exG2_vertexLength_4, levelSet_self isTree_exG2,
          exG2_vertexLength_4, ← exG1_vertexLength_4, levelSet_self isTree_exG1]
        exact hD_n_eq.symm
  refine ⟨hne, hΓ, hcompat, hrank_all, hcard_all, exG1_rootedLeaves_eq, exG2_rootedLeaves_eq,
    ⟨exG1_not_isRootedLeaf_1, exG2_not_isRootedLeaf_1⟩, hfeas1, hfeas2, htwo_configs,
    hid, hm_iff, hD_m_ne, hLS_ne, hm_subopt, hD_n_eq, ⟨hfeas2, hn_min⟩⟩

end Example1

section BoxDimWitness

/-- Source endpoint map for the 3-bus triangle counterexample to `[0, 1]^N` box dimension. -/
def triFrom : Fin 3 → Option (Fin 2) := ![none, none, some 0]

/-- Target endpoint map for the 3-bus triangle counterexample to `[0, 1]^N` box dimension. -/
def triTo : Fin 3 → Option (Fin 2) := ![some 0, some 1, some 1]

/-- Witness comparing `[0, 1]^N` against `[0, 1]^{L}` for box-constrained Laplacian relaxation:
on a 3-bus meshed triangle (`N = Fin 2` non-root buses, `L = Fin 3` lines), `N < L`; any
`b ∈ [0, 1]^N` with `∑ b = N` is forced to be identically `1`, whereas
`![1, 1/2, 1/2] ∈ [0, 1]^{L}` satisfies `∑ b = N`, is strictly fractional (`1/2 ∉ {0, 1}`), and
yields a strictly positive definite parameterized reduced Laplacian `Θ(b) ≻ 0`. -/
theorem erratum_tv_rel_box_dim_counterexample :
    let N := Fin 2
    let L := Fin 3
    let A := reducedIncidenceOption triFrom triTo
    let r : L → ℝ := fun _ ↦ 1
    let bFrac : L → ℝ := ![1, (1 / 2 : ℝ), 1 / 2]
    Fintype.card N < Fintype.card L ∧
      (∀ b : N → ℝ, (∀ i : N, b i ∈ Set.Icc (0 : ℝ) 1) →
        ∑ i : N, b i = (Fintype.card N : ℝ) → b = 1) ∧
      ((∀ ℓ : L, bFrac ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
        ∑ ℓ : L, bFrac ℓ = (Fintype.card N : ℝ) ∧
        bFrac 1 ∉ ({0, 1} : Set ℝ) ∧
        (paramLaplacian A r bFrac).PosDef) := by
  intro N L A r bFrac
  refine ⟨by simp [N, L], fun b hbox hsum ↦ ?_, ?_⟩
  · have h0 := (hbox 0).2
    have h1 := (hbox 1).2
    simp only [N, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at hsum
    have hb0 : b 0 = 1 := by linarith
    have hb1 : b 1 = 1 := by linarith
    ext i; fin_cases i <;> simp [hb0, hb1]
  · refine ⟨fun ℓ ↦ by fin_cases ℓ <;> norm_num [bFrac], ?_, ?_, ?_⟩
    · simp only [L, N, Fin.sum_univ_three, Fintype.card_fin, bFrac]
      norm_num
    · norm_num [bFrac]
    · refine PosDef.of_dotProduct_mulVec_pos
        (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
            exact paramLaplacian_isSymm A r bFrac)
        fun x hx ↦ ?_
      have hAx0 : (A *ᵥ x) 0 = x 0 := by
        simp [A, mulVec, dotProduct, triFrom, triTo]
      have hAx1 : (A *ᵥ x) 1 = x 1 := by
        simp [A, mulVec, dotProduct, triFrom, triTo]
      have hAx2 : (A *ᵥ x) 2 = x 1 - x 0 := by
        simp [A, mulVec, dotProduct, Fin.sum_univ_two, triFrom, triTo]; ring
      have hquad : star x ⬝ᵥ paramLaplacian A r bFrac *ᵥ x =
          x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * (x 0 - x 1) ^ 2 := by
        rw [paramLaplacian_def, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose, transpose_transpose]
        simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_three, hAx0, hAx1, hAx2, r, bFrac]
        norm_num; ring
      rw [hquad]
      have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
      rcases hx_ne with h0 | h1
      · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
      · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

end BoxDimWitness

end Papers.arxiv_1802_06027
