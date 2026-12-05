module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.RootDegree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DFS-Burning Algorithm (Algorithm 1) and Perkinson–Yang–Yu Degree-Inversion Identity

This module formalizes:

1. **Algorithm 1 (DFS-burning) and Perkinson–Yang–Yu Theorem 3**: the depth-first burning
   algorithm `dfsBurnGraph` on `K_{m+1}` with root `0`, the explicit inverse `dfsBurnInv`, the
   bijection `dfsBurnEquiv : parkingFunctions m ≃ {T : SimpleGraph (Fin (m + 1)) // T.IsTree}`,
   and the exact degree-inversion identity
   `∑ i : Fin m, (p i).1 + surfaceInversionCount hT 0 = m.choose 2`.
2. **Wet-edge inverse and Perkinson–Yang–Yu Theorem 3**: `dfsBurnInv T hT` defines a parking
   function (`isNatParkingFunction_dfsBurnInv`) satisfying
   `∑ j : Fin m, dfsBurnInv T hT j + surfaceInversionCount hT 0 = m.choose 2`
   (`sum_dfsBurnInv_add_surfaceInversionCount`).

## Main declarations

- `dfsLoop`, `dfsFrom`, `dfsBurnEdges`, `dfsBurnGraph`:
  executable formalization of Algorithm 1 (DFS-burning).
- `IsAncestralWet`, `IsDfsBeforeIncomp`, `dfsWetSet`, `dfsBurnInv`:
  combinatorial inverse of Algorithm 1 via largest-child-first DFS precedence.
- `sum_dfsBurnInv_add_surfaceInversionCount`: Perkinson–Yang–Yu Theorem 3
  (`∑ j, dfsBurnInv T hT j + surfaceInversionCount hT 0 = m.choose 2`).
- `isNatParkingFunction_dfsBurnInv`: `dfsBurnInv T hT` is a parking function.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.1, Algorithm 1 (`dfsBurnGraph`, `dfsBurnEquiv`) and Perkinson–Yang–Yu Theorem 3
    (`sum_dfsBurnInv_add_surfaceInversionCount`).
  - The full simulation, bijection `dfsBurnEquiv`, and Theorem 3.12 live in
    `Papers.arxiv_1806_04289.Inversions`.
-/

public section

namespace Papers.arxiv_1806_04289

open Combinatorics SimpleGraph

/-! ### 1. Algorithm 1 (DFS-Burning) -/

section Algorithm1

/-- Inner `for j ∈ [m]` (from largest to smallest) loop of Algorithm 1 (`Parking.tex:450-459`). -/
@[expose] def dfsLoop {m : ℕ}
    (recCall : Fin (m + 1) → (Fin m → ℤ) → Finset (Sym2 (Fin (m + 1))) →
      (Fin m → ℤ) × Finset (Sym2 (Fin (m + 1))))
    (i : Fin (m + 1)) : List (Fin m) → (Fin m → ℤ) → Finset (Sym2 (Fin (m + 1))) →
    (Fin m → ℤ) × Finset (Sym2 (Fin (m + 1)))
  | [], rem, edges => (rem, edges)
  | j :: rest, rem, edges =>
    let rem1 := Function.update rem j (rem j - 1)
    if rem j = 0 then
      let res := recCall j.succ rem1 (insert s(i, j.succ) edges)
      dfsLoop recCall i rest res.1 res.2
    else
      dfsLoop recCall i rest rem1 edges

/-- Base case of `dfsLoop` on the empty list. -/
lemma dfsLoop_nil {m : ℕ}
    (recCall : Fin (m + 1) → (Fin m → ℤ) → Finset (Sym2 (Fin (m + 1))) →
      (Fin m → ℤ) × Finset (Sym2 (Fin (m + 1))))
    (i : Fin (m + 1)) (rem : Fin m → ℤ) (edges : Finset (Sym2 (Fin (m + 1)))) :
    dfsLoop recCall i [] rem edges = (rem, edges) := rfl

/-- Cons step of `dfsLoop`. -/
lemma dfsLoop_cons {m : ℕ}
    (recCall : Fin (m + 1) → (Fin m → ℤ) → Finset (Sym2 (Fin (m + 1))) →
      (Fin m → ℤ) × Finset (Sym2 (Fin (m + 1))))
    (i : Fin (m + 1)) (j : Fin m) (rest : List (Fin m))
    (rem : Fin m → ℤ) (edges : Finset (Sym2 (Fin (m + 1)))) :
    dfsLoop recCall i (j :: rest) rem edges =
      let rem1 := Function.update rem j (rem j - 1)
      if rem j = 0 then
        let res := recCall j.succ rem1 (insert s(i, j.succ) edges)
        dfsLoop recCall i rest res.1 res.2
      else
        dfsLoop recCall i rest rem1 edges := rfl

/-- Depth-bounded `dfs_from(i)` procedure of Algorithm 1 (`Parking.tex:449-460`). -/
@[expose] def dfsFrom {m : ℕ} : ℕ → Fin (m + 1) → (Fin m → ℤ) →
    Finset (Sym2 (Fin (m + 1))) → (Fin m → ℤ) × Finset (Sym2 (Fin (m + 1)))
  | 0, _, rem, edges => (rem, edges)
  | depth + 1, i, rem, edges =>
    dfsLoop (dfsFrom depth) i (List.finRange m).reverse rem edges

/-- Step unfolding of `dfsFrom` at positive depth. -/
lemma dfsFrom_succ {m : ℕ} (depth : ℕ) (i : Fin (m + 1)) (rem : Fin m → ℤ)
    (edges : Finset (Sym2 (Fin (m + 1)))) :
    dfsFrom (depth + 1) i rem edges =
      dfsLoop (dfsFrom depth) i (List.finRange m).reverse rem edges := rfl

/-- Edge finset produced by Algorithm 1 (DFS-burning) on input `p : Fin m → ℕ`. -/
@[expose] def dfsBurnEdges {m : ℕ} (p : Fin m → ℕ) : Finset (Sym2 (Fin (m + 1))) :=
  (dfsFrom (m + 1) 0 (fun j ↦ (p j : ℤ)) ∅).2

/-- Definitional unfolding of `dfsBurnEdges`. -/
lemma dfsBurnEdges_def {m : ℕ} (p : Fin m → ℕ) :
    dfsBurnEdges p = (dfsFrom (m + 1) 0 (fun j ↦ (p j : ℤ)) ∅).2 := rfl

/-- Simple graph on `Fin (m + 1)` produced by Algorithm 1 (DFS-burning) on `p : Fin m → ℕ`. -/
@[expose] def dfsBurnGraph {m : ℕ} (p : Fin m → ℕ) : SimpleGraph (Fin (m + 1)) :=
  SimpleGraph.fromEdgeSet (dfsBurnEdges p : Set (Sym2 (Fin (m + 1))))

/-- Definitional unfolding of `dfsBurnGraph`. -/
lemma dfsBurnGraph_def {m : ℕ} (p : Fin m → ℕ) :
    dfsBurnGraph p = SimpleGraph.fromEdgeSet (dfsBurnEdges p : Set (Sym2 (Fin (m + 1)))) := by
  rfl

end Algorithm1

/-! ### 2. Tree Descendant Infrastructure, DFS Precedence, and Wet-Edge Inverse -/

section TreeDfsOrder

private lemma iterate_rootParent_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ k : ℕ, (hT.rootParent r)^[k] r = r
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hT.rootParent_self, iterate_rootParent_self hT r k]

lemma isTreeDescendant_refl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    IsTreeDescendant hT r u u :=
  ⟨0, rfl⟩

lemma isTreeDescendant_trans {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r a b c : V}
    (hab : IsTreeDescendant hT r a b) (hbc : IsTreeDescendant hT r b c) :
    IsTreeDescendant hT r a c := by
  rcases hab with ⟨k₁, hk₁⟩
  rcases hbc with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, by rw [Function.iterate_add_apply, hk₂, hk₁]⟩

lemma isTreeDescendant_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    IsTreeDescendant hT r r u :=
  ⟨T.dist u r, hT.iterate_rootParent_dist r u⟩

lemma dist_le_of_isTreeDescendant {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r a b : V} (hab : IsTreeDescendant hT r a b) :
    T.dist a r ≤ T.dist b r := by
  rcases hab with ⟨k, rfl⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : (hT.rootParent r)^[k] b = r
    · rw [h0, hT.rootParent_self, SimpleGraph.dist_self]; exact Nat.zero_le _
    · have hstep := hT.dist_rootParent_add_one (r := r) h0
      omega

lemma isTreeDescendant_antisymm {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r a b : V} (hab : IsTreeDescendant hT r a b) (hba : IsTreeDescendant hT r b a) :
    a = b := by
  rcases hab with ⟨k, hk⟩
  have hdist : T.dist a r = T.dist b r :=
    le_antisymm (dist_le_of_isTreeDescendant hT ⟨k, hk⟩) (dist_le_of_isTreeDescendant hT hba)
  cases k with
  | zero => exact hk.symm
  | succ k' =>
    by_cases hb : b = r
    · subst hb
      rw [iterate_rootParent_self] at hk
      exact hk.symm
    · have hstep := hT.dist_rootParent_add_one (r := r) hb
      have hle : T.dist a r ≤ T.dist (hT.rootParent r b) r := by
        refine dist_le_of_isTreeDescendant hT ⟨k', ?_⟩
        rw [← Function.iterate_succ_apply]
        exact hk
      omega

private lemma iterate_rootParent_dist_sub {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r a b : V} (hab : IsTreeDescendant hT r a b) :
    (hT.rootParent r)^[T.dist b r - T.dist a r] b = a := by
  have haux : ∀ k : ℕ, ∀ x : V, k ≤ T.dist x r →
      T.dist ((hT.rootParent r)^[k] x) r + k = T.dist x r := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hkx
      rw [Function.iterate_succ_apply']
      have hne : (hT.rootParent r)^[k] x ≠ r := by
        intro h0
        have h1 := ih x (by omega)
        rw [h0, SimpleGraph.dist_self] at h1
        omega
      have hstep := hT.dist_rootParent_add_one (r := r) hne
      have h1 := ih x (by omega)
      omega
  obtain ⟨k, hkd, hk⟩ := (isTreeDescendant_iff_exists_le_dist hT r a b).mp hab
  have hlen := haux k b hkd
  rw [hk] at hlen
  have hkeq : k = T.dist b r - T.dist a r := by omega
  rwa [← hkeq]

lemma ancestors_comparable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r a b v : V} (ha : IsTreeDescendant hT r a v) (hb : IsTreeDescendant hT r b v) :
    IsTreeDescendant hT r a b ∨ IsTreeDescendant hT r b a := by
  have ha' := iterate_rootParent_dist_sub hT ha
  have hb' := iterate_rootParent_dist_sub hT hb
  by_cases hle : T.dist a r ≤ T.dist b r
  · left
    refine ⟨(T.dist v r - T.dist a r) - (T.dist v r - T.dist b r), ?_⟩
    have hdv := dist_le_of_isTreeDescendant hT hb
    have hsum : (T.dist v r - T.dist a r) - (T.dist v r - T.dist b r) +
        (T.dist v r - T.dist b r) = T.dist v r - T.dist a r := by omega
    calc (hT.rootParent r)^[T.dist v r - T.dist a r - (T.dist v r - T.dist b r)] b
        = (hT.rootParent r)^[T.dist v r - T.dist a r - (T.dist v r - T.dist b r)]
            ((hT.rootParent r)^[T.dist v r - T.dist b r] v) := congrArg _ hb'.symm
      _ = (hT.rootParent r)^[T.dist v r - T.dist a r] v := by
            rw [← Function.iterate_add_apply, hsum]
      _ = a := ha'
  · right
    refine ⟨(T.dist v r - T.dist b r) - (T.dist v r - T.dist a r), ?_⟩
    have hdv := dist_le_of_isTreeDescendant hT ha
    have hsum : (T.dist v r - T.dist b r) - (T.dist v r - T.dist a r) +
        (T.dist v r - T.dist a r) = T.dist v r - T.dist b r := by omega
    calc (hT.rootParent r)^[T.dist v r - T.dist b r - (T.dist v r - T.dist a r)] a
        = (hT.rootParent r)^[T.dist v r - T.dist b r - (T.dist v r - T.dist a r)]
            ((hT.rootParent r)^[T.dist v r - T.dist a r] v) := congrArg _ ha'.symm
      _ = (hT.rootParent r)^[T.dist v r - T.dist b r] v := by
            rw [← Function.iterate_add_apply, hsum]
      _ = b := hb'

lemma exists_unique_child_descendant {m : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) {u v : Fin (m + 1)} (huv : IsTreeDescendant hT 0 u v) (hne : u ≠ v) :
    ∃! c : Fin m, hT.rootParent 0 c.succ = u ∧ IsTreeDescendant hT 0 c.succ v := by
  have hlt : T.dist u 0 < T.dist v 0 := by
    have hle := dist_le_of_isTreeDescendant hT huv
    by_contra hge
    have heq_d : T.dist u 0 = T.dist v 0 := by omega
    have h0 := iterate_rootParent_dist_sub hT huv
    rw [heq_d, Nat.sub_self] at h0
    exact hne h0.symm
  let c0 : Fin (m + 1) := (hT.rootParent 0)^[T.dist v 0 - T.dist u 0 - 1] v
  have hc0_par : hT.rootParent 0 c0 = u := by
    dsimp only [c0]
    rw [← Function.iterate_succ_apply' (hT.rootParent 0),
      show (T.dist v 0 - T.dist u 0 - 1).succ = T.dist v 0 - T.dist u 0 by omega]
    exact iterate_rootParent_dist_sub hT huv
  have hc0_ne0 : c0 ≠ 0 := by
    intro h0
    have hdu : u = 0 := by rw [← hc0_par, h0, hT.rootParent_self]
    subst hdu
    have hdist : T.dist c0 0 + (T.dist v 0 - T.dist 0 0 - 1) = T.dist v 0 := by
      have haux : ∀ k : ℕ, ∀ x : Fin (m + 1), k ≤ T.dist x 0 →
          T.dist ((hT.rootParent 0)^[k] x) 0 + k = T.dist x 0 := by
        intro k
        induction k with
        | zero => intro x _; simp
        | succ k ih =>
          intro x hkx
          rw [Function.iterate_succ_apply']
          have hne' : (hT.rootParent 0)^[k] x ≠ 0 := by
            intro h0'; have h1 := ih x (by omega); rw [h0', SimpleGraph.dist_self] at h1; omega
          have hstep := hT.dist_rootParent_add_one (r := 0) hne'
          have h1 := ih x (by omega)
          omega
      exact haux _ v (by omega)
    rw [h0, SimpleGraph.dist_self] at hdist
    omega
  obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr hc0_ne0
  refine ⟨c, ⟨hc.symm ▸ hc0_par, ⟨T.dist v 0 - T.dist u 0 - 1, hc.symm ▸ rfl⟩⟩, ?_⟩
  rintro c' ⟨hc'_par, hc'_desc⟩
  apply Fin.succ_injective m
  have h1 := iterate_rootParent_dist_sub hT hc'_desc
  have hdist_c' : T.dist c'.succ 0 = T.dist u 0 + 1 := by
    have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c')
    rw [hc'_par] at hstep
    exact hstep.symm
  rw [hdist_c'] at h1
  have hsub : T.dist v 0 - (T.dist u 0 + 1) = T.dist v 0 - T.dist u 0 - 1 := by omega
  rw [hsub] at h1
  exact h1.symm.trans hc.symm

/-- Subtree rooted at `u` in `(T, 0)`: all descendants of `u` (including `u`). -/
noncomputable def treeSubtree {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  let _ := Classical.decPred (fun w : Fin (m + 1) ↦ IsTreeDescendant hT 0 u w)
  Finset.univ.filter fun w ↦ IsTreeDescendant hT 0 u w

lemma mem_treeSubtree {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u w : Fin (m + 1)} :
    w ∈ treeSubtree hT u ↔ IsTreeDescendant hT 0 u w := by
  classical
  simp [treeSubtree]

/-- Vertex `u` dampens edge `{u, j.succ}` along the ancestry path of `j.succ` in Algorithm 1:
some child `c.succ` of `u` is an ancestor of `j.succ` with `c < j`. -/
def IsAncestralWet {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u : Fin (m + 1)) (j : Fin m) : Prop :=
  ∃ c : Fin m, hT.rootParent 0 c.succ = u ∧ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j

lemma isAncestralWet_iff {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u : Fin (m + 1)} {j : Fin m} :
    IsAncestralWet hT u j ↔
      ∃ c : Fin m, hT.rootParent 0 c.succ = u ∧ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j := by
  rfl

/-- Vertex `u` strictly precedes `v` in largest-child-first DFS of `(T, 0)` in an earlier branch
(incomparable vertices whose lowest common ancestor has child `a` toward `u` and child `b` toward
`v` with `b < a`). -/
def IsDfsBeforeIncomp {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u v : Fin (m + 1)) : Prop :=
  ∃ (w : Fin (m + 1)) (a b : Fin m),
    hT.rootParent 0 a.succ = w ∧ hT.rootParent 0 b.succ = w ∧
    IsTreeDescendant hT 0 a.succ u ∧ IsTreeDescendant hT 0 b.succ v ∧ b < a

lemma isDfsBeforeIncomp_iff {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u v : Fin (m + 1)} :
    IsDfsBeforeIncomp hT u v ↔
      ∃ (w : Fin (m + 1)) (a b : Fin m),
        hT.rootParent 0 a.succ = w ∧ hT.rootParent 0 b.succ = w ∧
        IsTreeDescendant hT 0 a.succ u ∧ IsTreeDescendant hT 0 b.succ v ∧ b < a := by
  rfl

/-- The finset of vertices `u : Fin (m + 1)` that dampen `j.succ` before `par(j.succ)` burns
`j.succ` in Algorithm 1. -/
noncomputable def dfsWetSet {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (j : Fin m) : Finset (Fin (m + 1)) :=
  let _ := Classical.decPred (fun u : Fin (m + 1) ↦
    IsAncestralWet hT u j ∨ IsDfsBeforeIncomp hT u j.succ)
  Finset.univ.filter fun u ↦ IsAncestralWet hT u j ∨ IsDfsBeforeIncomp hT u j.succ

/-- Explicit inverse of Algorithm 1 (DFS-burning): sends a tree `T` on `Fin (m + 1)` rooted at `0`
to `j ↦ (dfsWetSet hT j).card`. -/
noncomputable def dfsBurnInv {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree) :
    Fin m → ℕ :=
  fun j ↦ (dfsWetSet hT j).card

lemma dfsBurnInv_eq_card {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree) (j : Fin m) :
    dfsBurnInv T hT j = (dfsWetSet hT j).card := by
  rfl

lemma mem_dfsWetSet {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u : Fin (m + 1)} {j : Fin m} :
    u ∈ dfsWetSet hT j ↔ IsAncestralWet hT u j ∨ IsDfsBeforeIncomp hT u j.succ := by
  classical
  simp [dfsWetSet]

lemma not_descendant_of_isDfsBeforeIncomp {m : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) {u v : Fin (m + 1)} (h : IsDfsBeforeIncomp hT u v) :
    ¬ IsTreeDescendant hT 0 u v ∧ ¬ IsTreeDescendant hT 0 v u := by
  rcases h with ⟨w, a, b, ha_par, hb_par, ha_u, hb_v, hba⟩
  constructor
  · intro huv
    have ha_v : IsTreeDescendant hT 0 a.succ v := isTreeDescendant_trans hT ha_u huv
    have hw_v : IsTreeDescendant hT 0 w v := isTreeDescendant_trans hT ⟨1, hb_par⟩ hb_v
    have hne : w ≠ v := by
      intro h0
      have := dist_le_of_isTreeDescendant hT hb_v
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero b)
      rw [hb_par, h0] at hstep; omega
    obtain ⟨c, _, hc_uniq⟩ := exists_unique_child_descendant hT hw_v hne
    have hab : a = b := (hc_uniq a ⟨ha_par, ha_v⟩).trans (hc_uniq b ⟨hb_par, hb_v⟩).symm
    exact hba.ne hab.symm
  · intro hvu
    have hb_u : IsTreeDescendant hT 0 b.succ u := isTreeDescendant_trans hT hb_v hvu
    have hw_u : IsTreeDescendant hT 0 w u := isTreeDescendant_trans hT ⟨1, ha_par⟩ ha_u
    have hne : w ≠ u := by
      intro h0
      have := dist_le_of_isTreeDescendant hT ha_u
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero a)
      rw [ha_par, h0] at hstep; omega
    obtain ⟨c, _, hc_uniq⟩ := exists_unique_child_descendant hT hw_u hne
    have hab : a = b := (hc_uniq a ⟨ha_par, ha_u⟩).trans (hc_uniq b ⟨hb_par, hb_u⟩).symm
    exact hba.ne hab.symm

lemma isDfsBeforeIncomp_asymm {m : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) {u v : Fin (m + 1)} (h1 : IsDfsBeforeIncomp hT u v) :
    ¬ IsDfsBeforeIncomp hT v u := by
  intro h2
  rcases h1 with ⟨w₁, a₁, b₁, ha₁_par, hb₁_par, ha₁_u, hb₁_v, hba₁⟩
  rcases h2 with ⟨w₂, a₂, b₂, ha₂_par, hb₂_par, ha₂_v, hb₂_u, hba₂⟩
  have hw₁_u : IsTreeDescendant hT 0 w₁ u := isTreeDescendant_trans hT ⟨1, ha₁_par⟩ ha₁_u
  have hw₂_u : IsTreeDescendant hT 0 w₂ u := isTreeDescendant_trans hT ⟨1, hb₂_par⟩ hb₂_u
  have haux : ∀ {x y wx wy : Fin (m + 1)} {ax bx ay by' : Fin m},
      hT.rootParent 0 ax.succ = wx → hT.rootParent 0 bx.succ = wx →
      hT.rootParent 0 ay.succ = wy → hT.rootParent 0 by'.succ = wy →
      IsTreeDescendant hT 0 ax.succ x → IsTreeDescendant hT 0 bx.succ y →
      IsTreeDescendant hT 0 ay.succ y → IsTreeDescendant hT 0 by'.succ x →
      ax ≠ bx → IsTreeDescendant hT 0 wx wy → wx ≠ wy → False := by
    intro x y wx wy ax bx ay by' hax hbx hay hby haxx hbxy hayy hbyx hneab hxy hne
    have hwy_x : IsTreeDescendant hT 0 wy x := isTreeDescendant_trans hT ⟨1, hby⟩ hbyx
    have hwy_y : IsTreeDescendant hT 0 wy y := isTreeDescendant_trans hT ⟨1, hay⟩ hayy
    obtain ⟨c, ⟨hc_par, hc_wy⟩, _⟩ := exists_unique_child_descendant hT hxy hne
    have hc_x : IsTreeDescendant hT 0 c.succ x := isTreeDescendant_trans hT hc_wy hwy_x
    have hc_y : IsTreeDescendant hT 0 c.succ y := isTreeDescendant_trans hT hc_wy hwy_y
    have hwx_x : IsTreeDescendant hT 0 wx x := isTreeDescendant_trans hT ⟨1, hax⟩ haxx
    have hwx_y : IsTreeDescendant hT 0 wx y := isTreeDescendant_trans hT ⟨1, hbx⟩ hbxy
    have hnex : wx ≠ x := by
      intro h0
      have := dist_le_of_isTreeDescendant hT haxx
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero ax)
      rw [hax, h0] at hstep; omega
    have hney : wx ≠ y := by
      intro h0
      have := dist_le_of_isTreeDescendant hT hbxy
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero bx)
      rw [hbx, h0] at hstep; omega
    obtain ⟨_, _, hu_x⟩ := exists_unique_child_descendant hT hwx_x hnex
    obtain ⟨_, _, hu_y⟩ := exists_unique_child_descendant hT hwx_y hney
    have hax_eq : ax = c := (hu_x ax ⟨hax, haxx⟩).trans (hu_x c ⟨hc_par, hc_x⟩).symm
    have hbx_eq : bx = c := (hu_y bx ⟨hbx, hbxy⟩).trans (hu_y c ⟨hc_par, hc_y⟩).symm
    exact hneab (hax_eq.trans hbx_eq.symm)
  by_cases heq : w₁ = w₂
  · subst heq
    have hne_u : w₁ ≠ u := by
      intro h0; have := dist_le_of_isTreeDescendant hT ha₁_u
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero a₁)
      rw [ha₁_par, h0] at hstep; omega
    have hne_v : w₁ ≠ v := by
      intro h0; have := dist_le_of_isTreeDescendant hT hb₁_v
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero b₁)
      rw [hb₁_par, h0] at hstep; omega
    have hw₁_v : IsTreeDescendant hT 0 w₁ v := isTreeDescendant_trans hT ⟨1, hb₁_par⟩ hb₁_v
    obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hw₁_u hne_u
    obtain ⟨_, _, hv⟩ := exists_unique_child_descendant hT hw₁_v hne_v
    have ha_eq : a₁ = b₂ := (hu a₁ ⟨ha₁_par, ha₁_u⟩).trans (hu b₂ ⟨hb₂_par, hb₂_u⟩).symm
    have hb_eq : b₁ = a₂ := (hv b₁ ⟨hb₁_par, hb₁_v⟩).trans (hv a₂ ⟨ha₂_par, ha₂_v⟩).symm
    rw [ha_eq, hb_eq] at hba₁
    exact lt_asymm hba₁ hba₂
  · rcases ancestors_comparable hT hw₁_u hw₂_u with h12 | h21
    · exact haux ha₁_par hb₁_par ha₂_par hb₂_par ha₁_u hb₁_v ha₂_v hb₂_u hba₁.ne.symm h12 heq
    · exact haux ha₂_par hb₂_par ha₁_par hb₁_par ha₂_v hb₂_u ha₁_u hb₁_v hba₂.ne.symm h21
        (Ne.symm heq)

private lemma incomparable_dichotomy {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u v : Fin (m + 1)} (h1 : ¬ IsTreeDescendant hT 0 u v) (h2 : ¬ IsTreeDescendant hT 0 v u) :
    IsDfsBeforeIncomp hT u v ∨ IsDfsBeforeIncomp hT v u := by
  classical
  let CA : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun w ↦ IsTreeDescendant hT 0 w u ∧ IsTreeDescendant hT 0 w v
  have hne : CA.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isTreeDescendant_root hT 0 u, isTreeDescendant_root hT 0 v⟩⟩
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image CA (fun x ↦ T.dist x 0) hne
  obtain ⟨hw_u, hw_v⟩ := (Finset.mem_filter.mp hw_mem).2
  have hwu_ne : w ≠ u := fun heq ↦ h1 (heq ▸ hw_v)
  have hwv_ne : w ≠ v := fun heq ↦ h2 (heq ▸ hw_u)
  obtain ⟨a, ⟨ha_par, ha_u⟩, _⟩ := exists_unique_child_descendant hT hw_u hwu_ne
  obtain ⟨b, ⟨hb_par, hb_v⟩, _⟩ := exists_unique_child_descendant hT hw_v hwv_ne
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    have ha_mem : a.succ ∈ CA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_u, hb_v⟩
    have hle := hw_max a.succ ha_mem
    have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero a)
    rw [ha_par] at hstep
    omega
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact Or.inr ⟨w, b, a, hb_par, ha_par, hb_v, ha_u, hlt⟩
  · exact Or.inl ⟨w, a, b, ha_par, hb_par, ha_u, hb_v, hgt⟩

/-- Strict total DFS-discovery order on `Fin (m + 1)` for `(T, 0)`: `u` is visited before `v` iff
`u` is a strict ancestor of `v` or `IsDfsBeforeIncomp hT u v`. -/
def IsDfsStrictBefore {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u v : Fin (m + 1)) : Prop :=
  (u ≠ v ∧ IsTreeDescendant hT 0 u v) ∨ IsDfsBeforeIncomp hT u v

lemma isDfsStrictBefore_asymm {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u v : Fin (m + 1)} (h : IsDfsStrictBefore hT u v) : ¬ IsDfsStrictBefore hT v u := by
  intro h'
  rcases h with ⟨hne, huv⟩ | hinc
  · rcases h' with ⟨_, hvu⟩ | hinc'
    · exact hne (isTreeDescendant_antisymm hT huv hvu)
    · exact (not_descendant_of_isDfsBeforeIncomp hT hinc').2 huv
  · rcases h' with ⟨_, hvu⟩ | hinc'
    · exact (not_descendant_of_isDfsBeforeIncomp hT hinc).2 hvu
    · exact isDfsBeforeIncomp_asymm hT hinc hinc'

lemma isDfsStrictBefore_trans {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {a b c : Fin (m + 1)} (hab : IsDfsStrictBefore hT a b) (hbc : IsDfsStrictBefore hT b c) :
    IsDfsStrictBefore hT a c := by
  rcases hab with ⟨hne_ab, hd_ab⟩ | ⟨w₁, x₁, y₁, hx₁, hy₁, hx₁a, hy₁b, hyx₁⟩
  · rcases hbc with ⟨_, hd_bc⟩ | ⟨w₂, x₂, y₂, hx₂, hy₂, hx₂b, hy₂c, hyx₂⟩
    · refine Or.inl ⟨fun heq ↦ hne_ab (isTreeDescendant_antisymm hT hd_ab (heq ▸ hd_bc)),
        isTreeDescendant_trans hT hd_ab hd_bc⟩
    · have hw₂b : IsTreeDescendant hT 0 w₂ b := isTreeDescendant_trans hT ⟨1, hx₂⟩ hx₂b
      rcases ancestors_comparable hT hd_ab hw₂b with haw₂ | hw₂a
      · have hac : IsTreeDescendant hT 0 a c :=
          isTreeDescendant_trans hT haw₂ (isTreeDescendant_trans hT ⟨1, hy₂⟩ hy₂c)
        refine Or.inl ⟨fun heq ↦ ?_, hac⟩
        subst heq
        exact (not_descendant_of_isDfsBeforeIncomp hT ⟨w₂, x₂, y₂, hx₂, hy₂, hx₂b, hy₂c, hyx₂⟩).2
          hd_ab
      · by_cases heq : w₂ = a
        · subst heq
          refine Or.inl ⟨fun h0 ↦ ?_, isTreeDescendant_trans hT ⟨1, hy₂⟩ hy₂c⟩
          subst h0
          have := dist_le_of_isTreeDescendant hT hy₂c
          have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero y₂)
          rw [hy₂] at hstep; omega
        · obtain ⟨d, ⟨hd_par, hd_a⟩, _⟩ := exists_unique_child_descendant hT hw₂a heq
          have hd_b : IsTreeDescendant hT 0 d.succ b := isTreeDescendant_trans hT hd_a hd_ab
          have hneb : w₂ ≠ b := by
            intro h0; have := dist_le_of_isTreeDescendant hT hx₂b
            have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero x₂)
            rw [hx₂, h0] at hstep; omega
          obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hw₂b hneb
          have hdx : d = x₂ := (hu d ⟨hd_par, hd_b⟩).trans (hu x₂ ⟨hx₂, hx₂b⟩).symm
          subst hdx
          exact Or.inr ⟨w₂, d, y₂, hx₂, hy₂, hd_a, hy₂c, hyx₂⟩
  · rcases hbc with ⟨_, hd_bc⟩ | ⟨w₂, x₂, y₂, hx₂, hy₂, hx₂b, hy₂c, hyx₂⟩
    · exact Or.inr ⟨w₁, x₁, y₁, hx₁, hy₁, hx₁a, isTreeDescendant_trans hT hy₁b hd_bc, hyx₁⟩
    · have hw₁b : IsTreeDescendant hT 0 w₁ b := isTreeDescendant_trans hT ⟨1, hy₁⟩ hy₁b
      have hw₂b : IsTreeDescendant hT 0 w₂ b := isTreeDescendant_trans hT ⟨1, hx₂⟩ hx₂b
      by_cases heq : w₁ = w₂
      · subst heq
        have hneb : w₁ ≠ b := by
          intro h0; have := dist_le_of_isTreeDescendant hT hy₁b
          have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero y₁)
          rw [hy₁, h0] at hstep; omega
        obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hw₁b hneb
        have hyx : y₁ = x₂ := (hu y₁ ⟨hy₁, hy₁b⟩).trans (hu x₂ ⟨hx₂, hx₂b⟩).symm
        exact Or.inr ⟨w₁, x₁, y₂, hx₁, hy₂, hx₁a, hy₂c, hyx₂.trans (hyx ▸ hyx₁)⟩
      · rcases ancestors_comparable hT hw₁b hw₂b with h12 | h21
        · obtain ⟨d, ⟨hd_par, hd_w2⟩, _⟩ := exists_unique_child_descendant hT h12 heq
          have hd_b : IsTreeDescendant hT 0 d.succ b := isTreeDescendant_trans hT hd_w2 hw₂b
          have hneb : w₁ ≠ b := by
            intro h0; have := dist_le_of_isTreeDescendant hT hy₁b
            have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero y₁)
            rw [hy₁, h0] at hstep; omega
          obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hw₁b hneb
          have hdy : d = y₁ := (hu d ⟨hd_par, hd_b⟩).trans (hu y₁ ⟨hy₁, hy₁b⟩).symm
          subst hdy
          have hd_c : IsTreeDescendant hT 0 d.succ c :=
            isTreeDescendant_trans hT hd_w2 (isTreeDescendant_trans hT ⟨1, hy₂⟩ hy₂c)
          exact Or.inr ⟨w₁, x₁, d, hx₁, hy₁, hx₁a, hd_c, hyx₁⟩
        · obtain ⟨d, ⟨hd_par, hd_w1⟩, _⟩ := exists_unique_child_descendant hT h21 (Ne.symm heq)
          have hd_b : IsTreeDescendant hT 0 d.succ b := isTreeDescendant_trans hT hd_w1 hw₁b
          have hneb : w₂ ≠ b := by
            intro h0; have := dist_le_of_isTreeDescendant hT hx₂b
            have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero x₂)
            rw [hx₂, h0] at hstep; omega
          obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hw₂b hneb
          have hdx : d = x₂ := (hu d ⟨hd_par, hd_b⟩).trans (hu x₂ ⟨hx₂, hx₂b⟩).symm
          subst hdx
          have hd_a : IsTreeDescendant hT 0 d.succ a :=
            isTreeDescendant_trans hT hd_w1 (isTreeDescendant_trans hT ⟨1, hx₁⟩ hx₁a)
          exact Or.inr ⟨w₂, d, y₂, hx₂, hy₂, hd_a, hy₂c, hyx₂⟩

lemma isDfsStrictBefore_total {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u v : Fin (m + 1)} (hne : u ≠ v) :
    IsDfsStrictBefore hT u v ∨ IsDfsStrictBefore hT v u := by
  by_cases h1 : IsTreeDescendant hT 0 u v
  · exact Or.inl (Or.inl ⟨hne, h1⟩)
  · by_cases h2 : IsTreeDescendant hT 0 v u
    · exact Or.inr (Or.inl ⟨hne.symm, h2⟩)
    · rcases incomparable_dichotomy hT h1 h2 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- `dfsBurnInv T hT` is always a parking function of length `m` (`IsNatParkingFunction`). -/
theorem isNatParkingFunction_dfsBurnInv {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree) :
    IsNatParkingFunction (dfsBurnInv T hT) := by
  classical
  let rank : Fin (m + 1) → ℕ :=
    fun v ↦ (Finset.univ.filter fun u : Fin (m + 1) ↦ IsDfsStrictBefore hT u v).card
  have hrank_inj : Function.Injective rank := by
    intro u v huv
    by_contra hne
    have hlt_imp : ∀ {a b : Fin (m + 1)}, IsDfsStrictBefore hT a b → rank a < rank b := by
      intro a b hab
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨a, ?_, ?_⟩)
      · intro x hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isDfsStrictBefore_trans hT (Finset.mem_filter.mp hx).2 hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · intro ha
        exact isDfsStrictBefore_asymm hT (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha).2
    rcases isDfsStrictBefore_total hT hne with h | h
    · exact (hlt_imp h).ne huv
    · exact (hlt_imp h).ne huv.symm
  have hrank0 : rank 0 = 0 := by
    have hemp : (Finset.univ.filter fun u : Fin (m + 1) ↦ IsDfsStrictBefore hT u 0) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hu
      rcases hu with ⟨hne, hdesc⟩ | hinc
      · exact hne (isTreeDescendant_antisymm hT hdesc (isTreeDescendant_root hT 0 u))
      · exact (not_descendant_of_isDfsBeforeIncomp hT hinc).2 (isTreeDescendant_root hT 0 u)
    simp [rank, hemp]
  have hrank_pos : ∀ j : Fin m, 1 ≤ rank j.succ := fun j ↦ by
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Or.inl ⟨(Fin.succ_ne_zero j).symm, isTreeDescendant_root hT 0 j.succ⟩
  have hbound : ∀ j : Fin m, dfsBurnInv T hT j < rank j.succ := fun j ↦ by
    dsimp only [dfsBurnInv, rank]
    refine Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset ?_).mpr ⟨hT.rootParent 0 j.succ, ?_, ?_⟩)
    · intro u hu
      rw [mem_dfsWetSet] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hu with ⟨c, hc_par, hc_desc, hcj⟩ | hinc
      · refine Or.inl ⟨?_, isTreeDescendant_trans hT ⟨1, hc_par⟩ hc_desc⟩
        intro heq
        subst heq
        have h1 := dist_le_of_isTreeDescendant hT hc_desc
        have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c)
        rw [hc_par] at hstep; omega
      · exact Or.inr hinc
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨?_, ⟨1, rfl⟩⟩⟩
      intro heq
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
      rw [heq] at hstep; omega
    · rw [mem_dfsWetSet]
      rintro (⟨c, hc_par, hc_desc, hcj⟩ | hinc)
      · have hne : hT.rootParent 0 j.succ ≠ j.succ := by
          intro heq
          have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
          rw [heq] at hstep; omega
        obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT ⟨1, rfl⟩ hne
        have hcj_eq : c = j := (hu c ⟨hc_par, hc_desc⟩).trans (hu j ⟨rfl, ⟨0, rfl⟩⟩).symm
        exact hcj.ne hcj_eq
      · exact (not_descendant_of_isDfsBeforeIncomp hT hinc).1 ⟨1, rfl⟩
  have hrank_lt : ∀ v : Fin (m + 1), rank v < m + 1 := fun v ↦ by
    have hss :
        (Finset.univ.filter fun u : Fin (m + 1) ↦ IsDfsStrictBefore hT u v) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨v, Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hv; exact isDfsStrictBefore_asymm hT hv hv
    have := Finset.card_lt_card hss
    simpa [Fintype.card_fin] using this
  have hrank_bij :
      Function.Bijective (fun v : Fin (m + 1) ↦ (⟨rank v, hrank_lt v⟩ : Fin (m + 1))) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦ hrank_inj (congrArg Fin.val hab), rfl⟩
  intro k hk1 hkm
  have hsub : (Finset.univ.filter fun j : Fin m ↦ rank j.succ ≤ k) ⊆
      Finset.univ.filter fun j : Fin m ↦ dfsBurnInv T hT j < k := fun j hj ↦ by
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := hbound j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hcard : (Finset.univ.filter fun j : Fin m ↦ rank j.succ ≤ k).card = k := by
    calc (Finset.univ.filter fun j : Fin m ↦ rank j.succ ≤ k).card
        = (Finset.range k).card := by
          refine Finset.card_bij (fun j _ ↦ rank j.succ - 1)
            (fun j hj ↦ by
              have hle := (Finset.mem_filter.mp hj).2
              have hpos := hrank_pos j
              exact Finset.mem_range.mpr (by omega))
            (fun j₁ _ j₂ _ h ↦ by
              have hp1 := hrank_pos j₁
              have hp2 := hrank_pos j₂
              exact Fin.succ_injective m (hrank_inj (by omega)))
            (fun t ht ↦ ?_)
          have ht_lt : t < k := Finset.mem_range.mp ht
          obtain ⟨v, hv⟩ := hrank_bij.2 ⟨t + 1, by omega⟩
          have hv_val : rank v = t + 1 := congrArg Fin.val hv
          have hv_ne0 : v ≠ 0 := by intro h0; subst h0; omega
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv_ne0
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩
      _ = k := Finset.card_range k
  calc k = (Finset.univ.filter fun j : Fin m ↦ rank j.succ ≤ k).card := hcard.symm
    _ ≤ (Finset.univ.filter fun j : Fin m ↦ dfsBurnInv T hT j < k).card := Finset.card_le_card hsub

/-- **Perkinson–Yang–Yu Theorem 3 (degree-inversion identity)**: for every tree `T` on
`Fin (m + 1)` rooted at `0`, `∑ j : Fin m, dfsBurnInv T hT j + surfaceInversionCount hT 0 =
m.choose 2`. -/
theorem sum_dfsBurnInv_add_surfaceInversionCount {m : ℕ} (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree) :
    (∑ j : Fin m, dfsBurnInv T hT j) + surfaceInversionCount hT 0 = m.choose 2 := by
  classical
  have hanc_card : ∀ j : Fin m,
      (Finset.univ.filter fun u : Fin (m + 1) ↦ IsAncestralWet hT u j).card =
        (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j).card := by
    intro j
    refine Eq.symm <| Finset.card_bij (fun (c : Fin m) _ ↦ hT.rootParent 0 c.succ)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨c, rfl, (Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2⟩⟩)
      (fun c₁ hc₁ c₂ hc₂ hpar ↦ ?_)
      (fun u hu ↦ by
        rcases (Finset.mem_filter.mp hu).2 with ⟨c, hc_par, hc_desc, hcj⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_desc, hcj⟩, hc_par⟩)
    have h1 := (Finset.mem_filter.mp hc₁).2.1
    have h2 := (Finset.mem_filter.mp hc₂).2.1
    have hpar_desc : IsTreeDescendant hT 0 (hT.rootParent 0 c₁.succ) j.succ :=
      isTreeDescendant_trans hT ⟨1, rfl⟩ h1
    have hne : hT.rootParent 0 c₁.succ ≠ j.succ := by
      intro heq
      have hle := dist_le_of_isTreeDescendant hT h1
      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c₁)
      rw [heq] at hstep; omega
    obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hpar_desc hne
    exact (hu c₁ ⟨rfl, h1⟩).trans (hu c₂ ⟨hpar.symm, h2⟩).symm
  have hinc_card : ∀ j : Fin m,
      (Finset.univ.filter fun u : Fin (m + 1) ↦ IsDfsBeforeIncomp hT u j.succ).card =
        (Finset.univ.filter fun a : Fin m ↦ IsDfsBeforeIncomp hT a.succ j.succ).card := by
    intro j
    refine Eq.symm <| Finset.card_bij (fun (a : Fin m) _ ↦ a.succ)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective m h)
      (fun u hu ↦ ?_)
    have hinc := (Finset.mem_filter.mp hu).2
    have hu0 : u ≠ 0 := fun h0 ↦
      (not_descendant_of_isDfsBeforeIncomp hT (h0 ▸ hinc)).1 (isTreeDescendant_root hT 0 j.succ)
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hu0
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
  have hwet_split : ∀ j : Fin m,
      dfsBurnInv T hT j =
        (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j).card +
        (Finset.univ.filter fun a : Fin m ↦ IsDfsBeforeIncomp hT a.succ j.succ).card := by
    intro j
    rw [← hanc_card j, ← hinc_card j, dfsBurnInv]
    have hdisj : Disjoint
        (Finset.univ.filter fun u : Fin (m + 1) ↦ IsAncestralWet hT u j)
        (Finset.univ.filter fun u : Fin (m + 1) ↦ IsDfsBeforeIncomp hT u j.succ) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨c, hc_par, hc_desc, _⟩
      exact (not_descendant_of_isDfsBeforeIncomp hT (Finset.mem_filter.mp h2).2).1
        (isTreeDescendant_trans hT ⟨1, hc_par⟩ hc_desc)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext u
    simp only [mem_dfsWetSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsurf : surfaceInversionCount hT 0 =
      ∑ j : Fin m,
        (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ j < c).card := by
    rw [surfaceInversionCount_eq_card_filter hT 0
      (fun q : Fin (m + 1) × Fin (m + 1) ↦ IsSurfaceInversion hT 0 q.1 q.2) (fun _ ↦ Iff.rfl)]
    have hcard_prod : (Finset.univ.filter fun q : Fin (m + 1) × Fin (m + 1) ↦
          IsSurfaceInversion hT 0 q.1 q.2).card =
        (Finset.univ.filter fun q : Fin m × Fin m ↦
          IsTreeDescendant hT 0 q.1.succ q.2.succ ∧ q.2 < q.1).card := by
      refine Eq.symm <| Finset.card_bij (fun (q : Fin m × Fin m) _ ↦ (q.1.succ, q.2.succ))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [isSurfaceInversion_def]
          exact ⟨Fin.succ_ne_zero q.1, Fin.succ_ne_zero q.2,
            (Finset.mem_filter.mp hq).2.1, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hq).2.2⟩⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Fin.succ_injective m (congrArg Prod.fst h))
          (Fin.succ_injective m (congrArg Prod.snd h)))
        (fun q hq ↦ ?_)
      rw [Finset.mem_filter] at hq
      rw [isSurfaceInversion_def] at hq
      obtain ⟨h1, h2, hdesc, hlt⟩ := hq.2
      obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr h1
      obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr h2
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext ha hb⟩
      · rwa [ha, hb]
      · exact Fin.succ_lt_succ_iff.mp (by rwa [ha, hb])
    rw [hcard_prod]
    have hsum : (Finset.univ.filter fun q : Fin m × Fin m ↦
          IsTreeDescendant hT 0 q.1.succ q.2.succ ∧ q.2 < q.1).card =
        ∑ j : Fin m, (Finset.univ.filter fun c : Fin m ↦
          IsTreeDescendant hT 0 c.succ j.succ ∧ j < c).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun (q : Fin m × Fin m) _ ↦ (⟨q.2, q.1⟩ : Σ _ : Fin m, Fin m))
        (fun q hq ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (by simpa using congrArg Sigma.snd h)
          (congrArg Sigma.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)
    exact hsum
  -- Combine all three sums over pairs `(a, b) : Fin m × Fin m` with `a ≠ b`:
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun q : Fin m × Fin m ↦
    (q.1 ≠ q.2 ∧ IsTreeDescendant hT 0 q.1.succ q.2.succ) ∨ IsDfsBeforeIncomp hT q.1.succ q.2.succ
  have hS_card : S.card = (∑ j : Fin m, dfsBurnInv T hT j) + surfaceInversionCount hT 0 := by
    simp_rw [hwet_split, Finset.sum_add_distrib, hsurf]
    rw [add_right_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hrow : ∀ j : Fin m,
        (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j).card +
        (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ j < c).card +
        (Finset.univ.filter fun a : Fin m ↦ IsDfsBeforeIncomp hT a.succ j.succ).card =
        (Finset.univ.filter fun a : Fin m ↦
          (a ≠ j ∧ IsTreeDescendant hT 0 a.succ j.succ) ∨
          IsDfsBeforeIncomp hT a.succ j.succ).card := by
      intro j
      have hd1 : Disjoint
          (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j)
          (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ j < c) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hu1 :
          (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ c < j) ∪
          (Finset.univ.filter fun c : Fin m ↦ IsTreeDescendant hT 0 c.succ j.succ ∧ j < c) =
          Finset.univ.filter fun c : Fin m ↦ c ≠ j ∧ IsTreeDescendant hT 0 c.succ j.succ := by
        ext c
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hd, hlt⟩ | ⟨hd, hgt⟩)
          · exact ⟨hlt.ne, hd⟩
          · exact ⟨hgt.ne.symm, hd⟩
        · rintro ⟨hne, hd⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hd, hlt⟩
          · exact Or.inr ⟨hd, hgt⟩
      have hd2 : Disjoint
          (Finset.univ.filter fun c : Fin m ↦ c ≠ j ∧ IsTreeDescendant hT 0 c.succ j.succ)
          (Finset.univ.filter fun a : Fin m ↦ IsDfsBeforeIncomp hT a.succ j.succ) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        exact (not_descendant_of_isDfsBeforeIncomp hT (Finset.mem_filter.mp h2).2).1
          (Finset.mem_filter.mp h1).2.2
      rw [← Finset.card_union_of_disjoint hd1, hu1, ← Finset.card_union_of_disjoint hd2]
      congr 1; ext a; simp [or_comm]
    simp_rw [hrow]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun (q : Fin m × Fin m) _ ↦ (⟨q.2, q.1⟩ : Σ _ : Fin m, Fin m))
      (fun q hq ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (by simpa using congrArg Sigma.snd h) (congrArg Sigma.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)
  -- Partition `{(a, b) : Fin m × Fin m | a ≠ b}` into `S` and `S.image Prod.swap`:
  let Sswap : Finset (Fin m × Fin m) := S.image Prod.swap
  have hdisj_swap : Disjoint S Sswap := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_image.mp h2 with ⟨q', hq', hswap⟩
    have h1' : IsDfsStrictBefore hT q.1.succ q.2.succ := by
      rcases (Finset.mem_filter.mp h1).2 with ⟨hne, hd⟩ | hinc
      · exact Or.inl ⟨fun h ↦ hne (Fin.succ_injective m h), hd⟩
      · exact Or.inr hinc
    have h2' : IsDfsStrictBefore hT q.2.succ q.1.succ := by
      have hq'm := (Finset.mem_filter.mp hq').2
      have hq1 : q'.1 = q.2 := by simpa using congrArg Prod.snd hswap
      have hq2 : q'.2 = q.1 := by simpa using congrArg Prod.fst hswap
      rw [hq1, hq2] at hq'm
      rcases hq'm with ⟨hne, hd⟩ | hinc
      · exact Or.inl ⟨fun h ↦ hne (Fin.succ_injective m h), hd⟩
      · exact Or.inr hinc
    exact isDfsStrictBefore_asymm hT h1' h2'
  have hunion_swap : S ∪ Sswap = Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 ≠ q.2 := by
    ext q
    simp only [Finset.mem_union, Sswap, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (h | ⟨q', hq', hswap⟩)
      · rcases h with ⟨hne, _⟩ | hinc
        · exact hne
        · intro heq; rw [heq] at hinc
          exact (not_descendant_of_isDfsBeforeIncomp hT hinc).1 (isTreeDescendant_refl hT 0 _)
      · have hq1 : q'.1 = q.2 := by simpa using congrArg Prod.snd hswap
        have hq2 : q'.2 = q.1 := by simpa using congrArg Prod.fst hswap
        rw [hq1, hq2] at hq'
        rcases hq' with ⟨hne, _⟩ | hinc
        · exact hne.symm
        · intro heq; rw [heq] at hinc
          exact (not_descendant_of_isDfsBeforeIncomp hT hinc).1 (isTreeDescendant_refl hT 0 _)
    · intro hne
      rcases isDfsStrictBefore_total hT (fun h ↦ hne (Fin.succ_injective m h)) with h | h
      · left
        rcases h with ⟨_, hd⟩ | hinc
        · exact Or.inl ⟨hne, hd⟩
        · exact Or.inr hinc
      · right
        refine ⟨(q.2, q.1), ?_, rfl⟩
        rcases h with ⟨_, hd⟩ | hinc
        · exact Or.inl ⟨hne.symm, hd⟩
        · exact Or.inr hinc
  have hswap_card : Sswap.card = S.card :=
    Finset.card_image_of_injective S Prod.swap_injective
  have hoffdiag : (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 ≠ q.2).card = m * (m - 1) := by
    have hdiag : (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 = q.2).card = m := by
      calc (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 = q.2).card
          = (Finset.univ : Finset (Fin m)).card :=
            Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
              (fun q₁ h₁ q₂ h₂ heq ↦ Prod.ext heq
                ((Finset.mem_filter.mp h₁).2.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2)))
              (fun a _ ↦ ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        _ = m := by simp
    have htot : (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 ≠ q.2).card +
        (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 = q.2).card = m * m := by
      have hdisj : Disjoint
          (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 ≠ q.2)
          (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 = q.2) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 ≠ q.2) ∪
          (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 = q.2) = Finset.univ := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ne_or_eq q.1 q.2
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    rw [hdiag] at htot
    cases m with
    | zero => simp
    | succ m' =>
      have hmul : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by ring
      have hsub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
      rw [hsub]
      omega
  have h2S : 2 * S.card = m * (m - 1) := by
    have h1 := Finset.card_union_of_disjoint hdisj_swap
    rw [hunion_swap, hoffdiag, hswap_card] at h1
    omega
  rw [← hS_card, Nat.choose_two_right]
  omega

end TreeDfsOrder

end Papers.arxiv_1806_04289
