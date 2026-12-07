module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Estrada-Moreno, "On the
   $k$-partition dimension of graphs", arXiv:1805.04966, https://arxiv.org/abs/1805.04966.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_04966.TreePartitionParts

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Improved Upper Bound on the $k$-Partition Dimension of Trees

This module completes the proof of the improved tree upper bound
$\mathrm{pd}_k(T) \le k\kappa + \mathcal{I}_k(T) + 1$ for $1 \le k \le \varsigma(T)$ and derives
the corollaries at $k = 2$ and $k = 3$ from Section 4.1 of `arXiv:1805.04966`
(`arXiv:1805.04966v2`), re-exporting `TreeImprovedExcess` and `TreePartitionParts`.

## Main declarations

* `Papers.arxiv_1805_04966.kPartitionDim_tree_le_improved`
* `Papers.arxiv_1805_04966.kPartitionDim_tree_two_le`,
  `Papers.arxiv_1805_04966.kPartitionDim_tree_three_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v2`, Section 4.1):
* Theorem 26 (`main.tex:554-617`): `kPartitionDim_tree_le_improved`.
* Corollaries 27 and 28 (`main.tex:619-631`):
  `kPartitionDim_tree_two_le`, `kPartitionDim_tree_three_le`.

## Formalization notes

The statement of Theorem 26 (`main.tex:554-558`) and its constructed partition
$\Pi$ (`main.tex:587-607`) hold without modification; two intermediate sub-claims in the case
analysis require choosing the distinguishing exterior major vertex more carefully (see
`Papers/arxiv_1805_04966/README.md`, `## Formalization Notes`, and counterexamples in
`Papers/arxiv_1805_04966/Fig3Tree.lean`):
* In Case 2 (`main.tex:612`), if $w_i \in \mathcal{M}(T)$ distinguishes $x \in A_{ij}^l$ and
  $y \in A_{i'j'}^{l'}$ ($i \ne i'$), $A_{i1} \cup A_{i2}$ need not distinguish $x, y$ when
  $d(w_i, y) < d(w_i, x)$; our proof chooses whichever of $w_i, w_{i'}$ is strictly closer to its
  own branch vertex.
* In Case 3 (`main.tex:613`), when $y \in C$ and $|C| \ge 2$, there need not exist
  $w_j \in \mathcal{M}(T) \setminus \{w_i\}$ with $y$ on the $w_j$--$w_i$ path (for instance when
  $y$ lies on a degree-$\ge 3$ interior branch of terminal degree $1$); our proof uses
  `exists_other_exteriorMajor_of_ter_eq_two` when $y = w_i$ with $\mathrm{ter}(w_i) = 2$, and
  `exists_child_exteriorMajor_of_notMem_branches` when $y \ne w_i$ and $d(w_i, y) \le d(w_i, x)$.
-/

public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

section TreeUpperBoundTheorem

variable {V : Type*}

/-! ### 1. Terminal-Vertex Enumeration and Branch Capacities -/

private noncomputable def extMajFin [Finite V] (T : SimpleGraph V) [T.LocallyFinite] : Finset V :=
  (Set.toFinite (exteriorMajorSet T)).toFinset

private lemma mem_extMajFin [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {w : V} :
    w ∈ extMajFin T ↔ w ∈ exteriorMajorSet T :=
  Set.Finite.mem_toFinset _

private lemma card_extMajFin [Finite V] (T : SimpleGraph V) [T.LocallyFinite] :
    (exteriorMajorSet T).ncard = (extMajFin T).card := by
  have hcoe : (extMajFin T : Set V) = exteriorMajorSet T := Set.Finite.coe_toFinset _
  rw [← hcoe, Set.ncard_coe_finset]

private noncomputable def termFinset [Finite V] (T : SimpleGraph V) [T.LocallyFinite] (w : V) :
    Finset V :=
  (Set.toFinite (terminalVertices T w)).toFinset

private lemma card_termFinset [Finite V] (T : SimpleGraph V) [T.LocallyFinite] (w : V) :
    (termFinset T w).card = terminalDegree T w := by
  have hcoe : (termFinset T w : Set V) = terminalVertices T w := Set.Finite.coe_toFinset _
  rw [terminalDegree_def, ← hcoe, Set.ncard_coe_finset]

private noncomputable def minTermChoice [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (w : extMajFin T) : V :=
  Classical.choose (exists_mem_terminalVertices_dist_eq_minTerminalDist
    (G := T) (w := w.1) (by have := (mem_extMajFin.mp w.2).2; omega))

private lemma minTermChoice_spec [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (w : extMajFin T) :
    minTermChoice T w ∈ terminalVertices T w.1 ∧
      T.dist (minTermChoice T w) w.1 = minTerminalDist T w.1 :=
  Classical.choose_spec (exists_mem_terminalVertices_dist_eq_minTerminalDist
    (G := T) (w := w.1) (by have := (mem_extMajFin.mp w.2).2; omega))

private noncomputable def termRestFinset [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (w : extMajFin T) : Finset V :=
  @Finset.erase V (Classical.decEq V) (termFinset T w.1) (minTermChoice T w)

private lemma mem_termRestFinset [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    {w : extMajFin T} {v : V} :
    v ∈ termRestFinset T w ↔ v ≠ minTermChoice T w ∧ v ∈ terminalVertices T w.1 := by
  let _ : DecidableEq V := Classical.decEq V
  change v ∈ (termFinset T w.1).erase (minTermChoice T w) ↔ _
  rw [Finset.mem_erase, termFinset, Set.Finite.mem_toFinset]

private lemma card_termRestFinset [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (w : extMajFin T) : (termRestFinset T w).card = terminalDegree T w.1 - 1 := by
  let _ : DecidableEq V := Classical.decEq V
  change ((termFinset T w.1).erase (minTermChoice T w)).card = _
  have hu₀ : minTermChoice T w ∈ termFinset T w.1 :=
    (Set.Finite.mem_toFinset _).mpr (minTermChoice_spec T w).1
  rw [Finset.card_erase_of_mem hu₀, card_termFinset]

private noncomputable def termEnum [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (w : extMajFin T) (j : Fin (terminalDegree T w.1)) : V :=
  if hj : j.val = 0 then minTermChoice T w
  else ((termRestFinset T w).equivFin.symm
    ⟨j.val - 1, by rw [card_termRestFinset]; omega⟩).1

private lemma termEnum_mem [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (w : extMajFin T) (j : Fin (terminalDegree T w.1)) :
    termEnum T w j ∈ terminalVertices T w.1 := by
  unfold termEnum
  split_ifs with hj
  · exact (minTermChoice_spec T w).1
  · exact (mem_termRestFinset.mp ((termRestFinset T w).equivFin.symm _).2).2

private lemma termEnum_zero_dist [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (w : extMajFin T) (h0 : 0 < terminalDegree T w.1) :
    T.dist w.1 (termEnum T w ⟨0, h0⟩) = minTerminalDist T w.1 := by
  unfold termEnum
  simp only [↓reduceDIte]
  rw [SimpleGraph.dist_comm, (minTermChoice_spec T w).2]

private lemma termEnum_injective [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (w : extMajFin T) : Function.Injective (termEnum T w) := by
  intro j₁ j₂ heq
  unfold termEnum at heq
  split_ifs at heq with h1 h2 h2
  · exact Fin.ext (h1.trans h2.symm)
  · have hp := ((termRestFinset T w).equivFin.symm
      ⟨j₂.val - 1, by rw [card_termRestFinset]; omega⟩).2
    exact absurd heq.symm (mem_termRestFinset.mp hp).1
  · have hp := ((termRestFinset T w).equivFin.symm
      ⟨j₁.val - 1, by rw [card_termRestFinset]; omega⟩).2
    exact absurd heq (mem_termRestFinset.mp hp).1
  · have hinj := (termRestFinset T w).equivFin.symm.injective (Subtype.ext heq)
    have hval : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val hinj
    exact Fin.ext (by omega)

private lemma termEnum_surjective [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (w : extMajFin T) {v : V} (hv : v ∈ terminalVertices T w.1) :
    ∃ j : Fin (terminalDegree T w.1), termEnum T w j = v := by
  by_cases hv0 : v = minTermChoice T w
  · subst hv0
    refine ⟨⟨0, by have := (mem_extMajFin.mp w.2).2; omega⟩, ?_⟩
    simp [termEnum]
  · have hmem : v ∈ termRestFinset T w := mem_termRestFinset.mpr ⟨hv0, hv⟩
    let idx := (termRestFinset T w).equivFin ⟨v, hmem⟩
    have hcard := card_termRestFinset T w
    refine ⟨⟨idx.val + 1, by omega⟩, ?_⟩
    unfold termEnum
    simp [idx]

private noncomputable def branchHeadCap (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V) :
    ℕ :=
  min (minTerminalDist T w) (k / 2)

private noncomputable def branchCap (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V)
    (j : ℕ) : ℕ :=
  if j = 0 then branchHeadCap T k w else branchTailCount T k w

private lemma branchHeadCap_add_tail (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V) :
    branchHeadCap T k w + branchTailCount T k w = k := by
  rw [branchTailCount_eq_sub_min, branchHeadCap]
  have hm_le : min (minTerminalDist T w) (k / 2) ≤ k :=
    (min_le_right _ _).trans (Nat.div_le_self k 2)
  omega

private lemma branchHeadCap_le_tail (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V) :
    branchHeadCap T k w ≤ branchTailCount T k w := by
  rw [branchTailCount_eq_sub_min, branchHeadCap]
  have hm_le : min (minTerminalDist T w) (k / 2) ≤ k / 2 := min_le_right _ _
  omega

private lemma branchHeadCap_pos [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (hk2 : 2 ≤ k) (w : extMajFin T) : 1 ≤ branchHeadCap T k w.1 := by
  have := one_le_minTerminalDist_of_mem (mem_extMajFin.mp w.2)
  exact le_min this (by omega)

private lemma branchCap_pos [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (hk2 : 2 ≤ k) (w : extMajFin T) (j : ℕ) : 1 ≤ branchCap T k w.1 j := by
  unfold branchCap
  split_ifs
  · exact branchHeadCap_pos hk2 w
  · exact (branchHeadCap_pos hk2 w).trans (branchHeadCap_le_tail T k w.1)

private lemma branchCap_le_dist [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (hkv : k ≤ globalVarsigma T) (w : extMajFin T) (j : Fin (terminalDegree T w.1)) :
    branchCap T k w.1 j.val ≤ T.dist w.1 (termEnum T w j) := by
  have hw_ext := mem_extMajFin.mp w.2
  unfold branchCap
  split_ifs with hj
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0, termEnum_zero_dist w (by omega)]
    exact min_le_left _ _
  · have hle_u := minTerminalDist_le_dist (termEnum_mem w j)
    rw [SimpleGraph.dist_comm (G := T) (u := termEnum T w j) (v := w.1)] at hle_u
    by_cases hl : minTerminalDist T w.1 ≤ k / 2
    · rw [branchTailCount_eq_sub_min, min_eq_left hl]
      have h0 : 0 < terminalDegree T w.1 := by have := hw_ext.2; omega
      have hne : termEnum T w ⟨0, h0⟩ ≠ termEnum T w j := fun h ↦ hj (by
        have := congrArg Fin.val (termEnum_injective w h); simp at this; exact this.symm)
      have hvar := (globalVarsigma_le_localVarsigma hw_ext).trans
        (localVarsigma_le_add_dist (termEnum_mem w ⟨0, h0⟩) (termEnum_mem w j) hne)
      rw [SimpleGraph.dist_comm (G := T) (u := termEnum T w ⟨0, h0⟩) (v := w.1),
        termEnum_zero_dist w h0] at hvar
      omega
    · rw [branchTailCount_eq_sub_min, min_eq_right (le_of_not_ge hl)]
      omega

private lemma branchHeadCap_le_dist [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (hkv : k ≤ globalVarsigma T) (w : extMajFin T) (h0 : 0 < terminalDegree T w.1) :
    branchHeadCap T k w.1 ≤ T.dist w.1 (termEnum T w ⟨0, h0⟩) :=
  branchCap_le_dist hkv w ⟨0, h0⟩

private lemma branchTailCount_le_dist [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (hkv : k ≤ globalVarsigma T) (w : extMajFin T) (j : Fin (terminalDegree T w.1))
    (hj : j.val ≠ 0) : branchTailCount T k w.1 ≤ T.dist w.1 (termEnum T w j) := by
  have h := branchCap_le_dist hkv w j
  simpa [branchCap, hj] using h

/-! ### 2. Improved Tree Partition Construction and Cardinality -/

private noncomputable def excessSup [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (k : ℕ) (j : ℕ) : ℕ :=
  ((extMajFin T).filter fun w ↦ j ≤ terminalDegree T w).sup (branchTailCount T k)

private inductive PartIdx [Finite V] (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) : Type _
  | head (w : extMajFin T) (l : Fin (branchHeadCap T k w.1))
  | tail1 (w : extMajFin T) (l : Fin (branchTailCount T k w.1))
  | excess (j : {j : ℕ // j ∈ Finset.Icc 3 (maxTerminalDegree T)}) (l : Fin (excessSup T k j.1))
  | core

private noncomputable def partIdxEquiv [Finite V] (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) :
    PartIdx T k ≃
      (Σ w : extMajFin T, Fin (branchHeadCap T k w.1)) ⊕
      (Σ w : extMajFin T, Fin (branchTailCount T k w.1)) ⊕
      (Σ j : {j : ℕ // j ∈ Finset.Icc 3 (maxTerminalDegree T)}, Fin (excessSup T k j.1)) ⊕
      Unit where
  toFun
    | .head w l => .inl ⟨w, l⟩
    | .tail1 w l => .inr (.inl ⟨w, l⟩)
    | .excess j l => .inr (.inr (.inl ⟨j, l⟩))
    | .core => .inr (.inr (.inr ()))
  invFun
    | .inl ⟨w, l⟩ => .head w l
    | .inr (.inl ⟨w, l⟩) => .tail1 w l
    | .inr (.inr (.inl ⟨j, l⟩)) => .excess j l
    | .inr (.inr (.inr ())) => .core
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩) <;> rfl

private noncomputable def partIdxFinset [Finite V] (T : SimpleGraph V) [T.LocallyFinite]
    (k : ℕ) : Finset (PartIdx T k) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let inst : Fintype (PartIdx T k) := Fintype.ofEquiv _ (partIdxEquiv T k).symm
  exact @Finset.univ (PartIdx T k) inst

private lemma mem_partIdxFinset [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (i : PartIdx T k) : i ∈ partIdxFinset T k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let inst : Fintype (PartIdx T k) := Fintype.ofEquiv _ (partIdxEquiv T k).symm
  exact @Finset.mem_univ (PartIdx T k) inst i

private def corePart [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) : Set V :=
  {x : V | ∀ (w : extMajFin T) (j : Fin (terminalDegree T w.1)),
    x ∉ treeBranch hT w.1 (termEnum T w j)}

private lemma not_mem_corePart_iff [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {x : V} :
    x ∉ corePart hT ↔ ∃ (w : extMajFin T) (j : Fin (terminalDegree T w.1)),
      x ∈ treeBranch hT w.1 (termEnum T w j) := by
  simp [corePart]

private lemma exteriorMajor_mem_corePart [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : V} (hw : w ∈ exteriorMajorSet T) : w ∈ corePart hT :=
  fun w' j' ↦ notMem_treeBranch_of_isMajorVertex hT (termEnum_mem w' j') hw.1

private noncomputable def treePart [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (k : ℕ) : PartIdx T k → Set V
  | .head w l =>
      partPiece hT w.1 (termEnum T w ⟨0, by have := (mem_extMajFin.mp w.2).2; omega⟩)
        (branchHeadCap T k w.1) l.val
  | .tail1 w l =>
      partPiece hT w.1 (termEnum T w ⟨1, (mem_extMajFin.mp w.2).2⟩)
        (branchTailCount T k w.1) l.val
  | .excess j l =>
      ⋃ (w : extMajFin T) (hw : j.1 ≤ terminalDegree T w.1) (_ : l.val < branchTailCount T k w.1),
        partPiece hT w.1
          (termEnum T w ⟨j.1 - 1, by have := (Finset.mem_Icc.mp j.2).1; omega⟩)
          (branchTailCount T k w.1) l.val
  | .core => corePart hT

private lemma treePart_nonempty [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    (i : PartIdx T k) : (treePart hT k i).Nonempty := by
  rcases i with ⟨w, l⟩ | ⟨w, l⟩ | ⟨j, l⟩ | _
  · have h0 : 0 < terminalDegree T w.1 := by have := (mem_extMajFin.mp w.2).2; omega
    exact partPiece_nonempty hT l.2 (branchHeadCap_le_dist hkv w h0)
  · have h1 : 1 < terminalDegree T w.1 := (mem_extMajFin.mp w.2).2
    exact partPiece_nonempty hT l.2 (branchTailCount_le_dist hkv w ⟨1, h1⟩ (by simp))
  · have hlt_sup : l.val < ((extMajFin T).filter fun w ↦ j.1 ≤ terminalDegree T w).sup
        (branchTailCount T k) := l.2
    have hne_flt : ((extMajFin T).filter fun w ↦ j.1 ≤ terminalDegree T w).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty, Nat.bot_eq_zero] at hlt_sup
      omega
    obtain ⟨w₀, hw₀, hsup⟩ := Finset.exists_mem_eq_sup
      ((extMajFin T).filter fun w ↦ j.1 ≤ terminalDegree T w) hne_flt (branchTailCount T k)
    rw [Finset.mem_filter] at hw₀
    let w₀M : extMajFin T := ⟨w₀, hw₀.1⟩
    have hl_b : l.val < branchTailCount T k w₀M.1 := by
      change l.val < branchTailCount T k w₀; omega
    have hj3 : 3 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
    have hj_sub : j.1 - 1 < terminalDegree T w₀M.1 := by
      change j.1 - 1 < terminalDegree T w₀; omega
    obtain ⟨v, hv⟩ := partPiece_nonempty hT hl_b
      (branchTailCount_le_dist hkv w₀M ⟨j.1 - 1, hj_sub⟩ (by simp; omega))
    exact ⟨v, Set.mem_iUnion.mpr ⟨w₀M, Set.mem_iUnion.mpr ⟨hw₀.2, Set.mem_iUnion.mpr
      ⟨hl_b, hv⟩⟩⟩⟩
  · obtain ⟨w₀, hw₀⟩ := hM
    exact ⟨w₀, exteriorMajor_mem_corePart hT hw₀⟩

private lemma partPiece_disjoint_general [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w₁ w₂ : extMajFin T}
    {j₁ : Fin (terminalDegree T w₁.1)} {j₂ : Fin (terminalDegree T w₂.1)}
    {cap₁ cap₂ l₁ l₂ : ℕ}
    (hcap₁ : cap₁ ≤ T.dist w₁.1 (termEnum T w₁ j₁))
    (hcap₂ : cap₂ ≤ T.dist w₂.1 (termEnum T w₂ j₂))
    (hl₁ : l₁ < cap₁) (hl₂ : l₂ < cap₂)
    (hne : w₁ ≠ w₂ ∨ j₁.val ≠ j₂.val ∨ (cap₁ = cap₂ ∧ l₁ ≠ l₂)) :
    Disjoint (partPiece hT w₁.1 (termEnum T w₁ j₁) cap₁ l₁)
      (partPiece hT w₂.1 (termEnum T w₂ j₂) cap₂ l₂) := by
  by_cases hw : w₁ = w₂
  · subst hw
    by_cases hj : j₁.val = j₂.val
    · have hj' : j₁ = j₂ := Fin.ext hj
      subst hj'
      rcases hne with hw | hj' | ⟨rfl, hl⟩
      · exact absurd rfl hw
      · exact absurd rfl hj'
      · exact partPiece_disjoint_of_ne hT hl₁ hl₂ hcap₁ hl
    · refine Disjoint.mono (partPiece_subset hT hcap₁) (partPiece_subset hT hcap₂) ?_
      exact disjoint_treeBranch hT (termEnum_mem w₁ j₁) (termEnum_mem w₁ j₂)
        (Or.inr fun h ↦ hj (congrArg Fin.val (termEnum_injective w₁ h)))
  · refine Disjoint.mono (partPiece_subset hT hcap₁) (partPiece_subset hT hcap₂) ?_
    exact disjoint_treeBranch hT (termEnum_mem w₁ j₁) (termEnum_mem w₂ j₂)
      (Or.inl fun h ↦ hw (Subtype.ext h))

private lemma partPiece_disjoint_corePart [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : extMajFin T} {j : Fin (terminalDegree T w.1)} {cap l : ℕ}
    (hcap : cap ≤ T.dist w.1 (termEnum T w j)) :
    Disjoint (partPiece hT w.1 (termEnum T w j) cap l) (corePart hT) := by
  rw [Set.disjoint_left]
  intro z hz hzC
  exact hzC w j (partPiece_subset hT hcap hz)

private lemma treePart_disjoint [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    {i₁ i₂ : PartIdx T k} (hne : i₁ ≠ i₂) :
    Disjoint (treePart hT k i₁) (treePart hT k i₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases i₁ with ⟨w₁, l₁⟩ | ⟨w₁, l₁⟩ | ⟨j₁, l₁⟩ | _ <;>
    rcases i₂ with ⟨w₂, l₂⟩ | ⟨w₂, l₂⟩ | ⟨j₂, l₂⟩ | _
  · have h0₁ : 0 < terminalDegree T w₁.1 := by have := (mem_extMajFin.mp w₁.2).2; omega
    have h0₂ : 0 < terminalDegree T w₂.1 := by have := (mem_extMajFin.mp w₂.2).2; omega
    have hne' : w₁ ≠ w₂ ∨ (branchHeadCap T k w₁.1 = branchHeadCap T k w₂.1 ∧ l₁.val ≠ l₂.val) := by
      by_cases hw : w₁ = w₂
      · subst hw
        refine Or.inr ⟨rfl, fun hll ↦ hne (congrArg (PartIdx.head w₁) (Fin.ext hll))⟩
      · exact Or.inl hw
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchHeadCap_le_dist hkv w₁ h0₁) (branchHeadCap_le_dist hkv w₂ h0₂) l₁.2 l₂.2
      (hne'.imp_right Or.inr)) hx₁ hx₂
  · have h0₁ : 0 < terminalDegree T w₁.1 := by have := (mem_extMajFin.mp w₁.2).2; omega
    have h1₂ : 1 < terminalDegree T w₂.1 := (mem_extMajFin.mp w₂.2).2
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchHeadCap_le_dist hkv w₁ h0₁) (branchTailCount_le_dist hkv w₂ ⟨1, h1₂⟩ (by simp))
      l₁.2 l₂.2 (Or.inr (Or.inl (by simp)))) hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₂
    obtain ⟨w₂, hw₂, hl₂, hx₂⟩ := hx₂
    have h0₁ : 0 < terminalDegree T w₁.1 := by have := (mem_extMajFin.mp w₁.2).2; omega
    have hj2 : 3 ≤ j₂.1 := (Finset.mem_Icc.mp j₂.2).1
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchHeadCap_le_dist hkv w₁ h0₁)
      (branchTailCount_le_dist hkv w₂ ⟨j₂.1 - 1, by omega⟩ (by simp; omega))
      l₁.2 hl₂ (Or.inr (Or.inl (by simp; omega)))) hx₁ hx₂
  · have h0₁ : 0 < terminalDegree T w₁.1 := by have := (mem_extMajFin.mp w₁.2).2; omega
    exact Set.disjoint_left.mp
      (partPiece_disjoint_corePart hT (branchHeadCap_le_dist hkv w₁ h0₁)) hx₁ hx₂
  · have h1₁ : 1 < terminalDegree T w₁.1 := (mem_extMajFin.mp w₁.2).2
    have h0₂ : 0 < terminalDegree T w₂.1 := by have := (mem_extMajFin.mp w₂.2).2; omega
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchTailCount_le_dist hkv w₁ ⟨1, h1₁⟩ (by simp)) (branchHeadCap_le_dist hkv w₂ h0₂)
      l₁.2 l₂.2 (Or.inr (Or.inl (by simp)))) hx₁ hx₂
  · have h1₁ : 1 < terminalDegree T w₁.1 := (mem_extMajFin.mp w₁.2).2
    have h1₂ : 1 < terminalDegree T w₂.1 := (mem_extMajFin.mp w₂.2).2
    have hne' : w₁ ≠ w₂ ∨ (branchTailCount T k w₁.1 = branchTailCount T k w₂.1 ∧
        l₁.val ≠ l₂.val) := by
      by_cases hw : w₁ = w₂
      · subst hw
        refine Or.inr ⟨rfl, fun hll ↦ hne (congrArg (PartIdx.tail1 w₁) (Fin.ext hll))⟩
      · exact Or.inl hw
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchTailCount_le_dist hkv w₁ ⟨1, h1₁⟩ (by simp))
      (branchTailCount_le_dist hkv w₂ ⟨1, h1₂⟩ (by simp))
      l₁.2 l₂.2 (hne'.imp_right Or.inr)) hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₂
    obtain ⟨w₂, hw₂, hl₂, hx₂⟩ := hx₂
    have h1₁ : 1 < terminalDegree T w₁.1 := (mem_extMajFin.mp w₁.2).2
    have hj2 : 3 ≤ j₂.1 := (Finset.mem_Icc.mp j₂.2).1
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchTailCount_le_dist hkv w₁ ⟨1, h1₁⟩ (by simp))
      (branchTailCount_le_dist hkv w₂ ⟨j₂.1 - 1, by omega⟩ (by simp; omega))
      l₁.2 hl₂ (Or.inr (Or.inl (by simp; omega)))) hx₁ hx₂
  · have h1₁ : 1 < terminalDegree T w₁.1 := (mem_extMajFin.mp w₁.2).2
    exact Set.disjoint_left.mp (partPiece_disjoint_corePart hT
      (branchTailCount_le_dist hkv w₁ ⟨1, h1₁⟩ (by simp))) hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₁
    obtain ⟨w₁, hw₁, hl₁, hx₁⟩ := hx₁
    have hj1 : 3 ≤ j₁.1 := (Finset.mem_Icc.mp j₁.2).1
    have h0₂ : 0 < terminalDegree T w₂.1 := by have := (mem_extMajFin.mp w₂.2).2; omega
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchTailCount_le_dist hkv w₁ ⟨j₁.1 - 1, by omega⟩ (by simp; omega))
      (branchHeadCap_le_dist hkv w₂ h0₂)
      hl₁ l₂.2 (Or.inr (Or.inl (by simp; omega)))) hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₁
    obtain ⟨w₁, hw₁, hl₁, hx₁⟩ := hx₁
    have hj1 : 3 ≤ j₁.1 := (Finset.mem_Icc.mp j₁.2).1
    have h1₂ : 1 < terminalDegree T w₂.1 := (mem_extMajFin.mp w₂.2).2
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchTailCount_le_dist hkv w₁ ⟨j₁.1 - 1, by omega⟩ (by simp; omega))
      (branchTailCount_le_dist hkv w₂ ⟨1, h1₂⟩ (by simp))
      hl₁ l₂.2 (Or.inr (Or.inl (by simp; omega)))) hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₁ hx₂
    obtain ⟨w₁, hw₁, hl₁, hx₁⟩ := hx₁
    obtain ⟨w₂, hw₂, hl₂, hx₂⟩ := hx₂
    have hj1 : 3 ≤ j₁.1 := (Finset.mem_Icc.mp j₁.2).1
    have hj2 : 3 ≤ j₂.1 := (Finset.mem_Icc.mp j₂.2).1
    have hne' : w₁ ≠ w₂ ∨ (j₁.1 - 1) ≠ (j₂.1 - 1) ∨
        (branchTailCount T k w₁.1 = branchTailCount T k w₂.1 ∧ l₁.val ≠ l₂.val) := by
      by_cases hw : w₁ = w₂
      · subst hw
        by_cases hjj : j₁.1 = j₂.1
        · have hj_eq : j₁ = j₂ := Subtype.ext hjj
          subst hj_eq
          refine Or.inr (Or.inr ⟨rfl, fun hll ↦ hne (congrArg (PartIdx.excess j₁) (Fin.ext hll))⟩)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl hw
    exact Set.disjoint_left.mp (partPiece_disjoint_general hT
      (branchTailCount_le_dist hkv w₁ ⟨j₁.1 - 1, by omega⟩ (by simp; omega))
      (branchTailCount_le_dist hkv w₂ ⟨j₂.1 - 1, by omega⟩ (by simp; omega))
      hl₁ hl₂ hne') hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₁
    obtain ⟨w₁, hw₁, _, hx₁⟩ := hx₁
    have hj1 : 3 ≤ j₁.1 := (Finset.mem_Icc.mp j₁.2).1
    exact Set.disjoint_left.mp (partPiece_disjoint_corePart hT
      (branchTailCount_le_dist hkv w₁ ⟨j₁.1 - 1, by omega⟩ (by simp; omega))) hx₁ hx₂
  · have h0₂ : 0 < terminalDegree T w₂.1 := by have := (mem_extMajFin.mp w₂.2).2; omega
    exact Set.disjoint_right.mp
      (partPiece_disjoint_corePart hT (branchHeadCap_le_dist hkv w₂ h0₂)) hx₁ hx₂
  · have h1₂ : 1 < terminalDegree T w₂.1 := (mem_extMajFin.mp w₂.2).2
    exact Set.disjoint_right.mp (partPiece_disjoint_corePart hT
      (branchTailCount_le_dist hkv w₂ ⟨1, h1₂⟩ (by simp))) hx₁ hx₂
  · simp only [treePart, Set.mem_iUnion] at hx₂
    obtain ⟨w₂, hw₂, _, hx₂⟩ := hx₂
    have hj2 : 3 ≤ j₂.1 := (Finset.mem_Icc.mp j₂.2).1
    exact Set.disjoint_right.mp (partPiece_disjoint_corePart hT
      (branchTailCount_le_dist hkv w₂ ⟨j₂.1 - 1, by omega⟩ (by simp; omega))) hx₁ hx₂
  · exact absurd rfl hne

private lemma treePart_injective [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T) :
    Function.Injective (treePart hT k) := by
  intro i₁ i₂ heq
  by_contra hne
  obtain ⟨x, hx⟩ := treePart_nonempty hT hM hkv i₁
  exact Set.disjoint_left.mp (treePart_disjoint hT hkv hne) hx (heq ▸ hx)

private noncomputable def treePartFinset [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (k : ℕ) : Finset (Set V) := by
  classical
  exact (partIdxFinset T k).image (treePart hT k)

private lemma mem_treePartFinset_of_idx [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (k : ℕ) (i : PartIdx T k) :
    treePart hT k i ∈ treePartFinset hT k := by
  classical
  unfold treePartFinset
  exact Finset.mem_image_of_mem _ (mem_partIdxFinset i)

private lemma mem_treePartFinset_iff [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (k : ℕ) {Q : Set V} :
    Q ∈ treePartFinset hT k ↔ ∃ i : PartIdx T k, treePart hT k i = Q := by
  classical
  unfold treePartFinset
  rw [Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, mem_partIdxFinset i, hi⟩⟩

private lemma exists_mem_treePart [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {k : ℕ} (hk2 : 2 ≤ k) (hkv : k ≤ globalVarsigma T) (x : V) :
    ∃ i : PartIdx T k, x ∈ treePart hT k i := by
  by_cases hC : x ∈ corePart hT
  · exact ⟨.core, hC⟩
  · obtain ⟨w, j, hx⟩ := (not_mem_corePart_iff hT).mp hC
    obtain ⟨l, hl, hxl⟩ := exists_mem_partPiece_of_mem_treeBranch hT
      (branchCap_pos hk2 w j.val) (branchCap_le_dist hkv w j) hx
    unfold branchCap at hl hxl
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · simp only [hj0, ↓reduceIte] at hl hxl
      have hj' : j = ⟨0, by have := (mem_extMajFin.mp w.2).2; omega⟩ := Fin.ext hj0
      refine ⟨.head w ⟨l, hl⟩, ?_⟩
      dsimp only [treePart]
      rwa [← hj']
    · simp only [hj0, ↓reduceIte] at hl hxl
      by_cases hj1 : j.val = 1
      · have hj' : j = ⟨1, (mem_extMajFin.mp w.2).2⟩ := Fin.ext hj1
        refine ⟨.tail1 w ⟨l, hl⟩, ?_⟩
        dsimp only [treePart]
        rwa [← hj']
      · have hw_tau : terminalDegree T w.1 ≤ maxTerminalDegree T :=
          terminalDegree_le_maxTerminalDegree (mem_extMajFin.mp w.2)
        have hjIcc : j.val + 1 ∈ Finset.Icc 3 (maxTerminalDegree T) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hl_L : l < excessSup T k (j.val + 1) := hl.trans_le (Finset.le_sup
          (Finset.mem_filter.mpr ⟨w.2, by omega⟩))
        refine ⟨.excess ⟨j.val + 1, hjIcc⟩ ⟨l, hl_L⟩, ?_⟩
        dsimp only [treePart]
        refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨Nat.succ_le_of_lt j.2,
          Set.mem_iUnion.mpr ⟨hl, ?_⟩⟩⟩
        have hj' : j = ⟨j.val + 1 - 1, by omega⟩ := Fin.ext (by simp)
        rwa [← hj']

private lemma treePartFinset_isPartition [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hk2 : 2 ≤ k)
    (hkv : k ≤ globalVarsigma T) :
    Setoid.IsPartition (treePartFinset hT k : Set (Set V)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro hempty
    obtain ⟨i, hi⟩ := (mem_treePartFinset_iff hT k).mp hempty
    obtain ⟨z, hz⟩ := treePart_nonempty hT hM hkv i
    rw [hi] at hz; exact hz
  · obtain ⟨i, hi⟩ := exists_mem_treePart hT hk2 hkv x
    refine ⟨treePart hT k i, ⟨Finset.mem_coe.mpr (mem_treePartFinset_of_idx hT k i), hi⟩,
      fun Q ⟨hQP, hxQ⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (mem_treePartFinset_iff hT k).mp (Finset.mem_coe.mp hQP)
    by_cases hij : j = i
    · subst hij; rfl
    · exact False.elim (Set.disjoint_left.mp (treePart_disjoint hT hkv hij) hxQ hi)

private lemma treePartFinset_card_le [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) (k : ℕ) :
    (treePartFinset hT k).card ≤ k * (extMajFin T).card + treeImprovedExcess T k + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard_idx :
      (partIdxFinset T k).card = k * (extMajFin T).card + treeImprovedExcess T k + 1 := by
    let inst : Fintype (PartIdx T k) := Fintype.ofEquiv _ (partIdxEquiv T k).symm
    have huniv : partIdxFinset T k = @Finset.univ (PartIdx T k) inst := by
      ext x; exact ⟨fun _ ↦ @Finset.mem_univ _ inst x, fun _ ↦ mem_partIdxFinset x⟩
    rw [huniv, @Finset.card_univ _ inst, @Fintype.card_congr _ _ inst _ (partIdxEquiv T k)]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_sigma, Fintype.card_sigma, Fintype.card_unit]
    simp only [Fintype.card_fin]
    have hsum_ab :
        (∑ w : extMajFin T, branchHeadCap T k w.1) +
          (∑ w : extMajFin T, branchTailCount T k w.1) = k * (extMajFin T).card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun w _ ↦ branchHeadCap_add_tail T k w.1,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
    have hsum_L :
        (∑ j : {j : ℕ // j ∈ Finset.Icc 3 (maxTerminalDegree T)}, excessSup T k j.1) =
          treeImprovedExcess T k := by
      rw [treeImprovedExcess_eq_sum_sup hM k]
      exact Finset.sum_coe_sort (Finset.Icc 3 (maxTerminalDegree T)) (excessSup T k)
    omega
  unfold treePartFinset
  exact Finset.card_image_le.trans_eq hcard_idx

/-! ### 3. Branch Indexing and Separation Helpers -/

private lemma mkFromIdx [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    {x y : V} (S : Finset (PartIdx T k)) (hkS : k ≤ S.card)
    (hS : ∀ i ∈ S, setDist T x (treePart hT k i) ≠ setDist T y (treePart hT k i)) :
    ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ treePartFinset hT k ∧ k ≤ F.card ∧
      ∀ Q ∈ F, setEDist T x Q ≠ setEDist T y Q := by
  classical
  refine ⟨S.image (treePart hT k), fun Q hQ ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hQ
    obtain ⟨i, _, rfl⟩ := hQ
    exact Finset.mem_coe.mpr (mem_treePartFinset_of_idx hT k i)
  · rwa [Finset.card_image_of_injective S (treePart_injective hT hM hkv)]
  · rw [Finset.mem_image] at hQ
    obtain ⟨i, hiS, rfl⟩ := hQ
    rw [← coe_setDist_eq_setEDist_of_connected hT.connected x (treePart_nonempty hT hM hkv i),
      ← coe_setDist_eq_setEDist_of_connected hT.connected y (treePart_nonempty hT hM hkv i)]
    exact_mod_cast hS i hiS

private lemma halfSpace_distinguish [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    (w : extMajFin T) {x y : V} (hlt : T.dist w.1 x < T.dist w.1 y)
    (hy0 : y ∉ treeBranch hT w.1 (termEnum T w ⟨0, by have := (mem_extMajFin.mp w.2).2; omega⟩))
    (hy1 : y ∉ treeBranch hT w.1 (termEnum T w ⟨1, (mem_extMajFin.mp w.2).2⟩)) :
    ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ treePartFinset hT k ∧ k ≤ F.card ∧
      ∀ Q ∈ F, setEDist T x Q ≠ setEDist T y Q := by
  classical
  have h0 : 0 < terminalDegree T w.1 := by have := (mem_extMajFin.mp w.2).2; omega
  have h1 : 1 < terminalDegree T w.1 := (mem_extMajFin.mp w.2).2
  let S₀ : Finset (PartIdx T k) :=
    (Finset.univ : Finset (Fin (branchHeadCap T k w.1))).image (PartIdx.head w)
  let S₁ : Finset (PartIdx T k) :=
    (Finset.univ : Finset (Fin (branchTailCount T k w.1))).image (PartIdx.tail1 w)
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i h0' h1' ↦ by
    simp only [S₀, S₁, Finset.mem_image, Finset.mem_univ, true_and] at h0' h1'
    obtain ⟨_, rfl⟩ := h0'; obtain ⟨_, hc⟩ := h1'; cases hc
  have hcard : (S₀ ∪ S₁).card = k := by
    rw [Finset.card_union_of_disjoint hdisj01,
      Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
      Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
      Finset.card_fin, Finset.card_fin, branchHeadCap_add_tail]
  refine mkFromIdx hT hM hkv (S₀ ∪ S₁) hcard.ge fun i hi ↦ ?_
  rcases Finset.mem_union.mp hi with hi0 | hi1
  · simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and] at hi0
    obtain ⟨l, rfl⟩ := hi0
    exact setDist_partPiece_ne_of_lt_notMem hT (termEnum_mem w ⟨0, h0⟩) l.2
      (branchHeadCap_le_dist hkv w h0) hlt hy0
  · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hi1
    obtain ⟨l, rfl⟩ := hi1
    exact setDist_partPiece_ne_of_lt_notMem hT (termEnum_mem w ⟨1, h1⟩) l.2
      (branchTailCount_le_dist hkv w ⟨1, h1⟩ (by simp)) hlt hy1

private noncomputable def branchIdx [Finite V] {T : SimpleGraph V} [T.LocallyFinite] (k : ℕ)
    (w : extMajFin T) (r : Fin (terminalDegree T w.1)) (l : Fin (branchCap T k w.1 r.val)) :
    PartIdx T k :=
  if hr0 : r.val = 0 then
    .head w (l.cast (by simp [branchCap, hr0]))
  else if _hr1 : r.val = 1 then
    .tail1 w (l.cast (by simp [branchCap, hr0]))
  else
    let hw_tau := terminalDegree_le_maxTerminalDegree (mem_extMajFin.mp w.2)
    let rIcc : {q : ℕ // q ∈ Finset.Icc 3 (maxTerminalDegree T)} :=
      ⟨r.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let hl_L : l.val < excessSup T k rIcc.1 := (l.2.trans_eq (by simp [branchCap, hr0])).trans_le
      (Finset.le_sup (Finset.mem_filter.mpr ⟨w.2, by dsimp only [rIcc]; omega⟩))
    .excess rIcc ⟨l.val, hl_L⟩

private lemma branchIdx_inj [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    {w : extMajFin T} {r₁ r₂ : Fin (terminalDegree T w.1)}
    {l₁ : Fin (branchCap T k w.1 r₁.val)} {l₂ : Fin (branchCap T k w.1 r₂.val)}
    (heq : branchIdx k w r₁ l₁ = branchIdx k w r₂ l₂) :
    r₁ = r₂ ∧ l₁.val = l₂.val := by
  unfold branchIdx at heq
  by_cases h10 : r₁.val = 0
  · simp only [h10, ↓reduceDIte] at heq
    by_cases h20 : r₂.val = 0
    · simp only [h20, ↓reduceDIte] at heq
      injection heq with _ hl
      exact ⟨Fin.ext (h10.trans h20.symm), by simpa using congrArg Fin.val hl⟩
    · simp only [h20, ↓reduceDIte] at heq
      by_cases h21 : r₂.val = 1 <;> simp only [h21, ↓reduceDIte] at heq <;> cases heq
  · simp only [h10, ↓reduceDIte] at heq
    by_cases h11 : r₁.val = 1
    · simp only [h11, ↓reduceDIte] at heq
      by_cases h20 : r₂.val = 0
      · simp only [h20, ↓reduceDIte] at heq; cases heq
      · simp only [h20, ↓reduceDIte] at heq
        by_cases h21 : r₂.val = 1
        · simp only [h21, ↓reduceDIte] at heq
          injection heq with _ hl
          exact ⟨Fin.ext (h11.trans h21.symm), by simpa using congrArg Fin.val hl⟩
        · simp only [h21, ↓reduceDIte] at heq; cases heq
    · simp only [h11, ↓reduceDIte] at heq
      by_cases h20 : r₂.val = 0
      · simp only [h20, ↓reduceDIte] at heq; cases heq
      · simp only [h20, ↓reduceDIte] at heq
        by_cases h21 : r₂.val = 1
        · simp only [h21, ↓reduceDIte] at heq; cases heq
        · simp only [h21, ↓reduceDIte] at heq
          injection heq with hj hl
          have hr_eq : r₁.val + 1 = r₂.val + 1 := congrArg Subtype.val hj
          have hr : r₁ = r₂ := Fin.ext (by omega)
          subst hr
          have hl' : (⟨l₁.val, _⟩ : Fin (excessSup T k (r₁.val + 1))) = ⟨l₂.val, _⟩ := eq_of_heq hl
          exact ⟨rfl, Fin.mk.inj hl'⟩

private lemma partPiece_sub_branchIdx [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (k : ℕ) (w : extMajFin T) (r : Fin (terminalDegree T w.1))
    (l : Fin (branchCap T k w.1 r.val)) :
    partPiece hT w.1 (termEnum T w r) (branchCap T k w.1 r.val) l.val ⊆
      treePart hT k (branchIdx k w r l) := by
  intro z hz
  unfold branchIdx
  split_ifs with hr0 hr1
  · have hr' : r = ⟨0, by have := (mem_extMajFin.mp w.2).2; omega⟩ := Fin.ext hr0
    have hcap0 : branchCap T k w.1 r.val = branchHeadCap T k w.1 := by simp [branchCap, hr0]
    simp only [treePart, Fin.val_cast]
    rwa [← hr', ← hcap0]
  · have hr' : r = ⟨1, (mem_extMajFin.mp w.2).2⟩ := Fin.ext hr1
    have hcap1 : branchCap T k w.1 r.val = branchTailCount T k w.1 := by simp [branchCap, hr0]
    simp only [treePart, Fin.val_cast]
    rwa [← hr', ← hcap1]
  · have hcap1 : branchCap T k w.1 r.val = branchTailCount T k w.1 := by simp [branchCap, hr0]
    have hl_b : l.val < branchTailCount T k w.1 := l.2.trans_eq hcap1
    simp only [treePart, Set.mem_iUnion]
    refine ⟨w, Nat.succ_le_of_lt r.2, hl_b, ?_⟩
    have hr' : r = ⟨r.val + 1 - 1, by omega⟩ := Fin.ext (by simp)
    rwa [← hr', ← hcap1]

private lemma mem_treePart_branchIdx [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {k : ℕ} (hkv : k ≤ globalVarsigma T) {w : extMajFin T}
    {r j' : Fin (terminalDegree T w.1)} {l : Fin (branchCap T k w.1 r.val)} {z : V}
    (hrj : r ≠ j') (hz : z ∈ treePart hT k (branchIdx k w r l)) :
    z ∉ treeBranch hT w.1 (termEnum T w j') ∧ l.val + 1 ≤ T.dist w.1 z := by
  unfold branchIdx at hz
  split_ifs at hz with hr0 hr1
  · have hr' : r = ⟨0, by have := (mem_extMajFin.mp w.2).2; omega⟩ := Fin.ext hr0
    have hcap0 : branchCap T k w.1 r.val = branchHeadCap T k w.1 := by simp [branchCap, hr0]
    have hl' : l.val < branchCap T k w.1 r.val := l.2
    simp only [treePart, Fin.val_cast] at hz
    rw [← hr', ← hcap0] at hz
    refine ⟨Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w r) (termEnum_mem w j')
      (Or.inr fun h ↦ hrj (termEnum_injective w h)))
      (partPiece_subset hT (branchCap_le_dist hkv w r) hz),
      dist_ge_add_one_of_mem_partPiece hT hl' (branchCap_le_dist hkv w r) hz⟩
  · have hr' : r = ⟨1, (mem_extMajFin.mp w.2).2⟩ := Fin.ext hr1
    have hcap1 : branchCap T k w.1 r.val = branchTailCount T k w.1 := by simp [branchCap, hr0]
    have hl' : l.val < branchCap T k w.1 r.val := l.2
    simp only [treePart, Fin.val_cast] at hz
    rw [← hr', ← hcap1] at hz
    refine ⟨Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w r) (termEnum_mem w j')
      (Or.inr fun h ↦ hrj (termEnum_injective w h)))
      (partPiece_subset hT (branchCap_le_dist hkv w r) hz),
      dist_ge_add_one_of_mem_partPiece hT hl' (branchCap_le_dist hkv w r) hz⟩
  · simp only [treePart, Set.mem_iUnion] at hz
    obtain ⟨w', hw', hl', hz'⟩ := hz
    let r' : Fin (terminalDegree T w'.1) := ⟨r.val + 1 - 1, by simp at hw'; omega⟩
    have hcap' : branchCap T k w'.1 r'.val = branchTailCount T k w'.1 := by
      simp [branchCap, r']; omega
    have hl'_c : l.val < branchCap T k w'.1 r'.val := hl'.trans_eq hcap'.symm
    rw [← hcap'] at hz'
    have hz'_br := partPiece_subset hT (branchCap_le_dist hkv w' r') hz'
    refine ⟨?_, ?_⟩
    · apply Set.disjoint_left.mp
        (disjoint_treeBranch hT (termEnum_mem w' r') (termEnum_mem w j') _) hz'_br
      by_cases hww : w' = w
      · subst hww
        exact Or.inr fun h ↦ hrj (Fin.ext (by
          have := congrArg Fin.val (termEnum_injective w' h); simpa [r']))
      · exact Or.inl fun h ↦ hww (Subtype.ext h)
    · by_cases hww : w' = w
      · subst hww
        exact dist_ge_add_one_of_mem_partPiece hT hl'_c (branchCap_le_dist hkv w' r') hz'
      · have hw_not : w.1 ∉ treeBranch hT w'.1 (termEnum T w' r') :=
          notMem_treeBranch_of_isMajorVertex hT (termEnum_mem w' r') (mem_extMajFin.mp w.2).1
        have hwz := dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w' r') hz'_br hw_not
        have hpos : 1 ≤ T.dist w.1 w'.1 :=
          hT.connected.pos_dist_of_ne fun h ↦ hww (Subtype.ext h.symm)
        have hzd := dist_ge_add_one_of_mem_partPiece hT hl'_c (branchCap_le_dist hkv w' r') hz'
        rw [SimpleGraph.dist_comm (G := T) (u := z) (v := w.1),
          SimpleGraph.dist_comm (G := T) (u := z) (v := w'.1)] at hwz
        omega

private lemma branchIdx_pair_card [Finite V] {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    [DecidableEq (PartIdx T k)] (w : extMajFin T) {r₁ r₂ : Fin (terminalDegree T w.1)}
    (hr₁₂ : r₁ ≠ r₂) :
    k ≤ ((Finset.univ.image (branchIdx k w r₁)) ∪ (Finset.univ.image (branchIdx k w r₂))).card := by
  let S₁ : Finset (PartIdx T k) := Finset.univ.image (branchIdx k w r₁)
  let S₂ : Finset (PartIdx T k) := Finset.univ.image (branchIdx k w r₂)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi₁ hi₂
    obtain ⟨l₁, rfl⟩ := hi₁; obtain ⟨l₂, heq⟩ := hi₂
    exact hr₁₂ (branchIdx_inj heq.symm).1
  have hc1 : S₁.card = branchCap T k w.1 r₁.val :=
    (Finset.card_image_of_injective _ fun l₁ l₂ h ↦ Fin.ext (branchIdx_inj h).2).trans
      (Finset.card_fin _)
  have hc2 : S₂.card = branchCap T k w.1 r₂.val :=
    (Finset.card_image_of_injective _ fun l₁ l₂ h ↦ Fin.ext (branchIdx_inj h).2).trans
      (Finset.card_fin _)
  change k ≤ (S₁ ∪ S₂).card
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
  unfold branchCap
  split_ifs with h1 h2
  · exact absurd (Fin.ext (h1.trans h2.symm)) hr₁₂
  · exact (branchHeadCap_add_tail T k w.1).ge
  · rw [add_comm]; exact (branchHeadCap_add_tail T k w.1).ge
  · have := branchHeadCap_le_tail T k w.1
    have := branchHeadCap_add_tail T k w.1
    omega

/-! ### 4. Four-Case Distinguishing Analysis -/

private lemma case1_lt_distinguish [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    {w₁ : extMajFin T} {a b : V} {ja jb : Fin (terminalDegree T w₁.1)}
    (ha : a ∈ treeBranch hT w₁.1 (termEnum T w₁ ja))
    (hb : b ∈ treeBranch hT w₁.1 (termEnum T w₁ jb))
    (hlt : T.dist w₁.1 a < T.dist w₁.1 b) :
    ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ treePartFinset hT k ∧ k ≤ F.card ∧
      ∀ Q ∈ F, setEDist T a Q ≠ setEDist T b Q := by
  classical
  have hw_ext := mem_extMajFin.mp w₁.2
  have h0 : 0 < terminalDegree T w₁.1 := by have := hw_ext.2; omega
  have h1 : 1 < terminalDegree T w₁.1 := hw_ext.2
  let S₀ : Finset (PartIdx T k) :=
    (Finset.univ : Finset (Fin (branchHeadCap T k w₁.1))).image (PartIdx.head w₁)
  let S₁ : Finset (PartIdx T k) :=
    (Finset.univ : Finset (Fin (branchTailCount T k w₁.1))).image (PartIdx.tail1 w₁)
  let iC : PartIdx T k := .core
  let Tall := insert iC (S₀ ∪ S₁)
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i h0' h1' ↦ by
    simp only [S₀, S₁, Finset.mem_image, Finset.mem_univ, true_and] at h0' h1'
    obtain ⟨_, rfl⟩ := h0'; obtain ⟨_, hc⟩ := h1'; cases hc
  have hiC_not : iC ∉ S₀ ∪ S₁ := fun h ↦ by
    simp only [S₀, S₁, iC, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  have hTall_card : Tall.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hiC_not, Finset.card_union_of_disjoint hdisj01,
      Finset.card_image_of_injective _ (fun p q h ↦ by injection h),
      Finset.card_image_of_injective _ (fun p q h ↦ by injection h),
      Finset.card_fin, Finset.card_fin, branchHeadCap_add_tail]
  let Tgood :=
    Tall.filter fun i ↦ decide (setDist T a (treePart hT k i) ≠ setDist T b (treePart hT k i))
  let Tbad :=
    Tall.filter fun i ↦ decide (setDist T a (treePart hT k i) = setDist T b (treePart hT k i))
  have hsetDist_C : ∀ {z : V} {jz : Fin (terminalDegree T w₁.1)},
      z ∈ treeBranch hT w₁.1 (termEnum T w₁ jz) → setDist T z (corePart hT) = T.dist w₁.1 z :=
    fun {z jz} hz ↦ by
      have hwC : w₁.1 ∈ corePart hT := exteriorMajor_mem_corePart hT hw_ext
      have hle : setDist T z (corePart hT) ≤ T.dist w₁.1 z := by
        rw [SimpleGraph.dist_comm (G := T) (u := w₁.1) (v := z)]
        exact setDist_le_dist_of_connected hT.connected hwC
      refine le_antisymm hle ((le_setDist_iff_of_connected hT.connected ⟨w₁.1, hwC⟩).mpr
        fun c hc ↦ ?_)
      rw [dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w₁ jz) hz (hc w₁ jz),
        SimpleGraph.dist_comm (G := T) (u := z) (v := w₁.1)]
      omega
  have ha_pos : 1 ≤ T.dist w₁.1 a := hT.connected.pos_dist_of_ne ha.2.symm
  have hTbad_le : Tbad.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    rw [Finset.mem_filter, decide_eq_true_eq] at hi₁ hi₂
    have hnotC : ∀ {i : PartIdx T k},
        setDist T a (treePart hT k i) = setDist T b (treePart hT k i) → i ≠ iC :=
      fun heq h ↦ by
        subst h
        dsimp only [iC, treePart] at heq
        rw [hsetDist_C ha, hsetDist_C hb] at heq
        omega
    have hi₁_mem := (Finset.mem_insert.mp hi₁.1).resolve_left (hnotC hi₁.2)
    have hi₂_mem := (Finset.mem_insert.mp hi₂.1).resolve_left (hnotC hi₂.2)
    by_cases hjb0 : jb.val = 0
    · have hjb' : jb = ⟨0, h0⟩ := Fin.ext hjb0
      have hb1 : b ∉ treeBranch hT w₁.1 (termEnum T w₁ ⟨1, h1⟩) :=
        Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₁ jb) (termEnum_mem w₁ ⟨1, h1⟩)
          (Or.inr fun h ↦ by
            have hv := congrArg Fin.val (termEnum_injective w₁ h)
            simp only at hv
            omega)) hb
      have hnotS1 : ∀ {i : PartIdx T k}, i ∈ S₁ →
          setDist T a (treePart hT k i) = setDist T b (treePart hT k i) → False := fun hi heq ↦ by
        simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hi
        obtain ⟨l, rfl⟩ := hi
        exact setDist_partPiece_ne_of_lt_notMem hT (termEnum_mem w₁ ⟨1, h1⟩) l.2
          (branchTailCount_le_dist hkv w₁ ⟨1, h1⟩ (by simp)) hlt hb1 heq
      rcases Finset.mem_union.mp hi₁_mem with h1' | h1'
      · rcases Finset.mem_union.mp hi₂_mem with h2' | h2'
        · simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and] at h1' h2'
          obtain ⟨l₁, rfl⟩ := h1'; obtain ⟨l₂, rfl⟩ := h2'
          have heql := partPiece_inj_eq_setDist_of_lt hT (termEnum_mem w₁ ⟨0, h0⟩) ha_pos hlt
            (hjb' ▸ hb) (branchHeadCap_le_dist hkv w₁ h0) l₁.2 l₂.2 hi₁.2 hi₂.2
          rw [Fin.ext heql]
        · exact absurd hi₂.2 (hnotS1 h2')
      · exact absurd hi₁.2 (hnotS1 h1')
    · have hb0 : b ∉ treeBranch hT w₁.1 (termEnum T w₁ ⟨0, h0⟩) :=
        Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₁ jb) (termEnum_mem w₁ ⟨0, h0⟩)
          (Or.inr fun h ↦ hjb0 (congrArg Fin.val (termEnum_injective w₁ h)))) hb
      have hnotS0 : ∀ {i : PartIdx T k}, i ∈ S₀ →
          setDist T a (treePart hT k i) = setDist T b (treePart hT k i) → False := fun hi heq ↦ by
        simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and] at hi
        obtain ⟨l, rfl⟩ := hi
        exact setDist_partPiece_ne_of_lt_notMem hT (termEnum_mem w₁ ⟨0, h0⟩) l.2
          (branchHeadCap_le_dist hkv w₁ h0) hlt hb0 heq
      by_cases hjb1 : jb.val = 1
      · have hjb' : jb = ⟨1, h1⟩ := Fin.ext hjb1
        rcases Finset.mem_union.mp hi₁_mem with h1' | h1'
        · exact absurd hi₁.2 (hnotS0 h1')
        · rcases Finset.mem_union.mp hi₂_mem with h2' | h2'
          · exact absurd hi₂.2 (hnotS0 h2')
          · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at h1' h2'
            obtain ⟨l₁, rfl⟩ := h1'; obtain ⟨l₂, rfl⟩ := h2'
            have heql := partPiece_inj_eq_setDist_of_lt hT (termEnum_mem w₁ ⟨1, h1⟩) ha_pos hlt
              (hjb' ▸ hb) (branchTailCount_le_dist hkv w₁ ⟨1, h1⟩ (by simp)) l₁.2 l₂.2 hi₁.2 hi₂.2
            rw [Fin.ext heql]
      · have hb1 : b ∉ treeBranch hT w₁.1 (termEnum T w₁ ⟨1, h1⟩) :=
          Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₁ jb)
            (termEnum_mem w₁ ⟨1, h1⟩)
            (Or.inr fun h ↦ hjb1 (congrArg Fin.val (termEnum_injective w₁ h)))) hb
        rcases Finset.mem_union.mp hi₁_mem with h1' | h1'
        · exact absurd hi₁.2 (hnotS0 h1')
        · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at h1'
          obtain ⟨l, rfl⟩ := h1'
          exact absurd hi₁.2 (setDist_partPiece_ne_of_lt_notMem hT (termEnum_mem w₁ ⟨1, h1⟩) l.2
            (branchTailCount_le_dist hkv w₁ ⟨1, h1⟩ (by simp)) hlt hb1)
  have hsum_card : Tgood.card + Tbad.card = Tall.card := by
    simpa [Tgood, Tbad] using Finset.card_filter_add_card_filter_not
      (s := Tall) (p := fun i ↦ decide (setDist T a (treePart hT k i) ≠
        setDist T b (treePart hT k i)))
  refine mkFromIdx hT hM hkv Tgood (by omega) fun i hi ↦ ?_
  exact of_decide_eq_true (Finset.mem_filter.mp hi).2

private lemma case1_distinguish [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    {w₁ : extMajFin T} {x y : V} (hxy : x ≠ y)
    {j₁ j₂ : Fin (terminalDegree T w₁.1)}
    (hx_br : x ∈ treeBranch hT w₁.1 (termEnum T w₁ j₁))
    (hy_br : y ∈ treeBranch hT w₁.1 (termEnum T w₁ j₂)) :
    ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ treePartFinset hT k ∧ k ≤ F.card ∧
      ∀ Q ∈ F, setEDist T x Q ≠ setEDist T y Q := by
  classical
  rcases lt_trichotomy (T.dist w₁.1 x) (T.dist w₁.1 y) with hlt | heq | hgt
  · exact case1_lt_distinguish hT hM hkv hx_br hy_br hlt
  · have hj12 : j₁ ≠ j₂ := fun h ↦ by
      subst h
      have hx_pos : 1 ≤ T.dist w₁.1 x := hT.connected.pos_dist_of_ne hx_br.2.symm
      have hx_le : T.dist w₁.1 x ≤ T.dist w₁.1 (termEnum T w₁ j₁) := by
        have := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_br.1
        omega
      exact hxy ((exists_unique_mem_treeBranch_dist_eq hT hx_pos hx_le).unique
        ⟨hx_br, rfl⟩ ⟨hy_br, heq.symm⟩)
    let S₁ : Finset (PartIdx T k) := Finset.univ.image (branchIdx k w₁ j₁)
    let S₂ : Finset (PartIdx T k) := Finset.univ.image (branchIdx k w₁ j₂)
    have hsep : ∀ {a b : V} {ja jb : Fin (terminalDegree T w₁.1)},
        ja ≠ jb → a ∈ treeBranch hT w₁.1 (termEnum T w₁ ja) →
        b ∈ treeBranch hT w₁.1 (termEnum T w₁ jb) → T.dist w₁.1 a = T.dist w₁.1 b →
        ∀ l : Fin (branchCap T k w₁.1 ja.val),
        setDist T a (treePart hT k (branchIdx k w₁ ja l)) ≠
          setDist T b (treePart hT k (branchIdx k w₁ ja l)) := by
      intro a b ja jb hjab ha hb hd l
      let z₀ := (hT.uniquePath w₁.1 (termEnum T w₁ ja)).getVert (l.val + 1)
      have hz₀ := getVert_mem_partPiece hT l.2 (branchCap_le_dist hkv w₁ ja)
      have hdz₀ : T.dist w₁.1 z₀ = l.val + 1 :=
        dist_uniquePath_getVert hT w₁.1 (termEnum T w₁ ja)
          (by have := branchCap_le_dist hkv w₁ ja; omega)
      have hz₀_br := partPiece_subset hT (branchCap_le_dist hkv w₁ ja) hz₀
      have ha_pos : 1 ≤ T.dist w₁.1 a := hT.connected.pos_dist_of_ne ha.2.symm
      have hdxz : T.dist a z₀ = Nat.dist (T.dist w₁.1 a) (l.val + 1) := by
        rw [dist_of_mem_treeBranch_both hT ha hz₀_br, hdz₀]
      have ha_lt : setDist T a (treePart hT k (branchIdx k w₁ ja l)) <
          T.dist w₁.1 a + (l.val + 1) :=
        (setDist_le_dist_of_connected hT.connected
          (partPiece_sub_branchIdx hT k w₁ ja l hz₀)).trans_lt
          (hdxz.symm ▸ nat_dist_lt_add ha_pos (by omega))
      have hb_ge : T.dist w₁.1 b + (l.val + 1) ≤
          setDist T b (treePart hT k (branchIdx k w₁ ja l)) := by
        refine (le_setDist_iff_of_connected hT.connected
          (treePart_nonempty hT hM hkv (branchIdx k w₁ ja l))).mpr fun z hz ↦ ?_
        obtain ⟨hz_not, hzd⟩ := mem_treePart_branchIdx hT hkv hjab hz
        have hbd := dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w₁ jb) hb hz_not
        rw [SimpleGraph.dist_comm (G := T) (u := b) (v := w₁.1)] at hbd
        omega
      omega
    refine mkFromIdx hT hM hkv (S₁ ∪ S₂) (branchIdx_pair_card w₁ hj12) fun i hi ↦ ?_
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hi₁
      obtain ⟨l, rfl⟩ := hi₁; exact hsep hj12 hx_br hy_br heq l
    · simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi₂
      obtain ⟨l, rfl⟩ := hi₂; exact (hsep hj12.symm hy_br hx_br heq.symm l).symm
  · obtain ⟨F, hFP, hFc, hFd⟩ := case1_lt_distinguish hT hM hkv hy_br hx_br hgt
    exact ⟨F, hFP, hFc, fun Q hQ ↦ (hFd Q hQ).symm⟩

private lemma case2_distinguish [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    {w₁ w₂ : extMajFin T} (hw12 : w₁ ≠ w₂)
    {j₁ : Fin (terminalDegree T w₁.1)} {j₂ : Fin (terminalDegree T w₂.1)} {x y : V}
    (hx_br : x ∈ treeBranch hT w₁.1 (termEnum T w₁ j₁))
    (hy_br : y ∈ treeBranch hT w₂.1 (termEnum T w₂ j₂)) :
    ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ treePartFinset hT k ∧ k ≤ F.card ∧
      ∀ Q ∈ F, setEDist T x Q ≠ setEDist T y Q := by
  have hw1_ne2 : w₁.1 ≠ w₂.1 := fun h ↦ hw12 (Subtype.ext h)
  have h1w₂ : w₂.1 ∉ treeBranch hT w₁.1 (termEnum T w₁ j₁) :=
    notMem_treeBranch_of_isMajorVertex hT (termEnum_mem w₁ j₁) (mem_extMajFin.mp w₂.2).1
  have h2w₁ : w₁.1 ∉ treeBranch hT w₂.1 (termEnum T w₂ j₂) :=
    notMem_treeBranch_of_isMajorVertex hT (termEnum_mem w₂ j₂) (mem_extMajFin.mp w₁.2).1
  have hd2x := dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w₁ j₁) hx_br h1w₂
  have hd1y := dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w₂ j₂) hy_br h2w₁
  have hpos : 1 ≤ T.dist w₁.1 w₂.1 := hT.connected.pos_dist_of_ne hw1_ne2
  rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w₂.1),
    SimpleGraph.dist_comm (G := T) (u := x) (v := w₁.1)] at hd2x
  rw [SimpleGraph.dist_comm (G := T) (u := y) (v := w₁.1),
    SimpleGraph.dist_comm (G := T) (u := y) (v := w₂.1),
    SimpleGraph.dist_comm (G := T) (u := w₂.1) (v := w₁.1)] at hd1y
  by_cases hlt1 : T.dist w₁.1 x < T.dist w₁.1 y
  · have hy0 : y ∉ treeBranch hT w₁.1
        (termEnum T w₁ ⟨0, by have := (mem_extMajFin.mp w₁.2).2; omega⟩) :=
      Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₂ j₂) (termEnum_mem w₁ _)
        (Or.inl hw1_ne2.symm)) hy_br
    have hy1 : y ∉ treeBranch hT w₁.1 (termEnum T w₁ ⟨1, (mem_extMajFin.mp w₁.2).2⟩) :=
      Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₂ j₂) (termEnum_mem w₁ _)
        (Or.inl hw1_ne2.symm)) hy_br
    exact halfSpace_distinguish hT hM hkv w₁ hlt1 hy0 hy1
  · have hlt2 : T.dist w₂.1 y < T.dist w₂.1 x := by omega
    have hx0 : x ∉ treeBranch hT w₂.1
        (termEnum T w₂ ⟨0, by have := (mem_extMajFin.mp w₂.2).2; omega⟩) :=
      Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₁ j₁) (termEnum_mem w₂ _)
        (Or.inl hw1_ne2)) hx_br
    have hx1 : x ∉ treeBranch hT w₂.1 (termEnum T w₂ ⟨1, (mem_extMajFin.mp w₂.2).2⟩) :=
      Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w₁ j₁) (termEnum_mem w₂ _)
        (Or.inl hw1_ne2)) hx_br
    obtain ⟨F, hFP, hFc, hFd⟩ := halfSpace_distinguish hT hM hkv w₂ hlt2 hx0 hx1
    exact ⟨F, hFP, hFc, fun Q hQ ↦ (hFd Q hQ).symm⟩

private lemma case3_distinguish [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hM : (exteriorMajorSet T).Nonempty) {k : ℕ} (hkv : k ≤ globalVarsigma T)
    (w : extMajFin T) (j : Fin (terminalDegree T w.1)) {a c : V}
    (ha_br : a ∈ treeBranch hT w.1 (termEnum T w j)) (hcC : c ∈ corePart hT) :
    ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ treePartFinset hT k ∧ k ≤ F.card ∧
      ∀ Q ∈ F, setEDist T a Q ≠ setEDist T c Q := by
  classical
  have hw_ext := mem_extMajFin.mp w.2
  by_cases hlt : T.dist w.1 a < T.dist w.1 c
  · exact halfSpace_distinguish hT hM hkv w hlt (hcC w _) (hcC w _)
  · push Not at hlt
    by_cases hcw : c = w.1
    · subst hcw
      by_cases hter3 : 3 ≤ terminalDegree T w.1
      · obtain ⟨r₁, r₂, hr₁₂, hr₁j, hr₂j⟩ :
            ∃ r₁ r₂ : Fin (terminalDegree T w.1), r₁ ≠ r₂ ∧ r₁ ≠ j ∧ r₂ ≠ j := by
          let rem := (Finset.univ : Finset (Fin (terminalDegree T w.1))).erase j
          have hc : 1 < rem.card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
          obtain ⟨r₁, hr₁, r₂, hr₂, hr₁₂⟩ := Finset.one_lt_card.mp hc
          rw [Finset.mem_erase] at hr₁ hr₂
          exact ⟨r₁, r₂, hr₁₂, hr₁.1, hr₂.1⟩
        let S₁ : Finset (PartIdx T k) := Finset.univ.image (branchIdx k w r₁)
        let S₂ : Finset (PartIdx T k) := Finset.univ.image (branchIdx k w r₂)
        have hdist_r : ∀ {r : Fin (terminalDegree T w.1)} (hrj : r ≠ j)
            (l : Fin (branchCap T k w.1 r.val)),
            setDist T a (treePart hT k (branchIdx k w r l)) ≠
              setDist T w.1 (treePart hT k (branchIdx k w r l)) := fun {r} hrj l ↦ by
          let z₀ := (hT.uniquePath w.1 (termEnum T w r)).getVert (l.val + 1)
          have hz₀ := getVert_mem_partPiece hT l.2 (branchCap_le_dist hkv w r)
          have hw_le : setDist T w.1 (treePart hT k (branchIdx k w r l)) ≤ l.val + 1 := by
            calc setDist T w.1 (treePart hT k (branchIdx k w r l))
                ≤ T.dist w.1 z₀ := setDist_le_dist_of_connected hT.connected
                    (partPiece_sub_branchIdx hT k w r l hz₀)
              _ = l.val + 1 := dist_uniquePath_getVert hT w.1 (termEnum T w r)
                    (by have := branchCap_le_dist hkv w r; omega)
          have ha_ge : T.dist w.1 a + (l.val + 1) ≤
              setDist T a (treePart hT k (branchIdx k w r l)) := by
            refine (le_setDist_iff_of_connected hT.connected
              (treePart_nonempty hT hM hkv (branchIdx k w r l))).mpr fun z hz ↦ ?_
            obtain ⟨hz_not, hzd⟩ := mem_treePart_branchIdx hT hkv hrj hz
            have had := dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w j) ha_br hz_not
            rw [SimpleGraph.dist_comm (G := T) (u := a) (v := w.1)] at had
            omega
          have ha_pos : 1 ≤ T.dist w.1 a := hT.connected.pos_dist_of_ne ha_br.2.symm
          omega
        refine mkFromIdx hT hM hkv (S₁ ∪ S₂) (branchIdx_pair_card w hr₁₂) fun i hi ↦ ?_
        rcases Finset.mem_union.mp hi with hi₁ | hi₂
        · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hi₁
          obtain ⟨l, rfl⟩ := hi₁; exact hdist_r hr₁j l
        · simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hi₂
          obtain ⟨l, rfl⟩ := hi₂; exact hdist_r hr₂j l
      · obtain ⟨w', hw'_ext, hw'_ne⟩ :=
            exists_other_exteriorMajor_of_ter_eq_two hT hw_ext (by omega)
        let w'M : extMajFin T := ⟨w', mem_extMajFin.mpr hw'_ext⟩
        have hw'_not : w' ∉ treeBranch hT w.1 (termEnum T w j) :=
          notMem_treeBranch_of_isMajorVertex hT (termEnum_mem w j) hw'_ext.1
        have hda := dist_of_mem_treeBranch_of_notMem hT (termEnum_mem w j) ha_br hw'_not
        have hpos : 1 ≤ T.dist w.1 a := hT.connected.pos_dist_of_ne ha_br.2.symm
        rw [SimpleGraph.dist_comm (G := T) (u := a) (v := w'),
          SimpleGraph.dist_comm (G := T) (u := a) (v := w.1),
          SimpleGraph.dist_comm (G := T) (u := w.1) (v := w')] at hda
        have hlt_raw : T.dist w' w.1 < T.dist w' a := by omega
        have hlt' : T.dist w'M.1 w.1 < T.dist w'M.1 a := hlt_raw
        have ha_not0 : a ∉ treeBranch hT w'M.1
            (termEnum T w'M ⟨0, Nat.zero_lt_of_lt hw'_ext.2⟩) :=
          Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w j) (termEnum_mem w'M _)
            (Or.inl hw'_ne.symm)) ha_br
        have ha_not1 : a ∉ treeBranch hT w'M.1 (termEnum T w'M ⟨1, hw'_ext.2⟩) :=
          Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w j) (termEnum_mem w'M _)
            (Or.inl hw'_ne.symm)) ha_br
        obtain ⟨F, hFP, hFc, hFd⟩ := halfSpace_distinguish hT hM hkv w'M hlt' ha_not0 ha_not1
        exact ⟨F, hFP, hFc, fun Q hQ ↦ (hFd Q hQ).symm⟩
    · have hc_not_br : c ∉ ⋃ v ∈ terminalVertices T w.1, treeBranch hT w.1 v := by
        intro h; simp only [Set.mem_iUnion] at h
        obtain ⟨v, hv, hcv⟩ := h
        obtain ⟨jv, rfl⟩ := termEnum_surjective w hv
        exact hcC w jv hcv
      obtain ⟨_, _, _, w', hw'_ext, _, hw'_ne, hcw', hall⟩ :=
        exists_child_exteriorMajor_of_notMem_branches hT hw_ext hcw hc_not_br
      have hda := hall (termEnum T w j) (termEnum_mem w j) a ha_br
      have hlt_raw : T.dist w' c < T.dist w' a := by omega
      let w'M : extMajFin T := ⟨w', mem_extMajFin.mpr hw'_ext⟩
      have hlt' : T.dist w'M.1 c < T.dist w'M.1 a := hlt_raw
      have ha_not0 : a ∉ treeBranch hT w'M.1
          (termEnum T w'M ⟨0, Nat.zero_lt_of_lt hw'_ext.2⟩) :=
        Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w j) (termEnum_mem w'M _)
          (Or.inl hw'_ne.symm)) ha_br
      have ha_not1 : a ∉ treeBranch hT w'M.1 (termEnum T w'M ⟨1, hw'_ext.2⟩) :=
        Set.disjoint_left.mp (disjoint_treeBranch hT (termEnum_mem w j) (termEnum_mem w'M _)
          (Or.inl hw'_ne.symm)) ha_br
      obtain ⟨F, hFP, hFc, hFd⟩ := halfSpace_distinguish hT hM hkv w'M hlt' ha_not0 ha_not1
      exact ⟨F, hFP, hFc, fun Q hQ ↦ (hFd Q hQ).symm⟩

private lemma kPartitionDim_tree_ge_two_le_improved [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V)))
    {k : ℕ} (hk2 : 2 ≤ k) (hkv : k ≤ globalVarsigma T) :
    kPartitionDim T k ≤ k * (exteriorMajorSet T).ncard + treeImprovedExcess T k + 1 := by
  have hM := nonempty_exteriorMajorSet_of_isTree hT hnp
  have hP_gen : IsKPartitionGenerator T k (treePartFinset hT k : Set (Set V)) := by
    rw [isKPartitionGenerator_iff_le]
    refine ⟨treePartFinset_isPartition hT hM hk2 hkv, fun x y hxy ↦ ?_⟩
    by_cases hxC : x ∈ corePart hT <;> by_cases hyC : y ∈ corePart hT
    · have hex : ∃ w ∈ exteriorMajorSet T, T.dist w x ≠ T.dist w y := by
        by_contra! hall
        obtain ⟨w, hw, u₁, hu₁, _, _, _, hx_br, _, _⟩ :=
          exists_branch_pair_of_forall_dist_eq hT hnp hxy hall
        let wM : extMajFin T := ⟨w, mem_extMajFin.mpr hw⟩
        obtain ⟨j₁, rfl⟩ := termEnum_surjective wM hu₁
        exact hxC wM j₁ hx_br
      obtain ⟨w, hw, hdw⟩ := hex
      let wM : extMajFin T := ⟨w, mem_extMajFin.mpr hw⟩
      rcases lt_or_gt_of_ne hdw with hlt | hgt
      · exact halfSpace_distinguish hT hM hkv wM hlt (hyC wM _) (hyC wM _)
      · obtain ⟨F, hFP, hFc, hFd⟩ := halfSpace_distinguish hT hM hkv wM hgt (hxC wM _) (hxC wM _)
        exact ⟨F, hFP, hFc, fun Q hQ ↦ (hFd Q hQ).symm⟩
    · obtain ⟨w, j, hy_br⟩ := (not_mem_corePart_iff hT).mp hyC
      obtain ⟨F, hFP, hFc, hFd⟩ := case3_distinguish hT hM hkv w j hy_br hxC
      exact ⟨F, hFP, hFc, fun Q hQ ↦ (hFd Q hQ).symm⟩
    · obtain ⟨w, j, hx_br⟩ := (not_mem_corePart_iff hT).mp hxC
      exact case3_distinguish hT hM hkv w j hx_br hyC
    · obtain ⟨w₁, j₁, hx_br⟩ := (not_mem_corePart_iff hT).mp hxC
      obtain ⟨w₂, j₂, hy_br⟩ := (not_mem_corePart_iff hT).mp hyC
      by_cases hw12 : w₁ = w₂
      · subst hw12
        exact case1_distinguish hT hM hkv hxy hx_br hy_br
      · exact case2_distinguish hT hM hkv hw12 hx_br hy_br
  calc kPartitionDim T k ≤ (treePartFinset hT k).card :=
        kPartitionDim_le_of_isKPartitionGenerator hP_gen
    _ ≤ k * (extMajFin T).card + treeImprovedExcess T k + 1 := treePartFinset_card_le hT hM k
    _ = k * (exteriorMajorSet T).ncard + treeImprovedExcess T k + 1 := by rw [card_extMajFin]

/-! ### 5. Main Theorem and Corollaries -/

/-- Improved tree upper bound: for every finite non-path tree `T` and
`1 ≤ k ≤ globalVarsigma T`,
`kPartitionDim T k ≤ k * (exteriorMajorSet T).ncard + treeImprovedExcess T k + 1`. -/
theorem kPartitionDim_tree_le_improved [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ globalVarsigma T) :
    kPartitionDim T k ≤ k * (exteriorMajorSet T).ncard + treeImprovedExcess T k + 1 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk_gt
  · simpa using kPartitionDim_tree_one_le_improved hT hnp
  · exact kPartitionDim_tree_ge_two_le_improved hT hnp hk_gt hk2

/-- For any finite non-path tree `T`,
`kPartitionDim T 2 ≤ 2 * (exteriorMajorSet T).ncard + maxTerminalDegree T - 1`. -/
theorem kPartitionDim_tree_two_le [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    kPartitionDim T 2 ≤ 2 * (exteriorMajorSet T).ncard + maxTerminalDegree T - 1 := by
  have hM := nonempty_exteriorMajorSet_of_isTree hT hnp
  have h2 := two_le_globalVarsigma_of_isTree hT hnp
  have htau := two_le_maxTerminalDegree hM
  have hbound := kPartitionDim_tree_le_improved hT hnp (by decide : 1 ≤ 2) h2
  rw [treeImprovedExcess_two hM] at hbound
  omega

/-- For any finite non-path tree `T` with `3 ≤ globalVarsigma T`,
`kPartitionDim T 3 ≤ 3 * (exteriorMajorSet T).ncard + 2 * maxTerminalDegree T - 3`. -/
theorem kPartitionDim_tree_three_le [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V)))
    (hk3 : 3 ≤ globalVarsigma T) :
    kPartitionDim T 3 ≤ 3 * (exteriorMajorSet T).ncard + 2 * maxTerminalDegree T - 3 := by
  have hM := nonempty_exteriorMajorSet_of_isTree hT hnp
  have htau := two_le_maxTerminalDegree hM
  have hbound := kPartitionDim_tree_le_improved hT hnp (by decide : 1 ≤ 3) hk3
  rw [treeImprovedExcess_three hM] at hbound
  omega

end TreeUpperBoundTheorem

end Papers.arxiv_1805_04966
