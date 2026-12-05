module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1802_06027.RadialPowerFlow

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Resistance Matrix Monotonicity, Level-Set Recovery, and Tree Reconstruction

This module establishes the entrywise inequalities and level-set characterization of tree
resistance matrices, together with exact bidirectional recovery between weighted rooted trees and
the feasible Laplacian set `mcM ∩ mcT` (`arXiv:1802.06027v3`, Section II-B and Section III-A):

1. **Level resistance sums and Lemma 2**:
   `levelResistanceSum`, diagonal dominance (`treeResistanceMatrix_le_diag`,
   `treeResistanceMatrix_lt_diag_of_isRootedLeaf`), level-set equality
   (`treeResistanceMatrix_eq_iff_exists_mem_levelSet`, `treeResistanceMatrix_eq_zero_iff`),
   adjacent-level resistance increments (`treeResistanceMatrix_mem_levelSet_succ`,
   `treeResistanceMatrix_mem_levelSet_one`), their `Option N` specializations, and level-set
   recovery from resistance columns (`eq_levelSet_of_treeResistanceMatrixOption_eq_col`).
2. **Lemma 2(iii) discrepancy witness**: `isTree_pathGraph_three` and
   `erratum_lemma2_iii_counterexample` on the 3-bus path `pathGraph 3` showing that
   `[R_o]_{mn} < [R_o]_{ms}` when `n ∈ N_m^k` and `s ∈ N_m^{k+1}`, documenting the reversed
   inequality printed in Lemma 2(iii).
3. **Bridge to `mcM ∩ mcT` (Eq. (10), Eq. (11)) and tree reconstruction**:
   `reducedWeightedLaplacianOption_mem_admissible_inter_tree`, `reconstructedGraph`,
   `reconstructedResistance`, `connected_of_reducedWeightedLaplacianOption_posDef`,
   `isTree_reconstructedGraph_of_mem_admissible_inter_tree`, and
   `eq_reconstructedGraph_of_reducedWeightedLaplacianOption_eq`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1802_06027`:

- `levelResistanceSum`, `levelResistanceSum_zero`, `levelResistanceSum_succ`,
  `levelResistanceSum_strictMono`, `treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet`.
- `treeResistanceMatrix_le_diag`, `treeResistanceMatrix_lt_diag_of_isRootedLeaf`,
  `treeResistanceMatrix_eq_iff_exists_mem_levelSet`, `treeResistanceMatrix_eq_zero_iff`,
  `treeResistanceMatrix_mem_levelSet_succ`, `treeResistanceMatrix_mem_levelSet_one`,
  `treeResistanceMatrixOption_le_diag`, `treeResistanceMatrixOption_lt_diag_of_isRootedLeaf`,
  `treeResistanceMatrixOption_eq_iff_exists_mem_levelSet`,
  `treeResistanceMatrixOption_eq_zero_iff`, `treeResistanceMatrixOption_mem_levelSet_succ`,
  `treeResistanceMatrixOption_mem_levelSet_one`, `eq_levelSet_of_treeResistanceMatrixOption_eq_col`.
- `isTree_pathGraph_three`, `erratum_lemma2_iii_counterexample`.
- `reducedWeightedLaplacianOption_mem_admissible_inter_tree`,
  `connected_of_reducedWeightedLaplacianOption_posDef`, `reconstructedGraph`,
  `reconstructedResistance`, `reducedWeightedLaplacianOption_reconstructedGraph`,
  `isTree_reconstructedGraph_of_mem_admissible_inter_tree`,
  `eq_reconstructedGraph_of_reducedWeightedLaplacianOption_eq`.

## Source correspondence

- `Final_main.tex` (`arXiv:1802.06027v3`):
  - Section II-B (Lemma 2): entrywise resistance inequalities and level-set identities.
  - Section III-A (Eq. (10), Eq. (11)): characterization of reduced weighted tree Laplacians via
    `admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet`.

## Formalization notes

In `arXiv:1802.06027v3` (`Final_main.tex`, Section II-B, Lemma 2(iii)), for
`n ∈ N_m^k` and `s ∈ N_m^{k+1}` it is written that
`[R_o]_{mn} = [R_o]_{ms} + r_{(\alpha_m^k,\alpha_m^{k+1})} > [R_o]_{ms}`. Because
`A_m ∩ A_n = A_{\alpha_m^k}` is a strict subset of `A_m ∩ A_s = A_{\alpha_m^{k+1}}`, the
reversed relation `[R_o]_{ms} = [R_o]_{mn} + r_{(\alpha_m^k,\alpha_m^{k+1})} > [R_o]_{mn}` holds
instead (witnessed by `erratum_lemma2_iii_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open Matrix SimpleGraph ElectricalNetwork

/-! ### Level Resistance Sums and Lemma 2 -/

section LevelResistanceSum

variable {V : Type*} [Fintype V]

/-- Cumulative edge resistance along the unique root path from `o` to `hG.ancestorAt o m k`. -/
noncomputable def levelResistanceSum {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (o m : V) (k : ℕ) : ℝ := by
  classical
  exact ∑ u : V,
    if u ≠ o ∧ hG.IsAncestor o u (ancestorAt hG o m k) then
      w s(hG.treeParent o u, u)
    else 0

theorem levelResistanceSum_def {G : SimpleGraph V} (hG : G.IsTree) (w : Sym2 V → ℝ)
    (o m : V) (k : ℕ) [∀ u : V, Decidable (u ≠ o ∧ hG.IsAncestor o u (ancestorAt hG o m k))] :
    levelResistanceSum hG w o m k = ∑ u : V,
      if u ≠ o ∧ hG.IsAncestor o u (ancestorAt hG o m k) then
        w s(hG.treeParent o u, u)
      else 0 := by
  dsimp [levelResistanceSum]; congr!

@[simp]
theorem levelResistanceSum_zero {G : SimpleGraph V} (hG : G.IsTree) (w : Sym2 V → ℝ)
    (o m : V) : levelResistanceSum hG w o m 0 = 0 := by
  classical
  rw [levelResistanceSum_def]
  refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun ⟨hne, hanc⟩ ↦ ?_
  rw [ancestorAt_zero hG, hG.isAncestor_root_iff] at hanc
  exact absurd hanc hne

/-- Step identity for `levelResistanceSum`: advancing from depth `k` to `k + 1` along `o ↝ m`
adds the resistance of edge `(α_m^k, α_m^{k+1})`. -/
theorem levelResistanceSum_succ {G : SimpleGraph V} (hG : G.IsTree) (w : Sym2 V → ℝ)
    {o m : V} {k : ℕ} (hk : k < G.vertexLength o m) :
    levelResistanceSum hG w o m (k + 1) =
      levelResistanceSum hG w o m k +
        w s(ancestorAt hG o m k, ancestorAt hG o m (k + 1)) := by
  classical
  rw [levelResistanceSum_def, levelResistanceSum_def]
  set ak := ancestorAt hG o m k
  set ak1 := ancestorAt hG o m (k + 1)
  have hak1_ne : ak1 ≠ o := ancestorAt_ne_root_of_pos hG (Nat.succ_pos k) hk
  have hpar : hG.treeParent o ak1 = ak := treeParent_ancestorAt_succ hG hk
  have hak1_not_anc : ¬ hG.IsAncestor o ak1 ak := fun hanc ↦ by
    have hle := hG.vertexLength_le_of_isAncestor hanc
    have h1 : G.vertexLength o ak1 = k + 1 := vertexLength_ancestorAt hG hk
    have h2 : G.vertexLength o ak = k := vertexLength_ancestorAt hG hk.le
    omega
  have hsplit : ∀ u : V,
      (if u ≠ o ∧ hG.IsAncestor o u ak1 then w s(hG.treeParent o u, u) else 0) =
        (if u ≠ o ∧ hG.IsAncestor o u ak then w s(hG.treeParent o u, u) else 0) +
          if u = ak1 then w s(ak, ak1) else 0 := fun u ↦ by
    by_cases heq : u = ak1
    · subst heq
      have hrefl : hG.IsAncestor o ak1 ak1 := hG.isAncestor_refl o ak1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hak1_ne, hrefl⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hak1_not_anc),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add, hpar]
    · have hiff : hG.IsAncestor o u ak1 ↔ hG.IsAncestor o u ak := by
        rw [hG.isAncestor_iff_eq_or_isAncestor_treeParent hak1_ne, hpar]
        simp [heq]
      simp [heq, hiff]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Strict monotonicity of `k ↦ hG.levelResistanceSum w o m k` on `{0, ..., G.vertexLength o m}`
when all edges of `G` have strictly positive weight. -/
theorem levelResistanceSum_strictMono {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {o m : V} {j k : ℕ}
    (hjk : j < k) (hk : k ≤ G.vertexLength o m) :
    levelResistanceSum hG w o m j < levelResistanceSum hG w o m k := by
  have hk_step : ∀ {i : ℕ}, i < G.vertexLength o m →
      levelResistanceSum hG w o m i < levelResistanceSum hG w o m (i + 1) := fun hi ↦ by
    rw [levelResistanceSum_succ hG w hi]
    exact lt_add_of_pos_right _ (hw _ (G.mem_edgeSet.mpr (adj_ancestorAt_succ hG hi)))
  refine Nat.le_induction (fun hk' ↦ hk_step (by omega))
    (fun i _ ih hi_le ↦ (ih (by omega)).trans (hk_step (by omega))) k hjk hk

/-- Injectivity of `k ↦ hG.levelResistanceSum w o m k` on `{0, ..., G.vertexLength o m}` under
strictly positive edge weights. -/
theorem levelResistanceSum_eq_iff {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {o m : V} {j k : ℕ}
    (hj : j ≤ G.vertexLength o m) (hk : k ≤ G.vertexLength o m) :
    levelResistanceSum hG w o m j = levelResistanceSum hG w o m k ↔ j = k := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd heq (levelResistanceSum_strictMono hG hw hlt hk).ne
  · rfl
  · exact absurd heq.symm (levelResistanceSum_strictMono hG hw hgt hj).ne

/-- Exact level-set entry formula: if `n.1 ∈ hG.levelSet o m.1 k`, then `[R_o]_{mn}` equals
`hG.levelResistanceSum w o m.1 k`. -/
theorem treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet {G : SimpleGraph V}
    (hG : G.IsTree) (w : Sym2 V → ℝ) {o : V} {m n : {v : V // v ≠ o}} {k : ℕ}
    (hn : n.1 ∈ levelSet hG o m.1 k) :
    treeResistanceMatrix hG w o m n = levelResistanceSum hG w o m.1 k := by
  classical
  rw [treeResistanceMatrix_apply, levelResistanceSum_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hiff := isAncestor_inter_eq_of_mem_levelSet hG hn u
  by_cases ho : u = o
  · simp [ho]
  · simp [ho, hiff]

/-- Diagonal resistance entry `[R_o]_{mm}` equals `hG.levelResistanceSum w o m.1 (d_m)`. -/
theorem treeResistanceMatrix_self_eq_levelResistanceSum {G : SimpleGraph V}
    (hG : G.IsTree) (w : Sym2 V → ℝ) (o : V) (m : {v : V // v ≠ o}) :
    treeResistanceMatrix hG w o m m = levelResistanceSum hG w o m.1 (G.vertexLength o m.1) :=
  treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w
    (by simpa only [ancestorAt_vertexLength hG] using
      ancestorAt_mem_levelSet hG (o := o) (m := m.1) (k := G.vertexLength o m.1) le_rfl)

end LevelResistanceSum

section Lemma2

variable {V : Type*} [Fintype V]

/-- Entrywise diagonal bound `[R_o]_{mn} ≤ [R_o]_{mm}` when all edge resistances are
nonnegative. -/
theorem treeResistanceMatrix_le_diag {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (o : V) (m n : {v : V // v ≠ o}) :
    treeResistanceMatrix hG w o m n ≤ treeResistanceMatrix hG w o m m := by
  classical
  rw [treeResistanceMatrix_apply, treeResistanceMatrix_apply]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hu : u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1
  · simp only [hu, and_self, le_refl]
  · simp only [hu, ↓reduceIte]
    split_ifs with h
    · exact hw _ (G.mem_edgeSet.mpr (hG.adj_treeParent h.1))
    · exact le_rfl

/-- Strict off-diagonal bound `[R_o]_{mn} < [R_o]_{mm}` whenever `m` is a rooted leaf, `n ≠ m`,
and all edge resistances are strictly positive. -/
theorem treeResistanceMatrix_lt_diag_of_isRootedLeaf {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {o : V} {m n : {v : V // v ≠ o}}
    (hm : IsRootedLeaf hG o m.1) (hne : n ≠ m) :
    treeResistanceMatrix hG w o m n < treeResistanceMatrix hG w o m m := by
  classical
  rw [treeResistanceMatrix_apply, treeResistanceMatrix_apply]
  refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨m.1, Finset.mem_univ m.1, ?_⟩
  · by_cases hu : u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1
    · simp only [hu, and_self, le_refl]
    · simp only [hu, ↓reduceIte]
      split_ifs with h
      · exact (hw _ (G.mem_edgeSet.mpr (hG.adj_treeParent h.1))).le
      · exact le_rfl
  · have hnot : ¬ hG.IsAncestor o m.1 n.1 := fun hanc ↦ by
      have hsec : n.1 ∈ hG.sector o m.1 := hanc
      rw [(isRootedLeaf_iff_sector_eq_singleton hG).mp hm, Set.mem_singleton_iff] at hsec
      exact hne (Subtype.ext hsec)
    have hfalse : ¬ (m.1 ≠ o ∧ hG.IsAncestor o m.1 m.1 ∧ hG.IsAncestor o m.1 n.1) :=
      fun h ↦ hnot h.2.2
    have htrue : m.1 ≠ o ∧ hG.IsAncestor o m.1 m.1 ∧ hG.IsAncestor o m.1 m.1 :=
      ⟨m.2, hG.isAncestor_refl o m.1, hG.isAncestor_refl o m.1⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse),
      ite_eq_left_iff.mpr (fun h ↦ absurd htrue h)]
    exact hw _ (G.mem_edgeSet.mpr (hG.adj_treeParent m.2))

/-- Under strictly positive edge weights, two non-root nodes `n` and `s` lie in the same level
set `N_m^k` iff `[R_o]_{mn} = [R_o]_{ms}`. -/
theorem treeResistanceMatrix_eq_iff_exists_mem_levelSet {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (o : V) (m n s : {v : V // v ≠ o}) :
    (∃ k : ℕ, n.1 ∈ levelSet hG o m.1 k ∧ s.1 ∈ levelSet hG o m.1 k) ↔
      treeResistanceMatrix hG w o m n = treeResistanceMatrix hG w o m s := by
  constructor
  · rintro ⟨k, hn, hs⟩
    rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hn,
      treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hs]
  · intro heq
    obtain ⟨kn, hkn, -⟩ := existsUnique_mem_levelSet hG o m.1 n.1
    obtain ⟨ks, hks, -⟩ := existsUnique_mem_levelSet hG o m.1 s.1
    rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hkn,
      treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hks] at heq
    have hlen_n := mem_levelSet_imp_le hG hkn
    have hlen_s := mem_levelSet_imp_le hG hks
    obtain rfl := (levelResistanceSum_eq_iff hG hw hlen_n hlen_s).mp heq
    exact ⟨kn, hkn, hks⟩

/-- Zero-entry characterization for the `0`-th level set: `[R_o]_{mn} = 0` iff `n ∈ N_m^0`. -/
theorem treeResistanceMatrix_eq_zero_iff {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (o : V) (m n : {v : V // v ≠ o}) :
    treeResistanceMatrix hG w o m n = 0 ↔ n.1 ∈ levelSet hG o m.1 0 := by
  constructor
  · intro h0
    obtain ⟨k, hk, -⟩ := existsUnique_mem_levelSet hG o m.1 n.1
    rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hk,
      ← levelResistanceSum_zero hG w o m.1] at h0
    have hkeq := (levelResistanceSum_eq_iff hG hw (mem_levelSet_imp_le hG hk)
      (Nat.zero_le _)).mp h0
    rwa [hkeq] at hk
  · intro hn
    rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hn,
      levelResistanceSum_zero hG]

/-- Adjacent-level resistance increment: if `n ∈ N_m^k` and `s ∈ N_m^{k+1}` with `k < d_m`,
then `[R_o]_{ms} = [R_o]_{mn} + w s(α_m^k, α_m^{k+1})`. -/
theorem treeResistanceMatrix_mem_levelSet_succ {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) {o : V} {m n s : {v : V // v ≠ o}} {k : ℕ}
    (hk : k < G.vertexLength o m.1) (hn : n.1 ∈ levelSet hG o m.1 k)
    (hs : s.1 ∈ levelSet hG o m.1 (k + 1)) :
    treeResistanceMatrix hG w o m s =
      treeResistanceMatrix hG w o m n +
        w s(ancestorAt hG o m.1 k, ancestorAt hG o m.1 (k + 1)) := by
  rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hs,
    treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hn,
    levelResistanceSum_succ hG w hk]

/-- Base case `k = 0` of the adjacent-level resistance increment: if `0 < d_m` and `s ∈ N_m^1`,
then `[R_o]_{ms} = w s(o, α_m^1)`. -/
theorem treeResistanceMatrix_mem_levelSet_one {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) {o : V} {m s : {v : V // v ≠ o}} (hm : 0 < G.vertexLength o m.1)
    (hs : s.1 ∈ levelSet hG o m.1 1) :
    treeResistanceMatrix hG w o m s = w s(o, ancestorAt hG o m.1 1) := by
  rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG w hs,
    levelResistanceSum_succ hG w hm, levelResistanceSum_zero hG, zero_add, ancestorAt_zero hG]

end Lemma2

section OptionLemma2

variable {N : Type*} [Fintype N]

/-- `Option N` specialization of `IsTree.treeResistanceMatrix_le_diag`. -/
theorem treeResistanceMatrixOption_le_diag {G : SimpleGraph (Option N)} (hG : G.IsTree)
    {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (m n : N) :
    treeResistanceMatrixOption hG w m n ≤ treeResistanceMatrixOption hG w m m :=
  treeResistanceMatrix_le_diag hG hw none
    (optionNoneEquiv N m) (optionNoneEquiv N n)

/-- `Option N` specialization of `IsTree.treeResistanceMatrix_lt_diag_of_isRootedLeaf`. -/
theorem treeResistanceMatrixOption_lt_diag_of_isRootedLeaf {G : SimpleGraph (Option N)}
    (hG : G.IsTree) {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {m n : N}
    (hm : IsRootedLeaf hG none (some m)) (hne : n ≠ m) :
    treeResistanceMatrixOption hG w m n < treeResistanceMatrixOption hG w m m :=
  treeResistanceMatrix_lt_diag_of_isRootedLeaf hG hw
    (m := optionNoneEquiv N m) (n := optionNoneEquiv N n)
    hm (fun h ↦ hne ((optionNoneEquiv N).injective h))

/-- `Option N` specialization of `IsTree.treeResistanceMatrix_eq_iff_exists_mem_levelSet`. -/
theorem treeResistanceMatrixOption_eq_iff_exists_mem_levelSet
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (m n s : N) :
    (∃ k : ℕ, (some n : Option N) ∈ levelSet hG none (some m) k ∧
        (some s : Option N) ∈ levelSet hG none (some m) k) ↔
      treeResistanceMatrixOption hG w m n = treeResistanceMatrixOption hG w m s :=
  treeResistanceMatrix_eq_iff_exists_mem_levelSet hG hw none
    (optionNoneEquiv N m)
    (optionNoneEquiv N n)
    (optionNoneEquiv N s)

/-- `Option N` specialization of `IsTree.treeResistanceMatrix_eq_zero_iff`. -/
theorem treeResistanceMatrixOption_eq_zero_iff {G : SimpleGraph (Option N)}
    (hG : G.IsTree) {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (m n : N) :
    treeResistanceMatrixOption hG w m n = 0 ↔
      (some n : Option N) ∈ levelSet hG none (some m) 0 :=
  treeResistanceMatrix_eq_zero_iff hG hw none
    (optionNoneEquiv N m) (optionNoneEquiv N n)

/-- `Option N` specialization of `IsTree.treeResistanceMatrix_mem_levelSet_succ`. -/
theorem treeResistanceMatrixOption_mem_levelSet_succ {G : SimpleGraph (Option N)}
    (hG : G.IsTree) (w : Sym2 (Option N) → ℝ) {m n s : N} {k : ℕ}
    (hk : k < G.vertexLength none (some m))
    (hn : (some n : Option N) ∈ levelSet hG none (some m) k)
    (hs : (some s : Option N) ∈ levelSet hG none (some m) (k + 1)) :
    treeResistanceMatrixOption hG w m s =
      treeResistanceMatrixOption hG w m n +
        w s(ancestorAt hG none (some m) k, ancestorAt hG none (some m) (k + 1)) :=
  treeResistanceMatrix_mem_levelSet_succ hG w
    (m := optionNoneEquiv N m)
    (n := optionNoneEquiv N n)
    (s := optionNoneEquiv N s) hk hn hs

/-- `Option N` specialization of `IsTree.treeResistanceMatrix_mem_levelSet_one`. -/
theorem treeResistanceMatrixOption_mem_levelSet_one {G : SimpleGraph (Option N)}
    (hG : G.IsTree) (w : Sym2 (Option N) → ℝ) {m s : N}
    (hm : 0 < G.vertexLength none (some m))
    (hs : (some s : Option N) ∈ levelSet hG none (some m) 1) :
    treeResistanceMatrixOption hG w m s = w s(none, ancestorAt hG none (some m) 1) :=
  treeResistanceMatrix_mem_levelSet_one hG w
    (m := optionNoneEquiv N m)
    (s := optionNoneEquiv N s) hm hs

private lemma vertexLength_eq_card_posVals {G : SimpleGraph (Option N)} (hG : G.IsTree)
    {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (m : N) :
    G.vertexLength none (some m) =
      ((Finset.univ.image fun n : N ↦ treeResistanceMatrixOption hG w m n).erase 0).card := by
  classical
  have himg : (Finset.univ.image fun n : N ↦ treeResistanceMatrixOption hG w m n).erase 0 =
      (Finset.Icc 1 (G.vertexLength none (some m))).image
        (levelResistanceSum hG w none (some m)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨hx0, n, rfl⟩
      obtain ⟨k, hnk, -⟩ := existsUnique_mem_levelSet hG none (some m) (some n)
      have hk_le : k ≤ G.vertexLength none (some m) := mem_levelSet_imp_le hG hnk
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        subst hk'
        exact hx0 ((treeResistanceMatrixOption_eq_zero_iff hG hw m n).mpr hnk)
      exact ⟨k, ⟨hk_pos, hk_le⟩, (treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG
        (m := optionNoneEquiv N m) (n := optionNoneEquiv N n)
        w hnk).symm⟩
    · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
      have hne : ancestorAt hG none (some m) k ≠ none :=
        ancestorAt_ne_root_of_pos hG hk1 hkd
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
      have hmem : (some n : Option N) ∈ levelSet hG none (some m) k := by
        rw [← hn]; exact ancestorAt_mem_levelSet hG hkd
      have hpos : 0 < levelResistanceSum hG w none (some m) k := by
        rw [← levelResistanceSum_zero hG w none (some m)]
        exact levelResistanceSum_strictMono hG hw hk1 hkd
      refine ⟨hpos.ne', n, ?_⟩
      exact treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG
        (m := optionNoneEquiv N m) (n := optionNoneEquiv N n)
        w hmem
  rw [himg, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro j hj k hk heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj hk
    exact (levelResistanceSum_eq_iff hG hw hj.2 hk.2).mp heq

private lemma mem_levelSet_pos_iff_card_filter_lt {G : SimpleGraph (Option N)} (hG : G.IsTree)
    {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (m n : N) {k : ℕ} (hk : 1 ≤ k) :
    (some n : Option N) ∈ levelSet hG none (some m) k ↔
      0 < treeResistanceMatrixOption hG w m n ∧
        (((Finset.univ.image fun u : N ↦ treeResistanceMatrixOption hG w m u).erase 0).filter
          (· < treeResistanceMatrixOption hG w m n)).card + 1 = k := by
  classical
  have heq_filter : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ G.vertexLength none (some m)),
      ((Finset.univ.image fun u : N ↦ treeResistanceMatrixOption hG w m u).erase 0).filter
          (· < levelResistanceSum hG w none (some m) j) =
        (Finset.Ico 1 j).image (levelResistanceSum hG w none (some m)) := by
    intro j hj1 hjd
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx0, u, rfl⟩, hlt⟩
      obtain ⟨ju, hju, -⟩ := existsUnique_mem_levelSet hG none (some m) (some u)
      have hju_pos : 1 ≤ ju := by
        by_contra h0
        have hju0 : ju = 0 := by omega
        subst hju0
        exact hx0 ((treeResistanceMatrixOption_eq_zero_iff hG hw m u).mpr hju)
      have hfu : treeResistanceMatrixOption hG w m u =
          levelResistanceSum hG w none (some m) ju :=
        treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG
          (m := optionNoneEquiv N m) (n := optionNoneEquiv N u)
          w hju
      rw [hfu] at hlt
      have hjuj : ju < j := by
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | rfl
        · exact absurd hlt (not_lt.mpr (levelResistanceSum_strictMono hG hw hgt
            (mem_levelSet_imp_le hG hju)).le)
        · exact lt_irrefl _ hlt
      exact ⟨ju, ⟨hju_pos, hjuj⟩, hfu.symm⟩
    · rintro ⟨ju, ⟨hju1, hjuj⟩, rfl⟩
      have hju_le : ju ≤ G.vertexLength none (some m) := hjuj.le.trans hjd
      have hne : ancestorAt hG none (some m) ju ≠ none :=
        ancestorAt_ne_root_of_pos hG hju1 hju_le
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
      have hmem : (some u : Option N) ∈ levelSet hG none (some m) ju := by
        rw [← hu]; exact ancestorAt_mem_levelSet hG hju_le
      have hpos : 0 < levelResistanceSum hG w none (some m) ju := by
        rw [← levelResistanceSum_zero hG w none (some m)]
        exact levelResistanceSum_strictMono hG hw hju1 hju_le
      refine ⟨⟨hpos.ne', u, ?_⟩, levelResistanceSum_strictMono hG hw hjuj hjd⟩
      exact treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG
        (m := optionNoneEquiv N m) (n := optionNoneEquiv N u)
        w hmem
  constructor
  · intro hn
    have hk_le : k ≤ G.vertexLength none (some m) := mem_levelSet_imp_le hG hn
    have hfn : treeResistanceMatrixOption hG w m n =
        levelResistanceSum hG w none (some m) k :=
      treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG
        (m := optionNoneEquiv N m) (n := optionNoneEquiv N n)
        w hn
    have hpos : 0 < treeResistanceMatrixOption hG w m n := by
      rw [hfn, ← levelResistanceSum_zero hG w none (some m)]
      exact levelResistanceSum_strictMono hG hw hk hk_le
    refine ⟨hpos, ?_⟩
    rw [hfn, heq_filter hk hk_le, Finset.card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro a ha b hb heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      exact (levelResistanceSum_eq_iff hG hw (ha.2.le.trans hk_le) (hb.2.le.trans hk_le)).mp heq
  · rintro ⟨hpos, hcard⟩
    obtain ⟨kn, hkn, -⟩ := existsUnique_mem_levelSet hG none (some m) (some n)
    have hkn_pos : 1 ≤ kn := by
      by_contra h0
      have hkn0 : kn = 0 := by omega
      subst hkn0
      exact hpos.ne' ((treeResistanceMatrixOption_eq_zero_iff hG hw m n).mpr hkn)
    have hkn_le : kn ≤ G.vertexLength none (some m) := mem_levelSet_imp_le hG hkn
    have hfn : treeResistanceMatrixOption hG w m n =
        levelResistanceSum hG w none (some m) kn :=
      treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hG
        (m := optionNoneEquiv N m) (n := optionNoneEquiv N n)
        w hkn
    rw [hfn, heq_filter hkn_pos hkn_le, Finset.card_image_of_injOn, Nat.card_Ico] at hcard
    · have hkeq : kn = k := by omega
      rwa [← hkeq]
    · intro a ha b hb heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      exact (levelResistanceSum_eq_iff hG hw (ha.2.le.trans hkn_le)
        (hb.2.le.trans hkn_le)).mp heq

/-- If two weighted trees `(G, w)` and `(G', w')` on `Option N` have identical `m`-th column in
their resistance matrices, then `m` has the same depth and the same level sets in `G` and `G'`. -/
theorem eq_levelSet_of_treeResistanceMatrixOption_eq_col
    {G G' : SimpleGraph (Option N)} (hG : G.IsTree) (hG' : G'.IsTree)
    {w w' : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (hw' : ∀ e ∈ G'.edgeSet, 0 < w' e) (m : N)
    (hcol : ∀ n : N, treeResistanceMatrixOption hG w m n = treeResistanceMatrixOption hG' w' m n) :
    G.vertexLength none (some m) = G'.vertexLength none (some m) ∧
      ∀ k : ℕ, levelSet hG none (some m) k = levelSet hG' none (some m) k := by
  have hcol_fn : (fun n : N ↦ treeResistanceMatrixOption hG w m n) =
      fun n : N ↦ treeResistanceMatrixOption hG' w' m n := funext hcol
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [vertexLength_eq_card_posVals hG hw m, vertexLength_eq_card_posVals hG' hw' m, hcol_fn]
  · ext u
    cases u with
    | none =>
      have hroot : ∀ {H : SimpleGraph (Option N)} (hH : H.IsTree),
          (none : Option N) ∈ levelSet hH none (some m) k ↔ k = 0 := fun hH ↦ by
        refine ⟨fun h ↦ ?_, fun hk0 ↦ hk0 ▸ root_mem_levelSet_zero hH none (some m)⟩
        by_contra hk0
        exact Set.disjoint_left.mp (disjoint_levelSet hH none (some m) hk0) h
          (root_mem_levelSet_zero hH none (some m))
      rw [hroot hG, hroot hG']
    | some n =>
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [← treeResistanceMatrixOption_eq_zero_iff hG hw m n,
          ← treeResistanceMatrixOption_eq_zero_iff hG' hw' m n, hcol n]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        rw [mem_levelSet_pos_iff_card_filter_lt hG hw m n hk1,
          mem_levelSet_pos_iff_card_filter_lt hG' hw' m n hk1, hcol_fn, hcol n]

end OptionLemma2

/-! ### Lemma 2(iii) Erratum Witness -/

section Lemma2ErratumWitness

/-- The 3-vertex path graph `pathGraph 3` is a tree. -/
theorem isTree_pathGraph_three : (pathGraph 3).IsTree :=
  isTree_pathGraph_add_one 2

/-- Counterexample on `pathGraph 3` rooted at `0` with unit resistances `w = 1`, leaf `m = 2`,
`n = 1 ∈ N_2^1`, and `s = 2 ∈ N_2^2`: `[R_o]_{mn} = 1 < 2 = [R_o]_{ms}` and
`[R_o]_{mn} ≠ [R_o]_{ms} + w s(α_m^1, α_m^2)`. -/
theorem erratum_lemma2_iii_counterexample :
    let G := pathGraph 3
    let hG : G.IsTree := isTree_pathGraph_three
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let m : {v : Fin 3 // v ≠ 0} := ⟨2, by decide⟩
    let n : {v : Fin 3 // v ≠ 0} := ⟨1, by decide⟩
    let s : {v : Fin 3 // v ≠ 0} := ⟨2, by decide⟩
    (∀ e ∈ G.edgeSet, 0 < w e) ∧
      n.1 ∈ levelSet hG 0 m.1 1 ∧ s.1 ∈ levelSet hG 0 m.1 2 ∧
      treeResistanceMatrix hG w 0 m n = 1 ∧
      treeResistanceMatrix hG w 0 m s = 2 ∧
      treeResistanceMatrix hG w 0 m n < treeResistanceMatrix hG w 0 m s ∧
      treeResistanceMatrix hG w 0 m n ≠
        treeResistanceMatrix hG w 0 m s + w s(ancestorAt hG 0 m.1 1, ancestorAt hG 0 m.1 2) := by
  classical
  intro G hG w m n s
  have hw : ∀ e ∈ G.edgeSet, 0 < w e := fun _ _ ↦ one_pos
  have hadj01 : G.Adj (0 : Fin 3) 1 := by simp [G, pathGraph_adj]
  have hadj12 : G.Adj (1 : Fin 3) 2 := by simp [G, pathGraph_adj]
  let p02 : G.Walk (0 : Fin 3) 2 := Walk.cons hadj01 (Walk.cons hadj12 Walk.nil)
  have hp02_path : p02.IsPath := by
    rw [Walk.isPath_def]
    change [0, 1, 2].Nodup
    decide
  have hu2 : hG.uniquePath (0 : Fin 3) 2 = p02 := (hG.uniquePath_eq_of_isPath hp02_path).symm
  have ha1 : ancestorAt hG 0 m.1 1 = 1 := by
    change ancestorAt hG 0 2 1 = 1
    rw [ancestorAt_def, hu2]
    rfl
  have ha2 : ancestorAt hG 0 m.1 2 = 2 := by
    change ancestorAt hG 0 2 2 = 2
    rw [ancestorAt_def, hu2]
    rfl
  have hlen2 : G.vertexLength 0 m.1 = 2 := by
    change G.dist (0 : Fin 3) 2 = 2
    rw [← hG.uniquePath_length_eq_dist, hu2]
    rfl
  have hn_mem : n.1 ∈ levelSet hG 0 m.1 1 := by
    have hmem := ancestorAt_mem_levelSet hG (o := (0 : Fin 3)) (m := m.1) (k := 1) (by omega)
    simpa [n, ha1] using hmem
  have hs_mem : s.1 ∈ levelSet hG 0 m.1 2 := by
    have hmem := ancestorAt_mem_levelSet hG (o := (0 : Fin 3)) (m := m.1) (k := 2) (by omega)
    simpa [s, ha2] using hmem
  have hrmn : treeResistanceMatrix hG w 0 m n = 1 := by
    rw [treeResistanceMatrix_mem_levelSet_one hG w (by omega : 0 < G.vertexLength 0 m.1) hn_mem]
  have hrms : treeResistanceMatrix hG w 0 m s = 2 := by
    rw [treeResistanceMatrix_mem_levelSet_succ hG w (by omega : 1 < G.vertexLength 0 m.1)
      hn_mem hs_mem, hrmn]
    norm_num [w]
  refine ⟨hw, hn_mem, hs_mem, hrmn, hrms, by linarith, ?_⟩
  rw [hrmn, hrms]
  norm_num [w]

end Lemma2ErratumWitness

/-! ### Bridge Between Rooted Trees and `mcM ∩ mcT` -/

section TreeToAdmissibleAndBack

variable {N : Type*} [Fintype N]

private lemma card_filter_adj_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = 2 * G.edgeFinset.card := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hprod : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card =
      ∑ v : V, (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]
  rw [hprod]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

private lemma sum_reducedWeightedLaplacianOption_row (G : SimpleGraph (Option N))
    [DecidableRel G.Adj] (w : Sym2 (Option N) → ℝ) (n : N) :
    ∑ m : N, reducedWeightedLaplacianOption G w n m =
      if G.Adj (some n) none then (w s(some n, none))⁻¹ else 0 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    reducedWeightedLaplacianOption_apply_self, Fintype.sum_option]
  have hoff_sum : ∑ m ∈ Finset.univ.erase n, reducedWeightedLaplacianOption G w n m =
      -(∑ m ∈ Finset.univ.erase n,
        if G.Adj (some n) (some m) then (w s(some n, some m))⁻¹ else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [reducedWeightedLaplacianOption_apply_of_ne G w (Finset.ne_of_mem_erase hm).symm]
    split_ifs <;> ring
  have hsplit : ∑ m : N, (if G.Adj (some n) (some m) then (w s(some n, some m))⁻¹ else 0) =
      ∑ m ∈ Finset.univ.erase n,
        (if G.Adj (some n) (some m) then (w s(some n, some m))⁻¹ else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp
  rw [hoff_sum, hsplit]
  ring

/-- The off-diagonal entries of `laplacianLift (reducedWeightedLaplacianOption G w)` recover the
edges of `G` with weights `-(w s(u, v))⁻¹`. -/
theorem laplacianLift_reducedWeightedLaplacianOption_apply_ne (G : SimpleGraph (Option N))
    [DecidableRel G.Adj] (w : Sym2 (Option N) → ℝ) {u v : Option N} (huv : u ≠ v) :
    laplacianLift (reducedWeightedLaplacianOption G w) u v =
      if G.Adj u v then -(w s(u, v))⁻¹ else 0 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some j =>
      rw [laplacianLift_none_some]
      have hsymm := reducedWeightedLaplacianOption_isSymm G w
      have heq : ∑ i : N, reducedWeightedLaplacianOption G w i j =
          ∑ i : N, reducedWeightedLaplacianOption G w j i :=
        Finset.sum_congr rfl fun i _ ↦ by
          simpa [transpose_apply] using congrFun (congrFun hsymm j) i
      rw [heq, sum_reducedWeightedLaplacianOption_row]
      by_cases hadj : G.Adj none (some j)
      · simp [hadj, hadj.symm, Sym2.eq_swap]
      · have hnot : ¬ G.Adj (some j) none := fun h ↦ hadj h.symm
        simp [hadj, hnot]
  | some i =>
    cases v with
    | none =>
      rw [laplacianLift_some_none, sum_reducedWeightedLaplacianOption_row]
      split_ifs <;> ring
    | some j =>
      rw [laplacianLift_some_some,
        reducedWeightedLaplacianOption_apply_of_ne G w (fun h ↦ huv (congrArg Option.some h))]

/-- For any tree `(G, none)` on `Option N` with strictly positive edge weights `w` respecting the
zero entries of prior `Γ`, `reducedWeightedLaplacianOption G w` lies in `mcM(Γ) ∩ mcT`. -/
theorem reducedWeightedLaplacianOption_mem_admissible_inter_tree
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {Γ : Matrix (Option N) (Option N) ℝ}
    (hcompat : ∀ u v : Option N, Γ u v = 0 → ¬ G.Adj u v) :
    reducedWeightedLaplacianOption G w ∈
      admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet := by
  classical
  let Θ := reducedWeightedLaplacianOption G w
  have hoff : Θ ∈ offDiagPriorSet Γ := fun m n hmn ↦ by
    refine ⟨fun _ ↦ ?_, fun h0 ↦ ?_⟩
    · dsimp only [Θ]
      rw [reducedWeightedLaplacianOption_apply_of_ne G w hmn]
      split_ifs with hadj
      · exact neg_nonpos.mpr (inv_nonneg.mpr (hw _ (G.mem_edgeSet.mpr hadj)).le)
      · exact le_rfl
    · dsimp only [Θ]
      rw [reducedWeightedLaplacianOption_apply_of_ne G w hmn]
      exact ite_eq_right_iff.mpr fun hadj ↦ absurd hadj (hcompat (some m) (some n) h0)
  have hsub : Θ ∈ substationPriorSet Γ := fun n ↦ by
    dsimp only [Θ]
    rw [sum_reducedWeightedLaplacianOption_row]
    refine ⟨fun _ ↦ ?_, fun h0 ↦ ?_⟩
    · split_ifs with hadj
      · exact inv_nonneg.mpr (hw _ (G.mem_edgeSet.mpr hadj)).le
      · exact le_rfl
    · exact ite_eq_right_iff.mpr fun hadj ↦ absurd hadj.symm (hcompat none (some n) h0)
  have hcard : offDiagSupportCard (laplacianLift Θ) = 2 * Fintype.card N := by
    rw [offDiagSupportCard_def]
    have hset : (Finset.univ.filter fun p : Option N × Option N ↦
          p.1 ≠ p.2 ∧ laplacianLift Θ p.1 p.2 ≠ 0) =
        Finset.univ.filter fun p : Option N × Option N ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hnz⟩
        dsimp only [Θ] at hnz
        rw [laplacianLift_reducedWeightedLaplacianOption_apply_ne G w hne] at hnz
        by_contra hadj
        simp [hadj] at hnz
      · intro hadj
        refine ⟨hadj.ne, ?_⟩
        dsimp only [Θ]
        rw [laplacianLift_reducedWeightedLaplacianOption_apply_ne G w hadj.ne]
        simp [hadj, (hw _ (G.mem_edgeSet.mpr hadj)).ne']
    rw [hset, card_filter_adj_eq_two_mul_card_edgeFinset G]
    have htree_card := hG.card_edgeFinset
    rw [Fintype.card_option] at htree_card
    omega
  refine ⟨⟨hoff, hsub, reducedWeightedLaplacianOption_isSymm G w⟩,
    ⟨hcard, posDef_reducedWeightedLaplacianOption hG hw⟩⟩

/-- Any graph `G : SimpleGraph (Option N)` whose reduced weighted Laplacian is positive definite is
connected. -/
theorem connected_of_reducedWeightedLaplacianOption_posDef (G : SimpleGraph (Option N))
    {w : Sym2 (Option N) → ℝ} (hpd : (reducedWeightedLaplacianOption G w).PosDef) :
    G.Connected := by
  classical
  have hpre : G.Preconnected := by
    by_contra hnot
    rw [Preconnected] at hnot
    push Not at hnot
    obtain ⟨u, v, huv⟩ := hnot
    let C := G.connectedComponentMk none
    have hex : ∃ z : Option N, G.connectedComponentMk z ≠ C := by
      by_cases hu : G.connectedComponentMk u = C
      · exact ⟨v, fun hv ↦ huv (by rw [← ConnectedComponent.eq, hu, hv])⟩
      · exact ⟨u, hu⟩
    obtain ⟨z, hz⟩ := hex
    have hz_ne : z ≠ none := fun h ↦ hz (by rw [h])
    let x : Option N → ℝ := fun a ↦ if G.connectedComponentMk a = C then 0 else 1
    let y : N → ℝ := fun i ↦ x (some i)
    have hy_ne : y ≠ 0 := by
      obtain ⟨i₀, rfl⟩ := Option.ne_none_iff_exists'.mp hz_ne
      intro h0
      have hi := congrFun h0 i₀
      simp [y, x, hz] at hi
    have hquad_pos : 0 < y ⬝ᵥ (reducedWeightedLaplacianOption G w *ᵥ y) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hy_ne
    let fromN := fun e : G.edgeFinset ↦ e.1.out.1
    let toN := fun e : G.edgeFinset ↦ e.1.out.2
    have hor : IsEdgeOrientation G fromN toN := by
      refine ⟨fun e ↦ ?_, fun e₁ e₂ h ↦ Subtype.ext ?_, fun e he ↦ ?_⟩
      · have hm : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
        rwa [← G.mem_edgeSet, Sym2.mk_fst_out_snd_out]
      · simpa only [fromN, toN, Sym2.mk_fst_out_snd_out] using h
      · exact ⟨⟨e, G.mem_edgeFinset.mpr he⟩, Sym2.mk_fst_out_snd_out e⟩
    have hL : laplacianLift (reducedWeightedLaplacianOption G w) =
        ElectricalNetwork.busSusceptanceMatrix fromN toN
          (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹) := by
      rw [← paramLaplacian_reducedIncidenceOption_eq_reducedWeightedLaplacianOption hor w,
        laplacianLift_paramLaplacian_eq_busSusceptanceMatrix]
      congr 1; ext ℓ; rw [Pi.one_apply, one_div]
    have hx_none : x none = 0 := by simp [x, C]
    have hy_eq : (fun i : N ↦ x (some i) - x none) = y := by ext i; simp [y, hx_none]
    have hquad_zero : y ⬝ᵥ (reducedWeightedLaplacianOption G w *ᵥ y) = 0 := by
      rw [← hy_eq, ← dotProduct_laplacianLift_mulVec, hL,
        ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hcomp : G.connectedComponentMk (fromN ℓ) = G.connectedComponentMk (toN ℓ) :=
        ConnectedComponent.sound (hor.1 ℓ).reachable
      simp [x, hcomp]
    linarith
  exact ⟨hpre⟩

end TreeToAdmissibleAndBack

section TreeReconstruction

variable {N : Type*} [Fintype N]

/-- Graph reconstructed from the nonzero off-diagonal entries of `laplacianLift Θ`. -/
def reconstructedGraph (Θ : Matrix N N ℝ) : SimpleGraph (Option N) where
  Adj u v := u ≠ v ∧ (laplacianLift Θ u v ≠ 0 ∨ laplacianLift Θ v u ≠ 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem reconstructedGraph_adj_iff (Θ : Matrix N N ℝ) (u v : Option N) :
    (reconstructedGraph Θ).Adj u v ↔
      u ≠ v ∧ (laplacianLift Θ u v ≠ 0 ∨ laplacianLift Θ v u ≠ 0) := Iff.rfl

private lemma reconstructedGraph_adj_iff_of_isSymm {Θ : Matrix N N ℝ} (hSymm : Θ.IsSymm)
    (u v : Option N) :
    (reconstructedGraph Θ).Adj u v ↔ u ≠ v ∧ laplacianLift Θ u v ≠ 0 := by
  have hL : (laplacianLift Θ).IsSymm := laplacianLift_isSymm hSymm
  have hvu : laplacianLift Θ v u = laplacianLift Θ u v := by
    simpa [transpose_apply] using congrFun (congrFun hL u) v
  simp [reconstructedGraph_adj_iff, hvu]

/-- Symmetric edge-resistance map reconstructed from `laplacianLift Θ` via
`-((L u v + L v u) / 2)⁻¹` (equal to `-(laplacianLift Θ u v)⁻¹` whenever `Θ` is symmetric). -/
noncomputable def reconstructedResistance (Θ : Matrix N N ℝ) : Sym2 (Option N) → ℝ :=
  Sym2.lift ⟨fun u v ↦ (-(laplacianLift Θ u v + laplacianLift Θ v u) / 2)⁻¹,
    fun u v ↦ by dsimp only; rw [add_comm]⟩

theorem reconstructedResistance_mk (Θ : Matrix N N ℝ) (u v : Option N) :
    reconstructedResistance Θ s(u, v) =
      (-(laplacianLift Θ u v + laplacianLift Θ v u) / 2)⁻¹ := rfl

theorem reconstructedResistance_mk_of_isSymm {Θ : Matrix N N ℝ} (hSymm : Θ.IsSymm)
    (u v : Option N) :
    reconstructedResistance Θ s(u, v) = -(laplacianLift Θ u v)⁻¹ := by
  have hL : (laplacianLift Θ).IsSymm := laplacianLift_isSymm hSymm
  have hvu : laplacianLift Θ v u = laplacianLift Θ u v := by
    simpa [transpose_apply] using congrFun (congrFun hL u) v
  rw [reconstructedResistance_mk, hvu]
  have heq : -(laplacianLift Θ u v + laplacianLift Θ u v) / 2 = -laplacianLift Θ u v := by ring
  rw [heq, inv_neg]

private lemma laplacianLift_offDiag_nonpos {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ) {u v : Option N} (huv : u ≠ v) :
    laplacianLift Θ u v ≤ 0 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some j =>
      rw [laplacianLift_none_some]
      have heq : ∑ i : N, Θ i j = ∑ i : N, Θ j i := Finset.sum_congr rfl fun i _ ↦ by
        simpa [transpose_apply] using congrFun (congrFun hΘ.2.2 j) i
      rw [heq]
      exact neg_nonpos.mpr (rowSum_nonneg_of_mem_substationPriorSet hΓ hΘ.2.1 j)
  | some i =>
    cases v with
    | none =>
      rw [laplacianLift_some_none]
      exact neg_nonpos.mpr (rowSum_nonneg_of_mem_substationPriorSet hΓ hΘ.2.1 i)
    | some j =>
      rw [laplacianLift_some_some]
      exact offDiag_nonpos_of_mem_offDiagPriorSet hΓ hΘ.1 fun h ↦ huv (congrArg Option.some h)

/-- Every matrix `Θ ∈ mcM(Γ)` is the exact reduced weighted Laplacian of its reconstructed graph
`(reconstructedGraph Θ, reconstructedResistance Θ)`, with strictly positive edge resistances. -/
theorem reducedWeightedLaplacianOption_reconstructedGraph {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ) :
    reducedWeightedLaplacianOption (reconstructedGraph Θ) (reconstructedResistance Θ) = Θ ∧
      ∀ e ∈ (reconstructedGraph Θ).edgeSet, 0 < reconstructedResistance Θ e := by
  classical
  have hadj_iff := reconstructedGraph_adj_iff_of_isSymm hΘ.2.2
  have hwt_pos : ∀ e ∈ (reconstructedGraph Θ).edgeSet, 0 < reconstructedResistance Θ e := by
    intro e he
    rcases e with ⟨u, v⟩
    have huv : (reconstructedGraph Θ).Adj u v := he
    obtain ⟨hne, hnz⟩ := (hadj_iff u v).mp huv
    rw [reconstructedResistance_mk_of_isSymm hΘ.2.2]
    have hle := laplacianLift_offDiag_nonpos hΓ hΘ hne
    have hneg : 0 < -laplacianLift Θ u v := neg_pos.mpr (lt_of_le_of_ne hle hnz)
    rw [← inv_neg]
    exact inv_pos.mpr hneg
  have hmat : reducedWeightedLaplacianOption (reconstructedGraph Θ) (reconstructedResistance Θ) =
      Θ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [reducedWeightedLaplacianOption_apply_self, Fintype.sum_option]
      have hnone : (if (reconstructedGraph Θ).Adj (some i) none then
            (reconstructedResistance Θ s(some i, none))⁻¹ else 0) = ∑ k : N, Θ i k := by
        by_cases hadj : (reconstructedGraph Θ).Adj (some i) none
        · simp only [hadj, ↓reduceIte, reconstructedResistance_mk_of_isSymm hΘ.2.2,
            inv_neg, inv_inv, laplacianLift_some_none, neg_neg]
        · have h0 : laplacianLift Θ (some i) none = 0 := by
            by_contra hnz
            exact hadj ((hadj_iff (some i) none).mpr ⟨Option.some_ne_none i, hnz⟩)
          simp only [hadj, ↓reduceIte]
          rw [laplacianLift_some_none, neg_eq_zero] at h0
          exact h0.symm
      have hsome : ∑ k : N, (if (reconstructedGraph Θ).Adj (some i) (some k) then
            (reconstructedResistance Θ s(some i, some k))⁻¹ else 0) =
          -(∑ k ∈ Finset.univ.erase i, Θ i k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← Finset.sum_neg_distrib]
        have hii : ¬ (reconstructedGraph Θ).Adj (some i) (some i) :=
          (reconstructedGraph Θ).loopless.irrefl (some i)
        simp only [hii, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : (some i : Option N) ≠ some k :=
          fun h ↦ (Finset.ne_of_mem_erase hk).symm (Option.some.inj h)
        by_cases hadj : (reconstructedGraph Θ).Adj (some i) (some k)
        · simp only [hadj, ↓reduceIte, reconstructedResistance_mk_of_isSymm hΘ.2.2,
            inv_neg, inv_inv, laplacianLift_some_some]
        · have h0 : Θ i k = 0 := by
            by_contra hnz
            exact hadj ((hadj_iff (some i) (some k)).mpr ⟨hne, hnz⟩)
          simp [hadj, h0]
      rw [hnone, hsome, ← Finset.add_sum_erase Finset.univ (fun k ↦ Θ i k) (Finset.mem_univ i)]
      ring
    · rw [reducedWeightedLaplacianOption_apply_of_ne _ _ hij]
      have hne : (some i : Option N) ≠ some j := fun h ↦ hij (Option.some.inj h)
      by_cases hadj : (reconstructedGraph Θ).Adj (some i) (some j)
      · simp only [hadj, ↓reduceIte, reconstructedResistance_mk_of_isSymm hΘ.2.2,
          inv_neg, inv_inv, neg_neg, laplacianLift_some_some]
      · have h0 : Θ i j = 0 := by
          by_contra hnz
          exact hadj ((hadj_iff (some i) (some j)).mpr ⟨hne, hnz⟩)
        simp [hadj, h0]
  exact ⟨hmat, hwt_pos⟩

/-- Every matrix `Θ ∈ mcM(Γ) ∩ mcT` reconstructs a tree `(reconstructedGraph Θ).IsTree` whose
reduced weighted Laplacian is `Θ` and whose edge resistances are strictly positive. -/
theorem isTree_reconstructedGraph_of_mem_admissible_inter_tree
    {Γ : Matrix (Option N) (Option N) ℝ} (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1)
    {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet) :
    (reconstructedGraph Θ).IsTree ∧
      reducedWeightedLaplacianOption (reconstructedGraph Θ) (reconstructedResistance Θ) = Θ ∧
      ∀ e ∈ (reconstructedGraph Θ).edgeSet, 0 < reconstructedResistance Θ e := by
  classical
  obtain ⟨hmat, hwt_pos⟩ := reducedWeightedLaplacianOption_reconstructedGraph hΓ hΘ.1
  have hpd : (reducedWeightedLaplacianOption (reconstructedGraph Θ)
      (reconstructedResistance Θ)).PosDef := by
    rw [hmat]; exact hΘ.2.2
  have hconn : (reconstructedGraph Θ).Connected :=
    connected_of_reducedWeightedLaplacianOption_posDef (reconstructedGraph Θ) hpd
  have hadj_iff := reconstructedGraph_adj_iff_of_isSymm hΘ.1.2.2
  have hfilter : (Finset.univ.filter fun p : Option N × Option N ↦
        p.1 ≠ p.2 ∧ laplacianLift Θ p.1 p.2 ≠ 0) =
      Finset.univ.filter fun p : Option N × Option N ↦ (reconstructedGraph Θ).Adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_iff]
  have hcard2 := hΘ.2.1
  rw [offDiagSupportCard_def, hfilter,
    card_filter_adj_eq_two_mul_card_edgeFinset (reconstructedGraph Θ)] at hcard2
  have htree : (reconstructedGraph Θ).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option,
      ← (reconstructedGraph Θ).edgeFinset_card]
    omega
  exact ⟨htree, hmat, hwt_pos⟩

/-- Uniqueness of graph and edge weights: any graph `G` with nonzero edge weights `w` whose
reduced weighted Laplacian equals `Θ` coincides with `(reconstructedGraph Θ,
reconstructedResistance Θ)`. -/
theorem eq_reconstructedGraph_of_reducedWeightedLaplacianOption_eq {G : SimpleGraph (Option N)}
    {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≠ 0) {Θ : Matrix N N ℝ}
    (hΘ : reducedWeightedLaplacianOption G w = Θ) :
    G = reconstructedGraph Θ ∧ ∀ e ∈ G.edgeSet, w e = reconstructedResistance Θ e := by
  classical
  have hsymm : Θ.IsSymm := hΘ ▸ reducedWeightedLaplacianOption_isSymm G w
  have hadj : G = reconstructedGraph Θ := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hL : laplacianLift Θ u v = if G.Adj u v then -(w s(u, v))⁻¹ else 0 := by
        rw [← hΘ]; exact laplacianLift_reducedWeightedLaplacianOption_apply_ne G w huv
      rw [reconstructedGraph_adj_iff_of_isSymm hsymm]
      constructor
      · intro h
        refine ⟨huv, ?_⟩
        rw [hL]
        simp [h, hw _ (G.mem_edgeSet.mpr h)]
      · rintro ⟨_, hnz⟩
        rw [hL] at hnz
        by_contra hno
        simp [hno] at hnz
  refine ⟨hadj, fun e he ↦ ?_⟩
  rcases e with ⟨u, v⟩
  have huv : G.Adj u v := he
  have hL : laplacianLift Θ u v = -(w s(u, v))⁻¹ := by
    rw [← hΘ, laplacianLift_reducedWeightedLaplacianOption_apply_ne G w huv.ne]
    simp [huv]
  rw [reconstructedResistance_mk_of_isSymm hsymm, hL, inv_neg, neg_neg, inv_inv]

end TreeReconstruction

end Papers.arxiv_1802_06027
