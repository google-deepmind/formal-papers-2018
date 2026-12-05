module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01726.RerootAnalysis

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Fault-Tolerant DFS (`thm:k-fault`, Section 5)

This module formalizes Section 5 of Baswana–Gupta–Tulsyan (`main.tex:365-393`):

- Fault sets `FaultSet V` of failed vertices and failed edges (`|F| = k`), surviving graph
  `survivingGraph G F`, and maximum faults `k' = maxFaultsOnRootLeafPath hT r F ≤ k` along any
  root-to-leaf path of `T`.
- Shallow-tree splitting (`splitShallowDecomp`, `main.tex:370-383`) breaking solid paths at failed
  vertices and failed solid edges to obtain a `ShallowPathDecomp` of height `k' + log₂ n + 1`.
- Disallowed-entry accounting (`totalDisallowedSum_fault_le`) bounding total skipped entries across
  all active vertices by `n * k'` (`main.tex:386`).
- **Theorem `thm:k-fault`** (`main.tex:390-393`, `theorem_k_fault`): `O(m + n)` space and
  preprocessing, reporting a valid DFS tree of `G \ F` (when connected) and a valid DFS tree of
  `augmentGraph (G \ F)` (for arbitrary possibly disconnected `G \ F`, yielding a DFS forest) in
  `O(n (k' + log n) log n)` steps.

## Main definitions

- `Papers.arxiv_1810_01726.FaultSet`: set of failed vertices and failed edges.
- `Papers.arxiv_1810_01726.survivingGraph`: surviving graph `G \ F` on `activeVerts F`.
- `Papers.arxiv_1810_01726.maxFaultsOnRootLeafPath`: maximum number `k'` of faults on any
  root-to-leaf path in `T`.
- `Papers.arxiv_1810_01726.splitShallowDecomp`: updated shallow path decomposition of height
  `k' + log₂ n + 1`.
- `Papers.arxiv_1810_01726.faultTolerantDFSTree`, `faultTolerantDFSForest`: fault-tolerant DFS
  query procedures using fractionally cascaded `D`.

## Main results

- `Papers.arxiv_1810_01726.maxFaultsOnRootLeafPath_le_faultCount`: `k' ≤ k`.
- `Papers.arxiv_1810_01726.totalDisallowedSum_fault_le`: total fault skips `≤ n * k'`.
- `Papers.arxiv_1810_01726.theorem_k_fault`: **Theorem `thm:k-fault`** (`main.tex:390-393`).

## References

- Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan, *Fault Tolerant and Fully Dynamic DFS in
  Undirected Graphs: Simple Yet Efficient*, arXiv:1810.01726 (2018), Section 5.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Fault Sets, Surviving Graph `G \ F`, and Root-to-Leaf Fault Count `k'` -/

section FaultModel

variable {V : Type*}

/-- A set `F` of failed vertices and failed undirected edges (`main.tex:368`). -/
@[ext] structure FaultSet (V : Type*) where
  /-- Failed vertices removed from `G`. -/
  failedVerts : Finset V
  /-- Failed undirected edges removed from `G`. -/
  failedEdges : Finset (Sym2 V)

/-- Total number of faults `k = |F|` (`main.tex:368`). -/
@[expose] def faultCount (F : FaultSet V) : ℕ :=
  F.failedVerts.card + F.failedEdges.card

theorem faultCount_eq_add (F : FaultSet V) :
    faultCount F = F.failedVerts.card + F.failedEdges.card :=
  rfl

/-- Active (non-failed) vertices of `V` under fault set `F`. -/
@[expose] def activeVerts [Fintype V] [DecidableEq V] (F : FaultSet V) : Finset V :=
  Finset.univ \ F.failedVerts

@[simp] theorem mem_activeVerts_iff [Fintype V] [DecidableEq V] (F : FaultSet V) (v : V) :
    v ∈ activeVerts F ↔ v ∉ F.failedVerts := by
  simp [activeVerts]

/-- The surviving graph `G \ F` induced on `activeVerts F` with `F.failedEdges` removed. -/
@[expose] def survivingGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : FaultSet V) :
    SimpleGraph {v : V // v ∈ activeVerts F} where
  Adj u v := G.Adj u.1 v.1 ∧ s(u.1, v.1) ∉ F.failedEdges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by have h2 := h.2; rwa [Sym2.eq_swap] at h2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Number of faults in `F` lying on the `r`-to-`v` tree path in `T` (failed vertices on
`path_T(r, v)` plus failed edges whose both endpoints lie on `path_T(r, v)`). -/
noncomputable def pathFaultCount {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (F : FaultSet V) (v : V) : ℕ := by
  classical
  exact (F.failedVerts.filter (fun a ↦ hT.IsAncestor r a v)).card +
    (F.failedEdges.filter (fun e ↦ ∀ w ∈ e, hT.IsAncestor r w v)).card

/-- Maximum number `k'` of faults on any root-to-leaf path in `T` (`main.tex:382, 392`). -/
noncomputable def maxFaultsOnRootLeafPath [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (F : FaultSet V) : ℕ :=
  Finset.univ.sup (pathFaultCount hT r F)

theorem pathFaultCount_le_max [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (F : FaultSet V) (v : V) :
    pathFaultCount hT r F v ≤ maxFaultsOnRootLeafPath hT r F :=
  Finset.le_sup (f := pathFaultCount hT r F) (Finset.mem_univ v)

theorem maxFaultsOnRootLeafPath_le_faultCount [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (F : FaultSet V) :
    maxFaultsOnRootLeafPath hT r F ≤ faultCount F := by
  classical
  unfold maxFaultsOnRootLeafPath faultCount
  apply Finset.sup_le
  intro v _
  unfold pathFaultCount
  apply Nat.add_le_add
  · exact Finset.card_filter_le _ _
  · convert Finset.card_filter_le _ _

/-- Predicate testing whether the `G`-edge between `v(d₁)` and `v(d₂)` survives fault set `F`. -/
noncomputable def faultIsAllowed [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r : V}
    (hld : HeavyLightDecomp hT r) (F : FaultSet V) (d₁ d₂ : ℕ) : Bool := by
  classical
  exact if h1 : d₁ < Fintype.card V then
    if h2 : d₂ < Fintype.card V then
      let u := hld.vertexOfDfn ⟨d₁, h1⟩
      let v := hld.vertexOfDfn ⟨d₂, h2⟩
      decide (u ∉ F.failedVerts ∧ v ∉ F.failedVerts ∧ s(u, v) ∉ F.failedEdges)
    else false
  else false

theorem faultIsAllowed_symm [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r : V}
    (hld : HeavyLightDecomp hT r) (F : FaultSet V) (d₁ d₂ : ℕ) :
    faultIsAllowed hld F d₁ d₂ = faultIsAllowed hld F d₂ d₁ := by
  classical
  unfold faultIsAllowed
  by_cases h1 : d₁ < Fintype.card V <;> by_cases h2 : d₂ < Fintype.card V
  · simp only [h1, h2, ↓reduceDIte, decide_eq_decide]
    rw [Sym2.eq_swap]
    tauto
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem faultIsAllowed_eq_true_iff [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r : V}
    (hld : HeavyLightDecomp hT r) (F : FaultSet V) {d₁ d₂ : ℕ}
    (h1 : d₁ < Fintype.card V) (h2 : d₂ < Fintype.card V) :
    faultIsAllowed hld F d₁ d₂ = true ↔
      hld.vertexOfDfn ⟨d₁, h1⟩ ∉ F.failedVerts ∧
      hld.vertexOfDfn ⟨d₂, h2⟩ ∉ F.failedVerts ∧
      s(hld.vertexOfDfn ⟨d₁, h1⟩, hld.vertexOfDfn ⟨d₂, h2⟩) ∉ F.failedEdges := by
  classical
  unfold faultIsAllowed
  simp [h1, h2]

/-- **Disallowed-entry bound (`main.tex:386`)**: for every active vertex `u`, the number of
disallowed entries in `D(u)` is at most `pathFaultCount hDFS.isTree r F u ≤ k'`. -/
theorem totalDisallowed_fault_le [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}
    (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    (F : FaultSet V) {u : V} (hu : u ∈ activeVerts F) :
    totalDisallowed (ancestorDfnArray G hDFS hld u) (faultIsAllowed hld F (hld.dfnVal u)) ≤
      pathFaultCount hDFS.isTree r F u := by
  classical
  have hu_act : u ∉ F.failedVerts := (Finset.mem_sdiff.mp hu).2
  rw [totalDisallowed_eq_length]
  set L := (ancestorDfnArray G hDFS hld u).toList.filter
    (fun d ↦ !faultIsAllowed hld F (hld.dfnVal u) d)
  have hnd : L.Nodup := by
    apply List.Nodup.filter
    have hstrict := ancestorDfnArray_strictly_increasing hDFS hld u
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Fin.ext
    dsimp only at hij ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := hstrict i j (by simpa using hi) (by simpa using hj) hlt
      have h1 : (ancestorDfnArray G hDFS hld u).toList[i]'hi =
          (ancestorDfnArray G hDFS hld u)[i]'(by simpa using hi) := rfl
      have h2 : (ancestorDfnArray G hDFS hld u).toList[j]'hj =
          (ancestorDfnArray G hDFS hld u)[j]'(by simpa using hj) := rfl
      omega
    · have hgt' := hstrict j i (by simpa using hj) (by simpa using hi) hgt
      have h1 : (ancestorDfnArray G hDFS hld u).toList[i]'hi =
          (ancestorDfnArray G hDFS hld u)[i]'(by simpa using hi) := rfl
      have h2 : (ancestorDfnArray G hDFS hld u).toList[j]'hj =
          (ancestorDfnArray G hDFS hld u)[j]'(by simpa using hj) := rfl
      omega
  rw [← List.toFinset_card_of_nodup hnd]
  have hmem_D : ∀ d ∈ L.toFinset,
      ∃ hd : d < Fintype.card V,
        G.Adj u (hld.vertexOfDfn ⟨d, hd⟩) ∧
        hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨d, hd⟩) u ∧
        (hld.vertexOfDfn ⟨d, hd⟩ ∈ F.failedVerts ∨
          s(u, hld.vertexOfDfn ⟨d, hd⟩) ∈ F.failedEdges) := by
    intro d hd
    rw [List.mem_toFinset, List.mem_filter] at hd
    obtain ⟨hd_lt, hadj, hanc⟩ := (mem_ancestorDfnArray_iff hDFS hld u d).mp hd.1
    refine ⟨hd_lt, hadj, hanc, ?_⟩
    have hfalse : faultIsAllowed hld F (hld.dfnVal u) d = false := by
      have := hd.2; simpa using this
    by_contra hneither
    push Not at hneither
    have htrue : faultIsAllowed hld F (hld.dfnVal u) d = true := by
      rw [faultIsAllowed_eq_true_iff hld F (hld.dfnVal_lt_card u) hd_lt, hld.vertexOfDfn_dfnVal]
      exact ⟨hu_act, hneither.1, hneither.2⟩
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  let S1 := L.toFinset.filter (fun d ↦
    if hd : d < Fintype.card V then hld.vertexOfDfn ⟨d, hd⟩ ∈ F.failedVerts else False)
  let S2 := L.toFinset.filter (fun d ↦
    if hd : d < Fintype.card V then s(u, hld.vertexOfDfn ⟨d, hd⟩) ∈ F.failedEdges else False)
  have hcov : L.toFinset ⊆ S1 ∪ S2 := by
    intro d hd
    obtain ⟨hd_lt, _, _, hv | he⟩ := hmem_D d hd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, by simp [hd_lt, hv]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, by simp [hd_lt, he]⟩)
  have hc1 : S1.card ≤ (F.failedVerts.filter (fun a ↦ hDFS.isTree.IsAncestor r a u)).card := by
    apply Finset.card_le_card_of_injOn
      (fun d ↦ if hd : d < Fintype.card V then hld.vertexOfDfn ⟨d, hd⟩ else u)
    · intro d hd
      have hd_mem := (Finset.mem_filter.mp hd).1
      have hd_p := (Finset.mem_filter.mp hd).2
      obtain ⟨hd_lt, _, hanc, _⟩ := hmem_D d hd_mem
      simp only [hd_lt, ↓reduceDIte] at hd_p ⊢
      exact Finset.mem_filter.mpr ⟨hd_p, hanc⟩
    · intro d1 hd1 d2 hd2 hEq
      obtain ⟨h1, _, _, _⟩ := hmem_D d1 (Finset.mem_filter.mp hd1).1
      obtain ⟨h2, _, _, _⟩ := hmem_D d2 (Finset.mem_filter.mp hd2).1
      simp only [h1, h2, ↓reduceDIte] at hEq
      have h3 := congrArg hld.dfnVal hEq
      rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h3
      exact h3
  have hc2 : S2.card ≤
      (F.failedEdges.filter (fun e ↦ ∀ w ∈ e, hDFS.isTree.IsAncestor r w u)).card := by
    apply Finset.card_le_card_of_injOn
      (fun d ↦ if hd : d < Fintype.card V then s(u, hld.vertexOfDfn ⟨d, hd⟩) else s(u, u))
    · intro d hd
      have hd_mem := (Finset.mem_filter.mp hd).1
      have hd_p := (Finset.mem_filter.mp hd).2
      obtain ⟨hd_lt, _, hanc, _⟩ := hmem_D d hd_mem
      simp only [hd_lt, ↓reduceDIte] at hd_p ⊢
      refine Finset.mem_filter.mpr ⟨hd_p, fun w hw ↦ ?_⟩
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hDFS.isTree.isAncestor_refl r w
      · exact hanc
    · intro d1 hd1 d2 hd2 hEq
      obtain ⟨h1, _, _, _⟩ := hmem_D d1 (Finset.mem_filter.mp hd1).1
      obtain ⟨h2, _, _, _⟩ := hmem_D d2 (Finset.mem_filter.mp hd2).1
      simp only [h1, h2, ↓reduceDIte] at hEq
      have hpair : hld.vertexOfDfn ⟨d1, h1⟩ = hld.vertexOfDfn ⟨d2, h2⟩ := by
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, h⟩ | ⟨h1u, h2u⟩
        · exact h
        · exact h2u.trans h1u
      have h3 := congrArg hld.dfnVal hpair
      rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h3
      exact h3
  have hpf_eq : pathFaultCount hDFS.isTree r F u =
      (F.failedVerts.filter (fun a ↦ hDFS.isTree.IsAncestor r a u)).card +
      (F.failedEdges.filter (fun e ↦ ∀ w ∈ e, hDFS.isTree.IsAncestor r w u)).card := by
    unfold pathFaultCount
    exact congrArg₂ (· + ·) (congrArg Finset.card (by ext x; simp))
      (congrArg Finset.card (by ext x; simp))
  rw [hpf_eq]
  have hu_le : L.toFinset.card ≤ S1.card + S2.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
  omega

theorem totalDisallowedSum_fault_le [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}
    (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    totalDisallowedSum hDFS hld (activeVerts F) (faultIsAllowed hld F) ≤
      Fintype.card V * maxFaultsOnRootLeafPath hDFS.isTree r F := by
  rw [totalDisallowedSum_eq_sum]
  calc ∑ u ∈ activeVerts F,
          totalDisallowed (ancestorDfnArray G hDFS hld u) (faultIsAllowed hld F (hld.dfnVal u))
      ≤ ∑ _u ∈ activeVerts F, maxFaultsOnRootLeafPath hDFS.isTree r F :=
        Finset.sum_le_sum (fun u hu ↦
          le_trans (totalDisallowed_fault_le hDFS hld F hu)
            (pathFaultCount_le_max hDFS.isTree r F u))
    _ = (activeVerts F).card * maxFaultsOnRootLeafPath hDFS.isTree r F := by simp
    _ ≤ Fintype.card V * maxFaultsOnRootLeafPath hDFS.isTree r F :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ _)

end FaultModel

/-! ### Splitting Solid Paths and Building the Updated Shallow Tree (`main.tex:370-383`) -/

section SplitShallow

variable {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}

/-- Whether `d` and `d + 1` lie on the same HLD solid path and the solid tree edge
`{v(d), v(d + 1)}` is intact (both endpoints active and edge not in `F.failedEdges`). -/
private noncomputable def isGoodSolidStep {hT : T.IsTree} (hld : HeavyLightDecomp hT r)
    (F : FaultSet V) (d : ℕ) : Bool := by
  classical
  exact if h1 : d + 1 < Fintype.card V then
    let u := hld.vertexOfDfn ⟨d, by omega⟩
    let v := hld.vertexOfDfn ⟨d + 1, h1⟩
    decide (hld.pathTop u = hld.pathTop v ∧ u ∉ F.failedVerts ∧ v ∉ F.failedVerts ∧
      s(u, v) ∉ F.failedEdges)
  else false

private lemma isGoodSolidStep_eq_true_iff {hT : T.IsTree} (hld : HeavyLightDecomp hT r)
    (F : FaultSet V) (d : ℕ) :
    isGoodSolidStep hld F d = true ↔
      ∃ h1 : d + 1 < Fintype.card V,
        hld.pathTop (hld.vertexOfDfn ⟨d, by omega⟩) =
          hld.pathTop (hld.vertexOfDfn ⟨d + 1, h1⟩) ∧
        hld.vertexOfDfn ⟨d, by omega⟩ ∉ F.failedVerts ∧
        hld.vertexOfDfn ⟨d + 1, h1⟩ ∉ F.failedVerts ∧
        s(hld.vertexOfDfn ⟨d, by omega⟩, hld.vertexOfDfn ⟨d + 1, h1⟩) ∉ F.failedEdges := by
  classical
  unfold isGoodSolidStep
  by_cases h1 : d + 1 < Fintype.card V
  · simp [h1]
  · simp [h1]

/-- Whether `d` starts a maximal fault-free fragment of an HLD solid path. -/
private noncomputable def isSplitStart {hT : T.IsTree} (hld : HeavyLightDecomp hT r)
    (F : FaultSet V) (d : ℕ) : Bool := by
  classical
  exact if hd : d < Fintype.card V then
    decide (hld.vertexOfDfn ⟨d, hd⟩ ∉ F.failedVerts) &&
      (decide (d = 0) || !isGoodSolidStep hld F (d - 1))
  else false

private lemma isSplitStart_eq_true_iff {hT : T.IsTree} (hld : HeavyLightDecomp hT r)
    (F : FaultSet V) (d : ℕ) :
    isSplitStart hld F d = true ↔
      ∃ hd : d < Fintype.card V,
        hld.vertexOfDfn ⟨d, hd⟩ ∉ F.failedVerts ∧
        (d = 0 ∨ isGoodSolidStep hld F (d - 1) = false) := by
  classical
  unfold isSplitStart
  by_cases hd : d < Fintype.card V
  · simp [hd]
  · simp [hd]

/-- Walk left from `d` along good solid steps to find the fragment start `ν ≤ d`. -/
private noncomputable def walkLeft {hT : T.IsTree} (hld : HeavyLightDecomp hT r)
    (F : FaultSet V) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if isGoodSolidStep hld F d then walkLeft hld F d else d + 1

private lemma walkLeft_spec {hT : T.IsTree} (hld : HeavyLightDecomp hT r) (F : FaultSet V) :
    ∀ (d : ℕ) (hd : d < Fintype.card V), hld.vertexOfDfn ⟨d, hd⟩ ∉ F.failedVerts →
      let ν := walkLeft hld F d
      ν ≤ d ∧ isSplitStart hld F ν = true ∧
      (∀ j, ν ≤ j → j < d → isGoodSolidStep hld F j = true) := by
  intro d
  induction d with
  | zero =>
    intro h0 hact
    refine ⟨le_rfl, ?_, fun j hj1 hj2 ↦ by omega⟩
    exact (isSplitStart_eq_true_iff hld F 0).mpr ⟨h0, hact, Or.inl rfl⟩
  | succ d ih =>
    intro hlt hact
    dsimp only [walkLeft]
    cases hg : isGoodSolidStep hld F d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨le_rfl, ?_, fun j hj1 hj2 ↦ by omega⟩
      exact (isSplitStart_eq_true_iff hld F (d + 1)).mpr ⟨hlt, hact, Or.inr hg⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, _, hact_d, _, _⟩ := (isGoodSolidStep_eq_true_iff hld F d).mp hg
      obtain ⟨h1, h2, h3⟩ := ih (by omega) hact_d
      refine ⟨by omega, h2, fun j hj1 hj2 ↦ ?_⟩
      by_cases hjd : j < d
      · exact h3 j hj1 hjd
      · have hEq : j = d := by omega
        subst hEq; exact hg

/-- Walk right from `d` along good solid steps (bounded by `fuel`) to find the fragment end
`hi ≥ d`. -/
private noncomputable def walkRight {hT : T.IsTree} (hld : HeavyLightDecomp hT r)
    (F : FaultSet V) : ℕ → ℕ → ℕ
  | 0, d => d
  | fuel + 1, d => if isGoodSolidStep hld F d then walkRight hld F fuel (d + 1) else d

private lemma walkRight_spec {hT : T.IsTree} (hld : HeavyLightDecomp hT r) (F : FaultSet V) :
    ∀ fuel d, d < Fintype.card V → Fintype.card V - 1 - d ≤ fuel →
      let hi := walkRight hld F fuel d
      d ≤ hi ∧ hi < Fintype.card V ∧
      (∀ j, d ≤ j → j < hi → isGoodSolidStep hld F j = true) ∧
      isGoodSolidStep hld F hi = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hfuel
    dsimp only [walkRight]
    refine ⟨le_rfl, hd, fun j h1 h2 ↦ by omega, ?_⟩
    cases hg : isGoodSolidStep hld F d with
    | false => rfl
    | true =>
      obtain ⟨h1, _, _, _, _⟩ := (isGoodSolidStep_eq_true_iff hld F d).mp hg
      omega
  | succ fuel ih =>
    intro d hd hfuel
    dsimp only [walkRight]
    cases hg : isGoodSolidStep hld F d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_rfl, hd, fun j h1 h2 ↦ by omega, hg⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨h1, _, _, _, _⟩ := (isGoodSolidStep_eq_true_iff hld F d).mp hg
      obtain ⟨r1, r2, r3, r4⟩ := ih (d + 1) h1 (by omega)
      refine ⟨by omega, r2, fun j hj1 hj2 ↦ ?_, r4⟩
      by_cases hjd : j = d
      · subst hjd; exact hg
      · exact r3 j (by omega) hj2

/-- Stepping through good solid steps preserves `pathTop` and vertex activity. -/
private lemma goodSolidSteps_chain {hT : T.IsTree} (hld : HeavyLightDecomp hT r) (F : FaultSet V)
    {a b : ℕ} (hab : a ≤ b) (hb : b < Fintype.card V)
    (hact_a : hld.vertexOfDfn ⟨a, by omega⟩ ∉ F.failedVerts)
    (hsteps : ∀ j, a ≤ j → j < b → isGoodSolidStep hld F j = true) :
    hld.pathTop (hld.vertexOfDfn ⟨a, by omega⟩) = hld.pathTop (hld.vertexOfDfn ⟨b, hb⟩) ∧
    hld.vertexOfDfn ⟨b, hb⟩ ∉ F.failedVerts := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact ⟨rfl, hact_a⟩
  | succ b ih =>
    by_cases hab' : a ≤ b
    · obtain ⟨hpt, _⟩ := ih hab' (by omega) hact_a (fun j h1 h2 ↦ hsteps j h1 (by omega))
      obtain ⟨_, hstep_pt, _, hact_b1, _⟩ :=
        (isGoodSolidStep_eq_true_iff hld F b).mp (hsteps b hab' (Nat.lt_succ_self b))
      exact ⟨hpt.trans hstep_pt, hact_b1⟩
    · have ha : a = b + 1 := by omega
      subst ha
      exact ⟨rfl, hact_a⟩

omit [Fintype V] [DecidableEq V] in
/-- Any two ancestors of a common vertex `v` in a rooted tree are comparable. -/
private lemma isAncestor_comparable_of_common {hT : T.IsTree} {a b v : V}
    (ha : hT.IsAncestor r a v) (hb : hT.IsAncestor r b v) :
    hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
  classical
  let p := hT.uniquePath r v
  have hp_path : p.IsPath := hT.uniquePath_isPath r v
  have ha_mem : a ∈ p.support := (hT.isAncestor_def r a v).mp ha
  have hb_mem : b ∈ p.support := (hT.isAncestor_def r b v).mp hb
  obtain ⟨ia, hia, hia_eq⟩ := List.mem_iff_getElem.mp ha_mem
  obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb_mem
  have htake : ∀ {x y : V} (_hx : x ∈ p.support) (hy : y ∈ p.support)
      {ix iy : ℕ} (hix : ix < p.support.length) (hiy : iy < p.support.length),
      p.support[ix]'hix = x → p.support[iy]'hiy = y → ix ≤ iy → hT.IsAncestor r x y := by
    intro x y _ hy ix iy hix hiy hxe hye hle
    have hq_eq : p.takeUntil y hy = hT.uniquePath r y :=
      hT.uniquePath_eq_of_isPath (hp_path.takeUntil hy)
    rw [hT.isAncestor_def, ← hq_eq]
    have hsuf : (p.takeUntil y hy).support ++ (p.dropUntil y hy).support.tail = p.support := by
      rw [← Walk.support_append, Walk.take_spec p hy]
    set suf := (p.dropUntil y hy).support.tail
    have hlen_ge : iy < (p.takeUntil y hy).support.length := by
      have hy_in : y ∈ (p.takeUntil y hy).support := Walk.end_mem_support _
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hy_in
      have hj_p : j < p.support.length := by rw [← hsuf, List.length_append]; omega
      have hj_eq' : p.support[j]'hj_p = y := by
        have h1 : ((p.takeUntil y hy).support ++ suf)[j]'(by rw [List.length_append]; omega) =
            (p.takeUntil y hy).support[j]'hj := List.getElem_append_left hj
        have hcongr : ∀ {l1 l2 : List V} (he : l1 = l2) (k : ℕ)
            (h1 : k < l1.length) (h2 : k < l2.length), l1[k]'h1 = l2[k]'h2 := by
          intro l1 l2 he k h1 h2; subst he; rfl
        rw [hcongr hsuf.symm j hj_p (by rw [List.length_append]; omega), h1, hj_eq]
      have hnd := List.nodup_iff_injective_getElem.mp hp_path.support_nodup
      have hEqj : j = iy := congrArg Fin.val (hnd (a₁ := ⟨j, hj_p⟩) (a₂ := ⟨iy, hiy⟩)
        (hj_eq'.trans hye.symm))
      omega
    have hix' : ix < (p.takeUntil y hy).support.length := by omega
    have hx_eq' : (p.takeUntil y hy).support[ix]'hix' = x := by
      have h1 : ((p.takeUntil y hy).support ++ suf)[ix]'(by rw [List.length_append]; omega) =
          (p.takeUntil y hy).support[ix]'hix' := List.getElem_append_left hix'
      have hcongr : ∀ {l1 l2 : List V} (he : l1 = l2) (k : ℕ)
          (h1 : k < l1.length) (h2 : k < l2.length), l1[k]'h1 = l2[k]'h2 := by
        intro l1 l2 he k h1 h2; subst he; rfl
      rw [← h1, ← hcongr hsuf.symm ix hix (by rw [List.length_append]; omega), hxe]
    rw [← hx_eq']
    exact List.getElem_mem hix'
  by_cases hle : ia ≤ ib
  · exact Or.inl (htake ha_mem hb_mem hia hib hia_eq hib_eq hle)
  · exact Or.inr (htake hb_mem ha_mem hib hia hib_eq hia_eq (by omega))

/-- **Updated shallow path decomposition `S'` under fault set `F` (`main.tex:370-383`)**:
breaks each HLD solid path at failed vertices and failed solid edges, achieving height
`maxFaultsOnRootLeafPath hDFS.isTree r F + Nat.log 2 (Fintype.card V) + 1`. -/
noncomputable def splitShallowDecomp (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    ShallowPathDecomp hDFS hld (activeVerts F) (faultIsAllowed hld F) :=
  let nodes : Finset ℕ := (Finset.range (Fintype.card V)).filter (fun d ↦ isSplitStart hld F d)
  let hiDfn : ℕ → ℕ := fun ν ↦ walkRight hld F (Fintype.card V) ν
  let nodeOf : V → ℕ := fun v ↦ walkLeft hld F (hld.dfnVal v)
  let ancNodes : ℕ → List ℕ := fun ν ↦
    (List.range ν).filter (fun μ ↦
      if hμ : μ < Fintype.card V then
        if hν : ν < Fintype.card V then
          isSplitStart hld F μ &&
            @decide (hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨μ, hμ⟩) (hld.vertexOfDfn ⟨ν, hν⟩))
              (Classical.propDecidable _)
        else false
      else false)
  have hnodes_iff : ∀ ν, ν ∈ nodes ↔ isSplitStart hld F ν = true := by
    intro ν
    simp only [nodes, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hs
    exact ((isSplitStart_eq_true_iff hld F ν).mp hs).1
  have hhi_spec : ∀ ν ∈ nodes,
      ν ≤ hiDfn ν ∧ hiDfn ν < Fintype.card V ∧
      (∀ j, ν ≤ j → j < hiDfn ν → isGoodSolidStep hld F j = true) ∧
      isGoodSolidStep hld F (hiDfn ν) = false := by
    intro ν hν
    have hν_lt := ((isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν)).1
    exact walkRight_spec hld F (Fintype.card V) ν hν_lt (by omega)
  have hnodeOf_in : ∀ ν ∈ nodes, ∀ d, ν ≤ d → d ≤ hiDfn ν → (hd : d < Fintype.card V) →
      nodeOf (hld.vertexOfDfn ⟨d, hd⟩) = ν := by
    intro ν hν d h1 h2 hd
    have hst := (isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν)
    have ⟨_, _, hgood, _⟩ := hhi_spec ν hν
    dsimp only [nodeOf]
    rw [hld.dfnVal_vertexOfDfn]
    have hgo : ∀ k, ν + k ≤ hiDfn ν → walkLeft hld F (ν + k) = ν := by
      intro k
      induction k with
      | zero =>
        intro _
        cases hν_eq : ν with
        | zero => rfl
        | succ m =>
          rcases hst.2.2 with h0 | hfalse
          · omega
          · simp only [hν_eq, Nat.add_sub_cancel] at hfalse
            simp [walkLeft, hfalse]
      | succ k ih =>
        intro hle
        have hg : isGoodSolidStep hld F (ν + k) = true := hgood (ν + k) (by omega) (by omega)
        have hEq : ν + (k + 1) = (ν + k) + 1 := by omega
        rw [hEq, walkLeft]
        simp only [hg, ↓reduceIte]
        exact ih (by omega)
    have hEq : walkLeft hld F d = walkLeft hld F (ν + (d - ν)) :=
      congrArg (walkLeft hld F) (by omega)
    rw [hEq]
    exact hgo (d - ν) (by omega)
  have hanc_mem_iff : ∀ ν ∈ nodes, ∀ μ, μ ∈ ancNodes ν ↔
      μ < ν ∧ μ ∈ nodes ∧
      ∃ (hμ : μ < Fintype.card V) (hν : ν < Fintype.card V),
        hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨μ, hμ⟩) (hld.vertexOfDfn ⟨ν, hν⟩) := by
    intro ν hν μ
    have hν_lt := ((isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν)).1
    dsimp only [ancNodes]
    rw [List.mem_filter, List.mem_range, hnodes_iff]
    constructor
    · rintro ⟨hμν, hrest⟩
      have hμ_lt : μ < Fintype.card V := by omega
      simp only [hμ_lt, hν_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
      exact ⟨hμν, hrest.1, hμ_lt, hν_lt, hrest.2⟩
    · rintro ⟨hμν, hμs, hμ_lt, _, hanc⟩
      refine ⟨hμν, ?_⟩
      simp only [hμ_lt, hν_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hμs, hanc⟩
  { nodes := nodes
    hiDfn := hiDfn
    nodeOf := nodeOf
    ancNodes := ancNodes
    height := maxFaultsOnRootLeafPath hDFS.isTree r F + Nat.log 2 (Fintype.card V) + 1
    height_pos := by omega
    nodes_lt := fun ν hν ↦ ((isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν)).1
    hi_ge := fun ν hν ↦ (hhi_spec ν hν).1
    hi_lt := fun ν hν ↦ (hhi_spec ν hν).2.1
    same_pathTop := fun ν hν _ hhi ↦ by
      have hact := ((isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν)).2.1
      have ⟨h1, _, hgood, _⟩ := hhi_spec ν hν
      exact (goodSolidSteps_chain hld F h1 hhi hact hgood).1
    mem_active_of_in_node := fun ν hν d h1 h2 hd ↦ by
      have hact := ((isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν)).2.1
      have ⟨_, _, hgood, _⟩ := hhi_spec ν hν
      have hnotf := (goodSolidSteps_chain hld F h1 hd hact
        (fun j hj1 hj2 ↦ hgood j hj1 (by omega))).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotf⟩
    nodeOf_of_in_node := hnodeOf_in
    path_edge_allowed := fun ν hν d h1 h2 ↦ by
      have ⟨_, hhi_lt, hgood, _⟩ := hhi_spec ν hν
      have hg := hgood d h1 h2
      obtain ⟨hd1, _, ha1, ha2, hedge⟩ := (isGoodSolidStep_eq_true_iff hld F d).mp hg
      have hf1 : faultIsAllowed hld F d (d + 1) = true :=
        (faultIsAllowed_eq_true_iff hld F (by omega) hd1).mpr ⟨ha1, ha2, hedge⟩
      exact ⟨hf1, by rw [faultIsAllowed_symm]; exact hf1⟩
    nodeOf_mem := fun v hv ↦ by
      have hv_act : v ∉ F.failedVerts := (Finset.mem_sdiff.mp hv).2
      have hv_lt := hld.dfnVal_lt_card v
      have hact' : hld.vertexOfDfn ⟨hld.dfnVal v, hv_lt⟩ ∉ F.failedVerts := by
        rwa [hld.vertexOfDfn_dfnVal]
      exact (hnodes_iff _).mpr (walkLeft_spec hld F (hld.dfnVal v) hv_lt hact').2.1
    dfn_in_node := fun v hv ↦ by
      have hv_act : v ∉ F.failedVerts := (Finset.mem_sdiff.mp hv).2
      have hv_lt := hld.dfnVal_lt_card v
      have hact' : hld.vertexOfDfn ⟨hld.dfnVal v, hv_lt⟩ ∉ F.failedVerts := by
        rwa [hld.vertexOfDfn_dfnVal]
      obtain ⟨h1, h2, h3⟩ := walkLeft_spec hld F (hld.dfnVal v) hv_lt hact'
      refine ⟨h1, ?_⟩
      have hν_nd : nodeOf v ∈ nodes := (hnodes_iff _).mpr h2
      have ⟨_, _, _, hfalse⟩ := hhi_spec (nodeOf v) hν_nd
      by_contra hgt
      have hbad := h3 (hiDfn (nodeOf v)) (hhi_spec _ hν_nd).1 (by omega)
      rw [hfalse] at hbad
      exact Bool.false_ne_true hbad
    ancNodes_nodup := fun ν _ ↦ List.Nodup.filter _ List.nodup_range
    ancNodes_mem_nodes := fun ν hν μ hμ ↦ ((hanc_mem_iff ν hν μ).mp hμ).2.1
    ancNodes_isAnc := fun ν hν μ hμ hμ_lt hν_lt ↦ by
      obtain ⟨hμν, hμ_nd, _, _, hanc⟩ := (hanc_mem_iff ν hν μ).mp hμ
      refine ⟨hanc, ?_⟩
      by_contra hge
      have hhi_le : ν ≤ hiDfn μ := by omega
      have h1 := hnodeOf_in μ hμ_nd ν (le_of_lt hμν) hhi_le hν_lt
      have h2 := hnodeOf_in ν hν ν le_rfl (hhi_spec ν hν).1 hν_lt
      omega
    anc_des_prop := fun u hu v hv hanc ↦ by
      have hu_act : u ∉ F.failedVerts := (Finset.mem_sdiff.mp hu).2
      have hv_act : v ∉ F.failedVerts := (Finset.mem_sdiff.mp hv).2
      have hu_lt := hld.dfnVal_lt_card u
      have hv_lt := hld.dfnVal_lt_card v
      have hu_act' : hld.vertexOfDfn ⟨hld.dfnVal u, hu_lt⟩ ∉ F.failedVerts := by
        rwa [hld.vertexOfDfn_dfnVal]
      have hv_act' : hld.vertexOfDfn ⟨hld.dfnVal v, hv_lt⟩ ∉ F.failedVerts := by
        rwa [hld.vertexOfDfn_dfnVal]
      obtain ⟨hμ_le_u, hμ_st, hμ_good⟩ := walkLeft_spec hld F (hld.dfnVal u) hu_lt hu_act'
      obtain ⟨hν_le_v, hν_st, hν_good⟩ := walkLeft_spec hld F (hld.dfnVal v) hv_lt hv_act'
      set μ := nodeOf u
      set ν := nodeOf v
      have hμ_nd : μ ∈ nodes := (hnodes_iff μ).mpr hμ_st
      have hν_nd : ν ∈ nodes := (hnodes_iff ν).mpr hν_st
      have hμ_lt : μ < Fintype.card V := lt_of_le_of_lt hμ_le_u hu_lt
      have hν_lt : ν < Fintype.card V := lt_of_le_of_lt hν_le_v hv_lt
      by_cases hEq : μ = ν
      · exact Or.inl hEq
      · right
        rw [hanc_mem_iff ν hν_nd μ]
        have hμ_anc_u : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨μ, hμ_lt⟩) u := by
          have hpt := (goodSolidSteps_chain hld F hμ_le_u hu_lt
            ((isSplitStart_eq_true_iff hld F μ).mp hμ_st).2.1 hμ_good).1
          rw [hld.vertexOfDfn_dfnVal] at hpt
          have hdle : hld.dfnVal (hld.vertexOfDfn ⟨μ, hμ_lt⟩) ≤ hld.dfnVal u := by
            rw [hld.dfnVal_vertexOfDfn]; exact hμ_le_u
          rcases hld.same_pathTop_comparable hpt with h1 | h2
          · exact h1
          · have h2le := ((hld.dfn_subtree_iff _ _).mp h2).1
            have hEqv : hld.vertexOfDfn ⟨μ, hμ_lt⟩ = u :=
              hld.dfnVal_injective (le_antisymm hdle h2le)
            rw [hEqv]; exact hDFS.isTree.isAncestor_refl r u
        have hν_anc_v : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨ν, hν_lt⟩) v := by
          have hpt := (goodSolidSteps_chain hld F hν_le_v hv_lt
            ((isSplitStart_eq_true_iff hld F ν).mp hν_st).2.1 hν_good).1
          rw [hld.vertexOfDfn_dfnVal] at hpt
          have hdle : hld.dfnVal (hld.vertexOfDfn ⟨ν, hν_lt⟩) ≤ hld.dfnVal v := by
            rw [hld.dfnVal_vertexOfDfn]; exact hν_le_v
          rcases hld.same_pathTop_comparable hpt with h1 | h2
          · exact h1
          · have h2le := ((hld.dfn_subtree_iff _ _).mp h2).1
            have hEqv : hld.vertexOfDfn ⟨ν, hν_lt⟩ = v :=
              hld.dfnVal_injective (le_antisymm hdle h2le)
            rw [hEqv]; exact hDFS.isTree.isAncestor_refl r v
        have hμ_anc_v : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨μ, hμ_lt⟩) v :=
          hDFS.isTree.isAncestor_trans hμ_anc_u hanc
        rcases isAncestor_comparable_of_common hμ_anc_v hν_anc_v with hμν_anc | hνμ_anc
        · have hle : μ ≤ ν := by
            have h1 := ((hld.dfn_subtree_iff _ _).mp hμν_anc).1
            rwa [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h1
          exact ⟨by omega, hμ_nd, hμ_lt, hν_lt, hμν_anc⟩
        · exfalso
          have hν_le_μ : ν ≤ μ := by
            have h1 := ((hld.dfn_subtree_iff _ _).mp hνμ_anc).1
            rwa [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h1
          have hu_le_v : hld.dfnVal u ≤ hld.dfnVal v := ((hld.dfn_subtree_iff _ _).mp hanc).1
          have hv_le_hi : hld.dfnVal v ≤ hiDfn ν := by
            have ⟨_, _, _, hfalse⟩ := hhi_spec ν hν_nd
            by_contra hgt
            have hbad := hν_good (hiDfn ν) (hhi_spec ν hν_nd).1 (by omega)
            rw [hfalse] at hbad; exact Bool.false_ne_true hbad
          have hnode_u := hnodeOf_in ν hν_nd (hld.dfnVal u)
            (le_trans hν_le_μ hμ_le_u) (le_trans hu_le_v hv_le_hi) hu_lt
          rw [hld.vertexOfDfn_dfnVal] at hnode_u
          exact hEq hnode_u
    ancestors_card_le := fun w S hS ↦ by
      classical
      let S1 := S.filter (fun ν ↦
        if hν : ν < Fintype.card V then
          hld.vertexOfDfn ⟨ν, hν⟩ = (hld.pathTop (hld.vertexOfDfn ⟨ν, hν⟩)).val
        else False)
      let S2 := S.filter (fun ν ↦
        if hν : ν < Fintype.card V then
          hld.vertexOfDfn ⟨ν, hν⟩ ≠ (hld.pathTop (hld.vertexOfDfn ⟨ν, hν⟩)).val
        else False)
      have hcov : S ⊆ S1 ∪ S2 := by
        intro ν hν
        obtain ⟨_, hν_lt, _⟩ := hS ν hν
        by_cases htop : hld.vertexOfDfn ⟨ν, hν_lt⟩ =
            (hld.pathTop (hld.vertexOfDfn ⟨ν, hν_lt⟩)).val
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hν, by simp only [hν_lt, ↓reduceDIte]; exact htop⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hν, by simp only [hν_lt, ↓reduceDIte]; exact htop⟩)
      have hS1_card : S1.card ≤ Nat.log 2 (Fintype.card V) + 1 := by
        let qPath := (hld.shallowTree_isTree.uniquePath hld.shallowRoot (hld.pathTop w)).support
        have hinj : S1.card ≤ qPath.toFinset.card := by
          apply Finset.card_le_card_of_injOn
            (fun ν ↦ if hν : ν < Fintype.card V then hld.pathTop (hld.vertexOfDfn ⟨ν, hν⟩)
              else hld.shallowRoot)
          · intro ν hν1
            obtain ⟨hνS, _⟩ := Finset.mem_filter.mp hν1
            obtain ⟨_, hν_lt, hanc_w⟩ := hS ν hνS
            simp only [hν_lt, ↓reduceDIte]
            exact List.mem_toFinset.mpr
              ((hld.shallowTree_isTree.isAncestor_def _ _ _).mp (hld.pathTop_isAncestor hanc_w))
          · intro ν1 h1 ν2 h2 hEq
            obtain ⟨h1S, htop1⟩ := Finset.mem_filter.mp h1
            obtain ⟨h2S, htop2⟩ := Finset.mem_filter.mp h2
            obtain ⟨_, h1_lt, _⟩ := hS ν1 h1S
            obtain ⟨_, h2_lt, _⟩ := hS ν2 h2S
            simp only [h1_lt, h2_lt, ↓reduceDIte] at htop1 htop2 hEq
            have hv_eq : hld.vertexOfDfn ⟨ν1, h1_lt⟩ = hld.vertexOfDfn ⟨ν2, h2_lt⟩ := by
              rw [htop1, htop2, hEq]
            have h3 := congrArg hld.dfnVal hv_eq
            rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h3
            exact h3
        have hlen : qPath.toFinset.card ≤ qPath.length := List.toFinset_card_le _
        have hsup : qPath.length =
            hld.shallowTree.dist hld.shallowRoot (hld.pathTop w) + 1 := by
          rw [Walk.length_support, hld.shallowTree_isTree.uniquePath_length_eq_dist]
        have hlog := hld.shallowTree_dist_le_log (hld.pathTop w)
        omega
      have hS2_prop : ∀ ν ∈ S2,
          ∃ (hν : ν < Fintype.card V) (hpos : 0 < ν),
            hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨ν - 1, by omega⟩) w ∧
            hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨ν, hν⟩) w ∧
            (hld.vertexOfDfn ⟨ν - 1, by omega⟩ ∈ F.failedVerts ∨
              s(hld.vertexOfDfn ⟨ν - 1, by omega⟩, hld.vertexOfDfn ⟨ν, hν⟩) ∈ F.failedEdges) := by
        intro ν hν2
        obtain ⟨hνS, hntop⟩ := Finset.mem_filter.mp hν2
        obtain ⟨hν_nd, hν_lt, hanc_w⟩ := hS ν hνS
        simp only [hν_lt, ↓reduceDIte] at hntop
        have hst := (isSplitStart_eq_true_iff hld F ν).mp ((hnodes_iff ν).mp hν_nd)
        set vν := hld.vertexOfDfn ⟨ν, hν_lt⟩
        set pt := hld.pathTop vν
        have hpt_anc : hDFS.isTree.IsAncestor r pt.val vν := hld.pathTop_isAncestor_self vν
        have hpt_lt : hld.dfnVal pt.val < ν := by
          have hle := ((hld.dfn_subtree_iff _ _).mp hpt_anc).1
          rw [hld.dfnVal_vertexOfDfn] at hle
          have hne : hld.dfnVal pt.val ≠ ν := by
            intro hEq
            apply hntop
            have h1 : hld.vertexOfDfn ⟨ν, hν_lt⟩ =
                hld.vertexOfDfn ⟨hld.dfnVal pt.val, hld.dfnVal_lt_card pt.val⟩ :=
              congrArg hld.vertexOfDfn (Fin.ext hEq.symm)
            rw [hld.vertexOfDfn_dfnVal] at h1
            exact h1
          dsimp only at hle
          omega
        have hpos : 0 < ν := by omega
        have hprev_lt : ν - 1 < Fintype.card V := by omega
        set vprev := hld.vertexOfDfn ⟨ν - 1, hprev_lt⟩
        have hprev_in_path : vprev ∈ (hDFS.isTree.uniquePath pt.val vν).support := by
          rw [hld.dfn_solidPath_iff hpt_anc (hld.pathTop_of_isPathTop pt.property)]
          rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]
          dsimp only; omega
        have hprev_anc_ν : hDFS.isTree.IsAncestor r vprev vν := by
          have hpt_mem : pt.val ∈ (hDFS.isTree.uniquePath r vν).support :=
            (hDFS.isTree.isAncestor_def r pt.val vν).mp hpt_anc
          have h1 := hDFS.isTree.uniquePath_eq_of_isPath
            ((hDFS.isTree.uniquePath_isPath r vν).takeUntil hpt_mem)
          have h2 := hDFS.isTree.uniquePath_eq_of_isPath
            ((hDFS.isTree.uniquePath_isPath r vν).dropUntil hpt_mem)
          have hcat : (hDFS.isTree.uniquePath r pt.val).append
              (hDFS.isTree.uniquePath pt.val vν) = hDFS.isTree.uniquePath r vν := by
            rw [← h1, ← h2]
            exact Walk.take_spec _ hpt_mem
          have hmem_right : ∀ {a b c : V} (p : T.Walk a b) (q : T.Walk b c) {x : V},
              x ∈ q.support → x ∈ (p.append q).support := by
            intro a b c p q x hx
            cases q with
            | nil =>
              simp only [Walk.support_nil, List.mem_singleton] at hx
              subst hx; exact Walk.end_mem_support _
            | cons _ _ =>
              rw [Walk.support_append, Walk.support_cons, List.mem_cons] at *
              rcases hx with rfl | ht
              · exact List.mem_append_left _ (Walk.end_mem_support _)
              · exact List.mem_append_right _ ht
          rw [hDFS.isTree.isAncestor_def, ← hcat]
          exact hmem_right _ _ hprev_in_path
        have hprev_pt_anc : hDFS.isTree.IsAncestor r pt.val vprev := by
          rcases isAncestor_comparable_of_common hpt_anc hprev_anc_ν with h1 | h2
          · exact h1
          · have hle := ((hld.dfn_subtree_iff _ _).mp h2).1
            dsimp only [vprev] at hle
            rw [hld.dfnVal_vertexOfDfn] at hle
            dsimp only at hle
            have hEq : vprev = pt.val := hld.dfnVal_injective (by
              dsimp only [vprev]
              rw [hld.dfnVal_vertexOfDfn]
              dsimp only
              omega)
            rw [hEq]; exact hDFS.isTree.isAncestor_refl r pt.val
        have hprev_pt : hld.pathTop vprev = pt :=
          hld.pathTop_eq_of_isAncestor_of_pathTop_eq hprev_anc_ν hprev_pt_anc
        have hprev_anc_w : hDFS.isTree.IsAncestor r vprev w :=
          hDFS.isTree.isAncestor_trans hprev_anc_ν hanc_w
        have hg_false : isGoodSolidStep hld F (ν - 1) = false :=
          hst.2.2.resolve_left (by omega)
        have hν_eq : (ν - 1) + 1 = ν := by omega
        refine ⟨hν_lt, hpos, hprev_anc_w, hanc_w, ?_⟩
        by_contra hneither
        push Not at hneither
        have htrue : isGoodSolidStep hld F (ν - 1) = true := by
          rw [isGoodSolidStep_eq_true_iff]
          refine ⟨by omega, ?_, ?_, ?_, ?_⟩
          · have e1 : (⟨ν - 1, by omega⟩ : Fin (Fintype.card V)) = ⟨ν - 1, hprev_lt⟩ := rfl
            have e2 : (⟨ν - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = ⟨ν, hν_lt⟩ :=
              Fin.ext hν_eq
            rw [e1, e2]; exact hprev_pt
          · exact hneither.1
          · have e2 : (⟨ν - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = ⟨ν, hν_lt⟩ :=
              Fin.ext hν_eq
            rw [e2]; exact hst.2.1
          · have e2 : (⟨ν - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = ⟨ν, hν_lt⟩ :=
              Fin.ext hν_eq
            rw [e2]; exact hneither.2
        exact Bool.false_ne_true (hg_false.symm.trans htrue)
      let S2v := S2.filter (fun ν ↦
        if hν : 0 < ν ∧ ν < Fintype.card V then
          hld.vertexOfDfn ⟨ν - 1, by omega⟩ ∈ F.failedVerts
        else False)
      let S2e := S2.filter (fun ν ↦
        if hν : 0 < ν ∧ ν < Fintype.card V then
          s(hld.vertexOfDfn ⟨ν - 1, by omega⟩, hld.vertexOfDfn ⟨ν, hν.2⟩) ∈ F.failedEdges
        else False)
      have hS2_cov : S2 ⊆ S2v ∪ S2e := by
        intro ν hν2
        obtain ⟨hν_lt, hpos, _, _, hv | he⟩ := hS2_prop ν hν2
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hν2, by simp [hpos, hν_lt, hv]⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hν2, by simp [hpos, hν_lt, he]⟩)
      have hS2v_card : S2v.card ≤
          (F.failedVerts.filter (fun a ↦ hDFS.isTree.IsAncestor r a w)).card := by
        apply Finset.card_le_card_of_injOn
          (fun ν ↦ if hν : 0 < ν ∧ ν < Fintype.card V then
            hld.vertexOfDfn ⟨ν - 1, by omega⟩ else r)
        · intro ν hν
          obtain ⟨hν2, hp⟩ := Finset.mem_filter.mp hν
          obtain ⟨hν_lt, hpos, hprev_w, _, _⟩ := hS2_prop ν hν2
          simp only [hpos, hν_lt, and_self, ↓reduceDIte] at hp ⊢
          exact Finset.mem_filter.mpr ⟨hp, hprev_w⟩
        · intro ν1 h1 ν2 h2 hEq
          obtain ⟨h1_lt, h1_pos, _, _, _⟩ := hS2_prop ν1 (Finset.mem_filter.mp h1).1
          obtain ⟨h2_lt, h2_pos, _, _, _⟩ := hS2_prop ν2 (Finset.mem_filter.mp h2).1
          simp only [h1_pos, h1_lt, h2_pos, h2_lt, and_self, ↓reduceDIte] at hEq
          have h3 := congrArg hld.dfnVal hEq
          rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h3
          dsimp only at h3; omega
      have hS2e_card : S2e.card ≤
          (F.failedEdges.filter (fun e ↦ ∀ z ∈ e, hDFS.isTree.IsAncestor r z w)).card := by
        apply Finset.card_le_card_of_injOn
          (fun ν ↦ if hν : 0 < ν ∧ ν < Fintype.card V then
            s(hld.vertexOfDfn ⟨ν - 1, by omega⟩, hld.vertexOfDfn ⟨ν, hν.2⟩) else s(r, r))
        · intro ν hν
          obtain ⟨hν2, hp⟩ := Finset.mem_filter.mp hν
          obtain ⟨hν_lt, hpos, hprev_w, hν_w, _⟩ := hS2_prop ν hν2
          simp only [hpos, hν_lt, and_self, ↓reduceDIte] at hp ⊢
          refine Finset.mem_filter.mpr ⟨hp, fun z hz ↦ ?_⟩
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact hprev_w
          · exact hν_w
        · intro ν1 h1 ν2 h2 hEq
          obtain ⟨h1_lt, h1_pos, _, _, _⟩ := hS2_prop ν1 (Finset.mem_filter.mp h1).1
          obtain ⟨h2_lt, h2_pos, _, _, _⟩ := hS2_prop ν2 (Finset.mem_filter.mp h2).1
          simp only [h1_pos, h1_lt, h2_pos, h2_lt, and_self, ↓reduceDIte] at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, hEq2⟩ | ⟨hEq1, hEq2⟩
          · have h3 := congrArg hld.dfnVal hEq2
            rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h3
            exact h3
          · have ha := congrArg hld.dfnVal hEq1
            have hb := congrArg hld.dfnVal hEq2
            rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at ha hb
            dsimp only at ha hb; omega
      have hS2_card : S2.card ≤ maxFaultsOnRootLeafPath hDFS.isTree r F := by
        have hp := pathFaultCount_le_max hDFS.isTree r F w
        have hpf_eq : pathFaultCount hDFS.isTree r F w =
            (F.failedVerts.filter (fun a ↦ hDFS.isTree.IsAncestor r a w)).card +
            (F.failedEdges.filter (fun e ↦ ∀ z ∈ e, hDFS.isTree.IsAncestor r z w)).card := by
          unfold pathFaultCount
          exact congrArg₂ (· + ·) (congrArg Finset.card (by ext x; simp))
            (congrArg Finset.card (by ext x; simp))
        rw [hpf_eq] at hp
        have hu := le_trans (Finset.card_le_card hS2_cov) (Finset.card_union_le S2v S2e)
        omega
      have hS_le : S.card ≤ S1.card + S2.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
      omega }

theorem splitShallowDecomp_height (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    (splitShallowDecomp hDFS hld F).height =
      maxFaultsOnRootLeafPath hDFS.isTree r F + Nat.log 2 (Fintype.card V) + 1 := by
  rfl

end SplitShallow

/-! ### Fault-Tolerant DFS Procedures and Theorem `thm:k-fault` (`main.tex:390-393`) -/

section FaultTolerantDFS

variable {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {r : V}

/-- Equivalence between `{v : V // v ∈ activeVerts F}` and
`{v : V // v ∈ activeVerts F} ⊕ Empty`. -/
@[expose] def activeSumEmptyEquiv (F : FaultSet V) :
    {v : V // v ∈ activeVerts F} ≃ ({v : V // v ∈ activeVerts F} ⊕ Empty) where
  toFun u := Sum.inl u
  invFun
    | Sum.inl u => u
    | Sum.inr e => Empty.elim e
  left_inv _ := rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr e => Empty.elim e

/-- Equivalence between `Option {v : V // v ∈ activeVerts F}` (super-root augmented graph) and
`{v : V // v ∈ activeVerts F} ⊕ Unit`. -/
@[expose] def optionActiveEquiv (F : FaultSet V) :
    Option {v : V // v ∈ activeVerts F} ≃ ({v : V // v ∈ activeVerts F} ⊕ Unit) where
  toFun
    | some u => Sum.inl u
    | none => Sum.inr ()
  invFun
    | Sum.inl u => some u
    | Sum.inr () => none
  left_inv
    | some _ => rfl
    | none => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr () => rfl

/-- `RerootGraph` for the connected surviving graph `G \ F` (`E = Empty`). -/
noncomputable def RerootGraph.ofSurviving (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    RerootGraph hDFS hld (activeVerts F) (faultIsAllowed hld F) Empty where
  G' := SimpleGraph.comap (activeSumEmptyEquiv F).symm (survivingGraph G F)
  extraAdj := fun _ ↦ []
  orig_adj_of_allowed := fun u v hadj hall ↦ by
    have hall' := (faultIsAllowed_eq_true_iff hld F (hld.dfnVal_lt_card u.1)
      (hld.dfnVal_lt_card v.1)).mp hall
    rw [hld.vertexOfDfn_dfnVal, hld.vertexOfDfn_dfnVal] at hall'
    exact ⟨hadj, hall'.2.2⟩
  extraAdj_adj := fun _ _ h ↦ (List.not_mem_nil h).elim
  adj_cases_orig := fun u v hadj ↦ by
    left
    refine ⟨hadj.1, ?_⟩
    have hu := (Finset.mem_sdiff.mp u.2).2
    have hv := (Finset.mem_sdiff.mp v.2).2
    refine (faultIsAllowed_eq_true_iff hld F (hld.dfnVal_lt_card u.1)
      (hld.dfnVal_lt_card v.1)).mpr ?_
    rw [hld.vertexOfDfn_dfnVal, hld.vertexOfDfn_dfnVal]
    exact ⟨hu, hv, hadj.2⟩
  adj_extra_left := fun e _ _ ↦ Empty.elim e
  adj_extra_right := fun _ e _ ↦ Empty.elim e
  isAllowed_symm := faultIsAllowed_symm hld F

/-- `RerootGraph` for the super-root augmented surviving graph `augmentGraph (G \ F)` (`E = Unit`),
always connected regardless of whether `G \ F` is disconnected. -/
noncomputable def RerootGraph.ofSurvivingAug (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    RerootGraph hDFS hld (activeVerts F) (faultIsAllowed hld F) Unit where
  G' := SimpleGraph.comap (optionActiveEquiv F).symm (augmentGraph (survivingGraph G F))
  extraAdj := fun
    | Sum.inl _ => [Sum.inr ()]
    | Sum.inr () => (activeVerts F).attach.toList.map Sum.inl
  orig_adj_of_allowed := fun u v hadj hall ↦ by
    have hall' := (faultIsAllowed_eq_true_iff hld F (hld.dfnVal_lt_card u.1)
      (hld.dfnVal_lt_card v.1)).mp hall
    rw [hld.vertexOfDfn_dfnVal, hld.vertexOfDfn_dfnVal] at hall'
    exact ⟨hadj, hall'.2.2⟩
  extraAdj_adj := fun w u hu ↦ by
    cases w with
    | inl v =>
      simp only [List.mem_singleton] at hu
      subst hu
      simp [optionActiveEquiv]
    | inr u =>
      cases u
      simp only [List.mem_map] at hu
      obtain ⟨v, _, rfl⟩ := hu
      simp [optionActiveEquiv]
  adj_cases_orig := fun u v hadj ↦ by
    left
    refine ⟨hadj.1, ?_⟩
    have hu := (Finset.mem_sdiff.mp u.2).2
    have hv := (Finset.mem_sdiff.mp v.2).2
    refine (faultIsAllowed_eq_true_iff hld F (hld.dfnVal_lt_card u.1)
      (hld.dfnVal_lt_card v.1)).mpr ?_
    rw [hld.vertexOfDfn_dfnVal, hld.vertexOfDfn_dfnVal]
    exact ⟨hu, hv, hadj.2⟩
  adj_extra_left := fun e u hadj ↦ by
    cases e
    cases u with
    | inl v =>
      simp only [List.mem_map]
      exact ⟨v, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    | inr e' =>
      cases e'
      simp [optionActiveEquiv] at hadj
  adj_extra_right := fun u e _ ↦ by
    cases e
    simp
  isAllowed_symm := faultIsAllowed_symm hld F

/-- Fault-tolerant DFS tree of connected `G \ F` rooted at active vertex `r'` (`main.tex:388-393`),
including `2 n` steps for the linear-time shallow-tree update (`main.tex:380`). -/
noncomputable def faultTolerantDFSTree (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V)
    (r' : {v : V // v ∈ activeVerts F}) :
    SimpleGraph {v : V // v ∈ activeVerts F} × ℕ :=
  let spd := splitShallowDecomp hDFS hld F
  let rg := RerootGraph.ofSurviving hDFS hld F
  let fc := (buildCascadedD hDFS hld).1
  let e := activeSumEmptyEquiv F
  let stF := rerootExec spd rg true fc (e r')
  ((rerootTree spd rg true fc (e r')).map e.symm.toEmbedding, 2 * Fintype.card V + stF.steps)

/-- Fault-tolerant DFS forest of arbitrary (possibly disconnected) `G \ F`, represented as a DFS
tree of `augmentGraph (survivingGraph G F)` rooted at the super-root `none` (`main.tex:65-68, 392`),
including `2 n` steps for the linear-time shallow-tree update (`main.tex:380`). -/
noncomputable def faultTolerantDFSForest (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    SimpleGraph (Option {v : V // v ∈ activeVerts F}) × ℕ :=
  let spd := splitShallowDecomp hDFS hld F
  let rg := RerootGraph.ofSurvivingAug hDFS hld F
  let fc := (buildCascadedD hDFS hld).1
  let e := optionActiveEquiv F
  let stF := rerootExec spd rg true fc (e none)
  ((rerootTree spd rg true fc (e none)).map e.symm.toEmbedding, 2 * Fintype.card V + stF.steps)

private lemma survivingAug_connected (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    (RerootGraph.ofSurvivingAug hDFS hld F).G'.Connected := by
  have hconn := augmentGraph_connected (survivingGraph G F)
  have : Nonempty ({v : V // v ∈ activeVerts F} ⊕ Unit) := ⟨Sum.inr ()⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨w⟩ := hconn ((optionActiveEquiv F).symm x) ((optionActiveEquiv F).symm y)
  have hmap : ∀ {a b : Option {v : V // v ∈ activeVerts F}},
      (augmentGraph (survivingGraph G F)).Walk a b →
      (RerootGraph.ofSurvivingAug hDFS hld F).G'.Walk
        (optionActiveEquiv F a) (optionActiveEquiv F b) := by
    intro a b q
    induction q with
    | nil => exact Walk.nil
    | @cons u v z hadj _ ih =>
      exact Walk.cons (by simpa [RerootGraph.ofSurvivingAug] using hadj) ih
  exact ⟨by simpa only [Equiv.apply_symm_apply] using hmap w⟩

private lemma survivingAug_extraAdj_sum_le (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (F : FaultSet V) :
    (∑ w : {v : V // v ∈ activeVerts F} ⊕ Unit,
      ((RerootGraph.ofSurvivingAug hDFS hld F).extraAdj w).length) ≤ 2 * Fintype.card V := by
  rw [Fintype.sum_sum_type]
  have h1 : (∑ x : {v : V // v ∈ activeVerts F},
      ((RerootGraph.ofSurvivingAug hDFS hld F).extraAdj (Sum.inl x)).length) =
      (activeVerts F).card := by
    simp [RerootGraph.ofSurvivingAug]
  have h2 : (∑ x : Unit,
      ((RerootGraph.ofSurvivingAug hDFS hld F).extraAdj (Sum.inr x)).length) =
      (activeVerts F).card := by
    simp [RerootGraph.ofSurvivingAug, Finset.length_toList]
  have hle : (activeVerts F).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **Theorem `thm:k-fault`** (`main.tex:390-393`): an undirected graph `G` with DFS tree `T`
(`n = |V|`, `m = |E|`) can be preprocessed in `≤ 15m + 2n = O(m + n)` steps into a data structure
of `≤ 7m + n = O(m + n)` words (`D` + fractionally cascaded `D`), such that for ANY fault set `F`
of `k = |F|` failed vertices and edges (with `k' = maxFaultsOnRootLeafPath ≤ k`):
1. If `G \ F` is connected, `faultTolerantDFSTree` computes a valid DFS tree of `G \ F` rooted at
   any surviving vertex `r'` in `≤ 14 n (k' + log₂ n + 1) (log₂ n + 2)` steps.
2. In general (even if `G \ F` is disconnected), `faultTolerantDFSForest` computes a valid DFS tree
   of `augmentGraph (G \ F)` rooted at the super-root `none` (hence a DFS forest of `G \ F` by
   `augmentGraph_dfs_component_isDFSTreeAt`) in
   `≤ 16 n (k' + log₂ n + 1) (log₂ n + 2) + 1` steps. -/
theorem theorem_k_fault [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r) :
    ∃ (hld : HeavyLightDecomp hDFS.isTree r),
      let (D, dSteps) := buildAncestorArrays hDFS hld
      let (fc, fcSteps) := buildCascadedD hDFS hld
      (∑ u : V, (D u).size) + fc.wordSize ≤ 7 * G.edgeFinset.card + Fintype.card V ∧
      dSteps + fcSteps ≤ 15 * G.edgeFinset.card + 2 * Fintype.card V ∧
      ∀ (F : FaultSet V),
        let k' := maxFaultsOnRootLeafPath hDFS.isTree r F
        k' ≤ faultCount F ∧
        ((survivingGraph G F).Connected → ∀ (r' : {v : V // v ∈ activeVerts F}),
          let (Tstar, steps) := faultTolerantDFSTree hDFS hld F r'
          (survivingGraph G F).IsDFSTreeAt Tstar r' ∧
          steps ≤ 14 * Fintype.card V * (k' + Nat.log 2 (Fintype.card V) + 1) *
            (Nat.log 2 (Fintype.card V) + 2)) ∧
        (let (Tforest, steps) := faultTolerantDFSForest hDFS hld F
         (augmentGraph (survivingGraph G F)).IsDFSTreeAt Tforest none ∧
         steps ≤ 16 * Fintype.card V * (k' + Nat.log 2 (Fintype.card V) + 1) *
           (Nat.log 2 (Fintype.card V) + 2) + 1) := by
  obtain ⟨hld⟩ := exists_heavyLightDecomp hDFS.isTree r
  have hD := theorem_D hDFS hld
  have hFC := buildCascadedD_bounds hDFS hld
  dsimp only at hD hFC ⊢
  refine ⟨hld, by omega, by omega, fun F ↦ ?_⟩
  set k' := maxFaultsOnRootLeafPath hDFS.isTree r F
  set spd := splitShallowDecomp hDFS hld F
  have hht : spd.height = k' + Nat.log 2 (Fintype.card V) + 1 :=
    splitShallowDecomp_height hDFS hld F
  have hskip := totalDisallowedSum_fault_le hDFS hld F
  refine ⟨maxFaultsOnRootLeafPath_le_faultCount hDFS.isTree r F, ?_, ?_⟩
  · -- Part 1: Connected `G \ F`
    intro hconn r'
    let rg := RerootGraph.ofSurviving hDFS hld F
    let fc := (buildCascadedD hDFS hld).1
    let e := activeSumEmptyEquiv F
    have hconn' : rg.G'.Connected := by
      have : Nonempty ({v : V // v ∈ activeVerts F} ⊕ Empty) := ⟨e r'⟩
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := hconn (e.symm x) (e.symm y)
      have hmap : ∀ {a b : {v : V // v ∈ activeVerts F}},
          (survivingGraph G F).Walk a b → rg.G'.Walk (e a) (e b) := by
        intro a b q
        induction q with
        | nil => exact Walk.nil
        | @cons u v z hadj _ ih =>
          exact Walk.cons (by simpa [rg, RerootGraph.ofSurviving, e] using hadj) ih
      exact ⟨by simpa only [Equiv.apply_symm_apply] using hmap w⟩
    have hDFS' : rg.G'.IsDFSTreeAt (rerootTree spd rg true fc (e r')) (e r') :=
      rerootExec_isDFSTreeAt spd rg true hconn' (e r')
    have hDFS_surv : (survivingGraph G F).IsDFSTreeAt
        (faultTolerantDFSTree hDFS hld F r').1 r' :=
      isDFSTreeAt_of_equiv e.symm (G₁ := rg.G') (G₂ := survivingGraph G F)
        (fun _ _ ↦ Iff.rfl) hDFS'
    have hsteps : (rerootExec spd rg true fc (e r')).steps ≤
        10 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) +
        2 * totalDisallowedSum hDFS hld (activeVerts F) (faultIsAllowed hld F) +
        Fintype.card Empty +
        ∑ w : {v : V // v ∈ activeVerts F} ⊕ Empty, (rg.extraAdj w).length :=
      rerootExec_steps_le_FC spd rg (e r')
    have hext0 : (∑ w : {v : V // v ∈ activeVerts F} ⊕ Empty, (rg.extraAdj w).length) = 0 := by
      simp [rg, RerootGraph.ofSurviving]
    have hcardE : Fintype.card Empty = 0 := Fintype.card_empty
    rw [hht, hext0, hcardE] at hsteps
    refine ⟨hDFS_surv, ?_⟩
    change 2 * Fintype.card V + (rerootExec spd rg true fc (e r')).steps ≤ _
    set n := Fintype.card V
    set L := Nat.log 2 n
    have hskip' : totalDisallowedSum hDFS hld (activeVerts F) (faultIsAllowed hld F) ≤ n * k' :=
      hskip
    have h2nk : 2 * (n * k') = 2 * n * k' := by ring
    have h1 : 2 * n * k' ≤ 2 * n * (k' + L + 1) * (L + 2) := by
      have ha : k' ≤ (k' + L + 1) * (L + 2) := by
        calc k' ≤ k' + L + 1 := by omega
          _ ≤ (k' + L + 1) * (L + 2) := Nat.le_mul_of_pos_right _ (by omega)
      calc 2 * n * k' ≤ 2 * n * ((k' + L + 1) * (L + 2)) := Nat.mul_le_mul_left _ ha
        _ = 2 * n * (k' + L + 1) * (L + 2) := by ring
    have h2 : 2 * n ≤ 2 * n * (k' + L + 1) * (L + 2) := by
      have hb : 1 ≤ (k' + L + 1) * (L + 2) := by
        calc 1 ≤ k' + L + 1 := by omega
          _ ≤ (k' + L + 1) * (L + 2) := Nat.le_mul_of_pos_right _ (by omega)
      calc 2 * n = 2 * n * 1 := (Nat.mul_one _).symm
        _ ≤ 2 * n * ((k' + L + 1) * (L + 2)) := Nat.mul_le_mul_left _ hb
        _ = 2 * n * (k' + L + 1) * (L + 2) := by ring
    have hsum : 10 * n * (k' + L + 1) * (L + 2) + 2 * n * (k' + L + 1) * (L + 2) +
        2 * n * (k' + L + 1) * (L + 2) = 14 * n * (k' + L + 1) * (L + 2) := by ring
    omega
  · -- Part 2: Arbitrary (possibly disconnected) `G \ F` via super-root
    let rg := RerootGraph.ofSurvivingAug hDFS hld F
    let fc := (buildCascadedD hDFS hld).1
    let e := optionActiveEquiv F
    have hDFS' : rg.G'.IsDFSTreeAt (rerootTree spd rg true fc (e none)) (e none) :=
      rerootExec_isDFSTreeAt spd rg true (survivingAug_connected hDFS hld F) (e none)
    have hDFS_aug : (augmentGraph (survivingGraph G F)).IsDFSTreeAt
        (faultTolerantDFSForest hDFS hld F).1 none :=
      isDFSTreeAt_of_equiv e.symm (G₁ := rg.G') (G₂ := augmentGraph (survivingGraph G F))
        (fun _ _ ↦ Iff.rfl) hDFS'
    have hsteps : (rerootExec spd rg true fc (e none)).steps ≤
        10 * Fintype.card V * spd.height * (Nat.log 2 (Fintype.card V) + 2) +
        2 * totalDisallowedSum hDFS hld (activeVerts F) (faultIsAllowed hld F) +
        Fintype.card Unit +
        ∑ w : {v : V // v ∈ activeVerts F} ⊕ Unit, (rg.extraAdj w).length :=
      rerootExec_steps_le_FC spd rg (e none)
    have hext : (∑ w : {v : V // v ∈ activeVerts F} ⊕ Unit, (rg.extraAdj w).length) ≤
        2 * Fintype.card V := survivingAug_extraAdj_sum_le hDFS hld F
    have hcardU : Fintype.card Unit = 1 := Fintype.card_unit
    rw [hht, hcardU] at hsteps
    refine ⟨hDFS_aug, ?_⟩
    change 2 * Fintype.card V + (rerootExec spd rg true fc (e none)).steps ≤ _
    set n := Fintype.card V
    set L := Nat.log 2 n
    have hskip' : totalDisallowedSum hDFS hld (activeVerts F) (faultIsAllowed hld F) ≤ n * k' :=
      hskip
    have h2nk : 2 * (n * k') = 2 * n * k' := by ring
    have h1 : 2 * n * k' ≤ 2 * n * (k' + L + 1) * (L + 2) := by
      have ha : k' ≤ (k' + L + 1) * (L + 2) := by
        calc k' ≤ k' + L + 1 := by omega
          _ ≤ (k' + L + 1) * (L + 2) := Nat.le_mul_of_pos_right _ (by omega)
      calc 2 * n * k' ≤ 2 * n * ((k' + L + 1) * (L + 2)) := Nat.mul_le_mul_left _ ha
        _ = 2 * n * (k' + L + 1) * (L + 2) := by ring
    have h2 : 4 * n ≤ 4 * n * (k' + L + 1) * (L + 2) := by
      have hb : 1 ≤ (k' + L + 1) * (L + 2) := by
        calc 1 ≤ k' + L + 1 := by omega
          _ ≤ (k' + L + 1) * (L + 2) := Nat.le_mul_of_pos_right _ (by omega)
      calc 4 * n = 4 * n * 1 := (Nat.mul_one _).symm
        _ ≤ 4 * n * ((k' + L + 1) * (L + 2)) := Nat.mul_le_mul_left _ hb
        _ = 4 * n * (k' + L + 1) * (L + 2) := by ring
    have hsum : 10 * n * (k' + L + 1) * (L + 2) + 2 * n * (k' + L + 1) * (L + 2) +
        4 * n * (k' + L + 1) * (L + 2) = 16 * n * (k' + L + 1) * (L + 2) := by ring
    omega

end FaultTolerantDFS

end Papers.arxiv_1810_01726
