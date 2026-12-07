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

public import Papers.arxiv_1805_04966.TreeMetricDim
public import Papers.arxiv_1805_04966.Fig2Tree
public import Mathlib.Data.Finset.Sort

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Maximum Terminal Degree $\tau(T)$ and Excess Parameter $\mathcal{I}_k(T)$

This module formalizes the maximum terminal degree $\tau(T)$, the level partition
$\mathcal{M}_1(T), \dots, \mathcal{M}_r(T)$ and improved excess parameter $\mathcal{I}_k(T)$ from
Section 4.1 of `arXiv:1805.04966v2`, proves its telescoping supremum formula, compares it with
$\dim_k(T)$, and evaluates $\mathcal{I}_1(T)$, $\mathcal{I}_2(T)$, and $\mathcal{I}_3(T)$.

## Main declarations

* `Papers.arxiv_1805_04966.maxTerminalDegree`, `branchTailCount`, `levelValues`, `levelPart`,
  `levelPartition`, `ncard_levelPart_eq_one_iff`, `levelMaxTerminal`, `treeImprovedExcess`
* `Papers.arxiv_1805_04966.treeImprovedExcess_eq_sum_sup`,
  `Papers.arxiv_1805_04966.mul_card_add_treeImprovedExcess_le_sum_treeTermWeight`
* `Papers.arxiv_1805_04966.treeImprovedExcess_one`, `treeImprovedExcess_two`,
  `treeImprovedExcess_three`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v2`, Section 4.1):
* $\tau(T)$, level partition $\mathcal{M}_i(T)$, and $\mathcal{I}_k(T)$ (`main.tex:439-445`):
  `maxTerminalDegree`, `levelValues`, `levelPart`, `levelPartition`, `ncard_levelPart_eq_one_iff`,
  `levelMaxTerminal`, `treeImprovedExcess`.
* Evaluations for $k = 1, 2, 3$ (`main.tex:561, 619-620`):
  `treeImprovedExcess_one`, `treeImprovedExcess_two`, `treeImprovedExcess_three`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Maximum Terminal Degree $\tau(T)$ and Excess Parameter $\mathcal{I}_k(T)$ -/

section ImprovedParameters

variable {V : Type*}

/-- Maximum terminal degree `maxTerminalDegree G` ($\tau(G)$) among all vertices in
`exteriorMajorSet G`. -/
noncomputable def maxTerminalDegree (G : SimpleGraph V) [G.LocallyFinite] : ℕ :=
  sSup {d : ℕ | ∃ w ∈ exteriorMajorSet G, terminalDegree G w = d}

/-- Definitional expansion of `maxTerminalDegree`. -/
theorem maxTerminalDegree_def (G : SimpleGraph V) [G.LocallyFinite] :
    maxTerminalDegree G = sSup {d : ℕ | ∃ w ∈ exteriorMajorSet G, terminalDegree G w = d} := rfl

private lemma terminalDegreeSet_bddAbove [Finite V] (G : SimpleGraph V) [G.LocallyFinite] :
    BddAbove {d : ℕ | ∃ w ∈ exteriorMajorSet G, terminalDegree G w = d} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  rw [terminalDegree_def]
  exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- When `exteriorMajorSet G` is nonempty on a finite graph, `maxTerminalDegree G` is attained by
some `w ∈ exteriorMajorSet G`. -/
theorem exists_mem_exteriorMajorSet_maxTerminalDegree [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hM : (exteriorMajorSet G).Nonempty) :
    ∃ w ∈ exteriorMajorSet G, terminalDegree G w = maxTerminalDegree G := by
  obtain ⟨w, hw⟩ := hM
  rw [maxTerminalDegree_def]
  have hne : {d : ℕ | ∃ w ∈ exteriorMajorSet G, terminalDegree G w = d}.Nonempty :=
    ⟨terminalDegree G w, w, hw, rfl⟩
  exact Nat.sSup_mem hne (terminalDegreeSet_bddAbove G)

/-- Every `w ∈ exteriorMajorSet G` on a finite graph satisfies
`terminalDegree G w ≤ maxTerminalDegree G`. -/
theorem terminalDegree_le_maxTerminalDegree [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V} (hw : w ∈ exteriorMajorSet G) : terminalDegree G w ≤ maxTerminalDegree G :=
  le_csSup (terminalDegreeSet_bddAbove G) ⟨w, hw, rfl⟩

/-- When `exteriorMajorSet G` is nonempty on a finite graph, `2 ≤ maxTerminalDegree G`. -/
theorem two_le_maxTerminalDegree [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) : 2 ≤ maxTerminalDegree G := by
  obtain ⟨w, hw, heq⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
  rw [← heq]
  exact (mem_exteriorMajorSet_iff.mp hw).2

/-- Branch tail capacity `max (k - minTerminalDist G w) ((k + 1) / 2)` for an exterior major
vertex `w` at parameter `k`. -/
noncomputable def branchTailCount (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (w : V) : ℕ :=
  max (k - minTerminalDist G w) ((k + 1) / 2)

/-- Definitional expansion of `branchTailCount`. -/
theorem branchTailCount_def (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (w : V) :
    branchTailCount G k w = max (k - minTerminalDist G w) ((k + 1) / 2) := rfl

/-- Uniform subtraction formula `branchTailCount G k w = k - min (minTerminalDist G w) (k / 2)`. -/
theorem branchTailCount_eq_sub_min (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (w : V) :
    branchTailCount G k w = k - min (minTerminalDist G w) (k / 2) := by
  rw [branchTailCount_def]
  omega

/-- Connection between `treeTermWeight G k w` ($I_k(w)$) and `branchTailCount G k w`. -/
theorem treeTermWeight_eq_add_mul {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} {w : V}
    (hw : 2 ≤ terminalDegree G w) :
    treeTermWeight G k w = k + (terminalDegree G w - 2) * branchTailCount G k w := by
  rw [treeTermWeight_eq_min, branchTailCount_eq_sub_min]
  set m := min (minTerminalDist G w) (k / 2)
  have hm : m ≤ k := (min_le_right _ _).trans (Nat.div_le_self k 2)
  have hsplit : terminalDegree G w - 1 = 1 + (terminalDegree G w - 2) := by omega
  rw [hsplit, add_mul, one_mul]
  omega

/-- Distinct minimum terminal distances `minTerminalDist G w` realized on `exteriorMajorSet G`. -/
noncomputable def levelValues (G : SimpleGraph V) [G.LocallyFinite] [Finite V] : Finset ℕ :=
  ((Set.toFinite (exteriorMajorSet G)).toFinset).image (minTerminalDist G)

/-- Definitional expansion of `levelValues`. -/
theorem levelValues_def (G : SimpleGraph V) [G.LocallyFinite] [Finite V] :
    levelValues G =
      ((Set.toFinite (exteriorMajorSet G)).toFinset).image (minTerminalDist G) := rfl

@[simp, grind =]
theorem mem_levelValues_iff [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {l : ℕ} :
    l ∈ levelValues G ↔ ∃ w ∈ exteriorMajorSet G, minTerminalDist G w = l := by
  simp [levelValues_def]

/-- The level set `levelPart G l` ($\mathcal{M}_i(G)$) of exterior major vertices in
`exteriorMajorSet G` whose minimum terminal distance equals `l`. -/
def levelPart (G : SimpleGraph V) [G.LocallyFinite] (l : ℕ) : Set V :=
  {w : V | w ∈ exteriorMajorSet G ∧ minTerminalDist G w = l}

/-- Definitional expansion of `levelPart`. -/
theorem levelPart_def (G : SimpleGraph V) [G.LocallyFinite] (l : ℕ) :
    levelPart G l = {w : V | w ∈ exteriorMajorSet G ∧ minTerminalDist G w = l} := rfl

@[simp, grind =]
theorem mem_levelPart_iff {G : SimpleGraph V} [G.LocallyFinite] {l : ℕ} {w : V} :
    w ∈ levelPart G l ↔ w ∈ exteriorMajorSet G ∧ minTerminalDist G w = l := Iff.rfl

/-- Distinct levels yield disjoint `levelPart` sets. -/
theorem disjoint_levelPart_of_ne {G : SimpleGraph V} [G.LocallyFinite] {l₁ l₂ : ℕ}
    (hne : l₁ ≠ l₂) : Disjoint (levelPart G l₁) (levelPart G l₂) :=
  Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hne (hw₁.2.symm.trans hw₂.2)

/-- The union of `levelPart G l` over `l ∈ levelValues G` equals `exteriorMajorSet G`. -/
theorem biUnion_levelPart_eq_exteriorMajorSet [Finite V] (G : SimpleGraph V) [G.LocallyFinite] :
    (⋃ l ∈ (levelValues G : Set ℕ), levelPart G l) = exteriorMajorSet G := by
  ext w
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_levelValues_iff, mem_levelPart_iff]
  exact ⟨fun ⟨_, _, hw, _⟩ ↦ hw, fun hw ↦ ⟨minTerminalDist G w, ⟨w, hw, rfl⟩, hw, rfl⟩⟩

/-- The level partition `levelPartition G` ($\Pi = \{\mathcal{M}_1(G), \dots, \mathcal{M}_r(G)\}$)
of `exteriorMajorSet G` into nonempty level sets indexed by `levelValues G`. -/
noncomputable def levelPartition (G : SimpleGraph V) [G.LocallyFinite] [Finite V] :
    Set (Set V) :=
  levelPart G '' (levelValues G : Set ℕ)

/-- Definitional expansion of `levelPartition`. -/
theorem levelPartition_def (G : SimpleGraph V) [G.LocallyFinite] [Finite V] :
    levelPartition G = levelPart G '' (levelValues G : Set ℕ) := rfl

/-- Every part in `levelPartition G` is nonempty, pairwise disjoint, and covers
`exteriorMajorSet G`. -/
theorem levelPartition_spec [Finite V] (G : SimpleGraph V) [G.LocallyFinite] :
    (∅ ∉ levelPartition G) ∧
      (levelPartition G).PairwiseDisjoint id ∧
      ⋃₀ levelPartition G = exteriorMajorSet G := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, hl, hemp⟩
    obtain ⟨w, hw, hwl⟩ := mem_levelValues_iff.mp (Finset.mem_coe.mp hl)
    exact (hemp ▸ ⟨hw, hwl⟩ : w ∈ (∅ : Set V))
  · rintro A ⟨l₁, _, rfl⟩ B ⟨l₂, _, rfl⟩ hAB
    exact disjoint_levelPart_of_ne fun h ↦ hAB (congrArg (levelPart G) h)
  · rw [levelPartition_def, Set.sUnion_image, biUnion_levelPart_eq_exteriorMajorSet]

/-- A level set `levelPart G l` consists of a single vertex if and only if there is a unique
vertex `w ∈ exteriorMajorSet G` with `minTerminalDist G w = l`. -/
theorem ncard_levelPart_eq_one_iff (G : SimpleGraph V) [G.LocallyFinite] (l : ℕ) :
    (levelPart G l).ncard = 1 ↔ ∃! w : V, w ∈ exteriorMajorSet G ∧ minTerminalDist G w = l := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨w, hw_eq⟩
    have hw : w ∈ levelPart G l := hw_eq ▸ Set.mem_singleton w
    exact ⟨w, hw, fun w' hw' ↦ Set.mem_singleton_iff.mp (hw_eq ▸ hw')⟩
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, Set.Subset.antisymm (fun w' hw' ↦ Set.mem_singleton_iff.mpr (huniq w' hw')) ?_⟩
    exact Set.singleton_subset_iff.mpr hw

/-- Maximum terminal degree $\max_{w \in \mathcal{M}(G), l(w) = l} \mathrm{ter}(w)$ at level `l`. -/
noncomputable def levelMaxTerminal (G : SimpleGraph V) [G.LocallyFinite] [Finite V]
    (l : ℕ) : ℕ :=
  (((Set.toFinite (exteriorMajorSet G)).toFinset).filter
    fun w ↦ minTerminalDist G w = l).sup (terminalDegree G)

/-- Definitional expansion of `levelMaxTerminal`. -/
theorem levelMaxTerminal_def (G : SimpleGraph V) [G.LocallyFinite] [Finite V] (l : ℕ) :
    levelMaxTerminal G l =
      (((Set.toFinite (exteriorMajorSet G)).toFinset).filter
        fun w ↦ minTerminalDist G w = l).sup (terminalDegree G) := rfl

/-- The improved tree excess parameter $\mathcal{I}_k(G)$ defined over the level partition of
`exteriorMajorSet G`. -/
noncomputable def treeImprovedExcess (G : SimpleGraph V) [G.LocallyFinite] [Finite V]
    (k : ℕ) : ℕ :=
  let lv := levelValues G
  let r := lv.card
  if hr : r = 0 then 0 else
    let e : Fin r ≃o ↥lv := lv.orderIsoOfFin rfl
    let l : Fin r → ℕ := fun i ↦ (e i).val
    let t : Fin r → ℕ := fun i ↦ levelMaxTerminal G (l i)
    let valid : Finset (Fin r) := Finset.univ.filter fun i ↦ l i ≤ k / 2
    let sk : Fin r := if hval : valid.Nonempty then valid.max' hval else ⟨0, Nat.pos_of_ne_zero hr⟩
    let term1 := (t ⟨0, Nat.pos_of_ne_zero hr⟩ - 2) *
      max (k - l ⟨0, Nat.pos_of_ne_zero hr⟩) ((k + 1) / 2)
    let term2 := ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ i.val ∧ i.val ≤ sk.val),
      (let prevMax := (Finset.univ.filter fun j : Fin r ↦ j < i).sup t
       (if prevMax < t i then t i - prevMax else 0) * (k - l i))
    let maxUpTo := (Finset.univ.filter fun j : Fin r ↦ j ≤ sk).sup t
    let maxAfter := (Finset.univ.filter fun j : Fin r ↦ sk < j).sup t
    let term3 := (if maxUpTo < maxAfter then maxAfter - maxUpTo else 0) * ((k + 1) / 2)
    term1 + term2 + term3

/-- Definitional expansion of `treeImprovedExcess`. -/
theorem treeImprovedExcess_def (G : SimpleGraph V) [G.LocallyFinite] [Finite V] (k : ℕ) :
    treeImprovedExcess G k =
      let lv := levelValues G
      let r := lv.card
      if hr : r = 0 then 0 else
        let e : Fin r ≃o ↥lv := lv.orderIsoOfFin rfl
        let l : Fin r → ℕ := fun i ↦ (e i).val
        let t : Fin r → ℕ := fun i ↦ levelMaxTerminal G (l i)
        let valid : Finset (Fin r) := Finset.univ.filter fun i ↦ l i ≤ k / 2
        let sk : Fin r :=
          if hval : valid.Nonempty then valid.max' hval else ⟨0, Nat.pos_of_ne_zero hr⟩
        let term1 := (t ⟨0, Nat.pos_of_ne_zero hr⟩ - 2) *
          max (k - l ⟨0, Nat.pos_of_ne_zero hr⟩) ((k + 1) / 2)
        let term2 := ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ i.val ∧ i.val ≤ sk.val),
          (let prevMax := (Finset.univ.filter fun j : Fin r ↦ j < i).sup t
           (if prevMax < t i then t i - prevMax else 0) * (k - l i))
        let maxUpTo := (Finset.univ.filter fun j : Fin r ↦ j ≤ sk).sup t
        let maxAfter := (Finset.univ.filter fun j : Fin r ↦ sk < j).sup t
        let term3 := (if maxUpTo < maxAfter then maxAfter - maxUpTo else 0) * ((k + 1) / 2)
        term1 + term2 + term3 := rfl

/-- Telescoping representation of `treeImprovedExcess`:
`treeImprovedExcess G k = ∑ j ∈ Finset.Icc 3 τ(G), sup_{j ≤ ter w} branchTailCount G k w`. -/
theorem treeImprovedExcess_eq_sum_sup [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) (k : ℕ) :
    treeImprovedExcess G k =
      ∑ j ∈ Finset.Icc 3 (maxTerminalDegree G),
        (((Set.toFinite (exteriorMajorSet G)).toFinset).filter
          fun w ↦ j ≤ terminalDegree G w).sup (branchTailCount G k) := by
  let Mfin : Finset V := (Set.toFinite (exteriorMajorSet G)).toFinset
  let lv := levelValues G
  let r := lv.card
  have hlv_ne : lv.Nonempty := by
    obtain ⟨w, hw⟩ := hM
    exact ⟨minTerminalDist G w, mem_levelValues_iff.mpr ⟨w, hw, rfl⟩⟩
  have hr_pos : 0 < r := Finset.card_pos.mpr hlv_ne
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let e : Fin r ≃o ↥lv := lv.orderIsoOfFin rfl
  let l : Fin r → ℕ := fun i ↦ (e i).val
  let t : Fin r → ℕ := fun i ↦ levelMaxTerminal G (l i)
  have hl_mono : StrictMono l := fun i j hij ↦ e.strictMono hij
  have ht_ge2 : ∀ i : Fin r, 2 ≤ t i := fun i ↦ by
    obtain ⟨w, hw, hwl⟩ := mem_levelValues_iff.mp (e i).2
    have hmem : w ∈ Mfin.filter (fun w ↦ minTerminalDist G w = l i) :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw, hwl⟩
    exact hw.2.trans (Finset.le_sup (f := terminalDegree G) hmem)
  have ht_le_tau : ∀ i : Fin r, t i ≤ maxTerminalDegree G := fun i ↦ by
    refine Finset.sup_le fun w hw ↦ ?_
    exact terminalDegree_le_maxTerminalDegree
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hw).1)
  have ht_att : ∀ i : Fin r, ∃ w ∈ exteriorMajorSet G,
      minTerminalDist G w = l i ∧ terminalDegree G w = t i := fun i ↦ by
    obtain ⟨w₀, hw₀, hw₀l⟩ := mem_levelValues_iff.mp (e i).2
    let S := Mfin.filter fun w ↦ minTerminalDist G w = l i
    have hSne : S.Nonempty :=
      ⟨w₀, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw₀, hw₀l⟩⟩
    obtain ⟨w, hwS, hmax⟩ := Finset.exists_mem_eq_sup S hSne (terminalDegree G)
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hwS
    exact ⟨w, hwS.1, hwS.2, hmax.symm⟩
  let valid : Finset (Fin r) := Finset.univ.filter fun i ↦ l i ≤ k / 2
  let sk : Fin r := if hval : valid.Nonempty then valid.max' hval else ⟨0, hr_pos⟩
  have hl_le_half : ∀ {i : Fin r}, valid.Nonempty → i ≤ sk → l i ≤ k / 2 := fun {i} hval hi ↦ by
    have hsk : sk ∈ valid := by
      dsimp only [sk]; simp only [hval, ↓reduceDIte]; exact valid.max'_mem _
    have hisk : i ≤ valid.max' hval := by
      dsimp only [sk] at hi; simp only [hval, ↓reduceDIte] at hi; exact hi
    have hisk' : i ≤ sk := by dsimp only [sk]; simp only [hval, ↓reduceDIte]; exact hisk
    exact (hl_mono.monotone hisk').trans (Finset.mem_filter.mp hsk).2
  have hl_gt_half : ∀ {i : Fin r}, sk < i → k / 2 < l i := fun {i} hi ↦ by
    by_cases hval : valid.Nonempty
    · by_contra! hle
      have hmem : i ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hle_sk : i ≤ sk := by
        dsimp only [sk]; simp only [hval, ↓reduceDIte]; exact valid.le_max' i hmem
      exact absurd hle_sk (not_le.mpr hi)
    · have h0_not : (⟨0, hr_pos⟩ : Fin r) ∉ valid := fun h ↦ hval ⟨_, h⟩
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h0_not
      exact h0_not.trans (hl_mono (by
        dsimp only [sk] at hi; simp only [hval, ↓reduceDIte] at hi; exact hi))
  have hhit_ne : ∀ j ∈ Finset.Icc 3 (maxTerminalDegree G),
      (Finset.univ.filter fun i : Fin r ↦ j ≤ t i).Nonempty := fun j hj ↦ by
    obtain ⟨w, hw, hw_eq⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
    let i := e.symm ⟨minTerminalDist G w, mem_levelValues_iff.mpr ⟨w, hw, rfl⟩⟩
    have hli : l i = minTerminalDist G w := by
      dsimp only [l, i]; simp [e.apply_symm_apply]
    have hw_mem : w ∈ Mfin.filter fun u ↦ minTerminalDist G u = l i :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw, hli.symm⟩
    have hj_le : j ≤ t i := (Finset.mem_Icc.mp hj).2.trans (hw_eq ▸ Finset.le_sup hw_mem)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj_le⟩⟩
  let idx : ℕ → Fin r := fun j ↦
    if hj : j ∈ Finset.Icc 3 (maxTerminalDegree G) then
      (Finset.univ.filter fun i : Fin r ↦ j ≤ t i).min' (hhit_ne j hj)
    else ⟨0, hr_pos⟩
  have hsup_eq : ∀ j ∈ Finset.Icc 3 (maxTerminalDegree G),
      (Mfin.filter fun w ↦ j ≤ terminalDegree G w).sup (branchTailCount G k) =
        max (k - l (idx j)) ((k + 1) / 2) := fun j hj ↦ by
    have hidx_spec := Finset.min'_mem (Finset.univ.filter fun i : Fin r ↦ j ≤ t i) (hhit_ne j hj)
    have hj_ti : j ≤ t (idx j) := by
      dsimp only [idx]
      simp only [hj, ↓reduceDIte]
      exact (Finset.mem_filter.mp hidx_spec).2
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun w hw ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      let iw := e.symm ⟨minTerminalDist G w, mem_levelValues_iff.mpr ⟨w, hw.1, rfl⟩⟩
      have hliw : l iw = minTerminalDist G w := by dsimp only [l, iw]; simp [e.apply_symm_apply]
      have hle_tiw : j ≤ t iw := hw.2.trans (Finset.le_sup
        (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw.1, hliw.symm⟩))
      have hidx_le : idx j ≤ iw := by
        dsimp only [idx]; simp only [hj, ↓reduceDIte]
        exact Finset.min'_le _ iw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_tiw⟩)
      have hll : l (idx j) ≤ minTerminalDist G w := hliw ▸ hl_mono.monotone hidx_le
      rw [branchTailCount_def]
      exact max_le_max (Nat.sub_le_sub_left hll k) le_rfl
    · obtain ⟨w₀, hw₀, hw₀l, hw₀t⟩ := ht_att (idx j)
      have hw₀_mem : w₀ ∈ Mfin.filter fun w ↦ j ≤ terminalDegree G w :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw₀, hw₀t ▸ hj_ti⟩
      have hle := Finset.le_sup (f := branchTailCount G k) hw₀_mem
      rwa [branchTailCount_def, hw₀l] at hle
  have hsum_rhs :
      ∑ j ∈ Finset.Icc 3 (maxTerminalDegree G),
        (Mfin.filter fun w ↦ j ≤ terminalDegree G w).sup (branchTailCount G k) =
      ∑ i : Fin r, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
        max (k - l i) ((k + 1) / 2) := by
    rw [Finset.sum_congr rfl hsup_eq, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 3 (maxTerminalDegree G)) (t := (Finset.univ : Finset (Fin r)))
      (g := idx) (fun j _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.sum_const, smul_eq_mul]
  have hidx_iff : ∀ j ∈ Finset.Icc 3 (maxTerminalDegree G), ∀ i : Fin r,
      idx j = i ↔ j ≤ t i ∧ ∀ i' : Fin r, i' < i → t i' < j := fun j hj i ↦ by
    dsimp only [idx]; simp only [hj, ↓reduceDIte]
    constructor
    · intro heq
      have hmem := Finset.min'_mem _ (hhit_ne j hj)
      rw [heq, Finset.mem_filter] at hmem
      refine ⟨hmem.2, fun i' hi' ↦ ?_⟩
      by_contra! hle
      have hle' := Finset.min'_le (Finset.univ.filter fun x : Fin r ↦ j ≤ t x) i'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      rw [heq] at hle'
      exact not_lt.mpr hle' hi'
    · rintro ⟨hji, hlt⟩
      refine le_antisymm
        (Finset.min'_le (Finset.univ.filter fun x : Fin r ↦ j ≤ t x) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)) ?_
      by_contra! hmin_lt
      have hmem := Finset.min'_mem _ (hhit_ne j hj)
      have := hlt _ hmin_lt
      rw [Finset.mem_filter] at hmem
      omega
  have hcard0 : ((Finset.Icc 3 (maxTerminalDegree G)).filter
      fun j ↦ idx j = ⟨0, hr_pos⟩).card = t ⟨0, hr_pos⟩ - 2 := by
    have hset : (Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = ⟨0, hr_pos⟩) =
        Finset.Icc 3 (t ⟨0, hr_pos⟩) := by
      ext j
      rw [Finset.mem_filter]
      refine ⟨fun ⟨hj, h0⟩ ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          ((hidx_iff j hj _).mp h0).1⟩,
        fun hj ↦ ?_⟩
      have hj' := Finset.mem_Icc.mp hj
      have hj_full : j ∈ Finset.Icc 3 (maxTerminalDegree G) :=
        Finset.mem_Icc.mpr ⟨hj'.1, hj'.2.trans (ht_le_tau _)⟩
      exact ⟨hj_full, (hidx_iff j hj_full _).mpr ⟨hj'.2, fun i' hi' ↦ absurd hi'
        (Fin.not_lt.mpr (Nat.zero_le i'.val))⟩⟩
    rw [hset, Nat.card_Icc]
    have := ht_ge2 ⟨0, hr_pos⟩
    omega
  let prevMax : Fin r → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin r ↦ j < i).sup t
  have hprev_ge2 : ∀ i : Fin r, 1 ≤ i.val → 2 ≤ prevMax i := fun i hi ↦ by
    have h0_mem : (⟨0, hr_pos⟩ : Fin r) ∈ Finset.univ.filter fun j : Fin r ↦ j < i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hi⟩
    exact (ht_ge2 ⟨0, hr_pos⟩).trans (Finset.le_sup h0_mem)
  have hcard_i : ∀ i : Fin r, 1 ≤ i.val →
      ((Finset.Icc 3 (maxTerminalDegree G)).filter fun j ↦ idx j = i).card =
        if prevMax i < t i then t i - prevMax i else 0 := fun i hi ↦ by
    have h2p := hprev_ge2 i hi
    have hset : (Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i) =
        Finset.Icc (prevMax i + 1) (t i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj3, hj_tau⟩, hidx_i⟩
        have hj : j ∈ Finset.Icc 3 (maxTerminalDegree G) := Finset.mem_Icc.mpr ⟨hj3, hj_tau⟩
        obtain ⟨hji, hlt⟩ := (hidx_iff j hj i).mp hidx_i
        refine ⟨Nat.succ_le_of_lt ?_, hji⟩
        rcases eq_or_ne (Finset.univ.filter fun j' : Fin r ↦ j' < i) ∅ with hemp | hne
        · exfalso
          have h0 : (⟨0, hr_pos⟩ : Fin r) ∈ Finset.univ.filter fun j' : Fin r ↦ j' < i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hi⟩
          rw [hemp] at h0; exact Finset.notMem_empty _ h0
        · obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup
            (Finset.univ.filter fun j' : Fin r ↦ j' < i) (Finset.nonempty_iff_ne_empty.mpr hne) t
          dsimp only [prevMax]
          rw [hsup]
          exact hlt j₀ (Finset.mem_filter.mp hj₀).2
      · rintro ⟨hlo, hhi⟩
        have hj_full : j ∈ Finset.Icc 3 (maxTerminalDegree G) :=
          Finset.mem_Icc.mpr ⟨by omega, hhi.trans (ht_le_tau i)⟩
        refine ⟨⟨by omega, hhi.trans (ht_le_tau i)⟩,
          (hidx_iff j hj_full i).mpr ⟨hhi, fun i' hi' ↦ ?_⟩⟩
        have hle := Finset.le_sup (s := Finset.univ.filter fun j' : Fin r ↦ j' < i) (f := t)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'⟩)
        change t i' ≤ prevMax i at hle
        omega
    rw [hset, Nat.card_Icc]
    split_ifs <;> omega
  let S₀ : Finset (Fin r) := {⟨0, hr_pos⟩}
  let S₁ : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ 1 ≤ i.val ∧ i.val ≤ sk.val
  let S₂ : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ sk < i
  have huniv : (Finset.univ : Finset (Fin r)) = S₀ ∪ (S₁ ∪ S₂) := by
    ext i
    simp only [S₀, S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, true_and, Fin.ext_iff, Fin.lt_def, true_iff]
    omega
  have hdisj0 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi12
    rw [Finset.mem_singleton] at hi0
    subst hi0
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Fin.lt_def,
      true_and] at hi12
    omega
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and] at hi1 hi2
    omega
  have hsum_split :
      ∑ i : Fin r, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
        max (k - l i) ((k + 1) / 2) =
      (t ⟨0, hr_pos⟩ - 2) * max (k - l ⟨0, hr_pos⟩) ((k + 1) / 2) +
        (∑ i ∈ S₁, (if prevMax i < t i then t i - prevMax i else 0) * (k - l i)) +
        (∑ i ∈ S₂, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
          ((k + 1) / 2)) := by
    rw [huniv, Finset.sum_union hdisj0, Finset.sum_union hdisj12, Finset.sum_singleton, hcard0]
    have hS₁_eq : ∑ i ∈ S₁, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
        max (k - l i) ((k + 1) / 2) =
        ∑ i ∈ S₁, (if prevMax i < t i then t i - prevMax i else 0) * (k - l i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hval : valid.Nonempty := by
        by_contra hno
        have hsk_val : sk.val = 0 := by dsimp only [sk]; simp [hno]
        have hi2 : i.val ≤ sk.val := hi.2.2
        omega
      have hli_half : l i ≤ k / 2 := hl_le_half hval (Fin.le_def.mpr hi.2.2)
      rw [hcard_i i hi.2.1, max_eq_left (by omega)]
    have hS₂_eq : ∑ i ∈ S₂, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
        max (k - l i) ((k + 1) / 2) =
        ∑ i ∈ S₂, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
          ((k + 1) / 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hgt := hl_gt_half (Finset.mem_filter.mp hi).2
      rw [max_eq_right (by omega)]
    rw [hS₁_eq, hS₂_eq, add_assoc]
  let maxUpTo := (Finset.univ.filter fun j : Fin r ↦ j ≤ sk).sup t
  let maxAfter := (Finset.univ.filter fun j : Fin r ↦ sk < j).sup t
  have hS₂_sum :
      (∑ i ∈ S₂, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card *
        ((k + 1) / 2)) =
      (if maxUpTo < maxAfter then maxAfter - maxUpTo else 0) * ((k + 1) / 2) := by
    rw [← Finset.sum_mul]
    congr 1
    have hmax_up2 : 2 ≤ maxUpTo :=
      (ht_ge2 sk).trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
    have htau_eq : maxTerminalDegree G = max maxUpTo maxAfter := by
      refine le_antisymm ?_ (max_le (Finset.sup_le fun i _ ↦ ht_le_tau i)
        (Finset.sup_le fun i _ ↦ ht_le_tau i))
      obtain ⟨w, hw, hw_eq⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
      let iw := e.symm ⟨minTerminalDist G w, mem_levelValues_iff.mpr ⟨w, hw, rfl⟩⟩
      have hliw : l iw = minTerminalDist G w := by dsimp only [l, iw]; simp [e.apply_symm_apply]
      have hle_t : maxTerminalDegree G ≤ t iw := hw_eq ▸ Finset.le_sup
        (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw, hliw.symm⟩)
      rcases le_or_gt iw sk with hle | hgt
      · exact hle_t.trans ((Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ iw, hle⟩)).trans
          (le_max_left _ _))
      · exact hle_t.trans ((Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ iw, hgt⟩)).trans
          (le_max_right _ _))
    have hfilt_eq : (Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ sk < idx j) =
        Finset.Icc (maxUpTo + 1) maxAfter := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj3, hj_tau⟩, hgt⟩
        have hj : j ∈ Finset.Icc 3 (maxTerminalDegree G) := Finset.mem_Icc.mpr ⟨hj3, hj_tau⟩
        have hlt_j : maxUpTo < j := by
          by_contra! hle
          obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup
            (Finset.univ.filter fun i : Fin r ↦ i ≤ sk)
            ⟨sk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ t
          have hji₀ : j ≤ t i₀ := hle.trans hsup.le
          have hmin : idx j ≤ i₀ := by
            dsimp only [idx]; simp only [hj, ↓reduceDIte]
            exact Finset.min'_le (Finset.univ.filter fun x : Fin r ↦ j ≤ t x) i₀
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji₀⟩)
          exact absurd (hgt.trans_le hmin) (not_lt.mpr (Finset.mem_filter.mp hi₀).2)
        have hle_after : j ≤ maxAfter := by
          rw [htau_eq] at hj_tau
          omega
        exact ⟨Nat.succ_le_of_lt hlt_j, hle_after⟩
      · rintro ⟨hlo, hhi⟩
        have hj_full : j ∈ Finset.Icc 3 (maxTerminalDegree G) := by
          rw [Finset.mem_Icc, htau_eq]
          omega
        refine ⟨⟨by omega, by rw [htau_eq]; omega⟩, ?_⟩
        by_contra! hle_sk
        have hidx_mem := Finset.min'_mem (Finset.univ.filter fun i : Fin r ↦ j ≤ t i)
          (hhit_ne j hj_full)
        have hj_le_t : j ≤ t (idx j) := by
          dsimp only [idx] at hidx_mem ⊢; simp only [hj_full, ↓reduceDIte] at hidx_mem ⊢
          exact (Finset.mem_filter.mp hidx_mem).2
        have hle_up : t (idx j) ≤ maxUpTo :=
          Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_sk⟩)
        omega
    have hcard_sum :
        ∑ i ∈ S₂, ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i)).card =
          ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ sk < idx j)).card := by
      have hsub : ((Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ sk < idx j)) =
          S₂.biUnion fun i ↦ (Finset.Icc 3 (maxTerminalDegree G)).filter (fun j ↦ idx j = i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_biUnion, S₂, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hj, hgt⟩ ↦ ⟨idx j, hgt, hj, rfl⟩, fun ⟨_, hgt, hj, heq⟩ ↦ ⟨hj, heq ▸ hgt⟩⟩
      rw [hsub, Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
    rw [hcard_sum, hfilt_eq, Nat.card_Icc]
    split_ifs <;> omega
  rw [hsum_rhs, hsum_split, hS₂_sum]
  dsimp only [treeImprovedExcess]
  exact dite_eq_right fun h ↦ absurd h hr_ne

/-- Comparison with the $k$-metric dimension branch-weight sum:
`k * Mfin.card + treeImprovedExcess G k ≤ ∑ w ∈ Mfin, treeTermWeight G k w`. -/
theorem mul_card_add_treeImprovedExcess_le_sum_treeTermWeight [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hM : (exteriorMajorSet G).Nonempty) (k : ℕ) :
    k * ((Set.toFinite (exteriorMajorSet G)).toFinset).card + treeImprovedExcess G k ≤
      ∑ w ∈ (Set.toFinite (exteriorMajorSet G)).toFinset, treeTermWeight G k w := by
  classical
  let Mfin : Finset V := (Set.toFinite (exteriorMajorSet G)).toFinset
  rw [treeImprovedExcess_eq_sum_sup hM k]
  have hsum_w :
      ∑ w ∈ Mfin, treeTermWeight G k w =
        k * Mfin.card +
          ∑ w ∈ Mfin, ∑ _j ∈ Finset.Icc 3 (terminalDegree G w), branchTailCount G k w := by
    have hitem : ∀ w ∈ Mfin, treeTermWeight G k w =
        k + ∑ _j ∈ Finset.Icc 3 (terminalDegree G w), branchTailCount G k w := fun w hw ↦ by
      have hw2 : 2 ≤ terminalDegree G w := ((Set.Finite.mem_toFinset _).mp hw).2
      rw [treeTermWeight_eq_add_mul hw2, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        show terminalDegree G w + 1 - 3 = terminalDegree G w - 2 by omega]
    rw [Finset.sum_congr rfl hitem, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_comm k Mfin.card]
  have hswap :
      ∑ w ∈ Mfin, ∑ _j ∈ Finset.Icc 3 (terminalDegree G w), branchTailCount G k w =
        ∑ j ∈ Finset.Icc 3 (maxTerminalDegree G),
          ∑ w ∈ Mfin.filter (fun w ↦ j ≤ terminalDegree G w), branchTailCount G k w := by
    have hsub : ∀ w ∈ Mfin,
        ∑ _j ∈ Finset.Icc 3 (terminalDegree G w), branchTailCount G k w =
          ∑ j ∈ Finset.Icc 3 (maxTerminalDegree G),
            if j ≤ terminalDegree G w then branchTailCount G k w else 0 := fun w hw ↦ by
      have hle : terminalDegree G w ≤ maxTerminalDegree G :=
        terminalDegree_le_maxTerminalDegree ((Set.Finite.mem_toFinset _).mp hw)
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hsum_w, hswap]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
  exact Finset.sup_le fun w hw ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw

/-- On any locally finite graph, every exterior major vertex `w` satisfies
`1 ≤ minTerminalDist G w`. -/
theorem one_le_minTerminalDist_of_mem {G : SimpleGraph V} [G.LocallyFinite]
    {w : V} (hw : w ∈ exteriorMajorSet G) : 1 ≤ minTerminalDist G w := by
  have h1 : 1 ≤ terminalDegree G w := by have := hw.2; omega
  obtain ⟨u, hu, heq⟩ := exists_mem_terminalVertices_dist_eq_minTerminalDist h1
  rw [← heq]
  have huw : u ≠ w := by
    intro h
    have hdeg1 := (mem_terminalVertices_iff.mp hu).1
    have hdeg3 : 3 ≤ G.degree w := hw.1
    rw [h] at hdeg1
    omega
  exact (mem_terminalVertices_iff.mp hu).2.2.1.pos_dist_of_ne huw

private lemma treeImprovedExcess_eq_const_mul [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) {k c : ℕ}
    (hc : ∀ w ∈ exteriorMajorSet G, branchTailCount G k w = c) :
    treeImprovedExcess G k = (maxTerminalDegree G - 2) * c := by
  rw [treeImprovedExcess_eq_sum_sup hM k]
  have hconst : ∀ j ∈ Finset.Icc 3 (maxTerminalDegree G),
      (((Set.toFinite (exteriorMajorSet G)).toFinset).filter
        fun w ↦ j ≤ terminalDegree G w).sup (branchTailCount G k) = c := fun j hj ↦ by
    obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
    have hw₀_mem : w₀ ∈ ((Set.toFinite (exteriorMajorSet G)).toFinset).filter
        fun w ↦ j ≤ terminalDegree G w :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw₀, hmax ▸ (Finset.mem_Icc.mp hj).2⟩
    refine le_antisymm (Finset.sup_le fun w hw ↦ ?_) ?_
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      exact (hc w hw.1).le
    · calc c = branchTailCount G k w₀ := (hc w₀ hw₀).symm
        _ ≤ _ := Finset.le_sup hw₀_mem
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  congr 1

/-- Evaluation of `treeImprovedExcess G 1`: `treeImprovedExcess G 1 = maxTerminalDegree G - 2`. -/
theorem treeImprovedExcess_one [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) :
    treeImprovedExcess G 1 = maxTerminalDegree G - 2 := by
  refine (treeImprovedExcess_eq_const_mul hM (c := 1) fun w hw ↦ ?_).trans (mul_one _)
  have := one_le_minTerminalDist_of_mem hw
  rw [branchTailCount_def]
  omega

/-- Evaluation of `treeImprovedExcess G 2`: `treeImprovedExcess G 2 = maxTerminalDegree G - 2`. -/
theorem treeImprovedExcess_two [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) :
    treeImprovedExcess G 2 = maxTerminalDegree G - 2 := by
  refine (treeImprovedExcess_eq_const_mul hM (c := 1) fun w hw ↦ ?_).trans (mul_one _)
  have := one_le_minTerminalDist_of_mem hw
  rw [branchTailCount_def]
  omega

/-- Evaluation of `treeImprovedExcess G 3`:
`treeImprovedExcess G 3 = 2 * maxTerminalDegree G - 4`. -/
theorem treeImprovedExcess_three [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hM : (exteriorMajorSet G).Nonempty) :
    treeImprovedExcess G 3 = 2 * maxTerminalDegree G - 4 := by
  refine (treeImprovedExcess_eq_const_mul hM (c := 2) fun w hw ↦ ?_).trans ?_
  · have := one_le_minTerminalDist_of_mem hw
    rw [branchTailCount_def]
    omega
  · omega

end ImprovedParameters

end Papers.arxiv_1805_04966
