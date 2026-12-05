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

public import Papers.arxiv_1805_04966.DimensionalityBasic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Prod
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Dimensionality Bounds and Characterizations for Paths, Cycles, Products, and Cliques

This module establishes the structural dimensionality results of Section 3 of `arXiv:1805.04966v1`:
exact values of $\mathfrak{d}(G)$ and $\mathfrak{d}^*(G)$ on path graphs $P_n$ and cycle graphs
$C_n$ ($n \ge 3$), the characterization of connected graphs with $\mathfrak{d}(G) = n - 1$ as
paths or odd cycles, the lower bound $\mathfrak{d}(G \square H) \ge 3$ for connected Cartesian
products, and the clique-number upper bound $\mathfrak{d}(G) \le n - \omega(G) + 1$ for
non-complete graphs.

## Main declarations

* `Papers.arxiv_1805_04966.minDistinguishingCard_pathGraph`,
  `Papers.arxiv_1805_04966.maxDistinguishingCard_pathGraph`
* `Papers.arxiv_1805_04966.minDistinguishingCard_cycleGraph_of_odd`,
  `Papers.arxiv_1805_04966.maxDistinguishingCard_cycleGraph_of_odd`,
  `Papers.arxiv_1805_04966.minDistinguishingCard_cycleGraph_of_even`
* `Papers.arxiv_1805_04966.minDistinguishingCard_eq_card_sub_one_iff`
* `Papers.arxiv_1805_04966.three_le_minDistinguishingCard_boxProd`
* `Papers.arxiv_1805_04966.minDistinguishingCard_le_card_sub_cliqueNum_add_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v1`), Section 3:
* Theorem 8 (`main.tex:158-160`, characterizing $\mathfrak{d}(G) = n - 1$ as paths and odd cycles):
  `minDistinguishingCard_eq_card_sub_one_iff` (together with `minDistinguishingCard_pathGraph` and
  `minDistinguishingCard_cycleGraph_of_odd`).
* Proposition 9 (`main.tex:162-164`): `minDistinguishingCard_cycleGraph_of_even`.
* Proposition 10 (`main.tex:173-175`): `three_le_minDistinguishingCard_boxProd`.
* Theorem 11 (`main.tex:179-181`): `minDistinguishingCard_le_card_sub_cliqueNum_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Cardinality Helpers for Distinguishing Sets -/

section Helpers

variable {V : Type*}

private lemma ncard_distinguishingSet_le_card_sub [Fintype V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} (hS : ∀ z ∈ S, z ∉ distinguishingSet G x y) :
    (distinguishingSet G x y).ncard ≤ Fintype.card V - S.card := by
  have hsub : distinguishingSet G x y ⊆ ((S : Set V)ᶜ) := fun z hz hzS ↦ hS z hzS hz
  calc (distinguishingSet G x y).ncard
      ≤ ((S : Set V)ᶜ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Nat.card V - (S : Set V).ncard := Set.ncard_compl _
    _ = Fintype.card V - S.card := by rw [Nat.card_eq_fintype_card, Set.ncard_coe_finset]

private lemma card_sub_le_ncard_distinguishingSet [Fintype V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} (hS : ∀ z : V, z ∉ distinguishingSet G x y → z ∈ S) :
    Fintype.card V - S.card ≤ (distinguishingSet G x y).ncard := by
  have hsub : ((S : Set V)ᶜ) ⊆ distinguishingSet G x y := fun z hz ↦ by
    by_contra hnot
    exact hz (hS z hnot)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_compl, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hle

private lemma ncard_distinguishingSet_eq_card_sub [Fintype V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} (hS : ∀ z : V, z ∉ distinguishingSet G x y ↔ z ∈ S) :
    (distinguishingSet G x y).ncard = Fintype.card V - S.card := by
  have hcompl : distinguishingSet G x y = ((S : Set V)ᶜ) := by
    ext z
    simpa [Set.mem_compl_iff, Finset.mem_coe] using (hS z).not
  rw [hcompl, Set.ncard_compl, Nat.card_eq_fintype_card, Set.ncard_coe_finset]

private lemma ncard_distinguishingSet_eq_card [Fintype V] {G : SimpleGraph V} {x y : V}
    (hS : ∀ z : V, z ∈ distinguishingSet G x y) :
    (distinguishingSet G x y).ncard = Fintype.card V := by
  have huniv : distinguishingSet G x y = Set.univ := Set.eq_univ_iff_forall.mpr hS
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]

end Helpers

/-! ### 2. Path Graphs -/

section PathGraphs

/-- For `1 ≤ n`, the path graph `pathGraph n` is connected. -/
theorem connected_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨0, hn⟩⟩⟩
  rw [← edist_ne_top_iff_reachable, edist_pathGraph]
  exact ENat.natCast_ne_top _

/-- In `pathGraph n`, a vertex `z` fails to distinguish `x ≠ y` iff `2 * z.val = x.val + y.val`. -/
theorem notMem_distinguishingSet_pathGraph_iff {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) :
    z ∉ distinguishingSet (pathGraph n) x y ↔ 2 * z.val = x.val + y.val := by
  rw [mem_distinguishingSet_iff, not_not, edist_pathGraph, edist_pathGraph, Nat.cast_inj]
  have hne : (x.val : ℤ) ≠ (y.val : ℤ) := fun h ↦ hxy (Fin.ext (Int.ofNat.inj h))
  have hnat :
      Int.natAbs ((z.val : ℤ) - (x.val : ℤ)) = Int.natAbs ((z.val : ℤ) - (y.val : ℤ)) ↔
        2 * (z.val : ℤ) = (x.val : ℤ) + (y.val : ℤ) := by
    rw [Int.natAbs_eq_natAbs_iff]
    constructor
    · rintro (h | h) <;> omega
    · intro h; right; omega
  rw [hnat]
  omega

/-- For `3 ≤ n`, the minimum distinguishing cardinality of `pathGraph n` is `n - 1`. -/
theorem minDistinguishingCard_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    minDistinguishingCard (pathGraph n) = n - 1 := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  refine le_antisymm ?_ ?_
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨2, by omega⟩
    let z₀ : Fin n := ⟨1, by omega⟩
    have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]
    have hcard : (distinguishingSet (pathGraph n) x y).ncard =
        Fintype.card (Fin n) - ({z₀} : Finset (Fin n)).card :=
      ncard_distinguishingSet_eq_card_sub fun z ↦ by
        rw [notMem_distinguishingSet_pathGraph_iff hxy, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [x, y, z₀]
        omega
    rw [Fintype.card_fin, Finset.card_singleton] at hcard
    exact hcard ▸ minDistinguishingCard_le_ncard hxy
  · obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min (pathGraph n)
    rw [← heq]
    by_cases hex : ∃ z₀ : Fin n, z₀ ∉ distinguishingSet (pathGraph n) x y
    · obtain ⟨z₀, hz₀⟩ := hex
      have hsub : ∀ z : Fin n, z ∉ distinguishingSet (pathGraph n) x y →
          z ∈ ({z₀} : Finset (Fin n)) := fun z hz ↦ by
        rw [notMem_distinguishingSet_pathGraph_iff hxy] at hz hz₀
        rw [Finset.mem_singleton]
        exact Fin.ext (by omega)
      have hle := card_sub_le_ncard_distinguishingSet hsub
      simpa [Fintype.card_fin] using hle
    · push Not at hex
      rw [ncard_distinguishingSet_eq_card hex, Fintype.card_fin]
      omega

/-- For `3 ≤ n`, the maximum distinguishing cardinality of `pathGraph n` is `n`. -/
theorem maxDistinguishingCard_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    maxDistinguishingCard (pathGraph n) = n := by
  refine le_antisymm ?_ ?_
  · exact (maxDistinguishingCard_le_card (pathGraph n)).trans_eq (Fintype.card_fin n)
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]
    have hmem : ∀ z : Fin n, z ∈ distinguishingSet (pathGraph n) x y := fun z ↦ by
      by_contra hnot
      change z ∉ distinguishingSet (pathGraph n) x y at hnot
      rw [notMem_distinguishingSet_pathGraph_iff hxy] at hnot
      dsimp only [x, y] at hnot
      omega
    have hcard : (distinguishingSet (pathGraph n) x y).ncard = n := by
      rw [ncard_distinguishingSet_eq_card hmem, Fintype.card_fin]
    exact hcard.symm.trans_le (ncard_le_maxDistinguishingCard hxy)

end PathGraphs

/-! ### 3. Cycle Graphs -/

section CycleGraphs

private lemma min_val_neg_eq_iff {n : ℕ} [NeZero n] (a b : Fin n) :
    min a.val (-a).val = min b.val (-b).val ↔ a = b ∨ a = -b := by
  have hn : 0 < n := NeZero.pos n
  have hneg : ∀ c : Fin n, (-c).val = if c.val = 0 then 0 else n - c.val := fun c ↦ by
    rw [Fin.val_neg]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (by simp [h1])).elim
    · exact (h1 (Fin.ext h2)).elim
    · rfl
  constructor
  · intro h
    rw [hneg a, hneg b] at h
    split_ifs at h with ha hb hb
    · exact Or.inl (Fin.ext (by omega))
    · exfalso; have := b.isLt; omega
    · exfalso; have := a.isLt; omega
    · have ha' : a.val < n := a.isLt
      have hb' : b.val < n := b.isLt
      rcases (by omega : a.val = b.val ∨ a.val = n - b.val) with heq | heq
      · exact Or.inl (Fin.ext heq)
      · right
        apply Fin.ext
        rw [hneg b]
        split_ifs
        exact heq
  · rintro (rfl | rfl)
    · rfl
    · rw [neg_neg, Nat.min_comm]

/-- In `cycleGraph n`, a vertex `z` fails to distinguish `x ≠ y` iff `z + z = x + y` in `Fin n`. -/
theorem notMem_distinguishingSet_cycleGraph_iff {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) :
    z ∉ distinguishingSet (cycleGraph n) x y ↔ z + z = x + y := by
  have : NeZero n := x.neZero
  rw [mem_distinguishingSet_iff, not_not, edist_cycleGraph, edist_cycleGraph, Nat.cast_inj,
    cycleDist_def, cycleDist_def]
  have h1 : z - x = -(x - z) := by abel
  have h2 : z - y = -(y - z) := by abel
  rw [h1, h2, min_val_neg_eq_iff]
  constructor
  · rintro (heq | heq)
    · exfalso
      apply hxy
      calc x = (x - z) + z := (sub_add_cancel x z).symm
        _ = (y - z) + z := by rw [heq]
        _ = y := sub_add_cancel y z
    · have hzx : x - z = z - y := by rw [heq]; abel
      calc z + z = z + (z - y) + y := by abel
        _ = z + (x - z) + y := by rw [← hzx]
        _ = x + y := by abel
  · intro hz
    right
    calc x - z = (x + y) - z - y := by abel
      _ = (z + z) - z - y := by rw [hz]
      _ = -(y - z) := by abel

private lemma existsUnique_two_mul_eq_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (w : Fin n) :
    ∃! z : Fin n, z + z = w := by
  have : NeZero n := ⟨by omega⟩
  let c : Fin n := Fin.ofNat n ((n + 1) / 2)
  have hc2 : c + c = 1 := by
    obtain ⟨k, rfl⟩ := hodd
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_one' (2 * k + 1)]
    have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hk]
    have hmod : (k + 1) % (2 * k + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show k + 1 + (k + 1) = 1 + (2 * k + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨c * w, ?_, fun z hz ↦ ?_⟩
  · calc c * w + c * w = (c + c) * w := (add_mul c c w).symm
      _ = 1 * w := by rw [hc2]
      _ = w := one_mul w
  · calc z = 1 * z := (one_mul z).symm
      _ = (c + c) * z := by rw [hc2]
      _ = c * (z + z) := by rw [add_mul, ← mul_add]
      _ = c * w := by rw [hz]

private lemma ncard_distinguishingSet_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {x y : Fin n} (hxy : x ≠ y) :
    (distinguishingSet (cycleGraph n) x y).ncard = n - 1 := by
  obtain ⟨z₀, hz₀, huniq⟩ := existsUnique_two_mul_eq_of_odd hn hodd (x + y)
  have hcard : (distinguishingSet (cycleGraph n) x y).ncard =
      Fintype.card (Fin n) - ({z₀} : Finset (Fin n)).card :=
    ncard_distinguishingSet_eq_card_sub fun z ↦ by
      rw [notMem_distinguishingSet_cycleGraph_iff hxy, Finset.mem_singleton]
      exact ⟨huniq z, fun heq ↦ heq ▸ hz₀⟩
  rwa [Fintype.card_fin, Finset.card_singleton] at hcard

/-- For odd `n ≥ 3`, the minimum distinguishing cardinality of `cycleGraph n` is `n - 1`. -/
theorem minDistinguishingCard_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    minDistinguishingCard (cycleGraph n) = n - 1 := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min (cycleGraph n)
  rw [← heq, ncard_distinguishingSet_cycleGraph_of_odd hn hodd hxy]

/-- For odd `n ≥ 3`, the maximum distinguishing cardinality of `cycleGraph n` is `n - 1`. -/
theorem maxDistinguishingCard_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    maxDistinguishingCard (cycleGraph n) = n - 1 := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_max (cycleGraph n)
  rw [← heq, ncard_distinguishingSet_cycleGraph_of_odd hn hodd hxy]

/-- For even `n ≥ 4`, the minimum distinguishing cardinality of `cycleGraph n` is `n - 2`. -/
theorem minDistinguishingCard_cycleGraph_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    minDistinguishingCard (cycleGraph n) = n - 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨m, hm⟩ := heven
  let h : Fin n := ⟨m, by omega⟩
  have hh : h + h = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    change (m + m) % n = 0
    rw [← hm, Nat.mod_self]
  have htwo_sol : ∀ {z₀ z w : Fin n}, z₀ + z₀ = w → z + z = w → z = z₀ ∨ z = z₀ + h := by
    intro z₀ z w hz₀ hz
    set d := z - z₀
    have hd : d + d = 0 := by
      calc (z - z₀) + (z - z₀) = (z + z) - (z₀ + z₀) := by abel
        _ = w - w := by rw [hz, hz₀]
        _ = 0 := sub_self w
    have hmod : (d.val + d.val) % n = 0 := by
      rw [← Fin.val_add, hd, Fin.val_zero]
    have hdiv : (d.val + d.val) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hmul : n * ((d.val + d.val) / n) = d.val + d.val := by
      have h := Nat.div_add_mod (d.val + d.val) n
      rw [hmod, add_zero] at h
      exact h
    have hq : (d.val + d.val) / n = 0 ∨ (d.val + d.val) / n = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv)
    rcases hq with h0 | h1
    · left
      rw [h0, mul_zero] at hmul
      have hd0 : d = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      exact sub_eq_zero.mp hd0
    · right
      rw [h1, mul_one] at hmul
      have hdh : d = h := Fin.ext (by dsimp only [h]; omega)
      calc z = z₀ + d := (add_sub_cancel z₀ z).symm
        _ = z₀ + h := by rw [hdh]
  refine le_antisymm ?_ ?_
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨2, by omega⟩
    let z₁ : Fin n := ⟨1, by omega⟩
    let z₂ : Fin n := ⟨m + 1, by omega⟩
    have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]
    have hz12 : z₁ ≠ z₂ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only [z₁, z₂] at this
      omega
    have hz1_sol : z₁ + z₁ = x + y := by
      apply Fin.ext
      simp only [Fin.val_add, z₁, x, y]
    have hz2_eq : z₂ = z₁ + h := by
      apply Fin.ext
      simp only [Fin.val_add, z₁, z₂, h]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hz2_sol : z₂ + z₂ = x + y := by
      rw [hz2_eq]
      calc (z₁ + h) + (z₁ + h) = (z₁ + z₁) + (h + h) := by abel
        _ = (x + y) + 0 := by rw [hz1_sol, hh]
        _ = x + y := add_zero _
    have hS : ∀ z ∈ ({z₁, z₂} : Finset (Fin n)), z ∉ distinguishingSet (cycleGraph n) x y := by
      intro z hz
      rw [notMem_distinguishingSet_cycleGraph_iff hxy]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hz1_sol
      · rw [Finset.mem_singleton.mp hz']; exact hz2_sol
    have hle := ncard_distinguishingSet_le_card_sub hS
    rw [Fintype.card_fin, Finset.card_pair hz12] at hle
    exact (minDistinguishingCard_le_ncard hxy).trans hle
  · obtain ⟨x, y, hxy, heq⟩ := exists_ne_ncard_distinguishingSet_eq_min (cycleGraph n)
    rw [← heq]
    by_cases hex : ∃ z₀ : Fin n, z₀ + z₀ = x + y
    · obtain ⟨z₀, hz₀⟩ := hex
      have hsub : ∀ z : Fin n, z ∉ distinguishingSet (cycleGraph n) x y →
          z ∈ ({z₀, z₀ + h} : Finset (Fin n)) := fun z hz ↦ by
        rw [notMem_distinguishingSet_cycleGraph_iff hxy] at hz
        rcases htwo_sol hz₀ hz with rfl | rfl <;> simp
      have hle := card_sub_le_ncard_distinguishingSet hsub
      have hcard2 : ({z₀, z₀ + h} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Fintype.card_fin] at hle
      omega
    · push Not at hex
      have hmem : ∀ z : Fin n, z ∈ distinguishingSet (cycleGraph n) x y := fun z ↦ by
        by_contra hnot
        change z ∉ distinguishingSet (cycleGraph n) x y at hnot
        rw [notMem_distinguishingSet_cycleGraph_iff hxy] at hnot
        exact hex z hnot
      rw [ncard_distinguishingSet_eq_card hmem, Fintype.card_fin]
      omega

end CycleGraphs

/-! ### 4. Characterization of $\mathfrak{d}(G) = n - 1$ -/

section CardSubOne

variable {V : Type*}

private lemma degree_le_two_of_minDistinguishingCard_eq_card_sub_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (heq : minDistinguishingCard G = Fintype.card V - 1) (v : V) : G.degree v ≤ 2 := by
  classical
  by_contra hlt
  have hdeg : 3 ≤ G.degree v := by omega
  rw [← card_neighborFinset_eq_degree] at hdeg
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdeg
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
  rw [hTeq] at hTsub
  have hadj1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (hTsub (by simp))
  have hadj2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp (hTsub (by simp))
  have hadj3 : G.Adj v u₃ := (G.mem_neighborFinset v u₃).mp (hTsub (by simp))
  have hdist_one_or_two : ∀ {a b : V}, a ≠ b → G.Adj v a → G.Adj v b →
      G.dist a b = 1 ∨ G.dist a b = 2 := fun {a b} hab hva hvb ↦ by
    have hpos : 0 < G.dist a b := hG.pos_dist_of_ne hab
    let w : G.Walk a b := .cons hva.symm (.cons hvb .nil)
    have hed : G.edist a b ≤ 2 := (edist_le w).trans_eq (by simp [w])
    rw [← (hG a b).coe_dist_eq_edist] at hed
    have hle : G.dist a b ≤ 2 := by exact_mod_cast hed
    omega
  have hd12 := hdist_one_or_two h12 hadj1 hadj2
  have hd13 := hdist_one_or_two h13 hadj1 hadj3
  have hd23 := hdist_one_or_two h23 hadj2 hadj3
  have hv1 : G.dist v u₁ = 1 := dist_eq_one_iff_adj.mpr hadj1
  have hv2 : G.dist v u₂ = 1 := dist_eq_one_iff_adj.mpr hadj2
  have hv3 : G.dist v u₃ = 1 := dist_eq_one_iff_adj.mpr hadj3
  have hbad : ∀ {x y a : V}, x ≠ y → G.dist v x = G.dist v y →
      G.dist a x = G.dist a y → v ≠ a → False := fun {x y a} hxy hvx hax hva ↦ by
    have hS : ∀ z ∈ ({v, a} : Finset V), z ∉ distinguishingSet G x y := by
      intro z hz
      rw [mem_distinguishingSet_iff_dist hG, not_not]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvx
      · rw [Finset.mem_singleton.mp hz']; exact hax
    have hle := ncard_distinguishingSet_le_card_sub hS
    rw [Finset.card_pair hva] at hle
    have hmin := (minDistinguishingCard_le_ncard hxy).trans hle
    omega
  rcases (by omega :
      G.dist u₁ u₂ = G.dist u₁ u₃ ∨ G.dist u₁ u₂ = G.dist u₂ u₃ ∨ G.dist u₁ u₃ = G.dist u₂ u₃) with
    h | h | h
  · exact hbad h23 (hv2.trans hv3.symm) h hadj1.ne
  · exact hbad h13 (hv1.trans hv3.symm) (by rw [G.dist_comm (u := u₂) (v := u₁)]; exact h) hadj2.ne
  · exact hbad h12 (hv1.trans hv2.symm)
      (by rw [G.dist_comm (u := u₃) (v := u₁), G.dist_comm (u := u₃) (v := u₂)]; exact h) hadj3.ne

/-- A finite connected graph `G` of order `n ≥ 3` satisfies `minDistinguishingCard G = n - 1`
if and only if `G` is isomorphic to the path graph `P_n` or to an odd cycle graph `C_n`. -/
theorem minDistinguishingCard_eq_card_sub_one_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    minDistinguishingCard G = Fintype.card V - 1 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        (Odd (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  classical
  constructor
  · intro heq
    have hdeg : ∀ v : V, G.degree v ≤ 2 :=
      degree_le_two_of_minDistinguishingCard_eq_card_sub_one hG hcard heq
    rcases hG.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hp | ⟨_, ⟨fc⟩⟩
    · exact Or.inl hp
    · refine Or.inr ⟨?_, ⟨fc⟩⟩
      by_contra hnotodd
      have heven : Even (Fintype.card V) := Nat.not_odd_iff_even.mp hnotodd
      have hcard4 : 4 ≤ Fintype.card V := by
        obtain ⟨m, hm⟩ := heven
        omega
      have hcyc := minDistinguishingCard_eq_of_iso fc
      rw [minDistinguishingCard_cycleGraph_of_even hcard4 heven] at hcyc
      omega
  · rintro (h | ⟨hodd, h⟩)
    · obtain ⟨fp⟩ := h
      rw [minDistinguishingCard_eq_of_iso fp, minDistinguishingCard_pathGraph hcard]
    · obtain ⟨fc⟩ := h
      rw [minDistinguishingCard_eq_of_iso fc, minDistinguishingCard_cycleGraph_of_odd hcard hodd]

end CardSubOne

/-! ### 5. Cartesian Products -/

section BoxProd

variable {V W : Type*}

private lemma mem_of_connected_of_closed {U : Type*} {K : SimpleGraph U} (hconn : K.Connected)
    {s : Set U} {u₀ : U} (hu₀ : u₀ ∈ s) (hclosed : ∀ x ∈ s, ∀ y, K.Adj x y → y ∈ s) (v : U) :
    v ∈ s := by
  obtain ⟨p⟩ := hconn.preconnected u₀ v
  induction p with
  | nil => exact hu₀
  | @cons a b _ hab _ ih => exact ih (hclosed a hu₀ b hab)

private lemma exists_adj_of_connected {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hK : K.Connected) (hU : 2 ≤ Fintype.card U) (u : U) : ∃ u' : U, K.Adj u u' := by
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hK u v
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ u' _ hadj _ => exact ⟨u', hadj⟩

private lemma exists_adj_ne_of_connected {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hK : K.Connected) (hU : 3 ≤ Fintype.card U) {b₁ b₂ : U}
    (honly : ∀ b' : U, K.Adj b₁ b' → b' = b₂) : ∃ b₃ : U, b₃ ≠ b₁ ∧ K.Adj b₂ b₃ := by
  classical
  by_contra hnot
  push Not at hnot
  have hclosed : ∀ x ∈ ({b₁, b₂} : Set U), ∀ y : U, K.Adj x y → y ∈ ({b₁, b₂} : Set U) := by
    intro x hx y hxy
    rcases hx with rfl | rfl
    · exact Or.inr (honly y hxy)
    · exact Or.inl (by_contra fun hy ↦ hnot y hy hxy)
  have hmem : ∀ z : U, z ∈ ({b₁, b₂} : Set U) :=
    mem_of_connected_of_closed hK (Or.inl rfl) hclosed
  have hsub : (Finset.univ : Finset U) ⊆ ({b₁, b₂} : Finset U) := fun z _ ↦ by
    simpa using hmem z
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  have hle2 : ({b₁, b₂} : Finset U).card ≤ 2 := Finset.card_le_two
  omega

/-- For connected graphs `G` of order `≥ 2` and `H` of order `≥ 3`, the Cartesian product
`G □ H` has `minDistinguishingCard (G □ H) ≥ 3`. -/
theorem three_le_minDistinguishingCard_boxProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hV : 2 ≤ Fintype.card V) (hW : 3 ≤ Fintype.card W) :
    3 ≤ minDistinguishingCard (G □ H) := by
  have : Nontrivial (V × W) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_prod]
    nlinarith)
  have h2 := two_le_minDistinguishingCard (G □ H)
  by_contra hlt
  have heq : minDistinguishingCard (G □ H) = 2 := by omega
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, htw⟩ :=
    (minDistinguishingCard_eq_two_iff_exists_isTwin (G □ H)).mp heq
  rw [isTwin_iff_forall_adj_of_ne] at htw
  obtain ⟨hne, hall⟩ := htw
  by_cases ha : a₁ = a₂
  · subst ha
    have hb : b₁ ≠ b₂ := fun h ↦ hne (Prod.ext rfl h)
    obtain ⟨a', ha'⟩ := exists_adj_of_connected hG hV a₁
    have h1 : (a', b₁) ≠ (a₁, b₁) := fun h ↦ ha'.ne (congrArg Prod.fst h).symm
    have h2' : (a', b₁) ≠ (a₁, b₂) := fun h ↦ hb (congrArg Prod.snd h)
    have hadj1 : (G □ H).Adj (a₁, b₁) (a', b₁) := boxProd_adj_left.mpr ha'
    have hnot2 : ¬ (G □ H).Adj (a₁, b₂) (a', b₁) := by
      rw [boxProd_adj]
      rintro (⟨_, hbb⟩ | ⟨_, haa⟩)
      · exact hb hbb.symm
      · exact ha'.ne haa
    exact hnot2 ((hall (a', b₁) h1 h2').mp hadj1)
  · by_cases hb : b₁ = b₂
    · subst hb
      obtain ⟨b', hb'⟩ := exists_adj_of_connected hH (by omega) b₁
      have h1 : (a₁, b') ≠ (a₁, b₁) := fun h ↦ hb'.ne (congrArg Prod.snd h).symm
      have h2' : (a₁, b') ≠ (a₂, b₁) := fun h ↦ ha (congrArg Prod.fst h)
      have hadj1 : (G □ H).Adj (a₁, b₁) (a₁, b') := boxProd_adj_right.mpr hb'
      have hnot2 : ¬ (G □ H).Adj (a₂, b₁) (a₁, b') := by
        rw [boxProd_adj]
        rintro (⟨_, hbb⟩ | ⟨_, haa⟩)
        · exact hb'.ne hbb
        · exact ha haa.symm
      exact hnot2 ((hall (a₁, b') h1 h2').mp hadj1)
    · by_cases hex : ∃ b' : W, b' ≠ b₂ ∧ H.Adj b₁ b'
      · obtain ⟨b', hb'2, hb'1⟩ := hex
        have h1 : (a₁, b') ≠ (a₁, b₁) := fun h ↦ hb'1.ne (congrArg Prod.snd h).symm
        have h2' : (a₁, b') ≠ (a₂, b₂) := fun h ↦ ha (congrArg Prod.fst h)
        have hadj1 : (G □ H).Adj (a₁, b₁) (a₁, b') := boxProd_adj_right.mpr hb'1
        have hnot2 : ¬ (G □ H).Adj (a₂, b₂) (a₁, b') := by
          rw [boxProd_adj]
          rintro (⟨_, hbb⟩ | ⟨_, haa⟩)
          · exact hb'2 hbb.symm
          · exact ha haa.symm
        exact hnot2 ((hall (a₁, b') h1 h2').mp hadj1)
      · have honly : ∀ b' : W, H.Adj b₁ b' → b' = b₂ := fun b' hb' ↦ by
          by_contra hb'2
          exact hex ⟨b', hb'2, hb'⟩
        obtain ⟨b₃, hb₃1, hb₃2⟩ := exists_adj_ne_of_connected hH hW honly
        have h1 : (a₂, b₃) ≠ (a₁, b₁) := fun h ↦ ha (congrArg Prod.fst h).symm
        have h2' : (a₂, b₃) ≠ (a₂, b₂) := fun h ↦ hb₃2.ne (congrArg Prod.snd h).symm
        have hadj2 : (G □ H).Adj (a₂, b₂) (a₂, b₃) := boxProd_adj_right.mpr hb₃2
        have hnot1 : ¬ (G □ H).Adj (a₁, b₁) (a₂, b₃) := by
          rw [boxProd_adj]
          rintro (⟨_, hbb⟩ | ⟨_, haa⟩)
          · exact hb₃1 hbb.symm
          · exact ha haa
        exact hnot1 ((hall (a₂, b₃) h1 h2').mpr hadj2)

end BoxProd

/-! ### 6. Clique-Number Upper Bound -/

section CliqueBound

variable {V : Type*}

/-- Every finite graph `G` that is not complete satisfies
`minDistinguishingCard G ≤ Fintype.card V - G.cliqueNum + 1`. -/
theorem minDistinguishingCard_le_card_sub_cliqueNum_add_one [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) :
    minDistinguishingCard G ≤ Fintype.card V - G.cliqueNum + 1 := by
  classical
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (by ext u v; simp [Subsingleton.elim u v])
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hle_card : G.cliqueNum ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using G.cliqueNum_le_natCard
  have hne_card : G.cliqueNum ≠ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact G.cliqueNum_eq_natCard.not.mpr hne
  have hlt_card : G.cliqueNum < Fintype.card V := lt_of_le_of_ne hle_card hne_card
  rcases Nat.lt_trichotomy G.cliqueNum 2 with hω1 | hω2 | hω3
  · exact (minDistinguishingCard_le_card G).trans (by omega)
  · have hcard3 : 3 ≤ Fintype.card V := by omega
    by_cases hconn : G.Connected
    · exact (minDistinguishingCard_bounds hconn hcard3).2.trans (by omega)
    · obtain ⟨u, v, huv, hKeq⟩ := Finset.card_eq_two.mp (hK.card_eq.trans hω2)
      have hadj : G.Adj u v := hK.isClique (by simp [hKeq]) (by simp [hKeq]) huv
      have hex_not_reach : ∃ w : V, ¬ G.Reachable u w := by
        by_contra hreach
        push Not at hreach
        exact hconn ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
      obtain ⟨w, hw⟩ := hex_not_reach
      have hw_v : ¬ G.Reachable v w := fun hvw ↦ hw (hadj.reachable.trans hvw)
      have hed_u : G.edist w u = ⊤ := by
        by_contra hne_top
        exact hw (edist_ne_top_iff_reachable.mp hne_top).symm
      have hed_v : G.edist w v = ⊤ := by
        by_contra hne_top
        exact hw_v (edist_ne_top_iff_reachable.mp hne_top).symm
      have hw_not : w ∉ distinguishingSet G u v := by
        simp [mem_distinguishingSet_iff, hed_u, hed_v]
      have hle := ncard_distinguishingSet_le_card_sub (S := {w}) (by simpa using hw_not)
      simp only [Finset.card_singleton] at hle
      exact (minDistinguishingCard_le_ncard huv).trans (by omega)
  · have hω3' : 3 ≤ G.cliqueNum := hω3
    have hdiff : (Finset.univ \ K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ K := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hK.card_eq] at this
      omega
    obtain ⟨v, hv⟩ := hdiff
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
    have hpair : ∃ y₁ ∈ K, ∃ y₂ ∈ K, y₁ ≠ y₂ ∧ G.edist v y₁ = G.edist v y₂ := by
      by_cases hex : ∃ y₀ ∈ K, ¬ G.Reachable v y₀
      · obtain ⟨y₀, hy₀, hny₀⟩ := hex
        have h1lt : 1 < K.card := by rw [hK.card_eq]; omega
        obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := Finset.one_lt_card.mp h1lt
        have hnot_reach : ∀ y ∈ K, ¬ G.Reachable v y := fun y hy hvy ↦ by
          by_cases hy0 : y₀ = y
          · subst hy0; exact hny₀ hvy
          · exact hny₀ (hvy.trans (hK.isClique hy₀ hy hy0).symm.reachable)
        have hed1 : G.edist v y₁ = ⊤ := by
          by_contra hne_top
          exact hnot_reach y₁ hy₁ (edist_ne_top_iff_reachable.mp hne_top)
        have hed2 : G.edist v y₂ = ⊤ := by
          by_contra hne_top
          exact hnot_reach y₂ hy₂ (edist_ne_top_iff_reachable.mp hne_top)
        exact ⟨y₁, hy₁, y₂, hy₂, h12, hed1.trans hed2.symm⟩
      · push Not at hex
        obtain ⟨y₀, hy₀, hmin⟩ := Finset.exists_min_image K (fun y ↦ G.dist v y) hKne
        have hmaps : ∀ y ∈ K, G.dist v y ∈ ({G.dist v y₀, G.dist v y₀ + 1} : Finset ℕ) := by
          intro y hy
          have hlo : G.dist v y₀ ≤ G.dist v y := hmin y hy
          have hed_K : G.edist y₀ y ≤ 1 := by
            by_cases hy0 : y₀ = y
            · subst hy0; simp
            · rw [edist_eq_one_iff_adj.mpr (hK.isClique hy₀ hy hy0)]
          have htri : G.edist v y ≤ G.edist v y₀ + 1 :=
            G.edist_triangle.trans (add_le_add le_rfl hed_K)
          rw [← (hex y hy).coe_dist_eq_edist, ← (hex y₀ hy₀).coe_dist_eq_edist] at htri
          have hhi : G.dist v y ≤ G.dist v y₀ + 1 := by exact_mod_cast htri
          rw [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hcard_lt : ({G.dist v y₀, G.dist v y₀ + 1} : Finset ℕ).card < K.card := by
          have hle2 : ({G.dist v y₀, G.dist v y₀ + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          rw [hK.card_eq]
          omega
        obtain ⟨y₁, hy₁, y₂, hy₂, h12, hdist_eq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
        refine ⟨y₁, hy₁, y₂, hy₂, h12, ?_⟩
        rw [← (hex y₁ hy₁).coe_dist_eq_edist, ← (hex y₂ hy₂).coe_dist_eq_edist, hdist_eq]
    obtain ⟨y₁, hy₁, y₂, hy₂, h12, hv_eq⟩ := hpair
    let S : Finset V := insert v ((K.erase y₁).erase y₂)
    have hv_not : v ∉ (K.erase y₁).erase y₂ := fun hmem ↦
      hv (Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem))
    have hScard : S.card = G.cliqueNum - 1 := by
      have hy₂' : y₂ ∈ K.erase y₁ := Finset.mem_erase.mpr ⟨h12.symm, hy₂⟩
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hy₂',
        Finset.card_erase_of_mem hy₁, hK.card_eq]
      omega
    have hS : ∀ z ∈ S, z ∉ distinguishingSet G y₁ y₂ := by
      intro z hz
      rw [mem_distinguishingSet_iff, not_not]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv_eq
      · have hz2 : z ≠ y₂ := (Finset.mem_erase.mp hz').1
        have hz1 : z ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz').2).1
        have hzK : z ∈ K :=
          Finset.erase_subset _ _ (Finset.erase_subset _ _ hz')
        rw [edist_eq_one_iff_adj.mpr (hK.isClique hzK hy₁ hz1),
          edist_eq_one_iff_adj.mpr (hK.isClique hzK hy₂ hz2)]
    have hle := ncard_distinguishingSet_le_card_sub hS
    rw [hScard] at hle
    exact (minDistinguishingCard_le_ncard h12).trans (by omega)

end CliqueBound

/-! ### 7. Concrete Sanity Checks -/

section SanityChecks

/-- The 4-cycle `C_4` has `minDistinguishingCard (cycleGraph 4) = 2`. -/
theorem minDistinguishingCard_cycleGraph_four :
    minDistinguishingCard (cycleGraph 4) = 2 :=
  minDistinguishingCard_cycleGraph_of_even (by decide) ⟨2, rfl⟩

/-- The 5-cycle `C_5` has `minDistinguishingCard (cycleGraph 5) = 4`. -/
theorem minDistinguishingCard_cycleGraph_five :
    minDistinguishingCard (cycleGraph 5) = 4 :=
  minDistinguishingCard_cycleGraph_of_odd (by decide) ⟨2, rfl⟩

/-- The 5-cycle `C_5` has `maxDistinguishingCard (cycleGraph 5) = 4`. -/
theorem maxDistinguishingCard_cycleGraph_five :
    maxDistinguishingCard (cycleGraph 5) = 4 :=
  maxDistinguishingCard_cycleGraph_of_odd (by decide) ⟨2, rfl⟩

/-- The 4-vertex path `P_4` has `minDistinguishingCard (pathGraph 4) = 3`. -/
theorem minDistinguishingCard_pathGraph_four :
    minDistinguishingCard (pathGraph 4) = 3 :=
  minDistinguishingCard_pathGraph (by decide)

/-- The 4-vertex path `P_4` has `maxDistinguishingCard (pathGraph 4) = 4`. -/
theorem maxDistinguishingCard_pathGraph_four :
    maxDistinguishingCard (pathGraph 4) = 4 :=
  maxDistinguishingCard_pathGraph (by decide)

/-- The Cartesian product `K_2 □ P_3` satisfies `3 ≤ minDistinguishingCard (K_2 □ P_3)`. -/
theorem three_le_minDistinguishingCard_k2_boxProd_p3 :
    3 ≤ minDistinguishingCard (completeGraph (Fin 2) □ pathGraph 3) := by
  have hK2 : (completeGraph (Fin 2)).Connected := by
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨0⟩⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact Adj.reachable hxy
  exact three_le_minDistinguishingCard_boxProd hK2 (connected_pathGraph (by decide))
    (by simp) (by simp)

end SanityChecks

end Papers.arxiv_1805_04966
