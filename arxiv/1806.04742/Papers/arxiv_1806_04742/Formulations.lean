module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Kshitij Jain, Anna Lubiw,
   Debajyoti Mondal, "Minimum Shared-Power Edge Cut", arXiv:1806.04742,
   https://arxiv.org/abs/1806.04742. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04742.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Alternative Formulations of MSPEC: Bipartite Matching Duality and ILP Gap

This module formalizes Section 2 (`main.tex:177–214`) of Sergio Cabello, Kshitij Jain,
Anna Lubiw, and Debajyoti Mondal, *Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`):

1. **Weighted König–Egerváry duality** (over both `ℕ` and `ℝ`) derived from the Hungarian algorithm
   in `CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian`.
2. **Bipartite cut / `w`-vertex cover / maximum cut-matching formulation** of MSPEC, with explicit
   terminal splitting to reflect the `p s = p t = 0` constraint, plus a counterexample showing why
   ordinary (unsplit) bipartite matchings underestimate the cut cost when `s` or `t` has multiple
   crossing edges.
3. **Integer Linear Program (Equation 1)** equivalence with MSPEC, and proof that the LP relaxation
   has integrality gap at least `2` on the 5-vertex graph of Figure 2(b).

## Main definitions

* `Papers.arxiv_1806_04742.IsBipartiteMatching`, `IsWeightedCover`: bipartite matchings and
  weighted vertex covers.
* `Papers.arxiv_1806_04742.IsCutMatching`, `IsCutCover`: terminal-split crossing matchings and
  power assignments covering an `s`–`t` partition.
* `Papers.arxiv_1806_04742.IsLPFeasible`, `IsILPFeasible`: LP relaxation and ILP (Equation 1).

## Main results

* `Papers.arxiv_1806_04742.exists_nat_egervary`, `exists_real_egervary`: weighted König–Egerváry
  duality for arbitrary finite bipartite graphs over `ℕ` and `ℝ`.
* `Papers.arxiv_1806_04742.exists_cut_matching_duality`,
  `Papers.arxiv_1806_04742.exists_nat_cut_matching_duality`,
  `Papers.arxiv_1806_04742.mspecOpt_eq_min_maxCutMatching`: exact minimax characterization of
  MSPEC via terminal-split cut matchings.
* `Papers.arxiv_1806_04742.unsplit_bipartite_matching_counterexample`: 4-vertex witness showing
  that unsplit bipartite matchings can have strictly smaller maximum weight than `mspecOpt`.
* `Papers.arxiv_1806_04742.ilp_equiv_mspec`: exact equivalence between ILP (1) and MSPEC.
* `Papers.arxiv_1806_04742.ilp_integrality_gap_ge_two`: integrality gap `≥ 2` on the 5-vertex
  graph of Figure 2(b).
-/

public section

namespace Papers.arxiv_1806_04742

section BipartiteEgervary

variable {L R : Type*}

/-- A matching in a bipartite graph `(L, R, adj)` is a finite set of edges with pairwise distinct
left endpoints and pairwise distinct right endpoints. -/
def IsBipartiteMatching (adj : L → R → Prop) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, adj e.1 e.2) ∧
    (∀ u v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
    (∀ u₁ u₂ v, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂)

/-- Characterization of `IsBipartiteMatching`. -/
theorem isBipartiteMatching_iff {adj : L → R → Prop} {M : Finset (L × R)} :
    IsBipartiteMatching adj M ↔
      (∀ e ∈ M, adj e.1 e.2) ∧
        (∀ u v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
        (∀ u₁ u₂ v, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂) :=
  Iff.rfl

/-- A non-negative `w`-vertex cover of a bipartite graph `(L, R, adj)`. -/
def IsWeightedCover (adj : L → R → Prop) (w : L → R → ℝ) (y : L → ℝ) (z : R → ℝ) : Prop :=
  (∀ u, 0 ≤ y u) ∧ (∀ v, 0 ≤ z v) ∧ ∀ u v, adj u v → w u v ≤ y u + z v

/-- Characterization of `IsWeightedCover`. -/
theorem isWeightedCover_iff {adj : L → R → Prop} {w : L → R → ℝ} {y : L → ℝ} {z : R → ℝ} :
    IsWeightedCover adj w y z ↔
      (∀ u, 0 ≤ y u) ∧ (∀ v, 0 ≤ z v) ∧ ∀ u v, adj u v → w u v ≤ y u + z v :=
  Iff.rfl

/-- Weak duality for real-weighted bipartite matchings and `w`-vertex covers. -/
theorem bipartite_weak_duality [Fintype L] [Fintype R]
    {adj : L → R → Prop} {w : L → R → ℝ} {M : Finset (L × R)} {y : L → ℝ} {z : R → ℝ}
    (hM : IsBipartiteMatching adj M) (hC : IsWeightedCover adj w y z) :
    ∑ e ∈ M, w e.1 e.2 ≤ ∑ u, y u + ∑ v, z v := by
  classical
  calc ∑ e ∈ M, w e.1 e.2
      ≤ ∑ e ∈ M, (y e.1 + z e.2) :=
        Finset.sum_le_sum fun e he => hC.2.2 e.1 e.2 (hM.1 e he)
    _ = ∑ e ∈ M, y e.1 + ∑ e ∈ M, z e.2 := Finset.sum_add_distrib
    _ = ∑ u ∈ M.image Prod.fst, y u + ∑ v ∈ M.image Prod.snd, z v := by
        congr 1
        · symm
          exact Finset.sum_image fun a ha b hb hab =>
            Prod.ext hab (hM.2.1 a.1 a.2 b.2 ha (hab ▸ hb))
        · symm
          exact Finset.sum_image fun a ha b hb hab =>
            Prod.ext (hM.2.2 a.1 b.1 a.2 ha (hab ▸ hb)) hab
    _ ≤ ∑ u, y u + ∑ v, z v :=
        add_le_add (Finset.sum_le_univ_sum_of_nonneg hC.1)
          (Finset.sum_le_univ_sum_of_nonneg hC.2.1)

/-- Integral weak duality for `ℕ`-weighted bipartite matchings and covers. -/
theorem bipartite_weak_duality_nat [Fintype L] [Fintype R]
    {adj : L → R → Prop} {w : L → R → ℕ} {M : Finset (L × R)} {y : L → ℕ} {z : R → ℕ}
    (hM : IsBipartiteMatching adj M) (hC : ∀ u v, adj u v → w u v ≤ y u + z v) :
    ∑ e ∈ M, w e.1 e.2 ≤ ∑ u, y u + ∑ v, z v := by
  classical
  calc ∑ e ∈ M, w e.1 e.2
      ≤ ∑ e ∈ M, (y e.1 + z e.2) := Finset.sum_le_sum fun e he => hC e.1 e.2 (hM.1 e he)
    _ = ∑ e ∈ M, y e.1 + ∑ e ∈ M, z e.2 := Finset.sum_add_distrib
    _ = ∑ u ∈ M.image Prod.fst, y u + ∑ v ∈ M.image Prod.snd, z v := by
        congr 1
        · symm
          exact Finset.sum_image fun a ha b hb hab =>
            Prod.ext hab (hM.2.1 a.1 a.2 b.2 ha (hab ▸ hb))
        · symm
          exact Finset.sum_image fun a ha b hb hab =>
            Prod.ext (hM.2.2 a.1 b.1 a.2 ha (hab ▸ hb)) hab
    _ ≤ ∑ u, y u + ∑ v, z v :=
        add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- **Integral Weighted König–Egerváry Theorem**: for any finite bipartite graph with
non-negative integer edge weights `w : L → R → ℕ`, there exist a matching `M` and an integral
`w`-vertex cover `(y, z)` of equal total weight. -/
theorem exists_nat_egervary [Fintype L] [Fintype R]
    (adj : L → R → Prop) (w : L → R → ℕ) :
    ∃ (M : Finset (L × R)) (y : L → ℕ) (z : R → ℕ),
      IsBipartiteMatching adj M ∧
      (∀ u v, adj u v → w u v ≤ y u + z v) ∧
      ∑ e ∈ M, w e.1 e.2 = ∑ u, y u + ∑ v, z v := by
  classical
  let nL := Fintype.card L
  let nR := Fintype.card R
  let N := nL + nR + 1
  let eL : L ≃ Fin nL := Fintype.equivFin L
  let eR : R ≃ Fin nR := Fintype.equivFin R
  let c : Fin N × Fin N → ℤ := fun p =>
    if h1 : p.1.1 < nL then
      if h2 : p.2.1 < nR then
        if adj (eL.symm ⟨p.1.1, h1⟩) (eR.symm ⟨p.2.1, h2⟩) then
          -(w (eL.symm ⟨p.1.1, h1⟩) (eR.symm ⟨p.2.1, h2⟩) : ℤ)
        else 0
      else 0
    else 0
  obtain ⟨P, y', z', hPmin, hfeas, heq⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_isMinCostPerfectMatching_potential_eq c
  obtain ⟨σ, hPσ⟩ := Cslib.Algorithms.Lean.MaxFlow.exists_eq_permMatching hPmin.1
  -- Pigeonhole: among the `nR + 1` dummy left indices, some `i₀` maps to a dummy right index.
  have hex_dummy : ∃ i₀ : Fin N, nL ≤ i₀.1 ∧ nR ≤ (σ i₀).1 := by
    by_contra hall
    push Not at hall
    let dummyL : Finset (Fin N) := Finset.univ.filter fun i => nL ≤ i.1
    let realR : Finset (Fin N) := Finset.univ.filter fun j => j.1 < nR
    have hsub : dummyL.image σ ⊆ realR := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i (Finset.mem_filter.mp hi).2⟩
    have hcard_le : dummyL.card ≤ realR.card := by
      rw [← Finset.card_image_of_injective dummyL σ.injective]
      exact Finset.card_le_card hsub
    have hcard_L : dummyL.card = nR + 1 := by
      have hcomp : (Finset.univ.filter fun i : Fin N => i.1 < nL).card = nL := by
        have hbij : Finset.univ.filter (fun i : Fin N => i.1 < nL) =
            (Finset.univ : Finset (Fin nL)).map
              ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (p := fun i : Fin N => i.1 < nL)
      have hfilt : (Finset.univ.filter fun i : Fin N => ¬ i.1 < nL) = dummyL := by
        ext i; simp [dummyL]
      rw [hcomp, hfilt, Finset.card_fin] at htot
      omega
    have hcard_R : realR.card = nR := by
      have hbij : realR = (Finset.univ : Finset (Fin nR)).map
          ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [realR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    omega
  obtain ⟨i₀, hi₀L, hi₀R⟩ := hex_dummy
  have htight : y' i₀ + z' (σ i₀) = c (i₀, σ i₀) := by
    have hcs := (hPmin.1.potential_eq_cost_iff hfeas).mp heq.symm
    exact hcs (i₀, σ i₀) (hPσ ▸ Cslib.Algorithms.Lean.MaxFlow.mem_permMatching.mpr rfl)
  have hc_dummy_L (j : Fin N) : c (i₀, j) = 0 := by
    simp [c, not_lt.mpr hi₀L]
  have hc_dummy_R (i : Fin N) : c (i, σ i₀) = 0 := by
    dsimp only [c]
    by_cases h1 : i.1 < nL
    · simp only [h1, ↓reduceDIte, not_lt.mpr hi₀R]
    · simp only [h1, ↓reduceDIte]
  have hzero_pair : y' i₀ + z' (σ i₀) = 0 := htight.trans (hc_dummy_L (σ i₀))
  let p' : Fin N → ℤ := fun i => -y' i + y' i₀
  let q' : Fin N → ℤ := fun j => -z' j - y' i₀
  have hp'_nonneg (i : Fin N) : 0 ≤ p' i := by
    have h := hfeas i (σ i₀) rfl
    rw [hc_dummy_R i] at h
    dsimp only [p']
    linarith
  have hq'_nonneg (j : Fin N) : 0 ≤ q' j := by
    have h := hfeas i₀ j rfl
    rw [hc_dummy_L j] at h
    dsimp only [q']
    linarith
  have hpq_cover (i j : Fin N) : -c (i, j) ≤ p' i + q' j := by
    have h := hfeas i j rfl
    dsimp only [p', q']
    linarith
  let embL : L → Fin N := fun u => ⟨(eL u).1, by have := (eL u).2; omega⟩
  let embR : R → Fin N := fun v => ⟨(eR v).1, by have := (eR v).2; omega⟩
  have hembL_inj : Function.Injective embL := fun a b h =>
    eL.injective (Fin.ext (Fin.mk.inj h))
  have hembR_inj : Function.Injective embR := fun a b h =>
    eR.injective (Fin.ext (Fin.mk.inj h))
  let y : L → ℕ := fun u => (p' (embL u)).toNat
  let z : R → ℕ := fun v => (q' (embR v)).toNat
  let M : Finset (L × R) := Finset.univ.filter fun e => σ (embL e.1) = embR e.2 ∧ adj e.1 e.2
  have hM : IsBipartiteMatching adj M := by
    refine ⟨fun e he => (Finset.mem_filter.mp he).2.2, ?_, ?_⟩
    · intro u v₁ v₂ h1 h2
      exact hembR_inj ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    · intro u₁ u₂ v h1 h2
      exact hembL_inj (σ.injective
        ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
  have hc_uv_eq (u : L) (v : R) (huv : adj u v) : c (embL u, embR v) = -(w u v : ℤ) := by
    have h1 : (embL u).1 < nL := (eL u).2
    have h2 : (embR v).1 < nR := (eR v).2
    have hu : eL.symm ⟨(embL u).1, h1⟩ = u := by simp [embL]
    have hv : eR.symm ⟨(embR v).1, h2⟩ = v := by simp [embR]
    simp only [c, h1, h2, ↓reduceDIte, hu, hv, huv, ↓reduceIte]
  have hC : ∀ u v, adj u v → w u v ≤ y u + z v := by
    intro u v huv
    have hcov := hpq_cover (embL u) (embR v)
    rw [hc_uv_eq u v huv, neg_neg] at hcov
    have hy_eq : (y u : ℤ) = p' (embL u) := Int.toNat_of_nonneg (hp'_nonneg _)
    have hz_eq : (z v : ℤ) = q' (embR v) := Int.toNat_of_nonneg (hq'_nonneg _)
    omega
  refine ⟨M, y, z, hM, hC, ?_⟩
  apply le_antisymm (bipartite_weak_duality_nat hM hC)
  suffices hZ : (∑ u : L, (y u : ℤ)) + (∑ v : R, (z v : ℤ)) ≤ ∑ e ∈ M, (w e.1 e.2 : ℤ) by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add] at hZ
    exact Nat.cast_le.mp hZ
  have hsum_pq : ∑ i : Fin N, p' i + ∑ j : Fin N, q' j = -∑ i : Fin N, c (i, σ i) := by
    have hsum_y : ∑ i : Fin N, p' i = -(∑ i : Fin N, y' i) + (N : ℤ) * y' i₀ := by
      simp [p', Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsum_z : ∑ j : Fin N, q' j = -(∑ j : Fin N, z' j) - (N : ℤ) * y' i₀ := by
      simp [q', Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hcost : Cslib.Algorithms.Lean.MaxFlow.matchingCost c P = ∑ i : Fin N, c (i, σ i) := by
      rw [hPσ, Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching]
    linarith
  have hL_le : ∑ u : L, (y u : ℤ) ≤ ∑ i : Fin N, p' i := by
    calc ∑ u : L, (y u : ℤ) = ∑ u : L, p' (embL u) :=
          Finset.sum_congr rfl fun u _ => Int.toNat_of_nonneg (hp'_nonneg _)
      _ = ∑ i ∈ Finset.univ.image embL, p' i :=
          (Finset.sum_image fun a _ b _ h => hembL_inj h).symm
      _ ≤ ∑ i : Fin N, p' i := Finset.sum_le_univ_sum_of_nonneg hp'_nonneg
  have hR_le : ∑ v : R, (z v : ℤ) ≤ ∑ j : Fin N, q' j := by
    calc ∑ v : R, (z v : ℤ) = ∑ v : R, q' (embR v) :=
          Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (hq'_nonneg _)
      _ = ∑ j ∈ Finset.univ.image embR, q' j :=
          (Finset.sum_image fun a _ b _ h => hembR_inj h).symm
      _ ≤ ∑ j : Fin N, q' j := Finset.sum_le_univ_sum_of_nonneg hq'_nonneg
  have hmatch_eq : -∑ i : Fin N, c (i, σ i) = ∑ e ∈ M, (w e.1 e.2 : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    have hsub_eq : ∑ i : Fin N, -c (i, σ i) =
        ∑ i ∈ M.image (fun e => embL e.1), -c (i, σ i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      dsimp only [c]
      split_ifs with h1 h2 hadj
      · exfalso
        let u : L := eL.symm ⟨i.1, h1⟩
        let v : R := eR.symm ⟨(σ i).1, h2⟩
        have hu_emb : embL u = i := Fin.ext (by simp [embL, u])
        have hv_emb : embR v = σ i := Fin.ext (by simp [embR, v])
        have hmem : (u, v) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hu_emb, hv_emb]; exact ⟨rfl, hadj⟩⟩
        exact hi (Finset.mem_image.mpr ⟨(u, v), hmem, hu_emb⟩)
      · simp
      · simp
      · simp
    rw [hsub_eq, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hσe, hadje⟩ := (Finset.mem_filter.mp he).2
      rw [hσe, hc_uv_eq e.1 e.2 hadje, neg_neg]
    · intro a ha b hb hab
      have hfst : a.1 = b.1 := hembL_inj hab
      exact Prod.ext hfst (hM.2.1 a.1 a.2 b.2 ha (hfst ▸ hb))
  linarith

/-- **Real-Weighted König–Egerváry Theorem**: for any finite bipartite graph with non-negative
real edge weights `w : L → R → ℝ`, there exist a matching `M` and a non-negative `w`-vertex cover
`(y, z)` of equal total weight. -/
theorem exists_real_egervary [Fintype L] [Fintype R]
    (adj : L → R → Prop) (w : L → R → ℝ) (hw : ∀ u v, adj u v → 0 ≤ w u v) :
    ∃ (M : Finset (L × R)) (y : L → ℝ) (z : R → ℝ),
      IsBipartiteMatching adj M ∧
      IsWeightedCover adj w y z ∧
      ∑ e ∈ M, w e.1 e.2 = ∑ u, y u + ∑ v, z v := by
  classical
  -- Step 1: Attain maximum matching weight over the finite set of matchings.
  let matchings : Finset (Finset (L × R)) := Finset.univ.filter (IsBipartiteMatching adj)
  have hmatch_ne : matchings.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsBipartiteMatching]⟩⟩
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ :=
    matchings.exists_max_image (fun M => ∑ e ∈ M, w e.1 e.2) hmatch_ne
  have hM₀ : IsBipartiteMatching adj M₀ := (Finset.mem_filter.mp hM₀_mem).2
  set maxM : ℝ := ∑ e ∈ M₀, w e.1 e.2
  -- Step 2: Attain minimum cover weight by compactness on `[0, W]^L × [0, W]^R`.
  set W : ℝ := ∑ p : L × R, max (w p.1 p.2) 0
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hw_le_W (u : L) (v : R) : w u v ≤ W :=
    (le_max_left (w u v) 0).trans
      (Finset.single_le_sum (f := fun p : L × R => max (w p.1 p.2) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ (u, v)))
  let Box : Set ((L → ℝ) × (R → ℝ)) :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) W) ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) W)
  have hBox : IsCompact Box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let CovSet : Set ((L → ℝ) × (R → ℝ)) :=
    {yz | ∀ u v, adj u v → w u v ≤ yz.1 u + yz.2 v}
  have hCov_closed : IsClosed CovSet := by
    have heq : CovSet = ⋂ u : L, ⋂ v : R, ⋂ _ : adj u v,
        {yz : (L → ℝ) × (R → ℝ) | w u v ≤ yz.1 u + yz.2 v} := by
      ext yz; simp [CovSet]
    rw [heq]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const
      (((continuous_apply u).comp continuous_fst).add ((continuous_apply v).comp continuous_snd))
  have hK_compact : IsCompact (Box ∩ CovSet) := hBox.inter_right hCov_closed
  have hK_ne : (Box ∩ CovSet).Nonempty := by
    refine ⟨(fun _ => W, fun _ => W), ⟨⟨fun _ _ => ⟨hW_nonneg, le_rfl⟩,
      fun _ _ => ⟨hW_nonneg, le_rfl⟩⟩, fun u v _ => by linarith [hw_le_W u v, hW_nonneg]⟩⟩
  have hobj_cont : Continuous (fun yz : (L → ℝ) × (R → ℝ) => ∑ u, yz.1 u + ∑ v, yz.2 v) := by
    fun_prop
  obtain ⟨⟨y₀, z₀⟩, hyz₀, hmin⟩ := hK_compact.exists_isMinOn hK_ne hobj_cont.continuousOn
  have hC₀ : IsWeightedCover adj w y₀ z₀ :=
    ⟨fun u => (hyz₀.1.1 u trivial).1, fun v => (hyz₀.1.2 v trivial).1, hyz₀.2⟩
  set minC : ℝ := ∑ u, y₀ u + ∑ v, z₀ v
  have hmin_all : ∀ y z, IsWeightedCover adj w y z → minC ≤ ∑ u, y u + ∑ v, z v := by
    intro y z hC
    let y' : L → ℝ := fun u => min (y u) W
    let z' : R → ℝ := fun v => min (z v) W
    have hyz' : (y', z') ∈ Box ∩ CovSet := by
      refine ⟨⟨fun u _ => ⟨le_min (hC.1 u) hW_nonneg, min_le_right _ _⟩,
        fun v _ => ⟨le_min (hC.2.1 v) hW_nonneg, min_le_right _ _⟩⟩, fun u v huv => ?_⟩
      have h1 := hC.2.2 u v huv
      have h2 := hw_le_W u v
      dsimp only [y', z']
      rcases le_total (y u) W with hu | hu <;> rcases le_total (z v) W with hv | hv
      · rw [min_eq_left hu, min_eq_left hv]; exact h1
      · rw [min_eq_right hv]; linarith [le_min (hC.1 u) hW_nonneg]
      · rw [min_eq_right hu]; linarith [le_min (hC.2.1 v) hW_nonneg]
      · rw [min_eq_right hu, min_eq_right hv]; linarith
    have h1 : minC ≤ ∑ u, y' u + ∑ v, z' v := hmin hyz'
    have h2 : ∑ u, y' u + ∑ v, z' v ≤ ∑ u, y u + ∑ v, z v :=
      add_le_add (Finset.sum_le_sum fun u _ => min_le_left _ _)
        (Finset.sum_le_sum fun v _ => min_le_left _ _)
    exact h1.trans h2
  -- Step 3: Scale by `k` and apply integral Egerváry to prove `minC ≤ maxM`.
  refine ⟨M₀, y₀, z₀, hM₀, hC₀, ?_⟩
  apply le_antisymm (bipartite_weak_duality hM₀ hC₀)
  by_contra hlt
  push Not at hlt
  set δ : ℝ := minC - maxM
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (((Fintype.card L + Fintype.card R : ℕ) : ℝ) / δ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((Fintype.card L + Fintype.card R : ℕ) : ℝ) / δ := by positivity
    linarith
  let wk : L → R → ℕ := fun u v => Nat.floor ((k : ℝ) * w u v)
  obtain ⟨Mk, yk, zk, hMk, hCk, heqk⟩ := exists_nat_egervary adj wk
  let y' : L → ℝ := fun u => ((yk u : ℝ) + (1 / 2 : ℝ)) / (k : ℝ)
  let z' : R → ℝ := fun v => ((zk v : ℝ) + (1 / 2 : ℝ)) / (k : ℝ)
  have hC' : IsWeightedCover adj w y' z' := by
    refine ⟨fun u => by positivity, fun v => by positivity, fun u v huv => ?_⟩
    have hfl : (k : ℝ) * w u v < (wk u v : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcov : (wk u v : ℝ) ≤ (yk u : ℝ) + (zk v : ℝ) := by exact_mod_cast hCk u v huv
    dsimp only [y', z']
    rw [← add_div, le_div_iff₀ hk_pos]
    linarith
  have hmin_le : minC ≤ ∑ u, y' u + ∑ v, z' v := hmin_all y' z' hC'
  have hsum_y' : ∑ u, y' u = ((∑ u, (yk u : ℝ)) + (Fintype.card L : ℝ) / 2) / (k : ℝ) := by
    simp only [y', ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hsum_z' : ∑ v, z' v = ((∑ v, (zk v : ℝ)) + (Fintype.card R : ℝ) / 2) / (k : ℝ) := by
    simp only [z', ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have heqkR : (∑ e ∈ Mk, (wk e.1 e.2 : ℝ)) = (∑ u, (yk u : ℝ)) + (∑ v, (zk v : ℝ)) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) heqk
  have hfloor_le : ∑ e ∈ Mk, (wk e.1 e.2 : ℝ) ≤ (k : ℝ) * ∑ e ∈ Mk, w e.1 e.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    exact Nat.floor_le (mul_nonneg hk_pos.le (hw e.1 e.2 (hMk.1 e he)))
  have hMk_le : ∑ e ∈ Mk, w e.1 e.2 ≤ maxM :=
    hM₀_max Mk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMk⟩)
  have hbound : ∑ u, y' u + ∑ v, z' v ≤
      maxM + ((Fintype.card L + Fintype.card R : ℕ) : ℝ) / (2 * (k : ℝ)) := by
    rw [hsum_y', hsum_z', ← add_div]
    have hnum : (∑ u, (yk u : ℝ)) + (Fintype.card L : ℝ) / 2 +
        ((∑ v, (zk v : ℝ)) + (Fintype.card R : ℝ) / 2) ≤
        (k : ℝ) * maxM + ((Fintype.card L + Fintype.card R : ℕ) : ℝ) / 2 := by
      have hmul : (k : ℝ) * ∑ e ∈ Mk, w e.1 e.2 ≤ (k : ℝ) * maxM :=
        mul_le_mul_of_nonneg_left hMk_le hk_pos.le
      push_cast
      linarith
    calc ((∑ u, (yk u : ℝ)) + (Fintype.card L : ℝ) / 2 +
            ((∑ v, (zk v : ℝ)) + (Fintype.card R : ℝ) / 2)) / (k : ℝ)
        ≤ ((k : ℝ) * maxM + ((Fintype.card L + Fintype.card R : ℕ) : ℝ) / 2) / (k : ℝ) :=
          div_le_div_of_nonneg_right hnum hk_pos.le
      _ = maxM + ((Fintype.card L + Fintype.card R : ℕ) : ℝ) / (2 * (k : ℝ)) := by
          field_simp [hk_pos.ne']
  have hlt_eps : ((Fintype.card L + Fintype.card R : ℕ) : ℝ) / (2 * (k : ℝ)) < δ := by
    have hk_mul : ((Fintype.card L + Fintype.card R : ℕ) : ℝ) < (k : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ] at hk
    rw [div_lt_iff₀ (by positivity)]
    have hnn : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
    linarith
  linarith

end BipartiteEgervary

section CutMatchingDuality

variable {α : Type*}

/-- A valid power assignment covering all crossing edges of an `s`–`t` partition `(S, Sᶜ)`. -/
def IsCutCover (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (S : Finset α) (p : α → ℝ) : Prop :=
  IsPowerAssignment s t p ∧ ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → w s(u, v) ≤ p u + p v

/-- Characterization of `IsCutCover`. -/
theorem isCutCover_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {S : Finset α}
    {p : α → ℝ} :
    IsCutCover G w s t S p ↔
      IsPowerAssignment s t p ∧ ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → w s(u, v) ≤ p u + p v :=
  Iff.rfl

/-- A terminal-split crossing matching across `(S, Sᶜ)`: crossing edges where each internal
vertex `v ∈ α \ {s, t}` has incident degree at most `1`, while `s` and `t` have unbounded degree
(reflecting the `p s = p t = 0` constraint). -/
def IsCutMatching (G : SimpleGraph α) (s t : α) (S : Finset α) (M : Finset (α × α)) : Prop :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2) ∧
    (∀ u ∈ S, u ≠ s → ∀ v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
    (∀ v ∉ S, v ≠ t → ∀ u₁ u₂, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂)

/-- Characterization of `IsCutMatching`. -/
theorem isCutMatching_iff {G : SimpleGraph α} {s t : α} {S : Finset α} {M : Finset (α × α)} :
    IsCutMatching G s t S M ↔
      (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2) ∧
        (∀ u ∈ S, u ≠ s → ∀ v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
        (∀ v ∉ S, v ≠ t → ∀ u₁ u₂, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂) :=
  Iff.rfl

/-- Weak duality between terminal-split cut matchings and valid power covers of `(S, Sᶜ)`. -/
theorem cut_matching_weak_duality [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {S : Finset α} {M : Finset (α × α)} {p : α → ℝ} (hM : IsCutMatching G s t S M)
    (hp : IsCutCover G w s t S p) :
    ∑ e ∈ M, w s(e.1, e.2) ≤ totalPower p := by
  classical
  have h1 : ∑ e ∈ M, w s(e.1, e.2) ≤ ∑ e ∈ M, p e.1 + ∑ e ∈ M, p e.2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨hu, hv, hadj⟩ := hM.1 e he
    exact hp.2 e.1 hu e.2 hv hadj
  have hleft : ∑ e ∈ M, p e.1 ≤ ∑ u ∈ S, p u := by
    let M1 := M.filter fun e => e.1 ≠ s
    have heq1 : ∑ e ∈ M, p e.1 = ∑ e ∈ M1, p e.1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ M) fun e he hnot => ?_
      have hes : e.1 = s := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨he, hne⟩)
      rw [hes, hp.1.at_s]
    rw [heq1]
    have himg : ∑ e ∈ M1, p e.1 = ∑ u ∈ M1.image Prod.fst, p u := by
      symm
      refine Finset.sum_image fun a ha b hb hab => ?_
      have haM := (Finset.mem_filter.mp ha).1
      have haS := (hM.1 a haM).1
      have hane := (Finset.mem_filter.mp ha).2
      have hbM := (Finset.mem_filter.mp hb).1
      exact Prod.ext hab (hM.2.1 a.1 haS hane a.2 b.2 haM (hab ▸ hbM))
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hp.1.nonneg u)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    exact (hM.1 e (Finset.mem_filter.mp he).1).1
  have hright : ∑ e ∈ M, p e.2 ≤ ∑ v ∈ Finset.univ \ S, p v := by
    let M2 := M.filter fun e => e.2 ≠ t
    have heq2 : ∑ e ∈ M, p e.2 = ∑ e ∈ M2, p e.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ M) fun e he hnot => ?_
      have het : e.2 = t := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨he, hne⟩)
      rw [het, hp.1.at_t]
    rw [heq2]
    have himg : ∑ e ∈ M2, p e.2 = ∑ v ∈ M2.image Prod.snd, p v := by
      symm
      refine Finset.sum_image fun a ha b hb hab => ?_
      have haM := (Finset.mem_filter.mp ha).1
      have haS := (hM.1 a haM).2.1
      have hane := (Finset.mem_filter.mp ha).2
      have hbM := (Finset.mem_filter.mp hb).1
      exact Prod.ext (hM.2.2 a.2 haS hane a.1 b.1 haM (hab ▸ hbM)) hab
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun v _ _ => hp.1.nonneg v)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hM.1 e (Finset.mem_filter.mp he).1).2.1⟩
  have hpart : ∑ u ∈ S, p u + ∑ v ∈ Finset.univ \ S, p v = totalPower p := by
    rw [totalPower_eq_sum, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  linarith

/-- Terminal-split bipartite adjacency for an `s`–`t` partition `S`. -/
private def splitAdj (G : SimpleGraph α) (s t : α) (S : Finset α)
    (l : {u : α // u ∈ S ∧ u ≠ s} ⊕ {v : α // v ∉ S ∧ v ≠ t})
    (r : {v : α // v ∉ S ∧ v ≠ t} ⊕ {u : α // u ∈ S ∧ u ≠ s}) : Prop :=
  match l, r with
  | .inl u, .inl v => G.Adj u.1 v.1
  | .inr v, .inl v' => v = v' ∧ G.Adj s v.1
  | .inl u, .inr u' => u = u' ∧ G.Adj u.1 t
  | .inr _, .inr _ => False

/-- Convert a matching in the terminal-split bipartite graph into a crossing cut matching. -/
private def splitPairToEdge (s t : α) (S : Finset α)
    (p : ({u : α // u ∈ S ∧ u ≠ s} ⊕ {v : α // v ∉ S ∧ v ≠ t}) ×
      ({v : α // v ∉ S ∧ v ≠ t} ⊕ {u : α // u ∈ S ∧ u ≠ s})) : α × α :=
  match p.1, p.2 with
  | .inl u, .inl v => (u.1, v.1)
  | .inr v, .inl _ => (s, v.1)
  | .inl u, .inr _ => (u.1, t)
  | .inr _, .inr _ => (s, t)

private theorem splitPairToEdge_injOn {G : SimpleGraph α} {s t : α} {S : Finset α}
    {M : Finset (({u : α // u ∈ S ∧ u ≠ s} ⊕ {v : α // v ∉ S ∧ v ≠ t}) ×
      ({v : α // v ∉ S ∧ v ≠ t} ⊕ {u : α // u ∈ S ∧ u ≠ s}))}
    (hM : ∀ e ∈ M, splitAdj G s t S e.1 e.2) :
    Set.InjOn (splitPairToEdge s t S) (M : Set _) := by
  intro a ha b hb hab
  rcases a with ⟨l1, r1⟩
  rcases b with ⟨l2, r2⟩
  have h1 := hM (l1, r1) ha
  have h2 := hM (l2, r2) hb
  cases l1 with
  | inl u1 =>
    cases r1 with
    | inl v1 =>
      cases l2 with
      | inl u2 =>
        cases r2 with
        | inl v2 =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact Prod.ext (congrArg Sum.inl (Subtype.ext hab.1))
            (congrArg Sum.inl (Subtype.ext hab.2))
        | inr u2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact (v1.2.2 hab.2).elim
      | inr v2 =>
        cases r2 with
        | inl v2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact (u1.2.2 hab.1).elim
        | inr u2' => exact h2.elim
    | inr u1' =>
      cases l2 with
      | inl u2 =>
        cases r2 with
        | inl v2 =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact (v2.2.2 hab.2.symm).elim
        | inr u2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          have hu : u1 = u2 := Subtype.ext hab.1
          exact Prod.ext (congrArg Sum.inl hu)
            (congrArg Sum.inr (h1.1.symm.trans (hu.trans h2.1)))
      | inr v2 =>
        cases r2 with
        | inl v2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact (u1.2.2 hab.1).elim
        | inr u2' => exact h2.elim
  | inr v1 =>
    cases r1 with
    | inl v1' =>
      cases l2 with
      | inl u2 =>
        cases r2 with
        | inl v2 =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact (u2.2.2 hab.1.symm).elim
        | inr u2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          exact (u2.2.2 hab.1.symm).elim
      | inr v2 =>
        cases r2 with
        | inl v2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at hab
          have hv : v1 = v2 := Subtype.ext hab.2
          exact Prod.ext (congrArg Sum.inr hv)
            (congrArg Sum.inl (h1.1.symm.trans (hv.trans h2.1)))
        | inr u2' => exact h2.elim
    | inr u1' => exact h1.elim

private theorem isCutMatching_image_splitPairToEdge [DecidableEq α] {G : SimpleGraph α}
    {s t : α} {S : Finset α} (hs : s ∈ S) (ht : t ∉ S)
    {M : Finset (({u : α // u ∈ S ∧ u ≠ s} ⊕ {v : α // v ∉ S ∧ v ≠ t}) ×
      ({v : α // v ∉ S ∧ v ≠ t} ⊕ {u : α // u ∈ S ∧ u ≠ s}))}
    (hM : IsBipartiteMatching (splitAdj G s t S) M) :
    IsCutMatching G s t S (M.image (splitPairToEdge s t S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨l, r⟩, hlr, rfl⟩ := Finset.mem_image.mp he
    have hadj := hM.1 (l, r) hlr
    cases l with
    | inl u =>
      cases r with
      | inl v => exact ⟨u.2.1, v.2.1, hadj⟩
      | inr u' => exact ⟨u.2.1, ht, hadj.2⟩
    | inr v =>
      cases r with
      | inl v' => exact ⟨hs, v.2.1, hadj.2⟩
      | inr u' => exact hadj.elim
  · intro u _ hus v₁ v₂ h1 h2
    obtain ⟨⟨l1, r1⟩, h1M, he1⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨l2, r2⟩, h2M, he2⟩ := Finset.mem_image.mp h2
    have ha1 := hM.1 (l1, r1) h1M
    have ha2 := hM.1 (l2, r2) h2M
    have hl1 : ∃ u1, l1 = .inl u1 ∧ u1.1 = u := by
      cases l1 with
      | inl u1 =>
        cases r1 with
        | inl _ => simp only [splitPairToEdge, Prod.mk.injEq] at he1; exact ⟨u1, rfl, he1.1⟩
        | inr _ => simp only [splitPairToEdge, Prod.mk.injEq] at he1; exact ⟨u1, rfl, he1.1⟩
      | inr _ =>
        cases r1 with
        | inl _ => simp only [splitPairToEdge, Prod.mk.injEq] at he1; exact (hus he1.1.symm).elim
        | inr _ => exact ha1.elim
    have hl2 : ∃ u2, l2 = .inl u2 ∧ u2.1 = u := by
      cases l2 with
      | inl u2 =>
        cases r2 with
        | inl _ => simp only [splitPairToEdge, Prod.mk.injEq] at he2; exact ⟨u2, rfl, he2.1⟩
        | inr _ => simp only [splitPairToEdge, Prod.mk.injEq] at he2; exact ⟨u2, rfl, he2.1⟩
      | inr _ =>
        cases r2 with
        | inl _ => simp only [splitPairToEdge, Prod.mk.injEq] at he2; exact (hus he2.1.symm).elim
        | inr _ => exact ha2.elim
    obtain ⟨u1, rfl, hu1⟩ := hl1
    obtain ⟨u2, rfl, hu2⟩ := hl2
    have hu_eq : u1 = u2 := Subtype.ext (hu1.trans hu2.symm)
    subst hu_eq
    have hr_eq : r1 = r2 := hM.2.1 (.inl u1) r1 r2 h1M h2M
    subst hr_eq
    have := he1.symm.trans he2
    exact (Prod.mk.inj this).2
  · intro v _ hvt u₁ u₂ h1 h2
    obtain ⟨⟨l1, r1⟩, h1M, he1⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨l2, r2⟩, h2M, he2⟩ := Finset.mem_image.mp h2
    have ha1 := hM.1 (l1, r1) h1M
    have ha2 := hM.1 (l2, r2) h2M
    have hr1 : ∃ v1, r1 = .inl v1 ∧ v1.1 = v := by
      cases l1 with
      | inl _ =>
        cases r1 with
        | inl v1 => simp only [splitPairToEdge, Prod.mk.injEq] at he1; exact ⟨v1, rfl, he1.2⟩
        | inr _ => simp only [splitPairToEdge, Prod.mk.injEq] at he1; exact (hvt he1.2.symm).elim
      | inr v1 =>
        cases r1 with
        | inl v1' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at he1
          exact ⟨v1', rfl, ha1.1 ▸ he1.2⟩
        | inr _ => exact ha1.elim
    have hr2 : ∃ v2, r2 = .inl v2 ∧ v2.1 = v := by
      cases l2 with
      | inl _ =>
        cases r2 with
        | inl v2 => simp only [splitPairToEdge, Prod.mk.injEq] at he2; exact ⟨v2, rfl, he2.2⟩
        | inr _ => simp only [splitPairToEdge, Prod.mk.injEq] at he2; exact (hvt he2.2.symm).elim
      | inr v2 =>
        cases r2 with
        | inl v2' =>
          simp only [splitPairToEdge, Prod.mk.injEq] at he2
          exact ⟨v2', rfl, ha2.1 ▸ he2.2⟩
        | inr _ => exact ha2.elim
    obtain ⟨v1, rfl, hv1⟩ := hr1
    obtain ⟨v2, rfl, hv2⟩ := hr2
    have hv_eq : v1 = v2 := Subtype.ext (hv1.trans hv2.symm)
    subst hv_eq
    have hl_eq : l1 = l2 := hM.2.2 l1 l2 (.inl v1) h1M h2M
    subst hl_eq
    have := he1.symm.trans he2
    exact (Prod.mk.inj this).1

/-- **Strong duality for a fixed `s`–`t` cut** (Section 2, lines 183–184): for every partition
`S` with `s ∈ S, t ∉ S` and `¬ G.Adj s t`, there exist a terminal-split crossing matching `M` and
a valid power assignment `p` covering all crossing edges of `S` with equal weight. -/
theorem exists_cut_matching_duality [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    {S : Finset α} (hs : s ∈ S) (ht : t ∉ S) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) :
    ∃ (M : Finset (α × α)) (p : α → ℝ),
      IsCutMatching G s t S M ∧ IsCutCover G w s t S p ∧
      ∑ e ∈ M, w s(e.1, e.2) = totalPower p := by
  classical
  let L := {u : α // u ∈ S ∧ u ≠ s} ⊕ {v : α // v ∉ S ∧ v ≠ t}
  let R := {v : α // v ∉ S ∧ v ≠ t} ⊕ {u : α // u ∈ S ∧ u ≠ s}
  let wS : L → R → ℝ := fun l r =>
    match l, r with
    | .inl u, .inl v => w s(u.1, v.1)
    | .inr v, .inl _ => w s(s, v.1)
    | .inl u, .inr _ => w s(u.1, t)
    | .inr _, .inr _ => 0
  have hwS : ∀ l r, splitAdj G s t S l r → 0 ≤ wS l r := by
    intro l r _
    cases l <;> cases r <;> simp [wS, hw]
  obtain ⟨MS, y, z, hMS, hCS, heq⟩ := exists_real_egervary (splitAdj G s t S) wS hwS
  let p : α → ℝ := fun x =>
    if hx : x ∈ S then
      if hxs : x = s then 0 else y (.inl ⟨x, hx, hxs⟩) + z (.inr ⟨x, hx, hxs⟩)
    else
      if hxt : x = t then 0 else z (.inl ⟨x, hx, hxt⟩) + y (.inr ⟨x, hx, hxt⟩)
  have hpa : IsPowerAssignment s t p := by
    rw [isPowerAssignment_iff]
    refine ⟨fun x => ?_, by simp [p, hs], by simp [p, ht]⟩
    dsimp only [p]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hCS.1 _) (hCS.2.1 _)
    · exact le_rfl
    · exact add_nonneg (hCS.2.1 _) (hCS.1 _)
  have hcov : IsCutCover G w s t S p := by
    refine ⟨hpa, fun u hu v hv huv => ?_⟩
    by_cases hus : u = s
    · subst u
      have hvt : v ≠ t := fun h => hnadj (h ▸ huv)
      have h1 : w s(s, v) ≤ y (.inr ⟨v, hv, hvt⟩) + z (.inl ⟨v, hv, hvt⟩) :=
        hCS.2.2 (.inr ⟨v, hv, hvt⟩) (.inl ⟨v, hv, hvt⟩) ⟨rfl, huv⟩
      simp only [p, hs, ↓reduceDIte, hv, hvt, zero_add]
      linarith
    · by_cases hvt : v = t
      · subst v
        have h1 : w s(u, t) ≤ y (.inl ⟨u, hu, hus⟩) + z (.inr ⟨u, hu, hus⟩) :=
          hCS.2.2 (.inl ⟨u, hu, hus⟩) (.inr ⟨u, hu, hus⟩) ⟨rfl, huv⟩
        simp only [p, hu, hus, ↓reduceDIte, ht, add_zero]
        exact h1
      · have h1 : w s(u, v) ≤ y (.inl ⟨u, hu, hus⟩) + z (.inl ⟨v, hv, hvt⟩) :=
          hCS.2.2 (.inl ⟨u, hu, hus⟩) (.inl ⟨v, hv, hvt⟩) huv
        simp only [p, hu, hus, hv, hvt, ↓reduceDIte]
        linarith [hCS.2.1 (.inr ⟨u, hu, hus⟩), hCS.1 (.inr ⟨v, hv, hvt⟩)]
  have hsum_p : totalPower p = ∑ l : L, y l + ∑ r : R, z r := by
    have hsplit : totalPower p = ∑ x ∈ S, p x + ∑ x ∈ Finset.univ \ S, p x := by
      rw [totalPower_eq_sum, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_sum : ∑ x ∈ S, p x =
        ∑ u : {u : α // u ∈ S ∧ u ≠ s}, (y (.inl u) + z (.inr u)) := by
      rw [← Finset.sum_erase_add S p hs, hpa.at_s, add_zero]
      symm
      refine Finset.sum_nbij (fun u => u.1)
        (fun u _ => Finset.mem_erase.mpr ⟨u.2.2, u.2.1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩,
          Finset.mem_univ _, rfl⟩)
        (fun u _ => by simp [p, u.2.1, u.2.2])
    have hT_sum : ∑ x ∈ Finset.univ \ S, p x =
        ∑ v : {v : α // v ∉ S ∧ v ≠ t}, (z (.inl v) + y (.inr v)) := by
      have ht_mem : t ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
      rw [← Finset.sum_erase_add (Finset.univ \ S) p ht_mem, hpa.at_t, add_zero]
      symm
      refine Finset.sum_nbij (fun v => v.1)
        (fun v _ => Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2.1⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).2,
          (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ => by simp [p, v.2.1, v.2.2])
    rw [hsplit, hS_sum, hT_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    ring
  let M : Finset (α × α) := MS.image (splitPairToEdge s t S)
  have hM : IsCutMatching G s t S M := isCutMatching_image_splitPairToEdge hs ht hMS
  have hM_wt : ∑ e ∈ M, w s(e.1, e.2) = ∑ e ∈ MS, wS e.1 e.2 := by
    rw [Finset.sum_image (splitPairToEdge_injOn hMS.1)]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases e with ⟨l, r⟩
    have hadj := hMS.1 (l, r) he
    cases l with
    | inl u => cases r with | inl v => rfl | inr u' => rfl
    | inr v => cases r with | inl v' => rfl | inr u' => exact hadj.elim
  exact ⟨M, p, hM, hcov, hM_wt.trans (heq.trans hsum_p.symm)⟩

/-- **Integral strong duality for a fixed `s`–`t` cut** (used in Section 6.1 for integer and
uniform edge weights): when edge weights are natural numbers, the optimal power cover of `(S, Sᶜ)`
is attained by a `ℕ`-valued power assignment. -/
theorem exists_nat_cut_matching_duality [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℕ} {s t : α}
    {S : Finset α} (hs : s ∈ S) (ht : t ∉ S) (hnadj : ¬ G.Adj s t) :
    ∃ (M : Finset (α × α)) (p : α → ℕ),
      IsCutMatching G s t S M ∧
      IsCutCover G (fun e => (w e : ℝ)) s t S (fun v => (p v : ℝ)) ∧
      p s = 0 ∧ p t = 0 ∧
      ∑ e ∈ M, (w s(e.1, e.2) : ℝ) = totalPower (fun v => (p v : ℝ)) := by
  classical
  let L := {u : α // u ∈ S ∧ u ≠ s} ⊕ {v : α // v ∉ S ∧ v ≠ t}
  let R := {v : α // v ∉ S ∧ v ≠ t} ⊕ {u : α // u ∈ S ∧ u ≠ s}
  let wS : L → R → ℕ := fun l r =>
    match l, r with
    | .inl u, .inl v => w s(u.1, v.1)
    | .inr v, .inl _ => w s(s, v.1)
    | .inl u, .inr _ => w s(u.1, t)
    | .inr _, .inr _ => 0
  obtain ⟨MS, y, z, hMS, hCS, heq⟩ := exists_nat_egervary (splitAdj G s t S) wS
  let p : α → ℕ := fun x =>
    if hx : x ∈ S then
      if hxs : x = s then 0 else y (.inl ⟨x, hx, hxs⟩) + z (.inr ⟨x, hx, hxs⟩)
    else
      if hxt : x = t then 0 else z (.inl ⟨x, hx, hxt⟩) + y (.inr ⟨x, hx, hxt⟩)
  have hps : p s = 0 := by simp [p, hs]
  have hpt : p t = 0 := by simp [p, ht]
  have hpa : IsPowerAssignment s t (fun v => (p v : ℝ)) :=
    isPowerAssignment_iff.mpr ⟨fun v => Nat.cast_nonneg _, by simp [hps], by simp [hpt]⟩
  have hcov : IsCutCover G (fun e => (w e : ℝ)) s t S (fun v => (p v : ℝ)) := by
    refine ⟨hpa, fun u hu v hv huv => ?_⟩
    suffices hN : w s(u, v) ≤ p u + p v by
      dsimp only
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hN
    by_cases hus : u = s
    · subst u
      have hvt : v ≠ t := fun h => hnadj (h ▸ huv)
      have h1 : w s(s, v) ≤ y (.inr ⟨v, hv, hvt⟩) + z (.inl ⟨v, hv, hvt⟩) :=
        hCS (.inr ⟨v, hv, hvt⟩) (.inl ⟨v, hv, hvt⟩) ⟨rfl, huv⟩
      simp only [p, hs, ↓reduceDIte, hv, hvt, zero_add]
      omega
    · by_cases hvt : v = t
      · subst v
        have h1 : w s(u, t) ≤ y (.inl ⟨u, hu, hus⟩) + z (.inr ⟨u, hu, hus⟩) :=
          hCS (.inl ⟨u, hu, hus⟩) (.inr ⟨u, hu, hus⟩) ⟨rfl, huv⟩
        simp only [p, hu, hus, ↓reduceDIte, ht, add_zero]
        exact h1
      · have h1 : w s(u, v) ≤ y (.inl ⟨u, hu, hus⟩) + z (.inl ⟨v, hv, hvt⟩) :=
          hCS (.inl ⟨u, hu, hus⟩) (.inl ⟨v, hv, hvt⟩) huv
        simp only [p, hu, hus, hv, hvt, ↓reduceDIte]
        omega
  have hsum_p : ∑ v : α, p v = ∑ l : L, y l + ∑ r : R, z r := by
    have hsplit : ∑ v : α, p v = ∑ x ∈ S, p x + ∑ x ∈ Finset.univ \ S, p x := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_sum : ∑ x ∈ S, p x =
        ∑ u : {u : α // u ∈ S ∧ u ≠ s}, (y (.inl u) + z (.inr u)) := by
      rw [← Finset.sum_erase_add S p hs, hps, add_zero]
      symm
      refine Finset.sum_nbij (fun u => u.1)
        (fun u _ => Finset.mem_erase.mpr ⟨u.2.2, u.2.1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩,
          Finset.mem_univ _, rfl⟩)
        (fun u _ => by simp [p, u.2.1, u.2.2])
    have hT_sum : ∑ x ∈ Finset.univ \ S, p x =
        ∑ v : {v : α // v ∉ S ∧ v ≠ t}, (z (.inl v) + y (.inr v)) := by
      have ht_mem : t ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
      rw [← Finset.sum_erase_add (Finset.univ \ S) p ht_mem, hpt, add_zero]
      symm
      refine Finset.sum_nbij (fun v => v.1)
        (fun v _ => Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2.1⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).2,
          (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ => by simp [p, v.2.1, v.2.2])
    rw [hsplit, hS_sum, hT_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    omega
  let M : Finset (α × α) := MS.image (splitPairToEdge s t S)
  have hM : IsCutMatching G s t S M := isCutMatching_image_splitPairToEdge hs ht hMS
  have hM_wt : ∑ e ∈ M, w s(e.1, e.2) = ∑ e ∈ MS, wS e.1 e.2 := by
    rw [Finset.sum_image (splitPairToEdge_injOn hMS.1)]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases e with ⟨l, r⟩
    have hadj := hMS.1 (l, r) he
    cases l with
    | inl u => cases r with | inl v => rfl | inr u' => rfl
    | inr v => cases r with | inl v' => rfl | inr u' => exact hadj.elim
  refine ⟨M, p, hM, hcov, hps, hpt, ?_⟩
  rw [totalPower_eq_sum, ← Nat.cast_sum, ← Nat.cast_sum]
  exact congrArg (Nat.cast : ℕ → ℝ) (hM_wt.trans (heq.trans hsum_p.symm))

/-- **Minimax bipartite-matching formulation of MSPEC** (Section 2, lines 183–184):
`mspecOpt G w s t` is the minimum, over all `s`–`t` partitions `(S, Sᶜ)`, of the maximum
terminal-split cut-matching weight across `(S, Sᶜ)`. -/
theorem mspecOpt_eq_min_maxCutMatching [Fintype α] {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α}
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) (hw : ∀ e, 0 ≤ w e) :
    (∀ S : Finset α, s ∈ S → t ∉ S →
      ∃ M, IsCutMatching G s t S M ∧
        mspecOpt G w s t ≤ ∑ e ∈ M, w s(e.1, e.2) ∧
        ∀ M', IsCutMatching G s t S M' → ∑ e ∈ M', w s(e.1, e.2) ≤ ∑ e ∈ M, w s(e.1, e.2)) ∧
    (∃ S : Finset α, s ∈ S ∧ t ∉ S ∧
      ∃ M, IsCutMatching G s t S M ∧
        ∑ e ∈ M, w s(e.1, e.2) = mspecOpt G w s t ∧
        ∀ M', IsCutMatching G s t S M' → ∑ e ∈ M', w s(e.1, e.2) ≤ mspecOpt G w s t) := by
  constructor
  · intro S hs ht
    obtain ⟨M, p, hM, hp, heq⟩ := exists_cut_matching_duality hs ht hnadj hw
    refine ⟨M, hM, ?_, fun M' hM' => heq ▸ cut_matching_weak_duality hM' hp⟩
    rw [heq]
    exact mspecOpt_le_totalPower ((isFeasible_iff_exists_cut hp.1).mpr ⟨S, hs, ht, hp.2⟩)
  · obtain ⟨p, hopt, hval⟩ := exists_isOptimal hst hnadj
    obtain ⟨S, hs, ht, hcut⟩ := (isFeasible_iff_exists_cut hopt.feasible.power).mp hopt.feasible
    obtain ⟨M, q, hM, hq, heq⟩ := exists_cut_matching_duality hs ht hnadj hw
    have hq_feas : IsFeasible G w s t q := (isFeasible_iff_exists_cut hq.1).mpr ⟨S, hs, ht, hq.2⟩
    have hle1 : totalPower p ≤ totalPower q := hopt.le_totalPower hq_feas
    have hle2 : ∑ e ∈ M, w s(e.1, e.2) ≤ totalPower p :=
      cut_matching_weak_duality hM ⟨hopt.feasible.power, hcut⟩
    have hM_eq : ∑ e ∈ M, w s(e.1, e.2) = mspecOpt G w s t := by linarith
    refine ⟨S, hs, ht, M, hM, hM_eq, fun M' hM' => ?_⟩
    rw [← hval]
    exact cut_matching_weak_duality hM' ⟨hopt.feasible.power, hcut⟩

/-- **Formalization note witness (unsplit bipartite matching)**: on the 4-vertex unit-weight
diamond `s — {u₁, u₂} — t`, `mspecOpt = 2`, whereas for the cut `S = {s}` every ordinary
(unsplit) matching in the bipartite crossing graph between `S` and `Sᶜ` has weight at most `1`.
This demonstrates why terminals `s, t` must be split (or given unbounded matching degree) to match
the `p s = p t = 0` constraint in Section 2. -/
theorem unsplit_bipartite_matching_counterexample :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b =>
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3)
    let w : Sym2 (Fin 4) → ℝ := fun _ => 1
    let S : Finset (Fin 4) := {0}
    (0 : Fin 4) ≠ 3 ∧ ¬ G.Adj 0 3 ∧
    mspecOpt G w 0 3 = 2 ∧
    ∀ M : Finset (Fin 4 × Fin 4),
      IsBipartiteMatching (fun u v => u ∈ S ∧ v ∉ S ∧ G.Adj u v) M →
      ∑ e ∈ M, w s(e.1, e.2) ≤ 1 := by
  intro G w S
  have hne : (0 : Fin 4) ≠ 3 := by decide
  have hnadj : ¬ G.Adj 0 3 := by simp [G]
  have hadj01 : G.Adj 0 1 := by simp [G]
  have hadj02 : G.Adj 0 2 := by simp [G]
  have hadj13 : G.Adj 1 3 := by simp [G]
  have hadj23 : G.Adj 2 3 := by simp [G]
  refine ⟨hne, hnadj, ?_, ?_⟩
  · apply le_antisymm
    · let p : Fin 4 → ℝ := fun v => if v = 1 ∨ v = 2 then 1 else 0
      have hfeas : IsFeasible G w 0 3 p := by
        rw [isFeasible_iff]
        refine ⟨isPowerAssignment_iff.mpr
          ⟨fun v => by dsimp [p]; split_ifs <;> norm_num, by simp [p], by simp [p]⟩,
          fun ⟨walk⟩ => ?_⟩
        cases walk with
        | @cons _ u _ hsu _ =>
          rw [residualGraph_adj] at hsu
          have h1 : G.Adj 0 u := hsu.1
          have hlt : p 0 + p u < 1 := hsu.2
          have hu : u = 1 ∨ u = 2 := by fin_cases u <;> simp_all [G]
          have hpu : p u = 1 := by simp [p, hu]
          have hp0 : p 0 = 0 := by simp [p]
          linarith
      calc mspecOpt G w 0 3 ≤ totalPower p := mspecOpt_le_totalPower hfeas
        _ = 2 := by
            rw [totalPower_eq_sum, Fin.sum_univ_four]
            simp [p]
            norm_num
    · obtain ⟨p, hopt, hval⟩ := exists_isOptimal hne hnadj
      rw [← hval]
      have hp1 : 1 ≤ p 1 := by
        by_contra hlt
        push Not at hlt
        have h1 : (residualGraph G w p).Adj 0 1 :=
          residualGraph_adj.mpr ⟨hadj01, by rw [hopt.feasible.power.at_s, zero_add]; exact hlt⟩
        have h2 : (residualGraph G w p).Adj 1 3 :=
          residualGraph_adj.mpr ⟨hadj13, by rw [hopt.feasible.power.at_t, add_zero]; exact hlt⟩
        exact hopt.feasible.not_reachable (h1.reachable.trans h2.reachable)
      have hp2 : 1 ≤ p 2 := by
        by_contra hlt
        push Not at hlt
        have h1 : (residualGraph G w p).Adj 0 2 :=
          residualGraph_adj.mpr ⟨hadj02, by rw [hopt.feasible.power.at_s, zero_add]; exact hlt⟩
        have h2 : (residualGraph G w p).Adj 2 3 :=
          residualGraph_adj.mpr ⟨hadj23, by rw [hopt.feasible.power.at_t, add_zero]; exact hlt⟩
        exact hopt.feasible.not_reachable (h1.reachable.trans h2.reachable)
      rw [totalPower_eq_sum, Fin.sum_univ_four, hopt.feasible.power.at_s, hopt.feasible.power.at_t]
      linarith
  · intro M hM
    have hcard : M.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha0 : a.1 = 0 := Finset.mem_singleton.mp (hM.1 a ha).1
      have hb0 : b.1 = 0 := Finset.mem_singleton.mp (hM.1 b hb).1
      have hab1 : a.1 = b.1 := ha0.trans hb0.symm
      exact Prod.ext hab1 (hM.2.1 a.1 a.2 b.2 ha (hab1 ▸ hb))
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard

end CutMatchingDuality

section ILPFormulation

variable {α : Type*}

/-- Feasibility for the LP relaxation of Equation (1) (Section 2,
`main.tex:189–199`): for every simple `s`–`t` path `π`, `∑_{e ∈ π} x_e ≥ 1`,
`p u + p v ≥ w_{u,v} x_{u,v}` on all edges, `0 ≤ x_e ≤ 1`, and `p` is a valid power assignment. -/
def IsLPFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (p : α → ℝ)
    (x : Sym2 α → ℝ) : Prop :=
  IsPowerAssignment s t p ∧
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ u v, G.Adj u v → w s(u, v) * x s(u, v) ≤ p u + p v) ∧
    (∀ (π : G.Walk s t), π.IsPath → (1 : ℝ) ≤ (π.edges.map x).sum)

/-- Characterization of `IsLPFeasible`. -/
theorem isLPFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    {x : Sym2 α → ℝ} :
    IsLPFeasible G w s t p x ↔
      IsPowerAssignment s t p ∧
        (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
        (∀ u v, G.Adj u v → w s(u, v) * x s(u, v) ≤ p u + p v) ∧
        (∀ (π : G.Walk s t), π.IsPath → (1 : ℝ) ≤ (π.edges.map x).sum) :=
  Iff.rfl

/-- Feasibility for the Integer Linear Program (1) (Section 2,
`main.tex:189–199`), restricting `x_e` to `{0, 1}`. -/
def IsILPFeasible (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (p : α → ℝ)
    (x : Sym2 α → ℝ) : Prop :=
  IsLPFeasible G w s t p x ∧ ∀ e, x e = 0 ∨ x e = 1

/-- Characterization of `IsILPFeasible`. -/
theorem isILPFeasible_iff {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ}
    {x : Sym2 α → ℝ} :
    IsILPFeasible G w s t p x ↔ IsLPFeasible G w s t p x ∧ ∀ e, x e = 0 ∨ x e = 1 :=
  Iff.rfl

/-- **Equivalence of ILP (1) and MSPEC** (Section 2, Equation (1),
`main.tex:187–200`): a power assignment `p` is feasible for MSPEC if and only if there exists a
`{0, 1}`-edge indicator `x` making `(p, x)` feasible for ILP (1). -/
theorem ilp_equiv_mspec {G : SimpleGraph α} {w : Sym2 α → ℝ} {s t : α} {p : α → ℝ} :
    IsFeasible G w s t p ↔ ∃ x, IsILPFeasible G w s t p x := by
  classical
  constructor
  · intro hfeas
    let x : Sym2 α → ℝ := fun e => if e ∈ removedEdges G w p then 1 else 0
    refine ⟨x, ⟨hfeas.power, fun e => by dsimp [x]; split_ifs <;> norm_num, ?_, ?_⟩, ?_⟩
    · intro u v huv
      dsimp only [x]
      split_ifs with hmem
      · rw [mul_one]
        exact (mem_removedEdges_mk.mp hmem).2
      · rw [mul_zero]
        exact add_nonneg (hfeas.power.nonneg u) (hfeas.power.nonneg v)
    · intro π _
      have hex : ∃ e ∈ π.edges, e ∈ removedEdges G w p := by
        by_contra hnone
        push Not at hnone
        have hwalk : (residualGraph G w p).Walk s t := by
          refine π.transfer (residualGraph G w p) fun e he => ?_
          induction e using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := π.adj_of_mem_edges he
            have hnot := hnone s(u, v) he
            rw [SimpleGraph.mem_edgeSet, residualGraph_adj]
            refine ⟨huv, ?_⟩
            by_contra hge
            push Not at hge
            exact hnot (mem_removedEdges_mk.mpr ⟨huv, hge⟩)
        exact hfeas.not_reachable ⟨hwalk⟩
      obtain ⟨e, he_mem, he_rem⟩ := hex
      have hx_nonneg : ∀ r ∈ π.edges.map x, (0 : ℝ) ≤ r := by
        intro r hr
        obtain ⟨e', _, rfl⟩ := List.mem_map.mp hr
        dsimp [x]; split_ifs <;> norm_num
      have hx_e : (1 : ℝ) ∈ π.edges.map x :=
        List.mem_map.mpr ⟨e, he_mem, by simp [x, he_rem]⟩
      exact List.single_le_sum hx_nonneg 1 hx_e
    · intro e
      dsimp only [x]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro ⟨x, ⟨hpa, _, hcov, hpath⟩, hbin⟩
    refine isFeasible_iff.mpr ⟨hpa, fun ⟨walk⟩ => ?_⟩
    let π := walk.bypass
    let πG : G.Walk s t := π.mapLe (residualGraph_le G w p)
    have hπG_path : πG.IsPath := by
      have hnd : πG.support.Nodup := by
        simpa [πG] using walk.bypass_isPath.support_nodup
      exact SimpleGraph.Walk.IsPath.mk' hnd
    have hsum_ge : (1 : ℝ) ≤ (πG.edges.map x).sum := hpath πG hπG_path
    have hsum_zero : (πG.edges.map x).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      have he_res : e ∈ π.edges := by simpa [πG] using he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj_res : (residualGraph G w p).Adj u v := π.adj_of_mem_edges he_res
        rw [residualGraph_adj] at hadj_res
        rcases hbin s(u, v) with hx0 | hx1
        · exact hx0
        · have hle := hcov u v hadj_res.1
          rw [hx1, mul_one] at hle
          linarith [hadj_res.2]
    linarith

/-- The 5-vertex graph of Figure 2(b) (`0 = s, 1 = b, 2 = c, 3 = d, 4 = t`), with edges
`{s, b}, {b, c}, {c, d}, {c, t}, {d, t}` and unit edge weights. -/
def lpGapGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4)

/-- **Integrality gap of ILP (1) is at least 2** (Section 2, Figure 2(b),
`main.tex:202–213`): on `lpGapGraph` with unit edge weights, the optimal integral MSPEC cost is `1`,
while the LP relaxation admits a feasible fractional solution `(p, x)` with `p c = 1/2` and
`x {b,c} = x {c,d} = x {c,t} = 1/2` of objective value `1/2`, giving ratio `1 / (1/2) = 2`. -/
theorem ilp_integrality_gap_ge_two :
    let w : Sym2 (Fin 5) → ℝ := fun _ => 1
    let p : Fin 5 → ℝ := fun v => if v = 2 then (1 / 2 : ℝ) else 0
    let x : Sym2 (Fin 5) → ℝ := fun e =>
      if e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(2, 4) then (1 / 2 : ℝ) else 0
    (0 : Fin 5) ≠ 4 ∧ ¬ lpGapGraph.Adj 0 4 ∧
    mspecOpt lpGapGraph w 0 4 = 1 ∧
    IsLPFeasible lpGapGraph w 0 4 p x ∧
    totalPower p = 1 / 2 ∧
    mspecOpt lpGapGraph w 0 4 / totalPower p = 2 := by
  intro w p x
  have hne : (0 : Fin 5) ≠ 4 := by decide
  have hnadj : ¬ lpGapGraph.Adj 0 4 := by simp [lpGapGraph]
  have hadj01 : lpGapGraph.Adj 0 1 := by simp [lpGapGraph]
  have hadj12 : lpGapGraph.Adj 1 2 := by simp [lpGapGraph]
  have hadj24 : lpGapGraph.Adj 2 4 := by simp [lpGapGraph]
  have hopt_eq : mspecOpt lpGapGraph w 0 4 = 1 := by
    apply le_antisymm
    · let q : Fin 5 → ℝ := fun v => if v = 1 then 1 else 0
      have hq_feas : IsFeasible lpGapGraph w 0 4 q := by
        rw [isFeasible_iff]
        refine ⟨isPowerAssignment_iff.mpr
          ⟨fun v => by dsimp [q]; split_ifs <;> norm_num, by simp [q], by simp [q]⟩,
          fun ⟨walk⟩ => ?_⟩
        cases walk with
        | @cons _ u _ hsu _ =>
          rw [residualGraph_adj] at hsu
          have hu : u = 1 := by
            have h := hsu.1
            fin_cases u <;> simp [lpGapGraph] at h ⊢
          subst hu
          have hlt : q 0 + q 1 < 1 := hsu.2
          simp [q] at hlt
      calc mspecOpt lpGapGraph w 0 4 ≤ totalPower q := mspecOpt_le_totalPower hq_feas
        _ = 1 := by
            rw [totalPower_eq_sum, Fin.sum_univ_five]
            simp [q]
    · obtain ⟨q, hopt, hval⟩ := exists_isOptimal hne hnadj
      rw [← hval]
      have hsum_ge : 1 ≤ q 1 + q 2 := by
        by_contra hlt
        push Not at hlt
        have hq1 : q 1 < 1 := by linarith [hopt.feasible.power.nonneg 2]
        have hq2 : q 2 < 1 := by linarith [hopt.feasible.power.nonneg 1]
        have e01 : (residualGraph lpGapGraph w q).Adj 0 1 :=
          residualGraph_adj.mpr ⟨hadj01, by rw [hopt.feasible.power.at_s, zero_add]; exact hq1⟩
        have e12 : (residualGraph lpGapGraph w q).Adj 1 2 := residualGraph_adj.mpr ⟨hadj12, hlt⟩
        have e24 : (residualGraph lpGapGraph w q).Adj 2 4 :=
          residualGraph_adj.mpr ⟨hadj24, by rw [hopt.feasible.power.at_t, add_zero]; exact hq2⟩
        exact hopt.feasible.not_reachable (e01.reachable.trans (e12.reachable.trans e24.reachable))
      rw [totalPower_eq_sum, Fin.sum_univ_five, hopt.feasible.power.at_s, hopt.feasible.power.at_t]
      linarith [hopt.feasible.power.nonneg 3]
  have hlp : IsLPFeasible lpGapGraph w 0 4 p x := by
    refine ⟨isPowerAssignment_iff.mpr
      ⟨fun v => by dsimp [p]; split_ifs <;> norm_num, by simp [p], by simp [p]⟩,
      fun e => by dsimp [x]; split_ifs <;> norm_num, ?_, ?_⟩
    · intro u v _
      fin_cases u <;> fin_cases v <;> simp [w, p, x]
    · intro π hπ
      cases π with
      | @cons _ u₁ _ h01 π₁ =>
        have hu1 : u₁ = 1 := by fin_cases u₁ <;> simp [lpGapGraph] at h01 ⊢
        subst hu1
        have hπ₁_path : π₁.IsPath := hπ.of_cons
        have h0_not : (0 : Fin 5) ∉ π₁.support := (List.nodup_cons.mp hπ.support_nodup).1
        cases π₁ with
        | @cons _ u₂ _ h12 π₂ =>
          have hu2 : u₂ = 2 := by
            fin_cases u₂
            · exact (h0_not (List.mem_cons_of_mem _ π₂.start_mem_support)).elim
            · simp [lpGapGraph] at h12
            · rfl
            · simp [lpGapGraph] at h12
            · simp [lpGapGraph] at h12
          subst hu2
          have h1_not : (1 : Fin 5) ∉ π₂.support := (List.nodup_cons.mp hπ₁_path.support_nodup).1
          cases π₂ with
          | @cons _ u₃ _ h23 π₃ =>
            have hu3 : u₃ = 3 ∨ u₃ = 4 := by
              fin_cases u₃
              · simp [lpGapGraph] at h23
              · exact (h1_not (List.mem_cons_of_mem _ π₃.start_mem_support)).elim
              · simp [lpGapGraph] at h23
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hnn_rest : 0 ≤ (π₃.edges.map x).sum :=
              List.sum_nonneg fun r hr => by
                obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
                dsimp [x]; split_ifs <;> norm_num
            rcases hu3 with rfl | rfl
            · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
              have hx01 : x s(0, 1) = 0 := by simp [x]
              have hx12 : x s(1, 2) = 1 / 2 := by simp [x]
              have hx23 : x s(2, 3) = 1 / 2 := by simp [x]
              linarith
            · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
              have hx01 : x s(0, 1) = 0 := by simp [x]
              have hx12 : x s(1, 2) = 1 / 2 := by simp [x]
              have hx24 : x s(2, 4) = 1 / 2 := by simp [x]
              linarith
  have htp : totalPower p = 1 / 2 := by
    rw [totalPower_eq_sum, Fin.sum_univ_five]
    simp [p]
  refine ⟨hne, hnadj, hopt_eq, hlp, htp, ?_⟩
  rw [hopt_eq, htp]
  norm_num

end ILPFormulation

end Papers.arxiv_1806_04742
