module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.SignlessLaplacian

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Graph Lemmas for Rooted Spanning `TU`-Subgraphs

This module develops the cycle-incidence determinant, component edge-count identity, leaf-peeling
invariance, and 2-regular component cycle decomposition used to prove Proposition 4.5 (Bapat's
Theorem 7.8) in `Papers.arxiv_1806_04289.BapatTheorem`.
-/

public section

namespace Papers.arxiv_1806_04289

open SimpleGraph
open scoped Matrix

/-- If two distinct vertices `a ≠ b` both lie in a `Sym2` pair `e`, then `e = s(a, b)`. -/
lemma sym2_eq_of_mem_of_mem_of_ne {V : Type*} {a b : V} {e : Sym2 V}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim

/-- The induced subgraph on any connected component `c.supp` is connected. -/
lemma connected_induce_supp {V : Type*} {H : SimpleGraph V} (c : H.ConnectedComponent) :
    (H.induce c.supp).Connected := by
  classical
  have hne : Nonempty c.supp :=
    SimpleGraph.ConnectedComponent.ind (fun v ↦ ⟨⟨v, rfl⟩⟩) c
  refine ⟨fun a b ↦ ?_⟩
  have hreach : H.Reachable a.1 b.1 :=
    SimpleGraph.ConnectedComponent.eq.mp (a.2.trans b.2.symm)
  obtain ⟨q⟩ := hreach
  have hall : ∀ x ∈ q.support, x ∈ c.supp := fun x hx ↦ by
    have hax : H.Reachable a.1 x := (q.takeUntil x hx).reachable
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hax).symm.trans a.2
  exact ⟨q.induce c.supp hall⟩

/-- Lifting a walk along `SimpleGraph.Walk.induce` preserves length, support, and edges. -/
private lemma walk_induce_props {V : Type*} {H : SimpleGraph V} {u v : V}
    (q : H.Walk u v) (s : Set V) (hs : ∀ x ∈ q.support, x ∈ s) :
    (q.induce s hs).length = q.length ∧
    (q.induce s hs).support.map Subtype.val = q.support ∧
    (q.induce s hs).edges.map (Sym2.map Subtype.val) = q.edges := by
  induction q with
  | nil => simp
  | @cons a b c hab q' ih =>
    have hs' : ∀ x ∈ q'.support, x ∈ s := fun x hx ↦ hs x (List.mem_cons_of_mem a hx)
    obtain ⟨hl, hsup, hedg⟩ := ih hs'
    refine ⟨by simp [hl], by simp, by simp [hedg]⟩

/-- Lifting a cycle `p` whose support lies in `s` yields a cycle in `H.induce s` of equal length. -/
private lemma isCycle_induce {V : Type*} {H : SimpleGraph V} {u : V}
    (p : H.Walk u u) (s : Set V) (hs : ∀ x ∈ p.support, x ∈ s) (hp : p.IsCycle) :
    (p.induce s hs).IsCycle ∧ (p.induce s hs).length = p.length := by
  obtain ⟨hlen, hsupp, hedges⟩ := walk_induce_props p s hs
  refine ⟨SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk ?_ ?_) ?_, hlen⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    exact List.Nodup.of_map (Sym2.map Subtype.val) (hedges.symm ▸ hp.isTrail.edges_nodup)
  · intro hnil
    have h0 : (p.induce s hs).length = 0 := congrArg SimpleGraph.Walk.length hnil
    rw [hlen] at h0
    have := hp.three_le_length
    omega
  · have htail : (p.induce s hs).support.tail.map Subtype.val = p.support.tail := by
      rw [List.map_tail, hsupp]
    exact List.Nodup.of_map Subtype.val (htail.symm ▸ hp.support_nodup)
/-- Walk of length `d` along a periodic adjacency sequence `f : ℕ → W`. -/
private def periodicWalk {W : Type*} {G : SimpleGraph W} (f : ℕ → W)
    (hf : ∀ t : ℕ, G.Adj (f t) (f (t + 1))) : ∀ (d t : ℕ), G.Walk (f t) (f (t + d))
  | 0, _ => SimpleGraph.Walk.nil
  | d + 1, t =>
      SimpleGraph.Walk.cons (hf t)
        ((periodicWalk f hf d (t + 1)).copy rfl (by congr 1; omega))

private lemma periodicWalk_length {W : Type*} {G : SimpleGraph W} (f : ℕ → W)
    (hf : ∀ t : ℕ, G.Adj (f t) (f (t + 1))) (d t : ℕ) :
    (periodicWalk f hf d t).length = d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => simp [periodicWalk, ih]

private lemma periodicWalk_support {W : Type*} {G : SimpleGraph W} (f : ℕ → W)
    (hf : ∀ t : ℕ, G.Adj (f t) (f (t + 1))) (d t : ℕ) :
    (periodicWalk f hf d t).support = (List.range (d + 1)).map (fun j ↦ f (t + j)) := by
  induction d generalizing t with
  | zero => simp [periodicWalk]
  | succ d ih =>
    rw [periodicWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, ih,
      List.range_succ_eq_map (n := d + 1), List.map_cons, List.map_map]
    simp only [add_zero]
    congr 1
    exact List.map_congr_left fun x _ ↦ by
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 1; omega

private lemma periodicWalk_edges {W : Type*} {G : SimpleGraph W} (f : ℕ → W)
    (hf : ∀ t : ℕ, G.Adj (f t) (f (t + 1))) (d t : ℕ) :
    (periodicWalk f hf d t).edges = (List.range d).map (fun j ↦ s(f (t + j), f (t + j + 1))) := by
  induction d generalizing t with
  | zero => simp [periodicWalk]
  | succ d ih =>
    simp only [periodicWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy, ih,
      List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
    congr 1
    exact List.map_congr_left fun x _ ↦ by
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 1 <;> congr 1 <;> omega


/-! #### 3.1 Cycle Incidence Determinant -/

/-- The `k × k` vertex-edge incidence matrix of the `k`-cycle (`k ≥ 3`): entry `(i, j)` is `1` if
`j = i` or `(j + 1) % k = i`, and `0` otherwise. -/
@[expose] def cycleIncidenceMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ if j.1 = i.1 ∨ (j.1 + 1) % k = i.1 then 1 else 0

/-- Entry formula for `cycleIncidenceMatrix`. -/
lemma cycleIncidenceMatrix_apply (k : ℕ) (i j : Fin k) :
    cycleIncidenceMatrix k i j = if j.1 = i.1 ∨ (j.1 + 1) % k = i.1 then 1 else 0 := rfl

/-- Determinant of the `k × k` cycle incidence matrix (`k ≥ 3`): `det = 1 + (-1)^(k - 1)`, so
`det^2 = 4` if `Odd k` and `0` if `Even k`. -/
lemma det_cycleIncidenceMatrix_sq {k : ℕ} (hk : 3 ≤ k) :
    (cycleIncidenceMatrix k).det ^ 2 = if Odd k then 4 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hdet : (cycleIncidenceMatrix (m + 1)).det = 1 + (-1 : ℤ) ^ m := by
    rw [Matrix.det_succ_row_zero]
    have hrow0 : ∀ j : Fin (m + 1),
        cycleIncidenceMatrix (m + 1) 0 j = if j = 0 ∨ j = Fin.last m then 1 else 0 := by
      intro j
      simp only [cycleIncidenceMatrix, Matrix.of_apply, Fin.val_zero]
      have hj_lt := j.2
      have hiff : (j.1 = 0 ∨ (j.1 + 1) % (m + 1) = 0) ↔ j = 0 ∨ j = Fin.last m := by
        constructor
        · rintro (h0 | hm0)
          · exact Or.inl (Fin.ext h0)
          · right
            apply Fin.ext
            change j.1 = m
            have hlt2 : j.1 + 1 ≤ m + 1 := by omega
            rcases lt_or_eq_of_le hlt2 with hlt' | heq'
            · rw [Nat.mod_eq_of_lt hlt'] at hm0; omega
            · omega
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · right; change (m + 1) % (m + 1) = 0; exact Nat.mod_self (m + 1)
      simp only [hiff]
    have hsum :
        (∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 * cycleIncidenceMatrix (m + 1) 0 j *
            ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ j.succAbove).det) =
          (-1 : ℤ) ^ (0 : ℕ) * 1 *
              ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det +
            (-1 : ℤ) ^ m * 1 *
              ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ (Fin.last m).succAbove).det := by
      have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hterm : ∀ j : Fin (m + 1),
          (-1 : ℤ) ^ j.1 * cycleIncidenceMatrix (m + 1) 0 j *
              ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ j.succAbove).det =
            if j ∈ ({0, Fin.last m} : Finset (Fin (m + 1))) then
              (-1 : ℤ) ^ j.1 * 1 *
                ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ j.succAbove).det
            else 0 := fun j ↦ by
        rw [hrow0 j]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_pair hne, Fin.val_zero, Fin.val_last]
    rw [hsum]
    -- Minor deleting row 0 and col 0 is lower triangular with 1s on diagonal:
    have hdet0 : ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ
        (0 : Fin (m + 1)).succAbove).det = 1 := by
      have hLT : ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ
          (0 : Fin (m + 1)).succAbove).IsLowerTriangular := by
        intro i j hij
        simp only [Matrix.submatrix_apply, cycleIncidenceMatrix, Matrix.of_apply,
          Fin.succAbove_zero, Fin.val_succ]
        have hi := i.2; have hj := j.2
        have hlt : i.1 < j.1 := hij
        have hnot1 : j.1 + 1 ≠ i.1 + 1 := by omega
        have hnot2 : (j.1 + 1 + 1) % (m + 1) ≠ i.1 + 1 := by
          by_cases hlast : j.1 + 2 = m + 1
          · rw [show j.1 + 1 + 1 = m + 1 by omega, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [ite_eq_right (not_or.mpr ⟨hnot1, hnot2⟩)]
      rw [Matrix.det_of_isLowerTriangular _ hLT]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [cycleIncidenceMatrix, Fin.succAbove_zero]
    -- Minor deleting row 0 and col m is upper triangular with 1s on diagonal:
    have hdetm : ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ
        (Fin.last m).succAbove).det = 1 := by
      have hUT : ((cycleIncidenceMatrix (m + 1)).submatrix Fin.succ
          (Fin.last m).succAbove).IsUpperTriangular := by
        intro i j hji
        simp only [Matrix.submatrix_apply, cycleIncidenceMatrix, Matrix.of_apply,
          Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
        have hi := i.2; have hj := j.2
        have hlt : j.1 < i.1 := hji
        have hnot1 : j.1 ≠ i.1 + 1 := by omega
        have hnot2 : (j.1 + 1) % (m + 1) ≠ i.1 + 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [ite_eq_right (not_or.mpr ⟨hnot1, hnot2⟩)]
      rw [Matrix.det_of_isUpperTriangular hUT]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [Matrix.submatrix_apply, cycleIncidenceMatrix, Matrix.of_apply,
        Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
      have hi := i.2
      rw [ite_eq_left (Or.inr (Nat.mod_eq_of_lt (by omega)))]
    rw [hdet0, hdetm]
    ring
  rw [hdet]
  by_cases hodd : Odd (m + 1)
  · rw [ite_eq_left hodd]
    have heven : Even m := by rcases hodd with ⟨q, hq⟩; exact ⟨q, by omega⟩
    rcases heven with ⟨q, hq⟩
    rw [hq, ← two_mul, pow_mul]
    norm_num
  · rw [ite_eq_right hodd]
    have hodd_m : Odd m := by
      rw [Nat.not_odd_iff_even] at hodd
      rcases hodd with ⟨q, hq⟩
      exact ⟨q - 1, by omega⟩
    rcases hodd_m with ⟨q, hq⟩
    rw [hq, pow_add, pow_mul]
    norm_num

/-! #### 3.2 Graph Helpers: Component Edge Counts, Leaf Deletion, and 2-Regular Components -/

/-- Edges of `H.induce c.supp` correspond bijectively to edges of `H` touching `c.supp`. -/
lemma card_edgeSet_induce_component {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.ConnectedComponent) :
    Nat.card (H.induce c.supp).edgeSet =
      (H.edgeFinset.filter fun e ↦ ∃ v ∈ c.supp, v ∈ e).card := by
  classical
  let e : (H.induce c.supp).edgeSet ≃
      ↥(H.edgeFinset.filter fun e ↦ ∃ v ∈ c.supp, v ∈ e) :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨Sym2.map Subtype.val x, Finset.mem_filter.mpr ⟨by
          rw [SimpleGraph.mem_edgeFinset]
          induction x using Sym2.ind with
          | _ a b => exact hx, by
          induction x using Sym2.ind with
          | _ a b => exact ⟨a.1, a.2, Sym2.mem_mk_left a.1 b.1⟩⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        have hmem_e : x ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hx).1
        have hex : ∃ v ∈ c.supp, v ∈ x := (Finset.mem_filter.mp hx).2
        have hall : ∀ w ∈ x, w ∈ c.supp := by
          intro w hw
          rcases hex with ⟨v, hv, hvx⟩
          by_cases hwv : w = v
          · exact hwv ▸ hv
          · have hadj : H.Adj v w := by
              rw [← SimpleGraph.mem_edgeSet]
              have hxe : x = s(v, w) := sym2_eq_of_mem_of_mem_of_ne hvx hw (Ne.symm hwv)
              exact hxe ▸ hmem_e
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hv
        ⟨Sym2.pmap (fun w hw ↦ (⟨w, hw⟩ : c.supp)) x hall, by
          induction x using Sym2.ind with
          | _ a b => exact hmem_e⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
        induction x using Sym2.ind with
        | _ a b => rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
        induction x using Sym2.ind with
        | _ a b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Any rooted spanning `TU`-subgraph `H` on `V` has `|E(H)| = |V| - 1`. -/
lemma card_edgeFinset_of_isRootedSpanningTUSubgraph {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] {r : V} (hH : IsRootedSpanningTUSubgraph G r H) :
    H.edgeFinset.card + 1 = Fintype.card V := by
  classical
  have hpart_v : ∑ c : H.ConnectedComponent, Nat.card c.supp = Fintype.card V := by
    let eqv : (Σ c : H.ConnectedComponent, c.supp) ≃ V :=
      { toFun := fun p ↦ p.2.1
        invFun := fun v ↦ ⟨H.connectedComponentMk v, v, rfl⟩
        left_inv := fun ⟨c, v, hv⟩ ↦ by
          have hc : H.connectedComponentMk v = c := hv
          cases hc; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eqv, Nat.card_sigma]
  have hpart_e : ∑ c : H.ConnectedComponent, Nat.card (H.induce c.supp).edgeSet =
      H.edgeFinset.card := by
    simp_rw [card_edgeSet_induce_component H]
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          exact ⟨H.connectedComponentMk a, he, a, rfl, Sym2.mem_mk_left a b⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      have he : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h1).1
      rcases (Finset.mem_filter.mp h1).2 with ⟨v₁, hv₁, hv₁e⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨v₂, hv₂, hv₂e⟩
      have hreach : H.Reachable v₁ v₂ := by
        by_cases h12 : v₁ = v₂
        · exact h12 ▸ SimpleGraph.Reachable.refl v₁
        · have hxe : e = s(v₁, v₂) := sym2_eq_of_mem_of_mem_of_ne hv₁e hv₂e h12
          exact SimpleGraph.Adj.reachable (by rw [← SimpleGraph.mem_edgeSet, ← hxe]; exact he)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₁ hv₂
      exact hne (hv₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hv₂))
  have hsum_eq : (∑ c : H.ConnectedComponent, Nat.card (H.induce c.supp).edgeSet) + 1 =
      ∑ c : H.ConnectedComponent, Nat.card c.supp := by
    let c₀ := H.connectedComponentMk r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
    obtain ⟨_, hTr, hU⟩ := (isRootedSpanningTUSubgraph_iff G r H).mp hH
    have htree : Nat.card (H.induce c₀.supp).edgeSet + 1 = Nat.card c₀.supp := by
      have ht := hTr.card_edgeFinset
      rw [SimpleGraph.edgeFinset, Set.toFinset_card] at ht
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      convert ht
    have hrest : ∑ c ∈ Finset.univ.erase c₀, Nat.card (H.induce c.supp).edgeSet =
        ∑ c ∈ Finset.univ.erase c₀, Nat.card c.supp := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact ((isOddUnicyclic_iff _).mp (hU c (Finset.mem_erase.mp hc).1)).2.1
    omega
  rw [← hpart_e, ← hpart_v]
  exact hsum_eq

/-- Deleting a degree-`1` leaf `v ≠ r` (and its unique incident edge) from `H` yields the induced
graph `H' = H.induce {x // x ≠ v}`, preserving `IsRootedSpanningTUSubgraph ⊤` and
`numUnicyclicComponents`. -/
lemma leaf_deletion_tu_iff {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {r v : V} (hvr : v ≠ r) (hdeg : H.degree v = 1) :
    let V' := {x : V // x ≠ v}
    let H' : SimpleGraph V' := H.induce {x : V | x ≠ v}
    let r' : V' := ⟨r, hvr.symm⟩
    (IsRootedSpanningTUSubgraph ⊤ r H ↔ IsRootedSpanningTUSubgraph ⊤ r' H') ∧
    numUnicyclicComponents H r = numUnicyclicComponents H' r' := by
  classical
  intro V' H' r'
  obtain ⟨w, hw_uniq⟩ := Finset.card_eq_one.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := v)]; exact hdeg)
  have hvw : H.Adj v w :=
    (SimpleGraph.mem_neighborFinset H v w).mp (hw_uniq ▸ Finset.mem_singleton_self w)
  have hvw_ne : w ≠ v := hvw.ne.symm
  have hleaf_adj : ∀ z : V, H.Adj v z ↔ z = w := fun z ↦ by
    rw [← SimpleGraph.mem_neighborFinset, hw_uniq, Finset.mem_singleton]
  -- Any path in `H` whose endpoints are `≠ v` never visits `v`:
  have hpath_no_v : ∀ {a b : V} (p : H.Walk a b), p.IsPath → a ≠ v → b ≠ v →
      v ∉ p.support := by
    intro a b p hp ha hb hv_mem
    have hidx : ∃ i < p.length, p.getVert i = v ∧ 0 < i := by
      rcases List.mem_iff_getElem.mp hv_mem with ⟨i, hi, hget⟩
      have hlen : p.support.length = p.length + 1 := p.length_support
      have hi_le : i ≤ p.length := by omega
      have hpget : p.getVert i = v := by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi_le]; exact hget
      have hi0 : 0 < i := by
        by_contra h0; have hi_eq : i = 0 := by omega
        subst hi_eq; rw [SimpleGraph.Walk.getVert_zero] at hpget; exact ha hpget
      have hilt : i < p.length := by
        by_contra hge; have hi_eq : i = p.length := by omega
        subst hi_eq; rw [SimpleGraph.Walk.getVert_length] at hpget; exact hb hpget
      exact ⟨i, hilt, hpget, hi0⟩
    rcases hidx with ⟨i, hilt, hvi, hi0⟩
    have hadj1 : H.Adj (p.getVert (i - 1)) v := by
      have := p.adj_getVert_succ (i := i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega), hvi] at this
    have hadj2 : H.Adj v (p.getVert (i + 1)) := by
      rw [← hvi]; exact p.adj_getVert_succ hilt
    have h1 : p.getVert (i - 1) = w := (hleaf_adj _).mp hadj1.symm
    have h2 : p.getVert (i + 1) = w := (hleaf_adj _).mp hadj2
    have hnodup := hp.support_nodup
    have hlen := p.length_support
    have heq_fin : (⟨i - 1, by omega⟩ : Fin p.support.length) = ⟨i + 1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by
        change p.support[i - 1]'(by omega) = p.support[i + 1]'(by omega)
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
        exact h1.trans h2.symm)
    have heq_idx := congrArg Fin.val heq_fin
    dsimp only at heq_idx
    omega
  -- Reachability on `V'` agrees with reachability on `V`:
  have hreach_iff : ∀ a b : V', H'.Reachable a b ↔ H.Reachable a.1 b.1 := by
    intro a b
    constructor
    · rintro ⟨p⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce {x : V | x ≠ v}).toHom⟩
    · intro h
      obtain ⟨p, hp⟩ := h.exists_isPath
      have hno := hpath_no_v p hp a.2 b.2
      exact ⟨p.induce {x : V | x ≠ v} (fun x hx ↦ fun hxv ↦ hno (hxv ▸ hx))⟩
  -- Connected components of `H'` and `H` are in canonical bijection preserving `r`:
  let compEquiv : H'.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.lift (fun a : V' ↦ H.connectedComponentMk a.1)
        (fun a b p _ ↦ SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff a b).mp p.reachable))
      invFun := SimpleGraph.ConnectedComponent.lift
        (fun x : V ↦ if hx : x = v then H'.connectedComponentMk ⟨w, hvw_ne⟩
          else H'.connectedComponentMk ⟨x, hx⟩)
        (fun x y p _ ↦ by
          have hxy : H.Reachable x y := p.reachable
          by_cases hx : x = v <;> by_cases hy : y = v
          · simp [hx, hy]
          · subst hx
            rw [dite_eq_left rfl, dite_eq_right hy]
            exact SimpleGraph.ConnectedComponent.eq.mpr
              ((hreach_iff ⟨w, hvw_ne⟩ ⟨y, hy⟩).mpr (hvw.symm.reachable.trans hxy))
          · subst hy
            rw [dite_eq_right hx, dite_eq_left rfl]
            exact SimpleGraph.ConnectedComponent.eq.mpr
              ((hreach_iff ⟨x, hx⟩ ⟨w, hvw_ne⟩).mpr (hxy.trans hvw.reachable))
          · rw [dite_eq_right hx, dite_eq_right hy]
            exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
      left_inv := fun c ↦ SimpleGraph.ConnectedComponent.ind (fun a ↦ by
        change (if h : a.1 = v then _ else _) = _
        rw [dite_eq_right a.2]) c
      right_inv := fun c ↦ SimpleGraph.ConnectedComponent.ind (fun x ↦ by
        change SimpleGraph.ConnectedComponent.lift _ _ (if h : x = v then _ else _) = _
        by_cases hx : x = v
        · subst hx; rw [dite_eq_left rfl]
          exact SimpleGraph.ConnectedComponent.eq.mpr hvw.symm.reachable
        · rw [dite_eq_right hx, SimpleGraph.ConnectedComponent.lift_mk]) c }
  have hcomp_r : compEquiv (H'.connectedComponentMk r') = H.connectedComponentMk r := rfl
  have hnum_eq : numUnicyclicComponents H r = numUnicyclicComponents H' r' := by
    rw [numUnicyclicComponents_eq_natCard, numUnicyclicComponents_eq_natCard]
    refine Eq.symm <| Nat.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ ⟨compEquiv c, fun heq ↦
          hc (compEquiv.injective (heq.trans hcomp_r.symm))⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨compEquiv.symm c, fun heq ↦
          hc (by rw [← hcomp_r, ← heq, compEquiv.apply_symm_apply])⟩
        left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (compEquiv.symm_apply_apply c)
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (compEquiv.apply_symm_apply c) }
  -- Helper: any cycle in `H` avoids `v` (since `H.degree v = 1`):
  have hcycle_no_v : ∀ {u : V} (p : H.Walk u u), p.IsCycle → v ∉ p.support := by
    intro u p hp hv_mem
    have hrot_u : u ≠ v → False := fun hu ↦ by
      -- Walk around `p` from `u` has `v` at some internal index `0 < i < p.length`:
      rcases List.mem_iff_getElem.mp hv_mem with ⟨i, hi, hget⟩
      have hlen := p.length_support
      have hpget : p.getVert i = v := by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]; exact hget
      have hi0 : 0 < i := by
        by_contra h0; have hi_eq : i = 0 := by omega
        subst hi_eq; rw [SimpleGraph.Walk.getVert_zero] at hpget; exact hu hpget
      have hilt : i < p.length := by
        by_contra hge; have hi_eq : i = p.length := by omega
        subst hi_eq; rw [SimpleGraph.Walk.getVert_length] at hpget; exact hu hpget
      have h1 : p.getVert (i - 1) = w := (hleaf_adj _).mp (by
        have := p.adj_getVert_succ (i := i - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), hpget] at this
        exact this.symm)
      have h2 : p.getVert (i + 1) = w := (hleaf_adj _).mp (by
        rw [← hpget]; exact p.adj_getVert_succ hilt)
      have hlen3 := hp.three_le_length
      have hnodup := hp.support_nodup
      have hp_tail_len : p.support.tail.length = p.length := by
        rw [List.length_tail, hlen]; omega
      by_cases hi1 : i = 1
      · subst hi1
        have h0eq : p.getVert 0 = w := h1
        have h2eq : p.getVert 2 = w := h2
        have hget1 : p.support.tail[1]'(by omega) = w := by
          rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
          exact h2eq
        have hgetL : p.support.tail[p.length - 1]'(by omega) = w := by
          rw [List.getElem_tail]
          have hsub : p.length - 1 + 1 = p.length := by omega
          have hlen_w : p.getVert p.length = w :=
            (SimpleGraph.Walk.getVert_length p).trans
              ((SimpleGraph.Walk.getVert_zero p).symm.trans h0eq)
          simpa [hsub] using
            (SimpleGraph.Walk.getVert_eq_support_getElem p le_rfl).symm.trans hlen_w
        have hfin : (⟨1, by omega⟩ : Fin p.support.tail.length) = ⟨p.length - 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (hget1.trans hgetL.symm)
        have heq := congrArg Fin.val hfin; dsimp only at heq; omega
      · have hgetA : p.support.tail[i - 2]'(by omega) = w := by
          rw [List.getElem_tail]
          have hsub : i - 2 + 1 = i - 1 := by omega
          simpa [hsub] using
            (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm.trans h1
        have hgetB : p.support.tail[i]'(by omega) = w := by
          rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
          exact h2
        have hfin : (⟨i - 2, by omega⟩ : Fin p.support.tail.length) = ⟨i, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (hgetA.trans hgetB.symm)
        have heq := congrArg Fin.val hfin; dsimp only at heq; omega
    by_cases hu : u = v
    · subst hu
      have hlen := p.length_support
      have hlen3 := hp.three_le_length
      have hp_tail_len : p.support.tail.length = p.length := by
        rw [List.length_tail, hlen]; omega
      have h1 : p.getVert 1 = w := (hleaf_adj _).mp (by
        have := p.adj_getVert_succ (i := 0) (by omega); simpa using this)
      have h2 : p.getVert (p.length - 1) = w := (hleaf_adj _).mp (by
        have := p.adj_getVert_succ (i := p.length - 1) (by omega)
        rw [show p.length - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at this
        exact this.symm)
      have hgetA : p.support.tail[0]'(by omega) = w := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]; exact h1
      have hgetB : p.support.tail[p.length - 2]'(by omega) = w := by
        rw [List.getElem_tail]
        have hsub : p.length - 2 + 1 = p.length - 1 := by omega
        simpa [hsub] using (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm.trans h2
      have hfin : (⟨0, by omega⟩ : Fin p.support.tail.length) = ⟨p.length - 2, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hp.support_nodup) (hgetA.trans hgetB.symm)
      have heq := congrArg Fin.val hfin; dsimp only at heq; omega
    · exact hrot_u hu
  -- Compare `H'.induce c'.supp` and `H.induce (compEquiv c').supp` for each component `c'`:
  have hcomp_supp : ∀ (c' : H'.ConnectedComponent) (a : V'),
      a ∈ c'.supp ↔ a.1 ∈ (compEquiv c').supp := by
    intro c' a
    refine SimpleGraph.ConnectedComponent.ind (fun b ↦ ?_) c'
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, compEquiv, Equiv.coe_fn_mk,
      SimpleGraph.ConnectedComponent.lift_mk, SimpleGraph.ConnectedComponent.eq]
    exact hreach_iff a b
  have hcomp_tree_iff : ∀ c' : H'.ConnectedComponent,
      (H.induce (compEquiv c').supp).IsTree ↔ (H'.induce c'.supp).IsTree := by
    intro c'
    have hconn1 : (H.induce (compEquiv c').supp).Connected :=
      connected_induce_supp (compEquiv c')
    have hconn2 : (H'.induce c'.supp).Connected :=
      connected_induce_supp c'
    constructor
    · intro hT
      refine ⟨hconn2, fun u p hp ↦ ?_⟩
      let f : H'.induce c'.supp →g H.induce (compEquiv c').supp :=
        { toFun := fun x ↦ ⟨x.1.1, (hcomp_supp c' x.1).mp x.2⟩
          map_rel' := fun h ↦ h }
      have hf_inj : Function.Injective f := fun a b hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : (compEquiv c').supp ↦ x.1) hab))
      exact hT.isAcyclic (p.map f) (hp.map hf_inj)
    · intro hT
      refine ⟨hconn1, fun u p hp ↦ ?_⟩
      let g : H.induce (compEquiv c').supp →g H :=
        (SimpleGraph.Embedding.induce (compEquiv c').supp).toHom
      have hg_inj : Function.Injective g := Subtype.val_injective
      have hno : v ∉ (p.map g).support := hcycle_no_v (p.map g) (hp.map hg_inj)
      have hcyc' : (p.map g).IsCycle := hp.map hg_inj
      have hq1_mem : ∀ x ∈ (p.map g).support, x ≠ v := fun x hx hxv ↦ hno (hxv ▸ hx)
      let q1 := (p.map g).induce {x : V | x ≠ v} hq1_mem
      have hq1_cyc : q1.IsCycle := (isCycle_induce (p.map g) {x : V | x ≠ v} hq1_mem hcyc').1
      have hq1_supp := (walk_induce_props (p.map g) {x : V | x ≠ v} hq1_mem).2.1
      have hq1_in : ∀ x ∈ q1.support, x ∈ c'.supp := fun x hx ↦ by
        rw [hcomp_supp c' x]
        have hmem : x.1 ∈ (p.map g).support := by
          rw [← hq1_supp]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        rw [SimpleGraph.Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
        exact hy ▸ y.2
      let q2 := q1.induce c'.supp hq1_in
      have hq2_cyc : q2.IsCycle := (isCycle_induce q1 c'.supp hq1_in hq1_cyc).1
      exact hT.isAcyclic q2 hq2_cyc
  have hcomp_unicyclic_iff : ∀ c' : H'.ConnectedComponent,
      IsOddUnicyclic (H.induce (compEquiv c').supp) ↔ IsOddUnicyclic (H'.induce c'.supp) := by
    intro c'
    have hconn1 : (H.induce (compEquiv c').supp).Connected :=
      connected_induce_supp (compEquiv c')
    have hconn2 : (H'.induce c'.supp).Connected :=
      connected_induce_supp c'
    -- Compare `|E|` and `|V|` on `c'` vs `compEquiv c'`:
    have hv_iff : v ∈ (compEquiv c').supp ↔ c' = H'.connectedComponentMk ⟨w, hvw_ne⟩ := by
      constructor
      · intro hv_mem
        apply compEquiv.injective
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv_mem
        exact hv_mem.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable)
      · rintro rfl
        exact SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable
    have hcard_eq :
        (Nat.card (H.induce (compEquiv c').supp).edgeSet = Nat.card (compEquiv c').supp) ↔
        (Nat.card (H'.induce c'.supp).edgeSet = Nat.card c'.supp) := by
      -- Map vertices of `c'.supp` injectively into `(compEquiv c').supp`:
      have hV_rel : Nat.card (compEquiv c').supp =
          Nat.card c'.supp + if v ∈ (compEquiv c').supp then 1 else 0 := by
        by_cases hv_in : v ∈ (compEquiv c').supp
        · rw [ite_eq_left hv_in]
          let eqv : (compEquiv c').supp ≃ Option c'.supp :=
            { toFun := fun ⟨x, hx⟩ ↦
                if h : x = v then none else some ⟨⟨x, h⟩, (hcomp_supp c' ⟨x, h⟩).mpr hx⟩
              invFun := fun o ↦ match o with
                | none => ⟨v, hv_in⟩
                | some ⟨⟨x, _⟩, hx⟩ => ⟨x, (hcomp_supp c' _).mp hx⟩
              left_inv := fun ⟨x, hx⟩ ↦ by
                by_cases h : x = v
                · subst h; simp
                · simp [h]
              right_inv := fun o ↦ by
                cases o with
                | none => simp
                | some a =>
                  change (if h : a.1.1 = v then none else some _) = some a
                  rw [dite_eq_right a.1.2] }
          rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_option,
            ← Nat.card_eq_fintype_card]
        · rw [ite_eq_right hv_in, add_zero]
          let eqv : (compEquiv c').supp ≃ c'.supp :=
            { toFun := fun ⟨x, hx⟩ ↦
                ⟨⟨x, fun h ↦ hv_in (h ▸ hx)⟩, (hcomp_supp c' _).mpr hx⟩
              invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, (hcomp_supp c' _).mp hx⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact Nat.card_congr eqv
      have hE_rel : Nat.card (H.induce (compEquiv c').supp).edgeSet =
          Nat.card (H'.induce c'.supp).edgeSet + if v ∈ (compEquiv c').supp then 1 else 0 := by
        -- Compare edge sets directly: edges of `H.induce (compEquiv c').supp` are those of
        -- `H'.induce c'.supp` plus the single edge `s(v, w)` iff `v ∈ (compEquiv c').supp`!
        let f_edge : (H'.induce c'.supp).edgeSet → (H.induce (compEquiv c').supp).edgeSet :=
          fun ⟨e, he⟩ ↦ ⟨Sym2.map (fun x : c'.supp ↦ (⟨x.1.1, (hcomp_supp c' x.1).mp x.2⟩ :
            (compEquiv c').supp)) e, by
            induction e using Sym2.ind with | _ a b => exact he⟩
        have hf_inj : Function.Injective f_edge := by
          intro ⟨e₁, _⟩ ⟨e₂, _⟩ h
          apply Subtype.ext
          have h' : Sym2.map (fun x : c'.supp ↦ (⟨x.1.1, (hcomp_supp c' x.1).mp x.2⟩ :
              (compEquiv c').supp)) e₁ =
              Sym2.map (fun x : c'.supp ↦ (⟨x.1.1, (hcomp_supp c' x.1).mp x.2⟩ :
                (compEquiv c').supp)) e₂ := congrArg Subtype.val h
          exact Sym2.map.injective (f := fun x : c'.supp ↦
            (⟨x.1.1, (hcomp_supp c' x.1).mp x.2⟩ : (compEquiv c').supp))
            (fun a b hab ↦ Subtype.ext (Subtype.ext
              (congrArg (fun z : (compEquiv c').supp ↦ z.1) hab))) h'
        by_cases hv_in : v ∈ (compEquiv c').supp
        · rw [ite_eq_left hv_in]
          have hw_in : w ∈ (compEquiv c').supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv_in ⊢
            exact (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable).symm.trans hv_in
          let e0 : (H.induce (compEquiv c').supp).edgeSet :=
            ⟨s(⟨v, hv_in⟩, ⟨w, hw_in⟩), hvw⟩
          let eqv : (H.induce (compEquiv c').supp).edgeSet ≃
              Option (H'.induce c'.supp).edgeSet :=
            { toFun := fun ⟨e, he⟩ ↦
                if h : ⟨e, he⟩ = e0 then none
                else
                  have hnov : ∀ x ∈ e, x.1 ≠ v := by
                    intro x hx hxv
                    induction e using Sym2.ind with
                    | _ a b =>
                      have hadj : H.Adj a.1 b.1 := he
                      rcases Sym2.mem_iff.mp hx with hxa | hxb
                      · subst hxa
                        have hb : b.1 = w := (hleaf_adj b.1).mp (hxv ▸ hadj)
                        exact h (Subtype.ext (by
                          change s(x, b) = s(⟨v, hv_in⟩, ⟨w, hw_in⟩)
                          have ha' : x = ⟨v, hv_in⟩ := Subtype.ext hxv
                          have hb' : b = ⟨w, hw_in⟩ := Subtype.ext hb
                          rw [ha', hb']))
                      · subst hxb
                        have ha : a.1 = w := (hleaf_adj a.1).mp (hxv ▸ hadj.symm)
                        exact h (Subtype.ext (by
                          change s(a, x) = s(⟨v, hv_in⟩, ⟨w, hw_in⟩)
                          have ha' : a = ⟨w, hw_in⟩ := Subtype.ext ha
                          have hb' : x = ⟨v, hv_in⟩ := Subtype.ext hxv
                          rw [ha', hb', Sym2.eq_swap]))
                  some ⟨Sym2.pmap (fun x hx ↦ ⟨⟨x.1, hx⟩, (hcomp_supp c' ⟨x.1, hx⟩).mpr x.2⟩)
                    e hnov, by induction e using Sym2.ind with | _ a b => exact he⟩
              invFun := fun o ↦ match o with | none => e0 | some y => f_edge y
              left_inv := fun ⟨e, he⟩ ↦ by
                by_cases h : ⟨e, he⟩ = e0
                · simp [h]
                · simp only [h, ↓reduceDIte]
                  apply Subtype.ext
                  induction e using Sym2.ind with | _ a b => rfl
              right_inv := fun o ↦ by
                cases o with
                | none => simp
                | some x =>
                  rcases x with ⟨e, he⟩
                  have hne : f_edge ⟨e, he⟩ ≠ e0 := by
                    intro heq
                    have hv_mem : (⟨v, hv_in⟩ : (compEquiv c').supp) ∈ (f_edge ⟨e, he⟩).1 := by
                      rw [heq]; exact Sym2.mem_mk_left _ _
                    induction e using Sym2.ind with
                    | _ a b =>
                      rcases Sym2.mem_iff.mp hv_mem with h1 | h2
                      · exact a.1.2 (congrArg Subtype.val h1).symm
                      · exact b.1.2 (congrArg Subtype.val h2).symm
                  simp only [hne, ↓reduceDIte]
                  apply congrArg some
                  apply Subtype.ext
                  induction e using Sym2.ind with | _ a b => rfl }
          rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_option,
            ← Nat.card_eq_fintype_card]
        · rw [ite_eq_right hv_in, add_zero]
          let eqv : (H.induce (compEquiv c').supp).edgeSet ≃ (H'.induce c'.supp).edgeSet :=
            { toFun := fun ⟨e, he⟩ ↦
                ⟨Sym2.pmap (fun x _ ↦ ⟨⟨x.1, fun h ↦ hv_in (h ▸ x.2)⟩,
                  (hcomp_supp c' _).mpr x.2⟩) e (fun _ _ ↦ trivial),
                  by induction e using Sym2.ind with | _ a b => exact he⟩
              invFun := f_edge
              left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| by
                induction e using Sym2.ind with | _ a b => rfl
              right_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| by
                induction e using Sym2.ind with | _ a b => rfl }
          exact Nat.card_congr eqv
      omega
    have hodd_cyc_iff :
        (∃ (u : (compEquiv c').supp) (p : (H.induce (compEquiv c').supp).Walk u u),
          p.IsCycle ∧ Odd p.length) ↔
        (∃ (u : c'.supp) (p : (H'.induce c'.supp).Walk u u), p.IsCycle ∧ Odd p.length) := by
      constructor
      · rintro ⟨u, p, hp, hodd⟩
        let g : H.induce (compEquiv c').supp →g H :=
          (SimpleGraph.Embedding.induce (compEquiv c').supp).toHom
        have hcyc' : (p.map g).IsCycle := hp.map Subtype.val_injective
        have hno : v ∉ (p.map g).support := hcycle_no_v (p.map g) hcyc'
        have hu_ne : u.1 ≠ v := fun h ↦ hno (h ▸ SimpleGraph.Walk.start_mem_support (p.map g))
        have hq1_mem : ∀ x ∈ (p.map g).support, x ≠ v := fun x hx hxv ↦ hno (hxv ▸ hx)
        let q1 := (p.map g).induce {x : V | x ≠ v} hq1_mem
        obtain ⟨hq1_cyc, hq1_len⟩ := isCycle_induce (p.map g) {x : V | x ≠ v} hq1_mem hcyc'
        have hq1_supp := (walk_induce_props (p.map g) {x : V | x ≠ v} hq1_mem).2.1
        have hq1_in : ∀ x ∈ q1.support, x ∈ c'.supp := fun x hx ↦ by
          rw [hcomp_supp c' x]
          have hmem : x.1 ∈ (p.map g).support := by
            rw [← hq1_supp]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
          rw [SimpleGraph.Walk.support_map] at hmem
          rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
          exact hy ▸ y.2
        let q2 := q1.induce c'.supp hq1_in
        obtain ⟨hq2_cyc, hq2_len⟩ := isCycle_induce q1 c'.supp hq1_in hq1_cyc
        have hlen : q2.length = p.length := by
          rw [hq2_len, hq1_len, SimpleGraph.Walk.length_map]
        exact ⟨_, q2, hq2_cyc, hlen ▸ hodd⟩
      · rintro ⟨u, p, hp, hodd⟩
        let f : H'.induce c'.supp →g H.induce (compEquiv c').supp :=
          { toFun := fun x ↦ ⟨x.1.1, (hcomp_supp c' x.1).mp x.2⟩
            map_rel' := fun h ↦ h }
        have hf_inj : Function.Injective f := fun a b hab ↦
          Subtype.ext (Subtype.ext (congrArg (fun x : (compEquiv c').supp ↦ x.1) hab))
        exact ⟨f u, p.map f, hp.map hf_inj, by simpa using hodd⟩
    simp only [isOddUnicyclic_iff, hconn1, hconn2, true_and, hcard_eq, hodd_cyc_iff]
  refine ⟨?_, hnum_eq⟩
  simp only [isRootedSpanningTUSubgraph_iff, le_top, true_and]
  constructor
  · rintro ⟨hTr, hU⟩
    refine ⟨(hcomp_tree_iff (H'.connectedComponentMk r')).mp hTr, fun c' hc' ↦ ?_⟩
    have hc : compEquiv c' ≠ H.connectedComponentMk r := fun heq ↦
      hc' (compEquiv.injective (heq.trans hcomp_r.symm))
    exact (hcomp_unicyclic_iff c').mp (hU (compEquiv c') hc)
  · rintro ⟨hTr', hU'⟩
    refine ⟨(hcomp_tree_iff (H'.connectedComponentMk r')).mpr hTr', fun c hc ↦ ?_⟩
    have hc' : compEquiv.symm c ≠ H'.connectedComponentMk r' := fun heq ↦
      hc (by rw [← hcomp_r, ← heq, compEquiv.apply_symm_apply])
    have h1 := (hcomp_unicyclic_iff (compEquiv.symm c)).mpr (hU' (compEquiv.symm c) hc')
    rwa [compEquiv.apply_symm_apply] at h1

/-- Structural theorem for a 2-regular connected component `c` of a finite simple graph `H`:
there exists `k ≥ 3` and a bijection `e : Fin k ≃ c.supp` sending `H.induce c.supp` to the
`k`-cycle (`i` adjacent to `(i + 1) % k` and `(i + k - 1) % k`), so that
`IsOddUnicyclic (H.induce c.supp) ↔ Odd k`. -/
lemma two_regular_component_cycle {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.ConnectedComponent)
    (hreg : ∀ v ∈ c.supp, H.degree v = 2) :
    ∃ (k : ℕ) (_ : 3 ≤ k) (e : Fin k ≃ c.supp),
      (∀ (i : Fin k), H.Adj (e i).1 (e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1) ∧
      (∀ (i j : Fin k), H.Adj (e i).1 (e j).1 ↔
        (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1) ∧
      (IsOddUnicyclic (H.induce c.supp) ↔ Odd k) := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∈ c.supp :=
    SimpleGraph.ConnectedComponent.ind (fun v ↦ ⟨v, rfl⟩) c
  have hdeg0 : H.degree v₀ = 2 := hreg v₀ hv₀
  have hne0 : (H.neighborFinset v₀).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg0]; omega)
  obtain ⟨v₁, hv₁_mem⟩ := hne0
  have hv01 : H.Adj v₀ v₁ := (SimpleGraph.mem_neighborFinset H v₀ v₁).mp hv₁_mem
  have hv₁ : v₁ ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₀ ⊢
    exact (SimpleGraph.ConnectedComponent.eq.mpr hv01.reachable).symm.trans hv₀
  -- Deterministic next-neighbor step on 2-regular vertices:
  let nextStep (prev u : V) : V :=
    if h : ∃ w, H.Adj u w ∧ w ≠ prev then Classical.choose h else u
  have hnext_spec : ∀ {prev u : V}, u ∈ c.supp → H.Adj prev u →
      H.Adj u (nextStep prev u) ∧ nextStep prev u ≠ prev ∧
      (∀ w, H.Adj u w → w ≠ prev → w = nextStep prev u) := by
    intro prev u hu hpu
    have hcard2 : (H.neighborFinset u).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg u hu
    have hprev_in : prev ∈ H.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset H u prev).mpr hpu.symm
    have herase1 : ((H.neighborFinset u).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hprev_in, hcard2]
    obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp herase1
    have hex : ∃ w, H.Adj u w ∧ w ≠ prev := by
      have hm : w₀ ∈ (H.neighborFinset u).erase prev := hw₀ ▸ Finset.mem_singleton_self w₀
      exact ⟨w₀, (SimpleGraph.mem_neighborFinset H u w₀).mp (Finset.mem_erase.mp hm).2,
        (Finset.mem_erase.mp hm).1⟩
    have hspec := Classical.choose_spec hex
    have hval : nextStep prev u = Classical.choose hex := dite_eq_left hex
    refine ⟨hval ▸ hspec.1, hval ▸ hspec.2, fun w huw hwne ↦ ?_⟩
    have hm1 : w ∈ (H.neighborFinset u).erase prev :=
      Finset.mem_erase.mpr ⟨hwne, (SimpleGraph.mem_neighborFinset H u w).mpr huw⟩
    have hm2 : nextStep prev u ∈ (H.neighborFinset u).erase prev :=
      Finset.mem_erase.mpr ⟨hval ▸ hspec.2,
        (SimpleGraph.mem_neighborFinset H u _).mpr (hval ▸ hspec.1)⟩
    rw [hw₀, Finset.mem_singleton] at hm1 hm2
    exact hm1.trans hm2.symm
  -- Sequence of consecutive directed edges `seq t = (v_t, v_{t+1})`:
  let seq : ℕ → V × V := Nat.rec (v₀, v₁) (fun _ p ↦ (p.2, nextStep p.1 p.2))
  let vert (t : ℕ) : V := (seq t).1
  have hseq_prop : ∀ t : ℕ, vert t ∈ c.supp ∧ (seq t).2 ∈ c.supp ∧ H.Adj (vert t) (seq t).2 := by
    intro t
    induction t with
    | zero => exact ⟨hv₀, hv₁, hv01⟩
    | succ t ih =>
      obtain ⟨_, hb, hab⟩ := ih
      have hn := hnext_spec hb hab
      refine ⟨hb, ?_, hn.1⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hn.1.reachable).symm.trans hb
  have hvert_succ : ∀ t : ℕ, vert (t + 1) = (seq t).2 := fun _ ↦ rfl
  have hvert_adj : ∀ t : ℕ, H.Adj (vert t) (vert (t + 1)) := fun t ↦ (hseq_prop t).2.2
  have hvert_in : ∀ t : ℕ, vert t ∈ c.supp := fun t ↦ (hseq_prop t).1
  have hvert_step : ∀ t : ℕ, vert (t + 2) = nextStep (vert t) (vert (t + 1)) := fun _ ↦ rfl
  have hvert_ne2 : ∀ t : ℕ, vert (t + 2) ≠ vert t := fun t ↦
    (hnext_spec (hvert_in (t + 1)) (hvert_adj t)).2.1
  have hseq_inj_step : ∀ {i j : ℕ}, seq (i + 1) = seq (j + 1) → seq i = seq j := by
    intro i j heq
    have h2 : (seq i).2 = (seq j).2 := congrArg Prod.fst heq
    have hnext : nextStep (seq i).1 (seq i).2 = nextStep (seq j).1 (seq j).2 :=
      congrArg Prod.snd heq
    have h1 : (seq i).1 = (seq j).1 := by
      have hi := hnext_spec (hseq_prop i).2.1 (hseq_prop i).2.2
      have hj := hnext_spec (hseq_prop j).2.1 (hseq_prop j).2.2
      have huniq := (hnext_spec (hseq_prop i).2.1 hi.1.symm).2.2
      have hA : (seq i).1 = nextStep (nextStep (seq i).1 (seq i).2) (seq i).2 :=
        huniq (seq i).1 (hseq_prop i).2.2.symm (Ne.symm hi.2.1)
      have hB : (seq j).1 = nextStep (nextStep (seq i).1 (seq i).2) (seq i).2 := by
        apply huniq
        · rw [h2]; exact (hseq_prop j).2.2.symm
        · intro heq; exact hj.2.1 (hnext.symm.trans heq.symm)
      exact hA.trans hB.symm
    exact Prod.ext h1 h2
  have hseq_shift_back : ∀ d i j : ℕ, seq (i + d) = seq (j + d) → seq i = seq j := by
    intro d
    induction d with
    | zero => intro i j h; simpa using h
    | succ d ih => intro i j h; exact ih i j (hseq_inj_step h)
  -- Since `V × V` is finite, `seq` is periodic, so `∃ d > 0, vert d = vert 0`:
  have hex_ret : ∃ d : ℕ, 0 < d ∧ vert d = vert 0 := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : seq (j - i) = seq 0 := by
        have := hseq_shift_back i (j - i) 0
          (by rw [Nat.sub_add_cancel (le_of_lt hlt), zero_add]; exact heq.symm)
        exact this
      exact ⟨j - i, by omega, congrArg Prod.fst h0⟩
    · have h0 : seq (i - j) = seq 0 := by
        have := hseq_shift_back j (i - j) 0
          (by rw [Nat.sub_add_cancel (le_of_lt hgt), zero_add]; exact heq)
        exact this
      exact ⟨i - j, by omega, congrArg Prod.fst h0⟩
  set k : ℕ := Nat.find hex_ret
  have hk_spec : 0 < k ∧ vert k = vert 0 := Nat.find_spec hex_ret
  have hk_min : ∀ d : ℕ, 0 < d → d < k → vert d ≠ vert 0 := fun d hd hdk heq ↦
    Nat.find_min hex_ret hdk ⟨hd, heq⟩
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with h1 | h2
    · have hk2 := hk_spec.2; rw [h1] at hk2; exact (hvert_adj 0).ne.symm hk2
    · have hk2 := hk_spec.2; rw [h2] at hk2; exact hvert_ne2 0 hk2
  -- Key: `vert 0, ..., vert (k - 1)` are pairwise distinct!
  have hvert_inj : ∀ {i j : ℕ}, i < k → j < k → vert i = vert j → i = j := by
    intro i j hi hj heq
    by_contra hne
    suffices haux : ∀ {a b : ℕ}, a < b → b < k → vert a = vert b → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux hlt hj heq
      · exact haux hgt hi heq.symm
    intro a b hab hbk hveq
    by_cases ha0 : a = 0
    · subst ha0; exact hk_min b hab hbk hveq.symm
    · have hadj_b : H.Adj (vert a) (vert (b - 1)) := by
        have := (hvert_adj (b - 1)).symm
        rw [Nat.sub_add_cancel (by omega)] at this
        rwa [hveq]
      have ha_adj1 : H.Adj (vert a) (vert (a - 1)) := by
        have := (hvert_adj (a - 1)).symm
        rwa [Nat.sub_add_cancel (by omega)] at this
      have ha_adj2 : H.Adj (vert a) (vert (a + 1)) := hvert_adj a
      have ha_ne12 : vert (a + 1) ≠ vert (a - 1) := by
        have := hvert_ne2 (a - 1)
        rwa [show a - 1 + 2 = a + 1 by omega] at this
      have huniq := (hnext_spec (hvert_in a) (by
        have := hvert_adj (a - 1); rwa [Nat.sub_add_cancel (by omega)] at this)).2.2
      have hnext_eq : nextStep (vert (a - 1)) (vert a) = vert (a + 1) := by
        have := hvert_step (a - 1)
        rw [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega] at this
        exact this.symm
      by_cases hcase : vert (b - 1) = vert (a - 1)
      · have hseq_eq : seq (b - 1) = seq (a - 1) := by
          apply Prod.ext hcase
          change vert (b - 1 + 1) = vert (a - 1 + 1)
          rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
          exact hveq.symm
        have h0 := hseq_shift_back (a - 1) (b - a) 0 (by
          rw [show b - a + (a - 1) = b - 1 by omega, zero_add]; exact hseq_eq)
        exact hk_min (b - a) (by omega) (by omega) (congrArg Prod.fst h0)
      · have hcase2 : vert (b - 1) = vert (a + 1) :=
          (huniq (vert (b - 1)) hadj_b hcase).trans hnext_eq
        -- Show by induction on `d` that `vert (b - d) = vert (a + d)` for all `d ≤ b - a`:
        have hmirror : ∀ d : ℕ, d ≤ b - a → vert (b - d) = vert (a + d) := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro hd
            match d with
            | 0 => simpa using hveq.symm
            | 1 => exact hcase2
            | d' + 2 =>
              have hprev := ihd (d' + 1) (by omega) (by omega)
              have hprev2 := ihd d' (by omega) (by omega)
              have hstep_b : H.Adj (vert (b - (d' + 1))) (vert (b - (d' + 2))) := by
                have := (hvert_adj (b - (d' + 2))).symm
                rwa [show b - (d' + 2) + 1 = b - (d' + 1) by omega] at this
              have hne_b : vert (b - (d' + 2)) ≠ vert (b - d') := by
                have := (hvert_ne2 (b - (d' + 2))).symm
                rwa [show b - (d' + 2) + 2 = b - d' by omega] at this
              rw [hprev] at hstep_b
              rw [hprev2] at hne_b
              have hu := (hnext_spec (hvert_in (a + d' + 1)) (hvert_adj (a + d'))).2.2
              have h1 := hu (vert (b - (d' + 2))) hstep_b hne_b
              have h2 := hvert_step (a + d')
              exact h1.trans (by simpa [Nat.add_assoc] using h2.symm)
        let m := (b - a) / 2
        by_cases heven : b - a = 2 * m
        · have h1 := hmirror (m - 1) (by omega)
          have hne_mid := hvert_ne2 (a + m - 1)
          have hL : b - (m - 1) = a + m - 1 + 2 := by omega
          have hR : a + (m - 1) = a + m - 1 := by omega
          rw [hL, hR] at h1
          exact hne_mid h1
        · have h1 := hmirror m (by omega)
          have hL : b - m = a + m + 1 := by omega
          rw [hL] at h1
          exact (hvert_adj (a + m)).ne.symm h1
  -- Show `{vert 0, ..., vert (k - 1)}` is closed under `H.Adj`:
  have hclosed : ∀ (i : Fin k) (w : V), H.Adj (vert i.1) w →
      w = vert ((i.1 + 1) % k) ∨ w = vert ((i.1 + k - 1) % k) := by
    intro i w hadj
    by_cases hi0 : i.1 = 0
    · rw [hi0] at hadj ⊢
      have h1 : H.Adj (vert 0) (vert 1) := hvert_adj 0
      have h2 : H.Adj (vert 0) (vert (k - 1)) := by
        rw [← hk_spec.2]; have := (hvert_adj (k - 1)).symm
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hne12 : vert 1 ≠ vert (k - 1) := fun heq ↦ by
        have := hvert_inj (i := 1) (j := k - 1) (by omega) (by omega) heq; omega
      have hcard2 : (H.neighborFinset (vert 0)).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg _ (hvert_in 0)
      have hsub : ({vert 1, vert (k - 1)} : Finset V) ⊆ H.neighborFinset (vert 0) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset H _ _).mpr h1
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset H _ _).mpr h2
      have heq_nb : ({vert 1, vert (k - 1)} : Finset V) = H.neighborFinset (vert 0) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12, hcard2])
      have hw_mem : w ∈ ({vert 1, vert (k - 1)} : Finset V) :=
        heq_nb ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr hadj
      rcases Finset.mem_insert.mp hw_mem with rfl | hw'
      · left; have hk1 : 1 < k := by omega
        rw [zero_add, Nat.mod_eq_of_lt hk1]
        rfl
      · right; rw [Finset.mem_singleton.mp hw', zero_add, Nat.mod_eq_of_lt (by omega)]
    · have hi_pos : 1 ≤ i.1 := by omega
      have h1 : H.Adj (vert i.1) (vert (i.1 - 1)) := by
        have := (hvert_adj (i.1 - 1)).symm
        rwa [Nat.sub_add_cancel hi_pos] at this
      have h2 : H.Adj (vert i.1) (vert (i.1 + 1)) := hvert_adj i.1
      have hne12 : vert (i.1 + 1) ≠ vert (i.1 - 1) := by
        have := hvert_ne2 (i.1 - 1)
        rwa [show i.1 - 1 + 2 = i.1 + 1 by omega] at this
      have hcard2 : (H.neighborFinset (vert i.1)).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg _ (hvert_in i.1)
      have hsub : ({vert (i.1 + 1), vert (i.1 - 1)} : Finset V) ⊆ H.neighborFinset (vert i.1) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset H _ _).mpr h2
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset H _ _).mpr h1
      have heq_nb : ({vert (i.1 + 1), vert (i.1 - 1)} : Finset V) = H.neighborFinset (vert i.1) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12, hcard2])
      have hw_mem : w ∈ ({vert (i.1 + 1), vert (i.1 - 1)} : Finset V) :=
        heq_nb ▸ (SimpleGraph.mem_neighborFinset H _ _).mpr hadj
      have hmod_prev : (i.1 + k - 1) % k = i.1 - 1 := by
        rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rcases Finset.mem_insert.mp hw_mem with rfl | hw'
      · left
        by_cases hlast : i.1 + 1 = k
        · rw [hlast, Nat.mod_self, hk_spec.2]
        · rw [Nat.mod_eq_of_lt (by omega)]
      · right; rw [Finset.mem_singleton.mp hw', hmod_prev]
  -- Every vertex in `c.supp` equals `vert i` for some `i : Fin k`:
  have hsurj : ∀ u ∈ c.supp, ∃ i : Fin k, vert i.1 = u := by
    intro u hu
    have hreach : H.Reachable (vert 0) u :=
      SimpleGraph.ConnectedComponent.eq.mp (hv₀.trans hu.symm)
    obtain ⟨p⟩ := hreach
    suffices hwalk : ∀ {a b : V} (q : H.Walk a b), (∃ i : Fin k, vert i.1 = a) →
        ∃ j : Fin k, vert j.1 = b from hwalk p ⟨⟨0, by omega⟩, rfl⟩
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      rintro ⟨i, rfl⟩
      rcases hclosed i y hxy with rfl | rfl
      · exact ih ⟨⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, rfl⟩
      · exact ih ⟨⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩, rfl⟩
  let e : Fin k ≃ c.supp :=
    Equiv.ofBijective (fun i : Fin k ↦ (⟨vert i.1, hvert_in i.1⟩ : c.supp))
      ⟨fun i j hij ↦ Fin.ext (hvert_inj i.2 j.2 (congrArg Subtype.val hij)),
        fun ⟨u, hu⟩ ↦ by obtain ⟨i, hi⟩ := hsurj u hu; exact ⟨i, Subtype.ext hi⟩⟩
  have hadj_step : ∀ i : Fin k,
      H.Adj (e i).1 (e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := by
    intro i
    change H.Adj (vert i.1) (vert ((i.1 + 1) % k))
    by_cases hlast : i.1 + 1 = k
    · have h1 : vert ((i.1 + 1) % k) = vert (i.1 + 1) := by
        rw [hlast, Nat.mod_self, hk_spec.2]
      rw [h1]; exact hvert_adj i.1
    · rw [Nat.mod_eq_of_lt (by omega)]; exact hvert_adj i.1
  have hadj_iff : ∀ i j : Fin k, H.Adj (e i).1 (e j).1 ↔
      (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1 := by
    intro i j
    constructor
    · intro hadj
      rcases hclosed i (e j).1 hadj with h1 | h2
      · left; exact (hvert_inj j.2 (Nat.mod_lt _ (by omega)) h1).symm
      · right
        have hj := hvert_inj j.2 (Nat.mod_lt _ (by omega)) h2
        have hi_lt := i.2; have hj_lt := j.2
        by_cases hi0 : i.1 = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hj
          rw [hj, show k - 1 + 1 = k by omega, Nat.mod_self, hi0]
        · have : (i.1 + k - 1) % k = i.1 - 1 := by
            rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this] at hj
          rw [hj, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi_lt]
    · rintro (h1 | h2)
      · have heq : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext h1
        rw [← heq]; exact hadj_step i
      · have heq : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext h2
        rw [← heq]; exact (hadj_step j).symm
  -- Edge count `|E(H.induce c.supp)| = k = |c.supp|`:
  have hcard_E : Nat.card (H.induce c.supp).edgeSet = Nat.card c.supp := by
    have hex_edge : ∀ y : (H.induce c.supp).edgeSet,
        ∃ i : Fin k, s(e i, e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = y.1 := by
      rintro ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ a b =>
        obtain ⟨i, rfl⟩ := e.surjective a
        obtain ⟨j, rfl⟩ := e.surjective b
        rcases (hadj_iff i j).mp hx with h1 | h2
        · exact ⟨i, by
            have h' : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext h1
            rw [h']⟩
        · exact ⟨j, by
            have h' : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext h2
            rw [h', Sym2.eq_swap]⟩
    let eE : Fin k ≃ (H.induce c.supp).edgeSet :=
      { toFun := fun i ↦ ⟨s(e i, e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩), hadj_step i⟩
        invFun := fun y ↦ Classical.choose (hex_edge y)
        left_inv := fun i ↦ by
          dsimp only
          have hsym := Classical.choose_spec
            (hex_edge ⟨s(e i, e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩), hadj_step i⟩)
          set a := Classical.choose
            (hex_edge ⟨s(e i, e ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩), hadj_step i⟩)
          change a = i
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact e.injective h1
          · have h1' := congrArg Fin.val (e.injective h1)
            have h2' := congrArg Fin.val (e.injective h2)
            dsimp only at h1' h2'
            have ha := a.2; have hi := i.2
            -- `a = (i + 1) % k` and `(a + 1) % k = i` forces `(i + 2) % k = i`, impossible!
            have hmod2 : (i.1 + 2) % k = i.1 := by
              calc (i.1 + 2) % k = (i.1 + 1 + 1) % k := rfl
                _ = ((i.1 + 1) % k + 1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
                _ = (a.1 + 1) % k := by rw [← h1']
                _ = i.1 := h2'
            by_cases hlt : i.1 + 2 < k
            · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
            · rw [show i.1 + 2 = (i.1 + 2 - k) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hmod2; omega
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hex_edge y)) }
    rw [← Nat.card_congr eE, ← Nat.card_congr e]
  -- Every cycle in `H.induce c.supp` has length `k`, and there exists a cycle of length `k`:
  have hodd_iff : IsOddUnicyclic (H.induce c.supp) ↔ Odd k := by
    rw [isOddUnicyclic_iff]
    have hconn : (H.induce c.supp).Connected :=
      connected_induce_supp c
    simp only [hconn, hcard_E, true_and]
    constructor
    · rintro ⟨u, p, hp, hodd⟩
      -- Every cycle in a `k`-cycle graph has length `k`:
      have hp_len : p.length = k := by
        obtain ⟨i₀, rfl⟩ := e.surjective u
        have hlen3 := hp.three_le_length
        let idx (t : ℕ) : Fin k := e.symm (p.getVert t)
        have hidx0 : idx 0 = i₀ := by simp [idx]
        have hidxL : idx p.length = i₀ := by simp [idx]
        have hidx_adj : ∀ t < p.length,
            ((idx t).1 + 1) % k = (idx (t + 1)).1 ∨ ((idx (t + 1)).1 + 1) % k = (idx t).1 := by
          intro t ht
          have hadj : H.Adj (e (idx t)).1 (e (idx (t + 1))).1 := by
            simpa [idx] using p.adj_getVert_succ ht
          exact (hadj_iff (idx t) (idx (t + 1))).mp hadj
        have hidx_ne2 : ∀ t, t + 2 ≤ p.length → idx (t + 2) ≠ idx t := by
          intro t ht heq
          have hv : p.getVert (t + 2) = p.getVert t := e.symm.injective heq
          have hlen := p.length_support
          have hp_tail_len : p.support.tail.length = p.length := by
            rw [List.length_tail, hlen]; omega
          by_cases ht0 : t = 0
          · subst ht0
            have hA : p.support.tail[1]'(by omega) = p.getVert 0 := by
              rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
              exact hv
            have hB : p.support.tail[p.length - 1]'(by omega) = p.getVert 0 := by
              rw [List.getElem_tail]
              have hsub : p.length - 1 + 1 = p.length := by omega
              simp [hsub, ← SimpleGraph.Walk.getVert_eq_support_getElem]
            have hfin : (⟨1, by omega⟩ : Fin p.support.tail.length) = ⟨p.length - 1, by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hp.support_nodup) (hA.trans hB.symm)
            have h1 := congrArg Fin.val hfin; dsimp only at h1; omega
          · have hA : p.support.tail[t - 1]'(by omega) = p.getVert t := by
              rw [List.getElem_tail]
              have hsub : t - 1 + 1 = t := by omega
              simpa [hsub] using (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
            have hB : p.support.tail[t + 1]'(by omega) = p.getVert t := by
              rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
              exact hv
            have hfin : (⟨t - 1, by omega⟩ : Fin p.support.tail.length) = ⟨t + 1, by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hp.support_nodup) (hA.trans hB.symm)
            have h1 := congrArg Fin.val hfin; dsimp only at h1; omega
        have hidx_inj : ∀ {a b : ℕ}, 1 ≤ a → a ≤ p.length → 1 ≤ b → b ≤ p.length →
            idx a = idx b → a = b := by
          intro a b ha1 hap hb1 hbp hab
          have hv : p.getVert a = p.getVert b := e.symm.injective hab
          have hlen := p.length_support
          have hp_tail_len : p.support.tail.length = p.length := by
            rw [List.length_tail, hlen]; omega
          have hA : p.support.tail[a - 1]'(by omega) = p.getVert a := by
            rw [List.getElem_tail]
            have hsub : a - 1 + 1 = a := by omega
            simpa [hsub] using (SimpleGraph.Walk.getVert_eq_support_getElem p hap).symm
          have hB : p.support.tail[b - 1]'(by omega) = p.getVert b := by
            rw [List.getElem_tail]
            have hsub : b - 1 + 1 = b := by omega
            simpa [hsub] using (SimpleGraph.Walk.getVert_eq_support_getElem p hbp).symm
          have hfin : (⟨a - 1, by omega⟩ : Fin p.support.tail.length) = ⟨b - 1, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hp.support_nodup) (hA.trans (hv.trans hB.symm))
          have heq := congrArg Fin.val hfin; dsimp only at heq; omega
        rcases hidx_adj 0 (by omega) with hf | hb
        · -- Forward direction: `idx t = (i₀ + t) % k` for all `t ≤ p.length`
          have hfwd : ∀ t ≤ p.length, (idx t).1 = (i₀.1 + t) % k := by
            intro t
            induction t using Nat.strong_induction_on with
            | ind t ih =>
              intro ht
              match t with
              | 0 => rw [hidx0, add_zero, Nat.mod_eq_of_lt i₀.2]
              | 1 => rw [hidx0] at hf; exact hf.symm
              | t' + 2 =>
                have hcur := ih (t' + 1) (by omega) (by omega)
                have hprev := ih t' (by omega) (by omega)
                have hne := hidx_ne2 t' ht
                rcases hidx_adj (t' + 1) (by omega) with h1 | h2
                · rw [← h1, hcur, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                · exfalso
                  apply hne
                  apply Fin.ext
                  have hlt_n := (idx (t' + 2)).2
                  have hlt_p := (idx t').2
                  have hmod : ((idx (t' + 2)).1 + 1) % k = (i₀.1 + t' + 1) % k := by
                    rw [h2, hcur, Nat.add_assoc]
                  have hmod2 : ((idx t').1 + 1) % k = (i₀.1 + t' + 1) % k := by
                    rw [hprev]; simp only [Nat.add_mod, Nat.mod_mod]
                  have heq_m : ((idx (t' + 2)).1 + 1) % k = ((idx t').1 + 1) % k :=
                    hmod.trans hmod2.symm
                  by_cases hA : (idx (t' + 2)).1 + 1 = k <;> by_cases hB : (idx t').1 + 1 = k
                  · omega
                  · rw [hA, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq_m; omega
                  · rw [hB, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq_m; omega
                  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_m; omega
          have hL := hfwd p.length le_rfl
          rw [hidxL] at hL
          have hle_k : p.length ≤ k := by
            by_contra hgt
            have hk_eq : idx k = idx p.length := Fin.ext (by
              rw [hfwd k (by omega), hidxL, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
            have := hidx_inj (by omega) (by omega) (by omega) le_rfl hk_eq
            omega
          by_contra hne_k
          have hlt_k : p.length < k := by omega
          by_cases hsum : i₀.1 + p.length < k
          · rw [Nat.mod_eq_of_lt hsum] at hL; omega
          · rw [show i₀.1 + p.length = (i₀.1 + p.length - k) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hL; omega
        · -- Backward direction: `((idx t).1 + t) % k = i₀.1` for all `t ≤ p.length`
          have hbwd : ∀ t ≤ p.length, ((idx t).1 + t) % k = i₀.1 := by
            intro t
            induction t using Nat.strong_induction_on with
            | ind t ih =>
              intro ht
              match t with
              | 0 => rw [hidx0, add_zero, Nat.mod_eq_of_lt i₀.2]
              | 1 => rw [hidx0] at hb; exact hb
              | t' + 2 =>
                have hcur := ih (t' + 1) (by omega) (by omega)
                have hprev := ih t' (by omega) (by omega)
                have hne := hidx_ne2 t' ht
                rcases hidx_adj (t' + 1) (by omega) with h1 | h2
                · exfalso
                  apply hne
                  apply Fin.ext
                  have hlt_n := (idx (t' + 2)).2
                  have hlt_p := (idx t').2
                  have hmod : ((idx (t' + 2)).1 + t') % k = i₀.1 := by
                    calc ((idx (t' + 2)).1 + t') % k
                        = (((idx (t' + 1)).1 + 1) % k + t') % k := by rw [← h1]
                      _ = ((idx (t' + 1)).1 + (t' + 1)) % k := by
                          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, add_comm 1 t']
                      _ = i₀.1 := hcur
                  have hdiff : ((idx (t' + 2)).1 + t') % k = ((idx t').1 + t') % k :=
                    hmod.trans hprev.symm
                  have hdiv : k * (t' / k) + t' % k = t' := Nat.div_add_mod t' k
                  have hmlt : t' % k < k := Nat.mod_lt t' (by omega)
                  have ht_eq : t' + (k - t' % k) = (t' / k + 1) * k := by
                    have : (t' / k + 1) * k = k * (t' / k) + k := by ring
                    omega
                  have hmod_n : (idx (t' + 2)).1 = ((idx (t' + 2)).1 + t' + (k - t' % k)) % k := by
                    rw [Nat.add_assoc, ht_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_n]
                  have hmod_p : (idx t').1 = ((idx t').1 + t' + (k - t' % k)) % k := by
                    rw [Nat.add_assoc, ht_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_p]
                  rw [hmod_n, hmod_p, Nat.add_mod, hdiff, ← Nat.add_mod]
                · calc ((idx (t' + 2)).1 + (t' + 2)) % k
                      = (((idx (t' + 2)).1 + 1) + (t' + 1)) % k := by
                        congr 1; omega
                    _ = (((idx (t' + 2)).1 + 1) % k + (t' + 1)) % k := by
                        simp only [Nat.add_mod, Nat.mod_mod]
                    _ = ((idx (t' + 1)).1 + (t' + 1)) % k := by rw [h2]
                    _ = i₀.1 := hcur
          have hL := hbwd p.length le_rfl
          rw [hidxL] at hL
          have hle_k : p.length ≤ k := by
            by_contra hgt
            have hk_eq : idx k = idx p.length := Fin.ext (by
              have hk1 := hbwd k (by omega)
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (idx k).2] at hk1
              rw [hidxL]; exact hk1)
            have := hidx_inj (by omega) (by omega) (by omega) le_rfl hk_eq
            omega
          by_contra hne_k
          have hlt_k : p.length < k := by omega
          by_cases hsum : i₀.1 + p.length < k
          · rw [Nat.mod_eq_of_lt hsum] at hL; omega
          · rw [show i₀.1 + p.length = (i₀.1 + p.length - k) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hL; omega
      exact hp_len ▸ hodd
    · intro hodd
      -- Explicitly build the `k`-cycle `e 0 → e 1 → ... → e (k - 1) → e 0` in `H.induce c.supp`:
      let f_vert (t : ℕ) : c.supp := e ⟨t % k, Nat.mod_lt _ (by omega)⟩
      have hadj_f : ∀ t : ℕ, (H.induce c.supp).Adj (f_vert t) (f_vert (t + 1)) := fun t ↦ by
        change H.Adj (e ⟨t % k, _⟩).1 (e ⟨(t + 1) % k, _⟩).1
        have hstep := hadj_step ⟨t % k, Nat.mod_lt _ (by omega)⟩
        have hmod : (⟨(t % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp only [Nat.add_mod, Nat.mod_mod])
        rwa [← hmod]
      have hf_k : f_vert (0 + k) = f_vert 0 := by simp [f_vert]
      let cyc : (H.induce c.supp).Walk (f_vert 0) (f_vert 0) :=
        (periodicWalk f_vert hadj_f k 0).copy rfl hf_k
      have hcyc_len : cyc.length = k := by
        change ((periodicWalk f_vert hadj_f k 0).copy rfl hf_k).length = k
        rw [SimpleGraph.Walk.length_copy, periodicWalk_length]
      have hcyc_supp : cyc.support = (List.range (k + 1)).map (fun j ↦ f_vert j) := by
        change ((periodicWalk f_vert hadj_f k 0).copy rfl hf_k).support = _
        rw [SimpleGraph.Walk.support_copy, periodicWalk_support]; simp
      have hcyc_tail_nodup : cyc.support.tail.Nodup := by
        rw [hcyc_supp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
        rw [List.nodup_map_iff_inj_on (List.nodup_range)]
        intro a ha b hb hab
        simp only [List.mem_range] at ha hb
        have hmod := congrArg Fin.val (e.injective hab)
        simp only [Nat.succ_eq_add_one] at hmod
        by_cases ha_last : a + 1 = k <;> by_cases hb_last : b + 1 = k
        · omega
        · rw [ha_last, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [hb_last, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      have hcyc_isCycle : cyc.IsCycle := by
        refine SimpleGraph.Walk.IsCycle.mk
          (SimpleGraph.Walk.IsCircuit.mk ?_ (by
            intro h; have := congrArg SimpleGraph.Walk.length h; simp [hcyc_len] at this; omega))
          hcyc_tail_nodup
        rw [SimpleGraph.Walk.isTrail_def]
        have hedges_eq : cyc.edges = (List.range k).map fun j ↦ s(f_vert j, f_vert (j + 1)) := by
          change ((periodicWalk f_vert hadj_f k 0).copy rfl hf_k).edges = _
          rw [SimpleGraph.Walk.edges_copy, periodicWalk_edges]; simp
        rw [hedges_eq, List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hab
        simp only [List.mem_range] at ha hb
        rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have := congrArg Fin.val (e.injective h1)
          dsimp only at this
          rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        · have h1' := congrArg Fin.val (e.injective h1)
          have h2' := congrArg Fin.val (e.injective h2)
          dsimp only at h1' h2'
          rw [Nat.mod_eq_of_lt ha] at h1'
          rw [Nat.mod_eq_of_lt hb] at h2'
          have hmod2 : (a + 2) % k = a := by
            calc (a + 2) % k = (a + 1 + 1) % k := rfl
              _ = ((a + 1) % k + 1) % k := by simp only [Nat.add_mod, Nat.mod_mod]
              _ = (b + 1) % k := by rw [h2']
              _ = a := h1'.symm
          by_cases hlt : a + 2 < k
          · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
          · rw [show a + 2 = (a + 2 - k) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hmod2; omega
      exact ⟨f_vert 0, cyc, hcyc_isCycle, hcyc_len ▸ hodd⟩
  exact ⟨k, hk3, e, hadj_step, hadj_iff, hodd_iff⟩

end Papers.arxiv_1806_04289
