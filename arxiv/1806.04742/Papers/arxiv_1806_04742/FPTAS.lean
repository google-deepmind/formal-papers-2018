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
public import Papers.arxiv_1806_04742.Bottleneck
public import Papers.arxiv_1806_04742.Discretization
public import CslibFrontier.Algorithms.Lean.MaxFlow.LevelGraph
public import CslibFrontier.Algorithms.Lean.MaxFlow.VertexSeparator
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinitz Unit-Vertex-Capacity Bound and Theorem 6 (FPTAS for MSPEC)

This module completes Section 5 (`sec:FPTAS`) of Sergio Cabello, Kshitij Jain, Anna Lubiw, and
Debajyoti Mondal, *Minimum Shared-Power Edge Cut* (`arXiv:1806.04742`):

* **Dinitz Unit-Vertex-Capacity Phase Bound (`dinitz_unit_vertex_cap_phases_le`)**: proves the
  `O(√N)` phase bound (Even–Tarjan 1975; Schrijver Corollary 9.7a, cited at `main.tex:523`)
  directly on `Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork`.
* **Theorem 6 (`theorem_fptas`)**: `(1 + ε)`-approximation guarantee for MSPEC via the repaired
  copy count `c = ⌈n² / ε⌉₊ + n`, graph size bounds `|V'| = n * c + 2`, `|E'| ≤ m * c²`, and the
  `O(n^{5.5} m ε^{-2.5})` runtime bound.
-/

public section

namespace Papers.arxiv_1806_04742

section DinitzUnitVertexCap

open Cslib.Algorithms.Lean.MaxFlow

/-- In `vertexSplitNetwork G Z A B`, every feasible flow `f` sends at most `1` unit out of any
internal split node `x ∉ {src, snk}` and receives at most `1` unit into any internal split node. -/
private theorem vertexSplitNetwork_flow_out_in_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Z A B : Vector Bool n)
    (f : (vertexSplitNetwork G Z A B).Flow) (x : SplitNode n)
    (hsrc : x ≠ .src) (hsnk : x ≠ .snk) :
    (∑ y : SplitNode n, f x y) ≤ 1 ∧ (∑ y : SplitNode n, f y x) ≤ 1 := by
  have hcons : ∑ y : SplitNode n, f y x = ∑ y : SplitNode n, f x y :=
    f.conserve x hsrc hsnk
  cases x with
  | src => exact (hsrc rfl).elim
  | snk => exact (hsnk rfl).elim
  | inV v =>
    have hout : ∑ y : SplitNode n, f (.inV v) y ≤ 1 := by
      have hsingle : ∑ y : SplitNode n, f (.inV v) y = f (.inV v) (.outV v) := by
        refine Finset.sum_eq_single (SplitNode.outV v) (fun y _ hy => ?_)
          (fun h => (h (Finset.mem_univ _)).elim)
        have hcap := f.le_cap (.inV v) y
        cases y with
        | src => simpa [vertexSplitNetwork, vertexSplitCap] using hcap
        | snk => simpa [vertexSplitNetwork, vertexSplitCap] using hcap
        | inV u => simpa [vertexSplitNetwork, vertexSplitCap] using hcap
        | outV u =>
          have huv : v ≠ u := fun h => hy (congrArg SplitNode.outV h.symm)
          simpa [vertexSplitNetwork, vertexSplitCap, huv] using hcap
      rw [hsingle]
      have hcap := f.le_cap (.inV v) (.outV v)
      simp only [vertexSplitNetwork, vertexSplitCap, true_and] at hcap
      split_ifs at hcap <;> omega
    exact ⟨hout, hcons ▸ hout⟩
  | outV v =>
    have hin : ∑ y : SplitNode n, f y (.outV v) ≤ 1 := by
      have hsingle : ∑ y : SplitNode n, f y (.outV v) = f (.inV v) (.outV v) := by
        refine Finset.sum_eq_single (SplitNode.inV v) (fun y _ hy => ?_)
          (fun h => (h (Finset.mem_univ _)).elim)
        have hcap := f.le_cap y (.outV v)
        cases y with
        | src => simpa [vertexSplitNetwork, vertexSplitCap] using hcap
        | snk => simpa [vertexSplitNetwork, vertexSplitCap] using hcap
        | outV u => simpa [vertexSplitNetwork, vertexSplitCap] using hcap
        | inV u =>
          have huv : u ≠ v := fun h => hy (congrArg SplitNode.inV h)
          simpa [vertexSplitNetwork, vertexSplitCap, huv] using hcap
      rw [hsingle]
      have hcap := f.le_cap (.inV v) (.outV v)
      simp only [vertexSplitNetwork, vertexSplitCap, true_and] at hcap
      split_ifs at hcap <;> omega
    exact ⟨hcons ▸ hin, hin⟩

/-- Every Dinitz phase strictly increases the flow value by at least `1`. -/
theorem isDinitzStep_value_lt {V : Type*} [Fintype V] {N : Network V}
    {f f' : N.Flow} (hstep : N.IsDinitzStep f f') :
    f.value + 1 ≤ f'.value := by
  classical
  obtain ⟨hreach, g, hg, rfl⟩ := hstep
  rw [Network.Flow.value_augmentLevel]
  suffices hpos : (1 : ℤ) ≤ g.value by linarith
  have hlt_card : f.resDist N.t < Fintype.card V :=
    (f.resDist_lt_card_iff_resReachable N.t).mpr hreach
  have hpath_aux : ∀ {w : V} {k : ℕ}, f.HasResWalkOfLen w k → f.resDist w = k →
      ∃ p : List V, p.Nodup ∧ p.head? = some N.s ∧ p.getLast? = some w ∧
        (∀ x ∈ p, f.resDist x ≤ k) ∧
        ∀ e ∈ pathArcs p, 0 < (f.levelNet f.resDist).cap e.1 e.2 := by
    intro w k hw
    induction hw with
    | zero => exact fun _ => ⟨[N.s], List.nodup_singleton _, rfl, rfl, by simp⟩
    | @succ u w k hu hpos ih =>
      intro hw_eq
      have hu_le : f.resDist u ≤ k := f.resDist_le_of_hasResWalkOfLen hu
      have htri : f.resDist w ≤ f.resDist u + 1 := f.resDist_le_add_one_of_pos_resCap hpos
      obtain ⟨p, hnd, hs, hlast, hle, harcs⟩ := ih (by omega)
      have hcap_pos : 0 < (f.levelNet f.resDist).cap u w :=
        (f.levelNet_cap_pos_iff f.resDist u w).mpr ⟨by omega, hpos⟩
      have hp_ne : p ≠ [] := fun h => by simp [h] at hs
      have hw_not : w ∉ p := fun hmem => by have := hle w hmem; omega
      refine ⟨p ++ [w],
        by simpa [List.nodup_append, hnd] using fun a ha (h : a = w) => hw_not (h ▸ ha),
        by rwa [List.head?_append_of_ne_nil p hp_ne], by simp,
        List.forall_mem_append.mpr
          ⟨fun x hx => (hle x hx).trans (Nat.le_succ _), by simp [hw_eq]⟩,
        ?_⟩
      rw [pathArcs_append_singleton hp_ne hlast]
      exact List.forall_mem_append.mpr ⟨harcs, List.forall_mem_singleton.mpr hcap_pos⟩
  obtain ⟨p, hnd, hs, hlast, hle_t, harcs⟩ := hpath_aux (f.hasResWalkOfLen_resDist hlt_card) rfl
  obtain ⟨e, he_arcs, hsat⟩ := hg p hnd hs hlast harcs
  have he_cap : 0 < (f.levelNet f.resDist).cap e.1 e.2 := harcs e he_arcs
  have he_lvl : f.resDist e.2 = f.resDist e.1 + 1 :=
    ((f.levelNet_cap_pos_iff f.resDist e.1 e.2).mp he_cap).1
  have he2_mem : e.2 ∈ p := by
    clear hs hlast hle_t harcs hsat he_cap he_lvl hnd
    induction p with
    | nil => simp [pathArcs] at he_arcs
    | cons a rest ih =>
      cases rest with
      | nil => simp [pathArcs] at he_arcs
      | cons b rest' =>
        simp only [pathArcs, List.mem_cons] at he_arcs
        rcases he_arcs with rfl | htail
        · exact List.mem_cons_of_mem a List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih htail)
  have he1_lt_t : f.resDist e.1 < f.resDist N.t := by
    have := hle_t e.2 he2_mem
    omega
  let S : Finset V := Finset.univ.filter fun x => f.resDist x ≤ f.resDist e.1
  have hS : (f.levelNet f.resDist).IsCut S := by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change f.resDist N.s ≤ f.resDist e.1
      rw [f.resDist_source]
      exact Nat.zero_le _
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact he1_lt_t
  rw [g.value_eq_netFlow_across_cut hS]
  have hin_zero : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (g v u : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    have hu_le : f.resDist u ≤ f.resDist e.1 := (Finset.mem_filter.mp hu).2
    have hv_gt : f.resDist e.1 < f.resDist v := by
      have h := (Finset.mem_sdiff.mp hv).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
      exact h
    have hcap0 : (f.levelNet f.resDist).cap v u = 0 := by
      rw [f.levelNet_cap]
      simp [show f.resDist u ≠ f.resDist v + 1 by omega]
    have hg0 : g v u = 0 := Nat.eq_zero_of_le_zero (hcap0 ▸ g.le_cap v u)
    simp [hg0]
  rw [hin_zero, sub_zero]
  have he1_S : e.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have he2_notS : e.2 ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S, he_lvl]⟩
  have hg_ge : (1 : ℤ) ≤ (g e.1 e.2 : ℤ) := by omega
  calc (1 : ℤ) ≤ (g e.1 e.2 : ℤ) := hg_ge
    _ ≤ ∑ v ∈ Finset.univ \ S, (g e.1 v : ℤ) :=
        Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) he2_notS
    _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (g u v : ℤ) :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _) he1_S

/-- **Unit-vertex-capacity Dinitz phase bound** (Even–Tarjan 1975; Schrijver Corollary 9.7a,
cited in Section 5, line 523): every Dinitz run on `vertexSplitNetwork G Z A B` for a graph on
`Fin n` terminates in at most `4 * Nat.sqrt n + 3` phases (`O(√n)` phases). -/
theorem dinitz_unit_vertex_cap_phases_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) {T : ℕ} {flows : ℕ → (vertexSplitNetwork G Z A B).Flow}
    (hrun : (vertexSplitNetwork G Z A B).IsDinitzRun T flows) :
    T ≤ 4 * Nat.sqrt n + 3 := by
  let N := vertexSplitNetwork G Z A B
  let k : ℕ := 2 * Nat.sqrt n + 2
  by_contra hgt
  push Not at hgt
  have hk_lt : k < T := by omega
  let f : N.Flow := flows k
  let fStar : N.Flow := flows T
  have hrun_k : N.IsDinitzRun k flows := fun i hi => hrun i (lt_trans hi hk_lt)
  have hst : N.s ≠ N.t := (hrun 0 (by omega)).source_ne_sink
  have h0_pos : 0 < (flows 0).resDist N.t :=
    Nat.pos_of_ne_zero fun h0 => hst ((flows 0).eq_source_of_resDist_eq_zero h0).symm
  have hd_ge : k + 1 ≤ f.resDist SplitNode.snk := by
    have := hrun_k.resDist_add_le
    change (flows 0).resDist SplitNode.snk + k ≤ f.resDist SplitNode.snk at this
    change 0 < (flows 0).resDist SplitNode.snk at h0_pos
    omega
  have hval_diff : ((T - k : ℕ) : ℤ) ≤ fStar.value - f.value := by
    suffices ∀ m, k + m ≤ T → (m : ℤ) ≤ (flows (k + m)).value - (flows k).value by
      simpa [fStar, f, Nat.add_sub_of_le hk_lt.le] using this (T - k) (by omega)
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep := isDinitzStep_value_lt (hrun (k + m) (by omega))
      have hprev := ih (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  let L (j : ℕ) : Finset (SplitNode n) := Finset.univ.filter fun x => f.resDist x = j
  have hlayer_bound (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      fStar.value - f.value ≤ 2 * (L j).card := by
    let S : Finset (SplitNode n) := Finset.univ.filter fun x => f.resDist x ≤ j
    have hS : N.IsCut S := by
      refine ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [f.resDist_source]; exact Nat.zero_le _⟩, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      change j < f.resDist SplitNode.snk
      omega
    rw [fStar.value_eq_netFlow_across_cut hS, f.value_eq_netFlow_across_cut hS]
    have hrewrite :
        ((∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (fStar u v : ℤ)) -
            (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (fStar v u : ℤ))) -
          ((∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ)) -
            (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ))) =
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
          (((fStar u v : ℤ) - (f u v : ℤ)) + ((f v u : ℤ) - (fStar v u : ℤ))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hrewrite]
    have hle_L : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
          (((fStar u v : ℤ) - (f u v : ℤ)) + ((f v u : ℤ) - (fStar v u : ℤ))) ≤
        ∑ u ∈ L j, ∑ v ∈ Finset.univ \ S, ((fStar u v : ℤ) + (f v u : ℤ)) := by
      have hL_sub : L j ⊆ S := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩
      rw [← Finset.sum_sdiff hL_sub]
      have hrest_nonpos : ∑ u ∈ S \ L j, ∑ v ∈ Finset.univ \ S,
            (((fStar u v : ℤ) - (f u v : ℤ)) + ((f v u : ℤ) - (fStar v u : ℤ))) ≤ 0 := by
        refine Finset.sum_nonpos fun u hu => Finset.sum_nonpos fun v hv => ?_
        have hu_le : f.resDist u ≤ j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
        have hu_ne : f.resDist u ≠ j := fun h =>
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hv_gt : j < f.resDist v := by
          have h := (Finset.mem_sdiff.mp hv).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
          exact h
        have hres0 : f.resCap u v = 0 := by
          by_contra hne
          have htri := f.resDist_le_add_one_of_pos_resCap (Nat.pos_of_ne_zero hne)
          omega
        have hcap_eq : (N.cap u v : ℤ) - ((f u v : ℤ) - (f v u : ℤ)) = 0 := by
          rw [← f.resCap_coe u v, hres0]; rfl
        have hfu : f u v ≤ N.cap u v := f.le_cap u v
        have hfs : fStar u v ≤ N.cap u v := fStar.le_cap u v
        have hfv0 : f v u = 0 := by omega
        have hfueq : f u v = N.cap u v := by omega
        have hfs_nn : (0 : ℤ) ≤ (fStar v u : ℤ) := Int.natCast_nonneg _
        have hfs_le : (fStar u v : ℤ) ≤ (f u v : ℤ) := by omega
        omega
      have hmain_le : ∑ u ∈ L j, ∑ v ∈ Finset.univ \ S,
            (((fStar u v : ℤ) - (f u v : ℤ)) + ((f v u : ℤ) - (fStar v u : ℤ))) ≤
          ∑ u ∈ L j, ∑ v ∈ Finset.univ \ S, ((fStar u v : ℤ) + (f v u : ℤ)) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        have h1 : (0 : ℤ) ≤ (f u v : ℤ) := Int.natCast_nonneg _
        have h2 : (0 : ℤ) ≤ (fStar v u : ℤ) := Int.natCast_nonneg _
        linarith
      linarith
    have hunit : ∑ u ∈ L j, ∑ v ∈ Finset.univ \ S, ((fStar u v : ℤ) + (f v u : ℤ)) ≤
        2 * ((L j).card : ℤ) := by
      calc ∑ u ∈ L j, ∑ v ∈ Finset.univ \ S, ((fStar u v : ℤ) + (f v u : ℤ))
          ≤ ∑ u ∈ L j, (2 : ℤ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu_d : f.resDist u = j := (Finset.mem_filter.mp hu).2
            have hu_src : u ≠ .src := fun h => by
              subst h; have := f.resDist_source; change f.resDist .src = 0 at this; omega
            have hu_snk : u ≠ .snk := fun h => by subst h; omega
            obtain ⟨hout, _⟩ := vertexSplitNetwork_flow_out_in_le_one G Z A B fStar u hu_src hu_snk
            obtain ⟨_, hin⟩ := vertexSplitNetwork_flow_out_in_le_one G Z A B f u hu_src hu_snk
            rw [Finset.sum_add_distrib]
            have h1 : ∑ v ∈ Finset.univ \ S, (fStar u v : ℤ) ≤
                ∑ v : SplitNode n, (fStar u v : ℤ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Int.natCast_nonneg _
            have h2 : ∑ v ∈ Finset.univ \ S, (f v u : ℤ) ≤
                ∑ v : SplitNode n, (f v u : ℤ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Int.natCast_nonneg _
            have houtZ : ∑ v : SplitNode n, (fStar u v : ℤ) ≤ 1 := by
              rw [← Nat.cast_sum]; exact_mod_cast hout
            have hinZ : ∑ v : SplitNode n, (f v u : ℤ) ≤ 1 := by
              rw [← Nat.cast_sum]; exact_mod_cast hin
            linarith
        _ = 2 * ((L j).card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hle_L.trans hunit
  have hsum_layers : (k : ℤ) * (fStar.value - f.value) ≤ 4 * (n : ℤ) := by
    have hsum1 : ∑ j ∈ Finset.Icc 1 k, (fStar.value - f.value) ≤
        ∑ j ∈ Finset.Icc 1 k, (2 * ((L j).card : ℤ)) :=
      Finset.sum_le_sum fun j hj =>
        hlayer_bound j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hcard_Icc : (Finset.Icc 1 k).card = k := by simp
    rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, ← Finset.mul_sum] at hsum1
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) L := by
      intro i _ j _ hne
      change Disjoint (L i) (L j)
      rw [Finset.disjoint_left]
      intro x hi hj
      exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    have hbi_sub : (Finset.Icc 1 k).biUnion L ⊆
        (Finset.univ.erase SplitNode.src).erase SplitNode.snk := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      have hxd : f.resDist x = j := (Finset.mem_filter.mp hxj).2
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      refine Finset.mem_erase.mpr ⟨fun h => by subst h; omega,
        Finset.mem_erase.mpr ⟨fun h => by
          subst h; have := f.resDist_source; change f.resDist .src = 0 at this; omega,
          Finset.mem_univ x⟩⟩
    have hsum_card : ∑ j ∈ Finset.Icc 1 k, (L j).card ≤ 2 * n := by
      rw [← Finset.card_biUnion hdisj]
      have hle := Finset.card_le_card hbi_sub
      have htot : ((Finset.univ.erase (SplitNode.src : SplitNode n)).erase SplitNode.snk).card =
          2 * n := by
        have hcard_all : Fintype.card (SplitNode n) = n + n + 2 := by
          rw [Fintype.card_congr (SplitNode.equivFin n), Fintype.card_fin]
        have h1 := Finset.card_erase_add_one (s := (Finset.univ : Finset (SplitNode n)))
          (Finset.mem_univ SplitNode.src)
        have h2 := Finset.card_erase_add_one
          (s := (Finset.univ : Finset (SplitNode n)).erase SplitNode.src)
          (Finset.mem_erase.mpr ⟨(fun h => by cases h), Finset.mem_univ SplitNode.snk⟩)
        rw [Finset.card_univ, hcard_all] at h1
        omega
      omega
    have hsum_cardZ : ∑ j ∈ Finset.Icc 1 k, ((L j).card : ℤ) ≤ 2 * (n : ℤ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum_card
    linarith
  have hmul_le : (k : ℤ) * ((T - k : ℕ) : ℤ) ≤ 4 * (n : ℤ) :=
    (mul_le_mul_of_nonneg_left hval_diff (Int.natCast_nonneg k)).trans hsum_layers
  have hmul_nat : k * (T - k) ≤ 4 * n := by
    have : ((k * (T - k) : ℕ) : ℤ) ≤ ((4 * n : ℕ) : ℤ) := by
      push_cast; exact hmul_le
    exact Int.ofNat_le.mp this
  have hsq_gt : 4 * n < k * k := by
    have hsqrt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hk_eq : k = 2 * (Nat.sqrt n + 1) := by dsimp [k]; omega
    rw [hk_eq]
    nlinarith
  have hTk_lt : T - k < k := by nlinarith
  omega

end DinitzUnitVertexCap

section TheoremFPTAS

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Repaired copy count `c = ⌈n² / ε⌉₊ + n` for Algorithm 1 (Section 5), which strictly exceeds
the maximum possible minimum vertex cut size `|K*|` for all `n ≥ 1` and `ε > 0`. -/
noncomputable def fptasCopies (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) ^ 2 / ε) + n

/-- Explicit formula for `fptasCopies`. -/
theorem fptasCopies_eq (n : ℕ) (ε : ℝ) :
    fptasCopies n ε = Nat.ceil ((n : ℝ) ^ 2 / ε) + n := by
  rfl

/-- Executable FPTAS solver for MSPEC (Algorithms 1 & 2 with repaired copy count
`c = ⌈n² / ε⌉₊ + n` and exact `p* = 0` / `n = 0` base cases). -/
noncomputable def mspecFPTAS (G : SimpleGraph α) (w : Sym2 α → ℝ) (s t : α) (ε : ℝ) : α → ℝ := by
  classical
  let pBot := bottleneckOpt G w s t
  let n := numInternal s t
  exact if pBot ≤ 0 ∨ n = 0 then fun _ => 0
    else
      let αStep := ε * pBot / (n : ℝ)
      let c := fptasCopies n ε
      let G' := discretizedGraph G w s t αStep c
      let K := computeMinVertexSep G' .src .snk
      approxPowerOfCut s t αStep c K

/-- **Theorem 6 (Section 5, lines 499–527)**: for every finite MSPEC instance with `s ≠ t`,
`¬ G.Adj s t`, and accuracy `ε > 0`, the repaired Algorithm 2 (`mspecFPTAS` with
`c = ⌈n² / ε⌉₊ + n` copies per internal vertex):
1. returns a feasible MSPEC power assignment `p` with `totalPower p ≤ (1 + ε) * mspecOpt G w s t`;
2. builds `G'` with `|V'| = n * c + 2` vertices and `|E'| ≤ m * c²` edges;
3. for `0 < ε ≤ 1` and `1 ≤ n`, satisfies the asymptotic Dinitz complexity bound
   `√|V'| * |E'| ≤ 21 * n ^ 5 * √n * m / (ε ^ 2 * √ε)` (i.e. `O(n^{5.5} m ε^{-2.5})`). -/
theorem theorem_fptas (G : SimpleGraph α) [DecidableRel G.Adj] (w : Sym2 α → ℝ) (s t : α)
    (hst : s ≠ t) (hnadj : ¬ G.Adj s t) {ε : ℝ} (hε : 0 < ε) :
    let p := mspecFPTAS G w s t ε
    let n := numInternal s t
    let m := G.edgeFinset.card
    let c := fptasCopies n ε
    IsFeasible G w s t p ∧
    totalPower p ≤ (1 + ε) * mspecOpt G w s t ∧
    Fintype.card (DiscretizedVert α s t c) = n * c + 2 ∧
    (1 ≤ n →
      (discretizedGraph G w s t (ε * bottleneckOpt G w s t / n) c).edgeSet.ncard ≤ m * c ^ 2) ∧
    (ε ≤ 1 → 1 ≤ n →
      Real.sqrt ((n * c + 2 : ℕ) : ℝ) * ((m * c ^ 2 : ℕ) : ℝ) ≤
        21 * (n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) := by
  classical
  intro p n m c
  set pBot := bottleneckOpt G w s t
  have hcardV : Fintype.card (DiscretizedVert α s t c) = n * c + 2 := card_discretizedVert s t c
  have hcardE : 1 ≤ n →
      (discretizedGraph G w s t (ε * pBot / n) c).edgeSet.ncard ≤ m * c ^ 2 := by
    intro hn1
    have hc1 : 1 ≤ c := by dsimp [c, fptasCopies]; omega
    exact ncard_edgeSet_discretizedGraph_le G w hst (ε * pBot / n) hc1
  have hruntime : ε ≤ 1 → 1 ≤ n →
      Real.sqrt ((n * c + 2 : ℕ) : ℝ) * ((m * c ^ 2 : ℕ) : ℝ) ≤
        21 * (n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε) := by
    intro hε1 hn1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hc_le : (c : ℝ) ≤ 3 * (n : ℝ) ^ 2 / ε := by
      dsimp only [c, fptasCopies]
      push_cast
      have hceil : (Nat.ceil ((n : ℝ) ^ 2 / ε) : ℝ) < (n : ℝ) ^ 2 / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      have h3 : 3 * (n : ℝ) ^ 2 / ε = (n : ℝ) ^ 2 / ε + (n : ℝ) ^ 2 / ε + (n : ℝ) ^ 2 / ε := by ring
      linarith
    have hV_le : ((n * c + 2 : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 3 / ε := by
      push_cast
      have h1 : (n : ℝ) * (c : ℝ) ≤ 3 * (n : ℝ) ^ 3 / ε := by
        have := mul_le_mul_of_nonneg_left hc_le (by linarith : (0 : ℝ) ≤ n)
        linarith [show (n : ℝ) * (3 * (n : ℝ) ^ 2 / ε) = 3 * (n : ℝ) ^ 3 / ε by ring]
      have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 3 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have h5 : 5 * (n : ℝ) ^ 3 / ε = 3 * (n : ℝ) ^ 3 / ε + 2 * (n : ℝ) ^ 3 / ε := by ring
      linarith
    have hsqrtV : Real.sqrt ((n * c + 2 : ℕ) : ℝ) ≤
        Real.sqrt 5 * (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt ε := by
      have h1 : Real.sqrt ((n * c + 2 : ℕ) : ℝ) ≤ Real.sqrt (5 * (n : ℝ) ^ 3 / ε) :=
        Real.sqrt_le_sqrt hV_le
      have h2 : Real.sqrt (5 * (n : ℝ) ^ 3 / ε) =
          Real.sqrt 5 * (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt ε := by
        have hn3 : 5 * (n : ℝ) ^ 3 / ε = (5 * ((n : ℝ) ^ 2 * (n : ℝ))) / ε := by ring
        rw [hn3, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
        ring
      exact h1.trans_eq h2
    have hE_le : ((m * c ^ 2 : ℕ) : ℝ) ≤ 9 * (m : ℝ) * (n : ℝ) ^ 4 / ε ^ 2 := by
      push_cast
      have hcsq : (c : ℝ) ^ 2 ≤ (3 * (n : ℝ) ^ 2 / ε) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg c) hc_le 2
      have hrhs : (3 * (n : ℝ) ^ 2 / ε) ^ 2 = 9 * (n : ℝ) ^ 4 / ε ^ 2 := by ring
      rw [hrhs] at hcsq
      have hmul := mul_le_mul_of_nonneg_left hcsq (Nat.cast_nonneg m)
      linarith [show (m : ℝ) * (9 * (n : ℝ) ^ 4 / ε ^ 2) =
        9 * (m : ℝ) * (n : ℝ) ^ 4 / ε ^ 2 by ring]
    have hsqrt5_le : Real.sqrt 5 * 9 ≤ 21 := by
      have h5 : Real.sqrt 5 ≤ 21 / 9 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hprod := mul_le_mul hsqrtV hE_le (by positivity) (by positivity)
    have hrew : (Real.sqrt 5 * (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt ε) *
        (9 * (m : ℝ) * (n : ℝ) ^ 4 / ε ^ 2) =
        (Real.sqrt 5 * 9) *
          ((n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) := by
      ring
    rw [hrew] at hprod
    have hfac_nn : 0 ≤ (n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε) := by
      positivity
    calc Real.sqrt ((n * c + 2 : ℕ) : ℝ) * ((m * c ^ 2 : ℕ) : ℝ)
        ≤ (Real.sqrt 5 * 9) *
            ((n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) := hprod
      _ ≤ 21 * ((n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_right hsqrt5_le hfac_nn
      _ = 21 * (n : ℝ) ^ 5 * Real.sqrt (n : ℝ) * (m : ℝ) / (ε ^ 2 * Real.sqrt ε) := by ring
  have hmain : IsFeasible G w s t p ∧ totalPower p ≤ (1 + ε) * mspecOpt G w s t := by
    by_cases hbase : pBot ≤ 0 ∨ n = 0
    · have hp_zero : p = fun _ => 0 := by simp [p, mspecFPTAS, pBot, n, hbase]
      rw [hp_zero]
      obtain ⟨pB, _, hpB_opt, hpB_eq⟩ := exists_isBottleneckOptimal (G := G) (w := w) hst hnadj
      have hpB_zero : pB = 0 := by
        rcases hbase with hle0 | hn0
        · exact le_antisymm (hpB_eq ▸ hle0) hpB_opt.feasible.nonneg
        · have h0_feas : IsBottleneckFeasible G w s t 0 := by
            refine isBottleneckFeasible_iff.mpr
              ⟨le_rfl, fun hreach => hpB_opt.feasible.not_reachable ?_⟩
            have hunif_eq : uniformPower s t (0 : ℝ) = uniformPower s t pB := by
              funext v
              by_cases hvs : v = s
              · subst hvs; rw [uniformPower_apply_s, uniformPower_apply_s]
              · by_cases hvt : v = t
                · subst hvt; rw [uniformPower_apply_t, uniformPower_apply_t]
                · exfalso
                  have hmem : v ∈ internalVerts s t := mem_internalVerts.mpr ⟨hvs, hvt⟩
                  have hpos : 0 < n := by
                    dsimp [n]; rw [numInternal_eq_card]; exact Finset.card_pos.mpr ⟨v, hmem⟩
                  omega
            rwa [← hunif_eq]
          exact le_antisymm (hpB_opt.le_of_feasible h0_feas) hpB_opt.feasible.nonneg
      have hunif0 : uniformPower s t (0 : ℝ) = fun _ => 0 := by
        funext v
        by_cases hvs : v = s
        · subst hvs; exact uniformPower_apply_s v t 0
        · by_cases hvt : v = t
          · subst hvt; exact uniformPower_apply_t s v 0
          · exact uniformPower_apply_internal hvs hvt 0
      have hfeas0 : IsFeasible G w s t (fun _ => 0) := by
        rw [← hunif0]
        exact (isBottleneckFeasible_iff_isFeasible.mp (hpB_zero ▸ hpB_opt.feasible)).2
      refine ⟨hfeas0, ?_⟩
      have htp0 : totalPower (fun _ : α => (0 : ℝ)) = 0 := by
        rw [totalPower_eq_sum]; simp
      rw [htp0]
      exact mul_nonneg (by linarith) (mspecOpt_nonneg hst hnadj)
    · push Not at hbase
      obtain ⟨hpBot_pos, hn_ne⟩ := hbase
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      set αStep := ε * pBot / (n : ℝ)
      have hα_pos : 0 < αStep := by positivity
      set G' := discretizedGraph G w s t αStep c
      set K := computeMinVertexSep G' .src .snk
      have hp_eq : p = approxPowerOfCut s t αStep c K := by
        simp [p, mspecFPTAS, pBot, n, not_le.mpr hpBot_pos, hn_ne, αStep, c, G', K]
      rw [hp_eq]
      have hK_spec := computeMinVertexSep_spec G' (fun h => by cases h)
        (discretizedGraph_not_adj_terminals G w s t αStep c)
      obtain ⟨pOpt, hpOpt, hpOpt_eq⟩ := exists_isOptimal (G := G) (w := w) hst hnadj
      obtain ⟨hbot_le_opt, hopt_le_nbot⟩ := lemma_n_approx (G := G) (w := w) hst hnadj
      have hceil_le_c : ∀ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) ≤ c := by
        intro v _
        have hpv_le : pOpt v ≤ (n : ℝ) * pBot := by
          have h1 : pOpt v ≤ totalPower pOpt := by
            rw [totalPower_eq_sum]
            exact Finset.single_le_sum (fun u _ => hpOpt.feasible.power.nonneg u)
              (Finset.mem_univ v)
          linarith
        have hdiv_le : pOpt v / αStep ≤ (n : ℝ) ^ 2 / ε := by
          dsimp only [αStep]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos hε hpBot_pos) hε]
          have hmul := mul_le_mul_of_nonneg_right hpv_le (mul_pos hnR_pos hε).le
          linarith [show (n : ℝ) * pBot * ((n : ℝ) * ε) = (n : ℝ) ^ 2 * (ε * pBot) by ring,
            show pOpt v * ((n : ℝ) * ε) = pOpt v * (n : ℝ) * ε by ring]
        have hceil_le : Nat.ceil (pOpt v / αStep) ≤ Nat.ceil ((n : ℝ) ^ 2 / ε) :=
          Nat.ceil_mono hdiv_le
        dsimp only [c, fptasCopies]
        omega
      obtain ⟨K_opt, hKopt_sep, hKopt_card⟩ := lemma_vc_bound hα_pos hpOpt.feasible hceil_le_c
      have hK_le : K.card ≤ ∑ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) :=
        hKopt_card ▸ hK_spec.2 K_opt hKopt_sep
      have hsum_lt_c : ∑ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) < c := by
        suffices hR : ((∑ v ∈ internalVerts s t, Nat.ceil (pOpt v / αStep) : ℕ) : ℝ) < (c : ℝ) by
          exact_mod_cast hR
        rw [Nat.cast_sum]
        have hne_int : (internalVerts s t).Nonempty := by
          rw [← Finset.card_pos, ← numInternal_eq_card]; exact hn_pos
        have hstrict_sum : ∑ v ∈ internalVerts s t, (Nat.ceil (pOpt v / αStep) : ℝ) <
            ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) := by
          refine Finset.sum_lt_sum_of_nonempty hne_int fun v _ => ?_
          exact Nat.ceil_lt_add_one (div_nonneg (hpOpt.feasible.power.nonneg v) hα_pos.le)
        have hsum_eval : ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) =
            mspecOpt G w s t / αStep + (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div,
            ← totalPower_eq_sum_internal hpOpt.feasible.power, hpOpt_eq,
            Finset.sum_const, nsmul_eq_mul, mul_one, ← numInternal_eq_card]
        have hopt_div : mspecOpt G w s t / αStep ≤ (n : ℝ) ^ 2 / ε := by
          dsimp only [αStep]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos hε hpBot_pos) hε]
          change mspecOpt G w s t ≤ (n : ℝ) * pBot at hopt_le_nbot
          have hmul := mul_le_mul_of_nonneg_right hopt_le_nbot (mul_pos hnR_pos hε).le
          linarith [show (n : ℝ) * pBot * ((n : ℝ) * ε) = (n : ℝ) ^ 2 * (ε * pBot) by ring,
            show mspecOpt G w s t * ((n : ℝ) * ε) = mspecOpt G w s t * (n : ℝ) * ε by ring]
        have hcR : (n : ℝ) ^ 2 / ε + (n : ℝ) ≤ (c : ℝ) := by
          dsimp only [c, fptasCopies]
          push_cast
          linarith [Nat.le_ceil ((n : ℝ) ^ 2 / ε)]
        linarith
      have hcopy_lt : ∀ v : {x : α // x ≠ s ∧ x ≠ t}, copyCount K v < c := fun v =>
        lt_of_le_of_lt ((copyCount_le_card K v).trans hK_le) hsum_lt_c
      obtain ⟨hfeas, hcost⟩ := lemma_feasible hst hnadj hα_pos.le hK_spec.1 hK_spec.2 hcopy_lt
      refine ⟨hfeas, ?_⟩
      rw [hcost]
      have hK_leR : (K.card : ℝ) ≤ ∑ v ∈ internalVerts s t, (Nat.ceil (pOpt v / αStep) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hK_le
      have hsum_le : ∑ v ∈ internalVerts s t, (Nat.ceil (pOpt v / αStep) : ℝ) ≤
          ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) :=
        Finset.sum_le_sum fun v _ =>
          (Nat.ceil_lt_add_one (div_nonneg (hpOpt.feasible.power.nonneg v) hα_pos.le)).le
      have hsum_eval : ∑ v ∈ internalVerts s t, (pOpt v / αStep + 1) =
          mspecOpt G w s t / αStep + (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div,
          ← totalPower_eq_sum_internal hpOpt.feasible.power, hpOpt_eq,
          Finset.sum_const, nsmul_eq_mul, mul_one, ← numInternal_eq_card]
      have hmul := mul_le_mul_of_nonneg_left (hK_leR.trans (hsum_le.trans_eq hsum_eval)) hα_pos.le
      have hα_mul : αStep * (mspecOpt G w s t / αStep + (n : ℝ)) =
          mspecOpt G w s t + ε * pBot := by
        have h1 : αStep * (mspecOpt G w s t / αStep) = mspecOpt G w s t :=
          mul_div_cancel₀ _ hα_pos.ne'
        have h2 : αStep * (n : ℝ) = ε * pBot := by
          dsimp only [αStep]
          exact div_mul_cancel₀ _ hnR_pos.ne'
        linarith [mul_add αStep (mspecOpt G w s t / αStep) (n : ℝ)]
      have hε_bound : ε * pBot ≤ ε * mspecOpt G w s t :=
        mul_le_mul_of_nonneg_left hbot_le_opt hε.le
      linarith
  exact ⟨hmain.1, hmain.2, hcardV, hcardE, hruntime⟩

end TheoremFPTAS

end Papers.arxiv_1806_04742
