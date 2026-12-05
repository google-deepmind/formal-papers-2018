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

public import Papers.arxiv_1810_01726.RerootDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Shallow-Tree Rerooting Algorithm (`Reroot`, Algorithm 1) — DFS Correctness

This module proves the correctness of Algorithm 1 (`Reroot`, Section 4.1 & 4.3,
`main.tex:199-235, 336-352`), showing that `rerootTree` produces a valid DFS tree
`G'.IsDFSTreeAt T* r'` of any connected active graph `G'`, and exports the structural and
step-budget invariant (`rerootExec_log_spec`) consumed by `RerootAnalysis`, `FaultTolerant`, and
`DynamicDFS`.

## Main results

- `Papers.arxiv_1810_01726.rerootExec_isDFSTreeAt`: for any connected active graph `G'` and root
  `r'`, `rerootTree` satisfies `G'.IsDFSTreeAt T* r'` (`main.tex:336-352`).
- `Papers.arxiv_1810_01726.rerootExec_log_spec`: `RerootInv` and `steps ≤ stateBudget` for the
  final state of `rerootExec`.

## References

- Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan, *Fault Tolerant and Fully Dynamic DFS in
  Undirected Graphs: Simple Yet Efficient*, arXiv:1810.01726 (2018), Sections 4.1 & 4.3.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Correctness and Log-Invariant Proofs -/

section RerootProofs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G T : SimpleGraph V} {r : V}

/-- Core inductive specification of `rerootGo`: preserves `RerootInv`, satisfies the exact delta
step budget, maintains monotonicity of `visited`/`parent`/`depth`, guarantees `ParentAnc x`,
completeness (no `G'`-edge escaping newly visited vertices), and no cross edges among newly visited
vertices. -/
private theorem rerootGo_spec {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (r' : {v : V // v ∈ active} ⊕ E) :
    let fc := (buildCascadedD hDFS hld).1
    ∀ (fuel : ℕ) (x : {v : V // v ∈ active} ⊕ E)
      (par : Option ({v : V // v ∈ active} ⊕ E)) (dep : ℕ)
      (st : RerootState ({v : V // v ∈ active} ⊕ E)),
      Fintype.card ({v : V // v ∈ active} ⊕ E) - st.visited.card ≤ fuel →
      RerootInv spd rg useFC fc r' st →
      (match par with
       | none => x = r' ∧ st.visited = ∅
       | some p => rg.G'.Adj p x ∧ p ∈ st.visited ∧ dep = st.depth p + 1) →
      let st' := rerootGo spd rg useFC fc fuel x par dep st
      RerootInv spd rg useFC fc r' st' ∧
      st'.steps + stateBudget rg st ≤ st.steps + stateBudget rg st' ∧
      st.visited ⊆ st'.visited ∧
      x ∈ st'.visited ∧
      (x ∉ st.visited → st'.parent x = par) ∧
      (∀ w ∈ st.visited, st'.parent w = st.parent w ∧ st'.depth w = st.depth w) ∧
      (∀ w ∈ st'.visited, w ∉ st.visited → ParentAnc st'.parent x w) ∧
      (∀ w ∈ st'.visited, w ∉ st.visited → ∀ u, rg.G'.Adj w u → u ∈ st'.visited) ∧
      (∀ a ∈ st'.visited, a ∉ st.visited → ∀ b ∈ st'.visited, b ∉ st.visited →
        rg.G'.Adj a b → ParentAnc st'.parent a b ∨ ParentAnc st'.parent b a) := by
  classical
  intro fc fuel
  induction fuel with
  | zero =>
    intro x par dep st hfuel hinv _
    rw [rerootGo_zero]
    have hall : st.visited = Finset.univ :=
      Finset.eq_univ_of_card st.visited (by have := Finset.card_le_univ st.visited; omega)
    have hx : x ∈ st.visited := by rw [hall]; exact Finset.mem_univ x
    refine ⟨hinv, le_rfl, Finset.Subset.refl _, hx, fun h ↦ (h hx).elim,
      fun _ _ ↦ ⟨rfl, rfl⟩,
      fun w _ hnot ↦ (hnot (by rw [hall]; exact Finset.mem_univ w)).elim,
      fun w _ hnot ↦ (hnot (by rw [hall]; exact Finset.mem_univ w)).elim,
      fun a _ hnot ↦ (hnot (by rw [hall]; exact Finset.mem_univ a)).elim⟩
  | succ fuel ih =>
    intro x par dep st hfuel hinv hpar
    by_cases hx_vis : x ∈ st.visited
    · rw [rerootGo_succ_of_mem spd rg useFC fc fuel par dep hx_vis]
      exact ⟨hinv, le_rfl, Finset.Subset.refl _, hx_vis, fun h ↦ (h hx_vis).elim,
        fun _ _ ↦ ⟨rfl, rfl⟩,
        fun _ hw hnot ↦ (hnot hw).elim, fun _ hw hnot ↦ (hnot hw).elim,
        fun _ ha hnot ↦ (hnot ha).elim⟩
    · -- Shared helper: folding `rerootGo` over a neighbor list `nbrs` of a visited vertex `w`.
      have hfold_nbrs : ∀ (w : {v : V // v ∈ active} ⊕ E)
          (nbrs : List ({v : V // v ∈ active} ⊕ E))
          (st0 : RerootState ({v : V // v ∈ active} ⊕ E)),
          Fintype.card ({v : V // v ∈ active} ⊕ E) - st0.visited.card ≤ fuel →
          RerootInv spd rg useFC fc r' st0 →
          w ∈ st0.visited →
          (∀ u ∈ nbrs, rg.G'.Adj w u) →
          let st1 := nbrs.foldl (fun acc u ↦
            let acc' := { acc with steps := acc.steps + 1 }
            if u ∈ acc'.visited then acc'
            else rerootGo spd rg useFC fc fuel u (some w) (acc'.depth w + 1) acc') st0
          RerootInv spd rg useFC fc r' st1 ∧
          st1.steps + stateBudget rg st0 ≤ st0.steps + nbrs.length + stateBudget rg st1 ∧
          st0.visited ⊆ st1.visited ∧
          (∀ z ∈ st0.visited, st1.parent z = st0.parent z ∧ st1.depth z = st0.depth z) ∧
          (∀ u ∈ nbrs, u ∈ st1.visited) ∧
          (∀ z ∈ st1.visited, z ∉ st0.visited → ParentAnc st1.parent w z) ∧
          (∀ z ∈ st1.visited, z ∉ st0.visited → ∀ v', rg.G'.Adj z v' → v' ∈ st1.visited) ∧
          (∀ a ∈ st1.visited, a ∉ st0.visited → ∀ b ∈ st1.visited, b ∉ st0.visited →
            rg.G'.Adj a b → ParentAnc st1.parent a b ∨ ParentAnc st1.parent b a) ∧
          (∀ (P : List ({v : V // v ∈ active} ⊕ E)),
            (∀ i (hi : i + 1 < P.length), rg.G'.Adj P[i] P[i + 1]) →
            (∀ z ∈ P, z ∉ st0.visited) →
            (∃ z ∈ P, z ∈ st1.visited) →
            ∀ z ∈ P, z ∈ st1.visited) := by
        intro w nbrs
        induction nbrs with
        | nil =>
          intro st0 _ hinv0 _ _
          exact ⟨hinv0, by simp, Finset.Subset.refl _, fun _ _ ↦ ⟨rfl, rfl⟩,
            fun _ h ↦ (List.not_mem_nil h).elim, fun _ h1 h2 ↦ (h2 h1).elim,
            fun _ h1 h2 ↦ (h2 h1).elim, fun _ h1 h2 ↦ (h2 h1).elim,
            fun P _ hunv ⟨z, hzP, hzV⟩ ↦ (hunv z hzP hzV).elim⟩
        | cons u rest ih_n =>
          intro st0 hfuel0 hinv0 hw0 hadj0
          have hu_adj : rg.G'.Adj w u := hadj0 u (by simp)
          let st0' : RerootState ({v : V // v ∈ active} ⊕ E) :=
            { st0 with steps := st0.steps + 1 }
          set stM :=
            if u ∈ st0'.visited then st0'
            else rerootGo spd rg useFC fc fuel u (some w) (st0'.depth w + 1) st0'
          have hM :
              RerootInv spd rg useFC fc r' stM ∧
              stM.steps + stateBudget rg st0 ≤ st0.steps + 1 + stateBudget rg stM ∧
              st0.visited ⊆ stM.visited ∧
              u ∈ stM.visited ∧
              (∀ z ∈ st0.visited, stM.parent z = st0.parent z ∧ stM.depth z = st0.depth z) ∧
              (∀ z ∈ stM.visited, z ∉ st0.visited → ParentAnc stM.parent w z) ∧
              (∀ z ∈ stM.visited, z ∉ st0.visited → ∀ v', rg.G'.Adj z v' → v' ∈ stM.visited) ∧
              (∀ a ∈ stM.visited, a ∉ st0.visited → ∀ b ∈ stM.visited, b ∉ st0.visited →
                rg.G'.Adj a b → ParentAnc stM.parent a b ∨ ParentAnc stM.parent b a) := by
            by_cases hu_vis : u ∈ st0'.visited
            · have hEq : stM = st0' := by simp [stM, hu_vis]
              rw [hEq]
              exact ⟨hinv0, by simp [st0', stateBudget_eq], Finset.Subset.refl _, hu_vis,
                fun _ _ ↦ ⟨rfl, rfl⟩, fun _ h1 h2 ↦ (h2 h1).elim,
                fun _ h1 h2 ↦ (h2 h1).elim, fun _ h1 h2 ↦ (h2 h1).elim⟩
            · have hEq : stM =
              rerootGo spd rg useFC fc fuel u (some w) (st0'.depth w + 1) st0' := by
                simp [stM, hu_vis]
              rw [hEq]
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
                ih u (some w) (st0'.depth w + 1) st0' hfuel0 hinv0 ⟨hu_adj, hw0, rfl⟩
              refine ⟨h1, by simpa [st0', stateBudget_eq] using h2, h3, h4, h6, fun z hz hnz ↦ ?_,
                h8, h9⟩
              exact parentAnc_trans (ParentAnc.step (h5 hu_vis) (ParentAnc.refl w)) (h7 z hz hnz)
          obtain ⟨hM_inv, hM_st, hM_sub, hM_u, hM_agr, hM_anc, hM_comp, hM_nc⟩ := hM
          have hfuelM : Fintype.card ({v : V // v ∈ active} ⊕ E) - stM.visited.card ≤ fuel := by
            have := Finset.card_le_card hM_sub; omega
          obtain ⟨hR_inv, hR_st, hR_sub, hR_agr, hR_nbrs, hR_anc, hR_comp, hR_nc, hR_path⟩ :=
            ih_n stM hfuelM hM_inv (hM_sub hw0) (fun z hz ↦ hadj0 z (List.mem_cons_of_mem u hz))
          set stF := rest.foldl (fun acc v' ↦
            let acc' := { acc with steps := acc.steps + 1 }
            if v' ∈ acc'.visited then acc'
            else rerootGo spd rg useFC fc fuel v' (some w) (acc'.depth w + 1) acc') stM
          have hpar_M_to_F : ∀ a b, stM.parent a = some b → stF.parent a = some b :=
            fun a b hab ↦ by
            have ha_vis : a ∈ stM.visited := (hM_inv.1 a b hab).2.1
            rw [(hR_agr a ha_vis).1, hab]
          simp only [List.foldl_cons]
          refine ⟨hR_inv, ?_, Finset.Subset.trans hM_sub hR_sub,
            fun z hz ↦ ⟨(hR_agr z (hM_sub hz)).1.trans (hM_agr z hz).1,
              (hR_agr z (hM_sub hz)).2.trans (hM_agr z hz).2⟩,
            fun v' hv' ↦ ?_, fun z hz hnz ↦ ?_, fun z hz hnz v' hadj ↦ ?_,
            fun a ha hna b hb hnb hadj ↦ ?_, fun P hP hunv ⟨z0, hz0P, hz0F⟩ ↦ ?_⟩
          · change stF.steps + stateBudget rg st0 ≤
              st0.steps + (u :: rest).length + stateBudget rg stF
            simp only [List.length_cons]
            omega
          · rcases List.mem_cons.mp hv' with rfl | hv_r
            · exact hR_sub hM_u
            · exact hR_nbrs v' hv_r
          · by_cases hzM : z ∈ stM.visited
            · exact parentAnc_mono hpar_M_to_F (hM_anc z hzM hnz)
            · exact hR_anc z hz hzM
          · by_cases hzM : z ∈ stM.visited
            · exact hR_sub (hM_comp z hzM hnz v' hadj)
            · exact hR_comp z hz hzM v' hadj
          · by_cases haM : a ∈ stM.visited <;> by_cases hbM : b ∈ stM.visited
            · rcases hM_nc a haM hna b hbM hnb hadj with h1 | h2
              · exact Or.inl (parentAnc_mono hpar_M_to_F h1)
              · exact Or.inr (parentAnc_mono hpar_M_to_F h2)
            · exact (hbM (hM_comp a haM hna b hadj)).elim
            · exact (haM (hM_comp b hbM hnb a hadj.symm)).elim
            · exact hR_nc a ha haM b hb hbM hadj
          · by_cases hexM : ∃ z ∈ P, z ∈ stM.visited
            · obtain ⟨zm, hzmP, hzmM⟩ := hexM
              intro z hzP
              exact hR_sub (mem_visited_of_path P hP hunv hM_comp hzmP hzmM z hzP)
            · push Not at hexM
              exact hR_path P hP hexM ⟨z0, hz0P, hz0F⟩
      -- Now split on whether `x` is an extra vertex `Sum.inr e` or an active original vertex
      -- `Sum.inl v`.
      cases hx_eq : x with
      | inr e =>
        subst hx_eq
        let st1 : RerootState ({v : V // v ∈ active} ⊕ E) :=
          { st with
            visited := insert (Sum.inr e) st.visited
            parent := Function.update st.parent (Sum.inr e) par
            depth := Function.update st.depth (Sum.inr e) dep
            steps := st.steps + 1 }
        have hinv1 : RerootInv spd rg useFC fc r' st1 := by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
          refine ⟨?_, ?_, ?_, ?_, h5, ?_, h7, h8⟩
          · intro w p hwp
            by_cases hwe : w = Sum.inr e
            · subst hwe
              simp only [st1, Function.update_self] at hwp
              rw [hwp] at hpar
              have hpe : p ≠ Sum.inr e := fun hEq ↦ hx_vis (hEq ▸ hpar.2.1)
              refine ⟨hpar.1, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hpar.2.1, ?_⟩
              simp [st1, Function.update_of_ne hpe, hpar.2.2]
            · simp only [st1, Function.update_of_ne hwe] at hwp
              obtain ⟨ha, hwv, hpv, hdp⟩ := h1 w p hwp
              have hpe : p ≠ Sum.inr e := fun hEq ↦ hx_vis (hEq ▸ hpv)
              refine ⟨ha, Finset.mem_insert_of_mem hwv, Finset.mem_insert_of_mem hpv, ?_⟩
              simp [st1, Function.update_of_ne hwe, Function.update_of_ne hpe, hdp]
          · intro w hw
            simp only [st1, Finset.mem_insert, not_or] at hw
            simp [st1, Function.update_of_ne hw.1, h2 w hw.2]
          · intro w hw
            simp only [st1, Finset.mem_insert] at hw
            rcases hw with rfl | hw'
            · simp only [st1, Function.update_self]
              cases par with
              | none => simp [hpar.1]
              | some p =>
                simp only [reduceCtorEq, false_iff]
                intro hEq; subst hEq
                exact hx_vis (root_mem_visited_of_nonempty h1 h3 hpar.2.1)
            · have hwe : w ≠ Sum.inr e := fun hEq ↦ hx_vis (hEq ▸ hw')
              simp only [st1, Function.update_of_ne hwe]
              exact h3 w hw'
          · intro ν hν
            have h4ν := h4 ν hν
            cases hrm : st.pathRem ν with
            | none =>
              rw [hrm] at h4ν; simp only [st1]
              intro d hd1 hd2 hd_lt; exact Finset.mem_insert_of_mem (h4ν d hd1 hd2 hd_lt)
            | some ab =>
              rw [hrm] at h4ν; simp only [st1]
              refine ⟨h4ν.1, h4ν.2.1, h4ν.2.2.1, fun d hd1 hd2 hd_lt ↦ ?_⟩
              simp only [Finset.mem_insert, reduceCtorEq, false_or]
              exact h4ν.2.2.2 d hd1 hd2 hd_lt
          · intro rec hrec
            obtain ⟨hnd, hlo_nd, hhi_nd, c4, c5, c6, c7, c8, c9, c10⟩ := h6 rec hrec
            exact ⟨hnd, hlo_nd, hhi_nd, c4, c5, c6,
              fun d hd1 hd2 hd ↦ Finset.mem_insert_of_mem (c7 d hd1 hd2 hd), c8, c9, c10⟩
        have hfuel1 : Fintype.card ({v : V // v ∈ active} ⊕ E) - st1.visited.card ≤ fuel := by
          have hc : st1.visited.card = st.visited.card + 1 := Finset.card_insert_of_notMem hx_vis
          omega
        have hbud1 :
            stateBudget rg st1 = stateBudget rg st + 1 + (rg.extraAdj (Sum.inr e)).length := by
          rw [stateBudget_eq, stateBudget_eq]
          simp only [st1, Finset.card_insert_of_notMem hx_vis, Finset.sum_insert hx_vis]
          omega
        obtain ⟨hF_inv, hF_st, hF_sub, hF_agr, hF_nbrs, hF_anc, hF_comp, hF_nc, _⟩ :=
          hfold_nbrs (Sum.inr e) (rg.extraAdj (Sum.inr e)) st1 hfuel1 hinv1
            (Finset.mem_insert_self _ _) (fun u hu ↦ rg.extraAdj_adj _ u hu)
        rw [rerootGo_succ_inr spd rg useFC fc fuel e par dep hx_vis]
        set stF := (rg.extraAdj (Sum.inr e)).foldl (fun acc u ↦
          let acc' := { acc with steps := acc.steps + 1 }
          if u ∈ acc'.visited then acc'
          else rerootGo spd rg useFC fc fuel u (some (Sum.inr e))
            (acc'.depth (Sum.inr e) + 1) acc') st1
        have hst1_s : st1.steps = st.steps + 1 := rfl
        refine ⟨hF_inv, by omega,
          Finset.Subset.trans (Finset.subset_insert _ _) hF_sub,
          hF_sub (Finset.mem_insert_self _ _),
          fun _ ↦ by
            have ⟨hp, _⟩ := hF_agr (Sum.inr e) (Finset.mem_insert_self _ _)
            simpa [st1] using hp,
          fun w hw ↦ by
            have hwe : w ≠ Sum.inr e := fun hEq ↦ hx_vis (hEq ▸ hw)
            have ⟨hp, hd⟩ := hF_agr w (Finset.mem_insert_of_mem hw)
            exact ⟨by simpa [st1, Function.update_of_ne hwe] using hp,
              by simpa [st1, Function.update_of_ne hwe] using hd⟩,
          fun w hw hnw ↦ ?_, fun w hw hnw u hadj ↦ ?_,
          fun a ha hna b hb hnb hadj ↦ ?_⟩
        · by_cases hwe : w = Sum.inr e
          · subst hwe; exact ParentAnc.refl _
          · have hnw1 : w ∉ st1.visited := by simp [st1, hwe, hnw]
            exact hF_anc w hw hnw1
        · by_cases hwe : w = Sum.inr e
          · subst hwe; exact hF_nbrs u (rg.adj_extra_left e u hadj)
          · have hnw1 : w ∉ st1.visited := by simp [st1, hwe, hnw]
            exact hF_comp w hw hnw1 u hadj
        · by_cases hae : a = Sum.inr e <;> by_cases hbe : b = Sum.inr e
          · subst hae; subst hbe; exact Or.inl (ParentAnc.refl _)
          · subst hae
            have hnb1 : b ∉ st1.visited := by simp [st1, hbe, hnb]
            exact Or.inl (hF_anc b hb hnb1)
          · subst hbe
            have hna1 : a ∉ st1.visited := by simp [st1, hae, hna]
            exact Or.inr (hF_anc a ha hna1)
          · have hna1 : a ∉ st1.visited := by simp [st1, hae, hna]
            have hnb1 : b ∉ st1.visited := by simp [st1, hbe, hnb]
            exact hF_nc a ha hna1 b hb hnb1 hadj
      | inl u0 =>
        subst hx_eq
        rcases u0 with ⟨v, hv⟩
        set ν := spd.nodeOf v
        set xDfn := hld.dfnVal v
        have hν_nd : ν ∈ spd.nodes := spd.nodeOf_mem v hv
        have ⟨hx_ge_ν, hx_le_hi⟩ := spd.dfn_in_node v hv
        have hx_lt : xDfn < Fintype.card V := hld.dfnVal_lt_card v
        have hrem_spec := hinv.2.2.2.1 ν hν_nd
        cases hrm : st.pathRem ν with
        | none =>
          rw [hrm] at hrem_spec
          exfalso
          have hvis_v := hrem_spec xDfn hx_ge_ν hx_le_hi hx_lt
          have hv_eq : (Sum.inl ⟨hld.vertexOfDfn ⟨xDfn, hx_lt⟩,
              spd.mem_active_of_in_node ν hν_nd xDfn hx_ge_ν hx_le_hi hx_lt⟩ :
              {v : V // v ∈ active} ⊕ E) = Sum.inl ⟨v, hv⟩ := by
            congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal v
          rw [hv_eq] at hvis_v
          exact hx_vis hvis_v
        | some pr =>
          rcases pr with ⟨curLo, curHi⟩
          rw [hrm] at hrem_spec
          obtain ⟨hν_curLo, hcurLo_hi, hcurHi_hi, hcur_iff⟩ := hrem_spec
          have hx_in_cur : curLo ≤ xDfn ∧ xDfn ≤ curHi := by
            have hiff := hcur_iff xDfn hx_ge_ν hx_le_hi hx_lt
            have hv_eq : (Sum.inl ⟨hld.vertexOfDfn ⟨xDfn, hx_lt⟩,
                spd.mem_active_of_in_node ν hν_nd xDfn hx_ge_ν hx_le_hi hx_lt⟩ :
                {v : V // v ∈ active} ⊕ E) = Sum.inl ⟨v, hv⟩ := by
              congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal v
            rw [hv_eq] at hiff
            exact hiff.mp hx_vis
          set movingDown := decide (xDfn - curLo ≤ curHi - xDfn)
          set loSeg := if movingDown then xDfn else curLo
          set hiSeg := if movingDown then curHi else xDfn
          set newRem : Option (ℕ × ℕ) :=
            if movingDown then
              if curLo < xDfn then some (curLo, xDfn - 1) else none
            else
              if xDfn < curHi then some (xDfn + 1, curHi) else none
          have hlo_ge_cur : curLo ≤ loSeg := by dsimp only [loSeg]; split_ifs <;> omega
          have hlo_le_hi : loSeg ≤ hiSeg := by dsimp only [loSeg, hiSeg]; split_ifs <;> omega
          have hhi_le_cur : hiSeg ≤ curHi := by dsimp only [hiSeg]; split_ifs <;> omega
          set dfns := segDfns loSeg hiSeg movingDown
          set segVerts : List ({v : V // v ∈ active} ⊕ E) :=
            dfns.filterMap (activeOfDfn spd E)
          obtain ⟨hseg_len, hseg_nd, hseg_get, hseg_mem, hseg_adj⟩ :=
            segVerts_spec (E := E) spd rg hν_nd (le_trans hν_curLo hlo_ge_cur) hlo_le_hi
              (le_trans hhi_le_cur hcurHi_hi) movingDown
          change segVerts.length = hiSeg - loSeg + 1 at hseg_len
          change segVerts.Nodup at hseg_nd
          change ∀ i (hi_d : i < dfns.length) (hi_v : i < segVerts.length),
            ∃ (hd : dfns[i] < Fintype.card V) (hv : hld.vertexOfDfn ⟨dfns[i], hd⟩ ∈ active),
              segVerts[i] = Sum.inl ⟨hld.vertexOfDfn ⟨dfns[i], hd⟩, hv⟩ at hseg_get
          change ∀ w, w ∈ segVerts ↔
            ∃ d, loSeg ≤ d ∧ d ≤ hiSeg ∧ activeOfDfn spd E d = some w at hseg_mem
          change ∀ i (hi : i + 1 < segVerts.length),
            rg.G'.Adj segVerts[i] segVerts[i + 1] at hseg_adj
          have hseg_ne : segVerts ≠ [] := by
            intro hnil; rw [hnil, List.length_nil] at hseg_len; omega
          have hseg_head : segVerts.head hseg_ne = Sum.inl ⟨v, hv⟩ := by
            have h0_lt : 0 < segVerts.length := by omega
            have h0_d : 0 < dfns.length := by rw [length_segDfns]; omega
            rw [List.head_eq_getElem_zero]
            obtain ⟨hd0, hv0, hget0⟩ := hseg_get 0 h0_d h0_lt
            have hdf0 : dfns[0]'h0_d = xDfn := by
              rw [getElem_segDfns hlo_le_hi movingDown 0 h0_d]
              dsimp only [loSeg, hiSeg]; cases movingDown <;> simp
            change segVerts[0]'h0_lt = Sum.inl ⟨hld.vertexOfDfn ⟨dfns[0]'h0_d, hd0⟩, hv0⟩ at hget0
            rw [hget0]
            congr 1; apply Subtype.ext; dsimp only
            have hfin : (⟨dfns[0]'h0_d, hd0⟩ : Fin (Fintype.card V)) =
                ⟨xDfn, hx_lt⟩ := Fin.ext hdf0
            rw [hfin]; exact hld.vertexOfDfn_dfnVal v
          have hseg_unvis : ∀ w ∈ segVerts, w ∉ st.visited := by
            intro w hw
            obtain ⟨d, hd1, hd2, hact⟩ := (hseg_mem w).mp hw
            obtain ⟨hd_lt, hva, rfl⟩ := activeOfDfn_some_inv spd hact
            exact (hcur_iff d (by omega) (by omega) hd_lt).mpr ⟨by omega, by omega⟩
          -- Step 1: `attachChain`
          set stPath := attachChain segVerts par dep st
          obtain ⟨hp_vis, hp_pr, hp_nv, hp_log, hp_st, hp_agr, hp_unv, hp_par, hp_head, hp_step,
            hp_anc⟩ := attachChain_spec segVerts hseg_nd par dep st hseg_unvis
              (fun p hpeq hne ↦ by
                rw [hseg_head]
                rw [hpeq] at hpar
                exact hpar)
              hseg_adj hinv.1 hinv.2.1
          change stPath.visited = st.visited ∪ segVerts.toFinset at hp_vis
          change stPath.pathRem = st.pathRem at hp_pr
          change stPath.nodeVisits = st.nodeVisits at hp_nv
          change stPath.segLog = st.segLog at hp_log
          change stPath.steps = st.steps + segVerts.length at hp_st
          change ∀ w ∈ st.visited,
            stPath.parent w = st.parent w ∧ stPath.depth w = st.depth w at hp_agr
          change ∀ w ∉ stPath.visited, stPath.parent w = none at hp_unv
          change ∀ w p, stPath.parent w = some p →
            rg.G'.Adj p w ∧ w ∈ stPath.visited ∧ p ∈ stPath.visited ∧
              stPath.depth w = stPath.depth p + 1 at hp_par
          change ∀ hne, stPath.parent (segVerts.head hne) = par at hp_head
          change ∀ i (hi : i + 1 < segVerts.length),
            stPath.parent segVerts[i + 1] = some segVerts[i] at hp_step
          change ∀ i (hi : i < segVerts.length) j (hj : j < segVerts.length),
            i ≤ j → ParentAnc stPath.parent segVerts[i] segVerts[j] at hp_anc
          let st1 : RerootState ({v : V // v ∈ active} ⊕ E) :=
            { stPath with
              pathRem := Function.update stPath.pathRem ν newRem
              nodeVisits := Function.update stPath.nodeVisits ν (stPath.nodeVisits ν + 1) }
          -- Step 2: `ancIntervals`, `computeReducedAL`, and `st2`
          set baseAncs := (spd.ancNodes ν).filterMap (fun μ ↦ st1.pathRem μ)
          let extraUpper : Option (ℕ × ℕ) := if movingDown then newRem else none
          set ancIntervals :=
            if movingDown then
              match newRem with
              | some iv => iv :: baseAncs
              | none => baseAncs
            else baseAncs
          have hpr1_bounds : ∀ μ ∈ spd.nodes, match st1.pathRem μ with
              | none => True
              | some (a, b) => μ ≤ a ∧ a ≤ b ∧ b ≤ spd.hiDfn μ := by
            intro μ hμ
            by_cases hμν : μ = ν
            · subst hμν
              simp only [st1, Function.update_self]
              dsimp only [newRem]; split_ifs <;> simp <;> omega
            · simp only [st1, Function.update_of_ne hμν]
              rw [hp_pr]
              have h4μ := hinv.2.2.2.1 μ hμ
              cases hrmμ : st.pathRem μ with
              | none => trivial
              | some ab => rw [hrmμ] at h4μ; exact ⟨h4μ.1, h4μ.2.1, h4μ.2.2.1⟩
          have hextra_bounds : match extraUpper with
              | none => True
              | some (a, b) => ν ≤ a ∧ a ≤ b ∧ b < loSeg ∧ b ≤ spd.hiDfn ν := by
            dsimp only [extraUpper, newRem, loSeg]
            by_cases hmd : movingDown = true
            · simp only [hmd, ↓reduceIte]
              by_cases hlt : curLo < xDfn
              · simp only [hlt, ↓reduceIte]
                exact ⟨hν_curLo, by omega, by omega, by omega⟩
              · simp only [hlt, ↓reduceIte]
            · simp [hmd]
          obtain ⟨hanc_len, hanc_mem, hanc_pw⟩ :
              ancIntervals.length ≤ spd.height ∧
              (∀ iv ∈ ancIntervals,
                ∃ μ ∈ spd.nodes, μ ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ spd.hiDfn μ ∧ iv.2 < loSeg) ∧
              ancIntervals.Pairwise (fun iv1 iv2 ↦ iv1.2 < iv2.1 ∨ iv2.2 < iv1.1) := by
            have hspec := ancIntervals_spec spd st1.pathRem hpr1_bounds hν_nd
              (le_trans hν_curLo hlo_ge_cur) extraUpper hextra_bounds
            by_cases hmd : movingDown = true
            · cases hnr : newRem with
              | none => simpa [ancIntervals, extraUpper, baseAncs, hmd, hnr] using hspec
              | some iv => simpa [ancIntervals, extraUpper, baseAncs, hmd, hnr] using hspec
            · simpa [ancIntervals, extraUpper, baseAncs, hmd] using hspec
          set reduced := computeReducedAL spd rg useFC fc ancIntervals loSeg hiSeg movingDown
          set L := reduced.1
          set qSteps := reduced.2
          let recLog : SegRecord :=
            { node := ν, lo := loSeg, hi := hiSeg, movingDown := movingDown
              ancIntervals := ancIntervals, querySteps := qSteps, pathSteps := segVerts.length }
          let st2 : RerootState ({v : V // v ∈ active} ⊕ E) :=
            { st1 with
              steps := st1.steps + qSteps
              segLog := recLog :: st1.segLog }
          -- Verify `RerootInv` for `st2`
          have hinv2 : RerootInv spd rg useFC fc r' st2 := by
            obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hinv
            have hvis_sub : st.visited ⊆ st2.visited := by
              simp only [st2, st1, hp_vis]; exact Finset.subset_union_left
            refine ⟨hp_par, hp_unv, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro w hw
              simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at hw
              rcases hw with hw_old | hw_seg
              · rw [(hp_agr w hw_old).1]; exact i3 w hw_old
              · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw_seg
                cases idx with
                | zero =>
                  have hhead_eq : segVerts[0]'hidx = segVerts.head hseg_ne :=
                    (List.head_eq_getElem_zero hseg_ne).symm
                  rw [hhead_eq, hp_head hseg_ne, hseg_head]
                  cases par with
                  | none => simp [hpar.1]
                  | some p =>
                    simp only [reduceCtorEq, false_iff]
                    intro hEq
                    exact hx_vis (hEq ▸ root_mem_visited_of_nonempty i1 i3 hpar.2.1)
                | succ idx' =>
                  have hps := hp_step idx' hidx
                  simp only [st2, st1, hps, reduceCtorEq, false_iff]
                  intro hEq
                  have hmem_v : segVerts[idx' + 1]'hidx ∉ st.visited :=
                    hseg_unvis _ (List.getElem_mem hidx)
                  cases par with
                  | none =>
                    have h0_eq : segVerts[0]'(by omega) = r' := by
                      rw [← List.head_eq_getElem_zero hseg_ne, hseg_head, hpar.1]
                    have hnd0 := (List.nodup_iff_injective_getElem.mp hseg_nd)
                      (a₁ := ⟨idx' + 1, hidx⟩) (a₂ := ⟨0, by omega⟩) (hEq.trans h0_eq.symm)
                    have hval : idx' + 1 = 0 := congrArg Fin.val hnd0
                    omega
                  | some p =>
                    exact hmem_v (hEq ▸ root_mem_visited_of_nonempty i1 i3 hpar.2.1)
            · intro μ hμ
              by_cases hμν : μ = ν
              · subst hμν
                simp only [st2, st1, Function.update_self, hp_vis, Finset.mem_union,
                  List.mem_toFinset, hseg_mem]
                have hmem_in_iff : ∀ (d : ℕ) (hd1 : ν ≤ d) (hd2 : d ≤ spd.hiDfn ν)
                    (hd : d < Fintype.card V),
                    (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩,
                        spd.mem_active_of_in_node ν hμ d hd1 hd2 hd⟩ ∈
                      st.visited ∨ ∃ d', loSeg ≤ d' ∧ d' ≤ hiSeg ∧
                        activeOfDfn spd E d' = some (Sum.inl ⟨hld.vertexOfDfn ⟨d, hd⟩,
                          spd.mem_active_of_in_node ν hμ d hd1 hd2 hd⟩)) ↔
                    ¬ (curLo ≤ d ∧ d ≤ curHi) ∨ (loSeg ≤ d ∧ d ≤ hiSeg) := by
                  intro d hd1 hd2 hd_lt
                  have hc := hcur_iff d hd1 hd2 hd_lt
                  constructor
                  · rintro (hv_o | ⟨d', hd'1, hd'2, hact⟩)
                    · left; exact fun h ↦ hc.mpr h hv_o
                    · right
                      have hd_eq : d' = d := by
                        have hact' := activeOfDfn_eq_some (E := E) spd hμ (d := d')
                          (by omega) (by omega)
                        rw [hact'] at hact
                        have hv_eq := congrArg Subtype.val (Sum.inl.inj (Option.some.inj hact))
                        have h1 := congrArg hld.dfnVal hv_eq
                        rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h1
                        exact h1
                      subst hd_eq; exact ⟨hd'1, hd'2⟩
                  · rintro (hnot | hseg)
                    · left; by_contra hnv; exact hnot (hc.mp hnv)
                    · right
                      exact ⟨d, hseg.1, hseg.2, activeOfDfn_eq_some spd hμ hd1 hd2⟩
                dsimp only [newRem]
                cases hmd : movingDown with
                | true =>
                  simp only [↓reduceIte]
                  have hlo_eq : loSeg = xDfn := by simp [loSeg, hmd]
                  have hhi_eq : hiSeg = curHi := by simp [hiSeg, hmd]
                  by_cases hlt : curLo < xDfn
                  · simp only [hlt, ↓reduceIte]
                    refine ⟨hν_curLo, by omega, by omega, fun d hd1 hd2 hd_lt ↦ ?_⟩
                    rw [hmem_in_iff d hd1 hd2 hd_lt, hlo_eq, hhi_eq]
                    omega
                  · simp only [hlt, ↓reduceIte]
                    intro d hd1 hd2 hd_lt
                    rw [hmem_in_iff d hd1 hd2 hd_lt, hlo_eq, hhi_eq]
                    omega
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlo_eq : loSeg = curLo := by simp [loSeg, hmd]
                  have hhi_eq : hiSeg = xDfn := by simp [hiSeg, hmd]
                  by_cases hlt : xDfn < curHi
                  · simp only [hlt, ↓reduceIte]
                    refine ⟨by omega, by omega, hcurHi_hi, fun d hd1 hd2 hd_lt ↦ ?_⟩
                    rw [hmem_in_iff d hd1 hd2 hd_lt, hlo_eq, hhi_eq]
                    omega
                  · simp only [hlt, ↓reduceIte]
                    intro d hd1 hd2 hd_lt
                    rw [hmem_in_iff d hd1 hd2 hd_lt, hlo_eq, hhi_eq]
                    omega
              · simp only [st2, st1, Function.update_of_ne hμν, hp_pr]
                have h4μ := i4 μ hμ
                cases hrmμ : st.pathRem μ with
                | none =>
                  rw [hrmμ] at h4μ
                  intro d hd1 hd2 hd_lt; exact hvis_sub (h4μ d hd1 hd2 hd_lt)
                | some ab =>
                  rw [hrmμ] at h4μ
                  refine ⟨h4μ.1, h4μ.2.1, h4μ.2.2.1, fun d hd1 hd2 hd_lt ↦ ?_⟩
                  have hnot_seg : Sum.inl ⟨hld.vertexOfDfn ⟨d, hd_lt⟩,
                      spd.mem_active_of_in_node μ hμ d hd1 hd2 hd_lt⟩ ∉ segVerts := by
                    intro hm
                    obtain ⟨d', hd'1, hd'2, hact⟩ := (hseg_mem _).mp hm
                    have hact' := activeOfDfn_eq_some (E := E) spd hν_nd (d := d')
                      (by omega) (by omega)
                    rw [hact'] at hact
                    have hv_eq := congrArg Subtype.val (Sum.inl.inj (Option.some.inj hact))
                    have h1 := congrArg hld.dfnVal hv_eq
                    rw [hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn] at h1
                    dsimp only at h1
                    exact spd.interval_disjoint hμ hν_nd hμν ⟨hd1, hd2⟩
                      ⟨by omega, by omega⟩
                  simp only [hp_vis, Finset.mem_union, List.mem_toFinset, hnot_seg, or_false]
                  exact h4μ.2.2.2 d hd1 hd2 hd_lt
            · intro μ hμ
              by_cases hμν : μ = ν
              · subst hμν
                have h5ν := i5 ν hμ
                rw [hrm] at h5ν
                dsimp only at h5ν
                simp only [st2, st1, Function.update_self, hp_nv]
                have hstep := path_halving_step hx_in_cur.1 hx_in_cur.2 h5ν.1
                  (h5ν.2.2.2 (Nat.zero_lt_succ _))
                have hrem_eq :
                    (match newRem with | none => 0 | some (a, b) => b - a + 1) =
                    (if xDfn - curLo ≤ curHi - xDfn then xDfn - curLo else curHi - xDfn) := by
                  dsimp only [newRem, movingDown]
                  by_cases hle : xDfn - curLo ≤ curHi - xDfn
                  · simp only [hle, decide_true, ↓reduceIte]
                    by_cases hlt : curLo < xDfn <;> simp only [hlt, ↓reduceIte] <;> omega
                  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
                    by_cases hlt : xDfn < curHi <;> simp only [hlt, ↓reduceIte] <;> omega
                cases hnr : newRem with
                | none =>
                  have h0 : (if xDfn - curLo ≤ curHi - xDfn then xDfn - curLo else curHi - xDfn) =
                      0 := by rw [← hrem_eq, hnr]
                  dsimp only at hstep
                  rw [h0] at hstep
                  exact ⟨hstep.1, fun h ↦ by omega, hstep.2.1, hstep.2.2⟩
                | some ab =>
                  rcases ab with ⟨a0, b0⟩
                  have hab : b0 - a0 + 1 =
                      if xDfn - curLo ≤ curHi - xDfn then xDfn - curLo else curHi - xDfn := by
                    rw [← hrem_eq, hnr]
                  dsimp only at hstep
                  rw [← hab] at hstep
                  exact ⟨hstep.1, fun h ↦ by omega, hstep.2.1, hstep.2.2⟩
              · simp only [st2, st1, Function.update_of_ne hμν, hp_pr, hp_nv]
                exact i5 μ hμ
            · intro rec hrec
              simp only [st2, st1, hp_log, List.mem_cons] at hrec
              rcases hrec with rfl | hrec_old
              · refine ⟨hν_nd, le_trans hν_curLo hlo_ge_cur, le_trans hhi_le_cur hcurHi_hi,
                  hlo_le_hi, hseg_len, rfl, fun d hd1 hd2 hd_lt ↦ ?_,
                  hanc_len, fun iv hiv ↦ ?_, hanc_pw⟩
                · simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset, hseg_mem]
                  dsimp only [recLog] at hd1 hd2
                  right
                  exact ⟨d, hd1, hd2, activeOfDfn_eq_some spd hν_nd (by omega) (by omega)⟩
                · obtain ⟨_, _, _, h3, _, h5⟩ := hanc_mem iv hiv; exact ⟨h3, h5⟩
              · obtain ⟨hnd, hlo_nd, hhi_nd, c4, c5, c6, c7, c8, c9, c10⟩ := i6 rec hrec_old
                exact ⟨hnd, hlo_nd, hhi_nd, c4, c5, c6,
                  fun d hd1 hd2 hd ↦ hvis_sub (c7 d hd1 hd2 hd), c8, c9, c10⟩
            · simp only [st2, st1, hp_log, List.pairwise_cons]
              refine ⟨fun r2 hr2 ↦ ?_, i7⟩
              obtain ⟨_, _, _, hlo_hi2, _, _, c7, _, _, _⟩ := i6 r2 hr2
              by_contra hnot
              dsimp only [recLog] at hnot
              have hov1 : r2.lo ≤ hiSeg := by omega
              have hov2 : loSeg ≤ r2.hi := by omega
              set d := max loSeg r2.lo
              have hd_lt : d < Fintype.card V := lt_of_le_of_lt (by omega) (spd.hi_lt ν hν_nd)
              have hvis_old := c7 d (by omega) (by omega) hd_lt
              have hunv_old := hseg_unvis _ ((hseg_mem _).mpr ⟨d, by omega, by omega,
                activeOfDfn_eq_some spd hν_nd (by omega) (by omega)⟩)
              exact hunv_old hvis_old
            · intro μ hμ
              simp only [st2, st1, hp_log, hp_nv, List.filter_cons]
              by_cases hμν : μ = ν
              · subst hμν
                simp [recLog, i8 ν hμ]
              · have hne : ¬ (ν = μ) := Ne.symm hμν
                simp [recLog, hne, Function.update_of_ne hμν, i8 μ hμ]
          -- ReducedAL specs on `L`
          obtain ⟨hanc_L_len, hanc_L_adj, hanc_L_cov⟩ :=
            processAncestors_spec (E := E) spd rg hν_nd (le_trans hν_curLo hlo_ge_cur)
              (le_trans hhi_le_cur hcurHi_hi) ancIntervals hanc_mem dfns
              (fun d hd ↦ (mem_segDfns_iff hlo_le_hi movingDown).mp hd)
              (nodup_segDfns loSeg hiSeg movingDown)
          obtain ⟨hdesc_L_adj, hdesc_L_sum, hdesc_L_cov⟩ :=
            processDescendants_spec (E := E) spd rg useFC hν_nd hlo_le_hi
              (le_trans hhi_le_cur hcurHi_hi) movingDown
          have hL_adj : ∀ d ∈ dfns, ∀ w, activeOfDfn spd E d = some w →
            ∀ u ∈ L d, rg.G'.Adj w u := by
            intro d hd w hact u hu
            obtain ⟨hd_lt, hda, rfl⟩ := activeOfDfn_some_inv spd hact
            dsimp only [L, reduced] at hu
            rw [computeReducedAL_list_eq] at hu
            simp only [hact, List.mem_append] at hu
            rcases hu with (h1 | h2) | h3
            · exact hanc_L_adj d hd_lt hda u h1
            · exact hdesc_L_adj d hd_lt hda u h2
            · exact rg.extraAdj_adj _ u h3
          -- Step-budget inequality across `st → st2` + `∑ d ∈ dfns.reverse, (L d).length`
          have hbud2 : st2.steps + (dfns.reverse.map (fun d ↦ (L d).length)).sum +
            stateBudget rg st ≤
              st.steps + stateBudget rg st2 := by
            have hdisj_seg : Disjoint st.visited segVerts.toFinset := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              exact hseg_unvis w (List.mem_toFinset.mp hw2) hw1
            have hcard_union : st2.visited.card = st.visited.card + segVerts.length := by
              simp only [st2, st1, hp_vis, Finset.card_union_of_disjoint hdisj_seg,
                List.toFinset_card_of_nodup hseg_nd]
            have hsum_extra_union :
                (∑ w ∈ st2.visited, (rg.extraAdj w).length) =
                (∑ w ∈ st.visited, (rg.extraAdj w).length) +
                ∑ w ∈ segVerts.toFinset, (rg.extraAdj w).length := by
              simp only [st2, st1, hp_vis, Finset.sum_union hdisj_seg]
            have hrev_sum : (dfns.reverse.map (fun d ↦ (L d).length)).sum =
                (dfns.map (fun d ↦ (L d).length)).sum := by
              rw [List.map_reverse, List.sum_reverse]
            set isActiveDfn : ℕ → Bool := fun d ↦
              if hd : d < Fintype.card V then decide (hld.vertexOfDfn ⟨d, hd⟩ ∈ active) else false
            set Lanc := (processAncestors spd E ancIntervals dfns).1
            set Ldesc := (processDescendants spd E useFC fc isActiveDfn loSeg hiSeg movingDown).1
            have hL_len_eq : ∀ d, (L d).length = (Lanc d).length + (Ldesc d).length +
                (match activeOfDfn spd E d with | some w => (rg.extraAdj w).length | none => 0)
                  := by
              intro d
              dsimp only [L, reduced, Lanc, Ldesc, dfns, isActiveDfn]
              rw [computeReducedAL_list_eq]
              cases activeOfDfn spd E d <;> simp [Nat.add_assoc]
            have hsum_split : (dfns.map (fun d ↦ (L d).length)).sum =
                (dfns.map (fun d ↦ (Lanc d).length)).sum +
                (dfns.map (fun d ↦ (Ldesc d).length)).sum +
                (dfns.map (fun d ↦
                  match activeOfDfn spd E d with
                  | some w => (rg.extraAdj w).length
                  | none => 0)).sum := by
              have h1 : ∀ (l : List ℕ) (f g h : ℕ → ℕ),
                  (l.map (fun d ↦ f d + g d + h d)).sum =
                  (l.map f).sum + (l.map g).sum + (l.map h).sum := by
                intro l f g h; induction l with | nil => simp | cons a t iht => simp; omega
              have hmap_eq : dfns.map (fun d ↦ (L d).length) =
                  dfns.map (fun d ↦ (Lanc d).length + (Ldesc d).length +
                    match activeOfDfn spd E d with
                    | some w => (rg.extraAdj w).length
                    | none => 0) := List.map_congr_left (fun d _ ↦ hL_len_eq d)
              rw [hmap_eq, h1]
            have hsum_anc_le : (dfns.map (fun d ↦ (Lanc d).length)).sum ≤
                segVerts.length * ancIntervals.length := by
              have hgo : ∀ (l : List ℕ), (∀ d ∈ l, (Lanc d).length ≤ ancIntervals.length) →
                  (l.map (fun d ↦ (Lanc d).length)).sum ≤ l.length * ancIntervals.length := by
                intro l
                induction l with
                | nil => intro _; simp
                | cons a t iht =>
                  intro hall
                  have h1 := hall a (by simp)
                  have h2 := iht (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
                  omega
              have hle_dfns := hgo dfns (fun d hd ↦ by simpa [hd] using hanc_L_len d)
              rw [length_segDfns] at hle_dfns
              rw [hseg_len]; exact hle_dfns
            have hsum_desc_le : (dfns.map (fun d ↦ (Ldesc d).length)).sum ≤
                if hlo : loSeg < Fintype.card V then
                  hld.lastDfn (hld.vertexOfDfn ⟨loSeg, hlo⟩) + 1 - (hiSeg + 1)
                else 0 := by
              have hlo_lt : loSeg < Fintype.card V :=
                lt_of_le_of_lt (le_trans hlo_le_hi (le_trans hhi_le_cur hcurHi_hi))
                  (spd.hi_lt ν hν_nd)
              simp only [hlo_lt, ↓reduceDIte]
              have hsub : dfns.toFinset ⊆ Finset.range (Fintype.card V) := by
                intro d hd
                rw [List.mem_toFinset, mem_segDfns_iff hlo_le_hi movingDown] at hd
                rw [Finset.mem_range]
                exact lt_of_le_of_lt (le_trans hd.2 (le_trans hhi_le_cur hcurHi_hi))
                  (spd.hi_lt ν hν_nd)
              have hlist_eq : (dfns.map (fun d ↦ (Ldesc d).length)).sum =
                  ∑ d ∈ dfns.toFinset, (Ldesc d).length := by
                rw [List.sum_toFinset _ (nodup_segDfns loSeg hiSeg movingDown)]
              rw [hlist_eq]
              exact le_trans (Finset.sum_le_sum_of_subset hsub) hdesc_L_sum
            have hsum_ext_eq : (dfns.map (fun d ↦
                match activeOfDfn spd E d with
                | some w => (rg.extraAdj w).length
                | none => 0)).sum = ∑ w ∈ segVerts.toFinset, (rg.extraAdj w).length := by
              have hfm : ∀ (l : List ℕ),
                  (l.map (fun d ↦
                    match activeOfDfn spd E d with
                    | some w => (rg.extraAdj w).length
                    | none => 0)).sum =
                  ((l.filterMap (activeOfDfn spd E)).map (fun w ↦ (rg.extraAdj w).length)).sum := by
                intro l
                induction l with
                | nil => simp
                | cons a t iht =>
                  simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
                  cases activeOfDfn spd E a <;> simp [iht]
              rw [hfm dfns, List.sum_toFinset _ hseg_nd]
            have hst2_steps : st2.steps = st.steps + segVerts.length + qSteps := by
              simp only [st2, st1, hp_st]
            have hbud_st2 : stateBudget rg st2 = segBudget hld recLog + stateBudget rg st +
                segVerts.length + ∑ w ∈ segVerts.toFinset, (rg.extraAdj w).length := by
              rw [stateBudget_eq, stateBudget_eq]
              simp only [st2, st1, hp_log, List.map_cons, List.sum_cons]
              rw [hcard_union, hsum_extra_union]
              omega
            rw [segBudget_eq] at hbud_st2
            dsimp only [recLog] at hbud_st2
            omega
          -- Key helper: once every `d' ∈ [loSeg, hiSeg]` at least as close to `y` as `d` has had
          -- `L d'` visited in `stM`, and `stM` preserves connected paths outside `st2.visited`,
          -- EVERY `G'`-neighbor of `w_d` is in `stM.visited`!
          have hwd_complete : ∀ (stM : RerootState ({v : V // v ∈ active} ⊕ E)),
              st2.visited ⊆ stM.visited →
              (∀ (P : List ({v : V // v ∈ active} ⊕ E)),
                (∀ i (hi : i + 1 < P.length), rg.G'.Adj P[i] P[i + 1]) →
                (∀ z ∈ P, z ∉ st2.visited) →
                (∃ z ∈ P, z ∈ stM.visited) →
                ∀ z ∈ P, z ∈ stM.visited) →
              ∀ (d : ℕ) (hd_lo : loSeg ≤ d) (hd_hi : d ≤ hiSeg),
                (∀ d', loSeg ≤ d' → d' ≤ hiSeg →
                  (if movingDown then d ≤ d' else d' ≤ d) → ∀ u ∈ L d', u ∈ stM.visited) →
                ∀ w, activeOfDfn spd E d = some w → ∀ u, rg.G'.Adj w u → u ∈ stM.visited := by
            intro stM hsubM hpathM d hd_lo hd_hi hL_vis w hact_d u hadj_wu
            by_cases hu_st2 : u ∈ st2.visited
            · exact hsubM hu_st2
            · obtain ⟨hd_lt, hda, rfl⟩ := activeOfDfn_some_inv spd hact_d
              cases u with
              | inr e' =>
                have hex := rg.adj_extra_right _ e' hadj_wu
                apply hL_vis d hd_lo hd_hi (by cases movingDown <;> simp)
                dsimp only [L, reduced]
                rw [computeReducedAL_list_eq]
                simp [hact_d, hex]
              | inl u1 =>
                rcases rg.adj_cases_orig _ u1 hadj_wu with ⟨hG_adj, hall⟩ | hex
                · rcases (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2 _ u1.1 hG_adj with
                    hdesc | hanc
                  · -- `u1` is a `T`-descendant of `v(d)` outside `[loSeg, hiSeg]`:
                    have hu_not_seg : ¬ (loSeg ≤ hld.dfnVal u1.1 ∧ hld.dfnVal u1.1 ≤ hiSeg) := by
                      intro hIn
                      apply hu_st2
                      simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset, hseg_mem]
                      right
                      exact ⟨hld.dfnVal u1.1, hIn.1, hIn.2, activeOfDfn_eq_some_of_active spd u1⟩
                    have hlo_lt : loSeg < Fintype.card V :=
                      lt_of_le_of_lt (le_trans hlo_le_hi (le_trans hhi_le_cur hcurHi_hi))
                        (spd.hi_lt ν hν_nd)
                    have hhi_lt : hiSeg < Fintype.card V :=
                      lt_of_le_of_lt (le_trans hhi_le_cur hcurHi_hi) (spd.hi_lt ν hν_nd)
                    obtain ⟨hlo_d, _⟩ := spd.isAncestor_of_le_in_node hν_nd
                      (le_trans hν_curLo hlo_ge_cur) hd_lo
                      (le_trans hd_hi (le_trans hhi_le_cur hcurHi_hi))
                    obtain ⟨hlo_hi_anc, hlo_hi_same⟩ := spd.isAncestor_of_le_in_node hν_nd
                      (le_trans hν_curLo hlo_ge_cur) hlo_le_hi (le_trans hhi_le_cur hcurHi_hi)
                    have hlo_u1 : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨loSeg, hlo_lt⟩) u1.1 :=
                      hDFS.isTree.isAncestor_trans hlo_d hdesc
                    have hu1_not_path : u1.1 ∉ (hDFS.isTree.uniquePath
                        (hld.vertexOfDfn ⟨loSeg, hlo_lt⟩) (hld.vertexOfDfn ⟨hiSeg,
                          hhi_lt⟩)).support := by
                      rw [hld.dfn_solidPath_iff hlo_hi_anc hlo_hi_same,
                        hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]
                      exact hu_not_seg
                    have hrange := (hld.dfn_strict_descendants_of_solidPath_iff hlo_hi_anc
                      hlo_hi_same u1.1).mp ⟨hlo_u1, hu1_not_path⟩
                    rw [hld.dfnVal_vertexOfDfn] at hrange
                    have hu_lt := hld.dfnVal_lt_card u1.1
                    have hu_act : hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩ ∈ active := by
                      rw [hld.vertexOfDfn_dfnVal]; exact u1.2
                    have hG_symm : G.Adj (hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩)
                        (hld.vertexOfDfn ⟨d, hd_lt⟩) := by
                      rw [hld.vertexOfDfn_dfnVal]; exact hG_adj.symm
                    have hanc_d : hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨d, hd_lt⟩)
                        (hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩) := by
                      rw [hld.vertexOfDfn_dfnVal]; exact hdesc
                    have hall_symm : isAllowed (hld.dfnVal u1.1) d = true := by
                      rw [rg.isAllowed_symm]
                      simpa [hld.dfnVal_vertexOfDfn] using hall
                    obtain ⟨wBest, hwB_lo, hwB_hi, hcloser, hmem_desc⟩ :=
                      hdesc_L_cov (hld.dfnVal u1.1) hrange.1 hrange.2 hu_lt hu_act d hd_lo hd_hi
                        hd_lt hG_symm hanc_d hall_symm
                    have hu1_eq : (Sum.inl ⟨hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩, hu_act⟩ :
                        {v : V // v ∈ active} ⊕ E) = Sum.inl u1 := by
                      congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal u1.1
                    rw [hu1_eq] at hmem_desc
                    apply hL_vis wBest hwB_lo hwB_hi hcloser
                    dsimp only [L, reduced]
                    rw [computeReducedAL_list_eq]
                    simp only [List.mem_append]
                    exact Or.inl (Or.inr hmem_desc)
                  · -- `u1` is a strict `T`-ancestor of `v(d)` outside `st2.visited`:
                    have hu_lt := hld.dfnVal_lt_card u1.1
                    have hu_ne_d : u1.1 ≠ hld.vertexOfDfn ⟨d, hd_lt⟩ := by
                      intro hEq; apply hu_st2
                      have h1 : (Sum.inl u1 : {v : V // v ∈ active} ⊕ E) =
                          Sum.inl ⟨hld.vertexOfDfn ⟨d, hd_lt⟩, hda⟩ := by
                        congr 1; exact Subtype.ext hEq
                      rw [h1]
                      simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset, hseg_mem]
                      exact Or.inr ⟨d, hd_lo, hd_hi, hact_d⟩
                    have hu_dfn_lt : hld.dfnVal u1.1 < d := by
                      have h := hld.dfnVal_lt_of_isAncestor_ne hanc hu_ne_d
                      rw [hld.dfnVal_vertexOfDfn] at h; exact h
                    -- Locate the unvisited interval `iv ∈ ancIntervals` containing `dfn u1`!
                    have hiv_ex : ∃ (μ : ℕ) (hμ : μ ∈ spd.nodes) (iv : ℕ × ℕ)
                        (hμ1 : μ ≤ iv.1) (hiv2 : iv.2 ≤ spd.hiDfn μ),
                        iv ∈ ancIntervals ∧
                        iv.1 ≤ hld.dfnVal u1.1 ∧ hld.dfnVal u1.1 ≤ iv.2 ∧
                        (∀ (t : ℕ) (ht1 : iv.1 ≤ t) (ht2 : t ≤ iv.2) (ht : t < Fintype.card V),
                          Sum.inl ⟨hld.vertexOfDfn ⟨t, ht⟩,
                            spd.mem_active_of_in_node μ hμ t (le_trans hμ1 ht1)
                              (le_trans ht2 hiv2) ht⟩ ∉
                            st2.visited) := by
                      have hnode_d : spd.nodeOf (hld.vertexOfDfn ⟨d, hd_lt⟩) = ν :=
                        spd.nodeOf_of_in_node ν hν_nd d (by omega) (by omega) hd_lt
                      rcases spd.anc_des_prop u1.1 u1.2 (hld.vertexOfDfn ⟨d, hd_lt⟩) hda hanc with
                        hsame_nd | hanc_nd
                      · -- `u1` lies in the SAME node `ν`, hence in the untraversed upper part!
                        rw [hnode_d] at hsame_nd
                        have hu_in_ν := spd.dfn_in_node u1.1 u1.2
                        rw [hsame_nd] at hu_in_ν
                        have hrem2 := hinv2.2.2.2.1 ν hν_nd
                        have hrem_nu : st2.pathRem ν = newRem := by simp [st2, st1]
                        rw [hrem_nu] at hrem2
                        cases hnr : newRem with
                        | none =>
                          rw [hnr] at hrem2
                          exfalso
                          have hv := hrem2 (hld.dfnVal u1.1) hu_in_ν.1 hu_in_ν.2 hu_lt
                          have heq : (Sum.inl ⟨hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩,
                              spd.mem_active_of_in_node ν hν_nd _ hu_in_ν.1 hu_in_ν.2 hu_lt⟩ :
                              {v : V // v ∈ active} ⊕ E) = Sum.inl u1 := by
                            congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal u1.1
                          rw [heq] at hv; exact hu_st2 hv
                        | some iv0 =>
                          rcases iv0 with ⟨a0, b0⟩
                          rw [hnr] at hrem2
                          have hu_in_iv : a0 ≤ hld.dfnVal u1.1 ∧ hld.dfnVal u1.1 ≤ b0 := by
                            have hiff := hrem2.2.2.2 (hld.dfnVal u1.1) hu_in_ν.1 hu_in_ν.2 hu_lt
                            have heq : (Sum.inl ⟨hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩,
                                spd.mem_active_of_in_node ν hν_nd _ hu_in_ν.1 hu_in_ν.2 hu_lt⟩ :
                                {v : V // v ∈ active} ⊕ E) = Sum.inl u1 := by
                              congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal u1.1
                            rw [heq] at hiff; exact hiff.mp hu_st2
                          have hmd_t : movingDown = true := by
                            by_contra hmd_f
                            have hmd_eq : movingDown = false := Bool.eq_false_iff.mpr hmd_f
                            dsimp only [newRem] at hnr
                            simp only [hmd_eq, Bool.false_eq_true, ↓reduceIte] at hnr
                            split_ifs at hnr with hlt
                            have hEq := Option.some.inj hnr
                            have ha0 : a0 = xDfn + 1 := congrArg Prod.fst hEq.symm
                            have hhi_eq : hiSeg = xDfn := by simp [hiSeg, hmd_eq]
                            omega
                          have hiv_mem : (a0, b0) ∈ ancIntervals := by
                            dsimp only [ancIntervals]; simp [hmd_t, hnr]
                          exact ⟨ν, hν_nd, (a0, b0), hrem2.1, hrem2.2.2.1, hiv_mem, hu_in_iv.1,
                            hu_in_iv.2, fun t ht1 ht2 ht ↦
                              (hrem2.2.2.2 t (by omega) (by omega) ht).mpr ⟨ht1, ht2⟩⟩
                      · -- `u1` lies in a strict ancestor node `μ ∈ spd.ancNodes ν`!
                        rw [hnode_d] at hanc_nd
                        set μ := spd.nodeOf u1.1
                        have hμ_nd : μ ∈ spd.nodes := spd.nodeOf_mem u1.1 u1.2
                        have hu_in_μ := spd.dfn_in_node u1.1 u1.2
                        have hrem2 := hinv2.2.2.2.1 μ hμ_nd
                        cases hrmμ : st2.pathRem μ with
                        | none =>
                          rw [hrmμ] at hrem2
                          exfalso
                          have hv := hrem2 (hld.dfnVal u1.1) hu_in_μ.1 hu_in_μ.2 hu_lt
                          have heq : (Sum.inl ⟨hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩,
                              spd.mem_active_of_in_node μ hμ_nd _ hu_in_μ.1 hu_in_μ.2 hu_lt⟩ :
                              {v : V // v ∈ active} ⊕ E) = Sum.inl u1 := by
                            congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal u1.1
                          rw [heq] at hv; exact hu_st2 hv
                        | some iv0 =>
                          rcases iv0 with ⟨a0, b0⟩
                          rw [hrmμ] at hrem2
                          have hu_in_iv : a0 ≤ hld.dfnVal u1.1 ∧ hld.dfnVal u1.1 ≤ b0 := by
                            have hiff := hrem2.2.2.2 (hld.dfnVal u1.1) hu_in_μ.1 hu_in_μ.2 hu_lt
                            have heq : (Sum.inl ⟨hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩,
                                spd.mem_active_of_in_node μ hμ_nd _ hu_in_μ.1 hu_in_μ.2 hu_lt⟩ :
                                {v : V // v ∈ active} ⊕ E) = Sum.inl u1 := by
                              congr 1; apply Subtype.ext; exact hld.vertexOfDfn_dfnVal u1.1
                            rw [heq] at hiff; exact hiff.mp hu_st2
                          have hiv_base : (a0, b0) ∈ baseAncs :=
                            List.mem_filterMap.mpr ⟨μ, hanc_nd, hrmμ⟩
                          have hiv_mem : (a0, b0) ∈ ancIntervals := by
                            dsimp only [ancIntervals]
                            cases movingDown with
                            | false => exact hiv_base
                            | true =>
                              cases newRem with
                              | none => exact hiv_base
                              | some _ => exact List.mem_cons_of_mem _ hiv_base
                          exact ⟨μ, hμ_nd, (a0, b0), hrem2.1, hrem2.2.2.1, hiv_mem, hu_in_iv.1,
                            hu_in_iv.2, fun t ht1 ht2 ht ↦
                              (hrem2.2.2.2 t (by omega) (by omega) ht).mpr ⟨ht1, ht2⟩⟩
                    obtain ⟨μ, hμ_nd, iv, hμ_iv1, hiv2_μ, hiv_mem, hu_ge, hu_le, hiv_unvis⟩ :=
                      hiv_ex
                    have hG_adj' : G.Adj (hld.vertexOfDfn ⟨d, hd_lt⟩)
                        (hld.vertexOfDfn ⟨hld.dfnVal u1.1, hu_lt⟩) := by
                      rw [hld.vertexOfDfn_dfnVal]; exact hG_adj
                    have hall' : isAllowed d (hld.dfnVal u1.1) = true := by
                      simpa [hld.dfnVal_vertexOfDfn] using hall
                    obtain ⟨zDfn, hz1, hz2, hz_lt, hza, hz_in_anc⟩ :=
                      hanc_L_cov d ((mem_segDfns_iff hlo_le_hi movingDown).mpr ⟨hd_lo, hd_hi⟩)
                        hd_lt iv hiv_mem (hld.dfnVal u1.1) hu_ge hu_le hu_lt hG_adj' hall'
                    have hz_vis_M : Sum.inl ⟨hld.vertexOfDfn ⟨zDfn, hz_lt⟩, hza⟩ ∈ stM.visited := by
                      apply hL_vis d hd_lo hd_hi (by cases movingDown <;> simp)
                      dsimp only [L, reduced]
                      rw [computeReducedAL_list_eq]
                      simp only [List.mem_append]
                      exact Or.inl (Or.inl hz_in_anc)
                    -- Apply connected-path absorption along `P = ivPath iv.1 iv.2`!
                    obtain ⟨_, _, _, hP_mem, hP_adj⟩ :=
                      segVerts_spec (E := E) spd rg hμ_nd hμ_iv1 (le_trans hu_ge hu_le) hiv2_μ true
                    set P := (segDfns iv.1 iv.2 true).filterMap (activeOfDfn spd E)
                    have hP_unv : ∀ z ∈ P, z ∉ st2.visited := by
                      intro z hz
                      obtain ⟨t, ht1, ht2, hact_t⟩ := (hP_mem z).mp hz
                      obtain ⟨ht_lt, _, rfl⟩ := activeOfDfn_some_inv spd hact_t
                      exact hiv_unvis t ht1 ht2 ht_lt
                    have hz_in_P : Sum.inl ⟨hld.vertexOfDfn ⟨zDfn, hz_lt⟩, hza⟩ ∈ P :=
                      (hP_mem _).mpr ⟨zDfn, hz1, hz2,
                        activeOfDfn_eq_some spd hμ_nd (by omega) (by omega)⟩
                    have hu_in_P : Sum.inl u1 ∈ P :=
                      (hP_mem _).mpr ⟨hld.dfnVal u1.1, hu_ge, hu_le,
                        activeOfDfn_eq_some_of_active spd u1⟩
                    exact hpathM P hP_adj hP_unv ⟨_, hz_in_P, hz_vis_M⟩ (Sum.inl u1) hu_in_P
                · apply hL_vis d hd_lo hd_hi (by cases movingDown <;> simp)
                  dsimp only [L, reduced]
                  rw [computeReducedAL_list_eq]
                  simp [hact_d, hex]
          -- Step 3: suffix induction on `dfns.reverse`!
          have hfold_seg : ∀ (pref rem : List ℕ),
              pref ++ rem = dfns.reverse →
              ∀ (stA : RerootState ({v : V // v ∈ active} ⊕ E)),
                RerootInv spd rg useFC fc r' stA →
                st2.visited ⊆ stA.visited →
                (∀ w ∈ st2.visited, stA.parent w = st2.parent w ∧ stA.depth w = st2.depth w) →
                (∀ d ∈ pref, ∀ u ∈ L d, u ∈ stA.visited) →
                (∀ (P : List ({v : V // v ∈ active} ⊕ E)),
                  (∀ i (hi : i + 1 < P.length), rg.G'.Adj P[i] P[i + 1]) →
                  (∀ z ∈ P, z ∉ st2.visited) →
                  (∃ z ∈ P, z ∈ stA.visited) →
                  ∀ z ∈ P, z ∈ stA.visited) →
                let stB := rem.foldl (fun acc d ↦
                  match activeOfDfn spd E d with
                  | none => acc
                  | some w =>
                    (L d).foldl (fun acc' u ↦
                      let acc'' := { acc' with steps := acc'.steps + 1 }
                      if u ∈ acc''.visited then acc''
                      else rerootGo spd rg useFC fc fuel u (some w) (acc''.depth w +
                        1) acc'') acc) stA
                RerootInv spd rg useFC fc r' stB ∧
                stB.steps + stateBudget rg stA ≤
                  stA.steps + (rem.map (fun d ↦ (L d).length)).sum + stateBudget rg stB ∧
                stA.visited ⊆ stB.visited ∧
                (∀ z ∈ stA.visited, stB.parent z = stA.parent z ∧ stB.depth z = stA.depth z) ∧
                (∀ z ∈ stB.visited, z ∉ stA.visited →
                  ∃ d ∈ rem, ∃ w, activeOfDfn spd E d = some w ∧ ParentAnc stB.parent w z) ∧
                (∀ z ∈ stB.visited, z ∉ stA.visited → ∀ u, rg.G'.Adj z u → u ∈ stB.visited) ∧
                (∀ a ∈ stB.visited, a ∉ stA.visited → ∀ b ∈ stB.visited, b ∉ stA.visited →
                  rg.G'.Adj a b → ParentAnc stB.parent a b ∨ ParentAnc stB.parent b a) ∧
                (∀ d ∈ rem, ∀ w, activeOfDfn spd E d = some w → ∀ u, rg.G'.Adj w u →
                  u ∈ stB.visited) ∧
                (∀ d ∈ rem, ∀ w, activeOfDfn spd E d = some w →
                  ∀ z ∈ stB.visited, z ∉ stA.visited → rg.G'.Adj w z →
                  ParentAnc stB.parent w z) := by
            intro pref rem
            induction rem generalizing pref with
            | nil =>
              intro _ stA hinvA _ _ _ _
              exact ⟨hinvA, by simp, Finset.Subset.refl _, fun _ _ ↦ ⟨rfl, rfl⟩,
                fun _ h1 h2 ↦ (h2 h1).elim, fun _ h1 h2 ↦ (h2 h1).elim,
                fun _ h1 h2 ↦ (h2 h1).elim, fun _ h ↦ (List.not_mem_nil h).elim,
                fun _ h ↦ (List.not_mem_nil h).elim⟩
            | cons d rest ih_r =>
              intro hsplit stA hinvA hsubA hagrA hprefA hpathA
              have hd_mem_dfns : d ∈ dfns := by
                have hm : d ∈ dfns.reverse := by rw [← hsplit]; simp
                exact List.mem_reverse.mp hm
              have ⟨hd_lo, hd_hi⟩ := (mem_segDfns_iff hlo_le_hi movingDown).mp hd_mem_dfns
              have hact_d_ex : ∃ w, activeOfDfn spd E d = some w :=
                ⟨_, activeOfDfn_eq_some spd hν_nd (by omega) (by omega)⟩
              obtain ⟨wd, hact_d⟩ := hact_d_ex
              have hwd_st2 : wd ∈ st2.visited := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset, hseg_mem]
                exact Or.inr ⟨d, hd_lo, hd_hi, hact_d⟩
              have hfuelA : Fintype.card ({v : V // v ∈ active} ⊕ E) - stA.visited.card ≤ fuel := by
                have hc1 : st.visited.card + segVerts.length = st2.visited.card := by
                  have hdisj : Disjoint st.visited segVerts.toFinset := by
                    rw [Finset.disjoint_left]; intro z hz1 hz2
                    exact hseg_unvis z (List.mem_toFinset.mp hz2) hz1
                  simp only [st2, st1, hp_vis, Finset.card_union_of_disjoint hdisj,
                    List.toFinset_card_of_nodup hseg_nd]
                have hc2 : st2.visited.card ≤ stA.visited.card := Finset.card_le_card hsubA
                omega
              set stM := (L d).foldl (fun acc' u ↦
                let acc'' := { acc' with steps := acc'.steps + 1 }
                if u ∈ acc''.visited then acc''
                else rerootGo spd rg useFC fc fuel u (some wd) (acc''.depth wd + 1) acc'') stA
              obtain ⟨hM_inv, hM_st, hM_sub, hM_agr, hM_Ld, hM_anc, hM_comp, hM_nc, hM_path⟩ :=
                hfold_nbrs wd (L d) stA hfuelA hinvA (hsubA hwd_st2)
                  (hL_adj d hd_mem_dfns wd hact_d)
              have hsub2M : st2.visited ⊆ stM.visited := Finset.Subset.trans hsubA hM_sub
              have hpath2M : ∀ (P : List ({v : V // v ∈ active} ⊕ E)),
                  (∀ i (hi : i + 1 < P.length), rg.G'.Adj P[i] P[i + 1]) →
                  (∀ z ∈ P, z ∉ st2.visited) →
                  (∃ z ∈ P, z ∈ stM.visited) →
                  ∀ z ∈ P, z ∈ stM.visited := by
                intro P hP hunv2 ⟨z0, hz0P, hz0M⟩
                by_cases hexA : ∃ z ∈ P, z ∈ stA.visited
                · intro z hzP; exact hM_sub (hpathA P hP hunv2 hexA z hzP)
                · push Not at hexA; exact hM_path P hP hexA ⟨z0, hz0P, hz0M⟩
              -- Every `d' ∈ [loSeg, hiSeg]` at least as close to `y` as `d` lies in `pref ++ [d]`!
              have hcloser_in_pref : ∀ d', loSeg ≤ d' → d' ≤ hiSeg →
                  (if movingDown then d ≤ d' else d' ≤ d) → d' ∈ pref ++ [d] := by
                intro d' hd'1 hd'2 hcl
                have hd'_rev : d' ∈ dfns.reverse :=
                  List.mem_reverse.mpr ((mem_segDfns_iff hlo_le_hi movingDown).mpr ⟨hd'1, hd'2⟩)
                have hnd_rev : (pref ++ d :: rest).Nodup := by
                  rw [hsplit]; exact List.nodup_reverse.mpr (nodup_segDfns loSeg hiSeg movingDown)
                have hlen_rev : dfns.reverse.length = hiSeg - loSeg + 1 := by
                  rw [List.length_reverse, length_segDfns]
                have hget_rev : ∀ k (hk : k < dfns.reverse.length),
                    dfns.reverse[k] = if movingDown then hiSeg - k else loSeg + k := by
                  intro k hk
                  rw [List.getElem_reverse, getElem_segDfns hlo_le_hi movingDown]
                  rw [length_segDfns]
                  cases movingDown <;> simp <;> omega
                obtain ⟨kd, hkd, hkd_eq⟩ :=
                  List.mem_iff_getElem.mp (by rw [← hsplit]; simp : d ∈ dfns.reverse)
                obtain ⟨kd', hkd', hkd'_eq⟩ := List.mem_iff_getElem.mp hd'_rev
                have hkd_pos : kd = pref.length := by
                  have h1 : (pref ++ d :: rest)[pref.length]'(by simp) = d := by simp
                  have h2 : dfns.reverse[pref.length]'(by rw [← hsplit]; simp) = d := by
                    simpa [hsplit] using h1
                  have hnd_r := List.nodup_iff_injective_getElem.mp
                    (List.nodup_reverse.mpr (nodup_segDfns loSeg hiSeg movingDown))
                  exact congrArg Fin.val (hnd_r (a₁ := ⟨kd, hkd⟩)
                    (a₂ := ⟨pref.length, by rw [← hsplit]; simp⟩) (hkd_eq.trans h2.symm))
                have hkd'_le : kd' ≤ kd := by
                  rw [hget_rev kd hkd] at hkd_eq
                  rw [hget_rev kd' hkd'] at hkd'_eq
                  by_cases hmd : movingDown = true
                  · simp only [hmd, ↓reduceIte] at hcl hkd_eq hkd'_eq; omega
                  · have hmdf : movingDown = false := Bool.eq_false_iff.mpr hmd
                    simp only [hmdf, Bool.false_eq_true, ↓reduceIte] at hcl hkd_eq hkd'_eq; omega
                have hmem_pre : d' ∈ (pref ++ [d]) := by
                  have hlt : kd' < (pref ++ [d]).length := by simp; omega
                  have hlen_sp : (pref ++ d :: rest).length = dfns.reverse.length :=
                    congrArg List.length hsplit
                  have hkd'_sp : kd' < (pref ++ d :: rest).length := by omega
                  have hrev_sp : dfns.reverse[kd']'hkd' = (pref ++ d :: rest)[kd']'hkd'_sp := by
                    have hcongr : ∀ {l1 l2 : List ℕ} (he : l1 = l2) (i : ℕ)
                        (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 := by
                      intro l1 l2 he i h1 h2; subst he; rfl
                    exact hcongr hsplit.symm kd' hkd' hkd'_sp
                  have heq_el : (pref ++ [d])[kd']'hlt = dfns.reverse[kd']'hkd' := by
                    rw [hrev_sp]
                    by_cases hltp : kd' < pref.length
                    · rw [List.getElem_append_left hltp, List.getElem_append_left hltp]
                    · have hEqk : kd' = pref.length := by omega
                      subst hEqk; simp
                  rw [← hkd'_eq, ← heq_el]
                  exact List.getElem_mem hlt
                exact hmem_pre
              have hwd_all_vis_M : ∀ u, rg.G'.Adj wd u → u ∈ stM.visited := by
                intro u hadj
                refine hwd_complete stM hsub2M hpath2M d hd_lo hd_hi ?_ wd hact_d u hadj
                intro d' hd'1 hd'2 hcl u' hu'
                have hm := hcloser_in_pref d' hd'1 hd'2 hcl
                rw [List.mem_append, List.mem_singleton] at hm
                rcases hm with hp | rfl
                · exact hM_sub (hprefA d' hp u' hu')
                · exact hM_Ld u' hu'
              have hsplit' : (pref ++ [d]) ++ rest = dfns.reverse := by
                simpa [List.append_assoc] using hsplit
              obtain ⟨hB_inv, hB_st, hB_sub, hB_agr, hB_anc, hB_comp, hB_nc, hB_dcomp, hB_danc⟩ :=
                ih_r (pref ++ [d]) hsplit' stM hM_inv hsub2M
                  (fun w hw ↦ ⟨(hM_agr w (hsubA hw)).1.trans (hagrA w hw).1,
                    (hM_agr w (hsubA hw)).2.trans (hagrA w hw).2⟩)
                  (fun d' hd' u hu ↦ by
                    rw [List.mem_append, List.mem_singleton] at hd'
                    rcases hd' with hp | rfl
                    · exact hM_sub (hprefA d' hp u hu)
                    · exact hM_Ld u hu)
                  hpath2M
              set stB := rest.foldl (fun acc d' ↦
                match activeOfDfn spd E d' with
                | none => acc
                | some w =>
                  (L d').foldl (fun acc' u ↦
                    let acc'' := { acc' with steps := acc'.steps + 1 }
                    if u ∈ acc''.visited then acc''
                    else rerootGo spd rg useFC fc fuel u (some w) (acc''.depth w +
                      1) acc'') acc) stM
              have hpar_M_to_B : ∀ a b, stM.parent a = some b → stB.parent a = some b :=
                fun a b hab ↦ by
                have ha_vis : a ∈ stM.visited := (hM_inv.1 a b hab).2.1
                rw [(hB_agr a ha_vis).1, hab]
              have hpar_2_to_B : ∀ a b, st2.parent a = some b → stB.parent a = some b :=
                fun a b hab ↦ by
                have ha_vis : a ∈ st2.visited := (hinv2.1 a b hab).2.1
                rw [(hB_agr a (hsub2M ha_vis)).1, (hM_agr a (hsubA ha_vis)).1, (hagrA a ha_vis).1,
                  hab]
              -- Order property on `d :: rest`: for every `d0 ∈ d :: rest` with `w0`, `ParentAnc
              -- st2.parent w0 wd`!
              have hanc_seg : ∀ d0 ∈ d :: rest, ∀ w0, activeOfDfn spd E d0 = some w0 →
                  ParentAnc stB.parent w0 wd := by
                intro d0 hd0 w0 hact0
                have hnd_r := List.nodup_iff_injective_getElem.mp
                  (List.nodup_reverse.mpr (nodup_segDfns loSeg hiSeg movingDown))
                obtain ⟨i0, hi0, hi0_eq⟩ := List.mem_iff_getElem.mp
                  (by rw [← hsplit]; exact List.mem_append_right pref hd0 : d0 ∈ dfns.reverse)
                obtain ⟨id, hid, hid_eq⟩ := List.mem_iff_getElem.mp
                  (by rw [← hsplit]; simp : d ∈ dfns.reverse)
                have hid_le_i0 : id ≤ i0 := by
                  have h1 : dfns.reverse[pref.length]'(by rw [← hsplit]; simp) = d := by
                    simpa [hsplit] using (by simp : (pref ++ d :: rest)[pref.length]'(by simp) = d)
                  have hid_eq_p : id = pref.length := congrArg Fin.val (hnd_r (a₁ := ⟨id, hid⟩)
                    (a₂ := ⟨pref.length, by rw [← hsplit]; simp⟩) (hid_eq.trans h1.symm))
                  obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hd0
                  have hk_lt_sp : pref.length + k < (pref ++ d :: rest).length := by
                    simp only [List.length_append, List.length_cons] at hk ⊢; omega
                  have hk_lt_rev : pref.length + k < dfns.reverse.length := by
                    rw [← hsplit]; exact hk_lt_sp
                  have h2 : dfns.reverse[pref.length + k]'hk_lt_rev = d0 := by
                    have h3 : (pref ++ d :: rest)[pref.length + k]'hk_lt_sp =
                      (d :: rest)[k]'hk := by
                      rw [List.getElem_append_right (Nat.le_add_right _ _)]
                      simp
                    simpa [hsplit, hk_eq] using h3
                  have hi0_eq_pk : i0 = pref.length + k := congrArg Fin.val (hnd_r (a₁ := ⟨i0, hi0⟩)
                    (a₂ := ⟨pref.length + k, hk_lt_rev⟩) (hi0_eq.trans h2.symm))
                  omega
                -- In `dfns` (unreversed), `d0` is at index `j0 = len - 1 - i0 ≤ len - 1 - id = jd`!
                have hlen_d : dfns.length = segVerts.length := by rw [length_segDfns, hseg_len]
                set j0 := dfns.length - 1 - i0
                set jd := dfns.length - 1 - id
                have hj0_lt : j0 < segVerts.length := by rw [← hlen_d]; simp at hi0; omega
                have hjd_lt : jd < segVerts.length := by rw [← hlen_d]; simp at hid; omega
                have hj0_le_jd : j0 ≤ jd := by simp at hi0 hid; omega
                have hj0_d : j0 < dfns.length := by rw [hlen_d]; exact hj0_lt
                have hjd_d : jd < dfns.length := by rw [hlen_d]; exact hjd_lt
                have hget_dfns_j0 : dfns[j0]'hj0_d = d0 := by
                  simpa [j0, List.getElem_reverse] using hi0_eq
                have hget_dfns_jd : dfns[jd]'hjd_d = d := by
                  simpa [jd, List.getElem_reverse] using hid_eq
                have hv_j0 : segVerts[j0]'hj0_lt = w0 := by
                  obtain ⟨h1, h2, hget⟩ := hseg_get j0 hj0_d hj0_lt
                  have hact_j0 : activeOfDfn spd E d0 =
                      some (Sum.inl ⟨hld.vertexOfDfn ⟨dfns[j0]'hj0_d, h1⟩, h2⟩) := by
                    rw [← hget_dfns_j0]; exact activeOfDfn_eq_some_of_mem spd h1 h2
                  rw [hget]; exact (Option.some.inj (hact_j0.symm.trans hact0))
                have hv_jd : segVerts[jd]'hjd_lt = wd := by
                  obtain ⟨h1, h2, hget⟩ := hseg_get jd hjd_d hjd_lt
                  have hact_jd : activeOfDfn spd E d =
                      some (Sum.inl ⟨hld.vertexOfDfn ⟨dfns[jd]'hjd_d, h1⟩, h2⟩) := by
                    rw [← hget_dfns_jd]; exact activeOfDfn_eq_some_of_mem spd h1 h2
                  rw [hget]; exact (Option.some.inj (hact_jd.symm.trans hact_d))
                have hanc_2 : ParentAnc st2.parent w0 wd := by
                  rw [← hv_j0, ← hv_jd]
                  exact hp_anc j0 hj0_lt jd hjd_lt hj0_le_jd
                exact parentAnc_mono hpar_2_to_B hanc_2
              -- Assemble the 9 postconditions for `d :: rest`!
              simp only [List.foldl_cons, hact_d]
              refine ⟨hB_inv, ?_,
                Finset.Subset.trans hM_sub hB_sub,
                fun z hz ↦ ⟨(hB_agr z (hM_sub hz)).1.trans (hM_agr z hz).1,
                  (hB_agr z (hM_sub hz)).2.trans (hM_agr z hz).2⟩,
                fun z hz hnz ↦ ?_, fun z hz hnz u hadj ↦ ?_,
                fun a ha hna b hb hnb hadj ↦ ?_, fun d0 hd0 w0 hact0 u hadj ↦ ?_,
                fun d0 hd0 w0 hact0 z hz hnz hadj ↦ ?_⟩
              · change stB.steps + stateBudget rg stA ≤
                  stA.steps + ((d :: rest).map (fun d' ↦ (L d').length)).sum + stateBudget rg stB
                change stM.steps + stateBudget rg stA ≤
                  stA.steps + (L d).length + stateBudget rg stM at hM_st
                change stB.steps + stateBudget rg stM ≤
                  stM.steps + (rest.map (fun d' ↦ (L d').length)).sum + stateBudget rg stB at hB_st
                simp only [List.map_cons, List.sum_cons]
                omega
              · by_cases hzM : z ∈ stM.visited
                · exact ⟨d, List.mem_cons_self, wd, hact_d,
                  parentAnc_mono hpar_M_to_B (hM_anc z hzM hnz)⟩
                · obtain ⟨d', hd', w', hact', hanc'⟩ := hB_anc z hz hzM
                  exact ⟨d', List.mem_cons_of_mem d hd', w', hact', hanc'⟩
              · by_cases hzM : z ∈ stM.visited
                · exact hB_sub (hM_comp z hzM hnz u hadj)
                · exact hB_comp z hz hzM u hadj
              · by_cases haM : a ∈ stM.visited <;> by_cases hbM : b ∈ stM.visited
                · rcases hM_nc a haM hna b hbM hnb hadj with h1 | h2
                  · exact Or.inl (parentAnc_mono hpar_M_to_B h1)
                  · exact Or.inr (parentAnc_mono hpar_M_to_B h2)
                · exact (hbM (hM_comp a haM hna b hadj)).elim
                · exact (haM (hM_comp b hbM hnb a hadj.symm)).elim
                · exact hB_nc a ha haM b hb hbM hadj
              · rcases List.mem_cons.mp hd0 with rfl | hd_rest
                · have hEq : w0 = wd := Option.some.inj (hact0.symm.trans hact_d)
                  subst hEq; exact hB_sub (hwd_all_vis_M u hadj)
                · exact hB_dcomp d0 hd_rest w0 hact0 u hadj
              · by_cases hzM : z ∈ stM.visited
                · have hw0_wd := hanc_seg d0 hd0 w0 hact0
                  have hwd_z := parentAnc_mono hpar_M_to_B (hM_anc z hzM hnz)
                  exact parentAnc_trans hw0_wd hwd_z
                · rcases List.mem_cons.mp hd0 with rfl | hd_rest
                  · have hEq : w0 = wd := Option.some.inj (hact0.symm.trans hact_d)
                    subst hEq; exact (hzM (hwd_all_vis_M z hadj)).elim
                  · exact hB_danc d0 hd_rest w0 hact0 z hz hzM hadj
          -- Apply `hfold_seg` with `pref = []`, `rem = dfns.reverse`!
          obtain ⟨hF_inv, hF_st, hF_sub, hF_agr, hF_anc, hF_comp, hF_nc, hF_dcomp, hF_danc⟩ :=
            hfold_seg [] dfns.reverse rfl st2 hinv2 (Finset.Subset.refl _)
              (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ h ↦ (List.not_mem_nil h).elim)
              (fun P _ hunv ⟨z, hzP, hzV⟩ ↦ (hunv z hzP hzV).elim)
          rw [rerootGo_succ_inl spd rg useFC fc fuel v hv par dep hx_vis hrm]
          set stF := dfns.reverse.foldl (fun acc d ↦
            match activeOfDfn spd E d with
            | none => acc
            | some w =>
              (L d).foldl (fun acc' u ↦
                let acc'' := { acc' with steps := acc'.steps + 1 }
                if u ∈ acc''.visited then acc''
                else rerootGo spd rg useFC fc fuel u (some w) (acc''.depth w + 1) acc'') acc) st2
          change RerootInv spd rg useFC fc r' stF ∧
            stF.steps + stateBudget rg st ≤ st.steps + stateBudget rg stF ∧
            st.visited ⊆ stF.visited ∧
            Sum.inl ⟨v, hv⟩ ∈ stF.visited ∧
            (Sum.inl ⟨v, hv⟩ ∉ st.visited → stF.parent (Sum.inl ⟨v, hv⟩) = par) ∧
            (∀ w ∈ st.visited, stF.parent w = st.parent w ∧ stF.depth w = st.depth w) ∧
            (∀ w ∈ stF.visited, w ∉ st.visited → ParentAnc stF.parent (Sum.inl ⟨v, hv⟩) w) ∧
            (∀ w ∈ stF.visited, w ∉ st.visited → ∀ u, rg.G'.Adj w u → u ∈ stF.visited) ∧
            (∀ a ∈ stF.visited, a ∉ st.visited → ∀ b ∈ stF.visited, b ∉ st.visited →
              rg.G'.Adj a b → ParentAnc stF.parent a b ∨ ParentAnc stF.parent b a)
          change stF.steps + stateBudget rg st2 ≤
            st2.steps + (dfns.reverse.map (fun d ↦ (L d).length)).sum + stateBudget rg stF at hF_st
          change ∀ z ∈ st2.visited,
            stF.parent z = st2.parent z ∧ stF.depth z = st2.depth z at hF_agr
          have hpar_2_to_F : ∀ a b, st2.parent a = some b → stF.parent a = some b :=
            fun a b hab ↦ by
            have ha_vis : a ∈ st2.visited := (hinv2.1 a b hab).2.1
            rw [(hF_agr a ha_vis).1, hab]
          have hseg_anc_x : ∀ w ∈ segVerts, ParentAnc stF.parent (Sum.inl ⟨v, hv⟩) w := by
            intro w hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            have h0 : segVerts[0]'(by omega) = Sum.inl ⟨v, hv⟩ := by
              rw [← List.head_eq_getElem_zero hseg_ne, hseg_head]
            rw [← h0]
            exact parentAnc_mono hpar_2_to_F (hp_anc 0 (by omega) j hj (Nat.zero_le j))
          have hsub_st_2 : st.visited ⊆ st2.visited := by
            simp only [st2, st1, hp_vis]; exact Finset.subset_union_left
          have hx_in_2 : Sum.inl ⟨v, hv⟩ ∈ st2.visited := by
            simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset]
            exact Or.inr (hseg_head ▸ List.head_mem hseg_ne)
          refine ⟨hF_inv, by omega, Finset.Subset.trans hsub_st_2 hF_sub, hF_sub hx_in_2,
            fun _ ↦ by
              rw [(hF_agr _ hx_in_2).1]
              change stPath.parent (Sum.inl ⟨v, hv⟩) = par
              rw [← hseg_head]; exact hp_head hseg_ne,
            fun w hw ↦ ⟨(hF_agr w (hsub_st_2 hw)).1.trans (hp_agr w hw).1,
              (hF_agr w (hsub_st_2 hw)).2.trans (hp_agr w hw).2⟩,
            fun w hw hnw ↦ ?_, fun w hw hnw u hadj ↦ ?_, fun a ha hna b hb hnb hadj ↦ ?_⟩
          · by_cases hw2 : w ∈ st2.visited
            · have hw_seg : w ∈ segVerts := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at hw2
                exact hw2.resolve_left hnw
              exact hseg_anc_x w hw_seg
            · obtain ⟨d, hd, wd, hact, hanc⟩ := hF_anc w hw hw2
              have hwd_seg : wd ∈ segVerts := by
                have hd' := (mem_segDfns_iff hlo_le_hi movingDown).mp (List.mem_reverse.mp hd)
                exact (hseg_mem wd).mpr ⟨d, hd'.1, hd'.2, hact⟩
              exact parentAnc_trans (hseg_anc_x wd hwd_seg) hanc
          · by_cases hw2 : w ∈ st2.visited
            · have hw_seg : w ∈ segVerts := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at hw2
                exact hw2.resolve_left hnw
              obtain ⟨d, hd1, hd2, hact⟩ := (hseg_mem w).mp hw_seg
              have hd_rev : d ∈ dfns.reverse :=
                List.mem_reverse.mpr ((mem_segDfns_iff hlo_le_hi movingDown).mpr ⟨hd1, hd2⟩)
              exact hF_dcomp d hd_rev w hact u hadj
            · exact hF_comp w hw hw2 u hadj
          · by_cases ha2 : a ∈ st2.visited <;> by_cases hb2 : b ∈ st2.visited
            · have ha_seg : a ∈ segVerts := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at ha2
                exact ha2.resolve_left hna
              have hb_seg : b ∈ segVerts := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at hb2
                exact hb2.resolve_left hnb
              obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_seg
              obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb_seg
              by_cases hle : ia ≤ ib
              · exact Or.inl (parentAnc_mono hpar_2_to_F (hp_anc ia hia ib hib hle))
              · exact Or.inr (parentAnc_mono hpar_2_to_F (hp_anc ib hib ia hia (by omega)))
            · have ha_seg : a ∈ segVerts := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at ha2
                exact ha2.resolve_left hna
              obtain ⟨d, hd1, hd2, hact⟩ := (hseg_mem a).mp ha_seg
              have hd_rev : d ∈ dfns.reverse :=
                List.mem_reverse.mpr ((mem_segDfns_iff hlo_le_hi movingDown).mpr ⟨hd1, hd2⟩)
              exact Or.inl (hF_danc d hd_rev a hact b hb hb2 hadj)
            · have hb_seg : b ∈ segVerts := by
                simp only [st2, st1, hp_vis, Finset.mem_union, List.mem_toFinset] at hb2
                exact hb2.resolve_left hnb
              obtain ⟨d, hd1, hd2, hact⟩ := (hseg_mem b).mp hb_seg
              have hd_rev : d ∈ dfns.reverse :=
                List.mem_reverse.mpr ((mem_segDfns_iff hlo_le_hi movingDown).mpr ⟨hd1, hd2⟩)
              exact Or.inr (hF_danc d hd_rev b hact a ha ha2 hadj.symm)
            · exact hF_nc a ha ha2 b hb hb2 hadj

/-- **Correctness of `Reroot` (`main.tex:336-352`)**: for any connected active graph `rg.G'` and
any target root `r'`, `rerootTree` produces a valid DFS tree `rg.G'.IsDFSTreeAt T* r'`, using
either direct queries (`useFC = false`) or fractionally cascaded queries (`useFC = true`). -/
theorem rerootExec_isDFSTreeAt {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (hconn : rg.G'.Connected)
    (r' : {v : V // v ∈ active} ⊕ E) :
    let fc := (buildCascadedD hDFS hld).1
    rg.G'.IsDFSTreeAt (rerootTree spd rg useFC fc r') r' := by
  classical
  intro fc
  obtain ⟨hinv, _, _, hr'_vis, _, _, _, hcomp, hnc⟩ :=
    rerootGo_spec spd rg useFC r' (Fintype.card ({v : V // v ∈ active} ⊕ E)) r' none 0
      (initRerootState spd E) (by simp)
      (initRerootState_inv spd rg useFC fc r') ⟨rfl, rfl⟩
  set stF := rerootExec spd rg useFC fc r'
  have hall_vis : ∀ w, w ∈ stF.visited := by
    intro w
    obtain ⟨p⟩ := hconn r' w
    have hwalk : ∀ {a b} (q : rg.G'.Walk a b), a ∈ stF.visited → b ∈ stF.visited := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons x y z hadj _ ih =>
        intro hx
        exact ih (hcomp x hx (Finset.notMem_empty x) y hadj)
    exact hwalk p hr'_vis
  have hroot_none : stF.parent r' = none := (hinv.2.2.1 r' hr'_vis).mpr rfl
  have hpar_some : ∀ w, w ≠ r' → ∃ p, stF.parent w = some p := by
    intro w hw
    cases hp : stF.parent w with
    | none => exact (hw ((hinv.2.2.1 w (hall_vis w)).mp hp)).elim
    | some p => exact ⟨p, rfl⟩
  obtain ⟨hT_tree, hT_le, hT_anc⟩ :=
    parentMapGraph_of_option_spec hroot_none hpar_some
      (fun w p hp ↦ (hinv.1 w p hp).1) (fun w p hp ↦ (hinv.1 w p hp).2.2.2)
  rw [isDFSTreeAt_iff_no_cross_edges]
  refine ⟨hT_tree, hT_le, fun u v huv ↦ ?_⟩
  rcases hnc u (hall_vis u) (Finset.notMem_empty u) v (hall_vis v) (Finset.notMem_empty v) huv with
    h1 | h2
  · exact Or.inl (hT_anc u v h1)
  · exact Or.inr (hT_anc v u h2)

/-- **Log and step-budget invariant of `rerootExec`**: exports `RerootInv` and the exact step
budget `stF.steps ≤ stateBudget rg stF` for amortized complexity analysis in `RerootAnalysis`. -/
theorem rerootExec_log_spec {hDFS : G.IsDFSTreeAt T r}
    {hld : HeavyLightDecomp hDFS.isTree r} {active : Finset V} {isAllowed : ℕ → ℕ → Bool}
    (spd : ShallowPathDecomp hDFS hld active isAllowed)
    (rg : RerootGraph hDFS hld active isAllowed E)
    (useFC : Bool) (r' : {v : V // v ∈ active} ⊕ E) :
    let fc := (buildCascadedD hDFS hld).1
    let stF := rerootExec spd rg useFC fc r'
    RerootInv spd rg useFC fc r' stF ∧ stF.steps ≤ stateBudget rg stF := by
  classical
  intro fc stF
  obtain ⟨hinv, hbud, _, _, _, _, _, _, _⟩ :=
    rerootGo_spec spd rg useFC r' (Fintype.card ({v : V // v ∈ active} ⊕ E)) r' none 0
      (initRerootState spd E) (by simp)
      (initRerootState_inv spd rg useFC fc r') ⟨rfl, rfl⟩
  have hbud0 : stateBudget rg (initRerootState spd E) = 0 := by
    simp [stateBudget_eq]
  have hst0 : (initRerootState spd E).steps = 0 := rfl
  refine ⟨hinv, ?_⟩
  have hbud' : stF.steps + 0 ≤ 0 + stateBudget rg stF := by
    simpa [stF, rerootExec_eq_rerootGo, hbud0, hst0] using hbud
  omega

end RerootProofs

end Papers.arxiv_1810_01726

