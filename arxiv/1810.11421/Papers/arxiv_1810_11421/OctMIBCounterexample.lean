module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Blair D. Sullivan, Andrew van
   der Poel, "Mining Maximal Induced Bicliques using Odd Cycle Transversals", arXiv:1810.11421,
   https://arxiv.org/abs/1810.11421. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11421.OctMIBComplete

/-!
# Order-Independent Counterexample to `OCT-MIB` Completeness (`thm:octmibcorrect`)

This module constructs a connected, non-bipartite, isolate-free 24-vertex graph `octCex24Graph`
with odd cycle transversal decomposition `octCex24Decomp` (`L = {12..17}`, `R = {18..23}`,
`O = {0..11}`) and target maximal induced biclique `octCex24A = {0, 1, 2}`,
`octCex24B = {3, 4, 5}` (both contained in `O`), proving that literal `OCT-MIB` (`octmib` from
Appendix B, `sec:octmib`, `main.tex:880-908`) fails to enumerate `s(octCex24A, octCex24B)` for
**every** choice of vertex orderings `ordS`, **every** duplicate-free lists `ls, rs, os`
representing `(L, R, O)`, and **every** tick-cost tuple `(costStep, costExp, costCheck)`.

Combined with `octmib_complete_of_not_both_subset_oct` in `OctMIBComplete.lean`, this shows that
the exact completeness boundary of literal `OCT-MIB` consists of the maximal induced bicliques
contained entirely within `O` (`A ⊆ D.O ∧ B ⊆ D.O`). The complexity-preserving repair
`octmibRepaired` that closes this gap is formalized in `OctMIBRepair.lean`.

## Main definitions

- `Papers.arxiv_1810_11421.octCex24Graph`: 24-vertex counterexample graph on `Fin 24`.
- `Papers.arxiv_1810_11421.octCex24Decomp`: odd cycle transversal decomposition of
  `octCex24Graph`.
- `Papers.arxiv_1810_11421.octCex24A`, `Papers.arxiv_1810_11421.octCex24B`: missed maximal
  induced biclique `{0, 1, 2} × {3, 4, 5}` contained in `O`.

## Main results

- `Papers.arxiv_1810_11421.octCex24Graph_hasNoIsolates`,
  `Papers.arxiv_1810_11421.octCex24Graph_connected`,
  `Papers.arxiv_1810_11421.octCex24Graph_not_bipartite`: structural non-degeneracy of
  `octCex24Graph`.
- `Papers.arxiv_1810_11421.octCex24_target_isMIB`: `(octCex24A, octCex24B)` is a genuine
  maximal induced biclique of `octCex24Graph`.
- `Papers.arxiv_1810_11421.octmib_not_complete_all_orders`: literal `OCT-MIB` omits
  `s(octCex24A, octCex24B)` under all valid orderings `ordS` and list representations `ls, rs, os`,
  refuting Theorem `thm:octmibcorrect` (`main.tex:501-504, 934-939`).
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section AbstractOmissionCriterion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Abstract structural obstruction on `(G, D, A₀, B₀, extV)` guaranteeing that `octRunAllMIS`
never emits `(A₀, B₀)` for any vertex ordering `ordS`. -/
private structure OmissionObstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OctDecomposition G) (A₀ B₀ : Finset V) (extV : V → V) : Prop where
  o_cn_iff : ∀ v ∈ D.O, B₀ ⊆ G.neighborFinset v ↔ v ∈ A₀
  ext_neigh : ∀ v ∈ A₀, extV v ∈ G.neighborFinset v
  ext_not_B : ∀ v ∈ A₀, extV v ∉ B₀
  ext_not_L : ∀ v ∈ A₀, extV v ∉ D.L
  ext_indep_B : ∀ v ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj (extV v) b
  neigh_dichotomy : ∀ v ∈ A₀, ∀ u ∈ G.neighborFinset v,
    u ∈ insert (extV v) B₀ ∨ ∃ b ∈ B₀, G.Adj u b
  r1_kill : ∀ v ∈ A₀, ∃ u ∈ D.L \ G.neighborFinset v, u ∈ commonNeigh G (insert (extV v) B₀)
  r2_adj : ∀ v ∈ A₀, ∀ x ∈ D.L \ G.neighborFinset v,
    G.Adj x (extV v) ∧ x ∈ commonNeigh G B₀
  r2_nRplus_empty : ∀ v ∈ A₀,
    ((D.R \ G.neighborFinset v).filter fun r ↦
      r ∈ indepFrom G (D.L \ G.neighborFinset v) ∧ r ∈ commonNeigh G (insert (extV v) B₀)) = ∅
  r3_no_ext : ∀ v ∈ A₀, ∀ r ∈ D.R \ G.neighborFinset v, ¬ G.Adj r (extV v)
  r3_kill : ∀ v ∈ A₀, ∃ l ∈ D.L \ G.neighborFinset v,
    (∀ r ∈ D.R \ G.neighborFinset v, ¬ G.Adj l r) ∧ l ∈ commonNeigh G B₀
  exp_kill : ∀ v ∈ A₀, ∀ w ∈ A₀, w ≠ v →
    ∃ z ∈ (D.R \ G.neighborFinset v).filter (fun u ↦ ¬ G.Adj w u),
      z ∈ indepFrom G ((D.L \ G.neighborFinset v).filter fun u ↦ ¬ G.Adj w u) ∧
      z ∈ commonNeigh G ((insert (extV v) B₀).filter fun y ↦ G.Adj w y)

private structure SafeObstructionBag (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OctDecomposition G) (A₀ B₀ : Finset V) (extV : V → V) (H : OctBag V) : Prop where
  sW_nodup : H.sW.Nodup
  sW_sub_O : ∀ w ∈ H.sW, w ∈ D.O
  sW_not_sI : ∀ w ∈ H.sW, w ∉ H.sI
  bp_safe : ∀ P ∈ H.bps, B₀ ⊆ P.ccI →
    ∃ v ∈ A₀,
      H.sI = [v] ∧
      P.ifI = D.L \ G.neighborFinset v ∧
      P.ifO = D.R \ G.neighborFinset v ∧
      P.ccI = insert (extV v) B₀

private lemma obs_expandBps_kills_B {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {A₀ B₀ : Finset V} {extV : V → V}
    (hobs : OmissionObstruction G D A₀ B₀ extV) (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' : Finset V) (j : ℕ)
    (hwO : w ∈ D.O) (hwNotSI : w ∉ sI) :
    ∀ (bps : List (OctBlueprint V)) (seen : Finset (Finset V × Finset V)),
      (∀ P ∈ bps, B₀ ⊆ P.ccI →
        ∃ v ∈ A₀,
          sI = [v] ∧
          P.ifI = D.L \ G.neighborFinset v ∧
          P.ifO = D.R \ G.neighborFinset v ∧
          P.ccI = insert (extV v) B₀) →
      (∀ P' ∈ (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret.1, ¬ (B₀ ⊆ P'.ccI)) ∧
      (∀ p ∈ (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret.2.1, ¬ (B₀ ⊆ p.2)) := by
  intro bps
  induction bps with
  | nil => intro seen _; rw [octExpandBps_nil]; simp
  | cons P Ps ih =>
    intro seen hsafe
    rw [octExpandBps_cons]
    dsimp only
    have hPsafe := hsafe P List.mem_cons_self
    have hPssafe : ∀ Q ∈ Ps, B₀ ⊆ Q.ccI →
        ∃ v ∈ A₀, sI = [v] ∧ Q.ifI = D.L \ G.neighborFinset v ∧
          Q.ifO = D.R \ G.neighborFinset v ∧ Q.ccI = insert (extV v) B₀ :=
      fun Q hQ ↦ hsafe Q (List.mem_cons_of_mem P hQ)
    have hkillP :
        ¬ (B₀ ⊆ P.ccI.filter fun y ↦ G.Adj w y) ∨
        octFutureMax G sP' (P.ifI.filter fun u ↦ ¬ G.Adj w u)
          (P.ccI.filter fun y ↦ G.Adj w y) (P.ifO.filter fun u ↦ ¬ G.Adj w u)
          (P.ccO.filter fun y ↦ G.Adj w y) = false := by
      by_cases hBsub : B₀ ⊆ P.ccI.filter fun y ↦ G.Adj w y
      · right
        have hBsubP : B₀ ⊆ P.ccI := hBsub.trans (Finset.filter_subset _ _)
        obtain ⟨v, hvA, hsIeq, hPifI, hPifO, hPccI⟩ := hPsafe hBsubP
        have hwNeV : w ≠ v := fun h ↦ hwNotSI (hsIeq.symm ▸ h ▸ List.mem_cons_self)
        have hBsubNw : B₀ ⊆ G.neighborFinset w := fun b hb ↦
          (G.mem_neighborFinset w b).mpr (Finset.mem_filter.mp (hBsub hb)).2
        have hwA : w ∈ A₀ := (hobs.o_cn_iff w hwO).mp hBsubNw
        obtain ⟨z, hzIfO, hzInd, hzCN⟩ := hobs.exp_kill v hvA w hwA hwNeV
        rw [Bool.eq_false_iff]
        intro hfm
        have h3 := (octFutureMax_eq_true_iff G sP' _ _ _ _).mp hfm
        rw [hPifI, hPifO, hPccI] at h3
        exact h3.2.2 z hzIfO ⟨hzInd, hzCN⟩
      · exact Or.inl hBsub
    let stepDo : TimeM ℕ (List (OctBlueprint V) × List (Finset V × Finset V) × ℕ) := do
      TimeM.tick costExp
      let ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
      let ccI' := P.ccI.filter fun y ↦ G.Adj w y
      let ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
      let ccO' := P.ccO.filter fun y ↦ G.Adj w y
      if ccI'.Nonempty ∧ octFutureMax G sP' ifI' ccI' ifO' ccO' = true ∧ (ccI', ifI') ∉ seen then
        let next' := octNextIdx G sW' ifI' ccI'
        let bp' : OctBlueprint V := ⟨ifI', ccI', ifO', ccO', next'⟩
        let (bpsRest, outRest, expRest) ←
          octExpandBps G costExp sI w sW' sP' oIF' j Ps (insert (ccI', ifI') seen)
        let out' := if octIsMaximal G sW' oIF' ifI' ccI' = true then
          (insert w sI.toFinset ∪ ifI', ccI') :: outRest else outRest
        pure (bp' :: bpsRest, out', expRest + 1)
      else
        let (bpsRest, outRest, expRest) ← octExpandBps G costExp sI w sW' sP' oIF' j Ps seen
        pure (bpsRest, outRest, expRest + 1)
    have hstep :
        (∀ P' ∈ stepDo.ret.1, ¬ (B₀ ⊆ P'.ccI)) ∧
        (∀ p ∈ stepDo.ret.2.1, ¬ (B₀ ⊆ p.2)) := by
      dsimp only [stepDo]
      set ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
      set ccI' := P.ccI.filter fun y ↦ G.Adj w y
      set ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
      set ccO' := P.ccO.filter fun y ↦ G.Adj w y
      by_cases hcond : ccI'.Nonempty ∧ octFutureMax G sP' ifI' ccI' ifO' ccO' = true ∧
          (ccI', ifI') ∉ seen
      · simp only [eq_true hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hnotB : ¬ (B₀ ⊆ ccI') := hkillP.resolve_right (by rw [hcond.2.1]; decide)
        have hrec := ih (insert (ccI', ifI') seen) hPssafe
        refine ⟨fun P' hP' ↦ ?_, fun p hp ↦ ?_⟩
        · rcases List.mem_cons.mp hP' with rfl | hP'r
          · exact hnotB
          · exact hrec.1 P' hP'r
        · split_ifs at hp
          · rcases List.mem_cons.mp hp with rfl | hpr
            · exact hnotB
            · exact hrec.2 p hpr
          · exact hrec.2 p hp
      · simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        exact ih seen hPssafe
    cases hPn : P.nextIdx with
    | none => simp only [Bool.false_eq_true, ↓reduceIte]; exact hstep
    | some j₀ =>
      by_cases hjlt : j₀ < j
      · simp only [decide_eq_true hjlt, ↓reduceIte]; exact ih seen hPssafe
      · simp only [decide_eq_false hjlt, Bool.false_eq_true, ↓reduceIte]; exact hstep

private lemma obs_expandBagAux_safe {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {A₀ B₀ : Finset V} {extV : V → V}
    (hobs : OmissionObstruction G D A₀ B₀ extV) (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V)
    (hsafe : ∀ P ∈ bps, B₀ ⊆ P.ccI →
      ∃ v ∈ A₀, sI = [v] ∧ P.ifI = D.L \ G.neighborFinset v ∧
        P.ifO = D.R \ G.neighborFinset v ∧ P.ccI = insert (extV v) B₀) :
    ∀ (rem : List V) (j : ℕ) (sPcur : Finset V),
      rem.Nodup → (∀ w ∈ rem, w ∈ D.O) → (∀ w ∈ rem, w ∉ sI) →
      (∀ C ∈ (octExpandBagAux G costExp sI bps oIF rem j sPcur).ret.1,
        SafeObstructionBag G D A₀ B₀ extV C) ∧
      (∀ p ∈ (octExpandBagAux G costExp sI bps oIF rem j sPcur).ret.2.1, ¬ (B₀ ⊆ p.2)) := by
  intro rem
  induction rem with
  | nil => intro j sPcur _ _ _; rw [octExpandBagAux_nil]; simp
  | cons w ws ih =>
    intro j sPcur hnd hsubO hnotSI
    rw [octExpandBagAux_cons]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    obtain ⟨hwNotWs, hwsNd⟩ := List.nodup_cons.mp hnd
    have hwO : w ∈ D.O := hsubO w List.mem_cons_self
    have hwNot : w ∉ sI := hnotSI w List.mem_cons_self
    have hbps := obs_expandBps_kills_B hobs costExp sI w ws sPcur
      (oIF.filter fun u ↦ ¬ G.Adj w u) j hwO hwNot bps ∅ hsafe
    have hrec := ih (j + 1) (insert w sPcur) hwsNd
      (fun u hu ↦ hsubO u (List.mem_cons_of_mem w hu))
      (fun u hu ↦ hnotSI u (List.mem_cons_of_mem w hu))
    refine ⟨fun C hC ↦ ?_, fun p hp ↦ (List.mem_append.mp hp).elim (hbps.2 p) (hrec.2 p)⟩
    split_ifs at hC
    · exact hrec.1 C hC
    · rcases List.mem_cons.mp hC with rfl | hCr
      · refine ⟨hwsNd, fun u hu ↦ hsubO u (List.mem_cons_of_mem w hu), fun u hu huIn ↦ ?_,
          fun P' hP' hBsub ↦ absurd hBsub (hbps.1 P' hP')⟩
        rcases List.mem_append.mp huIn with huSI | huW
        · exact hnotSI u (List.mem_cons_of_mem w hu) huSI
        · exact hwNotWs ((List.mem_singleton.mp huW) ▸ hu)
      · exact hrec.1 C hCr

private lemma obs_worklist_no_target {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {A₀ B₀ : Finset V} {extV : V → V}
    (hobs : OmissionObstruction G D A₀ B₀ extV) (costExp : ℕ) :
    ∀ (M : ℕ) (T : List (OctBag V)),
      (T.map fun b ↦ 2 ^ b.sW.length).sum ≤ M →
      (∀ H ∈ T, SafeObstructionBag G D A₀ B₀ extV H) →
      ∀ p ∈ (octWorklist G costExp T).ret.mibs, ¬ (B₀ ⊆ p.2) := by
  intro M
  induction M with
  | zero =>
    intro T hM _ p hp
    cases T with
    | nil => rw [octWorklist_nil] at hp; cases hp
    | cons H Trest =>
      simp only [List.map_cons, List.sum_cons] at hM
      have hpow : 0 < 2 ^ H.sW.length := Nat.two_pow_pos _
      omega
  | succ M ih =>
    intro T hM hsafe p hp
    cases T with
    | nil => rw [octWorklist_nil] at hp; cases hp
    | cons H Trest =>
      rw [octWorklist_cons] at hp
      have hH := hsafe H List.mem_cons_self
      have hexp := obs_expandBagAux_safe hobs costExp H.sI H.bps H.oIF hH.bp_safe
        H.sW 0 H.sP hH.sW_nodup hH.sW_sub_O hH.sW_not_sI
      have hwt_lt :
          (((octExpandBagAux G costExp H.sI H.bps H.oIF H.sW 0 H.sP).ret.1 ++
            Trest).map fun b ↦ 2 ^ b.sW.length).sum ≤ M := by
        simp only [List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons] at hM
        have hlt := octExpandBagAux_weight_lt G costExp H.sI H.bps H.oIF H.sW 0 H.sP
        omega
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hexp.2 p hp1
      · refine ih _ hwt_lt (fun C hC ↦ ?_) p hp2
        rcases List.mem_append.mp hC with hC1 | hC2
        · exact hexp.1 C hC1
        · exact hsafe C (List.mem_cons_of_mem H hC2)

private lemma obs_initAux_safe {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {A₀ B₀ : Finset V} {extV : V → V}
    (hobs : OmissionObstruction G D A₀ B₀ extV) (costStep costExp : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (S : Finset V) :
    ∀ (rem : List V) (sPcur : Finset V),
      rem.Nodup → (∀ v ∈ rem, v ∈ D.O) →
      (∀ H ∈ (octInitAux G D costStep costExp ls rs os S rem sPcur).ret.1,
        SafeObstructionBag G D A₀ B₀ extV H) ∧
      (∀ p ∈ (octInitAux G D costStep costExp ls rs os S rem sPcur).ret.2.1, p ≠ (A₀, B₀)) := by
  have hall_nd : (ls ++ rs ++ os).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hls, hrs, fun a ha b hb hab ↦ ?_⟩, hos, fun a ha b hb hab ↦ ?_⟩
    · subst hab
      exact Finset.disjoint_left.mp D.disjoint_LR (hlsEq ▸ List.mem_toFinset.mpr ha)
        (hrsEq ▸ List.mem_toFinset.mpr hb)
    · subst hab
      rcases List.mem_append.mp ha with haL | haR
      · exact Finset.disjoint_left.mp D.disjoint_LO (hlsEq ▸ List.mem_toFinset.mpr haL)
          (hosEq ▸ List.mem_toFinset.mpr hb)
      · exact Finset.disjoint_left.mp D.disjoint_RO (hrsEq ▸ List.mem_toFinset.mpr haR)
          (hosEq ▸ List.mem_toFinset.mpr hb)
  have hall_fin : (ls ++ rs ++ os).toFinset = Finset.univ := by
    rw [List.toFinset_append, List.toFinset_append, hlsEq, hrsEq, hosEq, D.union_eq_univ]
  intro rem
  induction rem with
  | nil => intro sPcur _ _; rw [octInitAux_nil]; simp
  | cons v vs ih =>
    intro sPcur hnd hsubO
    rw [octInitAux_cons]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    obtain ⟨hvNotVs, hvsNd⟩ := List.nodup_cons.mp hnd
    have hvO : v ∈ D.O := hsubO v List.mem_cons_self
    have hrec := ih (insert v sPcur) hvsNd (fun u hu ↦ hsubO u (List.mem_cons_of_mem v hu))
    set oIF := (D.O \ S).filter fun u ↦ ¬ G.Adj v u
    set lrNonNeigh := (D.L ∪ D.R) \ G.neighborFinset v
    set nV := (ls ++ rs ++ os).filter fun u ↦ decide (G.Adj v u)
    set x2 := ls.filter fun u ↦ decide (¬ G.Adj v u)
    set y2 := (rs.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
    set x3 := rs.filter fun u ↦ decide (¬ G.Adj v u)
    set y3 := (ls.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
    set r1MIS := (tsukiyamaMIS G costStep nV).ret
    set r2Res := (mcbRun G costStep costExp x2 y2).ret
    set r3Res := (mcbRun G costStep costExp x3 y3).ret
    set cands1 : List (Finset V × Finset V) :=
      (r1MIS.filter fun I ↦ decide (I.Nonempty ∧ ∀ u ∈ lrNonNeigh, u ∉ commonNeigh G I)).map
        fun I ↦ (∅, I)
    set cands2 : List (Finset V × Finset V) :=
      r2Res.mcbs.map fun p ↦
        let nRplus := (D.R \ G.neighborFinset v).filter fun r ↦
          r ∈ indepFrom G p.1 ∧ r ∈ commonNeigh G p.2
        (p.1 ∪ nRplus, p.2)
    set cands3 : List (Finset V × Finset V) :=
      r3Res.mcbs.filter fun p ↦
        decide (∀ l ∈ D.L \ G.neighborFinset v, ¬ (l ∈ indepFrom G p.1 ∧ l ∈ commonNeigh G p.2))
    have hnV_nd : nV.Nodup := hall_nd.filter _
    have hnV_fin : nV.toFinset = G.neighborFinset v := by
      ext u
      simp only [nV, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, G.mem_neighborFinset]
      have hu : u ∈ ls ++ rs ++ os := by
        rw [← List.mem_toFinset, hall_fin]; exact Finset.mem_univ u
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
    have hx2_nd : x2.Nodup := hls.filter _
    have hx2_fin : x2.toFinset = D.L \ G.neighborFinset v := by
      ext u
      simp only [x2, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
        G.mem_neighborFinset, ← hlsEq]
    have hx2_ind : G.IsIndepSet (x2.toFinset : Set V) :=
      hx2_fin ▸ D.indep_L.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hy2_nd : y2.Nodup := by
      rw [List.nodup_append]
      refine ⟨hrs.filter _, hos.filter _, fun a ha b hb hab ↦ ?_⟩
      subst hab
      exact Finset.disjoint_left.mp D.disjoint_RO
        (hrsEq ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter ha))
        (hosEq ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter hb))
    have hy2_fin : y2.toFinset = G.neighborFinset v \ D.L := by
      ext u
      simp only [y2, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, Finset.mem_sdiff, G.mem_neighborFinset]
      constructor
      · rintro (⟨huR, hadj⟩ | ⟨huO, hadj⟩)
        · exact ⟨hadj, fun huL ↦ Finset.disjoint_left.mp D.disjoint_LR huL
            (hrsEq ▸ List.mem_toFinset.mpr huR)⟩
        · exact ⟨hadj, fun huL ↦ Finset.disjoint_left.mp D.disjoint_LO huL
            (hosEq ▸ List.mem_toFinset.mpr huO)⟩
      · rintro ⟨hadj, huNotL⟩
        have huU : u ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ u
        rcases Finset.mem_union.mp huU with huLR | huO
        · exact Or.inl ⟨List.mem_toFinset.mp
            (hrsEq.symm ▸ (Finset.mem_union.mp huLR).resolve_left huNotL), hadj⟩
        · exact Or.inr ⟨List.mem_toFinset.mp (hosEq.symm ▸ huO), hadj⟩
    have hx3_nd : x3.Nodup := hrs.filter _
    have hx3_fin : x3.toFinset = D.R \ G.neighborFinset v := by
      ext u
      simp only [x3, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
        G.mem_neighborFinset, ← hrsEq]
    have hx3_ind : G.IsIndepSet (x3.toFinset : Set V) :=
      hx3_fin ▸ D.indep_R.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    have hy3_nd : y3.Nodup := by
      rw [List.nodup_append]
      refine ⟨hls.filter _, hos.filter _, fun a ha b hb hab ↦ ?_⟩
      subst hab
      exact Finset.disjoint_left.mp D.disjoint_LO
        (hlsEq ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter ha))
        (hosEq ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter hb))
    have hy3_fin : y3.toFinset = G.neighborFinset v \ D.R := by
      ext u
      simp only [y3, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, Finset.mem_sdiff, G.mem_neighborFinset]
      constructor
      · rintro (⟨huL, hadj⟩ | ⟨huO, hadj⟩)
        · exact ⟨hadj, fun huR ↦ Finset.disjoint_left.mp D.disjoint_LR
            (hlsEq ▸ List.mem_toFinset.mpr huL) huR⟩
        · exact ⟨hadj, fun huR ↦ Finset.disjoint_left.mp D.disjoint_RO huR
            (hosEq ▸ List.mem_toFinset.mpr huO)⟩
      · rintro ⟨hadj, huNotR⟩
        have huU : u ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ u
        rcases Finset.mem_union.mp huU with huLR | huO
        · exact Or.inl ⟨List.mem_toFinset.mp
            (hlsEq.symm ▸ (Finset.mem_union.mp huLR).resolve_right huNotR), hadj⟩
        · exact Or.inr ⟨List.mem_toFinset.mp (hosEq.symm ▸ huO), hadj⟩
    have hcand_safe : ∀ q ∈ cands1 ++ cands2 ++ cands3, B₀ ⊆ q.2 →
        v ∈ A₀ ∧ q.1 = D.L \ G.neighborFinset v ∧ q.2 = insert (extV v) B₀ := by
      intro q hq hBsub
      rcases List.mem_append.mp hq with hq12 | hq3
      · rcases List.mem_append.mp hq12 with hq1 | hq2
        · exfalso
          obtain ⟨I, hIfilt, rfl⟩ := List.mem_map.mp hq1
          obtain ⟨hImisMem, hIcond⟩ := List.mem_filter.mp hIfilt
          rw [decide_eq_true_eq] at hIcond
          have hImis : IsMaximalIndepIn G (G.neighborFinset v) I :=
            hnV_fin ▸ (tsukiyamaMIS_mem_iff G costStep hnV_nd I).mp hImisMem
          have hvA : v ∈ A₀ := (hobs.o_cn_iff v hvO).mp (hBsub.trans hImis.subset)
          have hIeq : I = insert (extV v) B₀ := by
            apply Finset.Subset.antisymm
            · intro u hu
              rcases hobs.neigh_dichotomy v hvA u (hImis.subset hu) with huIn | ⟨b, hbB, hadj⟩
              · exact huIn
              · exact absurd hadj (hImis.isIndep hu (hBsub hbB) (G.ne_of_adj hadj))
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huB
              · by_contra hextNot
                obtain ⟨y, hyI, hadj⟩ := hImis.exists_adj (extV v) (hobs.ext_neigh v hvA) hextNot
                rcases hobs.neigh_dichotomy v hvA y (hImis.subset hyI) with hyIn | ⟨b, hbB, hadj2⟩
                · rcases Finset.mem_insert.mp hyIn with rfl | hyB
                  · exact G.loopless.irrefl _ hadj
                  · exact hobs.ext_indep_B v hvA y hyB hadj
                · exact hImis.isIndep hyI (hBsub hbB) (G.ne_of_adj hadj2) hadj2
              · exact hBsub huB
          obtain ⟨u, huL, huCN⟩ := hobs.r1_kill v hvA
          have huLR : u ∈ lrNonNeigh :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp huL).1,
              (Finset.mem_sdiff.mp huL).2⟩
          exact hIcond.2 u huLR (hIeq.symm ▸ huCN)
        · obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hq2
          have hM2 : IsMaximalCrossingBiclique G (D.L \ G.neighborFinset v)
              (G.neighborFinset v \ D.L) p.1 p.2 := by
            rw [← hx2_fin, ← hy2_fin]
            exact (mcbRun_mem_iff costStep costExp hx2_nd hy2_nd hx2_ind p).mp hpMem
          obtain ⟨_, _, hp1Eq, hp2Mis⟩ :=
            (isMaximalCrossingBiclique_iff
              (D.indep_L.mono (Finset.coe_subset.mpr Finset.sdiff_subset))).mp hM2
          have hvA : v ∈ A₀ := (hobs.o_cn_iff v hvO).mp
            (hBsub.trans (hM2.crossing.right_subset.trans Finset.sdiff_subset))
          have hp2Eq : p.2 = insert (extV v) B₀ := by
            apply Finset.Subset.antisymm
            · intro u hu
              have huN : u ∈ G.neighborFinset v :=
                (Finset.mem_sdiff.mp (hM2.crossing.right_subset hu)).1
              rcases hobs.neigh_dichotomy v hvA u huN with huIn | ⟨b, hbB, hadj⟩
              · exact huIn
              · exact absurd hadj (hp2Mis.isIndep hu (hBsub hbB) (G.ne_of_adj hadj))
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huB
              · by_contra hextNot
                have hextIn : extV v ∈ (G.neighborFinset v \ D.L) ∩ commonNeigh G p.1 :=
                  Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                    ⟨hobs.ext_neigh v hvA, hobs.ext_not_L v hvA⟩,
                    mem_commonNeigh.mpr fun a ha ↦
                      (hobs.r2_adj v hvA a (hM2.crossing.left_subset ha)).1.symm⟩
                obtain ⟨y, hy2, hadj⟩ := hp2Mis.exists_adj (extV v) hextIn hextNot
                have hyN : y ∈ G.neighborFinset v :=
                  (Finset.mem_sdiff.mp (hM2.crossing.right_subset hy2)).1
                rcases hobs.neigh_dichotomy v hvA y hyN with hyIn | ⟨b, hbB, hadj2⟩
                · rcases Finset.mem_insert.mp hyIn with rfl | hyB
                  · exact G.loopless.irrefl _ hadj
                  · exact hobs.ext_indep_B v hvA y hyB hadj
                · exact hp2Mis.isIndep hy2 (hBsub hbB) (G.ne_of_adj hadj2) hadj2
              · exact hBsub huB
          have hp1Full : p.1 = D.L \ G.neighborFinset v := by
            rw [hp1Eq, hp2Eq]
            apply Finset.Subset.antisymm Finset.inter_subset_left
            intro x hx
            refine Finset.mem_inter.mpr ⟨hx, mem_commonNeigh.mpr fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hyB
            · exact (hobs.r2_adj v hvA x hx).1
            · exact mem_commonNeigh.mp (hobs.r2_adj v hvA x hx).2 y hyB
          refine ⟨hvA, ?_, hp2Eq⟩
          dsimp only
          rw [hp1Full, hp2Eq, hobs.r2_nRplus_empty v hvA, Finset.union_empty]
      · exfalso
        obtain ⟨hqMem, hqFilt⟩ := List.mem_filter.mp hq3
        rw [decide_eq_true_eq] at hqFilt
        have hM3 : IsMaximalCrossingBiclique G (D.R \ G.neighborFinset v)
            (G.neighborFinset v \ D.R) q.1 q.2 := by
          rw [← hx3_fin, ← hy3_fin]
          exact (mcbRun_mem_iff costStep costExp hx3_nd hy3_nd hx3_ind q).mp hqMem
        have hvA : v ∈ A₀ := (hobs.o_cn_iff v hvO).mp
          (hBsub.trans (hM3.crossing.right_subset.trans Finset.sdiff_subset))
        have hq2Eq : q.2 = B₀ := by
          apply Finset.Subset.antisymm _ hBsub
          intro u hu
          have huN : u ∈ G.neighborFinset v :=
            (Finset.mem_sdiff.mp (hM3.crossing.right_subset hu)).1
          rcases hobs.neigh_dichotomy v hvA u huN with huIn | ⟨b, hbB, hadj⟩
          · rcases Finset.mem_insert.mp huIn with rfl | huB
            · obtain ⟨r, hr1⟩ := hM3.crossing.biclique.left_nonempty
              have hadj := hM3.crossing.biclique.complete r hr1 (extV v) hu
              exact absurd hadj (hobs.r3_no_ext v hvA r (hM3.crossing.left_subset hr1))
            · exact huB
          · exact absurd hadj
              (hM3.crossing.biclique.right_indep hu (hBsub hbB) (G.ne_of_adj hadj))
        obtain ⟨l, hlL, hlNoR, hlCN⟩ := hobs.r3_kill v hvA
        have hlInd : l ∈ indepFrom G q.1 := mem_indepFrom.mpr fun r hr hadj ↦
          hlNoR r (hM3.crossing.left_subset hr) hadj
        exact hqFilt l hlL ⟨hlInd, hq2Eq.symm ▸ hlCN⟩
    have hfSpec := octFilterInit_spec (G := G) v vs sPcur oIF (G.neighborFinset v) lrNonNeigh
      (cands1 ++ cands2 ++ cands3) ∅
    have hbpSafe0 : ∀ P ∈ (octFilterInit G v vs sPcur oIF (G.neighborFinset v) lrNonNeigh
        (cands1 ++ cands2 ++ cands3) ∅).1, B₀ ⊆ P.ccI →
        ∃ v' ∈ A₀, [v] = [v'] ∧ P.ifI = D.L \ G.neighborFinset v' ∧
          P.ifO = D.R \ G.neighborFinset v' ∧ P.ccI = insert (extV v') B₀ := by
      intro P hP hBsub
      obtain ⟨_, hPcand, _, _, hPifO, _, _⟩ := hfSpec.1 P hP
      obtain ⟨hvA, hPifI, hPccI⟩ := hcand_safe (P.ifI, P.ccI) hPcand hBsub
      dsimp only at hPifI hPccI
      refine ⟨v, hvA, rfl, hPifI, ?_, hPccI⟩
      rw [hPifO, hPifI]
      ext x
      simp only [lrNonNeigh, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨hxL | hxR, hxNotN⟩, hxNot⟩
        · exact absurd ⟨hxL, hxNotN⟩ hxNot
        · exact ⟨hxR, hxNotN⟩
      · rintro ⟨hxR, hxNotN⟩
        exact ⟨⟨Or.inr hxR, hxNotN⟩, fun ⟨hxL, _⟩ ↦ Finset.disjoint_left.mp D.disjoint_LR hxL hxR⟩
    refine ⟨fun H hH ↦ ?_, fun p hp ↦ ?_⟩
    · split_ifs at hH
      · exact hrec.1 H hH
      · rcases List.mem_cons.mp hH with rfl | hHr
        · exact ⟨hvsNd, fun u hu ↦ hsubO u (List.mem_cons_of_mem v hu),
            fun u hu huIn ↦ hvNotVs ((List.mem_singleton.mp huIn) ▸ hu), hbpSafe0⟩
        · exact hrec.1 H hHr
    · rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨P, hP, _, rfl⟩ := (hfSpec.2.2.2 p).mp hp1
        intro heq
        have hccEq : P.ccI = B₀ := (Prod.mk.inj heq).2
        obtain ⟨v', hv'A, _, _, _, hPccI⟩ := hbpSafe0 P hP (hccEq ▸ Finset.Subset.rfl)
        exact hobs.ext_not_B v' hv'A (hccEq ▸ hPccI ▸ Finset.mem_insert_self _ _)
      · exact hrec.2 p hp2

private lemma obs_runAllMIS_no_target {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {A₀ B₀ : Finset V} {extV : V → V}
    (hobs : OmissionObstruction G D A₀ B₀ extV) (costStep costExp : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∀ misList : List (Finset V), (∀ S ∈ misList, IsMaximalIndepIn G D.O S) →
      ∀ p ∈ (octRunAllMIS G D costStep costExp ls rs os ordS misList).ret.mibs, p ≠ (A₀, B₀) := by
  intro misList
  induction misList with
  | nil => intro _ p hp; rw [octRunAllMIS_nil] at hp; cases hp
  | cons S Ss ih =>
    intro hmis p hp
    rw [octRunAllMIS_cons_ret] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · have hSmis := hmis S List.mem_cons_self
      obtain ⟨hSnd, hSfin⟩ := hord S hSmis
      have hSsub : ∀ v ∈ ordS S, v ∈ D.O := fun v hv ↦
        hSmis.subset (hSfin ▸ List.mem_toFinset.mpr hv)
      have hinit := obs_initAux_safe hobs costStep costExp hls hrs hos hlsEq hrsEq hosEq
        (ordS S).toFinset (ordS S) ∅ hSnd hSsub
      rw [octRunForMIS_ret] at hp1
      rcases List.mem_append.mp hp1 with hpi | hpw
      · exact hinit.2 p hpi
      · have hnotB := obs_worklist_no_target hobs costExp _ _ le_rfl hinit.1 p hpw
        intro heq; exact hnotB (by rw [heq])
    · exact ih (fun S' hS' ↦ hmis S' (List.mem_cons_of_mem S hS')) p hp2

end AbstractOmissionCriterion

section Counterexample24Def

/-- Directed edge template for the 24-vertex `OCT-MIB` counterexample graph.
Vertex layout on `Fin 24`:
- `0, 1, 2`: `a_0, a_1, a_2` (`octCex24A ⊆ O`);
- `3, 4, 5`: `b_0, b_1, b_2` (`octCex24B ⊆ O`);
- `6, 7, 8`: `vA_0, vA_1, vA_2 ∈ O` (private `N(a_i)` extensions);
- `9, 10, 11`: `vB_0, vB_1, vB_2 ∈ O` (private `N(b_j)` extensions);
- `12, 13, 14` & `15, 16, 17`: `lA_0..2` and `lB_0..2` (`L`, independent);
- `18, 19, 20` & `21, 22, 23`: `rA_0..2` and `rB_0..2` (`R`, independent). -/
private def octCex24Dir (u v : ℕ) : Bool :=
  (u < 3 && 3 ≤ v && v < 6) ||
  (u < 3 && (v == u + 6 || v == u + 12 || v == u + 18)) ||
  (3 ≤ u && u < 6 && ((12 ≤ v && v < 15) || (18 ≤ v && v < 21))) ||
  (6 ≤ u && u < 9 && 12 ≤ v && v < 15 && v - 12 != u - 6) ||
  (3 ≤ u && u < 6 && (v == u + 6 || v == u + 12 || v == u + 18)) ||
  (u < 3 && ((15 ≤ v && v < 18) || (21 ≤ v && v < 24))) ||
  (9 ≤ u && u < 12 && 15 ≤ v && v < 18 && v - 15 != u - 9)

/-- Symmetric boolean adjacency relation for `octCex24Graph`. -/
def octCex24Adj (u v : Fin 24) : Bool :=
  u != v && (octCex24Dir u.1 v.1 || octCex24Dir v.1 u.1)

/-- The 24-vertex order-independent counterexample graph refuting `thm:octmibcorrect`. -/
def octCex24Graph : SimpleGraph (Fin 24) where
  Adj u v := octCex24Adj u v = true
  symm := ⟨fun u v h ↦ by
    revert h; simp only [octCex24Adj, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true]
    rintro ⟨hne, h1 | h2⟩
    · exact ⟨hne.symm, Or.inr h1⟩
    · exact ⟨hne.symm, Or.inl h2⟩⟩
  loopless := ⟨fun u h ↦ by simp [octCex24Adj] at h⟩

/-- Computable `DecidableRel` instance for `octCex24Graph.Adj`. -/
instance instDecidableRelOctCex24Graph : DecidableRel octCex24Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (octCex24Adj u v = true))

/-- Left bipartite part `L = {12..17}` of `octCex24Graph`. -/
def octCex24L : Finset (Fin 24) := {12, 13, 14, 15, 16, 17}

/-- Right bipartite part `R = {18..23}` of `octCex24Graph`. -/
def octCex24R : Finset (Fin 24) := {18, 19, 20, 21, 22, 23}

/-- Odd cycle transversal `O = {0..11}` of `octCex24Graph`. -/
def octCex24O : Finset (Fin 24) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}

/-- Odd cycle transversal decomposition `(L, R, O)` of `octCex24Graph`. -/
def octCex24Decomp : OctDecomposition octCex24Graph where
  L := octCex24L
  R := octCex24R
  O := octCex24O
  indep_L := by
    intro a ha b hb _ hadj
    change a ∈ octCex24L at ha; change b ∈ octCex24L at hb
    revert ha hb hadj
    decide +revert
  indep_R := by
    intro a ha b hb _ hadj
    change a ∈ octCex24R at ha; change b ∈ octCex24R at hb
    revert ha hb hadj
    decide +revert
  disjoint_LR := by decide
  disjoint_LO := by decide
  disjoint_RO := by decide
  union_eq_univ := by decide

/-- Left side `{0, 1, 2}` of the target maximal induced biclique missed by literal `OCT-MIB`. -/
def octCex24A : Finset (Fin 24) := {0, 1, 2}

/-- Right side `{3, 4, 5}` of the target maximal induced biclique missed by literal `OCT-MIB`. -/
def octCex24B : Finset (Fin 24) := {3, 4, 5}

/-- `octCex24Graph` has no isolated vertices. -/
theorem octCex24Graph_hasNoIsolates : HasNoIsolates octCex24Graph := by
  rw [hasNoIsolates_iff]
  decide

/-- `octCex24Graph` is connected (every vertex is within distance 2 of vertex `0`). -/
theorem octCex24Graph_connected : octCex24Graph.Connected := by
  refine { preconnected := fun u v ↦ ?_ }
  have hreach0 : ∀ x : Fin 24, octCex24Graph.Reachable 0 x := by
    have hdist2 : ∀ x : Fin 24, x = 0 ∨ octCex24Graph.Adj 0 x ∨
        ∃ y : Fin 24, octCex24Graph.Adj 0 y ∧ octCex24Graph.Adj y x := by
      decide
    intro x
    rcases hdist2 x with rfl | h1 | ⟨y, h0y, hyx⟩
    · exact SimpleGraph.Reachable.refl 0
    · exact h1.reachable
    · exact h0y.reachable.trans hyx.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- `octCex24Graph` is non-bipartite (it contains the odd cycle `{0, 3, 12}`). -/
theorem octCex24Graph_not_bipartite :
    ¬ ∃ (c : Fin 24 → Bool), ∀ u v, octCex24Graph.Adj u v → c u ≠ c v := by
  rintro ⟨c, hc⟩
  have h03 : c 0 ≠ c 3 := hc 0 3 (by decide)
  have h012 : c 0 ≠ c 12 := hc 0 12 (by decide)
  have h312 : c 3 ≠ c 12 := hc 3 12 (by decide)
  cases h0 : c 0 <;> cases h3 : c 3 <;> cases h12 : c 12 <;> simp_all

/-- `(octCex24A, octCex24B)` is a genuine maximal induced biclique of `octCex24Graph`. -/
theorem octCex24_target_isMIB :
    IsMaximalInducedBiclique octCex24Graph octCex24A octCex24B := by
  rw [isMaximalInducedBiclique_iff]
  refine ⟨⟨by decide, by decide, ?_, ?_, by decide⟩, by decide, by decide⟩
  · intro a ha b hb _ hadj
    change a ∈ octCex24A at ha; change b ∈ octCex24A at hb
    revert ha hb hadj; decide +revert
  · intro a ha b hb _ hadj
    change a ∈ octCex24B at ha; change b ∈ octCex24B at hb
    revert ha hb hadj; decide +revert

/-- Both sides of `(octCex24A, octCex24B)` lie inside the odd cycle transversal
`octCex24Decomp.O`. -/
theorem octCex24_target_subset_oct :
    octCex24A ⊆ octCex24Decomp.O ∧ octCex24B ⊆ octCex24Decomp.O := by
  constructor <;> decide

private def cexExtV (v : Fin 24) : Fin 24 :=
  ⟨(v.1 + 6) % 24, Nat.mod_lt _ (by decide)⟩

private lemma octCex24_obstruction_AB :
    OmissionObstruction octCex24Graph octCex24Decomp octCex24A octCex24B cexExtV where
  o_cn_iff := by decide
  ext_neigh := by decide
  ext_not_B := by decide
  ext_not_L := by decide
  ext_indep_B := by decide
  neigh_dichotomy := by decide
  r1_kill := by decide
  r2_adj := by decide
  r2_nRplus_empty := by decide
  r3_no_ext := by decide
  r3_kill := by decide
  exp_kill := by decide

private lemma octCex24_obstruction_BA :
    OmissionObstruction octCex24Graph octCex24Decomp octCex24B octCex24A cexExtV where
  o_cn_iff := by decide
  ext_neigh := by decide
  ext_not_B := by decide
  ext_not_L := by decide
  ext_indep_B := by decide
  neigh_dichotomy := by decide
  r1_kill := by decide
  r2_adj := by decide
  r2_nRplus_empty := by decide
  r3_no_ext := by decide
  r3_kill := by decide
  exp_kill := by decide

/-- **Refutation of Theorem `thm:octmibcorrect` (`main.tex:501-504, 934-939`) across all vertex
orderings**: on the connected, non-bipartite, isolate-free 24-vertex graph `octCex24Graph` with odd
cycle transversal decomposition `octCex24Decomp`, literal `octmib` omits the maximal induced
biclique `s(octCex24A, octCex24B)` for **every** choice of tick costs, duplicate-free lists
`ls, rs, os` covering `(L, R, O)`, and vertex ordering function `ordS`. -/
theorem octmib_not_complete_all_orders (costStep costExp costCheck : ℕ)
    {ls rs os : List (Fin 24)} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = octCex24Decomp.L)
    (hrsEq : rs.toFinset = octCex24Decomp.R)
    (hosEq : os.toFinset = octCex24Decomp.O)
    (ordS : Finset (Fin 24) → List (Fin 24))
    (hord : ∀ S, IsMaximalIndepIn octCex24Graph octCex24Decomp.O S →
      (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∀ p ∈ (octmib octCex24Graph octCex24Decomp costStep costExp costCheck ls rs os ordS).ret.mibs,
      s(p.1, p.2) ≠ s(octCex24A, octCex24B) := by
  have hbip := octBipartitePhase_spec octCex24Decomp costStep costExp costCheck hls hrs hlsEq hrsEq
  have hmis_mem := tsukiyamaMIS_mem_iff octCex24Graph costStep hos
  have hallAB := obs_runAllMIS_no_target octCex24_obstruction_AB costStep costExp hls hrs hos
    hlsEq hrsEq hosEq ordS hord (tsukiyamaMIS octCex24Graph costStep os).ret
    (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  have hallBA := obs_runAllMIS_no_target octCex24_obstruction_BA costStep costExp hls hrs hos
    hlsEq hrsEq hosEq ordS hord (tsukiyamaMIS octCex24Graph costStep os).ret
    (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [octmib_ret]
  intro p hp hsym
  rcases List.mem_append.mp hp with hpBip | hpOct
  · have hpL : p.1 ⊆ octCex24Decomp.L := ((hbip.1 p).mp hpBip).2.1
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h0L : (0 : Fin 24) ∈ octCex24Decomp.L := hpL (h1.symm ▸ by decide)
      exact absurd h0L (by decide)
    · have h3L : (3 : Fin 24) ∈ octCex24Decomp.L := hpL (h1.symm ▸ by decide)
      exact absurd h3L (by decide)
  · rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hallAB p hpOct (Prod.ext h1 h2)
    · exact hallBA p hpOct (Prod.ext h1 h2)

end Counterexample24Def

end Papers.arxiv_1810_11421
