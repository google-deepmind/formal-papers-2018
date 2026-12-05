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

public import Papers.arxiv_1810_11421.OctMIB
import Mathlib.Tactic.Linarith

/-!
# Exact Completeness Boundary of Literal `OCT-MIB`

This module establishes the sharp completeness boundary of literal `OCT-MIB` (`octmib` from
Appendix B, `sec:octmib`, `main.tex:880-908`) of Kloster, Sullivan, and van der Poel
(`arXiv:1810.11421`):

- Every maximal induced biclique `(A, B)` of `G` that is **not** contained entirely in the odd
  cycle transversal `D.O` (i.e., `¬ (A ⊆ D.O ∧ B ⊆ D.O)`) is guaranteed to be enumerated by
  literal `octmib` (up to side orientation `s(A, B)`), for every graph `G`, every odd cycle
  transversal decomposition `D`, and every choice of vertex orderings `ordS`.

Together with the 24-vertex order-independent counterexample in `OctMIBCounterexample.lean` (whose
missed target MIB satisfies `A ⊆ D.O ∧ B ⊆ D.O`), this characterizes the exact gap in Theorem
`thm:octmibcorrect` (`main.tex:501-504, 934-939`) and directly implies completeness of the repaired
algorithm `octmibRepaired`.

## Main results

- `Papers.arxiv_1810_11421.octmib_complete_of_not_both_subset_oct`: literal `OCT-MIB` enumerates
  every MIB `(A, B)` with `¬ (A ⊆ D.O ∧ B ⊆ D.O)`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section ListFilterIndexHelpers

private lemma exists_idx_filter_take {α : Type*} (p : α → Bool) :
    ∀ (xs : List α) (t : ℕ) (ht1 : 1 ≤ t) (htle : t ≤ (xs.filter p).length),
      ∃ (k : ℕ) (hk : k < xs.length),
        xs[k]'hk = (xs.filter p)[t - 1]'(by omega) ∧
        (xs.take (k + 1)).filter p = (xs.filter p).take t ∧
        (xs.take k).filter p = (xs.filter p).take (t - 1)
  | [], _, ht1, htle => by simp at htle; omega
  | x :: xs', t, ht1, htle => by
    by_cases hpx : p x = true
    · simp only [List.filter_cons_of_pos hpx, List.length_cons] at htle ⊢
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero =>
          refine ⟨0, Nat.zero_lt_succ _, by simp, ?_, by simp⟩
          simp [List.filter_cons_of_pos hpx]
        | succ t'' =>
          obtain ⟨k', hk', hget, htake1, htake0⟩ :=
            exists_idx_filter_take p xs' (t'' + 1) (by omega) (by omega)
          refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, ?_, ?_⟩
          · simpa using hget
          · rw [List.take_succ_cons, List.filter_cons_of_pos hpx, htake1, List.take_succ_cons]
          · rw [List.take_succ_cons, List.filter_cons_of_pos hpx, htake0]
            simp only [Nat.add_sub_cancel, List.take_succ_cons]
    · simp only [List.filter_cons_of_neg hpx, List.length_cons] at htle ⊢
      obtain ⟨k', hk', hget, htake1, htake0⟩ :=
        exists_idx_filter_take p xs' t ht1 htle
      refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, ?_, ?_⟩
      · simpa using hget
      · rw [List.take_succ_cons, List.filter_cons_of_neg hpx, htake1]
      · rw [List.take_succ_cons, List.filter_cons_of_neg hpx, htake0]

private lemma take_eq_take_append_drop_take {α : Type*} (xs : List α) {a b : ℕ} (hab : a ≤ b) :
    xs.take b = xs.take a ++ (xs.drop a).take (b - a) := by
  have h1 : xs.take b = (xs.take a ++ xs.drop a).take b := by rw [List.take_append_drop]
  rw [h1, List.take_append]
  have h2 : (xs.take a).take b = xs.take a := by
    rw [List.take_take, Nat.min_eq_right hab]
  rw [h2]
  by_cases ha : a ≤ xs.length
  · rw [List.length_take_of_le ha]
  · have hlen : xs.length ≤ a := by omega
    rw [List.drop_eq_nil_of_le hlen, List.take_nil, List.take_nil]

private lemma filter_eq_nil_of_filter_append_eq {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).filter p = l₁.filter p) : l₂.filter p = [] := by
  rw [List.filter_append] at h
  have hlen := congrArg List.length h
  rw [List.length_append] at hlen
  exact List.eq_nil_of_length_eq_zero (by omega)

private lemma filter_sdiff_eq_sdiff_filter {α : Type*} [DecidableEq α]
    (s t : Finset α) (q : α → Prop) [DecidablePred q] :
    (s \ t).filter q = s.filter q \ t.filter q := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

end ListFilterIndexHelpers

section OctCompleteWorklistHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `octExpandBps` preserves ambient complement equations on `ifO`, `ccO`, and `nextIdx`. -/
private theorem octExpandBps_amb {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' ambIf ambCc : Finset V) (j : ℕ) :
    ∀ (bps : List (OctBlueprint V)) (seen : Finset (Finset V × Finset V)),
      (∀ Q ∈ bps, Q.ifO = ambIf \ Q.ifI ∧ Q.ccO = ambCc \ Q.ccI) →
      ∀ P' ∈ (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret.1,
        P'.ifO = (ambIf.filter fun u ↦ ¬ G.Adj w u) \ P'.ifI ∧
        P'.ccO = (ambCc.filter fun y ↦ G.Adj w y) \ P'.ccI ∧
        P'.nextIdx = octNextIdx G sW' P'.ifI P'.ccI := by
  intro bps
  induction bps with
  | nil => intro seen _ P' hP'; rw [octExpandBps_nil] at hP'; cases hP'
  | cons Q Qs ih =>
    intro seen hamb P' hP'
    rw [octExpandBps_cons] at hP'
    dsimp only at hP'
    have hQamb := hamb Q List.mem_cons_self
    have hQsamb : ∀ R ∈ Qs, R.ifO = ambIf \ R.ifI ∧ R.ccO = ambCc \ R.ccI :=
      fun R hR ↦ hamb R (List.mem_cons_of_mem Q hR)
    split_ifs at hP'
    · exact ih seen hQsamb P' hP'
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons] at hP'
      rcases hP' with rfl | hP'r
      · refine ⟨?_, ?_, rfl⟩
        · rw [hQamb.1, filter_sdiff_eq_sdiff_filter]
        · rw [hQamb.2, filter_sdiff_eq_sdiff_filter]
      · exact ih _ hQsamb P' hP'r
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons] at hP'
      rcases hP' with rfl | hP'r
      · refine ⟨?_, ?_, rfl⟩
        · rw [hQamb.1, filter_sdiff_eq_sdiff_filter]
        · rw [hQamb.2, filter_sdiff_eq_sdiff_filter]
      · exact ih _ hQsamb P' hP'r
    · simp only [TimeM.ret_bind, TimeM.ret_pure] at hP'
      exact ih seen hQsamb P' hP'

/-- Completeness of `octExpandBps`: if `P ∈ bps` is not pruned at index `j`, all blueprints in
`bps` satisfy the ambient complement equations, and `P`'s filtered child `(ifI', ccI')` is
nonempty, future-maximal, and not already in `seen`, then `octExpandBps` retains a matching
blueprint and emits the biclique when `octIsMaximal` holds. -/
private theorem octExpandBps_complete_mem {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (w : V) (sW' : List V) (sP' oIF' ambIf ambCc : Finset V) (j : ℕ) :
    ∀ (bps : List (OctBlueprint V)) (seen : Finset (Finset V × Finset V))
      (P : OctBlueprint V),
      (∀ Q ∈ bps, Q.ifO = ambIf \ Q.ifI ∧ Q.ccO = ambCc \ Q.ccI) →
      P ∈ bps →
      (match P.nextIdx with | none => false | some j₀ => decide (j₀ < j)) = false →
      let ifI' := P.ifI.filter fun u ↦ ¬ G.Adj w u
      let ccI' := P.ccI.filter fun y ↦ G.Adj w y
      let ifO' := P.ifO.filter fun u ↦ ¬ G.Adj w u
      let ccO' := P.ccO.filter fun y ↦ G.Adj w y
      ccI'.Nonempty →
      octFutureMax G sP' ifI' ccI' ifO' ccO' = true →
      (ccI', ifI') ∉ seen →
      (∃ P' ∈ (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret.1,
        P'.ifI = ifI' ∧ P'.ccI = ccI' ∧ P'.ifO = ifO' ∧ P'.ccO = ccO' ∧
        P'.nextIdx = octNextIdx G sW' ifI' ccI') ∧
      (octIsMaximal G sW' oIF' ifI' ccI' = true →
        (insert w sI.toFinset ∪ ifI', ccI') ∈
          (octExpandBps G costExp sI w sW' sP' oIF' j bps seen).ret.2.1) := by
  intro bps
  induction bps with
  | nil => intro _ _ _ hmem; cases hmem
  | cons Q Qs ih =>
    intro seen P hamb hP hskip ifI' ccI' ifO' ccO' hne hfm hnotSeen
    rw [octExpandBps_cons]
    dsimp only
    have hQamb := hamb Q List.mem_cons_self
    have hPamb := hamb P hP
    have hQsamb : ∀ R ∈ Qs, R.ifO = ambIf \ R.ifI ∧ R.ccO = ambCc \ R.ccI :=
      fun R hR ↦ hamb R (List.mem_cons_of_mem Q hR)
    let stepDo : TimeM ℕ (List (OctBlueprint V) × List (Finset V × Finset V) × ℕ) := do
      TimeM.tick costExp
      let qIfI := Q.ifI.filter fun u ↦ ¬ G.Adj w u
      let qCcI := Q.ccI.filter fun y ↦ G.Adj w y
      let qIfO := Q.ifO.filter fun u ↦ ¬ G.Adj w u
      let qCcO := Q.ccO.filter fun y ↦ G.Adj w y
      if qCcI.Nonempty ∧ octFutureMax G sP' qIfI qCcI qIfO qCcO = true ∧
          (qCcI, qIfI) ∉ seen then
        let next' := octNextIdx G sW' qIfI qCcI
        let bp' : OctBlueprint V := ⟨qIfI, qCcI, qIfO, qCcO, next'⟩
        let (bpsRest, outRest, expRest) ←
          octExpandBps G costExp sI w sW' sP' oIF' j Qs (insert (qCcI, qIfI) seen)
        let out' := if octIsMaximal G sW' oIF' qIfI qCcI = true then
          (insert w sI.toFinset ∪ qIfI, qCcI) :: outRest else outRest
        pure (bp' :: bpsRest, out', expRest + 1)
      else
        let (bpsRest, outRest, expRest) ← octExpandBps G costExp sI w sW' sP' oIF' j Qs seen
        pure (bpsRest, outRest, expRest + 1)
    rcases List.mem_cons.mp hP with rfl | hPQs
    · have hcondP : (P.ccI.filter fun y ↦ G.Adj w y).Nonempty ∧
          octFutureMax G sP' (P.ifI.filter fun u ↦ ¬ G.Adj w u)
            (P.ccI.filter fun y ↦ G.Adj w y) (P.ifO.filter fun u ↦ ¬ G.Adj w u)
            (P.ccO.filter fun y ↦ G.Adj w y) = true ∧
          (P.ccI.filter fun y ↦ G.Adj w y, P.ifI.filter fun u ↦ ¬ G.Adj w u) ∉ seen :=
        ⟨hne, hfm, hnotSeen⟩
      have hbody : (∃ P' ∈ stepDo.ret.1,
            P'.ifI = ifI' ∧ P'.ccI = ccI' ∧ P'.ifO = ifO' ∧ P'.ccO = ccO' ∧
            P'.nextIdx = octNextIdx G sW' ifI' ccI') ∧
          (octIsMaximal G sW' oIF' ifI' ccI' = true →
            (insert w sI.toFinset ∪ ifI', ccI') ∈ stepDo.ret.2.1) := by
        dsimp only [stepDo]
        simp only [eq_true hcondP, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨⟨⟨ifI', ccI', ifO', ccO', octNextIdx G sW' ifI' ccI'⟩, List.mem_cons_self,
          rfl, rfl, rfl, rfl, rfl⟩, fun hmx ↦ ?_⟩
        dsimp only [ifI', ccI'] at hmx
        simp only [hmx, ↓reduceIte, List.mem_cons]; exact Or.inl rfl
      cases hPn : P.nextIdx with
      | none => simp only [Bool.false_eq_true, ↓reduceIte]; exact hbody
      | some j₀ =>
        have hjf : decide (j₀ < j) = false := by simpa [hPn] using hskip
        simp only [hjf, Bool.false_eq_true, ↓reduceIte]; exact hbody
    · have hbranch :
          (∃ P' ∈ stepDo.ret.1,
            P'.ifI = ifI' ∧ P'.ccI = ccI' ∧ P'.ifO = ifO' ∧ P'.ccO = ccO' ∧
            P'.nextIdx = octNextIdx G sW' ifI' ccI') ∧
          (octIsMaximal G sW' oIF' ifI' ccI' = true →
            (insert w sI.toFinset ∪ ifI', ccI') ∈ stepDo.ret.2.1) := by
        dsimp only [stepDo]
        set qIfI := Q.ifI.filter fun u ↦ ¬ G.Adj w u
        set qCcI := Q.ccI.filter fun y ↦ G.Adj w y
        set qIfO := Q.ifO.filter fun u ↦ ¬ G.Adj w u
        set qCcO := Q.ccO.filter fun y ↦ G.Adj w y
        by_cases hcondQ : qCcI.Nonempty ∧
            octFutureMax G sP' qIfI qCcI qIfO qCcO = true ∧ (qCcI, qIfI) ∉ seen
        · simp only [eq_true hcondQ, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
          by_cases hsame : (ccI', ifI') = (qCcI, qIfI)
          · have hccEq : qCcI = ccI' := (congrArg Prod.fst hsame).symm
            have hifEq : qIfI = ifI' := (congrArg Prod.snd hsame).symm
            have hqIfO : qIfO = ifO' := by
              change (Q.ifO.filter fun u ↦ ¬ G.Adj w u) = P.ifO.filter fun u ↦ ¬ G.Adj w u
              rw [hQamb.1, hPamb.1, filter_sdiff_eq_sdiff_filter, filter_sdiff_eq_sdiff_filter]
              exact congrArg (fun s ↦ (ambIf.filter fun u ↦ ¬ G.Adj w u) \ s) hifEq
            have hqCcO : qCcO = ccO' := by
              change (Q.ccO.filter fun y ↦ G.Adj w y) = P.ccO.filter fun y ↦ G.Adj w y
              rw [hQamb.2, hPamb.2, filter_sdiff_eq_sdiff_filter, filter_sdiff_eq_sdiff_filter]
              exact congrArg (fun s ↦ (ambCc.filter fun y ↦ G.Adj w y) \ s) hccEq
            refine ⟨⟨⟨qIfI, qCcI, qIfO, qCcO, octNextIdx G sW' qIfI qCcI⟩, List.mem_cons_self,
              hifEq, hccEq, hqIfO, hqCcO, by rw [hifEq, hccEq]⟩, fun hmx ↦ ?_⟩
            simp only [hifEq, hccEq, hmx, ↓reduceIte, List.mem_cons, true_or]
          · have hnotSeen' : (ccI', ifI') ∉ insert (qCcI, qIfI) seen := by
              simp [hnotSeen, hsame]
            have hrec := ih (insert (qCcI, qIfI) seen) P hQsamb hPQs hskip hne hfm hnotSeen'
            refine ⟨?_, fun hmx ↦ ?_⟩
            · obtain ⟨P', hP', h1⟩ := hrec.1
              exact ⟨P', List.mem_cons_of_mem _ hP', h1⟩
            · split_ifs
              · exact List.mem_cons_of_mem _ (hrec.2 hmx)
              · exact hrec.2 hmx
        · simp only [hcondQ, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
          exact ih seen P hQsamb hPQs hskip hne hfm hnotSeen
      cases hQn : Q.nextIdx with
      | none => simp only [Bool.false_eq_true, ↓reduceIte]; exact hbranch
      | some j₀ =>
        by_cases hjlt : j₀ < j
        · simp only [decide_eq_true hjlt, ↓reduceIte]
          exact ih seen P hQsamb hPQs hskip hne hfm hnotSeen
        · simp only [decide_eq_false hjlt, Bool.false_eq_true, ↓reduceIte]; exact hbranch

/-- Completeness of `octExpandBagAux`: if expanding at index `idx < rem.length` yields a nonempty
blueprint list `cbps`, then the child bag for `rem[idx]` appears in the returned child bag list
and every output emitted at `rem[idx]` appears in the returned output list. -/
private theorem octExpandBagAux_complete_mem {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    (sI : List V) (bps : List (OctBlueprint V)) (oIF : Finset V) :
    ∀ (rem : List V) (j : ℕ) (sPcur : Finset V) (idx : ℕ) (hidx : idx < rem.length),
      let w := rem[idx]'hidx
      let sW' := rem.drop (idx + 1)
      let sP' := sPcur ∪ (rem.take idx).toFinset
      let oIF' := oIF.filter fun u ↦ ¬ G.Adj w u
      let res1 := (octExpandBps G costExp sI w sW' sP' oIF' (j + idx) bps ∅).ret
      (res1.1 ≠ [] →
        (⟨sI ++ [w], sW', sP', oIF', res1.1⟩ : OctBag V) ∈
          (octExpandBagAux G costExp sI bps oIF rem j sPcur).ret.1) ∧
      (∀ p ∈ res1.2.1, p ∈ (octExpandBagAux G costExp sI bps oIF rem j sPcur).ret.2.1) := by
  intro rem
  induction rem with
  | nil => intro _ _ _ hidx; cases hidx
  | cons u us ih =>
    intro j sPcur idx hidx
    rw [octExpandBagAux_cons]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_zero,
        List.toFinset_nil, Finset.union_empty, Nat.add_zero]
      constructor
      · intro hne
        have hnotEmpty :
            (octExpandBps G costExp sI u us sPcur
              (oIF.filter fun x ↦ ¬ G.Adj u x) j bps ∅).ret.1.isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr hne
        simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]
      · intro p hp
        exact List.mem_append_left _ hp
    | succ idx' =>
      have hidx' : idx' < us.length := Nat.lt_of_succ_lt_succ hidx
      have hrec := ih (j + 1) (insert u sPcur) idx' hidx'
      have hadd : j + (idx' + 1) = j + 1 + idx' := by omega
      have hsPeq : sPcur ∪ ((u :: us).take (idx' + 1)).toFinset =
          insert u sPcur ∪ (us.take idx').toFinset := by
        ext x
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      simp only [List.getElem_cons_succ, List.drop_succ_cons, hsPeq, hadd]
      constructor
      · intro hne
        have hmem := hrec.1 hne
        split_ifs
        · exact hmem
        · exact List.mem_cons_of_mem _ hmem
      · intro p hp
        exact List.mem_append_right _ (hrec.2 p hp)

end OctCompleteWorklistHelpers

section BackwardLiftingAndComplete

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Target blueprint invariant at prefix length `t` (`1 ≤ t ≤ r`) along
`targetSI = xs.filter (· ∈ A)` when `B` intersects `oppSet` (`D.R` or `D.L`). -/
private structure TargetBP (G : SimpleGraph V) [DecidableRel G.Adj]
    (xs : List V) (sideSet : Finset V) (A B : Finset V)
    (t k : ℕ) (ifI ccI : Finset V) : Prop where
  b_subset : B ⊆ ccI
  ifI_eq : ifI = (sideSet ∩ indepFrom G ((xs.filter fun u ↦ decide (u ∈ A)).take t).toFinset) ∩
    commonNeigh G ccI
  ccI_mis : IsMaximalIndepIn G
    (commonNeigh G (((xs.filter fun u ↦ decide (u ∈ A)).take t).toFinset ∪ ifI)) ccI
  no_sP : ∀ x ∈ (xs.take (k + 1)).toFinset \ ((xs.filter fun u ↦ decide (u ∈ A)).take t).toFinset,
    ¬ (x ∈ commonNeigh G ccI ∧ x ∈ indepFrom G ifI)

private lemma targetBP_futureMax {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} {sideSet oppSet A B : Finset V}
    (hUnion : sideSet ∪ oppSet = D.L ∪ D.R)
    (hOppInd : G.IsIndepSet (oppSet : Set V))
    (hBopp : (B ∩ oppSet).Nonempty)
    {t k : ℕ} {ifI ccI : Finset V}
    (htbp : TargetBP G xs sideSet A B t k ifI ccI) :
    let sI := (xs.filter fun u ↦ decide (u ∈ A)).take t
    let sP := (xs.take (k + 1)).toFinset \ sI.toFinset
    let ifO := ((D.L ∪ D.R) ∩ indepFrom G sI.toFinset) \ ifI
    let ccO := commonNeigh G sI.toFinset \ ccI
    octFutureMax G sP ifI ccI ifO ccO = true := by
  dsimp only
  rw [octFutureMax_eq_true_iff]
  refine ⟨htbp.no_sP, fun y hy ⟨hyInd, hyCN⟩ ↦ ?_, fun z hz ⟨_, hzCN⟩ ↦ ?_⟩
  · obtain ⟨hyCNsI, hyNotCc⟩ := Finset.mem_sdiff.mp hy
    have hyUnion :
        y ∈ commonNeigh G (((xs.filter fun u ↦ decide (u ∈ A)).take t).toFinset ∪ ifI) := by
      rw [commonNeigh_union]
      exact Finset.mem_inter.mpr ⟨hyCNsI, hyCN⟩
    obtain ⟨b, hb, hadj⟩ := htbp.ccI_mis.exists_adj y hyUnion hyNotCc
    exact mem_indepFrom.mp hyInd b hb hadj
  · obtain ⟨hzLR, hzNotIf⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzU, hzIndSI⟩ := Finset.mem_inter.mp hzLR
    rw [← hUnion] at hzU
    rcases Finset.mem_union.mp hzU with hzSide | hzOpp
    · apply hzNotIf
      rw [htbp.ifI_eq]
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hzSide, hzIndSI⟩, hzCN⟩
    · obtain ⟨b, hb⟩ := hBopp
      obtain ⟨hbB, hbOpp⟩ := Finset.mem_inter.mp hb
      have hadj : G.Adj z b := mem_commonNeigh.mp hzCN b (htbp.b_subset hbB)
      exact hOppInd hzOpp hbOpp (G.ne_of_adj hadj) hadj

private lemma targetBP_top {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V}
    (hSsub : xs.toFinset ⊆ D.O) (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {sideSet oppSet A B : Finset V}
    (hUnion : sideSet ∪ oppSet = D.L ∪ D.R)
    (hSideInd : G.IsIndepSet (sideSet : Set V))
    (hOppInd : G.IsIndepSet (oppSet : Set V))
    (hSideDisj : Disjoint sideSet D.O)
    (hM : IsMaximalInducedBiclique G A B)
    (hAOsubS : A ∩ D.O ⊆ xs.toFinset)
    (hBopp : (B ∩ oppSet).Nonempty)
    {k : ℕ}
    (htake1 : (xs.take (k + 1)).filter (fun u ↦ decide (u ∈ A)) =
      xs.filter fun u ↦ decide (u ∈ A)) :
    let targetSI := xs.filter fun u ↦ decide (u ∈ A)
    let r := targetSI.length
    TargetBP G xs sideSet A B r k (A \ D.O) B ∧
    octIsMaximal G (xs.drop (k + 1)) ((D.O \ xs.toFinset) ∩ indepFrom G targetSI.toFinset)
      (A \ D.O) B = true := by
  set p : V → Bool := fun u ↦ decide (u ∈ A)
  set targetSI := xs.filter p
  set r := targetSI.length
  have htarget_fin : targetSI.toFinset = A ∩ D.O := by
    ext u
    simp only [targetSI, p, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
    exact ⟨fun ⟨huS, huA⟩ ↦ ⟨huA, hSsub (List.mem_toFinset.mpr huS)⟩,
      fun ⟨huA, huO⟩ ↦ ⟨List.mem_toFinset.mp (hAOsubS (Finset.mem_inter.mpr ⟨huA, huO⟩)), huA⟩⟩
  have htake_r : targetSI.take r = targetSI := List.take_length
  have hA_eq : targetSI.toFinset ∪ (A \ D.O) = A := by
    rw [htarget_fin]; ext x; simp
  have hMleft := (isMaximalInducedBiclique_iff.mp hM).2.1
  have hMright := (isMaximalInducedBiclique_iff.mp hM).2.2
  have hA_sdiff_sub : A \ D.O ⊆ sideSet := by
    intro a ha
    obtain ⟨haA, haNotO⟩ := Finset.mem_sdiff.mp ha
    have haU : a ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ a
    have haLR : a ∈ D.L ∪ D.R := (Finset.mem_union.mp haU).resolve_right haNotO
    rw [← hUnion] at haLR
    refine (Finset.mem_union.mp haLR).resolve_right fun haOpp ↦ ?_
    obtain ⟨b, hb⟩ := hBopp
    obtain ⟨hbB, hbOpp⟩ := Finset.mem_inter.mp hb
    have hadj := hM.biclique.complete a haA b hbB
    exact hOppInd haOpp hbOpp (G.ne_of_adj hadj) hadj
  have hifEq : A \ D.O = (sideSet ∩ indepFrom G (targetSI.take r).toFinset) ∩ commonNeigh G B := by
    rw [htake_r, htarget_fin]
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨haA, _⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hA_sdiff_sub ha,
        mem_indepFrom.mpr fun x hx hadj ↦
          hM.biclique.left_indep haA (Finset.mem_inter.mp hx).1 (G.ne_of_adj hadj) hadj⟩,
        mem_commonNeigh.mpr fun b hb ↦ hM.biclique.complete a haA b hb⟩
    · intro z hz
      obtain ⟨hzSI, hzCN⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzSide, hzIndAO⟩ := Finset.mem_inter.mp hzSI
      have hzNotO : z ∉ D.O := Finset.disjoint_left.mp hSideDisj hzSide
      have hzIndA : z ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
        by_cases haO : a ∈ D.O
        · exact mem_indepFrom.mp hzIndAO a (Finset.mem_inter.mpr ⟨ha, haO⟩) hadj
        · exact hSideInd hzSide (hA_sdiff_sub (Finset.mem_sdiff.mpr ⟨ha, haO⟩))
            (G.ne_of_adj hadj) hadj
      have hzA : z ∈ A := by
        by_contra hzNotA
        exact hMleft z hzNotA hzIndA hzCN
      exact Finset.mem_sdiff.mpr ⟨hzA, hzNotO⟩
  have hBmis : IsMaximalIndepIn G (commonNeigh G ((targetSI.take r).toFinset ∪ (A \ D.O))) B := by
    rw [htake_r, hA_eq]
    refine ⟨fun b hb ↦ mem_commonNeigh.mpr fun a ha ↦ (hM.biclique.complete a ha b hb).symm,
      hM.biclique.right_indep, fun y hy hyNotB ↦ ?_⟩
    by_contra hno; push Not at hno
    exact hMright y hyNotB (mem_indepFrom.mpr fun b hb hadj ↦ hno b hb hadj) hy
  have hnoS : ∀ x ∈ xs.toFinset, x ∉ targetSI.toFinset →
      ¬ (x ∈ commonNeigh G B ∧ x ∈ indepFrom G (A \ D.O)) := by
    intro x hxS hxNotT ⟨hxCN, hxInd⟩
    have hxNotA : x ∉ A := fun hxA ↦
      hxNotT (htarget_fin.symm ▸ Finset.mem_inter.mpr ⟨hxA, hSsub hxS⟩)
    have hxIndA : x ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
      by_cases haO : a ∈ D.O
      · exact hSind hxS (hAOsubS (Finset.mem_inter.mpr ⟨ha, haO⟩)) (G.ne_of_adj hadj) hadj
      · exact mem_indepFrom.mp hxInd a (Finset.mem_sdiff.mpr ⟨ha, haO⟩) hadj
    exact hMleft x hxNotA hxIndA hxCN
  refine ⟨⟨Finset.Subset.rfl, hifEq, hBmis, fun x hx ↦ ?_⟩, ?_⟩
  · obtain ⟨hxTake, hxNotT⟩ := Finset.mem_sdiff.mp hx
    rw [htake_r] at hxNotT
    exact hnoS x (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hxTake))) hxNotT
  · rw [octIsMaximal_eq_true_iff, octNextIdx_eq_none_iff]
    refine ⟨fun w hw ↦ ?_, fun o ho ⟨hoCN, hoInd⟩ ↦ ?_⟩
    · have hwS : w ∈ xs.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_drop hw)
      have hwNotT : w ∉ targetSI.toFinset := by
        intro hwT
        have hwA : w ∈ A := (Finset.mem_inter.mp (htarget_fin ▸ hwT)).1
        have hdrop_nil : (xs.drop (k + 1)).filter p = [] := by
          have h1 : (xs.take (k + 1) ++ xs.drop (k + 1)).filter p =
              (xs.take (k + 1)).filter p := by
            rw [List.take_append_drop, htake1]
          exact filter_eq_nil_of_filter_append_eq h1
        have hwIn : w ∈ (xs.drop (k + 1)).filter p :=
          List.mem_filter.mpr ⟨hw, decide_eq_true hwA⟩
        rw [hdrop_nil] at hwIn
        cases hwIn
      exact hnoS w hwS hwNotT
    · obtain ⟨hoOS, hoIndT⟩ := Finset.mem_inter.mp ho
      obtain ⟨hoO, hoNotS⟩ := Finset.mem_sdiff.mp hoOS
      have hoNotA : o ∉ A := fun hoA ↦
        hoNotS (hAOsubS (Finset.mem_inter.mpr ⟨hoA, hoO⟩))
      have hoIndA : o ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
        by_cases haO : a ∈ D.O
        · exact mem_indepFrom.mp hoIndT a
            (htarget_fin.symm ▸ Finset.mem_inter.mpr ⟨ha, haO⟩) hadj
        · exact mem_indepFrom.mp hoInd a (Finset.mem_sdiff.mpr ⟨ha, haO⟩) hadj
      exact hMleft o hoNotA hoIndA hoCN

/-- Backward lifting lemma: given a `TargetBP` at prefix length `t + 1`, lifts it to a `TargetBP`
at prefix length `t` whose expansion by `w = xs[k₂]` recovers `(ifI', ccI')` exactly and is not
pruned by `next < j`. -/
private lemma targetBP_lift {G : SimpleGraph V} [DecidableRel G.Adj]
    {xs : List V} (hxs : xs.Nodup) {sideSet A B : Finset V}
    {t k₁ k₂ : ℕ} (hk₂ : k₂ < xs.length) (hlt : k₁ < k₂)
    (htlt : t < (xs.filter fun u ↦ decide (u ∈ A)).length)
    (hget₂ : xs[k₂]'hk₂ = (xs.filter fun u ↦ decide (u ∈ A))[t]'htlt)
    (htake1_1 : (xs.take (k₁ + 1)).filter (fun u ↦ decide (u ∈ A)) =
      (xs.filter fun u ↦ decide (u ∈ A)).take t)
    (htake0_2 : (xs.take k₂).filter (fun u ↦ decide (u ∈ A)) =
      (xs.filter fun u ↦ decide (u ∈ A)).take t)
    {ifI' ccI' : Finset V}
    (htbp' : TargetBP G xs sideSet A B (t + 1) k₂ ifI' ccI') :
    let w := xs[k₂]'hk₂
    let sW₁ := xs.drop (k₁ + 1)
    let j := k₂ - (k₁ + 1)
    ∃ ifI ccI : Finset V,
      TargetBP G xs sideSet A B t k₁ ifI ccI ∧
      ifI.filter (fun u ↦ ¬ G.Adj w u) = ifI' ∧
      ccI.filter (fun y ↦ G.Adj w y) = ccI' ∧
      (match octNextIdx G sW₁ ifI ccI with
        | none => false
        | some j₀ => decide (j₀ < j)) = false := by
  set p : V → Bool := fun u ↦ decide (u ∈ A)
  set targetSI := xs.filter p
  set sI₁ := targetSI.take t
  set sI₂ := targetSI.take (t + 1)
  set w := xs[k₂]'hk₂
  set sW₁ := xs.drop (k₁ + 1)
  set j := k₂ - (k₁ + 1)
  have hsI₂_eq : sI₂ = sI₁ ++ [w] := by
    rw [show sI₂ = targetSI.take (t + 1) from rfl, List.take_succ_eq_append_getElem htlt, hget₂]
  have hsI₂_fin : sI₂.toFinset = insert w sI₁.toFinset := by
    rw [hsI₂_eq]; ext x; simp [or_comm]
  have hsI₁_sub : sI₁.toFinset ⊆ sI₂.toFinset := by
    rw [hsI₂_fin]; exact Finset.subset_insert w _
  have hccI'_sub : ccI' ⊆ commonNeigh G (sI₁.toFinset ∪ ifI') :=
    htbp'.ccI_mis.subset.trans (commonNeigh_anti (Finset.union_subset_union_left hsI₁_sub))
  obtain ⟨ccI, hccI'_le, hccI_mis0⟩ :=
    exists_isMaximalIndepIn_superset G hccI'_sub htbp'.ccI_mis.isIndep
  set ifI := (sideSet ∩ indepFrom G sI₁.toFinset) ∩ commonNeigh G ccI
  have hifI'_sub : ifI' ⊆ ifI := by
    intro a ha
    have ha0 := ha
    rw [htbp'.ifI_eq] at ha
    obtain ⟨haSI, _⟩ := Finset.mem_inter.mp ha
    obtain ⟨haSide, haInd₂⟩ := Finset.mem_inter.mp haSI
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨haSide,
      indepFrom_anti hsI₁_sub haInd₂⟩, mem_commonNeigh.mpr fun b hb ↦ ?_⟩
    exact (mem_commonNeigh.mp (hccI_mis0.subset hb) a (Finset.mem_union_right _ ha0)).symm
  have hccI_mis : IsMaximalIndepIn G (commonNeigh G (sI₁.toFinset ∪ ifI)) ccI := by
    refine ⟨fun b hb ↦ ?_, hccI_mis0.isIndep, fun y hy hyNot ↦ ?_⟩
    · rw [commonNeigh_union]
      refine Finset.mem_inter.mpr ⟨?_, mem_commonNeigh.mpr fun a ha ↦ ?_⟩
      · exact commonNeigh_anti Finset.subset_union_left (hccI_mis0.subset hb)
      · exact (mem_commonNeigh.mp (Finset.mem_inter.mp ha).2 b hb).symm
    · have hy0 : y ∈ commonNeigh G (sI₁.toFinset ∪ ifI') :=
        commonNeigh_anti (Finset.union_subset_union_right hifI'_sub) hy
      exact hccI_mis0.exists_adj y hy0 hyNot
  have hgap_nil : ((xs.drop (k₁ + 1)).take j).filter p = [] := by
    have hsplit : xs.take k₂ = xs.take (k₁ + 1) ++ (xs.drop (k₁ + 1)).take j :=
      take_eq_take_append_drop_take xs (by omega)
    have hfeq : (xs.take (k₁ + 1) ++ (xs.drop (k₁ + 1)).take j).filter p =
        (xs.take (k₁ + 1)).filter p := by
      rw [← hsplit, htake0_2, htake1_1]
    exact filter_eq_nil_of_filter_append_eq hfeq
  have hsP₁_sub : (xs.take (k₁ + 1)).toFinset \ sI₁.toFinset ⊆
      (xs.take (k₂ + 1)).toFinset \ sI₂.toFinset := by
    intro x hx
    obtain ⟨hxTake, hxNot₁⟩ := Finset.mem_sdiff.mp hx
    have hxTake₂ : x ∈ (xs.take (k₂ + 1)).toFinset := by
      rw [List.mem_toFinset] at hxTake ⊢
      have hsub := take_eq_take_append_drop_take xs (show k₁ + 1 ≤ k₂ + 1 by omega)
      rw [hsub]
      exact List.mem_append_left _ hxTake
    have hxNot₂ : x ∉ sI₂.toFinset := by
      intro hx₂
      rw [hsI₂_fin, Finset.mem_insert] at hx₂
      rcases hx₂ with rfl | hx₁
      · obtain ⟨t', ht', heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxTake)
        have ht'lt : t' < k₁ + 1 := by rw [List.length_take] at ht'; omega
        rw [List.getElem_take] at heq
        have := (List.Nodup.getElem_inj_iff hxs).mp heq
        omega
      · exact hxNot₁ hx₁
    exact Finset.mem_sdiff.mpr ⟨hxTake₂, hxNot₂⟩
  have htbp : TargetBP G xs sideSet A B t k₁ ifI ccI :=
    ⟨htbp'.b_subset.trans hccI'_le, rfl, hccI_mis, fun x hx ⟨hxCN, hxInd⟩ ↦
      htbp'.no_sP x (hsP₁_sub hx)
        ⟨commonNeigh_anti hccI'_le hxCN, indepFrom_anti hifI'_sub hxInd⟩⟩
  refine ⟨ifI, ccI, htbp, ?_, ?_, ?_⟩
  · apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨haIf, haNotAdj⟩ := Finset.mem_filter.mp ha
      obtain ⟨haSI, haCN⟩ := Finset.mem_inter.mp haIf
      obtain ⟨haSide, haInd₁⟩ := Finset.mem_inter.mp haSI
      rw [htbp'.ifI_eq]
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨haSide,
        mem_indepFrom.mpr fun x hx hadj ↦ ?_⟩, commonNeigh_anti hccI'_le haCN⟩
      rw [hsI₂_fin, Finset.mem_insert] at hx
      rcases hx with rfl | hx₁
      · exact haNotAdj hadj.symm
      · exact mem_indepFrom.mp haInd₁ x hx₁ hadj
    · intro a ha
      refine Finset.mem_filter.mpr ⟨hifI'_sub ha, ?_⟩
      rw [htbp'.ifI_eq] at ha
      have haInd₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
      exact fun hadj ↦ mem_indepFrom.mp haInd₂ w (hsI₂_fin ▸ Finset.mem_insert_self w _) hadj.symm
  · have hinter := inter_eq_of_isMaximalIndepIn htbp'.ccI_mis hccI_mis0.isIndep hccI'_le
    calc ccI.filter (fun y ↦ G.Adj w y)
        = ccI ∩ commonNeigh G (sI₂.toFinset ∪ ifI') := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hyCc, hwy⟩
            refine ⟨hyCc, mem_commonNeigh.mpr fun a ha ↦ ?_⟩
            rcases Finset.mem_union.mp ha with ha₂ | haIf
            · rw [hsI₂_fin, Finset.mem_insert] at ha₂
              rcases ha₂ with rfl | ha₁
              · exact hwy.symm
              · exact mem_commonNeigh.mp (hccI_mis0.subset hyCc) a (Finset.mem_union_left _ ha₁)
            · exact mem_commonNeigh.mp (hccI_mis0.subset hyCc) a (Finset.mem_union_right _ haIf)
          · rintro ⟨hyCc, hyCN⟩
            exact ⟨hyCc, (mem_commonNeigh.mp hyCN w
              (Finset.mem_union_left _ (hsI₂_fin ▸ Finset.mem_insert_self w _))).symm⟩
      _ = ccI' := hinter
  · cases hnxt : octNextIdx G sW₁ ifI ccI with
    | none => rfl
    | some j₀ =>
      rw [decide_eq_false_iff_not]
      intro hj₀lt
      obtain ⟨hj₀len, ⟨huCN, huInd⟩, _⟩ := (octNextIdx_eq_some_iff G sW₁ ifI ccI j₀).mp hnxt
      set u := sW₁[j₀]'hj₀len
      have huInGap : u ∈ (xs.drop (k₁ + 1)).take j := by
        refine List.mem_iff_getElem.mpr ⟨j₀, ?_, ?_⟩
        · rw [List.length_take, List.length_drop]
          simp only [sW₁, List.length_drop] at hj₀len
          omega
        · rw [List.getElem_take]
      have huTake₂ : u ∈ (xs.take (k₂ + 1)).toFinset := by
        rw [List.mem_toFinset]
        have h1 := take_eq_take_append_drop_take xs (show k₁ + 1 ≤ k₂ by omega)
        have h2 : xs.take (k₂ + 1) = xs.take k₂ ++ [w] := List.take_succ_eq_append_getElem hk₂
        rw [h2, h1]
        exact List.mem_append_left _ (List.mem_append_right _ huInGap)
      have huNotSI₂ : u ∉ sI₂.toFinset := by
        intro hu₂
        rw [List.mem_toFinset] at hu₂
        have huInFilter : u ∈ targetSI := List.mem_of_mem_take hu₂
        have hpu : p u = true := (List.mem_filter.mp huInFilter).2
        have huNil : u ∈ ((xs.drop (k₁ + 1)).take j).filter p :=
          List.mem_filter.mpr ⟨huInGap, hpu⟩
        rw [hgap_nil] at huNil
        cases huNil
      exact htbp'.no_sP u (Finset.mem_sdiff.mpr ⟨huTake₂, huNotSI₂⟩)
        ⟨commonNeigh_anti hccI'_le huCN, indepFrom_anti hifI'_sub huInd⟩

/-- Base step: for any `TargetBP` at prefix length `t = 1`, `octInitAux` emits an initial bag
matching `(sI = [xs[k₁]], sW = xs.drop (k₁ + 1), ...)` containing a blueprint `(ifI₁, ccI₁)` and
satisfying the ambient complement equations. -/
private theorem targetBP_init_bag {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp : ℕ)
    {ls rs os xs : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup) (hxs : xs.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (hSsub : xs.toFinset ⊆ D.O)
    {sideSet oppSet A B : Finset V}
    (hside : (sideSet = D.L ∧ oppSet = D.R) ∨ (sideSet = D.R ∧ oppSet = D.L))
    (hBne : B.Nonempty) (hBopp : (B ∩ oppSet).Nonempty)
    {k₁ : ℕ} (hk₁ : k₁ < xs.length)
    (hpos : 0 < (xs.filter fun u ↦ decide (u ∈ A)).length)
    (hget₁ : xs[k₁]'hk₁ = (xs.filter fun u ↦ decide (u ∈ A))[0]'hpos)
    {ifI₁ ccI₁ : Finset V}
    (htbp₁ : TargetBP G xs sideSet A B 1 k₁ ifI₁ ccI₁) :
    let v := xs[k₁]'hk₁
    let sP₁ := (xs.take (k₁ + 1)).toFinset \ ({v} : Finset V)
    let oIF₁ := (D.O \ xs.toFinset) ∩ indepFrom G ({v} : Finset V)
    ∃ H ∈ (octInitAux G D costStep costExp ls rs os xs.toFinset xs ∅).ret.1,
      H.sI = [v] ∧ H.sW = xs.drop (k₁ + 1) ∧ H.sP = sP₁ ∧ H.oIF = oIF₁ ∧
      (∀ Q ∈ H.bps,
        Q.ifO = ((D.L ∪ D.R) ∩ indepFrom G ({v} : Finset V)) \ Q.ifI ∧
        Q.ccO = commonNeigh G ({v} : Finset V) \ Q.ccI ∧
        Q.nextIdx = octNextIdx G H.sW Q.ifI Q.ccI) ∧
      ∃ P ∈ H.bps, P.ifI = ifI₁ ∧ P.ccI = ccI₁ := by
  have hUnion : sideSet ∪ oppSet = D.L ∪ D.R := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.union_comm D.R D.L
  have hOppInd : G.IsIndepSet (oppSet : Set V) := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D.indep_R
    · exact D.indep_L
  set v := xs[k₁]'hk₁
  have hvEq : (xs.filter fun u ↦ decide (u ∈ A)).take 1 = [v] := by
    rw [List.take_succ_eq_append_getElem hpos, List.take_zero, List.nil_append, hget₁]
  have hvFin : ((xs.filter fun u ↦ decide (u ∈ A)).take 1).toFinset = {v} := by
    rw [hvEq]; simp
  have hvO : v ∈ D.O := hSsub (List.mem_toFinset.mpr (List.getElem_mem hk₁))
  have hsP₁_eq : (xs.take k₁).toFinset = (xs.take (k₁ + 1)).toFinset \ ({v} : Finset V) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset]
    rw [List.take_succ_eq_append_getElem hk₁, List.mem_append, List.mem_singleton]
    constructor
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      rintro rfl
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hx
      have htlt : t < k₁ := by rw [List.length_take] at ht; omega
      rw [List.getElem_take] at heq
      have := (List.Nodup.getElem_inj_iff hxs).mp heq
      omega
    · rintro ⟨hx | rfl, hne⟩
      · exact hx
      · exact absurd rfl hne
  have hoIF_eq : ((D.O \ xs.toFinset).filter fun u ↦ ¬ G.Adj v u) =
      (D.O \ xs.toFinset) ∩ indepFrom G ({v} : Finset V) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, mem_indepFrom, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ h3 hadj ↦ h2 (h3 ▸ hadj.symm)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hadj ↦ h2 v rfl hadj.symm⟩⟩
  have hlr_eq : (D.L ∪ D.R) \ G.neighborFinset v =
      (D.L ∪ D.R) ∩ indepFrom G ({v} : Finset V) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset, mem_indepFrom,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ h3 hadj ↦ h2 (h3 ▸ hadj.symm)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hadj ↦ h2 v rfl hadj.symm⟩⟩
  have hneigh_eq : G.neighborFinset v = commonNeigh G ({v} : Finset V) := by
    ext u
    simp only [G.mem_neighborFinset, mem_commonNeigh, Finset.mem_singleton]
    exact ⟨fun h _ h1 ↦ h1 ▸ h.symm, fun h ↦ (h v rfl).symm⟩
  have hccNe : ccI₁.Nonempty := hBne.mono htbp₁.b_subset
  have hfm : octFutureMax G (xs.take k₁).toFinset ifI₁ ccI₁
      (((D.L ∪ D.R) \ G.neighborFinset v) \ ifI₁) (G.neighborFinset v \ ccI₁) = true := by
    have h0 := targetBP_futureMax hUnion hOppInd hBopp htbp₁
    dsimp only at h0
    rw [hvFin, ← hsP₁_eq, ← hlr_eq, ← hneigh_eq] at h0
    exact h0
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
  have haux : ∀ d k, k₁ - k = d → k ≤ k₁ →
      ∃ H ∈ (octInitAux G D costStep costExp ls rs os xs.toFinset
          (xs.drop k) (xs.take k).toFinset).ret.1,
        H.sI = [v] ∧ H.sW = xs.drop (k₁ + 1) ∧
        H.sP = (xs.take (k₁ + 1)).toFinset \ ({v} : Finset V) ∧
        H.oIF = (D.O \ xs.toFinset) ∩ indepFrom G ({v} : Finset V) ∧
        (∀ Q ∈ H.bps,
          Q.ifO = ((D.L ∪ D.R) ∩ indepFrom G ({v} : Finset V)) \ Q.ifI ∧
          Q.ccO = commonNeigh G ({v} : Finset V) \ Q.ccI ∧
          Q.nextIdx = octNextIdx G H.sW Q.ifI Q.ccI) ∧
        ∃ P ∈ H.bps, P.ifI = ifI₁ ∧ P.ccI = ccI₁ := by
    intro d
    induction d with
    | zero =>
      intro k hd hle
      have hkEq : k = k₁ := by omega
      subst k
      rw [List.drop_eq_getElem_cons hk₁, octInitAux_cons]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      set nV := (ls ++ rs ++ os).filter fun u ↦ decide (G.Adj v u)
      set x2 := ls.filter fun u ↦ decide (¬ G.Adj v u)
      set y2 := (rs.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
      set x3 := rs.filter fun u ↦ decide (¬ G.Adj v u)
      set y3 := (ls.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
      set lrNonNeigh := (D.L ∪ D.R) \ G.neighborFinset v
      set oIF := (D.O \ xs.toFinset).filter fun u ↦ ¬ G.Adj v u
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
      have hcand : (ifI₁, ccI₁) ∈ cands1 ++ cands2 ++ cands3 := by
        by_cases hifE : ifI₁ = ∅
        · refine List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨ccI₁, ?_, by rw [hifE]⟩))
          refine List.mem_filter.mpr ⟨(tsukiyamaMIS_mem_iff G costStep hnV_nd ccI₁).mpr ?_,
            decide_eq_true ⟨hccNe, fun u hu huCN ↦ ?_⟩⟩
          · have hmis0 := htbp₁.ccI_mis
            rw [hvFin, hifE, Finset.union_empty, ← hneigh_eq] at hmis0
            rw [hnV_fin]; exact hmis0
          · have huLR : u ∈ (D.L ∪ D.R) ∩ indepFrom G ({v} : Finset V) := hlr_eq ▸ hu
            obtain ⟨huU, huIndV⟩ := Finset.mem_inter.mp huLR
            rw [← hUnion] at huU
            rcases Finset.mem_union.mp huU with huSide | huOpp
            · have huIf : u ∈ ifI₁ := by
                rw [htbp₁.ifI_eq, hvFin]
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huSide, huIndV⟩, huCN⟩
              rw [hifE] at huIf; exact Finset.notMem_empty u huIf
            · obtain ⟨b, hb⟩ := hBopp
              obtain ⟨hbB, hbOpp⟩ := Finset.mem_inter.mp hb
              have hadj := mem_commonNeigh.mp huCN b (htbp₁.b_subset hbB)
              exact hOppInd huOpp hbOpp (G.ne_of_adj hadj) hadj
        · have hifNe : ifI₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hifE
          have hMside : ∀ {S : Finset V}, G.IsIndepSet (S : Set V) → sideSet = S →
              IsMaximalCrossingBiclique G (S \ G.neighborFinset v)
                (G.neighborFinset v \ S) ifI₁ ccI₁ := by
            intro S hSind hSeq
            have hifEqS : ifI₁ = (S \ G.neighborFinset v) ∩ commonNeigh G ccI₁ := by
              rw [htbp₁.ifI_eq, hvFin, hSeq]
              congr 1; ext u
              simp only [Finset.mem_inter, Finset.mem_sdiff, G.mem_neighborFinset, mem_indepFrom,
                Finset.mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hadj ↦ h2 v rfl hadj.symm⟩,
                fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ h3 hadj ↦ h2 (h3 ▸ hadj.symm)⟩⟩
            have hCN_eq : (G.neighborFinset v \ S) ∩ commonNeigh G ifI₁ =
                commonNeigh G (({v} : Finset V) ∪ ifI₁) := by
              rw [commonNeigh_union, ← hneigh_eq]
              ext y; simp only [Finset.mem_inter, Finset.mem_sdiff]
              refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hyS ↦ ?_⟩, h2⟩⟩
              obtain ⟨a, ha⟩ := hifNe
              have haS : a ∈ S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hifEqS ▸ ha)).1).1
              have hadj := mem_commonNeigh.mp h2 a ha
              exact hSind hyS haS (G.ne_of_adj hadj) hadj
            rw [isMaximalCrossingBiclique_iff
              (hSind.mono (Finset.coe_subset.mpr Finset.sdiff_subset))]
            refine ⟨hifNe, hccNe, hifEqS, ?_⟩
            rw [hCN_eq]; simpa only [hvFin] using htbp₁.ccI_mis
          rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hp2 : (ifI₁, ccI₁) ∈ r2Res.mcbs :=
              (mcbRun_mem_iff costStep costExp hx2_nd hy2_nd hx2_ind (ifI₁, ccI₁)).mpr
                (by rw [hx2_fin, hy2_fin]; exact hMside D.indep_L rfl)
            have hnRempty : ((D.R \ G.neighborFinset v).filter fun r ↦
                r ∈ indepFrom G ifI₁ ∧ r ∈ commonNeigh G ccI₁) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr
              obtain ⟨hrRN, _, hrCN⟩ := Finset.mem_filter.mp hr
              obtain ⟨b, hb⟩ := hBopp
              obtain ⟨hbB, hbR⟩ := Finset.mem_inter.mp hb
              have hadj := mem_commonNeigh.mp hrCN b (htbp₁.b_subset hbB)
              exact D.indep_R (Finset.mem_sdiff.mp hrRN).1 hbR (G.ne_of_adj hadj) hadj
            refine List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.mpr ⟨(ifI₁, ccI₁), hp2, ?_⟩))
            simp only [hnRempty, Finset.union_empty]
          · have hp3 : (ifI₁, ccI₁) ∈ r3Res.mcbs :=
              (mcbRun_mem_iff costStep costExp hx3_nd hy3_nd hx3_ind (ifI₁, ccI₁)).mpr
                (by rw [hx3_fin, hy3_fin]; exact hMside D.indep_R rfl)
            refine List.mem_append_right _
              (List.mem_filter.mpr ⟨hp3, decide_eq_true fun l hl ⟨_, hlCN⟩ ↦ ?_⟩)
            obtain ⟨b, hb⟩ := hBopp
            obtain ⟨hbB, hbL⟩ := Finset.mem_inter.mp hb
            have hadj := mem_commonNeigh.mp hlCN b (htbp₁.b_subset hbB)
            exact D.indep_L (Finset.mem_sdiff.mp hl).1 hbL (G.ne_of_adj hadj) hadj
      have hfSpec := octFilterInit_spec (G := G) v (xs.drop (k₁ + 1)) (xs.take k₁).toFinset oIF
        (G.neighborFinset v) lrNonNeigh (cands1 ++ cands2 ++ cands3) ∅
      obtain ⟨P, hP, hPif, hPcc⟩ :=
        hfSpec.2.2.1 (ifI₁, ccI₁) hcand hccNe hfm (Finset.notMem_empty _)
      set bps := (octFilterInit G v (xs.drop (k₁ + 1)) (xs.take k₁).toFinset oIF
        (G.neighborFinset v) lrNonNeigh (cands1 ++ cands2 ++ cands3) ∅).1
      have hnotEmpty : bps.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hP)
      refine ⟨⟨[v], xs.drop (k₁ + 1), (xs.take k₁).toFinset, oIF, bps⟩, ?_,
        rfl, rfl, hsP₁_eq, hoIF_eq, ?_, ⟨P, hP, hPif, hPcc⟩⟩
      · simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        exact Or.inl rfl
      · intro Q hQ
        obtain ⟨_, _, _, _, hQifO, hQccO, hQnext⟩ := hfSpec.1 Q hQ
        exact ⟨by rw [hQifO, hlr_eq], by rw [hQccO, hneigh_eq], hQnext⟩
    | succ d' ih =>
      intro k hd hle
      have hklt : k < xs.length := by omega
      have hrec := ih (k + 1) (by omega) (by omega)
      rw [List.drop_eq_getElem_cons hklt, octInitAux_cons]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have htake_eq : insert (xs[k]'hklt) (xs.take k).toFinset = (xs.take (k + 1)).toFinset := by
        rw [List.take_succ_eq_append_getElem hklt]
        ext x
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton,
          or_comm]
      obtain ⟨H, hH, hrest⟩ := hrec
      refine ⟨H, ?_, hrest⟩
      rw [htake_eq]
      split_ifs
      · exact hH
      · exact List.mem_cons_of_mem _ hH
  have h0 := haux k₁ 0 (Nat.sub_zero k₁) (Nat.zero_le k₁)
  simpa only [List.drop_zero, List.take_zero, List.toFinset_nil] using h0

/-- Inductive witness of a backward-lifted `TargetBP` chain from prefix length `t` up to
`r = |targetSI|`, ending at `(A \ D.O, B)` with `octIsMaximal = true`. -/
private inductive ReachesTarget (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OctDecomposition G) (xs : List V) (sideSet A B : Finset V) :
    ℕ → ℕ → Finset V → Finset V → Prop
  | base {k : ℕ} (hk : k < xs.length)
      (htake1 : (xs.take (k + 1)).filter (fun u ↦ decide (u ∈ A)) =
        xs.filter fun u ↦ decide (u ∈ A))
      (htbp : TargetBP G xs sideSet A B (xs.filter fun u ↦ decide (u ∈ A)).length k (A \ D.O) B)
      (hmx : octIsMaximal G (xs.drop (k + 1))
        ((D.O \ xs.toFinset) ∩ indepFrom G (xs.filter fun u ↦ decide (u ∈ A)).toFinset)
        (A \ D.O) B = true) :
      ReachesTarget G D xs sideSet A B
        (xs.filter fun u ↦ decide (u ∈ A)).length k (A \ D.O) B
  | step {t k₁ k₂ : ℕ} {ifI₁ ccI₁ ifI₂ ccI₂ : Finset V}
      (hk₁ : k₁ < xs.length) (hk₂ : k₂ < xs.length) (hlt : k₁ < k₂)
      (htlt : t < (xs.filter fun u ↦ decide (u ∈ A)).length)
      (hget₂ : xs[k₂]'hk₂ = (xs.filter fun u ↦ decide (u ∈ A))[t]'htlt)
      (htake1_1 : (xs.take (k₁ + 1)).filter (fun u ↦ decide (u ∈ A)) =
        (xs.filter fun u ↦ decide (u ∈ A)).take t)
      (htake0_2 : (xs.take k₂).filter (fun u ↦ decide (u ∈ A)) =
        (xs.filter fun u ↦ decide (u ∈ A)).take t)
      (htbp₁ : TargetBP G xs sideSet A B t k₁ ifI₁ ccI₁)
      (hifFilter : ifI₁.filter (fun u ↦ ¬ G.Adj (xs[k₂]'hk₂) u) = ifI₂)
      (hccFilter : ccI₁.filter (fun y ↦ G.Adj (xs[k₂]'hk₂) y) = ccI₂)
      (hnotPruned : (match octNextIdx G (xs.drop (k₁ + 1)) ifI₁ ccI₁ with
        | none => false
        | some j₀ => decide (j₀ < k₂ - (k₁ + 1))) = false)
      (hnext : ReachesTarget G D xs sideSet A B (t + 1) k₂ ifI₂ ccI₂) :
      ReachesTarget G D xs sideSet A B t k₁ ifI₁ ccI₁

private lemma reachesTarget_targetBP {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} {sideSet A B : Finset V}
    {t k : ℕ} {ifI ccI : Finset V}
    (h : ReachesTarget G D xs sideSet A B t k ifI ccI) :
    TargetBP G xs sideSet A B t k ifI ccI := by
  cases h with
  | base _ _ htbp _ => exact htbp
  | step _ _ _ _ _ _ _ htbp _ _ _ _ => exact htbp

/-- Forward propagation along a `ReachesTarget` chain inside `octWorklist`: if some bag `H ∈ T`
matches a non-terminal node `(t < r)` of a `ReachesTarget` chain and carries the corresponding
blueprint, then `octWorklist G costExp T` is guaranteed to emit `(A, B)`. -/
private theorem octWorklist_reaches_target {G : SimpleGraph V} [DecidableRel G.Adj]
    (costExp : ℕ) {D : OctDecomposition G} {xs : List V}
    (hSsub : xs.toFinset ⊆ D.O) {sideSet oppSet A B : Finset V}
    (hUnion : sideSet ∪ oppSet = D.L ∪ D.R)
    (hOppInd : G.IsIndepSet (oppSet : Set V))
    (hBne : B.Nonempty) (hBopp : (B ∩ oppSet).Nonempty)
    (hAOsubS : A ∩ D.O ⊆ xs.toFinset) :
    ∀ (M : ℕ) (T : List (OctBag V)),
      (T.map fun b ↦ 2 ^ b.sW.length).sum ≤ M →
      ∀ {t k : ℕ} {ifI ccI : Finset V} (H : OctBag V),
        H ∈ T →
        t < (xs.filter fun u ↦ decide (u ∈ A)).length →
        H.sI = (xs.filter fun u ↦ decide (u ∈ A)).take t →
        H.sW = xs.drop (k + 1) →
        H.sP = (xs.take (k + 1)).toFinset \ H.sI.toFinset →
        H.oIF = (D.O \ xs.toFinset) ∩ indepFrom G H.sI.toFinset →
        (∀ Q ∈ H.bps,
          Q.ifO = ((D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset) \ Q.ifI ∧
          Q.ccO = commonNeigh G H.sI.toFinset \ Q.ccI ∧
          Q.nextIdx = octNextIdx G H.sW Q.ifI Q.ccI) →
        (∃ P ∈ H.bps, P.ifI = ifI ∧ P.ccI = ccI) →
        ReachesTarget G D xs sideSet A B t k ifI ccI →
        (A, B) ∈ (octWorklist G costExp T).ret.mibs := by
  intro M
  induction M with
  | zero =>
    intro T hM _ _ _ _ H hHT
    exfalso
    have hpos : 0 < (T.map fun b ↦ 2 ^ b.sW.length).sum := by
      have hmem : 2 ^ H.sW.length ∈ T.map fun b ↦ 2 ^ b.sW.length :=
        List.mem_map.mpr ⟨H, hHT, rfl⟩
      have hle := List.le_sum_of_mem hmem
      have hpow : 0 < 2 ^ H.sW.length := Nat.two_pow_pos _
      omega
    omega
  | succ M ih =>
    intro T hM t k ifI ccI H hHT htlt hHsI hHsW hHsP hHoIF hHamb hPmem hchain
    cases T with
    | nil => cases hHT
    | cons H₀ Trest =>
      rw [octWorklist_cons]
      set step := octExpandBagAux G costExp H₀.sI H₀.bps H₀.oIF H₀.sW 0 H₀.sP
      have hwt_lt : ((step.ret.1 ++ Trest).map fun b ↦ 2 ^ b.sW.length).sum ≤ M := by
        simp only [List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons] at hM
        have hlt := octExpandBagAux_weight_lt G costExp H₀.sI H₀.bps H₀.oIF H₀.sW 0 H₀.sP
        dsimp only [step]
        omega
      rcases List.mem_cons.mp hHT with rfl | hHTrest
      · -- `H` is the popped bag `H₀`; follow the `.step` edge of `hchain`.
        cases hchain with
        | base => exact absurd htlt (Nat.lt_irrefl _)
        | @step _ _ k₂ _ _ ifI₂ ccI₂ hk₁ hk₂ hlt htlt' hget₂ htake1_1 htake0_2 htbp₁ hifFilt hccFilt
            hnotPruned hnext =>
          set p : V → Bool := fun u ↦ decide (u ∈ A)
          set targetSI := xs.filter p
          set j := k₂ - (k + 1)
          have hj : j < H.sW.length := by rw [hHsW, List.length_drop]; omega
          have hwEq : H.sW[j]'hj = xs[k₂]'hk₂ := by
            rw [show H.sW[j]'hj = (xs.drop (k + 1))[j]'(by rw [List.length_drop]; omega) by
              simp [hHsW], List.getElem_drop]
            congr 1; omega
          set w := xs[k₂]'hk₂
          have hsW'_eq : H.sW.drop (j + 1) = xs.drop (k₂ + 1) := by
            rw [hHsW, List.drop_drop]; congr 1; omega
          have hsI'_eq : H.sI ++ [w] = targetSI.take (t + 1) := by
            rw [hHsI, List.take_succ_eq_append_getElem htlt', hget₂]
          have hsI'_fin : insert w H.sI.toFinset = (targetSI.take (t + 1)).toFinset := by
            rw [← hsI'_eq]; ext x; simp [or_comm]
          have hgap_nil : ((xs.drop (k + 1)).take j).filter p = [] := by
            have hsplit : xs.take k₂ = xs.take (k + 1) ++ (xs.drop (k + 1)).take j :=
              take_eq_take_append_drop_take xs (by omega)
            have hfeq : (xs.take (k + 1) ++ (xs.drop (k + 1)).take j).filter p =
                (xs.take (k + 1)).filter p := by
              rw [← hsplit, htake0_2, htake1_1]
            exact filter_eq_nil_of_filter_append_eq hfeq
          have hsP'_eq : H.sP ∪ (H.sW.take j).toFinset =
              (xs.take (k₂ + 1)).toFinset \ (targetSI.take (t + 1)).toFinset := by
            rw [hHsP, hHsW, ← hsI'_fin]
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset]
            have htake_k2 : xs.take k₂ = xs.take (k + 1) ++ (xs.drop (k + 1)).take j :=
              take_eq_take_append_drop_take xs (by omega)
            have htake_k2s : xs.take (k₂ + 1) = xs.take k₂ ++ [w] :=
              List.take_succ_eq_append_getElem hk₂
            constructor
            · rintro (⟨hx1, hxNot⟩ | hxGap)
              · have hxTake : x ∈ xs.take (k₂ + 1) := by
                  rw [htake_k2s, htake_k2]
                  exact List.mem_append_left _ (List.mem_append_left _ hx1)
                refine ⟨hxTake, ?_⟩
                rintro (rfl | hxH)
                · have hwP : p w = true := (List.mem_filter.mp (hget₂ ▸ List.getElem_mem htlt')).2
                  have hwIn : w ∈ (xs.take (k + 1)).filter p :=
                    List.mem_filter.mpr ⟨hx1, hwP⟩
                  rw [htake1_1] at hwIn
                  exact hxNot (hHsI.symm ▸ hwIn)
                · exact hxNot hxH
              · have hxTake : x ∈ xs.take (k₂ + 1) := by
                  rw [htake_k2s, htake_k2]
                  exact List.mem_append_left _ (List.mem_append_right _ hxGap)
                refine ⟨hxTake, ?_⟩
                intro hxIn
                have hxT : x ∈ targetSI := by
                  have hxIn' : x ∈ (targetSI.take (t + 1)).toFinset :=
                    hsI'_fin ▸ Finset.mem_insert.mpr (hxIn.imp id List.mem_toFinset.mpr)
                  exact List.mem_of_mem_take (List.mem_toFinset.mp hxIn')
                have hpx : p x = true := (List.mem_filter.mp hxT).2
                have hxNil : x ∈ ((xs.drop (k + 1)).take j).filter p :=
                  List.mem_filter.mpr ⟨hxGap, hpx⟩
                rw [hgap_nil] at hxNil
                cases hxNil
            · rintro ⟨hxTake, hxNot⟩
              rw [htake_k2s, htake_k2, List.mem_append, List.mem_append,
                List.mem_singleton] at hxTake
              rcases hxTake with (hx1 | hxGap) | rfl
              · exact Or.inl ⟨hx1, fun hxH ↦ hxNot (Or.inr hxH)⟩
              · exact Or.inr hxGap
              · exact absurd (Or.inl rfl) hxNot
          have hfilt_ind : ∀ S : Finset V,
              ((S ∩ indepFrom G H.sI.toFinset).filter fun u ↦ ¬ G.Adj w u) =
              S ∩ indepFrom G (targetSI.take (t + 1)).toFinset := by
            intro S; rw [← hsI'_fin]; ext u
            simp only [Finset.mem_filter, Finset.mem_inter, mem_indepFrom, Finset.mem_insert]
            constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩
              refine ⟨h1, fun a ha hadj ↦ ?_⟩
              rcases ha with rfl | haH
              · exact h3 hadj.symm
              · exact h2 a haH hadj
            · rintro ⟨h1, h2⟩
              exact ⟨⟨h1, fun a ha hadj ↦ h2 a (Or.inr ha) hadj⟩,
                fun hadj ↦ h2 w (Or.inl rfl) hadj.symm⟩
          have hoIF'_eq : (H.oIF.filter fun u ↦ ¬ G.Adj w u) =
              (D.O \ xs.toFinset) ∩ indepFrom G (targetSI.take (t + 1)).toFinset := by
            rw [hHoIF]; exact hfilt_ind _
          have hambIf_filt :
              (((D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset).filter fun u ↦ ¬ G.Adj w u) =
              (D.L ∪ D.R) ∩ indepFrom G (targetSI.take (t + 1)).toFinset := hfilt_ind _
          have hambCc_filt :
              ((commonNeigh G H.sI.toFinset).filter fun y ↦ G.Adj w y) =
              commonNeigh G (targetSI.take (t + 1)).toFinset := by
            rw [← hsI'_fin]
            ext y
            simp only [Finset.mem_filter, mem_commonNeigh, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩ a ha
              rcases ha with rfl | haH
              · exact h2.symm
              · exact h1 a haH
            · intro h1
              exact ⟨fun a ha ↦ h1 a (Or.inr ha), (h1 w (Or.inl rfl)).symm⟩
          obtain ⟨P, hP, hPif, hPcc⟩ := hPmem
          have hPamb := hHamb P hP
          have hPskip : (match P.nextIdx with | none => false | some j₀ => decide (j₀ < j)) =
              false := by
            rw [hPamb.2.2, hHsW, hPif, hPcc]; exact hnotPruned
          have hPif' : (P.ifI.filter fun u ↦ ¬ G.Adj w u) = ifI₂ := by rw [hPif]; exact hifFilt
          have hPcc' : (P.ccI.filter fun y ↦ G.Adj w y) = ccI₂ := by rw [hPcc]; exact hccFilt
          have htbp₂ := reachesTarget_targetBP hnext
          have hcc₂Ne : ccI₂.Nonempty := hBne.mono htbp₂.b_subset
          have hfm₂ := targetBP_futureMax hUnion hOppInd hBopp htbp₂
          dsimp only at hfm₂
          have hPifO' : (P.ifO.filter fun u ↦ ¬ G.Adj w u) =
              ((D.L ∪ D.R) ∩ indepFrom G (targetSI.take (t + 1)).toFinset) \ ifI₂ := by
            rw [hPamb.1, filter_sdiff_eq_sdiff_filter, hambIf_filt, hPif']
          have hPccO' : (P.ccO.filter fun y ↦ G.Adj w y) =
              commonNeigh G (targetSI.take (t + 1)).toFinset \ ccI₂ := by
            rw [hPamb.2.1, filter_sdiff_eq_sdiff_filter, hambCc_filt, hPcc']
          have hbpsComp := octExpandBps_complete_mem costExp H.sI w (H.sW.drop (j + 1))
            (H.sP ∪ (H.sW.take j).toFinset) (H.oIF.filter fun u ↦ ¬ G.Adj w u)
            ((D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset) (commonNeigh G H.sI.toFinset) j
            H.bps ∅ P (fun Q hQ ↦ ⟨(hHamb Q hQ).1, (hHamb Q hQ).2.1⟩) hP hPskip
            (by rw [hPcc']; exact hcc₂Ne)
            (by rw [hsP'_eq, hPif', hPcc', hPifO', hPccO']; exact hfm₂)
            (Finset.notMem_empty _)
          have hbagComp :=
            octExpandBagAux_complete_mem (G := G) costExp H.sI H.bps H.oIF H.sW 0 H.sP j hj
          dsimp only at hbagComp
          simp only [Nat.zero_add, hwEq] at hbagComp
          -- Inspect `hnext`: either we reached `base` (`t + 1 = r`) and emitted `(A, B)` right now,
          -- or `t + 1 < r` and the child bag enters the worklist!
          have hnextWrap : ∃ t₁ if₁ cc₁, t₁ = t + 1 ∧ if₁ = ifI₂ ∧ cc₁ = ccI₂ ∧
              ReachesTarget G D xs sideSet A B t₁ k₂ if₁ cc₁ :=
            ⟨t + 1, ifI₂, ccI₂, rfl, rfl, rfl, hnext⟩
          obtain ⟨t₁, if₁, cc₁, ht1_eq, hif1_eq, hcc1_eq, hnext'⟩ := hnextWrap
          cases hnext' with
          | base hk₂' htake1' htbp₂' hmx' =>
            have htarget_fin : targetSI.toFinset = A ∩ D.O := by
              ext u
              simp only [targetSI, p, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
                Finset.mem_inter]
              exact ⟨fun ⟨huS, huA⟩ ↦ ⟨huA, hSsub (List.mem_toFinset.mpr huS)⟩,
                fun ⟨huA, huO⟩ ↦
                  ⟨List.mem_toFinset.mp (hAOsubS (Finset.mem_inter.mpr ⟨huA, huO⟩)), huA⟩⟩
            have htake_all : targetSI.take (t + 1) = targetSI := by
              rw [← ht1_eq]; exact List.take_length
            have hif2_eq : ifI₂ = A \ D.O := hif1_eq.symm
            have hcc2_eq : ccI₂ = B := hcc1_eq.symm
            have hmx_step : octIsMaximal G (H.sW.drop (j + 1))
                (H.oIF.filter fun u ↦ ¬ G.Adj w u)
                (P.ifI.filter fun u ↦ ¬ G.Adj w u)
                (P.ccI.filter fun y ↦ G.Adj w y) = true := by
              rw [hsW'_eq, hoIF'_eq, htake_all, hPif', hPcc', hif2_eq, hcc2_eq]
              exact hmx'
            have hout1 := hbpsComp.2 hmx_step
            have hpair_eq : (insert w H.sI.toFinset ∪ (P.ifI.filter fun u ↦ ¬ G.Adj w u),
                P.ccI.filter fun y ↦ G.Adj w y) = (A, B) := by
              rw [hsI'_fin, htake_all, htarget_fin, hPif', hPcc', hif2_eq, hcc2_eq]
              congr 1; ext x; simp
            rw [hpair_eq] at hout1
            exact List.mem_append_left _ (hbagComp.2 (A, B) hout1)
          | @step _ _ k₃ _ _ ifI₃ ccI₃ hk₂' hk₃ hlt₂ htlt₂ hget₃ htake1_2 htake0_3 htbp₂'
              hifF₂ hccF₂ hnp₂ hnext₂ =>
            obtain ⟨P', hP'mem, hP'if, hP'cc, _, _, _⟩ := hbpsComp.1
            have hcbpsNe : (octExpandBps G costExp H.sI w (H.sW.drop (j + 1))
                (H.sP ∪ (H.sW.take j).toFinset) (H.oIF.filter fun u ↦ ¬ G.Adj w u)
                j H.bps ∅).ret.1 ≠ [] := List.ne_nil_of_mem hP'mem
            set C : OctBag V :=
              ⟨H.sI ++ [w], H.sW.drop (j + 1), H.sP ∪ (H.sW.take j).toFinset,
                H.oIF.filter fun u ↦ ¬ G.Adj w u,
                (octExpandBps G costExp H.sI w (H.sW.drop (j + 1))
                  (H.sP ∪ (H.sW.take j).toFinset) (H.oIF.filter fun u ↦ ¬ G.Adj w u)
                  j H.bps ∅).ret.1⟩
            have hCin : C ∈ step.ret.1 ++ Trest := List.mem_append_left _ (hbagComp.1 hcbpsNe)
            have hCamb : ∀ Q ∈ C.bps,
                Q.ifO = ((D.L ∪ D.R) ∩ indepFrom G C.sI.toFinset) \ Q.ifI ∧
                Q.ccO = commonNeigh G C.sI.toFinset \ Q.ccI ∧
                Q.nextIdx = octNextIdx G C.sW Q.ifI Q.ccI := by
              intro Q hQ
              have h0 := octExpandBps_amb costExp H.sI w (H.sW.drop (j + 1))
                (H.sP ∪ (H.sW.take j).toFinset) (H.oIF.filter fun u ↦ ¬ G.Adj w u)
                ((D.L ∪ D.R) ∩ indepFrom G H.sI.toFinset) (commonNeigh G H.sI.toFinset) j
                H.bps ∅ (fun R hR ↦ ⟨(hHamb R hR).1, (hHamb R hR).2.1⟩) Q hQ
              have hCsI_eq : C.sI = targetSI.take (t + 1) := hsI'_eq
              rw [hCsI_eq, ← hambIf_filt, ← hambCc_filt]
              exact h0
            have hchain₂ : ReachesTarget G D xs sideSet A B (t + 1) k₂ ifI₂ ccI₂ := by
              rw [← ht1_eq, ← hif1_eq, ← hcc1_eq]
              exact ReachesTarget.step hk₂' hk₃ hlt₂ htlt₂ hget₃ htake1_2 htake0_3 htbp₂'
                hifF₂ hccF₂ hnp₂ hnext₂
            exact List.mem_append_right _
              (ih (step.ret.1 ++ Trest) hwt_lt C hCin (ht1_eq ▸ htlt₂) hsI'_eq hsW'_eq
                (by dsimp only [C]; rw [hsI'_eq]; exact hsP'_eq)
                (by dsimp only [C]; rw [hsI'_eq]; exact hoIF'_eq)
                hCamb ⟨P', hP'mem, by rw [hP'if, hPif'], by rw [hP'cc, hPcc']⟩ hchain₂)
      · -- `H` lies in `Trest`; it persists untouched in `step.ret.1 ++ Trest`.
        exact List.mem_append_right _
          (ih (step.ret.1 ++ Trest) hwt_lt H (List.mem_append_right _ hHTrest) htlt
            hHsI hHsW hHsP hHoIF hHamb hPmem hchain)

/-- Builds a full `ReachesTarget` chain from `t = 1` up to `r = |targetSI|` by downward induction
from `targetBP_top` via `targetBP_lift`. -/
private lemma exists_reachesTarget_chain {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSsub : xs.toFinset ⊆ D.O) (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {sideSet oppSet A B : Finset V}
    (hUnion : sideSet ∪ oppSet = D.L ∪ D.R)
    (hSideInd : G.IsIndepSet (sideSet : Set V))
    (hOppInd : G.IsIndepSet (oppSet : Set V))
    (hSideDisj : Disjoint sideSet D.O)
    (hM : IsMaximalInducedBiclique G A B)
    (hAOsubS : A ∩ D.O ⊆ xs.toFinset)
    (hBopp : (B ∩ oppSet).Nonempty) :
    ∀ d t, (xs.filter fun u ↦ decide (u ∈ A)).length - t = d →
      (ht1 : 1 ≤ t) → (htle : t ≤ (xs.filter fun u ↦ decide (u ∈ A)).length) →
      ∃ (k : ℕ) (hk : k < xs.length) (ifI ccI : Finset V),
        xs[k]'hk = (xs.filter fun u ↦ decide (u ∈ A))[t - 1]'(by omega) ∧
        (xs.take (k + 1)).filter (fun u ↦ decide (u ∈ A)) =
          (xs.filter fun u ↦ decide (u ∈ A)).take t ∧
        (xs.take k).filter (fun u ↦ decide (u ∈ A)) =
          (xs.filter fun u ↦ decide (u ∈ A)).take (t - 1) ∧
        ReachesTarget G D xs sideSet A B t k ifI ccI := by
  set p : V → Bool := fun u ↦ decide (u ∈ A)
  set targetSI := xs.filter p
  intro d
  induction d with
  | zero =>
    intro t hd ht1 htle
    have htEq : t = targetSI.length := by dsimp only [targetSI, p]; omega
    subst htEq
    obtain ⟨k, hk, hget, htake1, htake0⟩ := exists_idx_filter_take p xs targetSI.length ht1 le_rfl
    have htake1' : (xs.take (k + 1)).filter p = targetSI := by
      rw [htake1, List.take_length]
    obtain ⟨htbp, hmx⟩ := targetBP_top hSsub hSind hUnion hSideInd hOppInd hSideDisj
      hM hAOsubS hBopp htake1'
    exact ⟨k, hk, A \ D.O, B, hget, htake1, htake0, ReachesTarget.base hk htake1' htbp hmx⟩
  | succ d' ih =>
    intro t hd ht1 htle
    have htlt : t < targetSI.length := by dsimp only [targetSI, p]; omega
    obtain ⟨k₂, hk₂, ifI₂, ccI₂, hget₂, htake1_2, htake0_2, hchain₂⟩ :=
      ih (t + 1) (by omega) (by omega) (by omega)
    obtain ⟨k₁, hk₁, hget₁, htake1_1, htake0_1⟩ :=
      exists_idx_filter_take p xs t ht1 (by omega)
    have hlt : k₁ < k₂ := by
      by_contra hge; push Not at hge
      have hsub : List.Sublist (xs.take (k₂ + 1)) (xs.take (k₁ + 1)) := by
        have h1 := take_eq_take_append_drop_take xs (show k₂ + 1 ≤ k₁ + 1 by omega)
        rw [h1]; exact List.sublist_append_left _ _
      have hlen := List.Sublist.length_le (hsub.filter p)
      rw [htake1_1, htake1_2, List.length_take, List.length_take] at hlen
      omega
    have hget₂' : xs[k₂]'hk₂ = targetSI[t]'htlt := by simpa using hget₂
    have htake0_2' : (xs.take k₂).filter p = targetSI.take t := by simpa using htake0_2
    obtain ⟨ifI₁, ccI₁, htbp₁, hifF, hccF, hnp⟩ :=
      targetBP_lift hxs hk₂ hlt htlt hget₂' htake1_1 htake0_2' (reachesTarget_targetBP hchain₂)
    exact ⟨k₁, hk₁, ifI₁, ccI₁, hget₁, htake1_1, htake0_1,
      ReachesTarget.step hk₁ hk₂ hlt htlt hget₂' htake1_1 htake0_2' htbp₁ hifF hccF hnp hchain₂⟩

/-- Single-MIS completeness when `A ∩ D.O ≠ ∅` and `B` intersects `D.R` or `D.L`. -/
private theorem octRunForMIS_complete_of_side {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp : ℕ)
    {ls rs os xs : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup) (hxs : xs.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (hSsub : xs.toFinset ⊆ D.O) (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {sideSet oppSet A B : Finset V}
    (hside : (sideSet = D.L ∧ oppSet = D.R) ∨ (sideSet = D.R ∧ oppSet = D.L))
    (hM : IsMaximalInducedBiclique G A B)
    (hAOsubS : A ∩ D.O ⊆ xs.toFinset)
    (hAOne : (A ∩ D.O).Nonempty)
    (hBopp : (B ∩ oppSet).Nonempty) :
    (A, B) ∈ (octRunForMIS G D costStep costExp ls rs os xs).ret.mibs := by
  have hUnion : sideSet ∪ oppSet = D.L ∪ D.R := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Finset.union_comm D.R D.L]
  have hSideInd : G.IsIndepSet (sideSet : Set V) := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact D.indep_L; exact D.indep_R]
  have hOppInd : G.IsIndepSet (oppSet : Set V) := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact D.indep_R; exact D.indep_L]
  have hSideDisj : Disjoint sideSet D.O := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact D.disjoint_LO; exact D.disjoint_RO]
  set p : V → Bool := fun u ↦ decide (u ∈ A)
  set targetSI := xs.filter p
  have htarget_fin : targetSI.toFinset = A ∩ D.O := by
    ext u
    simp only [targetSI, p, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
    exact ⟨fun ⟨huS, huA⟩ ↦ ⟨huA, hSsub (List.mem_toFinset.mpr huS)⟩,
      fun ⟨huA, huO⟩ ↦ ⟨List.mem_toFinset.mp (hAOsubS (Finset.mem_inter.mpr ⟨huA, huO⟩)), huA⟩⟩
  have hpos : 1 ≤ targetSI.length := by
    obtain ⟨v, hv⟩ := hAOne
    have hvMem : v ∈ targetSI := List.mem_toFinset.mp (htarget_fin.symm ▸ hv)
    exact List.length_pos_of_mem hvMem
  by_cases hr1 : targetSI.length = 1
  · -- Singleton case `|A ∩ D.O| = 1`: handled directly by `octRunForMIS_spec`.
    have hA_sdiff_sub : A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R := by
      have hsub : A \ D.O ⊆ sideSet := by
        intro a ha
        obtain ⟨haA, haNotO⟩ := Finset.mem_sdiff.mp ha
        have haU : a ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ a
        have haLR : a ∈ D.L ∪ D.R := (Finset.mem_union.mp haU).resolve_right haNotO
        rw [← hUnion] at haLR
        refine (Finset.mem_union.mp haLR).resolve_right fun haOpp ↦ ?_
        obtain ⟨b, hb⟩ := hBopp
        obtain ⟨hbB, hbOpp⟩ := Finset.mem_inter.mp hb
        have hadj := hM.biclique.complete a haA b hbB
        exact hOppInd haOpp hbOpp (G.ne_of_adj hadj) hadj
      rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hsub
      · exact Or.inr hsub
    have hsing : ∃ v ∈ xs.toFinset, A ∩ D.O = {v} := by
      cases hts : targetSI with
      | nil => rw [hts] at hr1; simp at hr1
      | cons v vs =>
        have hvs : vs = [] := by
          rw [hts] at hr1
          simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hr1
          exact hr1
        subst hvs
        have hvS : v ∈ xs.toFinset :=
          List.mem_toFinset.mpr (List.mem_of_mem_filter (hts ▸ List.mem_cons_self))
        refine ⟨v, hvS, ?_⟩
        rw [← htarget_fin, hts]; simp
    exact (octRunForMIS_spec D costStep costExp hls hrs hos hxs hlsEq hrsEq hosEq hSsub hSind
      ).2.2.2.2 A B hM hsing hA_sdiff_sub
  · -- Multi-vertex case `|A ∩ D.O| ≥ 2`: backward-lifted chain enters `octWorklist` at `t = 1`.
    have hgt1 : 1 < targetSI.length := by omega
    obtain ⟨k₁, hk₁, ifI₁, ccI₁, hget₁, _, _, hchain₁⟩ :=
      exists_reachesTarget_chain hxs hSsub hSind hUnion hSideInd hOppInd hSideDisj hM
        hAOsubS hBopp (targetSI.length - 1) 1 rfl le_rfl hpos
    have hget₁' : xs[k₁]'hk₁ = targetSI[0]'(by omega) := by simpa using hget₁
    have hpos0 : 0 < (xs.filter fun u ↦ decide (u ∈ A)).length :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
    obtain ⟨H, hHinit, hHsI, hHsW, hHsP, hHoIF, hHamb, hPmem⟩ :=
      targetBP_init_bag D costStep costExp hls hrs hos hxs hlsEq hrsEq hosEq hSsub hside
        hM.biclique.right_nonempty hBopp hk₁ hpos0 hget₁' (reachesTarget_targetBP hchain₁)
    have htake1_eq : targetSI.take 1 = [xs[k₁]'hk₁] := by
      rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append, hget₁']
    have hHsI' : H.sI = targetSI.take 1 := by rw [hHsI, htake1_eq]
    have hHsI_fin : H.sI.toFinset = {xs[k₁]'hk₁} := by rw [hHsI]; simp
    have hwork := octWorklist_reaches_target costExp hSsub hUnion hOppInd
      hM.biclique.right_nonempty hBopp hAOsubS _ _ le_rfl H hHinit hgt1 hHsI' hHsW
      (by rw [hHsI_fin]; exact hHsP) (by rw [hHsI_fin]; exact hHoIF)
      (by rw [hHsI_fin]; exact hHamb) hPmem hchain₁
    rw [octRunForMIS_ret]
    exact List.mem_append_right _ hwork

private theorem octRunAllMIS_mem_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp : ℕ) (ls rs os : List V)
    (ordS : Finset V → List V) :
    ∀ (misList : List (Finset V)) (S : Finset V),
      S ∈ misList →
      ∀ p ∈ (octRunForMIS G D costStep costExp ls rs os (ordS S)).ret.mibs,
        p ∈ (octRunAllMIS G D costStep costExp ls rs os ordS misList).ret.mibs
  | [], _, hS, _, _ => by cases hS
  | S' :: Ss, S, hS, p, hp => by
    rw [octRunAllMIS_cons_ret]
    rcases List.mem_cons.mp hS with rfl | hSr
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _
        (octRunAllMIS_mem_of_mem D costStep costExp ls rs os ordS Ss S hSr p hp)

/-- Exact completeness boundary of literal `OCT-MIB`: for every graph `G`, every odd cycle
transversal decomposition `D`, every valid ordering `ordS`, and every maximal induced biclique
`(A, B)` of `G` that does **not** satisfy `A ⊆ D.O ∧ B ⊆ D.O`, literal `octmib` enumerates
`s(A, B)`. -/
theorem octmib_complete_of_not_both_subset_oct {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S)
    {A B : Finset V} (hM : IsMaximalInducedBiclique G A B)
    (hnotBothO : ¬ (A ⊆ D.O ∧ B ⊆ D.O)) :
    ∃ p ∈ (octmib G D costStep costExp costCheck ls rs os ordS).ret.mibs,
      s(p.1, p.2) = s(A, B) := by
  by_cases hbip : A ⊆ D.L ∪ D.R ∧ B ⊆ D.L ∪ D.R
  · exact octmib_complete_bipartite D costStep costExp costCheck hls hrs hlsEq hrsEq ordS hM
      hbip.1 hbip.2
  · -- Helper for the oriented case `A' ∩ D.O ≠ ∅` and `B' ∩ (D.L ∪ D.R) ≠ ∅`.
    have horient : ∀ {A' B' : Finset V}, IsMaximalInducedBiclique G A' B' →
        (A' ∩ D.O).Nonempty → (B' ∩ (D.L ∪ D.R)).Nonempty →
        (A', B') ∈ (octmib G D costStep costExp costCheck ls rs os ordS).ret.mibs := by
      intro A' B' hM' hA'O hB'LR
      have hAOind : G.IsIndepSet ((A' ∩ D.O : Finset V) : Set V) :=
        hM'.biclique.left_indep.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
      obtain ⟨S, hAOsubS, hSmis⟩ :=
        exists_isMaximalIndepIn_superset G Finset.inter_subset_right hAOind
      have hSmem : S ∈ (tsukiyamaMIS G costStep os).ret :=
        (tsukiyamaMIS_mem_iff G costStep hos S).mpr (hosEq ▸ hSmis)
      obtain ⟨hSnd, hSfin⟩ := hord S hSmis
      have hSsub : (ordS S).toFinset ⊆ D.O := by rw [hSfin]; exact hSmis.subset
      have hSind : G.IsIndepSet ((ordS S).toFinset : Set V) := by rw [hSfin]; exact hSmis.isIndep
      have hAOsubS' : A' ∩ D.O ⊆ (ordS S).toFinset := by rw [hSfin]; exact hAOsubS
      obtain ⟨b, hb⟩ := hB'LR
      obtain ⟨hbB', hbLR⟩ := Finset.mem_inter.mp hb
      have hmemRun : (A', B') ∈ (octRunForMIS G D costStep costExp ls rs os (ordS S)).ret.mibs := by
        rcases Finset.mem_union.mp hbLR with hbL | hbR
        · exact octRunForMIS_complete_of_side D costStep costExp hls hrs hos hSnd
            hlsEq hrsEq hosEq hSsub hSind (Or.inr ⟨rfl, rfl⟩) hM' hAOsubS' hA'O
            ⟨b, Finset.mem_inter.mpr ⟨hbB', hbL⟩⟩
        · exact octRunForMIS_complete_of_side D costStep costExp hls hrs hos hSnd
            hlsEq hrsEq hosEq hSsub hSind (Or.inl ⟨rfl, rfl⟩) hM' hAOsubS' hA'O
            ⟨b, Finset.mem_inter.mpr ⟨hbB', hbR⟩⟩
      rw [octmib_ret]
      exact List.mem_append_right _
        (octRunAllMIS_mem_of_mem D costStep costExp ls rs os ordS _ S hSmem _ hmemRun)
    -- Every vertex lies in `(D.L ∪ D.R) ∪ D.O`, so `¬ (X ⊆ D.O)` yields `X ∩ (D.L ∪ D.R) ≠ ∅`,
    -- and `¬ (X ⊆ D.L ∪ D.R)` yields `X ∩ D.O ≠ ∅`.
    have hnotSubO : ∀ X : Finset V, ¬ X ⊆ D.O → (X ∩ (D.L ∪ D.R)).Nonempty := by
      intro X hnot
      rw [Finset.not_subset] at hnot
      obtain ⟨x, hxX, hxNotO⟩ := hnot
      have hxU : x ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ x
      exact ⟨x, Finset.mem_inter.mpr ⟨hxX, (Finset.mem_union.mp hxU).resolve_right hxNotO⟩⟩
    have hnotSubLR : ∀ X : Finset V, ¬ X ⊆ D.L ∪ D.R → (X ∩ D.O).Nonempty := by
      intro X hnot
      rw [Finset.not_subset] at hnot
      obtain ⟨x, hxX, hxNotLR⟩ := hnot
      have hxU : x ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ x
      exact ⟨x, Finset.mem_inter.mpr ⟨hxX, (Finset.mem_union.mp hxU).resolve_left hxNotLR⟩⟩
    by_cases hAO : (A ∩ D.O).Nonempty
    · by_cases hBLR : (B ∩ (D.L ∪ D.R)).Nonempty
      · exact ⟨(A, B), horient hM hAO hBLR, rfl⟩
      · have hBsubO : B ⊆ D.O := by
          by_contra hnot; exact hBLR (hnotSubO B hnot)
        have hBO : (B ∩ D.O).Nonempty := by
          obtain ⟨b, hb⟩ := hM.biclique.right_nonempty
          exact ⟨b, Finset.mem_inter.mpr ⟨hb, hBsubO hb⟩⟩
        have hALR : (A ∩ (D.L ∪ D.R)).Nonempty :=
          hnotSubO A (fun hAsubO ↦ hnotBothO ⟨hAsubO, hBsubO⟩)
        exact ⟨(B, A), horient hM.symm hBO hALR, Sym2.eq_swap⟩
    · have hAsubLR : A ⊆ D.L ∪ D.R := by
        by_contra hnot; exact hAO (hnotSubLR A hnot)
      have hALR : (A ∩ (D.L ∪ D.R)).Nonempty := by
        obtain ⟨a, ha⟩ := hM.biclique.left_nonempty
        exact ⟨a, Finset.mem_inter.mpr ⟨ha, hAsubLR ha⟩⟩
      have hBO : (B ∩ D.O).Nonempty :=
        hnotSubLR B (fun hBsubLR ↦ hbip ⟨hAsubLR, hBsubLR⟩)
      exact ⟨(B, A), horient hM.symm hBO hALR, Sym2.eq_swap⟩

end BackwardLiftingAndComplete

end Papers.arxiv_1810_11421
