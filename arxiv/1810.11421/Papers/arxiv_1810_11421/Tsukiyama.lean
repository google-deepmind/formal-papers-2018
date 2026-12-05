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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1810_11421.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tsukiyama Maximal Independent Set Enumeration

This module formalizes the backtracking algorithm of Tsukiyama, Ide, Ariyoshi, and Shirakawa
(1977) for enumerating all maximal independent sets (MISs) of an induced subgraph `G[U]`,
instrumented with `Cslib.Algorithms.Lean.TimeM` for operation-count analysis. It serves as the
fully verified, zero-oracle MIS subroutine used in `MCB` (Appendix C, `main.tex:985`) and
`OCT-MIB` (Appendix B, `main.tex:886, 952–954`).

When the vertex ordering `vs` places an independent subset `R'` before at most `n_O` remaining
vertices `O'` (as in Rounds 2 and 3 of `OCT-MIB`, where `Y ⊆ R ∪ O` or `Y ⊆ L ∪ O`), the
independent prefix produces zero branching and costs `O(1)` per vertex, yielding an exact
`O(|Y| + |MIS(G[Y])| · n_O · m)` running-time bound without external assumptions.

## Main definitions

- `Papers.arxiv_1810_11421.greedyExtend`: canonical greedy extension of an independent set
  along a vertex list.
- `Papers.arxiv_1810_11421.tsukiyamaMIS`: `TimeM`-instrumented Tsukiyama MIS enumeration.

## Main results

- `Papers.arxiv_1810_11421.tsukiyamaMIS_mem_iff`: soundness and completeness (`I` is output iff
  `I` is a maximal independent set of `G[vs.toFinset]`).
- `Papers.arxiv_1810_11421.tsukiyamaMIS_nodup` and
  `Papers.arxiv_1810_11421.tsukiyamaMIS_length`: each MIS is output exactly once.
- `Papers.arxiv_1810_11421.tsukiyamaMIS_time_le`: general `O(|MIS| · |U| · costStep)` bound.
- `Papers.arxiv_1810_11421.tsukiyamaMIS_time_le_indepPrefix`: independent-prefix bound
  `p + (|U| - p) · (costStep + 1) · |MIS|`, giving `O(|U| + |MIS| · n_O · m)` on `R' ∪ O'`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section GreedyExtend

variable {V : Type*} [DecidableEq V]

/-- Greedily extend an independent set `S` along a vertex list `ws`, inserting each `w ∈ ws` that
is non-adjacent to every vertex currently in `S`. -/
def greedyExtend (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Finset V → Finset V
  | [], S => S
  | w :: ws, S =>
    let S' := if ∀ u ∈ S, ¬ G.Adj w u then insert w S else S
    greedyExtend G ws S'

/-- `S` is always a subset of `greedyExtend G ws S`. -/
theorem subset_greedyExtend (G : SimpleGraph V) [DecidableRel G.Adj]
    (ws : List V) (S : Finset V) : S ⊆ greedyExtend G ws S := by
  induction ws generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons w ws ih =>
    dsimp [greedyExtend]
    split_ifs
    · exact (Finset.subset_insert w S).trans (ih _)
    · exact ih S

/-- If `S ⊆ U` and every vertex of `ws` belongs to `U`, then `greedyExtend G ws S ⊆ U`. -/
theorem greedyExtend_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {ws : List V} {S U : Finset V} (hSU : S ⊆ U) (hws : ∀ w ∈ ws, w ∈ U) :
    greedyExtend G ws S ⊆ U := by
  induction ws generalizing S with
  | nil => exact hSU
  | cons w ws ih =>
    dsimp [greedyExtend]
    split_ifs
    · exact ih (Finset.insert_subset_iff.mpr ⟨hws w (List.mem_cons_self), hSU⟩)
        (fun x hx ↦ hws x (List.mem_cons_of_mem w hx))
    · exact ih hSU (fun x hx ↦ hws x (List.mem_cons_of_mem w hx))

/-- `greedyExtend` preserves independence. -/
theorem greedyExtend_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (ws : List V) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.IsIndepSet ((greedyExtend G ws S : Finset V) : Set V) := by
  induction ws generalizing S with
  | nil => exact hS
  | cons w ws ih =>
    dsimp [greedyExtend]
    split_ifs with hno
    · refine ih ?_
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact hno y hy hadj
      · exact hno x hx hadj.symm
      · exact hS hx hy hxy hadj
    · exact ih hS

/-- Every vertex in `ws` not inserted into `greedyExtend G ws S` has a neighbor in
`greedyExtend G ws S`. -/
theorem greedyExtend_dominates (G : SimpleGraph V) [DecidableRel G.Adj]
    (ws : List V) (S : Finset V) :
    ∀ w ∈ ws, w ∉ greedyExtend G ws S → ∃ u ∈ greedyExtend G ws S, G.Adj w u := by
  induction ws generalizing S with
  | nil => intro w hw; exact absurd hw List.not_mem_nil
  | cons x ws ih =>
    intro w hw hnot
    dsimp [greedyExtend] at hnot ⊢
    rcases List.mem_cons.mp hw with rfl | hws
    · split_ifs at hnot ⊢ with hno
      · exfalso
        exact hnot (subset_greedyExtend G ws (insert w S) (Finset.mem_insert_self w S))
      · push Not at hno
        obtain ⟨u, huS, hadj⟩ := hno
        exact ⟨u, subset_greedyExtend G ws S huS, hadj⟩
    · split_ifs at hnot ⊢ with hno
      · exact ih (insert x S) w hws hnot
      · exact ih S w hws hnot

/-- `greedyExtend G ws S` is a maximal independent set of `G[ws.toFinset]` whenever
`S ⊆ ws.toFinset` is independent. -/
theorem greedyExtend_isMaximalIndepIn (G : SimpleGraph V) [DecidableRel G.Adj]
    {ws : List V} {S : Finset V} (hSsub : S ⊆ ws.toFinset) (hSind : G.IsIndepSet (S : Set V)) :
    IsMaximalIndepIn G ws.toFinset (greedyExtend G ws S) :=
  ⟨greedyExtend_subset G hSsub (fun _ hw ↦ List.mem_toFinset.mpr hw),
   greedyExtend_isIndepSet G ws hSind,
   fun w hw hnot ↦ greedyExtend_dominates G ws S w (List.mem_toFinset.mp hw) hnot⟩

/-- `greedyExtend` fixes any maximal independent set of `G[ws.toFinset]`. -/
theorem greedyExtend_eq_self (G : SimpleGraph V) [DecidableRel G.Adj]
    {ws : List V} {I : Finset V} (hI : IsMaximalIndepIn G ws.toFinset I) :
    greedyExtend G ws I = I := by
  have hmax := isMaximalIndepIn_iff.mp hI
  exact hmax.2.2 (greedyExtend G ws I)
    (greedyExtend_subset G hI.subset (fun w hw ↦ List.mem_toFinset.mpr hw))
    (greedyExtend_isIndepSet G ws hI.isIndep)
    (subset_greedyExtend G ws I)

/-- Any vertex `w` inserted by `greedyExtend G ws S` that is outside `S` must be non-adjacent to
all of `S`. -/
private theorem greedyExtend_mem_indep_base (G : SimpleGraph V) [DecidableRel G.Adj]
    (ws : List V) (S : Finset V) {w : V} (hw : w ∈ greedyExtend G ws S) (hwS : w ∉ S) :
    ∀ u ∈ S, ¬ G.Adj w u := by
  induction ws generalizing S with
  | nil => exact absurd hw hwS
  | cons x ws ih =>
    dsimp [greedyExtend] at hw
    split_ifs at hw with hno
    · by_cases hwx : w = x
      · subst hwx; exact hno
      · intro u huS
        exact ih (insert x S) hw (by simp [hwx, hwS]) u (Finset.mem_insert_of_mem huS)
    · exact ih S hw hwS

/-- Key parent-child identity for Tsukiyama's algorithm: if `J` is an MIS of
`G[insert v ws.toFinset]` with `v ∈ J` and `v ∉ ws.toFinset`, then the canonical parent
`P = greedyExtend G ws (J.erase v)` satisfies `P.filter (¬ G.Adj v ·) = J.erase v`. -/
theorem greedyExtend_filter_nonadj_eq_erase (G : SimpleGraph V) [DecidableRel G.Adj]
    {ws : List V} {v : V} {J : Finset V} (hvnot : v ∉ ws.toFinset)
    (hJ : IsMaximalIndepIn G (insert v ws.toFinset) J) (hvJ : v ∈ J) :
    (greedyExtend G ws (J.erase v)).filter (fun u ↦ ¬ G.Adj v u) = J.erase v := by
  apply Finset.Subset.antisymm
  · intro w hw
    obtain ⟨hwP, hwnadj⟩ := Finset.mem_filter.mp hw
    by_contra hwEr
    have hPsub : greedyExtend G ws (J.erase v) ⊆ ws.toFinset := by
      refine greedyExtend_subset G ?_ (fun x hx ↦ List.mem_toFinset.mpr hx)
      intro x hx
      obtain ⟨hne, hxJ⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (hJ.subset hxJ)).resolve_left hne
    have hwU : w ∈ ws.toFinset := hPsub hwP
    have hne : w ≠ v := fun h ↦ hvnot (h ▸ hwU)
    have hwJ : w ∉ J := fun h ↦ hwEr (Finset.mem_erase.mpr ⟨hne, h⟩)
    obtain ⟨u, huJ, hadj⟩ := hJ.exists_adj w (Finset.mem_insert_of_mem hwU) hwJ
    have huv : u ≠ v := fun h ↦ hwnadj (h ▸ hadj.symm)
    exact greedyExtend_mem_indep_base G ws (J.erase v) hwP hwEr u
      (Finset.mem_erase.mpr ⟨huv, huJ⟩) hadj
  · intro u hu
    refine Finset.mem_filter.mpr ⟨subset_greedyExtend G ws (J.erase v) hu, ?_⟩
    obtain ⟨hne, huJ⟩ := Finset.mem_erase.mp hu
    exact hJ.isIndep hvJ huJ (Ne.symm hne)

end GreedyExtend

section TsukiyamaAlg

variable {V : Type*} [DecidableEq V]

/-- Recursive core of Tsukiyama's MIS enumeration starting from prefix index `k` and an MIS `I`
of `G[(vs.take k).toFinset]`. Each step charges `1` if `vs[k]` has no earlier neighbors in
`vs.take k` (automatic inside an independent prefix) and `costStep` otherwise. -/
def tsukiyamaRec (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ) (vs : List V)
    (k : ℕ) (I : Finset V) : TimeM ℕ (List (Finset V)) :=
  if hk : k < vs.length then
    let v := vs[k]
    let pref := (vs.take k).toFinset
    let pref' := insert v pref
    if ∀ u ∈ I, ¬ G.Adj v u then
      let stepCost := if ∀ u ∈ pref, ¬ G.Adj v u then 1 else costStep
      do
        TimeM.tick stepCost
        tsukiyamaRec G costStep vs (k + 1) (insert v I)
    else
      let Ikept := I.filter fun u ↦ ¬ G.Adj v u
      let J := insert v Ikept
      let canSwap := decide (IsMaximalIndepIn G pref' J) &&
        decide (I = greedyExtend G (vs.take k) Ikept)
      do
        TimeM.tick costStep
        let r1 ← tsukiyamaRec G costStep vs (k + 1) I
        if canSwap then
          let r2 ← tsukiyamaRec G costStep vs (k + 1) J
          pure (r1 ++ r2)
        else
          pure r1
  else
    pure [I]
termination_by vs.length - k

/-- Tsukiyama's algorithm enumerating all maximal independent sets of `G[vs.toFinset]`. -/
def tsukiyamaMIS (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ) (vs : List V) :
    TimeM ℕ (List (Finset V)) :=
  tsukiyamaRec G costStep vs 0 ∅

private lemma toFinset_take_succ {vs : List V} {k : ℕ} (hk : k < vs.length) :
    (vs.take (k + 1)).toFinset = insert vs[k] (vs.take k).toFinset := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_insert, List.take_add_one,
    List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append, List.mem_singleton]
  tauto

private lemma getElem_not_mem_take_of_nodup {vs : List V} (hnd : vs.Nodup) {k : ℕ}
    (hk : k < vs.length) : vs[k] ∉ (vs.take k).toFinset := by
  intro hmem
  rw [List.mem_toFinset] at hmem
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  have hjlt : j < k := by rw [List.length_take] at hj; omega
  have hget : vs[j] = vs[k] := by
    simpa [List.getElem_take] using heq
  have hjeq : j = k := (List.Nodup.getElem_inj_iff hnd).mp hget
  omega

/-- Structural helper for `tsukiyamaAncestor` recursing on remaining depth `d = vs.length - k`. -/
private def tsukiyamaAncestorAux (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (M : Finset V) : ℕ → ℕ → Finset V
  | 0, _ => M
  | d + 1, k =>
    if hk : k < vs.length then
      let J := tsukiyamaAncestorAux G vs M d (k + 1)
      if vs[k] ∈ J then
        greedyExtend G (vs.take k) (J.erase vs[k])
      else
        J
    else
      M

/-- Canonical ancestor of an MIS `M` of `G[vs.toFinset]` at depth `k` in the Tsukiyama tree. -/
private def tsukiyamaAncestor (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (M : Finset V) (k : ℕ) : Finset V :=
  tsukiyamaAncestorAux G vs M (vs.length - k) k

private lemma tsukiyamaAncestor_of_ge (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (M : Finset V) {k : ℕ} (hk : vs.length ≤ k) :
    tsukiyamaAncestor G vs M k = M := by
  have h0 : vs.length - k = 0 := Nat.sub_eq_zero_of_le hk
  rw [tsukiyamaAncestor, h0, tsukiyamaAncestorAux]

private lemma tsukiyamaAncestor_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (M : Finset V) {k : ℕ} (hk : k < vs.length) :
    tsukiyamaAncestor G vs M k =
      let J := tsukiyamaAncestor G vs M (k + 1)
      if vs[k] ∈ J then greedyExtend G (vs.take k) (J.erase vs[k]) else J := by
  have hsub : vs.length - k = (vs.length - (k + 1)) + 1 := by omega
  rw [tsukiyamaAncestor, hsub, tsukiyamaAncestorAux]
  simp only [hk, ↓reduceDIte, tsukiyamaAncestor]
  rfl

private theorem tsukiyamaAncestor_isMaximalIndepIn (G : SimpleGraph V) [DecidableRel G.Adj]
    {vs : List V} {M : Finset V} (hM : IsMaximalIndepIn G vs.toFinset M)
    {k : ℕ} (hk : k ≤ vs.length) :
    IsMaximalIndepIn G (vs.take k).toFinset (tsukiyamaAncestor G vs M k) := by
  have haux : ∀ d : ℕ, ∀ k : ℕ, vs.length - k = d → k ≤ vs.length →
      IsMaximalIndepIn G (vs.take k).toFinset (tsukiyamaAncestor G vs M k) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk
      have hkeq : k = vs.length := by omega
      subst hkeq
      rw [tsukiyamaAncestor_of_ge G vs M le_rfl, List.take_length]
      exact hM
    | succ d ih =>
      intro k hd hk
      have hlt : k < vs.length := by omega
      have hJ : IsMaximalIndepIn G (vs.take (k + 1)).toFinset
          (tsukiyamaAncestor G vs M (k + 1)) := ih (k + 1) (by omega) (by omega)
      rw [toFinset_take_succ hlt] at hJ
      rw [tsukiyamaAncestor_of_lt G vs M hlt]
      dsimp only
      split_ifs with hvJ
      · refine greedyExtend_isMaximalIndepIn G ?_
          (hJ.isIndep.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
        intro x hx
        obtain ⟨hne, hxJ⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hJ.subset hxJ)).resolve_left hne
      · refine ⟨fun x hx ↦ (Finset.mem_insert.mp (hJ.subset hx)).resolve_left
            (fun h ↦ hvJ (h ▸ hx)),
          hJ.isIndep, fun w hw hwJ ↦ hJ.exists_adj w (Finset.mem_insert_of_mem hw) hwJ⟩
  exact haux (vs.length - k) k rfl hk

/-- Exact characterization of leaves in a Tsukiyama subtree: `M ∈ (tsukiyamaRec G c vs k I).ret`
iff `M` is an MIS of `G[vs.toFinset]` whose canonical depth-`k` ancestor is `I`. -/
private theorem mem_tsukiyamaRec_ret_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (costStep : ℕ) {vs : List V} (hnd : vs.Nodup) :
    ∀ d : ℕ, ∀ k : ℕ, vs.length - k = d → k ≤ vs.length →
      ∀ I : Finset V, IsMaximalIndepIn G (vs.take k).toFinset I →
        ∀ M : Finset V, M ∈ (tsukiyamaRec G costStep vs k I).ret ↔
          IsMaximalIndepIn G vs.toFinset M ∧ tsukiyamaAncestor G vs M k = I := by
  intro d
  induction d with
  | zero =>
    intro k hd hk I hI M
    have hkeq : k = vs.length := by omega
    subst hkeq
    rw [tsukiyamaRec, tsukiyamaAncestor_of_ge G vs M le_rfl]
    simp only [lt_self_iff_false, ↓reduceDIte, TimeM.ret_pure, List.mem_singleton]
    rw [List.take_length] at hI
    exact ⟨fun h ↦ ⟨h ▸ hI, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ d ih =>
    intro k hd hk I hI M
    have hlt : k < vs.length := by omega
    have hvnot : vs[k] ∉ (vs.take k).toFinset := getElem_not_mem_take_of_nodup hnd hlt
    have hvI : vs[k] ∉ I := fun h ↦ hvnot (hI.subset h)
    have hpref' : (vs.take (k + 1)).toFinset = insert vs[k] (vs.take k).toFinset :=
      toFinset_take_succ hlt
    rw [tsukiyamaRec]
    simp only [hlt, ↓reduceDIte]
    by_cases hno : ∀ u ∈ I, ¬ G.Adj vs[k] u
    · -- Case 1: vs[k] has no neighbors in I
      simp only [eq_true hno, ↓reduceIte]
      have hI' : IsMaximalIndepIn G (vs.take (k + 1)).toFinset (insert vs[k] I) := by
        rw [hpref']
        refine ⟨Finset.insert_subset_insert vs[k] hI.subset, ?_, ?_⟩
        · intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact hno y hy hadj
          · exact hno x hx hadj.symm
          · exact hI.isIndep hx hy hxy hadj
        · intro w hw hwnot
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact absurd (Finset.mem_insert_self _ _) hwnot
          · obtain ⟨u, huI, hadj⟩ := hI.exists_adj w hw'
              (fun h ↦ hwnot (Finset.mem_insert_of_mem h))
            exact ⟨u, Finset.mem_insert_of_mem huI, hadj⟩
      simp only [TimeM.ret_bind]
      rw [ih (k + 1) (by omega) (by omega) (insert vs[k] I) hI' M]
      constructor
      · rintro ⟨hM, hanc⟩
        refine ⟨hM, ?_⟩
        rw [tsukiyamaAncestor_of_lt G vs M hlt]
        simp only [hanc, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hvI]
        exact greedyExtend_eq_self G hI
      · rintro ⟨hM, hanc⟩
        refine ⟨hM, ?_⟩
        have hJmax := tsukiyamaAncestor_isMaximalIndepIn G hM (k := k + 1) (by omega)
        rw [hpref'] at hJmax
        rw [tsukiyamaAncestor_of_lt G vs M hlt] at hanc
        dsimp only at hanc
        set J := tsukiyamaAncestor G vs M (k + 1)
        by_cases hvJ : vs[k] ∈ J
        · simp only [hvJ, ↓reduceIte] at hanc
          have hfilt := greedyExtend_filter_nonadj_eq_erase G hvnot hJmax hvJ
          rw [hanc] at hfilt
          have hall : I.filter (fun u ↦ ¬ G.Adj vs[k] u) = I :=
            Finset.filter_true_of_mem fun u hu ↦ hno u hu
          rw [hall] at hfilt
          rw [← Finset.insert_erase hvJ, ← hfilt]
        · simp only [hvJ, ↓reduceIte] at hanc
          subst hanc
          obtain ⟨u, huI, hadj⟩ := hJmax.exists_adj vs[k] (Finset.mem_insert_self _ _) hvJ
          exact absurd hadj (hno u huI)
    · -- Case 2: vs[k] has a neighbor in I
      simp only [hno, ↓reduceIte]
      have hexAdj : ∃ u ∈ I, G.Adj vs[k] u := by
        push Not at hno; exact hno
      have hI1 : IsMaximalIndepIn G (vs.take (k + 1)).toFinset I := by
        rw [hpref']
        refine ⟨hI.subset.trans (Finset.subset_insert _ _), hI.isIndep, fun w hw hwI ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hexAdj
        · exact hI.exists_adj w hw' hwI
      set Ikept := I.filter fun u ↦ ¬ G.Adj vs[k] u
      set Jcand := insert vs[k] Ikept
      set canSwap := decide (IsMaximalIndepIn G (insert vs[k] (vs.take k).toFinset) Jcand) &&
        decide (I = greedyExtend G (vs.take k) Ikept)
      have hbind : (do
          TimeM.tick costStep
          let r1 ← tsukiyamaRec G costStep vs (k + 1) I
          if canSwap then
            let r2 ← tsukiyamaRec G costStep vs (k + 1) Jcand
            pure (r1 ++ r2)
          else
            pure r1).ret =
          if canSwap then
            (tsukiyamaRec G costStep vs (k + 1) I).ret ++
              (tsukiyamaRec G costStep vs (k + 1) Jcand).ret
          else
            (tsukiyamaRec G costStep vs (k + 1) I).ret := by
        by_cases hcs : canSwap = true <;> simp [hcs]
      rw [hbind]
      by_cases hcs : canSwap = true
      · simp only [hcs, ↓reduceIte, List.mem_append]
        have hcs' : IsMaximalIndepIn G (insert vs[k] (vs.take k).toFinset) Jcand ∧
            I = greedyExtend G (vs.take k) Ikept := by
          simpa [canSwap] using hcs
        have hJcand : IsMaximalIndepIn G (vs.take (k + 1)).toFinset Jcand := hpref' ▸ hcs'.1
        rw [ih (k + 1) (by omega) (by omega) I hI1 M,
          ih (k + 1) (by omega) (by omega) Jcand hJcand M]
        constructor
        · rintro (⟨hM, hanc⟩ | ⟨hM, hanc⟩)
          · refine ⟨hM, ?_⟩
            rw [tsukiyamaAncestor_of_lt G vs M hlt]
            simp only [hanc, hvI, ↓reduceIte]
          · refine ⟨hM, ?_⟩
            rw [tsukiyamaAncestor_of_lt G vs M hlt]
            simp only [hanc, Jcand, Finset.mem_insert_self, ↓reduceIte]
            have hvnotK : vs[k] ∉ Ikept := fun h ↦ hvI (Finset.mem_filter.mp h).1
            rw [Finset.erase_insert hvnotK]
            exact hcs'.2.symm
        · rintro ⟨hM, hanc⟩
          have hJmax := tsukiyamaAncestor_isMaximalIndepIn G hM (k := k + 1) (by omega)
          rw [hpref'] at hJmax
          rw [tsukiyamaAncestor_of_lt G vs M hlt] at hanc
          dsimp only at hanc
          set J := tsukiyamaAncestor G vs M (k + 1)
          by_cases hvJ : vs[k] ∈ J
          · right
            simp only [hvJ, ↓reduceIte] at hanc
            have hfilt := greedyExtend_filter_nonadj_eq_erase G hvnot hJmax hvJ
            rw [hanc] at hfilt
            refine ⟨hM, ?_⟩
            rw [← Finset.insert_erase hvJ, ← hfilt]
          · left
            simp only [hvJ, ↓reduceIte] at hanc
            exact ⟨hM, hanc⟩
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1) (by omega) (by omega) I hI1 M]
        constructor
        · rintro ⟨hM, hanc⟩
          refine ⟨hM, ?_⟩
          rw [tsukiyamaAncestor_of_lt G vs M hlt]
          simp only [hanc, hvI, ↓reduceIte]
        · rintro ⟨hM, hanc⟩
          have hJmax := tsukiyamaAncestor_isMaximalIndepIn G hM (k := k + 1) (by omega)
          rw [hpref'] at hJmax
          rw [tsukiyamaAncestor_of_lt G vs M hlt] at hanc
          dsimp only at hanc
          set J := tsukiyamaAncestor G vs M (k + 1)
          by_cases hvJ : vs[k] ∈ J
          · exfalso
            simp only [hvJ, ↓reduceIte] at hanc
            have hfilt := greedyExtend_filter_nonadj_eq_erase G hvnot hJmax hvJ
            rw [hanc] at hfilt
            have hJeq : J = Jcand := by
              rw [← Finset.insert_erase hvJ, ← hfilt]
            have hcsTrue : canSwap = true := by
              simp only [canSwap, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hJeq ▸ hJmax, by rw [← hanc, ← hfilt]⟩
            exact hcs hcsTrue
          · simp only [hvJ, ↓reduceIte] at hanc
            exact ⟨hM, hanc⟩

private theorem tsukiyamaRec_nodup (G : SimpleGraph V) [DecidableRel G.Adj]
    (costStep : ℕ) {vs : List V} (hnd : vs.Nodup) :
    ∀ d : ℕ, ∀ k : ℕ, vs.length - k = d → k ≤ vs.length →
      ∀ I : Finset V, IsMaximalIndepIn G (vs.take k).toFinset I →
        (tsukiyamaRec G costStep vs k I).ret.Nodup := by
  intro d
  induction d with
  | zero =>
    intro k hd hk I _
    have hkeq : k = vs.length := by omega
    subst hkeq
    rw [tsukiyamaRec]
    simp
  | succ d ih =>
    intro k hd hk I hI
    have hlt : k < vs.length := by omega
    have hvnot : vs[k] ∉ (vs.take k).toFinset := getElem_not_mem_take_of_nodup hnd hlt
    have hvI : vs[k] ∉ I := fun h ↦ hvnot (hI.subset h)
    have hpref' : (vs.take (k + 1)).toFinset = insert vs[k] (vs.take k).toFinset :=
      toFinset_take_succ hlt
    rw [tsukiyamaRec]
    simp only [hlt, ↓reduceDIte]
    by_cases hno : ∀ u ∈ I, ¬ G.Adj vs[k] u
    · simp only [eq_true hno, ↓reduceIte]
      have hI' : IsMaximalIndepIn G (vs.take (k + 1)).toFinset (insert vs[k] I) := by
        rw [hpref']
        refine ⟨Finset.insert_subset_insert vs[k] hI.subset, ?_, ?_⟩
        · intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact hno y hy hadj
          · exact hno x hx hadj.symm
          · exact hI.isIndep hx hy hxy hadj
        · intro w hw hwnot
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact absurd (Finset.mem_insert_self _ _) hwnot
          · obtain ⟨u, huI, hadj⟩ := hI.exists_adj w hw'
              (fun h ↦ hwnot (Finset.mem_insert_of_mem h))
            exact ⟨u, Finset.mem_insert_of_mem huI, hadj⟩
      simp only [TimeM.ret_bind]
      exact ih (k + 1) (by omega) (by omega) (insert vs[k] I) hI'
    · simp only [hno, ↓reduceIte]
      have hexAdj : ∃ u ∈ I, G.Adj vs[k] u := by
        push Not at hno; exact hno
      have hI1 : IsMaximalIndepIn G (vs.take (k + 1)).toFinset I := by
        rw [hpref']
        refine ⟨hI.subset.trans (Finset.subset_insert _ _), hI.isIndep, fun w hw hwI ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hexAdj
        · exact hI.exists_adj w hw' hwI
      set Ikept := I.filter fun u ↦ ¬ G.Adj vs[k] u
      set Jcand := insert vs[k] Ikept
      set canSwap := decide (IsMaximalIndepIn G (insert vs[k] (vs.take k).toFinset) Jcand) &&
        decide (I = greedyExtend G (vs.take k) Ikept)
      have hbind : (do
          TimeM.tick costStep
          let r1 ← tsukiyamaRec G costStep vs (k + 1) I
          if canSwap then
            let r2 ← tsukiyamaRec G costStep vs (k + 1) Jcand
            pure (r1 ++ r2)
          else
            pure r1).ret =
          if canSwap then
            (tsukiyamaRec G costStep vs (k + 1) I).ret ++
              (tsukiyamaRec G costStep vs (k + 1) Jcand).ret
          else
            (tsukiyamaRec G costStep vs (k + 1) I).ret := by
        by_cases hcs : canSwap = true <;> simp [hcs]
      rw [hbind]
      by_cases hcs : canSwap = true
      · simp only [hcs, ↓reduceIte]
        have hcs' : IsMaximalIndepIn G (insert vs[k] (vs.take k).toFinset) Jcand ∧
            I = greedyExtend G (vs.take k) Ikept := by
          simpa [canSwap] using hcs
        have hJcand : IsMaximalIndepIn G (vs.take (k + 1)).toFinset Jcand := hpref' ▸ hcs'.1
        rw [List.nodup_append]
        refine ⟨ih (k + 1) (by omega) (by omega) I hI1,
          ih (k + 1) (by omega) (by omega) Jcand hJcand, ?_⟩
        intro M hM1 N hN2 hMN
        subst hMN
        have h1 := (mem_tsukiyamaRec_ret_iff G costStep hnd (vs.length - (k + 1)) (k + 1) rfl
          (by omega) I hI1 M).mp hM1
        have h2 := (mem_tsukiyamaRec_ret_iff G costStep hnd (vs.length - (k + 1)) (k + 1) rfl
          (by omega) Jcand hJcand M).mp hN2
        have heq : I = Jcand := h1.2.symm.trans h2.2
        exact hvI (heq ▸ Finset.mem_insert_self vs[k] Ikept)
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        exact ih (k + 1) (by omega) (by omega) I hI1

/-- Soundness and completeness of `tsukiyamaMIS`: a set `M` is output iff it is a maximal
independent set of `G[vs.toFinset]`. -/
theorem tsukiyamaMIS_mem_iff (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    {vs : List V} (hnd : vs.Nodup) (M : Finset V) :
    M ∈ (tsukiyamaMIS G costStep vs).ret ↔ IsMaximalIndepIn G vs.toFinset M := by
  have h0 : IsMaximalIndepIn G (vs.take 0).toFinset ∅ := by
    exact ⟨by simp, by simp, fun v hv _ ↦ by simp at hv⟩
  rw [tsukiyamaMIS,
    mem_tsukiyamaRec_ret_iff G costStep hnd vs.length 0 (Nat.sub_zero _) (Nat.zero_le _) ∅ h0 M]
  refine ⟨fun h ↦ h.1, fun hM ↦ ⟨hM, ?_⟩⟩
  have hanc := tsukiyamaAncestor_isMaximalIndepIn G hM (k := 0) (Nat.zero_le _)
  simpa using hanc.subset

/-- `tsukiyamaMIS` produces no duplicate maximal independent sets. -/
theorem tsukiyamaMIS_nodup (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    {vs : List V} (hnd : vs.Nodup) : (tsukiyamaMIS G costStep vs).ret.Nodup := by
  have h0 : IsMaximalIndepIn G (vs.take 0).toFinset ∅ :=
    ⟨by simp, by simp, fun v hv _ ↦ by simp at hv⟩
  exact tsukiyamaRec_nodup G costStep hnd vs.length 0 (Nat.sub_zero _) (Nat.zero_le _) ∅ h0

/-- The number of sets output by `tsukiyamaMIS` equals `|MIS(G[vs.toFinset])|`. -/
theorem tsukiyamaMIS_length (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    {vs : List V} (hnd : vs.Nodup) :
    (tsukiyamaMIS G costStep vs).ret.length = (maximalIndepFinsetsIn G vs.toFinset).card := by
  rw [← List.toFinset_card_of_nodup (tsukiyamaMIS_nodup G costStep hnd)]
  congr 1
  ext M
  rw [List.mem_toFinset, tsukiyamaMIS_mem_iff G costStep hnd M, mem_maximalIndepFinsetsIn]

private theorem tsukiyamaRec_ret_length_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (costStep : ℕ) (vs : List V) :
    ∀ d : ℕ, ∀ k : ℕ, vs.length - k = d → ∀ I : Finset V,
      1 ≤ (tsukiyamaRec G costStep vs k I).ret.length := by
  intro d
  induction d with
  | zero =>
    intro k hd I
    have hnot : ¬ k < vs.length := by omega
    rw [tsukiyamaRec]
    simp [hnot]
  | succ d ih =>
    intro k hd I
    have hlt : k < vs.length := by omega
    rw [tsukiyamaRec]
    simp only [hlt, ↓reduceDIte]
    by_cases hno : ∀ u ∈ I, ¬ G.Adj vs[k] u
    · simp only [eq_true hno, ↓reduceIte, TimeM.ret_bind]
      exact ih (k + 1) (by omega) _
    · simp only [hno, ↓reduceIte]
      set Ikept := I.filter fun u ↦ ¬ G.Adj vs[k] u
      set Jcand := insert vs[k] Ikept
      set canSwap := decide (IsMaximalIndepIn G (insert vs[k] (vs.take k).toFinset) Jcand) &&
        decide (I = greedyExtend G (vs.take k) Ikept)
      have h1 := ih (k + 1) (by omega) I
      by_cases hcs : canSwap = true
      · simp only [hcs, TimeM.ret_bind, TimeM.ret_pure, ↓reduceIte, List.length_append]
        omega
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        exact h1

/-- General subtree time bound for `tsukiyamaRec`: at depth `k`, total time is at most
`(vs.length - k) * (costStep + 1) * ret.length`. -/
private theorem tsukiyamaRec_time_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (costStep : ℕ) (vs : List V) :
    ∀ d : ℕ, ∀ k : ℕ, vs.length - k = d → ∀ I : Finset V,
      (tsukiyamaRec G costStep vs k I).time ≤
        d * (costStep + 1) * (tsukiyamaRec G costStep vs k I).ret.length := by
  intro d
  induction d with
  | zero =>
    intro k hd I
    have hnot : ¬ k < vs.length := by omega
    rw [tsukiyamaRec]
    simp [hnot]
  | succ d ih =>
    intro k hd I
    have hlt : k < vs.length := by omega
    rw [tsukiyamaRec]
    simp only [hlt, ↓reduceDIte]
    by_cases hno : ∀ u ∈ I, ¬ G.Adj vs[k] u
    · simp only [eq_true hno, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
      have hrec := ih (k + 1) (by omega) (insert vs[k] I)
      have hpos := tsukiyamaRec_ret_length_pos G costStep vs d (k + 1) (by omega) (insert vs[k] I)
      have hsc : (if ∀ u ∈ (vs.take k).toFinset, ¬ G.Adj vs[k] u then 1 else costStep) ≤
          costStep + 1 := by
        split_ifs <;> omega
      have hmul : costStep + 1 ≤ (costStep + 1) *
          (tsukiyamaRec G costStep vs (k + 1) (insert vs[k] I)).ret.length :=
        Nat.le_mul_of_pos_right _ hpos
      calc (if ∀ u ∈ (vs.take k).toFinset, ¬ G.Adj vs[k] u then 1 else costStep) +
            (tsukiyamaRec G costStep vs (k + 1) (insert vs[k] I)).time
          ≤ (costStep + 1) + d * (costStep + 1) *
              (tsukiyamaRec G costStep vs (k + 1) (insert vs[k] I)).ret.length :=
            Nat.add_le_add hsc hrec
        _ ≤ (costStep + 1) *
              (tsukiyamaRec G costStep vs (k + 1) (insert vs[k] I)).ret.length +
            d * (costStep + 1) *
              (tsukiyamaRec G costStep vs (k + 1) (insert vs[k] I)).ret.length :=
            Nat.add_le_add_right hmul _
        _ = (d + 1) * (costStep + 1) *
              (tsukiyamaRec G costStep vs (k + 1) (insert vs[k] I)).ret.length := by ring
    · simp only [hno, ↓reduceIte]
      set Ikept := I.filter fun u ↦ ¬ G.Adj vs[k] u
      set Jcand := insert vs[k] Ikept
      set canSwap := decide (IsMaximalIndepIn G (insert vs[k] (vs.take k).toFinset) Jcand) &&
        decide (I = greedyExtend G (vs.take k) Ikept)
      have hrec1 := ih (k + 1) (by omega) I
      have hpos1 := tsukiyamaRec_ret_length_pos G costStep vs d (k + 1) (by omega) I
      by_cases hcs : canSwap = true
      · have hrec2 := ih (k + 1) (by omega) Jcand
        simp only [hcs, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
          TimeM.ret_pure, ↓reduceIte, List.length_append, add_zero]
        have hmul : costStep ≤ (costStep + 1) *
            ((tsukiyamaRec G costStep vs (k + 1) I).ret.length +
             (tsukiyamaRec G costStep vs (k + 1) Jcand).ret.length) := by
          have : 1 ≤ (tsukiyamaRec G costStep vs (k + 1) I).ret.length +
              (tsukiyamaRec G costStep vs (k + 1) Jcand).ret.length := by omega
          calc costStep ≤ costStep + 1 := Nat.le_succ _
            _ ≤ (costStep + 1) * _ := Nat.le_mul_of_pos_right _ this
        have hsum : (tsukiyamaRec G costStep vs (k + 1) I).time +
            (tsukiyamaRec G costStep vs (k + 1) Jcand).time ≤
            d * (costStep + 1) *
              ((tsukiyamaRec G costStep vs (k + 1) I).ret.length +
               (tsukiyamaRec G costStep vs (k + 1) Jcand).ret.length) := by
          rw [mul_add]
          exact Nat.add_le_add hrec1 hrec2
        calc costStep + ((tsukiyamaRec G costStep vs (k + 1) I).time +
              (tsukiyamaRec G costStep vs (k + 1) Jcand).time)
            ≤ (costStep + 1) *
                ((tsukiyamaRec G costStep vs (k + 1) I).ret.length +
                 (tsukiyamaRec G costStep vs (k + 1) Jcand).ret.length) +
              d * (costStep + 1) *
                ((tsukiyamaRec G costStep vs (k + 1) I).ret.length +
                 (tsukiyamaRec G costStep vs (k + 1) Jcand).ret.length) :=
              Nat.add_le_add hmul hsum
          _ = (d + 1) * (costStep + 1) *
                ((tsukiyamaRec G costStep vs (k + 1) I).ret.length +
                 (tsukiyamaRec G costStep vs (k + 1) Jcand).ret.length) := by ring
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
          TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, add_zero]
        have hmul : costStep ≤ (costStep + 1) *
            (tsukiyamaRec G costStep vs (k + 1) I).ret.length :=
          (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos1)
        calc costStep + (tsukiyamaRec G costStep vs (k + 1) I).time
            ≤ (costStep + 1) * (tsukiyamaRec G costStep vs (k + 1) I).ret.length +
              d * (costStep + 1) * (tsukiyamaRec G costStep vs (k + 1) I).ret.length :=
              Nat.add_le_add hmul hrec1
          _ = (d + 1) * (costStep + 1) * (tsukiyamaRec G costStep vs (k + 1) I).ret.length := by
              ring

/-- General Tsukiyama time bound (`main.tex:952, 985`):
`time ≤ |U| * (costStep + 1) * |MIS(G[U])|`, giving `O(|MIS| * |U| * m)` when `costStep = m`. -/
theorem tsukiyamaMIS_time_le (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    {vs : List V} (hnd : vs.Nodup) :
    (tsukiyamaMIS G costStep vs).time ≤
      vs.length * (costStep + 1) * (maximalIndepFinsetsIn G vs.toFinset).card := by
  rw [← tsukiyamaMIS_length G costStep hnd, tsukiyamaMIS]
  exact tsukiyamaRec_time_le G costStep vs vs.length 0 (Nat.sub_zero _) ∅

/-- Independent-prefix time bound (`main.tex:953-954`): if the first `p` vertices of `vs` form an
independent set in `G`, then `tsukiyamaMIS` runs in time
`≤ p + (|U| - p) * (costStep + 1) * |MIS(G[U])|`.
In Rounds 2 and 3 of `OCT-MIB`, `Y ⊆ R ∪ O` (or `L ∪ O`), so `|U| - p ≤ n_O`, giving
`O(|Y| + |MIS(G[Y])| * n_O * m)`. -/
theorem tsukiyamaMIS_time_le_indepPrefix (G : SimpleGraph V) [DecidableRel G.Adj] (costStep : ℕ)
    {vs : List V} (hnd : vs.Nodup) {p : ℕ} (hp : p ≤ vs.length)
    (hind : G.IsIndepSet ((vs.take p).toFinset : Set V)) :
    (tsukiyamaMIS G costStep vs).time ≤
      p + (vs.length - p) * (costStep + 1) * (maximalIndepFinsetsIn G vs.toFinset).card := by
  have hwalk : ∀ k : ℕ, k ≤ p →
      (tsukiyamaRec G costStep vs 0 ∅).time =
        k + (tsukiyamaRec G costStep vs k (vs.take k).toFinset).time ∧
      (tsukiyamaRec G costStep vs 0 ∅).ret =
        (tsukiyamaRec G costStep vs k (vs.take k).toFinset).ret := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkp
      obtain ⟨htime, hret⟩ := ih (by omega)
      have hklt : k < vs.length := by omega
      have hvk_in_p : vs[k] ∈ (vs.take p).toFinset := by
        rw [List.mem_toFinset]
        have hlen : k < (vs.take p).length := by rw [List.length_take]; omega
        have hget : (vs.take p)[k] = vs[k] := List.getElem_take
        exact hget ▸ List.getElem_mem hlen
      have hsub_p : (vs.take k).toFinset ⊆ (vs.take p).toFinset := by
        intro u hu
        rw [List.mem_toFinset] at hu ⊢
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
        have hlen : j < (vs.take p).length := by
          rw [List.length_take] at hj ⊢; omega
        have hget : (vs.take p)[j] = (vs.take k)[j] := by simp [List.getElem_take]
        exact hget ▸ List.getElem_mem hlen
      have hno : ∀ u ∈ (vs.take k).toFinset, ¬ G.Adj vs[k] u := fun u hu hadj ↦
        hind hvk_in_p (hsub_p hu) (G.ne_of_adj hadj) hadj
      have hstep : tsukiyamaRec G costStep vs k (vs.take k).toFinset =
          (do TimeM.tick 1; tsukiyamaRec G costStep vs (k + 1) (vs.take (k + 1)).toFinset) := by
        conv_lhs => rw [tsukiyamaRec]
        simp only [hklt, ↓reduceDIte, toFinset_take_succ hklt, eq_true hno, ↓reduceIte]
      rw [hstep] at htime hret
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind] at htime hret
      exact ⟨by omega, hret⟩
  obtain ⟨htime, hret⟩ := hwalk p le_rfl
  rw [tsukiyamaMIS, htime]
  have htail := tsukiyamaRec_time_le G costStep vs (vs.length - p) p rfl (vs.take p).toFinset
  rw [← hret, ← tsukiyamaMIS, tsukiyamaMIS_length G costStep hnd] at htail
  omega

end TsukiyamaAlg

end Papers.arxiv_1810_11421
