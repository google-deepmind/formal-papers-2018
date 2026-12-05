module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_00483.BuchiSafraTrack

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Correctness of Safra Determinisation (Section 8.1)

This module proves the generalized run-DAG slice correctness of Safra's construction
(`safra_run_accepts_iff_exists_buchi_run`) and deduces **Theorem `thm:Safra`**
(`arXiv:1811.00483`, Section 8.1, `main.tex:1872`): the deterministic Rabin automaton
`safraDRA A` accepts the same $\omega$-language as the NBA `A`.

## Main results

* `safra_run_accepts_iff_exists_buchi_run`: generalized run-DAG slice Safra correctness.
* `omegaLanguage_safraDRA`: **Theorem `thm:Safra`** (`main.tex:1872`), `L(safraDRA A) = L(A)`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib RawSafraTree

universe u v

/-! ### Part 2: König's Lemma Helper for Block-Indexed Finite Sets -/

/-- General König's lemma for a sequence of nonempty finite sets `S : ℕ → Finset Q` with a
predecessor-closed relation `Edge : ℕ → Q → Q → Prop`. -/
private theorem konig_blocks {Q : Type u}
    (S : ℕ → Finset Q) (Edge : ℕ → Q → Q → Prop)
    (hne : ∀ m, (S m).Nonempty)
    (hpred : ∀ m q', q' ∈ S (m + 1) → ∃ q ∈ S m, Edge m q q') :
    ∃ nodes : ℕ → Q, (∀ m, nodes m ∈ S m) ∧ ∀ m, Edge m (nodes m) (nodes (m + 1)) := by
  classical
  let HasExt (m : ℕ) (q : Q) : Prop :=
    q ∈ S m ∧ ∀ l : ℕ, ∃ r : Fin (l + 1) → Q,
      r 0 = q ∧ (∀ i : Fin l, Edge (m + i.val) (r i.castSucc) (r i.succ)) ∧
      (∀ i : Fin (l + 1), r i ∈ S (m + i.val))
  have hbuild : ∀ (l : ℕ) (q : Q), q ∈ S l →
      ∃ r : Fin (l + 1) → Q,
        (∀ i : Fin l, Edge i.val (r i.castSucc) (r i.succ)) ∧
        (∀ i : Fin (l + 1), r i ∈ S i.val) ∧
        r (Fin.last l) = q := by
    intro l
    induction l with
    | zero =>
      intro q hq
      exact ⟨fun _ => q, fun i => i.elim0, fun i => by simpa [Fin.eq_zero i] using hq, rfl⟩
    | succ l ih =>
      intro q hq
      obtain ⟨p, hp, hedge⟩ := hpred l q hq
      obtain ⟨r, hrE, hrS, hrlast⟩ := ih p hp
      refine ⟨Fin.snoc r q, fun i => ?_, fun i => ?_, by simp⟩
      · by_cases hi : i.val < l
        · have hc : i.castSucc = (⟨i.val, hi⟩ : Fin l).castSucc.castSucc := Fin.ext rfl
          have hs : i.succ = (⟨i.val + 1, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hrE ⟨i.val, hi⟩
        · have hi' : i.val = l := by omega
          have hc : i.castSucc = (Fin.last l).castSucc := Fin.ext (by simp [hi'])
          have hs : i.succ = Fin.last (l + 1) := Fin.ext (by simp [hi'])
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last, hrlast, hi']
          exact hedge
      · by_cases hi : i.val ≤ l
        · have hc : i = (⟨i.val, by omega⟩ : Fin (l + 1)).castSucc := Fin.ext rfl
          rw [hc, Fin.snoc_castSucc]
          exact hrS ⟨i.val, by omega⟩
        · have hl : i = Fin.last (l + 1) := Fin.ext (by simp; omega)
          rw [hl, Fin.snoc_last, Fin.val_last]; exact hq
  have hex0 : ∃ q, HasExt 0 q := by
    by_contra hall
    push Not at hall
    have hbad : ∀ q ∈ S 0, ∃ l, ∀ r : Fin (l + 1) → Q,
        r 0 = q → (∀ i : Fin l, Edge i.val (r i.castSucc) (r i.succ)) →
        ¬ (∀ i : Fin (l + 1), r i ∈ S i.val) := by
      intro q hq
      have h := hall q; simp only [HasExt, hq, true_and, not_forall, not_exists] at h
      obtain ⟨l, hl⟩ := h
      exact ⟨l, fun r h0 hE hS => hl r ⟨h0, by simpa using hE, by simpa using hS⟩⟩
    let L : ℕ := (S 0).sup fun q => if h : q ∈ S 0 then (hbad q h).choose else 0
    obtain ⟨qL, hqL⟩ := hne L
    obtain ⟨r, hrE, hrS, _⟩ := hbuild L qL hqL
    have hr0 : r 0 ∈ S 0 := hrS 0
    let l0 := (hbad (r 0) hr0).choose
    have hl0_le : l0 ≤ L := by
      have h := Finset.le_sup (f := fun q => if h : q ∈ S 0 then (hbad q h).choose else 0) hr0
      simpa [hr0, l0, L] using h
    exact (hbad (r 0) hr0).choose_spec (fun i => r ⟨i.val, by omega⟩) rfl
      (fun i => hrE ⟨i.val, by omega⟩) (fun i => hrS ⟨i.val, by omega⟩)
  have hstep : ∀ m q, HasExt m q → ∃ q', Edge m q q' ∧ HasExt (m + 1) q' := by
    intro m q ⟨hqS, hqExt⟩
    by_contra hall
    push Not at hall
    have hbad : ∀ q' ∈ S (m + 1), Edge m q q' → ∃ l, ∀ r : Fin (l + 1) → Q,
        r 0 = q' → (∀ i : Fin l, Edge (m + 1 + i.val) (r i.castSucc) (r i.succ)) →
        ¬ (∀ i : Fin (l + 1), r i ∈ S (m + 1 + i.val)) := by
      intro q' hq'S hedge
      have h := hall q' hedge
      simp only [HasExt, hq'S, true_and, not_forall, not_exists] at h
      obtain ⟨l, hl⟩ := h
      exact ⟨l, fun r h0 hE hS => hl r ⟨h0, hE, hS⟩⟩
    let L : ℕ := (S (m + 1)).sup fun q' =>
      if h : q' ∈ S (m + 1) ∧ Edge m q q' then (hbad q' h.1 h.2).choose else 0
    obtain ⟨r, hr0, hrE, hrS⟩ := hqExt (L + 1)
    let q' := r ⟨1, by omega⟩
    have hq'S : q' ∈ S (m + 1) := hrS ⟨1, by omega⟩
    have hedge : Edge m q q' := by
      have := hrE ⟨0, by omega⟩
      simpa [hr0, q'] using this
    let l0 := (hbad q' hq'S hedge).choose
    have hl0_le : l0 ≤ L := by
      have h := Finset.le_sup (f := fun x =>
        if h : x ∈ S (m + 1) ∧ Edge m q x then (hbad x h.1 h.2).choose else 0) hq'S
      simpa [hq'S, hedge, l0, L] using h
    refine (hbad q' hq'S hedge).choose_spec (fun i => r ⟨i.val + 1, by omega⟩) rfl
      (fun i => ?_) (fun i => ?_)
    · have h := hrE ⟨i.val + 1, by omega⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    · have h := hrS ⟨i.val + 1, by omega⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
  let recSeq : ∀ m, {q : Q // HasExt m q} :=
    Nat.rec ⟨hex0.choose, hex0.choose_spec⟩ fun m p =>
      ⟨(hstep m p.1 p.2).choose, (hstep m p.1 p.2).choose_spec.2⟩
  exact ⟨fun m => (recSeq m).1, fun m => (recSeq m).2.1,
    fun m => (hstep m (recSeq m).1 (recSeq m).2).choose_spec.1⟩

/-- Build a finite prefix run `0..K` in `A` staying inside a run-DAG slice `X`. -/
private theorem prefix_run_in_slice {Q : Type u} {α : Type v} [Fintype Q]
    (A : FinAutomaton Q α) (w : ωSequence α) (X : ℕ → Finset Q)
    (hX0 : X 0 = {A.start})
    (hXstep : ∀ i, X (i + 1) ⊆ stepFinset A.toPointedNA (X i) (w i))
    (K : ℕ) {qK : Q} (hqK : qK ∈ X K) :
    ∃ r : Fin (K + 1) → Q,
      r 0 = A.start ∧ r (Fin.last K) = qK ∧
      (∀ i : Fin K, r i.succ ∈ A.step (r i.castSucc) (w i.val)) ∧
      (∀ i : Fin (K + 1), r i ∈ X i.val) := by
  induction K generalizing qK with
  | zero =>
    rw [hX0, Finset.mem_singleton] at hqK
    exact ⟨fun _ => A.start, rfl, hqK.symm, fun i => i.elim0,
      fun i => by rw [Fin.eq_zero i]; simp [hX0]⟩
  | succ K ih =>
    obtain ⟨p, hp, hstep⟩ := mem_stepFinset_iff.1 (hXstep K hqK)
    obtain ⟨r, hr0, hrlast, hrstep, hrmem⟩ := ih hp
    refine ⟨Fin.snoc r qK, by simpa using hr0, by simp, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i.val < K
      · have hc : i.castSucc = (⟨i.val, hi⟩ : Fin K).castSucc.castSucc := Fin.ext rfl
        have hs : i.succ = (⟨i.val + 1, by omega⟩ : Fin (K + 1)).castSucc := Fin.ext rfl
        rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hrstep ⟨i.val, hi⟩
      · have hi' : i.val = K := by omega
        have hc : i.castSucc = (Fin.last K).castSucc := Fin.ext (by simp [hi'])
        have hs : i.succ = Fin.last (K + 1) := Fin.ext (by simp [hi'])
        rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last, hrlast, hi']
        exact hstep
    · by_cases hi : i.val ≤ K
      · have hc : i = (⟨i.val, by omega⟩ : Fin (K + 1)).castSucc := Fin.ext rfl
        rw [hc, Fin.snoc_castSucc]
        exact hrmem ⟨i.val, by omega⟩
      · have hl : i = Fin.last (K + 1) := Fin.ext (by simp; omega)
        rw [hl, Fin.snoc_last, Fin.val_last]; exact hqK

/-! ### Part 3: Generalized Run-DAG Slice Safra Correctness and Theorem `thm:Safra` -/

/-- Children of any subtree node inside a `SubtreeValid` Safra tree have pairwise disjoint state
sets. -/
private theorem findNode_children_pairwise_of_subtreeValid {Q : Type u} [DecidableEq Q] {n : ℕ}
    {ℓ : Fin (2 * n)} :
    ∀ (u : RawSafraTree Q n), u.SubtreeValid → ∀ {x}, u.findNode ℓ = some x →
      x.rootChildren.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates)
  | .node uid uS ug ucs, hu, x, hfx => by
    rw [findNode_node] at hfx
    split_ifs at hfx with hEq
    · cases hfx; rw [rootChildren_node]; exact (subtreeValid_node_iff.1 hu).2.2.1
    · obtain ⟨c, hc, hfc⟩ := findNodeList_mem hfx
      exact findNode_children_pairwise_of_subtreeValid c ((subtreeValid_node_iff.1 hu).2.2.2 c hc)
        hfc

/-- Children of any node inside a valid Safra tree have pairwise disjoint state sets. -/
private theorem findNode_children_pairwise_of_isValid {Q : Type u} [DecidableEq Q] {n : ℕ}
    {ℓ : Fin (2 * n)} (t : RawSafraTree Q n) (hv : t.IsValid) {x : RawSafraTree Q n}
    (hfx : t.findNode ℓ = some x) :
    x.rootChildren.Pairwise (fun c₁ c₂ => Disjoint c₁.rootStates c₂.rootStates) := by
  cases t with
  | node rid rS rg rcs =>
    rw [findNode_node] at hfx
    split_ifs at hfx with hEq
    · cases hfx; rw [rootChildren_node]; exact (isValid_node_iff.1 hv).2.2.2.1
    · obtain ⟨c, hc, hfc⟩ := findNodeList_mem hfx
      exact findNode_children_pairwise_of_subtreeValid c ((isValid_node_iff.1 hv).2.2.2.2 c hc) hfc

/-- **Generalized Safra Correctness (`arXiv:1811.00483`, Sections 8.1–8.2)**:
for any valid run-DAG slice `X : ℕ → Finset Q` (`X 0 = {A.start}`,
`X (i + 1) ⊆ Δ(X i, w i)`), the induced Safra-tree sequence `T` satisfies the Safra Rabin
acceptance condition if and only if `A` admits a Büchi-accepting run on `w` contained in `X`. -/
theorem safra_run_accepts_iff_exists_buchi_run {Q : Type u} {α : Type v}
    [Fintype Q] [DecidableEq Q] (A : FinAutomaton Q α) (w : ωSequence α)
    (T : ωSequence (SafraTree Q (Fintype.card Q)))
    (hT0 : T 0 = safraInit A)
    (hTstep : ∀ i, ∃ (hX : (T (i + 1)).raw.rootStates ⊆
        stepFinset A.toPointedNA (T i).raw.rootStates (w i)),
      T (i + 1) = safraStepRestricted A (T i) (w i) (T (i + 1)).raw.rootStates hX) :
    safraRabinCond Q (Fintype.card Q) T ↔
      ∃ ρ : ωSequence Q, A.toPointedNA.IsRunInf w ρ ∧
        (∀ i, ρ i ∈ (T i).raw.rootStates) ∧ buchiCond A.accept ρ := by
  classical
  let X : ℕ → Finset Q := fun i => (T i).raw.rootStates
  have hX0 : X 0 = {A.start} := by simp [X, hT0, safraInit_rootStates]
  have hXstep : ∀ i, X (i + 1) ⊆ stepFinset A.toPointedNA (X i) (w i) :=
    fun i => (hTstep i).choose
  have hTraw : ∀ i, (T (i + 1)).raw = rawSafraStep A (T i).raw (w i) (X (i + 1)) := by
    intro i
    have h := (hTstep i).choose_spec
    rw [h, safraStepRestricted_raw]
  have hTrootId : ∀ i, (T i).raw.rootId = (T 0).raw.rootId := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hTraw i, (rawSafraStep_isValid A (T i).valid (w i) (hXstep i)).2.1, ih]
  rw [safraRabinCond_iff]
  constructor
  · -- Direction 1 (`safraRabinCond → ∃ Büchi run inside X`).
    rintro ⟨ℓ, hGreenInf, hPresentEv⟩
    rw [Filter.frequently_atTop] at hGreenInf
    rw [Filter.eventually_atTop] at hPresentEv
    obtain ⟨N, hN⟩ := hPresentEv
    -- Extract strictly increasing green times `t 0 < t 1 < ...` with `t 0 ≥ max N 1`.
    have ht_ex : ∃ t : ℕ → ℕ, (∀ m, max N 1 ≤ t m) ∧ (∀ m, t m < t (m + 1)) ∧
        (∀ m, ∃ s, (T (t m)).raw.findNode ℓ = some s ∧ s.rootGreen = true) := by
      let t0 : ℕ → ℕ :=
        Nat.rec (hGreenInf (max N 1)).choose fun _ prev => (hGreenInf (prev + 1)).choose
      refine ⟨t0, ?_, ?_, ?_⟩
      · intro m
        induction m with
        | zero => exact (hGreenInf (max N 1)).choose_spec.1
        | succ m ih =>
          have h := (hGreenInf (t0 m + 1)).choose_spec.1
          change max N 1 ≤ (hGreenInf (t0 m + 1)).choose
          omega
      · intro m
        change t0 m < (hGreenInf (t0 m + 1)).choose
        have h := (hGreenInf (t0 m + 1)).choose_spec.1
        omega
      · intro m
        cases m with
        | zero => exact (hGreenInf (max N 1)).choose_spec.2
        | succ m => exact (hGreenInf (t0 m + 1)).choose_spec.2
    obtain ⟨t, ht_ge, ht_strict, ht_green⟩ := ht_ex
    -- Lookup `ℓ` at any time `i ≥ N`.
    have hnode_ex : ∀ i ≥ N, ∃ s, (T i).raw.findNode ℓ = some s := fun i hi =>
      Option.isSome_iff_exists.1 ((findNode_isSome_iff (T i).raw ℓ).2 (hN i hi))
    let nodeAt (i : ℕ) (hi : i ≥ N) : RawSafraTree Q (Fintype.card Q) := (hnode_ex i hi).choose
    have hnodeAt : ∀ i (hi : i ≥ N), (T i).raw.findNode ℓ = some (nodeAt i hi) :=
      fun i hi => (hnode_ex i hi).choose_spec
    -- Every green node at `t m ≥ 1` has nonempty state set and empty children list!
    have htm_green_spec : ∀ m,
        (nodeAt (t m) (le_trans (le_max_left _ _) (ht_ge m))).rootGreen = true ∧
        (nodeAt (t m) (le_trans (le_max_left _ _) (ht_ge m))).rootStates.Nonempty ∧
        (nodeAt (t m) (le_trans (le_max_left _ _) (ht_ge m))).rootChildren = [] := by
      intro m
      obtain ⟨s, hfs, hsg⟩ := ht_green m
      have hiN : t m ≥ N := le_trans (le_max_left _ _) (ht_ge m)
      have hi1 : 1 ≤ t m := le_trans (le_max_right _ _) (ht_ge m)
      have hsEq : nodeAt (t m) hiN = s := by
        have h1 := hnodeAt (t m) hiN; rw [hfs] at h1; cases h1; rfl
      rw [hsEq]
      -- `T (t m)` comes from `rawSafraStep` on `T (t m - 1)`, so `s` is a Green node in
      -- `markGreen`.
      obtain ⟨k, hk⟩ : ∃ k, t m = k + 1 := ⟨t m - 1, by omega⟩
      have hfs' : (rawSafraStep A (T k).raw (w k) (X (k + 1))).findNode ℓ = some s := by
        rw [← hTraw k, ← hk]; exact hfs
      rw [rawSafraStep_eq] at hfs'
      obtain ⟨hfl_nd, hfl_disj, _⟩ := freshLabels_spec (T k).raw
      let t₁ := (spawnAux A.accept (T k).raw (freshLabels (T k).raw)).1
      have hnd₁ : t₁.ids.Nodup :=
        ((spawnAux_spec A.accept).1 (T k).raw (freshLabels (T k).raw)).choose_spec.2.2.2.2.2
          (T k).valid.nodup hfl_nd (fun x hx hmem => hfl_disj x hmem hx)
      let t₂ := applyStep A (w k) (X (k + 1)) t₁
      have hnd₂ : t₂.ids.Nodup := by rw [applyStep_ids]; exact hnd₁
      let t₃ := dedupAux t₂ (X (k + 1))
      have hnd₃ : t₃.ids.Nodup := by rw [(dedupAux_spec t₂ (X (k + 1))).1]; exact hnd₂
      have hnd₄ : (pruneEmpty t₃).ids.Nodup := hnd₃.sublist (pruneEmpty_spec t₃).2.2.1
      obtain ⟨hne, hch⟩ := markGreen_findNode_green hnd₄ hfs' hsg
      exact ⟨hsg, hne, hch⟩
    -- Define `S m := (nodeAt (t m) _).rootStates` and `Edge m q q'` (run segment visiting `F`).
    let S : ℕ → Finset Q :=
      fun m => (nodeAt (t m) (le_trans (le_max_left _ _) (ht_ge m))).rootStates
    let Edge (m : ℕ) (q q' : Q) : Prop :=
      ∃ seg : Fin (t (m + 1) - t m + 1) → Q,
        seg 0 = q ∧ seg (Fin.last _) = q' ∧
        (∀ j : Fin (t (m + 1) - t m), seg j.succ ∈ A.step (seg j.castSucc) (w (t m + j.val))) ∧
        (∀ j : Fin (t (m + 1) - t m + 1), seg j ∈ X (t m + j.val)) ∧
        (∃ j : Fin (t (m + 1) - t m), seg j.castSucc ∈ A.accept)
    -- Prove predecessor property `∀ m, ∀ q' ∈ S (m + 1), ∃ q ∈ S m, Edge m q q'`.
    have hpred : ∀ m q', q' ∈ S (m + 1) → ∃ q ∈ S m, Edge m q q' := by
      intro m q' hq'
      have htmN : t m ≥ N := le_trans (le_max_left _ _) (ht_ge m)
      have hlt : t m < t (m + 1) := ht_strict m
      -- (A) Reachability inside `nodeAt (t m + d)` without `F` requirement.
      have hreach : ∀ d, ∀ q ∈ (nodeAt (t m + d) (by omega)).rootStates,
          ∃ seg : Fin (d + 1) → Q,
            seg 0 ∈ S m ∧ seg (Fin.last d) = q ∧
            (∀ j : Fin d, seg j.succ ∈ A.step (seg j.castSucc) (w (t m + j.val))) ∧
            (∀ j : Fin (d + 1), seg j ∈ X (t m + j.val)) := by
        intro d
        induction d with
        | zero =>
          intro q hq
          have hqX : q ∈ X (t m) :=
            findNode_rootStates_subset_of_isValid (T (t m)).valid (hnodeAt (t m) htmN) hq
          exact ⟨fun _ => q, hq, rfl, fun j => j.elim0,
            fun j => by simpa [Fin.eq_zero j] using hqX⟩
        | succ d ih =>
          intro q hq
          have htr := (rawSafraStep_node_track A (T (t m + d)).valid (w (t m + d))
            (hnodeAt (t m + d) (by omega))
            (by rw [← hTraw (t m + d)]; exact hnodeAt (t m + (d + 1)) (by omega))).1
          obtain ⟨p, hp, hst⟩ := mem_stepFinset_iff.1 (Finset.mem_inter.1 (htr hq)).1
          obtain ⟨seg, hseg0, hseglast, hsegstep, hsegX⟩ := ih p hp
          have hqX : q ∈ X (t m + (d + 1)) :=
            findNode_rootStates_subset_of_isValid (T (t m + (d + 1))).valid
              (hnodeAt (t m + (d + 1)) (by omega)) hq
          refine ⟨Fin.snoc seg q, by simpa using hseg0, by simp, fun j => ?_,
            fun j => ?_⟩
          · by_cases hj : j.val < d
            · have hc : j.castSucc = (⟨j.val, hj⟩ : Fin d).castSucc.castSucc := Fin.ext rfl
              have hs : j.succ = (⟨j.val + 1, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
              rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsegstep ⟨j.val, hj⟩
            · have hj' : j.val = d := by omega
              have hc : j.castSucc = (Fin.last d).castSucc := Fin.ext (by simp [hj'])
              have hs : j.succ = Fin.last (d + 1) := Fin.ext (by simp [hj'])
              rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last, hseglast, hj']; exact hst
          · by_cases hj : j.val ≤ d
            · have hc : j = (⟨j.val, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
              rw [hc, Fin.snoc_castSucc]; exact hsegX ⟨j.val, by omega⟩
            · have hl : j = Fin.last (d + 1) := Fin.ext (by simp; omega)
              rw [hl, Fin.snoc_last, Fin.val_last]; exact hqX
      -- (B) Every child of `nodeAt (t m + d)` only contains `Good(t m, t m + d)` states!
      have hgood : ∀ d, ∀ c ∈ (nodeAt (t m + d) (by omega)).rootChildren,
          ∀ q ∈ c.rootStates,
          ∃ seg : Fin (d + 1) → Q,
            seg 0 ∈ S m ∧ seg (Fin.last d) = q ∧
            (∀ j : Fin d, seg j.succ ∈ A.step (seg j.castSucc) (w (t m + j.val))) ∧
            (∀ j : Fin (d + 1), seg j ∈ X (t m + j.val)) ∧
            (∃ j : Fin d, seg j.castSucc ∈ A.accept) := by
        intro d
        induction d with
        | zero =>
          intro c hc
          have hnil := (htm_green_spec m).2.2
          simp only [Nat.add_zero] at hc
          rw [hnil] at hc; cases hc
        | succ d ih =>
          intro c' hc' q hq
          have htr := (rawSafraStep_node_track A (T (t m + d)).valid (w (t m + d))
            (hnodeAt (t m + d) (by omega))
            (by rw [← hTraw (t m + d)]; exact hnodeAt (t m + (d + 1)) (by omega))).2.1 c' hc'
          rcases htr with ⟨c, hc, hsub⟩ | hsub
          · have h1 := hsub hq
            obtain ⟨p, hp, hst⟩ := mem_stepFinset_iff.1 (Finset.mem_inter.1 h1).1
            obtain ⟨seg, hseg0, hseglast, hsegstep, hsegX, jF, hjF⟩ := ih c hc p hp
            have hqX : q ∈ X (t m + (d + 1)) :=
              findNode_rootStates_subset_of_isValid (T (t m + (d + 1))).valid
                (hnodeAt (t m + (d + 1)) (by omega)) (Finset.mem_inter.1 h1).2
            refine ⟨Fin.snoc seg q, by simpa using hseg0, by simp, fun j => ?_,
              fun j => ?_, ⟨jF.castSucc, by
                have : jF.castSucc.castSucc = jF.castSucc.castSucc := rfl
                simpa [Fin.snoc_castSucc] using hjF⟩⟩
            · by_cases hj : j.val < d
              · have hc0 : j.castSucc = (⟨j.val, hj⟩ : Fin d).castSucc.castSucc := Fin.ext rfl
                have hs0 : j.succ = (⟨j.val + 1, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
                rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsegstep ⟨j.val, hj⟩
              · have hj' : j.val = d := by omega
                have hc0 : j.castSucc = (Fin.last d).castSucc := Fin.ext (by simp [hj'])
                have hs0 : j.succ = Fin.last (d + 1) := Fin.ext (by simp [hj'])
                rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_last, hseglast, hj']; exact hst
            · by_cases hj : j.val ≤ d
              · have hc0 : j = (⟨j.val, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
                rw [hc0, Fin.snoc_castSucc]; exact hsegX ⟨j.val, by omega⟩
              · have hl : j = Fin.last (d + 1) := Fin.ext (by simp; omega)
                rw [hl, Fin.snoc_last, Fin.val_last]; exact hqX
          · have h1 := hsub hq
            obtain ⟨p, hpF, hst⟩ := mem_stepFinset_iff.1 (Finset.mem_inter.1 h1).1
            obtain ⟨hp, hpAcc⟩ := Finset.mem_filter.1 hpF
            obtain ⟨seg, hseg0, hseglast, hsegstep, hsegX⟩ := hreach d p hp
            have hqX : q ∈ X (t m + (d + 1)) :=
              findNode_rootStates_subset_of_isValid (T (t m + (d + 1))).valid
                (hnodeAt (t m + (d + 1)) (by omega)) (Finset.mem_inter.1 h1).2
            refine ⟨Fin.snoc seg q, by simpa using hseg0, by simp, fun j => ?_,
              fun j => ?_, ⟨Fin.last d, by rw [Fin.snoc_castSucc, hseglast]; exact hpAcc⟩⟩
            · by_cases hj : j.val < d
              · have hc0 : j.castSucc = (⟨j.val, hj⟩ : Fin d).castSucc.castSucc := Fin.ext rfl
                have hs0 : j.succ = (⟨j.val + 1, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
                rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsegstep ⟨j.val, hj⟩
              · have hj' : j.val = d := by omega
                have hc0 : j.castSucc = (Fin.last d).castSucc := Fin.ext (by simp [hj'])
                have hs0 : j.succ = Fin.last (d + 1) := Fin.ext (by simp [hj'])
                rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_last, hseglast, hj']; exact hst
            · by_cases hj : j.val ≤ d
              · have hc0 : j = (⟨j.val, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
                rw [hc0, Fin.snoc_castSucc]; exact hsegX ⟨j.val, by omega⟩
              · have hl : j = Fin.last (d + 1) := Fin.ext (by simp; omega)
                rw [hl, Fin.snoc_last, Fin.val_last]; exact hqX
      -- Now apply Property 3 (Green condition) at `t (m + 1) = t m + (d + 1)`.
      set d := t (m + 1) - t m - 1
      have hd_eq : t m + (d + 1) = t (m + 1) := by omega
      have hlen_eq : d + 1 = t (m + 1) - t m := by omega
      have htr := (rawSafraStep_node_track A (T (t m + d)).valid (w (t m + d))
        (hnodeAt (t m + d) (by omega))
        (by rw [← hTraw (t m + d)]; exact hnodeAt (t m + (d + 1)) (by omega))).2.2.1
      have hnode_eq : nodeAt (t m + (d + 1)) (by omega) =
          nodeAt (t (m + 1)) (le_trans (le_max_left _ _) (ht_ge (m + 1))) := by
        have ha := hnodeAt (t m + (d + 1)) (by omega)
        have hb := hnodeAt (t (m + 1)) (le_trans (le_max_left _ _) (ht_ge (m + 1)))
        have hEq : (T (t m + (d + 1))).raw.findNode ℓ = (T (t (m + 1))).raw.findNode ℓ := by
          rw [hd_eq]
        rw [ha, hb] at hEq
        exact Option.some.inj hEq
      have hgr : (nodeAt (t m + (d + 1)) (by omega)).rootGreen = true := by
        rw [hnode_eq]; exact (htm_green_spec (m + 1)).1
      have hq'_at : q' ∈ (nodeAt (t m + (d + 1)) (by omega)).rootStates := by
        rw [hnode_eq]; exact hq'
      obtain ⟨p, hpU, hst⟩ := mem_stepFinset_iff.1 ((htr hgr).2.2 hq'_at)
      have hq'X : q' ∈ X (t m + (d + 1)) :=
        findNode_rootStates_subset_of_isValid (T (t m + (d + 1))).valid
          (hnodeAt (t m + (d + 1)) (by omega)) hq'_at
      have hseg_ex : ∃ seg : Fin (d + 1 + 1) → Q,
          seg 0 ∈ S m ∧ seg (Fin.last (d + 1)) = q' ∧
          (∀ j : Fin (d + 1), seg j.succ ∈ A.step (seg j.castSucc) (w (t m + j.val))) ∧
          (∀ j : Fin (d + 1 + 1), seg j ∈ X (t m + j.val)) ∧
          (∃ j : Fin (d + 1), seg j.castSucc ∈ A.accept) := by
        rcases Finset.mem_union.1 hpU with hpCh | hpF
        · obtain ⟨c, hc, hpc⟩ := mem_unionStates.1 hpCh
          obtain ⟨seg, hseg0, hseglast, hsegstep, hsegX, jF, hjF⟩ := hgood d c hc p hpc
          refine ⟨Fin.snoc seg q', by simpa using hseg0, by simp, fun j => ?_,
            fun j => ?_, ⟨jF.castSucc, by simpa [Fin.snoc_castSucc] using hjF⟩⟩
          · by_cases hj : j.val < d
            · have hc0 : j.castSucc = (⟨j.val, hj⟩ : Fin d).castSucc.castSucc := Fin.ext rfl
              have hs0 : j.succ = (⟨j.val + 1, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
              rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsegstep ⟨j.val, hj⟩
            · have hj' : j.val = d := by omega
              have hc0 : j.castSucc = (Fin.last d).castSucc := Fin.ext (by simp [hj'])
              have hs0 : j.succ = Fin.last (d + 1) := Fin.ext (by simp [hj'])
              rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_last, hseglast, hj']; exact hst
          · by_cases hj : j.val ≤ d
            · have hc0 : j = (⟨j.val, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
              rw [hc0, Fin.snoc_castSucc]; exact hsegX ⟨j.val, by omega⟩
            · have hl : j = Fin.last (d + 1) := Fin.ext (by simp; omega)
              rw [hl, Fin.snoc_last, Fin.val_last]; exact hq'X
        · obtain ⟨hp, hpAcc⟩ := Finset.mem_filter.1 hpF
          obtain ⟨seg, hseg0, hseglast, hsegstep, hsegX⟩ := hreach d p hp
          refine ⟨Fin.snoc seg q', by simpa using hseg0, by simp, fun j => ?_,
            fun j => ?_, ⟨Fin.last d, by rw [Fin.snoc_castSucc, hseglast]; exact hpAcc⟩⟩
          · by_cases hj : j.val < d
            · have hc0 : j.castSucc = (⟨j.val, hj⟩ : Fin d).castSucc.castSucc := Fin.ext rfl
              have hs0 : j.succ = (⟨j.val + 1, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
              rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsegstep ⟨j.val, hj⟩
            · have hj' : j.val = d := by omega
              have hc0 : j.castSucc = (Fin.last d).castSucc := Fin.ext (by simp [hj'])
              have hs0 : j.succ = Fin.last (d + 1) := Fin.ext (by simp [hj'])
              rw [hc0, hs0, Fin.snoc_castSucc, Fin.snoc_last, hseglast, hj']; exact hst
          · by_cases hj : j.val ≤ d
            · have hc0 : j = (⟨j.val, by omega⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
              rw [hc0, Fin.snoc_castSucc]; exact hsegX ⟨j.val, by omega⟩
            · have hl : j = Fin.last (d + 1) := Fin.ext (by simp; omega)
              rw [hl, Fin.snoc_last, Fin.val_last]; exact hq'X
      obtain ⟨seg, hseg0, hseglast, hsegstep, hsegX, jF, hjF⟩ := hseg_ex
      refine ⟨seg 0, hseg0, fun i => seg ⟨i.val, by omega⟩, rfl, ?_,
        fun j => hsegstep ⟨j.val, by omega⟩,
        fun j => hsegX ⟨j.val, by omega⟩, ⟨⟨jF.val, by omega⟩, hjF⟩⟩
      dsimp only
      have hlast : (⟨(Fin.last (t (m + 1) - t m)).val, by omega⟩ : Fin (d + 1 + 1)) =
          Fin.last (d + 1) := Fin.ext (by simp; omega)
      rw [hlast]; exact hseglast
    -- Apply König's lemma to stitch all segments together!
    obtain ⟨nodes, hnodes_mem, hnodes_edge⟩ :=
      konig_blocks S Edge (fun m => (htm_green_spec m).2.1) hpred
    have hnode0_X : nodes 0 ∈ X (t 0) :=
      findNode_rootStates_subset_of_isValid (T (t 0)).valid
        (hnodeAt (t 0) (le_trans (le_max_left _ _) (ht_ge 0))) (hnodes_mem 0)
    obtain ⟨pref, hpref0, hprefLast, hprefStep, hprefX⟩ :=
      prefix_run_in_slice A w X hX0 hXstep (t 0) hnode0_X
    -- Strictly increasing `t`: `m ≤ t m`, so `∀ i, ∃ m, i < t (m + 1)`.
    have ht_ge_id : ∀ m, m ≤ t m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih => have := ht_strict m; omega
    have hblock_ex : ∀ i, ∃ m, i < t (m + 1) := fun i => ⟨i, by have := ht_ge_id (i + 1); omega⟩
    let blk (i : ℕ) : ℕ := Nat.find (hblock_ex i)
    have hblk_lt : ∀ i, i < t (blk i + 1) := fun i => Nat.find_spec (hblock_ex i)
    have hblk_ge : ∀ i, t 0 ≤ i → t (blk i) ≤ i := by
      intro i hi
      cases hb : blk i with
      | zero => exact hi
      | succ m =>
        have hmin := Nat.find_min (hblock_ex i) (show m < blk i by omega)
        omega
    have hblk_eq : ∀ m i, t m ≤ i → i < t (m + 1) → blk i = m := by
      intro m i h1 h2
      have hle : blk i ≤ m := Nat.find_min' (hblock_ex i) h2
      by_contra hne
      have hlt' : blk i + 1 ≤ m := by omega
      have hmono : ∀ a b, a ≤ b → t a ≤ t b := by
        intro a b hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (ih (by omega)) (ht_strict (a + k)).le
      have := hmono (blk i + 1) m hlt'
      have := hblk_lt i
      omega
    let segOf (m : ℕ) := (hnodes_edge m).choose
    have hseg0 : ∀ m, segOf m 0 = nodes m := fun m => (hnodes_edge m).choose_spec.1
    have hsegLast : ∀ m, segOf m (Fin.last _) = nodes (m + 1) :=
      fun m => (hnodes_edge m).choose_spec.2.1
    have hsegStep : ∀ m (j : Fin (t (m + 1) - t m)),
        segOf m j.succ ∈ A.step (segOf m j.castSucc) (w (t m + j.val)) :=
      fun m => (hnodes_edge m).choose_spec.2.2.1
    have hsegX : ∀ m (j : Fin (t (m + 1) - t m + 1)), segOf m j ∈ X (t m + j.val) :=
      fun m => (hnodes_edge m).choose_spec.2.2.2.1
    have hsegF : ∀ m, ∃ j : Fin (t (m + 1) - t m), segOf m j.castSucc ∈ A.accept :=
      fun m => (hnodes_edge m).choose_spec.2.2.2.2
    let ρfn : ℕ → Q := fun i =>
      if h : i < t 0 then pref ⟨i, by omega⟩
      else segOf (blk i) ⟨i - t (blk i), by have := hblk_lt i; omega⟩
    have hρ_at_seg : ∀ m (j : Fin (t (m + 1) - t m)), ρfn (t m + j.val) = segOf m j.castSucc := by
      intro m j
      have htm_ge : t 0 ≤ t m := by
        have hmono : ∀ a, t 0 ≤ t a := by
          intro a
          induction a with
          | zero => exact le_rfl
          | succ a ih => exact le_trans ih (ht_strict a).le
        exact hmono m
      have hnot : ¬ (t m + j.val < t 0) := by omega
      have hbe : blk (t m + j.val) = m := hblk_eq m (t m + j.val) (by omega) (by omega)
      dsimp only [ρfn]; simp only [hnot, ↓reduceDIte]
      have h1 : ∀ m' (hm' : m' = m) (h : t m + j.val - t m' < t (m' + 1) - t m' + 1),
          segOf m' ⟨t m + j.val - t m', h⟩ = segOf m j.castSucc := by
        rintro _ rfl h; congr 1; exact Fin.ext (by simp)
      exact h1 (blk (t m + j.val)) hbe _
    have hρ_at_t : ∀ m, ρfn (t m) = nodes m := fun m => by
      have h := hρ_at_seg m ⟨0, by have := ht_strict m; omega⟩
      simpa [hseg0 m] using h
    refine ⟨⟨ρfn⟩, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩, fun i => ?_, buchiCond_iff.2 ?_⟩
    · change ρfn 0 = A.start
      have ht0 : 0 < t 0 := by have := le_trans (le_max_right _ _) (ht_ge 0); omega
      simp [ρfn, ht0, hpref0]
    · change ρfn (i + 1) ∈ A.step (ρfn i) (w i)
      rcases lt_or_ge (i + 1) (t 0) with hi1 | hi1_ge
      · have hi0 : i < t 0 := by omega
        simp only [ρfn, hi1, hi0, ↓reduceDIte]
        exact hprefStep ⟨i, hi0⟩
      · rcases lt_or_ge i (t 0) with hi0 | hge0
        · have hieq : i + 1 = t 0 := by omega
          rw [hieq, hρ_at_t 0]
          simp only [ρfn, hi0, ↓reduceDIte]
          have hst := hprefStep ⟨i, hi0⟩
          have hl : (⟨i, hi0⟩ : Fin (t 0)).succ = Fin.last (t 0) := Fin.ext (by simp [hieq])
          rw [hl, hprefLast] at hst
          exact hst
        · set m := blk i
          have h1 : t m ≤ i := hblk_ge i hge0
          have h2 : i < t (m + 1) := hblk_lt i
          have hcur : ρfn i = segOf m ⟨i - t m, by omega⟩ := by
            have h := hρ_at_seg m ⟨i - t m, by omega⟩
            rw [show t m + (i - t m) = i by omega] at h
            exact h
          have hst := hsegStep m ⟨i - t m, by omega⟩
          rw [show t m + (i - t m) = i by omega] at hst
          rcases lt_or_ge (i + 1) (t (m + 1)) with hlast | hlast_ge
          · have hnext : ρfn (i + 1) = segOf m ⟨i - t m + 1, by omega⟩ := by
              have h := hρ_at_seg m ⟨i - t m + 1, by omega⟩
              rw [show t m + (i - t m + 1) = i + 1 by omega] at h
              exact h
            rw [hcur, hnext]; exact hst
          · have hnext_eq : i + 1 = t (m + 1) := by omega
            have hnext : ρfn (i + 1) = nodes (m + 1) := by rw [hnext_eq, hρ_at_t (m + 1)]
            rw [hcur, hnext, ← hsegLast m]
            have hfl : (⟨i - t m, by omega⟩ : Fin (t (m + 1) - t m)).succ = Fin.last _ :=
              Fin.ext (by simp; omega)
            rw [← hfl]; exact hst
    · change ρfn i ∈ X i
      rcases lt_or_ge i (t 0) with hi | hge0
      · simp only [ρfn, hi, ↓reduceDIte]; exact hprefX ⟨i, by omega⟩
      · set m := blk i
        have h1 : t m ≤ i := hblk_ge i hge0
        have h2 : i < t (m + 1) := hblk_lt i
        have hcur := hρ_at_seg m ⟨i - t m, by omega⟩
        rw [show t m + (i - t m) = i by omega] at hcur
        rw [hcur]
        have hx := hsegX m (⟨i - t m, by omega⟩ : Fin (t (m + 1) - t m)).castSucc
        simpa [show t m + (i - t m) = i by omega] using hx
    · rw [Filter.frequently_atTop]
      intro a
      obtain ⟨jF, hjF⟩ := hsegF a
      refine ⟨t a + jF.val, le_trans (ht_ge_id a) (by omega), ?_⟩
      change ρfn (t a + jF.val) ∈ A.accept
      rw [hρ_at_seg a jF]; exact hjF
  · -- Direction 2 (`∃ Büchi run inside X → safraRabinCond`).
    rintro ⟨ρ, hρ, hρX, hρAcc⟩
    by_contra hno
    push Not at hno
    have hρ' := PointedNA.isRunInf_iff.1 hρ
    rw [buchiCond_iff, Filter.frequently_atTop] at hρAcc
    -- By induction on `d : ℕ`, construct a stabilized node at depth `d` carrying `ρ i`.
    have hdescent : ∀ d : ℕ, ∃ (N : ℕ) (ℓ : Fin (2 * Fintype.card Q)),
        ∀ i ≥ N, HasDepth (T i).raw ℓ d ∧
          ∃ s, (T i).raw.findNode ℓ = some s ∧ ρ i ∈ s.rootStates := by
      intro d
      induction d with
      | zero =>
        refine ⟨0, (T 0).raw.rootId, fun i _ => ?_⟩
        have hrid := hTrootId i
        cases hraw : (T i).raw with
        | node rid rS rg rcs =>
          rw [hraw, rootId_node] at hrid
          refine ⟨(hasDepth_node_zero rid rS rg rcs _).2 hrid, (T i).raw, ?_, hρX i⟩
          rw [hraw, findNode_node, ite_eq_left_iff.2 (fun h => absurd hrid h)]
      | succ d ih =>
        obtain ⟨N, ℓ, hℓ⟩ := ih
        have hpres : ∀ᶠ i in atTop, ℓ ∈ (T i).raw.ids :=
          Filter.eventually_atTop.2 ⟨N, fun i hi => by
            obtain ⟨_, s, hfs, _⟩ := hℓ i hi
            exact (findNode_isSome_iff (T i).raw ℓ).1 (by simp [hfs])⟩
        have hnotGreen := hno ℓ
        have hfg : ¬ (∃ᶠ i in atTop, ∃ s, (T i).raw.findNode ℓ = some s ∧ s.rootGreen = true) :=
          fun hg => hnotGreen hg (hpres.mono fun _ h h' => h' h)
        rw [Filter.not_frequently, Filter.eventually_atTop] at hfg
        obtain ⟨M0, hM0⟩ := hfg
        let M := max N M0
        obtain ⟨t₀, ht₀, hρF⟩ := hρAcc M
        -- At `t₀ → t₀ + 1`, `ℓ` is not Green at `t₀ + 1`, so `ρ (t₀ + 1)` enters a child of `ℓ`!
        obtain ⟨_, s₀, hfs₀, hρs₀⟩ := hℓ t₀ (by omega)
        obtain ⟨_, s₁, hfs₁, hρs₁⟩ := hℓ (t₀ + 1) (by omega)
        have hs₁_ng : s₁.rootGreen = false := by
          cases h : s₁.rootGreen
          · rfl
          · exact False.elim (hM0 (t₀ + 1) (by omega) ⟨s₁, hfs₁, h⟩)
        have htr₀ := (rawSafraStep_node_track A (T t₀).valid (w t₀) hfs₀
          (by rw [← hTraw t₀]; exact hfs₁)).2.2.2.1 hs₁_ng
        obtain ⟨c₁, hc₁, hρc₁⟩ := htr₀.1 (ρ t₀) hρs₀ hρF (ρ (t₀ + 1)) hρs₁ (hρ'.2 t₀)
        -- For every `m : ℕ`, define the child index of `ρ (t₀ + 1 + m)` in `ℓ`'s children,
        -- non-increasing in `m`!
        have hex_child : ∀ m : ℕ, ∃ (s : RawSafraTree Q (Fintype.card Q)),
            (T (t₀ + 1 + m)).raw.findNode ℓ = some s ∧
            ∃ (k : ℕ) (hk : k < s.rootChildren.length), ρ (t₀ + 1 +
              m) ∈ (s.rootChildren[k]'hk).rootStates := by
          intro m
          induction m with
          | zero =>
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc₁
            exact ⟨s₁, hfs₁, k, hk, hρc₁⟩
          | succ m ihm =>
            obtain ⟨s, hfs, k, hk, hρk⟩ := ihm
            obtain ⟨_, s', hfs', hρs'⟩ := hℓ (t₀ + 1 + (m + 1)) (by omega)
            have hs'_ng : s'.rootGreen = false := by
              cases h : s'.rootGreen
              · rfl
              · exact False.elim (hM0 (t₀ + 1 + (m + 1)) (by omega) ⟨s', hfs', h⟩)
            have htr := (rawSafraStep_node_track A (T (t₀ + 1 + m)).valid (w (t₀ + 1 + m)) hfs
              (by rw [← hTraw (t₀ + 1 + m)]; exact hfs')).2.2.2.1 hs'_ng
            obtain ⟨k', hk', _, hρk', _⟩ := htr.2 k hk (ρ (t₀ + 1 + m)) hρk (ρ (t₀ + 1 + (m + 1)))
              hρs' (hρ'.2 (t₀ + 1 + m))
            exact ⟨s', hfs', k', hk', hρk'⟩
        -- Because siblings are pairwise disjoint, the child index `idx m` is unique!
        have huniq_child : ∀ m s (hfs : (T (t₀ + 1 + m)).raw.findNode ℓ = some s)
            k₁ (hk₁ : k₁ < s.rootChildren.length) k₂ (hk₂ : k₂ < s.rootChildren.length),
            ρ (t₀ + 1 + m) ∈ (s.rootChildren[k₁]'hk₁).rootStates →
            ρ (t₀ + 1 + m) ∈ (s.rootChildren[k₂]'hk₂).rootStates → k₁ = k₂ := by
          intro m s hfs k₁ hk₁ k₂ hk₂ h1 h2
          have hpw := findNode_children_pairwise_of_isValid (T (t₀ + 1 + m)).raw
            (T (t₀ + 1 + m)).valid hfs
          by_contra hne
          rw [List.pairwise_iff_getElem] at hpw
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.disjoint_left.1 (hpw k₁ k₂ hk₁ hk₂ hlt) h1 h2
          · exact Finset.disjoint_left.1 (hpw k₂ k₁ hk₂ hk₁ hgt) h2 h1
        let idx (m : ℕ) : ℕ := (hex_child m).choose_spec.2.choose
        -- `idx` is non-increasing, and strictly drops whenever the child's `rootId` changes!
        have hidx_step : ∀ m,
            idx (m + 1) ≤ idx m ∧
            ∀ s (hfs : (T (t₀ + 1 + m)).raw.findNode ℓ = some s)
              s' (hfs' : (T (t₀ + 1 + (m + 1))).raw.findNode ℓ = some s')
              (hk : idx m < s.rootChildren.length) (hk' : idx (m + 1) < s'.rootChildren.length),
              (s'.rootChildren[idx (m + 1)]'hk').rootId ≠ (s.rootChildren[idx m]'hk).rootId →
              idx (m + 1) < idx m := by
          intro m
          obtain ⟨s, hfs, hk, hρk⟩ : ∃ s, (T (t₀ + 1 + m)).raw.findNode ℓ = some s ∧
              ∃ hk : idx m < s.rootChildren.length, ρ (t₀ + 1 +
                m) ∈ (s.rootChildren[idx m]'hk).rootStates := by
            refine ⟨(hex_child m).choose, (hex_child m).choose_spec.1,
              (hex_child m).choose_spec.2.choose_spec⟩
          obtain ⟨s', hfs', hk', hρk'⟩ : ∃ s', (T (t₀ + 1 + (m + 1))).raw.findNode ℓ = some s' ∧
              ∃ hk' : idx (m + 1) < s'.rootChildren.length,
                ρ (t₀ + 1 + (m + 1)) ∈ (s'.rootChildren[idx (m + 1)]'hk').rootStates := by
            refine ⟨(hex_child (m + 1)).choose, (hex_child (m + 1)).choose_spec.1,
              (hex_child (m + 1)).choose_spec.2.choose_spec⟩
          have hs'_ng : s'.rootGreen = false := by
            cases h : s'.rootGreen
            · rfl
            · exact False.elim (hM0 (t₀ + 1 + (m + 1)) (by omega) ⟨s', hfs', h⟩)
          have hρs' : ρ (t₀ + 1 + (m + 1)) ∈ s'.rootStates := by
            obtain ⟨_, s'', hfs'', hρ''⟩ := hℓ (t₀ + 1 + (m + 1)) (by omega)
            rw [hfs'] at hfs''; cases hfs''; exact hρ''
          have htr := (rawSafraStep_node_track A (T (t₀ + 1 + m)).valid (w (t₀ + 1 + m)) hfs
            (by rw [← hTraw (t₀ + 1 + m)]; exact hfs')).2.2.2.1 hs'_ng
          obtain ⟨k'', hk'', hle, hρk'', hdrop⟩ :=
            htr.2 (idx m) hk (ρ (t₀ + 1 + m)) hρk (ρ (t₀ + 1 + (m + 1))) hρs' (hρ'.2 (t₀ + 1 + m))
          have hk''_eq : k'' = idx (m + 1) :=
            huniq_child (m + 1) s' hfs' k'' hk'' (idx (m + 1)) hk' hρk'' hρk'
          subst hk''_eq
          refine ⟨hle, fun s₁ hfs₁ s₁' hfs₁' hk₁ hk₁' hne => ?_⟩
          have hsEq : s₁ = s := by rw [hfs] at hfs₁; cases hfs₁; rfl
          have hs'Eq : s₁' = s' := by rw [hfs'] at hfs₁'; cases hfs₁'; rfl
          subst hsEq; subst hs'Eq
          exact hdrop hne
        -- Pick `mstar` achieving the minimum value of `idx`.
        have hex_val : ∃ v, ∃ m, idx m = v := ⟨idx 0, 0, rfl⟩
        let vstar := Nat.find hex_val
        obtain ⟨mstar, hmstar⟩ := Nat.find_spec hex_val
        have hidx_eq_min : ∀ r : ℕ, idx (mstar + r) = vstar := by
          intro r
          induction r with
          | zero => simpa using hmstar
          | succ r ih =>
            have hle : idx (mstar + (r + 1)) ≤ vstar := ih ▸ (hidx_step (mstar + r)).1
            have hge : vstar ≤ idx (mstar + (r + 1)) := Nat.find_min' hex_val ⟨mstar + (r + 1), rfl⟩
            omega
        -- Fix `ℓ'` to be the `rootId` of that stabilized child at `mstar`!
        let sstar := (hex_child mstar).choose
        have hfsstar : (T (t₀ + 1 + mstar)).raw.findNode ℓ = some sstar :=
          (hex_child mstar).choose_spec.1
        have hkstar : idx mstar < sstar.rootChildren.length :=
          (hex_child mstar).choose_spec.2.choose_spec.1
        let ℓ' : Fin (2 * Fintype.card Q) := (sstar.rootChildren[idx mstar]'hkstar).rootId
        have hstab : ∀ r : ℕ,
            ∃ s, (T (t₀ + 1 + (mstar + r))).raw.findNode ℓ = some s ∧
              ∃ hk : idx (mstar + r) < s.rootChildren.length,
                (s.rootChildren[idx (mstar + r)]'hk).rootId = ℓ' ∧
                ρ (t₀ + 1 + (mstar + r)) ∈ (s.rootChildren[idx (mstar + r)]'hk).rootStates := by
          intro r
          induction r with
          | zero =>
            exact ⟨sstar, hfsstar, hkstar, rfl, (hex_child mstar).choose_spec.2.choose_spec.2⟩
          | succ r ihr =>
            obtain ⟨s, hfs, hk, hid, _⟩ := ihr
            let s' := (hex_child (mstar + (r + 1))).choose
            have hfs' : (T (t₀ + 1 + (mstar + (r + 1)))).raw.findNode ℓ = some s' :=
              (hex_child (mstar + (r + 1))).choose_spec.1
            have hk' : idx (mstar + (r + 1)) < s'.rootChildren.length :=
              (hex_child (mstar + (r + 1))).choose_spec.2.choose_spec.1
            have hρk' := (hex_child (mstar + (r + 1))).choose_spec.2.choose_spec.2
            have hid' : (s'.rootChildren[idx (mstar + (r + 1))]'hk').rootId = ℓ' := by
              rw [← hid]
              by_contra hne
              have hlt := (hidx_step (mstar + r)).2 s hfs s' hfs' hk hk' hne
              rw [Nat.add_assoc] at hlt
              have h1 := hidx_eq_min r; have h2 := hidx_eq_min (r + 1)
              omega
            exact ⟨s', hfs', hk', hid', hρk'⟩
        refine ⟨t₀ + 1 + mstar, ℓ', fun i hi => ?_⟩
        set r := i - (t₀ + 1 + mstar)
        have hi_eq : t₀ + 1 + (mstar + r) = i := by omega
        obtain ⟨s, hfs, hk, hid, hρk⟩ := hstab r
        rw [hi_eq] at hfs hρk
        let c := s.rootChildren[idx (mstar + r)]'hk
        have hc_mem : c ∈ s.rootChildren := List.getElem_mem _
        have hdepth_ℓ : HasDepth (T i).raw ℓ d := (hℓ i (by omega)).1
        have hdepth_ℓ' : HasDepth (T i).raw ℓ' (d + 1) :=
          hid ▸ hasDepth_of_child (T i).valid.nodup hdepth_ℓ hfs hc_mem
        have hfc : (T i).raw.findNode ℓ' = some c := by
          cases hs_def : s with
          | node sid sS sg scs =>
            have hc_mem' : c ∈ scs := by simpa [hs_def, rootChildren_node] using hc_mem
            have hfs' : (T i).raw.findNode ℓ = some (.node sid sS sg scs) := hs_def ▸ hfs
            exact hid ▸ findNode_trans (T i).valid.nodup hfs'
              (findNode_of_child (findNode_sub_nodup (T i).valid.nodup hfs') hc_mem'
                (findNode_self c))
        exact ⟨hdepth_ℓ', c, hfc, hρk⟩
    -- Instantiate `hdescent` at `d = Fintype.card Q` to contradict `nodeCount ≤ Fintype.card Q`!
    obtain ⟨N, ℓ, hℓ⟩ := hdescent (Fintype.card Q)
    have h1 := hasDepth_le_nodeCount (hℓ N le_rfl).1
    have h2 := (T N).valid.nodeCount_le_card (Fintype.card_pos_iff.2 ⟨A.start⟩)
    omega

/-- **Theorem `thm:Safra` (`arXiv:1811.00483`, Section 8.1, `main.tex:1872`)**:
the deterministic Rabin automaton `safraDRA A` constructed via Safra's construction accepts the
exact same $\omega$-language as the NBA `A`. -/
theorem omegaLanguage_safraDRA {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) :
    (safraDRA A).omegaLanguage (safraRabinCond Q (Fintype.card Q)) =
      A.toPointedNA.omegaLanguage (buchiCond A.accept) := by
  classical
  ext w
  change w ∈ (safraDRA A).omegaLanguage (safraRabinCond Q (Fintype.card Q)) ↔
    w ∈ A.toPointedNA.omegaLanguage (buchiCond A.accept)
  rw [PointedNA.mem_omegaLanguage_iff, PointedNA.mem_omegaLanguage_iff]
  let T : ωSequence (SafraTree Q (Fintype.card Q)) :=
    ⟨Nat.rec (safraInit A) fun i t => safraStep A t (w i)⟩
  have hTrun : (safraDRA A).IsRunInf w T :=
    PointedNA.isRunInf_iff.2 ⟨safraDRA_start A |>.symm,
      fun _ => (safraDRA_mem_step_iff A _ _ _).2 rfl⟩
  have hTuniq : ∀ ρ, (safraDRA A).IsRunInf w ρ → ρ = T := by
    intro ρ hρ
    rw [PointedNA.isRunInf_iff] at hρ
    apply ωSequence.ext
    intro i
    induction i with
    | zero => exact hρ.1.trans (safraDRA_start A)
    | succ i ih =>
      have hst : ρ (i + 1) = safraStep A (ρ i) (w i) := (safraDRA_mem_step_iff A _ _ _).1 (hρ.2 i)
      rw [hst, ih]; rfl
  have hTstep : ∀ i, ∃ (hX : (T (i + 1)).raw.rootStates ⊆
      stepFinset A.toPointedNA (T i).raw.rootStates (w i)),
      T (i + 1) = safraStepRestricted A (T i) (w i) (T (i + 1)).raw.rootStates hX := by
    intro i
    have hroot : (T (i + 1)).raw.rootStates =
      stepFinset A.toPointedNA (T i).raw.rootStates (w i) := by
      change (safraStep A (T i) (w i)).raw.rootStates = _
      rw [safraStep_eq, safraStepRestricted_raw]
      exact (rawSafraStep_isValid A (T i).valid (w i) subset_rfl).2.2
    refine ⟨hroot.subset, ?_⟩
    apply SafraTree.ext
    change (safraStep A (T i) (w i)).raw = _
    rw [safraStep_eq, safraStepRestricted_raw, safraStepRestricted_raw, hroot]
  have hfull_root : ∀ i, ∀ ρ : ωSequence Q, A.toPointedNA.IsRunInf w ρ →
      ρ i ∈ (T i).raw.rootStates := by
    intro i ρ hρ
    rw [PointedNA.isRunInf_iff] at hρ
    induction i with
    | zero =>
      change ρ 0 ∈ (safraInit A).raw.rootStates
      rw [safraInit_rootStates]; simp [hρ.1]
    | succ i ih =>
      have hroot : (T (i + 1)).raw.rootStates =
          stepFinset A.toPointedNA (T i).raw.rootStates (w i) := by
        change (safraStep A (T i) (w i)).raw.rootStates = _
        rw [safraStep_eq, safraStepRestricted_raw]
        exact (rawSafraStep_isValid A (T i).valid (w i) subset_rfl).2.2
      rw [hroot]
      exact mem_stepFinset_iff.2 ⟨ρ i, ih, hρ.2 i⟩
  constructor
  · rintro ⟨ρT, hρT, hAccT⟩
    rw [hTuniq ρT hρT] at hAccT
    obtain ⟨ρ, hρ, _, hAcc⟩ := (safra_run_accepts_iff_exists_buchi_run A w T rfl hTstep).1 hAccT
    exact ⟨ρ, hρ, hAcc⟩
  · rintro ⟨ρ, hρ, hAcc⟩
    exact ⟨T, hTrun, (safra_run_accepts_iff_exists_buchi_run A w T rfl hTstep).2
      ⟨ρ, hρ, fun i => hfull_root i ρ hρ, hAcc⟩⟩

end Papers.arxiv_1811_00483
