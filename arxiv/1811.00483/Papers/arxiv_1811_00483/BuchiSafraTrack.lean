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

public import Papers.arxiv_1811_00483.BuchiSafra

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Single-Step Node Tracking for Safra Trees (Section 8.1)

This module proves the generalized run-DAG slice correctness of Safra's construction
(`safra_run_accepts_iff_exists_buchi_run`) and deduces **Theorem `thm:Safra`**
(`arXiv:1811.00483`, Section 8.1, `main.tex:1872`): the deterministic Rabin automaton
`safraDRA A` accepts the same $\omega$-language as the NBA `A`.

## Main results

* `safra_run_accepts_iff_exists_buchi_run`: for any valid run-DAG slice `X : ℕ → Finset Q`,
  the induced Safra-tree run satisfies `safraRabinCond` iff `A` has a Büchi-accepting run
  inside `X`.
* `omegaLanguage_safraDRA`: **Theorem `thm:Safra`** (`main.tex:1872`),
  `L(safraDRA A) = L(A)`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib RawSafraTree

universe u v

/-! ### Part 1: Node Depth, Lookup, and Stage-by-Stage Tracking Through Steps (i)–(vi) -/

/-- Exact depth of label `ℓ` in a raw Safra tree (`0` at the root). -/
def HasDepth {Q : Type u} {n : ℕ} : RawSafraTree Q n → Fin (2 * n) → ℕ → Prop
  | .node id _ _ _, ℓ, 0 => id = ℓ
  | .node id _ _ cs, ℓ, d + 1 => id ≠ ℓ ∧ ∃ c ∈ cs, HasDepth c ℓ d

theorem hasDepth_node_zero {Q : Type u} {n : ℕ} (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) (ℓ : Fin (2 * n)) :
    HasDepth (.node id S g cs) ℓ 0 ↔ id = ℓ := by rw [HasDepth]

theorem hasDepth_node_succ {Q : Type u} {n : ℕ} (id : Fin (2 * n)) (S : Finset Q) (g : Bool)
    (cs : List (RawSafraTree Q n)) (ℓ : Fin (2 * n)) (d : ℕ) :
    HasDepth (.node id S g cs) ℓ (d + 1) ↔ id ≠ ℓ ∧ ∃ c ∈ cs, HasDepth c ℓ d := by rw [HasDepth]

theorem hasDepth_le_nodeCount {Q : Type u} {n : ℕ} {t : RawSafraTree Q n}
    {ℓ : Fin (2 * n)} {d : ℕ} (hd : HasDepth t ℓ d) : d + 1 ≤ t.nodeCount := by
  induction d generalizing t with
  | zero => exact t.nodeCount_pos
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨_, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      have h1 := ih hdc
      have h2 : c.nodeCount ≤ (cs.map nodeCount).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
      rw [nodeCount_node]; omega

private theorem hasDepth_mem_ids {Q : Type u} {n : ℕ} {t : RawSafraTree Q n}
    {ℓ : Fin (2 * n)} {d : ℕ} (hd : HasDepth t ℓ d) : ℓ ∈ t.ids := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      subst hEq; simp
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨_, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      rw [ids_node]
      exact List.mem_cons_of_mem _ (mem_idsList_iff.2 ⟨c, hc, ih hdc⟩)

theorem hasDepth_of_child {Q : Type u} {n : ℕ} {t s c : RawSafraTree Q n}
    {ℓ : Fin (2 * n)} {d : ℕ} (hnd : t.ids.Nodup) (hd : HasDepth t ℓ d)
    (hf : t.findNode ℓ = some s) (hc : c ∈ s.rootChildren) :
    HasDepth t c.rootId (d + 1) := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      subst hEq
      rw [findNode_node, ite_eq_left_iff.2 (fun h => absurd rfl h)] at hf
      cases hf
      rw [rootChildren_node] at hc
      rw [ids_node, List.nodup_cons] at hnd
      have hne : id ≠ c.rootId := fun h =>
        hnd.1 (mem_idsList_iff.2 ⟨c, hc, h ▸ c.rootId_mem_ids⟩)
      exact (hasDepth_node_succ id S g cs c.rootId 0).2
        ⟨hne, c, hc, by cases c; rw [rootId_node, hasDepth_node_zero]⟩
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨hne, x, hx, hdx⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      have hnd' := hnd
      rw [ids_node, List.nodup_cons] at hnd'
      have hℓx : ℓ ∈ x.ids := hasDepth_mem_ids hdx
      have hfx : x.findNode ℓ = some s := by
        obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 ((findNode_isSome_iff x ℓ).2 hℓx)
        have h1 := findNode_of_child hnd hx hs'
        rw [hf] at h1; cases h1; exact hs'
      have hcdx : HasDepth x c.rootId (d + 1) :=
        ih (nodup_of_mem_idsList hnd'.2 hx) hdx hfx
      have hne' : id ≠ c.rootId := fun h =>
        hnd'.1 (mem_idsList_iff.2 ⟨x, hx, h ▸ hasDepth_mem_ids hcdx⟩)
      exact (hasDepth_node_succ id S g cs c.rootId (d + 1)).2 ⟨hne', x, hx, hcdx⟩

private theorem findNode_rootStates_subset_of_subtreeValid {Q : Type u} [DecidableEq Q] {n : ℕ}
    {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)} (hv : t.SubtreeValid)
    (hf : t.findNode ℓ = some s) : s.rootStates ⊆ t.rootStates := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at hf
    split_ifs at hf with hEq
    · cases hf; exact subset_rfl
    · obtain ⟨c, hc, hfc⟩ := findNodeList_mem hf
      obtain ⟨_, hssub, _, hch⟩ := subtreeValid_node_iff.1 hv
      rw [rootStates_node]
      exact (findNode_rootStates_subset_of_subtreeValid (hch c hc) hfc).trans
        ((rootStates_subset_unionStates hc).trans hssub.subset)
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem findNode_rootStates_subset_of_isValid {Q : Type u} [DecidableEq Q] {n : ℕ}
    {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)} (hv : t.IsValid)
    (hf : t.findNode ℓ = some s) : s.rootStates ⊆ t.rootStates := by
  cases t with
  | node id S g cs =>
    rw [findNode_node] at hf
    split_ifs at hf with hEq
    · cases hf; exact subset_rfl
    · obtain ⟨c, hc, hfc⟩ := findNodeList_mem hf
      obtain ⟨_, hssub, hemp, _, hch⟩ := isValid_node_iff.1 hv
      rw [rootStates_node]
      by_cases hSne : S.Nonempty
      · exact (findNode_rootStates_subset_of_subtreeValid (hch c hc) hfc).trans
          ((rootStates_subset_unionStates hc).trans (hssub hSne).subset)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        rw [hemp hSne] at hc; cases hc

/-! #### Stage 1: `spawnAux` tracking -/

private theorem spawnList_len_roots {Q : Type u} [DecidableEq Q] {n : ℕ}
    (F : Set Q) [DecidablePred (· ∈ F)] (cs : List (RawSafraTree Q n))
    (avail : List (Fin (2 * n))) :
    (spawnList F cs avail).1.length = cs.length ∧
    ∀ k (hk : k < cs.length),
      ((spawnList F cs avail).1[k]'(by
        have h : (spawnList F cs avail).1.length = cs.length := by
          clear hk; induction cs generalizing avail with
          | nil => simp [spawnList_nil]
          | cons c cs ih => simp [spawnList_cons, ih]
        omega)).rootId = (cs[k]'hk).rootId ∧
      ((spawnList F cs avail).1[k]'(by
        have h : (spawnList F cs avail).1.length = cs.length := by
          clear hk; induction cs generalizing avail with
          | nil => simp [spawnList_nil]
          | cons c cs ih => simp [spawnList_cons, ih]
        omega)).rootStates = (cs[k]'hk).rootStates := by
  induction cs generalizing avail with
  | nil => exact ⟨by simp [spawnList_nil], fun _ h => by simp at h⟩
  | cons c cs ih =>
    obtain ⟨hlen, hget⟩ := ih (spawnAux F c avail).2
    refine ⟨by simp [spawnList_cons, hlen], fun k hk => ?_⟩
    cases k with
    | zero =>
      have hs := (spawnAux_spec F).1 c avail
      obtain ⟨_, _, _, hid, hst, _, _⟩ := hs
      simpa [spawnList_cons] using ⟨hid, hst⟩
    | succ k =>
      simpa [spawnList_cons] using hget k (by simpa using hk)

private theorem findNode_spawnAux {Q : Type u} [DecidableEq Q] {n : ℕ}
    (F : Set Q) [DecidablePred (· ∈ F)] (t : RawSafraTree Q n) (avail : List (Fin (2 * n)))
    {ℓ : Fin (2 * n)} {s : RawSafraTree Q n}
    (hnd : t.ids.Nodup) (hnda : avail.Nodup) (hdisj : ∀ x ∈ t.ids, x ∉ avail)
    (hlen : t.nodeCount ≤ avail.length) (hf : t.findNode ℓ = some s) :
    ∃ s₁, (spawnAux F t avail).1.findNode ℓ = some s₁ ∧
      s₁.rootId = s.rootId ∧ s₁.rootStates = s.rootStates ∧
      ∃ (old₁ : List (RawSafraTree Q n)) (hold_len : old₁.length = s.rootChildren.length),
        (∀ k (hk : k < s.rootChildren.length),
          (old₁[k]'(by omega)).rootId = (s.rootChildren[k]'hk).rootId ∧
          (old₁[k]'(by omega)).rootStates = (s.rootChildren[k]'hk).rootStates) ∧
        (if (s.rootStates.filter (· ∈ F)).Nonempty then
          ∃ newId, newId ∉ t.ids ∧
            s₁.rootChildren = old₁ ++ [.node newId (s.rootStates.filter (· ∈ F)) false []]
        else s₁.rootChildren = old₁) := by
  match t with
  | .node id S g cs =>
    have hspec := (spawnAux_spec F).2 cs avail
    obtain ⟨p₁, hp₁, hlen₁, hmem₁, hnd₁⟩ := hspec
    have hnd_t1 : ((spawnAux F (.node id S g cs) avail).1).ids.Nodup :=
      ((spawnAux_spec F).1 (.node id S g cs) avail).choose_spec.2.2.2.2.2 hnd hnda hdisj
    rw [findNode_node] at hf
    split_ifs at hf with hEq
    · cases hf
      obtain ⟨hcs_len, hcs_get⟩ := spawnList_len_roots F cs avail
      have hrem_pos : 0 < (spawnList F cs avail).2.length := by
        have hlen_eq := congrArg List.length hp₁
        rw [List.length_append] at hlen_eq
        rw [nodeCount_node] at hlen; omega
      simp only [spawnAux_node]
      by_cases hSF : (S.filter (· ∈ F)).Nonempty
      · simp only [hSF, ↓reduceIte]
        cases hrem : (spawnList F cs avail).2 with
        | nil => simp [hrem] at hrem_pos
        | cons newId rest =>
          have hnew_in : newId ∈ avail := by
            rw [hp₁, hrem]; exact List.mem_append_right _ List.mem_cons_self
          have hnew_not : newId ∉ (node id S g cs).ids := fun h => hdisj newId h hnew_in
          refine ⟨.node id S g ((spawnList F cs avail).1 ++
              [.node newId (S.filter (· ∈ F)) false []]),
            by simp [findNode_node, hEq], by simp, by simp, (spawnList F cs avail).1,
            by simpa using hcs_len, by simpa using hcs_get,
            by simp only [rootStates_node, hSF, ↓reduceIte, rootChildren_node]; exact ⟨newId,
              hnew_not, rfl⟩⟩
      · simp only [hSF, ↓reduceIte]
        refine ⟨.node id S g (spawnList F cs avail).1, by simp [findNode_node, hEq], by simp,
          by simp, (spawnList F cs avail).1, by simpa using hcs_len, by simpa using hcs_get,
          by simp only [rootStates_node, hSF, ↓reduceIte, rootChildren_node]⟩
    · have hnd' := hnd
      rw [ids_node, List.nodup_cons] at hnd'
      obtain ⟨c, hc, hfc⟩ := findNodeList_mem hf
      -- Trace `spawnList` across `cs` to find the exact `avail_c` passed to `c`.
      have hlist : ∀ (l : List (RawSafraTree Q n)) (av : List (Fin (2 * n))),
          (idsList l).Nodup → av.Nodup → (∀ x ∈ idsList l, x ∉ av) →
          (l.map nodeCount).sum ≤ av.length →
          c ∈ l →
          ∃ c' ∈ (spawnList F l av).1, ∃ av_c : List (Fin (2 * n)),
            c' = (spawnAux F c av_c).1 ∧ av_c.Nodup ∧ (∀ x ∈ c.ids, x ∉ av_c) ∧
            c.nodeCount ≤ av_c.length ∧ (∀ y ∈ av_c, y ∈ av) := by
        intro l
        induction l with
        | nil => intro _ _ _ _ _ h; cases h
        | cons x xs ih =>
          intro av hndl hndav hdisjl hlenl hcl
          rw [idsList_cons, List.nodup_append] at hndl
          rcases List.mem_cons.1 hcl with rfl | hcxs
          · exact ⟨(spawnAux F c av).1, by simp [spawnList_cons], av, rfl, hndav,
              fun z hz => hdisjl z (by simp [hz]),
              by simp only [List.map_cons, List.sum_cons] at hlenl; omega, fun _ h => h⟩
          · obtain ⟨px, hpx, hlenpx, _, _, _, _⟩ := (spawnAux_spec F).1 x av
            have hrem_nd : (spawnAux F x av).2.Nodup := by
              rw [hpx, List.nodup_append] at hndav; exact hndav.2.1
            have hrem_sub : ∀ y ∈ (spawnAux F x av).2, y ∈ av := fun y hy => by
              rw [hpx]; exact List.mem_append_right px hy
            have hrem_disj : ∀ z ∈ idsList xs, z ∉ (spawnAux F x av).2 := fun z hz hmem =>
              hdisjl z (by simp [hz]) (hrem_sub z hmem)
            have hrem_len : (xs.map nodeCount).sum ≤ (spawnAux F x av).2.length := by
              have hlen_eq := congrArg List.length hpx
              rw [List.length_append] at hlen_eq
              simp only [List.map_cons, List.sum_cons] at hlenl; omega
            obtain ⟨c', hc', av_c, hc'eq, havnd, havdisj, havlen, havsub⟩ :=
              ih (spawnAux F x av).2 hndl.2.1 hrem_nd hrem_disj hrem_len hcxs
            exact ⟨c', by simp [spawnList_cons, hc'], av_c, hc'eq, havnd, havdisj, havlen,
              fun y hy => hrem_sub y (havsub y hy)⟩
      have hsum_le : (cs.map nodeCount).sum ≤ avail.length := by
        rw [nodeCount_node] at hlen; omega
      obtain ⟨c', hc', av_c, hc'eq, havnd, havdisj, havlen, havsub⟩ :=
        hlist cs avail hnd'.2 hnda (fun x hx => hdisj x (by simp [hx])) hsum_le hc
      obtain ⟨s₁, hfs₁, hid₁, hst₁, old₁, hold_len, hold_get, hold_ch⟩ :=
        findNode_spawnAux F c av_c (nodup_of_mem_idsList hnd'.2 hc) havnd havdisj havlen hfc
      rw [← hc'eq] at hfs₁
      have hc'_mem : c' ∈ (spawnAux F (.node id S g cs) avail).1.rootChildren := by
        simp only [spawnAux_node]
        split_ifs
        · cases (spawnList F cs avail).2 <;> simp [hc']
        · simpa using hc'
      have hf_top : (spawnAux F (.node id S g cs) avail).1.findNode ℓ = some s₁ := by
        cases hsp : (spawnAux F (.node id S g cs) avail).1 with
        | node rid rS rg rcs =>
          rw [hsp, rootChildren_node] at hc'_mem
          rw [hsp] at hnd_t1
          exact findNode_of_child hnd_t1 hc'_mem hfs₁
      refine ⟨s₁, hf_top, hid₁, hst₁, old₁, hold_len, hold_get, ?_⟩
      split_ifs at hold_ch ⊢ with hSF
      · obtain ⟨newId, hnew_not_c, hch⟩ := hold_ch
        -- `newId` came from `av_c ⊆ avail`, so `newId ∉ (node id S g cs).ids`!
        have hnew_not_t : newId ∉ (node id S g cs).ids := by
          have hmem_s1 : newId ∈ s₁.ids := by
            cases s₁ with
            | node sid sS sg scs =>
              simp only [rootChildren_node] at hch
              rw [ids_node, hch]
              exact List.mem_cons_of_mem _ (mem_idsList_iff.2
                ⟨.node newId (s.rootStates.filter (· ∈ F)) false [], by simp, by simp⟩)
          have hmem_c' : newId ∈ c'.ids := by
            have hnd_c' : c'.ids.Nodup := by
              cases hsp : (spawnAux F (.node id S g cs) avail).1 with
              | node _ _ _ rcs =>
                rw [hsp, ids_node] at hnd_t1
                rw [hsp, rootChildren_node] at hc'_mem
                exact nodup_of_mem_idsList (List.nodup_cons.1 hnd_t1).2 hc'_mem
            have h1 := (findNode_isSome_iff s₁ newId).2 hmem_s1
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h1
            exact (findNode_isSome_iff c' newId).1 (by simp [findNode_trans hnd_c' hfs₁ hu])
          rw [hc'eq] at hmem_c'
          obtain ⟨pc, hpc, _, _, _, hmem_pc, _⟩ := (spawnAux_spec F).1 c av_c
          rcases hmem_pc newId hmem_c' with h | h
          · exact absurd h hnew_not_c
          · exact fun ht =>
              hdisj newId ht (havsub newId (by rw [hpc]; exact List.mem_append_left _ h))
        exact ⟨newId, hnew_not_t, hch⟩
      · exact hold_ch
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

private theorem hasDepth_spawnAux {Q : Type u} [DecidableEq Q] {n : ℕ}
    (F : Set Q) [DecidablePred (· ∈ F)] (t : RawSafraTree Q n) (avail : List (Fin (2 * n)))
    {ℓ : Fin (2 * n)} {d : ℕ} (hd : HasDepth t ℓ d) :
    HasDepth (spawnAux F t avail).1 ℓ d := by
  induction d generalizing t avail with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      subst hEq
      have hid := ((spawnAux_spec F).1 (.node id S g cs) avail).choose_spec.2.2.1
      rw [rootId_node] at hid
      cases h : (spawnAux F (.node id S g cs) avail).1 with
      | node rid rS rg rcs =>
        rw [h, rootId_node] at hid
        exact (hasDepth_node_zero rid rS rg rcs id).2 hid
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨hne, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      have hlist : ∀ (l : List (RawSafraTree Q n)) (av : List (Fin (2 * n))),
          c ∈ l → ∃ av_c, (spawnAux F c av_c).1 ∈ (spawnList F l av).1 := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons x xs ihx =>
          intro av hcl
          rcases List.mem_cons.1 hcl with rfl | hcxs
          · exact ⟨av, by simp [spawnList_cons]⟩
          · obtain ⟨av_c, hav⟩ := ihx (spawnAux F x av).2 hcxs
            exact ⟨av_c, by simp [spawnList_cons, hav]⟩
      obtain ⟨av_c, hav⟩ := hlist cs avail hc
      simp only [spawnAux_node]
      split_ifs
      · cases hrem : (spawnList F cs avail).2 with
        | nil =>
          dsimp only
          exact (hasDepth_node_succ id S g _ ℓ d).2 ⟨hne, _, hav, ih _ _ hdc⟩
        | cons newId rest =>
          dsimp only
          exact (hasDepth_node_succ id S g _ ℓ d).2
            ⟨hne, _, List.mem_append_left _ hav, ih _ _ hdc⟩
      · dsimp only
        exact (hasDepth_node_succ id S g _ ℓ d).2 ⟨hne, _, hav, ih _ _ hdc⟩

/-! #### Stage 2: `applyStep` tracking -/

private theorem applyStep_rootId {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (A : FinAutomaton Q α) (a : α) (X' : Finset Q) (t : RawSafraTree Q n) :
    (applyStep A a X' t).rootId = t.rootId := by
  cases t; rw [applyStep_node, rootId_node, rootId_node]

private theorem applyStep_rootStates {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (A : FinAutomaton Q α) (a : α) (X' : Finset Q) (t : RawSafraTree Q n) :
    (applyStep A a X' t).rootStates = stepFinset A.toPointedNA t.rootStates a ∩ X' := by
  cases t; rw [applyStep_node, rootStates_node, rootStates_node]

private theorem applyStepList_eq_map {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (A : FinAutomaton Q α) (a : α) (X' : Finset Q) (cs : List (RawSafraTree Q n)) :
    applyStepList A a X' cs = cs.map (applyStep A a X') := by
  induction cs with
  | nil => exact applyStepList_nil _ _ _
  | cons c cs ih => simp [applyStepList_cons, ih]

private theorem findNode_applyStep {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (A : FinAutomaton Q α) (a : α) (X' : Finset Q) (t : RawSafraTree Q n) {ℓ : Fin (2 * n)}
    {s : RawSafraTree Q n} (hf : t.findNode ℓ = some s) :
    (applyStep A a X' t).findNode ℓ = some (applyStep A a X' s) := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at hf
    simp only [applyStep_node, findNode_node]
    split_ifs at hf ⊢ with hEq
    · cases hf; rw [applyStep_node]
    · have hlist : ∀ l : List (RawSafraTree Q n),
          (∀ c ∈ l, ∀ u, c.findNode ℓ = some u →
            (applyStep A a X' c).findNode ℓ = some (applyStep A a X' u)) →
          findNodeList l ℓ = some s →
          findNodeList (applyStepList A a X' l) ℓ = some (applyStep A a X' s) := by
        intro l hl hfl
        induction l with
        | nil => simp at hfl
        | cons c cs ih =>
          rw [findNodeList_cons] at hfl
          rw [applyStepList_cons, findNodeList_cons]
          cases hc : c.findNode ℓ with
          | none =>
            rw [hc] at hfl
            have hnone : (applyStep A a X' c).findNode ℓ = none := by
              rw [findNode_eq_none_iff, applyStep_ids]
              exact (findNode_eq_none_iff c ℓ).1 hc
            rw [hnone]
            exact ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hfl
          | some u =>
            rw [hc] at hfl; cases hfl
            rw [hl c List.mem_cons_self s hc]
      exact hlist cs (fun c hc u hu => findNode_applyStep A a X' c hu) hf
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

private theorem hasDepth_applyStep {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (A : FinAutomaton Q α) (a : α) (X' : Finset Q) (t : RawSafraTree Q n) {ℓ : Fin (2 * n)}
    {d : ℕ} (hd : HasDepth t ℓ d) : HasDepth (applyStep A a X' t) ℓ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      rw [applyStep_node]; exact (hasDepth_node_zero id _ g _ ℓ).2 hEq
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨hne, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      rw [applyStep_node]; exact (hasDepth_node_succ id _ g _ ℓ d).2
        ⟨hne, applyStep A a X' c, by rw [applyStepList_eq_map]; exact List.mem_map_of_mem hc,
          ih c hdc⟩

/-! #### Stage 3: `dedupAux` and `dedupList` tracking -/

private theorem dedupList_length {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) (P seen : Finset Q) :
    (dedupList cs P seen).length = cs.length := by
  induction cs generalizing seen with
  | nil => simp [dedupList_nil]
  | cons c cs ih => simp [dedupList_cons, ih]

private theorem dedupList_getElem {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) (P seen : Finset Q) (k : ℕ) (hk : k < cs.length) :
    ((dedupList cs P seen)[k]'(by rw [dedupList_length]; exact hk)).rootId = (cs[k]'hk).rootId ∧
    ((dedupList cs P seen)[k]'(by rw [dedupList_length]; exact hk)).rootStates =
      (cs[k]'hk).rootStates ∩ (P \ (seen ∪ unionStates (cs.take k))) := by
  induction cs generalizing seen k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      obtain ⟨_, hid, hst, _, _⟩ := dedupAux_spec c (P \ seen)
      simpa [dedupList_cons] using ⟨hid, hst⟩
    | succ k =>
      obtain ⟨hid, hst⟩ := ih (seen ∪ c.rootStates) k (by simpa using hk)
      refine ⟨by simpa [dedupList_cons] using hid, ?_⟩
      simpa [dedupList_cons, List.take_succ_cons, unionStates_cons, Finset.union_assoc] using hst

private theorem unionStates_dedupList {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) (P seen : Finset Q) :
    unionStates (dedupList cs P seen) = unionStates cs ∩ (P \ seen) := by
  induction cs generalizing seen with
  | nil => simp [dedupList_nil]
  | cons c cs ih =>
    obtain ⟨_, _, hst, _, _⟩ := dedupAux_spec c (P \ seen)
    simp only [dedupList_cons, unionStates_cons, hst, ih]
    ext q
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

private theorem findNode_dedupAux {Q : Type u} [DecidableEq Q] {n : ℕ}
    (t : RawSafraTree Q n) (allowed : Finset Q) {ℓ : Fin (2 * n)} {s : RawSafraTree Q n}
    (hf : t.findNode ℓ = some s) :
    ∃ al ⊆ allowed, (dedupAux t allowed).findNode ℓ = some (dedupAux s al) := by
  match t with
  | .node id S g cs =>
    rw [findNode_node] at hf
    simp only [dedupAux_node, findNode_node]
    split_ifs at hf ⊢ with hEq
    · cases hf; exact ⟨allowed, subset_rfl, by rw [dedupAux_node]⟩
    · have hlist : ∀ (l : List (RawSafraTree Q n)) (P seen : Finset Q),
          P ⊆ allowed →
          (∀ c ∈ l, ∀ al u, c.findNode ℓ = some u →
            ∃ al' ⊆ al, (dedupAux c al).findNode ℓ = some (dedupAux u al')) →
          findNodeList l ℓ = some s →
          ∃ al' ⊆ allowed, findNodeList (dedupList l P seen) ℓ = some (dedupAux s al') := by
        intro l
        induction l with
        | nil => intro _ _ _ _ h; simp at h
        | cons c cs ih =>
          intro P seen hP hl hfl
          rw [findNodeList_cons] at hfl
          rw [dedupList_cons, findNodeList_cons]
          cases hc : c.findNode ℓ with
          | none =>
            rw [hc] at hfl
            have hnone : (dedupAux c (P \ seen)).findNode ℓ = none := by
              rw [findNode_eq_none_iff, (dedupAux_spec c (P \ seen)).1]
              exact (findNode_eq_none_iff c ℓ).1 hc
            rw [hnone]
            exact ih P (seen ∪ c.rootStates) hP (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hfl
          | some u =>
            rw [hc] at hfl; cases hfl
            obtain ⟨al', hal', hfd⟩ := hl c List.mem_cons_self (P \ seen) s hc
            rw [hfd]
            exact ⟨al', hal'.trans (Finset.sdiff_subset.trans hP), rfl⟩
      exact hlist cs (S ∩ allowed) ∅ Finset.inter_subset_right
        (fun c hc al u hu => findNode_dedupAux c al hu) hf
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

private theorem hasDepth_dedupAux {Q : Type u} [DecidableEq Q] {n : ℕ}
    (t : RawSafraTree Q n) (allowed : Finset Q) {ℓ : Fin (2 * n)} {d : ℕ}
    (hd : HasDepth t ℓ d) : HasDepth (dedupAux t allowed) ℓ d := by
  induction d generalizing t allowed with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      rw [dedupAux_node]; exact (hasDepth_node_zero id _ g _ ℓ).2 hEq
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨hne, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      have hlist : ∀ (l : List (RawSafraTree Q n)) (P seen : Finset Q), c ∈ l →
          ∃ al, dedupAux c al ∈ dedupList l P seen := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons x xs ihx =>
          intro P seen hcl
          rcases List.mem_cons.1 hcl with rfl | hcxs
          · exact ⟨P \ seen, by rw [dedupList_cons]; exact List.mem_cons_self⟩
          · obtain ⟨al, hal⟩ := ihx P (seen ∪ x.rootStates) hcxs
            exact ⟨al, by rw [dedupList_cons]; exact List.mem_cons_of_mem _ hal⟩
      obtain ⟨al, hal⟩ := hlist cs (S ∩ allowed) ∅ hc
      rw [dedupAux_node]
      exact (hasDepth_node_succ id _ g _ ℓ d).2 ⟨hne, dedupAux c al, hal, ih c al hdc⟩

/-! #### Stage 4: `pruneEmpty` and `pruneList` tracking -/

private theorem pruneList_eq_map_filter {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) :
    pruneList cs = (cs.filter fun c => decide c.rootStates.Nonempty).map pruneEmpty := by
  induction cs with
  | nil => exact pruneList_nil
  | cons c cs ih =>
    simp only [pruneList_cons, List.filter_cons]
    by_cases hne : c.rootStates.Nonempty
    · simp [hne, ih]
    · simp [hne, ih]

private theorem unionStates_pruneList {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) :
    unionStates (pruneList cs) = unionStates cs := by
  induction cs with
  | nil => rw [pruneList_nil]
  | cons c cs ih =>
    simp only [pruneList_cons, unionStates_cons]
    by_cases hne : c.rootStates.Nonempty
    · simp [hne, (pruneEmpty_spec c).2.1, ih]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, ih]

private theorem pruneList_getElem_of_nonempty {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) {j : ℕ} (hj : j < cs.length)
    (hne : (cs[j]'hj).rootStates.Nonempty) :
    ∃ (k' : ℕ) (hk' : k' < (pruneList cs).length),
      k' ≤ j ∧ ((pruneList cs)[k']'hk') = pruneEmpty (cs[j]'hj) := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hne ⊢
      refine ⟨0, by simp [pruneList_cons, hne], le_rfl, by simp [pruneList_cons, hne]⟩
    | succ j =>
      simp only [List.getElem_cons_succ] at hne ⊢
      obtain ⟨k', hk', hle, hEq⟩ := ih (by simpa using hj) hne
      simp only [pruneList_cons]
      by_cases hc : c.rootStates.Nonempty
      · simp only [hc, ↓reduceIte]
        exact ⟨k' + 1, by simpa using hk', by omega, by simpa using hEq⟩
      · simp only [hc, ↓reduceIte]
        exact ⟨k', hk', by omega, hEq⟩

private theorem findNode_pruneEmpty {Q : Type u} [DecidableEq Q] {n : ℕ}
    (t : RawSafraTree Q n) (hnd : t.ids.Nodup) {ℓ : Fin (2 * n)} {s₄ : RawSafraTree Q n}
    (hf : (pruneEmpty t).findNode ℓ = some s₄) :
    ∃ s₃, t.findNode ℓ = some s₃ ∧ s₄ = pruneEmpty s₃ := by
  match t with
  | .node id S g cs =>
    rw [pruneEmpty_node, findNode_node] at hf
    rw [findNode_node]
    split_ifs at hf ⊢ with hEq
    · cases hf; exact ⟨.node id S g cs, rfl, by rw [pruneEmpty_node]⟩
    · have hnd' := hnd
      rw [ids_node, List.nodup_cons] at hnd'
      obtain ⟨c', hc', hfc'⟩ := findNodeList_mem hf
      rw [pruneList_eq_map_filter, List.mem_map] at hc'
      obtain ⟨c, hc_filt, rfl⟩ := hc'
      have hc : c ∈ cs := (List.mem_filter.1 hc_filt).1
      obtain ⟨s₃, hfc, hs₄⟩ :=
        findNode_pruneEmpty c (nodup_of_mem_idsList hnd'.2 hc) hfc'
      have htop : (node id S g cs).findNode ℓ = some s₃ := findNode_of_child hnd hc hfc
      rw [findNode_node, ite_eq_right_iff.2 (fun h => absurd h hEq)] at htop
      exact ⟨s₃, htop, hs₄⟩
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

private theorem hasDepth_of_pruneEmpty {Q : Type u} [DecidableEq Q] {n : ℕ}
    (t : RawSafraTree Q n) (hnd : t.ids.Nodup) {ℓ : Fin (2 * n)} {d : ℕ}
    (hd : HasDepth t ℓ d) (hmem : ℓ ∈ (pruneEmpty t).ids) :
    HasDepth (pruneEmpty t) ℓ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      rw [pruneEmpty_node]; exact (hasDepth_node_zero id S g (pruneList cs) ℓ).2 hEq
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨hne, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      rw [ids_node, List.nodup_cons] at hnd
      rw [pruneEmpty_node, ids_node, List.mem_cons] at hmem
      rcases hmem with hEq | hmem
      · exact absurd hEq.symm hne
      · obtain ⟨c', hc', hℓc'⟩ := mem_idsList_iff.1 hmem
        rw [pruneList_eq_map_filter, List.mem_map] at hc'
        obtain ⟨x, hx_filt, rfl⟩ := hc'
        have hx : x ∈ cs := (List.mem_filter.1 hx_filt).1
        have hℓx : ℓ ∈ x.ids := (pruneEmpty_spec x).2.2.1.subset hℓc'
        have hℓc : ℓ ∈ c.ids := hasDepth_mem_ids hdc
        have hcx : x = c := by
          have aux : ∀ l : List (RawSafraTree Q n), (idsList l).Nodup →
              x ∈ l → c ∈ l → ℓ ∈ x.ids → ℓ ∈ c.ids → x = c := by
            intro l hndl hxl hcl h1 h2
            induction l with
            | nil => cases hxl
            | cons y ys ihy =>
              rw [idsList_cons, List.nodup_append] at hndl
              rcases List.mem_cons.1 hxl with rfl | hxys <;>
                rcases List.mem_cons.1 hcl with rfl | hcys
              · rfl
              · exact absurd rfl (hndl.2.2 ℓ h1 ℓ (mem_idsList_iff.2 ⟨c, hcys, h2⟩))
              · exact absurd rfl (hndl.2.2 ℓ h2 ℓ (mem_idsList_iff.2 ⟨x, hxys, h1⟩))
              · exact ihy hndl.2.1 hxys hcys
          exact aux cs hnd.2 hx hc hℓx hℓc
        subst hcx
        rw [pruneEmpty_node]; refine (hasDepth_node_succ id S g (pruneList cs) ℓ d).2
          ⟨hne, pruneEmpty x, ?_, ih x (nodup_of_mem_idsList hnd.2 hx) hdc hℓc'⟩
        rw [pruneList_eq_map_filter]
        exact List.mem_map_of_mem hx_filt

/-! #### Stage 5: `markGreen` and `markGreenList` tracking -/

private theorem markGreenList_eq_map {Q : Type u} [DecidableEq Q] {n : ℕ}
    (cs : List (RawSafraTree Q n)) :
    markGreenList cs = cs.map markGreen := by
  induction cs with
  | nil => exact markGreenList_nil
  | cons c cs ih => simp [markGreenList_cons, ih]

private theorem findNode_markGreen {Q : Type u} [DecidableEq Q] {n : ℕ}
    (t : RawSafraTree Q n) (hnd : t.ids.Nodup) {ℓ : Fin (2 * n)} {s₅ : RawSafraTree Q n}
    (hf : (markGreen t).findNode ℓ = some s₅) :
    ∃ s₄, t.findNode ℓ = some s₄ ∧ s₅ = markGreen s₄ := by
  match t with
  | .node id S g cs =>
    rw [markGreen_node] at hf
    split_ifs at hf with hcond
    · rw [findNode_node] at hf
      split_ifs at hf with hEq
      · cases hf
        refine ⟨.node id S g cs, by simp [findNode_node, hEq], ?_⟩
        simp [markGreen_node, hcond]
      · simp at hf
    · rw [findNode_node] at hf
      split_ifs at hf with hEq
      · cases hf
        refine ⟨.node id S g cs, by simp [findNode_node, hEq], ?_⟩
        simp [markGreen_node, hcond]
      · have hnd' := hnd
        rw [ids_node, List.nodup_cons] at hnd'
        obtain ⟨c', hc', hfc'⟩ := findNodeList_mem hf
        rw [markGreenList_eq_map, List.mem_map] at hc'
        obtain ⟨c, hc, rfl⟩ := hc'
        obtain ⟨s₄, hfc, hs₅⟩ :=
          findNode_markGreen c (nodup_of_mem_idsList hnd'.2 hc) hfc'
        exact ⟨s₄, findNode_of_child hnd hc hfc, hs₅⟩
termination_by sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hc
  simp_wf; omega

theorem markGreen_findNode_green {Q : Type u} [DecidableEq Q] {n : ℕ}
    {t s : RawSafraTree Q n} {ℓ : Fin (2 * n)} (hnd : t.ids.Nodup)
    (hf : (markGreen t).findNode ℓ = some s) (hg : s.rootGreen = true) :
    s.rootStates.Nonempty ∧ s.rootChildren = [] := by
  obtain ⟨s₄, _, rfl⟩ := findNode_markGreen t hnd hf
  cases s₄ with
  | node id S g cs =>
    simp only [markGreen_node] at hg ⊢
    split_ifs at hg ⊢ with hcond
    · rw [rootStates_node, rootChildren_node]; exact ⟨hcond.1, rfl⟩
    · simp at hg

private theorem hasDepth_of_markGreen {Q : Type u} [DecidableEq Q] {n : ℕ}
    (t : RawSafraTree Q n) (hnd : t.ids.Nodup) {ℓ : Fin (2 * n)} {d : ℕ}
    (hd : HasDepth t ℓ d) (hmem : ℓ ∈ (markGreen t).ids) :
    HasDepth (markGreen t) ℓ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node id S g cs =>
      have hEq := (hasDepth_node_zero id S g cs ℓ).1 hd
      simp only [markGreen_node]
      split_ifs <;> exact (hasDepth_node_zero id S _ _ ℓ).2 hEq
  | succ d ih =>
    cases t with
    | node id S g cs =>
      obtain ⟨hne, c, hc, hdc⟩ := (hasDepth_node_succ id S g cs ℓ d).1 hd
      rw [ids_node, List.nodup_cons] at hnd
      simp only [markGreen_node] at hmem ⊢
      split_ifs at hmem ⊢ with hcond
      · simp only [ids_node, idsList_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact absurd hmem.symm hne
      · rw [ids_node, List.mem_cons] at hmem
        rcases hmem with hEq | hmem
        · exact absurd hEq.symm hne
        · obtain ⟨c', hc', hℓc'⟩ := mem_idsList_iff.1 hmem
          rw [markGreenList_eq_map, List.mem_map] at hc'
          obtain ⟨x, hx, rfl⟩ := hc'
          have hℓx : ℓ ∈ x.ids := (markGreen_spec x).2.2.1.subset hℓc'
          have hℓc : ℓ ∈ c.ids := hasDepth_mem_ids hdc
          have hcx : x = c := by
            have aux : ∀ l : List (RawSafraTree Q n), (idsList l).Nodup →
                x ∈ l → c ∈ l → ℓ ∈ x.ids → ℓ ∈ c.ids → x = c := by
              intro l hndl hxl hcl h1 h2
              induction l with
              | nil => cases hxl
              | cons y ys ihy =>
                rw [idsList_cons, List.nodup_append] at hndl
                rcases List.mem_cons.1 hxl with rfl | hxys <;>
                  rcases List.mem_cons.1 hcl with rfl | hcys
                · rfl
                · exact absurd rfl (hndl.2.2 ℓ h1 ℓ (mem_idsList_iff.2 ⟨c, hcys, h2⟩))
                · exact absurd rfl (hndl.2.2 ℓ h2 ℓ (mem_idsList_iff.2 ⟨x, hxys, h1⟩))
                · exact ihy hndl.2.1 hxys hcys
            exact aux cs hnd.2 hx hc hℓx hℓc
          subst hcx
          refine (hasDepth_node_succ id S false (markGreenList cs) ℓ d).2
            ⟨hne, markGreen x, by rw [markGreenList_eq_map]; exact List.mem_map_of_mem hx,
              ih x (nodup_of_mem_idsList hnd.2 hx) hdc hℓc'⟩

/-! #### Combined Single-Step Node-Tracking Theorem -/

theorem rawSafraStep_node_track {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : FinAutomaton Q α) [DecidablePred (· ∈ A.accept)]
    {t : RawSafraTree Q (Fintype.card Q)} (hv : t.IsValid)
    (a : α) {X' : Finset Q}
    {ℓ : Fin (2 * Fintype.card Q)} {s s' : RawSafraTree Q (Fintype.card Q)}
    (hf : t.findNode ℓ = some s)
    (hf' : (rawSafraStep A t a X').findNode ℓ = some s') :
    s'.rootStates ⊆ stepFinset A.toPointedNA s.rootStates a ∩ X' ∧
    (∀ c' ∈ s'.rootChildren,
      (∃ c ∈ s.rootChildren,
        c'.rootStates ⊆ stepFinset A.toPointedNA c.rootStates a ∩ s'.rootStates) ∨
      c'.rootStates ⊆
        stepFinset A.toPointedNA (s.rootStates.filter (· ∈ A.accept)) a ∩ s'.rootStates) ∧
    (s'.rootGreen = true →
      s'.rootStates.Nonempty ∧ s'.rootChildren = [] ∧
      s'.rootStates ⊆ stepFinset A.toPointedNA
        (unionStates s.rootChildren ∪ s.rootStates.filter (· ∈ A.accept)) a) ∧
    (s'.rootGreen = false →
      (∀ q ∈ s.rootStates, q ∈ A.accept → ∀ q' ∈ s'.rootStates, q' ∈ A.step q a →
        ∃ c' ∈ s'.rootChildren, q' ∈ c'.rootStates) ∧
      (∀ (k : ℕ) (hk : k < s.rootChildren.length) (q : Q),
        q ∈ (s.rootChildren[k]'hk).rootStates →
        ∀ q' ∈ s'.rootStates, q' ∈ A.step q a →
        ∃ (k' : ℕ) (hk' : k' < s'.rootChildren.length),
          k' ≤ k ∧ q' ∈ (s'.rootChildren[k']'hk').rootStates ∧
          ((s'.rootChildren[k']'hk').rootId ≠ (s.rootChildren[k]'hk).rootId → k' < k))) ∧
    (∀ d, HasDepth t ℓ d → HasDepth (rawSafraStep A t a X') ℓ d) := by
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.2 ⟨A.start⟩
  have hnc : t.nodeCount ≤ Fintype.card Q := hv.nodeCount_le_card hn
  obtain ⟨hfl_nd, hfl_disj, hfl_len⟩ := freshLabels_spec t
  have hav_len : t.nodeCount ≤ (freshLabels t).length := by omega
  rw [rawSafraStep_eq] at hf' ⊢
  set t₁ := (spawnAux A.accept t (freshLabels t)).1
  set t₂ := applyStep A a X' t₁
  set t₃ := dedupAux t₂ X'
  set t₄ := pruneEmpty t₃
  set t₅ := markGreen t₄
  have hnd₁ : t₁.ids.Nodup :=
    ((spawnAux_spec A.accept).1 t (freshLabels t)).choose_spec.2.2.2.2.2 hv.nodup hfl_nd
      (fun x hx hmem => hfl_disj x hmem hx)
  have hnd₂ : t₂.ids.Nodup := by rw [applyStep_ids]; exact hnd₁
  have hnd₃ : t₃.ids.Nodup := by rw [(dedupAux_spec t₂ X').1]; exact hnd₂
  have hnd₄ : t₄.ids.Nodup := hnd₃.sublist (pruneEmpty_spec t₃).2.2.1
  -- Forward-trace `ℓ` through stages 1, 2, 3, then match backward from stages 5, 4!
  obtain ⟨s₁, hfs₁, hs₁_id, hs₁_st, old₁, hold_len, hold_get, hold_ch⟩ :=
    findNode_spawnAux A.accept t (freshLabels t) hv.nodup hfl_nd
      (fun x hx hmem => hfl_disj x hmem hx) hav_len hf
  have hfs₂ : t₂.findNode ℓ = some (applyStep A a X' s₁) := findNode_applyStep A a X' t₁ hfs₁
  set s₂ := applyStep A a X' s₁
  obtain ⟨al, hal_sub, hfs₃⟩ := findNode_dedupAux t₂ X' hfs₂
  set s₃ := dedupAux s₂ al
  obtain ⟨s₄, hfs₄, hs'_eq⟩ := findNode_markGreen t₄ hnd₄ hf'
  obtain ⟨s₃', hfs₃', hs₄_eq⟩ := findNode_pruneEmpty t₃ hnd₃ hfs₄
  have hs₃_eq : s₃' = s₃ := by rw [hfs₃] at hfs₃'; cases hfs₃'; rfl
  subst hs₃_eq
  -- Unpack node structure of `s₁`, `s₂`, `s₃`, `s₄`, `s'`.
  cases hs₁_def : s₁ with
  | node id₁ S₁ g₁ cs₁ =>
    have hS₁ : S₁ = s.rootStates := by rw [← hs₁_st, hs₁_def, rootStates_node]
    have hcs₁_eq : cs₁ = s₁.rootChildren := by rw [hs₁_def, rootChildren_node]
    have hs₂_def : s₂ =
      .node id₁ (stepFinset A.toPointedNA S₁ a ∩ X') g₁ (applyStepList A a X' cs₁) := by
      simp [s₂, hs₁_def, applyStep_node]
    set S₂ := stepFinset A.toPointedNA S₁ a ∩ X'
    set cs₂ := applyStepList A a X' cs₁
    have hs₃_def : s₃ = .node id₁ (S₂ ∩ al) g₁ (dedupList cs₂ (S₂ ∩ al) ∅) := by
      simp [s₃, hs₂_def, dedupAux_node]
    set S₃ := S₂ ∩ al
    set cs₃ := dedupList cs₂ S₃ ∅
    have hs₄_def : s₄ = .node id₁ S₃ g₁ (pruneList cs₃) := by
      rw [hs₄_eq, hs₃_def, pruneEmpty_node]
    set cs₄ := pruneList cs₃
    have hs'_st : s'.rootStates = S₃ := by
      rw [hs'_eq, (markGreen_spec s₄).2.1, hs₄_def, rootStates_node]
    -- Property 1: `s'.rootStates ⊆ stepFinset A s.rootStates a ∩ X'`.
    have hprop1 : s'.rootStates ⊆ stepFinset A.toPointedNA s.rootStates a ∩ X' := by
      rw [hs'_st, ← hS₁]; exact Finset.inter_subset_left
    -- Helper: every `c₂ ∈ cs₂` is either image of an old child of `s`, or image of `s.rootStates ∩
    -- F`.
    have hcs₂_src : ∀ c₂ ∈ cs₂,
        (∃ c ∈ s.rootChildren, c₂.rootStates = stepFinset A.toPointedNA c.rootStates a ∩ X') ∨
        c₂.rootStates = stepFinset A.toPointedNA (s.rootStates.filter (· ∈ A.accept)) a ∩ X' := by
      intro c₂ hc₂
      rw [show cs₂ = applyStepList A a X' cs₁ from rfl, applyStepList_eq_map, List.mem_map] at hc₂
      obtain ⟨c₁, hc₁, rfl⟩ := hc₂
      rw [applyStep_rootStates]
      have hc₁' : c₁ ∈ s₁.rootChildren := by rw [← hcs₁_eq]; exact hc₁
      split_ifs at hold_ch with hSF
      · obtain ⟨newId, _, hch⟩ := hold_ch
        rw [hch, List.mem_append, List.mem_singleton] at hc₁'
        rcases hc₁' with hc₁' | rfl
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc₁'
          have hks : k < s.rootChildren.length := by omega
          exact Or.inl ⟨s.rootChildren[k]'hks, List.getElem_mem _, by rw [(hold_get k hks).2]⟩
        · exact Or.inr (by rw [rootStates_node])
      · rw [hold_ch] at hc₁'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc₁'
        have hks : k < s.rootChildren.length := by omega
        exact Or.inl ⟨s.rootChildren[k]'hks, List.getElem_mem _, by rw [(hold_get k hks).2]⟩
    -- Property 2: every child of `s'` comes from an old child or `S ∩ F`.
    have hprop2 : ∀ c' ∈ s'.rootChildren,
        (∃ c ∈ s.rootChildren,
          c'.rootStates ⊆ stepFinset A.toPointedNA c.rootStates a ∩ s'.rootStates) ∨
        c'.rootStates ⊆
          stepFinset A.toPointedNA (s.rootStates.filter (· ∈ A.accept)) a ∩ s'.rootStates := by
      intro c' hc'
      rw [hs'_eq, hs₄_def, markGreen_node] at hc'
      split_ifs at hc' with hcond
      · simp at hc'
      · simp only [rootChildren_node, markGreenList_eq_map, List.mem_map] at hc'
        obtain ⟨c₄, hc₄, rfl⟩ := hc'
        rw [(markGreen_spec c₄).2.1]
        rw [show cs₄ = pruneList cs₃ from rfl, pruneList_eq_map_filter, List.mem_map] at hc₄
        obtain ⟨c₃, hc₃f, rfl⟩ := hc₄
        rw [(pruneEmpty_spec c₃).2.1]
        have hc₃ : c₃ ∈ cs₃ := (List.mem_filter.1 hc₃f).1
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc₃
        have hk₂ : k < cs₂.length := by
          rw [show cs₃ = dedupList cs₂ S₃ ∅ from rfl, dedupList_length] at hk; exact hk
        have hget₃ := (dedupList_getElem cs₂ S₃ ∅ k hk₂).2
        have hsub : (cs₃[k]'hk).rootStates ⊆ (cs₂[k]'hk₂).rootStates ∩ S₃ := by
          dsimp only [cs₃]; rw [hget₃]
          exact Finset.inter_subset_inter subset_rfl Finset.sdiff_subset
        have hsub' : (cs₃[k]'hk).rootStates ⊆ (cs₂[k]'hk₂).rootStates ∩ s'.rootStates := by
          rwa [hs'_st]
        rcases hcs₂_src (cs₂[k]'hk₂) (List.getElem_mem _) with ⟨c, hc, hEq⟩ | hEq
        · refine Or.inl ⟨c, hc, fun q hq => ?_⟩
          have h1 := hsub' hq; rw [hEq] at h1
          exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 h1).1).1,
            (Finset.mem_inter.1 h1).2⟩
        · refine Or.inr fun q hq => ?_
          have h1 := hsub' hq; rw [hEq] at h1
          exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 h1).1).1,
            (Finset.mem_inter.1 h1).2⟩
    -- Property 3: Green case.
    have hprop3 : s'.rootGreen = true →
        s'.rootStates.Nonempty ∧ s'.rootChildren = [] ∧
        s'.rootStates ⊆
          stepFinset A.toPointedNA
            (unionStates s.rootChildren ∪ s.rootStates.filter (· ∈ A.accept)) a := by
      intro hg
      rw [hs'_eq, hs₄_def, markGreen_node] at hg ⊢
      split_ifs at hg with hcond
      · rw [ite_eq_left_iff.2 (fun h => absurd hcond h), rootStates_node, rootChildren_node]
        refine ⟨hcond.1, rfl, fun q hq => ?_⟩
        rw [← hcond.2, show cs₄ = pruneList cs₃ from rfl, unionStates_pruneList,
          show cs₃ = dedupList cs₂ S₃ ∅ from rfl, unionStates_dedupList] at hq
        have hq2 : q ∈ unionStates cs₂ := (Finset.mem_inter.1 hq).1
        obtain ⟨c₂, hc₂, hqc₂⟩ := mem_unionStates.1 hq2
        rcases hcs₂_src c₂ hc₂ with ⟨c, hc, hEq⟩ | hEq
        · rw [hEq] at hqc₂
          exact stepFinset_mono
            ((rootStates_subset_unionStates hc).trans Finset.subset_union_left) a
            (Finset.mem_inter.1 hqc₂).1
        · rw [hEq] at hqc₂
          exact stepFinset_mono Finset.subset_union_right a (Finset.mem_inter.1 hqc₂).1
      · simp at hg
    -- Property 4: Non-Green case.
    have hprop4 : s'.rootGreen = false →
        (∀ q ∈ s.rootStates, q ∈ A.accept → ∀ q' ∈ s'.rootStates, q' ∈ A.step q a →
          ∃ c' ∈ s'.rootChildren, q' ∈ c'.rootStates) ∧
        (∀ (k : ℕ) (hk : k < s.rootChildren.length) (q : Q),
          q ∈ (s.rootChildren[k]'hk).rootStates →
          ∀ q' ∈ s'.rootStates, q' ∈ A.step q a →
          ∃ (k' : ℕ) (hk' : k' < s'.rootChildren.length),
            k' ≤ k ∧ q' ∈ (s'.rootChildren[k']'hk').rootStates ∧
            ((s'.rootChildren[k']'hk').rootId ≠ (s.rootChildren[k]'hk).rootId → k' < k)) := by
      intro hng
      have hnotcond : ¬ (S₃.Nonempty ∧ unionStates cs₄ = S₃) := by
        intro hcond
        have : s'.rootGreen = true := by
          rw [hs'_eq, hs₄_def, markGreen_node]; simp only [hcond, and_self, ↓reduceIte,
            rootGreen_node]
        rw [hng] at this; cases this
      have hs'ch : s'.rootChildren = markGreenList cs₄ := by
        rw [hs'_eq, hs₄_def, markGreen_node]; simp only [hnotcond, ↓reduceIte, rootChildren_node]
      constructor
      · intro q hq hqF q' hq' hstep
        have hSF : (s.rootStates.filter (· ∈ A.accept)).Nonempty :=
          ⟨q, Finset.mem_filter.2 ⟨hq, hqF⟩⟩
        simp only [hSF, ↓reduceIte] at hold_ch
        obtain ⟨newId, _, hch⟩ := hold_ch
        have hnew_in_cs1 : .node newId (s.rootStates.filter (· ∈ A.accept)) false [] ∈ cs₁ := by
          rw [hcs₁_eq, hch]; simp
        have hnew_in_cs2 :
            applyStep A a X' (.node newId (s.rootStates.filter (· ∈ A.accept)) false [])
              ∈ cs₂ := by
          rw [show cs₂ = applyStepList A a X' cs₁ from rfl, applyStepList_eq_map]
          exact List.mem_map_of_mem hnew_in_cs1
        have hq'S3 : q' ∈ S₃ := by rwa [← hs'_st]
        have hq'X' : q' ∈ X' := (Finset.mem_inter.1 (Finset.mem_inter.1 hq'S3).1).2
        have hq'_in_new : q' ∈ (applyStep A a X'
            (.node newId (s.rootStates.filter (· ∈ A.accept)) false [])).rootStates := by
          rw [applyStep_rootStates, rootStates_node]
          exact Finset.mem_inter.2 ⟨mem_stepFinset_iff.2
            ⟨q, Finset.mem_filter.2 ⟨hq, hqF⟩, hstep⟩, hq'X'⟩
        have hq'_u3 : q' ∈ unionStates cs₃ := by
          rw [show cs₃ = dedupList cs₂ S₃ ∅ from rfl, unionStates_dedupList, Finset.sdiff_empty]
          exact Finset.mem_inter.2 ⟨mem_unionStates.2 ⟨_, hnew_in_cs2, hq'_in_new⟩, hq'S3⟩
        have hq'_u4 : q' ∈ unionStates cs₄ := by
          rw [show cs₄ = pruneList cs₃ from rfl, unionStates_pruneList]; exact hq'_u3
        obtain ⟨c₄, hc₄, hq'c₄⟩ := mem_unionStates.1 hq'_u4
        refine ⟨markGreen c₄, ?_, by rw [(markGreen_spec c₄).2.1]; exact hq'c₄⟩
        rw [hs'ch, markGreenList_eq_map]; exact List.mem_map_of_mem hc₄
      · intro k hk q hq q' hq' hstep
        have hq'S3 : q' ∈ S₃ := by rwa [← hs'_st]
        have hq'X' : q' ∈ X' := (Finset.mem_inter.1 (Finset.mem_inter.1 hq'S3).1).2
        have hk_old : k < old₁.length := by omega
        have hk_cs1 : k < cs₁.length := by
          rw [hcs₁_eq]; split_ifs at hold_ch
          · obtain ⟨_, _, hch⟩ := hold_ch; rw [hch, List.length_append]; omega
          · rw [hold_ch]; exact hk_old
        have hcs1_k : cs₁[k]'hk_cs1 = old₁[k]'hk_old := by
          have aux : ∀ (l : List (RawSafraTree Q (Fintype.card Q))) (hl : l = cs₁),
              (l[k]'(hl ▸ hk_cs1)) = old₁[k]'hk_old := by
            intro l hl; subst hl
            rw [← hcs₁_eq] at hold_ch
            split_ifs at hold_ch
            · obtain ⟨_, _, hch⟩ := hold_ch
              simp only [hch, List.getElem_append_left hk_old]
            · simp only [hold_ch]
          exact aux cs₁ rfl
        have hk_cs2 : k < cs₂.length := by
          rw [show cs₂ = applyStepList A a X' cs₁ from rfl, applyStepList_eq_map, List.length_map]
          exact hk_cs1
        have hcs2_k_id : (cs₂[k]'hk_cs2).rootId = (s.rootChildren[k]'hk).rootId := by
          simp only [cs₂, applyStepList_eq_map, List.getElem_map, applyStep_rootId, hcs1_k]
          exact (hold_get k hk).1
        have hcs2_k_mem : q' ∈ (cs₂[k]'hk_cs2).rootStates := by
          simp only [cs₂, applyStepList_eq_map, List.getElem_map, applyStep_rootStates, hcs1_k,
            (hold_get k hk).2]
          exact Finset.mem_inter.2 ⟨mem_stepFinset_iff.2 ⟨q, hq, hstep⟩, hq'X'⟩
        -- Choose the LEAST index `j ≤ k` in `cs₂` whose `rootStates` contains `q'`.
        have hex : ∃ j, ∃ hj : j < cs₂.length, q' ∈ (cs₂[j]'hj).rootStates :=
          ⟨k, hk_cs2, hcs2_k_mem⟩
        let j := Nat.find hex
        have hj_spec := Nat.find_spec hex
        obtain ⟨hj_lt, hj_mem⟩ := hj_spec
        have hj_le : j ≤ k := Nat.find_min' hex ⟨hk_cs2, hcs2_k_mem⟩
        have hj_not_prev : q' ∉ unionStates (cs₂.take j) := by
          intro hprev
          obtain ⟨d, hd, hqd⟩ := mem_unionStates.1 hprev
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hd
          have hr_j : r < j := by rw [List.length_take] at hr; omega
          have hr_lt : r < cs₂.length := lt_trans hr_j hj_lt
          rw [List.getElem_take] at hqd
          exact Nat.find_min hex hr_j ⟨hr_lt, hqd⟩
        have hj_cs3 : j < cs₃.length := by
          rw [show cs₃ = dedupList cs₂ S₃ ∅ from rfl, dedupList_length]; exact hj_lt
        have hj_get3 := dedupList_getElem cs₂ S₃ ∅ j hj_lt
        have hq'_cs3 : q' ∈ (cs₃[j]'hj_cs3).rootStates := by
          rw [hj_get3.2, Finset.empty_union]
          exact Finset.mem_inter.2 ⟨hj_mem, Finset.mem_sdiff.2 ⟨hq'S3, hj_not_prev⟩⟩
        obtain ⟨k', hk'4, hk'_le, hk'_eq⟩ :=
          pruneList_getElem_of_nonempty cs₃ hj_cs3 ⟨q', hq'_cs3⟩
        have hk'5 : k' < s'.rootChildren.length := by
          rw [hs'ch, markGreenList_eq_map, List.length_map]; exact hk'4
        have hk'5' : k' < (markGreenList cs₄).length := by
          rw [markGreenList_eq_map, List.length_map]; exact hk'4
        have hk'_get5 : s'.rootChildren[k']'hk'5 = markGreen (pruneEmpty (cs₃[j]'hj_cs3)) := by
          have : (markGreenList cs₄)[k']'hk'5' = markGreen (cs₄[k']'hk'4) := by
            simp [markGreenList_eq_map]
          rw [← hk'_eq]; simpa [hs'ch] using this
        refine ⟨k', hk'5, le_trans hk'_le hj_le, ?_, fun hne => ?_⟩
        · rw [hk'_get5, (markGreen_spec _).2.1, (pruneEmpty_spec _).2.1]
          exact hq'_cs3
        · rw [hk'_get5, (markGreen_spec _).1, (pruneEmpty_spec _).1, hj_get3.1] at hne
          have hj_ne_k : j ≠ k := fun hEq => by
            subst hEq; exact hne hcs2_k_id
          omega
    -- Property 5: Depth preservation.
    have hprop5 : ∀ d, HasDepth t ℓ d → HasDepth t₅ ℓ d := by
      intro d hd
      have hd1 : HasDepth t₁ ℓ d := hasDepth_spawnAux A.accept t (freshLabels t) hd
      have hd2 : HasDepth t₂ ℓ d := hasDepth_applyStep A a X' t₁ hd1
      have hd3 : HasDepth t₃ ℓ d := hasDepth_dedupAux t₂ X' hd2
      have hℓ5 : ℓ ∈ t₅.ids := (findNode_isSome_iff t₅ ℓ).1 (by simp [hf'])
      have hℓ4 : ℓ ∈ t₄.ids := (markGreen_spec t₄).2.2.1.subset hℓ5
      have hd4 : HasDepth t₄ ℓ d := hasDepth_of_pruneEmpty t₃ hnd₃ hd3 hℓ4
      exact hasDepth_of_markGreen t₄ hnd₄ hd4 hℓ5
    exact ⟨hprop1, hprop2, hprop3, hprop4, hprop5⟩


end Papers.arxiv_1811_00483
