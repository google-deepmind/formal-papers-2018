/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.PotentialParents
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# The maximal element of a Markov equivalence class

Section 5.3 of arXiv:1802.10163v2: the graph `N(I)` built from the potential parents and
potential siblings of an independence model, and Theorem 5.9: `N(I(G))` is Markov equivalent
to `G`, it is a supergraph of every DMG that is Markov equivalent to `G`, and every graph
between `G` and `N(I(G))` is Markov equivalent to them. Maximality (Definition 4.3) of
`N(I(G))` follows.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace IndepModel

/-- The graph `N(I)` of Section 5.3: `α → β` is an edge if and only if `α` is a potential
parent of `β` in `I`, and `α ↔ β` is an edge if and only if `α` and `β` are potential siblings
in `I`. -/
def maximalGraph (I : IndepModel V) : DMG V :=
  DMG.ofRel (fun α β => I.PotentialParent α β) (fun α β => I.PotentialSiblings α β)
    (fun _ _ h => h.symm)

theorem maximalGraph_dir_iff {I : IndepModel V} {α β : V} :
    I.maximalGraph.dir α β ↔ I.PotentialParent α β := Iff.rfl

theorem maximalGraph_bi_iff {I : IndepModel V} {α β : V} :
    I.maximalGraph.bi α β ↔ I.PotentialSiblings α β := Iff.rfl

end IndepModel

namespace DMG

variable {G : DMG V}

/-- `G` is maximal (Definition 4.3): it is complete, or any added edge changes the induced
independence model. Equivalently, adding any edge that is not in `G` changes the independence
model; for the complete graph there is no such edge. -/
def IsMaximal (G : DMG V) : Prop :=
  ∀ e : Edge V, ¬ G.HasEdge e → (G.addEdge e).indepModel ≠ G.indepModel

theorem isMaximal_iff {G : DMG V} :
    G.IsMaximal ↔ ∀ e : Edge V, ¬ G.HasEdge e → (G.addEdge e).indepModel ≠ G.indepModel :=
  Iff.rfl

/-- `G` is a subgraph of `N(I(G))`, by Propositions 5.3 and 5.7. -/
theorem le_maximalGraph (G : DMG V) : G ≤ G.indepModel.maximalGraph :=
  le_iff.2 ⟨fun _ _ h => IndepModel.maximalGraph_dir_iff.2 (potentialParent_of_dir h),
    fun _ _ h => IndepModel.maximalGraph_bi_iff.2 (potentialSiblings_of_bi h)⟩

/-- **Theorem 5.9**, second claim: `N(I(G))` is a supergraph of all elements of the Markov
equivalence class of `G`. -/
theorem le_maximalGraph_of_markovEquiv {G G' : DMG V} (h : G'.MarkovEquiv G) :
    G' ≤ G.indepModel.maximalGraph := by
  rw [← markovEquiv_iff.1 h]
  exact G'.le_maximalGraph

theorem hasEdge_of_le {G H : DMG V} (h : G ≤ H) {e : Edge V} (he : G.HasEdge e) :
    H.HasEdge e := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · exact (le_iff.1 h).1 a b he
  · exact (le_iff.1 h).2 a b he

theorem le_addEdge (G : DMG V) (e : Edge V) : G ≤ G.addEdge e := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [addEdge_inl]
    exact le_iff.2 ⟨fun _ _ h => addDir_dir_iff.2 (.inl h), fun _ _ h => addDir_bi_iff.2 h⟩
  · rw [addEdge_inr]
    exact le_iff.2 ⟨fun _ _ h => addBi_dir_iff.2 h, fun _ _ h => addBi_bi_iff.2 (.inl h)⟩

theorem hasEdge_addEdge (G : DMG V) (e : Edge V) : (G.addEdge e).HasEdge e := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [addEdge_inl]
    exact addDir_dir_iff.2 (.inr ⟨rfl, rfl⟩)
  · rw [addEdge_inr]
    exact addBi_bi_iff.2 (.inr (.inl ⟨rfl, rfl⟩))

theorem addEdge_le {G H : DMG V} (h : G ≤ H) {e : Edge V} (he : H.HasEdge e) :
    G.addEdge e ≤ H := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [addEdge_inl]
    refine le_iff.2 ⟨fun x y hxy => ?_, fun x y hxy => (le_iff.1 h).2 x y (addDir_bi_iff.1 hxy)⟩
    rcases addDir_dir_iff.1 hxy with hxy | ⟨rfl, rfl⟩
    · exact (le_iff.1 h).1 x y hxy
    · exact he
  · rw [addEdge_inr]
    refine le_iff.2 ⟨fun x y hxy => (le_iff.1 h).1 x y (addBi_dir_iff.1 hxy), fun x y hxy => ?_⟩
    rcases addBi_bi_iff.1 hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (le_iff.1 h).2 x y hxy
    · exact he
    · exact H.bi_symm he

/-- Adding an edge of `N(I(G))` does not change the independence model (Lemmas 5.4 and
5.8). -/
theorem indepModel_addEdge_of_hasEdge_maximalGraph {e : Edge V}
    (he : G.indepModel.maximalGraph.HasEdge e) : (G.addEdge e).indepModel = G.indepModel := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [addEdge_inl]
    exact (indepModel_addDir_of_potentialParent he).symm
  · rw [addEdge_inr]
    exact (indepModel_addBi_of_potentialSiblings he).symm

/-- The graph obtained by adding the edges of a list one at a time. -/
def addEdges (G : DMG V) (L : List (Edge V)) : DMG V := L.foldl addEdge G

@[simp] theorem addEdges_nil (G : DMG V) : G.addEdges [] = G := by rfl

@[simp] theorem addEdges_cons (G : DMG V) (e : Edge V) (L : List (Edge V)) :
    G.addEdges (e :: L) = (G.addEdge e).addEdges L := by rfl

theorem le_addEdges (G : DMG V) (L : List (Edge V)) : G ≤ G.addEdges L := by
  induction L generalizing G with
  | nil => exact G.le_refl'
  | cons e L ih =>
    rw [addEdges_cons]
    exact le_trans' (G.le_addEdge e) (ih _)

theorem hasEdge_addEdges_of_mem (G : DMG V) {L : List (Edge V)} {e : Edge V} (he : e ∈ L) :
    (G.addEdges L).HasEdge e := by
  induction L generalizing G with
  | nil => simp at he
  | cons e' L ih =>
    rw [addEdges_cons]
    rcases List.mem_cons.1 he with rfl | he
    · exact hasEdge_of_le ((G.addEdge e).le_addEdges L) (G.hasEdge_addEdge e)
    · exact ih _ he

theorem addEdges_le {G H : DMG V} (h : G ≤ H) {L : List (Edge V)}
    (hL : ∀ e ∈ L, H.HasEdge e) : G.addEdges L ≤ H := by
  induction L generalizing G with
  | nil => exact h
  | cons e L ih =>
    rw [addEdges_cons]
    exact ih (addEdge_le h (hL e (by simp))) fun e' he' => hL e' (by simp [he'])

/-- Adding finitely many edges of `N(I(G))` one at a time does not change the independence
model. -/
theorem indepModel_addEdges {G' : DMG V} (hG' : G'.indepModel = G.indepModel)
    {L : List (Edge V)} (hL : ∀ e ∈ L, G.indepModel.maximalGraph.HasEdge e) :
    (G'.addEdges L).indepModel = G.indepModel := by
  induction L generalizing G' with
  | nil => exact hG'
  | cons e L ih =>
    rw [addEdges_cons]
    refine ih ?_ fun e' he' => hL e' (by simp [he'])
    rw [← hG']
    exact indepModel_addEdge_of_hasEdge_maximalGraph (hG' ▸ hL e (by simp))

/-- **Theorem 5.9**, third claim in its essential form: on a finite node set, every DMG between
`G` and `N(I(G))` is Markov equivalent to `G`. -/
theorem indepModel_eq_of_le_of_le_maximalGraph [Finite V] {G H : DMG V} (hGH : G ≤ H)
    (hHN : H ≤ G.indepModel.maximalGraph) : H.indepModel = G.indepModel := by
  have hfin : {e : Edge V | H.HasEdge e}.Finite := Set.toFinite _
  have hmem : ∀ e : Edge V, e ∈ hfin.toFinset.toList ↔ H.HasEdge e := fun e => by
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hH : H = G.addEdges hfin.toFinset.toList := by
    have h1 : G.addEdges hfin.toFinset.toList ≤ H := addEdges_le hGH fun e he => (hmem e).1 he
    ext a b
    · exact ⟨fun h => G.hasEdge_addEdges_of_mem (e := .inl (a, b)) ((hmem _).2 h),
        fun h => (le_iff.1 h1).1 a b h⟩
    · exact ⟨fun h => G.hasEdge_addEdges_of_mem (e := .inr (a, b)) ((hmem _).2 h),
        fun h => (le_iff.1 h1).2 a b h⟩
  rw [hH]
  exact indepModel_addEdges rfl fun e he => hasEdge_of_le hHN ((hmem e).1 he)

/-- **Theorem 5.9**, first claim: on a finite node set, `N = N(I(G))` is Markov equivalent to
`G`. -/
theorem markovEquiv_maximalGraph [Finite V] (G : DMG V) :
    G.indepModel.maximalGraph.MarkovEquiv G :=
  markovEquiv_iff.2 (indepModel_eq_of_le_of_le_maximalGraph G.le_maximalGraph (le_refl' _))

/-- **Theorem 5.9**, third claim: if `G₀, G₁, …, Gₘ` is a finite sequence of DMGs on a finite
node set with `G₀ = G`, `Gₘ = N(I(G))` and `Gᵢ ⊆ Gᵢ₊₁` for all `i`, then every `Gᵢ` is Markov
equivalent to `N(I(G))`. -/
theorem markovEquiv_maximalGraph_of_chain [Finite V] (G : DMG V) (m : ℕ)
    (Gs : Fin (m + 1) → DMG V) (h0 : Gs 0 = G)
    (hm : Gs (Fin.last m) = G.indepModel.maximalGraph)
    (hstep : ∀ i : Fin m, Gs i.castSucc ≤ Gs i.succ) (i : Fin (m + 1)) :
    (Gs i).MarkovEquiv G.indepModel.maximalGraph := by
  have hmono : ∀ (j : ℕ) (hj : j < m + 1) (i : ℕ) (hij : i ≤ j),
      Gs ⟨i, by omega⟩ ≤ Gs ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj i hij
      obtain rfl : i = 0 := by omega
      exact le_refl' _
    | succ j ih =>
      intro hj i hij
      by_cases hi : i = j + 1
      · subst hi
        exact le_refl' _
      · exact le_trans' (ih (by omega) i (by omega)) (hstep ⟨j, by omega⟩)
  have e0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
  have h1 : G ≤ Gs i := by
    have h := hmono i.val i.isLt 0 (Nat.zero_le _)
    rw [e0, h0] at h
    exact h
  have h2 : Gs i ≤ G.indepModel.maximalGraph := by
    have h := hmono m (Nat.lt_succ_self m) i.val (Nat.lt_succ_iff.1 i.isLt)
    exact hm ▸ h
  rw [markovEquiv_iff, indepModel_eq_of_le_of_le_maximalGraph h1 h2]
  exact (markovEquiv_iff.1 (markovEquiv_maximalGraph G)).symm

/-- On a finite node set, `N(I(G))` is maximal (Definition 4.3). -/
theorem isMaximal_maximalGraph [Finite V] (G : DMG V) : G.indepModel.maximalGraph.IsMaximal := by
  intro e he heq
  have h : (G.indepModel.maximalGraph.addEdge e).MarkovEquiv G :=
    markovEquiv_iff.2 (heq.trans (markovEquiv_iff.1 (markovEquiv_maximalGraph G)))
  exact he (hasEdge_of_le (le_maximalGraph_of_markovEquiv h) (hasEdge_addEdge _ e))

end DMG

end

end Papers.arxiv_1802_10163
