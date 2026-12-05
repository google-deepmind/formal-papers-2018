module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10983.Defs
public import Papers.arxiv_1803_10983.CutTransfer
public import Papers.arxiv_1803_10983.Planarization

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Crossing Elimination (Lemma 1), Pach–Tóth 1-Planar Bounds, and Embedding Witnesses

Formalizes Section 3.1 (`\label{lem:k-1-al-pl}`) and the 1-planar density/crossing bounds of
Section 3.4 (`main.tex` lines 614–616) of Dahn, Kriege, and Mutzel (`arXiv:1803.10983`):

- `deleteEdgeEmbedding` and `contractEmbedding`: graph-minor constructions on `planarization G X`
  proving that edge deletion `G - e_{wz}` and endpoint contraction `G / ab` (`ab ∈ {vw, vz, wy,
  yz}`) preserve `OnePlanarEmbedding` with strictly fewer crossings.
- `lemma1_crossing_removal` (`\label{lem:k-1-al-pl}`): all six crossing-elimination graphs
  `G / vw`, `G / vz`, `G / wy`, `G / yz`, `G - e_{vy}`, `G - e_{wz}` are `(k - 1)`-almost-planar
  with surviving crossing sets forming proper subsets of `X`.
- `onePlanarEmbedding_crossing_bound`, `onePlanarEmbedding_edge_bound`,
  `isKPlanar_one_edge_bound`, `isKPlanarDrawing_one_crossing_bound`: unconditional proof of the
  Pach–Tóth (1997) `1`-planar density bound `|E| ≤ 4|V| - 8` and crossing bound `k ≤ 2|V| - 4`
  (and `k ≤ |V| - 2`) for `3 ≤ |V|` under standard Lean axioms.
- `isTopologicallyPlanar_of_few_high_degree` and certified concrete `OnePlanarEmbedding` witnesses
  on `K₄`, `K₅`, and `signedCounterexamplePosExceptOne`.
-/

public section

namespace Papers.arxiv_1803_10983

open Complex Function Set SimpleGraph

/-! ### 1. Lemma 1: Removing a Crossing Preserves 1-Planarity and Decreases Crossings -/

section Lemma1

variable {V : Type*}

/-- The four endpoints `v, y, w, z` of any valid crossing `s(s(v, y), s(w, z)) ∈ X` are pairwise
distinct. -/
theorem crossing_endpoints_distinct {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (hvalid : IsOnePlanarCrossingSet G X) {v y w z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ X) :
    v ≠ y ∧ w ≠ z ∧ v ≠ w ∧ v ≠ z ∧ y ≠ w ∧ y ≠ z := by
  obtain ⟨e₁, e₂, heq, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (hvalid.isCrossingPair hχ)
  have hvy_wz : G.Adj v y ∧ G.Adj w z ∧ ∀ u, ¬ (u ∈ s(v, y) ∧ u ∈ s(w, z)) := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he₁, he₂, hdisj⟩
    · exact ⟨he₂, he₁, fun u ⟨h1, h2⟩ ↦ hdisj u ⟨h2, h1⟩⟩
  refine ⟨hvy_wz.1.ne, hvy_wz.2.1.ne, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; exact hvy_wz.2.2 v ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · intro h; subst h; exact hvy_wz.2.2 v ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · intro h; subst h; exact hvy_wz.2.2 y ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  · intro h; subst h; exact hvy_wz.2.2 y ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

/-- Deleting a crossing edge `e_{wz}` of `χ = {e_{vy}, e_{wz}} ∈ E.crossings` yields a valid
`OnePlanarEmbedding` of `G - e_{wz}` with crossing set `E.crossings.erase χ`. -/
noncomputable def deleteEdgeEmbedding [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) {v y w z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) :
    OnePlanarEmbedding (G.deleteEdges {s(w, z)}) := by
  classical
  let χ₀ : Sym2 (Sym2 V) := s(s(v, y), s(w, z))
  let X' : Finset (Sym2 (Sym2 V)) := E.crossings.erase χ₀
  have hvalid' : IsOnePlanarCrossingSet (G.deleteEdges {s(w, z)}) X' := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ hχ' ↦ ?_, fun χ₁ h₁ χ₂ h₂ e he₁ he₂ ↦
      E.valid.eq_of_mem (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) he₁ he₂⟩
    have hχE : χ ∈ E.crossings := Finset.mem_of_mem_erase hχ'
    have hχne : χ ≠ χ₀ := Finset.ne_of_mem_erase hχ'
    obtain ⟨e₁, e₂, rfl, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχE)
    have hne₁ : e₁ ≠ s(w, z) := fun h ↦
      hχne (E.valid.eq_of_mem hχE hχ (h ▸ Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
    have hne₂ : e₂ ≠ s(w, z) := fun h ↦
      hχne (E.valid.eq_of_mem hχE hχ (h ▸ Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))
    exact isCrossingPair_iff.mpr
      ⟨e₁, e₂, rfl, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he₁, hne₁⟩,
        by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he₂, hne₂⟩, hdisj⟩
  have hminor : SimpleGraph.IsMinor (planarization (G.deleteEdges {s(w, z)}) X')
      (planarization G E.crossings) := by
    let B : (V ⊕ { χ // χ ∈ X' }) → Set (V ⊕ { χ // χ ∈ E.crossings }) := fun x ↦
      match x with
      | Sum.inl u => if u = v then {Sum.inl v, Sum.inr ⟨χ₀, hχ⟩} else {Sum.inl u}
      | Sum.inr χ => {Sum.inr ⟨χ.1, Finset.mem_of_mem_erase χ.2⟩}
    refine (SimpleGraph.isMinor_iff _ _).mpr ⟨B, ?_, ?_, ?_, ?_⟩
    · intro x
      cases x with
      | inl u =>
        dsimp [B]; split_ifs
        · exact ⟨Sum.inl v, by simp⟩
        · exact ⟨Sum.inl u, rfl⟩
      | inr χ => exact ⟨Sum.inr ⟨χ.1, Finset.mem_of_mem_erase χ.2⟩, rfl⟩
    · intro x
      cases x with
      | inl u =>
        by_cases huv : u = v
        · subst huv
          refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨Sum.inl u, by simp [B]⟩⟩
          have hstep : (planarization G E.crossings).Adj (Sum.inl u) (Sum.inr ⟨χ₀, hχ⟩) :=
            ⟨s(u, y), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          simp only [B, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable hstep
          · exact SimpleGraph.Adj.reachable hstep.symm
          · exact SimpleGraph.Reachable.refl _
        · refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨Sum.inl u, by simp [B, huv]⟩⟩
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          simp only [B, huv, ↓reduceIte, Set.mem_singleton_iff] at ha hb
          subst ha hb
          exact SimpleGraph.Reachable.refl _
      | inr χ =>
        refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_)
          ⟨⟨Sum.inr ⟨χ.1, Finset.mem_of_mem_erase χ.2⟩, rfl⟩⟩
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        rw [Set.mem_singleton_iff] at ha hb
        subst ha hb
        exact SimpleGraph.Reachable.refl _
    · intro a b hab
      refine Set.disjoint_left.mpr fun t hta htb ↦ ?_
      cases a with
      | inl u₁ =>
        cases b with
        | inl u₂ =>
          have hu : u₁ ≠ u₂ := fun h ↦ hab (congrArg Sum.inl h)
          dsimp [B] at hta htb
          split_ifs at hta htb with h1 h2 h2
          · exact hu (h1.trans h2.symm)
          · rw [Set.mem_singleton_iff] at htb
            rcases hta with rfl | rfl
            · exact hu (h1.trans (Sum.inl.inj htb))
            · exact Sum.inr_ne_inl htb
          · rw [Set.mem_singleton_iff] at hta
            rcases htb with rfl | rfl
            · exact hu ((Sum.inl.inj hta).symm.trans h2.symm)
            · exact Sum.inl_ne_inr hta.symm
          · rw [Set.mem_singleton_iff] at hta htb
            exact hu (Sum.inl.inj (hta.symm.trans htb))
        | inr χ₂ =>
          dsimp [B] at hta htb
          rw [Set.mem_singleton_iff] at htb
          split_ifs at hta with h1
          · rcases hta with rfl | rfl
            · exact Sum.inl_ne_inr htb
            · exact Finset.ne_of_mem_erase χ₂.2 (congrArg Subtype.val (Sum.inr.inj htb.symm))
          · rw [Set.mem_singleton_iff] at hta
            exact Sum.inl_ne_inr (hta.symm.trans htb)
      | inr χ₁ =>
        cases b with
        | inl u₂ =>
          dsimp [B] at hta htb
          rw [Set.mem_singleton_iff] at hta
          split_ifs at htb with h2
          · rcases htb with rfl | rfl
            · exact Sum.inl_ne_inr hta
            · exact Finset.ne_of_mem_erase χ₁.2 (congrArg Subtype.val (Sum.inr.inj hta.symm))
          · rw [Set.mem_singleton_iff] at htb
            exact Sum.inr_ne_inl (hta.symm.trans htb)
        | inr χ₂ =>
          have hχne : χ₁.1 ≠ χ₂.1 := fun h ↦ hab (congrArg Sum.inr (Subtype.ext h))
          dsimp [B] at hta htb
          rw [Set.mem_singleton_iff] at hta htb
          have hsub : (⟨χ₁.1, Finset.mem_of_mem_erase χ₁.2⟩ : { χ // χ ∈ E.crossings }) =
              ⟨χ₂.1, Finset.mem_of_mem_erase χ₂.2⟩ := Sum.inr.inj (hta.symm.trans htb)
          exact hχne (congrArg (Subtype.val : { χ // χ ∈ E.crossings } → Sym2 (Sym2 V)) hsub)
    · intro a b hadj
      cases a with
      | inl u₁ =>
        cases b with
        | inl u₂ =>
          have hGadj : G.Adj u₁ u₂ := (SimpleGraph.deleteEdges_adj.mp hadj.1).1
          have hnot_wz : s(u₁, u₂) ≠ s(w, z) := (SimpleGraph.deleteEdges_adj.mp hadj.1).2
          by_cases hvy : s(u₁, u₂) = s(v, y)
          · have hvy_ne : y ≠ v := (crossing_endpoints_distinct E.valid hχ).1.symm
            rcases Sym2.eq_iff.mp hvy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h1; subst h2
              exact ⟨Sum.inr ⟨χ₀, hχ⟩, by simp [B], Sum.inl u₂, by simp [B, hvy_ne],
                ⟨s(u₁, u₂), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩
            · subst h1; subst h2
              exact ⟨Sum.inl u₁, by simp [B, hvy_ne], Sum.inr ⟨χ₀, hχ⟩, by simp [B],
                ⟨s(u₂, u₁), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩
          · have hnotE : ∀ χ ∈ E.crossings, s(u₁, u₂) ∉ χ := by
              intro χ hχE hmem
              by_cases heq : χ = χ₀
              · subst heq
                rcases Sym2.mem_iff.mp hmem with h1 | h2
                · exact hvy h1
                · exact hnot_wz h2
              · exact hadj.2 χ (Finset.mem_erase.mpr ⟨heq, hχE⟩) hmem
            refine ⟨Sum.inl u₁, ?_, Sum.inl u₂, ?_, ⟨hGadj, hnotE⟩⟩
            · dsimp [B]; split_ifs with h <;> simp [h]
            · dsimp [B]; split_ifs with h <;> simp [h]
        | inr χ₂ =>
          refine ⟨Sum.inl u₁, ?_, Sum.inr ⟨χ₂.1, Finset.mem_of_mem_erase χ₂.2⟩, rfl, hadj⟩
          dsimp [B]; split_ifs with h <;> simp [h]
      | inr χ₁ =>
        cases b with
        | inl u₂ =>
          refine ⟨Sum.inr ⟨χ₁.1, Finset.mem_of_mem_erase χ₁.2⟩, rfl, Sum.inl u₂, ?_, hadj⟩
          dsimp [B]; split_ifs with h <;> simp [h]
        | inr _ => exact hadj.elim
  have hplan' : (planarization (G.deleteEdges {s(w, z)}) X').IsTopologicallyPlanar := by
    rw [SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar]
    exact ((SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar _).mp
      E.planar_planarization).of_isMinor hminor
  exact ⟨X', hvalid', hplan'⟩

/-- The crossing set of `deleteEdgeEmbedding E hχ` is `E.crossings.erase s(s(v, y), s(w, z))`. -/
theorem deleteEdgeEmbedding_crossings [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) {v y w z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) :
    (deleteEdgeEmbedding E hχ).crossings = E.crossings.erase s(s(v, y), s(w, z)) := by rfl

/-- Contracting two vertices `a` and `b` belonging to DIFFERENT crossing edges of a crossing
`χ₀ = {e_{a a'}, e_{b b'}} ∈ E.crossings` yields a valid `OnePlanarEmbedding` of `G / ab` with
crossing set `updateCrossings G E.crossings a b hab` (`< E.crossings.card`). -/
noncomputable def contractEmbedding [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (E : OnePlanarEmbedding G) {a a' b b' : V}
    (hχ₀ : s(s(a, a'), s(b, b')) ∈ E.crossings) :
    { hab : a ≠ b //
      ∃ E' : OnePlanarEmbedding (contractSimpleGraph G a b hab),
        E'.crossings = updateCrossings G E.crossings a b hab } := by
  classical
  let χ₀ : Sym2 (Sym2 V) := s(s(a, a'), s(b, b'))
  have hab : a ≠ b := (crossing_endpoints_distinct E.valid hχ₀).2.2.1
  let q := contractMap a b hab
  let S := survivingCrossings G E.crossings a b
  let X' := updateCrossings G E.crossings a b hab
  have hsurv_prop : ∀ {χ : Sym2 (Sym2 V)}, χ ∈ S →
      χ ∈ E.crossings ∧ ¬ (a ∈ crossingVertices χ ∧ b ∈ crossingVertices χ) ∧
      ¬ HasParallelConflict G a b χ :=
    fun h ↦ (mem_survivingCrossings_iff G E.crossings a b).mp h
  have hmap_edge_adj : ∀ {χ : Sym2 (Sym2 V)} (hχ : χ ∈ S) {e : Sym2 V}, e ∈ χ →
      e.map q ∈ (contractSimpleGraph G a b hab).edgeSet := by
    intro χ hχ e he
    obtain ⟨hχE, hnotab, _⟩ := hsurv_prop hχ
    obtain ⟨e₁, e₂, hp, he₁, he₂, _⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχE)
    have heG : e ∈ G.edgeSet := by
      rw [hp, Sym2.mem_iff] at he; rcases he with rfl | rfl <;> assumption
    induction e using Sym2.ind with | _ u v =>
    have hquv : q u ≠ q v := by
      intro heqq
      rcases (contractMap_eq_iff hab).mp heqq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heG.ne rfl
      · exact hnotab ⟨mem_crossingVertices_iff.mpr ⟨s(u, v), he, Sym2.mem_mk_left _ _⟩,
          mem_crossingVertices_iff.mpr ⟨s(u, v), he, Sym2.mem_mk_right _ _⟩⟩
      · exact hnotab ⟨mem_crossingVertices_iff.mpr ⟨s(u, v), he, Sym2.mem_mk_right _ _⟩,
          mem_crossingVertices_iff.mpr ⟨s(u, v), he, Sym2.mem_mk_left _ _⟩⟩
    exact (contractSimpleGraph_adj_iff G hab (q u) (q v)).mpr ⟨hquv, u, v, heG, rfl, rfl⟩
  have hmap_inj_edge : ∀ {χ₁ χ₂ : Sym2 (Sym2 V)} (h₁ : χ₁ ∈ S) (h₂ : χ₂ ∈ S)
      {e₁ e₂ : Sym2 V}, e₁ ∈ χ₁ → e₂ ∈ χ₂ → e₁.map q = e₂.map q → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂ e₁ e₂ hm₁ hm₂ hmap_eq
    by_cases heq : e₁ = e₂
    · exact E.valid.eq_of_mem (hsurv_prop h₁).1 (hsurv_prop h₂).1 hm₁ (heq ▸ hm₂)
    · obtain ⟨e₁a, e₁b, hp₁, hG₁a, hG₁b, _⟩ :=
        isCrossingPair_iff.mp (E.valid.isCrossingPair (hsurv_prop h₁).1)
      obtain ⟨e₂a, e₂b, hp₂, hG₂a, hG₂b, _⟩ :=
        isCrossingPair_iff.mp (E.valid.isCrossingPair (hsurv_prop h₂).1)
      have hG₁ : e₁ ∈ G.edgeSet := by
        rw [hp₁, Sym2.mem_iff] at hm₁; rcases hm₁ with rfl | rfl <;> assumption
      have hG₂ : e₂ ∈ G.edgeSet := by
        rw [hp₂, Sym2.mem_iff] at hm₂; rcases hm₂ with rfl | rfl <;> assumption
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      change s(q u₁, q v₁) = s(q u₂, q v₂) at hmap_eq
      have hcase : ∀ {x₁ y₁ x₂ y₂ : V}, s(x₁, y₁) ∈ χ₁ → s(x₂, y₂) ∈ χ₂ →
          G.Adj x₁ y₁ → G.Adj x₂ y₂ → s(x₁, y₁) ≠ s(x₂, y₂) →
          q x₁ = q x₂ → q y₁ = q y₂ → False := by
        intro x₁ y₁ x₂ y₂ hmx₁ hmx₂ ha₁ ha₂ hne hqx hqy
        rcases (contractMap_eq_iff hab).mp hqx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (contractMap_eq_iff hab).mp hqy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne rfl
          · exact (hsurv_prop h₂).2.2 (hasParallelConflict_iff.mpr ⟨x₁, hmx₂, ha₁.ne, ha₁⟩)
          · exact (hsurv_prop h₁).2.2 (hasParallelConflict_iff.mpr ⟨x₁, hmx₁, ha₂.ne, ha₂⟩)
        · rcases (contractMap_eq_iff hab).mp hqy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hsurv_prop h₂).2.2
              (hasParallelConflict_iff.mpr ⟨y₁, Sym2.eq_swap ▸ hmx₂, ha₁.ne.symm, ha₁.symm⟩)
          · exact ha₁.ne rfl
          · exact (hsurv_prop h₁).2.1
              ⟨mem_crossingVertices_iff.mpr ⟨_, hmx₁, Sym2.mem_mk_left _ _⟩,
               mem_crossingVertices_iff.mpr ⟨_, hmx₁, Sym2.mem_mk_right _ _⟩⟩
        · rcases (contractMap_eq_iff hab).mp hqy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hsurv_prop h₁).2.2
              (hasParallelConflict_iff.mpr ⟨y₁, Sym2.eq_swap ▸ hmx₁, ha₂.ne.symm, ha₂.symm⟩)
          · exact (hsurv_prop h₁).2.1
              ⟨mem_crossingVertices_iff.mpr ⟨_, hmx₁, Sym2.mem_mk_right _ _⟩,
               mem_crossingVertices_iff.mpr ⟨_, hmx₁, Sym2.mem_mk_left _ _⟩⟩
          · exact ha₁.ne rfl
      rcases Sym2.eq_iff.mp hmap_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hcase hm₁ hm₂ hG₁ hG₂ heq h1 h2).elim
      · exact (hcase hm₁ (Sym2.eq_swap ▸ hm₂) hG₁ hG₂.symm
          (by rw [Sym2.eq_swap (a := v₂) (b := u₂)]; exact heq) h1 h2).elim
  have hvalid' : IsOnePlanarCrossingSet (contractSimpleGraph G a b hab) X' := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ' hχ' ↦ ?_, fun χ₁' h₁' χ₂' h₂' e' he₁' he₂' ↦ ?_⟩
    · obtain ⟨χ, hχS, rfl⟩ := Finset.mem_image.mp hχ'
      obtain ⟨hχE, hnotab, _⟩ := hsurv_prop hχS
      obtain ⟨e₁, e₂, hp, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχE)
      refine isCrossingPair_iff.mpr ⟨e₁.map q, e₂.map q, by rw [hp]; rfl,
        hmap_edge_adj hχS (hp ▸ Sym2.mem_mk_left _ _),
        hmap_edge_adj hχS (hp ▸ Sym2.mem_mk_right _ _), fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
      obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hw₁
      obtain ⟨u₂, hu₂, hqu⟩ := Sym2.mem_map.mp hw₂
      rcases (contractMap_eq_iff hab).mp hqu with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj u₂ ⟨hu₁, hu₂⟩
      · exact hnotab ⟨mem_crossingVertices_iff.mpr ⟨e₂, hp ▸ Sym2.mem_mk_right _ _, hu₂⟩,
          mem_crossingVertices_iff.mpr ⟨e₁, hp ▸ Sym2.mem_mk_left _ _, hu₁⟩⟩
      · exact hnotab ⟨mem_crossingVertices_iff.mpr ⟨e₁, hp ▸ Sym2.mem_mk_left _ _, hu₁⟩,
          mem_crossingVertices_iff.mpr ⟨e₂, hp ▸ Sym2.mem_mk_right _ _, hu₂⟩⟩
    · obtain ⟨χ₁, hχ₁, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨χ₂, hχ₂, rfl⟩ := Finset.mem_image.mp h₂'
      obtain ⟨e₁, hm₁, rfl⟩ := Sym2.mem_map.mp he₁'
      obtain ⟨e₂, hm₂, hmeq⟩ := Sym2.mem_map.mp he₂'
      rw [hmap_inj_edge hχ₁ hχ₂ hm₁ hm₂ hmeq.symm]
  have hmap_inj_S : Set.InjOn (Sym2.map (Sym2.map q)) (S : Set (Sym2 (Sym2 V))) := by
    intro χ₁ h₁ χ₂ h₂ hmap_eq
    obtain ⟨e₁, e₂, hp, _, _, _⟩ :=
      isCrossingPair_iff.mp (E.valid.isCrossingPair (hsurv_prop h₁).1)
    have hm₁ : e₁ ∈ χ₁ := hp ▸ Sym2.mem_mk_left _ _
    have hm₁' : e₁.map q ∈ (χ₂.map (Sym2.map q)) := hmap_eq ▸ Sym2.mem_map.mpr ⟨e₁, hm₁, rfl⟩
    obtain ⟨e₂', hm₂', heq⟩ := Sym2.mem_map.mp hm₁'
    exact hmap_inj_edge h₁ h₂ hm₁ hm₂' heq.symm
  let isSplit (χ : Sym2 (Sym2 V)) : Prop :=
    a ∈ crossingVertices χ ∧ b ∈ crossingVertices χ ∧ s(a, b) ∉ χ
  let isSelfLoop (χ : Sym2 (Sym2 V)) : Prop := s(a, b) ∈ χ
  have h_other_end : ∀ (χ : { χ // χ ∈ E.crossings }),
      ¬ (χ.1 ∈ S) → ¬ isSplit χ.1 →
      ∃ (c d : V), s(c, d) ∈ χ.1 ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
        (isSelfLoop χ.1 → χ.1 = s(s(a, b), s(c, d))) ∧
        (¬ isSelfLoop χ.1 → ∃ u : V, u ≠ a ∧ u ≠ b ∧ G.Adj u a ∧ χ.1 = s(s(u, b), s(c, d))) := by
    intro χ hnotS hnotSplit
    have hcases : (a ∈ crossingVertices χ.1 ∧ b ∈ crossingVertices χ.1) ∨
        HasParallelConflict G a b χ.1 := by
      by_contra hneither
      push Not at hneither
      exact hnotS ((mem_survivingCrossings_iff G E.crossings a b).mpr
        ⟨χ.2, fun h ↦ hneither.1 h.1 h.2, hneither.2⟩)
    obtain ⟨e₁, e₂, hp, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair χ.2)
    by_cases hsl : s(a, b) ∈ χ.1
    · have hother : ∃ e' : Sym2 V, χ.1 = s(s(a, b), e') ∧ ∀ w, ¬ (w ∈ s(a, b) ∧ w ∈ e') := by
        rw [hp, Sym2.mem_iff] at hsl
        rcases hsl with h1 | h2
        · exact ⟨e₂, by rw [hp, h1], h1 ▸ hdisj⟩
        · exact ⟨e₁, by rw [hp, h2, Sym2.eq_swap], fun w ⟨hw1, hw2⟩ ↦ hdisj w ⟨hw2, h2 ▸ hw1⟩⟩
      obtain ⟨e', hp', hdisj'⟩ := hother
      induction e' using Sym2.ind with | _ c d =>
      refine ⟨c, d, hp' ▸ Sym2.mem_mk_right _ _,
        fun h ↦ hdisj' c ⟨h ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩,
        fun h ↦ hdisj' c ⟨h ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩,
        fun h ↦ hdisj' d ⟨h ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩,
        fun h ↦ hdisj' d ⟨h ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩,
        fun _ ↦ hp', fun h ↦ (h hsl).elim⟩
    · have hnotab : ¬ (a ∈ crossingVertices χ.1 ∧ b ∈ crossingVertices χ.1) :=
        fun h ↦ hnotSplit ⟨h.1, h.2, hsl⟩
      have hpar : HasParallelConflict G a b χ.1 := hcases.resolve_left hnotab
      obtain ⟨u, hsuy, hua, hadj⟩ := hasParallelConflict_iff.mp hpar
      have hub : u ≠ b := by
        have hGub : s(u, b) ∈ G.edgeSet := by
          rw [hp, Sym2.mem_iff] at hsuy
          rcases hsuy with h1 | h2
          · exact h1 ▸ he₁
          · exact h2 ▸ he₂
        exact hGub.ne
      have ha_not : a ∉ crossingVertices χ.1 := fun ha ↦
        hnotab ⟨ha, mem_crossingVertices_iff.mpr ⟨s(u, b), hsuy, Sym2.mem_mk_right _ _⟩⟩
      have hother : ∃ e' : Sym2 V, χ.1 = s(s(u, b), e') ∧ ∀ w, ¬ (w ∈ s(u, b) ∧ w ∈ e') := by
        rw [hp, Sym2.mem_iff] at hsuy
        rcases hsuy with h1 | h2
        · exact ⟨e₂, by rw [hp, h1], h1 ▸ hdisj⟩
        · exact ⟨e₁, by rw [hp, h2, Sym2.eq_swap], fun w ⟨hw1, hw2⟩ ↦ hdisj w ⟨hw2, h2 ▸ hw1⟩⟩
      obtain ⟨e', hp', hdisj'⟩ := hother
      induction e' using Sym2.ind with | _ c d =>
      have hca : c ≠ a := fun h ↦ ha_not (mem_crossingVertices_iff.mpr
        ⟨s(c, d), hp' ▸ Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩)
      have hcb : c ≠ b := fun h ↦ hdisj' c ⟨h ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      have hda : d ≠ a := fun h ↦ ha_not (mem_crossingVertices_iff.mpr
        ⟨s(c, d), hp' ▸ Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩)
      have hdb : d ≠ b := fun h ↦ hdisj' d ⟨h ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
      exact ⟨c, d, hp' ▸ Sym2.mem_mk_right _ _, hca, hcb, hda, hdb,
        fun h ↦ (hsl h).elim, fun _ ↦ ⟨u, hua, hub, hadj, hp'⟩⟩
  let absorbVert (χ : { χ // χ ∈ E.crossings }) : Option (ContractVert V b) :=
    if hS : χ.1 ∈ S then none
    else if hSp : isSplit χ.1 then some (contractedNode a b hab)
    else
      let hd := h_other_end χ hS hSp
      some ⟨hd.choose, hd.choose_spec.choose_spec.2.2.1⟩
  have habsorb_adj : ∀ (χ : { χ // χ ∈ E.crossings }) (u : ContractVert V b),
      absorbVert χ = some u →
      (u = contractedNode a b hab ∧ isSplit χ.1) ∨
        (u.1 ≠ a ∧ ∃ e ∈ χ.1, u.1 ∈ e) := by
    intro χ u hu
    dsimp only [absorbVert] at hu
    by_cases hS : χ.1 ∈ S
    · simp only [hS, ↓reduceDIte] at hu
      exact absurd hu (by simp)
    · simp only [hS, ↓reduceDIte] at hu
      by_cases hSp : isSplit χ.1
      · simp only [hSp, ↓reduceDIte] at hu
        exact Or.inl ⟨(Option.some.inj hu).symm, hSp⟩
      · simp only [hSp, ↓reduceDIte] at hu
        right
        have hu' := Option.some.inj hu
        have hd := (h_other_end χ hS hSp).choose_spec.choose_spec
        refine ⟨?_, s((h_other_end χ hS hSp).choose, (h_other_end χ hS hSp).choose_spec.choose),
          hd.1, ?_⟩
        · rw [← hu']; exact hd.2.1
        · rw [← hu']; exact Sym2.mem_mk_left _ _
  let B : (ContractVert V b ⊕ { χ' // χ' ∈ X' }) → Set (V ⊕ { χ // χ ∈ E.crossings }) := fun x ↦
    match x with
    | Sum.inl u =>
        { t | (∃ v : V, t = Sum.inl v ∧ q v = u) ∨
              (∃ χ : { χ // χ ∈ E.crossings }, t = Sum.inr χ ∧ absorbVert χ = some u) }
    | Sum.inr χ' =>
        { t | ∃ χ : { χ // χ ∈ E.crossings },
            t = Sum.inr χ ∧ χ.1 ∈ S ∧ χ.1.map (Sym2.map q) = χ'.1 }
  have hχ₀_split : isSplit χ₀ := by
    have hd := crossing_endpoints_distinct E.valid hχ₀
    refine ⟨mem_crossingVertices_iff.mpr ⟨s(a, a'), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩,
      mem_crossingVertices_iff.mpr ⟨s(b, b'), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩,
      fun hmem ↦ ?_⟩
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact hd.2.2.2.2.1 h.symm
      · exact hd.1 h
    · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hd.2.2.1 h
      · exact hd.2.2.2.1 h
  have hχ₀_notS : χ₀ ∉ S := fun hS ↦ (hsurv_prop hS).2.1 ⟨hχ₀_split.1, hχ₀_split.2.1⟩
  have hminor : SimpleGraph.IsMinor (planarization (contractSimpleGraph G a b hab) X')
      (planarization G E.crossings) := by
    refine (SimpleGraph.isMinor_iff _ _).mpr ⟨B, ?_, ?_, ?_, ?_⟩
    · intro x
      cases x with
      | inl u =>
        exact ⟨Sum.inl u.1, Or.inl ⟨u.1, rfl, contractMap_of_ne hab u.2⟩⟩
      | inr χ' =>
        obtain ⟨χ, hχS, hmap⟩ := Finset.mem_image.mp χ'.2
        exact ⟨Sum.inr ⟨χ, (hsurv_prop hχS).1⟩, ⟨⟨χ, (hsurv_prop hχS).1⟩, rfl, hχS, hmap⟩⟩
    · intro x
      cases x with
      | inl u =>
        refine @SimpleGraph.Connected.mk _ _ (fun t₁ t₂ ↦ ?_)
          ⟨⟨Sum.inl u.1, Or.inl ⟨u.1, rfl, contractMap_of_ne hab u.2⟩⟩⟩
        have hreach_center : ∀ t : B (Sum.inl u),
            (planarization G E.crossings |>.induce (B (Sum.inl u))).Reachable
              ⟨Sum.inl u.1, Or.inl ⟨u.1, rfl, contractMap_of_ne hab u.2⟩⟩ t := by
          rintro ⟨t, ht⟩
          rcases ht with ⟨v, rfl, hqv⟩ | ⟨χ, rfl, hχu⟩
          · by_cases hv : v = u.1
            · subst hv; exact SimpleGraph.Reachable.refl _
            · have huv : v = b ∧ u = contractedNode a b hab := by
                have hqv' : q v = q u.1 := hqv.trans (contractMap_of_ne hab u.2).symm
                rcases (contractMap_eq_iff hab).mp hqv' with h | ⟨_, h2⟩ | ⟨hv1, h2⟩
                · exact (hv h).elim
                · exact (u.2 h2).elim
                · exact ⟨hv1, Subtype.ext h2⟩
              rcases huv with ⟨hv_eq, hu_eq⟩
              have hχ₀_in : Sum.inr ⟨χ₀, hχ₀⟩ ∈ B (Sum.inl u) := by
                refine Or.inr ⟨⟨χ₀, hχ₀⟩, rfl, ?_⟩
                rw [hu_eq]
                simp [absorbVert, hχ₀_notS, hχ₀_split]
              have hu_val : u.1 = a := congrArg Subtype.val hu_eq
              have h1 : (planarization G E.crossings).Adj (Sum.inl u.1) (Sum.inr ⟨χ₀, hχ₀⟩) := by
                rw [hu_val]; exact ⟨s(a, a'), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
              have h2 : (planarization G E.crossings).Adj (Sum.inr ⟨χ₀, hχ₀⟩) (Sum.inl v) := by
                rw [hv_eq]; exact ⟨s(b, b'), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
              have h1' : ((planarization G E.crossings).induce (B (Sum.inl u))).Adj
                  ⟨Sum.inl u.1, Or.inl ⟨u.1, rfl, contractMap_of_ne hab u.2⟩⟩
                  ⟨Sum.inr ⟨χ₀, hχ₀⟩, hχ₀_in⟩ := h1
              have h2' : ((planarization G E.crossings).induce (B (Sum.inl u))).Adj
                  ⟨Sum.inr ⟨χ₀, hχ₀⟩, hχ₀_in⟩ ⟨Sum.inl v, Or.inl ⟨v, rfl, hqv⟩⟩ := h2
              exact h1'.reachable.trans h2'.reachable
          · rcases habsorb_adj χ u hχu with ⟨hu_eq, hSp⟩ | ⟨_, hmem⟩
            · have hu_val : u.1 = a := congrArg Subtype.val hu_eq
              have h1 : (planarization G E.crossings).Adj (Sum.inl u.1) (Sum.inr χ) := by
                rw [hu_val]; exact mem_crossingVertices_iff.mp hSp.1
              exact SimpleGraph.Adj.reachable h1
            · exact SimpleGraph.Adj.reachable hmem
        exact (hreach_center t₁).symm.trans (hreach_center t₂)
      | inr χ' =>
        have hne_B : (B (Sum.inr χ')).Nonempty := by
          obtain ⟨χ, hχS, hmap⟩ := Finset.mem_image.mp χ'.2
          exact ⟨Sum.inr ⟨χ, (hsurv_prop hχS).1⟩, ⟨χ, (hsurv_prop hχS).1⟩, rfl, hχS, hmap⟩
        refine @SimpleGraph.Connected.mk _ _ (fun t₁ t₂ ↦ ?_) hne_B.to_subtype
        rcases t₁ with ⟨_, χ₁, rfl, h₁S, h₁map⟩
        rcases t₂ with ⟨_, χ₂, rfl, h₂S, h₂map⟩
        have heq : χ₁ = χ₂ := Subtype.ext (hmap_inj_S h₁S h₂S (h₁map.trans h₂map.symm))
        subst heq
        exact SimpleGraph.Reachable.refl _
    · intro x y hxy
      refine Set.disjoint_left.mpr fun t htx hty ↦ ?_
      cases x with
      | inl u₁ =>
        cases y with
        | inl u₂ =>
          have hu : u₁ ≠ u₂ := fun h ↦ hxy (congrArg Sum.inl h)
          rcases htx with ⟨v₁, rfl, hqv₁⟩ | ⟨χ₁, rfl, hχ₁⟩ <;>
            rcases hty with ⟨v₂, hv, hqv₂⟩ | ⟨χ₂, hχ, hχ₂⟩
          · exact hu (hqv₁.symm.trans (Sum.inl.inj hv ▸ hqv₂))
          · exact Sum.inl_ne_inr hχ
          · exact Sum.inr_ne_inl hv
          · exact hu (Option.some.inj (hχ₁.symm.trans (Sum.inr.inj hχ ▸ hχ₂)))
        | inr χ' =>
          rcases htx with ⟨v₁, rfl, _⟩ | ⟨χ₁, rfl, hχ₁⟩ <;>
            rcases hty with ⟨χ₂, hχ, hχ₂S, _⟩
          · exact Sum.inl_ne_inr hχ
          · have heq := Sum.inr.inj hχ
            subst heq
            simp [absorbVert, hχ₂S] at hχ₁
      | inr χ' =>
        cases y with
        | inl u₂ =>
          rcases htx with ⟨χ₁, rfl, hχ₁S, _⟩
          rcases hty with ⟨v₂, hv, _⟩ | ⟨χ₂, hχ, hχ₂⟩
          · exact Sum.inr_ne_inl hv
          · have heq := Sum.inr.inj hχ
            subst heq
            simp [absorbVert, hχ₁S] at hχ₂
        | inr χ'' =>
          rcases htx with ⟨χ₁, rfl, _, hmap₁⟩
          rcases hty with ⟨χ₂, hχ, _, hmap₂⟩
          have heq := Sum.inr.inj hχ
          subst heq
          exact hxy (congrArg Sum.inr (Subtype.ext (hmap₁.symm.trans hmap₂)))
    · intro x y hadj
      cases x with
      | inl u₁ =>
        cases y with
        | inl u₂ =>
          have hne_u : u₁ ≠ u₂ := hadj.1.ne
          obtain ⟨_, v₁, v₂, hGv, hqv₁, hqv₂⟩ := (contractSimpleGraph_adj_iff G hab u₁ u₂).mp hadj.1
          have hnot_surv : ∀ χ ∈ S, s(v₁, v₂) ∉ χ := fun χ hχS hmem ↦ by
            have hmem' : s(u₁, u₂) ∈ χ.map (Sym2.map q) := by
              refine Sym2.mem_map.mpr ⟨s(v₁, v₂), hmem, ?_⟩
              change s(contractMap a b hab v₁, contractMap a b hab v₂) = s(u₁, u₂)
              rw [hqv₁, hqv₂]
            exact hadj.2 _ (Finset.mem_image.mpr ⟨χ, hχS, rfl⟩) hmem'
          have hbridge_edge : ∀ {p₁ p₂ : V}, G.Adj p₁ p₂ → q p₁ = u₁ → q p₂ = u₂ →
              (∀ χ ∈ S, s(p₁, p₂) ∉ χ) →
              ∃ t₁ ∈ B (Sum.inl u₁), ∃ t₂ ∈ B (Sum.inl u₂),
                (planarization G E.crossings).Adj t₁ t₂ := by
            intro p₁ p₂ hGp hqp₁ hqp₂ hnotS_p
            by_cases hex : ∃ χ ∈ E.crossings, s(p₁, p₂) ∈ χ
            · obtain ⟨χ, hχE, hmem⟩ := hex
              have hχnotS : χ ∉ S := fun hS ↦ hnotS_p χ hS hmem
              by_cases hSp : isSplit χ
              · have hab_in : a ∈ s(p₁, p₂) ∨ b ∈ s(p₁, p₂) := by
                  obtain ⟨e₁, e₂, hp, _, _, _⟩ :=
                    isCrossingPair_iff.mp (E.valid.isCrossingPair hχE)
                  have hother : (a ∈ e₁ ∧ b ∈ e₂) ∨ (a ∈ e₂ ∧ b ∈ e₁) := by
                    obtain ⟨ea, hea, haa⟩ := mem_crossingVertices_iff.mp hSp.1
                    obtain ⟨eb, heb, hbb⟩ := mem_crossingVertices_iff.mp hSp.2.1
                    rw [hp, Sym2.mem_iff] at hea heb
                    rcases hea with h1a | h2a <;> rcases heb with h1b | h2b
                    · exfalso
                      subst h1a
                      have hab_e : ea = eb := h1b.symm
                      subst hab_e
                      induction ea using Sym2.ind with | _ r₁ r₂ =>
                      have hset : s(r₁, r₂) = s(a, b) := by
                        rcases Sym2.mem_iff.mp haa with rfl | rfl <;>
                          rcases Sym2.mem_iff.mp hbb with rfl | rfl
                        · exact (hab rfl).elim
                        · rfl
                        · exact Sym2.eq_swap
                        · exact (hab rfl).elim
                      exact hSp.2.2 (hset ▸ hp ▸ Sym2.mem_mk_left _ _)
                    · exact Or.inl ⟨h1a ▸ haa, h2b ▸ hbb⟩
                    · exact Or.inr ⟨h2a ▸ haa, h1b ▸ hbb⟩
                    · exfalso
                      subst h2a
                      have hab_e : ea = eb := h2b.symm
                      subst hab_e
                      induction ea using Sym2.ind with | _ r₁ r₂ =>
                      have hset : s(r₁, r₂) = s(a, b) := by
                        rcases Sym2.mem_iff.mp haa with rfl | rfl <;>
                          rcases Sym2.mem_iff.mp hbb with rfl | rfl
                        · exact (hab rfl).elim
                        · rfl
                        · exact Sym2.eq_swap
                        · exact (hab rfl).elim
                      exact hSp.2.2 (hset ▸ hp ▸ Sym2.mem_mk_right _ _)
                  rw [hp, Sym2.mem_iff] at hmem
                  rcases hmem with rfl | rfl
                  · rcases hother with ⟨ha1, _⟩ | ⟨_, hb1⟩
                    · exact Or.inl ha1
                    · exact Or.inr hb1
                  · rcases hother with ⟨_, hb2⟩ | ⟨ha2, _⟩
                    · exact Or.inr hb2
                    · exact Or.inl ha2
                have hχ_in : Sum.inr ⟨χ, hχE⟩ ∈ B (Sum.inl (contractedNode a b hab)) :=
                  Or.inr ⟨⟨χ, hχE⟩, rfl, by simp [absorbVert, hχnotS, hSp]⟩
                rcases hab_in with ha_m | hb_m
                · rcases Sym2.mem_iff.mp ha_m with rfl | rfl
                  · have hu₁_eq : u₁ = contractedNode a b hab :=
                      hqp₁.symm.trans (contractMap_left hab)
                    refine ⟨Sum.inr ⟨χ, hχE⟩, hu₁_eq ▸ hχ_in, Sum.inl p₂,
                      Or.inl ⟨p₂, rfl, hqp₂⟩, ⟨s(a, p₂), hmem, Sym2.mem_mk_right _ _⟩⟩
                  · have hu₂_eq : u₂ = contractedNode a b hab :=
                      hqp₂.symm.trans (contractMap_left hab)
                    refine ⟨Sum.inl p₁, Or.inl ⟨p₁, rfl, hqp₁⟩, Sum.inr ⟨χ, hχE⟩,
                      hu₂_eq ▸ hχ_in, ⟨s(p₁, a), hmem, Sym2.mem_mk_left _ _⟩⟩
                · rcases Sym2.mem_iff.mp hb_m with rfl | rfl
                  · have hu₁_eq : u₁ = contractedNode a b hab :=
                      hqp₁.symm.trans (contractMap_right hab)
                    refine ⟨Sum.inr ⟨χ, hχE⟩, hu₁_eq ▸ hχ_in, Sum.inl p₂,
                      Or.inl ⟨p₂, rfl, hqp₂⟩, ⟨s(b, p₂), hmem, Sym2.mem_mk_right _ _⟩⟩
                  · have hu₂_eq : u₂ = contractedNode a b hab :=
                      hqp₂.symm.trans (contractMap_right hab)
                    refine ⟨Sum.inl p₁, Or.inl ⟨p₁, rfl, hqp₁⟩, Sum.inr ⟨χ, hχE⟩,
                      hu₂_eq ▸ hχ_in, ⟨s(p₁, b), hmem, Sym2.mem_mk_left _ _⟩⟩
              · have hd := h_other_end ⟨χ, hχE⟩ hχnotS hSp
                set c := hd.choose
                set d := hd.choose_spec.choose
                have hspec := hd.choose_spec.choose_spec
                have hcd_mem : s(c, d) ∈ χ := hspec.1
                have hcb : c ≠ b := hspec.2.2.1
                have hχ_in_c : Sum.inr ⟨χ, hχE⟩ ∈ B (Sum.inl ⟨c, hcb⟩) :=
                  Or.inr ⟨⟨χ, hχE⟩, rfl, by simp [absorbVert, hχnotS, hSp, c]⟩
                by_cases hcd_eq : s(p₁, p₂) = s(c, d)
                · rcases Sym2.eq_iff.mp hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hu₁_eq : u₁ = ⟨c, hcb⟩ := hqp₁.symm.trans (contractMap_of_ne hab hcb)
                    refine ⟨Sum.inr ⟨χ, hχE⟩, hu₁_eq ▸ hχ_in_c, Sum.inl d,
                      Or.inl ⟨d, rfl, hqp₂⟩, ⟨s(c, d), hcd_mem, Sym2.mem_mk_right _ _⟩⟩
                  · have hu₂_eq : u₂ = ⟨c, hcb⟩ := hqp₂.symm.trans (contractMap_of_ne hab hcb)
                    refine ⟨Sum.inl d, Or.inl ⟨d, rfl, hqp₁⟩, Sum.inr ⟨χ, hχE⟩,
                      hu₂_eq ▸ hχ_in_c, ⟨s(c, d), hcd_mem, Sym2.mem_mk_right _ _⟩⟩
                · by_cases hsl : isSelfLoop χ
                  · have hχeq : χ = s(s(a, b), s(c, d)) := hspec.2.2.2.2.2.1 hsl
                    rw [hχeq, Sym2.mem_iff] at hmem
                    have hab_eq : s(p₁, p₂) = s(a, b) := hmem.resolve_right hcd_eq
                    rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact (hne_u (hqp₁.symm.trans ((contractMap_left hab).trans
                        ((contractMap_right hab).symm.trans hqp₂)))).elim
                    · exact (hne_u (hqp₁.symm.trans ((contractMap_right hab).trans
                        ((contractMap_left hab).symm.trans hqp₂)))).elim
                  · obtain ⟨u, hua, hub, hadj_ua, hχeq⟩ := hspec.2.2.2.2.2.2 hsl
                    have hχeq' : χ = s(s(u, b), s(c, d)) := hχeq
                    rw [hχeq', Sym2.mem_iff] at hmem
                    have hub_eq : s(p₁, p₂) = s(u, b) := hmem.resolve_right hcd_eq
                    have hnotS_ua : ∀ χ' ∈ S, s(u, a) ∉ χ' := fun χ' hχ'S hm' ↦ by
                      have hmem' : s(u₁, u₂) ∈ χ'.map (Sym2.map q) := by
                        refine Sym2.mem_map.mpr ⟨s(u, a), hm', ?_⟩
                        change s(q u, q a) = s(u₁, u₂)
                        rcases Sym2.eq_iff.mp hub_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · dsimp only [q] at hqp₁ hqp₂ ⊢
                          rw [hqp₁, contractMap_left hab, ← contractMap_right hab, hqp₂]
                        · dsimp only [q] at hqp₁ hqp₂ ⊢
                          rw [hqp₂, contractMap_left hab, ← contractMap_right hab, hqp₁,
                            Sym2.eq_swap]
                      exact hadj.2 _ (Finset.mem_image.mpr ⟨χ', hχ'S, rfl⟩) hmem'
                    have hqu_qa : (q u = u₁ ∧ q a = u₂) ∨ (q u = u₂ ∧ q a = u₁) := by
                      rcases Sym2.eq_iff.mp hub_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact Or.inl ⟨hqp₁, (contractMap_left hab).trans
                          ((contractMap_right hab).symm.trans hqp₂)⟩
                      · exact Or.inr ⟨hqp₂, (contractMap_left hab).trans
                          ((contractMap_right hab).symm.trans hqp₁)⟩
                    by_cases hex_ua : ∃ χ' ∈ E.crossings, s(u, a) ∈ χ'
                    · obtain ⟨χ', hχ'E, hm'⟩ := hex_ua
                      have hχ'notS : χ' ∉ S := fun hS ↦ hnotS_ua χ' hS hm'
                      have hSp' : isSplit χ' := by
                        have hboth : a ∈ crossingVertices χ' ∧ b ∈ crossingVertices χ' := by
                          by_cases hpar : HasParallelConflict G a b χ'
                          · obtain ⟨u', hsu'b, _, _⟩ := hasParallelConflict_iff.mp hpar
                            exact ⟨mem_crossingVertices_iff.mpr
                                ⟨s(u, a), hm', Sym2.mem_mk_right _ _⟩,
                              mem_crossingVertices_iff.mpr
                                ⟨s(u', b), hsu'b, Sym2.mem_mk_right _ _⟩⟩
                          · by_contra hnb
                            exact hχ'notS ((mem_survivingCrossings_iff G E.crossings a b).mpr
                              ⟨hχ'E, hnb, hpar⟩)
                        refine ⟨hboth.1, hboth.2, fun hab_m ↦ ?_⟩
                        obtain ⟨e₁, e₂, hp', _, _, hdisj'⟩ :=
                          isCrossingPair_iff.mp (E.valid.isCrossingPair hχ'E)
                        rw [hp', Sym2.mem_iff] at hm' hab_m
                        rcases hm' with h1 | h2 <;> rcases hab_m with h3 | h4
                        · rcases Sym2.eq_iff.mp (h1.trans h3.symm) with ⟨h, _⟩ | ⟨h, _⟩
                          · exact hua h
                          · exact hub h
                        · exact hdisj' a ⟨h1 ▸ Sym2.mem_mk_right _ _, h4 ▸ Sym2.mem_mk_left _ _⟩
                        · exact hdisj' a ⟨h3 ▸ Sym2.mem_mk_left _ _, h2 ▸ Sym2.mem_mk_right _ _⟩
                        · rcases Sym2.eq_iff.mp (h2.trans h4.symm) with ⟨h, _⟩ | ⟨h, _⟩
                          · exact hua h
                          · exact hub h
                      have hχ'_in : Sum.inr ⟨χ', hχ'E⟩ ∈ B (Sum.inl (contractedNode a b hab)) :=
                        Or.inr ⟨⟨χ', hχ'E⟩, rfl, by simp [absorbVert, hχ'notS, hSp']⟩
                      rcases hqu_qa with ⟨hqu1, hqa2⟩ | ⟨hqu2, hqa1⟩
                      · have hu₂_eq : u₂ = contractedNode a b hab :=
                          hqa2.symm.trans (contractMap_left hab)
                        exact ⟨Sum.inl u, Or.inl ⟨u, rfl, hqu1⟩, Sum.inr ⟨χ', hχ'E⟩,
                          hu₂_eq ▸ hχ'_in, ⟨s(u, a), hm', Sym2.mem_mk_left _ _⟩⟩
                      · have hu₁_eq : u₁ = contractedNode a b hab :=
                          hqa1.symm.trans (contractMap_left hab)
                        exact ⟨Sum.inr ⟨χ', hχ'E⟩, hu₁_eq ▸ hχ'_in, Sum.inl u,
                          Or.inl ⟨u, rfl, hqu2⟩, ⟨s(u, a), hm', Sym2.mem_mk_left _ _⟩⟩
                    · push Not at hex_ua
                      rcases hqu_qa with ⟨hqu1, hqa2⟩ | ⟨hqu2, hqa1⟩
                      · exact ⟨Sum.inl u, Or.inl ⟨u, rfl, hqu1⟩, Sum.inl a,
                          Or.inl ⟨a, rfl, hqa2⟩, ⟨hadj_ua, hex_ua⟩⟩
                      · exact ⟨Sum.inl a, Or.inl ⟨a, rfl, hqa1⟩, Sum.inl u,
                          Or.inl ⟨u, rfl, hqu2⟩,
                          ⟨hadj_ua.symm, fun χ' hχ' hm ↦ hex_ua χ' hχ' (Sym2.eq_swap ▸ hm)⟩⟩
            · push Not at hex
              exact ⟨Sum.inl p₁, Or.inl ⟨p₁, rfl, hqp₁⟩, Sum.inl p₂, Or.inl ⟨p₂, rfl, hqp₂⟩,
                ⟨hGp, hex⟩⟩
          exact hbridge_edge hGv hqv₁ hqv₂ hnot_surv
        | inr χ' =>
          obtain ⟨χ, hχS, hmap⟩ := Finset.mem_image.mp χ'.2
          obtain ⟨e', he'χ', hu₁e'⟩ := hadj
          rw [← hmap] at he'χ'
          obtain ⟨e, heχ, rfl⟩ := Sym2.mem_map.mp he'χ'
          obtain ⟨v, hve, hqv⟩ := Sym2.mem_map.mp hu₁e'
          exact ⟨Sum.inl v, Or.inl ⟨v, rfl, hqv⟩, Sum.inr ⟨χ, (hsurv_prop hχS).1⟩,
            ⟨⟨χ, (hsurv_prop hχS).1⟩, rfl, hχS, hmap⟩, ⟨e, heχ, hve⟩⟩
      | inr χ' =>
        cases y with
        | inl u₂ =>
          obtain ⟨χ, hχS, hmap⟩ := Finset.mem_image.mp χ'.2
          obtain ⟨e', he'χ', hu₂e'⟩ := hadj
          rw [← hmap] at he'χ'
          obtain ⟨e, heχ, rfl⟩ := Sym2.mem_map.mp he'χ'
          obtain ⟨v, hve, hqv⟩ := Sym2.mem_map.mp hu₂e'
          exact ⟨Sum.inr ⟨χ, (hsurv_prop hχS).1⟩,
            ⟨⟨χ, (hsurv_prop hχS).1⟩, rfl, hχS, hmap⟩,
            Sum.inl v, Or.inl ⟨v, rfl, hqv⟩, ⟨e, heχ, hve⟩⟩
        | inr _ => exact hadj.elim
  have hplan' : (planarization (contractSimpleGraph G a b hab) X').IsTopologicallyPlanar := by
    rw [SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar]
    exact ((SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar _).mp
      E.planar_planarization).of_isMinor hminor
  exact ⟨hab, ⟨X', hvalid', hplan'⟩, rfl⟩

/-- **Lemma 1** (`\label{lem:k-1-al-pl}`, `main.tex` lines 396–411):
Given a `$k$-almost-planar` graph `G` with `1`-planar embedding `E` (`E.crossings.card ≤ k`) and
an arbitrary crossing `χ = {e_{vy}, e_{wz}} ∈ E.crossings`, all six modified graphs
`G / vw`, `G / vz`, `G / wy`, `G / yz`, `G - e_{vy}`, and `G - e_{wz}` are `(k - 1)`-almost-planar,
and each resulting `1`-planar embedding has surviving crossings forming a proper subset of
`E.crossings`. -/
theorem lemma1_crossing_removal [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (E : OnePlanarEmbedding G) (hk : E.crossings.card ≤ k)
    {v y w z : V} (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) :
    (∃ hvw : v ≠ w, IsKAlmostPlanar (contractSimpleGraph G v w hvw) (k - 1) ∧
      survivingCrossings G E.crossings v w ⊂ E.crossings) ∧
    (∃ hvz : v ≠ z, IsKAlmostPlanar (contractSimpleGraph G v z hvz) (k - 1) ∧
      survivingCrossings G E.crossings v z ⊂ E.crossings) ∧
    (∃ hwy : w ≠ y, IsKAlmostPlanar (contractSimpleGraph G w y hwy) (k - 1) ∧
      survivingCrossings G E.crossings w y ⊂ E.crossings) ∧
    (∃ hyz : y ≠ z, IsKAlmostPlanar (contractSimpleGraph G y z hyz) (k - 1) ∧
      survivingCrossings G E.crossings y z ⊂ E.crossings) ∧
    (IsKAlmostPlanar (G.deleteEdges {s(v, y)}) (k - 1) ∧
      E.crossings.erase s(s(v, y), s(w, z)) ⊂ E.crossings) ∧
    (IsKAlmostPlanar (G.deleteEdges {s(w, z)}) (k - 1) ∧
      E.crossings.erase s(s(v, y), s(w, z)) ⊂ E.crossings) := by
  have hχ_vw : s(s(v, y), s(w, z)) ∈ E.crossings := hχ
  have hχ_vz : s(s(v, y), s(z, w)) ∈ E.crossings := by rwa [Sym2.eq_swap (a := z)]
  have hχ_wy : s(s(w, z), s(y, v)) ∈ E.crossings := by
    rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
  have hχ_yz : s(s(y, v), s(z, w)) ∈ E.crossings := by
    rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
  have hχ_del_vy : s(s(w, z), s(v, y)) ∈ E.crossings := by rw [Sym2.eq_swap]; exact hχ
  have hcontract_case : ∀ {a a' b b' : V} (hmem : s(s(a, a'), s(b, b')) ∈ E.crossings),
      ∃ hab : a ≠ b, IsKAlmostPlanar (contractSimpleGraph G a b hab) (k - 1) ∧
        survivingCrossings G E.crossings a b ⊂ E.crossings := by
    intro a a' b b' hmem
    obtain ⟨hab, E', hE'⟩ := contractEmbedding E hmem
    have ha_cv : a ∈ crossingVertices s(s(a, a'), s(b, b')) :=
      mem_crossingVertices_iff.mpr ⟨s(a, a'), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have hb_cv : b ∈ crossingVertices s(s(a, a'), s(b, b')) :=
      mem_crossingVertices_iff.mpr ⟨s(b, b'), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    have hlt : E'.crossings.card < E.crossings.card := by
      rw [hE']
      exact card_updateCrossings_lt G hab hmem ha_cv hb_cv
    refine ⟨hab, (isKAlmostPlanar_iff_exists_onePlanarEmbedding _ _).mpr ⟨E', by omega⟩,
      survivingCrossings_ssubset_of_mem G hmem ha_cv hb_cv⟩
  refine ⟨hcontract_case hχ_vw, hcontract_case hχ_vz, hcontract_case hχ_wy, hcontract_case hχ_yz,
    ?_, ?_⟩
  · let E₁ := deleteEdgeEmbedding E hχ_del_vy
    have hcard₁ : E₁.crossings.card = E.crossings.card - 1 := by
      change (E.crossings.erase s(s(w, z), s(v, y))).card = E.crossings.card - 1
      exact Finset.card_erase_of_mem hχ_del_vy
    exact ⟨(isKAlmostPlanar_iff_exists_onePlanarEmbedding _ _).mpr ⟨E₁, by omega⟩,
      Finset.erase_ssubset hχ⟩
  · let E₂ := deleteEdgeEmbedding E hχ
    have hcard₂ : E₂.crossings.card = E.crossings.card - 1 := by
      change (E.crossings.erase s(s(v, y), s(w, z))).card = E.crossings.card - 1
      exact Finset.card_erase_of_mem hχ
    exact ⟨(isKAlmostPlanar_iff_exists_onePlanarEmbedding _ _).mpr ⟨E₂, by omega⟩,
      Finset.erase_ssubset hχ⟩

end Lemma1

/-! ### 2. Pach–Tóth (1997) Edge and Crossing Bounds for 1-Planar Graphs -/

section PachTothBounds

variable {V : Type*}

/-- Every `1`-planar embedding satisfies `2 * |X| ≤ |E(G)|` and (for `3 ≤ |V|`) both `|X| + 2 ≤ |V|`
and `|X| + 4 ≤ 2 * |V|` (`main.tex` line 616). -/
theorem onePlanarEmbedding_crossing_bound [Finite V] {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) :
    2 * E.crossings.card ≤ G.edgeSet.ncard ∧
      (3 ≤ Nat.card V → E.crossings.card + 2 ≤ Nat.card V ∧
        E.crossings.card + 4 ≤ 2 * Nat.card V) := by
  classical
  cases nonempty_fintype V
  have h2k : 2 * E.crossings.card ≤ G.edgeSet.ncard := by
    let pairEdges : { χ // χ ∈ E.crossings } → Finset (Sym2 V) := fun χ ↦ χ.1.toFinset
    have hcard2 : ∀ χ : { χ // χ ∈ E.crossings }, (pairEdges χ).card = 2 := by
      intro χ
      obtain ⟨e₁, e₂, hp, _, _, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair χ.2)
      have hne : e₁ ≠ e₂ := by
        intro h
        subst h
        induction e₁ using Sym2.ind with | _ a b =>
        exact hdisj a ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      have hset : pairEdges χ = {e₁, e₂} := by
        ext e; simp [pairEdges, hp]
      rw [hset, Finset.card_pair hne]
    have hdisj_f : Set.PairwiseDisjoint (Set.univ : Set { χ // χ ∈ E.crossings }) pairEdges := by
      intro χ₁ _ χ₂ _ hne
      change Disjoint (pairEdges χ₁) (pairEdges χ₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne (Subtype.ext (E.valid.eq_of_mem χ₁.2 χ₂.2
        (Sym2.mem_toFinset.mp he₁) (Sym2.mem_toFinset.mp he₂)))
    have hsub : (Finset.univ.biUnion pairEdges) ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨χ, -, heχ⟩ := Finset.mem_biUnion.mp he
      obtain ⟨e₁, e₂, hp, he₁, he₂, _⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair χ.2)
      have hmem : e ∈ χ.1 := Sym2.mem_toFinset.mp heχ
      rw [hp, Sym2.mem_iff] at hmem
      rw [SimpleGraph.mem_edgeFinset]
      rcases hmem with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun a _ b _ hne ↦ hdisj_f (Set.mem_univ a) (Set.mem_univ b) hne)]
      at hle
    simp only [hcard2, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hle
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
    omega
  refine ⟨h2k, fun hV ↦ ?_⟩
  let B : SimpleGraph (V ⊕ { χ // χ ∈ E.crossings }) :=
    SimpleGraph.mk (fun a b ↦
      match a, b with
      | Sum.inl u, Sum.inr χ => ∃ e ∈ χ.1, u ∈ e
      | Sum.inr χ, Sum.inl u => ∃ e ∈ χ.1, u ∈ e
      | _, _ => False)
      ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
      ⟨fun a h ↦ by cases a <;> exact h⟩
  have hBle : B ≤ planarization G E.crossings := by
    intro a b h
    cases a <;> cases b
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h
  have hBplan : B.IsTopologicallyPlanar := E.planar_planarization.mono hBle
  have hBcf : B.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : B.Adj x y := hs.1 (by simp) (by simp) hxy
    have h2 : B.Adj x z := hs.1 (by simp) (by simp) hxz
    have h3 : B.Adj y z := hs.1 (by simp) (by simp) hyz
    cases x <;> cases y <;> cases z <;> simp [B] at h1 h2 h3
  have hVsum : Nat.card (V ⊕ { χ // χ ∈ E.crossings }) = Nat.card V + E.crossings.card := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := { χ // χ ∈ E.crossings }), Fintype.card_coe]
  have hBedges : B.edgeSet.ncard = 4 * E.crossings.card := by
    let halfSet : { χ // χ ∈ E.crossings } → Finset (Sym2 (V ⊕ { χ // χ ∈ E.crossings })) :=
      fun χ ↦ (χ.1.toFinset.biUnion Sym2.toFinset).image fun u ↦ s(Sum.inl u, Sum.inr χ)
    have hcard4 : ∀ χ : { χ // χ ∈ E.crossings }, (halfSet χ).card = 4 := by
      intro χ
      obtain ⟨e₁, e₂, hp, _, _, _⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair χ.2)
      induction e₁ using Sym2.ind with | _ v y =>
      induction e₂ using Sym2.ind with | _ w z =>
      have hd := crossing_endpoints_distinct E.valid (hp ▸ χ.2)
      have hverts : χ.1.toFinset.biUnion Sym2.toFinset = {v, y, w, z} := by
        ext u; simp [hp, or_assoc]
      have hinj : Injective (fun u : V ↦ s(Sum.inl u, Sum.inr χ)) := fun u₁ u₂ h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl.inj h1
        · exact (Sum.inl_ne_inr h1).elim
      dsimp only [halfSet]
      rw [hverts, Finset.card_image_of_injective _ hinj]
      simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
    have hdisj_h : Set.PairwiseDisjoint (Set.univ : Set { χ // χ ∈ E.crossings }) halfSet := by
      intro χ₁ _ χ₂ _ hne
      change Disjoint (halfSet χ₁) (halfSet χ₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp he₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne (Sum.inr.inj h2).symm
      · exact Sum.inl_ne_inr h1
    have hBeq : B.edgeFinset = Finset.univ.biUnion halfSet := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
        Finset.mem_univ, true_and, halfSet, Finset.mem_image, Sym2.mem_toFinset]
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          simp only [B, false_iff]
          rintro ⟨χ, x, _, h⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2
        | inr χ =>
          constructor
          · rintro ⟨e', he', hue'⟩
            exact ⟨χ, u, ⟨e', he', hue'⟩, rfl⟩
          · rintro ⟨χ', x, ⟨e', he', hxe'⟩, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases Sum.inl.inj h1; cases Sum.inr.inj h2; exact ⟨e', he', hxe'⟩
            · exact (Sum.inl_ne_inr h1).elim
      | inr χ =>
        cases b with
        | inl u =>
          constructor
          · rintro ⟨e', he', hue'⟩
            exact ⟨χ, u, ⟨e', he', hue'⟩, Sym2.eq_swap⟩
          · rintro ⟨χ', x, ⟨e', he', hxe'⟩, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (Sum.inl_ne_inr h1).elim
            · cases Sum.inl.inj h1; cases Sum.inr.inj h2; exact ⟨e', he', hxe'⟩
        | inr χ' =>
          simp only [B, false_iff]
          rintro ⟨χ'', x, _, h⟩
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
    rw [← SimpleGraph.coe_edgeFinset B, Set.ncard_coe_finset, hBeq,
      Finset.card_biUnion (fun a _ b _ hne ↦ hdisj_h (Set.mem_univ a) (Set.mem_univ b) hne)]
    simp only [hcard4, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    omega
  have heul := hBplan.ncard_edgeSet_add_four_le_of_cliqueFree (by omega) hBcf
  rw [hBedges, hVsum] at heul
  omega

/-- **Pach–Tóth (1997) 1-Planar Edge Bound** (`main.tex` line 615): every finite graph with a
`1`-planar embedding on `n ≥ 3` vertices has at most `4n - 8` edges (`|E| + 8 ≤ 4 * |V|`). -/
theorem onePlanarEmbedding_edge_bound [Finite V] {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 8 ≤ 4 * Nat.card V := by
  classical
  cases nonempty_fintype V
  have hk_bound := ((onePlanarEmbedding_crossing_bound E).2 hV).1
  have hdel_ex : ∀ (m : ℕ) (H : SimpleGraph V) (EH : OnePlanarEmbedding H),
      EH.crossings.card = m →
      ∃ P : SimpleGraph V, P ≤ H ∧ P.IsTopologicallyPlanar ∧
        H.edgeSet.ncard ≤ P.edgeSet.ncard + m := by
    intro m
    induction m with
    | zero =>
      intro H EH hm
      have hempty : EH.crossings = ∅ := Finset.card_eq_zero.mp hm
      exact ⟨H, le_rfl, EH.isTopologicallyPlanar_of_empty hempty, by omega⟩
    | succ m ih =>
      intro H EH hm
      obtain ⟨χ, hχ⟩ := Finset.card_pos.mp (by omega : 0 < EH.crossings.card)
      obtain ⟨e₁, e₂, hp, _, _, _⟩ := isCrossingPair_iff.mp (EH.valid.isCrossingPair hχ)
      induction e₁ using Sym2.ind with | _ v y =>
      induction e₂ using Sym2.ind with | _ w z =>
      have hχ' : s(s(v, y), s(w, z)) ∈ EH.crossings := hp ▸ hχ
      let EH' := deleteEdgeEmbedding EH hχ'
      have hcard' : EH'.crossings.card = m := by
        change (EH.crossings.erase s(s(v, y), s(w, z))).card = m
        rw [Finset.card_erase_of_mem hχ', hm]
        omega
      obtain ⟨P, hPle, hPplan, hPedge⟩ := ih (H.deleteEdges {s(w, z)}) EH' hcard'
      have hdel_le : H.deleteEdges {s(w, z)} ≤ H := H.deleteEdges_le {s(w, z)}
      have hcard_del : H.edgeSet.ncard ≤ (H.deleteEdges {s(w, z)}).edgeSet.ncard + 1 := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        have hsub : H.edgeSet ⊆ (H.edgeSet \ {s(w, z)}) ∪ {s(w, z)} := fun e he ↦ by
          by_cases h : e = s(w, z)
          · exact Or.inr h
          · exact Or.inl ⟨he, h⟩
        exact (Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.finite_singleton _))).trans
          ((Set.ncard_union_le _ _).trans (by simp))
      exact ⟨P, hPle.trans hdel_le, hPplan, by omega⟩
  obtain ⟨P, _, hPplan, hPedge⟩ := hdel_ex E.crossings.card G E rfl
  have hPeul := hPplan.ncard_edgeSet_add_six_le hV
  omega

/-- **Pach–Tóth (1997) edge bound for `SimpleGraph.IsKPlanar G 1`**: every finite `1`-planar
simple graph on `n ≥ 3` vertices satisfies `|E(G)| + 8 ≤ 4 * |V|`. -/
theorem isKPlanar_one_edge_bound [Finite V] {G : SimpleGraph V}
    (h1 : G.IsKPlanar 1) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 8 ≤ 4 * Nat.card V := by
  obtain ⟨ν, γ, hD⟩ := SimpleGraph.isKPlanar_iff.mp h1
  obtain ⟨E, _, _⟩ := onePlanarEmbedding_of_isKPlanarDrawing hD
  exact onePlanarEmbedding_edge_bound E hV

/-- **1-Planar crossing count bound** (`main.tex` line 616): every `1`-planar simple drawing of a
finite graph on `n ≥ 3` vertices satisfies `2 * cr ≤ |E|` and `cr + 4 ≤ 2 * |V|` (indeed
`cr + 2 ≤ |V|`). -/
theorem isKPlanarDrawing_one_crossing_bound [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsKPlanarDrawing 1 ν γ) (hV : 3 ≤ Nat.card V) :
    2 * G.crossingCount ν γ ≤ G.edgeSet.ncard ∧
      G.crossingCount ν γ + 2 ≤ Nat.card V ∧
      G.crossingCount ν γ + 4 ≤ 2 * Nat.card V := by
  obtain ⟨E, hcard, _⟩ := onePlanarEmbedding_of_isKPlanarDrawing hD
  have hb := onePlanarEmbedding_crossing_bound E
  rw [← hcard]
  exact ⟨hb.1, (hb.2 hV).1, (hb.2 hV).2⟩

end PachTothBounds

/-! ### 3. Concrete Certified 1-Planar Embedding Witnesses -/

section Witnesses

private theorem isWagnerPlanar_of_card_five_lt_ten {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hcard : Fintype.card W = 5)
    (hedge : G.edgeFinset.card < 10) : G.IsWagnerPlanar := by
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · have hle := h5.ncard_edgeSet_le
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset,
      ← SimpleGraph.coe_edgeFinset (completeGraph (Fin 5)), Set.ncard_coe_finset] at hle
    have hk5 : (completeGraph (Fin 5)).edgeFinset.card = 10 := by decide
    omega
  · have hle := h33.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, hcard] at hle
    omega

private lemma degree_completeGraph_eq {W : Type*} [Fintype W]
    [DecidableRel (completeGraph W).Adj] (v : W) :
    (completeGraph W).degree v = Fintype.card W - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (completeGraph W).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Certified `1`-planar embedding of `K₄` on `Fin 4` with the single crossing
`χ = {{0, 2}, {1, 3}}` (whose planarization is the `5`-vertex wheel `W₄`, having `8 < 10` edges). -/
noncomputable def onePlanarEmbedding_completeGraph_fin4 :
    OnePlanarEmbedding (completeGraph (Fin 4)) where
  crossings := {s(s((0 : Fin 4), 2), s(1, 3))}
  valid := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ hχ ↦ ?_, fun χ₁ h₁ χ₂ h₂ _ _ _ ↦ by
      rw [Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm⟩
    rw [Finset.mem_singleton] at hχ; subst hχ
    exact isCrossingPair_iff.mpr
      ⟨s(0, 2), s(1, 3), rfl, by decide, by decide, fun w ↦ by fin_cases w <;> decide⟩
  planar_planarization := by
    classical
    rw [SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar]
    refine isWagnerPlanar_of_card_five_lt_ten _ (by simp) ?_
    let W := Fin 4 ⊕ { χ // χ ∈ ({s(s((0 : Fin 4), 2), s(1, 3))} : Finset (Sym2 (Sym2 (Fin 4)))) }
    let P : SimpleGraph W :=
      planarization (completeGraph (Fin 4)) {s(s((0 : Fin 4), 2), s(1, 3))}
    have hnot : s(Sum.inl (0 : Fin 4), Sum.inl (2 : Fin 4)) ∉ P.edgeFinset := by
      intro hmem
      rw [SimpleGraph.mem_edgeFinset] at hmem
      exact hmem.2 _ (Finset.mem_singleton_self _) (Sym2.mem_mk_left _ _)
    have hsub : P.edgeFinset ⊆ (completeGraph W).edgeFinset.erase
        s(Sum.inl (0 : Fin 4), Sum.inl (2 : Fin 4)) := by
      intro e he
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ he), ?_⟩
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he ⊢
      exact he.ne
    have hle := Finset.card_le_card hsub
    have hmem_top : s(Sum.inl (0 : Fin 4), Sum.inl (2 : Fin 4)) ∈
        (completeGraph W).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      decide
    have htop_card : (completeGraph W).edgeFinset.card = 10 := by
      have hcard5 : Fintype.card W = 5 := by simp [W]
      have hsum := (completeGraph W).sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : W, (completeGraph W).degree v = 4 := fun v ↦ by
        rw [degree_completeGraph_eq, hcard5]
      simp only [hdeg, Finset.sum_const, Finset.card_univ, hcard5, smul_eq_mul] at hsum
      omega
    rw [Finset.card_erase_of_mem hmem_top, htop_card] at hle
    exact Nat.lt_of_le_of_lt hle (by decide)

/-- The crossing set of `onePlanarEmbedding_completeGraph_fin4` is `{s(s(0, 2), s(1, 3))}`. -/
theorem onePlanarEmbedding_completeGraph_fin4_crossings :
    onePlanarEmbedding_completeGraph_fin4.crossings = {s(s((0 : Fin 4), 2), s(1, 3))} := by rfl

/-- Certified `1`-planar embedding of the non-planar complete graph `K₅` on `Fin 5` (non-degenerate
intended-domain witness). -/
noncomputable def onePlanarEmbedding_completeGraph_fin5 :
    OnePlanarEmbedding (completeGraph (Fin 5)) :=
  (onePlanarEmbedding_of_isKPlanarDrawing
    (SimpleGraph.isKPlanar_iff.mp
      SimpleGraph.isKPlanar_completeGraph_fin5_one).choose_spec.choose_spec).1

private lemma walk_first_step {U : Type*} {G : SimpleGraph U} {a b : U} (hab : a ≠ b)
    (p : G.Walk a b) : ∃ x : U, G.Adj a x ∧ x ∈ p.support ∧ x ≠ a := by
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ x _ hax _ => exact ⟨x, hax, by simp, hax.ne.symm⟩

/-- A branch vertex `f u` of a topological minor model has degree at least `H.degree u`. -/
private theorem degree_le_of_isTopologicalMinorModel {W U : Type*} [Fintype W] [Fintype U]
    {H : SimpleGraph W} {G : SimpleGraph U} [DecidableRel H.Adj] [DecidableRel G.Adj]
    {f : W → U} (hf : SimpleGraph.IsTopologicalMinorModel H G f) (u : W) :
    H.degree u ≤ G.degree (f u) := by
  classical
  obtain ⟨hfinj, P, _, _, _, hPdisj⟩ := hf
  have hfirst : ∀ (v : W) (hv : v ∈ H.neighborFinset u),
      ∃ x : U, G.Adj (f u) x ∧
        x ∈ (P ((H.mem_neighborFinset u v).mp hv)).support ∧ x ≠ f u := fun v hv ↦ by
    have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
    exact walk_first_step (fun h ↦ hadj.ne (hfinj h)) (P hadj)
  let nextVert : H.neighborFinset u → G.neighborFinset (f u) := fun ⟨v, hv⟩ ↦
    ⟨(hfirst v hv).choose, (G.mem_neighborFinset _ _).mpr (hfirst v hv).choose_spec.1⟩
  have hnext_inj : Function.Injective nextVert := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have hx_eq : (hfirst v₁ hv₁).choose = (hfirst v₂ hv₂).choose := congrArg Subtype.val heq
    by_contra hne
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (Subtype.ext h)
    have h1 := (H.mem_neighborFinset u v₁).mp hv₁
    have h2 := (H.mem_neighborFinset u v₂).mp hv₂
    have hes : s(u, v₁) ≠ s(u, v₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, hvv⟩ | ⟨huv, _⟩
      · exact hvne hvv
      · exact h2.ne huv
    have hmem1 := (hfirst v₁ hv₁).choose_spec.2.1
    have hmem2 := hx_eq ▸ (hfirst v₂ hv₂).choose_spec.2.1
    have hdis := hPdisj h1 h2 hes _ hmem1 hmem2
    rcases hdis.1 with hfu | hfv
    · exact (hfirst v₁ hv₁).choose_spec.2.2 hfu
    · rcases hdis.2 with hfu2 | hfv2
      · exact (hfirst v₁ hv₁).choose_spec.2.2 hfu2
      · exact hvne (hfinj (hfv.symm.trans hfv2))
  have hle := Fintype.card_le_of_injective nextVert hnext_inj
  simpa only [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree] using hle

/-- Any finite graph with at most `4` vertices of degree `≥ 4` and at most `5` vertices of
degree `≥ 3` excludes both `K₅` and `K₃,₃` as topological minors, and is therefore topologically
planar. -/
theorem isTopologicallyPlanar_of_few_high_degree {U : Type*} [Fintype U]
    (G : SimpleGraph U) [DecidableRel G.Adj]
    (h4 : (Finset.univ.filter fun u : U ↦ 4 ≤ G.degree u).card < 5)
    (h3 : (Finset.univ.filter fun u : U ↦ 3 ≤ G.degree u).card < 6) :
    G.IsTopologicallyPlanar := by
  classical
  rw [SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hdeg5 : ∀ i : Fin 5, 4 ≤ G.degree (f i) := fun i ↦ by
      have hd : (completeGraph (Fin 5)).degree i = 4 := by
        rw [degree_completeGraph_eq]; simp
      exact hd ▸ degree_le_of_isTopologicalMinorModel hf i
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun u : U ↦ 4 ≤ G.degree u) := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg5 i⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · have hdeg33 : ∀ i : Fin 3 ⊕ Fin 3, 3 ≤ G.degree (f i) := fun i ↦ by
      have hd : (completeBipartiteGraph (Fin 3) (Fin 3)).degree i = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        cases i with
        | inl a =>
          have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl a) =
              Finset.univ.image Sum.inr := by
            ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
          rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]
        | inr b =>
          have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr b) =
              Finset.univ.image Sum.inl := by
            ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
          rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
            Fintype.card_fin]
      exact hd ▸ degree_le_of_isTopologicalMinorModel hf i
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun u : U ↦ 3 ≤ G.degree u) := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg33 i⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin] at hcard
    omega

/-- Certified `1`-planar embedding of `signedCounterexamplePosExceptOne` (the 6-vertex graph where
only the crossing edge `{1, 3}` has negative weight) with crossing `χ = {{0, 2}, {1, 3}}`. -/
noncomputable def onePlanarEmbedding_signedCounterexamplePosExceptOne :
    OnePlanarEmbedding signedCounterexamplePosExceptOne.graph where
  crossings := {s(s((0 : Fin 6), 2), s(1, 3))}
  valid := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ hχ ↦ ?_, fun χ₁ h₁ χ₂ h₂ _ _ _ ↦ by
      rw [Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm⟩
    rw [Finset.mem_singleton] at hχ; subst hχ
    refine isCrossingPair_iff.mpr
      ⟨s(0, 2), s(1, 3), rfl, ?_, ?_, fun w ↦ by fin_cases w <;> decide⟩
    · simp [signedCounterexamplePosExceptOne_graph]
    · simp [signedCounterexamplePosExceptOne_graph]
  planar_planarization := by
    classical
    let P := planarization signedCounterexamplePosExceptOne.graph {s(s((0 : Fin 6), 2), s(1, 3))}
    let χ₀ : { χ // χ ∈ ({s(s((0 : Fin 6), 2), s(1, 3))} : Finset (Sym2 (Sym2 (Fin 6)))) } :=
      ⟨s(s(0, 2), s(1, 3)), Finset.mem_singleton_self _⟩
    have hnb : ∀ (u : Fin 6) (S : Finset (Fin 6 ⊕ { χ // χ ∈ ({s(s((0 : Fin 6), 2), s(1, 3))} :
        Finset (Sym2 (Sym2 (Fin 6)))) })),
        (∀ y, P.Adj (Sum.inl u) y ↔ y ∈ S) → P.degree (Sum.inl u) = S.card := fun u S hS ↦ by
      rw [← P.card_neighborFinset_eq_degree]
      congr 1; ext y; rw [SimpleGraph.mem_neighborFinset, hS]
    have hd4 : P.degree (Sum.inl 4) = 2 := by
      rw [hnb 4 {Sum.inl 1, Sum.inl 5}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;>
            simp [P, planarization_adj_inl_inl, signedCounterexamplePosExceptOne_graph]
        · rw [Finset.mem_singleton] at hχ; subst hχ; simp [P, planarization_adj_inl_inr]
    have hd5 : P.degree (Sum.inl 5) = 2 := by
      rw [hnb 5 {Sum.inl 4, Sum.inl 3}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;>
            simp [P, planarization_adj_inl_inl, signedCounterexamplePosExceptOne_graph]
        · rw [Finset.mem_singleton] at hχ; subst hχ; simp [P, planarization_adj_inl_inr]
    have hd0 : P.degree (Sum.inl 0) = 3 := by
      rw [hnb 0 {Sum.inl 1, Sum.inl 3, Sum.inr χ₀}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;>
            simp [P, planarization_adj_inl_inl, signedCounterexamplePosExceptOne_graph]
        · rw [Finset.mem_singleton] at hχ; subst hχ; simp [P, planarization_adj_inl_inr, χ₀]
    have hd2 : P.degree (Sum.inl 2) = 3 := by
      rw [hnb 2 {Sum.inl 1, Sum.inl 3, Sum.inr χ₀}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;>
            simp [P, planarization_adj_inl_inl, signedCounterexamplePosExceptOne_graph]
        · rw [Finset.mem_singleton] at hχ; subst hχ; simp [P, planarization_adj_inl_inr, χ₀]
    refine isTopologicallyPlanar_of_few_high_degree P ?_ ?_
    · have hsub : (Finset.univ.filter fun x ↦ 4 ≤ P.degree x) ⊆
          {Sum.inl 1, Sum.inl 3, Sum.inr χ₀} := by
        intro x hx
        have h4 : 4 ≤ P.degree x := (Finset.mem_filter.mp hx).2
        rcases x with u | ⟨χ, hχ⟩
        · fin_cases u
          · change 4 ≤ P.degree (Sum.inl 0) at h4; omega
          · simp
          · change 4 ≤ P.degree (Sum.inl 2) at h4; omega
          · simp
          · change 4 ≤ P.degree (Sum.inl 4) at h4; omega
          · change 4 ≤ P.degree (Sum.inl 5) at h4; omega
        · rw [Finset.mem_singleton] at hχ; subst hχ; simp [χ₀]
      exact (Finset.card_le_card hsub).trans_lt (by decide)
    · have hsub : (Finset.univ.filter fun x ↦ 3 ≤ P.degree x) ⊆
          {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr χ₀} := by
        intro x hx
        have h3 : 3 ≤ P.degree x := (Finset.mem_filter.mp hx).2
        rcases x with u | ⟨χ, hχ⟩
        · fin_cases u
          · simp
          · simp
          · simp
          · simp
          · change 3 ≤ P.degree (Sum.inl 4) at h3; omega
          · change 3 ≤ P.degree (Sum.inl 5) at h3; omega
        · rw [Finset.mem_singleton] at hχ; subst hχ; simp [χ₀]
      exact (Finset.card_le_card hsub).trans_lt (by decide)

end Witnesses

end Papers.arxiv_1803_10983
