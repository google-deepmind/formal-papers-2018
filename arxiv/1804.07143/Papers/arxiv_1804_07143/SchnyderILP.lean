module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1804_07143.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Papers.arxiv_1804_07143.SchnyderNecessity
import Papers.arxiv_1804_07143.SchnyderTheory

/-!
# Section 4 (ILP): Schnyder Orders Model for Maximum Planar Subgraph

This module formalizes the Schnyder-orders ILP formulation of Section 4 of Markus Chimani,
Ivo Hedtke, and Tilo Wiedera, *"Exact Algorithms for the Maximum Planar Subgraph Problem: New
Models and Experiments"* (`arXiv:1804.07143`, `main.tex`,
lines 495–527):

* Core constraints `(2a), (2b), (2d), (2e)` (`SchnyderILPCore`), optional empty-intersection
  constraints `(2c)` (`SchnyderILPIntersect`), triangle symmetry-breaking constraints `(2f)`
  (`SchnyderILPTriangleSymBreak`), and adjacent-edge symmetry-breaking constraints
  (`SchnyderILPAdjacentSymBreak`).
* Automatic satisfaction of `(2c)` whenever every vertex of the selected subgraph has degree at
  least `2` (`schnyderILP_intersect_of_minDeg_two`) and the adjacent-edge realization conflict
  (`schnyderILP_adjacent_conflict`, `main.tex:520–521`).
* Exact equivalence with topological planarity via `2`-core reduction both without `(2c)`
  (`schnyderILP_iff_isTopologicallyPlanar`), with `(2c)`
  (`schnyderILP_with_intersect_iff_isTopologicallyPlanar`), and with triangle or adjacent-edge
  symmetry breaking (`schnyderILP_symBreak_triangle_iff_isTopologicallyPlanar`,
  `schnyderILP_symBreak_adjacent_iff_isTopologicallyPlanar`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

section SchnyderILPDefs

variable {V : Type*}

/-- Core Schnyder-orders ILP constraints `(2a), (2b), (2d), (2e)` (`main.tex:507–511`).
Here `s` selects edges of `G`, `t i u v = 1` represents `u <_i v` for `u ≠ v`, and `a i e v = 1`
witnesses that order `i` realizes edge `e` below non-incident vertex `v`. -/
def SchnyderILPCore (G : SimpleGraph V) (s : G.edgeSet → ℤ)
    (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ) : Prop :=
  IsBinary s ∧ (∀ i u, IsBinary (t i u)) ∧ (∀ i e, IsBinary (a i e)) ∧
  -- (2a): s_e ≤ ∑_{i ∈ [3]} a^i_{e,v}
  (∀ (e : G.edgeSet) (v : V), v ∉ e.1 → s e ≤ ∑ i : Fin 3, a i e v) ∧
  -- (2b): a^i_{e,v} ≤ t^i_{u,v}
  (∀ (i : Fin 3) (e : G.edgeSet) (u v : V), u ∈ e.1 → v ∉ e.1 → a i e v ≤ t i u v) ∧
  -- (2d): t^i_{u,v} + t^i_{v,w} - 1 ≤ t^i_{u,w}
  (∀ (i : Fin 3) (u v w : V), u ≠ v → v ≠ w → u ≠ w → t i u v + t i v w - 1 ≤ t i u w) ∧
  -- (2e): t^i_{u,v} + t^i_{v,u} = 1
  (∀ (i : Fin 3) (u v : V), u ≠ v → t i u v + t i v u = 1)

theorem schnyderILPCore_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ)
    (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ) :
    SchnyderILPCore G s t a ↔
      IsBinary s ∧ (∀ i u, IsBinary (t i u)) ∧ (∀ i e, IsBinary (a i e)) ∧
      (∀ (e : G.edgeSet) (v : V), v ∉ e.1 → s e ≤ ∑ i : Fin 3, a i e v) ∧
      (∀ (i : Fin 3) (e : G.edgeSet) (u v : V), u ∈ e.1 → v ∉ e.1 → a i e v ≤ t i u v) ∧
      (∀ (i : Fin 3) (u v w : V), u ≠ v → v ≠ w → u ≠ w → t i u v + t i v w - 1 ≤ t i u w) ∧
      (∀ (i : Fin 3) (u v : V), u ≠ v → t i u v + t i v u = 1) :=
  Iff.rfl

/-- Optional empty-intersection constraint `(2c)` (`main.tex:509`):
`∑_{i ∈ [3]} t^i_{u,v} ≤ 2` for all distinct `u, v ∈ V`. -/
def SchnyderILPIntersect (t : Fin 3 → V → V → ℤ) : Prop :=
  ∀ u v : V, u ≠ v → (∑ i : Fin 3, t i u v) ≤ 2

theorem schnyderILPIntersect_iff (t : Fin 3 → V → V → ℤ) :
    SchnyderILPIntersect t ↔ ∀ u v : V, u ≠ v → (∑ i : Fin 3, t i u v) ≤ 2 :=
  Iff.rfl

/-- Optional triangle symmetry-breaking constraint `(2f)` (`main.tex:523`): for a triangle with
vertices `v 0, v 1, v 2` and opposite edges `e 0, e 1, e 2`,
`∑_{j ∈ [3] \ {i}} a^j_{e_i, v_i} = 0` for all `i ∈ [3]`. -/
def SchnyderILPTriangleSymBreak (G : SimpleGraph V) (a : Fin 3 → G.edgeSet → V → ℤ)
    (v : Fin 3 → V) (e : Fin 3 → G.edgeSet) : Prop :=
  ∀ i : Fin 3, (∑ j ∈ Finset.univ.erase i, a j (e i) (v i)) = 0

theorem schnyderILPTriangleSymBreak_iff (G : SimpleGraph V) (a : Fin 3 → G.edgeSet → V → ℤ)
    (v : Fin 3 → V) (e : Fin 3 → G.edgeSet) :
    SchnyderILPTriangleSymBreak G a v e ↔
      ∀ i : Fin 3, (∑ j ∈ Finset.univ.erase i, a j (e i) (v i)) = 0 :=
  Iff.rfl

/-- Optional adjacent-edge symmetry-breaking constraint for triangle-free graphs (`main.tex:526`):
for two adjacent edges `e₀ = {v₁, v₂}` and `e₁ = {v₂, v₀}`, forbid all orders other than `0`
(resp. `1`) from realizing `(e₀, v₀)` (resp. `(e₁, v₁)`). -/
def SchnyderILPAdjacentSymBreak (G : SimpleGraph V) (a : Fin 3 → G.edgeSet → V → ℤ)
    (v₀ v₁ : V) (e₀ e₁ : G.edgeSet) : Prop :=
  (∑ j ∈ Finset.univ.erase (0 : Fin 3), a j e₀ v₀) = 0 ∧
  (∑ j ∈ Finset.univ.erase (1 : Fin 3), a j e₁ v₁) = 0

theorem schnyderILPAdjacentSymBreak_iff (G : SimpleGraph V) (a : Fin 3 → G.edgeSet → V → ℤ)
    (v₀ v₁ : V) (e₀ e₁ : G.edgeSet) :
    SchnyderILPAdjacentSymBreak G a v₀ v₁ e₀ e₁ ↔
      (∑ j ∈ Finset.univ.erase (0 : Fin 3), a j e₀ v₀) = 0 ∧
      (∑ j ∈ Finset.univ.erase (1 : Fin 3), a j e₁ v₁) = 0 :=
  Iff.rfl

end SchnyderILPDefs

section TwoCorePlanarity

variable {V W : Type*}

/-- Every internal vertex of a simple path in `H` has two distinct neighbors in `H`. -/
private lemma exists_two_adj_of_mem_support_of_isPath {H : SimpleGraph V} {a b v₀ : V}
    (p : H.Walk a b) (hp : p.IsPath) (hmem : v₀ ∈ p.support) (ha : v₀ ≠ a) (hb : v₀ ≠ b) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ H.Adj v₀ w₁ ∧ H.Adj v₀ w₂ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact (ha hmem).elim
  | @cons x y z hxy q ih =>
    have hnd : (x :: q.support).Nodup := hp.support_nodup
    have hxq : x ∉ q.support := (List.nodup_cons.mp hnd).1
    have hq : q.IsPath := hp.of_cons
    have hvq : v₀ ∈ q.support := by
      simp only [Walk.support_cons, List.mem_cons] at hmem
      exact hmem.resolve_left ha
    by_cases hvy : v₀ = y
    · subst hvy
      cases q with
      | nil => exact (hb rfl).elim
      | @cons _ w _ hyw r =>
        refine ⟨x, w, ?_, hxy.symm, hyw⟩
        intro hxw
        subst hxw
        exact hxq (by simp [Walk.support_cons])
    · exact ih hq hvq hvy hb

/-- Lift a walk in `H` whose support lies in `S` to a walk in `H.induce S`. -/
private def liftWalkInduce {H : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : H.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S),
      (H.induce S).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := c) hac q, hp =>
    let hsub : ∀ x ∈ q.support, x ∈ S := fun x hx ↦ hp x (by simp [Walk.support_cons, hx])
    let hac' : (H.induce S).Adj ⟨a, hp a (by simp)⟩ ⟨c, hp c (by simp)⟩ := hac
    Walk.cons hac' (liftWalkInduce S q hsub)

private lemma liftWalkInduce_support {H : SimpleGraph V} (S : Set V) {a b : V}
    (p : H.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S) :
    (liftWalkInduce S p hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons hac q ih =>
    change _ :: (liftWalkInduce S q _).support.map Subtype.val = _ :: q.support
    rw [ih]

private lemma liftWalkInduce_isPath {H : SimpleGraph V} (S : Set V) {a b : V}
    (p : H.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S) (hpath : p.IsPath) :
    (liftWalkInduce S p hp).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((liftWalkInduce S p hp).support.map Subtype.val).Nodup := by
    rw [liftWalkInduce_support]
    exact hpath.support_nodup
  exact List.Nodup.of_map Subtype.val hnd

/-- Deleting a vertex `v₀` of degree at most `1` cannot destroy any topological minor of minimum
degree at least `2`. -/
private lemma isTopologicalMinor_induce_of_degree_le_one {K : SimpleGraph W} {H : SimpleGraph V}
    (hK : ∀ u : W, ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ K.Adj u w₁ ∧ K.Adj u w₂)
    (v₀ : V) (hdeg : ∀ w₁ w₂ : V, H.Adj v₀ w₁ → H.Adj v₀ w₂ → w₁ = w₂)
    (hminor : IsTopologicalMinor K H) :
    IsTopologicalMinor K (H.induce ({v₀}ᶜ : Set V)) := by
  obtain ⟨f, hf⟩ := (isTopologicalMinor_iff K H).mp hminor
  have hf_ne : ∀ u : W, f u ≠ v₀ := by
    intro u hfu
    obtain ⟨w₁, w₂, hne, h1, h2⟩ := hK u
    let emb := hf.neighborSetEmbedding u
    have hne_emb : emb ⟨w₁, h1⟩ ≠ emb ⟨w₂, h2⟩ :=
      fun h ↦ hne (congrArg Subtype.val (emb.injective h))
    have hadj1 : H.Adj v₀ (emb ⟨w₁, h1⟩).1 := hfu ▸ (emb ⟨w₁, h1⟩).2
    have hadj2 : H.Adj v₀ (emb ⟨w₂, h2⟩).1 := hfu ▸ (emb ⟨w₂, h2⟩).2
    exact hne_emb (Subtype.ext (hdeg _ _ hadj1 hadj2))
  obtain ⟨hf_inj, P, _, hpath, havoid, hdisj⟩ := (isTopologicalMinorModel_iff K H f).mp hf
  have hP_avoid : ∀ ⦃u v : W⦄ (h : K.Adj u v), ∀ x ∈ (P h).support, x ∈ ({v₀}ᶜ : Set V) := by
    intro u v h x hx hx0
    have hx_eq : x = v₀ := hx0
    subst hx_eq
    obtain ⟨w₁, w₂, hne, h1, h2⟩ :=
      exists_two_adj_of_mem_support_of_isPath (P h) (hpath h) hx (hf_ne u).symm (hf_ne v).symm
    exact hne (hdeg w₁ w₂ h1 h2)
  let f' : W → ({v₀}ᶜ : Set V) := fun u ↦ ⟨f u, hf_ne u⟩
  have hf'_inj : Function.Injective f' := fun a b h ↦ hf_inj (congrArg Subtype.val h)
  refine (isTopologicalMinor_iff K _).mpr ⟨f', IsTopologicalMinorModel.of_unsymmetrized hf'_inj
    (fun u v h ↦ liftWalkInduce ({v₀}ᶜ : Set V) (P h) (hP_avoid h)) ?_ ?_ ?_⟩
  · intro u v h
    exact liftWalkInduce_isPath ({v₀}ᶜ : Set V) (P h) (hP_avoid h) (hpath h)
  · intro u v h w hw
    have hw' : f w ∈ (P h).support := by
      rw [← liftWalkInduce_support ({v₀}ᶜ : Set V) (P h) (hP_avoid h)]
      exact List.mem_map.mpr ⟨f' w, hw, rfl⟩
    exact havoid h w hw'
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    have hz₁' : z.1 ∈ (P h₁).support := by
      rw [← liftWalkInduce_support ({v₀}ᶜ : Set V) (P h₁) (hP_avoid h₁)]
      exact List.mem_map.mpr ⟨z, hz₁, rfl⟩
    have hz₂' : z.1 ∈ (P h₂).support := by
      rw [← liftWalkInduce_support ({v₀}ᶜ : Set V) (P h₂) (hP_avoid h₂)]
      exact List.mem_map.mpr ⟨z, hz₂, rfl⟩
    obtain ⟨hA, hB⟩ := hdisj h₁ h₂ hne z.1 hz₁' hz₂'
    exact ⟨hA.imp Subtype.ext Subtype.ext, hB.imp Subtype.ext Subtype.ext⟩

/-- Deleting a vertex of degree at most `1` preserves topological planarity. -/
private lemma isTopologicallyPlanar_of_degree_le_one_induce [Finite V] {H : SimpleGraph V}
    (v₀ : V) (hdeg : ∀ w₁ w₂ : V, H.Adj v₀ w₁ → H.Adj v₀ w₂ → w₁ = w₂)
    (hP : (H.induce ({v₀}ᶜ : Set V)).IsTopologicallyPlanar) :
    H.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isKuratowskiPlanar] at hP ⊢
  rw [isKuratowskiPlanar_iff] at hP ⊢
  refine ⟨fun h5 ↦ hP.1 (isTopologicalMinor_induce_of_degree_le_one ?_ v₀ hdeg h5),
    fun h33 ↦ hP.2 (isTopologicalMinor_induce_of_degree_le_one ?_ v₀ hdeg h33)⟩
  · intro u
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> simp
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  · intro u
    cases u with
    | inl a => exact ⟨Sum.inr 0, Sum.inr 1, by decide, by simp, by simp⟩
    | inr b => exact ⟨Sum.inl 0, Sum.inl 1, by decide, by simp, by simp⟩

/-- Any finite graph admitting `3` strict total orders satisfying Schnyder's edge condition (even
without the empty-intersection condition) is topologically planar, by reducing to its `2`-core. -/
private lemma isTopologicallyPlanar_of_three_orders_edge [Finite V] {H : SimpleGraph V}
    {R : Fin 3 → V → V → Prop}
    (htot : ∀ i : Fin 3, IsStrictTotalOrder V (R i))
    (hedge : ∀ ⦃x y : V⦄, H.Adj x y → ∀ z : V, z ≠ x → z ≠ y →
      ∃ i : Fin 3, R i x z ∧ R i y z) :
    H.IsTopologicallyPlanar := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_cases hall : ∀ u : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ H.Adj u w₁ ∧ H.Adj u w₂
    · have hinter : ∀ x y : V, ¬ ∀ i : Fin 3, R i x y := by
        intro x y hxy
        have := htot 0
        have hne : x ≠ y := fun h ↦ irrefl_of (R 0) x (h ▸ hxy 0)
        obtain ⟨w₁, w₂, hwne, h1, h2⟩ := hall y
        have hexw : ∃ w : V, w ≠ x ∧ H.Adj y w := by
          by_cases hwx : w₁ = x
          · exact ⟨w₂, fun h ↦ hwne (hwx.trans h.symm), h2⟩
          · exact ⟨w₁, hwx, h1⟩
        obtain ⟨w, hwx, hyw⟩ := hexw
        obtain ⟨i, hiy, _⟩ := hedge hyw x hne hwx.symm
        have := htot i
        exact irrefl_of (R i) x (trans_of (R i) (hxy i) hiy)
      exact isTopologicallyPlanar_of_graphDim_le_three
        ((schnyder_lemma_2_1 H 3).mpr ⟨R, isSchnyderOrders_iff.mpr ⟨htot, hinter, hedge⟩⟩)
    · push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hdeg : ∀ w₁ w₂ : V, H.Adj v₀ w₁ → H.Adj v₀ w₂ → w₁ = w₂ := by
        intro w₁ w₂ h1 h2
        by_contra hne
        exact hv₀ w₁ w₂ hne h1 h2
      have hlt : Nat.card ({v₀}ᶜ : Set V) < n := by
        cases nonempty_fintype V
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hcard : Fintype.card ({v₀}ᶜ : Set V) = Fintype.card V - 1 := by
          change Fintype.card {x : V // ¬ x = v₀} = Fintype.card V - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      let R' : Fin 3 → ({v₀}ᶜ : Set V) → ({v₀}ᶜ : Set V) → Prop :=
        fun i x y ↦ R i x.1 y.1
      have htot' : ∀ i : Fin 3, IsStrictTotalOrder ({v₀}ᶜ : Set V) (R' i) := fun i ↦ by
        have := htot i
        exact
          { trichotomous := fun a b h1 h2 ↦ by
              rcases trichotomous (r := R i) a.1 b.1 with h | h | h
              · exact (h1 h).elim
              · exact Subtype.ext h
              · exact (h2 h).elim
            irrefl := fun a h ↦ irrefl_of (R i) a.1 h
            trans := fun _ _ _ h1 h2 ↦ trans_of (R i) h1 h2 }
      have hedge' : ∀ ⦃x y : ({v₀}ᶜ : Set V)⦄, (H.induce ({v₀}ᶜ : Set V)).Adj x y →
          ∀ z : ({v₀}ᶜ : Set V), z ≠ x → z ≠ y → ∃ i : Fin 3, R' i x z ∧ R' i y z :=
        fun x y hxy z hzx hzy ↦
          hedge hxy z.1 (fun h ↦ hzx (Subtype.ext h)) (fun h ↦ hzy (Subtype.ext h))
      have hP' : (H.induce ({v₀}ᶜ : Set V)).IsTopologicallyPlanar :=
        ih (Nat.card ({v₀}ᶜ : Set V)) hlt htot' hedge' rfl
      exact isTopologicallyPlanar_of_degree_le_one_induce v₀ hdeg hP'

end TwoCorePlanarity

section SchnyderILPTheorems

variable {V : Type*}

/-- Extract strict total orders `R i u v := u ≠ v ∧ t i u v = 1` from `SchnyderILPCore`. -/
private lemma schnyderILP_orders_of_core {G : SimpleGraph V} {s : G.edgeSet → ℤ}
    {t : Fin 3 → V → V → ℤ} {a : Fin 3 → G.edgeSet → V → ℤ}
    (hcore : SchnyderILPCore G s t a) :
    let R : Fin 3 → V → V → Prop := fun i u v ↦ u ≠ v ∧ t i u v = 1
    (∀ i : Fin 3, IsStrictTotalOrder V (R i)) ∧
    (∀ ⦃x y : V⦄, (subgraphOf G s).Adj x y → ∀ z : V, z ≠ x → z ≠ y →
      ∃ i : Fin 3, R i x z ∧ R i y z) := by
  rcases hcore with ⟨_, ht_bin, ha_bin, h2a, h2b, h2d, h2e⟩
  intro R
  refine ⟨fun i ↦ ?_, fun x y hxy z hzx hzy ↦ ?_⟩
  · exact
      { trichotomous := fun u v h1 h2 ↦ by
          by_contra hne
          have htot := h2e i u v hne
          rcases (ht_bin i u).eq_zero_or_one v with h0 | h1'
          · rcases (ht_bin i v).eq_zero_or_one u with hv0 | hv1
            · omega
            · exact h2 ⟨Ne.symm hne, hv1⟩
          · exact h1 ⟨hne, h1'⟩
        irrefl := fun u h ↦ h.1 rfl
        trans := fun u v w huv hvw ↦ by
          have huw : u ≠ w := by
            intro h
            subst h
            have htot := h2e i u v huv.1
            omega
          refine ⟨huw, ?_⟩
          have htr := h2d i u v w huv.1 hvw.1 huw
          rcases (ht_bin i u).eq_zero_or_one w with h0 | h1 <;> omega }
  · obtain ⟨hG, hs1⟩ := (subgraphOf_adj_iff G s x y).mp hxy
    let e : G.edgeSet := ⟨s(x, y), hG⟩
    have hznot : z ∉ e.1 := by simp [e, Sym2.mem_iff, hzx, hzy]
    have hsum := h2a e z hznot
    rw [hs1, Fin.sum_univ_three] at hsum
    have hex : ∃ i : Fin 3, a i e z = 1 := by
      rcases (ha_bin 0 e).eq_zero_or_one z with h0 | h0 <;>
        rcases (ha_bin 1 e).eq_zero_or_one z with h1 | h1 <;>
        rcases (ha_bin 2 e).eq_zero_or_one z with h2 | h2
      · omega
      · exact ⟨2, h2⟩
      · exact ⟨1, h1⟩
      · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩
      · exact ⟨0, h0⟩
      · exact ⟨0, h0⟩
      · exact ⟨0, h0⟩
    obtain ⟨i, hi⟩ := hex
    have htx : t i x z = 1 := by
      have hle := h2b i e x z (by simp [e]) hznot
      rcases (ht_bin i x).eq_zero_or_one z with h0 | h1 <;> omega
    have hty : t i y z = 1 := by
      have hle := h2b i e y z (by simp [e]) hznot
      rcases (ht_bin i y).eq_zero_or_one z with h0 | h1 <;> omega
    exact ⟨i, ⟨hzx.symm, htx⟩, ⟨hzy.symm, hty⟩⟩

/-- **Automatic intersection criterion** (`main.tex:519`): if every vertex of `subgraphOf G s` has
degree at least `2`, then any solution to `SchnyderILPCore` automatically satisfies `(2c)`
(`SchnyderILPIntersect`). -/
theorem schnyderILP_intersect_of_minDeg_two {G : SimpleGraph V} {s : G.edgeSet → ℤ}
    {t : Fin 3 → V → V → ℤ} {a : Fin 3 → G.edgeSet → V → ℤ}
    (hcore : SchnyderILPCore G s t a)
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧
      (subgraphOf G s).Adj v w₁ ∧ (subgraphOf G s).Adj v w₂) :
    SchnyderILPIntersect t := by
  obtain ⟨htot, hedge⟩ := schnyderILP_orders_of_core hcore
  have ht_bin := hcore.2.1
  intro u v huv
  obtain ⟨w₁, w₂, hwne, h1, h2⟩ := hdeg v
  have hexw : ∃ w : V, w ≠ u ∧ (subgraphOf G s).Adj v w := by
    by_cases hwu : w₁ = u
    · exact ⟨w₂, fun h ↦ hwne (hwu.trans h.symm), h2⟩
    · exact ⟨w₁, hwu, h1⟩
  obtain ⟨w, hwu, hvw⟩ := hexw
  obtain ⟨i, hvu, _⟩ := hedge hvw u huv hwu.symm
  have htu : t i u v = 0 := by
    have hsum := hcore.2.2.2.2.2.2 i u v huv
    have hvu1 : t i v u = 1 := hvu.2
    omega
  rw [Fin.sum_univ_three]
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
  have h0 := (ht_bin 0 u).le_one v
  have h1 := (ht_bin 1 u).le_one v
  have h2 := (ht_bin 2 u).le_one v
  rcases hfin3 i with rfl | rfl | rfl <;> omega

/-- **Adjacent-edge realization conflict** (`main.tex:520–521`): for any two adjacent edges
`e₁ = {u, v}` and `e₂ = {v, w}` with `u ≠ w`, no single order `i ∈ [3]` can satisfy both
`a i e₁ w = 1` and `a i e₂ u = 1`. -/
theorem schnyderILP_adjacent_conflict {G : SimpleGraph V} {s : G.edgeSet → ℤ}
    {t : Fin 3 → V → V → ℤ} {a : Fin 3 → G.edgeSet → V → ℤ}
    (hcore : SchnyderILPCore G s t a)
    {u v w : V} (huw : u ≠ w) {e₁ e₂ : G.edgeSet}
    (he₁ : e₁.1 = s(u, v)) (he₂ : e₂.1 = s(v, w)) (i : Fin 3) :
    ¬ (a i e₁ w = 1 ∧ a i e₂ u = 1) := by
  rintro ⟨h1, h2⟩
  have huv : u ≠ v := by
    have hadj : G.Adj u v := by
      have hmem := e₁.2
      rw [he₁] at hmem
      exact hmem
    exact hadj.ne
  have hvw : v ≠ w := by
    have hadj : G.Adj v w := by
      have hmem := e₂.2
      rw [he₂] at hmem
      exact hmem
    exact hadj.ne
  have hw_not : w ∉ e₁.1 := by rw [he₁]; simp [Sym2.mem_iff, huw.symm, hvw.symm]
  have hu_not : u ∉ e₂.1 := by rw [he₂]; simp [Sym2.mem_iff, huv, huw]
  have htuw : a i e₁ w ≤ t i u w := hcore.2.2.2.2.1 i e₁ u w (by rw [he₁]; simp) hw_not
  have htwu : a i e₂ u ≤ t i w u := hcore.2.2.2.2.1 i e₂ w u (by rw [he₂]; simp) hu_not
  have htot := hcore.2.2.2.2.2.2 i u w huw
  omega

/-- Construct an ILP assignment `(t, a)` from any `IsSchnyderOrders (subgraphOf G s) R`,
additionally satisfying `(2c)` and placing a single `1` on each realized `(e, v)` pair. -/
private lemma schnyderILP_of_isSchnyderOrders {G : SimpleGraph V} {s : G.edgeSet → ℤ}
    (hs : IsBinary s) {R : Fin 3 → V → V → Prop}
    (hR : IsSchnyderOrders (subgraphOf G s) R) :
    ∃ (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ),
      SchnyderILPCore G s t a ∧ SchnyderILPIntersect t ∧
      (∀ (i : Fin 3) (e : G.edgeSet) (v : V),
        a i e v = 1 → s e = 1 ∧ v ∉ e.1 ∧ ∀ u ∈ e.1, R i u v) ∧
      (∀ (i : Fin 3) (e : G.edgeSet) (v : V),
        s e = 1 → v ∉ e.1 → (∀ u ∈ e.1, R i u v) →
        (∀ j : Fin 3, j ≠ i → ¬ ∀ u ∈ e.1, R j u v) →
        a i e v = 1 ∧ ∀ j : Fin 3, j ≠ i → a j e v = 0) := by
  classical
  let t : Fin 3 → V → V → ℤ := fun i u v ↦ if R i u v then 1 else 0
  let a : Fin 3 → G.edgeSet → V → ℤ := fun i e v ↦
    if s e = 1 ∧ v ∉ e.1 ∧ ∀ u ∈ e.1, R i u v then 1 else 0
  refine ⟨t, a, ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i u
    refine isBinary_iff.mpr fun v ↦ ?_
    dsimp only [t]
    split_ifs <;> simp
  · intro i e
    refine isBinary_iff.mpr fun v ↦ ?_
    dsimp only [a]
    split_ifs <;> simp
  · intro e v hv
    rcases hs.eq_zero_or_one e with hs0 | hs1
    · rw [hs0]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      dsimp only [a]; split_ifs <;> omega
    · rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ x y =>
        have hxy : (subgraphOf G s).Adj x y := (subgraphOf_adj_iff G s x y).mpr ⟨he', hs1⟩
        have hvx : v ≠ x := fun h ↦ hv (by simp [h])
        have hvy : v ≠ y := fun h ↦ hv (by simp [h])
        obtain ⟨i, hxi, hyi⟩ := hR.exists_lt hxy v hvx hvy
        have hai : a i ⟨s(x, y), he'⟩ v = 1 := by
          dsimp only [a]
          have hcond : s ⟨s(x, y), he'⟩ = 1 ∧ v ∉ s(x, y) ∧ ∀ u ∈ s(x, y), R i u v := by
            refine ⟨hs1, hv, fun u hu ↦ ?_⟩
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact hxi
            · exact hyi
          split_ifs
          · rfl
        rw [hs1, ← hai]
        exact Finset.single_le_sum (f := fun j : Fin 3 ↦ a j ⟨s(x, y), he'⟩ v)
          (fun j _ ↦ by dsimp only [a]; split_ifs <;> omega) (Finset.mem_univ i)
  · intro i e u v hu hv
    dsimp only [a, t]
    split_ifs with h1 h2
    · omega
    · exact (h2 (h1.2.2 u hu)).elim
    · omega
    · omega
  · intro i u v w _ _ _
    have := hR.isStrictTotalOrder i
    dsimp only [t]
    split_ifs with h1 h2 h3
    · omega
    · exact (h3 (trans_of (R i) h1 h2)).elim
    all_goals omega
  · intro i u v huv
    have := hR.isStrictTotalOrder i
    dsimp only [t]
    rcases trichotomous (r := R i) u v with h | h | h
    · have hnot : ¬ R i v u := fun h' ↦ irrefl_of (R i) u (trans_of (R i) h h')
      simp [h, hnot]
    · exact (huv h).elim
    · have hnot : ¬ R i u v := fun h' ↦ irrefl_of (R i) u (trans_of (R i) h' h)
      simp [h, hnot]
  · intro u v _
    have hinter := hR.inter_empty u v
    rw [Fin.sum_univ_three]
    dsimp only [t]
    split_ifs with h0 h1 h2
    · exfalso
      refine hinter fun i ↦ ?_
      have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
      rcases hfin3 i with rfl | rfl | rfl <;> assumption
    all_goals omega
  · intro i e v ha1
    dsimp only [a] at ha1
    split_ifs at ha1 with hc
    · exact hc
    · omega
  · intro i e v hs1 hv hall huniq
    refine ⟨?_, fun j hji ↦ ?_⟩
    · dsimp only [a]
      split_ifs with h
      · rfl
      · exact (h ⟨hs1, hv, hall⟩).elim
    · dsimp only [a]
      simp [huniq j hji]

/-- **Schnyder Orders ILP Equivalence (without optional `(2c)`)** (`main.tex:507–519`):
the core constraints `(2a), (2b), (2d), (2e)` characterize topological planarity of `subgraphOf G s`
without needing the empty-intersection constraint `(2c)`. -/
theorem schnyderILP_iff_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) (s : G.edgeSet → ℤ) :
    (∃ (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ), SchnyderILPCore G s t a) ↔
      IsBinary s ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  constructor
  · rintro ⟨t, a, hcore⟩
    obtain ⟨htot, hedge⟩ := schnyderILP_orders_of_core hcore
    exact ⟨hcore.1, isTopologicallyPlanar_of_three_orders_edge htot hedge⟩
  · rintro ⟨hs, hplan⟩
    obtain ⟨R, hR⟩ := (schnyder_lemma_2_1 (subgraphOf G s) 3).mp
      ((schnyder_theorem (subgraphOf G s)).mp hplan)
    obtain ⟨t, a, hcore, _⟩ := schnyderILP_of_isSchnyderOrders hs hR
    exact ⟨t, a, hcore⟩

/-- **Schnyder Orders ILP Equivalence (with optional `(2c)`)** (`main.tex:507–511`):
adding the empty-intersection constraints `(2c)` characterizes the exact same set of planar
subgraphs. -/
theorem schnyderILP_with_intersect_iff_isTopologicallyPlanar [Finite V]
    (G : SimpleGraph V) (s : G.edgeSet → ℤ) :
    (∃ (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ),
      SchnyderILPCore G s t a ∧ SchnyderILPIntersect t) ↔
      IsBinary s ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  constructor
  · rintro ⟨t, a, hcore, _⟩
    exact (schnyderILP_iff_isTopologicallyPlanar G s).mp ⟨t, a, hcore⟩
  · rintro ⟨hs, hplan⟩
    obtain ⟨R, hR⟩ := (schnyder_lemma_2_1 (subgraphOf G s) 3).mp
      ((schnyder_theorem (subgraphOf G s)).mp hplan)
    obtain ⟨t, a, hcore, hint, _⟩ := schnyderILP_of_isSchnyderOrders hs hR
    exact ⟨t, a, hcore, hint⟩

/-- Auxiliary: any injective partial map on `Fin 3` extends to a permutation of `Fin 3`. -/
private lemma exists_perm_fin3_extending (P : Fin 3 → Prop) (f : Fin 3 → Fin 3)
    (hinj : ∀ i j : Fin 3, P i → P j → f i = f j → i = j) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, P i → σ i = f i := by
  classical
  -- Enumerate the `3` elements explicitly; each `P i` is either true or false.
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
  have hex_other : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact (hab rfl).elim
  have hex_two : ∀ a : Fin 3, ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
    intro a
    rcases hfin3 a with rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have mkPerm : ∀ y0 y1 y2 : Fin 3, y0 ≠ y1 → y0 ≠ y2 → y1 ≠ y2 →
      ∃ σ : Equiv.Perm (Fin 3), σ 0 = y0 ∧ σ 1 = y1 ∧ σ 2 = y2 := by
    intro y0 y1 y2 h01 h02 h12
    let g : Fin 3 → Fin 3
      | 0 => y0
      | 1 => y1
      | 2 => y2
    have hginj : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (h01 hab).elim
      · exact (h02 hab).elim
      · exact (h01 hab.symm).elim
      · rfl
      · exact (h12 hab).elim
      · exact (h02 hab.symm).elim
      · exact (h12 hab.symm).elim
      · rfl
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), rfl, rfl, rfl⟩
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2
  · have h01 : f 0 ≠ f 1 := fun h ↦ absurd (hinj 0 1 h0 h1 h) (by decide)
    have h02 : f 0 ≠ f 2 := fun h ↦ absurd (hinj 0 2 h0 h2 h) (by decide)
    have h12 : f 1 ≠ f 2 := fun h ↦ absurd (hinj 1 2 h1 h2 h) (by decide)
    obtain ⟨σ, s0, s1, s2⟩ := mkPerm (f 0) (f 1) (f 2) h01 h02 h12
    exact ⟨σ, fun i _ ↦ by rcases hfin3 i with rfl | rfl | rfl <;> assumption⟩
  · have h01 : f 0 ≠ f 1 := fun h ↦ absurd (hinj 0 1 h0 h1 h) (by decide)
    obtain ⟨c, hc0, hc1⟩ := hex_other (f 0) (f 1) h01
    obtain ⟨σ, s0, s1, _⟩ := mkPerm (f 0) (f 1) c h01 hc0.symm hc1.symm
    exact ⟨σ, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact s0
      · exact s1
      · exact (h2 hi).elim⟩
  · have h02 : f 0 ≠ f 2 := fun h ↦ absurd (hinj 0 2 h0 h2 h) (by decide)
    obtain ⟨c, hc0, hc2⟩ := hex_other (f 0) (f 2) h02
    obtain ⟨σ, s0, _, s2⟩ := mkPerm (f 0) c (f 2) hc0.symm h02 hc2
    exact ⟨σ, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact s0
      · exact (h1 hi).elim
      · exact s2⟩
  · obtain ⟨b, c, hb, hc, hbc⟩ := hex_two (f 0)
    obtain ⟨σ, s0, _, _⟩ := mkPerm (f 0) b c hb.symm hc.symm hbc
    exact ⟨σ, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact s0
      · exact (h1 hi).elim
      · exact (h2 hi).elim⟩
  · have h12 : f 1 ≠ f 2 := fun h ↦ absurd (hinj 1 2 h1 h2 h) (by decide)
    obtain ⟨c, hc1, hc2⟩ := hex_other (f 1) (f 2) h12
    obtain ⟨σ, _, s1, s2⟩ := mkPerm c (f 1) (f 2) hc1 hc2 h12
    exact ⟨σ, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact (h0 hi).elim
      · exact s1
      · exact s2⟩
  · obtain ⟨b, c, hb, hc, hbc⟩ := hex_two (f 1)
    obtain ⟨σ, _, s1, _⟩ := mkPerm b (f 1) c hb hbc hc.symm
    exact ⟨σ, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact (h0 hi).elim
      · exact s1
      · exact (h2 hi).elim⟩
  · obtain ⟨b, c, hb, hc, hbc⟩ := hex_two (f 2)
    obtain ⟨σ, _, _, s2⟩ := mkPerm b c (f 2) hbc hb hc
    exact ⟨σ, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact (h0 hi).elim
      · exact (h1 hi).elim
      · exact s2⟩
  · exact ⟨1, fun i hi ↦ by
      rcases hfin3 i with rfl | rfl | rfl
      · exact (h0 hi).elim
      · exact (h1 hi).elim
      · exact (h2 hi).elim⟩

/-- Auxiliary: permuting the `3` orders preserves `IsSchnyderOrders`. -/
private lemma isSchnyderOrders_comp_perm {H : SimpleGraph V} {R : Fin 3 → V → V → Prop}
    (hR : IsSchnyderOrders H R) (σ : Equiv.Perm (Fin 3)) :
    IsSchnyderOrders H (fun i ↦ R (σ i)) := by
  refine isSchnyderOrders_iff.mpr ⟨fun i ↦ hR.isStrictTotalOrder (σ i),
    fun x y hall ↦ hR.inter_empty x y fun j ↦ by
      have h := hall (σ.symm j)
      simpa only [Equiv.apply_symm_apply] using h,
    fun x y hxy z hzx hzy ↦ ?_⟩
  obtain ⟨j, hxj, hyj⟩ := hR.exists_lt hxy z hzx hzy
  exact ⟨σ.symm j, by simpa only [Equiv.apply_symm_apply] using hxj,
    by simpa only [Equiv.apply_symm_apply] using hyj⟩

/-- **Soundness of Triangle Symmetry Breaking `(2f)`** (`main.tex:520–524`):
for any triangle on distinct vertices `v 0, v 1, v 2` with opposite edges `e 0 = {v 1, v 2}`,
`e 1 = {v 2, v 0}`, `e 2 = {v 0, v 1}` in `G`, adding `(2f)` (together with `(2c)`) preserves
exact equivalence with topological planarity of `subgraphOf G s`. -/
theorem schnyderILP_symBreak_triangle_iff_isTopologicallyPlanar [Finite V]
    (G : SimpleGraph V) (s : G.edgeSet → ℤ)
    (v : Fin 3 → V) (hv : Function.Injective v) (e : Fin 3 → G.edgeSet)
    (he0 : (e 0).1 = s(v 1, v 2)) (he1 : (e 1).1 = s(v 2, v 0)) (he2 : (e 2).1 = s(v 0, v 1)) :
    (∃ (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ),
      SchnyderILPCore G s t a ∧ SchnyderILPIntersect t ∧
      SchnyderILPTriangleSymBreak G a v e) ↔
      IsBinary s ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  classical
  constructor
  · rintro ⟨t, a, hcore, _, _⟩
    exact (schnyderILP_iff_isTopologicallyPlanar G s).mp ⟨t, a, hcore⟩
  · rintro ⟨hs, hplan⟩
    obtain ⟨R, hR⟩ := (schnyder_lemma_2_1 (subgraphOf G s) 3).mp
      ((schnyder_theorem (subgraphOf G s)).mp hplan)
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
    have hmem_other : ∀ i j : Fin 3, i ≠ j → v i ∈ (e j).1 := by
      intro i j hij
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · exact (hij rfl).elim
      · rw [he1]; simp
      · rw [he2]; simp
      · rw [he0]; simp
      · exact (hij rfl).elim
      · rw [he2]; simp
      · rw [he0]; simp
      · rw [he1]; simp
      · exact (hij rfl).elim
    have hnot_self : ∀ i : Fin 3, v i ∉ (e i).1 := by
      intro i
      rcases hfin3 i with rfl | rfl | rfl
      · rw [he0]; simp [Sym2.mem_iff, hv.ne (by decide : (0 : Fin 3) ≠ 1),
          hv.ne (by decide : (0 : Fin 3) ≠ 2)]
      · rw [he1]; simp [Sym2.mem_iff, hv.ne (by decide : (1 : Fin 3) ≠ 2),
          hv.ne (by decide : (1 : Fin 3) ≠ 0)]
      · rw [he2]; simp [Sym2.mem_iff, hv.ne (by decide : (2 : Fin 3) ≠ 0),
          hv.ne (by decide : (2 : Fin 3) ≠ 1)]
    have hex_ord : ∀ i : Fin 3, s (e i) = 1 →
        ∃ k : Fin 3, ∀ u ∈ (e i).1, R k u (v i) := by
      intro i hsi
      rcases hfin3 i with rfl | rfl | rfl
      · have hadj : (subgraphOf G s).Adj (v 1) (v 2) :=
          (subgraphOf_adj_iff G s (v 1) (v 2)).mpr ⟨by have h := (e 0).2; rwa [he0] at h,
           by
             have heq : (⟨s(v 1, v 2), by have h := (e 0).2; rwa [he0] at h⟩ : G.edgeSet) = e 0 :=
               Subtype.ext he0.symm
             rwa [heq]⟩
        obtain ⟨k, h1, h2⟩ := hR.exists_lt hadj (v 0) (hv.ne (by decide)) (hv.ne (by decide))
        exact ⟨k, fun u hu ↦ by
          rw [he0] at hu
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
      · have hadj : (subgraphOf G s).Adj (v 2) (v 0) :=
          (subgraphOf_adj_iff G s (v 2) (v 0)).mpr ⟨by have h := (e 1).2; rwa [he1] at h,
           by
             have heq : (⟨s(v 2, v 0), by have h := (e 1).2; rwa [he1] at h⟩ : G.edgeSet) = e 1 :=
               Subtype.ext he1.symm
             rwa [heq]⟩
        obtain ⟨k, h1, h2⟩ := hR.exists_lt hadj (v 1) (hv.ne (by decide)) (hv.ne (by decide))
        exact ⟨k, fun u hu ↦ by
          rw [he1] at hu
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
      · have hadj : (subgraphOf G s).Adj (v 0) (v 1) :=
          (subgraphOf_adj_iff G s (v 0) (v 1)).mpr ⟨by have h := (e 2).2; rwa [he2] at h,
           by
             have heq : (⟨s(v 0, v 1), by have h := (e 2).2; rwa [he2] at h⟩ : G.edgeSet) = e 2 :=
               Subtype.ext he2.symm
             rwa [heq]⟩
        obtain ⟨k, h1, h2⟩ := hR.exists_lt hadj (v 2) (hv.ne (by decide)) (hv.ne (by decide))
        exact ⟨k, fun u hu ↦ by
          rw [he2] at hu
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
    let f : Fin 3 → Fin 3 := fun i ↦
      if h : s (e i) = 1 then (hex_ord i h).choose else 0
    have hf_spec : ∀ i : Fin 3, s (e i) = 1 → ∀ u ∈ (e i).1, R (f i) u (v i) := fun i h ↦ by
      dsimp only [f]; simp only [h, ↓reduceDIte]; exact (hex_ord i h).choose_spec
    have hf_inj : ∀ i j : Fin 3, s (e i) = 1 → s (e j) = 1 → f i = f j → i = j := by
      intro i j hi hj hfeq
      by_contra hne
      have h1 : R (f i) (v j) (v i) := hf_spec i hi (v j) (hmem_other j i (Ne.symm hne))
      have h2 : R (f i) (v i) (v j) := hfeq ▸ hf_spec j hj (v i) (hmem_other i j hne)
      have := hR.isStrictTotalOrder (f i)
      exact irrefl_of (R (f i)) (v i) (trans_of (R (f i)) h2 h1)
    obtain ⟨σ, hσ⟩ := exists_perm_fin3_extending (fun i ↦ s (e i) = 1) f hf_inj
    let R' : Fin 3 → V → V → Prop := fun i ↦ R (σ i)
    have hR' : IsSchnyderOrders (subgraphOf G s) R' := isSchnyderOrders_comp_perm hR σ
    let t : Fin 3 → V → V → ℤ := fun i u w ↦ if R' i u w then 1 else 0
    -- For the triangle pairs `(e i, v i)`, place `1` only in order `i` (when `s (e i) = 1`)
    -- and `0` in all other orders `j ≠ i`.
    let a : Fin 3 → G.edgeSet → V → ℤ := fun j edge w ↦
      if ∃ i : Fin 3, edge = e i ∧ w = v i then
        if edge = e j ∧ w = v j ∧ s (e j) = 1 then 1 else 0
      else if s edge = 1 ∧ w ∉ edge.1 ∧ ∀ u ∈ edge.1, R' j u w then 1 else 0
    have he_inj : Function.Injective e := by
      intro i j hij
      by_contra hne
      have hmem : v i ∈ (e j).1 := hmem_other i j hne
      rw [← hij] at hmem
      exact hnot_self i hmem
    obtain ⟨t0, _, hcore0, hint0, _, _⟩ := schnyderILP_of_isSchnyderOrders hs hR'
    -- Verify `t` coincides with the `t` from `schnyderILP_of_isSchnyderOrders` via direct proof.
    refine ⟨t, a, ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i u; refine isBinary_iff.mpr fun w ↦ ?_; dsimp only [t]; split_ifs <;> simp
    · intro i edge; refine isBinary_iff.mpr fun w ↦ ?_; dsimp only [a]; split_ifs <;> simp
    · intro edge w hw
      by_cases htri : ∃ i : Fin 3, edge = e i ∧ w = v i
      · obtain ⟨i, rfl, rfl⟩ := htri
        rcases hs.eq_zero_or_one (e i) with hs0 | hs1
        · rw [hs0]
          refine Finset.sum_nonneg fun j _ ↦ ?_
          dsimp only [a]; split_ifs <;> omega
        · have hai : a i (e i) (v i) = 1 := by
            dsimp only [a]
            have h1 : ∃ k : Fin 3, e i = e k ∧ v i = v k := ⟨i, rfl, rfl⟩
            simp only [h1, ↓reduceIte, hs1, and_self]
          rw [hs1, ← hai]
          exact Finset.single_le_sum (f := fun j : Fin 3 ↦ a j (e i) (v i))
            (fun j _ ↦ by dsimp only [a]; split_ifs <;> omega) (Finset.mem_univ i)
      · rcases hs.eq_zero_or_one edge with hs0 | hs1
        · rw [hs0]
          refine Finset.sum_nonneg fun j _ ↦ ?_
          dsimp only [a]; split_ifs <;> omega
        · rcases edge with ⟨e', he'⟩
          induction e' using Sym2.ind with
          | _ x y =>
            have hxy : (subgraphOf G s).Adj x y := (subgraphOf_adj_iff G s x y).mpr ⟨he', hs1⟩
            have hwx : w ≠ x := fun h ↦ hw (by simp [h])
            have hwy : w ≠ y := fun h ↦ hw (by simp [h])
            obtain ⟨i, hxi, hyi⟩ := hR'.exists_lt hxy w hwx hwy
            have hai : a i ⟨s(x, y), he'⟩ w = 1 := by
              dsimp only [a]
              have hcond : s ⟨s(x, y), he'⟩ = 1 ∧ w ∉ s(x, y) ∧ ∀ u ∈ s(x, y), R' i u w := by
                refine ⟨hs1, hw, fun u hu ↦ ?_⟩
                rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
              split_ifs
              rfl
            rw [hs1, ← hai]
            exact Finset.single_le_sum (f := fun j : Fin 3 ↦ a j ⟨s(x, y), he'⟩ w)
              (fun j _ ↦ by dsimp only [a]; split_ifs <;> omega) (Finset.mem_univ i)
    · intro j edge u w hu hw
      dsimp only [a, t]
      split_ifs with h1 h2 h3
      · omega
      · exfalso
        rcases h2 with ⟨he_eq, hw_eq, hsj⟩
        rw [he_eq] at hu
        rw [hw_eq] at h3
        apply h3
        change R (σ j) u (v j)
        rw [hσ j hsj]
        exact hf_spec j hsj u hu
      · omega
      · omega
      · omega
      · exact (‹¬ R' j u w› (‹_ ∧ _ ∧ ∀ u ∈ edge.1, R' j u w›.2.2 u hu)).elim
      · omega
      · omega
    · intro i u w₁ w₂ _ _ _
      have := hR'.isStrictTotalOrder i
      dsimp only [t]
      split_ifs with h1 h2 h3
      · omega
      · exact (h3 (trans_of (R' i) h1 h2)).elim
      all_goals omega
    · intro i u w huw
      have := hR'.isStrictTotalOrder i
      dsimp only [t]
      rcases trichotomous (r := R' i) u w with h | h | h
      · have hnot : ¬ R' i w u := fun h' ↦ irrefl_of (R' i) u (trans_of (R' i) h h')
        simp [h, hnot]
      · exact (huw h).elim
      · have hnot : ¬ R' i u w := fun h' ↦ irrefl_of (R' i) u (trans_of (R' i) h' h)
        simp [h, hnot]
    · intro u w _
      have hinter := hR'.inter_empty u w
      rw [Fin.sum_univ_three]
      dsimp only [t]
      split_ifs with h0 h1 h2
      · exfalso
        refine hinter fun i ↦ ?_
        rcases hfin3 i with rfl | rfl | rfl <;> assumption
      all_goals omega
    · intro i
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      dsimp only [a]
      have htri : ∃ k : Fin 3, e i = e k ∧ v i = v k := ⟨i, rfl, rfl⟩
      have hnot : ¬ (e i = e j ∧ v i = v j ∧ s (e j) = 1) :=
        fun h ↦ hji (he_inj h.1).symm
      simp only [htri, hnot, ↓reduceIte]

/-- **Soundness of Adjacent-Edge Symmetry Breaking** (`main.tex:526`):
for any two adjacent edges `e₀ = {v₁, v₂}` and `e₁ = {v₂, v₀}` with pairwise distinct vertices
`v₀, v₁, v₂` in `G`, adding the two-edge symmetry-breaking constraint (together with `(2c)`)
preserves exact equivalence with topological planarity of `subgraphOf G s`. -/
theorem schnyderILP_symBreak_adjacent_iff_isTopologicallyPlanar [Finite V]
    (G : SimpleGraph V) (s : G.edgeSet → ℤ)
    (v₀ v₁ v₂ : V) (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (e₀ e₁ : G.edgeSet) (he0 : e₀.1 = s(v₁, v₂)) (he1 : e₁.1 = s(v₂, v₀)) :
    (∃ (t : Fin 3 → V → V → ℤ) (a : Fin 3 → G.edgeSet → V → ℤ),
      SchnyderILPCore G s t a ∧ SchnyderILPIntersect t ∧
      SchnyderILPAdjacentSymBreak G a v₀ v₁ e₀ e₁) ↔
      IsBinary s ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  classical
  constructor
  · rintro ⟨t, a, hcore, _, _⟩
    exact (schnyderILP_iff_isTopologicallyPlanar G s).mp ⟨t, a, hcore⟩
  · rintro ⟨hs, hplan⟩
    obtain ⟨R, hR⟩ := (schnyder_lemma_2_1 (subgraphOf G s) 3).mp
      ((schnyder_theorem (subgraphOf G s)).mp hplan)
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
    have he01 : e₀ ≠ e₁ := fun h ↦ by
      have hm : v₀ ∈ e₁.1 := by rw [he1]; simp
      rw [← h, he0] at hm
      rcases Sym2.mem_iff.mp hm with h1 | h2
      · exact h01 h1
      · exact h02 h2
    have hex0 : s e₀ = 1 → ∃ k : Fin 3, ∀ u ∈ e₀.1, R k u v₀ := fun hs0 ↦ by
      have hadj : (subgraphOf G s).Adj v₁ v₂ :=
        (subgraphOf_adj_iff G s v₁ v₂).mpr
          ⟨by have h := e₀.2; rwa [he0] at h,
           by
             have heq : (⟨s(v₁, v₂), by have h := e₀.2; rwa [he0] at h⟩ : G.edgeSet) = e₀ :=
               Subtype.ext he0.symm
             rwa [heq]⟩
      obtain ⟨k, h1, h2⟩ := hR.exists_lt hadj v₀ h01 h02
      exact ⟨k, fun u hu ↦ by
        rw [he0] at hu; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
    have hex1 : s e₁ = 1 → ∃ k : Fin 3, ∀ u ∈ e₁.1, R k u v₁ := fun hs1 ↦ by
      have hadj : (subgraphOf G s).Adj v₂ v₀ :=
        (subgraphOf_adj_iff G s v₂ v₀).mpr
          ⟨by have h := e₁.2; rwa [he1] at h,
           by
             have heq : (⟨s(v₂, v₀), by have h := e₁.2; rwa [he1] at h⟩ : G.edgeSet) = e₁ :=
               Subtype.ext he1.symm
             rwa [heq]⟩
      obtain ⟨k, h1, h2⟩ := hR.exists_lt hadj v₁ h12 h01.symm
      exact ⟨k, fun u hu ↦ by
        rw [he1] at hu; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
    let P : Fin 3 → Prop := fun i ↦
      if i = 0 then s e₀ = 1 else if i = 1 then s e₁ = 1 else False
    let f : Fin 3 → Fin 3 := fun i ↦
      if hi0 : i = 0 then if h : s e₀ = 1 then (hex0 h).choose else 0
      else if hi1 : i = 1 then if h : s e₁ = 1 then (hex1 h).choose else 0
      else 0
    have hf0 : ∀ h : s e₀ = 1, ∀ u ∈ e₀.1, R (f 0) u v₀ := fun h ↦ by
      dsimp only [f]; simp only [↓reduceDIte, h]; exact (hex0 h).choose_spec
    have hf1 : ∀ h : s e₁ = 1, ∀ u ∈ e₁.1, R (f 1) u v₁ := fun h ↦ by
      dsimp only [f]
      simp only [Fin.isValue, one_ne_zero, ↓reduceDIte, h]
      exact (hex1 h).choose_spec
    have hf_inj : ∀ i j : Fin 3, P i → P j → f i = f j → i = j := by
      intro i j hi hj hfeq
      have hne01 : s e₀ = 1 → s e₁ = 1 → f 0 ≠ f 1 := fun hs0 hs1 hEq ↦ by
        have h1 : R (f 0) v₁ v₀ := hf0 hs0 v₁ (by rw [he0]; simp)
        have h2 : R (f 0) v₀ v₁ := hEq ▸ hf1 hs1 v₀ (by rw [he1]; simp)
        have := hR.isStrictTotalOrder (f 0)
        exact irrefl_of (R (f 0)) v₀ (trans_of (R (f 0)) h2 h1)
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · rfl
      · exact (hne01 (by simpa [P] using hi) (by simpa [P] using hj) hfeq).elim
      · simp [P] at hj
      · exact (hne01 (by simpa [P] using hj) (by simpa [P] using hi) hfeq.symm).elim
      · rfl
      · simp [P] at hj
      · simp [P] at hi
      · simp [P] at hi
      · rfl
    obtain ⟨σ, hσ⟩ := exists_perm_fin3_extending P f hf_inj
    let R' : Fin 3 → V → V → Prop := fun i ↦ R (σ i)
    have hR' : IsSchnyderOrders (subgraphOf G s) R' := isSchnyderOrders_comp_perm hR σ
    let t : Fin 3 → V → V → ℤ := fun i u w ↦ if R' i u w then 1 else 0
    let a : Fin 3 → G.edgeSet → V → ℤ := fun j edge w ↦
      if edge = e₀ ∧ w = v₀ then if j = 0 ∧ s e₀ = 1 then 1 else 0
      else if edge = e₁ ∧ w = v₁ then if j = 1 ∧ s e₁ = 1 then 1 else 0
      else if s edge = 1 ∧ w ∉ edge.1 ∧ ∀ u ∈ edge.1, R' j u w then 1 else 0
    refine ⟨t, a, ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i u; refine isBinary_iff.mpr fun w ↦ ?_; dsimp only [t]; split_ifs <;> simp
    · intro i edge; refine isBinary_iff.mpr fun w ↦ ?_; dsimp only [a]; split_ifs <;> simp
    · intro edge w hw
      by_cases hc0 : edge = e₀ ∧ w = v₀
      · rcases hc0 with ⟨he_eq, hw_eq⟩
        subst edge; subst w
        rcases hs.eq_zero_or_one e₀ with hs0 | hs1
        · rw [hs0]; refine Finset.sum_nonneg fun j _ ↦ by dsimp only [a]; split_ifs <;> omega
        · have ha0 : a 0 e₀ v₀ = 1 := by dsimp only [a]; simp [hs1]
          rw [hs1, ← ha0]
          exact Finset.single_le_sum (f := fun j : Fin 3 ↦ a j e₀ v₀)
            (fun j _ ↦ by dsimp only [a]; split_ifs <;> omega) (Finset.mem_univ 0)
      · by_cases hc1 : edge = e₁ ∧ w = v₁
        · rcases hc1 with ⟨he_eq, hw_eq⟩
          subst edge; subst w
          rcases hs.eq_zero_or_one e₁ with hs0 | hs1
          · rw [hs0]; refine Finset.sum_nonneg fun j _ ↦ by dsimp only [a]; split_ifs <;> omega
          · have ha1 : a 1 e₁ v₁ = 1 := by
              dsimp only [a]; simp [he01.symm, hs1]
            rw [hs1, ← ha1]
            exact Finset.single_le_sum (f := fun j : Fin 3 ↦ a j e₁ v₁)
              (fun j _ ↦ by dsimp only [a]; split_ifs <;> omega) (Finset.mem_univ 1)
        · rcases hs.eq_zero_or_one edge with hs0 | hs1
          · rw [hs0]; refine Finset.sum_nonneg fun j _ ↦ by dsimp only [a]; split_ifs <;> omega
          · rcases edge with ⟨e', he'⟩
            induction e' using Sym2.ind with
            | _ x y =>
              have hxy : (subgraphOf G s).Adj x y := (subgraphOf_adj_iff G s x y).mpr ⟨he', hs1⟩
              have hwx : w ≠ x := fun h ↦ hw (by simp [h])
              have hwy : w ≠ y := fun h ↦ hw (by simp [h])
              obtain ⟨i, hxi, hyi⟩ := hR'.exists_lt hxy w hwx hwy
              have hai : a i ⟨s(x, y), he'⟩ w = 1 := by
                dsimp only [a]
                have hcond : s ⟨s(x, y), he'⟩ = 1 ∧ w ∉ s(x, y) ∧ ∀ u ∈ s(x, y), R' i u w := by
                  refine ⟨hs1, hw, fun u hu ↦ ?_⟩
                  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
                split_ifs
                rfl
              rw [hs1, ← hai]
              exact Finset.single_le_sum (f := fun j : Fin 3 ↦ a j ⟨s(x, y), he'⟩ w)
                (fun j _ ↦ by dsimp only [a]; split_ifs <;> omega) (Finset.mem_univ i)
    · intro j edge u w hu hw
      dsimp only [a, t]
      split_ifs with h1 h2 h3
      · omega
      · exfalso
        rcases h1 with ⟨he_eq, hw_eq⟩
        rcases h2 with ⟨hj_eq, hs0⟩
        rw [he_eq] at hu
        rw [hw_eq, hj_eq] at h3
        apply h3
        change R (σ 0) u v₀
        rw [hσ 0 (by simpa [P] using hs0)]
        exact hf0 hs0 u hu
      · omega
      · omega
      · omega
      · exfalso
        rcases ‹edge = e₁ ∧ w = v₁› with ⟨he_eq, hw_eq⟩
        rcases ‹j = 1 ∧ s e₁ = 1› with ⟨hj_eq, hs1⟩
        rw [he_eq] at hu
        have hnotR : ¬ R' 1 u v₁ := by simpa only [hw_eq, hj_eq] using ‹¬ R' j u w›
        apply hnotR
        change R (σ 1) u v₁
        rw [hσ 1 (by simpa [P] using hs1)]
        exact hf1 hs1 u hu
      · omega
      · omega
      · omega
      · exact (‹¬ R' j u w› (‹_ ∧ _ ∧ ∀ u ∈ edge.1, R' j u w›.2.2 u hu)).elim
      · omega
      · omega
    · intro i u w₁ w₂ _ _ _
      have := hR'.isStrictTotalOrder i
      dsimp only [t]
      split_ifs with h1 h2 h3
      · omega
      · exact (h3 (trans_of (R' i) h1 h2)).elim
      all_goals omega
    · intro i u w huw
      have := hR'.isStrictTotalOrder i
      dsimp only [t]
      rcases trichotomous (r := R' i) u w with h | h | h
      · have hnot : ¬ R' i w u := fun h' ↦ irrefl_of (R' i) u (trans_of (R' i) h h')
        simp [h, hnot]
      · exact (huw h).elim
      · have hnot : ¬ R' i u w := fun h' ↦ irrefl_of (R' i) u (trans_of (R' i) h' h)
        simp [h, hnot]
    · intro u w _
      have hinter := hR'.inter_empty u w
      rw [Fin.sum_univ_three]
      dsimp only [t]
      split_ifs with h0 h1 h2
      · exfalso
        refine hinter fun i ↦ ?_
        rcases hfin3 i with rfl | rfl | rfl <;> assumption
      all_goals omega
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      dsimp only [a]; simp [hj0]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
      dsimp only [a]; simp [he01.symm, hj1]

end SchnyderILPTheorems

end Papers.arxiv_1804_07143
