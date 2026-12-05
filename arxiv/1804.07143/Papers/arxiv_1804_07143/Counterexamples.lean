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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.Defs
public import Papers.arxiv_1804_07143.FacialWalks
public import Papers.arxiv_1804_07143.LeftRightTheory
public import Papers.arxiv_1804_07143.LeftRightTreeILP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Papers.arxiv_1804_07143.LeftRightEmbedding
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Formalization Notes Counterexamples

This module proves the three concrete counterexamples documented in `README.md`
(`## Formalization Notes`) for `arXiv:1804.07143`:

1. `facialWalks_disconnected_counterexample` (`main.tex:415–426`): on the 8-vertex biconnected
   minimum-degree-3 non-planar graph `fwCounterexampleG = (K_5 ⊔ K_3) + {(0,5),(1,6),(2,7)}`,
   the disconnected non-planar subgraph `K_5 ⊔ K_3` satisfies `(1a)–(1l)` (including `(1b)` and
   `(1c)`) and strictly exceeds `maxPlanarSubgraphWeight` under positive weights (`103 > 96`).
2. `lrc_literal_P3_counterexample` (`main.tex:568`): on the 6-vertex biconnected minimum-degree-3
   non-planar graph `p3CounterexampleG = K_{3,3} + (0,1)` with a concrete Trémaux tree `T`, the
   constant coloring satisfies P1, P2, and the printed `LiteralP3` condition, while no valid
   Left-Right coloring exists under the corrected P3 rule (`IsTOppositeP3`).
3. `lrc_without_indeg_k33_counterexample` (`main.tex:602, 604–612, 620–627`): on `K_{3,3}`
   (`k33Fin6`), omitting the optional-marked in-degree constraints `(3l)–(3m)` admits a feasible
   solution of `(3a)–(3k), (3o)–(3q)` selecting all `9` edges (`subgraphOf k33Fin6 s = k33Fin6`),
   even though `K_{3,3}` is non-planar.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. Shared Graph-Connectivity & Non-Planarity Helpers -/

section Helpers

variable {V W : Type*}

theorem isTopologicalMinor_refl (G : SimpleGraph V) : SimpleGraph.IsTopologicalMinor G G := by
  refine ⟨id, Function.injective_id, fun _ _ h ↦ Walk.cons h Walk.nil,
    fun _ _ _ ↦ rfl, fun _ _ h ↦ ?_, fun _ _ _ w hw ↦ ?_,
    fun _ _ _ _ _ _ _ z hz₁ hz₂ ↦ ?_⟩
  · rw [Walk.isPath_def]; simp [h.ne]
  · simpa [Walk.support_cons, Walk.support_nil] using hw
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hz₁ hz₂
    exact ⟨hz₁, hz₂⟩

theorem not_isTopologicallyPlanar_K5 : ¬ (completeGraph (Fin 5)).IsTopologicallyPlanar := fun h ↦
  ((kuratowski_theorem _).mp h).not_isTopologicalMinor_completeGraph_fin5
    (isTopologicalMinor_refl _)

theorem not_isTopologicallyPlanar_K33 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsTopologicallyPlanar := fun h ↦
  ((kuratowski_theorem _).mp h).not_isTopologicalMinor_completeBipartiteGraph_fin3
    (isTopologicalMinor_refl _)

/-- Lower bound on the edge count of any graph containing `H` as a topological minor. -/
theorem ncard_edgeSet_le_of_isTopologicalMinor [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hm : SimpleGraph.IsTopologicalMinor H G) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype V
  rcases hm with ⟨f, hf, P, hrev, hpath, havoid, hdisj⟩
  -- For each edge `e ∈ H.edgeSet`, pick the first edge on `P hadj`; distinct `H`-edges yield
  -- distinct `G`-edges by internal disjointness of `P`.
  have hpick_walk : ∀ {a b : V} (p : G.Walk a b), a ≠ b → ∃ g : G.edgeSet, g.1 ∈ p.edges := by
    intro a b p hab
    cases p with
    | nil => exact (hab rfl).elim
    | @cons _ w _ hfw _ => exact ⟨⟨s(a, w), hfw⟩, by simp⟩
  have hpick : ∀ e : H.edgeSet, ∃ g : G.edgeSet, ∃ (u v : W) (h : H.Adj u v),
      e.1 = s(u, v) ∧ g.1 ∈ (P h).edges := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := he
      obtain ⟨g, hg⟩ := hpick_walk (P huv) (fun h ↦ huv.ne (hf h))
      exact ⟨g, u, v, huv, rfl, hg⟩
  choose φ hφ using hpick
  have hinj : Function.Injective φ := by
    intro e₁ e₂ hEq
    obtain ⟨u₁, v₁, h₁, he₁, hm₁⟩ := hφ e₁
    obtain ⟨u₂, v₂, h₂, he₂, hm₂⟩ := hφ e₂
    rw [hEq] at hm₁
    by_contra hne
    have hsne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ hne (Subtype.ext (he₁.trans (h.trans he₂.symm)))
    generalize hφ2 : φ e₂ = g_sub at hm₁ hm₂
    rcases g_sub with ⟨g, hg⟩
    induction g using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj hg
      have ha₁ : a ∈ (P h₁).support := Walk.fst_mem_support_of_mem_edges _ hm₁
      have hb₁ : b ∈ (P h₁).support := Walk.snd_mem_support_of_mem_edges _ hm₁
      have ha₂ : a ∈ (P h₂).support := Walk.fst_mem_support_of_mem_edges _ hm₂
      have hb₂ : b ∈ (P h₂).support := Walk.snd_mem_support_of_mem_edges _ hm₂
      obtain ⟨ha1_end, ha2_end⟩ := hdisj h₁ h₂ hsne a ha₁ ha₂
      obtain ⟨hb1_end, hb2_end⟩ := hdisj h₁ h₂ hsne b hb₁ hb₂
      have hset : ({a, b} : Set V) = {f u₁, f v₁} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases ha1_end with rfl | rfl <;> rcases hb1_end with rfl | rfl
        · exact (hab rfl).elim
        · tauto
        · tauto
        · exact (hab rfl).elim
      have hset2 : ({a, b} : Set V) = {f u₂, f v₂} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases ha2_end with rfl | rfl <;> rcases hb2_end with rfl | rfl
        · exact (hab rfl).elim
        · tauto
        · tauto
        · exact (hab rfl).elim
      have heq_s : s(f u₁, f v₁) = s(f u₂, f v₂) := by
        have h1 : f u₁ ∈ ({f u₂, f v₂} : Set V) := by rw [← hset2, hset]; exact Or.inl rfl
        have h2 : f v₁ ∈ ({f u₂, f v₂} : Set V) := by rw [← hset2, hset]; exact Or.inr rfl
        have hne1 : f u₁ ≠ f v₁ := fun h ↦ h₁.ne (hf h)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne1 (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact (hne1 (h1.trans h2.symm)).elim
      rcases Sym2.eq_iff.mp heq_s with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hsne (Sym2.eq_iff.mpr (Or.inl ⟨hf hu, hf hv⟩))
      · exact hsne (Sym2.eq_iff.mpr (Or.inr ⟨hf hu, hf hv⟩))
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective φ hinj

theorem ncard_le_of_isTopologicalMinor [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hm : SimpleGraph.IsTopologicalMinor H G) :
    Nat.card W ≤ Nat.card V := by
  cases nonempty_fintype W
  cases nonempty_fintype V
  rcases hm with ⟨f, hf, -⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

/-- Every finite graph on `n ≥ 3` vertices that stays connected after deleting any single vertex
is 2-vertex-connected. -/
private lemma isVertexConnected_two_of_delete_connected {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n))
    (hdel : ∀ x u v : Fin n, ∀ (hu : u ≠ x) (hv : v ≠ x),
      (G.induce ({x}ᶜ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    G.IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hn
  · intro a b
    have hcard : s.ncard < 2 := by
      have hfin := Set.toFinite s
      rw [← hfin.cast_ncard_eq] at hs
      exact_mod_cast hs
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hs_eq : s = {x} := by
        apply Set.Subset.antisymm
        · intro y hy
          by_contra hyx
          have hsub : ({x, y} : Set (Fin n)) ⊆ s := Set.pair_subset hx hy
          have h2 : ({x, y} : Set (Fin n)).ncard = 2 := Set.ncard_pair (Ne.symm hyx)
          have hle := Set.ncard_le_ncard hsub (Set.toFinite s)
          omega
        · exact Set.singleton_subset_iff.mpr hx
      have ha_ne : a.1 ≠ x := fun h ↦ a.2 (show a.1 ∈ s from h.symm ▸ hx)
      have hb_ne : b.1 ≠ x := fun h ↦ b.2 (show b.1 ∈ s from h.symm ▸ hx)
      obtain ⟨p⟩ := hdel x a.1 b.1 ha_ne hb_ne
      have hlift : ∀ {u v : ({x}ᶜ : Set (Fin n))}, (G.induce ({x}ᶜ : Set (Fin n))).Walk u v →
          (G.induce sᶜ).Reachable ⟨u.1, by rw [hs_eq]; exact u.2⟩ ⟨v.1,
            by rw [hs_eq]; exact v.2⟩ := by
        intro u v w
        induction w with
        | nil => exact Reachable.refl _
        | @cons u v z huv _ ihw =>
          exact (show (G.induce sᶜ).Adj ⟨u.1, by rw [hs_eq]; exact u.2⟩
            ⟨v.1, by rw [hs_eq]; exact v.2⟩ from huv).reachable.trans ihw
      exact hlift p
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      -- Pick any `x` distinct from `a.1` and `b.1` (exists since `n ≥ 3`).
      have hex : ∃ x : Fin n, x ≠ a.1 ∧ x ≠ b.1 := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a.1, b.1} := fun x _ ↦ by
          by_cases h1 : x = a.1
          · exact Finset.mem_insert_self _ _ |> (h1 ▸ ·)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x h1))
        have hle := Finset.card_le_card hsub
        have h2 : ({a.1, b.1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨x, hxa, hxb⟩ := hex
      obtain ⟨p⟩ := hdel x a.1 b.1 hxa.symm hxb.symm
      have hlift : ∀ {u v : ({x}ᶜ : Set (Fin n))}, (G.induce ({x}ᶜ : Set (Fin n))).Walk u v →
          (G.induce sᶜ).Reachable ⟨u.1, by rw [hne]; exact Set.notMem_empty _⟩
            ⟨v.1, by rw [hne]; exact Set.notMem_empty _⟩ := by
        intro u v w
        induction w with
        | nil => exact Reachable.refl _
        | @cons u v z huv _ ihw =>
          exact (show (G.induce sᶜ).Adj ⟨u.1, by rw [hne]; exact Set.notMem_empty _⟩
            ⟨v.1, by rw [hne]; exact Set.notMem_empty _⟩ from huv).reachable.trans ihw
      exact hlift p

/-- Helper: reachability in `G.induce ({x}ᶜ)` from an explicit 1-step or 2-step path. -/
private lemma reach_induce_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {x u v : Fin n}
    (hu : u ≠ x) (hv : v ≠ x) (h : G.Adj u v) :
    (G.induce ({x}ᶜ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  (show (G.induce ({x}ᶜ : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h).reachable

/-- Helper: `3 ≤ s.ncard` whenever `s` contains three pairwise distinct elements. -/
private lemma three_le_ncard_of_subset {n : ℕ} {s : Set (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hsub : ({a, b, c} : Set (Fin n)) ⊆ s) :
    3 ≤ s.ncard := by
  have h1 : a ∉ ({b, c} : Set (Fin n)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hab, hac⟩
  have h2 : b ∉ ({c} : Set (Fin n)) := by simp [hbc]
  have hcard : ({a, b, c} : Set (Fin n)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_singleton]
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite s)

/-- Helper: sum over `G.Dart` equals sum over adjacent pairs `(u, v) : Fin n × Fin n`. -/
private lemma sum_dart_eq_prod {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.Dart] [DecidableRel G.Adj]
    (f : G.Dart → ℤ) (g : Fin n → Fin n → ℤ)
    (hfg : ∀ d : G.Dart, f d = g d.fst d.snd) :
    (∑ d : G.Dart, f d) = ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0 := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦ if G.Adj p.1 p.2 then g p.1 p.2 else 0),
    ← Finset.sum_filter (p := fun p : Fin n × Fin n ↦ G.Adj p.1 p.2)]
  refine Finset.sum_bij (fun d _ ↦ d.toProd) ?_ ?_ ?_ ?_
  · intro d _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact d.adj
  · intro a _ b _ h; exact Dart.ext _ _ h
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  · intro d _; exact hfg d

/-- Helper: `2 * ∑ e : G.edgeSet, f e` equals the sum over ordered adjacent pairs `(u, v)`. -/
private lemma two_mul_sum_edgeSet_eq_prod {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] [DecidableRel G.Adj]
    (f : G.edgeSet → ℤ) (g : Fin n → Fin n → ℤ)
    (hfg : ∀ (u v : Fin n) (h : G.Adj u v), f ⟨s(u, v), h⟩ = g u v) :
    2 * (∑ e : G.edgeSet, f e) = ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0 := by
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hd : (∑ d : G.Dart, f ⟨d.edge, d.edge_mem⟩) = 2 * (∑ e : G.edgeSet, f e) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      (fun d ↦ f ⟨d.edge, d.edge_mem⟩)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      let d₁ : G.Dart := ⟨(u, v), huv⟩
      let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
      have hne : d₁ ≠ d₂ := fun h ↦ huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
      have hfilt : (Finset.univ.filter fun d : G.Dart ↦
          (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = ⟨s(u, v), he⟩) = {d₁, d₂} := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff]
        constructor
        · intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
          · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))
        · rintro (rfl | rfl)
          · rfl
          · exact Sym2.eq_swap
      rw [hfilt, Finset.sum_pair hne]
      have heq1 : (⟨d₁.edge, d₁.edge_mem⟩ : G.edgeSet) = ⟨s(u, v), he⟩ := rfl
      have heq2 : (⟨d₂.edge, d₂.edge_mem⟩ : G.edgeSet) = ⟨s(u, v), he⟩ := Subtype.ext Sym2.eq_swap
      rw [heq1, heq2]; ring
  rw [← hd]
  exact sum_dart_eq_prod G (fun d ↦ f ⟨d.edge, d.edge_mem⟩) g (fun d ↦ hfg d.fst d.snd d.adj)

end Helpers

/-! ### 2. Concrete Graph `K_{3,3}` on `Fin 6` -/

section K33Fin6

/-- Concrete copy of `K_{3,3}` on `Fin 6` with bipartition `{0, 1, 2} ⊔ {3, 4, 5}`. -/
def k33Fin6 : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)
  symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

theorem k33Fin6_adj_iff (u v : Fin 6) :
    k33Fin6.Adj u v ↔ (u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3) := by
  unfold k33Fin6; rfl

private def k33HomToFin6 : completeBipartiteGraph (Fin 3) (Fin 3) →g k33Fin6 where
  toFun := fun x ↦ match x with
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨j.1 + 3, by omega⟩
  map_rel' := fun {a b} hab ↦ by
    rcases a with i | i <;> rcases b with j | j <;> simp [completeBipartiteGraph] at hab
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩

private lemma k33HomToFin6_injective : Function.Injective k33HomToFin6 := by
  intro a b hab
  rcases a with i | i <;> rcases b with j | j
  · exact congrArg Sum.inl (Fin.ext (show i.1 = j.1 from congrArg (Fin.val : Fin 6 → ℕ) hab))
  · have hv : i.1 = j.1 + 3 := congrArg (Fin.val : Fin 6 → ℕ) hab
    omega
  · have hv : i.1 + 3 = j.1 := congrArg (Fin.val : Fin 6 → ℕ) hab
    omega
  · have hv : i.1 + 3 = j.1 + 3 := congrArg (Fin.val : Fin 6 → ℕ) hab
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem not_isTopologicallyPlanar_k33Fin6 : ¬ k33Fin6.IsTopologicallyPlanar := fun hpl ↦
  not_isTopologicallyPlanar_K33
    (isTopologicallyPlanar_of_hom_injective k33HomToFin6 k33HomToFin6_injective hpl)

theorem isNonPlanarCore_k33Fin6 : IsNonPlanarCore k33Fin6 := by
  refine (isNonPlanarCore_iff k33Fin6).mpr ⟨?_, not_isTopologicallyPlanar_k33Fin6, ?_⟩
  · refine isVertexConnected_two_of_delete_connected (by omega) k33Fin6 fun x u v hu hv ↦ ?_
    let a : Fin 6 := if x = 0 then 1 else 0
    let b : Fin 6 := if x = 3 then 4 else 3
    have ha3 : a.1 < 3 := by dsimp [a]; split_ifs <;> decide
    have hax : a ≠ x := by
      dsimp [a]; split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    have hb3 : 3 ≤ b.1 := by dsimp [b]; split_ifs <;> decide
    have hbx : b ≠ x := by
      dsimp [b]; split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    have hto : ∀ w : Fin 6, ∀ hw : w ≠ x,
        (k33Fin6.induce ({x}ᶜ : Set (Fin 6))).Reachable ⟨w, hw⟩ ⟨b, hbx⟩ := by
      intro w hw
      by_cases hw3 : w.1 < 3
      · exact reach_induce_of_adj hw hbx (Or.inl ⟨hw3, hb3⟩)
      · exact (reach_induce_of_adj hw hax (Or.inr ⟨by omega, ha3⟩)).trans
          (reach_induce_of_adj hax hbx (Or.inl ⟨ha3, hb3⟩))
    exact (hto u hu).trans (hto v hv).symm
  · intro v
    by_cases hv3 : v.1 < 3
    · refine three_le_ncard_of_subset (a := (3 : Fin 6)) (b := 4) (c := 5)
        (by decide) (by decide) (by decide) fun w hw ↦ ?_
      rcases hw with rfl | rfl | rfl <;> exact Or.inl ⟨hv3, by decide⟩
    · refine three_le_ncard_of_subset (a := (0 : Fin 6)) (b := 1) (c := 2)
        (by decide) (by decide) (by decide) fun w hw ↦ ?_
      rcases hw with rfl | rfl | rfl <;> exact Or.inr ⟨by omega, by decide⟩

end K33Fin6

private local instance instDecRelK33Fin6 : DecidableRel k33Fin6.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)))

theorem k33Fin6_edgeSet_ncard : k33Fin6.edgeSet.ncard = 9 := by
  let _ : Fintype k33Fin6.edgeSet := Fintype.ofFinite _
  have h2 := two_mul_sum_edgeSet_eq_prod k33Fin6 (fun _ ↦ (1 : ℤ)) (fun _ _ ↦ 1)
    (fun _ _ _ ↦ rfl)
  have h18 : (∑ u : Fin 6, ∑ v : Fin 6,
      if k33Fin6.Adj u v then (1 : ℤ) else 0) = 18 := by decide
  rw [h18, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h2
  omega

theorem completeBipartiteGraph_fin3_edgeSet_ncard :
    (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 := by
  have hle1 : k33Fin6.edgeSet.ncard ≤
      (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard := by
    let φ : k33Fin6 →g completeBipartiteGraph (Fin 3) (Fin 3) :=
      { toFun := fun i ↦
          if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 3, by omega⟩
        map_rel' := fun {a b} hab ↦ by
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hnb : ¬ b.1 < 3 := by omega
            simp [ha, hnb, completeBipartiteGraph]
          · have hna : ¬ a.1 < 3 := by omega
            simp [hna, hb, completeBipartiteGraph] }
    have hφ : Function.Injective φ := by
      intro a b hab
      have hab : (if h : a.1 < 3 then (Sum.inl ⟨a.1, h⟩ : Fin 3 ⊕ Fin 3)
          else Sum.inr ⟨a.1 - 3, by omega⟩) =
        (if h : b.1 < 3 then (Sum.inl ⟨b.1, h⟩ : Fin 3 ⊕ Fin 3)
          else Sum.inr ⟨b.1 - 3, by omega⟩) := hab
      by_cases ha : a.1 < 3 <;> by_cases hb : b.1 < 3
      · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)] at hab
        injection hab with h
        exact Fin.ext (show a.1 = b.1 from congrArg (Fin.val : Fin 3 → ℕ) h)
      · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_right_of_eq_false (eq_false hb)] at hab
        cases hab
      · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_left_of_eq_true (eq_true hb)] at hab
        cases hab
      · rw [dite_eq_right_of_eq_false (eq_false ha),
          dite_eq_right_of_eq_false (eq_false hb)] at hab
        injection hab with h
        have hv : a.1 - 3 = b.1 - 3 := congrArg (Fin.val : Fin 3 → ℕ) h
        exact Fin.ext (by omega)
    exact ncard_edgeSet_le_of_isTopologicalMinor
      (isTopologicalMinor_of_hom_injective φ hφ (isTopologicalMinor_refl _))
  have hle2 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard ≤
      k33Fin6.edgeSet.ncard :=
    ncard_edgeSet_le_of_isTopologicalMinor
      (isTopologicalMinor_of_hom_injective k33HomToFin6 k33HomToFin6_injective
        (isTopologicalMinor_refl _))
  have h9 := k33Fin6_edgeSet_ncard
  omega

/-! ### 3. Formalization Note #1: Facial Walks Disconnected Counterexample (`main.tex:415–426`) -/

section Note1FacialWalks

/-- The 8-vertex biconnected, minimum-degree-3, non-planar graph
`(K_5 ⊔ K_3) + {(0,5), (1,6), (2,7)}`. -/
def fwCounterexampleG : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ((u.1 < 5 ∧ v.1 < 5) ∨ (5 ≤ u.1 ∧ 5 ≤ v.1) ∨
    (u.1 < 3 ∧ v.1 = u.1 + 5) ∨ (v.1 < 3 ∧ u.1 = v.1 + 5))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private local instance instDecRelFwG : DecidableRel fwCounterexampleG.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 < 5 ∧ v.1 < 5) ∨ (5 ≤ u.1 ∧ 5 ≤ v.1) ∨
    (u.1 < 3 ∧ v.1 = u.1 + 5) ∨ (v.1 < 3 ∧ u.1 = v.1 + 5))))

theorem fwCounterexampleG_adj_iff (u v : Fin 8) :
    fwCounterexampleG.Adj u v ↔ u ≠ v ∧ ((u.1 < 5 ∧ v.1 < 5) ∨ (5 ≤ u.1 ∧ 5 ≤ v.1) ∨
      (u.1 < 3 ∧ v.1 = u.1 + 5) ∨ (v.1 < 3 ∧ u.1 = v.1 + 5)) := by
  unfold fwCounterexampleG; rfl

theorem not_isTopologicallyPlanar_fwCounterexampleG :
    ¬ fwCounterexampleG.IsTopologicallyPlanar := by
  intro hpl
  let φ : completeGraph (Fin 5) →g fwCounterexampleG :=
    { toFun := fun i ↦ ⟨i.1, by omega⟩
      map_rel' := fun {a b} hab ↦ ⟨fun h ↦ hab (Fin.ext (by simpa using h)),
        Or.inl ⟨a.2, b.2⟩⟩ }
  have hφ : Function.Injective φ := fun a b h ↦
    Fin.ext (show a.1 = b.1 from congrArg (Fin.val : Fin 8 → ℕ) h)
  exact not_isTopologicallyPlanar_K5 (isTopologicallyPlanar_of_hom_injective φ hφ hpl)

theorem isNonPlanarCore_fwCounterexampleG : IsNonPlanarCore fwCounterexampleG := by
  refine (isNonPlanarCore_iff fwCounterexampleG).mpr
    ⟨?_, not_isTopologicallyPlanar_fwCounterexampleG, ?_⟩
  · refine isVertexConnected_two_of_delete_connected (by omega) fwCounterexampleG
      fun x u v hu hv ↦ ?_
    -- Pick a bridge `{a, a + 5}` avoiding `x` (there are 3 vertex-disjoint bridges!).
    have hbr : ∃ a b : Fin 8, a.1 < 3 ∧ b.1 = a.1 + 5 ∧ a ≠ x ∧ b ≠ x := by
      by_cases hx0 : x.1 = 0 ∨ x.1 = 5
      · exact ⟨1, 6, by decide, by decide, fun h ↦ by omega, fun h ↦ by omega⟩
      · exact ⟨0, 5, by decide, by decide, fun h ↦ by omega, fun h ↦ by omega⟩
    obtain ⟨a, b, ha3, hb_eq, hax, hbx⟩ := hbr
    have hab : fwCounterexampleG.Adj a b :=
      ⟨by intro h; omega, Or.inr (Or.inr (Or.inl ⟨ha3, hb_eq⟩))⟩
    have hto : ∀ w : Fin 8, ∀ hw : w ≠ x,
        (fwCounterexampleG.induce ({x}ᶜ : Set (Fin 8))).Reachable ⟨w, hw⟩ ⟨a, hax⟩ := by
      intro w hw
      by_cases hwa : w = a
      · subst hwa; exact Reachable.refl _
      · by_cases hw5 : w.1 < 5
        · exact reach_induce_of_adj hw hax (show fwCounterexampleG.Adj w a from
            ⟨hwa, Or.inl ⟨hw5, by omega⟩⟩)
        · by_cases hwb : w = b
          · subst hwb; exact reach_induce_of_adj hw hax hab.symm
          · exact (reach_induce_of_adj hw hbx (show fwCounterexampleG.Adj w b from
              ⟨hwb, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)).trans
              (reach_induce_of_adj hbx hax hab.symm)
    exact (hto u hu).trans (hto v hv).symm
  · intro v
    fin_cases v
    · exact three_le_ncard_of_subset (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
        fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> exact ⟨by decide, Or.inl ⟨by decide,
          by decide⟩⟩
    · exact three_le_ncard_of_subset (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
        fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> exact ⟨by decide, Or.inl ⟨by decide,
          by decide⟩⟩
    · exact three_le_ncard_of_subset (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
        fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> exact ⟨by decide, Or.inl ⟨by decide,
          by decide⟩⟩
    · exact three_le_ncard_of_subset (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> exact ⟨by decide, Or.inl ⟨by decide,
          by decide⟩⟩
    · exact three_le_ncard_of_subset (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> exact ⟨by decide, Or.inl ⟨by decide,
          by decide⟩⟩
    · exact three_le_ncard_of_subset (a := 0) (b := 6) (c := 7) (by decide) (by decide) (by decide)
        fun w hw ↦ by
          rcases hw with rfl | rfl | rfl
          · exact ⟨by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))⟩
          · exact ⟨by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩
          · exact ⟨by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩
    · exact three_le_ncard_of_subset (a := 1) (b := 5) (c := 7) (by decide) (by decide) (by decide)
        fun w hw ↦ by
          rcases hw with rfl | rfl | rfl
          · exact ⟨by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))⟩
          · exact ⟨by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩
          · exact ⟨by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩
    · exact three_le_ncard_of_subset (a := 2) (b := 5) (c := 6) (by decide) (by decide) (by decide)
        fun w hw ↦ by
          rcases hw with rfl | rfl | rfl
          · exact ⟨by decide, Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))⟩
          · exact ⟨by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩
          · exact ⟨by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩

/-- Positive edge weights on `fwCounterexampleG`: weight `10` on `K_5`, weight `1` on `K_3` and the
three bridges. -/
def fwCounterexampleW (e : fwCounterexampleG.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v ↦ if u.1 < 5 ∧ v.1 < 5 then 10 else 1, fun u v ↦ by
    by_cases h1 : u.1 < 5 <;> by_cases h2 : v.1 < 5 <;> simp [h1, h2]⟩ e.1

private lemma fwCounterexampleW_mk (u v : Fin 8) (h : fwCounterexampleG.Adj u v) :
    fwCounterexampleW ⟨s(u, v), h⟩ = if u.1 < 5 ∧ v.1 < 5 then 10 else 1 := rfl

private def fwIsK5OrK3Edge (u v : Fin 8) : Bool :=
  (u.1 < 5 && v.1 < 5) || (5 ≤ u.1 && 5 ≤ v.1)

private def fwSelS (e : fwCounterexampleG.edgeSet) : ℤ :=
  Sym2.lift ⟨fun u v ↦ if fwIsK5OrK3Edge u v then 1 else 0, fun u v ↦ by
    simp [fwIsK5OrK3Edge, Bool.and_comm]⟩ e.1

private lemma fwSelS_mk (u v : Fin 8) (h : fwCounterexampleG.Adj u v) :
    fwSelS ⟨s(u, v), h⟩ = if fwIsK5OrK3Edge u v then 1 else 0 := rfl

private def fwFaceX (i : Fin 12) : ℤ := if i.1 < 7 then 1 else 0

/-- Face assignment for `K_5 ⊔ K_3`: faces `0..4` are the 5 torus 4-cycles `(k,k+1,k+4,k+3) mod 5`
on `K_5`; faces `5, 6` are the 2 oriented 3-cycles on `K_3`; faces `7..11` are unused. -/
private def fwFaceDart (i : Fin 12) (u v : Fin 8) : Bool :=
  if i.1 < 5 then
    u.1 < 5 && v.1 < 5 &&
    ((u.1 = i.1 && v.1 = (i.1 + 1) % 5) ||
     (u.1 = (i.1 + 1) % 5 && v.1 = (i.1 + 4) % 5) ||
     (u.1 = (i.1 + 4) % 5 && v.1 = (i.1 + 3) % 5) ||
     (u.1 = (i.1 + 3) % 5 && v.1 = i.1))
  else if i.1 = 5 then
    (u.1 = 5 && v.1 = 6) || (u.1 = 6 && v.1 = 7) || (u.1 = 7 && v.1 = 5)
  else if i.1 = 6 then
    (u.1 = 5 && v.1 = 7) || (u.1 = 7 && v.1 = 6) || (u.1 = 6 && v.1 = 5)
  else false

private def fwFaceC (i : Fin 12) (a : fwCounterexampleG.Dart) : ℤ :=
  if fwFaceDart i a.fst a.snd then 1 else 0

/-- Cyclic successor `p^v_{u,w}`: on `K_5` multiplies `(u - v) mod 5` by `2`; on `K_3` swaps the
two `K_3`-neighbors; `0` on bridge neighbors. -/
private def fwSuccBool (v u w : Fin 8) : Bool :=
  if v.1 < 5 then
    u.1 < 5 && w.1 < 5 && u ≠ v && w ≠ v && ((w.1 + 5 - v.1) % 5 = (2 * (u.1 + 5 - v.1)) % 5)
  else
    5 ≤ u.1 && 5 ≤ w.1 && u ≠ v && w ≠ v && u ≠ w

private def fwSuccP (v : Fin 8) (u w : fwCounterexampleG.neighborSet v) : ℤ :=
  if fwSuccBool v u.1 w.1 then 1 else 0

private def fwNext (v u : Fin 8) : Fin 8 :=
  if hv : v.1 < 5 then
    ⟨(v.1 + 2 * (u.1 + 5 - v.1)) % 5, by omega⟩
  else if h : 5 ≤ u.1 ∧ u ≠ v then
    ⟨18 - v.1 - u.1, by have : u.1 ≠ v.1 := fun heq ↦ h.2 (Fin.ext heq); omega⟩
  else 0

private lemma fwSuccBool_iff_eq_fwNext (x a b : Fin 8) :
    fwSuccBool x a b = true ↔ fwIsK5OrK3Edge x a = true ∧ x ≠ a ∧ b = fwNext x a := by
  revert a b; fin_cases x <;> decide

private lemma fwFaceDart_next_eq (j : Fin 12) (x a : Fin 8)
    (hact : fwIsK5OrK3Edge x a = true) (hxa : x ≠ a) :
    fwFaceDart j a x = fwFaceDart j x (fwNext x a) := by
  revert x a hact hxa; fin_cases j <;> decide

private lemma fwNext_spec (x a : Fin 8) (hact : fwIsK5OrK3Edge x a = true) (hxa : x ≠ a) :
    fwCounterexampleG.Adj x (fwNext x a) ∧ fwIsK5OrK3Edge x (fwNext x a) = true ∧
      x ≠ fwNext x a ∧ fwSuccBool x a (fwNext x a) = true := by
  have h : ∀ x a : Fin 8, fwIsK5OrK3Edge x a = true → x ≠ a →
      fwCounterexampleG.Adj x (fwNext x a) ∧ fwIsK5OrK3Edge x (fwNext x a) = true ∧
      x ≠ fwNext x a ∧ fwSuccBool x a (fwNext x a) = true := by decide
  exact h x a hact hxa

private lemma fwNext_orbit (x a b : Fin 8)
    (ha : fwIsK5OrK3Edge x a = true) (hb : fwIsK5OrK3Edge x b = true)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    fwNext x a = b ∨ fwNext x (fwNext x a) = b ∨ fwNext x (fwNext x (fwNext x a)) = b := by
  have h : ∀ x a b : Fin 8,
      (fwIsK5OrK3Edge x a && fwIsK5OrK3Edge x b && (x != a) && (x != b) && (a != b)) = true →
      fwNext x a = b ∨ fwNext x (fwNext x a) = b ∨ fwNext x (fwNext x (fwNext x a)) = b := by
    intro x; fin_cases x <;> decide
  exact h x a b (by simp [ha, hb, hxa, hxb, hab])

/-- **Formalization Note #1 (`main.tex:415–426`)**: without requiring connectivity of
`subgraphOf G s`, the Facial Walks ILP `(1a)–(1l)` (including `(1b)` and `(1c)`) admits the
non-planar disconnected subgraph `K_5 ⊔ K_3` on `fwCounterexampleG`, which strictly beats the
true maximum planar subgraph weight (`103 > 96`) under strictly positive edge weights. -/
theorem facialWalks_disconnected_counterexample :
    IsNonPlanarCore fwCounterexampleG ∧
    (∀ e : fwCounterexampleG.edgeSet, 1 ≤ fwCounterexampleW e) ∧
    ∃ (s : fwCounterexampleG.edgeSet → ℤ) (x : Fin 12 → ℤ)
      (c : Fin 12 → fwCounterexampleG.Dart → ℤ)
      (p : ∀ v : Fin 8, fwCounterexampleG.neighborSet v → fwCounterexampleG.neighborSet v → ℤ),
      FacialWalksCore fwCounterexampleG 12 s x c p ∧
      FacialWalksAtLeastThreeFaces x ∧
      FacialWalksFacesDesc x ∧
      ¬ (subgraphOf fwCounterexampleG s).IsTopologicallyPlanar ∧
      (maxPlanarSubgraphWeight fwCounterexampleG fwCounterexampleW : ℤ) <
        edgeWeightSum fwCounterexampleG fwCounterexampleW s := by
  refine ⟨isNonPlanarCore_fwCounterexampleG, ?_, fwSelS, fwFaceX, fwFaceC, fwSuccP, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => rw [fwCounterexampleW_mk u v he]; split_ifs <;> omega
  · -- Verify `FacialWalksCore fwCounterexampleG 12 fwSelS fwFaceX fwFaceC fwSuccP`.
    refine (facialWalksCore_iff _ _ _ _ _ _).mpr
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isBinary_iff.mpr fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with
        | _ u v => rw [fwSelS_mk u v he]; split_ifs <;> simp
    · exact isBinary_iff.mpr fun i ↦ by dsimp only [fwFaceX]; split_ifs <;> simp
    · intro i; exact isBinary_iff.mpr fun a ↦ by dsimp only [fwFaceC]; split_ifs <;> simp
    · intro v u; exact isBinary_iff.mpr fun w ↦ by dsimp only [fwSuccP]; split_ifs <;> simp
    · -- `(1a)` Euler: `8 + 7 = 2 + 13`.
      let _ : Fintype fwCounterexampleG.edgeSet := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hx_sum : (∑ i : Fin 12, fwFaceX i) = 7 := by decide
      have hs_sum : (∑ e : fwCounterexampleG.edgeSet, fwSelS e) = 13 := by
        have h2 := two_mul_sum_edgeSet_eq_prod fwCounterexampleG fwSelS
          (fun u v ↦ if fwIsK5OrK3Edge u v then (1 : ℤ) else 0) (fun u v h ↦ fwSelS_mk u v h)
        have h26 : (∑ u : Fin 8, ∑ v : Fin 8,
            if fwCounterexampleG.Adj u v then
              if fwIsK5OrK3Edge u v then (1 : ℤ) else 0
            else 0) = 26 := by decide
        omega
      rw [hx_sum, hs_sum]; norm_num
    · -- `(1d)` `3 * x_i ≤ ∑_a c^i_a`
      intro i
      let _ : Fintype fwCounterexampleG.Dart := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype,
        sum_dart_eq_prod fwCounterexampleG (fwFaceC i)
          (fun u v ↦ if fwFaceDart i u v then (1 : ℤ) else 0) (fun _ ↦ rfl)]
      have hcheck : ∀ j : Fin 12, 3 * fwFaceX j ≤
          ∑ u : Fin 8, ∑ v : Fin 8,
            if fwCounterexampleG.Adj u v then
              if fwFaceDart j u v then (1 : ℤ) else 0
            else 0 := by
        intro j; fin_cases j <;> decide
      exact hcheck i
    · -- `(1e)` `c^i_a ≤ x_i`
      intro a i
      dsimp only [fwFaceC, fwFaceX]
      by_cases hi : i.1 < 7
      · simp only [hi, ↓reduceIte]; split_ifs <;> omega
      · have hf : fwFaceDart i a.fst a.snd = false := by
          dsimp only [fwFaceDart]
          have h1 : ¬ i.1 < 5 := by omega
          have h2 : ¬ i.1 = 5 := by omega
          have h3 : ¬ i.1 = 6 := by omega
          simp [h1, h2, h3]
        simp [hi, hf]
    · -- `(1f)` `∑_i c^i_a = s_{e(a)}`
      intro a
      change (∑ i : Fin 12, if fwFaceDart i a.fst a.snd then (1 : ℤ) else 0) =
        fwSelS ⟨s(a.fst, a.snd), a.adj⟩
      rw [fwSelS_mk a.fst a.snd a.adj]
      have hcheck : ∀ u v : Fin 8, fwCounterexampleG.Adj u v →
          (∑ i : Fin 12, if fwFaceDart i u v then (1 : ℤ) else 0) =
            if fwIsK5OrK3Edge u v then 1 else 0 := by decide
      exact hcheck a.fst a.snd a.adj
    · -- `(1g)` in-degree = out-degree for every face `i` and vertex `v`
      intro i v
      let S_in := { a : fwCounterexampleG.Dart | a.snd = v }
      let S_out := { a : fwCounterexampleG.Dart | a.fst = v }
      let _ : Fintype S_in := Fintype.ofFinite S_in
      let _ : Fintype S_out := Fintype.ofFinite S_out
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      have hin : (∑ a : S_in, fwFaceC i a.1) =
          ∑ u : Fin 8, if fwCounterexampleG.Adj u v then
            if fwFaceDart i u v then (1 : ℤ) else 0 else 0 := by
        rw [← Finset.sum_filter (p := fun u : Fin 8 ↦ fwCounterexampleG.Adj u v)]
        refine Finset.sum_bij (fun a _ ↦ a.1.fst) ?_ ?_ ?_ ?_
        · intro a _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact a.2 ▸ a.1.adj
        · intro a _ b _ h
          exact Subtype.ext (Dart.ext _ _ (Prod.ext h (a.2.trans b.2.symm)))
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨⟨(u, v), hu⟩, rfl⟩, Finset.mem_univ _, rfl⟩
        · intro a _; dsimp only [fwFaceC]; rw [a.2]
      have hout : (∑ a : S_out, fwFaceC i a.1) =
          ∑ w : Fin 8, if fwCounterexampleG.Adj v w then
            if fwFaceDart i v w then (1 : ℤ) else 0 else 0 := by
        rw [← Finset.sum_filter (p := fun w : Fin 8 ↦ fwCounterexampleG.Adj v w)]
        refine Finset.sum_bij (fun a _ ↦ a.1.snd) ?_ ?_ ?_ ?_
        · intro a _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact a.2 ▸ a.1.adj
        · intro a _ b _ h
          exact Subtype.ext (Dart.ext _ _ (Prod.ext (a.2.trans b.2.symm) h))
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨⟨(v, w), hw⟩, rfl⟩, Finset.mem_univ _, rfl⟩
        · intro a _; dsimp only [fwFaceC]; rw [a.2]
      rw [hin, hout]
      have hcheck : ∀ (j : Fin 12) (x : Fin 8),
          (∑ u : Fin 8, if fwCounterexampleG.Adj u x then
            if fwFaceDart j u x then (1 : ℤ) else 0 else 0) =
          (∑ w : Fin 8, if fwCounterexampleG.Adj x w then
            if fwFaceDart j x w then (1 : ℤ) else 0 else 0) := by
        intro j; fin_cases j <;> decide
      exact hcheck i v
    · -- `(1h)` `c^i_{uv} + p^v_{u,w} - 1 ≤ c^i_{vw}`
      intro i v u w
      change (if fwFaceDart i u.1 v then (1 : ℤ) else 0) +
          (if fwSuccBool v u.1 w.1 then 1 else 0) - 1 ≤
          (if fwFaceDart i v w.1 then 1 else 0)
      by_cases h : fwSuccBool v u.1 w.1 = true
      · obtain ⟨hact, hne, hw_eq⟩ := (fwSuccBool_iff_eq_fwNext v u.1 w.1).mp h
        rw [hw_eq, fwFaceDart_next_eq i v u.1 hact hne]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun ht ↦ (h ht).elim]; split_ifs <;> omega
    · -- `(1i)` `c^i_{vw} + p^v_{u,w} - 1 ≤ c^i_{uv}`
      intro i v u w
      change (if fwFaceDart i v w.1 then (1 : ℤ) else 0) +
          (if fwSuccBool v u.1 w.1 then 1 else 0) - 1 ≤
          (if fwFaceDart i u.1 v then 1 else 0)
      by_cases h : fwSuccBool v u.1 w.1 = true
      · obtain ⟨hact, hne, hw_eq⟩ := (fwSuccBool_iff_eq_fwNext v u.1 w.1).mp h
        rw [hw_eq, fwFaceDart_next_eq i v u.1 hact hne]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun ht ↦ (h ht).elim]; split_ifs <;> omega
    · -- `(1j)` `∑_w p^v_{u,w} = s_{vu}`
      intro v u
      let _ : Fintype (fwCounterexampleG.neighborSet v) := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, fwSelS_mk v u.1 u.2]
      have hsum : (∑ w : fwCounterexampleG.neighborSet v, fwSuccP v u w) =
          ∑ w : Fin 8, if fwCounterexampleG.Adj v w then
            if fwSuccBool v u.1 w then (1 : ℤ) else 0 else 0 := by
        rw [← Finset.sum_filter (p := fun w : Fin 8 ↦ fwCounterexampleG.Adj v w)]
        refine Finset.sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
        · intro w _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact w.2
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
        · intro w _; rfl
      rw [hsum]
      have hcheck : ∀ x a : Fin 8, fwCounterexampleG.Adj x a →
          (∑ w : Fin 8, if fwCounterexampleG.Adj x w then
            if fwSuccBool x a w then (1 : ℤ) else 0 else 0) =
            if fwIsK5OrK3Edge x a then 1 else 0 := by decide
      exact hcheck v u.1 u.2
    · -- `(1k)` `∑_u p^v_{u,w} = s_{vw}`
      intro v w
      let _ : Fintype (fwCounterexampleG.neighborSet v) := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, fwSelS_mk v w.1 w.2]
      have hsum : (∑ u : fwCounterexampleG.neighborSet v, fwSuccP v u w) =
          ∑ u : Fin 8, if fwCounterexampleG.Adj v u then
            if fwSuccBool v u w.1 then (1 : ℤ) else 0 else 0 := by
        rw [← Finset.sum_filter (p := fun u : Fin 8 ↦ fwCounterexampleG.Adj v u)]
        refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
        · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact u.2
        · intro a _ b _ h; exact Subtype.ext h
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      rw [hsum]
      have hcheck : ∀ x b : Fin 8, fwCounterexampleG.Adj x b →
          (∑ u : Fin 8, if fwCounterexampleG.Adj x u then
            if fwSuccBool x u b then (1 : ℤ) else 0 else 0) =
            if fwIsK5OrK3Edge x b then 1 else 0 := by decide
      exact hcheck v w.1 w.2
    · -- `(1l)` single-cycle cut constraint around `v`
      intro v U u huU u' hu'U
      let _ : Fintype U := Fintype.ofFinite U
      let _ : Fintype (Uᶜ : Set (fwCounterexampleG.neighborSet v)) := Fintype.ofFinite _
      have hnonneg : ∀ (a : U) (b : (Uᶜ : Set (fwCounterexampleG.neighborSet v))),
          0 ≤ fwSuccP v a.1 b.1 := fun a b ↦ by dsimp only [fwSuccP]; split_ifs <;> omega
      have hsum_nonneg : 0 ≤ ∑ᶠ a : U, ∑ᶠ b : (Uᶜ : Set (fwCounterexampleG.neighborSet v)),
          fwSuccP v a.1 b.1 := by
        rw [finsum_eq_sum_of_fintype]
        refine Finset.sum_nonneg fun a _ ↦ ?_
        rw [finsum_eq_sum_of_fintype]; exact Finset.sum_nonneg fun b _ ↦ hnonneg a b
      have hle1 : fwSelS ⟨s(v, u.1), u.2⟩ ≤ 1 := by
        rw [fwSelS_mk v u.1 u.2]; split_ifs <;> omega
      have hle2 : fwSelS ⟨s(v, u'.1), u'.2⟩ ≤ 1 := by
        rw [fwSelS_mk v u'.1 u'.2]; split_ifs <;> omega
      by_cases hact : fwIsK5OrK3Edge v u.1 = true ∧ fwIsK5OrK3Edge v u'.1 = true
      · -- Iterating `fwNext v` from `u.1` reaches `u'.1` in `≤ 3` steps, so one step crosses `U`.
        have hvu_ne : v ≠ u.1 := (show fwCounterexampleG.Adj v u.1 from u.2).ne
        have hvu'_ne : v ≠ u'.1 := (show fwCounterexampleG.Adj v u'.1 from u'.2).ne
        have ⟨hz1_adj, hz1_act, hz1_ne, hz1_s⟩ := fwNext_spec v u.1 hact.1 hvu_ne
        have ⟨hz2_adj, hz2_act, hz2_ne, hz2_s⟩ := fwNext_spec v (fwNext v u.1) hz1_act hz1_ne
        have ⟨_, _, _, hz3_s⟩ := fwNext_spec v (fwNext v (fwNext v u.1)) hz2_act hz2_ne
        have hu_ne : u.1 ≠ u'.1 := fun h ↦ hu'U (Subtype.ext h ▸ huU)
        have hex_step : ∃ (a : U) (b : (Uᶜ : Set (fwCounterexampleG.neighborSet v))),
            fwSuccBool v a.1.1 b.1.1 = true := by
          rcases fwNext_orbit v u.1 u'.1 hact.1 hact.2 hvu_ne hvu'_ne hu_ne with h1 | h2 | h3
          · exact ⟨⟨u, huU⟩, ⟨u', hu'U⟩, h1 ▸ hz1_s⟩
          · by_cases h1U : (⟨fwNext v u.1, hz1_adj⟩ : fwCounterexampleG.neighborSet v) ∈ U
            · exact ⟨⟨⟨fwNext v u.1, hz1_adj⟩, h1U⟩, ⟨u', hu'U⟩, h2 ▸ hz2_s⟩
            · exact ⟨⟨u, huU⟩, ⟨⟨fwNext v u.1, hz1_adj⟩, h1U⟩, hz1_s⟩
          · by_cases h1U : (⟨fwNext v u.1, hz1_adj⟩ : fwCounterexampleG.neighborSet v) ∈ U
            · by_cases h2U :
                (⟨fwNext v (fwNext v u.1), hz2_adj⟩ : fwCounterexampleG.neighborSet v) ∈ U
              · exact ⟨⟨⟨fwNext v (fwNext v u.1), hz2_adj⟩, h2U⟩, ⟨u', hu'U⟩, h3 ▸ hz3_s⟩
              · exact ⟨⟨⟨fwNext v u.1, hz1_adj⟩, h1U⟩,
                  ⟨⟨fwNext v (fwNext v u.1), hz2_adj⟩, h2U⟩, hz2_s⟩
            · exact ⟨⟨u, huU⟩, ⟨⟨fwNext v u.1, hz1_adj⟩, h1U⟩, hz1_s⟩
        obtain ⟨a₀, b₀, hab₀⟩ := hex_step
        have h1_le : (1 : ℤ) ≤ ∑ᶠ a : U, ∑ᶠ b : (Uᶜ : Set (fwCounterexampleG.neighborSet v)),
            fwSuccP v a.1 b.1 := by
          rw [finsum_eq_sum_of_fintype]
          have hinner : (1 : ℤ) ≤ ∑ᶠ b : (Uᶜ : Set (fwCounterexampleG.neighborSet v)),
              fwSuccP v a₀.1 b.1 := by
            rw [finsum_eq_sum_of_fintype]
            calc (1 : ℤ) = fwSuccP v a₀.1 b₀.1 := by simp [fwSuccP, hab₀]
              _ ≤ ∑ b : (Uᶜ : Set (fwCounterexampleG.neighborSet v)), fwSuccP v a₀.1 b.1 :=
                Finset.single_le_sum (fun b _ ↦ hnonneg a₀ b) (Finset.mem_univ b₀)
          exact le_trans hinner (Finset.single_le_sum
            (f := fun a : U ↦ ∑ᶠ b : (Uᶜ : Set (fwCounterexampleG.neighborSet v)),
              fwSuccP v a.1 b.1)
            (fun a _ ↦ by
              rw [finsum_eq_sum_of_fintype]
              exact Finset.sum_nonneg fun b _ ↦ hnonneg a b)
            (Finset.mem_univ a₀))
        omega
      · have hzero : fwSelS ⟨s(v, u.1), u.2⟩ = 0 ∨ fwSelS ⟨s(v, u'.1), u'.2⟩ = 0 := by
          by_cases h1 : fwIsK5OrK3Edge v u.1 = true
          · right
            have h2 : fwIsK5OrK3Edge v u'.1 = false :=
              Bool.eq_false_iff.mpr fun h ↦ hact ⟨h1, h⟩
            rw [fwSelS_mk v u'.1 u'.2]; simp [h2]
          · left; rw [fwSelS_mk v u.1 u.2]; simp [h1]
        rcases hzero with h | h <;> omega
  · -- `(1b)` `FacialWalksAtLeastThreeFaces`
    refine (facialWalksAtLeastThreeFaces_iff _).mpr fun i hi ↦ ?_
    dsimp only [fwFaceX]; split_ifs <;> omega
  · -- `(1c)` `FacialWalksFacesDesc`
    refine (facialWalksFacesDesc_iff _).mpr fun i hi ↦ ?_
    dsimp only [fwFaceX]; split_ifs <;> omega
  · -- `subgraphOf fwCounterexampleG fwSelS` contains `K_5`, hence is non-planar!
    intro hpl
    let φ : completeGraph (Fin 5) →g subgraphOf fwCounterexampleG fwSelS :=
      { toFun := fun i ↦ ⟨i.1, by omega⟩
        map_rel' := fun {a b} hab ↦ by
          have hadj : fwCounterexampleG.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ :=
            ⟨fun h ↦ hab (Fin.ext (by simpa using h)), Or.inl ⟨a.2, b.2⟩⟩
          exact (subgraphOf_adj_iff _ _ _ _).mpr
            ⟨hadj, by rw [fwSelS_mk _ _ hadj]; simp [fwIsK5OrK3Edge, a.2, b.2]⟩ }
    have hφ : Function.Injective φ := fun a b h ↦
    Fin.ext (show a.1 = b.1 from congrArg (Fin.val : Fin 8 → ℕ) h)
    exact not_isTopologicallyPlanar_K5 (isTopologicallyPlanar_of_hom_injective φ hφ hpl)
  · -- `maxPlanarSubgraphWeight ≤ 96 < 103 = edgeWeightSum`.
    let _ : Fintype fwCounterexampleG.edgeSet := Fintype.ofFinite _
    have hsum_s : edgeWeightSum fwCounterexampleG fwCounterexampleW fwSelS = 103 := by
      rw [edgeWeightSum_eq_finsum, finsum_eq_sum_of_fintype]
      have h2 := two_mul_sum_edgeSet_eq_prod fwCounterexampleG
        (fun e ↦ (fwCounterexampleW e : ℤ) * fwSelS e)
        (fun u v ↦ (if u.1 < 5 ∧ v.1 < 5 then (10 : ℤ) else 1) *
          (if fwIsK5OrK3Edge u v then 1 else 0))
        (fun u v h ↦ by rw [fwCounterexampleW_mk u v h, fwSelS_mk u v h]; split_ifs <;> norm_num)
      have h206 : (∑ u : Fin 8, ∑ v : Fin 8,
          if fwCounterexampleG.Adj u v then
            (if u.1 < 5 ∧ v.1 < 5 then (10 : ℤ) else 1) * (if fwIsK5OrK3Edge u v then 1 else 0)
          else 0) = 206 := by decide
      omega
    obtain ⟨P, hPG, hPpl, hPopt⟩ :=
      exists_planar_subgraph_eq_maxPlanarSubgraphWeight fwCounterexampleG fwCounterexampleW
    have hmiss : ∃ e₀ : fwCounterexampleG.edgeSet, fwCounterexampleW e₀ = 10 ∧
        e₀.1 ∉ P.edgeSet := by
      by_contra hall; push Not at hall
      let φ : completeGraph (Fin 5) →g P :=
        { toFun := fun i ↦ ⟨i.1, by omega⟩
          map_rel' := fun {a b} hab ↦ by
            have hadjG : fwCounterexampleG.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ :=
              ⟨fun h ↦ hab (Fin.ext (by simpa using h)), Or.inl ⟨a.2, b.2⟩⟩
            exact hall ⟨s(⟨a.1, by omega⟩, ⟨b.1, by omega⟩), hadjG⟩
              (by rw [fwCounterexampleW_mk]; simp [a.2, b.2]) }
      have hφ : Function.Injective φ := fun a b h ↦
    Fin.ext (show a.1 = b.1 from congrArg (Fin.val : Fin 8 → ℕ) h)
      exact not_isTopologicallyPlanar_K5 (isTopologicallyPlanar_of_hom_injective φ hφ hPpl)
    obtain ⟨e₀, hw10, he0_notP⟩ := hmiss
    have htot : (∑ e : fwCounterexampleG.edgeSet, (fwCounterexampleW e : ℤ)) = 106 := by
      have h2 := two_mul_sum_edgeSet_eq_prod fwCounterexampleG
        (fun e ↦ (fwCounterexampleW e : ℤ))
        (fun u v ↦ if u.1 < 5 ∧ v.1 < 5 then (10 : ℤ) else 1)
        (fun u v h ↦ by rw [fwCounterexampleW_mk u v h]; split_ifs <;> rfl)
      have h212 : (∑ u : Fin 8, ∑ v : Fin 8,
          if fwCounterexampleG.Adj u v then
            if u.1 < 5 ∧ v.1 < 5 then (10 : ℤ) else 1
          else 0) = 212 := by decide
      omega
    have hP_le : (subgraphWeight fwCounterexampleG fwCounterexampleW P : ℤ) ≤ 96 := by
      have heq := edgeWeightSum_eq_subgraphWeight fwCounterexampleG fwCounterexampleW
        (edgeSelectorOf_isBinary (G := fwCounterexampleG) P)
      rw [subgraphOf_edgeSelectorOf hPG, edgeWeightSum_eq_finsum, finsum_eq_sum_of_fintype] at heq
      rw [← heq]
      have h0 : edgeSelectorOf (G := fwCounterexampleG) P e₀ = 0 :=
        (edgeSelectorOf_eq_zero_iff P e₀).mpr he0_notP
      have hle_er : (∑ e ∈ Finset.univ.erase e₀,
            (fwCounterexampleW e : ℤ) * edgeSelectorOf (G := fwCounterexampleG) P e) ≤
          ∑ e ∈ Finset.univ.erase e₀, (fwCounterexampleW e : ℤ) :=
        Finset.sum_le_sum fun e _ ↦ by
          have := (edgeSelectorOf_isBinary (G := fwCounterexampleG) P).le_one e
          nlinarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), h0, mul_zero, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), hw10] at htot
      omega
    omega

end Note1FacialWalks

/-! ### 4. Formalization Note #2: Literal P3 Typo Counterexample (`main.tex:568`) -/

section Note2LiteralP3

/-- The 6-vertex biconnected, minimum-degree-3, non-planar graph `K_{3,3} + (0, 1)`. -/
def p3CounterexampleG : SimpleGraph (Fin 6) where
  Adj u v := k33Fin6.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact k33Fin6.loopless.irrefl u h
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)⟩

private local instance instDecRelP3G : DecidableRel p3CounterexampleG.Adj := fun u v ↦
  inferInstanceAs (Decidable (k33Fin6.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Branching Trémaux tree on `p3CounterexampleG` rooted at `0`: `0 - 1 - 3 - 2` with leaves `4, 5`
attached to `2`. Every cotree edge has `src ∈ {0, 1}`. -/
def p3CounterexampleT : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private local instance instDecRelP3T : DecidableRel p3CounterexampleT.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)))

theorem isNonPlanarCore_p3CounterexampleG : IsNonPlanarCore p3CounterexampleG := by
  have hle : k33Fin6 ≤ p3CounterexampleG := fun _ _ h ↦ Or.inl h
  have hcore := (isNonPlanarCore_iff k33Fin6).mp isNonPlanarCore_k33Fin6
  refine (isNonPlanarCore_iff p3CounterexampleG).mpr ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.isVertexConnected_iff] at hcore ⊢
    refine ⟨hcore.1.1, fun s hs a b ↦ ?_⟩
    obtain ⟨p⟩ := hcore.1.2 hs a b
    exact ⟨p.map ({ toFun := id, map_rel' := fun h ↦ hle h } :
      k33Fin6.induce sᶜ →g p3CounterexampleG.induce sᶜ)⟩
  · intro hpl
    exact not_isTopologicallyPlanar_k33Fin6
      (isTopologicallyPlanar_of_hom_injective ⟨id, fun h ↦ hle h⟩ Function.injective_id hpl)
  · intro v
    exact le_trans (hcore.2.2 v)
      (Set.ncard_le_ncard (fun w hw ↦ hle hw) (Set.toFinite _))

/-- Explicit unique tree paths in `p3CounterexampleT` from root `0`. -/
private theorem p3CounterexampleT_isTree : p3CounterexampleT.IsTree := by
  have hconn : p3CounterexampleT.Connected := by
    refine @Connected.mk _ p3CounterexampleT (fun a b ↦ ?_) ⟨0⟩
    have hreach : ∀ v : Fin 6, p3CounterexampleT.Reachable 0 v := by
      intro v; fin_cases v
      · exact Reachable.refl 0
      · exact (show p3CounterexampleT.Adj 0 1 by decide).reachable
      · exact (show p3CounterexampleT.Adj 0 1 by decide).reachable.trans
          ((show p3CounterexampleT.Adj 1 3 by decide).reachable.trans
            (show p3CounterexampleT.Adj 3 2 by decide).reachable)
      · exact (show p3CounterexampleT.Adj 0 1 by decide).reachable.trans
          (show p3CounterexampleT.Adj 1 3 by decide).reachable
      · exact (show p3CounterexampleT.Adj 0 1 by decide).reachable.trans
          ((show p3CounterexampleT.Adj 1 3 by decide).reachable.trans
            ((show p3CounterexampleT.Adj 3 2 by decide).reachable.trans
              (show p3CounterexampleT.Adj 2 4 by decide).reachable))
      · exact (show p3CounterexampleT.Adj 0 1 by decide).reachable.trans
          ((show p3CounterexampleT.Adj 1 3 by decide).reachable.trans
            ((show p3CounterexampleT.Adj 3 2 by decide).reachable.trans
              (show p3CounterexampleT.Adj 2 5 by decide).reachable))
    exact (hreach a).symm.trans (hreach b)
  refine ⟨hconn, ?_⟩
  intro v₀ c hc
  have hdeg2 : ∀ w ∈ c.support, ∃ x y : Fin 6, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support ∧
      p3CounterexampleT.Adj w x ∧ p3CounterexampleT.Adj w y := by
    intro w hw
    set c' := c.rotate w hw
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hw).mpr hc
    cases h1 : c' with
    | nil => exact (hc'.ne_nil h1).elim
    | @cons _ x _ hwx tl =>
      set cr := c'.reverse
      have hcr : cr.IsCycle := hc'.reverse
      cases h2 : cr with
      | nil => exact (hcr.ne_nil h2).elim
      | @cons _ y _ hwy _ =>
        have hxy : x ≠ y := by
          intro hEq; subst hEq
          have hlen : 3 ≤ c'.length := hc'.three_le_length
          have hlen_e : c'.edges.length = c'.length := Walk.length_edges c'
          have hhd : c'.edges[0]'(by omega) = s(w, x) := Option.some.inj (by
            rw [← List.getElem?_eq_getElem, h1]; rfl)
          have h0 : cr.edges[0]? = some s(w, x) := by rw [h2]; rfl
          have hrev0 : c'.edges.reverse[0]'(by rw [List.length_reverse]; omega) =
              c'.edges[c'.edges.length - 1]'(by omega) := by rw [List.getElem_reverse]; rfl
          have hlst : c'.edges[c'.edges.length - 1]'(by omega) = s(w, x) := by
            rw [← hrev0]
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
                ← Walk.edges_reverse, h0])
          have := (List.Nodup.getElem_inj_iff hc'.edges_nodup).mp (hhd.trans hlst.symm)
          omega
        have hx_sup : x ∈ c.support :=
          (Walk.mem_support_rotate_iff c w hw).mp (by change x ∈ c'.support; rw [h1]; simp)
        have hy_sup : y ∈ c.support :=
          (Walk.mem_support_rotate_iff c w hw).mp
            (List.mem_reverse.mp (Walk.support_reverse c' ▸
              (by change y ∈ cr.support; rw [h2]; simp)))
        exact ⟨x, y, hxy, hx_sup, hy_sup, hwx, hwy⟩
  have hnot0 : (0 : Fin 6) ∉ c.support := fun h0 ↦ by
    obtain ⟨x, y, hxy, _, _, hx, hy⟩ := hdeg2 0 h0
    have hdec : ∀ x y : Fin 6, (x != y && decide (p3CounterexampleT.Adj 0 x) &&
        decide (p3CounterexampleT.Adj 0 y)) = false := by decide
    have := hdec x y; simp [hxy, hx, hy] at this
  have hnot4 : (4 : Fin 6) ∉ c.support := fun h4 ↦ by
    obtain ⟨x, y, hxy, _, _, hx, hy⟩ := hdeg2 4 h4
    have hdec : ∀ x y : Fin 6, (x != y && decide (p3CounterexampleT.Adj 4 x) &&
        decide (p3CounterexampleT.Adj 4 y)) = false := by decide
    have := hdec x y; simp [hxy, hx, hy] at this
  have hnot5 : (5 : Fin 6) ∉ c.support := fun h5 ↦ by
    obtain ⟨x, y, hxy, _, _, hx, hy⟩ := hdeg2 5 h5
    have hdec : ∀ x y : Fin 6, (x != y && decide (p3CounterexampleT.Adj 5 x) &&
        decide (p3CounterexampleT.Adj 5 y)) = false := by decide
    have := hdec x y; simp [hxy, hx, hy] at this
  have hnot1 : (1 : Fin 6) ∉ c.support := fun h1 ↦ by
    obtain ⟨x, y, hxy, hx_s, hy_s, hx, hy⟩ := hdeg2 1 h1
    have hx0 : x ≠ 0 := fun h ↦ hnot0 (h ▸ hx_s)
    have hy0 : y ≠ 0 := fun h ↦ hnot0 (h ▸ hy_s)
    have hdec : ∀ x y : Fin 6, (x != y && x != 0 && y != 0 &&
        decide (p3CounterexampleT.Adj 1 x) && decide (p3CounterexampleT.Adj 1 y)) = false := by
          decide
    have := hdec x y; simp [hxy, hx0, hy0, hx, hy] at this
  have hnot3 : (3 : Fin 6) ∉ c.support := fun h3 ↦ by
    obtain ⟨x, y, hxy, hx_s, hy_s, hx, hy⟩ := hdeg2 3 h3
    have hx1 : x ≠ 1 := fun h ↦ hnot1 (h ▸ hx_s)
    have hy1 : y ≠ 1 := fun h ↦ hnot1 (h ▸ hy_s)
    have hdec : ∀ x y : Fin 6, (x != y && x != 1 && y != 1 &&
        decide (p3CounterexampleT.Adj 3 x) && decide (p3CounterexampleT.Adj 3 y)) = false := by
          decide
    have := hdec x y; simp [hxy, hx1, hy1, hx, hy] at this
  have hnot2 : (2 : Fin 6) ∉ c.support := fun h2 ↦ by
    obtain ⟨x, y, hxy, hx_s, hy_s, hx, hy⟩ := hdeg2 2 h2
    have hx4 : x ≠ 4 := fun h ↦ hnot4 (h ▸ hx_s)
    have hx5 : x ≠ 5 := fun h ↦ hnot5 (h ▸ hx_s)
    have hy4 : y ≠ 4 := fun h ↦ hnot4 (h ▸ hy_s)
    have hy5 : y ≠ 5 := fun h ↦ hnot5 (h ▸ hy_s)
    have hdec : ∀ x y : Fin 6, (x != y && x != 4 && x != 5 && y != 4 && y != 5 &&
        decide (p3CounterexampleT.Adj 2 x) && decide (p3CounterexampleT.Adj 2 y)) = false := by
          decide
    have := hdec x y; simp [hxy, hx4, hx5, hy4, hy5, hx, hy] at this
  have hv0 : v₀ ∈ c.support := c.start_mem_support
  fin_cases v₀ <;> contradiction

private lemma p3CounterexampleT_ancestors :
    let hT := p3CounterexampleT_isTree
    hT.IsAncestor 0 1 3 ∧ hT.IsAncestor 0 3 2 ∧ hT.IsAncestor 0 2 4 ∧ hT.IsAncestor 0 2 5 := by
  have hT := p3CounterexampleT_isTree
  have h13 : hT.IsAncestor 0 1 3 := by
    have hp : (Walk.cons (show p3CounterexampleT.Adj 0 1 by decide)
        (Walk.cons (show p3CounterexampleT.Adj 1 3 by decide) Walk.nil)).IsPath := by
      rw [Walk.isPath_def]; decide
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]; simp
  have h32 : hT.IsAncestor 0 3 2 := by
    have hp : (Walk.cons (show p3CounterexampleT.Adj 0 1 by decide)
        (Walk.cons (show p3CounterexampleT.Adj 1 3 by decide)
          (Walk.cons (show p3CounterexampleT.Adj 3 2 by decide) Walk.nil))).IsPath := by
      rw [Walk.isPath_def]; decide
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]; simp
  have h24 : hT.IsAncestor 0 2 4 := by
    have hp : (Walk.cons (show p3CounterexampleT.Adj 0 1 by decide)
        (Walk.cons (show p3CounterexampleT.Adj 1 3 by decide)
          (Walk.cons (show p3CounterexampleT.Adj 3 2 by decide)
            (Walk.cons (show p3CounterexampleT.Adj 2 4 by decide) Walk.nil)))).IsPath := by
      rw [Walk.isPath_def]; decide
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]; simp
  have h25 : hT.IsAncestor 0 2 5 := by
    have hp : (Walk.cons (show p3CounterexampleT.Adj 0 1 by decide)
        (Walk.cons (show p3CounterexampleT.Adj 1 3 by decide)
          (Walk.cons (show p3CounterexampleT.Adj 3 2 by decide)
            (Walk.cons (show p3CounterexampleT.Adj 2 5 by decide) Walk.nil)))).IsPath := by
      rw [Walk.isPath_def]; decide
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]; simp
  exact ⟨h13, h32, h24, h25⟩

theorem p3Counterexample_isTremauxTree :
    IsTremauxTree p3CounterexampleG 0 p3CounterexampleT := by
  have hT := p3CounterexampleT_isTree
  have hle : p3CounterexampleT ≤ p3CounterexampleG := by
    have h : ∀ u v : Fin 6, p3CounterexampleT.Adj u v → p3CounterexampleG.Adj u v := by decide
    exact fun _ _ hab ↦ h _ _ hab
  obtain ⟨h13, h32, h24, h25⟩ := p3CounterexampleT_ancestors
  have h12 := hT.isAncestor_trans h13 h32
  have h14 := hT.isAncestor_trans h12 h24
  have h15 := hT.isAncestor_trans h12 h25
  refine (isTremauxTree_iff (G := p3CounterexampleG)).mpr ⟨hle, hT, fun u v huv ↦ ?_⟩
  have hcases : ∀ a b : Fin 6, p3CounterexampleG.Adj a b →
      a = 0 ∨ b = 0 ∨ (a = 1 ∧ (b = 3 ∨ b = 4 ∨ b = 5)) ∨ (b = 1 ∧ (a = 3 ∨ a = 4 ∨ a = 5)) ∨
      (a = 3 ∧ b = 2) ∨ (b = 3 ∧ a = 2) ∨ (a = 2 ∧ (b = 4 ∨ b = 5)) ∨
      (b = 2 ∧ (a = 4 ∨ a = 5)) := by decide
  rcases hcases u v huv with rfl | rfl | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact Or.inl (hT.isAncestor_root 0 v)
  · exact Or.inr (hT.isAncestor_root 0 u)
  · exact Or.inl h13
  · exact Or.inl h14
  · exact Or.inl h15
  · exact Or.inr h13
  · exact Or.inr h14
  · exact Or.inr h15
  · exact Or.inl h32
  · exact Or.inr h32
  · exact Or.inl h24
  · exact Or.inl h25
  · exact Or.inr h24
  · exact Or.inr h25

/-- **Formalization Note #2 (`main.tex:568`)**: on `p3CounterexampleG = K_{3,3} + (0, 1)` with
Trémaux tree `p3CounterexampleT`, the constant coloring `fun _ ↦ false` satisfies P1 (`IsTAlike`),
P2 (`IsTOppositeP2`), and the printed `LiteralP3` condition, whereas NO valid Left-Right coloring
exists under the corrected P3 rule (`IsTOppositeP3`). -/
theorem lrc_literal_P3_counterexample :
    IsNonPlanarCore p3CounterexampleG ∧
    (∃ col : p3CounterexampleG.edgeSet → Bool,
      (∀ α β, IsTAlike p3Counterexample_isTremauxTree α β → col α = col β) ∧
      (∀ α β, (IsTOppositeP2 p3Counterexample_isTremauxTree α β ∨
        LiteralP3 p3Counterexample_isTremauxTree α β) → col α ≠ col β)) ∧
    ¬ ∃ col : p3CounterexampleG.edgeSet → Bool,
      IsValidLRColoring p3Counterexample_isTremauxTree col := by
  have hTr := p3Counterexample_isTremauxTree
  have hT := hTr.isTree
  refine ⟨isNonPlanarCore_p3CounterexampleG, ⟨fun _ ↦ false, fun _ _ _ ↦ rfl, fun α β h ↦ ?_⟩, ?_⟩
  · rcases h with hP2 | hLit
    · exfalso
      obtain ⟨hαc, hβc, γ, hγc, hγ_lt_α, hα_lt_β, -, -⟩ := (isTOppositeP2_iff hTr).mp hP2
      -- Every cotree edge of `(p3CounterexampleG, p3CounterexampleT, 0)` has `src ∈ {0, 1}`!
      have hsrc01 : ∀ e : p3CounterexampleG.edgeSet, e.1 ∉ p3CounterexampleT.edgeSet →
          tremauxSrc hTr e = 0 ∨ tremauxSrc hTr e = 1 := by
        intro ⟨e, he⟩ hcot
        induction e using Sym2.ind with
        | _ u v =>
          have h1 : u = 0 ∨ u = 1 ∨ v = 0 ∨ v = 1 := by
            have hdec : ∀ a b : Fin 6, p3CounterexampleG.Adj a b → ¬ p3CounterexampleT.Adj a b →
                a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 := by decide
            exact hdec u v he hcot
          have hanc01 : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → hT.IsAncestor 0 1 x := by
            intro x hx0 hx1
            obtain ⟨h13, h32, h24, h25⟩ := p3CounterexampleT_ancestors
            fin_cases x
            · exact (hx0 rfl).elim
            · exact (hx1 rfl).elim
            · exact hT.isAncestor_trans h13 h32
            · exact h13
            · exact hT.isAncestor_trans (hT.isAncestor_trans h13 h32) h24
            · exact hT.isAncestor_trans (hT.isAncestor_trans h13 h32) h25
          rcases h1 with rfl | rfl | rfl | rfl
          · exact Or.inl (tremauxSrc_tgt_eq_of_isAncestor hTr (e := ⟨s(0, v), he⟩) rfl
              (hT.isAncestor_root 0 v)).1
          · by_cases hv0 : v = 0
            · subst hv0
              exact Or.inl (tremauxSrc_tgt_eq_of_isAncestor hTr (e := ⟨s(1, 0), he⟩) Sym2.eq_swap
                (hT.isAncestor_root 0 1)).1
            · exact Or.inr (tremauxSrc_tgt_eq_of_isAncestor hTr (e := ⟨s(1, v), he⟩) rfl
                (hanc01 v hv0 (p3CounterexampleG.ne_of_adj he).symm)).1
          · exact Or.inl (tremauxSrc_tgt_eq_of_isAncestor hTr (e := ⟨s(u, 0), he⟩) Sym2.eq_swap
              (hT.isAncestor_root 0 u)).1
          · by_cases hu0 : u = 0
            · subst hu0
              exact Or.inl (tremauxSrc_tgt_eq_of_isAncestor hTr (e := ⟨s(0, 1), he⟩) rfl
                (hT.isAncestor_root 0 1)).1
            · exact Or.inr (tremauxSrc_tgt_eq_of_isAncestor hTr (e := ⟨s(u, 1), he⟩) Sym2.eq_swap
                (hanc01 u hu0 (p3CounterexampleG.ne_of_adj he))).1
      rcases hsrc01 γ hγc with hγ | hγ <;> rcases hsrc01 α hαc with hα | hα <;>
        rcases hsrc01 β hβc with hβ | hβ
      · exact hγ_lt_α.ne (hγ.trans hα.symm)
      · exact hγ_lt_α.ne (hγ.trans hα.symm)
      · exact hα_lt_β.ne (hT.isAncestor_antisymm hα_lt_β.isAncestor
          (by rw [hα, hβ]; exact hT.isAncestor_root 0 1))
      · exact hα_lt_β.ne (hα.trans hβ.symm)
      · exact hγ_lt_α.ne (hT.isAncestor_antisymm hγ_lt_α.isAncestor
          (by rw [hγ, hα]; exact hT.isAncestor_root 0 1))
      · exact hγ_lt_α.ne (hT.isAncestor_antisymm hγ_lt_α.isAncestor
          (by rw [hγ, hα]; exact hT.isAncestor_root 0 1))
      · exact hγ_lt_α.ne (hγ.trans hα.symm)
      · exact hγ_lt_α.ne (hγ.trans hα.symm)
    · exact (literal_P3_impossible hTr α β hLit).elim
  · intro hcol
    exact ((isNonPlanarCore_iff p3CounterexampleG).mp isNonPlanarCore_p3CounterexampleG).2.1
      ((fraysseix_rosenstiehl_theorem hTr).mpr hcol)

end Note2LiteralP3

/-! ### 5. Formalization Note #3: LRC Without `(3l)–(3m)` Counterexample on `K_{3,3}` -/

section Note3LRCInDeg

private def k33Rank : Fin 6 → ℕ := ![0, 2, 4, 1, 3, 5]

private def k33LrcT (d : k33Fin6.Dart) : ℤ :=
  if (d.fst = 0 ∧ d.snd = 5) ∨ (d.fst = 1 ∧ d.snd = 5) ∨ (d.fst = 2 ∧ d.snd = 5) ∨
     (d.fst = 3 ∧ d.snd = 2) ∨ (d.fst = 4 ∧ d.snd = 2) then 1 else 0

private def k33LrcL (u v : Fin 6) : ℤ :=
  if k33Rank u ≤ k33Rank v then 1 else 0

/-- **Formalization Note #3 (`main.tex:602, 604–612, 620–627`)**: omitting the optional-marked
in-degree constraints `(3l)–(3m)` allows a feasible solution of `LRCTreeCore`, `LRCBlueSymBreak`,
and `LRCColoringConstraints` on `K_{3,3}` (`k33Fin6`) with `s ≡ 1` (selecting all 9 edges), even
though `K_{3,3}` is non-planar. -/
theorem lrc_without_indeg_k33_counterexample :
    IsNonPlanarCore k33Fin6 ∧
    ∃ (s : k33Fin6.edgeSet → ℤ) (t : k33Fin6.Dart → ℤ) (ℓ : Fin 6 → Fin 6 → ℤ)
      (rCol : k33Fin6.edgeSet → ℤ),
      LRCTreeCore k33Fin6 s t ℓ ∧
      LRCBlueSymBreak k33Fin6 s t rCol ∧
      LRCColoringConstraints k33Fin6 s t ℓ rCol ∧
      ¬ (subgraphOf k33Fin6 s).IsTopologicallyPlanar := by
  let s : k33Fin6.edgeSet → ℤ := fun _ ↦ 1
  let rCol : k33Fin6.edgeSet → ℤ := fun _ ↦ 0
  have hcore : LRCTreeCore k33Fin6 s k33LrcT k33LrcL := by
    refine (lrcTreeCore_iff k33Fin6 s k33LrcT k33LrcL).mpr
      ⟨isBinary_iff.mpr fun _ ↦ Or.inr rfl,
       isBinary_iff.mpr fun d ↦ by dsimp only [k33LrcT]; split_ifs <;> simp,
       fun u v ↦ by dsimp only [k33LrcL]; split_ifs <;> simp,
       ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `(3a)` `∑ t d = 5 = 6 - 1`
      let _ : Fintype k33Fin6.Dart := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_fin,
        sum_dart_eq_prod k33Fin6 k33LrcT
          (fun u v ↦ if (u = 0 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
            (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) then (1 : ℤ) else 0) (fun _ ↦ rfl)]
      have h5 : (∑ u : Fin 6, ∑ v : Fin 6, if k33Fin6.Adj u v then
          if (u = 0 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
             (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) then (1 : ℤ) else 0 else 0) = 5 := by decide
      omega
    · intro d; dsimp only [k33LrcT, s]; split_ifs <;> omega
    · intro d
      have hcheck : ∀ u v : Fin 6,
          (if (u = 0 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
              (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) then (1 : ℤ) else 0) ≤ k33LrcL u v := by decide
      exact hcheck d.fst d.snd
    · intro u d₁ d₂ h1 h2 hne
      have hsnd : d₁.snd ≠ d₂.snd := fun h ↦ hne (Dart.ext _ _ (Prod.ext (h1.trans h2.symm) h))
      have hcheck : ∀ x y z : Fin 6, y ≠ z →
          k33LrcL y z + k33LrcL z y +
          (if (x = 0 ∧ y = 5) ∨ (x = 1 ∧ y = 5) ∨ (x = 2 ∧ y = 5) ∨
              (x = 3 ∧ y = 2) ∨ (x = 4 ∧ y = 2) then (1 : ℤ) else 0) +
          (if (x = 0 ∧ z = 5) ∨ (x = 1 ∧ z = 5) ∨ (x = 2 ∧ z = 5) ∨
              (x = 3 ∧ z = 2) ∨ (x = 4 ∧ z = 2) then (1 : ℤ) else 0) ≤ 2 := by
        intro x; fin_cases x <;> decide
      dsimp only [k33LrcT]
      rw [h1, h2]
      exact hcheck u d₁.snd d₂.snd hsnd
    · intro u v w _ _ _; dsimp only [k33LrcL]; split_ifs <;> omega
    · intro u v w _ _ _; dsimp only [k33LrcL]; split_ifs <;> omega
    · intro u v huv
      have hne_r : k33Rank u ≠ k33Rank v := by
        fin_cases u <;> fin_cases v <;> simp_all [k33Rank]
      dsimp only [k33LrcL]; split_ifs <;> omega
    · intro v; dsimp only [k33LrcL]; simp
    · intro d; dsimp only [k33LrcL, s]; split_ifs <;> omega
  have hblue : LRCBlueSymBreak k33Fin6 s k33LrcT rCol := by
    refine (lrcBlueSymBreak_iff k33Fin6 s k33LrcT rCol).mpr ⟨fun d ↦ ?_, fun _ ↦ by decide⟩
    have hcheck : ∀ u v : Fin 6,
        (if (u = 0 ∧ v = 5) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
            (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 2) then (1 : ℤ) else 0) +
        (if (v = 0 ∧ u = 5) ∨ (v = 1 ∧ u = 5) ∨ (v = 2 ∧ u = 5) ∨
            (v = 3 ∧ u = 2) ∨ (v = 4 ∧ u = 2) then (1 : ℤ) else 0) + 0 ≤ 1 := by decide
    exact hcheck d.fst d.snd
  -- Key characterization of the 4 forward cotree darts (`lrcC1 = 0`): `(0,3), (0,4), (3,1), (1,4)`.
  have hcot_four : ∀ d : k33Fin6.Dart, lrcC1 s k33LrcT k33LrcL d = 0 →
      (d.fst = 0 ∧ d.snd = 3) ∨ (d.fst = 0 ∧ d.snd = 4) ∨
      (d.fst = 3 ∧ d.snd = 1) ∨ (d.fst = 1 ∧ d.snd = 4) := by
    intro d h0
    obtain ⟨hℓ1, _, ht1, ht2⟩ := (lrcC1_eq_zero_iff hcore d).mp h0
    have hadj := d.adj
    rcases d with ⟨⟨u, v⟩, hadj⟩
    fin_cases u <;> fin_cases v <;> simp_all [k33Fin6, k33LrcT, k33LrcL, k33Rank]
  have hcolC : LRCColoringConstraints k33Fin6 s k33LrcT k33LrcL rCol := by
    refine (lrcColoringConstraints_iff k33Fin6 s k33LrcT k33LrcL rCol).mpr
      ⟨isBinary_iff.mpr fun _ ↦ Or.inl rfl, ?_, ?_, ?_⟩
    · -- `(3o)` P1: `lrcP1 ≤ 0 = 0 - 0` universally!
      intro α β γ u v _ _ _ _ _ _
      have hle := lrcP1_le_zero hcore α β γ u v
      dsimp only [rCol]; omega
    · -- `(3p)` P2: `lrcP2 ≤ -1` always (no 3-chain `src γ ≺ src α ≺ src β ≺ u ≼ tgt α`)!
      intro α β γ u v _ _ _ _ hγα hαβ hβu
      have hle := lrcP2_le_zero hcore α β γ u v
      have hne0 : lrcP2 s k33LrcT k33LrcL α β γ u v ≠ 0 := by
        intro h0
        obtain ⟨hα0, hβ0, _, hγα1, _, hαβ1, hβu1, huα1, _, _, _⟩ :=
          (lrcP2_eq_zero_iff hcore α β γ u v).mp h0
        have hα4 := hcot_four α hα0
        have hβ4 := hcot_four β hβ0
        have hL1 : ∀ x y : Fin 6, k33LrcL x y = 1 → k33Rank x ≤ k33Rank y := fun x y h ↦ by
          dsimp only [k33LrcL] at h; split_ifs at h with hle
          · exact hle
          · omega
        have h1 : k33Rank γ.fst ≤ k33Rank α.fst := hL1 _ _ hγα1
        have h2 : k33Rank α.fst ≤ k33Rank β.fst := hL1 _ _ hαβ1
        have h3 : k33Rank β.fst ≤ k33Rank u := hL1 _ _ hβu1
        have h4 : k33Rank u ≤ k33Rank α.snd := hL1 _ _ huα1
        have hne_r : ∀ x y : Fin 6, x ≠ y → k33Rank x ≠ k33Rank y := by decide
        have hlt1 : k33Rank γ.fst < k33Rank α.fst := lt_of_le_of_ne h1 (hne_r _ _ hγα)
        have hlt2 : k33Rank α.fst < k33Rank β.fst := lt_of_le_of_ne h2 (hne_r _ _ hαβ)
        have hlt3 : k33Rank β.fst < k33Rank u := lt_of_le_of_ne h3 (hne_r _ _ hβu)
        have hα_b : ∀ x y : Fin 6,
            ((x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 4)) →
            k33Rank x = 0 ∨ k33Rank y ≤ 2 ∨ 2 ≤ k33Rank x := by decide
        have hβ_b : ∀ x y : Fin 6,
            ((x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 4)) →
            k33Rank x ≤ 2 := by decide
        have h1' := hα_b α.fst α.snd hα4
        have h2' := hβ_b β.fst β.snd hβ4
        omega
      dsimp only [rCol]; omega
    · -- `(3q)` P3: `lrcP3 ≤ -1` always (only one equal-`fst` pair among the 4 cotree darts)!
      intro α β γ δ u v w hαβ _ _ _ _ hγδ _ hfst1 hfst2 hγα _
      have hle := lrcP3_le_zero hcore α β γ δ u v w
      have hne0 : lrcP3 s k33LrcT k33LrcL α β γ δ u v w ≠ 0 := by
        intro h0
        obtain ⟨hα0, hβ0, hγ0, hδ0, _⟩ := (lrcP3_eq_zero_iff hcore α β γ δ u v w).mp h0
        have hα4 := hcot_four α hα0
        have hβ4 := hcot_four β hβ0
        have hγ4 := hcot_four γ hγ0
        have hδ4 := hcot_four δ hδ0
        -- Any two distinct cotree darts with equal `fst` MUST both have `fst = 0`!
        have heq0 : ∀ u v1 v2 : Fin 6, v1 ≠ v2 →
            ((u = 0 ∧ v1 = 3) ∨ (u = 0 ∧ v1 = 4) ∨ (u = 3 ∧ v1 = 1) ∨ (u = 1 ∧ v1 = 4)) →
            ((u = 0 ∧ v2 = 3) ∨ (u = 0 ∧ v2 = 4) ∨ (u = 3 ∧ v2 = 1) ∨ (u = 1 ∧ v2 = 4)) →
            u = 0 := by
          intro u; fin_cases u <;> decide
        have hαβ_s : α.snd ≠ β.snd := fun hs ↦
          hαβ (by change s(α.fst, α.snd) = s(β.fst, β.snd); rw [hfst1, hs])
        have hγδ_s : γ.snd ≠ δ.snd := fun hs ↦
          hγδ (by change s(γ.fst, γ.snd) = s(δ.fst, δ.snd); rw [hfst2, hs])
        exact hγα ((heq0 γ.fst γ.snd δ.snd hγδ_s hγ4 (hfst2 ▸ hδ4)).trans
          (heq0 α.fst α.snd β.snd hαβ_s hα4 (hfst1 ▸ hβ4)).symm)
      dsimp only [rCol]; omega
  refine ⟨isNonPlanarCore_k33Fin6, s, k33LrcT, k33LrcL, rCol, hcore, hblue, hcolC, ?_⟩
  have hsub : subgraphOf k33Fin6 s = k33Fin6 := by
    ext u v; rw [subgraphOf_adj_iff]; simp [s]
  rw [hsub]; exact not_isTopologicallyPlanar_k33Fin6

end Note3LRCInDeg

end Papers.arxiv_1804_07143
