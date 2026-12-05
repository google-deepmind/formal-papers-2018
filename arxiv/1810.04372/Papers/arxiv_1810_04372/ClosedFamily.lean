module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Contreras-Balbuena, Hortensia
   Galeana-Sánchez, Ilan A. Goldfeder, "Alternating Hamiltonian cycles in $2$-edge-colored
   multigraphs", arXiv:1810.04372, https://arxiv.org/abs/1810.04372, DOI:
   https://doi.org/10.23638/DMTCS-21-1-12. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_04372.Merge

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases

/-!
# Infinite Family of `2`-`NM`-Closed Graphs With No Alternating Hamiltonian Cycle

This module formalizes the infinite family of `2`-`NM`-closed `2`-edge-colored simple graphs from
`arXiv:1810.04372` under standard Lean axioms that are color-connected and admit an alternating
cycle factor, yet possess no alternating Hamiltonian cycle, together with reusable alternating-path
and simple-graph helpers.

For `k, m : ℕ`, `nmClosedSimpleGraph k m` and `nmClosedGraph k m` place complete graphs `K_{2k}`
and `K_{2m}` on `Fin (2 * k)` and `Fin (2 * m)` and join them exclusively by the four cross edges
`{0, 1} × {0, 1}`. Under `nmClosedColoring k m`, the `k` matching edges `{2r, 2r + 1}` on the left
and `m` matching edges `{2s, 2s + 1}` on the right are colored blue, while all remaining clique
edges and all four cross edges are colored red. For all `k, m ≥ 2`, the resulting graph is simple,
`2`-`NM`-closed, color-connected, and admits an alternating cycle factor of two cycles, yet has no
alternating Hamiltonian cycle.

## Main declarations

- **Infinite `2`-`NM`-closed family (`Papers.arxiv_1810_04372`)**:
  `simple_ofSimpleGraph`, `IsAltPathWithColors`, `nmClosedSimpleGraph`, `nmClosedGraph`,
  `nmClosedPairColor`, `nmClosedColoring`, `instSimpleNmClosedGraph`, `simple_nmClosedGraph`,
  `ncard_vertexSet_nmClosedGraph`, `isTwoNMClosed_nmClosedGraph`,
  `hasAlternatingCycleFactor_nmClosedGraph`, `isColorConnected_nmClosedGraph`,
  `not_hasAlternatingHamiltonianCycle_nmClosedGraph`,
  `nmClosedGraph_two_two_counterexample`,
  `exists_infinite_nmClosed_counterexamples`.

## Source correspondence

- `arXiv:1810.04372`, Abstract (line 67), Section 2 (line 100), and concluding construction
  (lines 392–399, Figures 19 and 20):
  `nmClosedGraph`, `nmClosedColoring`, `isTwoNMClosed_nmClosedGraph`,
  `isColorConnected_nmClosedGraph`, `hasAlternatingCycleFactor_nmClosedGraph`,
  `not_hasAlternatingHamiltonianCycle_nmClosedGraph`,
  `nmClosedGraph_two_two_counterexample`,
  `exists_infinite_nmClosed_counterexamples`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

universe u v

/-! ### General helpers for simple graphs and alternating paths -/

section Helpers

/-- Every multigraph of the form `Graph.ofSimpleGraph H` is simple. -/
theorem simple_ofSimpleGraph {α : Type u} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).Simple where
  not_isLoopAt e x he := by
    rw [Graph.IsLoopAt, Graph.ofSimpleGraph_isLink] at he
    exact H.loopless.irrefl x (by simpa [he.1] using he.2)
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

/-- Bundled witness that `p : G.Walk x y` is a nonempty alternating path under `c` with prescribed
first edge color `γ₁` and last edge color `γ₂`. -/
def IsAltPathWithColors {α : Type u} {β : Type v} {G : Graph α β}
    (c : G.TwoEdgeColoring) {x y : α} (p : G.Walk x y) (γ₁ γ₂ : EdgeColor) : Prop :=
  p.IsAlternatingPath c ∧ ¬ p.Nil ∧
    ∀ hp : ¬ p.Nil, p.firstColor c hp = γ₁ ∧ p.lastColor c hp = γ₂

theorem isAltPathWithColors_def {α : Type u} {β : Type v} {G : Graph α β}
    (c : G.TwoEdgeColoring) {x y : α} (p : G.Walk x y) (γ₁ γ₂ : EdgeColor) :
    IsAltPathWithColors c p γ₁ γ₂ =
      (p.IsAlternatingPath c ∧ ¬ p.Nil ∧
        ∀ hp : ¬ p.Nil, p.firstColor c hp = γ₁ ∧ p.lastColor c hp = γ₂) := by rfl

@[simp, grind =]
theorem isAltPathWithColors_iff {α : Type u} {β : Type v} {G : Graph α β}
    (c : G.TwoEdgeColoring) {x y : α} (p : G.Walk x y) (γ₁ γ₂ : EdgeColor) :
    IsAltPathWithColors c p γ₁ γ₂ ↔
      p.IsAlternatingPath c ∧ ¬ p.Nil ∧
        ∀ hp : ¬ p.Nil, p.firstColor c hp = γ₁ ∧ p.lastColor c hp = γ₂ := by rfl

theorem altPath_single {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {e : β} {x y : α} {γ : EdgeColor}
    (h : G.IsLink e x y) (hne : x ≠ y) (hc : c ⟨e, h.edge_mem⟩ = γ) :
    IsAltPathWithColors c (Walk.cons e h .nil) γ γ := by
  refine ⟨(Walk.isAlternatingPath_def _ c).mpr ⟨?_, ?_⟩, Walk.not_nil_cons, fun _ ↦ ?_⟩
  · rw [Walk.isPath_def]
    simp [hne]
  · simp
  · exact ⟨by simp [hc], by simp [hc]⟩

theorem altPath_cons {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {e : β} {x y z : α} {p : G.Walk y z}
    {γ₀ γ₁ γ₂ : EdgeColor} (h : G.IsLink e x y) (hx : x ∉ p.support)
    (hc : c ⟨e, h.edge_mem⟩ = γ₀) (hp : IsAltPathWithColors c p γ₁ γ₂) (hflip : γ₀ ≠ γ₁) :
    IsAltPathWithColors c (Walk.cons e h p) γ₀ γ₂ := by
  refine ⟨(Walk.isAlternatingPath_def _ c).mpr ⟨?_, ?_⟩, Walk.not_nil_cons, fun _ ↦ ?_⟩
  · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨hx, (Walk.isPath_def p).mp hp.1.isPath⟩
  · rw [Walk.isAlternating_cons]
    refine ⟨fun hp0 ↦ ?_, hp.1.isAlternating⟩
    rw [hc, (hp.2.2 hp0).1]
    exact hflip
  · refine ⟨by simp [hc], ?_⟩
    rw [Walk.lastColor_cons_of_not_nil e h hp.2.1 c]
    exact (hp.2.2 hp.2.1).2

theorem colorConnectedPair_of_paths {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {x y : α} {p q : G.Walk x y} {γ₁ δ₁ γ₂ δ₂ : EdgeColor}
    (hp : IsAltPathWithColors c p γ₁ δ₁) (hq : IsAltPathWithColors c q γ₂ δ₂)
    (hfirst : γ₁ ≠ γ₂) (hlast : δ₁ ≠ δ₂) :
    ∃ (p' q' : G.Walk x y), p'.IsAlternatingPath c ∧ q'.IsAlternatingPath c ∧
      ∀ (hp0 : ¬ p'.Nil) (hq0 : ¬ q'.Nil),
        p'.firstColor c hp0 ≠ q'.firstColor c hq0 ∧ p'.lastColor c hp0 ≠ q'.lastColor c hq0 :=
  ⟨p, q, hp.1, hq.1, fun hp0 hq0 ↦ by
    rw [(hp.2.2 hp0).1, (hq.2.2 hq0).1, (hp.2.2 hp0).2, (hq.2.2 hq0).2]
    exact ⟨hfirst, hlast⟩⟩

theorem colorConnectedPair_symm {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {x y : α}
    (h : ∃ (p q : G.Walk x y), p.IsAlternatingPath c ∧ q.IsAlternatingPath c ∧
      ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
        p.firstColor c hp ≠ q.firstColor c hq ∧ p.lastColor c hp ≠ q.lastColor c hq) :
    ∃ (p q : G.Walk y x), p.IsAlternatingPath c ∧ q.IsAlternatingPath c ∧
      ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
        p.firstColor c hp ≠ q.firstColor c hq ∧ p.lastColor c hp ≠ q.lastColor c hq := by
  obtain ⟨p, q, hp, hq, hcol⟩ := h
  refine ⟨p.reverse, q.reverse, (Walk.isAlternatingPath_reverse p c).mpr hp,
    (Walk.isAlternatingPath_reverse q c).mpr hq, fun hpr hqr ↦ ?_⟩
  have hp0 : ¬ p.Nil := by simpa [← Walk.length_eq_zero_iff] using hpr
  have hq0 : ¬ q.Nil := by simpa [← Walk.length_eq_zero_iff] using hqr
  obtain ⟨hf, hl⟩ := hcol hp0 hq0
  rw [Walk.firstColor_reverse hp0 hpr c, Walk.firstColor_reverse hq0 hqr c,
    Walk.lastColor_reverse hp0 hpr c, Walk.lastColor_reverse hq0 hqr c]
  exact ⟨hl, hf⟩

end Helpers

/-! ### Infinite family of `2`-`NM`-closed graphs -/

section NMClosedFamily

/-- Underlying simple graph on `Fin (2 * k) ⊕ Fin (2 * m)` consisting of cliques `K_{2k}` on the
left summand and `K_{2m}` on the right summand together with the four cross edges joining
`{0, 1}` on the left to `{0, 1}` on the right. -/
def nmClosedSimpleGraph (k m : ℕ) : SimpleGraph (Fin (2 * k) ⊕ Fin (2 * m)) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inr a, .inr b => a ≠ b
    | .inl a, .inr b => a.val < 2 ∧ b.val < 2
    | .inr b, .inl a => a.val < 2 ∧ b.val < 2
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simpa [ne_comm] using h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp, grind =]
theorem nmClosedSimpleGraph_adj_inl_inl {k m : ℕ} (a b : Fin (2 * k)) :
    (nmClosedSimpleGraph k m).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl

@[simp, grind =]
theorem nmClosedSimpleGraph_adj_inr_inr {k m : ℕ} (a b : Fin (2 * m)) :
    (nmClosedSimpleGraph k m).Adj (.inr a) (.inr b) ↔ a ≠ b := by rfl

@[simp, grind =]
theorem nmClosedSimpleGraph_adj_inl_inr {k m : ℕ} (a : Fin (2 * k)) (b : Fin (2 * m)) :
    (nmClosedSimpleGraph k m).Adj (.inl a) (.inr b) ↔ a.val < 2 ∧ b.val < 2 := by rfl

@[simp, grind =]
theorem nmClosedSimpleGraph_adj_inr_inl {k m : ℕ} (a : Fin (2 * k)) (b : Fin (2 * m)) :
    (nmClosedSimpleGraph k m).Adj (.inr b) (.inl a) ↔ a.val < 2 ∧ b.val < 2 := by rfl

/-- Multigraph view `Graph.ofSimpleGraph (nmClosedSimpleGraph k m)` of the `2`-`NM`-closed
family on `Fin (2 * k) ⊕ Fin (2 * m)`. -/
def nmClosedGraph (k m : ℕ) :
    Graph (Fin (2 * k) ⊕ Fin (2 * m)) (Sym2 (Fin (2 * k) ⊕ Fin (2 * m))) :=
  Graph.ofSimpleGraph (nmClosedSimpleGraph k m)

theorem nmClosedGraph_def (k m : ℕ) :
    nmClosedGraph k m = Graph.ofSimpleGraph (nmClosedSimpleGraph k m) := by rfl

/-- Symmetric vertex-pair color function underlying `nmClosedColoring`: matching pairs
`{2r, 2r + 1}` inside each summand receive `blue`, and all other pairs receive `red`. -/
def nmClosedPairColor (k m : ℕ) :
    (Fin (2 * k) ⊕ Fin (2 * m)) → (Fin (2 * k) ⊕ Fin (2 * m)) → EdgeColor
  | .inl a, .inl b => if a.val / 2 = b.val / 2 then .blue else .red
  | .inr a, .inr b => if a.val / 2 = b.val / 2 then .blue else .red
  | .inl _, .inr _ => .red
  | .inr _, .inl _ => .red

@[simp]
theorem nmClosedPairColor_inl_inl (k m : ℕ) (a b : Fin (2 * k)) :
    nmClosedPairColor k m (.inl a) (.inl b) = if a.val / 2 = b.val / 2 then .blue else .red := by
  rfl

@[simp]
theorem nmClosedPairColor_inr_inr (k m : ℕ) (a b : Fin (2 * m)) :
    nmClosedPairColor k m (.inr a) (.inr b) = if a.val / 2 = b.val / 2 then .blue else .red := by
  rfl

@[simp]
theorem nmClosedPairColor_inl_inr (k m : ℕ) (a : Fin (2 * k)) (b : Fin (2 * m)) :
    nmClosedPairColor k m (.inl a) (.inr b) = .red := by rfl

@[simp]
theorem nmClosedPairColor_inr_inl (k m : ℕ) (a : Fin (2 * k)) (b : Fin (2 * m)) :
    nmClosedPairColor k m (.inr b) (.inl a) = .red := by rfl

theorem nmClosedPairColor_symm (k m : ℕ) (u v : Fin (2 * k) ⊕ Fin (2 * m)) :
    nmClosedPairColor k m u v = nmClosedPairColor k m v u := by
  cases u <;> cases v <;> simp [eq_comm]

/-- The `2`-edge-coloring of `nmClosedGraph k m` that colors the `k` left matching edges
`{inl (2r), inl (2r + 1)}` and the `m` right matching edges `{inr (2s), inr (2s + 1)}` blue, and
colors all remaining clique edges and all four cross edges red. -/
def nmClosedColoring (k m : ℕ) : (nmClosedGraph k m).TwoEdgeColoring :=
  fun e ↦ Sym2.lift ⟨nmClosedPairColor k m, nmClosedPairColor_symm k m⟩ e.1

@[simp, grind =]
theorem nmClosedColoring_sym2 {k m : ℕ} {u v : Fin (2 * k) ⊕ Fin (2 * m)}
    (h : s(u, v) ∈ E(nmClosedGraph k m)) :
    nmClosedColoring k m ⟨s(u, v), h⟩ = nmClosedPairColor k m u v := by
  simp [nmClosedColoring]

private lemma nmClosedColoring_of_isLink {k m : ℕ} {e : Sym2 (Fin (2 * k) ⊕ Fin (2 * m))}
    {u v : Fin (2 * k) ⊕ Fin (2 * m)} (h : (nmClosedGraph k m).IsLink e u v) :
    nmClosedColoring k m ⟨e, h.edge_mem⟩ = nmClosedPairColor k m u v := by
  have he : e = s(u, v) := by
    rw [nmClosedGraph_def, Graph.ofSimpleGraph_isLink] at h
    exact h.1
  subst he
  simp [nmClosedColoring]

/-- Every graph `nmClosedGraph k m` is simple. -/
instance instSimpleNmClosedGraph (k m : ℕ) : (nmClosedGraph k m).Simple :=
  simple_ofSimpleGraph (nmClosedSimpleGraph k m)

/-- Explicit theorem form of simplicity of `nmClosedGraph k m`. -/
theorem simple_nmClosedGraph (k m : ℕ) : (nmClosedGraph k m).Simple :=
  inferInstance

/-- The vertex set of `nmClosedGraph k m` has cardinality `2 * k + 2 * m`. -/
theorem ncard_vertexSet_nmClosedGraph (k m : ℕ) :
    V(nmClosedGraph k m).ncard = 2 * k + 2 * m := by
  change (Set.univ : Set (Fin (2 * k) ⊕ Fin (2 * m))).ncard = 2 * k + 2 * m
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

private lemma nmClosedGraph_adj_iff {k m : ℕ} (u v : Fin (2 * k) ⊕ Fin (2 * m)) :
    (nmClosedGraph k m).Adj u v ↔ (nmClosedSimpleGraph k m).Adj u v :=
  Graph.ofSimpleGraph_adj_iff u v

private lemma nmClosedGraph_isLink_sym2 {k m : ℕ} {u v : Fin (2 * k) ⊕ Fin (2 * m)}
    (hadj : (nmClosedSimpleGraph k m).Adj u v) :
    (nmClosedGraph k m).IsLink s(u, v) u v := by
  rw [nmClosedGraph_def, Graph.ofSimpleGraph_isLink]
  exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr hadj⟩

private lemma adj_of_blue_and_adj_nmClosedGraph {k m : ℕ}
    {u v w : Fin (2 * k) ⊕ Fin (2 * m)} (huw : u ≠ w)
    (hvw : (nmClosedSimpleGraph k m).Adj v w)
    (hblue : nmClosedPairColor k m u v = .blue) :
    (nmClosedSimpleGraph k m).Adj u w := by
  cases u with
  | inl a =>
    cases v with
    | inr _ => simp at hblue
    | inl b =>
      simp only [nmClosedPairColor_inl_inl, ite_eq_left_iff, reduceCtorEq, imp_false,
        not_not] at hblue
      cases w with
      | inl c =>
        rw [nmClosedSimpleGraph_adj_inl_inl]
        exact fun h ↦ huw (congrArg Sum.inl h)
      | inr c =>
        simp only [nmClosedSimpleGraph_adj_inl_inr] at hvw ⊢
        exact ⟨by omega, hvw.2⟩
  | inr a =>
    cases v with
    | inl _ => simp at hblue
    | inr b =>
      simp only [nmClosedPairColor_inr_inr, ite_eq_left_iff, reduceCtorEq, imp_false,
        not_not] at hblue
      cases w with
      | inr c =>
        rw [nmClosedSimpleGraph_adj_inr_inr]
        exact fun h ↦ huw (congrArg Sum.inr h)
      | inl c =>
        simp only [nmClosedSimpleGraph_adj_inr_inl] at hvw ⊢
        exact ⟨hvw.1, by omega⟩

/-- Every graph `nmClosedGraph k m` is `2`-`NM`-closed under `nmClosedColoring k m`. -/
theorem isTwoNMClosed_nmClosedGraph (k m : ℕ) :
    IsTwoNMClosed (nmClosedGraph k m) (nmClosedColoring k m) := by
  rw [isTwoNMClosed_iff]
  intro x₁ x₃ p hp hlen
  cases p with
  | nil => simp at hlen
  | cons e₁ h₁ p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | cons e₂ h₂ p₂ =>
      cases p₂ with
      | cons _ _ _ => simp at hlen
      | nil =>
        have hnd := (Walk.isPath_def _).mp hp.isPath
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd
        have hx₁₃ : x₁ ≠ x₃ := hnd.1.2
        have halt := hp.isAlternating
        rw [Walk.isAlternating_cons] at halt
        have hcol_ne : nmClosedColoring k m ⟨e₁, h₁.edge_mem⟩ ≠
            nmClosedColoring k m ⟨e₂, h₂.edge_mem⟩ := by
          simpa using halt.1 Walk.not_nil_cons
        rw [nmClosedColoring_of_isLink h₁, nmClosedColoring_of_isLink h₂] at hcol_ne
        have hadj₁ : (nmClosedSimpleGraph k m).Adj x₁ _ :=
          (nmClosedGraph_adj_iff _ _).mp h₁.adj
        have hadj₂ : (nmClosedSimpleGraph k m).Adj _ x₃ :=
          (nmClosedGraph_adj_iff _ _).mp h₂.adj
        rw [nmClosedGraph_adj_iff]
        rcases EdgeColor.eq_blue_or_eq_red (nmClosedPairColor k m x₁ _) with hb | hr
        · exact adj_of_blue_and_adj_nmClosedGraph hx₁₃ hadj₂ hb
        · refine (adj_of_blue_and_adj_nmClosedGraph hx₁₃.symm hadj₁.symm ?_).symm
          rw [nmClosedPairColor_symm]
          rcases EdgeColor.eq_blue_or_eq_red (nmClosedPairColor k m _ x₃) with h | h
          · exact h
          · exact absurd (hr.trans h.symm) hcol_ne

private lemma exists_left_alternatingCycle_nmClosedGraph {k m : ℕ} (hk : 2 ≤ k) :
    ∃ (z : Fin (2 * k) ⊕ Fin (2 * m)) (C : (nmClosedGraph k m).Walk z z),
      C.IsAlternatingCycle (nmClosedColoring k m) ∧ C.vertexSet = Set.range Sum.inl := by
  have hn_even : Even (2 * k) := ⟨k, by omega⟩
  have hn_ge : 2 ≤ 2 * k := by omega
  let v : Fin (2 * k) → Fin (2 * k) ⊕ Fin (2 * m) := Sum.inl
  let nextIdx : Fin (2 * k) → Fin (2 * k) :=
    fun i ↦ ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let e : Fin (2 * k) → Sym2 (Fin (2 * k) ⊕ Fin (2 * m)) :=
    fun i ↦ s(v i, v (nextIdx i))
  have hlink : ∀ i : Fin (2 * k), (nmClosedGraph k m).IsLink (e i) (v i) (v (nextIdx i)) := by
    intro i
    refine nmClosedGraph_isLink_sym2 ?_
    simp only [v, nextIdx, nmClosedSimpleGraph_adj_inl_inl, ne_eq, Fin.ext_iff]
    rcases Nat.lt_or_ge (i.val + 1) (2 * k) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hi : i.val + 1 = 2 * k := by omega
      rw [hi, Nat.mod_self]; omega
  have hcol : ∀ i : Fin (2 * k), nmClosedColoring k m ⟨e i, (hlink i).edge_mem⟩ =
      if Even i.val then EdgeColor.blue else EdgeColor.blue.flip := by
    intro i
    rw [nmClosedColoring_of_isLink (hlink i)]
    simp only [v, nextIdx, nmClosedPairColor_inl_inl, EdgeColor.flip_blue]
    by_cases hev : Even i.val
    · obtain ⟨r, hr⟩ := id hev
      have hlt : i.val + 1 < 2 * k := by omega
      have hdiv : i.val / 2 = ((i.val + 1) % (2 * k)) / 2 := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      simp [hev, hdiv]
    · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hev
      obtain ⟨r, hr⟩ := hodd
      rcases Nat.lt_or_ge (i.val + 1) (2 * k) with hlt | hge
      · have hdiv : i.val / 2 ≠ ((i.val + 1) % (2 * k)) / 2 := by
          rw [Nat.mod_eq_of_lt hlt]; omega
        simp [hev, hdiv]
      · have hi : i.val + 1 = 2 * k := by omega
        have hdiv : i.val / 2 ≠ ((i.val + 1) % (2 * k)) / 2 := by
          rw [hi, Nat.mod_self]; omega
        simp [hev, hdiv]
  obtain ⟨C, hC, _, hvset, _, _⟩ :=
    exists_isAlternatingCycle_of_fin hn_even hn_ge .blue v Sum.inl_injective e hlink hcol
  exact ⟨_, C, hC, hvset⟩

private lemma exists_right_alternatingCycle_nmClosedGraph {k m : ℕ} (hm : 2 ≤ m) :
    ∃ (z : Fin (2 * k) ⊕ Fin (2 * m)) (C : (nmClosedGraph k m).Walk z z),
      C.IsAlternatingCycle (nmClosedColoring k m) ∧ C.vertexSet = Set.range Sum.inr := by
  have hn_even : Even (2 * m) := ⟨m, by omega⟩
  have hn_ge : 2 ≤ 2 * m := by omega
  let v : Fin (2 * m) → Fin (2 * k) ⊕ Fin (2 * m) := Sum.inr
  let nextIdx : Fin (2 * m) → Fin (2 * m) :=
    fun i ↦ ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let e : Fin (2 * m) → Sym2 (Fin (2 * k) ⊕ Fin (2 * m)) :=
    fun i ↦ s(v i, v (nextIdx i))
  have hlink : ∀ i : Fin (2 * m), (nmClosedGraph k m).IsLink (e i) (v i) (v (nextIdx i)) := by
    intro i
    refine nmClosedGraph_isLink_sym2 ?_
    simp only [v, nextIdx, nmClosedSimpleGraph_adj_inr_inr, ne_eq, Fin.ext_iff]
    rcases Nat.lt_or_ge (i.val + 1) (2 * m) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hi : i.val + 1 = 2 * m := by omega
      rw [hi, Nat.mod_self]; omega
  have hcol : ∀ i : Fin (2 * m), nmClosedColoring k m ⟨e i, (hlink i).edge_mem⟩ =
      if Even i.val then EdgeColor.blue else EdgeColor.blue.flip := by
    intro i
    rw [nmClosedColoring_of_isLink (hlink i)]
    simp only [v, nextIdx, nmClosedPairColor_inr_inr, EdgeColor.flip_blue]
    by_cases hev : Even i.val
    · obtain ⟨r, hr⟩ := id hev
      have hlt : i.val + 1 < 2 * m := by omega
      have hdiv : i.val / 2 = ((i.val + 1) % (2 * m)) / 2 := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      simp [hev, hdiv]
    · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hev
      obtain ⟨r, hr⟩ := hodd
      rcases Nat.lt_or_ge (i.val + 1) (2 * m) with hlt | hge
      · have hdiv : i.val / 2 ≠ ((i.val + 1) % (2 * m)) / 2 := by
          rw [Nat.mod_eq_of_lt hlt]; omega
        simp [hev, hdiv]
      · have hi : i.val + 1 = 2 * m := by omega
        have hdiv : i.val / 2 ≠ ((i.val + 1) % (2 * m)) / 2 := by
          rw [hi, Nat.mod_self]; omega
        simp [hev, hdiv]
  obtain ⟨C, hC, _, hvset, _, _⟩ :=
    exists_isAlternatingCycle_of_fin hn_even hn_ge .blue v Sum.inr_injective e hlink hcol
  exact ⟨_, C, hC, hvset⟩

/-- For all `k, m ≥ 2`, `(nmClosedGraph k m, nmClosedColoring k m)` admits an alternating cycle
factor consisting of an alternating `2k`-cycle on the left clique and an alternating `2m`-cycle on
the right clique. -/
theorem hasAlternatingCycleFactor_nmClosedGraph {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (nmClosedGraph k m).HasAlternatingCycleFactor (nmClosedColoring k m) := by
  rw [hasAlternatingCycleFactor_def]
  obtain ⟨zL, CL, hCL, hvL⟩ := exists_left_alternatingCycle_nmClosedGraph (m := m) hk
  obtain ⟨zR, CR, hCR, hvR⟩ := exists_right_alternatingCycle_nmClosedGraph (k := k) hm
  let z : Fin 2 → Fin (2 * k) ⊕ Fin (2 * m) := fun i ↦ if i = 0 then zL else zR
  let C : ∀ i : Fin 2, (nmClosedGraph k m).Walk (z i) (z i) := fun i ↦
    if h : i = 0 then
      CL.copy (by simp [z, h]) (by simp [z, h])
    else
      CR.copy (by simp [z, h]) (by simp [z, h])
  refine ⟨2, z, C, (isAlternatingCycleFactor_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · simpa [C] using hCL
    · simpa [C] using hCR
  · have hdisj : Disjoint (Set.range (Sum.inl : Fin (2 * k) → Fin (2 * k) ⊕ Fin (2 * m)))
        (Set.range Sum.inr) :=
      Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [C, hvL, hvR] using hdisj
    · simpa [C, hvL, hvR] using hdisj.symm
    · exact (hij rfl).elim
  · have hv0 : (C 0).vertexSet = Set.range Sum.inl := by simpa [C] using hvL
    have hv1 : (C 1).vertexSet = Set.range Sum.inr := by simpa [C] using hvR
    ext u
    simp only [Set.mem_iUnion, Fin.exists_fin_two, hv0, hv1]
    cases u <;> simp [nmClosedGraph]

private def finPartner {n : ℕ} (a : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (a.val / 2) + (1 - a.val % 2), by omega⟩

private lemma finPartner_ne {n : ℕ} (a : Fin (2 * n)) : finPartner a ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finPartner] at hv
  omega

private lemma finPartner_div_two {n : ℕ} (a : Fin (2 * n)) :
    (finPartner a).val / 2 = a.val / 2 := by
  simp only [finPartner]
  omega

private lemma finPartner_lt_two {n : ℕ} {a : Fin (2 * n)} (ha : a.val < 2) :
    (finPartner a).val < 2 := by
  simp only [finPartner]
  omega

private lemma two_le_finPartner {n : ℕ} {a : Fin (2 * n)} (ha : 2 ≤ a.val) :
    2 ≤ (finPartner a).val := by
  simp only [finPartner]
  omega

private lemma nmClosedPairColor_inl_red_of_lt_two {k m : ℕ} {u v : Fin (2 * k)}
    (hu : u.val < 2) (hv : 2 ≤ v.val) :
    nmClosedPairColor k m (.inl u) (.inl v) = .red := by
  simp only [nmClosedPairColor_inl_inl, ite_eq_right_iff]
  intro hdiv
  omega

private lemma nmClosedPairColor_inl_red_of_two_le {k m : ℕ} {u v : Fin (2 * k)}
    (hu : 2 ≤ u.val) (hv : v.val < 2) :
    nmClosedPairColor k m (.inl u) (.inl v) = .red := by
  rw [nmClosedPairColor_symm]
  exact nmClosedPairColor_inl_red_of_lt_two hv hu

private lemma nmClosedPairColor_inr_red_of_lt_two {k m : ℕ} {u v : Fin (2 * m)}
    (hu : u.val < 2) (hv : 2 ≤ v.val) :
    nmClosedPairColor k m (.inr u) (.inr v) = .red := by
  simp only [nmClosedPairColor_inr_inr, ite_eq_right_iff]
  intro hdiv
  omega

private lemma nmClosed_step {k m : ℕ} {u v w : Fin (2 * k) ⊕ Fin (2 * m)}
    {p : (nmClosedGraph k m).Walk v w} {γ₀ γ₁ γ₂ : EdgeColor}
    (hadj : (nmClosedSimpleGraph k m).Adj u v) (hu : u ∉ p.support)
    (hc : nmClosedPairColor k m u v = γ₀)
    (hp : IsAltPathWithColors (nmClosedColoring k m) p γ₁ γ₂) (hflip : γ₀ ≠ γ₁) :
    IsAltPathWithColors (nmClosedColoring k m)
      (Walk.cons s(u, v) (nmClosedGraph_isLink_sym2 hadj) p) γ₀ γ₂ :=
  altPath_cons (nmClosedGraph_isLink_sym2 hadj) hu
    ((nmClosedColoring_of_isLink (nmClosedGraph_isLink_sym2 hadj)).trans hc) hp hflip

private lemma nmClosed_single {k m : ℕ} {u v : Fin (2 * k) ⊕ Fin (2 * m)} {γ : EdgeColor}
    (hadj : (nmClosedSimpleGraph k m).Adj u v) (hc : nmClosedPairColor k m u v = γ) :
    IsAltPathWithColors (nmClosedColoring k m)
      (Walk.cons s(u, v) (nmClosedGraph_isLink_sym2 hadj) .nil) γ γ :=
  altPath_single (nmClosedGraph_isLink_sym2 hadj) hadj.ne
    ((nmClosedColoring_of_isLink (nmClosedGraph_isLink_sym2 hadj)).trans hc)

private lemma exists_cross_alternatingPaths_nmClosedGraph {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (a : Fin (2 * k)) (b : Fin (2 * m)) :
    ∃ (p q : (nmClosedGraph k m).Walk (.inl a) (.inr b)),
      p.IsAlternatingPath (nmClosedColoring k m) ∧
      q.IsAlternatingPath (nmClosedColoring k m) ∧
      ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
        p.firstColor (nmClosedColoring k m) hp ≠ q.firstColor (nmClosedColoring k m) hq ∧
        p.lastColor (nmClosedColoring k m) hp ≠ q.lastColor (nmClosedColoring k m) hq := by
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩
  let i₁ : Fin (2 * k) := ⟨1, by omega⟩
  let j₀ : Fin (2 * m) := ⟨0, by omega⟩
  let j₁ : Fin (2 * m) := ⟨1, by omega⟩
  have hi₀_lt : i₀.val < 2 := by simp [i₀]
  have hi₁_lt : i₁.val < 2 := by simp [i₁]
  have hj₀_lt : j₀.val < 2 := by simp [j₀]
  have hj₁_lt : j₁.val < 2 := by simp [j₁]
  have ha_ne : a ≠ finPartner a := (finPartner_ne a).symm
  have hb_ne : finPartner b ≠ b := finPartner_ne b
  have ha_div : a.val / 2 = (finPartner a).val / 2 := (finPartner_div_two a).symm
  have hb_div : (finPartner b).val / 2 = b.val / 2 := finPartner_div_two b
  rcases Nat.lt_or_ge a.val 2 with ha | ha <;> rcases Nat.lt_or_ge b.val 2 with hb | hb
  · -- Case 1: `a.val < 2` and `b.val < 2`
    have ha' : (finPartner a).val < 2 := finPartner_lt_two ha
    have hb' : (finPartner b).val < 2 := finPartner_lt_two hb
    have hp := nmClosed_single (k := k) (m := m) (u := .inl a) (v := .inr b) (γ := .red)
      (by simp [ha, hb]) (by simp)
    have hq₁ := nmClosed_single (k := k) (m := m) (u := .inr (finPartner b)) (v := .inr b)
      (γ := .blue) (by simp [hb_ne]) (by simp [hb_div])
    have hq₂ := nmClosed_step (u := .inl (finPartner a)) (γ₀ := .red)
      (by simp [ha', hb']) (by simp) (by simp) hq₁ (by decide)
    have hq := nmClosed_step (u := .inl a) (γ₀ := .blue)
      (by simp [ha_ne]) (by simp [ha_ne]) (by simp [ha_div]) hq₂ (by decide)
    exact colorConnectedPair_of_paths hp hq (by decide) (by decide)
  · -- Case 2: `a.val < 2` and `2 ≤ b.val`
    have ha' : (finPartner a).val < 2 := finPartner_lt_two ha
    have hb' : 2 ≤ (finPartner b).val := two_le_finPartner hb
    have hj₁_ne_b : j₁ ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [j₁] at this; omega
    have hj₀_ne_b : j₀ ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [j₀] at this; omega
    have hj₁_ne_b' : j₁ ≠ finPartner b := fun h ↦ by
      have := congrArg Fin.val h; simp [j₁] at this; omega
    have hj₀_ne_b' : j₀ ≠ finPartner b := fun h ↦ by
      have := congrArg Fin.val h; simp [j₀] at this; omega
    have hp₁ := nmClosed_single (k := k) (m := m) (u := .inr j₁) (v := .inr b) (γ := .red)
      (by simp [hj₁_ne_b]) (nmClosedPairColor_inr_red_of_lt_two hj₁_lt hb)
    have hp₂ := nmClosed_step (u := .inr j₀) (γ₀ := .blue)
      (by simp [j₀, j₁]) (by simp [j₀, j₁, hj₀_ne_b])
      (by simp [j₀, j₁]) hp₁ (by decide)
    have hp₃ := nmClosed_step (u := .inl (finPartner a)) (γ₀ := .red)
      (by simp [j₀, ha']) (by simp) (by simp) hp₂ (by decide)
    have hp := nmClosed_step (u := .inl a) (γ₀ := .blue)
      (by simp [ha_ne]) (by simp [ha_ne])
      (by simp [ha_div]) hp₃ (by decide)
    have hq₁ := nmClosed_single (k := k) (m := m) (u := .inr (finPartner b)) (v := .inr b)
      (γ := .blue) (by simp [hb_ne]) (by simp [hb_div])
    have hq₂ := nmClosed_step (u := .inr j₁) (γ₀ := .red)
      (by simp [hj₁_ne_b']) (by simp [hj₁_ne_b', hj₁_ne_b])
      (nmClosedPairColor_inr_red_of_lt_two hj₁_lt hb') hq₁ (by decide)
    have hq₃ := nmClosed_step (u := .inr j₀) (γ₀ := .blue)
      (by simp [j₀, j₁]) (by simp [j₀, j₁, hj₀_ne_b', hj₀_ne_b])
      (by simp [j₀, j₁]) hq₂ (by decide)
    have hq := nmClosed_step (u := .inl a) (γ₀ := .red)
      (by simp [j₀, ha]) (by simp) (by simp) hq₃ (by decide)
    exact colorConnectedPair_of_paths hp hq (by decide) (by decide)
  · -- Case 3: `2 ≤ a.val` and `b.val < 2`
    have ha' : 2 ≤ (finPartner a).val := two_le_finPartner ha
    have hb' : (finPartner b).val < 2 := finPartner_lt_two hb
    have ha_ne_i₀ : a ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
    have ha_ne_i₁ : a ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
    have ha'_ne_i₀ : finPartner a ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val h; simp [i₀] at this; omega
    have ha'_ne_i₁ : finPartner a ≠ i₁ := fun h ↦ by
      have := congrArg Fin.val h; simp [i₁] at this; omega
    have hp₁ := nmClosed_single (k := k) (m := m) (u := .inl i₁) (v := .inr b) (γ := .red)
      (by simp [i₁, hb]) (by simp)
    have hp₂ := nmClosed_step (u := .inl i₀) (γ₀ := .blue)
      (by simp [i₀, i₁]) (by simp [i₀, i₁])
      (by simp [i₀, i₁]) hp₁ (by decide)
    have hp₃ := nmClosed_step (u := .inl (finPartner a)) (γ₀ := .red)
      (by simp [ha'_ne_i₀]) (by simp [ha'_ne_i₀, ha'_ne_i₁])
      (nmClosedPairColor_inl_red_of_two_le ha' hi₀_lt) hp₂ (by decide)
    have hp := nmClosed_step (u := .inl a) (γ₀ := .blue)
      (by simp [ha_ne]) (by simp [ha_ne, ha_ne_i₀, ha_ne_i₁])
      (by simp [ha_div]) hp₃ (by decide)
    have hq₁ := nmClosed_single (k := k) (m := m) (u := .inr (finPartner b)) (v := .inr b)
      (γ := .blue) (by simp [hb_ne]) (by simp [hb_div])
    have hq₂ := nmClosed_step (u := .inl i₁) (γ₀ := .red)
      (by simp [i₁, hb']) (by simp) (by simp) hq₁ (by decide)
    have hq₃ := nmClosed_step (u := .inl i₀) (γ₀ := .blue)
      (by simp [i₀, i₁]) (by simp [i₀, i₁])
      (by simp [i₀, i₁]) hq₂ (by decide)
    have hq := nmClosed_step (u := .inl a) (γ₀ := .red)
      (by simp [ha_ne_i₀]) (by simp [ha_ne_i₀, ha_ne_i₁])
      (nmClosedPairColor_inl_red_of_two_le ha hi₀_lt) hq₃ (by decide)
    exact colorConnectedPair_of_paths hp hq (by decide) (by decide)
  · -- Case 4: `2 ≤ a.val` and `2 ≤ b.val`
    have ha' : 2 ≤ (finPartner a).val := two_le_finPartner ha
    have hb' : 2 ≤ (finPartner b).val := two_le_finPartner hb
    have ha_ne_i₀ : a ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
    have ha_ne_i₁ : a ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
    have ha'_ne_i₀ : finPartner a ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val h; simp [i₀] at this; omega
    have ha'_ne_i₁ : finPartner a ≠ i₁ := fun h ↦ by
      have := congrArg Fin.val h; simp [i₁] at this; omega
    have hj₁_ne_b : j₁ ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [j₁] at this; omega
    have hj₀_ne_b : j₀ ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [j₀] at this; omega
    have hj₁_ne_b' : j₁ ≠ finPartner b := fun h ↦ by
      have := congrArg Fin.val h; simp [j₁] at this; omega
    have hj₀_ne_b' : j₀ ≠ finPartner b := fun h ↦ by
      have := congrArg Fin.val h; simp [j₀] at this; omega
    have hp₁ := nmClosed_single (k := k) (m := m) (u := .inr j₁) (v := .inr b) (γ := .red)
      (by simp [hj₁_ne_b]) (nmClosedPairColor_inr_red_of_lt_two hj₁_lt hb)
    have hp₂ := nmClosed_step (u := .inr j₀) (γ₀ := .blue)
      (by simp [j₀, j₁]) (by simp [j₀, j₁, hj₀_ne_b])
      (by simp [j₀, j₁]) hp₁ (by decide)
    have hp₃ := nmClosed_step (u := .inl i₁) (γ₀ := .red)
      (by simp [i₁, j₀]) (by simp) (by simp) hp₂ (by decide)
    have hp₄ := nmClosed_step (u := .inl i₀) (γ₀ := .blue)
      (by simp [i₀, i₁]) (by simp [i₀, i₁])
      (by simp [i₀, i₁]) hp₃ (by decide)
    have hp₅ := nmClosed_step (u := .inl (finPartner a)) (γ₀ := .red)
      (by simp [ha'_ne_i₀]) (by simp [ha'_ne_i₀, ha'_ne_i₁])
      (nmClosedPairColor_inl_red_of_two_le ha' hi₀_lt) hp₄ (by decide)
    have hp := nmClosed_step (u := .inl a) (γ₀ := .blue)
      (by simp [ha_ne]) (by simp [ha_ne, ha_ne_i₀, ha_ne_i₁])
      (by simp [ha_div]) hp₅ (by decide)
    have hq₁ := nmClosed_single (k := k) (m := m) (u := .inr (finPartner b)) (v := .inr b)
      (γ := .blue) (by simp [hb_ne]) (by simp [hb_div])
    have hq₂ := nmClosed_step (u := .inr j₁) (γ₀ := .red)
      (by simp [hj₁_ne_b']) (by simp [hj₁_ne_b', hj₁_ne_b])
      (nmClosedPairColor_inr_red_of_lt_two hj₁_lt hb') hq₁ (by decide)
    have hq₃ := nmClosed_step (u := .inr j₀) (γ₀ := .blue)
      (by simp [j₀, j₁]) (by simp [j₀, j₁, hj₀_ne_b', hj₀_ne_b])
      (by simp [j₀, j₁]) hq₂ (by decide)
    have hq₄ := nmClosed_step (u := .inl i₁) (γ₀ := .red)
      (by simp [i₁, j₀]) (by simp) (by simp) hq₃ (by decide)
    have hq₅ := nmClosed_step (u := .inl i₀) (γ₀ := .blue)
      (by simp [i₀, i₁]) (by simp [i₀, i₁])
      (by simp [i₀, i₁]) hq₄ (by decide)
    have hq := nmClosed_step (u := .inl a) (γ₀ := .red)
      (by simp [ha_ne_i₀]) (by simp [ha_ne_i₀, ha_ne_i₁])
      (nmClosedPairColor_inl_red_of_two_le ha hi₀_lt) hq₅ (by decide)
    exact colorConnectedPair_of_paths hp hq (by decide) (by decide)

/-- For all `k, m ≥ 2`, `(nmClosedGraph k m, nmClosedColoring k m)` is color-connected. -/
theorem isColorConnected_nmClosedGraph {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    IsColorConnected (nmClosedGraph k m) (nmClosedColoring k m) := by
  rw [isColorConnected_iff]
  refine ⟨⟨.inl ⟨0, by omega⟩, by simp [nmClosedGraph_def]⟩, fun u _ v _ huv ↦ ?_⟩
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      obtain ⟨_, CL, hCL, hvL⟩ := exists_left_alternatingCycle_nmClosedGraph (m := m) hk
      exact exists_alternatingPaths_of_mem_cycle hCL
        (hvL ▸ Set.mem_range_self a) (hvL ▸ Set.mem_range_self b) huv
    | inr b =>
      exact exists_cross_alternatingPaths_nmClosedGraph hk hm a b
  | inr a =>
    cases v with
    | inl b =>
      exact colorConnectedPair_symm (exists_cross_alternatingPaths_nmClosedGraph hk hm b a)
    | inr b =>
      obtain ⟨_, CR, hCR, hvR⟩ := exists_right_alternatingCycle_nmClosedGraph (k := k) hm
      exact exists_alternatingPaths_of_mem_cycle hCR
        (hvR ▸ Set.mem_range_self a) (hvR ▸ Set.mem_range_self b) huv

private lemma eq_inl_one_of_isLink_blue_inl_zero {k m : ℕ} (hk : 2 ≤ k)
    {e : Sym2 (Fin (2 * k) ⊕ Fin (2 * m))} {w : Fin (2 * k) ⊕ Fin (2 * m)}
    (hl : (nmClosedGraph k m).IsLink e (.inl ⟨0, by omega⟩) w)
    (hcol : nmClosedColoring k m ⟨e, hl.edge_mem⟩ = .blue) :
    w = .inl ⟨1, by omega⟩ := by
  rw [nmClosedColoring_of_isLink hl] at hcol
  have hadj : (nmClosedSimpleGraph k m).Adj (.inl ⟨0, by omega⟩) w :=
    (nmClosedGraph_adj_iff _ _).mp hl.adj
  cases w with
  | inr _ => simp at hcol
  | inl b =>
    simp at hcol
    simp only [nmClosedSimpleGraph_adj_inl_inl, ne_eq, Fin.ext_iff] at hadj
    exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))

private lemma exists_firstColor_blue {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {z₀ : α} {C₀ : G.Walk z₀ z₀} (hC₀ : C₀.IsAlternatingCycle c) :
    ∃ (z : α) (C : G.Walk z z), ∃ hC : C.IsAlternatingCycle c,
      C.vertexSet = C₀.vertexSet ∧ C.firstColor c hC.isCycle.not_nil = .blue := by
  rcases EdgeColor.eq_blue_or_eq_red (C₀.firstColor c hC₀.isCycle.not_nil) with hb | hr
  · exact ⟨z₀, C₀, hC₀, rfl, hb⟩
  · obtain ⟨C₁, hC₁, _, hV₁, _, hE₁⟩ := hC₀.exists_rotate 1
    refine ⟨_, C₁, hC₁, hV₁, ?_⟩
    have hc0 := C₁.color_cycEdge hC₁ 0
    have hc1 := C₀.color_cycEdge hC₀ 1
    have hsub :
        (⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
            (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
        ⟨C₀.cycEdge hC₀.isCycle.not_nil 1,
            (C₀.isLink_cycEdge hC₀.isCycle.not_nil 1).edge_mem⟩ :=
      Subtype.ext (by simpa using hE₁ 0)
    have hfc : C₁.firstColor c hC₁.isCycle.not_nil =
        c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
          (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ := by
      simpa using hc0.symm
    rw [hfc, hsub, hc1]
    have hodd : ¬ Even (1 : ℤ) := by decide
    simp [hodd, hr]

/-- For all `k, m ≥ 2`, `(nmClosedGraph k m, nmClosedColoring k m)` has no alternating Hamiltonian
cycle. -/
theorem not_hasAlternatingHamiltonianCycle_nmClosedGraph {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ¬ (nmClosedGraph k m).HasAlternatingHamiltonianCycle (nmClosedColoring k m) := by
  rw [hasAlternatingHamiltonianCycle_def]
  rintro ⟨z₀, C₀, hHC₀⟩
  rw [Walk.isAlternatingHamiltonianCycle_def] at hHC₀
  obtain ⟨hC₀, hV₀⟩ := hHC₀
  obtain ⟨z, C, hC, hV₁, hfc⟩ := exists_firstColor_blue hC₀
  have hV : C.vertexSet = Set.univ := hV₁.trans hV₀
  let n : ℕ := C.length
  have hn : n = 2 * k + 2 * m := by
    have hnc := hC.ncard_vertexSet
    rw [hV] at hnc
    exact hnc.symm.trans (ncard_vertexSet_nmClosedGraph k m)
  let x₀ : Fin (2 * k) ⊕ Fin (2 * m) := .inl ⟨0, by omega⟩
  let x₁ : Fin (2 * k) ⊕ Fin (2 * m) := .inl ⟨1, by omega⟩
  have hx₀_mem : x₀ ∈ Set.range C.cycVert := by
    rw [C.range_cycVert_eq_vertexSet, hV]; exact Set.mem_univ _
  obtain ⟨i₀, hi₀⟩ := hx₀_mem
  have hex_s : ∃ s : ℤ,
      (C.cycVert s = x₀ ∧ C.cycVert (s + (n - 1 : ℕ)) = x₁) ∨
      (C.cycVert s = x₁ ∧ C.cycVert (s + (n - 1 : ℕ)) = x₀) := by
    rcases Int.even_or_odd i₀ with hev | hodd
    · have hl := C.isLink_cycEdge hC.isCycle.not_nil i₀
      have hc := C.color_cycEdge hC i₀
      simp only [hev, ↓reduceIte, hfc] at hc
      rw [hi₀] at hl
      have hx₁_eq := eq_inl_one_of_isLink_blue_inl_zero hk hl hc
      refine ⟨i₀ + 1, Or.inr ⟨hx₁_eq, ?_⟩⟩
      have heq : i₀ + 1 + ((n - 1 : ℕ) : ℤ) = i₀ + (n : ℤ) := by omega
      rw [heq, C.cycVert_periodic, hi₀]
    · have hev' : Even (i₀ - 1) := by
        obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
      have hl := C.isLink_cycEdge hC.isCycle.not_nil (i₀ - 1)
      have hc := C.color_cycEdge hC (i₀ - 1)
      simp only [hev', ↓reduceIte, hfc] at hc
      have hidx : i₀ - 1 + 1 = i₀ := by omega
      rw [hidx, hi₀] at hl
      have hx₁_eq := eq_inl_one_of_isLink_blue_inl_zero hk hl.symm hc
      refine ⟨i₀, Or.inl ⟨hi₀, ?_⟩⟩
      have heq : i₀ + ((n - 1 : ℕ) : ℤ) = (i₀ - 1) + (n : ℤ) := by omega
      rw [heq, C.cycVert_periodic, hx₁_eq]
  obtain ⟨s, hs⟩ := hex_s
  let g : ℕ → Fin (2 * k) ⊕ Fin (2 * m) := fun t ↦ C.cycVert (s + (t : ℤ))
  have hg_inj : ∀ a b : ℕ, a < n → b < n → g a = g b → a = b :=
    fun a b ha hb hab ↦ C.cycVert_add_nat_inj hC.isCycle s ha hb hab
  have hg_not_gate : ∀ t : ℕ, 1 ≤ t → t ≤ n - 2 → g t ≠ x₀ ∧ g t ≠ x₁ := by
    intro t ht1 ht2
    have hne0 : g t ≠ g 0 := fun h ↦ by
      have := hg_inj t 0 (by omega) (by omega) h; omega
    have hnen : g t ≠ g (n - 1) := fun h ↦ by
      have := hg_inj t (n - 1) (by omega) (by omega) h; omega
    have hg0 : g 0 = C.cycVert s := by simp [g]
    rcases hs with ⟨hs0, hsn⟩ | ⟨hs0, hsn⟩
    · exact ⟨by rwa [hg0, hs0] at hne0, by rwa [show g (n - 1) = x₁ from hsn] at hnen⟩
    · exact ⟨by rwa [show g (n - 1) = x₀ from hsn] at hnen, by rwa [hg0, hs0] at hne0⟩
  have hg_side : ∀ t : ℕ, 1 ≤ t → t ≤ n - 2 → (g t).isLeft = (g 1).isLeft := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ t' ih =>
      by_cases ht'0 : t' = 0
      · subst ht'0; rfl
      · have hprev := ih (by omega) (by omega)
        have hl := C.isLink_cycEdge hC.isCycle.not_nil (s + (t' : ℤ))
        have hadj : (nmClosedSimpleGraph k m).Adj (g t') (g (t' + 1)) := by
          have heq : s + (t' : ℤ) + 1 = s + ((t' + 1 : ℕ) : ℤ) := by omega
          rw [heq] at hl
          exact (nmClosedGraph_adj_iff _ _).mp hl.adj
        obtain ⟨hn0, hn1⟩ := hg_not_gate t' (by omega) (by omega)
        obtain ⟨hn0', hn1'⟩ := hg_not_gate (t' + 1) (by omega) ht2
        have hstep : (g (t' + 1)).isLeft = (g t').isLeft := by
          cases hgt : g t' with
          | inl a =>
            cases hgt' : g (t' + 1) with
            | inl _ => rfl
            | inr b =>
              rw [hgt, hgt', nmClosedSimpleGraph_adj_inl_inr] at hadj
              have ha2 : 2 ≤ a.val := by
                by_contra hlt
                rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1
                · exact hn0 (hgt.trans (congrArg Sum.inl (Fin.ext ha0)))
                · exact hn1 (hgt.trans (congrArg Sum.inl (Fin.ext ha1)))
              omega
          | inr b =>
            cases hgt' : g (t' + 1) with
            | inr _ => rfl
            | inl a =>
              rw [hgt, hgt', nmClosedSimpleGraph_adj_inr_inl] at hadj
              have ha2 : 2 ≤ a.val := by
                by_contra hlt
                rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1
                · exact hn0' (hgt'.trans (congrArg Sum.inl (Fin.ext ha0)))
                · exact hn1' (hgt'.trans (congrArg Sum.inl (Fin.ext ha1)))
              omega
        exact hstep.trans hprev
  have hex_idx : ∀ w : Fin (2 * k) ⊕ Fin (2 * m), w ≠ x₀ → w ≠ x₁ →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ n - 2 ∧ g t = w := by
    intro w hw0 hw1
    have hw_mem : w ∈ Set.range C.cycVert := by
      rw [C.range_cycVert_eq_vertexSet, hV]; exact Set.mem_univ _
    obtain ⟨j, rfl⟩ := hw_mem
    let t : ℕ := ((j - s) % (n : ℤ)).toNat
    have ht_nn : 0 ≤ (j - s) % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have ht_lt : t < n := by
      have := Int.emod_lt_of_pos (j - s) (show (0 : ℤ) < n by omega); omega
    have ht_eq : (t : ℤ) = (j - s) % (n : ℤ) := Int.toNat_of_nonneg ht_nn
    have hgt : g t = C.cycVert j := by
      simp only [g]
      have hmod : (s + (t : ℤ)) % (n : ℤ) = j % (n : ℤ) := by
        rw [ht_eq, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
        congr 1; omega
      rw [← C.cycVert_emod (s + t), ← C.cycVert_emod j, hmod]
    have ht_ne0 : t ≠ 0 := by
      intro h0
      rw [← hgt, h0] at hw0 hw1
      simp only [g, Nat.cast_zero, add_zero] at hw0 hw1
      rcases hs with ⟨hs0, _⟩ | ⟨hs0, _⟩
      · exact hw0 hs0
      · exact hw1 hs0
    have ht_nen : t ≠ n - 1 := by
      intro hlast
      rw [← hgt, hlast] at hw0 hw1
      rcases hs with ⟨_, hsn⟩ | ⟨_, hsn⟩
      · exact hw1 hsn
      · exact hw0 hsn
    exact ⟨t, by omega, by omega, hgt⟩
  obtain ⟨tL, htL1, htL2, hgtL⟩ := hex_idx (.inl ⟨2, by omega⟩)
    (by simp [x₀, Fin.ext_iff]) (by simp [x₁, Fin.ext_iff])
  obtain ⟨tR, htR1, htR2, hgtR⟩ := hex_idx (.inr ⟨2, by omega⟩)
    (by simp [x₀]) (by simp [x₁])
  have hL : (g 1).isLeft = true := by
    have := hg_side tL htL1 htL2
    rw [hgtL] at this
    exact this.symm
  have hR : (g 1).isLeft = false := by
    have := hg_side tR htR1 htR2
    rw [hgtR] at this
    exact this.symm
  exact Bool.false_ne_true (hR.symm.trans hL)

/-- Concrete `8`-vertex specialization (`k = 2`, `m = 2`) of `nmClosedGraph`: a simple,
`2`-`NM`-closed, color-connected `2`-edge-colored graph on `8` vertices with an alternating cycle
factor and no alternating Hamiltonian cycle. -/
theorem nmClosedGraph_two_two_counterexample :
    (nmClosedGraph 2 2).Simple ∧
    V(nmClosedGraph 2 2).ncard = 8 ∧
    IsTwoNMClosed (nmClosedGraph 2 2) (nmClosedColoring 2 2) ∧
    IsColorConnected (nmClosedGraph 2 2) (nmClosedColoring 2 2) ∧
    (nmClosedGraph 2 2).HasAlternatingCycleFactor (nmClosedColoring 2 2) ∧
    ¬ (nmClosedGraph 2 2).HasAlternatingHamiltonianCycle (nmClosedColoring 2 2) :=
  ⟨simple_nmClosedGraph 2 2,
   ncard_vertexSet_nmClosedGraph 2 2,
   isTwoNMClosed_nmClosedGraph 2 2,
   isColorConnected_nmClosedGraph le_rfl le_rfl,
   hasAlternatingCycleFactor_nmClosedGraph le_rfl le_rfl,
   not_hasAlternatingHamiltonianCycle_nmClosedGraph le_rfl le_rfl⟩

/-- Arbitrarily large finite simple `2`-`NM`-closed `2`-edge-colored graphs exist that are
color-connected and admit an alternating cycle factor, yet have no alternating Hamiltonian cycle. -/
theorem exists_infinite_nmClosed_counterexamples :
    ∀ N : ℕ, ∃ (V E : Type) (G : Graph V E) (c : G.TwoEdgeColoring),
      G.Simple ∧ Finite V(G) ∧ N ≤ V(G).ncard ∧
      IsTwoNMClosed G c ∧ IsColorConnected G c ∧
      G.HasAlternatingCycleFactor c ∧ ¬ G.HasAlternatingHamiltonianCycle c := by
  intro N
  let k : ℕ := max 2 N
  have hk : 2 ≤ k := le_max_left 2 N
  refine ⟨Fin (2 * k) ⊕ Fin (2 * 2), Sym2 (Fin (2 * k) ⊕ Fin (2 * 2)),
    nmClosedGraph k 2, nmClosedColoring k 2,
    simple_nmClosedGraph k 2, Set.toFinite _, ?_,
    isTwoNMClosed_nmClosedGraph k 2,
    isColorConnected_nmClosedGraph hk le_rfl,
    hasAlternatingCycleFactor_nmClosedGraph hk le_rfl,
    not_hasAlternatingHamiltonianCycle_nmClosedGraph hk le_rfl⟩
  rw [ncard_vertexSet_nmClosedGraph]
  have hN : N ≤ k := le_max_right 2 N
  omega

end NMClosedFamily

end Papers.arxiv_1810_04372
