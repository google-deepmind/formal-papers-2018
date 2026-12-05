module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_03749.SpanningTrees
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spanning Trees in Fans and Zigzag Graphs (§3, Part 1)

Formalization of the first half of Section 3 of Anton Petrunin's *"Counting trees in a graph"*
(`arXiv:1803.03749v1`, `trees.tex` lines 239–330), developed on canonical multigraph carriers
under standard Lean axioms:

- **Fans $\Theta_n$ and varied fans $\Theta'_n$**: construction of the $(n+1)$-vertex fan graph
  `fanGraph n` (`pics/veera.eps`) and its double-spoke variation `fanDoubleGraph n`
  (`pics/veera-skhema.eps`).
- **Deletion–contraction recurrences**: base counts `(fanGraph 1).spanningTreeCount = 1` and
  `(fanDoubleGraph 1).spanningTreeCount = 2`, together with the coupled recurrences
  `a_{n+1} = a'_n + a_n` and `a'_{n+1} = a_{n+1} + a'_n` derived by deleting and contracting the
  outermost spoke.
- **Fibonacci, three-term recurrence, and Binet formulas**: `(fanGraph n).spanningTreeCount =
  Nat.fib (2 * n)`, `(fanDoubleGraph n).spanningTreeCount = Nat.fib (2 * n + 1)`, the second-order
  linear recurrence `a_{n+2} + a_n = 3 * a_{n+1}`, and the explicit real Binet formula
  `a_n = (1 / √5) * (((3 + √5) / 2)^n - ((3 - √5) / 2)^n)`.
- **Section 3, Exercise 1 (Zigzag graphs $\Delta_n$)**: construction of the zigzag graph
  `zigzagGraph n` (`pics/a-extra.eps`) and its double-edge companion `zigzagDoubleGraph n`, proving
  the identical coupled recurrence and hence `(zigzagGraph n).spanningTreeCount =
  (fanGraph n).spanningTreeCount = Nat.fib (2 * n)`.
-/

public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_1803_03749

/-! ### 1. General Contraction & Deletion Helpers on Finite Multigraphs -/

section GraphHelpers

private lemma contractProj_singleton_eq_iff_of_isLink {α β : Type*} {G : Graph α β} {ρ : β}
    {w u : α} (hρ : G.IsLink ρ w u) {x : α} (hx : x ∈ V(G)) (y : α) :
    G.contractProj {ρ} x = G.contractProj {ρ} y ↔
      x = y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ e he p ih =>
      have hab : (a = w ∧ b = u) ∨ (a = u ∧ b = w) := by
        rw [Graph.restrict_isLink] at he
        obtain ⟨heρ, hlink⟩ := he
        rw [mem_singleton_iff] at heρ
        subst heρ
        exact hlink.eq_and_eq_or_eq_and_eq hρ
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih with rfl | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl h₁.symm
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl h₁.symm
  · rintro (hxy | ⟨hxw, hyu⟩ | ⟨hxu, hyw⟩)
    · subst hxy
      exact Graph.Reachable.refl hx
    · subst hxw
      subst hyu
      refine Graph.IsLink.reachable (e := ρ) ?_
      rw [Graph.restrict_isLink]
      exact ⟨mem_singleton ρ, hρ⟩
    · subst hxu
      subst hyw
      refine Graph.IsLink.reachable (e := ρ) ?_
      rw [Graph.restrict_isLink]
      exact ⟨mem_singleton ρ, hρ.symm⟩

private lemma contractProj_singleton_eq_iff_of_isLink_pair {α β₁ β₂ : Type*}
    {G₁ : Graph α β₁} {G₂ : Graph α β₂} {ρ₁ : β₁} {ρ₂ : β₂} {w u : α}
    (h₁ : G₁.IsLink ρ₁ w u) (h₂ : G₂.IsLink ρ₂ w u) {x : α} (hx₁ : x ∈ V(G₁))
    (hx₂ : x ∈ V(G₂)) (y : α) :
    G₁.contractProj {ρ₁} x = G₁.contractProj {ρ₁} y ↔
      G₂.contractProj {ρ₂} x = G₂.contractProj {ρ₂} y := by
  rw [contractProj_singleton_eq_iff_of_isLink h₁ hx₁ y,
    contractProj_singleton_eq_iff_of_isLink h₂ hx₂ y]

private noncomputable def deleteVertsVertexEquiv {α α' β : Type*}
    (G : Graph α β) (w : α) (ι : α' → α) (hinj : Function.Injective ι)
    (hrange : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι) :
    α' ≃ V(G.deleteVerts {w}) :=
  Equiv.ofBijective
    (fun v ↦ ⟨ι v, by
      rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
      exact (hrange (ι v)).mpr ⟨v, rfl⟩⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun z ↦ by
      have hz : z.1 ∈ V(G) ∧ z.1 ≠ w := by
        simpa [Graph.vertexSet_deleteVerts] using z.2
      obtain ⟨v, hv⟩ := (hrange z.1).mp hz
      exact ⟨v, Subtype.ext hv⟩⟩

@[simp] private lemma deleteVertsVertexEquiv_apply {α α' β : Type*}
    (G : Graph α β) (w : α) (ι : α' → α) (hinj : Function.Injective ι)
    (hrange : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι) (v : α') :
    (deleteVertsVertexEquiv G w ι hinj hrange v).1 = ι v := rfl

private noncomputable def contractEdgeVertexEquiv {α α' β : Type*}
    {G : Graph α β} {ρ : β} {w u : α} (hρ : G.IsLink ρ w u)
    (ι : α' → α) (hinj : Function.Injective ι)
    (hrange : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι)
    (hu_mem : u ∈ Set.range ι) :
    α' ≃ V(G.contractEdges {ρ}) :=
  Equiv.ofBijective
    (fun v ↦ ⟨G.contractProj {ρ} (ι v),
      Graph.contractProj_mem_vertexSet ((hrange (ι v)).mpr ⟨v, rfl⟩).1⟩)
    ⟨fun v₁ v₂ h ↦ by
      have hv₁ := (hrange (ι v₁)).mpr ⟨v₁, rfl⟩
      have hv₂ := (hrange (ι v₂)).mpr ⟨v₂, rfl⟩
      have hp : G.contractProj {ρ} (ι v₁) = G.contractProj {ρ} (ι v₂) :=
        congrArg Subtype.val h
      rcases (contractProj_singleton_eq_iff_of_isLink hρ hv₁.1 (ι v₂)).mp hp with
        heq | ⟨hw₁, _⟩ | ⟨_, hw₂⟩
      · exact hinj heq
      · exact (hv₁.2 hw₁).elim
      · exact (hv₂.2 hw₂).elim,
    fun z ↦ by
      obtain ⟨a, haV, haz⟩ := by
        simpa [Graph.vertexSet_contractEdges] using z.2
      by_cases haw : a = w
      · rw [haw] at haz
        obtain ⟨u', hu'⟩ := hu_mem
        refine ⟨u', Subtype.ext ?_⟩
        dsimp only
        rw [hu']
        have huw : G.contractProj {ρ} u = G.contractProj {ρ} w :=
          (contractProj_singleton_eq_iff_of_isLink hρ hρ.right_mem w).mpr
            (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact huw.trans haz
      · obtain ⟨v, hv⟩ := (hrange a).mp ⟨haV, haw⟩
        refine ⟨v, Subtype.ext ?_⟩
        dsimp only
        rw [hv, haz]⟩

@[simp] private lemma contractEdgeVertexEquiv_apply {α α' β : Type*}
    {G : Graph α β} {ρ : β} {w u : α} (hρ : G.IsLink ρ w u)
    (ι : α' → α) (hinj : Function.Injective ι)
    (hrange : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι)
    (hu_mem : u ∈ Set.range ι) (v : α') :
    (contractEdgeVertexEquiv hρ ι hinj hrange hu_mem v).1 = G.contractProj {ρ} (ι v) := rfl

private def univSetEquiv {γ : Type*} {S : Set γ} (hS : S = Set.univ) : γ ≃ S where
  toFun x := ⟨x, hS ▸ mem_univ x⟩
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] private lemma univSetEquiv_apply {γ : Type*} {S : Set γ} (hS : S = Set.univ) (x : γ) :
    (univSetEquiv hS x).1 = x := rfl

private def univIsoOfEquiv {α' β' α₀ β₀ : Type*} {G : Graph α' β'}
    (hVG : V(G) = Set.univ) (hEG : E(G) = Set.univ) {H : Graph α₀ β₀}
    (φV : α' ≃ V(H)) (φE : β' ≃ E(H))
    (hlink : ∀ (e : β') (x y : α'),
      H.IsLink (φE e).1 (φV x).1 (φV y).1 ↔ G.IsLink e x y) :
    G.Iso H where
  vertexEquiv :=
    { toFun := fun x ↦ φV x.1
      invFun := fun y ↦ ⟨φV.symm y, hVG ▸ mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (φV.symm_apply_apply x.1)
      right_inv := fun y ↦ φV.apply_symm_apply y }
  edgeEquiv :=
    { toFun := fun e ↦ φE e.1
      invFun := fun f ↦ ⟨φE.symm f, hEG ▸ mem_univ _⟩
      left_inv := fun e ↦ Subtype.ext (φE.symm_apply_apply e.1)
      right_inv := fun f ↦ φE.apply_symm_apply f }
  map_isLink_iff e x y := hlink e.1 x.1 y.1

private noncomputable def univDeleteEdgeIso {α β β' : Type*}
    {G : Graph α β'} (hVG : V(G) = Set.univ) (hEG : E(G) = Set.univ)
    {H : Graph α β} (hVH : V(H) = Set.univ)
    (ρ : β) (φE : β' → β) (hinj : Function.Injective φE)
    (hrange : ∀ e, e ∈ E(H) ∧ e ≠ ρ ↔ e ∈ Set.range φE)
    (hlink : ∀ (e : β') (x y : α), H.IsLink (φE e) x y ↔ G.IsLink e x y) :
    G.Iso (H.deleteEdges {ρ}) :=
  univIsoOfEquiv hVG hEG (univSetEquiv hVH)
    (Equiv.ofBijective
      (fun e ↦ ⟨φE e, by
        rw [Graph.edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff]
        exact (hrange (φE e)).mpr ⟨e, rfl⟩⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun f ↦ by
        have hf : f.1 ∈ E(H) ∧ f.1 ≠ ρ := by
          simpa [Graph.edgeSet_deleteEdges] using f.2
        obtain ⟨e, he⟩ := (hrange f.1).mp hf
        exact ⟨e, Subtype.ext he⟩⟩)
    (fun e x y ↦ by
      rw [Graph.deleteEdges_isLink, mem_singleton_iff]
      have hne : φE e ≠ ρ := ((hrange (φE e)).mpr ⟨e, rfl⟩).2
      exact ⟨fun h ↦ (hlink e x y).mp h.1, fun h ↦ ⟨(hlink e x y).mpr h, hne⟩⟩)

/-- Construct a canonical multigraph on `Set.univ` vertices and edges from an endpoint map
`ends : β → Sym2 α`. -/
@[expose] def sym2Graph {α β : Type*} (ends : β → Sym2 α) : Graph α β where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = ends e
  isLink_symm _ _ := { symm _ _ h := Sym2.eq_swap.trans h }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ Sym2.inductionOn (ends e) fun a b ↦ ⟨a, b, rfl⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

private noncomputable def doubleContractDeleteLoopIso {α β α' β' : Type*}
    (G : Graph α β) (H : Graph α (Unit ⊕ β))
    (hVG : V(G) = Set.univ) (hEG : E(G) = Set.univ) (hVH : V(H) = Set.univ) (hEH : E(H) = Set.univ)
    (G' : Graph α' β') (hVG' : V(G') = Set.univ) (hEG' : E(G') = Set.univ)
    {e₀ : β} {w u : α} (hρG : G.IsLink e₀ w u) (hρH : H.IsLink (Sum.inl ()) w u)
    (hlink_inr : ∀ (e : β) (x y : α), H.IsLink (Sum.inr e) x y ↔ G.IsLink e x y)
    (ι : α' → α) (hinj : Function.Injective ι)
    (hrangeV : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι)
    (hu_mem : u ∈ Set.range ι)
    (φE : β' → β) (hinjE : Function.Injective φE)
    (hrangeE : ∀ e, e ∈ E(G) ∧ e ≠ e₀ ↔ e ∈ Set.range φE)
    (hiso_base : G'.Iso (G.contractEdges {e₀}))
    (hisoV : ∀ v : α', (hiso_base.vertexEquiv ⟨v, hVG' ▸ mem_univ v⟩).1 =
      G.contractProj {e₀} (ι v))
    (hisoE : ∀ e : β', (hiso_base.edgeEquiv ⟨e, hEG' ▸ mem_univ e⟩).1 = φE e) :
    G'.Iso ((H.contractEdges {Sum.inl ()}).deleteEdges {Sum.inr e₀}) :=
  univIsoOfEquiv hVG' hEG'
    (contractEdgeVertexEquiv hρH ι hinj
      (fun x ↦ by
        have h := hrangeV x
        rwa [hVG, ← hVH] at h)
      hu_mem)
    (Equiv.ofBijective
      (fun e ↦ ⟨Sum.inr (φE e), by
        rw [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges, mem_sdiff, mem_sdiff,
          mem_singleton_iff, mem_singleton_iff]
        have h := (hrangeE (φE e)).mpr (Set.mem_range_self e)
        exact ⟨⟨hEH ▸ mem_univ _, by simp⟩, by simp [h.2]⟩⟩)
      ⟨fun _ _ h ↦ hinjE (Sum.inr.inj (congrArg Subtype.val h)), fun f ↦ by
        have hf : f.1 ∈ E(H) ∧ f.1 ≠ Sum.inl () ∧ f.1 ≠ Sum.inr e₀ := by
          simpa [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges, and_assoc] using f.2
        rcases f with ⟨val, _⟩
        cases val with
        | inl _ => exact (hf.2.1 rfl).elim
        | inr g =>
          have hg0 : g ≠ e₀ := fun h0 ↦ hf.2.2 (congrArg Sum.inr h0)
          obtain ⟨e, he⟩ := (hrangeE g).mp ⟨hEG ▸ mem_univ g, hg0⟩
          exact ⟨e, Subtype.ext (congrArg Sum.inr he)⟩⟩)
    (fun e x y ↦ by
      rw [Graph.deleteEdges_isLink, Graph.contractEdges_isLink, mem_singleton_iff]
      dsimp only [contractEdgeVertexEquiv, Equiv.ofBijective_apply]
      have hne0 : φE e ≠ e₀ := ((hrangeE (φE e)).mpr (Set.mem_range_self e)).2
      have hne_loop : (Sum.inr (φE e) : Unit ⊕ β) ≠ Sum.inr e₀ := by simp [hne0]
      have hiso := hiso_base.map_isLink_iff ⟨e, hEG' ▸ mem_univ e⟩ ⟨x, hVG' ▸ mem_univ x⟩
        ⟨y, hVG' ▸ mem_univ y⟩
      rw [Graph.contractEdges_isLink, mem_singleton_iff, hisoE, hisoV, hisoV] at hiso
      have heq_ex : (∃ a b, H.IsLink (Sum.inr (φE e)) a b ∧
          (Sum.inr (φE e) : Unit ⊕ β) ≠ Sum.inl () ∧
          H.contractProj {Sum.inl ()} a = H.contractProj {Sum.inl ()} (ι x) ∧
          H.contractProj {Sum.inl ()} b = H.contractProj {Sum.inl ()} (ι y)) ↔
          (∃ a b, G.IsLink (φE e) a b ∧ φE e ≠ e₀ ∧
            G.contractProj {e₀} a = G.contractProj {e₀} (ι x) ∧
            G.contractProj {e₀} b = G.contractProj {e₀} (ι y)) := by
        refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
        rw [hlink_inr,
          contractProj_singleton_eq_iff_of_isLink_pair hρH hρG (hVH ▸ mem_univ a)
            (hVG ▸ mem_univ a),
          contractProj_singleton_eq_iff_of_isLink_pair hρH hρG (hVH ▸ mem_univ b)
            (hVG ▸ mem_univ b)]
        simp [hne0]
      refine ⟨fun h ↦ hiso.mp (heq_ex.mp h.1), fun h ↦ ⟨heq_ex.mpr (hiso.mpr h), hne_loop⟩⟩)

private lemma not_isLoopAt_of_isLink_ne {α β : Type*} {G : Graph α β} {e : β} {w u : α}
    (hρ : G.IsLink e w u) (hwu : w ≠ u) (x : α) : ¬ G.IsLoopAt e x := fun hx ↦ by
  rcases hρ.eq_and_eq_or_eq_and_eq hx with ⟨hxw, hxu⟩ | ⟨hxw, hxu⟩ <;>
    exact hwu (hxw.trans hxu.symm)

private lemma two_le_ncard_deleteEdges_fin {n : ℕ} {β : Type*}
    (G : Graph (Fin (n + 2)) β) (hV : V(G) = Set.univ) (S : Set β) :
    2 ≤ V(G.deleteEdges S).ncard := by
  have hV' : V(G.deleteEdges S) = (Set.univ : Set (Fin (n + 2))) := hV
  rw [hV', Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private lemma isTree_of_edgeSet_empty {α β : Type*} {G : Graph α β} {v₀ : α}
    (hv₀ : v₀ ∈ V(G)) (hE : E(G) = ∅) (hsub : ∀ x ∈ V(G), ∀ y ∈ V(G), x = y) : G.IsTree := by
  rw [Graph.isTree_def]
  refine ⟨?_, Graph.isForest_def.mpr fun x c hc ↦ ?_⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨v₀, hv₀⟩, fun x y _ _ ↦ ?_⟩
    have hxy := hsub x ‹_› y ‹_›
    subst hxy
    exact Graph.Reachable.refl ‹_›
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ _ _ f hf _ =>
      have hfE : f ∈ E(G) := hf.edge_mem
      rw [hE] at hfE
      exact hfE

end GraphHelpers

/-! ### 2. Fans $\Theta_n$ and Varied Fans $\Theta'_n$ (`trees.tex` lines 241–271) -/

section FanDefinitions

/-- Endpoint pair of each edge in the fan graph $\Theta_n$ (`pics/veera.eps`):
- `Sum.inl i` (`i : Fin n`): spoke linking hub `0` to rim vertex `i + 1`.
- `Sum.inr j` (`j : Fin (n - 1)`): rim edge linking `j + 1` to `j + 2`. -/
@[expose] def fanEnds (n : ℕ) : Fin n ⊕ Fin (n - 1) → Sym2 (Fin (n + 1))
  | Sum.inl i => s(0, ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  | Sum.inr j => s(⟨j.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩)

/-- The fan multigraph $\Theta_n$ on `n + 1` vertices (`0` as hub, `1, …, n` along the rim),
with `n` spokes and `n - 1` rim edges (`trees.tex`, line 242; `pics/veera.eps`). -/
@[expose] def fanGraph (n : ℕ) : Graph (Fin (n + 1)) (Fin n ⊕ Fin (n - 1)) :=
  sym2Graph (fanEnds n)

/-- Endpoint pair of each edge in the varied fan $\Theta'_n$ (`pics/veera-skhema.eps`):
`Sum.inl ()` is an extra parallel spoke linking hub `0` to rim vertex `1`, and `Sum.inr e` has
the same endpoints as `e` in `fanGraph n`. -/
@[expose] def fanDoubleEnds (n : ℕ) : Unit ⊕ (Fin n ⊕ Fin (n - 1)) → Sym2 (Fin (n + 1))
  | Sum.inl _ => s(0, (1 : Fin (n + 1)))
  | Sum.inr e => fanEnds n e

/-- The varied fan multigraph $\Theta'_n$ obtained from $\Theta_n$ by adding a second parallel
spoke between hub `0` and rim vertex `1` (`trees.tex`, line 256; `pics/veera-skhema.eps`). -/
@[expose] def fanDoubleGraph (n : ℕ) : Graph (Fin (n + 1)) (Unit ⊕ (Fin n ⊕ Fin (n - 1))) :=
  sym2Graph (fanDoubleEnds n)

@[simp] private lemma fanGraph_vertexSet (n : ℕ) : V(fanGraph n) = Set.univ := rfl
@[simp] private lemma fanGraph_edgeSet (n : ℕ) : E(fanGraph n) = Set.univ := rfl
@[simp] private lemma fanGraph_isLink (n : ℕ) (e : Fin n ⊕ Fin (n - 1)) (x y : Fin (n + 1)) :
    (fanGraph n).IsLink e x y ↔ s(x, y) = fanEnds n e := Iff.rfl
@[simp] private lemma fanDoubleGraph_vertexSet (n : ℕ) : V(fanDoubleGraph n) = Set.univ := rfl
@[simp] private lemma fanDoubleGraph_edgeSet (n : ℕ) : E(fanDoubleGraph n) = Set.univ := rfl
@[simp] private lemma fanDoubleGraph_isLink (n : ℕ) (e : Unit ⊕ (Fin n ⊕ Fin (n - 1)))
    (x y : Fin (n + 1)) :
    (fanDoubleGraph n).IsLink e x y ↔ s(x, y) = fanDoubleEnds n e := Iff.rfl

end FanDefinitions

/-! ### 3. Base Cases & Deletion–Contraction Recurrences (`trees.tex` lines 272–292) -/

section FanRecurrences

private lemma fanGraph_one_isTree : (fanGraph 1).IsTree := by
  rw [Graph.isTree_def]
  refine ⟨?_, Graph.isForest_def.mpr fun x c hc ↦ ?_⟩
  · have h01 : (fanGraph 1).IsLink (Sum.inl 0) 0 1 := by
      simp only [fanGraph_isLink, fanEnds]; decide
    have hreach0 : ∀ v : Fin 2, (fanGraph 1).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Graph.Reachable.refl (by simp)
      · exact h01.reachable
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨0, by simp⟩, fun u v _ _ ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  · obtain ⟨hc_nil, hc_edges, _⟩ := (Graph.Walk.isCycle_def c).mp hc
    cases c with
    | nil => exact hc_nil rfl
    | @cons _ v _ e h p =>
      cases p with
      | nil =>
        rcases e with i | j
        · fin_cases i
          have hlink : (fanGraph 1).IsLink (Sum.inl 0) x x := h
          simp only [fanGraph_isLink, fanEnds] at hlink
          fin_cases x <;> simp at hlink
        · fin_cases j
      | @cons _ z _ f hf q =>
        rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons,
          List.nodup_cons, List.mem_cons] at hc_edges
        have : Subsingleton (Fin 1 ⊕ Fin (1 - 1)) := ⟨fun a b ↦ by
          cases a with
          | inl i =>
            fin_cases i
            cases b with
            | inl i' => fin_cases i'; rfl
            | inr j' => fin_cases j'
          | inr j => fin_cases j⟩
        exact hc_edges.1 (Or.inl (Subsingleton.elim e f))

/-- $\Theta_1$ consists of two vertices joined by a single edge, so $\tau(\Theta_1) = 1$
(`trees.tex`, lines 288–290). -/
theorem spanningTreeCount_fanGraph_one : (fanGraph 1).spanningTreeCount = 1 :=
  spanningTreeCount_eq_one_of_isTree fanGraph_one_isTree

private noncomputable def fanDoubleDeleteExtraIso (n : ℕ) :
    (fanGraph (n + 1)).Iso ((fanDoubleGraph (n + 1)).deleteEdges {Sum.inl ()}) :=
  univDeleteEdgeIso rfl rfl rfl (Sum.inl ()) Sum.inr (fun _ _ h ↦ Sum.inr.inj h)
    (fun e ↦ by cases e <;> simp) (fun _ _ _ ↦ Iff.rfl)

private lemma fanGraph_firstSpoke_isLink (n : ℕ) :
    (fanGraph (n + 1)).IsLink (Sum.inl 0) 0 (1 : Fin (n + 2)) := by
  simp only [fanGraph_isLink, fanEnds]
  congr 1

private lemma fanDoubleGraph_extraSpoke_isLink (n : ℕ) :
    (fanDoubleGraph (n + 1)).IsLink (Sum.inl ()) 0 (1 : Fin (n + 2)) := rfl

private lemma fin_succAbove_one_mem_iff {n : ℕ} (x : Fin (n + 1 + 1)) :
    x ∈ V(fanGraph (n + 1)) ∧ x ≠ 1 ↔
      x ∈ Set.range (Fin.succAbove (1 : Fin (n + 1 + 1))) := by
  simp only [fanGraph_vertexSet, mem_univ, true_and, mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact Fin.succAbove_ne 1 y

private lemma fin_succAbove_one_zero (n : ℕ) :
    Fin.succAbove (1 : Fin (n + 1 + 1)) 0 = 0 := by
  apply Fin.ext
  simp [Fin.succAbove]

private lemma fin_succAbove_one_succ {n : ℕ} (k : ℕ) (hk : k < n) :
    Fin.succAbove (1 : Fin (n + 1 + 1)) ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      ⟨k + 2, Nat.succ_lt_succ (Nat.succ_lt_succ hk)⟩ := by
  apply Fin.ext
  have hle : (1 : Fin (n + 1 + 1)) ≤ (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (n + 1)).castSucc := by
    simp [Fin.le_def]
  simp [Fin.succAbove, Fin.lt_def]

private def fanShiftEdge {n : ℕ} : Fin n ⊕ Fin (n - 1) → Fin (n + 1) ⊕ Fin n
  | Sum.inl i => Sum.inl i.succ
  | Sum.inr j => Sum.inr ⟨j.1 + 1, by omega⟩

private lemma fanShiftEdge_injective (n : ℕ) : Function.Injective (@fanShiftEdge n) := by
  intro e₁ e₂ h
  cases e₁ with
  | inl i₁ =>
    cases e₂ with
    | inl i₂ =>
      simp only [fanShiftEdge, Sum.inl.injEq] at h
      exact congrArg Sum.inl (Fin.succ_injective _ h)
    | inr _ => simp [fanShiftEdge] at h
  | inr j₁ =>
    cases e₂ with
    | inl _ => simp [fanShiftEdge] at h
    | inr j₂ =>
      simp only [fanShiftEdge, Sum.inr.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
      exact congrArg Sum.inr (Fin.ext h)

private lemma fanShiftEdge_range_iff {n : ℕ} (hn : 1 ≤ n) (e : Fin (n + 1) ⊕ Fin n) :
    (e ∈ E(fanGraph (n + 1)) ∧ e ≠ Sum.inl 0 ∧ e ≠ Sum.inr ⟨0, hn⟩) ↔
      e ∈ Set.range (@fanShiftEdge n) := by
  simp only [fanGraph_edgeSet, mem_univ, true_and, mem_range]
  cases e with
  | inl i =>
    refine ⟨fun ⟨hi0, _⟩ ↦ ?_, ?_⟩
    · have hi0' : i ≠ 0 := fun h ↦ hi0 (congrArg Sum.inl h)
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0'
      exact ⟨Sum.inl i', rfl⟩
    · rintro ⟨f, hf⟩
      cases f with
      | inl i' =>
        simp only [fanShiftEdge, Sum.inl.injEq] at hf
        subst hf
        exact ⟨fun h ↦ Fin.succ_ne_zero i' (Sum.inl.inj h), by simp⟩
      | inr _ => simp [fanShiftEdge] at hf
  | inr j =>
    refine ⟨fun ⟨_, hj0⟩ ↦ ?_, ?_⟩
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj0 (congrArg Sum.inr (Fin.ext h0))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
      refine ⟨Sum.inr ⟨k, by omega⟩, ?_⟩
      simp only [fanShiftEdge, Sum.inr.injEq]
      ext
      simp [hk]
    · rintro ⟨f, hf⟩
      cases f with
      | inl _ => simp [fanShiftEdge] at hf
      | inr j' =>
        simp only [fanShiftEdge, Sum.inr.injEq] at hf
        subst hf
        exact ⟨by simp, fun h ↦ by
          have := congrArg Fin.val (Sum.inr.inj h)
          simp at this⟩

private lemma fanShiftEdge_isLink_succAbove {n : ℕ} (e : Fin n ⊕ Fin (n - 1))
    (x y : Fin (n + 1)) :
    (fanGraph n).IsLink e x y ↔
      (fanGraph (n + 1)).IsLink (fanShiftEdge e)
        (Fin.succAbove (1 : Fin (n + 1 + 1)) x) (Fin.succAbove (1 : Fin (n + 1 + 1)) y) := by
  simp only [fanGraph_isLink]
  cases e with
  | inl i =>
    simp only [fanEnds, fanShiftEdge]
    rw [Sym2.eq_iff, Sym2.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨fin_succAbove_one_zero n, fin_succAbove_one_succ i.1 i.2⟩
      · exact Or.inr ⟨fin_succAbove_one_succ i.1 i.2, fin_succAbove_one_zero n⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl
          ⟨Fin.succAbove_right_injective (hx.trans (fin_succAbove_one_zero n).symm),
           Fin.succAbove_right_injective (hy.trans (fin_succAbove_one_succ i.1 i.2).symm)⟩
      · exact Or.inr
          ⟨Fin.succAbove_right_injective (hx.trans (fin_succAbove_one_succ i.1 i.2).symm),
           Fin.succAbove_right_injective (hy.trans (fin_succAbove_one_zero n).symm)⟩
  | inr j =>
    have hj1 : j.1 < n := by omega
    have hj2 : j.1 + 1 < n := by omega
    simp only [fanEnds, fanShiftEdge]
    rw [Sym2.eq_iff, Sym2.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨fin_succAbove_one_succ j.1 hj1, fin_succAbove_one_succ (j.1 + 1) hj2⟩
      · exact Or.inr ⟨fin_succAbove_one_succ (j.1 + 1) hj2, fin_succAbove_one_succ j.1 hj1⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl
          ⟨Fin.succAbove_right_injective (hx.trans (fin_succAbove_one_succ j.1 hj1).symm),
           Fin.succAbove_right_injective (hy.trans (fin_succAbove_one_succ (j.1 + 1) hj2).symm)⟩
      · exact Or.inr
          ⟨Fin.succAbove_right_injective (hx.trans (fin_succAbove_one_succ (j.1 + 1) hj2).symm),
           Fin.succAbove_right_injective (hy.trans (fin_succAbove_one_succ j.1 hj1).symm)⟩

private noncomputable def fanDeleteLeafEdgeEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin n ⊕ Fin (n - 1) ≃ E(((fanGraph (n + 1)).deleteEdges {Sum.inl 0}).deleteVerts {1}) :=
  Equiv.ofBijective
    (fun e ↦ ⟨fanShiftEdge e, by
      rw [Graph.edgeSet_deleteVerts, mem_ofPred_eq]
      obtain ⟨x, y, hxy⟩ :=
        (fanGraph n).exists_isLink_of_mem_edgeSet (fanGraph_edgeSet n ▸ mem_univ e)
      rw [fanShiftEdge_isLink_succAbove] at hxy
      have hne0 : fanShiftEdge e ≠ Sum.inl 0 :=
        ((fanShiftEdge_range_iff hn (fanShiftEdge e)).mpr (Set.mem_range_self e)).2.1
      refine ⟨Fin.succAbove (1 : Fin (n + 1 + 1)) x, Fin.succAbove (1 : Fin (n + 1 + 1)) y, ?_,
        fun h ↦ Fin.succAbove_ne 1 x (mem_singleton_iff.mp h),
        fun h ↦ Fin.succAbove_ne 1 y (mem_singleton_iff.mp h)⟩
      rw [Graph.deleteEdges_isLink, mem_singleton_iff]
      exact ⟨hxy, hne0⟩⟩)
    ⟨fun _ _ h ↦ fanShiftEdge_injective n (congrArg Subtype.val h), fun f ↦ by
      obtain ⟨a, b, hab, ha1, hb1⟩ := by
        simpa [Graph.edgeSet_deleteVerts] using f.2
      have hne_rim : f.1 ≠ Sum.inr ⟨0, hn⟩ := by
        intro hrim
        have hlink := hab.1
        rw [hrim, fanEnds, Sym2.eq_iff] at hlink
        rcases hlink with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha1 (by ext; simpa using congrArg Fin.val ha)
        · exact hb1 (by ext; simpa using congrArg Fin.val hb)
      obtain ⟨e, he⟩ := (fanShiftEdge_range_iff hn f.1).mp ⟨mem_univ f.1, hab.2, hne_rim⟩
      exact ⟨e, Subtype.ext he⟩⟩

@[simp] private lemma fanDeleteLeafEdgeEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ⊕ Fin (n - 1)) :
    (fanDeleteLeafEdgeEquiv hn e).1 = fanShiftEdge e := rfl

private noncomputable def fanDeleteLeafIso {n : ℕ} (hn : 1 ≤ n) :
    (fanGraph n).Iso (((fanGraph (n + 1)).deleteEdges {Sum.inl 0}).deleteVerts {1}) :=
  univIsoOfEquiv rfl rfl
    (deleteVertsVertexEquiv ((fanGraph (n + 1)).deleteEdges {Sum.inl 0}) 1
      (Fin.succAbove (1 : Fin (n + 1 + 1))) Fin.succAbove_right_injective
      (by rw [Graph.vertexSet_deleteEdges]; exact fin_succAbove_one_mem_iff))
    (fanDeleteLeafEdgeEquiv hn)
    (fun e x y ↦ by
      rw [Graph.deleteVerts_isLink, Graph.deleteEdges_isLink, mem_singleton_iff]
      have hne0 : fanShiftEdge e ≠ Sum.inl 0 :=
        ((fanShiftEdge_range_iff hn (fanShiftEdge e)).mpr (Set.mem_range_self e)).2.1
      simp only [fanDeleteLeafEdgeEquiv_apply, deleteVertsVertexEquiv_apply, mem_singleton_iff,
        hne0, not_false_eq_true, and_true, Fin.succAbove_ne]
      exact (fanShiftEdge_isLink_succAbove e x y).symm)

private def fanContractEdgeMap {n : ℕ} (hn : 1 ≤ n) :
    Unit ⊕ (Fin n ⊕ Fin (n - 1)) → Fin (n + 1) ⊕ Fin n
  | Sum.inl _ => Sum.inr ⟨0, hn⟩
  | Sum.inr e => fanShiftEdge e

private lemma fanContractEdgeMap_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fanContractEdgeMap hn) := by
  intro e₁ e₂ h
  cases e₁ with
  | inl _ =>
    cases e₂ with
    | inl _ => rfl
    | inr f₂ =>
      cases f₂ with
      | inl _ => simp [fanContractEdgeMap, fanShiftEdge] at h
      | inr j₂ =>
        simp only [fanContractEdgeMap, fanShiftEdge, Sum.inr.injEq, Fin.mk.injEq] at h
        omega
  | inr f₁ =>
    cases e₂ with
    | inl _ =>
      cases f₁ with
      | inl _ => simp [fanContractEdgeMap, fanShiftEdge] at h
      | inr j₁ =>
        simp only [fanContractEdgeMap, fanShiftEdge, Sum.inr.injEq, Fin.mk.injEq] at h
        omega
    | inr f₂ =>
      simp only [fanContractEdgeMap] at h
      exact congrArg Sum.inr (fanShiftEdge_injective n h)

private lemma fanContractEdgeMap_range_iff {n : ℕ} (hn : 1 ≤ n) (e : Fin (n + 1) ⊕ Fin n) :
    (e ∈ E(fanGraph (n + 1)) ∧ e ≠ Sum.inl 0) ↔ e ∈ Set.range (fanContractEdgeMap hn) := by
  by_cases hrim : e = Sum.inr ⟨0, hn⟩
  · subst hrim
    simp only [fanGraph_edgeSet, mem_univ, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
      mem_range, true_iff]
    exact ⟨Sum.inl (), rfl⟩
  · constructor
    · rintro ⟨heE, he0⟩
      obtain ⟨f, hf⟩ := (fanShiftEdge_range_iff hn e).mp ⟨heE, he0, hrim⟩
      exact ⟨Sum.inr f, hf⟩
    · rintro ⟨g, rfl⟩
      cases g with
      | inl _ => exact (hrim rfl).elim
      | inr f =>
        have h := (fanShiftEdge_range_iff hn (fanShiftEdge f)).mpr (Set.mem_range_self f)
        exact ⟨h.1, h.2.1⟩

private noncomputable def fanContractSpokeEdgeEquiv {n : ℕ} (hn : 1 ≤ n) :
    Unit ⊕ (Fin n ⊕ Fin (n - 1)) ≃ E((fanGraph (n + 1)).contractEdges {Sum.inl 0}) :=
  Equiv.ofBijective
    (fun e ↦ ⟨fanContractEdgeMap hn e, by
      rw [Graph.edgeSet_contractEdges, mem_sdiff, mem_singleton_iff]
      have h := (fanContractEdgeMap_range_iff hn (fanContractEdgeMap hn e)).mpr
        (Set.mem_range_self e)
      exact ⟨fanGraph_edgeSet (n + 1) ▸ mem_univ _, h.2⟩⟩)
    ⟨fun _ _ h ↦ fanContractEdgeMap_injective hn (congrArg Subtype.val h),
      fun f ↦ by
        have hf : f.1 ∈ E(fanGraph (n + 1)) ∧ f.1 ≠ Sum.inl 0 :=
          ⟨mem_univ f.1, by simpa [Graph.edgeSet_contractEdges] using f.2⟩
        obtain ⟨e, he⟩ := (fanContractEdgeMap_range_iff hn f.1).mp hf
        exact ⟨e, Subtype.ext he⟩⟩

@[simp] private lemma fanContractSpokeEdgeEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (e : Unit ⊕ (Fin n ⊕ Fin (n - 1))) :
    (fanContractSpokeEdgeEquiv hn e).1 = fanContractEdgeMap hn e := rfl

private noncomputable def fanContractSpokeIso {n : ℕ} (hn : 1 ≤ n) :
    (fanDoubleGraph n).Iso ((fanGraph (n + 1)).contractEdges {Sum.inl 0}) :=
  let G := fanGraph (n + 1)
  let hρ := (fanGraph_firstSpoke_isLink n).symm
  univIsoOfEquiv rfl rfl
    (contractEdgeVertexEquiv hρ (Fin.succAbove (1 : Fin (n + 1 + 1)))
      Fin.succAbove_right_injective fin_succAbove_one_mem_iff
      (Set.mem_range.mpr ⟨0, fin_succAbove_one_zero n⟩))
    (fanContractSpokeEdgeEquiv hn)
    (fun e x y ↦ by
      rw [Graph.contractEdges_isLink, mem_singleton_iff]
      have hne0 : fanContractEdgeMap hn e ≠ Sum.inl 0 :=
        ((fanContractEdgeMap_range_iff hn (fanContractEdgeMap hn e)).mpr
          (Set.mem_range_self e)).2
      simp only [fanContractSpokeEdgeEquiv_apply, contractEdgeVertexEquiv_apply, hne0,
        not_false_eq_true, true_and]
      have hproj_iff : ∀ (a : Fin (n + 2)) (v : Fin (n + 1)),
          G.contractProj {Sum.inl 0} a =
            G.contractProj {Sum.inl 0} (Fin.succAbove (1 : Fin (n + 2)) v) ↔
            (v = 0 ∧ (a = 0 ∨ a = 1)) ∨ (v ≠ 0 ∧ a = Fin.succAbove (1 : Fin (n + 2)) v) := by
        intro a v
        rw [contractProj_singleton_eq_iff_of_isLink hρ (mem_univ a)]
        by_cases hv0 : v = 0
        · subst hv0
          simp [eq_comm]
        · have hvne1 : Fin.succAbove (1 : Fin (n + 2)) v ≠ 1 := Fin.succAbove_ne 1 v
          have hvne0 : Fin.succAbove (1 : Fin (n + 2)) v ≠ 0 := fun h0 ↦
            hv0 (Fin.succAbove_right_injective (h0.trans (fin_succAbove_one_zero n).symm))
          simp [hv0, hvne1, hvne0]
      cases e with
      | inl _ =>
        have h1_eq : (1 : Fin (n + 1)) = ⟨1, Nat.succ_lt_succ hn⟩ := by
          apply Fin.ext
          simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)]
        simp only [fanDoubleGraph_isLink, fanDoubleEnds, fanContractEdgeMap, h1_eq]
        rw [Sym2.eq_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, b, hab, ha, hb⟩
          simp only [fanGraph_isLink, fanEnds, Sym2.eq_iff] at hab
          rw [hproj_iff] at ha hb
          rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
          · have ha_eq1 : a = 1 := by ext; simpa using congrArg Fin.val ha1
            have hb_eq2 : b = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩ := by
              ext; simpa using congrArg Fin.val hb2
            subst ha_eq1
            subst hb_eq2
            have hx0 : x = 0 := by
              rcases ha with ⟨hx0, _⟩ | ⟨_, h1⟩
              · exact hx0
              · exact (Fin.succAbove_ne 1 x h1.symm).elim
            have hy1 : y = ⟨1, Nat.succ_lt_succ hn⟩ := by
              rcases hb with ⟨_, h2 | h2⟩ | ⟨_, hy⟩
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exact Fin.succAbove_right_injective (hy.symm.trans (fin_succAbove_one_succ 0 hn))
            exact Or.inl ⟨hx0, hy1⟩
          · have ha_eq2 : a = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩ := by
              ext; simpa using congrArg Fin.val ha2
            have hb_eq1 : b = 1 := by ext; simpa using congrArg Fin.val hb1
            subst ha_eq2
            subst hb_eq1
            have hx1 : x = ⟨1, Nat.succ_lt_succ hn⟩ := by
              rcases ha with ⟨_, h2 | h2⟩ | ⟨_, hx⟩
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exact Fin.succAbove_right_injective (hx.symm.trans (fin_succAbove_one_succ 0 hn))
            have hy0 : y = 0 := by
              rcases hb with ⟨hy0, _⟩ | ⟨_, h1⟩
              · exact hy0
              · exact (Fin.succAbove_ne 1 y h1.symm).elim
            exact Or.inr ⟨hx1, hy0⟩
        · rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩)
          · subst hx0
            subst hy1
            refine ⟨1, ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩, ?_, ?_, ?_⟩
            · simp only [fanGraph_isLink, fanEnds]
              congr 1
            · exact (hproj_iff 1 0).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
            · exact (hproj_iff _ ⟨1, Nat.succ_lt_succ hn⟩).mpr
                (Or.inr ⟨by simp [Fin.ext_iff], fin_succAbove_one_succ 0 hn⟩)
          · subst hx1
            subst hy0
            refine ⟨⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩, 1, ?_, ?_, ?_⟩
            · simp only [fanGraph_isLink, fanEnds]
              exact Sym2.eq_swap.trans (by congr 1)
            · exact (hproj_iff _ ⟨1, Nat.succ_lt_succ hn⟩).mpr
                (Or.inr ⟨by simp [Fin.ext_iff], fin_succAbove_one_succ 0 hn⟩)
            · exact (hproj_iff 1 0).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
      | inr f =>
        simp only [fanDoubleGraph_isLink, fanDoubleEnds, fanContractEdgeMap]
        refine ⟨?_, fun hf ↦ ?_⟩
        · rintro ⟨a, b, hab, ha, hb⟩
          have ha_ne1 : a ≠ 1 := by
            intro ha1
            subst ha1
            simp only [fanGraph_isLink] at hab
            cases f with
            | inl i =>
              simp only [fanShiftEdge, fanEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                have := congrArg Fin.val h1 <;> simp at this
            | inr j =>
              simp only [fanShiftEdge, fanEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                have := congrArg Fin.val h1 <;> simp at this
          have hb_ne1 : b ≠ 1 := by
            intro hb1
            subst hb1
            simp only [fanGraph_isLink] at hab
            cases f with
            | inl i =>
              simp only [fanShiftEdge, fanEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
                have := congrArg Fin.val h1 <;> simp at this
            | inr j =>
              simp only [fanShiftEdge, fanEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
                have := congrArg Fin.val h1 <;> simp at this
          have ha_eq : a = Fin.succAbove (1 : Fin (n + 2)) x := by
            rcases (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ a)
              (Fin.succAbove (1 : Fin (n + 2)) x)).mp ha with h | ⟨h1, _⟩ | ⟨_, h1⟩
            · exact h
            · exact (ha_ne1 h1).elim
            · exact (Fin.succAbove_ne 1 x h1).elim
          have hb_eq : b = Fin.succAbove (1 : Fin (n + 2)) y := by
            rcases (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ b)
              (Fin.succAbove (1 : Fin (n + 2)) y)).mp hb with h | ⟨h1, _⟩ | ⟨_, h1⟩
            · exact h
            · exact (hb_ne1 h1).elim
            · exact (Fin.succAbove_ne 1 y h1).elim
          rw [ha_eq, hb_eq, ← fanShiftEdge_isLink_succAbove] at hab
          exact hab
        · rw [← fanGraph_isLink, fanShiftEdge_isLink_succAbove] at hf
          exact ⟨Fin.succAbove (1 : Fin (n + 2)) x, Fin.succAbove (1 : Fin (n + 2)) y,
            hf, rfl, rfl⟩)

/-- First coupled deletion–contraction recurrence for fans (`trees.tex`, line 275):
$\tau(\Theta_{n+1}) = \tau(\Theta'_n) + \tau(\Theta_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_fanGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    (fanGraph (n + 1)).spanningTreeCount =
      (fanDoubleGraph n).spanningTreeCount + (fanGraph n).spanningTreeCount := by
  let e₀ : Fin (n + 1) ⊕ Fin n := Sum.inl 0
  have hρ : (fanGraph (n + 1)).IsLink e₀ 0 (1 : Fin (n + 2)) := fanGraph_firstSpoke_isLink n
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ Fin.zero_ne_one), add_comm]
  congr 1
  · exact (Iso.spanningTreeCount_eq (fanContractSpokeIso hn)).symm
  · have hdeg1 : ((fanGraph (n + 1)).deleteEdges {e₀}).degree 1 = 1 := by
      have hinc : ((fanGraph (n + 1)).deleteEdges {e₀}).incidenceSet 1 = {Sum.inr ⟨0, hn⟩} := by
        ext f
        simp only [Graph.incidenceSet, mem_ofPred_eq, mem_singleton_iff]
        rw [Graph.Inc]
        cases f with
        | inl i =>
          refine ⟨fun ⟨y, hlink⟩ ↦ ?_, fun h ↦ by cases h⟩
          rw [Graph.deleteEdges_isLink, mem_singleton_iff] at hlink
          obtain ⟨hlink, hi0⟩ := hlink
          simp only [fanGraph_isLink, fanEnds, Sym2.eq_iff] at hlink
          rcases hlink with ⟨h10, _⟩ | ⟨h1i, _⟩
          · exact (Fin.zero_ne_one h10.symm).elim
          · exact False.elim (hi0 (congrArg Sum.inl (by
              ext; simpa using (congrArg Fin.val h1i).symm)))
        | inr j =>
          refine ⟨fun ⟨y, hlink⟩ ↦ ?_, fun hj ↦ ?_⟩
          · rw [Graph.deleteEdges_isLink] at hlink
            have hlink1 := hlink.1
            simp only [fanGraph_isLink, fanEnds, Sym2.eq_iff] at hlink1
            simp only [Sum.inr.injEq]
            rcases hlink1 with ⟨h1j, _⟩ | ⟨h1j, _⟩
            · ext
              simpa using (congrArg Fin.val h1j).symm
            · exfalso
              have := congrArg Fin.val h1j
              simp at this
          · cases hj
            refine ⟨⟨2, by omega⟩, ?_⟩
            rw [Graph.deleteEdges_isLink, mem_singleton_iff]
            refine ⟨?_, by simp⟩
            simp only [fanGraph_isLink, fanEnds]
            congr 1
      have hloop1 : ((fanGraph (n + 1)).deleteEdges {e₀}).loopSet 1 = ∅ := by
        ext f
        simp only [Graph.loopSet, Graph.IsLoopAt, Graph.deleteEdges_isLink, mem_singleton_iff,
          mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hlink _
        cases f with
        | inl i =>
          simp only [fanGraph_isLink, fanEnds, Sym2.eq_iff] at hlink
          rcases hlink with ⟨h10, _⟩ | ⟨_, h10⟩ <;>
            exact Fin.zero_ne_one h10.symm
        | inr j =>
          simp only [fanGraph_isLink, fanEnds, Sym2.eq_iff] at hlink
          rcases hlink with ⟨_, h1j⟩ | ⟨h1j, _⟩ <;>
            have := congrArg Fin.val h1j <;> simp at this
      rw [((fanGraph (n + 1)).deleteEdges {e₀}).degree_eq_ncard_add_ncard_of_finite 1,
        hinc, hloop1, Set.ncard_singleton, Set.ncard_empty]
    rw [spanningTreeCount_delete_leaf (mem_univ (1 : Fin (n + 2))) hdeg1
      (two_le_ncard_deleteEdges_fin (fanGraph (n + 1)) rfl {e₀})]
    exact (Iso.spanningTreeCount_eq (fanDeleteLeafIso hn)).symm

private noncomputable def fanDoubleContractIso {n : ℕ} (hn : 1 ≤ n) :
    (fanDoubleGraph n).Iso
      (((fanDoubleGraph (n + 1)).contractEdges {Sum.inl ()}).deleteEdges {Sum.inr (Sum.inl 0)}) :=
  doubleContractDeleteLoopIso (fanGraph (n + 1)) (fanDoubleGraph (n + 1)) rfl rfl rfl rfl
    (fanDoubleGraph n) rfl rfl (fanGraph_firstSpoke_isLink n).symm
    (fanDoubleGraph_extraSpoke_isLink n).symm (fun _ _ _ ↦ Iff.rfl)
    (Fin.succAbove (1 : Fin (n + 1 + 1))) Fin.succAbove_right_injective fin_succAbove_one_mem_iff
    ⟨0, fin_succAbove_one_zero n⟩ (fanContractEdgeMap hn) (fanContractEdgeMap_injective hn)
    (fanContractEdgeMap_range_iff hn) (fanContractSpokeIso hn)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Second coupled deletion–contraction recurrence for fans (`trees.tex`, line 277):
$\tau(\Theta'_{n+1}) = \tau(\Theta_{n+1}) + \tau(\Theta'_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_fanDoubleGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    (fanDoubleGraph (n + 1)).spanningTreeCount =
      (fanGraph (n + 1)).spanningTreeCount + (fanDoubleGraph n).spanningTreeCount := by
  let H := fanDoubleGraph (n + 1)
  let e_extra : Unit ⊕ (Fin (n + 1) ⊕ Fin n) := Sum.inl ()
  let e_loop : Unit ⊕ (Fin (n + 1) ⊕ Fin n) := Sum.inr (Sum.inl 0)
  have hρ : H.IsLink e_extra 0 (1 : Fin (n + 2)) := fanDoubleGraph_extraSpoke_isLink n
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ Fin.zero_ne_one)]
  congr 1
  · exact (Iso.spanningTreeCount_eq (fanDoubleDeleteExtraIso n)).symm
  · have hloop : (H.contractEdges {e_extra}).IsLoopAt e_loop
        (H.contractProj {e_extra} 0) := by
      rw [Graph.IsLoopAt, Graph.contractEdges_isLink, mem_singleton_iff]
      refine ⟨(0 : Fin (n + 2)), (1 : Fin (n + 2)), ?_, by simp [e_loop, e_extra], rfl, ?_⟩
      · simp only [H, fanDoubleGraph_isLink, fanDoubleEnds, fanEnds]
        congr 1
      · exact (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ (1 : Fin (n + 2))) 0).mpr
          (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [spanningTreeCount_delete_loop hloop]
    exact (Iso.spanningTreeCount_eq (fanDoubleContractIso hn)).symm

/-- $\Theta'_1$ consists of two vertices joined by two parallel edges, so $\tau(\Theta'_1) = 2$
(`trees.tex`, lines 289–290). -/
theorem spanningTreeCount_fanDoubleGraph_one : (fanDoubleGraph 1).spanningTreeCount = 2 := by
  let H := fanDoubleGraph 1
  let e_extra : Unit ⊕ (Fin 1 ⊕ Fin 0) := Sum.inl ()
  let e_loop : Unit ⊕ (Fin 1 ⊕ Fin 0) := Sum.inr (Sum.inl 0)
  have hρ : H.IsLink e_extra 0 (1 : Fin 2) := fanDoubleGraph_extraSpoke_isLink 0
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ Fin.zero_ne_one),
    ← Iso.spanningTreeCount_eq (fanDoubleDeleteExtraIso 0), spanningTreeCount_fanGraph_one]
  have hloop : (H.contractEdges {e_extra}).IsLoopAt e_loop
      (H.contractProj {e_extra} 0) := by
    rw [Graph.IsLoopAt, Graph.contractEdges_isLink, mem_singleton_iff]
    refine ⟨(0 : Fin 2), (1 : Fin 2), ?_, by simp [e_loop, e_extra], rfl, ?_⟩
    · simp only [H, fanDoubleGraph_isLink, fanDoubleEnds, fanEnds]
      congr 1
    · exact (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ (1 : Fin 2)) 0).mpr
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rw [spanningTreeCount_delete_loop hloop]
  have htree : ((H.contractEdges {e_extra}).deleteEdges {e_loop}).IsTree :=
    isTree_of_edgeSet_empty
      (Graph.contractProj_mem_vertexSet (fanDoubleGraph_vertexSet 1 ▸ mem_univ (0 : Fin 2)))
      ?_ ?_
  · rw [spanningTreeCount_eq_one_of_isTree htree]
  · ext f
    simp only [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges, mem_sdiff,
      mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    cases f with
    | inl _ => intro h; exact (h.2 rfl).elim
    | inr g =>
      cases g with
      | inl i => fin_cases i; intro _ h; exact h rfl
      | inr j => fin_cases j
  · intro x hx y hy
    rcases (by simpa [Graph.vertexSet_deleteEdges, Graph.vertexSet_contractEdges] using hx) with
      ⟨_, ha⟩ | ⟨_, ha⟩ <;>
    rcases (by simpa [Graph.vertexSet_deleteEdges, Graph.vertexSet_contractEdges] using hy) with
      ⟨_, hb⟩ | ⟨_, hb⟩ <;>
    rw [← ha, ← hb]
    · exact (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ (0 : Fin 2)) 1).mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ (1 : Fin 2)) 0).mpr
        (Or.inr (Or.inr ⟨rfl, rfl⟩))

end FanRecurrences

/-! ### 4. Fibonacci Closed Forms, Three-Term Recurrence, and Real Binet Formula -/

section FanClosedForms

private theorem spanningTreeCount_fan_and_double_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    (fanGraph n).spanningTreeCount = Nat.fib (2 * n) ∧
      (fanDoubleGraph n).spanningTreeCount = Nat.fib (2 * n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨spanningTreeCount_fanGraph_one, spanningTreeCount_fanDoubleGraph_one⟩
  | succ k hk ih =>
    have hfan : (fanGraph (k + 1)).spanningTreeCount = Nat.fib (2 * (k + 1)) := by
      rw [spanningTreeCount_fanGraph_succ hk, ih.2, ih.1, add_comm,
        show 2 * (k + 1) = 2 * k + 2 by ring, Nat.fib_add_two]
    have hdouble : (fanDoubleGraph (k + 1)).spanningTreeCount = Nat.fib (2 * (k + 1) + 1) := by
      rw [spanningTreeCount_fanDoubleGraph_succ hk, hfan, ih.2, add_comm,
        show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.fib_add_two (n := 2 * k + 1)]
    exact ⟨hfan, hdouble⟩

/-- **Fibonacci formula for fans** (`trees.tex`, line 291):
$\tau(\Theta_n) = F_{2n}$ for all $n \ge 1$. -/
theorem spanningTreeCount_fanGraph_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    (fanGraph n).spanningTreeCount = Nat.fib (2 * n) :=
  (spanningTreeCount_fan_and_double_eq_fib hn).1

/-- **Fibonacci formula for varied fans** (`trees.tex`, line 290):
$\tau(\Theta'_n) = F_{2n+1}$ for all $n \ge 1$. -/
theorem spanningTreeCount_fanDoubleGraph_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    (fanDoubleGraph n).spanningTreeCount = Nat.fib (2 * n + 1) :=
  (spanningTreeCount_fan_and_double_eq_fib hn).2

/-- **Second-order linear recurrence for fans** (`trees.tex`, lines 295–301):
$\tau(\Theta_{n+2}) + \tau(\Theta_n) = 3 \tau(\Theta_{n+1})$ for all $n \ge 1$. -/
theorem spanningTreeCount_fanGraph_three_term {n : ℕ} (hn : 1 ≤ n) :
    (fanGraph (n + 2)).spanningTreeCount + (fanGraph n).spanningTreeCount =
      3 * (fanGraph (n + 1)).spanningTreeCount := by
  have h1 := spanningTreeCount_fanGraph_succ (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  have h2 := spanningTreeCount_fanDoubleGraph_succ hn
  have h3 := spanningTreeCount_fanGraph_succ hn
  linarith

private noncomputable def fanBinetTerm (n : ℕ) : ℝ :=
  (1 / Real.sqrt 5) * (((3 + Real.sqrt 5) / 2) ^ n - ((3 - Real.sqrt 5) / 2) ^ n)

private lemma fanBinetTerm_zero : fanBinetTerm 0 = 0 := by simp [fanBinetTerm]

private lemma fanBinetTerm_one : fanBinetTerm 1 = 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
  simp only [fanBinetTerm, pow_one]
  field_simp [hne]
  ring

private lemma fanBinetTerm_three_term (k : ℕ) :
    fanBinetTerm (k + 2) + fanBinetTerm k = 3 * fanBinetTerm (k + 1) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hroot : ∀ s : ℝ, s ^ 2 = 5 →
      ((3 + s) / 2) ^ (k + 2) + ((3 + s) / 2) ^ k = 3 * ((3 + s) / 2) ^ (k + 1) := by
    intro s hs
    calc ((3 + s) / 2) ^ (k + 2) + ((3 + s) / 2) ^ k
        = ((3 + s) / 2) ^ k * (((3 + s) / 2) ^ 2 + 1) := by ring
      _ = ((3 + s) / 2) ^ k * ((9 + 6 * s + s ^ 2 + 4) / 4) := by ring
      _ = ((3 + s) / 2) ^ k * ((9 + 6 * s + 5 + 4) / 4) := by rw [hs]
      _ = 3 * ((3 + s) / 2) ^ (k + 1) := by ring
  have h1 := hroot (Real.sqrt 5) hsq
  have h2 : ((3 - Real.sqrt 5) / 2) ^ (k + 2) + ((3 - Real.sqrt 5) / 2) ^ k =
      3 * ((3 - Real.sqrt 5) / 2) ^ (k + 1) := by
    have hneg : (-Real.sqrt 5) ^ 2 = 5 := by rw [neg_sq]; exact hsq
    simpa [sub_eq_add_neg] using hroot (-Real.sqrt 5) hneg
  simp only [fanBinetTerm]
  calc (1 / Real.sqrt 5) * (((3 + Real.sqrt 5) / 2) ^ (k + 2) - ((3 - Real.sqrt 5) / 2) ^ (k + 2)) +
      (1 / Real.sqrt 5) * (((3 + Real.sqrt 5) / 2) ^ k - ((3 - Real.sqrt 5) / 2) ^ k)
      = (1 / Real.sqrt 5) * ((((3 + Real.sqrt 5) / 2) ^ (k + 2) + ((3 + Real.sqrt 5) / 2) ^ k) -
          (((3 - Real.sqrt 5) / 2) ^ (k + 2) + ((3 - Real.sqrt 5) / 2) ^ k)) := by ring
    _ = 3 * ((1 / Real.sqrt 5) *
          (((3 + Real.sqrt 5) / 2) ^ (k + 1) - ((3 - Real.sqrt 5) / 2) ^ (k + 1))) := by
        rw [h1, h2]; ring

private lemma spanningTreeCount_fanGraph_eq_binet_pair (k : ℕ) :
    ((fanGraph (k + 1)).spanningTreeCount : ℝ) = fanBinetTerm (k + 1) ∧
      ((fanGraph (k + 2)).spanningTreeCount : ℝ) = fanBinetTerm (k + 2) := by
  induction k with
  | zero =>
    have ha1 : ((fanGraph 1).spanningTreeCount : ℝ) = 1 := by
      exact_mod_cast spanningTreeCount_fanGraph_one
    have ha2 : ((fanGraph 2).spanningTreeCount : ℝ) = 3 := by
      have h2 : (fanGraph 2).spanningTreeCount = 3 := by
        rw [spanningTreeCount_fanGraph_succ (le_refl 1), spanningTreeCount_fanDoubleGraph_one,
          spanningTreeCount_fanGraph_one]
      exact_mod_cast h2
    have hb2 : fanBinetTerm 2 = 3 := by
      have h := fanBinetTerm_three_term 0
      rw [fanBinetTerm_zero, fanBinetTerm_one] at h
      linarith
    exact ⟨ha1.trans fanBinetTerm_one.symm, ha2.trans hb2.symm⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec_nat := spanningTreeCount_fanGraph_three_term (Nat.le_add_left 1 m)
    have hrec_real : ((fanGraph (m + 3)).spanningTreeCount : ℝ) +
        ((fanGraph (m + 1)).spanningTreeCount : ℝ) =
        3 * ((fanGraph (m + 2)).spanningTreeCount : ℝ) := by
      exact_mod_cast hrec_nat
    have hrec_binet := fanBinetTerm_three_term (m + 1)
    rw [ih.1, ih.2] at hrec_real
    linarith

/-- **Explicit Binet formula for fans** (`trees.tex`, lines 305–308):
$$\tau(\Theta_n) = \frac{1}{\sqrt{5}}\left(\left(\frac{3+\sqrt{5}}{2}\right)^n -
\left(\frac{3-\sqrt{5}}{2}\right)^n\right)$$
for all $n \ge 1$. -/
theorem spanningTreeCount_fanGraph_binet {n : ℕ} (hn : 1 ≤ n) :
    ((fanGraph n).spanningTreeCount : ℝ) =
      (1 / Real.sqrt 5) * (((3 + Real.sqrt 5) / 2) ^ n - ((3 - Real.sqrt 5) / 2) ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (spanningTreeCount_fanGraph_eq_binet_pair k).1

end FanClosedForms

/-! ### 5. Section 3, Exercise 1: Zigzag Graphs $\Delta_n$ (`trees.tex` lines 315–330) -/

section ZigzagGraphs

/-- Endpoint pair of each edge in the zigzag graph $\Delta_n$ (`pics/a-extra.eps`):
- `Sum.inl i` (`i : Fin n`): step edge linking `i` and `i + 1`.
- `Sum.inr j` (`j : Fin (n - 1)`): diagonal edge linking `j` and `j + 2`. -/
@[expose] def zigzagEnds (n : ℕ) : Fin n ⊕ Fin (n - 1) → Sym2 (Fin (n + 1))
  | Sum.inl i => s(⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  | Sum.inr j => s(⟨j.1, by omega⟩, ⟨j.1 + 2, by omega⟩)

/-- The zigzag multigraph $\Delta_n$ on `n + 1` vertices (`trees.tex`, line 316;
`pics/a-extra.eps`), formed by a path `0 - 1 - ⋯ - n` together with skip-one edges
`0 - 2`, `1 - 3`, …, `(n - 2) - n`. -/
@[expose] def zigzagGraph (n : ℕ) : Graph (Fin (n + 1)) (Fin n ⊕ Fin (n - 1)) :=
  sym2Graph (zigzagEnds n)

/-- Endpoint pair of each edge in the varied zigzag graph $\Delta'_n$, obtained by adding a
second parallel edge `Sum.inl ()` between vertices `0` and `1`. -/
@[expose] def zigzagDoubleEnds (n : ℕ) : Unit ⊕ (Fin n ⊕ Fin (n - 1)) → Sym2 (Fin (n + 1))
  | Sum.inl _ => s(0, (1 : Fin (n + 1)))
  | Sum.inr e => zigzagEnds n e

/-- The varied zigzag multigraph $\Delta'_n$ with an extra parallel edge between `0` and `1`. -/
@[expose] def zigzagDoubleGraph (n : ℕ) : Graph (Fin (n + 1)) (Unit ⊕ (Fin n ⊕ Fin (n - 1))) :=
  sym2Graph (zigzagDoubleEnds n)

@[simp] private lemma zigzagGraph_vertexSet (n : ℕ) : V(zigzagGraph n) = Set.univ := rfl
@[simp] private lemma zigzagGraph_edgeSet (n : ℕ) : E(zigzagGraph n) = Set.univ := rfl
@[simp] private lemma zigzagGraph_isLink (n : ℕ) (e : Fin n ⊕ Fin (n - 1)) (x y : Fin (n + 1)) :
    (zigzagGraph n).IsLink e x y ↔ s(x, y) = zigzagEnds n e := Iff.rfl
@[simp] private lemma zigzagDoubleGraph_vertexSet (n : ℕ) : V(zigzagDoubleGraph n) = Set.univ := rfl
@[simp] private lemma zigzagDoubleGraph_edgeSet (n : ℕ) : E(zigzagDoubleGraph n) = Set.univ := rfl
@[simp] private lemma zigzagDoubleGraph_isLink (n : ℕ) (e : Unit ⊕ (Fin n ⊕ Fin (n - 1)))
    (x y : Fin (n + 1)) :
    (zigzagDoubleGraph n).IsLink e x y ↔ s(x, y) = zigzagDoubleEnds n e := Iff.rfl

private lemma zigzagEnds_one_eq_fanEnds_one : zigzagEnds 1 = fanEnds 1 := by
  ext e
  rcases e with i | j
  · fin_cases i; rfl
  · fin_cases j

private noncomputable def zigzagGraphOneIsoFanOne : (zigzagGraph 1).Iso (fanGraph 1) :=
  univIsoOfEquiv rfl rfl (univSetEquiv rfl) (univSetEquiv rfl) fun e x y ↦ by
    rw [zigzagGraph_isLink, fanGraph_isLink, zigzagEnds_one_eq_fanEnds_one]; rfl

private noncomputable def zigzagDoubleGraphOneIsoFanDoubleOne :
    (zigzagDoubleGraph 1).Iso (fanDoubleGraph 1) :=
  univIsoOfEquiv rfl rfl (univSetEquiv rfl) (univSetEquiv rfl) fun e x y ↦ by
    cases e with
    | inl _ => rfl
    | inr f =>
      rw [zigzagDoubleGraph_isLink, fanDoubleGraph_isLink]
      dsimp only [zigzagDoubleEnds, fanDoubleEnds]
      rw [zigzagEnds_one_eq_fanEnds_one]; rfl

/-- $\Delta_1$ has a single spanning tree: $\tau(\Delta_1) = 1$. -/
theorem spanningTreeCount_zigzagGraph_one : (zigzagGraph 1).spanningTreeCount = 1 :=
  (Iso.spanningTreeCount_eq zigzagGraphOneIsoFanOne).trans spanningTreeCount_fanGraph_one

/-- $\Delta'_1$ has two spanning trees: $\tau(\Delta'_1) = 2$. -/
theorem spanningTreeCount_zigzagDoubleGraph_one : (zigzagDoubleGraph 1).spanningTreeCount = 2 :=
  (Iso.spanningTreeCount_eq zigzagDoubleGraphOneIsoFanDoubleOne).trans
    spanningTreeCount_fanDoubleGraph_one

private noncomputable def zigzagDoubleDeleteExtraIso (n : ℕ) :
    (zigzagGraph (n + 1)).Iso ((zigzagDoubleGraph (n + 1)).deleteEdges {Sum.inl ()}) :=
  univDeleteEdgeIso rfl rfl rfl (Sum.inl ()) Sum.inr (fun _ _ h ↦ Sum.inr.inj h)
    (fun e ↦ by cases e <;> simp) (fun _ _ _ ↦ Iff.rfl)

private lemma zigzagGraph_firstEdge_isLink (n : ℕ) :
    (zigzagGraph (n + 1)).IsLink (Sum.inl 0) 0 (1 : Fin (n + 2)) := by
  simp only [zigzagGraph_isLink, zigzagEnds]
  congr 1

private lemma zigzagDoubleGraph_extraEdge_isLink (n : ℕ) :
    (zigzagDoubleGraph (n + 1)).IsLink (Sum.inl ()) 0 (1 : Fin (n + 2)) := rfl

private lemma fin_succ_mem_iff {n : ℕ} (x : Fin (n + 1 + 1)) :
    x ∈ V(zigzagGraph (n + 1)) ∧ x ≠ 0 ↔
      x ∈ Set.range (Fin.succ : Fin (n + 1) → Fin (n + 1 + 1)) := by
  simp only [zigzagGraph_vertexSet, mem_univ, true_and, mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact Fin.succ_ne_zero y

private lemma fanShiftEdge_isLink_zigzag_succ {n : ℕ} (e : Fin n ⊕ Fin (n - 1))
    (x y : Fin (n + 1)) :
    (zigzagGraph n).IsLink e x y ↔
      (zigzagGraph (n + 1)).IsLink (fanShiftEdge e) x.succ y.succ := by
  simp only [zigzagGraph_isLink]
  cases e <;>
    (simp only [zigzagEnds, fanShiftEdge]
     rw [Sym2.eq_iff, Sym2.eq_iff]
     refine ⟨?_, ?_⟩
     · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
       · exact Or.inl ⟨rfl, rfl⟩
       · exact Or.inr ⟨rfl, rfl⟩
     · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
       · exact Or.inl ⟨Fin.succ_injective _ hx, Fin.succ_injective _ hy⟩
       · exact Or.inr ⟨Fin.succ_injective _ hx, Fin.succ_injective _ hy⟩)

private noncomputable def zigzagDeleteLeafEdgeEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin n ⊕ Fin (n - 1) ≃ E(((zigzagGraph (n + 1)).deleteEdges {Sum.inl 0}).deleteVerts {0}) :=
  Equiv.ofBijective
    (fun e ↦ ⟨fanShiftEdge e, by
      rw [Graph.edgeSet_deleteVerts, mem_ofPred_eq]
      obtain ⟨x, y, hxy⟩ :=
        (zigzagGraph n).exists_isLink_of_mem_edgeSet (zigzagGraph_edgeSet n ▸ mem_univ e)
      rw [fanShiftEdge_isLink_zigzag_succ] at hxy
      have hne0 : fanShiftEdge e ≠ Sum.inl 0 :=
        ((fanShiftEdge_range_iff hn (fanShiftEdge e)).mpr (Set.mem_range_self e)).2.1
      refine ⟨x.succ, y.succ, ?_,
        fun h ↦ Fin.succ_ne_zero x (mem_singleton_iff.mp h),
        fun h ↦ Fin.succ_ne_zero y (mem_singleton_iff.mp h)⟩
      rw [Graph.deleteEdges_isLink, mem_singleton_iff]
      exact ⟨hxy, hne0⟩⟩)
    ⟨fun _ _ h ↦ fanShiftEdge_injective n (congrArg Subtype.val h), fun f ↦ by
      obtain ⟨a, b, hab, ha0, hb0⟩ := by
        simpa [Graph.edgeSet_deleteVerts] using f.2
      have hne_skip : f.1 ≠ Sum.inr ⟨0, hn⟩ := by
        intro hskip
        have hlink := hab.1
        rw [hskip, zigzagEnds, Sym2.eq_iff] at hlink
        rcases hlink with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha0 (by ext; simpa using congrArg Fin.val ha)
        · exact hb0 (by ext; simpa using congrArg Fin.val hb)
      obtain ⟨e, he⟩ := (fanShiftEdge_range_iff hn f.1).mp ⟨mem_univ f.1, hab.2, hne_skip⟩
      exact ⟨e, Subtype.ext he⟩⟩

@[simp] private lemma zigzagDeleteLeafEdgeEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ⊕ Fin (n - 1)) :
    (zigzagDeleteLeafEdgeEquiv hn e).1 = fanShiftEdge e := rfl

private noncomputable def zigzagDeleteLeafIso {n : ℕ} (hn : 1 ≤ n) :
    (zigzagGraph n).Iso (((zigzagGraph (n + 1)).deleteEdges {Sum.inl 0}).deleteVerts {0}) :=
  univIsoOfEquiv rfl rfl
    (deleteVertsVertexEquiv ((zigzagGraph (n + 1)).deleteEdges {Sum.inl 0}) 0
      (Fin.succ : Fin (n + 1) → Fin (n + 1 + 1)) (Fin.succ_injective _)
      (by rw [Graph.vertexSet_deleteEdges]; exact fin_succ_mem_iff))
    (zigzagDeleteLeafEdgeEquiv hn)
    (fun e x y ↦ by
      rw [Graph.deleteVerts_isLink, Graph.deleteEdges_isLink, mem_singleton_iff]
      have hne0 : fanShiftEdge e ≠ Sum.inl 0 :=
        ((fanShiftEdge_range_iff hn (fanShiftEdge e)).mpr (Set.mem_range_self e)).2.1
      simp only [zigzagDeleteLeafEdgeEquiv_apply, deleteVertsVertexEquiv_apply, mem_singleton_iff,
        hne0, not_false_eq_true, and_true, Fin.succ_ne_zero]
      exact (fanShiftEdge_isLink_zigzag_succ e x y).symm)

private noncomputable def zigzagContractEdgeEquiv {n : ℕ} (hn : 1 ≤ n) :
    Unit ⊕ (Fin n ⊕ Fin (n - 1)) ≃ E((zigzagGraph (n + 1)).contractEdges {Sum.inl 0}) :=
  Equiv.ofBijective
    (fun e ↦ ⟨fanContractEdgeMap hn e, by
      rw [Graph.edgeSet_contractEdges, mem_sdiff, mem_singleton_iff]
      have h := (fanContractEdgeMap_range_iff hn (fanContractEdgeMap hn e)).mpr
        (Set.mem_range_self e)
      exact ⟨zigzagGraph_edgeSet (n + 1) ▸ mem_univ _, h.2⟩⟩)
    ⟨fun _ _ h ↦ fanContractEdgeMap_injective hn (congrArg Subtype.val h),
      fun f ↦ by
        have hf : f.1 ∈ E(zigzagGraph (n + 1)) ∧ f.1 ≠ Sum.inl 0 :=
          ⟨mem_univ f.1, by simpa [Graph.edgeSet_contractEdges] using f.2⟩
        obtain ⟨e, he⟩ := (fanContractEdgeMap_range_iff hn f.1).mp hf
        exact ⟨e, Subtype.ext he⟩⟩

@[simp] private lemma zigzagContractEdgeEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (e : Unit ⊕ (Fin n ⊕ Fin (n - 1))) :
    (zigzagContractEdgeEquiv hn e).1 = fanContractEdgeMap hn e := rfl

private noncomputable def zigzagContractEdgeIso {n : ℕ} (hn : 1 ≤ n) :
    (zigzagDoubleGraph n).Iso ((zigzagGraph (n + 1)).contractEdges {Sum.inl 0}) :=
  let G := zigzagGraph (n + 1)
  let hρ := zigzagGraph_firstEdge_isLink n
  univIsoOfEquiv rfl rfl
    (contractEdgeVertexEquiv hρ (Fin.succ : Fin (n + 1) → Fin (n + 1 + 1))
      (Fin.succ_injective _) fin_succ_mem_iff
      (Set.mem_range.mpr ⟨0, by apply Fin.ext; simp⟩))
    (zigzagContractEdgeEquiv hn)
    (fun e x y ↦ by
      rw [Graph.contractEdges_isLink, mem_singleton_iff]
      have hne0 : fanContractEdgeMap hn e ≠ Sum.inl 0 :=
        ((fanContractEdgeMap_range_iff hn (fanContractEdgeMap hn e)).mpr
          (Set.mem_range_self e)).2
      simp only [zigzagContractEdgeEquiv_apply, contractEdgeVertexEquiv_apply, hne0,
        not_false_eq_true, true_and]
      have hproj_iff : ∀ (a : Fin (n + 2)) (v : Fin (n + 1)),
          G.contractProj {Sum.inl 0} a = G.contractProj {Sum.inl 0} v.succ ↔
            (v = 0 ∧ (a = 0 ∨ a = 1)) ∨ (v ≠ 0 ∧ a = v.succ) := by
        intro a v
        rw [contractProj_singleton_eq_iff_of_isLink hρ (mem_univ a)]
        by_cases hv0 : v = 0
        · subst hv0
          have h1 : (0 : Fin (n + 1)).succ = 1 := by apply Fin.ext; simp
          simp only [h1, true_and, ne_eq, not_true_eq_false, false_and, or_false, eq_comm]
          tauto
        · have hvne0 : v.succ ≠ 0 := Fin.succ_ne_zero v
          have hvne1 : v.succ ≠ 1 := fun h1 ↦ hv0 <| by
            apply Fin.ext
            have := congrArg Fin.val h1
            simpa [Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)] using this
          simp [hv0, hvne0, hvne1]
      cases e with
      | inl _ =>
        have h1_eq : (1 : Fin (n + 1)) = ⟨1, Nat.succ_lt_succ hn⟩ := by
          apply Fin.ext
          simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)]
        simp only [zigzagDoubleGraph_isLink, zigzagDoubleEnds, fanContractEdgeMap, h1_eq]
        rw [Sym2.eq_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, b, hab, ha, hb⟩
          simp only [zigzagGraph_isLink, zigzagEnds, Sym2.eq_iff] at hab
          rw [hproj_iff] at ha hb
          rcases hab with ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩
          · have ha_eq0 : a = 0 := by ext; simpa using congrArg Fin.val ha0
            have hb_eq2 : b = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩ := by
              ext; simpa using congrArg Fin.val hb2
            subst ha_eq0
            subst hb_eq2
            have hx0 : x = 0 := by
              rcases ha with ⟨hx0, _⟩ | ⟨_, h0⟩
              · exact hx0
              · exact (Fin.succ_ne_zero x h0.symm).elim
            have hy1 : y = ⟨1, Nat.succ_lt_succ hn⟩ := by
              rcases hb with ⟨_, h2 | h2⟩ | ⟨_, hy⟩
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exact Fin.succ_injective _ hy.symm
            exact Or.inl ⟨hx0, hy1⟩
          · have ha_eq2 : a = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩ := by
              ext; simpa using congrArg Fin.val ha2
            have hb_eq0 : b = 0 := by ext; simpa using congrArg Fin.val hb0
            subst ha_eq2
            subst hb_eq0
            have hx1 : x = ⟨1, Nat.succ_lt_succ hn⟩ := by
              rcases ha with ⟨_, h2 | h2⟩ | ⟨_, hx⟩
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exfalso; have := congrArg Fin.val h2; simp at this
              · exact Fin.succ_injective _ hx.symm
            have hy0 : y = 0 := by
              rcases hb with ⟨hy0, _⟩ | ⟨_, h0⟩
              · exact hy0
              · exact (Fin.succ_ne_zero y h0.symm).elim
            exact Or.inr ⟨hx1, hy0⟩
        · rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩)
          · subst hx0
            subst hy1
            refine ⟨0, ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩, ?_, ?_, ?_⟩
            · simp only [zigzagGraph_isLink, zigzagEnds]
              congr 1
            · exact (hproj_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
            · exact (hproj_iff _ ⟨1, Nat.succ_lt_succ hn⟩).mpr
                (Or.inr ⟨by simp [Fin.ext_iff], rfl⟩)
          · subst hx1
            subst hy0
            refine ⟨⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hn)⟩, 0, ?_, ?_, ?_⟩
            · simp only [zigzagGraph_isLink, zigzagEnds]
              exact Sym2.eq_swap.trans (by congr 1)
            · exact (hproj_iff _ ⟨1, Nat.succ_lt_succ hn⟩).mpr
                (Or.inr ⟨by simp [Fin.ext_iff], rfl⟩)
            · exact (hproj_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
      | inr f =>
        simp only [zigzagDoubleGraph_isLink, zigzagDoubleEnds, fanContractEdgeMap]
        refine ⟨?_, fun hf ↦ ?_⟩
        · rintro ⟨a, b, hab, ha, hb⟩
          have ha_ne0 : a ≠ 0 := by
            intro ha0
            subst ha0
            simp only [zigzagGraph_isLink] at hab
            cases f with
            | inl i =>
              simp only [fanShiftEdge, zigzagEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
                have := congrArg Fin.val h0 <;> simp at this
            | inr j =>
              simp only [fanShiftEdge, zigzagEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
                have := congrArg Fin.val h0 <;> simp at this
          have hb_ne0 : b ≠ 0 := by
            intro hb0
            subst hb0
            simp only [zigzagGraph_isLink] at hab
            cases f with
            | inl i =>
              simp only [fanShiftEdge, zigzagEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
                have := congrArg Fin.val h0 <;> simp at this
            | inr j =>
              simp only [fanShiftEdge, zigzagEnds, Sym2.eq_iff] at hab
              rcases hab with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
                have := congrArg Fin.val h0 <;> simp at this
          have ha_eq : a = x.succ := by
            rcases (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ a) x.succ).mp ha with
              h | ⟨h0, _⟩ | ⟨_, h0⟩
            · exact h
            · exact (ha_ne0 h0).elim
            · exact (Fin.succ_ne_zero x h0).elim
          have hb_eq : b = y.succ := by
            rcases (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ b) y.succ).mp hb with
              h | ⟨h0, _⟩ | ⟨_, h0⟩
            · exact h
            · exact (hb_ne0 h0).elim
            · exact (Fin.succ_ne_zero y h0).elim
          rw [ha_eq, hb_eq, ← fanShiftEdge_isLink_zigzag_succ] at hab
          exact hab
        · rw [← zigzagGraph_isLink, fanShiftEdge_isLink_zigzag_succ] at hf
          exact ⟨x.succ, y.succ, hf, rfl, rfl⟩)

/-- First coupled deletion–contraction recurrence for zigzag graphs:
$\tau(\Delta_{n+1}) = \tau(\Delta'_n) + \tau(\Delta_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_zigzagGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    (zigzagGraph (n + 1)).spanningTreeCount =
      (zigzagDoubleGraph n).spanningTreeCount + (zigzagGraph n).spanningTreeCount := by
  let e₀ : Fin (n + 1) ⊕ Fin n := Sum.inl 0
  have hρ : (zigzagGraph (n + 1)).IsLink e₀ 0 (1 : Fin (n + 2)) := zigzagGraph_firstEdge_isLink n
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ Fin.zero_ne_one), add_comm]
  congr 1
  · exact (Iso.spanningTreeCount_eq (zigzagContractEdgeIso hn)).symm
  · have hdeg0 : ((zigzagGraph (n + 1)).deleteEdges {e₀}).degree 0 = 1 := by
      have hinc : ((zigzagGraph (n + 1)).deleteEdges {e₀}).incidenceSet 0 = {Sum.inr ⟨0, hn⟩} := by
        ext f
        simp only [Graph.incidenceSet, mem_ofPred_eq, mem_singleton_iff]
        rw [Graph.Inc]
        cases f with
        | inl i =>
          refine ⟨fun ⟨y, hlink⟩ ↦ ?_, fun h ↦ by cases h⟩
          rw [Graph.deleteEdges_isLink, mem_singleton_iff] at hlink
          obtain ⟨hlink, hi0⟩ := hlink
          simp only [zigzagGraph_isLink, zigzagEnds, Sym2.eq_iff] at hlink
          rcases hlink with ⟨h0i, _⟩ | ⟨h0i, _⟩
          · exact False.elim (hi0 (congrArg Sum.inl (by
              ext; simpa using (congrArg Fin.val h0i).symm)))
          · exfalso
            have := congrArg Fin.val h0i
            simp at this
        | inr j =>
          refine ⟨fun ⟨y, hlink⟩ ↦ ?_, fun hj ↦ ?_⟩
          · rw [Graph.deleteEdges_isLink] at hlink
            have hlink1 := hlink.1
            simp only [zigzagGraph_isLink, zigzagEnds, Sym2.eq_iff] at hlink1
            simp only [Sum.inr.injEq]
            rcases hlink1 with ⟨h0j, _⟩ | ⟨h0j, _⟩
            · ext
              simpa using (congrArg Fin.val h0j).symm
            · exfalso
              have := congrArg Fin.val h0j
              simp at this
          · cases hj
            refine ⟨⟨2, by omega⟩, ?_⟩
            rw [Graph.deleteEdges_isLink, mem_singleton_iff]
            refine ⟨?_, by simp⟩
            simp only [zigzagGraph_isLink, zigzagEnds]
            congr 1
      have hloop0 : ((zigzagGraph (n + 1)).deleteEdges {e₀}).loopSet 0 = ∅ := by
        ext f
        simp only [Graph.loopSet, Graph.IsLoopAt, Graph.deleteEdges_isLink, mem_singleton_iff,
          mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hlink _
        cases f with
        | inl i =>
          simp only [zigzagGraph_isLink, zigzagEnds, Sym2.eq_iff] at hlink
          rcases hlink with ⟨h0i, h0i'⟩ | ⟨h0i', h0i⟩ <;>
            have h1 := congrArg Fin.val h0i <;> have h2 := congrArg Fin.val h0i' <;> simp at h1 h2
        | inr j =>
          simp only [zigzagGraph_isLink, zigzagEnds, Sym2.eq_iff] at hlink
          rcases hlink with ⟨_, h0j⟩ | ⟨h0j, _⟩ <;>
            have := congrArg Fin.val h0j <;> simp at this
      rw [((zigzagGraph (n + 1)).deleteEdges {e₀}).degree_eq_ncard_add_ncard_of_finite 0,
        hinc, hloop0, Set.ncard_singleton, Set.ncard_empty]
    rw [spanningTreeCount_delete_leaf (mem_univ (0 : Fin (n + 2))) hdeg0
      (two_le_ncard_deleteEdges_fin (zigzagGraph (n + 1)) rfl {e₀})]
    exact (Iso.spanningTreeCount_eq (zigzagDeleteLeafIso hn)).symm

private noncomputable def zigzagDoubleContractIso {n : ℕ} (hn : 1 ≤ n) :
    (zigzagDoubleGraph n).Iso
      (((zigzagDoubleGraph (n + 1)).contractEdges {Sum.inl ()}).deleteEdges
        {Sum.inr (Sum.inl 0)}) :=
  doubleContractDeleteLoopIso (zigzagGraph (n + 1)) (zigzagDoubleGraph (n + 1)) rfl rfl rfl rfl
    (zigzagDoubleGraph n) rfl rfl (zigzagGraph_firstEdge_isLink n)
    (zigzagDoubleGraph_extraEdge_isLink n) (fun _ _ _ ↦ Iff.rfl)
    (Fin.succ : Fin (n + 1) → Fin (n + 1 + 1)) (Fin.succ_injective _) fin_succ_mem_iff
    ⟨0, by apply Fin.ext; simp⟩
    (fanContractEdgeMap hn) (fanContractEdgeMap_injective hn)
    (fanContractEdgeMap_range_iff hn) (zigzagContractEdgeIso hn)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Second coupled deletion–contraction recurrence for zigzag graphs:
$\tau(\Delta'_{n+1}) = \tau(\Delta_{n+1}) + \tau(\Delta'_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_zigzagDoubleGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    (zigzagDoubleGraph (n + 1)).spanningTreeCount =
      (zigzagGraph (n + 1)).spanningTreeCount + (zigzagDoubleGraph n).spanningTreeCount := by
  let H := zigzagDoubleGraph (n + 1)
  let e_extra : Unit ⊕ (Fin (n + 1) ⊕ Fin n) := Sum.inl ()
  let e_loop : Unit ⊕ (Fin (n + 1) ⊕ Fin n) := Sum.inr (Sum.inl 0)
  have hρ : H.IsLink e_extra 0 (1 : Fin (n + 2)) := zigzagDoubleGraph_extraEdge_isLink n
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ Fin.zero_ne_one)]
  congr 1
  · exact (Iso.spanningTreeCount_eq (zigzagDoubleDeleteExtraIso n)).symm
  · have hloop : (H.contractEdges {e_extra}).IsLoopAt e_loop
        (H.contractProj {e_extra} 0) := by
      rw [Graph.IsLoopAt, Graph.contractEdges_isLink, mem_singleton_iff]
      refine ⟨(0 : Fin (n + 2)), (1 : Fin (n + 2)), ?_, by simp [e_loop, e_extra], rfl, ?_⟩
      · simp only [H, zigzagDoubleGraph_isLink, zigzagDoubleEnds, zigzagEnds]
        congr 1
      · exact (contractProj_singleton_eq_iff_of_isLink hρ (mem_univ (1 : Fin (n + 2))) 0).mpr
          (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [spanningTreeCount_delete_loop hloop]
    exact (Iso.spanningTreeCount_eq (zigzagDoubleContractIso hn)).symm

private theorem spanningTreeCount_zigzag_and_double_eq_fan {n : ℕ} (hn : 1 ≤ n) :
    (zigzagGraph n).spanningTreeCount = (fanGraph n).spanningTreeCount ∧
      (zigzagDoubleGraph n).spanningTreeCount = (fanDoubleGraph n).spanningTreeCount := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨by rw [spanningTreeCount_zigzagGraph_one, spanningTreeCount_fanGraph_one],
      by rw [spanningTreeCount_zigzagDoubleGraph_one, spanningTreeCount_fanDoubleGraph_one]⟩
  | succ k hk ih =>
    have hzig : (zigzagGraph (k + 1)).spanningTreeCount = (fanGraph (k + 1)).spanningTreeCount := by
      rw [spanningTreeCount_zigzagGraph_succ hk, ih.2, ih.1, ← spanningTreeCount_fanGraph_succ hk]
    exact ⟨hzig, by rw [spanningTreeCount_zigzagDoubleGraph_succ hk, hzig, ih.2,
      ← spanningTreeCount_fanDoubleGraph_succ hk]⟩

/-- **Section 3, Exercise 1 (`trees.tex`, line 328)**:
The zigzag graph $\Delta_n$ has the same number of spanning trees as the fan $\Theta_n$:
$\tau(\Delta_n) = \tau(\Theta_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_zigzagGraph_eq_fanGraph {n : ℕ} (hn : 1 ≤ n) :
    (zigzagGraph n).spanningTreeCount = (fanGraph n).spanningTreeCount :=
  (spanningTreeCount_zigzag_and_double_eq_fan hn).1

/-- **Section 3, Exercise 1 (`trees.tex`, line 328)**:
$\tau(\Delta_n) = F_{2n}$ for all $n \ge 1$. -/
theorem spanningTreeCount_zigzagGraph_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    (zigzagGraph n).spanningTreeCount = Nat.fib (2 * n) :=
  (spanningTreeCount_zigzagGraph_eq_fanGraph hn).trans (spanningTreeCount_fanGraph_eq_fib hn)

end ZigzagGraphs

end Papers.arxiv_1803_03749
