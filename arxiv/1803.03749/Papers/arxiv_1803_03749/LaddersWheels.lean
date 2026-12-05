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
public import Papers.arxiv_1803_03749.Fans
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spanning Trees in Ladders and Wheels (§3, Part 2)

Formalization of the second half of Section 3 of Anton Petrunin's *"Counting trees in a graph"*
(`arXiv:1803.03749v1`, `trees.tex` lines 333–388), developed on canonical multigraph carriers
under standard Lean axioms:

- **Ladders $\Lambda_n$, capped ladders $\Lambda'_n$, and double-top ladders $\Lambda''_n$**
  (`pics/a1-4.eps`, `pics/lestnitza-shtrih.eps`): coupled recurrences
  `b_{n+1} = b_n + b'_n`, `b'_n = b_n + b''_n`, `b''_{n+1} = b_{n+1} + b'_n`, second-order
  recurrence `b_{n+2} + b_n = 4 * b_{n+1}`, and initial values `1, 4, 15, 56, 209, 780, 2911`.
- **Wheels $\Phi_n$ and Lucas numbers $L_n$ (`pics/kolesa.eps`)**: base values `c_1 = 1` and
  `c_2 = 5`, Petrunin's identity `c_{n+1} - a_{n+1} = c_n + a_n`, recurrence
  `c_{n+1} = 4 c_n - 4 c_{n-1} + c_{n-2}`, Lucas numbers `L_n`, and closed form
  `c_n = F_{2n+1} + F_{2n-1} - 2 = L_{2n} - 2`.
-/

public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_1803_03749

/-! ### 1. Reusable Deletion & Contraction Isomorphism Helpers -/

section GraphHelpers

private lemma exists_sym2_eq_pair_iff {α : Type*} (u₁ u₂ : α) (P Q : α → Prop) :
    (∃ a b, s(a, b) = s(u₁, u₂) ∧ P a ∧ Q b) ↔ (P u₁ ∧ Q u₂) ∨ (P u₂ ∧ Q u₁) := by
  simp only [Sym2.eq_iff]
  exact ⟨by
      rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha, hb⟩
      exacts [Or.inl ⟨ha, hb⟩, Or.inr ⟨ha, hb⟩],
    by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨u₁, u₂, Or.inl ⟨rfl, rfl⟩, h1, h2⟩, ⟨u₂, u₁, Or.inr ⟨rfl, rfl⟩, h1, h2⟩]⟩

private lemma sym2_exists_iff {α : Type*} (u v : α) (R : α → α → Prop) :
    (∃ a b, s(a, b) = s(u, v) ∧ R a b) ↔ R u v ∨ R v u := by
  simp only [Sym2.eq_iff]
  exact ⟨by rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩; exacts [Or.inl h, Or.inr h],
    by rintro (h | h); exacts [⟨u, v, Or.inl ⟨rfl, rfl⟩, h⟩, ⟨v, u, Or.inr ⟨rfl, rfl⟩, h⟩]⟩

private lemma contractProj_singleton_eq_iff {α β : Type*} {G : Graph α β} {ρ : β}
    {w u : α} (hρ : G.IsLink ρ w u) {x : α} (hx : x ∈ V(G)) (y : α) :
    G.contractProj {ρ} x = G.contractProj {ρ} y ↔ x = y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]; constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ e he p ih =>
      have hab : (a = w ∧ b = u) ∨ (a = u ∧ b = w) := by
        rw [Graph.restrict_isLink, mem_singleton_iff] at he
        obtain ⟨heρ, hlink⟩ := he; subst heρ; exact hlink.eq_and_eq_or_eq_and_eq hρ
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with rfl | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
      exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl h₁.symm, Or.inl rfl,
        Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl, Or.inl h₁.symm]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [Graph.Reachable.refl hx,
      Graph.IsLink.reachable (e := ρ) (by rw [Graph.restrict_isLink]; exact ⟨mem_singleton ρ, hρ⟩),
      Graph.IsLink.reachable (e := ρ)
        (by rw [Graph.restrict_isLink]; exact ⟨mem_singleton ρ, hρ.symm⟩)]

private lemma contractProj_eq_iota_iff {α α' β : Type*} {G : Graph α β} (hVG : V(G) = Set.univ)
    {ρ : β} {w u : α} (hρ : G.IsLink ρ w u) (hwu : w ≠ u) (ι : α' → α)
    (hinj : Function.Injective ι) (hrange : ∀ a, a ≠ w ↔ a ∈ Set.range ι) (x₀ : α')
    (hx₀ : ι x₀ = u) (a : α) (x : α') :
    G.contractProj {ρ} a = G.contractProj {ρ} (ι x) ↔
      (x = x₀ ∧ (a = w ∨ a = u)) ∨ (x ≠ x₀ ∧ a = ι x) := by
  rw [contractProj_singleton_eq_iff hρ (hVG ▸ mem_univ a)]
  by_cases hxx₀ : x = x₀
  · subst hxx₀; rw [hx₀]
    exact ⟨by rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, h⟩); exacts [Or.inl ⟨rfl, Or.inr rfl⟩,
        Or.inl ⟨rfl, Or.inl rfl⟩, (hwu h.symm).elim],
      by rintro (⟨_, rfl | rfl⟩ | ⟨hne, _⟩); exacts [Or.inr (Or.inl ⟨rfl, rfl⟩),
        Or.inl rfl, (hne rfl).elim]⟩
  · have hxu : ι x ≠ u := fun h ↦ hxx₀ (hinj (h.trans hx₀.symm))
    have hxw : ι x ≠ w := (hrange (ι x)).mpr (Set.mem_range_self x)
    exact ⟨by rintro (rfl | ⟨_, hu⟩ | ⟨_, hw⟩); exacts [Or.inr ⟨hxx₀, rfl⟩,
        (hxu hu).elim, (hxw hw).elim],
      by rintro (⟨hx0, _⟩ | ⟨_, rfl⟩); exacts [(hxx₀ hx0).elim, Or.inl rfl]⟩

private def univSetEquiv {γ : Type*} {S : Set γ} (hS : S = Set.univ) : γ ≃ S :=
  ⟨fun x ↦ ⟨x, hS ▸ mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def univIsoOfEquiv {α' β' α₀ β₀ : Type*} {G : Graph α' β'}
    (hVG : V(G) = Set.univ) (hEG : E(G) = Set.univ) {H : Graph α₀ β₀}
    (φV : α' ≃ V(H)) (φE : β' ≃ E(H))
    (hlink : ∀ (e : β') (x y : α'), H.IsLink (φE e).1 (φV x).1 (φV y).1 ↔ G.IsLink e x y) :
    G.Iso H where
  vertexEquiv := ⟨fun x ↦ φV x.1, fun y ↦ ⟨φV.symm y, hVG ▸ mem_univ _⟩,
    fun x ↦ Subtype.ext (φV.symm_apply_apply x.1), fun y ↦ φV.apply_symm_apply y⟩
  edgeEquiv := ⟨fun e ↦ φE e.1, fun f ↦ ⟨φE.symm f, hEG ▸ mem_univ _⟩,
    fun e ↦ Subtype.ext (φE.symm_apply_apply e.1), fun f ↦ φE.apply_symm_apply f⟩
  map_isLink_iff e x y := hlink e.1 x.1 y.1

private noncomputable def setEquivOfRange {γ γ' : Type*} {S : Set γ}
    (f : γ' → γ) (hinj : Function.Injective f) (hrange : ∀ a, a ∈ S ↔ a ∈ Set.range f) :
    γ' ≃ S :=
  Equiv.ofBijective (fun x ↦ ⟨f x, (hrange (f x)).mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨x, hx⟩ := (hrange y.1).mp y.2; exact ⟨x, Subtype.ext hx⟩⟩

@[simp] private lemma setEquivOfRange_apply {γ γ' : Type*} {S : Set γ}
    (f : γ' → γ) (hinj : Function.Injective f) (hrange : ∀ a, a ∈ S ↔ a ∈ Set.range f) (x : γ') :
    (setEquivOfRange f hinj hrange x).1 = f x :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ x)

private noncomputable def univDeleteEdgeIso {α β β' : Type*}
    {G : Graph α β'} (hVG : V(G) = Set.univ) (hEG : E(G) = Set.univ)
    {H : Graph α β} (hVH : V(H) = Set.univ) (ρ : β) (φE : β' → β)
    (hinj : Function.Injective φE) (hrange : ∀ e, e ∈ E(H) ∧ e ≠ ρ ↔ e ∈ Set.range φE)
    (hlink : ∀ (e : β') (x y : α), H.IsLink (φE e) x y ↔ G.IsLink e x y) :
    G.Iso (H.deleteEdges {ρ}) :=
  univIsoOfEquiv hVG hEG (univSetEquiv hVH)
    (setEquivOfRange φE hinj (fun e ↦ by simpa [Graph.edgeSet_deleteEdges] using hrange e))
    (fun e x y ↦ by
      rw [Graph.deleteEdges_isLink, mem_singleton_iff, setEquivOfRange_apply]
      have hne : φE e ≠ ρ := ((hrange (φE e)).mpr ⟨e, rfl⟩).2
      exact ⟨fun h ↦ (hlink e x y).mp h.1, fun h ↦ ⟨(hlink e x y).mpr h, hne⟩⟩)

private noncomputable def contractEdgeVertexEquiv {α α' β : Type*}
    {G : Graph α β} {ρ : β} {w u : α} (hρ : G.IsLink ρ w u)
    (ι : α' → α) (hinj : Function.Injective ι)
    (hrange : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι) (hu_mem : u ∈ Set.range ι) :
    α' ≃ V(G.contractEdges {ρ}) :=
  Equiv.ofBijective
    (fun v ↦ ⟨G.contractProj {ρ} (ι v),
      Graph.contractProj_mem_vertexSet ((hrange (ι v)).mpr ⟨v, rfl⟩).1⟩)
    ⟨fun v₁ v₂ h ↦ by
      have hv₁ := (hrange (ι v₁)).mpr ⟨v₁, rfl⟩; have hv₂ := (hrange (ι v₂)).mpr ⟨v₂, rfl⟩
      rcases (contractProj_singleton_eq_iff hρ hv₁.1 (ι v₂)).mp (congrArg Subtype.val h) with
        heq | ⟨hw₁, _⟩ | ⟨_, hw₂⟩
      exacts [hinj heq, (hv₁.2 hw₁).elim, (hv₂.2 hw₂).elim],
    fun z ↦ by
      obtain ⟨a, haV, haz⟩ := by simpa [Graph.vertexSet_contractEdges] using z.2
      by_cases haw : a = w
      · rw [haw] at haz; obtain ⟨u', hu'⟩ := hu_mem; refine ⟨u', Subtype.ext ?_⟩
        dsimp only; rw [hu']
        exact ((contractProj_singleton_eq_iff hρ hρ.right_mem w).mpr
          (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans haz
      · obtain ⟨v, hv⟩ := (hrange a).mp ⟨haV, haw⟩
        refine ⟨v, Subtype.ext ?_⟩; dsimp only; rw [hv, haz]⟩

@[simp] private lemma contractEdgeVertexEquiv_apply {α α' β : Type*}
    {G : Graph α β} {ρ : β} {w u : α} (hρ : G.IsLink ρ w u)
    (ι : α' → α) (hinj : Function.Injective ι)
    (hrange : ∀ x, x ∈ V(G) ∧ x ≠ w ↔ x ∈ Set.range ι)
    (hu_mem : u ∈ Set.range ι) (v : α') :
    (contractEdgeVertexEquiv hρ ι hinj hrange hu_mem v).1 = G.contractProj {ρ} (ι v) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ v)

private noncomputable def univContractEdgeIso {α β α' β' : Type*}
    {G : Graph α β} (hVG : V(G) = Set.univ) (hEG : E(G) = Set.univ)
    {G' : Graph α' β'} (hVG' : V(G') = Set.univ) (hEG' : E(G') = Set.univ)
    {ρ : β} {w u : α} (hρ : G.IsLink ρ w u) (hwu : w ≠ u)
    (ι : α' → α) (hinjV : Function.Injective ι) (hrangeV : ∀ a, a ≠ w ↔ a ∈ Set.range ι)
    (x₀ : α') (hx₀ : ι x₀ = u)
    (φE : β' → β) (hinjE : Function.Injective φE) (hrangeE : ∀ e, e ≠ ρ ↔ e ∈ Set.range φE)
    (hlink : ∀ (e : β') (x y : α'),
      (∃ a b, G.IsLink (φE e) a b ∧
        ((x = x₀ ∧ (a = w ∨ a = u)) ∨ (x ≠ x₀ ∧ a = ι x)) ∧
        ((y = x₀ ∧ (b = w ∨ b = u)) ∨ (y ≠ x₀ ∧ b = ι y))) ↔ G'.IsLink e x y) :
    G'.Iso (G.contractEdges {ρ}) :=
  univIsoOfEquiv hVG' hEG'
    (contractEdgeVertexEquiv hρ ι hinjV
      (fun a ↦ by simpa [hVG] using hrangeV a) (Set.mem_range.mpr ⟨x₀, hx₀⟩))
    (setEquivOfRange φE hinjE
      (fun f ↦ by simpa [Graph.edgeSet_contractEdges, hEG] using hrangeE f))
    (fun e x y ↦ by
      rw [Graph.contractEdges_isLink, mem_singleton_iff, setEquivOfRange_apply,
        contractEdgeVertexEquiv_apply, contractEdgeVertexEquiv_apply]
      have hne : φE e ≠ ρ := (hrangeE (φE e)).mpr (Set.mem_range_self e)
      refine (exists_congr fun a ↦ exists_congr fun b ↦ ?_).trans (hlink e x y)
      rw [contractProj_eq_iota_iff hVG hρ hwu ι hinjV hrangeV x₀ hx₀ a x,
        contractProj_eq_iota_iff hVG hρ hwu ι hinjV hrangeV x₀ hx₀ b y]
      simp only [ne_eq, hne, not_false_eq_true, true_and])

private noncomputable def contractParallelEdgeIso {α β α' β' : Type*}
    {G : Graph α β} {H : Graph α (Unit ⊕ β)} (hVH : V(H) = Set.univ) (hEH : E(H) = Set.univ)
    {G' : Graph α' β'} (hVG' : V(G') = Set.univ) (hEG' : E(G') = Set.univ)
    {e₀ : β} {w u : α} (hρH : H.IsLink (Sum.inl ()) w u) (hwu : w ≠ u)
    (hlink_inr : ∀ (e : β) (x y : α), H.IsLink (Sum.inr e) x y ↔ G.IsLink e x y)
    (ι : α' → α) (hinjV : Function.Injective ι) (hrangeV : ∀ a, a ≠ w ↔ a ∈ Set.range ι)
    (x₀ : α') (hx₀ : ι x₀ = u)
    (φE : β' → β) (hinjE : Function.Injective φE) (hrangeE : ∀ e, e ≠ e₀ ↔ e ∈ Set.range φE)
    (hlink : ∀ (e : β') (x y : α'),
      (∃ a b, G.IsLink (φE e) a b ∧
        ((x = x₀ ∧ (a = w ∨ a = u)) ∨ (x ≠ x₀ ∧ a = ι x)) ∧
        ((y = x₀ ∧ (b = w ∨ b = u)) ∨ (y ≠ x₀ ∧ b = ι y))) ↔ G'.IsLink e x y) :
    G'.Iso ((H.contractEdges {Sum.inl ()}).deleteEdges {Sum.inr e₀}) :=
  let eE := setEquivOfRange (Sum.inr ∘ φE) (fun _ _ h ↦ hinjE (Sum.inr.inj h)) fun a ↦ by
    simp only [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges, hEH, mem_sdiff,
      mem_univ, mem_singleton_iff, true_and, mem_range, Function.comp_apply]
    cases a with
    | inl _ => simp
    | inr g => simp only [Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and]; exact hrangeE g
  let hrangeV' : ∀ a, a ∈ V(H) ∧ a ≠ w ↔ a ∈ Set.range ι := fun a ↦ by simpa [hVH] using hrangeV a
  let eV := (contractEdgeVertexEquiv hρH ι hinjV hrangeV' ⟨x₀, hx₀⟩).trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp [Graph.vertexSet_deleteEdges])
  univIsoOfEquiv hVG' hEG' eV eE fun e x y ↦ by
    have heE : (eE e).1 = Sum.inr (φE e) := setEquivOfRange_apply (Sum.inr ∘ φE) _ _ e
    have heV (z : α') : (eV z).1 = H.contractProj {Sum.inl ()} (ι z) :=
      contractEdgeVertexEquiv_apply hρH ι hinjV hrangeV' ⟨x₀, hx₀⟩ z
    rw [Graph.deleteEdges_isLink, Graph.contractEdges_isLink, mem_singleton_iff,
      mem_singleton_iff, heE, heV x, heV y]
    have hne : φE e ≠ e₀ := (hrangeE (φE e)).mpr ⟨e, rfl⟩
    simp only [Sum.inr.injEq, hne, not_false_eq_true, reduceCtorEq, and_true, true_and]
    refine (exists_congr fun a ↦ exists_congr fun b ↦ ?_).trans (hlink e x y)
    rw [hlink_inr, contractProj_eq_iota_iff hVH hρH hwu ι hinjV hrangeV x₀ hx₀ a x,
      contractProj_eq_iota_iff hVH hρH hwu ι hinjV hrangeV x₀ hx₀ b y]

private lemma contractEdges_isLoopAt {α β : Type*} {H : Graph α β} {e₀ : β} (e : β) {w u : α}
    (hρ : H.IsLink e₀ w u) (he : e ≠ e₀) (hlink : H.IsLink e w u) :
    (H.contractEdges {e₀}).IsLoopAt e (H.contractProj {e₀} u) := by
  rw [Graph.IsLoopAt, Graph.contractEdges_isLink, mem_singleton_iff]
  exact ⟨w, u, hlink, he,
    (contractProj_singleton_eq_iff hρ hρ.left_mem u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩

private lemma not_isLoopAt_of_isLink_ne {α β : Type*} {G : Graph α β} {e : β} {w u : α}
    (hρ : G.IsLink e w u) (hwu : w ≠ u) (x : α) : ¬ G.IsLoopAt e x := fun hx ↦ by
  rcases hρ.eq_and_eq_or_eq_and_eq hx with ⟨hxw, hxu⟩ | ⟨hxw, hxu⟩ <;>
    exact hwu (hxw.trans hxu.symm)

private lemma isTree_of_edgeSet_empty {α β : Type*} {G : Graph α β} {v₀ : α}
    (hv₀ : v₀ ∈ V(G)) (hE : E(G) = ∅) (hsub : ∀ x ∈ V(G), ∀ y ∈ V(G), x = y) : G.IsTree := by
  rw [Graph.isTree_def]; refine ⟨?_, Graph.isForest_def.mpr fun x c hc ↦ ?_⟩
  · rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨v₀, hv₀⟩, fun x y _ _ ↦ ?_⟩
    have hxy := hsub x ‹_› y ‹_›; subst hxy; exact Graph.Reachable.refl ‹_›
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ _ _ f hf _ => have hfE : f ∈ E(G) := hf.edge_mem; rw [hE] at hfE; exact hfE

private theorem spanningTreeCount_contract_delete_eq_one {α β : Type*} {H : Graph α β}
    (hVH : V(H) = Set.univ) (hEH : E(H) = Set.univ) {e₀ : β} {w u : α}
    (hρ : H.IsLink e₀ w u) (hVpair : ∀ a : α, a = w ∨ a = u)
    {S : Set β} (hS : ∀ f : β, f = e₀ ∨ f ∈ S) :
    ((H.contractEdges {e₀}).deleteEdges S).spanningTreeCount = 1 :=
  spanningTreeCount_eq_one_of_isTree (isTree_of_edgeSet_empty
    (Graph.contractProj_mem_vertexSet (hVH ▸ mem_univ w))
    (by ext f; simp only [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges, hEH, mem_sdiff,
          mem_univ, mem_singleton_iff, true_and, mem_empty_iff_false, iff_false, not_and]
        rcases hS f with rfl | hfS
        · exact fun h ↦ (h rfl).elim
        · exact fun _ h ↦ h hfS)
    (fun x hx y hy ↦ by
      simp only [Graph.vertexSet_deleteEdges, Graph.vertexSet_contractEdges, hVH, mem_univ,
        true_and, Set.mem_image] at hx hy
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      have hwu := (contractProj_singleton_eq_iff hρ (hVH ▸ mem_univ w) u).mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rcases hVpair a with rfl | rfl <;> rcases hVpair b with rfl | rfl
      exacts [rfl, hwu, hwu.symm, rfl]))

end GraphHelpers

/-! ### 2. Ladders $\Lambda_n$, Capped Ladders $\Lambda'_n$, and Double-Top Ladders $\Lambda''_n$
(`trees.tex` lines 333–364) -/

section Ladders

/-- Endpoint pair of each edge in the $n$-rung ladder graph $\Lambda_n$ (`pics/a1-4.eps`):
- `Sum.inl i` (`i : Fin n`): rung joining `(0, i)` and `(1, i)`.
- `Sum.inr (s, j)` (`s : Fin 2`, `j : Fin (n - 1)`): rail joining `(s, j)` and `(s, j + 1)`. -/
@[expose] def ladderEnds (n : ℕ) : Fin n ⊕ (Fin 2 × Fin (n - 1)) → Sym2 (Fin 2 × Fin n)
  | Sum.inl i => s((0, i), (1, i))
  | Sum.inr (s, j) => s((s, ⟨j.1, by omega⟩), (s, ⟨j.1 + 1, by omega⟩))

/-- The $n$-rung ladder multigraph $\Lambda_n$ on `2n` vertices `Fin 2 × Fin n`
(`trees.tex`, line 334; `pics/a1-4.eps`). -/
@[expose] def ladderGraph (n : ℕ) : Graph (Fin 2 × Fin n) (Fin n ⊕ (Fin 2 × Fin (n - 1))) :=
  sym2Graph (ladderEnds n)

/-- Endpoint pair of each edge in the capped ladder $\Lambda'_n$ (`pics/lestnitza-shtrih.eps` left):
`Sum.inl s` (`s : Fin 2`) joins the apex vertex `none` to `some (s, ⟨n - 1, _⟩)`, and `Sum.inr e`
embeds the edges of `ladderGraph n` into `Option (Fin 2 × Fin n)`. -/
@[expose] def ladderCapEnds : (n : ℕ) →
    Fin 2 ⊕ (Fin n ⊕ (Fin 2 × Fin (n - 1))) → Sym2 (Option (Fin 2 × Fin n))
  | 0, Sum.inl _ => s(none, none)
  | 0, Sum.inr e => Sym2.map Option.some (ladderEnds 0 e)
  | m + 1, Sum.inl s => s(none, some (s, ⟨m, Nat.lt_succ_self m⟩))
  | m + 1, Sum.inr e => Sym2.map Option.some (ladderEnds (m + 1) e)

/-- The capped ladder multigraph $\Lambda'_n$ obtained from $\Lambda_n$ by adjoining an apex
vertex joined to both top vertices (`trees.tex`, line 363; `pics/lestnitza-shtrih.eps` left). -/
@[expose] def ladderCapGraph (n : ℕ) :
    Graph (Option (Fin 2 × Fin n)) (Fin 2 ⊕ (Fin n ⊕ (Fin 2 × Fin (n - 1)))) :=
  sym2Graph (ladderCapEnds n)

/-- The double-top ladder multigraph $\Lambda''_n$ obtained from $\Lambda_n$ by adding a second
parallel top rung (`trees.tex`, line 363; `pics/lestnitza-shtrih.eps` right). -/
@[expose] def ladderDoubleTopGraph (n : ℕ) :
    Graph (Fin 2 × Fin n) (Unit ⊕ (Fin n ⊕ (Fin 2 × Fin (n - 1)))) where
  vertexSet := Set.univ
  edgeSet := match n with | 0 => Set.range Sum.inr | _ + 1 => Set.univ
  IsLink e x y := match n, e with
    | 0, Sum.inl _ => False
    | 0, Sum.inr f => s(x, y) = ladderEnds 0 f
    | m + 1, Sum.inl _ =>
      s(x, y) = s((0, ⟨m, Nat.lt_succ_self m⟩), (1, ⟨m, Nat.lt_succ_self m⟩))
    | m + 1, Sum.inr f => s(x, y) = ladderEnds (m + 1) f
  isLink_symm e _ := by
    cases n with
    | zero => cases e <;>
        exact { symm _ _ h := by first | exact False.elim h | exact Sym2.eq_swap.trans h }
    | succ m => cases e <;> exact { symm _ _ h := Sym2.eq_swap.trans h }
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    cases n <;> cases e
    · exact False.elim h
    all_goals rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    cases n with
    | zero => cases e with
      | inl _ => simp
      | inr f => exact Fin.elim0 (f.elim id (fun p ↦ p.2))
    | succ m => cases e with
      | inl _ =>
        exact ⟨fun _ ↦ ⟨(0, ⟨m, Nat.lt_succ_self m⟩), (1, ⟨m, Nat.lt_succ_self m⟩), rfl⟩,
          fun _ ↦ mem_univ _⟩
      | inr f =>
        exact ⟨fun _ ↦ ((ladderGraph (m + 1)).edge_mem_iff_exists_isLink f).mp (mem_univ f),
          fun _ ↦ mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] private lemma ladderGraph_vertexSet (n : ℕ) : V(ladderGraph n) = Set.univ := rfl
@[simp] private lemma ladderGraph_edgeSet (n : ℕ) : E(ladderGraph n) = Set.univ := rfl
@[simp] private lemma ladderGraph_isLink (n : ℕ) (e : Fin n ⊕ (Fin 2 × Fin (n - 1)))
    (x y : Fin 2 × Fin n) : (ladderGraph n).IsLink e x y ↔ s(x, y) = ladderEnds n e := Iff.rfl

@[simp] private lemma ladderCapGraph_vertexSet (n : ℕ) : V(ladderCapGraph n) = Set.univ := rfl
@[simp] private lemma ladderCapGraph_edgeSet (n : ℕ) : E(ladderCapGraph n) = Set.univ := rfl
@[simp] private lemma ladderCapGraph_isLink (n : ℕ)
    (e : Fin 2 ⊕ (Fin n ⊕ (Fin 2 × Fin (n - 1)))) (x y : Option (Fin 2 × Fin n)) :
    (ladderCapGraph n).IsLink e x y ↔ s(x, y) = ladderCapEnds n e := Iff.rfl

@[simp] private lemma ladderDoubleTopGraph_vertexSet (n : ℕ) :
    V(ladderDoubleTopGraph n) = Set.univ := rfl
@[simp] private lemma ladderDoubleTopGraph_succ_edgeSet (m : ℕ) :
    E(ladderDoubleTopGraph (m + 1)) = Set.univ := rfl

private lemma ladderGraph_one_isTree : (ladderGraph 1).IsTree := by
  rw [Graph.isTree_def]; refine ⟨?_, Graph.isForest_def.mpr fun x c hc ↦ ?_⟩
  · have h01 : (ladderGraph 1).IsLink (Sum.inl 0) (0, 0) (1, 0) := rfl
    rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨(0, 0), mem_univ _⟩, fun u v _ _ ↦ ?_⟩
    have hr : ∀ w : Fin 2 × Fin 1, (ladderGraph 1).Reachable (0, 0) w := by
      rintro ⟨s, i⟩; fin_cases s <;> fin_cases i
      exacts [Graph.Reachable.refl (mem_univ _), h01.reachable]
    exact (hr u).symm.trans (hr v)
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ e h p =>
      cases p with
      | nil =>
        rcases e with i | ⟨_, j⟩
        · fin_cases i
          exact not_isLoopAt_of_isLink_ne
            (rfl : (ladderGraph 1).IsLink (Sum.inl 0) (0, 0) (1, 0)) (by decide) x h
        · exact Fin.elim0 j
      | @cons _ z _ f hf q =>
        have hnd := ((Graph.Walk.isCycle_def _).mp hc).2.1
        rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        rcases e with i | ⟨_, j⟩ <;> rcases f with i' | ⟨_, j'⟩
        exacts [by fin_cases i; fin_cases i'; exact hnd.1 (Or.inl rfl),
          Fin.elim0 j', Fin.elim0 j, Fin.elim0 j]

/-- $\Lambda_1$ consists of two vertices joined by a single rung, so $\tau(\Lambda_1) = 1$
(`trees.tex`, line 359). -/
theorem spanningTreeCount_ladderGraph_one : (ladderGraph 1).spanningTreeCount = 1 :=
  spanningTreeCount_eq_one_of_isTree ladderGraph_one_isTree

private noncomputable def ladderDoubleTopDeleteExtraIso (m : ℕ) :
    (ladderGraph (m + 1)).Iso ((ladderDoubleTopGraph (m + 1)).deleteEdges {Sum.inl ()}) :=
  univDeleteEdgeIso rfl rfl rfl (Sum.inl ()) Sum.inr (fun _ _ h ↦ Sum.inr.inj h)
    (fun e ↦ by cases e <;> simp) (fun _ _ _ ↦ Iff.rfl)

/-- $\Lambda''_1$ consists of two vertices joined by two parallel rungs, so
$\tau(\Lambda''_1) = 2$. -/
theorem spanningTreeCount_ladderDoubleTopGraph_one :
    (ladderDoubleTopGraph 1).spanningTreeCount = 2 := by
  let H := ladderDoubleTopGraph 1
  have hρ : H.IsLink (Sum.inl ()) (0, 0) (1, 0) := rfl
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem (not_isLoopAt_of_isLink_ne hρ (by decide)),
    ← Iso.spanningTreeCount_eq (ladderDoubleTopDeleteExtraIso 0), spanningTreeCount_ladderGraph_one,
    spanningTreeCount_delete_loop (contractEdges_isLoopAt (Sum.inr (Sum.inl 0)) hρ (by simp) rfl),
    spanningTreeCount_contract_delete_eq_one rfl rfl hρ
      (by rintro ⟨s, i⟩; fin_cases s <;> fin_cases i <;> simp)
      (by rintro (_ | (i | ⟨_, j⟩))
          exacts [Or.inl rfl, by fin_cases i; exact Or.inr rfl, Fin.elim0 j])]

private def ladderCapVertexMap (n : ℕ) : Option (Fin 2 × Fin n) → Fin 2 × Fin (n + 1)
  | none => (1, ⟨n, Nat.lt_succ_self n⟩)
  | some (s, i) => (s, i.castSucc)

private lemma ladderCapVertexMap_injective (n : ℕ) :
    Function.Injective (ladderCapVertexMap n) := by
  intro x y h; cases x <;> cases y <;>
    simp only [ladderCapVertexMap, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
      reduceCtorEq] at h ⊢
  exacts [by omega, by omega,
    congrArg some (Prod.ext (Fin.ext h.1) (Fin.castSucc_injective _ (Fin.ext h.2)))]

private lemma ladderCapVertexMap_range_iff (n : ℕ) (a : Fin 2 × Fin (n + 1)) :
    a ≠ (0, ⟨n, Nat.lt_succ_self n⟩) ↔ a ∈ Set.range (ladderCapVertexMap n) := by
  rcases a with ⟨s, ⟨kv, hklt⟩⟩; by_cases hkn : kv = n
  · subst hkn; fin_cases s
    · refine ⟨fun h ↦ (h rfl).elim, fun ⟨x, hx⟩ ↦ ?_⟩; cases x with
      | none => simp [ladderCapVertexMap] at hx
      | some p =>
        simp only [ladderCapVertexMap, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at hx; omega
    · exact ⟨fun _ ↦ ⟨none, rfl⟩, fun _ h0 ↦ by simp at h0⟩
  · exact ⟨fun _ ↦ ⟨some (s, ⟨kv, by omega⟩), by simp [ladderCapVertexMap]⟩,
      fun ⟨_, _⟩ h0 ↦ (hkn (congrArg Fin.val (Prod.mk.inj h0).2)).elim⟩

private def ladderCapEdgeMap {n : ℕ} (hn : 1 ≤ n) :
    Fin 2 ⊕ (Fin n ⊕ (Fin 2 × Fin (n - 1))) → Fin (n + 1) ⊕ (Fin 2 × Fin n)
  | Sum.inl s => Sum.inr (s, ⟨n - 1, by omega⟩)
  | Sum.inr (Sum.inl i) => Sum.inl i.castSucc
  | Sum.inr (Sum.inr (s, j)) => Sum.inr (s, ⟨j.1, by omega⟩)

private lemma ladderCapEdgeMap_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (ladderCapEdgeMap hn) := by
  intro e₁ e₂ h; rcases e₁ with s₁ | (i₁ | ⟨s₁, j₁⟩) <;> rcases e₂ with s₂ | (i₂ | ⟨s₂, j₂⟩) <;>
    simp only [ladderCapEdgeMap, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_castSucc, reduceCtorEq] at h ⊢
  exacts [h.1, by omega, h, by omega, ⟨h.1, h.2⟩]

private lemma ladderCapEdgeMap_range_iff {n : ℕ} (hn : 1 ≤ n)
    (e : Fin (n + 1) ⊕ (Fin 2 × Fin n)) :
    e ≠ Sum.inl ⟨n, Nat.lt_succ_self n⟩ ↔ e ∈ Set.range (ladderCapEdgeMap hn) := by
  rcases e with ⟨iv, hilt⟩ | ⟨s, ⟨jv, hjlt⟩⟩
  · by_cases hin : iv = n
    · subst hin; refine ⟨fun h ↦ (h rfl).elim, fun ⟨f, hf⟩ ↦ ?_⟩
      rcases f with _ | (i' | ⟨_, _⟩) <;> simp [ladderCapEdgeMap, Fin.ext_iff] at hf; omega
    · exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inl ⟨iv, by omega⟩), by simp [ladderCapEdgeMap]⟩,
        fun ⟨_, _⟩ h0 ↦ (hin (congrArg Fin.val (Sum.inl.inj h0))).elim⟩
  · by_cases hjn : jv = n - 1
    · subst hjn; exact ⟨fun _ ↦ ⟨Sum.inl s, rfl⟩, fun _ h0 ↦ by cases h0⟩
    · exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inr (s, ⟨jv, by omega⟩)), by simp [ladderCapEdgeMap]⟩,
        fun _ h0 ↦ by cases h0⟩

private lemma ladderCapEnds_succ_inl (m : ℕ) (s : Fin 2) :
    ladderCapEnds (m + 1) (Sum.inl s) = s(none, some (s, ⟨m, Nat.lt_succ_self m⟩)) := rfl

private lemma ladderCapEnds_succ_inr (m : ℕ) (e : Fin (m + 1) ⊕ (Fin 2 × Fin m)) :
    ladderCapEnds (m + 1) (Sum.inr e) = Sym2.map Option.some (ladderEnds (m + 1) e) := rfl

private lemma ladderCapVertexMap_eq_pair_iff {n : ℕ} (x : Option (Fin 2 × Fin n))
    (s : Fin 2) (k : Fin (n + 1)) (hk : k.1 < n) :
    (x = none ∧ ((s, k) = (0, ⟨n, Nat.lt_succ_self n⟩) ∨
        (s, k) = (1, ⟨n, Nat.lt_succ_self n⟩))) ∨
      (x ≠ none ∧ (s, k) = ladderCapVertexMap n x) ↔ x = some (s, ⟨k.1, hk⟩) := by
  cases x with
  | none =>
    simp only [reduceCtorEq, false_and, ne_eq, not_true_eq_false, or_false, iff_false,
      Prod.mk.injEq, Fin.ext_iff]; omega
  | some p =>
    simp only [ladderCapVertexMap, reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and,
      false_or, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc]
    exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm),
      fun h ↦ ⟨congrArg (Fin.val ∘ Prod.fst) h.symm, congrArg (Fin.val ∘ Prod.snd) h.symm⟩⟩

private lemma ladderCapVertexMap_eq_top_iff {n : ℕ} (x : Option (Fin 2 × Fin n)) (s : Fin 2) :
    (x = none ∧ ((s, ⟨n, Nat.lt_succ_self n⟩) =
          ((0, ⟨n, Nat.lt_succ_self n⟩) : Fin 2 × Fin (n + 1)) ∨
        (s, ⟨n, Nat.lt_succ_self n⟩) =
          ((1, ⟨n, Nat.lt_succ_self n⟩) : Fin 2 × Fin (n + 1)))) ∨
      (x ≠ none ∧ (s, ⟨n, Nat.lt_succ_self n⟩) = ladderCapVertexMap n x) ↔ x = none := by
  cases x with
  | none => fin_cases s <;> simp
  | some p =>
    have := p.2.2
    simp only [ladderCapVertexMap, reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and,
      false_or, iff_false, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc]; omega

private lemma ladderContractTop_link_iff {n : ℕ} (hn : 1 ≤ n)
    (e : Fin 2 ⊕ (Fin n ⊕ (Fin 2 × Fin (n - 1)))) (x y : Option (Fin 2 × Fin n)) :
    (∃ a b, (ladderGraph (n + 1)).IsLink (ladderCapEdgeMap hn e) a b ∧
      ((x = none ∧ (a = (0, ⟨n, Nat.lt_succ_self n⟩) ∨ a = (1, ⟨n, Nat.lt_succ_self n⟩))) ∨
        (x ≠ none ∧ a = ladderCapVertexMap n x)) ∧
      ((y = none ∧ (b = (0, ⟨n, Nat.lt_succ_self n⟩) ∨ b = (1, ⟨n, Nat.lt_succ_self n⟩))) ∨
        (y ≠ none ∧ b = ladderCapVertexMap n y))) ↔ (ladderCapGraph n).IsLink e x y := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [ladderCapEdgeMap, ladderGraph_isLink, ladderEnds, ladderCapGraph_isLink]
    rcases e with s | (i | ⟨s, j⟩)
    · simp only [ladderCapEnds_succ_inl, Nat.add_sub_cancel]
      rw [exists_sym2_eq_pair_iff, Sym2.eq_iff,
        ladderCapVertexMap_eq_pair_iff x s ⟨m, by omega⟩ (Nat.lt_succ_self m),
        ladderCapVertexMap_eq_top_iff y s, ladderCapVertexMap_eq_top_iff x s,
        ladderCapVertexMap_eq_pair_iff y s ⟨m, by omega⟩ (Nat.lt_succ_self m)]; tauto
    · rw [ladderCapEnds_succ_inr, exists_sym2_eq_pair_iff]
      change _ ↔ s(x, y) = s(some (0, i), some (1, i))
      rw [Sym2.eq_iff, ladderCapVertexMap_eq_pair_iff x 0 i.castSucc i.2,
        ladderCapVertexMap_eq_pair_iff y 1 i.castSucc i.2,
        ladderCapVertexMap_eq_pair_iff x 1 i.castSucc i.2,
        ladderCapVertexMap_eq_pair_iff y 0 i.castSucc i.2]; rfl
    · have hj : j.1 < m := by have := j.2; omega
      rw [ladderCapEnds_succ_inr, exists_sym2_eq_pair_iff]
      change _ ↔ s(x, y) = s(some (s, ⟨j.1, by omega⟩), some (s, ⟨j.1 + 1, by omega⟩))
      rw [Sym2.eq_iff,
        ladderCapVertexMap_eq_pair_iff x s ⟨j.1, by omega⟩ (Nat.lt_succ_of_lt hj),
        ladderCapVertexMap_eq_pair_iff y s ⟨j.1 + 1, by omega⟩ (Nat.succ_lt_succ hj),
        ladderCapVertexMap_eq_pair_iff x s ⟨j.1 + 1, by omega⟩ (Nat.succ_lt_succ hj),
        ladderCapVertexMap_eq_pair_iff y s ⟨j.1, by omega⟩ (Nat.lt_succ_of_lt hj)]

private noncomputable def ladderContractTopIso {n : ℕ} (hn : 1 ≤ n) :
    (ladderCapGraph n).Iso
      ((ladderGraph (n + 1)).contractEdges {Sum.inl ⟨n, Nat.lt_succ_self n⟩}) :=
  univContractEdgeIso rfl rfl rfl rfl
    (rfl : (ladderGraph (n + 1)).IsLink (Sum.inl ⟨n, Nat.lt_succ_self n⟩)
      (0, ⟨n, Nat.lt_succ_self n⟩) (1, ⟨n, Nat.lt_succ_self n⟩))
    (by simp [Prod.mk.injEq]) (ladderCapVertexMap n) (ladderCapVertexMap_injective n)
    (ladderCapVertexMap_range_iff n) none rfl
    (ladderCapEdgeMap hn) (ladderCapEdgeMap_injective hn) (ladderCapEdgeMap_range_iff hn)
    (ladderContractTop_link_iff hn)

private lemma ladderTopVert_ne_castSucc (n : ℕ) (p : Fin 2 × Fin n) (s₀ : Fin 2) :
    (p.1, p.2.castSucc) ≠ (s₀, ⟨n, Nat.lt_succ_self n⟩) :=
  fun h ↦ by have := congrArg (Fin.val ∘ Prod.snd) h; dsimp at this; omega

private abbrev ladderTrimmed (n : ℕ) :=
  (((ladderGraph (n + 1)).deleteEdges {Sum.inl ⟨n, Nat.lt_succ_self n⟩}).deleteVerts
    {(0, ⟨n, Nat.lt_succ_self n⟩)}).deleteVerts {(1, ⟨n, Nat.lt_succ_self n⟩)}

private noncomputable def ladderDeleteTopLeavesIso {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph n).Iso (ladderTrimmed n) :=
  let φV (p : Fin 2 × Fin n) : Fin 2 × Fin (n + 1) := (p.1, p.2.castSucc)
  let φE (e : Fin n ⊕ (Fin 2 × Fin (n - 1))) : Fin (n + 1) ⊕ (Fin 2 × Fin n) :=
    ladderCapEdgeMap hn (Sum.inr e)
  let eV := setEquivOfRange (S := V(ladderTrimmed n)) φV
    (fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castSucc_injective _ (Prod.mk.inj h).2))
    (fun z ↦ by
      simp only [Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteEdges,
        ladderGraph_vertexSet, mem_sdiff, mem_univ, mem_singleton_iff, true_and, mem_range]
      refine ⟨fun ⟨hz0, hz1⟩ ↦ ?_, by
        rintro ⟨p, rfl⟩
        exact ⟨ladderTopVert_ne_castSucc n p 0, ladderTopVert_ne_castSucc n p 1⟩⟩
      have hzn : z.2.1 < n := by
        have hne : z.2.1 ≠ n := fun h ↦ by
          rcases z with ⟨s, k⟩; fin_cases s
          exacts [hz0 (Prod.ext rfl (Fin.ext h)), hz1 (Prod.ext rfl (Fin.ext h))]
        omega
      exact ⟨(z.1, ⟨z.2.1, hzn⟩), Prod.ext rfl (Fin.ext rfl)⟩)
  let eE := setEquivOfRange (S := E(ladderTrimmed n)) φE
    (fun _ _ h ↦ Sum.inr.inj (ladderCapEdgeMap_injective hn h))
    (fun f ↦ by
      simp only [Graph.edgeSet_deleteVerts, Graph.deleteVerts_isLink, Graph.deleteEdges_isLink,
        mem_ofPred_eq, mem_singleton_iff, mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, ⟨⟨hab', hne_top⟩, ha0, hb0⟩, ha1, hb1⟩
        rcases f with i | ⟨s, j⟩
        · have hilt : i.1 < n := by
            have : i.1 ≠ n := fun h ↦ hne_top (congrArg Sum.inl (Fin.ext h)); omega
          exact ⟨Sum.inl ⟨i.1, hilt⟩, by simp [φE, ladderCapEdgeMap]⟩
        · have hjlt : j.1 < n - 1 := by
            simp only [ladderGraph_isLink, ladderEnds, Sym2.eq_iff] at hab'
            by_contra hjge; have hj_eq : j.1 = n - 1 := by omega
            have htop : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
              Fin.ext (by simp [hj_eq]; omega)
            rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [htop] at hb0 hb1; fin_cases s; exacts [hb0 rfl, hb1 rfl]
            · rw [htop] at ha0 ha1; fin_cases s; exacts [ha0 rfl, ha1 rfl]
          exact ⟨Sum.inr (s, ⟨j.1, hjlt⟩), by simp [φE, ladderCapEdgeMap]⟩
      · rintro ⟨e, rfl⟩; rcases e with i | ⟨s, j⟩
        · have := i.2
          refine ⟨(0, i.castSucc), (1, i.castSucc), ⟨⟨rfl, fun h ↦ ?_⟩,
            ladderTopVert_ne_castSucc n (0, i) 0, ladderTopVert_ne_castSucc n (1, i) 0⟩,
            ladderTopVert_ne_castSucc n (0, i) 1, ladderTopVert_ne_castSucc n (1, i) 1⟩
          have := congrArg Fin.val (Sum.inl.inj h); simp at this; omega
        · have := j.2
          refine ⟨(s, ⟨j.1, by omega⟩), (s, ⟨j.1 + 1, by omega⟩),
            ⟨⟨rfl, by simp [φE, ladderCapEdgeMap]⟩, ?_, ?_⟩, ?_, ?_⟩
          all_goals (simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega))
  univIsoOfEquiv rfl rfl eV eE (fun e x y ↦ by
    have heE : (eE e).1 = φE e := setEquivOfRange_apply φE _ _ e
    have heVx : (eV x).1 = (x.1, x.2.castSucc) := setEquivOfRange_apply φV _ _ x
    have heVy : (eV y).1 = (y.1, y.2.castSucc) := setEquivOfRange_apply φV _ _ y
    rw [heE, heVx, heVy, Graph.deleteVerts_isLink, Graph.deleteVerts_isLink,
      Graph.deleteEdges_isLink, mem_singleton_iff, mem_singleton_iff, mem_singleton_iff]
    have he_top : φE e ≠ Sum.inl ⟨n, Nat.lt_succ_self n⟩ := by
      rcases e with i | ⟨_, _⟩ <;> simp [φE, ladderCapEdgeMap, Fin.ext_iff]; omega
    simp only [mem_singleton_iff, ladderTopVert_ne_castSucc n x 0, ladderTopVert_ne_castSucc n y 0,
      ladderTopVert_ne_castSucc n x 1, ladderTopVert_ne_castSucc n y 1,
      he_top, not_false_eq_true, and_true]
    rcases e with i | ⟨s, j⟩ <;>
      simp only [φE, ladderCapEdgeMap, ladderGraph_isLink, ladderEnds, Sym2.eq_iff,
        Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, Fin.val_one])

private lemma ladderDeleteTop_degree_side {n : ℕ} (hn : 1 ≤ n) (s₀ : Fin 2)
    {S : Set (Fin 2 × Fin (n + 1))} (hwS : (s₀, ⟨n, Nat.lt_succ_self n⟩) ∉ S)
    (hpS : (s₀, ⟨n - 1, by omega⟩) ∉ S) :
    (((ladderGraph (n + 1)).deleteEdges {Sum.inl ⟨n, Nat.lt_succ_self n⟩}).deleteVerts S).degree
      (s₀, ⟨n, Nat.lt_succ_self n⟩) = 1 := by
  let G₁ := ((ladderGraph (n + 1)).deleteEdges {Sum.inl ⟨n, Nat.lt_succ_self n⟩}).deleteVerts S
  let w : Fin 2 × Fin (n + 1) := (s₀, ⟨n, Nat.lt_succ_self n⟩)
  have hinc : G₁.incidenceSet w = {Sum.inr (s₀, ⟨n - 1, by omega⟩)} := by
    ext f; simp only [Graph.incidenceSet, mem_ofPred_eq, mem_singleton_iff, Graph.Inc,
      G₁, Graph.deleteVerts_isLink, Graph.deleteEdges_isLink]
    rcases f with i | ⟨s, j⟩
    · refine ⟨fun ⟨y, h⟩ ↦ ?_, fun h ↦ by cases h⟩
      simp only [ladderGraph_isLink, ladderEnds, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, w] at h
      rcases h.1.1 with ⟨⟨_, hi⟩, _⟩ | ⟨⟨_, hi⟩, _⟩ <;>
        exact False.elim (h.1.2 (congrArg Sum.inl (Fin.ext hi.symm)))
    · refine ⟨fun ⟨y, h⟩ ↦ ?_, fun hf ↦ ?_⟩
      · simp only [ladderGraph_isLink, ladderEnds, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, w] at h
        simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        rcases h.1.1 with ⟨⟨hs, hj⟩, _⟩ | ⟨⟨hs, hj⟩, _⟩
        exacts [by omega, ⟨hs.symm, by omega⟩]
      · cases hf; refine ⟨(s₀, ⟨n - 1, by omega⟩), ⟨⟨?_, by simp⟩, hwS, hpS⟩⟩
        have htop : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (Nat.sub_add_cancel hn)
        exact Sym2.eq_swap.trans (congrArg
          (fun k : Fin (n + 1) ↦ s((s₀, (⟨n - 1, by omega⟩ : Fin (n + 1))), (s₀, k))) htop.symm)
  have hloop : G₁.loopSet w = ∅ := by
    ext f; simp only [Graph.loopSet, Graph.IsLoopAt, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      G₁, Graph.deleteVerts_isLink, Graph.deleteEdges_isLink]
    intro h; rcases f with i | ⟨s, j⟩ <;>
      simp only [ladderGraph_isLink, ladderEnds, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, w] at h
    · rcases h.1.1 with ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ <;> omega
    · rcases h.1.1 with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;> omega
  rw [G₁.degree_eq_ncard_add_ncard_of_finite w, hinc, hloop, Set.ncard_singleton, Set.ncard_empty]

/-- First coupled deletion–contraction recurrence for ladders (`trees.tex`, lines 347–363):
$\tau(\Lambda_{n+1}) = \tau(\Lambda_n) + \tau(\Lambda'_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_ladderGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph (n + 1)).spanningTreeCount =
      (ladderGraph n).spanningTreeCount + (ladderCapGraph n).spanningTreeCount := by
  let e_top : Fin (n + 1) ⊕ (Fin 2 × Fin n) := Sum.inl ⟨n, Nat.lt_succ_self n⟩
  let w₀ : Fin 2 × Fin (n + 1) := (0, ⟨n, Nat.lt_succ_self n⟩)
  let w₁ : Fin 2 × Fin (n + 1) := (1, ⟨n, Nat.lt_succ_self n⟩)
  have hρ : (ladderGraph (n + 1)).IsLink e_top w₀ w₁ := rfl
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ (fun h ↦ by simp [w₀, w₁] at h))]
  congr 1
  · let G₀ := (ladderGraph (n + 1)).deleteEdges {e_top}
    have hV₀ : 2 ≤ V(G₀).ncard := by
      have hV : V(G₀) = (Set.univ : Set (Fin 2 × Fin (n + 1))) := rfl
      rw [hV, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]; omega
    rw [spanningTreeCount_delete_leaf (mem_univ w₀)
      (by simpa [G₀] using ladderDeleteTop_degree_side hn 0 (S := ∅) (by simp) (by simp)) hV₀]
    let G₁ := G₀.deleteVerts {w₀}
    have hV₁ : 2 ≤ V(G₁).ncard := by
      have hV : V(G₁) = (Set.univ : Set (Fin 2 × Fin (n + 1))) \ {w₀} := by simp [G₁, G₀]
      have hstep := Set.ncard_sdiff_singleton_add_one (mem_univ w₀)
        (Set.toFinite (Set.univ : Set (Fin 2 × Fin (n + 1))))
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin] at hstep; rw [hV]; omega
    rw [spanningTreeCount_delete_leaf (by simp [w₀])
      (ladderDeleteTop_degree_side hn 1 (S := {w₀}) (by simp [w₀])
        (by simp only [w₀, mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff]; omega)) hV₁]
    exact (Iso.spanningTreeCount_eq (ladderDeleteTopLeavesIso hn)).symm
  · exact (Iso.spanningTreeCount_eq (ladderContractTopIso hn)).symm

private noncomputable def ladderCapDeleteLeftIso (m : ℕ) :
    (ladderGraph (m + 1)).Iso
      (((ladderCapGraph (m + 1)).deleteEdges {Sum.inl 0}).deleteVerts {none}) :=
  univIsoOfEquiv rfl rfl
    (setEquivOfRange Option.some (Option.some_injective _)
      (fun x ↦ by simp only [Graph.vertexSet_deleteVerts, Graph.vertexSet_deleteEdges,
        ladderCapGraph_vertexSet, mem_sdiff, mem_univ, mem_singleton_iff, true_and, mem_range]
                  cases x <;> simp))
    (Equiv.ofBijective
      (fun e ↦ ⟨Sum.inr e, by
        rw [Graph.edgeSet_deleteVerts, mem_ofPred_eq]
        obtain ⟨a, b, hab⟩ :=
          ((ladderGraph (m + 1)).edge_mem_iff_exists_isLink e).mp (mem_univ e)
        refine ⟨some a, some b, ?_, by simp, by simp⟩
        rw [Graph.deleteEdges_isLink, mem_singleton_iff]
        exact ⟨congrArg (Sym2.map Option.some) hab, by simp⟩⟩)
      ⟨fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h), fun f ↦ by
        obtain ⟨a, b, hab, ha, hb⟩ := by simpa [Graph.edgeSet_deleteVerts] using f.2
        rcases f with ⟨val, _⟩; cases val with
        | inl s =>
          have hlink := hab.1; simp only [ladderCapEnds_succ_inl, Sym2.eq_iff] at hlink
          rcases hlink with ⟨ha', _⟩ | ⟨_, hb'⟩; exacts [(ha ha').elim, (hb hb').elim]
        | inr e => exact ⟨e, rfl⟩⟩)
    (fun e x y ↦ by
      rw [Graph.deleteVerts_isLink, Graph.deleteEdges_isLink,
        mem_singleton_iff, mem_singleton_iff, mem_singleton_iff,
        setEquivOfRange_apply, setEquivOfRange_apply]
      change (((ladderCapGraph (m + 1)).IsLink (Sum.inr e) (some x) (some y) ∧
          (Sum.inr e : Fin 2 ⊕ (Fin (m + 1) ⊕ (Fin 2 × Fin m))) ≠ Sum.inl 0) ∧
        (some x : Option (Fin 2 × Fin (m + 1))) ≠ none ∧
        (some y : Option (Fin 2 × Fin (m + 1))) ≠ none) ↔ (ladderGraph (m + 1)).IsLink e x y
      simp only [ladderCapGraph_isLink, ladderCapEnds_succ_inr, ladderGraph_isLink]
      exact ⟨fun h ↦ Sym2.map.injective (Option.some_injective _) h.1.1,
        fun h ↦ ⟨⟨congrArg (Sym2.map Option.some) h, by simp⟩, by simp, by simp⟩⟩)

private def ladderCapContractEdgeMap (m : ℕ) :
    Unit ⊕ (Fin (m + 1) ⊕ (Fin 2 × Fin m)) → Fin 2 ⊕ (Fin (m + 1) ⊕ (Fin 2 × Fin m))
  | Sum.inl _ => Sum.inl 1
  | Sum.inr e => Sum.inr e

private noncomputable def ladderCapContractIso (m : ℕ) :
    (ladderDoubleTopGraph (m + 1)).Iso ((ladderCapGraph (m + 1)).contractEdges {Sum.inl 0}) :=
  univContractEdgeIso rfl rfl rfl rfl
    (rfl : (ladderCapGraph (m + 1)).IsLink (Sum.inl 0) none (some (0, ⟨m, Nat.lt_succ_self m⟩)))
    (by simp) Option.some (Option.some_injective _) (fun a ↦ by cases a <;> simp)
    (0, ⟨m, Nat.lt_succ_self m⟩) rfl (ladderCapContractEdgeMap m)
    (fun e₁ e₂ h ↦ by
      rcases e₁ with _ | f₁ <;> rcases e₂ with _ | f₂ <;>
        simp only [ladderCapContractEdgeMap, Sum.inr.injEq, reduceCtorEq] at h ⊢; exact h)
    (fun e ↦ by
      rcases e with s | f
      · fin_cases s
        · simp [ladderCapContractEdgeMap]
        · exact ⟨fun _ ↦ ⟨Sum.inl (), rfl⟩, fun _ h ↦ by cases h⟩
      · exact ⟨fun _ ↦ ⟨Sum.inr f, rfl⟩, fun _ h ↦ by cases h⟩)
    (fun e x y ↦ by
      let u₀ : Fin 2 × Fin (m + 1) := (0, ⟨m, Nat.lt_succ_self m⟩)
      let u₁ : Fin 2 × Fin (m + 1) := (1, ⟨m, Nat.lt_succ_self m⟩)
      have hsome (z w : Fin 2 × Fin (m + 1)) :
          ((z = u₀ ∧ (some w = none ∨ some w = some u₀)) ∨ (z ≠ u₀ ∧ some w = some z)) ↔ z = w := by
        simp only [reduceCtorEq, Option.some.injEq, false_or]
        by_cases h : z = u₀ <;> simp [h, eq_comm]
      cases e with
      | inl _ =>
        simp only [ladderCapContractEdgeMap, ladderCapGraph_isLink, ladderCapEnds,
          exists_sym2_eq_pair_iff]
        have hnone (z : Fin 2 × Fin (m + 1)) :
            ((z = u₀ ∧ (True ∨ (none : Option (Fin 2 × Fin (m + 1))) = some u₀)) ∨
              (z ≠ u₀ ∧ (none : Option (Fin 2 × Fin (m + 1))) = some z)) ↔ z = u₀ := by simp
        rw [hnone x, hsome y u₁, hsome x u₁, hnone y]; exact Sym2.eq_iff.symm
      | inr f =>
        simp only [ladderCapContractEdgeMap, ladderCapGraph_isLink]; rw [ladderCapEnds_succ_inr]
        obtain ⟨u', v', huv⟩ :=
          ((ladderGraph (m + 1)).edge_mem_iff_exists_isLink f).mp (mem_univ f)
        rw [← congrArg (Sym2.map Option.some) huv]
        change (∃ a b, s(a, b) = s(some u', some v') ∧
          ((x = u₀ ∧ (a = none ∨ a = some u₀)) ∨ (x ≠ u₀ ∧ a = some x)) ∧
          ((y = u₀ ∧ (b = none ∨ b = some u₀)) ∨ (y ≠ u₀ ∧ b = some y))) ↔
          (ladderDoubleTopGraph (m + 1)).IsLink (Sum.inr f) x y
        rw [exists_sym2_eq_pair_iff, hsome x u', hsome y v', hsome x v', hsome y u',
          ← Sym2.eq_iff, huv]; rfl)

/-- Second coupled deletion–contraction recurrence for ladders (`trees.tex`, lines 362–363):
$\tau(\Lambda'_n) = \tau(\Lambda_n) + \tau(\Lambda''_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_ladderCapGraph {n : ℕ} (hn : 1 ≤ n) :
    (ladderCapGraph n).spanningTreeCount =
      (ladderGraph n).spanningTreeCount + (ladderDoubleTopGraph n).spanningTreeCount := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hρ : (ladderCapGraph (m + 1)).IsLink (Sum.inl 0) none
      (some (0, ⟨m, Nat.lt_succ_self m⟩)) := rfl
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem (not_isLoopAt_of_isLink_ne hρ (by simp))]
  congr 1
  · let G₀ := (ladderCapGraph (m + 1)).deleteEdges {Sum.inl 0}
    have hno_inr (e : Fin (m + 1) ⊕ (Fin 2 × Fin m)) (v : Option (Fin 2 × Fin (m + 1))) :
        ¬ (ladderCapGraph (m + 1)).IsLink (Sum.inr e) none v := by
      intro h1; simp only [ladderCapGraph_isLink, ladderCapEnds_succ_inr] at h1
      obtain ⟨a, b, hab⟩ := ((ladderGraph (m + 1)).edge_mem_iff_exists_isLink e).mp (mem_univ e)
      rw [← hab] at h1; change s(none, v) = s(some a, some b) at h1
      rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    have hdeg : G₀.degree none = 1 := by
      have hinc : G₀.incidenceSet none = {Sum.inl 1} := by
        ext f; simp only [Graph.incidenceSet, mem_ofPred_eq, mem_singleton_iff, Graph.Inc]
        rcases f with s | e
        · fin_cases s
          · exact ⟨fun ⟨y, h⟩ ↦ (h.2 rfl).elim, fun h ↦ by cases h⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨some (1, ⟨m, Nat.lt_succ_self m⟩), ⟨rfl, by simp⟩⟩⟩
        · exact ⟨fun ⟨y, h⟩ ↦ (hno_inr e y h.1).elim, fun h ↦ by cases h⟩
      have hloop : G₀.loopSet none = ∅ := by
        ext f; simp only [Graph.loopSet, Graph.IsLoopAt, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]
        intro h; rcases f with s | e
        · simp only [G₀, Graph.deleteEdges_isLink, ladderCapGraph_isLink,
            ladderCapEnds_succ_inl, Sym2.eq_iff] at h
          rcases h.1 with ⟨_, h1⟩ | ⟨h1, _⟩ <;> cases h1
        · exact hno_inr e none h.1
      rw [G₀.degree_eq_ncard_add_ncard_of_finite none, hinc, hloop,
        Set.ncard_singleton, Set.ncard_empty]
    have hV : 2 ≤ V(G₀).ncard := by
      have : V(G₀) = (Set.univ : Set (Option (Fin 2 × Fin (m + 1)))) := rfl
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]; simp; omega
    rw [spanningTreeCount_delete_leaf (mem_univ none) hdeg hV]
    exact (Iso.spanningTreeCount_eq (ladderCapDeleteLeftIso m)).symm
  · exact (Iso.spanningTreeCount_eq (ladderCapContractIso m)).symm

/-- Capped single-rung ladder $\Lambda'_1$ (a triangle) has $\tau(\Lambda'_1) = 3$. -/
theorem spanningTreeCount_ladderCapGraph_one : (ladderCapGraph 1).spanningTreeCount = 3 := by
  rw [spanningTreeCount_ladderCapGraph (le_refl 1), spanningTreeCount_ladderGraph_one,
    spanningTreeCount_ladderDoubleTopGraph_one]

/-- The 4-cycle ladder $\Lambda_2$ has $\tau(\Lambda_2) = 4$ (`trees.tex`, line 359). -/
theorem spanningTreeCount_ladderGraph_two : (ladderGraph 2).spanningTreeCount = 4 := by
  rw [spanningTreeCount_ladderGraph_succ (le_refl 1), spanningTreeCount_ladderGraph_one,
    spanningTreeCount_ladderCapGraph_one]

private noncomputable def ladderDoubleTopContractIso {n : ℕ} (hn : 1 ≤ n) :
    (ladderCapGraph n).Iso
      (((ladderDoubleTopGraph (n + 1)).contractEdges {Sum.inl ()}).deleteEdges
        {Sum.inr (Sum.inl ⟨n, Nat.lt_succ_self n⟩)}) :=
  contractParallelEdgeIso rfl rfl rfl rfl
    (rfl : (ladderDoubleTopGraph (n + 1)).IsLink (Sum.inl ())
      (0, ⟨n, Nat.lt_succ_self n⟩) (1, ⟨n, Nat.lt_succ_self n⟩))
    (by simp [Prod.mk.injEq]) (fun _ _ _ ↦ Iff.rfl)
    (ladderCapVertexMap n) (ladderCapVertexMap_injective n)
    (ladderCapVertexMap_range_iff n) none rfl
    (ladderCapEdgeMap hn) (ladderCapEdgeMap_injective hn) (ladderCapEdgeMap_range_iff hn)
    (ladderContractTop_link_iff hn)

/-- Third coupled deletion–contraction recurrence for ladders (`trees.tex`, lines 362–363):
$\tau(\Lambda''_{n+1}) = \tau(\Lambda_{n+1}) + \tau(\Lambda'_n)$ for all $n \ge 1$. -/
theorem spanningTreeCount_ladderDoubleTopGraph_succ {n : ℕ} (hn : 1 ≤ n) :
    (ladderDoubleTopGraph (n + 1)).spanningTreeCount =
      (ladderGraph (n + 1)).spanningTreeCount + (ladderCapGraph n).spanningTreeCount := by
  let H := ladderDoubleTopGraph (n + 1)
  let e_extra : Unit ⊕ (Fin (n + 1) ⊕ (Fin 2 × Fin n)) := Sum.inl ()
  let e_loop : Unit ⊕ (Fin (n + 1) ⊕ (Fin 2 × Fin n)) :=
    Sum.inr (Sum.inl ⟨n, Nat.lt_succ_self n⟩)
  have hρ : H.IsLink e_extra (0, ⟨n, Nat.lt_succ_self n⟩) (1, ⟨n, Nat.lt_succ_self n⟩) := rfl
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem
    (not_isLoopAt_of_isLink_ne hρ (by simp [Prod.mk.injEq]))]
  congr 1
  · exact (Iso.spanningTreeCount_eq (ladderDoubleTopDeleteExtraIso n)).symm
  · rw [spanningTreeCount_delete_loop
      (contractEdges_isLoopAt e_loop hρ (by simp [e_loop, e_extra]) rfl)]
    exact (Iso.spanningTreeCount_eq (ladderDoubleTopContractIso hn)).symm

/-- **Section 3, Exercise 2 (`trees.tex`, line 348)**:
The spanning-tree count $b_n = \tau(\Lambda_n)$ of the $n$-rung ladder satisfies
$b_{n+2} + b_n = 4 b_{n+1}$ (equivalently $b_{n+1} = 4 b_n - b_{n-1}$) for all $n \ge 1$. -/
theorem spanningTreeCount_ladderGraph_three_term {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph (n + 2)).spanningTreeCount + (ladderGraph n).spanningTreeCount =
      4 * (ladderGraph (n + 1)).spanningTreeCount := by
  have h1 := spanningTreeCount_ladderGraph_succ (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  have h2 := spanningTreeCount_ladderCapGraph (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  have h3 := spanningTreeCount_ladderDoubleTopGraph_succ hn
  have h4 := spanningTreeCount_ladderGraph_succ hn
  linarith

/-- **Section 3, Exercise 2 initial values (`trees.tex`, line 360)**:
$b_1 = 1, b_2 = 4, b_3 = 15, b_4 = 56, b_5 = 209, b_6 = 780, b_7 = 2911$. -/
theorem spanningTreeCount_ladderGraph_initial_values :
    (ladderGraph 1).spanningTreeCount = 1 ∧ (ladderGraph 2).spanningTreeCount = 4 ∧
      (ladderGraph 3).spanningTreeCount = 15 ∧ (ladderGraph 4).spanningTreeCount = 56 ∧
      (ladderGraph 5).spanningTreeCount = 209 ∧ (ladderGraph 6).spanningTreeCount = 780 ∧
      (ladderGraph 7).spanningTreeCount = 2911 := by
  have hb1 := spanningTreeCount_ladderGraph_one; have hb2 := spanningTreeCount_ladderGraph_two
  have h3 := spanningTreeCount_ladderGraph_three_term (n := 1) (by decide)
  have h4 := spanningTreeCount_ladderGraph_three_term (n := 2) (by decide)
  have h5 := spanningTreeCount_ladderGraph_three_term (n := 3) (by decide)
  have h6 := spanningTreeCount_ladderGraph_three_term (n := 4) (by decide)
  have h7 := spanningTreeCount_ladderGraph_three_term (n := 5) (by decide)
  exact ⟨hb1, hb2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Ladders

/-! ### 3. Wheels $\Phi_n$ and Lucas Numbers $L_n$ (`trees.tex` lines 366–388, `pics/kolesa.eps`) -/

section WheelsAndLucas

/-- Endpoint pair of each edge in the wheel graph $\Phi_n$ (`pics/kolesa.eps`):
- `Sum.inl i` (`i : Fin n`): spoke linking hub `none` to rim vertex `some i`.
- `Sum.inr i` (`i : Fin n`): rim edge linking `some i` to `some ⟨(i.1 + 1) % n, _⟩`. -/
@[expose] def wheelEnds (n : ℕ) : Fin n ⊕ Fin n → Sym2 (Option (Fin n))
  | Sum.inl i => s(none, some i)
  | Sum.inr i =>
    s(some i, some ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩)

/-- The $(n + 1)$-vertex wheel multigraph $\Phi_n$ (`trees.tex`, line 367; `pics/kolesa.eps`),
with hub `none` and `n`-cycle rim on `Fin n`. For `n = 1`, the rim edge is a loop at `some 0`. -/
@[expose] def wheelGraph (n : ℕ) : Graph (Option (Fin n)) (Fin n ⊕ Fin n) :=
  sym2Graph (wheelEnds n)

/-- Endpoint pair of each edge in the double-spoke wheel $\Phi'_n$, obtained from $\Phi_n$ by
adding an extra parallel spoke `Sum.inl ()` between hub `none` and `some 0`. -/
@[expose] def wheelDoubleEnds : (n : ℕ) → Unit ⊕ (Fin n ⊕ Fin n) → Sym2 (Option (Fin n))
  | 0, Sum.inl _ => s(none, none)
  | 0, Sum.inr e => wheelEnds 0 e
  | _ + 1, Sum.inl _ => s(none, some 0)
  | m + 1, Sum.inr e => wheelEnds (m + 1) e

/-- The double-spoke wheel multigraph $\Phi'_n$ obtained by contracting the closing rim edge of
$\Phi_{n+1}$. -/
@[expose] def wheelDoubleGraph (n : ℕ) : Graph (Option (Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) :=
  sym2Graph (wheelDoubleEnds n)

/-- Endpoint pair of each edge in the doubly-edged fan $\Psi_m$ (`m ≥ 1`), obtained from
`fanDoubleGraph m` by adding a second parallel spoke `Sum.inl ()` between hub `0` and `m`. -/
@[expose] def wheelCapEnds : (m : ℕ) →
    Unit ⊕ (Unit ⊕ (Fin m ⊕ Fin (m - 1))) → Sym2 (Fin (m + 1))
  | 0, Sum.inl _ => s(0, 0)
  | 0, Sum.inr e => fanDoubleEnds 0 e
  | k + 1, Sum.inl _ => s(0, ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
  | k + 1, Sum.inr e => fanDoubleEnds (k + 1) e

/-- The doubly-edged fan multigraph $\Psi_m$ on `m + 1` vertices (`m ≥ 1`), obtained by
contracting a spoke of $\Phi'_{m+1}$ and deleting the resulting loop. -/
@[expose] def wheelCapGraph (m : ℕ) :
    Graph (Fin (m + 1)) (Unit ⊕ (Unit ⊕ (Fin m ⊕ Fin (m - 1)))) :=
  sym2Graph (wheelCapEnds m)

@[simp] private lemma wheelGraph_vertexSet (n : ℕ) : V(wheelGraph n) = Set.univ := rfl
@[simp] private lemma wheelGraph_edgeSet (n : ℕ) : E(wheelGraph n) = Set.univ := rfl
@[simp] private lemma wheelGraph_isLink (n : ℕ) (e : Fin n ⊕ Fin n) (x y : Option (Fin n)) :
    (wheelGraph n).IsLink e x y ↔ s(x, y) = wheelEnds n e := Iff.rfl

@[simp] private lemma wheelDoubleGraph_vertexSet (n : ℕ) : V(wheelDoubleGraph n) = Set.univ := rfl
@[simp] private lemma wheelDoubleGraph_edgeSet (n : ℕ) : E(wheelDoubleGraph n) = Set.univ := rfl
@[simp] private lemma wheelDoubleGraph_isLink (n : ℕ) (e : Unit ⊕ (Fin n ⊕ Fin n))
    (x y : Option (Fin n)) :
    (wheelDoubleGraph n).IsLink e x y ↔ s(x, y) = wheelDoubleEnds n e := Iff.rfl

@[simp] private lemma wheelCapGraph_vertexSet (m : ℕ) : V(wheelCapGraph m) = Set.univ := rfl
@[simp] private lemma wheelCapGraph_edgeSet (m : ℕ) : E(wheelCapGraph m) = Set.univ := rfl
@[simp] private lemma wheelCapGraph_isLink (m : ℕ)
    (e : Unit ⊕ (Unit ⊕ (Fin m ⊕ Fin (m - 1)))) (x y : Fin (m + 1)) :
    (wheelCapGraph m).IsLink e x y ↔ s(x, y) = wheelCapEnds m e := Iff.rfl

private lemma fanGraph_isLink_iff (n : ℕ) (e : Fin n ⊕ Fin (n - 1)) (x y : Fin (n + 1)) :
    (fanGraph n).IsLink e x y ↔ s(x, y) = fanEnds n e := Iff.rfl
private lemma fanDoubleGraph_isLink_iff (n : ℕ)
    (e : Unit ⊕ (Fin n ⊕ Fin (n - 1))) (x y : Fin (n + 1)) :
    (fanDoubleGraph n).IsLink e x y ↔ s(x, y) = fanDoubleEnds n e := Iff.rfl
@[simp] private lemma fanEnds_inl (n : ℕ) (i : Fin n) :
    fanEnds n (Sum.inl i) = s(0, ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := rfl
@[simp] private lemma fanEnds_inr (n : ℕ) (j : Fin (n - 1)) :
    fanEnds n (Sum.inr j) = s(⟨j.1 + 1, by omega⟩, ⟨j.1 + 2, by omega⟩) := rfl
@[simp] private lemma fanDoubleEnds_inl (n : ℕ) (u : Unit) :
    fanDoubleEnds n (Sum.inl u) = s(0, (1 : Fin (n + 1))) := rfl
@[simp] private lemma fanDoubleEnds_inr (n : ℕ) (e : Fin n ⊕ Fin (n - 1)) :
    fanDoubleEnds n (Sum.inr e) = fanEnds n e := rfl

private noncomputable def wheelCapDeleteExtraIso (k : ℕ) :
    (fanDoubleGraph (k + 1)).Iso ((wheelCapGraph (k + 1)).deleteEdges {Sum.inl ()}) :=
  univDeleteEdgeIso rfl rfl rfl (Sum.inl ()) Sum.inr (fun _ _ h ↦ Sum.inr.inj h)
    (fun e ↦ by cases e <;> simp) (fun _ _ _ ↦ Iff.rfl)

private def wheelCapContractEdgeMap {k : ℕ} (hk : 1 ≤ k) :
    Unit ⊕ (Unit ⊕ (Fin k ⊕ Fin (k - 1))) → Unit ⊕ (Fin (k + 1) ⊕ Fin k)
  | Sum.inl _ => Sum.inr (Sum.inr ⟨k - 1, by omega⟩)
  | Sum.inr (Sum.inl _) => Sum.inl ()
  | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl i.castSucc)
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr ⟨j.1, by omega⟩)

private lemma wheelCapContractEdgeMap_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (wheelCapContractEdgeMap hk) := by
  intro e₁ e₂ h
  rcases e₁ with _ | (_ | (i₁ | j₁)) <;> rcases e₂ with _ | (_ | (i₂ | j₂)) <;>
    simp only [wheelCapContractEdgeMap, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_castSucc, reduceCtorEq] at h ⊢ <;> omega

private lemma wheelCapContractEdgeMap_range_iff {k : ℕ} (hk : 1 ≤ k)
    (e : Unit ⊕ (Fin (k + 1) ⊕ Fin k)) :
    e ≠ Sum.inr (Sum.inl ⟨k, Nat.lt_succ_self k⟩) ↔
      e ∈ Set.range (wheelCapContractEdgeMap hk) := by
  rcases e with _ | (⟨iv, hilt⟩ | ⟨jv, hjlt⟩)
  · exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inl ()), rfl⟩, fun _ h ↦ by cases h⟩
  · by_cases hik : iv = k
    · subst hik; refine ⟨fun h ↦ (h rfl).elim, fun ⟨f, hf⟩ ↦ ?_⟩
      rcases f with _ | (_ | (i' | _)) <;>
        simp only [wheelCapContractEdgeMap, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff,
          Fin.val_castSucc, reduceCtorEq] at hf
      have := i'.2; omega
    · refine ⟨fun _ ↦ ⟨Sum.inr (Sum.inr (Sum.inl ⟨iv, by omega⟩)),
        by simp [wheelCapContractEdgeMap]⟩,
        fun _ h0 ↦ hik (congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h0)))⟩
  · by_cases hjk : jv = k - 1
    · subst hjk; exact ⟨fun _ ↦ ⟨Sum.inl (), rfl⟩, fun _ h ↦ by cases h⟩
    · exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inr (Sum.inr ⟨jv, by omega⟩)),
        by simp [wheelCapContractEdgeMap]⟩, fun _ h ↦ by cases h⟩

private lemma finCastSucc_contract_top {N : ℕ} (z : Fin (N + 1)) :
    ((z = 0 ∧ ((⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) =
        ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ ∨
      (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) = 0)) ∨
      (z ≠ 0 ∧ (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) = z.castSucc)) ↔ z = 0 := by
  have h1 : (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) ≠ z.castSucc :=
    Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega)
  simp [h1]

private lemma finCastSucc_contract_zero {N : ℕ} (z : Fin (N + 1)) :
    ((z = 0 ∧ ((0 : Fin (N + 2)) = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ ∨
      (0 : Fin (N + 2)) = 0)) ∨ (z ≠ 0 ∧ (0 : Fin (N + 2)) = z.castSucc)) ↔ z = 0 := by
  have hc0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
  have h1 : (0 : Fin (N + 2)) ≠ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := Fin.ne_of_val_ne (by simp)
  have h2 : ((0 : Fin (N + 2)) = z.castSucc) ↔ z = 0 := by rw [hc0, Fin.castSucc_inj, eq_comm]
  rw [eq_false h1, false_or, eq_true rfl, and_true, h2]; by_cases hz : z = 0 <;> simp [hz]

private lemma finCastSucc_contract_castSucc {N : ℕ} (z b : Fin (N + 1)) :
    ((z = 0 ∧ (b.castSucc = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ ∨ b.castSucc = 0)) ∨
      (z ≠ 0 ∧ b.castSucc = z.castSucc)) ↔ z = b := by
  have h1 : b.castSucc ≠ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ :=
    Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega)
  have h2 : (b.castSucc = (0 : Fin (N + 2))) ↔ b = 0 := by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
  rw [eq_false h1, false_or, h2, Fin.castSucc_inj]; by_cases hz : z = 0 <;> simp [hz, eq_comm]

private noncomputable def wheelCapContractClosingIso {k : ℕ} (hk : 1 ≤ k) :
    (wheelCapGraph k).Iso
      (((wheelCapGraph (k + 1)).contractEdges {Sum.inl ()}).deleteEdges
        {Sum.inr (Sum.inr (Sum.inl ⟨k, Nat.lt_succ_self k⟩))}) :=
  contractParallelEdgeIso (G := fanDoubleGraph (k + 1)) rfl rfl rfl rfl
    (Sym2.eq_swap : (wheelCapGraph (k + 1)).IsLink (Sum.inl ()) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ 0)
    (Fin.ne_of_val_ne (by simp)) (fun _ _ _ ↦ Iff.rfl) Fin.castSucc (Fin.castSucc_injective _)
    (fun a ↦ ⟨fun haw ↦ ⟨⟨a.1, by have : a.1 ≠ k + 1 := fun h ↦ haw (Fin.ext h); omega⟩, rfl⟩,
      fun ⟨v, hv⟩ h0 ↦ by have := congrArg Fin.val (hv.trans h0); simp at this; omega⟩)
    0 rfl (wheelCapContractEdgeMap hk) (wheelCapContractEdgeMap_injective hk)
    (wheelCapContractEdgeMap_range_iff hk)
    (fun e x y ↦ by
      cases k with
      | zero => omega
      | succ m =>
        rcases e with _ | (_ | (i | j)) <;>
          simp only [wheelCapContractEdgeMap, fanDoubleGraph_isLink_iff, wheelCapGraph_isLink] <;>
          dsimp only [wheelCapEnds]
        · simp only [Nat.add_sub_cancel]
          rw [fanDoubleEnds_inr, fanEnds_inr, sym2_exists_iff, Sym2.eq_iff]
          let b₁ : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          have hb₁ : (⟨m + 1, by omega⟩ : Fin (m + 3)) = b₁.castSucc := rfl
          rw [hb₁, finCastSucc_contract_castSucc x b₁, finCastSucc_contract_top y,
            finCastSucc_contract_top x, finCastSucc_contract_castSucc y b₁, or_comm]
        · rw [fanDoubleEnds_inl, fanDoubleEnds_inl, sym2_exists_iff, Sym2.eq_iff]
          have hc1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := Fin.ext (by simp)
          rw [hc1, finCastSucc_contract_zero x, finCastSucc_contract_castSucc y 1,
            finCastSucc_contract_castSucc x 1, finCastSucc_contract_zero y]
        · rw [fanDoubleEnds_inr, fanDoubleEnds_inr, fanEnds_inl, fanEnds_inl,
            sym2_exists_iff, Sym2.eq_iff]
          let bᵢ : Fin (m + 2) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          have hbᵢ : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (m + 3)) = bᵢ.castSucc := rfl
          rw [hbᵢ, finCastSucc_contract_zero x, finCastSucc_contract_castSucc y bᵢ,
            finCastSucc_contract_castSucc x bᵢ, finCastSucc_contract_zero y]
        · rw [fanDoubleEnds_inr, fanDoubleEnds_inr, fanEnds_inr, fanEnds_inr,
            sym2_exists_iff, Sym2.eq_iff]
          let b₁ : Fin (m + 2) := ⟨j.1 + 1, by omega⟩; let b₂ : Fin (m + 2) := ⟨j.1 + 2, by omega⟩
          have hb₁ : (⟨j.1 + 1, by omega⟩ : Fin (m + 3)) = b₁.castSucc := rfl
          have hb₂ : (⟨j.1 + 2, by omega⟩ : Fin (m + 3)) = b₂.castSucc := rfl
          rw [hb₁, hb₂, finCastSucc_contract_castSucc x b₁, finCastSucc_contract_castSucc y b₂,
            finCastSucc_contract_castSucc x b₂, finCastSucc_contract_castSucc y b₁])

private lemma spanningTreeCount_wheelCapGraph_one :
    (wheelCapGraph 1).spanningTreeCount = (fanGraph 2).spanningTreeCount := by
  let H := wheelCapGraph 1
  let e_extra : Unit ⊕ (Unit ⊕ (Fin 1 ⊕ Fin 0)) := Sum.inl ()
  let e_l1 : Unit ⊕ (Unit ⊕ (Fin 1 ⊕ Fin 0)) := Sum.inr (Sum.inl ())
  let e_l2 : Unit ⊕ (Unit ⊕ (Fin 1 ⊕ Fin 0)) := Sum.inr (Sum.inr (Sum.inl 0))
  have hρ : H.IsLink e_extra 1 0 := by simp [H, e_extra, wheelCapGraph_isLink, wheelCapEnds]
  have hl2 : ((H.contractEdges {e_extra}).deleteEdges {e_l1}).IsLoopAt
      e_l2 (H.contractProj {e_extra} 0) :=
    ⟨contractEdges_isLoopAt e_l2 hρ (by simp [e_l2, e_extra]) Sym2.eq_swap, by simp [e_l2, e_l1]⟩
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem (not_isLoopAt_of_isLink_ne hρ (by decide)),
    ← Iso.spanningTreeCount_eq (wheelCapDeleteExtraIso 0),
    spanningTreeCount_fanGraph_succ (le_refl 1),
    spanningTreeCount_delete_loop
      (contractEdges_isLoopAt e_l1 hρ (by simp [e_l1, e_extra]) Sym2.eq_swap),
    spanningTreeCount_delete_loop hl2,
    spanningTreeCount_fanGraph_one, Graph.deleteEdges_deleteEdges,
    spanningTreeCount_contract_delete_eq_one rfl rfl hρ
      (by intro a; fin_cases a <;> simp)
      (by rintro (_ | (_ | (i | j)))
          exacts [Or.inl rfl, Or.inr (Or.inl rfl),
            by fin_cases i; exact Or.inr (Or.inr rfl), Fin.elim0 j])]

private theorem spanningTreeCount_wheelCapGraph {m : ℕ} (hm : 1 ≤ m) :
    (wheelCapGraph m).spanningTreeCount = (fanGraph (m + 1)).spanningTreeCount := by
  induction m, hm using Nat.le_induction with
  | base => exact spanningTreeCount_wheelCapGraph_one
  | succ k hk ih =>
    let H := wheelCapGraph (k + 1)
    let e_extra : Unit ⊕ (Unit ⊕ (Fin (k + 1) ⊕ Fin k)) := Sum.inl ()
    let e_loop : Unit ⊕ (Unit ⊕ (Fin (k + 1) ⊕ Fin k)) :=
      Sum.inr (Sum.inr (Sum.inl ⟨k, Nat.lt_succ_self k⟩))
    have hρ : H.IsLink e_extra ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ 0 := by
      simp [H, e_extra, wheelCapGraph_isLink, wheelCapEnds]
    rw [spanningTreeCount_deletion_contraction hρ.edge_mem
      (not_isLoopAt_of_isLink_ne hρ (by simp [Fin.ext_iff])),
      ← Iso.spanningTreeCount_eq (wheelCapDeleteExtraIso k),
      spanningTreeCount_delete_loop (contractEdges_isLoopAt e_loop hρ (by simp [e_loop, e_extra])
        (by dsimp only [H, wheelCapGraph_isLink, wheelCapEnds, e_loop]; exact Sym2.eq_swap)),
      ← Iso.spanningTreeCount_eq (wheelCapContractClosingIso hk), ih,
      ← spanningTreeCount_fanGraph_succ (Nat.le_add_right_of_le hk : 1 ≤ k + 1)]

private noncomputable def wheelDoubleDeleteExtraIso (n : ℕ) :
    (wheelGraph n).Iso ((wheelDoubleGraph n).deleteEdges {Sum.inl ()}) :=
  univDeleteEdgeIso rfl rfl rfl (Sum.inl ()) Sum.inr (fun _ _ h ↦ Sum.inr.inj h)
    (fun e ↦ by cases e <;> simp) (fun _ _ _ ↦ by cases n <;> rfl)

private def wheelDoubleContractEdgeMap {m : ℕ} (hm : 1 ≤ m) :
    Unit ⊕ (Unit ⊕ (Fin m ⊕ Fin (m - 1))) → Fin (m + 1) ⊕ Fin (m + 1)
  | Sum.inl _ => Sum.inr ⟨m, Nat.lt_succ_self m⟩
  | Sum.inr (Sum.inl _) => Sum.inr 0
  | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl i.succ
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr ⟨j.1 + 1, by omega⟩

private lemma wheelDoubleContractEdgeMap_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (wheelDoubleContractEdgeMap hm) := by
  intro e₁ e₂ h; rcases e₁ with _ | (_ | (i₁ | j₁)) <;> rcases e₂ with _ | (_ | (i₂ | j₂)) <;>
    simp only [wheelDoubleContractEdgeMap, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_succ, Fin.val_zero, reduceCtorEq] at h ⊢ <;> omega

private lemma wheelDoubleContractEdgeMap_range_iff {m : ℕ} (hm : 1 ≤ m)
    (e : Fin (m + 1) ⊕ Fin (m + 1)) :
    e ≠ Sum.inl 0 ↔ e ∈ Set.range (wheelDoubleContractEdgeMap hm) := by
  rcases e with i | j
  · by_cases hi0 : i = 0
    · subst hi0; simp [wheelDoubleContractEdgeMap]
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inr (Sum.inl i')), rfl⟩, fun _ ↦ by simp [Fin.succ_ne_zero]⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ by simp⟩
    by_cases hj0 : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext hj0; exact ⟨Sum.inr (Sum.inl ()), rfl⟩
    · by_cases hjm : j.1 = m
      · obtain rfl : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm; exact ⟨Sum.inl (), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨j.1 - 1, by omega⟩)),
          by simp only [wheelDoubleContractEdgeMap, Sum.inr.injEq, Fin.ext_iff]; omega⟩

private lemma optionSome_contract_some_iff {m : ℕ} (z v : Fin (m + 1)) :
    ((z = 0 ∧ (some v = none ∨ some v = some 0)) ∨ (z ≠ 0 ∧ some v = some z)) ↔ z = v := by
  simp only [reduceCtorEq, Option.some.injEq, false_or]; by_cases h : z = 0 <;> simp [h, eq_comm]

private noncomputable def wheelDoubleContractCapIso {m : ℕ} (hm : 1 ≤ m) :
    (wheelCapGraph m).Iso
      (((wheelDoubleGraph (m + 1)).contractEdges {Sum.inl ()}).deleteEdges
        {Sum.inr (Sum.inl 0)}) :=
  contractParallelEdgeIso (G := wheelGraph (m + 1)) rfl rfl rfl rfl
    (rfl : (wheelDoubleGraph (m + 1)).IsLink (Sum.inl ()) none (some 0)) (by simp)
    (fun _ _ _ ↦ Iff.rfl) Option.some (Option.some_injective _) (fun a ↦ by cases a <;> simp) 0 rfl
    (wheelDoubleContractEdgeMap hm) (wheelDoubleContractEdgeMap_injective hm)
    (wheelDoubleContractEdgeMap_range_iff hm)
    (fun e x y ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      simp only [wheelDoubleContractEdgeMap, wheelGraph_isLink, wheelEnds,
        wheelCapGraph_isLink, wheelCapEnds]
      rcases e with _ | (_ | (i | j))
      · simp only [exists_sym2_eq_pair_iff, optionSome_contract_some_iff]
        have h0 : (⟨(k + 1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = 0 :=
          Fin.ext (Nat.mod_self (k + 2))
        rw [h0, Sym2.eq_iff]; tauto
      · simp only [fanDoubleEnds_inl, exists_sym2_eq_pair_iff, Option.some.injEq,
          reduceCtorEq, false_or, Fin.val_zero, zero_add]
        have hmod : (⟨1 % (k.succ + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = 1 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hmod, Sym2.eq_iff]
        by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, eq_comm]
      · simp only [fanDoubleEnds_inr, fanEnds_inl, exists_sym2_eq_pair_iff,
          Option.some.injEq, reduceCtorEq, false_or]
        rw [Sym2.eq_iff]; by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
          simp only [hx, hy, true_and, false_and, or_false, and_true, and_false,
            Fin.ext_iff, Fin.val_succ, eq_comm] <;> tauto
      · simp only [fanDoubleEnds_inr, fanEnds_inr, exists_sym2_eq_pair_iff,
          optionSome_contract_some_iff]
        have hj : (⟨(j.1 + 1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) =
            ⟨j.1 + 2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hj, Sym2.eq_iff])

private theorem spanningTreeCount_wheelDoubleGraph {n : ℕ} (hn : 1 ≤ n) :
    (wheelDoubleGraph n).spanningTreeCount =
      (wheelGraph n).spanningTreeCount + (fanGraph n).spanningTreeCount := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let H := wheelDoubleGraph (m + 1)
  let e_extra : Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1)) := Sum.inl ()
  let e_loop : Unit ⊕ (Fin (m + 1) ⊕ Fin (m + 1)) := Sum.inr (Sum.inl 0)
  have hρ : H.IsLink e_extra none (some 0) := rfl
  rw [spanningTreeCount_deletion_contraction hρ.edge_mem (not_isLoopAt_of_isLink_ne hρ (by simp)),
    ← Iso.spanningTreeCount_eq (wheelDoubleDeleteExtraIso (m + 1))]
  congr 1
  rw [spanningTreeCount_delete_loop
    (contractEdges_isLoopAt e_loop hρ (by simp [e_loop, e_extra]) rfl)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hloop2 : ((H.contractEdges {e_extra}).deleteEdges {e_loop}).IsLoopAt
        (Sum.inr (Sum.inr 0)) (H.contractProj {e_extra} (some 0)) := by
      rw [Graph.IsLoopAt, Graph.deleteEdges_isLink, Graph.contractEdges_isLink,
        mem_singleton_iff, mem_singleton_iff]
      exact ⟨⟨some 0, some 0, rfl, by simp [e_extra], rfl, rfl⟩, by simp [e_loop]⟩
    rw [spanningTreeCount_delete_loop hloop2, spanningTreeCount_fanGraph_one,
      Graph.deleteEdges_deleteEdges,
      spanningTreeCount_contract_delete_eq_one rfl rfl hρ
        (by rintro (_ | i); exacts [Or.inl rfl, by fin_cases i; exact Or.inr rfl])
        (by rintro (_ | (i | j))
            exacts [Or.inl rfl, by fin_cases i; exact Or.inr (Or.inl rfl),
              by fin_cases j; exact Or.inr (Or.inr rfl)])]
  · rw [← Iso.spanningTreeCount_eq (wheelDoubleContractCapIso hm),
      spanningTreeCount_wheelCapGraph hm]

private def fanToWheelVertex (n : ℕ) : Fin (n + 2) → Option (Fin (n + 1)) :=
  Fin.cases none Option.some

private lemma fanToWheelVertex_injective (n : ℕ) : Function.Injective (fanToWheelVertex n) := by
  intro a b h; cases a using Fin.cases <;> cases b using Fin.cases
  exacts [rfl, (by cases h), (by cases h), congrArg Fin.succ (Option.some.inj h)]

private lemma fanToWheelVertex_eq_some_iff (n : ℕ) (x : Fin (n + 2)) (k : Fin (n + 1)) :
    fanToWheelVertex n x = some k ↔ x = k.succ := by
  cases x using Fin.cases with
  | zero => simp [fanToWheelVertex, Ne.symm (Fin.succ_ne_zero k)]
  | succ x' => simp [fanToWheelVertex, eq_comm]

private def fanToWheelEdge (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1 - 1) → Fin (n + 1) ⊕ Fin (n + 1)
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr ⟨j.1, by omega⟩

private lemma fanToWheelEdge_injective (n : ℕ) : Function.Injective (fanToWheelEdge n) := by
  intro e₁ e₂ h; rcases e₁ with i₁ | j₁ <;> rcases e₂ with i₂ | j₂
  exacts [congrArg Sum.inl (Sum.inl.inj h), (by cases h), (by cases h),
    congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := n + 1)) (Sum.inr.inj h)))]

private noncomputable def wheelDeleteClosingIso (n : ℕ) :
    (fanGraph (n + 1)).Iso
      ((wheelGraph (n + 1)).deleteEdges {Sum.inr ⟨n, Nat.lt_succ_self n⟩}) :=
  univIsoOfEquiv rfl rfl
    (setEquivOfRange (fanToWheelVertex n) (fanToWheelVertex_injective n)
      (fun v ↦ by
        simp only [Graph.vertexSet_deleteEdges, wheelGraph_vertexSet, mem_univ, mem_range]
        exact ⟨fun _ ↦ match v with | none => ⟨0, rfl⟩ | some i => ⟨i.succ, rfl⟩,
          fun _ ↦ trivial⟩))
    (setEquivOfRange (fanToWheelEdge n) (fanToWheelEdge_injective n)
      (fun f ↦ by
        simp only [Graph.edgeSet_deleteEdges, wheelGraph_edgeSet, mem_sdiff, mem_univ,
          mem_singleton_iff, true_and, mem_range]
        rcases f with i | j
        · exact ⟨fun _ ↦ ⟨Sum.inl i, rfl⟩, fun _ ↦ by simp⟩
        · refine ⟨fun hj ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
          · have hjn : j.1 < n := by
              have : j.1 ≠ n := fun h ↦ hj (congrArg Sum.inr (Fin.ext h)); omega
            exact ⟨Sum.inr ⟨j.1, by omega⟩, by simp [fanToWheelEdge]⟩
          · cases e with
            | inl _ => cases he
            | inr j' =>
              intro h; simp only [fanToWheelEdge, Sum.inr.injEq, Fin.ext_iff] at he h
              have := j'.2; omega))
    (fun e x y ↦ by
      have hz0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
      rw [Graph.deleteEdges_isLink, mem_singleton_iff,
        setEquivOfRange_apply, setEquivOfRange_apply, setEquivOfRange_apply]
      change (wheelGraph (n + 1)).IsLink (fanToWheelEdge n e)
          (fanToWheelVertex n x) (fanToWheelVertex n y) ∧
        fanToWheelEdge n e ≠ Sum.inr ⟨n, Nat.lt_succ_self n⟩ ↔ (fanGraph (n + 1)).IsLink e x y
      rcases e with i | j
      · have hi := i.2; cases x using Fin.cases <;> cases y using Fin.cases <;>
          simp only [fanToWheelEdge, fanToWheelVertex, Fin.cases_zero, Fin.cases_succ,
            fanGraph_isLink_iff, wheelGraph_isLink, fanEnds_inl, wheelEnds, Sym2.eq_iff,
            reduceCtorEq, false_and, and_false, or_false, false_or, or_self, Option.some.injEq,
            ne_eq, not_false_eq_true, true_and, and_true, Fin.ext_iff, hz0, Fin.val_succ,
            Nat.succ_ne_zero, Nat.zero_ne_add_one] <;> omega
      · have hj := j.2; have hmod : (j.1 + 1) % (n + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [fanToWheelEdge, wheelGraph_isLink, wheelEnds, Sym2.eq_iff,
          fanToWheelVertex_eq_some_iff, fanGraph_isLink_iff, fanEnds_inr, hmod,
          Sum.inr.injEq, Fin.ext_iff, Fin.val_succ, ne_eq, and_iff_left_iff_imp]; omega)

/-- $\Phi_1$ consists of a hub linked to a single rim vertex with a loop, so
$c_1 = \tau(\Phi_1) = 1$ (`trees.tex`, line 385; `pics/kolesa.eps`). -/
theorem spanningTreeCount_wheelGraph_one : (wheelGraph 1).spanningTreeCount = 1 := by
  have hloop : (wheelGraph 1).IsLoopAt (Sum.inr 0) (some 0) := rfl
  have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
  rw [spanningTreeCount_delete_loop hloop,
    show (wheelGraph 1).deleteEdges {Sum.inr 0} =
      (wheelGraph (0 + 1)).deleteEdges {Sum.inr ⟨0, Nat.lt_succ_self 0⟩} by rw [h0],
    ← Iso.spanningTreeCount_eq (wheelDeleteClosingIso 0), spanningTreeCount_fanGraph_one]

private def wheelContractVertexMap (n : ℕ) : Option (Fin n) → Option (Fin (n + 1))
  | none => none
  | some i => some i.castSucc

private def wheelContractEdgeMap (n : ℕ) :
    Unit ⊕ (Fin n ⊕ Fin n) → Fin (n + 1) ⊕ Fin (n + 1)
  | Sum.inl _ => Sum.inl ⟨n, Nat.lt_succ_self n⟩
  | Sum.inr (Sum.inl i) => Sum.inl i.castSucc
  | Sum.inr (Sum.inr j) => Sum.inr j.castSucc

private lemma optionWheel_contract_castSucc {m : ℕ}
    (z : Option (Fin (m + 1))) (i : Fin (m + 1)) :
    ((z = some 0 ∧ (some i.castSucc = some ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ∨
        some i.castSucc = some 0)) ∨
      (z ≠ some 0 ∧ some i.castSucc = wheelContractVertexMap (m + 1) z)) ↔ z = some i := by
  cases z with
  | none => simp [wheelContractVertexMap]
  | some z' =>
    simp only [wheelContractVertexMap, Option.some.injEq, ne_eq]
    exact finCastSucc_contract_castSucc z' i

private lemma optionWheel_contract_top {m : ℕ} (z : Option (Fin (m + 1))) :
    ((z = some 0 ∧ (some (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) =
        some ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ∨
      some (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = some 0)) ∨
      (z ≠ some 0 ∧ some (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) =
        wheelContractVertexMap (m + 1) z)) ↔ z = some 0 := by
  cases z with
  | none => simp [wheelContractVertexMap]
  | some z' => simpa [wheelContractVertexMap] using finCastSucc_contract_top z'

private lemma optionWheel_contract_none {m : ℕ} (z : Option (Fin (m + 1))) :
    ((z = some 0 ∧ ((none : Option (Fin (m + 2))) =
          some ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ∨
        (none : Option (Fin (m + 2))) = some 0)) ∨
      (z ≠ some 0 ∧ (none : Option (Fin (m + 2))) = wheelContractVertexMap (m + 1) z)) ↔
    z = none := by
  cases z <;> simp [wheelContractVertexMap]

private noncomputable def wheelContractClosingIso {n : ℕ} (hn : 1 ≤ n) :
    (wheelDoubleGraph n).Iso
      ((wheelGraph (n + 1)).contractEdges {Sum.inr ⟨n, Nat.lt_succ_self n⟩}) := by
  cases n with
  | zero => omega
  | succ m =>
    exact univContractEdgeIso rfl rfl rfl rfl
      (show (wheelGraph (m + 2)).IsLink (Sum.inr ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          (some ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) (some 0) by
        simp [wheelGraph_isLink, wheelEnds, Nat.mod_self])
      (by simp [Fin.ext_iff]) (wheelContractVertexMap (m + 1))
      (fun x y h ↦ by
        cases x <;> cases y <;> simp only [wheelContractVertexMap, Option.some.injEq,
          reduceCtorEq] at h ⊢
        exact Fin.castSucc_injective _ h)
      (fun a ↦ by
        cases a with
        | none => exact ⟨fun _ ↦ ⟨none, rfl⟩,
            fun ⟨x, hx⟩ h0 ↦ by cases x <;> simp [wheelContractVertexMap] at hx h0⟩
        | some k =>
          rcases k with ⟨kv, hklt⟩; by_cases hkm : kv = m + 1
          · subst hkm; exact ⟨fun h ↦ (h rfl).elim,
              fun ⟨x, hx⟩ ↦ by cases x <;> simp [wheelContractVertexMap, Fin.ext_iff] at hx; omega⟩
          · exact ⟨fun _ ↦ ⟨some ⟨kv, by omega⟩, by simp [wheelContractVertexMap]⟩,
              fun ⟨x, hx⟩ h0 ↦ by
                cases x <;> simp [wheelContractVertexMap, Fin.ext_iff] at hx h0; omega⟩)
      (some 0) rfl (wheelContractEdgeMap (m + 1))
      (fun e₁ e₂ h ↦ by
        rcases e₁ with _ | (i₁ | j₁) <;> rcases e₂ with _ | (i₂ | j₂) <;>
          simp only [wheelContractEdgeMap, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
            Fin.val_castSucc, reduceCtorEq] at h ⊢ <;> omega)
      (fun e ↦ by
        rcases e with ⟨iv, hilt⟩ | ⟨jv, hjlt⟩
        · by_cases him : iv = m + 1
          · subst him; exact ⟨fun _ ↦ ⟨Sum.inl (), rfl⟩, fun _ h ↦ by cases h⟩
          · exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inl ⟨iv, by omega⟩), by simp [wheelContractEdgeMap]⟩,
              fun _ h ↦ by cases h⟩
        · by_cases hjm : jv = m + 1
          · subst hjm; exact ⟨fun h ↦ (h rfl).elim, fun ⟨f, hf⟩ ↦ by
              rcases f with _ | (_ | _) <;> simp [wheelContractEdgeMap, Fin.ext_iff] at hf; omega⟩
          · exact ⟨fun _ ↦ ⟨Sum.inr (Sum.inr ⟨jv, by omega⟩), by simp [wheelContractEdgeMap]⟩,
              fun _ h0 ↦ hjm (congrArg Fin.val (Sum.inr.inj h0))⟩)
      (fun e x y ↦ by
        simp only [wheelContractEdgeMap, wheelGraph_isLink, wheelEnds,
          wheelDoubleGraph_isLink, wheelDoubleEnds]
        rcases e with _ | (i | j)
        · rw [sym2_exists_iff, Sym2.eq_iff, optionWheel_contract_none x,
            optionWheel_contract_top y, optionWheel_contract_top x, optionWheel_contract_none y]
        · rw [sym2_exists_iff, Sym2.eq_iff, optionWheel_contract_none x,
            optionWheel_contract_castSucc y i, optionWheel_contract_castSucc x i,
            optionWheel_contract_none y]
        · have hj := j.2; rw [sym2_exists_iff, Sym2.eq_iff]
          by_cases hjm : j.1 = m
          · have hj1 : ∀ {h}, (⟨(j.castSucc.1 + 1) % (m + 1 + 1), h⟩ : Fin (m + 2)) =
                ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := fun {h} ↦ Fin.ext <| by
              change (j.1 + 1) % (m + 2) = m + 1; rw [hjm]; exact Nat.mod_eq_of_lt (by omega)
            have hj1' : ∀ {h}, (⟨(j.1 + 1) % (m + 1), h⟩ : Fin (m + 1)) = 0 := fun {h} ↦
              Fin.ext <| by change (j.1 + 1) % (m + 1) = 0; rw [hjm]; exact Nat.mod_self _
            rw [hj1, hj1', optionWheel_contract_castSucc x j, optionWheel_contract_top y,
              optionWheel_contract_top x, optionWheel_contract_castSucc y j]
          · let j' : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
            have hj1 : ∀ {h}, (⟨(j.castSucc.1 + 1) % (m + 1 + 1), h⟩ : Fin (m + 2)) =
                j'.castSucc := fun {h} ↦ Fin.ext <| by
              change (j.1 + 1) % (m + 2) = j.1 + 1; exact Nat.mod_eq_of_lt (by omega)
            have hj1' : ∀ {h}, (⟨(j.1 + 1) % (m + 1), h⟩ : Fin (m + 1)) = j' := fun {h} ↦
              Fin.ext <| by change (j.1 + 1) % (m + 1) = j.1 + 1; exact Nat.mod_eq_of_lt (by omega)
            rw [hj1, hj1', optionWheel_contract_castSucc x j, optionWheel_contract_castSucc y j',
              optionWheel_contract_castSucc x j', optionWheel_contract_castSucc y j])

/-- **Petrunin's wheel identity (`trees.tex`, line 384)**:
$c_{n+1} - a_{n+1} = c_n + a_n$ for all $n \ge 1$, where $c_n = \tau(\Phi_n)$ and
$a_n = \tau(\Theta_n)$. -/
theorem spanningTreeCount_wheelGraph_sub_fanGraph {n : ℕ} (hn : 1 ≤ n) :
    ((wheelGraph (n + 1)).spanningTreeCount : ℤ) - ((fanGraph (n + 1)).spanningTreeCount : ℤ) =
      ((wheelGraph n).spanningTreeCount : ℤ) + ((fanGraph n).spanningTreeCount : ℤ) := by
  let e_close : Fin (n + 1) ⊕ Fin (n + 1) := Sum.inr ⟨n, Nat.lt_succ_self n⟩
  have hρ : (wheelGraph (n + 1)).IsLink e_close (some ⟨n, Nat.lt_succ_self n⟩) (some 0) := by
    dsimp only [e_close]; simp [wheelGraph_isLink, wheelEnds, Nat.mod_self]
  have hne : (some ⟨n, Nat.lt_succ_self n⟩ : Option (Fin (n + 1))) ≠ some 0 := by
    simp only [ne_eq, Option.some.injEq, Fin.ext_iff, Fin.val_zero]; omega
  have hrec : (wheelGraph (n + 1)).spanningTreeCount = (fanGraph (n + 1)).spanningTreeCount +
      ((wheelGraph n).spanningTreeCount + (fanGraph n).spanningTreeCount) := by
    rw [spanningTreeCount_deletion_contraction hρ.edge_mem (not_isLoopAt_of_isLink_ne hρ hne),
      ← Iso.spanningTreeCount_eq (wheelDeleteClosingIso n),
      ← Iso.spanningTreeCount_eq (wheelContractClosingIso hn),
      spanningTreeCount_wheelDoubleGraph hn]
  omega

/-- The 2-spoke wheel $\Phi_2$ has $c_2 = \tau(\Phi_2) = 5$ spanning trees
(`trees.tex`, line 385; `pics/kolesa.eps`). -/
theorem spanningTreeCount_wheelGraph_two : (wheelGraph 2).spanningTreeCount = 5 := by
  have hsub := spanningTreeCount_wheelGraph_sub_fanGraph (le_refl 1)
  have ha1 := spanningTreeCount_fanGraph_one
  have ha2 : (fanGraph (1 + 1)).spanningTreeCount = 3 := by
    rw [spanningTreeCount_fanGraph_eq_fib (by decide)]; decide
  have hc1 := spanningTreeCount_wheelGraph_one
  rw [show (2 : ℕ) = 1 + 1 from rfl]; omega

/-- **Section 3, Advanced Exercise (`trees.tex`, line 379)**:
The wheel sequence $c_n = \tau(\Phi_n)$ satisfies the third-order linear recurrence
$c_{n+3} = 4 c_{n+2} - 4 c_{n+1} + c_n$ (equivalently $c_{n+1} = 4 c_n - 4 c_{n-1} + c_{n-2}$)
for all $n \ge 1$. -/
theorem spanningTreeCount_wheelGraph_four_term {n : ℕ} (hn : 1 ≤ n) :
    ((wheelGraph (n + 3)).spanningTreeCount : ℤ) =
      4 * (wheelGraph (n + 2)).spanningTreeCount -
        4 * (wheelGraph (n + 1)).spanningTreeCount + (wheelGraph n).spanningTreeCount := by
  have h1 := spanningTreeCount_wheelGraph_sub_fanGraph hn
  have h2 := spanningTreeCount_wheelGraph_sub_fanGraph (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  have h3 := spanningTreeCount_wheelGraph_sub_fanGraph (Nat.le_add_right_of_le hn : 1 ≤ n + 2)
  have hf1 : ((fanGraph (n + 2)).spanningTreeCount : ℤ) + (fanGraph n).spanningTreeCount =
      3 * (fanGraph (n + 1)).spanningTreeCount := by
    exact_mod_cast spanningTreeCount_fanGraph_three_term hn
  have hf2 : ((fanGraph (n + 3)).spanningTreeCount : ℤ) + (fanGraph (n + 1)).spanningTreeCount =
      3 * (fanGraph (n + 2)).spanningTreeCount := by
    exact_mod_cast spanningTreeCount_fanGraph_three_term (Nat.le_add_right_of_le hn : 1 ≤ n + 1)
  linarith

/-- The Lucas numbers $L_n$ (`trees.tex`, line 387), defined by $L_0 = 2$ and
$L_n = F_{n-1} + F_{n+1}$ for $n \ge 1$. -/
@[expose] def lucas (n : ℕ) : ℕ :=
  if n = 0 then 2 else Nat.fib (n - 1) + Nat.fib (n + 1)

private lemma lucas_eq_fib_add {n : ℕ} (hn : 1 ≤ n) :
    lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) :=
  ite_eq_right_iff.mpr fun _ ↦ by omega

private lemma two_le_lucas_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ≤ lucas (2 * n) := by
  rw [lucas_eq_fib_add (by omega)]
  have := Nat.fib_pos.mpr (by omega : 0 < 2 * n - 1)
  have := Nat.fib_pos.mpr (by omega : 0 < 2 * n + 1); omega

/-- The Lucas numbers satisfy the Fibonacci recurrence $L_{n+2} = L_{n+1} + L_n$ for all $n$. -/
theorem lucas_succ_succ (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  cases n with
  | zero =>
    simp only [lucas, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      one_ne_zero, tsub_self]
    rw [show (0 + 2 + 1 : ℕ) = 1 + 2 by rfl, Nat.fib_add_two]; simp [Nat.fib_one, Nat.fib_two]
  | succ k =>
    rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring,
      lucas_eq_fib_add (by omega : 1 ≤ k + 3), lucas_eq_fib_add (by omega : 1 ≤ k + 2),
      lucas_eq_fib_add (by omega : 1 ≤ k + 1),
      show k + 3 - 1 = k + 2 by omega, show k + 3 + 1 = k + 2 + 2 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
      show k + 1 + 1 = k + 2 by omega]
    have := Nat.fib_add_two (n := k); have := Nat.fib_add_two (n := k + 2); omega

/-- **Lucas closed form for wheels (`trees.tex`, line 386)**:
$\tau(\Phi_n) = L_{2n} - 2$ for all $n \ge 1$. -/
theorem spanningTreeCount_wheelGraph_eq_lucas {n : ℕ} (hn : 1 ≤ n) :
    (wheelGraph n).spanningTreeCount = lucas (2 * n) - 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [spanningTreeCount_wheelGraph_one, show lucas (2 * 1) = lucas (0 + 2) from rfl,
      lucas_succ_succ]; rfl
  | succ k hk ih =>
    have hsub := spanningTreeCount_wheelGraph_sub_fanGraph hk
    have hfk := spanningTreeCount_fanGraph_eq_fib hk
    have hfk1 := spanningTreeCount_fanGraph_eq_fib (Nat.le_add_right_of_le hk : 1 ≤ k + 1)
    have hL_step := lucas_succ_succ (2 * k)
    have hL2k1 := lucas_eq_fib_add (by omega : 1 ≤ 2 * k + 1)
    have hL2k_ge := two_le_lucas_two_mul hk
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hfk1 ⊢
    rw [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at hL2k1
    omega

/-- **Fibonacci closed form for wheels (`trees.tex`, line 386)**:
$\tau(\Phi_n) = F_{2n+1} + F_{2n-1} - 2$ for all $n \ge 1$. -/
theorem spanningTreeCount_wheelGraph_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    ((wheelGraph n).spanningTreeCount : ℤ) =
      (Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n - 1) : ℤ) - 2 := by
  have hL := lucas_eq_fib_add (by omega : 1 ≤ 2 * n)
  have hge := two_le_lucas_two_mul hn
  rw [spanningTreeCount_wheelGraph_eq_lucas hn]; omega

end WheelsAndLucas

end Papers.arxiv_1803_03749
