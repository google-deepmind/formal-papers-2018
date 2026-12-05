module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Roots

/-!
# Chromatic Polynomial and Deletion–Minus–Contraction (Section 7)

This module formalizes the vertex-coloring deletion–minus–contraction recurrence and the exercise
on the chromatic polynomial from Section 7 (*Заключительные замечания*) of Anton Petrunin,
*Counting trees in a graph* (`arXiv:1803.03749v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_03749.ProperColoring`: proper `k`-colorings `V(G) → Fin k` of a
  multigraph `G : Graph α β` assigning distinct colors to the endpoints of every edge.
* `Papers.arxiv_1803_03749.coloringCount`: the number `χ(G, k) = Nat.card (ProperColoring G k)`
  of proper `k`-colorings of `G`.
* `Papers.arxiv_1803_03749.coloringCount_eq_zero_of_isLoopAt`,
  `Papers.arxiv_1803_03749.coloringCount_noEdge`,
  `Papers.arxiv_1803_03749.coloringCount_contractEdges_eq_deleteEdges_of_isLoopAt`:
  vanishing on multigraphs with a loop, the power formula `k ^ V(G).ncard` on edgeless
  multigraphs, and invariance under loop contraction vs. deletion.
* `Papers.arxiv_1803_03749.deleteEdgesColoringEquivSum`,
  `Papers.arxiv_1803_03749.coloringCount_deleteEdges_eq_add_contractEdges`,
  `Papers.arxiv_1803_03749.coloringCount_eq_deleteEdges_sub_contractEdges`:
  bijective partition of `ProperColoring (G.deleteEdges {ρ}) k` into proper colorings of `G` and
  proper colorings of `G.contractEdges {ρ}` for a non-loop edge `ρ`, yielding Petrunin's
  deletion–minus–contraction formula `χ(G, k) = χ(G \ ρ, k) - χ(G / ρ, k)`.
* `Papers.arxiv_1803_03749.existsUnique_chromaticPolynomial`,
  `Papers.arxiv_1803_03749.multigraphChromaticPolynomial`,
  `Papers.arxiv_1803_03749.multigraphChromaticPolynomial_eq_delete_sub_contract`:
  existence and uniqueness of the integer chromatic polynomial `P_G ∈ ℤ[X]` proved by induction on
  `V(G).ncard + E(G).ncard`, together with its polynomial deletion–minus–contraction law.
* `Papers.arxiv_1803_03749.multigraphChromaticPolynomial_eq_toSimpleGraph`:
  agreement of `multigraphChromaticPolynomial G` with `G.toSimpleGraph.chromaticPolynomial` for
  any finite loopless multigraph `G`.
-/

public section

namespace Papers.arxiv_1803_03749

open Set Polynomial
open scoped Graph

/-! ### Proper `k`-Colorings of a Multigraph -/

section ProperColoring

variable {α : Type*} {β : Type*}

/-- A proper `k`-coloring of a multigraph `G : Graph α β` assigns a color in `Fin k` to each
vertex in `V(G)` such that the endpoints of every edge in `G` receive distinct colors. -/
@[ext]
structure ProperColoring (G : Graph α β) (k : ℕ) where
  /-- The color assigned to each vertex in `V(G)`. -/
  toFun : V(G) → Fin k
  /-- Endpoints of every link in `G` receive distinct colors. -/
  isProper : ∀ ⦃e : β⦄ ⦃x y : α⦄ (hx : x ∈ V(G)) (hy : y ∈ V(G)),
    G.IsLink e x y → toFun ⟨x, hx⟩ ≠ toFun ⟨y, hy⟩

instance {G : Graph α β} {k : ℕ} : CoeFun (ProperColoring G k) (fun _ ↦ V(G) → Fin k) where
  coe := ProperColoring.toFun

/-- Pointwise extensionality for `ProperColoring`. -/
@[ext]
theorem ProperColoring.ext_apply {G : Graph α β} {k : ℕ} {c₁ c₂ : ProperColoring G k}
    (h : ∀ v : V(G), c₁ v = c₂ v) : c₁ = c₂ :=
  ProperColoring.ext (funext h)

/-- Helper restating `ProperColoring.isProper` using `Graph.IsLink.left_mem` and
`Graph.IsLink.right_mem`. -/
theorem ProperColoring.isProperColoring {G : Graph α β} {k : ℕ} (c : ProperColoring G k)
    {e : β} {x y : α} (h : G.IsLink e x y) :
    c ⟨x, h.left_mem⟩ ≠ c ⟨y, h.right_mem⟩ :=
  c.isProper h.left_mem h.right_mem h

instance ProperColoring.instFinite (G : Graph α β) (k : ℕ) [Finite V(G)] :
    Finite (ProperColoring G k) :=
  Finite.of_injective ProperColoring.toFun fun _ _ h ↦ ProperColoring.ext h

/-- The number `χ(G, k)` of proper `k`-colorings of a multigraph `G : Graph α β`. -/
noncomputable def coloringCount (G : Graph α β) (k : ℕ) : ℕ :=
  Nat.card (ProperColoring G k)

/-- Definitional characterization of `coloringCount`. -/
theorem coloringCount_def (G : Graph α β) (k : ℕ) :
    coloringCount G k = Nat.card (ProperColoring G k) := by
  rw [coloringCount]

/-- A multigraph containing a loop `G.IsLoopAt ρ x` admits no proper `k`-colorings, so
`coloringCount G k = 0`. -/
theorem coloringCount_eq_zero_of_isLoopAt {G : Graph α β} {ρ : β} {x : α}
    (h : G.IsLoopAt ρ x) (k : ℕ) :
    coloringCount G k = 0 := by
  have hempty : IsEmpty (ProperColoring G k) := ⟨fun c ↦
    c.isProper h.vertex_mem h.vertex_mem (Graph.isLink_self_iff.mpr h) rfl⟩
  rw [coloringCount_def]
  exact @Nat.card_of_isEmpty _ hempty

/-- On an edgeless multigraph `E(G) = ∅` with finite vertex set, every vertex map `V(G) → Fin k`
is a proper `k`-coloring, so `coloringCount G k = k ^ V(G).ncard`. -/
theorem coloringCount_noEdge {G : Graph α β} [Finite V(G)] (hE : E(G) = ∅) (k : ℕ) :
    coloringCount G k = k ^ V(G).ncard := by
  let eqv : ProperColoring G k ≃ (V(G) → Fin k) :=
    { toFun := ProperColoring.toFun
      invFun := fun f ↦
        ⟨f, fun e x y _ _ hlink ↦ by
          have he : e ∈ E(G) := hlink.edge_mem
          rw [hE] at he
          exact False.elim he⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [coloringCount_def, Nat.card_congr eqv, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq]

private def contractVertex (G : Graph α β) (C : Set β) {x : α} (hx : x ∈ V(G)) :
    V(G.contractEdges C) :=
  ⟨G.contractProj C x, (Graph.vertexSet_contractEdges G C).symm ▸ ⟨x, hx, rfl⟩⟩

private theorem coe_contractVertex (G : Graph α β) (C : Set β) {x : α} (hx : x ∈ V(G)) :
    (contractVertex G C hx : Quotient (G.contractSetoid C)) = G.contractProj C x := rfl

private theorem exists_contractVertex (G : Graph α β) (C : Set β)
    (q : V(G.contractEdges C)) :
    ∃ x ∈ V(G), G.contractProj C x = q.1 := by
  obtain ⟨q₀, hq₀⟩ := q
  rwa [Graph.vertexSet_contractEdges] at hq₀

/-- Contracting a loop `G.IsLoopAt ρ x` yields a multigraph isomorphic to `G.deleteEdges {ρ}`,
so `coloringCount (G.contractEdges {ρ}) k = coloringCount (G.deleteEdges {ρ}) k`. -/
theorem coloringCount_contractEdges_eq_deleteEdges_of_isLoopAt {G : Graph α β} {ρ : β} {x : α}
    (h : G.IsLoopAt ρ x) (k : ℕ) :
    coloringCount (G.contractEdges {ρ}) k = coloringCount (G.deleteEdges {ρ}) k := by
  have hlink : G.IsLink ρ x x := Graph.isLink_self_iff.mpr h
  have hproj_inj : ∀ {a b : α}, a ∈ V(G) →
      G.contractProj {ρ} a = G.contractProj {ρ} b → a = b := by
    intro a b ha hab
    have hr : (G.restrict {ρ}).Reachable a b :=
      (G.contractProj_eq_iff_reachable_restrict ha).mp hab
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr ha hab
    induction p with
    | nil => rfl
    | @cons u w _ e he p ih =>
      rw [Graph.restrict_isLink] at he
      obtain ⟨heρ, huw⟩ := he
      rw [mem_singleton_iff] at heρ
      subst heρ
      rcases hlink.eq_and_eq_or_eq_and_eq huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih
  let eqv : ProperColoring (G.contractEdges {ρ}) k ≃ ProperColoring (G.deleteEdges {ρ}) k :=
    { toFun := fun c ↦
        ⟨fun v ↦ c (contractVertex G {ρ} v.2), fun e a b ha hb hdel ↦ by
          have hc : (G.contractEdges {ρ}).IsLink e (G.contractProj {ρ} a)
              (G.contractProj {ρ} b) :=
            (Graph.contractEdges_isLink G {ρ} e _ _).mpr ⟨a, b, hdel.1, hdel.2, rfl, rfl⟩
          exact c.isProper (contractVertex G {ρ} ha).2 (contractVertex G {ρ} hb).2 hc⟩
      invFun := fun c ↦
        ⟨fun q ↦
          have hex := exists_contractVertex G {ρ} q
          c ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩,
        fun e q₁ q₂ hq₁ hq₂ hcon ↦ by
          obtain ⟨a, b, hab, heρ, haq₁, hbq₂⟩ :=
            (Graph.contractEdges_isLink G {ρ} e q₁ q₂).mp hcon
          have hex₁ := exists_contractVertex G {ρ} ⟨q₁, hq₁⟩
          have hex₂ := exists_contractVertex G {ρ} ⟨q₂, hq₂⟩
          have ha_eq : Classical.choose hex₁ = a :=
            hproj_inj (Classical.choose_spec hex₁).1
              ((Classical.choose_spec hex₁).2.trans haq₁.symm)
          have hb_eq : Classical.choose hex₂ = b :=
            hproj_inj (Classical.choose_spec hex₂).1
              ((Classical.choose_spec hex₂).2.trans hbq₂.symm)
          have hsub₁ : (⟨Classical.choose hex₁, (Classical.choose_spec hex₁).1⟩ :
              V(G.deleteEdges {ρ})) = ⟨a, hab.left_mem⟩ := Subtype.ext ha_eq
          have hsub₂ : (⟨Classical.choose hex₂, (Classical.choose_spec hex₂).1⟩ :
              V(G.deleteEdges {ρ})) = ⟨b, hab.right_mem⟩ := Subtype.ext hb_eq
          dsimp only
          rw [hsub₁, hsub₂]
          exact c.isProper hab.left_mem hab.right_mem ⟨hab, heρ⟩⟩
      left_inv := fun c ↦ by
        ext q
        have hex := exists_contractVertex G {ρ} q
        have hq_eq : contractVertex G {ρ} (Classical.choose_spec hex).1 = q :=
          Subtype.ext ((coe_contractVertex G {ρ} _).trans (Classical.choose_spec hex).2)
        dsimp only
        rw [hq_eq]
      right_inv := fun c ↦ by
        ext v
        have hex := exists_contractVertex G {ρ} (contractVertex G {ρ} v.2)
        have hv_eq : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ :
            V(G.deleteEdges {ρ})) = v :=
          Subtype.ext (hproj_inj (Classical.choose_spec hex).1 (Classical.choose_spec hex).2)
        dsimp only
        rw [hv_eq] }
  rw [coloringCount_def, coloringCount_def, Nat.card_congr eqv]

end ProperColoring

/-! ### Deletion–Minus–Contraction Recurrence -/

section DeletionContraction

variable {α : Type*} {β : Type*}

private theorem contractProj_singleton_eq_iff {G : Graph α β} {ρ : β} {u v : α}
    (hρ : G.IsLink ρ u v) {x y : α} (hx : x ∈ V(G)) :
    G.contractProj {ρ} x = G.contractProj {ρ} y ↔
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ e he p ih =>
      have hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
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
  · rintro (hxy | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩)
    · subst hxy; exact Graph.Reachable.refl hx
    · subst hxu; subst hyv
      refine Graph.IsLink.reachable (e := ρ) ?_
      rw [Graph.restrict_isLink]
      exact ⟨mem_singleton ρ, hρ⟩
    · subst hxv; subst hyu
      refine Graph.IsLink.reachable (e := ρ) ?_
      rw [Graph.restrict_isLink]
      exact ⟨mem_singleton ρ, hρ.symm⟩

/-- **Bijective deletion–minus–contraction partition**: for any non-loop edge `ρ` linking `u` and
`v` (`hρ : G.IsLink ρ u v`, `u ≠ v`), proper `k`-colorings of `G.deleteEdges {ρ}` partition
into:
1. colorings with `c u ≠ c v`, which remain proper in `G`; and
2. colorings with `c u = c v`, which descend uniquely along `G.contractProj {ρ}` to proper
   `k`-colorings of `G.contractEdges {ρ}`. -/
noncomputable def deleteEdgesColoringEquivSum {G : Graph α β} {ρ : β} {u v : α}
    (hρ : G.IsLink ρ u v) (_huv : u ≠ v) (k : ℕ) :
    ProperColoring (G.deleteEdges {ρ}) k ≃
      ProperColoring G k ⊕ ProperColoring (G.contractEdges {ρ}) k := by
  have hu : u ∈ V(G) := hρ.left_mem
  have hv : v ∈ V(G) := hρ.right_mem
  let toContract : ∀ (c : ProperColoring (G.deleteEdges {ρ}) k),
      c ⟨u, hu⟩ = c ⟨v, hv⟩ → ProperColoring (G.contractEdges {ρ}) k := fun c heq ↦
    { toFun := fun q ↦
        have hex := exists_contractVertex G {ρ} q
        c ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
      isProper := fun e q₁ q₂ hq₁ hq₂ hcon ↦ by
        obtain ⟨x, y, hxy, heρ, hxq₁, hyq₂⟩ :=
          (Graph.contractEdges_isLink G {ρ} e q₁ q₂).mp hcon
        have hex₁ := exists_contractVertex G {ρ} ⟨q₁, hq₁⟩
        have hex₂ := exists_contractVertex G {ρ} ⟨q₂, hq₂⟩
        have hc₁ : c ⟨Classical.choose hex₁, (Classical.choose_spec hex₁).1⟩ =
            c ⟨x, hxy.left_mem⟩ := by
          rcases (contractProj_singleton_eq_iff hρ (Classical.choose_spec hex₁).1).mp
              ((Classical.choose_spec hex₁).2.trans hxq₁.symm) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · congr 1; exact Subtype.ext h
          · have hs₁ : (⟨Classical.choose hex₁, (Classical.choose_spec hex₁).1⟩ :
                V(G.deleteEdges {ρ})) = ⟨u, hu⟩ := Subtype.ext h₁
            have hs₂ : (⟨x, hxy.left_mem⟩ : V(G.deleteEdges {ρ})) = ⟨v, hv⟩ := Subtype.ext h₂
            rw [hs₁, hs₂, heq]
          · have hs₁ : (⟨Classical.choose hex₁, (Classical.choose_spec hex₁).1⟩ :
                V(G.deleteEdges {ρ})) = ⟨v, hv⟩ := Subtype.ext h₁
            have hs₂ : (⟨x, hxy.left_mem⟩ : V(G.deleteEdges {ρ})) = ⟨u, hu⟩ := Subtype.ext h₂
            rw [hs₁, hs₂, heq]
        have hc₂ : c ⟨Classical.choose hex₂, (Classical.choose_spec hex₂).1⟩ =
            c ⟨y, hxy.right_mem⟩ := by
          rcases (contractProj_singleton_eq_iff hρ (Classical.choose_spec hex₂).1).mp
              ((Classical.choose_spec hex₂).2.trans hyq₂.symm) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · congr 1; exact Subtype.ext h
          · have hs₁ : (⟨Classical.choose hex₂, (Classical.choose_spec hex₂).1⟩ :
                V(G.deleteEdges {ρ})) = ⟨u, hu⟩ := Subtype.ext h₁
            have hs₂ : (⟨y, hxy.right_mem⟩ : V(G.deleteEdges {ρ})) = ⟨v, hv⟩ := Subtype.ext h₂
            rw [hs₁, hs₂, heq]
          · have hs₁ : (⟨Classical.choose hex₂, (Classical.choose_spec hex₂).1⟩ :
                V(G.deleteEdges {ρ})) = ⟨v, hv⟩ := Subtype.ext h₁
            have hs₂ : (⟨y, hxy.right_mem⟩ : V(G.deleteEdges {ρ})) = ⟨u, hu⟩ := Subtype.ext h₂
            rw [hs₁, hs₂, heq]
        dsimp only
        rw [hc₁, hc₂]
        exact c.isProper hxy.left_mem hxy.right_mem ⟨hxy, heρ⟩ }
  have htoContract_apply : ∀ (c : ProperColoring (G.deleteEdges {ρ}) k)
      (heq : c ⟨u, hu⟩ = c ⟨v, hv⟩) {x : α} (hx : x ∈ V(G)),
      toContract c heq (contractVertex G {ρ} hx) = c ⟨x, hx⟩ := by
    intro c heq x hx
    have hex := exists_contractVertex G {ρ} (contractVertex G {ρ} hx)
    dsimp only [toContract]
    rcases (contractProj_singleton_eq_iff hρ (Classical.choose_spec hex).1).mp
        (Classical.choose_spec hex).2 with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · congr 1; exact Subtype.ext h
    · have hs₁ : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ :
          V(G.deleteEdges {ρ})) = ⟨u, hu⟩ := Subtype.ext h₁
      have hs₂ : (⟨x, hx⟩ : V(G.deleteEdges {ρ})) = ⟨v, hv⟩ := Subtype.ext h₂
      rw [hs₁, hs₂, heq]
    · have hs₁ : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ :
          V(G.deleteEdges {ρ})) = ⟨v, hv⟩ := Subtype.ext h₁
      have hs₂ : (⟨x, hx⟩ : V(G.deleteEdges {ρ})) = ⟨u, hu⟩ := Subtype.ext h₂
      rw [hs₁, hs₂, heq]
  refine
    { toFun := fun c ↦
        if hne : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ then
          Sum.inl
            { toFun := c.toFun
              isProper := fun e x y hx hy hlink ↦ by
                by_cases he : e = ρ
                · subst he
                  rcases hρ.eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hne
                  · exact hne.symm
                · exact c.isProper hx hy ⟨hlink, he⟩ }
        else
          Sum.inr (toContract c (not_ne_iff.mp hne))
      invFun := Sum.elim
        (fun cG ↦
          { toFun := cG.toFun
            isProper := fun _ _ _ hx hy hdel ↦ cG.isProper hx hy hdel.1 })
        (fun cC ↦
          { toFun := fun w ↦ cC (contractVertex G {ρ} w.2)
            isProper := fun e x y hx hy hdel ↦ by
              have hcon : (G.contractEdges {ρ}).IsLink e (G.contractProj {ρ} x)
                  (G.contractProj {ρ} y) :=
                (Graph.contractEdges_isLink G {ρ} e _ _).mpr ⟨x, y, hdel.1, hdel.2, rfl, rfl⟩
              exact cC.isProper (contractVertex G {ρ} hx).2 (contractVertex G {ρ} hy).2 hcon })
      left_inv := fun c ↦ by
        dsimp only
        split_ifs with hne
        · rfl
        · dsimp only [Sum.elim_inr]
          refine ProperColoring.ext_apply fun w ↦ ?_
          exact htoContract_apply c (not_ne_iff.mp hne) w.2
      right_inv := by
        rintro (cG | cC)
        · dsimp only [Sum.elim_inl]
          split_ifs with hne
          · rfl
          · exact (hne (cG.isProper hu hv hρ)).elim
        · dsimp only [Sum.elim_inr]
          have hproj_uv : G.contractProj {ρ} u = G.contractProj {ρ} v :=
            (contractProj_singleton_eq_iff hρ hu).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have heq : cC (contractVertex G {ρ} hu) = cC (contractVertex G {ρ} hv) := by
            congr 1; exact Subtype.ext hproj_uv
          split_ifs with hne
          · exact (hne heq).elim
          · congr 1
            refine ProperColoring.ext_apply fun q ↦ ?_
            obtain ⟨x, hx, hxq⟩ := exists_contractVertex G {ρ} q
            have hq_eq : contractVertex G {ρ} hx = q :=
              Subtype.ext ((coe_contractVertex G {ρ} hx).trans hxq)
            rw [← hq_eq]
            exact htoContract_apply ⟨fun w ↦ cC (contractVertex G {ρ} w.2), _⟩
              (not_ne_iff.mp hne) hx }

/-- **Deletion–contraction coloring sum**: for any non-loop edge `ρ` linking `u` and `v`
(`hρ : G.IsLink ρ u v`, `u ≠ v`) in a multigraph on a finite vertex set,
`χ(G \ ρ, k) = χ(G, k) + χ(G / ρ, k)`. -/
theorem coloringCount_deleteEdges_eq_add_contractEdges {G : Graph α β} [Finite V(G)]
    {ρ : β} {u v : α} (hρ : G.IsLink ρ u v) (huv : u ≠ v) (k : ℕ) :
    coloringCount (G.deleteEdges {ρ}) k =
      coloringCount G k + coloringCount (G.contractEdges {ρ}) k := by
  have hfin_del : Finite V(G.deleteEdges {ρ}) := by
    rw [Graph.vertexSet_deleteEdges]; infer_instance
  have hfin_con : Finite V(G.contractEdges {ρ}) := by
    rw [Graph.vertexSet_contractEdges]
    exact ((Set.toFinite V(G)).image _).to_subtype
  rw [coloringCount_def, coloringCount_def, coloringCount_def,
    Nat.card_congr (deleteEdgesColoringEquivSum hρ huv k), Nat.card_sum]

/-- **Deletion–minus–contraction formula (in `ℕ`)**: for any non-loop edge `ρ` linking `u` and `v`
(`hρ : G.IsLink ρ u v`, `u ≠ v`) in a multigraph on a finite vertex set,
`χ(G, k) = χ(G \ ρ, k) - χ(G / ρ, k)`. -/
theorem coloringCount_eq_deleteEdges_sub_contractEdges {G : Graph α β} [Finite V(G)]
    {ρ : β} {u v : α} (hρ : G.IsLink ρ u v) (huv : u ≠ v) (k : ℕ) :
    coloringCount G k =
      coloringCount (G.deleteEdges {ρ}) k - coloringCount (G.contractEdges {ρ}) k := by
  rw [coloringCount_deleteEdges_eq_add_contractEdges hρ huv k, Nat.add_sub_cancel_right]

/-- **Deletion–minus–contraction formula (in `ℤ`)**: for any edge `ρ ∈ E(G)` (loop or non-loop)
in a multigraph on a finite vertex set,
`(χ(G, k) : ℤ) = (χ(G \ ρ, k) : ℤ) - (χ(G / ρ, k) : ℤ)`. -/
theorem coloringCount_int_eq_deleteEdges_sub_contractEdges {G : Graph α β} [Finite V(G)]
    {ρ : β} (hρ_mem : ρ ∈ E(G)) (k : ℕ) :
    (coloringCount G k : ℤ) =
      (coloringCount (G.deleteEdges {ρ}) k : ℤ) - (coloringCount (G.contractEdges {ρ}) k : ℤ) := by
  obtain ⟨u, v, hρ⟩ := G.exists_isLink_of_mem_edgeSet hρ_mem
  by_cases huv : u = v
  · subst huv
    have hloop : G.IsLoopAt ρ u := Graph.isLink_self_iff.mp hρ
    rw [coloringCount_eq_zero_of_isLoopAt hloop k,
      coloringCount_contractEdges_eq_deleteEdges_of_isLoopAt hloop k, Nat.cast_zero, sub_self]
  · rw [coloringCount_deleteEdges_eq_add_contractEdges hρ huv k, Nat.cast_add, add_sub_cancel_right]

end DeletionContraction

/-! ### Existence and Uniqueness of the Chromatic Polynomial (Section 7 Exercise) -/

section ChromaticPolynomial

universe u

variable {α : Type u} {β : Type*}

/-- **Section 7 Exercise (`arXiv:1803.03749v1`)**: for every finite multigraph `G : Graph α β`,
there exists a unique polynomial `P ∈ ℤ[X]` such that `P.eval (k : ℤ) = (coloringCount G k : ℤ)`
for every `k : ℕ`. Proved by induction on `V(G).ncard + E(G).ncard` via the
deletion–minus–contraction recurrence. -/
theorem existsUnique_chromaticPolynomial (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    ∃! P : Polynomial ℤ, ∀ k : ℕ, P.eval (k : ℤ) = (coloringCount G k : ℤ) := by
  have hex : ∀ (n : ℕ) {γ : Type u} (H : Graph γ β) [Finite V(H)] [Finite E(H)],
      V(H).ncard + E(H).ncard = n →
        ∃ P : Polynomial ℤ, ∀ k : ℕ, P.eval (k : ℤ) = (coloringCount H k : ℤ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro γ H _ _ hn
      rcases Set.eq_empty_or_nonempty E(H) with hE | ⟨ρ, hρ_mem⟩
      · refine ⟨Polynomial.X ^ V(H).ncard, fun k ↦ ?_⟩
        rw [Polynomial.eval_pow, Polynomial.eval_X, coloringCount_noEdge hE k, Nat.cast_pow]
      · have hE_fin : E(H).Finite := Set.toFinite E(H)
        have hV_fin : V(H).Finite := Set.toFinite V(H)
        let H₁ : Graph γ β := H.deleteEdges {ρ}
        let H₂ : Graph (Quotient (H.contractSetoid {ρ})) β := H.contractEdges {ρ}
        have hV₁_fin : Finite V(H₁) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
        have hE₁_eq : E(H₁) = E(H) \ {ρ} := Graph.edgeSet_deleteEdges H {ρ}
        have hE₂_eq : E(H₂) = E(H) \ {ρ} := Graph.edgeSet_contractEdges H {ρ}
        have hE₁_fin : Finite E(H₁) := by rw [hE₁_eq]; exact (hE_fin.sdiff).to_subtype
        have hE₂_fin : Finite E(H₂) := by rw [hE₂_eq]; exact (hE_fin.sdiff).to_subtype
        have hV₂_fin : Finite V(H₂) := by
          rw [Graph.vertexSet_contractEdges]
          exact (hV_fin.image _).to_subtype
        have hE_diff_lt : (E(H) \ {ρ}).ncard < E(H).ncard :=
          Set.ncard_sdiff_singleton_lt_of_mem hρ_mem hE_fin
        have hV₂_le : V(H₂).ncard ≤ V(H).ncard := by
          rw [Graph.vertexSet_contractEdges]
          exact Set.ncard_image_le hV_fin
        have hlt₁ : V(H₁).ncard + E(H₁).ncard < n := by
          have hV₁ : V(H₁).ncard = V(H).ncard := by rw [Graph.vertexSet_deleteEdges]
          rw [hV₁, hE₁_eq]
          omega
        have hlt₂ : V(H₂).ncard + E(H₂).ncard < n := by
          rw [hE₂_eq]
          omega
        obtain ⟨P₁, hP₁⟩ := ih (V(H₁).ncard + E(H₁).ncard) hlt₁ H₁ rfl
        obtain ⟨P₂, hP₂⟩ := ih (V(H₂).ncard + E(H₂).ncard) hlt₂ H₂ rfl
        refine ⟨P₁ - P₂, fun k ↦ ?_⟩
        rw [Polynomial.eval_sub, hP₁ k, hP₂ k,
          coloringCount_int_eq_deleteEdges_sub_contractEdges hρ_mem k]
  obtain ⟨P, hP⟩ := hex (V(G).ncard + E(G).ncard) G rfl
  refine ⟨P, hP, fun Q hQ ↦ ?_⟩
  refine Polynomial.eq_of_infinite_eval_eq Q P
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun k ↦ ?_)
  rw [Set.mem_ofPred_eq, hQ k, hP k]

/-- The canonical chromatic polynomial `P_G ∈ ℤ[X]` of a finite multigraph `G : Graph α β`. -/
noncomputable def multigraphChromaticPolynomial (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Polynomial ℤ :=
  (existsUnique_chromaticPolynomial G).exists.choose

/-- Evaluating `multigraphChromaticPolynomial G` at a natural number `k : ℕ` yields the number of
proper `k`-colorings `coloringCount G k`. -/
@[simp]
theorem eval_multigraphChromaticPolynomial_natCast (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (k : ℕ) :
    (multigraphChromaticPolynomial G).eval (k : ℤ) = (coloringCount G k : ℤ) :=
  (existsUnique_chromaticPolynomial G).exists.choose_spec k

/-- Uniqueness characterization of `multigraphChromaticPolynomial G`. -/
theorem eq_multigraphChromaticPolynomial_of_eval_natCast {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {P : Polynomial ℤ}
    (h : ∀ k : ℕ, P.eval (k : ℤ) = (coloringCount G k : ℤ)) :
    P = multigraphChromaticPolynomial G :=
  (existsUnique_chromaticPolynomial G).unique h (eval_multigraphChromaticPolynomial_natCast G)

/-- For an edgeless finite multigraph `E(G) = ∅`,
`multigraphChromaticPolynomial G = X ^ V(G).ncard`. -/
theorem multigraphChromaticPolynomial_noEdge {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G) = ∅) :
    multigraphChromaticPolynomial G = Polynomial.X ^ V(G).ncard := by
  symm
  refine eq_multigraphChromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X, coloringCount_noEdge hE k, Nat.cast_pow]

/-- For a finite multigraph containing a loop `G.IsLoopAt ρ x`,
`multigraphChromaticPolynomial G = 0`. -/
theorem multigraphChromaticPolynomial_eq_zero_of_isLoopAt {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {ρ : β} {x : α} (h : G.IsLoopAt ρ x) :
    multigraphChromaticPolynomial G = 0 := by
  symm
  refine eq_multigraphChromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [Polynomial.eval_zero, coloringCount_eq_zero_of_isLoopAt h k, Nat.cast_zero]

/-- **Polynomial deletion–minus–contraction identity**: for any edge `ρ ∈ E(G)` in a finite
multigraph `G : Graph α β`,
`multigraphChromaticPolynomial G =
  multigraphChromaticPolynomial (G.deleteEdges {ρ}) -
    multigraphChromaticPolynomial (G.contractEdges {ρ})`. -/
theorem multigraphChromaticPolynomial_eq_delete_sub_contract (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {ρ : β} (hρ_mem : ρ ∈ E(G))
    [Finite V(G.deleteEdges {ρ})] [Finite E(G.deleteEdges {ρ})]
    [Finite V(G.contractEdges {ρ})] [Finite E(G.contractEdges {ρ})] :
    multigraphChromaticPolynomial G =
      multigraphChromaticPolynomial (G.deleteEdges {ρ}) -
        multigraphChromaticPolynomial (G.contractEdges {ρ}) := by
  symm
  refine eq_multigraphChromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [Polynomial.eval_sub, eval_multigraphChromaticPolynomial_natCast,
    eval_multigraphChromaticPolynomial_natCast,
    coloringCount_int_eq_deleteEdges_sub_contractEdges hρ_mem k]

/-! ### Bridge to `SimpleGraph.chromaticPolynomial` -/

/-- For a loopless multigraph `G : Graph α β`, proper `k`-colorings of `G` are in canonical
bijection with `SimpleGraph.Coloring`s of `G.toSimpleGraph`, since parallel edges impose identical
distinctness constraints. -/
def properColoringEquivToSimpleGraphColoring (G : Graph α β) [G.Loopless] (k : ℕ) :
    ProperColoring G k ≃ G.toSimpleGraph.Coloring (Fin k) where
  toFun c := SimpleGraph.Coloring.mk c.toFun fun {u v} hadj ↦ by
    obtain ⟨_, e, hlink⟩ := (Graph.toSimpleGraph_adj G u v).mp hadj
    exact c.isProper u.2 v.2 hlink
  invFun C :=
    { toFun := ⇑C
      isProper := fun e x y hx hy hlink ↦ by
        have hxy : x ≠ y := by
          rintro rfl
          exact G.not_isLoopAt e x (Graph.isLink_self_iff.mp hlink)
        have hadj : G.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
          (Graph.toSimpleGraph_adj G _ _).mpr ⟨Subtype.coe_ne_coe.mp hxy, ⟨e, hlink⟩⟩
        exact C.valid hadj }
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any finite loopless multigraph `G : Graph α β`, its multigraph chromatic polynomial
coincides with `G.toSimpleGraph.chromaticPolynomial`. -/
theorem multigraphChromaticPolynomial_eq_toSimpleGraph (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] :
    multigraphChromaticPolynomial G = G.toSimpleGraph.chromaticPolynomial := by
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast_natCard fun k ↦ ?_
  rw [eval_multigraphChromaticPolynomial_natCast, coloringCount_def,
    Nat.card_congr (properColoringEquivToSimpleGraphColoring G k)]

end ChromaticPolynomial

end Papers.arxiv_1803_03749
