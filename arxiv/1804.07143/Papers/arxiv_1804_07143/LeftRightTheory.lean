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
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Data.Finset.Max
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 5 (Theory): Trémaux Trees and Left-Right Relations

This module formalizes the rooted-tree foundations and de Fraysseix–Rosenstiehl `T`-alike and
`T`-opposite relations from Section 5 of Markus Chimani, Ivo Hedtke, and Tilo Wiedera,
*"Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments"*
(`arXiv:1804.07143`, `main.tex`, lines 544–576):

* Strict ancestor order (`TreeLt`), lowest common ancestor (`treeMeet`), and unique Trémaux edge
  orientation (`tremauxSrc`, `tremauxTgt`).
* The `T`-alike (`IsTAlike`, P1) and `T`-opposite (`IsTOppositeP2`, P2; `IsTOppositeP3`, corrected
  P3 matching Figure 1(c) and `P³`; `IsTOpposite`) relations and valid `2`-colorings
  (`IsValidLRColoring`), together with a proof (`literal_P3_impossible`) that the literal printed
  P3 clause in `main.tex:568` is unsatisfiable in any tree.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. Strict Ancestor Order, Meet (LCA), and Trémaux Edge Orientation -/

section TremauxTree

universe u

variable {V : Type u}

/-- A spanning tree `T ≤ G` rooted at `r` is a *Trémaux tree* (depth-first search tree) of `G` if
every edge of `G` joins an ancestor–descendant pair in `(T, r)` (`main.tex:548–550`). -/
def IsTremauxTree (G : SimpleGraph V) (r : V) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ ∃ hT : T.IsTree, ∀ ⦃x y : V⦄, G.Adj x y → hT.IsAncestor r x y ∨ hT.IsAncestor r y x

theorem isTremauxTree_iff {G T : SimpleGraph V} {r : V} :
    IsTremauxTree G r T ↔
      T ≤ G ∧ ∃ hT : T.IsTree,
        ∀ ⦃x y : V⦄, G.Adj x y → hT.IsAncestor r x y ∨ hT.IsAncestor r y x :=
  Iff.rfl

theorem IsTremauxTree.le {G T : SimpleGraph V} {r : V} (h : IsTremauxTree G r T) : T ≤ G :=
  h.1

theorem IsTremauxTree.isTree {G T : SimpleGraph V} {r : V} (h : IsTremauxTree G r T) : T.IsTree :=
  h.2.1

theorem IsTremauxTree.ancestor_or_ancestor {G T : SimpleGraph V} {r : V}
    (h : IsTremauxTree G r T) ⦃x y : V⦄ (hxy : G.Adj x y) :
    h.isTree.IsAncestor r x y ∨ h.isTree.IsAncestor r y x :=
  h.2.2 hxy

private lemma reachable_induce_ne_of_not_mem_support {G : SimpleGraph V} {u x y : V}
    (q : G.Walk x y) (hq : u ∉ q.support) :
    (G.induce {v : V | v ≠ u}).Reachable
      ⟨x, fun h ↦ hq (h ▸ q.start_mem_support)⟩
      ⟨y, fun h ↦ hq (h ▸ q.end_mem_support)⟩ := by
  induction q with
  | nil => exact Reachable.rfl
  | @cons a b c hab q' ih =>
    have ha : a ≠ u := fun h ↦ hq (by simp [h])
    have hq' : u ∉ q'.support := fun h ↦ hq (by simp [h])
    have hb : b ≠ u := fun h ↦ hq' (h ▸ q'.start_mem_support)
    have hstep : (G.induce {v : V | v ≠ u}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hstep.reachable.trans (ih hq')

private lemma exists_adj_reachable_induce_ne {G : SimpleGraph V} {u x y : V}
    (q : G.Walk x y) (hu : u ∈ q.support) (hy : y ≠ u) :
    ∃ (w : V) (hw : w ≠ u), G.Adj u w ∧
      (G.induce {v : V | v ≠ u}).Reachable ⟨w, hw⟩ ⟨y, hy⟩ := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact (hy hu.symm).elim
  | @cons a b c hab q' ih =>
    by_cases hq' : u ∈ q'.support
    · exact ih hq' hy
    · have hau : a = u := by
        simp only [Walk.support_cons, List.mem_cons] at hu
        exact (hu.resolve_right hq').symm
      have hb : b ≠ u := fun h ↦ hq' (h ▸ q'.start_mem_support)
      exact ⟨b, hb, hau ▸ hab, reachable_induce_ne_of_not_mem_support q' hq'⟩

private lemma connected_induce_compSet {G : SimpleGraph V} {u : V}
    (C : (G.induce {v : V | v ≠ u}).ConnectedComponent) :
    (G.induce {v : V | ∃ hv : v ≠ u,
      (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C}).Connected := by
  let H : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
  let compSet : Set V := {v : V | ∃ hv : v ≠ u, H.connectedComponentMk ⟨v, hv⟩ = C}
  obtain ⟨⟨x₀, hx₀⟩, hx₀C⟩ := C.nonempty_supp
  refine @Connected.mk _ (G.induce compSet) (fun a b ↦ ?_) ⟨⟨x₀, hx₀, hx₀C⟩⟩
  obtain ⟨ha_ne, haC⟩ := a.2
  obtain ⟨hb_ne, hbC⟩ := b.2
  obtain ⟨p⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
  suffices ∀ {p₁ p₂ : {v : V // v ≠ u}} (w : H.Walk p₁ p₂)
      (h1 : H.connectedComponentMk p₁ = C) (h2 : H.connectedComponentMk p₂ = C),
      (G.induce compSet).Reachable ⟨p₁.1, p₁.2, h1⟩ ⟨p₂.1, p₂.2, h2⟩ from this p haC hbC
  intro p₁ p₂ w
  induction w with
  | nil => intro h1 h2; exact Reachable.rfl
  | @cons p₁ p₂ p₃ hadj w' ihw =>
    intro h1 h3
    have h2 : H.connectedComponentMk p₂ = C :=
      (ConnectedComponent.sound hadj.reachable).symm.trans h1
    have hstep : (G.induce compSet).Adj ⟨p₁.1, p₁.2, h1⟩ ⟨p₂.1, p₂.2, h2⟩ := hadj
    exact hstep.reachable.trans (ihw h2 h3)

private def graftedTremauxGraph {V : Type u} {G : SimpleGraph V} (u : V)
    (wC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      {v : V // ∃ hv : v ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C})
    (TC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      SimpleGraph {v : V // ∃ hv : v ≠ u,
        (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C}) :
    SimpleGraph V where
  Adj x y :=
    (x = u ∧ ∃ C, y = (wC C).1) ∨
    (y = u ∧ ∃ C, x = (wC C).1) ∨
    ∃ (C : (G.induce {v : V | v ≠ u}).ConnectedComponent)
      (hx : ∃ hv : x ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨x, hv⟩ = C)
      (hy : ∃ hv : y ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨y, hv⟩ = C),
      (TC C).Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨by
    rintro x y (h | h | ⟨C, hx, hy, hadj⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨C, hy, hx, hadj.symm⟩)⟩
  loopless := ⟨by
    rintro x (⟨rfl, C, hEq⟩ | ⟨rfl, C, hEq⟩ | ⟨C, hx, _, hadj⟩)
    · exact (wC C).2.1 hEq.symm
    · exact (wC C).2.1 hEq.symm
    · exact (TC C).loopless.irrefl ⟨x, hx⟩ hadj⟩

private lemma graftedTremauxGraph_isTree {V : Type u} {G : SimpleGraph V} (u : V)
    (wC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      {v : V // ∃ hv : v ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C})
    (TC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      SimpleGraph {v : V // ∃ hv : v ≠ u,
        (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C})
    (hTremC : ∀ C, IsTremauxTree (G.induce {v : V | ∃ hv : v ≠ u,
      (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C}) (wC C) (TC C)) :
    (graftedTremauxGraph u wC TC).IsTree := by
  classical
  let H : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
  let compSet (C : H.ConnectedComponent) : Set V :=
    {v : V | ∃ hv : v ≠ u, H.connectedComponentMk ⟨v, hv⟩ = C}
  let T : SimpleGraph V := graftedTremauxGraph u wC TC
  let homC (C : H.ConnectedComponent) : TC C →g T :=
    ⟨Subtype.val, fun {a b} hab ↦ Or.inr (Or.inr ⟨C, a.2, b.2, hab⟩)⟩
  have hT_conn : T.Connected := by
    have hreach_u : ∀ v : V, T.Reachable u v := fun v ↦ by
      by_cases hv : v = u
      · exact hv ▸ Reachable.rfl
      · let C : H.ConnectedComponent := H.connectedComponentMk ⟨v, hv⟩
        have hadj : T.Adj u (wC C).1 := Or.inl ⟨rfl, C, rfl⟩
        exact hadj.reachable.trans
          (((hTremC C).isTree.connected (wC C) ⟨v, hv, rfl⟩).map (homC C))
    exact @Connected.mk _ T (fun a b ↦ (hreach_u a).symm.trans (hreach_u b)) ⟨u⟩
  let height : V → ℕ := fun v ↦
    if hv : v = u then 0
    else (TC (H.connectedComponentMk ⟨v, hv⟩)).dist (wC (H.connectedComponentMk ⟨v, hv⟩))
      ⟨v, hv, rfl⟩ + 1
  have hheight_mem : ∀ (C : H.ConnectedComponent) (a : ↥(compSet C)),
      height a.1 = (TC C).dist (wC C) a + 1 := by
    rintro C ⟨v, hv, rfl⟩; simp only [height, hv, ↓reduceDIte]
  refine ⟨hT_conn, isAcyclic_of_forall_adj_le_eq height fun v x y hvx hvy hle_x hle_y ↦ ?_⟩
  by_cases hv : v = u
  · rw [hv] at hvx hle_x
    simp only [height, ↓reduceDIte, hvx.ne.symm] at hle_x; omega
  · let C : H.ConnectedComponent := H.connectedComponentMk ⟨v, hv⟩
    have hvC : v ∈ compSet C := ⟨hv, rfl⟩
    have hcomp_eq : ∀ {C' : H.ConnectedComponent}, v ∈ compSet C' → C' = C :=
      fun ⟨_, hC'⟩ ↦ hC'.symm
    have hstep : ∀ {z : V}, T.Adj v z → height z ≤ height v →
        (⟨v, hvC⟩ = wC C ∧ z = u) ∨
        ∃ hzC : z ∈ compSet C, (hTremC C).isTree.IsChild (wC C) ⟨z, hzC⟩ ⟨v, hvC⟩ := by
      intro z hvz hle_z
      rcases hvz with ⟨hv', _, _⟩ | ⟨rfl, C', hEq⟩ | ⟨C', hvC', hzC', hadj⟩
      · exact (hv hv').elim
      · have hCC' : C' = C := hcomp_eq (hEq ▸ (wC C').2)
        subst hCC'; exact Or.inl ⟨Subtype.ext hEq, rfl⟩
      · have hCC' : C' = C := hcomp_eq hvC'
        subst hCC'
        have hdist_le : (TC C).dist (wC C) ⟨z, hzC'⟩ ≤ (TC C).dist (wC C) ⟨v, hvC⟩ := by
          have hz_h : height z = (TC C).dist (wC C) ⟨z, hzC'⟩ + 1 := hheight_mem C ⟨z, hzC'⟩
          have hv_h : height v = (TC C).dist (wC C) ⟨v, hvC⟩ + 1 := hheight_mem C ⟨v, hvC⟩
          omega
        rcases ((hTremC C).isTree.adj_iff_isChild_or_isChild (o := wC C)).mp hadj with
          hchild | hpar
        · have hlen := hchild.vertexLength_eq
          rw [vertexLength_def, vertexLength_def] at hlen; omega
        · exact Or.inr ⟨hzC', hpar⟩
    rcases hstep hvx hle_x with ⟨hvw, rfl⟩ | ⟨hxC, hpar_x⟩ <;>
      rcases hstep hvy hle_y with ⟨_, rfl⟩ | ⟨hyC, hpar_y⟩
    · rfl
    · exact (hpar_y.ne_root hvw).elim
    · exact (hpar_x.ne_root (by assumption)).elim
    · exact congrArg Subtype.val (hpar_x.unique_parent hpar_y)

private theorem exists_isTremauxTree_of_card :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.Connected → ∀ r : V, ∃ T : SimpleGraph V, IsTremauxTree G r T := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hG u
    classical
    let H : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
    let compSet (C : H.ConnectedComponent) : Set V :=
      {v : V | ∃ hv : v ≠ u, H.connectedComponentMk ⟨v, hv⟩ = C}
    let GC (C : H.ConnectedComponent) : SimpleGraph ↥(compSet C) := G.induce (compSet C)
    have hGC_conn : ∀ C : H.ConnectedComponent, (GC C).Connected :=
      fun C ↦ connected_induce_compSet C
    have hattach_ex : ∀ C : H.ConnectedComponent, ∃ w : ↥(compSet C), G.Adj u w.1 := fun C ↦ by
      obtain ⟨⟨x, hx_ne, hxC⟩⟩ := (hGC_conn C).nonempty
      obtain ⟨q⟩ := hG u x
      obtain ⟨w, hw_ne, huw, hreach⟩ :=
        exists_adj_reachable_induce_ne q q.start_mem_support hx_ne
      exact ⟨⟨w, hw_ne, (ConnectedComponent.sound hreach).trans hxC⟩, huw⟩
    let wC (C : H.ConnectedComponent) : ↥(compSet C) := (hattach_ex C).choose
    have hwC_adj : ∀ C : H.ConnectedComponent, G.Adj u (wC C).1 :=
      fun C ↦ (hattach_ex C).choose_spec
    have hTC_ex : ∀ C : H.ConnectedComponent,
        ∃ TC : SimpleGraph ↥(compSet C), IsTremauxTree (GC C) (wC C) TC := fun C ↦ by
      have hlt : Fintype.card ↥(compSet C) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (p := fun v : V ↦ v ∈ compSet C) (x := u)
          fun ⟨hu_ne, _⟩ ↦ hu_ne rfl
      exact ih (Fintype.card ↥(compSet C)) hlt rfl (hGC_conn C) (wC C)
    let TC (C : H.ConnectedComponent) : SimpleGraph ↥(compSet C) := (hTC_ex C).choose
    have hTremC : ∀ C : H.ConnectedComponent, IsTremauxTree (GC C) (wC C) (TC C) :=
      fun C ↦ (hTC_ex C).choose_spec
    let T : SimpleGraph V := graftedTremauxGraph u wC TC
    have hT_le : T ≤ G := by
      rintro x y (⟨rfl, C, rfl⟩ | ⟨rfl, C, rfl⟩ | ⟨C, hx, hy, hadj⟩)
      · exact hwC_adj C
      · exact (hwC_adj C).symm
      · exact (hTremC C).le hadj
    have hT_tree : T.IsTree := graftedTremauxGraph_isTree u wC TC hTremC
    let homC (C : H.ConnectedComponent) : TC C →g T :=
      ⟨Subtype.val, fun {a b} hab ↦ Or.inr (Or.inr ⟨C, a.2, b.2, hab⟩)⟩
    have hanc_lift : ∀ (C : H.ConnectedComponent) (a b : ↥(compSet C)),
        (hTremC C).isTree.IsAncestor (wC C) a b → hT_tree.IsAncestor u a.1 b.1 := by
      intro C a b hab
      let p : (TC C).Walk (wC C) b := (hTremC C).isTree.uniquePath (wC C) b
      let p' : T.Walk (wC C).1 b.1 := p.map (homC C)
      have hp'_path : p'.IsPath :=
        ((hTremC C).isTree.uniquePath_isPath (wC C) b).map Subtype.val_injective
      have hu_not_mem : u ∉ p'.support := fun hu_mem ↦ by
        rw [Walk.support_map] at hu_mem
        obtain ⟨z, _, hz⟩ := List.mem_map.mp hu_mem
        exact z.2.1 hz
      have hadj_u : T.Adj u (wC C).1 := Or.inl ⟨rfl, C, rfl⟩
      let q : T.Walk u b.1 := Walk.cons hadj_u p'
      have hq_eq : q = hT_tree.uniquePath u b.1 :=
        hT_tree.uniquePath_eq_of_isPath (Walk.IsPath.cons hp'_path hu_not_mem)
      rw [IsTree.isAncestor_def, ← hq_eq, Walk.support_cons]
      refine List.mem_cons_of_mem u ?_
      rw [Walk.support_map]
      exact List.mem_map_of_mem hab
    refine ⟨T, hT_le, hT_tree, fun x y hxy ↦ ?_⟩
    by_cases hx : x = u
    · rw [hx]; exact Or.inl (hT_tree.isAncestor_root u y)
    · by_cases hy : y = u
      · rw [hy]; exact Or.inr (hT_tree.isAncestor_root u x)
      · let C : H.ConnectedComponent := H.connectedComponentMk ⟨x, hx⟩
        have hadjH : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
        have hyC : H.connectedComponentMk ⟨y, hy⟩ = C :=
          (ConnectedComponent.sound hadjH.reachable).symm
        rcases (hTremC C).ancestor_or_ancestor
            (show (GC C).Adj ⟨x, hx, rfl⟩ ⟨y, hy, hyC⟩ from hxy) with h1 | h2
        · exact Or.inl (hanc_lift C ⟨x, hx, rfl⟩ ⟨y, hy, hyC⟩ h1)
        · exact Or.inr (hanc_lift C ⟨y, hy, hyC⟩ ⟨x, hx, rfl⟩ h2)

/-- Every finite connected simple graph admits a Trémaux spanning tree rooted at any chosen
vertex `r`. -/
theorem exists_isTremauxTree [Finite V] {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, IsTremauxTree G r T := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_isTremauxTree_of_card (Fintype.card V) rfl hG r

end TremauxTree

section TremauxOrder

variable {V : Type*}

/-- Strict ancestor relation `u ≺ v` in a rooted tree `(T, r)` (`main.tex:551–552`). -/
def TreeLt {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : Prop :=
  hT.IsAncestor r u v ∧ u ≠ v

theorem treeLt_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    TreeLt hT r u v ↔ hT.IsAncestor r u v ∧ u ≠ v :=
  Iff.rfl

theorem TreeLt.isAncestor {T : SimpleGraph V} {hT : T.IsTree} {r u v : V}
    (h : TreeLt hT r u v) : hT.IsAncestor r u v :=
  h.1

theorem TreeLt.ne {T : SimpleGraph V} {hT : T.IsTree} {r u v : V}
    (h : TreeLt hT r u v) : u ≠ v :=
  h.2

theorem TreeLt.irrefl {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : ¬ TreeLt hT r u u :=
  fun h ↦ h.2 rfl

theorem TreeLt.trans {T : SimpleGraph V} {hT : T.IsTree} {r u v w : V}
    (h1 : TreeLt hT r u v) (h2 : TreeLt hT r v w) : TreeLt hT r u w :=
  ⟨hT.isAncestor_trans h1.1 h2.1, fun heq ↦
    h1.2 (hT.isAncestor_antisymm h1.1 (heq ▸ h2.1))⟩

theorem TreeLt.trans_isAncestor {T : SimpleGraph V} {hT : T.IsTree} {r u v w : V}
    (h1 : TreeLt hT r u v) (h2 : hT.IsAncestor r v w) : TreeLt hT r u w :=
  ⟨hT.isAncestor_trans h1.1 h2, fun heq ↦
    h1.2 (hT.isAncestor_antisymm h1.1 (heq ▸ h2))⟩

theorem TreeLt.of_isAncestor_trans {T : SimpleGraph V} {hT : T.IsTree} {r u v w : V}
    (h1 : hT.IsAncestor r u v) (h2 : TreeLt hT r v w) : TreeLt hT r u w :=
  ⟨hT.isAncestor_trans h1 h2.1, fun heq ↦
    h2.2 (hT.isAncestor_antisymm h2.1 (heq ▸ h1))⟩

theorem TreeLt.ne_root {T : SimpleGraph V} {hT : T.IsTree} {r u v : V}
    (h : TreeLt hT r u v) : v ≠ r := by
  intro hv
  subst hv
  exact h.2 (hT.isAncestor_root_iff.mp h.1)

theorem TreeLt.vertexLength_lt {T : SimpleGraph V} {hT : T.IsTree} {r u v : V}
    (h : TreeLt hT r u v) : T.vertexLength r u < T.vertexLength r v :=
  hT.vertexLength_lt_of_isAncestor_ne h.1 h.2

/-- Any two ancestors of the same vertex `v` in a rooted tree are comparable. -/
theorem isAncestor_total_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {r u₁ u₂ v : V}
    (h₁ : hT.IsAncestor r u₁ v) (h₂ : hT.IsAncestor r u₂ v) :
    hT.IsAncestor r u₁ u₂ ∨ hT.IsAncestor r u₂ u₁ := by
  have h12 : ∀ a b : V, hT.IsAncestor r a v → hT.IsAncestor r b v →
      T.dist r a ≤ T.dist r b → hT.IsAncestor r a b := by
    intro a b ha hb hle
    have happ := hT.uniquePath_append_of_mem_support hb
    have hamem : a ∈ ((hT.uniquePath r b).append (hT.uniquePath b v)).support := by
      rw [happ]; exact ha
    rcases (Walk.mem_support_append_iff _ _).mp hamem with hleft | hright
    · exact hleft
    · have hdb : T.dist b a + T.dist a v = T.dist b v :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hright
      have hda : T.dist r a + T.dist a v = T.dist r v :=
        hT.isAncestor_iff_dist_add_dist_eq.mp ha
      have hdbv : T.dist r b + T.dist b v = T.dist r v :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hb
      have hba0 : T.dist b a = 0 := by omega
      have hba : b = a := hT.connected.dist_eq_zero_iff.mp hba0
      subst hba
      exact hT.isAncestor_refl r b
  rcases le_total (T.dist r u₁) (T.dist r u₂) with hle | hle
  · exact Or.inl (h12 u₁ u₂ h₁ h₂ hle)
  · exact Or.inr (h12 u₂ u₁ h₂ h₁ hle)

/-- Existence of a deepest common ancestor (meet / LCA) in a finite rooted tree. -/
private lemma exists_treeMeet [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    ∃ m : V, hT.IsAncestor r m u ∧ hT.IsAncestor r m v ∧
      ∀ w : V, hT.IsAncestor r w u → hT.IsAncestor r w v → hT.IsAncestor r w m := by
  cases nonempty_fintype V
  classical
  let S : Finset V := Finset.univ.filter fun w ↦ hT.IsAncestor r w u ∧ hT.IsAncestor r w v
  have hS : S.Nonempty := ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hT.isAncestor_root r u, hT.isAncestor_root r v⟩⟩
  obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (T.vertexLength r) hS
  obtain ⟨hmu, hmv⟩ := (Finset.mem_filter.mp hmS).2
  refine ⟨m, hmu, hmv, fun w hwu hwv ↦ ?_⟩
  rcases isAncestor_total_of_isAncestor hT hwu hmu with hwm | hmw
  · exact hwm
  · by_cases heq : m = w
    · subst heq; exact hT.isAncestor_refl r m
    · exfalso
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hmw heq
      have hle := hmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv⟩)
      omega

/-- The **meet** (closest common ancestor) `u ∧ v` in a finite rooted tree `(T, r)`
(`main.tex:557`). -/
noncomputable def treeMeet [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : V :=
  (exists_treeMeet hT r u v).choose

theorem treeMeet_isAncestor_left [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    hT.IsAncestor r (treeMeet hT r u v) u :=
  (exists_treeMeet hT r u v).choose_spec.1

theorem treeMeet_isAncestor_right [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    hT.IsAncestor r (treeMeet hT r u v) v :=
  (exists_treeMeet hT r u v).choose_spec.2.1

theorem isAncestor_treeMeet_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r w u v : V} :
    hT.IsAncestor r w (treeMeet hT r u v) ↔ hT.IsAncestor r w u ∧ hT.IsAncestor r w v :=
  ⟨fun h ↦ ⟨hT.isAncestor_trans h (treeMeet_isAncestor_left hT r u v),
      hT.isAncestor_trans h (treeMeet_isAncestor_right hT r u v)⟩,
   fun ⟨hu, hv⟩ ↦ (exists_treeMeet hT r u v).choose_spec.2.2 w hu hv⟩

theorem treeMeet_comm [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    treeMeet hT r u v = treeMeet hT r v u :=
  hT.isAncestor_antisymm
    ((isAncestor_treeMeet_iff hT).mpr
      ⟨treeMeet_isAncestor_right hT r u v, treeMeet_isAncestor_left hT r u v⟩)
    ((isAncestor_treeMeet_iff hT).mpr
      ⟨treeMeet_isAncestor_right hT r v u, treeMeet_isAncestor_left hT r v u⟩)

theorem treeMeet_assoc [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u v w : V) :
    treeMeet hT r (treeMeet hT r u v) w = treeMeet hT r u (treeMeet hT r v w) :=
  hT.isAncestor_antisymm
    ((isAncestor_treeMeet_iff hT).mpr
      ⟨hT.isAncestor_trans (treeMeet_isAncestor_left hT r _ w) (treeMeet_isAncestor_left hT r u v),
       (isAncestor_treeMeet_iff hT).mpr
         ⟨hT.isAncestor_trans (treeMeet_isAncestor_left hT r _ w)
            (treeMeet_isAncestor_right hT r u v),
          treeMeet_isAncestor_right hT r _ w⟩⟩)
    ((isAncestor_treeMeet_iff hT).mpr
      ⟨(isAncestor_treeMeet_iff hT).mpr
         ⟨treeMeet_isAncestor_left hT r u _,
          hT.isAncestor_trans (treeMeet_isAncestor_right hT r u _)
            (treeMeet_isAncestor_left hT r v w)⟩,
       hT.isAncestor_trans (treeMeet_isAncestor_right hT r u _)
         (treeMeet_isAncestor_right hT r v w)⟩)

theorem treeMeet_self [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    treeMeet hT r u u = u :=
  hT.isAncestor_antisymm (treeMeet_isAncestor_left hT r u u)
    ((isAncestor_treeMeet_iff hT).mpr ⟨hT.isAncestor_refl r u, hT.isAncestor_refl r u⟩)

theorem treeMeet_eq_left_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    treeMeet hT r u v = u ↔ hT.IsAncestor r u v :=
  ⟨fun h ↦ h ▸ treeMeet_isAncestor_right hT r u v,
   fun h ↦ hT.isAncestor_antisymm (treeMeet_isAncestor_left hT r u v)
     ((isAncestor_treeMeet_iff hT).mpr ⟨hT.isAncestor_refl r u, h⟩)⟩

theorem treeMeet_eq_right_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    treeMeet hT r u v = v ↔ hT.IsAncestor r v u := by
  rw [treeMeet_comm]; exact treeMeet_eq_left_iff hT

/-- If `m = u ∧ v` is strictly above both `u` and `v`, then `u` and `v` lie in the subtrees of two
distinct children of `m`. -/
theorem exists_distinct_children_of_treeMeet [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (hu : TreeLt hT r (treeMeet hT r u v) u) (hv : TreeLt hT r (treeMeet hT r u v) v) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ hT.IsChild r (treeMeet hT r u v) c₁ ∧
      hT.IsChild r (treeMeet hT r u v) c₂ ∧ hT.IsAncestor r c₁ u ∧ hT.IsAncestor r c₂ v := by
  obtain ⟨c₁, ⟨hc₁, hc₁u⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hu.1, hu.2.symm⟩
  obtain ⟨c₂, ⟨hc₂, hc₂v⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hv.1, hv.2.symm⟩
  refine ⟨c₁, c₂, ?_, hc₁, hc₂, hc₁u, hc₂v⟩
  intro heq
  subst heq
  have hanc : hT.IsAncestor r c₁ (treeMeet hT r u v) :=
    (isAncestor_treeMeet_iff hT).mpr ⟨hc₁u, hc₂v⟩
  exact hc₁.ne (hT.isAncestor_antisymm hc₁.isAncestor hanc)

/-- In a Trémaux tree `(T, r)` of `H`, every edge `e ∈ E(H)` has a unique endpoint pair `(s, t)`
with `s ≺ t` (`main.tex:550`). -/
private lemma existsUnique_tremauxEndpoints {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    ∃! p : V × V, e.1 = s(p.1, p.2) ∧ hTr.isTree.IsAncestor r p.1 p.2 := by
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.ind with
  | _ u v =>
    rcases hTr.ancestor_or_ancestor he' with huv | hvu
    · refine ⟨(u, v), ⟨rfl, huv⟩, fun ⟨a, b⟩ ⟨heq, hab⟩ ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (he'.ne (hTr.isTree.isAncestor_antisymm huv hab)).elim
    · refine ⟨(v, u), ⟨Sym2.eq_swap, hvu⟩, fun ⟨a, b⟩ ⟨heq, hab⟩ ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (he'.ne (hTr.isTree.isAncestor_antisymm hab hvu)).elim
      · rfl

/-- The endpoint `src(e)` (`e̊`, `main.tex:550`) of an edge `e ∈ E(H)` closer to the root `r` in a
Trémaux tree `T`. -/
noncomputable def tremauxSrc {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (e : H.edgeSet) : V :=
  (existsUnique_tremauxEndpoints hTr e).choose.1

/-- The endpoint `tgt(e)` (`ė`, `main.tex:550`) of an edge `e ∈ E(H)` farther from the root `r` in a
Trémaux tree `T`. -/
noncomputable def tremauxTgt {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (e : H.edgeSet) : V :=
  (existsUnique_tremauxEndpoints hTr e).choose.2

theorem tremauxSrc_tgt_eq {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (e : H.edgeSet) : s(tremauxSrc hTr e, tremauxTgt hTr e) = e.1 :=
  (existsUnique_tremauxEndpoints hTr e).choose_spec.1.1.symm

theorem tremauxSrc_adj_tgt {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (e : H.edgeSet) : H.Adj (tremauxSrc hTr e) (tremauxTgt hTr e) := by
  have h := e.2
  rw [← tremauxSrc_tgt_eq hTr e] at h
  exact h

theorem tremauxSrc_lt_tgt {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (e : H.edgeSet) : TreeLt hTr.isTree r (tremauxSrc hTr e) (tremauxTgt hTr e) :=
  ⟨(existsUnique_tremauxEndpoints hTr e).choose_spec.1.2, (tremauxSrc_adj_tgt hTr e).ne⟩

theorem tremauxSrc_tgt_eq_of_isAncestor {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {e : H.edgeSet} {u v : V} (he : e.1 = s(u, v)) (huv : hTr.isTree.IsAncestor r u v) :
    tremauxSrc hTr e = u ∧ tremauxTgt hTr e = v := by
  have h := (existsUnique_tremauxEndpoints hTr e).choose_spec.2 (u, v) ⟨he, huv⟩
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

theorem isCotreeEdge_iff {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (e : H.edgeSet) : e.1 ∉ T.edgeSet ↔ ¬ T.Adj (tremauxSrc hTr e) (tremauxTgt hTr e) := by
  rw [← tremauxSrc_tgt_eq hTr e]; rfl

theorem isChild_of_mem_treeEdgeSet {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {e : H.edgeSet} (he : e.1 ∈ T.edgeSet) :
    hTr.isTree.IsChild r (tremauxSrc hTr e) (tremauxTgt hTr e) := by
  have hadj : T.Adj (tremauxSrc hTr e) (tremauxTgt hTr e) := by
    rw [← tremauxSrc_tgt_eq hTr e] at he; exact he
  exact ⟨hadj, (tremauxSrc_lt_tgt hTr e).1⟩

end TremauxOrder

/-! ### 2. de Fraysseix–Rosenstiehl P1 / P2 / P3 Relations -/

section LeftRightRelations

variable {V : Type*}

/-- **Relation P1 (`T`-alike)** (Definition 1, `main.tex:560–562`): cotree edges `α, β ∈ E^T_H`
are `T`-alike if there exists a cotree edge `γ ∈ E^T_H` with
`src(γ) ≺ src(α) ≤ src(β) ≺ tgt(α) ∧ tgt(β) ∧ tgt(γ) ≺ tgt(α) ∧ tgt(β)`. -/
def IsTAlike [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (α β : H.edgeSet) : Prop :=
  α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
  ∃ γ : H.edgeSet, γ.1 ∉ T.edgeSet ∧
    TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
    hTr.isTree.IsAncestor r (tremauxSrc hTr α) (tremauxSrc hTr β) ∧
    TreeLt hTr.isTree r (tremauxSrc hTr β)
      (treeMeet hTr.isTree r (tremauxTgt hTr α)
        (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ))) ∧
    TreeLt hTr.isTree r
      (treeMeet hTr.isTree r (tremauxTgt hTr α)
        (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)))
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))

theorem isTAlike_iff [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {α β : H.edgeSet} :
    IsTAlike hTr α β ↔
      α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
      ∃ γ : H.edgeSet, γ.1 ∉ T.edgeSet ∧
        TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
        hTr.isTree.IsAncestor r (tremauxSrc hTr α) (tremauxSrc hTr β) ∧
        TreeLt hTr.isTree r (tremauxSrc hTr β)
          (treeMeet hTr.isTree r (tremauxTgt hTr α)
            (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ))) ∧
        TreeLt hTr.isTree r
          (treeMeet hTr.isTree r (tremauxTgt hTr α)
            (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)))
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β)) :=
  Iff.rfl

/-- **Relation P2 (`T`-opposite via one witness edge)** (`main.tex:563–565`): cotree edges
`α, β ∈ E^T_H` satisfy P2 if there exists a cotree edge `γ ∈ E^T_H` with
`src(γ) ≺ src(α) ≺ src(β) ≺ tgt(α) ∧ tgt(β) ∧ tgt(γ) ≺ tgt(β) ∧ tgt(γ)`. -/
def IsTOppositeP2 [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (α β : H.edgeSet) : Prop :=
  α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
  ∃ γ : H.edgeSet, γ.1 ∉ T.edgeSet ∧
    TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
    TreeLt hTr.isTree r (tremauxSrc hTr α) (tremauxSrc hTr β) ∧
    TreeLt hTr.isTree r (tremauxSrc hTr β)
      (treeMeet hTr.isTree r (tremauxTgt hTr α)
        (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ))) ∧
    TreeLt hTr.isTree r
      (treeMeet hTr.isTree r (tremauxTgt hTr α)
        (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)))
      (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ))

theorem isTOppositeP2_iff [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {α β : H.edgeSet} :
    IsTOppositeP2 hTr α β ↔
      α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
      ∃ γ : H.edgeSet, γ.1 ∉ T.edgeSet ∧
        TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
        TreeLt hTr.isTree r (tremauxSrc hTr α) (tremauxSrc hTr β) ∧
        TreeLt hTr.isTree r (tremauxSrc hTr β)
          (treeMeet hTr.isTree r (tremauxTgt hTr α)
            (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ))) ∧
        TreeLt hTr.isTree r
          (treeMeet hTr.isTree r (tremauxTgt hTr α)
            (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)))
          (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)) :=
  Iff.rfl

/-- **Relation P3 (`T`-opposite via two witness edges)** (`main.tex:566–569`, Figure 1(c)
`main.tex:796`, and `P³` `main.tex:643–649`): cotree edges `α, β ∈ E^T_H` satisfy P3 if there exist
cotree edges `γ, δ ∈ E^T_H` with `src(γ) = src(δ) ≺ src(α) = src(β) ≺ tgt(α) ∧ tgt(β)`,
`tgt(α) ∧ tgt(β) ≺ tgt(α) ∧ tgt(γ)`, and `tgt(α) ∧ tgt(β) ≺ tgt(β) ∧ tgt(δ)`. -/
def IsTOppositeP3 [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (α β : H.edgeSet) : Prop :=
  α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
  ∃ γ δ : H.edgeSet, γ.1 ∉ T.edgeSet ∧ δ.1 ∉ T.edgeSet ∧
    tremauxSrc hTr γ = tremauxSrc hTr δ ∧
    TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
    tremauxSrc hTr α = tremauxSrc hTr β ∧
    TreeLt hTr.isTree r (tremauxSrc hTr α)
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β)) ∧
    TreeLt hTr.isTree r
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr γ)) ∧
    TreeLt hTr.isTree r
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
      (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr δ))

theorem isTOppositeP3_iff [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {α β : H.edgeSet} :
    IsTOppositeP3 hTr α β ↔
      α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
      ∃ γ δ : H.edgeSet, γ.1 ∉ T.edgeSet ∧ δ.1 ∉ T.edgeSet ∧
        tremauxSrc hTr γ = tremauxSrc hTr δ ∧
        TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
        tremauxSrc hTr α = tremauxSrc hTr β ∧
        TreeLt hTr.isTree r (tremauxSrc hTr α)
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β)) ∧
        TreeLt hTr.isTree r
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr γ)) ∧
        TreeLt hTr.isTree r
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
          (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr δ)) :=
  Iff.rfl

/-- The combined `T`-opposite relation (P2 or P3). -/
def IsTOpposite [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (α β : H.edgeSet) : Prop :=
  IsTOppositeP2 hTr α β ∨ IsTOppositeP3 hTr α β

theorem isTOpposite_iff [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {α β : H.edgeSet} :
    IsTOpposite hTr α β ↔ IsTOppositeP2 hTr α β ∨ IsTOppositeP3 hTr α β :=
  Iff.rfl

/-- A valid Left-Right `2`-coloring of the cotree edges (`main.tex:574–575`): `T`-alike pairs
receive the same color and `T`-opposite pairs receive different colors. -/
def IsValidLRColoring [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (col : H.edgeSet → Bool) : Prop :=
  (∀ α β : H.edgeSet, IsTAlike hTr α β → col α = col β) ∧
  (∀ α β : H.edgeSet, IsTOpposite hTr α β → col α ≠ col β)

theorem isValidLRColoring_iff [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (col : H.edgeSet → Bool) :
    IsValidLRColoring hTr col ↔
      (∀ α β : H.edgeSet, IsTAlike hTr α β → col α = col β) ∧
      (∀ α β : H.edgeSet, IsTOpposite hTr α β → col α ≠ col β) :=
  Iff.rfl

/-- Literal printed P3 definition from `main.tex:567–568`, where `tgt(β) ∧ tgt(γ)` is printed
in place of `tgt(β) ∧ tgt(δ)`. -/
def LiteralP3 [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    (α β : H.edgeSet) : Prop :=
  α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
  ∃ γ δ : H.edgeSet, γ.1 ∉ T.edgeSet ∧ δ.1 ∉ T.edgeSet ∧
    tremauxSrc hTr γ = tremauxSrc hTr δ ∧
    TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
    tremauxSrc hTr α = tremauxSrc hTr β ∧
    TreeLt hTr.isTree r (tremauxSrc hTr α)
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β)) ∧
    TreeLt hTr.isTree r
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr γ)) ∧
    TreeLt hTr.isTree r
      (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
      (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ))

theorem literalP3_iff [Finite V] {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T)
    {α β : H.edgeSet} :
    LiteralP3 hTr α β ↔
      α.1 ∉ T.edgeSet ∧ β.1 ∉ T.edgeSet ∧
      ∃ γ δ : H.edgeSet, γ.1 ∉ T.edgeSet ∧ δ.1 ∉ T.edgeSet ∧
        tremauxSrc hTr γ = tremauxSrc hTr δ ∧
        TreeLt hTr.isTree r (tremauxSrc hTr γ) (tremauxSrc hTr α) ∧
        tremauxSrc hTr α = tremauxSrc hTr β ∧
        TreeLt hTr.isTree r (tremauxSrc hTr α)
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β)) ∧
        TreeLt hTr.isTree r
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr γ)) ∧
        TreeLt hTr.isTree r
          (treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β))
          (treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)) :=
  Iff.rfl

/-- **Vacuity of the literal printed P3 prose** (`main.tex:568`): in any rooted tree, no triple
`(a, b, c)` can satisfy both `a ∧ b ≺ a ∧ c` and `a ∧ b ≺ b ∧ c`, so `LiteralP3` is always
`False`. -/
theorem literal_P3_impossible [Finite V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (α β : H.edgeSet) : ¬ LiteralP3 hTr α β := by
  rintro ⟨_, _, γ, _, _, _, _, _, _, _, h1, h2⟩
  set m_ab := treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β)
  set m_ac := treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr γ)
  set m_bc := treeMeet hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)
  rcases isAncestor_total_of_isAncestor hTr.isTree
      (treeMeet_isAncestor_right hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr γ))
      (treeMeet_isAncestor_right hTr.isTree r (tremauxTgt hTr β) (tremauxTgt hTr γ)) with
      hle | hle
  · have hm : hTr.isTree.IsAncestor r m_ac m_ab :=
      (isAncestor_treeMeet_iff hTr.isTree).mpr
        ⟨treeMeet_isAncestor_left hTr.isTree r _ _,
         hTr.isTree.isAncestor_trans hle (treeMeet_isAncestor_left hTr.isTree r _ _)⟩
    exact h1.2 (hTr.isTree.isAncestor_antisymm h1.1 hm)
  · have hm : hTr.isTree.IsAncestor r m_bc m_ab :=
      (isAncestor_treeMeet_iff hTr.isTree).mpr
        ⟨hTr.isTree.isAncestor_trans hle (treeMeet_isAncestor_left hTr.isTree r _ _),
         treeMeet_isAncestor_left hTr.isTree r _ _⟩
    exact h2.2 (hTr.isTree.isAncestor_antisymm h2.1 hm)

end LeftRightRelations

end Papers.arxiv_1804_07143
