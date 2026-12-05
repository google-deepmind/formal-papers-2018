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
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.LeftRightTheory
public import TauCeti.Combinatorics.RibbonGraph.Contraction

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Papers.arxiv_1804_07143.FacialWalks
import TauCeti.Combinatorics.ChordDiagram
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Section 5 (Contraction and Necessity): Spanning-Tree Contraction and LR Necessity

This module formalizes spanning-tree contraction along a Trémaux tree and the necessity direction
of de Fraysseix–Rosenstiehl's Left-Right Planarity Criterion (`arXiv:1804.07143`, Section 5,
`main.tex:573–576`):

* Exact spanning-tree contraction along a given spanning tree `T ≤ H`
  (`exists_spanningTreeContraction_of_tree`) and its contiguous subtree-interval property along
  the resulting Euler tour (`exists_tourEquiv_of_treeContraction`).
* Necessity of de Fraysseix–Rosenstiehl's criterion (`exists_lrColoring_of_isTopologicallyPlanar`):
  every finite planar graph with a Trémaux tree admits a valid Left-Right `2`-coloring.
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_1804_07143

/-! ### 3. Spanning-Tree Contraction Along `T` and Subtree Intervals -/

section TreeContraction

variable {V : Type*}

/-- The involution on `H.Dart` exchanging the two darts of every edge of a spanning subgraph
`T ≤ H` and fixing every cotree dart. -/
noncomputable def treeEdgeSwap (H T : SimpleGraph V) (_hTH : T ≤ H) : Perm H.Dart := by
  classical
  exact
    { toFun := fun d ↦ if T.Adj d.fst d.snd then d.symm else d
      invFun := fun d ↦ if T.Adj d.fst d.snd then d.symm else d
      left_inv := fun d ↦ by
        by_cases h : T.Adj d.fst d.snd
        · have hs : T.Adj d.symm.fst d.symm.snd := h.symm
          simp only [h, ↓reduceIte, hs, Dart.symm_symm]
        · simp only [h, ↓reduceIte]
      right_inv := fun d ↦ by
        by_cases h : T.Adj d.fst d.snd
        · have hs : T.Adj d.symm.fst d.symm.snd := h.symm
          simp only [h, ↓reduceIte, hs, Dart.symm_symm]
        · simp only [h, ↓reduceIte] }

theorem treeEdgeSwap_apply_of_adj {H T : SimpleGraph V} (hTH : T ≤ H) {d : H.Dart}
    (hd : T.Adj d.fst d.snd) : treeEdgeSwap H T hTH d = d.symm := by
  classical
  simp only [treeEdgeSwap, Equiv.coe_fn_mk, hd, ↓reduceIte]

theorem treeEdgeSwap_apply_of_not_adj {H T : SimpleGraph V} (hTH : T ≤ H) {d : H.Dart}
    (hd : ¬ T.Adj d.fst d.snd) : treeEdgeSwap H T hTH d = d := by
  classical
  simp only [treeEdgeSwap, Equiv.coe_fn_mk, hd, ↓reduceIte]

theorem treeEdgeSwap_involutive {H T : SimpleGraph V} (hTH : T ≤ H) :
    Function.Involutive (treeEdgeSwap H T hTH) := by
  intro d
  by_cases h : T.Adj d.fst d.snd
  · rw [treeEdgeSwap_apply_of_adj hTH h, treeEdgeSwap_apply_of_adj hTH h.symm, Dart.symm_symm]
  · rw [treeEdgeSwap_apply_of_not_adj hTH h, treeEdgeSwap_apply_of_not_adj hTH h]

/-- Helper: involution swapping darts of edges in a finite subset `F ⊆ T.edgeSet`. -/
private noncomputable def forestEdgeSwap {H T : SimpleGraph V} (F : Finset T.edgeSet) :
    Perm H.Dart := by
  classical
  exact
    { toFun := fun d ↦ if ∃ e ∈ F, e.1 = d.edge then d.symm else d
      invFun := fun d ↦ if ∃ e ∈ F, e.1 = d.edge then d.symm else d
      left_inv := fun d ↦ by
        by_cases h : ∃ e ∈ F, e.1 = d.edge
        · have hs : ∃ e ∈ F, e.1 = d.symm.edge := by simpa [Dart.edge_symm] using h
          simp only [h, ↓reduceIte, hs, Dart.symm_symm]
        · simp only [h, ↓reduceIte]
      right_inv := fun d ↦ by
        by_cases h : ∃ e ∈ F, e.1 = d.edge
        · have hs : ∃ e ∈ F, e.1 = d.symm.edge := by simpa [Dart.edge_symm] using h
          simp only [h, ↓reduceIte, hs, Dart.symm_symm]
        · simp only [h, ↓reduceIte] }

/-- Helper: the subforest of `T` consisting of edges in `F : Finset T.edgeSet`. -/
private def forestGraph {T : SimpleGraph V} (F : Finset T.edgeSet) : SimpleGraph V where
  Adj u v := ∃ e ∈ F, e.1 = s(u, v)
  symm.symm u v := by rintro ⟨e, he, h⟩; exact ⟨e, he, h.trans Sym2.eq_swap⟩
  loopless.irrefl u := by
    rintro ⟨⟨e, he⟩, _, h⟩
    change e = s(u, u) at h
    rw [h] at he
    exact T.loopless.irrefl u he

private lemma forestEdgeSwap_empty {H T : SimpleGraph V} :
    forestEdgeSwap (H := H) (T := T) ∅ = 1 := by
  classical
  exact Equiv.ext fun d ↦ by simp [forestEdgeSwap]

private lemma forestEdgeSwap_univ {H T : SimpleGraph V} [Fintype T.edgeSet] (hTH : T ≤ H) :
    forestEdgeSwap (H := H) (T := T) Finset.univ = treeEdgeSwap H T hTH := by
  classical
  refine Equiv.ext fun d ↦ ?_
  by_cases h : T.Adj d.fst d.snd
  · rw [treeEdgeSwap_apply_of_adj hTH h]
    have hmem : ∃ e ∈ (Finset.univ : Finset T.edgeSet), e.1 = d.edge :=
      ⟨⟨d.edge, h⟩, Finset.mem_univ _, rfl⟩
    simp only [forestEdgeSwap, Equiv.coe_fn_mk, hmem, ↓reduceIte]
  · rw [treeEdgeSwap_apply_of_not_adj hTH h]
    have hmem : ¬ ∃ e ∈ (Finset.univ : Finset T.edgeSet), e.1 = d.edge := by
      rintro ⟨⟨e', he'⟩, _, hEq⟩
      change e' = d.edge at hEq
      rw [hEq] at he'
      exact h he'
    simp only [forestEdgeSwap, Equiv.coe_fn_mk, hmem, ↓reduceIte]

private lemma forestEdgeSwap_insert {H T : SimpleGraph V}
    [DecidableEq T.edgeSet] [DecidableEq H.Dart] (F : Finset T.edgeSet)
    {e₀ : T.edgeSet} (he₀ : e₀ ∉ F) {d₀ : H.Dart} (hd₀ : d₀.edge = e₀.1) :
    forestEdgeSwap (H := H) (T := T) (insert e₀ F) =
      Equiv.swap d₀ d₀.symm * forestEdgeSwap (H := H) (T := T) F := by
  classical
  refine Equiv.ext fun x ↦ ?_
  simp only [Perm.mul_apply, forestEdgeSwap, Equiv.coe_fn_mk]
  by_cases hx0 : x.edge = e₀.1
  · have hnotF : ¬ ∃ e ∈ F, e.1 = x.edge := by
      rintro ⟨e, heF, hEq⟩
      have heq : e₀ = e := Subtype.ext (hx0.symm.trans hEq.symm)
      exact he₀ (heq ▸ heF)
    have hin : ∃ e ∈ insert e₀ F, e.1 = x.edge := ⟨e₀, Finset.mem_insert_self _ _, hx0.symm⟩
    simp only [hin, hnotF, ↓reduceIte]
    have hpair : x = d₀ ∨ x = d₀.symm := by
      have hsym : s(x.fst, x.snd) = s(d₀.fst, d₀.snd) := hx0.trans hd₀.symm
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
      · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))
    rcases hpair with rfl | rfl
    · rw [Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_right, Dart.symm_symm]
  · have hiff : (∃ e ∈ insert e₀ F, e.1 = x.edge) ↔ (∃ e ∈ F, e.1 = x.edge) := by
      constructor
      · rintro ⟨e, he, hEq⟩
        rcases Finset.mem_insert.mp he with rfl | heF
        · exact (hx0 hEq.symm).elim
        · exact ⟨e, heF, hEq⟩
      · rintro ⟨e, heF, hEq⟩; exact ⟨e, Finset.mem_insert_of_mem heF, hEq⟩
    have hne1 : x ≠ d₀ := fun h ↦ hx0 (h ▸ hd₀)
    have hne2 : x ≠ d₀.symm := fun h ↦ hx0 (by rw [h, Dart.edge_symm]; exact hd₀)
    have hsne1 : x.symm ≠ d₀ := fun h ↦ hx0 (by rw [← Dart.edge_symm, h]; exact hd₀)
    have hsne2 : x.symm ≠ d₀.symm := fun h ↦
      hx0 (by rw [← Dart.edge_symm, h, Dart.edge_symm]; exact hd₀)
    by_cases hF : ∃ e ∈ F, e.1 = x.edge
    · simp only [hiff.mpr hF, hF, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hsne1 hsne2]
    · simp only [mt hiff.mp hF, hF, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma forestEdgeSwap_not_reachable_of_not_mem {T : SimpleGraph V} (hT : T.IsTree)
    (F : Finset T.edgeSet) {u v : V} (huv : T.Adj u v) (hnot : (⟨s(u, v), huv⟩ : T.edgeSet) ∉ F) :
    ¬ (forestGraph F).Reachable u v := by
  classical
  rintro ⟨w⟩
  let p := w.toPath
  have hle : forestGraph F ≤ T := by
    intro a b ⟨⟨e, he⟩, _, hEq⟩
    change e = s(a, b) at hEq
    rw [hEq] at he
    exact he
  let pT : T.Walk u v := p.1.map (Hom.ofLE hle)
  have hpT_path : pT.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact p.2.support_nodup.map (fun _ _ h ↦ h)
  have h1 : pT = Walk.cons huv Walk.nil :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim
      ⟨pT, hpT_path⟩ ⟨Walk.cons huv Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])⟩)
  have hmem : s(u, v) ∈ pT.edges := by rw [h1]; simp
  rw [Walk.edges_map] at hmem
  obtain ⟨e', he'_in, he'_eq⟩ := List.mem_map.mp hmem
  have he'_eq' : e' = s(u, v) := by simpa using he'_eq
  have hadjF : (forestGraph F).Adj u v := by
    have := p.1.edges_subset_edgeSet he'_in
    rw [he'_eq'] at this
    exact this
  obtain ⟨e, heF, hEq⟩ := hadjF
  have heq : (⟨s(u, v), huv⟩ : T.edgeSet) = e := Subtype.ext hEq.symm
  exact hnot (heq ▸ heF)

/-- For any subforest `F ⊆ T.edgeSet`, two darts are in the same cycle of `forestEdgeSwap F * ρ`
if and only if their base vertices are reachable in `forestGraph F`. -/
private lemma sameCycle_forestEdgeSwap_mul_iff [Finite V] {H T : SimpleGraph V}
    (hT : T.IsTree) (hTH : T ≤ H) {ρ : Perm H.Dart}
    (hρ_fst : ∀ d : H.Dart, (ρ d).fst = d.fst)
    (hρ_cyc : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂)
    (F : Finset T.edgeSet) :
    ∀ x y : H.Dart, (forestEdgeSwap (H := H) F * ρ).SameCycle x y ↔
      (forestGraph F).Reachable x.fst y.fst := by
  classical
  have : Finite H.Dart := Finite.of_injective Dart.toProd (fun _ _ h ↦ Dart.ext _ _ h)
  induction F using Finset.induction_on with
  | empty =>
    intro x y
    rw [forestEdgeSwap_empty, one_mul]
    constructor
    · rintro ⟨k, rfl⟩
      have hfst : ∀ (n : ℤ) (d : H.Dart), ((ρ ^ n) d).fst = d.fst := by
        intro n
        induction n with
        | zero => intro d; simp
        | succ m ih =>
          intro d
          rw [zpow_add_one, Perm.mul_apply, ih, hρ_fst]
        | pred m ih =>
          intro d
          have hinv : (ρ⁻¹ d).fst = d.fst := by
            have := hρ_fst (ρ⁻¹ d); simpa using this.symm
          rw [zpow_sub_one, Perm.mul_apply, ih, hinv]
      rw [hfst k x]
    · intro hr
      rcases hr with ⟨w⟩
      have heq : ∀ a b : V, (forestGraph (T := T) ∅).Walk a b → a = b := by
        intro a b p
        cases p with
        | nil => rfl
        | cons h _ => exact absurd h (by rintro ⟨_, hF, _⟩; exact Finset.notMem_empty _ hF)
      exact hρ_cyc x y (heq _ _ w)
  | @insert e₀ F he₀ ih =>
    rcases e₀ with ⟨e₀', he₀'⟩
    induction e₀' using Sym2.ind with
    | _ u v =>
      let d₀ : H.Dart := ⟨(u, v), hTH he₀'⟩
      have hd₀ : d₀.edge = (⟨s(u, v), he₀'⟩ : T.edgeSet).1 := rfl
      have hswap : forestEdgeSwap (H := H) (insert ⟨s(u, v), he₀'⟩ F) * ρ =
          Equiv.swap d₀ d₀.symm * (forestEdgeSwap (H := H) F * ρ) := by
        rw [forestEdgeSwap_insert F he₀ hd₀, mul_assoc]
      have hnot_sc : ¬ (forestEdgeSwap (H := H) F * ρ).SameCycle d₀ d₀.symm := by
        rw [ih d₀ d₀.symm]
        exact forestEdgeSwap_not_reachable_of_not_mem hT F he₀' he₀
      have hsc_d0 : (Equiv.swap d₀ d₀.symm * (forestEdgeSwap (H := H) F * ρ)).SameCycle
          d₀ d₀.symm :=
        sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
          ((forestEdgeSwap (H := H) F * ρ).injective.mem_periodicPts d₀.symm) hnot_sc
      have hle_ins : forestGraph F ≤ forestGraph (insert ⟨s(u, v), he₀'⟩ F) := by
        intro a b ⟨e, heF, hEq⟩; exact ⟨e, Finset.mem_insert_of_mem heF, hEq⟩
      have hadj_uv : (forestGraph (insert ⟨s(u, v), he₀'⟩ F)).Adj u v :=
        ⟨⟨s(u, v), he₀'⟩, Finset.mem_insert_self _ _, rfl⟩
      intro x y
      rw [hswap]
      constructor
      · intro hsc
        rcases hsc.sameCycle_or_of_swap_mul with hxy | ⟨hx, hy⟩
        · exact ((ih x y).mp hxy).mono hle_ins
        · have hx' : (forestGraph (insert ⟨s(u, v), he₀'⟩ F)).Reachable x.fst u := by
            rcases hx with hxu | hxv
            · exact ((ih x d₀).mp hxu).mono hle_ins
            · exact (((ih x d₀.symm).mp hxv).mono hle_ins).trans hadj_uv.symm.reachable
          have hy' : (forestGraph (insert ⟨s(u, v), he₀'⟩ F)).Reachable u y.fst := by
            rcases hy with hyu | hyv
            · exact (((ih y d₀).mp hyu).mono hle_ins).symm
            · exact hadj_uv.reachable.trans ((((ih y d₀.symm).mp hyv).mono hle_ins).symm)
          exact hx'.trans hy'
      · rintro ⟨w⟩
        have hstep : ∀ {a b : V} (hab : (forestGraph (insert ⟨s(u, v), he₀'⟩ F)).Adj a b)
            (da db : H.Dart), da.fst = a → db.fst = b →
            (Equiv.swap d₀ d₀.symm * (forestEdgeSwap (H := H) F * ρ)).SameCycle da db := by
          intro a b ⟨e, he_in, hEq⟩ da db hda hdb
          rcases Finset.mem_insert.mp he_in with rfl | heF
          · change s(u, v) = s(a, b) at hEq
            rcases Sym2.eq_iff.mp hEq.symm with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
            · have h1 : (forestEdgeSwap (H := H) F * ρ).SameCycle da d₀ :=
                (ih da d₀).mpr (by rw [hda, ha_eq])
              have h2 : (forestEdgeSwap (H := H) F * ρ).SameCycle d₀.symm db :=
                (ih d₀.symm db).mpr (by rw [hdb, hb_eq]; rfl)
              exact (hsc_d0.swap_mul_of_sameCycle h1).trans
                (hsc_d0.trans (hsc_d0.swap_mul_of_sameCycle h2))
            · have h1 : (forestEdgeSwap (H := H) F * ρ).SameCycle da d₀.symm :=
                (ih da d₀.symm).mpr (by rw [hda, ha_eq]; rfl)
              have h2 : (forestEdgeSwap (H := H) F * ρ).SameCycle d₀ db :=
                (ih d₀ db).mpr (by rw [hdb, hb_eq])
              exact (hsc_d0.swap_mul_of_sameCycle h1).trans
                (hsc_d0.symm.trans (hsc_d0.swap_mul_of_sameCycle h2))
          · have hF : (forestGraph F).Adj a b := ⟨e, heF, hEq⟩
            have h1 : (forestEdgeSwap (H := H) F * ρ).SameCycle da db :=
              (ih da db).mpr (by rw [hda, hdb]; exact hF.reachable)
            exact hsc_d0.swap_mul_of_sameCycle h1
        have hwalk : ∀ {a b : V} (p : (forestGraph (insert ⟨s(u, v), he₀'⟩ F)).Walk a b)
            (da db : H.Dart), da.fst = a → db.fst = b →
            (Equiv.swap d₀ d₀.symm * (forestEdgeSwap (H := H) F * ρ)).SameCycle da db := by
          intro a b p
          induction p with
          | nil =>
            intro da db hda hdb
            have h1 : (forestEdgeSwap (H := H) F * ρ).SameCycle da db :=
              (ih da db).mpr (by rw [hda, hdb])
            exact hsc_d0.swap_mul_of_sameCycle h1
          | @cons a c b hac q ihq =>
            intro da db hda hdb
            have hadjH : H.Adj a c := by
              rcases hac with ⟨⟨e, he⟩, _, hEq⟩
              change e = s(a, c) at hEq
              rw [hEq] at he
              exact hTH he
            let dc : H.Dart := ⟨(c, a), hadjH.symm⟩
            exact (hstep hac da dc hda rfl).trans (ihq dc db rfl hdb)
        exact hwalk w x y rfl rfl

private lemma spanningTreeContraction_cast {β : Type*} {ρ₁ ρ₂ α₁ α₂ : Perm β}
    (h1 : ρ₁ = ρ₂) (h2 : α₁ = α₂) (c : SpanningTreeContraction ρ₁ α₁) :
    ∃ c' : SpanningTreeContraction ρ₂ α₂, c'.rotation = c.rotation ∧ c'.matching = c.matching := by
  subst h1; subst h2; exact ⟨c, rfl, rfl⟩

/-- Exact **spanning-tree contraction** along a chosen spanning tree `T ≤ H` of a connected simple
graph `H` equipped with a vertex-cyclic rotation `ρ : Perm H.Dart`. Its contracted single-vertex
rotation is `treeEdgeSwap H T hTH * ρ` and its chord matching is `treeEdgeSwap H T hTH * dartRev H`
(fixing all tree darts and pairing every cotree edge). -/
theorem exists_spanningTreeContraction_of_tree [Finite V] {H T : SimpleGraph V}
    (hT : T.IsTree) (hTH : T ≤ H) [Nonempty H.Dart] {ρ : Perm H.Dart}
    (hρ_fst : ∀ d : H.Dart, (ρ d).fst = d.fst)
    (hρ_cyc : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    ∃ c : SpanningTreeContraction ρ (dartRev H),
      c.rotation = treeEdgeSwap H T hTH * ρ ∧
      c.matching = treeEdgeSwap H T hTH * dartRev H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype H.Dart := Fintype.ofFinite H.Dart
  have : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  have hinv_F : ∀ F : Finset T.edgeSet,
      Function.Involutive (forestEdgeSwap (H := H) F * dartRev H) := fun F d ↦ by
    simp only [Perm.mul_apply, dartRev_apply, forestEdgeSwap, Equiv.coe_fn_mk]
    by_cases h : ∃ e ∈ F, e.1 = d.edge
    · have hs : ∃ e ∈ F, e.1 = d.symm.edge := by simpa [Dart.edge_symm] using h
      simp only [hs, ↓reduceIte, Dart.symm_symm]
    · have hs : ¬ ∃ e ∈ F, e.1 = d.symm.edge := by simpa [Dart.edge_symm] using h
      simp only [hs, h, ↓reduceIte, Dart.symm_symm]
  have build : ∀ k : ℕ, ∀ F : Finset T.edgeSet, (Finset.univ \ F).card = k →
      ∃ c : SpanningTreeContraction (forestEdgeSwap (H := H) F * ρ)
          (forestEdgeSwap (H := H) F * dartRev H),
        c.rotation = treeEdgeSwap H T hTH * ρ ∧
        c.matching = treeEdgeSwap H T hTH * dartRev H := by
    intro k
    induction k with
    | zero =>
      intro F hF
      have hFuniv : F = Finset.univ := by
        ext e
        simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have hmem : e ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        have hpos : 0 < (Finset.univ \ F).card := Finset.card_pos.mpr ⟨e, hmem⟩
        omega
      subst hFuniv
      have horb : orbitCount (forestEdgeSwap (H := H) (T := T) Finset.univ * ρ) = 1 := by
        refine orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
        rw [sameCycle_forestEdgeSwap_mul_iff hT hTH hρ_fst hρ_cyc]
        have hreach : T.Reachable x.fst y.fst := hT.connected x.fst y.fst
        refine hreach.mono ?_
        intro a b hab
        exact ⟨⟨s(a, b), hab⟩, Finset.mem_univ _, rfl⟩
      refine ⟨SpanningTreeContraction.ofOrbitCountEqOne (hinv_F Finset.univ) horb, ?_, ?_⟩
      · rw [SpanningTreeContraction.ofOrbitCountEqOne_rotation, forestEdgeSwap_univ hTH]
      · rw [SpanningTreeContraction.ofOrbitCountEqOne_matching, forestEdgeSwap_univ hTH]
    | succ k ih =>
      intro F hF
      have hne : (Finset.univ \ F).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀_diff⟩ := hne
      have he₀ : e₀ ∉ F := (Finset.mem_sdiff.mp he₀_diff).2
      have hcard' : (Finset.univ \ insert e₀ F).card = k := by
        have hsub : Finset.univ \ insert e₀ F = (Finset.univ \ F).erase e₀ := by
          ext x; simp
        rw [hsub, Finset.card_erase_of_mem he₀_diff, hF]
        omega
      obtain ⟨c', hc'_rot, hc'_mat⟩ := ih (insert e₀ F) hcard'
      rcases e₀ with ⟨e₀', he₀'⟩
      induction e₀' using Sym2.ind with
      | _ u v =>
        have huv_T : T.Adj u v := he₀'
        let d₀ : H.Dart := ⟨(u, v), hTH huv_T⟩
        have hd₀ : d₀.edge = (⟨s(u, v), he₀'⟩ : T.edgeSet).1 := rfl
        have hd₀_mat : (forestEdgeSwap (H := H) F * dartRev H) d₀ = d₀.symm := by
          have hnotF : ¬ ∃ e ∈ F, e.1 = d₀.symm.edge := by
            rintro ⟨e, heF, hEq⟩
            rw [Dart.edge_symm, hd₀] at hEq
            have heq : (⟨s(u, v), he₀'⟩ : T.edgeSet) = e := Subtype.ext hEq.symm
            exact he₀ (heq ▸ heF)
          simp only [Perm.mul_apply, dartRev_apply, forestEdgeSwap, Equiv.coe_fn_mk, hnotF,
            ↓reduceIte]
        have hnot_sc : ¬ (forestEdgeSwap (H := H) F * ρ).SameCycle d₀
            ((forestEdgeSwap (H := H) F * dartRev H) d₀) := by
          rw [hd₀_mat, sameCycle_forestEdgeSwap_mul_iff hT hTH hρ_fst hρ_cyc]
          exact forestEdgeSwap_not_reachable_of_not_mem hT F huv_T he₀
        have hrot_eq : Equiv.swap d₀ ((forestEdgeSwap (H := H) F * dartRev H) d₀) *
            (forestEdgeSwap (H := H) F * ρ) =
            forestEdgeSwap (H := H) (insert ⟨s(u, v), he₀'⟩ F) * ρ := by
          rw [hd₀_mat, forestEdgeSwap_insert F he₀ hd₀, mul_assoc]
        have hmat_eq : Equiv.swap d₀ ((forestEdgeSwap (H := H) F * dartRev H) d₀) *
            (forestEdgeSwap (H := H) F * dartRev H) =
            forestEdgeSwap (H := H) (insert ⟨s(u, v), he₀'⟩ F) * dartRev H := by
          rw [hd₀_mat, forestEdgeSwap_insert F he₀ hd₀, mul_assoc]
        obtain ⟨c_cast, hcast_rot, hcast_mat⟩ :=
          spanningTreeContraction_cast hrot_eq.symm hmat_eq.symm c'
        refine ⟨SpanningTreeContraction.ofContractEdge (hinv_F F) hnot_sc c_cast, ?_, ?_⟩
        · rw [SpanningTreeContraction.ofContractEdge_rotation, hcast_rot, hc'_rot]
        · rw [SpanningTreeContraction.ofContractEdge_matching, hcast_mat, hc'_mat]
  obtain ⟨c0, hrot0, hmat0⟩ := build (Finset.univ : Finset T.edgeSet).card ∅ (by simp)
  have h1 : forestEdgeSwap (H := H) (T := T) ∅ * ρ = ρ := by rw [forestEdgeSwap_empty, one_mul]
  have h2 : forestEdgeSwap (H := H) (T := T) ∅ * dartRev H = dartRev H := by
    rw [forestEdgeSwap_empty, one_mul]
  obtain ⟨c, hc_rot, hc_mat⟩ := spanningTreeContraction_cast h1 h2 c0
  exact ⟨c, hc_rot.trans hrot0, hc_mat.trans hmat0⟩

/-- **Contiguous Subtree-Interval Theorem**: numbering the single Euler-tour cycle
`τ = treeEdgeSwap H T hTH * ρ` starting at a root dart `d₀` (`d₀.fst = r`) sends every non-root
subtree dart set `{d | hT.IsAncestor r v d.fst}` bijectively to a closed interval
`[e d_in, e d_out] ⊆ Fin |H.Dart|` with `0 < e d_in ≤ e d_out`. -/
theorem exists_tourEquiv_of_treeContraction [Fintype V] {H T : SimpleGraph V}
    [DecidableRel H.Adj] (hT : T.IsTree) (hTH : T ≤ H) {r : V} (d₀ : H.Dart) (hd₀ : d₀.fst = r)
    {ρ : Perm H.Dart} (hρ_fst : ∀ d : H.Dart, (ρ d).fst = d.fst)
    (hρ_cyc : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    let τ := treeEdgeSwap H T hTH * ρ
    ∃ e : H.Dart ≃ Fin (Fintype.card H.Dart),
      (e d₀).1 = 0 ∧
      e.permCongr τ = finRotate (Fintype.card H.Dart) ∧
      ∀ (v : V) (hv : v ≠ r),
        let d_in : H.Dart := ⟨(v, hT.treeParent r v), hTH (hT.adj_treeParent hv).symm⟩
        let d_out : H.Dart := ρ⁻¹ d_in
        0 < (e d_in).1 ∧ (e d_in).1 ≤ (e d_out).1 ∧
        ∀ d : H.Dart, hT.IsAncestor r v d.fst ↔
          (e d_in).1 ≤ (e d).1 ∧ (e d).1 ≤ (e d_out).1 := by
  classical
  intro τ
  have : Nonempty H.Dart := ⟨d₀⟩
  obtain ⟨c, hc_rot, _⟩ := exists_spanningTreeContraction_of_tree hT hTH hρ_fst hρ_cyc
  have horb : orbitCount τ = 1 := by dsimp only [τ]; rw [← hc_rot]; exact c.orbitCount_rotation
  set N := Fintype.card H.Dart
  obtain ⟨e', he'⟩ := exists_equiv_permCongr_eq_finRotate horb
  have hNpos : 0 < N := Fintype.card_pos
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let shift : Perm (Fin N) := (finRotate N) ^ (-(e' d₀).1 : ℤ)
  let e : H.Dart ≃ Fin N := e'.trans shift
  have he_rot : e.permCongr τ = finRotate N := by
    change shift.permCongr (e'.permCongr τ) = finRotate N
    rw [he']
    refine Equiv.ext fun x ↦ ?_
    simp only [Equiv.permCongr_apply, shift, ← Perm.mul_apply]
    change (finRotate N ^ (-(e' d₀).1 : ℤ) *
        (finRotate N * (finRotate N ^ (-(e' d₀).1 : ℤ))⁻¹)) x = finRotate N x
    have hcomm : finRotate N * (finRotate N ^ (-(e' d₀).1 : ℤ))⁻¹ =
        (finRotate N ^ (-(e' d₀).1 : ℤ))⁻¹ * finRotate N := by
      rw [← zpow_neg, ← zpow_one_add, ← zpow_add_one, add_comm]
    rw [hcomm, ← mul_assoc, mul_inv_cancel, one_mul]
  have hfinRotate_val_gen : ∀ (n : ℕ), 0 < n → ∀ x : Fin n, (finRotate n x).1 = (x.1 + 1) % n := by
    intro n hn x
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp
      | succ m =>
        rw [finRotate_apply]
        change (x + 1).1 = (x.1 + 1) % (m + 2)
        rw [Fin.val_add, Fin.val_one', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hfinRotate_val : ∀ x : Fin N, (finRotate N x).1 = (x.1 + 1) % N :=
    hfinRotate_val_gen N hNpos
  have hfinRotate_zpow_zero : ∀ k : ℕ, ((finRotate N) ^ (k : ℤ)) (0 : Fin N) =
      ⟨k % N, Nat.mod_lt _ hNpos⟩ := by
    intro k
    induction k with
    | zero => apply Fin.ext; simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Perm.mul_apply, ih]
      apply Fin.ext
      rw [hfinRotate_val]
      change (k % N + 1) % N = (k + 1) % N
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have he_d0 : e d₀ = 0 := by
    change ((finRotate N) ^ (-(e' d₀).1 : ℤ)) (e' d₀) = 0
    have h1 : e' d₀ = ((finRotate N) ^ ((e' d₀).1 : ℤ)) (0 : Fin N) := by
      rw [hfinRotate_zpow_zero (e' d₀).1]
      exact Fin.ext (Nat.mod_eq_of_lt (e' d₀).2).symm
    conv_lhs => arg 2; rw [h1]
    rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
  have he_step : ∀ d : H.Dart, e (τ d) = finRotate N (e d) := fun d ↦ by
    have h := Equiv.Perm.congr_fun he_rot (e d)
    simpa [Equiv.permCongr_apply] using h
  have he_step_symm : ∀ k : ℕ, (hk : k + 1 < N) →
      e.symm ⟨k + 1, hk⟩ = τ (e.symm ⟨k, by omega⟩) := fun k hk ↦ by
    apply e.injective
    rw [Equiv.apply_symm_apply, he_step, Equiv.apply_symm_apply]
    apply Fin.ext
    rw [hfinRotate_val]
    exact (Nat.mod_eq_of_lt hk).symm
  refine ⟨e, congrArg Fin.val he_d0, he_rot, fun v hv ↦ ?_⟩
  dsimp only
  set d_in : H.Dart := ⟨(v, hT.treeParent r v), hTH (hT.adj_treeParent hv).symm⟩
  set d_out : H.Dart := ρ⁻¹ d_in
  let S : Set H.Dart := {d | hT.IsAncestor r v d.fst}
  have hd0_not : d₀ ∉ S := by
    intro hmem
    change hT.IsAncestor r v d₀.fst at hmem
    rw [hd₀] at hmem
    exact hv (hT.isAncestor_root_iff.mp hmem)
  have hdin_mem : d_in ∈ S := hT.isAncestor_refl r v
  have hdout_mem : d_out ∈ S := by
    change hT.IsAncestor r v (ρ⁻¹ d_in).fst
    have hfst : (ρ⁻¹ d_in).fst = d_in.fst := by
      have := hρ_fst (ρ⁻¹ d_in); simpa using this.symm
    rw [hfst]; exact hT.isAncestor_refl r v
  -- Transition property (1): from inside `S`, `τ` exits `S` iff `d = d_out`.
  have hstep_in : ∀ d ∈ S, (τ d ∈ S ↔ d ≠ d_out) := by
    intro d hdS
    by_cases hdo : d = d_out
    · subst hdo
      have hτ : τ d_out = d_in.symm := by
        dsimp only [τ, d_out]
        rw [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply,
          treeEdgeSwap_apply_of_adj hTH (hT.adj_treeParent hv).symm]
      refine iff_of_false ?_ (not_not.mpr rfl)
      rw [hτ]
      exact hT.notMem_sector_of_isChild (hT.isChild_treeParent hv)
    · refine iff_of_true ?_ hdo
      have hne_in : ρ d ≠ d_in := fun h ↦
        hdo (by change d = ρ⁻¹ d_in; rw [← h, Perm.inv_def, Equiv.symm_apply_apply])
      have hρd_S : hT.IsAncestor r v (ρ d).fst := by rw [hρ_fst]; exact hdS
      dsimp only [τ]
      rw [Perm.mul_apply]
      by_cases hadj : T.Adj (ρ d).fst (ρ d).snd
      · rw [treeEdgeSwap_apply_of_adj hTH hadj]
        change hT.IsAncestor r v (ρ d).snd
        rcases hT.adj_iff_isChild_or_isChild.mp hadj with hc | hc
        · exact hT.isAncestor_trans hρd_S hc.isAncestor
        · have hpar : hT.treeParent r (ρ d).fst = (ρ d).snd :=
            hT.isAncestor_treeParent_of_isChild hc
          by_cases hfv : (ρ d).fst = v
          · exfalso
            apply hne_in
            apply Dart.ext; apply Prod.ext
            · exact hfv
            · rw [← hpar, hfv]
          · have hfr : (ρ d).fst ≠ r := fun hr ↦ hv (hT.isAncestor_root_iff.mp (hr ▸ hρd_S))
            have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hfr).mp hρd_S
            rw [hpar] at hanc
            exact hanc.resolve_left (Ne.symm hfv)
      · rw [treeEdgeSwap_apply_of_not_adj hTH hadj]
        exact hρd_S
  -- Transition property (2): from outside `S`, `τ` enters `S` only at `d_in`.
  have hstep_out : ∀ d ∉ S, τ d ∈ S → τ d = d_in := by
    intro d hdS hτS
    have hρd_not : ¬ hT.IsAncestor r v (ρ d).fst := by rw [hρ_fst]; exact hdS
    dsimp only [τ] at hτS ⊢
    rw [Perm.mul_apply] at hτS ⊢
    by_cases hadj : T.Adj (ρ d).fst (ρ d).snd
    · rw [treeEdgeSwap_apply_of_adj hTH hadj] at hτS ⊢
      change hT.IsAncestor r v (ρ d).snd at hτS
      rcases hT.adj_iff_isChild_or_isChild.mp hadj with hc | hc
      · have hpar : hT.treeParent r (ρ d).snd = (ρ d).fst :=
          hT.isAncestor_treeParent_of_isChild hc
        have hsnd_v : (ρ d).snd = v := by
          by_contra hne
          have hsr : (ρ d).snd ≠ r := fun hr ↦ hv (hT.isAncestor_root_iff.mp (hr ▸ hτS))
          have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hsr).mp hτS
          rw [hpar] at hanc
          exact hρd_not (hanc.resolve_left (Ne.symm hne))
        apply Dart.ext; apply Prod.ext
        · exact hsnd_v
        · change (ρ d).fst = hT.treeParent r v
          rw [← hpar, hsnd_v]
      · exact (hρd_not (hT.isAncestor_trans hτS hc.isAncestor)).elim
    · rw [treeEdgeSwap_apply_of_not_adj hTH hadj] at hτS
      exact (hρd_not hτS).elim
  -- Induction 1: for all `k < (e d_in).1`, `e.symm ⟨k, _⟩ ∉ S`.
  have hbefore : ∀ k : ℕ, (hk : k < (e d_in).1) → e.symm ⟨k, lt_trans hk (e d_in).2⟩ ∉ S := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : e.symm ⟨0, hNpos⟩ = d₀ := by
        apply e.injective; rw [Equiv.apply_symm_apply, he_d0]; rfl
      rw [h0]; exact hd0_not
    | succ k ih =>
      intro hk hmem
      have hk_prev : k < (e d_in).1 := by omega
      have hprev_not := ih hk_prev
      have hstep : e.symm ⟨k + 1, lt_trans hk (e d_in).2⟩ =
          τ (e.symm ⟨k, lt_trans hk_prev (e d_in).2⟩) := he_step_symm k (lt_trans hk (e d_in).2)
      rw [hstep] at hmem
      have heq := hstep_out _ hprev_not hmem
      rw [← hstep] at heq
      have hval := congrArg (fun x : H.Dart ↦ (e x).1) heq
      rw [Equiv.apply_symm_apply] at hval
      dsimp at hval; omega
  have hdin_pos : 0 < (e d_in).1 := by
    by_contra h0
    have heq : e d_in = 0 := Fin.ext (by change (e d_in).1 = 0; omega)
    have : d_in = d₀ := e.injective (heq.trans he_d0.symm)
    exact hd0_not (this ▸ hdin_mem)
  have hle_in_out : (e d_in).1 ≤ (e d_out).1 := by
    by_contra hlt
    have hlt' : (e d_out).1 < (e d_in).1 := by omega
    have hnot := hbefore (e d_out).1 hlt'
    have heq : e.symm ⟨(e d_out).1, lt_trans hlt' (e d_in).2⟩ = d_out := by
      apply e.injective; rw [Equiv.apply_symm_apply]
    rw [heq] at hnot
    exact hnot hdout_mem
  -- Induction 2: for all `(e d_in).1 ≤ k ≤ (e d_out).1`, `e.symm ⟨k, _⟩ ∈ S`.
  have hinside : ∀ j : ℕ, (hj : (e d_in).1 + j ≤ (e d_out).1) →
      e.symm ⟨(e d_in).1 + j, lt_of_le_of_lt hj (e d_out).2⟩ ∈ S := by
    intro j
    induction j with
    | zero =>
      intro _
      have heq : e.symm ⟨(e d_in).1 + 0, lt_of_le_of_lt (by omega) (e d_out).2⟩ = d_in := by
        apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp)
      rw [heq]; exact hdin_mem
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep : e.symm ⟨(e d_in).1 + (j + 1), lt_of_le_of_lt hj (e d_out).2⟩ =
          τ (e.symm ⟨(e d_in).1 + j, by omega⟩) :=
        he_step_symm ((e d_in).1 + j) (lt_of_le_of_lt hj (e d_out).2)
      rw [hstep, hstep_in _ hprev]
      intro heq
      have hval := congrArg (fun x : H.Dart ↦ (e x).1) heq
      rw [Equiv.apply_symm_apply] at hval
      dsimp at hval; omega
  -- Induction 3: for all `(e d_out).1 < k < N`, `e.symm ⟨k, _⟩ ∉ S`.
  have hafter : ∀ j : ℕ, (hj : (e d_out).1 + 1 + j < N) →
      e.symm ⟨(e d_out).1 + 1 + j, hj⟩ ∉ S := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hstep : e.symm ⟨(e d_out).1 + 1 + 0, hj⟩ = τ d_out := by
        have h1 := he_step_symm (e d_out).1 hj
        have h2 : e.symm ⟨(e d_out).1, by omega⟩ = d_out := by
          apply e.injective; rw [Equiv.apply_symm_apply]
        simpa [h2] using h1
      rw [hstep, hstep_in d_out hdout_mem]
      exact not_not.mpr rfl
    | succ j ih =>
      intro hj hmem
      have hprev_not := ih (by omega)
      have hstep : e.symm ⟨(e d_out).1 + 1 + (j + 1), hj⟩ =
          τ (e.symm ⟨(e d_out).1 + 1 + j, by omega⟩) :=
        he_step_symm ((e d_out).1 + 1 + j) hj
      rw [hstep] at hmem
      have heq := hstep_out _ hprev_not hmem
      rw [← hstep] at heq
      have hval := congrArg (fun x : H.Dart ↦ (e x).1) heq
      rw [Equiv.apply_symm_apply] at hval
      dsimp at hval; omega
  refine ⟨hdin_pos, hle_in_out, fun d ↦ ?_⟩
  constructor
  · intro hdS
    constructor
    · by_contra hlt
      have hnot := hbefore (e d).1 (by omega)
      have heq : e.symm ⟨(e d).1, lt_trans (by omega) (e d_in).2⟩ = d := by
        apply e.injective; rw [Equiv.apply_symm_apply]
      rw [heq] at hnot
      exact hnot hdS
    · by_contra hgt
      have hj : (e d_out).1 + 1 + ((e d).1 - (e d_out).1 - 1) < N := by
        have := (e d).2; omega
      have hnot := hafter ((e d).1 - (e d_out).1 - 1) hj
      have heq : e.symm ⟨(e d_out).1 + 1 + ((e d).1 - (e d_out).1 - 1), hj⟩ = d := by
        apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp; omega)
      rw [heq] at hnot
      exact hnot hdS
  · rintro ⟨hle1, hle2⟩
    have hj : (e d_in).1 + ((e d).1 - (e d_in).1) ≤ (e d_out).1 := by omega
    have hmem := hinside ((e d).1 - (e d_in).1) hj
    have heq : e.symm ⟨(e d_in).1 + ((e d).1 - (e d_in).1), lt_of_le_of_lt hj (e d_out).2⟩ = d := by
      apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp; omega)
    exact heq ▸ hmem

end TreeContraction

/-! ### 4. Necessity of de Fraysseix–Rosenstiehl's Planarity Criterion -/

section LeftRightNecessity

variable {V : Type*}

/-- **de Fraysseix–Rosenstiehl Theorem (Necessity)** (`main.tex:573–576`):
every finite topologically planar graph `H` equipped with a Trémaux tree `(T, r)` admits a valid
Left-Right `2`-coloring of its cotree edges. -/
theorem exists_lrColoring_of_isTopologicallyPlanar [Finite V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (hplan : H.IsTopologicallyPlanar) :
    ∃ col : H.edgeSet → Bool, IsValidLRColoring hTr col := by
  classical
  cases nonempty_fintype V
  have hT : T.IsTree := hTr.isTree
  have hTH : T ≤ H := hTr.le
  have hconn : H.Connected := hT.connected.mono hTH
  -- Small graphs (`|V| < 3`) have no cotree edges, so any coloring is vacuously valid.
  by_cases hV3 : Nat.card V < 3
  · refine ⟨fun _ ↦ false, (isValidLRColoring_iff hTr _).mpr ⟨fun α _ h ↦ ?_, fun α _ h ↦ ?_⟩⟩
    · exfalso
      have hcardF : Fintype.card V < 3 := by rwa [← Nat.card_eq_fintype_card]
      have hcot : α.1 ∉ T.edgeSet := ((isTAlike_iff hTr).mp h).1
      have hlt := tremauxSrc_lt_tgt hTr α
      have hnotT : ¬ T.Adj (tremauxSrc hTr α) (tremauxTgt hTr α) :=
        (isCotreeEdge_iff hTr α).mp hcot
      obtain ⟨c, ⟨hc, hct⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hlt.isAncestor, hlt.ne.symm⟩
      have hne1 : tremauxSrc hTr α ≠ c := hc.ne
      have hne2 : tremauxSrc hTr α ≠ tremauxTgt hTr α := hlt.ne
      have hne3 : c ≠ tremauxTgt hTr α := fun heq ↦ hnotT (heq ▸ hc.adj)
      have h3 : 3 ≤ Fintype.card V := by
        have hsub : ({tremauxSrc hTr α, c, tremauxTgt hTr α} : Finset V).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        have hc3 : ({tremauxSrc hTr α, c, tremauxTgt hTr α} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        omega
      omega
    · exfalso
      have hcardF : Fintype.card V < 3 := by rwa [← Nat.card_eq_fintype_card]
      have hcot : α.1 ∉ T.edgeSet := by
        rcases (isTOpposite_iff hTr).mp h with h | h
        · exact ((isTOppositeP2_iff hTr).mp h).1
        · exact ((isTOppositeP3_iff hTr).mp h).1
      have hlt := tremauxSrc_lt_tgt hTr α
      have hnotT : ¬ T.Adj (tremauxSrc hTr α) (tremauxTgt hTr α) :=
        (isCotreeEdge_iff hTr α).mp hcot
      obtain ⟨c, ⟨hc, _⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hlt.isAncestor, hlt.ne.symm⟩
      have hne1 : tremauxSrc hTr α ≠ c := hc.ne
      have hne2 : tremauxSrc hTr α ≠ tremauxTgt hTr α := hlt.ne
      have hne3 : c ≠ tremauxTgt hTr α := fun heq ↦ hnotT (heq ▸ hc.adj)
      have h3 : 3 ≤ Fintype.card V := by
        have hsub : ({tremauxSrc hTr α, c, tremauxTgt hTr α} : Finset V).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        have hc3 : ({tremauxSrc hTr α, c, tremauxTgt hTr α} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        omega
      omega
  push Not at hV3
  -- Extract a genus-zero `PlanarRotation H` and contract the Trémaux tree `T`.
  obtain ⟨P⟩ := exists_planarRotation_of_connected_isTopologicallyPlanar hconn hplan hV3
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := by
    intro v
    have hcardF : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨w, hvw⟩ : ∃ w : V, w ≠ v := by
      by_contra hall; push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hall a).trans (hall b).symm
      omega
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hvw rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨w₀, hw₀⟩ := hnoiso r
  let d₀ : H.Dart := ⟨(r, w₀), hw₀⟩
  have : Nonempty H.Dart := ⟨d₀⟩
  obtain ⟨c, hc_rot, hc_mat⟩ :=
    exists_spanningTreeContraction_of_tree hT hTH P.fst_rot P.sameCycle_of_fst_eq
  set N := Fintype.card H.Dart
  obtain ⟨e, _, he_rot, hsub_int⟩ :=
    exists_tourEquiv_of_treeContraction hT hTH d₀ rfl P.fst_rot P.sameCycle_of_fst_eq
  -- By `TauCeti.SpanningTreeContraction.isNoncrossingMatching_permCongr_matching_iff`, the cotree
  -- chords form a noncrossing matching on `Fin N`!
  have hnc : (e.permCongr c.matching).IsNoncrossingMatching := by
    rw [c.isNoncrossingMatching_permCongr_matching_iff e (by rw [hc_rot]; exact he_rot)]
    have heul := P.euler_eq_two
    rw [Nat.card_eq_fintype_card] at heul
    omega
  have hinv_m : Function.Involutive (e.permCongr c.matching) := fun x ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [c.involutive_matching, Equiv.apply_symm_apply]
  -- Convenience accessors for the Euler-tour positions of bottom and top darts of any edge.
  let botDart (f : H.edgeSet) : H.Dart :=
    ⟨(tremauxSrc hTr f, tremauxTgt hTr f), tremauxSrc_adj_tgt hTr f⟩
  let topDart (f : H.edgeSet) : H.Dart := (botDart f).symm
  let botPos (f : H.edgeSet) : Fin N := e (botDart f)
  let topPos (f : H.edgeSet) : Fin N := e (topDart f)
  have hmatch_cotree : ∀ f : H.edgeSet, f.1 ∉ T.edgeSet →
      (e.permCongr c.matching) (botPos f) = topPos f := fun f hf ↦ by
    have hnotT : ¬ T.Adj (botDart f).fst (botDart f).snd := (isCotreeEdge_iff hTr f).mp hf
    have hnotTs : ¬ T.Adj (topDart f).fst (topDart f).snd := fun h ↦ hnotT h.symm
    change e (c.matching (e.symm (e (botDart f)))) = e (topDart f)
    rw [Equiv.symm_apply_apply, hc_mat, Perm.mul_apply, dartRev_apply,
      treeEdgeSwap_apply_of_not_adj hTH hnotTs]
  have hmatch_cotree_top : ∀ f : H.edgeSet, f.1 ∉ T.edgeSet →
      (e.permCongr c.matching) (topPos f) = botPos f := fun f hf ↦ by
    rw [← hmatch_cotree f hf, hinv_m]
  -- Interval bounds `L v, R v : ℕ` for every `v ≠ r`.
  let L (v : V) (hv : v ≠ r) : ℕ :=
    (e ⟨(v, hT.treeParent r v), hTH (hT.adj_treeParent hv).symm⟩).1
  let R (v : V) (hv : v ≠ r) : ℕ :=
    (e (P.rot⁻¹ ⟨(v, hT.treeParent r v), hTH (hT.adj_treeParent hv).symm⟩)).1
  have hmem_I : ∀ (v : V) (hv : v ≠ r) (d : H.Dart),
      hT.IsAncestor r v d.fst ↔ L v hv ≤ (e d).1 ∧ (e d).1 ≤ R v hv :=
    fun v hv d ↦ (hsub_int v hv).2.2 d
  have hdisj_I : ∀ {v₁ v₂ : V} (hv₁ : v₁ ≠ r) (hv₂ : v₂ ≠ r),
      Disjoint (hT.sector r v₁) (hT.sector r v₂) →
      R v₁ hv₁ < L v₂ hv₂ ∨ R v₂ hv₂ < L v₁ hv₁ := by
    intro v₁ v₂ hv₁ hv₂ hdisj
    have hle1 : L v₁ hv₁ ≤ R v₁ hv₁ := (hsub_int v₁ hv₁).2.1
    have hle2 : L v₂ hv₂ ≤ R v₂ hv₂ := (hsub_int v₂ hv₂).2.1
    by_contra hnot
    push Not at hnot
    -- Otherwise the intervals `[L v₁, R v₁]` and `[L v₂, R v₂]` overlap at `max (L v₁) (L v₂)`.
    let k := max (L v₁ hv₁) (L v₂ hv₂)
    have hk_lt : k < N := by
      have h1 : L v₁ hv₁ < N := (e _).2
      have h2 : L v₂ hv₂ < N := (e _).2
      exact max_lt h1 h2
    let d := e.symm ⟨k, hk_lt⟩
    have hed : (e d).1 = k := by simp [d]
    have hm1 : hT.IsAncestor r v₁ d.fst := (hmem_I v₁ hv₁ d).mpr ⟨by omega, by omega⟩
    have hm2 : hT.IsAncestor r v₂ d.fst := (hmem_I v₂ hv₂ d).mpr ⟨by omega, by omega⟩
    exact Set.disjoint_left.mp hdisj hm1 hm2
  have hsub_I : ∀ {v₁ v₂ : V} (hv₁ : v₁ ≠ r) (hv₂ : v₂ ≠ r),
      hT.IsAncestor r v₁ v₂ → L v₁ hv₁ ≤ L v₂ hv₂ ∧ R v₂ hv₂ ≤ R v₁ hv₁ := by
    intro v₁ v₂ hv₁ hv₂ hanc
    let d_in2 : H.Dart := ⟨(v₂, hT.treeParent r v₂), hTH (hT.adj_treeParent hv₂).symm⟩
    have h1 := (hmem_I v₁ hv₁ d_in2).mp hanc
    have h2 := (hmem_I v₁ hv₁ (P.rot⁻¹ d_in2)).mp (by rw [P.fst_rot_inv]; exact hanc)
    exact ⟨h1.1, h2.2⟩
  -- Key separation lemma from noncrossing chords: if `b_e, t_e` are the endpoints of cotree chord
  -- `e` and `b_f, t_f` are the endpoints of cotree chord `f`, they cannot strictly interleave.
  have hno_cross : ∀ {f g : H.edgeSet}, f.1 ∉ T.edgeSet → g.1 ∉ T.edgeSet →
      ∀ (a b c' d' : Fin N),
        ((a = botPos f ∧ c' = topPos f) ∨ (a = topPos f ∧ c' = botPos f)) →
        ((b = botPos g ∧ d' = topPos g) ∨ (b = topPos g ∧ d' = botPos g)) →
        ¬ (a < b ∧ b < c' ∧ c' < d') := by
    intro f g hf hg a b c' d' hfg1 hfg2 ⟨hab, hbc, hcd⟩
    have hσa : (e.permCongr c.matching) a = c' := by
      rcases hfg1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmatch_cotree f hf
      · exact hmatch_cotree_top f hf
    have hσb : (e.permCongr c.matching) b = d' := by
      rcases hfg2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmatch_cotree g hg
      · exact hmatch_cotree_top g hg
    exact (isNoncrossingMatching_iff.mp hnc) hab (hσa.symm ▸ hbc) (hσa.symm ▸ hσb.symm ▸ hcd)
  -- Define the Left-Right 2-coloring: `false` (Left) iff `botPos f < topPos f`, `true` (Right)
  -- iff `topPos f < botPos f`.
  let col : H.edgeSet → Bool := fun f ↦ decide (topPos f < botPos f)
  have hbot_ne_top : ∀ f : H.edgeSet, botPos f ≠ topPos f := fun f h ↦
    (tremauxSrc_adj_tgt hTr f).ne (congrArg (fun d : H.Dart ↦ d.fst) (e.injective h))
  have hcol_false : ∀ f : H.edgeSet, col f = false ↔ botPos f < topPos f := fun f ↦ by
    dsimp only [col]
    rw [decide_eq_false_iff_not, not_lt]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hbot_ne_top f), le_of_lt⟩
  have hcol_true : ∀ f : H.edgeSet, col f = true ↔ topPos f < botPos f := fun f ↦ by
    dsimp only [col]; exact decide_eq_true_iff
  -- Helper: if `s(f) ≺ v ≼ t(f)`, then `botPos f < L v` iff `col f = false`, and `R v < botPos f`
  -- iff `col f = true`.
  have hpos_of_anc : ∀ (f : H.edgeSet) (v : V) (hv : v ≠ r),
      TreeLt hT r (tremauxSrc hTr f) v → hT.IsAncestor r v (tremauxTgt hTr f) →
      (L v hv ≤ (topPos f).1 ∧ (topPos f).1 ≤ R v hv) ∧
      ((col f = false → (botPos f).1 < L v hv) ∧
       (col f = true → R v hv < (botPos f).1)) := by
    intro f v hv hfv hvt
    have htop_in : L v hv ≤ (topPos f).1 ∧ (topPos f).1 ≤ R v hv :=
      (hmem_I v hv (topDart f)).mp hvt
    have hbot_out : ¬ (L v hv ≤ (botPos f).1 ∧ (botPos f).1 ≤ R v hv) := by
      rw [← hmem_I v hv (botDart f)]
      intro hanc
      exact hfv.ne (hT.isAncestor_antisymm hfv.isAncestor hanc)
    refine ⟨htop_in, fun hfalse ↦ ?_, fun htrue ↦ ?_⟩
    · have hlt : (botPos f).1 < (topPos f).1 := (hcol_false f).mp hfalse
      omega
    · have hlt : (topPos f).1 < (botPos f).1 := (hcol_true f).mp htrue
      omega
  refine ⟨col, (isValidLRColoring_iff hTr col).mpr ⟨?_, ?_⟩⟩
  · -- Verify P1 (`T`-alike): `col α = col β`.
    intro α β hP1
    rcases (isTAlike_iff hTr).mp hP1 with ⟨hα, hβ, γ, hγ, hγα, hαβ, hβm3, hm3m2⟩
    set m3 := treeMeet hT r (tremauxTgt hTr α) (treeMeet hT r (tremauxTgt hTr β) (tremauxTgt hTr γ))
    set m2 := treeMeet hT r (tremauxTgt hTr α) (tremauxTgt hTr β)
    have hα_ne_r : tremauxSrc hTr α ≠ r := hγα.ne_root
    have hm3_ne_r : m3 ≠ r := (hγα.trans_isAncestor hαβ |>.trans hβm3).ne_root
    have hm2_ne_r : m2 ≠ r := (hγα.trans_isAncestor hαβ |>.trans hβm3 |>.trans hm3m2).ne_root
    -- `m2` lies in a unique child subtree `c1` of `m3`, while `tgt γ` lies in `T(m3) \ T(c1)`.
    have hm3_eq : m3 = treeMeet hT r m2 (tremauxTgt hTr γ) := by
      dsimp only [m3, m2]; rw [treeMeet_assoc]
    obtain ⟨c1, ⟨hc1, hc1_m2⟩, -⟩ :=
      hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm3m2.isAncestor, hm3m2.ne.symm⟩
    have hc1_ne_r : c1 ≠ r := hc1.ne_root
    have hγ_not_c1 : ¬ hT.IsAncestor r c1 (tremauxTgt hTr γ) := by
      intro hanc
      have hc1_le_m3 : hT.IsAncestor r c1 m3 := by
        rw [hm3_eq]
        exact (isAncestor_treeMeet_iff hT).mpr ⟨hc1_m2, hanc⟩
      exact hc1.ne (hT.isAncestor_antisymm hc1.isAncestor hc1_le_m3)
    have hbotα_in_sα : L (tremauxSrc hTr α) hα_ne_r ≤ (botPos α).1 ∧
        (botPos α).1 ≤ R (tremauxSrc hTr α) hα_ne_r :=
      (hmem_I _ hα_ne_r (botDart α)).mp (hT.isAncestor_refl r _)
    have hbotβ_in_sα : L (tremauxSrc hTr α) hα_ne_r ≤ (botPos β).1 ∧
        (botPos β).1 ≤ R (tremauxSrc hTr α) hα_ne_r :=
      (hmem_I _ hα_ne_r (botDart β)).mp hαβ
    have hbotγ_out_sα : ¬ (L (tremauxSrc hTr α) hα_ne_r ≤ (botPos γ).1 ∧
        (botPos γ).1 ≤ R (tremauxSrc hTr α) hα_ne_r) := by
      rw [← hmem_I _ hα_ne_r (botDart γ)]
      intro hanc; exact hγα.ne (hT.isAncestor_antisymm hγα.isAncestor hanc)
    have htopα_in_c1 : L c1 hc1_ne_r ≤ (topPos α).1 ∧ (topPos α).1 ≤ R c1 hc1_ne_r :=
      (hmem_I c1 hc1_ne_r (topDart α)).mp
        (hT.isAncestor_trans hc1_m2 (treeMeet_isAncestor_left hT r _ _))
    have htopβ_in_c1 : L c1 hc1_ne_r ≤ (topPos β).1 ∧ (topPos β).1 ≤ R c1 hc1_ne_r :=
      (hmem_I c1 hc1_ne_r (topDart β)).mp
        (hT.isAncestor_trans hc1_m2 (treeMeet_isAncestor_right hT r _ _))
    have htopγ_in_m3 : L m3 hm3_ne_r ≤ (topPos γ).1 ∧ (topPos γ).1 ≤ R m3 hm3_ne_r :=
      (hmem_I m3 hm3_ne_r (topDart γ)).mp
        (hT.isAncestor_trans (treeMeet_isAncestor_right hT r _ _)
          (treeMeet_isAncestor_right hT r _ _))
    have htopγ_not_c1 : ¬ (L c1 hc1_ne_r ≤ (topPos γ).1 ∧ (topPos γ).1 ≤ R c1 hc1_ne_r) := by
      rw [← hmem_I c1 hc1_ne_r (topDart γ)]; exact hγ_not_c1
    have hsub_sα_m3 := hsub_I hα_ne_r hm3_ne_r (hT.isAncestor_trans hαβ hβm3.isAncestor)
    have hsub_m3_c1 := hsub_I hm3_ne_r hc1_ne_r hc1.isAncestor
    have hα_m3 := hpos_of_anc α m3 hm3_ne_r (hβm3.of_isAncestor_trans hαβ)
      (hT.isAncestor_trans hm3m2.isAncestor (treeMeet_isAncestor_left hT r _ _))
    have hβ_m3 := hpos_of_anc β m3 hm3_ne_r hβm3
      (hT.isAncestor_trans hm3m2.isAncestor (treeMeet_isAncestor_right hT r _ _))
    have hγ_sides : R c1 hc1_ne_r < (topPos γ).1 ∨ (topPos γ).1 < L c1 hc1_ne_r := by omega
    have hbotγ_sides : (botPos γ).1 < L (tremauxSrc hTr α) hα_ne_r ∨
        R (tremauxSrc hTr α) hα_ne_r < (botPos γ).1 := by omega
    -- Show that for any `f ∈ {α, β}` (satisfying the shared bounds), `col f` is uniquely forced by
    -- which side of `[L c1, R c1]` `topPos γ` lies on!
    have hforce : ∀ f : H.edgeSet, f.1 ∉ T.edgeSet →
        L (tremauxSrc hTr α) hα_ne_r ≤ (botPos f).1 ∧
          (botPos f).1 ≤ R (tremauxSrc hTr α) hα_ne_r →
        L c1 hc1_ne_r ≤ (topPos f).1 ∧ (topPos f).1 ≤ R c1 hc1_ne_r →
        (col f = false → (botPos f).1 < L m3 hm3_ne_r) →
        (col f = true → R m3 hm3_ne_r < (botPos f).1) →
        col f = decide ((topPos γ).1 < L c1 hc1_ne_r) := by
      intro f hf hbotf htopf hfl hfr
      rcases hγ_sides with hγR_top | hγL_top
      · -- `R c1 < topPos γ`: `f` cannot be Right (else `γ` and `f` cross).
        have hfalse : col f = false := by
          by_contra hne
          have htr : col f = true := Bool.eq_true_of_not_eq_false hne
          have h1 := hfr htr
          rcases hbotγ_sides with hγL | hγR
          · exact hno_cross hγ hf (botPos γ) (topPos f) (topPos γ) (botPos f)
              (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (botPos γ).1 < (topPos f).1; omega,
               by change (topPos f).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (botPos f).1; omega⟩
          · exact hno_cross hf hγ (topPos f) (topPos γ) (botPos f) (botPos γ)
              (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (topPos f).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (botPos f).1; omega,
               by change (botPos f).1 < (botPos γ).1; omega⟩
        have hnot : ¬ (topPos γ).1 < L c1 hc1_ne_r := by
          have := (hsub_int c1 hc1_ne_r).2.1; omega
        rw [hfalse]; simp [hnot]
      · -- `topPos γ < L c1`: `f` cannot be Left (else `γ` and `f` cross).
        have htrue : col f = true := by
          by_contra hne
          have hfa : col f = false := Bool.eq_false_of_not_eq_true hne
          have h1 := hfl hfa
          rcases hbotγ_sides with hγL | hγR
          · exact hno_cross hγ hf (botPos γ) (botPos f) (topPos γ) (topPos f)
              (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
              ⟨by change (botPos γ).1 < (botPos f).1; omega,
               by change (botPos f).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (topPos f).1; omega⟩
          · exact hno_cross hf hγ (botPos f) (topPos γ) (topPos f) (botPos γ)
              (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (botPos f).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (topPos f).1; omega,
               by change (topPos f).1 < (botPos γ).1; omega⟩
        rw [htrue]; simp [hγL_top]
    have hα_eq := hforce α hα hbotα_in_sα htopα_in_c1 hα_m3.2.1 hα_m3.2.2
    have hβ_eq := hforce β hβ hbotβ_in_sα htopβ_in_c1 hβ_m3.2.1 hβ_m3.2.2
    exact hα_eq.trans hβ_eq.symm
  · -- Verify `T`-opposite (P2 and P3): `col α ≠ col β`.
    intro α β hOpp
    rcases (isTOpposite_iff hTr).mp hOpp with hP2 | hP3
    · -- Case P2: `src γ ≺ src α ≺ src β ≺ m3 ≺ tgt β ∧ tgt γ`.
      rcases (isTOppositeP2_iff hTr).mp hP2 with ⟨hα, hβ, γ, hγ, hγα, hαβ, hβm3, hm3mβγ⟩
      set m3 := treeMeet hT r (tremauxTgt hTr α)
        (treeMeet hT r (tremauxTgt hTr β) (tremauxTgt hTr γ))
      set mβγ := treeMeet hT r (tremauxTgt hTr β) (tremauxTgt hTr γ)
      have hα_ne_r : tremauxSrc hTr α ≠ r := hγα.ne_root
      have hβ_ne_r : tremauxSrc hTr β ≠ r := (hγα.trans hαβ).ne_root
      have hm3_ne_r : m3 ≠ r := (hγα.trans hαβ |>.trans hβm3).ne_root
      obtain ⟨c2, ⟨hc2, hc2_βγ⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm3mβγ.isAncestor, hm3mβγ.ne.symm⟩
      have hc2_ne_r : c2 ≠ r := hc2.ne_root
      have hα_not_c2 : ¬ hT.IsAncestor r c2 (tremauxTgt hTr α) := by
        intro hanc
        have hc2_le_m3 : hT.IsAncestor r c2 m3 :=
          (isAncestor_treeMeet_iff hT).mpr ⟨hanc, hc2_βγ⟩
        exact hc2.ne (hT.isAncestor_antisymm hc2.isAncestor hc2_le_m3)
      have hbotα_in_sα : L (tremauxSrc hTr α) hα_ne_r ≤ (botPos α).1 ∧
          (botPos α).1 ≤ R (tremauxSrc hTr α) hα_ne_r :=
        (hmem_I _ hα_ne_r (botDart α)).mp (hT.isAncestor_refl r _)
      have hbotβ_in_sβ : L (tremauxSrc hTr β) hβ_ne_r ≤ (botPos β).1 ∧
          (botPos β).1 ≤ R (tremauxSrc hTr β) hβ_ne_r :=
        (hmem_I _ hβ_ne_r (botDart β)).mp (hT.isAncestor_refl r _)
      have hbotγ_out_sα : ¬ (L (tremauxSrc hTr α) hα_ne_r ≤ (botPos γ).1 ∧
          (botPos γ).1 ≤ R (tremauxSrc hTr α) hα_ne_r) := by
        rw [← hmem_I _ hα_ne_r (botDart γ)]
        intro hanc; exact hγα.ne (hT.isAncestor_antisymm hγα.isAncestor hanc)
      have htopα_not_c2 : ¬ (L c2 hc2_ne_r ≤ (topPos α).1 ∧ (topPos α).1 ≤ R c2 hc2_ne_r) := by
        rw [← hmem_I c2 hc2_ne_r (topDart α)]; exact hα_not_c2
      have htopβ_in_c2 : L c2 hc2_ne_r ≤ (topPos β).1 ∧ (topPos β).1 ≤ R c2 hc2_ne_r :=
        (hmem_I c2 hc2_ne_r (topDart β)).mp
          (hT.isAncestor_trans hc2_βγ (treeMeet_isAncestor_left hT r _ _))
      have htopγ_in_c2 : L c2 hc2_ne_r ≤ (topPos γ).1 ∧ (topPos γ).1 ≤ R c2 hc2_ne_r :=
        (hmem_I c2 hc2_ne_r (topDart γ)).mp
          (hT.isAncestor_trans hc2_βγ (treeMeet_isAncestor_right hT r _ _))
      have hα_sβ := hpos_of_anc α (tremauxSrc hTr β) hβ_ne_r hαβ
        (hT.isAncestor_trans hβm3.isAncestor (treeMeet_isAncestor_left hT r _ _))
      have hβ_m3 := hpos_of_anc β m3 hm3_ne_r hβm3
        (hT.isAncestor_trans hm3mβγ.isAncestor (treeMeet_isAncestor_left hT r _ _))
      have htopα_in_sβ : L (tremauxSrc hTr β) hβ_ne_r ≤ (topPos α).1 ∧
          (topPos α).1 ≤ R (tremauxSrc hTr β) hβ_ne_r := hα_sβ.1
      have htopα_in_m3 : L m3 hm3_ne_r ≤ (topPos α).1 ∧ (topPos α).1 ≤ R m3 hm3_ne_r :=
        (hmem_I m3 hm3_ne_r (topDart α)).mp (treeMeet_isAncestor_left hT r _ _)
      have htopβ_in_sβ : L (tremauxSrc hTr β) hβ_ne_r ≤ (topPos β).1 ∧
          (topPos β).1 ≤ R (tremauxSrc hTr β) hβ_ne_r :=
        (hmem_I _ hβ_ne_r (topDart β)).mp
          (hT.isAncestor_trans hβm3.isAncestor (hT.isAncestor_trans hm3mβγ.isAncestor
            (treeMeet_isAncestor_left hT r _ _)))
      have htopγ_in_sα : L (tremauxSrc hTr α) hα_ne_r ≤ (topPos γ).1 ∧
          (topPos γ).1 ≤ R (tremauxSrc hTr α) hα_ne_r :=
        (hmem_I _ hα_ne_r (topDart γ)).mp
          (hT.isAncestor_trans hαβ.isAncestor (hT.isAncestor_trans hβm3.isAncestor
            (hT.isAncestor_trans hm3mβγ.isAncestor (treeMeet_isAncestor_right hT r _ _))))
      have hsub_sα_sβ := hsub_I hα_ne_r hβ_ne_r hαβ.isAncestor
      have hsub_sβ_m3 := hsub_I hβ_ne_r hm3_ne_r hβm3.isAncestor
      have hsub_m3_c2 := hsub_I hm3_ne_r hc2_ne_r hc2.isAncestor
      have hα_sides : (topPos α).1 < L c2 hc2_ne_r ∨ R c2 hc2_ne_r < (topPos α).1 := by omega
      have hbotγ_sides : (botPos γ).1 < L (tremauxSrc hTr α) hα_ne_r ∨
          R (tremauxSrc hTr α) hα_ne_r < (botPos γ).1 := by omega
      intro hsame_col
      rcases hα_sides with hc12L | hc21L
      · -- `c1 < c2`, so `topPos α < topPos β` and `topPos α < topPos γ`.
        -- Step 1: `col α` must be `false` (Left) because otherwise `α` crosses `γ`!
        have hα_false : col α = false := by
          by_contra hne
          have hα_true : col α = true := Bool.eq_true_of_not_eq_false hne
          have hαR := hα_sβ.2.2 hα_true
          rcases hbotγ_sides with hγL | hγR
          · exact hno_cross hγ hα (botPos γ) (topPos α) (topPos γ) (botPos α)
              (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (botPos γ).1 < (topPos α).1; omega,
               by change (topPos α).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (botPos α).1; omega⟩
          · exact hno_cross hα hγ (topPos α) (topPos γ) (botPos α) (botPos γ)
              (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (topPos α).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (botPos α).1; omega,
               by change (botPos α).1 < (botPos γ).1; omega⟩
        -- Step 2: since `col β = col α = false`, `bot α < bot β < top α < top β` crosses!
        have hβ_false : col β = false := hsame_col.symm.trans hα_false
        have hαL := hα_sβ.2.1 hα_false
        have hβL := hβ_m3.2.1 hβ_false
        exact hno_cross hα hβ (botPos α) (botPos β) (topPos α) (topPos β)
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          ⟨by change (botPos α).1 < (botPos β).1; omega,
           by change (botPos β).1 < (topPos α).1; omega,
           by change (topPos α).1 < (topPos β).1; omega⟩
      · -- `c2 < c1`, so `topPos β < topPos α` and `topPos γ < topPos α`.
        -- Step 1: `col α` must be `true` (Right) because otherwise `α` crosses `γ`!
        have hα_true : col α = true := by
          by_contra hne
          have hα_false : col α = false := Bool.eq_false_of_not_eq_true hne
          have hαL := hα_sβ.2.1 hα_false
          rcases hbotγ_sides with hγL | hγR
          · exact hno_cross hγ hα (botPos γ) (botPos α) (topPos γ) (topPos α)
              (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
              ⟨by change (botPos γ).1 < (botPos α).1; omega,
               by change (botPos α).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (topPos α).1; omega⟩
          · exact hno_cross hα hγ (botPos α) (topPos γ) (topPos α) (botPos γ)
              (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (botPos α).1 < (topPos γ).1; omega,
               by change (topPos γ).1 < (topPos α).1; omega,
               by change (topPos α).1 < (botPos γ).1; omega⟩
        -- Step 2: since `col β = col α = true`, `top β < top α < bot β < bot α` crosses!
        have hβ_true : col β = true := hsame_col.symm.trans hα_true
        have hαR := hα_sβ.2.2 hα_true
        have hβR := hβ_m3.2.2 hβ_true
        exact hno_cross hβ hα (topPos β) (topPos α) (botPos β) (botPos α)
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
          ⟨by change (topPos β).1 < (topPos α).1; omega,
           by change (topPos α).1 < (botPos β).1; omega,
           by change (botPos β).1 < (botPos α).1; omega⟩
    · -- Case P3: `src γ = src δ ≺ src α = src β ≺ m2`, `m2 ≺ tgt α ∧ tgt γ`, `m2 ≺ tgt β ∧ tgt δ`.
      rcases (isTOppositeP3_iff hTr).mp hP3 with
        ⟨hα, hβ, γ, δ, hγ, hδ, hγδ, hγα, hαβ, hαm2, hm2αγ, hm2βδ⟩
      set m2 := treeMeet hT r (tremauxTgt hTr α) (tremauxTgt hTr β)
      have hα_ne_r : tremauxSrc hTr α ≠ r := hγα.ne_root
      have hm2_ne_r : m2 ≠ r := (hγα.trans hαm2).ne_root
      have hm2_lt_α : TreeLt hT r m2 (tremauxTgt hTr α) :=
        hm2αγ.trans_isAncestor (treeMeet_isAncestor_left hT r _ _)
      have hm2_lt_β : TreeLt hT r m2 (tremauxTgt hTr β) :=
        hm2βδ.trans_isAncestor (treeMeet_isAncestor_left hT r _ _)
      obtain ⟨c1, c2, hc12, hc1, hc2, hc1_α, hc2_β⟩ :=
        exists_distinct_children_of_treeMeet hT hm2_lt_α hm2_lt_β
      have hc1_ne_r : c1 ≠ r := hc1.ne_root
      have hc2_ne_r : c2 ≠ r := hc2.ne_root
      -- `tgt γ` lies in `c1` (since `m2 ≺ tgt α ∧ tgt γ ≼ tgt α` and `c1` is the unique child of
      -- `m2` toward `tgt α`), and symmetrically `tgt δ` lies in `c2`.
      have hc1_γ : hT.IsAncestor r c1 (tremauxTgt hTr γ) := by
        obtain ⟨c', ⟨hc', hc'αγ⟩, -⟩ :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm2αγ.isAncestor, hm2αγ.ne.symm⟩
        have hc'_α : hT.IsAncestor r c' (tremauxTgt hTr α) :=
          hT.isAncestor_trans hc'αγ (treeMeet_isAncestor_left hT r _ _)
        have huniq :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm2_lt_α.isAncestor, hm2_lt_α.ne.symm⟩
        have heq : c' = c1 := by
          obtain ⟨u, _, hu⟩ := huniq
          exact (hu c' ⟨hc', hc'_α⟩).trans (hu c1 ⟨hc1, hc1_α⟩).symm
        rw [← heq]
        exact hT.isAncestor_trans hc'αγ (treeMeet_isAncestor_right hT r _ _)
      have hc2_δ : hT.IsAncestor r c2 (tremauxTgt hTr δ) := by
        obtain ⟨c', ⟨hc', hc'βδ⟩, -⟩ :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm2βδ.isAncestor, hm2βδ.ne.symm⟩
        have hc'_β : hT.IsAncestor r c' (tremauxTgt hTr β) :=
          hT.isAncestor_trans hc'βδ (treeMeet_isAncestor_left hT r _ _)
        have huniq :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm2_lt_β.isAncestor, hm2_lt_β.ne.symm⟩
        have heq : c' = c2 := by
          obtain ⟨u, _, hu⟩ := huniq
          exact (hu c' ⟨hc', hc'_β⟩).trans (hu c2 ⟨hc2, hc2_β⟩).symm
        rw [← heq]
        exact hT.isAncestor_trans hc'βδ (treeMeet_isAncestor_right hT r _ _)
      have hbotα_in_sα : L (tremauxSrc hTr α) hα_ne_r ≤ (botPos α).1 ∧
          (botPos α).1 ≤ R (tremauxSrc hTr α) hα_ne_r :=
        (hmem_I _ hα_ne_r (botDart α)).mp (hT.isAncestor_refl r _)
      have hbotβ_in_sα : L (tremauxSrc hTr α) hα_ne_r ≤ (botPos β).1 ∧
          (botPos β).1 ≤ R (tremauxSrc hTr α) hα_ne_r :=
        (hmem_I _ hα_ne_r (botDart β)).mp (hαβ ▸ hT.isAncestor_refl r _)
      have hbotγ_out_sα : ¬ (L (tremauxSrc hTr α) hα_ne_r ≤ (botPos γ).1 ∧
          (botPos γ).1 ≤ R (tremauxSrc hTr α) hα_ne_r) := by
        rw [← hmem_I _ hα_ne_r (botDart γ)]
        intro hanc; exact hγα.ne (hT.isAncestor_antisymm hγα.isAncestor hanc)
      have hbotδ_out_sα : ¬ (L (tremauxSrc hTr α) hα_ne_r ≤ (botPos δ).1 ∧
          (botPos δ).1 ≤ R (tremauxSrc hTr α) hα_ne_r) := by
        rw [← hmem_I _ hα_ne_r (botDart δ)]
        intro hanc; exact hγα.ne (hT.isAncestor_antisymm hγα.isAncestor (hγδ ▸ hanc))
      have htopα_c1 : L c1 hc1_ne_r ≤ (topPos α).1 ∧ (topPos α).1 ≤ R c1 hc1_ne_r :=
        (hmem_I c1 hc1_ne_r (topDart α)).mp hc1_α
      have htopγ_c1 : L c1 hc1_ne_r ≤ (topPos γ).1 ∧ (topPos γ).1 ≤ R c1 hc1_ne_r :=
        (hmem_I c1 hc1_ne_r (topDart γ)).mp hc1_γ
      have htopβ_c2 : L c2 hc2_ne_r ≤ (topPos β).1 ∧ (topPos β).1 ≤ R c2 hc2_ne_r :=
        (hmem_I c2 hc2_ne_r (topDart β)).mp hc2_β
      have htopδ_c2 : L c2 hc2_ne_r ≤ (topPos δ).1 ∧ (topPos δ).1 ≤ R c2 hc2_ne_r :=
        (hmem_I c2 hc2_ne_r (topDart δ)).mp hc2_δ
      have hα_m2 := hpos_of_anc α m2 hm2_ne_r hαm2 hm2_lt_α.isAncestor
      have hβ_m2 := hpos_of_anc β m2 hm2_ne_r (hαβ ▸ hαm2) hm2_lt_β.isAncestor
      have htopγ_m2 : L m2 hm2_ne_r ≤ (topPos γ).1 ∧ (topPos γ).1 ≤ R m2 hm2_ne_r :=
        (hmem_I m2 hm2_ne_r (topDart γ)).mp (hT.isAncestor_trans hc1.isAncestor hc1_γ)
      have htopδ_m2 : L m2 hm2_ne_r ≤ (topPos δ).1 ∧ (topPos δ).1 ≤ R m2 hm2_ne_r :=
        (hmem_I m2 hm2_ne_r (topDart δ)).mp (hT.isAncestor_trans hc2.isAncestor hc2_δ)
      have hsub_sα_m2 := hsub_I hα_ne_r hm2_ne_r hαm2.isAncestor
      have hsub_m2_c1 := hsub_I hm2_ne_r hc1_ne_r hc1.isAncestor
      have hsub_m2_c2 := hsub_I hm2_ne_r hc2_ne_r hc2.isAncestor
      have hI_disj := hdisj_I hc1_ne_r hc2_ne_r (hT.disjoint_sector_of_isChild_ne hc1 hc2 hc12)
      have hbot_ne : botPos α ≠ botPos β := by
        intro hEq
        have hdEq : botDart α = botDart β := e.injective hEq
        have htEq : tremauxTgt hTr α = tremauxTgt hTr β :=
          congrArg (fun d : H.Dart ↦ d.snd) hdEq
        exact hm2_lt_α.ne (by dsimp only [m2]; rw [htEq, treeMeet_self])
      intro hsame_col
      -- Symmetric helper: given `botPos e₁ < botPos e₂` (both Left) and `topPos e₁ < topPos e₂`
      -- we cross `e₁, e₂`; if `botPos e₂ < botPos e₁` we cross `e₂` with the deep chord into `e₁`'s
      -- child subtree!
      cases hcolα : col α
      · -- Both `α` and `β` are Left (`false`).
        have hcolβ : col β = false := hsame_col.symm.trans hcolα
        have hαL := hα_m2.2.1 hcolα
        have hβL := hβ_m2.2.1 hcolβ
        rcases hI_disj with hc12L | hc21L
        · -- `c1 < c2`: `top α, top γ < top β`.
          rcases lt_or_gt_of_ne hbot_ne with hlt | hgt
          · exact hno_cross hα hβ (botPos α) (botPos β) (topPos α) (topPos β)
              (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
              ⟨hlt, by change (botPos β).1 < (topPos α).1; omega,
               by change (topPos α).1 < (topPos β).1; omega⟩
          · -- `bot β < bot α < top γ < top β`, while `bot γ ∉ [L sα, R sα]` → `β` crosses `γ`!
            have hbotγ_sides : (botPos γ).1 < L (tremauxSrc hTr α) hα_ne_r ∨
                R (tremauxSrc hTr α) hα_ne_r < (botPos γ).1 := by omega
            rcases hbotγ_sides with hγL | hγR
            · exact hno_cross hγ hβ (botPos γ) (botPos β) (topPos γ) (topPos β)
                (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
                ⟨by change (botPos γ).1 < (botPos β).1; omega,
                 by change (botPos β).1 < (topPos γ).1; omega,
                 by change (topPos γ).1 < (topPos β).1; omega⟩
            · exact hno_cross hβ hγ (botPos β) (topPos γ) (topPos β) (botPos γ)
                (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
                ⟨by change (botPos β).1 < (topPos γ).1; omega,
                 by change (topPos γ).1 < (topPos β).1; omega,
                 by change (topPos β).1 < (botPos γ).1; omega⟩
        · -- `c2 < c1`: `top β, top δ < top α`.
          rcases lt_or_gt_of_ne hbot_ne with hlt | hgt
          · -- `bot α < bot β < top δ < top α`, while `bot δ ∉ [L sα, R sα]` → `α` crosses `δ`!
            have hbotδ_sides : (botPos δ).1 < L (tremauxSrc hTr α) hα_ne_r ∨
                R (tremauxSrc hTr α) hα_ne_r < (botPos δ).1 := by omega
            rcases hbotδ_sides with hδL | hδR
            · exact hno_cross hδ hα (botPos δ) (botPos α) (topPos δ) (topPos α)
                (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
                ⟨by change (botPos δ).1 < (botPos α).1; omega,
                 by change (botPos α).1 < (topPos δ).1; omega,
                 by change (topPos δ).1 < (topPos α).1; omega⟩
            · exact hno_cross hα hδ (botPos α) (topPos δ) (topPos α) (botPos δ)
                (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
                ⟨by change (botPos α).1 < (topPos δ).1; omega,
                 by change (topPos δ).1 < (topPos α).1; omega,
                 by change (topPos α).1 < (botPos δ).1; omega⟩
          · exact hno_cross hβ hα (botPos β) (botPos α) (topPos β) (topPos α)
              (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
              ⟨hgt, by change (botPos α).1 < (topPos β).1; omega,
               by change (topPos β).1 < (topPos α).1; omega⟩
      · -- Both `α` and `β` are Right (`true`).
        have hcolβ : col β = true := hsame_col.symm.trans hcolα
        have hαR := hα_m2.2.2 hcolα
        have hβR := hβ_m2.2.2 hcolβ
        rcases hI_disj with hc12L | hc21L
        · -- `c1 < c2`: `top α, top γ < top β < R m2 < bot α, bot β`.
          rcases lt_or_gt_of_ne hbot_ne with hlt | hgt
          · exact hno_cross hα hβ (topPos α) (topPos β) (botPos α) (botPos β)
              (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (topPos α).1 < (topPos β).1; omega,
               by change (topPos β).1 < (botPos α).1; omega, hlt⟩
          · -- `top α < top δ < bot β < bot α`, while `bot δ ∉ [L sα, R sα]` → `α` crosses `δ`.
            have hbotδ_sides : (botPos δ).1 < L (tremauxSrc hTr α) hα_ne_r ∨
                R (tremauxSrc hTr α) hα_ne_r < (botPos δ).1 := by omega
            rcases hbotδ_sides with hδL | hδR
            · exact hno_cross hδ hα (botPos δ) (topPos α) (topPos δ) (botPos α)
                (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
                ⟨by change (botPos δ).1 < (topPos α).1; omega,
                 by change (topPos α).1 < (topPos δ).1; omega,
                 by change (topPos δ).1 < (botPos α).1; omega⟩
            · exact hno_cross hα hδ (topPos α) (topPos δ) (botPos α) (botPos δ)
                (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
                ⟨by change (topPos α).1 < (topPos δ).1; omega,
                 by change (topPos δ).1 < (botPos α).1; omega,
                 by change (botPos α).1 < (botPos δ).1; omega⟩
        · -- `c2 < c1`: `top β < top γ < bot α, bot β`.
          rcases lt_or_gt_of_ne hbot_ne with hlt | hgt
          · -- `top β < top γ < bot α < bot β`, while `bot γ ∉ [L sα, R sα]` → `β` crosses `γ`.
            have hbotγ_sides : (botPos γ).1 < L (tremauxSrc hTr α) hα_ne_r ∨
                R (tremauxSrc hTr α) hα_ne_r < (botPos γ).1 := by omega
            rcases hbotγ_sides with hγL | hγR
            · exact hno_cross hγ hβ (botPos γ) (topPos β) (topPos γ) (botPos β)
                (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
                ⟨by change (botPos γ).1 < (topPos β).1; omega,
                 by change (topPos β).1 < (topPos γ).1; omega,
                 by change (topPos γ).1 < (botPos β).1; omega⟩
            · exact hno_cross hβ hγ (topPos β) (topPos γ) (botPos β) (botPos γ)
                (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
                ⟨by change (topPos β).1 < (topPos γ).1; omega,
                 by change (topPos γ).1 < (botPos β).1; omega,
                 by change (botPos β).1 < (botPos γ).1; omega⟩
          · exact hno_cross hβ hα (topPos β) (topPos α) (botPos β) (botPos α)
              (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              ⟨by change (topPos β).1 < (topPos α).1; omega,
               by change (topPos α).1 < (botPos β).1; omega, hgt⟩

end LeftRightNecessity

end Papers.arxiv_1804_07143
