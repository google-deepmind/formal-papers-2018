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
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.LeftRightTheory

import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import Papers.arxiv_1804_07143.Defs

/-!
# Section 5 (Reduction): Cut-Vertex Gluing and 2-Connected Trémaux Reduction

This module proves two structural reductions for the sufficiency direction of de
Fraysseix–Rosenstiehl's Left-Right Planarity Criterion (`arXiv:1804.07143`, Section 5,
`main.tex:573–576`):

* `isTopologicallyPlanar_of_cutVertex_split`: gluing two topologically planar induced subgraphs
  along a single cut-vertex `x` preserves topological planarity (proved via 2-vertex-connectivity
  of `K_5` and `K_{3,3}` and Kuratowski's theorem).
* `isTopologicallyPlanar_of_lrColoring_of_twoConn_base`: reducing sufficiency of `IsValidLRColoring`
  for arbitrary finite connected graphs to the 2-connected Trémaux core `IsTwoConnTremaux` (where
  the root has a unique child and every non-root child subtree has a cotree return strictly below
  its parent).
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. Cut-Vertex Planarity Gluing via Kuratowski's Theorem -/

section CutVertexGluing

variable {V W : Type*}

/-- Lift a walk in `H` whose support lies in `S` to a walk in `H.induce S`. -/
private def liftWalk {H : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : H.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S),
      (H.induce S).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := c) hac q, hp =>
    let hsub : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ hp z (by simp [Walk.support_cons, hz])
    let hac' : (H.induce S).Adj ⟨a, hp a (by simp)⟩ ⟨c, hp c (by simp)⟩ := hac
    Walk.cons hac' (liftWalk S q hsub)

private lemma liftWalk_support {H : SimpleGraph V} (S : Set V) {a b : V}
    (p : H.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) :
    (liftWalk S p hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    change _ :: (liftWalk S q _).support.map Subtype.val = _ :: q.support
    rw [ih]

private lemma liftWalk_isPath {H : SimpleGraph V} (S : Set V) {a b : V}
    (p : H.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) (hpath : p.IsPath) :
    (liftWalk S p hp).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((liftWalk S p hp).support.map Subtype.val).Nodup := by
    rw [liftWalk_support]
    exact hpath.support_nodup
  exact List.Nodup.of_map Subtype.val hnd

/-- Every walk in `H` from `V₁ \ {x}` to `V₂ \ {x}` across a cut-vertex `x` passes through `x`. -/
private lemma mem_support_of_cutVertex {H : SimpleGraph V} {V₁ : Set V} {x : V}
    (hno_cross : ∀ u v : V, H.Adj u v → u ∈ V₁ → u ≠ x → v ∈ V₁)
    {a b : V} (p : H.Walk a b) (ha : a ∈ V₁) (hb : b ∉ V₁) : x ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w huv q ih =>
    by_cases hux : u = x
    · subst hux; exact Walk.start_mem_support _
    · have hv : v ∈ V₁ := hno_cross u v huv ha hux
      exact List.mem_cons_of_mem u (ih hv hb)

/-- A simple path in `H` with both endpoints in `V₁` cannot leave `V₁` across a cut-vertex `x`. -/
private lemma support_subset_of_isPath_cutVertex {H : SimpleGraph V} {V₁ : Set V} {x : V}
    (hxV₁ : x ∈ V₁) (hno_cross : ∀ u v : V, H.Adj u v → u ∈ V₁ → u ≠ x → v ∈ V₁)
    {a b : V} (p : H.Walk a b) (hp : p.IsPath) (ha : a ∈ V₁) (hb : b ∈ V₁) :
    ∀ z ∈ p.support, z ∈ V₁ := by
  classical
  intro z hz
  by_contra hznot
  let p₁ : H.Walk a z := p.takeUntil z hz
  let p₂ : H.Walk z b := p.dropUntil z hz
  have hx1 : x ∈ p₁.support := mem_support_of_cutVertex hno_cross p₁ ha hznot
  have hx2 : x ∈ p₂.reverse.support := mem_support_of_cutVertex hno_cross p₂.reverse hb hznot
  have hx2' : x ∈ p₂.support := by rwa [Walk.support_reverse, List.mem_reverse] at hx2
  have hxz : x ≠ z := fun h ↦ hznot (h ▸ hxV₁)
  have hx_tail : x ∈ p₂.support.tail := by
    cases hp2 : p₂ with
    | nil =>
      rw [hp2, Walk.support_nil, List.mem_singleton] at hx2'
      exact (hxz hx2').elim
    | cons _ q =>
      rw [hp2, Walk.support_cons, List.mem_cons] at hx2'
      rw [Walk.support_cons, List.tail_cons]
      exact hx2'.resolve_left hxz
  have hsup : p.support = p₁.support ++ p₂.support.tail := by
    have hspec := p.take_spec hz
    have hlen := congrArg Walk.support hspec
    rw [Walk.support_append] at hlen
    exact hlen.symm
  have hnd : p.support.Nodup := hp.support_nodup
  rw [hsup, List.nodup_append] at hnd
  exact hnd.2.2 x hx1 x hx_tail rfl

/-- Concatenate the subdivision paths `P` along a walk `q` in `K`. -/
private def expandWalk {K : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, K.Adj u v → H.Walk (f u) (f v)) :
    ∀ {a b : W}, K.Walk a b → H.Walk (f a) (f b)
  | _, _, .nil => .nil
  | _, _, .cons h q => (P h).append (expandWalk P q)

private lemma mem_support_expandWalk {K : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, K.Adj u v → H.Walk (f u) (f v)) {a b : W} (q : K.Walk a b)
    {z : V} (hz : z ∈ (expandWalk P q).support) :
    z = f a ∨ ∃ (u v : W) (h : K.Adj u v), s(u, v) ∈ q.edges ∧ z ∈ (P h).support := by
  induction q with
  | nil =>
    simp only [expandWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl hz
  | @cons u v w huv q' ih =>
    simp only [expandWalk, Walk.support_append, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact Or.inr ⟨u, v, huv, by simp, hz1⟩
    · rcases ih (List.mem_of_mem_tail hz2) with rfl | ⟨u', v', h', he', hz'⟩
      · exact Or.inr ⟨u, v, huv, by simp, Walk.end_mem_support _⟩
      · exact Or.inr ⟨u', v', h', List.mem_cons_of_mem _ he', hz'⟩

/-- Every pair of distinct vertices in `K` connected by two edge- and internally-vertex-disjoint
paths cannot be separated by a single cut-vertex `x` in any topological minor model. -/
private lemma isTopologicalMinor_induce_of_cutVertex {K : SimpleGraph W} {H : SimpleGraph V}
    (h2K : ∀ a b : W, a ≠ b →
      ∃ p₁ p₂ : K.Walk a b,
        (∀ z : W, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b) ∧
        (∀ e : Sym2 W, e ∈ p₁.edges → e ∉ p₂.edges))
    {V₁ V₂ : Set V} {x : V} (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {x})
    (hno_cross : ∀ u v : V, H.Adj u v → u ∈ V₁ → u ≠ x → v ∈ V₁)
    (hminor : IsTopologicalMinor K H) :
    IsTopologicalMinor K (H.induce V₁) ∨ IsTopologicalMinor K (H.induce V₂) := by
  have hxV₁ : x ∈ V₁ := ((Set.ext_iff.mp hinter x).mpr rfl).1
  have hxV₂ : x ∈ V₂ := ((Set.ext_iff.mp hinter x).mpr rfl).2
  have hno_cross₂ : ∀ u v : V, H.Adj u v → u ∈ V₂ → u ≠ x → v ∈ V₂ := by
    intro u v huv hu hux
    have hunot1 : u ∉ V₁ := fun h1 ↦ hux (Set.mem_singleton_iff.mp (hinter ▸ ⟨h1, hu⟩))
    by_contra hvnot2
    have hv1 : v ∈ V₁ := by
      have hvU : v ∈ V₁ ∪ V₂ := by rw [hunion]; trivial
      exact hvU.resolve_right hvnot2
    have hvx : v ≠ x := fun h ↦ hvnot2 (h ▸ hxV₂)
    exact hunot1 (hno_cross v u huv.symm hv1 hvx)
  obtain ⟨f, hf⟩ := (isTopologicalMinor_iff K H).mp hminor
  obtain ⟨hf_inj, P, _, hpath, havoid, hdisj⟩ := (isTopologicalMinorModel_iff K H f).mp hf
  -- Step 1: all branch vertices lie in `V₁` or all lie in `V₂`.
  have hsame_side : (∀ w : W, f w ∈ V₁) ∨ (∀ w : W, f w ∈ V₂) := by
    by_contra hsplit
    push Not at hsplit
    obtain ⟨⟨b, hb_not1⟩, ⟨a, ha_not2⟩⟩ := hsplit
    have ha1 : f a ∈ V₁ := by
      have : f a ∈ V₁ ∪ V₂ := by rw [hunion]; trivial
      exact this.resolve_right ha_not2
    have hax : f a ≠ x := fun h ↦ ha_not2 (h ▸ hxV₂)
    have hbx : f b ≠ x := fun h ↦ hb_not1 (h ▸ hxV₁)
    have hab : a ≠ b := fun h ↦ hb_not1 (h ▸ ha1)
    obtain ⟨p₁, p₂, hvdisj, hedisj⟩ := h2K a b hab
    have hx1 : x ∈ (expandWalk P p₁).support :=
      mem_support_of_cutVertex hno_cross (expandWalk P p₁) ha1 hb_not1
    have hx2 : x ∈ (expandWalk P p₂).support :=
      mem_support_of_cutVertex hno_cross (expandWalk P p₂) ha1 hb_not1
    rcases mem_support_expandWalk P p₁ hx1 with hfa | ⟨u₁, v₁, h₁, he₁, hzx₁⟩
    · exact hax hfa.symm
    · rcases mem_support_expandWalk P p₂ hx2 with hfa | ⟨u₂, v₂, h₂, he₂, hzx₂⟩
      · exact hax hfa.symm
      · have hne_e : s(u₁, v₁) ≠ s(u₂, v₂) := fun hEq ↦ hedisj _ he₁ (hEq ▸ he₂)
        obtain ⟨hx_e1, hx_e2⟩ := hdisj h₁ h₂ hne_e x hzx₁ hzx₂
        have hu1 : u₁ ∈ p₁.support := p₁.fst_mem_support_of_mem_edges he₁
        have hv1 : v₁ ∈ p₁.support := p₁.snd_mem_support_of_mem_edges he₁
        have hu2 : u₂ ∈ p₂.support := p₂.fst_mem_support_of_mem_edges he₂
        have hv2 : v₂ ∈ p₂.support := p₂.snd_mem_support_of_mem_edges he₂
        -- Either way, `x = f w` for some `w ∈ p₁.support ∩ p₂.support ⊆ {a, b}`.
        have hex_ab : x = f a ∨ x = f b := by
          rcases hx_e1 with rfl | rfl <;> rcases hx_e2 with hEq | hEq
          · have h := hf_inj hEq; rcases hvdisj u₁ hu1 (h ▸ hu2) with rfl | rfl <;> simp
          · have h := hf_inj hEq; rcases hvdisj u₁ hu1 (h ▸ hv2) with rfl | rfl <;> simp
          · have h := hf_inj hEq; rcases hvdisj v₁ hv1 (h ▸ hu2) with rfl | rfl <;> simp
          · have h := hf_inj hEq; rcases hvdisj v₁ hv1 (h ▸ hv2) with rfl | rfl <;> simp
        rcases hex_ab with h | h
        · exact hax h.symm
        · exact hbx h.symm
  -- Step 2: lift the entire model into whichever side contains all branch vertices.
  have liftSide : ∀ (U : Set V), x ∈ U →
      (∀ u v : V, H.Adj u v → u ∈ U → u ≠ x → v ∈ U) →
      (∀ w : W, f w ∈ U) → IsTopologicalMinor K (H.induce U) := by
    intro U hxU hncU hfU
    have hPsub : ∀ ⦃u v : W⦄ (h : K.Adj u v), ∀ z ∈ (P h).support, z ∈ U :=
      fun u v h ↦ support_subset_of_isPath_cutVertex hxU hncU (P h) (hpath h) (hfU u) (hfU v)
    let f' : W → U := fun w ↦ ⟨f w, hfU w⟩
    have hf'_inj : Function.Injective f' := fun a b h ↦ hf_inj (congrArg Subtype.val h)
    refine (isTopologicalMinor_iff K _).mpr ⟨f', IsTopologicalMinorModel.of_unsymmetrized hf'_inj
      (fun u v h ↦ liftWalk U (P h) (hPsub h)) ?_ ?_ ?_⟩
    · intro u v h; exact liftWalk_isPath U (P h) (hPsub h) (hpath h)
    · intro u v h w hw
      have hw' : f w ∈ (P h).support := by
        rw [← liftWalk_support U (P h) (hPsub h)]
        exact List.mem_map.mpr ⟨f' w, hw, rfl⟩
      exact havoid h w hw'
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      have hz₁' : z.1 ∈ (P h₁).support := by
        rw [← liftWalk_support U (P h₁) (hPsub h₁)]
        exact List.mem_map.mpr ⟨z, hz₁, rfl⟩
      have hz₂' : z.1 ∈ (P h₂).support := by
        rw [← liftWalk_support U (P h₂) (hPsub h₂)]
        exact List.mem_map.mpr ⟨z, hz₂, rfl⟩
      obtain ⟨hA, hB⟩ := hdisj h₁ h₂ hne z.1 hz₁' hz₂'
      exact ⟨hA.imp Subtype.ext Subtype.ext, hB.imp Subtype.ext Subtype.ext⟩
  rcases hsame_side with h1 | h2
  · exact Or.inl (liftSide V₁ hxV₁ hno_cross h1)
  · exact Or.inr (liftSide V₂ hxV₂ hno_cross₂ h2)

/-- **Cut-Vertex Gluing Preserves Planarity**: if `V₁ ∪ V₂ = univ`, `V₁ ∩ V₂ = {x}`, and no edge of
`H` joins `V₁ \ {x}` to `V₂ \ {x}`, then `H` is topologically planar whenever `H[V₁]` and `H[V₂]`
are both topologically planar. -/
theorem isTopologicallyPlanar_of_cutVertex_split [Finite V] {H : SimpleGraph V}
    {V₁ V₂ : Set V} {x : V} (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {x})
    (hno_cross : ∀ u v : V, H.Adj u v → u ∈ V₁ → u ≠ x → v ∈ V₁)
    (hP1 : (H.induce V₁).IsTopologicallyPlanar) (hP2 : (H.induce V₂).IsTopologicallyPlanar) :
    H.IsTopologicallyPlanar := by
  rw [kuratowski_theorem] at hP1 hP2 ⊢
  rw [isKuratowskiPlanar_iff] at hP1 hP2 ⊢
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · have h2K5 : ∀ a b : Fin 5, a ≠ b →
        ∃ p₁ p₂ : (completeGraph (Fin 5)).Walk a b,
          (∀ z : Fin 5, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b) ∧
          (∀ e : Sym2 (Fin 5), e ∈ p₁.edges → e ∉ p₂.edges) := by
      intro a b hab
      obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by
        have hlt : ({a, b} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
          calc ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
            _ < 5 := by decide
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨c, fun h ↦ hc (by simp [h]), fun h ↦ hc (by simp [h])⟩
      let p₁ : (completeGraph (Fin 5)).Walk a b := Walk.cons hab Walk.nil
      let p₂ : (completeGraph (Fin 5)).Walk a b := Walk.cons hca.symm (Walk.cons hcb Walk.nil)
      refine ⟨p₁, p₂, fun z hz1 _ ↦ ?_, fun e he1 he2 ↦ ?_⟩
      · simp only [p₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz1
        exact hz1
      · simp only [p₁, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1
        simp only [p₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at he2
        subst he1
        rcases he2 with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact hcb h1.symm
          · exact hca h1.symm
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact hca h1.symm
          · exact hcb h1.symm
    rcases isTopologicalMinor_induce_of_cutVertex h2K5 hunion hinter hno_cross h5 with h | h
    · exact hP1.1 h
    · exact hP2.1 h
  · have h2K33 : ∀ a b : Fin 3 ⊕ Fin 3, a ≠ b →
        ∃ p₁ p₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk a b,
          (∀ z : Fin 3 ⊕ Fin 3, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b) ∧
          (∀ e : Sym2 (Fin 3 ⊕ Fin 3), e ∈ p₁.edges → e ∉ p₂.edges) := by
      have hex_ne : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i := fun i ↦ by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          let p₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inl i) (Sum.inl j) :=
            Walk.cons (v := Sum.inr 0) (by simp) (Walk.cons (by simp) Walk.nil)
          let p₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inl i) (Sum.inl j) :=
            Walk.cons (v := Sum.inr 1) (by simp) (Walk.cons (by simp) Walk.nil)
          refine ⟨p₁, p₂, fun z hz1 hz2 ↦ ?_, fun e he1 he2 ↦ ?_⟩
          · simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz1 hz2
            rcases hz1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · rcases hz2 with h | h | h <;> simp at h
            · exact Or.inr rfl
          · simp only [p₁, p₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
              List.not_mem_nil, or_false] at he1 he2
            rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
              (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
        | inr j =>
          obtain ⟨i', hi'⟩ := hex_ne i
          obtain ⟨j', hj'⟩ := hex_ne j
          let p₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inl i) (Sum.inr j) :=
            Walk.cons (by simp) Walk.nil
          let p₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inl i) (Sum.inr j) :=
            Walk.cons (v := Sum.inr j') (by simp)
              (Walk.cons (v := Sum.inl i') (by simp) (Walk.cons (by simp) Walk.nil))
          refine ⟨p₁, p₂, fun z hz1 _ ↦ ?_, fun e he1 he2 ↦ ?_⟩
          · simp only [p₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz1
            exact hz1
          · simp only [p₁, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1
            simp only [p₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false] at he2
            subst he1
            rcases he2 with h | h | h
            · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hj' (Sum.inr.inj h2).symm
              · simp at h1
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp at h1
              · exact hj' (Sum.inr.inj h2).symm
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hi' (Sum.inl.inj h1).symm
              · simp at h1
      | inr i =>
        cases b with
        | inl j =>
          obtain ⟨i', hi'⟩ := hex_ne i
          obtain ⟨j', hj'⟩ := hex_ne j
          let p₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inr i) (Sum.inl j) :=
            Walk.cons (by simp) Walk.nil
          let p₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inr i) (Sum.inl j) :=
            Walk.cons (v := Sum.inl j') (by simp)
              (Walk.cons (v := Sum.inr i') (by simp) (Walk.cons (by simp) Walk.nil))
          refine ⟨p₁, p₂, fun z hz1 _ ↦ ?_, fun e he1 he2 ↦ ?_⟩
          · simp only [p₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz1
            exact hz1
          · simp only [p₁, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he1
            simp only [p₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false] at he2
            subst he1
            rcases he2 with h | h | h
            · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hj' (Sum.inl.inj h2).symm
              · simp at h1
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp at h1
              · exact hj' (Sum.inl.inj h2).symm
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hi' (Sum.inr.inj h1).symm
              · simp at h1
        | inr j =>
          let p₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inr i) (Sum.inr j) :=
            Walk.cons (v := Sum.inl 0) (by simp) (Walk.cons (by simp) Walk.nil)
          let p₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inr i) (Sum.inr j) :=
            Walk.cons (v := Sum.inl 1) (by simp) (Walk.cons (by simp) Walk.nil)
          refine ⟨p₁, p₂, fun z hz1 hz2 ↦ ?_, fun e he1 he2 ↦ ?_⟩
          · simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz1 hz2
            rcases hz1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · rcases hz2 with h | h | h <;> simp at h
            · exact Or.inr rfl
          · simp only [p₁, p₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
              List.not_mem_nil, or_false] at he1 he2
            rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
              (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
    rcases isTopologicalMinor_induce_of_cutVertex h2K33 hunion hinter hno_cross h33 with h | h
    · exact hP1.2 h
    · exact hP2.2 h

/-- Every finite simple graph on at most `4` vertices is topologically planar. -/
theorem isTopologicallyPlanar_of_card_le_four [Finite V] {H : SimpleGraph V}
    (h4 : Nat.card V ≤ 4) : H.IsTopologicallyPlanar := by
  by_contra hnot
  have h5 := five_le_natCard_of_not_isTopologicallyPlanar hnot
  omega

end CutVertexGluing

/-! ### 2. Connected-to-2-Connected Trémaux Reduction -/

section TwoConnReduction

universe u

variable {V : Type u}

/-- The **2-connected Trémaux core** property: root `r` has a unique child in `(T, r)`, and every
child `c` of a non-root vertex `x ≠ r` has at least one cotree return edge from `sector r c` to a
strict ancestor of `x`. -/
def IsTwoConnTremaux (H T : SimpleGraph V) (r : V) (hTr : IsTremauxTree H r T) : Prop :=
  (∃! c : V, hTr.isTree.IsChild r r c) ∧
  ∀ x c : V, x ≠ r → hTr.isTree.IsChild r x c →
    ∃ e : H.edgeSet, e.1 ∉ T.edgeSet ∧
      hTr.isTree.IsAncestor r c (tremauxTgt hTr e) ∧
      TreeLt hTr.isTree r (tremauxSrc hTr e) x

theorem isTwoConnTremaux_iff {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) :
    IsTwoConnTremaux H T r hTr ↔
      (∃! c : V, hTr.isTree.IsChild r r c) ∧
      ∀ x c : V, x ≠ r → hTr.isTree.IsChild r x c →
        ∃ e : H.edgeSet, e.1 ∉ T.edgeSet ∧
          hTr.isTree.IsAncestor r c (tremauxTgt hTr e) ∧
          TreeLt hTr.isTree r (tremauxSrc hTr e) x :=
  Iff.rfl

/-- Auxiliary: if `T.induce U` is a tree rooted at `rU : U` whose ancestor order agrees with
`(T, r)` on `U`, and `U` is closed under meets of its elements in `(T, r)`, then `T.induce U` is
a Trémaux tree of `H.induce U` and any valid LR coloring of `(H, T, r)` restricts to a valid LR
coloring of `(H.induce U, T.induce U, rU)`. -/
private lemma restrict_lrColoring_induce [Finite V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {U : Set V} {rU : U}
    (hTU_tree : (T.induce U).IsTree)
    (hanc_iff : ∀ a b : U, hTU_tree.IsAncestor rU a b ↔ hTr.isTree.IsAncestor r a.1 b.1)
    (hmeet_closed : ∀ a b : U, treeMeet hTr.isTree r a.1 b.1 ∈ U)
    {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col) :
    ∃ hTrU : IsTremauxTree (H.induce U) rU (T.induce U),
      ∃ colU : (H.induce U).edgeSet → Bool, IsValidLRColoring hTrU colU := by
  have hT := hTr.isTree
  have hTrU : IsTremauxTree (H.induce U) rU (T.induce U) := by
    refine isTremauxTree_iff.mpr ⟨fun a b hab ↦ hTr.le hab, hTU_tree, fun a b hab ↦ ?_⟩
    rcases hTr.ancestor_or_ancestor hab with h1 | h2
    · exact Or.inl ((hanc_iff a b).mpr h1)
    · exact Or.inr ((hanc_iff b a).mpr h2)
  have hlt_iff : ∀ a b : U, TreeLt hTU_tree rU a b ↔ TreeLt hT r a.1 b.1 := fun a b ↦ by
    rw [treeLt_iff, treeLt_iff, hanc_iff]
    exact and_congr_right fun _ ↦ Subtype.coe_ne_coe.symm
  have hmeet_eq : ∀ a b : U, (treeMeet hTU_tree rU a b).1 = treeMeet hT r a.1 b.1 := fun a b ↦ by
    apply hT.isAncestor_antisymm
    · exact (isAncestor_treeMeet_iff hT).mpr
        ⟨(hanc_iff _ a).mp (treeMeet_isAncestor_left hTU_tree rU a b),
         (hanc_iff _ b).mp (treeMeet_isAncestor_right hTU_tree rU a b)⟩
    · let mU : U := ⟨treeMeet hT r a.1 b.1, hmeet_closed a b⟩
      have hm_le : hTU_tree.IsAncestor rU mU (treeMeet hTU_tree rU a b) :=
        (isAncestor_treeMeet_iff hTU_tree).mpr
          ⟨(hanc_iff mU a).mpr (treeMeet_isAncestor_left hT r a.1 b.1),
           (hanc_iff mU b).mpr (treeMeet_isAncestor_right hT r a.1 b.1)⟩
      exact (hanc_iff mU _).mp hm_le
  -- Push an edge of `H.induce U` forward to `H`.
  let mapEdge : (H.induce U).edgeSet → H.edgeSet := fun e ↦
    ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'⟩
  have hmap_cotree : ∀ e : (H.induce U).edgeSet,
      e.1 ∉ (T.induce U).edgeSet → (mapEdge e).1 ∉ T.edgeSet := by
    intro e he
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ a b => exact he
  have hmap_src_tgt : ∀ e : (H.induce U).edgeSet,
      (tremauxSrc hTrU e).1 = tremauxSrc hTr (mapEdge e) ∧
      (tremauxTgt hTrU e).1 = tremauxTgt hTr (mapEdge e) := by
    intro e
    have heq : (mapEdge e).1 = s((tremauxSrc hTrU e).1, (tremauxTgt hTrU e).1) := by
      dsimp only [mapEdge]
      rw [← tremauxSrc_tgt_eq hTrU e]
      rfl
    have hanc : hT.IsAncestor r (tremauxSrc hTrU e).1 (tremauxTgt hTrU e).1 :=
      (hanc_iff _ _).mp (tremauxSrc_lt_tgt hTrU e).isAncestor
    obtain ⟨hs, ht⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr heq hanc
    exact ⟨hs.symm, ht.symm⟩
  let colU : (H.induce U).edgeSet → Bool := fun e ↦ col (mapEdge e)
  refine ⟨hTrU, colU, (isValidLRColoring_iff hTrU colU).mpr ⟨?_, ?_⟩⟩
  · intro α β hP1
    rcases (isTAlike_iff hTrU).mp hP1 with ⟨hα, hβ, γ, hγ, hγα, hαβ, hβm3, hm3m2⟩
    refine ((isValidLRColoring_iff hTr col).mp hcol).1 (mapEdge α) (mapEdge β)
      ((isTAlike_iff hTr).mpr ⟨hmap_cotree α hα, hmap_cotree β hβ, mapEdge γ, hmap_cotree γ hγ,
        ?_, ?_, ?_, ?_⟩)
    · rw [← (hmap_src_tgt γ).1, ← (hmap_src_tgt α).1]; exact (hlt_iff _ _).mp hγα
    · rw [← (hmap_src_tgt α).1, ← (hmap_src_tgt β).1]; exact (hanc_iff _ _).mp hαβ
    · rw [← (hmap_src_tgt β).1, ← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2,
        ← (hmap_src_tgt γ).2, ← hmeet_eq, ← hmeet_eq]
      exact (hlt_iff _ _).mp hβm3
    · rw [← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2, ← (hmap_src_tgt γ).2,
        ← hmeet_eq, ← hmeet_eq, ← hmeet_eq]
      exact (hlt_iff _ _).mp hm3m2
  · intro α β hOpp
    refine ((isValidLRColoring_iff hTr col).mp hcol).2 (mapEdge α) (mapEdge β) ?_
    rcases (isTOpposite_iff hTrU).mp hOpp with hP2 | hP3
    · rcases (isTOppositeP2_iff hTrU).mp hP2 with ⟨hα, hβ, γ, hγ, hγα, hαβ, hβm3, hm3mβγ⟩
      refine (isTOpposite_iff hTr).mpr (Or.inl ((isTOppositeP2_iff hTr).mpr
        ⟨hmap_cotree α hα, hmap_cotree β hβ, mapEdge γ, hmap_cotree γ hγ, ?_, ?_, ?_, ?_⟩))
      · rw [← (hmap_src_tgt γ).1, ← (hmap_src_tgt α).1]; exact (hlt_iff _ _).mp hγα
      · rw [← (hmap_src_tgt α).1, ← (hmap_src_tgt β).1]; exact (hlt_iff _ _).mp hαβ
      · rw [← (hmap_src_tgt β).1, ← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2,
          ← (hmap_src_tgt γ).2, ← hmeet_eq, ← hmeet_eq]
        exact (hlt_iff _ _).mp hβm3
      · rw [← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2, ← (hmap_src_tgt γ).2,
          ← hmeet_eq, ← hmeet_eq]
        exact (hlt_iff _ _).mp hm3mβγ
    · rcases (isTOppositeP3_iff hTrU).mp hP3 with
        ⟨hα, hβ, γ, δ, hγ, hδ, hγδ, hγα, hαβ, hαm2, hm2αγ, hm2βδ⟩
      refine (isTOpposite_iff hTr).mpr (Or.inr ((isTOppositeP3_iff hTr).mpr
        ⟨hmap_cotree α hα, hmap_cotree β hβ, mapEdge γ, mapEdge δ,
          hmap_cotree γ hγ, hmap_cotree δ hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      · rw [← (hmap_src_tgt γ).1, ← (hmap_src_tgt δ).1, hγδ]
      · rw [← (hmap_src_tgt γ).1, ← (hmap_src_tgt α).1]; exact (hlt_iff _ _).mp hγα
      · rw [← (hmap_src_tgt α).1, ← (hmap_src_tgt β).1, hαβ]
      · rw [← (hmap_src_tgt α).1, ← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2, ← hmeet_eq]
        exact (hlt_iff _ _).mp hαm2
      · rw [← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2, ← (hmap_src_tgt γ).2,
          ← hmeet_eq, ← hmeet_eq]
        exact (hlt_iff _ _).mp hm2αγ
      · rw [← (hmap_src_tgt α).2, ← (hmap_src_tgt β).2, ← (hmap_src_tgt δ).2,
          ← hmeet_eq, ← hmeet_eq]
        exact (hlt_iff _ _).mp hm2βδ

private lemma mem_support_tail_of_ne {G : SimpleGraph V} {u v z : V} (p : G.Walk u v)
    (hz : z ∈ p.support) (hzu : z ≠ u) : z ∈ p.support.tail := by
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hzu hz).elim
  | cons _ _ =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    simp only [Walk.support_cons, List.tail_cons]
    exact hz.resolve_left hzu

/-- Auxiliary: for a child `c` of `x` in `(T, r)`, `T` induced on `V₁ = insert x (sector r c)` is
a tree rooted at `x` whose ancestor order agrees with `(T, r)` and which is closed under meets. -/
private lemma sector_insert_tree_data [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r x c : V}
    (hxc : hT.IsChild r x c) :
    let V₁ : Set V := insert x (hT.sector r c)
    ∃ hT₁ : (T.induce V₁).IsTree,
      (∀ a b : V₁, hT₁.IsAncestor ⟨x, Or.inl rfl⟩ a b ↔ hT.IsAncestor r a.1 b.1) ∧
      (∀ a b : V₁, treeMeet hT r a.1 b.1 ∈ V₁) := by
  intro V₁
  have hx_anc_V₁ : ∀ u ∈ V₁, hT.IsAncestor r x u := by
    rintro u (hu | hu)
    · rw [hu]; exact hT.isAncestor_refl r x
    · exact hT.isAncestor_trans hxc.isAncestor hu
  have hpath_in_V₁ : ∀ b : V₁, ∀ z ∈ (hT.uniquePath x b.1).support, z ∈ V₁ := by
    intro b z hz
    rcases b.2 with hb_eq | hb_sec
    · rw [hb_eq, hT.uniquePath_self, Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl hz
    · -- `uniquePath x b.1 = cons (hxc.adj) (uniquePath c b.1)`.
      have hxb_eq : hT.uniquePath x b.1 = Walk.cons hxc.adj (hT.uniquePath c b.1) := by
        refine (hT.uniquePath_eq_of_isPath ?_).symm
        refine Walk.IsPath.cons (hT.uniquePath_isPath c b.1) fun hx_mem ↦ ?_
        have hlen := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_mem
        have hxc_d : T.dist x c = 1 := T.dist_eq_one_iff_adj.mpr hxc.adj
        have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hxc.isAncestor
        have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hb_sec
        have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hxc.isAncestor hb_sec)
        omega
      rw [hxb_eq, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl rfl
      · right
        -- `z` lies on `uniquePath c b.1`, which is the suffix of `uniquePath r b.1` after `c`.
        have hrb : hT.uniquePath r b.1 = (hT.uniquePath r c).append (hT.uniquePath c b.1) :=
          (hT.uniquePath_append_of_mem_support hb_sec).symm
        have hzc : hT.IsAncestor r c z := by
          have hz_rb : z ∈ (hT.uniquePath r b.1).support := by
            rw [hrb, Walk.support_append, List.mem_append]
            by_cases hzc_eq : z = c
            · exact Or.inl (hzc_eq ▸ Walk.end_mem_support _)
            · exact Or.inr (mem_support_tail_of_ne (hT.uniquePath c b.1) hz' hzc_eq)
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hb_sec
          have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz'
          have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_rb
          exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        exact hzc
  have hT₁_conn : (T.induce V₁).Connected := by
    refine @Connected.mk _ (T.induce V₁) (fun a b ↦ ?_) ⟨⟨x, Or.inl rfl⟩⟩
    have ha : (T.induce V₁).Reachable ⟨x, Or.inl rfl⟩ a :=
      ⟨liftWalk V₁ (hT.uniquePath x a.1) (hpath_in_V₁ a)⟩
    have hb : (T.induce V₁).Reachable ⟨x, Or.inl rfl⟩ b :=
      ⟨liftWalk V₁ (hT.uniquePath x b.1) (hpath_in_V₁ b)⟩
    exact ha.symm.trans hb
  have hT₁_acyc : (T.induce V₁).IsAcyclic := by
    intro v p hp
    exact hT.isAcyclic (p.map (Embedding.induce (G := T) V₁).toHom)
      (hp.map (Embedding.induce (G := T) V₁).inj')
  have hT₁ : (T.induce V₁).IsTree := ⟨hT₁_conn, hT₁_acyc⟩
  refine ⟨hT₁, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · -- `hT₁.uniquePath ⟨x, _⟩ b` is `liftWalk V₁ (hT.uniquePath x b.1) _`.
    have hq_eq : hT₁.uniquePath ⟨x, Or.inl rfl⟩ b =
        liftWalk V₁ (hT.uniquePath x b.1) (hpath_in_V₁ b) :=
      (hT₁.uniquePath_eq_of_isPath
        (liftWalk_isPath V₁ (hT.uniquePath x b.1) (hpath_in_V₁ b)
          (hT.uniquePath_isPath x b.1))).symm
    have hmem_iff : a ∈ (hT₁.uniquePath ⟨x, Or.inl rfl⟩ b).support ↔
        a.1 ∈ (hT.uniquePath x b.1).support := by
      rw [hq_eq]
      constructor
      · intro h
        rw [← liftWalk_support V₁ (hT.uniquePath x b.1) (hpath_in_V₁ b)]
        exact List.mem_map.mpr ⟨a, h, rfl⟩
      · intro h
        rw [← liftWalk_support V₁ (hT.uniquePath x b.1) (hpath_in_V₁ b)] at h
        obtain ⟨u, hu, hEq⟩ := List.mem_map.mp h
        exact (Subtype.ext hEq) ▸ hu
    rw [IsTree.isAncestor_def, hmem_iff, IsTree.isAncestor_def]
    have hrb : hT.uniquePath r b.1 = (hT.uniquePath r x).append (hT.uniquePath x b.1) :=
      (hT.uniquePath_append_of_mem_support (hx_anc_V₁ b.1 b.2)).symm
    rw [hrb, Walk.support_append, List.mem_append]
    constructor
    · intro h
      by_cases hax : a.1 = x
      · exact Or.inl (hax ▸ Walk.end_mem_support _)
      · exact Or.inr (mem_support_tail_of_ne (hT.uniquePath x b.1) h hax)
    · rintro (h1 | h2)
      · -- `a.1 ∈ (uniquePath r x).support` means `a.1 ≼ x`; since `a.1 ∈ V₁`, `a.1 = x`.
        have ha_eq : a.1 = x := hT.isAncestor_antisymm h1 (hx_anc_V₁ a.1 a.2)
        rw [ha_eq]; exact Walk.start_mem_support _
      · exact List.mem_of_mem_tail h2
  · have hx_m : hT.IsAncestor r x (treeMeet hT r a.1 b.1) :=
      (isAncestor_treeMeet_iff hT).mpr ⟨hx_anc_V₁ a.1 a.2, hx_anc_V₁ b.1 b.2⟩
    by_cases hmx : treeMeet hT r a.1 b.1 = x
    · exact Or.inl hmx
    · right
      have ha_sec : a.1 ∈ hT.sector r c := by
        rcases a.2 with ha_eq | ha_sec
        · exfalso
          exact hmx (hT.isAncestor_antisymm
            (ha_eq ▸ treeMeet_isAncestor_left hT r a.1 b.1) hx_m)
        · exact ha_sec
      obtain ⟨c', ⟨hc', hc'_m⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hx_m, hmx⟩
      have hc'_a : hT.IsAncestor r c' a.1 :=
        hT.isAncestor_trans hc'_m (treeMeet_isAncestor_left hT r a.1 b.1)
      have ha_ne_x : a.1 ≠ x := fun h ↦ hxc.ne (hT.isAncestor_antisymm hxc.isAncestor (h ▸ ha_sec))
      obtain ⟨u, _, hu⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hx_anc_V₁ a.1 a.2, ha_ne_x⟩
      have hc'_eq : c' = c := (hu c' ⟨hc', hc'_a⟩).trans (hu c ⟨hxc, ha_sec⟩).symm
      exact hc'_eq ▸ hc'_m

/-- Auxiliary: for any `c ≠ r` in `(T, r)`, `T` induced on `V₂ = (sector r c)ᶜ` is a tree rooted
at `r` whose ancestor order agrees with `(T, r)` and which is closed under meets. -/
private lemma sector_compl_tree_data [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r c : V}
    (hcr : c ≠ r) :
    let V₂ : Set V := (hT.sector r c)ᶜ
    have hrV₂ : r ∈ V₂ := fun hr ↦ hcr (hT.isAncestor_root_iff.mp hr)
    ∃ hT₂ : (T.induce V₂).IsTree,
      (∀ a b : V₂, hT₂.IsAncestor ⟨r, hrV₂⟩ a b ↔ hT.IsAncestor r a.1 b.1) ∧
      (∀ a b : V₂, treeMeet hT r a.1 b.1 ∈ V₂) := by
  intro V₂ hrV₂
  have hpath_in_V₂ : ∀ b : V₂, ∀ z ∈ (hT.uniquePath r b.1).support, z ∈ V₂ := by
    intro b z hz hz_sec
    exact b.2 (hT.isAncestor_trans hz_sec hz)
  have hT₂_conn : (T.induce V₂).Connected := by
    refine @Connected.mk _ (T.induce V₂) (fun a b ↦ ?_) ⟨⟨r, hrV₂⟩⟩
    have ha : (T.induce V₂).Reachable ⟨r, hrV₂⟩ a :=
      ⟨liftWalk V₂ (hT.uniquePath r a.1) (hpath_in_V₂ a)⟩
    have hb : (T.induce V₂).Reachable ⟨r, hrV₂⟩ b :=
      ⟨liftWalk V₂ (hT.uniquePath r b.1) (hpath_in_V₂ b)⟩
    exact ha.symm.trans hb
  have hT₂_acyc : (T.induce V₂).IsAcyclic := by
    intro v p hp
    exact hT.isAcyclic (p.map (Embedding.induce (G := T) V₂).toHom)
      (hp.map (Embedding.induce (G := T) V₂).inj')
  have hT₂ : (T.induce V₂).IsTree := ⟨hT₂_conn, hT₂_acyc⟩
  refine ⟨hT₂, fun a b ↦ ?_, fun a b hmem ↦ a.2
    (hT.isAncestor_trans hmem (treeMeet_isAncestor_left hT r a.1 b.1))⟩
  have hq_eq : hT₂.uniquePath ⟨r, hrV₂⟩ b =
      liftWalk V₂ (hT.uniquePath r b.1) (hpath_in_V₂ b) :=
    (hT₂.uniquePath_eq_of_isPath
      (liftWalk_isPath V₂ (hT.uniquePath r b.1) (hpath_in_V₂ b) (hT.uniquePath_isPath r b.1))).symm
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, hq_eq]
  constructor
  · intro h
    rw [← liftWalk_support V₂ (hT.uniquePath r b.1) (hpath_in_V₂ b)]
    exact List.mem_map.mpr ⟨a, h, rfl⟩
  · intro h
    rw [← liftWalk_support V₂ (hT.uniquePath r b.1) (hpath_in_V₂ b)] at h
    obtain ⟨u, hu, hEq⟩ := List.mem_map.mp h
    exact (Subtype.ext hEq) ▸ hu

/-- **Connected-to-2-Connected Trémaux Reduction**: if every finite graph on `≥ 4` vertices in the
2-connected Trémaux core `IsTwoConnTremaux` admitting a valid Left-Right coloring is topologically
planar, then *every* finite graph with a Trémaux tree and a valid Left-Right coloring is
topologically planar. -/
theorem isTopologicallyPlanar_of_lrColoring_of_twoConn_base
    (hbase : ∀ {W : Type u} [Finite W] {H' T' : SimpleGraph W} {r' : W}
      (hTr' : IsTremauxTree H' r' T') (col' : H'.edgeSet → Bool),
      4 ≤ Nat.card W → IsTwoConnTremaux H' T' r' hTr' → IsValidLRColoring hTr' col' →
      H'.IsTopologicallyPlanar)
    [Finite V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (col : H.edgeSet → Bool) (hcol : IsValidLRColoring hTr col) :
    H.IsTopologicallyPlanar := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_cases h4 : n ≤ 4
    · exact isTopologicallyPlanar_of_card_le_four (hn ▸ h4)
    have hge5 : 4 ≤ Nat.card V := by omega
    have hT := hTr.isTree
    -- Helper to split at `x` with child `c` and a non-member `w_out ∉ V₁`.
    have doSplit : ∀ (x c w_out : V) (hxc : hT.IsChild r x c),
        w_out ∉ insert x (hT.sector r c) →
        (∀ u v : V, H.Adj u v → u ∈ insert x (hT.sector r c) → u ≠ x →
          v ∈ insert x (hT.sector r c)) →
        H.IsTopologicallyPlanar := by
      intro x c w_out hxc hw_out hno_cross
      let V₁ : Set V := insert x (hT.sector r c)
      let V₂ : Set V := (hT.sector r c)ᶜ
      have hcr : c ≠ r := hxc.ne_root
      have hx_not_sec : x ∉ hT.sector r c := hT.notMem_sector_of_isChild hxc
      have hunion : V₁ ∪ V₂ = Set.univ := by
        ext v; by_cases hv : v ∈ hT.sector r c
        · simp [V₁, V₂, hv]
        · simp [V₁, V₂, hv]
      have hinter : V₁ ∩ V₂ = {x} := by
        ext v; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hsec, hnot⟩
          · rfl
          · exact (hnot hsec).elim
        · rintro rfl; exact ⟨Or.inl rfl, hx_not_sec⟩
      have hlt1 : Nat.card V₁ < n := by
        cases nonempty_fintype V
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt hw_out
      have hlt2 : Nat.card V₂ < n := by
        cases nonempty_fintype V
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := c) (fun hc ↦ hc (hT.isAncestor_refl r c))
      obtain ⟨hT₁, hanc₁, hmeet₁⟩ := sector_insert_tree_data hT hxc
      obtain ⟨hTr₁, col₁, hcol₁⟩ := restrict_lrColoring_induce hTr hT₁ hanc₁ hmeet₁ hcol
      obtain ⟨hT₂, hanc₂, hmeet₂⟩ := sector_compl_tree_data hT hcr
      obtain ⟨hTr₂, col₂, hcol₂⟩ := restrict_lrColoring_induce hTr hT₂ hanc₂ hmeet₂ hcol
      exact isTopologicallyPlanar_of_cutVertex_split hunion hinter hno_cross
        (ih (Nat.card V₁) hlt1 hTr₁ col₁ hcol₁ rfl)
        (ih (Nat.card V₂) hlt2 hTr₂ col₂ hcol₂ rfl)
    -- Check whether `(H, T, r)` satisfies `IsTwoConnTremaux`.
    by_cases h2c : IsTwoConnTremaux H T r hTr
    · exact hbase hTr col hge5 h2c hcol
    · rw [isTwoConnTremaux_iff, not_and_or] at h2c
      rcases h2c with hroot | hret
      · -- Root `r` does not have a unique child; since `|V| ≥ 4`, it has two distinct children.
        have hex_child : ∃ c₁ : V, hT.IsChild r r c₁ := by
          cases nonempty_fintype V
          have hcardF : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
          obtain ⟨v, hvr⟩ : ∃ v : V, v ≠ r := by
            by_contra hall; push Not at hall
            have : Fintype.card V ≤ 1 :=
              Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
            omega
          obtain ⟨c₁, ⟨hc₁, _⟩, -⟩ :=
            hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root r v, hvr⟩
          exact ⟨c₁, hc₁⟩
        obtain ⟨c₁, hc₁⟩ := hex_child
        obtain ⟨c₂, hc₂, hc₂1⟩ : ∃ c₂ : V, hT.IsChild r r c₂ ∧ c₂ ≠ c₁ := by
          by_contra hall; push Not at hall
          exact hroot ⟨c₁, hc₁, fun y hy ↦ hall y hy⟩
        have hc₂_out : c₂ ∉ insert r (hT.sector r c₁) := by
          rintro (hEq | hsec)
          · exact hc₂.ne_root hEq
          · exact Set.disjoint_left.mp
              (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hc₂1.symm) hsec (hT.isAncestor_refl r c₂)
        refine doSplit r c₁ c₂ hc₁ hc₂_out fun u v huv hu hur ↦ ?_
        have hu_sec : hT.IsAncestor r c₁ u := hu.resolve_left hur
        rcases hTr.ancestor_or_ancestor huv with h1 | h2
        · exact Or.inr (hT.isAncestor_trans hu_sec h1)
        · rcases isAncestor_total_of_isAncestor hT hu_sec h2 with hc1_v | hv_c1
          · exact Or.inr hc1_v
          · by_cases hveq : v = c₁
            · exact Or.inr (hveq ▸ hT.isAncestor_refl r c₁)
            · have hv_r : v = r := by
                have hpar := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc₁.ne_root).mp hv_c1
                have hp_eq : hT.treeParent r c₁ = r := hT.isAncestor_treeParent_of_isChild hc₁
                rw [hp_eq] at hpar
                exact hT.isAncestor_root_iff.mp (hpar.resolve_left hveq)
              exact Or.inl hv_r
      · -- Some non-root `x ≠ r` has a child `c` with no cotree return strictly below `x`.
        push Not at hret
        obtain ⟨x, c, hxr, hxc, hno_ret⟩ := hret
        have hr_out : r ∉ insert x (hT.sector r c) := by
          rintro (hEq | hsec)
          · exact hxr hEq.symm
          · exact hxc.ne_root (hT.isAncestor_root_iff.mp hsec)
        refine doSplit x c r hxc hr_out fun u v huv hu hux ↦ ?_
        have hu_sec : hT.IsAncestor r c u := hu.resolve_left hux
        rcases hTr.ancestor_or_ancestor huv with h1 | h2
        · exact Or.inr (hT.isAncestor_trans hu_sec h1)
        · rcases isAncestor_total_of_isAncestor hT hu_sec h2 with hc_v | hv_c
          · exact Or.inr hc_v
          · by_cases hveq : v = c
            · exact Or.inr (hveq ▸ hT.isAncestor_refl r c)
            · have hv_le_x : hT.IsAncestor r v x := by
                have hpar := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxc.ne_root).mp hv_c
                rw [hT.isAncestor_treeParent_of_isChild hxc] at hpar
                exact hpar.resolve_left hveq
              by_cases hvx : v = x
              · exact Or.inl hvx
              · exfalso
                -- `e = {v, u}` is a cotree edge with `src e = v ≺ x` and `tgt e = u ∈ sector r c`.
                let e : H.edgeSet := ⟨s(v, u), huv.symm⟩
                obtain ⟨hsrc, htgt⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr (e := e) rfl h2
                have hcot : e.1 ∉ T.edgeSet := by
                  intro hTadj
                  change T.Adj v u at hTadj
                  have hchild_vu : hT.IsChild r v u := ⟨hTadj, h2⟩
                  have hpar_u : hT.treeParent r u = v :=
                    hT.isAncestor_treeParent_of_isChild hchild_vu
                  by_cases huc : u = c
                  · subst huc
                    exact hvx (hpar_u.symm.trans (hT.isAncestor_treeParent_of_isChild hxc))
                  · have hu_ne_r : u ≠ r := fun hr ↦
                      hxc.ne_root (hT.isAncestor_root_iff.mp (hr ▸ hu_sec))
                    have hc_le_v : hT.IsAncestor r c v := by
                      have hpar := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hu_ne_r).mp hu_sec
                      rw [hpar_u] at hpar
                      exact hpar.resolve_left (Ne.symm huc)
                    exact hveq (hT.isAncestor_antisymm hv_c hc_le_v)
                exact hno_ret e hcot (htgt ▸ hu_sec)
                  ((treeLt_iff hT).mpr ⟨hsrc ▸ hv_le_x, hsrc ▸ hvx⟩)

end TwoConnReduction

end Papers.arxiv_1804_07143
