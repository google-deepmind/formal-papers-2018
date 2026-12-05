module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic
import Papers.arxiv_1809_07214.PlanarTriangulate
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Tree Fundamental-Cycle Separator for Bounded-Radius Planar Graphs

Proves `exists_weighted_separator_of_radius`: every connected Wagner-planar graph on `≥ 4` vertices
of BFS radius `≤ R` with nonnegative vertex weights admits a `2/3`-balanced separator of size at
most `2 R + 2`, via Euler's formula and a centroid edge of the degree-`≤ 3` dual tree.
-/

namespace Papers.arxiv_1809_07214

public section

/-! ### 1. Tree Edge-Count, Edge-Splitting, and Weighted Centroid Lemmas -/

private lemma connected_card_edgeFinset_ge_and_acyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 ∧
    (G.edgeFinset.card + 1 = Fintype.card V → G.IsAcyclic) := by
  classical
  suffices h : ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.Connected →
      Fintype.card V ≤ m + 1 ∧ (m + 1 = Fintype.card V → G.IsAcyclic) from
    h G.edgeFinset.card G rfl hconn
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ hm hconn
    by_cases hacyc : G.IsAcyclic
    · have htree_card : G.edgeFinset.card + 1 = Fintype.card V :=
        (SimpleGraph.IsTree.mk hconn hacyc).card_edgeFinset
      exact ⟨by omega, fun _ => hacyc⟩
    · rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hacyc
      obtain ⟨v, c, hc⟩ := hacyc
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | @cons _ w _ hvw q =>
        let e : Sym2 V := s(v, w)
        let G' := G.deleteEdges {e}
        have hG'_conn : G'.Connected := by
          let : Nonempty V := hconn.nonempty
          refine SimpleGraph.Connected.mk fun x y => ?_
          have hq_in : G'.Reachable w v := by
            have hnot_in : e ∉ q.edges := by
              have hnd := hc.edges_nodup
              rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1
            exact ⟨q.toDeleteEdges {e} (fun e' he' hmem => hnot_in (by simpa using hmem ▸ he'))⟩
          obtain ⟨p⟩ := hconn x y
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b d hab p' ihp =>
            by_cases heq : s(a, b) = e
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hq_in.symm.trans ihp
              · exact hq_in.trans ihp
            · have hadj' : G'.Adj a b :=
                SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa [e] using heq⟩
              exact hadj'.reachable.trans ihp
        have hm' : G'.edgeFinset.card + 1 = m := by
          have he_mem : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
          have heq_fs : G'.edgeFinset = G.edgeFinset.erase e := by
            ext x
            simp only [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
              Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase]
            tauto
          rw [heq_fs, Finset.card_erase_add_one he_mem, hm]
        have hIH := (ih G'.edgeFinset.card (by omega) G' rfl hG'_conn).1
        exact ⟨by omega, fun h => by omega⟩

private lemma tree_split_edge {V : Type*} [Finite V]
    (T : SimpleGraph V) (hacyc : T.IsAcyclic)
    {u v : V} (huv : T.Adj u v) :
    ∃ A : Finset V, u ∈ A ∧ v ∉ A ∧
      ∀ x y : V, T.Adj x y → x ∈ A → y ∉ A → x = u ∧ y = v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let T' := T.deleteEdges {s(u, v)}
  let A : Finset V := Finset.univ.filter fun x => T'.Reachable u x
  have huA : u ∈ A := by simp [A]
  have hvA : v ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ⟨p⟩
    let p_T := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
    let q := p_T.toPath
    have hnot_e : s(u, v) ∉ q.1.edges := by
      intro hmem
      have h1 : s(u, v) ∈ p_T.edges := SimpleGraph.Walk.edges_toPath_subset_edges p_T hmem
      rw [SimpleGraph.Walk.edges_map] at h1
      rcases List.mem_map.mp h1 with ⟨e', he', heq⟩
      have h2 := p.edges_subset_edgeSet he'
      have h3 : e' = s(u, v) := by
        induction e' using Sym2.ind with | _ a b => simpa using heq
      rw [h3] at h2
      exact (SimpleGraph.deleteEdges_adj.mp h2).2 rfl
    have hcyc : (SimpleGraph.Walk.cons huv.symm q.1).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff q.1 huv.symm).mpr
        ⟨q.2, by simpa [Sym2.eq_swap] using hnot_e⟩
    exact hacyc _ hcyc
  refine ⟨A, huA, hvA, fun x y hxy hx hy => ?_⟩
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_cases he : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hvA (by simpa [A] using hx)).elim
  · exfalso; apply hy
    have hadj' : T'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
    exact hx.trans hadj'.reachable

private lemma tree_split_edge_unique {V : Type*}
    (T : SimpleGraph V) (hconn : T.Connected)
    {c u : V} (hcu : T.Adj c u) {A B : Finset V}
    (huA : u ∈ A) (hcA : c ∉ A) (hcutA : ∀ x y, T.Adj x y → x ∈ A → y ∉ A → x = u ∧ y = c)
    (huB : u ∈ B) (hcB : c ∉ B) (hcutB : ∀ x y, T.Adj x y → x ∈ B → y ∉ B → x = u ∧ y = c) :
    A = B := by
  classical
  have hmem_iff : ∀ (S : Finset V), u ∈ S → c ∉ S →
      (∀ a b, T.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = c) →
      ∀ x : V, x ∈ S ↔ (T.deleteEdges {s(c, u)}).Reachable u x := by
    intro S huS hcS hScut x
    constructor
    · intro hxS
      obtain ⟨p⟩ := hconn u x
      let q := p.toPath
      have hnot : s(c, u) ∉ q.1.edges := by
        intro hmem
        have hcross : ∀ {a b : V} (w' : T.Walk a b), a ∉ S → b ∈ S →
            ∃ p₁ p₂ : V, s(p₁, p₂) ∈ w'.edges ∧ p₁ ∉ S ∧ p₂ ∈ S := by
          intro a b w'
          induction w' with
          | nil => intro ha hb; exact (ha hb).elim
          | @cons r s t hrs w'' ih =>
            intro hr ht
            by_cases hs : s ∈ S
            · exact ⟨r, s, List.mem_cons_self, hr, hs⟩
            · obtain ⟨p₁, p₂, hp, h1, h2⟩ := ih hs ht
              exact ⟨p₁, p₂, List.mem_cons_of_mem _ hp, h1, h2⟩
        cases hq : q.1 with
        | nil => rw [hq] at hmem; cases hmem
        | @cons _ y _ huy q' =>
          have hnd := q.2.edges_nodup
          rw [hq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          by_cases hyc : y = c
          · subst hyc
            obtain ⟨p₁, p₂, hp, h1, h2⟩ := hcross q' hcS hxS
            have h21 : T.Adj p₂ p₁ := (q'.edges_subset_edgeSet hp).symm
            obtain ⟨rfl, rfl⟩ := hScut p₂ p₁ h21 h2 h1
            rw [Sym2.eq_swap] at hp
            exact hnd.1 hp
          · have hne : s(u, y) ≠ s(c, u) := by
              intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hcu.ne h1.symm
              · exact hyc h2
            rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            have hmem' : s(c, u) ∈ q'.edges := hmem.resolve_left hne.symm
            have hu_in : u ∈ q'.support :=
              SimpleGraph.Walk.mem_support_of_mem_edges hmem' (Sym2.mem_mk_right c u)
            have hndv := q.2.support_nodup
            rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hndv
            exact hndv.1 hu_in
      exact ⟨q.1.toDeleteEdges {s(c, u)} (fun e' he' h => hnot (by simpa using h ▸ he'))⟩
    · rintro ⟨p⟩
      have hstep : ∀ {a b : V}, (T.deleteEdges {s(c, u)}).Walk a b → a ∈ S → b ∈ S := by
        intro a b w'
        induction w' with
        | nil => exact id
        | @cons r s t hrs _ ih =>
          intro hr; apply ih
          by_contra hs
          obtain ⟨rfl, rfl⟩ := hScut r s (SimpleGraph.deleteEdges_adj.mp hrs).1 hr hs
          exact (SimpleGraph.deleteEdges_adj.mp hrs).2 (Set.mem_singleton_iff.mpr Sym2.eq_swap)
      exact hstep p huS
  ext x
  rw [hmem_iff A huA hcA hcutA, hmem_iff B huB hcB hcutB]

private lemma tree_exists_weighted_centroid {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hconn : T.Connected) (hacyc : T.IsAcyclic)
    (w : V → ℝ) :
    ∃ c : V, ∀ u : V, T.Adj c u →
      ∀ A : Finset V, u ∈ A → c ∉ A →
        (∀ x y, T.Adj x y → x ∈ A → y ∉ A → x = u ∧ y = c) →
        ∑ x ∈ A, w x ≤ (∑ x : V, w x) / 2 := by
  classical
  let W := ∑ x : V, w x
  let sideOf (a b : V) (hab : T.Adj a b) : Finset V :=
    (tree_split_edge T hacyc hab.symm).choose
  have hside_spec : ∀ {a b : V} (hab : T.Adj a b),
      b ∈ sideOf a b hab ∧ a ∉ sideOf a b hab ∧
      ∀ x y, T.Adj x y → x ∈ sideOf a b hab → y ∉ sideOf a b hab → x = b ∧ y = a :=
    fun hab => (tree_split_edge T hacyc hab.symm).choose_spec
  have hcomp : ∀ {a b : V} (hab : T.Adj a b), Disjoint (sideOf a b hab) (sideOf b a hab.symm) ∧
      sideOf a b hab ∪ sideOf b a hab.symm = Finset.univ := by
    intro a b hab
    have h1 := hside_spec hab
    have h2 := hside_spec hab.symm
    have hA_eq : (sideOf a b hab)ᶜ = sideOf b a hab.symm :=
      tree_split_edge_unique T hconn hab.symm (by simp [h1.2.1]) (by simp [h1.1])
        (fun x y hxy hx hy => by
          simp only [Finset.mem_compl] at hx hy; push Not at hy
          obtain ⟨rfl, rfl⟩ := h1.2.2 y x hxy.symm hy hx; exact ⟨rfl, rfl⟩)
        h2.1 h2.2.1 h2.2.2
    rw [← hA_eq]
    exact ⟨disjoint_compl_right, Finset.union_compl _⟩
  by_contra hnone
  push Not at hnone
  have hnext : ∀ v : V, ∃ u : V, ∃ huv : T.Adj v u, W / 2 < ∑ x ∈ sideOf v u huv, w x := by
    intro v
    obtain ⟨u, huv, A, huA, hvA, hcut, hgt⟩ := hnone v
    have hsp := hside_spec huv
    rw [tree_split_edge_unique T hconn huv huA hvA hcut hsp.1 hsp.2.1 hsp.2.2] at hgt
    exact ⟨u, huv, hgt⟩
  choose nxt hnxt_adj hnxt_gt using hnext
  have hno_back : ∀ v : V, nxt (nxt v) ≠ v := by
    intro v heq
    have h1 := hnxt_gt v
    have h2 := hnxt_gt (nxt v)
    have hsum : ∑ x ∈ sideOf v (nxt v) (hnxt_adj v), w x +
        ∑ x ∈ sideOf (nxt v) v (hnxt_adj v).symm, w x = W := by
      have hc := hcomp (hnxt_adj v)
      rw [← Finset.sum_union hc.1, hc.2]
    have hside_eq : sideOf (nxt v) (nxt (nxt v)) (hnxt_adj (nxt v)) =
        sideOf (nxt v) v (hnxt_adj v).symm := by
      have hsp1 := hside_spec (hnxt_adj (nxt v))
      have hsp2 := hside_spec (hnxt_adj v).symm
      set A1 := sideOf (nxt v) (nxt (nxt v)) (hnxt_adj (nxt v))
      have h1 : v ∈ A1 := by
        have := hsp1.1; rw [heq] at this; exact this
      exact tree_split_edge_unique T hconn (hnxt_adj v).symm
        h1 hsp1.2.1
        (fun x y hxy hx hy => by
          obtain ⟨rfl, rfl⟩ := hsp1.2.2 x y hxy hx hy
          exact ⟨heq, rfl⟩)
        hsp2.1 hsp2.2.1 hsp2.2.2
    rw [hside_eq] at h2
    linarith
  obtain ⟨v₀⟩ := hconn.nonempty
  let seq : ℕ → V := fun k => nxt^[k] v₀
  have hseq_path : ∀ k : ℕ, ∃ p : T.Walk v₀ (seq k), p.IsPath ∧
      (∀ i ≤ k, seq i ∈ p.support) ∧
      (∀ i < k, seq i ≠ seq k) ∧
      (0 < k → ∀ x, T.Adj (seq k) x → x ∈ p.support → x = seq (k - 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨.nil, .nil, fun i hi => ?_, fun i hi => by omega, fun h => by omega⟩
      obtain rfl : i = 0 := by omega
      simp [seq]
    | succ k ih =>
      obtain ⟨p, hp, hmem, _, hprev⟩ := ih
      have hadj : T.Adj (seq k) (seq (k + 1)) := by
        simpa [seq, Function.iterate_succ_apply'] using hnxt_adj (seq k)
      have hnot_in : seq (k + 1) ∉ p.support := by
        intro hin
        cases k with
        | zero =>
          dsimp only [seq, Function.iterate_zero_apply] at p hp hadj hin
          have hsup : p.support = [v₀] := by
            cases p with
            | nil => rfl
            | @cons _ y _ _ q =>
              have hnd := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact (hnd.1 q.end_mem_support).elim
          rw [hsup, List.mem_singleton] at hin
          exact hadj.ne hin.symm
        | succ k' =>
          have h1 := hprev (by omega) (seq (k' + 2)) hadj hin
          have hnb := hno_back (seq k')
          simp only [seq, Function.iterate_succ_apply', Nat.add_sub_cancel] at h1 hnb
          exact hnb h1
      let p' : T.Walk v₀ (seq (k + 1)) := p.append (.cons hadj .nil)
      have hp' : p'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
        rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnot_in ha
      refine ⟨p', hp', fun i hi => ?_, fun i hi heq => ?_, fun _ x hx hin => ?_⟩
      · rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton]
        rcases eq_or_lt_of_le hi with rfl | hlt
        · right; rfl
        · left; exact hmem i (by omega)
      · exact hnot_in (heq ▸ hmem i (by omega))
      · rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hin
        rcases hin with hinp | rfl
        · by_contra hne
          let q := (p.dropUntil x hinp).append (.cons hadj .nil)
          have hq_path : q.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
              SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.nodup_append]
            refine ⟨(hp.dropUntil hinp).support_nodup, List.nodup_singleton _,
              fun a ha b hb hab => ?_⟩
            rw [List.mem_singleton] at hb; subst hb; subst hab
            exact hnot_in (p.support_dropUntil_subset_support hinp ha)
          have hnot_e : s(seq (k + 1), x) ∉ q.edges := by
            intro hme
            rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
              SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton] at hme
            rcases hme with hme1 | hme2
            · have hin2 := SimpleGraph.Walk.mem_support_of_mem_edges hme1 (Sym2.mem_mk_left _ _)
              exact hnot_in (p.support_dropUntil_subset_support hinp hin2)
            · rcases Sym2.eq_iff.mp hme2 with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hadj.ne h1.symm
              · exact hne (by simpa using h2)
          exact hacyc _ ((SimpleGraph.Walk.cons_isCycle_iff q hx).mpr ⟨hq_path, hnot_e⟩)
        · exact (hx.ne rfl).elim
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hseq_path j).choose_spec.2.2.1 i hlt hij
    · exact (hseq_path i).choose_spec.2.2.1 j hgt hij.symm
  exact not_injective_infinite_finite seq hseq_inj

/-! ### 2. Dual-Tree Fundamental-Cycle Separator for Bounded-Radius Planar Graphs -/

private lemma even_card_cut_incident {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (M : SimpleGraph.PlanarMap H)
    (A : Finset (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm))) (v : V)
    [DecidablePred fun e : Sym2 V => v ∈ e ∧
      ∃ d : H.Dart, s(d.fst, d.snd) = e ∧
        Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d ∈ A ∧
        Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d.symm ∉ A] :
    Even ((H.edgeFinset.filter fun e => v ∈ e ∧
      ∃ d : H.Dart, s(d.fst, d.snd) = e ∧
        Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d ∈ A ∧
        Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d.symm ∉ A).card) := by
  classical
  let faceOf : H.Dart → Quotient (Equiv.Perm.SameCycle.setoid M.facePerm) := Quotient.mk _
  let dartsAt : Finset H.Dart := Finset.univ.filter fun d => d.fst = v
  let crossDarts : Finset H.Dart := dartsAt.filter fun d =>
    (faceOf d ∈ A ∧ faceOf d.symm ∉ A) ∨ (faceOf d ∉ A ∧ faceOf d.symm ∈ A)
  let cutAt : Finset (Sym2 V) := H.edgeFinset.filter fun e => v ∈ e ∧
    ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ faceOf d ∈ A ∧ faceOf d.symm ∉ A
  have hcard_eq : crossDarts.card = cutAt.card := by
    refine Finset.card_bij (fun d _ => s(d.fst, d.snd)) ?_ ?_ ?_
    · intro d hd
      simp only [crossDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [cutAt, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨d.adj, hd.1 ▸ Sym2.mem_mk_left _ _, ?_⟩
      rcases hd.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨d, rfl, h1, h2⟩
      · exact ⟨d.symm, Sym2.eq_swap, h2, by simpa using h1⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [crossDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · ext <;> assumption
      · exact (d₁.adj.ne (hd₁.1.trans (hd₂.1.symm.trans h2.symm))).elim
    · intro e he
      simp only [cutAt, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨_, hv, d, rfl, hd1, hd2⟩ := he
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · refine ⟨d, ?_, rfl⟩
        simp only [crossDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨hd1, hd2⟩
      · refine ⟨d.symm, ?_, Sym2.eq_swap⟩
        simp only [crossDarts, dartsAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rfl, Or.inr ⟨hd2, by simpa using hd1⟩⟩
  rw [← hcard_eq]
  -- Show `(crossDarts.card : ZMod 2) = 0` via the `M.rot`-orbit telescoping sum!
  let g : H.Dart → ZMod 2 := fun d => if faceOf d ∈ A then 1 else 0
  have hrot_face : ∀ d : H.Dart, faceOf (M.rot d) = faceOf d.symm := fun d =>
    (Quotient.sound (show Equiv.Perm.SameCycle M.facePerm d.symm (M.rot d) from
      ⟨(1 : ℤ), by simp [SimpleGraph.PlanarMap.facePerm_apply]⟩)).symm
  have hsum_eq : (crossDarts.card : ZMod 2) = ∑ d ∈ dartsAt, (g d + g (M.rot d)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hfilt : ∑ d ∈ crossDarts, (1 : ZMod 2) =
        ∑ d ∈ dartsAt, (if (faceOf d ∈ A ∧ faceOf d.symm ∉ A) ∨
          (faceOf d ∉ A ∧ faceOf d.symm ∈ A) then (1 : ZMod 2) else 0) := by
      simp [crossDarts]
    rw [hfilt]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [g, hrot_face d]
    by_cases h1 : faceOf d ∈ A <;> by_cases h2 : faceOf d.symm ∈ A <;>
      simp [h1, h2, CharTwo.add_self_eq_zero]
  have hrot_sum : ∑ d ∈ dartsAt, g (M.rot d) = ∑ d ∈ dartsAt, g d := by
    refine Finset.sum_bij (fun d _ => M.rot d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd; simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [M.rot_fst, hd]
    · intro d₁ _ d₂ _ h; exact M.rot.injective h
    · intro d' hd'
      refine ⟨M.rot⁻¹ d', ?_, by simp⟩
      simp only [dartsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hd' ⊢
      have := M.rot_fst (M.rot⁻¹ d')
      simpa [hd'] using this.symm
  have hzero : (crossDarts.card : ZMod 2) = 0 := by
    rw [hsum_eq, Finset.sum_add_distrib, hrot_sum, CharTwo.add_self_eq_zero]
  rw [ZMod.natCast_eq_zero_iff] at hzero
  exact even_iff_two_dvd.mpr hzero

/-- Weighted `2/3`-balanced separator of size `≤ 2 R + 2` for any connected Wagner-planar graph
of BFS radius `≤ R` on `≥ 4` vertices. -/
theorem exists_weighted_separator_of_radius {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hW : G.IsWagnerPlanar) (h4 : 4 ≤ Fintype.card V)
    (root : V) (R : ℕ) (hradius : ∀ v : V, G.Reachable root v ∧ G.dist root v ≤ R)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Finset V, S.card ≤ 2 * R + 2 ∧
      ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
        ∀ A : Finset ↥(S : Set V)ᶜ,
          (∀ x ∈ A, (G.induce (S : Set V)ᶜ).connectedComponentMk x = C) →
          ∑ x ∈ A, w x.1 ≤ 2 * (∑ v : V, w v) / 3 := by
  classical
  -- Step 1: Build BFS spanning tree `T ≤ G` rooted at `root` of depth `≤ R`
  let lvl : V → ℕ := fun v => G.dist root v
  have hconnG : G.Connected :=
    @SimpleGraph.Connected.mk _ G (fun u v => (hradius u).1.symm.trans (hradius v).1) ⟨root⟩
  have hpar : ∀ v : V, v ≠ root → ∃ p : V, G.Adj v p ∧ lvl p + 1 = lvl v := by
    intro v hvr
    obtain ⟨p, hp⟩ := hconnG.exists_walk_length_eq_dist v root
    cases p with
    | nil => exact (hvr rfl).elim
    | @cons _ y _ hvy q =>
      refine ⟨y, hvy, ?_⟩
      have h1 : lvl y ≤ q.length := by
        dsimp only [lvl]; rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q
      have h2 : lvl v ≤ lvl y + 1 := by
        have := hconnG.dist_triangle (u := root) (v := y) (w := v)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvy.symm] at this; exact this
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
      dsimp only [lvl] at h1 h2 ⊢
      omega
  choose par hpar_adj hpar_lvl using hpar
  let T : SimpleGraph V :=
    { Adj := fun u v => (∃ hu : u ≠ root, par u hu = v) ∨ (∃ hv : v ≠ root, par v hv = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact (hpar_adj u hu).ne heq.symm⟩ }
  have hTG : T ≤ G := by
    intro u v h; rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hpar_adj u hu
    · exact (hpar_adj v hv).symm
  -- Bijection `{v // v ≠ root} ≃ T.edgeFinset` giving `T.edgeFinset.card + 1 = Fintype.card V`
  have hT_card : T.edgeFinset.card + 1 = Fintype.card V := by
    let φ : {v : V // v ≠ root} → T.edgeFinset := fun v =>
      ⟨s(v.1, par v.1 v.2), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨v.2, rfl⟩)⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro v₁ v₂ heq
        have hsym : s(v₁.1, par v₁.1 v₁.2) = s(v₂.1, par v₂.1 v₂.2) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · have hl1 := hpar_lvl v₁.1 v₁.2; have hl2 := hpar_lvl v₂.1 v₂.2
          rw [h2] at hl1; rw [← h1] at hl2; omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        rcases SimpleGraph.mem_edgeFinset.mp he with ⟨hu, heq⟩ | ⟨hv, heq⟩
        · dsimp only at hu heq; exact ⟨⟨u, hu⟩, Subtype.ext (by dsimp only [φ]; rw [heq])⟩
        · dsimp only at hv heq
          exact ⟨⟨v, hv⟩, Subtype.ext (by dsimp only [φ]; rw [heq, Sym2.eq_swap])⟩
    have hc1 := Fintype.card_of_bijective hφ_bij
    rw [Fintype.card_coe] at hc1
    have hc2 : Fintype.card {v : V // v ≠ root} + 1 = Fintype.card V := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 1 ≤ Fintype.card V := by omega
      omega
    omega
  -- Ancestor sets `ancSet v` via strong recursion on `lvl v`
  have hanc : ∀ v : V, ∃ S : Finset V, v ∈ S ∧ root ∈ S ∧ S.card ≤ lvl v + 1 ∧
      ∀ x ∈ S, ∀ hx : x ≠ root, par x hx ∈ S := by
    have hrec : ∀ k : ℕ, ∀ v : V, lvl v = k →
        ∃ S : Finset V, v ∈ S ∧ root ∈ S ∧ S.card ≤ k + 1 ∧
          ∀ x ∈ S, ∀ hx : x ≠ root, par x hx ∈ S := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hvr : v = root :=
          ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hv).resolve_right
            (not_not.mpr (hradius v).1)).symm
        rw [hvr]
        exact ⟨{root}, Finset.mem_singleton_self _, Finset.mem_singleton_self _, by simp,
          fun x hx hxne => (hxne (Finset.mem_singleton.mp hx)).elim⟩
      | succ k ih =>
        intro v hv
        have hvr : v ≠ root := fun h => by
          dsimp only [lvl] at hv; rw [h, SimpleGraph.dist_self] at hv; omega
        obtain ⟨S, hpS, hrS, hSc, hcl⟩ := ih (par v hvr) (by have := hpar_lvl v hvr; omega)
        refine ⟨insert v S, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hrS,
          (Finset.card_insert_le _ _).trans (by omega), fun x hx hxne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_insert_of_mem hpS
        · exact Finset.mem_insert_of_mem (hcl x hxS hxne)
    intro v; exact hrec (lvl v) v rfl
  choose ancSet hanc_self hanc_root hanc_card hanc_closed using hanc
  -- Step 2: Embed `G` into a `2`-connected full triangulation `(H, M)` on `V`
  obtain ⟨H, M, hGH, h2, htri⟩ := exists_fullTriangulation_of_isWagnerPlanar G (by omega) hW
  have hTH : T ≤ H := hTG.trans hGH
  -- Step 3: Build the dual graph `D` on `Face`
  let Face := Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)
  let faceOf : H.Dart → Face := Quotient.mk _
  let D : SimpleGraph Face :=
    { Adj := fun f₁ f₂ => f₁ ≠ f₂ ∧
        ∃ d : H.Dart, ¬ T.Adj d.fst d.snd ∧ faceOf d = f₁ ∧ faceOf d.symm = f₂
      symm := ⟨fun f₁ f₂ ⟨hne, d, hnt, h1, h2'⟩ =>
        ⟨hne.symm, d.symm, fun h => hnt h.symm, h2', by simpa using h1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  -- Helper: cut edges of `A : Finset Face` in `H`
  let cutEdges (A : Finset Face) : Finset (Sym2 V) :=
    H.edgeFinset.filter fun e =>
      ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ faceOf d ∈ A ∧ faceOf d.symm ∉ A
  -- Every dart of a face `faceOf d₀` lies in `{d₀, facePerm d₀, facePerm^2 d₀}`
  have hface_orbit : ∀ d₀ d : H.Dart, faceOf d = faceOf d₀ →
      d = d₀ ∨ d = M.facePerm d₀ ∨ d = (M.facePerm ^ 2) d₀ := by
    intro d₀ d hfeq
    obtain ⟨k, hk⟩ := Quotient.exact hfeq.symm
    have h3 : (M.facePerm ^ (3 : ℤ)) = 1 :=
      Equiv.Perm.ext fun x => by rw [zpow_ofNat]; exact htri x
    have hdiv : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
    rw [hdiv, zpow_add, zpow_mul, h3, one_zpow, one_mul] at hk
    have hnn : 0 ≤ k % 3 := Int.emod_nonneg k (by omega)
    have hlt : (k % 3).toNat < 3 := by
      have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 3); omega
    rw [← Int.toNat_of_nonneg hnn, zpow_natCast] at hk
    set r := (k % 3).toNat
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with hr | hr | hr
    · left; rw [hr] at hk; simpa using hk.symm
    · right; left; rw [hr] at hk; simpa using hk.symm
    · right; right; rw [hr] at hk; exact hk.symm
  -- Step 3a: `D` is connected!
  have hne_dart : Nonempty H.Dart := by
    obtain ⟨v, hvr⟩ := Fintype.exists_ne_of_one_lt_card (by omega) root
    exact ⟨⟨(v, par v hvr), hTH (Or.inl ⟨hvr, rfl⟩)⟩⟩
  have hne_face : Nonempty Face := ⟨faceOf hne_dart.some⟩
  have hD_conn : D.Connected := by
    let : Nonempty Face := hne_face
    refine SimpleGraph.Connected.mk fun f₁ f₂ => ?_
    by_contra hnot
    let A : Finset Face := Finset.univ.filter fun f => D.Reachable f₁ f
    have hf₁A : f₁ ∈ A := by simp [A]
    have hf₂A : f₂ ∉ A := by simpa [A] using hnot
    -- First: `cutEdges A` is nonempty because `H` is connected and `M.rot` acts transitively at
    -- each vertex (`faceOf (M.rot d) = faceOf d.symm`).
    have hcut_ne : (cutEdges A).Nonempty := by
      induction f₁ using Quotient.inductionOn with | _ d₁ =>
      induction f₂ using Quotient.inductionOn with | _ d₂ =>
      obtain ⟨p⟩ := h2.connected (by decide) d₁.fst d₂.fst
      -- Along any walk from `d₁.fst` to `d₂.fst`, if no dart crosses `(A, Aᶜ)`, then EVERY dart
      -- at every vertex of the walk has face in `A`!
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hno_cross : ∀ d : H.Dart, faceOf d ∈ A ↔ faceOf d.symm ∈ A := by
        intro d
        constructor
        · intro hd; by_contra hds
          have : s(d.fst, d.snd) ∈ cutEdges A := by
            simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            exact ⟨d.adj, d, rfl, hd, hds⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · intro hds; by_contra hd
          have : s(d.symm.fst, d.symm.snd) ∈ cutEdges A := by
            simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            exact ⟨d.symm.adj, d.symm, rfl, hds, by simpa using hd⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
      have hrot_same : ∀ d : H.Dart, faceOf d ∈ A ↔ faceOf (M.rot d) ∈ A := by
        intro d
        have hrf : faceOf (M.rot d) = faceOf d.symm :=
          (Quotient.sound (show Equiv.Perm.SameCycle M.facePerm d.symm (M.rot d) from
            ⟨(1 : ℤ), by simp [SimpleGraph.PlanarMap.facePerm_apply]⟩)).symm
        rw [hrf]; exact hno_cross d
      have hfst_same : ∀ d a : H.Dart, d.fst = a.fst → (faceOf d ∈ A ↔ faceOf a ∈ A) := by
        intro d a hfa
        obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d a hfa
        have hzpow : ∀ n : ℤ, faceOf d ∈ A ↔ faceOf ((M.rot ^ n) d) ∈ A := by
          intro n
          refine Int.induction_on n (by simp) ?_ ?_
          · intro m ih
            rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
            exact ih.trans (hrot_same _)
          · intro m ih
            rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by ring, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
            have hstep := hrot_same (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d))
            simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hstep
            exact ih.trans hstep.symm
        rw [← hk]; exact hzpow k
      have hwalk_A : ∀ {u v : V}, H.Walk u v →
          (∀ d : H.Dart, d.fst = u → faceOf d ∈ A) →
          (∀ d : H.Dart, d.fst = v → faceOf d ∈ A) := by
        intro u v w
        induction w with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          intro hx; apply ih
          intro d hd
          let dxy : H.Dart := ⟨(x, y), hxy⟩
          have hdxyA : faceOf dxy ∈ A := hx dxy rfl
          have hdyxA : faceOf dxy.symm ∈ A := (hno_cross dxy).mp hdxyA
          exact (hfst_same dxy.symm d hd.symm).mp hdyxA
      have hd₁_all : ∀ d : H.Dart, d.fst = d₁.fst → faceOf d ∈ A :=
        fun d hd => (hfst_same d₁ d hd.symm).mp hf₁A
      exact hf₂A (hwalk_A p hd₁_all d₂ rfl)
    -- Second: every edge of `cutEdges A` must belong to `T` (otherwise `D` crosses `(A, Aᶜ)`)!
    have hcut_sub_T : ∀ e ∈ cutEdges A, e ∈ T.edgeFinset := by
      intro e he
      simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨_, d, rfl, hdA, hdsA⟩ := he
      rw [SimpleGraph.mem_edgeFinset]
      by_contra hnt
      have hne : faceOf d ≠ faceOf d.symm := fun h => hdsA (h ▸ hdA)
      have hadj : D.Adj (faceOf d) (faceOf d.symm) := ⟨hne, d, hnt, rfl, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hdA hdsA
      exact hdsA (hdA.trans hadj.reachable)
    -- Third: every edge of `cutEdges A` is `s(x, par x)` for a unique `x ≠ root`; pick `x`
    -- maximizing `lvl x` to get an odd degree `1` in `cutEdges A`, contradicting
    -- `even_card_cut_incident`!
    let deepVerts : Finset V := Finset.univ.filter fun x =>
      ∃ hx : x ≠ root, s(x, par x hx) ∈ cutEdges A
    have hdeep_ne : deepVerts.Nonempty := by
      obtain ⟨e, he⟩ := hcut_ne
      have heT := hcut_sub_T e he
      induction e using Sym2.ind with | _ u v =>
      rcases SimpleGraph.mem_edgeFinset.mp heT with ⟨hu, heq⟩ | ⟨hv, heq⟩
      · dsimp only at hu heq
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, heq.symm ▸ he⟩⟩
      · dsimp only at hv heq
        exact ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv, by rw [heq]; rwa [Sym2.eq_swap] at he⟩⟩
    obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := deepVerts.exists_max_image lvl hdeep_ne
    simp only [deepVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxmax_mem
    obtain ⟨hxr, hx_cut⟩ := hxmax_mem
    have hinc_eq : (cutEdges A).filter (xmax ∈ ·) = {s(xmax, par xmax hxr)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hx_in⟩
        have heT := hcut_sub_T e he
        induction e using Sym2.ind with | _ u v =>
        rcases SimpleGraph.mem_edgeFinset.mp heT with ⟨hu, heq⟩ | ⟨hv, heq⟩
        · dsimp only at hu heq
          rw [← heq] at he hx_in ⊢
          rcases Sym2.mem_iff.mp hx_in with rfl | hxp
          · rfl
          · have hu_deep : u ∈ deepVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, he⟩
            have hle := hxmax_max u hu_deep
            have hl := hpar_lvl u hu
            rw [← hxp] at hl; omega
        · dsimp only at hv heq
          rw [← heq] at he hx_in ⊢
          rcases Sym2.mem_iff.mp hx_in with hxp | rfl
          · have hv_deep : v ∈ deepVerts :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by rwa [Sym2.eq_swap] at he⟩
            have hle := hxmax_max v hv_deep
            have hl := hpar_lvl v hv
            rw [← hxp] at hl; omega
          · exact Sym2.eq_swap
      · rintro rfl; exact ⟨hx_cut, Sym2.mem_mk_left _ _⟩
    have heven := even_card_cut_incident M A xmax
    have hfilt_eq : (H.edgeFinset.filter fun e => xmax ∈ e ∧
        ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ faceOf d ∈ A ∧ faceOf d.symm ∉ A) =
        (cutEdges A).filter (xmax ∈ ·) := by
      ext e; simp only [cutEdges, Finset.mem_filter]; tauto
    rw [hfilt_eq, hinc_eq, Finset.card_singleton] at heven
    exact Nat.not_even_one heven
  -- Step 3b: Bijection `(H.edgeFinset \ T.edgeFinset) ≃ D.edgeFinset` and `D.IsAcyclic`
  have hD_edge_card : D.edgeFinset.card + 1 = Fintype.card Face := by
    let nonTree := H.edgeFinset \ T.edgeFinset
    -- Map each `e ∈ nonTree` to its dual edge in `D.edgeFinset`
    have hdart_of_edge : ∀ e ∈ nonTree,
        ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ ¬ T.Adj d.fst d.snd := by
      intro e he
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ u v =>
      exact ⟨⟨(u, v), he.1⟩, rfl, he.2⟩
    have hcard_eq : nonTree.card = D.edgeFinset.card := by
      refine Finset.card_bij
        (fun e he => s(faceOf (hdart_of_edge e he).choose, faceOf (hdart_of_edge e he).choose.symm))
        ?_ ?_ ?_
      · intro e he
        set d := (hdart_of_edge e he).choose
        have hd_spec := (hdart_of_edge e he).choose_spec
        rw [SimpleGraph.mem_edgeFinset]
        have hne : faceOf d ≠ faceOf d.symm := fun h =>
          not_sameFace_symm_of_triangulation h2 M htri d (Quotient.exact h)
        exact ⟨hne, d, hd_spec.2, rfl, rfl⟩
      · intro e₁ he₁ e₂ he₂ hfeq
        set d₁ := (hdart_of_edge e₁ he₁).choose
        set d₂ := (hdart_of_edge e₂ he₂).choose
        have hd₁ : s(d₁.fst, d₁.snd) = e₁ ∧ ¬ T.Adj d₁.fst d₁.snd :=
          (hdart_of_edge e₁ he₁).choose_spec
        have hd₂ : s(d₂.fst, d₂.snd) = e₂ ∧ ¬ T.Adj d₂.fst d₂.snd :=
          (hdart_of_edge e₂ he₂).choose_spec
        rcases Sym2.eq_iff.mp hfeq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have heqd := dual_edge_unique_of_card_ge_four h4 h2 M htri
            (Quotient.exact h1) (Quotient.exact h2')
          rw [← hd₁.1, heqd, hd₂.1]
        · have h2s : M.SameFace d₁.symm d₂.symm.symm :=
            d₂.symm_symm.symm ▸ Quotient.exact h2'
          have heqd := dual_edge_unique_of_card_ge_four h4 h2 M htri
            (Quotient.exact h1) h2s
          rw [← hd₁.1, heqd]
          exact Sym2.eq_swap.trans hd₂.1
      · intro fe hfe
        induction fe using Sym2.ind with | _ f₁ f₂ =>
        obtain ⟨hne, d, hnt, rfl, rfl⟩ := SimpleGraph.mem_edgeFinset.mp hfe
        have he_mem : s(d.fst, d.snd) ∈ nonTree := by
          rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
          exact ⟨d.adj, hnt⟩
        refine ⟨s(d.fst, d.snd), he_mem, ?_⟩
        set d' := (hdart_of_edge s(d.fst, d.snd) he_mem).choose
        have hd' := (hdart_of_edge s(d.fst, d.snd) he_mem).choose_spec
        rcases Sym2.eq_iff.mp hd'.1 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have heqd : d' = d := by ext <;> assumption
          rw [heqd]
        · have heqd : d' = d.symm := by ext <;> assumption
          rw [heqd, SimpleGraph.Dart.symm_symm, Sym2.eq_swap]
    have hT_sub_H : T.edgeFinset ⊆ H.edgeFinset := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hTH he
    have hdiff : nonTree.card + T.edgeFinset.card = H.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hT_sub_H
    have heuler : Fintype.card V + Fintype.card Face = H.edgeFinset.card + 2 := by
      have := euler_face_card h2 M
      rwa [Nat.card_eq_fintype_card] at this
    omega
  have hD_acyc : D.IsAcyclic :=
    (connected_card_edgeFinset_ge_and_acyclic D hD_conn).2 hD_edge_card
  -- Step 3c: Every face has at most 3 darts, hence degree `≤ 3` in `D`
  have hface_darts_le : ∀ f : Face,
      (Finset.univ.filter fun d : H.Dart => faceOf d = f).card ≤ 3 := by
    intro f
    induction f using Quotient.inductionOn with | _ d₀ =>
    have hsub : (Finset.univ.filter fun d : H.Dart => faceOf d = faceOf d₀) ⊆
        {d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀} := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hface_orbit d₀ d hd
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  have hD_deg_le : ∀ f : Face, (Finset.univ.filter fun g : Face => D.Adj f g).card ≤ 3 := by
    intro f
    have hsub : (Finset.univ.filter fun g : Face => D.Adj f g) ⊆
        (Finset.univ.filter fun d : H.Dart => faceOf d = f).image (fun d => faceOf d.symm) := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨_, d, _, hdf, hdg⟩ := hg
      exact Finset.mem_image.mpr ⟨d, by simp [hdf], hdg⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hface_darts_le f))
  -- Step 4: Assign each vertex to one incident face and find centroid face `f*` of `D`
  have hdart_at : ∀ v : V, ∃ d : H.Dart, d.fst = v := by
    intro v
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := h2.connected (by decide) v w
    cases p with
    | nil => exact (hvw rfl).elim
    | cons hadj _ => exact ⟨⟨(v, _), hadj⟩, rfl⟩
  let owner : V → Face := fun v => faceOf (hdart_at v).choose
  let wF : Face → ℝ := fun f => ∑ v ∈ Finset.univ.filter (fun v => owner v = f), w v
  have hwF_nn : ∀ f, 0 ≤ wF f := fun f => Finset.sum_nonneg fun v _ => hw v
  have hwF_sum : ∑ f : Face, wF f = ∑ v : V, w v := by
    simp only [wF]
    rw [← Finset.sum_biUnion]
    · congr 1; ext v; simp
    · intro f₁ _ f₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v h1 h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
      exact hne (h1.symm.trans h2')
  obtain ⟨fStar, hfStar_cent⟩ := tree_exists_weighted_centroid D hD_conn hD_acyc wF
  let FVerts : Finset V :=
    (Finset.univ.filter fun d : H.Dart => faceOf d = fStar).image (fun d => d.fst)
  have hFVerts_card : FVerts.card ≤ 3 := Finset.card_image_le.trans (hface_darts_le fStar)
  let nbrs : Finset Face := Finset.univ.filter fun g => D.Adj fStar g
  have hnbrs_ne : nbrs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall_f : ∀ f : Face, f = fStar := by
      intro f
      obtain ⟨p⟩ := hD_conn fStar f
      cases p with
      | nil => rfl
      | @cons _ g _ hfg _ =>
        have : g ∈ nbrs := by simp [nbrs, hfg]
        rw [hempty] at this; exact (Finset.notMem_empty _ this).elim
    have hsubV : (Finset.univ : Finset V) ⊆ FVerts := by
      intro v _
      exact Finset.mem_image.mpr ⟨(hdart_at v).choose,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_f (owner v)⟩, (hdart_at v).choose_spec⟩
    have := Finset.card_le_card hsubV
    rw [Finset.card_univ] at this; omega
  -- For each neighbor `u ∈ nbrs`, get the subtree `side u` on the `u`-side of `s(fStar, u)`
  let sideOf (u : Face) (hu : D.Adj fStar u) : Finset Face :=
    (tree_split_edge D hD_acyc hu.symm).choose
  have hside_sp : ∀ {u : Face} (hu : D.Adj fStar u),
      u ∈ sideOf u hu ∧ fStar ∉ sideOf u hu ∧
      ∀ x y, D.Adj x y → x ∈ sideOf u hu → y ∉ sideOf u hu → x = u ∧ y = fStar :=
    fun hu => (tree_split_edge D hD_acyc hu.symm).choose_spec
  -- `sideOf u` (`u ∈ nbrs`) partition `Finset.univ.erase fStar`
  let sideFn (u : Face) : Finset Face :=
    if hu : D.Adj fStar u then sideOf u hu else ∅
  have hside_cover : ∀ f : Face, f ≠ fStar → ∃ u ∈ nbrs, f ∈ sideFn u := by
    intro f hne
    obtain ⟨p⟩ := hD_conn fStar f
    let q := p.toPath
    rcases hq : q.1 with _ | ⟨hfu, q'⟩
    · exact (hne rfl).elim
    · rename_i u
      refine ⟨u, by simp [nbrs, hfu], ?_⟩
      simp only [sideFn, hfu, ↓reduceDIte]
      have hsp := hside_sp hfu
      have hnot_f : fStar ∉ q'.support := by
        have hnd := q.2.support_nodup
        rw [hq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hstep : ∀ {a b : Face} (w' : D.Walk a b), fStar ∉ w'.support →
          a ∈ sideOf u hfu → b ∈ sideOf u hfu := by
        intro a b w'
        induction w' with
        | nil => exact fun _ => id
        | @cons x y z hxy w'' ih =>
          intro hnf hx; apply ih (fun h => hnf (List.mem_cons_of_mem _ h))
          by_contra hy
          obtain ⟨_, rfl⟩ := hsp.2.2 x y hxy hx hy
          exact hnf (List.mem_cons_of_mem _ w''.start_mem_support)
      exact hstep q' hnot_f hsp.1
  have hside_disj : ∀ u₁ ∈ nbrs, ∀ u₂ ∈ nbrs, u₁ ≠ u₂ → Disjoint (sideFn u₁) (sideFn u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 : D.Adj fStar u₁ := (Finset.mem_filter.mp hu₁).2
    have h2' : D.Adj fStar u₂ := (Finset.mem_filter.mp hu₂).2
    simp only [sideFn, h1, h2', ↓reduceDIte]
    have hsp₁ := hside_sp h1; have hsp₂ := hside_sp h2'
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    -- `sideOf u₁` stays inside `(D.deleteEdges {s(fStar, u₁)})`-component of `u₁`, and similarly
    -- for `u₂`, so `u₁` reaches `u₂` avoiding `fStar`, creating a cycle with `fStar`!
    have hreach_in : ∀ {u : Face} (hu : D.Adj fStar u), f ∈ sideOf u hu →
        ∃ p : D.Walk u f, fStar ∉ p.support := by
      intro u hu hf
      have hsp := hside_sp hu
      obtain ⟨p⟩ := hD_conn u f
      let q := p.toPath
      refine ⟨q.1, fun hmem => ?_⟩
      -- If `fStar ∈ q.1.support`, then `q.1.dropUntil fStar` starts at `fStar ∉ sideOf u` and ends
      -- at `f ∈ sideOf u`, so it must cross `(sideOf u)ᶜ → sideOf u` via `(fStar, u)`, visiting
      -- `u` twice!
      have hcross : ∀ {a b : Face} (w' : D.Walk a b), a ∉ sideOf u hu → b ∈ sideOf u hu →
          ∃ x y, x ∉ sideOf u hu ∧ y ∈ sideOf u hu ∧ D.Adj x y ∧ y ∈ w'.support.tail := by
        intro a b w'
        induction w' with
        | nil => intro ha hb; exact (ha hb).elim
        | @cons r s t hrs w'' ih =>
          intro hr ht
          by_cases hs : s ∈ sideOf u hu
          · exact ⟨r, s, hr, hs, hrs, by simp [SimpleGraph.Walk.support_cons]⟩
          · obtain ⟨x, y, hx, hy, hxy, hyw⟩ := ih hs ht
            refine ⟨x, y, hx, hy, hxy, ?_⟩
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact List.mem_of_mem_tail hyw
      obtain ⟨x, y, hx, hy, hxy, hy_in⟩ := hcross (q.1.dropUntil fStar hmem) hsp.2.1 hf
      obtain ⟨hyu, _⟩ := hsp.2.2 y x hxy.symm hy hx
      rw [hyu] at hy_in
      have hnd := q.2.support_nodup
      rw [← SimpleGraph.Walk.take_spec q.1 hmem, SimpleGraph.Walk.support_append,
        List.nodup_append] at hnd
      exact hnd.2.2 u (q.1.takeUntil fStar hmem).start_mem_support u hy_in rfl
    obtain ⟨p₁, hp₁⟩ := hreach_in h1 hf₁
    obtain ⟨p₂, hp₂⟩ := hreach_in h2' hf₂
    let w12 := (p₁.append p₂.reverse).toPath
    have hnf : fStar ∉ w12.1.support := fun hm => by
      have hm2 := SimpleGraph.Walk.support_toPath_subset_support _ hm
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hm2
      rcases hm2 with h | h
      · exact hp₁ h
      · have := List.mem_of_mem_tail h
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hp₂ this
    let p_path : D.Walk u₁ fStar := w12.1.append (.cons h2'.symm .nil)
    have hp_path : p_path.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_append]
      refine ⟨w12.2.support_nodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnf ha
    have hnot_e : s(fStar, u₁) ∉ p_path.edges := by
      intro hme
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton] at hme
      rcases hme with hme1 | hme2
      · exact hnf (SimpleGraph.Walk.mem_support_of_mem_edges hme1 (Sym2.mem_mk_left _ _))
      · rcases Sym2.eq_iff.mp hme2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact h2'.ne h
        · exact hne h
    exact hD_acyc _ ((SimpleGraph.Walk.cons_isCycle_iff p_path h1).mpr ⟨hp_path, hnot_e⟩)
  -- Pick `uStar ∈ nbrs` maximizing `∑ f ∈ sideFn u, wF f`
  obtain ⟨uStar, huStar_mem, huStar_max⟩ :=
    nbrs.exists_max_image (fun u => ∑ f ∈ sideFn u, wF f) hnbrs_ne
  have huStar_adj : D.Adj fStar uStar := (Finset.mem_filter.mp huStar_mem).2
  let A : Finset Face := sideOf uStar huStar_adj
  have hA_eq : sideFn uStar = A := by simp [sideFn, huStar_adj, A]
  have hA_sp := hside_sp huStar_adj
  let W := ∑ v : V, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hw v
  have hA_le_half : ∑ f ∈ A, wF f ≤ W / 2 := by
    have := hfStar_cent uStar huStar_adj A hA_sp.1 hA_sp.2.1 hA_sp.2.2
    rwa [hwF_sum] at this
  have hB_le_two_thirds : ∑ f ∈ (Finset.univ.erase fStar) \ A, wF f ≤ 2 * W / 3 := by
    have hunion : nbrs.biUnion sideFn = Finset.univ.erase fStar := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨u, hu, hfu⟩ hfeq
        rw [hfeq] at hfu
        have huadj : D.Adj fStar u := (Finset.mem_filter.mp hu).2
        simp only [sideFn, huadj, ↓reduceDIte] at hfu
        exact (hside_sp huadj).2.1 hfu
      · exact hside_cover f
    have hsum_all : ∑ u ∈ nbrs, ∑ f ∈ sideFn u, wF f = ∑ f ∈ Finset.univ.erase fStar, wF f := by
      rw [← Finset.sum_biUnion (fun u₁ hu₁ u₂ hu₂ hne => hside_disj u₁ hu₁ u₂ hu₂ hne), hunion]
    have hle_mul : ∑ f ∈ Finset.univ.erase fStar, wF f ≤ (nbrs.card : ℝ) * ∑ f ∈ A, wF f := by
      rw [← hsum_all, ← hA_eq]
      calc ∑ u ∈ nbrs, ∑ f ∈ sideFn u, wF f
          ≤ ∑ _u ∈ nbrs, ∑ f ∈ sideFn uStar, wF f := Finset.sum_le_sum fun u hu => huStar_max u hu
        _ = (nbrs.card : ℝ) * ∑ f ∈ sideFn uStar, wF f := by simp
    have hnbr_le : (nbrs.card : ℝ) ≤ 3 := by exact_mod_cast hD_deg_le fStar
    have hA_nn : 0 ≤ ∑ f ∈ A, wF f := Finset.sum_nonneg fun f _ => hwF_nn f
    have hA_sub : A ⊆ Finset.univ.erase fStar := fun f hf =>
      Finset.mem_erase.mpr ⟨fun h => hA_sp.2.1 (h ▸ hf), Finset.mem_univ _⟩
    have hsplit : ∑ f ∈ (Finset.univ.erase fStar) \ A, wF f + ∑ f ∈ A, wF f =
        ∑ f ∈ Finset.univ.erase fStar, wF f := Finset.sum_sdiff hA_sub
    have herase_le : ∑ f ∈ Finset.univ.erase fStar, wF f ≤ W := by
      calc ∑ f ∈ Finset.univ.erase fStar, wF f
          ≤ ∑ f : Face, wF f := Finset.sum_le_univ_sum_of_nonneg hwF_nn
        _ = W := hwF_sum
    nlinarith
  -- Step 5: Pick the unique non-tree dart `dStar` between `fStar` and `uStar` and form `S₁`
  obtain ⟨_, dStar, hdStar_nt, hdStar_f, hdStar_u⟩ := huStar_adj
  let S₁ : Finset V := ancSet dStar.fst ∪ ancSet dStar.snd ∪ FVerts
  have hS₁_card : S₁.card ≤ 2 * R + 2 := by
    have hanc_union : (ancSet dStar.fst ∪ ancSet dStar.snd).card ≤ 2 * R + 1 := by
      have h1 := Finset.card_union_add_card_inter (ancSet dStar.fst) (ancSet dStar.snd)
      have hinter_pos : 1 ≤ (ancSet dStar.fst ∩ ancSet dStar.snd).card :=
        Finset.card_pos.mpr ⟨root, Finset.mem_inter.mpr
          ⟨hanc_root dStar.fst, hanc_root dStar.snd⟩⟩
      have hc1 : (ancSet dStar.fst).card ≤ R + 1 :=
        (hanc_card dStar.fst).trans (by dsimp only [lvl]; have := (hradius dStar.fst).2; omega)
      have hc2 : (ancSet dStar.snd).card ≤ R + 1 :=
        (hanc_card dStar.snd).trans (by dsimp only [lvl]; have := (hradius dStar.snd).2; omega)
      omega
    have hf1 : dStar.fst ∈ FVerts :=
      Finset.mem_image.mpr ⟨dStar, by simp [hdStar_f], rfl⟩
    have hf2 : dStar.snd ∈ FVerts :=
      Finset.mem_image.mpr ⟨M.facePerm dStar, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Quotient.sound (show Equiv.Perm.SameCycle M.facePerm dStar (M.facePerm dStar) from
          ⟨(1 : ℤ), by simp⟩)).symm.trans hdStar_f, M.facePerm_fst dStar⟩
    have h12_inter : {dStar.fst, dStar.snd} ⊆ (ancSet dStar.fst ∪ ancSet dStar.snd) ∩ FVerts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (hanc_self _), hf1⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hanc_self _), hf2⟩
    have hinter2 : 2 ≤ ((ancSet dStar.fst ∪ ancSet dStar.snd) ∩ FVerts).card := by
      have := Finset.card_le_card h12_inter
      rwa [Finset.card_pair dStar.adj.ne] at this
    have htot := Finset.card_union_add_card_inter (ancSet dStar.fst ∪ ancSet dStar.snd) FVerts
    dsimp only [S₁]
    omega
  -- Step 6: Fundamental-cycle separation: every edge in `cutEdges A` has both endpoints in `S₁`!
  let ancBoth : Finset V := ancSet dStar.fst ∪ ancSet dStar.snd
  have hcut_in_anc : ∀ e ∈ cutEdges A, e = s(dStar.fst, dStar.snd) ∨
      (e ∈ T.edgeFinset ∧ ∀ x ∈ e, x ∈ ancBoth) := by
    -- First show the ONLY non-tree edge in `cutEdges A` is `s(dStar.fst, dStar.snd)`.
    have hnt_uniq : ∀ e ∈ cutEdges A, e ∉ T.edgeFinset → e = s(dStar.fst, dStar.snd) := by
      intro e he hnt
      simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      obtain ⟨_, d, rfl, hdA, hdsA⟩ := he
      rw [SimpleGraph.mem_edgeFinset] at hnt
      have hadj : D.Adj (faceOf d) (faceOf d.symm) :=
        ⟨fun h => hdsA (h ▸ hdA), d, hnt, rfl, rfl⟩
      obtain ⟨hu, hf⟩ := hA_sp.2.2 (faceOf d) (faceOf d.symm) hadj hdA hdsA
      have hsf2 : M.SameFace d.symm dStar.symm.symm :=
        dStar.symm_symm.symm ▸ Quotient.exact (hf.trans hdStar_f.symm)
      have heqd := dual_edge_unique_of_card_ge_four h4 h2 M htri
        (Quotient.exact (hu.trans hdStar_u.symm)) hsf2
      rw [heqd]
      exact Sym2.eq_swap
    -- Define `E' := (cutEdges A).erase s(dStar.fst, dStar.snd) ⊆ T.edgeFinset`.
    let e₀ : Sym2 V := s(dStar.fst, dStar.snd)
    let E' : Finset (Sym2 V) := (cutEdges A).erase e₀
    have hE'_sub_T : ∀ e ∈ E', e ∈ T.edgeFinset := by
      intro e he
      by_contra hnt
      exact (Finset.mem_erase.mp he).1 (hnt_uniq e (Finset.mem_erase.mp he).2 hnt)
    -- Every `e ∈ E'` has both endpoints in `ancBoth` (otherwise pick max-`lvl` vertex outside
    -- `ancBoth` with parent edge in `E'` to get odd degree `1` in `E'`, contradicting even degree
    -- outside `{dStar.fst, dStar.snd}`!).
    have hE'_anc : ∀ e ∈ E', ∀ x ∈ e, x ∈ ancBoth := by
      by_contra hbad
      push Not at hbad
      let badVerts : Finset V := Finset.univ.filter fun x =>
        x ∉ ancBoth ∧ ∃ hx : x ≠ root, s(x, par x hx) ∈ E'
      have hbad_ne : badVerts.Nonempty := by
        obtain ⟨e, heE', x, hxe, hxnot⟩ := hbad
        have heT := hE'_sub_T e heE'
        induction e using Sym2.ind with | _ u v =>
        rcases SimpleGraph.mem_edgeFinset.mp heT with ⟨hu, heq⟩ | ⟨hv, heq⟩
        · dsimp only at hu heq
          rw [← heq] at heE' hxe
          have hunot : u ∉ ancBoth := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact hxnot
            · intro huA; apply hxnot
              rcases Finset.mem_union.mp huA with h1 | h2'
              · exact Finset.mem_union_left _ (hanc_closed dStar.fst u h1 hu)
              · exact Finset.mem_union_right _ (hanc_closed dStar.snd u h2' hu)
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunot, hu, heE'⟩⟩
        · dsimp only at hv heq
          rw [← heq] at heE' hxe
          have hvnot : v ∉ ancBoth := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · intro hvA; apply hxnot
              rcases Finset.mem_union.mp hvA with h1 | h2'
              · exact Finset.mem_union_left _ (hanc_closed dStar.fst v h1 hv)
              · exact Finset.mem_union_right _ (hanc_closed dStar.snd v h2' hv)
            · exact hxnot
          exact ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hvnot, hv, by rwa [Sym2.eq_swap] at heE'⟩⟩
      obtain ⟨xmax, hxmax_m, hxmax_max⟩ := badVerts.exists_max_image lvl hbad_ne
      simp only [badVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxmax_m
      obtain ⟨hxnA, hxr, hxE'⟩ := hxmax_m
      -- `xmax ∉ {dStar.fst, dStar.snd}`, so `e₀` is not incident to `xmax`!
      have hx_not_e0 : xmax ∉ e₀ := by
        intro hm
        rcases Sym2.mem_iff.mp hm with rfl | rfl
        · exact hxnA (Finset.mem_union_left _ (hanc_self _))
        · exact hxnA (Finset.mem_union_right _ (hanc_self _))
      have hinc_eq : (cutEdges A).filter (xmax ∈ ·) = {s(xmax, par xmax hxr)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he, hx_in⟩
          have hene : e ≠ e₀ := fun h => hx_not_e0 (h ▸ hx_in)
          have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hene, he⟩
          have heT := hE'_sub_T e heE'
          induction e using Sym2.ind with | _ u v =>
          rcases SimpleGraph.mem_edgeFinset.mp heT with ⟨hu, heq⟩ | ⟨hv, heq⟩
          · dsimp only at hu heq
            rw [← heq] at heE' hx_in ⊢
            rcases Sym2.mem_iff.mp hx_in with rfl | hxp
            · rfl
            · have hunot : u ∉ ancBoth := fun huA => hxnA (hxp ▸ by
                rcases Finset.mem_union.mp huA with h1 | h2'
                · exact Finset.mem_union_left _ (hanc_closed dStar.fst u h1 hu)
                · exact Finset.mem_union_right _ (hanc_closed dStar.snd u h2' hu))
              have hle := hxmax_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunot, hu, heE'⟩)
              have hl := hpar_lvl u hu; rw [← hxp] at hl; omega
          · dsimp only at hv heq
            rw [← heq] at heE' hx_in ⊢
            rcases Sym2.mem_iff.mp hx_in with hxp | rfl
            · have hvnot : v ∉ ancBoth := fun hvA => hxnA (hxp ▸ by
                rcases Finset.mem_union.mp hvA with h1 | h2'
                · exact Finset.mem_union_left _ (hanc_closed dStar.fst v h1 hv)
                · exact Finset.mem_union_right _ (hanc_closed dStar.snd v h2' hv))
              have hle := hxmax_max v (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hvnot, hv, by rwa [Sym2.eq_swap] at heE'⟩)
              have hl := hpar_lvl v hv; rw [← hxp] at hl; omega
            · exact Sym2.eq_swap
        · rintro rfl; exact ⟨(Finset.mem_erase.mp hxE').2, Sym2.mem_mk_left _ _⟩
      have heven := even_card_cut_incident M A xmax
      have hfilt_eq : (H.edgeFinset.filter fun e => xmax ∈ e ∧
          ∃ d : H.Dart, s(d.fst, d.snd) = e ∧ faceOf d ∈ A ∧ faceOf d.symm ∉ A) =
          (cutEdges A).filter (xmax ∈ ·) := by
        ext e; simp only [cutEdges, Finset.mem_filter]; tauto
      rw [hfilt_eq, hinc_eq, Finset.card_singleton] at heven
      exact Nat.not_even_one heven
    intro e he
    by_cases he0 : e = e₀
    · exact Or.inl he0
    · have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨he0, he⟩
      exact Or.inr ⟨hE'_sub_T e heE', hE'_anc e heE'⟩
  -- Step 7: Show `owner v ∈ A` is invariant along every edge of `G.induce (S₁ : Set V)ᶜ`!
  have hS₁_no_cut : ∀ e ∈ cutEdges A, ∀ x ∈ e, x ∈ S₁ := by
    intro e he x hx
    rcases hcut_in_anc e he with rfl | ⟨_, hanc_e⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hanc_self _))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hanc_self _))
    · exact Finset.mem_union_left _ (hanc_e x hx)
  have howner_same : ∀ u v : ↥(S₁ : Set V)ᶜ, (G.induce (S₁ : Set V)ᶜ).Adj u v →
      (owner u.1 ∈ A ↔ owner v.1 ∈ A) := by
    intro u v huv
    have huvH : H.Adj u.1 v.1 := hGH huv
    have hno_cross_at : ∀ z : V, z ∉ S₁ → ∀ d : H.Dart, d.fst = z →
        (faceOf d ∈ A ↔ faceOf d.symm ∈ A) := by
      intro z hz d hdf
      constructor
      · intro hd; by_contra hds
        have he : s(d.fst, d.snd) ∈ cutEdges A := by
          simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          exact ⟨d.adj, d, rfl, hd, hds⟩
        exact hz (hS₁_no_cut _ he z (hdf ▸ Sym2.mem_mk_left _ _))
      · intro hds; by_contra hd
        have he : s(d.symm.fst, d.symm.snd) ∈ cutEdges A := by
          simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          exact ⟨d.symm.adj, d.symm, rfl, hds, by simpa using hd⟩
        exact hz (hS₁_no_cut _ he z (hdf ▸ Sym2.mem_mk_right _ _))
    have hfst_same_at : ∀ z : V, z ∉ S₁ → ∀ d₁ d₂ : H.Dart, d₁.fst = z → d₂.fst = z →
        (faceOf d₁ ∈ A ↔ faceOf d₂ ∈ A) := by
      intro z hz d₁ d₂ h1 h2'
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d₁ d₂ (h1.trans h2'.symm)
      have hzpow : ∀ n : ℤ, ((M.rot ^ n) d₁).fst = z ∧
          (faceOf d₁ ∈ A ↔ faceOf ((M.rot ^ n) d₁) ∈ A) := by
        intro n
        refine Int.induction_on n (by simp [h1]) ?_ ?_
        · intro m ⟨hf, ih⟩
          rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          refine ⟨by rw [M.rot_fst, hf], ?_⟩
          have hrf : faceOf (M.rot ((M.rot ^ (m : ℤ)) d₁)) =
              faceOf ((M.rot ^ (m : ℤ)) d₁).symm :=
            (Quotient.sound (show Equiv.Perm.SameCycle M.facePerm ((M.rot ^ (m : ℤ)) d₁).symm
              (M.rot ((M.rot ^ (m : ℤ)) d₁)) from
              ⟨(1 : ℤ), by simp [SimpleGraph.PlanarMap.facePerm_apply]⟩)).symm
          rw [hrf]; exact ih.trans (hno_cross_at z hz _ hf)
        · intro m ⟨hf, ih⟩
          rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hfi : (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d₁)).fst = z := by
            have h1' := M.rot_fst (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d₁))
            simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1'
            exact h1'.symm.trans hf
          refine ⟨hfi, ?_⟩
          have hrf : faceOf (M.rot (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d₁))) =
              faceOf (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d₁)).symm :=
            (Quotient.sound (show Equiv.Perm.SameCycle M.facePerm
              (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d₁)).symm
              (M.rot (M.rot⁻¹ ((M.rot ^ (-(m : ℤ))) d₁))) from
              ⟨(1 : ℤ), by simp [SimpleGraph.PlanarMap.facePerm_apply]⟩)).symm
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hrf
          exact ih.trans (hrf ▸ (hno_cross_at z hz _ hfi).symm)
      rw [← hk]; exact (hzpow k).2
    let duv : H.Dart := ⟨(u.1, v.1), huvH⟩
    have h1 := hfst_same_at u.1 u.2 (hdart_at u.1).choose duv (hdart_at u.1).choose_spec rfl
    have h2' := hno_cross_at u.1 u.2 duv rfl
    have h3 := hfst_same_at v.1 v.2 duv.symm (hdart_at v.1).choose rfl (hdart_at v.1).choose_spec
    exact h1.trans (h2'.trans h3)
  -- Conclude the weight bound for every connected component `C` of `G.induce (S₁ : Set V)ᶜ`!
  refine ⟨S₁, hS₁_card, fun C compSet hcompSet => ?_⟩
  by_cases hempty : compSet = ∅
  · rw [hempty, Finset.sum_empty]; linarith
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsame_comp : ∀ x ∈ compSet, owner x.1 ∈ A ↔ owner x₀.1 ∈ A := by
      intro x hx
      have hreach : (G.induce (S₁ : Set V)ᶜ).Reachable x x₀ :=
        SimpleGraph.ConnectedComponent.exact
          ((hcompSet x hx).trans (hcompSet x₀ hx₀).symm)
      obtain ⟨p⟩ := hreach
      clear hx hx₀
      induction p with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (howner_same _ _ hadj).trans ih
    let imgV : Finset V := compSet.image Subtype.val
    have hsum_img : ∑ x ∈ compSet, w x.1 = ∑ v ∈ imgV, w v :=
      (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
    rw [hsum_img]
    by_cases hA0 : owner x₀.1 ∈ A
    · have hsub : imgV ⊆ A.biUnion (fun f => Finset.univ.filter fun v => owner v = f) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨owner x.1, (hsame_comp x hx).mpr hA0, by simp⟩
      calc ∑ v ∈ imgV, w v
          ≤ ∑ v ∈ A.biUnion (fun f => Finset.univ.filter fun v => owner v = f), w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
        _ = ∑ f ∈ A, wF f := by
            rw [Finset.sum_biUnion]
            intro f₁ _ f₂ _ hne; change Disjoint _ _
            rw [Finset.disjoint_left]; intro v h1 h2'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
            exact hne (h1.symm.trans h2')
        _ ≤ W / 2 := hA_le_half
        _ ≤ 2 * W / 3 := by linarith
    · have hsub : imgV ⊆ ((Finset.univ.erase fStar) \ A).biUnion
          (fun f => Finset.univ.filter fun v => owner v = f) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        have hnotA : owner x.1 ∉ A := fun h => hA0 ((hsame_comp x hx).mp h)
        have hnotf : owner x.1 ≠ fStar := fun h => by
          have hmemF : x.1 ∈ FVerts :=
            Finset.mem_image.mpr ⟨(hdart_at x.1).choose, by simp [owner] at h; simp [h],
              (hdart_at x.1).choose_spec⟩
          exact x.2 (Finset.mem_union_right _ hmemF)
        exact Finset.mem_biUnion.mpr
          ⟨owner x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnotf, Finset.mem_univ _⟩, hnotA⟩,
            by simp⟩
      calc ∑ v ∈ imgV, w v
          ≤ ∑ v ∈ ((Finset.univ.erase fStar) \ A).biUnion
              (fun f => Finset.univ.filter fun v => owner v = f), w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
        _ = ∑ f ∈ (Finset.univ.erase fStar) \ A, wF f := by
            rw [Finset.sum_biUnion]
            intro f₁ _ f₂ _ hne; change Disjoint _ _
            rw [Finset.disjoint_left]; intro v h1 h2'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
            exact hne (h1.symm.trans h2')
        _ ≤ 2 * W / 3 := hB_le_two_thirds


end

end Papers.arxiv_1809_07214
