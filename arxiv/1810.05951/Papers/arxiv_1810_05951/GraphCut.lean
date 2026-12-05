module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Shouchuan Zhang, Zhengtang Tan,
   "The relationship between graphs and Nichols braided Lie algebras", arXiv:1810.05951,
   https://arxiv.org/abs/1810.05951v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_05951.GraphCutDefs

/-!
# Existence of Order Cuts or Three-Block Cycles on Finite Connected Graphs

Proof of `exists_goodCutPair_or_goodThreeCycle`: every linearly ordered finite connected simple
graph `(V, G)` with `|V| ≥ 3` admits either a downward-closed connected `2`-cut with a unique
crossing edge (`IsGoodCutPair`), or a `3`-cycle partition `(A, B, C)` (`IsGoodThreeCycle`).

## Main declarations

- `Papers.arxiv_1810_05951.exists_goodCutPair_or_goodThreeCycle`

## Source correspondence

Combinatorial engine supporting Theorem  in
`main.tex` (`arXiv:1810.05951`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1810_05951

section CombinatorialEngine

variable {V : Type*}

private def DagAdj [LinearOrder V] (G : SimpleGraph V) (u v : V) : Prop :=
  u < v ∧ G.Adj u v

private noncomputable def succSet [Fintype V] [LinearOrder V] (G : SimpleGraph V) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ Relation.ReflTransGen (DagAdj G) v y

private lemma mem_succSet [Fintype V] [LinearOrder V] {G : SimpleGraph V} {v y : V} :
    y ∈ succSet G v ↔ Relation.ReflTransGen (DagAdj G) v y := by
  classical
  simp [succSet]

private lemma self_mem_succSet [Fintype V] [LinearOrder V] (G : SimpleGraph V) (v : V) :
    v ∈ succSet G v :=
  mem_succSet.mpr Relation.ReflTransGen.refl

private lemma le_of_dagReach [LinearOrder V] {G : SimpleGraph V} {u v : V}
    (h : Relation.ReflTransGen (DagAdj G) u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt hstep.1)

private lemma dagReach_mono_up [LinearOrder V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsUpClosed G S) {u v : V} (hu : u ∈ S)
    (h : Relation.ReflTransGen (DagAdj G) u v) : v ∈ S := by
  induction h with
  | refl => exact hu
  | tail _ hstep ih => exact hS _ ih _ hstep.1 hstep.2

private lemma isUpClosed_succSet [Fintype V] [LinearOrder V] (G : SimpleGraph V) (v : V) :
    IsUpClosed G (succSet G v) := fun _ hc _ hcy hadj ↦
  mem_succSet.mpr ((mem_succSet.mp hc).tail ⟨hcy, hadj⟩)

private lemma isUpClosed_iff_singleton_sink [LinearOrder V] {G : SimpleGraph V} {t : V} :
    IsUpClosed G ({t} : Finset V) ↔ ∀ y, t < y → ¬ G.Adj t y := by
  constructor
  · intro h y hty hadj
    have hmem := h t (Finset.mem_singleton_self t) y hty hadj
    rw [Finset.mem_singleton] at hmem
    exact ne_of_gt hty hmem
  · intro h c hc y hcy hadj
    rw [Finset.mem_singleton] at hc
    subst hc
    exact False.elim (h y hcy hadj)

private lemma isDownClosed_iff_singleton_source [LinearOrder V] {G : SimpleGraph V} {s : V} :
    IsDownClosed G ({s} : Finset V) ↔ ∀ x, x < s → ¬ G.Adj x s := by
  constructor
  · intro h x hxs hadj
    have hmem := h s (Finset.mem_singleton_self s) x hxs hadj
    rw [Finset.mem_singleton] at hmem
    exact ne_of_lt hxs hmem
  · intro h a ha x hxa hadj
    rw [Finset.mem_singleton] at ha
    subst ha
    exact False.elim (h x hxa hadj)

private lemma isUpClosed_of_up_and_comp [LinearOrder V]
    {G : SimpleGraph V} {U C : Finset V} (hU : IsUpClosed G U) (hC_sub : C ⊆ U)
    (hC_comp : ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) :
    IsUpClosed G C := fun c hc y hcy hadj ↦
  hC_comp c hc y (hU c (hC_sub hc) y hcy hadj) hadj

private lemma isDownClosed_of_down_and_comp [LinearOrder V]
    {G : SimpleGraph V} {D C : Finset V} (hD : IsDownClosed G D) (hC_sub : C ⊆ D)
    (hC_comp : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y → y ∈ C) :
    IsDownClosed G C := fun a ha x hxa hadj ↦
  hC_comp a ha x (hD a (hC_sub ha) x hxa hadj) hadj.symm

private lemma dagReach_avoid_of_upClosed [LinearOrder V] {G : SimpleGraph V} {T : Finset V}
    (hT : IsUpClosed G T) {u v : V} (hu : u ∉ T) (hv : v ∉ T)
    (h : Relation.ReflTransGen (DagAdj G) u v) :
    (G.induce {x | Relation.ReflTransGen (DagAdj G) u x ∧ x ∉ T}).Reachable
      ⟨u, Relation.ReflTransGen.refl, hu⟩ ⟨v, h, hv⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ h_bc ih =>
    have hb : b ∉ T := fun hbT ↦ hv (dagReach_mono_up hT hbT (Relation.ReflTransGen.single h_bc))
    exact (ih hb).trans (SimpleGraph.Adj.reachable h_bc.2)

private lemma isInducedConnected_succSet [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (v : V) : IsInducedConnected G (succSet G v) := by
  have : Nonempty ((succSet G v : Finset V) : Set V) := ⟨⟨v, self_mem_succSet G v⟩⟩
  have reach_from_v : ∀ {x : V} (hr : Relation.ReflTransGen (DagAdj G) v x),
      (G.induce (succSet G v : Set V)).Reachable ⟨v, self_mem_succSet G v⟩
        ⟨x, mem_succSet.mpr hr⟩ := by
    intro x hr
    induction hr with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail y z hyz hstep ih =>
      exact ih.trans (SimpleGraph.Adj.reachable hstep.2)
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  exact (reach_from_v (mem_succSet.mp ha)).symm.trans (reach_from_v (mem_succSet.mp hb))

private lemma isInducedConnected_succSet_sdiff_sink [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (v t : V) (ht : ∀ y, t < y → ¬ G.Adj t y) (hvt : v ≠ t) :
    IsInducedConnected G (succSet G v \ {t}) := by
  have hv_mem : v ∈ succSet G v \ {t} :=
    Finset.mem_sdiff.mpr ⟨self_mem_succSet G v, Finset.notMem_singleton.mpr hvt⟩
  have : Nonempty ((succSet G v \ {t} : Finset V) : Set V) := ⟨⟨v, hv_mem⟩⟩
  have hup_t : IsUpClosed G ({t} : Finset V) := isUpClosed_iff_singleton_sink.mpr ht
  have reach_from_v : ∀ {x : V} (hx : x ∈ succSet G v \ {t}),
      (G.induce ((succSet G v \ {t} : Finset V) : Set V)).Reachable ⟨v, hv_mem⟩ ⟨x, hx⟩ := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hv_not : v ∉ ({t} : Finset V) := Finset.notMem_singleton.mpr hvt
    obtain ⟨w⟩ := dagReach_avoid_of_upClosed hup_t hv_not hx'.2 (mem_succSet.mp hx'.1)
    let φ : G.induce {y | Relation.ReflTransGen (DagAdj G) v y ∧ y ∉ ({t} : Finset V)} →g
        G.induce ((succSet G v \ {t} : Finset V) : Set V) :=
      { toFun := fun z ↦ ⟨z.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨mem_succSet.mpr z.2.1, z.2.2⟩)⟩
        map_rel' := fun {_ _} h ↦ h }
    exact ⟨w.map φ⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  exact (reach_from_v ha).symm.trans (reach_from_v hb)

private lemma exists_sink_reachable [Finite V] [LinearOrder V] {G : SimpleGraph V} (z : V) :
    ∃ t : V, Relation.ReflTransGen (DagAdj G) z t ∧ ∀ y, t < y → ¬ G.Adj t y := by
  classical
  let _ := Fintype.ofFinite V
  have hne : (Finset.univ.filter fun t ↦ Relation.ReflTransGen (DagAdj G) z t).Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨t, ht_mem, ht_max⟩ := (Finset.univ.filter
    fun t ↦ Relation.ReflTransGen (DagAdj G) z t).exists_max_image id hne
  refine ⟨t, (Finset.mem_filter.mp ht_mem).2, fun y hty hadj ↦ ?_⟩
  have hy_mem : y ∈ Finset.univ.filter fun w ↦ Relation.ReflTransGen (DagAdj G) z w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp ht_mem).2.tail ⟨hty, hadj⟩⟩
  exact not_lt_of_ge (ht_max y hy_mem) hty

private lemma exists_dag_pred_of_ne [LinearOrder V] {G : SimpleGraph V} {z t : V}
    (hreach : Relation.ReflTransGen (DagAdj G) z t) (hne : z ≠ t) :
    ∃ y : V, Relation.ReflTransGen (DagAdj G) z y ∧ y < t ∧ G.Adj y t := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hne rfl)
  | @head a b hab hbt ih =>
    by_cases hbt_eq : b = t
    · subst hbt_eq
      exact ⟨a, Relation.ReflTransGen.refl, hab.1, hab.2⟩
    · obtain ⟨y, hby, hyt, hadj⟩ := ih hbt_eq
      exact ⟨y, Relation.ReflTransGen.head hab hby, hyt, hadj⟩

private lemma exists_max_neighbor_dag [Finite V] [LinearOrder V] {G : SimpleGraph V}
    {t y : V} (hy : G.Adj y t) :
    ∃ v : V, Relation.ReflTransGen (DagAdj G) y v ∧ G.Adj v t ∧
      ∀ w, G.Adj w t → ¬ Relation.ReflTransGen (DagAdj G) v w ∨ w = v := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun v ↦
    Relation.ReflTransGen (DagAdj G) y v ∧ G.Adj v t
  have hy_mem : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Relation.ReflTransGen.refl, hy⟩
  obtain ⟨v, hv_mem, hv_max⟩ := S.exists_max_image id ⟨y, hy_mem⟩
  rcases (Finset.mem_filter.mp hv_mem).2 with ⟨hyv, hvt⟩
  refine ⟨v, hyv, hvt, fun w hwt ↦ ?_⟩
  by_cases hvw : Relation.ReflTransGen (DagAdj G) v w
  · right
    have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hyv.trans hvw, hwt⟩
    exact le_antisymm (hv_max w hw_mem) (le_of_dagReach hvw)
  · left; exact hvw

private lemma not_adj_of_max_neighbor_succ [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {t v : V} (hmax : ∀ w, G.Adj w t → ¬ Relation.ReflTransGen (DagAdj G) v w ∨ w = v)
    {x : V} (hx : x ∈ succSet G v) (hxt : G.Adj x t) : x = v :=
  (hmax x hxt).resolve_left (not_not.mpr (mem_succSet.mp hx))

private lemma exists_adj_walk_exit {G : SimpleGraph V} (P : V → Prop) {a b : V}
    (w : G.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y : V, P x ∧ ¬ P y ∧ G.Adj x y := by
  induction w with
  | nil => exact False.elim (hb ha)
  | @cons u v _ hadj _ ih =>
    by_cases hv : P v
    · exact ih hv hb
    · exact ⟨u, v, ha, hv, hadj⟩

private lemma exists_adj_across [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {S : Finset V} (hSne : S.Nonempty) (hS'ne : Sᶜ.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ Sᶜ, G.Adj x y := by
  obtain ⟨a, ha⟩ := hSne
  obtain ⟨b, hb⟩ := hS'ne
  obtain ⟨p⟩ := hG.preconnected a b
  obtain ⟨x, y, hx, hy, hadj⟩ := exists_adj_walk_exit (· ∈ S) p ha (Finset.mem_compl.mp hb)
  exact ⟨x, hx, y, Finset.mem_compl.mpr hy, hadj⟩

private lemma connected_union_of_adj [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : IsInducedConnected G A) (hB : IsInducedConnected G B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hadj : G.Adj a b) :
    IsInducedConnected G (A ∪ B) := by
  have : Nonempty ((A ∪ B : Finset V) : Set V) :=
    ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B ha)⟩⟩
  have hsubA : (A : Set V) ⊆ ((A ∪ B : Finset V) : Set V) := fun _ hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left B hx)
  have hsubB : (B : Set V) ⊆ ((A ∪ B : Finset V) : Set V) := fun _ hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_right A hx)
  have hbridge : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B ha)⟩
      ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right A hb)⟩ :=
    SimpleGraph.Adj.reachable hadj
  have to_a : ∀ (z : V) (hz : z ∈ A ∪ B),
      (G.induce ((A ∪ B : Finset V) : Set V)).Reachable
        ⟨z, Finset.mem_coe.mpr hz⟩
        ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B ha)⟩ := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzA | hzB
    · obtain ⟨w⟩ := hA.preconnected ⟨z, hzA⟩ ⟨a, ha⟩
      let φ : G.induce (A : Set V) →g G.induce ((A ∪ B : Finset V) : Set V) :=
        { toFun := fun u ↦ ⟨u.1, hsubA u.2⟩, map_rel' := fun {_ _} h ↦ h }
      exact ⟨w.map φ⟩
    · obtain ⟨w⟩ := hB.preconnected ⟨z, hzB⟩ ⟨b, hb⟩
      let φ : G.induce (B : Set V) →g G.induce ((A ∪ B : Finset V) : Set V) :=
        { toFun := fun u ↦ ⟨u.1, hsubB u.2⟩, map_rel' := fun {_ _} h ↦ h }
      exact SimpleGraph.Reachable.trans ⟨w.map φ⟩ hbridge.symm
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (to_a x hx).trans (to_a y hy).symm⟩

private lemma connected_mono_reach {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T)
    (hS : IsInducedConnected G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.induce (T : Set V)).Reachable ⟨u, Finset.mem_coe.mpr (hST hu)⟩
      ⟨v, Finset.mem_coe.mpr (hST hv)⟩ := by
  obtain ⟨w⟩ := hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let φ : G.induce (S : Set V) →g G.induce (T : Set V) :=
    { toFun := fun z ↦ ⟨z.1, Finset.mem_coe.mpr (hST z.2)⟩, map_rel' := fun {_ _} h ↦ h }
  exact ⟨w.map φ⟩

private noncomputable def compOfIn [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (y : V) (hy : y ∈ Uᶜ) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦
    ∃ hz : z ∈ Uᶜ, (G.induce ((Uᶜ : Finset V) : Set V)).connectedComponentMk
      ⟨z, Finset.mem_coe.mpr hz⟩ =
      (G.induce ((Uᶜ : Finset V) : Set V)).connectedComponentMk ⟨y, Finset.mem_coe.mpr hy⟩

private lemma mem_compOfIn_self [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {y : V} (hy : y ∈ Uᶜ) : y ∈ compOfIn G U y hy := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, rfl⟩

private lemma compOfIn_subset [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {y : V} (hy : y ∈ Uᶜ) : compOfIn G U y hy ⊆ Uᶜ := by
  classical
  intro z hz
  exact (Finset.mem_filter.mp hz).2.1

private lemma compOfIn_closed [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {y : V} (hy : y ∈ Uᶜ) {a b : V} (ha : a ∈ compOfIn G U y hy) (hbU : b ∈ Uᶜ)
    (hadj : G.Adj a b) : b ∈ compOfIn G U y hy := by
  classical
  rcases (Finset.mem_filter.mp ha).2 with ⟨haU, ha_eq⟩
  have hceq : (G.induce ((Uᶜ : Finset V) : Set V)).connectedComponentMk
      ⟨b, Finset.mem_coe.mpr hbU⟩ =
      (G.induce ((Uᶜ : Finset V) : Set V)).connectedComponentMk ⟨a, Finset.mem_coe.mpr haU⟩ :=
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G.induce ((Uᶜ : Finset V) : Set V)).Adj ⟨a, haU⟩ ⟨b, hbU⟩ from hadj)).symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbU, hceq.trans ha_eq⟩

private lemma compOfIn_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {y : V} (hy : y ∈ Uᶜ) : IsInducedConnected G (compOfIn G U y hy) := by
  classical
  have : Nonempty ((compOfIn G U y hy : Finset V) : Set V) := ⟨⟨y, mem_compOfIn_self hy⟩⟩
  have aux : ∀ {u v : ((Uᶜ : Finset V) : Set V)},
      (G.induce ((Uᶜ : Finset V) : Set V)).Walk u v →
      (hu : u.1 ∈ compOfIn G U y hy) → (hv : v.1 ∈ compOfIn G U y hy) →
      (G.induce (compOfIn G U y hy : Set V)).Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    intro u v w hu hv
    induction w with
    | nil => exact SimpleGraph.Walk.nil
    | @cons u x v hadj _ ih =>
      have hx : x.1 ∈ compOfIn G U y hy := compOfIn_closed hy hu (Finset.mem_coe.mp x.2) hadj
      exact SimpleGraph.Walk.cons
        (show (G.induce (compOfIn G U y hy : Set V)).Adj ⟨u.1, hu⟩ ⟨x.1, hx⟩ from hadj)
        (ih hx hv)
  have reach_from_y : ∀ {z : V} (hz : z ∈ compOfIn G U y hy),
      (G.induce (compOfIn G U y hy : Set V)).Reachable ⟨y, mem_compOfIn_self hy⟩ ⟨z, hz⟩ := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨_, hz_eq⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hz_eq.symm
    exact ⟨aux p (mem_compOfIn_self hy) hz⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ (reach_from_y ha).symm.trans (reach_from_y hb)⟩

private lemma isInducedConnected_compl_of_compOfIn_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {y : V} (hy : y ∈ Uᶜ) (heq : compOfIn G U y hy = Uᶜ) :
    IsInducedConnected G Uᶜ := by
  have h : IsInducedConnected G (compOfIn G U y hy) := compOfIn_connected hy
  rwa [heq] at h

private lemma compOfIn_compl_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {U : Finset V} (hUne : U.Nonempty) (hconnU : IsInducedConnected G U)
    {y : V} (hy : y ∈ Uᶜ) : IsInducedConnected G (compOfIn G U y hy)ᶜ := by
  classical
  let C := compOfIn G U y hy
  have hC_sub : C ⊆ Uᶜ := compOfIn_subset hy
  obtain ⟨u₀, hu₀⟩ := hUne
  have hu₀_compl : u₀ ∈ Cᶜ := Finset.mem_compl.mpr fun h ↦
    Finset.mem_compl.mp (hC_sub h) hu₀
  have : Nonempty ((Cᶜ : Finset V) : Set V) := ⟨⟨u₀, Finset.mem_coe.mpr hu₀_compl⟩⟩
  have hU_sub_C' : U ⊆ Cᶜ := fun u hu ↦
    Finset.mem_compl.mpr fun h ↦ Finset.mem_compl.mp (hC_sub h) hu
  have to_u0 : ∀ {z : V} (hz : z ∈ Cᶜ),
      (G.induce ((Cᶜ : Finset V) : Set V)).Reachable ⟨z, hz⟩ ⟨u₀, hu₀_compl⟩ := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact connected_mono_reach hU_sub_C' hconnU hzU hu₀
    · have hzUc : z ∈ Uᶜ := Finset.mem_compl.mpr hzU
      let M := compOfIn G U z hzUc
      have hM_sub : M ⊆ Uᶜ := compOfIn_subset hzUc
      have hdisj : Disjoint M C := by
        rw [Finset.disjoint_left]
        intro w hwM hwC
        rcases (Finset.mem_filter.mp hwM).2 with ⟨_, hw_eqM⟩
        rcases (Finset.mem_filter.mp hwC).2 with ⟨_, hw_eqC⟩
        have hzC : z ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, hzUc, hw_eqM.symm.trans hw_eqC⟩
        exact Finset.mem_compl.mp hz hzC
      have hM_sub_C' : M ⊆ Cᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
      have hM_ne : M.Nonempty := ⟨z, mem_compOfIn_self hzUc⟩
      have hM'_ne : Mᶜ.Nonempty := ⟨u₀, Finset.mem_compl.mpr fun h ↦
        Finset.mem_compl.mp (hM_sub h) hu₀⟩
      obtain ⟨m, hmM, u, hmu, hadj⟩ := exists_adj_across hG hM_ne hM'_ne
      have huU : u ∈ U := by
        by_contra huU'
        exact Finset.mem_compl.mp hmu
          (compOfIn_closed hzUc hmM (Finset.mem_compl.mpr huU') hadj)
      have hz_m : (G.induce ((Cᶜ : Finset V) : Set V)).Reachable ⟨z, hz⟩
          ⟨m, hM_sub_C' hmM⟩ :=
        connected_mono_reach hM_sub_C' (compOfIn_connected hzUc) (mem_compOfIn_self hzUc) hmM
      have hm_u : (G.induce ((Cᶜ : Finset V) : Set V)).Reachable
          ⟨m, hM_sub_C' hmM⟩ ⟨u, hU_sub_C' huU⟩ :=
        SimpleGraph.Adj.reachable hadj
      exact hz_m.trans (hm_u.trans (connected_mono_reach hU_sub_C' hconnU huU hu₀))
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ (to_u0 ha).trans (to_u0 hb).symm⟩

private lemma exists_adj_comp_to_sdiff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {t : V} (htU : t ∈ U)
    (hU_sub_ne : (U \ {t}).Nonempty) (ht_noncut : IsInducedConnected G ({t} : Finset V)ᶜ)
    {C : Finset V} (hC_sub : C ⊆ Uᶜ) (hC_ne : C.Nonempty)
    (hC_closed : ∀ x ∈ C, ∀ y ∈ Uᶜ, G.Adj x y → y ∈ C) :
    ∃ x ∈ C, ∃ y ∈ U \ {t}, G.Adj x y := by
  have hC_sub_t : C ⊆ ({t} : Finset V)ᶜ := fun x hx ↦
    Finset.mem_compl.mpr fun h ↦ by
      rw [Finset.mem_singleton] at h; subst h
      exact Finset.mem_compl.mp (hC_sub hx) htU
  obtain ⟨c₀, hc₀⟩ := hC_ne
  obtain ⟨u₀, hu₀⟩ := hU_sub_ne
  have hu₀_t : u₀ ∈ ({t} : Finset V)ᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu₀).2
  obtain ⟨p⟩ := ht_noncut.preconnected ⟨c₀, Finset.mem_coe.mpr (hC_sub_t hc₀)⟩
    ⟨u₀, Finset.mem_coe.mpr hu₀_t⟩
  have hu₀_notC : u₀ ∉ C := fun h ↦ Finset.mem_compl.mp (hC_sub h) (Finset.mem_sdiff.mp hu₀).1
  obtain ⟨x, y, hx, hy, hadj⟩ :=
    exists_adj_walk_exit (fun v : (({t} : Finset V)ᶜ : Finset V) ↦ v.1 ∈ C) p hc₀ hu₀_notC
  have hy_ne_t : y.1 ≠ t := fun h ↦
    Finset.mem_compl.mp (Finset.mem_coe.mp y.2) (Finset.mem_singleton.mpr h)
  have hyU : y.1 ∈ U := by
    by_contra hyU'
    exact hy (hC_closed x.1 hx y.1 (Finset.mem_compl.mpr hyU') hadj)
  exact ⟨x.1, hx, y.1, Finset.mem_sdiff.mpr ⟨hyU, Finset.notMem_singleton.mpr hy_ne_t⟩, hadj⟩

private lemma connected_sdiff_singleton_of_components [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {t s : V} (htU : t ∈ U) (hsU : s ∉ U)
    (hU_sub_ne : (U \ {t}).Nonempty) (hU_conn : IsInducedConnected G (U \ {t}))
    (ht_noncut : IsInducedConnected G ({t} : Finset V)ᶜ)
    (hcomp_s : ∀ y ∈ Uᶜ, G.Adj s y → y = s) :
    IsInducedConnected G ({s, t} : Finset V)ᶜ := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU_sub_ne
  have hu₀_st : u₀ ∈ ({s, t} : Finset V)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hsU (h ▸ (Finset.mem_sdiff.mp hu₀).1),
      Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu₀).2⟩
  have : Nonempty ((({s, t} : Finset V)ᶜ : Finset V) : Set V) :=
    ⟨⟨u₀, Finset.mem_coe.mpr hu₀_st⟩⟩
  have hU_sub : U \ {t} ⊆ ({s, t} : Finset V)ᶜ := fun x hx ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hsU (h ▸ hx.1), hx.2⟩
  have h_stay : ∀ {a b : ((Uᶜ : Finset V) : Set V)},
      (G.induce ((Uᶜ : Finset V) : Set V)).Walk a b → a.1 = s → b.1 = s := by
    intro a b w ha_eq
    induction w with
    | nil => exact ha_eq
    | @cons a x b hadj _ ih =>
      exact ih (hcomp_s x.1 (Finset.mem_coe.mp x.2) (ha_eq ▸ hadj))
  have to_u0 : ∀ {z : V} (hz : z ∈ ({s, t} : Finset V)ᶜ),
      (G.induce ((({s, t} : Finset V)ᶜ : Finset V) : Set V)).Reachable
        ⟨z, Finset.mem_coe.mpr hz⟩ ⟨u₀, Finset.mem_coe.mpr hu₀_st⟩ := by
    intro z hz
    have hz_ne_s : z ≠ s := fun h ↦ by simp [h] at hz
    have hz_ne_t : z ≠ t := fun h ↦ by simp [h] at hz
    by_cases hzU : z ∈ U
    · exact connected_mono_reach hU_sub hU_conn (Finset.mem_sdiff.mpr ⟨hzU,
        Finset.notMem_singleton.mpr hz_ne_t⟩) hu₀
    · have hzUc : z ∈ Uᶜ := Finset.mem_compl.mpr hzU
      let M := compOfIn G U z hzUc
      have hM_sub : M ⊆ Uᶜ := compOfIn_subset hzUc
      have hs_notM : s ∉ M := fun hsM ↦ by
        rcases (Finset.mem_filter.mp hsM).2 with ⟨_, hseq⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hseq
        exact hz_ne_s (h_stay p rfl)
      have hM_sub_st : M ⊆ ({s, t} : Finset V)ᶜ := fun x hx ↦ by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hs_notM (h ▸ hx), fun h ↦ Finset.mem_compl.mp (hM_sub hx) (h ▸ htU)⟩
      obtain ⟨m, hmM, y, hyU, hadj⟩ := exists_adj_comp_to_sdiff htU ⟨u₀, hu₀⟩ ht_noncut hM_sub
        ⟨z, mem_compOfIn_self hzUc⟩ (fun a ha b hb hadj ↦ compOfIn_closed hzUc ha hb hadj)
      have hz_m : (G.induce ((({s, t} : Finset V)ᶜ : Finset V) : Set V)).Reachable
          ⟨z, Finset.mem_coe.mpr hz⟩ ⟨m, Finset.mem_coe.mpr (hM_sub_st hmM)⟩ :=
        connected_mono_reach hM_sub_st (compOfIn_connected hzUc) (mem_compOfIn_self hzUc) hmM
      have hm_y : (G.induce ((({s, t} : Finset V)ᶜ : Finset V) : Set V)).Reachable
          ⟨m, Finset.mem_coe.mpr (hM_sub_st hmM)⟩ ⟨y, Finset.mem_coe.mpr (hU_sub hyU)⟩ :=
        SimpleGraph.Adj.reachable hadj
      exact hz_m.trans (hm_y.trans (connected_mono_reach hU_sub hU_conn hyU hu₀))
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ (to_u0 ha).trans (to_u0 hb).symm⟩

private lemma goodCutPair_of_singleton_deg_one [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {v : V}
    (hv_closed : IsDownClosed G ({v} : Finset V) ∨ IsUpClosed G ({v} : Finset V))
    (hv_noncut : IsInducedConnected G ({v} : Finset V)ᶜ)
    (huniq : ∃! w : V, G.Adj v w) :
    ∃ A : Finset V, IsGoodCutPair G A := by
  rcases huniq with ⟨w, hvw, hw_uniq⟩
  have hw_compl : w ∈ ({v} : Finset V)ᶜ :=
    Finset.mem_compl.mpr fun h ↦ G.ne_of_adj hvw (Finset.mem_singleton.mp h).symm
  rcases hv_closed with hdown | hup
  · refine ⟨{v}, ⟨v, Finset.mem_singleton_self v⟩, ⟨w, hw_compl⟩, hdown,
      isInducedConnected_singleton G v, hv_noncut,
      ⟨v, Finset.mem_singleton_self v, w, hw_compl, hvw, fun x' hx' y' _ hxy' ↦ by
        rw [Finset.mem_singleton] at hx'; subst hx'
        exact ⟨rfl, hw_uniq y' hxy'⟩⟩⟩
  · refine ⟨({v} : Finset V)ᶜ, ⟨w, hw_compl⟩, ?_, isDownClosed_compl_iff.mpr hup, hv_noncut, ?_, ?_⟩
    · rw [compl_compl]; exact ⟨v, Finset.mem_singleton_self v⟩
    · rw [compl_compl]; exact isInducedConnected_singleton G v
    · rw [compl_compl]
      refine ⟨w, hw_compl, v, Finset.mem_singleton_self v, hvw.symm, fun x' _ y' hy' hxy' ↦ ?_⟩
      rw [Finset.mem_singleton] at hy'; subst hy'
      exact ⟨hw_uniq x' hxy'.symm, rfl⟩

private lemma isUpClosed_compOfIn_singleton_source [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {s y : V} (hs : ∀ x, x < s → ¬ G.Adj x s) (hy : y ∈ ({s} : Finset V)ᶜ) :
    IsUpClosed G (compOfIn G {s} y hy) := by
  refine isUpClosed_of_up_and_comp (U := ({s} : Finset V)ᶜ) ?_ (compOfIn_subset hy)
    fun _ hx _ hz hadj ↦ compOfIn_closed hy hx hz hadj
  intro c _ z hcz hadj
  exact Finset.mem_compl.mpr fun hzs ↦ by
    rw [Finset.mem_singleton] at hzs
    exact hs c (hzs ▸ hcz) (hzs ▸ hadj)

private lemma deg_ge_two_of_no_goodCutPair [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hnoCut : ∀ A : Finset V, ¬ IsGoodCutPair G A)
    {v : V} (hv_closed : IsDownClosed G ({v} : Finset V) ∨ IsUpClosed G ({v} : Finset V))
    (hv_noncut : IsInducedConnected G ({v} : Finset V)ᶜ) :
    ∃ x y : V, x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hvx⟩ := hG.preconnected.exists_adj_of_nontrivial v
  by_contra hnone
  push Not at hnone
  have huniq : ∃! w : V, G.Adj v w := ⟨x, hvx, fun y hvy ↦ by
    by_contra hyx
    exact hnone x y (Ne.symm hyx) hvx hvy⟩
  rcases goodCutPair_of_singleton_deg_one hv_closed hv_noncut huniq with ⟨A, hA⟩
  exact hnoCut A hA

private lemma deg_ge_two_adj_ne [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hnoCut : ∀ A : Finset V, ¬ IsGoodCutPair G A)
    {v : V} (hv_closed : IsDownClosed G ({v} : Finset V) ∨ IsUpClosed G ({v} : Finset V))
    (hv_noncut : IsInducedConnected G ({v} : Finset V)ᶜ) (u : V) :
    ∃ w : V, w ≠ u ∧ G.Adj v w := by
  obtain ⟨x, y, hxy, hvx, hvy⟩ :=
    deg_ge_two_of_no_goodCutPair hG hcard hnoCut hv_closed hv_noncut
  by_cases hxu : x = u
  · subst hxu; exact ⟨y, hxy.symm, hvy⟩
  · exact ⟨x, hxu, hvx⟩

private lemma exists_goodThreeCycle_of_snk_max [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {t v w : V}
    (ht : ∀ y, t < y → ¬ G.Adj t y) (hvt : G.Adj v t) (hwt : G.Adj w t) (hwv : w ≠ v)
    (hmax : ∀ z, G.Adj z t → ¬ Relation.ReflTransGen (DagAdj G) v z ∨ z = v)
    (ht_noncut : IsInducedConnected G ({t} : Finset V)ᶜ)
    (hA_conn : IsInducedConnected G (succSet G v)ᶜ) :
    ∃ A B C : Finset V, IsGoodThreeCycle G A B C := by
  let A := (succSet G v)ᶜ
  let B := succSet G v \ {t}
  let C := ({t} : Finset V)
  have hv_ne_t : v ≠ t := G.ne_of_adj hvt
  have hw_not_succ : w ∉ succSet G v := fun hw_mem ↦
    hwv (not_adj_of_max_neighbor_succ hmax hw_mem hwt)
  have ht_succ : t ∈ succSet G v := by
    have hv_lt : v < t := lt_of_le_of_ne (not_lt.mp fun htv ↦ ht v htv hvt.symm) hv_ne_t
    exact mem_succSet.mpr (Relation.ReflTransGen.single ⟨hv_lt, hvt⟩)
  have hB_conn : IsInducedConnected G B := isInducedConnected_succSet_sdiff_sink v t ht hv_ne_t
  have hC_conn : IsInducedConnected G C := isInducedConnected_singleton G t
  have hAB_eq : A ∪ B = ({t} : Finset V)ᶜ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (hx | ⟨_, hxt⟩)
      · exact fun h ↦ hx (h ▸ ht_succ)
      · exact hxt
    · intro hxt
      by_cases hx : x ∈ succSet G v
      · exact Or.inr ⟨hx, hxt⟩
      · exact Or.inl hx
  have hBC_eq : B ∪ C = succSet G v := by
    ext x
    simp only [B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hx, _⟩ | rfl) <;> assumption
    · intro hx; by_cases h : x = t <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
  have hCA_conn : IsInducedConnected G (C ∪ A) :=
    connected_union_of_adj hC_conn hA_conn (Finset.mem_singleton_self t)
      (Finset.mem_compl.mpr hw_not_succ) hwt.symm
  refine ⟨A, B, C, ⟨w, Finset.mem_compl.mpr hw_not_succ⟩,
    ⟨v, Finset.mem_sdiff.mpr ⟨self_mem_succSet G v, Finset.notMem_singleton.mpr hv_ne_t⟩⟩,
    ⟨t, Finset.mem_singleton_self t⟩, ?_, ?_, ?_, ?_, ?_, ?_, hA_conn, hB_conn, hC_conn,
    hAB_eq ▸ ht_noncut, hBC_eq ▸ isInducedConnected_succSet G v, hCA_conn, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxA hxB
    exact Finset.mem_compl.mp hxA (Finset.mem_sdiff.mp hxB).1
  · rw [Finset.disjoint_left]; intro x hxB hxC
    exact (Finset.mem_sdiff.mp hxB).2 hxC
  · rw [Finset.disjoint_left]; intro x hxC hxA
    rw [Finset.mem_singleton] at hxC; subst hxC
    exact Finset.mem_compl.mp hxA ht_succ
  · intro x
    by_cases hx : x ∈ succSet G v
    · by_cases hxt : x = t
      · exact Or.inr (Or.inr (Finset.mem_singleton.mpr hxt))
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxt⟩))
    · exact Or.inl (Finset.mem_compl.mpr hx)
  · exact isDownClosed_compl_iff.mpr (isUpClosed_succSet G v)
  · exact isUpClosed_iff_singleton_sink.mpr ht
  · refine Or.inr (Or.inl ⟨v, Finset.mem_sdiff.mpr
        ⟨self_mem_succSet G v, Finset.notMem_singleton.mpr hv_ne_t⟩,
      t, Finset.mem_singleton_self t, hvt, fun x' hx' y' hy' hxy' ↦ ?_⟩)
    rw [Finset.mem_singleton] at hy'; subst hy'
    exact ⟨not_adj_of_max_neighbor_succ hmax (Finset.mem_sdiff.mp hx').1 hxy', rfl⟩

private lemma exists_goodThreeCycle_of_s_t [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {s t : V} (hs_src : ∀ x, x < s → ¬ G.Adj x s)
    (ht_snk : ∀ y, t < y → ¬ G.Adj t y) (hst : G.Adj s t)
    (hB_ne : (({s, t} : Finset V)ᶜ).Nonempty)
    (hB_conn : IsInducedConnected G ({s, t} : Finset V)ᶜ)
    (hs_nbr : ∃ x ∈ ({s, t} : Finset V)ᶜ, G.Adj s x)
    (ht_nbr : ∃ y ∈ ({s, t} : Finset V)ᶜ, G.Adj y t) :
    ∃ A B C : Finset V, IsGoodThreeCycle G A B C := by
  let A : Finset V := {s}
  let B : Finset V := ({s, t} : Finset V)ᶜ
  let C : Finset V := {t}
  have hs_ne_t : s ≠ t := G.ne_of_adj hst
  rcases hs_nbr with ⟨x, hxB, hsx⟩
  rcases ht_nbr with ⟨y, hyB, hyt⟩
  have hA_conn : IsInducedConnected G A := isInducedConnected_singleton G s
  have hC_conn : IsInducedConnected G C := isInducedConnected_singleton G t
  refine ⟨A, B, C, ⟨s, Finset.mem_singleton_self s⟩, hB_ne, ⟨t, Finset.mem_singleton_self t⟩,
    ?_, ?_, ?_, ?_, isDownClosed_iff_singleton_source.mpr hs_src,
    isUpClosed_iff_singleton_sink.mpr ht_snk, hA_conn, hB_conn, hC_conn,
    connected_union_of_adj hA_conn hB_conn (Finset.mem_singleton_self s) hxB hsx,
    connected_union_of_adj hB_conn hC_conn hyB (Finset.mem_singleton_self t) hyt,
    connected_union_of_adj hC_conn hA_conn (Finset.mem_singleton_self t)
      (Finset.mem_singleton_self s) hst.symm, ?_⟩
  · rw [Finset.disjoint_left]; intro z hzA hzB
    rw [Finset.mem_singleton] at hzA; subst hzA; simp [B] at hzB
  · rw [Finset.disjoint_left]; intro z hzB hzC
    rw [Finset.mem_singleton] at hzC; subst hzC; simp [B] at hzB
  · rw [Finset.disjoint_left]; intro z hzC hzA
    rw [Finset.mem_singleton] at hzC hzA; exact hs_ne_t (hzA.symm.trans hzC)
  · intro z
    by_cases hzs : z = s
    · exact Or.inl (Finset.mem_singleton.mpr hzs)
    · by_cases hzt : z = t
      · exact Or.inr (Or.inr (Finset.mem_singleton.mpr hzt))
      · exact Or.inr (Or.inl (by simp [B, hzs, hzt]))
  · refine Or.inr (Or.inr ⟨t, Finset.mem_singleton_self t, s, Finset.mem_singleton_self s,
      hst.symm, fun x' hx' y' hy' _ ↦ ?_⟩)
    rw [Finset.mem_singleton] at hx' hy'; exact ⟨hx', hy'⟩

private def IsUpGood [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ IsUpClosed G S ∧
    IsInducedConnected G S ∧ IsInducedConnected G Sᶜ

private def IsGoodPairSet [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ (IsUpClosed G S ∨ IsDownClosed G S) ∧
    IsInducedConnected G S ∧ IsInducedConnected G Sᶜ

private lemma isUpGood_of_equiv {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    [Fintype W] [DecidableEq W] [LinearOrder W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃o W)
    (he : ∀ a b, H.Adj a b ↔ G.Adj (e.symm a) (e.symm b))
    {S : Finset V} (hS : IsUpGood G S) :
    IsUpGood H (S.map e.toEquiv.toEmbedding) := by
  rcases hS with ⟨hSne, hScne, hup, hSconn, hScconn⟩
  let T : Finset W := S.map e.toEquiv.toEmbedding
  have hT_mem : ∀ x, x ∈ S ↔ e x ∈ T := fun x ↦ by simp [T]
  have hTc_mem : ∀ x, x ∈ Sᶜ ↔ e x ∈ Tᶜ := fun x ↦ by simp [T, Finset.mem_compl]
  refine ⟨?_, ?_, ?_, isInducedConnected_of_equiv e.toEquiv he hT_mem hSconn,
    isInducedConnected_of_equiv e.toEquiv he hTc_mem hScconn⟩
  · rcases hSne with ⟨x, hx⟩; exact ⟨e x, (hT_mem x).mp hx⟩
  · rcases hScne with ⟨x, hx⟩; exact ⟨e x, (hTc_mem x).mp hx⟩
  · intro c hc y hcy hadj
    have hmem := hup (e.symm c) (by simpa [T] using hc) (e.symm y)
      ((e.symm.lt_iff_lt).mpr hcy) ((he c y).mp hadj)
    simpa [T] using hmem

private lemma isGoodPairSet_of_isUpGood [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} (h : IsUpGood G S) : IsGoodPairSet G S :=
  ⟨h.1, h.2.1, Or.inl h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma isUpGood_of_isGoodPairSet_dual [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (S : Finset V) (hS : IsGoodPairSet G S) (hdown : IsDownClosed G S) :
    IsUpGood (G.comap OrderDual.ofDual) (S.map OrderDual.toDual.toEmbedding) := by
  rcases hS with ⟨hSne, hScne, _, hSconn, hScconn⟩
  let T : Finset Vᵒᵈ := S.map OrderDual.toDual.toEmbedding
  refine ⟨?_, ?_, ?_, (isInducedConnected_dual_iff G S).mpr hSconn, ?_⟩
  · rcases hSne with ⟨x, hx⟩; exact ⟨OrderDual.toDual x, by simp [hx]⟩
  · rcases hScne with ⟨x, hx⟩
    exact ⟨OrderDual.toDual x, Finset.mem_compl.mpr (by simpa [T] using Finset.mem_compl.mp hx)⟩
  · intro c hc y hcy hadj
    have hmem :=
      hdown (OrderDual.ofDual c) (by simpa [T] using hc) (OrderDual.ofDual y) hcy hadj.symm
    simpa [T] using hmem
  · exact isInducedConnected_of_equiv OrderDual.toDual (fun _ _ ↦ Iff.rfl)
      (S := Sᶜ) (T := Tᶜ) (fun x ↦ by simp [T, Finset.mem_compl]) hScconn

private lemma isGoodPairSet_of_dual_up [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) (S' : Finset Vᵒᵈ)
    (hS' : IsGoodPairSet (G.comap OrderDual.ofDual) S') :
    IsGoodPairSet G (S'.map OrderDual.ofDual.toEmbedding) := by
  rcases hS' with ⟨hSne', hScne', hcl', hconn', hcconn'⟩
  let S : Finset V := S'.map OrderDual.ofDual.toEmbedding
  have hcl : IsUpClosed G S ∨ IsDownClosed G S := by
    rcases hcl' with hup' | hdown'
    · right
      intro a ha x hxa hadj
      have hmem := hup' (OrderDual.toDual a) (by simpa [S] using ha)
        (OrderDual.toDual x) hxa hadj.symm
      simpa [S] using hmem
    · left
      intro c hc y hcy hadj
      have hmem := hdown' (OrderDual.toDual c) (by simpa [S] using hc)
        (OrderDual.toDual y) hcy hadj.symm
      simpa [S] using hmem
  refine ⟨?_, ?_, hcl,
    isInducedConnected_of_equiv OrderDual.ofDual (fun _ _ ↦ Iff.rfl)
      (S := S') (T := S) (fun _ ↦ by simp [S]) hconn',
    isInducedConnected_of_equiv OrderDual.ofDual (fun _ _ ↦ Iff.rfl)
      (S := S'ᶜ) (T := Sᶜ) (fun _ ↦ by simp [S, Finset.mem_compl]) hcconn'⟩
  · rcases hSne' with ⟨x, hx⟩; exact ⟨OrderDual.ofDual x, by simp [hx]⟩
  · rcases hScne' with ⟨x, hx⟩
    exact ⟨OrderDual.ofDual x, Finset.mem_compl.mpr (by simpa [S] using Finset.mem_compl.mp hx)⟩

private lemma exists_upGood_or_dual [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (∃ S : Finset V, IsUpGood G S) ∨
      (∃ S' : Finset Vᵒᵈ, IsUpGood (G.comap OrderDual.ofDual) S') := by
  have : Nonempty V := hG.nonempty
  obtain ⟨s, -, hs_min⟩ := Finset.univ.exists_min_image id (Finset.univ_nonempty (α := V))
  have hs_src : ∀ x, x < s → ¬ G.Adj x s := fun x hxs _ ↦
    not_lt_of_ge (hs_min x (Finset.mem_univ x)) hxs
  have hsc_ne : ({s} : Finset V)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
    omega
  by_cases hs_noncut : IsInducedConnected G ({s} : Finset V)ᶜ
  · right
    obtain ⟨y, hy⟩ := hsc_ne
    let T : Finset Vᵒᵈ := ({s} : Finset V).map OrderDual.toDual.toEmbedding
    refine ⟨T, ⟨OrderDual.toDual s, by simp [T]⟩,
      ⟨OrderDual.toDual y, Finset.mem_compl.mpr (by simpa [T] using Finset.mem_compl.mp hy)⟩,
      ?_, (isInducedConnected_dual_iff G {s}).mpr (isInducedConnected_singleton G s), ?_⟩
    · intro c hc z hcz hadj
      have hcs : OrderDual.ofDual c = s := by
        rw [Finset.mem_map] at hc
        rcases hc with ⟨x, hx, rfl⟩
        exact Finset.mem_singleton.mp hx
      have hcz' : OrderDual.ofDual z < s := by
        change OrderDual.toDual s < OrderDual.toDual (OrderDual.ofDual z)
        rw [← hcs]; exact hcz
      exact False.elim (hs_src _ hcz' (by simpa [hcs] using hadj.symm))
    · exact isInducedConnected_of_equiv OrderDual.toDual (fun _ _ ↦ Iff.rfl)
        (S := ({s} : Finset V)ᶜ) (T := Tᶜ) (fun _ ↦ by simp [T, Finset.mem_compl]) hs_noncut
  · left
    obtain ⟨y, hy⟩ := hsc_ne
    let C := compOfIn G {s} y hy
    refine ⟨C, ⟨y, mem_compOfIn_self hy⟩, ⟨s, Finset.mem_compl.mpr fun h ↦
        Finset.mem_compl.mp (compOfIn_subset hy h) (Finset.mem_singleton_self s)⟩,
      isUpClosed_compOfIn_singleton_source hs_src hy, compOfIn_connected hy,
      compOfIn_compl_connected hG ⟨s, Finset.mem_singleton_self s⟩
        (isInducedConnected_singleton G s) hy⟩

private lemma exists_upGood_ge2_or_dual [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hnoCut : ∀ A : Finset V, ¬ IsGoodCutPair G A)
    (hnoThree : ∀ A B C : Finset V, ¬ IsGoodThreeCycle G A B C)
    (S₀ : Finset V) (hS₀ : IsUpGood G S₀) :
    (∃ S : Finset V, IsUpGood G S ∧ 2 ≤ S.card) ∨
      (∃ S' : Finset Vᵒᵈ, IsUpGood (G.comap OrderDual.ofDual) S' ∧ 2 ≤ S'.card) := by
  by_cases h2 : 2 ≤ S₀.card
  · exact Or.inl ⟨S₀, hS₀, h2⟩
  · rcases hS₀ with ⟨hS_ne, _, hS_up, _, hSc_conn⟩
    have hcard1 : S₀.card = 1 := by
      have : 1 ≤ S₀.card := Finset.Nonempty.card_pos hS_ne
      omega
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hcard1
    subst ht_eq
    have ht_snk : ∀ y, t < y → ¬ G.Adj t y := isUpClosed_iff_singleton_sink.mp hS_up
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₀, hv₀t⟩ := hG.preconnected.exists_adj_of_nontrivial t
    obtain ⟨v, _, hvt, hvmax⟩ := exists_max_neighbor_dag hv₀t.symm
    obtain ⟨w, hwv, htw⟩ := deg_ge_two_adj_ne hG (by omega) hnoCut (Or.inr hS_up) hSc_conn v
    have hw_not_succ : w ∉ succSet G v := fun hw_mem ↦
      hwv (not_adj_of_max_neighbor_succ hvmax hw_mem htw.symm)
    have hA_disconn : ¬ IsInducedConnected G (succSet G v)ᶜ := fun hA_conn ↦ by
      obtain ⟨A, B, C, h3⟩ :=
        exists_goodThreeCycle_of_snk_max ht_snk hvt htw.symm hwv hvmax hSc_conn hA_conn
      exact hnoThree A B C h3
    have hw_compl : w ∈ (succSet G v)ᶜ := Finset.mem_compl.mpr hw_not_succ
    let M := compOfIn G (succSet G v) w hw_compl
    have hM_sub : M ⊆ (succSet G v)ᶜ := compOfIn_subset hw_compl
    have hM_ne : M.Nonempty := ⟨w, mem_compOfIn_self hw_compl⟩
    have hM'_ne : Mᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr fun h ↦
      Finset.mem_compl.mp (hM_sub h) (self_mem_succSet G v)⟩
    have hM_conn : IsInducedConnected G M := compOfIn_connected hw_compl
    have hM'_conn : IsInducedConnected G Mᶜ :=
      compOfIn_compl_connected hG ⟨v, self_mem_succSet G v⟩ (isInducedConnected_succSet G v)
        hw_compl
    have hM_down : IsDownClosed G M := isDownClosed_of_down_and_comp
      (isDownClosed_compl_iff.mpr (isUpClosed_succSet G v)) hM_sub
      (fun a ha b hb hadj ↦ compOfIn_closed hw_compl ha hb hadj)
    by_cases hM2 : 2 ≤ M.card
    · right
      exact ⟨M.map OrderDual.toDual.toEmbedding,
        isUpGood_of_isGoodPairSet_dual G M
          ⟨hM_ne, hM'_ne, Or.inr hM_down, hM_conn, hM'_conn⟩ hM_down,
        by simpa using hM2⟩
    · exfalso
      have hM1 : M.card = 1 := by
        have : 1 ≤ M.card := Finset.Nonempty.card_pos hM_ne
        omega
      obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hM1
      have hws : w = s := by
        have hwM : w ∈ M := mem_compOfIn_self hw_compl
        rw [hs_eq, Finset.mem_singleton] at hwM; exact hwM
      subst hws
      have hM_down' : IsDownClosed G ({w} : Finset V) := hs_eq ▸ hM_down
      have hs_src : ∀ x, x < w → ¬ G.Adj x w := isDownClosed_iff_singleton_source.mp hM_down'
      have hM'_conn' : IsInducedConnected G ({w} : Finset V)ᶜ := hs_eq ▸ hM'_conn
      have hcomp_w : ∀ y ∈ (succSet G v)ᶜ, G.Adj w y → y = w := fun y hy hadj ↦ by
        have hyM : y ∈ M := compOfIn_closed hw_compl (mem_compOfIn_self hw_compl) hy hadj
        rw [hs_eq, Finset.mem_singleton] at hyM
        exact hyM
      have hv_ne_t : v ≠ t := G.ne_of_adj hvt
      have ht_succ : t ∈ succSet G v := mem_succSet.mpr (Relation.ReflTransGen.single
        ⟨lt_of_le_of_ne (not_lt.mp fun htv ↦ ht_snk v htv hvt.symm) hv_ne_t, hvt⟩)
      have hB_conn : IsInducedConnected G ({w, t} : Finset V)ᶜ :=
        connected_sdiff_singleton_of_components ht_succ hw_not_succ
          ⟨v, Finset.mem_sdiff.mpr ⟨self_mem_succSet G v, Finset.notMem_singleton.mpr hv_ne_t⟩⟩
          (isInducedConnected_succSet_sdiff_sink v t ht_snk hv_ne_t) hSc_conn hcomp_w
      obtain ⟨x, hxw_ne, hwx⟩ := deg_ge_two_adj_ne hG (by omega) hnoCut (Or.inl hM_down')
        hM'_conn' t
      have hx_B : x ∈ ({w, t} : Finset V)ᶜ := by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ G.ne_of_adj hwx h.symm, hxw_ne⟩
      have hv_B : v ∈ ({w, t} : Finset V)ᶜ := by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hwv.symm, hv_ne_t⟩
      obtain ⟨A, B, C, h3⟩ := exists_goodThreeCycle_of_s_t hs_src ht_snk htw.symm
        ⟨v, hv_B⟩ hB_conn ⟨x, hx_B, hwx⟩ ⟨v, hv_B, hvt⟩
      exact hnoThree A B C h3

private lemma exists_upGood_min_ge2_or_dual [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hnoCut : ∀ A : Finset V, ¬ IsGoodCutPair G A)
    (hnoThree : ∀ A B C : Finset V, ¬ IsGoodThreeCycle G A B C) :
    (∃ S : Finset V, IsUpGood G S ∧ 2 ≤ S.card ∧
        ∀ T : Finset V, IsGoodPairSet G T → 2 ≤ T.card → S.card ≤ T.card) ∨
      (∃ S' : Finset Vᵒᵈ, IsUpGood (G.comap OrderDual.ofDual) S' ∧ 2 ≤ S'.card ∧
        ∀ T' : Finset Vᵒᵈ, IsGoodPairSet (G.comap OrderDual.ofDual) T' →
          2 ≤ T'.card → S'.card ≤ T'.card) := by
  have hnoCut_dual : ∀ A' : Finset Vᵒᵈ, ¬ IsGoodCutPair (G.comap OrderDual.ofDual) A' :=
    fun A' hA' ↦ by
      let C : Finset V := A'.map OrderDual.ofDual.toEmbedding
      have hmap : C.map OrderDual.toDual.toEmbedding = A' := by ext x; simp [C]
      exact hnoCut Cᶜ (isGoodCutPair_dual G C (hmap ▸ hA'))
  have hnoThree_dual : ∀ A' B' C' : Finset Vᵒᵈ,
      ¬ IsGoodThreeCycle (G.comap OrderDual.ofDual) A' B' C' := fun A' B' C' h ↦ by
    let A : Finset V := A'.map OrderDual.ofDual.toEmbedding
    let B : Finset V := B'.map OrderDual.ofDual.toEmbedding
    let C : Finset V := C'.map OrderDual.ofDual.toEmbedding
    have hA : A.map OrderDual.toDual.toEmbedding = A' := by ext x; simp [A]
    have hB : B.map OrderDual.toDual.toEmbedding = B' := by ext x; simp [B]
    have hC : C.map OrderDual.toDual.toEmbedding = C' := by ext x; simp [C]
    exact hnoThree _ _ _ (isGoodThreeCycle_dual G A B C (hA ▸ hB ▸ hC ▸ h))
  have hG_dual : (G.comap OrderDual.ofDual).Connected :=
    (SimpleGraph.Iso.connected_iff
      { toEquiv := OrderDual.ofDual, map_rel_iff' := Iff.rfl }).mp hG
  have h_ex : ∃ S : Finset V, IsGoodPairSet G S ∧ 2 ≤ S.card := by
    have hdual_ex : (∃ S : Finset V, IsUpGood G S ∧ 2 ≤ S.card) ∨
        (∃ S' : Finset Vᵒᵈ, IsUpGood (G.comap OrderDual.ofDual) S' ∧ 2 ≤ S'.card) := by
      rcases exists_upGood_or_dual hG (by omega) with ⟨S₀, hS₀⟩ | ⟨S₀', hS₀'⟩
      · exact exists_upGood_ge2_or_dual hG hcard hnoCut hnoThree S₀ hS₀
      · rw [or_comm]
        rcases exists_upGood_ge2_or_dual hG_dual (by simpa using hcard)
            hnoCut_dual hnoThree_dual S₀' hS₀' with ⟨S', hS'⟩ | ⟨S'', hS''⟩
        · exact Or.inl ⟨S', hS'⟩
        · let e : Vᵒᵈᵒᵈ ≃o V :=
            { toFun := fun x ↦ OrderDual.ofDual (OrderDual.ofDual x)
              invFun := fun x ↦ OrderDual.toDual (OrderDual.toDual x)
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          exact Or.inr ⟨S''.map e.toEquiv.toEmbedding,
            isUpGood_of_equiv e (fun _ _ ↦ Iff.rfl) hS''.1, by simpa using hS''.2⟩
    rcases hdual_ex with ⟨S, hS, h2⟩ | ⟨S', hS', h2⟩
    · exact ⟨S, isGoodPairSet_of_isUpGood hS, h2⟩
    · exact ⟨S'.map OrderDual.ofDual.toEmbedding,
        isGoodPairSet_of_dual_up G S' (isGoodPairSet_of_isUpGood hS'), by simpa using h2⟩
  classical
  let F : Finset (Finset V) := Finset.univ.filter fun S ↦ IsGoodPairSet G S ∧ 2 ≤ S.card
  rcases h_ex with ⟨S₀, hS₀, h2⟩
  obtain ⟨S, hSF, hmin⟩ := F.exists_min_image Finset.card
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀, h2⟩⟩
  have hS := (Finset.mem_filter.mp hSF).2.1
  have hS2 := (Finset.mem_filter.mp hSF).2.2
  have hSmin : ∀ T : Finset V, IsGoodPairSet G T → 2 ≤ T.card → S.card ≤ T.card :=
    fun T hT hT2 ↦ hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT, hT2⟩)
  rcases hS.2.2.1 with hup | hdown
  · exact Or.inl ⟨S, ⟨hS.1, hS.2.1, hup, hS.2.2.2.1, hS.2.2.2.2⟩, hS2, hSmin⟩
  · right
    refine ⟨S.map OrderDual.toDual.toEmbedding,
      isUpGood_of_isGoodPairSet_dual G S hS hdown, by simpa using hS2, fun T' hT' hT'2 ↦ ?_⟩
    simpa using hSmin (T'.map OrderDual.ofDual.toEmbedding)
      (isGoodPairSet_of_dual_up G T' hT') (by simpa using hT'2)

private lemma exists_cut_or_three_of_upGood_min [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hnoCut : ∀ A : Finset V, ¬ IsGoodCutPair G A)
    (hnoThree : ∀ A B C : Finset V, ¬ IsGoodThreeCycle G A B C)
    {S : Finset V} (hS : IsUpGood G S) (hS2 : 2 ≤ S.card)
    (hSmin : ∀ T : Finset V, IsGoodPairSet G T → 2 ≤ T.card → S.card ≤ T.card) : False := by
  classical
  rcases hS with ⟨hSne, hScne, hSup, hSconn, hScconn⟩
  have hsink_noncut : ∀ t ∈ S, (∀ y, t < y → ¬ G.Adj t y) →
      IsInducedConnected G ({t} : Finset V)ᶜ := by
    intro t htS ht_snk
    by_contra hdis
    obtain ⟨x₀, hx₀⟩ := hScne
    have hSc_sub_t : Sᶜ ⊆ ({t} : Finset V)ᶜ := fun w hw ↦
      Finset.mem_compl.mpr fun h ↦ by
        rw [Finset.mem_singleton] at h; subst h; exact Finset.mem_compl.mp hw htS
    have hx₀_t : x₀ ∈ ({t} : Finset V)ᶜ := hSc_sub_t hx₀
    let M₀ := compOfIn G {t} x₀ hx₀_t
    have hSc_sub_M₀ : Sᶜ ⊆ M₀ := fun z hz ↦ by
      have hz_t : z ∈ ({t} : Finset V)ᶜ := hSc_sub_t hz
      have hr := connected_mono_reach hSc_sub_t hScconn hz hx₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_t,
        SimpleGraph.ConnectedComponent.eq.mpr hr⟩
    have hM₀_ne : M₀ ≠ ({t} : Finset V)ᶜ := fun heq ↦
      hdis (isInducedConnected_compl_of_compOfIn_eq hx₀_t heq)
    have hex : ∃ y ∈ ({t} : Finset V)ᶜ, y ∉ M₀ := by
      by_contra hall
      push Not at hall
      exact hM₀_ne (Finset.Subset.antisymm (compOfIn_subset hx₀_t) hall)
    rcases hex with ⟨y, hy_t, hy_notM₀⟩
    let C := compOfIn G {t} y hy_t
    have hC_sub : C ⊆ ({t} : Finset V)ᶜ := compOfIn_subset hy_t
    have hC_sub_S : C ⊆ S \ {t} := fun z hz ↦ by
      have hz_t : z ≠ t := by
        simpa [Finset.mem_compl, Finset.mem_singleton] using hC_sub hz
      refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hz_t⟩
      by_contra hzSc
      have hzc := hSc_sub_M₀ (Finset.mem_compl.mpr hzSc)
      rcases (Finset.mem_filter.mp hz).2 with ⟨_, hz_eq⟩
      rcases (Finset.mem_filter.mp hzc).2 with ⟨_, hz_eq₀⟩
      exact hy_notM₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_t, hz_eq.symm.trans hz_eq₀⟩)
    have hC_ne : C.Nonempty := ⟨y, mem_compOfIn_self hy_t⟩
    have hC'_ne : Cᶜ.Nonempty := ⟨t, Finset.mem_compl.mpr fun h ↦
      (Finset.mem_sdiff.mp (hC_sub_S h)).2 (Finset.mem_singleton_self t)⟩
    have hC_down : IsDownClosed G C := isDownClosed_of_down_and_comp
      (isDownClosed_compl_iff.mpr (isUpClosed_iff_singleton_sink.mpr ht_snk)) hC_sub
      (fun a ha b hb hadj ↦ compOfIn_closed hy_t ha hb hadj)
    have hC_conn : IsInducedConnected G C := compOfIn_connected hy_t
    have hC'_conn : IsInducedConnected G Cᶜ :=
      compOfIn_compl_connected hG ⟨t, Finset.mem_singleton_self t⟩
        (isInducedConnected_singleton G t) hy_t
    have hC_lt : C.card < S.card := by
      have hsub : C ⊆ S.erase t := by simpa [Finset.erase_eq] using hC_sub_S
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem htS)
    have hC1 : C.card = 1 := by
      by_contra hCnot1
      have hC2 : 2 ≤ C.card := by have := Finset.Nonempty.card_pos hC_ne; omega
      have hle := hSmin C ⟨hC_ne, hC'_ne, Or.inr hC_down, hC_conn, hC'_conn⟩ hC2
      omega
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hC1
    have hst : G.Adj s t := by
      obtain ⟨a, haC, b, hbC', hadj⟩ := exists_adj_across hG hC_ne hC'_ne
      have has : a = s := by rw [hs_eq, Finset.mem_singleton] at haC; exact haC
      subst has
      have hbt : b = t := by
        by_contra hb_ne_t
        have hb_compl : b ∈ ({t} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hb_ne_t])
        have ha_mem : a ∈ C := by simp [hs_eq]
        exact Finset.mem_compl.mp hbC' (compOfIn_closed hy_t ha_mem hb_compl hadj)
      subst hbt
      exact hadj
    have huniq : ∃! w : V, G.Adj s w := ⟨t, hst, fun w hsw ↦ by
      by_contra hw_ne_t
      have hw_compl : w ∈ ({t} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hw_ne_t])
      have hs_mem : s ∈ C := by simp [hs_eq]
      have hwC : w ∈ C := compOfIn_closed hy_t hs_mem hw_compl hsw
      rw [hs_eq, Finset.mem_singleton] at hwC
      exact G.ne_of_adj hsw hwC.symm⟩
    have hC_down' : IsDownClosed G ({s} : Finset V) := hs_eq ▸ hC_down
    have hC'_conn' : IsInducedConnected G ({s} : Finset V)ᶜ := hs_eq ▸ hC'_conn
    obtain ⟨A, hA⟩ := goodCutPair_of_singleton_deg_one (Or.inl hC_down') hC'_conn' huniq
    exact hnoCut A hA
  have descent : ∀ k : ℕ, ∀ t v : V,
      t ∈ S → (∀ y, t < y → ¬ G.Adj t y) →
      v ∈ S → G.Adj v t →
      (∀ w, G.Adj w t → ¬ Relation.ReflTransGen (DagAdj G) v w ∨ w = v) →
      (succSet G v).card = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t v htS ht_snk hvS hvt hvmax hk
      have hsucc_sub : succSet G v ⊆ S := fun x hx ↦
        dagReach_mono_up hSup hvS (mem_succSet.mp hx)
      have ht_noncut := hsink_noncut t htS ht_snk
      obtain ⟨w, hwv, htw⟩ := deg_ge_two_adj_ne hG (by omega) hnoCut
        (Or.inr (isUpClosed_iff_singleton_sink.mpr ht_snk)) ht_noncut v
      have hw_not_succ : w ∉ succSet G v := fun hw_mem ↦
        hwv (not_adj_of_max_neighbor_succ hvmax hw_mem htw.symm)
      have hA_disconn : ¬ IsInducedConnected G (succSet G v)ᶜ := fun hA_conn ↦ by
        obtain ⟨A, B, C, h3⟩ :=
          exists_goodThreeCycle_of_snk_max ht_snk hvt htw.symm hwv hvmax ht_noncut hA_conn
        exact hnoThree A B C h3
      obtain ⟨x₀, hx₀⟩ := hScne
      have hSc_sub_U : Sᶜ ⊆ (succSet G v)ᶜ := fun w hw ↦
        Finset.mem_compl.mpr fun h ↦ Finset.mem_compl.mp hw (hsucc_sub h)
      have hx₀_U : x₀ ∈ (succSet G v)ᶜ := hSc_sub_U hx₀
      let M₀ := compOfIn G (succSet G v) x₀ hx₀_U
      have hSc_sub_M₀ : Sᶜ ⊆ M₀ := fun z hz ↦ by
        have hz_U : z ∈ (succSet G v)ᶜ := hSc_sub_U hz
        have hr := connected_mono_reach hSc_sub_U hScconn hz hx₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_U,
          SimpleGraph.ConnectedComponent.eq.mpr hr⟩
      have hM₀_ne : M₀ ≠ (succSet G v)ᶜ := fun heq ↦
        hA_disconn (isInducedConnected_compl_of_compOfIn_eq hx₀_U heq)
      have hex : ∃ y ∈ (succSet G v)ᶜ, y ∉ M₀ := by
        by_contra hall
        push Not at hall
        exact hM₀_ne (Finset.Subset.antisymm (compOfIn_subset hx₀_U) hall)
      rcases hex with ⟨y, hy_U, hy_notM₀⟩
      let C := compOfIn G (succSet G v) y hy_U
      have hC_sub : C ⊆ (succSet G v)ᶜ := compOfIn_subset hy_U
      have hC_sub_S : C ⊆ S \ succSet G v := fun z hz ↦ by
        refine Finset.mem_sdiff.mpr ⟨?_, Finset.mem_compl.mp (hC_sub hz)⟩
        by_contra hzSc
        have hzc := hSc_sub_M₀ (Finset.mem_compl.mpr hzSc)
        rcases (Finset.mem_filter.mp hz).2 with ⟨_, hz_eq⟩
        rcases (Finset.mem_filter.mp hzc).2 with ⟨_, hz_eq₀⟩
        exact hy_notM₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_U, hz_eq.symm.trans hz_eq₀⟩)
      have hC_ne : C.Nonempty := ⟨y, mem_compOfIn_self hy_U⟩
      have hC'_ne : Cᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr fun h ↦
        Finset.mem_compl.mp (hC_sub h) (self_mem_succSet G v)⟩
      have hC_down : IsDownClosed G C := isDownClosed_of_down_and_comp
        (isDownClosed_compl_iff.mpr (isUpClosed_succSet G v)) hC_sub
        (fun a ha b hb hadj ↦ compOfIn_closed hy_U ha hb hadj)
      have hC_conn : IsInducedConnected G C := compOfIn_connected hy_U
      have hC'_conn : IsInducedConnected G Cᶜ :=
        compOfIn_compl_connected hG ⟨v, self_mem_succSet G v⟩ (isInducedConnected_succSet G v) hy_U
      have hC_lt : C.card < S.card := by
        have hsub : C ⊆ S.erase v := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hzv ↦
            Finset.mem_compl.mp (hC_sub hz) (hzv ▸ self_mem_succSet G v),
            (Finset.mem_sdiff.mp (hC_sub_S hz)).1⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvS)
      have hC1 : C.card = 1 := by
        by_contra hCnot1
        have hC2 : 2 ≤ C.card := by have := Finset.Nonempty.card_pos hC_ne; omega
        have hle := hSmin C ⟨hC_ne, hC'_ne, Or.inr hC_down, hC_conn, hC'_conn⟩ hC2
        omega
      obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hC1
      have hys : y = s := by
        have hyC : y ∈ C := mem_compOfIn_self hy_U
        rw [hs_eq, Finset.mem_singleton] at hyC; exact hyC
      have hs_not_succ : s ∉ succSet G v := hys ▸ Finset.mem_compl.mp hy_U
      have hC_down' : IsDownClosed G ({s} : Finset V) := hs_eq ▸ hC_down
      have hs_src : ∀ x, x < s → ¬ G.Adj x s := isDownClosed_iff_singleton_source.mp hC_down'
      have hC'_conn' : IsInducedConnected G ({s} : Finset V)ᶜ := hs_eq ▸ hC'_conn
      have hcomp_s : ∀ q ∈ (succSet G v)ᶜ, G.Adj s q → q = s := fun q hq hadj ↦ by
        have hys' : s ∈ C := by simp [hs_eq]
        have hqC : q ∈ C := compOfIn_closed hy_U hys' hq hadj
        rw [hs_eq, Finset.mem_singleton] at hqC; exact hqC
      have hv_ne_t : v ≠ t := G.ne_of_adj hvt
      have ht_succ : t ∈ succSet G v := mem_succSet.mpr (Relation.ReflTransGen.single
        ⟨lt_of_le_of_ne (not_lt.mp fun htv ↦ ht_snk v htv hvt.symm) hv_ne_t, hvt⟩)
      have hst_not : ¬ G.Adj s t := fun hst ↦ by
        have hB_conn : IsInducedConnected G ({s, t} : Finset V)ᶜ :=
          connected_sdiff_singleton_of_components ht_succ hs_not_succ
            ⟨v, Finset.mem_sdiff.mpr ⟨self_mem_succSet G v, Finset.notMem_singleton.mpr hv_ne_t⟩⟩
            (isInducedConnected_succSet_sdiff_sink v t ht_snk hv_ne_t) ht_noncut hcomp_s
        obtain ⟨x, hxt_ne, hsx⟩ :=
          deg_ge_two_adj_ne hG (by omega) hnoCut (Or.inl hC_down') hC'_conn' t
        have hx_B : x ∈ ({s, t} : Finset V)ᶜ := by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ G.ne_of_adj hsx h.symm, hxt_ne⟩
        have hv_B : v ∈ ({s, t} : Finset V)ᶜ := by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hs_not_succ (h ▸ self_mem_succSet G v), hv_ne_t⟩
        obtain ⟨A, B, C', h3⟩ := exists_goodThreeCycle_of_s_t hs_src ht_snk hst
          ⟨v, hv_B⟩ hB_conn ⟨x, hx_B, hsx⟩ ⟨v, hv_B, hvt⟩
        exact hnoThree A B C' h3
      obtain ⟨z, hzv_ne, hsz⟩ :=
        deg_ge_two_adj_ne hG (by omega) hnoCut (Or.inl hC_down') hC'_conn' v
      have hz_succ : z ∈ succSet G v := by
        by_contra hz_not
        have hzs := hcomp_s z (Finset.mem_compl.mpr hz_not) hsz
        exact G.ne_of_adj hsz hzs.symm
      have hzS : z ∈ S := hsucc_sub hz_succ
      by_cases hz_snk : ∀ q, z < q → ¬ G.Adj z q
      · have hz_noncut := hsink_noncut z hzS hz_snk
        have hB_conn : IsInducedConnected G ({s, z} : Finset V)ᶜ :=
          connected_sdiff_singleton_of_components hz_succ hs_not_succ
            ⟨v, Finset.mem_sdiff.mpr ⟨self_mem_succSet G v,
              Finset.notMem_singleton.mpr hzv_ne.symm⟩⟩
            (isInducedConnected_succSet_sdiff_sink v z hz_snk hzv_ne.symm) hz_noncut hcomp_s
        obtain ⟨x, hxz_ne, hsx⟩ :=
          deg_ge_two_adj_ne hG (by omega) hnoCut (Or.inl hC_down') hC'_conn' z
        obtain ⟨p, hzp_reach, _, hpz⟩ :=
          exists_dag_pred_of_ne (mem_succSet.mp hz_succ) hzv_ne.symm
        have hp_succ : p ∈ succSet G v := mem_succSet.mpr hzp_reach
        have hp_ne_s : p ≠ s := fun h ↦ hs_not_succ (h ▸ hp_succ)
        have hp_ne_z : p ≠ z := G.ne_of_adj hpz
        have hx_B : x ∈ ({s, z} : Finset V)ᶜ := by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ G.ne_of_adj hsx h.symm, hxz_ne⟩
        have hp_B : p ∈ ({s, z} : Finset V)ᶜ := by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hp_ne_s, hp_ne_z⟩
        obtain ⟨A, B, C', h3⟩ := exists_goodThreeCycle_of_s_t hs_src hz_snk hsz
          ⟨p, hp_B⟩ hB_conn ⟨x, hx_B, hsx⟩ ⟨p, hp_B, hpz⟩
        exact hnoThree A B C' h3
      · rcases not_forall.mp hz_snk with ⟨q, hzq⟩
        rcases not_imp.mp hzq with ⟨hzq_lt, hzq_adj⟩
        have hzq_adj' : G.Adj z q := not_not.mp hzq_adj
        obtain ⟨t', hzt', ht'_snk⟩ := exists_sink_reachable (G := G) z
        have hz_ne_t' : z ≠ t' := fun h ↦ by
          subst h; exact absurd hzq_adj' (ht'_snk q hzq_lt)
        obtain ⟨u, hzu, _, hut'⟩ := exists_dag_pred_of_ne hzt' hz_ne_t'
        obtain ⟨v', huv', hv't', hv'max⟩ := exists_max_neighbor_dag hut'
        have hv_lt_z : v < z := lt_of_le_of_ne (le_of_dagReach (mem_succSet.mp hz_succ)) hzv_ne.symm
        have hv_lt_v' : v < v' := lt_of_lt_of_le hv_lt_z
          (le_trans (le_of_dagReach hzu) (le_of_dagReach huv'))
        have hv_v' : Relation.ReflTransGen (DagAdj G) v v' :=
          (mem_succSet.mp hz_succ).trans (hzu.trans huv')
        have hv'_ne_t' : v' ≠ t' := G.ne_of_adj hv't'
        have hv'_lt_t' : v' < t' :=
          lt_of_le_of_ne (not_lt.mp fun htv ↦ ht'_snk v' htv hv't'.symm) hv'_ne_t'
        have ht'S : t' ∈ S := hsucc_sub (mem_succSet.mpr (hv_v'.tail ⟨hv'_lt_t', hv't'⟩))
        have hv'S : v' ∈ S := hsucc_sub (mem_succSet.mpr hv_v')
        have hss_strict : succSet G v' ⊂ succSet G v := by
          rw [Finset.ssubset_iff_of_subset fun x hx ↦
            mem_succSet.mpr (hv_v'.trans (mem_succSet.mp hx))]
          exact ⟨v, self_mem_succSet G v, fun hv_in ↦
            not_lt_of_ge (le_of_dagReach (mem_succSet.mp hv_in)) hv_lt_v'⟩
        have hcard_lt : (succSet G v').card < k := hk ▸ Finset.card_lt_card hss_strict
        exact ih (succSet G v').card hcard_lt t' v' ht'S ht'_snk hv'S hv't' hv'max rfl
  obtain ⟨t₀, ht₀S, ht₀_max⟩ := S.exists_max_image id hSne
  have ht₀_snk : ∀ y, t₀ < y → ¬ G.Adj t₀ y := fun y hty hadj ↦
    not_lt_of_ge (ht₀_max y (hSup t₀ ht₀S y hty hadj)) hty
  have hex_S : ∃ y ∈ S, y ≠ t₀ ∧ G.Adj y t₀ := by
    obtain ⟨a, b, haS, hbS, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
    by_cases hat : a = t₀
    · obtain ⟨w⟩ := hSconn.preconnected ⟨t₀, ht₀S⟩ ⟨b, hbS⟩
      cases w with
      | nil => exact False.elim (hab hat)
      | @cons _ x _ hadj _ =>
        exact ⟨x.1, x.2, fun h ↦ (G.ne_of_adj hadj).symm h, hadj.symm⟩
    · obtain ⟨w⟩ := hSconn.preconnected ⟨t₀, ht₀S⟩ ⟨a, haS⟩
      cases w with
      | nil => exact False.elim (hat rfl)
      | @cons _ x _ hadj _ =>
        exact ⟨x.1, x.2, fun h ↦ (G.ne_of_adj hadj).symm h, hadj.symm⟩
  rcases hex_S with ⟨v₀, hv₀S, _, hv₀t⟩
  obtain ⟨v, hv₀v, hvt, hvmax⟩ := exists_max_neighbor_dag hv₀t
  have hvS : v ∈ S := dagReach_mono_up hSup hv₀S hv₀v
  exact descent (succSet G v).card t₀ v ht₀S ht₀_snk hvS hvt hvmax rfl

/-- Pure combinatorial cut-or-three-cycle decomposition on linearly ordered finite connected
simple graphs with at least `3` vertices: either `G` has a downward-closed connected `2`-cut with
a unique crossing edge, or a `3`-cycle partition `(A, B, C)`. -/
theorem exists_goodCutPair_or_goodThreeCycle [Fintype V] [DecidableEq V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    (∃ A : Finset V, IsGoodCutPair G A) ∨ (∃ A B C : Finset V, IsGoodThreeCycle G A B C) := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnoCut, hnoThree⟩
  rcases exists_upGood_min_ge2_or_dual hG hcard hnoCut hnoThree with
    ⟨S, hS, hS2, hSmin⟩ | ⟨S', hS', hS'2, hS'min⟩
  · exact exists_cut_or_three_of_upGood_min hG hcard hnoCut hnoThree hS hS2 hSmin
  · have hnoCut_dual : ∀ A' : Finset Vᵒᵈ, ¬ IsGoodCutPair (G.comap OrderDual.ofDual) A' :=
      fun A' hA' ↦ by
        let C : Finset V := A'.map OrderDual.ofDual.toEmbedding
        have hmap : C.map OrderDual.toDual.toEmbedding = A' := by ext x; simp [C]
        exact hnoCut Cᶜ (isGoodCutPair_dual G C (hmap ▸ hA'))
    have hnoThree_dual : ∀ A' B' C' : Finset Vᵒᵈ,
        ¬ IsGoodThreeCycle (G.comap OrderDual.ofDual) A' B' C' := fun A' B' C' h ↦ by
      let A : Finset V := A'.map OrderDual.ofDual.toEmbedding
      let B : Finset V := B'.map OrderDual.ofDual.toEmbedding
      let C : Finset V := C'.map OrderDual.ofDual.toEmbedding
      have hA : A.map OrderDual.toDual.toEmbedding = A' := by ext x; simp [A]
      have hB : B.map OrderDual.toDual.toEmbedding = B' := by ext x; simp [B]
      have hC : C.map OrderDual.toDual.toEmbedding = C' := by ext x; simp [C]
      exact hnoThree _ _ _ (isGoodThreeCycle_dual G A B C (hA ▸ hB ▸ hC ▸ h))
    have hG_dual : (G.comap OrderDual.ofDual).Connected :=
      (SimpleGraph.Iso.connected_iff
        { toEquiv := OrderDual.ofDual, map_rel_iff' := Iff.rfl }).mp hG
    exact exists_cut_or_three_of_upGood_min hG_dual (by simpa using hcard)
      hnoCut_dual hnoThree_dual hS' hS'2 hS'min

end CombinatorialEngine

end Papers.arxiv_1810_05951
