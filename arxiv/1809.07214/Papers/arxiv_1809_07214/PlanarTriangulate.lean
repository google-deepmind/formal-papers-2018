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

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Planar Triangulation Infrastructure for the Balanced Separator Theorem

Proves that every finite topologically planar graph is Wagner minor-planar
(`isWagnerPlanar_of_isTopologicallyPlanar`), embeds every finite Wagner-planar graph on `≥ 3`
vertices into a `2`-connected full combinatorial triangulation
(`exists_fullTriangulation_of_isWagnerPlanar`), and establishes the Euler face count and unique
dual-edge properties (`euler_face_card`, `dual_edge_unique_of_card_ge_four`).
-/

namespace Papers.arxiv_1809_07214

public section

/-! ### 1. Topological Planarity Implies Wagner Minor-Planarity -/

section KuratowskiToWagner

private lemma exists_path_hit_first {U : Type*} {H : SimpleGraph U} {S : Set U}
    {a b : U} (w : H.Walk a b) (hb : b ∈ S) :
    ∃ (y : U) (q : H.Walk a y), y ∈ S ∧ q.IsPath ∧ ∀ z ∈ q.support, z ∈ S → z = y := by
  classical
  induction w with
  | nil => exact ⟨_, .nil, hb, .nil, fun z hz _ => by simpa using hz⟩
  | @cons u v c h w' ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, .nil, hu, .nil, fun z hz _ => by simpa using hz⟩
    · obtain ⟨y, q, hy, _, hfirst⟩ := ih hb
      let r := (SimpleGraph.Walk.cons h q).toPath
      refine ⟨y, r.1, hy, r.2, fun z hz hzS => ?_⟩
      rcases List.mem_cons.mp (SimpleGraph.Walk.support_toPath_subset_support (.cons h q) hz) with
        rfl | hzq
      · exact (hu hzS).elim
      · exact hfirst z hzq hzS

private lemma connected_induce_support {U : Type*} {H : SimpleGraph U} {a b : U}
    (w : H.Walk a b) : (H.induce {v : U | v ∈ w.support}).Connected := by
  classical
  have ha : a ∈ {v : U | v ∈ w.support} := w.start_mem_support
  let : Nonempty {v : U | v ∈ w.support} := ⟨⟨a, ha⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hreach : ∀ z : {v : U | v ∈ w.support},
      (H.induce {v : U | v ∈ w.support}).Reachable ⟨a, ha⟩ z := fun ⟨z, hz⟩ =>
    ⟨(w.takeUntil z hz).induce _ fun _ hmem => w.support_takeUntil_subset_support hz hmem⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_union_of_mem {U : Type*} {H : SimpleGraph U} {A B : Set U}
    (hA : (H.induce A).Connected) (hB : (H.induce B).Connected)
    {v₀ : U} (hvA : v₀ ∈ A) (hvB : v₀ ∈ B) : (H.induce (A ∪ B)).Connected := by
  let : Nonempty (A ∪ B : Set U) := ⟨⟨v₀, Or.inl hvA⟩⟩
  let fA : H.induce A →g H.induce (A ∪ B) := ⟨fun t => ⟨t.1, Or.inl t.2⟩, fun h => h⟩
  let fB : H.induce B →g H.induce (A ∪ B) := ⟨fun t => ⟨t.1, Or.inr t.2⟩, fun h => h⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hreach : ∀ z : (A ∪ B : Set U), (H.induce (A ∪ B)).Reachable ⟨v₀, Or.inl hvA⟩ z := by
    rintro ⟨z, hzA | hzB⟩
    · obtain ⟨p⟩ := hA ⟨v₀, hvA⟩ ⟨z, hzA⟩; exact ⟨p.map fA⟩
    · obtain ⟨p⟩ := hB ⟨v₀, hvB⟩ ⟨z, hzB⟩; exact ⟨p.map fB⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_image_val {V : Type*} {G : SimpleGraph V} {B : Set V}
    {X : Set (B : Set V)} (hX : ((G.induce B).induce X).Connected) :
    (G.induce (Subtype.val '' X)).Connected := by
  let f : (G.induce B).induce X →g G.induce (Subtype.val '' X) :=
    ⟨fun t => ⟨t.1.1, ⟨t.1, t.2, rfl⟩⟩, fun h => h⟩
  obtain ⟨x₀⟩ := hX.nonempty
  let : Nonempty (Subtype.val '' X : Set V) := ⟨f x₀⟩
  refine SimpleGraph.Connected.mk fun ⟨u, a, ha, hua⟩ ⟨v, b, hb, hvb⟩ => ?_
  obtain ⟨p⟩ := hX ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨(p.map f).copy (Subtype.ext hua) (Subtype.ext hvb)⟩

private lemma eq_of_mem_takeUntil_of_mem_dropUntil {U : Type*} [DecidableEq U]
    {H : SimpleGraph U} {a b x : U} {p : H.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support)
    {z : U} (h1 : z ∈ (p.takeUntil x hx).support) (h2 : z ∈ (p.dropUntil x hx).support) :
    z = x := by
  by_contra hzx
  have hnd := hp.support_nodup
  rw [← SimpleGraph.Walk.take_spec p hx, SimpleGraph.Walk.support_append,
    List.nodup_append] at hnd
  have htail : z ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => rw [hq, SimpleGraph.Walk.support_nil, List.mem_singleton] at h2; exact (hzx h2).elim
    | cons _ _ =>
      rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      simpa [hq] using h2.resolve_left hzx
  exact hnd.2.2 z h1 z htail rfl

private lemma split_spider_at_leg {U : Type*} {H : SimpleGraph U}
    {x y v₀ v₁ v₂ v₃ : U} {r₀ : H.Walk x v₀} {r₁ : H.Walk x v₁} {r₂ : H.Walk x v₂}
    {q : H.Walk v₃ y} (hr₀ : r₀.IsPath) (hy : y ∈ r₀.support) (hyx : y ≠ x)
    (h01 : ∀ z, z ∈ r₀.support → z ∈ r₁.support → z = x)
    (h02 : ∀ z, z ∈ r₀.support → z ∈ r₂.support → z = x)
    (hq : ∀ z ∈ q.support, (z ∈ r₀.support ∨ z ∈ r₁.support ∨ z ∈ r₂.support) → z = y) :
    ∃ X Y : Set U, (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
      v₀ ∈ X ∧ v₃ ∈ X ∧ v₁ ∈ Y ∧ v₂ ∈ Y ∧ ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b := by
  classical
  let t := r₀.takeUntil y hy
  let d := r₀.dropUntil y hy
  have hrev_path : t.reverse.IsPath := (hr₀.takeUntil hy).reverse
  cases hrev : t.reverse with
  | nil => exact (hyx rfl).elim
  | @cons _ w _ hyw t' =>
    rw [hrev, SimpleGraph.Walk.cons_isPath_iff] at hrev_path
    have ht'_sub : ∀ z, z ∈ t'.support → z ∈ t.support ∧ z ≠ y := fun z hz => by
      have hmem : z ∈ t.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      exact ⟨hmem, fun hzy => hrev_path.2 (hzy ▸ hz)⟩
    let X : Set U := {z | z ∈ d.support} ∪ {z | z ∈ q.support}
    let Y : Set U := ({z | z ∈ t'.support} ∪ {z | z ∈ r₁.support}) ∪ {z | z ∈ r₂.support}
    refine ⟨X, Y,
      connected_induce_union_of_mem (connected_induce_support d) (connected_induce_support q)
        d.start_mem_support q.end_mem_support,
      connected_induce_union_of_mem
        (connected_induce_union_of_mem (connected_induce_support t') (connected_induce_support r₁)
          t'.end_mem_support r₁.start_mem_support)
        (connected_induce_support r₂) (Or.inl t'.end_mem_support) r₂.start_mem_support,
      ?_, Or.inl d.end_mem_support, Or.inr q.start_mem_support,
      Or.inl (Or.inr r₁.end_mem_support), Or.inr r₂.end_mem_support,
      y, Or.inl d.start_mem_support, w, Or.inl (Or.inl t'.start_mem_support), hyw⟩
    refine Set.disjoint_left.mpr fun z hzX hzY => ?_
    rcases hzX with hzd | hzq
    · change z ∈ (r₀.dropUntil y hy).support at hzd
      have hzr₀ : z ∈ r₀.support := r₀.support_dropUntil_subset_support hy hzd
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2
          (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy (ht'_sub z hzt').1 hzd)
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h01 z hzr₀ hzr₁ ▸ hzd)).symm
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h02 z hzr₀ hzr₂ ▸ hzd)).symm
    · have hy_eq : z = y := by
        rcases hzY with (hzt' | hzr₁) | hzr₂
        · exact hq z hzq (Or.inl (r₀.support_takeUntil_subset_support hy (ht'_sub z hzt').1))
        · exact hq z hzq (Or.inr (Or.inl hzr₁))
        · exact hq z hzq (Or.inr (Or.inr hzr₂))
      subst hy_eq
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2 rfl
      · exact hyx (h01 z hy hzr₁)
      · exact hyx (h02 z hy hzr₂)

private lemma connected_four_terminals {U : Type*} {H : SimpleGraph U}
    (hH : H.Connected) (u : Fin 4 → U) :
    (∃ (c : U) (p : ∀ k : Fin 4, H.Walk c (u k)),
      (∀ k, (p k).IsPath) ∧
        ∀ k l, k ≠ l → ∀ z, z ∈ (p k).support → z ∈ (p l).support → z = c) ∨
      (∃ (e : Fin 4 ≃ Fin 4) (X Y : Set U),
        (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
          u (e 0) ∈ X ∧ u (e 1) ∈ X ∧ u (e 2) ∈ Y ∧ u (e 3) ∈ Y ∧
          ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b) := by
  classical
  let p01 := (hH (u 0) (u 1)).some.toPath
  obtain ⟨x, q2, hx, hq2, hq2_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ p01.1.support})
      (hH (u 2) (u 0)).some p01.1.start_mem_support
  let r0 : H.Walk x (u 0) := (p01.1.takeUntil x hx).reverse
  let r1 : H.Walk x (u 1) := p01.1.dropUntil x hx
  let r2 : H.Walk x (u 2) := q2.reverse
  have hr0 : r0.IsPath := (p01.2.takeUntil hx).reverse
  have hr1 : r1.IsPath := p01.2.dropUntil hx
  have hr2 : r2.IsPath := hq2.reverse
  have h01 : ∀ z, z ∈ r0.support → z ∈ r1.support → z = x := fun z h0 h1 => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h0
    exact eq_of_mem_takeUntil_of_mem_dropUntil p01.2 hx h0 h1
  have h02 : ∀ z, z ∈ r0.support → z ∈ r2.support → z = x := fun z h0 h2 => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h0 h2
    exact hq2_first z h2 (p01.1.support_takeUntil_subset_support hx h0)
  have h12 : ∀ z, z ∈ r1.support → z ∈ r2.support → z = x := fun z h1 h2 => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
    exact hq2_first z h2 (p01.1.support_dropUntil_subset_support hx h1)
  obtain ⟨y, q3, hy, hq3, hq3_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support})
      (hH (u 3) x).some (Or.inl r0.start_mem_support)
  by_cases hyx : y = x
  · subst hyx; left
    have hr3 : q3.reverse.IsPath := hq3.reverse
    let p : ∀ k : Fin 4, H.Walk y (u k)
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => q3.reverse
    have h3 : ∀ z, z ∈ q3.reverse.support →
        (z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support) → z = y := fun z hz hS => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hq3_first z hz hS
    refine ⟨y, p, fun k => by fin_cases k <;> assumption, fun k l hkl z hzk hzl => ?_⟩
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hkl rfl).elim | exact h01 z hzk hzl | exact h01 z hzl hzk
      | exact h02 z hzk hzl | exact h02 z hzl hzk | exact h12 z hzk hzl | exact h12 z hzl hzk
      | exact h3 z hzl (Or.inl hzk) | exact h3 z hzl (Or.inr (Or.inl hzk))
      | exact h3 z hzl (Or.inr (Or.inr hzk)) | exact h3 z hzk (Or.inl hzl)
      | exact h3 z hzk (Or.inr (Or.inl hzl)) | exact h3 z hzk (Or.inr (Or.inr hzl))
  · right
    rcases hy with hy0 | hy1 | hy2
    · obtain ⟨X, Y, hX, hY, hXY, h0, h3, h1, h2, hE⟩ :=
        split_spider_at_leg hr0 hy0 hyx h01 h02 hq3_first
      refine ⟨Equiv.swap (1 : Fin 4) 3, X, Y, hX, hY, hXY, ?_, ?_, ?_, ?_, hE⟩ <;>
        simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h1, h3, h0, h2, hE⟩ :=
        split_spider_at_leg hr1 hy1 hyx (fun z ha hb => h01 z hb ha) h12
          (fun z hz h => hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h2, h3, h0, h1, hE⟩ :=
        split_spider_at_leg hr2 hy2 hyx (fun z ha hb => h02 z hb ha)
          (fun z ha hb => h12 z hb ha) (fun z hz h => hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]

theorem isWagnerPlanar_of_isTopologicallyPlanar {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsWagnerPlanar := by
  classical
  have hnot33 := hG.not_isMinor_completeBipartiteGraph_fin3
  refine ⟨fun h5 => ?_, hnot33⟩
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (SimpleGraph.isMinor_iff _ _).mp h5
  have hedge : ∀ (i j : Fin 5), i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := fun _ _ hij => hBadj hij
  let att : ∀ (i j : Fin 5), i ≠ j → B i := fun i j hij =>
    if _ : i < j then ⟨(hedge i j hij).choose, (hedge i j hij).choose_spec.1⟩
    else ⟨(hedge j i hij.symm).choose_spec.2.choose,
      (hedge j i hij.symm).choose_spec.2.choose_spec.1⟩
  have hatt_adj : ∀ (i j : Fin 5) (hij : i ≠ j), G.Adj (att i j hij).1 (att j i hij.symm).1 := by
    intro i j hij; dsimp [att]; split_ifs with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact (hedge i j hij).choose_spec.2.choose_spec.2
    · exact (hedge j i hij.symm).choose_spec.2.choose_spec.2.symm
    · exact (hij (le_antisymm (not_lt.mp h2) (not_lt.mp h1))).elim
  have hcase : ∀ i : Fin 5,
      ∃ (c : B i) (p : ∀ (j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk c (att i j hij)),
        (∀ j hij, (p j hij).IsPath) ∧
          ∀ j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ ≠ j₂ →
            ∀ z, z ∈ (p j₁ h₁).support → z ∈ (p j₂ h₂).support → z = c := by
    intro i
    let emb : Fin 4 ↪ Fin 5 := Fin.succAboveEmb i
    have hemb_ne : ∀ k : Fin 4, i ≠ emb k := fun k => (Fin.succAbove_ne i k).symm
    rcases connected_four_terminals (hBconn i) (fun k => att i (emb k) (hemb_ne k)) with
      ⟨c, p, hp_path, hp_disj⟩ | ⟨e, X, Y, hX, hY, hXY, hx0, hx1, hy2, hy3, a, haX, b, hbY, hab⟩
    · have hcongr : ∀ {j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ = j₂ →
          att i j₁ h₁ = att i j₂ h₂ := by rintro j _ _ _ rfl; rfl
      refine ⟨c, fun j hij => (p (Fin.exists_succAbove_eq hij.symm).choose).copy rfl
          (hcongr (hemb_ne _) hij (Fin.exists_succAbove_eq hij.symm).choose_spec),
        fun j hij => by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          exact (hp_path _).support_nodup,
        fun j₁ j₂ h₁ h₂ hne z hz₁ hz₂ => ?_⟩
      set k₁ := (Fin.exists_succAbove_eq h₁.symm).choose
      set k₂ := (Fin.exists_succAbove_eq h₂.symm).choose
      have hk₁ : emb k₁ = j₁ := (Fin.exists_succAbove_eq h₁.symm).choose_spec
      have hk₂ : emb k₂ = j₂ := (Fin.exists_succAbove_eq h₂.symm).choose_spec
      rw [SimpleGraph.Walk.support_copy] at hz₁ hz₂
      exact hp_disj k₁ k₂ (fun h => hne (hk₁.symm.trans (h ▸ hk₂))) z hz₁ hz₂
    · exfalso; apply hnot33
      let X' : Set V := Subtype.val '' X
      let Y' : Set V := Subtype.val '' Y
      have hX'_sub : X' ⊆ B i := fun _ ⟨t, _, ht⟩ => ht ▸ t.2
      have hY'_sub : Y' ⊆ B i := fun _ ⟨t, _, ht⟩ => ht ▸ t.2
      have hXY' : Disjoint X' Y' := Set.disjoint_image_of_injective Subtype.val_injective hXY
      have hne_all : ∀ k l : Fin 4, k ≠ l → emb (e k) ≠ emb (e l) :=
        fun _ _ hkl => emb.injective.ne (e.injective.ne hkl)
      let M : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl 0 => X' | Sum.inl 1 => B (emb (e 2)) | Sum.inl 2 => B (emb (e 3))
        | Sum.inr 0 => Y' | Sum.inr 1 => B (emb (e 0)) | Sum.inr 2 => B (emb (e 1))
      refine (SimpleGraph.isMinor_iff _ _).mpr
        ⟨M, (SimpleGraph.isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBne _ | exact ⟨a.1, ⟨a, haX, rfl⟩⟩ | exact ⟨b.1, ⟨b, hbY, rfl⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBconn _ | exact connected_induce_image_val hX
          | exact connected_induce_image_val hY
      · intro u v huv
        have hdisj_X : ∀ k : Fin 4, Disjoint X' (B (emb (e k))) :=
          fun k => (hBdisj (hemb_ne (e k))).mono_left hX'_sub
        have hdisj_Y : ∀ k : Fin 4, Disjoint Y' (B (emb (e k))) :=
          fun k => (hBdisj (hemb_ne (e k))).mono_left hY'_sub
        rcases u with r | r <;> rcases v with s | s <;> fin_cases r <;> fin_cases s
        all_goals first
          | exact (huv rfl).elim | exact hXY' | exact hXY'.symm
          | exact hdisj_X _ | exact (hdisj_X _).symm | exact hdisj_Y _ | exact (hdisj_Y _).symm
          | exact hBdisj (hne_all _ _ (by decide))
      · have hpair : ∀ (r s : Fin 3), ∃ x ∈ M (Sum.inl r), ∃ y ∈ M (Sum.inr s), G.Adj x y := by
          let hk := fun k : Fin 4 => hemb_ne (e k)
          intro r s; fin_cases r <;> fin_cases s
          · exact ⟨a.1, ⟨a, haX, rfl⟩, b.1, ⟨b, hbY, rfl⟩, hab⟩
          · exact ⟨_, ⟨_, hx0, rfl⟩, _, (att _ i (hk 0).symm).2, hatt_adj i _ (hk 0)⟩
          · exact ⟨_, ⟨_, hx1, rfl⟩, _, (att _ i (hk 1).symm).2, hatt_adj i _ (hk 1)⟩
          · exact ⟨_, (att _ i (hk 2).symm).2, _, ⟨_, hy2, rfl⟩, hatt_adj _ i (hk 2).symm⟩
          · exact hBadj (hne_all 2 0 (by decide))
          · exact hBadj (hne_all 2 1 (by decide))
          · exact ⟨_, (att _ i (hk 3).symm).2, _, ⟨_, hy3, rfl⟩, hatt_adj _ i (hk 3).symm⟩
          · exact hBadj (hne_all 3 0 (by decide))
          · exact hBadj (hne_all 3 1 (by decide))
        rintro (r | r) (s | s) huv
        · simp at huv
        · exact hpair r s
        · obtain ⟨x, hx, y, hy, hxy⟩ := hpair s r; exact ⟨y, hy, x, hx, hxy.symm⟩
        · simp at huv
  apply hG.not_isTopologicalMinor_completeGraph_fin5
  let c : ∀ i : Fin 5, B i := fun i => (hcase i).choose
  let p : ∀ (i j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk (c i) (att i j hij) :=
    fun i => (hcase i).choose_spec.choose
  have hp_path : ∀ i j hij, (p i j hij).IsPath := fun i => (hcase i).choose_spec.choose_spec.1
  have hp_disj : ∀ i j₁ j₂ h₁ h₂, j₁ ≠ j₂ →
      ∀ z, z ∈ (p i j₁ h₁).support → z ∈ (p i j₂ h₂).support → z = c i :=
    fun i => (hcase i).choose_spec.choose_spec.2
  let f : Fin 5 → V := fun i => (c i).1
  have hf_inj : Function.Injective f := fun i j hij => by
    change (c i).1 = (c j).1 at hij
    by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c i).2 (hij ▸ (c j).2)
  let lift : ∀ i : Fin 5, G.induce (B i) →g G := fun _ => ⟨Subtype.val, fun h => h⟩
  let P : ∀ ⦃i j : Fin 5⦄, (SimpleGraph.completeGraph (Fin 5)).Adj i j → G.Walk (f i) (f j) :=
    fun i j hij =>
      ((p i j hij).map (lift i)).append
        (.cons (hatt_adj i j hij) ((p j i hij.symm).map (lift j)).reverse)
  have hP_mem : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (P hij).support →
      (∃ hz : z ∈ B i, ⟨z, hz⟩ ∈ (p i j hij).support) ∨
        (∃ hz : z ∈ B j, ⟨z, hz⟩ ∈ (p j i hij.symm).support) := by
    intro i j hij z hz
    dsimp only [P] at hz
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
      List.mem_append, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map,
      List.mem_map, List.mem_map] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t.2, ht⟩
    · exact Or.inr ⟨t.2, ht⟩
  refine ⟨f, SimpleGraph.IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
  · intro i j hij
    have hnd1 := ((hp_path i j hij).map (f := lift i) Subtype.val_injective).support_nodup
    have hnd2 :=
      (((hp_path j i hij.symm).map (f := lift j) Subtype.val_injective).reverse).support_nodup
    dsimp only [P]
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    subst hab
    rw [SimpleGraph.Walk.support_map, List.mem_map] at ha
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_map,
      List.mem_map] at hb
    rcases ha with ⟨ta, _, rfl⟩; rcases hb with ⟨tb, _, htb⟩
    change tb.1 = ta.1 at htb
    exact Set.disjoint_left.mp (hBdisj hij) ta.2 (htb ▸ tb.2)
  · intro i j hij w hw
    rcases hP_mem hij hw with ⟨hz, _⟩ | ⟨hz, _⟩
    · left; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
    · right; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
  · intro i₁ j₁ i₂ j₂ h₁ h₂ hne z hz₁ hz₂
    have hdisj_aux : ∀ {a b c' d : Fin 5} (hab : a ≠ b) (hcd : c' ≠ d),
        s(a, b) ≠ s(c', d) → (∃ hza : z ∈ B a, ⟨z, hza⟩ ∈ (p a b hab).support) →
        (∃ hzc : z ∈ B c', ⟨z, hzc⟩ ∈ (p c' d hcd).support) → z = f a ∧ z = f c' := by
      intro a b c' d hab hcd hne' ⟨hza, hpa⟩ ⟨hzc, hpc⟩
      obtain rfl : a = c' := by
        by_contra hne_ac; exact Set.disjoint_left.mp (hBdisj hne_ac) hza hzc
      have heq := hp_disj a b d hab hcd (fun h => hne' (by rw [h])) ⟨z, hza⟩ hpa hpc
      exact ⟨congrArg Subtype.val heq, congrArg Subtype.val heq⟩
    rcases hP_mem h₁ hz₁ with h1a | h1b <;> rcases hP_mem h₂ hz₂ with h2a | h2b
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂ hne h1a h2a; exact ⟨Or.inl e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂.symm (by rwa [Sym2.eq_swap (a := j₂)]) h1a h2b
      exact ⟨Or.inl e1, Or.inr e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂ (by rwa [Sym2.eq_swap (a := j₁)]) h1b h2a
      exact ⟨Or.inr e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := j₁), Sym2.eq_swap (a := j₂)]) h1b h2b
      exact ⟨Or.inr e1, Or.inr e2⟩

end KuratowskiToWagner

/-! ### 2. Full Combinatorial Triangulation of Any Wagner-Planar Graph -/

section FullTriangulation

private lemma exists_adj_of_not_reachable_induce {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (c : V) (u : ↥({c}ᶜ : Set V)) :
    ∃ a : ↥({c}ᶜ : Set V), G.Adj c a.1 ∧ (G.induce ({c}ᶜ : Set V)).Reachable u a := by
  classical
  obtain ⟨w⟩ := hconn u.1 c
  -- Walk from `u.1` to `c`: take the first vertex adjacent to `c` (or last vertex before `c`).
  have haux : ∀ {x z : V} (p : G.Walk x z) (hx : x ≠ z),
      ∃ a : ↥({z}ᶜ : Set V), G.Adj z a.1 ∧ (G.induce ({z}ᶜ : Set V)).Reachable ⟨x, hx⟩ a := by
    intro x z p
    induction p with
    | nil => intro hx; exact (hx rfl).elim
    | @cons x y z hxy q ih =>
      intro hx
      by_cases hyz : y = z
      · subst hyz; exact ⟨⟨x, hx⟩, hxy.symm, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨a, haz, hreach⟩ := ih hyz
        have hstep : (G.induce ({z}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hyz⟩ := hxy
        exact ⟨a, haz, hstep.reachable.trans hreach⟩
  exact haux w u.2

private lemma edgeFinset_card_lt_addEdgeGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w)
    [DecidableRel (SimpleGraph.addEdgeGraph G u w).Adj] :
    G.edgeFinset.card < (SimpleGraph.addEdgeGraph G u w).edgeFinset.card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun e he => ?_, fun heq => ?_⟩
  · rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (SimpleGraph.le_addEdgeGraph G u w) he
  · have hmem : s(u, w) ∈ (SimpleGraph.addEdgeGraph G u w).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact SimpleGraph.addEdgeGraph_adj_of_ne G hne
    rw [← heq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact hnadj hmem

private lemma exists_twoConnected_isWagnerPlanar_supergraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) (hW : G.IsWagnerPlanar) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 := by
  classical
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k → G.IsWagnerPlanar →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 from
    h (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl hW
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G hk hW
    by_cases hconn : G.Connected
    · by_cases h2 : G.IsVertexConnected 2
      · exact ⟨G, le_rfl, hW, h2⟩
      · rw [SimpleGraph.isVertexConnected_two_iff_card] at h2
        push Not at h2
        obtain ⟨c, hc_not⟩ := h2 h3
        have hne_c : Nonempty ↥({c}ᶜ : Set V) := by
          have : 1 < Fintype.card V := by omega
          obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card this c
          exact ⟨⟨u, hu⟩⟩
        have hpair : ∃ u v : ↥({c}ᶜ : Set V), ¬ (G.induce ({c}ᶜ : Set V)).Reachable u v := by
          by_contra hall; push Not at hall
          exact hc_not (SimpleGraph.Connected.mk hall)
        obtain ⟨u, v, huv⟩ := hpair
        obtain ⟨a, hca, hua⟩ := exists_adj_of_not_reachable_induce hconn c u
        obtain ⟨b, hcb, hvb⟩ := exists_adj_of_not_reachable_induce hconn c v
        have hab_not : ¬ (G.induce ({c}ᶜ : Set V)).Reachable a b := fun h =>
          huv (hua.trans (h.trans hvb.symm))
        have hab_ne : a.1 ≠ b.1 := fun h =>
          hab_not (Subtype.ext h ▸ SimpleGraph.Reachable.refl _)
        have hab_nadj : ¬ G.Adj a.1 b.1 := fun h =>
          hab_not (SimpleGraph.Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj a b from h))
        let G₁ := SimpleGraph.addEdgeGraph G a.1 b.1
        have hW₁ : G₁.IsWagnerPlanar :=
          SimpleGraph.isWagnerPlanar_addEdge_cutVertex hW hca hcb hab_not
        have hlt : G.edgeFinset.card < G₁.edgeFinset.card :=
          edgeFinset_card_lt_addEdgeGraph G hab_ne hab_nadj
        have hle_u : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        obtain ⟨H, hle, hWH, h2H⟩ := ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card)
          (by omega) G₁ rfl hW₁
        exact ⟨H, (SimpleGraph.le_addEdgeGraph G a.1 b.1).trans hle, hWH, h2H⟩
    · have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hpair : ∃ a b : V, ¬ G.Reachable a b := by
        by_contra hall; push Not at hall
        exact hconn (SimpleGraph.Connected.mk hall)
      obtain ⟨a, b, hab⟩ := hpair
      have hab_ne : a ≠ b := fun h => hab (h ▸ SimpleGraph.Reachable.refl _)
      have hab_nadj : ¬ G.Adj a b := fun h => hab h.reachable
      let G₁ := SimpleGraph.addEdgeGraph G a b
      have hW₁ : G₁.IsWagnerPlanar := SimpleGraph.isWagnerPlanar_addEdge_disconnected hW hab
      have hlt : G.edgeFinset.card < G₁.edgeFinset.card :=
        edgeFinset_card_lt_addEdgeGraph G hab_ne hab_nadj
      have hle_u : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      obtain ⟨H, hle, hWH, h2H⟩ := ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card)
        (by omega) G₁ rfl hW₁
      exact ⟨H, (SimpleGraph.le_addEdgeGraph G a b).trans hle, hWH, h2H⟩

private lemma exists_fullTriangulation_of_planarMap {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (M : SimpleGraph.PlanarMap G) :
    ∃ (H : SimpleGraph V) (MH : SimpleGraph.PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (MH.facePerm ^ 3) d = d := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k → G.IsVertexConnected 2 →
      SimpleGraph.PlanarMap G →
      ∃ (H : SimpleGraph V) (MH : SimpleGraph.PlanarMap H),
        G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (MH.facePerm ^ 3) d = d from
    h (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl h2 M
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G hk h2 M
    by_cases htri : ∀ d : G.Dart, (M.facePerm ^ 3) d = d
    · exact ⟨G, M, le_rfl, h2, htri⟩
    · push Not at htri
      obtain ⟨d₀, hne3⟩ := htri
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
      have hm4 : 4 ≤ m := by
        by_contra hlt; have hm_eq : m = 3 := by omega
        subst hm_eq; exact hne3 hper
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      let d₃ := (M.facePerm ^ 3) d₀
      have hne02 : d₀.fst ≠ d₂.fst := fun heq => by
        have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ := hc_inj (by simpa [d₂] using heq)
        have : (0 : ℕ) = 2 := congrArg Fin.val hEq
        omega
      have hne13 : d₁.fst ≠ d₃.fst := fun heq => by
        have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ := hc_inj (by simpa [d₁, d₃] using heq)
        have : (1 : ℕ) = 3 := congrArg Fin.val hEq
        omega
      have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst := by
        by_cases h02 : G.Adj d₀.fst d₂.fst
        · have hn13 : ¬ G.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
          refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13⟩
          dsimp only [d₁, d₃]
          rw [zpow_ofNat, ← Equiv.Perm.mul_apply, ← pow_succ]
        · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02⟩
      obtain ⟨a, b, hface, hne, hnadj⟩ := hpair
      let G₁ := SimpleGraph.addEdgeGraph G a.fst b.fst
      let M₁ := M.addChord hface hne hnadj
      have hle₁ : G ≤ G₁ := SimpleGraph.le_addEdgeGraph G a.fst b.fst
      have h2₁ : G₁.IsVertexConnected 2 := SimpleGraph.isVertexConnected_two_of_le hle₁ h2
      have hlt : G.edgeFinset.card < G₁.edgeFinset.card :=
        edgeFinset_card_lt_addEdgeGraph G hne hnadj
      have hle_u : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      obtain ⟨H, MH, hle₂, h2H, htriH⟩ := ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card)
        (by omega) G₁ rfl h2₁ M₁
      exact ⟨H, MH, hle₁.trans hle₂, h2H, htriH⟩

theorem exists_fullTriangulation_of_isWagnerPlanar {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (MH : SimpleGraph.PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (MH.facePerm ^ 3) d = d := by
  obtain ⟨H₁, hle₁, hW₁, h2₁⟩ := exists_twoConnected_isWagnerPlanar_supergraph G h3 hW
  obtain ⟨H₂, hle₂, _, h2₂, ⟨M₂⟩⟩ :=
    SimpleGraph.exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2₁ hW₁
  obtain ⟨H₃, M₃, hle₃, h2₃, htri⟩ := exists_fullTriangulation_of_planarMap h2₂ M₂
  exact ⟨H₃, M₃, hle₁.trans (hle₂.trans hle₃), h2₃, htri⟩

end FullTriangulation

/-! ### 3. Dual-Tree Fundamental-Cycle Separator for Bounded-Radius Planar Graphs -/

section DualTreeSeparator

theorem rot_ne_self_of_twoConnected {V : Type*} [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : SimpleGraph.PlanarMap H) (d : H.Dart) : M.rot d ≠ d := by
  classical
  let _ := Fintype.ofFinite V
  intro hfix
  have hcard : 3 ≤ Fintype.card V := ((SimpleGraph.isVertexConnected_two_iff_card H).mp h2).1
  have hconn := ((SimpleGraph.isVertexConnected_two_iff_card H).mp h2).2 d.snd
  have huniq : ∀ w : V, H.Adj d.fst w → w = d.snd := by
    intro w hw
    have hsc := M.sameCycle_of_fst_eq d ⟨(d.fst, w), hw⟩ rfl
    rcases hsc with ⟨k, hk⟩
    have hpow : ∀ n : ℤ, (M.rot ^ n) d = d := by
      intro n
      refine Int.induction_on n (by simp) ?_ ?_
      · intro m ih
        rw [show (m : ℤ) + 1 = 1 + m by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
      · intro m ih
        rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih]
        exact M.rot.inv_eq_iff_eq.mpr hfix.symm
    rw [hpow k] at hk
    exact (congrArg (fun x : H.Dart => x.snd) hk).symm
  have hex_w : ∃ w : V, w ≠ d.fst ∧ w ≠ d.snd := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := by
      intro x _; by_cases h : x = d.fst
      · exact Finset.mem_insert_self _ _ |> fun m => h ▸ m
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x h))
    have hle := Finset.card_le_card hsub
    have hle2 : ({d.fst, d.snd} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hle; omega
  obtain ⟨w, hwf, hws⟩ := hex_w
  obtain ⟨p⟩ := hconn ⟨d.fst, d.adj.ne⟩ ⟨w, hws⟩
  cases p with
  | nil => exact hwf rfl
  | @cons _ y _ hadj _ =>
    exact y.2 (huniq y.1 hadj)

theorem not_sameFace_symm_of_triangulation {V : Type*} [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : SimpleGraph.PlanarMap H)
    (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d) (d : H.Dart) : ¬ M.SameFace d d.symm := by
  intro ⟨k, hk⟩
  have hmod : ∀ n : ℤ, (M.facePerm ^ n) d = (M.facePerm ^ (n % 3).toNat) d := by
    intro n
    have h3 : (M.facePerm ^ (3 : ℤ)) = 1 :=
      Equiv.Perm.ext fun x => by rw [zpow_ofNat]; exact htri x
    have hdiv : n = 3 * (n / 3) + n % 3 := (Int.mul_ediv_add_emod n 3).symm
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, h3, one_zpow, one_mul]
    have hnn : 0 ≤ n % 3 := Int.emod_nonneg n (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  rw [hmod k] at hk
  have hlt : (k % 3).toNat < 3 := by
    have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 3)
    have h2 := Int.emod_nonneg k (by omega : (3 : ℤ) ≠ 0)
    omega
  set r := (k % 3).toNat
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with hr | hr | hr
  · rw [hr] at hk; simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
    exact H.dartSymmPerm_ne_self d hk.symm
  · rw [hr] at hk; simp only [pow_one, SimpleGraph.PlanarMap.facePerm_apply] at hk
    exact rot_ne_self_of_twoConnected h2 M d.symm hk
  · rw [hr] at hk
    have h3 := htri d
    rw [pow_succ', Equiv.Perm.mul_apply] at h3
    rw [hk, SimpleGraph.PlanarMap.facePerm_apply, SimpleGraph.Dart.symm_symm] at h3
    exact rot_ne_self_of_twoConnected h2 M d h3

theorem euler_face_card {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (h2 : H.IsVertexConnected 2) (M : SimpleGraph.PlanarMap H) :
    Fintype.card V + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) =
      H.edgeFinset.card + 2 := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := ((SimpleGraph.isVertexConnected_two_iff_card H).mp h2).1
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := by
    intro v
    have hconn := h2.connected (by decide)
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hvw rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  have hrot := M.orbitCount_rot_eq_card hnoiso
  let φ_e : Quotient (Equiv.Perm.SameCycle.setoid H.dartSymmPerm) → H.edgeFinset :=
    Quotient.lift (fun d : H.Dart => ⟨s(d.fst, d.snd), SimpleGraph.mem_edgeFinset.mpr d.adj⟩)
      (fun d₁ d₂ ⟨k, hk⟩ => by
        apply Subtype.ext
        have hinv : H.dartSymmPerm ^ 2 = 1 := Equiv.Perm.ext fun x => by simp [pow_two]
        have hmod : (H.dartSymmPerm ^ k) d₁ = d₁ ∨ (H.dartSymmPerm ^ k) d₁ = d₁.symm := by
          have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
          rw [hdiv, zpow_add, zpow_mul, show (H.dartSymmPerm ^ (2 : ℤ)) = 1 from by
            rw [zpow_ofNat]; exact hinv, one_zpow, one_mul]
          have h01 : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
          rcases h01 with h | h <;> simp [h]
        rcases hmod with h | h
        · rw [← hk, h]
        · rw [← hk, h]; exact Sym2.eq_swap)
  have hφe_bij : Function.Bijective φ_e := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      have hsym : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have hd : d₁ = d₂ := by ext <;> assumption
        exact Quotient.sound (hd ▸ Equiv.Perm.SameCycle.refl _ _)
      · have hd : d₁.symm = d₂ := by ext <;> assumption
        exact Quotient.sound ⟨1, by simpa using hd⟩
    · intro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      exact ⟨Quotient.mk _ ⟨(u, v), huv⟩, rfl⟩
  have hsymm_orb : TauCeti.orbitCount H.dartSymmPerm = H.edgeFinset.card := by
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ_e hφe_bij),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hdart_card : Nat.card H.Dart = 2 * H.edgeFinset.card := by
    let ψ : H.Dart → H.edgeFinset :=
      fun d => ⟨s(d.fst, d.snd), SimpleGraph.mem_edgeFinset.mpr d.adj⟩
    have hfib : ∀ e : H.edgeFinset, (Finset.univ.filter fun d : H.Dart => ψ d = e).card = 2 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      let d₁ : H.Dart := ⟨(u, v), huv⟩
      let d₂ : H.Dart := d₁.symm
      have hset : (Finset.univ.filter fun d : H.Dart => ψ d = ⟨s(u, v), he⟩) = {d₁, d₂} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ψ, Subtype.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
          · left; ext <;> assumption
          · right; ext <;> assumption
        · rintro (rfl | rfl)
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
      rw [hset]
      exact Finset.card_pair (H.dartSymmPerm_ne_self d₁).symm
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card H.Dart
        = (Finset.univ : Finset H.Dart).card := rfl
      _ = ∑ e : H.edgeFinset, (Finset.univ.filter fun d : H.Dart => ψ d = e).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext d; simp
          · intro e₁ _ e₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro d h1 h2'
            rw [Finset.mem_filter] at h1 h2'; exact hne (h1.2.symm.trans h2'.2)
      _ = ∑ _e : H.edgeFinset, 2 := Finset.sum_congr rfl (fun e _ => hfib e)
      _ = 2 * H.edgeFinset.card := by simp [mul_comm]
  have hface_orb : TauCeti.orbitCount (H.dartSymmPerm * M.rot) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) := by
    have hconj : ∀ k : ℤ, ∀ d : H.Dart,
        ((H.dartSymmPerm * M.rot) ^ k) d = M.rot⁻¹ ((M.facePerm ^ k) (M.rot d)) := by
      intro k d
      have h1 : H.dartSymmPerm * M.rot = M.rot⁻¹ * M.facePerm * (M.rot⁻¹)⁻¹ :=
        Equiv.ext fun d => by simp [SimpleGraph.PlanarMap.facePerm_apply]
      rw [h1, conj_zpow]
      simp [Equiv.Perm.mul_apply]
    let φ_f : Quotient (Equiv.Perm.SameCycle.setoid (H.dartSymmPerm * M.rot)) →
        Quotient (Equiv.Perm.SameCycle.setoid M.facePerm) :=
      Quotient.lift (fun d => Quotient.mk _ (M.rot d)) (fun d₁ d₂ ⟨k, hk⟩ => by
        apply Quotient.sound
        refine ⟨k, ?_⟩
        rw [hconj k d₁] at hk
        simpa using congrArg M.rot hk)
    have hφf_bij : Function.Bijective φ_f := by
      refine ⟨?_, ?_⟩
      · intro q₁ q₂ heq
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        obtain ⟨k, hk⟩ := Quotient.exact heq
        exact Quotient.sound ⟨k, by rw [hconj k d₁, hk]; simp⟩
      · intro q
        induction q using Quotient.inductionOn with | _ d =>
        exact ⟨Quotient.mk _ (M.rot⁻¹ d), by simp [φ_f]⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ_f hφf_bij)]
  have heuler := M.euler_eq_two
  rw [hrot, hsymm_orb, hface_orb, hdart_card] at heuler
  omega

/-- Two distinct faces in a `2`-connected triangulation on `≥ 4` vertices share at most one edge. -/
theorem dual_edge_unique_of_card_ge_four {V : Type*} [Fintype V]
    {H : SimpleGraph V} (h4 : 4 ≤ Fintype.card V) (h2 : H.IsVertexConnected 2)
    (M : SimpleGraph.PlanarMap H) (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    {d₁ d₂ : H.Dart} (h12 : M.SameFace d₁ d₂) (h12s : M.SameFace d₁.symm d₂.symm) :
    d₁ = d₂ := by
  classical
  by_contra hne
  have hstep : M.facePerm d₁ = d₂ ∨ M.facePerm d₂ = d₁ := by
    obtain ⟨k, hk⟩ := h12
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
    · rw [hr] at hk; simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk; exact (hne hk).elim
    · rw [hr] at hk; left; simpa using hk
    · rw [hr] at hk; right
      have := htri d₁
      rw [pow_succ', Equiv.Perm.mul_apply] at this
      rwa [hk] at this
  have hwlog : ∀ a b : H.Dart, M.facePerm a = b → M.SameFace a.symm b.symm → False := by
    intro a b hab hsab
    let c := M.facePerm b
    have hca : M.facePerm c = a := by
      have := htri a
      rw [pow_succ', pow_succ', pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
      simpa [c, hab] using this
    have hbfst : b.fst = a.snd := by rw [← hab]; exact M.facePerm_fst a
    have hcfst : c.fst = b.snd := M.facePerm_fst b
    have hafst : a.fst = c.snd := by rw [← hca]; exact M.facePerm_fst c
    have hab_ne : a ≠ b := fun h => a.adj.ne (by rw [← hbfst, ← h])
    have has_ne : a.symm ≠ b.symm := fun h =>
      hab_ne (by simpa using congrArg SimpleGraph.Dart.symm h)
    have hstep_s : M.facePerm a.symm = b.symm ∨ M.facePerm b.symm = a.symm := by
      obtain ⟨k, hk⟩ := hsab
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
      · rw [hr] at hk; simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
        exact (has_ne hk).elim
      · rw [hr] at hk; left; simpa using hk
      · rw [hr] at hk; right
        have := htri a.symm
        rw [pow_succ', Equiv.Perm.mul_apply] at this
        rwa [hk] at this
    rcases hstep_s with hfs | hfs
    · have h1 : a.fst = c.fst := by
        have := M.facePerm_fst a.symm
        rw [hfs] at this; simpa [hcfst] using this.symm
      exact c.adj.ne (h1.symm.trans hafst)
    · have hrot_b : M.rot b = a.symm := by simpa [SimpleGraph.PlanarMap.facePerm_apply] using hfs
      have hrot_as : M.rot a.symm = b := by simpa [SimpleGraph.PlanarMap.facePerm_apply] using hab
      have hdeg2 : ∀ w : V, H.Adj b.fst w → w = a.fst ∨ w = b.snd := by
        intro w hw
        have hsc := M.sameCycle_of_fst_eq b ⟨(b.fst, w), hw⟩ rfl
        obtain ⟨k, hk⟩ := hsc
        have h2pow : ∀ n : ℤ, (M.rot ^ n) b = b ∨ (M.rot ^ n) b = a.symm := by
          intro n
          refine Int.induction_on n (Or.inl (by simp)) ?_ ?_
          · intro m ih
            rw [show (m : ℤ) + 1 = 1 + m by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, hrot_b]
            · left; rw [h, hrot_as]
          · intro m ih
            rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h]; exact M.rot.inv_eq_iff_eq.mpr hrot_as.symm
            · left; rw [h]; exact M.rot.inv_eq_iff_eq.mpr hrot_b.symm
        rcases h2pow k with h | h
        · right; rw [h] at hk; exact (congrArg (fun d : H.Dart => d.snd) hk).symm
        · left; rw [h] at hk; exact (congrArg (fun d : H.Dart => d.snd) hk).symm
      let d3' := M.facePerm a.symm
      have hd3'_fst : d3'.fst = a.fst := M.facePerm_fst a.symm
      have hd3'_snd : d3'.snd = b.snd := by
        have h1 : M.facePerm d3' = b.symm := by
          have := htri b.symm
          rw [pow_succ', pow_succ', pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
          simpa [d3', hfs] using this
        have h2' := M.facePerm_fst d3'
        rw [h1] at h2'; exact h2'.symm
      have hd3'_eq : d3' = c.symm := by
        ext
        · exact hd3'_fst.trans hafst
        · exact hd3'_snd.trans hcfst.symm
      have hrot_a : M.rot a = c.symm := by
        simpa [SimpleGraph.PlanarMap.facePerm_apply, d3'] using hd3'_eq
      have hrot_cs : M.rot c.symm = a := by
        simpa [SimpleGraph.PlanarMap.facePerm_apply] using hca
      have hrot_c : M.rot c = b.symm := by
        have h1 : M.facePerm c.symm = b.symm := by
          have := htri b.symm
          rw [pow_succ', pow_succ', pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
          rw [hfs, show M.facePerm a.symm = c.symm from hd3'_eq] at this
          exact this
        simpa [SimpleGraph.PlanarMap.facePerm_apply] using h1
      have hrot_bs : M.rot b.symm = c := rfl
      have hclosed : ∀ u v : V, u ∈ ({a.fst, b.fst, c.fst} : Finset V) → H.Adj u v →
          v ∈ ({a.fst, b.fst, c.fst} : Finset V) := by
        intro u v hu huv
        have hdeg_cycle : ∀ (x y : H.Dart), M.rot x = y → M.rot y = x → x.fst = u →
            v = x.snd ∨ v = y.snd := by
          intro x y hxy hyx hxf
          obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq x ⟨(u, v), huv⟩ hxf
          have h2p : ∀ n : ℤ, (M.rot ^ n) x = x ∨ (M.rot ^ n) x = y := by
            intro n
            refine Int.induction_on n (Or.inl (by simp)) ?_ ?_
            · intro m ih
              rw [show (m : ℤ) + 1 = 1 + m by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              rcases ih with h | h
              · right; rw [h, hxy]
              · left; rw [h, hyx]
            · intro m ih
              rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
                Equiv.Perm.mul_apply]
              rcases ih with h | h
              · right; rw [h]; exact M.rot.inv_eq_iff_eq.mpr hyx.symm
              · left; rw [h]; exact M.rot.inv_eq_iff_eq.mpr hxy.symm
          rcases h2p k with h | h
          · left; rw [h] at hk; exact (congrArg (fun d : H.Dart => d.snd) hk).symm
          · right; rw [h] at hk; exact (congrArg (fun d : H.Dart => d.snd) hk).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · rcases hdeg_cycle a c.symm hrot_a hrot_cs rfl with rfl | rfl
          · right; left; exact hbfst.symm
          · right; right; rfl
        · rcases hdeg2 v huv with rfl | rfl
          · left; rfl
          · right; right; exact hcfst.symm
        · rcases hdeg_cycle c b.symm hrot_c hrot_bs rfl with rfl | rfl
          · left; exact hafst.symm
          · right; left; rfl
      have hcard3 : ({a.fst, b.fst, c.fst} : Finset V).card ≤ 3 := Finset.card_le_three
      have hex_z : ∃ z : V, z ∉ ({a.fst, b.fst, c.fst} : Finset V) := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {a.fst, b.fst, c.fst} := fun x _ => hall x
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this; omega
      obtain ⟨z, hz⟩ := hex_z
      obtain ⟨p⟩ := h2.connected (by decide) a.fst z
      have hreach_closed : ∀ {u v : V}, H.Walk u v → u ∈ ({a.fst, b.fst, c.fst} : Finset V) →
          v ∈ ({a.fst, b.fst, c.fst} : Finset V) := by
        intro u v w
        induction w with
        | nil => exact id
        | cons hadj _ ih => intro hu; exact ih (hclosed _ _ hu hadj)
      exact hz (hreach_closed p (Finset.mem_insert_self _ _))
  rcases hstep with h | h
  · exact hwlog d₁ d₂ h h12s
  · exact hwlog d₂ d₁ h h12s.symm

end DualTreeSeparator

end

end Papers.arxiv_1809_07214
