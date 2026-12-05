module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng,
   "Two kinds of generalized connectivity of dual cubes", arXiv:1803.10414,
   https://arxiv.org/abs/1803.10414v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

/-!
# Path-Support Vertex Selection Avoiding Forbidden Sets in Bipartite Graphs

Selects one vertex per path from an internally disjoint path family in a simple (or bipartite)
graph so that selected vertices are pairwise distinct and avoid a small forbidden set `Bad`:

* `exists_distinct_mem_support_of_paths`: distinct support vertices for general simple graphs.
* `exists_distinct_mem_support_notMem_two`: bipartite selection avoiding up to `2` vertices (with
  the exact length-1 edge dichotomy when `Bad = {x, y}`).
* `exists_distinct_mem_support_notMem_one`: bipartite selection avoiding `1` vertex unconditionally.

## Source correspondence

Support-vertex selection lemmas for  and  in
`dualcubes.tex` (`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1803_10414

open SimpleGraph

section SupportAvoidance

private lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (p : G.Walk x y) : 0 < p.length := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons _ _ => simp

private lemma exists_internal_mem_support_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ v ∈ p.support, v ≠ x ∧ v ≠ y := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj q =>
    cases q with
    | nil => simp at hlen
    | @cons _ z _ hadj' r =>
      have hnodup := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnodup
      refine ⟨w, by simp, hadj.ne.symm, fun hwy ↦ ?_⟩
      exact hnodup.2.1 (hwy ▸ r.end_mem_support)

private lemma support_internal_disjoint {V : Type*} {G : SimpleGraph V} {x y : V}
    {p q : G.Walk x y} (hdisj : p.InternallyDisjoint q) {v : V} (hvp : v ∈ p.support)
    (hvq : v ∈ q.support) (hvx : v ≠ x) (hvy : v ≠ y) : False := by
  rcases (Walk.internallyDisjoint_def.1 hdisj) v hvp hvq with rfl | rfl
  · exact hvx rfl
  · exact hvy rfl

/-- Choose one vertex `p i ∈ (P i).support` per path such that all `p i` are pairwise
distinct, for any family of injective internally disjoint paths between `x ≠ y`. -/
theorem exists_distinct_mem_support_of_paths {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {x y : V} (hxy : x ≠ y) {P : Fin k → G.Walk x y} (hinj : Function.Injective P)
    (hP : ∀ i, (P i).IsPath) (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    ∃ p : Fin k → V, Function.Injective p ∧ ∀ i, p i ∈ (P i).support := by
  classical
  let pick : Fin k → V := fun i ↦
    if h : 2 ≤ (P i).length then
      (exists_internal_mem_support_of_two_le_length (hP i) h).choose
    else x
  have hpick_spec {i : Fin k} (h : 2 ≤ (P i).length) :
      pick i ∈ (P i).support ∧ pick i ≠ x ∧ pick i ≠ y := by
    simpa [pick, h] using (exists_internal_mem_support_of_two_le_length (hP i) h).choose_spec
  refine ⟨pick, fun i j heq ↦ ?_, fun i ↦ ?_⟩
  · by_contra hij
    by_cases hi : 2 ≤ (P i).length <;> by_cases hj : 2 ≤ (P j).length
    · have hi' := hpick_spec hi
      have hj' := hpick_spec hj
      exact support_internal_disjoint (hdisj hij) hi'.1 (heq ▸ hj'.1) hi'.2.1 hi'.2.2
    · have hi' := hpick_spec hi
      have hpj : pick j = x := by simp [pick, hj]
      exact hi'.2.1 (heq.trans hpj)
    · have hj' := hpick_spec hj
      have hpi : pick i = x := by simp [pick, hi]
      exact hj'.2.1 (heq.symm.trans hpi)
    · have hi1 : (P i).length = 1 := by
        have hpos := walk_length_pos_of_ne hxy (P i)
        omega
      have hj1 : (P j).length = 1 := by
        have hpos := walk_length_pos_of_ne hxy (P j)
        omega
      exact hij (hinj (Walk.eq_of_length_le_one (by omega) (by omega)))
  · by_cases hi : 2 ≤ (P i).length
    · exact (hpick_spec hi).1
    · simp only [pick, hi, ↓reduceDIte]; exact (P i).start_mem_support

private lemma length_odd_of_adj_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {x y : V} (hadj : G.Adj x y) (p : G.Walk x y) :
    p.length % 2 = 1 := by
  obtain ⟨c⟩ := hbip
  have hstep : ∀ {a b : V} (q : G.Walk a b), ((c a).1 = (c b).1 ↔ q.length % 2 = 0) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons u v w huv q' ih =>
      have hne : (c u).1 ≠ (c v).1 := fun h ↦ c.valid huv (Fin.ext h)
      have h1 := (c u).isLt
      have h2 := (c v).isLt
      have h3 := (c w).isLt
      simp only [Walk.length_cons]
      omega
  have hne : (c x).1 ≠ (c y).1 := fun h ↦ c.valid hadj (Fin.ext h)
  have hx := (c x).isLt
  have hy := (c y).isLt
  have hpxy := hstep p
  omega

private lemma exists_two_internal_of_three_le_length {V : Type*} {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hlen : 3 ≤ p.length) :
    ∃ u ∈ p.support, ∃ v ∈ p.support,
      u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  cases p with
  | nil => simp at hlen
  | @cons _ u _ hxu q =>
    cases q with
    | nil => simp at hlen
    | @cons _ v _ huv r =>
      cases r with
      | nil => simp at hlen
      | @cons _ z _ hvz s =>
        have hnodup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
        have hux : u ≠ x := hxu.ne.symm
        have huv' : u ≠ v := huv.ne
        have hvx : v ≠ x := fun h ↦ hnodup.1.2.1 h.symm
        have huy : u ≠ y := fun h ↦ by
          subst h
          exact hnodup.2.1.2 s.end_mem_support
        have hvy : v ≠ y := fun h ↦ by
          subst h
          exact hnodup.2.2.1 s.end_mem_support
        exact ⟨u, by simp, v, by simp, huv', hux, huy, hvx, hvy⟩

/-- In a bipartite graph, given `k` internally disjoint paths between `x ≠ y` and a forbidden set
`Bad` of size at most `2`, either some path `P j` is the single edge `xy` with `(Bad : Set V) =
{x, y}` (in which case every other path `P i` has an internal vertex outside `Bad`), or one can
choose pairwise distinct vertices `p i ∈ (P i).support` all outside `Bad`. -/
theorem exists_distinct_mem_support_notMem_two {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {k : ℕ} {x y : V} (hxy : x ≠ y) {P : Fin k → G.Walk x y}
    (hinj : Function.Injective P) (hP : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) (Bad : Finset V)
    (hBad : Bad.card ≤ 2) :
    (∃ j : Fin k, (P j).length = 1 ∧ (Bad : Set V) = {x, y} ∧
        ∀ i ≠ j, ∃ v ∈ (P i).support, v ≠ x ∧ v ≠ y ∧ v ∉ Bad) ∨
      (∃ p : Fin k → V, Function.Injective p ∧ (∀ i, p i ∈ (P i).support) ∧ (∀ i, p i ∉ Bad)) := by
  classical
  by_cases hex1 : ∃ j : Fin k, (P j).length = 1
  · obtain ⟨j, hj1⟩ := hex1
    by_cases hBad_eq : (Bad : Set V) = {x, y}
    · refine Or.inl ⟨j, hj1, hBad_eq, fun i hij ↦ ?_⟩
      have hge2 : 2 ≤ (P i).length := by
        have hpos := walk_length_pos_of_ne hxy (P i)
        have hne1 : (P i).length ≠ 1 := fun h1 ↦
          hij (hinj (Walk.eq_of_length_le_one (by omega) (by omega)))
        omega
      obtain ⟨v, hv, hvx, hvy⟩ := exists_internal_mem_support_of_two_le_length (hP i) hge2
      refine ⟨v, hv, hvx, hvy, fun hvB ↦ ?_⟩
      have hmem : v ∈ (Bad : Set V) := hvB
      rw [hBad_eq] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    · refine Or.inr ?_
      have hadj : G.Adj x y := by
        cases hPj : P j with
        | nil => simp [hPj] at hj1
        | @cons _ w _ hadj' q =>
          cases q with
          | nil => exact hadj'
          | cons _ _ => simp [hPj] at hj1
      have hge3 : ∀ i ≠ j, 3 ≤ (P i).length := by
        intro i hij
        have hodd := length_odd_of_adj_of_isBipartite hbip hadj (P i)
        have hne1 : (P i).length ≠ 1 := fun h1 ↦
          hij (hinj (Walk.eq_of_length_le_one (by omega) (by omega)))
        omega
      have hex_end : ∃ e : V, (e = x ∨ e = y) ∧ e ∉ Bad := by
        by_cases hxB : x ∈ Bad
        · by_cases hyB : y ∈ Bad
          · exfalso
            apply hBad_eq
            have hsub : {x, y} ⊆ Bad := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hzx | hzy
              · rw [hzx]; exact hxB
              · rw [hzy]; exact hyB
            have hcard2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            rw [← heq]; ext z; simp
          · exact ⟨y, Or.inr rfl, hyB⟩
        · exact ⟨x, Or.inl rfl, hxB⟩
      let endV := hex_end.choose
      have hend_eq : endV = x ∨ endV = y := hex_end.choose_spec.1
      have hend_not : endV ∉ Bad := hex_end.choose_spec.2
      let otherEnd := if endV = x then y else x
      have hother_ne : otherEnd ≠ endV := by
        rcases hend_eq with h | h <;> simp [otherEnd, h, hxy, hxy.symm]
      have hother_eq : otherEnd = x ∨ otherEnd = y := by
        rcases hend_eq with h | h <;> simp [otherEnd, h]
      let Kbad : Finset (Fin k) := Finset.univ.filter fun i ↦
        i ≠ j ∧ ∀ v ∈ (P i).support, v ≠ x → v ≠ y → v ∈ Bad
      have hKbad_le : Kbad.card ≤ 1 := by
        by_contra! hgt
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.1 hgt
        have hi₁' := Finset.mem_filter.1 hi₁
        have hi₂' := Finset.mem_filter.1 hi₂
        obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, hu₁x, hu₁y, hv₁x, hv₁y⟩ :=
          exists_two_internal_of_three_le_length (hP i₁) (hge3 i₁ hi₁'.2.1)
        obtain ⟨u₂, hu₂, _, _, _, hu₂x, hu₂y, _, _⟩ :=
          exists_two_internal_of_three_le_length (hP i₂) (hge3 i₂ hi₂'.2.1)
        have hsub : {u₁, v₁, u₂} ⊆ Bad := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h1 | h2 | h3
          · rw [h1]; exact hi₁'.2.2 u₁ hu₁ hu₁x hu₁y
          · rw [h2]; exact hi₁'.2.2 v₁ hv₁ hv₁x hv₁y
          · rw [h3]; exact hi₂'.2.2 u₂ hu₂ hu₂x hu₂y
        have hu₁u₂ : u₁ ≠ u₂ := fun h ↦
          support_internal_disjoint (hdisj hne) hu₁ (h ▸ hu₂) hu₁x hu₁y
        have hv₁u₂ : v₁ ≠ u₂ := fun h ↦
          support_internal_disjoint (hdisj hne) hv₁ (h ▸ hu₂) hv₁x hv₁y
        have hcard3 : ({u₁, v₁, u₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hv₁u₂
          · simp [huv₁, hu₁u₂]
        have hle := Finset.card_le_card hsub
        rw [hcard3] at hle
        omega
      have hex_good (i : Fin k) (hij : i ≠ j) (hi : i ∉ Kbad) :
          ∃ v ∈ (P i).support, v ≠ x ∧ v ≠ y ∧ v ∉ Bad := by
        have h := Finset.mem_filter.not.1 hi
        push Not at h
        exact h (Finset.mem_univ i) hij
      have hother_notMem {i : Fin k} (hi : i ∈ Kbad) : otherEnd ∉ Bad := by
        have hi' := Finset.mem_filter.1 hi
        obtain ⟨u, hu, v, hv, huv, hux, huy, hvx, hvy⟩ :=
          exists_two_internal_of_three_le_length (hP i) (hge3 i hi'.2.1)
        have hsub : {u, v} ⊆ Bad := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzu | hzv
          · rw [hzu]; exact hi'.2.2 u hu hux huy
          · rw [hzv]; exact hi'.2.2 v hv hvx hvy
        have heq : {u, v} = Bad :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; exact hBad)
        rw [← heq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases hother_eq with h | h <;> rw [h]
        · exact ⟨hux.symm, hvx.symm⟩
        · exact ⟨huy.symm, hvy.symm⟩
      let p : Fin k → V := fun i ↦
        if hij : i = j then endV
        else if hi : i ∈ Kbad then otherEnd
        else (hex_good i hij hi).choose
      refine ⟨p, fun i₁ i₂ heq ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hj1' : i₁ = j <;> by_cases hj2' : i₂ = j
        · exact hj1'.trans hj2'.symm
        · have hp1 : p i₁ = endV := by simp [p, hj1']
          by_cases hk2 : i₂ ∈ Kbad
          · have hp2 : p i₂ = otherEnd := by simp [p, hj2', hk2]
            exact absurd (hp1.symm.trans (heq.trans hp2)) hother_ne.symm
          · have hp2 : p i₂ = (hex_good i₂ hj2' hk2).choose := by simp [p, hj2', hk2]
            have h2s := (hex_good i₂ hj2' hk2).choose_spec
            rw [hp1, hp2] at heq
            rcases hend_eq with hx | hy
            · exact absurd (heq.symm.trans hx) h2s.2.1
            · exact absurd (heq.symm.trans hy) h2s.2.2.1
        · have hp2 : p i₂ = endV := by simp [p, hj2']
          by_cases hk1 : i₁ ∈ Kbad
          · have hp1 : p i₁ = otherEnd := by simp [p, hj1', hk1]
            exact absurd (hp2.symm.trans (heq.symm.trans hp1)) hother_ne.symm
          · have hp1 : p i₁ = (hex_good i₁ hj1' hk1).choose := by simp [p, hj1', hk1]
            have h1s := (hex_good i₁ hj1' hk1).choose_spec
            rw [hp1, hp2] at heq
            rcases hend_eq with hx | hy
            · exact absurd (heq.trans hx) h1s.2.1
            · exact absurd (heq.trans hy) h1s.2.2.1
        · by_cases hk1 : i₁ ∈ Kbad <;> by_cases hk2 : i₂ ∈ Kbad
          · exact Finset.card_le_one.1 hKbad_le i₁ hk1 i₂ hk2
          · have hp1 : p i₁ = otherEnd := by simp [p, hj1', hk1]
            have hp2 : p i₂ = (hex_good i₂ hj2' hk2).choose := by simp [p, hj2', hk2]
            have h2s := (hex_good i₂ hj2' hk2).choose_spec
            rw [hp1, hp2] at heq
            rcases hother_eq with hx | hy
            · exact absurd (heq.symm.trans hx) h2s.2.1
            · exact absurd (heq.symm.trans hy) h2s.2.2.1
          · have hp1 : p i₁ = (hex_good i₁ hj1' hk1).choose := by simp [p, hj1', hk1]
            have hp2 : p i₂ = otherEnd := by simp [p, hj2', hk2]
            have h1s := (hex_good i₁ hj1' hk1).choose_spec
            rw [hp1, hp2] at heq
            rcases hother_eq with hx | hy
            · exact absurd (heq.trans hx) h1s.2.1
            · exact absurd (heq.trans hy) h1s.2.2.1
          · by_contra hne
            have hp1 : p i₁ = (hex_good i₁ hj1' hk1).choose := by simp [p, hj1', hk1]
            have hp2 : p i₂ = (hex_good i₂ hj2' hk2).choose := by simp [p, hj2', hk2]
            have h1s := (hex_good i₁ hj1' hk1).choose_spec
            have h2s := (hex_good i₂ hj2' hk2).choose_spec
            rw [hp1, hp2] at heq
            exact support_internal_disjoint (hdisj hne) h1s.1 (heq ▸ h2s.1) h1s.2.1 h1s.2.2.1
      · by_cases hij : i = j
        · subst hij
          simp only [p, ↓reduceDIte]
          rcases hend_eq with hx | hy
          · rw [hx]; exact (P i).start_mem_support
          · rw [hy]; exact (P i).end_mem_support
        · by_cases hi : i ∈ Kbad
          · simp only [p, hij, hi, ↓reduceDIte]
            rcases hother_eq with hx | hy
            · rw [hx]; exact (P i).start_mem_support
            · rw [hy]; exact (P i).end_mem_support
          · simp only [p, hij, hi, ↓reduceDIte]; exact (hex_good i hij hi).choose_spec.1
      · by_cases hij : i = j
        · simp only [p, hij, ↓reduceDIte]; exact hend_not
        · by_cases hi : i ∈ Kbad
          · simp only [p, hij, hi, ↓reduceDIte]; exact hother_notMem hi
          · simp only [p, hij, hi, ↓reduceDIte]; exact (hex_good i hij hi).choose_spec.2.2.2
  · refine Or.inr ?_
    push Not at hex1
    have hge2 : ∀ i : Fin k, 2 ≤ (P i).length := fun i ↦ by
      have hpos := walk_length_pos_of_ne hxy (P i)
      have hne1 := hex1 i
      omega
    let Kbad : Finset (Fin k) := Finset.univ.filter fun i ↦
      ∀ v ∈ (P i).support, v ≠ x → v ≠ y → v ∈ Bad
    have hKbad_le : Kbad.card ≤ 2 := by
      have hpick : ∀ i ∈ Kbad, ∃ v ∈ (P i).support, v ≠ x ∧ v ≠ y ∧ v ∈ Bad := fun i hi ↦ by
        obtain ⟨v, hv, hvx, hvy⟩ :=
          exists_internal_mem_support_of_two_le_length (hP i) (hge2 i)
        exact ⟨v, hv, hvx, hvy, (Finset.mem_filter.1 hi).2 v hv hvx hvy⟩
      let g : Fin k → V := fun i ↦ if hi : i ∈ Kbad then (hpick i hi).choose else x
      have hg_inj : Set.InjOn g Kbad := by
        intro i₁ hi₁ i₂ hi₂ heq
        by_contra hne
        have h1 := (hpick i₁ hi₁).choose_spec
        have h2 := (hpick i₂ hi₂).choose_spec
        have hg1 : g i₁ = (hpick i₁ hi₁).choose := dite_eq_left hi₁
        have hg2 : g i₂ = (hpick i₂ hi₂).choose := dite_eq_left hi₂
        rw [hg1, hg2] at heq
        exact support_internal_disjoint (hdisj hne) h1.1 (heq ▸ h2.1) h1.2.1 h1.2.2.1
      have hg_mem : ∀ i ∈ Kbad, g i ∈ Bad := fun i hi ↦ by
        have hgi : g i = (hpick i hi).choose := dite_eq_left hi
        rw [hgi]
        exact (hpick i hi).choose_spec.2.2.2
      exact (Finset.card_le_card_of_injOn g hg_mem hg_inj).trans hBad
    have hex_good (i : Fin k) (hi : i ∉ Kbad) :
        ∃ v ∈ (P i).support, v ≠ x ∧ v ≠ y ∧ v ∉ Bad := by
      have h := Finset.mem_filter.not.1 hi
      push Not at h
      exact h (Finset.mem_univ i)
    have hKbad_le1 : Kbad.card = 1 → x ∉ Bad ∨ y ∉ Bad := by
      intro hc1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hc1
      have hi₀_mem : i₀ ∈ Kbad := hi₀ ▸ Finset.mem_singleton_self i₀
      obtain ⟨v₀, hv₀, hv₀x, hv₀y⟩ :=
        exists_internal_mem_support_of_two_le_length (hP i₀) (hge2 i₀)
      have hv₀B : v₀ ∈ Bad := (Finset.mem_filter.1 hi₀_mem).2 v₀ hv₀ hv₀x hv₀y
      by_contra! hboth
      have hsub : {x, y, v₀} ⊆ Bad := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h1 | h2 | h3
        · rw [h1]; exact hboth.1
        · rw [h2]; exact hboth.2
        · rw [h3]; exact hv₀B
      have hcard3 : ({x, y, v₀} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hv₀y.symm
        · simp [hxy, hv₀x.symm]
      have hle := Finset.card_le_card hsub
      rw [hcard3] at hle
      omega
    have hKbad_eq2 : Kbad.card = 2 → x ∉ Bad ∧ y ∉ Bad := by
      intro hc2
      obtain ⟨i₁, i₂, hne, hi₁₂⟩ := Finset.card_eq_two.1 hc2
      have hi₁_mem : i₁ ∈ Kbad := hi₁₂ ▸ Finset.mem_insert_self i₁ _
      have hi₂_mem : i₂ ∈ Kbad := hi₁₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      obtain ⟨v₁, hv₁, hv₁x, hv₁y⟩ :=
        exists_internal_mem_support_of_two_le_length (hP i₁) (hge2 i₁)
      obtain ⟨v₂, hv₂, hv₂x, hv₂y⟩ :=
        exists_internal_mem_support_of_two_le_length (hP i₂) (hge2 i₂)
      have hv₁B : v₁ ∈ Bad := (Finset.mem_filter.1 hi₁_mem).2 v₁ hv₁ hv₁x hv₁y
      have hv₂B : v₂ ∈ Bad := (Finset.mem_filter.1 hi₂_mem).2 v₂ hv₂ hv₂x hv₂y
      have hv12 : v₁ ≠ v₂ := fun h ↦
        support_internal_disjoint (hdisj hne) hv₁ (h ▸ hv₂) hv₁x hv₁y
      have hsub : {v₁, v₂} ⊆ Bad := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h1 | h2
        · rw [h1]; exact hv₁B
        · rw [h2]; exact hv₂B
      have heq : {v₁, v₂} = Bad :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hv12]; exact hBad)
      rw [← heq]
      simp [hv₁x.symm, hv₂x.symm, hv₁y.symm, hv₂y.symm]
    let p : Fin k → V := fun i ↦
      if hi : i ∈ Kbad then
        if Kbad.card = 1 then if x ∈ Bad then y else x
        else if i = Kbad.min' ⟨i, hi⟩ then x else y
      else (hex_good i hi).choose
    have hp_end {i : Fin k} (hi : i ∈ Kbad) :
        (p i = x ∨ p i = y) ∧ p i ∉ Bad := by
      by_cases hc1 : Kbad.card = 1
      · simp only [p, hi, hc1, ↓reduceDIte, ↓reduceIte]
        rcases hKbad_le1 hc1 with hxB | hyB
        · simp [hxB]
        · by_cases hxB' : x ∈ Bad
          · simp [hxB', hyB]
          · simp [hxB']
      · have hpos : 0 < Kbad.card := Finset.card_pos.2 ⟨i, hi⟩
        have hc2 : Kbad.card = 2 := by omega
        obtain ⟨hxB, hyB⟩ := hKbad_eq2 hc2
        simp only [p, hi, hc1, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> simp [hxB, hyB]
    refine ⟨p, fun i₁ i₂ heq ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases h1 : i₁ ∈ Kbad <;> by_cases h2 : i₂ ∈ Kbad
      · by_cases hc1 : Kbad.card = 1
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hc1
          rw [hi₀, Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        · have hpos : 0 < Kbad.card := Finset.card_pos.2 ⟨i₁, h1⟩
          have hc2 : Kbad.card = 2 := by omega
          by_contra hne
          let m := Kbad.min' ⟨i₁, h1⟩
          have hm_mem : m ∈ Kbad := Finset.min'_mem Kbad ⟨i₁, h1⟩
          obtain ⟨a, b, -, heqK⟩ := Finset.card_eq_two.1 hc2
          have hm_eq : m = a ∨ m = b := by simpa [heqK] using hm_mem
          have h1' : i₁ = a ∨ i₁ = b := by simpa [heqK] using h1
          have h2' : i₂ = a ∨ i₂ = b := by simpa [heqK] using h2
          have hp_at {t : Fin k} (ht : t ∈ Kbad) :
              p t = if t = m then x else y := by
            have heq_min : Kbad.min' ⟨t, ht⟩ = m := rfl
            simp only [p, ht, hc1, ↓reduceDIte, ↓reduceIte, heq_min]
          have heq' : (if i₁ = m then x else y) = if i₂ = m then x else y :=
            (hp_at h1).symm.trans (heq.trans (hp_at h2))
          by_cases h1m : i₁ = m <;> by_cases h2m : i₂ = m
          · exact hne (h1m.trans h2m.symm)
          · split_ifs at heq'
            exact hxy heq'
          · split_ifs at heq'
            exact hxy heq'.symm
          · rcases hm_eq with hma | hmb <;> rcases h1' with h1a | h1b <;>
              rcases h2' with h2a | h2b
            all_goals
              first
              | exact h1m (h1a.trans hma.symm)
              | exact h1m (h1b.trans hmb.symm)
              | exact h2m (h2a.trans hma.symm)
              | exact h2m (h2b.trans hmb.symm)
              | exact hne (h1a.trans h2a.symm)
              | exact hne (h1b.trans h2b.symm)
      · have h2s := (hex_good i₂ h2).choose_spec
        have hp2 : p i₂ = (hex_good i₂ h2).choose := by simp [p, h2]
        rcases (hp_end h1).1 with hx | hy
        · exact absurd (heq.symm.trans hx) (hp2 ▸ h2s.2.1)
        · exact absurd (heq.symm.trans hy) (hp2 ▸ h2s.2.2.1)
      · have h1s := (hex_good i₁ h1).choose_spec
        have hp1 : p i₁ = (hex_good i₁ h1).choose := by simp [p, h1]
        rcases (hp_end h2).1 with hx | hy
        · exact absurd (heq.trans hx) (hp1 ▸ h1s.2.1)
        · exact absurd (heq.trans hy) (hp1 ▸ h1s.2.2.1)
      · by_contra hne
        have h1s := (hex_good i₁ h1).choose_spec
        have h2s := (hex_good i₂ h2).choose_spec
        have hp1 : p i₁ = (hex_good i₁ h1).choose := by simp [p, h1]
        have hp2 : p i₂ = (hex_good i₂ h2).choose := by simp [p, h2]
        rw [hp1, hp2] at heq
        exact support_internal_disjoint (hdisj hne) h1s.1 (heq ▸ h2s.1) h1s.2.1 h1s.2.2.1
    · by_cases hi : i ∈ Kbad
      · rcases (hp_end hi).1 with hx | hy
        · rw [hx]; exact (P i).start_mem_support
        · rw [hy]; exact (P i).end_mem_support
      · simp only [p, hi, ↓reduceDIte]; exact (hex_good i hi).choose_spec.1
    · by_cases hi : i ∈ Kbad
      · exact (hp_end hi).2
      · simp only [p, hi, ↓reduceDIte]; exact (hex_good i hi).choose_spec.2.2.2

/-- In a bipartite graph, given `k` internally disjoint paths between `x ≠ y` and a forbidden set
`Bad` of size at most `1`, one can choose pairwise distinct vertices `p i ∈ (P i).support` all
outside `Bad`. -/
theorem exists_distinct_mem_support_notMem_one {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {k : ℕ} {x y : V} (hxy : x ≠ y) {P : Fin k → G.Walk x y}
    (hinj : Function.Injective P) (hP : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) (Bad : Finset V)
    (hBad : Bad.card ≤ 1) :
    ∃ p : Fin k → V, Function.Injective p ∧ (∀ i, p i ∈ (P i).support) ∧ (∀ i, p i ∉ Bad) := by
  rcases exists_distinct_mem_support_notMem_two hbip hxy hinj hP hdisj Bad (by omega) with
    ⟨_, _, hBad_eq, _⟩ | hgood
  · exfalso
    have hnc : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy
    rw [← hBad_eq, Set.ncard_coe_finset] at hnc
    omega
  · exact hgood

end SupportAvoidance

end Papers.arxiv_1803_10414
