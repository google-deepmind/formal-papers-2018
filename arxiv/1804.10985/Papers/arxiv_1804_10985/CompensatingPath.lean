module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.Cones
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensating Paths via Vertex-Disjoint Cluster Merging

Formalizes Lemma `lem-compens` (`main.tex:1358-1360, 2391`) from `arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*, constructing a
compensating path `ϱ` with exact total loss `≤ (d + 1) |Q| max_A` and bounded intermediate drop
`≤ δ m` by partitioning repeated simple cycles into vertex-disjoint clusters and merging each
cluster without extra connector edges.

## Main results

* `Papers.arxiv_1804_10985.exists_compensating_path`: Lemma `lem-compens` (`main.tex:1358-1360`).
-/

public section

namespace Papers.arxiv_1804_10985

open Finset VASS

variable {d : ℕ} {Q : Type*}

private theorem list_pairwise_forall_of_ne {α : Type*} {R : α → α → Prop} {l : List α}
    (hpw : l.Pairwise R) (hsym : ∀ a b, R a b → R b a)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact hpw.1 y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hsym _ _ (hpw.1 x hx')
      · exact ih hpw.2 hx' hy'

/-- A merged vertex-connected cluster of repeated simple cycles with prefix effect invariants. -/
private structure CycleCluster {d : ℕ} {Q : Type*} (A : VASS d Q)
    {k : ℕ} (n : Fin k → ℕ) (γ : Fin k → SimpleCycle A) where
  indices : Finset (Fin k)
  indices_nonempty : indices.Nonempty
  pos_mult : ∀ j ∈ indices, 1 ≤ n j
  path : VPath A
  isCycle : path.IsCycle
  vis_eq : ∀ q : Q, q ∈ path.visitedStates ↔ ∃ j ∈ indices, q ∈ (γ j).1.visitedStates
  effect_eq : ∀ i : Fin d, path.effect i = ∑ j ∈ indices, (n j : ℤ) * (γ j).1.effect i
  prefix_bound : ∀ p ≤ path.length, ∃ q : Fin k → ℕ,
    (∀ j ∈ indices, q j ≤ n j) ∧
    ∀ i : Fin d,
      (∑ j ∈ indices, (q j : ℤ) * (γ j).1.effect i) -
        ((indices.card * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤ (path.take p).effect i

private theorem repeatCycle_take_split {A : VASS d Q} {C : VPath A} (hcyc : C.IsCycle)
    (r p : ℕ) (hp : p ≤ (C.repeatCycle hcyc r).length) :
    ∃ quo rem : ℕ, quo ≤ r ∧ rem ≤ C.length ∧
      ∀ i : Fin d, ((C.repeatCycle hcyc r).take p).effect i =
        (quo : ℤ) * C.effect i + (C.take rem).effect i := by
  induction r generalizing p with
  | zero =>
    have hp0 : p = 0 := by rw [VPath.repeatCycle_length] at hp; omega
    subst hp0
    refine ⟨0, 0, le_rfl, Nat.zero_le _, fun i => ?_⟩
    simp [VPath.effect_eq_sum, VPath.take_edges]
  | succ r ih =>
    rw [C.repeatCycle_succ hcyc r] at hp ⊢
    by_cases hle : p ≤ C.length
    · refine ⟨0, p, Nat.zero_le _, hle, fun i => ?_⟩
      simp only [VPath.effect_eq_sum, VPath.take_edges, VPath.append_edges, Nat.cast_zero,
        zero_mul, zero_add]
      rw [List.take_append_of_le_length hle]
    · have hgt : C.length < p := Nat.lt_of_not_ge hle
      have hp' : p - C.length ≤ (C.repeatCycle hcyc r).length := by
        rw [VPath.append_length] at hp; omega
      obtain ⟨quo, rem, hqLe, hrLe, hEff⟩ := ih (p - C.length) hp'
      refine ⟨quo + 1, rem, by omega, hrLe, fun i => ?_⟩
      have hconn : C.endState = (C.repeatCycle hcyc r).start :=
        hcyc.2.trans (C.repeatCycle_start hcyc r).symm
      have htake : ((C.append (C.repeatCycle hcyc r) hconn).take p).effect i =
          C.effect i + ((C.repeatCycle hcyc r).take (p - C.length)).effect i := by
        simp only [VPath.effect_eq_sum, VPath.take_edges, VPath.append_edges,
          VPath.length_eq_edges_length]
        rw [List.take_append, List.take_of_length_le hgt.le, List.map_append, List.sum_append]
      rw [htake, hEff i]
      push_cast
      ring

private theorem repeatCycle_visitedStates_eq {A : VASS d Q} {C : VPath A} (hcyc : C.IsCycle)
    {r : ℕ} (hr : 1 ≤ r) (q : Q) :
    q ∈ (C.repeatCycle hcyc r).visitedStates ↔ q ∈ C.visitedStates := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [C.repeatCycle_succ hcyc r]
    cases r with
    | zero =>
      have hed : (C.repeatCycle hcyc 0).edges = [] := by
        rw [C.repeatCycle_zero hcyc]; rfl
      simp [VPath.visitedStates_eq, VPath.append_edges, hed]
    | succ r' =>
      have hprev := ih (Nat.succ_pos r')
      simp only [VPath.visitedStates_eq, VPath.append_edges, VPath.append_start, List.mem_cons,
        List.map_append, List.mem_append, List.mem_map] at hprev ⊢
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨t, ht, rfl⟩
        · exact hprev.mp (Or.inr ⟨t, ht, rfl⟩)
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)

private theorem mkSingletonCluster {A : VASS d Q} {k : ℕ} (n : Fin k → ℕ)
    (γ : Fin k → SimpleCycle A) (j : Fin k) (hj : 1 ≤ n j) :
    ∃ C : CycleCluster A n γ, C.indices = {j} := by
  let path := (γ j).1.repeatCycle (γ j).2.1 (n j)
  have hcyc : path.IsCycle := by
    refine ⟨?_, (γ j).1.repeatCycle_endState (γ j).2.1 (n j) |>.trans
      ((γ j).1.repeatCycle_start (γ j).2.1 (n j)).symm⟩
    rw [VPath.repeatCycle_length]
    exact Nat.mul_pos hj (γ j).2.1.1
  refine ⟨⟨{j}, Finset.singleton_nonempty j, fun j' hj' => (Finset.mem_singleton.mp hj') ▸ hj,
    path, hcyc, ?_, ?_, ?_⟩, rfl⟩
  · intro q
    simp only [Finset.mem_singleton, exists_eq_left]
    exact repeatCycle_visitedStates_eq (γ j).2.1 hj q
  · intro i
    simp [path, VPath.repeatCycle_effect]
  · intro p hp
    obtain ⟨quo, rem, hqLe, _, hEff⟩ := repeatCycle_take_split (γ j).2.1 (n j) p hp
    refine ⟨fun _ => quo, fun j' hj' => (Finset.mem_singleton.mp hj') ▸ hqLe, fun i => ?_⟩
    rw [Finset.sum_singleton, Finset.card_singleton, one_mul, hEff i]
    have hrem1 := ((γ j).1.take rem).neg_length_mul_maxUpdate_le_effect i
    have hremLen : ((γ j).1.take rem).length ≤ A.states.card := by
      have h1 : ((γ j).1.take rem).length ≤ (γ j).1.length := by
        rw [VPath.take_length]; exact Nat.min_le_right _ _
      exact h1.trans (γ j).2.length_le_card
    have hrem2 : (((γ j).1.take rem).length : ℤ) * (A.maxUpdate : ℤ) ≤
        ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hremLen
    linarith

private theorem spliceSingleIntoCluster {A : VASS d Q} {k : ℕ} {n : Fin k → ℕ}
    {γ : Fin k → SimpleCycle A} (C : CycleCluster A n γ)
    {j : Fin k} (hj : 1 ≤ n j) (hnot : j ∉ C.indices)
    {q : Q} (hqC : q ∈ C.path.visitedStates) (hqγ : q ∈ (γ j).1.visitedStates) :
    ∃ C' : CycleCluster A n γ, C'.indices = insert j C.indices := by
  classical
  obtain ⟨γr, hγrStart, hγrCyc, hγrLen, hγrEff, hγrEdges⟩ := rotate_cycle (γ j).2.1 hqγ
  let β := γr.repeatCycle hγrCyc (n j)
  have hβCyc : β.IsCycle := by
    refine ⟨?_, (γr.repeatCycle_endState hγrCyc (n j)).trans
      (γr.repeatCycle_start hγrCyc (n j)).symm⟩
    rw [VPath.repeatCycle_length]
    exact Nat.mul_pos hj hγrCyc.1
  have hβStart : β.start = q := (γr.repeatCycle_start hγrCyc (n j)).trans hγrStart
  obtain ⟨cut, hcut, hcutGet⟩ := List.getElem_of_mem hqC
  have hcutLe : cut ≤ C.path.length := by rw [C.path.length_visitedStates] at hcut; omega
  have hmid : (C.path.take cut).endState = β.start := by
    rw [hβStart, ← C.path.visitedStates_getElem_eq_endState_take hcutLe]; exact hcutGet
  let p1 := (C.path.take cut).append β hmid
  have hmid2 : p1.endState = (C.path.drop cut).start := by
    simp only [p1, VPath.append_endState, hβCyc.2, VPath.drop_start]; exact hmid.symm
  let path' := p1.append (C.path.drop cut) hmid2
  have hEdges : path'.edges = (C.path.take cut).edges ++ β.edges ++ (C.path.drop cut).edges := rfl
  have hCEdges : C.path.edges = (C.path.take cut).edges ++ (C.path.drop cut).edges :=
    (List.take_append_drop cut C.path.edges).symm
  have hLen' : path'.length = C.path.length + β.length := by
    have h1 := congrArg List.length hCEdges
    simp only [List.length_append] at h1
    simp only [VPath.length_eq_edges_length, hEdges, List.length_append]; omega
  have hCyc' : path'.IsCycle := by
    refine ⟨by have := C.isCycle.1; omega, ?_⟩
    exact (VPath.append_endState _ _ _).trans ((C.path.drop_endState cut).trans C.isCycle.2)
  have hγrVis : ∀ x : Q, x ∈ γr.visitedStates ↔ x ∈ (γ j).1.visitedStates := by
    intro x
    have hcycleVis : ∀ c : VPath A, c.IsCycle → ∀ y,
        y ∈ c.visitedStates ↔ ∃ e ∈ c.edges, e.dst = y := fun c hc y => by
      simp only [VPath.visitedStates_eq, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨e, he, rfl⟩)
        · have hne : c.edges ≠ [] := by
            intro h0; have := hc.1; simp [VPath.length_eq_edges_length, h0] at this
          cases hrev : c.edges.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
          | cons t ts =>
            have htMem : t ∈ c.edges := List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
            have heq : c.edges = ts.reverse ++ [t] := by
              rw [← List.reverse_cons, ← hrev, List.reverse_reverse]
            have hdst : t.dst = c.start := by
              have h1 := hc.2
              simp only [VPath.endState_eq_chainEnd, heq, chainEnd_append, chainEnd_cons,
                chainEnd_nil] at h1
              exact h1
            exact ⟨t, htMem, hdst⟩
        · exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩; exact Or.inr ⟨e, he, rfl⟩
    rw [hcycleVis γr hγrCyc x, hcycleVis (γ j).1 (γ j).2.1 x]
    exact exists_congr fun e => and_congr (hγrEdges e) Iff.rfl
  refine ⟨⟨insert j C.indices, Finset.insert_nonempty j C.indices, fun j' hj' => ?_,
    path', hCyc', ?_, ?_, ?_⟩, rfl⟩
  · rcases Finset.mem_insert.mp hj' with rfl | hjC
    · exact hj
    · exact C.pos_mult j' hjC
  · intro x
    have hCvis : ∀ y : Q, y ∈ C.path.visitedStates ↔ y = C.path.start ∨
        (∃ t ∈ (C.path.take cut).edges, t.dst = y) ∨
        (∃ t ∈ (C.path.drop cut).edges, t.dst = y) := by
      intro y
      simp only [VPath.visitedStates_eq, List.mem_cons, List.mem_map]
      rw [hCEdges]
      simp only [List.mem_append]
      constructor
      · rintro (rfl | ⟨t, h1 | h2, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨t, h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, h2, rfl⟩)
      · rintro (rfl | ⟨t, h1, rfl⟩ | ⟨t, h2, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨t, Or.inl h1, rfl⟩
        · exact Or.inr ⟨t, Or.inr h2, rfl⟩
    have hvis1 : x ∈ path'.visitedStates ↔ x ∈ C.path.visitedStates ∨ x ∈ β.visitedStates := by
      rw [hCvis x]
      simp only [VPath.visitedStates_eq, hEdges, List.mem_cons, List.map_append, List.mem_append,
        List.mem_map]
      have hstartEq : path'.start = C.path.start := rfl
      rw [hstartEq]
      constructor
      · rintro (rfl | ((⟨t, h1, rfl⟩ | ⟨t, h2, rfl⟩) | ⟨t, h3, rfl⟩))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl ⟨t, h1, rfl⟩))
        · exact Or.inr (Or.inr ⟨t, h2, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr ⟨t, h3, rfl⟩))
      · rintro ((rfl | ⟨t, h1, rfl⟩ | ⟨t, h3, rfl⟩) | (rfl | ⟨t, h2, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl ⟨t, h1, rfl⟩))
        · exact Or.inr (Or.inr ⟨t, h3, rfl⟩)
        · rw [hβStart]
          rcases (hCvis q).mp hqC with hEq | ⟨t, h1, hEq⟩ | ⟨t, h3, hEq⟩
          · exact Or.inl hEq
          · exact Or.inr (Or.inl (Or.inl ⟨t, h1, hEq⟩))
          · exact Or.inr (Or.inr ⟨t, h3, hEq⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨t, h2, rfl⟩))
    rw [hvis1, C.vis_eq x, repeatCycle_visitedStates_eq hγrCyc hj x, hγrVis x]
    constructor
    · rintro (⟨j', hj', hq'⟩ | hq')
      · exact ⟨j', Finset.mem_insert_of_mem hj', hq'⟩
      · exact ⟨j, Finset.mem_insert_self j C.indices, hq'⟩
    · rintro ⟨j', hj', hq'⟩
      rcases Finset.mem_insert.mp hj' with rfl | hjC
      · exact Or.inr hq'
      · exact Or.inl ⟨j', hjC, hq'⟩
  · intro i
    have h1 := congrArg (fun l => (l.map fun t : Transition d Q => t.update i).sum) hCEdges
    simp only [List.map_append, List.sum_append] at h1
    have hpe : path'.effect i = C.path.effect i + β.effect i := by
      simp only [VPath.effect_eq_sum, hEdges, List.map_append, List.sum_append]; linarith
    have hβe : β.effect i = (n j : ℤ) * (γ j).1.effect i := by
      simp [β, VPath.repeatCycle_effect, hγrEff]
    rw [hpe, C.effect_eq i, hβe, Finset.sum_insert hnot]
    ring
  · intro p hp
    have htakeLenCut : (C.path.take cut).edges.length = cut := by
      change (C.path.edges.take cut).length = cut
      rw [List.length_take]
      exact Nat.min_eq_left hcutLe
    have hcardIns : (insert j C.indices).card = C.indices.card + 1 :=
      Finset.card_insert_of_notMem hnot
    by_cases hp1 : p ≤ cut
    · obtain ⟨qVec, hqLe, hqB⟩ := C.prefix_bound p (hp1.trans hcutLe)
      refine ⟨fun r => if r = j then 0 else qVec r, fun r hr => ?_, fun i => ?_⟩
      · dsimp only
        rcases Finset.mem_insert.mp hr with rfl | hrC
        · simp
        · have hne : r ≠ j := fun h => hnot (h ▸ hrC)
          simp only [hne, ↓reduceIte]; exact hqLe r hrC
      · have htk : (path'.take p).effect i = (C.path.take p).effect i := by
          have h1 : path'.edges.take p = C.path.edges.take p := by
            rw [hEdges, List.append_assoc,
              List.take_append_of_le_length (by rw [htakeLenCut]; exact hp1)]
            change (C.path.edges.take cut).take p = C.path.edges.take p
            rw [List.take_take, Nat.min_eq_left hp1]
          simp only [VPath.effect_eq_sum, VPath.take_edges, h1]
        rw [htk, Finset.sum_insert hnot]
        dsimp only
        simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
        have hsumEq : ∑ x ∈ C.indices,
            ((if x = j then 0 else qVec x : ℕ) : ℤ) * (γ x).1.effect i =
            ∑ x ∈ C.indices, (qVec x : ℤ) * (γ x).1.effect i :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ j := fun h => hnot (h ▸ hx); simp [hne]
        rw [hsumEq, hcardIns]
        have hB := hqB i
        have hstep : ((C.indices.card * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
            (((C.indices.card + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_right A.maxUpdate
            (Nat.mul_le_mul_right A.states.card (Nat.le_succ _))
        linarith
    · by_cases hp2 : p ≤ cut + β.length
      · obtain ⟨qVec, hqLe, hqB⟩ := C.prefix_bound cut hcutLe
        have hpSub : p - cut ≤ β.length := by omega
        obtain ⟨quo, rem, hquoLe, _, hβEff⟩ := repeatCycle_take_split hγrCyc (n j) (p - cut) hpSub
        refine ⟨fun r => if r = j then quo else qVec r, fun r hr => ?_, fun i => ?_⟩
        · dsimp only
          rcases Finset.mem_insert.mp hr with rfl | hrC
          · simpa using hquoLe
          · have hne : r ≠ j := fun h => hnot (h ▸ hrC)
            simp only [hne, ↓reduceIte]; exact hqLe r hrC
        · have htk : (path'.take p).effect i =
              (C.path.take cut).effect i + (β.take (p - cut)).effect i := by
            have h1 : path'.edges.take p = (C.path.take cut).edges ++ β.edges.take (p - cut) := by
              rw [hEdges, List.append_assoc, List.take_append,
                List.take_of_length_le (by rw [htakeLenCut]; omega), htakeLenCut,
                List.take_append_of_le_length hpSub]
            simp only [VPath.effect_eq_sum, VPath.take_edges, h1, List.map_append, List.sum_append]
          rw [htk, hβEff i, Finset.sum_insert hnot]
          dsimp only
          simp only [↓reduceIte]
          have hsumEq : ∑ x ∈ C.indices,
              ((if x = j then quo else qVec x : ℕ) : ℤ) * (γ x).1.effect i =
              ∑ x ∈ C.indices, (qVec x : ℤ) * (γ x).1.effect i :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ j := fun h => hnot (h ▸ hx); simp [hne]
          rw [hsumEq, hcardIns, hγrEff]
          have hrem1 := (γr.take rem).neg_length_mul_maxUpdate_le_effect i
          have hremLen : (γr.take rem).length ≤ A.states.card := by
            have h1 : (γr.take rem).length ≤ γr.length := by
              rw [VPath.take_length]; exact Nat.min_le_right _ _
            exact h1.trans (hγrLen.symm ▸ (γ j).2.length_le_card)
          have hrem2 : ((γr.take rem).length : ℤ) * (A.maxUpdate : ℤ) ≤
              ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hremLen
          have hB := hqB i
          have hcast : (((C.indices.card + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) =
              ((C.indices.card * A.states.card * A.maxUpdate : ℕ) : ℤ) +
                ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
            push_cast; ring
          linarith
      · have hp3 : p - β.length ≤ C.path.length := by omega
        obtain ⟨qVec, hqLe, hqB⟩ := C.prefix_bound (p - β.length) hp3
        refine ⟨fun r => if r = j then n j else qVec r, fun r hr => ?_, fun i => ?_⟩
        · dsimp only
          rcases Finset.mem_insert.mp hr with rfl | hrC
          · simp
          · have hne : r ≠ j := fun h => hnot (h ▸ hrC)
            simp only [hne, ↓reduceIte]; exact hqLe r hrC
        · have htk : (path'.take p).effect i =
              (C.path.take (p - β.length)).effect i + β.effect i := by
            have hcutβ : ((C.path.take cut).edges ++ β.edges).length ≤ p := by
              rw [List.length_append, htakeLenCut]; change cut + β.length ≤ p; omega
            have h1 : path'.edges.take p =
                (C.path.take cut).edges ++ β.edges ++
                  (C.path.drop cut).edges.take (p - cut - β.length) := by
              rw [hEdges, List.take_append, List.take_of_length_le hcutβ,
                List.length_append, htakeLenCut]
              congr 2; change p - (cut + β.length) = p - cut - β.length; omega
            have h2 : C.path.edges.take (p - β.length) =
                (C.path.take cut).edges ++
                  (C.path.drop cut).edges.take (p - cut - β.length) := by
              conv_lhs => rw [hCEdges]
              rw [List.take_append,
                List.take_of_length_le (by rw [htakeLenCut]; omega), htakeLenCut]
              congr 2; omega
            simp only [VPath.effect_eq_sum, VPath.take_edges, h1, h2, List.map_append,
              List.sum_append]
            ring
          have hβe : β.effect i = (n j : ℤ) * (γ j).1.effect i := by
            simp [β, VPath.repeatCycle_effect, hγrEff]
          rw [htk, hβe, Finset.sum_insert hnot]
          dsimp only
          simp only [↓reduceIte]
          have hsumEq : ∑ x ∈ C.indices,
              ((if x = j then n j else qVec x : ℕ) : ℤ) * (γ x).1.effect i =
              ∑ x ∈ C.indices, (qVec x : ℤ) * (γ x).1.effect i :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ j := fun h => hnot (h ▸ hx); simp [hne]
          rw [hsumEq, hcardIns]
          have hB := hqB i
          have hstep : ((C.indices.card * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
              (((C.indices.card + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate
              (Nat.mul_le_mul_right A.states.card (Nat.le_succ _))
          linarith

/-- Partition a set `J` of positive-multiplicity cycles into pairwise vertex-disjoint
`CycleCluster`s. -/
private theorem partition_into_disjoint_clusters {A : VASS d Q} {k : ℕ}
    (n : Fin k → ℕ) (γ : Fin k → SimpleCycle A)
    (J : Finset (Fin k)) (hJ : ∀ j ∈ J, 1 ≤ n j) :
    ∃ cs : List (CycleCluster A n γ),
      (∀ C ∈ cs, C.indices ⊆ J) ∧
      (∀ j ∈ J, ∃ C ∈ cs, j ∈ C.indices) ∧
      cs.Pairwise (fun C₁ C₂ =>
        Disjoint C₁.indices C₂.indices ∧
          ∀ q, q ∈ C₁.path.visitedStates → q ∉ C₂.path.visitedStates) := by
  classical
  have hGrow : ∀ m (J : Finset (Fin k)) (hJ : ∀ j ∈ J, 1 ≤ n j) (C : CycleCluster A n γ),
      C.indices ⊆ J → (J \ C.indices).card ≤ m →
      ∃ C' : CycleCluster A n γ,
        C'.indices ⊆ J ∧ C.indices ⊆ C'.indices ∧
        ∀ j ∈ J \ C'.indices, ∀ q, q ∈ C'.path.visitedStates → q ∉ (γ j).1.visitedStates := by
    intro m
    induction m with
    | zero =>
      intro J _ C hSub hcard
      have hemp : J \ C.indices = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨C, hSub, Subset.rfl, fun j hj => by rw [hemp] at hj; simp at hj⟩
    | succ m ih =>
      intro J hJ C hSub hcard
      by_cases hex :
          ∃ j ∈ J \ C.indices, ∃ q, q ∈ C.path.visitedStates ∧ q ∈ (γ j).1.visitedStates
      · obtain ⟨j, hjDiff, q, hqC, hqγ⟩ := hex
        have hjJ : j ∈ J := (Finset.mem_sdiff.mp hjDiff).1
        have hjNot : j ∉ C.indices := (Finset.mem_sdiff.mp hjDiff).2
        obtain ⟨C₁, hC₁Idx⟩ := spliceSingleIntoCluster C (hJ j hjJ) hjNot hqC hqγ
        have hC₁Sub : C₁.indices ⊆ J := by
          rw [hC₁Idx]; exact Finset.insert_subset_iff.mpr ⟨hjJ, hSub⟩
        have hcard₁ : (J \ C₁.indices).card ≤ m := by
          have h1 : J \ C₁.indices = (J \ C.indices).erase j := by
            ext x; rw [hC₁Idx]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [h1, Finset.card_erase_of_mem hjDiff]
          omega
        obtain ⟨C', hC'Sub, hC₁C', hDisj⟩ := ih J hJ C₁ hC₁Sub hcard₁
        exact ⟨C', hC'Sub, (hC₁Idx ▸ Finset.subset_insert j C.indices).trans hC₁C', hDisj⟩
      · push Not at hex
        exact ⟨C, hSub, Subset.rfl, hex⟩
  suffices hOut : ∀ s (J : Finset (Fin k)), J.card ≤ s → (∀ j ∈ J, 1 ≤ n j) →
      ∃ cs : List (CycleCluster A n γ),
        (∀ C ∈ cs, C.indices ⊆ J) ∧
        (∀ j ∈ J, ∃ C ∈ cs, j ∈ C.indices) ∧
        cs.Pairwise (fun C₁ C₂ =>
          Disjoint C₁.indices C₂.indices ∧
            ∀ q, q ∈ C₁.path.visitedStates → q ∉ C₂.path.visitedStates) from
    hOut J.card J le_rfl hJ
  intro s
  induction s with
  | zero =>
    intro J hcard _
    have h0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst h0
    exact ⟨[], by simp, by simp, List.Pairwise.nil⟩
  | succ s ih =>
    intro J hcard hJ
    by_cases hJne : J.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hJne
      obtain ⟨C₀, hC₀Idx⟩ := mkSingletonCluster n γ j₀ (hJ j₀ hj₀)
      have hC₀Sub : C₀.indices ⊆ J := by rw [hC₀Idx]; exact Finset.singleton_subset_iff.mpr hj₀
      obtain ⟨C, hCSub, hC₀C, hCDisj⟩ := hGrow (J \ C₀.indices).card J hJ C₀ hC₀Sub le_rfl
      let J' := J \ C.indices
      have hJ'Card : J'.card ≤ s := by
        have h1 : j₀ ∈ C.indices := hC₀C (hC₀Idx ▸ Finset.mem_singleton_self j₀)
        have hlt : J'.card < J.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => by
            have : j₀ ∈ J' := hEq ▸ hj₀
            exact (Finset.mem_sdiff.mp this).2 h1⟩)
        omega
      obtain ⟨cs, hcsSub, hcsCov, hcsPW⟩ := ih J' hJ'Card
        (fun j hj => hJ j (Finset.mem_sdiff.mp hj).1)
      refine ⟨C :: cs, ?_, ?_, List.pairwise_cons.mpr ⟨?_, hcsPW⟩⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hXcs
        · exact hCSub
        · exact (hcsSub X hXcs).trans Finset.sdiff_subset
      · intro j hj
        by_cases hjC : j ∈ C.indices
        · exact ⟨C, List.mem_cons_self, hjC⟩
        · obtain ⟨X, hXcs, hjX⟩ := hcsCov j (Finset.mem_sdiff.mpr ⟨hj, hjC⟩)
          exact ⟨X, List.mem_cons_of_mem C hXcs, hjX⟩
      · intro X hXcs
        refine ⟨Finset.disjoint_left.mpr fun j hjC hjX =>
          (Finset.mem_sdiff.mp (hcsSub X hXcs hjX)).2 hjC, fun q hqC hqX => ?_⟩
        obtain ⟨j, hjX, hqγ⟩ := (X.vis_eq q).mp hqX
        exact hCDisj j (hcsSub X hXcs hjX) q hqC hqγ
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne
      subst hJne
      exact ⟨[], by simp, by simp, List.Pairwise.nil⟩

/-- **Lemma `lem-compens`** (`main.tex:1358-1360`):
For a strongly connected VASS `A` and a max-ranked QRF `f`, there exists `δ > 0` such that for
every `m : ℕ` and every cycle `π` with `c_f · eff(π) = 0` and `eff(π) ≥ -m · 1`, there is a path
`ϱ` with `eff(π) + eff(ϱ) ≥ -(d + 1) |Q| max_A · 1` and every prefix decrease bounded by `-δ m`. -/
theorem exists_compensating_path {A : VASS d Q} (hSC : A.StronglyConnected)
    {f : LinearMapVASS d Q} (hf : f.IsMaxRankedQRF A) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (π : VPath A),
        π.IsCycle →
        (∑ i : Fin d, f.normal i * (π.effect i : ℚ) = 0) →
        (∀ i : Fin d, -(m : ℤ) ≤ π.effect i) →
        ∃ ϱ : VPath A,
          (∀ i : Fin d, -(((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
            π.effect i + ϱ.effect i) ∧
          ∀ p ≤ ϱ.length, ∀ i : Fin d, -(δ * (m : ℝ)) ≤ ((ϱ.take p).effect i : ℝ) := by
  classical
  obtain ⟨c, hcPos, hCone⟩ := exists_compensating_cone_vec hf
  let δ : ℝ := c + ((2 * d + 1) * A.states.card * A.maxUpdate : ℕ)
  have hδPos : 0 < δ := by
    have : (0 : ℝ) ≤ (((2 * d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨δ, hδPos, fun m π hcyc hfZero hgeM => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨VPath.nil A π.start π.start_mem, fun i => ?_, fun p _ i => ?_⟩
    · have h0 : (0 : ℤ) ≤ π.effect i := by simpa using hgeM i
      have hnn : (0 : ℤ) ≤ (((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) := Int.natCast_nonneg _
      simp only [VPath.nil_effect, Pi.zero_apply, add_zero]
      linarith
    · simp [VPath.effect_eq_sum, VPath.take_edges, VPath.nil_edges]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    obtain ⟨k, a, vs, hkLe, haPos, hvsMem, hComp, hSub⟩ := hCone m π hcyc hfZero hgeM
    have hCubeBound : ∀ (b : Fin k → ℝ), (∀ j, 0 ≤ b j ∧ b j ≤ a j) →
        ∀ i : Fin d, -(c * (m : ℝ)) ≤ ∑ j : Fin k, b j * (vs j i : ℝ) := by
      intro b hb i
      let Sneg : Finset (Fin k) := Finset.univ.filter fun j => (vs j i : ℝ) < 0
      have h1 : ∑ j ∈ Sneg, a j * (vs j i : ℝ) ≤ ∑ j : Fin k, b j * (vs j i : ℝ) := by
        rw [← Finset.sum_add_sum_compl Sneg (fun j => b j * (vs j i : ℝ))]
        have hpos : 0 ≤ ∑ j ∈ Snegᶜ, b j * (vs j i : ℝ) :=
          Finset.sum_nonneg fun j hj => by
            have hge0 : 0 ≤ (vs j i : ℝ) := by
              simp only [Sneg, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_lt] at hj
              exact hj
            exact mul_nonneg (hb j).1 hge0
        have hle : ∑ j ∈ Sneg, a j * (vs j i : ℝ) ≤ ∑ j ∈ Sneg, b j * (vs j i : ℝ) :=
          Finset.sum_le_sum fun j hj => by
            have hlt0 : (vs j i : ℝ) < 0 := (Finset.mem_filter.mp hj).2
            nlinarith [(hb j).2]
        linarith
      exact (hSub Sneg i).trans h1
    have hExCyc : ∀ j : Fin k, ∃ γ : SimpleCycle A, γ.1.effect = vs j := fun j => by
      obtain ⟨c', hs, he⟩ := hvsMem j
      exact ⟨⟨c', hs⟩, he⟩
    choose γ hγEff using hExCyc
    let n : Fin k → ℕ := fun j => Nat.floor (a j)
    let J : Finset (Fin k) := Finset.univ.filter fun j => 1 ≤ n j
    by_cases hJempty : J = ∅
    · refine ⟨VPath.nil A π.start π.start_mem, fun i => ?_, fun p _ i => ?_⟩
      · have haLt1 : ∀ j : Fin k, a j < 1 := fun j => by
          by_contra hge
          push Not at hge
          have hn1 : 1 ≤ n j := Nat.le_floor (by simpa using hge)
          have : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hn1⟩
          rw [hJempty] at this; simp at this
        have hsumLe : ∑ j : Fin k, a j * (vs j i : ℝ) ≤
            ((k * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
          calc ∑ j : Fin k, a j * (vs j i : ℝ)
              ≤ ∑ _ : Fin k, ((A.states.card * A.maxUpdate : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hv1 : (vs j i : ℝ) ≤ ((A.states.card * A.maxUpdate : ℕ) : ℝ) := by
                  have h1 : (γ j).1.effect i ≤ ((γ j).1.length : ℤ) * (A.maxUpdate : ℤ) :=
                    (γ j).1.effect_le_length_mul_maxUpdate i
                  have h2 : ((γ j).1.length : ℤ) * (A.maxUpdate : ℤ) ≤
                      ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
                    exact_mod_cast Nat.mul_le_mul_right A.maxUpdate (γ j).2.length_le_card
                  rw [hγEff j] at h1
                  exact_mod_cast h1.trans h2
                nlinarith [haPos j, haLt1 j,
                  Nat.cast_nonneg (α := ℝ) (A.states.card * A.maxUpdate)]
            _ = ((k * A.states.card * A.maxUpdate : ℕ) : ℝ) := by simp [mul_assoc]
        have hR : -(((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) ≤ (π.effect i : ℝ) := by
          have hkR : ((k * A.states.card * A.maxUpdate : ℕ) : ℝ) ≤
              (((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate
              (Nat.mul_le_mul_right A.states.card (by omega))
          linarith [hComp i]
        simp only [VPath.nil_effect, Pi.zero_apply, add_zero]
        exact_mod_cast hR
      · simp only [VPath.effect_eq_sum, VPath.take_edges, VPath.nil_edges, List.take_nil,
          List.map_nil, List.sum_nil, Int.cast_zero]
        have : 0 ≤ δ * (m : ℝ) := mul_nonneg hδPos.le (Nat.cast_nonneg m)
        linarith
    · obtain ⟨cs, hcsSub, hcsCov, hcsPW⟩ :=
        partition_into_disjoint_clusters n γ J fun j hj => (Finset.mem_filter.mp hj).2
      have hcsNe : cs ≠ [] := by
        intro hnil
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hJempty
        obtain ⟨C, hC, _⟩ := hcsCov j hj
        rw [hnil] at hC; simp at hC
      have hConnect : ∀ (l : List (CycleCluster A n γ)), l ≠ [] →
          l.Pairwise (fun C₁ C₂ => Disjoint C₁.indices C₂.indices) →
          ∃ ϱ : VPath A,
            (∀ i : Fin d,
              (∑ C ∈ l.toFinset, ∑ j ∈ C.indices, (n j : ℤ) * (γ j).1.effect i) -
                (((l.length - 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤ ϱ.effect i) ∧
            ∀ p ≤ ϱ.length, ∃ q : Fin k → ℕ,
              (∀ j, q j ≤ n j) ∧
              (∀ j, q j ≠ 0 → ∃ C ∈ l, j ∈ C.indices) ∧
              ∀ i : Fin d,
                (∑ j : Fin k, (q j : ℤ) * (γ j).1.effect i) -
                  ((((l.map fun C => C.indices.card).sum + (l.length - 1)) *
                    A.states.card * A.maxUpdate : ℕ) : ℤ) ≤ (ϱ.take p).effect i := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons C rest ih =>
          intro _ hpw
          cases rest with
          | nil =>
            refine ⟨C.path, fun i => ?_, fun p hp => ?_⟩
            · simp [C.effect_eq i]
            · obtain ⟨qVec, hqLe, hqB⟩ := C.prefix_bound p hp
              refine ⟨fun j => if j ∈ C.indices then qVec j else 0,
                fun j => by
                  dsimp only
                  split_ifs with hj
                  · exact hqLe j hj
                  · exact Nat.zero_le _,
                fun j hj => ?_, fun i => ?_⟩
              · by_cases hmem : j ∈ C.indices
                · exact ⟨C, List.mem_cons_self, hmem⟩
                · simp [hmem] at hj
              · have hsumEq : ∑ j : Fin k,
                    ((if j ∈ C.indices then qVec j else 0 : ℕ) : ℤ) * (γ j).1.effect i =
                    ∑ j ∈ C.indices, (qVec j : ℤ) * (γ j).1.effect i := by
                  rw [← Finset.sum_subset (Finset.subset_univ C.indices)]
                  · refine Finset.sum_congr rfl fun j hj => by simp [hj]
                  · intro j _ hj; simp [hj]
                rw [hsumEq]
                simpa using hqB i
          | cons C₂ rest₂ =>
            have hpwTail : (C₂ :: rest₂).Pairwise fun X Y => Disjoint X.indices Y.indices :=
              (List.pairwise_cons.mp hpw).2
            obtain ⟨ϱ₂, hϱ₂Eff, hϱ₂Pref⟩ := ih (List.cons_ne_nil _ _) hpwTail
            obtain ⟨τ₀, hτ₀s, hτ₀e, _⟩ := hSC C.path.endState C.path.endState_mem
              ϱ₂.start ϱ₂.start_mem
            obtain ⟨τ, hτs, hτe, _, hτLen⟩ := exists_simple_path_of_path τ₀
            rw [hτ₀s] at hτs; rw [hτ₀e] at hτe
            let ϱ := (C.path.append τ hτs.symm).append ϱ₂ (by simpa using hτe)
            have hCnotIn : C ∉ (C₂ :: rest₂) := fun hmem => by
              have hdisj := (List.pairwise_cons.mp hpw).1 C hmem
              obtain ⟨j, hj⟩ := C.indices_nonempty
              exact Finset.disjoint_left.mp hdisj hj hj
            refine ⟨ϱ, fun i => ?_, fun p hp => ?_⟩
            · have hEffEq : ϱ.effect i = C.path.effect i + τ.effect i + ϱ₂.effect i := by
                simp [ϱ]
              have hτEff : -((A.states.card * A.maxUpdate : ℕ) : ℤ) ≤ τ.effect i := by
                have h1 := τ.neg_length_mul_maxUpdate_le_effect i
                have h2 : (τ.length : ℤ) * (A.maxUpdate : ℤ) ≤
                    ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
                  exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hτLen.le
                linarith
              have hSumSplit : ∑ X ∈ (C :: C₂ :: rest₂).toFinset,
                    ∑ j ∈ X.indices, (n j : ℤ) * (γ j).1.effect i =
                  (∑ j ∈ C.indices, (n j : ℤ) * (γ j).1.effect i) +
                    ∑ X ∈ (C₂ :: rest₂).toFinset,
                      ∑ j ∈ X.indices, (n j : ℤ) * (γ j).1.effect i := by
                rw [List.toFinset_cons, Finset.sum_insert (by simpa using hCnotIn)]
              rw [hEffEq, hSumSplit, C.effect_eq i]
              have h2 := hϱ₂Eff i
              have hlenCast :
                  ((((C :: C₂ :: rest₂).length - 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) =
                  ((A.states.card * A.maxUpdate : ℕ) : ℤ) +
                    ((((C₂ :: rest₂).length - 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) := by
                have hnat : ((C :: C₂ :: rest₂).length - 1) = 1 + ((C₂ :: rest₂).length - 1) := by
                  simp only [List.length_cons]; omega
                rw [hnat]
                push_cast
                ring
              linarith
            · have hEdges : ϱ.edges = C.path.edges ++ τ.edges ++ ϱ₂.edges := rfl
              have hLenTot : ϱ.length = C.path.length + τ.length + ϱ₂.length := by
                simp [ϱ]
              by_cases hp1 : p ≤ C.path.length
              · obtain ⟨qVec, hqLe, hqB⟩ := C.prefix_bound p hp1
                refine ⟨fun j => if j ∈ C.indices then qVec j else 0,
                  fun j => by
                    dsimp only
                    split_ifs with hj
                    · exact hqLe j hj
                    · exact Nat.zero_le _,
                  fun j hj => ?_, fun i => ?_⟩
                · by_cases hmem : j ∈ C.indices
                  · exact ⟨C, List.mem_cons_self, hmem⟩
                  · simp [hmem] at hj
                · have htk : (ϱ.take p).effect i = (C.path.take p).effect i := by
                    simp only [VPath.effect_eq_sum, VPath.take_edges, hEdges, List.append_assoc]
                    rw [List.take_append_of_le_length hp1]
                  have hsumEq : ∑ j : Fin k,
                      ((if j ∈ C.indices then qVec j else 0 : ℕ) : ℤ) * (γ j).1.effect i =
                      ∑ j ∈ C.indices, (qVec j : ℤ) * (γ j).1.effect i := by
                    rw [← Finset.sum_subset (Finset.subset_univ C.indices)]
                    · refine Finset.sum_congr rfl fun j hj => by simp [hj]
                    · intro j _ hj; simp [hj]
                  rw [htk, hsumEq]
                  have hB := hqB i
                  have hmono : ((C.indices.card * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
                      ((((C :: C₂ :: rest₂).map fun X => X.indices.card).sum +
                        ((C :: C₂ :: rest₂).length - 1)) * A.states.card * A.maxUpdate : ℕ) := by
                    exact_mod_cast Nat.mul_le_mul_right A.maxUpdate
                      (Nat.mul_le_mul_right A.states.card (by simp; omega))
                  linarith
              · by_cases hp2 : p ≤ C.path.length + τ.length
                · refine ⟨fun j => if j ∈ C.indices then n j else 0,
                    fun j => by dsimp only; split_ifs <;> simp,
                    fun j hj => by
                      by_cases hmem : j ∈ C.indices
                      · exact ⟨C, List.mem_cons_self, hmem⟩
                      · simp [hmem] at hj,
                    fun i => ?_⟩
                  have htk : (ϱ.take p).effect i =
                      C.path.effect i + (τ.take (p - C.path.length)).effect i := by
                    simp only [VPath.effect_eq_sum, VPath.take_edges, hEdges, List.append_assoc]
                    rw [List.take_append,
                      List.take_of_length_le (by change C.path.length ≤ p; omega),
                      List.take_append_of_le_length (by change p - C.path.length ≤ τ.length; omega),
                      List.map_append, List.sum_append]
                    rfl
                  have hsumEq : ∑ j : Fin k,
                      ((if j ∈ C.indices then n j else 0 : ℕ) : ℤ) * (γ j).1.effect i =
                      C.path.effect i := by
                    rw [C.effect_eq i, ← Finset.sum_subset (Finset.subset_univ C.indices)]
                    · refine Finset.sum_congr rfl fun j hj => by simp [hj]
                    · intro j _ hj; simp [hj]
                  have hτ1 := (τ.take (p - C.path.length)).neg_length_mul_maxUpdate_le_effect i
                  have hτ2 : ((τ.take (p - C.path.length)).length : ℤ) * (A.maxUpdate : ℤ) ≤
                      ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
                    have hl : (τ.take (p - C.path.length)).length ≤ A.states.card :=
                      le_trans (by rw [VPath.take_length]; exact Nat.min_le_right _ _) hτLen.le
                    exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hl
                  rw [htk, hsumEq]
                  have h1 : 1 ≤ ((C :: C₂ :: rest₂).map fun X => X.indices.card).sum +
                      ((C :: C₂ :: rest₂).length - 1) := by
                    simp only [List.length_cons]; omega
                  have hmono : ((A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
                      ((((C :: C₂ :: rest₂).map fun X => X.indices.card).sum +
                        ((C :: C₂ :: rest₂).length - 1)) * A.states.card * A.maxUpdate : ℕ) := by
                    have hmul := Nat.mul_le_mul_right A.maxUpdate
                      (Nat.mul_le_mul_right A.states.card h1)
                    simpa only [one_mul] using (Int.ofNat_le.mpr hmul)
                  linarith
                · have hp3 : p - (C.path.length + τ.length) ≤ ϱ₂.length := by omega
                  obtain ⟨q₂, hq₂Le, hq₂Supp, hq₂B⟩ :=
                    hϱ₂Pref (p - (C.path.length + τ.length)) hp3
                  have hq₂ZeroC : ∀ j ∈ C.indices, q₂ j = 0 := fun j hjC => by
                    by_contra hne
                    obtain ⟨X, hX, hjX⟩ := hq₂Supp j hne
                    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hpw).1 X hX) hjC hjX
                  refine ⟨fun j => if j ∈ C.indices then n j else q₂ j,
                    fun j => by
                      dsimp only
                      split_ifs
                      · exact le_rfl
                      · exact hq₂Le j,
                    fun j hj => ?_, fun i => ?_⟩
                  · by_cases hmem : j ∈ C.indices
                    · exact ⟨C, List.mem_cons_self, hmem⟩
                    · simp only [hmem, ↓reduceIte] at hj
                      obtain ⟨X, hX, hjX⟩ := hq₂Supp j hj
                      exact ⟨X, List.mem_cons_of_mem C hX, hjX⟩
                  · have htk : (ϱ.take p).effect i =
                        C.path.effect i + τ.effect i +
                          (ϱ₂.take (p - (C.path.length + τ.length))).effect i := by
                      simp only [VPath.effect_eq_sum, VPath.take_edges, hEdges]
                      rw [List.take_append,
                        List.take_of_length_le
                          (by rw [List.length_append]; change C.path.length + τ.length ≤ p; omega),
                        List.length_append, List.map_append, List.map_append,
                        List.sum_append, List.sum_append]
                      rfl
                    have hsumEq : ∑ j : Fin k,
                        ((if j ∈ C.indices then n j else q₂ j : ℕ) : ℤ) * (γ j).1.effect i =
                        C.path.effect i + ∑ j : Fin k, (q₂ j : ℤ) * (γ j).1.effect i := by
                      rw [C.effect_eq i,
                        ← Finset.sum_add_sum_compl C.indices
                          (fun j => ((if j ∈ C.indices then n j else q₂ j : ℕ) : ℤ) *
                            (γ j).1.effect i),
                        ← Finset.sum_add_sum_compl C.indices
                          (fun j => (q₂ j : ℤ) * (γ j).1.effect i)]
                      have h1 : ∑ j ∈ C.indices,
                          ((if j ∈ C.indices then n j else q₂ j : ℕ) : ℤ) * (γ j).1.effect i =
                          ∑ j ∈ C.indices, (n j : ℤ) * (γ j).1.effect i :=
                        Finset.sum_congr rfl fun j hj => by simp [hj]
                      have h2 : ∑ j ∈ C.indicesᶜ,
                          ((if j ∈ C.indices then n j else q₂ j : ℕ) : ℤ) * (γ j).1.effect i =
                          ∑ j ∈ C.indicesᶜ, (q₂ j : ℤ) * (γ j).1.effect i :=
                        Finset.sum_congr rfl fun j hj => by
                          have hnot : j ∉ C.indices := Finset.mem_compl.mp hj
                          simp [hnot]
                      have h3 : ∑ j ∈ C.indices, (q₂ j : ℤ) * (γ j).1.effect i = 0 :=
                        Finset.sum_eq_zero fun j hj => by simp [hq₂ZeroC j hj]
                      rw [h1, h2, h3, zero_add]
                    have hτEff : -((A.states.card * A.maxUpdate : ℕ) : ℤ) ≤ τ.effect i := by
                      have h1 := τ.neg_length_mul_maxUpdate_le_effect i
                      have h2 : (τ.length : ℤ) * (A.maxUpdate : ℤ) ≤
                          ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
                        exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hτLen.le
                      linarith
                    rw [htk, hsumEq]
                    have hB := hq₂B i
                    have hstep :
                        (((C₂ :: rest₂).map fun X => X.indices.card).sum +
                          ((C₂ :: rest₂).length - 1)) + 1 ≤
                        ((C :: C₂ :: rest₂).map fun X => X.indices.card).sum +
                          ((C :: C₂ :: rest₂).length - 1) := by
                      simp; omega
                    have hmono :
                        (((((C₂ :: rest₂).map fun X => X.indices.card).sum +
                          ((C₂ :: rest₂).length - 1)) * A.states.card * A.maxUpdate : ℕ) : ℤ) +
                        ((A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
                        ((((C :: C₂ :: rest₂).map fun X => X.indices.card).sum +
                          ((C :: C₂ :: rest₂).length - 1)) * A.states.card * A.maxUpdate : ℕ) := by
                      have hmul := Nat.mul_le_mul_right A.maxUpdate
                        (Nat.mul_le_mul_right A.states.card hstep)
                      have hmulZ : (((((C₂ :: rest₂).map fun X => X.indices.card).sum +
                          ((C₂ :: rest₂).length - 1) + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤
                          ((((C :: C₂ :: rest₂).map fun X => X.indices.card).sum +
                            ((C :: C₂ :: rest₂).length - 1)) * A.states.card * A.maxUpdate : ℕ) :=
                        Int.ofNat_le.mpr hmul
                      push_cast at hmulZ ⊢
                      linarith
                    linarith
      obtain ⟨ϱ, hϱEff, hϱPref⟩ := hConnect cs hcsNe (hcsPW.imp fun h => h.1)
      have hNodupCs : cs.Nodup :=
        hcsPW.imp fun h hEq => by
          subst hEq
          obtain ⟨j, hj⟩ := (‹CycleCluster A n γ›).indices_nonempty
          exact Finset.disjoint_left.mp h.1 hj hj
      have hBiUnion : cs.toFinset.biUnion CycleCluster.indices = J := by
        ext j
        simp only [Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨fun ⟨C, hC, hjC⟩ => hcsSub C hC hjC, fun hj => hcsCov j hj⟩
      have hPWDisj : (cs.toFinset : Set (CycleCluster A n γ)).PairwiseDisjoint
          CycleCluster.indices := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Finset.mem_coe, List.mem_toFinset] at hC₁ hC₂
        exact list_pairwise_forall_of_ne (hcsPW.imp fun h => h.1) (fun _ _ h => h.symm)
          hC₁ hC₂ hne
      have hSumCard : ∑ C ∈ cs.toFinset, C.indices.card = J.card := by
        rw [← Finset.card_biUnion hPWDisj, hBiUnion]
      have hMapSum : (cs.map fun C => C.indices.card).sum = J.card := by
        rw [← hSumCard, ← List.sum_toFinset _ hNodupCs]
      have hCsLenLe : cs.length ≤ J.card := by
        have h1 : cs.toFinset.card ≤ ∑ C ∈ cs.toFinset, C.indices.card := by
          calc cs.toFinset.card = ∑ _ ∈ cs.toFinset, 1 := by simp
            _ ≤ ∑ C ∈ cs.toFinset, C.indices.card :=
                Finset.sum_le_sum fun C _ => Finset.card_pos.mpr C.indices_nonempty
        rw [List.toFinset_card_of_nodup hNodupCs, hSumCard] at h1
        exact h1
      have hJLeD : J.card ≤ d := le_trans (by simpa using Finset.card_le_univ J) hkLe
      have hVisPW : (cs.toFinset : Set (CycleCluster A n γ)).PairwiseDisjoint
          (fun C => C.path.visitedStates.toFinset) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Finset.mem_coe, List.mem_toFinset] at hC₁ hC₂
        change Disjoint C₁.path.visitedStates.toFinset C₂.path.visitedStates.toFinset
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [List.mem_toFinset] at hq1 hq2
        have hsym : ∀ X Y : CycleCluster A n γ,
            (∀ q, q ∈ X.path.visitedStates → q ∉ Y.path.visitedStates) →
            (∀ q, q ∈ Y.path.visitedStates → q ∉ X.path.visitedStates) := fun _ _ h q hy hx =>
          h q hx hy
        exact (list_pairwise_forall_of_ne (hcsPW.imp fun h => h.2) hsym hC₁ hC₂ hne) q hq1 hq2
      have hSumVisLe : ∑ C ∈ cs.toFinset, C.path.visitedStates.toFinset.card ≤ A.states.card := by
        rw [← Finset.card_biUnion hVisPW]
        refine Finset.card_le_card fun q hq => ?_
        rcases Finset.mem_biUnion.mp hq with ⟨C, _, hqC⟩
        exact C.path.visitedStates_mem_states q (List.mem_toFinset.mp hqC)
      have hRoundBound : ∀ i : Fin d,
          ∑ j : Fin k, (a j - (if j ∈ J then (n j : ℝ) else 0)) * (vs j i : ℝ) ≤
            (((k - cs.length + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
        intro i
        rw [← Finset.sum_add_sum_compl J]
        have hInJ : ∑ j ∈ J, (a j - (if j ∈ J then (n j : ℝ) else 0)) * (vs j i : ℝ) ≤
            (((J.card - cs.length + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
          have hStep1 : ∑ j ∈ J, (a j - (if j ∈ J then (n j : ℝ) else 0)) * (vs j i : ℝ) ≤
              ∑ C ∈ cs.toFinset, ∑ j ∈ C.indices,
                ((C.path.visitedStates.toFinset.card * A.maxUpdate : ℕ) : ℝ) := by
            rw [← hBiUnion, Finset.sum_biUnion hPWDisj]
            refine Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun j hj => ?_
            have hjJ : j ∈ J := hcsSub C (List.mem_toFinset.mp hC) hj
            rw [hBiUnion]
            simp only [hjJ, ↓reduceIte]
            have hfrac0 : 0 ≤ a j - (n j : ℝ) := sub_nonneg.mpr (Nat.floor_le (haPos j).le)
            have hfrac1 : a j - (n j : ℝ) ≤ 1 := by
              have hlt : a j < (n j : ℝ) + 1 := Nat.lt_floor_add_one (a j)
              linarith
            have hlenLe : (γ j).1.length ≤ C.path.visitedStates.toFinset.card := by
              have hsub : ((γ j).1.edges.map Transition.src).toFinset ⊆
                  C.path.visitedStates.toFinset := by
                intro q hq
                rw [List.mem_toFinset] at hq ⊢
                rw [C.vis_eq q]
                refine ⟨j, hj, ?_⟩
                rw [(γ j).1.map_src_eq_visitedStates_dropLast] at hq
                exact (List.dropLast_sublist _).subset hq
              have hcard := (List.toFinset_card_of_nodup (γ j).2.2).symm
              calc (γ j).1.length = ((γ j).1.edges.map Transition.src).length := by
                    simp [VPath.length_eq_edges_length]
                _ = ((γ j).1.edges.map Transition.src).toFinset.card := hcard
                _ ≤ C.path.visitedStates.toFinset.card := Finset.card_le_card hsub
            have hvLe :
                (vs j i : ℝ) ≤ ((C.path.visitedStates.toFinset.card * A.maxUpdate : ℕ) : ℝ) := by
              have h1 := (γ j).1.effect_le_length_mul_maxUpdate i
              rw [hγEff j] at h1
              have h2 : ((γ j).1.length : ℤ) * (A.maxUpdate : ℤ) ≤
                  ((C.path.visitedStates.toFinset.card * A.maxUpdate : ℕ) : ℤ) := by
                exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hlenLe
              exact_mod_cast h1.trans h2
            nlinarith [Nat.cast_nonneg (α := ℝ) (C.path.visitedStates.toFinset.card * A.maxUpdate)]
          have hStep2 : ∑ C ∈ cs.toFinset, ∑ _ ∈ C.indices,
                ((C.path.visitedStates.toFinset.card * A.maxUpdate : ℕ) : ℝ) ≤
              (((J.card - cs.length + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
            have hNat : ∑ C ∈ cs.toFinset, C.indices.card * C.path.visitedStates.toFinset.card ≤
                (J.card - cs.length + 1) * A.states.card := by
              have hsplit :
                  ∑ C ∈ cs.toFinset, C.indices.card * C.path.visitedStates.toFinset.card =
                  (∑ C ∈ cs.toFinset, C.path.visitedStates.toFinset.card) +
                    ∑ C ∈ cs.toFinset,
                      (C.indices.card - 1) * C.path.visitedStates.toFinset.card := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun C _ => ?_
                have hpos : 1 ≤ C.indices.card := Finset.card_pos.mpr C.indices_nonempty
                cases hc : C.indices.card with
                | zero => omega
                | succ m =>
                  simp only [Nat.add_sub_cancel]
                  ring
              have h2 :
                  ∑ C ∈ cs.toFinset, (C.indices.card - 1) * C.path.visitedStates.toFinset.card ≤
                  (∑ C ∈ cs.toFinset, (C.indices.card - 1)) * A.states.card := by
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun C _ => Nat.mul_le_mul_left _ ?_
                exact Finset.card_le_card fun q hq =>
                  C.path.visitedStates_mem_states q (List.mem_toFinset.mp hq)
              have h3 : ∑ C ∈ cs.toFinset, (C.indices.card - 1) = J.card - cs.length := by
                have hadd : (∑ C ∈ cs.toFinset, (C.indices.card - 1)) + cs.toFinset.card =
                    ∑ C ∈ cs.toFinset, C.indices.card := by
                  have hcard1 : cs.toFinset.card = ∑ _ ∈ cs.toFinset, 1 := by simp
                  rw [hcard1, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun C _ => ?_
                  have := Finset.card_pos.mpr C.indices_nonempty; omega
                rw [List.toFinset_card_of_nodup hNodupCs, hSumCard] at hadd
                omega
              rw [hsplit]
              rw [h3] at h2
              have h4 : A.states.card + (J.card - cs.length) * A.states.card =
                  (J.card - cs.length + 1) * A.states.card := by ring
              omega
            have hNatMul := Nat.mul_le_mul_right A.maxUpdate hNat
            have hEq : ∑ C ∈ cs.toFinset, ∑ _ ∈ C.indices,
                ((C.path.visitedStates.toFinset.card * A.maxUpdate : ℕ) : ℝ) =
                (((∑ C ∈ cs.toFinset,
                  C.indices.card * C.path.visitedStates.toFinset.card) * A.maxUpdate : ℕ) : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum,
                Finset.sum_mul, mul_assoc]
            rw [hEq]
            exact_mod_cast hNatMul
          exact hStep1.trans hStep2
        have hOutJ : ∑ j ∈ Jᶜ, (a j - (if j ∈ J then (n j : ℝ) else 0)) * (vs j i : ℝ) ≤
            (((k - J.card) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
          calc ∑ j ∈ Jᶜ, (a j - (if j ∈ J then (n j : ℝ) else 0)) * (vs j i : ℝ)
              ≤ ∑ _ ∈ Jᶜ, ((A.states.card * A.maxUpdate : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hnotJ : j ∉ J := Finset.mem_compl.mp hj
                simp only [hnotJ, ↓reduceIte, sub_zero]
                have haLt1 : a j < 1 := by
                  by_contra hge; push Not at hge
                  exact hnotJ (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ j, Nat.le_floor (by simpa using hge)⟩)
                have hv1 : (vs j i : ℝ) ≤ ((A.states.card * A.maxUpdate : ℕ) : ℝ) := by
                  have h1 := (γ j).1.effect_le_length_mul_maxUpdate i
                  rw [hγEff j] at h1
                  have h2 : ((γ j).1.length : ℤ) * (A.maxUpdate : ℤ) ≤
                      ((A.states.card * A.maxUpdate : ℕ) : ℤ) := by
                    exact_mod_cast Nat.mul_le_mul_right A.maxUpdate (γ j).2.length_le_card
                  exact_mod_cast h1.trans h2
                nlinarith [haPos j, Nat.cast_nonneg (α := ℝ) (A.states.card * A.maxUpdate)]
            _ = ((Jᶜ.card * A.states.card * A.maxUpdate : ℕ) : ℝ) := by simp [mul_assoc]
            _ = (((k - J.card) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
                have hc : Jᶜ.card = k - J.card := by
                  have h1 := Finset.card_compl J
                  simpa using h1
                rw [hc]
        have hSumNat : (J.card - cs.length + 1) + (k - J.card) = k - cs.length + 1 := by
          have hJk : J.card ≤ k := by simpa using Finset.card_le_univ J
          omega
        have hSumR : (((J.card - cs.length + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) +
            (((k - J.card) * A.states.card * A.maxUpdate : ℕ) : ℝ) =
            (((k - cs.length + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
          rw [← Nat.cast_add]
          congr 1
          calc (J.card - cs.length + 1) * A.states.card * A.maxUpdate +
                (k - J.card) * A.states.card * A.maxUpdate
              = ((J.card - cs.length + 1) + (k - J.card)) * A.states.card * A.maxUpdate := by ring
            _ = (k - cs.length + 1) * A.states.card * A.maxUpdate := by rw [hSumNat]
        linarith
      refine ⟨ϱ, fun i => ?_, fun p hp i => ?_⟩
      · have hEffSum : ∑ C ∈ cs.toFinset, ∑ j ∈ C.indices, (n j : ℤ) * (γ j).1.effect i =
            ∑ j ∈ J, (n j : ℤ) * vs j i := by
          rw [← hBiUnion, Finset.sum_biUnion hPWDisj]
          refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun j _ => by rw [hγEff j]
        have hϱR : ((∑ j ∈ J, (n j : ℝ) * (vs j i : ℝ)) -
            (((cs.length - 1) * A.states.card * A.maxUpdate : ℕ) : ℝ)) ≤ (ϱ.effect i : ℝ) := by
          have h1 := hϱEff i
          rw [hEffSum] at h1
          have h1R : (((∑ j ∈ J, (n j : ℤ) * vs j i) -
              (((cs.length - 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) : ℤ) : ℝ) ≤
              (ϱ.effect i : ℝ) := by exact_mod_cast h1
          simpa [Int.cast_sum] using h1R
        have hSplitA : ∑ j : Fin k, a j * (vs j i : ℝ) =
            (∑ j ∈ J, (n j : ℝ) * (vs j i : ℝ)) +
            ∑ j : Fin k, (a j - (if j ∈ J then (n j : ℝ) else 0)) * (vs j i : ℝ) := by
          have h1 : ∑ j ∈ J, (n j : ℝ) * (vs j i : ℝ) =
              ∑ j : Fin k, (if j ∈ J then (n j : ℝ) else 0) * (vs j i : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun j hj => by simp [hj]
            · intro j _ hj; simp [hj]
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hTotNat : (k - cs.length + 1) + (cs.length - 1) ≤ d + 1 := by
          have hcsPos : 1 ≤ cs.length := List.length_pos_iff.mpr hcsNe
          have hJk : J.card ≤ k := by simpa using Finset.card_le_univ J
          omega
        have hTotR : (((k - cs.length + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) +
            (((cs.length - 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) ≤
            (((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by
          have hNat : (k - cs.length + 1) * A.states.card * A.maxUpdate +
              (cs.length - 1) * A.states.card * A.maxUpdate ≤
              (d + 1) * A.states.card * A.maxUpdate := by
            calc _ = ((k - cs.length + 1) + (cs.length - 1)) * A.states.card * A.maxUpdate := by
                  ring
              _ ≤ (d + 1) * A.states.card * A.maxUpdate :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTotNat)
          exact_mod_cast hNat
        have hGoalR : -(((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) ≤
            (π.effect i : ℝ) + (ϱ.effect i : ℝ) := by
          linarith [hComp i, hRoundBound i]
        change -(((d + 1) * A.states.card * A.maxUpdate : ℕ) : ℤ) ≤ π.effect i + ϱ.effect i
        exact_mod_cast hGoalR
      · obtain ⟨qVec, hqLe, _, hqB⟩ := hϱPref p hp
        have hqR : ∀ j : Fin k, 0 ≤ (qVec j : ℝ) ∧ (qVec j : ℝ) ≤ a j := fun j =>
          ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (hqLe j)).trans (Nat.floor_le (haPos j).le)⟩
        have hCube := hCubeBound (fun j => (qVec j : ℝ)) hqR i
        have hqBR : (∑ j : Fin k, (qVec j : ℝ) * (vs j i : ℝ)) -
            ((((cs.map fun C => C.indices.card).sum + (cs.length - 1)) *
              A.states.card * A.maxUpdate : ℕ) : ℝ) ≤ ((ϱ.take p).effect i : ℝ) := by
          have h1 := hqB i
          have h1R : (((∑ j : Fin k, (qVec j : ℤ) * (γ j).1.effect i) -
              ((((cs.map fun C => C.indices.card).sum + (cs.length - 1)) *
                A.states.card * A.maxUpdate : ℕ) : ℤ) : ℤ) : ℝ) ≤
              ((ϱ.take p).effect i : ℝ) := by
            exact_mod_cast h1
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_sum] at h1R
          simp only [Int.cast_mul, Int.cast_natCast, hγEff] at h1R
          exact h1R
        have hErrLe : (((cs.map fun C => C.indices.card).sum + (cs.length - 1)) *
              A.states.card * A.maxUpdate : ℕ) ≤
            (2 * d + 1) * A.states.card * A.maxUpdate := by
          rw [hMapSum]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have hErrR : ((((cs.map fun C => C.indices.card).sum + (cs.length - 1)) *
              A.states.card * A.maxUpdate : ℕ) : ℝ) ≤
            (((2 * d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) * (m : ℝ) := by
          have h1 : ((((cs.map fun C => C.indices.card).sum + (cs.length - 1)) *
              A.states.card * A.maxUpdate : ℕ) : ℝ) ≤
              (((2 * d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) := by exact_mod_cast hErrLe
          nlinarith [Nat.cast_nonneg (α := ℝ) ((2 * d + 1) * A.states.card * A.maxUpdate)]
        have hδm : δ * (m : ℝ) =
            c * (m : ℝ) + (((2 * d + 1) * A.states.card * A.maxUpdate : ℕ) : ℝ) * (m : ℝ) := by
          dsimp [δ]; ring
        linarith

end Papers.arxiv_1804_10985
