module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.Defs

/-!
# Concrete Network Graph Examples and Counterexamples

This module formalizes concrete finite network graphs illustrating the necessary conditions for
unique reconstruction from Path Correlation Data (PCD) and the delta-network comparison between
symmetric and non-symmetric routing.

## Main declarations

- **Finite route-table constructor and verification helpers**:
  `mkArrowWalkOfList`, `mkFiniteNetwork`, `pathsIntersectConnected_of_direct_left`,
  `pathsIntersectConnected_of_direct_right`, `pathsIntersectConnected_of_parent_tree`,
  `isAllPairsTreeConsistent_of_tree_or_direct`, `shared_source_of_local_tree`,
  `shared_receiver_of_symm`, `noUnusedEdges_of_routes`, `samePCD_of_natWeights`,
  `samePCD_of_symm_natWeights`, `not_iso_card`, `not_iso_arcCount`,
  `mem_left_iff_of_route_mem`, `symm_same_side`, `not_isSymmSeparable_of_base`,
  `not_isSeparable_of_base`, `not_allPairs_of_pair`.
- **Necessity of no unused edges (Example 1, Figure 8)**:
  `unusedEdgeNetworkA`, `unusedEdgeNetworkB`, `unusedEdgeNetworkA_isCompliant`,
  `unusedEdgeNetworkA_isSymmCompliant`, `unusedEdgeNetworkB_not_noUnusedEdges`,
  `unusedEdgeNetwork_samePCD`, `unusedEdgeNetwork_not_iso`.
- **Necessity of no trivial internal vertices (Example 2, Figure 9)**:
  `trivialVertexNetworkA`, `trivialVertexNetworkB`, `trivialVertexNetworkA_isSymmTrivialInternal`,
  `directedTrivialNetworkA`, `directedTrivialNetworkA_isTrivialInternal`,
  `trivialVertexNetworkB_isCompliant`, `trivialVertexNetworkB_isSymmCompliant`,
  `trivialVertexNetwork_samePCD`, `trivialVertexNetwork_not_iso`.
- **Necessity of no separable internal vertices (Example 3, Figure 10)**:
  `separableVertexNetworkA`, `separableVertexNetworkB`,
  `separableVertexNetworkA_not_isTrivialInternal`, `separableVertexNetworkA_isSeparable`,
  `separableVertexNetworkA_isSymmSeparable`, `separableVertexNetworkB_isSymmCompliant`,
  `separableVertexNetwork_samePCD`, `separableVertexNetwork_not_iso`.
- **Delta reconstruction example (Section 4.2, Figure 17)**:
  `deltaNetwork`, `deltaSplitNetwork`, `deltaNetwork_isSymmCompliant`,
  `deltaNetwork_internal_isSeparable`, `deltaSplitNetwork_isCompliant`, `delta_samePCD`,
  `delta_not_iso`.

## Source correspondence

- `section2.tex` (`arXiv:1804.04574v2`, Section 2.2):
  - Example 1, Figure 8: `unusedEdgeNetworkA`, `unusedEdgeNetworkB`,
    `unusedEdgeNetworkA_isCompliant`, `unusedEdgeNetworkA_isSymmCompliant`,
    `unusedEdgeNetworkB_not_noUnusedEdges`, `unusedEdgeNetwork_samePCD`,
    `unusedEdgeNetwork_not_iso`.
  - Example 2, Figure 9: `trivialVertexNetworkA`, `trivialVertexNetworkB`,
    `trivialVertexNetworkA_isSymmTrivialInternal`, `directedTrivialNetworkA`,
    `directedTrivialNetworkA_isTrivialInternal`, `trivialVertexNetworkB_isSymmCompliant`,
    `trivialVertexNetwork_samePCD`, `trivialVertexNetwork_not_iso`.
  - Example 3, Figure 10: `separableVertexNetworkA`, `separableVertexNetworkB`,
    `separableVertexNetworkA_not_isTrivialInternal`, `separableVertexNetworkA_isSeparable`,
    `separableVertexNetworkA_isSymmSeparable`, `separableVertexNetwork_samePCD`,
    `separableVertexNetwork_not_iso`.
- `section4.tex` (Section 4.2):
  - Figure 17: `deltaNetwork`, `deltaSplitNetwork`, `deltaNetwork_isSymmCompliant`,
    `deltaNetwork_internal_isSeparable`, `deltaSplitNetwork_isCompliant`, `delta_samePCD`,
    `delta_not_iso`.

## Formalization notes

None. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section Helpers

variable {V : Type*}

/-- Construct a `TauCeti.ArrowWalk` in `D` with prescribed vertex list `l`. -/
def mkArrowWalkOfList (D : Digraph V) : ∀ (l : List V) {s t : V},
    List.IsChain D.Adj l → l.head? = some s → l.getLast? = some t →
    { w : TauCeti.ArrowWalk D.AdjHom s t // w.vertices = l } := by
  intro l; induction l using List.reverseRecOn with
  | nil => intro _ _ _ hh _; simp at hh
  | append_singleton xs y ih =>
    intro s t hc hh hl; simp only [List.getLast?_concat, Option.some.injEq] at hl; subst hl
    cases xs using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh; subst hh
      exact ⟨TauCeti.ArrowWalk.nil y, TauCeti.ArrowWalk.vertices_nil y⟩
    | append_singleton ys x =>
      have hhead : (ys ++ [x]).head? = some s := by cases ys <;> simpa using hh
      have hpre : List.IsChain D.Adj (ys ++ [x]) := isChain_iff_forall_mem_pathArcs.2 fun e he ↦
        isChain_iff_forall_mem_pathArcs.1 hc e (pathArcs_subset_of_prefix ⟨[y], rfl⟩ he)
      have hadj : D.Adj x y := isChain_iff_forall_mem_pathArcs.1 hc (x, y)
        (mem_pathArcs_iff_exists_append.2 ⟨ys, [], by simp [List.append_assoc]⟩)
      obtain ⟨w, hw⟩ := ih (t := x) hpre hhead (by simp)
      exact ⟨w.cons ⟨hadj⟩, by rw [TauCeti.ArrowWalk.vertices_cons, hw, List.concat_eq_append]⟩

/-- A direct two-vertex list `[a, b]` intersects `l` connectedly whenever `l` cannot contain both
`a` and `b` unless `l = [a, b]` or `l = [b, a]`. -/
theorem pathsIntersectConnected_of_direct_left {a b : V} {l : List V}
    (hpair : a ∈ l → b ∈ l → l = [a, b] ∨ l = [b, a]) : PathsIntersectConnected [a, b] l := by
  rw [pathsIntersectConnected_def]; intro p₁ m₁ s₁ x y hl hx hy
  rcases p₁ with _ | ⟨_, p1⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
    rcases hl with ⟨rfl, htail⟩; rcases m₁ with _ | ⟨_, m1⟩
    · simp only [List.nil_append, List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
      rcases hpair hx hy with rfl | rfl
      · exact Or.inl ⟨[], [], rfl⟩
      · exact Or.inr ⟨[], [], rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at htail; cases m1 <;> simp at htail
  · simp only [List.cons_append, List.cons.injEq] at hl; cases p1 <;> simp at hl

/-- Symmetric version of `pathsIntersectConnected_of_direct_left` with `[a, b]` on the right. -/
theorem pathsIntersectConnected_of_direct_right {a b : V} {l : List V}
    (hnd : l.Nodup) (hpair : a ∈ l → b ∈ l → l = [a, b] ∨ l = [b, a]) :
    PathsIntersectConnected l [a, b] := (pathsIntersectConnected_of_direct_left hpair).symm hnd

private theorem mem_tail_of_down_chain {par : V → Option V} {rank : V → ℕ}
    (hpar : ∀ {u v : V}, par u = some v → rank v < rank u) :
    ∀ {l : List V} {u v : V}, (u :: v :: l).Nodup →
      List.IsChain (fun a b ↦ par a = some b ∨ par b = some a) (u :: v :: l) →
      par v = some u → ∀ w ∈ v :: l, rank u < rank w := by
  intro l; induction l with
  | nil => intro u v _ _ hvu w hw; have hwv : w = v := by simpa using hw
           subst hwv; exact hpar hvu
  | cons z zs ih =>
    intro u v hnd hc hvu w hw
    have hzv : par z = some v := by
      rcases (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hc).2).1 with hvz | hzv
      · have huz : u = z := Option.some.inj (hvu.symm.trans hvz)
        subst huz; exact ((List.nodup_cons.1 hnd).1 (by simp)).elim
      · exact hzv
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact hpar hvu
    · exact (hpar hvu).trans (ih hnd.of_cons (List.isChain_cons_cons.1 hc).2 hzv w hw')

private theorem chain_reverse_symm {T : V → V → Prop} (hsym : ∀ {a b}, T a b → T b a)
    {l : List V} (h : List.IsChain T l) : List.IsChain T l.reverse := by
  rw [isChain_iff_forall_mem_pathArcs] at h ⊢; intro e he
  rw [pathArcs_reverse, List.mem_map] at he; obtain ⟨⟨a, b⟩, he', heq⟩ := he
  rw [List.mem_reverse] at he'; cases e
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  exact hsym (h _ he')

private theorem unique_parent_chain {par : V → Option V} {rank : V → ℕ}
    (hpar : ∀ {u v : V}, par u = some v → rank v < rank u) :
    ∀ (k : ℕ) {u v : V} {m₁ m₂ : List V}, m₁.length + m₂.length ≤ k →
      (u :: (m₁ ++ [v])).Nodup →
      List.IsChain (fun a b ↦ par a = some b ∨ par b = some a) (u :: (m₁ ++ [v])) →
      (u :: (m₂ ++ [v])).Nodup →
      List.IsChain (fun a b ↦ par a = some b ∨ par b = some a) (u :: (m₂ ++ [v])) →
      m₁ = m₂ := by
  let T : V → V → Prop := fun a b ↦ par a = some b ∨ par b = some a
  have hstep : ∀ {a b : V} {m : List V}, (a :: (m ++ [b])).Nodup →
      List.IsChain T (a :: (m ++ [b])) → rank b ≤ rank a →
      ∃ c rest, m ++ [b] = c :: rest ∧ par a = some c := by
    intro a b m hnd hc hr; rcases hm : m ++ [b] with _ | ⟨c, rest⟩
    · exact (List.append_ne_nil_of_right_ne_nil m (List.cons_ne_nil b []) hm).elim
    · rw [hm] at hnd hc; rcases (List.isChain_cons_cons.1 hc).1 with hac | hca
      · exact ⟨c, rest, rfl, hac⟩
      · have := mem_tail_of_down_chain hpar hnd hc hca b (by rw [← hm]; simp); omega
  have hpeel : ∀ {u v : V} {m₁ m₂ : List V},
      (∀ {a b : V} {n₁ n₂ : List V}, n₁.length + n₂.length < m₁.length + m₂.length →
        (a :: (n₁ ++ [b])).Nodup → List.IsChain T (a :: (n₁ ++ [b])) →
        (a :: (n₂ ++ [b])).Nodup → List.IsChain T (a :: (n₂ ++ [b])) → n₁ = n₂) →
      rank v ≤ rank u → (u :: (m₁ ++ [v])).Nodup → List.IsChain T (u :: (m₁ ++ [v])) →
      (u :: (m₂ ++ [v])).Nodup → List.IsChain T (u :: (m₂ ++ [v])) → m₁ = m₂ := by
    intro u v m₁ m₂ ih hru hnd₁ hc₁ hnd₂ hc₂
    obtain ⟨c₁, _, hm₁, hp₁⟩ := hstep hnd₁ hc₁ hru
    obtain ⟨c₂, _, hm₂, hp₂⟩ := hstep hnd₂ hc₂ hru
    have hce : c₁ = c₂ := Option.some.inj (hp₁.symm.trans hp₂); subst hce
    rcases m₁ with _ | ⟨x₁, t₁⟩ <;> rcases m₂ with _ | ⟨x₂, t₂⟩
    · rfl
    · simp only [List.nil_append, List.cons.injEq] at hm₁
      simp only [List.cons_append, List.cons.injEq] at hm₂
      rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩
      rw [List.cons_append] at hnd₂; exact ((List.nodup_cons.1 hnd₂.of_cons).1 (by simp)).elim
    · simp only [List.cons_append, List.cons.injEq] at hm₁
      simp only [List.nil_append, List.cons.injEq] at hm₂
      rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩
      rw [List.cons_append] at hnd₁; exact ((List.nodup_cons.1 hnd₁.of_cons).1 (by simp)).elim
    · simp only [List.cons_append, List.cons.injEq] at hm₁ hm₂
      rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩
      rw [ih (by simp; omega) hnd₁.of_cons (List.isChain_cons_cons.1 hc₁).2
        hnd₂.of_cons (List.isChain_cons_cons.1 hc₂).2]
  intro k; induction k with
  | zero =>
    intro _ _ m₁ m₂ hlen _ _ _ _
    have h1 : m₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : m₂ = [] := List.eq_nil_of_length_eq_zero (by omega); rw [h1, h2]
  | succ k ih =>
    intro u v m₁ m₂ hlen hnd₁ hc₁ hnd₂ hc₂
    by_cases hru : rank v ≤ rank u
    · exact hpeel (fun hlt ↦ ih (by omega)) hru hnd₁ hc₁ hnd₂ hc₂
    · have hrev : ∀ (m : List V), (v :: (m.reverse ++ [u])) = (u :: (m ++ [v])).reverse := fun _ ↦
        by simp [List.reverse_append]
      exact List.reverse_injective (hpeel (fun hlt ↦ ih (by simp at hlt; omega)) (by omega)
        (hrev m₁ ▸ List.nodup_reverse.2 hnd₁)
        (hrev m₁ ▸ chain_reverse_symm (fun h ↦ h.symm) hc₁)
        (hrev m₂ ▸ List.nodup_reverse.2 hnd₂)
        (hrev m₂ ▸ chain_reverse_symm (fun h ↦ h.symm) hc₂))

/-- Two simple paths whose arcs lie in a rooted tree `(par, rank)` have connected intersection. -/
theorem pathsIntersectConnected_of_parent_tree (par : V → Option V) (rank : V → ℕ)
    (hpar : ∀ {u v : V}, par u = some v → rank v < rank u)
    {l₁ l₂ : List V} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hc₁ : List.IsChain (fun a b ↦ par a = some b ∨ par b = some a) l₁)
    (hc₂ : List.IsChain (fun a b ↦ par a = some b ∨ par b = some a) l₂) :
    PathsIntersectConnected l₁ l₂ := by
  let T : V → V → Prop := fun a b ↦ par a = some b ∨ par b = some a
  have hsub : ∀ {p m s : List V}, List.IsChain T (p ++ m ++ s) → List.IsChain T m := by
    intro p m s h; rw [isChain_iff_forall_mem_pathArcs] at h ⊢; intro e he
    obtain ⟨q, r, hqr⟩ := mem_pathArcs_iff_exists_append.1 he
    exact h e (mem_pathArcs_iff_exists_append.2 ⟨p ++ q, r ++ s, by
      simpa [List.append_assoc] using congrArg (fun t ↦ p ++ t ++ s) hqr⟩)
  rw [pathsIntersectConnected_def]; intro p₁ m₁ s₁ x y hl₁ hx hy
  have hne : x ≠ y := by
    rw [hl₁, List.nodup_append] at hnd₁
    rintro rfl; exact hnd₁.2.2 x (by simp) x List.mem_cons_self rfl
  have hseg₁ : (x :: (m₁ ++ [y])).Nodup ∧ List.IsChain T (x :: (m₁ ++ [y])) := by
    subst hl₁
    have hsp : p₁ ++ x :: m₁ ++ y :: s₁ = p₁ ++ (x :: (m₁ ++ [y])) ++ s₁ := by
      simp [List.append_assoc]
    have hi : x :: (m₁ ++ [y]) <:+: p₁ ++ x :: m₁ ++ y :: s₁ := ⟨p₁, s₁, hsp.symm⟩
    exact ⟨hnd₁.sublist hi.sublist, hsub (hsp ▸ hc₁)⟩
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx; simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hyp | rfl | hys
  · obtain ⟨p₂, m₂, rfl⟩ := List.append_of_mem hyp
    have hsp : (p₂ ++ y :: m₂) ++ x :: s = p₂ ++ (y :: (m₂ ++ [x])) ++ s := by
      simp [List.append_assoc]
    have hi : y :: (m₂ ++ [x]) <:+: (p₂ ++ y :: m₂) ++ x :: s := ⟨p₂, s, hsp.symm⟩
    have hrev : x :: (m₂.reverse ++ [y]) = (y :: (m₂ ++ [x])).reverse := by
      simp [List.reverse_append]
    have hm := unique_parent_chain hpar (m₁.length + m₂.reverse.length) le_rfl hseg₁.1 hseg₁.2
      (hrev ▸ List.nodup_reverse.2 (hnd₂.sublist hi.sublist))
      (hrev ▸ chain_reverse_symm (fun h ↦ h.symm) (hsub (hsp ▸ hc₂)))
    exact Or.inr ⟨p₂, s, by rw [hm, List.reverse_reverse, List.append_assoc]⟩
  · exact (hne rfl).elim
  · obtain ⟨m₂, s₂, rfl⟩ := List.append_of_mem hys
    have hsp : p ++ x :: (m₂ ++ y :: s₂) = p ++ (x :: (m₂ ++ [y])) ++ s₂ := by
      simp [List.append_assoc]
    have hi : x :: (m₂ ++ [y]) <:+: p ++ x :: (m₂ ++ y :: s₂) := ⟨p, s₂, hsp.symm⟩
    have hm := unique_parent_chain hpar (m₁.length + m₂.length) le_rfl hseg₁.1 hseg₁.2
      (hnd₂.sublist hi.sublist) (hsub (hsp ▸ hc₂))
    exact Or.inl ⟨p, s₂, by rw [hm, List.append_assoc]; simp [List.cons_append]⟩

/-- Structural criterion for all-pairs tree consistency: if every route is either a direct edge
`[b₁, b₂]` (symmetrically `[b₂, b₁]`) or lies inside a fixed rooted tree `(par, rank)`, then every
pair of routes has connected intersection. -/
theorem isAllPairsTreeConsistent_of_tree_or_direct {boundary : Finset V}
    {routeList : V → V → List V} (par : V → Option V) (rank : V → ℕ)
    (hpar : ∀ {u v : V}, par u = some v → rank v < rank u)
    (hnodup : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ → (routeList b₁ b₂).Nodup)
    (hnob : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      ∀ {x : V}, x ∈ routeList b₁ b₂ → x ∈ boundary → x = b₁ ∨ x = b₂)
    (hsym_direct : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      routeList b₁ b₂ = [b₁, b₂] → routeList b₂ b₁ = [b₂, b₁])
    (hclass : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      routeList b₁ b₂ = [b₁, b₂] ∨
        List.IsChain (fun a b ↦ par a = some b ∨ par b = some a) (routeList b₁ b₂)) :
    ∀ {b₁ b₁' b₂ b₂' : V}, b₁ ∈ boundary → b₁' ∈ boundary → b₁ ≠ b₁' →
      b₂ ∈ boundary → b₂' ∈ boundary → b₂ ≠ b₂' →
      PathsIntersectConnected (routeList b₁ b₁') (routeList b₂ b₂') := by
  intro b₁ b₁' b₂ b₂' hb₁ hb₁' hne₁ hb₂ hb₂' hne₂
  have hpair : ∀ {a b c d : V} (ha : a ∈ boundary) (hb : b ∈ boundary) (hab : a ≠ b)
      (hc : c ∈ boundary) (hd : d ∈ boundary) (hcd : c ≠ d), routeList a b = [a, b] →
      a ∈ routeList c d → b ∈ routeList c d → routeList c d = [a, b] ∨ routeList c d = [b, a] := by
    intro a b c d ha hb hab hc hd hcd hdir hac hbc
    rcases hnob hc hd hcd hac ha with rfl | rfl <;> rcases hnob hc hd hcd hbc hb with h | h
    · exact (hab h.symm).elim
    · subst h; exact Or.inl hdir
    · subst h; exact Or.inr (hsym_direct ha hb hab hdir)
    · exact (hab h.symm).elim
  rcases hclass hb₁ hb₁' hne₁ with h₁ | hc₁
  · rw [h₁]; exact pathsIntersectConnected_of_direct_left (hpair hb₁ hb₁' hne₁ hb₂ hb₂' hne₂ h₁)
  · rcases hclass hb₂ hb₂' hne₂ with h₂ | hc₂
    · rw [h₂]; exact pathsIntersectConnected_of_direct_right (hnodup hb₁ hb₁' hne₁)
        (hpair hb₂ hb₂' hne₂ hb₁ hb₁' hne₁ h₂)
    · exact pathsIntersectConnected_of_parent_tree par rank hpar
        (hnodup hb₁ hb₁' hne₁) (hnodup hb₂ hb₂' hne₂) hc₁ hc₂

/-- Shared-source tree-consistency criterion from per-source rooted trees `(par b, rank b)` and
direct edges. -/
theorem shared_source_of_local_tree {boundary : Finset V} {routeList : V → V → List V}
    (par : V → V → Option V) (rank : V → V → ℕ)
    (hpar : ∀ b, ∀ {u v : V}, par b u = some v → rank b v < rank b u)
    (hnodup : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ → (routeList b₁ b₂).Nodup)
    (hnob : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      ∀ {x : V}, x ∈ routeList b₁ b₂ → x ∈ boundary → x = b₁ ∨ x = b₂)
    (hclass : ∀ {b b₁ : V}, b ∈ boundary → b₁ ∈ boundary → b ≠ b₁ →
      routeList b b₁ = [b, b₁] ∨
        List.IsChain (fun a c ↦ par b a = some c ∨ par b c = some a) (routeList b b₁)) :
    ∀ {b b₁ b₂ : V}, b ∈ boundary → b₁ ∈ boundary → b₂ ∈ boundary → b ≠ b₁ → b ≠ b₂ →
      PathsIntersectConnected (routeList b b₁) (routeList b b₂) := by
  intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
  have hpair : ∀ {a c : V} (ha : a ∈ boundary) (hc : c ∈ boundary) (hba : b ≠ a) (hbc : b ≠ c),
      routeList b a = [b, a] → b ∈ routeList b c → a ∈ routeList b c →
      routeList b c = [b, a] ∨ routeList b c = [a, b] := by
    intro a c ha hc hba hbc hdir _ hac
    rcases hnob hb hc hbc hac ha with h | h
    · exact (hba h.symm).elim
    · subst h; exact Or.inl hdir
  rcases hclass hb hb₁ h₁ with hd₁ | hc₁
  · rw [hd₁]; exact pathsIntersectConnected_of_direct_left (hpair hb₁ hb₂ h₁ h₂ hd₁)
  · rcases hclass hb hb₂ h₂ with hd₂ | hc₂
    · rw [hd₂]; exact pathsIntersectConnected_of_direct_right (hnodup hb hb₁ h₁)
        (hpair hb₂ hb₁ h₂ h₁ hd₂)
    · exact pathsIntersectConnected_of_parent_tree (par b) (rank b) (hpar b)
        (hnodup hb hb₁ h₁) (hnodup hb hb₂ h₂) hc₁ hc₂

/-- Under route reversal, shared-source tree consistency implies shared-receiver tree
consistency. -/
theorem shared_receiver_of_symm {boundary : Finset V} {routeList : V → V → List V}
    (hrev : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      routeList b₂ b₁ = (routeList b₁ b₂).reverse)
    (hsrc : ∀ {b b₁ b₂ : V}, b ∈ boundary → b₁ ∈ boundary → b₂ ∈ boundary → b ≠ b₁ → b ≠ b₂ →
      PathsIntersectConnected (routeList b b₁) (routeList b b₂)) :
    ∀ {b b₁ b₂ : V}, b ∈ boundary → b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b → b₂ ≠ b →
      PathsIntersectConnected (routeList b₁ b) (routeList b₂ b) := by
  intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
  rw [hrev hb hb₁ h₁.symm, hrev hb hb₂ h₂.symm]
  exact (hsrc hb hb₁ hb₂ h₁.symm h₂.symm).reverse_left.reverse_right

/-- Integer-weight path length for decidable `SamePCD` checks on concrete finite networks. -/
def natPathLength (w : V → V → ℕ) (l : List V) : ℕ :=
  ((pathArcs l).map fun e ↦ w e.1 e.2).sum

private theorem pathLength_natCast (w : V → V → ℕ) (l : List V) :
    pathLength (fun u v ↦ (w u v : ℝ)) l = (natPathLength w l : ℝ) := by
  rw [pathLength_def, natPathLength]
  induction (pathArcs l) with | nil => simp | cons _ _ ih => simp [ih]

private theorem list_ne_append_of_not_mem {l : List V} {x y z : V}
    (hz : z ∉ l) (p s : List V) : l ≠ p ++ x :: [z] ++ y :: s := fun h ↦ hz (h ▸ by simp)

/-- Canonical boundary equivalence between `{b : Fin n // b.1 < k}` and `{b : Fin m // b.1 < k}`. -/
def finPrefixEquiv {n m k : ℕ} (hn : k ≤ n) (hm : k ≤ m)
    {B₁ : Finset (Fin n)} {B₂ : Finset (Fin m)}
    (hB₁ : ∀ x : Fin n, x ∈ B₁ ↔ x.1 < k) (hB₂ : ∀ x : Fin m, x ∈ B₂ ↔ x.1 < k) :
    {b // b ∈ B₁} ≃ {b // b ∈ B₂} where
  toFun b := ⟨⟨b.1.1, lt_of_lt_of_le ((hB₁ b.1).1 b.2) hm⟩, (hB₂ _).2 ((hB₁ b.1).1 b.2)⟩
  invFun b := ⟨⟨b.1.1, lt_of_lt_of_le ((hB₂ b.1).1 b.2) hn⟩, (hB₁ _).2 ((hB₂ b.1).1 b.2)⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Subtype.ext (Fin.ext rfl)

end Helpers

section FiniteConstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct a `NetworkGraph` from explicit vertex lists `routeList : V → V → List V`. -/
def mkFiniteNetwork (graph : Digraph V) (loopless : graph.IsLoopless) (weight : V → V → ℝ)
    (weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight u v) (boundary : Finset V)
    (routeList : V → V → List V)
    (hchain : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      List.IsChain graph.Adj (routeList b₁ b₂))
    (hhead : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      (routeList b₁ b₂).head? = some b₁)
    (hlast : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      (routeList b₁ b₂).getLast? = some b₂)
    (hnodup : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      (routeList b₁ b₂).Nodup)
    (hnob : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
      ∀ {x : V}, x ∈ routeList b₁ b₂ → x ∈ boundary → x = b₁ ∨ x = b₂)
    (hsrc : ∀ {b b₁ b₂ : V}, b ∈ boundary → b₁ ∈ boundary → b₂ ∈ boundary →
      b ≠ b₁ → b ≠ b₂ → PathsIntersectConnected (routeList b b₁) (routeList b b₂))
    (hrcv : ∀ {b b₁ b₂ : V}, b ∈ boundary → b₁ ∈ boundary → b₂ ∈ boundary →
      b₁ ≠ b → b₂ ≠ b → PathsIntersectConnected (routeList b₁ b) (routeList b₂ b)) :
    NetworkGraph V where
  graph := graph; loopless := loopless; weight := weight; weight_pos := weight_pos
  boundary := boundary
  route hb₁ hb₂ hne := (mkArrowWalkOfList graph (routeList _ _)
    (hchain hb₁ hb₂ hne) (hhead hb₁ hb₂ hne) (hlast hb₁ hb₂ hne)).1
  route_isPath hb₁ hb₂ hne := by
    rw [TauCeti.ArrowWalk.isPath_def, (mkArrowWalkOfList graph (routeList _ _)
      (hchain hb₁ hb₂ hne) (hhead hb₁ hb₂ hne) (hlast hb₁ hb₂ hne)).2]; exact hnodup hb₁ hb₂ hne
  route_no_internal_boundary hb₁ hb₂ hne x hx hxb := by
    rw [(mkArrowWalkOfList graph (routeList _ _)
      (hchain hb₁ hb₂ hne) (hhead hb₁ hb₂ hne) (hlast hb₁ hb₂ hne)).2] at hx
    exact hnob hb₁ hb₂ hne hx hxb
  source_tree_consistent hb hb₁ hb₂ h₁ h₂ := by
    rw [(mkArrowWalkOfList graph (routeList _ _)
        (hchain hb hb₁ h₁) (hhead hb hb₁ h₁) (hlast hb hb₁ h₁)).2,
      (mkArrowWalkOfList graph (routeList _ _)
        (hchain hb hb₂ h₂) (hhead hb hb₂ h₂) (hlast hb hb₂ h₂)).2]; exact hsrc hb hb₁ hb₂ h₁ h₂
  receiver_tree_consistent hb hb₁ hb₂ h₁ h₂ := by
    rw [(mkArrowWalkOfList graph (routeList _ _)
        (hchain hb₁ hb h₁) (hhead hb₁ hb h₁) (hlast hb₁ hb h₁)).2,
      (mkArrowWalkOfList graph (routeList _ _)
        (hchain hb₂ hb h₂) (hhead hb₂ hb h₂) (hlast hb₂ hb h₂)).2]; exact hrcv hb hb₁ hb₂ h₁ h₂

@[simp] theorem mkFiniteNetwork_route_vertices
    (graph : Digraph V) (loopless : graph.IsLoopless) (weight : V → V → ℝ)
    (weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight u v) (boundary : Finset V)
    (routeList : V → V → List V) (hchain hhead hlast hnodup hnob hsrc hrcv)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ boundary) (hb₂ : b₂ ∈ boundary) (hne : b₁ ≠ b₂) :
    ((mkFiniteNetwork graph loopless weight weight_pos boundary routeList
      hchain hhead hlast hnodup hnob hsrc hrcv).route hb₁ hb₂ hne).vertices =
      routeList b₁ b₂ :=
  (mkArrowWalkOfList graph (routeList b₁ b₂)
    (hchain hb₁ hb₂ hne) (hhead hb₁ hb₂ hne) (hlast hb₁ hb₂ hne)).2

/-- Verify `N.NoUnusedEdges` from explicit route vertex lists `r`. -/
theorem noUnusedEdges_of_routes {N : NetworkGraph V} {r : V → V → List V}
    (hr : ∀ {b₁ b₂} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
      (N.route hb₁ hb₂ hne).vertices = r b₁ b₂)
    (h : ∀ u v : V, N.graph.Adj u v →
      ∃ b₁ ∈ N.boundary, ∃ b₂ ∈ N.boundary, b₁ ≠ b₂ ∧ (u, v) ∈ pathArcs (r b₁ b₂)) :
    N.NoUnusedEdges := by
  rw [NetworkGraph.noUnusedEdges_def]; intro u v huv; rw [NetworkGraph.isUsedEdge_def]
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, he⟩ := h u v huv
  exact ⟨b₁, b₂, hb₁, hb₂, hne, (hr hb₁ hb₂ hne).symm ▸ he⟩

/-- Prove `SamePCD` for networks with natural-number-valued weights from explicit route lists. -/
theorem samePCD_of_natWeights {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (r₁ : V₁ → V₁ → List V₁) (r₂ : V₂ → V₂ → List V₂)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary})
    (hw₁ : N₁.weight = fun u v ↦ (w₁ u v : ℝ)) (hw₂ : N₂.weight = fun u v ↦ (w₂ u v : ℝ))
    (hr₁ : ∀ {b₁ b₂} (hb₁ : b₁ ∈ N₁.boundary) (hb₂ : b₂ ∈ N₁.boundary) (hne : b₁ ≠ b₂),
      (N₁.route hb₁ hb₂ hne).vertices = r₁ b₁ b₂)
    (hr₂ : ∀ {b₁ b₂} (hb₁ : b₁ ∈ N₂.boundary) (hb₂ : b₂ ∈ N₂.boundary) (hne : b₁ ≠ b₂),
      (N₂.route hb₁ hb₂ hne).vertices = r₂ b₁ b₂)
    (hlen : ∀ b₁ b₂ : {b // b ∈ N₁.boundary}, b₁.1 ≠ b₂.1 →
      natPathLength w₁ (r₁ b₁.1 b₂.1) = natPathLength w₂ (r₂ (eB b₁).1 (eB b₂).1))
    (hsrc : ∀ b b₁ b₂ : {b // b ∈ N₁.boundary}, b.1 ≠ b₁.1 → b.1 ≠ b₂.1 →
      natPathLength w₁ (commonPrefix (r₁ b.1 b₁.1) (r₁ b.1 b₂.1)) =
        natPathLength w₂ (commonPrefix (r₂ (eB b).1 (eB b₁).1) (r₂ (eB b).1 (eB b₂).1)))
    (hrcv : ∀ b₁ b₂ b : {b // b ∈ N₁.boundary}, b₁.1 ≠ b.1 → b₂.1 ≠ b.1 →
      natPathLength w₁ (commonSuffix (r₁ b₁.1 b.1) (r₁ b₂.1 b.1)) =
        natPathLength w₂ (commonSuffix (r₂ (eB b₁).1 (eB b).1) (r₂ (eB b₂).1 (eB b).1))) :
    N₁.SamePCD N₂ eB := by
  rw [NetworkGraph.samePCD_def]
  have hm : ∀ {x y : {b // b ∈ N₁.boundary}}, x.1 ≠ y.1 → (eB x).1 ≠ (eB y).1 :=
    fun hxy heq ↦ hxy (congrArg Subtype.val (eB.injective (Subtype.ext heq)))
  refine ⟨fun b₁ b₂ ↦ ?_, fun b b₁ b₂ ↦ ?_, fun b₁ b₂ b ↦ ?_⟩
  · by_cases h : b₁.1 = b₂.1
    · have h' : b₁ = b₂ := Subtype.ext h; subst h'; simp
    · rw [N₁.routeLength_eq b₁.2 b₂.2 h, N₂.routeLength_eq (eB b₁).2 (eB b₂).2 (hm h),
        hr₁ b₁.2 b₂.2 h, hr₂ (eB b₁).2 (eB b₂).2 (hm h), hw₁, hw₂, pathLength_natCast,
        pathLength_natCast, hlen b₁ b₂ h]
  · by_cases h₁ : b.1 = b₁.1
    · have hb1 : b = b₁ := Subtype.ext h₁; subst hb1; simp [NetworkGraph.pcdSource_def]
    · by_cases h₂ : b.1 = b₂.1
      · have hb2 : b = b₂ := Subtype.ext h₂; subst hb2; simp [NetworkGraph.pcdSource_def]
      · rw [N₁.pcdSource_eq b.2 b₁.2 b₂.2 h₁ h₂,
          N₂.pcdSource_eq (eB b).2 (eB b₁).2 (eB b₂).2 (hm h₁) (hm h₂), hr₁ b.2 b₁.2 h₁,
          hr₁ b.2 b₂.2 h₂, hr₂ (eB b).2 (eB b₁).2 (hm h₁), hr₂ (eB b).2 (eB b₂).2 (hm h₂),
          hw₁, hw₂, pathLength_natCast, pathLength_natCast, hsrc b b₁ b₂ h₁ h₂]
  · by_cases h₁ : b₁.1 = b.1
    · have hb1 : b₁ = b := Subtype.ext h₁; subst hb1; simp [NetworkGraph.pcdReceiver_def]
    · by_cases h₂ : b₂.1 = b.1
      · have hb2 : b₂ = b := Subtype.ext h₂; subst hb2; simp [NetworkGraph.pcdReceiver_def]
      · rw [N₁.pcdReceiver_eq b₁.2 b₂.2 b.2 h₁ h₂,
          N₂.pcdReceiver_eq (eB b₁).2 (eB b₂).2 (eB b).2 (hm h₁) (hm h₂), hr₁ b₁.2 b.2 h₁,
          hr₁ b₂.2 b.2 h₂, hr₂ (eB b₁).2 (eB b).2 (hm h₁), hr₂ (eB b₂).2 (eB b).2 (hm h₂),
          hw₁, hw₂, pathLength_natCast, pathLength_natCast, hrcv b₁ b₂ b h₁ h₂]

/-- Prove `SamePCD` for networks with symmetric routing and natural-number-valued weights,
automatically deriving `pcdReceiver` equality from `pcdSource`. -/
theorem samePCD_of_symm_natWeights {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (w₁ : V₁ → V₁ → ℕ) (w₂ : V₂ → V₂ → ℕ) (r₁ : V₁ → V₁ → List V₁) (r₂ : V₂ → V₂ → List V₂)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary})
    (hsr₁ : N₁.HasSymmetricRouting) (hsw₁ : N₁.HasSymmetricWeights)
    (hsr₂ : N₂.HasSymmetricRouting) (hsw₂ : N₂.HasSymmetricWeights)
    (hw₁ : N₁.weight = fun u v ↦ (w₁ u v : ℝ)) (hw₂ : N₂.weight = fun u v ↦ (w₂ u v : ℝ))
    (hr₁ : ∀ {b₁ b₂} (hb₁ : b₁ ∈ N₁.boundary) (hb₂ : b₂ ∈ N₁.boundary) (hne : b₁ ≠ b₂),
      (N₁.route hb₁ hb₂ hne).vertices = r₁ b₁ b₂)
    (hr₂ : ∀ {b₁ b₂} (hb₁ : b₁ ∈ N₂.boundary) (hb₂ : b₂ ∈ N₂.boundary) (hne : b₁ ≠ b₂),
      (N₂.route hb₁ hb₂ hne).vertices = r₂ b₁ b₂)
    (hlen : ∀ b₁ b₂ : {b // b ∈ N₁.boundary}, b₁.1 ≠ b₂.1 →
      natPathLength w₁ (r₁ b₁.1 b₂.1) = natPathLength w₂ (r₂ (eB b₁).1 (eB b₂).1))
    (hsrc : ∀ b b₁ b₂ : {b // b ∈ N₁.boundary}, b.1 ≠ b₁.1 → b.1 ≠ b₂.1 →
      natPathLength w₁ (commonPrefix (r₁ b.1 b₁.1) (r₁ b.1 b₂.1)) =
        natPathLength w₂ (commonPrefix (r₂ (eB b).1 (eB b₁).1) (r₂ (eB b).1 (eB b₂).1))) :
    N₁.SamePCD N₂ eB := by
  have hm : ∀ {x y : {b // b ∈ N₁.boundary}}, x.1 ≠ y.1 → (eB x).1 ≠ (eB y).1 :=
    fun hxy heq ↦ hxy (congrArg Subtype.val (eB.injective (Subtype.ext heq)))
  exact samePCD_of_natWeights w₁ w₂ r₁ r₂ eB hw₁ hw₂ hr₁ hr₂ hlen hsrc (fun b₁ b₂ b h₁ h₂ ↦ by
    have h1 := hsw₁.pcdReceiver_eq_pcdSource hsr₁ b₁.2 b₂.2 b.2 h₁ h₂
    have h2 := hsw₂.pcdReceiver_eq_pcdSource hsr₂ (eB b₁).2 (eB b₂).2 (eB b).2 (hm h₁) (hm h₂)
    rw [N₁.pcdReceiver_eq b₁.2 b₂.2 b.2 h₁ h₂, N₁.pcdSource_eq b.2 b₁.2 b₂.2 h₁.symm h₂.symm,
      hr₁ b₁.2 b.2 h₁, hr₁ b₂.2 b.2 h₂, hr₁ b.2 b₁.2 h₁.symm, hr₁ b.2 b₂.2 h₂.symm, hw₁,
      pathLength_natCast, pathLength_natCast] at h1
    rw [N₂.pcdReceiver_eq (eB b₁).2 (eB b₂).2 (eB b).2 (hm h₁) (hm h₂),
      N₂.pcdSource_eq (eB b).2 (eB b₁).2 (eB b₂).2 (hm h₁).symm (hm h₂).symm,
      hr₂ (eB b₁).2 (eB b).2 (hm h₁), hr₂ (eB b₂).2 (eB b).2 (hm h₂),
      hr₂ (eB b).2 (eB b₁).2 (hm h₁).symm, hr₂ (eB b).2 (eB b₂).2 (hm h₂).symm, hw₂,
      pathLength_natCast, pathLength_natCast] at h2
    exact Nat.cast_injective
      (h1.trans ((congrArg Nat.cast (hsrc b b₁ b₂ h₁.symm h₂.symm)).trans h2.symm)))

/-- Networks with unequal vertex cardinalities cannot be isomorphic. -/
theorem not_iso_card {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (hne : Fintype.card V₁ ≠ Fintype.card V₂) : ¬ Nonempty (NetworkIso N₁ N₂) :=
  fun ⟨φ⟩ ↦ hne (Fintype.card_congr φ.toEquiv)

/-- Networks with unequal directed arc counts cannot be isomorphic. -/
theorem not_iso_arcCount {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (hne : N₁.graph.arcCount ≠ N₂.graph.arcCount) : ¬ Nonempty (NetworkIso N₁ N₂) :=
  fun ⟨φ⟩ ↦ hne φ.toDigraphIso.arcCount_eq.symm

/-- Under a vertex separation `(S₁, S₂, R₁, R₂)` at `x`, any path from `b` to `b'` through `x`
places `b` on the `1`-side iff it places `b'` on the `1`-side. -/
theorem mem_left_iff_of_route_mem {N : NetworkGraph V} {x : V} {S₁ S₂ R₁ R₂ : Finset V}
    (huS : S₁ ∪ S₂ = N.sourcesOf x) (huR : R₁ ∪ R₂ = N.receiversOf x)
    (h12 : ∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    (h21 : ∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    {b b' : V} (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b')
    (hx : x ∈ (N.route hb hb' hne).vertices) : b ∈ S₁ ↔ b' ∈ R₁ := by
  have hbS : b ∈ S₁ ∪ S₂ := huS ▸ NetworkGraph.mem_sourcesOf_iff.2 ⟨hb, b', hb', hne, hx⟩
  have hb'R : b' ∈ R₁ ∪ R₂ := huR ▸ NetworkGraph.mem_receiversOf_iff.2 ⟨b, hb, hb', hne, hx⟩
  exact ⟨fun h1 ↦ (Finset.mem_union.1 hb'R).elim id fun h' ↦ (h12 b h1 b' h' hb hb' hne hx).elim,
    fun h1 ↦ (Finset.mem_union.1 hbS).elim id fun h ↦ (h21 b h b' h1 hb hb' hne hx).elim⟩

/-- Under a symmetric separation `(S₁, S₂)` at `x`, any route from `b₁` to `b₂` through `x` places
`b₁` and `b₂` on the same side of the partition. -/
theorem symm_same_side {N : NetworkGraph V} {x : V} {S₁ S₂ : Finset V}
    (hsym : N.HasSymmetricRouting) (hu : S₁ ∪ S₂ = N.sourcesOf x)
    (hc : ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂, ∀ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
      x ∉ (N.route hb₁ hb₂ hne).vertices)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
    (hx : x ∈ (N.route hb₁ hb₂ hne).vertices) : b₁ ∈ S₁ ↔ b₂ ∈ S₁ := by
  have h1S : b₁ ∈ S₁ ∪ S₂ := hu ▸ NetworkGraph.mem_sourcesOf_iff.2 ⟨hb₁, b₂, hb₂, hne, hx⟩
  have h2S : b₂ ∈ S₁ ∪ S₂ := hu ▸ NetworkGraph.mem_sourcesOf_iff.2
    ⟨hb₂, b₁, hb₁, hne.symm, hsym.2 hb₁ hb₂ hne ▸ List.mem_reverse.2 hx⟩
  exact ⟨fun h1 ↦ (Finset.mem_union.1 h2S).elim id fun h2 ↦ (hc b₁ h1 b₂ h2 hb₁ hb₂ hne hx).elim,
    fun h2 ↦ (Finset.mem_union.1 h1S).elim id fun h1 ↦
      (hc b₂ h2 b₁ h1 hb₂ hb₁ hne.symm (hsym.2 hb₁ hb₂ hne ▸ List.mem_reverse.2 hx)).elim⟩

/-- Certify `¬ N.IsSymmSeparable x` by showing every valid partition forces every `b ∈ sourcesOf x`
onto the same side as a base source `b₀`. -/
theorem not_isSymmSeparable_of_base {N : NetworkGraph V} {x b₀ : V}
    (hreach : ∀ S₁ S₂ : Finset V, Disjoint S₁ S₂ → S₁ ∪ S₂ = N.sourcesOf x →
      (∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂, ∀ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
        x ∉ (N.route hb₁ hb₂ hne).vertices) →
      ∀ b ∈ N.sourcesOf x, b ∈ S₁ ↔ b₀ ∈ S₁) : ¬ N.IsSymmSeparable x := by
  rw [NetworkGraph.isSymmSeparable_def]
  rintro ⟨_, S₁, S₂, ⟨a, ha⟩, ⟨c, hcS⟩, hd, hu, hc⟩; have hiff := hreach S₁ S₂ hd hu hc
  by_cases h0 : b₀ ∈ S₁
  · exact Finset.disjoint_left.1 hd ((hiff c (hu ▸ Finset.mem_union_right _ hcS)).2 h0) hcS
  · exact h0 ((hiff a (hu ▸ Finset.mem_union_left _ ha)).1 ha)

/-- Certify `¬ N.IsSeparable x` by showing every valid separation partition forces every
`b ∈ sourcesOf x` onto the same side as a base source `b₀`. -/
theorem not_isSeparable_of_base {N : NetworkGraph V} {x b₀ : V}
    (hreach : ∀ S₁ S₂ R₁ R₂ : Finset V,
      Disjoint S₁ S₂ → Disjoint R₁ R₂ → S₁ ∪ S₂ = N.sourcesOf x → R₁ ∪ R₂ = N.receiversOf x →
      (∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
        x ∉ (N.route hb hb' hne).vertices) →
      (∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
        x ∉ (N.route hb hb' hne).vertices) →
      ∀ b ∈ N.sourcesOf x, b ∈ S₁ ↔ b₀ ∈ S₁) : ¬ N.IsSeparable x := by
  rw [NetworkGraph.isSeparable_def]
  rintro ⟨_, S₁, S₂, R₁, R₂, ⟨a, ha⟩, ⟨c, hcS⟩, _, _, hdS, hdR, huS, huR, h12, h21⟩
  have hiff := hreach S₁ S₂ R₁ R₂ hdS hdR huS huR h12 h21
  by_cases h0 : b₀ ∈ S₁
  · exact Finset.disjoint_left.1 hdS ((hiff c (huS ▸ Finset.mem_union_right _ hcS)).2 h0) hcS
  · exact h0 ((hiff a (huS ▸ Finset.mem_union_left _ ha)).1 ha)

/-- Refute `N.IsAllPairsTreeConsistent` by exhibiting two routes visiting `x` and `y` whose
intermediate sublists fail to match forward or in reverse. -/
theorem not_allPairs_of_pair {N : NetworkGraph V}
    {b₁ b₁' b₂ b₂' : V} (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁')
    (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂')
    {p₁ m₁ s₁ : List V} {x y : V}
    (hl₁ : (N.route hb₁ hb₁' hne₁).vertices = p₁ ++ x :: m₁ ++ y :: s₁)
    (hx₂ : x ∈ (N.route hb₂ hb₂' hne₂).vertices) (hy₂ : y ∈ (N.route hb₂ hb₂' hne₂).vertices)
    (hfwd : ∀ p₂ s₂ : List V, (N.route hb₂ hb₂' hne₂).vertices ≠ p₂ ++ x :: m₁ ++ y :: s₂)
    (hrev : ∀ p₂ s₂ : List V,
      (N.route hb₂ hb₂' hne₂).vertices ≠ p₂ ++ y :: m₁.reverse ++ x :: s₂) :
    ¬ N.IsAllPairsTreeConsistent := by
  rw [NetworkGraph.isAllPairsTreeConsistent_def]; intro hall
  have hpic := hall hb₁ hb₁' hne₁ hb₂ hb₂' hne₂; rw [pathsIntersectConnected_def] at hpic
  rcases hpic p₁ m₁ s₁ x y hl₁ hx₂ hy₂ with ⟨p₂, s₂, h⟩ | ⟨p₂, s₂, h⟩
  · exact hfwd p₂ s₂ h
  · exact hrev p₂ s₂ h

/-- Any symmetric-routing network without unused edges or internal vertices is symmetric-compliant.
-/
private theorem isSymmCompliant_of_noInternal {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) (hno : N.NoUnusedEdges)
    (hnoI : ∀ x : V, x ∉ N.internalVertices) : N.IsSymmCompliant :=
  ⟨hsym, hno, fun x hx ↦ (hnoI x hx).elim, fun x hx ↦ (hnoI x hx).elim⟩

private theorem isCompliant_of_noInternal {N : NetworkGraph V} (hno : N.NoUnusedEdges)
    (hnoI : ∀ x : V, x ∉ N.internalVertices) : N.IsCompliant :=
  ⟨hno, fun x hx ↦ (hnoI x hx).elim, fun x hx ↦ (hnoI x hx).elim, fun x hx ↦ (hnoI x hx).elim⟩

end FiniteConstruction

/-! ### Example 1: Necessity of `NoUnusedEdges` (Figure 8) -/
section Example1

/-- Boundary `{0, 1, 2}` on `Fin 4` for the unused-edge example. -/
def unusedEdgeBoundary : Finset (Fin 4) := {0, 1, 2}
/-- Star adjacency on `Fin 4` with internal hub `3`. -/
def unusedEdgeAdjA (u v : Fin 4) : Prop := (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)
/-- Decidability of `unusedEdgeAdjA`. -/
instance : DecidableRel unusedEdgeAdjA := fun u v ↦ by unfold unusedEdgeAdjA; infer_instance
/-- Star adjacency augmented with the unused symmetric edge `{0, 2}`. -/
def unusedEdgeAdjB (u v : Fin 4) : Prop := unusedEdgeAdjA u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
/-- Decidability of `unusedEdgeAdjB`. -/
instance : DecidableRel unusedEdgeAdjB := fun u v ↦ by unfold unusedEdgeAdjB; infer_instance
/-- Star route table `[b₁, 3, b₂]` on `Fin 4`. -/
def unusedEdgeRoute (b₁ b₂ : Fin 4) : List (Fin 4) := [b₁, 3, b₂]

private theorem ex1_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 4},
    b₁ ∈ unusedEdgeBoundary → b₁' ∈ unusedEdgeBoundary → b₁ ≠ b₁' →
    b₂ ∈ unusedEdgeBoundary → b₂' ∈ unusedEdgeBoundary → b₂ ≠ b₂' →
    PathsIntersectConnected (unusedEdgeRoute b₁ b₁') (unusedEdgeRoute b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct
    (fun v : Fin 4 ↦ if v = 3 then none else some 3) (fun v : Fin 4 ↦ if v = 3 then 0 else 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Compliant star network on `Fin 4` (`V^B = {0, 1, 2}`, internal hub `3`), modeling
Figure 8(a). -/
def unusedEdgeNetworkA : NetworkGraph (Fin 4) :=
  mkFiniteNetwork ⟨unusedEdgeAdjA⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) unusedEdgeBoundary unusedEdgeRoute
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex1_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex1_allPairs hb₁ hb h₁ hb₂ hb h₂)

/-- Star network augmented with the unused symmetric edge `{0, 2}`, modeling
Figure 8(b). -/
def unusedEdgeNetworkB : NetworkGraph (Fin 4) :=
  mkFiniteNetwork ⟨unusedEdgeAdjB⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) unusedEdgeBoundary unusedEdgeRoute
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex1_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex1_allPairs hb₁ hb h₁ hb₂ hb h₂)

private theorem ex1A_route {b₁ b₂ : Fin 4} (hb₁ : b₁ ∈ unusedEdgeNetworkA.boundary)
    (hb₂ : b₂ ∈ unusedEdgeNetworkA.boundary) (hne : b₁ ≠ b₂) :
    (unusedEdgeNetworkA.route hb₁ hb₂ hne).vertices = unusedEdgeRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne
private theorem ex1B_route {b₁ b₂ : Fin 4} (hb₁ : b₁ ∈ unusedEdgeNetworkB.boundary)
    (hb₂ : b₂ ∈ unusedEdgeNetworkB.boundary) (hne : b₁ ≠ b₂) :
    (unusedEdgeNetworkB.route hb₁ hb₂ hne).vertices = unusedEdgeRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `unusedEdgeNetworkA` satisfies all-pairs tree consistency. -/
theorem unusedEdgeNetworkA_isAllPairsTreeConsistent :
    unusedEdgeNetworkA.IsAllPairsTreeConsistent := fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
  rw [ex1A_route, ex1A_route]; exact ex1_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `unusedEdgeNetworkB` satisfies all-pairs tree consistency. -/
theorem unusedEdgeNetworkB_isAllPairsTreeConsistent :
    unusedEdgeNetworkB.IsAllPairsTreeConsistent := fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
  rw [ex1B_route, ex1B_route]; exact ex1_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `unusedEdgeNetworkA` has symmetric routing. -/
theorem unusedEdgeNetworkA_hasSymmetricRouting : unusedEdgeNetworkA.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide :
      ∀ ⦃u v : Fin 4⦄, unusedEdgeAdjA u v → unusedEdgeAdjA v u),
    fun hb₁ hb₂ hne ↦ by rw [ex1A_route, ex1A_route]; rfl⟩
/-- `unusedEdgeNetworkB` has symmetric routing. -/
theorem unusedEdgeNetworkB_hasSymmetricRouting : unusedEdgeNetworkB.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide :
      ∀ ⦃u v : Fin 4⦄, unusedEdgeAdjB u v → unusedEdgeAdjB v u),
    fun hb₁ hb₂ hne ↦ by rw [ex1B_route, ex1B_route]; rfl⟩
/-- `unusedEdgeNetworkA` has symmetric edge weights. -/
theorem unusedEdgeNetworkA_hasSymmetricWeights : unusedEdgeNetworkA.HasSymmetricWeights :=
  fun _ _ _ ↦ rfl
/-- `unusedEdgeNetworkB` has symmetric edge weights. -/
theorem unusedEdgeNetworkB_hasSymmetricWeights : unusedEdgeNetworkB.HasSymmetricWeights :=
  fun _ _ _ ↦ rfl

/-- `unusedEdgeNetworkA` is compliant in the general (non-symmetric) sense. -/
theorem unusedEdgeNetworkA_isCompliant : unusedEdgeNetworkA.IsCompliant := by
  rw [NetworkGraph.isCompliant_def]
  have hno : unusedEdgeNetworkA.NoUnusedEdges := noUnusedEdges_of_routes ex1A_route
    (fun u v (huv : unusedEdgeAdjA u v) ↦ by revert u v huv; decide)
  have hiso : unusedEdgeNetworkA.HasNoIsolatedInternal := fun x hx ↦ by
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx3 : x = 3 := by revert x hx; decide
    subst hx3; exact Or.inr ⟨0, Or.inl ⟨rfl, by decide⟩⟩
  have hnt : ∀ x ∈ unusedEdgeNetworkA.internalVertices,
      ¬ unusedEdgeNetworkA.IsTrivialInternal x := fun x hx ⟨_, hin, _⟩ ↦ by
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx3 : x = 3 := (by decide : ∀ y : Fin 4, y ∉ unusedEdgeBoundary → y = 3) x hx
    subst hx3
    have h3 : unusedEdgeNetworkA.graph.inDegree 3 = 3 := by
      change (⟨unusedEdgeAdjA⟩ : Digraph (Fin 4)).inDegree 3 = 3
      rw [Digraph.inDegree_eq_card_filter]; decide
    omega
  have hns : ∀ x ∈ unusedEdgeNetworkA.internalVertices, ¬ unusedEdgeNetworkA.IsSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx3 : x = 3 := by revert x hx; decide
    subst hx3
    refine not_isSeparable_of_base (b₀ := 0) fun S₁ S₂ R₁ R₂ _ _ huS huR h12 h21 b hb ↦ ?_
    have edge : ∀ {u v : Fin 4} (hu : u ∈ unusedEdgeNetworkA.boundary)
        (hv : v ∈ unusedEdgeNetworkA.boundary), u ≠ v → (u ∈ S₁ ↔ v ∈ R₁) := fun hu hv huv ↦
      mem_left_iff_of_route_mem huS huR h12 h21 hu hv huv
        (by rw [ex1A_route]; simp [unusedEdgeRoute])
    have e01 := edge (u := 0) (v := 1) (by decide) (by decide) (by decide)
    have e02 := edge (u := 0) (v := 2) (by decide) (by decide) (by decide)
    have e12 := edge (u := 1) (v := 2) (by decide) (by decide) (by decide)
    have e21 := edge (u := 2) (v := 1) (by decide) (by decide) (by decide)
    rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, _⟩ := hb
    fin_cases b
    · rfl
    · exact e12.trans e02.symm
    · exact e21.trans e01.symm
    · exact ((by decide : (3 : Fin 4) ∉ unusedEdgeBoundary) hbB).elim
  exact ⟨hno, hiso, hnt, hns⟩

/-- `unusedEdgeNetworkA` is compliant in the symmetric-routing sense. -/
theorem unusedEdgeNetworkA_isSymmCompliant : unusedEdgeNetworkA.IsSymmCompliant := by
  have hc := unusedEdgeNetworkA_isCompliant; rw [NetworkGraph.isCompliant_def] at hc
  refine ⟨unusedEdgeNetworkA_hasSymmetricRouting, hc.1, fun x hx ↦ ?_, fun x hx hs ↦
    hc.2.2.2 x hx (unusedEdgeNetworkA_hasSymmetricRouting.isSeparable_of_isSymmSeparable hs)⟩
  rw [unusedEdgeNetworkA_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
  rw [NetworkGraph.mem_internalVertices_iff] at hx
  have hx3 : x = 3 := by revert x hx; decide
  subst hx3
  have h3 : unusedEdgeNetworkA.graph.outDegree 3 = 3 := by
    change (⟨unusedEdgeAdjA⟩ : Digraph (Fin 4)).outDegree 3 = 3
    rw [Digraph.outDegree_eq_card_filter]; decide
  omega

/-- The extra arc `(0, 2)` in `unusedEdgeNetworkB` is unused. -/
theorem unusedEdgeNetworkB_not_noUnusedEdges : ¬ unusedEdgeNetworkB.NoUnusedEdges := by
  intro hno; obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := hno 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rw [ex1B_route] at he; revert b₁ b₂ hb₁ hb₂ hne he; decide

/-- `unusedEdgeNetworkA` and `unusedEdgeNetworkB` have identical Path Correlation Data. -/
theorem unusedEdgeNetwork_samePCD :
    unusedEdgeNetworkA.SamePCD unusedEdgeNetworkB (Equiv.refl _) :=
  samePCD_of_symm_natWeights (N₁ := unusedEdgeNetworkA) (N₂ := unusedEdgeNetworkB)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) unusedEdgeRoute unusedEdgeRoute (Equiv.refl _)
    unusedEdgeNetworkA_hasSymmetricRouting unusedEdgeNetworkA_hasSymmetricWeights
    unusedEdgeNetworkB_hasSymmetricRouting unusedEdgeNetworkB_hasSymmetricWeights
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    ex1A_route ex1B_route (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

/-- `unusedEdgeNetworkA` and `unusedEdgeNetworkB` are not isomorphic (`6 ≠ 8` arcs). -/
theorem unusedEdgeNetwork_not_iso :
    ¬ Nonempty (NetworkIso unusedEdgeNetworkA unusedEdgeNetworkB) := by
  apply not_iso_arcCount
  have hA : (⟨unusedEdgeAdjA⟩ : Digraph (Fin 4)).arcCount = 6 := by
    rw [Digraph.arcCount_eq_card_filter]; decide
  have hB : (⟨unusedEdgeAdjB⟩ : Digraph (Fin 4)).arcCount = 8 := by
    rw [Digraph.arcCount_eq_card_filter]; decide
  change (⟨unusedEdgeAdjA⟩ : Digraph (Fin 4)).arcCount ≠
    (⟨unusedEdgeAdjB⟩ : Digraph (Fin 4)).arcCount; omega

end Example1

/-! ### Example 2: Necessity of no trivial internal vertices (Example 2, Figure 9) -/
section Example2

/-- Boundary `{0, 1}` in `Fin 3`. -/
def trivialVertexBoundaryA : Finset (Fin 3) := {0, 1}
/-- Boundary `{0, 1}` in `Fin 2`. -/
def trivialVertexBoundaryB : Finset (Fin 2) := {0, 1}
/-- Adjacency of the bidirected 2-path `0 - 2 - 1` on `Fin 3`. -/
def trivialVertexAdjA (u v : Fin 3) : Prop := (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)
/-- Decidability of `trivialVertexAdjA`. -/
instance : DecidableRel trivialVertexAdjA := fun u v ↦ by unfold trivialVertexAdjA; infer_instance
/-- Adjacency of the complete loopless digraph on `Fin 2`. -/
def trivialVertexAdjB (u v : Fin 2) : Prop := u ≠ v
/-- Decidability of `trivialVertexAdjB`. -/
instance : DecidableRel trivialVertexAdjB := fun u v ↦ by unfold trivialVertexAdjB; infer_instance
/-- Route table `[b₁, 2, b₂]` on `Fin 3`. -/
def trivialVertexRouteA (b₁ b₂ : Fin 3) : List (Fin 3) := [b₁, 2, b₂]
/-- Direct route table `[b₁, b₂]` on `Fin 2`. -/
def trivialVertexRouteB (b₁ b₂ : Fin 2) : List (Fin 2) := [b₁, b₂]

private theorem ex2A_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 3},
    b₁ ∈ trivialVertexBoundaryA → b₁' ∈ trivialVertexBoundaryA → b₁ ≠ b₁' →
    b₂ ∈ trivialVertexBoundaryA → b₂' ∈ trivialVertexBoundaryA → b₂ ≠ b₂' →
    PathsIntersectConnected (trivialVertexRouteA b₁ b₁') (trivialVertexRouteA b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct
    (fun v : Fin 3 ↦ if v = 2 then none else some 2) (fun v : Fin 3 ↦ if v = 2 then 0 else 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ex2B_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 2},
    b₁ ∈ trivialVertexBoundaryB → b₁' ∈ trivialVertexBoundaryB → b₁ ≠ b₁' →
    b₂ ∈ trivialVertexBoundaryB → b₂' ∈ trivialVertexBoundaryB → b₂ ≠ b₂' →
    PathsIntersectConnected (trivialVertexRouteB b₁ b₁') (trivialVertexRouteB b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct (fun _ ↦ none) (fun _ ↦ 0)
    (fun h ↦ nomatch h) (by decide) (by decide) (by decide) (fun _ _ _ ↦ Or.inl rfl)

/-- Symmetric-routing network on `Fin 3` (`V^B = {0, 1}`, internal vertex `2` of undirected
degree `2`) with unit edge weights, modeling Figure 9(a). -/
def trivialVertexNetworkA : NetworkGraph (Fin 3) :=
  mkFiniteNetwork ⟨trivialVertexAdjA⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) trivialVertexBoundaryA trivialVertexRouteA
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex2A_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex2A_allPairs hb₁ hb h₁ hb₂ hb h₂)

/-- Compliant network on `Fin 2` (`V^B = {0, 1}`, no internal vertices) with direct edges of
weight `2`, modeling Figure 9(b). -/
def trivialVertexNetworkB : NetworkGraph (Fin 2) :=
  mkFiniteNetwork ⟨trivialVertexAdjB⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (2 : ℝ)) (fun _ _ _ ↦ by norm_num) trivialVertexBoundaryB trivialVertexRouteB
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex2B_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex2B_allPairs hb₁ hb h₁ hb₂ hb h₂)

/-- Canonical boundary bijection `{0, 1} ⊂ Fin 3 ≃ {0, 1} ⊂ Fin 2`. -/
def trivialVertexBoundaryEquiv :
    {b // b ∈ trivialVertexNetworkA.boundary} ≃ {b // b ∈ trivialVertexNetworkB.boundary} :=
  finPrefixEquiv (k := 2) (by decide) (by decide)
    (by intro x; change x ∈ trivialVertexBoundaryA ↔ x.1 < 2; revert x; decide)
    (by intro x; change x ∈ trivialVertexBoundaryB ↔ x.1 < 2; revert x; decide)

private theorem ex2A_route {b₁ b₂ : Fin 3} (hb₁ : b₁ ∈ trivialVertexNetworkA.boundary)
    (hb₂ : b₂ ∈ trivialVertexNetworkA.boundary) (hne : b₁ ≠ b₂) :
    (trivialVertexNetworkA.route hb₁ hb₂ hne).vertices = trivialVertexRouteA b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne
private theorem ex2B_route {b₁ b₂ : Fin 2} (hb₁ : b₁ ∈ trivialVertexNetworkB.boundary)
    (hb₂ : b₂ ∈ trivialVertexNetworkB.boundary) (hne : b₁ ≠ b₂) :
    (trivialVertexNetworkB.route hb₁ hb₂ hne).vertices = trivialVertexRouteB b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `trivialVertexNetworkA` satisfies all-pairs tree consistency. -/
theorem trivialVertexNetworkA_isAllPairsTreeConsistent :
    trivialVertexNetworkA.IsAllPairsTreeConsistent := fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
  rw [ex2A_route, ex2A_route]; exact ex2A_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `trivialVertexNetworkB` satisfies all-pairs tree consistency. -/
theorem trivialVertexNetworkB_isAllPairsTreeConsistent :
    trivialVertexNetworkB.IsAllPairsTreeConsistent := fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
  rw [ex2B_route, ex2B_route]; exact ex2B_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `trivialVertexNetworkA` has symmetric routing. -/
theorem trivialVertexNetworkA_hasSymmetricRouting : trivialVertexNetworkA.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide :
      ∀ ⦃u v : Fin 3⦄, trivialVertexAdjA u v → trivialVertexAdjA v u),
    fun hb₁ hb₂ hne ↦ by rw [ex2A_route, ex2A_route]; rfl⟩
/-- `trivialVertexNetworkB` has symmetric routing. -/
theorem trivialVertexNetworkB_hasSymmetricRouting : trivialVertexNetworkB.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide :
      ∀ ⦃u v : Fin 2⦄, trivialVertexAdjB u v → trivialVertexAdjB v u),
    fun hb₁ hb₂ hne ↦ by rw [ex2B_route, ex2B_route]; rfl⟩
/-- `trivialVertexNetworkA` has symmetric weights. -/
theorem trivialVertexNetworkA_hasSymmetricWeights : trivialVertexNetworkA.HasSymmetricWeights :=
  fun _ _ _ ↦ rfl
/-- `trivialVertexNetworkB` has symmetric weights. -/
theorem trivialVertexNetworkB_hasSymmetricWeights : trivialVertexNetworkB.HasSymmetricWeights :=
  fun _ _ _ ↦ rfl
/-- `trivialVertexNetworkA` has no unused edges. -/
theorem trivialVertexNetworkA_noUnusedEdges : trivialVertexNetworkA.NoUnusedEdges :=
  noUnusedEdges_of_routes ex2A_route
    (fun u v (huv : trivialVertexAdjA u v) ↦ by revert u v huv; decide)

/-- Internal vertex `2` in `trivialVertexNetworkA` is symmetric-trivial (`outDegree = 2`). -/
theorem trivialVertexNetworkA_isSymmTrivialInternal :
    trivialVertexNetworkA.IsSymmTrivialInternal 2 := by
  have hx : (2 : Fin 3) ∈ trivialVertexNetworkA.internalVertices := by
    rw [NetworkGraph.mem_internalVertices_iff]; decide
  rw [trivialVertexNetworkA_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
  have hdeg : trivialVertexNetworkA.graph.outDegree 2 = 2 := by
    change (⟨trivialVertexAdjA⟩ : Digraph (Fin 3)).outDegree 2 = 2
    rw [Digraph.outDegree_eq_card_filter]; decide
  omega

/-- `trivialVertexNetworkB` is compliant in the general sense. -/
theorem trivialVertexNetworkB_isCompliant : trivialVertexNetworkB.IsCompliant :=
  isCompliant_of_noInternal (noUnusedEdges_of_routes ex2B_route
      (fun u v (huv : trivialVertexAdjB u v) ↦ by revert u v huv; decide))
    (fun x hx ↦ by rw [NetworkGraph.mem_internalVertices_iff] at hx; revert x hx; decide)
/-- `trivialVertexNetworkB` is compliant in the symmetric-routing sense. -/
theorem trivialVertexNetworkB_isSymmCompliant : trivialVertexNetworkB.IsSymmCompliant :=
  isSymmCompliant_of_noInternal trivialVertexNetworkB_hasSymmetricRouting
    (noUnusedEdges_of_routes ex2B_route
      (fun u v (huv : trivialVertexAdjB u v) ↦ by revert u v huv; decide))
    (fun x hx ↦ by rw [NetworkGraph.mem_internalVertices_iff] at hx; revert x hx; decide)

/-- `trivialVertexNetworkA` and `trivialVertexNetworkB` have identical Path Correlation Data. -/
theorem trivialVertexNetwork_samePCD :
    trivialVertexNetworkA.SamePCD trivialVertexNetworkB trivialVertexBoundaryEquiv :=
  samePCD_of_symm_natWeights (fun _ _ ↦ 1) (fun _ _ ↦ 2) trivialVertexRouteA trivialVertexRouteB
    trivialVertexBoundaryEquiv trivialVertexNetworkA_hasSymmetricRouting
    trivialVertexNetworkA_hasSymmetricWeights trivialVertexNetworkB_hasSymmetricRouting
    trivialVertexNetworkB_hasSymmetricWeights
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    (funext fun _ ↦ funext fun _ ↦ by change (2 : ℝ) = ((2 : ℕ) : ℝ); norm_num)
    ex2A_route ex2B_route
    (fun b₁ b₂ hne ↦ by fin_cases b₁ <;> fin_cases b₂ <;> first | exact (hne rfl).elim | rfl)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      fin_cases b <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | rfl)

/-- `trivialVertexNetworkA` and `trivialVertexNetworkB` are not isomorphic (`3 ≠ 2`). -/
theorem trivialVertexNetwork_not_iso :
    ¬ Nonempty (NetworkIso trivialVertexNetworkA trivialVertexNetworkB) := not_iso_card (by decide)

/-- Directed adjacency on `Fin 3` giving internal vertex `2` exact in-degree `1` and
out-degree `1`. -/
def directedTrivialAdj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
/-- Decidability of `directedTrivialAdj`. -/
instance : DecidableRel directedTrivialAdj := fun u v ↦ by unfold directedTrivialAdj; infer_instance
/-- Directed route table on `Fin 3`: `0 → 2 → 1` and `1 → 0`. -/
def directedTrivialRoute (b₁ b₂ : Fin 3) : List (Fin 3) :=
  if b₁ = 0 ∧ b₂ = 1 then [0, 2, 1] else [b₁, b₂]
/-- Directed weights on `Fin 3`: `1` on `(0, 2)` and `(2, 1)`, `2` on `(1, 0)`. -/
def directedTrivialWeight (u v : Fin 3) : ℕ := if u = 1 ∧ v = 0 then 2 else 1

/-- Directed network on `Fin 3` (`V^B = {0, 1}`, internal vertex `2` with
`inDegree = outDegree = 1`), witnessing necessity of excluding `IsTrivialInternal`. -/
def directedTrivialNetworkA : NetworkGraph (Fin 3) :=
  mkFiniteNetwork ⟨directedTrivialAdj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun u v ↦ (directedTrivialWeight u v : ℝ))
    (fun u v _ ↦ by have h : 0 < directedTrivialWeight u v := by revert u v; decide
                    exact_mod_cast h)
    trivialVertexBoundaryA directedTrivialRoute
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
        have h : b₁ = b₂ := by revert b b₁ b₂ hb hb₁ hb₂ h₁ h₂; decide
        subst h; exact PathsIntersectConnected.refl _)
    (by intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
        have h : b₁ = b₂ := by revert b b₁ b₂ hb hb₁ hb₂ h₁ h₂; decide
        subst h; exact PathsIntersectConnected.refl _)

/-- Internal vertex `2` in `directedTrivialNetworkA` satisfies `IsTrivialInternal`. -/
theorem directedTrivialNetworkA_isTrivialInternal :
    directedTrivialNetworkA.IsTrivialInternal 2 := by
  rw [NetworkGraph.isTrivialInternal_def]
  refine ⟨by rw [NetworkGraph.mem_internalVertices_iff]; decide, ?_, ?_⟩
  · change (⟨directedTrivialAdj⟩ : Digraph (Fin 3)).inDegree 2 = 1
    rw [Digraph.inDegree_eq_card_filter]; decide
  · change (⟨directedTrivialAdj⟩ : Digraph (Fin 3)).outDegree 2 = 1
    rw [Digraph.outDegree_eq_card_filter]; decide

/-- `directedTrivialNetworkA` has the same PCD as `trivialVertexNetworkB`. -/
theorem directedTrivialNetwork_samePCD :
    directedTrivialNetworkA.SamePCD trivialVertexNetworkB trivialVertexBoundaryEquiv :=
  samePCD_of_natWeights (N₁ := directedTrivialNetworkA) (N₂ := trivialVertexNetworkB)
    directedTrivialWeight (fun _ _ ↦ 2) directedTrivialRoute trivialVertexRouteB
    trivialVertexBoundaryEquiv rfl
    (funext fun _ ↦ funext fun _ ↦ by change (2 : ℝ) = ((2 : ℕ) : ℝ); norm_num)
    (fun hb₁ hb₂ hne ↦ mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne)
    ex2B_route
    (fun b₁ b₂ hne ↦ by fin_cases b₁ <;> fin_cases b₂ <;> first | exact (hne rfl).elim | rfl)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      fin_cases b <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | rfl)
    (fun b₁ b₂ b h₁ h₂ ↦ by
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b <;>
        first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | rfl)

end Example2

/-! ### Example 3: Necessity of no separable internal vertices (Figure 10) -/
section Example3

/-- Boundary `{0, 1, 2, 3}` in `Fin 5`. -/
def separableVertexBoundaryA : Finset (Fin 5) := {0, 1, 2, 3}
/-- Boundary `{0, 1, 2, 3}` in `Fin 4`. -/
def separableVertexBoundaryB : Finset (Fin 4) := {0, 1, 2, 3}
/-- Route table on `Fin 5`: `{0, 1}` and `{2, 3}` traverse `4`; cross pairs are direct. -/
def separableVertexRouteA (b₁ b₂ : Fin 5) : List (Fin 5) :=
  if (b₁ = 0 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 0) ∨ (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2) then
    [b₁, 4, b₂]
  else [b₁, b₂]
/-- Adjacency of `separableVertexNetworkA` on `Fin 5`. -/
def separableVertexAdjA (u v : Fin 5) : Prop :=
  (u = 4 ∧ v ≠ 4) ∨ (v = 4 ∧ u ≠ 4) ∨ (u ≠ 4 ∧ v ≠ 4 ∧ u ≠ v ∧
    ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))
/-- Decidability of `separableVertexAdjA`. -/
instance : DecidableRel separableVertexAdjA :=
  fun u v ↦ by unfold separableVertexAdjA; infer_instance
/-- Adjacency of the complete loopless digraph on `Fin 4`. -/
def separableVertexAdjB (u v : Fin 4) : Prop := u ≠ v
/-- Decidability of `separableVertexAdjB`. -/
instance : DecidableRel separableVertexAdjB :=
  fun u v ↦ by unfold separableVertexAdjB; infer_instance
/-- Weights on `Fin 4`: `2` on `{0, 1}` and `{2, 3}`, `1` elsewhere. -/
def separableVertexWeightB (u v : Fin 4) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 2 else 1
/-- Direct route table `[b₁, b₂]` on `Fin 4`. -/
def separableVertexRouteB (b₁ b₂ : Fin 4) : List (Fin 4) := [b₁, b₂]

private theorem ex3A_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 5},
    b₁ ∈ separableVertexBoundaryA → b₁' ∈ separableVertexBoundaryA → b₁ ≠ b₁' →
    b₂ ∈ separableVertexBoundaryA → b₂' ∈ separableVertexBoundaryA → b₂ ≠ b₂' →
    PathsIntersectConnected (separableVertexRouteA b₁ b₁') (separableVertexRouteA b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct
    (fun v : Fin 5 ↦ if v = 4 then none else some 4) (fun v : Fin 5 ↦ if v = 4 then 0 else 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ex3B_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 4},
    b₁ ∈ separableVertexBoundaryB → b₁' ∈ separableVertexBoundaryB → b₁ ≠ b₁' →
    b₂ ∈ separableVertexBoundaryB → b₂' ∈ separableVertexBoundaryB → b₂ ≠ b₂' →
    PathsIntersectConnected (separableVertexRouteB b₁ b₁') (separableVertexRouteB b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct (fun _ ↦ none) (fun _ ↦ 0)
    (fun h ↦ nomatch h) (by decide) (by decide) (by decide) (fun _ _ _ ↦ Or.inl rfl)

/-- Network on `Fin 5` (`V^B = {0, 1, 2, 3}`, separable internal vertex `4`), modeling
Figure 10(a). -/
def separableVertexNetworkA : NetworkGraph (Fin 5) :=
  mkFiniteNetwork ⟨separableVertexAdjA⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) separableVertexBoundaryA separableVertexRouteA
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex3A_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex3A_allPairs hb₁ hb h₁ hb₂ hb h₂)

/-- Minimal compliant network on `Fin 4` (`V^B = {0, 1, 2, 3}`), modeling
Figure 10(c). -/
def separableVertexNetworkB : NetworkGraph (Fin 4) :=
  mkFiniteNetwork ⟨separableVertexAdjB⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun u v ↦ (separableVertexWeightB u v : ℝ))
    (fun u v _ ↦ by have h : 0 < separableVertexWeightB u v := by revert u v; decide
                    exact_mod_cast h)
    separableVertexBoundaryB separableVertexRouteB
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex3B_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact ex3B_allPairs hb₁ hb h₁ hb₂ hb h₂)

/-- Canonical boundary bijection `{0, 1, 2, 3} ⊂ Fin 5 ≃ {0, 1, 2, 3} ⊂ Fin 4`. -/
def separableVertexBoundaryEquiv :
    {b // b ∈ separableVertexNetworkA.boundary} ≃ {b // b ∈ separableVertexNetworkB.boundary} :=
  finPrefixEquiv (k := 4) (by decide) (by decide)
    (by intro x; change x ∈ separableVertexBoundaryA ↔ x.1 < 4; revert x; decide)
    (by intro x; change x ∈ separableVertexBoundaryB ↔ x.1 < 4; revert x; decide)

private theorem ex3A_route {b₁ b₂ : Fin 5} (hb₁ : b₁ ∈ separableVertexNetworkA.boundary)
    (hb₂ : b₂ ∈ separableVertexNetworkA.boundary) (hne : b₁ ≠ b₂) :
    (separableVertexNetworkA.route hb₁ hb₂ hne).vertices = separableVertexRouteA b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne
private theorem ex3B_route {b₁ b₂ : Fin 4} (hb₁ : b₁ ∈ separableVertexNetworkB.boundary)
    (hb₂ : b₂ ∈ separableVertexNetworkB.boundary) (hne : b₁ ≠ b₂) :
    (separableVertexNetworkB.route hb₁ hb₂ hne).vertices = separableVertexRouteB b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `separableVertexNetworkA` satisfies all-pairs tree consistency. -/
theorem separableVertexNetworkA_isAllPairsTreeConsistent :
    separableVertexNetworkA.IsAllPairsTreeConsistent := fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
  rw [ex3A_route, ex3A_route]; exact ex3A_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `separableVertexNetworkB` satisfies all-pairs tree consistency. -/
theorem separableVertexNetworkB_isAllPairsTreeConsistent :
    separableVertexNetworkB.IsAllPairsTreeConsistent := fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
  rw [ex3B_route, ex3B_route]; exact ex3B_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `separableVertexNetworkA` has symmetric routing. -/
theorem separableVertexNetworkA_hasSymmetricRouting :
    separableVertexNetworkA.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide :
      ∀ ⦃u v : Fin 5⦄, separableVertexAdjA u v → separableVertexAdjA v u),
    fun {b₁ b₂} hb₁ hb₂ hne ↦ by rw [ex3A_route, ex3A_route]; revert b₁ b₂ hb₁ hb₂ hne; decide⟩
/-- `separableVertexNetworkB` has symmetric routing. -/
theorem separableVertexNetworkB_hasSymmetricRouting :
    separableVertexNetworkB.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide :
      ∀ ⦃u v : Fin 4⦄, separableVertexAdjB u v → separableVertexAdjB v u),
    fun hb₁ hb₂ hne ↦ by rw [ex3B_route, ex3B_route]; rfl⟩
/-- `separableVertexNetworkA` has symmetric weights. -/
theorem separableVertexNetworkA_hasSymmetricWeights :
    separableVertexNetworkA.HasSymmetricWeights := fun _ _ _ ↦ rfl
/-- `separableVertexNetworkB` has symmetric weights. -/
theorem separableVertexNetworkB_hasSymmetricWeights :
    separableVertexNetworkB.HasSymmetricWeights := fun u v _ ↦ congrArg Nat.cast
  ((by decide : ∀ a b : Fin 4, separableVertexWeightB a b = separableVertexWeightB b a) u v)
/-- `separableVertexNetworkA` has no unused edges. -/
theorem separableVertexNetworkA_noUnusedEdges : separableVertexNetworkA.NoUnusedEdges :=
  noUnusedEdges_of_routes ex3A_route
    (fun u v (huv : separableVertexAdjA u v) ↦ by revert u v huv; decide)

/-- Internal vertex `4` in `separableVertexNetworkA` is not trivial (`inDegree = 4`). -/
theorem separableVertexNetworkA_not_isTrivialInternal :
    ¬ separableVertexNetworkA.IsTrivialInternal 4 := by
  rw [NetworkGraph.isTrivialInternal_def]; intro ⟨_, hin, _⟩
  have h4 : separableVertexNetworkA.graph.inDegree 4 = 4 := by
    change (⟨separableVertexAdjA⟩ : Digraph (Fin 5)).inDegree 4 = 4
    rw [Digraph.inDegree_eq_card_filter]; decide
  omega

/-- Internal vertex `4` in `separableVertexNetworkA` is not symmetric-trivial (`outDegree = 4`). -/
theorem separableVertexNetworkA_not_isSymmTrivialInternal :
    ¬ separableVertexNetworkA.IsSymmTrivialInternal 4 := by
  have hx : (4 : Fin 5) ∈ separableVertexNetworkA.internalVertices := by
    rw [NetworkGraph.mem_internalVertices_iff]; decide
  rw [separableVertexNetworkA_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
  have h4 : separableVertexNetworkA.graph.outDegree 4 = 4 := by
    change (⟨separableVertexAdjA⟩ : Digraph (Fin 5)).outDegree 4 = 4
    rw [Digraph.outDegree_eq_card_filter]; decide
  omega

/-- Internal vertex `4` in `separableVertexNetworkA` is symmetric-separable with partition
`{0, 1} ∪ {2, 3}`. -/
theorem separableVertexNetworkA_isSymmSeparable : separableVertexNetworkA.IsSymmSeparable 4 := by
  rw [NetworkGraph.isSymmSeparable_def]
  refine ⟨by rw [NetworkGraph.mem_internalVertices_iff]; decide, {0, 1}, {2, 3},
    by decide, by decide, by decide, ?_, ?_⟩
  · ext b; rw [NetworkGraph.mem_sourcesOf_iff]; constructor
    · intro hb
      obtain ⟨hb', b', hbb', hne, hm⟩ := (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 5)) ∪ {2, 3},
        ∃ hx : x ∈ separableVertexBoundaryA, ∃ y ∈ separableVertexBoundaryA,
          x ≠ y ∧ 4 ∈ separableVertexRouteA x y) b hb
      exact ⟨hb', b', hbb', hne, (ex3A_route hb' hbb' hne).symm ▸ hm⟩
    · rintro ⟨hb, b', hb', hne, hm⟩; rw [ex3A_route] at hm; revert b b' hb hb' hne hm; decide
  · intro b₁ hb₁S b₂ hb₂S hb₁ hb₂ hne hm; rw [ex3A_route] at hm
    revert b₁ b₂ hb₁S hb₂S hne hm; decide

/-- Internal vertex `4` in `separableVertexNetworkA` is separable in the general sense. -/
theorem separableVertexNetworkA_isSeparable : separableVertexNetworkA.IsSeparable 4 :=
  separableVertexNetworkA_hasSymmetricRouting.isSeparable_of_isSymmSeparable
    separableVertexNetworkA_isSymmSeparable

/-- `separableVertexNetworkB` is compliant in the symmetric-routing sense. -/
theorem separableVertexNetworkB_isSymmCompliant : separableVertexNetworkB.IsSymmCompliant :=
  isSymmCompliant_of_noInternal separableVertexNetworkB_hasSymmetricRouting
    (noUnusedEdges_of_routes ex3B_route
      (fun u v (huv : separableVertexAdjB u v) ↦ by revert u v huv; decide))
    (fun x hx ↦ by rw [NetworkGraph.mem_internalVertices_iff] at hx; revert x hx; decide)

/-- `separableVertexNetworkA` and `separableVertexNetworkB` have identical Path Correlation Data.
-/
theorem separableVertexNetwork_samePCD :
    separableVertexNetworkA.SamePCD separableVertexNetworkB separableVertexBoundaryEquiv :=
  samePCD_of_symm_natWeights (fun _ _ ↦ 1) separableVertexWeightB separableVertexRouteA
    separableVertexRouteB separableVertexBoundaryEquiv
    separableVertexNetworkA_hasSymmetricRouting separableVertexNetworkA_hasSymmetricWeights
    separableVertexNetworkB_hasSymmetricRouting separableVertexNetworkB_hasSymmetricWeights
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp) rfl
    ex3A_route ex3B_route
    (fun b₁ b₂ hne ↦ by fin_cases b₁ <;> fin_cases b₂ <;> first | exact (hne rfl).elim | rfl)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      fin_cases b <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | rfl)

/-- `separableVertexNetworkA` and `separableVertexNetworkB` are not isomorphic (`5 ≠ 4`). -/
theorem separableVertexNetwork_not_iso :
    ¬ Nonempty (NetworkIso separableVertexNetworkA separableVertexNetworkB) :=
  not_iso_card (by decide)

end Example3

/-! ### Section 4.2: Delta Reconstruction Example (Figure 17) -/
section DeltaExample

/-- Boundary `{0, 1, 2}` in `Fin 6` for `deltaNetwork`. -/
def deltaBoundary : Finset (Fin 6) := {0, 1, 2}
/-- Boundary `{0, 1, 2}` in `Fin 9` for `deltaSplitNetwork`. -/
def deltaSplitBoundary : Finset (Fin 9) := {0, 1, 2}
/-- Adjacency of `deltaNetwork` on `Fin 6`: `i ↔ i + 3` and triangle on `{3, 4, 5}`. -/
def deltaAdj (u v : Fin 6) : Prop :=
  (u.1 < 3 ∧ v.1 = u.1 + 3) ∨ (v.1 < 3 ∧ u.1 = v.1 + 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1 ∧ u ≠ v)
/-- Decidability of `deltaAdj`. -/
instance : DecidableRel deltaAdj := fun u v ↦ by unfold deltaAdj; infer_instance
/-- Route table `P(i, j) = [i, i + 3, j + 3, j]` on `Fin 6`. -/
def deltaRoute (b₁ b₂ : Fin 6) : List (Fin 6) :=
  if h : b₁.1 < 3 ∧ b₂.1 < 3 then [b₁, ⟨b₁.1 + 3, by omega⟩, ⟨b₂.1 + 3, by omega⟩, b₂] else []
/-- Directed adjacency of `deltaSplitNetwork` on `Fin 9` (Figure 17(b)). -/
def deltaSplitAdj (u v : Fin 9) : Prop :=
  (u.1 < 3 ∧ v.1 = u.1 + 3) ∨ (3 ≤ u.1 ∧ u.1 < 6 ∧ 6 ≤ v.1 ∧ u.1 - 3 ≠ v.1 - 6) ∨
    (6 ≤ u.1 ∧ v.1 + 6 = u.1)
/-- Decidability of `deltaSplitAdj`. -/
instance : DecidableRel deltaSplitAdj := fun u v ↦ by unfold deltaSplitAdj; infer_instance
/-- Directed route table `P(i, j) = [i, i + 3, j + 6, j]` on `Fin 9`. -/
def deltaSplitRoute (b₁ b₂ : Fin 9) : List (Fin 9) :=
  if h : b₁.1 < 3 ∧ b₂.1 < 3 then [b₁, ⟨b₁.1 + 3, by omega⟩, ⟨b₂.1 + 6, by omega⟩, b₂] else []

private def deltaPar (k : Fin 3) (v : Fin 6) : Option (Fin 6) :=
  if h : v.1 < 3 then some ⟨v.1 + 3, by omega⟩
  else if v = ⟨k.1 + 3, by omega⟩ then none else some ⟨k.1 + 3, by omega⟩

private def deltaRank (k : Fin 3) (v : Fin 6) : ℕ :=
  if v.1 < 3 then 2 else if v = ⟨k.1 + 3, by omega⟩ then 0 else 1

private theorem delta_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 6},
    b₁ ∈ deltaBoundary → b₁' ∈ deltaBoundary → b₁ ≠ b₁' →
    b₂ ∈ deltaBoundary → b₂' ∈ deltaBoundary → b₂ ≠ b₂' →
    PathsIntersectConnected (deltaRoute b₁ b₁') (deltaRoute b₂ b₂') := by
  intro b₁ b₁' b₂ b₂' hb₁ hb₁' hne₁ hb₂ hb₂' hne₂
  have htree : ∀ (k : Fin 3) {x y z w : Fin 6}, x ∈ deltaBoundary → y ∈ deltaBoundary → x ≠ y →
      z ∈ deltaBoundary → w ∈ deltaBoundary → z ≠ w →
      (x.1 = k.1 ∨ y.1 = k.1) → (z.1 = k.1 ∨ w.1 = k.1) →
      PathsIntersectConnected (deltaRoute x y) (deltaRoute z w) := by
    intro k x y z w hx hy hxy hz hw hzw h1 h2
    refine pathsIntersectConnected_of_parent_tree (deltaPar k) (deltaRank k) ?_ ?_ ?_ ?_ ?_
    · intro u v huv
      exact (by decide : ∀ (c : Fin 3) (u v : Fin 6),
        deltaPar c u = some v → deltaRank c v < deltaRank c u) k u v huv
    · exact (by decide : ∀ a b : Fin 6, a ∈ deltaBoundary → b ∈ deltaBoundary → a ≠ b →
        (deltaRoute a b).Nodup) x y hx hy hxy
    · exact (by decide : ∀ a b : Fin 6, a ∈ deltaBoundary → b ∈ deltaBoundary → a ≠ b →
        (deltaRoute a b).Nodup) z w hz hw hzw
    · have hch : ∀ (c : Fin 3) (a b : Fin 6), a ∈ deltaBoundary → b ∈ deltaBoundary → a ≠ b →
          (a.1 = c.1 ∨ b.1 = c.1) →
          List.IsChain (fun u v ↦ deltaPar c u = some v ∨ deltaPar c v = some u)
            (deltaRoute a b) := fun c a b ha hb hab hc ↦ by
        rw [isChain_iff_forall_mem_pathArcs]
        intro e he; fin_cases c <;> fin_cases a <;> fin_cases b <;>
          revert ha hb hab hc e he <;> decide
      exact hch k x y hx hy hxy h1
    · have hch : ∀ (c : Fin 3) (a b : Fin 6), a ∈ deltaBoundary → b ∈ deltaBoundary → a ≠ b →
          (a.1 = c.1 ∨ b.1 = c.1) →
          List.IsChain (fun u v ↦ deltaPar c u = some v ∨ deltaPar c v = some u)
            (deltaRoute a b) := fun c a b ha hb hab hc ↦ by
        rw [isChain_iff_forall_mem_pathArcs]
        intro e he; fin_cases c <;> fin_cases a <;> fin_cases b <;>
          revert ha hb hab hc e he <;> decide
      exact hch k z w hz hw hzw h2
  have hex : ∃ k : Fin 3, (b₁.1 = k.1 ∨ b₁'.1 = k.1) ∧ (b₂.1 = k.1 ∨ b₂'.1 = k.1) := by
    have h1 : b₁.1 < 3 := (by decide : ∀ x : Fin 6, x ∈ deltaBoundary → x.1 < 3) b₁ hb₁
    have h1' : b₁'.1 < 3 := (by decide : ∀ x : Fin 6, x ∈ deltaBoundary → x.1 < 3) b₁' hb₁'
    have h2 : b₂.1 < 3 := (by decide : ∀ x : Fin 6, x ∈ deltaBoundary → x.1 < 3) b₂ hb₂
    have h2' : b₂'.1 < 3 := (by decide : ∀ x : Fin 6, x ∈ deltaBoundary → x.1 < 3) b₂' hb₂'
    by_cases h : b₁ = b₂ ∨ b₁ = b₂'
    · exact ⟨⟨b₁.1, h1⟩, Or.inl rfl,
        h.imp (congrArg Fin.val · |>.symm) (congrArg Fin.val · |>.symm)⟩
    · refine ⟨⟨b₁'.1, h1'⟩, Or.inr rfl, ?_⟩
      have hne1' : b₁.1 ≠ b₁'.1 := fun he ↦ hne₁ (Fin.ext he)
      have hne2' : b₂.1 ≠ b₂'.1 := fun he ↦ hne₂ (Fin.ext he)
      have hne12 : b₁.1 ≠ b₂.1 := fun he ↦ h (Or.inl (Fin.ext he))
      have hne12' : b₁.1 ≠ b₂'.1 := fun he ↦ h (Or.inr (Fin.ext he))
      change b₂.1 = b₁'.1 ∨ b₂'.1 = b₁'.1; omega
  obtain ⟨k, hk1, hk2⟩ := hex
  exact htree k hb₁ hb₁' hne₁ hb₂ hb₂' hne₂ hk1 hk2

private def deltaSplitSrcPar (b v : Fin 9) : Option (Fin 9) :=
  if hb : b.1 < 3 then
    if hv : v.1 < 3 then if v = b then none else some ⟨v.1 + 6, by omega⟩
    else if v.1 < 6 then some b else some ⟨b.1 + 3, by omega⟩
  else none

private def deltaSplitSrcRank (b v : Fin 9) : ℕ :=
  if v = b then 0 else if 3 ≤ v.1 ∧ v.1 < 6 then 1 else if 6 ≤ v.1 then 2 else 3

private theorem deltaSplit_src : ∀ {b b₁ b₂ : Fin 9},
    b ∈ deltaSplitBoundary → b₁ ∈ deltaSplitBoundary → b₂ ∈ deltaSplitBoundary →
    b ≠ b₁ → b ≠ b₂ → PathsIntersectConnected (deltaSplitRoute b b₁) (deltaSplitRoute b b₂) :=
  shared_source_of_local_tree deltaSplitSrcPar deltaSplitSrcRank
    (fun b u v huv ↦ (by decide : ∀ b u v : Fin 9,
      deltaSplitSrcPar b u = some v → deltaSplitSrcRank b v < deltaSplitSrcRank b u) b u v huv)
    (by decide) (by decide) (by decide)

private def deltaSplitRcvPar (b v : Fin 9) : Option (Fin 9) :=
  if hb : b.1 < 3 then
    if hv : v.1 < 3 then if v = b then none else some ⟨v.1 + 3, by omega⟩
    else if 6 ≤ v.1 then some b else some ⟨b.1 + 6, by omega⟩
  else none

private def deltaSplitRcvRank (b v : Fin 9) : ℕ :=
  if v = b then 0 else if 6 ≤ v.1 then 1 else if 3 ≤ v.1 then 2 else 3

private theorem deltaSplit_rcv : ∀ {b b₁ b₂ : Fin 9},
    b ∈ deltaSplitBoundary → b₁ ∈ deltaSplitBoundary → b₂ ∈ deltaSplitBoundary →
    b₁ ≠ b → b₂ ≠ b → PathsIntersectConnected (deltaSplitRoute b₁ b) (deltaSplitRoute b₂ b) := by
  intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
  have hpic := shared_source_of_local_tree (boundary := deltaSplitBoundary)
    (routeList := fun x y ↦ (deltaSplitRoute y x).reverse) deltaSplitRcvPar deltaSplitRcvRank
    (fun b u v huv ↦ (by decide : ∀ b u v : Fin 9,
      deltaSplitRcvPar b u = some v → deltaSplitRcvRank b v < deltaSplitRcvRank b u) b u v huv)
    (by decide) (by decide) (by decide) hb hb₁ hb₂ h₁.symm h₂.symm
  simpa using hpic.reverse_left.reverse_right

/-- Symmetric-routing delta network on `Fin 6` (`V^B = {0, 1, 2}`, internal triangle `{3, 4, 5}`),
modeling Figure 17(a). -/
def deltaNetwork : NetworkGraph (Fin 6) :=
  mkFiniteNetwork ⟨deltaAdj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) deltaBoundary deltaRoute
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact delta_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact delta_allPairs hb₁ hb h₁ hb₂ hb h₂)

/-- Non-symmetric split delta network on `Fin 9` (`V^B = {0, 1, 2}`, internal vertices
`{3, 4, 5, 6, 7, 8}`), modeling Figure 17(b). -/
def deltaSplitNetwork : NetworkGraph (Fin 9) :=
  mkFiniteNetwork ⟨deltaSplitAdj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) deltaSplitBoundary deltaSplitRoute
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact deltaSplit_src hb hb₁ hb₂ h₁ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact deltaSplit_rcv hb hb₁ hb₂ h₁ h₂)

/-- Canonical boundary bijection `{0, 1, 2} ⊂ Fin 6 ≃ {0, 1, 2} ⊂ Fin 9`. -/
def deltaBoundaryEquiv :
    {b // b ∈ deltaNetwork.boundary} ≃ {b // b ∈ deltaSplitNetwork.boundary} :=
  finPrefixEquiv (k := 3) (by decide) (by decide)
    (by intro x; change x ∈ deltaBoundary ↔ x.1 < 3; revert x; decide)
    (by intro x; change x ∈ deltaSplitBoundary ↔ x.1 < 3; revert x; decide)

private theorem delta_route {b₁ b₂ : Fin 6} (hb₁ : b₁ ∈ deltaNetwork.boundary)
    (hb₂ : b₂ ∈ deltaNetwork.boundary) (hne : b₁ ≠ b₂) :
    (deltaNetwork.route hb₁ hb₂ hne).vertices = deltaRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne
private theorem deltaSplit_route {b₁ b₂ : Fin 9} (hb₁ : b₁ ∈ deltaSplitNetwork.boundary)
    (hb₂ : b₂ ∈ deltaSplitNetwork.boundary) (hne : b₁ ≠ b₂) :
    (deltaSplitNetwork.route hb₁ hb₂ hne).vertices = deltaSplitRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `deltaNetwork` satisfies all-pairs tree consistency. -/
theorem deltaNetwork_isAllPairsTreeConsistent : deltaNetwork.IsAllPairsTreeConsistent :=
  fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
    rw [delta_route, delta_route]; exact delta_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂
/-- `deltaNetwork` has symmetric routing. -/
theorem deltaNetwork_hasSymmetricRouting : deltaNetwork.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide : ∀ u v : Fin 6, deltaAdj u v → deltaAdj v u),
    fun {b₁ b₂} hb₁ hb₂ hne ↦ by rw [delta_route, delta_route]; revert b₁ b₂ hb₁ hb₂ hne; decide⟩
/-- `deltaNetwork` has symmetric edge weights. -/
theorem deltaNetwork_hasSymmetricWeights : deltaNetwork.HasSymmetricWeights := fun _ _ _ ↦ rfl

/-- `deltaNetwork` is compliant in the symmetric-routing sense. -/
theorem deltaNetwork_isSymmCompliant : deltaNetwork.IsSymmCompliant := by
  have hno : deltaNetwork.NoUnusedEdges := noUnusedEdges_of_routes delta_route
    (fun u v (huv : deltaAdj u v) ↦ by revert u v huv; decide)
  have hnt : ∀ x ∈ deltaNetwork.internalVertices, ¬ deltaNetwork.IsSymmTrivialInternal x := by
    intro x hx; rw [deltaNetwork_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hdeg : deltaNetwork.graph.outDegree x = 3 := by
      change (⟨deltaAdj⟩ : Digraph (Fin 6)).outDegree x = 3
      rw [Digraph.outDegree_eq_card_filter]; revert x hx; decide
    omega
  have hns : ∀ x ∈ deltaNetwork.internalVertices, ¬ deltaNetwork.IsSymmSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx3 : x.1 - 3 < 3 ∧ 3 ≤ x.1 := by revert x hx; decide
    refine not_isSymmSeparable_of_base (b₀ := ⟨x.1 - 3, by omega⟩) fun S₁ S₂ _ hu hc b hb ↦ ?_
    rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, _⟩ := hb
    by_cases heq : b = ⟨x.1 - 3, by omega⟩
    · rw [heq]
    · have h0B : (⟨x.1 - 3, by omega⟩ : Fin 6) ∈ deltaNetwork.boundary := by
        change (⟨x.1 - 3, by omega⟩ : Fin 6) ∈ deltaBoundary
        exact (by decide : ∀ y : Fin 6, y ∉ deltaBoundary →
          (⟨y.1 - 3, Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.2⟩ : Fin 6) ∈ deltaBoundary) x hx
      have hm : x ∈ (deltaNetwork.route hbB h0B heq).vertices := by
        rw [delta_route]
        exact (by decide : ∀ (y b : Fin 6), y ∉ deltaBoundary → b ∈ deltaBoundary →
          b ≠ ⟨y.1 - 3, Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.2⟩ →
          y ∈ deltaRoute b ⟨y.1 - 3, Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.2⟩) x b hx hbB heq
      exact symm_same_side deltaNetwork_hasSymmetricRouting hu hc hbB h0B heq hm
  exact ⟨deltaNetwork_hasSymmetricRouting, hno, hnt, hns⟩

/-- Every internal vertex of `deltaNetwork` is separable in the general (non-symmetric) sense. -/
theorem deltaNetwork_internal_isSeparable {x : Fin 6} (hx : x ∈ deltaNetwork.internalVertices) :
    deltaNetwork.IsSeparable x := by
  rw [NetworkGraph.mem_internalVertices_iff] at hx
  have mkSep : ∀ (v b : Fin 6) (R₁ : Finset (Fin 6)), v ∈ deltaNetwork.internalVertices →
      ({b} : Finset (Fin 6)).Nonempty → R₁.Nonempty → Disjoint {b} R₁ →
      ({b} : Finset (Fin 6)) ∪ R₁ = deltaBoundary →
      (∀ u ∈ deltaBoundary, ∃ w ∈ deltaBoundary, u ≠ w ∧ v ∈ deltaRoute u w) →
      (∀ u ∈ ({b} : Finset (Fin 6)), ∀ w ∈ ({b} : Finset (Fin 6)), u ≠ w → v ∉ deltaRoute u w) →
      (∀ u ∈ R₁, ∀ w ∈ R₁, u ≠ w → v ∉ deltaRoute u w) → deltaNetwork.IsSeparable v := by
    intro v b R₁ hv h1 h2 hd hu hcov hc1 hc2; rw [NetworkGraph.isSeparable_def]
    refine ⟨hv, {b}, R₁, R₁, {b}, h1, h2, h2, h1, hd, hd.symm, ?_, ?_, ?_, ?_⟩
    · ext u; rw [NetworkGraph.mem_sourcesOf_iff, hu]; constructor
      · intro huB; obtain ⟨w, hwB, hne, hm⟩ := hcov u huB
        exact ⟨huB, w, hwB, hne, (delta_route huB hwB hne).symm ▸ hm⟩
      · rintro ⟨huB, _⟩; exact huB
    · ext u; rw [NetworkGraph.mem_receiversOf_iff, Finset.union_comm, hu]; constructor
      · intro huB; obtain ⟨w, hwB, hne, hm⟩ := hcov u huB
        have huB' : u ∈ deltaNetwork.boundary := huB
        have hwB' : w ∈ deltaNetwork.boundary := hwB
        refine ⟨w, hwB', huB', hne.symm, ?_⟩
        rw [deltaNetwork_hasSymmetricRouting.2 huB' hwB' hne, List.mem_reverse,
          delta_route huB' hwB' hne]; exact hm
      · rintro ⟨_, _, huB, _⟩; exact huB
    · intro u hu' w hw' huB hwB hne hm; rw [delta_route] at hm; exact hc1 u hu' w hw' hne hm
    · intro u hu' w hw' huB hwB hne hm; rw [delta_route] at hm; exact hc2 u hu' w hw' hne hm
  rcases (by revert x hx; decide : x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl
  · exact mkSep 3 0 {1, 2} (by rw [NetworkGraph.mem_internalVertices_iff]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mkSep 4 1 {0, 2} (by rw [NetworkGraph.mem_internalVertices_iff]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mkSep 5 2 {0, 1} (by rw [NetworkGraph.mem_internalVertices_iff]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `deltaSplitNetwork` is compliant in the general (non-symmetric) sense. -/
theorem deltaSplitNetwork_isCompliant : deltaSplitNetwork.IsCompliant := by
  have hno : deltaSplitNetwork.NoUnusedEdges := noUnusedEdges_of_routes deltaSplit_route
    (fun u v (huv : deltaSplitAdj u v) ↦ by revert u v huv; decide)
  have hiso : deltaSplitNetwork.HasNoIsolatedInternal := fun x hx ↦ by
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    exact (by decide : ∀ y : Fin 9, y ∉ deltaSplitBoundary →
      (∃ u : Fin 9, deltaSplitAdj u y) ∨ (∃ w : Fin 9, deltaSplitAdj y w)) x hx
  have hnt : ∀ x ∈ deltaSplitNetwork.internalVertices,
      ¬ deltaSplitNetwork.IsTrivialInternal x := fun x hx ⟨_, hin, hout⟩ ↦ by
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hdeg : deltaSplitNetwork.graph.inDegree x = 2 ∨
        deltaSplitNetwork.graph.outDegree x = 2 := by
      change (⟨deltaSplitAdj⟩ : Digraph (Fin 9)).inDegree x = 2 ∨
        (⟨deltaSplitAdj⟩ : Digraph (Fin 9)).outDegree x = 2
      rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact (by decide : ∀ y : Fin 9, y ∉ deltaSplitBoundary →
        Finset.card (Finset.univ.filter fun u ↦ deltaSplitAdj u y) = 2 ∨
        Finset.card (Finset.univ.filter fun w ↦ deltaSplitAdj y w) = 2) x hx
    omega
  have hns : ∀ x ∈ deltaSplitNetwork.internalVertices, ¬ deltaSplitNetwork.IsSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    by_cases hlt : x.1 < 6
    · rw [NetworkGraph.isSeparable_def]
      rintro ⟨_, S₁, S₂, _, _, ⟨a, ha⟩, ⟨c, hc⟩, _, _, hdS, _, huS, _, _, _⟩
      have huniq : ∀ b ∈ deltaSplitNetwork.sourcesOf x, b.1 + 3 = x.1 := fun b hb ↦ by
        rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hne, hm⟩ := hb
        rw [deltaSplit_route] at hm
        exact (by
          intro y b b' hy hlt hb hb' hne hm
          fin_cases y <;> fin_cases b <;> fin_cases b' <;> revert hy hlt hb hb' hne hm <;> decide :
          ∀ (y b b' : Fin 9), y ∉ deltaSplitBoundary → y.1 < 6 →
            b ∈ deltaSplitBoundary → b' ∈ deltaSplitBoundary → b ≠ b' →
            y ∈ deltaSplitRoute b b' → b.1 + 3 = y.1) x b b' hx hlt hbB hb'B hne hm
      have hae := huniq a (huS ▸ Finset.mem_union_left _ ha)
      have hce := huniq c (huS ▸ Finset.mem_union_right _ hc)
      exact Finset.disjoint_left.1 hdS ha ((Fin.ext (by omega) : a = c) ▸ hc)
    · rw [NetworkGraph.isSeparable_def]
      rintro ⟨_, _, _, R₁, R₂, _, _, ⟨a, ha⟩, ⟨c, hc⟩, _, hdR, _, huR, _, _⟩
      have huniq : ∀ b ∈ deltaSplitNetwork.receiversOf x, b.1 + 6 = x.1 := fun b hb ↦ by
        rw [NetworkGraph.mem_receiversOf_iff] at hb; obtain ⟨b', hb'B, hbB, hne, hm⟩ := hb
        rw [deltaSplit_route] at hm
        exact (by
          intro y b b' hy hlt hb hb' hne hm
          fin_cases y <;> fin_cases b <;> fin_cases b' <;> revert hy hlt hb hb' hne hm <;> decide :
          ∀ (y b b' : Fin 9), y ∉ deltaSplitBoundary → ¬ y.1 < 6 →
            b' ∈ deltaSplitBoundary → b ∈ deltaSplitBoundary → b' ≠ b →
            y ∈ deltaSplitRoute b' b → b.1 + 6 = y.1) x b b' hx hlt hb'B hbB hne hm
      have hae := huniq a (huR ▸ Finset.mem_union_left _ ha)
      have hce := huniq c (huR ▸ Finset.mem_union_right _ hc)
      exact Finset.disjoint_left.1 hdR ha ((Fin.ext (by omega) : a = c) ▸ hc)
  exact ⟨hno, hiso, hnt, hns⟩

/-- `deltaNetwork` and `deltaSplitNetwork` have identical Path Correlation Data. -/
theorem delta_samePCD : deltaNetwork.SamePCD deltaSplitNetwork deltaBoundaryEquiv :=
  samePCD_of_natWeights (fun _ _ ↦ 1) (fun _ _ ↦ 1) deltaRoute deltaSplitRoute deltaBoundaryEquiv
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    delta_route deltaSplit_route
    (fun b₁ b₂ hne ↦ by fin_cases b₁ <;> fin_cases b₂ <;> first | exact (hne rfl).elim | rfl)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      fin_cases b <;> fin_cases b₁ <;> fin_cases b₂ <;>
        first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | rfl)
    (fun b₁ b₂ b h₁ h₂ ↦ by
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b <;>
        first | exact (h₁ rfl).elim | exact (h₂ rfl).elim | rfl)

/-- `deltaNetwork` and `deltaSplitNetwork` are not isomorphic (`6 ≠ 9`). -/
theorem delta_not_iso : ¬ Nonempty (NetworkIso deltaNetwork deltaSplitNetwork) :=
  not_iso_card (by decide)

end DeltaExample

end Papers.arxiv_1804_04574
