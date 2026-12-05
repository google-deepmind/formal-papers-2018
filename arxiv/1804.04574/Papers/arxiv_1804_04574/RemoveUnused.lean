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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Walk Construction and Removing Unused Edges and Vertices

This module provides the vertex-list walk constructor (`mkWalkOfList`), `PathsIntersectConnected`
transport lemmas under injections and filters, and Step 1 of graph cleaning (`removeUnused`),
which restricts a `NetworkGraph` to its active edges and used vertices while preserving Path
Correlation Data, all-pairs tree consistency, and symmetric routing.

## Main declarations

- **Walk and list helpers**: `mkWalkOfList`, `pathsIntersectConnected_of_map`,
  `pathsIntersectConnected_map_pair`, `pathsIntersectConnected_filter`, `liftByPred`.
- **Step 1 (`removeUnused`)**: `isUsedVertex`, `UsedVertex`, `liftUsedList`, `usedRouteList`,
  `removeUnused`, `removeUnusedBoundaryEquiv`, `removeUnused_route_vertices_map`,
  `removeUnused_noUnusedEdges`, `removeUnused_hasNoIsolatedInternal`, `removeUnused_samePCD`,
  `removeUnused_isAllPairsTreeConsistent`, `removeUnused_hasSymmetricRouting`.

## Source correspondence

- `section3.tex` (`arXiv:1804.04574v2`, Section 3):
  - Proof of Theorem 2.1, cleaning operation (1) (removing unused edges and vertices):
    `isUsedVertex`, `UsedVertex`, `removeUnused`, `removeUnused_noUnusedEdges`,
    `removeUnused_hasNoIsolatedInternal`, `removeUnused_samePCD`.
- `section4.tex` (Section 4):
  - Cleaning preservation of symmetric routing (`removeUnused_hasSymmetricRouting`).

## Formalization notes

None. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section WalkAndListHelpers

/-- Construct a `TauCeti.ArrowWalk` in `D` with prescribed vertex list `l`. -/
def mkWalkOfList {W : Type*} (D : Digraph W) : ∀ (l : List W) {s t : W},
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

private lemma map_eq_split_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l m : List α} {p' s' : List β} {x y : α}
    (h : l.map f = p' ++ f x :: m.map f ++ f y :: s') :
    ∃ p s, l = p ++ x :: m ++ y :: s := by
  have hsp : l.map f = (p' ++ f x :: m.map f) ++ f y :: s' := by simpa [List.append_assoc] using h
  obtain ⟨pre, _, h1, h2, hrest⟩ := List.map_eq_append_iff.1 hsp
  obtain ⟨y', s, rfl, hy', rfl⟩ := List.map_eq_cons_iff.1 hrest
  obtain ⟨p, _, rfl, _, hxm⟩ := List.map_eq_append_iff.1 h2
  obtain ⟨x', m', rfl, hx', hm⟩ := List.map_eq_cons_iff.1 hxm
  obtain rfl := hf hx'; obtain rfl := hf hy'; obtain rfl := List.map_injective_iff.2 hf hm
  exact ⟨p, s, by simpa [List.append_assoc] using h1⟩

/-- Transport `PathsIntersectConnected` backwards along an injective vertex map `f`. -/
theorem pathsIntersectConnected_of_map {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {l₁ l₂ : List α}
    (h : PathsIntersectConnected (l₁.map f) (l₂.map f)) : PathsIntersectConnected l₁ l₂ := by
  rw [pathsIntersectConnected_def] at h ⊢; intro p₁ m₁ s₁ x y hl₁ hx hy
  rcases h (p₁.map f) (m₁.map f) (s₁.map f) (f x) (f y)
    (by simpa [List.append_assoc] using congrArg (List.map f) hl₁)
    (List.mem_map.2 ⟨x, hx, rfl⟩) (List.mem_map.2 ⟨y, hy, rfl⟩) with
    ⟨p₂', s₂', hl₂'⟩ | ⟨p₂', s₂', hl₂'⟩
  · exact Or.inl (map_eq_split_of_inj hf hl₂')
  · exact Or.inr (map_eq_split_of_inj hf (by simpa [List.map_reverse] using hl₂'))

/-- Transport `PathsIntersectConnected` forward along maps `f₁, f₂` sharing a common left inverse
`g` and agreeing on the overlap of `l₁` and `l₂`. -/
theorem pathsIntersectConnected_map_pair {α β : Type*} {g : β → α} {f₁ f₂ : α → β}
    {l₁ l₂ : List α} (hg₁ : ∀ a ∈ l₁, g (f₁ a) = a) (hg₂ : ∀ a ∈ l₂, g (f₂ a) = a)
    (heq : ∀ a ∈ l₁, a ∈ l₂ → f₁ a = f₂ a) (h : PathsIntersectConnected l₁ l₂) :
    PathsIntersectConnected (l₁.map f₁) (l₂.map f₂) := by
  rw [pathsIntersectConnected_def] at h ⊢; intro p₁ m₁ s₁ u v hl₁ hu hv
  have h1 : (l₁.map f₁).map g = l₁ := by
    rw [List.map_map]; exact (List.map_congr_left hg₁).trans (List.map_id _)
  have hl₁' : l₁ = p₁.map g ++ g u :: m₁.map g ++ g v :: s₁.map g := by
    simpa [List.append_assoc, h1] using congrArg (List.map g) hl₁
  obtain ⟨x, hx₂, rfl⟩ := List.mem_map.1 hu; obtain ⟨y, hy₂, rfl⟩ := List.mem_map.1 hv
  rw [hg₂ x hx₂, hg₂ y hy₂] at hl₁'
  have hm₁ : (m₁.map g).map f₁ = m₁ := by
    rw [List.map_map]
    refine (List.map_congr_left fun b hb ↦ ?_).trans (List.map_id _)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hl₁ ▸ by simp [hb] : b ∈ l₁.map f₁)
    exact congrArg f₁ (hg₁ a ha)
  rcases h (p₁.map g) (m₁.map g) (s₁.map g) x y hl₁' hx₂ hy₂ with ⟨p₂, s₂, hl₂⟩ | ⟨p₂, s₂, hl₂⟩
  · have hm_map : (m₁.map g).map f₂ = m₁ :=
      (List.map_congr_left fun a ha ↦ (heq a (hl₁' ▸ by simp [ha])
        (hl₂ ▸ by simp [ha])).symm).trans hm₁
    exact Or.inl ⟨p₂.map f₂, s₂.map f₂,
      by simpa [List.append_assoc, hm_map] using congrArg (List.map f₂) hl₂⟩
  · have hm_map : (m₁.map g).reverse.map f₂ = m₁.reverse := by
      rw [List.map_reverse, List.map_congr_left fun a ha ↦
        (heq a (hl₁' ▸ by simp [ha]) (hl₂ ▸ by simp [List.mem_reverse.2 ha])).symm]
      exact congrArg List.reverse hm₁
    exact Or.inr ⟨p₂.map f₂, s₂.map f₂,
      by simpa [List.append_assoc, hm_map] using congrArg (List.map f₂) hl₂⟩

/-- Decompose `l` from an append decomposition of `l.filter p`. -/
theorem exists_append_of_filter_eq_append {α : Type*} (p : α → Bool) :
    ∀ {l A B : List α} {x : α}, l.filter p = A ++ x :: B →
      ∃ l₁ l₂ : List α, l = l₁ ++ x :: l₂ ∧ l₁.filter p = A ∧ l₂.filter p = B ∧ p x = true
  | [], _, _, _, h => by simp at h
  | h :: t, A, B, x, heq => by
    by_cases hp : p h = true
    · rw [List.filter_cons_of_pos hp] at heq
      cases A with
      | nil =>
        rcases List.cons.inj (by simpa using heq) with ⟨rfl, rfl⟩; exact ⟨[], t, rfl, rfl, rfl, hp⟩
      | cons a A' =>
        rcases List.cons.inj (by simpa using heq) with ⟨rfl, htail⟩
        obtain ⟨l₁, l₂, rfl, hl₁, hl₂, hpx⟩ := exists_append_of_filter_eq_append p htail
        exact ⟨h :: l₁, l₂, rfl, by simp [hp, hl₁], hl₂, hpx⟩
    · have hpf : p h = false := Bool.eq_false_iff.2 hp
      rw [List.filter_cons_of_neg (by simp [hpf])] at heq
      obtain ⟨l₁, l₂, rfl, hl₁, hl₂, hpx⟩ := exists_append_of_filter_eq_append p heq
      exact ⟨h :: l₁, l₂, rfl, by simp [hpf, hl₁], hl₂, hpx⟩

/-- Filtering both lists by a predicate `p` preserves `PathsIntersectConnected`. -/
theorem pathsIntersectConnected_filter {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h : PathsIntersectConnected l₁ l₂) : PathsIntersectConnected (l₁.filter p) (l₂.filter p) := by
  rw [pathsIntersectConnected_def] at h ⊢; intro p₁ m₁ s₁ x y hl₁ hx hy
  obtain ⟨p₁', r, rfl, _, hr, hpx⟩ :=
    exists_append_of_filter_eq_append p (by simpa [List.append_assoc] using hl₁)
  obtain ⟨m₁', s₁', rfl, hm₁, _, hpy⟩ := exists_append_of_filter_eq_append p hr
  rcases h p₁' m₁' s₁' x y (by simp [List.append_assoc])
    (List.mem_filter.1 hx).1 (List.mem_filter.1 hy).1 with ⟨p₂, s₂, hl₂⟩ | ⟨p₂, s₂, hl₂⟩
  · exact Or.inl ⟨p₂.filter p, s₂.filter p, by
      rw [hl₂, List.filter_append, List.filter_append, List.filter_cons_of_pos hpx,
        List.filter_cons_of_pos hpy, hm₁, List.append_assoc]⟩
  · exact Or.inr ⟨p₂.filter p, s₂.filter p, by
      rw [hl₂, List.filter_append, List.filter_append, List.filter_cons_of_pos hpy,
        List.filter_cons_of_pos hpx, List.filter_reverse, hm₁, List.append_assoc]⟩

/-- Commutation of `commonPrefix` with `List.map` when `f` has a left inverse `g` on both lists.
-/
theorem commonPrefix_map_of_left_inv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, g (f a) = a) → (∀ a ∈ l₂, g (f a) = a) →
      commonPrefix (l₁.map f) (l₂.map f) = (commonPrefix l₁ l₂).map f
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: t₁, b :: t₂, hg₁, hg₂ => by
    by_cases hab : a = b
    · subst hab
      simp [commonPrefix_map_of_left_inv (fun x hx ↦ hg₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hg₂ x (List.mem_cons_of_mem _ hx))]
    · have hfab : f a ≠ f b := fun h ↦ hab ((hg₁ a List.mem_cons_self).symm.trans
        ((congrArg g h).trans (hg₂ b List.mem_cons_self)))
      simp [hab, hfab]

/-- The common suffix of `i₁ ++ s` and `i₂ ++ s` equals `s` when `i₁` and `i₂` are disjoint. -/
theorem commonSuffix_append_of_disjoint_inits {α : Type*} [DecidableEq α]
    {i₁ i₂ s : List α} (hdisj : List.Disjoint i₁ i₂) : commonSuffix (i₁ ++ s) (i₂ ++ s) = s := by
  rw [commonSuffix_def, List.reverse_append, List.reverse_append, commonPrefix_append_self]
  have hcp : commonPrefix i₁.reverse i₂.reverse = [] := by
    cases hi₁ : i₁.reverse with
    | nil => simp
    | cons a _ =>
      cases hi₂ : i₂.reverse with
      | nil => simp
      | cons b _ =>
        have ha₁ : a ∈ i₁ := List.mem_reverse.1 (hi₁ ▸ List.mem_cons_self)
        have hb₂ : b ∈ i₂ := List.mem_reverse.1 (hi₂ ▸ List.mem_cons_self)
        have hab : a ≠ b := fun h ↦ hdisj ha₁ (h ▸ hb₂)
        simp [hab]
  rw [hcp, List.append_nil, List.reverse_reverse]

/-- Filter a list by a `Bool` predicate while attaching proofs of `p x = true`. -/
def liftByPred {α : Type*} (p : α → Bool) : List α → List {x // p x = true} :=
  List.filterMap (fun x ↦ if hx : p x = true then some ⟨x, hx⟩ else none)

lemma liftByPred_def {α : Type*} (p : α → Bool) :
    liftByPred p = List.filterMap (fun x ↦ if hx : p x = true then some ⟨x, hx⟩ else none) :=
  rfl

@[simp] theorem liftByPred_nil {α : Type*} (p : α → Bool) : liftByPred p [] = [] := rfl

@[simp] theorem liftByPred_cons_pos {α : Type*} {p : α → Bool} {b : α} (hb : p b = true)
    (t : List α) : liftByPred p (b :: t) = ⟨b, hb⟩ :: liftByPred p t := by
  simp [liftByPred, hb]

@[simp] theorem liftByPred_cons_neg {α : Type*} {p : α → Bool} {b : α} (hb : p b = false)
    (t : List α) : liftByPred p (b :: t) = liftByPred p t := by
  simp [liftByPred, hb]

@[simp] theorem liftByPred_append {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    liftByPred p (l₁ ++ l₂) = liftByPred p l₁ ++ liftByPred p l₂ := List.filterMap_append

theorem liftByPred_map_val {α : Type*} (p : α → Bool) :
    ∀ l : List α, (liftByPred p l).map Subtype.val = l.filter p
  | [] => rfl
  | h :: t => by
    by_cases hp : p h = true
    · rw [liftByPred_cons_pos hp, List.map_cons, liftByPred_map_val p t,
        List.filter_cons_of_pos hp]
    · have hpf : p h = false := by cases hph : p h <;> simp_all
      rw [liftByPred_cons_neg hpf, liftByPred_map_val p t,
        List.filter_cons_of_neg (by simp [hpf])]

theorem liftByPred_append_cons_of_all_false {α : Type*} (p : α → Bool) :
    ∀ {m : List α} {b : α} {rest : List α} (hb : p b = true),
      (∀ x ∈ m, p x = false) →
      liftByPred p (m ++ b :: rest) = ⟨b, hb⟩ :: liftByPred p rest
  | [], b, rest, hb, _ => liftByPred_cons_pos hb rest
  | h :: m, b, rest, hb, hm => by
    rw [List.cons_append, liftByPred_cons_neg (hm h List.mem_cons_self)]
    exact liftByPred_append_cons_of_all_false p hb (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx))

/-- Weighted path length is preserved by `liftByPred` whenever compressed segment weights equal
the path lengths of the omitted chains. -/
theorem pathLength_liftByPred_eq {α : Type*} (p : α → Bool) (w : α → α → ℝ)
    (w' : {x // p x = true} → {x // p x = true} → ℝ) (L : List α)
    (hseg : ∀ (pre m suf : List α) (u v : {x // p x = true}),
      L = pre ++ u.1 :: m ++ v.1 :: suf →
      (∀ x ∈ m, p x = false) → w' u v = pathLength w (u.1 :: m ++ [v.1])) :
    ∀ (rest pre m : List α) (u v : {x // p x = true}),
      L = pre ++ u.1 :: m ++ rest →
      (∀ x ∈ m, p x = false) → rest.getLast? = some v.1 →
      pathLength w' (liftByPred p (u.1 :: m ++ rest)) = pathLength w (u.1 :: m ++ rest)
  | [], _, _, _, _, _, _, hlast => by simp at hlast
  | b :: rest', pre, m, u, v, hL, hm, hlast => by
    by_cases hb : p b = true
    · rw [List.cons_append, liftByPred_cons_pos u.2, liftByPred_append_cons_of_all_false p hb hm]
      cases rest' with
      | nil =>
        have hbv : ⟨b, hb⟩ = v := Subtype.ext (Option.some.inj (by simpa using hlast))
        subst hbv
        have hseg' := hseg pre m [] u ⟨b, hb⟩ (by simpa [List.append_assoc] using hL) hm
        simp [liftByPred, pathLength_def, hseg']
      | cons c rest'' =>
        have hlast' : (c :: rest'').getLast? = some v.1 := by simpa using hlast
        have hseg' := hseg pre m (c :: rest'') u ⟨b, hb⟩ (by simpa [List.append_assoc] using hL) hm
        have ih := pathLength_liftByPred_eq p w w' L hseg (c :: rest'') (pre ++ u.1 :: m) []
          ⟨b, hb⟩ v (by simpa [List.append_assoc] using hL) (by simp) hlast'
        change pathLength w' (liftByPred p (b :: c :: rest'')) =
          pathLength w (b :: c :: rest'') at ih
        rw [liftByPred_cons_pos hb] at ih
        rw [pathLength_cons_cons, show (⟨u.1, u.2⟩ : {x // p x = true}) = u by rfl, hseg', ih]
        exact (pathLength_append_cons w (u.1 :: m) b (c :: rest'')).symm
    · have hpb : p b = false := by cases hpb' : p b <;> simp_all
      have hne_bv : b ≠ v.1 := fun heq ↦ by rw [heq, v.2] at hpb; cases hpb
      cases rest' with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact (hne_bv hlast).elim
      | cons c rest'' =>
        have hlast' : (c :: rest'').getLast? = some v.1 := by simpa using hlast
        have hm' : ∀ x ∈ m ++ [b], p x = false := fun x hx ↦ by
          rcases List.mem_append.1 hx with hx | hx
          · exact hm x hx
          · rw [List.mem_singleton.1 hx]; exact hpb
        rw [show u.1 :: m ++ b :: c :: rest'' = u.1 :: (m ++ [b]) ++ c :: rest'' by
          simp [List.append_assoc]]
        exact pathLength_liftByPred_eq p w w' L hseg (c :: rest'') pre (m ++ [b]) u v
          (by simpa [List.append_assoc] using hL) hm' hlast'

end WalkAndListHelpers

section RemoveUnused

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Predicate characterizing vertices of `N` that belong to `N.boundary` or lie on at least one
routing path of `N`. -/
def isUsedVertex (N : NetworkGraph V) (v : V) : Prop :=
  v ∈ N.boundary ∨ ∃ b₁ b₂ : V, ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂), v ∈ (N.route hb₁ hb₂ hne).vertices

lemma isUsedVertex_def (N : NetworkGraph V) (v : V) :
    isUsedVertex N v = (v ∈ N.boundary ∨ ∃ b₁ b₂ : V, ∃ (hb₁ : b₁ ∈ N.boundary)
      (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂), v ∈ (N.route hb₁ hb₂ hne).vertices) := rfl

@[simp, grind =] theorem isUsedVertex_iff_routeVertices (N : NetworkGraph V) (v : V) :
    isUsedVertex N v ↔
      v ∈ N.boundary ∨ ∃ b₁ ∈ N.boundary, ∃ b₂ ∈ N.boundary, v ∈ N.routeVertices b₁ b₂ := by
  rw [isUsedVertex_def]; refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b₁, b₂, hb₁, hb₂, hne, hv⟩
    exact ⟨b₁, hb₁, b₂, hb₂, by rwa [N.routeVertices_eq hb₁ hb₂ hne]⟩
  · rintro ⟨b₁, _, b₂, _, hv⟩
    rw [N.routeVertices_def] at hv
    split_ifs at hv with h
    · exact ⟨b₁, b₂, h.1, h.2.1, h.2.2, hv⟩
    · simp at hv

instance instDecidablePredIsUsedVertex (N : NetworkGraph V) :
    DecidablePred (isUsedVertex N) := fun v ↦
  decidable_of_iff _ (isUsedVertex_iff_routeVertices N v).symm

/-- Subtype of used vertices of `N`: boundary vertices and vertices lying on some routing path. -/
abbrev UsedVertex (N : NetworkGraph V) : Type u := {v : V // isUsedVertex N v}

/-- Lift a list of used vertices of `N` into `List (UsedVertex N)`. -/
def liftUsedList (N : NetworkGraph V) :
    ∀ (l : List V), (∀ v ∈ l, isUsedVertex N v) → List (UsedVertex N)
  | [], _ => []
  | v :: vs, hv =>
    ⟨v, hv v List.mem_cons_self⟩ :: liftUsedList N vs (fun w hw ↦ hv w (List.mem_cons_of_mem v hw))

theorem liftUsedList_map_val (N : NetworkGraph V) :
    ∀ (l : List V) (hv : ∀ v ∈ l, isUsedVertex N v), (liftUsedList N l hv).map Subtype.val = l
  | [], _ => rfl
  | v :: vs, hv => by simp [liftUsedList, liftUsedList_map_val N vs]

/-- Lifted used-vertex list of a route of `N`. -/
def usedRouteList (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) : List (UsedVertex N) :=
  liftUsedList N (N.route hb₁ hb₂ hne).vertices (fun _ hv ↦ Or.inr ⟨b₁, b₂, hb₁, hb₂, hne, hv⟩)

theorem usedRouteList_map_val (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (usedRouteList N hb₁ hb₂ hne).map Subtype.val = (N.route hb₁ hb₂ hne).vertices :=
  liftUsedList_map_val N _ _

theorem usedRouteList_isChain (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List.IsChain (fun u v : UsedVertex N ↦ N.IsUsedEdge u.1 v.1) (usedRouteList N hb₁ hb₂ hne) :=
  isChain_iff_forall_mem_pathArcs.2 fun e he ↦ ⟨b₁, b₂, hb₁, hb₂, hne, by
    rw [← usedRouteList_map_val N hb₁ hb₂ hne, pathArcs_map]; exact List.mem_map.2 ⟨e, he, rfl⟩⟩

theorem usedRouteList_head? (N : NetworkGraph V) {b₁ b₂ : UsedVertex N}
    (hb₁ : b₁.1 ∈ N.boundary) (hb₂ : b₂.1 ∈ N.boundary) (hne : b₁.1 ≠ b₂.1) :
    (usedRouteList N hb₁ hb₂ hne).head? = some b₁ := by
  have hh := N.route_vertices_head? hb₁ hb₂ hne
  rw [← usedRouteList_map_val N hb₁ hb₂ hne, List.head?_map] at hh
  cases hl : usedRouteList N hb₁ hb₂ hne with
  | nil => simp [hl] at hh
  | cons _ _ =>
    simp only [hl, List.head?_cons, Option.map_some, Option.some.injEq] at hh; simp [Subtype.ext hh]

theorem usedRouteList_getLast? (N : NetworkGraph V) {b₁ b₂ : UsedVertex N}
    (hb₁ : b₁.1 ∈ N.boundary) (hb₂ : b₂.1 ∈ N.boundary) (hne : b₁.1 ≠ b₂.1) :
    (usedRouteList N hb₁ hb₂ hne).getLast? = some b₂ := by
  have hl := N.route_vertices_getLast? hb₁ hb₂ hne
  rw [← usedRouteList_map_val N hb₁ hb₂ hne, List.getLast?_map, ← List.head?_reverse] at hl
  cases hr : (usedRouteList N hb₁ hb₂ hne).reverse with
  | nil => simp [hr] at hl
  | cons _ _ =>
    simp only [hr, List.head?_cons, Option.map_some, Option.some.injEq] at hl
    rw [← List.head?_reverse, hr, List.head?_cons, Option.some.injEq]; exact Subtype.ext hl

theorem usedRouteList_nodup (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) : (usedRouteList N hb₁ hb₂ hne).Nodup :=
  (usedRouteList_map_val N hb₁ hb₂ hne ▸ N.route_vertices_nodup hb₁ hb₂ hne).of_map Subtype.val

/-- Step 1 of cleaning: remove all unused edges (and isolated unused internal vertices) from `N`,
retaining only arcs traversed by at least one routing path. -/
def removeUnused (N : NetworkGraph V) : NetworkGraph (UsedVertex N) where
  graph := ⟨fun u v ↦ N.IsUsedEdge u.1 v.1⟩
  loopless := fun u ⟨_, _, hb₁, hb₂, hne, he⟩ ↦ N.loopless u.1 (N.route_arcs_adj hb₁ hb₂ hne he)
  weight u v := N.weight u.1 v.1
  weight_pos := fun {_ _} ⟨_, _, hb₁, hb₂, hne, he⟩ ↦ N.route_arcs_weight_pos hb₁ hb₂ hne he
  boundary := Finset.univ.filter fun u : UsedVertex N ↦ u.1 ∈ N.boundary
  route := fun {_ _} hb₁ hb₂ hne ↦ (mkWalkOfList ⟨fun u v ↦ N.IsUsedEdge u.1 v.1⟩
    (usedRouteList N (Finset.mem_filter.1 hb₁).2 (Finset.mem_filter.1 hb₂).2
      (Subtype.coe_ne_coe.2 hne))
    (usedRouteList_isChain N _ _ _) (usedRouteList_head? N _ _ _)
    (usedRouteList_getLast? N _ _ _)).1
  route_isPath := fun {_ _} _ _ _ ↦ by
    rw [TauCeti.ArrowWalk.isPath_def, (mkWalkOfList _ _ _ _ _).2]; exact usedRouteList_nodup N _ _ _
  route_no_internal_boundary := fun {_ _} hb₁ hb₂ hne x hx hxB ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2] at hx
    have hx' : x.1 ∈ (N.route (Finset.mem_filter.1 hb₁).2 (Finset.mem_filter.1 hb₂).2
        (Subtype.coe_ne_coe.2 hne)).vertices := by
      rw [← usedRouteList_map_val]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    rcases N.route_no_internal_boundary _ _ _ hx' (Finset.mem_filter.1 hxB).2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  source_tree_consistent := fun {_ _ _} hb hb₁ hb₂ h₁ h₂ ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
    refine pathsIntersectConnected_of_map Subtype.val_injective ?_
    rw [usedRouteList_map_val, usedRouteList_map_val]
    exact N.source_tree_consistent (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hb₁).2
      (Finset.mem_filter.1 hb₂).2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂)
  receiver_tree_consistent := fun {_ _ _} hb hb₁ hb₂ h₁ h₂ ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
    refine pathsIntersectConnected_of_map Subtype.val_injective ?_
    rw [usedRouteList_map_val, usedRouteList_map_val]
    exact N.receiver_tree_consistent (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hb₁).2
      (Finset.mem_filter.1 hb₂).2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂)

@[simp, grind =] theorem mem_removeUnused_boundary_iff (N : NetworkGraph V) (u : UsedVertex N) :
    u ∈ (removeUnused N).boundary ↔ u.1 ∈ N.boundary := by
  change u ∈ Finset.univ.filter (fun w : UsedVertex N ↦ w.1 ∈ N.boundary) ↔ u.1 ∈ N.boundary; simp

/-- Canonical boundary bijection between `N` and `removeUnused N`. -/
def removeUnusedBoundaryEquiv (N : NetworkGraph V) :
    {b // b ∈ N.boundary} ≃ {b // b ∈ (removeUnused N).boundary} where
  toFun b := ⟨⟨b.1, Or.inl b.2⟩, (mem_removeUnused_boundary_iff N _).2 b.2⟩
  invFun b := ⟨b.1.1, (mem_removeUnused_boundary_iff N b.1).1 b.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

@[simp] theorem removeUnusedBoundaryEquiv_coe (N : NetworkGraph V) (b : {b // b ∈ N.boundary}) :
    (removeUnusedBoundaryEquiv N b).1.1 = b.1 := rfl

theorem removeUnused_route_vertices_map (N : NetworkGraph V) {b₁ b₂ : UsedVertex N}
    (hb₁ : b₁ ∈ (removeUnused N).boundary) (hb₂ : b₂ ∈ (removeUnused N).boundary) (hne : b₁ ≠ b₂) :
    ((removeUnused N).route hb₁ hb₂ hne).vertices.map Subtype.val =
      (N.route ((mem_removeUnused_boundary_iff N b₁).1 hb₁)
        ((mem_removeUnused_boundary_iff N b₂).1 hb₂) (Subtype.coe_ne_coe.2 hne)).vertices := by
  change ((mkWalkOfList _ _ _ _ _).1).vertices.map Subtype.val = _
  rw [(mkWalkOfList _ _ _ _ _).2, usedRouteList_map_val]

/-- Every edge of `removeUnused N` is traversed by at least one routing path. -/
theorem removeUnused_noUnusedEdges (N : NetworkGraph V) : (removeUnused N).NoUnusedEdges := by
  rw [NetworkGraph.noUnusedEdges_def]; rintro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
  have hune : (⟨b₁, Or.inl hb₁⟩ : UsedVertex N) ≠ ⟨b₂, Or.inl hb₂⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  refine ⟨⟨b₁, Or.inl hb₁⟩, ⟨b₂, Or.inl hb₂⟩, (mem_removeUnused_boundary_iff N _).2 hb₁,
    (mem_removeUnused_boundary_iff N _).2 hb₂, hune, ?_⟩
  have he' : (u.1, v.1) ∈ pathArcs
      (((removeUnused N).route ((mem_removeUnused_boundary_iff N _).2 hb₁)
        ((mem_removeUnused_boundary_iff N _).2 hb₂) hune).vertices.map Subtype.val) := by
    rw [removeUnused_route_vertices_map]; exact he
  rw [pathArcs_map, List.mem_map] at he'; obtain ⟨⟨a, b⟩, hab, hp⟩ := he'
  rwa [← Subtype.ext (Prod.mk.inj hp).1, ← Subtype.ext (Prod.mk.inj hp).2]

/-- `removeUnused N` has no isolated internal vertices. -/
theorem removeUnused_hasNoIsolatedInternal (N : NetworkGraph V) :
    (removeUnused N).HasNoIsolatedInternal := by
  rw [NetworkGraph.hasNoIsolatedInternal_def]; intro x hx
  rw [NetworkGraph.mem_internalVertices_iff, mem_removeUnused_boundary_iff] at hx
  rcases x.2 with hxB | ⟨b₁, b₂, hb₁, hb₂, hne, hxmem⟩
  · exact (hx hxB).elim
  · obtain ⟨p, s, hl⟩ := List.append_of_mem hxmem
    have hp_ne : p ≠ [] := by
      rintro rfl; have hh := N.route_vertices_head? hb₁ hb₂ hne
      rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
      exact hx (hh ▸ hb₁)
    have harc : (p.getLast hp_ne, x.1) ∈ pathArcs (N.route hb₁ hb₂ hne).vertices :=
      mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s, by
        rw [hl]; conv_lhs =>
          rw [(List.dropLast_append_getLast hp_ne).symm, List.append_assoc, List.singleton_append]⟩
    exact Or.inl ⟨⟨p.getLast hp_ne, Or.inr ⟨b₁, b₂, hb₁, hb₂, hne, (mem_of_mem_pathArcs harc).1⟩⟩,
      ⟨b₁, b₂, hb₁, hb₂, hne, harc⟩⟩

/-- `removeUnused N` has the same Path Correlation Data as `N`. -/
theorem removeUnused_samePCD (N : NetworkGraph V) :
    N.SamePCD (removeUnused N) (removeUnusedBoundaryEquiv N) := by
  have hwl : ∀ l : List (UsedVertex N),
      pathLength (removeUnused N).weight l = pathLength N.weight (l.map Subtype.val) :=
    fun l ↦ (pathLength_map N.weight Subtype.val l).symm
  rw [NetworkGraph.samePCD_def]; refine ⟨fun b₁ b₂ ↦ ?_, fun b b₁ b₂ ↦ ?_, fun b₁ b₂ b ↦ ?_⟩
  · by_cases h : b₁ = b₂
    · subst h; simp
    · rw [N.routeLength_eq b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h),
        (removeUnused N).routeLength_eq (removeUnusedBoundaryEquiv N b₁).2
          (removeUnusedBoundaryEquiv N b₂).2
          (fun heq ↦ h ((removeUnusedBoundaryEquiv N).injective (Subtype.ext heq))),
        hwl, removeUnused_route_vertices_map]; rfl
  · by_cases h₁ : b = b₁
    · subst h₁; simp [NetworkGraph.pcdSource_def]
    · by_cases h₂ : b = b₂
      · subst h₂; simp [NetworkGraph.pcdSource_def]
      · rw [N.pcdSource_eq b.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂),
          (removeUnused N).pcdSource_eq (removeUnusedBoundaryEquiv N b).2
            (removeUnusedBoundaryEquiv N b₁).2 (removeUnusedBoundaryEquiv N b₂).2
            (fun heq ↦ h₁ ((removeUnusedBoundaryEquiv N).injective (Subtype.ext heq)))
            (fun heq ↦ h₂ ((removeUnusedBoundaryEquiv N).injective (Subtype.ext heq))),
          hwl, ← commonPrefix_map (Subtype.val_injective : Function.Injective
            (Subtype.val : UsedVertex N → V)),
          removeUnused_route_vertices_map, removeUnused_route_vertices_map]; rfl
  · by_cases h₁ : b₁ = b
    · subst h₁; simp [NetworkGraph.pcdReceiver_def]
    · by_cases h₂ : b₂ = b
      · subst h₂; simp [NetworkGraph.pcdReceiver_def]
      · rw [N.pcdReceiver_eq b₁.2 b₂.2 b.2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂),
          (removeUnused N).pcdReceiver_eq (removeUnusedBoundaryEquiv N b₁).2
            (removeUnusedBoundaryEquiv N b₂).2 (removeUnusedBoundaryEquiv N b).2
            (fun heq ↦ h₁ ((removeUnusedBoundaryEquiv N).injective (Subtype.ext heq)))
            (fun heq ↦ h₂ ((removeUnusedBoundaryEquiv N).injective (Subtype.ext heq))),
          hwl, ← commonSuffix_map (Subtype.val_injective : Function.Injective
            (Subtype.val : UsedVertex N → V)),
          removeUnused_route_vertices_map, removeUnused_route_vertices_map]; rfl

/-- `removeUnused N` preserves all-pairs tree consistency. -/
theorem removeUnused_isAllPairsTreeConsistent (N : NetworkGraph V)
    (hall : N.IsAllPairsTreeConsistent) : (removeUnused N).IsAllPairsTreeConsistent := by
  rw [NetworkGraph.isAllPairsTreeConsistent_def]; intro _ _ _ _ _ _ _ _ _ _
  refine pathsIntersectConnected_of_map Subtype.val_injective ?_
  rw [removeUnused_route_vertices_map, removeUnused_route_vertices_map]; exact hall _ _ _ _ _ _

/-- `removeUnused N` preserves symmetric routing. -/
theorem removeUnused_hasSymmetricRouting (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    (removeUnused N).HasSymmetricRouting := by
  rw [NetworkGraph.hasSymmetricRouting_def] at hsym ⊢; refine ⟨?_, ?_⟩
  · rw [Digraph.isSymmetric_iff]; rintro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
    refine ⟨b₂, b₁, hb₂, hb₁, hne.symm, ?_⟩
    rw [hsym.2 hb₁ hb₂ hne, pathArcs_reverse, List.mem_map]
    exact ⟨(u.1, v.1), List.mem_reverse.2 he, rfl⟩
  · intro _ _ _ _ _
    apply (List.map_injective_iff (f := (Subtype.val : UsedVertex N → V))).2 Subtype.val_injective
    rw [List.map_reverse, removeUnused_route_vertices_map, removeUnused_route_vertices_map]
    exact hsym.2 _ _ _

end RemoveUnused

end Papers.arxiv_1804_04574
