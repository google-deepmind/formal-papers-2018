module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.SymmSplitting
public import Papers.arxiv_1804_04574.TrivialSuppression
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Symmetric Trivial-Vertex Suppression and Clean Network Construction

This module formalizes Step 3 of symmetric graph cleaning (`symmCleanedNetwork`), suppressing
symmetric-trivial internal vertices (`outDegree ≤ 2`) of
`symmSplitNetwork (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)` while preserving
`HasSymmetricRouting`, `NoUnusedEdges`, `HasNoIsolatedInternal`, and non-separability
(`symmCleanedNetwork_not_isSymmSeparable`).

## Main declarations

- **Symmetric clean vertices, routes, and weights**: `symmCleanKeep`, `symmCleanKeep_eq_true_iff`,
  `SymmCleanVertex`, `symmCleanBoundary`, `symmSplitRouteN`, `symmCleanRouteList`,
  `symmCleanAdj`, `symmCleanWeight`, `symmCleanWeight_eq_pathLength`, `symmCleanWeight_pos`.
- **Symmetric cleaned network and properties**: `symmCleanedNetwork`, `symmCleanedBoundaryEquiv`,
  `symmCleanedNetwork_route_vertices`, `symmCleanedNetwork_hasSymmetricRouting`,
  `symmCleanedNetwork_noUnusedEdges`, `symmCleanedNetwork_hasNoIsolatedInternal`,
  `symmCleanedNetwork_not_isSymmSeparable`.

## Source correspondence

- `section4.tex` (`arXiv:1804.04574v2`, Section 4):
  - Symmetric-routing cleaning preserving `HasSymmetricRouting` (`symmCleanedNetwork`,
    `symmCleanedNetwork_hasSymmetricRouting`, `symmCleanedNetwork_noUnusedEdges`,
    `symmCleanedNetwork_not_isSymmSeparable`).

## Formalization notes

In `section2.tex` (Section 2.1, Definition 1), projecting suppressed segments back to `N`
(`symmClean_segment_proj_unique`) uses `N.IsAllPairsTreeConsistent`. See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section SymmetricTrivialSuppression

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma list_not_both_orders_symm {α : Type*} :
    ∀ {l p₁ m₁ s₁ p₂ m₂ s₂ : List α} {x y : α}, l.Nodup → x ≠ y →
      l = p₁ ++ x :: m₁ ++ y :: s₁ → l = p₂ ++ y :: m₂ ++ x :: s₂ → False
  | [], _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, [], _, _, _, _, _, hne, h1, h2 =>
    hne ((List.cons.inj h1).1.symm.trans (List.cons.inj h2).1)
  | _ :: _, [], _, _, _ :: _, _, _, _, _, hnd, _, h1, h2 => by
    obtain ⟨rfl, _⟩ := List.cons.inj h1; obtain ⟨_, ht⟩ := List.cons.inj h2
    exact (List.nodup_cons.1 hnd).1 (ht ▸ by simp)
  | _ :: _, _ :: _, _, _, [], _, _, _, _, hnd, _, h1, h2 => by
    obtain ⟨_, ht⟩ := List.cons.inj h1; obtain ⟨rfl, _⟩ := List.cons.inj h2
    exact (List.nodup_cons.1 hnd).1 (ht ▸ by simp)
  | _ :: _, _ :: _, _, _, _ :: _, _, _, _, _, hnd, hne, h1, h2 =>
    list_not_both_orders_symm (List.nodup_cons.1 hnd).2 hne
      (List.cons.inj h1).2 (List.cons.inj h2).2

private lemma nodup_suffix_middle_eq_symm {α : Type*} :
    ∀ {m₁ m₂ s₁ s₂ : List α} {y : α}, y ∉ m₁ → y ∉ m₂ →
      m₁ ++ y :: s₁ = m₂ ++ y :: s₂ → m₁ = m₂
  | [], [], _, _, _, _, _, _ => rfl
  | [], b :: _, _, _, _, _, hy₂, h =>
    absurd (List.cons.inj h).1 (fun hb ↦ hy₂ (hb ▸ List.mem_cons_self))
  | a :: _, [], _, _, _, hy₁, _, h =>
    absurd (List.cons.inj h).1.symm (fun ha ↦ hy₁ (ha ▸ List.mem_cons_self))
  | a :: _, b :: _, _, _, _, hy₁, hy₂, h => by
    obtain ⟨hab, ht⟩ := List.cons.inj h
    exact congrArg₂ List.cons hab (nodup_suffix_middle_eq_symm
      (fun hm ↦ hy₁ (List.mem_cons_of_mem _ hm))
      (fun hm ↦ hy₂ (List.mem_cons_of_mem _ hm)) ht)

private lemma list_eq_middle_of_nodup_symm {α : Type*} :
    ∀ {l p₁ m₁ s₁ p₂ m₂ s₂ : List α} {x y : α}, l.Nodup →
      l = p₁ ++ x :: m₁ ++ y :: s₁ → l = p₂ ++ x :: m₂ ++ y :: s₂ → m₁ = m₂
  | [], _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], m₁, _, [], m₂, _, _, y, hnd, h1, h2 => by
    obtain ⟨rfl, ht1⟩ := List.cons.inj h1; obtain ⟨_, ht2⟩ := List.cons.inj h2
    have hnd_t := (List.nodup_cons.1 hnd).2
    have hy1 : y ∉ m₁ := fun hy ↦
      (List.nodup_append.1 (ht1 ▸ hnd_t)).2.2 y hy y List.mem_cons_self rfl
    have hy2 : y ∉ m₂ := fun hy ↦
      (List.nodup_append.1 (ht2 ▸ hnd_t)).2.2 y hy y List.mem_cons_self rfl
    exact nodup_suffix_middle_eq_symm hy1 hy2 (ht1.symm.trans ht2)
  | _ :: _, [], _, _, _ :: _, _, _, _, _, hnd, h1, h2 => by
    obtain ⟨rfl, _⟩ := List.cons.inj h1; obtain ⟨_, ht⟩ := List.cons.inj h2
    exact absurd (ht ▸ by simp) (List.nodup_cons.1 hnd).1
  | _ :: _, _ :: _, _, _, [], _, _, _, _, hnd, h1, h2 => by
    obtain ⟨_, ht⟩ := List.cons.inj h1; obtain ⟨rfl, _⟩ := List.cons.inj h2
    exact absurd (ht ▸ by simp) (List.nodup_cons.1 hnd).1
  | _ :: _, _ :: _, _, _, _ :: _, _, _, _, _, hnd, h1, h2 =>
    list_eq_middle_of_nodup_symm (List.nodup_cons.1 hnd).2
      (List.cons.inj h1).2 (List.cons.inj h2).2

private lemma nodup_middle_eq_of_pic_symm {α : Type*} {l₁ l₂ p₁ m₁ s₁ p₂ m₂ s₂ : List α}
    {x y : α} (hnd₂ : l₂.Nodup) (hpic : PathsIntersectConnected l₁ l₂) (hne : x ≠ y)
    (hl₁ : l₁ = p₁ ++ x :: m₁ ++ y :: s₁) (hl₂ : l₂ = p₂ ++ x :: m₂ ++ y :: s₂) :
    m₁ = m₂ := by
  rcases hpic p₁ m₁ s₁ x y hl₁ (hl₂ ▸ by simp) (hl₂ ▸ by simp) with
    ⟨p₂', s₂', hl₂'⟩ | ⟨p₂', s₂', hl₂'⟩
  · exact list_eq_middle_of_nodup_symm hnd₂ hl₂' hl₂
  · exact (list_not_both_orders_symm hnd₂ hne hl₂ hl₂').elim

private lemma exists_segment_of_mem_pathArcs_filter_symm {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {u v : α}, (u, v) ∈ pathArcs (l.filter p) →
      ∃ pre m suf : List α,
        l = pre ++ u :: m ++ v :: suf ∧ p u = true ∧ p v = true ∧ ∀ x ∈ m, p x = false
  | [], _, _, h => by simp at h
  | h :: t, u, v, he => by
    by_cases hp : p h = true
    · rw [List.filter_cons_of_pos hp] at he
      cases htf : t.filter p with
      | nil => rw [htf] at he; simp [pathArcs] at he
      | cons w rest =>
        rw [htf, pathArcs, List.mem_cons] at he
        rcases he with hpair | he'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          obtain ⟨m, suf, ht_eq, hm_nil, _, hw⟩ :=
            exists_append_of_filter_eq_append p (A := []) (B := rest) htf
          refine ⟨[], m, suf, by simp [ht_eq], hp, hw, fun x hx ↦ ?_⟩
          have hx' := List.filter_eq_nil_iff.1 hm_nil x hx
          cases hpx : p x <;> simp_all
        · obtain ⟨pre, m, suf, ht_eq, hu, hv, hm⟩ :=
            exists_segment_of_mem_pathArcs_filter_symm p (htf ▸ he')
          exact ⟨h :: pre, m, suf, by simp [ht_eq], hu, hv, hm⟩
    · have hpf : p h = false := by cases hph : p h <;> simp_all
      rw [List.filter_cons_of_neg (by simp [hpf])] at he
      obtain ⟨pre, m, suf, ht_eq, hu, hv, hm⟩ := exists_segment_of_mem_pathArcs_filter_symm p he
      exact ⟨h :: pre, m, suf, by simp [ht_eq], hu, hv, hm⟩

/-- Boolean indicator selecting boundary vertices and non-symmetric-trivial internal vertices of
`symmSplitNetwork (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)`. -/
noncomputable def symmCleanKeep (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (z : SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) : Bool :=
  @decide ((symmSplitNetwork (removeUnused N)
      (removeUnused_hasSymmetricRouting N hsym)).IsSymmTrivialInternal z →
    z ∈ (symmSplitNetwork (removeUnused N)
      (removeUnused_hasSymmetricRouting N hsym)).boundary) (Classical.propDecidable _)

lemma symmCleanKeep_eq_true_iff (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (z : SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) :
    symmCleanKeep N hsym z = true ↔
      z ∈ (symmSplitNetwork (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym)).boundary ∨
      ¬ (symmSplitNetwork (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym)).IsSymmTrivialInternal z := by
  simp only [symmCleanKeep, decide_eq_true_iff, imp_iff_not_or, or_comm]

/-- Vertex type after removing unused edges/vertices, splitting symmetric-separable internal
vertices, and suppressing symmetric-trivial (`outDegree ≤ 2`) internal vertices. -/
abbrev SymmCleanVertex (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) : Type u :=
  {z : SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) //
    symmCleanKeep N hsym z = true}

noncomputable instance instFintypeSymmCleanVertex (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) : Fintype (SymmCleanVertex N hsym) :=
  Subtype.fintype _

noncomputable instance instDecidableEqSymmCleanVertex (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) : DecidableEq (SymmCleanVertex N hsym) :=
  inferInstanceAs (DecidableEq
    {z : SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) //
      symmCleanKeep N hsym z = true})

/-- Canonical boundary vertex embedding into `SymmCleanVertex N hsym`. -/
noncomputable def symmCleanBoundary (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (b : {b // b ∈ N.boundary}) : SymmCleanVertex N hsym :=
  ⟨(symmSplitBoundaryEquiv (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)
      (removeUnusedBoundaryEquiv N b)).1,
    (symmCleanKeep_eq_true_iff N hsym _).2 (Or.inl
      (symmSplitBoundaryEquiv (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)
        (removeUnusedBoundaryEquiv N b)).2)⟩

lemma symmCleanBoundary_inj {N : NetworkGraph V} {hsym : N.HasSymmetricRouting} :
    Function.Injective (symmCleanBoundary N hsym) :=
  fun _ _ h ↦ (removeUnusedBoundaryEquiv N).injective
    ((symmSplitBoundaryEquiv (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)).injective
      (Subtype.ext (congrArg (fun z : SymmCleanVertex N hsym ↦ z.1) h)))

/-- Lifted route list in `SymmSplitVertex (removeUnused N) _` between boundary vertices of `N`. -/
noncomputable def symmSplitRouteN (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List (SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) :=
  symmSplitRouteList (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)
    (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2 (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    (fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))

lemma symmSplitRouteN_def (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    symmSplitRouteN N hsym hb₁ hb₂ hne =
      symmSplitRouteList (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)
        (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2 (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
        (fun h ↦ hne (congrArg Subtype.val
          ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)))) := rfl

lemma symmSplitRouteN_reverse (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    symmSplitRouteN N hsym hb₂ hb₁ hne.symm = (symmSplitRouteN N hsym hb₁ hb₂ hne).reverse :=
  symmSplitRouteList_reverse (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) _ _ _

/-- Lifted route vertex list in `SymmCleanVertex N hsym` between distinct boundary vertices. -/
noncomputable def symmCleanRouteList (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List (SymmCleanVertex N hsym) :=
  liftByPred (symmCleanKeep N hsym) (symmSplitRouteN N hsym hb₁ hb₂ hne)

lemma symmCleanRouteList_map_val (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmCleanRouteList N hsym hb₁ hb₂ hne).map Subtype.val =
      (symmSplitRouteN N hsym hb₁ hb₂ hne).filter (symmCleanKeep N hsym) :=
  liftByPred_map_val _ _

lemma symmCleanRouteList_nodup (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmCleanRouteList N hsym hb₁ hb₂ hne).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [symmCleanRouteList_map_val]
  exact (symmSplitRouteList_nodup _ _ _ _ _).filter _

lemma symmCleanRouteList_reverse (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    symmCleanRouteList N hsym hb₂ hb₁ hne.symm =
      (symmCleanRouteList N hsym hb₁ hb₂ hne).reverse := by
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  rw [List.map_reverse, symmCleanRouteList_map_val, symmCleanRouteList_map_val,
    symmSplitRouteN_reverse N hsym hb₁ hb₂ hne, List.filter_reverse]

lemma symmCleanRouteList_head? (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmCleanRouteList N hsym hb₁ hb₂ hne).head? = some (symmCleanBoundary N hsym ⟨b₁, hb₁⟩) := by
  have hh := symmSplitRouteList_head? (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)
    (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2 (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    (fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
  change (symmSplitRouteN N hsym hb₁ hb₂ hne).head? = _ at hh
  cases hs : symmSplitRouteN N hsym hb₁ hb₂ hne with
  | nil => rw [hs] at hh; simp at hh
  | cons x t =>
    rw [hs] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
    have hx : symmCleanKeep N hsym x = true := hh ▸ (symmCleanBoundary N hsym ⟨b₁, hb₁⟩).2
    rw [symmCleanRouteList, hs, liftByPred_cons_pos hx, List.head?_cons, Option.some.injEq]
    exact Subtype.ext hh

lemma symmCleanRouteList_getLast? (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmCleanRouteList N hsym hb₁ hb₂ hne).getLast? =
      some (symmCleanBoundary N hsym ⟨b₂, hb₂⟩) := by
  have hl := symmSplitRouteList_getLast? (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)
    (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2 (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    (fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
  change (symmSplitRouteN N hsym hb₁ hb₂ hne).getLast? = _ at hl
  obtain ⟨init, x, hs⟩ := (List.eq_nil_or_concat (symmSplitRouteN N hsym hb₁ hb₂ hne)).resolve_left
    (fun h0 ↦ by rw [h0] at hl; simp at hl)
  rw [List.concat_eq_append] at hs
  rw [hs, List.getLast?_concat, Option.some.injEq] at hl
  have hx : symmCleanKeep N hsym x = true := hl ▸ (symmCleanBoundary N hsym ⟨b₂, hb₂⟩).2
  have hnil : liftByPred (symmCleanKeep N hsym) [] = [] := rfl
  rw [symmCleanRouteList, hs, liftByPred_append, liftByPred_cons_pos hx, hnil, List.getLast?_concat,
    Option.some.injEq]
  exact Subtype.ext hl

/-- Directed adjacency after suppressing symmetric-trivial internal vertices. -/
def symmCleanAdj (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (u v : SymmCleanVertex N hsym) : Prop :=
  ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
    (u, v) ∈ pathArcs (symmCleanRouteList N hsym hb₁ hb₂ hne)

theorem symmCleanAdj_of_split_segment {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {b₁ b₂ : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hcne : b₁ ≠ b₂}
    {p m s : List (SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym))}
    {u v : SymmCleanVertex N hsym}
    (hl : symmSplitRouteN N hsym hb₁ hb₂ hcne = p ++ u.1 :: m ++ v.1 :: s)
    (hm : ∀ x ∈ m, symmCleanKeep N hsym x = false) : symmCleanAdj N hsym u v := by
  refine ⟨b₁, b₂, hb₁, hb₂, hcne, ?_⟩
  have hm_nil : m.filter (symmCleanKeep N hsym) = [] :=
    List.filter_eq_nil_iff.2 fun x hx ↦ by rw [hm x hx]; exact Bool.false_ne_true
  have harc : (u.1, v.1) ∈
      pathArcs ((symmSplitRouteN N hsym hb₁ hb₂ hcne).filter (symmCleanKeep N hsym)) := by
    rw [hl, List.filter_append, List.filter_append, List.filter_cons_of_pos u.2, hm_nil,
      List.filter_cons_of_pos v.2]
    exact mem_pathArcs_iff_exists_append.2
      ⟨p.filter (symmCleanKeep N hsym), s.filter (symmCleanKeep N hsym), by
        simp [List.append_assoc]⟩
  rw [← symmCleanRouteList_map_val, pathArcs_map, List.mem_map] at harc
  obtain ⟨⟨a₁, a₂⟩, hmem, hpair⟩ := harc
  obtain ⟨ha₁, ha₂⟩ := Prod.mk.inj hpair
  rwa [← Subtype.ext ha₁, ← Subtype.ext ha₂]

lemma symmCleanAdj_exists_segment {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {u v : SymmCleanVertex N hsym} (h : symmCleanAdj N hsym u v) :
    ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
      (pre m suf : List (SymmSplitVertex (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym))),
      symmSplitRouteN N hsym hb₁ hb₂ hne = pre ++ u.1 :: m ++ v.1 :: suf ∧
      ∀ x ∈ m, symmCleanKeep N hsym x = false := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := h
  have he' : (u.1, v.1) ∈
      pathArcs ((symmSplitRouteN N hsym hb₁ hb₂ hne).filter (symmCleanKeep N hsym)) := by
    rw [← symmCleanRouteList_map_val, pathArcs_map, List.mem_map]; exact ⟨(u, v), he, rfl⟩
  obtain ⟨pre, m, suf, hl, _, _, hm⟩ :=
    exists_segment_of_mem_pathArcs_filter_symm (symmCleanKeep N hsym) he'
  exact ⟨b₁, b₂, hb₁, hb₂, hne, pre, m, suf, hl, hm⟩

private lemma symmSplitProj_ne_of_clean_segment {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {b₁ b₂ : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hne : b₁ ≠ b₂}
    {pre m suf u v}
    (hl : symmSplitRouteN N hsym hb₁ hb₂ hne = pre ++ u :: m ++ v :: suf) :
    symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) u ≠
      symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) v := by
  intro heq
  have hnd : (symmSplitRouteN N hsym hb₁ hb₂ hne).Nodup :=
    symmSplitRouteList_nodup (removeUnused N) _ _ _ _
  rw [hl, List.append_assoc] at hnd
  have huv : u ≠ v := fun h ↦ by
    subst h
    have hnd2 := (List.nodup_append.1 hnd).2.1
    rw [List.cons_append] at hnd2
    exact (List.nodup_cons.1 hnd2).1 (List.mem_append_right _ List.mem_cons_self)
  have hu_mem : u ∈ symmSplitRouteN N hsym hb₁ hb₂ hne := hl ▸ by simp
  have hv_mem : v ∈ symmSplitRouteN N hsym hb₁ hb₂ hne := hl ▸ by simp
  rw [symmSplitRouteN_def, symmSplitRouteList_def, List.mem_map] at hu_mem hv_mem
  obtain ⟨xu, hxu, rfl⟩ := hu_mem; obtain ⟨xv, hxv, rfl⟩ := hv_mem
  have hxu_eq : xu = xv :=
    (symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ hxu).symm.trans
      (heq.trans (symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ hxv))
  exact huv (congrArg _ hxu_eq)

theorem symmClean_segment_proj_unique {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    (hall : N.IsAllPairsTreeConsistent)
    {b₁ b₂ b₁' b₂' : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary}
    {hb₁' : b₁' ∈ N.boundary} {hb₂' : b₂' ∈ N.boundary} {hne : b₁ ≠ b₂} {hne' : b₁' ≠ b₂'}
    {pre₁ m₁ suf₁ pre₂ m₂ suf₂ : List (SymmSplitVertex (removeUnused N)
      (removeUnused_hasSymmetricRouting N hsym))}
    {u v : SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)}
    (hl₁ : symmSplitRouteN N hsym hb₁ hb₂ hne = pre₁ ++ u :: m₁ ++ v :: suf₁)
    (hl₂ : symmSplitRouteN N hsym hb₁' hb₂' hne' = pre₂ ++ u :: m₂ ++ v :: suf₂) :
    m₁.map (symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) =
      m₂.map (symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) := by
  let N₁ := removeUnused N
  have hmap₁ := congrArg (List.map (symmSplitProj N₁ (removeUnused_hasSymmetricRouting N hsym))) hl₁
  have hmap₂ := congrArg (List.map (symmSplitProj N₁ (removeUnused_hasSymmetricRouting N hsym))) hl₂
  rw [symmSplitRouteN_def, symmSplitRouteList_map_proj] at hmap₁ hmap₂
  simp only [List.map_append, List.map_cons] at hmap₁ hmap₂
  exact nodup_middle_eq_of_pic_symm (N₁.route_vertices_nodup _ _ _)
    (removeUnused_isAllPairsTreeConsistent N hall _ _ _ _ _ _)
    (symmSplitProj_ne_of_clean_segment hl₁) hmap₁ hmap₂

/-- Edge weight after suppressing symmetric-trivial internal vertices: sum of edge weights along
the unique suppressed `symmSplitNetwork (removeUnused N)` segment between `u` and `v`. -/
noncomputable def symmCleanWeight (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (_hall : N.IsAllPairsTreeConsistent) (u v : SymmCleanVertex N hsym) : ℝ := by
  classical
  exact if h : symmCleanAdj N hsym u v then
    let hex := symmCleanAdj_exists_segment h
    let m := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    pathLength (symmSplitNetwork (removeUnused N)
      (removeUnused_hasSymmetricRouting N hsym)).weight (u.1 :: m ++ [v.1])
  else 1

private lemma symmCleanWeight_spec (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) {u v : SymmCleanVertex N hsym}
    (hadj : symmCleanAdj N hsym u v) :
    ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
      (pre m suf : List (SymmSplitVertex (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym))),
      symmSplitRouteN N hsym hb₁ hb₂ hne = pre ++ u.1 :: m ++ v.1 :: suf ∧
      symmCleanWeight N hsym hall u v = pathLength (symmSplitNetwork (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym)).weight (u.1 :: m ++ [v.1]) := by
  classical
  have h1 := (symmCleanAdj_exists_segment hadj).choose_spec
  have h2 := h1.choose_spec
  have h3 := h2.choose_spec
  have h4 := h3.choose_spec
  have h5 := h4.choose_spec
  have h6 := h5.choose_spec
  have h7 := h6.choose_spec
  refine ⟨_, _, _, _, _, _, _, _, h7.choose_spec.1, ?_⟩
  simp only [symmCleanWeight, dite_eq_left hadj]

lemma symmCleanWeight_eq_pathLength (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent)
    {b₁ b₂ : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hne : b₁ ≠ b₂}
    {pre m suf : List (SymmSplitVertex (removeUnused N)
      (removeUnused_hasSymmetricRouting N hsym))}
    {u v : SymmCleanVertex N hsym}
    (hl : symmSplitRouteN N hsym hb₁ hb₂ hne = pre ++ u.1 :: m ++ v.1 :: suf)
    (hm : ∀ x ∈ m, symmCleanKeep N hsym x = false) :
    symmCleanWeight N hsym hall u v = pathLength (symmSplitNetwork (removeUnused N)
      (removeUnused_hasSymmetricRouting N hsym)).weight (u.1 :: m ++ [v.1]) := by
  obtain ⟨_, _, _, _, _, _, m', _, hl', hw⟩ :=
    symmCleanWeight_spec N hsym hall (symmCleanAdj_of_split_segment hl hm)
  rw [hw]
  have hwl : ∀ l : List (SymmSplitVertex (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym)),
      pathLength (symmSplitNetwork (removeUnused N)
          (removeUnused_hasSymmetricRouting N hsym)).weight l =
        pathLength (removeUnused N).weight
          (l.map (symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym))) :=
    fun l ↦ (pathLength_map (removeUnused N).weight
      (symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) l).symm
  rw [hwl, hwl]
  simp only [List.map_cons, List.map_append, symmClean_segment_proj_unique hall hl' hl]

lemma symmCleanWeight_pos (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) (u v : SymmCleanVertex N hsym) :
    0 < symmCleanWeight N hsym hall u v := by
  classical
  by_cases hadj : symmCleanAdj N hsym u v
  · obtain ⟨b₁, b₂, hb₁, hb₂, hne, pre, m, suf, hl, hm⟩ := symmCleanAdj_exists_segment hadj
    rw [symmCleanWeight_eq_pathLength N hsym hall hl hm]
    refine pathLength_pos_of_length_ge_two (by simp) fun e he ↦ ?_
    have he' : e ∈ pathArcs (symmSplitRouteN N hsym hb₁ hb₂ hne) := by
      rw [hl, show pre ++ u.1 :: m ++ v.1 :: suf = pre ++ ((u.1 :: m ++ [v.1]) ++ suf) by
        simp [List.append_assoc]]
      exact pathArcs_subset_of_suffix ⟨pre, rfl⟩ (pathArcs_subset_of_prefix ⟨suf, rfl⟩ he)
    have h1 := (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2
    have h2 := (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    have h12 : (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).1 ≠
        (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).1 :=
      fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)))
    exact (removeUnused N).route_arcs_weight_pos h1 h2 h12
      (by
        rw [← symmSplitRouteList_map_proj _ (removeUnused_hasSymmetricRouting N hsym),
          pathArcs_map]
        exact List.mem_map.2 ⟨e, he', rfl⟩)
  · simp [symmCleanWeight, dite_eq_right hadj]

/-- Boundary finset of `symmCleanedNetwork N hsym hall`. -/
noncomputable def symmCleanBoundaryFinset (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    Finset (SymmCleanVertex N hsym) :=
  Finset.univ.image (symmCleanBoundary N hsym)

@[simp] lemma mem_symmCleanBoundaryFinset_iff (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (u : SymmCleanVertex N hsym) :
    u ∈ symmCleanBoundaryFinset N hsym ↔
      ∃ b : {b // b ∈ N.boundary}, u = symmCleanBoundary N hsym b := by
  simp only [symmCleanBoundaryFinset, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Extract the boundary witness of `symmCleanBoundaryFinset N hsym` for a member vertex. -/
noncomputable def extractSymmCleanBoundary (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {u : SymmCleanVertex N hsym} (hu : u ∈ symmCleanBoundaryFinset N hsym) :
    {b : {b // b ∈ N.boundary} // u = symmCleanBoundary N hsym b} :=
  ⟨Classical.choose ((mem_symmCleanBoundaryFinset_iff N hsym u).1 hu),
    Classical.choose_spec ((mem_symmCleanBoundaryFinset_iff N hsym u).1 hu)⟩

/-- Symmetric-compliant network graph obtained by cleaning `N`: removing unused edges/vertices,
splitting symmetric-separable internal vertices, and suppressing symmetric-trivial (`outDegree ≤ 2`)
internal vertices. -/
noncomputable def symmCleanedNetwork (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) : NetworkGraph (SymmCleanVertex N hsym) where
  graph := ⟨symmCleanAdj N hsym⟩
  loopless u h := by
    obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := h
    obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 he
    have hnd := hl ▸ symmCleanRouteList_nodup N hsym hb₁ hb₂ hne
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 List.mem_cons_self
  weight := symmCleanWeight N hsym hall
  weight_pos := fun {_ _} _ ↦ symmCleanWeight_pos N hsym hall _ _
  boundary := symmCleanBoundaryFinset N hsym
  route {u₁ u₂} hu₁ hu₂ hne :=
    let b₁ := (extractSymmCleanBoundary N hsym hu₁).1
    let b₂ := (extractSymmCleanBoundary N hsym hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ by
      apply hne
      rw [(extractSymmCleanBoundary N hsym hu₁).2, (extractSymmCleanBoundary N hsym hu₂).2]
      exact congrArg (symmCleanBoundary N hsym) (Subtype.ext h)
    have hl : (symmCleanRouteList N hsym b₁.2 b₂.2 hb₁₂).IsChain (symmCleanAdj N hsym) :=
      isChain_iff_forall_mem_pathArcs.2 fun _ he ↦ ⟨b₁.1, b₂.1, b₁.2, b₂.2, hb₁₂, he⟩
    have hh : (symmCleanRouteList N hsym b₁.2 b₂.2 hb₁₂).head? = some u₁ := by
      rw [symmCleanRouteList_head?]
      exact congrArg some (extractSymmCleanBoundary N hsym hu₁).2.symm
    have hlast : (symmCleanRouteList N hsym b₁.2 b₂.2 hb₁₂).getLast? = some u₂ := by
      rw [symmCleanRouteList_getLast?]
      exact congrArg some (extractSymmCleanBoundary N hsym hu₂).2.symm
    (mkWalkOfList ⟨symmCleanAdj N hsym⟩ (symmCleanRouteList N hsym b₁.2 b₂.2 hb₁₂)
      hl hh hlast).1
  route_isPath {u₁ u₂} hu₁ hu₂ hne := by
    rw [TauCeti.ArrowWalk.isPath_def, (mkWalkOfList _ _ _ _ _).2]
    exact symmCleanRouteList_nodup N hsym _ _ _
  route_no_internal_boundary {u₁ u₂} hu₁ hu₂ hne x hx hxB := by
    let b₁ := (extractSymmCleanBoundary N hsym hu₁).1
    let b₂ := (extractSymmCleanBoundary N hsym hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ by
      apply hne
      rw [(extractSymmCleanBoundary N hsym hu₁).2, (extractSymmCleanBoundary N hsym hu₂).2]
      exact congrArg (symmCleanBoundary N hsym) (Subtype.ext h)
    rw [(mkWalkOfList _ _ _ _ _).2] at hx
    obtain ⟨b, rfl⟩ := (mem_symmCleanBoundaryFinset_iff N hsym x).1 hxB
    have hx' : b.1 ∈ (N.route b₁.2 b₂.2 hb₁₂).vertices := by
      have h1 : (symmCleanBoundary N hsym b).1 ∈
          (symmSplitRouteN N hsym b₁.2 b₂.2 hb₁₂).filter (symmCleanKeep N hsym) := by
        rw [← symmCleanRouteList_map_val]
        exact List.mem_map.2 ⟨symmCleanBoundary N hsym b, hx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := List.mem_map.1 (List.mem_filter.1 h1).1
      have hy_val : y = (removeUnusedBoundaryEquiv N b).1 := by
        have hp := congrArg
          (symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)) hy_eq
        rw [symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ hy] at hp; exact hp
      have hne_u : (removeUnusedBoundaryEquiv N ⟨b₁.1, b₁.2⟩).1 ≠
          (removeUnusedBoundaryEquiv N ⟨b₂.1, b₂.2⟩).1 := fun h ↦
        hb₁₂ (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)))
      have hrem := removeUnused_route_vertices_map N
        (removeUnusedBoundaryEquiv N ⟨b₁.1, b₁.2⟩).2
        (removeUnusedBoundaryEquiv N ⟨b₂.1, b₂.2⟩).2 hne_u
      have hy_mem : b.1 ∈ (N.route
          ((mem_removeUnused_boundary_iff N _).1 (removeUnusedBoundaryEquiv N ⟨b₁.1, b₁.2⟩).2)
          ((mem_removeUnused_boundary_iff N _).1 (removeUnusedBoundaryEquiv N ⟨b₂.1, b₂.2⟩).2)
          (Subtype.coe_ne_coe.2 hne_u)).vertices := by
        rw [← hrem]; exact List.mem_map.2 ⟨y, hy, congrArg Subtype.val hy_val⟩
      have hrc : (N.route
          ((mem_removeUnused_boundary_iff N _).1 (removeUnusedBoundaryEquiv N ⟨b₁.1, b₁.2⟩).2)
          ((mem_removeUnused_boundary_iff N _).1 (removeUnusedBoundaryEquiv N ⟨b₂.1, b₂.2⟩).2)
          (Subtype.coe_ne_coe.2 hne_u)).vertices = (N.route b₁.2 b₂.2 hb₁₂).vertices :=
        N.route_vertices_congr rfl rfl _ _ _ b₁.2 b₂.2 hb₁₂
      rwa [hrc] at hy_mem
    rcases N.route_no_internal_boundary b₁.2 b₂.2 hb₁₂ hx' b.2 with h | h
    · exact Or.inl (((extractSymmCleanBoundary N hsym hu₁).2.trans
        (congrArg (symmCleanBoundary N hsym) (Subtype.ext h.symm))).symm)
    · exact Or.inr (((extractSymmCleanBoundary N hsym hu₂).2.trans
        (congrArg (symmCleanBoundary N hsym) (Subtype.ext h.symm))).symm)
  source_tree_consistent {u u₁ u₂} hu hu₁ hu₂ h₁ h₂ := by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
    refine pathsIntersectConnected_of_map Subtype.val_injective ?_
    rw [symmCleanRouteList_map_val, symmCleanRouteList_map_val]
    refine pathsIntersectConnected_filter (symmCleanKeep N hsym) ?_
    let N₁ := removeUnused N
    let hsym₁ := removeUnused_hasSymmetricRouting N hsym
    let b := removeUnusedBoundaryEquiv N (extractSymmCleanBoundary N hsym hu).1
    let b₁ := removeUnusedBoundaryEquiv N (extractSymmCleanBoundary N hsym hu₁).1
    let b₂ := removeUnusedBoundaryEquiv N (extractSymmCleanBoundary N hsym hu₂).1
    have h1' : b ≠ b₁ := fun heq ↦ h₁ (by
      rw [(extractSymmCleanBoundary N hsym hu).2, (extractSymmCleanBoundary N hsym hu₁).2]
      exact congrArg (symmCleanBoundary N hsym) ((removeUnusedBoundaryEquiv N).injective heq))
    have h2' : b ≠ b₂ := fun heq ↦ h₂ (by
      rw [(extractSymmCleanBoundary N hsym hu).2, (extractSymmCleanBoundary N hsym hu₂).2]
      exact congrArg (symmCleanBoundary N hsym) ((removeUnusedBoundaryEquiv N).injective heq))
    have hpic := (symmSplitNetwork N₁ hsym₁).source_tree_consistent
      (symmSplitBoundaryEquiv N₁ hsym₁ b).2 (symmSplitBoundaryEquiv N₁ hsym₁ b₁).2
      (symmSplitBoundaryEquiv N₁ hsym₁ b₂).2
      (fun h ↦ h1' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
      (fun h ↦ h2' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
    rwa [symmSplitNetwork_route_vertices N₁ hsym₁ h1',
      symmSplitNetwork_route_vertices N₁ hsym₁ h2'] at hpic
  receiver_tree_consistent {u u₁ u₂} hu hu₁ hu₂ h₁ h₂ := by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
    refine pathsIntersectConnected_of_map Subtype.val_injective ?_
    rw [symmCleanRouteList_map_val, symmCleanRouteList_map_val]
    refine pathsIntersectConnected_filter (symmCleanKeep N hsym) ?_
    let N₁ := removeUnused N
    let hsym₁ := removeUnused_hasSymmetricRouting N hsym
    let b := removeUnusedBoundaryEquiv N (extractSymmCleanBoundary N hsym hu).1
    let b₁ := removeUnusedBoundaryEquiv N (extractSymmCleanBoundary N hsym hu₁).1
    let b₂ := removeUnusedBoundaryEquiv N (extractSymmCleanBoundary N hsym hu₂).1
    have h1' : b₁ ≠ b := fun heq ↦ h₁ (by
      rw [(extractSymmCleanBoundary N hsym hu₁).2, (extractSymmCleanBoundary N hsym hu).2]
      exact congrArg (symmCleanBoundary N hsym) ((removeUnusedBoundaryEquiv N).injective heq))
    have h2' : b₂ ≠ b := fun heq ↦ h₂ (by
      rw [(extractSymmCleanBoundary N hsym hu₂).2, (extractSymmCleanBoundary N hsym hu).2]
      exact congrArg (symmCleanBoundary N hsym) ((removeUnusedBoundaryEquiv N).injective heq))
    have hpic := (symmSplitNetwork N₁ hsym₁).receiver_tree_consistent
      (symmSplitBoundaryEquiv N₁ hsym₁ b).2 (symmSplitBoundaryEquiv N₁ hsym₁ b₁).2
      (symmSplitBoundaryEquiv N₁ hsym₁ b₂).2
      (fun h ↦ h1' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
      (fun h ↦ h2' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
    rwa [symmSplitNetwork_route_vertices N₁ hsym₁ h1',
      symmSplitNetwork_route_vertices N₁ hsym₁ h2'] at hpic

@[simp] theorem mem_symmCleanedNetwork_boundary_iff (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent)
    (u : SymmCleanVertex N hsym) :
    u ∈ (symmCleanedNetwork N hsym hall).boundary ↔
      ∃ b : {b // b ∈ N.boundary}, u = symmCleanBoundary N hsym b :=
  mem_symmCleanBoundaryFinset_iff N hsym u

/-- Canonical boundary bijection between `N` and `symmCleanedNetwork N hsym hall`. -/
noncomputable def symmCleanedBoundaryEquiv (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) :
    {b // b ∈ N.boundary} ≃ {b // b ∈ (symmCleanedNetwork N hsym hall).boundary} where
  toFun b := ⟨symmCleanBoundary N hsym b, (mem_symmCleanedNetwork_boundary_iff N hsym hall _).2
    ⟨b, rfl⟩⟩
  invFun u :=
    ⟨(symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) u.1.1).1, by
      obtain ⟨b, hb⟩ := (mem_symmCleanedNetwork_boundary_iff N hsym hall u.1).1 u.2
      rw [hb]; exact b.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv u := by
    obtain ⟨b, hb⟩ := (mem_symmCleanedNetwork_boundary_iff N hsym hall u.1).1 u.2
    have hb_val :
        (symmSplitProj (removeUnused N) (removeUnused_hasSymmetricRouting N hsym) u.1.1).1 = b.1 :=
      by rw [hb]; rfl
    exact Subtype.ext (hb.symm ▸ congrArg (symmCleanBoundary N hsym) (Subtype.ext hb_val))

@[simp] theorem symmCleanedBoundaryEquiv_apply_coe (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent)
    (b : {b // b ∈ N.boundary}) :
    (symmCleanedBoundaryEquiv N hsym hall b).1 = symmCleanBoundary N hsym b := rfl

private lemma symmCleanRouteList_congr (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ b₁' b₂' : {b // b ∈ N.boundary}} (h₁ : b₁ = b₁') (h₂ : b₂ = b₂')
    (hne : b₁.1 ≠ b₂.1) (hne' : b₁'.1 ≠ b₂'.1) :
    symmCleanRouteList N hsym b₁.2 b₂.2 hne = symmCleanRouteList N hsym b₁'.2 b₂'.2 hne' := by
  subst h₁; subst h₂; rfl

theorem symmCleanedNetwork_route_vertices (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) {b₁ b₂ : {b // b ∈ N.boundary}} (hne : b₁ ≠ b₂) :
    ((symmCleanedNetwork N hsym hall).route (symmCleanedBoundaryEquiv N hsym hall b₁).2
      (symmCleanedBoundaryEquiv N hsym hall b₂).2
      (fun h ↦ hne ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)))).vertices =
      symmCleanRouteList N hsym b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) := by
  have hu₁ := (symmCleanedBoundaryEquiv N hsym hall b₁).2
  have hu₂ := (symmCleanedBoundaryEquiv N hsym hall b₂).2
  change (mkWalkOfList _ _ _ _ _).1.vertices = _
  rw [(mkWalkOfList _ _ _ _ _).2]
  have he₁ : (extractSymmCleanBoundary N hsym hu₁).1 = b₁ :=
    symmCleanBoundary_inj ((extractSymmCleanBoundary N hsym hu₁).2.symm.trans rfl)
  have he₂ : (extractSymmCleanBoundary N hsym hu₂).1 = b₂ :=
    symmCleanBoundary_inj ((extractSymmCleanBoundary N hsym hu₂).2.symm.trans rfl)
  exact symmCleanRouteList_congr N hsym he₁ he₂ _ _

/-- `symmCleanedNetwork N hsym hall` preserves symmetric routing. -/
theorem symmCleanedNetwork_hasSymmetricRouting (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    (symmCleanedNetwork N hsym hall).HasSymmetricRouting := by
  rw [NetworkGraph.hasSymmetricRouting_def]; refine ⟨?_, ?_⟩
  · rw [Digraph.isSymmetric_iff]; rintro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
    refine ⟨b₂, b₁, hb₂, hb₁, hne.symm, ?_⟩
    rw [symmCleanRouteList_reverse N hsym hb₁ hb₂ hne, pathArcs_reverse, List.mem_map]
    exact ⟨(u, v), List.mem_reverse.2 he, rfl⟩
  · intro u₁ u₂ hu₁ hu₂ hne
    obtain ⟨b₁, hb₁⟩ := (mem_symmCleanedNetwork_boundary_iff N hsym hall u₁).1 hu₁
    obtain ⟨b₂, hb₂⟩ := (mem_symmCleanedNetwork_boundary_iff N hsym hall u₂).1 hu₂
    have hne' : b₁ ≠ b₂ := fun h ↦ hne
      (hb₁.trans (congrArg (symmCleanBoundary N hsym) h |>.trans hb₂.symm))
    have h1 := (symmCleanedNetwork N hsym hall).route_vertices_congr hb₂ hb₁ hu₂ hu₁ hne.symm
      (symmCleanedBoundaryEquiv N hsym hall b₂).2 (symmCleanedBoundaryEquiv N hsym hall b₁).2
      (fun h ↦ hne'.symm ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)))
    have h2 := (symmCleanedNetwork N hsym hall).route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
      (symmCleanedBoundaryEquiv N hsym hall b₁).2 (symmCleanedBoundaryEquiv N hsym hall b₂).2
      (fun h ↦ hne' ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)))
    rw [h1, h2]
    change ((symmCleanedNetwork N hsym hall).route
        (symmCleanedBoundaryEquiv N hsym hall b₂).2
        (symmCleanedBoundaryEquiv N hsym hall b₁).2 _).vertices =
      ((symmCleanedNetwork N hsym hall).route
        (symmCleanedBoundaryEquiv N hsym hall b₁).2
        (symmCleanedBoundaryEquiv N hsym hall b₂).2 _).vertices.reverse
    rw [symmCleanedNetwork_route_vertices N hsym hall hne'.symm,
      symmCleanedNetwork_route_vertices N hsym hall hne']
    exact symmCleanRouteList_reverse N hsym b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne')

/-- `symmCleanedNetwork N hsym hall` has no unused edges. -/
theorem symmCleanedNetwork_noUnusedEdges (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) : (symmCleanedNetwork N hsym hall).NoUnusedEdges := by
  rw [NetworkGraph.noUnusedEdges_def]
  intro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
  have hne' : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  refine ⟨(symmCleanedBoundaryEquiv N hsym hall ⟨b₁, hb₁⟩).1,
    (symmCleanedBoundaryEquiv N hsym hall ⟨b₂, hb₂⟩).1,
    (symmCleanedBoundaryEquiv N hsym hall ⟨b₁, hb₁⟩).2,
    (symmCleanedBoundaryEquiv N hsym hall ⟨b₂, hb₂⟩).2,
    fun h ↦ hne' (symmCleanBoundary_inj h), ?_⟩
  rwa [symmCleanedNetwork_route_vertices N hsym hall hne']

/-- `symmCleanedNetwork N hsym hall` has no isolated internal vertices. -/
theorem symmCleanedNetwork_hasNoIsolatedInternal (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    (symmCleanedNetwork N hsym hall).HasNoIsolatedInternal := by
  rw [NetworkGraph.hasNoIsolatedInternal_def]
  intro z hz
  let N₁ := removeUnused N
  let hsym₁ := removeUnused_hasSymmetricRouting N hsym
  let N₂ := symmSplitNetwork N₁ hsym₁
  rw [NetworkGraph.mem_internalVertices_iff, mem_symmCleanedNetwork_boundary_iff] at hz
  have hz_int : z.1 ∈ N₂.internalVertices := by
    rw [N₂.mem_internalVertices_iff]; intro hb
    obtain ⟨b, hb_eq⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ z.1).1 hb
    obtain ⟨b₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b
    exact hz ⟨b₀, Subtype.ext hb_eq⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hne, hzmem⟩ :=
    N₂.exists_mem_route_of_internal (symmSplitNetwork_noUnusedEdges N₁ hsym₁)
      (symmSplitNetwork_hasNoIsolatedInternal N₁ hsym₁) hz_int
  obtain ⟨b₁, hb₁⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ u₁).1 hu₁
  obtain ⟨b₂, hb₂⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ u₂).1 hu₂
  obtain ⟨c₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₁
  obtain ⟨c₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₂
  have hcne : c₁ ≠ c₂ := fun h ↦ hne (hb₁.trans
    (congrArg (symmSplitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
  have hcne' : removeUnusedBoundaryEquiv N c₁ ≠ removeUnusedBoundaryEquiv N c₂ :=
    fun h ↦ hcne ((removeUnusedBoundaryEquiv N).injective h)
  have hz_clean : z ∈ symmCleanRouteList N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) := by
    have hz_split : z.1 ∈ symmSplitRouteN N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) := by
      have hrc : (N₂.route hu₁ hu₂ hne).vertices =
          (N₂.route (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₁)).2
            (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₂)).2
            (fun h ↦ hcne'
              ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))).vertices :=
        N₂.route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₁)).2
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₂)).2
          (fun h ↦ hcne' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
      rw [hrc, symmSplitNetwork_route_vertices N₁ hsym₁ hcne'] at hzmem
      exact hzmem
    obtain ⟨z', hz', hz_eq⟩ := List.mem_map.1 (by
      rw [symmCleanRouteList_map_val N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)]
      exact List.mem_filter.2 ⟨hz_split, z.2⟩)
    exact Subtype.ext hz_eq ▸ hz'
  obtain ⟨p, s, hl⟩ := List.append_of_mem hz_clean
  have hp_ne : p ≠ [] := by
    rintro rfl; have hh := symmCleanRouteList_head? N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)
    rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
    exact hz ⟨⟨c₁.1, c₁.2⟩, hh⟩
  have harc : (p.getLast hp_ne, z) ∈
      pathArcs (symmCleanRouteList N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)) :=
    mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s, by
      rw [hl]; conv_lhs => rw [(List.dropLast_append_getLast hp_ne).symm,
        List.append_assoc, List.singleton_append]⟩
  exact Or.inl ⟨p.getLast hp_ne, ⟨c₁.1, c₂.1, c₁.2, c₂.2, Subtype.coe_ne_coe.2 hcne, harc⟩⟩

/-- Every internal vertex of `symmCleanedNetwork N hsym hall` is symmetric-non-separable. -/
theorem symmCleanedNetwork_not_isSymmSeparable (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    ∀ z ∈ (symmCleanedNetwork N hsym hall).internalVertices,
      ¬ (symmCleanedNetwork N hsym hall).IsSymmSeparable z := by
  intro z hz
  let N₁ := removeUnused N
  let hsym₁ := removeUnused_hasSymmetricRouting N hsym
  let N₂ := symmSplitNetwork N₁ hsym₁
  let N₃ := symmCleanedNetwork N hsym hall
  rw [not_isSymmSeparable_iff_symmEndpointRel_all
    (symmCleanedNetwork_hasSymmetricRouting N hsym hall) hz]
  have hz₂ : z.1 ∈ N₂.internalVertices := by
    rw [N₂.mem_internalVertices_iff]; intro hb
    obtain ⟨b, hb_eq⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ z.1).1 hb
    obtain ⟨b₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b
    exact (N₃.mem_internalVertices_iff.1 hz)
      ((mem_symmCleanedNetwork_boundary_iff N hsym hall z).2 ⟨b₀, Subtype.ext hb_eq⟩)
  intro u₁ hu₁ u₂ hu₂
  have extract_src : ∀ u ∈ N₃.sourcesOf z,
      ∃ b : {b // b ∈ N.boundary},
        u = symmCleanBoundary N hsym b ∧
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N b)).1 ∈ N₂.sourcesOf z.1 := by
    intro u hu
    obtain ⟨huB, v, hvB, huv, hzmem⟩ := N₃.mem_sourcesOf_iff.1 hu
    obtain ⟨b₁, rfl⟩ := (mem_symmCleanedNetwork_boundary_iff N hsym hall u).1 huB
    obtain ⟨b₂, rfl⟩ := (mem_symmCleanedNetwork_boundary_iff N hsym hall v).1 hvB
    have hne : b₁ ≠ b₂ := fun h ↦ huv (congrArg (symmCleanBoundary N hsym) h)
    have hzmem' : z ∈ (N₃.route (symmCleanedBoundaryEquiv N hsym hall b₁).2
        (symmCleanedBoundaryEquiv N hsym hall b₂).2
        (fun h ↦ hne
          ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)))).vertices :=
      hzmem
    rw [symmCleanedNetwork_route_vertices N hsym hall hne] at hzmem'
    have hz_in_f : z.1 ∈ (symmSplitRouteN N hsym b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).filter
        (symmCleanKeep N hsym) := by
      rw [← symmCleanRouteList_map_val]; exact List.mem_map.2 ⟨z, hzmem', rfl⟩
    have hne_s : removeUnusedBoundaryEquiv N b₁ ≠ removeUnusedBoundaryEquiv N b₂ :=
      fun h ↦ hne ((removeUnusedBoundaryEquiv N).injective h)
    refine ⟨b₁, rfl, N₂.mem_sourcesOf_iff.2 ⟨(symmSplitBoundaryEquiv N₁ hsym₁ _).2,
      (symmSplitBoundaryEquiv N₁ hsym₁ _).1, (symmSplitBoundaryEquiv N₁ hsym₁ _).2,
      fun h ↦ hne_s ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)), ?_⟩⟩
    rw [symmSplitNetwork_route_vertices N₁ hsym₁ hne_s]
    exact (List.mem_filter.1 hz_in_f).1
  obtain ⟨b₁, rfl, hb₁S⟩ := extract_src u₁ hu₁
  obtain ⟨b₂, rfl, hb₂S⟩ := extract_src u₂ hu₂
  have hrel₂ : symmEndpointRel N₂ z.1
      (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N b₁)).1
      (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N b₂)).1 :=
    (not_isSymmSeparable_iff_symmEndpointRel_all
      (symmSplitNetwork_hasSymmetricRouting N₁ hsym₁) hz₂).1
      (symmSplitNetwork_not_isSymmSeparable N₁ hsym₁ z.1 hz₂) _ hb₁S _ hb₂S
  have hlift : ∀ {w : SymmSplitVertex N₁ hsym₁},
      symmEndpointRel N₂ z.1
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N b₁)).1 w →
      ∀ c : {b // b ∈ N.boundary},
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c)).1 = w →
        symmEndpointRel N₃ z (symmCleanBoundary N hsym b₁) (symmCleanBoundary N hsym c) := by
    intro w hrw
    induction hrw with
    | refl =>
      intro c hc
      have hbc : b₁ = c := (removeUnusedBoundaryEquiv N).injective
        ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext hc.symm))
      subst hbc; exact symmEndpointRel_refl N₃ z (symmCleanBoundary N hsym b₁)
    | @tail d e hbd hde ih =>
      intro c hc
      obtain ⟨hdB, heB, hde_ne, hzd⟩ := mem_routeVertices_iff.1 (symmEndpointStep_iff.1 hde)
      obtain ⟨sd, hsd⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ d).1 hdB
      obtain ⟨a, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sd
      have hac : a ≠ c := fun h ↦ by apply hde_ne; rw [hsd, ← hc, h]; rfl
      have hac' : removeUnusedBoundaryEquiv N a ≠ removeUnusedBoundaryEquiv N c :=
        fun h ↦ hac ((removeUnusedBoundaryEquiv N).injective h)
      have hzd' : z.1 ∈ (N₂.route
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N a)).2
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c)).2
          (fun h ↦ hac' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))).vertices :=
        N₂.route_vertices_congr hsd hc.symm hdB heB _ _ _ _ ▸ hzd
      rw [symmSplitNetwork_route_vertices N₁ hsym₁ hac'] at hzd'
      have hf : z.1 ∈ (symmSplitRouteN N hsym a.2 c.2 (Subtype.coe_ne_coe.2 hac)).filter
          (symmCleanKeep N hsym) := List.mem_filter.2 ⟨hzd', z.2⟩
      rw [← symmCleanRouteList_map_val, List.mem_map] at hf
      obtain ⟨z', hz', hz'_eq⟩ := hf
      have hz_clean : z ∈ N₃.routeVertices (symmCleanBoundary N hsym a)
          (symmCleanBoundary N hsym c) :=
        mem_routeVertices_iff.2 ⟨(symmCleanedBoundaryEquiv N hsym hall a).2,
          (symmCleanedBoundaryEquiv N hsym hall c).2,
          fun h ↦ hac ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)),
          (symmCleanedNetwork_route_vertices N hsym hall hac).symm ▸ Subtype.ext hz'_eq ▸ hz'⟩
      exact Relation.ReflTransGen.tail (ih a hsd.symm) (symmEndpointStep_iff.2 hz_clean)
  exact hlift hrel₂ b₂ rfl

end SymmetricTrivialSuppression

end Papers.arxiv_1804_04574
