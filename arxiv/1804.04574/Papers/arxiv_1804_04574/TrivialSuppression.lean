module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.VertexSplitting
public import Papers.arxiv_1804_04574.ReadOff
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Trivial-Vertex Suppression and Clean Network Construction

This module formalizes Step 3 of graph cleaning (`cleanedNetwork`), suppressing degree-`(1, 1)`
trivial internal vertices of `splitNetwork (removeUnused N)` while preserving non-separability,
absence of unused edges and isolated internal vertices, and Path Correlation Data under all-pairs
tree consistency.

## Main declarations

- **Clean vertex type, routes, and merged edge weights**: `cleanKeep`, `cleanKeep_eq_true_iff`,
  `CleanVertex`, `cleanBoundary`, `cleanBoundary_inj`, `splitRouteN`, `cleanRouteList`,
  `cleanAdj`, `cleanWeight`, `cleanWeight_eq_pathLength`, `cleanWeight_pos`.
- **Cleaned network construction and compliance**: `cleanBoundaryFinset`, `extractCleanBoundary`,
  `cleanedNetwork`, `cleanedBoundaryEquiv`, `cleanedNetwork_route_vertices`,
  `cleanedNetwork_noUnusedEdges`, `cleanedNetwork_hasNoIsolatedInternal`,
  `cleanedNetwork_not_isTrivialInternal`, `cleanedNetwork_not_isSeparable`,
  `cleanedNetwork_isCompliant`.

## Source correspondence

- `section3.tex` (`arXiv:1804.04574v2`, Section 3):
  - Proof of Theorem 2.1, cleaning operation (3) (suppressing trivial internal vertices and
    merging incident edge weights): `cleanKeep`, `CleanVertex`, `cleanWeight`, `cleanedNetwork`,
    `cleanedNetwork_not_isTrivialInternal`, `cleanedNetwork_not_isSeparable`,
    `cleanedNetwork_isCompliant`.

## Formalization notes

In `section2.tex` (Section 2.1, Definition 1), projecting suppressed path segments back to `N`
during trivial-vertex suppression (`clean_segment_proj_unique`) uses all-pairs tree consistency
`N.IsAllPairsTreeConsistent`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section TrivialVertexSuppression

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma list_not_both_orders {α : Type*} :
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
    list_not_both_orders (List.nodup_cons.1 hnd).2 hne (List.cons.inj h1).2 (List.cons.inj h2).2

private lemma nodup_suffix_middle_eq {α : Type*} :
    ∀ {m₁ m₂ s₁ s₂ : List α} {y : α}, y ∉ m₁ → y ∉ m₂ →
      m₁ ++ y :: s₁ = m₂ ++ y :: s₂ → m₁ = m₂
  | [], [], _, _, _, _, _, _ => rfl
  | [], b :: _, _, _, _, _, hy₂, h =>
    absurd (List.cons.inj h).1 (fun hb ↦ hy₂ (hb ▸ List.mem_cons_self))
  | a :: _, [], _, _, _, hy₁, _, h =>
    absurd (List.cons.inj h).1.symm (fun ha ↦ hy₁ (ha ▸ List.mem_cons_self))
  | a :: _, b :: _, _, _, _, hy₁, hy₂, h => by
    obtain ⟨hab, ht⟩ := List.cons.inj h
    exact congrArg₂ List.cons hab (nodup_suffix_middle_eq
      (fun hm ↦ hy₁ (List.mem_cons_of_mem _ hm))
      (fun hm ↦ hy₂ (List.mem_cons_of_mem _ hm)) ht)

private lemma list_eq_middle_of_nodup {α : Type*} :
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
    exact nodup_suffix_middle_eq hy1 hy2 (ht1.symm.trans ht2)
  | _ :: _, [], _, _, _ :: _, _, _, _, _, hnd, h1, h2 => by
    obtain ⟨rfl, _⟩ := List.cons.inj h1; obtain ⟨_, ht⟩ := List.cons.inj h2
    exact absurd (ht ▸ by simp) (List.nodup_cons.1 hnd).1
  | _ :: _, _ :: _, _, _, [], _, _, _, _, hnd, h1, h2 => by
    obtain ⟨_, ht⟩ := List.cons.inj h1; obtain ⟨rfl, _⟩ := List.cons.inj h2
    exact absurd (ht ▸ by simp) (List.nodup_cons.1 hnd).1
  | _ :: _, _ :: _, _, _, _ :: _, _, _, _, _, hnd, h1, h2 =>
    list_eq_middle_of_nodup (List.nodup_cons.1 hnd).2 (List.cons.inj h1).2 (List.cons.inj h2).2

private lemma nodup_middle_eq_of_pic {α : Type*} {l₁ l₂ p₁ m₁ s₁ p₂ m₂ s₂ : List α} {x y : α}
    (hnd₂ : l₂.Nodup) (hpic : PathsIntersectConnected l₁ l₂) (hne : x ≠ y)
    (hl₁ : l₁ = p₁ ++ x :: m₁ ++ y :: s₁) (hl₂ : l₂ = p₂ ++ x :: m₂ ++ y :: s₂) :
    m₁ = m₂ := by
  rcases hpic p₁ m₁ s₁ x y hl₁ (hl₂ ▸ by simp) (hl₂ ▸ by simp) with
    ⟨p₂', s₂', hl₂'⟩ | ⟨p₂', s₂', hl₂'⟩
  · exact list_eq_middle_of_nodup hnd₂ hl₂' hl₂
  · exact (list_not_both_orders hnd₂ hne hl₂ hl₂').elim

private lemma exists_segment_of_mem_pathArcs_filter {α : Type*} (p : α → Bool) :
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
            exists_segment_of_mem_pathArcs_filter p (htf ▸ he')
          exact ⟨h :: pre, m, suf, by simp [ht_eq], hu, hv, hm⟩
    · have hpf : p h = false := by cases hph : p h <;> simp_all
      rw [List.filter_cons_of_neg (by simp [hpf])] at he
      obtain ⟨pre, m, suf, ht_eq, hu, hv, hm⟩ := exists_segment_of_mem_pathArcs_filter p he
      exact ⟨h :: pre, m, suf, by simp [ht_eq], hu, hv, hm⟩

/-- Boolean indicator selecting boundary vertices and non-trivial internal vertices of
`splitNetwork (removeUnused N)`. -/
noncomputable def cleanKeep (N : NetworkGraph V) (z : SplitVertex (removeUnused N)) : Bool :=
  @decide ((splitNetwork (removeUnused N)).IsTrivialInternal z →
    z ∈ (splitNetwork (removeUnused N)).boundary) (Classical.propDecidable _)

lemma cleanKeep_eq_true_iff (N : NetworkGraph V) (z : SplitVertex (removeUnused N)) :
    cleanKeep N z = true ↔
      z ∈ (splitNetwork (removeUnused N)).boundary ∨
      ¬ (splitNetwork (removeUnused N)).IsTrivialInternal z := by
  simp only [cleanKeep, decide_eq_true_iff, imp_iff_not_or, or_comm]

/-- Vertex type after removing unused edges/vertices, splitting separable internal vertices, and
suppressing degree-`(1, 1)` trivial internal vertices. -/
abbrev CleanVertex (N : NetworkGraph V) : Type u :=
  {z : SplitVertex (removeUnused N) // cleanKeep N z = true}

noncomputable instance instFintypeCleanVertex (N : NetworkGraph V) : Fintype (CleanVertex N) :=
  Subtype.fintype _

noncomputable instance instDecidableEqCleanVertex (N : NetworkGraph V) :
    DecidableEq (CleanVertex N) :=
  inferInstanceAs (DecidableEq {z : SplitVertex (removeUnused N) // cleanKeep N z = true})

/-- Canonical boundary vertex embedding into `CleanVertex N`. -/
noncomputable def cleanBoundary (N : NetworkGraph V) (b : {b // b ∈ N.boundary}) :
    CleanVertex N :=
  ⟨(splitBoundaryEquiv (removeUnused N) (removeUnusedBoundaryEquiv N b)).1,
    (cleanKeep_eq_true_iff N _).2 (Or.inl
      (splitBoundaryEquiv (removeUnused N) (removeUnusedBoundaryEquiv N b)).2)⟩

lemma cleanBoundary_inj {N : NetworkGraph V} : Function.Injective (cleanBoundary N) :=
  fun _ _ h ↦ (removeUnusedBoundaryEquiv N).injective
    ((splitBoundaryEquiv (removeUnused N)).injective
      (Subtype.ext (congrArg (fun z : CleanVertex N ↦ z.1) h)))

/-- Lifted route list in `SplitVertex (removeUnused N)` between boundary vertices of `N`. -/
noncomputable def splitRouteN (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List (SplitVertex (removeUnused N)) :=
  splitRouteList (removeUnused N) (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2
    (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    (fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))

lemma splitRouteN_def (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    splitRouteN N hb₁ hb₂ hne =
      splitRouteList (removeUnused N) (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2
        (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
        (fun h ↦ hne (congrArg Subtype.val
          ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)))) := rfl

/-- Lifted route vertex list in `CleanVertex N` between distinct boundary vertices. -/
noncomputable def cleanRouteList (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List (CleanVertex N) :=
  liftByPred (cleanKeep N) (splitRouteN N hb₁ hb₂ hne)

lemma cleanRouteList_map_val (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (cleanRouteList N hb₁ hb₂ hne).map Subtype.val =
      (splitRouteN N hb₁ hb₂ hne).filter (cleanKeep N) :=
  liftByPred_map_val _ _

lemma cleanRouteList_nodup (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (cleanRouteList N hb₁ hb₂ hne).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [cleanRouteList_map_val]; exact (splitRouteList_nodup _ _ _ _).filter _

lemma cleanRouteList_head? (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (cleanRouteList N hb₁ hb₂ hne).head? = some (cleanBoundary N ⟨b₁, hb₁⟩) := by
  have hh := splitRouteList_head? (removeUnused N)
    (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2 (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    (fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
  change (splitRouteN N hb₁ hb₂ hne).head? = _ at hh
  cases hs : splitRouteN N hb₁ hb₂ hne with
  | nil => rw [hs] at hh; simp at hh
  | cons x t =>
    rw [hs] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
    have hx : cleanKeep N x = true := hh ▸ (cleanBoundary N ⟨b₁, hb₁⟩).2
    rw [cleanRouteList, hs, liftByPred_cons_pos hx, List.head?_cons, Option.some.injEq]
    exact Subtype.ext hh

lemma cleanRouteList_getLast? (N : NetworkGraph V) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (cleanRouteList N hb₁ hb₂ hne).getLast? = some (cleanBoundary N ⟨b₂, hb₂⟩) := by
  have hl := splitRouteList_getLast? (removeUnused N)
    (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2 (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    (fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
  change (splitRouteN N hb₁ hb₂ hne).getLast? = _ at hl
  obtain ⟨init, x, hs⟩ := (List.eq_nil_or_concat (splitRouteN N hb₁ hb₂ hne)).resolve_left
    (fun h0 ↦ by rw [h0] at hl; simp at hl)
  rw [List.concat_eq_append] at hs
  rw [hs, List.getLast?_concat, Option.some.injEq] at hl
  have hx : cleanKeep N x = true := hl ▸ (cleanBoundary N ⟨b₂, hb₂⟩).2
  have hnil : liftByPred (cleanKeep N) [] = [] := rfl
  rw [cleanRouteList, hs, liftByPred_append, liftByPred_cons_pos hx, hnil, List.getLast?_concat,
    Option.some.injEq]
  exact Subtype.ext hl

/-- Directed adjacency after suppressing trivial internal vertices. -/
def cleanAdj (N : NetworkGraph V) (u v : CleanVertex N) : Prop :=
  ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
    (u, v) ∈ pathArcs (cleanRouteList N hb₁ hb₂ hne)

theorem cleanAdj_of_split_segment {N : NetworkGraph V} {b₁ b₂ : V}
    {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hcne : b₁ ≠ b₂}
    {p m s : List (SplitVertex (removeUnused N))} {u v : CleanVertex N}
    (hl : splitRouteN N hb₁ hb₂ hcne = p ++ u.1 :: m ++ v.1 :: s)
    (hm : ∀ x ∈ m, cleanKeep N x = false) : cleanAdj N u v := by
  refine ⟨b₁, b₂, hb₁, hb₂, hcne, ?_⟩
  have hm_nil : m.filter (cleanKeep N) = [] :=
    List.filter_eq_nil_iff.2 fun x hx ↦ by rw [hm x hx]; exact Bool.false_ne_true
  have harc : (u.1, v.1) ∈ pathArcs ((splitRouteN N hb₁ hb₂ hcne).filter (cleanKeep N)) := by
    rw [hl, List.filter_append, List.filter_append, List.filter_cons_of_pos u.2, hm_nil,
      List.filter_cons_of_pos v.2]
    exact mem_pathArcs_iff_exists_append.2 ⟨p.filter (cleanKeep N), s.filter (cleanKeep N),
      by simp [List.append_assoc]⟩
  rw [← cleanRouteList_map_val, pathArcs_map, List.mem_map] at harc
  obtain ⟨⟨a₁, a₂⟩, hmem, hpair⟩ := harc
  obtain ⟨ha₁, ha₂⟩ := Prod.mk.inj hpair
  rwa [← Subtype.ext ha₁, ← Subtype.ext ha₂]

lemma cleanAdj_exists_segment {N : NetworkGraph V} {u v : CleanVertex N}
    (h : cleanAdj N u v) :
    ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
      (pre m suf : List (SplitVertex (removeUnused N))),
      splitRouteN N hb₁ hb₂ hne = pre ++ u.1 :: m ++ v.1 :: suf ∧
      ∀ x ∈ m, cleanKeep N x = false := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := h
  have he' : (u.1, v.1) ∈ pathArcs ((splitRouteN N hb₁ hb₂ hne).filter (cleanKeep N)) := by
    rw [← cleanRouteList_map_val, pathArcs_map, List.mem_map]; exact ⟨(u, v), he, rfl⟩
  obtain ⟨pre, m, suf, hl, _, _, hm⟩ := exists_segment_of_mem_pathArcs_filter (cleanKeep N) he'
  exact ⟨b₁, b₂, hb₁, hb₂, hne, pre, m, suf, hl, hm⟩

private lemma splitProj_ne_of_clean_segment {N : NetworkGraph V} {b₁ b₂ : V}
    {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hne : b₁ ≠ b₂}
    {pre m suf : List (SplitVertex (removeUnused N))} {u v : SplitVertex (removeUnused N)}
    (hl : splitRouteN N hb₁ hb₂ hne = pre ++ u :: m ++ v :: suf) :
    splitProj (removeUnused N) u ≠ splitProj (removeUnused N) v := by
  intro heq
  have hnd : (splitRouteN N hb₁ hb₂ hne).Nodup := splitRouteList_nodup (removeUnused N) _ _ _
  rw [hl, List.append_assoc] at hnd
  have huv : u ≠ v := fun h ↦ by
    subst h
    have hnd2 := (List.nodup_append.1 hnd).2.1
    rw [List.cons_append] at hnd2
    exact (List.nodup_cons.1 hnd2).1 (List.mem_append_right _ List.mem_cons_self)
  have hu_mem : u ∈ splitRouteN N hb₁ hb₂ hne := hl ▸ by simp
  have hv_mem : v ∈ splitRouteN N hb₁ hb₂ hne := hl ▸ by simp
  rw [splitRouteN, splitRouteList_def, List.mem_map] at hu_mem hv_mem
  obtain ⟨xu, hxu, rfl⟩ := hu_mem; obtain ⟨xv, hxv, rfl⟩ := hv_mem
  have hxu_eq : xu = xv :=
    (splitProj_splitLiftVertex_of_mem _ _ _ hxu).symm.trans
      (heq.trans (splitProj_splitLiftVertex_of_mem _ _ _ hxv))
  exact huv (congrArg _ hxu_eq)

theorem clean_segment_proj_unique {N : NetworkGraph V} (hall : N.IsAllPairsTreeConsistent)
    {b₁ b₂ b₁' b₂' : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary}
    {hb₁' : b₁' ∈ N.boundary} {hb₂' : b₂' ∈ N.boundary} {hne : b₁ ≠ b₂} {hne' : b₁' ≠ b₂'}
    {pre₁ m₁ suf₁ pre₂ m₂ suf₂ : List (SplitVertex (removeUnused N))}
    {u v : SplitVertex (removeUnused N)}
    (hl₁ : splitRouteN N hb₁ hb₂ hne = pre₁ ++ u :: m₁ ++ v :: suf₁)
    (hl₂ : splitRouteN N hb₁' hb₂' hne' = pre₂ ++ u :: m₂ ++ v :: suf₂) :
    m₁.map (splitProj (removeUnused N)) = m₂.map (splitProj (removeUnused N)) := by
  let N₁ := removeUnused N
  have hmap₁ := congrArg (List.map (splitProj N₁)) hl₁
  have hmap₂ := congrArg (List.map (splitProj N₁)) hl₂
  rw [splitRouteN, splitRouteList_map_proj] at hmap₁ hmap₂
  simp only [List.map_append, List.map_cons] at hmap₁ hmap₂
  exact nodup_middle_eq_of_pic (N₁.route_vertices_nodup _ _ _)
    (removeUnused_isAllPairsTreeConsistent N hall _ _ _ _ _ _)
    (splitProj_ne_of_clean_segment hl₁) hmap₁ hmap₂

/-- Edge weight after suppressing trivial internal vertices: sum of edge weights along the
unique suppressed `splitNetwork (removeUnused N)` segment between `u` and `v`. -/
noncomputable def cleanWeight (N : NetworkGraph V) (_hall : N.IsAllPairsTreeConsistent)
    (u v : CleanVertex N) : ℝ := by
  classical
  exact if h : cleanAdj N u v then
    let hex := cleanAdj_exists_segment h
    let m := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    pathLength (splitNetwork (removeUnused N)).weight (u.1 :: m ++ [v.1])
  else 1

private lemma cleanWeight_spec (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent)
    {u v : CleanVertex N} (hadj : cleanAdj N u v) :
    ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
      (pre m suf : List (SplitVertex (removeUnused N))),
      splitRouteN N hb₁ hb₂ hne = pre ++ u.1 :: m ++ v.1 :: suf ∧
      cleanWeight N hall u v =
        pathLength (splitNetwork (removeUnused N)).weight (u.1 :: m ++ [v.1]) := by
  classical
  have h1 := (cleanAdj_exists_segment hadj).choose_spec
  have h2 := h1.choose_spec
  have h3 := h2.choose_spec
  have h4 := h3.choose_spec
  have h5 := h4.choose_spec
  have h6 := h5.choose_spec
  have h7 := h6.choose_spec
  refine ⟨_, _, _, _, _, _, _, _, h7.choose_spec.1, ?_⟩
  simp only [cleanWeight, dite_eq_left hadj]

lemma cleanWeight_eq_pathLength (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent)
    {b₁ b₂ : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hne : b₁ ≠ b₂}
    {pre m suf : List (SplitVertex (removeUnused N))} {u v : CleanVertex N}
    (hl : splitRouteN N hb₁ hb₂ hne = pre ++ u.1 :: m ++ v.1 :: suf)
    (hm : ∀ x ∈ m, cleanKeep N x = false) :
    cleanWeight N hall u v =
      pathLength (splitNetwork (removeUnused N)).weight (u.1 :: m ++ [v.1]) := by
  obtain ⟨_, _, _, _, _, _, m', _, hl', hw⟩ :=
    cleanWeight_spec N hall (cleanAdj_of_split_segment hl hm)
  rw [hw]
  have hwl : ∀ l : List (SplitVertex (removeUnused N)),
      pathLength (splitNetwork (removeUnused N)).weight l =
        pathLength (removeUnused N).weight (l.map (splitProj (removeUnused N))) :=
    fun l ↦ (pathLength_map (removeUnused N).weight (splitProj (removeUnused N)) l).symm
  rw [hwl, hwl]
  simp only [List.map_cons, List.map_append, clean_segment_proj_unique hall hl' hl]

lemma cleanWeight_pos (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent)
    (u v : CleanVertex N) : 0 < cleanWeight N hall u v := by
  classical
  by_cases hadj : cleanAdj N u v
  · obtain ⟨b₁, b₂, hb₁, hb₂, hne, pre, m, suf, hl, hm⟩ := cleanAdj_exists_segment hadj
    rw [cleanWeight_eq_pathLength N hall hl hm]
    refine pathLength_pos_of_length_ge_two (by simp) fun e he ↦ ?_
    have he' : e ∈ pathArcs (splitRouteN N hb₁ hb₂ hne) := by
      rw [hl, show pre ++ u.1 :: m ++ v.1 :: suf = pre ++ ((u.1 :: m ++ [v.1]) ++ suf) by
        simp [List.append_assoc]]
      exact pathArcs_subset_of_suffix ⟨pre, rfl⟩ (pathArcs_subset_of_prefix ⟨suf, rfl⟩ he)
    have h1 := (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).2
    have h2 := (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).2
    have h12 : (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).1 ≠
        (removeUnusedBoundaryEquiv N ⟨b₂, hb₂⟩).1 :=
      fun h ↦ hne (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)))
    exact (removeUnused N).route_arcs_weight_pos h1 h2 h12
      (by rw [← splitRouteList_map_proj, pathArcs_map]; exact List.mem_map.2 ⟨e, he', rfl⟩)
  · simp [cleanWeight, dite_eq_right hadj]

/-- Boundary finset of `cleanedNetwork N hall`. -/
noncomputable def cleanBoundaryFinset (N : NetworkGraph V) : Finset (CleanVertex N) :=
  Finset.univ.image (cleanBoundary N)

@[simp] lemma mem_cleanBoundaryFinset_iff (N : NetworkGraph V) (u : CleanVertex N) :
    u ∈ cleanBoundaryFinset N ↔ ∃ b : {b // b ∈ N.boundary}, u = cleanBoundary N b := by
  simp only [cleanBoundaryFinset, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Extract the boundary witness of `cleanBoundaryFinset N` for a member vertex. -/
noncomputable def extractCleanBoundary (N : NetworkGraph V) {u : CleanVertex N}
    (hu : u ∈ cleanBoundaryFinset N) : {b : {b // b ∈ N.boundary} // u = cleanBoundary N b} :=
  ⟨Classical.choose ((mem_cleanBoundaryFinset_iff N u).1 hu),
    Classical.choose_spec ((mem_cleanBoundaryFinset_iff N u).1 hu)⟩

/-- Compliant network graph obtained by cleaning `N`: removing unused edges/vertices, splitting
separable internal vertices, and suppressing degree-`(1, 1)` trivial internal vertices. -/
noncomputable def cleanedNetwork (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    NetworkGraph (CleanVertex N) where
  graph := ⟨cleanAdj N⟩
  loopless u h := by
    obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := h
    obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 he
    have hnd := hl ▸ cleanRouteList_nodup N hb₁ hb₂ hne
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 List.mem_cons_self
  weight := cleanWeight N hall
  weight_pos := fun {_ _} _ ↦ cleanWeight_pos N hall _ _
  boundary := cleanBoundaryFinset N
  route {u₁ u₂} hu₁ hu₂ hne :=
    let b₁ := (extractCleanBoundary N hu₁).1
    let b₂ := (extractCleanBoundary N hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ by
      apply hne; rw [(extractCleanBoundary N hu₁).2, (extractCleanBoundary N hu₂).2]
      exact congrArg (cleanBoundary N) (Subtype.ext h)
    have hl : (cleanRouteList N b₁.2 b₂.2 hb₁₂).IsChain (cleanAdj N) :=
      isChain_iff_forall_mem_pathArcs.2 fun _ he ↦ ⟨b₁.1, b₂.1, b₁.2, b₂.2, hb₁₂, he⟩
    have hh : (cleanRouteList N b₁.2 b₂.2 hb₁₂).head? = some u₁ := by
      rw [cleanRouteList_head?]; exact congrArg some (extractCleanBoundary N hu₁).2.symm
    have hlast : (cleanRouteList N b₁.2 b₂.2 hb₁₂).getLast? = some u₂ := by
      rw [cleanRouteList_getLast?]; exact congrArg some (extractCleanBoundary N hu₂).2.symm
    (mkWalkOfList ⟨cleanAdj N⟩ (cleanRouteList N b₁.2 b₂.2 hb₁₂) hl hh hlast).1
  route_isPath {u₁ u₂} hu₁ hu₂ hne := by
    rw [TauCeti.ArrowWalk.isPath_def, (mkWalkOfList _ _ _ _ _).2]
    exact cleanRouteList_nodup N _ _ _
  route_no_internal_boundary {u₁ u₂} hu₁ hu₂ hne x hx hxB := by
    let b₁ := (extractCleanBoundary N hu₁).1
    let b₂ := (extractCleanBoundary N hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ by
      apply hne; rw [(extractCleanBoundary N hu₁).2, (extractCleanBoundary N hu₂).2]
      exact congrArg (cleanBoundary N) (Subtype.ext h)
    rw [(mkWalkOfList _ _ _ _ _).2] at hx
    obtain ⟨b, rfl⟩ := (mem_cleanBoundaryFinset_iff N x).1 hxB
    have hx' : b.1 ∈ (N.route b₁.2 b₂.2 hb₁₂).vertices := by
      have h1 : (cleanBoundary N b).1 ∈ (splitRouteN N b₁.2 b₂.2 hb₁₂).filter (cleanKeep N) := by
        rw [← cleanRouteList_map_val]; exact List.mem_map.2 ⟨cleanBoundary N b, hx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := List.mem_map.1 (List.mem_filter.1 h1).1
      have hy_val : y = (removeUnusedBoundaryEquiv N b).1 := by
        have hp := congrArg (splitProj (removeUnused N)) hy_eq
        rw [splitProj_splitLiftVertex_of_mem _ _ _ hy] at hp; exact hp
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
    · exact Or.inl (((extractCleanBoundary N hu₁).2.trans
        (congrArg (cleanBoundary N) (Subtype.ext h.symm))).symm)
    · exact Or.inr (((extractCleanBoundary N hu₂).2.trans
        (congrArg (cleanBoundary N) (Subtype.ext h.symm))).symm)
  source_tree_consistent {u u₁ u₂} hu hu₁ hu₂ h₁ h₂ := by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
    refine pathsIntersectConnected_of_map Subtype.val_injective ?_
    rw [cleanRouteList_map_val, cleanRouteList_map_val]
    refine pathsIntersectConnected_filter (cleanKeep N) ?_
    let N₁ := removeUnused N
    let b := removeUnusedBoundaryEquiv N (extractCleanBoundary N hu).1
    let b₁ := removeUnusedBoundaryEquiv N (extractCleanBoundary N hu₁).1
    let b₂ := removeUnusedBoundaryEquiv N (extractCleanBoundary N hu₂).1
    have h1' : b ≠ b₁ := fun heq ↦ h₁ (by
      rw [(extractCleanBoundary N hu).2, (extractCleanBoundary N hu₁).2]
      exact congrArg (cleanBoundary N) ((removeUnusedBoundaryEquiv N).injective heq))
    have h2' : b ≠ b₂ := fun heq ↦ h₂ (by
      rw [(extractCleanBoundary N hu).2, (extractCleanBoundary N hu₂).2]
      exact congrArg (cleanBoundary N) ((removeUnusedBoundaryEquiv N).injective heq))
    have hpic := (splitNetwork N₁).source_tree_consistent
      (splitBoundaryEquiv N₁ b).2 (splitBoundaryEquiv N₁ b₁).2 (splitBoundaryEquiv N₁ b₂).2
      (fun h ↦ h1' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
      (fun h ↦ h2' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
    rwa [splitNetwork_route_vertices N₁ h1', splitNetwork_route_vertices N₁ h2'] at hpic
  receiver_tree_consistent {u u₁ u₂} hu hu₁ hu₂ h₁ h₂ := by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
    refine pathsIntersectConnected_of_map Subtype.val_injective ?_
    rw [cleanRouteList_map_val, cleanRouteList_map_val]
    refine pathsIntersectConnected_filter (cleanKeep N) ?_
    let N₁ := removeUnused N
    let b := removeUnusedBoundaryEquiv N (extractCleanBoundary N hu).1
    let b₁ := removeUnusedBoundaryEquiv N (extractCleanBoundary N hu₁).1
    let b₂ := removeUnusedBoundaryEquiv N (extractCleanBoundary N hu₂).1
    have h1' : b₁ ≠ b := fun heq ↦ h₁ (by
      rw [(extractCleanBoundary N hu₁).2, (extractCleanBoundary N hu).2]
      exact congrArg (cleanBoundary N) ((removeUnusedBoundaryEquiv N).injective heq))
    have h2' : b₂ ≠ b := fun heq ↦ h₂ (by
      rw [(extractCleanBoundary N hu₂).2, (extractCleanBoundary N hu).2]
      exact congrArg (cleanBoundary N) ((removeUnusedBoundaryEquiv N).injective heq))
    have hpic := (splitNetwork N₁).receiver_tree_consistent
      (splitBoundaryEquiv N₁ b).2 (splitBoundaryEquiv N₁ b₁).2 (splitBoundaryEquiv N₁ b₂).2
      (fun h ↦ h1' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
      (fun h ↦ h2' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
    rwa [splitNetwork_route_vertices N₁ h1', splitNetwork_route_vertices N₁ h2'] at hpic

@[simp] theorem mem_cleanedNetwork_boundary_iff (N : NetworkGraph V)
    (hall : N.IsAllPairsTreeConsistent) (u : CleanVertex N) :
    u ∈ (cleanedNetwork N hall).boundary ↔ ∃ b : {b // b ∈ N.boundary}, u = cleanBoundary N b :=
  mem_cleanBoundaryFinset_iff N u

/-- Canonical boundary bijection between `N` and `cleanedNetwork N hall`. -/
noncomputable def cleanedBoundaryEquiv (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    {b // b ∈ N.boundary} ≃ {b // b ∈ (cleanedNetwork N hall).boundary} where
  toFun b := ⟨cleanBoundary N b, (mem_cleanedNetwork_boundary_iff N hall _).2 ⟨b, rfl⟩⟩
  invFun u :=
    ⟨(splitProj (removeUnused N) u.1.1).1, by
      obtain ⟨b, hb⟩ := (mem_cleanedNetwork_boundary_iff N hall u.1).1 u.2
      rw [hb]; exact b.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv u := by
    obtain ⟨b, hb⟩ := (mem_cleanedNetwork_boundary_iff N hall u.1).1 u.2
    have hb_val : (splitProj (removeUnused N) u.1.1).1 = b.1 := by rw [hb]; rfl
    exact Subtype.ext (hb.symm ▸ congrArg (cleanBoundary N) (Subtype.ext hb_val))

@[simp] theorem cleanedBoundaryEquiv_apply_coe (N : NetworkGraph V)
    (hall : N.IsAllPairsTreeConsistent) (b : {b // b ∈ N.boundary}) :
    (cleanedBoundaryEquiv N hall b).1 = cleanBoundary N b := rfl

private lemma cleanRouteList_congr (N : NetworkGraph V) {b₁ b₂ b₁' b₂' : {b // b ∈ N.boundary}}
    (h₁ : b₁ = b₁') (h₂ : b₂ = b₂') (hne : b₁.1 ≠ b₂.1) (hne' : b₁'.1 ≠ b₂'.1) :
    cleanRouteList N b₁.2 b₂.2 hne = cleanRouteList N b₁'.2 b₂'.2 hne' := by
  subst h₁; subst h₂; rfl

theorem cleanedNetwork_route_vertices (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent)
    {b₁ b₂ : {b // b ∈ N.boundary}} (hne : b₁ ≠ b₂) :
    ((cleanedNetwork N hall).route (cleanedBoundaryEquiv N hall b₁).2
      (cleanedBoundaryEquiv N hall b₂).2
      (fun h ↦ hne ((cleanedBoundaryEquiv N hall).injective (Subtype.ext h)))).vertices =
      cleanRouteList N b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) := by
  have hu₁ := (cleanedBoundaryEquiv N hall b₁).2
  have hu₂ := (cleanedBoundaryEquiv N hall b₂).2
  change (mkWalkOfList _ _ _ _ _).1.vertices = _
  rw [(mkWalkOfList _ _ _ _ _).2]
  have he₁ : (extractCleanBoundary N hu₁).1 = b₁ :=
    cleanBoundary_inj ((extractCleanBoundary N hu₁).2.symm.trans rfl)
  have he₂ : (extractCleanBoundary N hu₂).1 = b₂ :=
    cleanBoundary_inj ((extractCleanBoundary N hu₂).2.symm.trans rfl)
  exact cleanRouteList_congr N he₁ he₂ _ _

/-- `cleanedNetwork N hall` has no unused edges. -/
theorem cleanedNetwork_noUnusedEdges (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    (cleanedNetwork N hall).NoUnusedEdges := by
  rw [NetworkGraph.noUnusedEdges_def]
  intro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
  have hne' : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  refine ⟨(cleanedBoundaryEquiv N hall ⟨b₁, hb₁⟩).1, (cleanedBoundaryEquiv N hall ⟨b₂, hb₂⟩).1,
    (cleanedBoundaryEquiv N hall ⟨b₁, hb₁⟩).2, (cleanedBoundaryEquiv N hall ⟨b₂, hb₂⟩).2,
    fun h ↦ hne' (cleanBoundary_inj h), ?_⟩
  rwa [cleanedNetwork_route_vertices N hall hne']

/-- `cleanedNetwork N hall` has no isolated internal vertices. -/
theorem cleanedNetwork_hasNoIsolatedInternal (N : NetworkGraph V)
    (hall : N.IsAllPairsTreeConsistent) : (cleanedNetwork N hall).HasNoIsolatedInternal := by
  rw [NetworkGraph.hasNoIsolatedInternal_def]
  intro z hz
  rw [NetworkGraph.mem_internalVertices_iff, mem_cleanedNetwork_boundary_iff] at hz
  have hz_int : z.1 ∈ (splitNetwork (removeUnused N)).internalVertices := by
    rw [(splitNetwork (removeUnused N)).mem_internalVertices_iff]; intro hb
    obtain ⟨b, hb_eq⟩ := (mem_splitNetwork_boundary_iff _ z.1).1 hb
    obtain ⟨b₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b
    exact hz ⟨b₀, Subtype.ext hb_eq⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hne, hzmem⟩ :=
    (splitNetwork (removeUnused N)).exists_mem_route_of_internal
      (splitNetwork_noUnusedEdges _) (splitNetwork_hasNoIsolatedInternal _) hz_int
  obtain ⟨b₁, hb₁⟩ := (mem_splitNetwork_boundary_iff _ u₁).1 hu₁
  obtain ⟨b₂, hb₂⟩ := (mem_splitNetwork_boundary_iff _ u₂).1 hu₂
  obtain ⟨c₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₁
  obtain ⟨c₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₂
  have hcne : c₁ ≠ c₂ := fun h ↦ hne (hb₁.trans
    (congrArg (splitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
  have hcne' : removeUnusedBoundaryEquiv N c₁ ≠ removeUnusedBoundaryEquiv N c₂ :=
    fun h ↦ hcne ((removeUnusedBoundaryEquiv N).injective h)
  have hz_clean : z ∈ cleanRouteList N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) := by
    have hz_split : z.1 ∈ splitRouteN N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) := by
      have hrc : ((splitNetwork (removeUnused N)).route hu₁ hu₂ hne).vertices =
          ((splitNetwork (removeUnused N)).route
            (splitBoundaryEquiv (removeUnused N) (removeUnusedBoundaryEquiv N c₁)).2
            (splitBoundaryEquiv (removeUnused N) (removeUnusedBoundaryEquiv N c₂)).2
            (fun h ↦ hcne' ((splitBoundaryEquiv (removeUnused N)).injective
              (Subtype.ext h)))).vertices :=
        (splitNetwork (removeUnused N)).route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
          (splitBoundaryEquiv (removeUnused N) (removeUnusedBoundaryEquiv N c₁)).2
          (splitBoundaryEquiv (removeUnused N) (removeUnusedBoundaryEquiv N c₂)).2
          (fun h ↦ hcne' ((splitBoundaryEquiv (removeUnused N)).injective (Subtype.ext h)))
      rw [hrc, splitNetwork_route_vertices (removeUnused N) hcne'] at hzmem
      exact hzmem
    obtain ⟨z', hz', hz_eq⟩ := List.mem_map.1 (by
      rw [cleanRouteList_map_val N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)]
      exact List.mem_filter.2 ⟨hz_split, z.2⟩)
    exact Subtype.ext hz_eq ▸ hz'
  obtain ⟨p, s, hl⟩ := List.append_of_mem hz_clean
  have hp_ne : p ≠ [] := by
    rintro rfl; have hh := cleanRouteList_head? N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)
    rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
    exact hz ⟨⟨c₁.1, c₁.2⟩, hh⟩
  have harc : (p.getLast hp_ne, z) ∈
      pathArcs (cleanRouteList N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)) :=
    mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s, by
      rw [hl]; conv_lhs => rw [(List.dropLast_append_getLast hp_ne).symm,
        List.append_assoc, List.singleton_append]⟩
  exact Or.inl ⟨p.getLast hp_ne, ⟨c₁.1, c₂.1, c₁.2, c₂.2, Subtype.coe_ne_coe.2 hcne, harc⟩⟩

/-- Every internal vertex of `cleanedNetwork N hall` is non-separable. -/
theorem cleanedNetwork_not_isSeparable (N : NetworkGraph V)
    (hall : N.IsAllPairsTreeConsistent) :
    ∀ z ∈ (cleanedNetwork N hall).internalVertices,
      ¬ (cleanedNetwork N hall).IsSeparable z := by
  intro z hz
  let N₁ := removeUnused N
  let N₂ := splitNetwork N₁
  let N₃ := cleanedNetwork N hall
  rw [not_isSeparable_iff_sourceRel_all hz]
  have hz₂ : z.1 ∈ N₂.internalVertices := by
    rw [N₂.mem_internalVertices_iff]; intro hb
    obtain ⟨b, hb_eq⟩ := (mem_splitNetwork_boundary_iff N₁ z.1).1 hb
    obtain ⟨b₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b
    exact (N₃.mem_internalVertices_iff.1 hz)
      ((mem_cleanedNetwork_boundary_iff N hall z).2 ⟨b₀, Subtype.ext hb_eq⟩)
  intro u₁ hu₁ u₂ hu₂
  have extract_src : ∀ u ∈ N₃.sourcesOf z,
      ∃ b : {b // b ∈ N.boundary},
        u = cleanBoundary N b ∧
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N b)).1 ∈ N₂.sourcesOf z.1 := by
    intro u hu
    obtain ⟨huB, v, hvB, huv, hzmem⟩ := N₃.mem_sourcesOf_iff.1 hu
    obtain ⟨b₁, rfl⟩ := (mem_cleanedNetwork_boundary_iff N hall u).1 huB
    obtain ⟨b₂, rfl⟩ := (mem_cleanedNetwork_boundary_iff N hall v).1 hvB
    have hne : b₁ ≠ b₂ := fun h ↦ huv (congrArg (cleanBoundary N) h)
    have hzmem' : z ∈ (N₃.route (cleanedBoundaryEquiv N hall b₁).2
        (cleanedBoundaryEquiv N hall b₂).2
        (fun h ↦ hne ((cleanedBoundaryEquiv N hall).injective (Subtype.ext h)))).vertices := hzmem
    rw [cleanedNetwork_route_vertices N hall hne] at hzmem'
    have hz_in_f : z.1 ∈ (splitRouteN N b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).filter
        (cleanKeep N) := by
      rw [← cleanRouteList_map_val]; exact List.mem_map.2 ⟨z, hzmem', rfl⟩
    have hne_s : removeUnusedBoundaryEquiv N b₁ ≠ removeUnusedBoundaryEquiv N b₂ :=
      fun h ↦ hne ((removeUnusedBoundaryEquiv N).injective h)
    refine ⟨b₁, rfl, N₂.mem_sourcesOf_iff.2 ⟨(splitBoundaryEquiv N₁ _).2,
      (splitBoundaryEquiv N₁ _).1, (splitBoundaryEquiv N₁ _).2,
      fun h ↦ hne_s ((splitBoundaryEquiv N₁).injective (Subtype.ext h)), ?_⟩⟩
    rw [splitNetwork_route_vertices N₁ hne_s]
    exact (List.mem_filter.1 hz_in_f).1
  obtain ⟨b₁, rfl, hb₁S⟩ := extract_src u₁ hu₁
  obtain ⟨b₂, rfl, hb₂S⟩ := extract_src u₂ hu₂
  have hrel₂ : sourceRel N₂ z.1 (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N b₁)).1
      (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N b₂)).1 :=
    (not_isSeparable_iff_sourceRel_all hz₂).1
      (splitNetwork_not_isSeparable N₁ z.1 hz₂) _ hb₁S _ hb₂S
  have hlift : ∀ {w : SplitVertex N₁},
      sourceRel N₂ z.1 (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N b₁)).1 w →
      ∀ c : {b // b ∈ N.boundary},
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c)).1 = w →
        sourceRel N₃ z (cleanBoundary N b₁) (cleanBoundary N c) := by
    intro w hrw
    induction hrw with
    | refl =>
      intro c hc
      have hbc : b₁ = c := (removeUnusedBoundaryEquiv N).injective
        ((splitBoundaryEquiv N₁).injective (Subtype.ext hc.symm))
      subst hbc; exact sourceRel_refl N₃ z (cleanBoundary N b₁)
    | @tail d e hbd hde ih =>
      intro c hc
      obtain ⟨v', hd', he'⟩ := sourceStep_iff.1 hde
      obtain ⟨hdB, hv'B, _, hzd⟩ := mem_routeVertices_iff.1 hd'
      obtain ⟨heB, _, _, hze⟩ := mem_routeVertices_iff.1 he'
      obtain ⟨sd, hsd⟩ := (mem_splitNetwork_boundary_iff N₁ d).1 hdB
      obtain ⟨a, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sd
      obtain ⟨sv, hsv⟩ := (mem_splitNetwork_boundary_iff N₁ v').1 hv'B
      obtain ⟨a', rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sv
      have haa' : a ≠ a' := fun h ↦ by apply ‹d ≠ v'›; rw [hsd, hsv, h]
      have hca' : c ≠ a' := fun h ↦ by apply ‹e ≠ v'›; rw [← hc, hsv, h]; rfl
      have hz_clean : ∀ {p q : {b // b ∈ N.boundary}} (hpq : p ≠ q),
          z.1 ∈ (N₂.route (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N p)).2
            (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N q)).2
            (fun h ↦ hpq ((removeUnusedBoundaryEquiv N).injective
              ((splitBoundaryEquiv N₁).injective (Subtype.ext h))))).vertices →
          z ∈ N₃.routeVertices (cleanBoundary N p) (cleanBoundary N q) := by
        intro p q hpq hz_pq
        have hpq' : removeUnusedBoundaryEquiv N p ≠ removeUnusedBoundaryEquiv N q :=
          fun h ↦ hpq ((removeUnusedBoundaryEquiv N).injective h)
        rw [splitNetwork_route_vertices N₁ hpq'] at hz_pq
        have hf : z.1 ∈ (splitRouteN N p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).filter
            (cleanKeep N) := List.mem_filter.2 ⟨hz_pq, z.2⟩
        rw [← cleanRouteList_map_val, List.mem_map] at hf
        obtain ⟨z', hz', hz'_eq⟩ := hf
        refine mem_routeVertices_iff.2 ⟨(cleanedBoundaryEquiv N hall p).2,
          (cleanedBoundaryEquiv N hall q).2,
          fun h ↦ hpq ((cleanedBoundaryEquiv N hall).injective (Subtype.ext h)),
          (cleanedNetwork_route_vertices N hall hpq).symm ▸ Subtype.ext hz'_eq ▸ hz'⟩
      have hzd' : z ∈ N₃.routeVertices (cleanBoundary N a) (cleanBoundary N a') :=
        hz_clean haa' (N₂.route_vertices_congr hsd hsv hdB hv'B _
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N a)).2
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N a')).2 _ ▸ hzd)
      have hze' : z ∈ N₃.routeVertices (cleanBoundary N c) (cleanBoundary N a') :=
        hz_clean hca' (N₂.route_vertices_congr hc.symm hsv heB hv'B _
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c)).2
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N a')).2 _ ▸ hze)
      exact Relation.ReflTransGen.tail (ih a hsd.symm)
        (sourceStep_iff.2 ⟨cleanBoundary N a', hzd', hze'⟩)
  exact hlift hrel₂ b₂ rfl

end TrivialVertexSuppression

end Papers.arxiv_1804_04574
