module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.Algorithm
public import Mathlib.Data.Finset.Sort

/-!
# Sorted Reconstructed Paths and Exact Read-Off Isomorphism

This module implements the graph read-off stage of the reconstruction algorithm: sorting cumulative
distance entries along each reconstructed path (`sortedEntries`, `reconstructedPath`), extracting
the active vertex labels (`activeLabels`), directed edges (`readOffGraph`), edge weights
(`readOffWeight`), and boundary set (`readOffBoundary`), and proving that any exact reconstruction
table yields a `NetworkGraph` isomorphic to the underlying network (`exact_readOff_iso`).

## Main declarations

- **Sorted paths and read-off network components**:
  `sortedEntries`, `reconstructedPath`, `activeLabels`, `mem_activeLabels_iff`, `readOffGraph`,
  `readOffGraph_adj`, `readOffWeight`, `readOffBoundary`, `mem_readOffBoundary_iff`.
- **Exact reconstruction table and read-off isomorphism**:
  `IsExactTable`, `exact_readOff_iso`, `exact_readOff_weight_eq_diff`, `readOff_iso_of_table_map`.

## Source correspondence

All references are to `section2.tex` (`arXiv:1804.04574v2`, Section 2.4):
- Equation (10) (sorted reconstructed paths):
  `sortedEntries`, `reconstructedPath`.
- Algorithm 1, line 12 (Read off the graph from reconstructed paths):
  `activeLabels`, `readOffGraph`, `readOffWeight`, `readOffBoundary`, `IsExactTable`,
  `exact_readOff_iso`.

## Formalization notes

None. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section ReadOff

/-- Entries of `R u v` sorted in nondecreasing order of cumulative distance `δ` (strictly
increasing on any sound table). -/
noncomputable def sortedEntries {B : Type*} (R : ReconTable B) (u v : B) :
    List (AlgLabel B × ℝ) := by
  classical
  exact ((R u v).image Prod.snd).sort.filterMap fun δ ↦
    if h : ∃ a, (a, δ) ∈ R u v then some (h.choose, δ) else none
lemma sortedEntries_def {B : Type*} (R : ReconTable B) (u v : B) :
    sortedEntries R u v = by
      classical
      exact ((R u v).image Prod.snd).sort.filterMap fun δ ↦
        if h : ∃ a, (a, δ) ∈ R u v then some (h.choose, δ) else none := rfl

/-- Reconstructed vertex label sequence along the route from `u` to `v`. -/
noncomputable def reconstructedPath {B : Type*} (R : ReconTable B) (u v : B) :
    List (AlgLabel B) := (sortedEntries R u v).map Prod.fst
lemma reconstructedPath_def {B : Type*} (R : ReconTable B) (u v : B) :
    reconstructedPath R u v = (sortedEntries R u v).map Prod.fst := rfl

/-- All active labels in `R`: every boundary label `Sum.inl b` together with every label appearing
in any table entry `R u v`. -/
noncomputable def activeLabels {B : Type*} [Fintype B] (R : ReconTable B) : Finset (AlgLabel B) :=
  by
  classical
  exact (Finset.univ.image Sum.inl) ∪
    (Finset.univ.biUnion fun u : B ↦ Finset.univ.biUnion fun v : B ↦ (R u v).image Prod.fst)
lemma activeLabels_def {B : Type*} [Fintype B] (R : ReconTable B) :
    activeLabels R = by
      classical
      exact (Finset.univ.image Sum.inl) ∪
        (Finset.univ.biUnion fun u : B ↦
          Finset.univ.biUnion fun v : B ↦ (R u v).image Prod.fst) := rfl
@[simp, grind =] theorem mem_activeLabels_iff {B : Type*} [Fintype B] (R : ReconTable B)
    (a : AlgLabel B) :
    a ∈ activeLabels R ↔ (∃ b : B, a = Sum.inl b) ∨ ∃ u v : B, ∃ δ : ℝ, (a, δ) ∈ R u v := by
  classical
  simp only [activeLabels_def, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun h ↦ h.imp (fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩)
      (fun ⟨u, v, _, δ, hm, ha⟩ ↦ ⟨u, v, δ, ha ▸ hm⟩),
    fun h ↦ h.imp (fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩) (fun ⟨u, v, δ, hm⟩ ↦ ⟨u, v, a, δ, hm, rfl⟩)⟩

/-- Directed graph read off from a reconstruction table `R` on `{a // a ∈ activeLabels R}`. -/
noncomputable def readOffGraph {B : Type*} [Fintype B] (R : ReconTable B) :
    Digraph {a // a ∈ activeLabels R} where
  Adj a₁ a₂ := ∃ u v : B, (a₁.1, a₂.1) ∈ pathArcs (reconstructedPath R u v)
lemma readOffGraph_def {B : Type*} [Fintype B] (R : ReconTable B) :
    readOffGraph R =
      ⟨fun a₁ a₂ ↦ ∃ u v : B, (a₁.1, a₂.1) ∈ pathArcs (reconstructedPath R u v)⟩ := rfl
@[simp, grind =] theorem readOffGraph_adj {B : Type*} [Fintype B] (R : ReconTable B)
    (a₁ a₂ : {a // a ∈ activeLabels R}) :
    (readOffGraph R).Adj a₁ a₂ ↔
      ∃ u v : B, (a₁.1, a₂.1) ∈ pathArcs (reconstructedPath R u v) := Iff.rfl

/-- Edge weight read off from `R` as the cumulative-distance difference `δ₂ - δ₁` of consecutive
entries in `sortedEntries R u v` (or `0` if none exist). -/
noncomputable def readOffWeight {B : Type*} [Fintype B] (R : ReconTable B)
    (a₁ a₂ : {a // a ∈ activeLabels R}) : ℝ := by
  classical
  exact if h : ∃ u v : B, ∃ δ₁ δ₂ : ℝ,
      ((a₁.1, δ₁), (a₂.1, δ₂)) ∈ pathArcs (sortedEntries R u v)
    then h.choose_spec.choose_spec.choose_spec.choose - h.choose_spec.choose_spec.choose
    else 0
lemma readOffWeight_def {B : Type*} [Fintype B] (R : ReconTable B)
    (a₁ a₂ : {a // a ∈ activeLabels R}) :
    readOffWeight R a₁ a₂ = by
      classical
      exact if h : ∃ u v : B, ∃ δ₁ δ₂ : ℝ,
          ((a₁.1, δ₁), (a₂.1, δ₂)) ∈ pathArcs (sortedEntries R u v)
        then h.choose_spec.choose_spec.choose_spec.choose - h.choose_spec.choose_spec.choose
        else 0 := rfl

/-- Boundary vertices of the read-off network: all `Sum.inl b` in `{a // a ∈ activeLabels R}`. -/
noncomputable def readOffBoundary {B : Type*} [Fintype B] (R : ReconTable B) :
    Finset {a // a ∈ activeLabels R} := by
  classical
  exact Finset.univ.image fun b : B ↦
    ⟨Sum.inl b, (mem_activeLabels_iff R (Sum.inl b)).2 (Or.inl ⟨b, rfl⟩)⟩
lemma readOffBoundary_def {B : Type*} [Fintype B] (R : ReconTable B) :
    readOffBoundary R = by
      classical
      exact Finset.univ.image fun b : B ↦
        ⟨Sum.inl b, (mem_activeLabels_iff R (Sum.inl b)).2 (Or.inl ⟨b, rfl⟩)⟩ := rfl
@[simp, grind =] theorem mem_readOffBoundary_iff {B : Type*} [Fintype B] (R : ReconTable B)
    (a : {a // a ∈ activeLabels R}) :
    a ∈ readOffBoundary R ↔ ∃ b : B, a.1 = Sum.inl b := by
  classical
  simp only [readOffBoundary_def, Finset.mem_image, Finset.mem_univ, true_and, Subtype.ext_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩

/-- Predicate packaging exactness of a reconstruction table `R` with respect to `N`: soundness,
route completeness, and unique label assignment for every internal vertex. -/
structure IsExactTable {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V)
    (R : ReconTable {b // b ∈ N.boundary}) : Prop where
  /-- Soundness of `R`. -/
  sound : IsSoundTable N R
  /-- Every vertex on every routing path has an entry at its prefix distance. -/
  complete : ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V},
    x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
    hasDist R u v (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x)
  /-- Every internal vertex carries the same label on every route that passes through it. -/
  unique_label : ∀ {u₁ v₁ u₂ v₂ : {b // b ∈ N.boundary}} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    {x : V} {a₁ a₂ : AlgLabel {b // b ∈ N.boundary}},
    x ∈ N.internalVertices →
    x ∈ (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices →
    x ∈ (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices →
    (a₁, prefixLen N.weight (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices x) ∈ R u₁ v₁ →
    (a₂, prefixLen N.weight (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices x) ∈ R u₂ v₂ →
    a₁ = a₂

private def rDist {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (hne : u ≠ v) (x : V) : ℝ :=
  prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 hne)).vertices x

private lemma rWtPos {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) :
    ∀ e ∈ pathArcs (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices, 0 < N.weight e.1 e.2 :=
  fun _ he ↦ N.route_arcs_weight_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv) he

private lemma rDistInj {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x y : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hy : y ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (heq : rDist N huv x = rDist N huv y) : x = y :=
  prefixLen_inj_of_nodup (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (rWtPos N huv) hx hy heq

private lemma rDistNeEnd {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V} (hxI : x ∈ N.internalVertices)
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    rDist N huv x ≠ 0 ∧ rDist N huv x ≠ N.routeLength u.1 v.1 := by
  have hxB := N.mem_internalVertices_iff.1 hxI
  have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
  refine ⟨fun h0 ↦ ?_, fun hlen ↦ ?_⟩
  · have hh := (prefixLen_eq_zero_iff hnd (rWtPos N huv) hx).1 h0
    rw [N.route_vertices_head?] at hh; exact hxB (Option.some.inj hh ▸ u.2)
  · rw [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)] at hlen
    have hl := (prefixLen_eq_pathLength_iff hnd (rWtPos N huv) hx).1 hlen
    rw [N.route_vertices_getLast?] at hl; exact hxB (Option.some.inj hl ▸ v.2)

private lemma sortedEntries_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) (hS : IsSoundTable N R)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) (φ : V → AlgLabel {b // b ∈ N.boundary})
    (hmem : ∀ e, e ∈ R u v ↔ ∃ x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices,
      e = (φ x, rDist N huv x)) :
    sortedEntries R u v =
      (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices.map
        fun x ↦ (φ x, rDist N huv x) := by
  classical
  set l := (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices
  have hnd_l := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
  have hnd_dl : (l.map (rDist N huv)).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy ↦ rDistInj N huv hx hy hxy) hnd_l
  have htoFinset : (l.map (rDist N huv)).toFinset = (R u v).image Prod.snd := by
    ext δ; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Prod.exists, hmem]
    exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨φ x, rDist N huv x, ⟨x, hx, rfl⟩, he⟩,
      fun ⟨_, _, ⟨x, hx, he⟩, hd⟩ ↦ ⟨x, hx, (Prod.mk.inj he).2.symm.trans hd⟩⟩
  have hpair : (l.map (rDist N huv)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have hlt_pw : ∀ (p : List V), p.Nodup → ∀ (pref : List V), l = pref ++ p →
        p.Pairwise fun x y ↦ rDist N huv x < rDist N huv y := by
      intro p; induction p with
      | nil => intro _ _ _; exact List.Pairwise.nil
      | cons x rest ih =>
        intro hndp pref hl
        refine List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
          ih hndp.of_cons (pref ++ [x]) (by rw [hl]; simp)⟩
        obtain ⟨m, s, rfl⟩ := List.append_of_mem hy
        have hl' : (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices =
            pref ++ x :: m ++ y :: s := by simpa [l, List.append_assoc] using hl
        exact prefixLen_lt_of_before hnd_l (rWtPos N huv) hl'
    exact (hlt_pw l hnd_l [] rfl).imp le_of_lt
  have hsort : ((R u v).image Prod.snd).sort = l.map (rDist N huv) := by
    rw [← htoFinset]; exact (List.toFinset_sort (· ≤ ·) hnd_dl).2 hpair
  rw [sortedEntries_def, hsort, List.filterMap_map]
  have hstep : ∀ (p : List V), (∀ x ∈ p, x ∈ l) →
      p.filterMap (fun x ↦ if h : ∃ a, (a, rDist N huv x) ∈ R u v then
        some (h.choose, rDist N huv x) else none) =
      p.map (fun x ↦ (φ x, rDist N huv x)) := by
    intro p hp; induction p with
    | nil => rfl
    | cons x rest ih =>
      have hx : x ∈ l := hp x List.mem_cons_self
      have hex : ∃ a, (a, rDist N huv x) ∈ R u v := ⟨φ x, (hmem _).2 ⟨x, hx, rfl⟩⟩
      simp only [List.filterMap_cons, List.map_cons, dite_eq_left hex]
      rw [hS.dist_unique hex.choose_spec ((hmem _).2 ⟨x, hx, rfl⟩),
        ih fun y hy ↦ hp y (List.mem_cons_of_mem x hy)]
  exact hstep l fun _ hx ↦ hx

private lemma rDist_arc_diff {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x y : V}
    (he : (x, y) ∈ pathArcs (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    rDist N huv y - rDist N huv x = N.weight x y := by
  obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 he
  have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv); rw [hl] at hnd
  have hxp : x ∉ p := fun hx ↦ (List.nodup_append.1 hnd).2.2 x hx x List.mem_cons_self rfl
  have hypx : y ∉ p ++ [x] := by
    have hnd' : ((p ++ [x]) ++ y :: s).Nodup := by simpa [List.append_assoc] using hnd
    exact fun hy ↦ (List.nodup_append.1 hnd').2.2 y hy y List.mem_cons_self rfl
  have hpx : prefixTo (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x = p ++ [x] := by
    rw [hl]; exact prefixTo_append_cons hxp
  have hpy : prefixTo (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices y =
      (p ++ [x]) ++ [y] := by
    rw [hl, show p ++ x :: y :: s = (p ++ [x]) ++ y :: s by simp [List.append_assoc]]
    exact prefixTo_append_cons hypx
  have hlen : pathLength N.weight ((p ++ [x]) ++ [y]) =
      pathLength N.weight (p ++ [x]) + N.weight x y := by
    simpa [List.append_assoc] using pathLength_append_cons N.weight p x [y]
  simp only [rDist, prefixLen_def, hpx, hpy, hlen]; ring

private noncomputable def transportNetworkGraph {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (N : NetworkGraph V₁) (G : Digraph V₂) (w : V₂ → V₂ → ℝ)
    (B : Finset V₂) (e : V₁ ≃ V₂)
    (hadj : ∀ u v, G.Adj (e u) (e v) ↔ N.graph.Adj u v)
    (hwt : ∀ {u v}, N.graph.Adj u v → w (e u) (e v) = N.weight u v)
    (hbd : ∀ v, e v ∈ B ↔ v ∈ N.boundary) :
    {NR : NetworkGraph V₂ // NR.graph = G ∧ NR.weight = w ∧ NR.boundary = B ∧
      ∃ φ : NetworkIso N NR, φ.toEquiv = e} := by
  let gHom : N.graph.Hom G := { toFun := e, map_rel' := fun h ↦ (hadj _ _).2 h }
  have hsymm_bd : ∀ {a : V₂}, a ∈ B → e.symm a ∈ N.boundary := fun ha ↦
    (hbd _).1 (by simpa using ha)
  let mkRoute : ∀ {a₁ a₂ : V₂}, a₁ ∈ B → a₂ ∈ B → a₁ ≠ a₂ → TauCeti.ArrowWalk G.AdjHom a₁ a₂ :=
    fun {a₁ a₂} ha₁ ha₂ hne ↦ by
      have hw := gHom.mapArrowWalk (N.route (hsymm_bd ha₁) (hsymm_bd ha₂)
        (e.symm.injective.ne hne))
      have he1 : gHom (e.symm a₁) = a₁ := e.apply_symm_apply a₁
      have he2 : gHom (e.symm a₂) = a₂ := e.apply_symm_apply a₂
      exact he1 ▸ he2 ▸ hw
  have hcast : ∀ {s₁ t₁ s₂ t₂ : V₂} (hs : s₁ = s₂) (ht : t₁ = t₂)
      (p : TauCeti.ArrowWalk G.AdjHom s₁ t₁),
      (hs ▸ ht ▸ p : TauCeti.ArrowWalk G.AdjHom s₂ t₂).vertices = p.vertices := by
    intro _ _ _ _ hs ht _; subst hs ht; rfl
  have hmk : ∀ {a₁ a₂ : V₂} (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (hne : a₁ ≠ a₂),
      (mkRoute ha₁ ha₂ hne).vertices =
        (N.route (hsymm_bd ha₁) (hsymm_bd ha₂) (e.symm.injective.ne hne)).vertices.map e :=
    fun ha₁ ha₂ hne ↦ (hcast _ _ _).trans (gHom.vertices_mapArrowWalk _)
  let NR : NetworkGraph V₂ := {
    graph := G
    loopless := fun a ha ↦ by
      obtain ⟨x, rfl⟩ := e.surjective a; exact N.loopless x ((hadj x x).1 ha)
    weight := w
    weight_pos := fun {a₁ a₂} ha ↦ by
      obtain ⟨x, rfl⟩ := e.surjective a₁; obtain ⟨y, rfl⟩ := e.surjective a₂
      have hxy := (hadj x y).1 ha; rw [hwt hxy]; exact N.weight_pos hxy
    boundary := B
    route := mkRoute
    route_isPath := fun ha₁ ha₂ hne ↦ by
      rw [TauCeti.ArrowWalk.isPath_def, hmk ha₁ ha₂ hne]
      exact (N.route_vertices_nodup _ _ _).map e.injective
    route_no_internal_boundary := fun ha₁ ha₂ hne x hx hxB ↦ by
      rw [hmk ha₁ ha₂ hne, List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      rcases N.route_no_internal_boundary _ _ _ hy ((hbd y).1 hxB) with h | h
      · exact Or.inl (by rw [h]; exact e.apply_symm_apply _)
      · exact Or.inr (by rw [h]; exact e.apply_symm_apply _)
    source_tree_consistent := fun ha ha₁ ha₂ h₁ h₂ ↦ by
      rw [hmk ha ha₁ h₁, hmk ha ha₂ h₂]
      exact (N.source_tree_consistent _ _ _ _ _).map e.injective
    receiver_tree_consistent := fun ha ha₁ ha₂ h₁ h₂ ↦ by
      rw [hmk ha₁ ha h₁, hmk ha₂ ha h₂]
      exact (N.receiver_tree_consistent _ _ _ _ _).map e.injective
  }
  refine ⟨NR, rfl, rfl, rfl, {
    toEquiv := e, map_adj_iff := hadj, map_weight_eq := hwt, mem_boundary_iff := hbd
    map_route_vertices := fun {b₁ b₂} hb₁ hb₂ hne ↦ by
      have h1 := hmk ((hbd b₁).2 hb₁) ((hbd b₂).2 hb₂) (e.injective.ne hne)
      exact h1.trans (congrArg (List.map e) (N.route_vertices_congr
        (e.symm_apply_apply b₁) (e.symm_apply_apply b₂) _ _ _ hb₁ hb₂ hne))
  }, rfl⟩

/-- Exact read-off theorem: given an exact table `R` for a network graph `N` with no unused edges
and no isolated internal vertices, reading off vertices (`activeLabels R`), arcs
(`readOffGraph R`), weights (`readOffWeight R`), and routes (`reconstructedPath R`) produces a
genuine `NetworkGraph {a // a ∈ activeLabels R}` together with a `NetworkIso` whose induced
boundary bijection maps each boundary vertex `b` to `Sum.inl b`. -/
theorem exact_readOff_iso {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary})
    (hEx : IsExactTable N R) (hno : N.NoUnusedEdges) (hiso : N.HasNoIsolatedInternal) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels R}) (φ : NetworkIso N NR),
      NR.graph = readOffGraph R ∧
      NR.weight = readOffWeight R ∧
      NR.boundary = readOffBoundary R ∧
      (∀ {u v : {b // b ∈ N.boundary}} (hu : (⟨Sum.inl u, (mem_activeLabels_iff R _).2
          (Or.inl ⟨u, rfl⟩)⟩ : {a // a ∈ activeLabels R}) ∈ NR.boundary)
        (hv : (⟨Sum.inl v, (mem_activeLabels_iff R _).2
          (Or.inl ⟨v, rfl⟩)⟩ : {a // a ∈ activeLabels R}) ∈ NR.boundary)
        (hne : (⟨Sum.inl u, _⟩ : {a // a ∈ activeLabels R}) ≠ ⟨Sum.inl v, _⟩),
        (NR.route hu hv hne).vertices.map Subtype.val = reconstructedPath R u v) ∧
      (∀ b : {b // b ∈ N.boundary}, (φ.boundaryEquiv b).1.1 = Sum.inl b) := by
  classical
  have hex_int : ∀ x ∈ N.internalVertices, ∃ (u v : {b // b ∈ N.boundary}) (huv : u ≠ v)
      (_ : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) (a : AlgLabel _),
      (a, rDist N huv x) ∈ R u v := by
    intro x hx
    obtain ⟨b₁, b₂, hb₁, hb₂, hne, hmem⟩ := N.exists_mem_route_of_internal hno hiso hx
    have huv : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨a, ha⟩ := hEx.complete huv hmem
    exact ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, huv, hmem, a, ha⟩
  let lbl : V → AlgLabel {b // b ∈ N.boundary} := fun x ↦
    if hxB : x ∈ N.boundary then Sum.inl ⟨x, hxB⟩
    else
      (hex_int x (N.mem_internalVertices_iff.2 hxB)).choose_spec.choose_spec.choose_spec
        |>.choose_spec.choose
  have hlbl_bd : ∀ {x : V} (hxB : x ∈ N.boundary), lbl x = Sum.inl ⟨x, hxB⟩ :=
    fun hxB ↦ dite_eq_left hxB
  have hlbl_mem : ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V},
      x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
      (lbl x, rDist N huv x) ∈ R u v := by
    intro u v huv x hx; by_cases hxB : x ∈ N.boundary
    · rw [hlbl_bd hxB]
      have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
      rcases N.route_no_internal_boundary u.2 v.2 (Subtype.coe_ne_coe.2 huv) hx hxB with rfl | rfl
      · rw [rDist, (prefixLen_eq_zero_iff hnd (rWtPos N huv) hx).2
          (N.route_vertices_head? _ _ _)]
        exact hEx.sound.start_mem huv
      · have hlen : rDist N huv v.1 = N.routeLength u.1 v.1 := by
          rw [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)]
          exact (prefixLen_eq_pathLength_iff hnd (rWtPos N huv) hx).2
            (N.route_vertices_getLast? _ _ _)
        rw [hlen]; exact hEx.sound.end_mem huv
    · have hxI : x ∈ N.internalVertices := N.mem_internalVertices_iff.2 hxB
      simp only [lbl, dite_eq_right hxB]
      obtain ⟨a, ha⟩ := hEx.complete huv hx
      have huniq := hEx.unique_label
        (hex_int x hxI).choose_spec.choose_spec.choose huv hxI
        (hex_int x hxI).choose_spec.choose_spec.choose_spec.choose hx
        (hex_int x hxI).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec ha
      rwa [huniq]
  have hlbl_active : ∀ x : V, lbl x ∈ activeLabels R := by
    intro x; by_cases hxB : x ∈ N.boundary
    · exact (mem_activeLabels_iff R _).2 (Or.inl ⟨⟨x, hxB⟩, hlbl_bd hxB⟩)
    · obtain ⟨u, v, huv, hx, _, _⟩ := hex_int x (N.mem_internalVertices_iff.2 hxB)
      exact (mem_activeLabels_iff R _).2 (Or.inr ⟨u, v, rDist N huv x, hlbl_mem huv hx⟩)
  have hlbl_not_inl : ∀ {x : V}, x ∈ N.internalVertices → ∀ b, lbl x ≠ Sum.inl b := by
    intro x hxI b heq
    obtain ⟨u, v, huv, hx, _, _⟩ := hex_int x hxI
    have hne := rDistNeEnd N huv hxI hx
    rcases hEx.sound.inl_eq_endpoints huv (heq ▸ hlbl_mem huv hx) with ⟨_, h0⟩ | ⟨_, hlen⟩
    · exact hne.1 h0
    · exact hne.2 hlen
  have hlbl_inj : Function.Injective lbl := by
    intro x₁ x₂ heq; by_cases h1 : x₁ ∈ N.boundary <;> by_cases h2 : x₂ ∈ N.boundary
    · rw [hlbl_bd h1, hlbl_bd h2] at heq; exact congrArg Subtype.val (Sum.inl.inj heq)
    · exact (hlbl_not_inl (N.mem_internalVertices_iff.2 h2) ⟨x₁, h1⟩
        (heq.symm.trans (hlbl_bd h1))).elim
    · exact (hlbl_not_inl (N.mem_internalVertices_iff.2 h1) ⟨x₂, h2⟩
        (heq.trans (hlbl_bd h2))).elim
    · have hx₁I := N.mem_internalVertices_iff.2 h1; have hx₂I := N.mem_internalVertices_iff.2 h2
      obtain ⟨u₁, v₁, h₁, hx₁, _, _⟩ := hex_int x₁ hx₁I
      obtain ⟨u₂, v₂, h₂, hx₂, _, _⟩ := hex_int x₂ hx₂I
      rcases hl : lbl x₁ with b | k
      · exact (hlbl_not_inl hx₁I b hl).elim
      · exact (hEx.sound.label_coherence h₁ h₂ hx₁ hx₂ (hl ▸ hlbl_mem h₁ hx₁)
          ((heq.symm.trans hl) ▸ hlbl_mem h₂ hx₂)).1
  have hlbl_surj : ∀ a : {a // a ∈ activeLabels R}, ∃ x : V, lbl x = a.1 := by
    intro ⟨a, ha⟩
    rcases (mem_activeLabels_iff R a).1 ha with ⟨b, rfl⟩ | ⟨u, v, δ, hmem⟩
    · exact ⟨b.1, hlbl_bd b.2⟩
    · have huv : u ≠ v := by
        rintro rfl; rw [hEx.sound.diag_empty u] at hmem; exact Finset.notMem_empty _ hmem
      obtain ⟨x, hx, hδ⟩ := hEx.sound.mem_exists_vertex huv hmem
      have hm' : (a, rDist N huv x) ∈ R u v := by simpa [rDist, ← hδ] using hmem
      exact ⟨x, hEx.sound.dist_unique (hlbl_mem huv hx) hm'⟩
  let eV : V ≃ {a // a ∈ activeLabels R} :=
    Equiv.ofBijective (fun x ↦ ⟨lbl x, hlbl_active x⟩)
      ⟨fun _ _ h ↦ hlbl_inj (congrArg Subtype.val h),
       fun a ↦ let ⟨x, hx⟩ := hlbl_surj a; ⟨x, Subtype.ext hx⟩⟩
  have hsorted : ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v),
      sortedEntries R u v =
        (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices.map
          fun x ↦ (lbl x, rDist N huv x) := by
    intro u v huv
    refine sortedEntries_eq_map N R hEx.sound huv lbl fun ⟨a, δ⟩ ↦ ?_
    refine ⟨fun hm ↦ ?_, fun ⟨x, hx, he⟩ ↦ he ▸ hlbl_mem huv hx⟩
    obtain ⟨x, hx, hδ⟩ := hEx.sound.mem_exists_vertex huv hm
    exact ⟨x, hx, Prod.ext (hEx.sound.dist_unique hm (hδ ▸ hlbl_mem huv hx)) hδ⟩
  have hrecon : ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v),
      reconstructedPath R u v = (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices.map lbl :=
    fun huv ↦ by rw [reconstructedPath_def, hsorted huv, List.map_map]; rfl
  have hsorted_diag : ∀ u, sortedEntries R u u = [] := fun u ↦ by
    rw [sortedEntries_def, hEx.sound.diag_empty u]; simp
  have hadj_iff : ∀ x y : V, (readOffGraph R).Adj (eV x) (eV y) ↔ N.graph.Adj x y := by
    intro x y; rw [readOffGraph_adj]
    refine ⟨fun ⟨u, v, he⟩ ↦ ?_, fun hadj ↦ ?_⟩
    · by_cases huv : u = v
      · subst huv; rw [reconstructedPath_def, hsorted_diag u] at he
        exact (List.not_mem_nil he).elim
      · rw [hrecon huv, pathArcs_map, List.mem_map] at he
        obtain ⟨⟨x', y'⟩, hxy', hpair⟩ := he
        rw [← hlbl_inj (Prod.mk.inj hpair).1, ← hlbl_inj (Prod.mk.inj hpair).2]
        exact N.route_arcs_adj u.2 v.2 (Subtype.coe_ne_coe.2 huv) hxy'
    · obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := hno x y hadj
      have huv : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      refine ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ?_⟩
      rw [hrecon huv, pathArcs_map]; exact List.mem_map.2 ⟨(x, y), he, rfl⟩
  have hwt_eq : ∀ {x y : V}, N.graph.Adj x y → readOffWeight R (eV x) (eV y) = N.weight x y := by
    intro x y hadj
    obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := hno x y hadj
    have huv₀ : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    have hex : ∃ u v : {b // b ∈ N.boundary}, ∃ δ₁ δ₂ : ℝ,
        (((eV x).1, δ₁), ((eV y).1, δ₂)) ∈ pathArcs (sortedEntries R u v) := by
      refine ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, rDist N huv₀ x, rDist N huv₀ y, ?_⟩
      rw [hsorted huv₀, pathArcs_map]; exact List.mem_map.2 ⟨(x, y), he, rfl⟩
    rw [readOffWeight_def, dite_eq_left hex]
    have hdiff : ∀ {u v : {b // b ∈ N.boundary}} {δ₁ δ₂ : ℝ},
        (((eV x).1, δ₁), ((eV y).1, δ₂)) ∈ pathArcs (sortedEntries R u v) →
        δ₂ - δ₁ = N.weight x y := by
      intro u v δ₁ δ₂ hsp
      have huv : u ≠ v := by
        rintro rfl; rw [hsorted_diag u, pathArcs_nil] at hsp; exact List.not_mem_nil hsp
      rw [hsorted huv, pathArcs_map, List.mem_map] at hsp
      obtain ⟨⟨x', y'⟩, hxy', hpair⟩ := hsp
      have hp1 := Prod.mk.inj (Prod.mk.inj hpair).1
      have hp2 := Prod.mk.inj (Prod.mk.inj hpair).2
      have hx' : x' = x := hlbl_inj hp1.1; have hy' : y' = y := hlbl_inj hp2.1
      subst hx' hy'; rw [← hp1.2, ← hp2.2]; exact rDist_arc_diff N huv hxy'
    exact hdiff hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hbd_iff : ∀ x : V, eV x ∈ readOffBoundary R ↔ x ∈ N.boundary := fun x ↦ by
    rw [mem_readOffBoundary_iff]
    exact ⟨fun ⟨b, hb⟩ ↦ by rw [hlbl_inj (hb.trans (hlbl_bd b.2).symm)]; exact b.2,
      fun hxB ↦ ⟨⟨x, hxB⟩, hlbl_bd hxB⟩⟩
  obtain ⟨NR, hG, hW, hB, φ, hφe⟩ :=
    transportNetworkGraph N (readOffGraph R) (readOffWeight R) (readOffBoundary R) eV
      hadj_iff hwt_eq hbd_iff
  refine ⟨NR, φ, hG, hW, hB, fun {u v} hu hv hne ↦ ?_, fun b ↦ ?_⟩
  · have huv : u ≠ v := fun h ↦ hne (Subtype.ext (by rw [h]))
    have heu : eV u.1 = ⟨Sum.inl u, (mem_activeLabels_iff R _).2 (Or.inl ⟨u, rfl⟩)⟩ :=
      Subtype.ext (hlbl_bd u.2)
    have hev : eV v.1 = ⟨Sum.inl v, (mem_activeLabels_iff R _).2 (Or.inl ⟨v, rfl⟩)⟩ :=
      Subtype.ext (hlbl_bd v.2)
    have hmap := φ.map_route_vertices u.2 v.2 (Subtype.coe_ne_coe.2 huv)
    have hrc := NR.route_vertices_congr (hφe.symm ▸ heu).symm (hφe.symm ▸ hev).symm hu hv hne
      ((φ.mem_boundary_iff u.1).2 u.2) ((φ.mem_boundary_iff v.1).2 v.2)
      (φ.toEquiv.injective.ne (Subtype.coe_ne_coe.2 huv))
    rw [hrc, hmap, List.map_map, hrecon huv]
    refine List.map_congr_left fun x _ ↦ ?_
    change (φ.toEquiv x).1 = lbl x; rw [hφe]; rfl
  · change (φ.toEquiv b.1).1 = Sum.inl b; rw [hφe]; exact hlbl_bd b.2

private lemma exact_label_unique_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) (hEx : IsExactTable N R)
    {u₁ v₁ u₂ v₂ : {b // b ∈ N.boundary}} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) {x₁ x₂ : V}
    {a : AlgLabel {b // b ∈ N.boundary}}
    (hx₁ : x₁ ∈ (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
    (hx₂ : x₂ ∈ (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices)
    (hm₁ : (a, rDist N h₁ x₁) ∈ R u₁ v₁) (hm₂ : (a, rDist N h₂ x₂) ∈ R u₂ v₂) : x₁ = x₂ := by
  cases a with
  | inl b =>
    have hvertex : ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V},
        x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
        (Sum.inl b, rDist N huv x) ∈ R u v → x = b.1 := by
      intro u v huv x hx hm
      have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
      rcases hEx.sound.inl_eq_endpoints huv hm with ⟨rfl, h0⟩ | ⟨rfl, hlen⟩
      · have hh := (prefixLen_eq_zero_iff hnd (rWtPos N huv) hx).1 h0
        rw [N.route_vertices_head?] at hh; exact (Option.some.inj hh).symm
      · rw [rDist, N.routeLength_eq u.2 b.2 (Subtype.coe_ne_coe.2 huv)] at hlen
        have hl := (prefixLen_eq_pathLength_iff hnd (rWtPos N huv) hx).1 hlen
        rw [N.route_vertices_getLast?] at hl; exact (Option.some.inj hl).symm
    exact (hvertex h₁ hx₁ hm₁).trans (hvertex h₂ hx₂ hm₂).symm
  | inr k => exact (hEx.sound.label_coherence h₁ h₂ hx₁ hx₂ hm₁ hm₂).1

private lemma sortedEntries_eq_map_of_exact {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) (hEx : IsExactTable N R)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) :
    ∃ φ : V → AlgLabel {b // b ∈ N.boundary},
      (∀ x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices,
        (φ x, rDist N huv x) ∈ R u v) ∧
      sortedEntries R u v =
        (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices.map
          fun x ↦ (φ x, rDist N huv x) := by
  classical
  let φ : V → AlgLabel {b // b ∈ N.boundary} := fun x ↦
    if hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices then
      (hEx.complete huv hx).choose
    else Sum.inl u
  have hφ : ∀ x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices,
      (φ x, rDist N huv x) ∈ R u v := fun x hx ↦ by
    dsimp only [φ]; rw [dite_eq_left hx]; exact (hEx.complete huv hx).choose_spec
  refine ⟨φ, hφ, sortedEntries_eq_map N R hEx.sound huv φ fun ⟨a, δ⟩ ↦ ?_⟩
  refine ⟨fun hm ↦ ?_, fun ⟨x, hx, he⟩ ↦ he ▸ hφ x hx⟩
  obtain ⟨x, hx, hδ⟩ := hEx.sound.mem_exists_vertex huv hm
  exact ⟨x, hx, Prod.ext (hEx.sound.dist_unique hm (hδ ▸ hφ x hx)) hδ⟩

private lemma exact_sortedEntries_arc_witness {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) (hEx : IsExactTable N R)
    {a₁ a₂ : AlgLabel {b // b ∈ N.boundary}} {u v : {b // b ∈ N.boundary}} {δ₁ δ₂ : ℝ}
    (he : ((a₁, δ₁), (a₂, δ₂)) ∈ pathArcs (sortedEntries R u v)) :
    ∃ (huv : u ≠ v) (x y : V),
      x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧
      y ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧
      (a₁, rDist N huv x) ∈ R u v ∧ (a₂, rDist N huv y) ∈ R u v ∧
      δ₂ - δ₁ = N.weight x y := by
  have huv : u ≠ v := by
    rintro rfl; rw [sortedEntries_def, hEx.sound.diag_empty u] at he; simp at he
  obtain ⟨φ, hφ, hsorted⟩ := sortedEntries_eq_map_of_exact N R hEx huv
  rw [hsorted, pathArcs_map, List.mem_map] at he
  obtain ⟨⟨x, y⟩, hxy, hpair⟩ := he
  have hp1 := Prod.mk.inj (Prod.mk.inj hpair).1
  have hp2 := Prod.mk.inj (Prod.mk.inj hpair).2
  have hx := (mem_of_mem_pathArcs hxy).1; have hy := (mem_of_mem_pathArcs hxy).2
  refine ⟨huv, x, y, hx, hy, hp1.1 ▸ hφ x hx, hp2.1 ▸ hφ y hy, ?_⟩
  rw [← hp1.2, ← hp2.2]; exact rDist_arc_diff N huv hxy

/-- On any exact reconstruction table `R`, `readOffWeight R a₁ a₂` equals the cumulative-distance
difference `δ₂ - δ₁` along every sorted path containing consecutive entries
`(a₁, δ₁), (a₂, δ₂)`. -/
theorem exact_readOff_weight_eq_diff {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) (hEx : IsExactTable N R)
    {a₁ a₂ : {a // a ∈ activeLabels R}} {u v : {b // b ∈ N.boundary}} {δ₁ δ₂ : ℝ}
    (he : ((a₁.1, δ₁), (a₂.1, δ₂)) ∈ pathArcs (sortedEntries R u v)) :
    readOffWeight R a₁ a₂ = δ₂ - δ₁ := by
  classical
  have hex : ∃ u' v' : {b // b ∈ N.boundary}, ∃ δ₁' δ₂' : ℝ,
      ((a₁.1, δ₁'), (a₂.1, δ₂')) ∈ pathArcs (sortedEntries R u' v') := ⟨u, v, δ₁, δ₂, he⟩
  rw [readOffWeight_def, dite_eq_left hex]
  obtain ⟨huv, x, y, hx, hy, hm₁, hm₂, hdiff⟩ :=
    exact_sortedEntries_arc_witness N R hEx he
  obtain ⟨huv', x', y', hx', hy', hm₁', hm₂', hdiff'⟩ :=
    exact_sortedEntries_arc_witness N R hEx hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hxx : x = x' := exact_label_unique_vertex N R hEx huv huv' hx hx' hm₁ hm₁'
  have hyy : y = y' := exact_label_unique_vertex N R hEx huv huv' hy hy' hm₂ hm₂'
  rw [hdiff', ← hxx, ← hyy, ← hdiff]

private lemma list_map_filterMap {α β γ : Type*} (f : α → Option β) (g : β → γ) :
    ∀ l : List α, (l.filterMap f).map g = l.filterMap fun x ↦ (f x).map g
  | [] => rfl
  | x :: xs => by cases h : f x <;> simp [h, list_map_filterMap f g xs]

/-- Any two network graphs (without unused edges or isolated internal vertices) admitting exact
reconstruction tables related by label transport `Sum.map eB id` are isomorphic via an
isomorphism extending `eB`. -/
theorem readOff_iso_of_table_map {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂)
    (R₁ : ReconTable {b // b ∈ N₁.boundary}) (R₂ : ReconTable {b // b ∈ N₂.boundary})
    (hEx₁ : IsExactTable N₁ R₁) (hno₁ : N₁.NoUnusedEdges) (hiso₁ : N₁.HasNoIsolatedInternal)
    (hEx₂ : IsExactTable N₂ R₂) (hno₂ : N₂.NoUnusedEdges) (hiso₂ : N₂.HasNoIsolatedInternal)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary})
    (hmap : ∀ (u v : {b // b ∈ N₁.boundary}) (a : AlgLabel {b // b ∈ N₁.boundary}) (δ : ℝ),
      (a, δ) ∈ R₁ u v ↔ (Sum.map eB id a, δ) ∈ R₂ (eB u) (eB v)) :
    ∃ φ : NetworkIso N₁ N₂, φ.boundaryEquiv = eB := by
  classical
  let mapLbl : AlgLabel {b // b ∈ N₁.boundary} → AlgLabel {b // b ∈ N₂.boundary} :=
    Sum.map eB id
  let invLbl : AlgLabel {b // b ∈ N₂.boundary} → AlgLabel {b // b ∈ N₁.boundary} :=
    Sum.map eB.symm id
  have hmap_inv : ∀ a, invLbl (mapLbl a) = a := fun a ↦ by cases a <;> simp [mapLbl, invLbl]
  have hinv_map : ∀ a', mapLbl (invLbl a') = a' := fun a' ↦ by cases a' <;> simp [mapLbl, invLbl]
  have hmapLbl_inj : Function.Injective mapLbl :=
    fun a₁ a₂ h ↦ by simpa [hmap_inv] using congrArg invLbl h
  have hact_iff : ∀ a, a ∈ activeLabels R₁ ↔ mapLbl a ∈ activeLabels R₂ := fun a ↦ by
    simp only [mem_activeLabels_iff]; constructor
    · rintro (⟨b, rfl⟩ | ⟨u, v, δ, hm⟩)
      · exact Or.inl ⟨eB b, rfl⟩
      · exact Or.inr ⟨eB u, eB v, δ, (hmap u v a δ).1 hm⟩
    · rintro (⟨b', hb'⟩ | ⟨u', v', δ, hm'⟩)
      · obtain ⟨b, rfl⟩ := eB.surjective b'
        have ha : a = Sum.inl b := hmapLbl_inj (hb'.trans rfl)
        exact Or.inl ⟨b, ha⟩
      · obtain ⟨u, rfl⟩ := eB.surjective u'; obtain ⟨v, rfl⟩ := eB.surjective v'
        exact Or.inr ⟨u, v, δ, (hmap u v a δ).2 hm'⟩
  let eA : {a // a ∈ activeLabels R₁} ≃ {a // a ∈ activeLabels R₂} :=
    { toFun := fun a ↦ ⟨mapLbl a.1, (hact_iff a.1).1 a.2⟩
      invFun := fun a' ↦
        ⟨invLbl a'.1, (hact_iff (invLbl a'.1)).2 (by rw [hinv_map]; exact a'.2)⟩
      left_inv := fun a ↦ Subtype.ext (hmap_inv a.1)
      right_inv := fun a' ↦ Subtype.ext (hinv_map a'.1) }
  have hsorted : ∀ u v : {b // b ∈ N₁.boundary},
      sortedEntries R₂ (eB u) (eB v) =
        (sortedEntries R₁ u v).map (fun e ↦ (mapLbl e.1, e.2)) := by
    intro u v
    have himg : (R₂ (eB u) (eB v)).image Prod.snd = (R₁ u v).image Prod.snd := by
      ext δ; simp only [Finset.mem_image, Prod.exists]; constructor
      · rintro ⟨a', w, hm', rfl⟩
        have hm'' : (Sum.map eB id (invLbl a'), w) ∈ R₂ (eB u) (eB v) := by
          change (mapLbl (invLbl a'), w) ∈ _; rw [hinv_map]; exact hm'
        exact ⟨invLbl a', w, (hmap u v _ _).2 hm'', rfl⟩
      · rintro ⟨a, w, hm, rfl⟩; exact ⟨mapLbl a, w, (hmap u v a _).1 hm, rfl⟩
    rw [sortedEntries_def, sortedEntries_def, himg, list_map_filterMap]
    congr 1; funext δ; split_ifs with h₁ h₂ h₂
    · simp only [Option.map_some, Option.some.injEq]
      exact Prod.ext (hEx₂.sound.dist_unique h₁.choose_spec ((hmap u v _ _).1 h₂.choose_spec)) rfl
    · exact (h₂ ⟨invLbl h₁.choose, (hmap u v _ _).2 (by
        change (mapLbl (invLbl h₁.choose), δ) ∈ _; rw [hinv_map]; exact h₁.choose_spec)⟩).elim
    · exact (h₁ ⟨mapLbl h₂.choose, (hmap u v _ _).1 h₂.choose_spec⟩).elim
    · rfl
  have hrecon : ∀ u v : {b // b ∈ N₁.boundary},
      reconstructedPath R₂ (eB u) (eB v) = (reconstructedPath R₁ u v).map mapLbl := fun u v ↦ by
    simp only [reconstructedPath_def, hsorted u v, List.map_map]; rfl
  obtain ⟨NR₁, φ₁, hG₁, hW₁, hB₁, hRoute₁, hBnd₁⟩ := exact_readOff_iso N₁ R₁ hEx₁ hno₁ hiso₁
  obtain ⟨NR₂, φ₂, hG₂, hW₂, hB₂, hRoute₂, hBnd₂⟩ := exact_readOff_iso N₂ R₂ hEx₂ hno₂ hiso₂
  let ψ : NetworkIso NR₁ NR₂ :=
    { toEquiv := eA
      map_adj_iff := fun a₁ a₂ ↦ by
        rw [hG₁, hG₂, readOffGraph_adj, readOffGraph_adj]; constructor
        · rintro ⟨u', v', he⟩
          obtain ⟨u, rfl⟩ := eB.surjective u'; obtain ⟨v, rfl⟩ := eB.surjective v'
          rw [hrecon u v, pathArcs_map, List.mem_map] at he
          obtain ⟨⟨x, y⟩, hxy, hpair⟩ := he
          refine ⟨u, v, ?_⟩
          rwa [← hmapLbl_inj (Prod.mk.inj hpair).1, ← hmapLbl_inj (Prod.mk.inj hpair).2]
        · rintro ⟨u, v, he⟩; refine ⟨eB u, eB v, ?_⟩
          rw [hrecon u v, pathArcs_map]; exact List.mem_map.2 ⟨(a₁.1, a₂.1), he, rfl⟩
      map_weight_eq := fun {a₁ a₂} hadj ↦ by
        rw [hG₁, readOffGraph_adj] at hadj; obtain ⟨u, v, he⟩ := hadj
        rw [reconstructedPath_def, pathArcs_map, List.mem_map] at he
        obtain ⟨⟨e₁, e₂⟩, he₁₂, hpair⟩ := he
        have he1 : a₁.1 = e₁.1 := (Prod.mk.inj hpair).1.symm
        have he2 : a₂.1 = e₂.1 := (Prod.mk.inj hpair).2.symm
        have hs₁ : ((a₁.1, e₁.2), (a₂.1, e₂.2)) ∈ pathArcs (sortedEntries R₁ u v) := by
          simpa [he1, he2] using he₁₂
        have hs₂ : (((eA a₁).1, e₁.2), ((eA a₂).1, e₂.2)) ∈
            pathArcs (sortedEntries R₂ (eB u) (eB v)) := by
          rw [hsorted u v, pathArcs_map, List.mem_map]
          exact ⟨((a₁.1, e₁.2), (a₂.1, e₂.2)), hs₁, rfl⟩
        rw [hW₁, hW₂, exact_readOff_weight_eq_diff N₁ R₁ hEx₁ hs₁,
          exact_readOff_weight_eq_diff N₂ R₂ hEx₂ hs₂]
      mem_boundary_iff := fun a ↦ by
        rw [hB₁, hB₂, mem_readOffBoundary_iff, mem_readOffBoundary_iff]; constructor
        · rintro ⟨b', hb'⟩; obtain ⟨b, rfl⟩ := eB.surjective b'
          exact ⟨b, hmapLbl_inj hb'⟩
        · rintro ⟨b, hb⟩; exact ⟨eB b, by change mapLbl a.1 = Sum.inl (eB b); rw [hb]; rfl⟩
      map_route_vertices := fun {c₁ c₂} hc₁ hc₂ hne ↦ by
        have hc₁' := hc₁; have hc₂' := hc₂
        rw [hB₁, mem_readOffBoundary_iff] at hc₁' hc₂'
        obtain ⟨u, hu⟩ := hc₁'; obtain ⟨v, hv⟩ := hc₂'
        have hu_mem : (⟨Sum.inl u, (mem_activeLabels_iff R₁ _).2
            (Or.inl ⟨u, rfl⟩)⟩ : {a // a ∈ activeLabels R₁}) ∈ NR₁.boundary := by
          rw [hB₁, mem_readOffBoundary_iff]; exact ⟨u, rfl⟩
        have hv_mem : (⟨Sum.inl v, (mem_activeLabels_iff R₁ _).2
            (Or.inl ⟨v, rfl⟩)⟩ : {a // a ∈ activeLabels R₁}) ∈ NR₁.boundary := by
          rw [hB₁, mem_readOffBoundary_iff]; exact ⟨v, rfl⟩
        have huv_ne : (⟨Sum.inl u, (mem_activeLabels_iff R₁ _).2
            (Or.inl ⟨u, rfl⟩)⟩ : {a // a ∈ activeLabels R₁}) ≠
            ⟨Sum.inl v, (mem_activeLabels_iff R₁ _).2 (Or.inl ⟨v, rfl⟩)⟩ := by
          intro h; apply hne; exact Subtype.ext (hu.trans ((congrArg Subtype.val h).trans hv.symm))
        have hu2_mem : (⟨Sum.inl (eB u), (mem_activeLabels_iff R₂ _).2
            (Or.inl ⟨eB u, rfl⟩)⟩ : {a // a ∈ activeLabels R₂}) ∈ NR₂.boundary := by
          rw [hB₂, mem_readOffBoundary_iff]; exact ⟨eB u, rfl⟩
        have hv2_mem : (⟨Sum.inl (eB v), (mem_activeLabels_iff R₂ _).2
            (Or.inl ⟨eB v, rfl⟩)⟩ : {a // a ∈ activeLabels R₂}) ∈ NR₂.boundary := by
          rw [hB₂, mem_readOffBoundary_iff]; exact ⟨eB v, rfl⟩
        have huv2_ne : (⟨Sum.inl (eB u), (mem_activeLabels_iff R₂ _).2
            (Or.inl ⟨eB u, rfl⟩)⟩ : {a // a ∈ activeLabels R₂}) ≠
            ⟨Sum.inl (eB v), (mem_activeLabels_iff R₂ _).2 (Or.inl ⟨eB v, rfl⟩)⟩ := by
          intro h; apply huv_ne; apply Subtype.ext
          exact congrArg Sum.inl (eB.injective (Sum.inl.inj (congrArg Subtype.val h)))
        have hrc1 := NR₁.route_vertices_congr (Subtype.ext hu) (Subtype.ext hv) hc₁ hc₂ hne
          hu_mem hv_mem huv_ne
        have he1 : eA c₁ = ⟨Sum.inl (eB u), (mem_activeLabels_iff R₂ _).2 (Or.inl ⟨eB u, rfl⟩)⟩ :=
          Subtype.ext (by change mapLbl c₁.1 = Sum.inl (eB u); rw [hu]; rfl)
        have he2 : eA c₂ = ⟨Sum.inl (eB v), (mem_activeLabels_iff R₂ _).2 (Or.inl ⟨eB v, rfl⟩)⟩ :=
          Subtype.ext (by change mapLbl c₂.1 = Sum.inl (eB v); rw [hv]; rfl)
        refine (NR₂.route_vertices_congr he1 he2 _ _ _ hu2_mem hv2_mem huv2_ne).trans ?_
        rw [hrc1]
        apply List.map_injective_iff.2 Subtype.val_injective
        rw [hRoute₂, hrecon u v, ← hRoute₁, List.map_map, List.map_map]; rfl }
  refine ⟨(φ₁.trans ψ).trans φ₂.symm, Equiv.ext fun b ↦ ?_⟩
  have h1 : (φ₁.boundaryEquiv b).1.1 = Sum.inl b := hBnd₁ b
  have h2 : (φ₂.boundaryEquiv (eB b)).1.1 = Sum.inl (eB b) := hBnd₂ (eB b)
  apply Subtype.ext
  change φ₂.toEquiv.symm (ψ.toEquiv (φ₁.toEquiv b.1)) = (eB b).1
  have hmid : ψ.toEquiv (φ₁.toEquiv b.1) = φ₂.toEquiv (eB b).1 := by
    apply Subtype.ext
    change mapLbl (φ₁.boundaryEquiv b).1.1 = (φ₂.boundaryEquiv (eB b)).1.1
    rw [h1, h2]; rfl
  rw [hmid, φ₂.toEquiv.symm_apply_apply]

end ReadOff

end Papers.arxiv_1804_04574
