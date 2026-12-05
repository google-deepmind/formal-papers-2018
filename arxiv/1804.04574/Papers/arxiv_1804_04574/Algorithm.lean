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
# Path Correlation Data and the Reconstruction Algorithm

This module defines the standalone Path Correlation Data structure (`PCDData`), formalizes the
junction-discovery and depth-first-search reconstruction procedure (`updatePathAux`, `updatePath`,
`alg1Step`, `alg1Run`, `alg1Reconstruct`), and establishes soundness, junction coverage, and the
`|V^I| * |V^B|^2` internal-insertion bound.

## Main declarations

- **Standalone Path Correlation Data**:
  `PCDData`, `NetworkGraph.toPCD`, `PCDData.comap`, `samePCD_iff_toPCD_eq_comap`.
- **Reconstruction algorithm state and procedures**:
  `AlgLabel`, `ReconTable`, `hasDist`, `insertEntry`, `initReconTable`, `updatePathAux`,
  `updatePath`, `alg1Step`, `alg1Run`, `alg1Reconstruct`.
- **Soundness, coverage, and complexity**:
  `IsSoundTable`, `IsSymmSoundTable`, `alg1Run_sound`, `alg1Run_symmSound`,
  `alg1Run_sourceJunction_mem`, `alg1Run_receiverJunction_mem`, `alg1Run_internal_insertions_le`.

## Source correspondence

All references are to `section2.tex` (`arXiv:1804.04574v2`):
- Section 2.4, Equation (10) (reconstructed path format):
  `AlgLabel`, `ReconTable`.
- Section 2.4, Algorithm 1 (reconstruction algorithm and recursive `UpdatePath` DFS, lines 5--19):
  `initReconTable`, `updatePathAux`, `updatePath`, `alg1Step`, `alg1Run`, `alg1Reconstruct`,
  `alg1Run_sound`, `alg1Run_symmSound`, `alg1Run_sourceJunction_mem`,
  `alg1Run_receiverJunction_mem`.
- Section 2.4 complexity remark (`|V^I| × |V^B|^2` label insertions):
  `alg1Run_internal_insertions_le`.

## Formalization notes

None. See `README.md` for package-wide formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

/-! ### Standalone Path Correlation Data -/

section StandalonePCD

/-- Standalone Path Correlation Data on an abstract boundary vertex type `B`: pairwise route
lengths `|P(b₁, b₂)|`, source PCDs `PCD(b ≺ b₁, b₂)`, and receiver PCDs `PCD(b₁, b₂ ≻ b)`. -/
@[ext]
structure PCDData (B : Type*) where
  /-- Pairwise routing path length `|P(b₁, b₂)|`. -/
  routeLen : B → B → ℝ
  /-- Shared-source path correlation `PCD(b ≺ b₁, b₂)`. -/
  pcdSrc : B → B → B → ℝ
  /-- Shared-receiver path correlation `PCD(b₁, b₂ ≻ b)`. -/
  pcdRcv : B → B → B → ℝ

/-- Pull back Path Correlation Data along a bijection of boundary vertex types. -/
def PCDData.comap {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂) : PCDData B₁ where
  routeLen b₁ b₂ := D.routeLen (e b₁) (e b₂)
  pcdSrc b b₁ b₂ := D.pcdSrc (e b) (e b₁) (e b₂)
  pcdRcv b₁ b₂ b := D.pcdRcv (e b₁) (e b₂) (e b)
lemma PCDData.comap_def {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂) :
    D.comap e = ⟨fun b₁ b₂ ↦ D.routeLen (e b₁) (e b₂), fun b b₁ b₂ ↦ D.pcdSrc (e b) (e b₁) (e b₂),
      fun b₁ b₂ b ↦ D.pcdRcv (e b₁) (e b₂) (e b)⟩ := rfl
@[simp, grind =] theorem PCDData.comap_routeLen {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂)
    (b₁ b₂ : B₁) : (D.comap e).routeLen b₁ b₂ = D.routeLen (e b₁) (e b₂) := rfl
@[simp, grind =] theorem PCDData.comap_pcdSrc {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂)
    (b b₁ b₂ : B₁) : (D.comap e).pcdSrc b b₁ b₂ = D.pcdSrc (e b) (e b₁) (e b₂) := rfl
@[simp, grind =] theorem PCDData.comap_pcdRcv {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂)
    (b₁ b₂ b : B₁) : (D.comap e).pcdRcv b₁ b₂ b = D.pcdRcv (e b₁) (e b₂) (e b) := rfl

/-- Extract the standalone Path Correlation Data on the boundary subtype of a `NetworkGraph`. -/
def NetworkGraph.toPCD {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V) :
    PCDData {b // b ∈ N.boundary} where
  routeLen b₁ b₂ := N.routeLength b₁.1 b₂.1
  pcdSrc b b₁ b₂ := N.pcdSource b.1 b₁.1 b₂.1
  pcdRcv b₁ b₂ b := N.pcdReceiver b₁.1 b₂.1 b.1
lemma NetworkGraph.toPCD_def {V : Type*} [Fintype V] [DecidableEq V] (N : NetworkGraph V) :
    N.toPCD = ⟨fun b₁ b₂ ↦ N.routeLength b₁.1 b₂.1, fun b b₁ b₂ ↦ N.pcdSource b.1 b₁.1 b₂.1,
      fun b₁ b₂ b ↦ N.pcdReceiver b₁.1 b₂.1 b.1⟩ := rfl
@[simp, grind =] theorem NetworkGraph.toPCD_routeLen {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (b₁ b₂ : {b // b ∈ N.boundary}) :
    N.toPCD.routeLen b₁ b₂ = N.routeLength b₁.1 b₂.1 := rfl
@[simp, grind =] theorem NetworkGraph.toPCD_pcdSrc {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (b b₁ b₂ : {b // b ∈ N.boundary}) :
    N.toPCD.pcdSrc b b₁ b₂ = N.pcdSource b.1 b₁.1 b₂.1 := rfl
@[simp, grind =] theorem NetworkGraph.toPCD_pcdRcv {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (b₁ b₂ b : {b // b ∈ N.boundary}) :
    N.toPCD.pcdRcv b₁ b₂ b = N.pcdReceiver b₁.1 b₂.1 b.1 := rfl

/-- Two network graphs have the same PCD along `eB` iff `N₁.toPCD = N₂.toPCD.comap eB`. -/
theorem samePCD_iff_toPCD_eq_comap {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary}) :
    NetworkGraph.SamePCD N₁ N₂ eB ↔ N₁.toPCD = N₂.toPCD.comap eB := by
  rw [NetworkGraph.samePCD_def, PCDData.ext_iff]
  simp only [funext_iff, NetworkGraph.toPCD_routeLen, NetworkGraph.toPCD_pcdSrc,
    NetworkGraph.toPCD_pcdRcv, PCDData.comap_routeLen, PCDData.comap_pcdSrc, PCDData.comap_pcdRcv]

end StandalonePCD

/-! ### Reconstruction Algorithm State and Definitions -/

section AlgorithmDefs

/-- Vertex labels produced during reconstruction: `Sum.inl b` for boundary vertices `b : B` and
`Sum.inr k` for freshly created internal vertex labels `k : ℕ`. -/
abbrev AlgLabel (B : Type*) := Sum B ℕ

/-- Reconstruction table mapping each ordered pair `(u, v)` of boundary vertices to its finite
set of `(label, cumulative distance)` entries. -/
abbrev ReconTable (B : Type*) := B → B → Finset (AlgLabel B × ℝ)

/-- Whether the reconstructed path `R u v` already contains a vertex at cumulative distance `δ`. -/
def hasDist {B : Type*} (R : ReconTable B) (u v : B) (δ : ℝ) : Prop :=
  ∃ a : AlgLabel B, (a, δ) ∈ R u v
lemma hasDist_def {B : Type*} (R : ReconTable B) (u v : B) (δ : ℝ) :
    hasDist R u v δ = ∃ a : AlgLabel B, (a, δ) ∈ R u v := rfl
@[simp, grind =] theorem hasDist_iff {B : Type*} (R : ReconTable B) (u v : B) (δ : ℝ) :
    hasDist R u v δ ↔ ∃ a : AlgLabel B, (a, δ) ∈ R u v := Iff.rfl

/-- Insert `(a, δ)` into the reconstructed path `R u v`, leaving all other pairs unchanged. -/
noncomputable def insertEntry {B : Type*} (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) :
    ReconTable B := fun p q ↦ by
  classical exact if p = u ∧ q = v then insert (a, δ) (R p q) else R p q
lemma insertEntry_def {B : Type*} (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) :
    insertEntry R u v a δ = fun p q ↦ by
      classical exact if p = u ∧ q = v then insert (a, δ) (R p q) else R p q := rfl
@[simp, grind =] theorem mem_insertEntry_iff {B : Type*} (R : ReconTable B) (u v p q : B)
    (a : AlgLabel B) (δ : ℝ) (e : AlgLabel B × ℝ) :
    e ∈ insertEntry R u v a δ p q ↔ (p = u ∧ q = v ∧ e = (a, δ)) ∨ e ∈ R p q := by
  classical
  simp only [insertEntry_def]
  split_ifs with h
  · simp [h, Finset.mem_insert]
  · exact ⟨Or.inr, fun hor ↦ hor.elim (fun ⟨hp, hq, _⟩ ↦ (h ⟨hp, hq⟩).elim) id⟩

/-- Initial reconstruction table placing `(Sum.inl b₁, 0)` and `(Sum.inl b₂, pcd.routeLen b₁ b₂)`
on every distinct boundary pair `(b₁, b₂)` and `∅` on diagonal pairs `(b, b)`. -/
noncomputable def initReconTable {B : Type*} (pcd : PCDData B) : ReconTable B := fun b₁ b₂ ↦ by
  classical exact if b₁ = b₂ then ∅ else {(Sum.inl b₁, (0 : ℝ)), (Sum.inl b₂, pcd.routeLen b₁ b₂)}
lemma initReconTable_def {B : Type*} (pcd : PCDData B) (b₁ b₂ : B) :
    initReconTable pcd b₁ b₂ = by
      classical
      exact if b₁ = b₂ then ∅ else {(Sum.inl b₁, (0 : ℝ)), (Sum.inl b₂, pcd.routeLen b₁ b₂)} := rfl
@[simp, grind =] theorem mem_initReconTable_iff {B : Type*} (pcd : PCDData B) (b₁ b₂ : B)
    (e : AlgLabel B × ℝ) :
    e ∈ initReconTable pcd b₁ b₂ ↔
      b₁ ≠ b₂ ∧ (e = (Sum.inl b₁, 0) ∨ e = (Sum.inl b₂, pcd.routeLen b₁ b₂)) := by
  classical simp only [initReconTable_def]; split_ifs with h <;> simp [h]

/-- Fuel-bounded depth-first search implementing `UpdatePath(R(u, v), a, δ)` over a boundary
enumeration `zs`. -/
noncomputable def updatePathAux {B : Type*} (pcd : PCDData B) (zs : List B) :
    ℕ → ReconTable B → B → B → AlgLabel B → ℝ → ReconTable B
  | 0, R, _, _, _, _ => R
  | fuel + 1, R, u, v, a, δ => by
    classical
    exact if u = v ∨ hasDist R u v δ then R
      else zs.foldl (fun acc z ↦
        let acc₁ := if u ≠ z ∧ δ ≤ pcd.pcdSrc u v z then
          updatePathAux pcd zs fuel acc u z a δ else acc
        if z ≠ v ∧ pcd.routeLen u v - δ ≤ pcd.pcdRcv u z v then
          updatePathAux pcd zs fuel acc₁ z v a
            (pcd.routeLen z v - (pcd.routeLen u v - δ)) else acc₁) (insertEntry R u v a δ)
lemma updatePathAux_zero {B : Type*} (pcd : PCDData B) (zs : List B) (R : ReconTable B)
    (u v : B) (a : AlgLabel B) (δ : ℝ) : updatePathAux pcd zs 0 R u v a δ = R := rfl
lemma updatePathAux_succ {B : Type*} (pcd : PCDData B) (zs : List B) (fuel : ℕ)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) :
    updatePathAux pcd zs (fuel + 1) R u v a δ = by
      classical
      exact if u = v ∨ hasDist R u v δ then R
        else zs.foldl (fun acc z ↦
          let acc₁ := if u ≠ z ∧ δ ≤ pcd.pcdSrc u v z then
            updatePathAux pcd zs fuel acc u z a δ else acc
          if z ≠ v ∧ pcd.routeLen u v - δ ≤ pcd.pcdRcv u z v then
            updatePathAux pcd zs fuel acc₁ z v a
              (pcd.routeLen z v - (pcd.routeLen u v - δ)) else acc₁) (insertEntry R u v a δ) := rfl

/-- Depth-first search `UpdatePath(R(u, v), a, δ)` with fuel `|B|² + 1`, strictly exceeding the
maximum possible active call-stack depth on any network graph. -/
noncomputable def updatePath {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) : ReconTable B :=
  updatePathAux pcd zs (Fintype.card B * Fintype.card B + 1) R u v a δ
lemma updatePath_def {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) :
    updatePath pcd zs R u v a δ =
      updatePathAux pcd zs (Fintype.card B * Fintype.card B + 1) R u v a δ := rfl

/-- Single main-loop iteration of the reconstruction algorithm on a boundary triple `(b₁, b₂, b₃)`,
parameterized by `symm : Bool` indicating whether symmetric routing is assumed a priori. -/
noncomputable def alg1Step {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool) (zs : List B)
    (state : ReconTable B × ℕ) (t : B × B × B) : ReconTable B × ℕ := by
  classical
  exact if t.1 = t.2.1 ∨ t.1 = t.2.2 then state
    else
      let R₁ := updatePath pcd zs state.1 t.1 t.2.1 (Sum.inr state.2) (pcd.pcdSrc t.1 t.2.1 t.2.2)
      let a' : AlgLabel B := if symm then Sum.inr state.2 else Sum.inr (state.2 + 1)
      let nextId' := if symm then state.2 + 1 else state.2 + 2
      (updatePath pcd zs R₁ t.2.1 t.1 a' (pcd.routeLen t.2.1 t.1 - pcd.pcdRcv t.2.1 t.2.2 t.1),
        nextId')
lemma alg1Step_def {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool) (zs : List B)
    (state : ReconTable B × ℕ) (t : B × B × B) :
    alg1Step pcd symm zs state t = by
      classical
      exact if t.1 = t.2.1 ∨ t.1 = t.2.2 then state
        else
          let R₁ := updatePath pcd zs state.1 t.1 t.2.1 (Sum.inr state.2)
            (pcd.pcdSrc t.1 t.2.1 t.2.2)
          let a' : AlgLabel B := if symm then Sum.inr state.2 else Sum.inr (state.2 + 1)
          let nextId' := if symm then state.2 + 1 else state.2 + 2
          (updatePath pcd zs R₁ t.2.1 t.1 a' (pcd.routeLen t.2.1 t.1 - pcd.pcdRcv t.2.1 t.2.2 t.1),
            nextId') := rfl

/-- Run the reconstruction algorithm over explicit boundary enumeration `zs` and triple list
`triples`. -/
noncomputable def alg1Run {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool) (zs : List B)
    (triples : List (B × B × B)) : ReconTable B :=
  (triples.foldl (alg1Step pcd symm zs) (initReconTable pcd, 0)).1
lemma alg1Run_def {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool) (zs : List B)
    (triples : List (B × B × B)) :
    alg1Run pcd symm zs triples =
      (triples.foldl (alg1Step pcd symm zs) (initReconTable pcd, 0)).1 := rfl

/-- Canonical execution of the reconstruction algorithm using `Finset.univ.toList` for both
boundary vertices and boundary triples. -/
noncomputable def alg1Reconstruct {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool) :
    ReconTable B :=
  alg1Run pcd symm (Finset.univ : Finset B).toList (Finset.univ : Finset (B × B × B)).toList
lemma alg1Reconstruct_def {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool) :
    alg1Reconstruct pcd symm = alg1Run pcd symm (Finset.univ : Finset B).toList
      (Finset.univ : Finset (B × B × B)).toList := rfl

end AlgorithmDefs

/-! ### Monotonicity, Soundness, and DFS Closure -/

section SoundnessAndCoverage

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma insertEntry_subset {B : Type*} (R : ReconTable B) (u v : B) (a : AlgLabel B)
    (δ : ℝ) (p q : B) : R p q ⊆ insertEntry R u v a δ p q := fun e he ↦
  (mem_insertEntry_iff R u v p q a δ e).2 (Or.inr he)

private lemma updatePathAux_subset {B : Type*} (pcd : PCDData B) (zs : List B) :
    ∀ (fuel : ℕ) (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) (p q : B),
      R p q ⊆ updatePathAux pcd zs fuel R u v a δ p q
  | 0, _, _, _, _, _, _, _ => Finset.Subset.refl _
  | fuel + 1, R, u, v, a, δ, p, q => by
    classical
    rw [updatePathAux_succ]; split_ifs
    · exact Finset.Subset.refl _
    · have hfold : ∀ (l : List B) (acc : ReconTable B), acc p q ⊆ (l.foldl (fun acc z ↦
          let acc₁ := if u ≠ z ∧ δ ≤ pcd.pcdSrc u v z then
            updatePathAux pcd zs fuel acc u z a δ else acc
          if z ≠ v ∧ pcd.routeLen u v - δ ≤ pcd.pcdRcv u z v then
            updatePathAux pcd zs fuel acc₁ z v a (pcd.routeLen z v - (pcd.routeLen u v - δ))
            else acc₁) acc) p q := by
        intro l; induction l with
        | nil => intro _; exact Finset.Subset.refl _
        | cons z rest ih =>
          intro acc
          set acc₁ := if u ≠ z ∧ δ ≤ pcd.pcdSrc u v z then
            updatePathAux pcd zs fuel acc u z a δ else acc
          have h1 : acc p q ⊆ acc₁ p q := by
            dsimp only [acc₁]; split_ifs
            · exact updatePathAux_subset pcd zs fuel acc u z a δ p q
            · exact Finset.Subset.refl _
          have h2 : acc₁ p q ⊆ (if z ≠ v ∧ pcd.routeLen u v - δ ≤ pcd.pcdRcv u z v then
              updatePathAux pcd zs fuel acc₁ z v a (pcd.routeLen z v - (pcd.routeLen u v - δ))
              else acc₁) p q := by
            split_ifs
            · exact updatePathAux_subset pcd zs fuel acc₁ z v a _ p q
            · exact Finset.Subset.refl _
          exact h1.trans (h2.trans (ih _))
      exact (insertEntry_subset R u v a δ p q).trans (hfold zs _)

private lemma updatePath_subset {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ : ℝ) (p q : B) :
    R p q ⊆ updatePath pcd zs R u v a δ p q := updatePathAux_subset pcd zs _ R u v a δ p q

private lemma alg1Step_subset {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool)
    (zs : List B) (state : ReconTable B × ℕ) (t : B × B × B) (p q : B) :
    state.1 p q ⊆ (alg1Step pcd symm zs state t).1 p q := by
  classical
  rw [alg1Step_def]; by_cases h : t.1 = t.2.1 ∨ t.1 = t.2.2
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact (updatePath_subset pcd zs _ _ _ _ _ p q).trans (updatePath_subset pcd zs _ _ _ _ _ p q)

private lemma foldl_alg1Step_subset {B : Type*} [Fintype B] (pcd : PCDData B) (symm : Bool)
    (zs : List B) (triples : List (B × B × B)) (state : ReconTable B × ℕ) (p q : B) :
    state.1 p q ⊆ (triples.foldl (alg1Step pcd symm zs) state).1 p q := by
  induction triples generalizing state with
  | nil => exact Finset.Subset.refl _
  | cons t rest ih => exact (alg1Step_subset pcd symm zs state t p q).trans (ih _)

private lemma hasDist_mono {B : Type*} {R₁ R₂ : ReconTable B} {u v : B} {δ : ℝ}
    (hsub : R₁ u v ⊆ R₂ u v) (h : hasDist R₁ u v δ) : hasDist R₂ u v δ :=
  let ⟨a, ha⟩ := h; ⟨a, hsub ha⟩

private def routeDist (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (hne : u ≠ v) (x : V) :
    ℝ := prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 hne)).vertices x

/-- Soundness invariant for a reconstruction table `R` with respect to a network graph `N`. -/
structure IsSoundTable (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) : Prop where
  /-- Diagonal entries `R u u` are empty. -/
  diag_empty : ∀ u, R u u = ∅
  /-- Every off-diagonal entry lies at the prefix distance of some vertex on `P(u, v)`. -/
  mem_exists_vertex : ∀ {u v : {b // b ∈ N.boundary}} (hne : u ≠ v) {a δ}, (a, δ) ∈ R u v →
    ∃ x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 hne)).vertices,
      δ = prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 hne)).vertices x
  /-- Start boundary vertex `(Sum.inl u, 0)` is recorded on every off-diagonal route. -/
  start_mem : ∀ {u v : {b // b ∈ N.boundary}}, u ≠ v → (Sum.inl u, (0 : ℝ)) ∈ R u v
  /-- End boundary vertex `(Sum.inl v, N.routeLength u v)` is recorded on every off-diagonal
  route. -/
  end_mem : ∀ {u v : {b // b ∈ N.boundary}}, u ≠ v → (Sum.inl v, N.routeLength u.1 v.1) ∈ R u v
  /-- Boundary labels only appear at the two endpoints of each off-diagonal route. -/
  inl_eq_endpoints : ∀ {u v b : {b // b ∈ N.boundary}}, u ≠ v → ∀ {δ}, (Sum.inl b, δ) ∈ R u v →
    (b = u ∧ δ = 0) ∨ (b = v ∧ δ = N.routeLength u.1 v.1)
  /-- At most one label appears at any given distance on `R u v`. -/
  dist_unique : ∀ {u v : {b // b ∈ N.boundary}} {a₁ a₂ δ},
    (a₁, δ) ∈ R u v → (a₂, δ) ∈ R u v → a₁ = a₂
  /-- Internal labels represent internal vertices coherently across the entire table. -/
  label_coherence : ∀ {u₁ v₁ u₂ v₂ : {b // b ∈ N.boundary}}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) {k : ℕ} {x₁ x₂ : V},
    x₁ ∈ (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices →
    x₂ ∈ (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices →
    (Sum.inr k, prefixLen N.weight (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices x₁) ∈
      R u₁ v₁ →
    (Sum.inr k, prefixLen N.weight (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices x₂) ∈
      R u₂ v₂ → x₁ = x₂ ∧ x₁ ∈ N.internalVertices
  /-- Shared-source transfer closure for internal vertices. -/
  source_closed : ∀ {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (huz : u ≠ z) {a : AlgLabel _}
    {x : V}, x ∈ N.internalVertices →
    x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
    x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
    (a, prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) ∈ R u v →
    (a, prefixLen N.weight (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices x) ∈ R u z
  /-- Shared-receiver transfer closure for internal vertices. -/
  receiver_closed : ∀ {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (hzv : z ≠ v) {a : AlgLabel _}
    {x : V}, x ∈ N.internalVertices →
    x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
    x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices →
    (a, prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) ∈ R u v →
    (a, prefixLen N.weight (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices x) ∈ R z v

/-- Soundness invariant strengthened with symmetric-routing reversal invariance. -/
structure IsSymmSoundTable (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary}) : Prop
    extends IsSoundTable N R where
  /-- Reversal invariance: every internal-vertex entry on `R u v` also appears with the same
  label on `R v u`. -/
  rev_closed : ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {a : AlgLabel _} {x : V},
    x ∈ N.internalVertices →
    x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
    (a, prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) ∈ R u v →
    (a, prefixLen N.weight (N.route v.2 u.2 (Subtype.coe_ne_coe.2 huv.symm)).vertices x) ∈ R v u

private lemma route_wt_pos (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) :
    ∀ e ∈ pathArcs (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices, 0 < N.weight e.1 e.2 :=
  fun _ he ↦ N.route_arcs_weight_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv) he

private lemma internal_routeDist_ne_endpoints (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V} (hxI : x ∈ N.internalVertices)
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    routeDist N huv x ≠ 0 ∧ routeDist N huv x ≠ N.routeLength u.1 v.1 := by
  have hxB := N.mem_internalVertices_iff.1 hxI
  have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
  refine ⟨fun h0 ↦ ?_, fun hlen ↦ ?_⟩
  · have hh := (prefixLen_eq_zero_iff hnd (route_wt_pos N huv) hx).1 h0
    rw [N.route_vertices_head?] at hh; exact hxB (Option.some.inj hh ▸ u.2)
  · rw [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)] at hlen
    have hl := (prefixLen_eq_pathLength_iff hnd (route_wt_pos N huv) hx).1 hlen
    rw [N.route_vertices_getLast?] at hl; exact hxB (Option.some.inj hl ▸ v.2)

private lemma hasDist_of_mem_boundary (N : NetworkGraph V)
    {R : ReconTable {b // b ∈ N.boundary}} (hS : IsSoundTable N R)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) (hxB : x ∈ N.boundary) :
    hasDist R u v (routeDist N huv x) := by
  have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
  rcases N.route_no_internal_boundary u.2 v.2 (Subtype.coe_ne_coe.2 huv) hx hxB with rfl | rfl
  · refine ⟨Sum.inl u, ?_⟩
    rw [routeDist,
      (prefixLen_eq_zero_iff hnd (route_wt_pos N huv) hx).2 (N.route_vertices_head? _ _ _)]
    exact hS.start_mem huv
  · refine ⟨Sum.inl v, ?_⟩
    have hlen : routeDist N huv v.1 = N.routeLength u.1 v.1 := by
      rw [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)]
      exact (prefixLen_eq_pathLength_iff hnd (route_wt_pos N huv) hx).2
        (N.route_vertices_getLast? _ _ _)
    rw [hlen]; exact hS.end_mem huv

private lemma route_prefixLen_eq_of_source (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (huz : u ≠ z) {x : V}
    (hxv : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hxz : x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices) :
    routeDist N huz x = routeDist N huv x := by
  have hpre := eq_prefix_of_same_head
    (N.route_vertices_nodup u.2 z.2 (Subtype.coe_ne_coe.2 huz))
    (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.route_vertices_head? u.2 z.2 (Subtype.coe_ne_coe.2 huz))
    (N.route_vertices_head? u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.source_tree_consistent u.2 z.2 v.2 (Subtype.coe_ne_coe.2 huz) (Subtype.coe_ne_coe.2 huv))
    hxz hxv
  simp only [routeDist, prefixLen_def, hpre]

private lemma routeDist_add_suffixLen (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    routeDist N huv x +
      suffixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x =
    N.routeLength u.1 v.1 := by
  rw [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)]
  exact prefixLen_add_suffixLen N.weight
    (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)) hx

private lemma routeDist_inj (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v)
    {x y : V} (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hy : y ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (heq : routeDist N huv x = routeDist N huv y) : x = y :=
  prefixLen_inj_of_nodup (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (route_wt_pos N huv) hx hy heq

private lemma routeDist_eq_of_receiver_transfer (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (hzv : z ≠ v) {x : V}
    (hxu : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hxz : x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices) :
    N.routeLength z.1 v.1 - (N.routeLength u.1 v.1 - routeDist N huv x) = routeDist N hzv x := by
  have hsuf := eq_suffix_of_same_getLast
    (N.route_vertices_nodup z.2 v.2 (Subtype.coe_ne_coe.2 hzv))
    (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.route_vertices_getLast? z.2 v.2 (Subtype.coe_ne_coe.2 hzv))
    (N.route_vertices_getLast? u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.receiver_tree_consistent v.2 z.2 u.2 (Subtype.coe_ne_coe.2 hzv) (Subtype.coe_ne_coe.2 huv))
    hxz hxu
  have h1 := routeDist_add_suffixLen N huv hxu; have h2 := routeDist_add_suffixLen N hzv hxz
  have hs : suffixLen N.weight (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices x =
      suffixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x := by
    simp only [suffixLen_def, hsuf]
  linarith

private lemma source_transfer_cond_iff (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (huz : u ≠ z) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    routeDist N huv x ≤ N.toPCD.pcdSrc u v z ↔
      x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices :=
  N.le_pcdSource_iff_mem_route u.2 v.2 z.2 (Subtype.coe_ne_coe.2 huv) (Subtype.coe_ne_coe.2 huz) hx

private lemma receiver_transfer_cond_iff (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (hzv : z ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    N.toPCD.routeLen u v - routeDist N huv x ≤ N.toPCD.pcdRcv u z v ↔
      x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices := by
  have hsum := routeDist_add_suffixLen N huv hx
  rw [NetworkGraph.toPCD_routeLen, NetworkGraph.toPCD_pcdRcv,
    show N.routeLength u.1 v.1 - routeDist N huv x =
      suffixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x by linarith]
  exact N.le_pcdReceiver_iff_mem_route u.2 z.2 v.2 (Subtype.coe_ne_coe.2 huv)
    (Subtype.coe_ne_coe.2 hzv) hx

private noncomputable def missingPairs (N : NetworkGraph V)
    (R : ReconTable {b // b ∈ N.boundary}) (x : V) :
    Finset ({b // b ∈ N.boundary} × {b // b ∈ N.boundary}) := by
  classical
  exact Finset.univ.filter fun pq ↦
    ∃ h : pq.1 ≠ pq.2, x ∈ (N.route pq.1.2 pq.2.2 (Subtype.coe_ne_coe.2 h)).vertices ∧
      ¬ hasDist R pq.1 pq.2 (routeDist N h x)

private lemma missingPairs_card_le (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary})
    (x : V) : (missingPairs N R x).card ≤
      Fintype.card {b // b ∈ N.boundary} * Fintype.card {b // b ∈ N.boundary} := by
  classical
  have h : (missingPairs N R x).card ≤
      (Finset.univ : Finset ({b // b ∈ N.boundary} × {b // b ∈ N.boundary})).card :=
    Finset.card_filter_le _ _
  simpa [Fintype.card_prod] using h

private lemma missingPairs_anti (N : NetworkGraph V) {R₁ R₂ : ReconTable {b // b ∈ N.boundary}}
    (hsub : ∀ p q, R₁ p q ⊆ R₂ p q) (x : V) : missingPairs N R₂ x ⊆ missingPairs N R₁ x := by
  classical
  intro pq hpq; simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
  exact ⟨hpq.1, hpq.2.1, fun hd ↦ hpq.2.2 (hasDist_mono (hsub pq.1 pq.2) hd)⟩

private lemma missingPairs_insertEntry_card_lt (N : NetworkGraph V)
    (R : ReconTable {b // b ∈ N.boundary}) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v)
    {x : V} (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hnot : ¬ hasDist R u v (routeDist N huv x)) (a : AlgLabel {b // b ∈ N.boundary}) :
    (missingPairs N (insertEntry R u v a (routeDist N huv x)) x).card <
      (missingPairs N R x).card := by
  classical
  refine Finset.card_lt_card ⟨missingPairs_anti N (insertEntry_subset R u v a _) x, fun hsub ↦ ?_⟩
  have hmem : (u, v) ∈ missingPairs N R x := by
    simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨huv, hx, hnot⟩
  have hmem' := hsub hmem
  simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
  exact hmem'.2.2 ⟨a, (mem_insertEntry_iff R u v u v a _ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Core DFS characterization of `updatePathAux` at `x ∈ P(u, v)` with fuel `≥ |missingPairs|`. -/
private theorem updatePathAux_spec (N : NetworkGraph V)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {x : V} (a : AlgLabel {b // b ∈ N.boundary}) :
    ∀ (fuel : ℕ) (R : ReconTable {b // b ∈ N.boundary}) {u v : {b // b ∈ N.boundary}}
      (huv : u ≠ v), x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
      (missingPairs N R x).card ≤ fuel →
      let R' := updatePathAux N.toPCD zs fuel R u v a (routeDist N huv x)
      (∀ p q e, e ∈ R' p q → e ∈ R p q ∨
        ∃ (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
          e = (a, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) ∧
      (¬ hasDist R u v (routeDist N huv x) → (a, routeDist N huv x) ∈ R' u v) ∧
      (∀ (p q z : _) (hpq : p ≠ q) (hpz : p ≠ z),
        x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
        x ∈ (N.route p.2 z.2 (Subtype.coe_ne_coe.2 hpz)).vertices →
        (a, routeDist N hpq x) ∈ R' p q → (a, routeDist N hpq x) ∉ R p q →
        hasDist R' p z (routeDist N hpz x)) ∧
      (∀ (p q z : _) (hpq : p ≠ q) (hzq : z ≠ q),
        x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
        x ∈ (N.route z.2 q.2 (Subtype.coe_ne_coe.2 hzq)).vertices →
        (a, routeDist N hpq x) ∈ R' p q → (a, routeDist N hpq x) ∉ R p q →
        hasDist R' z q (routeDist N hzq x)) := by
  intro fuel; induction fuel with
  | zero =>
    intro R u v huv hxv hfuel
    have hhas : hasDist R u v (routeDist N huv x) := by
      by_contra hnot
      have hmem : (u, v) ∈ missingPairs N R x := by
        classical simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv, hxv, hnot⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hfuel)] at hmem; exact Finset.notMem_empty _ hmem
    exact ⟨fun _ _ _ he ↦ Or.inl he, fun hnot ↦ (hnot hhas).elim,
      fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim, fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim⟩
  | succ fuel ih =>
    intro R u v huv hxv hfuel; classical
    dsimp only; rw [updatePathAux_succ]
    by_cases hstop : u = v ∨ hasDist R u v (routeDist N huv x)
    · rw [ite_eq_left hstop]
      exact ⟨fun _ _ _ he ↦ Or.inl he, fun hnot ↦ (hstop.elim huv hnot).elim,
        fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim, fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim⟩
    · rw [ite_eq_right hstop]
      have hnot : ¬ hasDist R u v (routeDist N huv x) := fun h ↦ hstop (Or.inr h)
      set R₁ := insertEntry R u v a (routeDist N huv x)
      set δ := routeDist N huv x
      have hfuel₁ : (missingPairs N R₁ x).card ≤ fuel :=
        Nat.le_of_lt_succ ((missingPairs_insertEntry_card_lt N R huv hxv hnot a).trans_le hfuel)
      set step : ReconTable {b // b ∈ N.boundary} → {b // b ∈ N.boundary} →
          ReconTable {b // b ∈ N.boundary} := fun acc z ↦
        let acc₁ := if u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z then
          updatePathAux N.toPCD zs fuel acc u z a δ else acc
        if z ≠ v ∧ N.toPCD.routeLen u v - δ ≤ N.toPCD.pcdRcv u z v then
          updatePathAux N.toPCD zs fuel acc₁ z v a
            (N.toPCD.routeLen z v - (N.toPCD.routeLen u v - δ)) else acc₁
      have hfold_sub : ∀ (l : List _) (acc : ReconTable _) p q,
          acc p q ⊆ (l.foldl step acc) p q := by
        intro l; induction l with
        | nil => intro _ _ _; exact Finset.Subset.refl _
        | cons z rest ih' =>
          intro acc p q
          set acc₁ := if u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z then
            updatePathAux N.toPCD zs fuel acc u z a δ else acc
          have h1 : acc p q ⊆ acc₁ p q := by
            dsimp only [acc₁]; split_ifs
            · exact updatePathAux_subset N.toPCD zs fuel acc u z a δ p q
            · exact Finset.Subset.refl _
          have h2 : acc₁ p q ⊆ step acc z p q := by
            dsimp only [step]
            change acc₁ p q ⊆ (if z ≠ v ∧ N.toPCD.routeLen u v - δ ≤ N.toPCD.pcdRcv u z v then
              updatePathAux N.toPCD zs fuel acc₁ z v a _ else acc₁) p q
            split_ifs
            · exact updatePathAux_subset N.toPCD zs fuel acc₁ z v a _ p q
            · exact Finset.Subset.refl _
          exact h1.trans (h2.trans (ih' (step acc z) p q))
      let Inv : ReconTable {b // b ∈ N.boundary} → Prop := fun acc ↦
        (∀ p q, R₁ p q ⊆ acc p q) ∧
        (∀ p q e, e ∈ acc p q → e ∈ R p q ∨
          ∃ (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
            e = (a, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) ∧
        (∀ (p q w : _) (hpq : p ≠ q) (hpw : p ≠ w),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          x ∈ (N.route p.2 w.2 (Subtype.coe_ne_coe.2 hpw)).vertices →
          (a, routeDist N hpq x) ∈ acc p q → (a, routeDist N hpq x) ∉ R₁ p q →
          hasDist acc p w (routeDist N hpw x)) ∧
        (∀ (p q w : _) (hpq : p ≠ q) (hwq : w ≠ q),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          x ∈ (N.route w.2 q.2 (Subtype.coe_ne_coe.2 hwq)).vertices →
          (a, routeDist N hpq x) ∈ acc p q → (a, routeDist N hpq x) ∉ R₁ p q →
          hasDist acc w q (routeDist N hwq x))
      have hcall : ∀ (acc : ReconTable _) (u₀ v₀ : _) (h₀ : u₀ ≠ v₀)
          (hx₀ : x ∈ (N.route u₀.2 v₀.2 (Subtype.coe_ne_coe.2 h₀)).vertices), Inv acc →
          let acc' := updatePathAux N.toPCD zs fuel acc u₀ v₀ a (routeDist N h₀ x)
          Inv acc' ∧ hasDist acc' u₀ v₀ (routeDist N h₀ x) := by
        intro acc u₀ v₀ h₀ hx₀ ⟨hsubR₁, hnew, hsrc, hrcv⟩
        have hsp := ih acc h₀ hx₀
          ((Finset.card_le_card (missingPairs_anti N hsubR₁ x)).trans hfuel₁)
        set acc' := updatePathAux N.toPCD zs fuel acc u₀ v₀ a (routeDist N h₀ x)
        have hs : ∀ p q, acc p q ⊆ acc' p q :=
          fun p q ↦ updatePathAux_subset N.toPCD zs fuel acc u₀ v₀ a _ p q
        refine ⟨⟨fun p q ↦ (hsubR₁ p q).trans (hs p q), fun p q e he ↦ ?_,
          fun p q w hpq hpw hxp hxw hm hnoR₁ ↦ ?_,
          fun p q w hpq hwq hxp hxw hm hnoR₁ ↦ ?_⟩, ?_⟩
        · rcases hsp.1 p q e he with hold | ⟨hpq, hxp, heq, hno⟩
          · exact hnew p q e hold
          · exact Or.inr ⟨hpq, hxp, heq, fun hd ↦ hno (hasDist_mono
              ((insertEntry_subset R u v a δ p q).trans (hsubR₁ p q)) hd)⟩
        · by_cases hin : (a, routeDist N hpq x) ∈ acc p q
          · exact hasDist_mono (hs p w) (hsrc p q w hpq hpw hxp hxw hin hnoR₁)
          · exact hsp.2.2.1 p q w hpq hpw hxp hxw hm hin
        · by_cases hin : (a, routeDist N hpq x) ∈ acc p q
          · exact hasDist_mono (hs w q) (hrcv p q w hpq hwq hxp hxw hin hnoR₁)
          · exact hsp.2.2.2 p q w hpq hwq hxp hxw hm hin
        · by_cases hd : hasDist acc u₀ v₀ (routeDist N h₀ x)
          · exact hasDist_mono (hs u₀ v₀) hd
          · exact ⟨a, hsp.2.1 hd⟩
      have hstep_inv : ∀ acc, Inv acc → ∀ z, Inv (step acc z) ∧
          (∀ (huz : u ≠ z), x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
            hasDist (step acc z) u z (routeDist N huz x)) ∧
          (∀ (hzv : z ≠ v), x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices →
            hasDist (step acc z) z v (routeDist N hzv x)) := by
        intro acc hInv z
        set acc₁ := if u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z then
          updatePathAux N.toPCD zs fuel acc u z a δ else acc
        have hacc₁ : Inv acc₁ ∧
            (∀ (huz : u ≠ z), x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
              hasDist acc₁ u z (routeDist N huz x)) := by
          by_cases hc₁ : u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z
          · have hxz := (source_transfer_cond_iff N huv hc₁.1 hxv).1 hc₁.2
            have heq : acc₁ = updatePathAux N.toPCD zs fuel acc u z a (routeDist N hc₁.1 x) := by
              dsimp only [acc₁]
              rw [ite_eq_left hc₁, route_prefixLen_eq_of_source N huv hc₁.1 hxv hxz]
            rw [heq]; obtain ⟨hI₁, hd₁⟩ := hcall acc u z hc₁.1 hxz hInv; exact ⟨hI₁, fun _ _ ↦ hd₁⟩
          · rw [show acc₁ = acc from ite_eq_right hc₁]
            exact ⟨hInv, fun huz hxz ↦
              (hc₁ ⟨huz, (source_transfer_cond_iff N huv huz hxv).2 hxz⟩).elim⟩
        have hsub₁₂ : ∀ p q, acc₁ p q ⊆ step acc z p q := by
          intro p q; dsimp only [step]
          change acc₁ p q ⊆ (if z ≠ v ∧ N.toPCD.routeLen u v - δ ≤ N.toPCD.pcdRcv u z v then
            updatePathAux N.toPCD zs fuel acc₁ z v a _ else acc₁) p q
          split_ifs
          · exact updatePathAux_subset N.toPCD zs fuel acc₁ z v a _ p q
          · exact Finset.Subset.refl _
        by_cases hc₂ : z ≠ v ∧ N.toPCD.routeLen u v - δ ≤ N.toPCD.pcdRcv u z v
        · have hxz := (receiver_transfer_cond_iff N huv hc₂.1 hxv).1 hc₂.2
          have heq : step acc z =
              updatePathAux N.toPCD zs fuel acc₁ z v a (routeDist N hc₂.1 x) := by
            dsimp only [step]
            change (if z ≠ v ∧ N.toPCD.routeLen u v - δ ≤ N.toPCD.pcdRcv u z v then
              updatePathAux N.toPCD zs fuel acc₁ z v a
                (N.toPCD.routeLen z v - (N.toPCD.routeLen u v - δ)) else acc₁) = _
            have hrd : N.toPCD.routeLen z v - (N.toPCD.routeLen u v - δ) =
                routeDist N hc₂.1 x := routeDist_eq_of_receiver_transfer N huv hc₂.1 hxv hxz
            rw [ite_eq_left hc₂, hrd]
          obtain ⟨hI₂, hd₂⟩ := hcall acc₁ z v hc₂.1 hxz hacc₁.1
          exact ⟨heq ▸ hI₂, fun huz hxz' ↦ hasDist_mono (hsub₁₂ u z) (hacc₁.2 huz hxz'),
            fun _ _ ↦ heq ▸ hd₂⟩
        · have heq : step acc z = acc₁ := by
            dsimp only [step]
            change (if z ≠ v ∧ N.toPCD.routeLen u v - δ ≤ N.toPCD.pcdRcv u z v then _ else acc₁) =
              acc₁
            exact ite_eq_right hc₂
          rw [heq]
          exact ⟨hacc₁.1, hacc₁.2,
            fun hzv hxz ↦ (hc₂ ⟨hzv, (receiver_transfer_cond_iff N huv hzv hxv).2 hxz⟩).elim⟩
      have hfold_inv : ∀ (l : List _) acc, Inv acc →
          Inv (l.foldl step acc) ∧
          (∀ z ∈ l, ∀ (huz : u ≠ z), x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
            hasDist (l.foldl step acc) u z (routeDist N huz x)) ∧
          (∀ z ∈ l, ∀ (hzv : z ≠ v), x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices →
            hasDist (l.foldl step acc) z v (routeDist N hzv x)) := by
        intro l; induction l with
        | nil => intro acc hI; exact ⟨hI, fun _ h ↦ (List.not_mem_nil h).elim,
            fun _ h ↦ (List.not_mem_nil h).elim⟩
        | cons z rest ih' =>
          intro acc hI
          obtain ⟨hIz, hdz₁, hdz₂⟩ := hstep_inv acc hI z
          obtain ⟨hIf, hdf₁, hdf₂⟩ := ih' (step acc z) hIz
          refine ⟨hIf, fun w hw huw hxw ↦ ?_, fun w hw hwv hxw ↦ ?_⟩
          · rcases List.mem_cons.1 hw with rfl | hwr
            · exact hasDist_mono (hfold_sub rest _ u w) (hdz₁ huw hxw)
            · exact hdf₁ w hwr huw hxw
          · rcases List.mem_cons.1 hw with rfl | hwr
            · exact hasDist_mono (hfold_sub rest _ w v) (hdz₂ hwv hxw)
            · exact hdf₂ w hwr hwv hxw
      have hInv₁ : Inv R₁ := ⟨fun _ _ ↦ Finset.Subset.refl _, fun p q e he ↦ by
          rcases (mem_insertEntry_iff R u v p q a δ e).1 he with ⟨rfl, rfl, rfl⟩ | hold
          · exact Or.inr ⟨huv, hxv, rfl, hnot⟩
          · exact Or.inl hold,
        fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim, fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim⟩
      obtain ⟨⟨_, hfnew, hfsrc, hfrcv⟩, hfu, hfv⟩ := hfold_inv zs R₁ hInv₁
      have hfold_eq : ∀ f : ReconTable {b // b ∈ N.boundary} → {b // b ∈ N.boundary} →
          ReconTable {b // b ∈ N.boundary},
          (∀ acc z, f acc z = step acc z) → zs.foldl f R₁ = zs.foldl step R₁ := fun f hf ↦ by
        congr 1; funext acc z; exact hf acc z
      rw [hfold_eq _ (fun acc z ↦ by dsimp only [step]; split_ifs <;> rfl)]
      refine ⟨hfnew, fun _ ↦ hfold_sub zs R₁ u v
          ((mem_insertEntry_iff R u v u v a δ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)),
        fun p q w hpq hpw hxp hxw hm hnotR ↦ ?_,
        fun p q w hpq hwq hxp hxw hm hnotR ↦ ?_⟩
      · by_cases hin : (a, routeDist N hpq x) ∈ R₁ p q
        · rcases (mem_insertEntry_iff R u v p q a δ _).1 hin with ⟨rfl, rfl, _⟩ | hold
          · exact hfu w (hzs w) hpw hxw
          · exact (hnotR hold).elim
        · exact hfsrc p q w hpq hpw hxp hxw hm hin
      · by_cases hin : (a, routeDist N hpq x) ∈ R₁ p q
        · rcases (mem_insertEntry_iff R u v p q a δ _).1 hin with ⟨rfl, rfl, _⟩ | hold
          · exact hfv w (hzs w) hwq hxw
          · exact (hnotR hold).elim
        · exact hfrcv p q w hpq hwq hxp hxw hm hin

/-- Reachability closure for `updatePathAux`: every newly inserted entry lies at a pair `(p, q)`
satisfying any transfer-closed predicate `P` holding at the initial pair `(u₀, v₀)`. -/
private lemma updatePathAux_mem_or_pred (N : NetworkGraph V)
    {zs : List {b // b ∈ N.boundary}} {x : V} (a : AlgLabel {b // b ∈ N.boundary})
    (P : {b // b ∈ N.boundary} → {b // b ∈ N.boundary} → Prop)
    (hPs : ∀ p q z (hpq : p ≠ q) (hpz : p ≠ z),
      x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
      x ∈ (N.route p.2 z.2 (Subtype.coe_ne_coe.2 hpz)).vertices → P p q → P p z)
    (hPr : ∀ p q z (hpq : p ≠ q) (hzq : z ≠ q),
      x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
      x ∈ (N.route z.2 q.2 (Subtype.coe_ne_coe.2 hzq)).vertices → P p q → P z q) :
    ∀ (fuel : ℕ) (T : ReconTable {b // b ∈ N.boundary}) {u₀ v₀ : {b // b ∈ N.boundary}}
      (h₀ : u₀ ≠ v₀), x ∈ (N.route u₀.2 v₀.2 (Subtype.coe_ne_coe.2 h₀)).vertices →
      P u₀ v₀ → ∀ p q e,
        e ∈ updatePathAux N.toPCD zs fuel T u₀ v₀ a (routeDist N h₀ x) p q → e ∈ T p q ∨ P p q := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ he; exact Or.inl he
  | succ fuel ih =>
    intro T u₀ v₀ h₀ hx₀ hP₀ p q e he; classical
    rw [updatePathAux_succ] at he; split_ifs at he with hst
    · exact Or.inl he
    · set T₁ := insertEntry T u₀ v₀ a (routeDist N h₀ x)
      set δ₀ := routeDist N h₀ x
      set step₀ : ReconTable {b // b ∈ N.boundary} → {b // b ∈ N.boundary} →
          ReconTable {b // b ∈ N.boundary} := fun acc z ↦
        let acc₁ := if u₀ ≠ z ∧ δ₀ ≤ N.toPCD.pcdSrc u₀ v₀ z then
          updatePathAux N.toPCD zs fuel acc u₀ z a δ₀ else acc
        if z ≠ v₀ ∧ N.toPCD.routeLen u₀ v₀ - δ₀ ≤ N.toPCD.pcdRcv u₀ z v₀ then
          updatePathAux N.toPCD zs fuel acc₁ z v₀ a
            (N.toPCD.routeLen z v₀ - (N.toPCD.routeLen u₀ v₀ - δ₀)) else acc₁
      have hfold : ∀ (l : List _) (acc : ReconTable _),
          (∀ p q e, e ∈ acc p q → e ∈ T p q ∨ P p q) →
          ∀ p q e, e ∈ (l.foldl step₀ acc) p q → e ∈ T p q ∨ P p q := by
        intro l; induction l with
        | nil => intro acc hacc; exact hacc
        | cons z rest ihl =>
          intro acc hacc; refine ihl _ fun p' q' e' he' ↦ ?_
          set acc₁ := if u₀ ≠ z ∧ δ₀ ≤ N.toPCD.pcdSrc u₀ v₀ z then
            updatePathAux N.toPCD zs fuel acc u₀ z a δ₀ else acc
          have hacc₁ : ∀ p₁ q₁ e₁, e₁ ∈ acc₁ p₁ q₁ → e₁ ∈ T p₁ q₁ ∨ P p₁ q₁ := by
            intro p₁ q₁ e₁ he₁; dsimp only [acc₁] at he₁
            split_ifs at he₁ with hc₁
            · have hxz := (source_transfer_cond_iff N h₀ hc₁.1 hx₀).1 hc₁.2
              have hδeq : δ₀ = routeDist N hc₁.1 x :=
                (route_prefixLen_eq_of_source N h₀ hc₁.1 hx₀ hxz).symm
              rw [hδeq] at he₁
              exact (ih acc hc₁.1 hxz (hPs u₀ v₀ z h₀ hc₁.1 hx₀ hxz hP₀) p₁ q₁ e₁ he₁).elim
                (hacc p₁ q₁ e₁) Or.inr
            · exact hacc p₁ q₁ e₁ he₁
          dsimp only [step₀] at he'
          change e' ∈ (if z ≠ v₀ ∧ N.toPCD.routeLen u₀ v₀ - δ₀ ≤ N.toPCD.pcdRcv u₀ z v₀ then
            updatePathAux N.toPCD zs fuel acc₁ z v₀ a
              (N.toPCD.routeLen z v₀ - (N.toPCD.routeLen u₀ v₀ - δ₀)) else acc₁) p' q' at he'
          split_ifs at he' with hc₂
          · have hxz := (receiver_transfer_cond_iff N h₀ hc₂.1 hx₀).1 hc₂.2
            have hd : N.toPCD.routeLen z v₀ - (N.toPCD.routeLen u₀ v₀ - δ₀) =
                routeDist N hc₂.1 x := routeDist_eq_of_receiver_transfer N h₀ hc₂.1 hx₀ hxz
            rw [hd] at he'
            exact (ih acc₁ hc₂.1 hxz (hPr u₀ v₀ z h₀ hc₂.1 hx₀ hxz hP₀) p' q' e' he').elim
              (hacc₁ p' q' e') Or.inr
          · exact hacc₁ p' q' e' he'
      have he' : e ∈ (zs.foldl step₀ T₁) p q := by
        have hfeq : ∀ f : ReconTable {b // b ∈ N.boundary} → {b // b ∈ N.boundary} →
            ReconTable {b // b ∈ N.boundary},
            (∀ acc z, f acc z = step₀ acc z) → zs.foldl f T₁ = zs.foldl step₀ T₁ := fun f hf ↦ by
          congr 1; funext acc z; exact hf acc z
        rw [hfeq _ (fun acc z ↦ by dsimp only [step₀]; split_ifs <;> rfl)] at he
        exact he
      refine hfold zs T₁ (fun p' q' e' he₁ ↦ ?_) p q e he'
      rcases (mem_insertEntry_iff T u₀ v₀ p' q' _ _ e').1 he₁ with ⟨rfl, rfl, _⟩ | h
      · exact Or.inr hP₀
      · exact Or.inl h

private def LabelsBounded {B : Type*} (R : ReconTable B) (bound : ℕ) : Prop :=
  ∀ u v k δ, (Sum.inr k, δ) ∈ R u v → k < bound

private lemma initReconTable_sound (N : NetworkGraph V) :
    IsSoundTable N (initReconTable N.toPCD) where
  diag_empty u := by classical simp [initReconTable_def]
  mem_exists_vertex {u v} huv {a δ} he := by
    have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
    rcases (mem_initReconTable_iff N.toPCD u v (a, δ)).1 he with ⟨_, h1 | h2⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj h1
      have hmem := List.mem_of_head? (N.route_vertices_head? u.2 v.2 (Subtype.coe_ne_coe.2 huv))
      exact ⟨u.1, hmem,
        ((prefixLen_eq_zero_iff hnd (route_wt_pos N huv) hmem).2
          (N.route_vertices_head? _ _ _)).symm⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj h2
      have hmem :=
        List.mem_of_getLast? (N.route_vertices_getLast? u.2 v.2 (Subtype.coe_ne_coe.2 huv))
      rw [NetworkGraph.toPCD_routeLen, N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)]
      exact ⟨v.1, hmem,
        ((prefixLen_eq_pathLength_iff hnd (route_wt_pos N huv) hmem).2
          (N.route_vertices_getLast? _ _ _)).symm⟩
  start_mem huv := (mem_initReconTable_iff N.toPCD _ _ _).2 ⟨huv, Or.inl rfl⟩
  end_mem huv := (mem_initReconTable_iff N.toPCD _ _ _).2 ⟨huv, Or.inr rfl⟩
  inl_eq_endpoints {u v b} huv {δ} he := by
    rcases (mem_initReconTable_iff N.toPCD u v _).1 he with ⟨_, h1 | h2⟩
    · exact Or.inl ⟨Sum.inl.inj (Prod.mk.inj h1).1, (Prod.mk.inj h1).2⟩
    · exact Or.inr ⟨Sum.inl.inj (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩
  dist_unique {u v a₁ a₂ δ} h1 h2 := by
    rcases (mem_initReconTable_iff N.toPCD u v _).1 h1 with ⟨huv, h1a | h1b⟩ <;>
    rcases (mem_initReconTable_iff N.toPCD u v _).1 h2 with ⟨_, h2a | h2b⟩
    · exact (Prod.mk.inj h1a).1.trans (Prod.mk.inj h2a).1.symm
    · have hpos := N.routeLength_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv)
      have h0 : (0 : ℝ) = N.routeLength u.1 v.1 :=
        (Prod.mk.inj h1a).2.symm.trans (Prod.mk.inj h2b).2
      linarith
    · have hpos := N.routeLength_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv)
      have h0 : (0 : ℝ) = N.routeLength u.1 v.1 :=
        (Prod.mk.inj h2a).2.symm.trans (Prod.mk.inj h1b).2
      linarith
    · exact (Prod.mk.inj h1b).1.trans (Prod.mk.inj h2b).1.symm
  label_coherence {u₁ v₁ _ _} _ _ {_ _ _} _ _ h1 _ := by
    rcases (mem_initReconTable_iff N.toPCD u₁ v₁ _).1 h1 with ⟨_, h | h⟩ <;>
      exact absurd (Prod.mk.inj h).1 Sum.inr_ne_inl
  source_closed {u v _} huv _ {_ x} hxI hxv _ hmem := by
    have hne := internal_routeDist_ne_endpoints N huv hxI hxv
    rcases (mem_initReconTable_iff N.toPCD u v _).1 hmem with ⟨_, h1 | h2⟩
    · exact (hne.1 (Prod.mk.inj h1).2).elim
    · exact (hne.2 (Prod.mk.inj h2).2).elim
  receiver_closed {u v _} huv _ {_ x} hxI hxv _ hmem := by
    have hne := internal_routeDist_ne_endpoints N huv hxI hxv
    rcases (mem_initReconTable_iff N.toPCD u v _).1 hmem with ⟨_, h1 | h2⟩
    · exact (hne.1 (Prod.mk.inj h1).2).elim
    · exact (hne.2 (Prod.mk.inj h2).2).elim

private lemma initReconTable_symmSound (N : NetworkGraph V) :
    IsSymmSoundTable N (initReconTable N.toPCD) where
  toIsSoundTable := initReconTable_sound N
  rev_closed {u v} huv {_ x} hxI hxv hmem := by
    have hne := internal_routeDist_ne_endpoints N huv hxI hxv
    rcases (mem_initReconTable_iff N.toPCD u v _).1 hmem with ⟨_, h1 | h2⟩
    · exact (hne.1 (Prod.mk.inj h1).2).elim
    · exact (hne.2 (Prod.mk.inj h2).2).elim

private lemma initReconTable_labelsBounded (N : NetworkGraph V) :
    LabelsBounded (initReconTable N.toPCD) 0 := by
  intro u v k δ hm
  rcases (mem_initReconTable_iff N.toPCD u v _).1 hm with ⟨_, h | h⟩ <;>
    exact absurd (Prod.mk.inj h).1 Sum.inr_ne_inl

private lemma updatePath_preserves_sound_of_coherent (N : NetworkGraph V)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {R : ReconTable {b // b ∈ N.boundary}} (hS : IsSoundTable N R)
    {k : ℕ} {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hxv : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hcoh : ∀ {p q : {b // b ∈ N.boundary}} (hpq : p ≠ q) {y : V},
      y ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
      (Sum.inr k, routeDist N hpq y) ∈ R p q → y = x) :
    let R' := updatePath N.toPCD zs R u v (Sum.inr k) (routeDist N huv x)
    IsSoundTable N R' ∧ hasDist R' u v (routeDist N huv x) ∧
      (∀ p q e, e ∈ R' p q → e ∈ R p q ∨
        ∃ (hpq : p ≠ q), x ∈ N.internalVertices ∧
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
          e = (Sum.inr k, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) := by
  by_cases hxB : x ∈ N.boundary
  · have hhas := hasDist_of_mem_boundary N hS huv hxv hxB
    have heq : updatePath N.toPCD zs R u v (Sum.inr k) (routeDist N huv x) = R := by
      classical rw [updatePath_def, updatePathAux_succ, ite_eq_left (Or.inr hhas)]
    dsimp only; rw [heq]; exact ⟨hS, hhas, fun _ _ _ he ↦ Or.inl he⟩
  · have hxI : x ∈ N.internalVertices := N.mem_internalVertices_iff.2 hxB
    have hspec := updatePathAux_spec N hzs (Sum.inr k)
      (Fintype.card {b // b ∈ N.boundary} * Fintype.card {b // b ∈ N.boundary} + 1) R huv hxv
      ((missingPairs_card_le N R x).trans (Nat.le_succ _))
    set R' := updatePath N.toPCD zs R u v (Sum.inr k) (routeDist N huv x)
    have hsub : ∀ p q, R p q ⊆ R' p q := fun p q ↦ updatePath_subset N.toPCD zs R u v _ _ p q
    have hnew : ∀ p q e, e ∈ R' p q → e ∈ R p q ∨
        ∃ (hpq : p ≠ q), x ∈ N.internalVertices ∧
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
          e = (Sum.inr k, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x) :=
      fun p q e he ↦ (hspec.1 p q e he).imp id fun ⟨hpq, hxp, heq, hno⟩ ↦
        ⟨hpq, hxI, hxp, heq, hno⟩
    have hdist_u : hasDist R' u v (routeDist N huv x) := by
      by_cases hd : hasDist R u v (routeDist N huv x)
      · exact hasDist_mono (hsub u v) hd
      · exact ⟨Sum.inr k, hspec.2.1 hd⟩
    refine ⟨{
      diag_empty := fun p ↦ by
        ext e; simp only [Finset.notMem_empty, iff_false]; intro he
        rcases hnew p p e he with hold | ⟨hpp, _⟩
        · rw [hS.diag_empty p] at hold; exact Finset.notMem_empty _ hold
        · exact hpp rfl
      mem_exists_vertex := fun {p q} hpq {a δ} he ↦ by
        rcases hnew p q (a, δ) he with hold | ⟨_, _, hxp, heq, _⟩
        · exact hS.mem_exists_vertex hpq hold
        · exact ⟨x, hxp, (Prod.mk.inj heq).2⟩
      start_mem := fun hpq ↦ hsub _ _ (hS.start_mem hpq)
      end_mem := fun hpq ↦ hsub _ _ (hS.end_mem hpq)
      inl_eq_endpoints := fun {p q b} hpq {δ} he ↦ by
        rcases hnew p q (Sum.inl b, δ) he with hold | ⟨_, _, _, heq, _⟩
        · exact hS.inl_eq_endpoints hpq hold
        · exact absurd (Prod.mk.inj heq).1 Sum.inl_ne_inr
      dist_unique := fun {p q a₁ a₂ δ} h1 h2 ↦ by
        rcases hnew p q (a₁, δ) h1 with h1old | ⟨_, _, _, h1eq, h1no⟩ <;>
        rcases hnew p q (a₂, δ) h2 with h2old | ⟨_, _, _, h2eq, h2no⟩
        · exact hS.dist_unique h1old h2old
        · exact (h2no ⟨a₁, (Prod.mk.inj h2eq).2 ▸ h1old⟩).elim
        · exact (h1no ⟨a₂, (Prod.mk.inj h1eq).2 ▸ h2old⟩).elim
        · exact (Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm
      label_coherence := fun {p₁ q₁ p₂ q₂} h₁ h₂ {m x₁ x₂} hx₁ hx₂ hm₁ hm₂ ↦ by
        rcases hnew p₁ q₁ _ hm₁ with h1old | ⟨_, _, hxp₁, h1eq, _⟩ <;>
        rcases hnew p₂ q₂ _ hm₂ with h2old | ⟨_, _, hxp₂, h2eq, _⟩
        · exact hS.label_coherence h₁ h₂ hx₁ hx₂ h1old h2old
        · have he₁ := hcoh h₁ hx₁ (Sum.inr.inj (Prod.mk.inj h2eq).1 ▸ h1old)
          have he₂ := routeDist_inj N h₂ hx₂ hxp₂ (Prod.mk.inj h2eq).2
          exact ⟨he₁.trans he₂.symm, he₁ ▸ hxI⟩
        · have he₁ := routeDist_inj N h₁ hx₁ hxp₁ (Prod.mk.inj h1eq).2
          have he₂ := hcoh h₂ hx₂ (Sum.inr.inj (Prod.mk.inj h1eq).1 ▸ h2old)
          exact ⟨he₁.trans he₂.symm, he₁ ▸ hxI⟩
        · have he₁ := routeDist_inj N h₁ hx₁ hxp₁ (Prod.mk.inj h1eq).2
          have he₂ := routeDist_inj N h₂ hx₂ hxp₂ (Prod.mk.inj h2eq).2
          exact ⟨he₁.trans he₂.symm, he₁ ▸ hxI⟩
      source_closed := fun {p q w} hpq hpw {a y} hyI hyq hyw hmem ↦ by
        rcases hnew p q _ hmem with hold | ⟨_, _, hxp, heq, hno⟩
        · exact hsub p w (hS.source_closed hpq hpw hyI hyq hyw hold)
        · obtain ⟨rfl, hdy⟩ := Prod.mk.inj heq
          have hyx : y = x := routeDist_inj N hpq hyq hxp hdy; subst hyx
          obtain ⟨b, hb⟩ := hspec.2.2.1 p q w hpq hpw hxp hyw hmem (fun h ↦ hno ⟨_, h⟩)
          rcases hnew p w (b, routeDist N hpw y) hb with hbold | ⟨_, _, _, hbeq, _⟩
          · exact (hno ⟨b, hS.source_closed hpw hpq hyI hyw hxp hbold⟩).elim
          · rwa [(Prod.mk.inj hbeq).1] at hb
      receiver_closed := fun {p q w} hpq hwq {a y} hyI hyq hyw hmem ↦ by
        rcases hnew p q _ hmem with hold | ⟨_, _, hxp, heq, hno⟩
        · exact hsub w q (hS.receiver_closed hpq hwq hyI hyq hyw hold)
        · obtain ⟨rfl, hdy⟩ := Prod.mk.inj heq
          have hyx : y = x := routeDist_inj N hpq hyq hxp hdy; subst hyx
          obtain ⟨b, hb⟩ := hspec.2.2.2 p q w hpq hwq hxp hyw hmem (fun h ↦ hno ⟨_, h⟩)
          rcases hnew w q (b, routeDist N hwq y) hb with hbold | ⟨_, _, _, hbeq, _⟩
          · exact (hno ⟨b, hS.receiver_closed hwq hpq hyI hyw hxp hbold⟩).elim
          · rwa [(Prod.mk.inj hbeq).1] at hb
    }, hdist_u, hnew⟩

private lemma HasSymmetricRouting.sourceJunction_eq_receiverJunction (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) {b₁ b₂ b₃ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb₃ : b₃ ∈ N.boundary) (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) :
    N.sourceJunction hb₁ hb₂ hb₃ h₁₂ h₁₃ =
      N.receiverJunction hb₂ hb₃ hb₁ h₁₂.symm h₁₃.symm := by
  have hcs : commonSuffix (N.route hb₂ hb₁ h₁₂.symm).vertices (N.route hb₃ hb₁ h₁₃.symm).vertices =
      (commonPrefix (N.route hb₁ hb₂ h₁₂).vertices (N.route hb₁ hb₃ h₁₃).vertices).reverse := by
    rw [commonSuffix_def, hsym.2 hb₁ hb₂ h₁₂, hsym.2 hb₁ hb₃ h₁₃,
      List.reverse_reverse, List.reverse_reverse]
  rw [NetworkGraph.sourceJunction_def, NetworkGraph.receiverJunction_def]
  have hne := (commonPrefix_ne_nil_of_head? (N.route_vertices_head? hb₁ hb₂ h₁₂)
    (N.route_vertices_head? hb₁ hb₃ h₁₃)).1
  have hhead : ∀ {l₁ l₂ : List V} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      l₁.head h1 = l₂.head h2 := by rintro _ _ rfl _ _; rfl
  rw [hhead hcs _ (by simpa [List.reverse_eq_nil_iff] using hne), List.head_reverse]

private lemma alg1Step_preserves_sound (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {state : ReconTable {b // b ∈ N.boundary} × ℕ}
    (hS : IsSoundTable N state.1) (hB : LabelsBounded state.1 state.2)
    (t : {b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary}) :
    let st' := alg1Step N.toPCD symm zs state t
    IsSoundTable N st'.1 ∧ LabelsBounded st'.1 st'.2 ∧
      (t.1 ≠ t.2.1 → t.1 ≠ t.2.2 →
        hasDist st'.1 t.1 t.2.1 (N.pcdSource t.1.1 t.2.1.1 t.2.2.1) ∧
        hasDist st'.1 t.2.1 t.1
          (N.routeLength t.2.1.1 t.1.1 - N.pcdReceiver t.2.1.1 t.2.2.1 t.1.1)) := by
  classical
  rcases state with ⟨R, nextId⟩; rcases t with ⟨b₁, b₂, b₃⟩
  dsimp only; rw [alg1Step_def]
  by_cases hskip : b₁ = b₂ ∨ b₁ = b₃
  · rw [ite_eq_left hskip]; exact ⟨hS, hB, fun h₁₂ h₁₃ ↦ (hskip.elim h₁₂ h₁₃).elim⟩
  · rw [ite_eq_right hskip]
    have h₁₂ : b₁ ≠ b₂ := fun h ↦ hskip (Or.inl h)
    have h₁₃ : b₁ ≠ b₃ := fun h ↦ hskip (Or.inr h)
    set x := N.sourceJunction b₁.2 b₂.2 b₃.2 (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hx₁ := N.sourceJunction_mem_left b₁.2 b₂.2 b₃.2
      (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hδ₁ : N.toPCD.pcdSrc b₁ b₂ b₃ = routeDist N h₁₂ x :=
      (N.prefixLen_sourceJunction_eq_pcdSource _ _ _ _ _).symm
    set y := N.receiverJunction b₂.2 b₃.2 b₁.2 (Subtype.coe_ne_coe.2 h₁₂.symm)
      (Subtype.coe_ne_coe.2 h₁₃.symm)
    have hy₂ := N.receiverJunction_mem_left b₂.2 b₃.2 b₁.2
      (Subtype.coe_ne_coe.2 h₁₂.symm) (Subtype.coe_ne_coe.2 h₁₃.symm)
    have hδ₂ : N.toPCD.routeLen b₂ b₁ - N.toPCD.pcdRcv b₂ b₃ b₁ = routeDist N h₁₂.symm y := by
      have hsum := routeDist_add_suffixLen N h₁₂.symm hy₂
      have hsuf := N.suffixLen_receiverJunction_eq_pcdReceiver b₂.2 b₃.2 b₁.2
        (Subtype.coe_ne_coe.2 h₁₂.symm) (Subtype.coe_ne_coe.2 h₁₃.symm)
      rw [NetworkGraph.toPCD_routeLen, NetworkGraph.toPCD_pcdRcv]; linarith
    rw [hδ₁, hδ₂]
    obtain ⟨hS₁, hdist₁, hnew₁⟩ := updatePath_preserves_sound_of_coherent N hzs hS h₁₂ hx₁
      (fun {p q} _ {_} _ hm ↦ (Nat.lt_irrefl nextId (hB p q nextId _ hm)).elim)
    set R₁ := updatePath N.toPCD zs R b₁ b₂ (Sum.inr nextId) (routeDist N h₁₂ x)
    have hB₁ : LabelsBounded R₁ (nextId + 1) := by
      intro p q m δ hm
      rcases hnew₁ p q _ hm with hold | ⟨_, _, _, heq, _⟩
      · exact (hB p q m δ hold).trans (Nat.lt_succ_self _)
      · rw [Sum.inr.inj (Prod.mk.inj heq).1]; exact Nat.lt_succ_self _
    cases symm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hS₂, hdist₂, hnew₂⟩ := updatePath_preserves_sound_of_coherent N hzs hS₁ h₁₂.symm hy₂
        (fun {p q} _ {_} _ hm ↦ (Nat.lt_irrefl _ (hB₁ p q _ _ hm)).elim)
      refine ⟨hS₂, fun p q m δ hm ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩
      · rcases hnew₂ p q _ hm with hold | ⟨_, _, _, heq, _⟩
        · exact (hB₁ p q m δ hold).trans (Nat.lt_succ_self _)
        · rw [Sum.inr.inj (Prod.mk.inj heq).1]; exact Nat.lt_succ_self _
      · rw [← NetworkGraph.toPCD_pcdSrc, hδ₁]
        exact hasDist_mono (updatePath_subset N.toPCD zs R₁ b₂ b₁ _ _ b₁ b₂) hdist₁
      · rw [← NetworkGraph.toPCD_routeLen, ← NetworkGraph.toPCD_pcdRcv, hδ₂]; exact hdist₂
    | true =>
      simp only [↓reduceIte]
      have hxy : x = y := HasSymmetricRouting.sourceJunction_eq_receiverJunction N (hsym_req rfl)
        b₁.2 b₂.2 b₃.2 (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
      have hcoh₁ : ∀ {p q} (hpq : p ≠ q) {z},
          z ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          (Sum.inr nextId, routeDist N hpq z) ∈ R₁ p q → z = y := by
        intro p q hpq z hz hm
        rcases hnew₁ p q _ hm with hold | ⟨_, _, hxp, heq, _⟩
        · exact (Nat.lt_irrefl nextId (hB p q nextId _ hold)).elim
        · exact (routeDist_inj N hpq hz hxp (Prod.mk.inj heq).2).trans hxy
      obtain ⟨hS₂, hdist₂, hnew₂⟩ :=
        updatePath_preserves_sound_of_coherent N hzs hS₁ h₁₂.symm hy₂ hcoh₁
      refine ⟨hS₂, fun p q m δ hm ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩
      · rcases hnew₂ p q _ hm with hold | ⟨_, _, _, heq, _⟩
        · exact hB₁ p q m δ hold
        · rw [Sum.inr.inj (Prod.mk.inj heq).1]; exact Nat.lt_succ_self _
      · rw [← NetworkGraph.toPCD_pcdSrc, hδ₁]
        exact hasDist_mono (updatePath_subset N.toPCD zs R₁ b₂ b₁ _ _ b₁ b₂) hdist₁
      · rw [← NetworkGraph.toPCD_routeLen, ← NetworkGraph.toPCD_pcdRcv, hδ₂]; exact hdist₂

private lemma alg1Step_preserves_symmSound (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {state : ReconTable {b // b ∈ N.boundary} × ℕ}
    (hS : IsSymmSoundTable N state.1) (hB : LabelsBounded state.1 state.2)
    (t : {b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary}) :
    let st' := alg1Step N.toPCD true zs state t
    IsSymmSoundTable N st'.1 ∧ LabelsBounded st'.1 st'.2 := by
  classical
  obtain ⟨hS_base, hB_base, hcov⟩ :=
    alg1Step_preserves_sound N true (fun _ ↦ hsym) hzs hS.toIsSoundTable hB t
  rcases state with ⟨R, nextId⟩; rcases t with ⟨b₁, b₂, b₃⟩
  dsimp only at hS_base hB_base hcov ⊢; rw [alg1Step_def] at hS_base hB_base hcov ⊢
  by_cases hskip : b₁ = b₂ ∨ b₁ = b₃
  · rw [ite_eq_left hskip]; exact ⟨hS, hB⟩
  · rw [ite_eq_right hskip] at hS_base hB_base hcov ⊢
    simp only [↓reduceIte] at hS_base hB_base hcov ⊢
    have h₁₂ : b₁ ≠ b₂ := fun h ↦ hskip (Or.inl h)
    have h₁₃ : b₁ ≠ b₃ := fun h ↦ hskip (Or.inr h)
    set x := N.sourceJunction b₁.2 b₂.2 b₃.2 (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hx₁ := N.sourceJunction_mem_left b₁.2 b₂.2 b₃.2
      (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hx₂ : x ∈ (N.route b₂.2 b₁.2 (Subtype.coe_ne_coe.2 h₁₂.symm)).vertices := by
      rw [hsym.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁₂), List.mem_reverse]; exact hx₁
    have hδ₁ : N.toPCD.pcdSrc b₁ b₂ b₃ = routeDist N h₁₂ x :=
      (N.prefixLen_sourceJunction_eq_pcdSource _ _ _ _ _).symm
    have hxy := HasSymmetricRouting.sourceJunction_eq_receiverJunction N hsym b₁.2 b₂.2 b₃.2
      (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hδ₂ : N.toPCD.routeLen b₂ b₁ - N.toPCD.pcdRcv b₂ b₃ b₁ = routeDist N h₁₂.symm x := by
      have hsum := routeDist_add_suffixLen N h₁₂.symm hx₂
      have hsuf := N.suffixLen_receiverJunction_eq_pcdReceiver b₂.2 b₃.2 b₁.2
        (Subtype.coe_ne_coe.2 h₁₂.symm) (Subtype.coe_ne_coe.2 h₁₃.symm)
      rw [← hxy] at hsuf; rw [NetworkGraph.toPCD_routeLen, NetworkGraph.toPCD_pcdRcv]; linarith
    set R₁ := updatePath N.toPCD zs R b₁ b₂ (Sum.inr nextId) (N.toPCD.pcdSrc b₁ b₂ b₃)
    set R₂ := updatePath N.toPCD zs R₁ b₂ b₁ (Sum.inr nextId)
      (N.toPCD.routeLen b₂ b₁ - N.toPCD.pcdRcv b₂ b₃ b₁)
    have hsub₀₁ : ∀ p q, R p q ⊆ R₁ p q := fun p q ↦ updatePath_subset N.toPCD zs R b₁ b₂ _ _ p q
    have hsub₁₂ : ∀ p q, R₁ p q ⊆ R₂ p q := fun p q ↦ updatePath_subset N.toPCD zs R₁ b₂ b₁ _ _ p q
    refine ⟨{ toIsSoundTable := hS_base, rev_closed := fun {p q} hpq {a y} hyI hyp hmem ↦ ?_ },
      hB_base⟩
    by_cases hold : (a, routeDist N hpq y) ∈ R p q
    · exact hsub₁₂ q p (hsub₀₁ q p (hS.rev_closed hpq hyI hyp hold))
    · have hnew₁ : ∀ p' q' e, e ∈ R₁ p' q' → e ∈ R p' q' ∨
          ∃ (h' : p' ≠ q'), x ∈ (N.route p'.2 q'.2 (Subtype.coe_ne_coe.2 h')).vertices ∧
            e = (Sum.inr nextId, routeDist N h' x) ∧ ¬ hasDist R p' q' (routeDist N h' x) := by
        have hsp := updatePathAux_spec N hzs (Sum.inr nextId)
          (Fintype.card {b // b ∈ N.boundary} * Fintype.card {b // b ∈ N.boundary} + 1) R h₁₂ hx₁
          ((missingPairs_card_le N R x).trans (Nat.le_succ _))
        intro p' q' e he; dsimp only [R₁] at he; rw [hδ₁, updatePath_def] at he
        exact hsp.1 p' q' e he
      have hnew₂ : ∀ p' q' e, e ∈ R₂ p' q' → e ∈ R p' q' ∨
          ∃ (h' : p' ≠ q'), x ∈ (N.route p'.2 q'.2 (Subtype.coe_ne_coe.2 h')).vertices ∧
            e = (Sum.inr nextId, routeDist N h' x) ∧ ¬ hasDist R p' q' (routeDist N h' x) := by
        have hsp := updatePathAux_spec N hzs (Sum.inr nextId)
          (Fintype.card {b // b ∈ N.boundary} * Fintype.card {b // b ∈ N.boundary} + 1)
          R₁ h₁₂.symm hx₂ ((missingPairs_card_le N R₁ x).trans (Nat.le_succ _))
        intro p' q' e he; dsimp only [R₂] at he; rw [hδ₂, updatePath_def] at he
        rcases hsp.1 p' q' e he with h1 | ⟨h', hx', heq, hno₁⟩
        · exact hnew₁ p' q' e h1
        · exact Or.inr ⟨h', hx', heq, fun hd ↦ hno₁ (hasDist_mono (hsub₀₁ p' q') hd)⟩
      rcases hnew₂ p q _ hmem with h0 | ⟨_, hxp, heq, _⟩
      · exact (hold h0).elim
      · obtain ⟨rfl, hdy⟩ := Prod.mk.inj heq
        have hyx : y = x := routeDist_inj N hpq hyp hxp hdy
        have hxI : x ∈ N.internalVertices := hyx ▸ hyI
        have hnotR_uv : ¬ hasDist R b₁ b₂ (routeDist N h₁₂ x) := by
          intro hhd
          have hhd_vu : hasDist R b₂ b₁ (routeDist N h₁₂.symm x) :=
            let ⟨c, hc⟩ := hhd; ⟨c, hS.rev_closed h₁₂ hxI hx₁ hc⟩
          have hR₁_eq : R₁ = R := by
            dsimp only [R₁]; rw [hδ₁, updatePath_def, updatePathAux_succ, ite_eq_left (Or.inr hhd)]
          have hR₂_eq : R₂ = R := by
            dsimp only [R₂]; rw [hR₁_eq, hδ₂, updatePath_def, updatePathAux_succ,
              ite_eq_left (Or.inr hhd_vu)]
          exact hold (hR₂_eq ▸ hmem)
        have hnotR_vu : ¬ hasDist R b₂ b₁ (routeDist N h₁₂.symm x) := fun ⟨c, hc⟩ ↦
          hnotR_uv ⟨c, hS.rev_closed h₁₂.symm hxI hx₂ hc⟩
        obtain ⟨hd₁, hd₂⟩ := hcov h₁₂ h₁₃
        have hmem_uv : (Sum.inr nextId, routeDist N h₁₂ x) ∈ R₂ b₁ b₂ := by
          obtain ⟨c, hc⟩ := hd₁; rw [← NetworkGraph.toPCD_pcdSrc, hδ₁] at hc
          rcases hnew₂ b₁ b₂ _ hc with h0 | ⟨_, _, heq', _⟩
          · exact (hnotR_uv ⟨c, h0⟩).elim
          · rwa [(Prod.mk.inj heq').1] at hc
        have hmem_vu : (Sum.inr nextId, routeDist N h₁₂.symm x) ∈ R₂ b₂ b₁ := by
          obtain ⟨c, hc⟩ := hd₂
          rw [← NetworkGraph.toPCD_routeLen, ← NetworkGraph.toPCD_pcdRcv, hδ₂] at hc
          rcases hnew₂ b₂ b₁ _ hc with h0 | ⟨_, _, heq', _⟩
          · exact (hnotR_vu ⟨c, h0⟩).elim
          · rwa [(Prod.mk.inj heq').1] at hc
        let P : {b // b ∈ N.boundary} → {b // b ∈ N.boundary} → Prop := fun p' q' ↦
          ∀ (h' : p' ≠ q'), x ∈ (N.route p'.2 q'.2 (Subtype.coe_ne_coe.2 h')).vertices →
            (Sum.inr nextId, routeDist N h'.symm x) ∈ R₂ q' p'
        have hPs : ∀ p' q' z (hpq' : p' ≠ q') (hpz' : p' ≠ z),
            x ∈ (N.route p'.2 q'.2 (Subtype.coe_ne_coe.2 hpq')).vertices →
            x ∈ (N.route p'.2 z.2 (Subtype.coe_ne_coe.2 hpz')).vertices → P p' q' → P p' z := by
          intro p' q' z hpq' hpz' hxp' hxz' hP _ _
          exact hS_base.receiver_closed hpq'.symm hpz'.symm hxI
            (by rw [hsym.2 p'.2 q'.2 (Subtype.coe_ne_coe.2 hpq'), List.mem_reverse]; exact hxp')
            (by rw [hsym.2 p'.2 z.2 (Subtype.coe_ne_coe.2 hpz'), List.mem_reverse]; exact hxz')
            (hP hpq' hxp')
        have hPr : ∀ p' q' z (hpq' : p' ≠ q') (hzq' : z ≠ q'),
            x ∈ (N.route p'.2 q'.2 (Subtype.coe_ne_coe.2 hpq')).vertices →
            x ∈ (N.route z.2 q'.2 (Subtype.coe_ne_coe.2 hzq')).vertices → P p' q' → P z q' := by
          intro p' q' z hpq' hzq' hxp' hxz' hP _ _
          exact hS_base.source_closed hpq'.symm hzq'.symm hxI
            (by rw [hsym.2 p'.2 q'.2 (Subtype.coe_ne_coe.2 hpq'), List.mem_reverse]; exact hxp')
            (by rw [hsym.2 z.2 q'.2 (Subtype.coe_ne_coe.2 hzq'), List.mem_reverse]; exact hxz')
            (hP hpq' hxp')
        have hmem_x : (Sum.inr nextId, routeDist N hpq x) ∈ R₂ p q := hyx ▸ hmem
        have h1 : (Sum.inr nextId, routeDist N hpq x) ∈ R₁ p q ∨ P p q := by
          dsimp only [R₂] at hmem_x; rw [hδ₂, updatePath_def] at hmem_x
          exact updatePathAux_mem_or_pred N (Sum.inr nextId) P hPs hPr _ R₁ h₁₂.symm hx₂
            (fun _ _ ↦ hmem_uv) p q _ hmem_x
        suffices hPpq : P p q by rw [hyx]; exact hPpq hpq hxp
        rcases h1 with hR₁ | hPpq
        · dsimp only [R₁] at hR₁; rw [hδ₁, updatePath_def] at hR₁
          rcases updatePathAux_mem_or_pred N (Sum.inr nextId) P hPs hPr _ R h₁₂ hx₁
              (fun _ _ ↦ hmem_vu) p q _ hR₁ with h0 | hPpq
          · exact (hold (hyx.symm ▸ h0)).elim
          · exact hPpq
        · exact hPpq

private lemma foldl_alg1Step_sound (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    (l : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    IsSoundTable N (l.foldl (alg1Step N.toPCD symm zs) (initReconTable N.toPCD, 0)).1 ∧
    LabelsBounded (l.foldl (alg1Step N.toPCD symm zs) (initReconTable N.toPCD, 0)).1
      (l.foldl (alg1Step N.toPCD symm zs) (initReconTable N.toPCD, 0)).2 := by
  suffices h : ∀ (st : ReconTable _ × ℕ), IsSoundTable N st.1 → LabelsBounded st.1 st.2 →
      IsSoundTable N (l.foldl (alg1Step N.toPCD symm zs) st).1 ∧
      LabelsBounded (l.foldl (alg1Step N.toPCD symm zs) st).1
        (l.foldl (alg1Step N.toPCD symm zs) st).2 from
    h (initReconTable N.toPCD, 0) (initReconTable_sound N) (initReconTable_labelsBounded N)
  induction l with
  | nil => intro st hS hB; exact ⟨hS, hB⟩
  | cons t rest ih =>
    intro st hS hB
    obtain ⟨hS', hB', _⟩ := alg1Step_preserves_sound N symm hsym_req hzs hS hB t
    exact ih _ hS' hB'

/-- Soundness of the reconstruction algorithm on any network graph `N`, for any exhaustive boundary
enumeration `zs` and any list of triples `triples` (requiring `N.HasSymmetricRouting` when
`symm = true`). -/
theorem alg1Run_sound (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    (triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    IsSoundTable N (alg1Run N.toPCD symm zs triples) :=
  (foldl_alg1Step_sound N symm hsym_req hzs triples).1

/-- Symmetric-routing soundness (including reversal closure) of `alg1Run` with `symm = true`. -/
theorem alg1Run_symmSound (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    (triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    IsSymmSoundTable N (alg1Run N.toPCD true zs triples) := by
  suffices h : ∀ (st : ReconTable _ × ℕ), IsSymmSoundTable N st.1 → LabelsBounded st.1 st.2 →
      IsSymmSoundTable N (triples.foldl (alg1Step N.toPCD true zs) st).1 ∧
      LabelsBounded (triples.foldl (alg1Step N.toPCD true zs) st).1
        (triples.foldl (alg1Step N.toPCD true zs) st).2 from
    (h (initReconTable N.toPCD, 0) (initReconTable_symmSound N) (initReconTable_labelsBounded N)).1
  induction triples with
  | nil => intro st hS hB; exact ⟨hS, hB⟩
  | cons t rest ih =>
    intro st hS hB
    obtain ⟨hS', hB'⟩ := alg1Step_preserves_symmSound N hsym hzs hS hB t
    exact ih _ hS' hB'

private lemma alg1Run_junctions_mem (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    {b₁ b₂ b₃ : {b // b ∈ N.boundary}} (ht : (b₁, b₂, b₃) ∈ triples)
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) :
    hasDist (alg1Run N.toPCD symm zs triples) b₁ b₂ (N.pcdSource b₁.1 b₂.1 b₃.1) ∧
    hasDist (alg1Run N.toPCD symm zs triples) b₂ b₁
      (N.routeLength b₂.1 b₁.1 - N.pcdReceiver b₂.1 b₃.1 b₁.1) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ht
  rw [alg1Run_def, List.foldl_append, List.foldl_cons]
  have hpre := foldl_alg1Step_sound N symm hsym_req hzs pre
  obtain ⟨_, _, hcov⟩ := alg1Step_preserves_sound N symm hsym_req hzs hpre.1 hpre.2 (b₁, b₂, b₃)
  obtain ⟨hd₁, hd₂⟩ := hcov h₁₂ h₁₃
  exact ⟨hasDist_mono (foldl_alg1Step_subset N.toPCD symm zs suf _ b₁ b₂) hd₁,
    hasDist_mono (foldl_alg1Step_subset N.toPCD symm zs suf _ b₂ b₁) hd₂⟩

/-- Every `(b₁ ≺ b₂, b₃)`-junction distance is present in the output of `alg1Run` whenever `triples`
is exhaustive on boundary triples. -/
theorem alg1Run_sourceJunction_mem (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples)
    {b₁ b₂ b₃ : {b // b ∈ N.boundary}} (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) :
    hasDist (alg1Run N.toPCD symm zs triples) b₁ b₂ (N.pcdSource b₁.1 b₂.1 b₃.1) :=
  (alg1Run_junctions_mem N symm hsym_req hzs (htriples (b₁, b₂, b₃)) h₁₂ h₁₃).1

/-- Every `(b₂, b₃ ≻ b₁)`-junction distance is present in the output of `alg1Run` whenever `triples`
is exhaustive on boundary triples. -/
theorem alg1Run_receiverJunction_mem (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples)
    {b₁ b₂ b₃ : {b // b ∈ N.boundary}} (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) :
    hasDist (alg1Run N.toPCD symm zs triples) b₂ b₁
      (N.routeLength b₂.1 b₁.1 - N.pcdReceiver b₂.1 b₃.1 b₁.1) :=
  (alg1Run_junctions_mem N symm hsym_req hzs (htriples (b₁, b₂, b₃)) h₁₂ h₁₃).2

/-- Upper bound `|V^I| * |V^B|²` on the total number of internal-vertex insertions performed by the
reconstruction algorithm across all boundary pairs. -/
theorem alg1Run_internal_insertions_le (N : NetworkGraph V) (symm : Bool)
    (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    (triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    ∑ u : {b // b ∈ N.boundary}, ∑ v : {b // b ∈ N.boundary},
      ((alg1Run N.toPCD symm zs triples u v).filter fun e ↦ e.1.isRight).card ≤
      N.internalVertices.card * N.boundary.card ^ 2 := by
  classical
  have hS := alg1Run_sound N symm hsym_req hzs triples
  set R := alg1Run N.toPCD symm zs triples
  have hpair : ∀ u v : {b // b ∈ N.boundary},
      ((R u v).filter fun e ↦ e.1.isRight).card ≤ N.internalVertices.card := by
    intro u v; by_cases huv : u = v
    · subst huv; rw [hS.diag_empty u]; simp
    · let S := (R u v).filter fun e ↦ e.1.isRight
      have hex : ∀ e ∈ S, ∃ x ∈ N.internalVertices,
          x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧
          e.2 = prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x := by
        intro ⟨a, δ⟩ he; simp only [S, Finset.mem_filter] at he
        rcases a with b | k
        · simp at he
        · obtain ⟨x, hx, hδ⟩ := hS.mem_exists_vertex huv he.1
          exact ⟨x, (hS.label_coherence huv huv hx hx (hδ ▸ he.1) (hδ ▸ he.1)).2, hx, hδ⟩
      refine Finset.card_le_card_of_injOn (fun e ↦ if h : e ∈ S then (hex e h).choose else u.1)
        (fun e he ↦ by
          have he' : e ∈ S := Finset.mem_coe.1 he
          dsimp only; rw [dite_eq_left he']; exact (hex e he').choose_spec.1)
        (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      have h1 : e₁ ∈ S := Finset.mem_coe.1 he₁
      have h2 : e₂ ∈ S := Finset.mem_coe.1 he₂
      dsimp only at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hs₁ := (hex e₁ h1).choose_spec; have hs₂ := (hex e₂ h2).choose_spec
      have hd : e₁.2 = e₂.2 := hs₁.2.2.trans ((congrArg _ heq).trans hs₂.2.2.symm)
      exact Prod.ext
        (hS.dist_unique (Finset.mem_filter.1 h1).1 (hd ▸ (Finset.mem_filter.1 h2).1)) hd
  calc
    ∑ u : {b // b ∈ N.boundary}, ∑ v : {b // b ∈ N.boundary},
        ((R u v).filter fun e ↦ e.1.isRight).card
      ≤ ∑ _u : {b // b ∈ N.boundary}, ∑ _v : {b // b ∈ N.boundary}, N.internalVertices.card :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
    _ = Fintype.card {b // b ∈ N.boundary} *
          (Fintype.card {b // b ∈ N.boundary} * N.internalVertices.card) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = N.internalVertices.card * N.boundary.card ^ 2 := by rw [Fintype.card_coe]; ring

end SoundnessAndCoverage

end Papers.arxiv_1804_04574
