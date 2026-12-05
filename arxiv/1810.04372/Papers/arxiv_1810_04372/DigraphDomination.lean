module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Contreras-Balbuena, Hortensia
   Galeana-Sánchez, Ilan A. Goldfeder, "Alternating Hamiltonian cycles in $2$-edge-colored
   multigraphs", arXiv:1810.04372, https://arxiv.org/abs/1810.04372, DOI:
   https://doi.org/10.23638/DMTCS-21-1-12. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Digraph Domination, Quasi-Transitive Digraphs, and Local Tournaments

This module formalizes the digraph structure theory underlying the auxiliary cycle-domination
digraph $D_{G_C}^*$ in Contreras-Balbuena, Galeana-Sánchez, and Goldfeder, *Alternating Hamiltonian
cycles in $2$-edge-colored multigraphs* (`arXiv:1810.04372`), under standard Lean axioms over
`PaperLib.Combinatorics.Digraph`:

1. **Symmetric and asymmetric arcs**:
   `IsSymmetricArc` and `IsAsymmetricArc`, arc partition into symmetric and asymmetric arcs,
   converse/isomorphism invariance, and characterizations of `Digraph.IsOriented` as absence of
   symmetric arcs and as looplessness with all arcs asymmetric
   (`isOriented_iff_isLoopless_and_forall_isAsymmetricArc`).
2. **Quasi-transitive digraphs**:
   `IsQuasiTransitive` (`u ≠ w → D.Adj u v → D.Adj v w → D.Adj u w ∨ D.Adj w u`), closure under
   `Digraph.reverse`, `Digraph.induce`, and `Digraph.Iso`, inheritance from `Digraph.IsTournament`,
   and the unguarded characterization `isQuasiTransitive_of_isOriented` /
   `IsQuasiTransitive.adj_or_adj_of_isOriented` on oriented digraphs where `D.Adj u v` and
   `D.Adj v w` automatically force `u ≠ w`.
3. **Local tournaments**:
   `IsLocalTournament`, closure under `Digraph.reverse`, `Digraph.induce`, and `Digraph.Iso`,
   inheritance from `Digraph.IsTournament`, characterization via induced tournaments on all
   out-neighborhoods and in-neighborhoods, and the oriented common-in/common-out adjacency
   splitting `isLocalTournament_iff_of_isOriented`.
4. **Connected oriented quasi-transitive local tournaments**:
   walk-length strong induction showing that reachability in `D.toSimpleGraphInclusive` forces
   directed adjacency between distinct vertices whenever `IsQuasiTransitive D` and
   `IsLocalTournament D`, yielding `isTournament_of_isQuasiTransitive_of_isLocalTournament` and
   `isTournament_iff_isQuasiTransitive_and_isLocalTournament` under `D.IsOriented` and
   `D.toSimpleGraphInclusive.Preconnected`.
5. **Acyclicity and universal dominator**:
   `isAcyclic_of_isOriented_of_isQuasiTransitive` showing that an oriented quasi-transitive digraph
   with no directed $3$-cycle is acyclic on arbitrary vertex types, together with existence of a
   universal dominator of outdegree `|V| - 1` in finite nonempty acyclic tournaments
   (`exists_forall_ne_adj_of_isAcyclic_of_isTournament`,
   `exists_outDegree_eq_card_sub_one_of_isAcyclic`, and
   `exists_universal_dominator_of_isQuasiTransitive_of_isLocalTournament`).
6. **Non-vacuity and hypothesis-sharpness witnesses**:
   explicit witnesses on `Fin 2`, `Fin 3`, and `Fin 4` demonstrating joint satisfiability on `Fin 4`
   and sharpness of `Preconnected`, `IsOriented`, `IsLocalTournament`, `IsQuasiTransitive`, and
   $3$-cycle exclusion.

## Main declarations

- `IsSymmetricArc`, `IsAsymmetricArc`, `isOriented_iff_isLoopless_and_forall_isAsymmetricArc`
- `IsQuasiTransitive`, `isQuasiTransitive_of_isTournament`, `isQuasiTransitive_of_isOriented`,
  `IsQuasiTransitive.adj_or_adj_of_isOriented`
- `IsLocalTournament`, `isLocalTournament_of_isTournament`, `isLocalTournament_iff_of_isOriented`,
  `isLocalTournament_iff_induce_outNeighborSet_and_inNeighborSet`
- `isTournament_of_isQuasiTransitive_of_isLocalTournament`,
  `isTournament_iff_isQuasiTransitive_and_isLocalTournament`
- `isAcyclic_of_isOriented_of_isQuasiTransitive`,
  `exists_forall_ne_adj_of_isAcyclic_of_isTournament`,
  `exists_outDegree_eq_card_sub_one_of_isAcyclic`,
  `exists_universal_dominator_of_isQuasiTransitive_of_isLocalTournament`
- `inStarFinThree`, `cycFourDigraph`, `not_isTournament_bot_fin_two`,
  `exists_fin_three_isQuasiTransitive_and_not_isLocalTournament`,
  `exists_fin_four_isLocalTournament_and_not_isQuasiTransitive`

## Source correspondence

- `arXiv:1810.04372` (`alternating-hamiltonian-cyclesR3-0-0-0.tex`):
  - Line 288 (digraph preliminaries citing Chapter 2 of Bang-Jensen and Gutin, 2009):
    `IsSymmetricArc`, `IsAsymmetricArc`, `IsQuasiTransitive`, `IsLocalTournament`,
    `isTournament_of_isQuasiTransitive_of_isLocalTournament`,
    `isTournament_iff_isQuasiTransitive_and_isLocalTournament`.
  - Lines 347–373 (structure of the domination digraph $D_{G_C}^*$ in the proof of Theorem 9):
    `isAcyclic_of_isOriented_of_isQuasiTransitive`,
    `isLocalTournament_iff_of_isOriented`,
    `exists_forall_ne_adj_of_isAcyclic_of_isTournament`,
    `exists_outDegree_eq_card_sub_one_of_isAcyclic`,
    `exists_universal_dominator_of_isQuasiTransitive_of_isLocalTournament`.

## Formalization notes

In line 288 of `alternating-hamiltonian-cyclesR3-0-0-0.tex` (`arXiv:1810.04372`), the summary
sentence stating that for digraphs with no symmetric arcs the intersection of quasi-transitive
digraphs and local tournaments equals the class of tournaments leaves connectedness of the
underlying graph implicit (whereas Chapter 2 of Bang-Jensen and Gutin, 2009, states this
equivalence for connected oriented digraphs, and line 372 of the paper explicitly supplies
connectedness of $G$ when applying the characterization to $D_{G_C}^*$). On `Fin 2`, the edgeless
digraph `⊥` has no symmetric arcs and is both quasi-transitive and a local tournament without being
a tournament (`not_isTournament_bot_fin_two`); accordingly,
`isTournament_of_isQuasiTransitive_of_isLocalTournament` and
`isTournament_iff_isQuasiTransitive_and_isLocalTournament` state
`D.toSimpleGraphInclusive.Preconnected` explicitly.
-/

public section

namespace Papers.arxiv_1810_04372

open Digraph Relation

/-! ### 1. Symmetric and Asymmetric Arcs -/

section SymmetricAndAsymmetricArcs
variable {V : Type*}

/-- An ordered pair `(u, v)` is a symmetric arc of a digraph `D` if both `(u, v)` and `(v, u)` are
arcs of `D`. -/
def IsSymmetricArc (D : Digraph V) (u v : V) : Prop := D.Adj u v ∧ D.Adj v u

/-- Definitional unfolding of `IsSymmetricArc`. -/
lemma isSymmetricArc_def (D : Digraph V) (u v : V) :
    IsSymmetricArc D u v = (D.Adj u v ∧ D.Adj v u) := by rfl

/-- Characterization of `IsSymmetricArc` as mutual directed adjacency. -/
@[simp, grind =] theorem isSymmetricArc_iff {D : Digraph V} {u v : V} :
    IsSymmetricArc D u v ↔ D.Adj u v ∧ D.Adj v u := by rfl

/-- Forward arc projection from `IsSymmetricArc`. -/
theorem IsSymmetricArc.adj {D : Digraph V} {u v : V} (h : IsSymmetricArc D u v) : D.Adj u v := h.1

/-- Reverse arc projection from `IsSymmetricArc`. -/
theorem IsSymmetricArc.adj_symm {D : Digraph V} {u v : V} (h : IsSymmetricArc D u v) :
    D.Adj v u := h.2

/-- Symmetry of `IsSymmetricArc` in its vertex arguments. -/
@[symm] theorem IsSymmetricArc.symm {D : Digraph V} {u v : V} (h : IsSymmetricArc D u v) :
    IsSymmetricArc D v u := ⟨h.2, h.1⟩

/-- Swapping endpoints preserves `IsSymmetricArc`. -/
theorem isSymmetricArc_comm {D : Digraph V} {u v : V} :
    IsSymmetricArc D u v ↔ IsSymmetricArc D v u :=
  ⟨IsSymmetricArc.symm, IsSymmetricArc.symm⟩

/-- Arc reversal preserves and reflects symmetric arcs. -/
theorem isSymmetricArc_reverse_iff {D : Digraph V} {u v : V} :
    IsSymmetricArc D.reverse u v ↔ IsSymmetricArc D u v := by
  simp [and_comm]

/-- Digraph isomorphisms preserve and reflect symmetric arcs. -/
theorem isSymmetricArc_iso_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {u v : V} : IsSymmetricArc E (φ u) (φ v) ↔ IsSymmetricArc D u v := by
  simp only [isSymmetricArc_iff, φ.map_rel_iff]

/-- An ordered pair `(u, v)` is an asymmetric arc of a digraph `D` if `(u, v)` is an arc of `D` and
`(v, u)` is not an arc of `D`. -/
def IsAsymmetricArc (D : Digraph V) (u v : V) : Prop := D.Adj u v ∧ ¬ D.Adj v u

/-- Definitional unfolding of `IsAsymmetricArc`. -/
lemma isAsymmetricArc_def (D : Digraph V) (u v : V) :
    IsAsymmetricArc D u v = (D.Adj u v ∧ ¬ D.Adj v u) := by rfl

/-- Characterization of `IsAsymmetricArc` via `D.Adj u v ∧ ¬ D.Adj v u`. -/
@[simp, grind =] theorem isAsymmetricArc_iff {D : Digraph V} {u v : V} :
    IsAsymmetricArc D u v ↔ D.Adj u v ∧ ¬ D.Adj v u := by rfl

/-- Forward arc projection from `IsAsymmetricArc`. -/
theorem IsAsymmetricArc.adj {D : Digraph V} {u v : V} (h : IsAsymmetricArc D u v) : D.Adj u v :=
  h.1

/-- Absence of the reverse arc from `IsAsymmetricArc`. -/
theorem IsAsymmetricArc.not_adj_symm {D : Digraph V} {u v : V} (h : IsAsymmetricArc D u v) :
    ¬ D.Adj v u := h.2

/-- Endpoints of an asymmetric arc are necessarily distinct. -/
theorem IsAsymmetricArc.ne {D : Digraph V} {u v : V} (h : IsAsymmetricArc D u v) : u ≠ v :=
  fun heq ↦ h.2 (heq ▸ h.1)

/-- An asymmetric arc is never a symmetric arc. -/
theorem IsAsymmetricArc.not_isSymmetricArc {D : Digraph V} {u v : V}
    (h : IsAsymmetricArc D u v) : ¬ IsSymmetricArc D u v :=
  fun hs ↦ h.2 hs.2

/-- Asymmetric arcs cannot occur in both directions simultaneously. -/
theorem IsAsymmetricArc.not_symm {D : Digraph V} {u v : V} (h : IsAsymmetricArc D u v) :
    ¬ IsAsymmetricArc D v u :=
  fun h' ↦ h.2 h'.1

/-- An asymmetric arc in `D.reverse` is an asymmetric arc with reversed endpoints in `D`. -/
theorem isAsymmetricArc_reverse_iff {D : Digraph V} {u v : V} :
    IsAsymmetricArc D.reverse u v ↔ IsAsymmetricArc D v u := by simp

/-- Digraph isomorphisms preserve and reflect asymmetric arcs. -/
theorem isAsymmetricArc_iso_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {u v : V} : IsAsymmetricArc E (φ u) (φ v) ↔ IsAsymmetricArc D u v := by
  simp only [isAsymmetricArc_iff, φ.map_rel_iff]

/-- Every arc of a digraph is either symmetric or asymmetric. -/
theorem adj_iff_isSymmetricArc_or_isAsymmetricArc {D : Digraph V} {u v : V} :
    D.Adj u v ↔ IsSymmetricArc D u v ∨ IsAsymmetricArc D u v := by
  by_cases hvu : D.Adj v u
  · simp [hvu]
  · simp [hvu]

/-- A digraph is oriented if and only if it has no symmetric arcs. -/
theorem isOriented_iff_not_exists_isSymmetricArc {D : Digraph V} :
    D.IsOriented ↔ ¬ ∃ u v : V, IsSymmetricArc D u v := by
  rw [isOriented_iff]
  refine ⟨fun h ⟨u, v, huv, hvu⟩ ↦ h huv hvu, fun h u v huv hvu ↦ h ⟨u, v, huv, hvu⟩⟩

/-- A digraph is oriented if and only if it is loopless and every arc is asymmetric. -/
theorem isOriented_iff_isLoopless_and_forall_isAsymmetricArc {D : Digraph V} :
    D.IsOriented ↔ D.IsLoopless ∧ ∀ ⦃u v : V⦄, D.Adj u v → IsAsymmetricArc D u v :=
  ⟨fun h ↦ ⟨h.isLoopless, fun _ _ huv ↦ ⟨huv, h.not_adj_symm huv⟩⟩,
    fun h ↦ isOriented_iff.mpr fun _ _ huv ↦ (h.2 huv).2⟩

end SymmetricAndAsymmetricArcs

/-! ### 2. Quasi-Transitive Digraphs -/

section QuasiTransitive
variable {V : Type*}

/-- A digraph `D` is quasi-transitive if whenever `u ≠ w` and `u → v → w` is a directed 2-walk in
`D`, at least one of the arcs `(u, w)` or `(w, u)` belongs to `D`. -/
def IsQuasiTransitive (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, u ≠ w → D.Adj u v → D.Adj v w → D.Adj u w ∨ D.Adj w u

/-- Definitional unfolding of `IsQuasiTransitive`. -/
lemma isQuasiTransitive_def (D : Digraph V) :
    IsQuasiTransitive D =
      (∀ ⦃u v w : V⦄, u ≠ w → D.Adj u v → D.Adj v w → D.Adj u w ∨ D.Adj w u) := by rfl

/-- Characterization of `IsQuasiTransitive` via directed 2-walks between distinct endpoints. -/
@[grind =] theorem isQuasiTransitive_iff {D : Digraph V} :
    IsQuasiTransitive D ↔
      ∀ ⦃u v w : V⦄, u ≠ w → D.Adj u v → D.Adj v w → D.Adj u w ∨ D.Adj w u := by rfl

/-- In a quasi-transitive digraph, any directed 2-walk `u → v → w` with `u ≠ w` forces an arc
between `u` and `w`. -/
theorem IsQuasiTransitive.adj_or_adj {D : Digraph V} (h : IsQuasiTransitive D) {u v w : V}
    (hne : u ≠ w) (huv : D.Adj u v) (hvw : D.Adj v w) : D.Adj u w ∨ D.Adj w u :=
  h hne huv hvw

/-- The empty digraph `⊥` is quasi-transitive. -/
@[simp] theorem isQuasiTransitive_bot : IsQuasiTransitive (⊥ : Digraph V) :=
  fun _ _ _ _ huv ↦ huv.elim

/-- The complete digraph `⊤` is quasi-transitive. -/
@[simp] theorem isQuasiTransitive_top : IsQuasiTransitive (⊤ : Digraph V) :=
  fun _ _ _ _ _ _ ↦ .inl trivial

/-- Every tournament is quasi-transitive. -/
theorem isQuasiTransitive_of_isTournament {D : Digraph V} (h : D.IsTournament) :
    IsQuasiTransitive D :=
  fun _ _ _ hne _ _ ↦ h.adj_or_adj hne

/-- Arc reversal preserves and reflects quasi-transitivity. -/
@[simp] theorem isQuasiTransitive_reverse_iff {D : Digraph V} :
    IsQuasiTransitive D.reverse ↔ IsQuasiTransitive D := by
  simp only [isQuasiTransitive_iff, reverse_adj]
  exact ⟨fun h _ _ _ hne huv hvw ↦ h hne.symm hvw huv,
    fun h _ _ _ hne huv hvw ↦ h hne.symm hvw huv⟩

/-- The converse of a quasi-transitive digraph is quasi-transitive. -/
theorem IsQuasiTransitive.reverse {D : Digraph V} (h : IsQuasiTransitive D) :
    IsQuasiTransitive D.reverse :=
  isQuasiTransitive_reverse_iff.mpr h

/-- Every induced subdigraph of a quasi-transitive digraph is quasi-transitive. -/
theorem IsQuasiTransitive.induce {D : Digraph V} (h : IsQuasiTransitive D) (S : Set V) :
    IsQuasiTransitive (D.induce S) :=
  fun _ _ _ hne huv hvw ↦
    (h (Subtype.val_injective.ne hne) (induce_adj.mp huv) (induce_adj.mp hvw)).imp
      induce_adj.mpr induce_adj.mpr

/-- Digraph isomorphisms preserve and reflect quasi-transitivity. -/
theorem isQuasiTransitive_iso_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsQuasiTransitive D ↔ IsQuasiTransitive E := by
  refine ⟨fun h x y z hne hxy hyz ↦ ?_, fun h u v w hne huv hvw ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z
    exact (h (fun heq ↦ hne (congrArg φ heq)) (φ.map_rel_iff.mp hxy)
      (φ.map_rel_iff.mp hyz)).imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr
  · exact (h (φ.injective.ne hne) (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvw)).imp
      φ.map_rel_iff.mp φ.map_rel_iff.mp

/-- In an oriented quasi-transitive digraph `D`, every directed 2-walk `u → v → w` automatically
has `u ≠ w` (since `D.IsOriented` forbids `D.Adj u v ∧ D.Adj v u`) and therefore yields
`D.Adj u w ∨ D.Adj w u` without a separate `u ≠ w` hypothesis. -/
theorem isQuasiTransitive_of_isOriented {D : Digraph V} (hOr : D.IsOriented) :
    IsQuasiTransitive D ↔ ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → D.Adj u w ∨ D.Adj w u :=
  ⟨fun hQT _ _ _ huv hvw ↦ hQT (fun heq ↦ hOr.not_adj_symm huv (heq ▸ hvw)) huv hvw,
    fun h _ _ _ _ huv hvw ↦ h huv hvw⟩

/-- Alias-free dot-notation elimination of `IsQuasiTransitive` on an oriented digraph, where
`D.Adj u v` and `D.Adj v w` automatically imply `u ≠ w`. -/
theorem IsQuasiTransitive.adj_or_adj_of_isOriented {D : Digraph V} (hQT : IsQuasiTransitive D)
    (hOr : D.IsOriented) {u v w : V} (huv : D.Adj u v) (hvw : D.Adj v w) :
    D.Adj u w ∨ D.Adj w u :=
  (isQuasiTransitive_of_isOriented hOr).mp hQT huv hvw

/-- On a loopless digraph, checking quasi-transitivity reduces to pairwise distinct triples
`u ≠ v`, `v ≠ w`, `u ≠ w`. -/
theorem isQuasiTransitive_of_pairwise_ne {D : Digraph V} (hLoop : D.IsLoopless)
    (h : ∀ ⦃u v w : V⦄, u ≠ v → v ≠ w → u ≠ w → D.Adj u v → D.Adj v w → D.Adj u w ∨ D.Adj w u) :
    IsQuasiTransitive D :=
  fun _ _ _ huw huv hvw ↦ h (hLoop.ne_of_adj huv) (hLoop.ne_of_adj hvw) huw huv hvw

end QuasiTransitive

/-! ### 3. Local Tournaments -/

section LocalTournament
variable {V : Type*}

/-- A digraph `D` is a local tournament if for every pair of distinct vertices `u ≠ w` that share a
common out-neighbor `v` (`D.Adj u v ∧ D.Adj w v`) or a common in-neighbor `v`
(`D.Adj v u ∧ D.Adj v w`), exactly one of the arcs `(u, w)` and `(w, u)` belongs to `D`. -/
def IsLocalTournament (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, u ≠ w → ((D.Adj u v ∧ D.Adj w v) ∨ (D.Adj v u ∧ D.Adj v w)) →
    (D.Adj u w ↔ ¬ D.Adj w u)

/-- Definitional unfolding of `IsLocalTournament`. -/
lemma isLocalTournament_def (D : Digraph V) :
    IsLocalTournament D =
      (∀ ⦃u v w : V⦄, u ≠ w → ((D.Adj u v ∧ D.Adj w v) ∨ (D.Adj v u ∧ D.Adj v w)) →
        (D.Adj u w ↔ ¬ D.Adj w u)) := by rfl

/-- Characterization of `IsLocalTournament` via common out-neighbors and common in-neighbors. -/
@[grind =] theorem isLocalTournament_iff {D : Digraph V} :
    IsLocalTournament D ↔
      ∀ ⦃u v w : V⦄, u ≠ w → ((D.Adj u v ∧ D.Adj w v) ∨ (D.Adj v u ∧ D.Adj v w)) →
        (D.Adj u w ↔ ¬ D.Adj w u) := by rfl

/-- In a local tournament, distinct out-neighbors `u ≠ w` of a common vertex `v` have at least one
arc between them. -/
theorem IsLocalTournament.adj_or_adj_of_in {D : Digraph V} (h : IsLocalTournament D) {u v w : V}
    (hne : u ≠ w) (hvu : D.Adj v u) (hvw : D.Adj v w) : D.Adj u w ∨ D.Adj w u := by
  by_cases hwu : D.Adj w u
  exacts [.inr hwu, .inl ((h hne (.inr ⟨hvu, hvw⟩)).mpr hwu)]

/-- In a local tournament, distinct in-neighbors `u ≠ w` of a common vertex `v` have at least one
arc between them. -/
theorem IsLocalTournament.adj_or_adj_of_out {D : Digraph V} (h : IsLocalTournament D) {u v w : V}
    (hne : u ≠ w) (huv : D.Adj u v) (hwv : D.Adj w v) : D.Adj u w ∨ D.Adj w u := by
  by_cases hwu : D.Adj w u
  exacts [.inr hwu, .inl ((h hne (.inl ⟨huv, hwv⟩)).mpr hwu)]

/-- The empty digraph `⊥` is a local tournament. -/
@[simp] theorem isLocalTournament_bot : IsLocalTournament (⊥ : Digraph V) :=
  fun _ _ _ _ h ↦ h.elim (fun h1 ↦ h1.1.elim) (fun h2 ↦ h2.1.elim)

/-- Every tournament is a local tournament. -/
theorem isLocalTournament_of_isTournament {D : Digraph V} (h : D.IsTournament) :
    IsLocalTournament D :=
  fun _ _ _ hne _ ↦ h.adj_iff_not_adj hne

/-- Arc reversal preserves and reflects the local-tournament property. -/
@[simp] theorem isLocalTournament_reverse_iff {D : Digraph V} :
    IsLocalTournament D.reverse ↔ IsLocalTournament D := by
  have haux {E : Digraph V} (h : IsLocalTournament E) : IsLocalTournament E.reverse := by
    intro u v w hne hor
    rw [isLocalTournament_iff] at h
    simp only [reverse_adj] at hor ⊢
    have hor' : (E.Adj w v ∧ E.Adj u v) ∨ (E.Adj v w ∧ E.Adj v u) :=
      hor.elim (fun ⟨hvu, hvw⟩ ↦ .inr ⟨hvw, hvu⟩) (fun ⟨huv, hwv⟩ ↦ .inl ⟨hwv, huv⟩)
    exact h hne.symm hor'
  exact ⟨fun h ↦ reverse_reverse D ▸ haux h, haux⟩

/-- The converse of a local tournament is a local tournament. -/
theorem IsLocalTournament.reverse {D : Digraph V} (h : IsLocalTournament D) :
    IsLocalTournament D.reverse :=
  isLocalTournament_reverse_iff.mpr h

/-- Every induced subdigraph of a local tournament is a local tournament. -/
theorem IsLocalTournament.induce {D : Digraph V} (h : IsLocalTournament D) (S : Set V) :
    IsLocalTournament (D.induce S) := by
  rw [isLocalTournament_iff] at h ⊢
  intro u v w hne hor
  simp only [induce_adj] at hor ⊢
  exact h (Subtype.val_injective.ne hne) hor

/-- Digraph isomorphisms preserve and reflect local tournaments. -/
theorem isLocalTournament_iso_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsLocalTournament D ↔ IsLocalTournament E := by
  simp only [isLocalTournament_iff]
  refine ⟨fun h x y z hne hor ↦ ?_, fun h u v w hne hor ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z
    simp only [φ.map_rel_iff] at hor ⊢
    exact h (fun heq ↦ hne (congrArg φ heq)) hor
  · rw [← φ.map_rel_iff, ← φ.map_rel_iff]
    exact h (φ.injective.ne hne)
      (hor.imp (fun h1 ↦ ⟨φ.map_rel_iff.mpr h1.1, φ.map_rel_iff.mpr h1.2⟩)
        (fun h2 ↦ ⟨φ.map_rel_iff.mpr h2.1, φ.map_rel_iff.mpr h2.2⟩))

/-- On an oriented digraph `D`, `IsLocalTournament D` holds if and only if any two distinct
out-neighbors of a common vertex are adjacent and any two distinct in-neighbors of a common vertex
are adjacent. -/
theorem isLocalTournament_iff_of_isOriented {D : Digraph V} (hOr : D.IsOriented) :
    IsLocalTournament D ↔
      (∀ ⦃u v w : V⦄, u ≠ w → D.Adj v u → D.Adj v w → D.Adj u w ∨ D.Adj w u) ∧
        (∀ ⦃u v w : V⦄, u ≠ w → D.Adj u v → D.Adj w v → D.Adj u w ∨ D.Adj w u) := by
  refine ⟨fun hLT ↦ ⟨fun _ _ _ hne hvu hvw ↦ hLT.adj_or_adj_of_in hne hvu hvw,
    fun _ _ _ hne huv hwv ↦ hLT.adj_or_adj_of_out hne huv hwv⟩, fun ⟨hin, hout⟩ ↦ ?_⟩
  rw [isLocalTournament_iff]
  intro u v w hne hor
  have huw : D.Adj u w ∨ D.Adj w u :=
    hor.elim (fun ⟨huv, hwv⟩ ↦ hout hne huv hwv) (fun ⟨hvu, hvw⟩ ↦ hin hne hvu hvw)
  exact ⟨hOr.not_adj_symm, fun hnwu ↦ huw.resolve_right hnwu⟩

/-- A loopless digraph `D` is a local tournament if and only if for every vertex `v`, both its
out-neighborhood `D.outNeighborSet v` and its in-neighborhood `D.inNeighborSet v` induce
tournaments in `D`. -/
theorem isLocalTournament_iff_induce_outNeighborSet_and_inNeighborSet {D : Digraph V}
    (hLoop : D.IsLoopless) :
    IsLocalTournament D ↔
      ∀ v : V, (D.induce (D.outNeighborSet v)).IsTournament ∧
        (D.induce (D.inNeighborSet v)).IsTournament := by
  rw [isLocalTournament_iff]
  simp_rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun hLT v ↦ ⟨⟨hLoop.induce _, fun u w hne ↦ ?_⟩, ⟨hLoop.induce _, fun u w hne ↦ ?_⟩⟩,
    fun h u v w hne hor ↦ ?_⟩
  · simp only [induce_adj]
    exact hLT (Subtype.val_injective.ne hne) (.inr ⟨u.2, w.2⟩)
  · simp only [induce_adj]
    exact hLT (Subtype.val_injective.ne hne) (.inl ⟨u.2, w.2⟩)
  · rcases hor with ⟨huv, hwv⟩ | ⟨hvu, hvw⟩
    · have hmem := (h v).2.2 (u := ⟨u, huv⟩) (v := ⟨w, hwv⟩)
        (fun heq ↦ hne (congrArg Subtype.val heq))
      simpa only [induce_adj] using hmem
    · have hmem := (h v).1.2 (u := ⟨u, hvu⟩) (v := ⟨w, hvw⟩)
        (fun heq ↦ hne (congrArg Subtype.val heq))
      simpa only [induce_adj] using hmem

end LocalTournament

/-! ### 4. Connected Oriented Quasi-Transitive Local Tournaments -/

section ConnectedCharacterization
variable {V : Type*}

/-- In any quasi-transitive local tournament `D`, distinct vertices joined by a walk in the
inclusive underlying simple graph `D.toSimpleGraphInclusive` are joined by at least one directed
arc in `D`. -/
theorem adj_or_adj_of_reachable_of_isQuasiTransitive_of_isLocalTournament {D : Digraph V}
    (hQT : IsQuasiTransitive D) (hLT : IsLocalTournament D) {u w : V} (huw : u ≠ w)
    (hreach : D.toSimpleGraphInclusive.Reachable u w) : D.Adj u w ∨ D.Adj w u := by
  have hwalk : ∀ (n : ℕ) {x z : V} (p : D.toSimpleGraphInclusive.Walk x z),
      p.length = n → x ≠ z → D.Adj x z ∨ D.Adj z x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x z p hlen hxz
      cases p with
      | nil => exact (hxz rfl).elim
      | @cons _ y _ hxy q =>
        have hxy_or : D.Adj x y ∨ D.Adj y x := (SimpleGraph.fromRel_adj ..).mp hxy |>.2
        by_cases hyz : y = z
        · exact hyz ▸ hxy_or
        · have hyz_or : D.Adj y z ∨ D.Adj z y :=
            ih q.length (by simp at hlen; omega) q rfl hyz
          rcases hxy_or with hxy_d | hyx_d <;> rcases hyz_or with hyz_d | hzy_d
          · exact hQT.adj_or_adj hxz hxy_d hyz_d
          · exact hLT.adj_or_adj_of_out hxz hxy_d hzy_d
          · exact hLT.adj_or_adj_of_in hxz hyx_d hyz_d
          · exact (hQT.adj_or_adj hxz.symm hzy_d hyx_d).symm
  obtain ⟨p⟩ := hreach
  exact hwalk p.length p rfl huw

/-- Every connected (`Preconnected`) oriented quasi-transitive local tournament is a tournament. -/
theorem isTournament_of_isQuasiTransitive_of_isLocalTournament {D : Digraph V}
    (hOr : D.IsOriented) (hConn : D.toSimpleGraphInclusive.Preconnected)
    (hQT : IsQuasiTransitive D) (hLT : IsLocalTournament D) : D.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨hOr.isLoopless, fun u w huw ↦ ⟨hOr.not_adj_symm, fun hnwu ↦ ?_⟩⟩
  exact (adj_or_adj_of_reachable_of_isQuasiTransitive_of_isLocalTournament hQT hLT huw
    (hConn u w)).resolve_right hnwu

/-- On connected (`Preconnected`) oriented digraphs, the class of tournaments coincides with the
intersection of quasi-transitive digraphs and local tournaments. -/
theorem isTournament_iff_isQuasiTransitive_and_isLocalTournament {D : Digraph V}
    (hOr : D.IsOriented) (hConn : D.toSimpleGraphInclusive.Preconnected) :
    D.IsTournament ↔ IsQuasiTransitive D ∧ IsLocalTournament D :=
  ⟨fun hT ↦ ⟨isQuasiTransitive_of_isTournament hT, isLocalTournament_of_isTournament hT⟩,
    fun ⟨hQT, hLT⟩ ↦ isTournament_of_isQuasiTransitive_of_isLocalTournament hOr hConn hQT hLT⟩

end ConnectedCharacterization

/-! ### 5. Acyclicity and Universal Dominator -/

section AcyclicAndDominator
variable {V : Type*}

/-- Every oriented quasi-transitive digraph on an arbitrary vertex type with no directed 3-cycle is
acyclic. -/
theorem isAcyclic_of_isOriented_of_isQuasiTransitive {D : Digraph V}
    (hOr : D.IsOriented) (hQT : IsQuasiTransitive D)
    (hNo3 : ∀ u v w : V, ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u)) : D.IsAcyclic := by
  have hno_back : ∀ {u v : V}, TransGen D.Adj u v → ¬ D.Adj v u := by
    intro u v huv
    induction huv with
    | single huv_adj => exact hOr.not_adj_symm huv_adj
    | @tail w z _ hwz ih =>
      intro hzu
      have hwu_ne : w ≠ u := fun heq ↦ hOr.not_adj_symm (heq ▸ hwz) hzu
      rcases hQT.adj_or_adj hwu_ne hwz hzu with hwu | huw
      · exact ih hwu
      · exact hNo3 u w z ⟨huw, hwz, hzu⟩
  rw [isAcyclic_iff]
  intro u huu
  cases huu with
  | single huu_adj => exact hOr.isLoopless.not_adj_self u huu_adj
  | tail huv hvu => exact hno_back huv hvu

/-- In a tournament `D` on an arbitrary vertex type, `u` is a source if and only if `u` dominates
every vertex `v ≠ u`. -/
theorem isSource_iff_forall_ne_adj_of_isTournament {D : Digraph V} (hT : D.IsTournament) {u : V} :
    D.IsSource u ↔ ∀ v : V, v ≠ u → D.Adj u v :=
  ⟨fun hu v hne ↦ (hT.adj_iff_not_adj hne.symm).mpr (hu.not_adj v),
    fun h ↦ isSource_iff.mpr fun v hvu ↦
      hT.isOriented.not_adj_symm (h v (hT.isLoopless.ne_of_adj hvu)) hvu⟩

/-- In a finite tournament `D`, a vertex `u` has outdegree `Fintype.card V - 1` if and only if `u`
dominates every vertex `v ≠ u`. -/
theorem outDegree_eq_card_sub_one_iff_forall_ne_adj_of_isTournament [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) {u : V} :
    D.outDegree u = Fintype.card V - 1 ↔ ∀ v : V, v ≠ u → D.Adj u v := by
  rw [← hT.inDegree_eq_zero_iff_forall_ne_adj]
  have hsum := hT.outDegree_add_inDegree u
  omega

/-- Every acyclic tournament on a finite nonempty vertex type contains a vertex `u` that dominates
every other vertex `v ≠ u`. -/
theorem exists_forall_ne_adj_of_isAcyclic_of_isTournament [Finite V] [Nonempty V] {D : Digraph V}
    (hAc : D.IsAcyclic) (hT : D.IsTournament) :
    ∃ u : V, ∀ v : V, v ≠ u → D.Adj u v := by
  obtain ⟨u, hu⟩ := hAc.exists_isSource
  exact ⟨u, (isSource_iff_forall_ne_adj_of_isTournament hT).mp hu⟩

/-- Every acyclic tournament on a finite nonempty `[Fintype V]` vertex type contains a vertex `u`
that dominates every other vertex `v ≠ u` and has outdegree `Fintype.card V - 1`. -/
theorem exists_outDegree_eq_card_sub_one_of_isAcyclic [Fintype V] [Nonempty V] {D : Digraph V}
    (hAc : D.IsAcyclic) (hT : D.IsTournament) :
    ∃ u : V, (∀ v : V, v ≠ u → D.Adj u v) ∧ D.outDegree u = Fintype.card V - 1 := by
  obtain ⟨u, hu⟩ := exists_forall_ne_adj_of_isAcyclic_of_isTournament hAc hT
  exact ⟨u, hu, (outDegree_eq_card_sub_one_iff_forall_ne_adj_of_isTournament hT).mpr hu⟩

/-- End-to-end domination theorem for $D_{G_C}^*$: any connected (`Preconnected`) oriented
quasi-transitive local tournament on a finite nonempty `[Fintype V]` vertex type with no directed
3-cycle is an acyclic tournament and admits a universal dominator of outdegree
`Fintype.card V - 1`. -/
theorem exists_universal_dominator_of_isQuasiTransitive_of_isLocalTournament
    [Fintype V] [Nonempty V] {D : Digraph V} (hOr : D.IsOriented)
    (hConn : D.toSimpleGraphInclusive.Preconnected) (hQT : IsQuasiTransitive D)
    (hLT : IsLocalTournament D) (hNo3 : ∀ u v w : V, ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u)) :
    D.IsAcyclic ∧ D.IsTournament ∧
      ∃ u : V, (∀ v : V, v ≠ u → D.Adj u v) ∧ D.outDegree u = Fintype.card V - 1 := by
  have hAc : D.IsAcyclic := isAcyclic_of_isOriented_of_isQuasiTransitive hOr hQT hNo3
  have hT : D.IsTournament := isTournament_of_isQuasiTransitive_of_isLocalTournament hOr hConn
    hQT hLT
  exact ⟨hAc, hT, exists_outDegree_eq_card_sub_one_of_isAcyclic hAc hT⟩

end AcyclicAndDominator

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Sharpness of `Preconnected` on `Fin 2`: the edgeless digraph `⊥ : Digraph (Fin 2)` is oriented,
acyclic, quasi-transitive, and a local tournament, yet is disconnected and not a tournament. -/
theorem not_isTournament_bot_fin_two :
    (⊥ : Digraph (Fin 2)).IsOriented ∧
      (⊥ : Digraph (Fin 2)).IsAcyclic ∧
      IsQuasiTransitive (⊥ : Digraph (Fin 2)) ∧
      IsLocalTournament (⊥ : Digraph (Fin 2)) ∧
      ¬ (⊥ : Digraph (Fin 2)).toSimpleGraphInclusive.Preconnected ∧
      ¬ (⊥ : Digraph (Fin 2)).IsTournament := by
  refine ⟨isOriented_bot, isAcyclic_bot, isQuasiTransitive_bot, isLocalTournament_bot, ?_, ?_⟩
  · rw [toSimpleGraphInclusive_bot, SimpleGraph.preconnected_bot_iff_subsingleton]
    exact not_subsingleton (Fin 2)
  · exact fun hT ↦ (hT.adj_or_adj Fin.zero_ne_one).elim id id

/-- Sharpness of `IsOriented` on `Fin 2`: the loopless bidirected edge
`(⊤ : SimpleGraph (Fin 2)).toDigraph` is connected, quasi-transitive, and a local tournament, yet
contains a symmetric arc and is not a tournament. -/
theorem exists_fin_two_preconnected_not_isOriented_not_isTournament :
    ∃ D : Digraph (Fin 2), D.IsLoopless ∧ D.toSimpleGraphInclusive.Preconnected ∧
      IsQuasiTransitive D ∧ IsLocalTournament D ∧ IsSymmetricArc D 0 1 ∧
      ¬ D.IsOriented ∧ ¬ D.IsTournament := by
  let D : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
  refine ⟨D, SimpleGraph.isLoopless_toDigraph _, ?_, ?_, ?_,
    ⟨Fin.zero_ne_one, Fin.zero_ne_one.symm⟩,
    fun hOr ↦ hOr.not_adj_symm Fin.zero_ne_one Fin.zero_ne_one.symm,
    fun hT ↦ hT.isOriented.not_adj_symm Fin.zero_ne_one Fin.zero_ne_one.symm⟩
  · rw [SimpleGraph.toSimpleGraphInclusive_toDigraph]
    exact fun _ _ ↦ SimpleGraph.reachable_top
  · intro u v w hne _ _
    exact .inl hne
  · intro u v w hne hor
    exfalso
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [D]

/-- The 2-arc inward star `0 → 2, 1 → 2` on `Fin 3`, separating `IsQuasiTransitive` from
`IsLocalTournament`. -/
def inStarFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∨ u = 1) ∧ v = 2

/-- Definitional unfolding of `inStarFinThree`. -/
lemma inStarFinThree_def :
    inStarFinThree = ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩ := by rfl

/-- Adjacency characterization for `inStarFinThree`. -/
@[simp, grind =] theorem inStarFinThree_adj (u v : Fin 3) :
    inStarFinThree.Adj u v ↔ (u = 0 ∨ u = 1) ∧ v = 2 := by rfl

/-- Decidable adjacency instance for `inStarFinThree`. -/
instance instDecidableRelInStarFinThreeAdj : DecidableRel inStarFinThree.Adj :=
  fun u v ↦ by rw [inStarFinThree_adj]; infer_instance

/-- Separation witness on `Fin 3` (`IsQuasiTransitive ∧ ¬ IsLocalTournament`): `inStarFinThree`
(`0 → 2, 1 → 2`) is oriented, acyclic, connected (`Preconnected`), and quasi-transitive, yet is not
a local tournament (and hence not a tournament). -/
theorem exists_fin_three_isQuasiTransitive_and_not_isLocalTournament :
    ∃ D : Digraph (Fin 3), D.IsOriented ∧ D.IsAcyclic ∧
      D.toSimpleGraphInclusive.Preconnected ∧
      IsQuasiTransitive D ∧ ¬ IsLocalTournament D ∧ ¬ D.IsTournament := by
  refine ⟨inStarFinThree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOriented_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> simp
  · exact isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  · have h02 : inStarFinThree.toSimpleGraphInclusive.Adj 0 2 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, .inl (by simp)⟩
    have h12 : inStarFinThree.toSimpleGraphInclusive.Adj 1 2 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, .inl (by simp)⟩
    intro u v
    have hu2 : inStarFinThree.toSimpleGraphInclusive.Reachable u 2 := by
      fin_cases u
      exacts [h02.reachable, h12.reachable, .rfl]
    have hv2 : inStarFinThree.toSimpleGraphInclusive.Reachable v 2 := by
      fin_cases v
      exacts [h02.reachable, h12.reachable, .rfl]
    exact hu2.trans hv2.symm
  · rw [isQuasiTransitive_iff]
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  · intro hLT
    have h01 := hLT.adj_or_adj_of_out (u := 0) (v := 2) (w := 1) (by decide) (by simp) (by simp)
    revert h01; simp
  · intro hT
    have h01 := hT.adj_or_adj (u := 0) (v := 1) (by decide)
    revert h01; simp

/-- The directed 4-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`, separating `IsLocalTournament` from
`IsQuasiTransitive`. -/
def cycFourDigraph : Digraph (Fin 4) where
  Adj u v := v = u + 1

/-- Definitional unfolding of `cycFourDigraph`. -/
lemma cycFourDigraph_def : cycFourDigraph = ⟨fun u v ↦ v = u + 1⟩ := by rfl

/-- Adjacency characterization for `cycFourDigraph`. -/
@[simp, grind =] theorem cycFourDigraph_adj (u v : Fin 4) :
    cycFourDigraph.Adj u v ↔ v = u + 1 := by rfl

/-- Decidable adjacency instance for `cycFourDigraph`. -/
instance instDecidableRelCycFourDigraphAdj : DecidableRel cycFourDigraph.Adj :=
  fun u v ↦ by rw [cycFourDigraph_adj]; infer_instance

/-- Separation witness on `Fin 4` (`IsLocalTournament ∧ ¬ IsQuasiTransitive`): the directed 4-cycle
`cycFourDigraph` (`0 → 1 → 2 → 3 → 0`) is oriented, connected (`Preconnected`), 3-cycle-free, and a
local tournament, yet is neither quasi-transitive, acyclic, nor a tournament. -/
theorem exists_fin_four_isLocalTournament_and_not_isQuasiTransitive :
    ∃ D : Digraph (Fin 4), D.IsOriented ∧
      D.toSimpleGraphInclusive.Preconnected ∧
      (∀ u v w : Fin 4, ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u)) ∧
      IsLocalTournament D ∧ ¬ IsQuasiTransitive D ∧ ¬ D.IsAcyclic ∧ ¬ D.IsTournament := by
  refine ⟨cycFourDigraph, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOriented_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> simp
  · have h01 : cycFourDigraph.toSimpleGraphInclusive.Adj 0 1 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, .inl (by simp)⟩
    have h12 : cycFourDigraph.toSimpleGraphInclusive.Adj 1 2 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, .inl (by simp)⟩
    have h23 : cycFourDigraph.toSimpleGraphInclusive.Adj 2 3 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨by decide, .inl (by simp)⟩
    have h0 : ∀ v : Fin 4, cycFourDigraph.toSimpleGraphInclusive.Reachable 0 v := by
      intro v
      fin_cases v
      exacts [.rfl, h01.reachable, h01.reachable.trans h12.reachable,
        (h01.reachable.trans h12.reachable).trans h23.reachable]
    exact fun u v ↦ (h0 u).symm.trans (h0 v)
  · intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  · rw [isLocalTournament_iff]
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp
  · intro hQT
    have h02 := hQT.adj_or_adj (u := 0) (v := 1) (w := 2) (by decide) (by simp) (by simp)
    revert h02; simp
  · intro hAc
    have h01 : cycFourDigraph.Adj 0 1 := by simp
    have h12 : cycFourDigraph.Adj 1 2 := by simp
    have h23 : cycFourDigraph.Adj 2 3 := by simp
    have h30 : cycFourDigraph.Adj 3 0 := by simp
    exact hAc.not_transGen_self 0 ((((TransGen.single h01).tail h12).tail h23).tail h30)
  · intro hT
    have h02 := hT.adj_or_adj (u := 0) (v := 2) (by decide)
    revert h02; simp

/-- Sharpness of 3-cycle exclusion on `Fin 3`: `cycTournamentFinThree` (`0 → 1 → 2 → 0`) is an
oriented, connected, quasi-transitive local tournament (hence a tournament), yet contains a
directed 3-cycle, is not acyclic, and admits no universal dominator. -/
theorem not_isAcyclic_and_no_dominator_cycTournamentFinThree :
    cycTournamentFinThree.IsOriented ∧
      cycTournamentFinThree.toSimpleGraphInclusive.Preconnected ∧
      IsQuasiTransitive cycTournamentFinThree ∧
      IsLocalTournament cycTournamentFinThree ∧
      cycTournamentFinThree.IsTournament ∧
      ¬ cycTournamentFinThree.IsAcyclic ∧
      ¬ ∃ u : Fin 3, ∀ v : Fin 3, v ≠ u → cycTournamentFinThree.Adj u v := by
  have hT := isTournament_cycTournamentFinThree
  refine ⟨hT.isOriented, ?_, isQuasiTransitive_of_isTournament hT,
    isLocalTournament_of_isTournament hT, hT, ?_, ?_⟩
  · rw [hT.isOrientationOf_top.toSimpleGraphInclusive_eq]
    exact fun _ _ ↦ SimpleGraph.reachable_top
  · intro hAc
    have h01 : cycTournamentFinThree.Adj 0 1 := by decide
    have h12 : cycTournamentFinThree.Adj 1 2 := by decide
    have h20 : cycTournamentFinThree.Adj 2 0 := by decide
    exact hAc.not_transGen_self 0 (((TransGen.single h01).tail h12).tail h20)
  · rintro ⟨u, hu⟩
    fin_cases u
    · exact absurd (hu 2 (by decide)) (by decide)
    · exact absurd (hu 0 (by decide)) (by decide)
    · exact absurd (hu 1 (by decide)) (by decide)

/-- Non-degenerate joint-consistency witness on `Fin 4`: the transitive tournament
`ofLinearOrder inferInstance` on `Fin 4` simultaneously satisfies `IsOriented`, `Preconnected`,
`IsQuasiTransitive`, `IsLocalTournament`, 3-cycle-freeness, `IsAcyclic`, and `IsTournament`, with
unique universal dominator `0 : Fin 4` of outdegree `3`. -/
theorem exists_fin_four_acyclic_tournament_dominator :
    ∃ D : Digraph (Fin 4),
      D.IsOriented ∧
      D.toSimpleGraphInclusive.Preconnected ∧
      IsQuasiTransitive D ∧
      IsLocalTournament D ∧
      (∀ u v w : Fin 4, ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u)) ∧
      D.IsAcyclic ∧
      D.IsTournament ∧
      (∀ v : Fin 4, v ≠ 0 → D.Adj 0 v) ∧
      D.outDegree 0 = 3 := by
  let D : Digraph (Fin 4) := ofLinearOrder inferInstance
  have hT : D.IsTournament := isTournament_ofLinearOrder _
  have hNo3 : ∀ u v w : Fin 4, ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u) := by
    rintro u v w ⟨huv, hvw, hwu⟩
    exact lt_irrefl u ((lt_trans huv hvw).trans hwu)
  have hAc : D.IsAcyclic := isAcyclic_of_isOriented_of_isQuasiTransitive hT.isOriented
    (isQuasiTransitive_of_isTournament hT) hNo3
  have hdom : ∀ v : Fin 4, v ≠ 0 → D.Adj 0 v := fun v hv ↦ Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv)
  refine ⟨D, hT.isOriented, ?_, isQuasiTransitive_of_isTournament hT,
    isLocalTournament_of_isTournament hT, hNo3, hAc, hT, hdom, ?_⟩
  · rw [hT.isOrientationOf_top.toSimpleGraphInclusive_eq]
    exact fun _ _ ↦ SimpleGraph.reachable_top
  · exact (outDegree_eq_card_sub_one_iff_forall_ne_adj_of_isTournament hT).mpr hdom

end Witnesses

end Papers.arxiv_1810_04372
