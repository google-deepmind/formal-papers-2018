module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, "The $g$-good
   neighbour diagnosability of hierarchical cubic networks", arXiv:1812.00004 (v1),
   https://arxiv.org/abs/1812.00004v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Fault-Tolerant Connectivity and System-Level Diagnosis Models (`PMC` and `MM*`)

This module formalizes the graph-theoretic fault-tolerance and system-level diagnosis primitives
for Shu-Li Zhao and Rong-Xia Hao, *"The $g$-good neighbour diagnosability of hierarchical cubic
networks"* (`arXiv:1812.00004v1`), under standard Lean axioms:

1. **$g$-good-neighbor faulty sets and $R^g$-vertex-connectivity**:
   `IsGoodNeighborFaultSet`, intersection closure on finite/locally finite graphs, induced-subgraph
   and `Finset` degree bridges, `IsRgVertexCut` via induced-complement disconnectedness, partition
   disconnectors, and `rgVertexConnectivity` ($\kappa^g(G)$).
2. **Preparata–Metze–Chien (`PMC`) diagnosis model**:
   directed-edge test syndromes `PMCSyndrome`, fault consistency `IsConsistentPMC`,
   distinguishability `IsDistinguishablePMC`, the edge-cut characterization across
   $(F_1 \cup F_2)^c$ and $F_1 \triangle F_2$, $g$-good-neighbor $t$-diagnosability
   `IsGoodNeighborDiagnosablePMC`, and $g$-good-neighbor diagnosability
   `goodNeighborDiagnosabilityPMC` ($t_g(G)$).
3. **Maeng–Malek (`MM*`) comparison diagnosis model**:
   two-neighbor comparator queries `MMStarQuery`, comparison syndromes `MMStarSyndrome`, fault
   consistency `IsConsistentMM`, distinguishability `IsDistinguishableMM`, the three-condition
   combinatorial characterization of `MM*`-distinguishability, monotonicity from `MM*` to `PMC`
   distinguishability, $g$-good-neighbor $t$-diagnosability `IsGoodNeighborDiagnosableMM`, and
   $g$-good-neighbor diagnosability `goodNeighborDiagnosabilityMM` ($t_g(G)$).

## Main declarations

* `Papers.arxiv_1812_00004.IsGoodNeighborFaultSet`,
  `Papers.arxiv_1812_00004.IsGoodNeighborFaultSet.inter`,
  `Papers.arxiv_1812_00004.ncard_neighborSet_inter_eq_degree_induce`,
  `Papers.arxiv_1812_00004.ncard_neighborSet_sdiff_eq_degree_induce_compl`,
  `Papers.arxiv_1812_00004.ncard_neighborSet_sdiff_coe_finset`,
  `Papers.arxiv_1812_00004.ncard_neighborSet_sdiff_eq_card_sdiff_toFinset`.
* `Papers.arxiv_1812_00004.IsRgVertexCut`,
  `Papers.arxiv_1812_00004.not_preconnected_induce_compl_of_partition`,
  `Papers.arxiv_1812_00004.isRgVertexCut_of_partition`,
  `Papers.arxiv_1812_00004.isRgVertexCut_inter_of_no_cross_edge`,
  `Papers.arxiv_1812_00004.rgVertexConnectivity`.
* `Papers.arxiv_1812_00004.PMCSyndrome`,
  `Papers.arxiv_1812_00004.IsConsistentPMC`,
  `Papers.arxiv_1812_00004.consistentSyndromesPMC`,
  `Papers.arxiv_1812_00004.IsIndistinguishablePMC`,
  `Papers.arxiv_1812_00004.IsDistinguishablePMC`,
  `Papers.arxiv_1812_00004.isDistinguishablePMC_iff`,
  `Papers.arxiv_1812_00004.IsGoodNeighborDiagnosablePMC`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC`.
* `Papers.arxiv_1812_00004.MMStarQuery`,
  `Papers.arxiv_1812_00004.MMStarSyndrome`,
  `Papers.arxiv_1812_00004.IsConsistentMM`,
  `Papers.arxiv_1812_00004.consistentSyndromesMM`,
  `Papers.arxiv_1812_00004.IsIndistinguishableMM`,
  `Papers.arxiv_1812_00004.IsDistinguishableMM`,
  `Papers.arxiv_1812_00004.isDistinguishableMM_iff`,
  `Papers.arxiv_1812_00004.IsDistinguishableMM.isDistinguishablePMC`,
  `Papers.arxiv_1812_00004.IsGoodNeighborDiagnosableMM`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM`.

## Source correspondence

* Abstract & Section 1 (`diagnosability.tex`, lines 55–82): $R^g$-vertex-cut `IsRgVertexCut`,
  $R^g$-vertex-connectivity $\kappa^g(G)$ (`rgVertexConnectivity`), `PMC` and `MM*` diagnosis
  models.
* Section 2 (`diagnosability.tex`, lines 87–100): $g$-good-neighbor faulty set
  (`IsGoodNeighborFaultSet`), consistent syndromes $\sigma(F)$ (`consistentSyndromesPMC`,
  `consistentSyndromesMM`), indistinguishable and distinguishable pairs
  (`IsIndistinguishablePMC`, `IsDistinguishablePMC`, `IsIndistinguishableMM`,
  `IsDistinguishableMM`), $g$-good-neighbor $t$-diagnosability and $t_g(G)$
  (`IsGoodNeighborDiagnosablePMC`, `goodNeighborDiagnosabilityPMC`,
  `IsGoodNeighborDiagnosableMM`, `goodNeighborDiagnosabilityMM`).
* Section 3, Definition 2 (, line 211): `IsGoodNeighborDiagnosablePMC`,
  `isGoodNeighborDiagnosablePMC_iff_of_finite` (and `MM*` counterpart
  `IsGoodNeighborDiagnosableMM`, `isGoodNeighborDiagnosableMM_iff_of_finite`).
* Section 3, Lemma 9 (, line 215): `isDistinguishablePMC_iff`.
* Section 4, Lemma 10 (, lines 305–313): `isDistinguishableMM_iff`.
-/

public section

namespace Papers.arxiv_1812_00004

open scoped Finset

/-! ### Order-theoretic helpers for downward-closed diagnosability predicates -/

private lemma mem_upperBounds_of_anti {P : ℕ → Prop}
    (hanti : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≤ t₂ → P t₂ → P t₁) {b : ℕ} (hnot : ¬ P (b + 1)) :
    b ∈ upperBounds {t : ℕ | P t} := by
  intro t ht
  by_contra hlt
  exact hnot (hanti (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)) ht)

private lemma bddAbove_of_anti {P : ℕ → Prop}
    (hanti : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≤ t₂ → P t₂ → P t₁) {b : ℕ} (hnot : ¬ P (b + 1)) :
    BddAbove {t : ℕ | P t} :=
  ⟨b, mem_upperBounds_of_anti hanti hnot⟩

private lemma sSup_le_of_zero_of_anti {P : ℕ → Prop} (h0 : P 0)
    (hanti : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≤ t₂ → P t₂ → P t₁) {b : ℕ} (hnot : ¬ P (b + 1)) :
    sSup {t : ℕ | P t} ≤ b :=
  csSup_le ⟨0, h0⟩ (mem_upperBounds_of_anti hanti hnot)

private lemma isGreatest_and_sSup_eq_of_anti {P : ℕ → Prop}
    (hanti : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≤ t₂ → P t₂ → P t₁) {b : ℕ} (hb : P b) (hnot : ¬ P (b + 1)) :
    IsGreatest {t : ℕ | P t} b ∧ sSup {t : ℕ | P t} = b := by
  have hgreat : IsGreatest {t : ℕ | P t} b := ⟨hb, mem_upperBounds_of_anti hanti hnot⟩
  exact ⟨hgreat, hgreat.csSup_eq⟩

/-! ### $g$-good-neighbor faulty sets and $R^g$-vertex-connectivity -/

/-- A vertex subset `F` of a simple graph `G` is a `g`-good-neighbor faulty set if every fault-free
vertex `v ∉ F` has at least `g` fault-free neighbors in `G`. -/
def IsGoodNeighborFaultSet {V : Type*} (G : SimpleGraph V) (g : ℕ) (F : Set V) : Prop :=
  ∀ v ∉ F, g ≤ (G.neighborSet v \ F).ncard

theorem isGoodNeighborFaultSet_def {V : Type*} (G : SimpleGraph V) (g : ℕ) (F : Set V) :
    IsGoodNeighborFaultSet G g F = ∀ v ∉ F, g ≤ (G.neighborSet v \ F).ncard := by
  rfl

@[grind =]
theorem isGoodNeighborFaultSet_iff {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V} :
    IsGoodNeighborFaultSet G g F ↔ ∀ v ∉ F, g ≤ (G.neighborSet v \ F).ncard :=
  Iff.rfl

@[simp]
theorem isGoodNeighborFaultSet_zero {V : Type*} (G : SimpleGraph V) (F : Set V) :
    IsGoodNeighborFaultSet G 0 F :=
  fun _ _ ↦ Nat.zero_le _

@[simp]
theorem isGoodNeighborFaultSet_univ {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    IsGoodNeighborFaultSet G g Set.univ :=
  fun _ hv ↦ (hv (Set.mem_univ _)).elim

@[simp]
theorem isGoodNeighborFaultSet_empty {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    IsGoodNeighborFaultSet G g ∅ ↔ ∀ v : V, g ≤ (G.neighborSet v).ncard := by
  simp [isGoodNeighborFaultSet_iff]

theorem IsGoodNeighborFaultSet.anti {V : Type*} {G : SimpleGraph V} {g₁ g₂ : ℕ} {F : Set V}
    (hg : g₁ ≤ g₂) (h : IsGoodNeighborFaultSet G g₂ F) :
    IsGoodNeighborFaultSet G g₁ F :=
  fun v hv ↦ hg.trans (h v hv)

private lemma isGoodNeighborFaultSet_inter_of_finite_neighborSet {V : Type*} {G : SimpleGraph V}
    {g : ℕ} {F₁ F₂ : Set V} (hfin : ∀ v : V, (G.neighborSet v).Finite)
    (h₁ : IsGoodNeighborFaultSet G g F₁) (h₂ : IsGoodNeighborFaultSet G g F₂) :
    IsGoodNeighborFaultSet G g (F₁ ∩ F₂) := by
  intro v hv
  have hsubfin : (G.neighborSet v \ (F₁ ∩ F₂)).Finite := (hfin v).subset Set.sdiff_subset
  by_cases hv₁ : v ∈ F₁
  · have hv₂ : v ∉ F₂ := fun hv₂ ↦ hv ⟨hv₁, hv₂⟩
    exact (h₂ v hv₂).trans
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right Set.inter_subset_right) hsubfin)
  · exact (h₁ v hv₁).trans
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right Set.inter_subset_left) hsubfin)

/-- On a finite graph, the intersection of two `g`-good-neighbor faulty sets is again a
`g`-good-neighbor faulty set. -/
theorem IsGoodNeighborFaultSet.inter {V : Type*} [Finite V] {G : SimpleGraph V} {g : ℕ}
    {F₁ F₂ : Set V} (h₁ : IsGoodNeighborFaultSet G g F₁) (h₂ : IsGoodNeighborFaultSet G g F₂) :
    IsGoodNeighborFaultSet G g (F₁ ∩ F₂) :=
  isGoodNeighborFaultSet_inter_of_finite_neighborSet (fun _ ↦ Set.toFinite _) h₁ h₂

/-- On a locally finite graph, the intersection of two `g`-good-neighbor faulty sets is again a
`g`-good-neighbor faulty set. -/
theorem IsGoodNeighborFaultSet.inter_of_locallyFinite {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {g : ℕ} {F₁ F₂ : Set V}
    (h₁ : IsGoodNeighborFaultSet G g F₁) (h₂ : IsGoodNeighborFaultSet G g F₂) :
    IsGoodNeighborFaultSet G g (F₁ ∩ F₂) :=
  isGoodNeighborFaultSet_inter_of_finite_neighborSet (fun v ↦ Set.toFinite (G.neighborSet v)) h₁ h₂

/-- The cardinality of the neighbors of `v` inside `S` equals the degree of `⟨v, hv⟩` in the
induced subgraph `G.induce S`. -/
theorem ncard_neighborSet_inter_eq_degree_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    (v : V) (hv : v ∈ S) [Fintype ((G.induce S).neighborSet ⟨v, hv⟩)] :
    (G.neighborSet v ∩ S).ncard = (G.induce S).degree ⟨v, hv⟩ := by
  rw [← SimpleGraph.ncard_neighborSet (G := G.induce S) ⟨v, hv⟩]
  have himg : Subtype.val '' ((G.induce S).neighborSet ⟨v, hv⟩) = G.neighborSet v ∩ S := by
    ext x
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Subtype.exists,
      exists_and_right, exists_eq_right, Set.mem_inter_iff]
    exact ⟨fun ⟨hx, hadj⟩ ↦ ⟨hadj, hx⟩, fun ⟨hadj, hx⟩ ↦ ⟨hx, hadj⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The fault-free neighbor count `(G.neighborSet v \ F).ncard` equals the degree of `⟨v, hv⟩` in
the induced fault-free subgraph `G.induce Fᶜ`. -/
theorem ncard_neighborSet_sdiff_eq_degree_induce_compl {V : Type*} (G : SimpleGraph V) (F : Set V)
    (v : V) (hv : v ∉ F) [Fintype ((G.induce Fᶜ).neighborSet ⟨v, hv⟩)] :
    (G.neighborSet v \ F).ncard = (G.induce Fᶜ).degree ⟨v, hv⟩ :=
  ncard_neighborSet_inter_eq_degree_induce G Fᶜ v hv

/-- When `v` has finitely many neighbors and `F` is a `Finset`, `(G.neighborSet v \ F).ncard`
agrees with `#(G.neighborFinset v \ F)`. -/
theorem ncard_neighborSet_sdiff_coe_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) [Fintype (G.neighborSet v)] (F : Finset V) :
    (G.neighborSet v \ (F : Set V)).ncard = #(G.neighborFinset v \ F) := by
  rw [← SimpleGraph.coe_neighborFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- When `v` has finitely many neighbors and `F : Set V` has a `Fintype` instance,
`(G.neighborSet v \ F).ncard` agrees with `#(G.neighborFinset v \ F.toFinset)`. -/
theorem ncard_neighborSet_sdiff_eq_card_sdiff_toFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] (F : Set V) [Fintype F] :
    (G.neighborSet v \ F).ncard = #(G.neighborFinset v \ F.toFinset) := by
  simpa only [Set.coe_toFinset] using ncard_neighborSet_sdiff_coe_finset G v F.toFinset

/-- Characterization of `IsGoodNeighborFaultSet` via vertex degrees in the induced subgraph
`G.induce Fᶜ` on a finite graph. -/
theorem isGoodNeighborFaultSet_iff_degree_induce_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : ℕ) (F : Set V) [DecidablePred (· ∈ F)] :
    IsGoodNeighborFaultSet G g F ↔
      ∀ (v : V) (hv : v ∉ F), g ≤ (G.induce Fᶜ).degree ⟨v, hv⟩ := by
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  rw [ncard_neighborSet_sdiff_eq_degree_induce_compl G F v hv]

/-- Characterization of `IsGoodNeighborFaultSet` for `Finset` fault sets on locally finite graphs
via `G.neighborFinset`. -/
theorem isGoodNeighborFaultSet_coe_finset_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (g : ℕ) (F : Finset V) :
    IsGoodNeighborFaultSet G g (F : Set V) ↔ ∀ v ∉ F, g ≤ #(G.neighborFinset v \ F) := by
  simp_rw [isGoodNeighborFaultSet_iff, Finset.mem_coe, ncard_neighborSet_sdiff_coe_finset]

/-- A vertex subset `F` is an `R^g`-vertex-cut of `G` if `G - F` (`G.induce Fᶜ`) is disconnected
(not preconnected, hence having at least two connected components) and every vertex in `Fᶜ` has at
least `g` neighbors in `Fᶜ`. -/
def IsRgVertexCut {V : Type*} (G : SimpleGraph V) (g : ℕ) (F : Set V) : Prop :=
  ¬ (G.induce Fᶜ).Preconnected ∧ IsGoodNeighborFaultSet G g F

theorem isRgVertexCut_def {V : Type*} (G : SimpleGraph V) (g : ℕ) (F : Set V) :
    IsRgVertexCut G g F = (¬ (G.induce Fᶜ).Preconnected ∧ IsGoodNeighborFaultSet G g F) := by
  rfl

@[grind =]
theorem isRgVertexCut_iff {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V} :
    IsRgVertexCut G g F ↔ ¬ (G.induce Fᶜ).Preconnected ∧ IsGoodNeighborFaultSet G g F :=
  Iff.rfl

theorem IsRgVertexCut.not_preconnected {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V}
    (h : IsRgVertexCut G g F) : ¬ (G.induce Fᶜ).Preconnected :=
  h.1

theorem IsRgVertexCut.isGoodNeighborFaultSet {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V}
    (h : IsRgVertexCut G g F) : IsGoodNeighborFaultSet G g F :=
  h.2

theorem IsRgVertexCut.anti {V : Type*} {G : SimpleGraph V} {g₁ g₂ : ℕ} {F : Set V}
    (hg : g₁ ≤ g₂) (h : IsRgVertexCut G g₂ F) : IsRgVertexCut G g₁ F :=
  ⟨h.1, h.2.anti hg⟩

/-- Any `R^g`-vertex-cut leaves at least two distinct vertices in `Fᶜ`. -/
theorem IsRgVertexCut.exists_ne_compl {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V}
    (h : IsRgVertexCut G g F) : ∃ u ∉ F, ∃ v ∉ F, u ≠ v := by
  have hns : ¬ Subsingleton (Fᶜ : Set V) := fun hsub ↦
    h.1 (@SimpleGraph.Preconnected.of_subsingleton _ _ hsub)
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := hns
  exact ⟨u, hu, v, hv, fun heq ↦ huv (Subtype.ext heq)⟩

/-- Any `R^g`-vertex-cut has a nonempty complement `Fᶜ`. -/
theorem IsRgVertexCut.compl_nonempty {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V}
    (h : IsRgVertexCut G g F) : Fᶜ.Nonempty := by
  obtain ⟨u, hu, -⟩ := h.exists_ne_compl
  exact ⟨u, hu⟩

theorem IsRgVertexCut.ne_univ {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Set V}
    (h : IsRgVertexCut G g F) : F ≠ Set.univ := by
  rintro rfl
  obtain ⟨u, hu⟩ := h.compl_nonempty
  exact hu (Set.mem_univ u)

/-- If `Fᶜ` is partitioned into two nonempty disjoint subsets `A` and `B` with no edge of `G`
between `A` and `B`, then the induced subgraph `G.induce Fᶜ` is not preconnected. -/
theorem not_preconnected_induce_compl_of_partition {V : Type*} {G : SimpleGraph V} {F A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hunion : A ∪ B = Fᶜ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    ¬ (G.induce Fᶜ).Preconnected := by
  intro hconn
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have haF : a ∈ Fᶜ := hunion ▸ Set.mem_union_left B ha
  have hbF : b ∈ Fᶜ := hunion ▸ Set.mem_union_right A hb
  obtain ⟨p⟩ := hconn ⟨a, haF⟩ ⟨b, hbF⟩
  have walk_stay : ∀ {x y : ↥Fᶜ}, (G.induce Fᶜ).Walk x y → x.1 ∈ A → y.1 ∈ B → False := by
    intro x y q
    induction q with
    | nil =>
      intro hxA hxB
      exact Set.disjoint_left.mp hdisj hxA hxB
    | @cons u w z hadj q ih =>
      intro huA hzB
      have hwAB : w.1 ∈ A ∪ B := hunion.symm ▸ w.2
      rcases hwAB with hwA | hwB
      · exact ih hwA hzB
      · exact hno u.1 huA w.1 hwB hadj
  exact walk_stay p ha hb

/-- Partition criterion for `IsRgVertexCut`: if `F` is a `g`-good-neighbor faulty set and `Fᶜ`
splits into two nonempty disjoint subsets with no edges between them, then `F` is an
`R^g`-vertex-cut. -/
theorem isRgVertexCut_of_partition {V : Type*} {G : SimpleGraph V} {g : ℕ} {F A B : Set V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hunion : A ∪ B = Fᶜ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hgood : IsGoodNeighborFaultSet G g F) :
    IsRgVertexCut G g F :=
  ⟨not_preconnected_induce_compl_of_partition hA hB hdisj hunion hno, hgood⟩

/-- On a finite graph, if `F₁` and `F₂` are distinct `g`-good-neighbor faulty sets whose union does
not cover `V` and there is no edge between `(F₁ ∪ F₂)ᶜ` and `symmDiff F₁ F₂`, then `F₁ ∩ F₂` is an
`R^g`-vertex-cut of `G`. -/
theorem isRgVertexCut_inter_of_no_cross_edge {V : Type*} [Finite V] {G : SimpleGraph V} {g : ℕ}
    {F₁ F₂ : Set V} (hne : F₁ ≠ F₂) (hcompl : (F₁ ∪ F₂)ᶜ.Nonempty)
    (h₁ : IsGoodNeighborFaultSet G g F₁) (h₂ : IsGoodNeighborFaultSet G g F₂)
    (hno : ∀ u ∈ (F₁ ∪ F₂)ᶜ, ∀ v ∈ symmDiff F₁ F₂, ¬ G.Adj u v) :
    IsRgVertexCut G g (F₁ ∩ F₂) := by
  have hsd : (symmDiff F₁ F₂).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne)
  have hdisj : Disjoint (F₁ ∪ F₂)ᶜ (symmDiff F₁ F₂) := by
    rw [Set.disjoint_left]
    intro x hx hxsd
    exact hx (Set.symmDiff_subset_union hxsd)
  have hunion : (F₁ ∪ F₂)ᶜ ∪ symmDiff F₁ F₂ = (F₁ ∩ F₂)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_symmDiff, Set.mem_inter_iff]
    tauto
  exact isRgVertexCut_of_partition hcompl hsd hdisj hunion hno (h₁.inter h₂)

/-- The `R^g`-vertex-connectivity `κ^g(G)` of a simple graph `G`, defined as the minimum
cardinality of a finite `R^g`-vertex-cut of `G` (and `0` if no finite `R^g`-vertex-cut exists). -/
noncomputable def rgVertexConnectivity {V : Type*} (G : SimpleGraph V) (g : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ F : Set V, F.Finite ∧ IsRgVertexCut G g F ∧ F.ncard = k}

theorem rgVertexConnectivity_def {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    rgVertexConnectivity G g =
      sInf {k : ℕ | ∃ F : Set V, F.Finite ∧ IsRgVertexCut G g F ∧ F.ncard = k} := by
  rfl

theorem rgVertexConnectivity_le_of_isRgVertexCut {V : Type*} {G : SimpleGraph V} {g : ℕ}
    {F : Set V} (hfin : F.Finite) (hcut : IsRgVertexCut G g F) :
    rgVertexConnectivity G g ≤ F.ncard :=
  Nat.sInf_le ⟨F, hfin, hcut, rfl⟩

theorem rgVertexConnectivity_le_of_isRgVertexCut_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} {F : Set V} (hcut : IsRgVertexCut G g F) :
    rgVertexConnectivity G g ≤ F.ncard :=
  rgVertexConnectivity_le_of_isRgVertexCut F.toFinite hcut

theorem le_rgVertexConnectivity_of_forall {V : Type*} {G : SimpleGraph V} {g k : ℕ}
    (hex : ∃ F : Set V, F.Finite ∧ IsRgVertexCut G g F)
    (hmin : ∀ F : Set V, F.Finite → IsRgVertexCut G g F → k ≤ F.ncard) :
    k ≤ rgVertexConnectivity G g := by
  obtain ⟨F₀, hfin₀, hcut₀⟩ := hex
  refine le_csInf ⟨F₀.ncard, F₀, hfin₀, hcut₀, rfl⟩ ?_
  rintro _ ⟨F, hfin, hcut, rfl⟩
  exact hmin F hfin hcut

theorem rgVertexConnectivity_eq_of_isLeast {V : Type*} {G : SimpleGraph V} {g m : ℕ}
    (h : IsLeast {k : ℕ | ∃ F : Set V, F.Finite ∧ IsRgVertexCut G g F ∧ F.ncard = k} m) :
    rgVertexConnectivity G g = m :=
  h.csInf_eq

theorem rgVertexConnectivity_eq_of_exists_and_forall {V : Type*} {G : SimpleGraph V} {g m : ℕ}
    (hex : ∃ F : Set V, F.Finite ∧ IsRgVertexCut G g F ∧ F.ncard = m)
    (hmin : ∀ F : Set V, F.Finite → IsRgVertexCut G g F → m ≤ F.ncard) :
    rgVertexConnectivity G g = m := by
  refine rgVertexConnectivity_eq_of_isLeast ⟨hex, ?_⟩
  rintro _ ⟨F, hfin, hcut, rfl⟩
  exact hmin F hfin hcut

/-! ### Preparata–Metze–Chien (`PMC`) diagnosis model -/

/-- A syndrome in the `PMC` diagnosis model assigns a Boolean test outcome (`false` for pass,
`true` for fail) to each directed edge (`Dart`) of `G`. -/
abbrev PMCSyndrome {V : Type*} (G : SimpleGraph V) : Type _ :=
  G.Dart → Bool

/-- Under the `PMC` model, a fault set `F` is consistent with a syndrome `σ` if every fault-free
tester `d.fst ∉ F` reports `true` precisely when the tested neighbor `d.snd` lies in `F` (faulty
testers `d.fst ∈ F` are unconstrained). -/
def IsConsistentPMC {V : Type*} (G : SimpleGraph V) (F : Set V) (σ : PMCSyndrome G) : Prop :=
  ∀ d : G.Dart, d.fst ∉ F → (σ d = true ↔ d.snd ∈ F)

theorem isConsistentPMC_def {V : Type*} (G : SimpleGraph V) (F : Set V) (σ : PMCSyndrome G) :
    IsConsistentPMC G F σ = ∀ d : G.Dart, d.fst ∉ F → (σ d = true ↔ d.snd ∈ F) := by
  rfl

@[grind =]
theorem isConsistentPMC_iff {V : Type*} {G : SimpleGraph V} {F : Set V} {σ : PMCSyndrome G} :
    IsConsistentPMC G F σ ↔ ∀ d : G.Dart, d.fst ∉ F → (σ d = true ↔ d.snd ∈ F) :=
  Iff.rfl

@[simp]
theorem isConsistentPMC_univ {V : Type*} (G : SimpleGraph V) (σ : PMCSyndrome G) :
    IsConsistentPMC G Set.univ σ :=
  fun _ hd ↦ (hd (Set.mem_univ _)).elim

/-- The set `σ(F)` of all `PMC` syndromes consistent with a fault set `F`. -/
def consistentSyndromesPMC {V : Type*} (G : SimpleGraph V) (F : Set V) : Set (PMCSyndrome G) :=
  {σ | IsConsistentPMC G F σ}

theorem consistentSyndromesPMC_def {V : Type*} (G : SimpleGraph V) (F : Set V) :
    consistentSyndromesPMC G F = {σ | IsConsistentPMC G F σ} := by
  rfl

@[simp, grind =]
theorem mem_consistentSyndromesPMC_iff {V : Type*} {G : SimpleGraph V} {F : Set V}
    {σ : PMCSyndrome G} :
    σ ∈ consistentSyndromesPMC G F ↔ IsConsistentPMC G F σ :=
  Iff.rfl

/-- Every fault set `F` admits at least one consistent `PMC` syndrome. -/
theorem consistentSyndromesPMC_nonempty {V : Type*} (G : SimpleGraph V) (F : Set V) :
    (consistentSyndromesPMC G F).Nonempty := by
  classical
  exact ⟨fun d ↦ decide (d.snd ∈ F), fun _ _ ↦ by simp⟩

/-- Two fault sets `F₁` and `F₂` are indistinguishable under the `PMC` model if they share at
least one consistent syndrome. -/
def IsIndistinguishablePMC {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) : Prop :=
  (consistentSyndromesPMC G F₁ ∩ consistentSyndromesPMC G F₂).Nonempty

theorem isIndistinguishablePMC_def {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) :
    IsIndistinguishablePMC G F₁ F₂ =
      (consistentSyndromesPMC G F₁ ∩ consistentSyndromesPMC G F₂).Nonempty := by
  rfl

theorem IsIndistinguishablePMC.refl {V : Type*} (G : SimpleGraph V) (F : Set V) :
    IsIndistinguishablePMC G F F := by
  rw [isIndistinguishablePMC_def, Set.inter_self]
  exact consistentSyndromesPMC_nonempty G F

theorem IsIndistinguishablePMC.symm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsIndistinguishablePMC G F₁ F₂) : IsIndistinguishablePMC G F₂ F₁ := by
  rw [isIndistinguishablePMC_def, Set.inter_comm]
  exact h

theorem isIndistinguishablePMC_comm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsIndistinguishablePMC G F₁ F₂ ↔ IsIndistinguishablePMC G F₂ F₁ :=
  ⟨IsIndistinguishablePMC.symm, IsIndistinguishablePMC.symm⟩

/-- Two fault sets `F₁` and `F₂` are distinguishable under the `PMC` model if no syndrome is
simultaneously consistent with both `F₁` and `F₂`. -/
def IsDistinguishablePMC {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) : Prop :=
  consistentSyndromesPMC G F₁ ∩ consistentSyndromesPMC G F₂ = ∅

theorem isDistinguishablePMC_def {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) :
    IsDistinguishablePMC G F₁ F₂ =
      (consistentSyndromesPMC G F₁ ∩ consistentSyndromesPMC G F₂ = ∅) := by
  rfl

theorem isDistinguishablePMC_iff_not_isIndistinguishablePMC {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} :
    IsDistinguishablePMC G F₁ F₂ ↔ ¬ IsIndistinguishablePMC G F₁ F₂ := by
  rw [isDistinguishablePMC_def, isIndistinguishablePMC_def, Set.not_nonempty_iff_eq_empty]

theorem not_isDistinguishablePMC_iff_isIndistinguishablePMC {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} :
    ¬ IsDistinguishablePMC G F₁ F₂ ↔ IsIndistinguishablePMC G F₁ F₂ :=
  isDistinguishablePMC_iff_not_isIndistinguishablePMC.not_left

theorem IsDistinguishablePMC.symm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsDistinguishablePMC G F₁ F₂) : IsDistinguishablePMC G F₂ F₁ := by
  rw [isDistinguishablePMC_def, Set.inter_comm]
  exact h

theorem isDistinguishablePMC_comm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsDistinguishablePMC G F₁ F₂ ↔ IsDistinguishablePMC G F₂ F₁ :=
  ⟨IsDistinguishablePMC.symm, IsDistinguishablePMC.symm⟩

theorem IsDistinguishablePMC.ne {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsDistinguishablePMC G F₁ F₂) : F₁ ≠ F₂ := by
  rintro rfl
  exact isDistinguishablePMC_iff_not_isIndistinguishablePMC.mp h (.refl G F₁)

@[simp]
theorem not_isDistinguishablePMC_self {V : Type*} (G : SimpleGraph V) (F : Set V) :
    ¬ IsDistinguishablePMC G F F :=
  fun h ↦ h.ne rfl

/-- Edge-cut characterization of `PMC` distinguishability: two vertex subsets `F₁` and `F₂` are
`PMC`-distinguishable if and only if there is an edge of `G` between a mutually fault-free vertex
`u ∈ (F₁ ∪ F₂)ᶜ` and a vertex `v ∈ symmDiff F₁ F₂`. -/
theorem isDistinguishablePMC_iff {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsDistinguishablePMC G F₁ F₂ ↔
      ∃ u ∈ (F₁ ∪ F₂)ᶜ, ∃ v ∈ symmDiff F₁ F₂, G.Adj u v := by
  constructor
  · intro hdist
    by_contra hno
    push Not at hno
    classical
    let σ : PMCSyndrome G :=
      fun d ↦ if d.fst ∉ F₁ then decide (d.snd ∈ F₁) else decide (d.snd ∈ F₂)
    have hσ₁ : σ ∈ consistentSyndromesPMC G F₁ := by
      intro d hd₁
      simp [σ, hd₁]
    have hσ₂ : σ ∈ consistentSyndromesPMC G F₂ := by
      intro d hd₂
      by_cases hd₁ : d.fst ∉ F₁
      · have hfst : d.fst ∈ (F₁ ∪ F₂)ᶜ := by
          simp [hd₁, hd₂]
        have hsnd : d.snd ∈ F₁ ↔ d.snd ∈ F₂ := by
          by_contra hiff
          have hmem : d.snd ∈ symmDiff F₁ F₂ := by
            rw [Set.mem_symmDiff]
            tauto
          exact hno d.fst hfst d.snd hmem d.adj
        simp [σ, hd₁, hsnd]
      · simp [σ, hd₁]
    exact Set.eq_empty_iff_forall_notMem.mp hdist σ ⟨hσ₁, hσ₂⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [isDistinguishablePMC_def, Set.eq_empty_iff_forall_notMem]
    rintro σ ⟨hσ₁, hσ₂⟩
    have hu₁ : u ∉ F₁ := fun h ↦ hu (Set.mem_union_left F₂ h)
    have hu₂ : u ∉ F₂ := fun h ↦ hu (Set.mem_union_right F₁ h)
    let d : G.Dart := ⟨(u, v), huv⟩
    have hviff : v ∈ F₁ ↔ v ∈ F₂ := (hσ₁ d hu₁).symm.trans (hσ₂ d hu₂)
    rw [Set.mem_symmDiff] at hv
    tauto

/-- Two vertex subsets `F₁` and `F₂` are `PMC`-indistinguishable if and only if no edge of `G`
joins `(F₁ ∪ F₂)ᶜ` to `symmDiff F₁ F₂`. -/
theorem isIndistinguishablePMC_iff {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsIndistinguishablePMC G F₁ F₂ ↔
      ∀ u ∈ (F₁ ∪ F₂)ᶜ, ∀ v ∈ symmDiff F₁ F₂, ¬ G.Adj u v := by
  rw [← not_isDistinguishablePMC_iff_isIndistinguishablePMC, isDistinguishablePMC_iff]
  push Not
  rfl

/-- A graph `G` is `g`-good-neighbor `t`-diagnosable under the `PMC` model if every pair of
distinct finite `g`-good-neighbor faulty subsets of cardinality at most `t` is
`PMC`-distinguishable. -/
def IsGoodNeighborDiagnosablePMC {V : Type*} (G : SimpleGraph V) (g t : ℕ) : Prop :=
  ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ → F₁.Finite → F₂.Finite →
    IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
    F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishablePMC G F₁ F₂

theorem isGoodNeighborDiagnosablePMC_def {V : Type*} (G : SimpleGraph V) (g t : ℕ) :
    IsGoodNeighborDiagnosablePMC G g t =
      ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ → F₁.Finite → F₂.Finite →
        IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
        F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishablePMC G F₁ F₂ := by
  rfl

@[grind =]
theorem isGoodNeighborDiagnosablePMC_iff {V : Type*} {G : SimpleGraph V} {g t : ℕ} :
    IsGoodNeighborDiagnosablePMC G g t ↔
      ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ → F₁.Finite → F₂.Finite →
        IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
        F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishablePMC G F₁ F₂ :=
  Iff.rfl

/-- On a finite vertex type, `F₁.Finite` and `F₂.Finite` hold automatically in
`IsGoodNeighborDiagnosablePMC`. -/
theorem isGoodNeighborDiagnosablePMC_iff_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    {g t : ℕ} :
    IsGoodNeighborDiagnosablePMC G g t ↔
      ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ →
        IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
        F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishablePMC G F₁ F₂ :=
  ⟨fun h _ _ hne hg₁ hg₂ hc₁ hc₂ ↦ h hne (Set.toFinite _) (Set.toFinite _) hg₁ hg₂ hc₁ hc₂,
    fun h _ _ hne _ _ hg₁ hg₂ hc₁ hc₂ ↦ h hne hg₁ hg₂ hc₁ hc₂⟩

@[simp]
theorem isGoodNeighborDiagnosablePMC_zero {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    IsGoodNeighborDiagnosablePMC G g 0 := by
  intro F₁ F₂ hne hfin₁ hfin₂ _ _ hc₁ hc₂
  have h₁ : F₁ = ∅ := (Set.ncard_eq_zero hfin₁).mp (Nat.eq_zero_of_le_zero hc₁)
  have h₂ : F₂ = ∅ := (Set.ncard_eq_zero hfin₂).mp (Nat.eq_zero_of_le_zero hc₂)
  exact (hne (h₁.trans h₂.symm)).elim

theorem IsGoodNeighborDiagnosablePMC.anti {V : Type*} {G : SimpleGraph V} {g t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : IsGoodNeighborDiagnosablePMC G g t₂) :
    IsGoodNeighborDiagnosablePMC G g t₁ :=
  fun _ _ hne hfin₁ hfin₂ hg₁ hg₂ hc₁ hc₂ ↦
    h hne hfin₁ hfin₂ hg₁ hg₂ (hc₁.trans ht) (hc₂.trans ht)

theorem not_isGoodNeighborDiagnosablePMC_of_indistinguishable {V : Type*} {G : SimpleGraph V}
    {g t : ℕ} {F₁ F₂ : Set V} (hne : F₁ ≠ F₂) (hfin₁ : F₁.Finite) (hfin₂ : F₂.Finite)
    (hg₁ : IsGoodNeighborFaultSet G g F₁) (hg₂ : IsGoodNeighborFaultSet G g F₂)
    (hc₁ : F₁.ncard ≤ t) (hc₂ : F₂.ncard ≤ t) (hind : IsIndistinguishablePMC G F₁ F₂) :
    ¬ IsGoodNeighborDiagnosablePMC G g t :=
  fun hdiag ↦ isDistinguishablePMC_iff_not_isIndistinguishablePMC.mp
    (hdiag hne hfin₁ hfin₂ hg₁ hg₂ hc₁ hc₂) hind

/-- The `g`-good-neighbor diagnosability `t_g(G)` of a graph `G` under the `PMC` model, defined as
the supremum of all `t : ℕ` such that `G` is `g`-good-neighbor `t`-diagnosable. -/
noncomputable def goodNeighborDiagnosabilityPMC {V : Type*} (G : SimpleGraph V) (g : ℕ) : ℕ :=
  sSup {t : ℕ | IsGoodNeighborDiagnosablePMC G g t}

theorem goodNeighborDiagnosabilityPMC_def {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    goodNeighborDiagnosabilityPMC G g = sSup {t : ℕ | IsGoodNeighborDiagnosablePMC G g t} := by
  rfl

theorem mem_upperBounds_isGoodNeighborDiagnosablePMC_of_not {V : Type*} {G : SimpleGraph V}
    {g b : ℕ} (hnot : ¬ IsGoodNeighborDiagnosablePMC G g (b + 1)) :
    b ∈ upperBounds {t : ℕ | IsGoodNeighborDiagnosablePMC G g t} :=
  mem_upperBounds_of_anti (fun _ _ ↦ IsGoodNeighborDiagnosablePMC.anti) hnot

theorem bddAbove_isGoodNeighborDiagnosablePMC_of_not {V : Type*} {G : SimpleGraph V} {g b : ℕ}
    (hnot : ¬ IsGoodNeighborDiagnosablePMC G g (b + 1)) :
    BddAbove {t : ℕ | IsGoodNeighborDiagnosablePMC G g t} :=
  bddAbove_of_anti (fun _ _ ↦ IsGoodNeighborDiagnosablePMC.anti) hnot

theorem goodNeighborDiagnosabilityPMC_le_of_not {V : Type*} {G : SimpleGraph V} {g b : ℕ}
    (hnot : ¬ IsGoodNeighborDiagnosablePMC G g (b + 1)) :
    goodNeighborDiagnosabilityPMC G g ≤ b :=
  sSup_le_of_zero_of_anti (isGoodNeighborDiagnosablePMC_zero G g)
    (fun _ _ ↦ IsGoodNeighborDiagnosablePMC.anti) hnot

theorem le_goodNeighborDiagnosabilityPMC_of_not {V : Type*} {G : SimpleGraph V} {g b B : ℕ}
    (hb : IsGoodNeighborDiagnosablePMC G g b)
    (hnot : ¬ IsGoodNeighborDiagnosablePMC G g (B + 1)) :
    b ≤ goodNeighborDiagnosabilityPMC G g :=
  le_csSup (bddAbove_isGoodNeighborDiagnosablePMC_of_not hnot) hb

theorem isGreatest_isGoodNeighborDiagnosablePMC {V : Type*} {G : SimpleGraph V} {g b : ℕ}
    (hb : IsGoodNeighborDiagnosablePMC G g b)
    (hnot : ¬ IsGoodNeighborDiagnosablePMC G g (b + 1)) :
    IsGreatest {t : ℕ | IsGoodNeighborDiagnosablePMC G g t} b ∧
      goodNeighborDiagnosabilityPMC G g = b :=
  isGreatest_and_sSup_eq_of_anti (fun _ _ ↦ IsGoodNeighborDiagnosablePMC.anti) hb hnot

/-! ### Maeng–Malek (`MM*`) comparison diagnosis model -/

/-- A valid comparison query in the `MM*` diagnosis model on a simple graph `G`, consisting of a
comparator vertex `q.1.1` together with an unordered pair `q.1.2` of two distinct neighbors of
`q.1.1` in `G`. -/
@[expose]
def MMStarQuery {V : Type*} (G : SimpleGraph V) : Type _ :=
  {q : V × Sym2 V // ¬ q.2.IsDiag ∧ ∀ x ∈ q.2, G.Adj q.1 x}

/-- Constructs an `MMStarQuery` from a comparator `w` and two distinct neighbors `u` and `v` of
`w`. -/
@[expose]
def MMStarQuery.mkOfAdj {V : Type*} {G : SimpleGraph V} {w u v : V} (huv : u ≠ v)
    (hu : G.Adj w u) (hv : G.Adj w v) : MMStarQuery G :=
  ⟨(w, s(u, v)), mt Sym2.mk_isDiag_iff.mp huv, by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hv⟩

/-- A syndrome in the `MM*` diagnosis model assigns a Boolean comparison result (`false` for
match, `true` for mismatch) to each valid two-neighbor comparison query in `G`. -/
abbrev MMStarSyndrome {V : Type*} (G : SimpleGraph V) : Type _ :=
  MMStarQuery G → Bool

/-- Under the `MM*` model, a fault set `F` is consistent with a syndrome `σ` if every fault-free
comparator `w = q.1.1 ∉ F` outputs `true` (mismatch) if and only if at least one of its two
compared neighbors belongs to `F` (faulty comparators `w ∈ F` are unconstrained). -/
def IsConsistentMM {V : Type*} (G : SimpleGraph V) (F : Set V) (σ : MMStarSyndrome G) : Prop :=
  ∀ q : MMStarQuery G, q.1.1 ∉ F → (σ q = true ↔ ∃ x ∈ q.1.2, x ∈ F)

theorem isConsistentMM_def {V : Type*} (G : SimpleGraph V) (F : Set V) (σ : MMStarSyndrome G) :
    IsConsistentMM G F σ = ∀ q : MMStarQuery G, q.1.1 ∉ F → (σ q = true ↔ ∃ x ∈ q.1.2, x ∈ F) := by
  rfl

@[grind =]
theorem isConsistentMM_iff {V : Type*} {G : SimpleGraph V} {F : Set V} {σ : MMStarSyndrome G} :
    IsConsistentMM G F σ ↔ ∀ q : MMStarQuery G, q.1.1 ∉ F → (σ q = true ↔ ∃ x ∈ q.1.2, x ∈ F) :=
  Iff.rfl

@[simp]
theorem isConsistentMM_univ {V : Type*} (G : SimpleGraph V) (σ : MMStarSyndrome G) :
    IsConsistentMM G Set.univ σ :=
  fun _ hq ↦ (hq (Set.mem_univ _)).elim

/-- The set `σ(F)` of all `MM*` syndromes consistent with a fault set `F`. -/
def consistentSyndromesMM {V : Type*} (G : SimpleGraph V) (F : Set V) : Set (MMStarSyndrome G) :=
  {σ | IsConsistentMM G F σ}

theorem consistentSyndromesMM_def {V : Type*} (G : SimpleGraph V) (F : Set V) :
    consistentSyndromesMM G F = {σ | IsConsistentMM G F σ} := by
  rfl

@[simp, grind =]
theorem mem_consistentSyndromesMM_iff {V : Type*} {G : SimpleGraph V} {F : Set V}
    {σ : MMStarSyndrome G} :
    σ ∈ consistentSyndromesMM G F ↔ IsConsistentMM G F σ :=
  Iff.rfl

/-- Every fault set `F` admits at least one consistent `MM*` syndrome. -/
theorem consistentSyndromesMM_nonempty {V : Type*} (G : SimpleGraph V) (F : Set V) :
    (consistentSyndromesMM G F).Nonempty := by
  classical
  exact ⟨fun q ↦ decide (∃ x ∈ q.1.2, x ∈ F), fun _ _ ↦ by simp⟩

/-- Two fault sets `F₁` and `F₂` are indistinguishable under the `MM*` model if they share at
least one consistent comparison syndrome. -/
def IsIndistinguishableMM {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) : Prop :=
  (consistentSyndromesMM G F₁ ∩ consistentSyndromesMM G F₂).Nonempty

theorem isIndistinguishableMM_def {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) :
    IsIndistinguishableMM G F₁ F₂ =
      (consistentSyndromesMM G F₁ ∩ consistentSyndromesMM G F₂).Nonempty := by
  rfl

theorem IsIndistinguishableMM.refl {V : Type*} (G : SimpleGraph V) (F : Set V) :
    IsIndistinguishableMM G F F := by
  rw [isIndistinguishableMM_def, Set.inter_self]
  exact consistentSyndromesMM_nonempty G F

theorem IsIndistinguishableMM.symm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsIndistinguishableMM G F₁ F₂) : IsIndistinguishableMM G F₂ F₁ := by
  rw [isIndistinguishableMM_def, Set.inter_comm]
  exact h

theorem isIndistinguishableMM_comm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsIndistinguishableMM G F₁ F₂ ↔ IsIndistinguishableMM G F₂ F₁ :=
  ⟨IsIndistinguishableMM.symm, IsIndistinguishableMM.symm⟩

/-- Two fault sets `F₁` and `F₂` are distinguishable under the `MM*` model if no comparison
syndrome is simultaneously consistent with both `F₁` and `F₂`. -/
def IsDistinguishableMM {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) : Prop :=
  consistentSyndromesMM G F₁ ∩ consistentSyndromesMM G F₂ = ∅

theorem isDistinguishableMM_def {V : Type*} (G : SimpleGraph V) (F₁ F₂ : Set V) :
    IsDistinguishableMM G F₁ F₂ =
      (consistentSyndromesMM G F₁ ∩ consistentSyndromesMM G F₂ = ∅) := by
  rfl

theorem isDistinguishableMM_iff_not_isIndistinguishableMM {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} :
    IsDistinguishableMM G F₁ F₂ ↔ ¬ IsIndistinguishableMM G F₁ F₂ := by
  rw [isDistinguishableMM_def, isIndistinguishableMM_def, Set.not_nonempty_iff_eq_empty]

theorem not_isDistinguishableMM_iff_isIndistinguishableMM {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} :
    ¬ IsDistinguishableMM G F₁ F₂ ↔ IsIndistinguishableMM G F₁ F₂ :=
  isDistinguishableMM_iff_not_isIndistinguishableMM.not_left

theorem IsDistinguishableMM.symm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsDistinguishableMM G F₁ F₂) : IsDistinguishableMM G F₂ F₁ := by
  rw [isDistinguishableMM_def, Set.inter_comm]
  exact h

theorem isDistinguishableMM_comm {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsDistinguishableMM G F₁ F₂ ↔ IsDistinguishableMM G F₂ F₁ :=
  ⟨IsDistinguishableMM.symm, IsDistinguishableMM.symm⟩

theorem IsDistinguishableMM.ne {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsDistinguishableMM G F₁ F₂) : F₁ ≠ F₂ := by
  rintro rfl
  exact isDistinguishableMM_iff_not_isIndistinguishableMM.mp h (.refl G F₁)

@[simp]
theorem not_isDistinguishableMM_self {V : Type*} (G : SimpleGraph V) (F : Set V) :
    ¬ IsDistinguishableMM G F F :=
  fun h ↦ h.ne rfl

private lemma isDistinguishableMM_iff_exists_query {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} :
    IsDistinguishableMM G F₁ F₂ ↔
      ∃ q : MMStarQuery G, q.1.1 ∉ F₁ ∪ F₂ ∧
        ((∃ x ∈ q.1.2, x ∈ F₁) ↔ ¬ ∃ x ∈ q.1.2, x ∈ F₂) := by
  constructor
  · intro hdist
    by_contra hno
    classical
    let σ : MMStarSyndrome G :=
      fun q ↦ if q.1.1 ∉ F₁ then decide (∃ x ∈ q.1.2, x ∈ F₁) else decide (∃ x ∈ q.1.2, x ∈ F₂)
    have hσ₁ : σ ∈ consistentSyndromesMM G F₁ := by
      intro q hq₁
      simp [σ, hq₁]
    have hσ₂ : σ ∈ consistentSyndromesMM G F₂ := by
      intro q hq₂
      by_cases hq₁ : q.1.1 ∉ F₁
      · have hqfree : q.1.1 ∉ F₁ ∪ F₂ := by
          simp [hq₁, hq₂]
        have hsame : (∃ x ∈ q.1.2, x ∈ F₁) ↔ ∃ x ∈ q.1.2, x ∈ F₂ := by
          by_contra hdiff
          have hnotiff : (∃ x ∈ q.1.2, x ∈ F₁) ↔ ¬ ∃ x ∈ q.1.2, x ∈ F₂ := by
            by_cases h₁ : ∃ x ∈ q.1.2, x ∈ F₁ <;> by_cases h₂ : ∃ x ∈ q.1.2, x ∈ F₂ <;>
              simp_all
          exact hno ⟨q, hqfree, hnotiff⟩
        simp [σ, hq₁, hsame]
      · simp [σ, hq₁]
    exact Set.eq_empty_iff_forall_notMem.mp hdist σ ⟨hσ₁, hσ₂⟩
  · rintro ⟨q, hqfree, hqdiff⟩
    rw [isDistinguishableMM_def, Set.eq_empty_iff_forall_notMem]
    rintro σ ⟨hσ₁, hσ₂⟩
    have hq₁ : q.1.1 ∉ F₁ := fun h ↦ hqfree (Set.mem_union_left F₂ h)
    have hq₂ : q.1.1 ∉ F₂ := fun h ↦ hqfree (Set.mem_union_right F₁ h)
    have hsame : (∃ x ∈ q.1.2, x ∈ F₁) ↔ ∃ x ∈ q.1.2, x ∈ F₂ :=
      (hσ₁ q hq₁).symm.trans (hσ₂ q hq₂)
    exact iff_not_self (hsame.symm.trans hqdiff)

/-- Three-condition combinatorial characterization of `MM*` distinguishability: two vertex subsets
`F₁` and `F₂` are `MM*`-distinguishable if and only if a fault-free vertex `w ∈ (F₁ ∪ F₂)ᶜ` is
adjacent either to a fault-free vertex `u ∈ (F₁ ∪ F₂)ᶜ` and a vertex `v ∈ symmDiff F₁ F₂`, or to
two distinct vertices in `F₁ \ F₂`, or to two distinct vertices in `F₂ \ F₁`. -/
theorem isDistinguishableMM_iff {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V} :
    IsDistinguishableMM G F₁ F₂ ↔
      (∃ u ∈ (F₁ ∪ F₂)ᶜ, ∃ w ∈ (F₁ ∪ F₂)ᶜ, ∃ v ∈ symmDiff F₁ F₂, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u ∈ F₁ \ F₂, ∃ v ∈ F₁ \ F₂, u ≠ v ∧ ∃ w ∈ (F₁ ∪ F₂)ᶜ, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u ∈ F₂ \ F₁, ∃ v ∈ F₂ \ F₁, u ≠ v ∧ ∃ w ∈ (F₁ ∪ F₂)ᶜ, G.Adj u w ∧ G.Adj v w) := by
  rw [isDistinguishableMM_iff_exists_query]
  constructor
  · rintro ⟨⟨⟨w, p⟩, hdiag, hadj⟩, hwfree, hdiff⟩
    obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨p, rfl⟩
    have hab : a ≠ b := mt Sym2.mk_isDiag_iff.mpr hdiag
    have haw : G.Adj a w := (hadj a (Sym2.mem_mk_left a b)).symm
    have hbw : G.Adj b w := (hadj b (Sym2.mem_mk_right a b)).symm
    have hw : w ∈ (F₁ ∪ F₂)ᶜ := hwfree
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left] at hdiff
    by_cases h₁ : a ∈ F₁ ∨ b ∈ F₁
    · have h₂ : ¬ (a ∈ F₂ ∨ b ∈ F₂) := hdiff.mp h₁
      have ha₂ : a ∉ F₂ := fun h ↦ h₂ (Or.inl h)
      have hb₂ : b ∉ F₂ := fun h ↦ h₂ (Or.inr h)
      by_cases ha₁ : a ∈ F₁
      · by_cases hb₁ : b ∈ F₁
        · exact Or.inr (Or.inl ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, hab, w, hw, haw, hbw⟩)
        · have hb_compl : b ∈ (F₁ ∪ F₂)ᶜ := by simp [hb₁, hb₂]
          have ha_sd : a ∈ symmDiff F₁ F₂ := Set.mem_symmDiff.mpr (Or.inl ⟨ha₁, ha₂⟩)
          exact Or.inl ⟨b, hb_compl, w, hw, a, ha_sd, hbw, haw⟩
      · have hb₁ : b ∈ F₁ := h₁.resolve_left ha₁
        have ha_compl : a ∈ (F₁ ∪ F₂)ᶜ := by simp [ha₁, ha₂]
        have hb_sd : b ∈ symmDiff F₁ F₂ := Set.mem_symmDiff.mpr (Or.inl ⟨hb₁, hb₂⟩)
        exact Or.inl ⟨a, ha_compl, w, hw, b, hb_sd, haw, hbw⟩
    · have h₂ : a ∈ F₂ ∨ b ∈ F₂ := by tauto
      have ha₁ : a ∉ F₁ := fun h ↦ h₁ (Or.inl h)
      have hb₁ : b ∉ F₁ := fun h ↦ h₁ (Or.inr h)
      by_cases ha₂ : a ∈ F₂
      · by_cases hb₂ : b ∈ F₂
        · exact Or.inr (Or.inr ⟨a, ⟨ha₂, ha₁⟩, b, ⟨hb₂, hb₁⟩, hab, w, hw, haw, hbw⟩)
        · have hb_compl : b ∈ (F₁ ∪ F₂)ᶜ := by simp [hb₁, hb₂]
          have ha_sd : a ∈ symmDiff F₁ F₂ := Set.mem_symmDiff.mpr (Or.inr ⟨ha₂, ha₁⟩)
          exact Or.inl ⟨b, hb_compl, w, hw, a, ha_sd, hbw, haw⟩
      · have hb₂ : b ∈ F₂ := h₂.resolve_left ha₂
        have ha_compl : a ∈ (F₁ ∪ F₂)ᶜ := by simp [ha₁, ha₂]
        have hb_sd : b ∈ symmDiff F₁ F₂ := Set.mem_symmDiff.mpr (Or.inr ⟨hb₂, hb₁⟩)
        exact Or.inl ⟨a, ha_compl, w, hw, b, hb_sd, haw, hbw⟩
  · rintro (⟨u, hu, w, hw, v, hv, huw, hvw⟩ |
      ⟨u, hu, v, hv, huv, w, hw, huw, hvw⟩ |
      ⟨u, hu, v, hv, huv, w, hw, huw, hvw⟩)
    · have huv : u ≠ v := by
        rintro rfl
        exact hu (Set.symmDiff_subset_union hv)
      refine ⟨MMStarQuery.mkOfAdj huv huw.symm hvw.symm, hw, ?_⟩
      change (∃ x ∈ s(u, v), x ∈ F₁) ↔ ¬ ∃ x ∈ s(u, v), x ∈ F₂
      simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
      have hu₁ : u ∉ F₁ := fun h ↦ hu (Set.mem_union_left F₂ h)
      have hu₂ : u ∉ F₂ := fun h ↦ hu (Set.mem_union_right F₁ h)
      rw [Set.mem_symmDiff] at hv
      tauto
    · refine ⟨MMStarQuery.mkOfAdj huv huw.symm hvw.symm, hw, ?_⟩
      change (∃ x ∈ s(u, v), x ∈ F₁) ↔ ¬ ∃ x ∈ s(u, v), x ∈ F₂
      simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
      rcases hu with ⟨hu₁, hu₂⟩
      rcases hv with ⟨_, hv₂⟩
      tauto
    · refine ⟨MMStarQuery.mkOfAdj huv huw.symm hvw.symm, hw, ?_⟩
      change (∃ x ∈ s(u, v), x ∈ F₁) ↔ ¬ ∃ x ∈ s(u, v), x ∈ F₂
      simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
      rcases hu with ⟨hu₂, hu₁⟩
      rcases hv with ⟨_, hv₁⟩
      tauto

theorem IsDistinguishableMM.of_adj_compl_symmDiff {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    {u w v : V} (hu : u ∈ (F₁ ∪ F₂)ᶜ) (hw : w ∈ (F₁ ∪ F₂)ᶜ) (hv : v ∈ symmDiff F₁ F₂)
    (huw : G.Adj u w) (hvw : G.Adj v w) :
    IsDistinguishableMM G F₁ F₂ :=
  isDistinguishableMM_iff.mpr (Or.inl ⟨u, hu, w, hw, v, hv, huw, hvw⟩)

theorem IsDistinguishableMM.of_two_sdiff_left {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    {u v w : V} (hu : u ∈ F₁ \ F₂) (hv : v ∈ F₁ \ F₂) (huv : u ≠ v) (hw : w ∈ (F₁ ∪ F₂)ᶜ)
    (huw : G.Adj u w) (hvw : G.Adj v w) :
    IsDistinguishableMM G F₁ F₂ :=
  isDistinguishableMM_iff.mpr (Or.inr (Or.inl ⟨u, hu, v, hv, huv, w, hw, huw, hvw⟩))

theorem IsDistinguishableMM.of_two_sdiff_right {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    {u v w : V} (hu : u ∈ F₂ \ F₁) (hv : v ∈ F₂ \ F₁) (huv : u ≠ v) (hw : w ∈ (F₁ ∪ F₂)ᶜ)
    (huw : G.Adj u w) (hvw : G.Adj v w) :
    IsDistinguishableMM G F₁ F₂ :=
  isDistinguishableMM_iff.mpr (Or.inr (Or.inr ⟨u, hu, v, hv, huv, w, hw, huw, hvw⟩))

/-- If a fault-free vertex `w ∈ (F₁ ∪ F₂)ᶜ` has at least two neighbors in `F₁ \ F₂`, then `F₁` and
`F₂` are `MM*`-distinguishable. -/
theorem isDistinguishableMM_of_two_le_ncard_sdiff_left {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} {w : V} (hw : w ∈ (F₁ ∪ F₂)ᶜ)
    (hcard : 2 ≤ (G.neighborSet w ∩ (F₁ \ F₂)).ncard) :
    IsDistinguishableMM G F₁ F₂ := by
  obtain ⟨⟨u, ⟨huw, hu⟩, v, ⟨hvw, hv⟩, huv⟩, -⟩ :=
    Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard
  exact IsDistinguishableMM.of_two_sdiff_left hu hv huv hw huw.symm hvw.symm

/-- If a fault-free vertex `w ∈ (F₁ ∪ F₂)ᶜ` has at least two neighbors in `F₂ \ F₁`, then `F₁` and
`F₂` are `MM*`-distinguishable. -/
theorem isDistinguishableMM_of_two_le_ncard_sdiff_right {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} {w : V} (hw : w ∈ (F₁ ∪ F₂)ᶜ)
    (hcard : 2 ≤ (G.neighborSet w ∩ (F₂ \ F₁)).ncard) :
    IsDistinguishableMM G F₁ F₂ := by
  exact (isDistinguishableMM_of_two_le_ncard_sdiff_left
    (Set.union_comm F₁ F₂ ▸ hw) hcard).symm

/-- Any pair of vertex subsets distinguishable under the `MM*` model is also distinguishable under
the `PMC` model. -/
theorem IsDistinguishableMM.isDistinguishablePMC {V : Type*} {G : SimpleGraph V} {F₁ F₂ : Set V}
    (h : IsDistinguishableMM G F₁ F₂) : IsDistinguishablePMC G F₁ F₂ := by
  rw [isDistinguishablePMC_iff]
  rcases isDistinguishableMM_iff.mp h with
    ⟨_, _, w, hw, v, hv, _, hvw⟩ |
    ⟨u, hu, _, _, _, w, hw, huw, _⟩ |
    ⟨u, hu, _, _, _, w, hw, huw, _⟩
  · exact ⟨w, hw, v, hv, hvw.symm⟩
  · exact ⟨w, hw, u, Set.mem_symmDiff.mpr (Or.inl hu), huw.symm⟩
  · exact ⟨w, hw, u, Set.mem_symmDiff.mpr (Or.inr hu), huw.symm⟩

/-- Any pair of vertex subsets indistinguishable under the `PMC` model is also indistinguishable
under the `MM*` model. -/
theorem IsIndistinguishablePMC.isIndistinguishableMM {V : Type*} {G : SimpleGraph V}
    {F₁ F₂ : Set V} (h : IsIndistinguishablePMC G F₁ F₂) : IsIndistinguishableMM G F₁ F₂ := by
  rw [← not_isDistinguishableMM_iff_isIndistinguishableMM]
  rw [← not_isDistinguishablePMC_iff_isIndistinguishablePMC] at h
  exact mt IsDistinguishableMM.isDistinguishablePMC h

/-- A graph `G` is `g`-good-neighbor `t`-diagnosable under the `MM*` model if every pair of
distinct finite `g`-good-neighbor faulty subsets of cardinality at most `t` is
`MM*`-distinguishable. -/
def IsGoodNeighborDiagnosableMM {V : Type*} (G : SimpleGraph V) (g t : ℕ) : Prop :=
  ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ → F₁.Finite → F₂.Finite →
    IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
    F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishableMM G F₁ F₂

theorem isGoodNeighborDiagnosableMM_def {V : Type*} (G : SimpleGraph V) (g t : ℕ) :
    IsGoodNeighborDiagnosableMM G g t =
      ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ → F₁.Finite → F₂.Finite →
        IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
        F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishableMM G F₁ F₂ := by
  rfl

@[grind =]
theorem isGoodNeighborDiagnosableMM_iff {V : Type*} {G : SimpleGraph V} {g t : ℕ} :
    IsGoodNeighborDiagnosableMM G g t ↔
      ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ → F₁.Finite → F₂.Finite →
        IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
        F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishableMM G F₁ F₂ :=
  Iff.rfl

/-- On a finite vertex type, `F₁.Finite` and `F₂.Finite` hold automatically in
`IsGoodNeighborDiagnosableMM`. -/
theorem isGoodNeighborDiagnosableMM_iff_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    {g t : ℕ} :
    IsGoodNeighborDiagnosableMM G g t ↔
      ∀ ⦃F₁ F₂ : Set V⦄, F₁ ≠ F₂ →
        IsGoodNeighborFaultSet G g F₁ → IsGoodNeighborFaultSet G g F₂ →
        F₁.ncard ≤ t → F₂.ncard ≤ t → IsDistinguishableMM G F₁ F₂ :=
  ⟨fun h _ _ hne hg₁ hg₂ hc₁ hc₂ ↦ h hne (Set.toFinite _) (Set.toFinite _) hg₁ hg₂ hc₁ hc₂,
    fun h _ _ hne _ _ hg₁ hg₂ hc₁ hc₂ ↦ h hne hg₁ hg₂ hc₁ hc₂⟩

@[simp]
theorem isGoodNeighborDiagnosableMM_zero {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    IsGoodNeighborDiagnosableMM G g 0 := by
  intro F₁ F₂ hne hfin₁ hfin₂ _ _ hc₁ hc₂
  have h₁ : F₁ = ∅ := (Set.ncard_eq_zero hfin₁).mp (Nat.eq_zero_of_le_zero hc₁)
  have h₂ : F₂ = ∅ := (Set.ncard_eq_zero hfin₂).mp (Nat.eq_zero_of_le_zero hc₂)
  exact (hne (h₁.trans h₂.symm)).elim

theorem IsGoodNeighborDiagnosableMM.anti {V : Type*} {G : SimpleGraph V} {g t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : IsGoodNeighborDiagnosableMM G g t₂) :
    IsGoodNeighborDiagnosableMM G g t₁ :=
  fun _ _ hne hfin₁ hfin₂ hg₁ hg₂ hc₁ hc₂ ↦
    h hne hfin₁ hfin₂ hg₁ hg₂ (hc₁.trans ht) (hc₂.trans ht)

theorem not_isGoodNeighborDiagnosableMM_of_indistinguishable {V : Type*} {G : SimpleGraph V}
    {g t : ℕ} {F₁ F₂ : Set V} (hne : F₁ ≠ F₂) (hfin₁ : F₁.Finite) (hfin₂ : F₂.Finite)
    (hg₁ : IsGoodNeighborFaultSet G g F₁) (hg₂ : IsGoodNeighborFaultSet G g F₂)
    (hc₁ : F₁.ncard ≤ t) (hc₂ : F₂.ncard ≤ t) (hind : IsIndistinguishableMM G F₁ F₂) :
    ¬ IsGoodNeighborDiagnosableMM G g t :=
  fun hdiag ↦ isDistinguishableMM_iff_not_isIndistinguishableMM.mp
    (hdiag hne hfin₁ hfin₂ hg₁ hg₂ hc₁ hc₂) hind

/-- Any graph that is `g`-good-neighbor `t`-diagnosable under the `MM*` model is also
`g`-good-neighbor `t`-diagnosable under the `PMC` model. -/
theorem IsGoodNeighborDiagnosableMM.isGoodNeighborDiagnosablePMC {V : Type*} {G : SimpleGraph V}
    {g t : ℕ} (h : IsGoodNeighborDiagnosableMM G g t) :
    IsGoodNeighborDiagnosablePMC G g t :=
  fun _ _ hne hfin₁ hfin₂ hg₁ hg₂ hc₁ hc₂ ↦
    (h hne hfin₁ hfin₂ hg₁ hg₂ hc₁ hc₂).isDistinguishablePMC

/-- The `g`-good-neighbor diagnosability `t_g(G)` of a graph `G` under the `MM*` model, defined as
the supremum of all `t : ℕ` such that `G` is `g`-good-neighbor `t`-diagnosable under `MM*`. -/
noncomputable def goodNeighborDiagnosabilityMM {V : Type*} (G : SimpleGraph V) (g : ℕ) : ℕ :=
  sSup {t : ℕ | IsGoodNeighborDiagnosableMM G g t}

theorem goodNeighborDiagnosabilityMM_def {V : Type*} (G : SimpleGraph V) (g : ℕ) :
    goodNeighborDiagnosabilityMM G g = sSup {t : ℕ | IsGoodNeighborDiagnosableMM G g t} := by
  rfl

theorem mem_upperBounds_isGoodNeighborDiagnosableMM_of_not {V : Type*} {G : SimpleGraph V}
    {g b : ℕ} (hnot : ¬ IsGoodNeighborDiagnosableMM G g (b + 1)) :
    b ∈ upperBounds {t : ℕ | IsGoodNeighborDiagnosableMM G g t} :=
  mem_upperBounds_of_anti (fun _ _ ↦ IsGoodNeighborDiagnosableMM.anti) hnot

theorem bddAbove_isGoodNeighborDiagnosableMM_of_not {V : Type*} {G : SimpleGraph V} {g b : ℕ}
    (hnot : ¬ IsGoodNeighborDiagnosableMM G g (b + 1)) :
    BddAbove {t : ℕ | IsGoodNeighborDiagnosableMM G g t} :=
  bddAbove_of_anti (fun _ _ ↦ IsGoodNeighborDiagnosableMM.anti) hnot

theorem goodNeighborDiagnosabilityMM_le_of_not {V : Type*} {G : SimpleGraph V} {g b : ℕ}
    (hnot : ¬ IsGoodNeighborDiagnosableMM G g (b + 1)) :
    goodNeighborDiagnosabilityMM G g ≤ b :=
  sSup_le_of_zero_of_anti (isGoodNeighborDiagnosableMM_zero G g)
    (fun _ _ ↦ IsGoodNeighborDiagnosableMM.anti) hnot

theorem le_goodNeighborDiagnosabilityMM_of_not {V : Type*} {G : SimpleGraph V} {g b B : ℕ}
    (hb : IsGoodNeighborDiagnosableMM G g b)
    (hnot : ¬ IsGoodNeighborDiagnosableMM G g (B + 1)) :
    b ≤ goodNeighborDiagnosabilityMM G g :=
  le_csSup (bddAbove_isGoodNeighborDiagnosableMM_of_not hnot) hb

theorem isGreatest_isGoodNeighborDiagnosableMM {V : Type*} {G : SimpleGraph V} {g b : ℕ}
    (hb : IsGoodNeighborDiagnosableMM G g b)
    (hnot : ¬ IsGoodNeighborDiagnosableMM G g (b + 1)) :
    IsGreatest {t : ℕ | IsGoodNeighborDiagnosableMM G g t} b ∧
      goodNeighborDiagnosabilityMM G g = b :=
  isGreatest_and_sSup_eq_of_anti (fun _ _ ↦ IsGoodNeighborDiagnosableMM.anti) hb hnot

/-- Whenever `PMC` `g`-good-neighbor diagnosability is bounded above (witnessed by failure at
`B + 1`), the `MM*` `g`-good-neighbor diagnosability is at most the `PMC` `g`-good-neighbor
diagnosability. -/
theorem goodNeighborDiagnosabilityMM_le_goodNeighborDiagnosabilityPMC {V : Type*}
    {G : SimpleGraph V} {g B : ℕ} (hnot : ¬ IsGoodNeighborDiagnosablePMC G g (B + 1)) :
    goodNeighborDiagnosabilityMM G g ≤ goodNeighborDiagnosabilityPMC G g :=
  csSup_le_csSup (bddAbove_isGoodNeighborDiagnosablePMC_of_not hnot)
    ⟨0, isGoodNeighborDiagnosableMM_zero G g⟩
    fun _ ht ↦ ht.isGoodNeighborDiagnosablePMC

end Papers.arxiv_1812_00004

end
