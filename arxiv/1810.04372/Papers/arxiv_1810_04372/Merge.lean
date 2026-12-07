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

public import PaperLib.Combinatorics.EdgeColoring.AlternatingCycle
public import PaperLib.Combinatorics.EdgeColoring.AlternatingFactor

import Mathlib.Algebra.Ring.Int.Parity

/-!
# Alternating Cycle Merging, Graph Conditions, and Domination for `arXiv:1810.04372`

This module defines the paper-specific graph-level connectivity, `2`-`M`-closure, `2`-`NM`-closure,
appropriate-labeling, good-pair, and color-domination predicates for `arXiv:1810.04372` on top of
the shared `PaperLib.Combinatorics.EdgeColoring` carriers, and proves Proposition 5
(`exists_merge_of_isGoodPair`), cycle-walk alternating-path connectivity, and color-domination
invariance under cycle reversal and color flip.

## Main declarations

- **Graph conditions (`Papers.arxiv_1810_04372`)**:
  `IsColorConnected`, `IsColorConnected.nonempty`, `IsColorConnected.connected`,
  `exists_alternatingPaths_of_mem_cycle`, `IsTwoMClosed`, `IsTwoNMClosed`.
- **Appropriate labeling and good pairs (`Papers.arxiv_1810_04372`)**:
  `IsAppropriatelyLabelled`, `exists_isAppropriatelyLabelled_of_isLink`,
  `IsGoodPair`, `isGoodPair_symm`, `exists_merge_of_isGoodPair`.
- **Color domination (`Papers.arxiv_1810_04372`)**:
  `DominatesWithColor`, `BlueDominates`, `RedDominates`, `ColorDominates`, and invariance lemmas
  under reversal and color flip.

## Source correspondence

- `arXiv:1810.04372`, Section 1 (Notation and terminology):
  `IsColorConnected`, `IsTwoMClosed`, `IsTwoNMClosed`.
- `arXiv:1810.04372`, Section 2 (Main result): `IsAppropriatelyLabelled`,
  `exists_isAppropriatelyLabelled_of_isLink`, `IsGoodPair`,
  `exists_merge_of_isGoodPair` (Proposition 5), `DominatesWithColor`, `BlueDominates`,
  `RedDominates`, `ColorDominates`.

## Formalization notes

Proposition 5 (`arXiv:1810.04372`, lines 112–115) quantifies over two alternating cycles $C_1, C_2$
(applied in Section 2 exclusively to distinct cycles of an alternating cycle factor) while leaving
$V(C_1) \cap V(C_2) = \emptyset$ implicit; accordingly, `IsAppropriatelyLabelled`, `IsGoodPair`,
and `DominatesWithColor` include explicit vertex disjointness `Disjoint C₁.vertexSet C₂.vertexSet`
(sharpness witnessed in `Papers.arxiv_1810_04372.OverlappingCounterexample`).
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

universe u v

/-! ### Graph-level connectivity, closure conditions, and closed-alternating bridge -/

section GraphConditions

variable {α : Type u} {β : Type v} (G : Graph α β) (c : G.TwoEdgeColoring)

/-- `G` is color-connected under `c` if `V(G)` is nonempty and for every pair of distinct vertices
`x ≠ y` in `V(G)`, there exist alternating `(x, y)`-paths `P` and `Q` whose first edges have
different colors and whose last edges have different colors. -/
def IsColorConnected : Prop :=
  V(G).Nonempty ∧
    ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
      ∃ (p q : G.Walk x y), p.IsAlternatingPath c ∧ q.IsAlternatingPath c ∧
        ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
          p.firstColor c hp ≠ q.firstColor c hq ∧ p.lastColor c hp ≠ q.lastColor c hq

theorem isColorConnected_def :
    IsColorConnected G c =
      (V(G).Nonempty ∧
        ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
          ∃ (p q : G.Walk x y), p.IsAlternatingPath c ∧ q.IsAlternatingPath c ∧
            ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
              p.firstColor c hp ≠ q.firstColor c hq ∧ p.lastColor c hp ≠ q.lastColor c hq) := by rfl

@[simp, grind =]
theorem isColorConnected_iff :
    IsColorConnected G c ↔
      V(G).Nonempty ∧
        ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
          ∃ (p q : G.Walk x y), p.IsAlternatingPath c ∧ q.IsAlternatingPath c ∧
            ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
              p.firstColor c hp ≠ q.firstColor c hq ∧ p.lastColor c hp ≠ q.lastColor c hq := by
  rfl

/-- Every color-connected multigraph has a nonempty vertex set. -/
theorem IsColorConnected.nonempty {G : Graph α β} {c : G.TwoEdgeColoring}
    (h : IsColorConnected G c) : V(G).Nonempty :=
  h.1

/-- Every color-connected multigraph is connected. -/
theorem IsColorConnected.connected {G : Graph α β} {c : G.TwoEdgeColoring}
    (h : IsColorConnected G c) : G.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨h.1, fun x y hx hy ↦ ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ Reachable.refl hx
  · obtain ⟨p, _, _, _, _⟩ := h.2 x hx y hy hxy
    exact p.reachable hx

/-- Any two distinct vertices on an alternating cycle are joined by two alternating paths along
the two complementary arcs of the cycle whose first edges have different colors and whose last
edges have different colors. -/
theorem exists_alternatingPaths_of_mem_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {z u v : α} {C : G.Walk z z}
    (hC : C.IsAlternatingCycle c) (hu : u ∈ C.vertexSet) (hv : v ∈ C.vertexSet) (huv : u ≠ v) :
    ∃ (p q : G.Walk u v), p.IsAlternatingPath c ∧ q.IsAlternatingPath c ∧
      ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
        p.firstColor c hp ≠ q.firstColor c hq ∧ p.lastColor c hp ≠ q.lastColor c hq := by
  classical
  rw [← C.range_cycVert_eq_vertexSet] at hu
  obtain ⟨s, hs⟩ := hu
  obtain ⟨D₀, hD₀, _, hD₀_vset, _, _⟩ := hC.exists_rotate s
  let D : G.Walk u u := D₀.copy hs hs
  have hD : D.IsAlternatingCycle c := (Walk.isAlternatingCycle_copy D₀ hs c).mpr hD₀
  have hvD : v ∈ D.support := by
    rw [← Walk.mem_vertexSet_iff, Walk.vertexSet_copy, hD₀_vset]
    exact hv
  let p : G.Walk u v := D.takeUntil v hvD
  let d : G.Walk v u := D.dropUntil v hvD
  let q : G.Walk u v := d.reverse
  have happ : p.append d = D := D.takeUntil_append_dropUntil hvD
  have hp_ne : ¬ p.Nil := p.not_nil_of_ne huv
  have hd_ne : ¬ d.Nil := d.not_nil_of_ne huv.symm
  have hsup_eq : p.support.tail ++ d.support.tail = D.support.tail := by
    have hsup := congrArg Walk.support happ
    rw [Walk.support_append, ← p.cons_tail_support, List.cons_append] at hsup
    exact congrArg List.tail hsup
  have htail_nd : (p.support.tail ++ d.support.tail).Nodup :=
    hsup_eq.symm ▸ hD.isCycle.support_tail_nodup
  obtain ⟨hp_tnd, hd_tnd, hdisj_t⟩ := List.nodup_append.mp htail_nd
  have hu_dtail : u ∈ d.support.tail := by
    have hu_mem : u ∈ d.support := d.end_mem_support
    rw [← d.cons_tail_support, List.mem_cons] at hu_mem
    exact hu_mem.resolve_left huv
  have hv_ptail : v ∈ p.support.tail := by
    have hv_mem : v ∈ p.support := p.end_mem_support
    rw [← p.cons_tail_support, List.mem_cons] at hv_mem
    exact hv_mem.resolve_left huv.symm
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, ← p.cons_tail_support, List.nodup_cons]
    exact ⟨fun hu_p ↦ hdisj_t u hu_p u hu_dtail rfl, hp_tnd⟩
  have hd_path : d.IsPath := by
    rw [Walk.isPath_def, ← d.cons_tail_support, List.nodup_cons]
    exact ⟨fun hv_d ↦ hdisj_t v hv_ptail v hv_d rfl, hd_tnd⟩
  have hp_alt : p.IsAlternatingPath c :=
    (Walk.isAlternatingPath_def p c).mpr ⟨hp_path, hD.isAlternating.takeUntil hvD⟩
  have hd_alt : d.IsAlternatingPath c :=
    (Walk.isAlternatingPath_def d c).mpr ⟨hd_path, hD.isAlternating.dropUntil hvD⟩
  refine ⟨p, q, hp_alt, (Walk.isAlternatingPath_reverse d c).mpr hd_alt, fun hp0 hq0 ↦ ?_⟩
  have hp_fc : p.firstColor c hp0 = D.firstColor c hD.isCycle.not_nil := by
    have h := Walk.firstColor_append_left d hp0 (happ.symm ▸ hD.isCycle.not_nil) c
    simpa [happ] using h.symm
  have hq_fc : q.firstColor c hq0 = D.lastColor c hD.isCycle.not_nil := by
    rw [Walk.firstColor_reverse hd_ne hq0 c]
    have h := Walk.lastColor_append_right p hd_ne (happ.symm ▸ hD.isCycle.not_nil) c
    simpa [happ] using h.symm
  have hq_lc : q.lastColor c hq0 = d.firstColor c hd_ne := Walk.lastColor_reverse hd_ne hq0 c
  have hjoin := ((Walk.isAlternating_append_iff p d c).mp (happ.symm ▸ hD.isAlternating)).2.2
    hp0 hd_ne
  rw [hp_fc, hq_fc, hq_lc]
  exact ⟨hD.firstColor_ne_lastColor, hjoin⟩

/-- **Definition 2** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:90-92`): `G` is `2`-`M`-closed
under `c` if for every monochromatic `2`-path `(x₁, x₂, x₃)`, there exists an edge between `x₁`
and `x₃`. -/
def IsTwoMClosed : Prop :=
  ∀ {x₁ x₃ : α} (p : G.Walk x₁ x₃), p.IsPath → p.IsMonochromatic c → p.length = 2 → G.Adj x₁ x₃

theorem isTwoMClosed_def :
    IsTwoMClosed G c =
      (∀ {x₁ x₃ : α} (p : G.Walk x₁ x₃), p.IsPath → p.IsMonochromatic c → p.length = 2 →
        G.Adj x₁ x₃) := by rfl

@[simp, grind =]
theorem isTwoMClosed_iff :
    IsTwoMClosed G c ↔
      ∀ {x₁ x₃ : α} (p : G.Walk x₁ x₃), p.IsPath → p.IsMonochromatic c → p.length = 2 →
        G.Adj x₁ x₃ := by rfl

/-- **Definition 2** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:90-92`): `G` is `2`-`NM`-closed
under `c` if for every non-monochromatic (i.e. alternating) `2`-path `(x₁, x₂, x₃)`, there exists
an edge between `x₁` and `x₃`. -/
def IsTwoNMClosed : Prop :=
  ∀ {x₁ x₃ : α} (p : G.Walk x₁ x₃), p.IsAlternatingPath c → p.length = 2 → G.Adj x₁ x₃

theorem isTwoNMClosed_def :
    IsTwoNMClosed G c =
      (∀ {x₁ x₃ : α} (p : G.Walk x₁ x₃), p.IsAlternatingPath c → p.length = 2 → G.Adj x₁ x₃) := by
  rfl

@[simp, grind =]
theorem isTwoNMClosed_iff :
    IsTwoNMClosed G c ↔
      ∀ {x₁ x₃ : α} (p : G.Walk x₁ x₃), p.IsAlternatingPath c → p.length = 2 → G.Adj x₁ x₃ := by
  rfl

lemma IsTwoMClosed.adj_of_two_edges {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) {x₁ x₂ x₃ : α} {e₁ e₂ : β}
    (h₁ : G.IsLink e₁ x₁ x₂) (h₂ : G.IsLink e₂ x₂ x₃)
    (hne₁₂ : x₁ ≠ x₂) (hne₂₃ : x₂ ≠ x₃) (hne₁₃ : x₁ ≠ x₃)
    (hcol : c ⟨e₁, h₁.edge_mem⟩ = c ⟨e₂, h₂.edge_mem⟩) : G.Adj x₁ x₃ := by
  let p : G.Walk x₁ x₃ := .cons e₁ h₁ (.cons e₂ h₂ .nil)
  refine hclosed p ?_ ?_ (by simp [p])
  · rw [Walk.isPath_def]
    simp [p, hne₁₂, hne₂₃, hne₁₃]
  · simp [p, Walk.isMonochromatic_cons, hcol]

lemma IsTwoNMClosed.adj_of_two_edges {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoNMClosed G c) {x₁ x₂ x₃ : α} {e₁ e₂ : β}
    (h₁ : G.IsLink e₁ x₁ x₂) (h₂ : G.IsLink e₂ x₂ x₃)
    (hne₁₂ : x₁ ≠ x₂) (hne₂₃ : x₂ ≠ x₃) (hne₁₃ : x₁ ≠ x₃)
    (hcol : c ⟨e₁, h₁.edge_mem⟩ ≠ c ⟨e₂, h₂.edge_mem⟩) : G.Adj x₁ x₃ := by
  let p : G.Walk x₁ x₃ := .cons e₁ h₁ (.cons e₂ h₂ .nil)
  refine hclosed p ((Walk.isAlternatingPath_def p c).mpr ⟨?_, ?_⟩) (by simp [p])
  · rw [Walk.isPath_def]
    simp [p, hne₁₂, hne₂₃, hne₁₃]
  · simp [p, hcol]

end GraphConditions

/-! ### Appropriate labeling, good pairs, and cycle merging -/

section GoodPair

variable {α : Type u} {β : Type v} (G : Graph α β) (c : G.TwoEdgeColoring)

/-- **Definition 4** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:102-104`): two vertex-disjoint
alternating cycles `C` and `C'` are **appropriately labelled** starting at their respective base
vertices (with respect to the connecting edge `[x₀, y₀]`) if `c[x₀, x₁] = c[y₀, y₁] = c[x₀, y₀]`.
-/
def IsAppropriatelyLabelled {x x' : α} (C : G.Walk x x) (C' : G.Walk x' x') : Prop :=
  ∃ (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c),
    Disjoint C.vertexSet C'.vertexSet ∧
    c ⟨C.cycEdge hC.isCycle.not_nil 0, (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩ =
      c ⟨C'.cycEdge hC'.isCycle.not_nil 0, (C'.isLink_cycEdge hC'.isCycle.not_nil 0).edge_mem⟩ ∧
    ∃ (e : β) (he : G.IsLink e (C.cycVert 0) (C'.cycVert 0)),
      c ⟨e, he.edge_mem⟩ =
        c ⟨C.cycEdge hC.isCycle.not_nil 0, (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩

theorem isAppropriatelyLabelled_def {x x' : α} (C : G.Walk x x) (C' : G.Walk x' x') :
    IsAppropriatelyLabelled G c C C' =
      (∃ (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c),
        Disjoint C.vertexSet C'.vertexSet ∧
        c ⟨C.cycEdge hC.isCycle.not_nil 0, (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩ =
          c ⟨C'.cycEdge hC'.isCycle.not_nil 0,
            (C'.isLink_cycEdge hC'.isCycle.not_nil 0).edge_mem⟩ ∧
        ∃ (e : β) (he : G.IsLink e (C.cycVert 0) (C'.cycVert 0)),
          c ⟨e, he.edge_mem⟩ =
            c ⟨C.cycEdge hC.isCycle.not_nil 0,
              (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩) := by rfl

@[simp, grind =]
theorem isAppropriatelyLabelled_iff {x x' : α} (C : G.Walk x x) (C' : G.Walk x' x') :
    IsAppropriatelyLabelled G c C C' ↔
      ∃ (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c),
        Disjoint C.vertexSet C'.vertexSet ∧
        c ⟨C.cycEdge hC.isCycle.not_nil 0, (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩ =
          c ⟨C'.cycEdge hC'.isCycle.not_nil 0,
            (C'.isLink_cycEdge hC'.isCycle.not_nil 0).edge_mem⟩ ∧
        ∃ (e : β) (he : G.IsLink e (C.cycVert 0) (C'.cycVert 0)),
          c ⟨e, he.edge_mem⟩ =
            c ⟨C.cycEdge hC.isCycle.not_nil 0,
              (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩ := by
  rfl

/-- Given two vertex-disjoint alternating cycles `C` and `C'` and indices `i, j` such that there
is an edge `e` between `C.cycVert i` and `C'.cycVert j`, we can rotate and possibly reverse `C`
and `C'` so that they become appropriately labelled with respect to `e`. -/
theorem exists_isAppropriatelyLabelled_of_isLink {G : Graph α β} {c : G.TwoEdgeColoring}
    {x x' : α} {C : G.Walk x x} {C' : G.Walk x' x'}
    (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c)
    (hdisj : Disjoint C.vertexSet C'.vertexSet) {i j : ℤ} {e : β}
    (he : G.IsLink e (C.cycVert i) (C'.cycVert j)) :
    ∃ (y y' : α) (D : G.Walk y y) (D' : G.Walk y' y'),
      D.vertexSet = C.vertexSet ∧ D'.vertexSet = C'.vertexSet ∧
        D.length = C.length ∧ D'.length = C'.length ∧
        IsAppropriatelyLabelled G c D D' := by
  let γ : EdgeColor := c ⟨e, he.edge_mem⟩
  have hex_D : ∃ (D : G.Walk (C.cycVert i) (C.cycVert i)) (hD : D.IsAlternatingCycle c),
      D.vertexSet = C.vertexSet ∧ D.length = C.length ∧
      c ⟨D.cycEdge hD.isCycle.not_nil 0, (D.isLink_cycEdge hD.isCycle.not_nil 0).edge_mem⟩ = γ := by
    obtain ⟨R, hR, hR_len, hR_vset, _, _⟩ := hC.exists_rotate i
    by_cases hcR :
        c ⟨R.cycEdge hR.isCycle.not_nil 0, (R.isLink_cycEdge hR.isCycle.not_nil 0).edge_mem⟩ = γ
    · exact ⟨R, hR, hR_vset, hR_len, hcR⟩
    · have hRr : R.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse R c).mpr hR
      refine ⟨R.reverse, hRr, by simpa using hR_vset, by simpa using hR_len, ?_⟩
      have he0 : R.reverse.cycEdge hRr.isCycle.not_nil 0 = R.cycEdge hR.isCycle.not_nil (-1) := by
        simpa using R.cycEdge_reverse hR.isCycle.not_nil hRr.isCycle.not_nil 0
      have hc0 := R.color_cycEdge hR 0
      have hc1 := R.color_cycEdge hR (-1)
      have hsub0 : c ⟨R.cycEdge hR.isCycle.not_nil 0,
          (R.isLink_cycEdge hR.isCycle.not_nil 0).edge_mem⟩ =
          R.firstColor c hR.isCycle.not_nil := by simpa using hc0
      have hsub1 : c ⟨R.cycEdge hR.isCycle.not_nil (-1),
          (R.isLink_cycEdge hR.isCycle.not_nil (-1)).edge_mem⟩ =
          (R.firstColor c hR.isCycle.not_nil).flip := by
        have hodd : ¬ Even (-1 : ℤ) := by decide
        simpa [hodd] using hc1
      have hcol_rev : c ⟨R.reverse.cycEdge hRr.isCycle.not_nil 0,
          (R.reverse.isLink_cycEdge hRr.isCycle.not_nil 0).edge_mem⟩ =
          c ⟨R.cycEdge hR.isCycle.not_nil (-1),
            (R.isLink_cycEdge hR.isCycle.not_nil (-1)).edge_mem⟩ :=
        congrArg c (Subtype.ext he0)
      rw [hcol_rev, hsub1, ← hsub0]
      have := EdgeColor.ne_iff_eq_flip.mp hcR
      rw [this, EdgeColor.flip_flip]
  have hex_D' : ∃ (D' : G.Walk (C'.cycVert j) (C'.cycVert j)) (hD' : D'.IsAlternatingCycle c),
      D'.vertexSet = C'.vertexSet ∧ D'.length = C'.length ∧
      c ⟨D'.cycEdge hD'.isCycle.not_nil 0,
          (D'.isLink_cycEdge hD'.isCycle.not_nil 0).edge_mem⟩ = γ := by
    obtain ⟨R', hR', hR'_len, hR'_vset, _, _⟩ := hC'.exists_rotate j
    by_cases hcR' :
        c ⟨R'.cycEdge hR'.isCycle.not_nil 0, (R'.isLink_cycEdge hR'.isCycle.not_nil 0).edge_mem⟩ = γ
    · exact ⟨R', hR', hR'_vset, hR'_len, hcR'⟩
    · have hR'r : R'.reverse.IsAlternatingCycle c :=
        (Walk.isAlternatingCycle_reverse R' c).mpr hR'
      refine ⟨R'.reverse, hR'r, by simpa using hR'_vset, by simpa using hR'_len, ?_⟩
      have he0 : R'.reverse.cycEdge hR'r.isCycle.not_nil 0 =
          R'.cycEdge hR'.isCycle.not_nil (-1) := by
        simpa using R'.cycEdge_reverse hR'.isCycle.not_nil hR'r.isCycle.not_nil 0
      have hc0 := R'.color_cycEdge hR' 0
      have hc1 := R'.color_cycEdge hR' (-1)
      have hsub0 : c ⟨R'.cycEdge hR'.isCycle.not_nil 0,
          (R'.isLink_cycEdge hR'.isCycle.not_nil 0).edge_mem⟩ =
          R'.firstColor c hR'.isCycle.not_nil := by simpa using hc0
      have hsub1 : c ⟨R'.cycEdge hR'.isCycle.not_nil (-1),
          (R'.isLink_cycEdge hR'.isCycle.not_nil (-1)).edge_mem⟩ =
          (R'.firstColor c hR'.isCycle.not_nil).flip := by
        have hodd : ¬ Even (-1 : ℤ) := by decide
        simpa [hodd] using hc1
      have hcol_rev : c ⟨R'.reverse.cycEdge hR'r.isCycle.not_nil 0,
          (R'.reverse.isLink_cycEdge hR'r.isCycle.not_nil 0).edge_mem⟩ =
          c ⟨R'.cycEdge hR'.isCycle.not_nil (-1),
            (R'.isLink_cycEdge hR'.isCycle.not_nil (-1)).edge_mem⟩ :=
        congrArg c (Subtype.ext he0)
      rw [hcol_rev, hsub1, ← hsub0]
      have := EdgeColor.ne_iff_eq_flip.mp hcR'
      rw [this, EdgeColor.flip_flip]
  obtain ⟨D, hD, hDV, hDL, hDc⟩ := hex_D
  obtain ⟨D', hD', hD'V, hD'L, hD'c⟩ := hex_D'
  refine ⟨C.cycVert i, C'.cycVert j, D, D', hDV, hD'V, hDL, hD'L,
    hD, hD', by rwa [hDV, hD'V], hDc.trans hD'c.symm, e, ?_, ?_⟩
  · simpa [Walk.cycVert_zero] using he
  · exact hDc.symm

/-- Good pair of edges from **Proposition 5**
(`alternating-hamiltonian-cyclesR3-0-0-0.tex:112-115`): two vertex-disjoint alternating cycles
`C` and `C'` form a **good pair** if there exist indices `i, j` and a color `γ` such that the
`i`-th edge of `C`, the `j`-th edge of `C'`, and cross edges closing either
`(Cᵢ, C'ⱼ, C'ⱼ₊₁, Cᵢ₊₁, Cᵢ)` or `(Cᵢ, C'ⱼ₊₁, C'ⱼ, Cᵢ₊₁, Cᵢ)` all have color `γ`. -/
def IsGoodPair {x x' : α} (C : G.Walk x x) (C' : G.Walk x' x') : Prop :=
  ∃ (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c),
    Disjoint C.vertexSet C'.vertexSet ∧
    ∃ (i j : ℤ) (γ : EdgeColor),
      (c ⟨C.cycEdge hC.isCycle.not_nil i,
          (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ = γ ∧
        c ⟨C'.cycEdge hC'.isCycle.not_nil j,
          (C'.isLink_cycEdge hC'.isCycle.not_nil j).edge_mem⟩ = γ) ∧
      ((∃ (e₁ : β) (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert j)), c ⟨e₁, h₁.edge_mem⟩ = γ) ∧
        (∃ (e₂ : β) (h₂ : G.IsLink e₂ (C'.cycVert (j + 1)) (C.cycVert (i + 1))),
          c ⟨e₂, h₂.edge_mem⟩ = γ) ∨
       (∃ (e₁ : β) (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert (j + 1))),
          c ⟨e₁, h₁.edge_mem⟩ = γ) ∧
        (∃ (e₂ : β) (h₂ : G.IsLink e₂ (C'.cycVert j) (C.cycVert (i + 1))),
          c ⟨e₂, h₂.edge_mem⟩ = γ))

theorem isGoodPair_def {x x' : α} (C : G.Walk x x) (C' : G.Walk x' x') :
    IsGoodPair G c C C' =
      (∃ (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c),
        Disjoint C.vertexSet C'.vertexSet ∧
        ∃ (i j : ℤ) (γ : EdgeColor),
          (c ⟨C.cycEdge hC.isCycle.not_nil i,
              (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ = γ ∧
            c ⟨C'.cycEdge hC'.isCycle.not_nil j,
              (C'.isLink_cycEdge hC'.isCycle.not_nil j).edge_mem⟩ = γ) ∧
          ((∃ (e₁ : β) (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert j)),
              c ⟨e₁, h₁.edge_mem⟩ = γ) ∧
            (∃ (e₂ : β) (h₂ : G.IsLink e₂ (C'.cycVert (j + 1)) (C.cycVert (i + 1))),
              c ⟨e₂, h₂.edge_mem⟩ = γ) ∨
           (∃ (e₁ : β) (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert (j + 1))),
              c ⟨e₁, h₁.edge_mem⟩ = γ) ∧
            (∃ (e₂ : β) (h₂ : G.IsLink e₂ (C'.cycVert j) (C.cycVert (i + 1))),
              c ⟨e₂, h₂.edge_mem⟩ = γ))) := by rfl

@[simp, grind =]
theorem isGoodPair_iff {x x' : α} (C : G.Walk x x) (C' : G.Walk x' x') :
    IsGoodPair G c C C' ↔
      ∃ (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c),
        Disjoint C.vertexSet C'.vertexSet ∧
        ∃ (i j : ℤ) (γ : EdgeColor),
          (c ⟨C.cycEdge hC.isCycle.not_nil i,
              (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ = γ ∧
            c ⟨C'.cycEdge hC'.isCycle.not_nil j,
              (C'.isLink_cycEdge hC'.isCycle.not_nil j).edge_mem⟩ = γ) ∧
          ((∃ (e₁ : β) (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert j)),
              c ⟨e₁, h₁.edge_mem⟩ = γ) ∧
            (∃ (e₂ : β) (h₂ : G.IsLink e₂ (C'.cycVert (j + 1)) (C.cycVert (i + 1))),
              c ⟨e₂, h₂.edge_mem⟩ = γ) ∨
           (∃ (e₁ : β) (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert (j + 1))),
              c ⟨e₁, h₁.edge_mem⟩ = γ) ∧
            (∃ (e₂ : β) (h₂ : G.IsLink e₂ (C'.cycVert j) (C.cycVert (i + 1))),
              c ⟨e₂, h₂.edge_mem⟩ = γ)) := by
  rfl

theorem isGoodPair_symm {G : Graph α β} {c : G.TwoEdgeColoring} {x x' : α}
    {C : G.Walk x x} {C' : G.Walk x' x'} (h : IsGoodPair G c C C') :
    IsGoodPair G c C' C := by
  obtain ⟨hC, hC', hdisj, i, j, γ, ⟨hci, hcj⟩, hpair⟩ := h
  refine ⟨hC', hC, hdisj.symm, j, i, γ, ⟨hcj, hci⟩, ?_⟩
  rcases hpair with ⟨⟨e₁, h₁, hc₁⟩, ⟨e₂, h₂, hc₂⟩⟩ | ⟨⟨e₁, h₁, hc₁⟩, ⟨e₂, h₂, hc₂⟩⟩
  · exact Or.inl ⟨⟨e₁, h₁.symm, hc₁⟩, ⟨e₂, h₂.symm, hc₂⟩⟩
  · exact Or.inr ⟨⟨e₂, h₂, hc₂⟩, ⟨e₁, h₁, hc₁⟩⟩

private lemma exists_merge_of_monochromatic_four_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {x x' : α} {C : G.Walk x x} {C' : G.Walk x' x'}
    (hC : C.IsAlternatingCycle c) (hC' : C'.IsAlternatingCycle c)
    (hdisj : Disjoint C.vertexSet C'.vertexSet) {i j : ℤ} {γ : EdgeColor}
    (hci : c ⟨C.cycEdge hC.isCycle.not_nil i,
      (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ = γ)
    (hcj : c ⟨C'.cycEdge hC'.isCycle.not_nil j,
      (C'.isLink_cycEdge hC'.isCycle.not_nil j).edge_mem⟩ = γ)
    {e₁ e₂ : β} (h₁ : G.IsLink e₁ (C.cycVert i) (C'.cycVert j))
    (h₂ : G.IsLink e₂ (C'.cycVert (j + 1)) (C.cycVert (i + 1)))
    (hc₁ : c ⟨e₁, h₁.edge_mem⟩ = γ) (hc₂ : c ⟨e₂, h₂.edge_mem⟩ = γ) :
    ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧
      M.vertexSet = C.vertexSet ∪ C'.vertexSet ∧ M.length = C.length + C'.length := by
  let n := C.length
  let m := C'.length
  have hn_even : Even n := hC.even_length
  have hm_even : Even m := hC'.even_length
  have hn_ge : 2 ≤ n := hC.two_le_length
  have hm_ge : 2 ≤ m := hC'.two_le_length
  have hnm_even : Even (n + m) := hn_even.add hm_even
  have hnm_ge : 2 ≤ n + m := by omega
  let v : Fin (n + m) → α := fun t ↦
    if t.val = 0 then C.cycVert i
    else if t.val ≤ m then C'.cycVert (j - (t.val - 1 : ℕ))
    else C.cycVert (i + (t.val - m : ℕ))
  let e : Fin (n + m) → β := fun t ↦
    if t.val = 0 then e₁
    else if t.val < m then C'.cycEdge hC'.isCycle.not_nil (j - (t.val : ℕ))
    else if t.val = m then e₂
    else C.cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ))
  have hv_inj : Function.Injective v := by
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · by_cases hbm : b.val ≤ m
      · have hmem : C.cycVert i ∈ C'.vertexSet := by
          simp only [v, ha0, ↓reduceIte, hb0, hbm] at hab
          rw [hab]; exact C'.mem_vertexSet_cycVert _
        exact ((Set.disjoint_left.mp hdisj) (C.mem_vertexSet_cycVert i) hmem).elim
      · simp only [v, ha0, ↓reduceIte, hb0, hbm] at hab
        have hmod := (C.cycVert_eq_iff_emod_eq hC.isCycle i (i + (b.val - m : ℕ))).mp hab
        have hsub : ((b.val - m : ℕ) : ℤ) % (n : ℤ) = 0 := by
          have h0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
          have heq : i - (i + ((b.val - m : ℕ) : ℤ)) = -((b.val - m : ℕ) : ℤ) := by omega
          rw [heq] at h0
          have hd := Int.dvd_of_emod_eq_zero h0
          exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mp hd)
        have hlt2 : b.val - m < n := by omega
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt2)] at hsub
        omega
    · by_cases ham : a.val ≤ m
      · have hmem : C.cycVert i ∈ C'.vertexSet := by
          simp only [v, ha0, ↓reduceIte, hb0, ham] at hab
          rw [← hab]; exact C'.mem_vertexSet_cycVert _
        exact ((Set.disjoint_left.mp hdisj) (C.mem_vertexSet_cycVert i) hmem).elim
      · simp only [v, ha0, ↓reduceIte, hb0, ham] at hab
        have hmod := (C.cycVert_eq_iff_emod_eq hC.isCycle (i + (a.val - m : ℕ)) i).mp hab
        have hsub : ((a.val - m : ℕ) : ℤ) % (n : ℤ) = 0 := by
          have h0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
          have heq : i + ((a.val - m : ℕ) : ℤ) - i = ((a.val - m : ℕ) : ℤ) := by omega
          rwa [heq] at h0
        have hlt2 : a.val - m < n := by omega
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt2)] at hsub
        omega
    · by_cases ham : a.val ≤ m <;> by_cases hbm : b.val ≤ m
      · simp only [v, ha0, ↓reduceIte, hb0, ham, hbm] at hab
        have hmod := (C'.cycVert_eq_iff_emod_eq hC'.isCycle
          (j - (a.val - 1 : ℕ)) (j - (b.val - 1 : ℕ))).mp hab
        have hdiff : (((b.val - 1 : ℕ) : ℤ) - ((a.val - 1 : ℕ) : ℤ)) % (m : ℤ) = 0 := by
          have h0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
          have heq : (j - ((a.val - 1 : ℕ) : ℤ)) - (j - ((b.val - 1 : ℕ) : ℤ)) =
              ((b.val - 1 : ℕ) : ℤ) - ((a.val - 1 : ℕ) : ℤ) := by omega
          rwa [heq] at h0
        obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hdiff
        have ht0 : t = 0 := by
          have hlt : - (m : ℤ) < ((b.val - 1 : ℕ) : ℤ) - ((a.val - 1 : ℕ) : ℤ) ∧
              ((b.val - 1 : ℕ) : ℤ) - ((a.val - 1 : ℕ) : ℤ) < m := by omega
          rw [ht] at hlt
          by_contra hne
          rcases Int.lt_trichotomy t 0 with hneg | hzero | hpos
          · have hle : (m : ℤ) * t ≤ (m : ℤ) * (-1) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
          · exact hne hzero
          · have hle : (m : ℤ) * 1 ≤ (m : ℤ) * t :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
        rw [ht0, mul_zero] at ht
        exact Fin.ext (by omega)
      · have hmem : C'.cycVert (j - (a.val - 1 : ℕ)) ∈ C.vertexSet := by
          simp only [v, ha0, ↓reduceIte, hb0, ham, hbm] at hab
          rw [hab]; exact C.mem_vertexSet_cycVert _
        exact ((Set.disjoint_left.mp hdisj) hmem (C'.mem_vertexSet_cycVert _)).elim
      · have hmem : C'.cycVert (j - (b.val - 1 : ℕ)) ∈ C.vertexSet := by
          simp only [v, ha0, ↓reduceIte, hb0, ham, hbm] at hab
          rw [← hab]; exact C.mem_vertexSet_cycVert _
        exact ((Set.disjoint_left.mp hdisj) hmem (C'.mem_vertexSet_cycVert _)).elim
      · simp only [v, ha0, ↓reduceIte, hb0, ham, hbm] at hab
        have hmod := (C.cycVert_eq_iff_emod_eq hC.isCycle
          (i + (a.val - m : ℕ)) (i + (b.val - m : ℕ))).mp hab
        have hdiff : (((a.val - m : ℕ) : ℤ) - ((b.val - m : ℕ) : ℤ)) % (n : ℤ) = 0 := by
          have h0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
          have heq : (i + ((a.val - m : ℕ) : ℤ)) - (i + ((b.val - m : ℕ) : ℤ)) =
              ((a.val - m : ℕ) : ℤ) - ((b.val - m : ℕ) : ℤ) := by omega
          rwa [heq] at h0
        obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hdiff
        have ht0 : t = 0 := by
          have hlt : - (n : ℤ) < ((a.val - m : ℕ) : ℤ) - ((b.val - m : ℕ) : ℤ) ∧
              ((a.val - m : ℕ) : ℤ) - ((b.val - m : ℕ) : ℤ) < n := by omega
          rw [ht] at hlt
          by_contra hne
          rcases Int.lt_trichotomy t 0 with hneg | hzero | hpos
          · have hle : (n : ℤ) * t ≤ (n : ℤ) * (-1) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
          · exact hne hzero
          · have hle : (n : ℤ) * 1 ≤ (n : ℤ) * t :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
        rw [ht0, mul_zero] at ht
        exact Fin.ext (by omega)
  have hlink : ∀ t : Fin (n + m),
      G.IsLink (e t) (v t) (v ⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have hv_of : ∀ (s : Fin (n + m)) (u : ℕ), s.val = u →
        v s = if u = 0 then C.cycVert i
          else if u ≤ m then C'.cycVert (j - (u - 1 : ℕ))
          else C.cycVert (i + (u - m : ℕ)) := fun s u hsu ↦ by simp [v, hsu]
    by_cases ht0 : t.val = 0
    · have hnext : (⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)).val = 1 := by
        simp [ht0, Nat.mod_eq_of_lt (by omega : 1 < n + m)]
      have hv0 : v t = C.cycVert i := by simp [v, ht0]
      have hv1 : v ⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ = C'.cycVert j := by
        rw [hv_of _ 1 hnext]
        simp [show (1 : ℕ) ≤ m by omega]
      have he0 : e t = e₁ := by simp [e, ht0]
      rw [he0, hv0, hv1]
      exact h₁
    · by_cases htm : t.val < m
      · have hnext_val :
            (⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)).val = t.val + 1 := by
          simp [Nat.mod_eq_of_lt (by omega : t.val + 1 < n + m)]
        have hv0 : v t = C'.cycVert (j - (t.val - 1 : ℕ)) := by
          simp [v, ht0, show t.val ≤ m by omega]
        have hv1 : v ⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ =
            C'.cycVert (j - (t.val : ℕ)) := by
          rw [hv_of _ (t.val + 1) hnext_val]
          simp [show t.val + 1 ≤ m by omega]
        have he_eq : e t = C'.cycEdge hC'.isCycle.not_nil (j - (t.val : ℕ)) := by
          simp [e, ht0, htm]
        have heq_idx : (j - (t.val : ℕ)) + 1 = j - ((t.val - 1 : ℕ) : ℤ) := by omega
        have hl := (C'.isLink_cycEdge hC'.isCycle.not_nil (j - (t.val : ℕ))).symm
        rw [heq_idx] at hl
        rw [he_eq, hv0, hv1]
        exact hl
      · by_cases hteqm : t.val = m
        · have hnext_val :
              (⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)).val = m + 1 := by
            simp [hteqm, Nat.mod_eq_of_lt (by omega : m + 1 < n + m)]
          have hv0 : v t = C'.cycVert (j + 1) := by
            rw [hv_of t m hteqm]
            simp only [show ¬ m = 0 by omega, le_refl, ↓reduceIte]
            have hmod : (j - ((m - 1 : ℕ) : ℤ)) % (m : ℤ) = (j + 1) % (m : ℤ) := by
              have hdiv : (j - ((m - 1 : ℕ) : ℤ)) - (j + 1) = (m : ℤ) * (-1) := by omega
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                (by rw [hdiv]; exact Int.mul_emod_right _ _)
            rw [← C'.cycVert_emod, hmod, C'.cycVert_emod]
          have hv1 : v ⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ = C.cycVert (i + 1) := by
            rw [hv_of _ (m + 1) hnext_val]
            simp [show ¬ m + 1 ≤ m by omega]
          have he_eq : e t = e₂ := by simp [e, hteqm, show m ≠ 0 by omega]
          rw [he_eq, hv0, hv1]
          exact h₂
        · have hv0 : v t = C.cycVert (i + (t.val - m : ℕ)) := by
            simp [v, ht0, show ¬ t.val ≤ m by omega]
          have he_eq : e t = C.cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ)) := by
            simp [e, ht0, htm, hteqm]
          by_cases hlast : t.val + 1 = n + m
          · have hnext0 : (⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)).val =
                0 := by simp [hlast]
            have hv1 : v ⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ = C.cycVert i := by
              rw [hv_of _ 0 hnext0]; simp
            have hmod_end : (i + ((t.val - m : ℕ) : ℤ) + 1) % (n : ℤ) = i % (n : ℤ) := by
              have hdiv : (i + ((t.val - m : ℕ) : ℤ) + 1) - i = (n : ℤ) * 1 := by omega
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                (by rw [hdiv]; exact Int.mul_emod_right _ _)
            have hl := C.isLink_cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ))
            have hvert_end : C.cycVert (i + (t.val - m : ℕ) + 1) = C.cycVert i := by
              rw [← C.cycVert_emod, hmod_end, C.cycVert_emod]
            have hl' : G.IsLink (C.cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ)))
                (C.cycVert (i + (t.val - m : ℕ))) (C.cycVert i) := by
              rwa [hvert_end] at hl
            rw [he_eq, hv0, hv1]
            exact hl'
          · have hnext_val :
                (⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)).val =
                  t.val + 1 := by
              simp [Nat.mod_eq_of_lt (by omega : t.val + 1 < n + m)]
            have hv1 : v ⟨(t.val + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ =
                C.cycVert (i + (t.val - m : ℕ) + 1) := by
              rw [hv_of _ (t.val + 1) hnext_val]
              simp only [show ¬ t.val + 1 = 0 by omega, show ¬ t.val + 1 ≤ m by omega, ↓reduceIte]
              congr 1; omega
            rw [he_eq, hv0, hv1]
            exact C.isLink_cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ))
  have hcol : ∀ t : Fin (n + m),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then γ else γ.flip := by
    intro t
    have hcC := C.color_cycEdge hC
    have hcC' := C'.color_cycEdge hC'
    have hci' := hci
    rw [hcC i] at hci'
    have hcj' := hcj
    rw [hcC' j] at hcj'
    by_cases ht0 : t.val = 0
    · have hsub : (⟨e t, (hlink t).edge_mem⟩ : E(G)) = ⟨e₁, h₁.edge_mem⟩ :=
        Subtype.ext (by simp [e, ht0])
      rw [hsub, hc₁]; simp [ht0]
    · by_cases htm : t.val < m
      · have hsub : (⟨e t, (hlink t).edge_mem⟩ : E(G)) =
            ⟨C'.cycEdge hC'.isCycle.not_nil (j - (t.val : ℕ)),
              (C'.isLink_cycEdge hC'.isCycle.not_nil (j - (t.val : ℕ))).edge_mem⟩ :=
          Subtype.ext (by simp [e, ht0, htm])
        rw [hsub, hcC' (j - (t.val : ℕ))]
        by_cases hev_t : Even t.val
        · have hev_diff : Even (j - (t.val : ℤ)) ↔ Even j := by
            have hnt : Even (t.val : ℤ) := by simpa using hev_t
            simp [Int.even_sub, hnt]
          simp only [hev_diff, hev_t, ↓reduceIte]; exact hcj'
        · have hev_diff : Even (j - (t.val : ℤ)) ↔ ¬ Even j := by
            have hnt : ¬ Even (t.val : ℤ) := by simpa using hev_t
            simp [Int.even_sub, hnt]
          by_cases hev_j : Even j
          · simp only [hev_j, ↓reduceIte] at hcj'
            simp only [hev_diff, hev_j, not_true_eq_false, ↓reduceIte, hev_t, hcj']
          · simp only [hev_j, ↓reduceIte] at hcj'
            simp only [hev_diff, hev_j, not_false_eq_true, ↓reduceIte, hev_t]
            rw [← hcj', EdgeColor.flip_flip]
      · by_cases hteqm : t.val = m
        · have hsub : (⟨e t, (hlink t).edge_mem⟩ : E(G)) = ⟨e₂, h₂.edge_mem⟩ :=
            Subtype.ext (by simp [e, hteqm, show m ≠ 0 by omega])
          have hev_m : Even t.val := by rw [hteqm]; exact hm_even
          rw [hsub, hc₂]; simp [hev_m]
        · have hsub : (⟨e t, (hlink t).edge_mem⟩ : E(G)) =
              ⟨C.cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ)),
                (C.isLink_cycEdge hC.isCycle.not_nil (i + (t.val - m : ℕ))).edge_mem⟩ :=
            Subtype.ext (by simp [e, ht0, htm, hteqm])
          rw [hsub, hcC (i + (t.val - m : ℕ))]
          have hev_eq : Even t.val ↔ Even (t.val - m) := by
            have hadd : (t.val - m) + m = t.val := by omega
            conv_lhs => rw [← hadd]
            simp [Nat.even_add, hm_even]
          by_cases hev_t : Even t.val
          · have hev_d : Even ((t.val - m : ℕ) : ℤ) := by simpa using hev_eq.mp hev_t
            have hev_sum : Even (i + ((t.val - m : ℕ) : ℤ)) ↔ Even i := by
              simp [Int.even_add, hev_d]
            simp only [hev_sum, hev_t, ↓reduceIte]; exact hci'
          · have hev_d : ¬ Even ((t.val - m : ℕ) : ℤ) := by simpa using mt hev_eq.mpr hev_t
            have hev_sum : Even (i + ((t.val - m : ℕ) : ℤ)) ↔ ¬ Even i := by
              simp [Int.even_add, hev_d]
            by_cases hev_i : Even i
            · simp only [hev_i, ↓reduceIte] at hci'
              simp only [hev_sum, hev_i, not_true_eq_false, ↓reduceIte, hev_t, hci']
            · simp only [hev_i, ↓reduceIte] at hci'
              simp only [hev_sum, hev_i, not_false_eq_true, ↓reduceIte, hev_t]
              rw [← hci', EdgeColor.flip_flip]
  obtain ⟨M, hM, hM_len, hM_vset, _, _⟩ :=
    exists_isAlternatingCycle_of_fin hnm_even hnm_ge γ v hv_inj e hlink hcol
  have hvset_eq : Set.range v = C.vertexSet ∪ C'.vertexSet := by
    ext z
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht0 : t.val = 0
      · simp only [v, ht0, ↓reduceIte]; exact Or.inl (C.mem_vertexSet_cycVert i)
      · by_cases htm : t.val ≤ m
        · simp only [v, ht0, ↓reduceIte, htm]; exact Or.inr (C'.mem_vertexSet_cycVert _)
        · simp only [v, ht0, ↓reduceIte, htm]; exact Or.inl (C.mem_vertexSet_cycVert _)
    · rintro (hz | hz)
      · rw [← C.range_cycVert_eq_vertexSet] at hz
        obtain ⟨k, rfl⟩ := hz
        let r : ℕ := ((k - i) % (n : ℤ)).toNat
        have hr_lt : r < n := by
          have := Int.emod_lt_of_pos (k - i) (show (0 : ℤ) < n by omega)
          have := Int.emod_nonneg (k - i) (show (n : ℤ) ≠ 0 by omega); omega
        have hr_eq : (r : ℤ) = (k - i) % (n : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        by_cases hr0 : r = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [v, ↓reduceIte]
          have hk_mod : k % (n : ℤ) = i % (n : ℤ) := by
            have h0 : (k - i) % (n : ℤ) = 0 := by rw [← hr_eq, hr0]; rfl
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
          rw [← C.cycVert_emod k, hk_mod, C.cycVert_emod]
        · refine ⟨⟨m + r, by omega⟩, ?_⟩
          have hne0 : ¬ m + r = 0 := by omega
          have hnle : ¬ m + r ≤ m := by omega
          simp only [v, hne0, hnle, ↓reduceIte]
          have hsub : m + r - m = r := by omega
          rw [hsub]
          have hmod : (i + (r : ℤ)) % (n : ℤ) = k % (n : ℤ) := by
            rw [hr_eq, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
            congr 1; omega
          rw [← C.cycVert_emod, hmod, C.cycVert_emod]
      · rw [← C'.range_cycVert_eq_vertexSet] at hz
        obtain ⟨k, rfl⟩ := hz
        let r : ℕ := ((j - k) % (m : ℤ)).toNat
        have hr_lt : r < m := by
          have := Int.emod_lt_of_pos (j - k) (show (0 : ℤ) < m by omega)
          have := Int.emod_nonneg (j - k) (show (m : ℤ) ≠ 0 by omega); omega
        have hr_eq : (r : ℤ) = (j - k) % (m : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        refine ⟨⟨r + 1, by omega⟩, ?_⟩
        have hne0 : ¬ r + 1 = 0 := by omega
        have hle : r + 1 ≤ m := by omega
        simp only [v, hne0, hle, ↓reduceIte]
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub]
        have hmod : (j - (r : ℤ)) % (m : ℤ) = k % (m : ℤ) := by
          rw [hr_eq, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]
          congr 1; omega
        rw [← C'.cycVert_emod, hmod, C'.cycVert_emod]
  exact ⟨_, M, hM, hM_vset.trans hvset_eq, hM_len⟩

/-- **Proposition 5** (label: `prop:goodpair`,
`alternating-hamiltonian-cyclesR3-0-0-0.tex:112-115`): if `(C, C')` is a good pair of
vertex-disjoint alternating cycles in `(G, c)`, then there exists an alternating cycle with vertex
set `C.vertexSet ∪ C'.vertexSet` and length `C.length + C'.length`. -/
theorem exists_merge_of_isGoodPair {G : Graph α β} {c : G.TwoEdgeColoring}
    {x x' : α} {C : G.Walk x x} {C' : G.Walk x' x'}
    (h : IsGoodPair G c C C') :
    ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧
      M.vertexSet = C.vertexSet ∪ C'.vertexSet ∧ M.length = C.length + C'.length := by
  obtain ⟨hC, hC', hdisj, i, j, γ, ⟨hci, hcj⟩, hpair⟩ := h
  rcases hpair with ⟨⟨e₁, h₁, hc₁⟩, ⟨e₂, h₂, hc₂⟩⟩ | ⟨⟨e₁, h₁, hc₁⟩, ⟨e₂, h₂, hc₂⟩⟩
  · exact exists_merge_of_monochromatic_four_cycle hC hC' hdisj hci hcj h₁ h₂ hc₁ hc₂
  · have hC'r : C'.reverse.IsAlternatingCycle c :=
      (Walk.isAlternatingCycle_reverse C' c).mpr hC'
    have hdisj' : Disjoint C.vertexSet C'.reverse.vertexSet := by simpa using hdisj
    have hcrj : c ⟨C'.reverse.cycEdge hC'r.isCycle.not_nil (-j - 1),
        (C'.reverse.isLink_cycEdge hC'r.isCycle.not_nil (-j - 1)).edge_mem⟩ = γ := by
      have heq : C'.reverse.cycEdge hC'r.isCycle.not_nil (-j - 1) =
          C'.cycEdge hC'.isCycle.not_nil j := by
        rw [C'.cycEdge_reverse hC'.isCycle.not_nil hC'r.isCycle.not_nil (-j - 1)]
        congr 1; omega
      have hce : c ⟨C'.reverse.cycEdge hC'r.isCycle.not_nil (-j - 1),
          (C'.reverse.isLink_cycEdge hC'r.isCycle.not_nil (-j - 1)).edge_mem⟩ =
          c ⟨C'.cycEdge hC'.isCycle.not_nil j,
            (C'.isLink_cycEdge hC'.isCycle.not_nil j).edge_mem⟩ :=
        congrArg c (Subtype.ext heq)
      exact hce.trans hcj
    have h₁' : G.IsLink e₁ (C.cycVert i) (C'.reverse.cycVert (-j - 1)) := by
      rw [C'.cycVert_reverse (-j - 1)]
      have heq : -(-j - 1) = j + 1 := by omega
      rwa [heq]
    have h₂' : G.IsLink e₂ (C'.reverse.cycVert (-j - 1 + 1)) (C.cycVert (i + 1)) := by
      rw [C'.cycVert_reverse (-j - 1 + 1)]
      have heq : -(-j - 1 + 1) = j := by omega
      rwa [heq]
    obtain ⟨z, M, hM, hMV, hML⟩ :=
      exists_merge_of_monochromatic_four_cycle hC hC'r hdisj' hci hcrj h₁' h₂' hc₁ hc₂
    refine ⟨z, M, hM, ?_, ?_⟩
    · simpa using hMV
    · simpa using hML

end GoodPair

/-! ### Color domination between alternating cycles -/

section ColorDomination

variable {α : Type u} {β : Type v} (G : Graph α β) (c : G.TwoEdgeColoring)

/-- **Definition 8** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:270-286`): `C₁` **dominates**
`C₂` with color `γ` if `C₁` and `C₂` are vertex-disjoint alternating cycles in `(G, c)` satisfying
the six domination conditions:
1. every vertex of `C₁` is adjacent to every vertex of `C₂`;
2. `C₁.oddSubscriptSet` induces a complete subgraph;
3. `C₁.evenSubscriptSet` induces a complete subgraph;
4. every edge between distinct vertices in `C₁.oddSubscriptSet` has color `γ`;
5. every edge between distinct vertices in `C₁.evenSubscriptSet` has color `γ.flip`;
6. every edge between `C₁.oddSubscriptSet` and `C₂.vertexSet` has color `γ`, and every edge
   between `C₁.evenSubscriptSet` and `C₂.vertexSet` has color `γ.flip`. -/
def DominatesWithColor (γ : EdgeColor) {x₁ x₂ : α}
    (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) : Prop :=
  C₁.IsAlternatingCycle c ∧ C₂.IsAlternatingCycle c ∧ Disjoint C₁.vertexSet C₂.vertexSet ∧
    (∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) ∧
    (∀ u ∈ C₁.oddSubscriptSet, ∀ v ∈ C₁.oddSubscriptSet, u ≠ v → G.Adj u v) ∧
    (∀ u ∈ C₁.evenSubscriptSet, ∀ v ∈ C₁.evenSubscriptSet, u ≠ v → G.Adj u v) ∧
    (∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.oddSubscriptSet → v ∈ C₁.oddSubscriptSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ) ∧
    (∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.evenSubscriptSet → v ∈ C₁.evenSubscriptSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip) ∧
    (∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.oddSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ) ∧
    (∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.evenSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip)

theorem dominatesWithColor_def (γ : EdgeColor) {x₁ x₂ : α}
    (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    DominatesWithColor G c γ C₁ C₂ =
      (C₁.IsAlternatingCycle c ∧ C₂.IsAlternatingCycle c ∧ Disjoint C₁.vertexSet C₂.vertexSet ∧
        (∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) ∧
        (∀ u ∈ C₁.oddSubscriptSet, ∀ v ∈ C₁.oddSubscriptSet, u ≠ v → G.Adj u v) ∧
        (∀ u ∈ C₁.evenSubscriptSet, ∀ v ∈ C₁.evenSubscriptSet, u ≠ v → G.Adj u v) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.oddSubscriptSet → v ∈ C₁.oddSubscriptSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.evenSubscriptSet → v ∈ C₁.evenSubscriptSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.oddSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.evenSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip)) := by rfl

@[simp, grind =]
theorem dominatesWithColor_iff (γ : EdgeColor) {x₁ x₂ : α}
    (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    DominatesWithColor G c γ C₁ C₂ ↔
      C₁.IsAlternatingCycle c ∧ C₂.IsAlternatingCycle c ∧ Disjoint C₁.vertexSet C₂.vertexSet ∧
        (∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) ∧
        (∀ u ∈ C₁.oddSubscriptSet, ∀ v ∈ C₁.oddSubscriptSet, u ≠ v → G.Adj u v) ∧
        (∀ u ∈ C₁.evenSubscriptSet, ∀ v ∈ C₁.evenSubscriptSet, u ≠ v → G.Adj u v) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.oddSubscriptSet → v ∈ C₁.oddSubscriptSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.evenSubscriptSet → v ∈ C₁.evenSubscriptSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.oddSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ) ∧
        (∀ (e : β) (u v : α), G.IsLink e u v →
          u ∈ C₁.evenSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip) := by
  rfl

/-- **Definition 8** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:270-286`):
`C₁` blue-dominates `C₂` in `(G, c)`. -/
def BlueDominates {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) : Prop :=
  DominatesWithColor G c EdgeColor.blue C₁ C₂

theorem blueDominates_def {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    BlueDominates G c C₁ C₂ = DominatesWithColor G c EdgeColor.blue C₁ C₂ := by rfl

@[simp, grind =]
theorem blueDominates_iff {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    BlueDominates G c C₁ C₂ ↔ DominatesWithColor G c EdgeColor.blue C₁ C₂ := by rfl

/-- **Definition 8** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:270-286`):
`C₁` red-dominates `C₂` in `(G, c)`. -/
def RedDominates {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) : Prop :=
  DominatesWithColor G c EdgeColor.red C₁ C₂

theorem redDominates_def {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    RedDominates G c C₁ C₂ = DominatesWithColor G c EdgeColor.red C₁ C₂ := by rfl

@[simp, grind =]
theorem redDominates_iff {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    RedDominates G c C₁ C₂ ↔ DominatesWithColor G c EdgeColor.red C₁ C₂ := by rfl

/-- **Definition 8** (figure label: `fig23`, `alternating-hamiltonian-cyclesR3-0-0-0.tex:270-286`):
`C₁` color-dominates `C₂` in `(G, c)` if `C₁` blue-dominates or red-dominates `C₂`. -/
def ColorDominates {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) : Prop :=
  BlueDominates G c C₁ C₂ ∨ RedDominates G c C₁ C₂

theorem colorDominates_def {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    ColorDominates G c C₁ C₂ = (BlueDominates G c C₁ C₂ ∨ RedDominates G c C₁ C₂) := by rfl

@[simp, grind =]
theorem colorDominates_iff {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    ColorDominates G c C₁ C₂ ↔ BlueDominates G c C₁ C₂ ∨ RedDominates G c C₁ C₂ := by rfl

theorem colorDominates_iff_exists {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) :
    ColorDominates G c C₁ C₂ ↔ ∃ γ : EdgeColor, DominatesWithColor G c γ C₁ C₂ := by
  constructor
  · rintro (h | h)
    · exact ⟨.blue, h⟩
    · exact ⟨.red, h⟩
  · rintro ⟨γ, h⟩
    cases γ
    · exact Or.inl h
    · exact Or.inr h

theorem DominatesWithColor.not_flip {G : Graph α β} {c : G.TwoEdgeColoring} {γ : EdgeColor}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : DominatesWithColor G c γ C₁ C₂) :
    ¬ DominatesWithColor G c γ.flip C₁ C₂ := by
  intro h'
  rcases h with ⟨hC₁, _, _, hadj, _, _, _, _, hodd, _⟩
  have hx₁ : C₁.cycVert 0 ∈ C₁.oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ _).mpr ⟨0, by decide, rfl⟩
  have hx₂ : C₂.cycVert 0 ∈ C₂.vertexSet := C₂.mem_vertexSet_cycVert 0
  obtain ⟨e, he⟩ := hadj _ (C₁.mem_vertexSet_cycVert 0) _ hx₂
  have hc1 := hodd e _ _ he hx₁ hx₂ he.edge_mem
  have hc2 := h'.2.2.2.2.2.2.2.2.1 e _ _ he hx₁ hx₂ he.edge_mem
  rw [hc1] at hc2
  exact EdgeColor.self_ne_flip γ hc2

theorem DominatesWithColor.reverse_left {G : Graph α β} {c : G.TwoEdgeColoring} {γ : EdgeColor}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : DominatesWithColor G c γ C₁ C₂) :
    DominatesWithColor G c γ C₁.reverse C₂ := by
  rcases h with
    ⟨hC₁, hC₂, hdisj, hadj, hodd_adj, heven_adj, hodd_col, heven_col, hodd_c2, heven_c2⟩
  have hC₁r : C₁.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₁ c).mpr hC₁
  have hodd_eq : C₁.reverse.oddSubscriptSet = C₁.oddSubscriptSet := Walk.oddSubscriptSet_reverse hC₁
  have heven_eq : C₁.reverse.evenSubscriptSet = C₁.evenSubscriptSet :=
    Walk.evenSubscriptSet_reverse hC₁
  refine ⟨hC₁r, hC₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hdisj
  · simpa using hadj
  · simpa [hodd_eq] using hodd_adj
  · simpa [heven_eq] using heven_adj
  · simpa [hodd_eq] using hodd_col
  · simpa [heven_eq] using heven_col
  · simpa [hodd_eq] using hodd_c2
  · simpa [heven_eq] using heven_c2

theorem DominatesWithColor.reverse_right {G : Graph α β} {c : G.TwoEdgeColoring} {γ : EdgeColor}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : DominatesWithColor G c γ C₁ C₂) :
    DominatesWithColor G c γ C₁ C₂.reverse := by
  rcases h with
    ⟨hC₁, hC₂, hdisj, hadj, hodd_adj, heven_adj, hodd_col, heven_col, hodd_c2, heven_c2⟩
  have hC₂r : C₂.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₂ c).mpr hC₂
  refine ⟨hC₁, hC₂r, ?_, ?_, hodd_adj, heven_adj, hodd_col, heven_col, ?_, ?_⟩
  · simpa using hdisj
  · simpa using hadj
  · simpa using hodd_c2
  · simpa using heven_c2

theorem ColorDominates.reverse_left {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : ColorDominates G c C₁ C₂) : ColorDominates G c C₁.reverse C₂ :=
  h.elim (fun hb ↦ Or.inl hb.reverse_left) (fun hr ↦ Or.inr hr.reverse_left)

theorem ColorDominates.reverse_right {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : ColorDominates G c C₁ C₂) : ColorDominates G c C₁ C₂.reverse :=
  h.elim (fun hb ↦ Or.inl hb.reverse_right) (fun hr ↦ Or.inr hr.reverse_right)

theorem DominatesWithColor.exists_firstEdge_color {G : Graph α β} {c : G.TwoEdgeColoring}
    {γ : EdgeColor} {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h : DominatesWithColor G c γ C₁ C₂) :
    ∃ D₁ : G.Walk x₁ x₁, ∃ hD₁ : D₁.IsAlternatingCycle c,
      D₁.vertexSet = C₁.vertexSet ∧ D₁.length = C₁.length ∧
      DominatesWithColor G c γ D₁ C₂ ∧
      c ⟨D₁.cycEdge hD₁.isCycle.not_nil 0,
        (D₁.isLink_cycEdge hD₁.isCycle.not_nil 0).edge_mem⟩ = γ := by
  have hC₁ := h.1
  by_cases hc0 : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ = γ
  · exact ⟨C₁, hC₁, rfl, rfl, h, hc0⟩
  · have hC₁r : C₁.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₁ c).mpr hC₁
    refine ⟨C₁.reverse, hC₁r, by simp, by simp, h.reverse_left, ?_⟩
    have he0 : C₁.reverse.cycEdge hC₁r.isCycle.not_nil 0 =
        C₁.cycEdge hC₁.isCycle.not_nil (-1) := by
      simpa using C₁.cycEdge_reverse hC₁.isCycle.not_nil hC₁r.isCycle.not_nil 0
    have hc0' := C₁.color_cycEdge hC₁ 0
    have hc1' := C₁.color_cycEdge hC₁ (-1)
    have hsub0 : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
        (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ =
        C₁.firstColor c hC₁.isCycle.not_nil := by simpa using hc0'
    have hsub1 : c ⟨C₁.cycEdge hC₁.isCycle.not_nil (-1),
        (C₁.isLink_cycEdge hC₁.isCycle.not_nil (-1)).edge_mem⟩ =
        (C₁.firstColor c hC₁.isCycle.not_nil).flip := by
      have hodd : ¬ Even (-1 : ℤ) := by decide
      simpa [hodd] using hc1'
    have hcol_rev : c ⟨C₁.reverse.cycEdge hC₁r.isCycle.not_nil 0,
        (C₁.reverse.isLink_cycEdge hC₁r.isCycle.not_nil 0).edge_mem⟩ =
        c ⟨C₁.cycEdge hC₁.isCycle.not_nil (-1),
          (C₁.isLink_cycEdge hC₁.isCycle.not_nil (-1)).edge_mem⟩ :=
      congrArg c (Subtype.ext he0)
    rw [hcol_rev, hsub1, ← hsub0]
    have := EdgeColor.ne_iff_eq_flip.mp hc0
    rw [this, EdgeColor.flip_flip]

end ColorDomination

end Papers.arxiv_1810_04372
