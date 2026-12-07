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

public import Papers.arxiv_1810_04372.Merge

import Mathlib.Algebra.Ring.Int.Parity

/-!
# Parallel Cross-Edges and Complete Cross-Adjacency Between Alternating Cycles

This module proves Lemma 6 (`parallel_edges_or_merge_of_isAppropriatelyLabelled`,
`parallel_edges_or_merge`), parallel cross-edge propagation (`parallel_step_of_no_merge`,
`parallel_chain_of_no_merge`), Corollary 7 (`merge_or_complete_cross_edges`), and
parity-indexed cross-edge color periodicity (`parallel_even_parity_color`,
`parallel_odd_parity_color`) for `arXiv:1810.04372` under standard Lean axioms.

## Main declarations

- **Parallel cross-edges (`Papers.arxiv_1810_04372`)**:
  `parallel_edges_or_merge_of_isAppropriatelyLabelled`, `parallel_edges_or_merge`,
  `parallel_step_of_no_merge`, `parallel_chain_of_no_merge`.
- **Cross-adjacency dichotomy and color periodicity (`Papers.arxiv_1810_04372`)**:
  `merge_or_complete_cross_edges`, `parallel_even_parity_color`, `parallel_odd_parity_color`.

## Source correspondence

- `arXiv:1810.04372`, Section 2 (Lemma 6, lines 125–241):
  `parallel_edges_or_merge_of_isAppropriatelyLabelled`, `parallel_edges_or_merge`,
  `parallel_step_of_no_merge`, `parallel_chain_of_no_merge`.
- `arXiv:1810.04372`, Section 2 (Corollary 7, lines 243–267 and 297):
  `merge_or_complete_cross_edges`, `parallel_even_parity_color`, `parallel_odd_parity_color`.

## Formalization notes

Lemma 6 and Corollary 7 (`arXiv:1810.04372`, lines 125–128 and 243–249) leave vertex disjointness
$V(C_1) \cap V(C_2) = \emptyset$ implicit (sharpness witnessed in
`Papers.arxiv_1810_04372.OverlappingCounterexample`); all statements here include explicit
`Disjoint C₁.vertexSet C₂.vertexSet` and hold for all even cycle lengths $\ge 2$ in multigraphs.
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

universe u v

section CrossEdges

variable {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring}

/-! ### Cyclic vertex helpers, monochromatic `2`-path shortcuts, and good-pair refutations -/

private abbrev HasMerge {x₁ x₂ : α} (c : G.TwoEdgeColoring) (C₁ : G.Walk x₁ x₁)
    (C₂ : G.Walk x₂ x₂) : Prop :=
  ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet

private abbrev cycEdgeColor {x : α} (c : G.TwoEdgeColoring) {C : G.Walk x x}
    (hC : C.IsAlternatingCycle c) (i : ℤ) : EdgeColor :=
  c ⟨C.cycEdge hC.isCycle.not_nil i, (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩

private lemma color_eq_of_val_eq {e₁ e₂ : β} {h₁ : e₁ ∈ E(G)} {h₂ : e₂ ∈ E(G)} (heq : e₁ = e₂) :
    c ⟨e₁, h₁⟩ = c ⟨e₂, h₂⟩ := congrArg c (Subtype.ext heq)

private lemma color_eq_of_cycEdge_eq {x : α} {C : G.Walk x x} (hC : ¬ C.Nil) {e : β}
    {he : e ∈ E(G)} {i : ℤ} (heq : e = C.cycEdge hC i) :
    c ⟨e, he⟩ = c ⟨C.cycEdge hC i, (C.isLink_cycEdge hC i).edge_mem⟩ :=
  congrArg c (Subtype.ext heq)

private lemma cycVert_eq_of_sub_eq_mul {x : α} (C : G.Walk x x) {a b q : ℤ}
    (h : a - b = (C.length : ℤ) * q) : C.cycVert a = C.cycVert b := by
  rw [← C.cycVert_emod a, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (h ▸ Int.mul_emod_right _ _),
    C.cycVert_emod]

private lemma exists_nat_lt_cycVert_add_eq {x : α} (C : G.Walk x x) (hpos : 0 < C.length)
    (a k : ℤ) : ∃ r : ℕ, r < C.length ∧ C.cycVert (a + r) = C.cycVert k := by
  let r : ℕ := ((k - a) % (C.length : ℤ)).toNat
  have hr_eq : (r : ℤ) = (k - a) % (C.length : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨r, by have := Int.emod_lt_of_pos (k - a) (by omega : (0 : ℤ) < C.length); omega, ?_⟩
  have hmod : (a + r) % (C.length : ℤ) = k % (C.length : ℤ) := by
    rw [hr_eq, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]; congr 1; omega
  rw [← C.cycVert_emod, hmod, C.cycVert_emod]

private lemma cycVert_ne_of_abs_sub_lt {x : α} {C : G.Walk x x} (hC : C.IsCycle) {i j : ℤ}
    (hne : i ≠ j := by omega) (hlo : -(C.length : ℤ) < i - j := by omega)
    (hhi : i - j < C.length := by omega) : C.cycVert i ≠ C.cycVert j := fun heq ↦ by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ((C.cycVert_eq_iff_emod_eq hC i j).mp heq))
  rcases Int.lt_trichotomy q 0 with hneg | rfl | hpos
  · have := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (by omega : (0 : ℤ) ≤ C.length); omega
  · omega
  · have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) (by omega : (0 : ℤ) ≤ C.length); omega

private lemma cycVert_ne_of_disjoint {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (i j : ℤ) :
    C₁.cycVert i ≠ C₂.cycVert j := fun h ↦
  Set.disjoint_left.mp hdisj (C₁.mem_vertexSet_cycVert i) (h ▸ C₂.mem_vertexSet_cycVert j)

private lemma adj_c1_c1_c2 (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁}
    {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    {i i' j : ℤ} {e₁ e₂ : β} (h₁ : G.IsLink e₁ (C₁.cycVert i) (C₁.cycVert i'))
    (h₂ : G.IsLink e₂ (C₁.cycVert i') (C₂.cycVert j))
    (hcol : c ⟨e₁, h₁.edge_mem⟩ = c ⟨e₂, h₂.edge_mem⟩) (hne : i ≠ i' := by omega)
    (hlo : -(C₁.length : ℤ) < i - i' := by omega) (hhi : i - i' < C₁.length := by omega) :
    G.Adj (C₁.cycVert i) (C₂.cycVert j) :=
  hclosed.adj_of_two_edges h₁ h₂ (cycVert_ne_of_abs_sub_lt hC₁.isCycle hne hlo hhi)
    (cycVert_ne_of_disjoint hdisj i' j) (cycVert_ne_of_disjoint hdisj i j) hcol

private lemma adj_c1_c2_c2 (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁}
    {C₂ : G.Walk x₂ x₂} (hC₂ : C₂.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    {i j j' : ℤ} {e₁ e₂ : β} (h₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert j))
    (h₂ : G.IsLink e₂ (C₂.cycVert j) (C₂.cycVert j'))
    (hcol : c ⟨e₁, h₁.edge_mem⟩ = c ⟨e₂, h₂.edge_mem⟩) (hne : j ≠ j' := by omega)
    (hlo : -(C₂.length : ℤ) < j - j' := by omega) (hhi : j - j' < C₂.length := by omega) :
    G.Adj (C₁.cycVert i) (C₂.cycVert j') :=
  hclosed.adj_of_two_edges h₁ h₂ (cycVert_ne_of_disjoint hdisj i j)
    (cycVert_ne_of_abs_sub_lt hC₂.isCycle hne hlo hhi) (cycVert_ne_of_disjoint hdisj i j') hcol

private lemma adj_c1_c2_c1 (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁}
    {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    {i j i' : ℤ} {e₁ e₂ : β} (h₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert j))
    (h₂ : G.IsLink e₂ (C₂.cycVert j) (C₁.cycVert i'))
    (hcol : c ⟨e₁, h₁.edge_mem⟩ = c ⟨e₂, h₂.edge_mem⟩) (hne : i ≠ i' := by omega)
    (hlo : -(C₁.length : ℤ) < i - i' := by omega) (hhi : i - i' < C₁.length := by omega) :
    G.Adj (C₁.cycVert i) (C₁.cycVert i') :=
  hclosed.adj_of_two_edges h₁ h₂ (cycVert_ne_of_disjoint hdisj i j)
    (cycVert_ne_of_disjoint hdisj i' j).symm (cycVert_ne_of_abs_sub_lt hC₁.isCycle hne hlo hhi) hcol

private lemma cycEdge_color_of_zero {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {γ : EdgeColor} (h0 : cycEdgeColor c hC 0 = γ) (i : ℤ) :
    c ⟨C.cycEdge hC.isCycle.not_nil i, (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ =
      if Even i then γ else γ.flip := by
  have hc0 := C.color_cycEdge hC 0; simp only [Even.zero, ↓reduceIte] at hc0
  simpa [hc0.symm.trans h0] using C.color_cycEdge hC i

private lemma cycEdgeColor_of_even {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {γ : EdgeColor} (h0 : cycEdgeColor c hC 0 = γ) {i : ℤ} (hi : Even i := by decide) :
    cycEdgeColor c hC i = γ := by simpa [hi] using cycEdge_color_of_zero hC h0 i

private lemma cycEdgeColor_of_odd {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {γ : EdgeColor} (h0 : cycEdgeColor c hC 0 = γ) {i : ℤ} (hi : ¬ Even i := by decide) :
    cycEdgeColor c hC i = γ.flip := by simpa [hi] using cycEdge_color_of_zero hC h0 i

private lemma cycEdgeColor_sub_one {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c) (k : ℤ) :
    cycEdgeColor c hC (k - 1) = (cycEdgeColor c hC k).flip := by
  simp only [cycEdgeColor, C.color_cycEdge hC]
  by_cases hk : Even k <;> simp [hk]

private lemma cycEdgeColor_add_one {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c) (k : ℤ) :
    cycEdgeColor c hC (k + 1) = (cycEdgeColor c hC k).flip := by
  simpa [add_sub_cancel_right] using
    (congrArg EdgeColor.flip (cycEdgeColor_sub_one hC (k + 1))).symm

private lemma cycEdgeColor_reverse {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    (hCr : C.reverse.IsAlternatingCycle c) (i : ℤ) :
    cycEdgeColor c hCr i = (cycEdgeColor c hC (-i)).flip := by
  have heq : C.reverse.cycEdge hCr.isCycle.not_nil i = C.cycEdge hC.isCycle.not_nil (-i - 1) := by
    rw [C.cycEdge_reverse hC.isCycle.not_nil hCr.isCycle.not_nil i]; congr 1; omega
  exact (color_eq_of_cycEdge_eq _ heq).trans (cycEdgeColor_sub_one hC (-i))

private lemma no_merge_symm {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hno : ¬ HasMerge c C₁ C₂) : ¬ HasMerge c C₂ C₁ :=
  fun ⟨z, M, hM, hMV⟩ ↦ hno ⟨z, M, hM, hMV.trans (Set.union_comm _ _)⟩

private lemma no_good_pair_same {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno : ¬ HasMerge c C₁ C₂) {i j : ℤ}
    {δ : EdgeColor} (hci : cycEdgeColor c hC₁ i = δ) (hcj : cycEdgeColor c hC₂ j = δ) {e₁ e₂ : β}
    (h₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert j))
    (h₂ : G.IsLink e₂ (C₂.cycVert (j + 1)) (C₁.cycVert (i + 1)))
    (hc₁ : c ⟨e₁, h₁.edge_mem⟩ = δ) (hc₂ : c ⟨e₂, h₂.edge_mem⟩ = δ) : False :=
  let ⟨z, M, hM, hMV, _⟩ := exists_merge_of_isGoodPair ((isGoodPair_iff G c C₁ C₂).mpr
    ⟨hC₁, hC₂, hdisj, i, j, δ, ⟨hci, hcj⟩, Or.inl ⟨⟨e₁, h₁, hc₁⟩, ⟨e₂, h₂, hc₂⟩⟩⟩)
  hno ⟨z, M, hM, hMV⟩

private lemma no_good_pair_cross {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno : ¬ HasMerge c C₁ C₂) {i j : ℤ}
    {δ : EdgeColor} (hci : cycEdgeColor c hC₁ i = δ) (hcj : cycEdgeColor c hC₂ j = δ) {e₁ e₂ : β}
    (h₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert (j + 1)))
    (h₂ : G.IsLink e₂ (C₂.cycVert j) (C₁.cycVert (i + 1)))
    (hc₁ : c ⟨e₁, h₁.edge_mem⟩ = δ) (hc₂ : c ⟨e₂, h₂.edge_mem⟩ = δ) : False :=
  let ⟨z, M, hM, hMV, _⟩ := exists_merge_of_isGoodPair ((isGoodPair_iff G c C₁ C₂).mpr
    ⟨hC₁, hC₂, hdisj, i, j, δ, ⟨hci, hcj⟩, Or.inr ⟨⟨e₁, h₁, hc₁⟩, ⟨e₂, h₂, hc₂⟩⟩⟩)
  hno ⟨z, M, hM, hMV⟩

/-! ### Cycle concatenation and index permutation for Cases 1 and 2 -/

private lemma exists_merge_of_concat {x₁ x₂ : α} {A : G.Walk x₁ x₁} {B : G.Walk x₂ x₂}
    (hA : A.IsAlternatingCycle c) (hB : B.IsAlternatingCycle c)
    (hdisj : Disjoint A.vertexSet B.vertexSet) (δ : EdgeColor) (vA vB : ℕ → α) (eA eB : ℕ → β)
    (hvA_mem : ∀ s < A.length, vA s ∈ A.vertexSet) (hvB_mem : ∀ s < B.length, vB s ∈ B.vertexSet)
    (hvA_inj : ∀ {a b}, a < A.length → b < A.length → vA a = vA b → a = b)
    (hvB_inj : ∀ {a b}, a < B.length → b < B.length → vB a = vB b → a = b)
    (hvA_surj : ∀ z ∈ A.vertexSet, ∃ s < A.length, vA s = z)
    (hvB_surj : ∀ z ∈ B.vertexSet, ∃ s < B.length, vB s = z)
    (heA : ∀ s < A.length, ∃ hl : G.IsLink (eA s) (vA s)
        (if s + 1 < A.length then vA (s + 1) else vB 0),
      c ⟨eA s, hl.edge_mem⟩ = if Even s then δ else δ.flip)
    (heB : ∀ s < B.length, ∃ hl : G.IsLink (eB s) (vB s)
        (if s + 1 < B.length then vB (s + 1) else vA 0),
      c ⟨eB s, hl.edge_mem⟩ = if Even s then δ else δ.flip) : HasMerge c A B := by
  have hA2 := hA.two_le_length; have hB2 := hB.two_le_length
  have hA_ev := hA.even_length; have hnm_ev := hA_ev.add hB.even_length
  let v : Fin (A.length + B.length) → α := fun t ↦
    if t.val < A.length then vA t.val else vB (t.val - A.length)
  let e : Fin (A.length + B.length) → β := fun t ↦
    if t.val < A.length then eA t.val else eB (t.val - A.length)
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    dsimp only [v] at hab; split_ifs at hab with ha hb hb
    · exact Fin.ext (hvA_inj ha hb hab)
    · exact (Set.disjoint_left.mp hdisj (hvA_mem _ ha) (hab ▸ hvB_mem _ (by omega))).elim
    · exact (Set.disjoint_left.mp hdisj (hvA_mem _ hb) (hab.symm ▸ hvB_mem _ (by omega))).elim
    · have := hvB_inj (by omega) (by omega) hab; exact Fin.ext (by omega)
  have hspec : ∀ t : Fin (A.length + B.length),
      ∃ hl : G.IsLink (e t) (v t)
          (v ⟨(t.val + 1) % (A.length + B.length), Nat.mod_lt _ (by omega)⟩),
        c ⟨e t, hl.edge_mem⟩ = if Even t.val then δ else δ.flip := fun t ↦ by
    let nxt : Fin (A.length + B.length) :=
      ⟨(t.val + 1) % (A.length + B.length), Nat.mod_lt _ (by omega)⟩
    change ∃ hl : G.IsLink (e t) (v t) (v nxt), _
    by_cases ht : t.val < A.length
    · obtain ⟨hl, hcol⟩ := heA t.val ht
      have hnxt_v : v nxt = if t.val + 1 < A.length then vA (t.val + 1) else vB 0 := by
        dsimp only [v]; rw [show nxt.val = t.val + 1 from Nat.mod_eq_of_lt (by omega)]
        split_ifs with h1 <;> [rfl; exact congrArg vB (by omega)]
      have hed : e t = eA t.val := by simp [e, ht]
      exact ⟨by simpa [e, v, ht, hnxt_v] using hl, (color_eq_of_val_eq hed).trans hcol⟩
    · obtain ⟨hl, hcol⟩ := heB (t.val - A.length) (by omega)
      have hnxt_v : v nxt =
          if t.val - A.length + 1 < B.length then vB (t.val - A.length + 1) else vA 0 := by
        dsimp only [v]
        by_cases h1 : t.val - A.length + 1 < B.length
        · rw [show nxt.val = t.val + 1 from Nat.mod_eq_of_lt (by omega),
            ite_eq_right (by omega), ite_eq_left h1]; congr 1; omega
        · have hnv : nxt.val = 0 := by
            change (t.val + 1) % _ = _; rw [show t.val + 1 = A.length + B.length by omega]
            exact Nat.mod_self _
          rw [hnv, ite_eq_left (by omega), ite_eq_right h1]
      have hed : e t = eB (t.val - A.length) := by simp [e, ht]
      have hev : Even (t.val - A.length) ↔ Even t.val := by
        conv_rhs => rw [show t.val = (t.val - A.length) + A.length by omega]
        simp [Nat.even_add, hA_ev]
      exact ⟨by simpa [e, v, ht, hnxt_v] using hl,
        (color_eq_of_val_eq hed).trans (hcol.trans (by simp [hev]))⟩
  obtain ⟨M, hM, _, hM_vset, _, _⟩ := exists_isAlternatingCycle_of_fin hnm_ev (by omega) δ v
    hv_inj e (fun t ↦ (hspec t).1) (fun t ↦ (hspec t).2)
  refine ⟨_, M, hM, hM_vset.trans ?_⟩
  ext z; simp only [Set.mem_range, Set.mem_union]; constructor
  · rintro ⟨t, rfl⟩; dsimp only [v]; split_ifs with ht
    · exact Or.inl (hvA_mem _ ht)
    · exact Or.inr (hvB_mem _ (by omega))
  · rintro (hz | hz)
    · obtain ⟨s, hs, rfl⟩ := hvA_surj z hz; exact ⟨⟨s, by omega⟩, by simp [v, hs]⟩
    · obtain ⟨s, hs, rfl⟩ := hvB_surj z hz
      exact ⟨⟨A.length + s, by omega⟩, by dsimp [v]; rw [ite_eq_right (by omega)]; congr 1; omega⟩

private def case1Idx (n s : ℕ) : ℤ :=
  if s < n - 2 then (2 + s : ℤ) else if s = n - 2 then 1 else 0

private lemma cycVert_case1Idx_inj {x : α} {C : G.Walk x x} (hC : C.IsCycle)
    (hn : 4 ≤ C.length) {a b : ℕ} (ha : a < C.length) (hb : b < C.length)
    (hab : C.cycVert (case1Idx C.length a) = C.cycVert (case1Idx C.length b)) : a = b := by
  have hmod := (C.cycVert_eq_iff_emod_eq hC _ _).mp hab
  have hem : ∀ {s : ℕ}, s < C.length → case1Idx C.length s % (C.length : ℤ) =
      if s < C.length - 2 then (2 + s : ℤ) else if s = C.length - 2 then 1 else 0 := by
    intro s hs; simp only [case1Idx]; split_ifs <;> exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hem ha, hem hb] at hmod; split_ifs at hmod <;> omega

private lemma mem_range_case1Idx {x : α} {C : G.Walk x x} (hn : 4 ≤ C.length)
    {z : α} (hz : z ∈ C.vertexSet) :
    ∃ s < C.length, C.cycVert (case1Idx C.length s) = z := by
  rw [← C.range_cycVert_eq_vertexSet] at hz; obtain ⟨k, rfl⟩ := hz
  obtain ⟨r, hr_lt, hcr⟩ := exists_nat_lt_cycVert_add_eq C (by omega) 0 k
  rw [zero_add] at hcr; rw [← hcr]
  by_cases hr0 : r = 0
  · exact ⟨C.length - 1, by omega, by simp [case1Idx, show ¬ C.length - 1 < C.length - 2 by omega,
      show C.length - 1 ≠ C.length - 2 by omega, hr0]⟩
  · by_cases hr1 : r = 1
    · exact ⟨C.length - 2, by omega, by simp [case1Idx, hr1]⟩
    · exact ⟨r - 2, by omega, by rw [case1Idx, ite_eq_left (by omega)]; congr 1; omega⟩

private def case1Edge {x : α} (C : G.Walk x x) (hC : ¬ C.Nil) (ec e_out : β) (s : ℕ) : β :=
  if s < C.length - 3 then C.cycEdge hC (2 + s)
  else if s = C.length - 3 then ec else if s = C.length - 2 then C.cycEdge hC 0 else e_out

private lemma case1Edge_spec {x w : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    (hn : 4 ≤ C.length) {γ : EdgeColor} (hc0 : cycEdgeColor c hC 0 = γ) {ec e_out : β}
    (hec : G.IsLink ec (C.cycVert (-1)) (C.cycVert 1)) (hcec : c ⟨ec, hec.edge_mem⟩ = γ.flip)
    (he_out : G.IsLink e_out (C.cycVert 0) w) (hce_out : c ⟨e_out, he_out.edge_mem⟩ = γ.flip)
    {s : ℕ} (hs : s < C.length) :
    ∃ hl : G.IsLink (case1Edge C hC.isCycle.not_nil ec e_out s) (C.cycVert (case1Idx C.length s))
        (if s + 1 < C.length then C.cycVert (case1Idx C.length (s + 1)) else w),
      c ⟨case1Edge C hC.isCycle.not_nil ec e_out s, hl.edge_mem⟩ =
        if Even s then γ else γ.flip := by
  have hn_even : Even C.length := hC.even_length
  let ce := case1Edge C hC.isCycle.not_nil ec e_out
  change ∃ hl : G.IsLink (ce s) _ _, c ⟨ce s, hl.edge_mem⟩ = _
  by_cases hs3 : s < C.length - 3
  · have hed : ce s = C.cycEdge hC.isCycle.not_nil (2 + s) := by
      dsimp [ce]; rw [case1Edge, ite_eq_left hs3]
    refine ⟨?_, (color_eq_of_cycEdge_eq _ hed).trans ?_⟩
    · rw [hed, ite_eq_left (by omega), case1Idx, ite_eq_left (by omega), case1Idx,
        ite_eq_left (by omega), show (2 : ℤ) + ((s + 1 : ℕ) : ℤ) = (2 + (s : ℤ)) + 1 by omega]
      exact C.isLink_cycEdge hC.isCycle.not_nil _
    · rw [cycEdge_color_of_zero hC hc0 (2 + s)]; simp [Int.even_add, show Even (2 : ℤ) by decide]
  · by_cases hseq3 : s = C.length - 3
    · have hed : ce s = ec := by dsimp [ce]; rw [case1Edge, ite_eq_right hs3, ite_eq_left hseq3]
      have hodd : ¬ Even s := by obtain ⟨k, hk⟩ := hn_even; intro ⟨r, hr⟩; omega
      refine ⟨?_, (color_eq_of_val_eq hed).trans (hcec.trans (ite_eq_right hodd).symm)⟩
      rw [hed, ite_eq_left (by omega), hseq3, case1Idx, ite_eq_left (by omega), case1Idx,
        ite_eq_right (by omega), ite_eq_left (by omega),
        cycVert_eq_of_sub_eq_mul C (b := -1) (q := 1) (by omega)]
      exact hec
    · by_cases hseq2 : s = C.length - 2
      · have hed : ce s = C.cycEdge hC.isCycle.not_nil 0 := by
          dsimp [ce]; rw [case1Edge, ite_eq_right hs3, ite_eq_right hseq3, ite_eq_left hseq2]
        have hev : Even s := by obtain ⟨k, hk⟩ := hn_even; exact ⟨k - 1, by omega⟩
        refine ⟨?_, (color_eq_of_val_eq hed).trans (hc0.trans (ite_eq_left hev).symm)⟩
        rw [hed, ite_eq_left (by omega), hseq2, case1Idx, ite_eq_right (by omega),
          ite_eq_left rfl, case1Idx, ite_eq_right (by omega), ite_eq_right (by omega)]
        simpa using (C.isLink_cycEdge hC.isCycle.not_nil 0).symm
      · have hed : ce s = e_out := by
          dsimp [ce]; rw [case1Edge, ite_eq_right hs3, ite_eq_right hseq3, ite_eq_right hseq2]
        have hodd : ¬ Even s := by obtain ⟨k, hk⟩ := hn_even; intro ⟨r, hr⟩; omega
        refine ⟨?_, (color_eq_of_val_eq hed).trans (hce_out.trans (ite_eq_right hodd).symm)⟩
        rw [hed, ite_eq_right (by omega), case1Idx, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact he_out

/-! ### Case 2 of Lemma 6: merged cycle and adjacency consequence -/

private lemma exists_merge_case2 {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hn : 4 ≤ C₁.length) {γ : EdgeColor}
    (hc₁0 : cycEdgeColor c hC₁ 0 = γ) (hc₂0 : cycEdgeColor c hC₂ 0 = γ) {e₀ e₂₁ e₁₃ : β}
    (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0)) (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ)
    (he₂₁ : G.IsLink e₂₁ (C₁.cycVert 2) (C₂.cycVert 1)) (hce₂₁ : c ⟨e₂₁, he₂₁.edge_mem⟩ = γ)
    (he₁₃ : G.IsLink e₁₃ (C₁.cycVert 1) (C₁.cycVert 3)) (hce₁₃ : c ⟨e₁₃, he₁₃.edge_mem⟩ = γ) :
    HasMerge c C₁ C₂ := by
  have hm := hC₂.two_le_length; have hm_ev := hC₂.even_length
  have hC₁r : C₁.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C₁ c).mpr hC₁
  obtain ⟨R₁, hR₁, hR₁_len, hR₁_vset, hR₁_v, hR₁_e⟩ := hC₁r.exists_rotate (-2)
  have hnR : 4 ≤ R₁.length := by simpa [hR₁_len] using hn
  have hR_vert : ∀ k : ℤ, R₁.cycVert k = C₁.cycVert (2 - k) := fun k ↦ by
    rw [hR₁_v k, Walk.cycVert_reverse]; congr 1; omega
  have hcR0 : cycEdgeColor c hR₁ 0 = γ.flip := by
    have heq : R₁.cycEdge hR₁.isCycle.not_nil 0 = C₁.cycEdge hC₁.isCycle.not_nil 1 := by
      rw [hR₁_e 0, add_zero, C₁.cycEdge_reverse hC₁.isCycle.not_nil hC₁r.isCycle.not_nil (-2)]; rfl
    exact (color_eq_of_cycEdge_eq _ heq).trans (cycEdgeColor_of_odd hC₁ hc₁0)
  have hec_R : G.IsLink e₁₃ (R₁.cycVert (-1)) (R₁.cycVert 1) := by
    rw [hR_vert (-1), hR_vert 1]; simpa using he₁₃.symm
  have heo_R : G.IsLink e₂₁ (R₁.cycVert 0) (C₂.cycVert 1) := by rw [hR_vert 0]; simpa using he₂₁
  let eA : ℕ → β := fun s ↦ if s < C₂.length - 1 then C₂.cycEdge hC₂.isCycle.not_nil (1 + s) else e₀
  have hidx0 : case1Idx R₁.length 0 = 2 := by rw [case1Idx, ite_eq_left (by omega)]; rfl
  obtain ⟨z, M, hM, hMV⟩ := exists_merge_of_concat hC₂ hR₁
    (by simpa [hR₁_vset] using hdisj.symm) γ.flip
    (fun s ↦ C₂.cycVert (1 + s)) (fun s ↦ R₁.cycVert (case1Idx R₁.length s))
    eA (case1Edge R₁ hR₁.isCycle.not_nil e₁₃ e₂₁)
    (fun _ _ ↦ C₂.mem_vertexSet_cycVert _) (fun _ _ ↦ R₁.mem_vertexSet_cycVert _)
    (fun ha hb hab ↦ C₂.cycVert_add_nat_inj hC₂.isCycle 1 ha hb hab)
    (fun ha hb hab ↦ cycVert_case1Idx_inj hR₁.isCycle hnR ha hb hab)
    (fun z hz ↦ by
      rw [← C₂.range_cycVert_eq_vertexSet] at hz; obtain ⟨k, rfl⟩ := hz
      exact exists_nat_lt_cycVert_add_eq C₂ (by omega) 1 k)
    (fun _ hz ↦ mem_range_case1Idx hnR hz)
    (fun s hs ↦ by
      rw [EdgeColor.flip_flip]
      by_cases hs1 : s < C₂.length - 1
      · have hed : eA s = C₂.cycEdge hC₂.isCycle.not_nil (1 + s) := by simp [eA, hs1]
        refine ⟨?_, (color_eq_of_cycEdge_eq _ hed).trans ?_⟩
        · rw [hed, ite_eq_left (by omega),
            show (1 : ℤ) + ((s + 1 : ℕ) : ℤ) = (1 + (s : ℤ)) + 1 by omega]
          exact C₂.isLink_cycEdge hC₂.isCycle.not_nil _
        · rw [cycEdge_color_of_zero hC₂ hc₂0 (1 + s)]
          by_cases hs_ev : Even s <;> simp [Int.even_add, show ¬ Even (1 : ℤ) by decide, hs_ev]
      · have hed : eA s = e₀ := by simp [eA, hs1]
        have hodd : ¬ Even s := by obtain ⟨k, hk⟩ := hm_ev; intro ⟨r, hr⟩; omega
        refine ⟨?_, (color_eq_of_val_eq hed).trans (hce₀.trans (ite_eq_right hodd).symm)⟩
        rw [hed, ite_eq_right (by omega), hidx0, hR_vert 2, sub_self,
          cycVert_eq_of_sub_eq_mul C₂ (b := 0) (q := 1) (by omega)]
        exact he₀.symm)
    (fun s hs ↦ by
      simpa using case1Edge_spec hR₁ hnR hcR0 hec_R (by simpa using hce₁₃) heo_R
        (by simpa using hce₂₁) hs)
  exact ⟨z, M, hM, by simpa [hR₁_vset, Set.union_comm] using hMV⟩

private lemma adj_one_one_of_two_zero_same (hclosed : IsTwoMClosed G c) {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c)
    (hC₂ : C₂.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ HasMerge c C₁ C₂) (hn : 4 ≤ C₁.length) {γ : EdgeColor}
    (hc₁0 : cycEdgeColor c hC₁ 0 = γ) (hc₂0 : cycEdgeColor c hC₂ 0 = γ) {e₀ e₁₀ e₂₀ : β}
    (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0)) (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ)
    (he₁₀ : G.IsLink e₁₀ (C₁.cycVert 1) (C₂.cycVert 0)) (hce₁₀ : c ⟨e₁₀, he₁₀.edge_mem⟩ = γ.flip)
    (he₂₀ : G.IsLink e₂₀ (C₁.cycVert 2) (C₂.cycVert 0)) (hce₂₀ : c ⟨e₂₀, he₂₀.edge_mem⟩ = γ) :
    G.Adj (C₁.cycVert 1) (C₂.cycVert 1) := by
  have hm := hC₂.two_le_length
  have hc₁1 := cycEdgeColor_of_odd hC₁ hc₁0 (i := 1)
  have hc₁2 := cycEdgeColor_of_even hC₁ hc₁0 (i := 2)
  obtain ⟨e₂₁, he₂₁⟩ := adj_c1_c2_c2 hclosed hC₂ hdisj he₂₀
    (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0) (hce₂₀.trans hc₂0.symm)
  rcases EdgeColor.eq_or_eq_flip (c ⟨e₂₁, he₂₁.edge_mem⟩) γ with hce₂₁ | hce₂₁
  · obtain ⟨e₃₀, he₃₀⟩ := adj_c1_c1_c2 hclosed hC₁ hdisj
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 2).symm he₂₀ (hc₁2.trans hce₂₀.symm)
    have hce₃₀ : c ⟨e₃₀, he₃₀.edge_mem⟩ = γ.flip := EdgeColor.ne_iff_eq_flip.mp fun h ↦
      no_good_pair_cross hC₁ hC₂ hdisj hno_merge hc₁2 hc₂0 he₂₁ he₃₀.symm hce₂₁ h
    obtain ⟨e₁₃, he₁₃⟩ := adj_c1_c2_c1 hclosed hC₁ hdisj he₁₀ he₃₀.symm (hce₁₀.trans hce₃₀.symm)
    obtain ⟨e₃₁, he₃₁⟩ := adj_c1_c1_c2 hclosed hC₁ hdisj
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 2).symm he₂₁ (hc₁2.trans hce₂₁.symm)
    have hce₃₁ : c ⟨e₃₁, he₃₁.edge_mem⟩ = γ.flip := EdgeColor.ne_iff_eq_flip.mp fun h ↦
      no_good_pair_same hC₁ hC₂ hdisj hno_merge hc₁2 hc₂0 he₂₀ he₃₁.symm hce₂₀ h
    rcases EdgeColor.eq_or_eq_flip (c ⟨e₁₃, he₁₃.edge_mem⟩) γ with hce₁₃ | hce₁₃
    · exact (hno_merge (exists_merge_case2 hC₁ hC₂ hdisj hn hc₁0 hc₂0
        he₀ hce₀ he₂₁ hce₂₁ he₁₃ hce₁₃)).elim
    · exact adj_c1_c1_c2 hclosed hC₁ hdisj he₁₃ he₃₁ (hce₁₃.trans hce₃₁.symm)
  · exact adj_c1_c1_c2 hclosed hC₁ hdisj (C₁.isLink_cycEdge hC₁.isCycle.not_nil 1) he₂₁
      (hc₁1.trans hce₂₁.symm)

/-! ### Case 1 of Lemma 6: symmetric chord extraction and merged cycle -/

private lemma exists_chord_or_adj_one_one (hclosed : IsTwoMClosed G c) {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c)
    (hC₂ : C₂.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ HasMerge c C₁ C₂) (hn : 4 ≤ C₁.length) {γ : EdgeColor}
    (hc₁0 : cycEdgeColor c hC₁ 0 = γ) (hc₂0 : cycEdgeColor c hC₂ 0 = γ) {e₁₀ e₀₁ e₀₂ : β}
    (he₁₀ : G.IsLink e₁₀ (C₁.cycVert 1) (C₂.cycVert 0)) (hce₁₀ : c ⟨e₁₀, he₁₀.edge_mem⟩ = γ.flip)
    (he₀₁ : G.IsLink e₀₁ (C₁.cycVert 0) (C₂.cycVert 1)) (hce₀₁ : c ⟨e₀₁, he₀₁.edge_mem⟩ = γ.flip)
    (he₀₂ : G.IsLink e₀₂ (C₁.cycVert 0) (C₂.cycVert 2)) (hce₀₂ : c ⟨e₀₂, he₀₂.edge_mem⟩ = γ.flip) :
    G.Adj (C₁.cycVert 1) (C₂.cycVert 1) ∨
      ∃ (ec : β) (hec : G.IsLink ec (C₁.cycVert (-1)) (C₁.cycVert 1)),
        c ⟨ec, hec.edge_mem⟩ = γ.flip := by
  have hm := hC₂.two_le_length
  have hc₁_m1 := cycEdgeColor_of_odd hC₁ hc₁0 (i := -1)
  have hc₁_m2 := cycEdgeColor_of_even hC₁ hc₁0 (i := -2)
  have hc₂1 := cycEdgeColor_of_odd hC₂ hc₂0 (i := 1)
  have hl_m1 : G.IsLink (C₁.cycEdge hC₁.isCycle.not_nil (-1)) (C₁.cycVert (-1)) (C₁.cycVert 0) :=
    by simpa using C₁.isLink_cycEdge hC₁.isCycle.not_nil (-1)
  have hl_m2 : G.IsLink (C₁.cycEdge hC₁.isCycle.not_nil (-2)) (C₁.cycVert (-2)) (C₁.cycVert (-1)) :=
    by simpa using C₁.isLink_cycEdge hC₁.isCycle.not_nil (-2)
  obtain ⟨em₁₁, hem₁₁⟩ := adj_c1_c1_c2 hclosed hC₁ hdisj hl_m1 he₀₁ (hc₁_m1.trans hce₀₁.symm)
  have hcem₁₁ : c ⟨em₁₁, hem₁₁.edge_mem⟩ = γ :=
    (EdgeColor.eq_or_eq_flip _ γ).resolve_right fun h ↦
      no_good_pair_same hC₁ hC₂ hdisj hno_merge hc₁_m1 hc₂1 hem₁₁ (by simpa using he₀₂.symm) h hce₀₂
  obtain ⟨em₁₀, hem₁₀⟩ := adj_c1_c2_c2 hclosed hC₂ hdisj hem₁₁
    (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).symm (hcem₁₁.trans hc₂0.symm)
  have hch : G.Adj (C₁.cycVert 1) (C₂.cycVert 1) ∨ G.Adj (C₁.cycVert (-1)) (C₁.cycVert 1) := by
    rcases EdgeColor.eq_or_eq_flip (c ⟨em₁₀, hem₁₀.edge_mem⟩) γ with hcem₁₀ | hcem₁₀
    · obtain ⟨em₂₀, hem₂₀⟩ := adj_c1_c1_c2 hclosed hC₁ hdisj hl_m2 hem₁₀ (hc₁_m2.trans hcem₁₀.symm)
      have hcem₂₀ : c ⟨em₂₀, hem₂₀.edge_mem⟩ = γ.flip := EdgeColor.ne_iff_eq_flip.mp fun h ↦
        no_good_pair_same hC₁ hC₂ hdisj hno_merge hc₁_m2 hc₂0 hem₂₀ (by simpa using hem₁₁.symm) h
          hcem₁₁
      obtain ⟨em₂₁, hem₂₁⟩ := adj_c1_c1_c2 hclosed hC₁ hdisj hl_m2 hem₁₁ (hc₁_m2.trans hcem₁₁.symm)
      have hcem₂₁ : c ⟨em₂₁, hem₂₁.edge_mem⟩ = γ.flip := EdgeColor.ne_iff_eq_flip.mp fun h ↦
        no_good_pair_cross hC₁ hC₂ hdisj hno_merge hc₁_m2 hc₂0 hem₂₁ (by simpa using hem₁₀.symm) h
          hcem₁₀
      obtain ⟨em₂v₁, hem₂v₁⟩ := adj_c1_c2_c1 hclosed hC₁ hdisj hem₂₀ he₁₀.symm
        (hcem₂₀.trans hce₁₀.symm)
      rcases EdgeColor.eq_or_eq_flip (c ⟨em₂v₁, hem₂v₁.edge_mem⟩) γ with hcv | hcv
      · exact Or.inr (hclosed.adj_of_two_edges hl_m2.symm hem₂v₁
          (cycVert_ne_of_abs_sub_lt hC₁.isCycle) (cycVert_ne_of_abs_sub_lt hC₁.isCycle)
          (cycVert_ne_of_abs_sub_lt hC₁.isCycle) (hc₁_m2.trans hcv.symm))
      · exact Or.inl (adj_c1_c1_c2 hclosed hC₁ hdisj hem₂v₁.symm hem₂₁ (hcv.trans hcem₂₁.symm))
    · exact Or.inr (adj_c1_c2_c1 hclosed hC₁ hdisj hem₁₀ he₁₀.symm (hcem₁₀.trans hce₁₀.symm))
  rcases hch with hadj | ⟨ec, hec⟩
  · exact Or.inl hadj
  · rcases EdgeColor.eq_or_eq_flip (c ⟨ec, hec.edge_mem⟩) γ with hcec | hcec
    · exact Or.inl (adj_c1_c1_c2 hclosed hC₁ hdisj hec.symm hem₁₁ (hcec.trans hcem₁₁.symm))
    · exact Or.inr ⟨ec, hec, hcec⟩

private lemma exists_merge_case1 {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hn : 4 ≤ C₁.length) (hm : 4 ≤ C₂.length)
    {γ : EdgeColor} (hc₁0 : cycEdgeColor c hC₁ 0 = γ) (hc₂0 : cycEdgeColor c hC₂ 0 = γ)
    {e₀₂ e₂₀ ec₁ ec₂ : β}
    (he₀₂ : G.IsLink e₀₂ (C₁.cycVert 0) (C₂.cycVert 2)) (hce₀₂ : c ⟨e₀₂, he₀₂.edge_mem⟩ = γ.flip)
    (he₂₀ : G.IsLink e₂₀ (C₁.cycVert 2) (C₂.cycVert 0)) (hce₂₀ : c ⟨e₂₀, he₂₀.edge_mem⟩ = γ.flip)
    (hec₁ : G.IsLink ec₁ (C₁.cycVert (-1)) (C₁.cycVert 1)) (hcec₁ : c ⟨ec₁, hec₁.edge_mem⟩ = γ.flip)
    (hec₂ : G.IsLink ec₂ (C₂.cycVert (-1)) (C₂.cycVert 1))
    (hcec₂ : c ⟨ec₂, hec₂.edge_mem⟩ = γ.flip) : HasMerge c C₁ C₂ := by
  have h1 : case1Idx C₂.length 0 = 2 := by rw [case1Idx, ite_eq_left (by omega)]; rfl
  have h2 : case1Idx C₁.length 0 = 2 := by rw [case1Idx, ite_eq_left (by omega)]; rfl
  exact exists_merge_of_concat hC₁ hC₂ hdisj γ
    (fun s ↦ C₁.cycVert (case1Idx C₁.length s)) (fun s ↦ C₂.cycVert (case1Idx C₂.length s))
    (case1Edge C₁ hC₁.isCycle.not_nil ec₁ e₀₂) (case1Edge C₂ hC₂.isCycle.not_nil ec₂ e₂₀)
    (fun _ _ ↦ C₁.mem_vertexSet_cycVert _) (fun _ _ ↦ C₂.mem_vertexSet_cycVert _)
    (fun ha hb hab ↦ cycVert_case1Idx_inj hC₁.isCycle hn ha hb hab)
    (fun ha hb hab ↦ cycVert_case1Idx_inj hC₂.isCycle hm ha hb hab)
    (fun _ hz ↦ mem_range_case1Idx hn hz) (fun _ hz ↦ mem_range_case1Idx hm hz)
    (fun _ hs ↦ by rw [h1]; exact case1Edge_spec hC₁ hn hc₁0 hec₁ hcec₁ he₀₂ hce₀₂ hs)
    (fun _ hs ↦ by rw [h2]; exact case1Edge_spec hC₂ hm hc₂0 hec₂ hcec₂ he₂₀.symm hce₂₀ hs)

/-! ### Core step of Lemma 6 and parallel cross-edge propagation -/

private lemma adj_step_zero_of_no_merge (hclosed : IsTwoMClosed G c) {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c)
    (hC₂ : C₂.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ HasMerge c C₁ C₂) {γ : EdgeColor}
    (hc₁0 : cycEdgeColor c hC₁ 0 = γ) (hc₂0 : cycEdgeColor c hC₂ 0 = γ)
    {e₀ : β} (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0)) (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ) :
    G.Adj (C₁.cycVert 0) (C₂.cycVert 1) ∧
      G.Adj (C₂.cycVert 0) (C₁.cycVert 1) ∧ G.Adj (C₁.cycVert 1) (C₂.cycVert 1) := by
  have hn2 := hC₁.two_le_length; have hm2 := hC₂.two_le_length
  have hadj₀₁ := adj_c1_c2_c2 hclosed hC₂ hdisj he₀ (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0)
    (hce₀.trans hc₂0.symm)
  have hadj₁₀ := adj_c1_c1_c2 hclosed hC₁ hdisj (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).symm he₀
    (hc₁0.trans hce₀.symm)
  refine ⟨hadj₀₁, hadj₁₀.symm, ?_⟩
  obtain ⟨e₀₁, he₀₁⟩ := hadj₀₁; obtain ⟨e₁₀, he₁₀⟩ := hadj₁₀
  rcases EdgeColor.eq_or_eq_flip (c ⟨e₀₁, he₀₁.edge_mem⟩) γ with hce₀₁ | hce₀₁
  · exact adj_c1_c1_c2 hclosed hC₁ hdisj (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).symm he₀₁
      (hc₁0.trans hce₀₁.symm)
  rcases EdgeColor.eq_or_eq_flip (c ⟨e₁₀, he₁₀.edge_mem⟩) γ with hce₁₀ | hce₁₀
  · exact adj_c1_c2_c2 hclosed hC₂ hdisj he₁₀ (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0)
      (hce₁₀.trans hc₂0.symm)
  have hc₁1 := cycEdgeColor_of_odd hC₁ hc₁0 (i := 1)
  have hc₂1 := cycEdgeColor_of_odd hC₂ hc₂0 (i := 1)
  by_cases hn_eq2 : C₁.length = 2
  · have hl₁ := C₁.isLink_cycEdge hC₁.isCycle.not_nil 1
    rw [cycVert_eq_of_sub_eq_mul C₁ (a := 1 + 1) (b := 0) (q := 1) (by omega)] at hl₁
    exact adj_c1_c1_c2 hclosed hC₁ hdisj hl₁ he₀₁ (hc₁1.trans hce₀₁.symm)
  by_cases hm_eq2 : C₂.length = 2
  · have hl₂ := C₂.isLink_cycEdge hC₂.isCycle.not_nil 1
    rw [cycVert_eq_of_sub_eq_mul C₂ (a := 1 + 1) (b := 0) (q := 1) (by omega)] at hl₂
    exact adj_c1_c2_c2 hclosed hC₂ hdisj he₁₀ hl₂.symm (hce₁₀.trans hc₂1.symm)
  have hn4 : 4 ≤ C₁.length := by obtain ⟨k, hk⟩ := hC₁.even_length; omega
  have hm4 : 4 ≤ C₂.length := by obtain ⟨k, hk⟩ := hC₂.even_length; omega
  obtain ⟨e₂₀, he₂₀⟩ := adj_c1_c1_c2 hclosed hC₁ hdisj
    (C₁.isLink_cycEdge hC₁.isCycle.not_nil 1).symm he₁₀ (hc₁1.trans hce₁₀.symm)
  obtain ⟨e₀₂, he₀₂⟩ := adj_c1_c2_c2 hclosed hC₂ hdisj he₀₁
    (C₂.isLink_cycEdge hC₂.isCycle.not_nil 1) (hce₀₁.trans hc₂1.symm)
  rcases EdgeColor.eq_or_eq_flip (c ⟨e₂₀, he₂₀.edge_mem⟩) γ with hce₂₀ | hce₂₀
  · exact adj_one_one_of_two_zero_same hclosed hC₁ hC₂ hdisj hno_merge hn4 hc₁0 hc₂0
      he₀ hce₀ he₁₀ hce₁₀ he₂₀ hce₂₀
  rcases EdgeColor.eq_or_eq_flip (c ⟨e₀₂, he₀₂.edge_mem⟩) γ with hce₀₂ | hce₀₂
  · exact (adj_one_one_of_two_zero_same hclosed hC₂ hC₁ hdisj.symm (no_merge_symm hno_merge) hm4
      hc₂0 hc₁0 he₀.symm hce₀ he₀₁.symm hce₀₁ he₀₂.symm hce₀₂).symm
  rcases exists_chord_or_adj_one_one hclosed hC₁ hC₂ hdisj hno_merge hn4 hc₁0 hc₂0
      he₁₀ hce₁₀ he₀₁ hce₀₁ he₀₂ hce₀₂ with hadj | ⟨ec₁, hec₁, hcec₁⟩
  · exact hadj
  rcases exists_chord_or_adj_one_one hclosed hC₂ hC₁ hdisj.symm (no_merge_symm hno_merge) hm4
      hc₂0 hc₁0 he₀₁.symm hce₀₁ he₁₀.symm hce₁₀ he₂₀.symm hce₂₀ with hadj | ⟨ec₂, hec₂, hcec₂⟩
  · exact hadj.symm
  exact (hno_merge (exists_merge_case1 hC₁ hC₂ hdisj hn4 hm4 hc₁0 hc₂0
    he₀₂ hce₀₂ he₂₀ hce₂₀ hec₁ hcec₁ hec₂ hcec₂)).elim

/-- **Lemma 6** (label: `2`, `alternating-hamiltonian-cyclesR3-0-0-0.tex:125-128`,
appropriately-labelled base-vertex form): if `C₁` and `C₂` are vertex-disjoint alternating cycles
appropriately labelled at their base vertices in a `2`-`M`-closed multigraph, then either there
exists an alternating cycle with vertex set `C₁.vertexSet ∪ C₂.vertexSet`, or the cross edges
`[x₀, y₁]`, `[y₀, x₁]`, and `[x₁, y₁]` exist with `c[x₁, y₁] ≠ c[x₀, x₁]`. -/
theorem parallel_edges_or_merge_of_isAppropriatelyLabelled {α : Type u} {β : Type v}
    {G : Graph α β} {c : G.TwoEdgeColoring} (hclosed : IsTwoMClosed G c) {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (hlab : IsAppropriatelyLabelled G c C₁ C₂) :
    (∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) ∨
    (G.Adj (C₁.cycVert 0) (C₂.cycVert 1) ∧
      G.Adj (C₂.cycVert 0) (C₁.cycVert 1) ∧
      ∃ (e₁ : β) (he₁ : G.IsLink e₁ (C₁.cycVert 1) (C₂.cycVert 1)),
        ∃ (hC₁ : C₁.IsAlternatingCycle c),
          c ⟨e₁, he₁.edge_mem⟩ ≠
            c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
              (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩) := by
  by_cases hmerge : HasMerge c C₁ C₂
  · exact Or.inl hmerge
  · obtain ⟨hC₁, hC₂, hdisj, hc0_eq, e₀, he₀, hce₀⟩ :=
      (isAppropriatelyLabelled_iff G c C₁ C₂).mp hlab
    obtain ⟨hadj₀₁, hadj₁₀, e₁, he₁⟩ :=
      adj_step_zero_of_no_merge hclosed hC₁ hC₂ hdisj hmerge rfl hc0_eq.symm he₀ hce₀
    exact Or.inr ⟨hadj₀₁, hadj₁₀, e₁, he₁, hC₁, fun hcol ↦
      no_good_pair_same hC₁ hC₂ hdisj hmerge rfl hc0_eq.symm he₀ he₁.symm hce₀ hcol⟩

/-- In a `2`-`M`-closed multigraph, if two vertex-disjoint alternating cycles `C₁` and `C₂` admit
no merged alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet` and `[xᵢ, yⱼ]` has color `γ` matching
the cycle edges `[xᵢ, xᵢ₊₁]` and `[yⱼ, yⱼ₊₁]`, then `[xᵢ, yⱼ₊₁]`, `[yⱼ, xᵢ₊₁]`, and `[xᵢ₊₁, yⱼ₊₁]`
exist and every edge linking `xᵢ₊₁` and `yⱼ₊₁` has color `γ.flip`. -/
theorem parallel_step_of_no_merge {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) {i j : ℤ} {γ : EdgeColor}
    {e : β} (he : G.IsLink e (C₁.cycVert i) (C₂.cycVert j)) (hce : c ⟨e, he.edge_mem⟩ = γ)
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil i,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil i).edge_mem⟩ = γ)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil j,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil j).edge_mem⟩ = γ) :
    G.Adj (C₁.cycVert i) (C₂.cycVert (j + 1)) ∧
      G.Adj (C₂.cycVert j) (C₁.cycVert (i + 1)) ∧
      (∃ (e' : β) (he' : G.IsLink e' (C₁.cycVert (i + 1)) (C₂.cycVert (j + 1))),
        c ⟨e', he'.edge_mem⟩ = γ.flip) ∧
      (∀ (e' : β) (he' : G.IsLink e' (C₁.cycVert (i + 1)) (C₂.cycVert (j + 1))),
        c ⟨e', he'.edge_mem⟩ = γ.flip) := by
  obtain ⟨D₁, hD₁, _, hD₁_vset, hD₁_v, hD₁_e⟩ := hC₁.exists_rotate i
  obtain ⟨D₂, hD₂, _, hD₂_vset, hD₂_v, hD₂_e⟩ := hC₂.exists_rotate j
  have hcD₁ : cycEdgeColor c hD₁ 0 = γ := (color_eq_of_val_eq (by simpa using hD₁_e 0)).trans hc₁
  have hcD₂ : cycEdgeColor c hD₂ 0 = γ := (color_eq_of_val_eq (by simpa using hD₂_e 0)).trans hc₂
  obtain ⟨h01, h10, h11⟩ := adj_step_zero_of_no_merge hclosed hD₁ hD₂
    (by rwa [hD₁_vset, hD₂_vset]) (by simpa [HasMerge, hD₁_vset, hD₂_vset] using hno_merge)
    hcD₁ hcD₂ (by simpa [hD₁_v 0, hD₂_v 0] using he) hce
  rw [hD₁_v 0, hD₂_v 1, add_zero] at h01; rw [hD₂_v 0, hD₁_v 1, add_zero] at h10
  rw [hD₁_v 1, hD₂_v 1] at h11; obtain ⟨e₁, he₁⟩ := h11
  have hall : ∀ (e' : β) (he'' : G.IsLink e' (C₁.cycVert (i + 1)) (C₂.cycVert (j + 1))),
      c ⟨e', he''.edge_mem⟩ = γ.flip := fun e' he'' ↦ EdgeColor.ne_iff_eq_flip.mp fun h ↦
    no_good_pair_same hC₁ hC₂ hdisj hno_merge hc₁ hc₂ he he''.symm hce h
  exact ⟨h01, h10, ⟨e₁, he₁, hall e₁ he₁⟩, hall⟩

/-- **Lemma 6** (label: `2`, `alternating-hamiltonian-cyclesR3-0-0-0.tex:125-128`, indexed form):
for any cyclic indices `i, j` on vertex-disjoint alternating cycles `C₁` and `C₂` in a
`2`-`M`-closed multigraph with `c[xᵢ, xᵢ₊₁] = c[yⱼ, yⱼ₊₁] = c[xᵢ, yⱼ]`, either a merged
alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet` exists or the edges `[xᵢ, yⱼ₊₁]`, `[yⱼ, xᵢ₊₁]`,
and `[xᵢ₊₁, yⱼ₊₁]` exist with `c[xᵢ₊₁, yⱼ₊₁] ≠ c[xᵢ, yⱼ]`. -/
theorem parallel_edges_or_merge {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) {i j : ℤ} {e : β}
    (he : G.IsLink e (C₁.cycVert i) (C₂.cycVert j))
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil i,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil i).edge_mem⟩ = c ⟨e, he.edge_mem⟩)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil j,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil j).edge_mem⟩ = c ⟨e, he.edge_mem⟩) :
    (∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) ∨
    (G.Adj (C₁.cycVert i) (C₂.cycVert (j + 1)) ∧
      G.Adj (C₂.cycVert j) (C₁.cycVert (i + 1)) ∧
      ∃ (e' : β) (he' : G.IsLink e' (C₁.cycVert (i + 1)) (C₂.cycVert (j + 1))),
        c ⟨e', he'.edge_mem⟩ ≠ c ⟨e, he.edge_mem⟩) := by
  by_cases hmerge : HasMerge c C₁ C₂
  · exact Or.inl hmerge
  · obtain ⟨h01, h10, ⟨e', he', hce'⟩, _⟩ :=
      parallel_step_of_no_merge hclosed hC₁ hC₂ hdisj hmerge he rfl hc₁ hc₂
    exact Or.inr ⟨h01, h10, e', he', hce' ▸ EdgeColor.flip_ne_self _⟩

private lemma cycEdge_add_nat_color {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {i : ℤ} {γ : EdgeColor} (hci : cycEdgeColor c hC i = γ) (k : ℕ) :
    cycEdgeColor c hC (i + k) = if Even k then γ else γ.flip := by
  simp only [cycEdgeColor] at hci ⊢
  rw [← hci, C.color_cycEdge hC i, C.color_cycEdge hC (i + k)]
  by_cases hi : Even i <;> by_cases hk : Even k <;> simp [Int.even_add, hi, hk]

private lemma exists_pos_period_shift {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c) (k : ℤ) :
    ∃ m : ℕ, (∀ a : ℤ, C₁.cycVert (a + (m + 1 : ℕ)) = C₁.cycVert (a + k)) ∧
      (∀ b : ℤ, C₂.cycVert (b + (m + 1 : ℕ)) = C₂.cycVert (b + k)) ∧
      (Even (m + 1) ↔ Even k) := by
  let N : ℕ := C₁.length * C₂.length
  have hN_ge : 4 ≤ N := Nat.mul_le_mul hC₁.two_le_length hC₂.two_le_length
  have hN_ev : Even (N : ℤ) := by exact_mod_cast hC₁.even_length.mul_right C₂.length
  let rem : ℕ := (k % (N : ℤ)).toNat
  have hrem : (rem : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let r : ℕ := if rem = 0 then N else rem
  have hr_pos : 1 ≤ r := by simp only [r]; split_ifs <;> omega
  have hr_mod : (r : ℤ) % (N : ℤ) = k % (N : ℤ) := by
    simp only [r]; split_ifs with h0
    · rw [Int.emod_self, ← hrem, h0]; rfl
    · rw [hrem, Int.emod_emod_of_dvd _ (dvd_refl _)]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr_mod)
  have hN_mul : (N : ℤ) = (C₁.length : ℤ) * C₂.length := by exact_mod_cast rfl
  have hr_sub : ∀ a : ℤ, a + (r - 1 + 1 : ℕ) - (a + k) = (N : ℤ) * q :=
    fun a ↦ by rw [Nat.sub_add_cancel hr_pos]; omega
  refine ⟨r - 1, fun a ↦ cycVert_eq_of_sub_eq_mul C₁ (q := C₂.length * q)
      (by rw [hr_sub, hN_mul, mul_assoc]),
    fun b ↦ cycVert_eq_of_sub_eq_mul C₂ (q := C₁.length * q)
      (by rw [hr_sub, hN_mul, mul_comm (C₁.length : ℤ), mul_assoc]), ?_⟩
  rw [Nat.sub_add_cancel hr_pos, ← Int.even_natCast]
  simpa [Int.even_sub] using (hq ▸ hN_ev.mul_right q : Even ((r : ℤ) - k))

/-- Iterated parallel cross-edge propagation: under `IsTwoMClosed` and the absence of a merged
alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet`, an appropriately aligned cross edge at `(i, j)`
of color `γ` induces parallel cross edges at `(i + k, j + k)` of alternating color
`if Even k then γ else γ.flip` together with diagonal adjacencies at every step `k : ℕ`. -/
theorem parallel_chain_of_no_merge {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) {i j : ℤ} {γ : EdgeColor}
    {e : β} (he : G.IsLink e (C₁.cycVert i) (C₂.cycVert j)) (hce : c ⟨e, he.edge_mem⟩ = γ)
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil i,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil i).edge_mem⟩ = γ)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil j,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil j).edge_mem⟩ = γ) (k : ℕ) :
    G.Adj (C₁.cycVert (i + k)) (C₂.cycVert (j + k + 1)) ∧
      G.Adj (C₂.cycVert (j + k)) (C₁.cycVert (i + k + 1)) ∧
      (∃ (e' : β) (he' : G.IsLink e' (C₁.cycVert (i + k)) (C₂.cycVert (j + k))),
        c ⟨e', he'.edge_mem⟩ = if Even k then γ else γ.flip) ∧
      (∀ (e' : β) (he' : G.IsLink e' (C₁.cycVert (i + k)) (C₂.cycVert (j + k))),
        c ⟨e', he'.edge_mem⟩ = if Even k then γ else γ.flip) := by
  have hex_at : ∀ m : ℕ, ∃ (em : β) (hem : G.IsLink em (C₁.cycVert (i + m)) (C₂.cycVert (j + m))),
      c ⟨em, hem.edge_mem⟩ = if Even m then γ else γ.flip := fun m ↦ by
    induction m with
    | zero => exact ⟨e, by simpa using he, by simpa using hce⟩
    | succ m ih =>
        obtain ⟨em, hem, hcem⟩ := ih
        obtain ⟨_, _, ⟨e', he', hce'⟩, _⟩ := parallel_step_of_no_merge hclosed hC₁ hC₂ hdisj
          hno_merge hem hcem (cycEdge_add_nat_color hC₁ hc₁ m) (cycEdge_add_nat_color hC₂ hc₂ m)
        refine ⟨e', ?_, hce'.trans (by by_cases hm : Even m <;> simp [Nat.even_add_one, hm])⟩
        rwa [show i + ((m + 1 : ℕ) : ℤ) = i + (m : ℤ) + 1 by omega,
          show j + ((m + 1 : ℕ) : ℤ) = j + (m : ℤ) + 1 by omega]
  obtain ⟨ek, hek, hcek⟩ := hex_at k
  obtain ⟨h01, h10, _, _⟩ := parallel_step_of_no_merge hclosed hC₁ hC₂ hdisj hno_merge hek hcek
    (cycEdge_add_nat_color hC₁ hc₁ k) (cycEdge_add_nat_color hC₂ hc₂ k)
  obtain ⟨m, hi_m, hj_m, hev_m⟩ := exists_pos_period_shift hC₁ hC₂ k
  obtain ⟨em, hem, hcem⟩ := hex_at m
  obtain ⟨_, _, _, hall_m⟩ := parallel_step_of_no_merge hclosed hC₁ hC₂ hdisj hno_merge hem hcem
    (cycEdge_add_nat_color hC₁ hc₁ m) (cycEdge_add_nat_color hC₂ hc₂ m)
  refine ⟨h01, h10, ⟨ek, hek, hcek⟩, fun e' he' ↦ ?_⟩
  rw [hall_m e' (by
    rwa [show i + (m : ℤ) + 1 = i + (m + 1 : ℕ) by omega,
      show j + (m : ℤ) + 1 = j + (m + 1 : ℕ) by omega, hi_m i, hj_m j])]
  by_cases hm : Even m <;> simp [Nat.even_add_one, Int.even_natCast, hm] at hev_m ⊢ <;> simp [hev_m]

/-! ### Complete cross-adjacency dichotomy (Corollary 7) -/

private lemma adj_cycVert_succ_right_of_no_merge (hclosed : IsTwoMClosed G c) {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c)
    (hC₂ : C₂.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ HasMerge c C₁ C₂) {i j : ℤ} (hadj : G.Adj (C₁.cycVert i) (C₂.cycVert j)) :
    G.Adj (C₁.cycVert i) (C₂.cycVert (j + 1)) := by
  obtain ⟨e, he⟩ := hadj; let γ := c ⟨e, he.edge_mem⟩
  by_cases hcj : cycEdgeColor c hC₂ j = γ
  · have hm2 := hC₂.two_le_length
    exact adj_c1_c2_c2 hclosed hC₂ hdisj he (C₂.isLink_cycEdge hC₂.isCycle.not_nil j) hcj.symm
  · have hC₂r := (Walk.isAlternatingCycle_reverse C₂ c).mpr hC₂
    have hcC₂r : cycEdgeColor c hC₂r (-j) = γ := by
      rw [cycEdgeColor_reverse hC₂ hC₂r (-j), neg_neg, EdgeColor.ne_iff_eq_flip.mp hcj,
        EdgeColor.flip_flip]
    obtain ⟨D, hD, hD_vset, i', hi', hcD⟩ : ∃ (D : G.Walk x₁ x₁) (hD : D.IsAlternatingCycle c),
        D.vertexSet = C₁.vertexSet ∧
        ∃ i', D.cycVert i' = C₁.cycVert i ∧ cycEdgeColor c hD i' = γ := by
      by_cases hci : cycEdgeColor c hC₁ i = γ
      · exact ⟨C₁, hC₁, rfl, i, rfl, hci⟩
      · have hC₁r := (Walk.isAlternatingCycle_reverse C₁ c).mpr hC₁
        refine ⟨C₁.reverse, hC₁r, by simp, -i, by simp [Walk.cycVert_reverse], ?_⟩
        rw [cycEdgeColor_reverse hC₁ hC₁r (-i), neg_neg, EdgeColor.ne_iff_eq_flip.mp hci,
          EdgeColor.flip_flip]
    obtain ⟨m, hD_m, hC₂_m, _⟩ := exists_pos_period_shift hD hC₂r 0
    obtain ⟨_, hadj_step, _, _⟩ := parallel_chain_of_no_merge hclosed hD hC₂r
      (by simpa [hD_vset] using hdisj) (by simpa [hD_vset] using hno_merge)
      (by simpa [hi', Walk.cycVert_reverse] using he) rfl hcD hcC₂r m
    have hD_end : D.cycVert (i' + m + 1) = C₁.cycVert i := by
      simpa [show i' + (m : ℤ) + 1 = i' + (m + 1 : ℕ) by omega, hi'] using hD_m i'
    have hC₂_end : C₂.reverse.cycVert (-j + m) = C₂.cycVert (j + 1) := by
      simpa [show -j - 1 + ((m + 1 : ℕ) : ℤ) = -j + m by omega, Walk.cycVert_reverse,
        show -(-j - 1) = j + 1 by omega] using hC₂_m (-j - 1)
    rw [hD_end, hC₂_end] at hadj_step; exact hadj_step.symm

/-- **Corollary 7** (label: `3`, `alternating-hamiltonian-cyclesR3-0-0-0.tex:243-249`): if two
vertex-disjoint alternating cycles `C₁` and `C₂` in a `2`-`M`-closed multigraph have at least one
edge between them, then either there exists an alternating cycle with vertex set
`C₁.vertexSet ∪ C₂.vertexSet`, or every vertex of `C₁` is adjacent to every vertex of `C₂`. -/
theorem merge_or_complete_cross_edges {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} (hclosed : IsTwoMClosed G c) {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (hC₁ : C₁.IsAlternatingCycle c)
    (hC₂ : C₂.IsAlternatingCycle c) (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∃ u ∈ C₁.vertexSet, ∃ v ∈ C₂.vertexSet, G.Adj u v) :
    (∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) ∨
    (∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) := by
  by_cases hmerge : HasMerge c C₁ C₂
  · exact Or.inl hmerge
  · have hspread : ∀ {y₁ y₂ : α} {D₁ : G.Walk y₁ y₁} {D₂ : G.Walk y₂ y₂},
        D₁.IsAlternatingCycle c → D₂.IsAlternatingCycle c → Disjoint D₁.vertexSet D₂.vertexSet →
        ¬ HasMerge c D₁ D₂ → ∀ {u v₀ : α}, u ∈ D₁.vertexSet → v₀ ∈ D₂.vertexSet → G.Adj u v₀ →
        ∀ v ∈ D₂.vertexSet, G.Adj u v := by
      intro y₁ y₂ D₁ D₂ hD₁ hD₂ hdisjD hnoD u v₀ hu hv₀ huv₀ v hv
      rw [← D₁.range_cycVert_eq_vertexSet] at hu; rw [← D₂.range_cycVert_eq_vertexSet] at hv₀ hv
      obtain ⟨i, rfl⟩ := hu; obtain ⟨j₀, rfl⟩ := hv₀; obtain ⟨j, rfl⟩ := hv
      have hall_k : ∀ k : ℕ, G.Adj (D₁.cycVert i) (D₂.cycVert (j₀ + k)) := fun k ↦ by
        induction k with
        | zero => simpa using huv₀
        | succ k ih =>
            have hstep := adj_cycVert_succ_right_of_no_merge hclosed hD₁ hD₂ hdisjD hnoD ih
            rwa [show j₀ + (k : ℤ) + 1 = j₀ + ((k + 1 : ℕ) : ℤ) by omega] at hstep
      obtain ⟨r, _, hj_eq⟩ :=
        exists_nat_lt_cycVert_add_eq D₂ (Nat.zero_lt_of_lt hD₂.two_le_length) j₀ j
      exact hj_eq ▸ hall_k r
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hadj; refine Or.inr fun u hu v hv ↦ ?_
    have hu₀v : G.Adj u₀ v := hspread hC₁ hC₂ hdisj hmerge hu₀ hv₀ huv₀ v hv
    exact (hspread hC₂ hC₁ hdisj.symm (no_merge_symm hmerge) hv hu₀ hu₀v.symm u hu).symm

/-! ### Parity-indexed alternating cross-edge colors -/

private lemma parallel_even_parity_aligned {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0) {i j : ℤ} (hpar : Even i ↔ Even j) (k : ℤ)
    {e₁ e₂ : β} (he₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert j))
    (hce₁ : c ⟨e₁, he₁.edge_mem⟩ = cycEdgeColor c hC₁ i)
    (he₂ : G.IsLink e₂ (C₁.cycVert (i + k)) (C₂.cycVert (j + k))) :
    c ⟨e₂, he₂.edge_mem⟩ =
      if Even k then c ⟨e₁, he₁.edge_mem⟩ else (c ⟨e₁, he₁.edge_mem⟩).flip := by
  have hsame : ∀ {a b : ℤ}, (Even a ↔ Even b) → cycEdgeColor c hC₁ a = cycEdgeColor c hC₂ b :=
    fun hab ↦ by
      simp only [cycEdgeColor]
      rw [cycEdge_color_of_zero hC₁ rfl _, cycEdge_color_of_zero hC₂ hc0.symm _]; simp [hab]
  have hstep : ∀ {a b : ℤ} {e e' : β}, (Even a ↔ Even b) →
      (he : G.IsLink e (C₁.cycVert a) (C₂.cycVert b)) →
      c ⟨e, he.edge_mem⟩ = cycEdgeColor c hC₁ a →
      (he' : G.IsLink e' (C₁.cycVert (a + 1)) (C₂.cycVert (b + 1))) →
      c ⟨e', he'.edge_mem⟩ = cycEdgeColor c hC₁ (a + 1) :=
    fun hab he hce he' ↦ (EdgeColor.ne_iff_eq_flip.mp fun h ↦
      no_good_pair_same hC₁ hC₂ hdisj hno_merge rfl (hsame hab).symm he he'.symm hce h).trans
        (cycEdgeColor_add_one hC₁ _).symm
  have hnat : ∀ t : ℕ, ∀ {e' : β}
      (he' : G.IsLink e' (C₁.cycVert (i + (t + 1 : ℕ))) (C₂.cycVert (j + (t + 1 : ℕ)))),
      c ⟨e', he'.edge_mem⟩ = cycEdgeColor c hC₁ (i + (t + 1 : ℕ)) := fun t ↦ by
    induction t with
    | zero => intro e' he'; simpa using hstep hpar he₁ hce₁ (by simpa using he')
    | succ t ih =>
        intro e' he'
        obtain ⟨et, het⟩ := hadj _ (C₁.mem_vertexSet_cycVert (i + (t + 1 : ℕ)))
          _ (C₂.mem_vertexSet_cycVert (j + (t + 1 : ℕ)))
        have he'' : G.IsLink e' (C₁.cycVert (i + (t + 1 : ℕ) + 1))
            (C₂.cycVert (j + (t + 1 : ℕ) + 1)) := by
          rwa [show i + ((t + 1 : ℕ) : ℤ) + 1 = i + ((t + 1 + 1 : ℕ) : ℤ) by omega,
            show j + ((t + 1 : ℕ) : ℤ) + 1 = j + ((t + 1 + 1 : ℕ) : ℤ) by omega]
        exact (hstep (by simp [Int.even_add, hpar]) het (ih het) he'').trans (by congr 1; omega)
  obtain ⟨m, hi_m, hj_m, hev_m⟩ := exists_pos_period_shift hC₁ hC₂ k
  rw [hnat m (by rwa [hi_m i, hj_m j]), cycEdge_add_nat_color hC₁ hce₁.symm (m + 1)]
  simp [hev_m]

/-- When `C₁` and `C₂` are vertex-disjoint alternating cycles with complete cross-adjacency, no
merged alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet`, and equal initial edge colors
`c[x₀, x₁] = c[y₀, y₁]`, shifting any same-parity pair `(i, j)` (`Even i ↔ Even j`) to
`(i + k, j + k)` alternates the color of every cross edge according to the parity of `k`. -/
theorem parallel_even_parity_color {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
        (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ =
      c ⟨C₂.cycEdge hC₂.isCycle.not_nil 0,
        (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).edge_mem⟩) {i j : ℤ} (hpar : Even i ↔ Even j)
    (k : ℤ) {e₁ e₂ : β} (he₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert j))
    (he₂ : G.IsLink e₂ (C₁.cycVert (i + k)) (C₂.cycVert (j + k))) :
    c ⟨e₂, he₂.edge_mem⟩ =
      if Even k then c ⟨e₁, he₁.edge_mem⟩ else (c ⟨e₁, he₁.edge_mem⟩).flip := by
  by_cases hce₁ : c ⟨e₁, he₁.edge_mem⟩ = cycEdgeColor c hC₁ i
  · exact parallel_even_parity_aligned hC₁ hC₂ hdisj hno_merge hadj hc0 hpar k he₁ hce₁ he₂
  · have hC₁r := (Walk.isAlternatingCycle_reverse C₁ c).mpr hC₁
    have hC₂r := (Walk.isAlternatingCycle_reverse C₂ c).mpr hC₂
    have hc0r : cycEdgeColor c hC₁r 0 = cycEdgeColor c hC₂r 0 := by
      simp [cycEdgeColor_reverse hC₁ hC₁r 0, cycEdgeColor_reverse hC₂ hC₂r 0, hc0]
    have hce₁r : c ⟨e₁, he₁.edge_mem⟩ = cycEdgeColor c hC₁r (-i) := by
      rw [cycEdgeColor_reverse hC₁ hC₁r (-i), neg_neg, EdgeColor.ne_iff_eq_flip.mp hce₁]
    simpa [even_neg] using parallel_even_parity_aligned (i := -i) (j := -j) hC₁r hC₂r
      (by simpa using hdisj) (by simpa using hno_merge) (by simpa using hadj) hc0r
      (by simpa using hpar) (-k) (by simpa [Walk.cycVert_reverse] using he₁) hce₁r
      (by simpa [Walk.cycVert_reverse, add_comm] using he₂)

/-- When `C₁` and `C₂` are vertex-disjoint alternating cycles with complete cross-adjacency, no
merged alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet`, and equal initial edge colors
`c[x₀, x₁] = c[y₀, y₁]`, shifting any opposite-parity pair `(i, j)` (`Even i ↔ ¬ Even j`) to
`(i + k, j - k)` alternates the color of every cross edge according to the parity of `k`. -/
theorem parallel_odd_parity_color {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hno_merge : ¬ ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
        (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ =
      c ⟨C₂.cycEdge hC₂.isCycle.not_nil 0,
        (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).edge_mem⟩) {i j : ℤ} (hpar : Even i ↔ ¬ Even j)
    (k : ℤ) {e₁ e₂ : β} (he₁ : G.IsLink e₁ (C₁.cycVert i) (C₂.cycVert j))
    (he₂ : G.IsLink e₂ (C₁.cycVert (i + k)) (C₂.cycVert (j - k))) :
    c ⟨e₂, he₂.edge_mem⟩ =
      if Even k then c ⟨e₁, he₁.edge_mem⟩ else (c ⟨e₁, he₁.edge_mem⟩).flip := by
  have hC₂r := (Walk.isAlternatingCycle_reverse C₂ c).mpr hC₂
  obtain ⟨D₂, hD₂, _, hD₂_vset, hD₂_v, hD₂_e⟩ := hC₂r.exists_rotate 1
  have hc0' : cycEdgeColor c hC₁ 0 = cycEdgeColor c hD₂ 0 := by
    refine hc0.trans ((color_eq_of_cycEdge_eq _ (by simpa using hD₂_e 0)).trans ?_).symm
    change cycEdgeColor c hC₂r 1 = _
    rw [cycEdgeColor_reverse hC₂ hC₂r 1, cycEdgeColor, cycEdge_color_of_zero hC₂ rfl (-1),
      ite_eq_right (by decide), EdgeColor.flip_flip]
  have hv : ∀ t : ℤ, D₂.cycVert t = C₂.cycVert (-1 - t) :=
    fun t ↦ by rw [hD₂_v t, Walk.cycVert_reverse]; congr 1; omega
  exact parallel_even_parity_color (i := i) (j := -1 - j) hC₁ hD₂ (by simpa [hD₂_vset] using hdisj)
    (by simpa [hD₂_vset] using hno_merge) (by simpa [hD₂_vset] using hadj) hc0'
    (hpar.trans (by simp [Int.even_sub, show ¬ Even (-1 : ℤ) by decide])) k
    (by rw [hv (-1 - j), show -1 - (-1 - j) = j by omega]; exact he₁)
    (by rw [hv (-1 - j + k), show -1 - (-1 - j + k) = j - k by omega]; exact he₂)

end CrossEdges
end Papers.arxiv_1810_04372
