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
public import Papers.arxiv_1810_04372.DigraphDomination

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finset.Sort

/-!
# Triple-Cycle Merging and the Cycle-Domination Digraph for `arXiv:1810.04372`

This module formalizes the second half of the main characterization in `arXiv:1810.04372` under
standard Lean axioms: alternating-cycle-factor reduction by merging two or three cycles, asymmetry
of `ColorDominates`, triple-cycle merging across monochromatic and mixed directed `3`-cycles of
color-dominations (Cases 3.2.1 and 3.2.2), and the structure of the cycle-domination digraph
`cycleDominationDigraph` ($D_{G_C}^*$), culminating in `false_of_min_factor_ge_two`.

## Main declarations

- `exists_smaller_factor_of_merge_two`, `exists_smaller_factor_of_merge_three`: factor reduction.
- `not_dominatesWithColor_symm`, `not_colorDominates_symm`: asymmetry of color domination.
- `exists_merge_three_of_monochromatic_cycle`, `exists_merge_three_of_mixed_cycle`,
  `exists_merge_three_of_colorDominates_cycle`: triple-cycle merging.
- `cycleDominationDigraph`, `isOriented_cycleDominationDigraph`, `out_domination_color_unique`,
  `isQuasiTransitive_cycleDominationDigraph`, `isLocalTournament_cycleDominationDigraph`,
  `preconnected_cycleDominationDigraph`, `no_three_cycle_cycleDominationDigraph`,
  `not_isColorConnected_of_universal_dominator`, `not_isColorConnected_of_min_factor_ge_two`,
  `false_of_min_factor_ge_two`: domination digraph $D_{G_C}^*$ and main contradiction.

## Source correspondence

- `arXiv:1810.04372`, Section 2 (`alternating-hamiltonian-cyclesR3-0-0-0.tex`, lines 347–389,
  proof of Theorem 9, Cases 3.2.1 and 3.2.2, and $D_{G_C}^*$).

## Formalization notes

- In Case 3.2.1 (line 360), the displayed walk repeats $x_{1,3}, \ldots, x_{m_3,3}$ twice by a
  typographical slip; `exists_merge_three_of_monochromatic_cycle` traverses each $C_i$ once.
- In Case 3.2.2 (line 363), entering $C_3$ at $x_{m_3,3}$ from $x_{m_2,2} \in P_{C_2}$ would place
  two consecutive red edges when $[x_{1,3}, x_{2,3}]$ is red; `exists_merge_three_of_mixed_cycle`
  rotates $C_3$ by $+1$ to enter at `cycVert 1` ($x_{2,3}$) and traverse forward to `cycVert 0`
  ($x_{1,3}$).
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Digraph Set

universe u v

/-! ### 1. Factor-size reduction by merging two or three cycles -/

section FactorReduction

variable {α : Type u} {β : Type v}

private lemma exists_factor_of_finset {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ t : Fin k, G.Walk (x t) (x t)}
    (hfac : G.IsAlternatingCycleFactor c x C) (S : Finset (Fin k)) {i : Fin k} (hi : i ∈ S)
    {z : α} {M : G.Walk z z} (hM : M.IsAlternatingCycle c)
    (hMV_sub : ∀ s : Fin k, s ∉ S → (C s).vertexSet ⊆ M.vertexSet)
    (hMi : (C i).vertexSet ⊆ M.vertexSet)
    (hM_disj : ∀ s ∈ S, s ≠ i → Disjoint M.vertexSet (C s).vertexSet) :
    ∃ (x' : Fin S.card → α) (C' : ∀ t : Fin S.card, G.Walk (x' t) (x' t)),
      G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨hfac_cyc, hfac_disj, hfac_cov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hfac
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let entry : Fin S.card → Σ w : α, G.Walk w w := fun t ↦
    if (e t).val = i then ⟨z, M⟩ else ⟨x (e t).val, C (e t).val⟩
  let P : (Σ w : α, G.Walk w w) → Prop := fun p ↦ p.2.IsAlternatingCycle c
  let V : (Σ w : α, G.Walk w w) → Set α := fun p ↦ p.2.vertexSet
  have hP : ∀ t : Fin S.card, P (entry t) := fun t ↦ by
    by_cases ht : (e t).val = i
    · simpa [P, entry, ht] using hM
    · simpa [P, entry, ht] using hfac_cyc (e t).val
  have hV_eq : ∀ t : Fin S.card, V (entry t) =
      if (e t).val = i then M.vertexSet else (C (e t).val).vertexSet := fun t ↦ by
    by_cases ht : (e t).val = i <;> simp [V, entry, ht]
  refine ⟨fun t ↦ (entry t).1, fun t ↦ (entry t).2,
    (G.isAlternatingCycleFactor_def c _ _).mpr ⟨hP, ?_, ?_⟩⟩
  · intro t₁ t₂ hne
    change Disjoint (V (entry t₁)) (V (entry t₂))
    have hval_ne : (e t₁).val ≠ (e t₂).val := fun h ↦ hne (e.injective (Subtype.ext h))
    rw [hV_eq t₁, hV_eq t₂]
    by_cases h₁ : (e t₁).val = i <;> by_cases h₂ : (e t₂).val = i
    · exact (hval_ne (h₁.trans h₂.symm)).elim
    · simp only [h₁, h₂, ↓reduceIte]; exact hM_disj (e t₂).val (e t₂).2 h₂
    · simp only [h₁, h₂, ↓reduceIte]; exact (hM_disj (e t₁).val (e t₁).2 h₁).symm
    · simp only [h₁, h₂, ↓reduceIte]; exact hfac_disj (e t₁).val (e t₂).val hval_ne
  · ext w; simp only [mem_iUnion]
    change (∃ t : Fin S.card, w ∈ V (entry t)) ↔ w ∈ V(G)
    constructor
    · rintro ⟨t, hw⟩
      rw [hV_eq t] at hw
      by_cases ht : (e t).val = i
      · simp only [ht, ↓reduceIte] at hw
        exact M.vertexSet_subset_vertexSet_of_pos
          (Nat.pos_of_ne_zero (by have := hM.two_le_length; omega)) hw
      · simp only [ht, ↓reduceIte] at hw; exact hfac_cov ▸ mem_iUnion.mpr ⟨(e t).val, hw⟩
    · intro hw
      rw [← hfac_cov, mem_iUnion] at hw
      obtain ⟨s, hs⟩ := hw
      by_cases hsS : s ∈ S
      · by_cases hsi : s = i
        · refine ⟨e.symm ⟨i, hi⟩, ?_⟩
          rw [hV_eq]; simp only [Equiv.apply_symm_apply, ↓reduceIte]; exact hMi (hsi ▸ hs)
        · refine ⟨e.symm ⟨s, hsS⟩, ?_⟩
          have heq : (e (e.symm ⟨s, hsS⟩)).val = s := congrArg Subtype.val (e.apply_symm_apply _)
          rw [hV_eq, ite_eq_right (heq.symm ▸ hsi)]
          exact (congrArg (fun t ↦ w ∈ (C t).vertexSet) heq).mpr hs
      · refine ⟨e.symm ⟨i, hi⟩, ?_⟩
        rw [hV_eq]; simp only [Equiv.apply_symm_apply, ↓reduceIte]; exact hMV_sub s hsS hs

/-- Merging two distinct cycles `C i` and `C j` of an alternating cycle factor of size `k` into a
single alternating cycle `M` produces an alternating cycle factor of size `k - 1`. -/
theorem exists_smaller_factor_of_merge_two {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ t : Fin k, G.Walk (x t) (x t)}
    (hfac : G.IsAlternatingCycleFactor c x C) {i j : Fin k} (hij : i ≠ j)
    {z : α} {M : G.Walk z z} (hM : M.IsAlternatingCycle c)
    (hMV : M.vertexSet = (C i).vertexSet ∪ (C j).vertexSet) :
    ∃ (x' : Fin (k - 1) → α) (C' : ∀ t : Fin (k - 1), G.Walk (x' t) (x' t)),
      G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨_, hfac_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hfac
  let S : Finset (Fin k) := Finset.univ.erase j
  have hi : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hcard : S.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  obtain ⟨x', C', hfac'⟩ := exists_factor_of_finset hfac S hi hM
    (fun s hs ↦ by
      have hsj : s = j := by
        by_contra hne; exact hs (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩)
      rw [hsj, hMV]; exact Set.subset_union_right)
    (by rw [hMV]; exact Set.subset_union_left)
    (fun s hs hsi ↦ by
      have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
      rw [hMV]; exact (hfac_disj i s hsi.symm).union_left (hfac_disj j s hsj.symm))
  exact hcard ▸ ⟨x', C', hfac'⟩

/-- Merging three pairwise distinct cycles `C i`, `C j`, `C r` of an alternating cycle factor of
size `k` into a single alternating cycle `M` produces an alternating cycle factor of size
`k - 2`. -/
theorem exists_smaller_factor_of_merge_three {G : Graph α β} {c : G.TwoEdgeColoring} {k : ℕ}
    {x : Fin k → α} {C : ∀ t : Fin k, G.Walk (x t) (x t)}
    (hfac : G.IsAlternatingCycleFactor c x C)
    {i j r : Fin k} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {z : α} {M : G.Walk z z} (hM : M.IsAlternatingCycle c)
    (hMV : M.vertexSet = (C i).vertexSet ∪ (C j).vertexSet ∪ (C r).vertexSet) :
    ∃ (x' : Fin (k - 2) → α) (C' : ∀ t : Fin (k - 2), G.Walk (x' t) (x' t)),
      G.IsAlternatingCycleFactor c x' C' := by
  obtain ⟨_, hfac_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hfac
  let S : Finset (Fin k) := (Finset.univ.erase j).erase r
  have hi : i ∈ S := Finset.mem_erase.mpr ⟨hir, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
  have hr_mem : r ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩
  have hcard : S.card = k - 2 := by
    rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin]; omega
  obtain ⟨x', C', hfac'⟩ := exists_factor_of_finset hfac S hi hM
    (fun s hs ↦ by
      rw [hMV]
      by_cases hsr : s = r
      · subst hsr; exact Set.subset_union_right
      · have hsj : s = j := by
          by_contra hne
          exact hs (Finset.mem_erase.mpr ⟨hsr, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩⟩)
        subst hsj; exact Set.subset_union_right.trans Set.subset_union_left)
    (by rw [hMV]; exact Set.subset_union_left.trans Set.subset_union_left)
    (fun s hs hsi ↦ by
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      have hsj : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      rw [hMV]
      exact ((hfac_disj i s hsi.symm).union_left (hfac_disj j s hsj.symm)).union_left
        (hfac_disj r s hsr.symm))
  exact hcard ▸ ⟨x', C', hfac'⟩

end FactorReduction

/-! ### 2. Asymmetry of color domination -/

section DomProj
variable {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring} {γ : EdgeColor}
  {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
private lemma domLeft (h : DominatesWithColor G c γ C₁ C₂) : C₁.IsAlternatingCycle c :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).1
private lemma domRight (h : DominatesWithColor G c γ C₁ C₂) : C₂.IsAlternatingCycle c :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.1
private lemma domDisj (h : DominatesWithColor G c γ C₁ C₂) : Disjoint C₁.vertexSet C₂.vertexSet :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.1
private lemma domAdj (h : DominatesWithColor G c γ C₁ C₂) {u v : α}
    (hu : u ∈ C₁.vertexSet) (hv : v ∈ C₂.vertexSet) : G.Adj u v :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.2.1 u hu v hv
private lemma domOddAdj (h : DominatesWithColor G c γ C₁ C₂) {u v : α}
    (hu : u ∈ C₁.oddSubscriptSet) (hv : v ∈ C₁.oddSubscriptSet) (huv : u ≠ v) : G.Adj u v :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.2.2.1 u hu v hv huv
private lemma domOddCol (h : DominatesWithColor G c γ C₁ C₂) {e : β} {u v : α} (hl : G.IsLink e u v)
    (hu : u ∈ C₁.oddSubscriptSet) (hv : v ∈ C₁.oddSubscriptSet) : c ⟨e, hl.edge_mem⟩ = γ :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.2.2.2.2.1 e u v hl hu hv hl.edge_mem
private lemma domEvenCol (h : DominatesWithColor G c γ C₁ C₂) {e : β} {u v : α}
    (hl : G.IsLink e u v) (hu : u ∈ C₁.evenSubscriptSet) (hv : v ∈ C₁.evenSubscriptSet) :
    c ⟨e, hl.edge_mem⟩ = γ.flip :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.2.2.2.2.2.1 e u v hl hu hv hl.edge_mem
private lemma domOddRight (h : DominatesWithColor G c γ C₁ C₂) {e : β} {u v : α}
    (hl : G.IsLink e u v) (hu : u ∈ C₁.oddSubscriptSet) (hv : v ∈ C₂.vertexSet) (hm : e ∈ E(G)) :
    c ⟨e, hm⟩ = γ :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.2.2.2.2.2.2.1 e u v hl hu hv hm
private lemma domEvenRight (h : DominatesWithColor G c γ C₁ C₂) {e : β} {u v : α}
    (hl : G.IsLink e u v) (hu : u ∈ C₁.evenSubscriptSet) (hv : v ∈ C₂.vertexSet) (hm : e ∈ E(G)) :
    c ⟨e, hm⟩ = γ.flip :=
  ((dominatesWithColor_iff G c γ C₁ C₂).mp h).2.2.2.2.2.2.2.2.2 e u v hl hu hv hm
end DomProj

section MainProof
variable {α : Type u} {β : Type v}

/-- Two alternating cycles cannot mutually dominate each other with any colors `γ₁` and `γ₂`. -/
theorem not_dominatesWithColor_symm {G : Graph α β} {c : G.TwoEdgeColoring} {γ₁ γ₂ : EdgeColor}
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (h₁₂ : DominatesWithColor G c γ₁ C₁ C₂) : ¬ DominatesWithColor G c γ₂ C₂ C₁ := fun h₂₁ ↦ by
  have hx₀_odd : C₁.cycVert 0 ∈ C₁.oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert (domLeft h₁₂) _).mpr ⟨0, Even.zero, rfl⟩
  have hx₁_even : C₁.cycVert 1 ∈ C₁.evenSubscriptSet :=
    (Walk.mem_evenSubscriptSet_iff_cycVert (domLeft h₁₂) _).mpr ⟨1, odd_one, rfl⟩
  have hy₀_odd : C₂.cycVert 0 ∈ C₂.oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert (domRight h₁₂) _).mpr ⟨0, Even.zero, rfl⟩
  obtain ⟨e₀, he₀⟩ := domAdj h₁₂ (C₁.mem_vertexSet_cycVert 0) (C₂.mem_vertexSet_cycVert 0)
  have hc₀_1 := domOddRight h₁₂ he₀ hx₀_odd (C₂.mem_vertexSet_cycVert 0) he₀.edge_mem
  have hc₀_2 := domOddRight h₂₁ he₀.symm hy₀_odd (C₁.mem_vertexSet_cycVert 0) he₀.edge_mem
  obtain ⟨e₁, he₁⟩ := domAdj h₁₂ (C₁.mem_vertexSet_cycVert 1) (C₂.mem_vertexSet_cycVert 0)
  have hc₁_1 := domEvenRight h₁₂ he₁ hx₁_even (C₂.mem_vertexSet_cycVert 0) he₁.edge_mem
  have hc₁_2 := domOddRight h₂₁ he₁.symm hy₀_odd (C₁.mem_vertexSet_cycVert 1) he₁.edge_mem
  exact EdgeColor.flip_ne_self γ₁ (hc₁_1.symm.trans (hc₁_2.trans (hc₀_1.symm.trans hc₀_2).symm))

/-- Color domination between alternating cycles is asymmetric: if `C₁` color-dominates `C₂`, then
`C₂` does not color-dominate `C₁`. -/
theorem not_colorDominates_symm {G : Graph α β} {c : G.TwoEdgeColoring} {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} (h₁₂ : ColorDominates G c C₁ C₂) :
    ¬ ColorDominates G c C₂ C₁ := fun h₂₁ ↦ by
  obtain ⟨γ₁, hd₁₂⟩ := (colorDominates_iff_exists G c C₁ C₂).mp h₁₂
  obtain ⟨γ₂, hd₂₁⟩ := (colorDominates_iff_exists G c C₂ C₁).mp h₂₁
  exact not_dominatesWithColor_symm hd₁₂ hd₂₁

/-! ### 3. Triple-cycle merging (Cases 3.2.1 and 3.2.2) -/

private lemma DominatesWithColor.congr_right {G : Graph α β} {c : G.TwoEdgeColoring}
    {γ : EdgeColor} {x₁ x₂ y₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} {D₂ : G.Walk y₂ y₂}
    (h : DominatesWithColor G c γ C₁ C₂)
    (hD₂ : D₂.IsAlternatingCycle c) (hv : D₂.vertexSet = C₂.vertexSet) :
    DominatesWithColor G c γ C₁ D₂ := by
  rcases (dominatesWithColor_iff G c γ C₁ C₂).mp h with
    ⟨hC₁, _, hdisj, hadj, ho_adj, he_adj, ho_col, he_col, ho_c2, he_c2⟩
  refine (dominatesWithColor_iff G c γ C₁ D₂).mpr ⟨hC₁, hD₂, hv ▸ hdisj,
    fun u hu v hvD ↦ hadj u hu v (hv ▸ hvD), ho_adj, he_adj, ho_col, he_col,
    fun e u v hl hu hvD hm ↦ ho_c2 e u v hl hu (hv ▸ hvD) hm,
    fun e u v hl hu hvD hm ↦ he_c2 e u v hl hu (hv ▸ hvD) hm⟩

private lemma firstColor_eq_of_cycEdge_zero {G : Graph α β} {c : G.TwoEdgeColoring} {x : α}
    {A : G.Walk x x} (hA : A.IsAlternatingCycle c) {γ : EdgeColor}
    (hc : c ⟨A.cycEdge hA.isCycle.not_nil 0,
      (A.isLink_cycEdge hA.isCycle.not_nil 0).edge_mem⟩ = γ) :
    A.firstColor c hA.isCycle.not_nil = γ := by
  have hc0 := A.color_cycEdge hA 0
  simp only [Even.zero, ↓reduceIte] at hc0; exact hc0.symm.trans hc

private lemma cycVert_length_sub_one_mem_evenSubscriptSet {G : Graph α β} {c : G.TwoEdgeColoring}
    {x : α} {A : G.Walk x x} (hA : A.IsAlternatingCycle c) :
    A.cycVert ((A.length : ℤ) - 1) ∈ A.evenSubscriptSet := by
  obtain ⟨m, hm⟩ := hA.even_length
  exact (Walk.mem_evenSubscriptSet_iff_cycVert hA _).mpr
    ⟨(A.length : ℤ) - 1, ⟨(m : ℤ) - 1, by omega⟩, rfl⟩

private lemma exists_nat_lt_cycVert_eq {G : Graph α β} {x : α} {A : G.Walk x x}
    (hpos : 0 < A.length) {z : α} (hz : z ∈ A.vertexSet) :
    ∃ r < A.length, A.cycVert r = z := by
  rw [← A.range_cycVert_eq_vertexSet] at hz; obtain ⟨j, rfl⟩ := hz
  let r : ℕ := (j % (A.length : ℤ)).toNat
  have hr_lt : r < A.length := by
    have := Int.emod_lt_of_pos j (show (0 : ℤ) < A.length by omega)
    have := Int.emod_nonneg j (show (A.length : ℤ) ≠ 0 by omega); omega
  have hr_eq : (r : ℤ) = j % (A.length : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  exact ⟨r, hr_lt, by rw [hr_eq, A.cycVert_emod]⟩

private lemma exists_merge_three_of_cross_edges {G : Graph α β} {c : G.TwoEdgeColoring}
    {γ : EdgeColor} {x₁ x₂ x₃ : α} {A₁ : G.Walk x₁ x₁} {A₂ : G.Walk x₂ x₂} {A₃ : G.Walk x₃ x₃}
    (hA₁ : A₁.IsAlternatingCycle c) (hA₂ : A₂.IsAlternatingCycle c)
    (hA₃ : A₃.IsAlternatingCycle c)
    (hdisj₁₂ : Disjoint A₁.vertexSet A₂.vertexSet)
    (hdisj₂₃ : Disjoint A₂.vertexSet A₃.vertexSet)
    (hdisj₃₁ : Disjoint A₃.vertexSet A₁.vertexSet)
    (hc₁ : c ⟨A₁.cycEdge hA₁.isCycle.not_nil 0,
      (A₁.isLink_cycEdge hA₁.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hc₂ : c ⟨A₂.cycEdge hA₂.isCycle.not_nil 0,
      (A₂.isLink_cycEdge hA₂.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hc₃ : c ⟨A₃.cycEdge hA₃.isCycle.not_nil 0,
      (A₃.isLink_cycEdge hA₃.isCycle.not_nil 0).edge_mem⟩ = γ)
    {e₁₂ e₂₃ e₃₁ : β}
    (hl₁₂ : G.IsLink e₁₂ (A₁.cycVert ((A₁.length : ℤ) - 1)) (A₂.cycVert 0))
    (hl₂₃ : G.IsLink e₂₃ (A₂.cycVert ((A₂.length : ℤ) - 1)) (A₃.cycVert 0))
    (hl₃₁ : G.IsLink e₃₁ (A₃.cycVert ((A₃.length : ℤ) - 1)) (A₁.cycVert 0))
    (hce₁₂ : c ⟨e₁₂, hl₁₂.edge_mem⟩ = γ.flip)
    (hce₂₃ : c ⟨e₂₃, hl₂₃.edge_mem⟩ = γ.flip)
    (hce₃₁ : c ⟨e₃₁, hl₃₁.edge_mem⟩ = γ.flip) :
    ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧
      M.vertexSet = A₁.vertexSet ∪ A₂.vertexSet ∪ A₃.vertexSet := by
  let n₁ := A₁.length; let n₂ := A₂.length; let n₃ := A₃.length; let N := n₁ + n₂ + n₃
  have hn₁_ev := hA₁.even_length; have hn₂_ev := hA₂.even_length; have hn₃_ev := hA₃.even_length
  have hn₁_ge := hA₁.two_le_length; have hn₂_ge := hA₂.two_le_length
  have hn₃_ge := hA₃.two_le_length
  have hN_ev : Even N := (hn₁_ev.add hn₂_ev).add hn₃_ev
  have hN_ge : 2 ≤ N := by omega
  let v : Fin N → α := fun t ↦
    if t.val < n₁ then A₁.cycVert t.val
    else if t.val < n₁ + n₂ then A₂.cycVert (t.val - n₁ : ℕ)
    else A₃.cycVert (t.val - (n₁ + n₂) : ℕ)
  let e : Fin N → β := fun t ↦
    if t.val < n₁ - 1 then A₁.cycEdge hA₁.isCycle.not_nil t.val
    else if t.val = n₁ - 1 then e₁₂
    else if t.val < n₁ + n₂ - 1 then A₂.cycEdge hA₂.isCycle.not_nil (t.val - n₁ : ℕ)
    else if t.val = n₁ + n₂ - 1 then e₂₃
    else if t.val < N - 1 then A₃.cycEdge hA₃.isCycle.not_nil (t.val - (n₁ + n₂) : ℕ)
    else e₃₁
  have hv_inj : Function.Injective v := by
    intro a b hab
    by_cases ha₁ : a.val < n₁ <;> by_cases hb₁ : b.val < n₁
    · simp only [v, ha₁, hb₁, ↓reduceIte] at hab
      exact Fin.ext (A₁.cycVert_add_nat_inj hA₁.isCycle 0 ha₁ hb₁ (by simpa using hab))
    · by_cases hb₂ : b.val < n₁ + n₂ <;> simp only [v, ha₁, hb₁, hb₂, ↓reduceIte] at hab
      · exact (Set.disjoint_left.mp hdisj₁₂ (A₁.mem_vertexSet_cycVert _)
          (hab ▸ A₂.mem_vertexSet_cycVert _)).elim
      · exact (Set.disjoint_left.mp hdisj₃₁.symm (A₁.mem_vertexSet_cycVert _)
          (hab ▸ A₃.mem_vertexSet_cycVert _)).elim
    · by_cases ha₂ : a.val < n₁ + n₂ <;> simp only [v, ha₁, ha₂, hb₁, ↓reduceIte] at hab
      · exact (Set.disjoint_left.mp hdisj₁₂ (hab.symm ▸ A₁.mem_vertexSet_cycVert _)
          (A₂.mem_vertexSet_cycVert _)).elim
      · exact (Set.disjoint_left.mp hdisj₃₁ (A₃.mem_vertexSet_cycVert _)
          (hab ▸ A₁.mem_vertexSet_cycVert _)).elim
    · by_cases ha₂ : a.val < n₁ + n₂ <;> by_cases hb₂ : b.val < n₁ + n₂ <;>
        simp only [v, ha₁, hb₁, ha₂, hb₂, ↓reduceIte] at hab
      · have hsub := A₂.cycVert_add_nat_inj hA₂.isCycle 0
          (by omega : a.val - n₁ < n₂) (by omega : b.val - n₁ < n₂) (by simpa using hab)
        exact Fin.ext (by omega)
      · exact (Set.disjoint_left.mp hdisj₂₃ (A₂.mem_vertexSet_cycVert _)
          (hab ▸ A₃.mem_vertexSet_cycVert _)).elim
      · exact (Set.disjoint_left.mp hdisj₂₃ (hab.symm ▸ A₂.mem_vertexSet_cycVert _)
          (A₃.mem_vertexSet_cycVert _)).elim
      · have hsub := A₃.cycVert_add_nat_inj hA₃.isCycle 0
          (by omega : a.val - (n₁ + n₂) < n₃) (by omega : b.val - (n₁ + n₂) < n₃)
          (by simpa using hab)
        exact Fin.ext (by omega)
  have hfc₁ := firstColor_eq_of_cycEdge_zero hA₁ hc₁
  have hfc₂ := firstColor_eq_of_cycEdge_zero hA₂ hc₂
  have hfc₃ := firstColor_eq_of_cycEdge_zero hA₃ hc₃
  have hev_sub : ∀ (a b : ℕ), b ≤ a → Even b → (Even (a - b) ↔ Even a) := fun a b hba hb ↦ by
    conv_rhs => rw [← Nat.sub_add_cancel hba]; simp [Nat.even_add, hb]
  have hboth : ∀ t : Fin N,
      G.IsLink (e t) (v t) (v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩) ∧
        ∀ hm : e t ∈ E(G), c ⟨e t, hm⟩ = if Even t.val then γ else γ.flip := by
    intro t
    have hv_of : ∀ (s : Fin N) (u : ℕ), s.val = u →
        v s = if u < n₁ then A₁.cycVert u
          else if u < n₁ + n₂ then A₂.cycVert (u - n₁ : ℕ)
          else A₃.cycVert (u - (n₁ + n₂) : ℕ) := fun s u hsu ↦ by simp [v, hsu]
    by_cases ht₁ : t.val < n₁ - 1
    · have he_eq : e t = A₁.cycEdge hA₁.isCycle.not_nil t.val := by dsimp [e]; rw [ite_eq_left ht₁]
      have hv1 : v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = A₁.cycVert (t.val + 1 : ℤ) := by
        rw [hv_of _ (t.val + 1) (Nat.mod_eq_of_lt (by omega)), ite_eq_left (by omega)]; norm_cast
      refine ⟨?_, fun hm ↦ ?_⟩
      · rw [he_eq, show v t = A₁.cycVert t.val by dsimp [v]; rw [ite_eq_left (by omega)], hv1]
        exact A₁.isLink_cycEdge hA₁.isCycle.not_nil t.val
      · rw [show (⟨e t, hm⟩ : E(G)) = ⟨A₁.cycEdge hA₁.isCycle.not_nil t.val,
            (A₁.isLink_cycEdge hA₁.isCycle.not_nil t.val).edge_mem⟩ from Subtype.ext he_eq,
          A₁.color_cycEdge hA₁ t.val, hfc₁]; simp only [Int.even_natCast]
    · by_cases hteq₁ : t.val = n₁ - 1
      · have he_eq : e t = e₁₂ := by dsimp [e]; rw [ite_eq_right ht₁, ite_eq_left hteq₁]
        have hnext : (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).val = n₁ := by
          simp [hteq₁, show n₁ - 1 + 1 = n₁ by omega, Nat.mod_eq_of_lt (by omega : n₁ < N)]
        have hv1 : v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = A₂.cycVert 0 := by
          rw [hv_of _ _ hnext, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
        have hodd : ¬ Even t.val := by obtain ⟨m, hm⟩ := hn₁_ev; intro ⟨r, hr⟩; omega
        refine ⟨?_, fun hm ↦ ?_⟩
        · rw [he_eq, show v t = A₁.cycVert ((A₁.length : ℤ) - 1) by
            dsimp [v]; rw [ite_eq_left (by omega)]; congr 1; omega, hv1]; exact hl₁₂
        · rw [show (⟨e t, hm⟩ : E(G)) = ⟨e₁₂, hl₁₂.edge_mem⟩ from Subtype.ext he_eq, hce₁₂]
          simp [hodd]
      · by_cases ht₂ : t.val < n₁ + n₂ - 1
        · have he_eq : e t = A₂.cycEdge hA₂.isCycle.not_nil (t.val - n₁ : ℕ) := by
            dsimp [e]; rw [ite_eq_right ht₁, ite_eq_right hteq₁, ite_eq_left ht₂]
          have hv1 : v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ =
              A₂.cycVert (((t.val - n₁ : ℕ) : ℤ) + 1) := by
            rw [hv_of _ (t.val + 1) (Nat.mod_eq_of_lt (by omega)), ite_eq_right (by omega),
              ite_eq_left (by omega)]; congr 1; omega
          refine ⟨?_, fun hm ↦ ?_⟩
          · rw [he_eq, show v t = A₂.cycVert (t.val - n₁ : ℕ) by
              dsimp [v]; rw [ite_eq_right (by omega), ite_eq_left (by omega)], hv1]
            exact A₂.isLink_cycEdge hA₂.isCycle.not_nil (t.val - n₁ : ℕ)
          · rw [show (⟨e t, hm⟩ : E(G)) = ⟨A₂.cycEdge hA₂.isCycle.not_nil (t.val - n₁ : ℕ),
                (A₂.isLink_cycEdge hA₂.isCycle.not_nil (t.val - n₁ : ℕ)).edge_mem⟩ from
              Subtype.ext he_eq, A₂.color_cycEdge hA₂ (t.val - n₁ : ℕ), hfc₂]
            simp only [Int.even_natCast, hev_sub t.val n₁ (by omega) hn₁_ev]
        · by_cases hteq₂ : t.val = n₁ + n₂ - 1
          · have he_eq : e t = e₂₃ := by
              dsimp [e]; rw [ite_eq_right ht₁, ite_eq_right hteq₁, ite_eq_right ht₂,
                ite_eq_left hteq₂]
            have hnext : (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).val = n₁ + n₂ := by
              simp [hteq₂, show n₁ + n₂ - 1 + 1 = n₁ + n₂ by omega,
                Nat.mod_eq_of_lt (by omega : n₁ + n₂ < N)]
            have hv1 : v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = A₃.cycVert 0 := by
              rw [hv_of _ _ hnext, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
            have hodd : ¬ Even t.val := by
              obtain ⟨m, hm⟩ := hn₁_ev.add hn₂_ev; intro ⟨r, hr⟩; omega
            refine ⟨?_, fun hm ↦ ?_⟩
            · rw [he_eq, show v t = A₂.cycVert ((A₂.length : ℤ) - 1) by
                dsimp [v]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega,
                hv1]; exact hl₂₃
            · rw [show (⟨e t, hm⟩ : E(G)) = ⟨e₂₃, hl₂₃.edge_mem⟩ from Subtype.ext he_eq, hce₂₃]
              simp [hodd]
          · by_cases ht₃ : t.val < N - 1
            · have he_eq : e t = A₃.cycEdge hA₃.isCycle.not_nil (t.val - (n₁ + n₂) : ℕ) := by
                dsimp [e]; rw [ite_eq_right ht₁, ite_eq_right hteq₁, ite_eq_right ht₂,
                  ite_eq_right hteq₂, ite_eq_left ht₃]
              have hv1 : v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ =
                  A₃.cycVert (((t.val - (n₁ + n₂) : ℕ) : ℤ) + 1) := by
                rw [hv_of _ (t.val + 1) (Nat.mod_eq_of_lt (by omega)), ite_eq_right (by omega),
                  ite_eq_right (by omega)]; congr 1; omega
              refine ⟨?_, fun hm ↦ ?_⟩
              · rw [he_eq, show v t = A₃.cycVert (t.val - (n₁ + n₂) : ℕ) by
                  dsimp [v]; rw [ite_eq_right (by omega), ite_eq_right (by omega)], hv1]
                exact A₃.isLink_cycEdge hA₃.isCycle.not_nil (t.val - (n₁ + n₂) : ℕ)
              · rw [show (⟨e t, hm⟩ : E(G)) =
                    ⟨A₃.cycEdge hA₃.isCycle.not_nil (t.val - (n₁ + n₂) : ℕ),
                      (A₃.isLink_cycEdge hA₃.isCycle.not_nil (t.val - (n₁ + n₂) : ℕ)).edge_mem⟩ from
                  Subtype.ext he_eq, A₃.color_cycEdge hA₃ (t.val - (n₁ + n₂) : ℕ), hfc₃]
                simp only [Int.even_natCast, hev_sub t.val (n₁ + n₂) (by omega)
                  (hn₁_ev.add hn₂_ev)]
            · have he_eq : e t = e₃₁ := by
                dsimp [e]; rw [ite_eq_right ht₁, ite_eq_right hteq₁, ite_eq_right ht₂,
                  ite_eq_right hteq₂, ite_eq_right ht₃]
              have hnext : (⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).val = 0 := by
                simp [show t.val + 1 = N by omega]
              have hv1 : v ⟨(t.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = A₁.cycVert 0 := by
                rw [hv_of _ _ hnext, ite_eq_left (by omega)]; simp
              have hodd : ¬ Even t.val := by obtain ⟨m, hm⟩ := hN_ev; intro ⟨r, hr⟩; omega
              refine ⟨?_, fun hm ↦ ?_⟩
              · rw [he_eq, show v t = A₃.cycVert ((A₃.length : ℤ) - 1) by
                  dsimp [v]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega,
                  hv1]; exact hl₃₁
              · rw [show (⟨e t, hm⟩ : E(G)) = ⟨e₃₁, hl₃₁.edge_mem⟩ from Subtype.ext he_eq, hce₃₁]
                simp [hodd]
  obtain ⟨M, hM, _, hM_vset, _, _⟩ := exists_isAlternatingCycle_of_fin hN_ev hN_ge γ v hv_inj e
    (fun t ↦ (hboth t).1) (fun t ↦ (hboth t).2 ((hboth t).1).edge_mem)
  refine ⟨_, M, hM, hM_vset.trans ?_⟩
  ext z; simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht₁ : t.val < n₁
    · simp only [v, ht₁, ↓reduceIte]; exact Or.inl (Or.inl (A₁.mem_vertexSet_cycVert _))
    · by_cases ht₂ : t.val < n₁ + n₂ <;> simp only [v, ht₁, ht₂, ↓reduceIte]
      · exact Or.inl (Or.inr (A₂.mem_vertexSet_cycVert _))
      · exact Or.inr (A₃.mem_vertexSet_cycVert _)
  · rintro ((hz | hz) | hz)
    · obtain ⟨r, hr, rfl⟩ := exists_nat_lt_cycVert_eq (by omega) hz
      exact ⟨⟨r, by omega⟩, by dsimp [v]; rw [ite_eq_left hr]⟩
    · obtain ⟨r, hr, rfl⟩ := exists_nat_lt_cycVert_eq (by omega) hz
      exact ⟨⟨n₁ + r, by omega⟩, by
        dsimp [v]; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]⟩
    · obtain ⟨r, hr, rfl⟩ := exists_nat_lt_cycVert_eq (by omega) hz
      exact ⟨⟨n₁ + n₂ + r, by omega⟩, by
        dsimp [v]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]⟩

/-- If `C₁`, `C₂`, `C₃` form a monochromatic directed `3`-cycle of `γ`-dominations (`C₁`
`γ`-dominates `C₂`, `C₂` `γ`-dominates `C₃`, and `C₃` `γ`-dominates `C₁`), then `C₁`, `C₂`, and
`C₃` merge into a single alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet ∪ C₃.vertexSet`. -/
theorem exists_merge_three_of_monochromatic_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {γ : EdgeColor} {x₁ x₂ x₃ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} {C₃ : G.Walk x₃ x₃}
    (h₁₂ : DominatesWithColor G c γ C₁ C₂)
    (h₂₃ : DominatesWithColor G c γ C₂ C₃)
    (h₃₁ : DominatesWithColor G c γ C₃ C₁) :
    ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧
      M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet ∪ C₃.vertexSet := by
  obtain ⟨D₁, hD₁, hv₁, _, hd₁₂, hc₁⟩ := h₁₂.exists_firstEdge_color
  obtain ⟨D₂, hD₂, hv₂, _, hd₂₃, hc₂⟩ := h₂₃.exists_firstEdge_color
  obtain ⟨D₃, hD₃, hv₃, _, hd₃₁, hc₃⟩ := h₃₁.exists_firstEdge_color
  have hd₁₂' := hd₁₂.congr_right hD₂ hv₂
  have hd₂₃' := hd₂₃.congr_right hD₃ hv₃
  have hd₃₁' := hd₃₁.congr_right hD₁ hv₁
  obtain ⟨e₁₂, hl₁₂⟩ := domAdj hd₁₂' (D₁.mem_vertexSet_cycVert _) (D₂.mem_vertexSet_cycVert 0)
  obtain ⟨e₂₃, hl₂₃⟩ := domAdj hd₂₃' (D₂.mem_vertexSet_cycVert _) (D₃.mem_vertexSet_cycVert 0)
  obtain ⟨e₃₁, hl₃₁⟩ := domAdj hd₃₁' (D₃.mem_vertexSet_cycVert _) (D₁.mem_vertexSet_cycVert 0)
  have hce₁₂ := domEvenRight hd₁₂' hl₁₂ (cycVert_length_sub_one_mem_evenSubscriptSet hD₁)
    (D₂.mem_vertexSet_cycVert 0) hl₁₂.edge_mem
  have hce₂₃ := domEvenRight hd₂₃' hl₂₃ (cycVert_length_sub_one_mem_evenSubscriptSet hD₂)
    (D₃.mem_vertexSet_cycVert 0) hl₂₃.edge_mem
  have hce₃₁ := domEvenRight hd₃₁' hl₃₁ (cycVert_length_sub_one_mem_evenSubscriptSet hD₃)
    (D₁.mem_vertexSet_cycVert 0) hl₃₁.edge_mem
  obtain ⟨z, M, hM, hMV⟩ := exists_merge_three_of_cross_edges hD₁ hD₂ hD₃
    (domDisj hd₁₂') (domDisj hd₂₃') (domDisj hd₃₁') hc₁ hc₂ hc₃ hl₁₂ hl₂₃ hl₃₁ hce₁₂ hce₂₃ hce₃₁
  exact ⟨z, M, hM, by rwa [hv₁, hv₂, hv₃] at hMV⟩

/-- If `C₁` `γ`-dominates `C₂`, `C₂` `γ`-dominates `C₃`, and `C₃` `γ.flip`-dominates `C₁`, then
`C₁`, `C₂`, and `C₃` merge into a single alternating cycle on
`C₁.vertexSet ∪ C₂.vertexSet ∪ C₃.vertexSet`. -/
theorem exists_merge_three_of_mixed_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {γ : EdgeColor} {x₁ x₂ x₃ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} {C₃ : G.Walk x₃ x₃}
    (h₁₂ : DominatesWithColor G c γ C₁ C₂)
    (h₂₃ : DominatesWithColor G c γ C₂ C₃)
    (h₃₁ : DominatesWithColor G c γ.flip C₃ C₁) :
    ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧
      M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet ∪ C₃.vertexSet := by
  obtain ⟨D₁, hD₁, hv₁, _, hd₁₂, hc₁⟩ := h₁₂.exists_firstEdge_color
  obtain ⟨D₂, hD₂, hv₂, _, hd₂₃, hc₂⟩ := h₂₃.exists_firstEdge_color
  obtain ⟨D₃, hD₃, hv₃, _, hd₃₁, hc₃_flip⟩ := h₃₁.exists_firstEdge_color
  obtain ⟨R₃, hR₃, hR₃_len, hR₃_vset, hR₃_vert, hR₃_edge⟩ := hD₃.exists_rotate 1
  have hd₁₂' := hd₁₂.congr_right hD₂ hv₂
  have hd₂₃' := hd₂₃.congr_right hR₃ (hR₃_vset.trans hv₃)
  have hd₃₁' := hd₃₁.congr_right hD₁ hv₁
  have hcR₃ : c ⟨R₃.cycEdge hR₃.isCycle.not_nil 0,
      (R₃.isLink_cycEdge hR₃.isCycle.not_nil 0).edge_mem⟩ = γ := by
    have hsub : (⟨R₃.cycEdge hR₃.isCycle.not_nil 0,
        (R₃.isLink_cycEdge hR₃.isCycle.not_nil 0).edge_mem⟩ : E(G)) =
        ⟨D₃.cycEdge hD₃.isCycle.not_nil 1,
          (D₃.isLink_cycEdge hD₃.isCycle.not_nil 1).edge_mem⟩ :=
      Subtype.ext (by simpa using hR₃_edge 0)
    have hodd1 : ¬ Even (1 : ℤ) := by decide
    rw [hsub, D₃.color_cycEdge hD₃ 1, firstColor_eq_of_cycEdge_zero hD₃ hc₃_flip]; simp [hodd1]
  have hR₃_last : R₃.cycVert ((R₃.length : ℤ) - 1) = D₃.cycVert 0 := by
    rw [hR₃_vert, hR₃_len, show (1 : ℤ) + ((D₃.length : ℤ) - 1) = 0 + (D₃.length : ℤ) by omega,
      D₃.cycVert_periodic]
  have hD₃_odd0 : D₃.cycVert 0 ∈ D₃.oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert hD₃ _).mpr ⟨0, Even.zero, rfl⟩
  obtain ⟨e₁₂, hl₁₂⟩ := domAdj hd₁₂' (D₁.mem_vertexSet_cycVert _) (D₂.mem_vertexSet_cycVert 0)
  obtain ⟨e₂₃, hl₂₃⟩ := domAdj hd₂₃' (D₂.mem_vertexSet_cycVert _) (R₃.mem_vertexSet_cycVert 0)
  obtain ⟨e₃₁, hl₃₁_0⟩ := domAdj hd₃₁' (D₃.mem_vertexSet_cycVert 0) (D₁.mem_vertexSet_cycVert 0)
  have hl₃₁ : G.IsLink e₃₁ (R₃.cycVert ((R₃.length : ℤ) - 1)) (D₁.cycVert 0) :=
    hR₃_last.symm ▸ hl₃₁_0
  have hce₁₂ := domEvenRight hd₁₂' hl₁₂ (cycVert_length_sub_one_mem_evenSubscriptSet hD₁)
    (D₂.mem_vertexSet_cycVert 0) hl₁₂.edge_mem
  have hce₂₃ := domEvenRight hd₂₃' hl₂₃ (cycVert_length_sub_one_mem_evenSubscriptSet hD₂)
    (R₃.mem_vertexSet_cycVert 0) hl₂₃.edge_mem
  have hce₃₁ := domOddRight hd₃₁' hl₃₁_0 hD₃_odd0 (D₁.mem_vertexSet_cycVert 0) hl₃₁.edge_mem
  obtain ⟨z, M, hM, hMV⟩ := exists_merge_three_of_cross_edges hD₁ hD₂ hR₃
    (domDisj hd₁₂') (domDisj hd₂₃') (hR₃_vset ▸ domDisj hd₃₁') hc₁ hc₂ hcR₃
    hl₁₂ hl₂₃ hl₃₁ hce₁₂ hce₂₃ hce₃₁
  exact ⟨z, M, hM, by rwa [hR₃_vset, hv₁, hv₂, hv₃] at hMV⟩

/-- Any directed `3`-cycle of color-dominations `ColorDominates G c C₁ C₂`,
`ColorDominates G c C₂ C₃`, `ColorDominates G c C₃ C₁` merges `C₁`, `C₂`, and `C₃` into a single
alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet ∪ C₃.vertexSet`. -/
theorem exists_merge_three_of_colorDominates_cycle {G : Graph α β} {c : G.TwoEdgeColoring}
    {x₁ x₂ x₃ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} {C₃ : G.Walk x₃ x₃}
    (h₁₂ : ColorDominates G c C₁ C₂)
    (h₂₃ : ColorDominates G c C₂ C₃)
    (h₃₁ : ColorDominates G c C₃ C₁) :
    ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧
      M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet ∪ C₃.vertexSet := by
  obtain ⟨γ₁, hd₁₂⟩ := (colorDominates_iff_exists G c C₁ C₂).mp h₁₂
  obtain ⟨γ₂, hd₂₃⟩ := (colorDominates_iff_exists G c C₂ C₃).mp h₂₃
  obtain ⟨γ₃, hd₃₁⟩ := (colorDominates_iff_exists G c C₃ C₁).mp h₃₁
  rcases EdgeColor.eq_or_eq_flip γ₂ γ₁ with h₂ | h₂ <;>
    rcases EdgeColor.eq_or_eq_flip γ₃ γ₁ with h₃ | h₃
  · rw [h₂] at hd₂₃; rw [h₃] at hd₃₁; exact exists_merge_three_of_monochromatic_cycle hd₁₂ hd₂₃ hd₃₁
  · rw [h₂] at hd₂₃; rw [h₃] at hd₃₁; exact exists_merge_three_of_mixed_cycle hd₁₂ hd₂₃ hd₃₁
  · rw [h₂] at hd₂₃; rw [h₃] at hd₃₁
    obtain ⟨z, M, hM, hMV⟩ := exists_merge_three_of_mixed_cycle hd₃₁ hd₁₂ hd₂₃
    exact ⟨z, M, hM, hMV.trans (by ext; simp only [mem_union]; tauto)⟩
  · rw [h₂] at hd₂₃; rw [h₃] at hd₃₁
    have hd₁₂' : DominatesWithColor G c γ₁.flip.flip C₁ C₂ := by simpa using hd₁₂
    obtain ⟨z, M, hM, hMV⟩ := exists_merge_three_of_mixed_cycle hd₂₃ hd₃₁ hd₁₂'
    exact ⟨z, M, hM, hMV.trans (by ext; simp only [mem_union]; tauto)⟩

/-! ### 4. Auxiliary cycle-domination digraph `cycleDominationDigraph` ($D_{G_C}^*$) -/

/-- The auxiliary cycle-domination digraph $D_{G_C}^*$ on the
index set `Fin k` of an indexed family of cycles `C`, with a directed arc `i → j` whenever `i ≠ j`
and `C i` color-dominates `C j`. -/
def cycleDominationDigraph (G : Graph α β) (c : G.TwoEdgeColoring)
    {k : ℕ} {x : Fin k → α} (C : ∀ i : Fin k, G.Walk (x i) (x i)) : Digraph (Fin k) where
  Adj i j := i ≠ j ∧ ColorDominates G c (C i) (C j)

theorem cycleDominationDigraph_def (G : Graph α β) (c : G.TwoEdgeColoring)
    {k : ℕ} {x : Fin k → α} (C : ∀ i : Fin k, G.Walk (x i) (x i)) :
    cycleDominationDigraph G c C = ⟨fun i j ↦ i ≠ j ∧ ColorDominates G c (C i) (C j)⟩ := by rfl

/-- Directed adjacency in `cycleDominationDigraph`. -/
@[simp, grind =]
theorem cycleDominationDigraph_adj {G : Graph α β} {c : G.TwoEdgeColoring}
    {k : ℕ} {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)} (i j : Fin k) :
    (cycleDominationDigraph G c C).Adj i j ↔ i ≠ j ∧ ColorDominates G c (C i) (C j) := by rfl

/-- The cycle-domination digraph `cycleDominationDigraph G c C` has no symmetric arcs (is
oriented). -/
theorem isOriented_cycleDominationDigraph (G : Graph α β) (c : G.TwoEdgeColoring)
    {k : ℕ} {x : Fin k → α} (C : ∀ i : Fin k, G.Walk (x i) (x i)) :
    (cycleDominationDigraph G c C).IsOriented :=
  isOriented_iff.mpr fun _ _ hij hji ↦ not_colorDominates_symm hij.2 hji.2

/-- In a simple graph `G`, if an alternating cycle `C₁` dominates `C₂` with color `γ₁` and
dominates `C₃` with color `γ₂`, then `γ₁ = γ₂`. -/
theorem out_domination_color_unique {G : Graph α β} [G.Simple] {c : G.TwoEdgeColoring}
    {γ₁ γ₂ : EdgeColor} {x₁ x₂ x₃ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} {C₃ : G.Walk x₃ x₃}
    (h₁ : DominatesWithColor G c γ₁ C₁ C₂) (h₂ : DominatesWithColor G c γ₂ C₁ C₃) :
    γ₁ = γ₂ := by
  have hC₁ := domLeft h₁
  have hlen : 4 ≤ C₁.length := hC₁.four_le_length
  have hu : C₁.cycVert 0 ∈ C₁.oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ _).mpr ⟨0, Even.zero, rfl⟩
  have hv : C₁.cycVert 2 ∈ C₁.oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ _).mpr ⟨2, ⟨1, rfl⟩, rfl⟩
  have huv : C₁.cycVert 0 ≠ C₁.cycVert 2 := fun heq ↦ by
    have hinj := C₁.cycVert_add_nat_inj hC₁.isCycle 0 (a := 0) (b := 2) (by omega) (by omega)
      (by simpa using heq)
    omega
  obtain ⟨e, he⟩ := domOddAdj h₁ hu hv huv
  exact (domOddCol h₁ he hu hv).symm.trans (domOddCol h₂ he hu hv)

private lemma exists_mem_and_isLink_of_dominatesWithColor {G : Graph α β} {c : G.TwoEdgeColoring}
    {γ : EdgeColor} {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hd : DominatesWithColor G c γ C₁ C₂) {v : α} (hv : v ∈ C₂.vertexSet) (δ : EdgeColor) :
    ∃ u ∈ C₁.vertexSet, ∃ (e : β) (he : G.IsLink e u v), c ⟨e, he.edge_mem⟩ = δ := by
  have hC₁ := domLeft hd
  rcases EdgeColor.eq_or_eq_flip δ γ with rfl | hδ
  · have hu_odd : C₁.cycVert 0 ∈ C₁.oddSubscriptSet :=
      (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ _).mpr ⟨0, Even.zero, rfl⟩
    obtain ⟨e, he⟩ := domAdj hd (C₁.mem_vertexSet_cycVert 0) hv
    exact ⟨C₁.cycVert 0, C₁.mem_vertexSet_cycVert 0, e, he, domOddRight hd he hu_odd hv he.edge_mem⟩
  · subst hδ
    have hu_even : C₁.cycVert 1 ∈ C₁.evenSubscriptSet :=
      (Walk.mem_evenSubscriptSet_iff_cycVert hC₁ _).mpr ⟨1, odd_one, rfl⟩
    obtain ⟨e, he⟩ := domAdj hd (C₁.mem_vertexSet_cycVert 1) hv
    exact ⟨C₁.cycVert 1, C₁.mem_vertexSet_cycVert 1, e, he,
      domEvenRight hd he hu_even hv he.edge_mem⟩

private lemma adj_or_adj_of_two_links {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) {k : ℕ} {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hpair : ∀ i j : Fin k, i ≠ j →
      (∃ u ∈ (C i).vertexSet, ∃ v ∈ (C j).vertexSet, G.Adj u v) →
        ColorDominates G c (C i) (C j) ∨ ColorDominates G c (C j) (C i))
    {i j r : Fin k} (hij : i ≠ j) (hjr : j ≠ r) (hir : i ≠ r)
    {u v w : α} (hu : u ∈ (C i).vertexSet) (hv : v ∈ (C j).vertexSet) (hw : w ∈ (C r).vertexSet)
    {e₁ e₂ : β} (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w)
    (hcol : c ⟨e₁, h₁.edge_mem⟩ = c ⟨e₂, h₂.edge_mem⟩) :
    (cycleDominationDigraph G c C).Adj i r ∨ (cycleDominationDigraph G c C).Adj r i := by
  obtain ⟨_, hfac_disj, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hfac
  have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp (hfac_disj i j hij) hu (h ▸ hv)
  have hvw : v ≠ w := fun h ↦ Set.disjoint_left.mp (hfac_disj j r hjr) hv (h ▸ hw)
  have huw : u ≠ w := fun h ↦ Set.disjoint_left.mp (hfac_disj i r hir) hu (h ▸ hw)
  exact (hpair i r hir ⟨u, hu, w, hw, hclosed.adj_of_two_edges h₁ h₂ huv hvw huw hcol⟩).imp
    (fun h ↦ ⟨hir, h⟩) (fun h ↦ ⟨hir.symm, h⟩)

/-- Under `IsTwoMClosed G c` and pairwise domination of adjacent cycles in `C`, the
cycle-domination digraph `cycleDominationDigraph G c C` is quasi-transitive. -/
theorem isQuasiTransitive_cycleDominationDigraph {G : Graph α β} {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) {k : ℕ} {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hpair : ∀ i j : Fin k, i ≠ j →
      (∃ u ∈ (C i).vertexSet, ∃ v ∈ (C j).vertexSet, G.Adj u v) →
        ColorDominates G c (C i) (C j) ∨ ColorDominates G c (C j) (C i)) :
    IsQuasiTransitive (cycleDominationDigraph G c C) := by
  rw [isQuasiTransitive_iff]; intro i j r hir hij hjr
  obtain ⟨γ₁, hd₁⟩ := (colorDominates_iff_exists G c (C i) (C j)).mp hij.2
  obtain ⟨γ₂, hd₂⟩ := (colorDominates_iff_exists G c (C j) (C r)).mp hjr.2
  have hv_mem := (C j).mem_vertexSet_cycVert 0
  have hv_odd : (C j).cycVert 0 ∈ (C j).oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert (domLeft hd₂) _).mpr ⟨0, Even.zero, rfl⟩
  have hw_mem := (C r).mem_vertexSet_cycVert 0
  obtain ⟨u, hu_mem, e₁, he₁, hc₁⟩ := exists_mem_and_isLink_of_dominatesWithColor hd₁ hv_mem γ₂
  obtain ⟨e₂, he₂⟩ := domAdj hd₂ hv_mem hw_mem
  exact adj_or_adj_of_two_links hclosed hfac hpair hij.1 hjr.1 hir hu_mem hv_mem hw_mem he₁ he₂
    (hc₁.trans (domOddRight hd₂ he₂ hv_odd hw_mem he₂.edge_mem).symm)

/-- In a simple `2`-`M`-closed graph `G`, under pairwise domination of adjacent cycles in `C`, the
cycle-domination digraph `cycleDominationDigraph G c C` is a local tournament. -/
theorem isLocalTournament_cycleDominationDigraph {G : Graph α β} [G.Simple]
    {c : G.TwoEdgeColoring} (hclosed : IsTwoMClosed G c)
    {k : ℕ} {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hpair : ∀ i j : Fin k, i ≠ j →
      (∃ u ∈ (C i).vertexSet, ∃ v ∈ (C j).vertexSet, G.Adj u v) →
        ColorDominates G c (C i) (C j) ∨ ColorDominates G c (C j) (C i)) :
    IsLocalTournament (cycleDominationDigraph G c C) := by
  rw [isLocalTournament_iff_of_isOriented (isOriented_cycleDominationDigraph G c C)]
  refine ⟨fun u v w huw hvu hvw ↦ ?_, fun u v w huw huv hwv ↦ ?_⟩
  · obtain ⟨γ₁, hd₁⟩ := (colorDominates_iff_exists G c (C v) (C u)).mp hvu.2
    obtain ⟨γ₂, hd₂⟩ := (colorDominates_iff_exists G c (C v) (C w)).mp hvw.2
    have hγ : γ₁ = γ₂ := out_domination_color_unique hd₁ hd₂
    have ha_mem := (C u).mem_vertexSet_cycVert 0; have hb_mem := (C v).mem_vertexSet_cycVert 0
    have hb_odd : (C v).cycVert 0 ∈ (C v).oddSubscriptSet :=
      (Walk.mem_oddSubscriptSet_iff_cycVert (domLeft hd₁) _).mpr ⟨0, Even.zero, rfl⟩
    have hd_mem := (C w).mem_vertexSet_cycVert 0
    obtain ⟨e₁, he₁⟩ := domAdj hd₁ hb_mem ha_mem; obtain ⟨e₂, he₂⟩ := domAdj hd₂ hb_mem hd_mem
    have hc₁ := domOddRight hd₁ he₁ hb_odd ha_mem he₁.symm.edge_mem
    have hc₂ := (domOddRight hd₂ he₂ hb_odd hd_mem he₂.edge_mem).trans hγ.symm
    exact adj_or_adj_of_two_links hclosed hfac hpair hvu.1.symm hvw.1 huw ha_mem hb_mem hd_mem
      he₁.symm he₂ (hc₁.trans hc₂.symm)
  · obtain ⟨γ₁, hd₁⟩ := (colorDominates_iff_exists G c (C u) (C v)).mp huv.2
    obtain ⟨γ₂, hd₂⟩ := (colorDominates_iff_exists G c (C w) (C v)).mp hwv.2
    have ha_mem := (C u).mem_vertexSet_cycVert 0; have hb_mem := (C v).mem_vertexSet_cycVert 0
    have ha_odd : (C u).cycVert 0 ∈ (C u).oddSubscriptSet :=
      (Walk.mem_oddSubscriptSet_iff_cycVert (domLeft hd₁) _).mpr ⟨0, Even.zero, rfl⟩
    obtain ⟨e₁, he₁⟩ := domAdj hd₁ ha_mem hb_mem
    have hc₁ := domOddRight hd₁ he₁ ha_odd hb_mem he₁.edge_mem
    obtain ⟨d, hd_mem, e₂, he₂, hc₂⟩ := exists_mem_and_isLink_of_dominatesWithColor hd₂ hb_mem γ₁
    have hc₂' : c ⟨e₂, he₂.symm.edge_mem⟩ = γ₁ := hc₂
    exact adj_or_adj_of_two_links hclosed hfac hpair huv.1 hwv.1.symm huw ha_mem hb_mem hd_mem
      he₁ he₂.symm (hc₁.trans hc₂'.symm)

/-- When `G` is connected and adjacent cycles in the alternating cycle factor `C` color-dominate
one another in at least one direction, the underlying simple graph of `cycleDominationDigraph G c C`
is preconnected. -/
theorem preconnected_cycleDominationDigraph {G : Graph α β} {c : G.TwoEdgeColoring}
    (hconn : G.Connected) {k : ℕ} {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hpair : ∀ i j : Fin k, i ≠ j →
      (∃ u ∈ (C i).vertexSet, ∃ v ∈ (C j).vertexSet, G.Adj u v) →
        ColorDominates G c (C i) (C j) ∨ ColorDominates G c (C j) (C i)) :
    (cycleDominationDigraph G c C).toSimpleGraphInclusive.Preconnected := by
  obtain ⟨_, hfac_disj, hfac_cov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hfac
  let D := cycleDominationDigraph G c C
  have hwalk : ∀ {u v : α} (p : G.Walk u v) {i j : Fin k},
      u ∈ (C i).vertexSet → v ∈ (C j).vertexSet → D.toSimpleGraphInclusive.Reachable i j := by
    intro u v p; induction p with
    | nil =>
        intro i j hu hv
        by_cases hij : i = j
        · exact hij ▸ .rfl
        · exact (Set.disjoint_left.mp (hfac_disj i j hij) hu hv).elim
    | @cons u w v e he q ih =>
        intro i j hu hv
        have hw_G : w ∈ V(G) := he.right_mem
        rw [← hfac_cov, mem_iUnion] at hw_G; obtain ⟨t, hw_t⟩ := hw_G
        by_cases hit : i = t
        · exact hit ▸ ih hw_t hv
        · have hadj : D.toSimpleGraphInclusive.Adj i t :=
            (SimpleGraph.fromRel_adj ..).mpr ⟨hit,
              (hpair i t hit ⟨u, hu, w, hw_t, ⟨e, he⟩⟩).imp
                (fun h ↦ ⟨hit, h⟩) (fun h ↦ ⟨Ne.symm hit, h⟩)⟩
          exact hadj.reachable.trans (ih hw_t hv)
  intro i j
  have hi_v : (C i).cycVert 0 ∈ V(G) := hfac_cov ▸ mem_iUnion.mpr ⟨i, (C i).mem_vertexSet_cycVert 0⟩
  have hj_v : (C j).cycVert 0 ∈ V(G) := hfac_cov ▸ mem_iUnion.mpr ⟨j, (C j).mem_vertexSet_cycVert 0⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp ((Graph.connected_iff_forall_reachable.mp hconn).2
    hi_v hj_v)
  exact hwalk p ((C i).mem_vertexSet_cycVert 0) ((C j).mem_vertexSet_cycVert 0)

/-- In a minimum alternating cycle factor `C` of size `k ≥ 2`, `cycleDominationDigraph G c C`
contains no directed `3`-cycle. -/
theorem no_three_cycle_cycleDominationDigraph {G : Graph α β} {c : G.TwoEdgeColoring}
    {k : ℕ} (hk : 2 ≤ k) {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hmin : ∀ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      G.IsAlternatingCycleFactor c x' C' → k ≤ k') :
    ∀ u v w : Fin k,
      ¬ ((cycleDominationDigraph G c C).Adj u v ∧
         (cycleDominationDigraph G c C).Adj v w ∧
         (cycleDominationDigraph G c C).Adj w u) := by
  rintro u v w ⟨huv, hvw, hwu⟩
  obtain ⟨z, M, hM, hMV⟩ := exists_merge_three_of_colorDominates_cycle huv.2 hvw.2 hwu.2
  obtain ⟨x', C', hfac'⟩ :=
    exists_smaller_factor_of_merge_three hfac huv.1 hwu.1.symm hvw.1 hM hMV
  have := hmin (k - 2) x' C' hfac'; omega

/-- If a cycle `C i₀` in an alternating cycle factor of a simple graph `G` color-dominates every
other cycle `C j` (`j ≠ i₀`, with at least one `j₀ ≠ i₀`), then `(G, c)` is not color-connected. -/
theorem not_isColorConnected_of_universal_dominator {G : Graph α β} [G.Simple]
    {c : G.TwoEdgeColoring} {k : ℕ} {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hfac : G.IsAlternatingCycleFactor c x C) {i₀ j₀ : Fin k} (hj₀ : j₀ ≠ i₀)
    (hdom : ∀ j : Fin k, j ≠ i₀ → ColorDominates G c (C i₀) (C j)) :
    ¬ IsColorConnected G c := by
  obtain ⟨hfac_cyc, hfac_disj, hfac_cov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hfac
  obtain ⟨γ, hd₀⟩ := (colorDominates_iff_exists G c (C i₀) (C j₀)).mp (hdom j₀ hj₀)
  have hd_all : ∀ j : Fin k, j ≠ i₀ → DominatesWithColor G c γ (C i₀) (C j) := fun j hj ↦ by
    obtain ⟨γ', hd_j⟩ := (colorDominates_iff_exists G c (C i₀) (C j)).mp (hdom j hj)
    exact out_domination_color_unique hd₀ hd_j ▸ hd_j
  have hC₀ := hfac_cyc i₀
  have hpart := Walk.oddSubscriptSet_union_evenSubscriptSet hC₀
  have hstep_odd : ∀ {e : β} {u v : α} (he : G.IsLink e u v),
      u ∈ (C i₀).oddSubscriptSet → c ⟨e, he.edge_mem⟩ = γ.flip →
      v ∈ (C i₀).evenSubscriptSet := fun he hu hce ↦ by
    have hvG : _ ∈ ⋃ j, (C j).vertexSet := hfac_cov.symm ▸ he.right_mem
    obtain ⟨j, hvj⟩ := mem_iUnion.mp hvG
    by_cases hj : j = i₀
    · subst hj; rw [← hpart, mem_union] at hvj; rcases hvj with hv_odd | hv_even
      · exact (EdgeColor.flip_ne_self γ (hce.symm.trans (domOddCol hd₀ he hu hv_odd))).elim
      · exact hv_even
    · exact (EdgeColor.flip_ne_self γ
        (hce.symm.trans (domOddRight (hd_all j hj) he hu hvj he.edge_mem))).elim
  have hstep_even : ∀ {e : β} {u v : α} (he : G.IsLink e u v),
      u ∈ (C i₀).evenSubscriptSet → c ⟨e, he.edge_mem⟩ = γ →
      v ∈ (C i₀).oddSubscriptSet := fun he hu hce ↦ by
    have hvG : _ ∈ ⋃ j, (C j).vertexSet := hfac_cov.symm ▸ he.right_mem
    obtain ⟨j, hvj⟩ := mem_iUnion.mp hvG
    by_cases hj : j = i₀
    · subst hj; rw [← hpart, mem_union] at hvj; rcases hvj with hv_odd | hv_even
      · exact hv_odd
      · exact (EdgeColor.self_ne_flip γ (hce.symm.trans (domEvenCol hd₀ he hu hv_even))).elim
    · exact (EdgeColor.self_ne_flip γ
        (hce.symm.trans (domEvenRight (hd_all j hj) he hu hvj he.edge_mem))).elim
  have htrap : ∀ {u w : α} (p : G.Walk u w), p.IsAlternating c →
      ((u ∈ (C i₀).oddSubscriptSet →
          (∀ hp : ¬ p.Nil, p.firstColor c hp = γ.flip) → w ∈ (C i₀).vertexSet) ∧
       (u ∈ (C i₀).evenSubscriptSet →
          (∀ hp : ¬ p.Nil, p.firstColor c hp = γ) → w ∈ (C i₀).vertexSet)) := by
    intro u w p; induction p with
    | nil => exact fun _ ↦ ⟨fun hu _ ↦ hpart ▸ Or.inl hu, fun hu _ ↦ hpart ▸ Or.inr hu⟩
    | @cons u y w e he q ih =>
        intro halt; obtain ⟨hneq, hq_alt⟩ := (Walk.isAlternating_cons e he q c).mp halt
        refine ⟨fun hu hfc ↦ ?_, fun hu hfc ↦ ?_⟩
        · have hce : c ⟨e, he.edge_mem⟩ = γ.flip := by simpa using hfc Walk.not_nil_cons
          refine (ih hq_alt).2 (hstep_odd he hu hce) fun hq ↦ ?_
          exact EdgeColor.flip_injective (EdgeColor.ne_iff_eq_flip.mp (hce ▸ hneq hq)).symm
        · have hce : c ⟨e, he.edge_mem⟩ = γ := by simpa using hfc Walk.not_nil_cons
          refine (ih hq_alt).1 (hstep_even he hu hce) fun hq ↦ ?_
          exact EdgeColor.ne_iff_eq_flip.mp (hce ▸ hneq hq).symm
  intro hcc; obtain ⟨_, hcc_paths⟩ := (isColorConnected_iff G c).mp hcc
  let u := (C i₀).cycVert 0; let w := (C j₀).cycVert 0
  have hu_odd : u ∈ (C i₀).oddSubscriptSet :=
    (Walk.mem_oddSubscriptSet_iff_cycVert hC₀ _).mpr ⟨0, Even.zero, rfl⟩
  have hu_mem := (C i₀).mem_vertexSet_cycVert 0; have hw_mem := (C j₀).mem_vertexSet_cycVert 0
  have hu_G : u ∈ V(G) := hfac_cov ▸ mem_iUnion.mpr ⟨i₀, hu_mem⟩
  have hw_G : w ∈ V(G) := hfac_cov ▸ mem_iUnion.mpr ⟨j₀, hw_mem⟩
  have hw_not_i₀ : w ∉ (C i₀).vertexSet :=
    fun hw_i₀ ↦ Set.disjoint_left.mp (hfac_disj i₀ j₀ hj₀.symm) hw_i₀ hw_mem
  have huw : u ≠ w := fun h ↦ hw_not_i₀ (h ▸ hu_mem)
  obtain ⟨p, q, hp, hq, hdiff⟩ := hcc_paths u hu_G w hw_G huw
  have hp0 := p.not_nil_of_ne huw; have hq0 := q.not_nil_of_ne huw
  have hpq_ne : p.firstColor c hp0 ≠ q.firstColor c hq0 := (hdiff hp0 hq0).1
  rcases EdgeColor.eq_or_eq_flip (p.firstColor c hp0) γ with hp_γ | hp_flip
  · have hq_flip := EdgeColor.ne_iff_eq_flip.mp (hp_γ ▸ hpq_ne).symm
    exact hw_not_i₀ ((htrap q hq.isAlternating).1 hu_odd fun _ ↦ hq_flip)
  · exact hw_not_i₀ ((htrap p hp.isAlternating).1 hu_odd fun _ ↦ hp_flip)

/-- In a simple connected `2`-`M`-closed graph `G`, if `(G, c)` admits a minimum alternating cycle
factor `C` of size `k ≥ 2` whose adjacent cycles pairwise color-dominate one another, then `(G, c)`
is not color-connected. -/
theorem not_isColorConnected_of_min_factor_ge_two {G : Graph α β} [G.Simple]
    {c : G.TwoEdgeColoring} (hclosed : IsTwoMClosed G c) (hconn : G.Connected)
    {k : ℕ} (hk : 2 ≤ k) {x : Fin k → α} (C : ∀ i : Fin k, G.Walk (x i) (x i))
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hmin : ∀ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      G.IsAlternatingCycleFactor c x' C' → k ≤ k')
    (hpair : ∀ i j : Fin k, i ≠ j →
      (∃ u ∈ (C i).vertexSet, ∃ v ∈ (C j).vertexSet, G.Adj u v) →
        ColorDominates G c (C i) (C j) ∨ ColorDominates G c (C j) (C i)) :
    ¬ IsColorConnected G c := by
  obtain ⟨_, _, i₀, hi₀, _⟩ :=
    @exists_universal_dominator_of_isQuasiTransitive_of_isLocalTournament
      (Fin k) _ ⟨⟨0, by omega⟩⟩ (cycleDominationDigraph G c C)
      (isOriented_cycleDominationDigraph G c C)
      (preconnected_cycleDominationDigraph hconn hfac hpair)
      (isQuasiTransitive_cycleDominationDigraph hclosed hfac hpair)
      (isLocalTournament_cycleDominationDigraph hclosed hfac hpair)
      (no_three_cycle_cycleDominationDigraph hk hfac hmin)
  let j₀ : Fin k := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ≠ i₀ := fun heq ↦ by
    have hval := congrArg Fin.val heq
    by_cases h0 : i₀.val = 0 <;> simp [j₀, h0] at hval
    omega
  exact not_isColorConnected_of_universal_dominator hfac hj₀ fun j hj ↦ (hi₀ j hj).2

/-- Top-level contradiction ruling out `k ≥ 2` cycles in a minimum alternating cycle factor of a
simple `2`-`M`-closed color-connected graph. -/
theorem false_of_min_factor_ge_two {G : Graph α β} [G.Simple] {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) (hcc : IsColorConnected G c)
    {k : ℕ} (hk : 2 ≤ k) {x : Fin k → α} (C : ∀ i : Fin k, G.Walk (x i) (x i))
    (hfac : G.IsAlternatingCycleFactor c x C)
    (hmin : ∀ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      G.IsAlternatingCycleFactor c x' C' → k ≤ k')
    (hpair : ∀ i j : Fin k, i ≠ j →
      (∃ u ∈ (C i).vertexSet, ∃ v ∈ (C j).vertexSet, G.Adj u v) →
        ColorDominates G c (C i) (C j) ∨ ColorDominates G c (C j) (C i)) :
    False :=
  not_isColorConnected_of_min_factor_ge_two hclosed hcc.connected hk C hfac hmin hpair hcc

end MainProof

end Papers.arxiv_1810_04372
