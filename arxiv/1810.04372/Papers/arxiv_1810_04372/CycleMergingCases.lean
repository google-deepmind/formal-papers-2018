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

public import Papers.arxiv_1810_04372.CrossEdges

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Set.Card

/-!
# Pairwise Alternating Cycle Merging and Color-Domination Dichotomy

This module proves the pairwise cycle-merging / color-domination dichotomy from the proof of
Theorem 9 (`arXiv:1810.04372`, Section 2, lines 297–345): for any two vertex-disjoint alternating
cycles `C₁` and `C₂` joined by at least one edge in a loopless `2`-`M`-closed multigraph, either
`C₁` and `C₂` merge into a single alternating cycle on `C₁.vertexSet ∪ C₂.vertexSet`, or `C₁`
color-dominates `C₂`, or `C₂` color-dominates `C₁`.

## Main declarations

- **Color-domination invariance (`Papers.arxiv_1810_04372`)**:
  `DominatesWithColor.congr_right`, `ColorDominates.congr_right`,
  `DominatesWithColor.of_cycVert_shift_even`, `DominatesWithColor.of_cycVert_shift_odd`,
  `ColorDominates.iff_of_cycVert_shift_left`.
- **Constituent cycle-merging cases (`Papers.arxiv_1810_04372`)**:
  `exists_merge_of_mixed_oddSubscript_crossEdges`,
  `exists_merge_of_mixed_evenSubscript_crossEdges`,
  `exists_merge_of_monochromatic_chord`,
  `merge_or_dominatesWithColor_of_uniform_crossEdges`.
- **Pairwise merging / domination dichotomy (`Papers.arxiv_1810_04372`)**:
  `merge_or_colorDominates_of_adj_cycles`.

## Source correspondence

- `arXiv:1810.04372`, Section 2, proof of Theorem 9 (lines 297–308):
  `exists_merge_of_mixed_oddSubscript_crossEdges`.
- `arXiv:1810.04372`, Section 2, proof of Theorem 9 (line 316):
  `exists_merge_of_mixed_evenSubscript_crossEdges`.
- `arXiv:1810.04372`, Section 2, proof of Theorem 9 (lines 319–345):
  `exists_merge_of_monochromatic_chord`, `merge_or_dominatesWithColor_of_uniform_crossEdges`,
  `merge_or_colorDominates_of_adj_cycles`.

## Formalization notes

1. In the proof of Theorem 9 (`arXiv:1810.04372`, line 316), when edges from `x₁` to `P_{C₂}` take
   both colors, assuming `c[x₁, y_k]` is red and `c[x₁, y_{k+2}]` is blue for even `1`-based `k`
   makes `[x₂, y_{k+1}]` anti-parallel to `[x₁, y_{k+2}]` and hence red rather than blue, so
   `{[x₁, x₂], [y_{k+1}, y_{k+2}]}` is not a monochromatic good pair. Selecting a maximal
   contiguous red run on `P_{C₂}` directly yields an explicit alternating `(n + m)`-cycle on
   `V(C₁) ∪ V(C₂)` (`exists_merge_of_mixed_evenSubscript_crossEdges`).
2. In lines 336–339, selecting two distinct vertices of `I_{C₁}` (or `P_{C₁}`) joined by an edge of
   opposite color requires the graph to be loopless so that a self-loop at a single vertex does not
   masquerade as a chord (`[G.Loopless]`).
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

universe u v

section CycleMergingCases

variable {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring}

/-! ### Invariance of color domination under rotation, reversal, and right vertex-set equality -/

/-- Color domination with a fixed color `γ` depends on the dominated cycle only through its
alternating-cycle witness and vertex set. -/
theorem DominatesWithColor.congr_right {γ : EdgeColor} {x₁ x₂ y₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂} {D₂ : G.Walk y₂ y₂}
    (h : DominatesWithColor G c γ C₁ C₂) (hD₂ : D₂.IsAlternatingCycle c)
    (hv₂ : D₂.vertexSet = C₂.vertexSet) :
    DominatesWithColor G c γ C₁ D₂ := by
  obtain ⟨hC₁, _, hdisj, hadj, hodd_a, hev_a, hodd_c, hev_c, hodd_c2, hev_c2⟩ :=
    (dominatesWithColor_iff G c γ C₁ C₂).mp h
  exact (dominatesWithColor_iff G c γ C₁ D₂).mpr ⟨hC₁, hD₂, hv₂ ▸ hdisj,
    by simpa [hv₂] using hadj, hodd_a, hev_a, hodd_c, hev_c,
    by simpa [hv₂] using hodd_c2, by simpa [hv₂] using hev_c2⟩

/-- Color domination depends on the dominated cycle only through its alternating-cycle witness and
vertex set. -/
theorem ColorDominates.congr_right {x₁ x₂ y₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    {D₂ : G.Walk y₂ y₂} (h : ColorDominates G c C₁ C₂) (hD₂ : D₂.IsAlternatingCycle c)
    (hv₂ : D₂.vertexSet = C₂.vertexSet) :
    ColorDominates G c C₁ D₂ := by
  rw [colorDominates_iff_exists] at h ⊢
  exact h.imp fun _ hγ ↦ hγ.congr_right hD₂ hv₂

private lemma oddSubscriptSet_eq_of_shift_even {x y : α} {C : G.Walk x x} {D : G.Walk y y}
    (hC : C.IsAlternatingCycle c) (hD : D.IsAlternatingCycle c) {s : ℤ} (hs : Even s)
    (hshift : ∀ t : ℤ, D.cycVert t = C.cycVert (s + t)) :
    D.oddSubscriptSet = C.oddSubscriptSet ∧ D.evenSubscriptSet = C.evenSubscriptSet := by
  refine ⟨Set.ext fun z ↦ ?_, Set.ext fun z ↦ ?_⟩
  · simp only [Walk.mem_oddSubscriptSet_iff_cycVert hD, Walk.mem_oddSubscriptSet_iff_cycVert hC,
      hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, ht.sub hs, by rwa [show s + (t - s) = t by omega]⟩⟩
  · simp only [Walk.mem_evenSubscriptSet_iff_cycVert hD, Walk.mem_evenSubscriptSet_iff_cycVert hC,
      hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs.add_odd ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, Odd.sub_even ht hs, by rwa [show s + (t - s) = t by omega]⟩⟩

private lemma oddSubscriptSet_eq_of_shift_odd {x y : α} {C : G.Walk x x} {D : G.Walk y y}
    (hC : C.IsAlternatingCycle c) (hD : D.IsAlternatingCycle c) {s : ℤ} (hs : ¬ Even s)
    (hshift : ∀ t : ℤ, D.cycVert t = C.cycVert (s + t)) :
    D.oddSubscriptSet = C.evenSubscriptSet ∧ D.evenSubscriptSet = C.oddSubscriptSet := by
  have hs_odd : Odd s := Int.not_even_iff_odd.mp hs
  refine ⟨Set.ext fun z ↦ ?_, Set.ext fun z ↦ ?_⟩
  · simp only [Walk.mem_oddSubscriptSet_iff_cycVert hD, Walk.mem_evenSubscriptSet_iff_cycVert hC,
      hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs_odd.add_even ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, ht.sub_odd hs_odd, by rwa [show s + (t - s) = t by omega]⟩⟩
  · simp only [Walk.mem_evenSubscriptSet_iff_cycVert hD, Walk.mem_oddSubscriptSet_iff_cycVert hC,
      hshift]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨s + t, hs_odd.add_odd ht, hz⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t - s, Even.sub_odd ht hs_odd, by rwa [show s + (t - s) = t by omega]⟩⟩

/-- Shifting the cyclic indexing of the dominating alternating cycle by an even integer preserves
domination with color `γ`. -/
theorem DominatesWithColor.of_cycVert_shift_even {γ : EdgeColor} {x₁ y₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {D₁ : G.Walk y₁ y₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) {s : ℤ} (hs : Even s)
    (hshift : ∀ t : ℤ, D₁.cycVert t = C₁.cycVert (s + t))
    (h : DominatesWithColor G c γ D₁ C₂) :
    DominatesWithColor G c γ C₁ C₂ := by
  obtain ⟨hD₁, hC₂, hdisj, hadj, hodd_a, hev_a, hodd_c, hev_c, hodd_c2, hev_c2⟩ :=
    (dominatesWithColor_iff G c γ D₁ C₂).mp h
  obtain ⟨hodd_eq, hev_eq⟩ := oddSubscriptSet_eq_of_shift_even hC₁ hD₁ hs hshift
  have hv₁ : D₁.vertexSet = C₁.vertexSet := by
    rw [← Walk.oddSubscriptSet_union_evenSubscriptSet hD₁,
      ← Walk.oddSubscriptSet_union_evenSubscriptSet hC₁, hodd_eq, hev_eq]
  exact (dominatesWithColor_iff G c γ C₁ C₂).mpr ⟨hC₁, hC₂, hv₁ ▸ hdisj,
    by simpa [hv₁] using hadj, by simpa [hodd_eq] using hodd_a, by simpa [hev_eq] using hev_a,
    by simpa [hodd_eq] using hodd_c, by simpa [hev_eq] using hev_c,
    by simpa [hodd_eq] using hodd_c2, by simpa [hev_eq] using hev_c2⟩

/-- Shifting the cyclic indexing of the dominating alternating cycle by an odd integer flips the
domination color from `γ` to `γ.flip`. -/
theorem DominatesWithColor.of_cycVert_shift_odd {γ : EdgeColor} {x₁ y₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {D₁ : G.Walk y₁ y₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) {s : ℤ} (hs : ¬ Even s)
    (hshift : ∀ t : ℤ, D₁.cycVert t = C₁.cycVert (s + t))
    (h : DominatesWithColor G c γ D₁ C₂) :
    DominatesWithColor G c γ.flip C₁ C₂ := by
  obtain ⟨hD₁, hC₂, hdisj, hadj, hodd_a, hev_a, hodd_c, hev_c, hodd_c2, hev_c2⟩ :=
    (dominatesWithColor_iff G c γ D₁ C₂).mp h
  obtain ⟨hodd_eq, hev_eq⟩ := oddSubscriptSet_eq_of_shift_odd hC₁ hD₁ hs hshift
  have hv₁ : D₁.vertexSet = C₁.vertexSet := by
    rw [← Walk.oddSubscriptSet_union_evenSubscriptSet hD₁,
      ← Walk.oddSubscriptSet_union_evenSubscriptSet hC₁, hodd_eq, hev_eq, Set.union_comm]
  exact (dominatesWithColor_iff G c γ.flip C₁ C₂).mpr ⟨hC₁, hC₂, hv₁ ▸ hdisj,
    by simpa [hv₁] using hadj, by simpa [hev_eq] using hev_a, by simpa [hodd_eq] using hodd_a,
    by simpa [hev_eq] using hev_c, by simpa [hodd_eq, EdgeColor.flip_flip] using hodd_c,
    by simpa [hev_eq] using hev_c2, by simpa [hodd_eq, EdgeColor.flip_flip] using hodd_c2⟩

/-- Color domination is invariant under any cyclic rotation of the dominating alternating cycle. -/
theorem ColorDominates.iff_of_cycVert_shift_left {x₁ y₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {D₁ : G.Walk y₁ y₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hD₁ : D₁.IsAlternatingCycle c) (s : ℤ)
    (hshift : ∀ t : ℤ, D₁.cycVert t = C₁.cycVert (s + t)) :
    ColorDominates G c D₁ C₂ ↔ ColorDominates G c C₁ C₂ := by
  have hshift_inv : ∀ t : ℤ, C₁.cycVert t = D₁.cycVert (-s + t) :=
    fun t ↦ by rw [hshift (-s + t)]; congr 1; omega
  rw [colorDominates_iff_exists, colorDominates_iff_exists]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · by_cases hs : Even s
    · exact ⟨γ, hγ.of_cycVert_shift_even hC₁ hs hshift⟩
    · exact ⟨γ.flip, hγ.of_cycVert_shift_odd hC₁ hs hshift⟩
  · by_cases hs : Even (-s)
    · exact ⟨γ, hγ.of_cycVert_shift_even hD₁ hs hshift_inv⟩
    · exact ⟨γ.flip, hγ.of_cycVert_shift_odd hD₁ hs hshift_inv⟩

/-! ### Private cycle-merging and cross-edge color helpers -/

private abbrev HasMerge {x₁ x₂ : α} (c : G.TwoEdgeColoring) (C₁ : G.Walk x₁ x₁)
    (C₂ : G.Walk x₂ x₂) : Prop :=
  ∃ (z : α) (M : G.Walk z z), M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet

private abbrev cycEdgeColor {x : α} (c : G.TwoEdgeColoring) {C : G.Walk x x}
    (hC : C.IsAlternatingCycle c) (i : ℤ) : EdgeColor :=
  c ⟨C.cycEdge hC.isCycle.not_nil i, (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩

private lemma color_eq_of_val_eq (c : G.TwoEdgeColoring) {e₁ e₂ : β} {h₁ : e₁ ∈ E(G)}
    {h₂ : e₂ ∈ E(G)} (heq : e₁ = e₂) : c ⟨e₁, h₁⟩ = c ⟨e₂, h₂⟩ :=
  congrArg c (Subtype.ext heq)

private lemma cycEdge_color_of_zero {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {γ : EdgeColor} (h0 : cycEdgeColor c hC 0 = γ) (i : ℤ) :
    c ⟨C.cycEdge hC.isCycle.not_nil i, (C.isLink_cycEdge hC.isCycle.not_nil i).edge_mem⟩ =
      if Even i then γ else γ.flip := by
  have hc0 := C.color_cycEdge hC 0; simp only [Even.zero, ↓reduceIte] at hc0
  simpa [hc0.symm.trans h0] using C.color_cycEdge hC i

private lemma cycEdgeColor_of_shift {x y : α} {C : G.Walk x x} {D : G.Walk y y}
    (hC : C.IsAlternatingCycle c) (hD : D.IsAlternatingCycle c) {γ : EdgeColor}
    (hc : cycEdgeColor c hC 0 = γ) {s : ℤ}
    (he : ∀ i : ℤ, D.cycEdge hD.isCycle.not_nil i = C.cycEdge hC.isCycle.not_nil (s + i)) :
    cycEdgeColor c hD 0 = if Even s then γ else γ.flip :=
  (color_eq_of_val_eq c (h₂ := (C.isLink_cycEdge hC.isCycle.not_nil s).edge_mem)
    (by simpa using he 0)).trans (cycEdge_color_of_zero hC hc s)

private lemma cycVert_eq_of_sub_eq_mul {x : α} (C : G.Walk x x) {a b q : ℤ}
    (h : a - b = (C.length : ℤ) * q) : C.cycVert a = C.cycVert b := by
  rw [← C.cycVert_emod a, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (h ▸ Int.mul_emod_right _ _),
    C.cycVert_emod]

private lemma even_toNat_emod {m : ℕ} (hm_pos : 0 < m) (hm_ev : Even m) {z : ℤ} (hz : Even z) :
    Even (z % (m : ℤ)).toNat := by
  rw [← Int.even_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
  obtain ⟨m₂, hm₂⟩ := hm_ev; obtain ⟨qz, hqz⟩ := hz
  have hdiv := Int.mul_ediv_add_emod z (m : ℤ)
  generalize z / (m : ℤ) = qd, z % (m : ℤ) = rem at hdiv ⊢
  rw [hm₂, Nat.cast_add, add_mul] at hdiv
  generalize (m₂ : ℤ) * qd = p at hdiv
  exact ⟨qz - p, by omega⟩

private lemma exists_color_transition (g : ℕ → EdgeColor) {δ : EdgeColor} (h0 : g 0 = δ)
    {k : ℕ} (hk : g k = δ.flip) :
    ∃ r : ℕ, r < k ∧ g r = δ ∧ g (r + 1) = δ.flip := by
  induction k with
  | zero => exact (EdgeColor.self_ne_flip δ (h0.symm.trans hk)).elim
  | succ k ih =>
      by_cases hk' : g k = δ.flip
      · obtain ⟨r, hr, hr0, hr1⟩ := ih hk'
        exact ⟨r, by omega, hr0, hr1⟩
      · refine ⟨k, Nat.lt_succ_self k, ?_, hk⟩
        simpa [EdgeColor.flip_flip] using EdgeColor.ne_iff_eq_flip.mp hk'

private lemma vertexSet_finite_of_altCycle {x : α} {C : G.Walk x x}
    (hC : C.IsAlternatingCycle c) : C.vertexSet.Finite :=
  Walk.oddSubscriptSet_union_evenSubscriptSet hC ▸
    C.oddSubscriptSet_finite.union C.evenSubscriptSet_finite

private lemma merge_cycle_of_bipartite_idx {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (γ : EdgeColor)
    (isLeft : ℕ → Bool) (idx : ℕ → ℕ) (vAt : ℕ → α)
    (hvAt : ∀ s, vAt s = if isLeft s then C₁.cycVert (idx s) else C₂.cycVert (idx s))
    (hbound₁ : ∀ t < C₁.length + C₂.length, isLeft t = true → idx t < C₁.length)
    (hbound₂ : ∀ t < C₁.length + C₂.length, isLeft t = false → idx t < C₂.length)
    (hinj₁ : ∀ a < C₁.length + C₂.length, ∀ b < C₁.length + C₂.length,
      isLeft a = true → isLeft b = true → idx a = idx b → a = b)
    (hinj₂ : ∀ a < C₁.length + C₂.length, ∀ b < C₁.length + C₂.length,
      isLeft a = false → isLeft b = false → idx a = idx b → a = b)
    (e : Fin (C₁.length + C₂.length) → β)
    (hlink : ∀ t : Fin (C₁.length + C₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (C₁.length + C₂.length))))
    (hcol : ∀ t : Fin (C₁.length + C₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then γ else γ.flip) :
    HasMerge c C₁ C₂ := by
  let k := C₁.length + C₂.length
  let v : Fin k → α := fun t ↦ vAt t.val
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    dsimp only [v] at hab; rw [hvAt a.val, hvAt b.val] at hab
    cases ha : isLeft a.val <;> cases hb : isLeft b.val
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
      exact Fin.ext (hinj₂ a.val a.isLt b.val b.isLt ha hb
        (C₂.cycVert_add_nat_inj hC₂.isCycle 0 (hbound₂ a.val a.isLt ha)
          (hbound₂ b.val b.isLt hb) (by simpa using hab)))
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
      exact (Set.disjoint_left.mp hdisj (hab ▸ C₁.mem_vertexSet_cycVert _)
        (C₂.mem_vertexSet_cycVert _)).elim
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
      exact (Set.disjoint_left.mp hdisj (C₁.mem_vertexSet_cycVert _)
        (hab ▸ C₂.mem_vertexSet_cycVert _)).elim
    · simp only [ha, hb, ↓reduceIte] at hab
      exact Fin.ext (hinj₁ a.val a.isLt b.val b.isLt ha hb
        (C₁.cycVert_add_nat_inj hC₁.isCycle 0 (hbound₁ a.val a.isLt ha)
          (hbound₁ b.val b.isLt hb) (by simpa using hab)))
  have hge : 2 ≤ k := Nat.le_trans hC₁.two_le_length (Nat.le_add_right _ _)
  obtain ⟨M, hM, _, hM_vset, _, _⟩ := exists_isAlternatingCycle_of_fin
    (hC₁.even_length.add hC₂.even_length) hge γ v hv_inj e hlink hcol
  have hfin₁ := vertexSet_finite_of_altCycle hC₁
  have hfin₂ := vertexSet_finite_of_altCycle hC₂
  have hcard_u : (C₁.vertexSet ∪ C₂.vertexSet).ncard = k := by
    rw [Set.ncard_union_eq hdisj hfin₁ hfin₂, hC₁.ncard_vertexSet, hC₂.ncard_vertexSet]
  have hcard_r : (Set.range v).ncard = k := by
    rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
  refine ⟨_, M, hM, hM_vset.trans (Set.eq_of_subset_of_ncard_le ?_ (by omega) (hfin₁.union hfin₂))⟩
  rintro _ ⟨t, rfl⟩; dsimp only [v]; rw [hvAt t.val]; split_ifs
  · exact Or.inl (C₁.mem_vertexSet_cycVert _)
  · exact Or.inr (C₂.mem_vertexSet_cycVert _)

private noncomputable def crossEdge {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) (i j : ℤ) : β :=
  (hadj (C₁.cycVert i) (C₁.mem_vertexSet_cycVert i)
    (C₂.cycVert j) (C₂.mem_vertexSet_cycVert j)).choose

private lemma crossEdge_isLink {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) (i j : ℤ) :
    G.IsLink (crossEdge hadj i j) (C₁.cycVert i) (C₂.cycVert j) :=
  (hadj (C₁.cycVert i) (C₁.mem_vertexSet_cycVert i)
    (C₂.cycVert j) (C₂.mem_vertexSet_cycVert j)).choose_spec

private noncomputable abbrev crossColor {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (c : G.TwoEdgeColoring) (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (i j : ℤ) : EdgeColor :=
  c ⟨crossEdge hadj i j, (crossEdge_isLink hadj i j).edge_mem⟩

private lemma isLink_color_eq_crossColor {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0) {i j : ℤ} {e : β}
    (he : G.IsLink e (C₁.cycVert i) (C₂.cycVert j)) :
    c ⟨e, he.edge_mem⟩ = crossColor c hadj i j := by
  by_cases hpar : Even i ↔ Even j
  · simpa using parallel_even_parity_color hC₁ hC₂ hdisj hno_merge hadj hc0 hpar 0
      (crossEdge_isLink hadj i j) (by simpa using he)
  · simpa using parallel_odd_parity_color hC₁ hC₂ hdisj hno_merge hadj hc0 (by tauto) 0
      (crossEdge_isLink hadj i j) (by simpa using he)

private lemma crossColor_congr {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0) {i i' j j' : ℤ}
    (hi : C₁.cycVert i = C₁.cycVert i') (hj : C₂.cycVert j = C₂.cycVert j') :
    crossColor c hadj i j = crossColor c hadj i' j' :=
  isLink_color_eq_crossColor hC₁ hC₂ hdisj hno_merge hadj hc0
    (hi ▸ hj ▸ crossEdge_isLink hadj i j)

private lemma crossColor_even_shift {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0) {i j : ℤ} (hpar : Even i ↔ Even j)
    (k : ℤ) :
    crossColor c hadj (i + k) (j + k) =
      if Even k then crossColor c hadj i j else (crossColor c hadj i j).flip :=
  parallel_even_parity_color hC₁ hC₂ hdisj hno_merge hadj hc0 hpar k
    (crossEdge_isLink hadj i j) (crossEdge_isLink hadj (i + k) (j + k))

private lemma crossColor_odd_shift {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v)
    (hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0) {i j : ℤ} (hpar : Even i ↔ ¬ Even j)
    (k : ℤ) :
    crossColor c hadj (i + k) (j - k) =
      if Even k then crossColor c hadj i j else (crossColor c hadj i j).flip :=
  parallel_odd_parity_color hC₁ hC₂ hdisj hno_merge hadj hc0 hpar k
    (crossEdge_isLink hadj i j) (crossEdge_isLink hadj (i + k) (j - k))

private lemma cycEdge_color_nat_eq {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {γ : EdgeColor} (h0 : cycEdgeColor c hC 0 = γ) {e : β} {he : e ∈ E(G)} (k t : ℕ)
    (heq : e = C.cycEdge hC.isCycle.not_nil (k : ℤ)) (hpar : Even k ↔ Even t) :
    c ⟨e, he⟩ = if Even t then γ else γ.flip := by
  refine (color_eq_of_val_eq c (h₂ := (C.isLink_cycEdge hC.isCycle.not_nil (k : ℤ)).edge_mem)
    heq).trans ((cycEdge_color_of_zero hC h0 (k : ℤ)).trans ?_)
  by_cases ht : Even t <;> simp [Int.even_natCast, ht, hpar]

private lemma cycEdge_color_nat_eq_flip {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    {γ : EdgeColor} (h0 : cycEdgeColor c hC 0 = γ) {e : β} {he : e ∈ E(G)} (k t : ℕ)
    (heq : e = C.cycEdge hC.isCycle.not_nil (k : ℤ)) (hpar : Even k ↔ ¬ Even t) :
    c ⟨e, he⟩ = if Even t then γ.flip else γ.flip.flip := by
  refine (color_eq_of_val_eq c (h₂ := (C.isLink_cycEdge hC.isCycle.not_nil (k : ℤ)).edge_mem)
    heq).trans ((cycEdge_color_of_zero hC h0 (k : ℤ)).trans ?_)
  by_cases ht : Even t <;> simp [Int.even_natCast, EdgeColor.flip_flip, ht, hpar]

private def fourBlockVert {x₁ x₂ : α} (C₁ : G.Walk x₁ x₁) (C₂ : G.Walk x₂ x₂) (s : ℕ) : α :=
  if s % 4 = 0 then C₂.cycVert (2 * (s / 4) : ℕ)
  else if s % 4 = 1 then C₂.cycVert (2 * (s / 4) + 1 : ℕ)
  else if s % 4 = 2 then C₁.cycVert (2 * (s / 4) + 1 : ℕ)
  else C₁.cycVert (2 * (s / 4) : ℕ)

private noncomputable def fourBlockEdge {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) (t : ℕ) : β :=
  if t % 4 = 0 then C₂.cycEdge hC₂.isCycle.not_nil (2 * (t / 4) : ℕ)
  else if t % 4 = 1 then crossEdge hadj (2 * (t / 4) + 1 : ℕ) (2 * (t / 4) + 1 : ℕ)
  else if t % 4 = 2 then C₁.cycEdge hC₁.isCycle.not_nil (2 * (t / 4) : ℕ)
  else crossEdge hadj (2 * (t / 4) : ℕ) (2 * (t / 4) + 2 : ℕ)

private lemma fourBlock_isLink {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) (t : ℕ) :
    G.IsLink (fourBlockEdge hC₁ hC₂ hadj t)
      (fourBlockVert C₁ C₂ t) (fourBlockVert C₁ C₂ (t + 1)) := by
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with hr | hr | hr | hr
  · simp only [fourBlockEdge, fourBlockVert, hr, show (t + 1) % 4 = 1 by omega,
      show (t + 1) / 4 = t / 4 by omega, ↓reduceIte]
    simpa [Nat.cast_add, Nat.cast_one] using C₂.isLink_cycEdge hC₂.isCycle.not_nil (2 * (t / 4) : ℕ)
  · simp only [fourBlockEdge, fourBlockVert, hr, show (t + 1) % 4 = 2 by omega,
      show (t + 1) / 4 = t / 4 by omega, ↓reduceIte]
    exact (crossEdge_isLink hadj (2 * (t / 4) + 1 : ℕ) (2 * (t / 4) + 1 : ℕ)).symm
  · simp only [fourBlockEdge, fourBlockVert, hr, show (t + 1) % 4 = 3 by omega,
      show (t + 1) / 4 = t / 4 by omega, ↓reduceIte]
    simpa [Nat.cast_add, Nat.cast_one] using
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil (2 * (t / 4) : ℕ)).symm
  · simp only [fourBlockEdge, fourBlockVert, hr, show (t + 1) % 4 = 0 by omega,
      show 2 * ((t + 1) / 4) = 2 * (t / 4) + 2 by omega, ↓reduceIte]
    exact crossEdge_isLink hadj (2 * (t / 4) : ℕ) (2 * (t / 4) + 2 : ℕ)

private lemma fourBlock_color {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : cycEdgeColor c hC₁ 0 = γ) (hc₂ : cycEdgeColor c hC₂ 0 = γ)
    (h00 : crossColor c hadj 0 0 = γ) (h02 : crossColor c hadj 0 2 = γ.flip)
    {e : β} {he : e ∈ E(G)} (t : ℕ) (he_eq : e = fourBlockEdge hC₁ hC₂ hadj t) :
    c ⟨e, he⟩ = if Even t then γ else γ.flip := by
  have hc0 := hc₁.trans hc₂.symm
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with hr | hr | hr | hr
  · have hev : Even t := ⟨2 * (t / 4), by omega⟩
    exact cycEdge_color_nat_eq hC₂ hc₂ (2 * (t / 4)) t (by simpa [fourBlockEdge, hr] using he_eq)
      ⟨fun _ ↦ hev, fun _ ↦ ⟨t / 4, by omega⟩⟩
  · have hodd : ¬ Even t := fun ⟨q, hq⟩ ↦ by omega
    have hce : c ⟨e, he⟩ = crossColor c hadj (2 * (t / 4) + 1 : ℕ) (2 * (t / 4) + 1 : ℕ) :=
      color_eq_of_val_eq c (by simpa [fourBlockEdge, hr] using he_eq)
    have hsh := crossColor_even_shift (i := 0) (j := 0) hC₁ hC₂ hdisj hno_merge hadj hc0
      Iff.rfl (2 * (t / 4) + 1 : ℕ)
    have hkn : ¬ Even ((2 * (t / 4) + 1 : ℕ) : ℤ) := by
      rw [Int.even_natCast]; exact fun ⟨q, hq⟩ ↦ by omega
    rw [hce, show ((2 * (t / 4) + 1 : ℕ) : ℤ) = 0 + (2 * (t / 4) + 1 : ℕ) by omega, hsh]
    simp only [hkn, hodd, ↓reduceIte, h00]
  · have hev : Even t := ⟨2 * (t / 4) + 1, by omega⟩
    exact cycEdge_color_nat_eq hC₁ hc₁ (2 * (t / 4)) t (by simpa [fourBlockEdge, hr] using he_eq)
      ⟨fun _ ↦ hev, fun _ ↦ ⟨t / 4, by omega⟩⟩
  · have hodd : ¬ Even t := fun ⟨q, hq⟩ ↦ by omega
    have hce : c ⟨e, he⟩ = crossColor c hadj (2 * (t / 4) : ℕ) (2 * (t / 4) + 2 : ℕ) :=
      color_eq_of_val_eq c (by simpa [fourBlockEdge, hr] using he_eq)
    have hsh := crossColor_even_shift (i := 0) (j := 2) hC₁ hC₂ hdisj hno_merge hadj hc0
      (by decide) (2 * (t / 4) : ℕ)
    have hke : Even ((2 * (t / 4) : ℕ) : ℤ) := by
      rw [Int.even_natCast]; exact ⟨t / 4, by omega⟩
    rw [hce, show ((2 * (t / 4) : ℕ) : ℤ) = 0 + (2 * (t / 4) : ℕ) by omega,
      show ((2 * (t / 4) + 2 : ℕ) : ℤ) = 2 + (2 * (t / 4) : ℕ) by omega, hsh]
    simp only [hke, hodd, ↓reduceIte, h02]

/-! ### Cycle merging under mixed cross-edge colors to odd-subscript vertices -/

private lemma merge_case1_le {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : cycEdgeColor c hC₁ 0 = γ) (hc₂ : cycEdgeColor c hC₂ 0 = γ)
    (h00 : crossColor c hadj 0 0 = γ) (h02 : crossColor c hadj 0 2 = γ.flip)
    (hnm : C₁.length ≤ C₂.length) (hm4 : 4 ≤ C₂.length) :
    HasMerge c C₁ C₂ := by
  obtain ⟨n₂, hn₂⟩ := hC₁.even_length; obtain ⟨m₂, hm₂⟩ := hC₂.even_length
  have hn2 := hC₁.two_le_length
  let isLeft : ℕ → Bool := fun t ↦ decide (t < 2 * C₁.length ∧ (t % 4 = 2 ∨ t % 4 = 3))
  let idx : ℕ → ℕ := fun t ↦
    if t < 2 * C₁.length then
      if t % 4 = 0 ∨ t % 4 = 3 then 2 * (t / 4) else 2 * (t / 4) + 1
    else C₁.length + (t - 2 * C₁.length)
  let vAt : ℕ → α := fun s ↦
    if s < 2 * C₁.length then fourBlockVert C₁ C₂ s
    else C₂.cycVert (C₁.length + (s - 2 * C₁.length) : ℕ)
  let e : Fin (C₁.length + C₂.length) → β := fun t ↦
    if t.val < 2 * C₁.length then fourBlockEdge hC₁ hC₂ hadj t.val
    else C₂.cycEdge hC₂.isCycle.not_nil (C₁.length + (t.val - 2 * C₁.length) : ℕ)
  have hlink : ∀ t : Fin (C₁.length + C₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (C₁.length + C₂.length))) := fun t ↦ by
    dsimp only [vAt]
    by_cases ht : t.val < 2 * C₁.length
    · simp only [e, ht, ↓reduceIte]
      have hfb := fourBlock_isLink hC₁ hC₂ hadj t.val
      by_cases hlt' : t.val + 1 < 2 * C₁.length
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < C₁.length + C₂.length)]
        simp only [hlt', ↓reduceIte]; exact hfb
      · have hfb_end : fourBlockVert C₁ C₂ (t.val + 1) = C₂.cycVert (C₁.length : ℕ) := by
          simp only [fourBlockVert, show (t.val + 1) % 4 = 0 by omega,
            show 2 * ((t.val + 1) / 4) = C₁.length by omega, ↓reduceIte]
        by_cases hnm_eq : C₁.length = C₂.length
        · rw [show t.val + 1 = C₁.length + C₂.length by omega, Nat.mod_self]
          simp only [show 0 < 2 * C₁.length by omega, fourBlockVert, Nat.zero_mod, Nat.zero_div,
            mul_zero, ↓reduceIte, Nat.cast_zero]
          exact (cycVert_eq_of_sub_eq_mul C₂ (a := (C₁.length : ℕ)) (b := 0) (q := 1)
            (by omega)) ▸ (hfb_end ▸ hfb)
        · rw [show t.val + 1 = 2 * C₁.length by omega,
            Nat.mod_eq_of_lt (by omega : 2 * C₁.length < C₁.length + C₂.length)]
          simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, add_zero]
          exact hfb_end ▸ hfb
    · simp only [e, ht, ↓reduceIte]
      by_cases hlast : t.val + 1 = C₁.length + C₂.length
      · rw [hlast, Nat.mod_self]
        simp only [show 0 < 2 * C₁.length by omega, fourBlockVert, Nat.zero_mod, Nat.zero_div,
          mul_zero, ↓reduceIte, Nat.cast_zero]
        exact (cycVert_eq_of_sub_eq_mul C₂
          (a := ((C₁.length + (t.val - 2 * C₁.length) : ℕ) : ℤ) + 1) (b := 0) (q := 1)
          (by omega)) ▸ C₂.isLink_cycEdge hC₂.isCycle.not_nil _
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < C₁.length + C₂.length)]
        simp only [show ¬ t.val + 1 < 2 * C₁.length by omega, ↓reduceIte]
        exact (show ((C₁.length + (t.val - 2 * C₁.length) : ℕ) : ℤ) + 1 =
          ((C₁.length + (t.val + 1 - 2 * C₁.length) : ℕ) : ℤ) by omega) ▸
          C₂.isLink_cycEdge hC₂.isCycle.not_nil _
  have hcol : ∀ t : Fin (C₁.length + C₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then γ else γ.flip := fun t ↦ by
    by_cases ht : t.val < 2 * C₁.length
    · exact fourBlock_color hC₁ hC₂ hdisj hno_merge hadj hc₁ hc₂ h00 h02 t.val
        (by simp only [e, ht, ↓reduceIte])
    · exact cycEdge_color_nat_eq hC₂ hc₂ (C₁.length + (t.val - 2 * C₁.length)) t.val
        (by simp [e, ht]) ⟨fun ⟨q, hq⟩ ↦ ⟨q + n₂, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q - n₂, by omega⟩⟩
  refine merge_cycle_of_bipartite_idx hC₁ hC₂ hdisj γ isLeft idx vAt ?_ ?_ ?_ ?_ ?_ e hlink hcol
  · intro s; simp only [vAt, fourBlockVert, isLeft, idx, decide_eq_true_eq]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro t _ hL; rw [decide_eq_true_eq] at hL; simp only [idx, hL.1, ↓reduceIte]
    split_ifs <;> omega
  · intro t hlt hR; rw [decide_eq_false_iff_not] at hR; dsimp only [idx]; split_ifs <;> omega
  · intro a _ b _ ha hb hab; rw [decide_eq_true_eq] at ha hb
    simp only [idx, ha.1, hb.1, ↓reduceIte] at hab; split_ifs at hab <;> omega
  · intro a ha_lt b hb_lt ha hb hab; rw [decide_eq_false_iff_not] at ha hb
    dsimp only [idx] at hab; split_ifs at hab <;> omega

private lemma merge_case1_gt {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : cycEdgeColor c hC₁ 0 = γ) (hc₂ : cycEdgeColor c hC₂ 0 = γ)
    (h00 : crossColor c hadj 0 0 = γ) (h02 : crossColor c hadj 0 2 = γ.flip)
    (hmn : C₂.length < C₁.length) (hm4 : 4 ≤ C₂.length) :
    HasMerge c C₁ C₂ := by
  obtain ⟨n₂, hn₂⟩ := hC₁.even_length; obtain ⟨m₂, hm₂⟩ := hC₂.even_length
  have hc0 := hc₁.trans hc₂.symm
  let isLeft : ℕ → Bool := fun t ↦
    decide ((t < 2 * C₂.length - 4 ∧ (t % 4 = 2 ∨ t % 4 = 3)) ∨ 2 * C₂.length - 2 ≤ t)
  let idx : ℕ → ℕ := fun t ↦
    if t < 2 * C₂.length - 4 then
      if t % 4 = 0 ∨ t % 4 = 3 then 2 * (t / 4) else 2 * (t / 4) + 1
    else if t = 2 * C₂.length - 4 then C₂.length - 2
    else if t = 2 * C₂.length - 3 then C₂.length - 1
    else C₁.length - 1 - (t - (2 * C₂.length - 2))
  let vAt : ℕ → α := fun s ↦
    if s < 2 * C₂.length - 4 then fourBlockVert C₁ C₂ s
    else if s = 2 * C₂.length - 4 then C₂.cycVert (C₂.length - 2 : ℕ)
    else if s = 2 * C₂.length - 3 then C₂.cycVert (C₂.length - 1 : ℕ)
    else C₁.cycVert (C₁.length - 1 - (s - (2 * C₂.length - 2)) : ℕ)
  let e : Fin (C₁.length + C₂.length) → β := fun t ↦
    if t.val < 2 * C₂.length - 4 then fourBlockEdge hC₁ hC₂ hadj t.val
    else if t.val = 2 * C₂.length - 4 then C₂.cycEdge hC₂.isCycle.not_nil (C₂.length - 2 : ℕ)
    else if t.val = 2 * C₂.length - 3 then crossEdge hadj (C₁.length - 1 : ℕ) (C₂.length - 1 : ℕ)
    else if t.val + 1 < C₁.length + C₂.length then
      C₁.cycEdge hC₁.isCycle.not_nil (C₁.length - 2 - (t.val - (2 * C₂.length - 2)) : ℕ)
    else crossEdge hadj (C₂.length - 2 : ℕ) 0
  have hlink : ∀ t : Fin (C₁.length + C₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (C₁.length + C₂.length))) := fun t ↦ by
    dsimp only [vAt]
    by_cases ht : t.val < 2 * C₂.length - 4
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < C₁.length + C₂.length)]
      simp only [e, ht, ↓reduceIte]
      have hfb := fourBlock_isLink hC₁ hC₂ hadj t.val
      by_cases hlt' : t.val + 1 < 2 * C₂.length - 4
      · simp only [hlt', ↓reduceIte]; exact hfb
      · rw [show t.val + 1 = 2 * C₂.length - 4 by omega] at hfb ⊢
        simp only [lt_self_iff_false, ↓reduceIte]
        simpa [fourBlockVert, show (2 * C₂.length - 4) % 4 = 0 by omega,
          show 2 * ((2 * C₂.length - 4) / 4) = C₂.length - 2 by omega] using hfb
    · by_cases ht4 : t.val = 2 * C₂.length - 4
      · have he_t : e t = C₂.cycEdge hC₂.isCycle.not_nil (C₂.length - 2 : ℕ) := by
          dsimp only [e]; split_ifs; rfl
        rw [he_t, show t.val + 1 = 2 * C₂.length - 3 by omega,
          Nat.mod_eq_of_lt (by omega : 2 * C₂.length - 3 < C₁.length + C₂.length), ht4]
        simp only [lt_self_iff_false, show ¬ 2 * C₂.length - 3 < 2 * C₂.length - 4 by omega,
          show 2 * C₂.length - 3 ≠ 2 * C₂.length - 4 by omega, ↓reduceIte]
        exact (show ((C₂.length - 2 : ℕ) : ℤ) + 1 = ((C₂.length - 1 : ℕ) : ℤ) by omega) ▸
          C₂.isLink_cycEdge hC₂.isCycle.not_nil (C₂.length - 2 : ℕ)
      · by_cases ht3 : t.val = 2 * C₂.length - 3
        · have he_t : e t = crossEdge hadj (C₁.length - 1 : ℕ) (C₂.length - 1 : ℕ) := by
            dsimp only [e]; split_ifs; rfl
          rw [he_t, show t.val + 1 = 2 * C₂.length - 2 by omega,
            Nat.mod_eq_of_lt (by omega : 2 * C₂.length - 2 < C₁.length + C₂.length), ht3]
          simp only [show ¬ 2 * C₂.length - 3 < 2 * C₂.length - 4 by omega,
            show 2 * C₂.length - 3 ≠ 2 * C₂.length - 4 by omega,
            show ¬ 2 * C₂.length - 2 < 2 * C₂.length - 4 by omega,
            show 2 * C₂.length - 2 ≠ 2 * C₂.length - 4 by omega,
            show 2 * C₂.length - 2 ≠ 2 * C₂.length - 3 by omega, ↓reduceIte, Nat.sub_self]
          exact (crossEdge_isLink hadj (C₁.length - 1 : ℕ) (C₂.length - 1 : ℕ)).symm
        · by_cases hlt_end : t.val + 1 < C₁.length + C₂.length
          · rw [Nat.mod_eq_of_lt hlt_end]
            simp only [e, ht, ht4, ht3, hlt_end,
              show ¬ t.val + 1 < 2 * C₂.length - 4 by omega,
              show t.val + 1 ≠ 2 * C₂.length - 4 by omega,
              show t.val + 1 ≠ 2 * C₂.length - 3 by omega, ↓reduceIte]
            rw [show C₁.length - 1 - (t.val + 1 - (2 * C₂.length - 2)) =
              C₁.length - 2 - (t.val - (2 * C₂.length - 2)) by omega]
            exact (show ((C₁.length - 2 - (t.val - (2 * C₂.length - 2)) : ℕ) : ℤ) + 1 =
              ((C₁.length - 1 - (t.val - (2 * C₂.length - 2)) : ℕ) : ℤ) by omega) ▸
              (C₁.isLink_cycEdge hC₁.isCycle.not_nil _).symm
          · rw [show t.val + 1 = C₁.length + C₂.length by omega, Nat.mod_self]
            simp only [e, ht, ht4, ht3, hlt_end, show 0 < 2 * C₂.length - 4 by omega,
              fourBlockVert, Nat.zero_mod, Nat.zero_div, mul_zero, ↓reduceIte, Nat.cast_zero,
              show C₁.length - 1 - (t.val - (2 * C₂.length - 2)) = C₂.length - 2 by omega]
            exact crossEdge_isLink hadj (C₂.length - 2 : ℕ) 0
  have hcol : ∀ t : Fin (C₁.length + C₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then γ else γ.flip := fun t ↦ by
    by_cases ht : t.val < 2 * C₂.length - 4
    · exact fourBlock_color hC₁ hC₂ hdisj hno_merge hadj hc₁ hc₂ h00 h02 t.val
        (by simp only [e, ht, ↓reduceIte])
    · by_cases ht4 : t.val = 2 * C₂.length - 4
      · exact cycEdge_color_nat_eq hC₂ hc₂ (C₂.length - 2) t.val
          (by dsimp only [e]; split_ifs; rfl)
          ⟨fun _ ↦ ⟨C₂.length - 2, by omega⟩, fun _ ↦ ⟨m₂ - 1, by omega⟩⟩
      · by_cases ht3 : t.val = 2 * C₂.length - 3
        · have hodd : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
          have hce : c ⟨e t, (hlink t).edge_mem⟩ =
              crossColor c hadj (C₁.length - 1 : ℕ) (C₂.length - 1 : ℕ) :=
            color_eq_of_val_eq c (by dsimp only [e]; split_ifs; rfl)
          have hc_neg : crossColor c hadj (C₁.length - 1 : ℕ) (C₂.length - 1 : ℕ) =
              crossColor c hadj (-1) (-1) :=
            crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0
              (cycVert_eq_of_sub_eq_mul C₁ (q := 1) (by omega))
              (cycVert_eq_of_sub_eq_mul C₂ (q := 1) (by omega))
          have hsh := crossColor_even_shift (i := 0) (j := 0) hC₁ hC₂ hdisj hno_merge hadj hc0
            Iff.rfl (-1)
          rw [hce, hc_neg, show (-1 : ℤ) = 0 + (-1) by omega, hsh]
          simp [show ¬ Even (-1 : ℤ) by decide, hodd, h00]
        · by_cases hlt_end : t.val + 1 < C₁.length + C₂.length
          · exact cycEdge_color_nat_eq hC₁ hc₁
              (C₁.length - 2 - (t.val - (2 * C₂.length - 2))) t.val
              (by dsimp only [e]; split_ifs; rfl)
              ⟨fun ⟨q, hq⟩ ↦ ⟨n₂ + 2 * m₂ - 2 - q, by omega⟩,
                fun ⟨q, hq⟩ ↦ ⟨n₂ + 2 * m₂ - 2 - q, by omega⟩⟩
          · have hodd : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
            have hce : c ⟨e t, (hlink t).edge_mem⟩ = crossColor c hadj (C₂.length - 2 : ℕ) 0 :=
              color_eq_of_val_eq c (by dsimp only [e]; split_ifs; rfl)
            have hc_m : crossColor c hadj (C₂.length - 2 : ℕ) 0 =
                crossColor c hadj (C₂.length - 2 : ℕ) (C₂.length : ℕ) :=
              crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0 rfl
                (cycVert_eq_of_sub_eq_mul C₂ (q := -1) (by omega))
            have hsh := crossColor_even_shift (i := 0) (j := 2) hC₁ hC₂ hdisj hno_merge hadj hc0
              (by decide) (C₂.length - 2 : ℕ)
            have hke : Even ((C₂.length - 2 : ℕ) : ℤ) := by
              rw [Int.even_natCast]; exact ⟨m₂ - 1, by omega⟩
            rw [hce, hc_m, show ((C₂.length - 2 : ℕ) : ℤ) = 0 + (C₂.length - 2 : ℕ) by omega,
              show ((C₂.length : ℕ) : ℤ) = 2 + (C₂.length - 2 : ℕ) by omega, hsh]
            simp only [hke, hodd, ↓reduceIte, h02]
  refine merge_cycle_of_bipartite_idx hC₁ hC₂ hdisj γ isLeft idx vAt ?_ ?_ ?_ ?_ ?_ e hlink hcol
  · intro s; simp only [vAt, fourBlockVert, isLeft, idx, decide_eq_true_eq]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro t hlt hL; rw [decide_eq_true_eq] at hL; dsimp only [idx]; split_ifs <;> omega
  · intro t hlt hR; rw [decide_eq_false_iff_not] at hR; dsimp only [idx]; split_ifs <;> omega
  · intro a ha b hb h₁ h₂ h; rw [decide_eq_true_eq] at h₁ h₂
    dsimp only [idx] at h; split_ifs at h <;> omega
  · intro a ha b hb h₁ h₂ h; rw [decide_eq_false_iff_not] at h₁ h₂
    dsimp only [idx] at h; split_ifs at h <;> omega

/-- If two vertex-disjoint alternating cycles with complete cross-adjacency and aligned base-edge
colors `γ` have both a `γ`-colored cross edge and a `γ.flip`-colored cross edge from `C₁.cycVert 0`
to even-indexed vertices of `C₂`, then they merge into a single alternating cycle on
`C₁.vertexSet ∪ C₂.vertexSet`. -/
theorem exists_merge_of_mixed_oddSubscript_crossEdges
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil 0,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).edge_mem⟩ = γ)
    {e₀ e₁ : β} {j : ℤ} (hj : Even j)
    (he₀ : G.IsLink e₀ (C₁.cycVert 0) (C₂.cycVert 0)) (hce₀ : c ⟨e₀, he₀.edge_mem⟩ = γ)
    (he₁ : G.IsLink e₁ (C₁.cycVert 0) (C₂.cycVert j)) (hce₁ : c ⟨e₁, he₁.edge_mem⟩ = γ.flip) :
    ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet := by
  by_contra hno_merge
  have hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0 := hc₁.trans hc₂.symm
  have h00 : crossColor c hadj 0 0 = γ :=
    (isLink_color_eq_crossColor hC₁ hC₂ hdisj hno_merge hadj hc0 he₀).symm.trans hce₀
  have h0j : crossColor c hadj 0 j = γ.flip :=
    (isLink_color_eq_crossColor hC₁ hC₂ hdisj hno_merge hadj hc0 he₁).symm.trans hce₁
  have hm2 := hC₂.two_le_length
  let k₀ : ℕ := (j % (C₂.length : ℤ)).toNat
  obtain ⟨s₀, hs₀⟩ := even_toNat_emod (by omega) hC₂.even_length hj
  have h0_s₀ : crossColor c hadj 0 (2 * s₀ : ℕ) = γ.flip := by
    have hcv : C₂.cycVert (2 * s₀ : ℕ) = C₂.cycVert j := by
      rw [show ((2 * s₀ : ℕ) : ℤ) = (k₀ : ℤ) by omega,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), C₂.cycVert_emod]
    exact (crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0 rfl hcv).trans h0j
  obtain ⟨r, _, hr0, hr1⟩ :=
    exists_color_transition (fun s ↦ crossColor c hadj 0 (2 * s : ℕ)) h00 h0_s₀
  obtain ⟨D₂, hD₂, _, hD₂_vset, hD₂_v, hD₂_e⟩ := hC₂.exists_rotate (2 * r : ℕ)
  have hdisjD : Disjoint C₁.vertexSet D₂.vertexSet := hD₂_vset ▸ hdisj
  have hnoD : ¬ HasMerge c C₁ D₂ := by simpa [HasMerge, hD₂_vset] using hno_merge
  have hadjD : ∀ u ∈ C₁.vertexSet, ∀ v ∈ D₂.vertexSet, G.Adj u v := by simpa [hD₂_vset] using hadj
  have hcD₂ : cycEdgeColor c hD₂ 0 = γ := by
    simpa [Int.even_natCast, show Even (2 * r) from ⟨r, by omega⟩] using
      cycEdgeColor_of_shift hC₂ hD₂ hc₂ hD₂_e
  have hc0D : cycEdgeColor c hC₁ 0 = cycEdgeColor c hD₂ 0 := hc₁.trans hcD₂.symm
  have hD00 : crossColor c hadjD 0 0 = γ :=
    (isLink_color_eq_crossColor hC₁ hD₂ hdisjD hnoD hadjD hc0D
      (by simpa [hD₂_v 0] using crossEdge_isLink hadj 0 (2 * r : ℕ))).symm.trans hr0
  have hD02 : crossColor c hadjD 0 2 = γ.flip := by
    have hv2 : D₂.cycVert 2 = C₂.cycVert (2 * (r + 1) : ℕ) := by rw [hD₂_v 2]; congr 1
    exact (isLink_color_eq_crossColor hC₁ hD₂ hdisjD hnoD hadjD hc0D
      (hv2 ▸ crossEdge_isLink hadj 0 (2 * (r + 1) : ℕ))).symm.trans hr1
  have hm4 : 4 ≤ D₂.length := by
    by_contra hlt4
    have hm_eq : D₂.length = 2 := by
      have := hD₂.two_le_length; obtain ⟨q, hq⟩ := hD₂.even_length; omega
    have hcol_eq := crossColor_congr (i := 0) hC₁ hD₂ hdisjD hnoD hadjD hc0D rfl
      (cycVert_eq_of_sub_eq_mul D₂ (a := 2) (b := 0) (q := 1) (by omega))
    exact EdgeColor.self_ne_flip γ (hD00.symm.trans (hcol_eq.symm.trans hD02))
  by_cases hle : C₁.length ≤ D₂.length
  · exact hnoD (merge_case1_le hC₁ hD₂ hdisjD hnoD hadjD hc₁ hcD₂ hD00 hD02 hle hm4)
  · exact hnoD (merge_case1_gt hC₁ hD₂ hdisjD hnoD hadjD hc₁ hcD₂ hD00 hD02 (by omega) hm4)

/-! ### Cycle merging under mixed cross-edge colors to even-subscript vertices -/

private lemma merge_case2_run {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet) (hno_merge : ¬ HasMerge c C₁ C₂)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : cycEdgeColor c hC₁ 0 = γ) (hc₂ : cycEdgeColor c hC₂ 0 = γ)
    (hn4 : 4 ≤ C₁.length) {r : ℕ} (hr1 : 1 ≤ r) (hrm : 2 * r ≤ C₂.length - 2)
    (hm4 : 4 ≤ C₂.length)
    (hm3 : crossColor c hadj 0 (-3) = γ) (hm1 : crossColor c hadj 0 (-1) = γ.flip)
    (hr3 : crossColor c hadj 0 (2 * (r : ℤ) - 3) = γ.flip)
    (hr1_col : crossColor c hadj 0 (2 * (r : ℤ) - 1) = γ) :
    HasMerge c C₁ C₂ := by
  obtain ⟨n₂, hn₂⟩ := hC₁.even_length; obtain ⟨m₂, hm₂⟩ := hC₂.even_length
  have hc0 := hc₁.trans hc₂.symm
  let R := 2 * r
  let isLeft : ℕ → Bool := fun t ↦
    decide (t < C₁.length - 2 ∨ (C₁.length - 2 + R ≤ t ∧ t < C₁.length + R))
  let idx : ℕ → ℕ := fun t ↦
    if t < C₁.length - 2 then t
    else if t < C₁.length - 2 + R then t - (C₁.length - 2)
    else if t < C₁.length + R then t - R
    else t - C₁.length
  let vAt : ℕ → α := fun s ↦
    if s < C₁.length - 2 then C₁.cycVert (s : ℕ)
    else if s < C₁.length - 2 + R then C₂.cycVert (s - (C₁.length - 2) : ℕ)
    else if s < C₁.length + R then C₁.cycVert (s - R : ℕ)
    else C₂.cycVert (s - C₁.length : ℕ)
  let e : Fin (C₁.length + C₂.length) → β := fun t ↦
    if t.val < C₁.length - 3 then C₁.cycEdge hC₁.isCycle.not_nil (t.val : ℕ)
    else if t.val = C₁.length - 3 then crossEdge hadj (C₁.length - 3 : ℕ) 0
    else if t.val < C₁.length - 3 + R then
      C₂.cycEdge hC₂.isCycle.not_nil (t.val - (C₁.length - 2) : ℕ)
    else if t.val = C₁.length - 3 + R then crossEdge hadj (C₁.length - 2 : ℕ) (R - 1 : ℕ)
    else if t.val = C₁.length - 2 + R then C₁.cycEdge hC₁.isCycle.not_nil (C₁.length - 2 : ℕ)
    else if t.val = C₁.length - 1 + R then crossEdge hadj (C₁.length - 1 : ℕ) (R : ℕ)
    else if t.val + 1 < C₁.length + C₂.length then
      C₂.cycEdge hC₂.isCycle.not_nil (t.val - C₁.length : ℕ)
    else crossEdge hadj 0 (C₂.length - 1 : ℕ)
  have hlink : ∀ t : Fin (C₁.length + C₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (C₁.length + C₂.length))) := fun t ↦ by
    dsimp only [vAt]
    by_cases h1 : t.val < C₁.length - 3
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < C₁.length + C₂.length)]
      simp only [e, h1, show t.val < C₁.length - 2 by omega,
        show t.val + 1 < C₁.length - 2 by omega, ↓reduceIte]
      simpa [Nat.cast_add, Nat.cast_one] using C₁.isLink_cycEdge hC₁.isCycle.not_nil (t.val : ℕ)
    · by_cases h2 : t.val = C₁.length - 3
      · have he_t : e t = crossEdge hadj (C₁.length - 3 : ℕ) 0 := by
          dsimp only [e]; split_ifs; rfl
        rw [he_t, show t.val + 1 = C₁.length - 2 by omega,
          Nat.mod_eq_of_lt (by omega : C₁.length - 2 < C₁.length + C₂.length), h2]
        simp only [show C₁.length - 3 < C₁.length - 2 by omega, lt_self_iff_false,
          show C₁.length - 2 < C₁.length - 2 + R by omega, ↓reduceIte, Nat.sub_self, Nat.cast_zero]
        exact crossEdge_isLink hadj (C₁.length - 3 : ℕ) 0
      · by_cases h3 : t.val < C₁.length - 3 + R
        · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < C₁.length + C₂.length)]
          simp only [e, h1, h2, h3, show ¬ t.val < C₁.length - 2 by omega,
            show t.val < C₁.length - 2 + R by omega, show ¬ t.val + 1 < C₁.length - 2 by omega,
            show t.val + 1 < C₁.length - 2 + R by omega, ↓reduceIte]
          exact (show ((t.val - (C₁.length - 2) : ℕ) : ℤ) + 1 =
            ((t.val + 1 - (C₁.length - 2) : ℕ) : ℤ) by omega) ▸
            C₂.isLink_cycEdge hC₂.isCycle.not_nil _
        · by_cases h4 : t.val = C₁.length - 3 + R
          · have he_t : e t = crossEdge hadj (C₁.length - 2 : ℕ) (R - 1 : ℕ) := by
              dsimp only [e]; split_ifs; rfl
            rw [he_t, show t.val + 1 = C₁.length - 2 + R by omega,
              Nat.mod_eq_of_lt (by omega : C₁.length - 2 + R < C₁.length + C₂.length), h4]
            simp only [show ¬ C₁.length - 3 + R < C₁.length - 2 by omega,
              show C₁.length - 3 + R < C₁.length - 2 + R by omega,
              show ¬ C₁.length - 2 + R < C₁.length - 2 by omega, lt_self_iff_false,
              show C₁.length - 2 + R < C₁.length + R by omega, ↓reduceIte,
              show C₁.length - 3 + R - (C₁.length - 2) = R - 1 by omega, Nat.add_sub_cancel]
            exact (crossEdge_isLink hadj (C₁.length - 2 : ℕ) (R - 1 : ℕ)).symm
          · by_cases h5 : t.val = C₁.length - 2 + R
            · have he_t : e t = C₁.cycEdge hC₁.isCycle.not_nil (C₁.length - 2 : ℕ) := by
                dsimp only [e]; split_ifs; rfl
              rw [he_t, show t.val + 1 = C₁.length - 1 + R by omega,
                Nat.mod_eq_of_lt (by omega : C₁.length - 1 + R < C₁.length + C₂.length), h5]
              simp only [show ¬ C₁.length - 2 + R < C₁.length - 2 by omega,
                lt_self_iff_false, show C₁.length - 2 + R < C₁.length + R by omega,
                show ¬ C₁.length - 1 + R < C₁.length - 2 by omega,
                show ¬ C₁.length - 1 + R < C₁.length - 2 + R by omega,
                show C₁.length - 1 + R < C₁.length + R by omega, ↓reduceIte, Nat.add_sub_cancel]
              exact (show ((C₁.length - 2 : ℕ) : ℤ) + 1 = ((C₁.length - 1 : ℕ) : ℤ) by omega) ▸
                C₁.isLink_cycEdge hC₁.isCycle.not_nil (C₁.length - 2 : ℕ)
            · by_cases h6 : t.val = C₁.length - 1 + R
              · have he_t : e t = crossEdge hadj (C₁.length - 1 : ℕ) (R : ℕ) := by
                  dsimp only [e]; split_ifs; rfl
                rw [he_t, show t.val + 1 = C₁.length + R by omega,
                  Nat.mod_eq_of_lt (by omega : C₁.length + R < C₁.length + C₂.length), h6]
                simp only [show ¬ C₁.length - 1 + R < C₁.length - 2 by omega,
                  show ¬ C₁.length - 1 + R < C₁.length - 2 + R by omega,
                  show C₁.length - 1 + R < C₁.length + R by omega,
                  show ¬ C₁.length + R < C₁.length - 2 by omega,
                  show ¬ C₁.length + R < C₁.length - 2 + R by omega, lt_self_iff_false,
                  ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
                exact crossEdge_isLink hadj (C₁.length - 1 : ℕ) (R : ℕ)
              · by_cases h7 : t.val + 1 < C₁.length + C₂.length
                · rw [Nat.mod_eq_of_lt h7]
                  simp only [e, h1, h2, h3, h4, h5, h6, h7,
                    show ¬ t.val < C₁.length - 2 by omega,
                    show ¬ t.val < C₁.length - 2 + R by omega,
                    show ¬ t.val < C₁.length + R by omega,
                    show ¬ t.val + 1 < C₁.length - 2 by omega,
                    show ¬ t.val + 1 < C₁.length - 2 + R by omega,
                    show ¬ t.val + 1 < C₁.length + R by omega, ↓reduceIte]
                  exact (show ((t.val - C₁.length : ℕ) : ℤ) + 1 =
                    ((t.val + 1 - C₁.length : ℕ) : ℤ) by omega) ▸
                    C₂.isLink_cycEdge hC₂.isCycle.not_nil _
                · rw [show t.val + 1 = C₁.length + C₂.length by omega, Nat.mod_self]
                  simp only [e, h1, h2, h3, h4, h5, h6, h7,
                    show ¬ t.val < C₁.length - 2 by omega,
                    show ¬ t.val < C₁.length - 2 + R by omega,
                    show ¬ t.val < C₁.length + R by omega, show 0 < C₁.length - 2 by omega,
                    ↓reduceIte, Nat.cast_zero, show t.val - C₁.length = C₂.length - 1 by omega]
                  exact (crossEdge_isLink hadj 0 (C₂.length - 1 : ℕ)).symm
  have hcol : ∀ t : Fin (C₁.length + C₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then γ else γ.flip := fun t ↦ by
    by_cases h1 : t.val < C₁.length - 3
    · exact cycEdge_color_nat_eq hC₁ hc₁ t.val t.val (by dsimp only [e]; split_ifs; rfl) Iff.rfl
    · by_cases h2 : t.val = C₁.length - 3
      · have hodd : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
        have hce : c ⟨e t, (hlink t).edge_mem⟩ = crossColor c hadj (C₁.length - 3 : ℕ) 0 :=
          color_eq_of_val_eq c (by dsimp only [e]; split_ifs; rfl)
        have hc_eq : crossColor c hadj (C₁.length - 3 : ℕ) 0 = crossColor c hadj (-3) 0 :=
          crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0
            (cycVert_eq_of_sub_eq_mul C₁ (q := 1) (by omega)) rfl
        have hsh := crossColor_odd_shift (i := 0) (j := -3) hC₁ hC₂ hdisj hno_merge hadj hc0
          (by decide) (-3)
        rw [hce, hc_eq, show crossColor c hadj (-3) 0 = γ.flip by
          simpa [show ¬ Even (-3 : ℤ) by decide, hm3] using hsh]
        simp [hodd]
      · by_cases h3 : t.val < C₁.length - 3 + R
        · exact cycEdge_color_nat_eq hC₂ hc₂ (t.val - (C₁.length - 2)) t.val
            (by dsimp only [e]; split_ifs; rfl)
            ⟨fun ⟨q, hq⟩ ↦ ⟨q + n₂ - 1, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q - (n₂ - 1), by omega⟩⟩
        · by_cases h4 : t.val = C₁.length - 3 + R
          · have hodd : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
            have hce : c ⟨e t, (hlink t).edge_mem⟩ =
                crossColor c hadj (C₁.length - 2 : ℕ) (R - 1 : ℕ) :=
              color_eq_of_val_eq c (by dsimp only [e]; split_ifs; rfl)
            have hc_eq : crossColor c hadj (C₁.length - 2 : ℕ) (R - 1 : ℕ) =
                crossColor c hadj (-2) (2 * (r : ℤ) - 1) :=
              crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0
                (cycVert_eq_of_sub_eq_mul C₁ (q := 1) (by omega)) (by congr 1; omega)
            have hsh := crossColor_odd_shift (i := 0) (j := 2 * (r : ℤ) - 3) hC₁ hC₂ hdisj
              hno_merge hadj hc0 ⟨fun _ ⟨q, hq⟩ ↦ by omega, fun _ ↦ Even.zero⟩ (-2)
            rw [zero_add, show (2 * (r : ℤ) - 3) - (-2) = 2 * (r : ℤ) - 1 by omega] at hsh
            rw [hce, hc_eq, hsh]
            simp [show Even (-2 : ℤ) by decide, hr3, hodd]
          · by_cases h5 : t.val = C₁.length - 2 + R
            · exact cycEdge_color_nat_eq hC₁ hc₁ (C₁.length - 2) t.val
                (by dsimp only [e]; split_ifs; rfl)
                ⟨fun _ ↦ ⟨n₂ - 1 + r, by omega⟩, fun _ ↦ ⟨n₂ - 1, by omega⟩⟩
            · by_cases h6 : t.val = C₁.length - 1 + R
              · have hodd : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
                have hce : c ⟨e t, (hlink t).edge_mem⟩ =
                    crossColor c hadj (C₁.length - 1 : ℕ) (R : ℕ) :=
                  color_eq_of_val_eq c (by dsimp only [e]; split_ifs; rfl)
                have hc_eq : crossColor c hadj (C₁.length - 1 : ℕ) (R : ℕ) =
                    crossColor c hadj (-1) (2 * (r : ℤ)) :=
                  crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0
                    (cycVert_eq_of_sub_eq_mul C₁ (q := 1) (by omega)) (by congr 1)
                have hsh := crossColor_odd_shift (i := 0) (j := 2 * (r : ℤ) - 1) hC₁ hC₂ hdisj
                  hno_merge hadj hc0 ⟨fun _ ⟨q, hq⟩ ↦ by omega, fun _ ↦ Even.zero⟩ (-1)
                rw [hce, hc_eq, show crossColor c hadj (-1) (2 * (r : ℤ)) = γ.flip by
                  simpa [show ¬ Even (-1 : ℤ) by decide, hr1_col] using hsh]
                simp [hodd]
              · by_cases h7 : t.val + 1 < C₁.length + C₂.length
                · exact cycEdge_color_nat_eq hC₂ hc₂ (t.val - C₁.length) t.val
                    (by dsimp only [e]; split_ifs; rfl)
                    ⟨fun ⟨q, hq⟩ ↦ ⟨q + n₂, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q - n₂, by omega⟩⟩
                · have hodd : ¬ Even t.val := fun ⟨q, hq⟩ ↦ by omega
                  have hce : c ⟨e t, (hlink t).edge_mem⟩ =
                      crossColor c hadj 0 (C₂.length - 1 : ℕ) :=
                    color_eq_of_val_eq c (by dsimp only [e]; split_ifs; rfl)
                  rw [hce, crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0 rfl
                    (cycVert_eq_of_sub_eq_mul C₂ (b := -1) (q := 1) (by omega)), hm1]
                  simp [hodd]
  refine merge_cycle_of_bipartite_idx hC₁ hC₂ hdisj γ isLeft idx vAt ?_ ?_ ?_ ?_ ?_ e hlink hcol
  · intro s; simp only [vAt, isLeft, idx, decide_eq_true_eq]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro t hlt hL; rw [decide_eq_true_eq] at hL; dsimp only [idx]; split_ifs <;> omega
  · intro t hlt hR; rw [decide_eq_false_iff_not] at hR; dsimp only [idx]; split_ifs <;> omega
  · intro a ha b hb h₁ h₂ h; rw [decide_eq_true_eq] at h₁ h₂
    dsimp only [idx] at h; split_ifs at h <;> omega
  · intro a ha b hb h₁ h₂ h; rw [decide_eq_false_iff_not] at h₁ h₂
    dsimp only [idx] at h; split_ifs at h <;> omega

/-- If two vertex-disjoint alternating cycles with complete cross-adjacency and aligned base-edge
colors `γ` have both a `γ.flip`-colored cross edge and a `γ`-colored cross edge from `C₁.cycVert 0`
to odd-indexed vertices of `C₂`, then they merge into a single alternating cycle on
`C₁.vertexSet ∪ C₂.vertexSet`. -/
theorem exists_merge_of_mixed_evenSubscript_crossEdges
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil 0,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).edge_mem⟩ = γ)
    {e₁ e₂ : β} {j₁ j₂ : ℤ} (hj₁ : ¬ Even j₁) (hj₂ : ¬ Even j₂)
    (he₁ : G.IsLink e₁ (C₁.cycVert 0) (C₂.cycVert j₁)) (hce₁ : c ⟨e₁, he₁.edge_mem⟩ = γ.flip)
    (he₂ : G.IsLink e₂ (C₁.cycVert 0) (C₂.cycVert j₂)) (hce₂ : c ⟨e₂, he₂.edge_mem⟩ = γ) :
    ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet := by
  by_contra hno_merge
  have hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0 := hc₁.trans hc₂.symm
  obtain ⟨t₁, rfl⟩ := Int.not_even_iff_odd.mp hj₁
  obtain ⟨t₂, rfl⟩ := Int.not_even_iff_odd.mp hj₂
  let f : ℤ → EdgeColor := fun t ↦ crossColor c hadj 0 (2 * t + 1)
  have hft₁ : f t₁ = γ.flip :=
    (isLink_color_eq_crossColor hC₁ hC₂ hdisj hno_merge hadj hc0 he₁).symm.trans hce₁
  have hft₂ : f t₂ = γ :=
    (isLink_color_eq_crossColor hC₁ hC₂ hdisj hno_merge hadj hc0 he₂).symm.trans hce₂
  have hn4 : 4 ≤ C₁.length := by
    by_contra hlt4
    have hn_eq : C₁.length = 2 := by
      have := hC₁.two_le_length; obtain ⟨q, hq⟩ := hC₁.even_length; omega
    have hf_step : ∀ t : ℤ, f (t + 1) = f t := fun t ↦ by
      have hsh := crossColor_odd_shift (i := 0) (j := 2 * (t + 1) + 1) hC₁ hC₂ hdisj hno_merge
        hadj hc0 ⟨fun _ ⟨q, hq⟩ ↦ by omega, fun _ ↦ Even.zero⟩ 2
      have hcg : crossColor c hadj 0 (2 * t + 1) = crossColor c hadj 2 (2 * t + 1) :=
        crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0
          (cycVert_eq_of_sub_eq_mul C₁ (q := -1) (by omega)) rfl
      rw [zero_add, show (2 * (t + 1) + 1 : ℤ) - 2 = 2 * t + 1 by omega] at hsh
      simp only [even_two, ↓reduceIte] at hsh
      exact (hcg.trans hsh).symm
    have hf_nat : ∀ k : ℕ, f k = f 0 ∧ f (-(k : ℤ)) = f 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          have hpos : f ((k + 1 : ℕ) : ℤ) = f k := by
            simpa [Nat.cast_add, Nat.cast_one] using hf_step k
          refine ⟨hpos.trans ih.1, ?_⟩
          have hst := hf_step (-(k : ℤ) - 1)
          rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hst
          rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega]
          exact hst.symm.trans ih.2
    have hf_const : ∀ t : ℤ, f t = f 0 := fun t ↦ by
      rcases Int.eq_nat_or_neg t with ⟨k, rfl | rfl⟩
      · exact (hf_nat k).1
      · exact (hf_nat k).2
    exact EdgeColor.self_ne_flip γ
      (hft₂.symm.trans ((hf_const t₂).trans ((hf_const t₁).symm.trans hft₁)))
  have hm4 : 4 ≤ C₂.length := by
    by_contra hlt4
    have hm_eq : C₂.length = 2 := by
      have := hC₂.two_le_length; obtain ⟨q, hq⟩ := hC₂.even_length; omega
    have hcg := crossColor_congr (i := 0) hC₁ hC₂ hdisj hno_merge hadj hc0 rfl
      (cycVert_eq_of_sub_eq_mul C₂ (a := 2 * t₁ + 1) (b := 2 * t₂ + 1) (q := t₁ - t₂)
        (by rw [hm_eq]; omega))
    exact EdgeColor.self_ne_flip γ (hft₂.symm.trans (hcg.symm.trans hft₁))
  obtain ⟨L, hL⟩ := hC₂.even_length
  have hL2 : 2 ≤ L := by omega
  have hf_per : ∀ t : ℤ, f (t + L) = f t := fun t ↦
    crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0 rfl
      (cycVert_eq_of_sub_eq_mul C₂ (q := 1) (by omega))
  let d : ℕ := ((t₁ - t₂) % (L : ℤ)).toNat
  have hfd : f (t₂ + d) = γ.flip := by
    have hd_eq : (d : ℤ) = (t₁ - t₂) % (L : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hdiv := Int.mul_ediv_add_emod (t₁ - t₂) (L : ℤ)
    rw [← hd_eq] at hdiv
    refine (crossColor_congr hC₁ hC₂ hdisj hno_merge hadj hc0 rfl
      (cycVert_eq_of_sub_eq_mul C₂ (q := -((t₁ - t₂) / (L : ℤ))) ?_)).trans hft₁
    rw [hL, Nat.cast_add, mul_neg, add_mul]
    generalize (L : ℤ) * ((t₁ - t₂) / (L : ℤ)) = p at hdiv ⊢
    omega
  obtain ⟨a', _, ha_prev, ha_cur⟩ :=
    exists_color_transition (fun k ↦ f (t₂ + k)) (by simpa using hft₂) hfd
  let t₀ : ℤ := t₂ + (a' + 1 : ℕ)
  have ht₀_prev : f (t₀ - 1) = γ := by rw [show t₀ - 1 = t₂ + a' by omega]; exact ha_prev
  have ht₀_cur : f t₀ = γ.flip := ha_cur
  have hf_end : f (t₀ + (L - 1 : ℕ)) = γ.flip.flip := by
    rw [EdgeColor.flip_flip, show t₀ + ((L - 1 : ℕ) : ℤ) = (t₀ - 1) + L by omega, hf_per, ht₀_prev]
  obtain ⟨r', hr'L, hr_prev, hr_cur⟩ :=
    exists_color_transition (fun k ↦ f (t₀ + k)) (by simpa using ht₀_cur) hf_end
  rw [EdgeColor.flip_flip] at hr_cur
  obtain ⟨D₂, hD₂, hD₂_len, hD₂_vset, hD₂_v, hD₂_e⟩ := hC₂.exists_rotate (2 * t₀ + 2)
  have hdisjD : Disjoint C₁.vertexSet D₂.vertexSet := hD₂_vset ▸ hdisj
  have hnoD : ¬ HasMerge c C₁ D₂ := by simpa [HasMerge, hD₂_vset] using hno_merge
  have hadjD : ∀ u ∈ C₁.vertexSet, ∀ v ∈ D₂.vertexSet, G.Adj u v := by simpa [hD₂_vset] using hadj
  have hcD₂ : cycEdgeColor c hD₂ 0 = γ := by
    simpa [show Even (2 * t₀ + 2) from ⟨t₀ + 1, by omega⟩] using
      cycEdgeColor_of_shift hC₂ hD₂ hc₂ hD₂_e
  have hc0D : cycEdgeColor c hC₁ 0 = cycEdgeColor c hD₂ 0 := hc₁.trans hcD₂.symm
  have hD_rel : ∀ j t : ℤ, 2 * t₀ + 2 + j = 2 * t + 1 → crossColor c hadjD 0 j = f t :=
    fun j t hjt ↦ (isLink_color_eq_crossColor hC₁ hD₂ hdisjD hnoD hadjD hc0D
      ((show D₂.cycVert j = C₂.cycVert (2 * t + 1) by rw [hD₂_v j, hjt]) ▸
        crossEdge_isLink hadj 0 (2 * t + 1))).symm
  exact hnoD (merge_case2_run hC₁ hD₂ hdisjD hnoD hadjD hc₁ hcD₂ hn4 (r := r' + 1) (by omega)
    (by omega) (by omega)
    ((hD_rel (-3) (t₀ - 1) (by omega)).trans ht₀_prev)
    ((hD_rel (-1) t₀ (by omega)).trans ht₀_cur)
    ((hD_rel (2 * ((r' + 1 : ℕ) : ℤ) - 3) (t₀ + r') (by omega)).trans hr_prev)
    ((hD_rel (2 * ((r' + 1 : ℕ) : ℤ) - 1) (t₀ + (r' + 1 : ℕ)) (by omega)).trans hr_cur))

/-! ### Monochromatic chords, uniform cross-edge domination, and the main dichotomy -/

private lemma merge_of_oddSubscript_chord [G.Loopless] {x₁ x₂ : α}
    {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : cycEdgeColor c hC₁ 0 = γ) (hc₂ : cycEdgeColor c hC₂ 0 = γ)
    (heven_c2 : ∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.evenSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip)
    {echord : β} {u v : α} (hchord : G.IsLink echord u v)
    (hu : u ∈ C₁.oddSubscriptSet) (hv : v ∈ C₁.oddSubscriptSet)
    (hc_chord : c ⟨echord, hchord.edge_mem⟩ = γ.flip) :
    HasMerge c C₁ C₂ := by
  have huv : u ≠ v := hchord.ne
  obtain ⟨i₁, hi₁, rfl⟩ := (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ u).mp hu
  obtain ⟨i₂, hi₂, rfl⟩ := (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ v).mp hv
  obtain ⟨D₁, hD₁, _, hD₁_vset, hD₁_v, hD₁_e⟩ := hC₁.exists_rotate i₁
  have hdisjD : Disjoint D₁.vertexSet C₂.vertexSet := hD₁_vset ▸ hdisj
  have hadjD : ∀ w₁ ∈ D₁.vertexSet, ∀ w₂ ∈ C₂.vertexSet, G.Adj w₁ w₂ := by
    simpa [hD₁_vset] using hadj
  have hcD₁ : cycEdgeColor c hD₁ 0 = γ := by
    simpa [hi₁] using cycEdgeColor_of_shift hC₁ hD₁ hc₁ hD₁_e
  obtain ⟨_, hev_eq⟩ := oddSubscriptSet_eq_of_shift_even hC₁ hD₁ hi₁ hD₁_v
  obtain ⟨n₂, hn₂⟩ := hD₁.even_length; obtain ⟨m₂, hm₂⟩ := hC₂.even_length
  have hn2 := hD₁.two_le_length; have hm2 := hC₂.two_le_length
  let K : ℕ := ((i₂ - i₁) % (D₁.length : ℤ)).toNat
  have hK_eq : (K : ℤ) = (i₂ - i₁) % (D₁.length : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hK_lt : K < D₁.length := by
    have := Int.emod_lt_of_pos (i₂ - i₁) (by omega : (0 : ℤ) < D₁.length); omega
  obtain ⟨d, hd⟩ := even_toNat_emod (by omega) hD₁.even_length (hi₂.sub hi₁)
  have hD₁_0 : D₁.cycVert 0 = C₁.cycVert i₁ := by simp [hD₁_v 0]
  have hD₁_K : D₁.cycVert (K : ℤ) = C₁.cycVert i₂ := by
    rw [hK_eq, D₁.cycVert_emod, hD₁_v]; congr 1; omega
  have hK_ne0 : K ≠ 0 := fun h0 ↦ huv (by rw [← hD₁_0, ← hD₁_K, h0, Nat.cast_zero])
  have hK_ge2 : 2 ≤ K := by omega
  have hK_le : K ≤ D₁.length - 2 := by omega
  let isLeft : ℕ → Bool := fun t ↦ decide (1 ≤ t ∧ t ≤ D₁.length)
  let idx : ℕ → ℕ := fun t ↦
    if t = 0 then 0
    else if t ≤ D₁.length - K then D₁.length - t
    else if t ≤ D₁.length then t - (D₁.length - K) - 1
    else C₂.length - (t - D₁.length)
  let vAt : ℕ → α := fun s ↦
    if s = 0 then C₂.cycVert 0
    else if s ≤ D₁.length - K then D₁.cycVert (D₁.length - s : ℕ)
    else if s ≤ D₁.length then D₁.cycVert (s - (D₁.length - K) - 1 : ℕ)
    else C₂.cycVert (C₂.length - (s - D₁.length) : ℕ)
  let e : Fin (D₁.length + C₂.length) → β := fun t ↦
    if t.val = 0 then crossEdge hadjD (D₁.length - 1 : ℕ) 0
    else if t.val < D₁.length - K then
      D₁.cycEdge hD₁.isCycle.not_nil (D₁.length - t.val - 1 : ℕ)
    else if t.val = D₁.length - K then echord
    else if t.val < D₁.length then
      D₁.cycEdge hD₁.isCycle.not_nil (t.val - (D₁.length - K) - 1 : ℕ)
    else if t.val = D₁.length then crossEdge hadjD (K - 1 : ℕ) (C₂.length - 1 : ℕ)
    else C₂.cycEdge hC₂.isCycle.not_nil (C₂.length - (t.val - D₁.length) - 1 : ℕ)
  have hlink : ∀ t : Fin (D₁.length + C₂.length),
      G.IsLink (e t) (vAt t.val) (vAt ((t.val + 1) % (D₁.length + C₂.length))) := fun t ↦ by
    dsimp only [vAt]
    by_cases h0 : t.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < D₁.length + C₂.length)]
      have he_t : e t = crossEdge hadjD (D₁.length - 1 : ℕ) 0 := by simp [e, h0]
      rw [he_t]; simp only [↓reduceIte, one_ne_zero, show 1 ≤ D₁.length - K by omega]
      exact (crossEdge_isLink hadjD (D₁.length - 1 : ℕ) 0).symm
    · by_cases h1 : t.val < D₁.length - K
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < D₁.length + C₂.length)]
        have he_t : e t = D₁.cycEdge hD₁.isCycle.not_nil (D₁.length - t.val - 1 : ℕ) := by
          simp [e, h0, h1]
        rw [he_t]; simp only [h0, show t.val ≤ D₁.length - K by omega,
          show t.val + 1 ≠ 0 by omega, show t.val + 1 ≤ D₁.length - K by omega, ↓reduceIte]
        rw [show D₁.length - (t.val + 1) = D₁.length - t.val - 1 by omega]
        exact (show ((D₁.length - t.val - 1 : ℕ) : ℤ) + 1 =
            ((D₁.length - t.val : ℕ) : ℤ) by omega) ▸
          (D₁.isLink_cycEdge hD₁.isCycle.not_nil _).symm
      · by_cases h2 : t.val = D₁.length - K
        · have he_t : e t = echord := by dsimp only [e]; split_ifs; rfl
          rw [he_t, show t.val + 1 = D₁.length - K + 1 by omega,
            Nat.mod_eq_of_lt (by omega : D₁.length - K + 1 < D₁.length + C₂.length), h2]
          simp only [show D₁.length - K ≠ 0 by omega, le_refl,
            show D₁.length - K + 1 ≠ 0 by omega,
            show ¬ D₁.length - K + 1 ≤ D₁.length - K by omega,
            show D₁.length - K + 1 ≤ D₁.length by omega, ↓reduceIte,
            show D₁.length - (D₁.length - K) = K by omega,
            show D₁.length - K + 1 - (D₁.length - K) - 1 = 0 by omega, Nat.cast_zero]
          rw [hD₁_K, hD₁_0]; exact hchord.symm
        · by_cases h3 : t.val < D₁.length
          · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < D₁.length + C₂.length)]
            have he_t : e t = D₁.cycEdge hD₁.isCycle.not_nil
                (t.val - (D₁.length - K) - 1 : ℕ) := by simp [e, h0, h1, h2, h3]
            rw [he_t]; simp only [h0, show ¬ t.val ≤ D₁.length - K by omega,
              show t.val ≤ D₁.length by omega, show t.val + 1 ≠ 0 by omega,
              show ¬ t.val + 1 ≤ D₁.length - K by omega, show t.val + 1 ≤ D₁.length by omega,
              ↓reduceIte]
            exact (show ((t.val - (D₁.length - K) - 1 : ℕ) : ℤ) + 1 =
              ((t.val + 1 - (D₁.length - K) - 1 : ℕ) : ℤ) by omega) ▸
              D₁.isLink_cycEdge hD₁.isCycle.not_nil _
          · by_cases h4 : t.val = D₁.length
            · have he_t : e t = crossEdge hadjD (K - 1 : ℕ) (C₂.length - 1 : ℕ) := by
                dsimp only [e]; split_ifs; rfl
              rw [he_t, show t.val + 1 = D₁.length + 1 by omega,
                Nat.mod_eq_of_lt (by omega : D₁.length + 1 < D₁.length + C₂.length), h4]
              simp only [show D₁.length ≠ 0 by omega, show ¬ D₁.length ≤ D₁.length - K by omega,
                le_refl, show D₁.length + 1 ≠ 0 by omega,
                show ¬ D₁.length + 1 ≤ D₁.length - K by omega,
                show ¬ D₁.length + 1 ≤ D₁.length by omega, ↓reduceIte,
                show D₁.length - (D₁.length - K) - 1 = K - 1 by omega, Nat.add_sub_cancel_left]
              exact crossEdge_isLink hadjD (K - 1 : ℕ) (C₂.length - 1 : ℕ)
            · have he_t : e t = C₂.cycEdge hC₂.isCycle.not_nil
                  (C₂.length - (t.val - D₁.length) - 1 : ℕ) := by
                dsimp only [e]; split_ifs; rfl
              rw [he_t]; simp only [h0, show ¬ t.val ≤ D₁.length - K by omega,
                show ¬ t.val ≤ D₁.length by omega, ↓reduceIte]
              by_cases hlast : t.val + 1 = D₁.length + C₂.length
              · rw [hlast, Nat.mod_self]; simp only [↓reduceIte]
                rw [show C₂.length - (t.val - D₁.length) - 1 = 0 by omega,
                  show C₂.length - (t.val - D₁.length) = 1 by omega]
                simpa using (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).symm
              · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < D₁.length + C₂.length)]
                simp only [show t.val + 1 ≠ 0 by omega,
                  show ¬ t.val + 1 ≤ D₁.length - K by omega,
                  show ¬ t.val + 1 ≤ D₁.length by omega, ↓reduceIte]
                rw [show C₂.length - (t.val + 1 - D₁.length) =
                  C₂.length - (t.val - D₁.length) - 1 by omega]
                exact (show ((C₂.length - (t.val - D₁.length) - 1 : ℕ) : ℤ) + 1 =
                  ((C₂.length - (t.val - D₁.length) : ℕ) : ℤ) by omega) ▸
                  (C₂.isLink_cycEdge hC₂.isCycle.not_nil _).symm
  have hcol : ∀ t : Fin (D₁.length + C₂.length),
      c ⟨e t, (hlink t).edge_mem⟩ = if Even t.val then γ.flip else γ.flip.flip := fun t ↦ by
    by_cases h0 : t.val = 0
    · have hu_ev : D₁.cycVert (D₁.length - 1 : ℕ) ∈ C₁.evenSubscriptSet := by
        rw [← hev_eq, Walk.mem_evenSubscriptSet_iff_cycVert hD₁]
        exact ⟨(D₁.length - 1 : ℕ), ⟨n₂ - 1, by omega⟩, rfl⟩
      have hc_e := heven_c2 _ _ _ (crossEdge_isLink hadjD (D₁.length - 1 : ℕ) 0) hu_ev
        (C₂.mem_vertexSet_cycVert 0) (crossEdge_isLink hadjD (D₁.length - 1 : ℕ) 0).edge_mem
      have hce := (color_eq_of_val_eq c (h₁ := (hlink t).edge_mem)
        (by dsimp only [e]; split_ifs; rfl)).trans hc_e
      rw [hce]; simp [h0]
    · by_cases h1 : t.val < D₁.length - K
      · exact cycEdge_color_nat_eq_flip hD₁ hcD₁ (D₁.length - t.val - 1) t.val
          (by dsimp only [e]; split_ifs; rfl)
          ⟨fun ⟨q, hq⟩ ⟨q', hq'⟩ ↦ by omega, fun hnot ↦ by
            rcases Nat.even_or_odd t.val with hev | ⟨q, hq⟩
            · exact (hnot hev).elim
            · exact ⟨n₂ - q - 1, by omega⟩⟩
      · by_cases h2 : t.val = D₁.length - K
        · have hev : Even t.val := ⟨n₂ - d, by omega⟩
          have he_t : e t = echord := by dsimp only [e]; split_ifs; rfl
          have hce := (color_eq_of_val_eq c (h₁ := (hlink t).edge_mem) he_t).trans hc_chord
          rw [hce]; simp [hev]
        · by_cases h3 : t.val < D₁.length
          · exact cycEdge_color_nat_eq_flip hD₁ hcD₁ (t.val - (D₁.length - K) - 1) t.val
              (by dsimp only [e]; split_ifs; rfl)
              ⟨fun ⟨q, hq⟩ ⟨q', hq'⟩ ↦ by omega, fun hnot ↦ by
                rcases Nat.even_or_odd t.val with hev | ⟨q, hq⟩
                · exact (hnot hev).elim
                · exact ⟨q - (n₂ - d), by omega⟩⟩
          · by_cases h4 : t.val = D₁.length
            · have hev : Even t.val := by rw [h4]; exact hD₁.even_length
              have hu_ev : D₁.cycVert (K - 1 : ℕ) ∈ C₁.evenSubscriptSet := by
                rw [← hev_eq, Walk.mem_evenSubscriptSet_iff_cycVert hD₁]
                exact ⟨(K - 1 : ℕ), ⟨d - 1, by omega⟩, rfl⟩
              have hc_e := heven_c2 _ _ _ (crossEdge_isLink hadjD (K - 1 : ℕ) (C₂.length - 1 : ℕ))
                hu_ev (C₂.mem_vertexSet_cycVert _)
                (crossEdge_isLink hadjD (K - 1 : ℕ) (C₂.length - 1 : ℕ)).edge_mem
              have he_t : e t = crossEdge hadjD (K - 1 : ℕ) (C₂.length - 1 : ℕ) := by
                dsimp only [e]; split_ifs; rfl
              have hce := (color_eq_of_val_eq c (h₁ := (hlink t).edge_mem) he_t).trans hc_e
              rw [hce]; simp [hev]
            · exact cycEdge_color_nat_eq_flip hC₂ hc₂ (C₂.length - (t.val - D₁.length) - 1) t.val
                (by dsimp only [e]; split_ifs; rfl)
                ⟨fun ⟨q, hq⟩ ⟨q', hq'⟩ ↦ by omega, fun hnot ↦ by
                  rcases Nat.even_or_odd t.val with hev | ⟨q, hq⟩
                  · exact (hnot hev).elim
                  · exact ⟨m₂ + n₂ - q - 1, by omega⟩⟩
  have hmergeD : HasMerge c D₁ C₂ := by
    refine merge_cycle_of_bipartite_idx hD₁ hC₂ hdisjD γ.flip isLeft idx vAt
      ?_ ?_ ?_ ?_ ?_ e hlink hcol
    · intro s; simp only [vAt, isLeft, idx, decide_eq_true_eq]
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro t _ hL; rw [decide_eq_true_eq] at hL; dsimp only [idx]; split_ifs <;> omega
    · intro t hlt hR; rw [decide_eq_false_iff_not] at hR; dsimp only [idx]; split_ifs <;> omega
    · intro a _ b _ ha hb hab; rw [decide_eq_true_eq] at ha hb
      dsimp only [idx] at hab; split_ifs at hab <;> omega
    · intro a ha_lt b hb_lt ha hb hab; rw [decide_eq_false_iff_not] at ha hb
      dsimp only [idx] at hab; split_ifs at hab <;> omega
  simpa [HasMerge, hD₁_vset] using hmergeD

/-- In a loopless multigraph, if `C₁` and `C₂` are vertex-disjoint alternating cycles with complete
cross-adjacency, aligned base-edge colors `γ`, `γ`-colored cross edges from `C₁.oddSubscriptSet` to
`C₂.vertexSet`, and `γ.flip`-colored cross edges from `C₁.evenSubscriptSet` to `C₂.vertexSet`, then
any `γ.flip`-colored chord inside `C₁.oddSubscriptSet` or `γ`-colored chord inside
`C₁.evenSubscriptSet` merges `C₁` and `C₂` into a single alternating cycle. -/
theorem exists_merge_of_monochromatic_chord [G.Loopless]
    {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil 0,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hodd_c2 : ∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.oddSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ)
    (heven_c2 : ∀ (e : β) (u v : α), G.IsLink e u v →
      u ∈ C₁.evenSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip)
    (hchord : (∃ (e : β) (u v : α) (he : G.IsLink e u v),
        u ∈ C₁.oddSubscriptSet ∧ v ∈ C₁.oddSubscriptSet ∧ c ⟨e, he.edge_mem⟩ = γ.flip) ∨
      (∃ (e : β) (u v : α) (he : G.IsLink e u v),
        u ∈ C₁.evenSubscriptSet ∧ v ∈ C₁.evenSubscriptSet ∧ c ⟨e, he.edge_mem⟩ = γ)) :
    ∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet := by
  rcases hchord with ⟨e, u, v, he, hu, hv, hce⟩ | ⟨e, u, v, he, hu, hv, hce⟩
  · exact merge_of_oddSubscript_chord hC₁ hC₂ hdisj hadj hc₁ hc₂ heven_c2 he hu hv hce
  · obtain ⟨D₁, hD₁, _, hD₁_vset, hD₁_v, hD₁_e⟩ := hC₁.exists_rotate 1
    obtain ⟨D₂, hD₂, _, hD₂_vset, _, hD₂_e⟩ := hC₂.exists_rotate 1
    obtain ⟨hodd_eq, hev_eq⟩ :=
      oddSubscriptSet_eq_of_shift_odd hC₁ hD₁ (by decide : ¬ Even (1 : ℤ)) hD₁_v
    have hcD₁ : cycEdgeColor c hD₁ 0 = γ.flip := by
      simpa [show ¬ Even (1 : ℤ) by decide] using cycEdgeColor_of_shift hC₁ hD₁ hc₁ hD₁_e
    have hcD₂ : cycEdgeColor c hD₂ 0 = γ.flip := by
      simpa [show ¬ Even (1 : ℤ) by decide] using cycEdgeColor_of_shift hC₂ hD₂ hc₂ hD₂_e
    have hmergeD := merge_of_oddSubscript_chord hD₁ hD₂
      (by rwa [hD₁_vset, hD₂_vset]) (by simpa [hD₁_vset, hD₂_vset] using hadj) hcD₁ hcD₂
      (fun e' u' v' he' hu' hv' hmem ↦ by
        rw [EdgeColor.flip_flip]
        exact hodd_c2 e' u' v' he' (hev_eq ▸ hu') (hD₂_vset ▸ hv') hmem)
      he (hodd_eq.symm ▸ hu) (hodd_eq.symm ▸ hv) (by simpa [EdgeColor.flip_flip] using hce)
    simpa [HasMerge, hD₁_vset, hD₂_vset] using hmergeD

/-- In a loopless `2`-`M`-closed multigraph, if two vertex-disjoint alternating cycles `C₁` and `C₂`
have complete cross-adjacency, aligned base-edge colors `γ`, and every cross edge incident to
`C₁.cycVert 0` has color `γ`, then either `C₁` and `C₂` merge into a single alternating cycle on
`C₁.vertexSet ∪ C₂.vertexSet` or `C₁` dominates `C₂` with color `γ`. -/
theorem merge_or_dominatesWithColor_of_uniform_crossEdges [G.Loopless]
    (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) {γ : EdgeColor}
    (hc₁ : c ⟨C₁.cycEdge hC₁.isCycle.not_nil 0,
      (C₁.isLink_cycEdge hC₁.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hc₂ : c ⟨C₂.cycEdge hC₂.isCycle.not_nil 0,
      (C₂.isLink_cycEdge hC₂.isCycle.not_nil 0).edge_mem⟩ = γ)
    (hunif : ∀ (e : β) (v : α) (he : G.IsLink e (C₁.cycVert 0) v),
      v ∈ C₂.vertexSet → c ⟨e, he.edge_mem⟩ = γ) :
    (∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) ∨
    DominatesWithColor G c γ C₁ C₂ := by
  by_cases hmerge : HasMerge c C₁ C₂
  · exact Or.inl hmerge
  · refine Or.inr ?_
    have hc0 : cycEdgeColor c hC₁ 0 = cycEdgeColor c hC₂ 0 := hc₁.trans hc₂.symm
    have h0j : ∀ j : ℤ, crossColor c hadj 0 j = γ := fun j ↦
      hunif _ _ (crossEdge_isLink hadj 0 j) (C₂.mem_vertexSet_cycVert j)
    have hcross : ∀ i j : ℤ, crossColor c hadj i j = if Even i then γ else γ.flip := fun i j ↦ by
      by_cases hpar : Even i ↔ Even j
      · have hsh := crossColor_even_shift (i := 0) (j := j - i) hC₁ hC₂ hdisj hmerge hadj hc0
          (by simp [Int.even_sub, hpar]) i
        simpa [h0j (j - i)] using hsh
      · have hsh := crossColor_odd_shift (i := 0) (j := j + i) hC₁ hC₂ hdisj hmerge hadj hc0
          (by simp [Int.even_add]; tauto) i
        simpa [h0j (j + i)] using hsh
    have hodd_c2 : ∀ (e : β) (u v : α), G.IsLink e u v →
        u ∈ C₁.oddSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ := by
      intro e u v he hu hv _
      obtain ⟨i, hi, rfl⟩ := (Walk.mem_oddSubscriptSet_iff_cycVert hC₁ u).mp hu
      rw [← C₂.range_cycVert_eq_vertexSet] at hv; obtain ⟨j, rfl⟩ := hv
      exact (isLink_color_eq_crossColor hC₁ hC₂ hdisj hmerge hadj hc0 he).trans
        (by simp [hcross i j, hi])
    have heven_c2 : ∀ (e : β) (u v : α), G.IsLink e u v →
        u ∈ C₁.evenSubscriptSet → v ∈ C₂.vertexSet → ∀ h : e ∈ E(G), c ⟨e, h⟩ = γ.flip := by
      intro e u v he hu hv _
      obtain ⟨i, hi, rfl⟩ := (Walk.mem_evenSubscriptSet_iff_cycVert hC₁ u).mp hu
      rw [← C₂.range_cycVert_eq_vertexSet] at hv; obtain ⟨j, rfl⟩ := hv
      exact (isLink_color_eq_crossColor hC₁ hC₂ hdisj hmerge hadj hc0 he).trans
        (by simp [hcross i j, Int.not_even_iff_odd.mpr hi])
    have hclique : ∀ {S : Set α} {δ : EdgeColor}, S ⊆ C₁.vertexSet →
        (∀ (e : β) (u v : α), G.IsLink e u v → u ∈ S → v ∈ C₂.vertexSet →
          ∀ h : e ∈ E(G), c ⟨e, h⟩ = δ) →
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
      intro S δ hsub hcolS u hu v hv huv
      obtain ⟨e₁, he₁⟩ := hadj u (hsub hu) (C₂.cycVert 0) (C₂.mem_vertexSet_cycVert 0)
      obtain ⟨e₂, he₂⟩ := hadj v (hsub hv) (C₂.cycVert 0) (C₂.mem_vertexSet_cycVert 0)
      exact hclosed.adj_of_two_edges he₁ he₂.symm
        (fun h ↦ Set.disjoint_left.mp hdisj (hsub hu) (h ▸ C₂.mem_vertexSet_cycVert 0))
        (fun h ↦ Set.disjoint_left.mp hdisj (hsub hv) (h.symm ▸ C₂.mem_vertexSet_cycVert 0)) huv
        ((hcolS e₁ u _ he₁ hu (C₂.mem_vertexSet_cycVert 0) he₁.edge_mem).trans
          (hcolS e₂ v _ he₂ hv (C₂.mem_vertexSet_cycVert 0) he₂.edge_mem).symm)
    have hunion := Walk.oddSubscriptSet_union_evenSubscriptSet hC₁
    refine (dominatesWithColor_iff G c γ C₁ C₂).mpr
      ⟨hC₁, hC₂, hdisj, hadj,
        hclique (hunion ▸ Set.subset_union_left) hodd_c2,
        hclique (hunion ▸ Set.subset_union_right) heven_c2,
        ?_, ?_, hodd_c2, heven_c2⟩
    · intro e u v he hu hv _; by_contra hne
      exact hmerge (exists_merge_of_monochromatic_chord hC₁ hC₂ hdisj hadj hc₁ hc₂ hodd_c2 heven_c2
        (Or.inl ⟨e, u, v, he, hu, hv, EdgeColor.ne_iff_eq_flip.mp hne⟩))
    · intro e u v he hu hv _; by_contra hne
      exact hmerge (exists_merge_of_monochromatic_chord hC₁ hC₂ hdisj hadj hc₁ hc₂ hodd_c2 heven_c2
        (Or.inr ⟨e, u, v, he, hu, hv,
          by simpa [EdgeColor.flip_flip] using EdgeColor.ne_iff_eq_flip.mp hne⟩))

private lemma exists_oriented_firstEdge {x : α} {C : G.Walk x x} (hC : C.IsAlternatingCycle c)
    (γ : EdgeColor) :
    ∃ (D : G.Walk x x) (hD : D.IsAlternatingCycle c),
      D.vertexSet = C.vertexSet ∧ D.cycVert 0 = C.cycVert 0 ∧
      c ⟨D.cycEdge hD.isCycle.not_nil 0, (D.isLink_cycEdge hD.isCycle.not_nil 0).edge_mem⟩ = γ ∧
      (∀ {y : α} (C' : G.Walk y y), ColorDominates G c D C' → ColorDominates G c C C') := by
  by_cases hc0 :
      c ⟨C.cycEdge hC.isCycle.not_nil 0, (C.isLink_cycEdge hC.isCycle.not_nil 0).edge_mem⟩ = γ
  · exact ⟨C, hC, rfl, rfl, hc0, fun _ h ↦ h⟩
  · have hCr : C.reverse.IsAlternatingCycle c := (Walk.isAlternatingCycle_reverse C c).mpr hC
    refine ⟨C.reverse, hCr, by simp, by simp, ?_, fun C' hdom ↦ ?_⟩
    · have he0 : C.reverse.cycEdge hCr.isCycle.not_nil 0 = C.cycEdge hC.isCycle.not_nil (-1) := by
        simpa using C.cycEdge_reverse hC.isCycle.not_nil hCr.isCycle.not_nil 0
      refine (color_eq_of_val_eq c (h₂ := (C.isLink_cycEdge hC.isCycle.not_nil (-1)).edge_mem)
        he0).trans ?_
      rw [cycEdge_color_of_zero hC (rfl : cycEdgeColor c hC 0 = _)]
      simp only [show ¬ Even (-1 : ℤ) by decide, ↓reduceIte]
      simpa [EdgeColor.flip_flip] using congrArg EdgeColor.flip (EdgeColor.ne_iff_eq_flip.mp hc0)
    · have hrev := hdom.reverse_left
      rwa [Walk.reverse_reverse] at hrev

/-- In a loopless `2`-`M`-closed multigraph, any two vertex-disjoint alternating cycles `C₁` and
`C₂` joined by at least one edge either merge into a single alternating cycle with vertex set
`C₁.vertexSet ∪ C₂.vertexSet`, or satisfy `ColorDominates G c C₁ C₂` or
`ColorDominates G c C₂ C₁`. -/
theorem merge_or_colorDominates_of_adj_cycles [G.Loopless]
    (hclosed : IsTwoMClosed G c) {x₁ x₂ : α} {C₁ : G.Walk x₁ x₁} {C₂ : G.Walk x₂ x₂}
    (hC₁ : C₁.IsAlternatingCycle c) (hC₂ : C₂.IsAlternatingCycle c)
    (hdisj : Disjoint C₁.vertexSet C₂.vertexSet)
    (hadj : ∃ u ∈ C₁.vertexSet, ∃ v ∈ C₂.vertexSet, G.Adj u v) :
    (∃ (z : α) (M : G.Walk z z),
      M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) ∨
    ColorDominates G c C₁ C₂ ∨
    ColorDominates G c C₂ C₁ := by
  rcases merge_or_complete_cross_edges hclosed hC₁ hC₂ hdisj hadj with hmerge | hadj_all
  · exact Or.inl hmerge
  · by_cases hmerge : HasMerge c C₁ C₂
    · exact Or.inl hmerge
    · obtain ⟨e₀, he₀⟩ :=
        hadj_all (C₁.cycVert 0) (C₁.mem_vertexSet_cycVert 0)
          (C₂.cycVert 0) (C₂.mem_vertexSet_cycVert 0)
      let γ : EdgeColor := c ⟨e₀, he₀.edge_mem⟩
      obtain ⟨D₁, hD₁, hD₁_vset, hD₁_0, hcD₁, hdom₁⟩ := exists_oriented_firstEdge hC₁ γ
      obtain ⟨D₂, hD₂, hD₂_vset, hD₂_0, hcD₂, hdom₂⟩ := exists_oriented_firstEdge hC₂ γ
      have hdisjD : Disjoint D₁.vertexSet D₂.vertexSet := by rwa [hD₁_vset, hD₂_vset]
      have hnoD : ¬ HasMerge c D₁ D₂ := by simpa [HasMerge, hD₁_vset, hD₂_vset] using hmerge
      have hadjD : ∀ u ∈ D₁.vertexSet, ∀ v ∈ D₂.vertexSet, G.Adj u v := by
        simpa [hD₁_vset, hD₂_vset] using hadj_all
      have he₀D : G.IsLink e₀ (D₁.cycVert 0) (D₂.cycVert 0) := by rwa [hD₁_0, hD₂_0]
      have hc0D : cycEdgeColor c hD₁ 0 = cycEdgeColor c hD₂ 0 := hcD₁.trans hcD₂.symm
      by_cases hcase1 : ∃ j : ℤ, Even j ∧ crossColor c hadjD 0 j = γ.flip
      · obtain ⟨j, hj, hcj⟩ := hcase1
        exact (hnoD (exists_merge_of_mixed_oddSubscript_crossEdges hD₁ hD₂ hdisjD hadjD hcD₁ hcD₂
          hj he₀D rfl (crossEdge_isLink hadjD 0 j) hcj)).elim
      · have hev_all : ∀ j : ℤ, Even j → crossColor c hadjD 0 j = γ := fun j hj ↦ by
          by_contra hne; exact hcase1 ⟨j, hj, EdgeColor.ne_iff_eq_flip.mp hne⟩
        by_cases hcase2 : ∃ j₁ j₂ : ℤ, ¬ Even j₁ ∧ ¬ Even j₂ ∧
            crossColor c hadjD 0 j₁ = γ.flip ∧ crossColor c hadjD 0 j₂ = γ
        · obtain ⟨j₁, j₂, hj₁, hj₂, hcj₁, hcj₂⟩ := hcase2
          exact (hnoD (exists_merge_of_mixed_evenSubscript_crossEdges hD₁ hD₂ hdisjD hadjD
            hcD₁ hcD₂ hj₁ hj₂ (crossEdge_isLink hadjD 0 j₁) hcj₁
            (crossEdge_isLink hadjD 0 j₂) hcj₂)).elim
        · by_cases hc01 : crossColor c hadjD 0 1 = γ
          · have hall_j : ∀ j : ℤ, crossColor c hadjD 0 j = γ := fun j ↦ by
              by_cases hj : Even j
              · exact hev_all j hj
              · by_contra hne
                exact hcase2 ⟨j, 1, hj, by decide, EdgeColor.ne_iff_eq_flip.mp hne, hc01⟩
            have hunif₁ : ∀ (e : β) (v : α) (he : G.IsLink e (D₁.cycVert 0) v),
                v ∈ D₂.vertexSet → c ⟨e, he.edge_mem⟩ = γ := by
              intro e v he hv
              rw [← D₂.range_cycVert_eq_vertexSet] at hv; obtain ⟨j, rfl⟩ := hv
              exact (isLink_color_eq_crossColor hD₁ hD₂ hdisjD hnoD hadjD hc0D he).trans (hall_j j)
            rcases merge_or_dominatesWithColor_of_uniform_crossEdges hclosed hD₁ hD₂ hdisjD hadjD
                hcD₁ hcD₂ hunif₁ with hm | hdom
            · exact (hnoD hm).elim
            · exact Or.inr (Or.inl ((hdom₁ D₂ ((colorDominates_iff_exists G c D₁ D₂).mpr
                ⟨γ, hdom⟩)).congr_right hC₂ hD₂_vset.symm))
          · have hc01_flip : crossColor c hadjD 0 1 = γ.flip := EdgeColor.ne_iff_eq_flip.mp hc01
            have hodd_all : ∀ j : ℤ, ¬ Even j → crossColor c hadjD 0 j = γ.flip := fun j hj ↦ by
              by_contra hne
              exact hcase2 ⟨1, j, by decide, hj, hc01_flip,
                by simpa [EdgeColor.flip_flip] using EdgeColor.ne_iff_eq_flip.mp hne⟩
            have hall_i : ∀ i : ℤ, crossColor c hadjD i 0 = γ := fun i ↦ by
              by_cases hi : Even i
              · simpa [hi, hev_all (-i) (even_neg.mpr hi)] using
                  crossColor_even_shift (i := 0) (j := -i) hD₁ hD₂ hdisjD hnoD hadjD hc0D
                    ⟨fun _ ↦ even_neg.mpr hi, fun _ ↦ Even.zero⟩ i
              · simpa [hi, hodd_all i hi, EdgeColor.flip_flip] using
                  crossColor_odd_shift (i := 0) (j := i) hD₁ hD₂ hdisjD hnoD hadjD hc0D
                    ⟨fun _ ↦ hi, fun _ ↦ Even.zero⟩ i
            have hunif₂ : ∀ (e : β) (u : α) (he : G.IsLink e (D₂.cycVert 0) u),
                u ∈ D₁.vertexSet → c ⟨e, he.edge_mem⟩ = γ := by
              intro e u he hu
              rw [← D₁.range_cycVert_eq_vertexSet] at hu; obtain ⟨i, rfl⟩ := hu
              exact (isLink_color_eq_crossColor hD₁ hD₂ hdisjD hnoD hadjD hc0D he.symm).trans
                (hall_i i)
            rcases merge_or_dominatesWithColor_of_uniform_crossEdges hclosed hD₂ hD₁ hdisjD.symm
                (fun v hv u hu ↦ (hadjD u hu v hv).symm) hcD₂ hcD₁ hunif₂ with hm | hdom
            · obtain ⟨z, M, hM, hMv⟩ := hm
              exact (hnoD ⟨z, M, hM, hMv.trans (Set.union_comm _ _)⟩).elim
            · exact Or.inr (Or.inr ((hdom₂ D₁ ((colorDominates_iff_exists G c D₂ D₁).mpr
                ⟨γ, hdom⟩)).congr_right hC₁ hD₁_vset.symm))

end CycleMergingCases

end Papers.arxiv_1810_04372
