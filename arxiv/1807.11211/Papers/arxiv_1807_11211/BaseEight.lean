module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1807_11211.BaseSeven

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Base Case $n = 8$ for the $3$-Step Induction (`arXiv:1807.11211v1`)

Proves `#H.edges ≤ 18 = balancedPartiteCount 8` for every triple system `H` on $8$ vertices
satisfying `¬ ContainsBoundedBergeK4 H 9`, completing the three residue-class base cases
$n \in \{6, 7, 8\}$ needed to launch the $3$-step induction `n → n - 3` across all $n \ge 6$.
-/

@[expose] public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 3. Base case $n = 8$ (`#H.edges ≤ 18`) -/

section BaseEight

private def pairsFin5Vec : Fin 10 → (Fin 5 × Fin 5)
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

private def pairsFin5List : List (Fin 5 × Fin 5) :=
  [pairsFin5Vec 0, pairsFin5Vec 1, pairsFin5Vec 2, pairsFin5Vec 3, pairsFin5Vec 4,
   pairsFin5Vec 5, pairsFin5Vec 6, pairsFin5Vec 7, pairsFin5Vec 8, pairsFin5Vec 9]

private def adjFromBools5 (gs : List Bool) (u v : Fin 5) : Bool :=
  match if u < v then (u, v) else (v, u) with
  | (0, 1) => gs[0]?.getD false
  | (0, 2) => gs[1]?.getD false
  | (0, 3) => gs[2]?.getD false
  | (0, 4) => gs[3]?.getD false
  | (1, 2) => gs[4]?.getD false
  | (1, 3) => gs[5]?.getD false
  | (1, 4) => gs[6]?.getD false
  | (2, 3) => gs[7]?.getD false
  | (2, 4) => gs[8]?.getD false
  | (3, 4) => gs[9]?.getD false
  | _ => false

private def thirdNonEdge5 : Fin 3 → (Fin 5 × Fin 5)
  | 0 => (0, 2)
  | 1 => (2, 3)
  | 2 => (3, 4)

private def fin5Elems : List (Fin 5) := [0, 1, 2, 3, 4]

private def permVec5 (p₀ p₁ p₂ p₃ p₄ : Fin 5) : Fin 5 → Fin 5
  | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄

private def hasCanonPerm3 (gs : List Bool) : Bool :=
  if (gs.map boolToNat).sum < 7 then true
  else if coresFin5.any (fun (c₀, c₁, c₂, c₃) ↦
      adjFromBools5 gs c₀ c₁ && adjFromBools5 gs c₀ c₂ && adjFromBools5 gs c₀ c₃ &&
      adjFromBools5 gs c₁ c₂ && adjFromBools5 gs c₁ c₃ && adjFromBools5 gs c₂ c₃) then true
  else
    fin5Elems.any fun p₀ ↦ fin5Elems.any fun p₁ ↦ (p₀ != p₁) &&
      fin5Elems.any fun p₂ ↦ (p₀ != p₂ && p₁ != p₂) &&
        fin5Elems.any fun p₃ ↦ (p₀ != p₃ && p₁ != p₃ && p₂ != p₃) &&
          fin5Elems.any fun p₄ ↦ (p₀ != p₄ && p₁ != p₄ && p₂ != p₄ && p₃ != p₄) &&
            ([0, 1, 2] : List (Fin 3)).any fun k ↦
              let nonE := [((0 : Fin 5), (1 : Fin 5)), (1, 2), thirdNonEdge5 k]
              let pf := permVec5 p₀ p₁ p₂ p₃ p₄
              pairsFin5List.all fun (i, j) ↦
                decide ((i, j) ∈ nonE) || adjFromBools5 gs (pf i) (pf j)

private lemma canon_perm3_bool (g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ : Bool) :
    hasCanonPerm3 [g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉] = true := by
  decide +revert

private def pairsFin4List : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def coreMap4 (c₀ c₁ c₂ c₃ : Fin 5) : Fin 4 → Fin 5
  | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃

private def covMissPairs4 (act : List (Fin 5 × Fin 5 × Fin 5)) (cm : Fin 4 → Fin 5) :
    List (Fin 4 × Fin 4) → Bool
  | [] => true
  | [p₁] => act.any (covFin (cm p₁.1) (cm p₁.2))
  | [p₁, p₂] =>
      (act.filter (covFin (cm p₁.1) (cm p₁.2))).any fun t₁ ↦
        (act.filter (covFin (cm p₂.1) (cm p₂.2))).any fun t₂ ↦ t₁ != t₂
  | _ => false

private def checkCanonSDR5 (k : Fin 3) (ms : List Bool) : Bool :=
  if (ms.map boolToNat).sum < 5 then true
  else
    let nonE := [((0 : Fin 5), (1 : Fin 5)), (1, 2), thirdNonEdge5 k]
    let act := selectByBools triplesFin5List ms
    coresFin5.any fun (c₀, c₁, c₂, c₃) ↦
      (decide (c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃)) &&
      let cm := coreMap4 c₀ c₁ c₂ c₃
      let miss4 := pairsFin4List.filter fun p ↦ decide ((cm p.1, cm p.2) ∈ nonE)
      covMissPairs4 act cm miss4

private lemma fin5_canon_sdr_bool (k : Fin 3) (m₀ m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ : Bool) :
    checkCanonSDR5 k [m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉] = true := by
  decide +revert

private lemma componentBound_split_five {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 5) :
    componentBound a + componentBound b ≤ 11 := by
  have hcases :
      (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma fin5_lt_cases {u v : Fin 5} (h : u < v) :
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := by
  revert h v u; decide

private lemma pairsFin5Vec_ordered (idx : Fin 10) :
    (pairsFin5Vec idx).1 < (pairsFin5Vec idx).2 := by
  fin_cases idx <;> decide

private lemma pairsFin5_mem_list {i j : Fin 5} (hij : i < j) :
    (i, j) ∈ pairsFin5List := by
  revert hij j i; decide

private lemma pairsFin5_exhaustive {i j : Fin 5} (hij : i < j) :
    ∃ idx : Fin 10, pairsFin5Vec idx = (i, j) := by
  revert hij j i; decide

private lemma pairsFin4_mem_list {a b : Fin 4} (hab : a < b) :
    (a, b) ∈ pairsFin4List := by
  revert hab b a; decide

private lemma coreMap4_strictMono {c₀ c₁ c₂ c₃ : Fin 5}
    (hc : c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃) {a b : Fin 4} (hab : a < b) :
    coreMap4 c₀ c₁ c₂ c₃ a < coreMap4 c₀ c₁ c₂ c₃ b := by
  have h01 := hc.1; have h12 := hc.2.1; have h23 := hc.2.2
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
    revert hab b a; decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    dsimp only [coreMap4]
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact h12
  · exact h12.trans h23
  · exact h23

private lemma mem_coresFin5_ordered {q : Fin 5 × Fin 5 × Fin 5 × Fin 5}
    (hm : q ∈ coresFin5) :
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  simp only [coresFin5_def, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma adjFromBools5_lt (P : Fin 5 → Fin 5 → Prop) [∀ u v, Decidable (P u v)]
    {u v : Fin 5} (h : u < v) :
    adjFromBools5
      [decide (P 0 1), decide (P 0 2), decide (P 0 3), decide (P 0 4), decide (P 1 2),
       decide (P 1 3), decide (P 1 4), decide (P 2 3), decide (P 2 4), decide (P 3 4)] u v = true ↔
      P u v := by
  rcases fin5_lt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [adjFromBools5]

private lemma adjFromBools5_diag (gs : List Bool) (u : Fin 5) :
    adjFromBools5 gs u u = false := by
  fin_cases u <;> simp [adjFromBools5]

private lemma adjFromBools5_symm (gs : List Bool) (u v : Fin 5) :
    adjFromBools5 gs u v = adjFromBools5 gs v u := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hnot : ¬ v < u := asymm hlt
    simp [adjFromBools5, hlt, hnot]
  · rfl
  · have hnot : ¬ u < v := asymm hgt
    simp [adjFromBools5, hgt, hnot]

private lemma adjFromBools5_iff (P : Fin 5 → Fin 5 → Prop) [∀ u v, Decidable (P u v)]
    (hsym : ∀ u v, P u v → P v u) (hirr : ∀ u, ¬ P u u) (u v : Fin 5) :
    adjFromBools5
      [decide (P 0 1), decide (P 0 2), decide (P 0 3), decide (P 0 4), decide (P 1 2),
       decide (P 1 3), decide (P 1 4), decide (P 2 3), decide (P 2 4), decide (P 3 4)] u v = true ↔
      P u v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact adjFromBools5_lt P hlt
  · rw [adjFromBools5_diag]
    simp [hirr u]
  · rw [adjFromBools5_symm, adjFromBools5_lt P hgt]
    exact ⟨hsym v u, hsym u v⟩

/-- On $8$ vertices, any triple system `H` without a Berge-$K_4$ spanning at most $9$ vertices has
at most $18 = f(8)$ hyperedges. -/
theorem card_edges_le_eighteen_of_card_eq_eight {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card V = 8)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    #H.edges ≤ 18 := by
  classical
  by_contra hgt
  have hge19 : 19 ≤ #H.edges := by omega
  have hind5_le : ∀ {A : Finset V}, A ∈ H.edges → #(H.induce (univ \ A)).edges ≤ 5 := by
    intro A hA
    have hc5 : Fintype.card ↥(univ \ A) = 5 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ A), card_univ, hcard,
        H.edge_card A hA]
    have hle5 := card_edges_le_five_of_card_eq_five hc5
      (fun hb ↦ hfree (containsBoundedBergeK4_of_restrictToFinset hb))
    rwa [card_edges_restrictToFinset] at hle5
  by_cases hk4 : completeTripleFour.Embeds H
  · rcases exists_base_traceEdges_le_of_completeTripleFour hfree hk4 with ⟨A, hA, htr⟩
    have htr12 : #(traceEdges H A) ≤ 12 := by
      rw [hcard] at htr; exact htr.trans (by decide)
    have hind5 := hind5_le hA
    have hpart := card_edges_eq_one_add_traceEdges_of_mem hA
    omega
  · -- Extract `A ∈ H.edges` with `#(traceEdges H A) ≤ 13` AND
    -- (`#(traceEdges H A) ≤ 11 ∨ traceSurplus H A univ ≤ 6`)!
    obtain ⟨A, hA, htr13, hsplit_or_surp⟩ :
        ∃ A ∈ H.edges, #(traceEdges H A) ≤ 13 ∧
          (#(traceEdges H A) ≤ 11 ∨ traceSurplus H A univ ≤ 6) := by
      by_cases hk4m : k4MinusEdge.Embeds H
      · rcases BergeTriangle.exists_of_k4MinusEdge hk4m with ⟨B, hxy⟩
        have hc_univ5 : #(univ : Finset {v : V // v ∉ B.base}) = 5 := by
          rw [card_traceVerts_univ, hcard, B.card_base]
        have htr_le13 : #(traceEdges H B.base) ≤ 13 := by
          have hu := card_traceSubEdges_le_componentBound_of_closed
            (U := (univ : Finset {v : V // v ∉ B.base})) (fun _ _ _ _ ↦ mem_univ _)
            (fun C hC _ ↦
              (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4 hfree hC).1)
          rw [traceSubEdges_univ, hc_univ5] at hu
          exact hu.trans (by decide)
        let x₀ : {v : V // v ∉ B.base} := ⟨B.x, B.x_not_mem⟩
        set C₀ := (univ : Finset {v : V // v ∉ B.base}).filter
          (fun w ↦ (traceSimpleGraph H B.base).Reachable x₀ w)
        have hxC₀ : x₀ ∈ C₀ := mem_filter.mpr ⟨mem_univ x₀, SimpleGraph.Reachable.refl x₀⟩
        have hC₀_comp : IsTraceComponent H B.base C₀ := by
          refine ⟨⟨x₀, hxC₀⟩, fun u hu w ↦ ?_⟩
          have hxu := (mem_filter.mp hu).2
          exact ⟨fun huw ↦ mem_filter.mpr ⟨mem_univ w, hxu.trans huw⟩,
            fun hw ↦ hxu.symm.trans (mem_filter.mp hw).2⟩
        refine ⟨B.base, B.base_mem, htr_le13, ?_⟩
        by_cases hC₀_u : C₀ = univ
        · right
          have hs := (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4
            hfree hC₀_comp).2 hxC₀
          rwa [hC₀_u, hc_univ5] at hs
        · left
          set R₀ := (univ : Finset {v : V // v ∉ B.base}) \ C₀
          have hC₀_pos : 1 ≤ #C₀ := card_pos.mpr ⟨x₀, hxC₀⟩
          have hR₀_pos : 1 ≤ #R₀ := card_pos.mpr (sdiff_nonempty.mpr
            fun hsub ↦ hC₀_u (Subset.antisymm (subset_univ _) hsub))
          have hdisj : Disjoint C₀ R₀ := disjoint_sdiff_self_right
          have hunion : C₀ ∪ R₀ = univ := union_sdiff_of_subset (subset_univ _)
          have hno_cross : ∀ u ∈ C₀, ∀ w ∈ R₀, ¬ (traceSimpleGraph H B.base).Adj u w :=
            fun u hu w hwR hadj ↦ (mem_sdiff.mp hwR).2 ((hC₀_comp.2 u hu w).mp hadj.reachable)
          have hR₀_cl : ∀ u ∈ R₀, ∀ w, (traceSimpleGraph H B.base).Adj u w → w ∈ R₀ :=
            fun u huR w hadj ↦
              mem_sdiff.mpr ⟨mem_univ w, fun hwC ↦ hno_cross w hwC u huR hadj.symm⟩
          have hC₀_le := (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4
            hfree hC₀_comp).1
          have hR₀_le := card_traceSubEdges_le_componentBound_of_closed hR₀_cl fun C hC _ ↦
            (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4 hfree hC).1
          have hsp := card_traceSubEdges_union_of_no_cross_edge H B.base hdisj hno_cross
          rw [hunion, traceSubEdges_univ] at hsp
          have hsum5 : #C₀ + #R₀ = 5 := by
            rw [← hc_univ5, ← hunion, card_union_of_disjoint hdisj]
          have h11 := componentBound_split_five hC₀_pos hR₀_pos hsum5
          omega
      · have hf8_eq : balancedPartiteCount (Fintype.card V) = 18 := by rw [hcard]; decide
        have hn6 : 6 ≤ Fintype.card V := by omega
        have he19 : balancedPartiteCount (Fintype.card V) + 1 ≤ #H.edges := by omega
        rcases exists_k4MinusEdge_or_tightPath hn6 he19 with hk4m' | hp5
        · exact absurd hk4m' hk4m
        · rcases BergeTriangle.exists_of_tightPath hp5 with ⟨B, hxy⟩
          rcases dumbbell_or_good_of_k4MinusEdge_free B hxy hk4m hfree with hsplit | hgood
          · rw [hcard] at hsplit
            have h10 : componentBound 2 + componentBound (8 - 5) = 10 := by decide
            exact ⟨B.base, B.base_mem, by omega, Or.inl (by omega)⟩
          · have hbound := card_traceSubEdges_le_traceBound_of_good B.card_base hfree hgood
            rw [traceSubEdges_univ, card_traceVerts_univ, hcard, B.card_base] at hbound
            have htb13 : traceBound (8 - 3) = 13 := by decide
            rw [isBadTraceSet_iff, not_lt, card_traceVerts_univ, hcard, B.card_base] at hgood
            exact ⟨B.base, B.base_mem, by omega, Or.inr (by omega)⟩
    have hind_le5 := hind5_le hA
    have hpart := card_edges_eq_one_add_traceEdges_of_mem hA
    rcases hsplit_or_surp with htr11 | hsurp6
    · omega
    · by_cases hind5_eq : #(H.induce (univ \ A)).edges = 5
      · -- Must have `7 ≤ #(traceSimpleSubEdges H A univ)`:
        have hsimp_ge7 : 7 ≤ #(traceSimpleSubEdges H A univ) := by
          have hts := card_traceSubEdges_eq_simple_add_surplus H A univ
          rw [traceSubEdges_univ] at hts
          omega
        have hf_card5 : Fintype.card {v : V // v ∉ A} = 5 := by
          rw [← card_univ, card_traceVerts_univ, hcard, H.edge_card A hA]
        let g₅ : Fin 5 ≃ {v : V // v ∉ A} := (Fintype.equivFinOfCardEq hf_card5).symm
        let P : Fin 5 → Fin 5 → Prop := fun i j ↦ (traceSimpleGraph H A).Adj (g₅ i) (g₅ j)
        have hP_sym : ∀ u v, P u v → P v u := fun _ _ h ↦ h.symm
        have hP_irr : ∀ u, ¬ P u u := fun u h ↦ (traceSimpleGraph H A).loopless.irrefl (g₅ u) h
        let pairSym : Fin 10 → Sym2 {v : V // v ∉ A} :=
          fun idx ↦ s(g₅ (pairsFin5Vec idx).1, g₅ (pairsFin5Vec idx).2)
        have hps_inj : Function.Injective pairSym := by
          intro idx₁ idx₂ hEq
          have hsym := Sym2.eq_iff.mp hEq
          have ho1 := pairsFin5Vec_ordered idx₁
          have ho2 := pairsFin5Vec_ordered idx₂
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hp : pairsFin5Vec idx₁ = pairsFin5Vec idx₂ :=
              Prod.ext (g₅.injective h1) (g₅.injective h2)
            revert hp; fin_cases idx₁ <;> fin_cases idx₂ <;> decide
          · have hv1 := congrArg Fin.val (g₅.injective h1)
            have hv2 := congrArg Fin.val (g₅.injective h2)
            omega
        have hps_range : ∀ s ∈ traceSimpleSubEdges H A univ, ∃ idx : Fin 10, pairSym idx = s := by
          intro s hs
          refine Sym2.ind (fun u w hs' ↦ ?_) s hs
          have hnd_s := (mem_filter.mp (mem_filter.mp hs').1).2
          have huw_ne : u ≠ w := Sym2.mk_isDiag_iff.not.mp hnd_s
          let i := g₅.symm u; let j := g₅.symm w
          have hij_ne : i ≠ j := fun h ↦ huw_ne (by
            have := congrArg g₅ h; simpa [i, j] using this)
          rcases lt_trichotomy i j with hlt | hEq | hgt
          · rcases pairsFin5_exhaustive hlt with ⟨idx, hidx⟩
            exact ⟨idx, by simp [pairSym, hidx, i, j]⟩
          · exact absurd hEq hij_ne
          · rcases pairsFin5_exhaustive hgt with ⟨idx, hidx⟩
            refine ⟨idx, ?_⟩
            rw [Sym2.eq_swap]
            simp [pairSym, hidx, i, j]
        have hps_iff : ∀ idx : Fin 10,
            (pairSym idx ∈ traceSimpleSubEdges H A univ) ↔
              P (pairsFin5Vec idx).1 (pairsFin5Vec idx).2 := by
          intro idx
          have hlt := pairsFin5Vec_ordered idx
          have hne : g₅ (pairsFin5Vec idx).1 ≠ g₅ (pairsFin5Vec idx).2 :=
            fun h ↦ (ne_of_lt hlt) (g₅.injective h)
          have hmu : pairSym idx ∈ (univ : Finset {v : V // v ∉ A}).sym2 :=
            mem_sym2_iff.mpr fun _ _ ↦ mem_univ _
          have hnd : ¬ (pairSym idx).IsDiag := Sym2.mk_isDiag_iff.not.mpr hne
          dsimp only [pairSym, P] at hmu hnd ⊢
          rw [traceSimpleSubEdges_def, mem_filter, mem_filter, traceSimpleGraph_adj,
            edgeMultSym2_mk]
          simp only [hne, ↓reduceIte]
          exact ⟨fun ⟨_, hm⟩ ↦ ⟨hne, hm⟩, fun ⟨_, hm⟩ ↦ ⟨⟨hmu, hnd⟩, hm⟩⟩
        have hdec_eq : ∀ idx : Fin 10,
            decide (pairSym idx ∈ traceSimpleSubEdges H A univ) =
              decide (P (pairsFin5Vec idx).1 (pairsFin5Vec idx).2) :=
          fun idx ↦ decide_eq_decide.mpr (hps_iff idx)
        let gs : List Bool :=
          [decide (P 0 1), decide (P 0 2), decide (P 0 3), decide (P 0 4), decide (P 1 2),
           decide (P 1 3), decide (P 1 4), decide (P 2 3), decide (P 2 4), decide (P 3 4)]
        have hsum_gs : 7 ≤ (gs.map boolToNat).sum := by
          have hs := sum_bool_vec10_ge hps_inj (Subset.refl (traceSimpleSubEdges H A univ))
            hps_range
          simp only [hdec_eq, pairsFin5Vec] at hs
          exact hsimp_ge7.trans hs
        have hcanon := canon_perm3_bool
          (decide (P 0 1)) (decide (P 0 2)) (decide (P 0 3)) (decide (P 0 4)) (decide (P 1 2))
          (decide (P 1 3)) (decide (P 1 4)) (decide (P 2 3)) (decide (P 2 4)) (decide (P 3 4))
        change hasCanonPerm3 gs = true at hcanon
        have hnot_lt7 : ¬ (gs.map boolToNat).sum < 7 := by omega
        have hno_k4_gs : (coresFin5.any (fun (c₀, c₁, c₂, c₃) ↦
            adjFromBools5 gs c₀ c₁ && adjFromBools5 gs c₀ c₂ && adjFromBools5 gs c₀ c₃ &&
            adjFromBools5 gs c₁ c₂ && adjFromBools5 gs c₁ c₃ &&
            adjFromBools5 gs c₂ c₃)) = false := by
          rw [Bool.eq_false_iff]
          intro htrue
          simp only [List.any_eq_true, Bool.and_eq_true] at htrue
          rcases htrue with ⟨⟨c₀, c₁, c₂, c₃⟩, hmc,
            ⟨⟨⟨⟨⟨ha01, ha02⟩, ha03⟩, ha12⟩, ha13⟩, ha23⟩⟩
          have hc_ord : c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ := mem_coresFin5_ordered hmc
          let cm := coreMap4 c₀ c₁ c₂ c₃
          have hcm_inj : Function.Injective cm := fun a b hab ↦ by
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · exact absurd hab (ne_of_lt (coreMap4_strictMono hc_ord hlt))
            · rfl
            · exact absurd hab.symm (ne_of_lt (coreMap4_strictMono hc_ord hgt))
          have hP01 := (adjFromBools5_iff P hP_sym hP_irr c₀ c₁).mp ha01
          have hP02 := (adjFromBools5_iff P hP_sym hP_irr c₀ c₂).mp ha02
          have hP03 := (adjFromBools5_iff P hP_sym hP_irr c₀ c₃).mp ha03
          have hP12 := (adjFromBools5_iff P hP_sym hP_irr c₁ c₂).mp ha12
          have hP13 := (adjFromBools5_iff P hP_sym hP_irr c₁ c₃).mp ha13
          have hP23 := (adjFromBools5_iff P hP_sym hP_irr c₂ c₃).mp ha23
          refine hfree (containsBoundedBergeK4_of_trace_or_induce (by omega)
            (g₅.injective.comp hcm_inj) (miss := []) (fun a b hab ↦ Or.inr ?_) (Or.inl rfl))
          have hcases_ab : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
              (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
            revert hab b a; decide
          rcases hcases_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hP01
          · exact hP02
          · exact hP03
          · exact hP12
          · exact hP13
          · exact hP23
        simp only [hasCanonPerm3, hnot_lt7, ↓reduceIte, hno_k4_gs, Bool.false_eq_true,
          List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hcanon
        rcases hcanon with ⟨p₀, _, p₁, _, hp01, p₂, _, ⟨hp02, hp12⟩, p₃, _,
          ⟨⟨hp03, hp13⟩, hp23⟩, p₄, _, ⟨⟨⟨hp04, hp14⟩, hp24⟩, hp34⟩, k, _, hcov_perm⟩
        let pf : Fin 5 → Fin 5 := permVec5 p₀ p₁ p₂ p₃ p₄
        have hpf_inj : Function.Injective pf := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp only [pf, permVec5] at hab
          · rfl
          · exact absurd hab hp01
          · exact absurd hab hp02
          · exact absurd hab hp03
          · exact absurd hab hp04
          · exact absurd hab.symm hp01
          · rfl
          · exact absurd hab hp12
          · exact absurd hab hp13
          · exact absurd hab hp14
          · exact absurd hab.symm hp02
          · exact absurd hab.symm hp12
          · rfl
          · exact absurd hab hp23
          · exact absurd hab hp24
          · exact absurd hab.symm hp03
          · exact absurd hab.symm hp13
          · exact absurd hab.symm hp23
          · rfl
          · exact absurd hab hp34
          · exact absurd hab.symm hp04
          · exact absurd hab.symm hp14
          · exact absurd hab.symm hp24
          · exact absurd hab.symm hp34
          · rfl
        let g' : Fin 5 → {v : V // v ∉ A} := fun i ↦ g₅ (pf i)
        have hg'_inj : Function.Injective g' := g₅.injective.comp hpf_inj
        have hg'_val_inj : Function.Injective (fun i : Fin 5 ↦ (g' i).1) :=
          fun a b h ↦ hg'_inj (Subtype.ext h)
        have hg'_surj_sdiff :
            (univ : Finset (Fin 5)).image (fun i ↦ (g' i).1) = univ \ A := by
          apply eq_of_subset_of_card_le
          · intro u hu
            rcases mem_image.mp hu with ⟨i, _, rfl⟩
            exact mem_sdiff.mpr ⟨mem_univ _, (g' i).2⟩
          · rw [card_sdiff_of_subset (subset_univ A), card_univ, hcard, H.edge_card A hA,
              card_image_of_injective _ hg'_val_inj, card_univ, Fintype.card_fin]
        let nonE : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), thirdNonEdge5 k]
        have hcov5 : ∀ {i j : Fin 5}, i < j →
            (i, j) ∈ nonE ∨ (traceSimpleGraph H A).Adj (g' i) (g' j) := by
          intro i j hij
          rcases hcov_perm (i, j) (pairsFin5_mem_list hij) with hmem_ne | hadj_b
          · exact Or.inl hmem_ne
          · exact Or.inr ((adjFromBools5_iff P hP_sym hP_irr (pf i) (pf j)).mp hadj_b)
        let vecM : Fin 10 → Finset V :=
          fun idx ↦ (tripleFinset (triplesFin5Vec idx)).image (fun i ↦ (g' i).1)
        have hvecM_inj : Function.Injective vecM := by
          intro idx₁ idx₂ hEq
          have htf := image_injective hg'_val_inj hEq
          have htup := ordered_triple_eq_of_tripleFinset_eq
            (triplesFin5Vec_ordered idx₁) (triplesFin5Vec_ordered idx₂) htf
          revert htup; fin_cases idx₁ <;> fin_cases idx₂ <;> decide
        have hind_subH : (H.induce (univ \ A)).edges ⊆ H.edges :=
          fun _ he ↦ (mem_induce_edges_iff.mp he).1
        have hind_range : ∀ e ∈ (H.induce (univ \ A)).edges, ∃ idx : Fin 10, vecM idx = e := by
          intro e he
          rcases mem_induce_edges_iff.mp he with ⟨heH, he_sub⟩
          let s : Finset (Fin 5) := univ.filter (fun i ↦ (g' i).1 ∈ e)
          have hs_img : s.image (fun i ↦ (g' i).1) = e := by
            apply Subset.antisymm
            · intro u hu; rcases mem_image.mp hu with ⟨i, hi, rfl⟩
              exact (mem_filter.mp hi).2
            · intro u hu
              have hvu : u ∈ (univ : Finset (Fin 5)).image (fun i ↦ (g' i).1) :=
                hg'_surj_sdiff.symm ▸ he_sub hu
              rcases mem_image.mp hvu with ⟨i, _, rfl⟩
              exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hu⟩, rfl⟩
          have hs3 : #s = 3 := by
            have hc3 := H.edge_card e heH
            rwa [← hs_img, card_image_of_injective _ hg'_val_inj] at hc3
          rcases triplesFin5_exhaustive s hs3 with ⟨idx, hidx⟩
          exact ⟨idx, by dsimp only [vecM]; rw [hidx, hs_img]⟩
        let ms : List Bool :=
          [decide (vecM 0 ∈ H.edges), decide (vecM 1 ∈ H.edges), decide (vecM 2 ∈ H.edges),
           decide (vecM 3 ∈ H.edges), decide (vecM 4 ∈ H.edges), decide (vecM 5 ∈ H.edges),
           decide (vecM 6 ∈ H.edges), decide (vecM 7 ∈ H.edges), decide (vecM 8 ∈ H.edges),
           decide (vecM 9 ∈ H.edges)]
        have hsum_ms : 5 ≤ (ms.map boolToNat).sum := by
          have hs := sum_bool_vec10_ge hvecM_inj hind_subH hind_range
          rw [hind5_eq] at hs
          exact hs
        have hsdr := fin5_canon_sdr_bool k
          (decide (vecM 0 ∈ H.edges)) (decide (vecM 1 ∈ H.edges)) (decide (vecM 2 ∈ H.edges))
          (decide (vecM 3 ∈ H.edges)) (decide (vecM 4 ∈ H.edges)) (decide (vecM 5 ∈ H.edges))
          (decide (vecM 6 ∈ H.edges)) (decide (vecM 7 ∈ H.edges)) (decide (vecM 8 ∈ H.edges))
          (decide (vecM 9 ∈ H.edges))
        change checkCanonSDR5 k ms = true at hsdr
        have hnot_lt5 : ¬ (ms.map boolToNat).sum < 5 := by omega
        simp only [checkCanonSDR5, hnot_lt5, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hsdr
        rcases hsdr with ⟨⟨c₀, c₁, c₂, c₃⟩, _, hc_ord, hcov_miss⟩
        let cm := coreMap4 c₀ c₁ c₂ c₃
        have hcm_inj : Function.Injective cm := fun a b hab ↦ by
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd hab (ne_of_lt (coreMap4_strictMono hc_ord hlt))
          · rfl
          · exact absurd hab.symm (ne_of_lt (coreMap4_strictMono hc_ord hgt))
        let act := selectByBools triplesFin5List ms
        let miss4 := pairsFin4List.filter fun p ↦ decide ((cm p.1, cm p.2) ∈ nonE)
        change covMissPairs4 act cm miss4 = true at hcov_miss
        have hact_memH : ∀ {t : Fin 5 × Fin 5 × Fin 5}, t ∈ act →
            (tripleFinset t).image (fun i ↦ (g' i).1) ∈ H.edges ∧
            (tripleFinset t).image (fun i ↦ (g' i).1) ⊆ univ \ A ∧
            (t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by
          intro t ht
          have heH : (tripleFinset t).image (fun i ↦ (g' i).1) ∈ H.edges :=
            mem_selectByBools_ten_true triplesFin5Vec
              (fun s ↦ (tripleFinset s).image (fun i ↦ (g' i).1) ∈ H.edges) ht
          have hsub_sdiff : (tripleFinset t).image (fun i ↦ (g' i).1) ⊆ univ \ A := by
            intro u hu; rcases mem_image.mp hu with ⟨i, _, rfl⟩
            exact mem_sdiff.mpr ⟨mem_univ _, (g' i).2⟩
          have hmt := mem_selectByBools_sub ht
          have hord_t : t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
            simp only [triplesFin5List_def, List.mem_cons, List.not_mem_nil, or_false] at hmt
            rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact ⟨heH, hsub_sdiff, hord_t⟩
        have hcov_G4 : ∀ a b : Fin 4, a < b →
            (a, b) ∈ miss4 ∨ (traceSimpleGraph H A).Adj (g' (cm a)) (g' (cm b)) := by
          intro a b hab
          rcases hcov5 (coreMap4_strictMono hc_ord hab) with hm_ne | hadj
          · exact Or.inl (List.mem_filter.mpr ⟨pairsFin4_mem_list hab, decide_eq_true hm_ne⟩)
          · exact Or.inr hadj
        refine hfree (containsBoundedBergeK4_of_trace_or_induce (by omega)
          (hg'_inj.comp hcm_inj) (miss := miss4) hcov_G4 ?_)
        rcases hmiss_eq : miss4 with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, rest⟩⟩⟩
        · exact Or.inl rfl
        · rw [hmiss_eq] at hcov_miss
          simp only [covMissPairs4, List.any_eq_true] at hcov_miss
          rcases hcov_miss with ⟨t₁, ht₁A, hc₁⟩
          rcases hact_memH ht₁A with ⟨he₁H, he₁S, _⟩
          rcases covFin_eq_true_iff.mp hc₁ with ⟨hm1a, hm1b⟩
          exact Or.inr (Or.inl ⟨p₁, rfl, (tripleFinset t₁).image (fun i ↦ (g' i).1),
            he₁H, he₁S, mem_image_of_mem _ hm1a, mem_image_of_mem _ hm1b⟩)
        · rw [hmiss_eq] at hcov_miss
          simp only [covMissPairs4, List.any_eq_true, List.mem_filter, bne_iff_ne,
            ne_eq] at hcov_miss
          rcases hcov_miss with ⟨t₁, ⟨ht₁A, hc₁⟩, t₂, ⟨ht₂A, hc₂⟩, ht12⟩
          rcases hact_memH ht₁A with ⟨he₁H, he₁S, ho₁⟩
          rcases hact_memH ht₂A with ⟨he₂H, he₂S, ho₂⟩
          rcases covFin_eq_true_iff.mp hc₁ with ⟨hm1a, hm1b⟩
          rcases covFin_eq_true_iff.mp hc₂ with ⟨hm2a, hm2b⟩
          have he12_ne : (tripleFinset t₁).image (fun i ↦ (g' i).1) ≠
              (tripleFinset t₂).image (fun i ↦ (g' i).1) := fun hEq ↦
            ht12 (ordered_triple_eq_of_tripleFinset_eq ho₁ ho₂ (image_injective hg'_val_inj hEq))
          exact Or.inr (Or.inr ⟨p₁, p₂, rfl,
            (tripleFinset t₁).image (fun i ↦ (g' i).1), he₁H,
            (tripleFinset t₂).image (fun i ↦ (g' i).1), he₂H,
            he12_ne, he₁S, he₂S,
            mem_image_of_mem _ hm1a, mem_image_of_mem _ hm1b,
            mem_image_of_mem _ hm2a, mem_image_of_mem _ hm2b⟩)
        · rw [hmiss_eq] at hcov_miss
          simp [covMissPairs4] at hcov_miss
      · omega

end BaseEight

end Papers.arxiv_1807_11211
