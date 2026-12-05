module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Blair D. Sullivan, Andrew van
   der Poel, "Mining Maximal Induced Bicliques using Odd Cycle Transversals", arXiv:1810.11421,
   https://arxiv.org/abs/1810.11421. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11421.DiasLexMIB

/-!
# Figure 1 Counterexample for Original `Dias`

This module formalizes Figure 1 (`fig:diascounterexample`, `main.tex:327-359`) of Kloster,
Sullivan, and van der Poel (`arXiv:1810.11421`): a 6-vertex graph on which original `Dias`
(Algorithm 1) fails to find the maximal induced biclique `{1, 3} × {5}`, whereas `LexMIB`
(`Modified Dias`, Section 3.1) finds all maximal induced bicliques including `{1, 3} × {5}`.

## Main definitions

- `Papers.arxiv_1810_11421.diasCounterexampleGraph`: the 6-vertex graph of Figure 1.

## Main results

- `Papers.arxiv_1810_11421.diasCounterexampleGraph_hasNoIsolates`: Figure 1 has no isolates.
- `Papers.arxiv_1810_11421.diasCounterexampleGraph_target_isMIB`: `{1, 3} × {5}` is an MIB.
- `Papers.arxiv_1810_11421.dias_misses_counterexample`: original `Dias` never outputs
  `{1, 3} × {5}` on `diasCounterexampleGraph`.
- `Papers.arxiv_1810_11421.lexMIB_finds_counterexample`: `LexMIB` outputs `{1, 3} × {5}` on
  `diasCounterexampleGraph`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph

/-- Boolean adjacency predicate for the Figure 1 graph (`main.tex:344-351`). -/
@[expose] def diasAdj (u v : Fin 6) : Bool :=
  match u.1, v.1 with
  | 0, 2 | 2, 0 => true
  | 1, 2 | 2, 1 => true
  | 1, 5 | 5, 1 => true
  | 2, 4 | 4, 2 => true
  | 2, 5 | 5, 2 => true
  | 3, 4 | 4, 3 => true
  | 3, 5 | 5, 3 => true
  | 4, 5 | 5, 4 => true
  | _, _ => false

/-- The 6-vertex graph of Figure 1 (`fig:diascounterexample`, `main.tex:344-351`) on which
original `Dias` (Algorithm 1) fails to find the MIB `{1, 3} × {5}`. -/
@[expose] def diasCounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v := diasAdj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

instance instDecidableRelDiasCounterexampleGraph :
    DecidableRel diasCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (diasAdj u v = true))

/-- Adjacency characterization for `diasCounterexampleGraph`. -/
theorem diasCounterexampleGraph_adj_iff (u v : Fin 6) :
    diasCounterexampleGraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := by
  fin_cases u <;> fin_cases v <;> decide

/-- `diasCounterexampleGraph` has no isolated vertices. -/
theorem diasCounterexampleGraph_hasNoIsolates : HasNoIsolates diasCounterexampleGraph := by
  rw [hasNoIsolates_iff]
  intro v
  fin_cases v
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩

/-- `{1, 3} × {5}` is a genuine maximal induced biclique of `diasCounterexampleGraph`
(`fig:diascounterexample`). -/
theorem diasCounterexampleGraph_target_isMIB :
    IsMaximalInducedBiclique diasCounterexampleGraph {1, 3} {5} := by
  rw [isMaximalInducedBiclique_iff]
  decide

/-- Helper splitting `diasExpand` closure into individual `diasOneSide` checks per vertex `j`. -/
private theorem diasExpand_mem_of_oneSide {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (useMod : Bool) (B : Finset (Fin n) × Finset (Fin n))
    (inv : Finset (Sym2 (Finset (Fin n))))
    (h : ∀ j : Fin n, j ∉ B.1 ∪ B.2 →
      (∀ c ∈ (diasOneSide G useMod B.1 B.2 j).ret, s(c.1, c.2) ∈ inv) ∧
      (∀ c ∈ (diasOneSide G useMod B.2 B.1 j).ret, s(c.1, c.2) ∈ inv)) :
    ∀ c ∈ (diasExpand G useMod B).ret, s(c.1, c.2) ∈ inv := by
  have hloop : ∀ js : List (Fin n), (∀ j ∈ js, j ∉ B.1 ∪ B.2) →
      ∀ c ∈ (diasExpand.loopJ G useMod B js).ret, s(c.1, c.2) ∈ inv := by
    intro js
    induction js with
    | nil => intro _ c hc; exact absurd hc List.not_mem_nil
    | cons j js ih =>
      intro hjs c hc
      rw [diasExpand_loopJ_ret_cons] at hc
      simp only [List.mem_append] at hc
      have hj := hjs j List.mem_cons_self
      rcases hc with (h1 | h2) | h3
      · exact (h j hj).1 c h1
      · exact (h j hj).2 c h2
      · exact ih (fun x hx ↦ hjs x (List.mem_cons_of_mem j hx)) c h3
  exact hloop _ (fun j hj ↦ of_decide_eq_true (List.mem_filter.mp hj).2)

private def diasInv : Finset (Sym2 (Finset (Fin 6))) :=
  {s({0, 1, 4}, {2}), s({0, 5}, {2}), s({1, 4}, {5}), s({2, 3}, {4}), s({2, 3}, {5})}

private def inDiasInv (p : Finset (Fin 6) × Finset (Fin 6)) : Bool :=
  let a := p.1
  let b := p.2
  (a == {0, 1, 4} && b == {2}) || (a == {2} && b == {0, 1, 4}) ||
  (a == {0, 5} && b == {2}) || (a == {2} && b == {0, 5}) ||
  (a == {1, 4} && b == {5}) || (a == {5} && b == {1, 4}) ||
  (a == {2, 3} && b == {4}) || (a == {4} && b == {2, 3}) ||
  (a == {2, 3} && b == {5}) || (a == {5} && b == {2, 3})

private lemma mem_diasInv_of_inDiasInv {p : Finset (Fin 6) × Finset (Fin 6)}
    (h : inDiasInv p = true) : s(p.1, p.2) ∈ diasInv := by
  simp only [inDiasInv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
      ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
    rw [h1, h2] <;> decide

private lemma all_inDiasInv_imp {l : List (Finset (Fin 6) × Finset (Fin 6))}
    (h : l.all inDiasInv = true) : ∀ c ∈ l, s(c.1, c.2) ∈ diasInv :=
  fun c hc ↦ mem_diasInv_of_inDiasInv (List.all_eq_true.mp h c hc)

/-- Original `Dias` (Algorithm 1) fails to output the MIB `{1, 3} × {5}` on
`diasCounterexampleGraph` (`fig:diascounterexample`, `main.tex:357-359`). -/
theorem dias_misses_counterexample :
    ∀ C ∈ (dias diasCounterexampleGraph).ret, s(C.1, C.2) ≠ s({1, 3}, {5}) := by
  have hnotIn : s(({1, 3} : Finset (Fin 6)), {5}) ∉ diasInv := by decide
  have hclosed1 : ∀ c ∈ (diasExpand diasCounterexampleGraph false ({0, 1, 4}, {2})).ret,
      s(c.1, c.2) ∈ diasInv :=
    diasExpand_mem_of_oneSide _ false _ diasInv fun j hj ↦ by
      fin_cases j <;> simp at hj <;>
        exact ⟨all_inDiasInv_imp (by decide), all_inDiasInv_imp (by decide)⟩
  have hclosed2 : ∀ c ∈ (diasExpand diasCounterexampleGraph false ({0, 5}, {2})).ret,
      s(c.1, c.2) ∈ diasInv :=
    diasExpand_mem_of_oneSide _ false _ diasInv fun j hj ↦ by
      fin_cases j <;> simp at hj <;>
        exact ⟨all_inDiasInv_imp (by decide), all_inDiasInv_imp (by decide)⟩
  have hclosed3 : ∀ c ∈ (diasExpand diasCounterexampleGraph false ({1, 4}, {5})).ret,
      s(c.1, c.2) ∈ diasInv :=
    diasExpand_mem_of_oneSide _ false _ diasInv fun j hj ↦ by
      fin_cases j <;> simp at hj <;>
        exact ⟨all_inDiasInv_imp (by decide), all_inDiasInv_imp (by decide)⟩
  have hclosed4 : ∀ c ∈ (diasExpand diasCounterexampleGraph false ({2, 3}, {4})).ret,
      s(c.1, c.2) ∈ diasInv :=
    diasExpand_mem_of_oneSide _ false _ diasInv fun j hj ↦ by
      fin_cases j <;> simp at hj <;>
        exact ⟨all_inDiasInv_imp (by decide), all_inDiasInv_imp (by decide)⟩
  have hclosed5 : ∀ c ∈ (diasExpand diasCounterexampleGraph false ({2, 3}, {5})).ret,
      s(c.1, c.2) ∈ diasInv :=
    diasExpand_mem_of_oneSide _ false _ diasInv fun j hj ↦ by
      fin_cases j <;> simp at hj <;>
        exact ⟨all_inDiasInv_imp (by decide), all_inDiasInv_imp (by decide)⟩
  have hb0 : (leastBicliqueOfGraph diasCounterexampleGraph).ret = some ({0, 1, 4}, {2}) := by
    decide
  have hclosed : ∀ B : Finset (Fin 6) × Finset (Fin 6),
      s(B.1, B.2) ∈ diasInv → IsMaximalInducedBiclique diasCounterexampleGraph B.1 B.2 →
      ∀ c ∈ (diasExpand diasCounterexampleGraph false B).ret, s(c.1, c.2) ∈ diasInv := by
    rintro ⟨X, Y⟩ hB _ c hc
    simp only [diasInv, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hB
    rcases hB with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hclosed1 c hc
    · rw [mem_diasExpand_swap] at hc; exact hclosed1 c hc
    · exact hclosed2 c hc
    · rw [mem_diasExpand_swap] at hc; exact hclosed2 c hc
    · exact hclosed3 c hc
    · rw [mem_diasExpand_swap] at hc; exact hclosed3 c hc
    · exact hclosed4 c hc
    · rw [mem_diasExpand_swap] at hc; exact hclosed4 c hc
    · exact hclosed5 c hc
    · rw [mem_diasExpand_swap] at hc; exact hclosed5 c hc
  intro C hC heq
  have hCin : s(C.1, C.2) ∈ diasInv :=
    dias_mem_of_closed diasCounterexampleGraph diasInv
      (fun B0 hB0 ↦ by
        rw [hb0] at hB0
        have := Option.some.inj hB0
        subst this
        decide)
      hclosed C hC
  exact hnotIn (heq ▸ hCin)

/-- `LexMIB` succeeds on `diasCounterexampleGraph` and outputs `{1, 3} × {5}`. -/
theorem lexMIB_finds_counterexample :
    ∃ C ∈ (lexMIB diasCounterexampleGraph).ret, s(C.1, C.2) = s({1, 3}, {5}) :=
  lexMIB_complete diasCounterexampleGraph diasCounterexampleGraph_target_isMIB

end Papers.arxiv_1810_11421
