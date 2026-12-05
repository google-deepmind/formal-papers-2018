module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02160.CutsetTDD

/-!
# Counterexamples for Frontier Indexing and Literal Algorithm 1 (`arXiv:1804.02160`)

This module formalizes concrete counterexamples documenting two mathematical discrepancies in
`arXiv:1804.02160` (`main.tex`):

1. **Frontier indexing typo (`main.tex:218` vs. `219–220`)**:
   Line 218 defines $F_i = (\bigcup_{j=1}^{i-1} e_j) \cap (\bigcup_{k=i}^{m} e_k)$, which yields
   $F_m \neq \emptyset$ on the 3-vertex path $P_3$ (`literal_frontier_end_nonempty_P3`),
   contradicting line 219 ($F_0 = F_m = \emptyset$) and all later frontier references.
2. **Literal Algorithm 1 (`MakeNewNode`, `main.tex:800-858`)**:
   Executing lines 810–856 verbatim fails in three independent ways:
   - `literal_makeNewNode_false_positive_K2`: on $K_2$ with sign `-`, accepts `{-e_0}` under
     both endpoint orderings `(0, 1)` and `(1, 0)`, violating Observation 2 Condition 2.
   - `literal_makeNewNode_false_positive_P4`: on $P_4$ with signs `(+, -, -)` and endpoint
     order `(2, 3)` at edge `e_2 = {2, 3}`, clears `2` before `3` reserves `2`, falsely accepting
     `{+e_0, -e_1, -e_2}` in violation of Observation 2 Condition 2.
   - `literal_makeNewNode_leaks_outside_frontier`: on $P_4 \sqcup K_2$, the same step at `e_2`
     leaves `reserved[2] = true` in a non-terminal state at level 3 even though `2 ∉ F_3 = ∅`,
     breaking the frontier state invariant.

In each case, the repaired definitions `frontier` (`Defs.lean`) and `cutsetTDD` (`CutsetTDD.lean`)
behave soundly. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

/-! ### Helper Lemmas on `cutsetReserve` -/

private theorem cutsetReserve_empty {V : Type*} [DecidableEq V] (st : CutsetState V) :
    cutsetReserve st ∅ = some st := by
  rw [cutsetReserve_eq_some_iff]
  refine ⟨fun _ hx ↦ absurd hx (Finset.notMem_empty _), rfl, ?_⟩
  funext v
  simp

private theorem cutsetReserve_singleton_of_not_zero {V : Type*} [DecidableEq V]
    {st : CutsetState V} {x : V} (hz : EdgeSign.zero ∉ st.colors x) :
    cutsetReserve st {x} = some
      { colors := st.colors
        reserved := fun v ↦
          if v = x ∧ EdgeSign.pos ∉ st.colors v then true else st.reserved v } := by
  rw [cutsetReserve_eq_some_iff]
  refine ⟨?_, rfl, ?_⟩
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact hz
  · funext v
    simp

/-! ### 1. Frontier Indexing Typo (`main.tex:218`) -/

section FrontierTypo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- Literal 1-indexed frontier formula from `main.tex:218`:
`F_i^{\mathrm{lit}} = (⋃_{j=1}^{i-1} e_j) ∩ (⋃_{k=i}^{m} e_k)` for `1 ≤ i ≤ m` (with `F_0 = ∅`). -/
def frontierLiteral (edgeOrder : Fin m ≃ G.edgeSet) (i : ℕ) : Finset V :=
  if i = 0 then ∅
  else edgeDom (edgesBefore edgeOrder (i - 1)) ∩ edgeDom (edgesFrom edgeOrder (i - 1))

end FrontierTypo

/-- The 3-vertex path graph `P_3` with edges `{0, 1}` and `{1, 2}`. -/
def p3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}

private theorem p3_mem_edgeSet_iff (e : Sym2 (Fin 3)) :
    e ∈ p3Graph.edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) := by
  simp only [p3Graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h; exact h.1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr rfl, by simp [Sym2.diagSet]⟩

/-- Edge enumeration `e_0 = {0, 1}`, `e_1 = {1, 2}` of `P_3`. -/
def p3EdgeOrder : Fin 2 ≃ p3Graph.edgeSet where
  toFun
    | ⟨0, _⟩ => ⟨s(0, 1), (p3_mem_edgeSet_iff _).mpr (Or.inl rfl)⟩
    | ⟨1, _⟩ => ⟨s(1, 2), (p3_mem_edgeSet_iff _).mpr (Or.inr rfl)⟩
  invFun e :=
    if e.1 = s(0, 1) then (0 : Fin 2) else 1
  left_inv := by
    intro i
    fin_cases i <;> dsimp only
    · rfl
    · have hne : s((1 : Fin 3), 2) ≠ s(0, 1) := by decide
      simp [hne]
  right_inv := by
    rintro ⟨e, he⟩
    rcases (p3_mem_edgeSet_iff e).mp he with rfl | rfl
    · rfl
    · apply Subtype.ext
      have hne : s((1 : Fin 3), 2) ≠ s(0, 1) := by decide
      dsimp only; simp [hne]

/-- **Counterexample to `main.tex:218–219`**: on `P_3` (`m = 2`), the literal formula at
`main.tex:218` gives `F_2^{\mathrm{lit}} = {1} ≠ ∅`, contradicting `F_m = ∅` at `main.tex:219`
(while the repaired definition gives `frontier p3EdgeOrder 2 = ∅`). -/
theorem literal_frontier_end_nonempty_P3 :
    frontierLiteral p3EdgeOrder 2 = {(1 : Fin 3)} ∧
    frontierLiteral p3EdgeOrder 2 ≠ ∅ ∧
    frontier p3EdgeOrder 2 = ∅ := by
  have heq : frontierLiteral p3EdgeOrder 2 = {(1 : Fin 3)} := by
    ext v
    simp only [frontierLiteral, OfNat.ofNat_ne_zero, ↓reduceIte, Finset.mem_inter, mem_edgeDom,
      mem_edgesBefore_iff, mem_edgesFrom_iff, Finset.mem_singleton]
    have h0 : edgeAt p3EdgeOrder 0 = s(0, 1) := by rw [edgeAt_eq_val]; rfl
    have h1 : edgeAt p3EdgeOrder 1 = s(1, 2) := by rw [edgeAt_eq_val]; rfl
    constructor
    · rintro ⟨⟨e₁, ⟨i, hi, rfl⟩, hv₁⟩, ⟨e₂, ⟨j, hj, rfl⟩, hv₂⟩⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      have hj1 : j = 1 := Fin.ext (by omega)
      subst hi0; subst hj1
      rw [h0] at hv₁; rw [h1] at hv₂
      fin_cases v <;> simp_all
    · rintro rfl
      exact ⟨⟨s(0, 1), ⟨0, by omega, h0⟩, by decide⟩, ⟨s(1, 2), ⟨1, by omega, h1⟩, by decide⟩⟩
  refine ⟨heq, ?_, frontier_end p3EdgeOrder⟩
  rw [heq]
  exact Finset.singleton_ne_empty _

/-! ### 2. Literal Algorithm 1 (`main.tex:800-858`) and Counterexamples -/

section LiteralAlg1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}

/-- Single iteration of the first `foreach x ∈ {u, v}` loop in literal Algorithm 1
(`main.tex:810-832`), given endpoint `x` and opposite endpoint `y` of edge `e_i`. -/
def literalPhase1Step (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (x y : V) (s : EdgeSign) (st : CutsetState V) : Option (CutsetState V) :=
  if EdgeSign.zero ∈ st.colors x ∧ s = .pos then none
  else if EdgeSign.pos ∈ st.colors x ∧ s = .zero then none
  else
    let st₁ : Option (CutsetState V) :=
      if st.colors x = {.neg} ∧ s = .zero then
        cutsetReserve st (edgeNeighbors (edgesBefore edgeOrder i.1) x ∩
          (frontier edgeOrder i.1 ∪ frontier edgeOrder (i.1 + 1)))
      else some st
    st₁.bind fun st₁ ↦
      let st₂ : Option (CutsetState V) :=
        if EdgeSign.zero ∈ st₁.colors x ∧ s = .neg then
          cutsetReserve st₁ {y}
        else some st₁
      st₂.bind fun st₂ ↦
        if st₂.reserved x = true ∧ s = .zero then none
        else
          let res' :=
            if st₂.reserved x = true ∧ s = .pos then Function.update st₂.reserved x false
            else st₂.reserved
          let col' := Function.update st₂.colors x (insert s (st₂.colors x))
          some ⟨col', res'⟩

/-- Single iteration of the second `foreach x ∈ {u, v}` loop in literal Algorithm 1
(`main.tex:834-850`). -/
def literalPhase2Step (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (x : V) (st : CutsetState V) : Option (CutsetState V) :=
  if x ∉ frontier edgeOrder (i.1 + 1) then
    if st.reserved x = true ∧ EdgeSign.pos ∉ st.colors x then none
    else
      let st₁ : Option (CutsetState V) :=
        if st.colors x = {.neg} then
          cutsetReserve st (edgeNeighbors (edgesBefore edgeOrder (i.1 + 1)) x ∩
            (frontier edgeOrder i.1 ∪ frontier edgeOrder (i.1 + 1)))
        else some st
      st₁.bind fun st₁ ↦
        some ⟨Function.update st₁.colors x ∅, Function.update st₁.reserved x false⟩
  else some st

/-- Literal Algorithm 1 (`MakeNewNode`, `main.tex:800-858`) executing both `foreach x ∈ {u, v}`
loops in explicit endpoint order `(u, v)`. -/
def makeNewNodeLiteral (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m)
    (u v : V) (st : CutsetState V) (s : EdgeSign) : Option (CutsetState V) :=
  (literalPhase1Step edgeOrder i u v s st).bind fun st₁ ↦
  (literalPhase1Step edgeOrder i v u s st₁).bind fun st₂ ↦
  (literalPhase2Step edgeOrder i u st₂).bind fun st₃ ↦
  literalPhase2Step edgeOrder i v st₃

end LiteralAlg1

/-! #### Counterexample 2a: `K_2` with `{-e_0}` (False Positive Under Both Endpoint Orders) -/

/-- The single-edge graph `K_2` on `Fin 2`. -/
def k2Graph : SimpleGraph (Fin 2) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 2), 1)}

private theorem k2_mem_edgeSet_iff (e : Sym2 (Fin 2)) :
    e ∈ k2Graph.edgeSet ↔ e = s(0, 1) := by
  simp only [k2Graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro h; exact h.1
  · rintro rfl; exact ⟨rfl, by simp [Sym2.diagSet]⟩

/-- Edge enumeration `e_0 = {0, 1}` of `K_2`. -/
def k2EdgeOrder : Fin 1 ≃ k2Graph.edgeSet where
  toFun _ := ⟨s(0, 1), (k2_mem_edgeSet_iff _).mpr rfl⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv := by
    rintro ⟨e, he⟩
    rcases (k2_mem_edgeSet_iff e).mp he with rfl
    rfl

/-- **Counterexample 2a to literal Algorithm 1 (`main.tex:800-858`)**: on `K_2` with `e_0 = {0, 1}`
and sign `-`, literal Algorithm 1 accepts `{-e_0}` under *both* endpoint orderings `(0, 1)` and
`(1, 0)` because `F_0 ∪ F_1 = ∅`, even though `{-e_0}` violates Observation 2 Condition 2 (and is
rejected by `cutsetTDD`). -/
theorem literal_makeNewNode_false_positive_K2 :
    let X : SignedSet (Fin 1) := SignedSet.ofFun fun _ ↦ .neg
    (makeNewNodeLiteral k2EdgeOrder 0 0 1 cutsetInitState .neg).isSome = true ∧
    (makeNewNodeLiteral k2EdgeOrder 0 1 0 cutsetInitState .neg).isSome = true ∧
    ¬ SatisfiesObs2 k2Graph (signedEdgeSetOf k2EdgeOrder X) ∧
    X ∉ (cutsetTDD k2EdgeOrder).family := by
  dsimp only
  have hF0 : frontier k2EdgeOrder 0 = ∅ := frontier_zero k2EdgeOrder
  have hF1 : frontier k2EdgeOrder 1 = ∅ := frontier_end k2EdgeOrder
  have hinit_eq : (cutsetInitState (V := Fin 2)) = ⟨fun _ ↦ ∅, fun _ ↦ false⟩ := by
    apply CutsetState.ext <;> funext v <;> simp
  have hlit : ∀ u v : Fin 2, u ≠ v →
      (makeNewNodeLiteral k2EdgeOrder 0 u v cutsetInitState .neg).isSome = true := by
    intro u v huv
    rw [hinit_eq]
    have hst1 : literalPhase1Step k2EdgeOrder 0 u v .neg ⟨fun _ ↦ ∅, fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ ↦ ∅) u {.neg}, fun _ ↦ false⟩ := by
      simp [literalPhase1Step]
    have hst2 : literalPhase1Step k2EdgeOrder 0 v u .neg
        ⟨Function.update (fun _ ↦ ∅) u {.neg}, fun _ ↦ false⟩ =
        some ⟨Function.update (Function.update (fun _ ↦ ∅) u {.neg}) v {.neg}, fun _ ↦ false⟩ := by
      simp [literalPhase1Step, Function.update_of_ne huv.symm]
    have hst3 : literalPhase2Step k2EdgeOrder 0 u
        ⟨Function.update (Function.update (fun _ ↦ ∅) u {.neg}) v {.neg}, fun _ ↦ false⟩ =
        some ⟨Function.update (Function.update (Function.update (fun _ ↦ ∅) u {.neg}) v {.neg}) u ∅,
          fun _ ↦ false⟩ := by
      simp only [literalPhase2Step, Fin.val_zero, Nat.zero_add, hF0, hF1, Finset.notMem_empty,
        not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_and, Finset.union_empty,
        Finset.inter_empty, cutsetReserve_empty, ite_self, Option.bind_some, Option.some.injEq]
      apply CutsetState.ext
      · rfl
      · funext w; by_cases hw : w = u <;> simp [hw]
    have hst4 : (literalPhase2Step k2EdgeOrder 0 v
        ⟨Function.update (Function.update (Function.update (fun _ ↦ ∅) u {.neg}) v {.neg}) u ∅,
          fun _ ↦ false⟩).isSome = true := by
      simp [literalPhase2Step, hF0, cutsetReserve_empty]
    simp [makeNewNodeLiteral, hst1, hst2, hst3, hst4]
  have hnot_obs2 : ¬ SatisfiesObs2 k2Graph
      (signedEdgeSetOf k2EdgeOrder (SignedSet.ofFun fun _ ↦ .neg)) := by
    intro hobs
    rcases (satisfiesObs2_iff.mp hobs).2.2.2 (edgeAt k2EdgeOrder 0) (by
      rw [neg_signedEdgeSetOf, edgeAt_mem_edgeSetOf_iff]
      simp) with ⟨v, _, e', he', _⟩
    rw [pos_signedEdgeSetOf, mem_edgeSetOf_iff] at he'
    rcases he' with ⟨j, hj, _⟩
    simp at hj
  refine ⟨hlit 0 1 (by decide), hlit 1 0 (by decide), hnot_obs2, ?_⟩
  rw [cutsetTDD_mem_family_iff]
  exact hnot_obs2

/-! #### Counterexample 2b: `P_4` with `{+e_0, -e_1, -e_2}` (Order-Dependent False Positive) -/

/-- The 4-vertex path graph `P_4` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`. -/
def p4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s(1, 2), s(2, 3)}

private theorem p4_mem_edgeSet_iff (e : Sym2 (Fin 4)) :
    e ∈ p4Graph.edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  simp only [p4Graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h; exact h.1
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inl rfl), by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inr rfl), by simp [Sym2.diagSet]⟩

/-- Edge enumeration `e_0 = {0, 1}`, `e_1 = {1, 2}`, `e_2 = {2, 3}` of `P_4`. -/
def p4EdgeOrder : Fin 3 ≃ p4Graph.edgeSet where
  toFun
    | ⟨0, _⟩ => ⟨s(0, 1), (p4_mem_edgeSet_iff _).mpr (Or.inl rfl)⟩
    | ⟨1, _⟩ => ⟨s(1, 2), (p4_mem_edgeSet_iff _).mpr (Or.inr (Or.inl rfl))⟩
    | ⟨2, _⟩ => ⟨s(2, 3), (p4_mem_edgeSet_iff _).mpr (Or.inr (Or.inr rfl))⟩
  invFun e :=
    if e.1 = s(0, 1) then (0 : Fin 3)
    else if e.1 = s(1, 2) then 1
    else 2
  left_inv := by
    intro i; fin_cases i <;> dsimp only
    · rfl
    · have h : s((1 : Fin 4), 2) ≠ s(0, 1) := by decide
      simp [h]
    · have h1 : s((2 : Fin 4), 3) ≠ s(0, 1) := by decide
      have h2 : s((2 : Fin 4), 3) ≠ s(1, 2) := by decide
      simp [h1, h2]
  right_inv := by
    rintro ⟨e, he⟩
    rcases (p4_mem_edgeSet_iff e).mp he with rfl | rfl | rfl
    · rfl
    · apply Subtype.ext
      have h : s((1 : Fin 4), 2) ≠ s(0, 1) := by decide
      dsimp only; simp [h]
    · apply Subtype.ext
      have h1 : s((2 : Fin 4), 3) ≠ s(0, 1) := by decide
      have h2 : s((2 : Fin 4), 3) ≠ s(1, 2) := by decide
      dsimp only; simp [h1, h2]

/-- **Counterexample 2b to literal Algorithm 1 (`main.tex:800-858`)**: on `P_4` with signs
`(+, -, -)` and endpoint order `(0, 1), (1, 2), (2, 3)`, literal Algorithm 1 clears vertex `2`
before vertex `3` reserves it and returns `some _` (accepting `{+e_0, -e_1, -e_2}`), even though
`{+e_0, -e_1, -e_2}` violates Observation 2 Condition 2 (and is rejected by `cutsetTDD`). -/
theorem literal_makeNewNode_false_positive_P4 :
    let run :=
      (makeNewNodeLiteral p4EdgeOrder 0 0 1 cutsetInitState .pos).bind fun st₁ ↦
      (makeNewNodeLiteral p4EdgeOrder 1 1 2 st₁ .neg).bind fun st₂ ↦
      makeNewNodeLiteral p4EdgeOrder 2 2 3 st₂ .neg
    let X : SignedSet (Fin 3) := SignedSet.ofFun ![.pos, .neg, .neg]
    run.isSome = true ∧
    ¬ SatisfiesObs2 p4Graph (signedEdgeSetOf p4EdgeOrder X) ∧
    X ∉ (cutsetTDD p4EdgeOrder).family := by
  dsimp only
  have h0 : edgeAt p4EdgeOrder 0 = s(0, 1) := by rw [edgeAt_eq_val]; rfl
  have h1 : edgeAt p4EdgeOrder 1 = s(1, 2) := by rw [edgeAt_eq_val]; rfl
  have h2 : edgeAt p4EdgeOrder 2 = s(2, 3) := by rw [edgeAt_eq_val]; rfl
  have hF1 : frontier p4EdgeOrder 1 = {(1 : Fin 4)} := by
    ext v
    simp only [mem_frontier_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, hvi⟩, ⟨j, hj, hvj⟩⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; rw [h0] at hvi
      fin_cases j <;> dsimp only at hj hvj
      · omega
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h1] at hvj; fin_cases v <;> simp_all
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h2] at hvj; fin_cases v <;> simp_all
    · rintro rfl
      exact ⟨⟨0, by omega, by rw [h0]; decide⟩, ⟨1, by omega, by rw [h1]; decide⟩⟩
  have hF2 : frontier p4EdgeOrder 2 = {(2 : Fin 4)} := by
    ext v
    simp only [mem_frontier_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, hvi⟩, ⟨j, hj, hvj⟩⟩
      have hj2 : j = 2 := Fin.ext (by omega)
      subst hj2; rw [h2] at hvj
      fin_cases i <;> dsimp only at hi hvi
      · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h0] at hvi; fin_cases v <;> simp_all
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h1] at hvi; fin_cases v <;> simp_all
      · omega
    · rintro rfl
      exact ⟨⟨1, by omega, by rw [h1]; decide⟩, ⟨2, by omega, by rw [h2]; decide⟩⟩
  have hF3 : frontier p4EdgeOrder 3 = ∅ := frontier_end p4EdgeOrder
  have hinit_eq : (cutsetInitState (V := Fin 4)) = ⟨fun _ ↦ ∅, fun _ ↦ false⟩ := by
    apply CutsetState.ext <;> funext v <;> simp
  have hst1 : makeNewNodeLiteral p4EdgeOrder 0 0 1 cutsetInitState .pos =
      some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.pos}, fun _ ↦ false⟩ := by
    rw [hinit_eq]
    have hp1a : literalPhase1Step p4EdgeOrder 0 0 1 .pos ⟨fun _ ↦ ∅, fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 0 {.pos}, fun _ ↦ false⟩ := by
      simp [literalPhase1Step]
    have hp1b : literalPhase1Step p4EdgeOrder 0 1 0 .pos
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 0 {.pos}, fun _ ↦ false⟩ =
        some ⟨Function.update (Function.update (fun _ : Fin 4 ↦ ∅) 0 {.pos}) 1 {.pos},
          fun _ ↦ false⟩ := by
      simp [literalPhase1Step]
    have hp2a : literalPhase2Step p4EdgeOrder 0 0
        ⟨Function.update (Function.update (fun _ : Fin 4 ↦ ∅) 0 {.pos}) 1 {.pos},
          fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.pos}, fun _ ↦ false⟩ := by
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      have hcol : ({EdgeSign.pos} : Finset EdgeSign) ≠ {.neg} := by decide
      simp only [literalPhase2Step, Fin.val_zero, Nat.zero_add, hF1, Finset.mem_singleton, h01,
        not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_and, Function.update_of_ne h01,
        Function.update_self, hcol, Option.bind_some, Option.some.injEq]
      apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
    have hp2b : literalPhase2Step p4EdgeOrder 0 1
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.pos}, fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.pos}, fun _ ↦ false⟩ := by
      simp [literalPhase2Step, hF1]
    simp [makeNewNodeLiteral, hp1a, hp1b, hp2a, hp2b]
  have hst2 : makeNewNodeLiteral p4EdgeOrder 1 1 2
      ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.pos}, fun _ ↦ false⟩ .neg =
      some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ := by
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    have hnz : EdgeSign.zero ∉ ({EdgeSign.pos} : Finset EdgeSign) := by decide
    have hp1a : literalPhase1Step p4EdgeOrder 1 1 2 .neg
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.pos}, fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.neg, .pos}, fun _ ↦ false⟩ := by
      simp only [literalPhase1Step, Function.update_self, hnz, false_and, ↓reduceIte,
        show EdgeSign.neg ≠ .pos by decide, show EdgeSign.neg ≠ .zero by decide, and_false,
        Option.bind_some, Option.some.injEq]
      apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
    have hp1b : literalPhase1Step p4EdgeOrder 1 2 1 .neg
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 1 {.neg, .pos}, fun _ ↦ false⟩ =
        some ⟨Function.update (Function.update (fun _ : Fin 4 ↦ ∅) 1 {.neg, .pos}) 2 {.neg},
          fun _ ↦ false⟩ := by
      simp [literalPhase1Step]
    have hp2a : literalPhase2Step p4EdgeOrder 1 1
        ⟨Function.update (Function.update (fun _ : Fin 4 ↦ ∅) 1 {.neg, .pos}) 2 {.neg},
          fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ := by
      have hnp : ({EdgeSign.neg, EdgeSign.pos} : Finset EdgeSign) ≠ {.neg} := by decide
      simp only [literalPhase2Step, Fin.val_one, Nat.reduceAdd, hF2, Finset.mem_singleton, h12,
        not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_and, Function.update_of_ne h12,
        Function.update_self, hnp, Option.bind_some, Option.some.injEq]
      apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
    have hp2b : literalPhase2Step p4EdgeOrder 1 2
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ := by
      simp [literalPhase2Step, hF2]
    simp [makeNewNodeLiteral, hp1a, hp1b, hp2a, hp2b]
  have hst3 : (makeNewNodeLiteral p4EdgeOrder 2 2 3
      ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ .neg).isSome = true := by
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    have hnz : EdgeSign.zero ∉ ({EdgeSign.neg} : Finset EdgeSign) := by decide
    have hins : insert EdgeSign.neg ({EdgeSign.neg} : Finset EdgeSign) = {.neg} := by decide
    have hN2 : edgeNeighbors (edgesBefore p4EdgeOrder 3) (2 : Fin 4) ∩ ({2} ∪ ∅) = ∅ := by
      ext w; simp [mem_edgeNeighbors]
    have hN3 : edgeNeighbors (edgesBefore p4EdgeOrder 3) (3 : Fin 4) ∩ {2} = {2} := by
      ext w
      simp only [Finset.mem_inter, mem_edgeNeighbors, mem_edgesBefore_iff, Finset.mem_singleton]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨⟨by decide, ⟨2, by omega, by rw [h2]; exact Sym2.eq_swap⟩⟩, rfl⟩
    have hp1a : literalPhase1Step p4EdgeOrder 2 2 3 .neg
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ := by
      simp only [literalPhase1Step, Function.update_self, hnz, false_and, ↓reduceIte,
        show EdgeSign.neg ≠ .pos by decide, show EdgeSign.neg ≠ .zero by decide, and_false,
        Option.bind_some, hins, Option.some.injEq]
      apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
    have hp1b : literalPhase1Step p4EdgeOrder 2 3 2 .neg
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ =
        some ⟨Function.update (Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}) 3 {.neg},
          fun _ ↦ false⟩ := by
      simp [literalPhase1Step]
    have hp2a : literalPhase2Step p4EdgeOrder 2 2
        ⟨Function.update (Function.update (fun _ : Fin 4 ↦ ∅) 2 {.neg}) 3 {.neg},
          fun _ ↦ false⟩ =
        some ⟨Function.update (fun _ : Fin 4 ↦ ∅) 3 {.neg}, fun _ ↦ false⟩ := by
      simp only [literalPhase2Step, Fin.val_two, Nat.reduceAdd, hF2, hF3, Finset.notMem_empty,
        not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_and, Function.update_of_ne h23,
        Function.update_self, hN2, cutsetReserve_empty, Option.bind_some, Option.some.injEq]
      apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
    have hp2b : (literalPhase2Step p4EdgeOrder 2 3
        ⟨Function.update (fun _ : Fin 4 ↦ ∅) 3 {.neg}, fun _ ↦ false⟩).isSome = true := by
      have hres2 := cutsetReserve_singleton_of_not_zero
        (st := ⟨Function.update (fun _ : Fin 4 ↦ ∅) 3 {.neg}, fun _ ↦ false⟩)
        (x := 2) (by simp)
      simp [literalPhase2Step, hF2, hN3, hres2]
    simp [makeNewNodeLiteral, hp1a, hp1b, hp2a, hp2b]
  have hnot_obs2 : ¬ SatisfiesObs2 p4Graph
      (signedEdgeSetOf p4EdgeOrder (SignedSet.ofFun ![.pos, .neg, .neg])) := by
    intro hobs
    have h2m : edgeAt p4EdgeOrder 2 ∈
        (signedEdgeSetOf p4EdgeOrder (SignedSet.ofFun ![.pos, .neg, .neg])).neg := by
      rw [neg_signedEdgeSetOf, edgeAt_mem_edgeSetOf_iff]
      simp
    rcases (satisfiesObs2_iff.mp hobs).2.2.2 _ h2m with ⟨v, hv2, e', he', hve'⟩
    rw [pos_signedEdgeSetOf, mem_edgeSetOf_iff] at he'
    rcases he' with ⟨j, hj, rfl⟩
    simp only [SignedSet.mem_pos_ofFun] at hj
    have hj0 : j = 0 := by
      fin_cases j <;> dsimp only at hj
      · rfl
      · simp at hj
      · simp at hj
    subst hj0
    rw [h2] at hv2; rw [h0] at hve'
    fin_cases v <;> simp_all
  refine ⟨?_, hnot_obs2, ?_⟩
  · simp [hst1, hst2, hst3]
  · rw [cutsetTDD_mem_family_iff]
    exact hnot_obs2

/-! #### Counterexample 2c: `P_4 ⊔ K_2` (Non-Terminal State Leak Outside Frontier) -/

/-- The disjoint union `P_4 ⊔ K_2` on `Fin 6` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{4, 5}`. -/
def p4DisjointK2Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 6), 1), s(1, 2), s(2, 3), s(4, 5)}

private theorem p4k2_mem_edgeSet_iff (e : Sym2 (Fin 6)) :
    e ∈ p4DisjointK2Graph.edgeSet ↔
      e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(4, 5) := by
  simp only [p4DisjointK2Graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h; exact h.1
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inl rfl), by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Sym2.diagSet]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [Sym2.diagSet]⟩

/-- Edge enumeration `e_0 = {0, 1}`, `e_1 = {1, 2}`, `e_2 = {2, 3}`, `e_3 = {4, 5}` of
`P_4 ⊔ K_2`. -/
def p4DisjointK2EdgeOrder : Fin 4 ≃ p4DisjointK2Graph.edgeSet where
  toFun
    | ⟨0, _⟩ => ⟨s(0, 1), (p4k2_mem_edgeSet_iff _).mpr (Or.inl rfl)⟩
    | ⟨1, _⟩ => ⟨s(1, 2), (p4k2_mem_edgeSet_iff _).mpr (Or.inr (Or.inl rfl))⟩
    | ⟨2, _⟩ => ⟨s(2, 3), (p4k2_mem_edgeSet_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | ⟨3, _⟩ => ⟨s(4, 5), (p4k2_mem_edgeSet_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  invFun e :=
    if e.1 = s(0, 1) then (0 : Fin 4)
    else if e.1 = s(1, 2) then 1
    else if e.1 = s(2, 3) then 2
    else 3
  left_inv := by
    intro i; fin_cases i <;> dsimp only
    · rfl
    · have h : s((1 : Fin 6), 2) ≠ s(0, 1) := by decide
      simp [h]
    · have h1 : s((2 : Fin 6), 3) ≠ s(0, 1) := by decide
      have h2 : s((2 : Fin 6), 3) ≠ s(1, 2) := by decide
      simp [h1, h2]
    · have h1 : s((4 : Fin 6), 5) ≠ s(0, 1) := by decide
      have h2 : s((4 : Fin 6), 5) ≠ s(1, 2) := by decide
      have h3 : s((4 : Fin 6), 5) ≠ s(2, 3) := by decide
      simp [h1, h2, h3]
  right_inv := by
    rintro ⟨e, he⟩
    rcases (p4k2_mem_edgeSet_iff e).mp he with rfl | rfl | rfl | rfl
    · rfl
    · apply Subtype.ext
      have h : s((1 : Fin 6), 2) ≠ s(0, 1) := by decide
      dsimp only; simp [h]
    · apply Subtype.ext
      have h1 : s((2 : Fin 6), 3) ≠ s(0, 1) := by decide
      have h2 : s((2 : Fin 6), 3) ≠ s(1, 2) := by decide
      dsimp only; simp [h1, h2]
    · apply Subtype.ext
      have h1 : s((4 : Fin 6), 5) ≠ s(0, 1) := by decide
      have h2 : s((4 : Fin 6), 5) ≠ s(1, 2) := by decide
      have h3 : s((4 : Fin 6), 5) ≠ s(2, 3) := by decide
      dsimp only; simp [h1, h2, h3]

/-- **Counterexample 2c to literal Algorithm 1 (`main.tex:800-858`)**: on `P_4 ⊔ K_2`, processing
`e_2 = (2, 3)` with sign `-` from the valid level-2 state `(colors 2 = {-})` produces a
non-terminal level-3 state `st` with `st.reserved 2 = true` even though `2 ∉ F_3 = ∅`, leaking
state outside the frontier (whereas every reachable level-3 state of `cutsetTDD` has
`reserved 2 = false` by `cutsetTDD_state_outside_frontier`). -/
theorem literal_makeNewNode_leaks_outside_frontier :
    let st₂ : CutsetState (Fin 6) :=
      ⟨Function.update (fun _ ↦ ∅) 2 {.neg}, fun _ ↦ false⟩
    ∃ st₃ : CutsetState (Fin 6),
      makeNewNodeLiteral p4DisjointK2EdgeOrder 2 2 3 st₂ .neg = some st₃ ∧
      st₃.reserved 2 = true ∧
      (2 : Fin 6) ∉ frontier p4DisjointK2EdgeOrder 3 ∧
      ∀ st ∈ fbsLevelTDD (cutsetInitState (V := Fin 6))
        (makeNewNodeRepaired p4DisjointK2EdgeOrder) 3, st.reserved 2 = false := by
  dsimp only
  have h0 : edgeAt p4DisjointK2EdgeOrder 0 = s(0, 1) := by rw [edgeAt_eq_val]; rfl
  have h1 : edgeAt p4DisjointK2EdgeOrder 1 = s(1, 2) := by rw [edgeAt_eq_val]; rfl
  have h2 : edgeAt p4DisjointK2EdgeOrder 2 = s(2, 3) := by rw [edgeAt_eq_val]; rfl
  have h3 : edgeAt p4DisjointK2EdgeOrder 3 = s(4, 5) := by rw [edgeAt_eq_val]; rfl
  have hF2 : frontier p4DisjointK2EdgeOrder 2 = {(2 : Fin 6)} := by
    ext v
    simp only [mem_frontier_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, hvi⟩, ⟨j, hj, hvj⟩⟩
      fin_cases i <;> fin_cases j <;> dsimp only at hi hj hvi hvj <;> try omega
      · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h0] at hvi
        rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2] at hvj; fin_cases v <;> simp_all
      · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h0] at hvi
        rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h3] at hvj; fin_cases v <;> simp_all
      · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h1] at hvi
        rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2] at hvj; fin_cases v <;> simp_all
      · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h1] at hvi
        rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h3] at hvj; fin_cases v <;> simp_all
    · rintro rfl
      exact ⟨⟨1, by omega, by rw [h1]; decide⟩, ⟨2, by omega, by rw [h2]; decide⟩⟩
  have hF3 : frontier p4DisjointK2EdgeOrder 3 = ∅ := by
    ext v
    simp only [mem_frontier_iff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, hi, hvi⟩ ⟨j, hj, hvj⟩
    have hj3 : j = 3 := Fin.ext (by omega)
    subst hj3; rw [h3] at hvj
    fin_cases i <;> dsimp only at hi hvi <;> try omega
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h0] at hvi; fin_cases v <;> simp_all
    · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h1] at hvi; fin_cases v <;> simp_all
    · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2] at hvi; fin_cases v <;> simp_all
  have h23 : (2 : Fin 6) ≠ 3 := by decide
  have h32 : (3 : Fin 6) ≠ 2 := by decide
  have hnz : EdgeSign.zero ∉ ({EdgeSign.neg} : Finset EdgeSign) := by decide
  have hins : insert EdgeSign.neg ({EdgeSign.neg} : Finset EdgeSign) = {.neg} := by decide
  have hN2 : edgeNeighbors (edgesBefore p4DisjointK2EdgeOrder 3) (2 : Fin 6) ∩ ({2} ∪ ∅) = ∅ := by
    ext w; simp [mem_edgeNeighbors]
  have hN3 : edgeNeighbors (edgesBefore p4DisjointK2EdgeOrder 3) (3 : Fin 6) ∩ ({2} ∪ ∅) = {2} := by
    ext w
    simp only [Finset.union_empty, Finset.mem_inter, mem_edgeNeighbors, mem_edgesBefore_iff,
      Finset.mem_singleton]
    constructor
    · intro h; exact h.2
    · rintro rfl
      exact ⟨⟨by decide, ⟨2, by omega, by rw [h2]; exact Sym2.eq_swap⟩⟩, rfl⟩
  have hp1a : literalPhase1Step p4DisjointK2EdgeOrder 2 2 3 .neg
      ⟨Function.update (fun _ : Fin 6 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ =
      some ⟨Function.update (fun _ : Fin 6 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ := by
    simp only [literalPhase1Step, Function.update_self, hnz, false_and, ↓reduceIte,
      show EdgeSign.neg ≠ .pos by decide, show EdgeSign.neg ≠ .zero by decide, and_false,
      Option.bind_some, hins, Option.some.injEq]
    apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
  have hp1b : literalPhase1Step p4DisjointK2EdgeOrder 2 3 2 .neg
      ⟨Function.update (fun _ : Fin 6 ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ =
      some ⟨Function.update (Function.update (fun _ : Fin 6 ↦ ∅) 2 {.neg}) 3 {.neg},
        fun _ ↦ false⟩ := by
    simp [literalPhase1Step]
  have hp2a : literalPhase2Step p4DisjointK2EdgeOrder 2 2
      ⟨Function.update (Function.update (fun _ : Fin 6 ↦ ∅) 2 {.neg}) 3 {.neg},
        fun _ ↦ false⟩ =
      some ⟨Function.update (fun _ : Fin 6 ↦ ∅) 3 {.neg}, fun _ ↦ false⟩ := by
    simp only [literalPhase2Step, Fin.val_two, Nat.reduceAdd, hF2, hF3, Finset.notMem_empty,
      not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_and, Function.update_of_ne h23,
      Function.update_self, hN2, cutsetReserve_empty, Option.bind_some, Option.some.injEq]
    apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
  have hp2b : literalPhase2Step p4DisjointK2EdgeOrder 2 3
      ⟨Function.update (fun _ : Fin 6 ↦ ∅) 3 {.neg}, fun _ ↦ false⟩ =
      some ⟨fun _ ↦ ∅, Function.update (fun _ ↦ false) 2 true⟩ := by
    have hres2 := cutsetReserve_singleton_of_not_zero
      (st := ⟨Function.update (fun _ : Fin 6 ↦ ∅) 3 {.neg}, fun _ ↦ false⟩)
      (x := 2) (by simp)
    simp only [literalPhase2Step, Fin.val_two, Nat.reduceAdd, hF2, hF3, Finset.notMem_empty,
      not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_and, Function.update_self, hN3,
      hres2, Option.bind_some, Option.some.injEq]
    apply CutsetState.ext <;> funext v <;> fin_cases v <;> decide
  have hlit_eq : makeNewNodeLiteral p4DisjointK2EdgeOrder 2 2 3
      ⟨Function.update (fun _ ↦ ∅) 2 {.neg}, fun _ ↦ false⟩ .neg =
      some ⟨fun _ ↦ ∅, Function.update (fun _ ↦ false) 2 true⟩ := by
    simp [makeNewNodeLiteral, hp1a, hp1b, hp2a, hp2b]
  have h2nf : (2 : Fin 6) ∉ frontier p4DisjointK2EdgeOrder 3 := by
    rw [hF3]; exact Finset.notMem_empty _
  exact ⟨⟨fun _ ↦ ∅, Function.update (fun _ ↦ false) 2 true⟩,
    hlit_eq, by simp, h2nf,
    fun st hst ↦ (cutsetTDD_state_outside_frontier p4DisjointK2EdgeOrder hst h2nf).2⟩

end Papers.arxiv_1804_02160

end
