module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10983.Defs
public import Papers.arxiv_1803_10983.CutTransfer
public import Papers.arxiv_1803_10983.Planarization
public import Papers.arxiv_1803_10983.CrossingRemoval

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Max-Cut Algorithm for Embedded 1-Planar Graphs and Optimality (Theorem 1)

Formalizes Algorithm 1 (`\label{algo:MaxCutkfpl}`), Example 1 (`\label{bsp:bsp5}`), and
Theorem 1 (`\label{theo:opt}`) of Dahn, Kriege, and Mutzel (`arXiv:1803.10983`):

- `PlanarMaxCutSolver`, `IsExactPlanarSolver`, `exactBruteForceSolver`: planar Max-Cut subroutine
  interface and an unconditional computable exact solver witnessing inhabitation.
- `maxCutAlgo` (`\label{algo:MaxCutkfpl}`): recursive 3-branch Max-Cut algorithm branching on
  `G / wy`, `G / yz`, and `G - e_{wz}` and projecting back the maximum-value cut via `Split`.
- `theorem1_opt` (`\label{theo:opt}`, sharp repaired): under nonnegative edge weights
  `G.NonnegWeights`, `maxCutAlgo` computes a maximum cut of `G` for every exact planar Max-Cut
  subroutine.
- `signedCounterexampleK4Sym`, `not_theorem1_signed`: choice-independent and solver-independent
  counterexample proving that Algorithm 1 fails under arbitrary signed (`ℤ`) edge weights for
  every exact planar solver, every crossing-endpoint orientation, and both modified-graph and
  projected-graph branch selection rules.
- `crossingGadgetGraph`, `signedMaxCutAlgo`, `theorem1_signed_gadget_opt`: 3-branch crossing-vertex
  gadget repair solving weighted Max-Cut for arbitrary signed (`ℤ`) edge weights in at most `3^k`
  planar calls of size at most `n + k`.
- `exampleGraphH`, `exampleGraphH_embedding`, `example1_maxCut`: concrete 2-almost-planar witness
  graph illustrating Example 1 (`\label{bsp:bsp5}`) and non-degenerate joint non-vacuity on `K₅`.
-/

public section

namespace Papers.arxiv_1803_10983

open Complex SimpleGraph
open scoped unitInterval

/-! ### 1. Planar Max-Cut Subroutine Interface -/

section PlanarSolver

universe u

/-- A planar Max-Cut subroutine `MaxCut_0` accepting any finite weighted graph together with a
certificate of topological planarity and returning a cut-defining vertex subset. -/
structure PlanarMaxCutSolver (R : Type*) [AddCommMonoid R] where
  /-- Returns a vertex subset defining a cut of the planar weighted graph `G`. -/
  solve : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R),
    G.graph.IsTopologicallyPlanar → Finset V

/-- A planar Max-Cut subroutine is exact if it always returns a maximum cut. -/
def IsExactPlanarSolver {R : Type*} [AddCommMonoid R] [LE R]
    (solver : PlanarMaxCutSolver.{u} R) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    (hplan : G.graph.IsTopologicallyPlanar), G.IsMaxCut (solver.solve G hplan)

theorem isExactPlanarSolver_iff {R : Type*} [AddCommMonoid R] [LE R]
    {solver : PlanarMaxCutSolver.{u} R} :
    IsExactPlanarSolver solver ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
        (hplan : G.graph.IsTopologicallyPlanar), G.IsMaxCut (solver.solve G hplan) := Iff.rfl

/-- An exact planar Max-Cut solver returns a maximum cut on every topologically planar graph. -/
theorem IsExactPlanarSolver.solve_isMaxCut {R : Type*} [AddCommMonoid R] [LE R]
    {solver : PlanarMaxCutSolver.{u} R} (h : IsExactPlanarSolver solver)
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    (hplan : G.graph.IsTopologicallyPlanar) : G.IsMaxCut (solver.solve G hplan) :=
  h G hplan

/-- Every finite weighted graph admits a maximum cut (attained on `Finset.univ.powerset`). -/
theorem exists_isMaxCut {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [LinearOrder R] (G : WeightedGraph V R) : ∃ S : Finset V, G.IsMaxCut S := by
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun T ↦ G.cutWeight T) hne
  exact ⟨S, WeightedGraph.isMaxCut_iff.mpr fun T ↦ hmax T (Finset.mem_univ T)⟩

/-- Unconditional exact planar Max-Cut solver (witnessing inhabitation of `IsExactPlanarSolver`). -/
noncomputable def exactBruteForceSolver (R : Type*) [AddCommMonoid R] [LinearOrder R] :
    PlanarMaxCutSolver.{u} R where
  solve G _ := (exists_isMaxCut G).choose

/-- `exactBruteForceSolver` is exact on every finite planar weighted graph. -/
theorem isExactPlanarSolver_exactBruteForceSolver (R : Type*) [AddCommMonoid R] [LinearOrder R] :
    IsExactPlanarSolver (exactBruteForceSolver.{u} R) :=
  isExactPlanarSolver_iff.mpr fun G _ ↦ (exists_isMaxCut G).choose_spec

end PlanarSolver

/-! ### 2. Algorithm 1 (`\label{algo:MaxCutkfpl}`) and Theorem 1 (`\label{theo:opt}`) -/

section Algorithm1

universe u

variable {R : Type*}

/-- Extracts four ordered crossing endpoints `(v, y, w, z)` with `s(s(v, y), s(w, z)) ∈ E.crossings`
from a nonempty `1`-planar crossing set. -/
noncomputable def pickCrossingEndpoints {V : Type u} {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) (hne : E.crossings.Nonempty) :
    { q : V × V × V × V // s(s(q.1, q.2.1), s(q.2.2.1, q.2.2.2)) ∈ E.crossings } := by
  classical
  have hex : ∃ q : V × V × V × V, s(s(q.1, q.2.1), s(q.2.2.1, q.2.2.2)) ∈ E.crossings := by
    obtain ⟨χ, hχ⟩ := hne
    obtain ⟨e₁, e₂, hp, _, _, _⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχ)
    induction e₁ using Sym2.ind with | _ v y =>
    induction e₂ using Sym2.ind with | _ w z =>
    exact ⟨(v, y, w, z), hp ▸ hχ⟩
  exact ⟨hex.choose, hex.choose_spec⟩

/-- **Algorithm 1** (`\label{algo:MaxCutkfpl}`, `main.tex` lines 469–496):
recursively eliminates crossings by branching on `G₁ = G / wy`, `G₂ = G / yz`, and
`G₃ = G - e_{wz}`, calls `solver` on planar leaves (`X = ∅`), and selects the branch achieving the
largest modified-graph cut value before projecting back to `G` via `Split`. -/
noncomputable def maxCutAlgo [AddCommMonoid R] [LinearOrder R]
    (solver : PlanarMaxCutSolver.{u} R) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R),
      OnePlanarEmbedding G.graph → Finset V :=
  fun {V} _ _ G E ↦
    let rec go : ∀ (k : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
        (H : WeightedGraph W R) (EH : OnePlanarEmbedding H.graph),
        EH.crossings.card ≤ k → Finset W
      | 0, _, _, _, H, EH, hk =>
          solver.solve H (EH.isTopologicallyPlanar_of_empty (Finset.card_eq_zero.mp
            (Nat.eq_zero_of_le_zero hk)))
      | k + 1, _, _, _, H, EH, hk =>
          if h0 : EH.crossings = ∅ then
            solver.solve H (EH.isTopologicallyPlanar_of_empty h0)
          else
            let _ : DecidableRel H.graph.Adj := Classical.decRel H.graph.Adj
            let hne : EH.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
            let q := pickCrossingEndpoints EH hne
            let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
            let hχ : s(s(v, y), s(w, z)) ∈ EH.crossings := q.2
            let hχ_wy : s(s(w, z), s(y, v)) ∈ EH.crossings := by
              rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
            let hχ_yz : s(s(y, v), s(z, w)) ∈ EH.crossings := by
              rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
            let c₁ := contractEmbedding EH hχ_wy
            let c₂ := contractEmbedding EH hχ_yz
            let E₁ := c₁.2.choose
            let E₂ := c₂.2.choose
            let E₃ := deleteEdgeEmbedding EH hχ
            have hk₁ : E₁.crossings.card ≤ k := by
              have hlt : E₁.crossings.card < EH.crossings.card := by
                rw [c₁.2.choose_spec]
                exact card_updateCrossings_lt H.graph c₁.1 hχ_wy
                  (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _,
                    Sym2.mem_mk_left _ _⟩)
                  (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _,
                    Sym2.mem_mk_left _ _⟩)
              omega
            have hk₂ : E₂.crossings.card ≤ k := by
              have hlt : E₂.crossings.card < EH.crossings.card := by
                rw [c₂.2.choose_spec]
                exact card_updateCrossings_lt H.graph c₂.1 hχ_yz
                  (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _,
                    Sym2.mem_mk_left _ _⟩)
                  (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _,
                    Sym2.mem_mk_left _ _⟩)
              omega
            have hk₃ : E₃.crossings.card ≤ k := by
              have hcard : E₃.crossings.card = EH.crossings.card - 1 := by
                rw [deleteEdgeEmbedding_crossings]
                exact Finset.card_erase_of_mem hχ
              have hpos : 0 < EH.crossings.card := Finset.card_pos.mpr hne
              omega
            let H₁ := H.contract w y c₁.1
            let H₂ := H.contract y z c₂.1
            let H₃ := H.deleteEdge w z
            let S₁ := go k H₁ E₁ hk₁
            let S₂ := go k H₂ E₂ hk₂
            let S₃ := go k H₃ E₃ hk₃
            let v₁ := H₁.cutWeight S₁
            let v₂ := H₂.cutWeight S₂
            let v₃ := H₃.cutWeight S₃
            if v₁ ≥ v₂ ∧ v₁ ≥ v₃ then splitCut w y c₁.1 S₁
            else if v₂ ≥ v₃ then splitCut y z c₂.1 S₂
            else S₃
    go E.crossings.card G E le_rfl

/-- Auxiliary induction proving `maxCutAlgo.go` returns a maximum cut under `NonnegWeights`. -/
private theorem maxCutAlgo_go_isMaxCut [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {solver : PlanarMaxCutSolver.{u} R} (hsolver : IsExactPlanarSolver solver) :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
      (E : OnePlanarEmbedding G.graph) (hk : E.crossings.card ≤ k),
      G.NonnegWeights → G.IsMaxCut (maxCutAlgo.go solver k G E hk) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G E hk _
    exact hsolver G _
  | succ k ih =>
    intro V _ _ G E hk hnn
    unfold maxCutAlgo.go
    split_ifs with h0
    · exact hsolver G _
    · classical
      let hne : E.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      let q := pickCrossingEndpoints E hne
      let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
      let hχ : s(s(v, y), s(w, z)) ∈ E.crossings := q.2
      let hχ_wy : s(s(w, z), s(y, v)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
      let hχ_yz : s(s(y, v), s(z, w)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
      let c₁ := contractEmbedding (G := G.graph) E hχ_wy
      let c₂ := contractEmbedding (G := G.graph) E hχ_yz
      let E₁ := c₁.2.choose
      let E₂ := c₂.2.choose
      let E₃ := deleteEdgeEmbedding E hχ
      have hk₁ : E₁.crossings.card ≤ k := by
        have hlt : E₁.crossings.card < E.crossings.card := by
          rw [c₁.2.choose_spec]
          exact card_updateCrossings_lt G.graph c₁.1 hχ_wy
            (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₂ : E₂.crossings.card ≤ k := by
        have hlt : E₂.crossings.card < E.crossings.card := by
          rw [c₂.2.choose_spec]
          exact card_updateCrossings_lt G.graph c₂.1 hχ_yz
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₃ : E₃.crossings.card ≤ k := by
        have hcard : E₃.crossings.card = E.crossings.card - 1 := by
          rw [deleteEdgeEmbedding_crossings]
          exact Finset.card_erase_of_mem hχ
        have hpos : 0 < E.crossings.card := Finset.card_pos.mpr hne
        omega
      have hmax₁ : (G.contract w y c₁.1).IsMaxCut (maxCutAlgo.go solver k (G.contract w y c₁.1)
          E₁ hk₁) := ih _ E₁ hk₁ (G.contract_nonnegWeights hnn c₁.1)
      have hmax₂ : (G.contract y z c₂.1).IsMaxCut (maxCutAlgo.go solver k (G.contract y z c₂.1)
          E₂ hk₂) := ih _ E₂ hk₂ (G.contract_nonnegWeights hnn c₂.1)
      have hmax₃ : (G.deleteEdge w z).IsMaxCut (maxCutAlgo.go solver k (G.deleteEdge w z)
          E₃ hk₃) := ih _ E₃ hk₃ (G.deleteEdge_nonnegWeights hnn w z)
      set S₁ := maxCutAlgo.go solver k (G.contract w y c₁.1) E₁ hk₁
      set S₂ := maxCutAlgo.go solver k (G.contract y z c₂.1) E₂ hk₂
      set S₃ := maxCutAlgo.go solver k (G.deleteEdge w z) E₃ hk₃
      set v₁ := (G.contract w y c₁.1).cutWeight S₁
      set v₂ := (G.contract y z c₂.1).cutWeight S₂
      set v₃ := (G.deleteEdge w z).cutWeight S₃
      have hbound : ∀ T : Finset V, G.cutWeight T ≤ v₁ ∨ G.cutWeight T ≤ v₂ ∨
          G.cutWeight T ≤ v₃ := by
        intro T
        rcases classifyCrossingPartition_cases w y z T with hwy | hyz | hwz
        · left
          have heq_w : (G.contract w y c₁.1).cutWeight (contractCut w y c₁.1 T) =
              G.cutWeight T := by
            rw [← lemma2_contraction G c₁.1, splitCut_contractCut c₁.1 hwy]
          exact heq_w ▸ hmax₁.le (contractCut w y c₁.1 T)
        · right; left
          have heq_y : (G.contract y z c₂.1).cutWeight (contractCut y z c₂.1 T) =
              G.cutWeight T := by
            rw [← lemma2_contraction G c₂.1, splitCut_contractCut c₂.1 hyz]
          exact heq_y ▸ hmax₂.le (contractCut y z c₂.1 T)
        · right; right
          have heq_d : (G.deleteEdge w z).cutWeight T = G.cutWeight T := lemma2_removal G hwz
          exact heq_d ▸ hmax₃.le T
      have hproj₁ : v₁ ≤ G.cutWeight (splitCut w y c₁.1 S₁) :=
        (lemma2_contraction G c₁.1 S₁).symm.le
      have hproj₂ : v₂ ≤ G.cutWeight (splitCut y z c₂.1 S₂) :=
        (lemma2_contraction G c₂.1 S₂).symm.le
      have hproj₃ : v₃ ≤ G.cutWeight S₃ :=
        deleteEdge_cutWeight_le G (hnn.apply w z) S₃
      rw [WeightedGraph.isMaxCut_iff]
      intro T
      dsimp only
      split_ifs with h1 h2
      · rcases hbound T with hT | hT | hT
        · exact hT.trans hproj₁
        · exact (hT.trans h1.1).trans hproj₁
        · exact (hT.trans h1.2).trans hproj₁
      · have hv₁_lt : v₁ ≤ v₂ := by
          by_cases hv12 : v₁ ≥ v₂
          · exfalso; exact h1 ⟨hv12, h2.trans hv12⟩
          · exact le_of_not_ge hv12
        rcases hbound T with hT | hT | hT
        · exact (hT.trans hv₁_lt).trans hproj₂
        · exact hT.trans hproj₂
        · exact (hT.trans h2).trans hproj₂
      · have hv₂_lt : v₂ ≤ v₃ := le_of_not_ge h2
        have hv₁_lt : v₁ ≤ v₃ := by
          by_cases hv13 : v₁ ≥ v₃
          · exfalso; exact h1 ⟨hv₂_lt.trans hv13, hv13⟩
          · exact le_of_not_ge hv13
        rcases hbound T with hT | hT | hT
        · exact (hT.trans hv₁_lt).trans hproj₃
        · exact (hT.trans hv₂_lt).trans hproj₃
        · exact hT.trans hproj₃

/-- **Theorem 1 (sharp repaired)** (`\label{theo:opt}`, `main.tex` lines 594–609):
Under nonnegative edge weights (`G.NonnegWeights`), Algorithm 1 (`maxCutAlgo`) computes a maximum
cut in any finite embedded `1`-planar graph `G` for every exact planar Max-Cut subroutine
`solver`. -/
theorem theorem1_opt [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {V : Type u} [Fintype V] [DecidableEq V]
    (solver : PlanarMaxCutSolver.{u} R) (hsolver : IsExactPlanarSolver solver)
    (G : WeightedGraph V R) (hnn : G.NonnegWeights) (E : OnePlanarEmbedding G.graph) :
    G.IsMaxCut (maxCutAlgo solver G E) :=
  maxCutAlgo_go_isMaxCut hsolver E.crossings.card G E le_rfl hnn

/-- Unconditional optimality corollary instantiated with `exactBruteForceSolver`. -/
theorem theorem1_opt_unconditional [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V R) (hnn : G.NonnegWeights)
    (E : OnePlanarEmbedding G.graph) :
    G.IsMaxCut (maxCutAlgo (exactBruteForceSolver R) G E) :=
  theorem1_opt (exactBruteForceSolver R) (isExactPlanarSolver_exactBruteForceSolver R) G hnn E

end Algorithm1

/-! ### 3. Counterexample to Unrepaired Signed Theorem 1 -/

section SignedAlgoCounterexample

/-- Symmetric `ℤ`-weighted `K₄` on `Fin 4` with crossing `χ = {{0, 2}, {1, 3}}` and edge weights
`c(0,1) = 10`, `c(1,2) = c(2,3) = c(3,0) = -3`, `c(0,2) = c(1,3) = -100`.
The unique maximum cut (up to complement) is `{0, 2}` of value `+1`, while every contraction
(`G/01, G/12, G/23, G/30`) has maximum cut `0` and both deletions (`G - e_{02}`, `G - e_{13}`)
have unique maximum cuts of value `7` in the deleted graph and `-93` in `G`. -/
@[expose]
def signedCounterexampleK4Sym : WeightedGraph (Fin 4) ℤ where
  graph := completeGraph (Fin 4)
  weight u v :=
    if u = v then 0
    else if s(u, v) = s(0, 1) then 10
    else if s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) then -3
    else -100
  weight_symm u v := by fin_cases u <;> fin_cases v <;> decide
  weight_eq_zero_of_not_adj u v h := by fin_cases u <;> fin_cases v <;> simp at h ⊢

private lemma cutWeight_ite_three_le {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}
    [AddCommMonoid R] [Preorder R] (G : WeightedGraph V R) {P Q : Prop}
    [Decidable P] [Decidable Q] {S₁ S₂ S₃ : Finset V} {B : R}
    (h1 : G.cutWeight S₁ ≤ B) (h2 : G.cutWeight S₂ ≤ B) (h3 : G.cutWeight S₃ ≤ B) :
    G.cutWeight (if P then S₁ else if Q then S₂ else S₃) ≤ B := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]; exact h1
  · simp only [hP, ↓reduceIte]
    by_cases hQ : Q
    · simp only [hQ, ↓reduceIte]; exact h2
    · simp only [hQ, ↓reduceIte]; exact h3

private lemma maxCutAlgo_cutWeight_le_of_card_one.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {R : Type*} [AddCommMonoid R] [LinearOrder R] (solver : PlanarMaxCutSolver.{u} R)
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) (hE : E.crossings.card = 1)
    (B : R)
    (hbr : ∀ {v y w z : V}, s(s(v, y), s(w, z)) ∈ E.crossings →
      (∀ (hab : w ≠ y) (S : Finset (ContractVert V y)), (G.contract w y hab).cutWeight S ≤ B) ∧
      (∀ (hab : y ≠ z) (S : Finset (ContractVert V z)), (G.contract y z hab).cutWeight S ≤ B) ∧
      (∀ (hpl : (G.deleteEdge w z).graph.IsTopologicallyPlanar),
        G.cutWeight (solver.solve (G.deleteEdge w z) hpl) ≤ B)) :
    G.cutWeight (maxCutAlgo solver G E) ≤ B := by
  have hne : E.crossings ≠ ∅ := by
    intro h0; rw [h0, Finset.card_empty] at hE; omega
  have hstep : ∀ (k : ℕ) (hk : E.crossings.card ≤ k), k = Nat.succ 0 →
      G.cutWeight (maxCutAlgo.go solver k G E hk) ≤ B := by
    intro k hk hk1
    subst hk1
    simp only [maxCutAlgo.go, hne, ↓reduceDIte]
    set q := pickCrossingEndpoints E (Finset.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨h1, h2, h3⟩ := hbr q.2
    refine cutWeight_ite_three_le G ?_ ?_ (h3 _)
    · rw [lemma2_contraction G _ _]; exact h1 _ _
    · rw [lemma2_contraction G _ _]; exact h2 _ _
  exact hstep _ le_rfl hE

/-- **Counterexample to unrepaired Theorem 1 under signed weights**:
On `signedCounterexampleK4Sym` with `onePlanarEmbedding_completeGraph_fin4`, for EVERY exact
planar Max-Cut subroutine `solver`, Algorithm 1 (`maxCutAlgo`) returns a cut of value strictly
less than the maximum cut value `1` (in fact `-93 < 1`). -/
theorem not_theorem1_signed (solver : PlanarMaxCutSolver.{0} ℤ)
    (hsolver : IsExactPlanarSolver solver) :
    ¬ signedCounterexampleK4Sym.IsMaxCut
        (maxCutAlgo solver signedCounterexampleK4Sym onePlanarEmbedding_completeGraph_fin4) := by
  classical
  have hmax_opt : signedCounterexampleK4Sym.cutWeight ({0, 2} : Finset (Fin 4)) = 1 := by decide
  have hcontract_le : ∀ (a b : Fin 4) (hab : a ≠ b),
      s(a, b) ≠ s(0, 2) → s(a, b) ≠ s(1, 3) →
      ∀ S : Finset (ContractVert (Fin 4) b),
        (signedCounterexampleK4Sym.contract a b hab).cutWeight S ≤ 0 := by
    intro a b hab hne1 hne2 S
    rw [← lemma2_contraction signedCounterexampleK4Sym hab S]
    have hsame : a ∈ splitCut a b hab S ↔ b ∈ splitCut a b hab S := splitCut_same_side hab S
    have hall : ∀ (a b : Fin 4) (T : Finset (Fin 4)),
        a ≠ b → s(a, b) ≠ s(0, 2) → s(a, b) ≠ s(1, 3) → (a ∈ T ↔ b ∈ T) →
        signedCounterexampleK4Sym.cutWeight T ≤ 0 := by decide
    exact hall a b (splitCut a b hab S) hab hne1 hne2 hsame
  have hdel_val : ∀ (e : Fin 4 × Fin 4),
      (s(e.1, e.2) = s(0, 2) ∨ s(e.1, e.2) = s(1, 3)) →
      ∀ S : Finset (Fin 4),
        (signedCounterexampleK4Sym.deleteEdge e.1 e.2).IsMaxCut S →
        (signedCounterexampleK4Sym.deleteEdge e.1 e.2).cutWeight S = 7 ∧
          signedCounterexampleK4Sym.cutWeight S = -93 := by
    intro ⟨a, b⟩ hcross S hS
    have h7 : ∃ T : Finset (Fin 4),
        (signedCounterexampleK4Sym.deleteEdge a b).cutWeight T = 7 := by
      rcases hcross with h02 | h13
      · refine ⟨{0}, ?_⟩
        rcases Sym2.eq_iff.mp h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · refine ⟨{1}, ?_⟩
        rcases Sym2.eq_iff.mp h13 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    obtain ⟨T, hT⟩ := h7
    have hge7 : 7 ≤ (signedCounterexampleK4Sym.deleteEdge a b).cutWeight S := hT ▸ hS.le T
    have hcheck : ∀ (a b : Fin 4) (S : Finset (Fin 4)),
        (s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 3)) →
        7 ≤ (signedCounterexampleK4Sym.deleteEdge a b).cutWeight S →
        (signedCounterexampleK4Sym.deleteEdge a b).cutWeight S = 7 ∧
          signedCounterexampleK4Sym.cutWeight S = -93 := by decide
    exact hcheck a b S hcross hge7
  have hcard1 : onePlanarEmbedding_completeGraph_fin4.crossings.card = 1 := by
    rw [onePlanarEmbedding_completeGraph_fin4_crossings]; rfl
  have hle0 : signedCounterexampleK4Sym.cutWeight
      (maxCutAlgo solver signedCounterexampleK4Sym onePlanarEmbedding_completeGraph_fin4) ≤ 0 := by
    refine maxCutAlgo_cutWeight_le_of_card_one solver signedCounterexampleK4Sym
      onePlanarEmbedding_completeGraph_fin4 hcard1 0 fun {v y w z} hχ ↦ ?_
    have hqmem : s(s(v, y), s(w, z)) = s(s((0 : Fin 4), 2), s(1, 3)) :=
      Finset.mem_singleton.mp (onePlanarEmbedding_completeGraph_fin4_crossings ▸ hχ)
    have hdiag : ∀ a b c d : Fin 4, s(s(a, b), s(c, d)) = s(s(0, 2), s(1, 3)) →
        (s(c, d) = s(0, 2) ∨ s(c, d) = s(1, 3)) ∧
        s(c, b) ≠ s(0, 2) ∧ s(c, b) ≠ s(1, 3) ∧
        s(b, d) ≠ s(0, 2) ∧ s(b, d) ≠ s(1, 3) := by decide
    obtain ⟨hwz_or, hwy1, hwy2, hyz1, hyz2⟩ := hdiag v y w z hqmem
    refine ⟨fun hab S ↦ hcontract_le w y hab hwy1 hwy2 S,
      fun hab S ↦ hcontract_le y z hab hyz1 hyz2 S, fun hpl ↦ ?_⟩
    have hS₃_max := hsolver.solve_isMaxCut (signedCounterexampleK4Sym.deleteEdge w z) hpl
    have ⟨_, hS₃_G⟩ := hdel_val (w, z) hwz_or _ hS₃_max
    omega
  intro hmax
  have hle1 : 1 ≤ signedCounterexampleK4Sym.cutWeight
      (maxCutAlgo solver signedCounterexampleK4Sym onePlanarEmbedding_completeGraph_fin4) :=
    hmax_opt ▸ hmax.le {0, 2}
  omega

end SignedAlgoCounterexample

/-! ### 4. Crossing-Vertex Gadget Repair for Arbitrary Signed Weights (`ℤ`) -/

section SignedGadget

universe u

/-- Sum of absolute weights of all ordered pairs in `G`, used to set the heavy gadget weight `M`. -/
@[expose]
def totalAbsWeight {V : Type*} [Fintype V] (G : WeightedGraph V ℤ) : ℤ :=
  ∑ u : V, ∑ v : V, |G.weight u v|

private theorem abs_cutWeight_le_totalAbsWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V ℤ) (S : Finset V) :
    |G.cutWeight S| ≤ totalAbsWeight G := by
  rw [WeightedGraph.cutWeight_eq_sum]
  unfold totalAbsWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `3`-rd branch crossing-vertex gadget graph `G_χ` on `Option V` for arbitrary signed
weights (`ℤ`): replaces the crossing `χ = {e_{vy}, e_{wz}}` by a new real vertex `none` joined to
`some w` and `some z` with weight `-M`, to `some y` with weight `+M`, and to `some v` with weight
`-G.weight v y`. -/
@[expose]
def crossingGadgetGraph {V : Type*} [DecidableEq V] (G : WeightedGraph V ℤ)
    (v y w z : V) (M : ℤ) : WeightedGraph (Option V) ℤ where
  graph := SimpleGraph.mk (fun a b ↦
    match a, b with
    | some u₁, some u₂ => G.graph.Adj u₁ u₂ ∧ s(u₁, u₂) ≠ s(v, y) ∧ s(u₁, u₂) ≠ s(w, z)
    | none, some u => u = v ∨ u = y ∨ u = w ∨ u = z
    | some u, none => u = v ∨ u = y ∨ u = w ∨ u = z
    | none, none => False)
    ⟨fun a b h ↦ by
      cases a <;> cases b
      · exact h
      · exact h
      · exact h
      · dsimp only at h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1,
          by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
    ⟨fun a h ↦ by
      cases a with
      | none => exact h
      | some u => exact G.graph.loopless.irrefl u h.1⟩
  weight a b :=
    match a, b with
    | some u₁, some u₂ =>
        if s(u₁, u₂) = s(v, y) ∨ s(u₁, u₂) = s(w, z) then 0 else G.weight u₁ u₂
    | none, some u =>
        if u = w ∨ u = z then -M else if u = y then M else if u = v then -G.weight v y else 0
    | some u, none =>
        if u = w ∨ u = z then -M else if u = y then M else if u = v then -G.weight v y else 0
    | none, none => 0
  weight_symm a b := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · simp only [Sym2.eq_swap, G.weight_symm]
  weight_eq_zero_of_not_adj a b h := by
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some u =>
        dsimp only at h ⊢
        push Not at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        simp [h1, h2, h3, h4]
    | some u₁ =>
      cases b with
      | none =>
        dsimp only at h ⊢
        push Not at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        simp [h1, h2, h3, h4]
      | some u₂ =>
        dsimp only at h ⊢
        split_ifs with hs
        · rfl
        · push Not at hs
          exact G.weight_eq_zero_of_not_adj fun hadj ↦ h ⟨hadj, hs.1, hs.2⟩

/-- The gadget graph `crossingGadgetGraph` has a `1`-planar embedding with `|X| - 1` crossings
whose planarization is isomorphic to `planarization G E.crossings`. -/
noncomputable def crossingGadgetEmbedding {V : Type u} [DecidableEq V]
    (G : WeightedGraph V ℤ) (E : OnePlanarEmbedding G.graph) {v y w z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) (M : ℤ) :
    OnePlanarEmbedding (crossingGadgetGraph G v y w z M).graph := by
  classical
  let χ₀ := s(s(v, y), s(w, z))
  let X' : Finset (Sym2 (Sym2 (Option V))) :=
    (E.crossings.erase χ₀).image (Sym2.map (Sym2.map Option.some))
  have hvalid' : IsOnePlanarCrossingSet (crossingGadgetGraph G v y w z M).graph X' := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ' hχ' ↦ ?_, fun χ₁' h₁' χ₂' h₂' e' he₁' he₂' ↦ ?_⟩
    · obtain ⟨χ, hχE, rfl⟩ := Finset.mem_image.mp hχ'
      have hχin : χ ∈ E.crossings := Finset.mem_of_mem_erase hχE
      have hχne : χ ≠ χ₀ := Finset.ne_of_mem_erase hχE
      obtain ⟨e₁, e₂, hp, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχin)
      have hedge : ∀ e ∈ χ, e ∈ G.graph.edgeSet →
          e.map Option.some ∈ (crossingGadgetGraph G v y w z M).graph.edgeSet := by
        intro e he hG
        induction e using Sym2.ind with | _ a b =>
        have hne1 : s(a, b) ≠ s(v, y) := fun h ↦
          hχne (E.valid.eq_of_mem hχin hχ (h ▸ he) (Sym2.mem_mk_left _ _))
        have hne2 : s(a, b) ≠ s(w, z) := fun h ↦
          hχne (E.valid.eq_of_mem hχin hχ (h ▸ he) (Sym2.mem_mk_right _ _))
        exact ⟨hG, hne1, hne2⟩
      refine isCrossingPair_iff.mpr ⟨e₁.map Option.some, e₂.map Option.some, by rw [hp]; rfl,
        hedge e₁ (hp ▸ Sym2.mem_mk_left _ _) he₁,
        hedge e₂ (hp ▸ Sym2.mem_mk_right _ _) he₂, fun u ⟨hu₁, hu₂⟩ ↦ ?_⟩
      obtain ⟨a₁, ha₁, rfl⟩ := Sym2.mem_map.mp hu₁
      obtain ⟨a₂, ha₂, hEq⟩ := Sym2.mem_map.mp hu₂
      exact hdisj a₁ ⟨ha₁, Option.some.inj hEq ▸ ha₂⟩
    · obtain ⟨χ₁, h₁, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨χ₂, h₂, rfl⟩ := Finset.mem_image.mp h₂'
      obtain ⟨e₁, hm₁, rfl⟩ := Sym2.mem_map.mp he₁'
      obtain ⟨e₂, hm₂, heq⟩ := Sym2.mem_map.mp he₂'
      have he12 : e₁ = e₂ := (Sym2.map.injective (Option.some_injective V)) heq.symm
      rw [E.valid.eq_of_mem (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hm₁
        (he12 ▸ hm₂)]
  have hinj_map : Function.Injective (Sym2.map (Sym2.map (Option.some : V → Option V))) :=
    Sym2.map.injective (Sym2.map.injective (Option.some_injective V))
  let eqv : Option V ⊕ { χ' // χ' ∈ X' } ≃ V ⊕ { χ // χ ∈ E.crossings } :=
    { toFun := fun
        | Sum.inl none => Sum.inr ⟨χ₀, hχ⟩
        | Sum.inl (some u) => Sum.inl u
        | Sum.inr χ' =>
            let h := Finset.mem_image.mp χ'.2
            Sum.inr ⟨h.choose, Finset.mem_of_mem_erase h.choose_spec.1⟩
      invFun := fun
        | Sum.inl u => Sum.inl (some u)
        | Sum.inr χ =>
            if h : χ.1 = χ₀ then Sum.inl none
            else Sum.inr ⟨χ.1.map (Sym2.map Option.some),
              Finset.mem_image.mpr ⟨χ.1, Finset.mem_erase.mpr ⟨h, χ.2⟩, rfl⟩⟩
      left_inv := by
        intro x
        cases x with
        | inl o =>
          cases o with
          | none => simp
          | some u => rfl
        | inr χ' =>
          have h := Finset.mem_image.mp χ'.2
          have hne : h.choose ≠ χ₀ := Finset.ne_of_mem_erase h.choose_spec.1
          simp only [hne, ↓reduceDIte]
          congr 1
          exact Subtype.ext h.choose_spec.2
      right_inv := by
        intro x
        cases x with
        | inl u => rfl
        | inr χ =>
          by_cases h : χ.1 = χ₀
          · simp only [h, ↓reduceDIte]
            congr 1; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte]
            congr 1
            have hm := (Finset.mem_image (s := E.crossings.erase χ₀)
              (f := Sym2.map (Sym2.map Option.some))).mp
              (Finset.mem_image.mpr ⟨χ.1, Finset.mem_erase.mpr ⟨h, χ.2⟩, rfl⟩)
            exact Subtype.ext (hinj_map hm.choose_spec.2) }
  have hiso : planarization (crossingGadgetGraph G v y w z M).graph X' ≃g
      planarization G.graph E.crossings :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        have hmem_χ₀ : ∀ u : V, (∃ e ∈ χ₀, u ∈ e) ↔ u = v ∨ u = y ∨ u = w ∨ u = z := by
          intro u; simp [χ₀, or_assoc]
        cases a with
        | inl oa =>
          cases oa with
          | none =>
            cases b with
            | inl ob =>
              cases ob with
              | none => simp
              | some u =>
                simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inl_inl,
                  planarization_adj_inr_inl, crossingGadgetGraph, hmem_χ₀]
                constructor
                · intro h
                  refine ⟨h, fun χ' hχ' hm' ↦ ?_⟩
                  obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hχ'
                  obtain ⟨e, -, heq⟩ := Sym2.mem_map.mp hm'
                  have hnone : (none : Option V) ∈ e.map Option.some :=
                    heq ▸ Sym2.mem_mk_left _ _
                  obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp hnone
                  cases hx
                · intro h; exact h.1
            | inr χ' =>
              simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inl_inr, planarization_adj_inr_inr]
              refine ⟨False.elim, ?_⟩
              rintro ⟨e', he', hnone⟩
              obtain ⟨χ, -, hχeq⟩ := Finset.mem_image.mp χ'.2
              rw [← hχeq] at he'
              obtain ⟨e, -, rfl⟩ := Sym2.mem_map.mp he'
              obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp hnone
              cases hx
          | some u₁ =>
            cases b with
            | inl ob =>
              cases ob with
              | none =>
                simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inl_inl,
                  planarization_adj_inl_inr, crossingGadgetGraph, hmem_χ₀]
                constructor
                · intro h
                  refine ⟨h, fun χ' hχ' hm' ↦ ?_⟩
                  obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hχ'
                  obtain ⟨e, -, heq⟩ := Sym2.mem_map.mp hm'
                  have hnone : (none : Option V) ∈ e.map Option.some :=
                    heq ▸ Sym2.mem_mk_right _ _
                  obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp hnone
                  cases hx
                · intro h; exact h.1
              | some u₂ =>
                simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inl_inl, crossingGadgetGraph]
                constructor
                · rintro ⟨hG, hnotE⟩
                  refine ⟨⟨hG, fun h ↦ hnotE χ₀ hχ (h ▸ Sym2.mem_mk_left _ _),
                    fun h ↦ hnotE χ₀ hχ (h ▸ Sym2.mem_mk_right _ _)⟩, fun χ' hχ' hm' ↦ ?_⟩
                  obtain ⟨χ, hχer, rfl⟩ := Finset.mem_image.mp hχ'
                  obtain ⟨e, heχ, heq⟩ := Sym2.mem_map.mp hm'
                  have he : e = s(u₁, u₂) := Sym2.map.injective (Option.some_injective V)
                    (by exact heq)
                  exact hnotE χ (Finset.mem_of_mem_erase hχer) (he ▸ heχ)
                · rintro ⟨⟨hG, hne1, hne2⟩, hnotX'⟩
                  refine ⟨hG, fun χ hχE hm ↦ ?_⟩
                  by_cases heq : χ = χ₀
                  · subst heq
                    rcases Sym2.mem_iff.mp hm with h1 | h2
                    · exact hne1 h1
                    · exact hne2 h2
                  · refine hnotX' _ (Finset.mem_image.mpr ⟨χ, Finset.mem_erase.mpr ⟨heq, hχE⟩, rfl⟩)
                      (Sym2.mem_map.mpr ⟨s(u₁, u₂), hm, rfl⟩)
            | inr χ' =>
              simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inl_inr]
              have hm := Finset.mem_image.mp χ'.2
              constructor
              · rintro ⟨e, he, hu⟩
                exact ⟨e.map Option.some, hm.choose_spec.2 ▸ Sym2.mem_map.mpr ⟨e, he, rfl⟩,
                  Sym2.mem_map.mpr ⟨u₁, hu, rfl⟩⟩
              · rintro ⟨e', he', hu'⟩
                rw [← hm.choose_spec.2] at he'
                obtain ⟨e, he, rfl⟩ := Sym2.mem_map.mp he'
                obtain ⟨x, hx, hxEq⟩ := Sym2.mem_map.mp hu'
                exact ⟨e, he, Option.some.inj hxEq ▸ hx⟩
        | inr χ' =>
          cases b with
          | inl ob =>
            cases ob with
            | none =>
              simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inr_inl, planarization_adj_inr_inr]
              refine ⟨False.elim, ?_⟩
              rintro ⟨e', he', hnone⟩
              obtain ⟨χ, -, hχeq⟩ := Finset.mem_image.mp χ'.2
              rw [← hχeq] at he'
              obtain ⟨e, -, rfl⟩ := Sym2.mem_map.mp he'
              obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp hnone
              cases hx
            | some u₂ =>
              simp only [eqv, Equiv.coe_fn_mk, planarization_adj_inr_inl]
              have hm := Finset.mem_image.mp χ'.2
              constructor
              · rintro ⟨e, he, hu⟩
                exact ⟨e.map Option.some, hm.choose_spec.2 ▸ Sym2.mem_map.mpr ⟨e, he, rfl⟩,
                  Sym2.mem_map.mpr ⟨u₂, hu, rfl⟩⟩
              · rintro ⟨e', he', hu'⟩
                rw [← hm.choose_spec.2] at he'
                obtain ⟨e, he, rfl⟩ := Sym2.mem_map.mp he'
                obtain ⟨x, hx, hxEq⟩ := Sym2.mem_map.mp hu'
                exact ⟨e, he, Option.some.inj hxEq ▸ hx⟩
          | inr _ => simp [eqv, planarization_adj_inr_inr] }
  exact ⟨X', hvalid', (SimpleGraph.Iso.isTopologicallyPlanar_iff hiso).mpr E.planar_planarization⟩

/-- The crossing set of `crossingGadgetEmbedding G E hχ M` is the image of
`E.crossings.erase s(s(v, y), s(w, z))` under `Option.some`. -/
theorem crossingGadgetEmbedding_crossings {V : Type u} [DecidableEq V]
    (G : WeightedGraph V ℤ) (E : OnePlanarEmbedding G.graph) {v y w z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) (M : ℤ) :
    (crossingGadgetEmbedding G E hχ M).crossings =
      (E.crossings.erase s(s(v, y), s(w, z))).image (Sym2.map (Sym2.map Option.some)) := by rfl

/-- Restricting a vertex subset `S' ⊆ Option V` to `V`. -/
@[expose]
def restrictGadgetCut {V : Type*} [Fintype V] [DecidableEq V] (S' : Finset (Option V)) :
    Finset V :=
  Finset.univ.filter fun u : V ↦ some u ∈ S'

/-- Lifting a cut `S ⊆ V` to `Option V` by placing `none` on the same side as `w`. -/
@[expose]
def liftGadgetCut {V : Type*} [DecidableEq V] (w : V) (S : Finset V) :
    Finset (Option V) :=
  if w ∈ S then insert none (S.image Option.some) else S.image Option.some

private theorem gadget_cutWeight_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V ℤ) {v y w z : V}
    (hd : v ≠ y ∧ w ≠ z ∧ v ≠ w ∧ v ≠ z ∧ y ≠ w ∧ y ≠ z) (M : ℤ)
    (S' : Finset (Option V)) :
    let S := restrictGadgetCut S'
    let dCut (a : V) : ℤ := if (none ∈ S' ↔ some a ∈ S') then 0 else 1
    let eCut (a b : V) : ℤ := if (a ∈ S ↔ b ∈ S) then 0 else 1
    (crossingGadgetGraph G v y w z M).cutWeight S' =
      G.cutWeight S - eCut v y * G.weight v y - eCut w z * G.weight w z +
        dCut w * (-M) + dCut z * (-M) + dCut y * M + dCut v * (-G.weight v y) := by
  classical
  set S := restrictGadgetCut S'
  let G' := crossingGadgetGraph G v y w z M
  have hmemS : ∀ u : V, u ∈ S ↔ some u ∈ S' := fun u ↦ by simp [S, restrictGadgetCut]
  have hsome_pair :
      ∑ u ∈ S, ∑ t ∈ Finset.univ \ S, G'.weight (some u) (some t) =
        G.cutWeight S - (if (v ∈ S ↔ y ∈ S) then 0 else 1) * G.weight v y -
          (if (w ∈ S ↔ z ∈ S) then 0 else 1) * G.weight w z := by
    have hdel2 : (fun a b ↦ G'.weight (some a) (some b)) =
        ((G.deleteEdge v y).deleteEdge w z).weight := by
      funext a b
      dsimp only [G', crossingGadgetGraph]
      rw [WeightedGraph.deleteEdge_weight, WeightedGraph.deleteEdge_weight]
      split_ifs <;> tauto
    have hcut_eq : ∑ u ∈ S, ∑ t ∈ Finset.univ \ S, G'.weight (some u) (some t) =
        ((G.deleteEdge v y).deleteEdge w z).cutWeight S := by
      rw [WeightedGraph.cutWeight_eq_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      exact congrFun (congrFun hdel2 u) t
    rw [hcut_eq]
    have hwz_w : (G.deleteEdge v y).weight w z = G.weight w z := by
      have hne : s(w, z) ≠ s(v, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hd.2.2.1 h1.symm
        · exact hd.2.2.2.2.1 h1.symm
      simp only [WeightedGraph.deleteEdge_weight, hne, ↓reduceIte]
    have h1 : ((G.deleteEdge v y).deleteEdge w z).cutWeight S =
        (G.deleteEdge v y).cutWeight S -
          (if (w ∈ S ↔ z ∈ S) then 0 else 1) * G.weight w z := by
      by_cases hwz : w ∈ S ↔ z ∈ S
      · simp only [hwz, ↓reduceIte, zero_mul, sub_zero, lemma2_removal _ hwz]
      · simp only [hwz, ↓reduceIte, one_mul]
        have hsep : w ∈ S ↔ z ∉ S := by tauto
        have hadd := (deleteEdge_cutWeight_eq_or_add (G.deleteEdge v y) w z S).2 hsep
        rw [hwz_w] at hadd; linarith
    have h2 : (G.deleteEdge v y).cutWeight S =
        G.cutWeight S - (if (v ∈ S ↔ y ∈ S) then 0 else 1) * G.weight v y := by
      by_cases hvy : v ∈ S ↔ y ∈ S
      · simp only [hvy, ↓reduceIte, zero_mul, sub_zero, lemma2_removal _ hvy]
      · simp only [hvy, ↓reduceIte, one_mul]
        have hsep : v ∈ S ↔ y ∉ S := by tauto
        have hadd := (deleteEdge_cutWeight_eq_or_add G v y S).2 hsep
        linarith
    linarith
  have hnone_sum : ∀ (T : Finset (Option V)),
      (none ∈ T → ∑ x ∈ Finset.univ \ T, G'.weight none x =
        (if (none ∈ T ↔ some w ∈ T) then 0 else 1) * (-M) +
        (if (none ∈ T ↔ some z ∈ T) then 0 else 1) * (-M) +
        (if (none ∈ T ↔ some y ∈ T) then 0 else 1) * M +
        (if (none ∈ T ↔ some v ∈ T) then 0 else 1) * (-G.weight v y)) ∧
      (none ∉ T → ∑ x ∈ T, G'.weight x none =
        (if (none ∈ T ↔ some w ∈ T) then 0 else 1) * (-M) +
        (if (none ∈ T ↔ some z ∈ T) then 0 else 1) * (-M) +
        (if (none ∈ T ↔ some y ∈ T) then 0 else 1) * M +
        (if (none ∈ T ↔ some v ∈ T) then 0 else 1) * (-G.weight v y)) := by
    intro T
    have hsupp : ∀ (U : Finset (Option V)),
        ∑ x ∈ U, G'.weight none x =
          (if some w ∈ U then -M else 0) + (if some z ∈ U then -M else 0) +
          (if some y ∈ U then M else 0) + (if some v ∈ U then -G.weight v y else 0) := by
      intro U
      have hsub : U.filter (fun x ↦ G'.weight none x ≠ 0) ⊆ {some w, some z, some y, some v} := by
        intro x hx
        have hne0 := (Finset.mem_filter.mp hx).2
        cases x with
        | none => exact (hne0 rfl).elim
        | some u =>
          dsimp only [G', crossingGadgetGraph] at hne0
          split_ifs at hne0 with h1 h2 h3
          · rcases h1 with rfl | rfl <;> simp
          · subst h2; simp
          · subst h3; simp
          · exact (hne0 rfl).elim
      have hsum_eq : ∑ x ∈ U, G'.weight none x =
          ∑ x ∈ ({some w, some z, some y, some v} : Finset (Option V)),
            if x ∈ U then G'.weight none x else 0 := by
        rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter]
        refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ ↦ rfl
        · intro x hx
          exact Finset.mem_filter.mpr ⟨hsub hx, (Finset.mem_filter.mp hx).1⟩
        · intro x hx
          have hmem := Finset.mem_sdiff.mp hx
          have hxU := (Finset.mem_filter.mp hmem.1).2
          by_contra hne0
          exact hmem.2 (Finset.mem_filter.mpr ⟨hxU, hne0⟩)
      rw [hsum_eq]
      have h12 : (some w : Option V) ∉ ({some z, some y, some v} : Finset (Option V)) := by
        simp [hd.2.1, hd.2.2.2.2.1.symm, hd.2.2.1.symm]
      have h23 : (some z : Option V) ∉ ({some y, some v} : Finset (Option V)) := by
        simp [hd.2.2.2.2.2.symm, hd.2.2.2.1.symm]
      have h34 : (some y : Option V) ∉ ({some v} : Finset (Option V)) := by
        simp [hd.1.symm]
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
        Finset.sum_singleton]
      have hw_v : G'.weight none (some w) = -M := by simp [G', crossingGadgetGraph]
      have hz_v : G'.weight none (some z) = -M := by simp [G', crossingGadgetGraph]
      have hy_v : G'.weight none (some y) = M := by
        simp [G', crossingGadgetGraph, hd.2.2.2.2.1, hd.2.2.2.2.2]
      have hv_v : G'.weight none (some v) = -G.weight v y := by
        simp [G', crossingGadgetGraph, hd.2.2.1, hd.2.2.2.1, hd.1]
      rw [hw_v, hz_v, hy_v, hv_v]
      ring
    constructor
    · intro hnone
      rw [hsupp]
      have heq_f : ∀ a : V, (if some a ∈ Finset.univ \ T then (1 : ℤ) else 0) =
          if (none ∈ T ↔ some a ∈ T) then 0 else 1 := fun a ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hnone, true_iff]
        split_ifs <;> rfl
      by_cases hwT : some w ∈ T <;> by_cases hzT : some z ∈ T <;>
        by_cases hyT : some y ∈ T <;> by_cases hvT : some v ∈ T <;>
        simp [hnone, hwT, hzT, hyT, hvT]
    · intro hnone
      have hsym : ∑ x ∈ T, G'.weight x none = ∑ x ∈ T, G'.weight none x :=
        Finset.sum_congr rfl fun x _ ↦ G'.weight_symm x none
      rw [hsym, hsupp]
      by_cases hwT : some w ∈ T <;> by_cases hzT : some z ∈ T <;>
        by_cases hyT : some y ∈ T <;> by_cases hvT : some v ∈ T <;>
        simp [hnone, hwT, hzT, hyT, hvT]
  have hsplit_sum : G'.cutWeight S' =
      (∑ u ∈ S, ∑ t ∈ Finset.univ \ S, G'.weight (some u) (some t)) +
      (if none ∈ S' then ∑ x ∈ Finset.univ \ S', G'.weight none x
       else ∑ x ∈ S', G'.weight x none) := by
    have himgS : S'.erase none = S.image Option.some := by
      ext x; cases x with
      | none => simp
      | some u => simp [hmemS]
    have himgSc : (Finset.univ \ S').erase none = (Finset.univ \ S).image Option.some := by
      ext x; cases x with
      | none => simp
      | some u => simp [hmemS]
    rw [WeightedGraph.cutWeight_eq_sum]
    by_cases hn : none ∈ S'
    · simp only [hn, ↓reduceIte]
      rw [← Finset.add_sum_erase S' _ hn, himgS]
      have hSc : Finset.univ \ S' = (Finset.univ \ S).image Option.some := by
        rw [← himgSc, Finset.erase_eq_of_notMem (by simp [hn])]
      rw [hSc, add_comm]
      congr 1
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    · simp only [hn, ↓reduceIte]
      have hS'eq : S' = S.image Option.some := by
        rw [← himgS, Finset.erase_eq_of_notMem hn]
      have hn' : none ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
      rw [Finset.sum_congr rfl fun u _ ↦ (Finset.add_sum_erase (Finset.univ \ S') _ hn').symm,
        Finset.sum_add_distrib, add_comm]
      congr 1
      rw [himgSc, hS'eq, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  rw [hsplit_sum, hsome_pair]
  by_cases hn : none ∈ S'
  · simp only [hn, ↓reduceIte, (hnone_sum S').1 hn]; ring
  · simp only [hn, ↓reduceIte, (hnone_sum S').2 hn]; ring

/-- Optimality transfer for the `3`-rd branch crossing-vertex gadget on arbitrary signed (`ℤ`)
weights: with `M = 1 + 6 * totalAbsWeight G`, every maximum cut `S'` of `crossingGadgetGraph`
forces `w, z` onto the same side and `y` onto the opposite side, and `restrictGadgetCut S'`
achieves the exact maximum cut value of `G` over all cuts in partitions `(d)` and `(h)`. -/
theorem crossingGadgetGraph_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V ℤ) (E : OnePlanarEmbedding G.graph) {v y w z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) {S' : Finset (Option V)}
    (hS' : (crossingGadgetGraph G v y w z (1 + 6 * totalAbsWeight G)).IsMaxCut S') :
    ∀ T : Finset V, (w ∈ T ↔ z ∈ T) → (w ∈ T ↔ y ∉ T) →
      G.cutWeight T ≤ G.cutWeight (restrictGadgetCut S') := by
  have hd := crossing_endpoints_distinct E.valid hχ
  set M : ℤ := 1 + 6 * totalAbsWeight G
  have htot_nonneg : 0 ≤ totalAbsWeight G :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hwvy_le : |G.weight v y| ≤ totalAbsWeight G := by
    unfold totalAbsWeight
    exact (Finset.single_le_sum (f := fun t ↦ |G.weight v t|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun u ↦ ∑ t : V, |G.weight u t|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v))
  have h_valid_val : ∀ (A : Finset (Option V)),
      (none ∈ A ↔ some w ∈ A) → (none ∈ A ↔ some z ∈ A) → (none ∈ A ↔ some y ∉ A) →
      (crossingGadgetGraph G v y w z M).cutWeight A =
        G.cutWeight (restrictGadgetCut A) + M - G.weight v y := by
    intro A hAw hAz hAy
    have hdecomp := gadget_cutWeight_decomp G hd M A
    dsimp only at hdecomp
    have hwzA : w ∈ restrictGadgetCut A ↔ z ∈ restrictGadgetCut A := by
      simp [restrictGadgetCut, ← hAw, ← hAz]
    have hny : ¬ (none ∈ A ↔ some y ∈ A) := by tauto
    have hewz : (if w ∈ restrictGadgetCut A ↔ z ∈ restrictGadgetCut A then (0 : ℤ) else 1) = 0 := by
      simp only [hwzA, ↓reduceIte]
    have hdw : (if none ∈ A ↔ some w ∈ A then (0 : ℤ) else 1) = 0 := by
      simp only [hAw, ↓reduceIte]
    have hdz : (if none ∈ A ↔ some z ∈ A then (0 : ℤ) else 1) = 0 := by
      simp only [hAz, ↓reduceIte]
    have hdy : (if none ∈ A ↔ some y ∈ A then (0 : ℤ) else 1) = 1 := by
      simp only [hny, ↓reduceIte]
    rw [hdecomp, hewz, hdw, hdz, hdy]
    by_cases hvy : v ∈ restrictGadgetCut A ↔ y ∈ restrictGadgetCut A
    · have hnv : ¬ (none ∈ A ↔ some v ∈ A) := by
        simp [restrictGadgetCut] at hvy; tauto
      have hevy : (if v ∈ restrictGadgetCut A ↔ y ∈ restrictGadgetCut A then (0 : ℤ) else 1) =
          0 := by simp only [hvy, ↓reduceIte]
      have hdv : (if none ∈ A ↔ some v ∈ A then (0 : ℤ) else 1) = 1 := by
        simp only [hnv, ↓reduceIte]
      rw [hevy, hdv]; ring
    · have hnv : none ∈ A ↔ some v ∈ A := by
        simp [restrictGadgetCut] at hvy; tauto
      have hevy : (if v ∈ restrictGadgetCut A ↔ y ∈ restrictGadgetCut A then (0 : ℤ) else 1) =
          1 := by simp only [hvy, ↓reduceIte]
      have hdv : (if none ∈ A ↔ some v ∈ A then (0 : ℤ) else 1) = 0 := by
        simp only [hnv, ↓reduceIte]
      rw [hevy, hdv]; ring
  intro T hTwz hTwy
  let T' := liftGadgetCut w T
  have hT'_some : ∀ u : V, some u ∈ T' ↔ u ∈ T := fun u ↦ by
    dsimp only [T', liftGadgetCut]
    split_ifs <;> simp
  have hT'_none : none ∈ T' ↔ w ∈ T := by
    dsimp only [T', liftGadgetCut]
    split_ifs with hw <;> simp [hw]
  have hT'_res : restrictGadgetCut T' = T := by
    ext u; simp [restrictGadgetCut, hT'_some]
  have hT'_w : none ∈ T' ↔ some w ∈ T' := by rw [hT'_none, hT'_some]
  have hT'_z : none ∈ T' ↔ some z ∈ T' := by rw [hT'_none, hT'_some, hTwz]
  have hT'_y : none ∈ T' ↔ some y ∉ T' := by rw [hT'_none, hT'_some, hTwy]
  have hT'_val : (crossingGadgetGraph G v y w z M).cutWeight T' =
      G.cutWeight T + M - G.weight v y := by
    rw [h_valid_val T' hT'_w hT'_z hT'_y, hT'_res]
  have hS'_ge : G.cutWeight T + M - G.weight v y ≤
      (crossingGadgetGraph G v y w z M).cutWeight S' := hT'_val ▸ hS'.le T'
  have hS'_valid : (none ∈ S' ↔ some w ∈ S') ∧ (none ∈ S' ↔ some z ∈ S') ∧
      (none ∈ S' ↔ some y ∉ S') := by
    by_contra hbad
    have hdecomp := gadget_cutWeight_decomp G hd M S'
    dsimp only at hdecomp
    have habsS : |G.cutWeight (restrictGadgetCut S')| ≤ totalAbsWeight G :=
      abs_cutWeight_le_totalAbsWeight G _
    have habsT : |G.cutWeight T| ≤ totalAbsWeight G := abs_cutWeight_le_totalAbsWeight G T
    have hwwz_le : |G.weight w z| ≤ totalAbsWeight G := by
      unfold totalAbsWeight
      exact (Finset.single_le_sum (f := fun t ↦ |G.weight w t|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)).trans
        (Finset.single_le_sum (f := fun u ↦ ∑ t : V, |G.weight u t|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w))
    have hM_nonneg : 0 ≤ M := by linarith
    have hheavy :
        (if none ∈ S' ↔ some w ∈ S' then (0 : ℤ) else 1) * (-M) +
        (if none ∈ S' ↔ some z ∈ S' then (0 : ℤ) else 1) * (-M) +
        (if none ∈ S' ↔ some y ∈ S' then (0 : ℤ) else 1) * M ≤ 0 := by
      by_cases h1 : none ∈ S' ↔ some w ∈ S'
      · have hdw : (if none ∈ S' ↔ some w ∈ S' then (0 : ℤ) else 1) = 0 := by
          simp only [h1, ↓reduceIte]
        by_cases h2 : none ∈ S' ↔ some z ∈ S'
        · have hdz : (if none ∈ S' ↔ some z ∈ S' then (0 : ℤ) else 1) = 0 := by
            simp only [h2, ↓reduceIte]
          have h3 : none ∈ S' ↔ some y ∈ S' := by
            by_contra hny
            exact hbad ⟨h1, h2, ⟨fun hn hy ↦ hny ⟨fun _ ↦ hy, fun _ ↦ hn⟩,
              fun hny' ↦ by by_contra hn; exact hny ⟨fun h ↦ (hn h).elim, fun hy ↦ (hny' hy).elim⟩⟩⟩
          have hdy : (if none ∈ S' ↔ some y ∈ S' then (0 : ℤ) else 1) = 0 := by
            simp only [h3, ↓reduceIte]
          rw [hdw, hdz, hdy]; linarith
        · have hdz : (if none ∈ S' ↔ some z ∈ S' then (0 : ℤ) else 1) = 1 := by
            simp only [h2, ↓reduceIte]
          rw [hdw, hdz]
          by_cases h3 : none ∈ S' ↔ some y ∈ S'
          · simp only [h3, ↓reduceIte]; linarith
          · simp only [h3, ↓reduceIte]; linarith
      · have hdw : (if none ∈ S' ↔ some w ∈ S' then (0 : ℤ) else 1) = 1 := by
          simp only [h1, ↓reduceIte]
        rw [hdw]
        by_cases h2 : none ∈ S' ↔ some z ∈ S'
        · have hdz : (if none ∈ S' ↔ some z ∈ S' then (0 : ℤ) else 1) = 0 := by
            simp only [h2, ↓reduceIte]
          rw [hdz]
          by_cases h3 : none ∈ S' ↔ some y ∈ S'
          · simp only [h3, ↓reduceIte]; linarith
          · simp only [h3, ↓reduceIte]; linarith
        · have hdz : (if none ∈ S' ↔ some z ∈ S' then (0 : ℤ) else 1) = 1 := by
            simp only [h2, ↓reduceIte]
          rw [hdz]
          by_cases h3 : none ∈ S' ↔ some y ∈ S'
          · simp only [h3, ↓reduceIte]; linarith
          · simp only [h3, ↓reduceIte]; linarith
    have hvy_term :
        -((if v ∈ restrictGadgetCut S' ↔ y ∈ restrictGadgetCut S' then (0 : ℤ) else 1) *
            G.weight v y) +
          (if none ∈ S' ↔ some v ∈ S' then (0 : ℤ) else 1) * (-G.weight v y) ≤
        2 * |G.weight v y| := by
      have h1 : -((if v ∈ restrictGadgetCut S' ↔ y ∈ restrictGadgetCut S' then (0 : ℤ) else 1) *
          G.weight v y) ≤ |G.weight v y| := by
        by_cases h : v ∈ restrictGadgetCut S' ↔ y ∈ restrictGadgetCut S'
        · simp only [h, ↓reduceIte, zero_mul, neg_zero]; exact abs_nonneg _
        · simp only [h, ↓reduceIte, one_mul]; exact neg_le_abs _
      have h2 : (if none ∈ S' ↔ some v ∈ S' then (0 : ℤ) else 1) * (-G.weight v y) ≤
          |G.weight v y| := by
        by_cases h : none ∈ S' ↔ some v ∈ S'
        · simp only [h, ↓reduceIte, zero_mul]; exact abs_nonneg _
        · simp only [h, ↓reduceIte, one_mul]; exact neg_le_abs _
      linarith
    have hwz_term :
        -((if w ∈ restrictGadgetCut S' ↔ z ∈ restrictGadgetCut S' then (0 : ℤ) else 1) *
            G.weight w z) ≤ |G.weight w z| := by
      by_cases h : w ∈ restrictGadgetCut S' ↔ z ∈ restrictGadgetCut S'
      · simp only [h, ↓reduceIte, zero_mul, neg_zero]; exact abs_nonneg _
      · simp only [h, ↓reduceIte, one_mul]; exact neg_le_abs _
    have hS_le : (crossingGadgetGraph G v y w z M).cutWeight S' ≤
        G.cutWeight (restrictGadgetCut S') + 2 * |G.weight v y| + |G.weight w z| := by
      linarith
    have hbound1 : G.cutWeight (restrictGadgetCut S') ≤ totalAbsWeight G :=
      (le_abs_self _).trans habsS
    have hbound2 : -totalAbsWeight G ≤ G.cutWeight T := by
      linarith [neg_abs_le (G.cutWeight T)]
    have hbound3 : G.weight v y ≤ |G.weight v y| := le_abs_self _
    have hM_eq : M = 1 + 6 * totalAbsWeight G := rfl
    linarith
  rw [h_valid_val S' hS'_valid.1 hS'_valid.2.1 hS'_valid.2.2] at hS'_ge
  linarith

/-- Crossing-vertex gadget 3-branch Max-Cut algorithm for **arbitrary signed (`ℤ`) edge weights**:
branches on `G / wy`, `G / yz`, and `crossingGadgetGraph G v y w z (1 + 6 * totalAbsWeight G)`,
and selects the projected cut with the largest value in `G`. -/
noncomputable def signedMaxCutAlgo (solver : PlanarMaxCutSolver.{u} ℤ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V ℤ),
      OnePlanarEmbedding G.graph → Finset V :=
  fun {V} _ _ G E ↦
    let rec go : ∀ (k : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
        (H : WeightedGraph W ℤ) (EH : OnePlanarEmbedding H.graph),
        EH.crossings.card ≤ k → Finset W
      | 0, _, _, _, H, EH, hk =>
          solver.solve H (EH.isTopologicallyPlanar_of_empty (Finset.card_eq_zero.mp
            (Nat.eq_zero_of_le_zero hk)))
      | k + 1, W, _, _, H, EH, hk =>
          if h0 : EH.crossings = ∅ then
            solver.solve H (EH.isTopologicallyPlanar_of_empty h0)
          else
            let _ : DecidableRel H.graph.Adj := Classical.decRel H.graph.Adj
            let hne : EH.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
            let q := pickCrossingEndpoints EH hne
            let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
            let hχ : s(s(v, y), s(w, z)) ∈ EH.crossings := q.2
            let hχ_wy : s(s(w, z), s(y, v)) ∈ EH.crossings := by
              rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
            let hχ_yz : s(s(y, v), s(z, w)) ∈ EH.crossings := by
              rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
            let c₁ := contractEmbedding EH hχ_wy
            let c₂ := contractEmbedding EH hχ_yz
            let E₁ := c₁.2.choose
            let E₂ := c₂.2.choose
            let M := 1 + 6 * totalAbsWeight H
            let H₃ := crossingGadgetGraph H v y w z M
            let E₃ := crossingGadgetEmbedding H EH hχ M
            have hk₁ : E₁.crossings.card ≤ k := by
              have hlt : E₁.crossings.card < EH.crossings.card := by
                rw [c₁.2.choose_spec]
                exact card_updateCrossings_lt H.graph c₁.1 hχ_wy
                  (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _,
                    Sym2.mem_mk_left _ _⟩)
                  (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _,
                    Sym2.mem_mk_left _ _⟩)
              omega
            have hk₂ : E₂.crossings.card ≤ k := by
              have hlt : E₂.crossings.card < EH.crossings.card := by
                rw [c₂.2.choose_spec]
                exact card_updateCrossings_lt H.graph c₂.1 hχ_yz
                  (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _,
                    Sym2.mem_mk_left _ _⟩)
                  (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _,
                    Sym2.mem_mk_left _ _⟩)
              omega
            have hk₃ : E₃.crossings.card ≤ k := by
              have hinj : Function.Injective
                  (Sym2.map (Sym2.map (Option.some : W → Option W))) :=
                Sym2.map.injective (Sym2.map.injective (Option.some_injective W))
              have hcard : E₃.crossings.card = EH.crossings.card - 1 := by
                rw [crossingGadgetEmbedding_crossings, Finset.card_image_of_injective _ hinj,
                  Finset.card_erase_of_mem hχ]
              have hpos : 0 < EH.crossings.card := Finset.card_pos.mpr hne
              omega
            let H₁ := H.contract w y c₁.1
            let H₂ := H.contract y z c₂.1
            let S₁ := splitCut w y c₁.1 (go k H₁ E₁ hk₁)
            let S₂ := splitCut y z c₂.1 (go k H₂ E₂ hk₂)
            let S₃ := restrictGadgetCut (go k H₃ E₃ hk₃)
            let v₁ := H.cutWeight S₁
            let v₂ := H.cutWeight S₂
            let v₃ := H.cutWeight S₃
            if v₁ ≥ v₂ ∧ v₁ ≥ v₃ then S₁
            else if v₂ ≥ v₃ then S₂
            else S₃
    go E.crossings.card G E le_rfl

private theorem signedMaxCutAlgo_go_isMaxCut {solver : PlanarMaxCutSolver.{u} ℤ}
    (hsolver : IsExactPlanarSolver solver) :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V ℤ)
      (E : OnePlanarEmbedding G.graph) (hk : E.crossings.card ≤ k),
      G.IsMaxCut (signedMaxCutAlgo.go solver k G E hk) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G E hk
    exact hsolver.solve_isMaxCut G _
  | succ k ih =>
    intro V _ _ G E hk
    unfold signedMaxCutAlgo.go
    split_ifs with h0
    · exact hsolver.solve_isMaxCut G _
    · classical
      let hne : E.crossings.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      let q := pickCrossingEndpoints E hne
      let v := q.1.1; let y := q.1.2.1; let w := q.1.2.2.1; let z := q.1.2.2.2
      let hχ : s(s(v, y), s(w, z)) ∈ E.crossings := q.2
      let hχ_wy : s(s(w, z), s(y, v)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap]; exact hχ
      let hχ_yz : s(s(y, v), s(z, w)) ∈ E.crossings := by
        rw [Sym2.eq_swap (a := y), Sym2.eq_swap (a := z)]; exact hχ
      let c₁ := contractEmbedding (G := G.graph) E hχ_wy
      let c₂ := contractEmbedding (G := G.graph) E hχ_yz
      let E₁ := c₁.2.choose
      let E₂ := c₂.2.choose
      let M := 1 + 6 * totalAbsWeight G
      let H₃ := crossingGadgetGraph G v y w z M
      let E₃ := crossingGadgetEmbedding G E hχ M
      have hk₁ : E₁.crossings.card ≤ k := by
        have hlt : E₁.crossings.card < E.crossings.card := by
          rw [c₁.2.choose_spec]
          exact card_updateCrossings_lt G.graph c₁.1 hχ_wy
            (mem_crossingVertices_iff.mpr ⟨s(w, z), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₂ : E₂.crossings.card ≤ k := by
        have hlt : E₂.crossings.card < E.crossings.card := by
          rw [c₂.2.choose_spec]
          exact card_updateCrossings_lt G.graph c₂.1 hχ_yz
            (mem_crossingVertices_iff.mpr ⟨s(y, v), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
            (mem_crossingVertices_iff.mpr ⟨s(z, w), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        omega
      have hk₃ : E₃.crossings.card ≤ k := by
        have hinj : Function.Injective (Sym2.map (Sym2.map (Option.some : V → Option V))) :=
          Sym2.map.injective (Sym2.map.injective (Option.some_injective V))
        have hcard : E₃.crossings.card = E.crossings.card - 1 := by
          rw [crossingGadgetEmbedding_crossings, Finset.card_image_of_injective _ hinj,
            Finset.card_erase_of_mem hχ]
        have hpos : 0 < E.crossings.card := Finset.card_pos.mpr hne
        omega
      have hmax₁ := ih (G.contract w y c₁.1) E₁ hk₁
      have hmax₂ := ih (G.contract y z c₂.1) E₂ hk₂
      have hmax₃ := ih H₃ E₃ hk₃
      set S₁ := splitCut w y c₁.1 (signedMaxCutAlgo.go solver k (G.contract w y c₁.1) E₁ hk₁)
      set S₂ := splitCut y z c₂.1 (signedMaxCutAlgo.go solver k (G.contract y z c₂.1) E₂ hk₂)
      set S₃ := restrictGadgetCut (signedMaxCutAlgo.go solver k H₃ E₃ hk₃)
      have hbound : ∀ T : Finset V, G.cutWeight T ≤ G.cutWeight S₁ ∨
          G.cutWeight T ≤ G.cutWeight S₂ ∨ G.cutWeight T ≤ G.cutWeight S₃ := by
        intro T
        by_cases hwy : w ∈ T ↔ y ∈ T
        · left
          have heq_w : (G.contract w y c₁.1).cutWeight (contractCut w y c₁.1 T) =
              G.cutWeight T := by
            rw [← lemma2_contraction G c₁.1, splitCut_contractCut c₁.1 hwy]
          rw [show G.cutWeight S₁ = (G.contract w y c₁.1).cutWeight _ from
            lemma2_contraction G c₁.1 _]
          exact heq_w ▸ hmax₁.le (contractCut w y c₁.1 T)
        · by_cases hyz : y ∈ T ↔ z ∈ T
          · right; left
            have heq_y : (G.contract y z c₂.1).cutWeight (contractCut y z c₂.1 T) =
                G.cutWeight T := by
              rw [← lemma2_contraction G c₂.1, splitCut_contractCut c₂.1 hyz]
            rw [show G.cutWeight S₂ = (G.contract y z c₂.1).cutWeight _ from
              lemma2_contraction G c₂.1 _]
            exact heq_y ▸ hmax₂.le (contractCut y z c₂.1 T)
          · right; right
            have hTwz : w ∈ T ↔ z ∈ T := by tauto
            have hTwy : w ∈ T ↔ y ∉ T := by tauto
            exact crossingGadgetGraph_spec G E hχ hmax₃ T hTwz hTwy
      rw [WeightedGraph.isMaxCut_iff]
      intro T
      change G.cutWeight T ≤ G.cutWeight
        (if G.cutWeight S₁ ≥ G.cutWeight S₂ ∧ G.cutWeight S₁ ≥ G.cutWeight S₃ then S₁
         else if G.cutWeight S₂ ≥ G.cutWeight S₃ then S₂ else S₃)
      split_ifs with h1 h2
      · rcases hbound T with hT | hT | hT
        · exact hT
        · exact hT.trans h1.1
        · exact hT.trans h1.2
      · have hv₁_lt : G.cutWeight S₁ ≤ G.cutWeight S₂ := by
          by_cases hv12 : G.cutWeight S₁ ≥ G.cutWeight S₂
          · exfalso; exact h1 ⟨hv12, h2.trans hv12⟩
          · exact le_of_not_ge hv12
        rcases hbound T with hT | hT | hT
        · exact hT.trans hv₁_lt
        · exact hT
        · exact hT.trans h2
      · have hv₂_lt : G.cutWeight S₂ ≤ G.cutWeight S₃ := le_of_not_ge h2
        have hv₁_lt : G.cutWeight S₁ ≤ G.cutWeight S₃ := by
          by_cases hv13 : G.cutWeight S₁ ≥ G.cutWeight S₃
          · exfalso; exact h1 ⟨hv₂_lt.trans hv13, hv13⟩
          · exact le_of_not_ge hv13
        rcases hbound T with hT | hT | hT
        · exact hT.trans hv₁_lt
        · exact hT.trans hv₂_lt
        · exact hT

/-- **Signed 3-branch optimality theorem**: for **arbitrary signed (`ℤ`) edge weights** (no
nonnegativity assumption), `signedMaxCutAlgo` computes a maximum cut of any finite embedded
`1`-planar graph `G` in at most `3^k` planar calls of size at most `|V| + k`. -/
theorem theorem1_signed_gadget_opt {V : Type u} [Fintype V] [DecidableEq V]
    (solver : PlanarMaxCutSolver.{u} ℤ) (hsolver : IsExactPlanarSolver solver)
    (G : WeightedGraph V ℤ) (E : OnePlanarEmbedding G.graph) :
    G.IsMaxCut (signedMaxCutAlgo solver G E) :=
  signedMaxCutAlgo_go_isMaxCut hsolver E.crossings.card G E le_rfl

end SignedGadget

/-! ### 5. Example 1 (`\label{bsp:bsp5}`) and Non-Degenerate Joint Non-Vacuity Witnesses -/

section ExamplesAndWitnesses

/-- Concrete 2-almost-planar unit-weighted graph `H` on `Fin 6` (`0=a, 1=b, 2=c, 3=d, 4=e, 5=f`)
with crossings `χ₁ = {ac, bd}` and `χ₂ = {bf, ce}` modeling Example 1 (`\label{bsp:bsp5}`,
`main.tex` lines 519–522). -/
@[expose]
def exampleGraphH : WeightedGraph (Fin 6) ℤ where
  graph := SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(3, 0), s(0, 2), s(1, 3), s(1, 4), s(5, 2), s(1, 5), s(2, 4)}
  weight u v :=
    if s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 2) ∨
       s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(5, 2) ∨ s(u, v) = s(1, 5) ∨
       s(u, v) = s(2, 4) then 1 else 0
  weight_symm u v := by fin_cases u <;> fin_cases v <;> decide
  weight_eq_zero_of_not_adj u v h := by
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.fromEdgeSet] at h ⊢

/-- Certified `2`-crossing `1`-planar embedding of `exampleGraphH` with crossings
`{ac, bd}` and `{bf, ce}`. -/
noncomputable def exampleGraphH_embedding : OnePlanarEmbedding exampleGraphH.graph where
  crossings := {s(s((0 : Fin 6), 2), s(1, 3)), s(s((1 : Fin 6), 5), s(2, 4))}
  valid := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ hχ ↦ ?_, fun χ₁ h₁ χ₂ h₂ e he₁ he₂ ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hχ
      rcases hχ with rfl | rfl
      · exact isCrossingPair_iff.mpr
          ⟨s(0, 2), s(1, 3), rfl, by simp [exampleGraphH], by simp [exampleGraphH],
            fun w ↦ by fin_cases w <;> decide⟩
      · exact isCrossingPair_iff.mpr
          ⟨s(1, 5), s(2, 4), rfl, by simp [exampleGraphH], by simp [exampleGraphH],
            fun w ↦ by fin_cases w <;> decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · exfalso
        rw [Sym2.mem_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;> exact absurd h (by decide)
      · exfalso
        rw [Sym2.mem_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;> exact absurd h (by decide)
      · rfl
  planar_planarization := by
    classical
    let X : Finset (Sym2 (Sym2 (Fin 6))) :=
      {s(s((0 : Fin 6), 2), s(1, 3)), s(s((1 : Fin 6), 5), s(2, 4))}
    let P := planarization exampleGraphH.graph X
    let χ₁ : { χ // χ ∈ X } := ⟨s(s(0, 2), s(1, 3)), by simp [X]⟩
    let χ₂ : { χ // χ ∈ X } := ⟨s(s(1, 5), s(2, 4)), by simp [X]⟩
    have hnb : ∀ (u : Fin 6) (S : Finset (Fin 6 ⊕ { χ // χ ∈ X })),
        (∀ y, P.Adj (Sum.inl u) y ↔ y ∈ S) → P.degree (Sum.inl u) = S.card := fun u S hS ↦ by
      rw [← P.card_neighborFinset_eq_degree]
      congr 1; ext y; rw [SimpleGraph.mem_neighborFinset, hS]
    have hd0 : P.degree (Sum.inl 0) = 3 := by
      rw [hnb 0 {Sum.inl 1, Sum.inl 3, Sum.inr χ₁}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;> simp [P, planarization_adj_inl_inl, exampleGraphH, X]
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hχ
          rcases hχ with rfl | rfl <;> simp [P, planarization_adj_inl_inr, χ₁]
    have hd3 : P.degree (Sum.inl 3) = 2 := by
      rw [hnb 3 {Sum.inl 0, Sum.inr χ₁}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;> simp [P, planarization_adj_inl_inl, exampleGraphH, X]
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hχ
          rcases hχ with rfl | rfl <;> simp [P, planarization_adj_inl_inr, χ₁]
    have hd4 : P.degree (Sum.inl 4) = 2 := by
      rw [hnb 4 {Sum.inl 1, Sum.inr χ₂}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;> simp [P, planarization_adj_inl_inl, exampleGraphH, X]
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hχ
          rcases hχ with rfl | rfl <;> simp [P, planarization_adj_inl_inr, χ₂]
    have hd5 : P.degree (Sum.inl 5) = 2 := by
      rw [hnb 5 {Sum.inl 2, Sum.inr χ₂}]
      · decide
      · intro y; rcases y with v | ⟨χ, hχ⟩
        · fin_cases v <;> simp [P, planarization_adj_inl_inl, exampleGraphH, X]
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hχ
          rcases hχ with rfl | rfl <;> simp [P, planarization_adj_inl_inr, χ₂]
    refine isTopologicallyPlanar_of_few_high_degree P ?_ ?_
    · have hsub : (Finset.univ.filter fun x ↦ 4 ≤ P.degree x) ⊆
          {Sum.inl 1, Sum.inl 2, Sum.inr χ₁, Sum.inr χ₂} := by
        intro x hx
        have h4 : 4 ≤ P.degree x := (Finset.mem_filter.mp hx).2
        rcases x with u | ⟨χ, hχ⟩
        · fin_cases u
          · change 4 ≤ P.degree (Sum.inl 0) at h4; omega
          · simp
          · simp
          · change 4 ≤ P.degree (Sum.inl 3) at h4; omega
          · change 4 ≤ P.degree (Sum.inl 4) at h4; omega
          · change 4 ≤ P.degree (Sum.inl 5) at h4; omega
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hχ
          rcases hχ with rfl | rfl <;> simp [χ₁, χ₂]
      exact (Finset.card_le_card hsub).trans_lt (by decide)
    · have hsub : (Finset.univ.filter fun x ↦ 3 ≤ P.degree x) ⊆
          {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr χ₁, Sum.inr χ₂} := by
        intro x hx
        have h3 : 3 ≤ P.degree x := (Finset.mem_filter.mp hx).2
        rcases x with u | ⟨χ, hχ⟩
        · fin_cases u
          · simp
          · simp
          · simp
          · change 3 ≤ P.degree (Sum.inl 3) at h3; omega
          · change 3 ≤ P.degree (Sum.inl 4) at h3; omega
          · change 3 ≤ P.degree (Sum.inl 5) at h3; omega
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hχ
          rcases hχ with rfl | rfl <;> simp [χ₁, χ₂]
      exact (Finset.card_le_card hsub).trans_lt (by decide)

/-- **Example 1 verification** (`\label{bsp:bsp5}`): `exampleGraphH` is a `2`-almost-planar graph
with nonnegative unit weights, its maximum cut value is `7` (attained by `{a, e, f} = {0, 4, 5}`
with `c = 2` and `d = 3` on the same side, transferring through `H / cd`), and `maxCutAlgo`
returns an exact maximum cut of value `7` for every exact planar solver. -/
theorem example1_maxCut (solver : PlanarMaxCutSolver.{0} ℤ)
    (hsolver : IsExactPlanarSolver solver) :
    exampleGraphH_embedding.crossings.card = 2 ∧
      exampleGraphH.NonnegWeights ∧
      exampleGraphH.IsMaxCut (maxCutAlgo solver exampleGraphH exampleGraphH_embedding) ∧
      exampleGraphH.cutWeight (maxCutAlgo solver exampleGraphH exampleGraphH_embedding) = 7 := by
  have hnn : exampleGraphH.NonnegWeights :=
    WeightedGraph.nonnegWeights_iff.mpr fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
  have hcard : exampleGraphH_embedding.crossings.card = 2 := by
    change ({s(s((0 : Fin 6), 2), s(1, 3)), s(s((1 : Fin 6), 5), s(2, 4))} :
      Finset (Sym2 (Sym2 (Fin 6)))).card = 2
    decide
  have hmax_algo := theorem1_opt solver hsolver exampleGraphH hnn exampleGraphH_embedding
  have hopt7 : exampleGraphH.cutWeight ({0, 4, 5} : Finset (Fin 6)) = 7 := by decide
  have hle7 : ∀ T : Finset (Fin 6), exampleGraphH.cutWeight T ≤ 7 := by decide
  have hval : exampleGraphH.cutWeight
      (maxCutAlgo solver exampleGraphH exampleGraphH_embedding) = 7 :=
    le_antisymm (hle7 _) (hopt7 ▸ hmax_algo.le {0, 4, 5})
  exact ⟨hcard, hnn, hmax_algo, hval⟩

/-- Unit-weighted complete graph `K₅` on `Fin 5`: non-planar, `1`-planar, nonnegative weights. -/
@[expose]
def unitCompleteGraphFin5 : WeightedGraph (Fin 5) ℤ where
  graph := completeGraph (Fin 5)
  weight u v := if u = v then 0 else 1
  weight_symm u v := by by_cases h : u = v <;> simp [h, eq_comm]
  weight_eq_zero_of_not_adj u v h := by
    simp only [SimpleGraph.top_adj, not_not] at h
    simp [h]

/-- **Joint non-vacuity witness for Theorem 1 on `K₅`**: `unitCompleteGraphFin5` is genuinely
non-planar (`¬ (completeGraph (Fin 5)).IsTopologicallyPlanar`), admits a `1`-planar embedding with
at least one crossing (`onePlanarEmbedding_completeGraph_fin5`), satisfies `NonnegWeights`, and
`maxCutAlgo` computes a maximum cut of value `6` for every exact planar solver. -/
theorem theorem1_nonvacuity_k5 (solver : PlanarMaxCutSolver.{0} ℤ)
    (hsolver : IsExactPlanarSolver solver) :
    ¬ unitCompleteGraphFin5.graph.IsTopologicallyPlanar ∧
      1 ≤ onePlanarEmbedding_completeGraph_fin5.crossings.card ∧
      unitCompleteGraphFin5.NonnegWeights ∧
      unitCompleteGraphFin5.IsMaxCut
        (maxCutAlgo solver unitCompleteGraphFin5 onePlanarEmbedding_completeGraph_fin5) ∧
      unitCompleteGraphFin5.cutWeight
        (maxCutAlgo solver unitCompleteGraphFin5 onePlanarEmbedding_completeGraph_fin5) = 6 := by
  have hnotplan : ¬ unitCompleteGraphFin5.graph.IsTopologicallyPlanar := by
    intro hplan
    have heul := hplan.ncard_edgeSet_add_six_le (by simp)
    have he10 : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
      rw [← SimpleGraph.coe_edgeFinset (completeGraph (Fin 5)), Set.ncard_coe_finset]
      decide
    change (completeGraph (Fin 5)).edgeSet.ncard + 6 ≤ 3 * Nat.card (Fin 5) at heul
    rw [he10, Nat.card_eq_fintype_card, Fintype.card_fin] at heul
    omega
  have hpos : 1 ≤ onePlanarEmbedding_completeGraph_fin5.crossings.card := by
    by_contra hlt
    have h0 : onePlanarEmbedding_completeGraph_fin5.crossings = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    exact hnotplan (onePlanarEmbedding_completeGraph_fin5.isTopologicallyPlanar_of_empty h0)
  have hnn : unitCompleteGraphFin5.NonnegWeights :=
    WeightedGraph.nonnegWeights_iff.mpr fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
  have hmax := theorem1_opt solver hsolver unitCompleteGraphFin5 hnn
    onePlanarEmbedding_completeGraph_fin5
  have hopt6 : unitCompleteGraphFin5.cutWeight ({0, 1} : Finset (Fin 5)) = 6 := by decide
  have hle6 : ∀ T : Finset (Fin 5), unitCompleteGraphFin5.cutWeight T ≤ 6 := by decide
  have hval : unitCompleteGraphFin5.cutWeight
      (maxCutAlgo solver unitCompleteGraphFin5 onePlanarEmbedding_completeGraph_fin5) = 6 :=
    le_antisymm (hle6 _) (hopt6 ▸ hmax.le {0, 1})
  exact ⟨hnotplan, hpos, hnn, hmax, hval⟩

/-- On the signed counterexample `signedCounterexampleK4Sym`, `signedMaxCutAlgo` recovers the true
maximum cut of value `+1`, whereas unrepaired `maxCutAlgo` fails. -/
theorem theorem1_signed_gadget_on_k4_counterexample (solver : PlanarMaxCutSolver.{0} ℤ)
    (hsolver : IsExactPlanarSolver solver) :
    signedCounterexampleK4Sym.IsMaxCut
        (signedMaxCutAlgo solver signedCounterexampleK4Sym onePlanarEmbedding_completeGraph_fin4) ∧
      signedCounterexampleK4Sym.cutWeight
        (signedMaxCutAlgo solver signedCounterexampleK4Sym
          onePlanarEmbedding_completeGraph_fin4) = 1 := by
  have hmax := theorem1_signed_gadget_opt solver hsolver signedCounterexampleK4Sym
    onePlanarEmbedding_completeGraph_fin4
  have hopt1 : signedCounterexampleK4Sym.cutWeight ({0, 2} : Finset (Fin 4)) = 1 := by decide
  have hle1 : ∀ T : Finset (Fin 4), signedCounterexampleK4Sym.cutWeight T ≤ 1 := by decide
  exact ⟨hmax, le_antisymm (hle1 _) (hopt1 ▸ hmax.le {0, 2})⟩

end ExamplesAndWitnesses

end Papers.arxiv_1803_10983
