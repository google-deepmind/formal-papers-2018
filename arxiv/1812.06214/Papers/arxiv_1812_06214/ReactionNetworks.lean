module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu,
   "An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible
   systems", arXiv:1812.06214v4, https://arxiv.org/abs/1812.06214. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Euclidean Chemical Reaction Networks, Reversibility, and Deficiency

This module formalizes the combinatorial and linear-algebraic foundations of Euclidean-embedded
chemical reaction networks from Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient
Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems*
(`arXiv:1812.06214v4`):

1. **Euclidean-embedded reaction networks**: finite loopless directed graphs `G = (V_G, E_G)` in
   `ℝⁿ`, source/product complexes, reaction vectors `y' - y ∈ ℝⁿ`, stoichiometric subspaces
   `S ≤ ℝⁿ`, positive compatibility classes `(x₀ + S)_>`, and stoichiometric rank `s = dim_ℝ S`.
2. **Digraph bridge, reversibility, and weak reversibility**: canonical bridge `G.toDigraph` to
   `Digraph G.complexes`, `G.IsReversible`, and `G.IsWeaklyReversible` with its characterizations
   via induced strong connectivity on weakly connected components, reverse reaction paths, and
   oriented reaction cycles, plus source/product equivalence under weak reversibility.
3. **Linkage classes and network deficiency**: linkage-class count `ℓ_G = |WCC(G)|`, the complex
   matrix map `Y` and incidence map `I_G` with `im(Y ∘ I_G) = S` and `dim(im I_G) + ℓ_G = |V_G|`,
   bound `s + ℓ_G ≤ |V_G|`, deficiency `δ_G = |V_G| - ℓ_G - s`, and `δ_G = dim(ker Y ∩ im I_G)`.
4. **Planar benchmark networks**: the 6-complex Lotka–Volterra network and the square-based
   networks `G`, `G'`, and `G*` in `ℝ²`, verifying their complex/reaction counts, full
   stoichiometric subspaces, reversibility/weak-reversibility classifications, and deficiencies.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

- `ReactionNetwork`, `ReactionNetwork.sourceComplexes`, `ReactionNetwork.productComplexes`,
  `ReactionNetwork.reactionVector`, `ReactionNetwork.stoichiometricSubspace`,
  `ReactionNetwork.stoichiometricClass`, `ReactionNetwork.stoichiometricRank`
- `ReactionNetwork.toDigraph`, `ReactionNetwork.IsReversible`,
  `ReactionNetwork.isSymmetric_toDigraph_iff`, `ReactionNetwork.IsWeaklyReversible`,
  `ReactionNetwork.isWeaklyReversible_iff_induce_wcc_isStronglyConnected`,
  `ReactionNetwork.isWeaklyReversible_iff_forall_reaction_reflTransGen`,
  `ReactionNetwork.isWeaklyReversible_iff_forall_reaction_cycle`,
  `ReactionNetwork.IsReversible.isWeaklyReversible`,
  `ReactionNetwork.IsWeaklyReversible.mem_sourceComplexes_iff_mem_productComplexes`,
  `ReactionNetwork.IsWeaklyReversible.not_mem_reactions_right_of_not_mem_sourceComplexes`
- `ReactionNetwork.numLinkageClasses`, `ReactionNetwork.complexMatrixMap`,
  `ReactionNetwork.incidenceMap`, `ReactionNetwork.range_complexMatrixMap_comp_incidenceMap`,
  `ReactionNetwork.finrank_range_incidenceMap`,
  `ReactionNetwork.stoichiometricRank_add_numLinkageClasses_le_card_complexes`,
  `ReactionNetwork.deficiency`, `ReactionNetwork.natCast_deficiency`,
  `ReactionNetwork.deficiency_eq_finrank_ker_inf_range`
- `ReactionNetwork.lotkaVolterraNetwork`, `ReactionNetwork.sqY1`, `ReactionNetwork.sqY2`,
  `ReactionNetwork.sqY3`, `ReactionNetwork.sqY4`, `ReactionNetwork.sqY5`, `ReactionNetwork.sqY6`,
  `ReactionNetwork.twoTargetSquareNetwork`, `ReactionNetwork.reversibleCompleteFourNetwork`,
  `ReactionNetwork.twoTargetWeaklyReversibleNetwork`

## Source correspondence (`arXiv:1812.06214v4`)

- Section 2 (Definition 2.1): `ReactionNetwork`, `sourceComplexes`, `productComplexes`,
  `reactionVector`, `stoichiometricSubspace`, `stoichiometricClass`, `stoichiometricRank`,
  `toDigraph`, `IsReversible`, `IsWeaklyReversible`.
- Section 2 (Examples 2.2 and 2.3, Figures 1 and 2): `lotkaVolterraNetwork`, `sqY1`–`sqY6`,
  `twoTargetSquareNetwork`, `reversibleCompleteFourNetwork`, and
  `twoTargetWeaklyReversibleNetwork`.
- Section 4.1 (Definition 4.11, Eq. (16)): `numLinkageClasses`, `complexMatrixMap`,
  `incidenceMap`, `range_complexMatrixMap_comp_incidenceMap`, `finrank_range_incidenceMap`,
  `deficiency`, `natCast_deficiency`, and `deficiency_eq_finrank_ker_inf_range`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset Function Relation

/-- A chemical reaction network `(V_G, E_G)` embedded in `ℝⁿ`, consisting of a finite set of
reaction complexes `V_G ⊆ ℝⁿ` and a finite loopless set of directed reactions `E_G ⊆ V_G × V_G`. -/
@[ext]
structure ReactionNetwork (n : ℕ) where
  /-- Finite set `V_G ⊆ ℝⁿ` of reaction complexes (vertices). -/
  complexes : Finset (Fin n → ℝ)
  /-- Finite set `E_G ⊆ V_G × V_G` of directed reactions (edges). -/
  reactions : Finset ((Fin n → ℝ) × (Fin n → ℝ))
  /-- Every reaction has both source and product complexes in `complexes`. -/
  reactions_subset : ∀ ⦃e : (Fin n → ℝ) × (Fin n → ℝ)⦄,
    e ∈ reactions → e.1 ∈ complexes ∧ e.2 ∈ complexes
  /-- Reaction networks have no self-loops (`(y, y) ∉ E_G`). -/
  loopless : ∀ y : Fin n → ℝ, (y, y) ∉ reactions

namespace ReactionNetwork

section Basic
variable {n : ℕ}

/-- The source complex of any reaction in `G` belongs to `G.complexes`. -/
theorem fst_mem_complexes {G : ReactionNetwork n} {e : (Fin n → ℝ) × (Fin n → ℝ)}
    (he : e ∈ G.reactions) : e.1 ∈ G.complexes := (G.reactions_subset he).1

/-- The product complex of any reaction in `G` belongs to `G.complexes`. -/
theorem snd_mem_complexes {G : ReactionNetwork n} {e : (Fin n → ℝ) × (Fin n → ℝ)}
    (he : e ∈ G.reactions) : e.2 ∈ G.complexes := (G.reactions_subset he).2

/-- No complex has a self-loop reaction `(y, y)` in `G`. -/
@[simp] theorem not_mem_reactions_self (G : ReactionNetwork n) (y : Fin n → ℝ) :
    (y, y) ∉ G.reactions := G.loopless y

/-- The source and product complexes of any reaction in `G` are distinct. -/
theorem ne_of_mem_reactions {G : ReactionNetwork n} {y y' : Fin n → ℝ}
    (h : (y, y') ∈ G.reactions) : y ≠ y' := fun heq ↦ G.loopless y (heq ▸ h)

/-- The finite set `V_s ⊆ V_G` of source complexes of `G`, i.e., complexes from which at least one
reaction originates. -/
@[expose] noncomputable def sourceComplexes (G : ReactionNetwork n) : Finset (Fin n → ℝ) := by
  classical exact G.reactions.image Prod.fst
lemma sourceComplexes_def (G : ReactionNetwork n) :
    (G.sourceComplexes : Set (Fin n → ℝ)) = {y | ∃ y', (y, y') ∈ G.reactions} := by
  classical ext y; simp [sourceComplexes]
@[simp, grind =] theorem mem_sourceComplexes {G : ReactionNetwork n} {y : Fin n → ℝ} :
    y ∈ G.sourceComplexes ↔ ∃ y', (y, y') ∈ G.reactions := by
  classical simp [sourceComplexes]

/-- Every source complex of `G` belongs to `G.complexes`. -/
theorem sourceComplexes_subset_complexes (G : ReactionNetwork n) :
    G.sourceComplexes ⊆ G.complexes := fun _ hy ↦
  let ⟨_, hy'⟩ := mem_sourceComplexes.mp hy; G.fst_mem_complexes hy'

/-- If `y` is not a source complex of `G`, no reaction in `G` originates at `y`. -/
theorem not_mem_reactions_left_of_not_mem_sourceComplexes {G : ReactionNetwork n} {y : Fin n → ℝ}
    (hy : y ∉ G.sourceComplexes) (z : Fin n → ℝ) : (y, z) ∉ G.reactions :=
  fun hyz ↦ hy (mem_sourceComplexes.mpr ⟨z, hyz⟩)

/-- The finite set of product complexes of `G`, i.e., complexes at which at least one reaction
terminates. -/
@[expose] noncomputable def productComplexes (G : ReactionNetwork n) : Finset (Fin n → ℝ) := by
  classical exact G.reactions.image Prod.snd
lemma productComplexes_def (G : ReactionNetwork n) :
    (G.productComplexes : Set (Fin n → ℝ)) = {y' | ∃ y, (y, y') ∈ G.reactions} := by
  classical ext y'; simp [productComplexes]
@[simp, grind =] theorem mem_productComplexes {G : ReactionNetwork n} {y' : Fin n → ℝ} :
    y' ∈ G.productComplexes ↔ ∃ y, (y, y') ∈ G.reactions := by
  classical simp [productComplexes]

/-- Every product complex of `G` belongs to `G.complexes`. -/
theorem productComplexes_subset_complexes (G : ReactionNetwork n) :
    G.productComplexes ⊆ G.complexes := fun _ hy' ↦
  let ⟨_, hy⟩ := mem_productComplexes.mp hy'; G.snd_mem_complexes hy

/-- The reaction vector `y' - y ∈ ℝⁿ` associated to an ordered pair `e = (y, y')` of complexes. -/
@[expose] def reactionVector (e : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ := e.2 - e.1
lemma reactionVector_def (e : (Fin n → ℝ) × (Fin n → ℝ)) : reactionVector e = e.2 - e.1 := rfl
@[simp, grind =] theorem reactionVector_mk (y y' : Fin n → ℝ) :
    reactionVector (y, y') = y' - y := rfl

/-- The stoichiometric subspace `S = span_ℝ {y' - y | (y, y') ∈ E_G} ≤ ℝⁿ` spanned by the reaction
vectors of `G`. -/
@[expose] def stoichiometricSubspace (G : ReactionNetwork n) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ e ∈ G.reactions, e.2 - e.1 = v}
lemma stoichiometricSubspace_def (G : ReactionNetwork n) :
    G.stoichiometricSubspace = Submodule.span ℝ {v | ∃ e ∈ G.reactions, e.2 - e.1 = v} := rfl

/-- The reaction vector `y' - y` of any reaction `(y, y') ∈ G.reactions` lies in the stoichiometric
subspace of `G`. -/
theorem sub_mem_stoichiometricSubspace_of_mem_reactions {G : ReactionNetwork n}
    {y y' : Fin n → ℝ} (h : (y, y') ∈ G.reactions) :
    y' - y ∈ G.stoichiometricSubspace := Submodule.subset_span ⟨(y, y'), h, rfl⟩

/-- The reaction vector of any reaction `e ∈ G.reactions` lies in `G.stoichiometricSubspace`. -/
theorem reactionVector_mem_stoichiometricSubspace {G : ReactionNetwork n}
    {e : (Fin n → ℝ) × (Fin n → ℝ)} (he : e ∈ G.reactions) :
    reactionVector e ∈ G.stoichiometricSubspace := Submodule.subset_span ⟨e, he, rfl⟩

/-- The positive stoichiometric compatibility class `(x₀ + S)_> = (x₀ + S) ∩ ℝⁿ_{>0}` of a
concentration vector `x₀ ∈ ℝⁿ`. -/
@[expose] def stoichiometricClass (G : ReactionNetwork n) (x₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x - x₀ ∈ G.stoichiometricSubspace ∧ ∀ i, 0 < x i}
lemma stoichiometricClass_def (G : ReactionNetwork n) (x₀ : Fin n → ℝ) :
    G.stoichiometricClass x₀ = {x | x - x₀ ∈ G.stoichiometricSubspace ∧ ∀ i, 0 < x i} := rfl
@[simp, grind =] theorem mem_stoichiometricClass {G : ReactionNetwork n} {x₀ x : Fin n → ℝ} :
    x ∈ G.stoichiometricClass x₀ ↔ x - x₀ ∈ G.stoichiometricSubspace ∧ ∀ i, 0 < x i := .rfl

/-- When `G.stoichiometricSubspace = ⊤`, every stoichiometric compatibility class equals the
strictly positive orthant `ℝⁿ_{>0}`. -/
theorem stoichiometricClass_eq_posOrthant_of_stoichiometricSubspace_eq_top {G : ReactionNetwork n}
    (hS : G.stoichiometricSubspace = ⊤) (x₀ : Fin n → ℝ) :
    G.stoichiometricClass x₀ = {x | ∀ i, 0 < x i} := by ext x; simp [hS]

/-- The stoichiometric rank `s = dim_ℝ S` of `G`, defined as the dimension of
`G.stoichiometricSubspace`. -/
@[expose] noncomputable def stoichiometricRank (G : ReactionNetwork n) : ℕ :=
  Module.finrank ℝ G.stoichiometricSubspace
lemma stoichiometricRank_def (G : ReactionNetwork n) :
    G.stoichiometricRank = Module.finrank ℝ G.stoichiometricSubspace := rfl

/-- The stoichiometric rank of a reaction network in `ℝⁿ` is at most `n`. -/
theorem stoichiometricRank_le (G : ReactionNetwork n) : G.stoichiometricRank ≤ n := by
  simpa [stoichiometricRank_def] using Submodule.finrank_le G.stoichiometricSubspace

/-- When `G.stoichiometricSubspace = ⊤`, the stoichiometric rank of `G` equals `n`. -/
theorem stoichiometricRank_eq_of_stoichiometricSubspace_eq_top {G : ReactionNetwork n}
    (hS : G.stoichiometricSubspace = ⊤) : G.stoichiometricRank = n := by
  rw [stoichiometricRank_def, hS, finrank_top, Module.finrank_pi]; simp

end Basic

section DigraphAndReversibility
variable {n : ℕ}

/-- The underlying directed graph of `G` on the vertex subtype `G.complexes`, with an arc `(u, v)`
whenever `(u.1, v.1) ∈ G.reactions`. -/
@[expose] def toDigraph (G : ReactionNetwork n) : Digraph G.complexes where
  Adj u v := (u.1, v.1) ∈ G.reactions
lemma toDigraph_def (G : ReactionNetwork n) :
    G.toDigraph = ⟨fun u v ↦ (u.1, v.1) ∈ G.reactions⟩ := rfl
@[simp, grind =] theorem toDigraph_adj {G : ReactionNetwork n} {u v : G.complexes} :
    G.toDigraph.Adj u v ↔ (u.1, v.1) ∈ G.reactions := .rfl

/-- The underlying digraph of any reaction network is loopless. -/
theorem isLoopless_toDigraph (G : ReactionNetwork n) : G.toDigraph.IsLoopless :=
  fun u hu ↦ G.loopless u.1 hu

private lemma reflTransGen_toDigraph_iff {G : ReactionNetwork n} {u v : G.complexes} :
    ReflTransGen G.toDigraph.Adj u v ↔
      ReflTransGen (fun a b ↦ (a, b) ∈ G.reactions) u.1 v.1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail hxy
  · have hlift : ∀ {a b : Fin n → ℝ},
        ReflTransGen (fun x y ↦ (x, y) ∈ G.reactions) a b →
          (ha : a ∈ G.complexes) → (hb : b ∈ G.complexes) →
          ReflTransGen G.toDigraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _; exact .refl
      | @tail x y _ hxy ih => intro ha _; exact (ih ha (G.fst_mem_complexes hxy)).tail hxy
    exact fun h ↦ hlift h u.2 v.2

/-- A reaction network `G` is reversible if `(y', y) ∈ G.reactions` whenever
`(y, y') ∈ G.reactions`. -/
@[expose] def IsReversible (G : ReactionNetwork n) : Prop :=
  ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ G.reactions → (y', y) ∈ G.reactions
lemma isReversible_def (G : ReactionNetwork n) :
    G.IsReversible = ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ G.reactions → (y', y) ∈ G.reactions := rfl
@[simp, grind =] theorem isReversible_iff {G : ReactionNetwork n} :
    G.IsReversible ↔ ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ G.reactions → (y', y) ∈ G.reactions := .rfl

/-- Reversibility flips any directed reaction `(y, y') ∈ G.reactions` into `(y', y) ∈ G.reactions`.
-/
theorem IsReversible.symm {G : ReactionNetwork n} (h : G.IsReversible) {y y' : Fin n → ℝ}
    (hy : (y, y') ∈ G.reactions) : (y', y) ∈ G.reactions := h hy

/-- In a reversible reaction network, `(y, y') ∈ G.reactions` iff `(y', y) ∈ G.reactions`. -/
theorem IsReversible.mem_reactions_comm {G : ReactionNetwork n} (h : G.IsReversible)
    {y y' : Fin n → ℝ} : (y, y') ∈ G.reactions ↔ (y', y) ∈ G.reactions :=
  ⟨fun hy ↦ h hy, fun hy ↦ h hy⟩

/-- The underlying digraph `G.toDigraph` is symmetric if and only if `G` is reversible. -/
@[simp] theorem isSymmetric_toDigraph_iff {G : ReactionNetwork n} :
    G.toDigraph.IsSymmetric ↔ G.IsReversible := by
  refine ⟨fun h y y' hy ↦ ?_, fun h _ _ huv ↦ h huv⟩
  exact h (u := ⟨y, G.fst_mem_complexes hy⟩) (v := ⟨y', G.snd_mem_complexes hy⟩) hy

/-- A reaction network `G` is weakly reversible if any two complexes in the same weakly connected
component of `G.toDigraph` are connected by a directed reaction path. -/
@[expose] def IsWeaklyReversible (G : ReactionNetwork n) : Prop :=
  ∀ u v : G.complexes, G.toDigraph.toWCC u = G.toDigraph.toWCC v →
    ReflTransGen G.toDigraph.Adj u v
lemma isWeaklyReversible_def (G : ReactionNetwork n) :
    G.IsWeaklyReversible = ∀ u v : G.complexes, G.toDigraph.toWCC u = G.toDigraph.toWCC v →
      ReflTransGen G.toDigraph.Adj u v := rfl

/-- A reaction network `G` is weakly reversible if and only if every weakly connected component of
`G.toDigraph` induces a strongly connected subdigraph. -/
theorem isWeaklyReversible_iff_induce_wcc_isStronglyConnected {G : ReactionNetwork n} :
    G.IsWeaklyReversible ↔
      ∀ C : G.toDigraph.WCC, (G.toDigraph.induce C.carrier).IsStronglyConnected := by
  constructor
  · intro h C u v
    have hpath : ∀ {x : G.complexes}, ReflTransGen G.toDigraph.Adj u.1 x →
        (hx : x ∈ C.carrier) → ReflTransGen (G.toDigraph.induce C.carrier).Adj u ⟨x, hx⟩ := by
      intro x hux
      induction hux with
      | refl => intro _; exact .refl
      | @tail y z huy hyz ih =>
        intro _
        exact (ih ((Digraph.toWCC_eq_of_reflTransGen huy).symm.trans u.2)).tail
          (Digraph.induce_adj.mpr hyz)
    exact hpath (h u.1 v.1 (u.2.trans v.2.symm)) v.2
  · intro h u v hwcc
    have hin : ReflTransGen (G.toDigraph.induce (G.toDigraph.toWCC v).carrier).Adj
        ⟨u, hwcc⟩ ⟨v, rfl⟩ := h (G.toDigraph.toWCC v) ⟨u, hwcc⟩ ⟨v, rfl⟩
    have hproj : ∀ {a b : (G.toDigraph.toWCC v).carrier},
        ReflTransGen (G.toDigraph.induce (G.toDigraph.toWCC v).carrier).Adj a b →
          ReflTransGen G.toDigraph.Adj a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hxy ih => exact ih.tail (Digraph.induce_adj.mp hxy)
    exact hproj hin

/-- A reaction network `G` is weakly reversible if and only if for every reaction
`(y, y') ∈ G.reactions`, there is a directed reaction path from `y'` back to `y`. -/
theorem isWeaklyReversible_iff_forall_reaction_reflTransGen {G : ReactionNetwork n} :
    G.IsWeaklyReversible ↔
      ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ G.reactions →
        ReflTransGen (fun a b ↦ (a, b) ∈ G.reactions) y' y := by
  constructor
  · intro h y y' hy
    let u : G.complexes := ⟨y, G.fst_mem_complexes hy⟩
    let v : G.complexes := ⟨y', G.snd_mem_complexes hy⟩
    exact reflTransGen_toDigraph_iff.mp (h v u (Digraph.toWCC_eq_of_adj hy).symm)
  · intro h u v hwcc
    have hreach := Digraph.toWCC_eq_iff_reachable.mp hwcc
    clear hwcc
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact .refl
    | @cons a b _ hadj _ ih =>
      rcases hadj.2 with hab | hba
      · exact .head hab ih
      · exact (reflTransGen_toDigraph_iff.mpr (h hba)).trans ih

/-- A reaction network `G` is weakly reversible if and only if every reaction
`(y, y') ∈ G.reactions` lies on an oriented reaction cycle returning from `y'` to `y`. -/
theorem isWeaklyReversible_iff_forall_reaction_cycle {G : ReactionNetwork n} :
    G.IsWeaklyReversible ↔
      ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ G.reactions →
        TransGen (fun a b ↦ (a, b) ∈ G.reactions) y y ∧
          ReflTransGen (fun a b ↦ (a, b) ∈ G.reactions) y' y := by
  rw [isWeaklyReversible_iff_forall_reaction_reflTransGen]
  refine ⟨fun h y y' hy ↦ ⟨TransGen.head' hy (h hy), h hy⟩, fun h y y' hy ↦ (h hy).2⟩

/-- Every reversible reaction network is weakly reversible. -/
theorem IsReversible.isWeaklyReversible {G : ReactionNetwork n} (h : G.IsReversible) :
    G.IsWeaklyReversible :=
  isWeaklyReversible_iff_forall_reaction_reflTransGen.mpr fun _ _ hy ↦ .single (h hy)

/-- In a weakly reversible reaction network, a complex is a source complex if and only if it is a
product complex. -/
theorem IsWeaklyReversible.mem_sourceComplexes_iff_mem_productComplexes {G : ReactionNetwork n}
    (h : G.IsWeaklyReversible) {y : Fin n → ℝ} :
    y ∈ G.sourceComplexes ↔ y ∈ G.productComplexes := by
  rw [mem_sourceComplexes, mem_productComplexes]
  constructor
  · rintro ⟨y', hy⟩
    cases isWeaklyReversible_iff_forall_reaction_reflTransGen.mp h hy with
    | refl => exact (G.ne_of_mem_reactions hy rfl).elim
    | @tail z _ _ hzy => exact ⟨z, hzy⟩
  · rintro ⟨z, hzy⟩
    cases ReflTransGen.cases_head
        (isWeaklyReversible_iff_forall_reaction_reflTransGen.mp h hzy) with
    | inl heq => exact (G.ne_of_mem_reactions hzy heq.symm).elim
    | inr hstep => obtain ⟨w, hyw, _⟩ := hstep; exact ⟨w, hyw⟩

/-- In a weakly reversible reaction network, any complex `y ∉ G.sourceComplexes` has no incoming
reactions `(z, y) ∈ G.reactions` (so `y` is isolated in `G`). -/
theorem IsWeaklyReversible.not_mem_reactions_right_of_not_mem_sourceComplexes
    {G : ReactionNetwork n} (h : G.IsWeaklyReversible) {y : Fin n → ℝ}
    (hy : y ∉ G.sourceComplexes) (z : Fin n → ℝ) : (z, y) ∉ G.reactions :=
  fun hzy ↦
    hy (h.mem_sourceComplexes_iff_mem_productComplexes.mpr (mem_productComplexes.mpr ⟨z, hzy⟩))

end DigraphAndReversibility

section Deficiency
variable {n : ℕ}

instance (G : ReactionNetwork n) : Finite G.toDigraph.WCC :=
  Finite.of_surjective G.toDigraph.toWCC G.toDigraph.toWCC_surjective

/-- The number `ℓ_G` of linkage classes (weakly connected components) of `G`. -/
@[expose]
noncomputable def numLinkageClasses (G : ReactionNetwork n) : ℕ := Nat.card G.toDigraph.WCC
lemma numLinkageClasses_def (G : ReactionNetwork n) :
    G.numLinkageClasses = Nat.card G.toDigraph.WCC := rfl

/-- If every complex in `G` lies in the same weakly connected component as `u₀`, then `G` has
exactly `1` linkage class. -/
theorem numLinkageClasses_eq_one_of_forall_toWCC_eq {G : ReactionNetwork n} (u₀ : G.complexes)
    (h : ∀ u : G.complexes, G.toDigraph.toWCC u = G.toDigraph.toWCC u₀) :
    G.numLinkageClasses = 1 := by
  have huniq : Unique G.toDigraph.WCC :=
    { default := G.toDigraph.toWCC u₀
      uniq := fun W ↦ by obtain ⟨u, rfl⟩ := G.toDigraph.toWCC_surjective W; exact h u }
  exact Nat.card_unique

/-- The complex matrix linear map `Y : ℝ^{V_G} →ₗ[ℝ] ℝⁿ` sending `f` to `∑_{u ∈ V_G} f(u) • u`. -/
@[expose] noncomputable def complexMatrixMap (G : ReactionNetwork n) :
    (G.complexes → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f := ∑ u : G.complexes, f u • u.1
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_smul, Finset.smul_sum]
lemma complexMatrixMap_def (G : ReactionNetwork n) (f : G.complexes → ℝ) :
    G.complexMatrixMap f = ∑ u : G.complexes, f u • u.1 := rfl
@[simp, grind =] theorem complexMatrixMap_apply (G : ReactionNetwork n) (f : G.complexes → ℝ) :
    G.complexMatrixMap f = ∑ u : G.complexes, f u • u.1 := rfl

/-- The incidence linear map `I_G : ℝ^{E_G} →ₗ[ℝ] ℝ^{V_G}` sending each reaction weight vector `w`
to `∑_{e = (y, y') ∈ E_G} w(e) • (e_{y'} - e_y)`. -/
@[expose] noncomputable def incidenceMap (G : ReactionNetwork n) :
    (G.reactions → ℝ) →ₗ[ℝ] (G.complexes → ℝ) := by
  classical
  exact
    { toFun := fun w ↦ ∑ e : G.reactions,
        w e • (Pi.single ⟨e.1.2, G.snd_mem_complexes e.2⟩ (1 : ℝ) -
          Pi.single ⟨e.1.1, G.fst_mem_complexes e.2⟩ (1 : ℝ))
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }

/-- Composing `G.complexMatrixMap` with `G.incidenceMap` sends a reaction weight vector `w` to the
weighted reaction-vector sum `∑_{e = (y, y') ∈ E_G} w(e) • (y' - y)`. -/
theorem complexMatrixMap_incidenceMap (G : ReactionNetwork n) (w : G.reactions → ℝ) :
    G.complexMatrixMap (G.incidenceMap w) = ∑ e : G.reactions, w e • (e.1.2 - e.1.1) := by
  unfold incidenceMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, map_sub]
  simp [complexMatrixMap_apply, Pi.single_apply]

/-- The image of the composite linear map `Y ∘ I_G` equals the stoichiometric subspace `S` of `G`.
-/
theorem range_complexMatrixMap_comp_incidenceMap (G : ReactionNetwork n) :
    LinearMap.range (G.complexMatrixMap.comp G.incidenceMap) = G.stoichiometricSubspace := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.comp_apply, complexMatrixMap_incidenceMap]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.smul_mem _ (w e) (G.sub_mem_stoichiometricSubspace_of_mem_reactions e.2)
  · rw [stoichiometricSubspace_def, Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    refine ⟨Pi.single ⟨e, he⟩ (1 : ℝ), ?_⟩
    rw [LinearMap.comp_apply, complexMatrixMap_incidenceMap]
    simp [Pi.single_apply]

private noncomputable def coboundaryMap (G : ReactionNetwork n) :
    (G.complexes → ℝ) →ₗ[ℝ] (G.reactions → ℝ) where
  toFun f e := f ⟨e.1.2, G.snd_mem_complexes e.2⟩ - f ⟨e.1.1, G.fst_mem_complexes e.2⟩
  map_add' f g := by ext e; simp [add_sub_add_comm]
  map_smul' c f := by ext e; simp [mul_sub]

private lemma sum_incidenceMap_mul_eq_sum_mul_coboundaryMap (G : ReactionNetwork n)
    (w : G.reactions → ℝ) (f : G.complexes → ℝ) :
    ∑ u : G.complexes, G.incidenceMap w u * f u =
      ∑ e : G.reactions, w e * coboundaryMap G f e := by
  unfold incidenceMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp_rw [mul_sub, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Pi.single_apply, coboundaryMap, mul_sub]

private noncomputable def wccToKerCoboundaryEquiv (G : ReactionNetwork n) :
    (G.toDigraph.WCC → ℝ) ≃ₗ[ℝ] LinearMap.ker (coboundaryMap G) where
  toFun g :=
    ⟨fun u ↦ g (G.toDigraph.toWCC u), by
      ext e
      have heq : G.toDigraph.toWCC ⟨e.1.1, G.fst_mem_complexes e.2⟩ =
          G.toDigraph.toWCC ⟨e.1.2, G.snd_mem_complexes e.2⟩ :=
        Digraph.toWCC_eq_of_adj (D := G.toDigraph)
          (u := ⟨e.1.1, G.fst_mem_complexes e.2⟩) (v := ⟨e.1.2, G.snd_mem_complexes e.2⟩) e.2
      change g (G.toDigraph.toWCC ⟨e.1.2, G.snd_mem_complexes e.2⟩) -
        g (G.toDigraph.toWCC ⟨e.1.1, G.fst_mem_complexes e.2⟩) = 0
      rw [heq, sub_self]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f W :=
    W.lift f.1 fun u v p hp ↦ by
      clear hp
      induction p with
      | nil => rfl
      | @cons a b _ hadj _ ih =>
        have hab : f.1 a = f.1 b := by
          rcases hadj.2 with h1 | h2
          · exact (sub_eq_zero.mp (congrFun f.2 ⟨(a.1, b.1), h1⟩)).symm
          · exact sub_eq_zero.mp (congrFun f.2 ⟨(b.1, a.1), h2⟩)
        exact hab.trans ih
  left_inv g := by ext W; obtain ⟨u, rfl⟩ := G.toDigraph.toWCC_surjective W; rfl
  right_inv _ := by ext u; rfl

private lemma eq_zero_of_sum_mul_self_eq_zero {ι : Type*} [Fintype ι] {g : ι → ℝ}
    (h : ∑ i : ι, g i * g i = 0) : g = 0 := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (g i)).mp h
  ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma finrank_add_le_card_of_inf_eq_bot {ι : Type*} [Fintype ι]
    {U K : Submodule ℝ (ι → ℝ)} (hdisj : U ⊓ K = ⊥) :
    Module.finrank ℝ U + Module.finrank ℝ K ≤ Fintype.card ι := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U K
  rw [hdisj, finrank_bot, add_zero] at hsup
  have htop := Submodule.finrank_le (U ⊔ K)
  rw [Module.finrank_pi] at htop; omega

/-- The rank of the incidence map `G.incidenceMap` plus the number of linkage classes equals the
number of complexes `|V_G|`. -/
theorem finrank_range_incidenceMap (G : ReactionNetwork n) :
    Module.finrank ℝ (LinearMap.range G.incidenceMap) + G.numLinkageClasses = G.complexes.card := by
  classical
  cases nonempty_fintype G.toDigraph.WCC
  have hdisj₁ : LinearMap.range G.incidenceMap ⊓ LinearMap.ker (coboundaryMap G) = ⊥ := by
    rw [eq_bot_iff]; rintro f ⟨⟨w, rfl⟩, hf⟩
    exact eq_zero_of_sum_mul_self_eq_zero <| by
      rw [sum_incidenceMap_mul_eq_sum_mul_coboundaryMap, LinearMap.mem_ker.mp hf]; simp
  have hdisj₂ : LinearMap.range (coboundaryMap G) ⊓ LinearMap.ker G.incidenceMap = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨⟨f, rfl⟩, hw⟩
    exact eq_zero_of_sum_mul_self_eq_zero <| by
      rw [← sum_incidenceMap_mul_eq_sum_mul_coboundaryMap, LinearMap.mem_ker.mp hw]; simp
  have hle₁ : Module.finrank ℝ (LinearMap.range G.incidenceMap) +
      Module.finrank ℝ (LinearMap.ker (coboundaryMap G)) ≤ G.complexes.card := by
    simpa [Fintype.card_coe] using finrank_add_le_card_of_inf_eq_bot hdisj₁
  have hle₂ : Module.finrank ℝ (LinearMap.range (coboundaryMap G)) +
      Module.finrank ℝ (LinearMap.ker G.incidenceMap) ≤ G.reactions.card := by
    simpa [Fintype.card_coe] using finrank_add_le_card_of_inf_eq_bot hdisj₂
  have hrn₁ : Module.finrank ℝ (LinearMap.range G.incidenceMap) +
      Module.finrank ℝ (LinearMap.ker G.incidenceMap) = G.reactions.card := by
    simpa [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker G.incidenceMap
  have hrn₂ : Module.finrank ℝ (LinearMap.range (coboundaryMap G)) +
      Module.finrank ℝ (LinearMap.ker (coboundaryMap G)) = G.complexes.card := by
    simpa [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker (coboundaryMap G)
  have hker : Module.finrank ℝ (LinearMap.ker (coboundaryMap G)) = G.numLinkageClasses := by
    rw [← (wccToKerCoboundaryEquiv G).finrank_eq, Module.finrank_pi,
      numLinkageClasses_def, Nat.card_eq_fintype_card]
  omega

private lemma stoichiometricRank_add_finrank_ker_inf_range (G : ReactionNetwork n) :
    G.stoichiometricRank +
      Module.finrank ℝ ↥(LinearMap.ker G.complexMatrixMap ⊓ LinearMap.range G.incidenceMap) =
      Module.finrank ℝ (LinearMap.range G.incidenceMap) := by
  let res := G.complexMatrixMap.domRestrict (LinearMap.range G.incidenceMap)
  have hrange : LinearMap.range res = G.stoichiometricSubspace := by
    rw [← G.range_complexMatrixMap_comp_incidenceMap]; ext v
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Subtype.exists, res,
      LinearMap.domRestrict_apply]
    exact ⟨fun ⟨_, ⟨w, rfl⟩, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨G.incidenceMap w, ⟨w, rfl⟩, hw⟩⟩
  let kequiv : LinearMap.ker res ≃ₗ[ℝ]
      ↥(LinearMap.ker G.complexMatrixMap ⊓ LinearMap.range G.incidenceMap) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2, u.1.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, v.2.1⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rwa [hrange, ← stoichiometricRank_def, kequiv.finrank_eq] at hrn

/-- The stoichiometric rank plus the number of linkage classes never exceeds the number of
complexes: `s + ℓ_G ≤ |V_G|`. -/
theorem stoichiometricRank_add_numLinkageClasses_le_card_complexes (G : ReactionNetwork n) :
    G.stoichiometricRank + G.numLinkageClasses ≤ G.complexes.card := by
  have h1 := G.stoichiometricRank_add_finrank_ker_inf_range
  have h2 := G.finrank_range_incidenceMap; omega

/-- The deficiency `δ_G = |V_G| - ℓ_G - s` of a reaction network `G`. -/
@[expose] noncomputable def deficiency (G : ReactionNetwork n) : ℕ :=
  G.complexes.card - G.numLinkageClasses - G.stoichiometricRank
lemma deficiency_def (G : ReactionNetwork n) :
    G.deficiency = G.complexes.card - G.numLinkageClasses - G.stoichiometricRank := rfl

/-- Exact additive decomposition `δ_G + ℓ_G + s = |V_G|` of the complex count. -/
theorem deficiency_add_numLinkageClasses_add_stoichiometricRank (G : ReactionNetwork n) :
    G.deficiency + G.numLinkageClasses + G.stoichiometricRank = G.complexes.card := by
  have hle := G.stoichiometricRank_add_numLinkageClasses_le_card_complexes
  rw [deficiency_def]; omega

/-- Integer-cast formula `(δ_G : ℤ) = |V_G| - ℓ_G - s`, free of natural-number truncation. -/
theorem natCast_deficiency (G : ReactionNetwork n) :
    (G.deficiency : ℤ) =
      (G.complexes.card : ℤ) - (G.numLinkageClasses : ℤ) - (G.stoichiometricRank : ℤ) := by
  have h := G.deficiency_add_numLinkageClasses_add_stoichiometricRank; omega

/-- Linear-algebraic formula for network deficiency: `δ_G = dim_ℝ (ker Y ∩ im I_G)`. -/
theorem deficiency_eq_finrank_ker_inf_range (G : ReactionNetwork n) :
    G.deficiency =
      Module.finrank ℝ ↥(LinearMap.ker G.complexMatrixMap ⊓ LinearMap.range G.incidenceMap) := by
  have h1 := G.stoichiometricRank_add_finrank_ker_inf_range
  have h2 := G.finrank_range_incidenceMap
  rw [deficiency_def]; omega

end Deficiency

section Examples

private lemma eq_top_of_mem_basis_two {S : Submodule ℝ (Fin 2 → ℝ)}
    (h₁ : (![1, 0] : Fin 2 → ℝ) ∈ S) (h₂ : (![0, 1] : Fin 2 → ℝ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv]
  exact S.add_mem (S.smul_mem (v 0) h₁) (S.smul_mem (v 1) h₂)

/-- The 6-complex, 3-reaction Lotka–Volterra reaction network in `ℝ²` with directed reactions
`(1, 0) → (2, 0)`, `(1, 1) → (0, 2)`, and `(0, 1) → (0, 0)`. -/
@[expose] noncomputable def lotkaVolterraNetwork : ReactionNetwork 2 := by
  classical exact
    { complexes := {![1, 0], ![2, 0], ![1, 1], ![0, 2], ![0, 1], ![0, 0]}
      reactions := {(![1, 0], ![2, 0]), (![1, 1], ![0, 2]), (![0, 1], ![0, 0])}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h }
@[simp] theorem mem_complexes_lotkaVolterraNetwork (y : Fin 2 → ℝ) :
    y ∈ lotkaVolterraNetwork.complexes ↔
      y = ![1, 0] ∨ y = ![2, 0] ∨ y = ![1, 1] ∨ y = ![0, 2] ∨ y = ![0, 1] ∨ y = ![0, 0] := by
  classical simp [lotkaVolterraNetwork]
@[simp] theorem mem_reactions_lotkaVolterraNetwork (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ lotkaVolterraNetwork.reactions ↔
      e = (![1, 0], ![2, 0]) ∨ e = (![1, 1], ![0, 2]) ∨ e = (![0, 1], ![0, 0]) := by
  classical simp [lotkaVolterraNetwork]

/-- The Lotka–Volterra reaction network has `6` complexes. -/
theorem card_complexes_lotkaVolterraNetwork : lotkaVolterraNetwork.complexes.card = 6 := by
  unfold lotkaVolterraNetwork; dsimp only
  repeat rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
  simp

/-- The Lotka–Volterra reaction network has `3` reactions. -/
theorem card_reactions_lotkaVolterraNetwork : lotkaVolterraNetwork.reactions.card = 3 := by
  unfold lotkaVolterraNetwork; dsimp only
  repeat rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
  simp

/-- The stoichiometric subspace of `lotkaVolterraNetwork` is all of `ℝ²`. -/
theorem stoichiometricSubspace_lotkaVolterraNetwork :
    lotkaVolterraNetwork.stoichiometricSubspace = ⊤ := by
  refine eq_top_of_mem_basis_two ?_ ?_
  · have h := lotkaVolterraNetwork.sub_mem_stoichiometricSubspace_of_mem_reactions
      (y := ![1, 0]) (y' := ![2, 0]) (by simp)
    have heq : (![2, 0] : Fin 2 → ℝ) - ![1, 0] = ![1, 0] := by ext i; fin_cases i <;> norm_num
    exact heq ▸ h
  · have h := lotkaVolterraNetwork.sub_mem_stoichiometricSubspace_of_mem_reactions
      (y := ![0, 1]) (y' := ![0, 0]) (by simp)
    have hsmul := lotkaVolterraNetwork.stoichiometricSubspace.smul_mem (-1 : ℝ) h
    have heq : (-1 : ℝ) • ((![0, 0] : Fin 2 → ℝ) - ![0, 1]) = ![0, 1] := by
      ext i; fin_cases i <;> norm_num
    exact heq ▸ hsmul

/-- Every stoichiometric compatibility class of `lotkaVolterraNetwork` equals `ℝ²_{>0}`. -/
theorem stoichiometricClass_lotkaVolterraNetwork (x₀ : Fin 2 → ℝ) :
    lotkaVolterraNetwork.stoichiometricClass x₀ = {x | ∀ i, 0 < x i} :=
  stoichiometricClass_eq_posOrthant_of_stoichiometricSubspace_eq_top
    stoichiometricSubspace_lotkaVolterraNetwork x₀

/-- The Lotka–Volterra reaction network is not reversible. -/
theorem not_isReversible_lotkaVolterraNetwork : ¬ lotkaVolterraNetwork.IsReversible := by
  intro h; have hrev := h (y := ![1, 0]) (y' := ![2, 0]) (by simp); simp at hrev

/-- The Lotka–Volterra reaction network is not weakly reversible. -/
theorem not_isWeaklyReversible_lotkaVolterraNetwork :
    ¬ lotkaVolterraNetwork.IsWeaklyReversible := fun h ↦
  h.not_mem_reactions_right_of_not_mem_sourceComplexes (y := ![2, 0]) (by simp) ![1, 0] (by simp)

/-- Complex `y₁ = (0, 0)` of the planar benchmark networks `G`, `G'`, and `G*`. -/
@[expose] noncomputable def sqY1 : Fin 2 → ℝ := ![0, 0]
/-- Complex `y₂ = (0, 2)` of the planar benchmark networks `G`, `G'`, and `G*`. -/
@[expose] noncomputable def sqY2 : Fin 2 → ℝ := ![0, 2]
/-- Complex `y₃ = (3, 2)` of the planar benchmark networks `G`, `G'`, and `G*`. -/
@[expose] noncomputable def sqY3 : Fin 2 → ℝ := ![3, 2]
/-- Complex `y₄ = (3, 0)` of the planar benchmark networks `G`, `G'`, and `G*`. -/
@[expose] noncomputable def sqY4 : Fin 2 → ℝ := ![3, 0]
/-- Interior complex `y₅ = (1, 1)` of the planar benchmark networks `G` and `G*`. -/
@[expose] noncomputable def sqY5 : Fin 2 → ℝ := ![1, 1]
/-- Interior complex `y₆ = (2, 1)` of the planar benchmark networks `G` and `G*`. -/
@[expose] noncomputable def sqY6 : Fin 2 → ℝ := ![2, 1]
lemma sqY1_def : sqY1 = ![0, 0] := rfl
lemma sqY2_def : sqY2 = ![0, 2] := rfl
lemma sqY3_def : sqY3 = ![3, 2] := rfl
lemma sqY4_def : sqY4 = ![3, 0] := rfl
lemma sqY5_def : sqY5 = ![1, 1] := rfl
lemma sqY6_def : sqY6 = ![2, 1] := rfl

private lemma card_sqY_six [DecidableEq (Fin 2 → ℝ)] :
    ({sqY1, sqY2, sqY3, sqY4, sqY5, sqY6} : Finset (Fin 2 → ℝ)).card = 6 := by
  repeat rw [Finset.card_insert_of_notMem (by
    norm_num [Finset.mem_insert, Finset.mem_singleton,
      sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])]
  simp

private lemma card_sqY_four [DecidableEq (Fin 2 → ℝ)] :
    ({sqY1, sqY2, sqY3, sqY4} : Finset (Fin 2 → ℝ)).card = 4 := by
  repeat rw [Finset.card_insert_of_notMem (by
    norm_num [Finset.mem_insert, Finset.mem_singleton, sqY1_def, sqY2_def, sqY3_def, sqY4_def])]
  simp

private lemma stoichiometricSubspace_eq_top_of_sqY15_sqY25 {G : ReactionNetwork 2}
    (h1 : (sqY1, sqY5) ∈ G.reactions) (h2 : (sqY2, sqY5) ∈ G.reactions) :
    G.stoichiometricSubspace = ⊤ := by
  have h15 := G.sub_mem_stoichiometricSubspace_of_mem_reactions h1
  have h25 := G.sub_mem_stoichiometricSubspace_of_mem_reactions h2
  refine eq_top_of_mem_basis_two ?_ ?_
  · have hcomb := G.stoichiometricSubspace.smul_mem (1 / 2 : ℝ)
      (G.stoichiometricSubspace.add_mem h15 h25)
    have heq : (1 / 2 : ℝ) • ((sqY5 - sqY1) + (sqY5 - sqY2)) = ![1, 0] := by
      ext i; fin_cases i <;> norm_num [sqY1_def, sqY2_def, sqY5_def]
    exact heq ▸ hcomb
  · have hcomb := G.stoichiometricSubspace.smul_mem (1 / 2 : ℝ)
      (G.stoichiometricSubspace.sub_mem h15 h25)
    have heq : (1 / 2 : ℝ) • ((sqY5 - sqY1) - (sqY5 - sqY2)) = ![0, 1] := by
      ext i; fin_cases i <;> norm_num [sqY1_def, sqY2_def, sqY5_def]
    exact heq ▸ hcomb

/-- The 6-complex, 4-reaction benchmark network `G` on `y₁, …, y₆` with directed reactions
`y₁ → y₅`, `y₂ → y₅`, `y₃ → y₆`, and `y₄ → y₆`. -/
@[expose] noncomputable def twoTargetSquareNetwork : ReactionNetwork 2 := by
  classical exact
    { complexes := {sqY1, sqY2, sqY3, sqY4, sqY5, sqY6}
      reactions := {(sqY1, sqY5), (sqY2, sqY5), (sqY3, sqY6), (sqY4, sqY6)}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def] at h }
@[simp] theorem mem_complexes_twoTargetSquareNetwork (y : Fin 2 → ℝ) :
    y ∈ twoTargetSquareNetwork.complexes ↔
      y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 ∨ y = sqY5 ∨ y = sqY6 := by
  classical simp [twoTargetSquareNetwork]
@[simp] theorem mem_reactions_twoTargetSquareNetwork (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ twoTargetSquareNetwork.reactions ↔
      e = (sqY1, sqY5) ∨ e = (sqY2, sqY5) ∨ e = (sqY3, sqY6) ∨ e = (sqY4, sqY6) := by
  classical simp [twoTargetSquareNetwork]

/-- The benchmark network `twoTargetSquareNetwork` has `6` complexes. -/
theorem card_complexes_twoTargetSquareNetwork : twoTargetSquareNetwork.complexes.card = 6 := by
  unfold twoTargetSquareNetwork; exact card_sqY_six

/-- The benchmark network `twoTargetSquareNetwork` has `4` source complexes (`y₁, y₂, y₃, y₄`). -/
theorem card_sourceComplexes_twoTargetSquareNetwork :
    twoTargetSquareNetwork.sourceComplexes.card = 4 := by
  classical
  have hsrc : twoTargetSquareNetwork.sourceComplexes = {sqY1, sqY2, sqY3, sqY4} := by
    ext y; simp only [mem_sourceComplexes, mem_reactions_twoTargetSquareNetwork, Prod.mk.injEq,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨sqY5, .inl ⟨rfl, rfl⟩⟩, ⟨sqY5, .inr (.inl ⟨rfl, rfl⟩)⟩,
        ⟨sqY6, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩, ⟨sqY6, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩]
  rw [hsrc]; exact card_sqY_four

/-- The benchmark network `twoTargetSquareNetwork` has `4` reactions. -/
theorem card_reactions_twoTargetSquareNetwork : twoTargetSquareNetwork.reactions.card = 4 := by
  unfold twoTargetSquareNetwork; dsimp only
  repeat rw [Finset.card_insert_of_notMem (by
    norm_num [Finset.mem_insert, Finset.mem_singleton,
      sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])]
  simp

/-- The stoichiometric subspace of `twoTargetSquareNetwork` is all of `ℝ²`. -/
theorem stoichiometricSubspace_twoTargetSquareNetwork :
    twoTargetSquareNetwork.stoichiometricSubspace = ⊤ :=
  stoichiometricSubspace_eq_top_of_sqY15_sqY25 (by simp) (by simp)

/-- The benchmark network `twoTargetSquareNetwork` is not reversible. -/
theorem not_isReversible_twoTargetSquareNetwork : ¬ twoTargetSquareNetwork.IsReversible :=
  fun h ↦ by
    have hrev := h (y := sqY1) (y' := sqY5) (by simp)
    norm_num [mem_reactions_twoTargetSquareNetwork,
      sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def] at hrev

/-- The benchmark network `twoTargetSquareNetwork` is not weakly reversible. -/
theorem not_isWeaklyReversible_twoTargetSquareNetwork :
    ¬ twoTargetSquareNetwork.IsWeaklyReversible := fun h ↦
  h.not_mem_reactions_right_of_not_mem_sourceComplexes (y := sqY5)
    (by norm_num [mem_sourceComplexes, mem_reactions_twoTargetSquareNetwork,
      sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])
    sqY1 (by simp)

/-- The 4-complex complete reversible reaction network `G'` on `{y₁, y₂, y₃, y₄}` containing all
`12` ordered pairs of distinct rectangle corners. -/
@[expose] noncomputable def reversibleCompleteFourNetwork : ReactionNetwork 2 := by
  classical exact
    { complexes := {sqY1, sqY2, sqY3, sqY4}
      reactions := ({sqY1, sqY2, sqY3, sqY4} : Finset (Fin 2 → ℝ)).offDiag
      reactions_subset := fun _ he ↦ ⟨(Finset.mem_offDiag.mp he).1, (Finset.mem_offDiag.mp he).2.1⟩
      loopless := fun _ hy ↦ (Finset.mem_offDiag.mp hy).2.2 rfl }
@[simp] theorem mem_complexes_reversibleCompleteFourNetwork (y : Fin 2 → ℝ) :
    y ∈ reversibleCompleteFourNetwork.complexes ↔
      y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 := by
  classical simp [reversibleCompleteFourNetwork]
@[simp] theorem mem_reactions_reversibleCompleteFourNetwork (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ reversibleCompleteFourNetwork.reactions ↔
      e.1 ∈ reversibleCompleteFourNetwork.complexes ∧
        e.2 ∈ reversibleCompleteFourNetwork.complexes ∧ e.1 ≠ e.2 := by
  classical simp [reversibleCompleteFourNetwork]

/-- The reversible complete 4-complex network `reversibleCompleteFourNetwork` has `4` complexes. -/
theorem card_complexes_reversibleCompleteFourNetwork :
    reversibleCompleteFourNetwork.complexes.card = 4 := by
  unfold reversibleCompleteFourNetwork; exact card_sqY_four

/-- The reversible complete 4-complex network `reversibleCompleteFourNetwork` has `12` reactions.
-/
theorem card_reactions_reversibleCompleteFourNetwork :
    reversibleCompleteFourNetwork.reactions.card = 12 := by
  have hcard : reversibleCompleteFourNetwork.reactions.card =
      reversibleCompleteFourNetwork.complexes.card *
        reversibleCompleteFourNetwork.complexes.card -
        reversibleCompleteFourNetwork.complexes.card := by
    unfold reversibleCompleteFourNetwork; dsimp only; exact Finset.offDiag_card _
  rw [hcard, card_complexes_reversibleCompleteFourNetwork]

/-- The complete 4-complex network `reversibleCompleteFourNetwork` is reversible. -/
theorem isReversible_reversibleCompleteFourNetwork : reversibleCompleteFourNetwork.IsReversible :=
  fun _ _ hy ↦ by
    obtain ⟨h1, h2, hne⟩ := (mem_reactions_reversibleCompleteFourNetwork _).mp hy
    exact (mem_reactions_reversibleCompleteFourNetwork _).mpr ⟨h2, h1, hne.symm⟩

/-- The complete 4-complex network `reversibleCompleteFourNetwork` is weakly reversible. -/
theorem isWeaklyReversible_reversibleCompleteFourNetwork :
    reversibleCompleteFourNetwork.IsWeaklyReversible :=
  isReversible_reversibleCompleteFourNetwork.isWeaklyReversible

/-- The stoichiometric subspace of `reversibleCompleteFourNetwork` is all of `ℝ²`. -/
theorem stoichiometricSubspace_reversibleCompleteFourNetwork :
    reversibleCompleteFourNetwork.stoichiometricSubspace = ⊤ := by
  have h14 : (sqY1, sqY4) ∈ reversibleCompleteFourNetwork.reactions := by simp [sqY1_def, sqY4_def]
  have h12 : (sqY1, sqY2) ∈ reversibleCompleteFourNetwork.reactions := by simp [sqY1_def, sqY2_def]
  refine eq_top_of_mem_basis_two ?_ ?_
  · have h := reversibleCompleteFourNetwork.stoichiometricSubspace.smul_mem (1 / 3 : ℝ)
      (reversibleCompleteFourNetwork.sub_mem_stoichiometricSubspace_of_mem_reactions h14)
    have heq : (1 / 3 : ℝ) • (sqY4 - sqY1) = ![1, 0] := by
      ext i; fin_cases i <;> norm_num [sqY1_def, sqY4_def]
    exact heq ▸ h
  · have h := reversibleCompleteFourNetwork.stoichiometricSubspace.smul_mem (1 / 2 : ℝ)
      (reversibleCompleteFourNetwork.sub_mem_stoichiometricSubspace_of_mem_reactions h12)
    have heq : (1 / 2 : ℝ) • (sqY2 - sqY1) = ![0, 1] := by
      ext i; fin_cases i <;> norm_num [sqY1_def, sqY2_def]
    exact heq ▸ h

/-- The complete 4-complex network `reversibleCompleteFourNetwork` has `1` linkage class. -/
theorem numLinkageClasses_reversibleCompleteFourNetwork :
    reversibleCompleteFourNetwork.numLinkageClasses = 1 := by
  let u₀ : reversibleCompleteFourNetwork.complexes := ⟨sqY1, by simp⟩
  refine numLinkageClasses_eq_one_of_forall_toWCC_eq u₀ fun u ↦ ?_
  by_cases h : u = u₀
  · rw [h]
  · have hadj : reversibleCompleteFourNetwork.toDigraph.Adj u₀ u := by
      rw [toDigraph_adj, mem_reactions_reversibleCompleteFourNetwork]
      exact ⟨u₀.2, u.2, fun heq ↦ h (Subtype.ext heq.symm)⟩
    exact (Digraph.toWCC_eq_of_adj hadj).symm

/-- The complete 4-complex network `reversibleCompleteFourNetwork` has deficiency `1`. -/
theorem deficiency_reversibleCompleteFourNetwork :
    reversibleCompleteFourNetwork.deficiency = 1 := by
  rw [deficiency_def, card_complexes_reversibleCompleteFourNetwork,
    numLinkageClasses_reversibleCompleteFourNetwork,
    stoichiometricRank_eq_of_stoichiometricSubspace_eq_top
      stoichiometricSubspace_reversibleCompleteFourNetwork]

/-- The 6-complex, 12-reaction weakly reversible (non-reversible) benchmark network `G*` on
`y₁, …, y₆` with reactions `y₁ ↔ y₅ ↔ y₂`, `y₃ ↔ y₆ ↔ y₄`, `y₅ ↔ y₆`, `y₅ → y₃`, and `y₅ → y₄`. -/
@[expose] noncomputable def twoTargetWeaklyReversibleNetwork : ReactionNetwork 2 := by
  classical exact
    { complexes := {sqY1, sqY2, sqY3, sqY4, sqY5, sqY6}
      reactions := {(sqY1, sqY5), (sqY5, sqY1), (sqY5, sqY2), (sqY2, sqY5),
        (sqY3, sqY6), (sqY6, sqY3), (sqY6, sqY4), (sqY4, sqY6),
        (sqY5, sqY6), (sqY6, sqY5), (sqY5, sqY3), (sqY5, sqY4)}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
            ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def] at h }
@[simp] theorem mem_complexes_twoTargetWeaklyReversibleNetwork (y : Fin 2 → ℝ) :
    y ∈ twoTargetWeaklyReversibleNetwork.complexes ↔
      y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 ∨ y = sqY5 ∨ y = sqY6 := by
  classical simp [twoTargetWeaklyReversibleNetwork]
@[simp] theorem mem_reactions_twoTargetWeaklyReversibleNetwork (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ twoTargetWeaklyReversibleNetwork.reactions ↔
      e = (sqY1, sqY5) ∨ e = (sqY5, sqY1) ∨ e = (sqY5, sqY2) ∨ e = (sqY2, sqY5) ∨
      e = (sqY3, sqY6) ∨ e = (sqY6, sqY3) ∨ e = (sqY6, sqY4) ∨ e = (sqY4, sqY6) ∨
      e = (sqY5, sqY6) ∨ e = (sqY6, sqY5) ∨ e = (sqY5, sqY3) ∨ e = (sqY5, sqY4) := by
  classical simp [twoTargetWeaklyReversibleNetwork]

/-- The benchmark network `twoTargetWeaklyReversibleNetwork` has `6` complexes. -/
theorem card_complexes_twoTargetWeaklyReversibleNetwork :
    twoTargetWeaklyReversibleNetwork.complexes.card = 6 := by
  unfold twoTargetWeaklyReversibleNetwork; exact card_sqY_six

/-- The benchmark network `twoTargetWeaklyReversibleNetwork` has `12` directed reactions. -/
theorem card_reactions_twoTargetWeaklyReversibleNetwork :
    twoTargetWeaklyReversibleNetwork.reactions.card = 12 := by
  unfold twoTargetWeaklyReversibleNetwork; dsimp only
  repeat rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_insert, Finset.mem_singleton,
    sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])]
  simp

private lemma reflTransGen_hub_twoTargetWeaklyReversibleNetwork
    (u : twoTargetWeaklyReversibleNetwork.complexes) :
    ReflTransGen twoTargetWeaklyReversibleNetwork.toDigraph.Adj ⟨sqY5, by simp⟩ u ∧
      ReflTransGen twoTargetWeaklyReversibleNetwork.toDigraph.Adj u ⟨sqY5, by simp⟩ := by
  let u6 : twoTargetWeaklyReversibleNetwork.complexes := ⟨sqY6, by simp⟩
  rcases u with ⟨y, hy⟩
  rcases (mem_complexes_twoTargetWeaklyReversibleNetwork y).mp hy with
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.single (by simp), .single (by simp)⟩
  · exact ⟨.single (by simp), .single (by simp)⟩
  · exact ⟨.single (by simp), (ReflTransGen.single (b := u6) (by simp [u6])).tail (by simp [u6])⟩
  · exact ⟨.single (by simp), (ReflTransGen.single (b := u6) (by simp [u6])).tail (by simp [u6])⟩
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single (by simp), .single (by simp)⟩

/-- The benchmark network `twoTargetWeaklyReversibleNetwork` (`G*`) is weakly reversible. -/
theorem isWeaklyReversible_twoTargetWeaklyReversibleNetwork :
    twoTargetWeaklyReversibleNetwork.IsWeaklyReversible := fun u v _ ↦
  (reflTransGen_hub_twoTargetWeaklyReversibleNetwork u).2.trans
    (reflTransGen_hub_twoTargetWeaklyReversibleNetwork v).1

/-- The benchmark network `twoTargetWeaklyReversibleNetwork` (`G*`) is not reversible. -/
theorem not_isReversible_twoTargetWeaklyReversibleNetwork :
    ¬ twoTargetWeaklyReversibleNetwork.IsReversible := fun h ↦ by
  have hrev := h (y := sqY5) (y' := sqY3) (by simp)
  norm_num [mem_reactions_twoTargetWeaklyReversibleNetwork,
    sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def] at hrev

/-- The stoichiometric subspace of `twoTargetWeaklyReversibleNetwork` (`G*`) is all of `ℝ²`. -/
theorem stoichiometricSubspace_twoTargetWeaklyReversibleNetwork :
    twoTargetWeaklyReversibleNetwork.stoichiometricSubspace = ⊤ :=
  stoichiometricSubspace_eq_top_of_sqY15_sqY25 (by simp) (by simp)

/-- The benchmark network `twoTargetWeaklyReversibleNetwork` (`G*`) has `1` linkage class. -/
theorem numLinkageClasses_twoTargetWeaklyReversibleNetwork :
    twoTargetWeaklyReversibleNetwork.numLinkageClasses = 1 :=
  numLinkageClasses_eq_one_of_forall_toWCC_eq ⟨sqY5, by simp⟩ fun u ↦
    Digraph.toWCC_eq_of_reflTransGen (reflTransGen_hub_twoTargetWeaklyReversibleNetwork u).2

/-- The benchmark network `twoTargetWeaklyReversibleNetwork` (`G*`) has deficiency `3`. -/
theorem deficiency_twoTargetWeaklyReversibleNetwork :
    twoTargetWeaklyReversibleNetwork.deficiency = 3 := by
  rw [deficiency_def, card_complexes_twoTargetWeaklyReversibleNetwork,
    numLinkageClasses_twoTargetWeaklyReversibleNetwork,
    stoichiometricRank_eq_of_stoichiometricSubspace_eq_top
      stoichiometricSubspace_twoTargetWeaklyReversibleNetwork]

end Examples
end ReactionNetwork

end Papers.arxiv_1812_06214
