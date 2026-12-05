module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Paredes, L. Duenas-Osorio, K. S. Meel,
   M. Y. Vardi, "Principled Network Reliability Approximation: A Counting-Based Approach",
   arXiv:1806.00917, https://arxiv.org/abs/1806.00917, DOI:
   https://doi.org/10.1016/j.ress.2019.04.025. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Papers.arxiv_1806_00917.ChainGraph
public import Papers.arxiv_1806_00917.PathCount

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Correctness of K-RelNet: Weighted-to-Unweighted Counting Reduction and PAC Guarantees

Formalization of Section 2.5, Theorem 3 (`th:3`, `main.tex:365-373`), Algorithm 1 (`alg:relnet`,
`main.tex:375-387`), the multiplicative-to-relative error comparison (`main.tex:388`), and the
complete Figure 1 worked example (`fig:relnet`, `main.tex:269-324`) of Paredes, Duenas-Osorio,
Meel, and Vardi (`arXiv:1806.00917`):

* `kRelNetGraph`, `kRelNetTerminals`: the unweighted multigraph $G' = (V', E', \mathcal{K}')$
  obtained by substituting each edge $e \in E(G)$ with its reliability-preserving chain graph
  $G^e$ for $1 - p_e = 0.b_{e,1} \cdots b_{e,m_e}$ (Algorithm 1, Step 1).
* `unreliability_kRelNetGraph_eq`: $u_{G'}(P_{1/2}) = u_G(P)$.
* `kRelNet_unreliability_eq`: **Theorem 3 (`th:3`)**, $u_G(P) = \#F_{\mathcal{K}}(G') / 2^M$
  where $M = \sum_{e \in E} m_e = |E'|$.
* `one_sub_lt_inv_one_add`, `isPACApprox_of_isMultApprox_strict`,
  `not_isMultApprox_of_isPACApprox`, and `kRelNet_pac_of_counter_pac`: multiplicative-to-relative
  error tightening and transfer of approximate model counter guarantees to $\mathcal{K}$-RelNet
  (Algorithm 1, Step 3, `main.tex:388`).
* `fig1_diamond_kRelNet_witness`: end-to-end non-vacuity witness matching Figure 1
  ($u_G(P) = 33/64 = \#F_{\mathcal{K}}(G') / 2^6$, $\#F_{\mathcal{K}}(G') = 33$).
-/

public section

namespace Papers.arxiv_1806_00917

open Cslib.Logic.PL MeasureTheory
open scoped Graph

section SubstitutionGraph

variable {α β : Type*}

/-- Vertex carrier for the unweighted substituted multigraph $G'$: original vertices in `α`
together with fresh internal vertices `(e, j)` for each edge gadget $G^e$. -/
abbrev KRelNetVertex (G : Graph α β) (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool) :=
  α ⊕ Σ e : E(G), Fin (zeroCount (b e) (m e))

/-- Edge carrier for the unweighted substituted multigraph $G'$: pairs `(e, k)` indexing the
$m_e$ edges of gadget $G^e$ for each $e \in E(G)$. -/
abbrev KRelNetEdge (G : Graph α β) (m : E(G) → ℕ) :=
  Σ e : E(G), Fin (m e)

private noncomputable def subEndLeft (G : Graph α β) (e : E(G)) : α :=
  Classical.choose (G.exists_isLink_of_mem_edgeSet e.2)

private noncomputable def subEndRight (G : Graph α β) (e : E(G)) : α :=
  Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))

private theorem isLink_subEnds (G : Graph α β) (e : E(G)) :
    G.IsLink e.1 (subEndLeft G e) (subEndRight G e) :=
  Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))

/-- Gluing map identifying the two terminals `0` and `Fin.last _` of `chainGraph (b e)` with
the two endpoints of `e` in `G`, and sending all internal vertices to fresh vertices in
`Sum.inr`. -/
noncomputable def glueVertex (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (e : E(G))
    (u : Fin (zeroCount (b e) (m e) + 2)) : KRelNetVertex G m b :=
  if h0 : u.1 = 0 then
    Sum.inl (subEndLeft G e)
  else if hlast : u.1 = zeroCount (b e) (m e) + 1 then
    Sum.inl (subEndRight G e)
  else
    Sum.inr ⟨e, ⟨u.1 - 1, by omega⟩⟩

private lemma glueVertex_zero (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (e : E(G)) :
    glueVertex G m b e 0 = Sum.inl (subEndLeft G e) := by
  simp [glueVertex]

private lemma glueVertex_last (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (e : E(G)) :
    glueVertex G m b e (Fin.last (zeroCount (b e) (m e) + 1)) = Sum.inl (subEndRight G e) := by
  simp [glueVertex]

private lemma glueVertex_mem_vertexSet (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (e : E(G))
    (u : Fin (zeroCount (b e) (m e) + 2)) :
    glueVertex G m b e u ∈ (Sum.inl '' V(G) ∪ Set.range Sum.inr : Set (KRelNetVertex G m b)) := by
  unfold glueVertex
  split_ifs
  · exact Or.inl ⟨subEndLeft G e, (isLink_subEnds G e).left_mem, rfl⟩
  · exact Or.inl ⟨subEndRight G e, (isLink_subEnds G e).right_mem, rfl⟩
  · exact Or.inr ⟨⟨e, ⟨u.1 - 1, by omega⟩⟩, rfl⟩

private lemma glueVertex_eq_inl_iff (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (e : E(G))
    (u : Fin (zeroCount (b e) (m e) + 2)) (x : α) :
    glueVertex G m b e u = Sum.inl x ↔
      (u = 0 ∧ x = subEndLeft G e) ∨
        (u = Fin.last (zeroCount (b e) (m e) + 1) ∧ x = subEndRight G e) := by
  unfold glueVertex
  split_ifs with h0 hlast
  · constructor
    · intro h
      have hx : subEndLeft G e = x := Sum.inl.inj h
      exact Or.inl ⟨Fin.ext h0, hx.symm⟩
    · rintro (⟨_, rfl⟩ | ⟨hu, _⟩)
      · rfl
      · have := congrArg Fin.val hu; simp only [Fin.val_last] at this; omega
  · constructor
    · intro h
      have hx : subEndRight G e = x := Sum.inl.inj h
      exact Or.inr ⟨Fin.ext hlast, hx.symm⟩
    · rintro (⟨hu, _⟩ | ⟨_, rfl⟩)
      · have := congrArg Fin.val hu; simp only [Fin.val_zero] at this; omega
      · rfl
  · constructor
    · intro h; cases h
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩)
      · exact absurd (congrArg Fin.val hu) h0
      · exact absurd (congrArg Fin.val hu) hlast

private lemma glueVertex_eq_inr_iff (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (e e' : E(G))
    (u : Fin (zeroCount (b e) (m e) + 2)) (j : Fin (zeroCount (b e') (m e'))) :
    glueVertex G m b e u = Sum.inr ⟨e', j⟩ ↔
      e = e' ∧ u.1 = j.1 + 1 := by
  unfold glueVertex
  split_ifs with h0 hlast
  · constructor
    · intro h; cases h
    · rintro ⟨_, hu⟩; omega
  · constructor
    · intro h; cases h
    · rintro ⟨rfl, hu⟩; omega
  · constructor
    · intro h
      have hsig : (⟨e, ⟨u.1 - 1, by omega⟩⟩ : Σ e : E(G), Fin (zeroCount (b e) (m e))) =
          ⟨e', j⟩ := Sum.inr.inj h
      cases hsig
      exact ⟨rfl, by dsimp; omega⟩
    · rintro ⟨rfl, hu⟩
      congr 1
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext; simp; omega

/-- The unweighted multigraph $G' = (V', E')$ constructed in Step 1 of Algorithm 1 (`alg:relnet`,
`main.tex:381`) by replacing every edge $e \in E(G)$ with its chain graph `chainGraph (b e)`. -/
noncomputable def kRelNetGraph (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) :
    Graph (KRelNetVertex G m b) (KRelNetEdge G m) where
  vertexSet := Sum.inl '' V(G) ∪ Set.range Sum.inr
  edgeSet := Set.univ
  IsLink ek x y :=
    (x = glueVertex G m b ek.1 (chainLeft (b ek.1) ek.2) ∧
      y = glueVertex G m b ek.1 (chainRight (b ek.1) ek.2)) ∨
    (x = glueVertex G m b ek.1 (chainRight (b ek.1) ek.2) ∧
      y = glueVertex G m b ek.1 (chainLeft (b ek.1) ek.2))
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro ek x y v w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  edge_mem_iff_exists_isLink ek := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨glueVertex G m b ek.1 (chainLeft (b ek.1) ek.2),
      glueVertex G m b ek.1 (chainRight (b ek.1) ek.2), Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink ek x y h := by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact glueVertex_mem_vertexSet G m b ek.1 _

/-- Terminal vertex set $\mathcal{K}' = \mathrm{inl}(\mathcal{K}) \subseteq V(G')$ in the
substituted multigraph $G'$. -/
def kRelNetTerminals (G : Graph α β) (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool)
    (K : Set α) : Set (KRelNetVertex G m b) :=
  Sum.inl '' K

/-- Vertex set of `kRelNetGraph G m b`. -/
@[simp]
theorem vertexSet_kRelNetGraph (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) :
    V(kRelNetGraph G m b) = Sum.inl '' V(G) ∪ Set.range Sum.inr := by
  rfl

/-- Edge set of `kRelNetGraph G m b`. -/
@[simp]
theorem edgeSet_kRelNetGraph (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) :
    E(kRelNetGraph G m b) = Set.univ := by
  rfl

/-- Incidence characterization for `kRelNetGraph G m b`. -/
theorem kRelNetGraph_isLink_iff (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) (ek : KRelNetEdge G m) (x y : KRelNetVertex G m b) :
    (kRelNetGraph G m b).IsLink ek x y ↔
      (x = glueVertex G m b ek.1 (chainLeft (b ek.1) ek.2) ∧
        y = glueVertex G m b ek.1 (chainRight (b ek.1) ek.2)) ∨
      (x = glueVertex G m b ek.1 (chainRight (b ek.1) ek.2) ∧
        y = glueVertex G m b ek.1 (chainLeft (b ek.1) ek.2)) := by
  exact Iff.rfl

/-- `kRelNetTerminals` is a subset of `V(kRelNetGraph G m b)` whenever `K ⊆ V(G)`. -/
theorem kRelNetTerminals_subset (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) {K : Set α} (hK : K ⊆ V(G)) :
    kRelNetTerminals G m b K ⊆ V(kRelNetGraph G m b) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [vertexSet_kRelNetGraph]
  exact Or.inl ⟨v, hK hv, rfl⟩

/-- `Fintype` instance on `V(kRelNetGraph G m b)` when `V(G)` and `E(G)` are finite. -/
noncomputable instance instFintypeVertexSetKRelNetGraph (G : Graph α β)
    [Fintype V(G)] [Fintype E(G)] (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool) :
    Fintype V(kRelNetGraph G m b) :=
  Fintype.ofEquiv (V(G) ⊕ Σ e : E(G), Fin (zeroCount (b e) (m e)))
    { toFun := fun
        | Sum.inl v => ⟨Sum.inl v.1, by
            rw [vertexSet_kRelNetGraph]; exact Or.inl ⟨v.1, v.2, rfl⟩⟩
        | Sum.inr s => ⟨Sum.inr s, by
            rw [vertexSet_kRelNetGraph]; exact Or.inr ⟨s, rfl⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl a, hx => Sum.inl ⟨a, by
            rw [vertexSet_kRelNetGraph] at hx
            rcases hx with ⟨v, hv, heq⟩ | ⟨_, hne⟩
            · exact (Sum.inl.inj heq) ▸ hv
            · cases hne⟩
        | Sum.inr s, _ => Sum.inr s
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x <;> rfl }

/-- `Fintype` instance on `E(kRelNetGraph G m b)` when `E(G)` is finite. -/
instance instFintypeEdgeSetKRelNetGraph (G : Graph α β) [Fintype E(G)] (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) :
    Fintype E(kRelNetGraph G m b) :=
  Fintype.ofEquiv (KRelNetEdge G m)
    { toFun := fun ek ↦ ⟨ek, by rw [edgeSet_kRelNetGraph]; exact Set.mem_univ ek⟩
      invFun := fun ek ↦ ek.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Edge count of `kRelNetGraph G m b`: $M = |E'| = \sum_{e \in E} m_e$ (Algorithm 1, Step 2,
`main.tex:382`). -/
theorem kRelNetGraph_card_edges (G : Graph α β) [Fintype E(G)] (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) [Fintype E(kRelNetGraph G m b)] :
    Fintype.card E(kRelNetGraph G m b) = ∑ e : E(G), m e := by
  have heq : E(kRelNetGraph G m b) ≃ Σ e : E(G), Fin (m e) :=
    { toFun := fun ek ↦ ek.1
      invFun := fun ek ↦ ⟨ek, by rw [edgeSet_kRelNetGraph]; exact Set.mem_univ ek⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Vertex count of `kRelNetGraph G m b`: $|V'| = |V| + \sum_{e \in E} z_{m_e}$. -/
theorem kRelNetGraph_card_vertices (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool) [Fintype V(kRelNetGraph G m b)] :
    Fintype.card V(kRelNetGraph G m b) =
      Fintype.card V(G) + ∑ e : E(G), zeroCount (b e) (m e) := by
  let eV : (V(G) ⊕ Σ e : E(G), Fin (zeroCount (b e) (m e))) ≃ V(kRelNetGraph G m b) :=
    { toFun := fun
        | Sum.inl v => ⟨Sum.inl v.1, by
            rw [vertexSet_kRelNetGraph]; exact Or.inl ⟨v.1, v.2, rfl⟩⟩
        | Sum.inr s => ⟨Sum.inr s, by
            rw [vertexSet_kRelNetGraph]; exact Or.inr ⟨s, rfl⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl a, hx => Sum.inl ⟨a, by
            rw [vertexSet_kRelNetGraph] at hx
            rcases hx with ⟨v, hv, heq⟩ | ⟨_, hne⟩
            · exact (Sum.inl.inj heq) ▸ hv
            · cases hne⟩
        | Sum.inr s, _ => Sum.inr s
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl }
  rw [← Fintype.card_congr eV, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-! ### Reachability Preservation under Edge Substitution -/

/-- Extract the restriction of a realization `X'` on `G'` to gadget `chainGraph (b e)`. -/
def gadgetConfig {G : Graph α β} {m : E(G) → ℕ} {b : (e : E(G)) → Fin (m e) → Bool}
    (X' : E(kRelNetGraph G m b) → Bool) (e : E(G)) :
    E(chainGraph (b e)) → Bool :=
  fun k ↦ X' ⟨⟨e, k.1⟩, by rw [edgeSet_kRelNetGraph]; exact Set.mem_univ _⟩

/-- Bijection decomposing edge realizations of `G'` into independent per-edge gadget
realizations. -/
private def gadgetConfigEquiv (G : Graph α β) (m : E(G) → ℕ)
    (b : (e : E(G)) → Fin (m e) → Bool) :
    (E(kRelNetGraph G m b) → Bool) ≃ ((e : E(G)) → E(chainGraph (b e)) → Bool) where
  toFun := gadgetConfig
  invFun Y ek := Y ek.1.1 ⟨ek.1.2, by rw [edgeSet_chainGraph]; exact Set.mem_univ _⟩
  left_inv X' := by ext ⟨⟨e, k⟩, hk⟩; rfl
  right_inv Y := by ext e ⟨k, hk⟩; rfl

/-- The induced realization on `G`: edge `e` is active iff the two terminals of gadget `G^e`
are connected under `gadgetConfig X' e`. -/
noncomputable def projectedEdgeConfig {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} (X' : E(kRelNetGraph G m b) → Bool) :
    E(G) → Bool := by
  classical
  exact fun e ↦ decide (IsKConnected (openSubgraph (chainGraph (b e)) (gadgetConfig X' e))
    (chainTerminals (b e)))

private lemma projectedEdgeConfig_eq_true_iff {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} (X' : E(kRelNetGraph G m b) → Bool) (e : E(G)) :
    projectedEdgeConfig X' e = true ↔
      (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).Reachable
        0 (Fin.last (zeroCount (b e) (m e) + 1)) := by
  classical
  simp only [projectedEdgeConfig, decide_eq_true_eq, chainGraph_isKConnected_iff]

private lemma lift_gadget_walk {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} (X' : E(kRelNetGraph G m b) → Bool) (e : E(G))
    {u v : Fin (zeroCount (b e) (m e) + 2)}
    (w : (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).Walk u v) :
    (openSubgraph (kRelNetGraph G m b) X').Reachable
      (glueVertex G m b e u) (glueVertex G m b e v) := by
  induction w with
  | nil =>
    exact Graph.Reachable.refl (by
      rw [vertexSet_openSubgraph, vertexSet_kRelNetGraph]
      exact glueVertex_mem_vertexSet G m b e _)
  | @cons x y z k hlink _ ih =>
    rw [openSubgraph_isLink_iff, chainGraph_isLink_iff] at hlink
    rcases hlink with ⟨hxy, _, hkX⟩
    have hlink' :
        (openSubgraph (kRelNetGraph G m b) X').IsLink ⟨e, k⟩
          (glueVertex G m b e x) (glueVertex G m b e y) := by
      rw [openSubgraph_isLink_iff, kRelNetGraph_isLink_iff]
      refine ⟨?_, by rw [edgeSet_kRelNetGraph]; exact Set.mem_univ _, hkX⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact hlink'.reachable.trans ih

private lemma excursion_to_inl_aux {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} (X' : E(kRelNetGraph G m b) → Bool)
    {e : E(G)} {b_end : α}
    {start target : KRelNetVertex G m b}
    (q : (openSubgraph (kRelNetGraph G m b) X').Walk start target) :
    ∀ {j : Fin (zeroCount (b e) (m e))}
      {u₀ : Fin (zeroCount (b e) (m e) + 2)},
      start = Sum.inr ⟨e, j⟩ →
      target = Sum.inl b_end →
      glueVertex G m b e u₀ = Sum.inr ⟨e, j⟩ →
      ∃ (c : α) (u_end : Fin (zeroCount (b e) (m e) + 2))
        (q' : (openSubgraph (kRelNetGraph G m b) X').Walk (Sum.inl c) (Sum.inl b_end)),
        c ∈ V(G) ∧
        glueVertex G m b e u_end = Sum.inl c ∧
        (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).Reachable u₀ u_end ∧
        q'.length < q.length := by
  induction q with
  | nil =>
    intro j u₀ hstart htarget _
    rw [hstart] at htarget
    cases htarget
  | @cons x y z ek hlink r ih =>
    intro j u₀ hstart htarget hu₀
    subst hstart
    rw [openSubgraph_isLink_iff, kRelNetGraph_isLink_iff] at hlink
    rcases hlink with ⟨hxy, _, hekX⟩
    rcases ek with ⟨e', k⟩
    -- Determine e' = e and the gadget endpoints u₀, u₁
    have hstep :
        ∃ (he : e' = e) (u₁ : Fin (zeroCount (b e) (m e) + 2)),
          y = glueVertex G m b e u₁ ∧
          (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).IsLink
            (he ▸ k) u₀ u₁ := by
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨he, hval⟩ := (glueVertex_eq_inr_iff G m b e' e _ j).mp hx.symm
        subst he
        obtain ⟨_, hu₀_val⟩ := (glueVertex_eq_inr_iff G m b e' e' u₀ j).mp hu₀
        have hu₀_eq : u₀ = chainLeft (b e') k := Fin.ext (hu₀_val.trans hval.symm)
        refine ⟨rfl, chainRight (b e') k, hy, ?_⟩
        rw [hu₀_eq, openSubgraph_isLink_iff, chainGraph_isLink_iff]
        exact ⟨Or.inl ⟨rfl, rfl⟩, by rw [edgeSet_chainGraph]; exact Set.mem_univ _, hekX⟩
      · obtain ⟨he, hval⟩ := (glueVertex_eq_inr_iff G m b e' e _ j).mp hx.symm
        subst he
        obtain ⟨_, hu₀_val⟩ := (glueVertex_eq_inr_iff G m b e' e' u₀ j).mp hu₀
        have hu₀_eq : u₀ = chainRight (b e') k := Fin.ext (hu₀_val.trans hval.symm)
        refine ⟨rfl, chainLeft (b e') k, hy, ?_⟩
        rw [hu₀_eq, openSubgraph_isLink_iff, chainGraph_isLink_iff]
        exact ⟨Or.inr ⟨rfl, rfl⟩, by rw [edgeSet_chainGraph]; exact Set.mem_univ _, hekX⟩
    rcases hstep with ⟨rfl, u₁, hy_eq, hGlink⟩
    rw [Graph.Walk.length_cons]
    have hy_sum :
        (∃ c, y = Sum.inl c) ∨ (∃ e'' j', y = Sum.inr ⟨e'', j'⟩) := by
      cases y with
      | inl c => exact Or.inl ⟨c, rfl⟩
      | inr s => exact Or.inr ⟨s.1, s.2, rfl⟩
    rcases hy_sum with ⟨c, hy_cases⟩ | ⟨e'', j', hy_cases⟩
    · have hu₁_inl : glueVertex G m b e' u₁ = Sum.inl c := hy_eq.symm.trans hy_cases
      have hcV : c ∈ V(G) := by
        rcases (glueVertex_eq_inl_iff G m b e' u₁ c).mp hu₁_inl with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact (isLink_subEnds G e').left_mem
        · exact (isLink_subEnds G e').right_mem
      refine ⟨c, u₁, r.copy hy_cases htarget, hcV, hu₁_inl, hGlink.reachable, ?_⟩
      rw [Graph.Walk.length_copy]
      omega
    · have hu₁_inr : glueVertex G m b e' u₁ = Sum.inr ⟨e'', j'⟩ := hy_eq.symm.trans hy_cases
      obtain ⟨rfl, _⟩ := (glueVertex_eq_inr_iff G m b e' e'' u₁ j').mp hu₁_inr
      obtain ⟨c, u_end, q', hcV, hu_end, hreach', hlen⟩ := ih hy_cases htarget hu₁_inr
      refine ⟨c, u_end, q', hcV, hu_end, hGlink.reachable.trans hreach', ?_⟩
      omega

private lemma excursion_to_inl {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} (X' : E(kRelNetGraph G m b) → Bool)
    {e : E(G)} {b_end : α}
    {start : KRelNetVertex G m b}
    (q : (openSubgraph (kRelNetGraph G m b) X').Walk start (Sum.inl b_end))
    {j : Fin (zeroCount (b e) (m e))}
    {u₀ : Fin (zeroCount (b e) (m e) + 2)}
    (hstart : start = Sum.inr ⟨e, j⟩)
    (hu₀ : glueVertex G m b e u₀ = Sum.inr ⟨e, j⟩) :
    ∃ (c : α) (u_end : Fin (zeroCount (b e) (m e) + 2))
      (q' : (openSubgraph (kRelNetGraph G m b) X').Walk (Sum.inl c) (Sum.inl b_end)),
      c ∈ V(G) ∧
      glueVertex G m b e u_end = Sum.inl c ∧
      (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).Reachable u₀ u_end ∧
      q'.length < q.length :=
  excursion_to_inl_aux X' q hstart rfl hu₀

private lemma reachable_kRelNetGraph_iff {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} (X' : E(kRelNetGraph G m b) → Bool)
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (openSubgraph (kRelNetGraph G m b) X').Reachable (Sum.inl x) (Sum.inl y) ↔
      (openSubgraph G (projectedEdgeConfig X')).Reachable x y := by
  set G_sub := openSubgraph (kRelNetGraph G m b) X'
  set G_eff := openSubgraph G (projectedEdgeConfig X')
  constructor
  · intro hreach
    have hstrong :
        ∀ (n : ℕ) (a : α) (w : G_sub.Walk (Sum.inl a) (Sum.inl y)),
          w.length ≤ n → a ∈ V(G) → G_eff.Reachable a y := by
      intro n
      induction n with
      | zero =>
        intro a w hlen ha
        have hlen0 : w.length = 0 := Nat.eq_zero_of_le_zero hlen
        have ha_eq : Sum.inl a = (Sum.inl y : KRelNetVertex G m b) :=
          Graph.Walk.eq_of_length_eq_zero hlen0
        have hay : a = y := Sum.inl.inj ha_eq
        subst hay
        exact Graph.Reachable.refl (by rw [vertexSet_openSubgraph]; exact ha)
      | succ n ih =>
        intro a w hlen ha
        cases w with
        | nil =>
          exact Graph.Reachable.refl (by rw [vertexSet_openSubgraph]; exact ha)
        | @cons _ z₁ _ ek hlink p =>
          rw [Graph.Walk.length_cons] at hlen
          have hplen : p.length ≤ n := by omega
          rw [openSubgraph_isLink_iff, kRelNetGraph_isLink_iff] at hlink
          rcases hlink with ⟨hxy, _, hekX⟩
          rcases ek with ⟨e, k⟩
          have hstep :
              ∃ (u_s u_t : Fin (zeroCount (b e) (m e) + 2)),
                glueVertex G m b e u_s = Sum.inl a ∧
                glueVertex G m b e u_t = z₁ ∧
                (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).IsLink k u_s u_t := by
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨chainLeft (b e) k, chainRight (b e) k, h1.symm, h2.symm, ?_⟩
              rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
              exact ⟨Or.inl ⟨rfl, rfl⟩, by rw [edgeSet_chainGraph]; exact Set.mem_univ _, hekX⟩
            · refine ⟨chainRight (b e) k, chainLeft (b e) k, h1.symm, h2.symm, ?_⟩
              rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
              exact ⟨Or.inr ⟨rfl, rfl⟩, by rw [edgeSet_chainGraph]; exact Set.mem_univ _, hekX⟩
          rcases hstep with ⟨u_s, u_t, hu_s, hu_t, hlink_g⟩
          -- Helper to lift a gadget connection between glueVertex u_s = inl a and
          -- glueVertex u_end = inl c into G_eff.Reachable a c
          have bridge :
              ∀ {c : α} {u_end : Fin (zeroCount (b e) (m e) + 2)},
                glueVertex G m b e u_end = Sum.inl c →
                (openSubgraph (chainGraph (b e)) (gadgetConfig X' e)).Reachable u_s u_end →
                G_eff.Reachable a c := by
            intro c u_end hu_end hrg
            by_cases hac : a = c
            · subst hac
              exact Graph.Reachable.refl (by rw [vertexSet_openSubgraph]; exact ha)
            · rcases (glueVertex_eq_inl_iff G m b e u_s a).mp hu_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases (glueVertex_eq_inl_iff G m b e u_end c).mp hu_end with
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd rfl hac
              · have hproj : projectedEdgeConfig X' e = true :=
                  (projectedEdgeConfig_eq_true_iff X' e).mpr hrg
                have hG_eff : G_eff.IsLink e.1 (subEndLeft G e) (subEndRight G e) :=
                  (openSubgraph_isLink_iff G (projectedEdgeConfig X') e.1 _ _).mpr
                    ⟨isLink_subEnds G e, e.2, hproj⟩
                exact hG_eff.reachable
              · have hproj : projectedEdgeConfig X' e = true :=
                  (projectedEdgeConfig_eq_true_iff X' e).mpr hrg.symm
                have hG_eff : G_eff.IsLink e.1 (subEndRight G e) (subEndLeft G e) :=
                  (openSubgraph_isLink_iff G (projectedEdgeConfig X') e.1 _ _).mpr
                    ⟨(isLink_subEnds G e).symm, e.2, hproj⟩
                exact hG_eff.reachable
              · exact absurd rfl hac
          cases hz₁ : z₁ with
          | inl c =>
            have hu_t' : glueVertex G m b e u_t = Sum.inl c := hu_t.trans hz₁
            have hcV : c ∈ V(G) := by
              rcases (glueVertex_eq_inl_iff G m b e u_t c).mp hu_t' with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact (isLink_subEnds G e).left_mem
              · exact (isLink_subEnds G e).right_mem
            have h1 : G_eff.Reachable a c := bridge hu_t' hlink_g.reachable
            have h2 : G_eff.Reachable c y := ih c (p.copy hz₁ rfl) (by simpa using hplen) hcV
            exact h1.trans h2
          | inr s =>
            rcases s with ⟨e', j⟩
            have hu_t' : glueVertex G m b e u_t = Sum.inr ⟨e', j⟩ := hu_t.trans hz₁
            obtain ⟨rfl, _⟩ := (glueVertex_eq_inr_iff G m b e e' u_t j).mp hu_t'
            obtain ⟨c, u_end, q', hcV, hu_end, hrg, hqlen⟩ := excursion_to_inl X' p hz₁ hu_t'
            have h1 : G_eff.Reachable a c := bridge hu_end (hlink_g.reachable.trans hrg)
            have h2 : G_eff.Reachable c y := ih c q' (by omega) hcV
            exact h1.trans h2
    exact hreach.elim fun w ↦ hstrong w.length x w le_rfl hx
  · intro hreach
    have hlift_walk :
        ∀ {a d : α}, G_eff.Walk a d → a ∈ V(G) → G_sub.Reachable (Sum.inl a) (Sum.inl d) := by
      intro a d w
      induction w with
      | nil =>
        intro ha
        exact Graph.Reachable.refl (by
          rw [vertexSet_openSubgraph, vertexSet_kRelNetGraph]
          exact Or.inl ⟨_, ha, rfl⟩)
      | @cons a c d e hlink p ih =>
        intro _
        rw [openSubgraph_isLink_iff] at hlink
        rcases hlink with ⟨hGlink, heG, hproj⟩
        have hrg := (projectedEdgeConfig_eq_true_iff X' ⟨e, heG⟩).mp hproj
        have hstep : G_sub.Reachable (Sum.inl a) (Sum.inl c) := by
          refine hrg.elim fun wg ↦ ?_
          have hlift := lift_gadget_walk X' ⟨e, heG⟩ wg
          rw [glueVertex_zero, glueVertex_last] at hlift
          rcases (isLink_subEnds G ⟨e, heG⟩).eq_and_eq_or_eq_and_eq hGlink with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlift
          · exact hlift.symm
        exact hstep.trans (ih hGlink.right_mem)
    exact hreach.elim fun w ↦ hlift_walk w hx

/-- `K`-connectivity in `G'` agrees with `K`-connectivity in `G` under `projectedEdgeConfig`. -/
theorem kRelNetGraph_isKConnected_iff {G : Graph α β} {m : E(G) → ℕ}
    {b : (e : E(G)) → Fin (m e) → Bool} {K : Set α} (hK : K ⊆ V(G))
    (X' : E(kRelNetGraph G m b) → Bool) :
    IsKConnected (openSubgraph (kRelNetGraph G m b) X') (kRelNetTerminals G m b K) ↔
      IsKConnected (openSubgraph G (projectedEdgeConfig X')) K := by
  simp only [isKConnected_iff, kRelNetTerminals, Set.mem_image]
  constructor
  · intro h u v hu hv
    exact (reachable_kRelNetGraph_iff X' (hK hu) (hK hv)).mp (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩)
  · rintro h _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact (reachable_kRelNetGraph_iff X' (hK hu) (hK hv)).mpr (h hu hv)

/-! ### Reliability Preservation and Theorem 3 -/

/-- The fiber of unweighted realizations `X'` projecting to a given realization `X` on `G`
has total uniform probability equal to `realizationProb G p X`. -/
private lemma sum_fiber_realizationProb_half (G : Graph α β) [Fintype E(G)]
    (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool)
    [DecidableEq E(kRelNetGraph G m b)]
    (p : E(G) → ℝ) (hp : ∀ e : E(G), 1 - p e = dyadicValue (b e))
    (X : E(G) → Bool) :
    ∑ X' ∈ Finset.univ.filter (fun X' : E(kRelNetGraph G m b) → Bool ↦
        projectedEdgeConfig X' = X),
        realizationProb (kRelNetGraph G m b) (fun _ ↦ (1 / 2 : ℝ)) X' =
      realizationProb G p X := by
  classical
  -- Rewrite LHS via the per-gadget equivalence `gadgetConfigEquiv`
  have hM : Fintype.card E(kRelNetGraph G m b) = ∑ e : E(G), m e :=
    kRelNetGraph_card_edges G m b
  have hprob_split :
      ∀ X' : E(kRelNetGraph G m b) → Bool,
        realizationProb (kRelNetGraph G m b) (fun _ ↦ (1 / 2 : ℝ)) X' =
          ∏ e : E(G), realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ))
            (gadgetConfig X' e) := by
    intro X'
    rw [realizationProb_half, hM]
    have hprod :
        (∏ e : E(G), realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ))
          (gadgetConfig X' e)) =
        ∏ e : E(G), (1 / 2 : ℝ) ^ m e := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [realizationProb_half, chainGraph_card_edges]
    rw [hprod, Finset.prod_pow_eq_pow_sum]
  -- Define the per-edge subset of gadget realizations matching `X e`
  let S : (e : E(G)) → Finset (E(chainGraph (b e)) → Bool) := fun e ↦
    if X e = true then
      safeDomainFinset (chainGraph (b e)) (chainTerminals (b e))
    else
      failureDomainFinset (chainGraph (b e)) (chainTerminals (b e))
  -- Product of per-edge fiber sums equals the realization probability of `X`
  have hS_sum :
      ∀ e : E(G),
        ∑ Y ∈ S e, realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) Y =
          if X e = true then 1 - p e else p e := by
    intro e
    cases hXe : X e
    · simp only [S, hXe, Bool.false_eq_true, ↓reduceIte]
      rw [← unreliability_eq_sum_failureDomain, chainGraph_unreliability_half, ← hp e]
      ring
    · simp only [S, hXe, ↓reduceIte]
      rw [← reliability_eq_sum_safeDomain, chainGraph_reliability_half, ← hp e]
  -- Reindex the LHS sum over `Fintype.piFinset S` via `gadgetConfigEquiv`
  have hbij :
      (∑ X' ∈ Finset.univ.filter (fun X' : E(kRelNetGraph G m b) → Bool ↦
          projectedEdgeConfig X' = X),
          realizationProb (kRelNetGraph G m b) (fun _ ↦ (1 / 2 : ℝ)) X') =
      ∑ Y ∈ Fintype.piFinset S,
        ∏ e : E(G), realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) (Y e) := by
    refine Finset.sum_bij (fun X' _ ↦ gadgetConfig X') ?_ ?_ ?_ ?_
    · intro X' hX'
      rw [Finset.mem_filter] at hX'
      rw [Fintype.mem_piFinset]
      intro e
      have he : projectedEdgeConfig X' e = X e := congrFun hX'.2 e
      cases hXe : X e
      · simp only [S, hXe, Bool.false_eq_true, ↓reduceIte, mem_failureDomainFinset_iff,
          mem_failureDomain_iff, chainGraph_isKConnected_iff]
        intro hreach
        have htrue := (projectedEdgeConfig_eq_true_iff X' e).mpr hreach
        rw [he, hXe] at htrue
        exact Bool.false_ne_true htrue
      · simp only [S, hXe, ↓reduceIte, mem_safeDomainFinset_iff, mem_safeDomain_iff,
          chainGraph_isKConnected_iff]
        exact (projectedEdgeConfig_eq_true_iff X' e).mp (he.trans hXe)
    · intro X₁ _ X₂ _ hEq
      exact (gadgetConfigEquiv G m b).injective hEq
    · intro Y hY
      rw [Fintype.mem_piFinset] at hY
      refine ⟨(gadgetConfigEquiv G m b).symm Y, ?_, (gadgetConfigEquiv G m b).apply_symm_apply Y⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext e
      have hge : gadgetConfig ((gadgetConfigEquiv G m b).symm Y) e = Y e :=
        congrFun ((gadgetConfigEquiv G m b).apply_symm_apply Y) e
      cases hXe : X e
      · have hYe := hY e
        simp only [S, hXe, Bool.false_eq_true, ↓reduceIte, mem_failureDomainFinset_iff,
          mem_failureDomain_iff, chainGraph_isKConnected_iff] at hYe
        rw [Bool.eq_false_iff]
        intro htrue
        have hreach := (projectedEdgeConfig_eq_true_iff _ e).mp htrue
        rw [hge] at hreach
        exact hYe hreach
      · have hYe := hY e
        simp only [S, hXe, ↓reduceIte, mem_safeDomainFinset_iff, mem_safeDomain_iff,
          chainGraph_isKConnected_iff] at hYe
        rw [projectedEdgeConfig_eq_true_iff, hge]
        exact hYe
    · intro X' _
      exact hprob_split X'
  have hpi_eq :
      (∑ Y ∈ Fintype.piFinset S,
        ∏ e : E(G), realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) (Y e)) =
      ∑ Y : (e : E(G)) → E(chainGraph (b e)) → Bool,
        ∏ e : E(G),
          if Y e ∈ S e then realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) (Y e)
          else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset S))]
    · refine Finset.sum_congr rfl fun Y hY ↦ ?_
      rw [Fintype.mem_piFinset] at hY
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [ite_eq_left (hY e)]
    · intro Y _ hY
      rw [Fintype.mem_piFinset] at hY
      push Not at hY
      obtain ⟨e, he⟩ := hY
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
  have hprod_sum :
      (∑ Y : (e : E(G)) → E(chainGraph (b e)) → Bool,
        ∏ e : E(G),
          if Y e ∈ S e then realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) (Y e)
          else 0) =
      ∏ e : E(G), ∑ Y : E(chainGraph (b e)) → Bool,
        if Y ∈ S e then realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) Y else 0 :=
    (Fintype.prod_sum (fun e Y ↦
      if Y ∈ S e then realizationProb (chainGraph (b e)) (fun _ ↦ (1 / 2 : ℝ)) Y else 0)).symm
  rw [hbij, hpi_eq, hprod_sum, realizationProb_eq_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact hS_sum e

/-- **Reliability preservation under Step 1 of Algorithm 1 (`alg:relnet`, `main.tex:372`,
`main.tex:381`)**: replacing each edge $e \in E(G)$ by `chainGraph (b e)` with
$1 - p_e = \mathrm{dyadicValue}(b_e)$ preserves `K`-terminal unreliability:
$u_G(P) = u_{G'}(P_{1/2})$. -/
theorem unreliability_kRelNetGraph_eq (G : Graph α β) [Fintype E(G)]
    {K : Set α} (hK : K ⊆ V(G))
    (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool)
    (p : E(G) → ℝ) (hp : ∀ e : E(G), 1 - p e = dyadicValue (b e)) :
    unreliability G K p =
      unreliability (kRelNetGraph G m b) (kRelNetTerminals G m b K) (fun _ ↦ (1 / 2 : ℝ)) := by
  classical
  rw [unreliability_eq_sum_failureDomain, unreliability_eq_sum_failureDomain]
  have hpart :
      ∑ X' ∈ failureDomainFinset (kRelNetGraph G m b) (kRelNetTerminals G m b K),
          realizationProb (kRelNetGraph G m b) (fun _ ↦ (1 / 2 : ℝ)) X' =
        ∑ X ∈ failureDomainFinset G K,
          ∑ X' ∈ Finset.univ.filter (fun X' : E(kRelNetGraph G m b) → Bool ↦
              projectedEdgeConfig X' = X),
            realizationProb (kRelNetGraph G m b) (fun _ ↦ (1 / 2 : ℝ)) X' := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := failureDomainFinset (kRelNetGraph G m b) (kRelNetTerminals G m b K))
      (t := failureDomainFinset G K)
      (g := projectedEdgeConfig)]
    · refine Finset.sum_congr rfl fun X hX ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext X'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_failureDomainFinset_iff,
        mem_failureDomain_iff] at hX ⊢
      constructor
      · exact fun h ↦ h.2
      · intro heq
        refine ⟨?_, heq⟩
        rw [kRelNetGraph_isKConnected_iff hK, heq]
        exact hX
    · intro X' hX'
      rw [mem_failureDomainFinset_iff, mem_failureDomain_iff] at hX' ⊢
      rwa [← kRelNetGraph_isKConnected_iff hK]
  rw [hpart]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  exact (sum_fiber_realizationProb_half G m b p hp X).symm

/-- **Theorem 3 (`th:3`, `main.tex:365-373`)**: Given an instance $(G, P)$ of the
$\mathcal{K}$-terminal reliability problem whose edge survival probabilities have binary
representations $1 - p_e = 0.b_{e,1} \cdots b_{e,m_e}$, letting $G'$ be the substituted
unweighted graph (Algorithm 1, Step 1) and $M = \sum_{e \in E} m_e = |E'|$ (Step 2),
$$u_G(P) = \frac{\#F_{\mathcal{K}}(G')}{2^M}.$$ -/
theorem kRelNet_unreliability_eq (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    {K : Set α} (hK : K ⊆ V(G))
    (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool)
    (p : E(G) → ℝ) (hp : ∀ e : E(G), 1 - p e = dyadicValue (b e)) :
    unreliability G K p =
      (projectedCount (kRelNetCNF (kRelNetGraph G m b) (kRelNetTerminals G m b K)) : ℝ) /
        (2 : ℝ) ^ (∑ e : E(G), m e) := by
  rw [unreliability_kRelNetGraph_eq G hK m b p hp,
    unreliability_half_eq_projectedCount_div (kRelNetGraph G m b)
      (kRelNetTerminals_subset G m b hK),
    kRelNetGraph_card_edges]

end SubstitutionGraph

/-! ### Multiplicative vs. Relative Error and Algorithm 1 PAC Guarantee (§2.5, `main.tex:388`) -/

section PACGuarantees

/-- For any $\epsilon > 0$, $1 - \epsilon < 1 / (1 + \epsilon)$ (`main.tex:388`). -/
theorem one_sub_lt_inv_one_add {ε : ℝ} (hε : 0 < ε) : 1 - ε < 1 / (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  rw [lt_div_iff₀ hpos]
  nlinarith

/-- Pointwise comparison: strict multiplicative error bounds
$u / (1 + \epsilon) < \hat{u} < (1 + \epsilon) u$ imply strict relative error
$|\hat{u} - u| / u < \epsilon$ (`main.tex:388`). -/
theorem abs_sub_div_lt_of_mult_bounds {u uhat ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    (hlo : u / (1 + ε) < uhat) (hhi : uhat < (1 + ε) * u) :
    |uhat - u| / u < ε := by
  rw [div_lt_iff₀ hu, abs_lt]
  have h1 : 1 - ε < 1 / (1 + ε) := one_sub_lt_inv_one_add hε
  have hlow : (1 - ε) * u < u / (1 + ε) := by
    rw [div_eq_mul_inv, mul_comm u, ← one_div]
    exact mul_lt_mul_of_pos_right h1 hu
  constructor <;> linarith

/-- Pointwise comparison (non-strict): multiplicative bounds
$u / (1 + \epsilon) \le \hat{u} \le (1 + \epsilon) u$ imply $|\hat{u} - u| / u \le \epsilon$. -/
theorem abs_sub_div_le_of_mult_bounds {u uhat ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    (hlo : u / (1 + ε) ≤ uhat) (hhi : uhat ≤ (1 + ε) * u) :
    |uhat - u| / u ≤ ε := by
  rw [div_le_iff₀ hu, abs_le]
  have h1 : 1 - ε < 1 / (1 + ε) := one_sub_lt_inv_one_add hε
  have hlow : (1 - ε) * u < u / (1 + ε) := by
    rw [div_eq_mul_inv, mul_comm u, ← one_div]
    exact mul_lt_mul_of_pos_right h1 hu
  constructor <;> linarith

/-- Multiplicative $(\epsilon, \delta)$-guarantees imply relative-error PAC guarantees
(for strict open multiplicative interval; `main.tex:388`). -/
theorem isPACApprox_of_strict_mult_approx {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {est : Ω → ℝ} (hest : Measurable est) {target ε δ : ℝ}
    (ht : 0 < target) (hε : 0 < ε)
    (hmult : 1 - δ ≤ μ.real {ω | target / (1 + ε) < est ω ∧ est ω < (1 + ε) * target}) :
    IsPACApprox μ est target ε δ := by
  rw [isPACApprox_iff]
  set A : Set Ω := {ω | target / (1 + ε) < est ω ∧ est ω < (1 + ε) * target}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const hest).inter (measurableSet_lt hest measurable_const)
  have hsub : {ω | ε ≤ |est ω - target| / target} ⊆ Aᶜ := by
    intro ω hω hA
    exact not_lt_of_ge hω (abs_sub_div_lt_of_mult_bounds ht hε hA.1 hA.2)
  have hcompl : μ.real Aᶜ = 1 - μ.real A := by
    rw [probReal_compl_eq_one_sub hA_meas]
  have hle : μ.real {ω | ε ≤ |est ω - target| / target} ≤ μ.real Aᶜ :=
    measureReal_mono hsub
  linarith

/-- Non-strict multiplicative $(\epsilon, \delta)$-guarantees imply that the probability of
strictly exceeding relative error $\epsilon$ is at most $\delta$ (`main.tex:388`). -/
theorem strict_rel_err_le_of_isMultApprox {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {est : Ω → ℝ} (hest : Measurable est) {target ε δ : ℝ}
    (ht : 0 < target) (hε : 0 < ε) (hmult : IsMultApprox μ est target ε δ) :
    μ.real {ω | ε < |est ω - target| / target} ≤ δ := by
  rw [isMultApprox_iff] at hmult
  set A : Set Ω := {ω | target / (1 + ε) ≤ est ω ∧ est ω ≤ (1 + ε) * target}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const hest).inter (measurableSet_le hest measurable_const)
  have hsub : {ω | ε < |est ω - target| / target} ⊆ Aᶜ := by
    intro ω hω hA
    exact not_le_of_gt hω (abs_sub_div_le_of_mult_bounds ht hε hA.1 hA.2)
  have hcompl : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA_meas
  have hle : μ.real {ω | ε < |est ω - target| / target} ≤ μ.real Aᶜ :=
    measureReal_mono hsub
  linarith

/-- Counterexample showing the converse fails (`main.tex:388`): relative-error $(\epsilon, \delta)$
guarantees do not imply multiplicative $(\epsilon, \delta)$ guarantees. -/
theorem exists_isPACApprox_not_isMultApprox :
    ∃ (est : Unit → ℝ),
      IsPACApprox (Measure.dirac ()) est 1 (1 / 2) (1 / 4) ∧
      ¬ IsMultApprox (Measure.dirac ()) est 1 (1 / 2) (1 / 4) := by
  refine ⟨fun _ ↦ 3 / 5, ?_, ?_⟩
  · rw [isPACApprox_iff]
    have hempty : {ω : Unit | (1 / 2 : ℝ) ≤ |(3 / 5 : ℝ) - 1| / 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      norm_num
    rw [hempty, measureReal_empty]
    norm_num
  · rw [isMultApprox_iff]
    have hempty :
        {ω : Unit | (1 : ℝ) / (1 + 1 / 2) ≤ (3 / 5 : ℝ) ∧ (3 / 5 : ℝ) ≤ (1 + 1 / 2) * 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      norm_num
    rw [hempty, measureReal_empty]
    norm_num

/-- **Algorithm 1 (`alg:relnet`, Step 3, `main.tex:383-388`) PAC guarantee**: if an approximate
projected model counter outputs $\overline{\#F_{\mathcal{K}}}$ satisfying an $(\epsilon, \delta)$
PAC guarantee for $\#F_{\mathcal{K}}(G')$, then $\hat{u}_G(P) = \overline{\#F_{\mathcal{K}}} / 2^M$
satisfies the $(\epsilon, \delta)$ PAC guarantee for $u_G(P)$. -/
theorem kRelNet_pac_of_counter_pac {α β Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] {K : Set α} (hK : K ⊆ V(G))
    (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool)
    (p : E(G) → ℝ) (hp : ∀ e : E(G), 1 - p e = dyadicValue (b e))
    {estCount : Ω → ℝ} {ε δ : ℝ}
    (hcounter : IsPACApprox μ estCount
      (projectedCount (kRelNetCNF (kRelNetGraph G m b) (kRelNetTerminals G m b K)) : ℝ) ε δ) :
    IsPACApprox μ (fun ω ↦ estCount ω / (2 : ℝ) ^ (∑ e : E(G), m e))
      (unreliability G K p) ε δ := by
  rw [isPACApprox_iff] at hcounter ⊢
  rw [kRelNet_unreliability_eq G hK m b p hp]
  set M := ∑ e : E(G), m e
  set c : ℝ := (projectedCount (kRelNetCNF (kRelNetGraph G m b) (kRelNetTerminals G m b K)) : ℝ)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hset :
      {ω | ε ≤ |estCount ω / (2 : ℝ) ^ M - c / (2 : ℝ) ^ M| / (c / (2 : ℝ) ^ M)} =
        {ω | ε ≤ |estCount ω - c| / c} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hEq : |estCount ω / (2 : ℝ) ^ M - c / (2 : ℝ) ^ M| / (c / (2 : ℝ) ^ M) =
        |estCount ω - c| / c := by
      rw [← sub_div, abs_div, abs_of_pos hpow, div_div_div_cancel_right₀ (ne_of_gt hpow)]
    rw [hEq]
  rw [hset]
  exact hcounter

/-- Multiplicative $(\epsilon, \delta)$ guarantee transfer for Algorithm 1 (`alg:relnet`, Step 3,
`main.tex:383-388`): if ApproxMC2 outputs a multiplicative $(\epsilon, \delta)$-approximation of
$\#F_{\mathcal{K}}(G')$, then $\overline{\#F_{\mathcal{K}}} / 2^M$ is a multiplicative
$(\epsilon, \delta)$-approximation of $u_G(P)$. -/
theorem kRelNet_mult_of_counter_mult {α β Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Graph α β) [Fintype V(G)] [Fintype E(G)] {K : Set α} (hK : K ⊆ V(G))
    (m : E(G) → ℕ) (b : (e : E(G)) → Fin (m e) → Bool)
    (p : E(G) → ℝ) (hp : ∀ e : E(G), 1 - p e = dyadicValue (b e))
    {estCount : Ω → ℝ} {ε δ : ℝ}
    (hcounter : IsMultApprox μ estCount
      (projectedCount (kRelNetCNF (kRelNetGraph G m b) (kRelNetTerminals G m b K)) : ℝ) ε δ) :
    IsMultApprox μ (fun ω ↦ estCount ω / (2 : ℝ) ^ (∑ e : E(G), m e))
      (unreliability G K p) ε δ := by
  rw [isMultApprox_iff] at hcounter ⊢
  rw [kRelNet_unreliability_eq G hK m b p hp]
  set M := ∑ e : E(G), m e
  set c : ℝ := (projectedCount (kRelNetCNF (kRelNetGraph G m b) (kRelNetTerminals G m b K)) : ℝ)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hset :
      {ω | (c / (2 : ℝ) ^ M) / (1 + ε) ≤ estCount ω / (2 : ℝ) ^ M ∧
          estCount ω / (2 : ℝ) ^ M ≤ (1 + ε) * (c / (2 : ℝ) ^ M)} =
        {ω | c / (1 + ε) ≤ estCount ω ∧ estCount ω ≤ (1 + ε) * c} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have h1 : (c / (2 : ℝ) ^ M) / (1 + ε) = (c / (1 + ε)) / (2 : ℝ) ^ M := by ring
    have h2 : (1 + ε) * (c / (2 : ℝ) ^ M) = ((1 + ε) * c) / (2 : ℝ) ^ M := by ring
    rw [h1, h2, div_le_div_iff_of_pos_right hpow, div_le_div_iff_of_pos_right hpow]
  rw [hset]
  exact hcounter

end PACGuarantees

/-! ### Complete Figure 1 End-to-End Witness (`fig:relnet`, `main.tex:269-324`) -/

section Figure1Witness

/-- The 4-vertex, 4-edge diamond graph $(G, P)$ of Figure 1(a) (`main.tex:271-285`):
vertices `0 = a, 1 = b, 2 = c, 3 = d`, edges `e₁=(a,b), e₂=(a,c), e₃=(b,d), e₄=(c,d)`. -/
def fig1Graph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    match e with
    | 0 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    | 1 => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
    | 2 => (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
    | 3 => (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  isLink_symm e _ := ⟨fun u v h ↦ by fin_cases e <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    fin_cases e
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, 3, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Vertex set of `fig1Graph` is `Set.univ`. -/
@[simp]
theorem vertexSet_fig1Graph : V(fig1Graph) = Set.univ := by
  rfl

/-- Edge set of `fig1Graph` is `Set.univ`. -/
@[simp]
theorem edgeSet_fig1Graph : E(fig1Graph) = Set.univ := by
  rfl

/-- `Fintype` instance on `V(fig1Graph)`. -/
instance instFintypeVertexSetFig1Graph : Fintype V(fig1Graph) :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun v ↦ ⟨v, by rw [vertexSet_fig1Graph]; exact Set.mem_univ v⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Fintype` instance on `E(fig1Graph)`. -/
instance instFintypeEdgeSetFig1Graph : Fintype E(fig1Graph) :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun e ↦ ⟨e, by rw [edgeSet_fig1Graph]; exact Set.mem_univ e⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma fig1_isKConnected_iff (X : E(fig1Graph) → Bool) :
    IsKConnected (openSubgraph fig1Graph X) ({0, 3} : Set (Fin 4)) ↔
      (X ⟨0, Set.mem_univ _⟩ = true ∧ X ⟨2, Set.mem_univ _⟩ = true) ∨
      (X ⟨1, Set.mem_univ _⟩ = true ∧ X ⟨3, Set.mem_univ _⟩ = true) := by
  have hmemV : ∀ v : Fin 4, v ∈ V(openSubgraph fig1Graph X) := fun _ ↦ by
    rw [vertexSet_openSubgraph]; exact Set.mem_univ _
  have hreach_iff :
      (openSubgraph fig1Graph X).Reachable 0 3 ↔
        (X ⟨0, Set.mem_univ _⟩ = true ∧ X ⟨2, Set.mem_univ _⟩ = true) ∨
        (X ⟨1, Set.mem_univ _⟩ = true ∧ X ⟨3, Set.mem_univ _⟩ = true) := by
    constructor
    · intro hreach
      -- If neither path is fully open, no walk can connect 0 to 3.
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨htop, hbot⟩
      -- Define S : Fin 4 → Bool separating 0 from 3 along open edges.
      let S : Fin 4 → Bool := fun v ↦
        match v with
        | 0 => true
        | 1 => X ⟨0, Set.mem_univ _⟩
        | 2 => X ⟨1, Set.mem_univ _⟩
        | 3 => false
      have hpres :
          ∀ {a b : Fin 4}, (openSubgraph fig1Graph X).Walk a b → S a = true → S b = true := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons x y z e hlink _ ih =>
          intro hSx
          apply ih
          rw [openSubgraph_isLink_iff] at hlink
          rcases hlink with ⟨hGlink, _, heX⟩
          fin_cases e <;> simp only [fig1Graph] at hGlink
          · rcases hGlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact heX
            · rfl
          · rcases hGlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact heX
            · rfl
          · rcases hGlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd heX (htop hSx)
            · simp [S] at hSx
          · rcases hGlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd heX (hbot hSx)
            · simp [S] at hSx
      exact hreach.elim fun w ↦ Bool.false_ne_true (hpres w rfl)
    · rintro (⟨h0, h2⟩ | ⟨h1, h3⟩)
      · have hl0 : (openSubgraph fig1Graph X).IsLink 0 0 1 :=
          (openSubgraph_isLink_iff _ _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, h0⟩
        have hl2 : (openSubgraph fig1Graph X).IsLink 2 1 3 :=
          (openSubgraph_isLink_iff _ _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, h2⟩
        exact hl0.reachable.trans hl2.reachable
      · have hl1 : (openSubgraph fig1Graph X).IsLink 1 0 2 :=
          (openSubgraph_isLink_iff _ _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, h1⟩
        have hl3 : (openSubgraph fig1Graph X).IsLink 3 2 3 :=
          (openSubgraph_isLink_iff _ _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, h3⟩
        exact hl1.reachable.trans hl3.reachable
  rw [isKConnected_iff]
  constructor
  · intro h
    exact hreach_iff.mp (h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro h u v hu hv
    have hr := hreach_iff.mpr h
    rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact Graph.Reachable.refl (hmemV _)
    · rw [Set.mem_singleton_iff] at hv'; subst hv'; exact hr
    · rw [Set.mem_singleton_iff] at hu'; subst hu'; exact hr.symm
    · rw [Set.mem_singleton_iff] at hu' hv'; subst hu'; subst hv'
      exact Graph.Reachable.refl (hmemV _)

/-- **End-to-end Figure 1 witness (`fig:relnet`, `main.tex:269-324`)**: for the 4-vertex diamond
graph with $\mathcal{K} = \{a, d\}$ and edge failure probabilities
$(p_{e_1}, p_{e_2}, p_{e_3}, p_{e_4}) = (1/2, 3/8, 1/2, 1/2)$, the substituted unweighted graph
$G'$ has $|V'| = 5$, $M = |E'| = 6$, exact projected model count $\#F_{\mathcal{K}}(G') = 33$,
and unreliability $u_G(P) = 33 / 64$. -/
theorem fig1_diamond_kRelNet_witness :
    let p : E(fig1Graph) → ℝ := fun e ↦ if e.1 = 1 then 3 / 8 else 1 / 2
    let m : E(fig1Graph) → ℕ := fun e ↦
      match e.1 with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 3
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => 1
    let b : (e : E(fig1Graph)) → Fin (m e) → Bool := fun e ↦
      match e with
      | ⟨⟨0, _⟩, _⟩ => ![true]
      | ⟨⟨1, _⟩, _⟩ => ![true, false, true]
      | ⟨⟨2, _⟩, _⟩ => ![true]
      | ⟨⟨3, _⟩, _⟩ => ![true]
    let G' := kRelNetGraph fig1Graph m b
    let K' := kRelNetTerminals fig1Graph m b ({0, 3} : Set (Fin 4))
    unreliability fig1Graph ({0, 3} : Set (Fin 4)) p = 33 / 64 ∧
      Fintype.card V(G') = 5 ∧
      Fintype.card E(G') = 6 ∧
      projectedCount (kRelNetCNF G' K') = 33 := by
  classical
  intro p m b G' K'
  have hp : ∀ e : E(fig1Graph), 1 - p e = dyadicValue (b e) := by
    intro ⟨e, he⟩
    fin_cases e
    · dsimp only [p, b, m]
      rw [dyadicValue_eq_sum, Fin.sum_univ_one]
      norm_num
    · dsimp only [p, b, m]
      rw [dyadicValue_eq_sum, Fin.sum_univ_three]
      norm_num
    · dsimp only [p, b, m]
      rw [dyadicValue_eq_sum, Fin.sum_univ_one]
      norm_num
    · dsimp only [p, b, m]
      rw [dyadicValue_eq_sum, Fin.sum_univ_one]
      norm_num
  have hu : unreliability fig1Graph ({0, 3} : Set (Fin 4)) p = 33 / 64 := by
    rw [unreliability_eq_one_sub_reliability, reliability_eq_sum_safeDomain]
    -- Reindex configurations of `fig1Graph` as `Bool × Bool × Bool × Bool`
    let eConf : (E(fig1Graph) → Bool) ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun X ↦
          (X ⟨0, Set.mem_univ _⟩, X ⟨1, Set.mem_univ _⟩,
           X ⟨2, Set.mem_univ _⟩, X ⟨3, Set.mem_univ _⟩)
        invFun := fun t e ↦
          match e.1 with
          | 0 => t.1
          | 1 => t.2.1
          | 2 => t.2.2.1
          | 3 => t.2.2.2
        left_inv := fun X ↦ by
          ext ⟨e, he⟩
          fin_cases e <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have hprob :
        ∀ X : E(fig1Graph) → Bool,
          realizationProb fig1Graph p X =
            (if X ⟨0, Set.mem_univ _⟩ then (1 / 2 : ℝ) else 1 / 2) *
            (if X ⟨1, Set.mem_univ _⟩ then (5 / 8 : ℝ) else 3 / 8) *
            (if X ⟨2, Set.mem_univ _⟩ then (1 / 2 : ℝ) else 1 / 2) *
            (if X ⟨3, Set.mem_univ _⟩ then (1 / 2 : ℝ) else 1 / 2) := by
      intro X
      rw [realizationProb_eq_prod]
      have hprod4 :
          (∏ e : E(fig1Graph), if X e = true then 1 - p e else p e) =
            ∏ i : Fin 4, if X ⟨i, Set.mem_univ _⟩ = true then
              1 - p ⟨i, Set.mem_univ _⟩ else p ⟨i, Set.mem_univ _⟩ :=
        Fintype.prod_equiv
          { toFun := fun e ↦ e.1
            invFun := fun i ↦ ⟨i, Set.mem_univ _⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
      rw [hprod4, Fin.prod_univ_four]
      simp only [p, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      norm_num
    have hsum :
        (∑ X ∈ safeDomainFinset fig1Graph ({0, 3} : Set (Fin 4)), realizationProb fig1Graph p X) =
          31 / 64 := by
      have hfilt :
          (∑ X ∈ safeDomainFinset fig1Graph ({0, 3} : Set (Fin 4)), realizationProb fig1Graph p X) =
            ∑ t : Bool × Bool × Bool × Bool,
              if (t.1 = true ∧ t.2.2.1 = true) ∨ (t.2.1 = true ∧ t.2.2.2 = true) then
                (if t.1 then (1 / 2 : ℝ) else 1 / 2) *
                (if t.2.1 then (5 / 8 : ℝ) else 3 / 8) *
                (if t.2.2.1 then (1 / 2 : ℝ) else 1 / 2) *
                (if t.2.2.2 then (1 / 2 : ℝ) else 1 / 2)
              else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun X _ ↦ eConf X) ?_ ?_ ?_ ?_
        · intro X hX
          rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, fig1_isKConnected_iff] at hX
          simpa [eConf] using hX
        · intro X₁ _ X₂ _ hEq; exact eConf.injective hEq
        · intro t ht
          rw [Finset.mem_filter] at ht
          refine ⟨eConf.symm t, ?_, eConf.apply_symm_apply t⟩
          rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, fig1_isKConnected_iff]
          simpa [eConf] using ht.2
        · intro X _
          exact hprob X
      rw [hfilt]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
    rw [hsum]
    norm_num
  have hM : ∑ e : E(fig1Graph), m e = 6 := by
    have hsum4 : (∑ e : E(fig1Graph), m e) = ∑ i : Fin 4, m ⟨i, Set.mem_univ _⟩ :=
      Fintype.sum_equiv
        { toFun := fun e ↦ e.1
          invFun := fun i ↦ ⟨i, Set.mem_univ _⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
    rw [hsum4, Fin.sum_univ_four]
    simp [m]
  have hE' : Fintype.card E(G') = 6 := by
    rw [kRelNetGraph_card_edges, hM]
  have hV' : Fintype.card V(G') = 5 := by
    rw [kRelNetGraph_card_vertices]
    have hV : Fintype.card V(fig1Graph) = 4 := by
      have heq : V(fig1Graph) ≃ Fin 4 :=
        { toFun := fun v ↦ v.1
          invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    have hZ : (∑ e : E(fig1Graph), zeroCount (b e) (m e)) = 1 := by
      have hsum4 :
          (∑ e : E(fig1Graph), zeroCount (b e) (m e)) =
            ∑ i : Fin 4, zeroCount (b ⟨i, Set.mem_univ _⟩) (m ⟨i, Set.mem_univ _⟩) :=
        Fintype.sum_equiv
          { toFun := fun e ↦ e.1
            invFun := fun i ↦ ⟨i, Set.mem_univ _⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
      rw [hsum4, Fin.sum_univ_four]
      have hz_one : zeroCount (![true] : Fin 1 → Bool) 1 = 0 := by
        have h1 := zeroCount_succ (![true] : Fin 1 → Bool) 0
        simpa [zeroCount_zero] using h1
      have hz_three : zeroCount (![true, false, true] : Fin 3 → Bool) 3 = 1 := by
        have h1 := zeroCount_succ (![true, false, true] : Fin 3 → Bool) 0
        have h2 := zeroCount_succ (![true, false, true] : Fin 3 → Bool) 1
        have h3 := zeroCount_succ (![true, false, true] : Fin 3 → Bool) 2
        simp only [Fin.val_zero, zeroCount_zero, Matrix.cons_val_zero, Bool.true_eq_false,
          ↓reduceIte, zero_add] at h1
        simp only [Fin.val_one, h1, Matrix.cons_val_one, zero_add] at h2
        simp only [Fin.val_two, h2, Matrix.cons_val, Bool.true_eq_false, ↓reduceIte, add_zero] at h3
        exact h3
      dsimp only [b, m]
      rw [hz_one, hz_three]
    rw [hV, hZ]
  have hcount : projectedCount (kRelNetCNF G' K') = 33 := by
    have hthm := kRelNet_unreliability_eq fig1Graph (K := ({0, 3} : Set (Fin 4)))
      (fun _ _ ↦ Set.mem_univ _) m b p hp
    rw [hu, hM] at hthm
    have hreal : (projectedCount (kRelNetCNF G' K') : ℝ) = 33 := by
      linarith
    exact_mod_cast hreal
  exact ⟨hu, hV', hE', hcount⟩

end Figure1Witness

end Papers.arxiv_1806_00917
