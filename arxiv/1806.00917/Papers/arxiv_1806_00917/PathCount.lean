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

public import Papers.arxiv_1806_00917.Defs

/-!
# Reduction from Unweighted K-Terminal Reliability to Projected Model Counting

Formalization of Lemma 1 (`lm:pathcount`, `main.tex:335-350`) of Paredes, Duenas-Osorio, Meel,
and Vardi (`arXiv:1806.00917`):

* `projectedModels_kRelNetCNF_eq_failureDomain`: $R_{F_{\mathcal{K}}} = \Omega_f$ for any finite
  multigraph `G` and terminal set `K ⊆ V(G)`.
* `projectedCount_kRelNetCNF_eq_card_failureDomain`: $\#F_{\mathcal{K}} = |\Omega_f|$ (Lemma 1,
  part 1).
* `unreliability_half_eq_projectedCount_div`: $u_G(P_{1/2}) = \#F_{\mathcal{K}} / 2^{|E|}$
  (Lemma 1, part 2).
* Concrete worked witnesses for the Boolean counting examples of Section 2.2 (`main.tex:263-265`).
-/

public section

namespace Papers.arxiv_1806_00917

open Cslib.Logic.PL
open scoped Graph

section PathCount

variable {α β : Type*}

private lemma walk_preserves_aux_true {G : Graph α β} {X : E(G) → Bool} {S : V(G) → Bool}
    (hEdge : ∀ (e : E(G)) (u v : V(G)),
      G.IsLink e.1 u.1 v.1 → X e = true → S u = true → S v = true)
    {a b : α} (w : (openSubgraph G X).Walk a b) (ha : a ∈ V(G)) (hb : b ∈ V(G))
    (hSa : S ⟨a, ha⟩ = true) :
    S ⟨b, hb⟩ = true := by
  induction w with
  | nil => exact hSa
  | @cons x y z e hlink _ ih =>
    rw [openSubgraph_isLink_iff] at hlink
    rcases hlink with ⟨hGlink, heG, hXe⟩
    have hSy : S ⟨y, hGlink.right_mem⟩ = true :=
      hEdge ⟨e, heG⟩ ⟨x, ha⟩ ⟨y, hGlink.right_mem⟩ hGlink hXe hSa
    exact ih hGlink.right_mem hb hSy

/-- **Core bijection of Lemma 1 (`lm:pathcount`, `main.tex:335-350`)**: the projected models
$R_{F_{\mathcal{K}}}$ of the $\Sigma_1^1$ formula $F_{\mathcal{K}}$ coincide with the failure
domain $\Omega_f$ for any finite multigraph `G` and terminal set `K ⊆ V(G)`. -/
theorem projectedModels_kRelNetCNF_eq_failureDomain (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    {K : Set α} (hK : K ⊆ V(G)) :
    projectedModels (kRelNetCNF G K) = failureDomain G K := by
  classical
  ext X
  rw [mem_projectedModels_iff, mem_failureDomain_iff, isKConnected_iff]
  constructor
  · rintro ⟨S, hS⟩ hconn
    rw [kRelNetCNF_eval_iff] at hS
    rcases hS with ⟨⟨j, hjK, hSj⟩, ⟨k, hkK, hSk⟩, hEdge⟩
    have hreach : (openSubgraph G X).Reachable j.1 k.1 := hconn hjK hkK
    refine hreach.elim fun w ↦ ?_
    have hSkTrue : S k = true := walk_preserves_aux_true hEdge w j.2 k.2 hSj
    rw [hSk] at hSkTrue
    exact Bool.false_ne_true hSkTrue
  · intro hnot
    push Not at hnot
    obtain ⟨j, k, hjK, hkK, hnr⟩ := hnot
    let S : V(G) → Bool := fun v ↦ decide ((openSubgraph G X).Reachable j v.1)
    refine ⟨S, ?_⟩
    rw [kRelNetCNF_eval_iff]
    refine ⟨⟨⟨j, hK hjK⟩, hjK, ?_⟩, ⟨⟨k, hK hkK⟩, hkK, ?_⟩, ?_⟩
    · simp only [S, decide_eq_true_eq]
      exact Graph.Reachable.refl (by rw [vertexSet_openSubgraph]; exact hK hjK)
    · simp only [S, decide_eq_false_iff_not]
      exact hnr
    · intro e u v hGlink hXe hSu
      simp only [S, decide_eq_true_eq] at hSu ⊢
      have hopenLink : (openSubgraph G X).IsLink e.1 u.1 v.1 :=
        (openSubgraph_isLink_iff G X e.1 u.1 v.1).mpr ⟨hGlink, e.2, hXe⟩
      exact hSu.trans hopenLink.reachable

/-- **Lemma 1 (`lm:pathcount`, part 1, `main.tex:335-340`)**: the projected model count
$\#F_{\mathcal{K}}$ equals the cardinality $|\Omega_f|$ of the failure domain. -/
theorem projectedCount_kRelNetCNF_eq_card_failureDomain (G : Graph α β)
    [Fintype V(G)] [Fintype E(G)] {K : Set α} (hK : K ⊆ V(G)) :
    projectedCount (kRelNetCNF G K) = (failureDomainFinset G K).card := by
  rw [projectedCount_eq_card]
  congr 1
  ext X
  rw [mem_projectedModelsFinset_iff, mem_failureDomainFinset_iff,
    projectedModels_kRelNetCNF_eq_failureDomain G hK]

/-- **Lemma 1 (`lm:pathcount`, part 2, `main.tex:335-340`)**: under uniform edge failure
probability $P_{1/2} = (1/2)_{e \in E}$, the `K`-terminal unreliability satisfies
$u_G(P_{1/2}) = \#F_{\mathcal{K}} / 2^{|E|}$. -/
theorem unreliability_half_eq_projectedCount_div (G : Graph α β)
    [Fintype V(G)] [Fintype E(G)] {K : Set α} (hK : K ⊆ V(G)) :
    unreliability G K (fun _ ↦ (1 / 2 : ℝ)) =
      (projectedCount (kRelNetCNF G K) : ℝ) / (2 : ℝ) ^ Fintype.card E(G) := by
  rw [unreliability_half_eq_card_div, projectedCount_kRelNetCNF_eq_card_failureDomain G hK]

end PathCount

/-! ### Worked Examples from Section 2.2 -/

section Examples

/-- Section 2.2 worked example (`main.tex:265`): for
$\psi(X, S) = (x_1 \vee s_1 \vee x_2) \wedge (\neg x_1 \vee \neg s_1 \vee \neg x_2)$,
the projected model count over $X = (x_1, x_2)$ is $\#F = 4$ while the full CNF has $6$
satisfying assignments. -/
theorem section2_projected_example :
    let ψ : CNF (Fin 2 ⊕ Fin 1) :=
      [[(Sum.inl 0, true), (Sum.inr 0, true), (Sum.inl 1, true)],
       [(Sum.inl 0, false), (Sum.inr 0, false), (Sum.inl 1, false)]]
    projectedCount ψ = 4 ∧
      (Finset.univ.filter (fun σ : Fin 2 ⊕ Fin 1 → Bool ↦ ψ.eval σ = true)).card = 6 := by
  classical
  intro ψ
  constructor
  · have huniv : projectedModelsFinset ψ = Finset.univ := by
      ext X
      simp only [mem_projectedModelsFinset_iff, mem_projectedModels_iff, Finset.mem_univ, iff_true]
      refine ⟨fun _ ↦ !(X 0), ?_⟩
      cases h0 : X 0 <;> cases h1 : X 1 <;>
        simp [ψ, CNF.eval, Clause.eval, Literal.eval, h0, h1]
    rw [projectedCount_eq_card, huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    norm_num
  · decide

end Examples

end Papers.arxiv_1806_00917
